module

public import PaperLib.Analysis.PDE.CaffarelliSilvestre.Operator

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 1D Weighted Vertical ODE Constancy and Strict Supersolution Contradictions

Analysis under standard Lean axioms of the one-dimensional Caffarelli–Silvestre vertical operator
`g ↦ (|t|^a g')'` via the stretching coordinate `w_a(t) = max t 0 ^ (1 - a) / (1 - a)` (`a < 1`
for the stretching coordinate, ODE constancy, and strict supersolution results; `-1 < a` for the
1D vertical divergence integral vanishing and constant-solution witness):

1. Distributional characterization of concavity on closed intervals and monotone bump pairings.
2. Mutual-inverse and regularity properties of `w_a` and `w_a⁻¹` on `[0, ∞)` (`a < 1`).
3. Global constancy of continuous even distributional solutions of `(|t|^a g')' = 0` with zero
   normal-derivative test functions (`χ'(0) = 0`).
4. Local strict supersolution contradiction lemmas at `t₁ = 0` and away from `0` driving the
   multi-dimensional Fabes–Kenig–Serapioni weighted boundary minimum principle.

## Main results

- **1D weighted ODE constancy** (in `PaperLib.Analysis.PDE.CaffarelliSilvestre`):
  `eq_const_of_even_of_integral_weightedVerticalDiv_eq_zero`.
- **1D strict supersolution contradictions**:
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.false_of_even_min_zero_of_weighted_supersol_strict`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.false_of_ne_zero_min_of_weighted_supersol_strict`.
- **1D vertical flux & distributional integration API**:
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.partialDeriv_last_comp_verticalCoord`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.differentiableAt_weightedFlux_1d`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.integral_weightedVerticalDiv_1d_zero`.
- **Non-vacuity & sharpness witnesses**:
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.integral_weightedVerticalDiv_const_eq_zero`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.odd_linear_weightedVerticalDiv_counterexample`.

## References

- L. Caffarelli and L. Silvestre, *An Extension Problem Related to the Fractional Laplacian*,
  Comm. Partial Differential Equations 32 (2007), no. 7–9, 1245–1260,
  `doi:10.1080/03605300600987306`.
- E. B. Fabes, C. E. Kenig, and R. P. Serapioni, *The local regularity of solutions of degenerate
  elliptic equations*, Comm. Partial Differential Equations 7 (1982), no. 1, 77–116,
  `doi:10.1080/03605308208820218`.
- L. Caffarelli and S. Salsa, *A Geometric Approach to Free Boundary Problems*, Graduate Studies in
  Mathematics 68, American Mathematical Society, 2005, `doi:10.1090/gsm/068`.
- A. Petrosyan, H. Shahgholian, and N. Uraltseva, *Regularity of Free Boundaries in Obstacle-Type
  Problems*, Graduate Studies in Mathematics 136, American Mathematical Society, 2012,
  `doi:10.1090/gsm/136`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open PaperLib.Analysis.PDE (partialDeriv partialDeriv_apply)
open scoped _root_.ContDiff Convolution Topology

/-! ### 1D Distributional Concavity and Monotone Bump Pairing -/

section OneDimConcavity

private lemma concaveOn_of_tendsto {s : Set ℝ} (hs : Convex ℝ s) {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hconc : ∀ n, ConcaveOn ℝ s (F n)) (htend : ∀ x ∈ s, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x))) :
    ConcaveOn ℝ s G :=
  ⟨hs, fun x hx y hy a b ha hb hab ↦ le_of_tendsto_of_tendsto
    (((htend x hx).const_smul a).add ((htend y hy).const_smul b))
    (htend _ (hs hx hy ha hb hab)) (Eventually.of_forall fun n ↦ (hconc n).2 hx hy ha hb hab)⟩

private lemma concaveOn_Icc_of_concaveOn_Ioo {A B : ℝ} (hAB : A < B) {G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Icc A B)) (hG_conc : ConcaveOn ℝ (Ioo A B) G) :
    ConcaveOn ℝ (Icc A B) G := by
  refine ⟨convex_Icc A B, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let mid : ℝ := (A + B) / 2
  let seq : ℝ → ℕ → ℝ := fun z n ↦ (1 - 1 / ((n : ℝ) + 2)) * z + (1 / ((n : ℝ) + 2)) * mid
  have hmem_Ioo : ∀ z ∈ Icc A B, ∀ n : ℕ, seq z n ∈ Ioo A B := fun z hz n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hθ_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos one_pos hpos
    have hθ_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
    refine ⟨?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left hz.1 (sub_nonneg.mpr hθ_lt.le)
      have h2 := mul_lt_mul_of_pos_left (by dsimp [mid]; linarith : A < mid) hθ_pos
      dsimp [seq]; linarith [show (1 - 1 / ((n : ℝ) + 2)) * A + 1 / ((n : ℝ) + 2) * A = A by ring]
    · have h1 := mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr hθ_lt.le)
      have h2 := mul_lt_mul_of_pos_left (by dsimp [mid]; linarith : mid < B) hθ_pos
      dsimp [seq]; linarith [show (1 - 1 / ((n : ℝ) + 2)) * B + 1 / ((n : ℝ) + 2) * B = B by ring]
  have htend_G : ∀ z ∈ Icc A B, Tendsto (fun n ↦ G (seq z n)) atTop (𝓝 (G z)) := fun z hz ↦ by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hs : Tendsto (seq z) atTop (𝓝 z) := by
      simpa [seq] using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const z).add
        (h0.mul_const mid)
    exact (hG_cont.continuousWithinAt hz).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs
        (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hmem_Ioo z hz n)))
  have hcomb : ∀ n, a • seq x n + b • seq y n = seq (a • x + b • y) n := fun n ↦ by
    change a * ((1 - 1 / ((n : ℝ) + 2)) * x + 1 / ((n : ℝ) + 2) * mid) +
      b * ((1 - 1 / ((n : ℝ) + 2)) * y + 1 / ((n : ℝ) + 2) * mid) =
      (1 - 1 / ((n : ℝ) + 2)) * (a * x + b * y) + 1 / ((n : ℝ) + 2) * mid
    calc a * ((1 - 1 / ((n : ℝ) + 2)) * x + 1 / ((n : ℝ) + 2) * mid) +
          b * ((1 - 1 / ((n : ℝ) + 2)) * y + 1 / ((n : ℝ) + 2) * mid)
        = (1 - 1 / ((n : ℝ) + 2)) * (a * x + b * y) +
            (a + b) * (1 / ((n : ℝ) + 2) * mid) := by ring
      _ = _ := by rw [hab, one_mul]
  refine le_of_tendsto_of_tendsto (((htend_G x hx).const_smul a).add ((htend_G y hy).const_smul b))
    (htend_G _ ((convex_Icc A B) hx hy ha hb hab)) (Eventually.of_forall fun n ↦ ?_)
  dsimp only; rw [← hcomb n]; exact hG_conc.2 (hmem_Ioo x hx n) (hmem_Ioo y hy n) ha hb hab

private lemma concaveOn_Icc_of_integral_mul_deriv2_nonpos {A B : ℝ} (hAB : A < B) {G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Icc A B))
    (hint : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo A B → (∀ s, 0 ≤ ψ s) →
      ∫ s in Ioo A B, G s * deriv (deriv ψ) s ≤ 0) :
    ConcaveOn ℝ (Icc A B) G := by
  let clamp : ℝ → ℝ := fun s ↦ max A (min B s)
  have hclamp_mem : ∀ s, clamp s ∈ Icc A B :=
    fun s ↦ ⟨le_max_left _ _, max_le hAB.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ s ∈ Icc A B, clamp s = s := fun s hs ↦ by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  let G_ext : ℝ → ℝ := fun s ↦ G (clamp s)
  have hG_ext_cont : Continuous G_ext :=
    hG_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hsub_conc : ∀ δ : ℝ, 0 < δ → δ < (B - A) / 2 →
      ConcaveOn ℝ (Icc (A + δ) (B - δ)) G_ext := fun δ hδ _ ↦ by
    have hε_pos : ∀ n : ℕ, 0 < δ / ((n : ℝ) + 2) := fun n ↦ div_pos hδ (by positivity)
    have hε_lt : ∀ n : ℕ, δ / ((n : ℝ) + 2) < δ := fun n ↦
      div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let b : ℕ → ContDiffBump (0 : ℝ) := fun n ↦
      ⟨(δ / ((n : ℝ) + 2)) / 2, δ / ((n : ℝ) + 2), half_pos (hε_pos n), half_lt_self (hε_pos n)⟩
    let ρ : ℕ → ℝ → ℝ := fun n ↦ (b n).normed volume
    have htend : Tendsto (fun n : ℕ ↦ (b n).rOut) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine concaveOn_of_tendsto (convex_Icc _ _) (fun n ↦ ?_) fun x _ ↦
      ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) htend hG_ext_cont x
    have hρ_cd : ContDiff ℝ ∞ (ρ n) := (b n).contDiff_normed
    have hd1_cd : ContDiff ℝ ∞ (deriv (ρ n)) := (contDiff_infty_iff_deriv.mp hρ_cd).2
    have hd1 : ∀ s, HasDerivAt (ρ n ⋆[lsmul ℝ ℝ, volume] G_ext)
        ((deriv (ρ n) ⋆[lsmul ℝ ℝ, volume] G_ext) s) s := fun s ↦
      (b n).hasCompactSupport_normed.hasDerivAt_convolution_left (lsmul ℝ ℝ)
        (hρ_cd.of_le (by simp)) hG_ext_cont.locallyIntegrable s
    have hd2 : ∀ s, HasDerivAt (deriv (ρ n ⋆[lsmul ℝ ℝ, volume] G_ext))
        ((deriv (deriv (ρ n)) ⋆[lsmul ℝ ℝ, volume] G_ext) s) s := fun s ↦ by
      rw [show deriv (ρ n ⋆[lsmul ℝ ℝ, volume] G_ext) = deriv (ρ n) ⋆[lsmul ℝ ℝ, volume] G_ext
        from funext fun u ↦ (hd1 u).deriv]
      exact (b n).hasCompactSupport_normed.deriv.hasDerivAt_convolution_left (lsmul ℝ ℝ)
        (hd1_cd.of_le (by simp)) hG_ext_cont.locallyIntegrable s
    refine concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
      (fun s _ ↦ (hd1 s).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ (hd2 s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [Function.iterate_succ_apply', Function.iterate_one, (hd2 s).deriv, convolution_lsmul_swap]
    let ψ : ℝ → ℝ := fun u ↦ ρ n (s - u)
    have hψ_cd : ContDiff ℝ ∞ ψ := hρ_cd.comp (contDiff_const.sub contDiff_id)
    have hψ_supp : tsupport ψ ⊆ Ioo A B := fun u hu ↦ by
      have hu' : u ∈ (Homeomorph.subLeft s) ⁻¹' tsupport (ρ n) := by
        rwa [show ψ = ρ n ∘ Homeomorph.subLeft s from rfl, tsupport_comp_eq_preimage] at hu
      rw [mem_preimage, Homeomorph.subLeft_apply, (b n).tsupport_normed_eq, mem_closedBall_zero_iff,
        Real.norm_eq_abs, abs_le] at hu'
      exact ⟨by linarith [hs.1, hε_lt n], by linarith [hs.2, hε_lt n]⟩
    have hψ_d1 : deriv ψ = fun u ↦ -deriv (ρ n) (s - u) := funext fun u ↦ by
      have hd := (hρ_cd.differentiable (by simp) (s - u)).hasDerivAt.comp u
        ((hasDerivAt_const u s).sub (hasDerivAt_id u))
      change deriv (ρ n ∘ fun v ↦ s - v) u = -deriv (ρ n) (s - u)
      rw [hd.deriv]; ring
    have hψ_d2 : ∀ u, deriv (deriv ψ) u = deriv (deriv (ρ n)) (s - u) := fun u ↦ by
      rw [hψ_d1]
      have hd := (((hd1_cd.differentiable (by simp) (s - u)).hasDerivAt.comp u
        ((hasDerivAt_const u s).sub (hasDerivAt_id u))).neg)
      change deriv (-(deriv (ρ n) ∘ fun w ↦ s - w)) u = deriv (deriv (ρ n)) (s - u)
      rw [hd.deriv]; ring
    have hrew : (∫ u, deriv (deriv (ρ n)) (s - u) • G_ext u) =
        ∫ u in Ioo A B, G u * deriv (deriv ψ) u := by
      have h1 : (∫ u, deriv (deriv (ρ n)) (s - u) • G_ext u) =
          ∫ u, G_ext u * deriv (deriv ψ) u :=
        integral_congr_ae (Eventually.of_forall fun u ↦ by
          dsimp only; rw [← hψ_d2 u, smul_eq_mul, mul_comm])
      have h2 : (∫ u in Ioo A B, G_ext u * deriv (deriv ψ) u) =
          ∫ u, G_ext u * deriv (deriv ψ) u :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
          have h0 : ψ =ᶠ[𝓝 u] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hu (hψ_supp hm)
          rw [h0.deriv.deriv_eq]; simp
      rw [h1, ← h2]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        dsimp [G_ext]; rw [hclamp_eq u (Ioo_subset_Icc_self hu)]
    rw [hrew]; exact hint ψ hψ_cd hψ_supp fun u ↦ (b n).nonneg_normed (s - u)
  refine concaveOn_Icc_of_concaveOn_Ioo hAB hG_cont
    ⟨convex_Ioo A B, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let δ : ℝ := min (min (x - A) (B - x)) (min (min (y - A) (B - y)) ((B - A) / 3))
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
    (lt_min (lt_min (by linarith [hy.1]) (by linarith [hy.2])) (by linarith))
  have hδ_lt : δ < (B - A) / 2 :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hx_δ : x ∈ Icc (A + δ) (B - δ) :=
    ⟨by linarith [min_le_left (min (x - A) (B - x)) (min (min (y - A) (B - y)) ((B - A) / 3)),
        min_le_left (x - A) (B - x)],
     by linarith [min_le_left (min (x - A) (B - x)) (min (min (y - A) (B - y)) ((B - A) / 3)),
        min_le_right (x - A) (B - x)]⟩
  have hy_δ : y ∈ Icc (A + δ) (B - δ) :=
    ⟨by linarith [min_le_right (min (x - A) (B - x)) (min (min (y - A) (B - y)) ((B - A) / 3)),
        min_le_left (min (y - A) (B - y)) ((B - A) / 3), min_le_left (y - A) (B - y)],
     by linarith [min_le_right (min (x - A) (B - x)) (min (min (y - A) (B - y)) ((B - A) / 3)),
        min_le_left (min (y - A) (B - y)) ((B - A) / 3), min_le_right (y - A) (B - y)]⟩
  have hineq := (hsub_conc δ hδ_pos hδ_lt).2 hx_δ hy_δ ha hb hab
  have hxy : a * x + b * y ∈ Icc A B := by
    simpa [smul_eq_mul] using Ioo_subset_Icc_self ((convex_Ioo A B) hx hy ha hb hab)
  dsimp [G_ext] at hineq; simp only [smul_eq_mul] at hineq ⊢
  rwa [hclamp_eq x (Ioo_subset_Icc_self hx), hclamp_eq y (Ioo_subset_Icc_self hy),
    hclamp_eq _ hxy] at hineq

private lemma eq_zero_on_Icc_of_concaveOn_of_eq_zero_mem_Ioo {A B s₀ : ℝ} {G : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Icc A B) G) (hs₀ : s₀ ∈ Ioo A B) (hGs₀ : G s₀ = 0)
    (hnn : ∀ s ∈ Icc A B, 0 ≤ G s) : ∀ s ∈ Icc A B, G s = 0 := fun s hs ↦ by
  have hAB : A ≤ B := hs.1.trans hs.2
  rcases le_or_gt s s₀ with hle | hgt
  · have hpos : 0 < B - s := by linarith [hs₀.2]
    let θ : ℝ := (B - s₀) / (B - s)
    have hθ_pos : 0 < θ := div_pos (by linarith [hs₀.2]) hpos
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith))
    have hineq := hconc.2 hs ⟨hAB, le_rfl⟩ hθ_pos.le h1θ (by ring)
    rw [show θ • s + (1 - θ) • B = s₀ by simp only [θ, smul_eq_mul]; field_simp [hpos.ne']; ring,
      hGs₀] at hineq
    simp only [smul_eq_mul] at hineq; nlinarith [hnn s hs, hnn B ⟨hAB, le_rfl⟩]
  · have hpos : 0 < s - A := by linarith [hs₀.1]
    let θ : ℝ := (s₀ - A) / (s - A)
    have hθ_pos : 0 < θ := div_pos (by linarith [hs₀.1]) hpos
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith))
    have hineq := hconc.2 hs ⟨le_rfl, hAB⟩ hθ_pos.le h1θ (by ring)
    rw [show θ • s + (1 - θ) • A = s₀ by simp only [θ, smul_eq_mul]; field_simp [hpos.ne']; ring,
      hGs₀] at hineq
    simp only [smul_eq_mul] at hineq; nlinarith [hnn s hs, hnn A ⟨le_rfl, hAB⟩]

private lemma monotoneOn_Icc_of_concaveOn_of_le_right {A B s_max : ℝ} {G : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Icc A B) G) (hs_max : s_max ∈ Icc A B)
    (hmax : ∀ s ∈ Icc A s_max, G s ≤ G s_max) :
    MonotoneOn G (Icc A s_max) := fun u hu v hv huv ↦ by
  rcases eq_or_lt_of_le hv.2 with rfl | hv_lt
  · exact hmax u hu
  · have hpos : 0 < s_max - u := sub_pos.mpr (huv.trans_lt hv_lt)
    let θ : ℝ := (v - u) / (s_max - u)
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith))
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr huv) hpos.le
    have hineq := hconc.2 ⟨hu.1, hu.2.trans hs_max.2⟩ hs_max h1θ hθ0 (by ring)
    rw [show (1 - θ) • u + θ • s_max = v by
      simp only [θ, smul_eq_mul]; field_simp [hpos.ne']; ring] at hineq
    simp only [smul_eq_mul] at hineq
    linarith [mul_le_mul_of_nonneg_left (hmax u hu) hθ0,
      show (1 - θ) * G u + θ * G u = G u by ring]

private lemma integral_mul_deriv_nonpos_of_monotoneOn {A B : ℝ} (hAB : A < B) {G b : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Icc A B)) (hG_mono : MonotoneOn G (Icc A B))
    (hb_cd : ContDiff ℝ ∞ b) (hb_supp : tsupport b ⊆ Ioo A B) (hb_nn : ∀ s, 0 ≤ b s) :
    ∫ s in A..B, G s * deriv b s ≤ 0 := by
  let clamp : ℝ → ℝ := fun s ↦ max A (min B s)
  have hclamp_mem : ∀ s, clamp s ∈ Icc A B :=
    fun s ↦ ⟨le_max_left _ _, max_le hAB.le (min_le_left _ _)⟩
  let G_ext : ℝ → ℝ := fun s ↦ G (clamp s)
  have hG_ext_cont : Continuous G_ext :=
    hG_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hG_ext_mono : Monotone G_ext := fun u v huv ↦
    hG_mono (hclamp_mem u) (hclamp_mem v) (max_le_max_left A (min_le_min_left B huv))
  have hb_c : HasCompactSupport b := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport b).trans (hb_supp.trans Ioo_subset_Icc_self))
  have hrew : (∫ s in A..B, G s * deriv b s) = ∫ s, G_ext s * deriv b s := by
    rw [intervalIntegral.integral_of_le hAB.le]
    have hc : (∫ s in Ioc A B, G s * deriv b s) = ∫ s in Ioc A B, G_ext s * deriv b s :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp [G_ext, clamp]; rw [min_eq_right hs.2, max_eq_right hs.1.le]
    rw [hc]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
    have hnot : s ∉ tsupport b := fun hm ↦ hs ⟨(hb_supp hm).1, (hb_supp hm).2.le⟩
    rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq, deriv_zero, Pi.zero_apply, mul_zero]
  rw [hrew]
  obtain ⟨R, hR⟩ := hb_c.isBounded.subset_closedBall (0 : ℝ)
  let K : Set ℝ := Icc (-max R 0 - 1) (max R 0 + 1)
  obtain ⟨M_G, hM_G⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hG_ext_cont.continuousOn (s := K))
  obtain ⟨M_db, hM_db⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hb_cd.continuous_deriv (by simp)).continuousOn (s := Icc (-max R 0 - 2) (max R 0 + 2)))
  let h : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hh_pos : ∀ n, 0 < h n := fun n ↦ by dsimp [h]; positivity
  have hh_le : ∀ n, h n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  let F : ℕ → ℝ → ℝ := fun n s ↦ G_ext s * ((b (s + h n) - b s) / h n)
  have hquot_nonpos : ∀ n : ℕ, ∫ s, F n s ≤ 0 := fun n ↦ by
    have hi1 : Integrable (fun s ↦ G_ext s * b (s + h n)) volume :=
      (hG_ext_cont.mul (hb_cd.continuous.comp (continuous_id.add continuous_const))
        ).integrable_of_hasCompactSupport
        ((hb_c.comp_homeomorph (Homeomorph.addRight (h n))).mul_left)
    have hi2 : Integrable (fun s ↦ G_ext s * b s) volume :=
      (hG_ext_cont.mul hb_cd.continuous).integrable_of_hasCompactSupport hb_c.mul_left
    have hi1' : Integrable (fun u ↦ G_ext (u - h n) * b u) volume := by
      simpa [sub_eq_add_neg] using hi1.comp_add_right (-h n)
    have hshift : (∫ s, G_ext s * b (s + h n)) = ∫ u, G_ext (u - h n) * b u := by
      rw [← integral_add_right_eq_self (fun u ↦ G_ext (u - h n) * b u) (h n)]; simp
    have hcalc : (∫ s, F n s) = (h n)⁻¹ * ∫ u, (G_ext (u - h n) - G_ext u) * b u := by
      rw [show F n = fun s ↦ (h n)⁻¹ * (G_ext s * b (s + h n) - G_ext s * b s) from
        funext fun _ ↦ by dsimp [F]; ring, integral_const_mul, integral_sub hi1 hi2, hshift,
        ← integral_sub hi1' hi2]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    rw [hcalc]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hh_pos n).le)
      (integral_nonpos fun u ↦ mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hG_ext_mono (by linarith [hh_pos n]))) (hb_nn u))
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence (F := F)
    (K.indicator fun _ ↦ max M_G 0 * max M_db 0)
    (fun n ↦ (hG_ext_cont.mul (((hb_cd.continuous.comp
      (continuous_id.add continuous_const)).sub hb_cd.continuous).div_const _)
      ).aestronglyMeasurable)
    ((integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc)
    (fun n ↦ Eventually.of_forall fun s ↦ ?_)
    (Eventually.of_forall fun s ↦ ?_)) (Eventually.of_forall hquot_nonpos)
  · dsimp [F]; by_cases hsK : s ∈ K
    · rw [indicator_of_mem hsK, abs_mul]
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := b) (f' := deriv b)
        (s := Icc s (s + h n)) (C := max M_db 0)
        (fun u _ ↦ (hb_cd.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt)
        (fun u hu ↦ (hM_db u ⟨by linarith [hsK.1, hu.1], by linarith [hsK.2, hu.2, hh_le n]⟩).trans
          (le_max_left _ _))
        (convex_Icc _ _) ⟨le_rfl, by linarith [hh_pos n]⟩ ⟨by linarith [hh_pos n], le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos (hh_pos n)] at hmv
      exact mul_le_mul ((hM_G s hsK).trans (le_max_left _ _))
        (by rw [abs_div, abs_of_pos (hh_pos n)]; exact (div_le_iff₀ (hh_pos n)).mpr hmv)
        (abs_nonneg _) (le_max_right _ _)
    · rw [indicator_of_notMem hsK]
      have hbs : b s = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hsK (by
        have hle : |s| ≤ R := by simpa [mem_closedBall_zero_iff] using hR hm
        rw [abs_le] at hle; exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩)
      have hbsh : b (s + h n) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hsK (by
        have hle : |s + h n| ≤ R := by simpa [mem_closedBall_zero_iff] using hR hm
        rw [abs_le] at hle
        exact ⟨by linarith [le_max_left R 0, hh_le n], by linarith [le_max_left R 0, hh_pos n]⟩)
      rw [hbs, hbsh]; simp
  · dsimp [F]
    have ht0 : Tendsto h atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h0 : Tendsto (fun n : ℕ ↦ s + h n) atTop (𝓝[≠] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_const_nhds (x := s)).add ht0,
        Eventually.of_forall fun n ↦ by simp [(hh_pos n).ne']⟩
    exact tendsto_const_nhds.mul (by
      simpa [Function.comp_def, slope_def_field] using
        (hasDerivAt_iff_tendsto_slope.mp (hb_cd.differentiable (by simp) s).hasDerivAt).comp h0)

end OneDimConcavity

/-! ### 1D Weighted Coordinate Change, Constancy Lemma, and Minimum Contradictions -/

section OneDimWeightedODE

private def wCoord (a t : ℝ) : ℝ := max t 0 ^ (1 - a) / (1 - a)

private def wInv (a s : ℝ) : ℝ := ((1 - a) * max s 0) ^ (1 / (1 - a))

private lemma wCoord_of_nonpos {a t : ℝ} (ha : a < 1) (ht : t ≤ 0) : wCoord a t = 0 := by
  simp [wCoord, max_eq_right ht, Real.zero_rpow (by linarith : 1 - a ≠ 0)]

private lemma wCoord_of_nonneg {a t : ℝ} (ht : 0 ≤ t) : wCoord a t = t ^ (1 - a) / (1 - a) := by
  simp [wCoord, max_eq_left ht]

private lemma wCoord_nonneg {a : ℝ} (ha : a < 1) (t : ℝ) : 0 ≤ wCoord a t :=
  div_nonneg (Real.rpow_nonneg (le_max_right t 0) _) (by linarith)

private lemma wInv_nonneg {a : ℝ} (ha : a < 1) (s : ℝ) : 0 ≤ wInv a s :=
  Real.rpow_nonneg (mul_nonneg (by linarith) (le_max_right s 0)) _

private lemma wInv_zero {a : ℝ} (ha : a < 1) : wInv a 0 = 0 := by
  unfold wInv
  rw [max_self, mul_zero, Real.zero_rpow (one_div_ne_zero (by linarith : 1 - a ≠ 0))]

private lemma wInv_wCoord {a t : ℝ} (ha : a < 1) (ht : 0 ≤ t) : wInv a (wCoord a t) = t := by
  have hp : 0 < 1 - a := by linarith
  have hc : 0 ≤ wCoord a t := wCoord_nonneg ha t
  rw [wInv, max_eq_left hc, wCoord_of_nonneg ht, mul_div_cancel₀ _ hp.ne',
    ← Real.rpow_mul ht, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma wCoord_wInv {a s : ℝ} (ha : a < 1) (hs : 0 ≤ s) : wCoord a (wInv a s) = s := by
  have hp : 0 < 1 - a := by linarith
  rw [wCoord_of_nonneg (wInv_nonneg ha s), wInv, max_eq_left hs,
    ← Real.rpow_mul (mul_nonneg hp.le hs), one_div_mul_cancel hp.ne', Real.rpow_one,
    mul_div_cancel_left₀ s hp.ne']

private lemma strictMonoOn_wCoord {a : ℝ} (ha : a < 1) : StrictMonoOn (wCoord a) (Ici 0) :=
  fun _ hu _ hv huv ↦ by
    rw [wCoord_of_nonneg hu, wCoord_of_nonneg hv]
    exact div_lt_div_of_pos_right (Real.rpow_lt_rpow hu huv (by linarith)) (by linarith)

private lemma strictMonoOn_wInv {a : ℝ} (ha : a < 1) : StrictMonoOn (wInv a) (Ici 0) :=
  fun u hu v hv huv ↦ by
    have hp : 0 < 1 - a := by linarith
    simp only [wInv, max_eq_left hu, max_eq_left hv]
    exact Real.rpow_lt_rpow (mul_nonneg hp.le hu) (mul_lt_mul_of_pos_left huv hp)
      (one_div_pos.mpr hp)

private lemma continuous_wCoord {a : ℝ} (ha : a < 1) : Continuous (wCoord a) :=
  ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)).div_const _

private lemma continuous_wInv {a : ℝ} (ha : a < 1) : Continuous (wInv a) :=
  (continuous_const.mul (continuous_id.max continuous_const)).rpow_const
    fun _ ↦ Or.inr (one_div_nonneg.mpr (by linarith))

private lemma contDiffAt_wCoord_of_pos {a t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ ∞ (wCoord a) t := by
  refine ((Real.contDiffAt_rpow_const_of_ne (p := 1 - a) (n := ∞) ht.ne').div_const
      (1 - a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with τ (hτ : 0 < τ)
  exact wCoord_of_nonneg hτ.le

private lemma hasDerivAt_wCoord_of_pos {a t : ℝ} (ha : a < 1) (ht : 0 < t) :
    HasDerivAt (wCoord a) (t ^ (-a)) t := by
  have hp : 1 - a ≠ 0 := by linarith
  have hval : (1 - a) * t ^ ((1 - a) - 1) / (1 - a) = t ^ (-a) := by
    rw [mul_div_cancel_left₀ _ hp]; congr 1; ring
  refine (hval ▸ (Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl ht.ne')).div_const
      (1 - a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with τ (hτ : 0 < τ)
  exact wCoord_of_nonneg hτ.le

private lemma deriv_weightedFlux_even {a : ℝ} {χ : ℝ → ℝ} (hχ_even : ∀ t, χ (-t) = χ t) (t : ℝ) :
    deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) (-t) =
      deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t := by
  let F : ℝ → ℝ := fun s ↦ |s| ^ a * deriv χ s
  have hχ_odd : ∀ s, deriv χ (-s) = -deriv χ s := fun s ↦ by
    have hd := congr_arg (fun f ↦ deriv f s) (funext hχ_even)
    rw [deriv_comp_neg] at hd; linarith
  have hF_odd : (fun s ↦ F (-s)) = -F := funext fun s ↦ by simp [F, hχ_odd s]
  have hd := congr_arg (fun f ↦ deriv f t) hF_odd
  rw [deriv_comp_neg, deriv.neg] at hd; linarith

private lemma exists_near0_and_vanish_of_tsupport_subset_Ioo {S : ℝ} (hS : 0 < S) {ψ : ℝ → ℝ}
    (hsupp : tsupport ψ ⊆ Ioo 0 S) :
    (∃ δ > 0, ∀ s < δ, ψ s = ψ 0) ∧ (∃ S₀ < S, 0 < S₀ ∧ ∀ s > S₀, ψ s = 0) := by
  have h0_not : (0 : ℝ) ∉ tsupport ψ := fun hm ↦ lt_irrefl 0 (hsupp hm).1
  have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport h0_not
  have hc : IsCompact (tsupport ψ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hsupp.trans Ioo_subset_Icc_self)
  rcases Set.eq_empty_or_nonempty (tsupport ψ) with hemp | hne
  · refine ⟨⟨S / 2, half_pos hS, fun s _ ↦ ?_⟩,
      ⟨S / 2, half_lt_self hS, half_pos hS, fun s _ ↦ ?_⟩⟩
    · rw [hψ0]; exact image_eq_zero_of_notMem_tsupport (by simp [hemp])
    · exact image_eq_zero_of_notMem_tsupport (by simp [hemp])
  · obtain ⟨s_min, hs_min_mem, hs_min⟩ := hc.exists_isMinOn hne continuousOn_id
    obtain ⟨s_max, hs_max_mem, hs_max⟩ := hc.exists_isMaxOn hne continuousOn_id
    refine ⟨⟨s_min, (hsupp hs_min_mem).1, fun s hs ↦ ?_⟩,
      ⟨s_max, (hsupp hs_max_mem).2, (hsupp hs_min_mem).1.trans_le (hs_min hs_max_mem),
        fun s hs ↦ ?_⟩⟩
    · rw [hψ0]
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ not_le_of_gt hs (hs_min hm)
    · exact image_eq_zero_of_notMem_tsupport fun hm ↦ not_le_of_gt hs (hs_max hm)

private lemma even_weighted_testFun_integral {a ρ : ℝ} (ha : a < 1) (hρ : 0 < ρ)
    {g ψ : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc (-ρ) ρ)) (hg_even : ∀ t, g (-t) = g t)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_near0 : ∃ δ > 0, ∀ s < δ, ψ s = ψ 0)
    (hψ_van : ∃ S₀ < wCoord a ρ, 0 < S₀ ∧ ∀ s > S₀, ψ s = 0) :
    let χ : ℝ → ℝ := fun t ↦ ψ (wCoord a |t|)
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioo (-ρ) ρ ∧ deriv χ 0 = 0 ∧
      (∀ t, χ (-t) = χ t) ∧
      ∫ t, g t * deriv (fun τ : ℝ ↦ |τ| ^ a * deriv χ τ) t =
        2 * ∫ s in 0..(wCoord a ρ), g (wInv a s) * deriv (deriv ψ) s := by
  intro χ
  obtain ⟨δ, hδ_pos, hδ_eq⟩ := hψ_near0
  obtain ⟨S₀, hS₀_lt, hS₀_pos, hS₀_eq⟩ := hψ_van
  let r₀ : ℝ := wInv a (δ / 2)
  have hr₀_pos : 0 < r₀ := by
    rw [← wInv_zero ha]
    exact strictMonoOn_wInv ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr (half_pos hδ_pos).le)
      (half_pos hδ_pos)
  let r₁ : ℝ := wInv a S₀
  have hr₁_pos : 0 < r₁ := by
    rw [← wInv_zero ha]
    exact strictMonoOn_wInv ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr hS₀_pos.le) hS₀_pos
  have hr₁_lt : r₁ < ρ := by
    have h := strictMonoOn_wInv ha (mem_Ici.mpr hS₀_pos.le) (mem_Ici.mpr (wCoord_nonneg ha ρ))
      hS₀_lt
    rwa [wInv_wCoord ha hρ.le] at h
  have hχ_even : ∀ t, χ (-t) = χ t := fun t ↦ by simp [χ]
  have hχ_const_near0 : ∀ t ∈ Ioo (-r₀) r₀, χ t = ψ 0 := fun t ht ↦ by
    have habs : |t| < r₀ := abs_lt.mpr ht
    have hwc : wCoord a |t| < δ / 2 := by
      have h := strictMonoOn_wCoord ha (abs_nonneg t) (wInv_nonneg ha _) habs
      rwa [wCoord_wInv ha (half_pos hδ_pos).le] at h
    exact hδ_eq _ (hwc.trans (half_lt_self hδ_pos))
  have hχ_cd : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]; intro t
    rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · refine ((hψ_cd.contDiffAt.comp t
          ((contDiffAt_wCoord_of_pos (a := a) (neg_pos.mpr hneg)).comp t
            contDiff_neg.contDiffAt))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hneg] with τ (hτ : τ < 0)
      simp [χ, abs_of_neg hτ]
    · refine (contDiffAt_const (c := ψ 0)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr₀_pos) hr₀_pos] with τ hτ
      exact hχ_const_near0 τ hτ
    · refine ((hψ_cd.contDiffAt.comp t
          (contDiffAt_wCoord_of_pos (a := a) hpos))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hpos] with τ (hτ : 0 < τ)
      simp [χ, abs_of_pos hτ]
  have hdχ0 : deriv χ 0 = 0 := by
    have h : χ =ᶠ[𝓝 0] fun _ ↦ ψ 0 := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr₀_pos) hr₀_pos] with τ hτ
      exact hχ_const_near0 τ hτ
    rw [h.deriv_eq, deriv_const]
  have hsupp_sub : tsupport χ ⊆ Icc (-r₁) r₁ := by
    refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
    by_contra hnot
    have hgt : r₁ < |t| := lt_of_not_ge fun hle ↦ hnot (abs_le.mp hle)
    have hwc : S₀ < wCoord a |t| := by
      have h := strictMonoOn_wCoord ha (wInv_nonneg ha S₀) (abs_nonneg t) hgt
      rwa [wCoord_wInv ha hS₀_pos.le] at h
    exact ht (hS₀_eq _ hwc)
  have hχ_supp : tsupport χ ⊆ Ioo (-ρ) ρ :=
    hsupp_sub.trans (Icc_subset_Ioo (by linarith) hr₁_lt)
  have hχ_c : HasCompactSupport χ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) hsupp_sub
  let dψ : ℝ → ℝ := deriv ψ
  have hdψ_cd : ContDiff ℝ ∞ dψ := (contDiff_infty_iff_deriv.mp hψ_cd).2
  let F : ℝ → ℝ := fun τ ↦ |τ| ^ a * deriv χ τ
  have hF_pos : ∀ τ > 0, F τ = dψ (wCoord a τ) := fun τ hτ ↦ by
    have hd : HasDerivAt χ (dψ (wCoord a τ) * τ ^ (-a)) τ := by
      refine ((hψ_cd.differentiable (by simp) _).hasDerivAt.comp τ
        (hasDerivAt_wCoord_of_pos ha hτ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hτ] with u (hu : 0 < u)
      simp [χ, abs_of_pos hu]
    dsimp [F]
    rw [hd.deriv, abs_of_pos hτ,
      show τ ^ a * (dψ (wCoord a τ) * τ ^ (-a)) = dψ (wCoord a τ) * (τ ^ a * τ ^ (-a)) by ring,
      ← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero, mul_one]
  have hdF_pos : ∀ t > 0, deriv F t = deriv dψ (wCoord a t) * t ^ (-a) := fun t ht ↦ by
    refine (((hdψ_cd.differentiable (by simp) _).hasDerivAt.comp t
      (hasDerivAt_wCoord_of_pos ha ht)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds ht] with τ (hτ : 0 < τ)
    exact hF_pos τ hτ
  have hdF_zero_near0 : ∀ t ∈ Ioo (-r₀) r₀, deriv F t = 0 := fun t ht ↦ by
    have h0 : F =ᶠ[𝓝 t] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      have hχ0 : χ =ᶠ[𝓝 τ] fun _ ↦ ψ 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with u hu
        exact hχ_const_near0 u hu
      dsimp [F]; rw [hχ0.deriv_eq, deriv_const, mul_zero]
    rw [h0.deriv_eq, deriv_zero, Pi.zero_apply]
  have hdF_zero_out : ∀ t, r₁ < |t| → deriv F t = 0 := fun t ht ↦ by
    have hnot : t ∉ tsupport χ := fun hm ↦ not_le_of_gt ht (abs_le.mpr (hsupp_sub hm))
    have h0 : χ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hF0 : F =ᶠ[𝓝 t] 0 := by
      filter_upwards [h0.eventually_nhds] with τ hτ
      dsimp [F]; rw [Filter.EventuallyEq.deriv_eq hτ, deriv_zero, Pi.zero_apply, mul_zero]
    rw [hF0.deriv_eq, deriv_zero, Pi.zero_apply]
  have hF_cd : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]; intro t
    rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · have hpos' : ContDiffAt ℝ ∞ F (-t) :=
        (hdψ_cd.contDiffAt.comp (-t)
          (contDiffAt_wCoord_of_pos (a := a) (neg_pos.mpr hneg))).congr_of_eventuallyEq
          (by filter_upwards [Ioi_mem_nhds (neg_pos.mpr hneg)] with τ hτ; exact hF_pos τ hτ)
      have hF_odd : F = fun τ ↦ -F (-τ) := funext fun τ ↦ by
        have hd := congr_arg (fun f ↦ deriv f τ) (funext hχ_even)
        rw [deriv_comp_neg] at hd; dsimp [F]; rw [abs_neg, ← hd]; ring
      rw [hF_odd]; exact (hpos'.comp t contDiff_neg.contDiffAt).neg
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr₀_pos) hr₀_pos] with τ hτ
      have hχ0 : χ =ᶠ[𝓝 τ] fun _ ↦ ψ 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with u hu; exact hχ_const_near0 u hu
      dsimp [F]; rw [hχ0.deriv_eq, deriv_const, mul_zero]
    · exact (hdψ_cd.contDiffAt.comp t
        (contDiffAt_wCoord_of_pos (a := a) hpos)).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hpos] with τ hτ; exact hF_pos τ hτ)
  have hdF_cont : Continuous (deriv F) := hF_cd.continuous_deriv (by simp)
  refine ⟨hχ_cd, hχ_c, hχ_supp, hdχ0, hχ_even, ?_⟩
  have hrew_int : (∫ t, g t * deriv F t) = ∫ t in (-ρ)..ρ, g t * deriv F t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    have hgt : r₁ < |t| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    simp [hdF_zero_out t hgt]
  have hint_neg : IntervalIntegrable (fun t ↦ g t * deriv F t) volume (-ρ) 0 :=
    (hg_cont.mono (Icc_subset_Icc_right hρ.le)).mul hdF_cont.continuousOn
      |>.intervalIntegrable_of_Icc (by linarith)
  have hint_pos : IntervalIntegrable (fun t ↦ g t * deriv F t) volume 0 ρ :=
    (hg_cont.mono (Icc_subset_Icc_left (by linarith))).mul hdF_cont.continuousOn
      |>.intervalIntegrable_of_Icc hρ.le
  have hsplit : (∫ t in (-ρ)..ρ, g t * deriv F t) = 2 * ∫ t in 0..ρ, g t * deriv F t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
    have hsym : (∫ t in (-ρ)..0, g t * deriv F t) = ∫ t in 0..ρ, g t * deriv F t := by
      have h1 : (∫ t in (-ρ)..0, g t * deriv F t) = ∫ t in (-ρ)..0, g (-t) * deriv F (-t) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [hg_even t, deriv_weightedFlux_even hχ_even t]
      rw [h1, intervalIntegral.integral_comp_neg (fun u ↦ g u * deriv F u)]; simp
    linarith
  rw [hrew_int, hsplit]; congr 1
  have hdψ0 : deriv dψ 0 = 0 := by
    have h0 : ψ =ᶠ[𝓝 0] fun _ ↦ ψ 0 := by
      filter_upwards [Iio_mem_nhds hδ_pos] with s hs
      exact hδ_eq s hs
    have h1 : dψ =ᶠ[𝓝 0] 0 := by
      filter_upwards [h0.eventually_nhds] with s hs
      dsimp [dψ]; rw [Filter.EventuallyEq.deriv_eq hs, deriv_const]
    rw [h1.deriv_eq, deriv_zero, Pi.zero_apply]
  let H : ℝ → ℝ := fun s ↦ g (wInv a s) * deriv dψ s
  have hcongr : (∫ t in 0..ρ, g t * deriv F t) =
      ∫ t in 0..ρ, (H ∘ wCoord a) t * t ^ (-a) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hρ.le] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [H, hdF_zero_near0 0 ⟨neg_lt_zero.mpr hr₀_pos, hr₀_pos⟩, wCoord_of_nonpos ha le_rfl,
        hdψ0]
    · simp [H, hdF_pos t ht_pos, wInv_wCoord ha ht_pos.le, mul_assoc]
  rw [hcongr, intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (continuous_wCoord ha).continuousOn
    (fun t ht ↦ hasDerivAt_wCoord_of_pos ha (by simpa [min_eq_left hρ.le] using ht.1))
    (fun t ht ↦ Real.rpow_nonneg (by have : 0 < t := by simpa [min_eq_left hρ.le] using ht.1
                                     exact this.le) _),
    wCoord_of_nonpos ha le_rfl]

private lemma exists_even_antideriv_bump {a ρ s₀ : ℝ} (ha : a < 1) (hρ : 0 < ρ)
    (hs₀_pos : 0 < s₀) (hs₀_le : s₀ ≤ wCoord a ρ) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (-ρ) ρ)) (hg_even : ∀ t, g (-t) = g t) :
    ∃ (b : ContDiffBump (s₀ / 2)) (χ : ℝ → ℝ),
      tsupport b ⊆ Ioo 0 s₀ ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ioo (-ρ) ρ ∧ deriv χ 0 = 0 ∧ (∀ t, 0 ≤ χ t) ∧ 0 < χ 0 ∧
      ∫ t, g t * deriv (fun τ : ℝ ↦ |τ| ^ a * deriv χ τ) t =
        -2 * ∫ s in 0..s₀, g (wInv a s) * deriv b s := by
  let S : ℝ := wCoord a ρ
  have hS_pos : 0 < S := hs₀_pos.trans_le hs₀_le
  have hwInv_maps : MapsTo (wInv a) (Icc 0 S) (Icc (-ρ) ρ) := fun s hs ↦ by
    have hnn := wInv_nonneg ha s
    have hle : wInv a s ≤ ρ := by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact (wInv_wCoord ha hρ.le).le
      · exact (strictMonoOn_wInv ha hs.1 hS_pos.le hlt).le.trans_eq (wInv_wCoord ha hρ.le)
    exact ⟨by linarith, hle⟩
  have hG_cont : ContinuousOn (fun s ↦ g (wInv a s)) (Icc 0 S) :=
    hg_cont.comp (continuous_wInv ha).continuousOn hwInv_maps
  let b : ContDiffBump (s₀ / 2) := ⟨s₀ / 8, s₀ / 4, by positivity, by linarith⟩
  have hb_cd : ContDiff ℝ ∞ b := b.contDiff
  have hb_supp : tsupport b ⊆ Ioo 0 s₀ := by
    rw [b.tsupport_eq]; intro s hs
    rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_le] at hs; dsimp [b] at hs
    exact ⟨by linarith, by linarith⟩
  let ψ_int : ℝ → ℝ := fun s ↦ ∫ u in s..s₀, b u
  have hψ_der : ∀ s, HasDerivAt ψ_int (-b s) s := fun s ↦ by
    have hrew : ψ_int = (fun _ : ℝ ↦ ∫ u in 0..s₀, b u) - fun τ ↦ ∫ u in 0..τ, b u :=
      funext fun τ ↦ eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals
        (hb_cd.continuous.intervalIntegrable 0 τ) (hb_cd.continuous.intervalIntegrable τ s₀))
    rw [hrew]; simpa only [zero_sub] using (hasDerivAt_const s (∫ u in 0..s₀, b u)).sub
      (intervalIntegral.integral_hasDerivAt_right (hb_cd.continuous.intervalIntegrable 0 s)
        (hb_cd.continuous.stronglyMeasurableAtFilter _ _) hb_cd.continuous.continuousAt)
  have hdψ_eq : deriv ψ_int = -(b : ℝ → ℝ) := funext fun s ↦ (hψ_der s).deriv
  have hψ_cd : ContDiff ℝ ∞ ψ_int :=
    contDiff_infty_iff_deriv.mpr ⟨fun s ↦ (hψ_der s).differentiableAt, hdψ_eq ▸ hb_cd.neg⟩
  have hb_zero_left : ∀ u < s₀ / 4, b u = 0 := fun u hu ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      rw [b.tsupport_eq, mem_closedBall_iff_norm, Real.norm_eq_abs, abs_le] at hm
      dsimp [b] at hm; linarith
  have hb_zero_right : ∀ u > 3 * s₀ / 4, b u = 0 := fun u hu ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      rw [b.tsupport_eq, mem_closedBall_iff_norm, Real.norm_eq_abs, abs_le] at hm
      dsimp [b] at hm; linarith
  have hψ_near0 : ∃ δ > 0, ∀ s < δ, ψ_int s = ψ_int 0 := by
    refine ⟨s₀ / 4, by positivity, fun s hs ↦ ?_⟩
    have h0 : (∫ u in 0..s, b u) = 0 := (intervalIntegral.integral_congr fun u hu ↦
      hb_zero_left u (lt_of_le_of_lt hu.2 (max_lt (by positivity) hs))).trans
      intervalIntegral.integral_zero
    dsimp [ψ_int]; rw [← intervalIntegral.integral_add_adjacent_intervals
      (hb_cd.continuous.intervalIntegrable 0 s) (hb_cd.continuous.intervalIntegrable s s₀),
      h0, zero_add]
  have hψ_van : ∃ S₀ < S, 0 < S₀ ∧ ∀ s > S₀, ψ_int s = 0 :=
    ⟨3 * s₀ / 4, by linarith, by positivity, fun s hs ↦ (intervalIntegral.integral_congr fun u hu ↦
      hb_zero_right u ((lt_min hs (by linarith)).trans_le hu.1)).trans
      intervalIntegral.integral_zero⟩
  have hψ_nn : ∀ s, 0 ≤ ψ_int s := fun s ↦ by
    rcases le_or_gt s s₀ with hle | hgt
    · exact intervalIntegral.integral_nonneg hle fun _ _ ↦ b.nonneg
    · exact ((intervalIntegral.integral_congr fun u hu ↦ hb_zero_right u
        ((lt_min (by linarith) (by linarith)).trans_le hu.1)).trans
        intervalIntegral.integral_zero).symm.le
  have hψ0_pos : 0 < ψ_int 0 := by
    have h1 : ψ_int 0 = ∫ u, b u := by
      dsimp [ψ_int]; rw [intervalIntegral.integral_of_le hs₀_pos.le]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hu ⟨(hb_supp hm).1, (hb_supp hm).2.le⟩
    rw [h1]; exact b.integral_pos
  obtain ⟨hχ_cd, hχ_c, hχ_supp, hdχ0, _, heq⟩ :=
    even_weighted_testFun_integral ha hρ hg_cont hg_even hψ_cd hψ_near0 hψ_van
  refine ⟨b, fun t ↦ ψ_int (wCoord a |t|), hb_supp, hχ_cd, hχ_c, hχ_supp, hdχ0,
    fun _ ↦ hψ_nn _, by simpa [wCoord_of_nonpos ha le_rfl] using hψ0_pos, ?_⟩
  rw [heq]; simp_rw [hdψ_eq, deriv.neg, mul_neg, intervalIntegral.integral_neg]
  have hG_db_cont : ContinuousOn (fun s ↦ g (wInv a s) * deriv b s) (Icc 0 S) :=
    hG_cont.mul (hb_cd.continuous_deriv (by simp)).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hG_db_cont.mono (Icc_subset_Icc_right hs₀_le)).intervalIntegrable_of_Icc hs₀_pos.le)
    ((hG_db_cont.mono (Icc_subset_Icc_left hs₀_pos.le)).intervalIntegrable_of_Icc hs₀_le)]
  have htail : (∫ s in s₀..S, g (wInv a s) * deriv b s) = 0 :=
    (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hs₀_le] at hs
      have hnot : s ∉ tsupport b := fun hm ↦ not_lt_of_ge hs.1 (hb_supp hm).2
      rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq, deriv_zero, Pi.zero_apply, mul_zero]
    ).trans intervalIntegral.integral_zero
  rw [htail, add_zero]; ring

/-- **1D weighted ODE constancy lemma** (`a < 1`): every continuous even function `g : ℝ → ℝ`
satisfying `∫ t, g t * (|t|^a χ'(t))' = 0` for all smooth compactly supported test functions `χ`
with `χ'(0) = 0` is constant on `ℝ`. -/
theorem eq_const_of_even_of_integral_weightedVerticalDiv_eq_zero {a : ℝ}
    (ha_lt : a < 1) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_even : ∀ t, g (-t) = g t)
    (hint : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → deriv χ 0 = 0 →
      ∫ t, g t * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t = 0)
    (t : ℝ) : g t = g 0 := by
  let R : ℝ := |t| + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let S : ℝ := wCoord a R
  have hS_pos : 0 < S := by
    rw [← wCoord_of_nonpos ha_lt le_rfl]
    exact strictMonoOn_wCoord ha_lt (mem_Ici.mpr le_rfl) (mem_Ici.mpr hR_pos.le) hR_pos
  let G : ℝ → ℝ := fun s ↦ g (wInv a s)
  have hG_cont : Continuous G := hg_cont.comp (continuous_wInv ha_lt)
  have hG_int_zero : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo 0 S →
      ∫ s in Ioo 0 S, G s * deriv (deriv ψ) s = 0 := fun ψ hψ_cd hψ_supp ↦ by
    obtain ⟨hnear0, hvan⟩ := exists_near0_and_vanish_of_tsupport_subset_Ioo hS_pos hψ_supp
    obtain ⟨hχ_cd, hχ_c, _, hdχ0, _, heq⟩ :=
      even_weighted_testFun_integral ha_lt hR_pos hg_cont.continuousOn hg_even hψ_cd hnear0 hvan
    have h0 := (hint _ hχ_cd hχ_c hdχ0).symm.trans heq
    rw [intervalIntegral.integral_of_le hS_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at h0
    linarith
  have hG_conc : ConcaveOn ℝ (Icc 0 S) G :=
    concaveOn_Icc_of_integral_mul_deriv2_nonpos hS_pos hG_cont.continuousOn
      fun ψ hψ_cd hψ_supp _ ↦ (hG_int_zero ψ hψ_cd hψ_supp).le
  have hG_neg_conc : ConcaveOn ℝ (Icc 0 S) (-G) :=
    concaveOn_Icc_of_integral_mul_deriv2_nonpos hS_pos hG_cont.neg.continuousOn
      fun ψ hψ_cd hψ_supp _ ↦ by
        simp_rw [Pi.neg_apply, neg_mul, integral_neg, hG_int_zero ψ hψ_cd hψ_supp, neg_zero, le_rfl]
  let k : ℝ := (G S - g 0) / S
  have hG_aff : ∀ s ∈ Icc 0 S, G s = g 0 + k * s := fun s hs ↦ by
    let θ : ℝ := s / S
    have hθ0 : 0 ≤ θ := div_nonneg hs.1 hS_pos.le
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hS_pos).mpr hs.2)
    have hcomb : (1 - θ) • (0 : ℝ) + θ • S = s := by
      simp only [θ, smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hS_pos.ne']
    have hG0 : G 0 = g 0 := by simp [G, wInv_zero ha_lt]
    have h1 := hG_conc.2 ⟨le_rfl, hS_pos.le⟩ ⟨hS_pos.le, le_rfl⟩ h1θ hθ0 (by ring)
    have h2 := hG_neg_conc.2 ⟨le_rfl, hS_pos.le⟩ ⟨hS_pos.le, le_rfl⟩ h1θ hθ0 (by ring)
    rw [hcomb] at h1 h2; simp only [θ, Pi.neg_apply, smul_eq_mul, hG0] at h1 h2
    linarith [show (1 - s / S) * g 0 + s / S * G S = g 0 + k * s by dsimp [k]; ring]
  obtain ⟨b, χ, hb_supp, hχ_cd, hχ_c, _, hdχ0, _, _, heq⟩ :=
    exists_even_antideriv_bump ha_lt hR_pos hS_pos le_rfl hg_cont.continuousOn hg_even
  have h0 := (hint χ hχ_cd hχ_c hdχ0).symm.trans heq
  have hcongr : (∫ s in 0..S, G s * deriv b s) = ∫ s in 0..S, (g 0 + k * s) * deriv b s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hS_pos.le] at hs; rw [hG_aff s hs]
  have hib_cd : ContDiff ℝ ∞ b := b.contDiff
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := S)
    (u := fun s : ℝ ↦ g 0 + k * s) (u' := fun _ ↦ 0 + k * 1)
    (fun s _ ↦ (hasDerivAt_const s (g 0)).add ((hasDerivAt_id s).const_mul k))
    (fun s _ ↦ (hib_cd.differentiable (by simp) s).hasDerivAt)
    continuousOn_const.intervalIntegrable
    ((hib_cd.continuous_deriv (by simp)).continuousOn.intervalIntegrable)
  have hb0 : b 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hb_supp hm).1
  have hbS : b S = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl S (hb_supp hm).2
  have hb_int : (∫ s in 0..S, (0 + k * 1) * b s) = k * ∫ s, b s := by
    rw [intervalIntegral.integral_of_le hS_pos.le]
    simp only [zero_add, mul_one, integral_const_mul]
    congr 1; exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hs ⟨(hb_supp hm).1, (hb_supp hm).2.le⟩
  rw [hb0, hbS, mul_zero, mul_zero, sub_zero, hb_int, zero_sub] at hibp
  dsimp [G] at hcongr; rw [hcongr, hibp] at h0
  have hk0 : k = 0 := by nlinarith [b.integral_pos (μ := volume)]
  have hwc_le : wCoord a |t| ≤ S :=
    (strictMonoOn_wCoord ha_lt (abs_nonneg t) hR_pos.le (by dsimp [R]; linarith)).le
  have hval := hG_aff (wCoord a |t|) ⟨wCoord_nonneg ha_lt |t|, hwc_le⟩
  dsimp [G] at hval; rw [wInv_wCoord ha_lt (abs_nonneg t), hk0, zero_mul, add_zero] at hval
  rcases le_or_gt 0 t with ht0 | ht0
  · rwa [abs_of_nonneg ht0] at hval
  · rwa [abs_of_neg ht0, hg_even] at hval

/-- **1D strict weighted supersolution contradiction at `0`**: a continuous even function `g` on
`[-ρ, ρ]` (`0 < ρ`, `a < 1`) with `g(0) = 0` and `0 ≤ g` on `[-ρ, ρ]` cannot satisfy the strict
distributional inequality `∫ g (|s|^a χ')' < 0` for all nonnegative bumps `χ ∈ C^∞_c(-ρ, ρ)` with
`χ'(0) = 0` and `χ ≢ 0`. -/
theorem false_of_even_min_zero_of_weighted_supersol_strict {a ρ : ℝ} (ha : a < 1)
    (hρ : 0 < ρ) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc (-ρ) ρ))
    (hg_even : ∀ t, g (-t) = g t) (hg0 : g 0 = 0) (hg_nn : ∀ t ∈ Icc (-ρ) ρ, 0 ≤ g t)
    (hstrict : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo (-ρ) ρ → deriv χ 0 = 0 →
      (∀ t, 0 ≤ χ t) → (∃ t, 0 < χ t) →
      ∫ t, g t * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t < 0) : False := by
  let S : ℝ := wCoord a ρ
  have hS_pos : 0 < S := by
    rw [← wCoord_of_nonpos ha le_rfl]
    exact strictMonoOn_wCoord ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr hρ.le) hρ
  let G : ℝ → ℝ := fun s ↦ g (wInv a s)
  have hwInv_maps : MapsTo (wInv a) (Icc 0 S) (Icc (-ρ) ρ) := fun s hs ↦ by
    have hnn := wInv_nonneg ha s
    have hle : wInv a s ≤ ρ := by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact (wInv_wCoord ha hρ.le).le
      · exact (strictMonoOn_wInv ha hs.1 hS_pos.le hlt).le.trans_eq (wInv_wCoord ha hρ.le)
    exact ⟨by linarith, hle⟩
  have hG_cont : ContinuousOn G (Icc 0 S) :=
    hg_cont.comp (continuous_wInv ha).continuousOn hwInv_maps
  have hG0 : G 0 = 0 := by simp [G, wInv_zero ha, hg0]
  have hG_nn : ∀ s ∈ Icc 0 S, 0 ≤ G s := fun s hs ↦ hg_nn _ (hwInv_maps hs)
  have hG_conc : ConcaveOn ℝ (Icc 0 S) G := by
    refine concaveOn_Icc_of_integral_mul_deriv2_nonpos hS_pos hG_cont fun ψ hψ_cd hψ_supp hψ_nn ↦ ?_
    by_cases hψ_pos : ∃ s, 0 < ψ s
    · obtain ⟨s₀, hs₀⟩ := hψ_pos
      have hs₀_mem : s₀ ∈ Ioo 0 S := hψ_supp (subset_tsupport ψ hs₀.ne')
      obtain ⟨hnear0, hvan⟩ := exists_near0_and_vanish_of_tsupport_subset_Ioo hS_pos hψ_supp
      obtain ⟨hχ_cd, _, hχ_supp, hdχ0, _, heq⟩ :=
        even_weighted_testFun_integral ha hρ hg_cont hg_even hψ_cd hnear0 hvan
      have hneg := heq.symm.trans_lt (hstrict _ hχ_cd hχ_supp hdχ0 (fun _ ↦ hψ_nn _)
        ⟨wInv a s₀, by
          rw [abs_of_nonneg (wInv_nonneg ha s₀), wCoord_wInv ha hs₀_mem.1.le]; exact hs₀⟩)
      rw [intervalIntegral.integral_of_le hS_pos.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hneg
      linarith
    · push Not at hψ_pos
      simp [show ψ = 0 from funext fun s ↦ le_antisymm (hψ_pos s) (hψ_nn s)]
  rcases eq_or_lt_of_le (hG_nn (S / 2) ⟨by positivity, by linarith⟩) with hGS2_zero | hGS2_pos
  · have hG_zero : ∀ s ∈ Icc 0 S, G s = 0 :=
      eq_zero_on_Icc_of_concaveOn_of_eq_zero_mem_Ioo hG_conc ⟨half_pos hS_pos, half_lt_self hS_pos⟩
        hGS2_zero.symm hG_nn
    obtain ⟨b, χ, _, hχ_cd, _, hχ_supp, hdχ0, hχ_nn, hχ0, heq⟩ :=
      exists_even_antideriv_bump ha hρ hS_pos le_rfl hg_cont hg_even
    have hneg := heq.symm.trans_lt (hstrict χ hχ_cd hχ_supp hdχ0 hχ_nn ⟨0, hχ0⟩)
    have hzero : (∫ s in 0..S, G s * deriv b s) = 0 :=
      (intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hS_pos.le] at hs; rw [hG_zero s hs, zero_mul]).trans
        intervalIntegral.integral_zero
    dsimp [G] at hzero; rw [hzero, mul_zero] at hneg; exact lt_irrefl 0 hneg
  · obtain ⟨s_max, hs_max_mem, hs_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, (half_pos hS_pos).le⟩
        (hG_cont.mono (Icc_subset_Icc_right (half_lt_self hS_pos).le))
    have hGs_max_pos : 0 < G s_max := hGS2_pos.trans_le (hs_max ⟨(half_pos hS_pos).le, le_rfl⟩)
    have hs_max_pos : 0 < s_max := lt_of_le_of_ne hs_max_mem.1 fun h ↦ by
      rw [← h, hG0] at hGs_max_pos; exact lt_irrefl (0 : ℝ) hGs_max_pos
    have hs_max_lt : s_max < S := hs_max_mem.2.trans_lt (half_lt_self hS_pos)
    have hG_mono : MonotoneOn G (Icc 0 s_max) :=
      monotoneOn_Icc_of_concaveOn_of_le_right hG_conc ⟨hs_max_mem.1, hs_max_lt.le⟩
        fun s hs ↦ hs_max ⟨hs.1, hs.2.trans hs_max_mem.2⟩
    obtain ⟨b, χ, hb_supp, hχ_cd, _, hχ_supp, hdχ0, hχ_nn, hχ0, heq⟩ :=
      exists_even_antideriv_bump ha hρ hs_max_pos hs_max_lt.le hg_cont hg_even
    have hneg := heq.symm.trans_lt (hstrict χ hχ_cd hχ_supp hdχ0 hχ_nn ⟨0, hχ0⟩)
    have hle0 := integral_mul_deriv_nonpos_of_monotoneOn hs_max_pos
      (hG_cont.mono (Icc_subset_Icc_right hs_max_lt.le)) hG_mono b.contDiff hb_supp
      (fun _ ↦ b.nonneg)
    dsimp [G] at hle0; linarith

private lemma false_of_pos_min_of_weighted_supersol_strict {a t₁ ρ : ℝ} (ha : a < 1)
    (hρ : 0 < ρ) (ht₁_gt : ρ < t₁) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (t₁ - ρ) (t₁ + ρ)))
    (hgt₁ : g t₁ = 0) (hg_nn : ∀ t ∈ Icc (t₁ - ρ) (t₁ + ρ), 0 ≤ g t)
    (hstrict : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo (t₁ - ρ) (t₁ + ρ) →
      deriv χ 0 = 0 → (∀ t, 0 ≤ χ t) → (∃ t, 0 < χ t) →
      ∫ t, g t * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t < 0) : False := by
  let T₁ : ℝ := t₁ - ρ
  let T₂ : ℝ := t₁ + ρ
  have hT₁_pos : 0 < T₁ := by dsimp [T₁]; linarith
  have hT₁_lt : T₁ < T₂ := by dsimp [T₁, T₂]; linarith
  let A : ℝ := wCoord a T₁
  let B : ℝ := wCoord a T₂
  have hA_pos : 0 < A := by
    rw [← wCoord_of_nonpos ha le_rfl]
    exact strictMonoOn_wCoord ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT₁_pos.le) hT₁_pos
  have hAB : A < B := strictMonoOn_wCoord ha (mem_Ici.mpr hT₁_pos.le)
    (mem_Ici.mpr (by linarith)) hT₁_lt
  let G : ℝ → ℝ := fun s ↦ g (wInv a s)
  have hwInv_maps : MapsTo (wInv a) (Icc A B) (Icc T₁ T₂) := fun s hs ↦ by
    have h1 : T₁ ≤ wInv a s := by
      rcases eq_or_lt_of_le hs.1 with h_eq | h_lt
      · rw [← h_eq, wInv_wCoord ha hT₁_pos.le]
      · exact (wInv_wCoord ha hT₁_pos.le).symm.le.trans
          (strictMonoOn_wInv ha hA_pos.le (hA_pos.le.trans hs.1) h_lt).le
    have h2 : wInv a s ≤ T₂ := by
      rcases eq_or_lt_of_le hs.2 with h_eq | h_lt
      · rw [h_eq, wInv_wCoord ha (by linarith)]
      · exact (strictMonoOn_wInv ha (hA_pos.le.trans hs.1) (hA_pos.trans hAB).le h_lt).le.trans_eq
          (wInv_wCoord ha (by linarith))
    exact ⟨h1, h2⟩
  have hG_cont : ContinuousOn G (Icc A B) :=
    hg_cont.comp (continuous_wInv ha).continuousOn hwInv_maps
  have htest : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo A B →
      let χ : ℝ → ℝ := fun t ↦ ψ (wCoord a t)
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Ioo T₁ T₂ ∧ deriv χ 0 = 0 ∧
        ∫ t, g t * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t =
          ∫ s in Ioo A B, G s * deriv (deriv ψ) s := by
    intro ψ hψ_cd hψ_supp χ
    have hvan_low : ∀ t < T₁, χ t = 0 := fun t ht ↦ by
      have hwc_le : wCoord a t ≤ A := by
        rcases le_or_gt t 0 with hle | hgt
        · rw [wCoord_of_nonpos ha hle]; exact hA_pos.le
        · exact (strictMonoOn_wCoord ha hgt.le hT₁_pos.le ht).le
      exact image_eq_zero_of_notMem_tsupport (f := ψ) fun hm ↦
        not_lt_of_ge hwc_le (hψ_supp hm).1
    have hχ_cd : ContDiff ℝ ∞ χ := by
      rw [contDiff_iff_contDiffAt]; intro t
      rcases lt_or_ge t (T₁ / 2) with hlt | hge
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds (hlt.trans (half_lt_self hT₁_pos))] with τ hτ
        exact hvan_low τ hτ
      · have ht_pos : 0 < t := (half_pos hT₁_pos).trans_le hge
        exact hψ_cd.contDiffAt.comp t (contDiffAt_wCoord_of_pos (a := a) ht_pos)
    have hdχ0 : deriv χ 0 = 0 := by
      have h0 : χ =ᶠ[𝓝 0] 0 := by
        filter_upwards [Iio_mem_nhds hT₁_pos] with τ hτ; exact hvan_low τ hτ
      rw [h0.deriv_eq, deriv_zero, Pi.zero_apply]
    have hχ_supp : tsupport χ ⊆ Ioo T₁ T₂ := by
      have hsub1 : tsupport χ ⊆ wCoord a ⁻¹' tsupport ψ :=
        closure_minimal (fun t ht ↦ subset_tsupport ψ ht)
          ((isClosed_tsupport ψ).preimage (continuous_wCoord ha))
      refine hsub1.trans fun t ht ↦ ?_
      have hAB_t := hψ_supp ht
      have ht_pos : 0 < t := by
        by_contra hnp
        have hwc0 : wCoord a t = 0 := wCoord_of_nonpos ha (not_lt.mp hnp)
        exact not_lt_of_ge (hwc0 ▸ le_rfl) (hA_pos.trans hAB_t.1)
      refine ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hge ↦ ?_⟩
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · exact lt_irrefl A hAB_t.1
        · exact not_lt_of_ge (strictMonoOn_wCoord ha ht_pos.le hT₁_pos.le hlt).le hAB_t.1
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · exact lt_irrefl B hAB_t.2
        · exact not_lt_of_ge
            (strictMonoOn_wCoord ha (hT₁_pos.trans hT₁_lt).le ht_pos.le hgt).le hAB_t.2
    let F : ℝ → ℝ := fun τ ↦ |τ| ^ a * deriv χ τ
    let dψ : ℝ → ℝ := deriv ψ
    have hdψ_cd : ContDiff ℝ ∞ dψ := (contDiff_infty_iff_deriv.mp hψ_cd).2
    have hF_pos : ∀ τ > 0, F τ = dψ (wCoord a τ) := fun τ hτ ↦ by
      have hd : HasDerivAt χ (dψ (wCoord a τ) * τ ^ (-a)) τ :=
        (hψ_cd.differentiable (by simp) _).hasDerivAt.comp τ (hasDerivAt_wCoord_of_pos ha hτ)
      dsimp [F]
      rw [hd.deriv, abs_of_pos hτ,
        show τ ^ a * (dψ (wCoord a τ) * τ ^ (-a)) = dψ (wCoord a τ) * (τ ^ a * τ ^ (-a)) by ring,
        ← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero, mul_one]
    have hdF_pos : ∀ t > 0, deriv F t = deriv dψ (wCoord a t) * t ^ (-a) := fun t ht ↦ by
      refine (((hdψ_cd.differentiable (by simp) _).hasDerivAt.comp t
        (hasDerivAt_wCoord_of_pos ha ht)).congr_of_eventuallyEq ?_).deriv
      filter_upwards [Ioi_mem_nhds ht] with τ hτ; exact hF_pos τ hτ
    refine ⟨hχ_cd, hχ_supp, hdχ0, ?_⟩
    have hrew : (∫ t, g t * deriv F t) = ∫ t in T₁..T₂, g t * deriv F t := by
      rw [intervalIntegral.integral_of_le hT₁_lt.le]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
      have hnot : t ∉ tsupport χ := fun hm ↦ ht ⟨(hχ_supp hm).1, (hχ_supp hm).2.le⟩
      have h0 : χ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hF0 : F =ᶠ[𝓝 t] 0 := by
        filter_upwards [h0.eventually_nhds] with τ hτ
        dsimp [F]; rw [Filter.EventuallyEq.deriv_eq hτ, deriv_zero, Pi.zero_apply, mul_zero]
      rw [hF0.deriv_eq, deriv_zero, Pi.zero_apply, mul_zero]
    let H : ℝ → ℝ := fun s ↦ G s * deriv dψ s
    have hcongr : (∫ t in T₁..T₂, g t * deriv F t) =
        ∫ t in T₁..T₂, (H ∘ wCoord a) t * t ^ (-a) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT₁_lt.le] at ht
      have ht_pos : 0 < t := hT₁_pos.trans_le ht.1
      simp [H, G, hdF_pos t ht_pos, wInv_wCoord ha ht_pos.le, mul_assoc]
    rw [hrew, hcongr, intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (continuous_wCoord ha).continuousOn
      (fun t ht ↦ hasDerivAt_wCoord_of_pos ha
        (lt_of_lt_of_le hT₁_pos (by simpa [min_eq_left hT₁_lt.le] using ht.1.le)))
      (fun t ht ↦ Real.rpow_nonneg
        (lt_of_lt_of_le hT₁_pos (by simpa [min_eq_left hT₁_lt.le] using ht.1.le)).le _),
      intervalIntegral.integral_of_le hAB.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hG_conc : ConcaveOn ℝ (Icc A B) G := by
    refine concaveOn_Icc_of_integral_mul_deriv2_nonpos hAB hG_cont fun ψ hψ_cd hψ_supp hψ_nn ↦ ?_
    by_cases hψ_pos : ∃ s, 0 < ψ s
    · obtain ⟨s₀, hs₀⟩ := hψ_pos
      have hs₀_mem : s₀ ∈ Ioo A B := hψ_supp (subset_tsupport ψ hs₀.ne')
      obtain ⟨hχ_cd, hχ_supp, hdχ0, heq⟩ := htest ψ hψ_cd hψ_supp
      exact (heq.symm.trans_lt (hstrict _ hχ_cd hχ_supp hdχ0 (fun _ ↦ hψ_nn _)
        ⟨wInv a s₀, by rw [wCoord_wInv ha (hA_pos.trans hs₀_mem.1).le]; exact hs₀⟩)).le
    · push Not at hψ_pos
      have h0 : ψ = 0 := funext fun s ↦ le_antisymm (hψ_pos s) (hψ_nn s)
      simp [h0]
  let s₁ : ℝ := wCoord a t₁
  have ht₁_pos : 0 < t₁ := hρ.trans ht₁_gt
  have hs₁_mem : s₁ ∈ Ioo A B :=
    ⟨strictMonoOn_wCoord ha (mem_Ici.mpr hT₁_pos.le) (mem_Ici.mpr ht₁_pos.le)
        (by dsimp [T₁]; linarith),
     strictMonoOn_wCoord ha (mem_Ici.mpr ht₁_pos.le) (mem_Ici.mpr (by dsimp [T₂]; linarith))
        (by dsimp [T₂]; linarith)⟩
  have hGs₁ : G s₁ = 0 := by simp [G, s₁, wInv_wCoord ha ht₁_pos.le, hgt₁]
  have hG_zero : ∀ s ∈ Icc A B, G s = 0 :=
    eq_zero_on_Icc_of_concaveOn_of_eq_zero_mem_Ioo hG_conc hs₁_mem hGs₁
      fun s hs ↦ hg_nn _ (hwInv_maps hs)
  let r_ψ : ℝ := min (s₁ - A) (B - s₁) / 2
  have hr_ψ : 0 < r_ψ := half_pos (lt_min (sub_pos.mpr hs₁_mem.1) (sub_pos.mpr hs₁_mem.2))
  let ψ : ContDiffBump s₁ := ⟨r_ψ / 2, r_ψ, half_pos hr_ψ, half_lt_self hr_ψ⟩
  have hψ_supp : tsupport ψ ⊆ Ioo A B := by
    rw [ψ.tsupport_eq]; intro s hs
    rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_le] at hs; dsimp [ψ] at hs
    refine ⟨?_, ?_⟩
    · have : r_ψ ≤ (s₁ - A) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      linarith [hs₁_mem.1]
    · have : r_ψ ≤ (B - s₁) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      linarith [hs₁_mem.2]
  obtain ⟨hχ_cd, hχ_supp, hdχ0, heq⟩ := htest ψ ψ.contDiff hψ_supp
  have hneg := heq.symm.trans_lt (hstrict _ hχ_cd hχ_supp hdχ0 (fun _ ↦ ψ.nonneg)
    ⟨t₁, by
      have : ψ s₁ = 1 := ψ.one_of_mem_closedBall (mem_closedBall_self (by positivity))
      linarith⟩)
  have hzero : (∫ s in Ioo A B, G s * deriv (deriv ψ) s) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      rw [hG_zero s (Ioo_subset_Icc_self hs), zero_mul]
  rw [hzero] at hneg; exact lt_irrefl 0 hneg

/-- **1D strict weighted supersolution contradiction away from `0`**: a continuous function `g` on
`[t₁ - ρ, t₁ + ρ]` (`0 < ρ < |t₁|`, `a < 1`) with `g(t₁) = 0` and `0 ≤ g` on `[t₁ - ρ, t₁ + ρ]`
cannot satisfy `∫ g (|s|^a χ')' < 0` for all nonnegative bumps `χ ∈ C^∞_c(t₁ - ρ, t₁ + ρ)` with
`χ'(0) = 0` and `χ ≢ 0`. -/
theorem false_of_ne_zero_min_of_weighted_supersol_strict {a t₁ ρ : ℝ} (ha : a < 1)
    (hρ : 0 < ρ) (ht₁_abs : ρ < |t₁|) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (t₁ - ρ) (t₁ + ρ)))
    (hgt₁ : g t₁ = 0) (hg_nn : ∀ t ∈ Icc (t₁ - ρ) (t₁ + ρ), 0 ≤ g t)
    (hstrict : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo (t₁ - ρ) (t₁ + ρ) →
      deriv χ 0 = 0 → (∀ t, 0 ≤ χ t) → (∃ t, 0 < χ t) →
      ∫ t, g t * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t < 0) : False := by
  rcases le_or_gt 0 t₁ with hnonneg | hneg
  · exact false_of_pos_min_of_weighted_supersol_strict ha hρ
      (by rwa [abs_of_nonneg hnonneg] at ht₁_abs) hg_cont hgt₁ hg_nn hstrict
  · have ht₁' : ρ < -t₁ := by rwa [abs_of_neg hneg] at ht₁_abs
    let g_rev : ℝ → ℝ := fun t ↦ g (-t)
    have hg_rev_cont : ContinuousOn g_rev (Icc (-t₁ - ρ) (-t₁ + ρ)) :=
      hg_cont.comp continuous_neg.continuousOn fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine false_of_pos_min_of_weighted_supersol_strict ha hρ ht₁' hg_rev_cont
      (by simp [g_rev, hgt₁]) (fun t ht ↦ hg_nn (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      fun χ hχ_cd hχ_supp hdχ0 hχ_nn ⟨t₀, ht₀⟩ ↦ ?_
    let χ_rev : ℝ → ℝ := fun t ↦ χ (-t)
    have hχ_rev_cd : ContDiff ℝ ∞ χ_rev := hχ_cd.comp contDiff_neg
    have hχ_rev_supp : tsupport χ_rev ⊆ Ioo (t₁ - ρ) (t₁ + ρ) := fun t ht ↦ by
      rw [show χ_rev = χ ∘ Homeomorph.neg ℝ from rfl, tsupport_comp_eq_preimage] at ht
      have ht' : -t ∈ Ioo (-t₁ - ρ) (-t₁ + ρ) := hχ_supp ht
      exact ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    have hdχ_rev0 : deriv χ_rev 0 = 0 := by
      dsimp [χ_rev]; rw [deriv_comp_neg, neg_zero, hdχ0, neg_zero]
    let F_χ : ℝ → ℝ := fun s ↦ |s| ^ a * deriv χ s
    let F_rev : ℝ → ℝ := fun s ↦ |s| ^ a * deriv χ_rev s
    have hflux_eq : ∀ t, deriv F_χ t = deriv F_rev (-t) := fun t ↦ by
      have h1 : F_rev = -(fun s ↦ F_χ (-s)) := funext fun s ↦ by
        dsimp [F_rev, F_χ, χ_rev]; rw [deriv_comp_neg]; simp
      have h2 := congr_arg (fun f ↦ deriv f (-t)) h1
      rw [deriv.neg, deriv_comp_neg (f := F_χ), neg_neg, neg_neg] at h2
      exact h2.symm
    have hint_eq : (∫ t, g_rev t * deriv F_χ t) = ∫ u, g u * deriv F_rev u := by
      have h1 : (fun t ↦ g_rev t * deriv F_χ t) = fun t ↦ g (-t) * deriv F_rev (-t) :=
        funext fun t ↦ by dsimp [g_rev]; rw [hflux_eq t]
      rw [h1, integral_neg_eq_self (fun u ↦ g u * deriv F_rev u)]
    change ∫ t, g_rev t * deriv F_χ t < 0
    rw [hint_eq]
    exact hstrict χ_rev hχ_rev_cd hχ_rev_supp hdχ_rev0 (fun t ↦ hχ_nn (-t)) ⟨-t₀, by simpa [χ_rev]⟩

end OneDimWeightedODE


theorem partialDeriv_last_comp_verticalCoord {N : ℕ} {g : ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin (N + 1))} (hg : DifferentiableAt ℝ g (verticalCoord z)) :
    partialDeriv (Fin.last N) (fun w ↦ g (verticalCoord w)) z = deriv g (verticalCoord z) := by
  have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (N + 1)) ↦ g (verticalCoord w))
      (deriv g (verticalCoord z) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)) z :=
    hg.hasDerivAt.comp_hasFDerivAt z (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).hasFDerivAt
  rw [partialDeriv_apply, hfd.fderiv]
  change _ * (EuclideanSpace.single (Fin.last N) (1 : ℝ)) (Fin.last N) = _; simp

theorem differentiableAt_weightedFlux_1d {a : ℝ} {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    {t : ℝ} (ht : t ≠ 0) : DifferentiableAt ℝ (fun s : ℝ ↦ |s| ^ a * deriv χ s) t := by
  have habs : DifferentiableAt ℝ (fun s : ℝ ↦ |s|) t := by
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · exact differentiableAt_fun_id.neg.congr_of_eventuallyEq
        (Filter.Eventually.mono (Iio_mem_nhds hneg) fun s hs ↦ abs_of_neg hs)
    · exact differentiableAt_fun_id.congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds hpos) fun s hs ↦ abs_of_pos hs)
  exact ((Real.differentiableAt_rpow_const_of_ne a (abs_ne_zero.mpr ht)).comp t habs).mul
    ((contDiff_infty_iff_deriv.mp hχ_cd).2.differentiable (by simp) t)

theorem integral_weightedVerticalDiv_1d_zero {a : ℝ} (ha_gt : -1 < a) {χ : ℝ → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_c : HasCompactSupport χ) (hdχ0 : deriv χ 0 = 0) :
    Integrable (fun t : ℝ ↦ deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t) volume ∧
      ∫ t : ℝ, deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t = 0 := by
  let Φ : EuclideanSpace ℝ (Fin (0 + 1)) → ℝ := fun z ↦ χ (verticalCoord z)
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    hχ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 0)).contDiff
  have hΦ_c : HasCompactSupport Φ := by
    obtain ⟨R, hR⟩ := hχ_c.isBounded.subset_closedBall (0 : ℝ)
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) R) fun z hz ↦ ?_
    rw [Function.mem_support] at hz
    have ht : verticalCoord z ∈ closedBall (0 : ℝ) R := hR (subset_tsupport χ hz)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ht
    have hnorm : ‖z‖ = |verticalCoord z| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [verticalCoord_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    exact mem_closedBall_zero_iff.mpr (hnorm ▸ ht)
  have hΦ_test : IsVerticallyNeumannTestFun Set.univ Φ :=
    ⟨hΦ_cd, hΦ_c, subset_univ _, fun x' ↦ by
      rw [partialDeriv_last_comp_verticalCoord (hχ_cd.differentiable (by simp) _),
        verticalCoord_thinEmbed, hdχ0]⟩
  obtain ⟨hi, heq⟩ := isNeumannDistributionalLaHarmonic_const ha_gt Set.univ 1 Φ hΦ_test
  have hms : MeasurableEmbedding (fun p : EuclideanSpace ℝ (Fin 0) × ℝ ↦ splitVec p.1 p.2) :=
    (splitVecCLE (N := 0)).toHomeomorph.measurableEmbedding
  have hi' := (measurePreserving_splitVec.integrable_comp_emb hms).mpr hi
  rw [← measurePreserving_splitVec.integral_comp hms] at heq
  have hae_ne : ∀ᵐ p : EuclideanSpace ℝ (Fin 0) × ℝ ∂volume.prod volume, p.2 ≠ 0 := by
    change ({p : EuclideanSpace ℝ (Fin 0) × ℝ | p.2 = 0})ᶜ ∈ ae (volume.prod volume)
    rw [compl_mem_ae_iff]
    have hpre : {p : EuclideanSpace ℝ (Fin 0) × ℝ | p.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by
      ext ⟨x', t⟩; simp
    rw [hpre, Measure.prod_prod]; simp
  have hLa : (fun p : EuclideanSpace ℝ (Fin 0) × ℝ ↦
      (1 : ℝ) * caffarelliSilvestreOp a Φ (splitVec p.1 p.2)) =ᵐ[volume.prod volume]
      fun p ↦ deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) p.2 := by
    filter_upwards [hae_ne] with ⟨x', t⟩ ht
    dsimp only; rw [one_mul, caffarelliSilvestreOp_def]
    have hhl : horizontalLaplacian Φ (splitVec x' t) = 0 := by simp [horizontalLaplacian_def]
    have hfl : weightedVerticalFlux a Φ = fun z ↦
        (fun s : ℝ ↦ |s| ^ a * deriv χ s) (verticalCoord z) := funext fun z ↦ by
      rw [weightedVerticalFlux_def]; dsimp only [Φ]
      rw [partialDeriv_last_comp_verticalCoord (N := 0) (hχ_cd.differentiable (by simp) _)]
    rw [hhl, mul_zero, zero_add, weightedVerticalDiv_def, hfl,
      partialDeriv_last_comp_verticalCoord (differentiableAt_weightedFlux_1d hχ_cd
        (by simpa using ht)), verticalCoord_splitVec]
  have hi_congr : Integrable (fun p : EuclideanSpace ℝ (Fin 0) × ℝ ↦
      deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) p.2) (volume.prod volume) := hi'.congr hLa
  have hi_snd : Integrable (fun t : ℝ ↦ deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t) volume := by
    have hae_x := ((integrable_prod_iff hi_congr.aestronglyMeasurable).mp hi_congr).1
    exact hae_x.exists.choose_spec
  refine ⟨hi_snd, ?_⟩
  have heq' : ∫ p : EuclideanSpace ℝ (Fin 0) × ℝ,
      (1 : ℝ) * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) p.2 ∂volume.prod volume = 0 := by
    rw [← heq]; exact integral_congr_ae (hLa.mono fun _ hp ↦ by simpa using hp.symm)
  rw [integral_prod_mul (μ := (volume : Measure (EuclideanSpace ℝ (Fin 0))))
    (ν := (volume : Measure ℝ)) (fun _ ↦ (1 : ℝ))
    (fun t : ℝ ↦ deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t)] at heq'
  have hvol0 : (∫ _ : EuclideanSpace ℝ (Fin 0), (1 : ℝ)) = 1 := by
    have hm : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        MeasurableSet.univ.nullMeasurableSet, Set.preimage_univ, MeasureTheory.volume_pi,
        MeasureTheory.Measure.pi_univ]
      simp
    simp [measureReal_def, hm]
  rw [hvol0, one_mul] at heq'; exact heq'

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Constant-solution witness for the 1D weighted ODE**: for `-1 < a`, every constant
function `g(t) = c` is continuous, even, and satisfies `∫ g (|s|^a χ')' = 0` for all
`χ ∈ C^∞_c(ℝ)` with `χ'(0) = 0`. -/
theorem integral_weightedVerticalDiv_const_eq_zero {a : ℝ} (ha_gt : -1 < a) (c : ℝ) :
    Continuous (fun _ : ℝ ↦ c) ∧ (∀ t : ℝ, (fun _ : ℝ ↦ c) (-t) = (fun _ : ℝ ↦ c) t) ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → deriv χ 0 = 0 →
        ∫ t, c * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t = 0 := by
  refine ⟨continuous_const, fun _ ↦ rfl, fun χ hχ_cd hχ_c hdχ0 ↦ ?_⟩
  obtain ⟨_, h0⟩ := integral_weightedVerticalDiv_1d_zero ha_gt hχ_cd hχ_c hdχ0
  rw [integral_const_mul, h0, mul_zero]

/-- **Sharpness counterexample (omitted evenness)**: at `a = 0`, the odd linear function
`g(t) = t` is continuous and satisfies `∫ t · (|s|^0 χ'(s))' = 0` for every `χ ∈ C^∞_c(ℝ)` with
`χ'(0) = 0`, yet `g(1) ≠ g(0)`, showing sharpness of `hg_even` in
`eq_const_of_even_of_integral_weightedVerticalDiv_eq_zero`. -/
theorem odd_linear_weightedVerticalDiv_counterexample :
    ∃ g : ℝ → ℝ, Continuous g ∧
      (∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → deriv χ 0 = 0 →
        ∫ t, g t * deriv (fun s : ℝ ↦ |s| ^ (0 : ℝ) * deriv χ s) t = 0) ∧
      g 1 ≠ g 0 := by
  refine ⟨id, continuous_id, fun χ hχ_cd hχ_c _ ↦ ?_, by norm_num⟩
  have h1 : (fun s : ℝ ↦ |s| ^ (0 : ℝ) * deriv χ s) = deriv χ :=
    funext fun s ↦ by simp
  rw [h1]
  obtain ⟨R, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport χ ⊆ Ioo (-R) R := by
    obtain ⟨R₀, hR₀⟩ := hχ_c.isBounded.subset_ball (0 : ℝ)
    refine ⟨max R₀ 1, by positivity, fun t ht ↦ ?_⟩
    have hb : |t| < max R₀ 1 := by
      have h := hR₀ ht; rw [mem_ball_zero_iff, Real.norm_eq_abs] at h
      exact h.trans_le (le_max_left _ _)
    exact abs_lt.mp hb
  have hd_supp : tsupport (deriv χ) ⊆ Ioo (-R) R :=
    (tsupport_deriv_subset (f := χ)).trans hR_sub.2
  have hd2_supp : tsupport (deriv (deriv χ)) ⊆ Ioo (-R) R :=
    (tsupport_deriv_subset (f := deriv χ)).trans hd_supp
  have hrew : (∫ t : ℝ, t * deriv (deriv χ) t) = ∫ t in (-R)..R, t * deriv (deriv χ) t := by
    rw [intervalIntegral.integral_of_le (by linarith [hR_sub.1])]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    rw [image_eq_zero_of_notMem_tsupport (f := deriv (deriv χ)) fun hm ↦
      ht ⟨(hd2_supp hm).1, (hd2_supp hm).2.le⟩, mul_zero]
  have hdχ_cd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ_cd).2
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
    (u := fun t : ℝ ↦ t) (u' := fun _ ↦ 1)
    (fun t _ ↦ hasDerivAt_id t)
    (fun t _ ↦ (hdχ_cd.differentiable (by simp) t).hasDerivAt)
    continuousOn_const.intervalIntegrable
    ((hdχ_cd.continuous_deriv (by simp)).continuousOn.intervalIntegrable)
  have hdR : deriv χ R = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl R (hd_supp hm).2
  have hdnR : deriv χ (-R) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl (-R) (hd_supp hm).1
  have hint_dχ := intervalIntegral.integral_deriv_eq_sub
    (fun t _ ↦ hχ_cd.differentiable (by simp) t)
    ((hχ_cd.continuous_deriv (by simp)).intervalIntegrable (-R) R)
  have hχR : χ R = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl R (hR_sub.2 hm).2
  have hχnR : χ (-R) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl (-R) (hR_sub.2 hm).1
  dsimp only [id]
  rw [hrew, hibp, hdR, hdnR, mul_zero, mul_zero, sub_zero]
  simp only [one_mul, hint_dχ, hχR, hχnR, sub_zero]

end Witnesses

end PaperLib.Analysis.PDE.CaffarelliSilvestre
