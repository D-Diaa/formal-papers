module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Harmonic.KelvinTransform
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.Analysis.PDE.Harnack.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Geometry.Euclidean.Inversion

/-!
# Isolated Singularities of Harmonic Functions and Bôcher's Decomposition

On a finite-dimensional real inner product space $E$ of dimension $n = \dim_{\mathbb{R}} E \ge 3$,
the radial fundamental solution $x \mapsto \|x - c\|^{2 - n}$ of the Laplace operator governs the
local behavior of real-valued harmonic functions near an isolated singularity $c \in E$:

1. **Removable singularity theorem**: if $u : E \to \mathbb{R}$ is harmonic on
   $B(c, r) \setminus \{c\}$ ($r > 0$) and $u(x) = o(\|x - c\|^{2 - n})$ as $x \to c$ ($x \neq c$)
   — in particular if $u$ is locally $O(1)$ near $c$ or bounded on $B(c, r) \setminus \{c\}$ —
   then $u$ extends uniquely to a harmonic function $H$ on $B(c, r)$.
2. **Bôcher's theorem**: if $u : E \to \mathbb{R}$ is harmonic and nonnegative (or bounded below)
   on $B(c, r) \setminus \{c\}$ ($r > 0$, $\dim_{\mathbb{R}} E \ge 3$), then there exist a unique
   $a \ge 0$ and a unique $H : E \to \mathbb{R}$ harmonic on $B(c, r)$ such that
   $u(x) = a \|x - c\|^{2 - n} + H(x)$ on $B(c, r) \setminus \{c\}$, proved via the Kelvin
   transform, radial barriers, spherical Harnack estimates, Newtonian potentials, and Liouville
   rigidity.
3. **Sharpness witnesses**: $x \mapsto \|x\|^{-1}$ on
   $B(0, 1) \setminus \{0\} \subset \mathbb{R}^3$ has $a = 1 > 0$ and no harmonic extension across
   $0$, while $x \mapsto -\log \|x\|$ on $B(0, 1) \setminus \{0\} \subset \mathbb{R}^2$ witnesses
   dimensional sharpness of $n \ge 3$.

Under standard Lean axioms, all results are proved unconditionally with zero custom axioms.

## Main declarations

* `InnerProductSpace.HarmonicOnNhd.eqOn_ball_of_eqOn_diff_singleton`,
  `InnerProductSpace.HarmonicOnNhd.eq_and_eqOn_of_bocher_decomposition`: uniqueness of harmonic
  extensions and Bôcher decompositions across an isolated singularity.
* `InnerProductSpace.HarmonicOnNhd.exists_harmonicOnNhd_ball_of_isLittleO_norm_rpow`,
  `InnerProductSpace.HarmonicOnNhd.exists_harmonicOnNhd_ball_of_isBigO_one`,
  `InnerProductSpace.HarmonicOnNhd.exists_harmonicOnNhd_ball_of_isBounded`: removable singularity
  theorems under $o(\|x - c\|^{2 - n})$, local $O(1)$, and uniform boundedness.
* `InnerProductSpace.HarmonicOnNhd.exists_bocher_decomposition_of_nonneg`,
  `InnerProductSpace.HarmonicOnNhd.exists_bocher_decomposition_of_bddBelow`: Bôcher's theorem.
* `InnerProductSpace.exists_pos_harmonicOnNhd_punctured_ball_not_bddAbove`,
  `InnerProductSpace.exists_pos_harmonicOnNhd_punctured_ball_finrank_two`: sharpness witnesses.

* S. Axler, P. Bourdon, and W. Ramey, *Harmonic Function Theory*, 2nd ed., GTM 137, Springer,
  2001, Chapters 2–3;
  (`\label{sec:harm-isol}`):
  * `\label{prop:harm-isol-uniqueness}`:
    `InnerProductSpace.HarmonicOnNhd.eqOn_ball_of_eqOn_diff_singleton`,
    `InnerProductSpace.HarmonicOnNhd.eq_and_eqOn_of_bocher_decomposition`.
  * `\label{thm:harm-isol-removable}`:
    `InnerProductSpace.HarmonicOnNhd.exists_harmonicOnNhd_ball_of_isLittleO_norm_rpow`,
    `InnerProductSpace.HarmonicOnNhd.exists_harmonicOnNhd_ball_of_isBigO_one`,
    `InnerProductSpace.HarmonicOnNhd.exists_harmonicOnNhd_ball_of_isBounded`.
  * `\label{thm:harm-isol-bocher}`:
    `InnerProductSpace.HarmonicOnNhd.exists_bocher_decomposition_of_nonneg`,
    `InnerProductSpace.HarmonicOnNhd.exists_bocher_decomposition_of_bddBelow`.
  * `\label{rem:harm-isol-sharpness}`:
    `InnerProductSpace.exists_pos_harmonicOnNhd_punctured_ball_not_bddAbove`,
    `InnerProductSpace.exists_pos_harmonicOnNhd_punctured_ball_finrank_two`.
-/

public section

noncomputable section

open Asymptotics EuclideanGeometry Filter Laplacian MeasureTheory Metric Set
open scoped ContDiff Convolution RealInnerProductSpace Topology

namespace InnerProductSpace

/-! ### 1. Annulus Comparison, Continuity Uniqueness, and Removable Singularities -/

section RemovableSingularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma harmonicOnNhd_norm_rpow_two_sub_finrank :
    HarmonicOnNhd (fun y : E ↦ ‖y‖ ^ (2 - (Module.finrank ℝ E : ℝ))) ({0}ᶜ : Set E) :=
  fun _ hx ↦ TauCeti.harmonicAt_norm_rpow_two_sub_finrank hx

/-- Comparison principle on an open annulus $B(0, \rho) \setminus \overline{B(0, \delta)}$: if
$w$ is subharmonic and $h$ is harmonic on the open annulus, both are continuous on
$\overline{B(0, \rho)} \setminus B(0, \delta)$, and $w \le h$ on $S(0, \delta)$ and $S(0, \rho)$,
then $w \le h$ throughout the open annulus. -/
private lemma le_on_annulus_of_le_spheres [MeasurableSpace E] [BorelSpace E]
    {w h : E → ℝ} {δ ρ : ℝ} (hdim : 1 ≤ Module.finrank ℝ E)
    (hw : TauCeti.SubharmonicOn w (ball (0 : E) ρ \ closedBall (0 : E) δ))
    (hwc : ContinuousOn w (closedBall (0 : E) ρ \ ball (0 : E) δ))
    (hh : HarmonicOnNhd h (ball (0 : E) ρ \ closedBall (0 : E) δ))
    (hhc : ContinuousOn h (closedBall (0 : E) ρ \ ball (0 : E) δ))
    (hδ_le : ∀ y ∈ sphere (0 : E) δ, w y ≤ h y) (hρ_le : ∀ y ∈ sphere (0 : E) ρ, w y ≤ h y)
    {x : E} (hx : x ∈ ball (0 : E) ρ \ closedBall (0 : E) δ) : w x ≤ h x := by
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  let A : Set E := ball (0 : E) ρ \ closedBall (0 : E) δ
  have hAo : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
  have hcl : closure A ⊆ closedBall (0 : E) ρ \ ball (0 : E) δ := closure_minimal
    (fun y hy ↦ ⟨ball_subset_closedBall hy.1, fun hyb ↦ hy.2 (ball_subset_closedBall hyb)⟩)
    (isClosed_closedBall.sdiff isOpen_ball)
  refine hw.le_of_le_frontier hAo (isBounded_ball.subset sdiff_subset) (hwc.mono hcl) hh
    (hhc.mono hcl) (fun y hy ↦ ?_) x (subset_closure hx)
  rw [hAo.frontier_eq] at hy
  have hy_cb := hcl hy.1
  have hy_le : ‖y‖ ≤ ρ := mem_closedBall_zero_iff.mp hy_cb.1
  have hy_ge : δ ≤ ‖y‖ := le_of_not_gt (by simpa [mem_ball_zero_iff] using hy_cb.2)
  have hnot : ¬ (‖y‖ < ρ ∧ δ < ‖y‖) := fun hboth ↦ hy.2 ⟨mem_ball_zero_iff.mpr hboth.1,
    fun hcb ↦ (not_le_of_gt hboth.2) (mem_closedBall_zero_iff.mp hcb)⟩
  rcases eq_or_lt_of_le hy_ge with h_eq_δ | h_gt_δ
  · exact hδ_le y (by simp [← h_eq_δ])
  · exact hρ_le y (by simp [le_antisymm hy_le (le_of_not_gt fun hlt ↦ hnot ⟨hlt, h_gt_δ⟩)])

/-- **Uniqueness of harmonic extensions across an isolated point**: if $\dim_{\mathbb{R}} E \ge 1$
and two normed-space-valued harmonic maps $H_1, H_2 : E \to F$ on $B(c, r)$ agree on the punctured
ball $B(c, r) \setminus \{c\}$, then they agree everywhere on $B(c, r)$. -/
theorem HarmonicOnNhd.eqOn_ball_of_eqOn_diff_singleton
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H₁ H₂ : E → F} {c : E} {r : ℝ}
    (hH₁ : HarmonicOnNhd H₁ (ball c r)) (hH₂ : HarmonicOnNhd H₂ (ball c r))
    (hdim : 1 ≤ Module.finrank ℝ E) (heq : EqOn H₁ H₂ (ball c r \ {c})) :
    EqOn H₁ H₂ (ball c r) := by
  intro x hx
  by_cases hxc : x = c
  · subst hxc
    have hr : 0 < r := by simpa using hx
    let e₀ : E := stdOrthonormalBasis ℝ E ⟨0, by omega⟩
    have he₀ : ‖e₀‖ = 1 := (stdOrthonormalBasis ℝ E).norm_eq_one _
    let γ : ℝ → E := fun t ↦ x + t • e₀
    have hγ_cont : ContinuousAt γ 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hγ0 : γ 0 = x := by simp [γ]
    have hlim₁ : Tendsto (H₁ ∘ γ) (𝓝[Ioo 0 r] 0) (𝓝 (H₁ x)) := hγ0 ▸
      ((hγ0.symm ▸ hH₁.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)).comp
        hγ_cont).tendsto.mono_left nhdsWithin_le_nhds
    have hlim₂ : Tendsto (H₂ ∘ γ) (𝓝[Ioo 0 r] 0) (𝓝 (H₂ x)) := hγ0 ▸
      ((hγ0.symm ▸ hH₂.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)).comp
        hγ_cont).tendsto.mono_left nhdsWithin_le_nhds
    have hγ_eq : (H₁ ∘ γ) =ᶠ[𝓝[Ioo 0 r] 0] (H₂ ∘ γ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      refine heq ⟨?_, ?_⟩
      · simp only [γ, mem_ball, dist_self_add_left, norm_smul, he₀, mul_one,
          Real.norm_of_nonneg ht.1.le]
        exact ht.2
      · simp only [γ, mem_singleton_iff, add_eq_left, smul_eq_zero, ht.1.ne', false_or]
        exact norm_ne_zero_iff.mp (by rw [he₀]; exact one_ne_zero)
    have hne : (𝓝[Ioo 0 r] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hr.ne]; exact left_mem_Icc.mpr hr.le)
    exact tendsto_nhds_unique (hlim₁.congr' hγ_eq) hlim₂
  · exact heq ⟨hx, hxc⟩

private lemma exists_harmonicOnNhd_ball_zero_of_isLittleO_norm_rpow
    {u : E → ℝ} {r : ℝ} (hu : HarmonicOnNhd u (ball (0 : E) r \ {0}))
    (hdim : 3 ≤ Module.finrank ℝ E) (hr : 0 < r)
    (ho : u =o[𝓝[≠] (0 : E)] fun x ↦ ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ))) :
    ∃ H : E → ℝ, HarmonicOnNhd H (ball (0 : E) r) ∧ EqOn u H (ball (0 : E) r \ {0}) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  have hn3 : 3 ≤ n := by rw [hn_def]; exact_mod_cast hdim
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hρr : ρ < r := half_lt_self hr
  have hsph_sub : sphere (0 : E) ρ ⊆ ball (0 : E) r \ {0} := fun y hy ↦ by
    have hyn : ‖y‖ = ρ := by simpa using hy
    exact ⟨by simp [hyn, hρr], norm_ne_zero_iff.mp (by rw [hyn]; exact hρ.ne')⟩
  obtain ⟨H₀, hH₀_harm, hH₀_cont, hH₀_sph⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (hu.continuousOn.mono hsph_sub)
  have hu_eq_H₀ : ∀ x ∈ ball (0 : E) ρ \ {0}, u x = H₀ x := by
    intro x ⟨hx_ball, hx0⟩
    have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hx_norm_lt : ‖x‖ < ρ := by simpa using hx_ball
    let w : E → ℝ := u - H₀
    refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun η hη ↦ ?_))
    rw [zero_add]
    let ε : ℝ := η / ‖x‖ ^ (2 - n)
    have hxrpow_pos : 0 < ‖x‖ ^ (2 - n) := Real.rpow_pos_of_pos hx_norm_pos (2 - n)
    have hε : 0 < ε := div_pos hη hxrpow_pos
    have hu_ev : ∀ᶠ y in 𝓝[≠] (0 : E), |u y| ≤ (ε / 2) * ‖y‖ ^ (2 - n) := by
      filter_upwards [ho.bound (half_pos hε), self_mem_nhdsWithin] with y hy hy0
      simpa [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy0) _)]
        using hy
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hu_ev
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := hu_ev
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) ρ).bddAbove_image hH₀_cont.norm
    let M : ℝ := max M₀ 0 + 1
    have hM_pos : 0 < M := by positivity
    have hM_le : ∀ y ∈ closedBall (0 : E) ρ, |H₀ y| ≤ M := fun y hy ↦ by
      have h := hM₀ (mem_image_of_mem _ hy); rw [Real.norm_eq_abs] at h
      linarith [le_max_left M₀ 0]
    let δ₂ : ℝ := min 1 ((ε / 2) / M)
    have hδ₂ : 0 < δ₂ := lt_min one_pos (div_pos (half_pos hε) hM_pos)
    let δ : ℝ := min (min (‖x‖ / 2) (δ₁ / 2)) (δ₂ / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hx_norm_pos) (half_pos hδ₁)) (half_pos hδ₂)
    have hδ_lt_x : δ < ‖x‖ :=
      (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hx_norm_pos))
    have hδ_lt_δ₁ : δ < δ₁ :=
      (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁))
    have hδ_le_δ₂ : δ ≤ δ₂ := (min_le_right _ _).trans (half_lt_self hδ₂).le
    have hcb_sub : closedBall (0 : E) ρ \ ball (0 : E) δ ⊆ ball (0 : E) r \ {0} := fun y hy ↦
      ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy.1).trans_lt hρr), norm_ne_zero_iff.mp
        (hδ_pos.trans_le (le_of_not_gt (by simpa [mem_ball_zero_iff] using hy.2))).ne'⟩
    let A : Set E := ball (0 : E) ρ \ closedBall (0 : E) δ
    have hA_sub : A ⊆ ball (0 : E) ρ \ {0} := fun y ⟨hy1, hy2⟩ ↦
      ⟨hy1, fun hy0 ↦ hy2 (mem_singleton_iff.mp hy0 ▸ mem_closedBall_self hδ_pos.le)⟩
    have hw_harm : HarmonicOnNhd w A :=
      (hu.mono (hA_sub.trans (sdiff_subset_sdiff_left (ball_subset_ball hρr.le)))).sub
        (hH₀_harm.mono sdiff_subset)
    have hw_cont : ContinuousOn w (closedBall (0 : E) ρ \ ball (0 : E) δ) :=
      (hu.continuousOn.mono hcb_sub).sub (hH₀_cont.mono sdiff_subset)
    let bar : E → ℝ := fun y ↦ ε * ‖y‖ ^ (2 - n)
    have hbar_compl : HarmonicOnNhd bar ({0}ᶜ : Set E) :=
      harmonicOnNhd_norm_rpow_two_sub_finrank.const_smul (c := ε)
    have hbar_harm : HarmonicOnNhd bar A := hbar_compl.mono fun y hy ↦ (hA_sub hy).2
    have hbar_cont : ContinuousOn bar (closedBall (0 : E) ρ \ ball (0 : E) δ) :=
      hbar_compl.continuousOn.mono fun y hy ↦ (hcb_sub hy).2
    have h_sph_δ : ∀ y ∈ sphere (0 : E) δ, |w y| ≤ bar y := by
      intro y hy
      have hyn : ‖y‖ = δ := by simpa using hy
      have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hyn]; exact hδ_pos.ne')
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hy_u : |u y| ≤ (ε / 2) * ‖y‖ ^ (2 - n) :=
        hδ₁_bound (by simpa [dist_zero_right, hyn] using hδ_lt_δ₁) hy0
      have hrpow_ge : ‖y‖ ^ (-1 : ℝ) ≤ ‖y‖ ^ (2 - n) := Real.rpow_le_rpow_of_exponent_ge hy_pos
        (by rw [hyn]; exact hδ_le_δ₂.trans (min_le_left _ _)) (by linarith)
      have hM_inv : M ≤ (ε / 2) * ‖y‖ ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hy_pos]
        exact (le_div_iff₀' hM_pos).mp (by rw [hyn]; exact hδ_le_δ₂.trans (min_le_right _ _))
      have hy_H₀ : |H₀ y| ≤ (ε / 2) * ‖y‖ ^ (2 - n) :=
        (hM_le y (mem_closedBall_zero_iff.mpr (by rw [hyn]; exact (hδ_lt_x.trans hx_norm_lt).le)))
          |>.trans (hM_inv.trans (mul_le_mul_of_nonneg_left hrpow_ge (half_pos hε).le))
      calc |u y - H₀ y| ≤ |u y| + |H₀ y| := abs_sub _ _
        _ ≤ (ε / 2) * ‖y‖ ^ (2 - n) + (ε / 2) * ‖y‖ ^ (2 - n) := add_le_add hy_u hy_H₀
        _ = bar y := by dsimp [bar]; ring
    have h_sph_ρ : ∀ y ∈ sphere (0 : E) ρ, |w y| ≤ bar y := fun y hy ↦ by
      rw [show w y = 0 from sub_eq_zero.mpr (hH₀_sph hy).symm, abs_zero]
      exact mul_nonneg hε.le (Real.rpow_nonneg (norm_nonneg y) (2 - n))
    have hxA : x ∈ A :=
      ⟨hx_ball, fun hcb ↦ (not_le_of_gt hδ_lt_x) (mem_closedBall_zero_iff.mp hcb)⟩
    have hle_pos := le_on_annulus_of_le_spheres (by omega) hw_harm.subharmonicOn hw_cont
      hbar_harm hbar_cont (fun y hy ↦ (le_abs_self _).trans (h_sph_δ y hy))
      (fun y hy ↦ (le_abs_self _).trans (h_sph_ρ y hy)) hxA
    have hle_neg := le_on_annulus_of_le_spheres (by omega) hw_harm.neg.subharmonicOn hw_cont.neg
      hbar_harm hbar_cont (fun y hy ↦ (neg_le_abs _).trans (h_sph_δ y hy))
      (fun y hy ↦ (neg_le_abs _).trans (h_sph_ρ y hy)) hxA
    have hbar_x : bar x = η := div_mul_cancel₀ η hxrpow_pos.ne'
    exact hbar_x ▸ abs_le.mpr ⟨neg_le.mp hle_neg, hle_pos⟩
  classical
  let H : E → ℝ := fun x ↦ if x = 0 then H₀ 0 else u x
  refine ⟨H, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx0 : x = 0
    · subst hx0
      have heq_nhds : H =ᶠ[𝓝 (0 : E)] H₀ := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with y hy
        by_cases hy0 : y = 0
        · subst hy0; simp [H]
        · simp [H, hy0, hu_eq_H₀ y ⟨hy, hy0⟩]
      exact (harmonicAt_congr_nhds heq_nhds).mpr (hH₀_harm 0 (mem_ball_self hρ))
    · have heq_nhds : H =ᶠ[𝓝 x] u := by
        filter_upwards [eventually_ne_nhds hx0] with y hy; simp [H, hy]
      exact (harmonicAt_congr_nhds heq_nhds).mpr (hu x ⟨hx, hx0⟩)
  · have hx0 : x ≠ 0 := hx.2
    simp [H, hx0]

/-- **Removable singularity theorem for harmonic functions (`=o` form)**: if
$\dim_{\mathbb{R}} E \ge 3$, $r > 0$, $u : E \to \mathbb{R}$ is harmonic on the punctured ball
$B(c, r) \setminus \{c\}$, and $u(x) = o(\|x - c\|^{2 - \dim_{\mathbb{R}} E})$ as $x \to c$
($x \neq c$), then there exists a function $H : E \to \mathbb{R}$ harmonic on the full ball
$B(c, r)$ that agrees with $u$ on $B(c, r) \setminus \{c\}$. -/
theorem HarmonicOnNhd.exists_harmonicOnNhd_ball_of_isLittleO_norm_rpow
    {u : E → ℝ} {c : E} {r : ℝ} (hu : HarmonicOnNhd u (ball c r \ {c}))
    (hdim : 3 ≤ Module.finrank ℝ E) (hr : 0 < r)
    (ho : u =o[𝓝[≠] c] fun x ↦ ‖x - c‖ ^ (2 - (Module.finrank ℝ E : ℝ))) :
    ∃ H : E → ℝ, HarmonicOnNhd H (ball c r) ∧ EqOn u H (ball c r \ {c}) := by
  let u₀ : E → ℝ := fun y ↦ u (y + c)
  have hpre : (fun y : E ↦ y + c) ⁻¹' (ball c r \ {c}) = ball (0 : E) r \ {0} := by
    ext y; simp [mem_ball, dist_eq_norm]
  have hu₀ : HarmonicOnNhd u₀ (ball (0 : E) r \ {0}) :=
    hpre ▸ (TauCeti.harmonicOnNhd_comp_add_right_iff c).mpr hu
  have hmap : Tendsto (fun y : E ↦ y + c) (𝓝[≠] (0 : E)) (𝓝[≠] c) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun y : E ↦ y + c) (𝓝 (0 : E)) (𝓝 ((0 : E) + c)) :=
        continuousAt_id.add continuousAt_const
      exact (zero_add c ▸ h0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy; simpa using hy
  have ho₀ : u₀ =o[𝓝[≠] (0 : E)] fun y ↦ ‖y‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
    simpa [u₀, Function.comp_def] using ho.comp_tendsto hmap
  obtain ⟨H₀, hH₀, hH₀_eq⟩ :=
    exists_harmonicOnNhd_ball_zero_of_isLittleO_norm_rpow hu₀ hdim hr ho₀
  refine ⟨fun x ↦ H₀ (x - c), ?_, fun x hx ↦ ?_⟩
  · have hpre_ball : (fun x : E ↦ x + -c) ⁻¹' ball (0 : E) r = ball c r := by
      ext x; simp [mem_ball, dist_eq_norm, sub_eq_add_neg]
    simpa [sub_eq_add_neg, hpre_ball] using
      (TauCeti.harmonicOnNhd_comp_add_right_iff (-c)).mpr hH₀
  · have hx0 : x - c ∈ ball (0 : E) r \ {0} :=
      ⟨by simpa [mem_ball, dist_eq_norm] using hx.1, sub_ne_zero.mpr hx.2⟩
    simpa [u₀] using hH₀_eq hx0

/-- **Removable singularity theorem (`=O[𝓝[≠] c] 1` local boundedness form)**: if
$\dim_{\mathbb{R}} E \ge 3$, $r > 0$, and $u : E \to \mathbb{R}$ is harmonic on
$B(c, r) \setminus \{c\}$ and locally bounded in a punctured neighborhood of $c$, then $u$ extends
to a harmonic function on $B(c, r)$. -/
theorem HarmonicOnNhd.exists_harmonicOnNhd_ball_of_isBigO_one
    {u : E → ℝ} {c : E} {r : ℝ} (hu : HarmonicOnNhd u (ball c r \ {c}))
    (hdim : 3 ≤ Module.finrank ℝ E) (hr : 0 < r) (hbdd : u =O[𝓝[≠] c] fun _ : E ↦ (1 : ℝ)) :
    ∃ H : E → ℝ, HarmonicOnNhd H (ball c r) ∧ EqOn u H (ball c r \ {c}) := by
  refine hu.exists_harmonicOnNhd_ball_of_isLittleO_norm_rpow hdim hr (hbdd.trans_isLittleO ?_)
  have hn3 : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  rw [isLittleO_iff]
  intro ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min 1 ε, lt_min one_pos hε, fun x hx_dist hx_ne ↦ ?_⟩
  rw [dist_eq_norm] at hx_dist
  have hpos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
  have hrpow : ‖x - c‖ ^ (-1 : ℝ) ≤ ‖x - c‖ ^ (2 - (Module.finrank ℝ E : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hpos (hx_dist.le.trans (min_le_left _ _)) (by linarith)
  have h1 : 1 ≤ ε * ‖x - c‖ ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div hpos]
    exact hx_dist.le.trans (min_le_right _ _)
  rw [norm_one, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  exact h1.trans (mul_le_mul_of_nonneg_left hrpow hε.le)

/-- **Removable singularity theorem (bounded form)**: if $\dim_{\mathbb{R}} E \ge 3$, $r > 0$, and
$u : E \to \mathbb{R}$ is harmonic and bounded on $B(c, r) \setminus \{c\}$, then $u$ extends to a
harmonic function on $B(c, r)$. -/
theorem HarmonicOnNhd.exists_harmonicOnNhd_ball_of_isBounded
    {u : E → ℝ} {c : E} {r : ℝ} (hu : HarmonicOnNhd u (ball c r \ {c}))
    (hdim : 3 ≤ Module.finrank ℝ E) (hr : 0 < r)
    (hbdd : ∃ M : ℝ, ∀ x ∈ ball c r \ {c}, |u x| ≤ M) :
    ∃ H : E → ℝ, HarmonicOnNhd H (ball c r) ∧ EqOn u H (ball c r \ {c}) := by
  obtain ⟨M, hM⟩ := hbdd
  refine hu.exists_harmonicOnNhd_ball_of_isBigO_one hdim hr (IsBigO.of_bound (max M 0) ?_)
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr)),
    self_mem_nhdsWithin] with x hx_ball hx_ne
  simpa [Real.norm_eq_abs] using (hM x ⟨hx_ball, hx_ne⟩).trans (le_max_left M 0)

end RemovableSingularity

/-! ### 2. Exterior Boundedness, Newtonian Potential Decomposition, and Bôcher's Theorem -/

section BocherEuclidean

private lemma isPreconnected_unit_annulus {d : ℕ} (hd : 2 ≤ d) :
    IsPreconnected {z : EuclideanSpace ℝ (Fin d) | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := sphere 0 1
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < d)
  have hprod :=
    isPreconnected_Ioo (a := (1 / 2 : ℝ)) (b := 2).prod (isPreconnected_sphere hrank 0 1)
  have himg : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1 • p.2) '' (Ioo (1 / 2 : ℝ) 2 ×ˢ S) =
      {z : EuclideanSpace ℝ (Fin d) | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have ht_pos : 0 < p.1 := by linarith [hp.1.1]
      have hωn : ‖p.2‖ = 1 := by simpa [S] using hp.2
      change 1 / 2 < ‖p.1 • p.2‖ ∧ ‖p.1 • p.2‖ < 2
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hωn, mul_one]; exact hp.1
    · rintro ⟨hz1, hz2⟩
      have hz_pos : 0 < ‖z‖ := by linarith
      refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨⟨hz1, hz2⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
          inv_mul_cancel₀ hz_pos.ne']
      · simp [smul_smul, mul_inv_cancel₀ hz_pos.ne']
  exact himg ▸ hprod.image _ (continuous_fst.smul continuous_snd).continuousOn

private lemma exists_upper_bound_exterior_of_nonneg {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : HarmonicOnNhd v {y : EuclideanSpace ℝ (Fin d) | r⁻¹ < ‖y‖})
    (hnn : ∀ y : EuclideanSpace ℝ (Fin d), r⁻¹ < ‖y‖ → 0 ≤ v y) :
    ∃ M ≥ 0, ∀ y : EuclideanSpace ℝ (Fin d), 4 * r⁻¹ ≤ ‖y‖ → v y ≤ M := by
  let E_d := EuclideanSpace ℝ (Fin d)
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
  let U₁ : Set E_d := {z : E_d | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}
  have hU₁_open : IsOpen U₁ :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hKU₁ : sphere (0 : E_d) 1 ⊆ U₁ := fun z hz ↦ by
    have hzn : ‖z‖ = 1 := by simpa using hz
    exact ⟨by linarith, by linarith⟩
  obtain ⟨C_H, hCH_nn, hHarnack⟩ := (isCompact_sphere (0 : E_d) 1).harnack_inequality hU₁_open
    (isPreconnected_unit_annulus (by omega)) hKU₁
  have hsphere_harnack : ∀ {R : ℝ}, 4 * r⁻¹ ≤ R →
      ∀ y₁ ∈ sphere (0 : E_d) R, ∀ y₂ ∈ sphere (0 : E_d) R, v y₁ ≤ C_H * v y₂ := by
    intro R hR y₁ hy₁ y₂ hy₂
    have hR_pos : 0 < R := by linarith
    have hw_harm : HarmonicOnNhd (fun z : E_d ↦ v (R • z)) U₁ := by
      refine ((TauCeti.harmonicOnNhd_comp_smul_right_iff R hR_pos.ne').mpr hv).mono fun z hz ↦ ?_
      change r⁻¹ < ‖R • z‖; rw [norm_smul, Real.norm_of_nonneg hR_pos.le]; nlinarith [hz.1]
    have hw_nn : ∀ z ∈ U₁, 0 ≤ v (R • z) := fun z hz ↦ by
      refine hnn (R • z) ?_; rw [norm_smul, Real.norm_of_nonneg hR_pos.le]; nlinarith [hz.1]
    have hz₁ : R⁻¹ • y₁ ∈ sphere (0 : E_d) 1 := by
      have hy₁n : ‖y₁‖ = R := by simpa using hy₁
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
        hy₁n, inv_mul_cancel₀ hR_pos.ne']
    have hz₂ : R⁻¹ • y₂ ∈ sphere (0 : E_d) 1 := by
      have hy₂n : ‖y₂‖ = R := by simpa using hy₂
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
        hy₂n, inv_mul_cancel₀ hR_pos.ne']
    simpa [smul_smul, mul_inv_cancel₀ hR_pos.ne'] using hHarnack _ hw_harm hw_nn _ hz₁ _ hz₂
  let e₀ : E_d := stdOrthonormalBasis ℝ E_d ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩
  have he₀ : ‖e₀‖ = 1 := (stdOrthonormalBasis ℝ E_d).norm_eq_one _
  let y₀ : E_d := (4 * r⁻¹) • e₀
  have hy₀_norm : ‖y₀‖ = 4 * r⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  have hy₀_nn : 0 ≤ v y₀ := hnn y₀ (by rw [hy₀_norm]; linarith)
  refine ⟨2 * C_H * v y₀, by positivity, fun y hy ↦ ?_⟩
  let R : ℝ := ‖y‖
  have hR_ge : 4 * r⁻¹ ≤ R := hy
  have hy_sph : y ∈ sphere (0 : E_d) R := by simp [R]
  rcases eq_or_lt_of_le hR_ge with hR_eq | hR_gt
  · have h1 := hsphere_harnack hR_ge y hy_sph y₀ (by simp [hy₀_norm, ← hR_eq]); nlinarith
  · have hR_pos : 0 < R := by linarith
    have hsph_ne : (sphere (0 : E_d) R).Nonempty := ⟨R • e₀, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR_pos.le, he₀, mul_one]⟩
    have hv_cont_sph : ContinuousOn v (sphere (0 : E_d) R) := hv.continuousOn.mono fun z hz ↦ by
      have hzn : ‖z‖ = R := by simpa using hz
      change r⁻¹ < ‖z‖; linarith
    obtain ⟨y_min, hy_min_sph, hy_min_le⟩ :=
      (isCompact_sphere (0 : E_d) R).exists_isMinOn hsph_ne hv_cont_sph
    let m : ℝ := v y_min
    have hm_nn : 0 ≤ m := hnn y_min (by
      have : ‖y_min‖ = R := by simpa using hy_min_sph
      linarith)
    let r₂ : ℝ := 2 * r⁻¹
    have hr₂_pos : 0 < r₂ := by positivity
    let n : ℝ := (Module.finrank ℝ E_d : ℝ)
    have hn3 : 3 ≤ n := by
      have : n = (d : ℝ) := by simp [n, E_d]
      rw [this]; exact_mod_cast hd
    let φ : E_d → ℝ := fun z ↦ m - (m * r₂ ^ (n - 2)) * ‖z‖ ^ (2 - n)
    have hφ_harm_compl : HarmonicOnNhd φ ({0}ᶜ : Set E_d) := (harmonicOnNhd_const m).sub
      (harmonicOnNhd_norm_rpow_two_sub_finrank.const_smul (c := m * r₂ ^ (n - 2)))
    let A : Set E_d := ball (0 : E_d) R \ closedBall (0 : E_d) r₂
    have hcb_sub_ext : closedBall (0 : E_d) R \ ball (0 : E_d) r₂ ⊆ {z : E_d | r⁻¹ < ‖z‖} := by
      intro z ⟨_, hz2⟩
      have hzn : r₂ ≤ ‖z‖ := le_of_not_gt (by simpa [mem_ball_zero_iff] using hz2)
      change r⁻¹ < ‖z‖; dsimp [r₂] at hzn; linarith
    have hcb_sub_compl : closedBall (0 : E_d) R \ ball (0 : E_d) r₂ ⊆ ({0}ᶜ : Set E_d) :=
      fun z hz ↦ norm_ne_zero_iff.mp (hrinv.trans (hcb_sub_ext hz)).ne'
    have hA_sub_cb : A ⊆ closedBall (0 : E_d) R \ ball (0 : E_d) r₂ :=
      fun z ⟨hz1, hz2⟩ ↦ ⟨ball_subset_closedBall hz1, fun hzb ↦ hz2 (ball_subset_closedBall hzb)⟩
    have hrpow_cancel : r₂ ^ (n - 2) * r₂ ^ (2 - n) = 1 := by
      rw [← Real.rpow_add hr₂_pos, show n - 2 + (2 - n) = 0 by ring, Real.rpow_zero]
    have h_sph_r₂ : ∀ z ∈ sphere (0 : E_d) r₂, (-v) z ≤ (-φ) z := fun z hz ↦ by
      have hzn : ‖z‖ = r₂ := by simpa using hz
      have hφz : φ z = 0 := by dsimp [φ]; rw [hzn, mul_assoc, hrpow_cancel, mul_one, sub_self]
      change -v z ≤ -φ z; rw [hφz, neg_zero, neg_nonpos]
      exact hnn z (by rw [hzn]; dsimp [r₂]; linarith)
    have h_sph_R : ∀ z ∈ sphere (0 : E_d) R, (-v) z ≤ (-φ) z := fun z hz ↦ by
      have hφ_le_m : φ z ≤ m := by
        dsimp [φ]
        have : 0 ≤ m * r₂ ^ (n - 2) * ‖z‖ ^ (2 - n) := by positivity
        linarith
      have hm_le_vz : m ≤ v z := hy_min_le hz; change -v z ≤ -φ z; linarith
    have hy₀_mem_A : y₀ ∈ A := ⟨mem_ball_zero_iff.mpr (by rw [hy₀_norm]; linarith), fun hcb ↦ by
      have := mem_closedBall_zero_iff.mp hcb; rw [hy₀_norm] at this; dsimp [r₂] at this; linarith⟩
    have h_cmp := le_on_annulus_of_le_spheres (by rw [finrank_euclideanSpace_fin]; omega)
      (hv.mono (hA_sub_cb.trans hcb_sub_ext)).neg.subharmonicOn
      (hv.continuousOn.mono hcb_sub_ext).neg
      (hφ_harm_compl.mono (hA_sub_cb.trans hcb_sub_compl)).neg
      (hφ_harm_compl.continuousOn.mono hcb_sub_compl).neg h_sph_r₂ h_sph_R hy₀_mem_A
    have hφ_le_vy₀ : φ y₀ ≤ v y₀ := neg_le_neg_iff.mp h_cmp
    have hφ_eval : φ y₀ = m * (1 - (2 : ℝ) ^ (2 - n)) := by
      have hy₀_r₂ : ‖y₀‖ = 2 * r₂ := by rw [hy₀_norm]; dsimp [r₂]; ring
      dsimp [φ]; rw [hy₀_r₂, Real.mul_rpow two_pos.le hr₂_pos.le]
      calc m - m * r₂ ^ (n - 2) * ((2 : ℝ) ^ (2 - n) * r₂ ^ (2 - n))
          = m - m * (2 : ℝ) ^ (2 - n) * (r₂ ^ (n - 2) * r₂ ^ (2 - n)) := by ring
        _ = m * (1 - (2 : ℝ) ^ (2 - n)) := by rw [hrpow_cancel]; ring
    have h2_le : (2 : ℝ) ^ (2 - n) ≤ 1 / 2 := by
      calc (2 : ℝ) ^ (2 - n) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    have hφ_y₀ : m / 2 ≤ φ y₀ := by rw [hφ_eval]; nlinarith
    have h_har := hsphere_harnack hR_ge y hy_sph y_min hy_min_sph
    nlinarith

private lemma exists_norm_le_of_tendsto_cocompact_zero {d : ℕ}
    {W : EuclideanSpace ℝ (Fin d) → ℝ} (hW_cont : Continuous W)
    (hW_zero : Tendsto W (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0)) :
    ∃ M_W : ℝ, ∀ y : EuclideanSpace ℝ (Fin d), ‖W y‖ ≤ M_W := by
  have hev : ∀ᶠ y in cocompact (EuclideanSpace ℝ (Fin d)), ‖W y‖ < 1 := by
    simpa using hW_zero.eventually (Metric.ball_mem_nhds 0 one_pos)
  rw [hasBasis_cocompact.eventually_iff] at hev
  obtain ⟨K, hK_cpt, hK_out⟩ := hev
  obtain ⟨M₀, hM₀⟩ := hK_cpt.bddAbove_image hW_cont.norm.continuousOn
  refine ⟨max M₀ 1, fun y ↦ ?_⟩
  by_cases hy : y ∈ K
  · exact (hM₀ (mem_image_of_mem _ hy)).trans (le_max_left _ _)
  · exact (hK_out hy).le.trans (le_max_right _ _)

private lemma exists_limit_and_decay_exterior_of_bdd {d : ℕ} (hd : 3 ≤ d) {r M_v : ℝ}
    (hr : 0 < r) (hMv_nn : 0 ≤ M_v) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_harm : HarmonicOnNhd v {y : EuclideanSpace ℝ (Fin d) | r⁻¹ < ‖y‖})
    (hv_nn : ∀ y : EuclideanSpace ℝ (Fin d), r⁻¹ < ‖y‖ → 0 ≤ v y)
    (hMv : ∀ y : EuclideanSpace ℝ (Fin d), 4 * r⁻¹ ≤ ‖y‖ → v y ≤ M_v) :
    ∃ (a C₁ : ℝ), 0 ≤ a ∧
      ∀ y : EuclideanSpace ℝ (Fin d), 12 * r⁻¹ ≤ ‖y‖ →
        |v y - a| ≤ C₁ * ‖y‖ ^ (2 - (d : ℝ)) := by
  let E_d := EuclideanSpace ℝ (Fin d)
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
  obtain ⟨_, -, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := E_d)
  obtain ⟨ψ, hψ_smooth, hψ_range, hψ_one, hψ_tsupp, -, -⟩ :=
    hcut 0 (by positivity : (0 : ℝ) ≤ 5 * r⁻¹) (by linarith : 5 * r⁻¹ < 6 * r⁻¹)
  let χ : E_d → ℝ := fun y ↦ 1 - ψ y
  let S₄ : Set E_d := {y : E_d | 4 * r⁻¹ < ‖y‖}
  have hχ_tsupp : tsupport χ ⊆ S₄ := fun y hy ↦ by
    by_contra hnot
    have hyn : ‖y‖ < 5 * r⁻¹ := by have : ‖y‖ ≤ 4 * r⁻¹ := le_of_not_gt hnot; linarith
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hy
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hyn)] with z hz
    simp [χ, hψ_one (ball_subset_closedBall hz)]
  have hS₄_sub : S₄ ⊆ {y : E_d | r⁻¹ < ‖y‖} := fun y hy ↦ by
    have : 4 * r⁻¹ < ‖y‖ := hy; change r⁻¹ < ‖y‖; linarith
  let V : E_d → ℝ := fun y ↦ χ y • v y
  have hV_smooth : ContDiff ℝ ∞ V :=
    (hv_harm.mono hS₄_sub).analyticOnNhd.contDiffOn_of_completeSpace
      |>.contDiff_smul_of_tsupport_subset (isOpen_lt continuous_const continuous_norm)
        (contDiff_const.sub hψ_smooth).contDiffOn hχ_tsupp
  have hV_bdd : ∀ y : E_d, ‖V y‖ ≤ M_v := fun y ↦ by
    by_cases hy4 : 4 * r⁻¹ ≤ ‖y‖
    · have hψy := hψ_range (mem_range_self y)
      have h2 := hv_nn y (by linarith); have h3 := hMv y hy4
      dsimp only [V, χ]; rw [Real.norm_eq_abs, smul_eq_mul,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hψy.2) h2)]
      nlinarith [sub_le_self 1 hψy.1]
    · have hχ0 : χ y = 0 := by
        simp [χ, hψ_one (mem_closedBall_zero_iff.mpr (by linarith : ‖y‖ ≤ 5 * r⁻¹))]
      simp [V, hχ0, hMv_nn]
  have hV_eq_v_nhds : ∀ {y : E_d}, 6 * r⁻¹ < ‖y‖ → V =ᶠ[𝓝 y] v := fun {y} hy ↦ by
    have hnot : y ∉ tsupport ψ := fun hmem ↦
      (not_le_of_gt hy) (mem_closedBall_zero_iff.mp (hψ_tsupp hmem))
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz; simp [V, χ, hz]
  let f : E_d → ℝ := fun y ↦ -Δ V y
  have hf_smooth : ContDiff ℝ (2 : ℕ∞) f :=
    (hV_smooth.laplacian (m := ((2 : ℕ∞) : WithTop ℕ∞)) (by simp)).neg
  have hf_supp : Function.support f ⊆ closedBall (0 : E_d) (6 * r⁻¹) := fun y hy ↦ by
    rw [mem_closedBall_zero_iff]; by_contra hnot
    have hy6 : 6 * r⁻¹ < ‖y‖ := lt_of_not_ge hnot
    have hΔV : Δ V y = Δ v y := (laplacian_congr_nhds (hV_eq_v_nhds hy6)).eq_of_nhds
    have hΔv0 : Δ v y = 0 := (hv_harm y (by linarith : r⁻¹ < ‖y‖)).2.eq_of_nhds
    exact hy (by simp [f, hΔV, hΔv0])
  have hf_cpt : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (6 * r⁻¹)) hf_supp
  let W : E_d → ℝ := TauCeti.newtonianKernel d ⋆ f
  have hW_c2 : ContDiff ℝ (2 : ℕ∞) W :=
    TauCeti.contDiff_newtonianKernel_convolution hf_smooth hf_cpt
  have hΔW : Δ W = Δ V := by
    have h := TauCeti.laplacian_newtonianKernel_convolution (by omega) (by omega)
      (hf_smooth.of_le le_rfl) hf_cpt
    ext y; simpa [f] using congrFun h y
  have hVW_harm : HarmonicOnNhd (V - W) univ := fun y _ ↦ by
    have hVc2 : ContDiffAt ℝ 2 V y := (hV_smooth.of_le (by simp)).contDiffAt
    have hWc2 : ContDiffAt ℝ 2 W y := (hW_c2.of_le le_rfl).contDiffAt
    refine ⟨hVc2.sub hWc2, (hVc2.laplacian_sub_nhds hWc2).trans (Eventually.of_forall fun z ↦ ?_)⟩
    simp [hΔW]
  have hW_zero : Tendsto W (cocompact E_d) (𝓝 0) :=
    TauCeti.tendsto_newtonianKernel_convolution_cocompact hd hf_cpt
  obtain ⟨M_W, hMW⟩ := exists_norm_le_of_tendsto_cocompact_zero hW_c2.continuous hW_zero
  let a : ℝ := (V - W) 0
  have hVW_eq_a : ∀ y : E_d, V y - W y = a := fun y ↦ hVW_harm.eq_of_norm_le_const
    (fun z ↦ (norm_sub_le (V z) (W z)).trans (add_le_add (hV_bdd z) (hMW z))) y 0
  have ha_nn : 0 ≤ a := by
    let e₀ : E_d := stdOrthonormalBasis ℝ E_d ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩
    have he₀ : ‖e₀‖ = 1 := (stdOrthonormalBasis ℝ E_d).norm_eq_one _
    let γ : ℕ → E_d := fun k ↦ ((k : ℝ) + 6 * r⁻¹ + 1) • e₀
    have hγ_norm : ∀ k : ℕ, ‖γ k‖ = (k : ℝ) + 6 * r⁻¹ + 1 := fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
    have hγ_cocompact : Tendsto γ atTop (cocompact E_d) := by
      rw [← Metric.cobounded_eq_cocompact]
      refine tendsto_norm_atTop_iff_cobounded.mp ?_
      rw [show (fun k : ℕ ↦ ‖γ k‖) = fun k : ℕ ↦ (k : ℝ) + 6 * r⁻¹ + 1 from funext hγ_norm]
      exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add
        tendsto_const_nhds
    have hVγ : Tendsto (V ∘ γ) atTop (𝓝 a) := by
      rw [show V ∘ γ = fun k ↦ a + W (γ k) from funext fun k ↦ by
        dsimp only [Function.comp_apply]; linarith [hVW_eq_a (γ k)]]
      simpa using tendsto_const_nhds.add (hW_zero.comp hγ_cocompact)
    refine ge_of_tendsto hVγ (Eventually.of_forall fun k ↦ ?_)
    have hk6 : 6 * r⁻¹ < ‖γ k‖ := by rw [hγ_norm]; linarith [Nat.cast_nonneg (α := ℝ) k]
    change 0 ≤ V (γ k); rw [(hV_eq_v_nhds hk6).eq_of_nhds]; exact hv_nn (γ k) (by linarith)
  let C₀ : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : E_d) 1))⁻¹ * ∫ t, ‖f t‖
  let C₁ : ℝ := C₀ * (1 / 2 : ℝ) ^ (2 - (d : ℝ))
  refine ⟨a, C₁, ha_nn, fun y hy12 ↦ ?_⟩
  have hy6 : 6 * r⁻¹ < ‖y‖ := by linarith
  have hVy : V y = v y := (hV_eq_v_nhds hy6).eq_of_nhds
  rw [show v y - a = W y by linarith [hVW_eq_a y], ← Real.norm_eq_abs]
  have hW_le := TauCeti.norm_newtonianKernel_convolution_le hd hf_supp hy6
  have hrpow_le : (‖y‖ - 6 * r⁻¹) ^ (2 - (d : ℝ)) ≤ (‖y‖ / 2) ^ (2 - (d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hdiv_rpow : (‖y‖ / 2) ^ (2 - (d : ℝ)) =
      (1 / 2 : ℝ) ^ (2 - (d : ℝ)) * ‖y‖ ^ (2 - (d : ℝ)) := by
    rw [show ‖y‖ / 2 = (1 / 2 : ℝ) * ‖y‖ by ring, Real.mul_rpow (by norm_num) (norm_nonneg y)]
  have hC₀_nn : 0 ≤ ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : E_d) 1))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (TauCeti.volume_real_unitBall_pos d).le)
  have hint_nn : 0 ≤ ∫ t, ‖f t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  calc ‖W y‖
      ≤ ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : E_d) 1))⁻¹ *
          (‖y‖ - 6 * r⁻¹) ^ (2 - (d : ℝ)) * ∫ t, ‖f t‖ := hW_le
    _ ≤ ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : E_d) 1))⁻¹ *
          ((‖y‖ / 2) ^ (2 - (d : ℝ))) * ∫ t, ‖f t‖ := by gcongr
    _ = C₁ * ‖y‖ ^ (2 - (d : ℝ)) := by rw [hdiv_rpow]; dsimp [C₁, C₀]; ring

private lemma exists_bocher_euclidean_zero_of_nonneg {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HarmonicOnNhd u (ball (0 : EuclideanSpace ℝ (Fin d)) r \ {0}))
    (hnn : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r \ {0}, 0 ≤ u x) :
    ∃ (a : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ), 0 ≤ a ∧
      HarmonicOnNhd H (ball (0 : EuclideanSpace ℝ (Fin d)) r) ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r \ {0},
        u x = a * ‖x‖ ^ (2 - (d : ℝ)) + H x := by
  let E_d := EuclideanSpace ℝ (Fin d)
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
  let v : E_d → ℝ := kelvinTransform u
  have hv_harm : HarmonicOnNhd v {y : E_d | r⁻¹ < ‖y‖} := fun y hy ↦ by
    have hy_gt : r⁻¹ < ‖y‖ := hy
    have hy0 : y ≠ 0 := norm_pos_iff.mp (hrinv.trans hy_gt)
    refine (harmonicAt_kelvinTransform_iff hy0).mpr (hu _ ⟨?_, by simp [hy0]⟩)
    rw [mem_ball_zero_iff, norm_inversion_zero_one]; exact inv_lt_of_inv_lt₀ hr hy_gt
  have hv_nn : ∀ y : E_d, r⁻¹ < ‖y‖ → 0 ≤ v y := fun y hy ↦ by
    have hy0 : y ≠ 0 := norm_pos_iff.mp (hrinv.trans hy)
    dsimp only [v]; rw [kelvinTransform_of_ne_zero u hy0, smul_eq_mul]
    refine mul_nonneg (Real.rpow_nonneg (norm_nonneg y) _) (hnn _ ⟨?_, by simp [hy0]⟩)
    rw [mem_ball_zero_iff, norm_inversion_zero_one]; exact inv_lt_of_inv_lt₀ hr hy
  obtain ⟨M_v, hMv_nn, hMv⟩ := exists_upper_bound_exterior_of_nonneg hd hr hv_harm hv_nn
  obtain ⟨a, C₁, ha_nn, hv_sub_a_le⟩ :=
    exists_limit_and_decay_exterior_of_bdd hd hr hMv_nn hv_harm hv_nn hMv
  let rem : E_d → ℝ := fun x ↦ u x - a * ‖x‖ ^ (2 - (d : ℝ))
  have hrem_harm : HarmonicOnNhd rem (ball (0 : E_d) r \ {0}) := by
    have h := (harmonicOnNhd_norm_rpow_two_sub_finrank (E := E_d)).const_smul (c := a)
    dsimp only [E_d] at h ⊢; rw [finrank_euclideanSpace_fin] at h
    exact hu.sub (h.mono fun _ hx ↦ hx.2)
  have hrem_bdd : rem =O[𝓝[≠] (0 : E_d)] fun _ : E_d ↦ (1 : ℝ) := by
    refine IsBigO.of_bound C₁ ?_
    let δ₀ : ℝ := (12 * r⁻¹)⁻¹
    have hδ₀ : 0 < δ₀ := inv_pos.mpr (by positivity)
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ₀)),
      self_mem_nhdsWithin] with x hx_ball hx0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hx_lt : ‖x‖ < δ₀ := by simpa using hx_ball
    let y : E_d := inversion (0 : E_d) 1 x
    have hy_norm : ‖y‖ = ‖x‖⁻¹ := norm_inversion_zero_one x
    have hy12 : 12 * r⁻¹ ≤ ‖y‖ := by
      rw [hy_norm]; exact (le_inv_comm₀ hx_pos (by positivity)).mp hx_lt.le
    have hux : u x = ‖x‖ ^ (2 - (d : ℝ)) * v y := by
      have hkk := kelvinTransform_kelvinTransform_of_ne_zero u hx0
      rw [kelvinTransform_of_ne_zero v hx0, finrank_euclideanSpace_fin, smul_eq_mul] at hkk
      exact hkk.symm
    have hrem_x : rem x = ‖x‖ ^ (2 - (d : ℝ)) * (v y - a) := by dsimp [rem]; rw [hux]; ring
    have hrpow_cancel : ‖x‖ ^ (2 - (d : ℝ)) * ‖y‖ ^ (2 - (d : ℝ)) = 1 := by
      rw [hy_norm, Real.inv_rpow hx_pos.le,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hx_pos (2 - (d : ℝ))).ne']
    rw [Real.norm_eq_abs, norm_one, mul_one, hrem_x, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hx_pos (2 - (d : ℝ)))]
    calc ‖x‖ ^ (2 - (d : ℝ)) * |v y - a|
        ≤ ‖x‖ ^ (2 - (d : ℝ)) * (C₁ * ‖y‖ ^ (2 - (d : ℝ))) :=
          mul_le_mul_of_nonneg_left (hv_sub_a_le y hy12) (Real.rpow_nonneg hx_pos.le _)
      _ = C₁ * (‖x‖ ^ (2 - (d : ℝ)) * ‖y‖ ^ (2 - (d : ℝ))) := by ring
      _ = C₁ := by rw [hrpow_cancel, mul_one]
  obtain ⟨H, hH_harm, hH_eq⟩ :=
    hrem_harm.exists_harmonicOnNhd_ball_of_isBigO_one (by simpa [E_d] using hd) hr hrem_bdd
  refine ⟨a, H, ha_nn, hH_harm, fun x hx ↦ ?_⟩
  have hsub := hH_eq hx; dsimp [rem] at hsub; linarith

end BocherEuclidean

section BocherGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Bôcher's theorem (nonnegative form)**: if $\dim_{\mathbb{R}} E \ge 3$, $r > 0$, and
$u : E \to \mathbb{R}$ is harmonic and nonnegative on the punctured ball
$B(c, r) \setminus \{c\}$, then there exist a nonnegative constant $a \ge 0$ and a function
$H : E \to \mathbb{R}$ harmonic on $B(c, r)$ such that
$u(x) = a \|x - c\|^{2 - \dim_{\mathbb{R}} E} + H(x)$ for all $x \in B(c, r) \setminus \{c\}$. -/
theorem HarmonicOnNhd.exists_bocher_decomposition_of_nonneg
    {u : E → ℝ} {c : E} {r : ℝ} (hu : HarmonicOnNhd u (ball c r \ {c}))
    (hdim : 3 ≤ Module.finrank ℝ E) (hr : 0 < r) (hnn : ∀ x ∈ ball c r \ {c}, 0 ≤ u x) :
    ∃ (a : ℝ) (H : E → ℝ), 0 ≤ a ∧ HarmonicOnNhd H (ball c r) ∧
      ∀ x ∈ ball c r \ {c},
        u x = a * ‖x - c‖ ^ (2 - (Module.finrank ℝ E : ℝ)) + H x := by
  let d : ℕ := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  let u₁ : E → ℝ := fun z ↦ u (z + c)
  have hpre₁ : (fun z : E ↦ z + c) ⁻¹' (ball c r \ {c}) = ball (0 : E) r \ {0} := by
    ext z; simp [mem_ball, dist_eq_norm]
  have hu₁ : HarmonicOnNhd u₁ (ball (0 : E) r \ {0}) :=
    hpre₁ ▸ (TauCeti.harmonicOnNhd_comp_add_right_iff c).mpr hu
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := u₁ ∘ e.symm
  have hpre₀ : e.symm ⁻¹' (ball (0 : E) r \ {0}) =
      ball (0 : EuclideanSpace ℝ (Fin d)) r \ {0} := by
    ext y; simp [mem_ball, dist_zero_right]
  have hu₀ : HarmonicOnNhd u₀ (ball (0 : EuclideanSpace ℝ (Fin d)) r \ {0}) :=
    hpre₀ ▸ (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff e.symm).mpr hu₁
  have hnn₀ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r \ {0}, 0 ≤ u₀ y := fun y hy ↦
    hnn (e.symm y + c) ⟨by simpa [mem_ball, dist_eq_norm] using hy.1, by
      rw [mem_singleton_iff, add_eq_right, e.symm.map_eq_zero_iff]; exact hy.2⟩
  obtain ⟨a, H₀, ha_nn, hH₀_harm, hH₀_eq⟩ :=
    exists_bocher_euclidean_zero_of_nonneg hdim hr hu₀ hnn₀
  let H₁ : E → ℝ := H₀ ∘ e
  have hpre_e : e ⁻¹' ball (0 : EuclideanSpace ℝ (Fin d)) r = ball (0 : E) r := by
    ext z; simp [mem_ball, dist_zero_right]
  have hH₁_harm : HarmonicOnNhd H₁ (ball (0 : E) r) :=
    hpre_e ▸ (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff e).mpr hH₀_harm
  let H : E → ℝ := fun x ↦ H₁ (x - c)
  have hH_harm : HarmonicOnNhd H (ball c r) := by
    have hpre_ball : (fun x : E ↦ x + -c) ⁻¹' ball (0 : E) r = ball c r := by
      ext x; simp [mem_ball, dist_eq_norm, sub_eq_add_neg]
    simpa [H, sub_eq_add_neg, hpre_ball] using
      (TauCeti.harmonicOnNhd_comp_add_right_iff (-c)).mpr hH₁_harm
  refine ⟨a, H, ha_nn, hH_harm, fun x hx ↦ ?_⟩
  have hy_mem : e (x - c) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r \ {0} :=
    ⟨by rw [mem_ball_zero_iff, e.norm_map]; simpa [mem_ball, dist_eq_norm] using hx.1,
     by rw [mem_singleton_iff, e.map_eq_zero_iff]; exact sub_ne_zero.mpr hx.2⟩
  have heq := hH₀_eq (e (x - c)) hy_mem
  dsimp only [u₀, u₁, Function.comp_apply] at heq
  rw [e.symm_apply_apply, sub_add_cancel, e.norm_map] at heq
  exact heq

/-- **Bôcher's theorem (lower-bounded form)**: if $\dim_{\mathbb{R}} E \ge 3$, $r > 0$, and
$u : E \to \mathbb{R}$ is harmonic and bounded below on $B(c, r) \setminus \{c\}$, then there
exist a nonnegative constant $a \ge 0$ and a function $H : E \to \mathbb{R}$ harmonic on $B(c, r)$
such that $u(x) = a \|x - c\|^{2 - \dim_{\mathbb{R}} E} + H(x)$ for all
$x \in B(c, r) \setminus \{c\}$. -/
theorem HarmonicOnNhd.exists_bocher_decomposition_of_bddBelow
    {u : E → ℝ} {c : E} {r : ℝ} (hu : HarmonicOnNhd u (ball c r \ {c}))
    (hdim : 3 ≤ Module.finrank ℝ E) (hr : 0 < r)
    (hbdd : ∃ K : ℝ, ∀ x ∈ ball c r \ {c}, K ≤ u x) :
    ∃ (a : ℝ) (H : E → ℝ), 0 ≤ a ∧ HarmonicOnNhd H (ball c r) ∧
      ∀ x ∈ ball c r \ {c},
        u x = a * ‖x - c‖ ^ (2 - (Module.finrank ℝ E : ℝ)) + H x := by
  obtain ⟨K, hK⟩ := hbdd
  obtain ⟨a, H₀, ha, hH₀, heq⟩ :=
    (hu.sub (harmonicOnNhd_const K)).exists_bocher_decomposition_of_nonneg hdim hr
      (fun x hx ↦ sub_nonneg.mpr (hK x hx))
  refine ⟨a, fun x ↦ H₀ x + K, ha, hH₀.add (harmonicOnNhd_const K), fun x hx ↦ ?_⟩
  have h := heq x hx
  dsimp at h
  linarith

/-- **Uniqueness of the Bôcher decomposition**: if $\dim_{\mathbb{R}} E \ge 3$, $r > 0$,
$H_1, H_2 : E \to \mathbb{R}$ are harmonic on $B(c, r)$, and
$a_1 \|x - c\|^{2 - \dim_{\mathbb{R}} E} + H_1(x) =
  a_2 \|x - c\|^{2 - \dim_{\mathbb{R}} E} + H_2(x)$ on $B(c, r) \setminus \{c\}$, then $a_1 = a_2$
and $H_1 = H_2$ throughout $B(c, r)$. -/
theorem HarmonicOnNhd.eq_and_eqOn_of_bocher_decomposition
    {H₁ H₂ : E → ℝ} {c : E} {r a₁ a₂ : ℝ}
    (hH₁ : HarmonicOnNhd H₁ (ball c r)) (hH₂ : HarmonicOnNhd H₂ (ball c r))
    (hdim : 3 ≤ Module.finrank ℝ E) (hr : 0 < r)
    (heq : ∀ x ∈ ball c r \ {c},
      a₁ * ‖x - c‖ ^ (2 - (Module.finrank ℝ E : ℝ)) + H₁ x =
        a₂ * ‖x - c‖ ^ (2 - (Module.finrank ℝ E : ℝ)) + H₂ x) :
    a₁ = a₂ ∧ EqOn H₁ H₂ (ball c r) := by
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn3 : 3 ≤ n := by dsimp [n]; exact_mod_cast hdim
  have ha_eq : a₁ = a₂ := by
    let e₀ : E := stdOrthonormalBasis ℝ E ⟨0, by omega⟩
    have he₀ : ‖e₀‖ = 1 := (stdOrthonormalBasis ℝ E).norm_eq_one _
    let γ : ℝ → E := fun t ↦ c + t • e₀
    have hγ_cont : ContinuousAt γ 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hγ0 : γ 0 = c := by simp [γ]
    have hc_mem : c ∈ ball c r := mem_ball_self hr
    have hcont₁ : ContinuousAt H₁ c := hH₁.continuousOn.continuousAt (isOpen_ball.mem_nhds hc_mem)
    have hcont₂ : ContinuousAt H₂ c := hH₂.continuousOn.continuousAt (isOpen_ball.mem_nhds hc_mem)
    let φ : ℝ → ℝ := fun t ↦ (H₂ (γ t) - H₁ (γ t)) * t ^ (n - 2)
    have hφ_cont : ContinuousAt φ 0 :=
      (((hγ0 ▸ hcont₂).comp hγ_cont).sub ((hγ0 ▸ hcont₁).comp hγ_cont)).mul
        (Real.continuousAt_rpow_const 0 (n - 2) (Or.inr (by linarith)))
    have hφ0 : φ 0 = 0 := by simp [φ, Real.zero_rpow (by linarith : n - 2 ≠ 0)]
    have hlim_zero : Tendsto φ (𝓝[Ioo 0 r] 0) (𝓝 0) :=
      (hφ0 ▸ hφ_cont.tendsto).mono_left nhdsWithin_le_nhds
    have hφ_const : φ =ᶠ[𝓝[Ioo 0 r] 0] fun _ ↦ a₁ - a₂ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hnorm : ‖γ t - c‖ = t := by
        simp [γ, norm_smul, Real.norm_of_nonneg ht.1.le, he₀]
      have hmem : γ t ∈ ball c r \ {c} :=
        ⟨by rw [mem_ball, dist_eq_norm, hnorm]; exact ht.2, fun hEq ↦ by
          have : ‖γ t - c‖ = 0 := by rw [mem_singleton_iff.mp hEq, sub_self, norm_zero]
          linarith [ht.1]⟩
      have hxt := heq (γ t) hmem; rw [hnorm] at hxt
      have hrpow : t ^ (2 - n) * t ^ (n - 2) = 1 := by
        rw [← Real.rpow_add ht.1, show 2 - n + (n - 2) = 0 by ring, Real.rpow_zero]
      dsimp [φ]
      calc (H₂ (γ t) - H₁ (γ t)) * t ^ (n - 2)
          = ((a₁ - a₂) * t ^ (2 - n)) * t ^ (n - 2) := by congr 1; linarith
        _ = (a₁ - a₂) * (t ^ (2 - n) * t ^ (n - 2)) := by ring
        _ = a₁ - a₂ := by rw [hrpow, mul_one]
    have hne : (𝓝[Ioo 0 r] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hr.ne]; exact left_mem_Icc.mpr hr.le)
    exact sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.congr' hφ_const.symm) hlim_zero)
  refine ⟨ha_eq, hH₁.eqOn_ball_of_eqOn_diff_singleton hH₂ (by omega) fun x hx ↦
    add_left_cancel (ha_eq ▸ heq x hx)⟩

end BocherGeneral

/-! ### 3. Asymptotic and Dimensional Sharpness Witnesses -/

section SharpnessWitnesses

/-- **Three-dimensional non-removability and Bôcher sharpness witness**: on
`EuclideanSpace ℝ (Fin 3)`, the function $u(x) = \|x\|^{-1}$ is strictly positive and harmonic on
$B(0, 1) \setminus \{0\}$, satisfies the big-$O$ bound $u(x) = O(\|x\|^{2 - 3})$ as $x \to 0$, is
unbounded above on $B(0, 1) \setminus \{0\}$, and admits no harmonic extension across $0$. -/
theorem exists_pos_harmonicOnNhd_punctured_ball_not_bddAbove :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      HarmonicOnNhd u (ball 0 1 \ {0}) ∧
      (∀ x ∈ ball 0 1 \ {0}, 0 < u x) ∧
      u =O[𝓝[≠] (0 : EuclideanSpace ℝ (Fin 3))]
        (fun x ↦ ‖x‖ ^ (2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ))) ∧
      ¬ BddAbove (u '' (ball 0 1 \ {0})) ∧
      ¬ ∃ H : EuclideanSpace ℝ (Fin 3) → ℝ,
          HarmonicOnNhd H (ball 0 1) ∧ EqOn u H (ball 0 1 \ {0}) := by
  let E₃ := EuclideanSpace ℝ (Fin 3)
  let u : E₃ → ℝ := fun x ↦ ‖x‖ ^ (-1 : ℝ)
  have hu_eq : u = fun x : E₃ ↦ ‖x‖ ^ (2 - (Module.finrank ℝ E₃ : ℝ)) := by
    ext x; dsimp only [E₃]; rw [finrank_euclideanSpace_fin]; norm_num [u]
  let e₀ : E₃ :=
    stdOrthonormalBasis ℝ E₃ ⟨0, by dsimp [E₃]; rw [finrank_euclideanSpace_fin]; omega⟩
  have he₀ : ‖e₀‖ = 1 := (stdOrthonormalBasis ℝ E₃).norm_eq_one _
  refine ⟨u, hu_eq ▸ harmonicOnNhd_norm_rpow_two_sub_finrank.mono fun _ hx ↦ hx.2,
    fun x hx ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr hx.2) (-1),
    hu_eq ▸ isBigO_refl u _, ?_, ?_⟩
  · rintro ⟨M, hM⟩
    let B : ℝ := max M 1 + 1
    have hB_gt1 : 1 < B := by dsimp [B]; linarith [le_max_right M 1]
    have ht_pos : 0 < B⁻¹ := inv_pos.mpr (zero_lt_one.trans hB_gt1)
    let x : E₃ := B⁻¹ • e₀
    have hx_norm : ‖x‖ = B⁻¹ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
    have hx_mem : x ∈ ball (0 : E₃) 1 \ {0} :=
      ⟨mem_ball_zero_iff.mpr (hx_norm ▸ inv_lt_one_of_one_lt₀ hB_gt1),
       norm_ne_zero_iff.mp (by rw [hx_norm]; exact ht_pos.ne')⟩
    have hux : u x = B := by dsimp [u]; rw [hx_norm, Real.rpow_neg_one, inv_inv]
    have hle : B ≤ M := hux ▸ hM (mem_image_of_mem u hx_mem)
    dsimp [B] at hle; linarith [le_max_left M 1]
  · rintro ⟨H, hH_harm, hH_eq⟩
    obtain ⟨δ, hδ_pos, hδ_le⟩ := Metric.continuousAt_iff.mp
      (hH_harm.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))) 1 one_pos
    let B : ℝ := |H 0| + 2
    have hB_pos : 0 < B := by positivity
    let t : ℝ := min (min (δ / 2) (1 / 2)) B⁻¹
    have ht_pos : 0 < t := lt_min (lt_min (half_pos hδ_pos) (by norm_num)) (inv_pos.mpr hB_pos)
    have ht_lt_δ : t < δ :=
      (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    have ht_lt1 : t < 1 :=
      (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
    let x : E₃ := t • e₀
    have hx_norm : ‖x‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
    have hx_mem : x ∈ ball (0 : E₃) 1 \ {0} :=
      ⟨mem_ball_zero_iff.mpr (by rw [hx_norm]; exact ht_lt1),
       norm_ne_zero_iff.mp (by rw [hx_norm]; exact ht_pos.ne')⟩
    have hdist_H : |H x - H 0| < 1 := by
      simpa [Real.dist_eq] using hδ_le (by simpa [dist_zero_right, hx_norm] using ht_lt_δ)
    have hHx_lower : B ≤ H x := by
      rw [← hH_eq hx_mem]; dsimp [u]; rw [hx_norm, Real.rpow_neg_one]
      exact (le_inv_comm₀ ht_pos hB_pos).mp (min_le_right _ _)
    dsimp [B] at hHx_lower; linarith [(abs_lt.mp hdist_H).2, le_abs_self (H 0)]

/-- **Two-dimensional logarithmic sharpness witness**: on `EuclideanSpace ℝ (Fin 2)`, the function
$u(x) = -\log \|x\|$ is strictly positive and harmonic on $B(0, 1) \setminus \{0\}$, yet admits no
decomposition of the power form
$u(x) = a \|x\|^{2 - \dim_{\mathbb{R}} \mathbb{R}^2} + H(x)$ with $H$ harmonic on $B(0, 1)$. -/
theorem exists_pos_harmonicOnNhd_punctured_ball_finrank_two :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      HarmonicOnNhd u (ball 0 1 \ {0}) ∧
      (∀ x ∈ ball 0 1 \ {0}, 0 < u x) ∧
      ¬ ∃ (a : ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ),
          HarmonicOnNhd H (ball 0 1) ∧
          ∀ x ∈ ball 0 1 \ {0},
            u x = a * ‖x‖ ^ (2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) + H x := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let u : E₂ → ℝ := fun x ↦ -Real.log ‖x‖
  have hfin2 : Module.finrank ℝ E₂ = 2 := by dsimp [E₂]; exact finrank_euclideanSpace_fin
  have hu_harm : HarmonicOnNhd u (ball (0 : E₂) 1 \ {0}) := by
    rw [show u = -fun y : E₂ ↦ Real.log ‖y - 0‖ from funext fun x ↦ by simp [u]]
    exact (TauCeti.harmonicOnNhd_log_norm_sub_of_finrank_eq_two hfin2 (0 : E₂)).neg.mono
      fun _ hx ↦ hx.2
  refine ⟨u, hu_harm, fun x hx ↦ neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hx.2)
    (by simpa using hx.1)), ?_⟩
  rintro ⟨a, H, hH_harm, hH_eq⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := Metric.continuousAt_iff.mp
    (hH_harm.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))) 1 one_pos
  let B : ℝ := |a| + |H 0| + 2
  let t : ℝ := min (min (δ / 2) (1 / 2)) (Real.exp (-B))
  have ht_pos : 0 < t := lt_min (lt_min (half_pos hδ_pos) (by norm_num)) (Real.exp_pos (-B))
  have ht_lt_δ : t < δ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
  have ht_lt1 : t < 1 :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  let e₀ : E₂ := stdOrthonormalBasis ℝ E₂ ⟨0, by rw [hfin2]; omega⟩
  have he₀ : ‖e₀‖ = 1 := (stdOrthonormalBasis ℝ E₂).norm_eq_one _
  let x : E₂ := t • e₀
  have hx_norm : ‖x‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
  have hx_mem : x ∈ ball (0 : E₂) 1 \ {0} :=
    ⟨mem_ball_zero_iff.mpr (by rw [hx_norm]; exact ht_lt1),
     norm_ne_zero_iff.mp (by rw [hx_norm]; exact ht_pos.ne')⟩
  have hdist_H : |H x - H 0| < 1 := by
    simpa [Real.dist_eq] using hδ_le (by simpa [dist_zero_right, hx_norm] using ht_lt_δ)
  have hux_eq : u x = a + H x := by
    have h := hH_eq x hx_mem; rw [hfin2] at h; norm_num at h; exact h
  have hlog_le : Real.log t ≤ -B := (Real.log_le_iff_le_exp ht_pos).mpr (min_le_right _ _)
  have hux_lower : B ≤ u x := by dsimp [u]; rw [hx_norm]; linarith
  dsimp [B] at hux_lower
  linarith [hux_eq, (abs_lt.mp hdist_H).2, le_abs_self a, le_abs_self (H 0)]

end SharpnessWitnesses

end InnerProductSpace
