module

public import PaperLib.Analysis.PDE.SemilinearNeumannProof.UnboundedLinearSolver
public import PaperLib.Analysis.PDE.SemilinearNeumannProof.UnboundedMaxPrinciple
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.ParabolicInterpolation

import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy

/-!
# Global Semilinear Parabolic Neumann Picard Solver and Interior Hölder Bootstrap

This module builds the smooth-data semilinear solver and the uniform interior-in-time Hölder
estimate on arbitrary (possibly unbounded) $C^{3,\alpha}$ defining-function domains
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$):

1. **Global-slice parabolic $\varepsilon$-interpolation**
   (`parabolicHolderNorm_le_eps_interp_global`): for $0 < \delta' < 1/2$, any
   $v \in C^{2+\delta', 1+\delta'/2}(\overline{Q_S})$ bounded by $B_0$ on $\overline{Q_S}$ with
   global $\mathbb{R}^d$ spatial gradient bound $G_{\max}$ satisfies
   $\|v\|_{C^{\delta',\delta'/2}(\overline{Q_S})} \le \varepsilon \max(G_{\max},
   \|v\|_{C^{2+\delta',1+\delta'/2}}) + 20 \varepsilon^{-1} B_0$ for all $\varepsilon \in (0, 1]$,
   via the mean-value theorem on straight segments in $\mathbb{R}^d$ (requiring no domain convexity
   or boundedness).
2. **Nemytskii composition in $C^{\delta',\delta'/2}$** (`memParabolicHolder_comp_nonlin`):
   for a globally bounded, $C^\alpha$-in-$x$, Lipschitz-in-$r$ nonlinearity $G(x, r)$ and
   $0 < \delta' \le \alpha < 1$, composition $p \mapsto G(p.\mathrm{space}, v(p))$ maps
   $C^{\delta',\delta'/2}(\overline{Q_S})$ into itself with an explicit affine norm bound.
3. **Global-in-time Picard existence for smooth compatible data**
   (`exists_smooth_semilinear_neumann_solution`): running the linear Neumann solver
   `exists_unbounded_parabolic_neumann_solver` directly on $[0, T']$, uniform $C^0$ bounds and
   $e^{-\lambda t}$-weighted $C^0$ contraction from `abs_le_of_parabolic_neumann_subsolution`
   combined with $\varepsilon$-interpolation give uniform $C^{2+\delta'}$ bounds and a global
   $C^{2+\delta', 1+\delta'/2}$ classical semilinear solution with global $\mathbb{R}^d$ $C^2_b$
   slices.

## Main declarations

* `PaperLib.PDE.parabolicHolderNorm_le_eps_interp_global`
* `PaperLib.PDE.memParabolicHolder_comp_nonlin`
* `PaperLib.PDE.parabolicHolderNorm_timeCutoff_mul_shift_le`
* `PaperLib.PDE.exists_smooth_semilinear_neumann_solution`

## References

* A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964.
* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear Equations
  of Parabolic Type*, AMS Translations of Mathematical Monographs 23, 1968.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap TauCeti ParabolicSpaceTime
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian

open TauCeti.PDE

namespace PaperLib.PDE

/-! ### Section 1: Global-Slice Parabolic Interpolation and Nemytskii Composition -/

section GlobalInterpolationAndComposition

private lemma norm_fderiv_eq_norm_gradient' {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

private lemma spatial_lipschitz_of_global_grad {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : ℝ} (_hG : 0 ≤ G) (hf : ContDiff ℝ 1 f)
    (hgrad : ∀ z : EuclideanSpace ℝ (Fin d), ‖gradient f z‖ ≤ G)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |f x - f y| ≤ G * ‖x - y‖ := by
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := f) (C := G)
    (fun z _ ↦ hf.differentiable one_ne_zero z)
    (fun z _ ↦ by rw [norm_fderiv_eq_norm_gradient']; exact hgrad z)
    (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using hmv

/-- **Global-slice parabolic $\varepsilon$-interpolation** ($0 < \delta' < 1/2$): for any
(possibly unbounded) domain $\Omega \subseteq \mathbb{R}^d$, any $S > 0$, any
$v \in C^{2+\delta', 1+\delta'/2}(\overline{Q_S})$ bounded by $B_0$ on $\overline{Q_S}$ and
satisfying a global $\mathbb{R}^d$ spatial gradient bound $\|\nabla_x v(z, t)\| \le G_{\max}$,
and any $\varepsilon \in (0, 1]$,
$\|v\|_{C^{\delta',\delta'/2}(\overline{Q_S})} \le
  \varepsilon \max(G_{\max}, \|v\|_{C^{2+\delta',1+\delta'/2}(\overline{Q_S})})
  + 20 \varepsilon^{-1} B_0$. -/
theorem parabolicHolderNorm_le_eps_interp_global {d : ℕ} {δ' S B₀ G_max ε : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hδ'0 : 0 < δ') (hδ'half : δ' < 1 / 2) (hS : 0 < S)
    (hB₀ : 0 ≤ B₀) (hG : 0 ≤ G_max) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {v : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hv : MemParabolicC21Holder δ' Ω S v)
    (hsup : ∀ p ∈ closure (parabolicCylinder Ω S), |v p| ≤ B₀)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) S, ∀ z : EuclideanSpace ℝ (Fin d),
      ‖gradient (fun y ↦ v (ofCoords y t)) z‖ ≤ G_max) :
    parabolicHolderNorm δ' Ω S v ≤
      ε * max G_max (parabolicC21HolderNorm δ' Ω S v) + 20 * ε⁻¹ * B₀ := by
  set M₂ := parabolicC21HolderNorm δ' Ω S v
  have hM₂_nn : 0 ≤ M₂ := by
    rw [show M₂ = parabolicC21HolderNorm δ' Ω S v from rfl, parabolicC21HolderNorm_apply]
    exact ENNReal.toReal_nonneg
  set M_hi : ℝ := max G_max M₂
  have hMhi_nn : 0 ≤ M_hi := le_trans hG (le_max_left _ _)
  obtain ⟨_, _, _, hsp2, _, _, _, _, _, _⟩ := memParabolicC21Holder_iff.mp hv
  have htm_lip := time_lipschitz_of_memParabolicC21Holder hv
  set σ : ℝ := ε / 2
  have hσ_pos : 0 < σ := by dsimp [σ]; linarith
  have hσ_le1 : σ ≤ 1 := by dsimp [σ]; linarith
  have h1_le_inv : 1 ≤ σ⁻¹ := (one_le_inv₀ hσ_pos).mpr hσ_le1
  set B_sp : ℝ := G_max * σ + 2 * B₀ * σ⁻¹
  have hBsp_nn : 0 ≤ B_sp := by positivity
  have hsp_bound : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S,
      |v (ofCoords x t) - v (ofCoords y t)| ≤ B_sp * ‖x - y‖ ^ δ' := by
    intro x hx y hy t ht
    rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hd0 | hd_pos
    · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hd0.symm)
      subst hxy
      rw [sub_self, abs_zero, sub_self, norm_zero]
      exact mul_nonneg hBsp_nn (Real.rpow_nonneg le_rfl δ')
    · rcases le_or_gt ‖x - y‖ (σ ^ 2) with hd_le | hd_gt
      · have hexp1 : ‖x - y‖ = ‖x - y‖ ^ (1 - δ') * ‖x - y‖ ^ δ' := by
          conv_lhs => rw [← Real.rpow_one ‖x - y‖]
          rw [← Real.rpow_add hd_pos, sub_add_cancel]
        have hr1 : ‖x - y‖ ^ (1 - δ') ≤ (σ ^ 2) ^ (1 - δ') :=
          Real.rpow_le_rpow hd_pos.le hd_le (by linarith)
        have hr2 : (σ ^ 2) ^ (1 - δ') = σ ^ (2 - 2 * δ') := by
          rw [show (σ ^ 2 : ℝ) = σ ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hσ_pos.le]
          congr 1; ring
        have hr3 : σ ^ (2 - 2 * δ') ≤ σ := by
          conv_rhs => rw [← Real.rpow_one σ]
          exact Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le1 (by linarith)
        have hd_rpow : ‖x - y‖ ≤ σ * ‖x - y‖ ^ δ' := by
          calc ‖x - y‖ = ‖x - y‖ ^ (1 - δ') * ‖x - y‖ ^ δ' := hexp1
            _ ≤ σ * ‖x - y‖ ^ δ' := mul_le_mul_of_nonneg_right (hr1.trans (hr2 ▸ hr3))
                  (Real.rpow_nonneg hd_pos.le δ')
        have hlip := spatial_lipschitz_of_global_grad hG ((hsp2 t ht).of_le (by norm_num))
          (hgrad t ht) x y
        calc |v (ofCoords x t) - v (ofCoords y t)|
            ≤ G_max * ‖x - y‖ := hlip
          _ ≤ G_max * (σ * ‖x - y‖ ^ δ') := mul_le_mul_of_nonneg_left hd_rpow hG
          _ = G_max * σ * ‖x - y‖ ^ δ' := by ring
          _ ≤ B_sp * ‖x - y‖ ^ δ' := mul_le_mul_of_nonneg_right
              (by dsimp [B_sp]; linarith [show 0 ≤ 2 * B₀ * σ⁻¹ by positivity])
              (Real.rpow_nonneg hd_pos.le δ')
      · have hr1 : (σ ^ 2) ^ δ' ≤ ‖x - y‖ ^ δ' :=
          Real.rpow_le_rpow (sq_pos_of_pos hσ_pos).le hd_gt.le hδ'0.le
        have hinv1 : 1 ≤ σ⁻¹ * (σ ^ 2) ^ δ' := by
          have hr2 : (σ ^ 2) ^ δ' = σ ^ (2 * δ') := by
            rw [show (σ ^ 2 : ℝ) = σ ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hσ_pos.le]
          have hr3 : σ ^ (1 : ℝ) ≤ σ ^ (2 * δ') :=
            Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le1 (by linarith)
          rw [hr2]
          calc (1 : ℝ) = σ⁻¹ * σ := (inv_mul_cancel₀ hσ_pos.ne').symm
            _ = σ⁻¹ * σ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ ≤ σ⁻¹ * σ ^ (2 * δ') := mul_le_mul_of_nonneg_left hr3 (by positivity)
        have h2B : |v (ofCoords x t) - v (ofCoords y t)| ≤ 2 * B₀ := by
          have hxt := hsup (ofCoords x t) (by
            rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
            exact ⟨hx, ht⟩)
          have hyt := hsup (ofCoords y t) (by
            rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
            exact ⟨hy, ht⟩)
          linarith [abs_sub (v (ofCoords x t)) (v (ofCoords y t))]
        calc |v (ofCoords x t) - v (ofCoords y t)|
            ≤ 2 * B₀ * 1 := by linarith
          _ ≤ 2 * B₀ * (σ⁻¹ * (σ ^ 2) ^ δ') := mul_le_mul_of_nonneg_left hinv1 (by positivity)
          _ ≤ 2 * B₀ * (σ⁻¹ * ‖x - y‖ ^ δ') :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1 (by positivity))
                (by positivity)
          _ = 2 * B₀ * σ⁻¹ * ‖x - y‖ ^ δ' := by ring
          _ ≤ B_sp * ‖x - y‖ ^ δ' := mul_le_mul_of_nonneg_right
              (by dsimp [B_sp]; linarith [show 0 ≤ G_max * σ by positivity])
              (Real.rpow_nonneg hd_pos.le δ')
  set B_tm : ℝ := M₂ * σ + 2 * B₀ * σ⁻¹
  have hBtm_nn : 0 ≤ B_tm := by positivity
  have htm_bound : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S, ∀ s ∈ Icc (0 : ℝ) S,
      |v (ofCoords x t) - v (ofCoords x s)| ≤ B_tm * |t - s| ^ (δ' / 2) := by
    intro x hx t ht s hs
    rcases eq_or_lt_of_le (abs_nonneg (t - s)) with hd0 | hd_pos
    · have hts : t = s := sub_eq_zero.mp (abs_eq_zero.mp hd0.symm)
      subst hts
      rw [sub_self, abs_zero]
      exact mul_nonneg hBtm_nn (Real.rpow_nonneg (abs_nonneg _) (δ' / 2))
    · rcases le_or_gt |t - s| (σ ^ 4) with hd_le | hd_gt
      · have hexp1 : |t - s| = |t - s| ^ (1 - δ' / 2) * |t - s| ^ (δ' / 2) := by
          conv_lhs => rw [← Real.rpow_one |t - s|]
          rw [← Real.rpow_add hd_pos, sub_add_cancel]
        have hr1 : |t - s| ^ (1 - δ' / 2) ≤ (σ ^ 4) ^ (1 - δ' / 2) :=
          Real.rpow_le_rpow hd_pos.le hd_le (by linarith)
        have hr2 : (σ ^ 4) ^ (1 - δ' / 2) = σ ^ (4 - 2 * δ') := by
          rw [show (σ ^ 4 : ℝ) = σ ^ (4 : ℝ) by norm_num, ← Real.rpow_mul hσ_pos.le]
          congr 1; ring
        have hr3 : σ ^ (4 - 2 * δ') ≤ σ := by
          conv_rhs => rw [← Real.rpow_one σ]
          exact Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le1 (by linarith)
        have hd_rpow : |t - s| ≤ σ * |t - s| ^ (δ' / 2) := by
          calc |t - s| = |t - s| ^ (1 - δ' / 2) * |t - s| ^ (δ' / 2) := hexp1
            _ ≤ σ * |t - s| ^ (δ' / 2) := mul_le_mul_of_nonneg_right (hr1.trans (hr2 ▸ hr3))
                  (Real.rpow_nonneg hd_pos.le (δ' / 2))
        calc |v (ofCoords x t) - v (ofCoords x s)|
            ≤ M₂ * |t - s| := htm_lip x hx t ht s hs
          _ ≤ M₂ * (σ * |t - s| ^ (δ' / 2)) := mul_le_mul_of_nonneg_left hd_rpow hM₂_nn
          _ = M₂ * σ * |t - s| ^ (δ' / 2) := by ring
          _ ≤ B_tm * |t - s| ^ (δ' / 2) := mul_le_mul_of_nonneg_right
              (by dsimp [B_tm]; linarith [show 0 ≤ 2 * B₀ * σ⁻¹ by positivity])
              (Real.rpow_nonneg hd_pos.le (δ' / 2))
      · have hr1 : (σ ^ 4) ^ (δ' / 2) ≤ |t - s| ^ (δ' / 2) :=
          Real.rpow_le_rpow (pow_pos hσ_pos 4).le hd_gt.le (by positivity)
        have hinv1 : 1 ≤ σ⁻¹ * (σ ^ 4) ^ (δ' / 2) := by
          have hr2 : (σ ^ 4) ^ (δ' / 2) = σ ^ (2 * δ') := by
            rw [show (σ ^ 4 : ℝ) = σ ^ (4 : ℝ) by norm_num, ← Real.rpow_mul hσ_pos.le]
            congr 1; ring
          have hr3 : σ ^ (1 : ℝ) ≤ σ ^ (2 * δ') :=
            Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le1 (by linarith)
          rw [hr2]
          calc (1 : ℝ) = σ⁻¹ * σ := (inv_mul_cancel₀ hσ_pos.ne').symm
            _ = σ⁻¹ * σ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ ≤ σ⁻¹ * σ ^ (2 * δ') := mul_le_mul_of_nonneg_left hr3 (by positivity)
        have h2B : |v (ofCoords x t) - v (ofCoords x s)| ≤ 2 * B₀ := by
          have hxt := hsup (ofCoords x t) (by
            rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
            exact ⟨hx, ht⟩)
          have hxs := hsup (ofCoords x s) (by
            rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
            exact ⟨hx, hs⟩)
          linarith [abs_sub (v (ofCoords x t)) (v (ofCoords x s))]
        calc |v (ofCoords x t) - v (ofCoords x s)|
            ≤ 2 * B₀ * 1 := by linarith
          _ ≤ 2 * B₀ * (σ⁻¹ * (σ ^ 4) ^ (δ' / 2)) := mul_le_mul_of_nonneg_left hinv1 (by positivity)
          _ ≤ 2 * B₀ * (σ⁻¹ * |t - s| ^ (δ' / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1 (by positivity))
                (by positivity)
          _ = 2 * B₀ * σ⁻¹ * |t - s| ^ (δ' / 2) := by ring
          _ ≤ B_tm * |t - s| ^ (δ' / 2) := mul_le_mul_of_nonneg_right
              (by dsimp [B_tm]; linarith [show 0 ≤ M₂ * σ by positivity])
              (Real.rpow_nonneg hd_pos.le (δ' / 2))
  have hnorm_le := parabolicHolderNorm_le_of_spatial_and_time_rpow hδ'0 hS hB₀ hBsp_nn hBtm_nn
    (fun x hx t ht ↦ hsup (ofCoords x t) (by
      rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]; exact ⟨hx, ht⟩))
    hsp_bound htm_bound
  have hinv_eq : σ⁻¹ = 2 * ε⁻¹ := by dsimp [σ]; rw [inv_div, div_eq_mul_inv]
  have hhi_term : G_max * σ + M₂ * σ ≤ ε * M_hi := by
    have h1 : G_max ≤ M_hi := le_max_left _ _
    have h2 : M₂ ≤ M_hi := le_max_right _ _
    calc G_max * σ + M₂ * σ ≤ M_hi * σ + M_hi * σ :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hσ_pos.le)
            (mul_le_mul_of_nonneg_right h2 hσ_pos.le)
      _ = ε * M_hi := by dsimp [σ]; ring
  have hlo_term : B₀ + 2 * B₀ * σ⁻¹ + 2 * B₀ * σ⁻¹ ≤ 20 * ε⁻¹ * B₀ := by
    have hB_le : B₀ ≤ B₀ * σ⁻¹ := le_mul_of_one_le_right hB₀ h1_le_inv
    have h5 : B₀ + 2 * B₀ * σ⁻¹ + 2 * B₀ * σ⁻¹ ≤ 5 * (B₀ * σ⁻¹) := by linarith
    calc B₀ + 2 * B₀ * σ⁻¹ + 2 * B₀ * σ⁻¹
        ≤ 5 * (B₀ * (2 * ε⁻¹)) := by rwa [← hinv_eq]
      _ = 10 * ε⁻¹ * B₀ := by ring
      _ ≤ 20 * ε⁻¹ * B₀ := by
          have : 0 ≤ ε⁻¹ * B₀ := by positivity
          linarith
  calc parabolicHolderNorm δ' Ω S v
      ≤ B₀ + (B_sp + B_tm) := hnorm_le
    _ = (G_max * σ + M₂ * σ) + (B₀ + 2 * B₀ * σ⁻¹ + 2 * B₀ * σ⁻¹) := by dsimp [B_sp, B_tm]; ring
    _ ≤ ε * M_hi + 20 * ε⁻¹ * B₀ := add_le_add hhi_term hlo_term

/-- **Nemytskii composition in $C^{\delta',\delta'/2}(\overline{Q_S})$**: if $G(x, r)$ is globally
bounded by $M_G$ and satisfies $|G(x, r_1) - G(y, r_2)| \le L_G (\|x - y\|^\alpha + |r_1 - r_2|)$
with $0 < \delta' \le \alpha < 1$, then $p \mapsto G(p.\mathrm{space}, v(p))$ preserves
`MemParabolicHolder δ' Ω S` with an explicit affine norm bound. -/
theorem memParabolicHolder_comp_nonlin {d : ℕ} {α δ' S MG LG : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hδ'0 : 0 < δ') (hδ'α : δ' ≤ α) (hα1 : α < 1)
    (hMG : 0 ≤ MG) (hLG : 0 ≤ LG)
    {G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hG_bd : ∀ x r, |G x r| ≤ MG)
    (hG_lip : ∀ x y r₁ r₂, |G x r₁ - G y r₂| ≤ LG * (‖x - y‖ ^ α + |r₁ - r₂|))
    {v : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hv : MemParabolicHolder δ' Ω S v) :
    MemParabolicHolder δ' Ω S (fun p ↦ G p.space (v p)) ∧
      parabolicHolderNorm δ' Ω S (fun p ↦ G p.space (v p)) ≤
        MG + (LG + 2 * MG) + LG * parabolicHolderNorm δ' Ω S v := by
  have hδ'1 : δ' < 1 := lt_of_le_of_lt hδ'α hα1
  set M_v := parabolicHolderNorm δ' Ω S v
  have hMv_nn : 0 ≤ M_v := by
    rw [show M_v = parabolicHolderNorm δ' Ω S v from rfl, parabolicHolderNorm_apply]
    exact ENNReal.toReal_nonneg
  have hcont_v : ContinuousOn v (closure (parabolicCylinder Ω S)) :=
    (memParabolicHolder_iff.mp hv).2.2.1
  have hcont_G : ContinuousOn (fun p ↦ G p.space (v p)) (closure (parabolicCylinder Ω S)) := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    have hLG1_pos : 0 < LG + 1 := by linarith
    set η_r : ℝ := ε / (2 * (LG + 1))
    have hηr_pos : 0 < η_r := by positivity
    obtain ⟨δ_v, hδv_pos, hδv⟩ := Metric.continuousOn_iff.mp hcont_v p hp η_r hηr_pos
    set η_x : ℝ := (ε / (2 * (LG + 1))) ^ (1 / α)
    have hα_pos : 0 < α := lt_of_lt_of_le hδ'0 hδ'α
    have hηx_pos : 0 < η_x := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨min δ_v η_x, lt_min hδv_pos hηx_pos, fun q hq hdist ↦ ?_⟩
    have hdist_v : dist q p < δ_v := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdist_x : dist q p < η_x := lt_of_lt_of_le hdist (min_le_right _ _)
    have hv_lt : |v q - v p| < η_r := by
      simpa only [Real.dist_eq] using hδv q hq hdist_v
    have hsp_le : ‖q.space - p.space‖ ≤ dist q p := by
      rw [← dist_eq_norm]
      have h1 := ParabolicSpaceTime.edist_space_le q p
      rwa [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1
    have hsp_lt : ‖q.space - p.space‖ < η_x := lt_of_le_of_lt hsp_le hdist_x
    have hsp_rpow : ‖q.space - p.space‖ ^ α < ε / (2 * (LG + 1)) := by
      calc ‖q.space - p.space‖ ^ α
          < η_x ^ α := Real.rpow_lt_rpow (norm_nonneg _) hsp_lt hα_pos
        _ = ε / (2 * (LG + 1)) := by
            dsimp [η_x]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    rw [Real.dist_eq]
    calc |G q.space (v q) - G p.space (v p)|
        ≤ LG * (‖q.space - p.space‖ ^ α + |v q - v p|) := hG_lip _ _ _ _
      _ ≤ (LG + 1) * (‖q.space - p.space‖ ^ α + |v q - v p|) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < (LG + 1) * (ε / (2 * (LG + 1)) + η_r) :=
          mul_lt_mul_of_pos_left (add_lt_add hsp_rpow hv_lt) hLG1_pos
      _ = ε := by dsimp [η_r]; field_simp [hLG1_pos.ne']; ring
  have hsup : ∀ p ∈ closure (parabolicCylinder Ω S), |G p.space (v p)| ≤ MG := fun p _ ↦ hG_bd _ _
  have hdiff : ∀ p ∈ closure (parabolicCylinder Ω S),
      ∀ q ∈ closure (parabolicCylinder Ω S) \ {p},
        |G p.space (v p) - G q.space (v q)| ≤
          ((LG + 2 * MG) + LG * M_v) * dist p q ^ δ' := by
    intro p hp q hq
    have hsp_le : ‖p.space - q.space‖ ≤ dist p q := by
      rw [← dist_eq_norm]
      have h1 := ParabolicSpaceTime.edist_space_le p q
      rwa [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1
    rcases le_or_gt ‖p.space - q.space‖ 1 with hle1 | hgt1
    · have hsp_rpow : ‖p.space - q.space‖ ^ α ≤ dist p q ^ δ' := by
        rcases eq_or_lt_of_le (norm_nonneg (p.space - q.space)) with h0 | hpos
        · rw [← h0, Real.zero_rpow (lt_of_lt_of_le hδ'0 hδ'α).ne']
          exact Real.rpow_nonneg dist_nonneg δ'
        · calc ‖p.space - q.space‖ ^ α
              ≤ ‖p.space - q.space‖ ^ δ' := Real.rpow_le_rpow_of_exponent_ge hpos hle1 hδ'α
            _ ≤ dist p q ^ δ' := Real.rpow_le_rpow hpos.le hsp_le hδ'0.le
      have hv_sub : |v p - v q| ≤ M_v * dist p q ^ δ' := abs_sub_le_parabolicHolderNorm hv hp hq.1
      calc |G p.space (v p) - G q.space (v q)|
          ≤ LG * (‖p.space - q.space‖ ^ α + |v p - v q|) := hG_lip _ _ _ _
        _ ≤ LG * (dist p q ^ δ' + M_v * dist p q ^ δ') :=
            mul_le_mul_of_nonneg_left (add_le_add hsp_rpow hv_sub) hLG
        _ = (LG + LG * M_v) * dist p q ^ δ' := by ring
        _ ≤ ((LG + 2 * MG) + LG * M_v) * dist p q ^ δ' :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg δ')
    · have hdist_ge1 : 1 ≤ dist p q := le_trans hgt1.le hsp_le
      have hrpow_ge1 : 1 ≤ dist p q ^ δ' := Real.one_le_rpow hdist_ge1 hδ'0.le
      have h2MG : |G p.space (v p) - G q.space (v q)| ≤ 2 * MG := by
        linarith [abs_sub (G p.space (v p)) (G q.space (v q)),
          hG_bd p.space (v p), hG_bd q.space (v q)]
      calc |G p.space (v p) - G q.space (v q)|
          ≤ 2 * MG * 1 := by linarith
        _ ≤ 2 * MG * dist p q ^ δ' := mul_le_mul_of_nonneg_left hrpow_ge1 (by positivity)
        _ ≤ ((LG + 2 * MG) + LG * M_v) * dist p q ^ δ' :=
            mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hLG hMv_nn])
              (Real.rpow_nonneg dist_nonneg δ')
  have hhenorm : parabolicHolderENorm δ' Ω S (fun p ↦ G p.space (v p)) ≤
      ENNReal.ofReal (MG + ((LG + 2 * MG) + LG * M_v)) := by
    rw [ENNReal.ofReal_add hMG (by positivity)]
    exact parabolicHolderENorm_le_of_bounds hsup hdiff
  refine ⟨memParabolicHolder_iff.mpr ⟨hδ'0, hδ'1, hcont_G, hhenorm.trans_lt ENNReal.ofReal_lt_top⟩,
    ?_⟩
  rw [parabolicHolderNorm_apply]
  have h1 := (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hhenorm).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  linarith

/-- Shifted-cylinder Hölder estimate for multiplication by `timeCutoff r₁ r₂`: because
`timeCutoff r₁ r₂ t = 0` for `t ≤ r₁`, the Hölder norm of `η(t) g(x, t)` on `[0, T]` depends only
on the shifted Hölder norm of `g` on `[r₁, T]` and its supremum bound `B_g`. -/
theorem parabolicHolderNorm_timeCutoff_mul_shift_le {n : ℕ} {δ T r₁ r₂ L₁ B_g : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hr₁_pos : 0 < r₁) (hr : r₁ < r₂) (hr₂_lt : r₂ < T)
    (hL₁ : 1 ≤ L₁)
    (hlip1 : ∀ t s : ℝ, |timeCutoff r₁ r₂ t - timeCutoff r₁ r₂ s| ≤ L₁ * (r₂ - r₁)⁻¹ * |t - s|)
    (hBg : 0 ≤ B_g)
    {g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hg_cont : ContinuousOn g (closure (parabolicCylinder Ω T)))
    (hg_sup : ∀ p ∈ closure (parabolicCylinder Ω T), |g p| ≤ B_g)
    (hg_sh : MemParabolicHolder δ Ω (T - r₁) (fun p ↦ g (timeShift r₁ p))) :
    let d := r₂ - r₁
    let K_t := L₁ * (T ^ (1 - δ / 2) + 2)
    MemParabolicHolder δ Ω T (fun p ↦ timeCutoff r₁ r₂ p.time * g p) ∧
      parabolicHolderNorm δ Ω T (fun p ↦ timeCutoff r₁ r₂ p.time * g p) ≤
        parabolicHolderNorm δ Ω (T - r₁) (fun p ↦ g (timeShift r₁ p)) +
          (1 + K_t * d⁻¹) * B_g := by
  intro d K_t
  have hT : 0 < T := lt_trans hr₁_pos (hr.trans hr₂_lt)
  have hTr₁ : 0 < T - r₁ := sub_pos.mpr (hr.trans hr₂_lt)
  have hd_pos : 0 < d := sub_pos.mpr hr
  set η := timeCutoff r₁ r₂
  set M_sh := parabolicHolderNorm δ Ω (T - r₁) (fun p ↦ g (timeShift r₁ p))
  have hMsh_nn : 0 ≤ M_sh := by
    rw [show M_sh = parabolicHolderNorm δ Ω (T - r₁) (fun p ↦ g (timeShift r₁ p)) from rfl,
      parabolicHolderNorm_apply]
    exact ENNReal.toReal_nonneg
  have hcont_prod : ContinuousOn (fun p ↦ η p.time * g p) (closure (parabolicCylinder Ω T)) :=
    ((contDiff_timeCutoff r₁ r₂).continuous.comp continuous_time).continuousOn.mul hg_cont
  have hsup : ∀ p ∈ closure (parabolicCylinder Ω T), |η p.time * g p| ≤ B_g := fun p hp ↦ by
    rw [abs_mul]
    calc |η p.time| * |g p| ≤ 1 * B_g :=
          mul_le_mul (abs_timeCutoff_le_one r₁ r₂ p.time) (hg_sup p hp) (abs_nonneg _) zero_le_one
      _ = B_g := one_mul _
  have hsh_mem : ∀ {p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))},
      p ∈ closure (parabolicCylinder Ω T) → r₁ ≤ p.time →
      timeShift (-r₁) p ∈ closure (parabolicCylinder Ω (T - r₁)) := by
    intro p hp hpr₁
    obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hT).mp hp
    rw [mem_closure_parabolicCylinder_iff hTr₁, space_timeShift, time_timeShift]
    exact ⟨hpx, ⟨by linarith [hpt.1, hpr₁], by linarith [hpt.2]⟩⟩
  have htm_rpow' : ∀ {p q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))},
      p.time ∈ Icc (0 : ℝ) T → q.time ∈ Icc (0 : ℝ) T →
      |p.time - q.time| ≤ (T ^ (1 - δ / 2) + 2) * dist p q ^ δ := by
    intro p q hp_tm hq_tm
    have hts_le_T : |p.time - q.time| ≤ T :=
      abs_le.mpr ⟨by linarith [hp_tm.1, hq_tm.2], by linarith [hp_tm.2, hq_tm.1]⟩
    have ht_sqrt : |p.time - q.time| ^ (1 / 2 : ℝ) ≤ dist p q := by
      rw [← Real.sqrt_eq_rpow]; exact sqrt_abs_time_sub_le_dist p q
    have hts_rpow : |p.time - q.time| ^ (δ / 2) ≤ dist p q ^ δ := by
      rw [show |p.time - q.time| ^ (δ / 2) = (|p.time - q.time| ^ (1 / 2 : ℝ)) ^ δ by
        rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; ring]
      exact Real.rpow_le_rpow (by positivity) ht_sqrt hδ0.le
    rcases eq_or_lt_of_le (abs_nonneg (p.time - q.time)) with h0 | hpos
    · rw [← h0]; exact mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg δ)
    · have hexp : |p.time - q.time| =
          |p.time - q.time| ^ (1 - δ / 2) * |p.time - q.time| ^ (δ / 2) := by
        conv_lhs => rw [← Real.rpow_one |p.time - q.time|]
        rw [← Real.rpow_add hpos, sub_add_cancel]
      have hpow1 : |p.time - q.time| ^ (1 - δ / 2) ≤ T ^ (1 - δ / 2) + 2 := by
        rcases le_or_gt |p.time - q.time| 1 with hle1 | hgt1
        · exact (Real.rpow_le_one hpos.le hle1 (by linarith)).trans
            (by linarith [Real.rpow_nonneg hT.le (1 - δ / 2)])
        · exact (Real.rpow_le_rpow hpos.le hts_le_T (by linarith)).trans (by linarith)
      rw [hexp]
      exact mul_le_mul hpow1 hts_rpow (by positivity) (by positivity)
  have hcross_le_r1 : ∀ p ∈ closure (parabolicCylinder Ω T),
      ∀ q ∈ closure (parabolicCylinder Ω T), p.time ≤ r₁ →
      |η p.time * g p - η q.time * g q| ≤ K_t * d⁻¹ * B_g * dist p q ^ δ := by
    intro p hp q hq hpr₁
    obtain ⟨_, hp_tm⟩ := (mem_closure_parabolicCylinder_iff hT).mp hp
    obtain ⟨_, hq_tm⟩ := (mem_closure_parabolicCylinder_iff hT).mp hq
    have hp0 : η p.time = 0 := timeCutoff_of_le hr hpr₁
    have hr1_zero : η r₁ = 0 := timeCutoff_of_le hr le_rfl
    rw [hp0, zero_mul, zero_sub, abs_neg]
    rcases le_or_gt q.time r₁ with hqr₁ | hqr₁
    · have hq0 : η q.time = 0 := timeCutoff_of_le hr hqr₁
      rw [hq0, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hBg) (Real.rpow_nonneg dist_nonneg δ)
    · have hq_sub : |η q.time| ≤ L₁ * d⁻¹ * |q.time - r₁| := by
        simpa [η, hr1_zero, sub_zero] using hlip1 q.time r₁
      have hqr_le_qp : |q.time - r₁| ≤ |q.time - p.time| := by
        rw [abs_of_pos (sub_pos.mpr hqr₁), abs_of_pos (sub_pos.mpr (lt_of_le_of_lt hpr₁ hqr₁))]
        linarith
      have hrpow_qp : |q.time - p.time| ≤ (T ^ (1 - δ / 2) + 2) * dist p q ^ δ := by
        rw [dist_comm]; exact htm_rpow' hq_tm hp_tm
      rw [abs_mul]
      calc |η q.time| * |g q|
          ≤ (L₁ * d⁻¹ * |q.time - r₁|) * B_g :=
              mul_le_mul hq_sub (hg_sup q hq) (abs_nonneg _) (by positivity)
        _ ≤ (L₁ * d⁻¹ * |q.time - p.time|) * B_g := by
              have h0 : 0 ≤ L₁ * d⁻¹ := by positivity
              gcongr
        _ ≤ (L₁ * d⁻¹ * ((T ^ (1 - δ / 2) + 2) * dist p q ^ δ)) * B_g := by
              have h0 : 0 ≤ L₁ * d⁻¹ := by positivity
              gcongr
        _ = K_t * d⁻¹ * B_g * dist p q ^ δ := by dsimp [K_t]; ring
  have hdiff : ∀ p ∈ closure (parabolicCylinder Ω T),
      ∀ q ∈ closure (parabolicCylinder Ω T) \ {p},
        |η p.time * g p - η q.time * g q| ≤ (M_sh + K_t * d⁻¹ * B_g) * dist p q ^ δ := by
    intro p hp q hq
    obtain ⟨_, hp_tm⟩ := (mem_closure_parabolicCylinder_iff hT).mp hp
    obtain ⟨_, hq_tm⟩ := (mem_closure_parabolicCylinder_iff hT).mp hq.1
    rcases le_or_gt p.time r₁ with hpr₁ | hpr₁
    · exact (hcross_le_r1 p hp q hq.1 hpr₁).trans (by
        have h1 : 0 ≤ dist p q ^ δ := Real.rpow_nonneg dist_nonneg δ
        nlinarith)
    · rcases le_or_gt q.time r₁ with hqr₁ | hqr₁
      · rw [abs_sub_comm, dist_comm]
        exact (hcross_le_r1 q hq.1 p hp hqr₁).trans (by
          have h1 : 0 ≤ dist q p ^ δ := Real.rpow_nonneg dist_nonneg δ
          nlinarith)
      · have hp_sh : timeShift (-r₁) p ∈ closure (parabolicCylinder Ω (T - r₁)) :=
          hsh_mem hp hpr₁.le
        have hq_sh : timeShift (-r₁) q ∈ closure (parabolicCylinder Ω (T - r₁)) :=
          hsh_mem hq.1 hqr₁.le
        have hg_pq : |g p - g q| ≤ M_sh * dist p q ^ δ := by
          have hp_eq : timeShift r₁ (timeShift (-r₁) p) = p := by
            rw [timeShift_timeShift, add_neg_cancel, timeShift_zero]; rfl
          have hq_eq : timeShift r₁ (timeShift (-r₁) q) = q := by
            rw [timeShift_timeShift, add_neg_cancel, timeShift_zero]; rfl
          have h1 := abs_sub_le_parabolicHolderNorm hg_sh hp_sh hq_sh
          rw [hp_eq, hq_eq, (timeShift (-r₁)).dist_eq p q] at h1
          exact h1
        have htri : η p.time * g p - η q.time * g q =
            η p.time * (g p - g q) + (η p.time - η q.time) * g q := by ring
        have h1 : |η p.time * (g p - g q)| ≤ M_sh * dist p q ^ δ := by
          rw [abs_mul]
          calc |η p.time| * |g p - g q| ≤ 1 * (M_sh * dist p q ^ δ) :=
                mul_le_mul (abs_timeCutoff_le_one r₁ r₂ p.time) hg_pq (abs_nonneg _) zero_le_one
            _ = M_sh * dist p q ^ δ := one_mul _
        have h2 : |(η p.time - η q.time) * g q| ≤ K_t * d⁻¹ * B_g * dist p q ^ δ := by
          have hrpow_pq := htm_rpow' hp_tm hq_tm
          rw [abs_mul]
          calc |η p.time - η q.time| * |g q|
              ≤ (L₁ * d⁻¹ * |p.time - q.time|) * B_g :=
                  mul_le_mul (hlip1 p.time q.time) (hg_sup q hq.1) (abs_nonneg _) (by positivity)
            _ ≤ (L₁ * d⁻¹ * ((T ^ (1 - δ / 2) + 2) * dist p q ^ δ)) * B_g := by
                  have h0 : 0 ≤ L₁ * d⁻¹ := by positivity
                  gcongr
            _ = K_t * d⁻¹ * B_g * dist p q ^ δ := by dsimp [K_t]; ring
        rw [htri]
        calc |η p.time * (g p - g q) + (η p.time - η q.time) * g q|
            ≤ |η p.time * (g p - g q)| + |(η p.time - η q.time) * g q| := abs_add_le _ _
          _ ≤ M_sh * dist p q ^ δ + K_t * d⁻¹ * B_g * dist p q ^ δ := add_le_add h1 h2
          _ = (M_sh + K_t * d⁻¹ * B_g) * dist p q ^ δ := by ring
  have hhenorm : parabolicHolderENorm δ Ω T (fun p ↦ η p.time * g p) ≤
      ENNReal.ofReal (B_g + (M_sh + K_t * d⁻¹ * B_g)) := by
    rw [ENNReal.ofReal_add hBg (by positivity)]
    exact parabolicHolderENorm_le_of_bounds hsup hdiff
  refine ⟨memParabolicHolder_iff.mpr ⟨hδ0, hδ1, hcont_prod, hhenorm.trans_lt ENNReal.ofReal_lt_top⟩,
    ?_⟩
  rw [parabolicHolderNorm_apply]
  have h1 := (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hhenorm).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  linarith

end GlobalInterpolationAndComposition

/-! ### Section 2: Global-in-Time Smooth Semilinear Picard Solver -/

section SmoothSemilinearPicard

private lemma memParabolicHolder_zero {d : ℕ} {δ' T' : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hδ'0 : 0 < δ') (hδ'1 : δ' < 1) :
    MemParabolicHolder δ' Ω T' (fun _ ↦ 0) := by
  rw [memParabolicHolder_iff]
  refine ⟨hδ'0, hδ'1, continuousOn_const, ?_⟩
  change parabolicHolderENorm δ' Ω T' 0 < (⊤ : ℝ≥0∞)
  rw [parabolicHolderENorm_zero]
  exact ENNReal.zero_lt_top

private lemma memSpatialC2Holder_zero {d : ℕ} {δ' : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hδ'0 : 0 < δ') (hδ'1 : δ' < 1) :
    MemSpatialC2Holder δ' Ω (fun _ ↦ 0) ∧ spatialC2HolderNorm δ' Ω (fun _ ↦ 0) = 0 := by
  have hsp0 : spatialHolderENorm δ' Ω (fun _ ↦ 0) = 0 := by
    rw [spatialHolderENorm_apply, spatialC0ENorm_apply]; simp
  have hg0 : ∀ i : Fin d,
      (fun x : EuclideanSpace ℝ (Fin d) ↦ gradient (fun _ ↦ (0 : ℝ)) x i) = fun _ ↦ 0 := by
    intro i; funext x
    rw [gradient_apply_eq_fderiv, (hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply]
  have hs0 : ∀ i j : Fin d,
      spatialSecondPartial i j (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    intro i j; funext x
    rw [spatialSecondPartial_apply, hg0 j, (hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply]
  have he0 : spatialC2HolderENorm δ' Ω (fun _ ↦ 0) = 0 := by
    rw [spatialC2HolderENorm_apply]
    simp_rw [hg0, hs0, hsp0]
    simp
  refine ⟨memSpatialC2Holder_iff.mpr
    ⟨hδ'0, hδ'1, contDiff_const, by rw [he0]; exact ENNReal.zero_lt_top⟩, ?_⟩
  rw [spatialC2HolderNorm_apply, he0, ENNReal.toReal_zero]

private lemma continuousOn_uncurry_of_memParabolicC21 {d : ℕ} {δ' T' : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hT' : 0 < T')
    {w : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hw : MemParabolicC21Holder δ' Ω T' w) :
    ContinuousOn (Function.uncurry fun t x ↦ w (ofCoords x t)) (Icc 0 T' ×ˢ closure Ω) := by
  have hcont_w : ContinuousOn w (closure (parabolicCylinder Ω T')) :=
    (memParabolicC21Holder_iff.mp hw).2.2.2.2.2.1
  have hmap : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ofCoords p.2 p.1) :=
    continuous_ofCoords.comp (continuous_snd.prodMk continuous_fst)
  exact hcont_w.comp hmap.continuousOn fun p hp ↦ by
    rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]
    exact ⟨hp.2, hp.1⟩

private lemma maxPrinciple_apply_parabolic {d : ℕ} {α r₀ M δ' T' Mb lam A Mf : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d)
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    (hT' : 0 < T') (hMb : 0 ≤ Mb) (hlam : 0 < lam) (hA : 0 ≤ A) (hMf : 0 ≤ Mf)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x ∈ Ω, ‖b x‖ ≤ Mb)
    {w : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hw : MemParabolicC21Holder δ' Ω T' w)
    (hw_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T',
      |parabolicNeumannOp (fun p ↦ b p.space) (fun _ ↦ 0) w (ofCoords x t)| ≤
        Real.exp (lam * t) * Mf)
    (hw_bc : ∀ q ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) T',
      ⟪gradient (fun y ↦ w (ofCoords y t)) q, -inwardUnitNormal Ω q⟫_ℝ = 0)
    (hw_init : ∀ x ∈ closure Ω, |w (ofCoords x 0)| ≤ A) :
    ∀ p ∈ closure (parabolicCylinder Ω T'),
      Real.exp (-lam * p.time) * |w p| ≤ max A (Mf / lam) := by
  obtain ⟨_, _, _, hsp2, htdiff, _, _, _, _, _⟩ := memParabolicC21Holder_iff.mp hw
  have hw_h : MemParabolicHolder δ' Ω T' w := hw.memParabolicHolder
  have hMu : ∃ Mu : ℝ, ∀ t ∈ Icc (0 : ℝ) T', ∀ x ∈ closure Ω, |w (ofCoords x t)| ≤ Mu :=
    ⟨parabolicHolderNorm δ' Ω T' w, fun t ht x hx ↦ abs_le_parabolicHolderNorm hw_h (by
      rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]; exact ⟨hx, ht⟩)⟩
  have hmp := abs_le_of_parabolic_neumann_subsolution hd hΩ hα hT' zero_lt_one hMb le_rfl hlam
    hA hMf (b := fun _ x ↦ b x) (fun _ _ x hx ↦ hb x hx)
    (u := fun t x ↦ w (ofCoords x t)) (U := fun t x ↦ w (ofCoords x t))
    (dt_u := fun t x ↦ parabolicTimeDeriv w (ofCoords x t))
    (continuousOn_uncurry_of_memParabolicC21 hT' hw) hMu
    (fun _ _ _ _ ↦ rfl) (fun t ht ↦ hsp2 t ⟨ht.1.le, ht.2⟩)
    (fun t ht x hx ↦ by
      have hd1 := (htdiff x (subset_closure hx) t ht).hasDerivAt.hasDerivWithinAt (s := Icc 0 T')
      simpa only [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords] using hd1)
    (fun t ht x hx ↦ by
      have h1 := hw_pde x hx t ht
      simp only [parabolicNeumannOp_apply, parabolicSpatialGrad_apply, space_ofCoords,
        time_ofCoords, zero_mul, add_zero] at h1
      simpa only [one_mul, zero_mul, zero_add] using h1)
    (fun t ht q hq ↦ hw_bc q hq t ht) hw_init
  intro p hp
  obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hT').mp hp
  have h1 := hmp p.time hpt p.space hpx
  simpa only [ofCoords_space_time, sub_zero] using h1

private lemma parabolicNeumannOp_sub_apply {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w₁ w₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hsp1 : ContDiff ℝ 2 (fun y ↦ w₁ (ofCoords y t)))
    (hsp2 : ContDiff ℝ 2 (fun y ↦ w₂ (ofCoords y t)))
    (ht1 : DifferentiableAt ℝ (fun s ↦ w₁ (ofCoords x s)) t)
    (ht2 : DifferentiableAt ℝ (fun s ↦ w₂ (ofCoords x s)) t) :
    parabolicNeumannOp (fun p ↦ b p.space) (fun _ ↦ 0) (fun p ↦ w₁ p - w₂ p) (ofCoords x t) =
      parabolicNeumannOp (fun p ↦ b p.space) (fun _ ↦ 0) w₁ (ofCoords x t) -
        parabolicNeumannOp (fun p ↦ b p.space) (fun _ ↦ 0) w₂ (ofCoords x t) := by
  have hdt : parabolicTimeDeriv (fun p ↦ w₁ p - w₂ p) (ofCoords x t) =
      parabolicTimeDeriv w₁ (ofCoords x t) - parabolicTimeDeriv w₂ (ofCoords x t) := by
    simp only [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
    exact (ht1.hasDerivAt.fun_sub ht2.hasDerivAt).deriv
  have hlap : Δ (fun y ↦ w₁ (ofCoords y t) - w₂ (ofCoords y t)) x =
      Δ (fun y ↦ w₁ (ofCoords y t)) x - Δ (fun y ↦ w₂ (ofCoords y t)) x := by
    have heq : (fun y ↦ w₁ (ofCoords y t) - w₂ (ofCoords y t)) =
        (fun y ↦ w₁ (ofCoords y t)) + fun y ↦ (-1 : ℝ) • w₂ (ofCoords y t) := by
      ext y; simp [sub_eq_add_neg]
    have hsmul : Δ (fun y ↦ (-1 : ℝ) • w₂ (ofCoords y t)) x =
        (-1 : ℝ) • Δ (fun y ↦ w₂ (ofCoords y t)) x :=
      InnerProductSpace.laplacian_smul (-1 : ℝ) hsp2.contDiffAt
    rw [heq, hsp1.contDiffAt.laplacian_add (hsp2.const_smul (-1 : ℝ)).contDiffAt, hsmul]
    simp [sub_eq_add_neg]
  have hgrad : gradient (fun y ↦ w₁ (ofCoords y t) - w₂ (ofCoords y t)) x =
      gradient (fun y ↦ w₁ (ofCoords y t)) x - gradient (fun y ↦ w₂ (ofCoords y t)) x := by
    ext i
    have hfd := (hsp1.differentiable (by norm_num) x).hasFDerivAt.fun_sub
      (hsp2.differentiable (by norm_num) x).hasFDerivAt
    rw [PiLp.sub_apply, gradient_apply_eq_fderiv, gradient_apply_eq_fderiv,
      gradient_apply_eq_fderiv, hfd.fderiv, _root_.sub_apply]
  simp only [parabolicNeumannOp_apply, parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords,
    zero_mul, add_zero]
  rw [hdt, hlap, hgrad, inner_sub_right]
  ring

private lemma maxPrinciple_apply_sub {d : ℕ} {α r₀ M δ' T' Mb lam A Mf : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d)
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    (hT' : 0 < T') (hMb : 0 ≤ Mb) (hlam : 0 < lam) (hA : 0 ≤ A) (hMf : 0 ≤ Mf)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x ∈ Ω, ‖b x‖ ≤ Mb)
    {w₁ w₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hw₁ : MemParabolicC21Holder δ' Ω T' w₁) (hw₂ : MemParabolicC21Holder δ' Ω T' w₂)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T',
      |parabolicNeumannOp (fun p ↦ b p.space) (fun _ ↦ 0) w₁ (ofCoords x t) -
        parabolicNeumannOp (fun p ↦ b p.space) (fun _ ↦ 0) w₂ (ofCoords x t)| ≤
        Real.exp (lam * t) * Mf)
    (hbc1 : ∀ q ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) T',
      ⟪gradient (fun y ↦ w₁ (ofCoords y t)) q, -inwardUnitNormal Ω q⟫_ℝ = 0)
    (hbc2 : ∀ q ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) T',
      ⟪gradient (fun y ↦ w₂ (ofCoords y t)) q, -inwardUnitNormal Ω q⟫_ℝ = 0)
    (hinit : ∀ x ∈ closure Ω, |w₁ (ofCoords x 0) - w₂ (ofCoords x 0)| ≤ A) :
    ∀ p ∈ closure (parabolicCylinder Ω T'),
      Real.exp (-lam * p.time) * |w₁ p - w₂ p| ≤ max A (Mf / lam) := by
  obtain ⟨_, _, _, hsp1, ht1, _, _, _, _, _⟩ := memParabolicC21Holder_iff.mp hw₁
  obtain ⟨_, _, _, hsp2, ht2, _, _, _, _, _⟩ := memParabolicC21Holder_iff.mp hw₂
  have hw₁_h := hw₁.memParabolicHolder
  have hw₂_h := hw₂.memParabolicHolder
  have hMu : ∃ Mu : ℝ, ∀ t ∈ Icc (0 : ℝ) T', ∀ x ∈ closure Ω,
      |w₁ (ofCoords x t) - w₂ (ofCoords x t)| ≤ Mu := by
    refine ⟨parabolicHolderNorm δ' Ω T' w₁ + parabolicHolderNorm δ' Ω T' w₂, fun t ht x hx ↦ ?_⟩
    have hp : ofCoords x t ∈ closure (parabolicCylinder Ω T') := by
      rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]; exact ⟨hx, ht⟩
    calc |w₁ (ofCoords x t) - w₂ (ofCoords x t)|
        ≤ |w₁ (ofCoords x t)| + |w₂ (ofCoords x t)| := abs_sub _ _
      _ ≤ parabolicHolderNorm δ' Ω T' w₁ + parabolicHolderNorm δ' Ω T' w₂ :=
          add_le_add (abs_le_parabolicHolderNorm hw₁_h hp) (abs_le_parabolicHolderNorm hw₂_h hp)
  have hmp := abs_le_of_parabolic_neumann_subsolution hd hΩ hα hT' zero_lt_one hMb le_rfl hlam
    hA hMf (b := fun _ x ↦ b x) (fun _ _ x hx ↦ hb x hx)
    (u := fun t x ↦ w₁ (ofCoords x t) - w₂ (ofCoords x t))
    (U := fun t x ↦ w₁ (ofCoords x t) - w₂ (ofCoords x t))
    (dt_u := fun t x ↦ parabolicTimeDeriv w₁ (ofCoords x t) - parabolicTimeDeriv w₂ (ofCoords x t))
    ((continuousOn_uncurry_of_memParabolicC21 hT' hw₁).sub
      (continuousOn_uncurry_of_memParabolicC21 hT' hw₂))
    hMu (fun _ _ _ _ ↦ rfl) (fun t ht ↦ (hsp1 t ⟨ht.1.le, ht.2⟩).sub (hsp2 t ⟨ht.1.le, ht.2⟩))
    (fun t ht x hx ↦ by
      have hd1 := (ht1 x (subset_closure hx) t ht).hasDerivAt.hasDerivWithinAt (s := Icc 0 T')
      have hd2 := (ht2 x (subset_closure hx) t ht).hasDerivAt.hasDerivWithinAt (s := Icc 0 T')
      simpa only [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords] using hd1.fun_sub hd2)
    (fun t ht x hx ↦ by
      have h1 := hpde x hx t ht
      have hsub := parabolicNeumannOp_sub_apply (b := b) (hsp1 t ⟨ht.1.le, ht.2⟩)
        (hsp2 t ⟨ht.1.le, ht.2⟩) (ht1 x (subset_closure hx) t ht) (ht2 x (subset_closure hx) t ht)
      have hdt : parabolicTimeDeriv (fun p ↦ w₁ p - w₂ p) (ofCoords x t) =
          parabolicTimeDeriv w₁ (ofCoords x t) - parabolicTimeDeriv w₂ (ofCoords x t) := by
        simp only [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
        exact ((ht1 x (subset_closure hx) t ht).hasDerivAt.fun_sub
          (ht2 x (subset_closure hx) t ht).hasDerivAt).deriv
      rw [← hsub] at h1
      simp only [parabolicNeumannOp_apply, parabolicSpatialGrad_apply, space_ofCoords,
        time_ofCoords, zero_mul, add_zero, hdt] at h1
      simpa only [one_mul, zero_mul, zero_add] using h1)
    (fun t ht q hq ↦ by
      have hgrad : gradient (fun y ↦ w₁ (ofCoords y t) - w₂ (ofCoords y t)) q =
          gradient (fun y ↦ w₁ (ofCoords y t)) q - gradient (fun y ↦ w₂ (ofCoords y t)) q := by
        ext i
        have hfd := ((hsp1 t ⟨ht.1.le, ht.2⟩).differentiable (by norm_num) q).hasFDerivAt.fun_sub
          ((hsp2 t ⟨ht.1.le, ht.2⟩).differentiable (by norm_num) q).hasFDerivAt
        rw [PiLp.sub_apply, gradient_apply_eq_fderiv, gradient_apply_eq_fderiv,
          gradient_apply_eq_fderiv, hfd.fderiv, _root_.sub_apply]
      rw [hgrad, inner_sub_left, hbc1 q hq t ht, hbc2 q hq t ht, sub_self])
    hinit
  intro p hp
  obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hT').mp hp
  have h1 := hmp p.time hpt p.space hpx
  simpa only [ofCoords_space_time, sub_zero] using h1

private lemma geometric_series_cauchy_limit {X : Type*} {s : Set X}
    {v : ℕ → X → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hstep : ∀ k : ℕ, ∀ p ∈ s, |v (k + 1) p - v k p| ≤ C * (1 / 2 : ℝ) ^ k) :
    ∃ v_lim : X → ℝ,
      (∀ k : ℕ, ∀ p ∈ s, |v_lim p - v k p| ≤ 2 * C * (1 / 2 : ℝ) ^ k) ∧
      (∀ p ∈ s, Tendsto (fun k ↦ v k p) atTop (𝓝 (v_lim p))) := by
  have hcauchy : ∀ p ∈ s, CauchySeq (fun k ↦ v k p) := fun p hp ↦
    cauchySeq_of_le_geometric (1 / 2) C (by norm_num) fun k ↦ by
      rw [dist_comm, Real.dist_eq]; exact hstep k p hp
  let v_lim : X → ℝ := fun p ↦ limUnder atTop (fun k ↦ v k p)
  have htend : ∀ p ∈ s, Tendsto (fun k ↦ v k p) atTop (𝓝 (v_lim p)) := fun p hp ↦
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy p hp))
  have hdist : ∀ k : ℕ, ∀ p ∈ s, |v_lim p - v k p| ≤ 2 * C * (1 / 2 : ℝ) ^ k := fun k p hp ↦ by
    have h1 := dist_le_of_le_geometric_of_tendsto (r := (1 / 2 : ℝ)) (C := C) (by norm_num)
      (fun n ↦ by rw [dist_comm, Real.dist_eq]; exact hstep n p hp) (htend p hp) k
    rw [dist_comm, Real.dist_eq] at h1
    refine h1.trans_eq ?_
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [hhalf]
    ring
  exact ⟨v_lim, hdist, htend⟩

/-- **Global-in-time smooth compatible semilinear parabolic Neumann Picard solver**:
on any (possibly unbounded) $C^{3,\alpha}$ defining-function domain $\Omega \subseteq \mathbb{R}^d$
($d \ge 1$) with sub-half exponent $\delta' \in (0, 1/2)$ ($\delta' \le \alpha$), horizon $T' > 0$,
bounded $C^{\delta',\delta'/2}$ drift $b(x)$, globally bounded $C^\alpha$-in-$x$, Lipschitz-in-$r$
nonlinearity $G(x, r)$, and smooth Neumann-compatible initial datum
$u_0 \in C^{2,\delta'}(\overline{\Omega})$ with global $\mathbb{R}^d$ $C^2_b$ bounds, there exists
a global classical solution
$w \in C^{2+\delta', 1+\delta'/2}(\overline{Q_{T'}})$ of
$\partial_t w - \Delta w + \langle b, \nabla w \rangle = G(x, w)$,
$\partial_\nu w = 0$ on $\partial\Omega \times [0, T']$, $w(\cdot, 0) = u_0$, with global
$\mathbb{R}^d$ spatial $C^2_b$ slice bounds. -/
theorem exists_smooth_semilinear_neumann_solution {d : ℕ} (hd : 1 ≤ d) {α r₀ M δ' T' Mb MG LG : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    (hδ'0 : 0 < δ') (hδ'half : δ' < 1 / 2) (hδ'α : δ' ≤ α) (hT' : 0 < T')
    (hMb : 0 ≤ Mb) (hMG : 0 ≤ MG) (hLG : 0 ≤ LG)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_bd : ∀ x ∈ Ω, ‖b x‖ ≤ Mb)
    (hb_reg : IsHolderRegularParabolicCoeffs δ' Ω T' (fun p ↦ b p.space) (fun _ ↦ 0))
    {G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hG_bd : ∀ x r, |G x r| ≤ MG)
    (hG_lip : ∀ x y r₁ r₂, |G x r₁ - G y r₂| ≤ LG * (‖x - y‖ ^ α + |r₁ - r₂|))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {M₀_init M₀_glob : ℝ}
    (hM₀_init : 0 ≤ M₀_init) (hM₀_glob : 0 ≤ M₀_glob)
    (hu₀_c2 : MemSpatialC2Holder δ' Ω u₀)
    (hu₀_init : ∀ x ∈ closure Ω, |u₀ x| ≤ M₀_init)
    (hu₀_glob : ∀ x : EuclideanSpace ℝ (Fin d),
      |u₀ x| ≤ M₀_glob ∧ ‖gradient u₀ x‖ ≤ M₀_glob ∧ |Δ u₀ x| ≤ M₀_glob)
    (hu₀_bc : ∀ q ∈ frontier Ω, ⟪gradient u₀ q, -inwardUnitNormal Ω q⟫_ℝ = 0) :
    ∃ w : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ,
      MemParabolicC21Holder δ' Ω T' w ∧
      (∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T',
        DifferentiableAt ℝ (fun s ↦ w (ofCoords x s)) t) ∧
      (∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T',
        parabolicNeumannOp (fun p ↦ b p.space) (fun _ ↦ 0) w (ofCoords x t) =
          G x (w (ofCoords x t))) ∧
      (∀ q ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) T',
        ⟪gradient (fun y ↦ w (ofCoords y t)) q, -inwardUnitNormal Ω q⟫_ℝ = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), w (ofCoords x 0) = u₀ x) ∧
      (∃ M_sl : ℝ, ∀ t ∈ Icc (0 : ℝ) T', ∀ x : EuclideanSpace ℝ (Fin d),
        |w (ofCoords x t)| ≤ M_sl ∧
        ‖gradient (fun y ↦ w (ofCoords y t)) x‖ ≤ M_sl ∧
        |Δ (fun y ↦ w (ofCoords y t)) x| ≤ M_sl) := by
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hδ'1 : δ' < 1 := lt_trans hδ'half (by norm_num)
  let δnn : ℝ≥0 := ⟨δ', hδ'0.le⟩
  have hδnn0 : 0 < δnn := NNReal.coe_lt_coe.mp hδ'0
  have hδnn1 : δnn < 1 := NNReal.coe_lt_coe.mp hδ'1
  obtain ⟨C_par0, _, hlin⟩ := exists_unbounded_parabolic_neumann_solver hd hΩ hδnn0 hδnn1 hT' hb_reg
  set C_p : ℝ := max 1 C_par0
  have hCp_ge1 : 1 ≤ C_p := le_max_left _ _
  have hCp_ge0 : C_par0 ≤ C_p := le_max_right _ _
  have hu₀_bc' : ∀ x ∈ frontier Ω,
      ⟪gradient u₀ x, (definingDomainBundle Ω).outwardNormal x⟫_ℝ = 0 := fun q hq ↦ by
    rw [definingDomainBundle_outwardNormal]; exact hu₀_bc q hq
  -- Package a linear solver step so Picard iterates carry all properties cleanly.
  let GoodIter (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ)
      (f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ) : Prop :=
    MemParabolicC21Holder δ' Ω T' u ∧
    (∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T', DifferentiableAt ℝ (fun s ↦ u (ofCoords x s)) t) ∧
    (∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T',
      parabolicNeumannOp (fun p ↦ b p.space) (fun _ ↦ 0) u (ofCoords x t) = f (ofCoords x t)) ∧
    (∀ q ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) T',
      ⟪gradient (fun y ↦ u (ofCoords y t)) q, -inwardUnitNormal Ω q⟫_ℝ = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), u (ofCoords x 0) = u₀ x) ∧
    parabolicC21HolderNorm δ' Ω T' u ≤
      C_p * (spatialC2HolderNorm δ' Ω u₀ + parabolicHolderNorm δ' Ω T' f) ∧
    (∀ t ∈ Icc (0 : ℝ) T', ∀ x : EuclideanSpace ℝ (Fin d),
      |u (ofCoords x t)| ≤
        M₀_glob + C_p * (spatialC2HolderNorm δ' Ω u₀ + parabolicHolderNorm δ' Ω T' f) ∧
      ‖gradient (fun y ↦ u (ofCoords y t)) x‖ ≤
        M₀_glob + C_p * (spatialC2HolderNorm δ' Ω u₀ + parabolicHolderNorm δ' Ω T' f) ∧
      |Δ (fun y ↦ u (ofCoords y t)) x| ≤
        M₀_glob + C_p * (spatialC2HolderNorm δ' Ω u₀ + parabolicHolderNorm δ' Ω T' f))
  have hsolve_step : ∀ f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ,
      MemParabolicHolder δ' Ω T' f → ∃ u, GoodIter u f := fun f hf ↦ by
    obtain ⟨u, h1, h2, h3, h4, h5, h6, h7⟩ := hlin f u₀ hf hu₀_c2 hu₀_bc'
    have hsum_nn : 0 ≤ spatialC2HolderNorm δ' Ω u₀ + parabolicHolderNorm δ' Ω T' f := by
      rw [spatialC2HolderNorm_apply, parabolicHolderNorm_apply]
      exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have h6' : parabolicC21HolderNorm δ' Ω T' u ≤
        C_p * (spatialC2HolderNorm δ' Ω u₀ + parabolicHolderNorm δ' Ω T' f) :=
      h6.trans (mul_le_mul_of_nonneg_right hCp_ge0 hsum_nn)
    have h7' : ∀ t ∈ Icc (0 : ℝ) T', ∀ x : EuclideanSpace ℝ (Fin d),
        |u (ofCoords x t)| ≤ M₀_glob +
          C_par0 * (spatialC2HolderNorm δ' Ω u₀ + parabolicHolderNorm δ' Ω T' f) ∧
        ‖gradient (fun y ↦ u (ofCoords y t)) x‖ ≤ M₀_glob +
          C_par0 * (spatialC2HolderNorm δ' Ω u₀ + parabolicHolderNorm δ' Ω T' f) ∧
        |Δ (fun y ↦ u (ofCoords y t)) x| ≤ M₀_glob +
          C_par0 * (spatialC2HolderNorm δ' Ω u₀ + parabolicHolderNorm δ' Ω T' f) :=
      h7 M₀_glob hu₀_glob
    refine ⟨u, h1, h2, h3, fun q hq t ht ↦ ?_, h5, h6', fun t ht x ↦ ?_⟩
    · have hq' := h4 q hq t ht
      rwa [definingDomainBundle_outwardNormal] at hq'
    · obtain ⟨ha, hb', hc⟩ := h7' t ht x
      have hmul : C_par0 * (spatialC2HolderNorm δ' Ω u₀ + parabolicHolderNorm δ' Ω T' f) ≤
          C_p * (spatialC2HolderNorm δ' Ω u₀ + parabolicHolderNorm δ' Ω T' f) :=
        mul_le_mul_of_nonneg_right hCp_ge0 hsum_nn
      exact ⟨by linarith only [ha, hmul], by linarith only [hb', hmul],
        by linarith only [hc, hmul]⟩
  -- Build Picard sequence `seq : ℕ → { u // MemParabolicC21Holder δ' Ω T' u }`
  let init0 := Classical.choose (hsolve_step (fun _ ↦ 0) (memParabolicHolder_zero hδ'0 hδ'1))
  have hinit0 : GoodIter init0 (fun _ ↦ 0) :=
    Classical.choose_spec (hsolve_step (fun _ ↦ 0) (memParabolicHolder_zero hδ'0 hδ'1))
  let nextStep : { u // MemParabolicC21Holder δ' Ω T' u } →
      { u // MemParabolicC21Holder δ' Ω T' u } := fun s ↦
    let hf := (memParabolicHolder_comp_nonlin hδ'0 hδ'α hα.2 hMG hLG hG_bd hG_lip
      s.2.memParabolicHolder).1
    let u' := Classical.choose (hsolve_step (fun p ↦ G p.space (s.1 p)) hf)
    ⟨u', (Classical.choose_spec (hsolve_step (fun p ↦ G p.space (s.1 p)) hf)).1⟩
  let seq : ℕ → { u // MemParabolicC21Holder δ' Ω T' u } := fun k ↦
    Nat.rec ⟨init0, hinit0.1⟩ (fun _ prev ↦ nextStep prev) k
  let v : ℕ → ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ := fun k ↦ (seq k).1
  have hv_c21 : ∀ k, MemParabolicC21Holder δ' Ω T' (v k) := fun k ↦ (seq k).2
  have hv_good0 : GoodIter (v 0) (fun _ ↦ 0) := hinit0
  have hv_good_succ : ∀ k, GoodIter (v (k + 1)) (fun p ↦ G p.space (v k p)) := fun k ↦ by
    change GoodIter (nextStep (seq k)).1 (fun p ↦ G p.space ((seq k).1 p))
    exact Classical.choose_spec (hsolve_step (fun p ↦ G p.space ((seq k).1 p))
      (memParabolicHolder_comp_nonlin hδ'0 hδ'α hα.2 hMG hLG hG_bd hG_lip
        (seq k).2.memParabolicHolder).1)
  have hv_bc : ∀ k, ∀ q ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) T',
      ⟪gradient (fun y ↦ v k (ofCoords y t)) q, -inwardUnitNormal Ω q⟫_ℝ = 0 := fun k q hq t ht ↦ by
    cases k with
    | zero => exact hv_good0.2.2.2.1 q hq t ⟨ht.1.le, ht.2⟩
    | succ m => exact (hv_good_succ m).2.2.2.1 q hq t ⟨ht.1.le, ht.2⟩
  have hv_init : ∀ k, ∀ x : EuclideanSpace ℝ (Fin d), v k (ofCoords x 0) = u₀ x := fun k x ↦ by
    cases k with
    | zero => exact hv_good0.2.2.2.2.1 x
    | succ m => exact (hv_good_succ m).2.2.2.2.1 x
  -- Step 1: Uniform `C^0` bound `B₀` on all `v k` via maximum principle
  set B₀ : ℝ := Real.exp T' * max M₀_init MG
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg (Real.exp_pos _).le (le_trans hM₀_init (le_max_left _ _))
  have hv_c0 : ∀ k, ∀ p ∈ closure (parabolicCylinder Ω T'), |v k p| ≤ B₀ := fun k p hp ↦ by
    have hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T',
        |parabolicNeumannOp (fun q ↦ b q.space) (fun _ ↦ 0) (v k) (ofCoords x t)| ≤
          Real.exp (1 * t) * MG := fun x hx t ht ↦ by
      have hexp1 : 1 ≤ Real.exp (1 * t) := Real.one_le_exp (by linarith [ht.1])
      cases k with
      | zero =>
        rw [hv_good0.2.2.1 x (subset_closure hx) t ⟨ht.1.le, ht.2⟩, abs_zero]
        positivity
      | succ m =>
        rw [(hv_good_succ m).2.2.1 x (subset_closure hx) t ⟨ht.1.le, ht.2⟩]
        simp only [space_ofCoords]
        exact (hG_bd x _).trans (le_mul_of_one_le_left hMG hexp1)
    have hmp := maxPrinciple_apply_parabolic hd_pos hΩ hα hT' hMb zero_lt_one hM₀_init hMG hb_bd
      (hv_c21 k) hpde (hv_bc k) (fun x hx ↦ by rw [hv_init k x]; exact hu₀_init x hx) p hp
    rw [div_one] at hmp
    have hpt := ((mem_closure_parabolicCylinder_iff hT').mp hp).2
    have hmul := mul_le_mul_of_nonneg_left hmp (Real.exp_pos (1 * p.time)).le
    have hcancel : Real.exp (1 * p.time) * (Real.exp (-1 * p.time) * |v k p|) = |v k p| := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [hcancel] at hmul
    have hexp_le : Real.exp (1 * p.time) ≤ Real.exp T' :=
      Real.exp_le_exp.mpr (by linarith [hpt.2])
    exact hmul.trans (mul_le_mul_of_nonneg_right hexp_le (le_trans hM₀_init (le_max_left _ _)))
  -- Step 2: Uniform `C^{2+δ'}` and global gradient bound `K_unif` via `ε`-interpolation
  set ε : ℝ := min 1 (1 / (2 * C_p * (LG + 1)))
  have hε0 : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hCp_LG_ε : C_p * LG * ε ≤ 1 / 2 := by
    have hε_le : ε ≤ 1 / (2 * C_p * (LG + 1)) := min_le_right _ _
    have hden_pos : 0 < 2 * C_p * (LG + 1) := by positivity
    calc C_p * LG * ε
        ≤ C_p * LG * (1 / (2 * C_p * (LG + 1))) := mul_le_mul_of_nonneg_left hε_le (by positivity)
      _ = LG / (2 * (LG + 1)) := by field_simp [hden_pos.ne']
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  set M_u0 : ℝ := spatialC2HolderNorm δ' Ω u₀
  have hMu0_nn : 0 ≤ M_u0 := by
    rw [show M_u0 = spatialC2HolderNorm δ' Ω u₀ from rfl, spatialC2HolderNorm_apply]
    exact ENNReal.toReal_nonneg
  set K_base : ℝ := M₀_glob + C_p * (M_u0 + MG + (LG + 2 * MG) + LG * (20 * ε⁻¹ * B₀))
  have hKbase_nn : 0 ≤ K_base := by dsimp [K_base]; positivity
  set K_unif : ℝ := 2 * K_base
  have hKunif_nn : 0 ≤ K_unif := by dsimp [K_unif]; positivity
  have hzero_hn : parabolicHolderNorm δ' Ω T' (fun _ ↦ 0) = 0 := by
    change parabolicHolderNorm δ' Ω T' 0 = 0
    exact parabolicHolderNorm_zero δ' Ω T'
  have hv_unif : ∀ k, parabolicC21HolderNorm δ' Ω T' (v k) ≤ K_unif ∧
      (∀ t ∈ Icc (0 : ℝ) T', ∀ x : EuclideanSpace ℝ (Fin d),
        ‖gradient (fun y ↦ v k (ofCoords y t)) x‖ ≤ K_unif) := by
    intro k
    induction k with
    | zero =>
      have h0_c21 := hv_good0.2.2.2.2.2.1
      have h0_sl := hv_good0.2.2.2.2.2.2
      rw [hzero_hn, add_zero] at h0_c21
      have hle : M₀_glob + C_p * M_u0 ≤ K_unif := by
        have h1 : 0 ≤ C_p * (MG + (LG + 2 * MG) + LG * (20 * ε⁻¹ * B₀)) := by positivity
        dsimp only [K_unif, K_base]; linarith
      refine ⟨by linarith, fun t ht x ↦ ?_⟩
      have hg := (h0_sl t ht x).2.1
      rw [hzero_hn, add_zero] at hg
      exact hg.trans hle
    | succ m ih =>
      have hinterp := parabolicHolderNorm_le_eps_interp_global hδ'0 hδ'half hT' hB₀_nn hKunif_nn
        hε0 hε1 (hv_c21 m) (hv_c0 m) ih.2
      have hmax_le : max K_unif (parabolicC21HolderNorm δ' Ω T' (v m)) ≤ K_unif :=
        max_le le_rfl ih.1
      have hvm_h : parabolicHolderNorm δ' Ω T' (v m) ≤ ε * K_unif + 20 * ε⁻¹ * B₀ :=
        hinterp.trans (by nlinarith [hε0])
      have hcomp := (memParabolicHolder_comp_nonlin hδ'0 hδ'α hα.2 hMG hLG hG_bd hG_lip
        (hv_c21 m).memParabolicHolder).2
      have hf_le : parabolicHolderNorm δ' Ω T' (fun p ↦ G p.space (v m p)) ≤
          MG + (LG + 2 * MG) + LG * (ε * K_unif + 20 * ε⁻¹ * B₀) := by
        have h1 := mul_le_mul_of_nonneg_left hvm_h hLG
        linarith
      have hstep_bd : M₀_glob + C_p * (M_u0 + parabolicHolderNorm δ' Ω T'
          (fun p ↦ G p.space (v m p))) ≤ K_unif := by
        have h1 := mul_le_mul_of_nonneg_left hf_le (by linarith : 0 ≤ C_p)
        have h2 : C_p * (LG * (ε * K_unif)) ≤ (1 / 2) * K_unif := by
          have : C_p * (LG * (ε * K_unif)) = (C_p * LG * ε) * K_unif := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hCp_LG_ε hKunif_nn
        have hK_eq : K_unif = 2 * (M₀_glob + C_p * (M_u0 + MG + (LG + 2 * MG) +
            LG * (20 * ε⁻¹ * B₀))) := rfl
        linarith only [h1, h2, hK_eq, hM₀_glob, hMu0_nn, hKbase_nn, hKunif_nn]
      have hc21 := (hv_good_succ m).2.2.2.2.2.1
      have hsl := (hv_good_succ m).2.2.2.2.2.2
      refine ⟨by linarith, fun t ht x ↦ (hsl t ht x).2.1.trans hstep_bd⟩
  -- Uniform `C^{δ', δ'/2}` bound on all `v k`
  set M_H : ℝ := K_unif + 20 * B₀
  have hMH_nn : 0 ≤ M_H := by positivity
  have hv_holder_bd : ∀ k, parabolicHolderNorm δ' Ω T' (v k) ≤ M_H := fun k ↦ by
    have h1 := parabolicHolderNorm_le_eps_interp_global hδ'0 hδ'half hT' hB₀_nn hKunif_nn
      zero_lt_one le_rfl (hv_c21 k) (hv_c0 k) (hv_unif k).2
    have hmax_le : max K_unif (parabolicC21HolderNorm δ' Ω T' (v k)) ≤ K_unif :=
      max_le le_rfl (hv_unif k).1
    rw [one_mul, inv_one, mul_one] at h1
    dsimp only [M_H]; linarith
  -- Step 3: `e^{-λ t}`-weighted `C^0` contraction with `lam := 2 * LG + 1`
  set lam : ℝ := 2 * LG + 1
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have hcontr : ∀ k : ℕ, ∀ p ∈ closure (parabolicCylinder Ω T'),
      Real.exp (-lam * p.time) * |v (k + 1) p - v k p| ≤ (2 * B₀) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro p hp
      have hpt := ((mem_closure_parabolicCylinder_iff hT').mp hp).2
      have hexp1 : Real.exp (-lam * p.time) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hpt.1, hlam_pos])
      have hdiff : |v 1 p - v 0 p| ≤ 2 * B₀ := by
        linarith [abs_sub (v 1 p) (v 0 p), hv_c0 1 p hp, hv_c0 0 p hp]
      calc Real.exp (-lam * p.time) * |v 1 p - v 0 p|
          ≤ 1 * (2 * B₀) := mul_le_mul hexp1 hdiff (abs_nonneg _) zero_le_one
        _ = (2 * B₀) * (1 / 2 : ℝ) ^ 0 := by ring
    | succ m ih =>
      intro p hp
      set Mf_m : ℝ := LG * ((2 * B₀) * (1 / 2 : ℝ) ^ m)
      have hMf_nn : 0 ≤ Mf_m := by positivity
      have hpde_diff : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T',
          |parabolicNeumannOp (fun q ↦ b q.space) (fun _ ↦ 0) (v (m + 2)) (ofCoords x t) -
            parabolicNeumannOp (fun q ↦ b q.space) (fun _ ↦ 0) (v (m + 1)) (ofCoords x t)| ≤
            Real.exp (lam * t) * Mf_m := fun x hx t ht ↦ by
        rw [(hv_good_succ (m + 1)).2.2.1 x (subset_closure hx) t ⟨ht.1.le, ht.2⟩,
          (hv_good_succ m).2.2.1 x (subset_closure hx) t ⟨ht.1.le, ht.2⟩]
        simp only [space_ofCoords]
        have hlip1 := hG_lip x x (v (m + 1) (ofCoords x t)) (v m (ofCoords x t))
        rw [sub_self, norm_zero, Real.zero_rpow hα.1.ne', zero_add] at hlip1
        have hmem : ofCoords x t ∈ closure (parabolicCylinder Ω T') := by
          rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]
          exact ⟨subset_closure hx, ⟨ht.1.le, ht.2⟩⟩
        have hih := ih (ofCoords x t) hmem
        rw [time_ofCoords] at hih
        have hmul := mul_le_mul_of_nonneg_left hih (Real.exp_pos (lam * t)).le
        have hcancel : Real.exp (lam * t) * (Real.exp (-lam * t) *
            |v (m + 1) (ofCoords x t) - v m (ofCoords x t)|) =
            |v (m + 1) (ofCoords x t) - v m (ofCoords x t)| := by
          rw [← mul_assoc, ← Real.exp_add]; simp
        rw [hcancel] at hmul
        calc |G x (v (m + 1) (ofCoords x t)) - G x (v m (ofCoords x t))|
            ≤ LG * |v (m + 1) (ofCoords x t) - v m (ofCoords x t)| := hlip1
          _ ≤ LG * (Real.exp (lam * t) * ((2 * B₀) * (1 / 2 : ℝ) ^ m)) :=
              mul_le_mul_of_nonneg_left hmul hLG
          _ = Real.exp (lam * t) * Mf_m := by dsimp [Mf_m]; ring
      have hmp := maxPrinciple_apply_sub hd_pos hΩ hα hT' hMb hlam_pos le_rfl hMf_nn hb_bd
        (hv_c21 (m + 2)) (hv_c21 (m + 1)) hpde_diff (hv_bc (m + 2)) (hv_bc (m + 1))
        (fun x _ ↦ by rw [hv_init (m + 2) x, hv_init (m + 1) x, sub_self, abs_zero]) p hp
      rw [max_eq_right (div_nonneg hMf_nn hlam_pos.le)] at hmp
      have hratio : LG / lam ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hlam_pos (by norm_num)]
        dsimp [lam]; linarith
      refine hmp.trans ?_
      calc Mf_m / lam = (LG / lam) * ((2 * B₀) * (1 / 2 : ℝ) ^ m) := by dsimp [Mf_m]; ring
        _ ≤ (1 / 2) * ((2 * B₀) * (1 / 2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = (2 * B₀) * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  -- Step 4: Uniform Cauchy limit `v_lim` on `closure Q_{T'}` lies in `C^{δ', δ'/2}`
  set C_cauchy : ℝ := Real.exp (lam * T') * (2 * B₀)
  have hCcauchy_nn : 0 ≤ C_cauchy := by positivity
  have hstep_unif : ∀ k : ℕ, ∀ p ∈ closure (parabolicCylinder Ω T'),
      |v (k + 1) p - v k p| ≤ C_cauchy * (1 / 2 : ℝ) ^ k := fun k p hp ↦ by
    have hpt := ((mem_closure_parabolicCylinder_iff hT').mp hp).2
    have h1 := hcontr k p hp
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (lam * p.time)).le
    have hcancel : Real.exp (lam * p.time) * (Real.exp (-lam * p.time) * |v (k + 1) p - v k p|) =
        |v (k + 1) p - v k p| := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [hcancel] at hmul
    have hexp_le : Real.exp (lam * p.time) ≤ Real.exp (lam * T') :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpt.2 hlam_pos.le)
    calc |v (k + 1) p - v k p|
        ≤ Real.exp (lam * p.time) * ((2 * B₀) * (1 / 2 : ℝ) ^ k) := hmul
      _ ≤ Real.exp (lam * T') * ((2 * B₀) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = C_cauchy * (1 / 2 : ℝ) ^ k := by dsimp [C_cauchy]; ring
  obtain ⟨v_lim, hvlim_err, hvlim_tend⟩ := geometric_series_cauchy_limit hCcauchy_nn hstep_unif
  have hvlim_unif : TendstoUniformlyOn v v_lim atTop (closure (parabolicCylinder Ω T')) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε' hε'
    have hgeo : Tendsto (fun k : ℕ ↦ 2 * C_cauchy * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * C_cauchy)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgeo ε' hε'
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk p hp ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hvlim_err k p hp
    have h2 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    exact lt_of_le_of_lt h1 h2
  have hvlim_cont : ContinuousOn v_lim (closure (parabolicCylinder Ω T')) :=
    hvlim_unif.continuousOn (Eventually.of_forall fun k ↦
      (memParabolicC21Holder_iff.mp (hv_c21 k)).2.2.2.2.2.1).frequently
  have hvlim_sup : ∀ p ∈ closure (parabolicCylinder Ω T'), |v_lim p| ≤ M_H := fun p hp ↦
    le_of_tendsto ((hvlim_tend p hp).abs) (Eventually.of_forall fun k ↦
      (abs_le_parabolicHolderNorm (hv_c21 k).memParabolicHolder hp).trans (hv_holder_bd k))
  have hvlim_diff : ∀ p ∈ closure (parabolicCylinder Ω T'),
      ∀ q ∈ closure (parabolicCylinder Ω T') \ {p},
        |v_lim p - v_lim q| ≤ M_H * dist p q ^ δ' := fun p hp q hq ↦
    le_of_tendsto (((hvlim_tend p hp).sub (hvlim_tend q hq.1)).abs) (Eventually.of_forall fun k ↦
      (abs_sub_le_parabolicHolderNorm (hv_c21 k).memParabolicHolder hp hq.1).trans
        (mul_le_mul_of_nonneg_right (hv_holder_bd k) (Real.rpow_nonneg dist_nonneg δ')))
  have hvlim_holder : MemParabolicHolder δ' Ω T' v_lim := by
    have hle : parabolicHolderENorm δ' Ω T' v_lim ≤ ENNReal.ofReal M_H + ENNReal.ofReal M_H :=
      parabolicHolderENorm_le_of_bounds hvlim_sup hvlim_diff
    exact memParabolicHolder_iff.mpr ⟨hδ'0, hδ'1, hvlim_cont,
      hle.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)⟩
  -- Step 5: Solve linear problem once with `f_lim p := G p.space (v_lim p)` and prove `w = v_lim`
  have hflim := (memParabolicHolder_comp_nonlin hδ'0 hδ'α hα.2 hMG hLG hG_bd hG_lip hvlim_holder).1
  obtain ⟨w, hw_c21, hw_tdiff, hw_pde, hw_bc, hw_init, _, hw_sl⟩ := hsolve_step _ hflim
  have hw_eq_vlim : ∀ p ∈ closure (parabolicCylinder Ω T'), w p = v_lim p := fun p hp ↦ by
    have hw_sub_vk : ∀ k : ℕ, Real.exp (-1 * p.time) * |w p - v (k + 1) p| ≤
        LG * (2 * C_cauchy * (1 / 2 : ℝ) ^ k) := fun k ↦ by
      set Mf_k : ℝ := LG * (2 * C_cauchy * (1 / 2 : ℝ) ^ k)
      have hMf_nn : 0 ≤ Mf_k := by positivity
      have hpde_k : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T',
          |parabolicNeumannOp (fun q ↦ b q.space) (fun _ ↦ 0) w (ofCoords x t) -
            parabolicNeumannOp (fun q ↦ b q.space) (fun _ ↦ 0) (v (k + 1)) (ofCoords x t)| ≤
            Real.exp (1 * t) * Mf_k := fun x hx t ht ↦ by
        rw [hw_pde x (subset_closure hx) t ⟨ht.1.le, ht.2⟩,
          (hv_good_succ k).2.2.1 x (subset_closure hx) t ⟨ht.1.le, ht.2⟩]
        simp only [space_ofCoords]
        have hlip1 := hG_lip x x (v_lim (ofCoords x t)) (v k (ofCoords x t))
        rw [sub_self, norm_zero, Real.zero_rpow hα.1.ne', zero_add] at hlip1
        have hmem : ofCoords x t ∈ closure (parabolicCylinder Ω T') := by
          rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]
          exact ⟨subset_closure hx, ⟨ht.1.le, ht.2⟩⟩
        have herr := hvlim_err k (ofCoords x t) hmem
        have hexp1 : 1 ≤ Real.exp (1 * t) := Real.one_le_exp (by linarith [ht.1])
        calc |G x (v_lim (ofCoords x t)) - G x (v k (ofCoords x t))|
            ≤ LG * |v_lim (ofCoords x t) - v k (ofCoords x t)| := hlip1
          _ ≤ Mf_k := mul_le_mul_of_nonneg_left herr hLG
          _ ≤ Real.exp (1 * t) * Mf_k := le_mul_of_one_le_left hMf_nn hexp1
      have hmp := maxPrinciple_apply_sub hd_pos hΩ hα hT' hMb zero_lt_one le_rfl hMf_nn hb_bd
        hw_c21 (hv_c21 (k + 1)) hpde_k
        (fun q hq t ht ↦ hw_bc q hq t ⟨ht.1.le, ht.2⟩) (hv_bc (k + 1))
        (fun x _ ↦ by rw [hw_init x, hv_init (k + 1) x, sub_self, abs_zero]) p hp
      rw [div_one, max_eq_right hMf_nn] at hmp
      exact hmp
    have hzero : Real.exp (-1 * p.time) * |w p - v_lim p| ≤ 0 := by
      have htend_lhs : Tendsto (fun k : ℕ ↦ Real.exp (-1 * p.time) * |w p - v (k + 1) p|)
          atTop (𝓝 (Real.exp (-1 * p.time) * |w p - v_lim p|)) := by
        have hshift : Tendsto (fun k : ℕ ↦ v (k + 1) p) atTop (𝓝 (v_lim p)) :=
          (hvlim_tend p hp).comp (tendsto_add_atTop_nat 1)
        exact ((tendsto_const_nhds.sub hshift).abs).const_mul _
      have htend_rhs : Tendsto (fun k : ℕ ↦ LG * (2 * C_cauchy * (1 / 2 : ℝ) ^ k))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa using (h1.const_mul (2 * C_cauchy)).const_mul LG
      exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hw_sub_vk)
    have habs0 : |w p - v_lim p| = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hzero (Real.exp_pos _)) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  refine ⟨w, hw_c21, hw_tdiff, fun x hx t ht ↦ ?_, hw_bc, hw_init,
    ⟨M₀_glob + C_p * (spatialC2HolderNorm δ' Ω u₀ +
      parabolicHolderNorm δ' Ω T' (fun p ↦ G p.space (v_lim p))), hw_sl⟩⟩
  have hmem : ofCoords x t ∈ closure (parabolicCylinder Ω T') := by
    rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]; exact ⟨hx, ht⟩
  rw [hw_pde x hx t ht, hw_eq_vlim (ofCoords x t) hmem]
  simp only [space_ofCoords]

end SmoothSemilinearPicard

end PaperLib.PDE

end
