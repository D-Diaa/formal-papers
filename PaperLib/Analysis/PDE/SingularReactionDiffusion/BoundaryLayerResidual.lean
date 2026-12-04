/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SingularReactionDiffusion.CollarTaylorCancellation

import PaperLib.Analysis.PDE.SingularReactionDiffusion.SmoothDirichletBound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Boundary-Layer PDE Residual Cancellation and Constructive Vishik--Lyusternik Decomposition

Completes the constructive proof of the Vishik--Lyusternik smooth + boundary-layer + remainder
asymptotic decomposition $u = w_M + U_M^{\mathrm{BL}} + r_M$ on real-analytic bounded planar
domains with connected boundary under standard Lean axioms:

1. **Collar pushforward residual bound** (`exists_pushCollar_bdyLayerSeries_residual_bound`):
   combines the inner-strip Taylor cancellation residual estimate
   (`exists_collarOp2D_bdyLayerSeries_inner_bound`), transition-zone cutoff estimates using
   stretched profile derivative bounds (`exists_bdyLayerSeries_deriv_bound`), and the inverse
   collar chain rule (`exists_collar_chain_inverse_bound`) to prove
   $|\partial_x^{\beta_1} \partial_y^{\beta_2} ((-\varepsilon^2 \Delta + b) U_M^{\mathrm{BL}})|
   \le C_{\mathrm{BL}}(l) \varepsilon^{-l} (\varepsilon K_{\mathrm{BL}} (2 M + 2))^{2 M + 2}$
   on $\Omega$.
2. **Constructive Vishik--Lyusternik decomposition**
   (`exists_melenkSchwab_planar_bdyLayer_decomposition`): couples the outer WKB series
   (`outerSeries`), the collar-pushed boundary-layer series (`pushCollar2D`, `bdyLayerSeries`),
   Green's reaction--diffusion energy bound (`reactionDiffusion_l2_h1_bound`), and the global
   higher-order Dirichlet $H^k$ shift estimate (`exists_planar_hk_dirichlet_bound_of_collar`) to
   establish all remainder $H^k(\Omega)$ bounds by induction on $k \in \mathbb{N}$.

## Main declarations

* `PaperLib.SingularReactionDiffusion.exists_pushCollar_bdyLayerSeries_residual_bound`
* `PaperLib.SingularReactionDiffusion.exists_melenkSchwab_planar_bdyLayer_decomposition`

## References

* J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
  convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520--1557,
  DOI: `10.1137/S0036142997317602`.
* J. M. Melenk, *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics, vol. 1796, Springer, 2002, ISBN: `978-3-540-44201-1`, DOI: `10.1007/b84212`.
-/

public section

noncomputable section

namespace PaperLib.SingularReactionDiffusion

open PaperLib.PDE _root_.MeasureTheory Metric Set Filter Topology
open scoped ContDiff

/-! ### 1. Elementary Integral, Exponential, Derivative, and Compact-Box Helpers -/

section ResidualHelpers

private lemma cont_integrableOn_of_isBounded_res {s : Set (ℝ × ℝ)} (hs : Bornology.IsBounded s)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn f s :=
  (hf.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure

private lemma integrableOn_sq_res {s : Set (ℝ × ℝ)} (hs : Bornology.IsBounded s)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn (fun p ↦ f p ^ 2) s :=
  cont_integrableOn_of_isBounded_res hs (hf.pow 2)

private lemma integral_sq_nonneg_res {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} :
    0 ≤ ∫ p in S, f p ^ 2 := by
  by_cases h : IntegrableOn (fun p ↦ f p ^ 2) S
  · exact integral_nonneg fun _ ↦ sq_nonneg _
  · rw [integral_undef h]

private lemma collar_single_le_double_sum_res {d m q : ℕ} (hmq : m + q ≤ d) {f : ℕ → ℕ → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) :
    f m q ≤ ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1 - a), f a b :=
  (Finset.single_le_sum (f := fun b ↦ f m b) (fun b _ ↦ hf m b)
    (Finset.mem_range.mpr (by omega))).trans
    (Finset.single_le_sum (f := fun a ↦ ∑ b ∈ Finset.range (d + 1 - a), f a b)
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hf a b) (Finset.mem_range.mpr (by omega)))

private lemma factorial_le_pow_self_res (n : ℕ) : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
  exact_mod_cast (show n.factorial ≤ n ^ n by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.factorial_succ, pow_succ']
        exact Nat.mul_le_mul (le_refl _) (ih.trans (Nat.pow_le_pow_left (by omega) n)))

private lemma exp_neg_div_le_factorial_res (n : ℕ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    Real.exp (-a / ε) ≤ (n.factorial : ℝ) * (a⁻¹ * ε) ^ n := by
  have hpow := Real.pow_div_factorial_le_exp (a / ε) (div_nonneg ha.le hε.le) n
  have hpos : 0 < (a / ε) ^ n / (n.factorial : ℝ) := by positivity
  have hinv := one_div_le_one_div_of_le hpos hpow
  rw [one_div_div, one_div, ← Real.exp_neg, show -(a / ε) = -a / ε by ring] at hinv
  refine hinv.trans_eq ?_
  rw [div_eq_mul_inv (n.factorial : ℝ), div_pow, inv_div, div_eq_mul_inv,
    mul_pow, inv_pow, mul_comm (ε ^ n)]

private lemma planarIteratedPartial_congr_of_eventuallyEq_res {u v : ℝ × ℝ → ℝ} {pt : ℝ × ℝ}
    (h : u =ᶠ[𝓝 pt] v) (α₁ α₂ : ℕ) :
    planarIteratedPartial α₁ α₂ u pt.1 pt.2 = planarIteratedPartial α₁ α₂ v pt.1 pt.2 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h
  rw [planarIteratedPartial_def, planarIteratedPartial_def]
  have hy : ∀ s, |s - pt.1| < r / 2 →
      iteratedDeriv α₂ (fun t ↦ u (s, t)) pt.2 = iteratedDeriv α₂ (fun t ↦ v (s, t)) pt.2 :=
    fun s hs ↦ Filter.EventuallyEq.iteratedDeriv_eq α₂ <|
      Filter.eventually_of_mem (Metric.ball_mem_nhds pt.2 (half_pos hr)) fun t ht ↦
        hball (by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          rw [Metric.mem_ball, Real.dist_eq] at ht
          exact (max_lt hs ht).trans_le (by linarith))
  exact Filter.EventuallyEq.iteratedDeriv_eq α₁ <|
    Filter.eventually_of_mem (Metric.ball_mem_nhds pt.1 (half_pos hr)) fun s hs ↦
      hy s (by rwa [Metric.mem_ball, Real.dist_eq] at hs)

private lemma planarIteratedPartial_comp_res {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (α₁ α₂ β₁ β₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial α₁ α₂ (fun p ↦ planarIteratedPartial β₁ β₂ g p.1 p.2) x y =
      planarIteratedPartial (β₁ + α₁) (β₂ + α₂) g x y := by
  induction α₁ generalizing x y with
  | zero =>
      rw [Nat.add_zero]
      induction α₂ generalizing x y with
      | zero => simp
      | succ α₂ ih₂ =>
          rw [planarIteratedPartial_succ_right
              (contDiff_planarIteratedPartial hg β₁ β₂) 0 α₂ x y,
            show planarPartialY (fun p ↦ planarIteratedPartial 0 α₂
                (fun q ↦ planarIteratedPartial β₁ β₂ g q.1 q.2) p.1 p.2) x y =
              planarPartialY (fun p ↦ planarIteratedPartial β₁ (β₂ + α₂) g p.1 p.2) x y from
              congrArg (fun h ↦ planarPartialY h x y) (funext fun p ↦ ih₂ p.1 p.2),
            ← planarIteratedPartial_succ_right hg β₁ (β₂ + α₂) x y, Nat.add_assoc]
  | succ α₁ ih₁ =>
      rw [planarIteratedPartial_succ_left (contDiff_planarIteratedPartial hg β₁ β₂) α₁ α₂ x y,
        show planarPartialX (fun p ↦ planarIteratedPartial α₁ α₂
            (fun q ↦ planarIteratedPartial β₁ β₂ g q.1 q.2) p.1 p.2) x y =
          planarPartialX
            (fun p ↦ planarIteratedPartial (β₁ + α₁) (β₂ + α₂) g p.1 p.2) x y from
          congrArg (fun h ↦ planarPartialX h x y) (funext fun p ↦ ih₁ p.1 p.2),
        ← planarIteratedPartial_succ_left hg (β₁ + α₁) (β₂ + α₂) x y, Nat.add_assoc]

private lemma exists_planarIteratedPartial_compact_box_bound (g : ℝ × ℝ → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (L ρ₀ : ℝ) (k : ℕ) :
    ∃ C > 0, ∀ a b : ℕ, a + b ≤ k →
      ∀ p ∈ Icc (-(2 * ρ₀ / 3)) (2 * ρ₀ / 3) ×ˢ Icc 0 L,
        |planarIteratedPartial a b g p.1 p.2| ≤ C := by
  let K_box : Set (ℝ × ℝ) := Icc (-(2 * ρ₀ / 3)) (2 * ρ₀ / 3) ×ˢ Icc 0 L
  have hK_cpt : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  have hex : ∀ ab : Fin (k + 1) × Fin (k + 1), ∃ B : ℝ, ∀ p ∈ K_box,
      |planarIteratedPartial ab.1 ab.2 g p.1 p.2| ≤ B := fun ab ↦
    hK_cpt.exists_bound_of_continuousOn
      ((contDiff_planarIteratedPartial hg ab.1 ab.2).continuous.continuousOn)
  choose B hB using hex
  have hsum_nn : 0 ≤ ∑ ab : Fin (k + 1) × Fin (k + 1), max (B ab) 0 :=
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine ⟨1 + ∑ ab : Fin (k + 1) × Fin (k + 1), max (B ab) 0, by linarith,
    fun a b hab p hp ↦ ?_⟩
  let ab : Fin (k + 1) × Fin (k + 1) := (⟨a, by omega⟩, ⟨b, by omega⟩)
  have h1 := hB ab p hp
  have h2 : max (B ab) 0 ≤ ∑ ab' : Fin (k + 1) × Fin (k + 1), max (B ab') 0 :=
    Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ ab)
  linarith [le_max_left (B ab) 0]

private lemma abs_planarIteratedPartial_mul_box_le {u v : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) {Bu : ℝ}
    (m q : ℕ) {p : ℝ × ℝ}
    (hu_bd : ∀ i ≤ m, ∀ j ≤ q, |planarIteratedPartial i j u p.1 p.2| ≤ Bu) :
    |planarIteratedPartial m q (fun z ↦ u z * v z) p.1 p.2| ≤
      (2 : ℝ) ^ (m + q) * Bu * ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (q + 1),
        |planarIteratedPartial (m - i) (q - j) v p.1 p.2| := by
  rw [planarIteratedPartial_fun_mul hu hv m q p.1 p.2]
  have h1 : |∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (q + 1),
        (m.choose i : ℝ) * (q.choose j : ℝ) *
          planarIteratedPartial i j u p.1 p.2 * planarIteratedPartial (m - i) (q - j) v p.1 p.2| ≤
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (q + 1),
        (2 : ℝ) ^ (m + q) * Bu * |planarIteratedPartial (m - i) (q - j) v p.1 p.2| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_))
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    have hcm : (m.choose i : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.choose_le_two_pow m i
    have hcq : (q.choose j : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast Nat.choose_le_two_pow q j
    calc (m.choose i : ℝ) * (q.choose j : ℝ) *
          |planarIteratedPartial i j u p.1 p.2| *
            |planarIteratedPartial (m - i) (q - j) v p.1 p.2|
        ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ q * Bu *
            |planarIteratedPartial (m - i) (q - j) v p.1 p.2| := by
          gcongr; exact hu_bd i him j hjq
      _ = (2 : ℝ) ^ (m + q) * Bu * |planarIteratedPartial (m - i) (q - j) v p.1 p.2| := by
          rw [pow_add]
  simpa only [Finset.mul_sum] using h1

end ResidualHelpers

/-! ### 2. Cutoff Transition Zone and Global Pushforward PDE Residual Bound -/

section PushforwardResidual

private lemma abs_planarIteratedPartial_cutoff_collarOp_le {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ}
    {X Y χ : ℝ → ℝ} (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt cb) :
    ∃ K_tr > 0, ∃ K3_tr > 0, ∃ C_tr : ℕ → ℝ, (∀ l : ℕ, 0 < C_tr l) ∧
      ∀ {ε : ℝ}, ε ∈ Ioc (0 : ℝ) 1 → ∀ M : ℕ, ε * ((2 * M + 2 : ℕ) : ℝ) < K3_tr →
        ∀ l m q : ℕ, m + q ≤ l → ∀ ρ ∈ Icc (ρ₀ / 3) (2 * ρ₀ / 3), ∀ θ : ℝ,
          |planarIteratedPartial m q (collarOp2D ε b X Y (fun p ↦
              collarSymmetricCutoff ρ₀ p.1 * bdyLayerSeries cb b f X Y ε M p)) ρ θ| ≤
            C_tr l * (ε⁻¹) ^ l * (ε * K_tr * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) := by
  have hchart := isBoundaryCollarChart2D_iff.mp (isAnalyticCollarExtension2D_iff.mp hcol).1
  have hL : 0 < L := hchart.1; have hρ₀ : 0 < ρ₀ := hchart.2.1
  have hX_cd := hchart.2.2.2.2.1; have hY_cd := hchart.2.2.2.2.2.1
  have hX_per := hchart.2.2.2.2.2.2.2.1; have hY_per := hchart.2.2.2.2.2.2.2.2.1
  have hbf' := hbf
  rcases hbf' with ⟨_, _, _, _, _, _, _, _, _, _, hb_cd, hf_cd, _, _, _⟩
  obtain ⟨Cu, hCu, K1, hK1, K2, hK2, K3u, hK3u, hu_bd⟩ :=
    exists_bdyLayerSeries_deriv_bound hcol hbf hcb hb_lo hβ_pos hβ_lt
  have hχs_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ collarSymmetricCutoff ρ₀ p.1) :=
    (contDiff_collarSymmetricCutoff ρ₀).comp contDiff_fst
  have hB_cd := contDiff_collarB hb_cd hX_cd hY_cd
  have hC1_cd := contDiff_collarC1 hX_cd hY_cd
  have hC2_cd := contDiff_collarC2 hX_cd hY_cd
  have hC3_cd := contDiff_collarC3 hX_cd hY_cd
  choose B_χ hB_χ_pos hB_χ using fun k ↦
    exists_planarIteratedPartial_compact_box_bound
      (fun p : ℝ × ℝ ↦ collarSymmetricCutoff ρ₀ p.1) hχs_cd L ρ₀ k
  choose B_B hB_B_pos hB_B using fun k ↦
    exists_planarIteratedPartial_compact_box_bound (collarB b X Y) hB_cd L ρ₀ k
  choose B_C1 hB_C1_pos hB_C1 using fun k ↦
    exists_planarIteratedPartial_compact_box_bound (collarC1 X Y) hC1_cd L ρ₀ k
  choose B_C2 hB_C2_pos hB_C2 using fun k ↦
    exists_planarIteratedPartial_compact_box_bound (collarC2 X Y) hC2_cd L ρ₀ k
  choose B_C3 hB_C3_pos hB_C3 using fun k ↦
    exists_planarIteratedPartial_compact_box_bound (collarC3 X Y) hC3_cd L ρ₀ k
  let K1m : ℝ := max K1 1; let K2m : ℝ := max K2 1
  let a : ℝ := β * ρ₀ / 3
  have ha : 0 < a := by dsimp [a]; positivity
  let C_w : ℕ → ℝ := fun l ↦
    ((l : ℝ) + 3) ^ 2 * (2 : ℝ) ^ (l + 2) * B_χ (l + 2) *
      (Cu * ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2))
  have hCw_pos : ∀ l : ℕ, 0 < C_w l := fun l ↦ by
    have := hB_χ_pos (l + 2)
    dsimp [C_w, K1m, K2m]; positivity
  let C_tr : ℕ → ℝ := fun l ↦
    (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 *
      (B_B l + B_C1 l + B_C2 l + B_C3 l + 1) * C_w l + 1
  have hCtr_pos : ∀ l : ℕ, 0 < C_tr l := fun l ↦ by
    have := hB_B_pos l; have := hB_C1_pos l; have := hB_C2_pos l
    have := hB_C3_pos l; have := hCw_pos l
    dsimp [C_tr]; positivity
  refine ⟨a⁻¹, inv_pos.mpr ha, K3u, hK3u, C_tr, hCtr_pos,
    fun {ε} hε M hM l m q hmq ρ hρ θ ↦ ?_⟩
  have hε0 : 0 < ε := hε.1; have hε1 : ε ≤ 1 := hε.2
  have hinv_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  let k_per : ℤ := ⌊θ / L⌋; let θ' : ℝ := θ - (k_per : ℝ) * L
  have hθ'_mem : θ' ∈ Ico 0 L :=
    ⟨by linarith [(le_div_iff₀ hL).mp (Int.floor_le (θ / L))],
      by linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (θ / L))]⟩
  let uBL := bdyLayerSeries cb b f X Y ε M
  let W_cut : ℝ × ℝ → ℝ := fun p ↦ collarSymmetricCutoff ρ₀ p.1 * uBL p
  have huBL_cd : ContDiff ℝ (⊤ : ℕ∞) uBL :=
    contDiff_bdyLayerSeries hcb hb_cd hf_cd hX_cd hY_cd ε M
  have hW_cd : ContDiff ℝ (⊤ : ℕ∞) W_cut := hχs_cd.mul huBL_cd
  have hper_W : ∀ r s : ℝ, W_cut (r, s + L) = W_cut (r, s) := fun r s ↦ by
    dsimp only [W_cut, uBL]
    rw [bdyLayerSeries_periodic_snd cb b f hX_per hY_per ε M r s]
  have hper_op : ∀ r s : ℝ, collarOp2D ε b X Y W_cut (r, s + L) =
      collarOp2D ε b X Y W_cut (r, s) := fun r s ↦ by
    simp only [collarOp2D_apply]
    rw [hper_W r s, collarB_periodic_snd b hX_per hY_per r s,
      collarC1_periodic_snd hX_per hY_per r s, collarC2_periodic_snd hX_per hY_per r s,
      collarC3_periodic_snd hX_per hY_per r s,
      planarIteratedPartial_periodic_snd hper_W 2 0 r s,
      ← planarIteratedPartial_one_zero W_cut r (s + L),
      planarIteratedPartial_periodic_snd hper_W 1 0 r s,
      planarIteratedPartial_one_zero W_cut r s,
      planarIteratedPartial_periodic_snd hper_W 0 2 r s,
      ← planarIteratedPartial_zero_one W_cut r (s + L),
      planarIteratedPartial_periodic_snd hper_W 0 1 r s,
      planarIteratedPartial_zero_one W_cut r s]
  have hop_shift : planarIteratedPartial m q (collarOp2D ε b X Y W_cut) ρ θ' =
      planarIteratedPartial m q (collarOp2D ε b X Y W_cut) ρ θ := by
    have hfun : Function.Periodic
        (fun s ↦ planarIteratedPartial m q (collarOp2D ε b X Y W_cut) ρ s) L :=
      fun s ↦ planarIteratedPartial_periodic_snd hper_op m q ρ s
    simpa [θ', sub_eq_add_neg, neg_mul] using hfun.int_mul (-k_per) θ
  rw [← hop_shift]
  have hp'_box : (ρ, θ') ∈ Icc (-(2 * ρ₀ / 3)) (2 * ρ₀ / 3) ×ˢ Icc 0 L :=
    ⟨⟨by linarith [hρ.1, hρ₀], hρ.2⟩, Ico_subset_Icc_self hθ'_mem⟩
  have hexp_decay : Real.exp (-β * ρ / ε) ≤ Real.exp (-a / ε) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
    have ha_le : a ≤ β * ρ := by
      rw [show a = β * (ρ₀ / 3) by dsimp [a]; ring]
      exact mul_le_mul_of_nonneg_left hρ.1 hβ_pos.le
    exact div_le_div_of_nonneg_right ha_le hε0.le
  have hW_bd : ∀ a₁ a₂ b₁ b₂ : ℕ, a₁ + b₁ ≤ 2 → a₂ + b₂ ≤ l →
      |planarIteratedPartial a₂ b₂ (fun p ↦ planarIteratedPartial a₁ b₁ W_cut p.1 p.2) ρ θ'| ≤
        C_w l * (ε⁻¹) ^ (a₂ + a₁) * Real.exp (-a / ε) := fun a₁ a₂ b₁ b₂ hab₁ hab₂ ↦ by
    rw [planarIteratedPartial_comp_res hW_cd a₂ b₂ a₁ b₁ ρ θ']
    have hmul_W := abs_planarIteratedPartial_mul_box_le hχs_cd huBL_cd
      (a₁ + a₂) (b₁ + b₂) (p := (ρ, θ'))
      (fun i hi j hj ↦ hB_χ (l + 2) i j (by omega) _ hp'_box)
    let B₀ : ℝ := Cu * ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2) *
      (ε⁻¹) ^ (a₂ + a₁) * Real.exp (-a / ε)
    have _hB₀_nn : 0 ≤ B₀ := by dsimp [B₀, K1m, K2m]; positivity
    have hsum_u : ∑ i ∈ Finset.range (a₁ + a₂ + 1), ∑ j ∈ Finset.range (b₁ + b₂ + 1),
          |planarIteratedPartial (a₁ + a₂ - i) (b₁ + b₂ - j) uBL ρ θ'| ≤
        ((l : ℝ) + 3) ^ 2 * B₀ := by
      have hterm : ∀ i ∈ Finset.range (a₁ + a₂ + 1), ∀ j ∈ Finset.range (b₁ + b₂ + 1),
          |planarIteratedPartial (a₁ + a₂ - i) (b₁ + b₂ - j) uBL ρ θ'| ≤ B₀ :=
        fun i _hi j _hj ↦ by
          have h1 := hu_bd ε hε0 M hM (a₁ + a₂ - i) (b₁ + b₂ - j) ρ (by linarith [hρ.1, hρ₀]) θ'
          have hq_fac : (((b₁ + b₂ - j).factorial : ℝ)) ≤ ((l + 2).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (by omega)
          have hK2_le : K2 ^ (b₁ + b₂ - j) ≤ K2m ^ (l + 2) :=
            (pow_le_pow_left₀ hK2.le (le_max_left _ _) _).trans
              (pow_le_pow_right₀ (le_max_right K2 1) (by omega))
          have hK1_le : K1 ^ (a₁ + a₂ - i) ≤ K1m ^ (l + 2) :=
            (pow_le_pow_left₀ hK1.le (le_max_left _ _) _).trans
              (pow_le_pow_right₀ (le_max_right K1 1) (by omega))
          have hε_le : (ε⁻¹) ^ (a₁ + a₂ - i) ≤ (ε⁻¹) ^ (a₂ + a₁) :=
            pow_le_pow_right₀ hinv_ge (by omega)
          refine h1.trans ?_
          dsimp only [B₀]
          gcongr
      have hc1 : ((a₁ + a₂ + 1 : ℕ) : ℝ) ≤ (l : ℝ) + 3 := by
        exact_mod_cast (show a₁ + a₂ + 1 ≤ l + 3 by omega)
      have hc2 : ((b₁ + b₂ + 1 : ℕ) : ℝ) ≤ (l : ℝ) + 3 := by
        exact_mod_cast (show b₁ + b₂ + 1 ≤ l + 3 by omega)
      calc ∑ i ∈ Finset.range (a₁ + a₂ + 1), ∑ j ∈ Finset.range (b₁ + b₂ + 1),
            |planarIteratedPartial (a₁ + a₂ - i) (b₁ + b₂ - j) uBL ρ θ'|
          ≤ ∑ _i ∈ Finset.range (a₁ + a₂ + 1), ∑ _j ∈ Finset.range (b₁ + b₂ + 1), B₀ :=
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
        _ = ((a₁ + a₂ + 1 : ℕ) : ℝ) * ((b₁ + b₂ + 1 : ℕ) : ℝ) * B₀ := by
            simp [Finset.sum_const, mul_assoc]
        _ ≤ ((l : ℝ) + 3) * ((l : ℝ) + 3) * B₀ := by gcongr
        _ = ((l : ℝ) + 3) ^ 2 * B₀ := by ring
    have hpow2 : (2 : ℝ) ^ (a₁ + a₂ + (b₁ + b₂)) ≤ (2 : ℝ) ^ (l + 2) :=
      pow_le_pow_right₀ one_le_two (by omega)
    have hBχ_nn := (hB_χ_pos (l + 2)).le
    calc |planarIteratedPartial (a₁ + a₂) (b₁ + b₂) W_cut ρ θ'|
        ≤ (2 : ℝ) ^ (a₁ + a₂ + (b₁ + b₂)) * B_χ (l + 2) *
            ∑ i ∈ Finset.range (a₁ + a₂ + 1), ∑ j ∈ Finset.range (b₁ + b₂ + 1),
              |planarIteratedPartial (a₁ + a₂ - i) (b₁ + b₂ - j) uBL ρ θ'| := hmul_W
      _ ≤ (2 : ℝ) ^ (l + 2) * B_χ (l + 2) * (((l : ℝ) + 3) ^ 2 * B₀) := by gcongr
      _ = C_w l * (ε⁻¹) ^ (a₂ + a₁) * Real.exp (-a / ε) := by dsimp [C_w, B₀]; ring
  have hB_cd_w : ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ collarB b X Y p * W_cut p) :=
    (contDiff_collarB hb_cd hX_cd hY_cd).mul hW_cd
  have hC1_cd_w : ContDiff ℝ (⊤ : ℕ∞)
      (fun p ↦ (ε ^ 2 * collarC1 X Y p) * planarIteratedPartial 1 0 W_cut p.1 p.2) :=
    (contDiff_const.mul (contDiff_collarC1 hX_cd hY_cd)).mul
      (contDiff_planarIteratedPartial hW_cd 1 0)
  have hC2_cd_w : ContDiff ℝ (⊤ : ℕ∞)
      (fun p ↦ (ε ^ 2 * collarC2 X Y p) * planarIteratedPartial 0 2 W_cut p.1 p.2) :=
    (contDiff_const.mul (contDiff_collarC2 hX_cd hY_cd)).mul
      (contDiff_planarIteratedPartial hW_cd 0 2)
  have hC3_cd_w : ContDiff ℝ (⊤ : ℕ∞)
      (fun p ↦ (ε ^ 2 * collarC3 X Y p) * planarIteratedPartial 0 1 W_cut p.1 p.2) :=
    (contDiff_const.mul (contDiff_collarC3 hX_cd hY_cd)).mul
      (contDiff_planarIteratedPartial hW_cd 0 1)
  have h_op_eq : collarOp2D ε b X Y W_cut = fun p ↦
      collarB b X Y p * W_cut p +
      (-ε ^ 2) * planarIteratedPartial 2 0 W_cut p.1 p.2 +
      (ε ^ 2 * collarC1 X Y p) * planarIteratedPartial 1 0 W_cut p.1 p.2 +
      (ε ^ 2 * collarC2 X Y p) * planarIteratedPartial 0 2 W_cut p.1 p.2 +
      (ε ^ 2 * collarC3 X Y p) * planarIteratedPartial 0 1 W_cut p.1 p.2 :=
    funext fun p ↦ by
      rw [collarOp2D_apply, planarIteratedPartial_one_zero W_cut p.1 p.2,
        planarIteratedPartial_zero_one W_cut p.1 p.2]
      ring
  have h0_bd : |planarIteratedPartial m q (fun p ↦ -ε ^ 2 * planarIteratedPartial 2 0 W_cut p.1 p.2)
        ρ θ'| ≤ C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε) := by
    rw [planarIteratedPartial_const_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ε)]
    have h1 := hW_bd 2 m 0 q (by omega) hmq
    have hε2_cancel : ε ^ 2 * (ε⁻¹) ^ (m + 2) ≤ (ε⁻¹) ^ l := by
      have h_eq : ε ^ 2 * (ε⁻¹) ^ (m + 2) = (ε⁻¹) ^ m := by
        rw [pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hε0.ne', one_pow, mul_one]
      rw [h_eq]; exact pow_le_pow_right₀ hinv_ge (by omega)
    have := (hCw_pos l).le
    calc ε ^ 2 * |planarIteratedPartial m q
          (fun p ↦ planarIteratedPartial 2 0 W_cut p.1 p.2) ρ θ'|
        ≤ ε ^ 2 * (C_w l * (ε⁻¹) ^ (m + 2) * Real.exp (-a / ε)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
      _ = C_w l * (ε ^ 2 * (ε⁻¹) ^ (m + 2)) * Real.exp (-a / ε) := by ring
      _ ≤ C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε) := by gcongr
  have hcoeff_bd : ∀ {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ (⊤ : ℕ∞) A) {BA : ℝ} (hBA : 0 ≤ BA)
      (hA_box : ∀ a₁ b₁, a₁ + b₁ ≤ l → ∀ p ∈ Icc (-(2 * ρ₀ / 3)) (2 * ρ₀ / 3) ×ˢ Icc 0 L,
        |planarIteratedPartial a₁ b₁ A p.1 p.2| ≤ BA)
      (ν a₁ b₁ : ℕ), a₁ + b₁ ≤ 2 → (a₁ ≤ ν) →
      |planarIteratedPartial m q (fun p ↦
          ε ^ ν * A p * planarIteratedPartial a₁ b₁ W_cut p.1 p.2) ρ θ'| ≤
        (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 * BA * C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε) := by
    intro A hA BA hBA hA_box ν a₁ b₁ hab₁ ha₁ν
    have heq : (fun p : ℝ × ℝ ↦ ε ^ ν * A p * planarIteratedPartial a₁ b₁ W_cut p.1 p.2) =
        fun p ↦ ε ^ ν * (A p * planarIteratedPartial a₁ b₁ W_cut p.1 p.2) :=
      funext fun p ↦ by ring
    rw [heq, planarIteratedPartial_const_mul, abs_mul, abs_of_nonneg (pow_nonneg hε0.le ν)]
    have hmul := abs_planarIteratedPartial_mul_box_le hA
      (contDiff_planarIteratedPartial hW_cd a₁ b₁)
      m q (p := (ρ, θ')) (fun i hi j hj ↦ hA_box i j (by omega) _ hp'_box)
    have hsum_le : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (q + 1),
          |planarIteratedPartial (m - i) (q - j)
            (fun p ↦ planarIteratedPartial a₁ b₁ W_cut p.1 p.2) ρ θ'| ≤
        ((l : ℝ) + 1) ^ 2 * (C_w l * (ε⁻¹) ^ (m + a₁) * Real.exp (-a / ε)) := by
      have ht : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (q + 1),
          |planarIteratedPartial (m - i) (q - j)
            (fun p ↦ planarIteratedPartial a₁ b₁ W_cut p.1 p.2) ρ θ'| ≤
            C_w l * (ε⁻¹) ^ (m + a₁) * Real.exp (-a / ε) := fun i _hi j _hj ↦ by
        refine (hW_bd a₁ (m - i) b₁ (q - j) hab₁ (by omega)).trans ?_
        have h_pow : (ε⁻¹) ^ ((m - i) + a₁) ≤ (ε⁻¹) ^ (m + a₁) :=
          pow_le_pow_right₀ hinv_ge (by omega)
        have := (hCw_pos l).le
        gcongr
      have hc1 : ((m + 1 : ℕ) : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast (by omega : m + 1 ≤ l + 1)
      have hc2 : ((q + 1 : ℕ) : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast (by omega : q + 1 ≤ l + 1)
      have := (hCw_pos l).le
      calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (q + 1),
            |planarIteratedPartial (m - i) (q - j)
              (fun p ↦ planarIteratedPartial a₁ b₁ W_cut p.1 p.2) ρ θ'|
          ≤ ∑ _i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (q + 1),
              (C_w l * (ε⁻¹) ^ (m + a₁) * Real.exp (-a / ε)) :=
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ht i hi j hj
        _ = ((m + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) *
              (C_w l * (ε⁻¹) ^ (m + a₁) * Real.exp (-a / ε)) := by
            simp [Finset.sum_const, mul_assoc]
        _ ≤ ((l : ℝ) + 1) ^ 2 * (C_w l * (ε⁻¹) ^ (m + a₁) * Real.exp (-a / ε)) := by
            rw [sq]; gcongr
    have hpow2 : (2 : ℝ) ^ (m + q) ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ one_le_two hmq
    have hε_prod : ε ^ ν * (ε⁻¹) ^ (m + a₁) ≤ (ε⁻¹) ^ l := by
      have h1 : ε ^ ν * (ε⁻¹) ^ (m + a₁) = ε ^ (ν - a₁) * (ε⁻¹) ^ m := by
        calc ε ^ ν * (ε⁻¹) ^ (m + a₁)
            = ε ^ ((ν - a₁) + a₁) * ((ε⁻¹) ^ m * (ε⁻¹) ^ a₁) := by
              rw [Nat.sub_add_cancel ha₁ν, pow_add]
          _ = ε ^ (ν - a₁) * (ε⁻¹) ^ m * (ε ^ a₁ * (ε⁻¹) ^ a₁) := by
              rw [pow_add]; ring
          _ = ε ^ (ν - a₁) * (ε⁻¹) ^ m := by
              rw [← mul_pow, mul_inv_cancel₀ hε0.ne', one_pow, mul_one]
      rw [h1]
      exact (mul_le_of_le_one_left (pow_nonneg (inv_nonneg.mpr hε0.le) m)
        (pow_le_one₀ hε0.le hε1)).trans (pow_le_pow_right₀ hinv_ge (by omega))
    have := (hCw_pos l).le
    calc ε ^ ν * |planarIteratedPartial m q
          (fun p ↦ A p * planarIteratedPartial a₁ b₁ W_cut p.1 p.2) ρ θ'|
        ≤ ε ^ ν * ((2 : ℝ) ^ (m + q) * BA *
            ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (q + 1),
              |planarIteratedPartial (m - i) (q - j)
                (fun p ↦ planarIteratedPartial a₁ b₁ W_cut p.1 p.2) ρ θ'|) :=
          mul_le_mul_of_nonneg_left hmul (pow_nonneg hε0.le ν)
      _ ≤ ε ^ ν * ((2 : ℝ) ^ l * BA *
            (((l : ℝ) + 1) ^ 2 * (C_w l * (ε⁻¹) ^ (m + a₁) * Real.exp (-a / ε)))) := by gcongr
      _ = (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 * BA * C_w l *
            (ε ^ ν * (ε⁻¹) ^ (m + a₁)) * Real.exp (-a / ε) := by ring
      _ ≤ (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 * BA * C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε) := by
          gcongr
  have hB_term : |planarIteratedPartial m q (fun p ↦ collarB b X Y p * W_cut p) ρ θ'| ≤
      (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 * B_B l * C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε) := by
    have h1 := hcoeff_bd hB_cd (hB_B_pos l).le (hB_B l) 0 0 0 (by omega) (by omega)
    simpa only [pow_zero, one_mul, planarIteratedPartial_zero_zero] using h1
  have hC1_term : |planarIteratedPartial m q
        (fun p ↦ (ε ^ 2 * collarC1 X Y p) * planarIteratedPartial 1 0 W_cut p.1 p.2) ρ θ'| ≤
      (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 * B_C1 l * C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε) := by
    simpa only [mul_assoc] using hcoeff_bd hC1_cd (hB_C1_pos l).le (hB_C1 l) 2 1 0 (by omega)
      (by omega)
  have hC2_term : |planarIteratedPartial m q
        (fun p ↦ (ε ^ 2 * collarC2 X Y p) * planarIteratedPartial 0 2 W_cut p.1 p.2) ρ θ'| ≤
      (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 * B_C2 l * C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε) := by
    simpa only [mul_assoc] using hcoeff_bd hC2_cd (hB_C2_pos l).le (hB_C2 l) 2 0 2 (by omega)
      (by omega)
  have hC3_term : |planarIteratedPartial m q
        (fun p ↦ (ε ^ 2 * collarC3 X Y p) * planarIteratedPartial 0 1 W_cut p.1 p.2) ρ θ'| ≤
      (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 * B_C3 l * C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε) := by
    simpa only [mul_assoc] using hcoeff_bd hC3_cd (hB_C3_pos l).le (hB_C3 l) 2 0 1 (by omega)
      (by omega)
  have h0_le : C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε) ≤
      (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 * 1 * C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε) := by
    have h2l : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ one_le_two
    have hl1 : (1 : ℝ) ≤ ((l : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith
    have hprod : (1 : ℝ) ≤ (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le h2l hl1
    calc C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε)
        = 1 * (C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε)) := (one_mul _).symm
      _ ≤ ((2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2) * (C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε)) :=
          mul_le_mul_of_nonneg_right hprod (by have := (hCw_pos l).le; positivity)
      _ = _ := by ring
  have h02_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ -ε ^ 2 * planarIteratedPartial 2 0 W_cut p.1 p.2) :=
    contDiff_const.mul (contDiff_planarIteratedPartial hW_cd 2 0)
  have hop_sum : planarIteratedPartial m q (collarOp2D ε b X Y W_cut) ρ θ' =
      planarIteratedPartial m q (fun p ↦ collarB b X Y p * W_cut p) ρ θ' +
      planarIteratedPartial m q (fun p ↦ -ε ^ 2 * planarIteratedPartial 2 0 W_cut p.1 p.2) ρ θ' +
      planarIteratedPartial m q
        (fun p ↦ (ε ^ 2 * collarC1 X Y p) * planarIteratedPartial 1 0 W_cut p.1 p.2) ρ θ' +
      planarIteratedPartial m q
        (fun p ↦ (ε ^ 2 * collarC2 X Y p) * planarIteratedPartial 0 2 W_cut p.1 p.2) ρ θ' +
      planarIteratedPartial m q
        (fun p ↦ (ε ^ 2 * collarC3 X Y p) * planarIteratedPartial 0 1 W_cut p.1 p.2) ρ θ' := by
    rw [h_op_eq, planarIteratedPartial_fun_add (((hB_cd_w.add h02_cd).add hC1_cd_w).add hC2_cd_w)
        hC3_cd_w m q ρ θ',
      planarIteratedPartial_fun_add ((hB_cd_w.add h02_cd).add hC1_cd_w) hC2_cd_w m q ρ θ',
      planarIteratedPartial_fun_add (hB_cd_w.add h02_cd) hC1_cd_w m q ρ θ',
      planarIteratedPartial_fun_add hB_cd_w h02_cd m q ρ θ']
  have hexp_fac : Real.exp (-a / ε) ≤ (ε * a⁻¹ * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) := by
    have h1 := exp_neg_div_le_factorial_res (2 * M + 2) ha hε0
    have h2 := factorial_le_pow_self_res (2 * M + 2)
    calc Real.exp (-a / ε)
        ≤ ((2 * M + 2).factorial : ℝ) * (a⁻¹ * ε) ^ (2 * M + 2) := h1
      _ ≤ ((2 * M + 2 : ℕ) : ℝ) ^ (2 * M + 2) * (a⁻¹ * ε) ^ (2 * M + 2) := by gcongr
      _ = (ε * a⁻¹ * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) := by rw [mul_pow, mul_pow]; ring
  calc |planarIteratedPartial m q (collarOp2D ε b X Y W_cut) ρ θ'|
      ≤ |planarIteratedPartial m q (fun p ↦ collarB b X Y p * W_cut p) ρ θ'| +
        |planarIteratedPartial m q
          (fun p ↦ -ε ^ 2 * planarIteratedPartial 2 0 W_cut p.1 p.2) ρ θ'| +
        |planarIteratedPartial m q
          (fun p ↦ (ε ^ 2 * collarC1 X Y p) * planarIteratedPartial 1 0 W_cut p.1 p.2) ρ θ'| +
        |planarIteratedPartial m q
          (fun p ↦ (ε ^ 2 * collarC2 X Y p) * planarIteratedPartial 0 2 W_cut p.1 p.2) ρ θ'| +
        |planarIteratedPartial m q
          (fun p ↦ (ε ^ 2 * collarC3 X Y p) * planarIteratedPartial 0 1 W_cut p.1 p.2) ρ θ'| := by
        rw [hop_sum]
        linarith [abs_add_le
          (planarIteratedPartial m q (fun p ↦ collarB b X Y p * W_cut p) ρ θ' +
            planarIteratedPartial m q
              (fun p ↦ -ε ^ 2 * planarIteratedPartial 2 0 W_cut p.1 p.2) ρ θ' +
            planarIteratedPartial m q
              (fun p ↦ (ε ^ 2 * collarC1 X Y p) * planarIteratedPartial 1 0 W_cut p.1 p.2) ρ θ' +
            planarIteratedPartial m q
              (fun p ↦ (ε ^ 2 * collarC2 X Y p) * planarIteratedPartial 0 2 W_cut p.1 p.2) ρ θ')
          (planarIteratedPartial m q
            (fun p ↦ (ε ^ 2 * collarC3 X Y p) * planarIteratedPartial 0 1 W_cut p.1 p.2) ρ θ'),
          abs_add_le
          (planarIteratedPartial m q (fun p ↦ collarB b X Y p * W_cut p) ρ θ' +
            planarIteratedPartial m q
              (fun p ↦ -ε ^ 2 * planarIteratedPartial 2 0 W_cut p.1 p.2) ρ θ' +
            planarIteratedPartial m q
              (fun p ↦ (ε ^ 2 * collarC1 X Y p) * planarIteratedPartial 1 0 W_cut p.1 p.2) ρ θ')
          (planarIteratedPartial m q
            (fun p ↦ (ε ^ 2 * collarC2 X Y p) * planarIteratedPartial 0 2 W_cut p.1 p.2) ρ θ'),
          abs_add_le
          (planarIteratedPartial m q (fun p ↦ collarB b X Y p * W_cut p) ρ θ' +
            planarIteratedPartial m q
              (fun p ↦ -ε ^ 2 * planarIteratedPartial 2 0 W_cut p.1 p.2) ρ θ')
          (planarIteratedPartial m q
            (fun p ↦ (ε ^ 2 * collarC1 X Y p) * planarIteratedPartial 1 0 W_cut p.1 p.2) ρ θ'),
          abs_add_le
          (planarIteratedPartial m q (fun p ↦ collarB b X Y p * W_cut p) ρ θ')
          (planarIteratedPartial m q
            (fun p ↦ -ε ^ 2 * planarIteratedPartial 2 0 W_cut p.1 p.2) ρ θ')]
    _ ≤ C_tr l * (ε⁻¹) ^ l * Real.exp (-a / ε) := by
        have hsum5 : (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 * B_B l * C_w l * (ε⁻¹) ^ l *
              Real.exp (-a / ε) +
            (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 * 1 * C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε) +
            (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 * B_C1 l * C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε) +
            (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 * B_C2 l * C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε) +
            (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 * B_C3 l * C_w l * (ε⁻¹) ^ l * Real.exp (-a / ε) ≤
            C_tr l * (ε⁻¹) ^ l * Real.exp (-a / ε) := by
          dsimp only [C_tr]
          have hle1 : (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 *
              (B_B l + B_C1 l + B_C2 l + B_C3 l + 1) * C_w l ≤
            (2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 *
              (B_B l + B_C1 l + B_C2 l + B_C3 l + 1) * C_w l + 1 := by linarith
          calc _ = ((2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 *
                  (B_B l + B_C1 l + B_C2 l + B_C3 l + 1) * C_w l) * (ε⁻¹) ^ l *
                    Real.exp (-a / ε) := by ring
            _ ≤ ((2 : ℝ) ^ l * ((l : ℝ) + 1) ^ 2 *
                  (B_B l + B_C1 l + B_C2 l + B_C3 l + 1) * C_w l + 1) *
                  (ε⁻¹) ^ l * Real.exp (-a / ε) := by gcongr
        linarith only [hB_term, h0_bd.trans h0_le, hC1_term, hC2_term, hC3_term, hsum5]
    _ ≤ C_tr l * (ε⁻¹) ^ l * (ε * a⁻¹ * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) :=
        mul_le_mul_of_nonneg_left hexp_fac
          (mul_nonneg (hCtr_pos l).le (pow_nonneg (inv_nonneg.mpr hε0.le) l))

/-- **Collar cutoff pushforward PDE residual bound**: for any extended analytic collar chart and
real-analytic reaction--diffusion data $(b, f)$ with $b \ge c_b > 0$ on $\Omega$, the pushed
boundary-layer series $U_M^{\mathrm{BL}}$ satisfies uniform $\varepsilon$-explicit derivative
bounds on $(-\varepsilon^2 \Delta + b) U_M^{\mathrm{BL}}$ across all $\Omega$ and derivative
orders $l \in \mathbb{N}$. -/
theorem exists_pushCollar_bdyLayerSeries_residual_bound
    {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt cb) :
    ∃ KBL > 0, ∃ K3BL > 0, ∃ CBL : ℕ → ℝ, (∀ l : ℕ, 0 < CBL l) ∧
      ∀ ε : ℝ, ε ∈ Ioc (0 : ℝ) 1 → ∀ M : ℕ, ε * ((2 * M + 2 : ℕ) : ℝ) < K3BL →
        ∀ l β₁ β₂ : ℕ, β₁ + β₂ ≤ l → ∀ x ∈ Ω,
          |planarIteratedPartial β₁ β₂ (reactionDiffusionOp2D ε b
              (pushCollar2D ρ₀ X Y (bdyLayerSeries cb b f X Y ε M))) x.1 x.2| ≤
            CBL l * (ε⁻¹) ^ l * (ε * KBL * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) := by
  have hcol' := isAnalyticCollarExtension2D_iff.mp hcol
  have hchart := isBoundaryCollarChart2D_iff.mp hcol'.1
  have hL : 0 < L := hchart.1; have hρ₀ : 0 < ρ₀ := hchart.2.1
  have hX_cd := hchart.2.2.2.2.1; have hY_cd := hchart.2.2.2.2.2.1
  have hX_per := hchart.2.2.2.2.2.2.2.1; have hY_per := hchart.2.2.2.2.2.2.2.2.1
  have hbf' := hbf
  rcases hbf' with ⟨_, _, _, _, _, _, _, _, _, _, hb_cd, hf_cd, _, _, _⟩
  let ψ := boundaryCollarMap2D X Y
  have hψ_cd := contDiff_boundaryCollarMap2D hX_cd hY_cd
  obtain ⟨K_in, hKin, C_in, hCin, hin_bd⟩ :=
    exists_collarOp2D_bdyLayerSeries_inner_bound hcol hbf hcb hb_lo hβ_pos hβ_lt
  obtain ⟨K_tr, hKtr, K3_tr, hK3tr, C_tr, hCtr, htr_bd⟩ :=
    abs_planarIteratedPartial_cutoff_collarOp_le hcol hbf hcb hb_lo hβ_pos hβ_lt
  choose Cinv hCinv_pos hCinv using fun l ↦
    exists_collar_chain_inverse_bound hL hX_cd hY_cd hX_per hY_per hchart.2.2.2.2.2.2.2.2.2.1
      (a := -(2 * ρ₀ / 3)) (b := 2 * ρ₀ / 3)
      (fun ρ hρ θ ↦ by
        linarith [(hcol'.2.2.1 ρ ⟨by linarith [hρ.1, hρ₀], by linarith [hρ.2, hρ₀]⟩ θ).1])
      l
  let KBL : ℝ := max K_in K_tr
  let CBL : ℕ → ℝ := fun l ↦ Cinv l * ((l : ℝ) + 1) ^ 2 * (C_in l + C_tr l)
  have hCBL_pos : ∀ l : ℕ, 0 < CBL l := fun l ↦ by
    have := hCinv_pos l; have := hCin l; have := hCtr l
    dsimp [CBL]; positivity
  refine ⟨KBL, by positivity, K3_tr, hK3tr, CBL, hCBL_pos,
    fun ε hε M hM l β₁ β₂ hβl x hx ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  let uBL := bdyLayerSeries cb b f X Y ε M
  let UBL := pushCollar2D ρ₀ X Y uBL
  have huBL_cd := contDiff_bdyLayerSeries hcb hb_cd hf_cd hX_cd hY_cd ε M
  have huBL_per := bdyLayerSeries_periodic_snd cb b f hX_per hY_per ε M
  have hUBL_cd : ContDiff ℝ (⊤ : ℕ∞) UBL := contDiff_pushCollar2D hcol huBL_cd huBL_per
  have hop_cd : ContDiff ℝ (⊤ : ℕ∞) (reactionDiffusionOp2D ε b UBL) := by
    have heq : reactionDiffusionOp2D ε b UBL = fun p ↦
        -ε ^ 2 * (planarIteratedPartial 2 0 UBL p.1 p.2 +
          planarIteratedPartial 0 2 UBL p.1 p.2) + b p * UBL p :=
      funext fun p ↦ by rw [reactionDiffusionOp2D_def, planarLaplacian_def]
    rw [heq]
    exact (contDiff_const.mul ((contDiff_planarIteratedPartial hUBL_cd 2 0).add
      (contDiff_planarIteratedPartial hUBL_cd 0 2))).add (hb_cd.mul hUBL_cd)
  let K_box : Set (ℝ × ℝ) := Icc (-(2 * ρ₀ / 3)) (2 * ρ₀ / 3) ×ˢ Icc 0 L
  let K_img : Set (ℝ × ℝ) := ψ '' K_box
  have hK_cpt : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  have hK_closed : IsClosed K_img := (hK_cpt.image hψ_cd.continuous).isClosed
  by_cases hx_img : x ∈ K_img
  · rcases hx_img with ⟨⟨ρ, θ⟩, hp_box, rfl⟩
    have hρ_cc : ρ ∈ Icc 0 (2 * ρ₀ / 3) := by
      refine ⟨?_, hp_box.1.2⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨k_p, hk_p⟩ : ∃ k_p : ℤ, θ - (k_p : ℝ) * L ∈ Ico 0 L :=
        ⟨⌊θ / L⌋, by linarith [(le_div_iff₀ hL).mp (Int.floor_le (θ / L))],
          by linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (θ / L))]⟩
      let θ' := θ - (k_p : ℝ) * L
      have hper_ψ : Function.Periodic (fun t ↦ ψ (ρ, t)) L := fun t ↦
        boundaryCollarMap2D_periodic_snd hX_per hY_per ρ t
      have hψ_eq : ψ (ρ, θ') = ψ (ρ, θ) := by
        simpa [θ', sub_eq_add_neg, neg_mul] using hper_ψ.int_mul (-k_p) θ
      have hx_out : ψ (ρ, θ) ∈ (closure Ω)ᶜ := hψ_eq ▸ hcol'.2.2.2.2.2
        ⟨(ρ, θ'), ⟨⟨by linarith [hp_box.1.1, hρ₀], hlt⟩, hk_p⟩, rfl⟩
      exact hx_out (subset_closure hx)
    have hinv_bd := hCinv l (reactionDiffusionOp2D ε b UBL) hop_cd β₁ β₂ hβl ρ hp_box.1 θ
    have hcol_bound : ∀ m q : ℕ, m + q ≤ l →
        |planarIteratedPartial m q (reactionDiffusionOp2D ε b UBL ∘ ψ) ρ θ| ≤
          (C_in l + C_tr l) * (ε⁻¹) ^ l *
            (ε * KBL * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) := fun m q hmq ↦ by
      have hopen_full : IsOpen (Ioo (-ρ₀) ρ₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
      have hmem_full : (ρ, θ) ∈ Ioo (-ρ₀) ρ₀ ×ˢ (univ : Set ℝ) :=
        ⟨⟨by linarith [hρ_cc.1, hρ₀], by linarith [hρ_cc.2, hρ₀]⟩, mem_univ _⟩
      let W_cut : ℝ × ℝ → ℝ := fun p ↦ collarSymmetricCutoff ρ₀ p.1 * uBL p
      have hev_op_full : (reactionDiffusionOp2D ε b UBL ∘ ψ) =ᶠ[𝓝 (ρ, θ)]
          collarOp2D ε b X Y W_cut := by
        refine Filter.eventually_of_mem (hopen_full.mem_nhds hmem_full) fun q' hq' ↦ ?_
        have hq_cc : q'.1 ∈ Icc (-ρ₀) ρ₀ := Ioo_subset_Icc_self hq'.1
        have hq_nhds : (UBL ∘ ψ) =ᶠ[𝓝 q'] W_cut :=
          Filter.eventually_of_mem (hopen_full.mem_nhds hq') fun z hz ↦
            pushCollar2D_eq_symm_collar hcol huBL_per (Ioo_subset_Icc_self hz.1) z.2
        have h1 : planarIteratedPartial 2 0 (UBL ∘ ψ) q'.1 q'.2 =
            planarIteratedPartial 2 0 W_cut q'.1 q'.2 :=
          planarIteratedPartial_congr_of_eventuallyEq_res hq_nhds 2 0
        have h2 : planarPartialX (UBL ∘ ψ) q'.1 q'.2 = planarPartialX W_cut q'.1 q'.2 := by
          rw [← planarIteratedPartial_one_zero (UBL ∘ ψ) q'.1 q'.2,
            ← planarIteratedPartial_one_zero W_cut q'.1 q'.2]
          exact planarIteratedPartial_congr_of_eventuallyEq_res hq_nhds 1 0
        have h3 : planarIteratedPartial 0 2 (UBL ∘ ψ) q'.1 q'.2 =
            planarIteratedPartial 0 2 W_cut q'.1 q'.2 :=
          planarIteratedPartial_congr_of_eventuallyEq_res hq_nhds 0 2
        have h4 : planarPartialY (UBL ∘ ψ) q'.1 q'.2 = planarPartialY W_cut q'.1 q'.2 := by
          rw [← planarIteratedPartial_zero_one (UBL ∘ ψ) q'.1 q'.2,
            ← planarIteratedPartial_zero_one W_cut q'.1 q'.2]
          exact planarIteratedPartial_congr_of_eventuallyEq_res hq_nhds 0 1
        have h5 : (UBL ∘ ψ) q' = W_cut q' := by
          rw [← planarIteratedPartial_zero_zero (UBL ∘ ψ) q'.1 q'.2,
            ← planarIteratedPartial_zero_zero W_cut q'.1 q'.2]
          exact planarIteratedPartial_congr_of_eventuallyEq_res hq_nhds 0 0
        change reactionDiffusionOp2D ε b UBL (ψ (q'.1, q'.2)) = collarOp2D ε b X Y W_cut q'
        rw [reactionDiffusionOp2D_comp_collar hcol ε b hUBL_cd hq_cc q'.2, collarOp2D_apply,
          h1, h2, h3, h4, h5]
      rcases lt_or_ge ρ (ρ₀ / 3) with hρ_in | hρ_tr
      · have hopen_in : IsOpen (Ioo (-ρ₀ / 3) (ρ₀ / 3) ×ˢ (univ : Set ℝ)) :=
          isOpen_Ioo.prod isOpen_univ
        have hmem_in : (ρ, θ) ∈ Ioo (-ρ₀ / 3) (ρ₀ / 3) ×ˢ (univ : Set ℝ) :=
          ⟨⟨by linarith [hρ_cc.1, hρ₀], hρ_in⟩, mem_univ _⟩
        have hev_op_in : collarOp2D ε b X Y W_cut =ᶠ[𝓝 (ρ, θ)] collarOp2D ε b X Y uBL := by
          refine Filter.eventually_of_mem (hopen_in.mem_nhds hmem_in) fun q' hq' ↦ ?_
          have hq_nhds : W_cut =ᶠ[𝓝 q'] uBL :=
            Filter.eventually_of_mem (hopen_in.mem_nhds hq') fun z hz ↦ by
              dsimp only [W_cut]
              rw [collarSymmetricCutoff_eq_one hρ₀
                (abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2.le⟩), one_mul]
          have h1 := planarIteratedPartial_congr_of_eventuallyEq_res hq_nhds 2 0
          have h2 : planarPartialX W_cut q'.1 q'.2 = planarPartialX uBL q'.1 q'.2 := by
            rw [← planarIteratedPartial_one_zero W_cut q'.1 q'.2,
              ← planarIteratedPartial_one_zero uBL q'.1 q'.2]
            exact planarIteratedPartial_congr_of_eventuallyEq_res hq_nhds 1 0
          have h3 := planarIteratedPartial_congr_of_eventuallyEq_res hq_nhds 0 2
          have h4 : planarPartialY W_cut q'.1 q'.2 = planarPartialY uBL q'.1 q'.2 := by
            rw [← planarIteratedPartial_zero_one W_cut q'.1 q'.2,
              ← planarIteratedPartial_zero_one uBL q'.1 q'.2]
            exact planarIteratedPartial_congr_of_eventuallyEq_res hq_nhds 0 1
          have h5 : W_cut q' = uBL q' := by
            rw [← planarIteratedPartial_zero_zero W_cut q'.1 q'.2,
              ← planarIteratedPartial_zero_zero uBL q'.1 q'.2]
            exact planarIteratedPartial_congr_of_eventuallyEq_res hq_nhds 0 0
          rw [collarOp2D_apply, collarOp2D_apply, h1, h2, h3, h4, h5]
        have hev_tot := hev_op_full.trans hev_op_in
        rw [planarIteratedPartial_congr_of_eventuallyEq_res hev_tot m q]
        have hin := hin_bd hε M l m q hmq hρ_cc θ
        have hK_mono : (ε * K_in * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) ≤
            (ε * KBL * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) := by
          gcongr; exact le_max_left _ _
        have hC_mono : C_in l ≤ C_in l + C_tr l := le_add_of_nonneg_right (hCtr l).le
        have hCin_nn := (hCin l).le
        have hCsum_nn : 0 ≤ C_in l + C_tr l := add_nonneg hCin_nn (hCtr l).le
        exact hin.trans (by gcongr)
      · have htr := htr_bd hε M hM l m q hmq ρ ⟨hρ_tr, hρ_cc.2⟩ θ
        rw [planarIteratedPartial_congr_of_eventuallyEq_res hev_op_full m q]
        have hK_mono : (ε * K_tr * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) ≤
            (ε * KBL * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) := by
          gcongr; exact le_max_right _ _
        have hC_mono : C_tr l ≤ C_in l + C_tr l := le_add_of_nonneg_left (hCin l).le
        have hCtr_nn := (hCtr l).le
        have hCsum_nn : 0 ≤ C_in l + C_tr l := add_nonneg (hCin l).le hCtr_nn
        exact htr.trans (by gcongr)
    have hCin_nn := (hCin l).le
    have hCtr_nn := (hCtr l).le
    have hCinv_nn := (hCinv_pos l).le
    calc |planarIteratedPartial β₁ β₂ (reactionDiffusionOp2D ε b UBL) (ψ (ρ, θ)).1 (ψ (ρ, θ)).2|
        ≤ Cinv l * ∑ m ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (l + 1 - m),
            |planarIteratedPartial m q (reactionDiffusionOp2D ε b UBL ∘ ψ) ρ θ| := hinv_bd
      _ ≤ Cinv l * ∑ m ∈ Finset.range (l + 1), ∑ _q ∈ Finset.range (l + 1 - m),
            ((C_in l + C_tr l) * (ε⁻¹) ^ l *
              (ε * KBL * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦
            Finset.sum_le_sum fun q hq ↦ hcol_bound m q ?_) hCinv_nn
          have hm1 := Finset.mem_range.mp hm; have hq1 := Finset.mem_range.mp hq; omega
      _ ≤ CBL l * (ε⁻¹) ^ l * (ε * KBL * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) := by
          have hcount : (∑ _m ∈ Finset.range (l + 1), ∑ _q ∈ Finset.range (l + 1 - _m), (1 : ℝ)) ≤
              ((l : ℝ) + 1) ^ 2 := by
            calc ∑ m ∈ Finset.range (l + 1), ∑ _q ∈ Finset.range (l + 1 - m), (1 : ℝ)
                ≤ ∑ _m ∈ Finset.range (l + 1), ((l : ℝ) + 1) := by
                  refine Finset.sum_le_sum fun m _ ↦ ?_
                  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
                  exact_mod_cast (by omega : l + 1 - m ≤ l + 1)
              _ = ((l : ℝ) + 1) ^ 2 := by
                  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
                  push_cast; ring
          have hsum_fac : (∑ m ∈ Finset.range (l + 1), ∑ _q ∈ Finset.range (l + 1 - m),
                ((C_in l + C_tr l) * (ε⁻¹) ^ l *
                  (ε * KBL * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2))) =
              (∑ _m ∈ Finset.range (l + 1), ∑ _q ∈ Finset.range (l + 1 - _m), (1 : ℝ)) *
                ((C_in l + C_tr l) * (ε⁻¹) ^ l *
                  (ε * KBL * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            rw [← Finset.sum_mul]
          rw [hsum_fac]
          calc Cinv l * ((∑ _m ∈ Finset.range (l + 1), ∑ _q ∈ Finset.range (l + 1 - _m), (1 : ℝ)) *
                  ((C_in l + C_tr l) * (ε⁻¹) ^ l *
                    (ε * KBL * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2)))
              ≤ Cinv l * (((l : ℝ) + 1) ^ 2 * ((C_in l + C_tr l) * (ε⁻¹) ^ l *
                    (ε * KBL * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2))) := by
                gcongr
            _ = CBL l * (ε⁻¹) ^ l * (ε * KBL * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) := by
                dsimp [CBL]; ring
  · have hev_zero : UBL =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      refine Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds hx_img) fun y hy ↦ ?_
      by_cases hex : ∃ q ∈ Ioo (-ρ₀) ρ₀ ×ˢ (univ : Set ℝ), ψ q = y
      · rcases hex with ⟨q, hq, hq_eq⟩
        have habs : 2 * ρ₀ / 3 ≤ |q.1| := by
          by_contra hlt
          push Not at hlt
          obtain ⟨k_p, hk_p⟩ : ∃ k_p : ℤ, q.2 - (k_p : ℝ) * L ∈ Ico 0 L :=
            ⟨⌊q.2 / L⌋, by linarith [(le_div_iff₀ hL).mp (Int.floor_le (q.2 / L))],
              by linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (q.2 / L))]⟩
          let θ' := q.2 - (k_p : ℝ) * L
          have hper_ψ : Function.Periodic (fun t ↦ ψ (q.1, t)) L := fun t ↦
            boundaryCollarMap2D_periodic_snd hX_per hY_per q.1 t
          have hψ_eq : ψ (q.1, θ') = y := by
            have hm := hper_ψ.int_mul (-k_p) q.2
            simpa [θ', sub_eq_add_neg, neg_mul] using hm.trans hq_eq
          exact hy ⟨(q.1, θ'), ⟨abs_le.mp hlt.le, Ico_subset_Icc_self hk_p⟩, hψ_eq⟩
        have hev := pushCollar2D_eq_symm_collar hcol huBL_per (Ioo_subset_Icc_self hq.1) q.2
        rw [show boundaryCollarMap2D X Y (q.1, q.2) = y from hq_eq] at hev
        dsimp only [UBL]
        rw [hev, collarSymmetricCutoff_eq_zero hρ₀ habs, zero_mul]
      · exact pushCollar2D_eq_zero_of_notMem uBL hex
    have hev_op_zero : reactionDiffusionOp2D ε b UBL =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev_zero
      refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun y hy ↦ ?_⟩
      have hy_nhds : UBL =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ hball hz
      have h20 : planarIteratedPartial 2 0 UBL y.1 y.2 = 0 := by
        rw [planarIteratedPartial_congr_of_eventuallyEq_res hy_nhds 2 0,
          planarIteratedPartial_const]
        simp
      have h02 : planarIteratedPartial 0 2 UBL y.1 y.2 = 0 := by
        rw [planarIteratedPartial_congr_of_eventuallyEq_res hy_nhds 0 2,
          planarIteratedPartial_const]
        simp
      have h00 : UBL y = 0 := hball hy
      rw [reactionDiffusionOp2D_def, planarLaplacian_def, h20, h02, h00]; simp
    rw [planarIteratedPartial_congr_of_eventuallyEq_res hev_op_zero β₁ β₂,
      planarIteratedPartial_const, ite_self, abs_zero]
    have := (hCBL_pos l).le
    positivity

end PushforwardResidual

/-! ### 3. Constructive Vishik--Lyusternik Asymptotic Decomposition -/

section VishikLyusternikDecomposition

private def remainderSqConst (cb : ℝ) (Cg Mb Ch : ℕ → ℝ) : ℕ → ℝ
  | 0 => cb⁻¹ ^ 2 * Cg 0
  | 1 => (cb⁻¹ ^ 2 + cb⁻¹) * Cg 0
  | d + 2 => Ch (d + 2) * (cb⁻¹ ^ 2 * Cg 0 + ((d : ℝ) + 1) ^ 2 *
      (2 * ((((d : ℝ) + 1) ^ 4 * (Mb d) ^ 2) * remainderSqConst cb Cg Mb Ch d + Cg d)))

private lemma remainderSqConst_pos {cb : ℝ} (hcb : 0 < cb) {Cg Mb Ch : ℕ → ℝ}
    (hCg : ∀ l, 0 < Cg l) (hMb : ∀ l, 0 ≤ Mb l) (hCh : ∀ l, 0 < Ch l) :
    ∀ k : ℕ, 0 < remainderSqConst cb Cg Mb Ch k
  | 0 => mul_pos (sq_pos_of_pos (inv_pos.mpr hcb)) (hCg 0)
  | 1 => mul_pos (add_pos (sq_pos_of_pos (inv_pos.mpr hcb)) (inv_pos.mpr hcb)) (hCg 0)
  | d + 2 => by
      have ihd := remainderSqConst_pos hcb hCg hMb hCh d
      have hChd := hCh (d + 2)
      have hCgd := hCg d
      have _hMbd := hMb d
      have h0 : 0 < cb⁻¹ ^ 2 * Cg 0 := mul_pos (sq_pos_of_pos (inv_pos.mpr hcb)) (hCg 0)
      have htail : 0 ≤ ((d : ℝ) + 1) ^ 2 *
          (2 * ((((d : ℝ) + 1) ^ 4 * (Mb d) ^ 2) * remainderSqConst cb Cg Mb Ch d + Cg d)) := by
        positivity
      rw [remainderSqConst]
      exact mul_pos hChd (add_pos_of_pos_of_nonneg h0 htail)

/-- **Constructive Melenk--Schwab Vishik--Lyusternik decomposition** under standard Lean axioms:
on any real-analytic bounded planar domain $\Omega \subset \mathbb{R}^2$ with connected boundary
$\partial\Omega$ and real-analytic reaction--diffusion data $(b, f)$ satisfying $b \ge c_b > 0$ on
$\Omega$, for any decay threshold $\beta \in (0, \sqrt{c_b})$, $\Omega$ admits an inward boundary
collar chart $(L, \rho_0, X, Y, \chi)$ and uniform constants $C, K_w, K_1, K_2, K_3, K > 0$ and
$(C_{\mathrm{rem}, k})_{k \in \mathbb{N}}$ decomposing every smooth classical BVP solution $u$ as
$u = w_M + U_M^{\mathrm{BL}} + r_M$ whenever $\varepsilon \in (0, 1]$ and
$\varepsilon (2 M + 2) < K_3$. -/
theorem exists_melenkSchwab_planar_bdyLayer_decomposition
    {Ω : Set (ℝ × ℝ)} (hΩ : IsAnalyticBoundedDomain2D Ω) (hfr : IsConnected (frontier Ω))
    {b f : ℝ × ℝ → ℝ} (hbf : IsAnalyticReactionDiffusion2D Ω b f)
    {cb β : ℝ} (hcb : 0 < cb) (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt)
    (hβ0 : 0 < β) (hβ1 : β < Real.sqrt cb) :
    ∃ (L ρ₀ : ℝ) (X Y χ : ℝ → ℝ),
      IsBoundaryCollarChart2D Ω L ρ₀ X Y χ ∧
      ∃ C > 0, ∃ Kw > 0, ∃ K1 > 0, ∃ K2 > 0, ∃ K3 > 0, ∃ K > 0,
      ∃ Crem : ℕ → ℝ, (∀ k, 0 < Crem k) ∧
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ M : ℕ, ε * ((2 * M + 2 : ℕ) : ℝ) < K3 →
          ∀ u : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u →
            SatisfiesReactionDiffusionBVP2D Ω ε b f u →
            ∃ w_M uBL_M UBL_M r_M : ℝ × ℝ → ℝ,
              ContDiff ℝ (⊤ : ℕ∞) w_M ∧ ContDiff ℝ (⊤ : ℕ∞) uBL_M ∧
              ContDiff ℝ (⊤ : ℕ∞) UBL_M ∧ ContDiff ℝ (⊤ : ℕ∞) r_M ∧
              (∀ x ∈ closure Ω, u x = w_M x + UBL_M x + r_M x) ∧
              (∀ ρ θ : ℝ, uBL_M (ρ, θ + L) = uBL_M (ρ, θ)) ∧
              (∀ ρ ∈ Icc (0 : ℝ) ρ₀, ∀ θ : ℝ,
                UBL_M (boundaryCollarMap2D X Y (ρ, θ)) = χ ρ * uBL_M (ρ, θ)) ∧
              (∀ x ∈ closure Ω \ (boundaryCollarMap2D X Y '' (Icc 0 (2 * ρ₀ / 3) ×ˢ Ico 0 L)),
                UBL_M x = 0) ∧
              (∀ α₁ α₂ : ℕ, ∀ pt ∈ Ω,
                |planarIteratedPartial α₁ α₂ w_M pt.1 pt.2| ≤
                  C * Kw ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ)) ∧
              (∀ m q : ℕ, ∀ ρ ∈ Icc (0 : ℝ) ρ₀, ∀ θ ∈ Ico (0 : ℝ) L,
                |planarIteratedPartial m q uBL_M ρ θ| ≤
                  C * (q.factorial : ℝ) * K2 ^ q * K1 ^ m * (ε⁻¹) ^ m *
                    Real.exp (-β * ρ / ε)) ∧
              SatisfiesPlanarDirichletBC Ω r_M ∧
              (∀ k α₁ α₂ : ℕ, α₁ + α₂ ≤ k →
                Real.sqrt (∫ pt in Ω, (planarIteratedPartial α₁ α₂ r_M pt.1 pt.2) ^ 2) ≤
                  Crem k * (ε⁻¹) ^ k * (ε * K * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2)) := by
  have hΩ' := isAnalyticBoundedDomain2D_iff.mp hΩ
  have hΩ_open := hΩ'.2.1; have hΩ_bdd := hΩ'.2.2.1
  have hbf' := hbf
  rcases hbf' with
    ⟨Cf, _hCf, γf, _hγf, Cb, hCb, γb, hγb, cb', _hcb', hb_cd, hf_cd, _hf_bd, hb_bd, _hb_lo'⟩
  obtain ⟨L, ρ₀, X, Y, χ, hcol⟩ := exists_analyticCollarExtension2D hΩ hfr
  have hcol' := isAnalyticCollarExtension2D_iff.mp hcol
  have hchart := isBoundaryCollarChart2D_iff.mp hcol'.1
  have hX_cd := hchart.2.2.2.2.1; have hY_cd := hchart.2.2.2.2.2.1
  have hX_per := hchart.2.2.2.2.2.2.2.1; have hY_per := hchart.2.2.2.2.2.2.2.2.1
  have hfr_eq := hchart.2.2.2.2.2.2.2.2.2.2.2.1
  have hχ_one := hchart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Cw, hCw, Kw, hKw, K3w, hK3w, hw_cauchy⟩ :=
    exists_outerSeries_cauchy_bound hbf hcb hb_lo
  obtain ⟨Kres, hKres, Cres, hCres, hw_res⟩ :=
    exists_outerSeries_residual_bound hbf hcb hb_lo
  obtain ⟨Cb_bl, _hCb_bl, K1, hK1, K2, hK2, K3b, hK3b, huBL_bd⟩ :=
    exists_bdyLayerSeries_deriv_bound hcol hbf hcb hb_lo hβ0 hβ1
  obtain ⟨KBL, hKBL, K3BL, hK3BL, CBL, hCBL, hUBL_res⟩ :=
    exists_pushCollar_bdyLayerSeries_residual_bound hcol hbf hcb hb_lo hβ0 hβ1
  choose Ch_dir hCh_dir_pos hCh_dir using fun k : ℕ ↦
    exists_planar_hk_dirichlet_bound_of_collar hΩ_open hΩ_bdd hcol (max k 2) (le_max_right k 2)
  let VΩ : ℝ := (volume Ω).toReal + 1
  have hVΩ_pos : 0 < VΩ := by dsimp [VΩ]; positivity
  let Cg : ℕ → ℝ := fun l ↦ (Cres l + CBL l) ^ 2 * VΩ
  have hCg_pos : ∀ l, 0 < Cg l := fun l ↦ by
    dsimp [Cg]; exact mul_pos (sq_pos_of_pos (add_pos (hCres l) (hCBL l))) hVΩ_pos
  let γb1 : ℝ := max γb 1
  let Mb : ℕ → ℝ := fun d ↦
    (2 : ℝ) ^ (2 * d) * Cb * γb1 ^ d * (d.factorial : ℝ)
  have hMb_nn : ∀ d, 0 ≤ Mb d := fun d ↦ by dsimp [Mb, γb1]; positivity
  let Cb_leib : ℕ → ℝ := fun d ↦ ((d : ℝ) + 1) ^ 4 * (Mb d) ^ 2
  let Csq : ℕ → ℝ := remainderSqConst cb Cg Mb Ch_dir
  have hCsq_pos : ∀ k, 0 < Csq k :=
    remainderSqConst_pos hcb hCg_pos hMb_nn hCh_dir_pos
  let C : ℝ := max Cw Cb_bl
  let K3 : ℝ := min K3w (min K3b K3BL)
  let K : ℝ := max Kres KBL
  let Crem : ℕ → ℝ := fun k ↦ Real.sqrt (Csq k)
  refine ⟨L, ρ₀, X, Y, χ, hcol'.1, C, by positivity, Kw, hKw, K1, hK1, K2, hK2,
    K3, by positivity, K, by positivity, Crem, fun k ↦ Real.sqrt_pos.mpr (hCsq_pos k),
    fun ε hε M hM u hu_cd hu_bvp ↦ ?_⟩
  have hε0 : 0 < ε := hε.1; have hε1 : ε ≤ 1 := hε.2
  have hinv_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have hMw : ε * ((2 * M + 2 : ℕ) : ℝ) < K3w := lt_of_lt_of_le hM (min_le_left _ _)
  have hMb_lt : ε * ((2 * M + 2 : ℕ) : ℝ) < K3b :=
    lt_of_lt_of_le hM ((min_le_right _ _).trans (min_le_left _ _))
  have hMBL : ε * ((2 * M + 2 : ℕ) : ℝ) < K3BL :=
    lt_of_lt_of_le hM ((min_le_right _ _).trans (min_le_right _ _))
  let w_M := outerSeries cb b f ε M
  let uBL_M := bdyLayerSeries cb b f X Y ε M
  let UBL_M := pushCollar2D ρ₀ X Y uBL_M
  let r_M : ℝ × ℝ → ℝ := fun x ↦ u x - w_M x - UBL_M x
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w_M := contDiff_outerSeries hcb hb_cd hf_cd ε M
  have huBL_cd : ContDiff ℝ (⊤ : ℕ∞) uBL_M :=
    contDiff_bdyLayerSeries hcb hb_cd hf_cd hX_cd hY_cd ε M
  have huBL_per : ∀ ρ θ : ℝ, uBL_M (ρ, θ + L) = uBL_M (ρ, θ) :=
    bdyLayerSeries_periodic_snd cb b f hX_per hY_per ε M
  have hUBL_cd : ContDiff ℝ (⊤ : ℕ∞) UBL_M := contDiff_pushCollar2D hcol huBL_cd huBL_per
  have hr_cd : ContDiff ℝ (⊤ : ℕ∞) r_M := (hu_cd.sub hw_cd).sub hUBL_cd
  have hr_bc : SatisfiesPlanarDirichletBC Ω r_M := by
    rw [satisfiesPlanarDirichletBC_iff]
    intro x hx
    have hx' : x ∈ (fun s ↦ (X s, Y s)) '' Ico 0 L := hfr_eq.symm ▸ hx
    rcases hx' with ⟨θ, _, rfl⟩
    have hu0 : u (X θ, Y θ) = 0 := hu_bvp.2 (X θ, Y θ) hx
    have hcol0 := pushCollar2D_eq_collar hcol huBL_per
      (⟨le_rfl, hchart.2.1.le⟩ : (0 : ℝ) ∈ Icc 0 ρ₀) θ
    rw [show boundaryCollarMap2D X Y (0, θ) = (X θ, Y θ) by simp [boundaryCollarMap2D_def]] at hcol0
    have huBL0 : uBL_M (0, θ) = -w_M (X θ, Y θ) := bdyLayerSeries_zero_fst cb b f X Y ε M θ
    dsimp only [r_M, UBL_M]
    rw [hu0, hcol0, hχ_one 0 (div_nonneg hchart.2.1.le (by norm_num)), one_mul, huBL0]; ring
  let E : ℝ := (ε * K * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2)
  have _hE_nn : 0 ≤ E := by dsimp [E]; positivity
  let g : ℝ × ℝ → ℝ := reactionDiffusionOp2D ε b r_M
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    have heq : g = fun p ↦ -ε ^ 2 * (planarIteratedPartial 2 0 r_M p.1 p.2 +
        planarIteratedPartial 0 2 r_M p.1 p.2) + b p * r_M p :=
      funext fun p ↦ by dsimp [g]; rw [reactionDiffusionOp2D_def, planarLaplacian_def]
    rw [heq]
    exact (contDiff_const.mul ((contDiff_planarIteratedPartial hr_cd 2 0).add
      (contDiff_planarIteratedPartial hr_cd 0 2))).add (hb_cd.mul hr_cd)
  have hg_eq_Ω : ∀ pt ∈ Ω, g =ᶠ[𝓝 pt] fun x ↦
      -(reactionDiffusionOp2D ε b w_M x - f x) - reactionDiffusionOp2D ε b UBL_M x := by
    intro pt hpt
    refine Filter.eventually_of_mem (hΩ_open.mem_nhds hpt) fun x hx ↦ ?_
    have hu_pde : reactionDiffusionOp2D ε b u x = f x := hu_bvp.1 x hx
    have hr_lin : reactionDiffusionOp2D ε b r_M x =
        reactionDiffusionOp2D ε b u x - reactionDiffusionOp2D ε b w_M x -
          reactionDiffusionOp2D ε b UBL_M x := by
      have heq_r : r_M = fun z ↦ u z - w_M z - UBL_M z := rfl
      rw [reactionDiffusionOp2D_def, reactionDiffusionOp2D_def, reactionDiffusionOp2D_def,
        reactionDiffusionOp2D_def, planarLaplacian_def, planarLaplacian_def, planarLaplacian_def,
        planarLaplacian_def]
      have h20a := planarIteratedPartial_fun_sub (hu_cd.sub hw_cd) hUBL_cd 2 0 x.1 x.2
      have h20b := planarIteratedPartial_fun_sub hu_cd hw_cd 2 0 x.1 x.2
      have h02a := planarIteratedPartial_fun_sub (hu_cd.sub hw_cd) hUBL_cd 0 2 x.1 x.2
      have h02b := planarIteratedPartial_fun_sub hu_cd hw_cd 0 2 x.1 x.2
      rw [heq_r, h20a, h20b, h02a, h02b]
      dsimp only; ring
    dsimp only [g]
    rw [hr_lin, hu_pde]; ring
  have hg_pt_bd : ∀ l β₁ β₂ : ℕ, β₁ + β₂ ≤ l → ∀ pt ∈ Ω,
      |planarIteratedPartial β₁ β₂ g pt.1 pt.2| ≤ (Cres l + CBL l) * (ε⁻¹) ^ l * E := by
    intro l β₁ β₂ hβl pt hpt
    have hw_op_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ reactionDiffusionOp2D ε b w_M x - f x) := by
      have heq : (fun x ↦ reactionDiffusionOp2D ε b w_M x - f x) = fun x ↦
          -ε ^ 2 * (planarIteratedPartial 2 0 w_M x.1 x.2 +
            planarIteratedPartial 0 2 w_M x.1 x.2) + b x * w_M x - f x :=
        funext fun x ↦ by rw [reactionDiffusionOp2D_def, planarLaplacian_def]
      rw [heq]
      exact ((contDiff_const.mul ((contDiff_planarIteratedPartial hw_cd 2 0).add
        (contDiff_planarIteratedPartial hw_cd 0 2))).add (hb_cd.mul hw_cd)).sub hf_cd
    have hUBL_op_cd : ContDiff ℝ (⊤ : ℕ∞) (reactionDiffusionOp2D ε b UBL_M) := by
      have heq : reactionDiffusionOp2D ε b UBL_M = fun x ↦
          -ε ^ 2 * (planarIteratedPartial 2 0 UBL_M x.1 x.2 +
            planarIteratedPartial 0 2 UBL_M x.1 x.2) + b x * UBL_M x :=
        funext fun x ↦ by rw [reactionDiffusionOp2D_def, planarLaplacian_def]
      rw [heq]
      exact (contDiff_const.mul ((contDiff_planarIteratedPartial hUBL_cd 2 0).add
        (contDiff_planarIteratedPartial hUBL_cd 0 2))).add (hb_cd.mul hUBL_cd)
    rw [planarIteratedPartial_congr_of_eventuallyEq_res (hg_eq_Ω pt hpt) β₁ β₂,
      planarIteratedPartial_fun_sub hw_op_cd.neg hUBL_op_cd β₁ β₂ pt.1 pt.2,
      show (fun p ↦ -(reactionDiffusionOp2D ε b w_M p - f p)) =
        fun p ↦ (-1 : ℝ) * (reactionDiffusionOp2D ε b w_M p - f p) from
        funext fun _ ↦ by ring,
      planarIteratedPartial_const_mul]
    have hw1 := hw_res ε hε0 M l β₁ β₂ hβl pt (subset_closure hpt)
    have hU1 := hUBL_res ε hε M hMBL l β₁ β₂ hβl pt hpt
    have h1_inv : (1 : ℝ) ≤ (ε⁻¹) ^ l := one_le_pow₀ hinv_ge
    have hKw_E : (ε * Kres * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) ≤ E := by
      dsimp [E]; gcongr; exact le_max_left _ _
    have hKU_E : (ε * KBL * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) ≤ E := by
      dsimp [E]; gcongr; exact le_max_right _ _
    have hCres_nn := (hCres l).le
    have hCBL_nn := (hCBL l).le
    have hw2 : |planarIteratedPartial β₁ β₂
        (fun x ↦ reactionDiffusionOp2D ε b w_M x - f x) pt.1 pt.2| ≤
        Cres l * (ε⁻¹) ^ l * E := by
      calc |planarIteratedPartial β₁ β₂ (fun x ↦ reactionDiffusionOp2D ε b w_M x - f x) pt.1 pt.2|
          ≤ Cres l * 1 * (ε * Kres * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) := by simpa using hw1
        _ ≤ Cres l * (ε⁻¹) ^ l * E := by gcongr
    have hU2 : |planarIteratedPartial β₁ β₂ (reactionDiffusionOp2D ε b UBL_M) pt.1 pt.2| ≤
        CBL l * (ε⁻¹) ^ l * E := hU1.trans (by gcongr)
    calc |(-1 : ℝ) * planarIteratedPartial β₁ β₂
            (fun x ↦ reactionDiffusionOp2D ε b w_M x - f x) pt.1 pt.2 -
            planarIteratedPartial β₁ β₂ (reactionDiffusionOp2D ε b UBL_M) pt.1 pt.2|
        ≤ |(-1 : ℝ) * planarIteratedPartial β₁ β₂
            (fun x ↦ reactionDiffusionOp2D ε b w_M x - f x) pt.1 pt.2| +
          |planarIteratedPartial β₁ β₂ (reactionDiffusionOp2D ε b UBL_M) pt.1 pt.2| := abs_sub _ _
      _ = |planarIteratedPartial β₁ β₂
            (fun x ↦ reactionDiffusionOp2D ε b w_M x - f x) pt.1 pt.2| +
          |planarIteratedPartial β₁ β₂ (reactionDiffusionOp2D ε b UBL_M) pt.1 pt.2| := by
          rw [abs_mul, abs_neg, abs_one, one_mul]
      _ ≤ (Cres l + CBL l) * (ε⁻¹) ^ l * E := by linarith only [hw2, hU2]
  have hg_l2_bd : ∀ l β₁ β₂ : ℕ, β₁ + β₂ ≤ l →
      ∫ pt in Ω, planarIteratedPartial β₁ β₂ g pt.1 pt.2 ^ 2 ≤
        Cg l * (ε⁻¹) ^ (2 * l) * E ^ 2 := by
    intro l β₁ β₂ hβl
    let M_g : ℝ := (Cres l + CBL l) * (ε⁻¹) ^ l * E
    have hpt_sq : ∀ pt ∈ Ω, planarIteratedPartial β₁ β₂ g pt.1 pt.2 ^ 2 ≤ M_g ^ 2 := by
      intro pt hpt
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg_pt_bd l β₁ β₂ hβl pt hpt) 2
    have hint_g := integrableOn_sq_res hΩ_bdd
      (contDiff_planarIteratedPartial hg_cd β₁ β₂).continuous
    have hint_c : IntegrableOn (fun _ : ℝ × ℝ ↦ M_g ^ 2) Ω :=
      cont_integrableOn_of_isBounded_res hΩ_bdd continuous_const
    have hmono := setIntegral_mono_on hint_g hint_c hΩ_open.measurableSet hpt_sq
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hV_le : (volume Ω).toReal ≤ VΩ := by dsimp [VΩ]; linarith
    have hMg_eq : M_g ^ 2 * VΩ = Cg l * (ε⁻¹) ^ (2 * l) * E ^ 2 := by
      dsimp [M_g, Cg]; rw [mul_pow, mul_pow, ← pow_mul (ε⁻¹) l 2, mul_comm l 2]; ring
    exact hmono.trans ((mul_le_mul_of_nonneg_left hV_le (sq_nonneg M_g)).trans_eq'
      (by rw [mul_comm]; rfl) |>.trans_eq hMg_eq)
  have hr_sum_bd : ∀ k : ℕ,
      ∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁),
        ∫ pt in Ω, planarIteratedPartial α₁ α₂ r_M pt.1 pt.2 ^ 2 ≤
      Csq k * (ε⁻¹) ^ (2 * k) * E ^ 2 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        have hr_en := reactionDiffusion_l2_h1_bound hΩ_open hΩ_bdd hε0 hcb
          hb_cd.continuous.continuousOn hb_lo hr_cd hr_bc
        have hg0 := hg_l2_bd 0 0 0 le_rfl
        simp only [planarIteratedPartial_zero_zero, Nat.mul_zero, pow_zero, mul_one] at hg0
        have hr0 : ∫ pt in Ω, r_M pt ^ 2 ≤ Csq 0 * E ^ 2 := by
          have hC0_eq : Csq 0 = cb⁻¹ ^ 2 * Cg 0 := rfl
          rw [hC0_eq]
          calc ∫ pt in Ω, r_M pt ^ 2
              ≤ cb⁻¹ ^ 2 * ∫ pt in Ω, g pt ^ 2 := hr_en.1
            _ ≤ cb⁻¹ ^ 2 * (Cg 0 * E ^ 2) := mul_le_mul_of_nonneg_left hg0 (sq_nonneg _)
            _ = cb⁻¹ ^ 2 * Cg 0 * E ^ 2 := by ring
        rcases k with _ | _ | d
        · simpa [planarIteratedPartial_def] using hr0
        · have hC1_eq : Csq 1 = (cb⁻¹ ^ 2 + cb⁻¹) * Cg 0 := rfl
          have hsum_1 : ∑ α₁ ∈ Finset.range 2, ∑ α₂ ∈ Finset.range (2 - α₁),
                ∫ pt in Ω, planarIteratedPartial α₁ α₂ r_M pt.1 pt.2 ^ 2 =
              (∫ pt in Ω, r_M pt ^ 2) +
                ((∫ pt in Ω, planarPartialX r_M pt.1 pt.2 ^ 2) +
                  ∫ pt in Ω, planarPartialY r_M pt.1 pt.2 ^ 2) := by
            rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero,
              show 2 - 1 = 1 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
              Finset.sum_range_one]
            simp only [planarIteratedPartial_zero_zero, planarIteratedPartial_zero_one,
              planarIteratedPartial_one_zero]
            ring
          have hx_cont : Continuous (fun pt : ℝ × ℝ ↦ planarPartialX r_M pt.1 pt.2) := by
            have he : (fun pt : ℝ × ℝ ↦ planarPartialX r_M pt.1 pt.2) =
                fun pt ↦ planarIteratedPartial 1 0 r_M pt.1 pt.2 :=
              funext fun pt ↦ (planarIteratedPartial_one_zero r_M pt.1 pt.2).symm
            rw [he]; exact (contDiff_planarIteratedPartial hr_cd 1 0).continuous
          have hy_cont : Continuous (fun pt : ℝ × ℝ ↦ planarPartialY r_M pt.1 pt.2) := by
            have he : (fun pt : ℝ × ℝ ↦ planarPartialY r_M pt.1 pt.2) =
                fun pt ↦ planarIteratedPartial 0 1 r_M pt.1 pt.2 :=
              funext fun pt ↦ (planarIteratedPartial_zero_one r_M pt.1 pt.2).symm
            rw [he]; exact (contDiff_planarIteratedPartial hr_cd 0 1).continuous
          have hadd_g : (∫ pt in Ω, planarPartialX r_M pt.1 pt.2 ^ 2) +
                ∫ pt in Ω, planarPartialY r_M pt.1 pt.2 ^ 2 =
              ∫ pt in Ω, (planarPartialX r_M pt.1 pt.2 ^ 2 + planarPartialY r_M pt.1 pt.2 ^ 2) :=
            (integral_add (integrableOn_sq_res hΩ_bdd hx_cont)
              (integrableOn_sq_res hΩ_bdd hy_cont)).symm
          have hgrad_bd : ∫ pt in Ω, (planarPartialX r_M pt.1 pt.2 ^ 2 +
                planarPartialY r_M pt.1 pt.2 ^ 2) ≤ cb⁻¹ * Cg 0 * (ε⁻¹) ^ 2 * E ^ 2 := by
            have h1 : (cb * ε ^ 2)⁻¹ = cb⁻¹ * (ε⁻¹) ^ 2 := by rw [mul_inv, inv_pow]
            calc ∫ pt in Ω, (planarPartialX r_M pt.1 pt.2 ^ 2 +
                  planarPartialY r_M pt.1 pt.2 ^ 2)
                ≤ (cb * ε ^ 2)⁻¹ * ∫ pt in Ω, g pt ^ 2 := hr_en.2
              _ = cb⁻¹ * (ε⁻¹) ^ 2 * ∫ pt in Ω, g pt ^ 2 := by rw [h1]
              _ ≤ cb⁻¹ * (ε⁻¹) ^ 2 * (Cg 0 * E ^ 2) :=
                  mul_le_mul_of_nonneg_left hg0 (by positivity)
              _ = cb⁻¹ * Cg 0 * (ε⁻¹) ^ 2 * E ^ 2 := by ring
          have hinv2 : (1 : ℝ) ≤ (ε⁻¹) ^ 2 := one_le_pow₀ hinv_ge
          have hr0' : ∫ pt in Ω, r_M pt ^ 2 ≤ cb⁻¹ ^ 2 * Cg 0 * (ε⁻¹) ^ 2 * E ^ 2 :=
            hr0.trans (by
              have hC0_eq : Csq 0 = cb⁻¹ ^ 2 * Cg 0 := rfl
              rw [hC0_eq]
              calc cb⁻¹ ^ 2 * Cg 0 * E ^ 2 = cb⁻¹ ^ 2 * Cg 0 * 1 * E ^ 2 := by ring
                _ ≤ cb⁻¹ ^ 2 * Cg 0 * (ε⁻¹) ^ 2 * E ^ 2 := by
                    have := (hCg_pos 0).le; gcongr)
          rw [hsum_1, hadd_g, hC1_eq, Nat.mul_one]
          linarith only [hr0', hgrad_bd]
        · have hshift := (hCh_dir (d + 2)) r_M hr_cd hr_bc
          rw [max_eq_left (by omega : 2 ≤ d + 2), show d + 2 - 2 = d by omega] at hshift
          have ihd := ih d (by omega)
          have hlap_eq : planarLaplacian r_M = fun pt ↦ (ε⁻¹) ^ 2 * (b pt * r_M pt - g pt) := by
            ext pt
            dsimp only [g]
            rw [reactionDiffusionOp2D_def]
            have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε0.ne'
            field_simp [hε2]; ring
          have hlap_bd : ∀ β₁ β₂ : ℕ, β₁ + β₂ ≤ d →
              ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian r_M) pt.1 pt.2 ^ 2 ≤
                2 * (Cb_leib d * Csq d + Cg d) * (ε⁻¹) ^ (2 * (d + 2)) * E ^ 2 := by
            intro β₁ β₂ hβd
            have hlap_pt : ∀ pt : ℝ × ℝ,
                planarIteratedPartial β₁ β₂ (planarLaplacian r_M) pt.1 pt.2 =
                  (ε⁻¹) ^ 2 *
                    (planarIteratedPartial β₁ β₂ (fun x ↦ b x * r_M x) pt.1 pt.2 -
                      planarIteratedPartial β₁ β₂ g pt.1 pt.2) := fun pt ↦ by
              rw [hlap_eq, planarIteratedPartial_const_mul,
                planarIteratedPartial_fun_sub (hb_cd.mul hr_cd) hg_cd β₁ β₂]
            have hsub_sq :
                ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian r_M) pt.1 pt.2 ^ 2 ≤
                2 * (ε⁻¹) ^ 4 * ((∫ pt in Ω, planarIteratedPartial β₁ β₂
                    (fun x ↦ b x * r_M x) pt.1 pt.2 ^ 2) +
                  ∫ pt in Ω, planarIteratedPartial β₁ β₂ g pt.1 pt.2 ^ 2) := by
              simp_rw [hlap_pt]
              have hbr_int := integrableOn_sq_res hΩ_bdd
                (contDiff_planarIteratedPartial (hb_cd.mul hr_cd) β₁ β₂).continuous
              have hg_int := integrableOn_sq_res hΩ_bdd
                (contDiff_planarIteratedPartial hg_cd β₁ β₂).continuous
              have hlhs_int : IntegrableOn (fun pt : ℝ × ℝ ↦ ((ε⁻¹) ^ 2 *
                    (planarIteratedPartial β₁ β₂ (fun x ↦ b x * r_M x) pt.1 pt.2 -
                      planarIteratedPartial β₁ β₂ g pt.1 pt.2)) ^ 2) Ω :=
                integrableOn_sq_res hΩ_bdd (continuous_const.mul
                  ((contDiff_planarIteratedPartial (hb_cd.mul hr_cd) β₁ β₂).continuous.sub
                    (contDiff_planarIteratedPartial hg_cd β₁ β₂).continuous))
              have hrhs_int : IntegrableOn (fun pt : ℝ × ℝ ↦ 2 * (ε⁻¹) ^ 4 *
                    (planarIteratedPartial β₁ β₂ (fun x ↦ b x * r_M x) pt.1 pt.2 ^ 2 +
                      planarIteratedPartial β₁ β₂ g pt.1 pt.2 ^ 2)) Ω :=
                (hbr_int.add hg_int).const_mul (2 * (ε⁻¹) ^ 4)
              have hmono :=
                setIntegral_mono_on hlhs_int hrhs_int hΩ_open.measurableSet fun pt _ ↦ by
                  have h2 : (planarIteratedPartial β₁ β₂ (fun x ↦ b x * r_M x) pt.1 pt.2 -
                        planarIteratedPartial β₁ β₂ g pt.1 pt.2) ^ 2 ≤
                      2 * (planarIteratedPartial β₁ β₂ (fun x ↦ b x * r_M x) pt.1 pt.2 ^ 2 +
                        planarIteratedPartial β₁ β₂ g pt.1 pt.2 ^ 2) := by
                    nlinarith [sq_nonneg
                      (planarIteratedPartial β₁ β₂ (fun x ↦ b x * r_M x) pt.1 pt.2 +
                        planarIteratedPartial β₁ β₂ g pt.1 pt.2)]
                  rw [mul_pow, ← pow_mul]
                  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
              rw [integral_const_mul, integral_add hbr_int hg_int] at hmono
              exact hmono
            have hbr_bd :
                ∫ pt in Ω, planarIteratedPartial β₁ β₂ (fun x ↦ b x * r_M x) pt.1 pt.2 ^ 2 ≤
                Cb_leib d * Csq d * (ε⁻¹) ^ (2 * d) * E ^ 2 := by
              let t := Finset.range (β₁ + 1) ×ˢ Finset.range (β₂ + 1)
              have ht_card : (t.card : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by
                rw [Finset.card_product, Finset.card_range, Finset.card_range]
                have h1 : (β₁ : ℝ) + 1 ≤ (d : ℝ) + 1 := by
                  exact_mod_cast (by omega : β₁ + 1 ≤ d + 1)
                have h2 : (β₂ : ℝ) + 1 ≤ (d : ℝ) + 1 := by
                  exact_mod_cast (by omega : β₂ + 1 ≤ d + 1)
                push_cast; rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
              have hpt_le : ∀ pt ∈ Ω,
                  planarIteratedPartial β₁ β₂ (fun x ↦ b x * r_M x) pt.1 pt.2 ^ 2 ≤
                    ((d : ℝ) + 1) ^ 2 * (Mb d) ^ 2 * ∑ p ∈ t,
                      planarIteratedPartial (β₁ - p.1) (β₂ - p.2) r_M pt.1 pt.2 ^ 2 := by
                intro pt hpt
                rw [planarIteratedPartial_fun_mul hb_cd hr_cd β₁ β₂ pt.1 pt.2,
                  ← Finset.sum_product']
                have hcs := sq_sum_le_card_mul_sum_sq (s := t) (f := fun p ↦
                  (β₁.choose p.1 : ℝ) * (β₂.choose p.2 : ℝ) *
                    planarIteratedPartial p.1 p.2 b pt.1 pt.2 *
                    planarIteratedPartial (β₁ - p.1) (β₂ - p.2) r_M pt.1 pt.2)
                have hterm : ∀ p ∈ t, ((β₁.choose p.1 : ℝ) * (β₂.choose p.2 : ℝ) *
                      planarIteratedPartial p.1 p.2 b pt.1 pt.2 *
                      planarIteratedPartial (β₁ - p.1) (β₂ - p.2) r_M pt.1 pt.2) ^ 2 ≤
                    (Mb d) ^ 2 * planarIteratedPartial (β₁ - p.1) (β₂ - p.2) r_M pt.1 pt.2 ^ 2 := by
                  intro p hp
                  have hp1 : p.1 ≤ β₁ :=
                    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
                  have hp2 : p.2 ≤ β₂ :=
                    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
                  have hc1 : (β₁.choose p.1 : ℝ) ≤ (2 : ℝ) ^ d := by
                    exact_mod_cast (Nat.choose_le_two_pow β₁ p.1).trans
                      (Nat.pow_le_pow_right (by decide) (by omega))
                  have hc2 : (β₂.choose p.2 : ℝ) ≤ (2 : ℝ) ^ d := by
                    exact_mod_cast (Nat.choose_le_two_pow β₂ p.2).trans
                      (Nat.pow_le_pow_right (by decide) (by omega))
                  have hb_p := hb_bd p.1 p.2 pt hpt
                  have hγp : γb ^ (p.1 + p.2) ≤ γb1 ^ d :=
                    (pow_le_pow_left₀ hγb.le (le_max_left _ _) _).trans
                      (pow_le_pow_right₀ (le_max_right _ _) (by omega))
                  have hfacp : ((p.1 + p.2).factorial : ℝ) ≤ (d.factorial : ℝ) := by
                    exact_mod_cast Nat.factorial_le (by omega)
                  have hcoeff_abs : |(β₁.choose p.1 : ℝ) * (β₂.choose p.2 : ℝ) *
                        planarIteratedPartial p.1 p.2 b pt.1 pt.2| ≤ Mb d := by
                    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
                    calc (β₁.choose p.1 : ℝ) * (β₂.choose p.2 : ℝ) *
                          |planarIteratedPartial p.1 p.2 b pt.1 pt.2|
                        ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ d *
                            (Cb * γb ^ (p.1 + p.2) * ((p.1 + p.2).factorial : ℝ)) := by gcongr
                      _ ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ d * (Cb * γb1 ^ d * (d.factorial : ℝ)) := by
                          gcongr
                      _ = Mb d := by
                          dsimp [Mb]; rw [← pow_add, show d + d = 2 * d by omega]; ring
                  rw [mul_pow, ← sq_abs ((β₁.choose p.1 : ℝ) * _ * _)]
                  exact mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (abs_nonneg _) hcoeff_abs 2) (sq_nonneg _)
                have hsum_t := Finset.sum_le_sum hterm
                rw [← Finset.mul_sum] at hsum_t
                have := hMb_nn d
                calc (∑ p ∈ t, (β₁.choose p.1 : ℝ) * (β₂.choose p.2 : ℝ) *
                        planarIteratedPartial p.1 p.2 b pt.1 pt.2 *
                        planarIteratedPartial (β₁ - p.1) (β₂ - p.2) r_M pt.1 pt.2) ^ 2
                    ≤ (t.card : ℝ) * ((Mb d) ^ 2 * ∑ p ∈ t,
                        planarIteratedPartial (β₁ - p.1) (β₂ - p.2) r_M pt.1 pt.2 ^ 2) :=
                      hcs.trans (mul_le_mul_of_nonneg_left hsum_t (Nat.cast_nonneg _))
                  _ ≤ ((d : ℝ) + 1) ^ 2 * (Mb d) ^ 2 * ∑ p ∈ t,
                        planarIteratedPartial (β₁ - p.1) (β₂ - p.2) r_M pt.1 pt.2 ^ 2 := by
                      rw [← mul_assoc]; gcongr
              have hr_int_t : ∀ p ∈ t,
                  IntegrableOn
                    (fun pt ↦ planarIteratedPartial (β₁ - p.1) (β₂ - p.2) r_M pt.1 pt.2 ^ 2) Ω :=
                fun p _ ↦ integrableOn_sq_res hΩ_bdd
                  (contDiff_planarIteratedPartial hr_cd (β₁ - p.1) (β₂ - p.2)).continuous
              have hbr_int := integrableOn_sq_res hΩ_bdd
                (contDiff_planarIteratedPartial (hb_cd.mul hr_cd) β₁ β₂).continuous
              have hmono := setIntegral_mono_on hbr_int
                ((MeasureTheory.integrable_finsetSum t hr_int_t).const_mul _)
                hΩ_open.measurableSet hpt_le
              rw [integral_const_mul, MeasureTheory.integral_finsetSum t hr_int_t] at hmono
              have hsum_r : ∑ p ∈ t,
                    ∫ pt in Ω, planarIteratedPartial (β₁ - p.1) (β₂ - p.2) r_M pt.1 pt.2 ^ 2 ≤
                  ((d : ℝ) + 1) ^ 2 * (Csq d * (ε⁻¹) ^ (2 * d) * E ^ 2) := by
                have hterm : ∀ p ∈ t,
                    ∫ pt in Ω, planarIteratedPartial (β₁ - p.1) (β₂ - p.2) r_M pt.1 pt.2 ^ 2 ≤
                      Csq d * (ε⁻¹) ^ (2 * d) * E ^ 2 := fun p _hp ↦
                  (collar_single_le_double_sum_res (d := d) (by omega)
                    (f := fun a₁ a₂ ↦ ∫ pt in Ω, planarIteratedPartial a₁ a₂ r_M pt.1 pt.2 ^ 2)
                    (fun _ _ ↦ integral_sq_nonneg_res)).trans ihd
                have := (hCsq_pos d).le
                calc ∑ p ∈ t,
                      ∫ pt in Ω, planarIteratedPartial (β₁ - p.1) (β₂ - p.2) r_M pt.1 pt.2 ^ 2
                    ≤ ∑ _p ∈ t, (Csq d * (ε⁻¹) ^ (2 * d) * E ^ 2) := Finset.sum_le_sum hterm
                  _ = (t.card : ℝ) * (Csq d * (ε⁻¹) ^ (2 * d) * E ^ 2) := by simp [Finset.sum_const]
                  _ ≤ ((d : ℝ) + 1) ^ 2 * (Csq d * (ε⁻¹) ^ (2 * d) * E ^ 2) := by gcongr
              have := hMb_nn d
              calc ∫ pt in Ω, planarIteratedPartial β₁ β₂ (fun x ↦ b x * r_M x) pt.1 pt.2 ^ 2
                  ≤ ((d : ℝ) + 1) ^ 2 * (Mb d) ^ 2 *
                      (((d : ℝ) + 1) ^ 2 * (Csq d * (ε⁻¹) ^ (2 * d) * E ^ 2)) :=
                    hmono.trans (mul_le_mul_of_nonneg_left hsum_r (by positivity))
                _ = Cb_leib d * Csq d * (ε⁻¹) ^ (2 * d) * E ^ 2 := by dsimp [Cb_leib]; ring
            have hg_d := hg_l2_bd d β₁ β₂ hβd
            calc ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian r_M) pt.1 pt.2 ^ 2
                ≤ 2 * (ε⁻¹) ^ 4 * (Cb_leib d * Csq d * (ε⁻¹) ^ (2 * d) * E ^ 2 +
                    Cg d * (ε⁻¹) ^ (2 * d) * E ^ 2) :=
                  hsub_sq.trans (mul_le_mul_of_nonneg_left (add_le_add hbr_bd hg_d) (by positivity))
              _ = 2 * (Cb_leib d * Csq d + Cg d) * ((ε⁻¹) ^ 4 * (ε⁻¹) ^ (2 * d)) * E ^ 2 := by ring
              _ = 2 * (Cb_leib d * Csq d + Cg d) * (ε⁻¹) ^ (2 * (d + 2)) * E ^ 2 := by
                  rw [← pow_add, show 4 + 2 * d = 2 * (d + 2) by omega]
          have hsum_lap : ∑ β₁ ∈ Finset.range (d + 1), ∑ β₂ ∈ Finset.range (d + 1 - β₁),
                ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian r_M) pt.1 pt.2 ^ 2 ≤
              ((d : ℝ) + 1) ^ 2 *
                (2 * (Cb_leib d * Csq d + Cg d) * (ε⁻¹) ^ (2 * (d + 2)) * E ^ 2) := by
            have hcnt : (∑ β₁ ∈ Finset.range (d + 1), ∑ _β₂ ∈ Finset.range (d + 1 - β₁), (1 : ℝ)) ≤
                ((d : ℝ) + 1) ^ 2 := by
              calc ∑ β₁ ∈ Finset.range (d + 1), ∑ _β₂ ∈ Finset.range (d + 1 - β₁), (1 : ℝ)
                  ≤ ∑ _β₁ ∈ Finset.range (d + 1), ((d : ℝ) + 1) := by
                    refine Finset.sum_le_sum fun β₁ _ ↦ ?_
                    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
                    exact_mod_cast (by omega : d + 1 - β₁ ≤ d + 1)
                _ = ((d : ℝ) + 1) ^ 2 := by
                    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
                    push_cast; ring
            have hle := Finset.sum_le_sum fun β₁ (hβ₁ : β₁ ∈ Finset.range (d + 1)) ↦
              Finset.sum_le_sum fun β₂ (hβ₂ : β₂ ∈ Finset.range (d + 1 - β₁)) ↦
                hlap_bd β₁ β₂ (by
                  have h1 := Finset.mem_range.mp hβ₁; have h2 := Finset.mem_range.mp hβ₂; omega)
            have heq_const : (∑ β₁ ∈ Finset.range (d + 1), ∑ _β₂ ∈ Finset.range (d + 1 - β₁),
                  (2 * (Cb_leib d * Csq d + Cg d) * (ε⁻¹) ^ (2 * (d + 2)) * E ^ 2)) =
                (∑ β₁ ∈ Finset.range (d + 1), ∑ _β₂ ∈ Finset.range (d + 1 - β₁), (1 : ℝ)) *
                  (2 * (Cb_leib d * Csq d + Cg d) * (ε⁻¹) ^ (2 * (d + 2)) * E ^ 2) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
              rw [← Finset.sum_mul]
            rw [heq_const] at hle
            have := (hCsq_pos d).le; have := (hCg_pos d).le; have := hMb_nn d
            exact hle.trans (mul_le_mul_of_nonneg_right hcnt (by dsimp [Cb_leib]; positivity))
          have hinv_k : (1 : ℝ) ≤ (ε⁻¹) ^ (2 * (d + 2)) := one_le_pow₀ hinv_ge
          have hr0' : ∫ pt in Ω, r_M pt ^ 2 ≤
              cb⁻¹ ^ 2 * Cg 0 * (ε⁻¹) ^ (2 * (d + 2)) * E ^ 2 := by
            have hC0_eq : Csq 0 = cb⁻¹ ^ 2 * Cg 0 := rfl
            rw [hC0_eq] at hr0
            calc ∫ pt in Ω, r_M pt ^ 2 ≤ cb⁻¹ ^ 2 * Cg 0 * 1 * E ^ 2 := by simpa using hr0
              _ ≤ cb⁻¹ ^ 2 * Cg 0 * (ε⁻¹) ^ (2 * (d + 2)) * E ^ 2 := by
                  have := (hCg_pos 0).le; gcongr
          have hC_step : Csq (d + 2) = Ch_dir (d + 2) * (cb⁻¹ ^ 2 * Cg 0 + ((d : ℝ) + 1) ^ 2 *
              (2 * (Cb_leib d * Csq d + Cg d))) := rfl
          rw [hC_step]
          calc ∑ α₁ ∈ Finset.range (d + 2 + 1), ∑ α₂ ∈ Finset.range (d + 2 + 1 - α₁),
                ∫ pt in Ω, planarIteratedPartial α₁ α₂ r_M pt.1 pt.2 ^ 2
              ≤ Ch_dir (d + 2) * ((∫ pt in Ω, r_M pt ^ 2) +
                  ∑ β₁ ∈ Finset.range (d + 1), ∑ β₂ ∈ Finset.range (d + 1 - β₁),
                    ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian r_M) pt.1 pt.2 ^ 2) :=
                hshift
            _ ≤ Ch_dir (d + 2) * (cb⁻¹ ^ 2 * Cg 0 * (ε⁻¹) ^ (2 * (d + 2)) * E ^ 2 +
                  ((d : ℝ) + 1) ^ 2 * (2 * (Cb_leib d * Csq d + Cg d) *
                    (ε⁻¹) ^ (2 * (d + 2)) * E ^ 2)) :=
                mul_le_mul_of_nonneg_left (add_le_add hr0' hsum_lap) (hCh_dir_pos (d + 2)).le
            _ = _ := by ring
  refine ⟨w_M, uBL_M, UBL_M, r_M, hw_cd, huBL_cd, hUBL_cd, hr_cd,
    fun x _ ↦ by dsimp [r_M]; ring, huBL_per,
    fun ρ hρ θ ↦ pushCollar2D_eq_collar hcol huBL_per hρ θ,
    fun x hx ↦ pushCollar2D_eq_zero_outside_strip hcol uBL_M hx,
    fun α₁ α₂ pt hpt ↦ (hw_cauchy ε hε0 M hMw α₁ α₂ pt (subset_closure hpt)).1.trans (by
      gcongr; exact le_max_left _ _),
    fun m q ρ hρ θ _ ↦ (huBL_bd ε hε0 M hMb_lt m q ρ hρ.1 θ).trans (by
      gcongr; exact le_max_right _ _),
    hr_bc, fun k α₁ α₂ hαk ↦ ?_⟩
  have hsingle := (collar_single_le_double_sum_res (d := k) hαk
    (f := fun a₁ a₂ ↦ ∫ pt in Ω, planarIteratedPartial a₁ a₂ r_M pt.1 pt.2 ^ 2)
    (fun _ _ ↦ integral_sq_nonneg_res)).trans (hr_sum_bd k)
  have hsqrt := Real.sqrt_le_sqrt hsingle
  rw [show Csq k * (ε⁻¹) ^ (2 * k) * E ^ 2 = (Csq k) * ((ε⁻¹) ^ k * E) ^ 2 by
      rw [mul_pow, ← pow_mul (ε⁻¹) k 2, mul_comm k 2]; ring,
    Real.sqrt_mul (hCsq_pos k).le, Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt.trans_eq (by dsimp [Crem, E]; ring)

end VishikLyusternikDecomposition

end PaperLib.SingularReactionDiffusion

end
