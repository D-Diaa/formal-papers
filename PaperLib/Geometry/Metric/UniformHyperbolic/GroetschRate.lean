/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.UniformHyperbolic.IshikawaBound

/-!
# Quantitative Groetsch Theorem and Quadratic Asymptotic Regularity in CAT(0) Spaces

This module establishes the quantitative and unconditional Groetsch theorems for Krasnoselskii--Mann
iterations in uniformly convex $W$-hyperbolic spaces (modeled via reversible conical geodesic
bicombings) and specializes them to obtain uniform quadratic $O(1 / \varepsilon^2)$ rates of
asymptotic regularity on $\mathrm{CAT}(0)$ metric spaces:

- One-step and multi-step uniform-convexity descent inequalities (`mannAlpha`,
  `dist_mannIterate_succ_le_sub_eta`, `dist_mannIterate_succ_le_sub_tilde_eta`,
  `dist_mannIterate_add_one_le_sub_sum_eta`, `dist_mannIterate_add_one_le_sub_sum_tilde_eta`).
- Quantitative Groetsch theorem (`groetschRate`, `groetschReducedRate`,
  `dist_mannIterate_le_of_ge_groetschRate`, `dist_mannIterate_le_of_ge_groetschReducedRate`,
  `tendsto_dist_mannIterate_zero_of_approx_fixedPt`).
- Unconditional Groetsch theorem (`tendsto_dist_mannIterate_zero_of_fixedPt` and normed-space
  corollary `tendsto_mannIterate_zero_of_fixedPt`), proved without any $r$-monotonicity assumption
  on the modulus of uniform convexity via radial contraction along segments to the limiting
  distance $r_* = \inf_n d(x_n, p)$.
- Uniform diameter-based rates on bounded sets (`dist_mannIterate_lt_of_ge_groetschRate_diam`,
  `groetschConstRate`, `groetschConstReducedRate`) and explicit quadratic rates on $\mathrm{CAT}(0)$
  spaces (`catZeroGroetschRate`, `catZeroSharpGroetschRate`, `catZeroConstRate`,
  `catZeroSharpConstRate`).

## Main definitions

* `PaperLib.UniformHyperbolic.mannAlpha`, `PaperLib.UniformHyperbolic.groetschRate`,
  `PaperLib.UniformHyperbolic.groetschReducedRate`, `PaperLib.UniformHyperbolic.constWeightTheta`,
  `PaperLib.UniformHyperbolic.groetschConstRate`,
  `PaperLib.UniformHyperbolic.groetschConstReducedRate`.
* `PaperLib.UniformHyperbolic.catZeroGroetschRate`,
  `PaperLib.UniformHyperbolic.catZeroSharpGroetschRate`,
  `PaperLib.UniformHyperbolic.catZeroConstRate`,
  `PaperLib.UniformHyperbolic.catZeroSharpConstRate`.

## Main results

* `PaperLib.UniformHyperbolic.dist_mannIterate_succ_le_sub_eta`,
  `PaperLib.UniformHyperbolic.dist_mannIterate_succ_le_sub_tilde_eta`,
  `PaperLib.UniformHyperbolic.dist_mannIterate_add_one_le_sub_sum_eta`,
  `PaperLib.UniformHyperbolic.dist_mannIterate_add_one_le_sub_sum_tilde_eta`.
* `PaperLib.UniformHyperbolic.dist_mannIterate_le_of_ge_groetschRate`,
  `PaperLib.UniformHyperbolic.dist_mannIterate_le_of_ge_groetschReducedRate`,
  `PaperLib.UniformHyperbolic.tendsto_dist_mannIterate_zero_of_fixedPt`,
  `PaperLib.UniformHyperbolic.tendsto_mannIterate_zero_of_fixedPt`.
* `PaperLib.UniformHyperbolic.dist_mannIterate_lt_of_ge_groetschRate_diam`,
  `PaperLib.UniformHyperbolic.dist_mannIterate_lt_of_ge_groetschConstRate`,
  `PaperLib.UniformHyperbolic.dist_mannIterate_lt_of_ge_groetschConstReducedRate`.
* `PaperLib.UniformHyperbolic.dist_catZeroMannIterate_lt_of_ge_catZeroGroetschRate`,
  `PaperLib.UniformHyperbolic.dist_catZeroMannIterate_lt_of_ge_catZeroSharpGroetschRate`,
  `PaperLib.UniformHyperbolic.dist_catZeroMannIterate_lt_of_ge_catZeroConstRate`,
  `PaperLib.UniformHyperbolic.dist_catZeroMannIterate_lt_of_ge_catZeroSharpConstRate`,
  `PaperLib.UniformHyperbolic.isMannAsymptoticallyRegularOn_ofCATZeroSpace`.

## References

* U. Kohlenbach, *Applied Proof Theory: Proof Interpretations and Their Use in Mathematics*,
  Springer Monographs in Mathematics, Springer, 2008, `doi:10.1007/978-3-540-77533-1`.
* U. Kohlenbach and L. Leuștean, *Mann iterates of directionally nonexpansive mappings in
  hyperbolic spaces*, Abstract and Applied Analysis **2003** (2003), no. 8, 449–477,
  `doi:10.1155/S1085337503212021`.
* U. Kohlenbach, *On quantitative versions of theorems due to F. E. Browder and R. Wittmann*,
  Adv. Math. **226** (2011), no. 3, 2764–2795, `doi:10.1016/j.aim.2010.10.002`.
* K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge Studies in Advanced
  Mathematics, vol. 28, Cambridge University Press, 1990, `doi:10.1017/CBO9780511526152`.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften, vol. 319, Springer, 1999, `doi:10.1007/978-3-662-12494-9`.
-/

public section
noncomputable section

open Filter Finset Metric Set
open Metric (ConicalBicombing)
open scoped BigOperators Topology NNReal

namespace PaperLib.UniformHyperbolic

/-! ### 1. One-Step and Multi-Step Uniform-Convexity Descent Lemmas -/

section TechnicalDescent

variable {X : Type*} [MetricSpace X]

/-- Auxiliary approximate-fixed-point radius
`mannAlpha σ T lam x n y = dist x_n y + dist y (T y)`. -/
def mannAlpha (σ : ConicalBicombing X) (T : X → X) (lam : ℕ → ℝ) (x : X) (n : ℕ) (y : X) : ℝ :=
  dist (mannIterate σ T lam x n) y + dist y (T y)

/-- Definitional equality for `PaperLib.UniformHyperbolic.mannAlpha`. -/
theorem mannAlpha_def (σ : ConicalBicombing X) (T : X → X) (lam : ℕ → ℝ) (x : X) (n : ℕ)
    (y : X) :
    mannAlpha σ T lam x n y = dist (mannIterate σ T lam x n) y + dist y (T y) := by
  rw [mannAlpha]

/-- At `n = 0`, `mannAlpha σ T lam x 0 y = dist x y + dist y (T y)`. -/
@[simp, grind =]
theorem mannAlpha_zero (σ : ConicalBicombing X) (T : X → X) (lam : ℕ → ℝ) (x y : X) :
    mannAlpha σ T lam x 0 y = dist x y + dist y (T y) := by
  rw [mannAlpha]; rfl

/-- Bound `dist x_n (T x_n) ≤ 2 * mannAlpha σ T lam x n y` for `x, y ∈ C`. -/
theorem dist_mannIterate_le_two_mul_mannAlpha (σ : ConicalBicombing X) {C : Set X}
    (hC : σ.IsConvex C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1) {x y : X} (hx : x ∈ C) (hy : y ∈ C)
    (n : ℕ) :
    dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) ≤
      2 * mannAlpha σ T lam x n y := by
  have hxn : mannIterate σ T lam x n ∈ C := mannIterate_mem σ hC hMaps hlam hx n
  have hT_le : dist (T y) (T (mannIterate σ T lam x n)) ≤ dist y (mannIterate σ T lam x n) := by
    simpa using (lipschitzOnWith_iff_dist_le_mul.1 hLip) _ hy _ hxn
  have htr1 := dist_triangle (mannIterate σ T lam x n) y (T (mannIterate σ T lam x n))
  have htr2 := dist_triangle y (T y) (T (mannIterate σ T lam x n))
  rw [dist_comm y (mannIterate σ T lam x n)] at hT_le
  rw [mannAlpha_def]
  linarith [dist_nonneg (x := y) (y := T y)]

/-- **Main Technical Descent Lemma**:
under an $r$-antitone modulus of uniform convexity `η`, if `γ ≤ mannAlpha ≤ β, βTilde` and
`a ≤ dist x_n (T x_n)` with `γ, a > 0`, then
`dist x_{n + 1} y ≤ dist x_n y + dist y (T y) - 2 * γ * lam n * (1 - lam n) * η βTilde (a / β)`. -/
theorem dist_mannIterate_succ_le_sub_eta {σ : ConicalBicombing X} (hrev : IsReversible σ)
    {η : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η)
    (hanti : ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 → AntitoneOn (fun r ↦ η r ε) (Ioi 0)) {C : Set X}
    (hC : σ.IsConvex C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1) {x y : X} (hx : x ∈ C) (hy : y ∈ C)
    (n : ℕ) {γ β βTilde a : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hα_lo : γ ≤ mannAlpha σ T lam x n y) (hα_β : mannAlpha σ T lam x n y ≤ β)
    (hα_βTilde : mannAlpha σ T lam x n y ≤ βTilde)
    (ha_le : a ≤ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n))) :
    dist (mannIterate σ T lam x (n + 1)) y ≤
      dist (mannIterate σ T lam x n) y + dist y (T y) -
        2 * γ * lam n * (1 - lam n) * η βTilde (a / β) := by
  set α := mannAlpha σ T lam x n y
  have hα_pos : 0 < α := hγ.trans_le hα_lo
  have hβ_pos : 0 < β := hα_pos.trans_le hα_β
  have hβT_pos : 0 < βTilde := hα_pos.trans_le hα_βTilde
  have h2α := dist_mannIterate_le_two_mul_mannAlpha σ hC hMaps hLip hlam hx hy n
  have ha_2β : a ≤ 2 * β := ha_le.trans (h2α.trans (by linarith))
  have hε_mem : a / β ∈ Ioc (0 : ℝ) 2 :=
    ⟨div_pos ha hβ_pos, (div_le_iff₀ hβ_pos).2 (by linarith [ha_2β])⟩
  have hxn : mannIterate σ T lam x n ∈ C := mannIterate_mem σ hC hMaps hlam hx n
  have hxn_y : dist (mannIterate σ T lam x n) y ≤ α := by
    dsimp [α]; rw [mannAlpha_def]; linarith [dist_nonneg (x := y) (y := T y)]
  have hTxn_y : dist (T (mannIterate σ T lam x n)) y ≤ α := by
    have hT_le : dist (T (mannIterate σ T lam x n)) (T y) ≤ dist (mannIterate σ T lam x n) y := by
      simpa using (lipschitzOnWith_iff_dist_le_mul.1 hLip) _ hxn _ hy
    have htr := dist_triangle (T (mannIterate σ T lam x n)) (T y) y
    rw [dist_comm (T y) y] at htr
    dsimp [α]; rw [mannAlpha_def]; linarith
  have hsep : (a / β) * α ≤ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) := by
    have hle_a : (a / β) * α ≤ a := by
      calc
        (a / β) * α ≤ (a / β) * β :=
          mul_le_mul_of_nonneg_left hα_β (div_nonneg ha.le hβ_pos.le)
        _ = a := div_mul_cancel₀ a hβ_pos.ne'
    exact hle_a.trans ha_le
  have hstep := hη.dist_apply_le_one_sub_two_mul hrev hα_pos hε_mem (hlam n) hxn_y hTxn_y hsep
  have hη_ge : η βTilde (a / β) ≤ η α (a / β) := hanti hε_mem hα_pos hβT_pos hα_βTilde
  have hlam_nn : 0 ≤ 2 * lam n * (1 - lam n) := by nlinarith [(hlam n).1, (hlam n).2]
  have hprod_le : η βTilde (a / β) * γ ≤ η α (a / β) * α :=
    mul_le_mul hη_ge hα_lo hγ.le (hη hα_pos hε_mem).1.1.le
  have hmul_le := mul_le_mul_of_nonneg_left hprod_le hlam_nn
  change dist (mannIterate σ T lam x (n + 1)) y ≤ _ at hstep
  have hα_eq : α = dist (mannIterate σ T lam x n) y + dist y (T y) := rfl
  linarith

/-- Reduced-modulus one-step descent inequality when `η r ε = ε * ηTilde r ε` with `ηTilde r`
monotone on `(0, 2]`. -/
theorem dist_mannIterate_succ_le_sub_tilde_eta {σ : ConicalBicombing X} (hrev : IsReversible σ)
    {η ηTilde : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η)
    (hanti : ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 → AntitoneOn (fun r ↦ η r ε) (Ioi 0))
    (hfac : ∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Ioc (0 : ℝ) 2 → η r ε = ε * ηTilde r ε)
    (hmono : ∀ ⦃r : ℝ⦄, 0 < r → MonotoneOn (ηTilde r) (Ioc (0 : ℝ) 2)) {C : Set X}
    (hC : σ.IsConvex C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1) {x y : X} (hx : x ∈ C) (hy : y ∈ C)
    (n : ℕ) {δ a : ℝ} (ha : 0 < a) (hα_δ : mannAlpha σ T lam x n y ≤ δ)
    (ha_le : a ≤ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n))) :
    dist (mannIterate σ T lam x (n + 1)) y ≤
      dist (mannIterate σ T lam x n) y + dist y (T y) -
        2 * a * lam n * (1 - lam n) * ηTilde δ (a / δ) := by
  set α := mannAlpha σ T lam x n y
  have h2α := dist_mannIterate_le_two_mul_mannAlpha σ hC hMaps hLip hlam hx hy n
  have hα_pos : 0 < α := by linarith
  have hδ_pos : 0 < δ := hα_pos.trans_le hα_δ
  have hstep := dist_mannIterate_succ_le_sub_eta hrev hη hanti hC hMaps hLip hlam hx hy n
    hα_pos ha le_rfl le_rfl hα_δ ha_le
  have hε_α : a / α ∈ Ioc (0 : ℝ) 2 :=
    ⟨div_pos ha hα_pos, (div_le_iff₀ hα_pos).2 (by linarith)⟩
  have hε_δ : a / δ ∈ Ioc (0 : ℝ) 2 :=
    ⟨div_pos ha hδ_pos, (div_le_iff₀ hδ_pos).2 (by linarith)⟩
  have hε_le : a / δ ≤ a / α := div_le_div_of_nonneg_left ha.le hα_pos hα_δ
  have hrew : α * η δ (a / α) = a * ηTilde δ (a / α) := by
    rw [hfac hδ_pos hε_α, ← mul_assoc, mul_div_cancel₀ _ hα_pos.ne']
  have hm_le : ηTilde δ (a / δ) ≤ ηTilde δ (a / α) := hmono hδ_pos hε_δ hε_α hε_le
  have hcoeff_nn : 0 ≤ 2 * a * lam n * (1 - lam n) := by
    have hl : 0 ≤ lam n * (1 - lam n) := mul_nonneg (hlam n).1 (sub_nonneg.2 (hlam n).2)
    nlinarith
  have hsub_le := mul_le_mul_of_nonneg_left hm_le hcoeff_nn
  have halg : 2 * α * lam n * (1 - lam n) * η δ (a / α) =
      2 * a * lam n * (1 - lam n) * ηTilde δ (a / α) := by
    calc
      2 * α * lam n * (1 - lam n) * η δ (a / α)
        = 2 * lam n * (1 - lam n) * (α * η δ (a / α)) := by ring
      _ = 2 * lam n * (1 - lam n) * (a * ηTilde δ (a / α)) := by rw [hrew]
      _ = 2 * a * lam n * (1 - lam n) * ηTilde δ (a / α) := by ring
  linarith

/-- Multi-step summed uniform-convexity descent over `0 ≤ n ≤ N`. -/
theorem dist_mannIterate_add_one_le_sub_sum_eta {σ : ConicalBicombing X} (hrev : IsReversible σ)
    {η : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η)
    (hanti : ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 → AntitoneOn (fun r ↦ η r ε) (Ioi 0)) {C : Set X}
    (hC : σ.IsConvex C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1) {x y : X} (hx : x ∈ C) (hy : y ∈ C)
    (N : ℕ) {b c γ a d : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hxy : dist x y ≤ b) (hyTy : dist y (T y) ≤ c) (hd : ((N + 1 : ℕ) : ℝ) * c ≤ d)
    (hα : ∀ n ≤ N, γ ≤ mannAlpha σ T lam x n y)
    (ha_le : ∀ n ≤ N, a ≤ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n))) :
    dist (mannIterate σ T lam x (N + 1)) y ≤
      b + ((N + 1 : ℕ) : ℝ) * c -
        2 * γ * η (b + d) (a / (b + d)) * ∑ n ∈ Finset.range (N + 1), lam n * (1 - lam n) := by
  have hc_nn : 0 ≤ c := dist_nonneg.trans hyTy
  have hd_nn : 0 ≤ d := (mul_nonneg (Nat.cast_nonneg _) hc_nn).trans hd
  have hα_hi : ∀ n ≤ N, mannAlpha σ T lam x n y ≤ b + d := by
    intro n hn
    rw [mannAlpha_def]
    have hdr := dist_mannIterate_le_add_sum σ hC hMaps hLip hlam hx hy n
    have hsum_le : ∑ i ∈ Finset.range n, lam i ≤ (n : ℝ) := by
      calc
        ∑ i ∈ Finset.range n, lam i ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (hlam i).2
        _ = (n : ℝ) := by simp
    have hn_le : ((n : ℝ) + 1) * c ≤ ((N + 1 : ℕ) : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hn) hc_nn
    have hmul_le : (∑ i ∈ Finset.range n, lam i) * dist y (T y) + dist y (T y) ≤
        ((n : ℝ) + 1) * c := by
      calc
        (∑ i ∈ Finset.range n, lam i) * dist y (T y) + dist y (T y)
          = (∑ i ∈ Finset.range n, lam i + 1) * dist y (T y) := by ring
        _ ≤ ((n : ℝ) + 1) * c :=
          mul_le_mul (by linarith) hyTy dist_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hrec : ∀ m ≤ N + 1,
      dist (mannIterate σ T lam x m) y ≤
        dist x y + (m : ℝ) * dist y (T y) -
          2 * γ * η (b + d) (a / (b + d)) * ∑ n ∈ Finset.range m, lam n * (1 - lam n) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      have hmN : m ≤ N := Nat.lt_succ_iff.1 hm
      have ih := ihm (Nat.le_of_succ_le hm)
      have hstep := dist_mannIterate_succ_le_sub_eta hrev hη hanti hC hMaps hLip hlam hx hy m
        hγ ha (hα m hmN) (hα_hi m hmN) (hα_hi m hmN) (ha_le m hmN)
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  have hN := hrec (N + 1) le_rfl
  have hmul_c : ((N + 1 : ℕ) : ℝ) * dist y (T y) ≤ ((N + 1 : ℕ) : ℝ) * c :=
    mul_le_mul_of_nonneg_left hyTy (Nat.cast_nonneg _)
  linarith [hd_nn]

/-- Multi-step summed reduced-modulus descent over `0 ≤ n ≤ N`. -/
theorem dist_mannIterate_add_one_le_sub_sum_tilde_eta {σ : ConicalBicombing X}
    (hrev : IsReversible σ) {η ηTilde : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η)
    (hanti : ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 → AntitoneOn (fun r ↦ η r ε) (Ioi 0))
    (hfac : ∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Ioc (0 : ℝ) 2 → η r ε = ε * ηTilde r ε)
    (hmono : ∀ ⦃r : ℝ⦄, 0 < r → MonotoneOn (ηTilde r) (Ioc (0 : ℝ) 2)) {C : Set X}
    (hC : σ.IsConvex C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1) {x y : X} (hx : x ∈ C) (hy : y ∈ C)
    (N : ℕ) {b c a d : ℝ} (ha : 0 < a) (hxy : dist x y ≤ b)
    (hyTy : dist y (T y) ≤ c) (hd : ((N + 1 : ℕ) : ℝ) * c ≤ d)
    (ha_le : ∀ n ≤ N, a ≤ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n))) :
    dist (mannIterate σ T lam x (N + 1)) y ≤
      b + ((N + 1 : ℕ) : ℝ) * c -
        2 * a * ηTilde (b + d) (a / (b + d)) * ∑ n ∈ Finset.range (N + 1), lam n * (1 - lam n) := by
  have hc_nn : 0 ≤ c := dist_nonneg.trans hyTy
  have hd_nn : 0 ≤ d := (mul_nonneg (Nat.cast_nonneg _) hc_nn).trans hd
  have hα_hi : ∀ n ≤ N, mannAlpha σ T lam x n y ≤ b + d := by
    intro n hn
    rw [mannAlpha_def]
    have hdr := dist_mannIterate_le_add_sum σ hC hMaps hLip hlam hx hy n
    have hsum_le : ∑ i ∈ Finset.range n, lam i ≤ (n : ℝ) := by
      calc
        ∑ i ∈ Finset.range n, lam i ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (hlam i).2
        _ = (n : ℝ) := by simp
    have hn_le : ((n : ℝ) + 1) * c ≤ ((N + 1 : ℕ) : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hn) hc_nn
    have hmul_le : (∑ i ∈ Finset.range n, lam i) * dist y (T y) + dist y (T y) ≤
        ((n : ℝ) + 1) * c := by
      calc
        (∑ i ∈ Finset.range n, lam i) * dist y (T y) + dist y (T y)
          = (∑ i ∈ Finset.range n, lam i + 1) * dist y (T y) := by ring
        _ ≤ ((n : ℝ) + 1) * c :=
          mul_le_mul (by linarith) hyTy dist_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hrec : ∀ m ≤ N + 1,
      dist (mannIterate σ T lam x m) y ≤
        dist x y + (m : ℝ) * dist y (T y) -
          2 * a * ηTilde (b + d) (a / (b + d)) * ∑ n ∈ Finset.range m, lam n * (1 - lam n) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      have hmN : m ≤ N := Nat.lt_succ_iff.1 hm
      have ih := ihm (Nat.le_of_succ_le hm)
      have hstep := dist_mannIterate_succ_le_sub_tilde_eta hrev hη hanti hfac hmono hC hMaps
        hLip hlam hx hy m ha (hα_hi m hmN) (ha_le m hmN)
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  have hN := hrec (N + 1) le_rfl
  have hmul_c : ((N + 1 : ℕ) : ℝ) * dist y (T y) ≤ ((N + 1 : ℕ) : ℝ) * c :=
    mul_le_mul_of_nonneg_left hyTy (Nat.cast_nonneg _)
  linarith [hd_nn]

end TechnicalDescent

/-! ### 2. Quantitative and Unconditional Groetsch Theorems -/

section GroetschMain

variable {X : Type*} [MetricSpace X]

/-- Quantitative Groetsch rate functional
`groetschRate η ε b θ = if ε < 2 * b then θ ⌈(b + 1) / (ε * η (b + 1) (ε / (b + 1)))⌉ else 0`. -/
def groetschRate (η : ℝ → ℝ → ℝ) (ε b : ℝ) (θ : ℕ → ℕ) : ℕ :=
  if ε < 2 * b then θ (Nat.ceil ((b + 1) / (ε * η (b + 1) (ε / (b + 1))))) else 0

/-- Definitional equality for `PaperLib.UniformHyperbolic.groetschRate`. -/
theorem groetschRate_def (η : ℝ → ℝ → ℝ) (ε b : ℝ) (θ : ℕ → ℕ) :
    groetschRate η ε b θ =
      if ε < 2 * b then θ (Nat.ceil ((b + 1) / (ε * η (b + 1) (ε / (b + 1))))) else 0 := by
  rw [groetschRate]

/-- Reduced quantitative Groetsch rate functional when `η r ε = ε * ηTilde r ε`:
`groetschReducedRate ηTilde ε b θ =
  if ε < 2 * b then θ ⌈(b + 1) / (2 * ε * ηTilde (b + 1) (ε / (b + 1)))⌉ else 0`. -/
def groetschReducedRate (ηTilde : ℝ → ℝ → ℝ) (ε b : ℝ) (θ : ℕ → ℕ) : ℕ :=
  if ε < 2 * b then θ (Nat.ceil ((b + 1) / (2 * ε * ηTilde (b + 1) (ε / (b + 1))))) else 0

/-- Definitional equality for `PaperLib.UniformHyperbolic.groetschReducedRate`. -/
theorem groetschReducedRate_def (ηTilde : ℝ → ℝ → ℝ) (ε b : ℝ) (θ : ℕ → ℕ) :
    groetschReducedRate ηTilde ε b θ =
      if ε < 2 * b then θ (Nat.ceil ((b + 1) / (2 * ε * ηTilde (b + 1) (ε / (b + 1))))) else 0 := by
  rw [groetschReducedRate]

private lemma dist_mannIterate_le_two_mul_of_approx {σ : ConicalBicombing X} {C : Set X}
    (hC : σ.IsConvex C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1) {x : X} (hx : x ∈ C) {b : ℝ}
    (happrox : ∀ δ > 0, ∃ y ∈ C, dist x y ≤ b ∧ dist y (T y) < δ) (n : ℕ) :
    dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) ≤ 2 * b := by
  have h0 : dist x (T x) ≤ 2 * b := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨y, hy, hxy, hyTy⟩ := happrox δ hδ
    have hT_le : dist (T y) (T x) ≤ dist y x := by
      simpa using (lipschitzOnWith_iff_dist_le_mul.1 hLip) _ hy _ hx
    have htr1 := dist_triangle x y (T x)
    have htr2 := dist_triangle y (T y) (T x)
    rw [dist_comm y x] at hT_le
    linarith
  exact (antitone_dist_mannIterate_apply σ hC hMaps hLip hlam hx (Nat.zero_le n)).trans h0

/-- Strict quantitative Groetsch bound in the nontrivial regime `0 < ε < 2 * b`. -/
theorem dist_mannIterate_lt_of_lt_two_mul_of_ge_groetschRate {σ : ConicalBicombing X}
    (hrev : IsReversible σ) {η : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η)
    (hanti : ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 → AntitoneOn (fun r ↦ η r ε) (Ioi 0)) {C : Set X}
    (hC : σ.IsConvex C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1) {θ : ℕ → ℕ}
    (hθ : ∀ m : ℕ, (m : ℝ) ≤ ∑ k ∈ Finset.range (θ m + 1), lam k * (1 - lam k)) {x : X}
    (hx : x ∈ C) {b : ℝ} (happrox : ∀ δ > 0, ∃ y ∈ C, dist x y ≤ b ∧ dist y (T y) < δ)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 2 * b) {n : ℕ} (hn : groetschRate η ε b θ ≤ n) :
    dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) < ε := by
  have hb1 : 0 < b + 1 := by linarith
  have hε_mem : ε / (b + 1) ∈ Ioc (0 : ℝ) 2 :=
    ⟨div_pos hε hb1, (div_le_iff₀ hb1).2 (by linarith)⟩
  have hη_pos : 0 < η (b + 1) (ε / (b + 1)) := (hη hb1 hε_mem).1.1
  let K : ℕ := Nat.ceil ((b + 1) / (ε * η (b + 1) (ε / (b + 1))))
  let N : ℕ := θ K
  have hN_eq : groetschRate η ε b θ = N := by
    rw [groetschRate_def, ite_eq_left_of_eq_true _ _ (eq_true hε_lt)]
  rw [hN_eq] at hn
  have hanti_d := antitone_dist_mannIterate_apply σ hC hMaps hLip hlam hx
  by_contra hge
  have hε_le_n : ε ≤ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) := not_lt.1 hge
  have hall_N : ∀ k ≤ N, ε ≤ dist (mannIterate σ T lam x k) (T (mannIterate σ T lam x k)) :=
    fun k hk ↦ hε_le_n.trans (hanti_d (hk.trans hn))
  let δ : ℝ := 1 / (2 * ((N + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨y, hy, hxy, hyTy⟩ := happrox δ hδ_pos
  have hα_lo : ∀ k ≤ N, ε / 2 ≤ mannAlpha σ T lam x k y := fun k hk ↦ by
    have h2 := dist_mannIterate_le_two_mul_mannAlpha σ hC hMaps hLip hlam hx hy k
    linarith [hall_N k hk]
  have hN1_δ : ((N + 1 : ℕ) : ℝ) * δ = 1 / 2 := by
    dsimp [δ]; field_simp [Nat.cast_add_one_ne_zero N]
  have hdesc := dist_mannIterate_add_one_le_sub_sum_eta hrev hη hanti hC hMaps hLip hlam hx hy N
    (half_pos hε) hε hxy hyTy.le (d := 1) (by linarith) hα_lo hall_N
  have hsum_ge : (K : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), lam k * (1 - lam k) := hθ K
  have hK_ge : (b + 1) / (ε * η (b + 1) (ε / (b + 1))) ≤ (K : ℝ) := Nat.le_ceil _
  have hprod_ge : b + 1 ≤ ε * η (b + 1) (ε / (b + 1)) * (K : ℝ) :=
    (div_le_iff₀' (mul_pos hε hη_pos)).1 hK_ge
  have hprod_sum : b + 1 ≤
      2 * (ε / 2) * η (b + 1) (ε / (b + 1)) * ∑ k ∈ Finset.range (N + 1), lam k * (1 - lam k) := by
    calc
      b + 1 ≤ ε * η (b + 1) (ε / (b + 1)) * (K : ℝ) := hprod_ge
      _ ≤ ε * η (b + 1) (ε / (b + 1)) * ∑ k ∈ Finset.range (N + 1), lam k * (1 - lam k) :=
        mul_le_mul_of_nonneg_left hsum_ge (mul_pos hε hη_pos).le
      _ = 2 * (ε / 2) * η (b + 1) (ε / (b + 1)) *
          ∑ k ∈ Finset.range (N + 1), lam k * (1 - lam k) := by ring
  linarith [dist_nonneg (x := mannIterate σ T lam x (N + 1)) (y := y)]

/-- **Quantitative Groetsch Theorem in Uniformly Convex Hyperbolic Spaces**:
for every `ε > 0` and every `n ≥ groetschRate η ε b θ`, `dist x_n (T x_n) ≤ ε`. -/
theorem dist_mannIterate_le_of_ge_groetschRate {σ : ConicalBicombing X} (hrev : IsReversible σ)
    {η : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η)
    (hanti : ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 → AntitoneOn (fun r ↦ η r ε) (Ioi 0)) {C : Set X}
    (hC : σ.IsConvex C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1) {θ : ℕ → ℕ}
    (hθ : ∀ m : ℕ, (m : ℝ) ≤ ∑ k ∈ Finset.range (θ m + 1), lam k * (1 - lam k)) {x : X}
    (hx : x ∈ C) {b : ℝ} (happrox : ∀ δ > 0, ∃ y ∈ C, dist x y ≤ b ∧ dist y (T y) < δ)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : groetschRate η ε b θ ≤ n) :
    dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) ≤ ε := by
  by_cases hlt : ε < 2 * b
  · exact (dist_mannIterate_lt_of_lt_two_mul_of_ge_groetschRate hrev hη hanti hC hMaps hLip hlam
      hθ hx happrox hε hlt hn).le
  · exact (dist_mannIterate_le_two_mul_of_approx hC hMaps hLip hlam hx happrox n).trans
      (not_lt.1 hlt)

/-- Asymptotic regularity limit `dist x_n (T x_n) → 0` under the hypotheses of the quantitative
Groetsch theorem. -/
theorem tendsto_dist_mannIterate_zero_of_approx_fixedPt {σ : ConicalBicombing X}
    (hrev : IsReversible σ) {η : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η)
    (hanti : ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 → AntitoneOn (fun r ↦ η r ε) (Ioi 0)) {C : Set X}
    (hC : σ.IsConvex C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1) {θ : ℕ → ℕ}
    (hθ : ∀ m : ℕ, (m : ℝ) ≤ ∑ k ∈ Finset.range (θ m + 1), lam k * (1 - lam k)) {x : X}
    (hx : x ∈ C) {b : ℝ} (happrox : ∀ δ > 0, ∃ y ∈ C, dist x y ≤ b ∧ dist y (T y) < δ) :
    Tendsto (fun n ↦ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨groetschRate η (ε / 2) b θ, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have hle := dist_mannIterate_le_of_ge_groetschRate hrev hη hanti hC hMaps hLip hlam hθ hx
    happrox (half_pos hε) hn
  linarith

/-- Strict reduced-modulus Groetsch bound in the nontrivial regime `0 < ε < 2 * b`. -/
theorem dist_mannIterate_lt_of_lt_two_mul_of_ge_groetschReducedRate {σ : ConicalBicombing X}
    (hrev : IsReversible σ) {η ηTilde : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η)
    (hanti : ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 → AntitoneOn (fun r ↦ η r ε) (Ioi 0))
    (hfac : ∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Ioc (0 : ℝ) 2 → η r ε = ε * ηTilde r ε)
    (hmono : ∀ ⦃r : ℝ⦄, 0 < r → MonotoneOn (ηTilde r) (Ioc (0 : ℝ) 2)) {C : Set X}
    (hC : σ.IsConvex C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1) {θ : ℕ → ℕ}
    (hθ : ∀ m : ℕ, (m : ℝ) ≤ ∑ k ∈ Finset.range (θ m + 1), lam k * (1 - lam k)) {x : X}
    (hx : x ∈ C) {b : ℝ} (happrox : ∀ δ > 0, ∃ y ∈ C, dist x y ≤ b ∧ dist y (T y) < δ)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 2 * b) {n : ℕ} (hn : groetschReducedRate ηTilde ε b θ ≤ n) :
    dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) < ε := by
  have hb1 : 0 < b + 1 := by linarith
  have hε_mem : ε / (b + 1) ∈ Ioc (0 : ℝ) 2 :=
    ⟨div_pos hε hb1, (div_le_iff₀ hb1).2 (by linarith)⟩
  have hη_pos : 0 < η (b + 1) (ε / (b + 1)) := (hη hb1 hε_mem).1.1
  have hηT_pos : 0 < ηTilde (b + 1) (ε / (b + 1)) := by
    have hf := hfac hb1 hε_mem
    exact pos_of_mul_pos_right (hf ▸ hη_pos) hε_mem.1.le
  let K : ℕ := Nat.ceil ((b + 1) / (2 * ε * ηTilde (b + 1) (ε / (b + 1))))
  let N : ℕ := θ K
  have hN_eq : groetschReducedRate ηTilde ε b θ = N := by
    rw [groetschReducedRate_def, ite_eq_left_of_eq_true _ _ (eq_true hε_lt)]
  rw [hN_eq] at hn
  have hanti_d := antitone_dist_mannIterate_apply σ hC hMaps hLip hlam hx
  by_contra hge
  have hε_le_n : ε ≤ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) := not_lt.1 hge
  have hall_N : ∀ k ≤ N, ε ≤ dist (mannIterate σ T lam x k) (T (mannIterate σ T lam x k)) :=
    fun k hk ↦ hε_le_n.trans (hanti_d (hk.trans hn))
  let δ : ℝ := 1 / (2 * ((N + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨y, hy, hxy, hyTy⟩ := happrox δ hδ_pos
  have hN1_δ : ((N + 1 : ℕ) : ℝ) * δ = 1 / 2 := by
    dsimp [δ]; field_simp [Nat.cast_add_one_ne_zero N]
  have hdesc := dist_mannIterate_add_one_le_sub_sum_tilde_eta hrev hη hanti hfac hmono hC hMaps
    hLip hlam hx hy N hε hxy hyTy.le (d := 1) (by linarith) hall_N
  have hsum_ge : (K : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), lam k * (1 - lam k) := hθ K
  have hK_ge : (b + 1) / (2 * ε * ηTilde (b + 1) (ε / (b + 1))) ≤ (K : ℝ) := Nat.le_ceil _
  have hprod_ge : b + 1 ≤ 2 * ε * ηTilde (b + 1) (ε / (b + 1)) * (K : ℝ) :=
    (div_le_iff₀' (by positivity)).1 hK_ge
  have hprod_sum : b + 1 ≤
      2 * ε * ηTilde (b + 1) (ε / (b + 1)) * ∑ k ∈ Finset.range (N + 1), lam k * (1 - lam k) :=
    hprod_ge.trans (mul_le_mul_of_nonneg_left hsum_ge (by positivity))
  linarith [dist_nonneg (x := mannIterate σ T lam x (N + 1)) (y := y)]

/-- Reduced-modulus quantitative Groetsch bound `dist x_n (T x_n) ≤ ε` for all `ε > 0` and
`n ≥ groetschReducedRate ηTilde ε b θ`. -/
theorem dist_mannIterate_le_of_ge_groetschReducedRate {σ : ConicalBicombing X}
    (hrev : IsReversible σ) {η ηTilde : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η)
    (hanti : ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 → AntitoneOn (fun r ↦ η r ε) (Ioi 0))
    (hfac : ∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Ioc (0 : ℝ) 2 → η r ε = ε * ηTilde r ε)
    (hmono : ∀ ⦃r : ℝ⦄, 0 < r → MonotoneOn (ηTilde r) (Ioc (0 : ℝ) 2)) {C : Set X}
    (hC : σ.IsConvex C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1) {θ : ℕ → ℕ}
    (hθ : ∀ m : ℕ, (m : ℝ) ≤ ∑ k ∈ Finset.range (θ m + 1), lam k * (1 - lam k)) {x : X}
    (hx : x ∈ C) {b : ℝ} (happrox : ∀ δ > 0, ∃ y ∈ C, dist x y ≤ b ∧ dist y (T y) < δ)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : groetschReducedRate ηTilde ε b θ ≤ n) :
    dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) ≤ ε := by
  by_cases hlt : ε < 2 * b
  · exact (dist_mannIterate_lt_of_lt_two_mul_of_ge_groetschReducedRate hrev hη hanti hfac hmono
      hC hMaps hLip hlam hθ hx happrox hε hlt hn).le
  · exact (dist_mannIterate_le_two_mul_of_approx hC hMaps hLip hlam hx happrox n).trans
      (not_lt.1 hlt)

/-- **Unconditional Groetsch Theorem in Uniformly Convex Hyperbolic Spaces**:
for *any* uniformly convex reversible conical bicombing `σ` (with no $r$-monotonicity hypothesis on
its modulus), if `T : C → C` is nonexpansive with at least one fixed point `p ∈ C` and
`∑ lam_n * (1 - lam_n) = +∞`, then `dist x_n (T x_n) → 0` for every `x ∈ C`. -/
theorem tendsto_dist_mannIterate_zero_of_fixedPt {σ : ConicalBicombing X} (hrev : IsReversible σ)
    (hUC : IsUniformConvex σ) {C : Set X} (hC : σ.IsConvex C) {T : X → X} (hMaps : MapsTo T C C)
    (hLip : LipschitzOnWith 1 T C) {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1)
    (hdiv : ¬ Summable (fun n ↦ lam n * (1 - lam n))) {p : X} (hpC : p ∈ C)
    (hp : Function.IsFixedPt T p) {x : X} (hx : x ∈ C) :
    Tendsto (fun n ↦ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)))
      atTop (𝓝 0) := by
  have hanti_p : Antitone (fun n ↦ dist (mannIterate σ T lam x n) p) :=
    antitone_nat_of_succ_le fun n ↦ by
      have h := dist_mannIterate_succ_le σ hC hMaps hLip hlam hx hpC n
      rw [hp.eq, dist_self, mul_zero, add_zero] at h
      exact h
  have hbdd_p : BddBelow (range fun n ↦ dist (mannIterate σ T lam x n) p) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  set rStar : ℝ := ⨅ n, dist (mannIterate σ T lam x n) p
  have hlim_p : Tendsto (fun n ↦ dist (mannIterate σ T lam x n) p) atTop (𝓝 rStar) :=
    tendsto_atTop_ciInf hanti_p hbdd_p
  have hrStar_nn : 0 ≤ rStar := Real.iInf_nonneg fun _ ↦ dist_nonneg
  have hr_ge : ∀ n, rStar ≤ dist (mannIterate σ T lam x n) p := fun n ↦ ciInf_le hbdd_p n
  have hd_le_2p : ∀ n, dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) ≤
      2 * dist (mannIterate σ T lam x n) p := fun n ↦ by
    have hxn := mannIterate_mem σ hC hMaps hlam hx n
    have hTp : dist (T p) (T (mannIterate σ T lam x n)) ≤ dist p (mannIterate σ T lam x n) := by
      simpa using (lipschitzOnWith_iff_dist_le_mul.1 hLip) _ hpC _ hxn
    rw [hp.eq, dist_comm p (mannIterate σ T lam x n)] at hTp
    linarith [dist_triangle (mannIterate σ T lam x n) p (T (mannIterate σ T lam x n))]
  rcases hrStar_nn.eq_or_lt with hr0 | hr_pos
  · refine squeeze_zero (fun _ ↦ dist_nonneg) hd_le_2p ?_
    simpa [← hr0] using hlim_p.const_mul 2
  · have hanti_d := antitone_dist_mannIterate_apply σ hC hMaps hLip hlam hx
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨a, ha_pos, ha_ev⟩ := hnot
    have ha_all : ∀ n, a ≤ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) := by
      intro n
      obtain ⟨m, hmn, hm⟩ := ha_ev n
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hm
      exact hm.trans (hanti_d hmn)
    have ha_le_2r : a ≤ 2 * rStar :=
      ge_of_tendsto (hlim_p.const_mul 2)
        (Eventually.of_forall fun n ↦ (ha_all n).trans (hd_le_2p n))
    have hε_mem : a / (2 * rStar) ∈ Ioc (0 : ℝ) 2 :=
      ⟨div_pos ha_pos (by positivity), (div_le_iff₀ (by positivity)).2 (by linarith)⟩
    obtain ⟨η, hη⟩ := hUC
    let δStar : ℝ := η rStar (a / (2 * rStar))
    have hδ_pos : 0 < δStar := (hη hr_pos hε_mem).1.1
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hlim_p (a / 4) (by positivity)
    have hstep_drop : ∀ n ≥ N₀,
        dist (mannIterate σ T lam x (n + 1)) p ≤
          dist (mannIterate σ T lam x n) p - 2 * δStar * rStar * (lam n * (1 - lam n)) := by
      intro n hn
      set xn := mannIterate σ T lam x n
      set rn := dist xn p
      have hrn_pos : 0 < rn := hr_pos.trans_le (hr_ge n)
      have hrn_sub : rn - rStar ≤ a / 4 := by
        have h1 := (hN₀ n hn).le
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hr_ge n))] at h1
        exact h1
      let tn : ℝ := rStar / rn
      have htn_mem : tn ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hr_pos.le hrn_pos.le, (div_le_one hrn_pos).2 (hr_ge n)⟩
      let x' := σ p xn tn
      let y' := σ p (T xn) tn
      have hx_mem : xn ∈ C := mannIterate_mem σ hC hMaps hlam hx n
      have hTxn_p : dist (T xn) p ≤ rn := by
        have h1 : dist (T xn) (T p) ≤ dist xn p := by
          simpa using (lipschitzOnWith_iff_dist_le_mul.1 hLip) _ hx_mem _ hpC
        rwa [hp.eq] at h1
      have hx'_p : dist x' p ≤ rStar := by
        rw [dist_comm, σ.dist_source_apply p xn htn_mem, dist_comm p xn]
        dsimp [tn, rn]; rw [div_mul_cancel₀ _ hrn_pos.ne']
      have hy'_p : dist y' p ≤ rStar := by
        rw [dist_comm, σ.dist_source_apply p (T xn) htn_mem, dist_comm p (T xn)]
        exact (mul_le_mul_of_nonneg_left hTxn_p htn_mem.1).trans_eq
          (div_mul_cancel₀ _ hrn_pos.ne')
      have hx'_xn : dist xn x' ≤ rn - rStar := by
        rw [dist_comm, σ.dist_apply_target p xn htn_mem, dist_comm p xn]
        dsimp [tn, rn]
        have h1 : (1 - rStar / rn) * rn = rn - rStar := by field_simp [hrn_pos.ne']
        exact h1.le
      have hy'_Txn : dist (T xn) y' ≤ rn - rStar := by
        rw [dist_comm, σ.dist_apply_target p (T xn) htn_mem, dist_comm p (T xn)]
        have h1 : (1 - tn) * dist (T xn) p ≤ (1 - tn) * rn :=
          mul_le_mul_of_nonneg_left hTxn_p (sub_nonneg.2 htn_mem.2)
        have h2 : (1 - tn) * rn = rn - rStar := by dsimp [tn]; field_simp [hrn_pos.ne']
        linarith
      have hsep : (a / (2 * rStar)) * rStar ≤ dist x' y' := by
        have hmul : (a / (2 * rStar)) * rStar = a / 2 := by field_simp [hr_pos.ne']
        rw [hmul]
        have htr1 := dist_triangle xn x' (T xn)
        have htr2 := dist_triangle x' y' (T xn)
        rw [dist_comm y' (T xn)] at htr2
        linarith [ha_all n]
      have huc := hη.dist_apply_le_one_sub_two_mul hrev hr_pos hε_mem (hlam n) hx'_p hy'_p hsep
      have hcon := σ.dist_conical (x := xn) (y := T xn) (x' := x') (y' := y') (hlam n)
      have hcon' : dist (σ xn (T xn) (lam n)) (σ x' y' (lam n)) ≤ rn - rStar := by
        calc
          dist (σ xn (T xn) (lam n)) (σ x' y' (lam n))
            ≤ (1 - lam n) * dist xn x' + lam n * dist (T xn) y' := hcon
          _ ≤ (1 - lam n) * (rn - rStar) + lam n * (rn - rStar) :=
              add_le_add (mul_le_mul_of_nonneg_left hx'_xn (sub_nonneg.2 (hlam n).2))
                (mul_le_mul_of_nonneg_left hy'_Txn (hlam n).1)
          _ = rn - rStar := by ring
      have htr := dist_triangle (σ xn (T xn) (lam n)) (σ x' y' (lam n)) p
      change dist (σ xn (T xn) (lam n)) p ≤ _
      dsimp [δStar]
      linarith
    have hsum_bdd : ∀ M : ℕ,
        ∑ k ∈ Finset.range M, lam (N₀ + k) * (1 - lam (N₀ + k)) ≤
          dist (mannIterate σ T lam x N₀) p / (2 * δStar * rStar) := by
      intro M
      have htel : 2 * δStar * rStar * ∑ k ∈ Finset.range M, lam (N₀ + k) * (1 - lam (N₀ + k)) ≤
          dist (mannIterate σ T lam x N₀) p - dist (mannIterate σ T lam x (N₀ + M)) p := by
        induction M with
        | zero => simp
        | succ M ihM =>
          rw [Finset.sum_range_succ, mul_add, Nat.add_succ]
          have hs := hstep_drop (N₀ + M) (Nat.le_add_right N₀ M)
          linarith
      exact (le_div_iff₀' (by positivity)).2
        (htel.trans (sub_le_self _ dist_nonneg))
    have hsum_tail : Summable (fun k ↦ lam (k + N₀) * (1 - lam (k + N₀))) :=
      summable_of_sum_range_le
        (fun k ↦ mul_nonneg (hlam (k + N₀)).1 (sub_nonneg.2 (hlam (k + N₀)).2)) fun M ↦ by
          simpa only [Nat.add_comm] using hsum_bdd M
    exact hdiv ((summable_nat_add_iff N₀).1 hsum_tail)

end GroetschMain

/-! ### 3. Uniform Diameter-Based Bounds and Constant-Weight Rates -/

section BoundedDiameter

variable {X : Type*} [MetricSpace X]

/-- **Uniform Bounded-Set Groetsch Bound**:
on any nonempty bounded `σ`-convex subset `C` of diameter `dC = Metric.diam C`, for every `x ∈ C`,
`ε > 0`, and `n ≥ groetschRate η ε (Metric.diam C) θ`, `dist x_n (T x_n) < ε`. -/
theorem dist_mannIterate_lt_of_ge_groetschRate_diam {σ : ConicalBicombing X}
    (hrev : IsReversible σ) {η : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η)
    (hanti : ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 → AntitoneOn (fun r ↦ η r ε) (Ioi 0)) {C : Set X}
    (hC : σ.IsConvex C) (hBdd : Bornology.IsBounded C) {T : X → X} (hMaps : MapsTo T C C)
    (hLip : LipschitzOnWith 1 T C) {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1)
    {θ : ℕ → ℕ} (hθ : ∀ m : ℕ, (m : ℝ) ≤ ∑ k ∈ Finset.range (θ m + 1), lam k * (1 - lam k))
    {x : X} (hx : x ∈ C) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : groetschRate η ε (Metric.diam C) θ ≤ n) :
    dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) < ε := by
  have hxn : mannIterate σ T lam x n ∈ C := mannIterate_mem σ hC hMaps hlam hx n
  have hd_le_diam : dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) ≤
      Metric.diam C := Metric.dist_le_diam_of_mem hBdd hxn (hMaps hxn)
  by_cases hlt : ε < 2 * Metric.diam C
  · have happrox : ∀ δ > 0, ∃ y ∈ C, dist x y ≤ Metric.diam C ∧ dist y (T y) < δ := fun δ hδ ↦ by
      obtain ⟨y, hy, hyTy⟩ := exists_dist_apply_lt_of_isBounded σ ⟨x, hx⟩ hC hBdd hMaps hLip hδ
      exact ⟨y, hy, Metric.dist_le_diam_of_mem hBdd hx hy, hyTy⟩
    exact dist_mannIterate_lt_of_lt_two_mul_of_ge_groetschRate hrev hη hanti hC hMaps hLip hlam
      hθ hx happrox hε hlt hn
  · rcases Metric.diam_nonneg (s := C).eq_or_lt with h0 | hpos
    · exact (hd_le_diam.trans_eq h0.symm).trans_lt hε
    · linarith

/-- Reduced-modulus uniform bounded-set Groetsch bound `dist x_n (T x_n) < ε` for all
`n ≥ groetschReducedRate ηTilde ε (Metric.diam C) θ`. -/
theorem dist_mannIterate_lt_of_ge_groetschReducedRate_diam {σ : ConicalBicombing X}
    (hrev : IsReversible σ) {η ηTilde : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η)
    (hanti : ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 → AntitoneOn (fun r ↦ η r ε) (Ioi 0))
    (hfac : ∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Ioc (0 : ℝ) 2 → η r ε = ε * ηTilde r ε)
    (hmono : ∀ ⦃r : ℝ⦄, 0 < r → MonotoneOn (ηTilde r) (Ioc (0 : ℝ) 2)) {C : Set X}
    (hC : σ.IsConvex C) (hBdd : Bornology.IsBounded C) {T : X → X} (hMaps : MapsTo T C C)
    (hLip : LipschitzOnWith 1 T C) {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1)
    {θ : ℕ → ℕ} (hθ : ∀ m : ℕ, (m : ℝ) ≤ ∑ k ∈ Finset.range (θ m + 1), lam k * (1 - lam k))
    {x : X} (hx : x ∈ C) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : groetschReducedRate ηTilde ε (Metric.diam C) θ ≤ n) :
    dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) < ε := by
  have hxn : mannIterate σ T lam x n ∈ C := mannIterate_mem σ hC hMaps hlam hx n
  have hd_le_diam : dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) ≤
      Metric.diam C := Metric.dist_le_diam_of_mem hBdd hxn (hMaps hxn)
  by_cases hlt : ε < 2 * Metric.diam C
  · have happrox : ∀ δ > 0, ∃ y ∈ C, dist x y ≤ Metric.diam C ∧ dist y (T y) < δ := fun δ hδ ↦ by
      obtain ⟨y, hy, hyTy⟩ := exists_dist_apply_lt_of_isBounded σ ⟨x, hx⟩ hC hBdd hMaps hLip hδ
      exact ⟨y, hy, Metric.dist_le_diam_of_mem hBdd hx hy, hyTy⟩
    exact dist_mannIterate_lt_of_lt_two_mul_of_ge_groetschReducedRate hrev hη hanti hfac hmono
      hC hMaps hLip hlam hθ hx happrox hε hlt hn
  · rcases Metric.diam_nonneg (s := C).eq_or_lt with h0 | hpos
    · exact (hd_le_diam.trans_eq h0.symm).trans_lt hε
    · linarith

/-- Witness sequence `constWeightTheta t m = ⌈m / (t * (1 - t))⌉` for constant step size `t`. -/
def constWeightTheta (t : ℝ) (m : ℕ) : ℕ :=
  Nat.ceil ((m : ℝ) / (t * (1 - t)))

/-- Definitional equality for `PaperLib.UniformHyperbolic.constWeightTheta`. -/
theorem constWeightTheta_def (t : ℝ) (m : ℕ) :
    constWeightTheta t m = Nat.ceil ((m : ℝ) / (t * (1 - t))) := by
  rw [constWeightTheta]

/-- At `m = 0`, `constWeightTheta t 0 = 0`. -/
@[simp]
theorem constWeightTheta_zero (t : ℝ) : constWeightTheta t 0 = 0 := by
  simp [constWeightTheta_def]

/-- Sum lower bound `(m : ℝ) ≤ ∑ _k ∈ range (constWeightTheta t m + 1), t * (1 - t)` for
`t ∈ (0, 1)`. -/
theorem sum_constWeightTheta_ge {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    (m : ℝ) ≤ ∑ _k ∈ Finset.range (constWeightTheta t m + 1), t * (1 - t) := by
  have ht_prod : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.2 ht.2)
  rw [constWeightTheta_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : (m : ℝ) ≤ (Nat.ceil ((m : ℝ) / (t * (1 - t))) : ℝ) * (t * (1 - t)) :=
    (div_le_iff₀ ht_prod).1 (Nat.le_ceil _)
  push_cast
  nlinarith

/-- Constant-weight Groetsch rate bound
`groetschConstRate η ε dC t =
  if ε < 2 * dC then (1 / (t * (1 - t))) * ⌈(dC + 1) / (ε * η (dC + 1) (ε / (dC + 1)))⌉ else 0`. -/
def groetschConstRate (η : ℝ → ℝ → ℝ) (ε dC t : ℝ) : ℝ :=
  if ε < 2 * dC then
    (1 / (t * (1 - t))) * (Nat.ceil ((dC + 1) / (ε * η (dC + 1) (ε / (dC + 1)))) : ℝ)
  else 0

/-- Definitional equality for `PaperLib.UniformHyperbolic.groetschConstRate`. -/
theorem groetschConstRate_def (η : ℝ → ℝ → ℝ) (ε dC t : ℝ) :
    groetschConstRate η ε dC t =
      if ε < 2 * dC then
        (1 / (t * (1 - t))) * (Nat.ceil ((dC + 1) / (ε * η (dC + 1) (ε / (dC + 1)))) : ℝ)
      else 0 := by
  rw [groetschConstRate]

/-- Constant-weight reduced Groetsch rate bound
`groetschConstReducedRate ηTilde ε dC t =
  if ε < 2 * dC then
    (1 / (t * (1 - t))) * ⌈(dC + 1) / (ε * ηTilde (dC + 1) (ε / (dC + 1)))⌉ else 0`. -/
def groetschConstReducedRate (ηTilde : ℝ → ℝ → ℝ) (ε dC t : ℝ) : ℝ :=
  if ε < 2 * dC then
    (1 / (t * (1 - t))) * (Nat.ceil ((dC + 1) / (ε * ηTilde (dC + 1) (ε / (dC + 1)))) : ℝ)
  else 0

/-- Definitional equality for `PaperLib.UniformHyperbolic.groetschConstReducedRate`. -/
theorem groetschConstReducedRate_def (ηTilde : ℝ → ℝ → ℝ) (ε dC t : ℝ) :
    groetschConstReducedRate ηTilde ε dC t =
      if ε < 2 * dC then
        (1 / (t * (1 - t))) * (Nat.ceil ((dC + 1) / (ε * ηTilde (dC + 1) (ε / (dC + 1)))) : ℝ)
      else 0 := by
  rw [groetschConstReducedRate]

/-- Constant-weight bounded-set Groetsch bound `dist x_n (T x_n) < ε` for `t ∈ (0, 1)` and
`groetschConstRate η ε (Metric.diam C) t ≤ n`. -/
theorem dist_mannIterate_lt_of_ge_groetschConstRate {σ : ConicalBicombing X}
    (hrev : IsReversible σ) {η : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η)
    (hanti : ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 → AntitoneOn (fun r ↦ η r ε) (Ioi 0)) {C : Set X}
    (hC : σ.IsConvex C) (hBdd : Bornology.IsBounded C) {T : X → X} (hMaps : MapsTo T C C)
    (hLip : LipschitzOnWith 1 T C) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {x : X} (hx : x ∈ C)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : groetschConstRate η ε (Metric.diam C) t ≤ (n : ℝ)) :
    dist (mannIterate σ T (fun _ ↦ t) x n) (T (mannIterate σ T (fun _ ↦ t) x n)) < ε := by
  refine dist_mannIterate_lt_of_ge_groetschRate_diam hrev hη hanti hC hBdd hMaps hLip
    (fun _ ↦ ⟨ht.1.le, ht.2.le⟩) (sum_constWeightTheta_ge ht) hx hε ?_
  rw [groetschRate_def]
  rw [groetschConstRate_def] at hn
  split_ifs with hlt
  · simp only [hlt, ↓reduceIte] at hn
    rw [constWeightTheta_def]
    refine Nat.ceil_le.2 ?_
    rwa [div_eq_inv_mul, ← one_div]
  · exact Nat.zero_le n

/-- Constant-weight reduced-modulus bounded-set Groetsch bound `dist x_n (T x_n) < ε` for
`t ∈ (0, 1)` and `groetschConstReducedRate ηTilde ε (Metric.diam C) t ≤ n`. -/
theorem dist_mannIterate_lt_of_ge_groetschConstReducedRate {σ : ConicalBicombing X}
    (hrev : IsReversible σ) {η ηTilde : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η)
    (hanti : ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 → AntitoneOn (fun r ↦ η r ε) (Ioi 0))
    (hfac : ∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Ioc (0 : ℝ) 2 → η r ε = ε * ηTilde r ε)
    (hmono : ∀ ⦃r : ℝ⦄, 0 < r → MonotoneOn (ηTilde r) (Ioc (0 : ℝ) 2)) {C : Set X}
    (hC : σ.IsConvex C) (hBdd : Bornology.IsBounded C) {T : X → X} (hMaps : MapsTo T C C)
    (hLip : LipschitzOnWith 1 T C) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {x : X} (hx : x ∈ C)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : groetschConstReducedRate ηTilde ε (Metric.diam C) t ≤ (n : ℝ)) :
    dist (mannIterate σ T (fun _ ↦ t) x n) (T (mannIterate σ T (fun _ ↦ t) x n)) < ε := by
  have ht_prod : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.2 ht.2)
  refine dist_mannIterate_lt_of_ge_groetschReducedRate_diam hrev hη hanti hfac hmono hC hBdd
    hMaps hLip (fun _ ↦ ⟨ht.1.le, ht.2.le⟩) (sum_constWeightTheta_ge ht) hx hε ?_
  rw [groetschReducedRate_def]
  rw [groetschConstReducedRate_def] at hn
  split_ifs with hlt
  · simp only [hlt, ↓reduceIte] at hn
    set dC := Metric.diam C
    have hd1 : 0 < dC + 1 := by linarith [Metric.diam_nonneg (s := C)]
    have hε_mem : ε / (dC + 1) ∈ Ioc (0 : ℝ) 2 :=
      ⟨div_pos hε hd1, (div_le_iff₀ hd1).2 (by linarith)⟩
    have hη_pos : 0 < η (dC + 1) (ε / (dC + 1)) := (hη hd1 hε_mem).1.1
    have hηT_pos : 0 < ηTilde (dC + 1) (ε / (dC + 1)) :=
      pos_of_mul_pos_right ((hfac hd1 hε_mem) ▸ hη_pos) hε_mem.1.le
    have hmul_pos : 0 < ε * ηTilde (dC + 1) (ε / (dC + 1)) := mul_pos hε hηT_pos
    have hceil_le :
        Nat.ceil ((dC + 1) / (2 * ε * ηTilde (dC + 1) (ε / (dC + 1)))) ≤
          Nat.ceil ((dC + 1) / (ε * ηTilde (dC + 1) (ε / (dC + 1)))) :=
      Nat.ceil_mono (div_le_div_of_nonneg_left hd1.le hmul_pos (by linarith))
    rw [constWeightTheta_def]
    refine (Nat.ceil_mono (div_le_div_of_nonneg_right (Nat.cast_le.2 hceil_le)
      ht_prod.le)).trans (Nat.ceil_le.2 ?_)
    rwa [div_eq_inv_mul, ← one_div]
  · exact Nat.zero_le n

end BoundedDiameter

/-- **Groetsch's Theorem on Uniformly Convex Real Normed Spaces**:
if `E` is a uniformly convex real normed space, `C ⊆ E` is convex, `T : C → C` is nonexpansive on
`C` with a fixed point `p ∈ C`, and `∑ lam_n * (1 - lam_n) = +∞` (`lam_n ∈ [0, 1]`), then
`IsMannAsymptoticallyRegularOn (ConicalBicombing.ofNormedSpace E) C T lam` holds. -/
theorem tendsto_mannIterate_zero_of_fixedPt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {C : Set E} (hC : Convex ℝ C) {T : E → E}
    (hMaps : MapsTo T C C) (hT : IsNonexpansiveOn C T) {lam : ℕ → ℝ}
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hdiv : ¬ Summable (fun n ↦ lam n * (1 - lam n)))
    {p : E} (hpC : p ∈ C) (hp : Function.IsFixedPt T p) :
    IsMannAsymptoticallyRegularOn (ConicalBicombing.ofNormedSpace E) C T lam := by
  obtain ⟨η, hη, _⟩ := exists_isUniformConvexWith_ofNormedSpace E
  intro x hx
  exact tendsto_dist_mannIterate_zero_of_fixedPt
    (isReversible_ofNormedSpace E) ⟨η, hη⟩
    (ConicalBicombing.convex_iff_isConvex_ofNormedSpace.1 hC) hMaps
    (isNonexpansiveOn_iff_lipschitzOnWith_one.1 hT) hlam hdiv hpC hp hx

/-! ### 4. Quadratic Rate of Asymptotic Regularity in $\mathrm{CAT}(0)$ Spaces -/

/-- Quadratic Groetsch rate functional `catZeroGroetschRate ε dC θ` for general step sizes in a
$\mathrm{CAT}(0)$ space: `θ ⌈8 * (dC + 1) ^ 2 / ε ^ 2⌉` when `ε < 2 * dC`, and `0` otherwise. -/
def catZeroGroetschRate (ε dC : ℝ) (θ : ℕ → ℕ) : ℕ :=
  if ε < 2 * dC then θ (Nat.ceil (8 * (dC + 1) ^ 2 / ε ^ 2)) else 0

/-- Definitional equality for `PaperLib.UniformHyperbolic.catZeroGroetschRate`. -/
theorem catZeroGroetschRate_def (ε dC : ℝ) (θ : ℕ → ℕ) :
    catZeroGroetschRate ε dC θ =
      if ε < 2 * dC then θ (Nat.ceil (8 * (dC + 1) ^ 2 / ε ^ 2)) else 0 := by
  rw [catZeroGroetschRate]

/-- Sharp reduced-modulus quadratic Groetsch rate functional `catZeroSharpGroetschRate ε dC θ`:
`θ ⌈4 * (dC + 1) ^ 2 / ε ^ 2⌉` when `ε < 2 * dC`, and `0` otherwise. -/
def catZeroSharpGroetschRate (ε dC : ℝ) (θ : ℕ → ℕ) : ℕ :=
  if ε < 2 * dC then θ (Nat.ceil (4 * (dC + 1) ^ 2 / ε ^ 2)) else 0

/-- Definitional equality for `PaperLib.UniformHyperbolic.catZeroSharpGroetschRate`. -/
theorem catZeroSharpGroetschRate_def (ε dC : ℝ) (θ : ℕ → ℕ) :
    catZeroSharpGroetschRate ε dC θ =
      if ε < 2 * dC then θ (Nat.ceil (4 * (dC + 1) ^ 2 / ε ^ 2)) else 0 := by
  rw [catZeroSharpGroetschRate]

/-- Quadratic constant-weight rate functional `catZeroConstRate ε dC t` in a $\mathrm{CAT}(0)$
space: `(1 / (t * (1 - t))) * ⌈8 * (dC + 1) ^ 2 / ε ^ 2⌉` when `ε < 2 * dC`, and `0` otherwise. -/
def catZeroConstRate (ε dC t : ℝ) : ℝ :=
  if ε < 2 * dC then (1 / (t * (1 - t))) * (Nat.ceil (8 * (dC + 1) ^ 2 / ε ^ 2) : ℝ) else 0

/-- Definitional equality for `PaperLib.UniformHyperbolic.catZeroConstRate`. -/
theorem catZeroConstRate_def (ε dC t : ℝ) :
    catZeroConstRate ε dC t =
      if ε < 2 * dC then (1 / (t * (1 - t))) * (Nat.ceil (8 * (dC + 1) ^ 2 / ε ^ 2) : ℝ)
      else 0 := by
  rw [catZeroConstRate]

/-- Sharp quadratic constant-weight rate functional `catZeroSharpConstRate ε dC t` in a
$\mathrm{CAT}(0)$ space: `(1 / (t * (1 - t))) * ⌈4 * (dC + 1) ^ 2 / ε ^ 2⌉` for `ε < 2 * dC`. -/
def catZeroSharpConstRate (ε dC t : ℝ) : ℝ :=
  if ε < 2 * dC then (1 / (t * (1 - t))) * (Nat.ceil (4 * (dC + 1) ^ 2 / ε ^ 2) : ℝ) else 0

/-- Definitional equality for `PaperLib.UniformHyperbolic.catZeroSharpConstRate`. -/
theorem catZeroSharpConstRate_def (ε dC t : ℝ) :
    catZeroSharpConstRate ε dC t =
      if ε < 2 * dC then (1 / (t * (1 - t))) * (Nat.ceil (4 * (dC + 1) ^ 2 / ε ^ 2) : ℝ)
      else 0 := by
  rw [catZeroSharpConstRate]

/-- **Sharp Quadratic Rate of Asymptotic Regularity in $\mathrm{CAT}(0)$ Spaces**:
on any nonempty bounded geodesically convex subset `C` of a $\mathrm{CAT}(0)$ metric space `X`,
every nonexpansive self-map `T : C → C` satisfies `dist x_n (T x_n) < ε` for all `x ∈ C`, `ε > 0`,
and `n ≥ catZeroSharpGroetschRate ε (Metric.diam C) θ`. -/
theorem dist_catZeroMannIterate_lt_of_ge_catZeroSharpGroetschRate {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {C : Set X} (hC : Metric.IsGeodesicallyConvex C)
    (hBdd : Bornology.IsBounded C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1) {θ : ℕ → ℕ}
    (hθ : ∀ m : ℕ, (m : ℝ) ≤ ∑ k ∈ Finset.range (θ m + 1), lam k * (1 - lam k)) {x : X}
    (hx : x ∈ C) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : catZeroSharpGroetschRate ε (Metric.diam C) θ ≤ n) :
    dist (mannIterate (ConicalBicombing.ofCATZeroSpace X) T lam x n)
      (T (mannIterate (ConicalBicombing.ofCATZeroSpace X) T lam x n)) < ε := by
  have hC_conv := isGeodesicallyConvex_iff_isConvex_ofCATZeroSpace.1 hC
  refine dist_mannIterate_lt_of_ge_groetschReducedRate_diam
    (isReversible_ofCATZeroSpace X)
    (isUniformConvexWith_ofCATZeroSpace X)
    (fun ε _ ↦ (antitone_catZeroModulus ε).antitoneOn _)
    (fun r ε _ _ ↦ catZeroModulus_eq_mul_reduced r ε)
    (fun r _ ↦ (monotone_catZeroReducedModulus r).monotoneOn _)
    hC_conv hBdd hMaps hLip hlam hθ hx hε ?_
  rw [groetschReducedRate_def]
  rw [catZeroSharpGroetschRate_def] at hn
  split_ifs with hlt
  · simp only [hlt, ↓reduceIte] at hn
    have hd1 : Metric.diam C + 1 ≠ 0 := by linarith [Metric.diam_nonneg (s := C)]
    have heq : (Metric.diam C + 1) /
        (2 * ε * catZeroReducedModulus (Metric.diam C + 1)
          (ε / (Metric.diam C + 1))) =
        4 * (Metric.diam C + 1) ^ 2 / ε ^ 2 := by
      rw [catZeroReducedModulus_def]
      field_simp [hε.ne', hd1]
      ring
    rwa [heq]
  · exact Nat.zero_le n

/-- **Quadratic Rate of Asymptotic Regularity in $\mathrm{CAT}(0)$ Spaces**:
on any nonempty bounded geodesically convex subset `C` of a $\mathrm{CAT}(0)$ metric space `X`,
every nonexpansive self-map `T : C → C` satisfies `dist x_n (T x_n) < ε` for all `x ∈ C`, `ε > 0`,
and `n ≥ catZeroGroetschRate ε (Metric.diam C) θ` (without requiring monotonicity of `θ`). -/
theorem dist_catZeroMannIterate_lt_of_ge_catZeroGroetschRate {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {C : Set X} (hC : Metric.IsGeodesicallyConvex C)
    (hBdd : Bornology.IsBounded C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1) {θ : ℕ → ℕ}
    (hθ : ∀ m : ℕ, (m : ℝ) ≤ ∑ k ∈ Finset.range (θ m + 1), lam k * (1 - lam k)) {x : X}
    (hx : x ∈ C) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : catZeroGroetschRate ε (Metric.diam C) θ ≤ n) :
    dist (mannIterate (ConicalBicombing.ofCATZeroSpace X) T lam x n)
      (T (mannIterate (ConicalBicombing.ofCATZeroSpace X) T lam x n)) < ε := by
  let σ := ConicalBicombing.ofCATZeroSpace X
  have hC_conv := isGeodesicallyConvex_iff_isConvex_ofCATZeroSpace.1 hC
  have hxn : mannIterate σ T lam x n ∈ C := mannIterate_mem σ hC_conv hMaps hlam hx n
  have hd_le_diam : dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) ≤
      Metric.diam C := Metric.dist_le_diam_of_mem hBdd hxn (hMaps hxn)
  by_cases hlt : ε < 2 * Metric.diam C
  · set dC := Metric.diam C
    let K8 : ℕ := Nat.ceil (8 * (dC + 1) ^ 2 / ε ^ 2)
    let N : ℕ := θ K8
    have hN_eq : catZeroGroetschRate ε dC θ = N := by
      rw [catZeroGroetschRate_def, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    rw [hN_eq] at hn
    have hK8_ge : 4 * (dC + 1) ^ 2 / ε ^ 2 ≤ 8 * (dC + 1) ^ 2 / ε ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (dC + 1)]) (sq_nonneg ε)
    let θ_mod : ℕ → ℕ := fun m ↦ if m ≤ K8 then N else θ m
    have hθ_mod : ∀ m : ℕ, (m : ℝ) ≤ ∑ k ∈ Finset.range (θ_mod m + 1), lam k * (1 - lam k) := by
      intro m
      dsimp only [θ_mod]
      split_ifs with hm
      · exact (Nat.cast_le.2 hm).trans (hθ K8)
      · exact hθ m
    have hmod_le : catZeroSharpGroetschRate ε dC θ_mod ≤ n := by
      rw [catZeroSharpGroetschRate_def, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      dsimp only [θ_mod]
      have hle_K8 : Nat.ceil (4 * (dC + 1) ^ 2 / ε ^ 2) ≤ K8 := Nat.ceil_mono hK8_ge
      rw [ite_eq_left_of_eq_true _ _ (eq_true hle_K8)]
      exact hn
    exact dist_catZeroMannIterate_lt_of_ge_catZeroSharpGroetschRate hC hBdd hMaps hLip hlam
      hθ_mod hx hε hmod_le
  · rcases Metric.diam_nonneg (s := C).eq_or_lt with h0 | hpos
    · exact (hd_le_diam.trans_eq h0.symm).trans_lt hε
    · linarith

/-- Every nonexpansive self-map of a bounded geodesically convex subset of a $\mathrm{CAT}(0)$
metric space is `lam`-asymptotically regular whenever `θ` witnesses divergence of
`∑ lam_k * (1 - lam_k)`. -/
theorem isMannAsymptoticallyRegularOn_ofCATZeroSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {C : Set X} (hC : Metric.IsGeodesicallyConvex C)
    (hBdd : Bornology.IsBounded C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1) {θ : ℕ → ℕ}
    (hθ : ∀ m : ℕ, (m : ℝ) ≤ ∑ k ∈ Finset.range (θ m + 1), lam k * (1 - lam k)) :
    IsMannAsymptoticallyRegularOn (ConicalBicombing.ofCATZeroSpace X) C T lam := by
  intro x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨catZeroGroetschRate ε (Metric.diam C) θ, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact dist_catZeroMannIterate_lt_of_ge_catZeroGroetschRate hC hBdd hMaps hLip hlam hθ hx hε hn

/-- **Constant-Weight Quadratic Rate in $\mathrm{CAT}(0)$ Spaces**:
for constant step size `t ∈ (0, 1)` on a bounded geodesically convex subset `C` of a
$\mathrm{CAT}(0)$ metric space, `dist x_n (T x_n) < ε` whenever
`catZeroConstRate ε (Metric.diam C) t ≤ n`. -/
theorem dist_catZeroMannIterate_lt_of_ge_catZeroConstRate {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {C : Set X} (hC : Metric.IsGeodesicallyConvex C)
    (hBdd : Bornology.IsBounded C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {x : X} (hx : x ∈ C) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : catZeroConstRate ε (Metric.diam C) t ≤ (n : ℝ)) :
    dist (mannIterate (ConicalBicombing.ofCATZeroSpace X) T (fun _ ↦ t) x n)
      (T (mannIterate (ConicalBicombing.ofCATZeroSpace X) T (fun _ ↦ t) x n)) < ε := by
  have hC_conv := isGeodesicallyConvex_iff_isConvex_ofCATZeroSpace.1 hC
  refine dist_mannIterate_lt_of_ge_groetschConstReducedRate
    (isReversible_ofCATZeroSpace X)
    (isUniformConvexWith_ofCATZeroSpace X)
    (fun ε _ ↦ (antitone_catZeroModulus ε).antitoneOn _)
    (fun r ε _ _ ↦ catZeroModulus_eq_mul_reduced r ε)
    (fun r _ ↦ (monotone_catZeroReducedModulus r).monotoneOn _)
    hC_conv hBdd hMaps hLip ht hx hε ?_
  rw [groetschConstReducedRate_def]
  rw [catZeroConstRate_def] at hn
  split_ifs with hlt
  · simp only [hlt, ↓reduceIte] at hn
    have hd1 : Metric.diam C + 1 ≠ 0 := by linarith [Metric.diam_nonneg (s := C)]
    have heq : (Metric.diam C + 1) /
        (ε * catZeroReducedModulus (Metric.diam C + 1)
          (ε / (Metric.diam C + 1))) =
        8 * (Metric.diam C + 1) ^ 2 / ε ^ 2 := by
      rw [catZeroReducedModulus_def]
      field_simp [hε.ne', hd1]
    rwa [heq]
  · simp

/-- Sharp constant-weight quadratic rate in $\mathrm{CAT}(0)$ spaces with numerator `4`. -/
theorem dist_catZeroMannIterate_lt_of_ge_catZeroSharpConstRate {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {C : Set X} (hC : Metric.IsGeodesicallyConvex C)
    (hBdd : Bornology.IsBounded C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {x : X} (hx : x ∈ C) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : catZeroSharpConstRate ε (Metric.diam C) t ≤ (n : ℝ)) :
    dist (mannIterate (ConicalBicombing.ofCATZeroSpace X) T (fun _ ↦ t) x n)
      (T (mannIterate (ConicalBicombing.ofCATZeroSpace X) T (fun _ ↦ t) x n)) < ε := by
  refine dist_catZeroMannIterate_lt_of_ge_catZeroSharpGroetschRate hC hBdd hMaps hLip
    (fun _ ↦ ⟨ht.1.le, ht.2.le⟩) (sum_constWeightTheta_ge ht) hx hε ?_
  rw [catZeroSharpGroetschRate_def]
  rw [catZeroSharpConstRate_def] at hn
  split_ifs with hlt
  · simp only [hlt, ↓reduceIte] at hn
    rw [constWeightTheta_def]
    refine Nat.ceil_le.2 ?_
    rwa [div_eq_inv_mul, ← one_div]
  · exact Nat.zero_le n

end PaperLib.UniformHyperbolic

end
