/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.BoundaryChart
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ChartPullback
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.PartialRegularity

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Normal-derivative regularity for elliptic PDEs in boundary charts

This module provides chart-level higher Hölder regularity recovery from tangential derivatives
together with a uniformly elliptic second-order principal-part equation:

1. `LocalCkHolder.comp_succ`: sharp order-`k + 1` composition closure requiring only
   `LocalCkHolder k α` on `fderiv ℝ Φ` (so `C^{k+2}` boundary charts preserve `C^{k+1,α}` without
   loss).
2. `localCkHolder_of_tangential_and_normal`: on any open set `W ⊆ ℝ^{m+1}`, if `v` is
   `LocalCkHolder (k + 1) α` (`k ≥ 1`), every tangential partial `∂_p v` (`p ≠ 0`) is
   `LocalCkHolder (k + 1) α`, and the pure normal second derivative `∂_{00} v` is
   `LocalCkHolder k α`, then `v` is `LocalCkHolder (k + 2) α`.
3. `pullbackMatrix_zero_zero_ge`: uniform lower bound
   `lam / c.L ^ 2 ≤ pullbackMatrix a c.Φ c.Ψ z 0 0` on the entire chart ball `ball 0 c.R` from
   uniform ellipticity of `a` at `c.Φ z`.
4. `exists_localCkHolder_of_tangential_and_principal_pde`: for any `k ≥ 1`, any convex open set
   `Ω`, and any `C^{reg}` `GraphBoundaryChart` with `reg ≥ k + 3` and `r₀ < c.R`, solving the
   pulled-back principal PDE for `∂_{00} (u ∘ c.Φ)` and mapping back via `c.Ψ` upgrades `u` to
   `LocalCkHolder (k + 2) α` on `ball x₀ r_x ∩ Ω` with an explicit linear bound in the
   `C^{k+1,α}`, tangential `C^{k+1,α}`, and forcing `C^{k,α}` norms.
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open TauCeti.PDE
open scoped ContDiff NNReal RealInnerProductSpace Topology

namespace PaperLib.Analysis.PDE.MongeAmpere.Sb

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Section 1: Sharp composition and tangential-normal assembly -/

section Assembly

/-- **Sharp order-`k + 1` composition closure**: on bounded convex open `W` mapping into open `W'`,
`f ∘ Φ` satisfies `LocalCkHolder (k + 1) α` whenever `Φ` is `C^{k+1}` and `L_Φ`-Lipschitz with
`fderiv ℝ Φ` satisfying `LocalCkHolder k α` (requiring only `k`, not `k + 1`, derivatives on
`DΦ`). -/
theorem LocalCkHolder.comp_succ.{u} {E₁ E₂ : Type u} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {k : ℕ} {α L_Φ B_Φ K_Φ B K : ℝ≥0} {W : Set E₁} {W' : Set E₂}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_bdd : Bornology.IsBounded W)
    (hW'_open : IsOpen W') (hα1 : α ≤ 1)
    {Φ : E₁ → E₂} (hmaps : MapsTo Φ W W') (hΦ_lip : LipschitzOnWith L_Φ Φ W)
    (hΦ_cd : ContDiffOn ℝ (k + 1) Φ W)
    (hDΦ : LocalCkHolder k α B_Φ K_Φ (fderiv ℝ Φ) W)
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₂ → F} (hf : LocalCkHolder (k + 1) α B K f W') :
    let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    let inner := compBound D α L_Φ B_Φ k B K
    let prod := bilinBound D 1 k inner.1 inner.2 B_Φ K_Φ
    LocalCkHolder (k + 1) α (max B prod.1) prod.2 (f ∘ Φ) W := by
  have hinner := LocalCkHolder.comp hW_open hW_conv hW_bdd hW'_open hα1 hmaps hΦ_lip
    (hΦ_cd.of_le (by exact_mod_cast Nat.le_succ k)) hDΦ (hf.toFDeriv hW'_open)
  let compL : (E₂ →L[ℝ] F) →L[ℝ] (E₁ →L[ℝ] E₂) →L[ℝ] (E₁ →L[ℝ] F) :=
    ContinuousLinearMap.compL ℝ E₁ E₂ F
  have hcompL : ‖compL‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact ContinuousLinearMap.norm_compL_le ℝ E₁ E₂ F
  have hprod := LocalCkHolder.bilin hW_open hW_conv hW_bdd hα1 compL hcompL hinner hDΦ
  have hfderiv_eq : EqOn (fderiv ℝ (f ∘ Φ))
      (fun x ↦ compL ((fderiv ℝ f ∘ Φ) x) (fderiv ℝ Φ x)) W := fun x hx ↦ by
    have hfd := ((hf.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).differentiableOn
      one_ne_zero (Φ x) (hmaps hx)).differentiableAt (hW'_open.mem_nhds (hmaps hx)) |>.hasFDerivAt
    have hΦd := ((hΦ_cd.of_le (by exact_mod_cast Nat.succ_pos k)).differentiableOn
      one_ne_zero x hx).differentiableAt (hW_open.mem_nhds hx) |>.hasFDerivAt
    exact (hfd.comp x hΦd).fderiv
  have hdiff : DifferentiableOn ℝ (f ∘ Φ) W :=
    ((hf.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).comp
      (hΦ_cd.of_le (by exact_mod_cast Nat.succ_pos k)) hmaps).differentiableOn one_ne_zero
  have hB₀ : ∀ x ∈ W, ‖(f ∘ Φ) x‖ ≤ B := fun x hx ↦ by
    simpa only [Function.comp_apply, norm_iteratedFDeriv_zero] using
      hf.norm_le 0 (Nat.zero_le _) (Φ x) (hmaps hx)
  exact LocalCkHolder.of_fderiv hW_open hdiff hB₀ (hprod.congr hW_open hfderiv_eq)

/-- Helper: second partial derivative `∂_q (∂_p v)` equals `fderiv ℝ (fderiv ℝ v) z e_q e_p` for
`C²` functions on an open set `W`. -/
theorem fderiv_partial_eq_sndFDeriv {m : ℕ} {W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hW : IsOpen W) {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hv : ContDiffOn ℝ 2 v W)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ W) (p q : Fin (m + 1)) :
    fderiv ℝ (fun w ↦ fderiv ℝ v w (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1) =
      fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single q 1) (EuclideanSpace.single p 1) := by
  let ev : (Euc m →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))
  have hdv : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) z) z :=
    (((hv.fderiv_of_isOpen hW (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
      one_ne_zero z hz).differentiableAt (hW.mem_nhds hz)).hasFDerivAt
  have hcomp : HasFDerivAt (fun w ↦ ev (fderiv ℝ v w)) (ev.comp (fderiv ℝ (fderiv ℝ v) z)) z :=
    ev.hasFDerivAt.comp z hdv
  simpa [ev] using DFunLike.congr_fun hcomp.fderiv (EuclideanSpace.single q (1 : ℝ))

/-- Symmetry of mixed second partial derivatives `∂_q (∂_p v) = ∂_p (∂_q v)` on an open set `W`. -/
theorem fderiv_partial_comm {m : ℕ} {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hW : IsOpen W)
    {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hv : ContDiffOn ℝ 2 v W)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ W) (p q : Fin (m + 1)) :
    fderiv ℝ (fun w ↦ fderiv ℝ v w (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1) =
      fderiv ℝ (fun w ↦ fderiv ℝ v w (EuclideanSpace.single q 1)) z
        (EuclideanSpace.single p 1) := by
  rw [fderiv_partial_eq_sndFDeriv hW hv hz p q, fderiv_partial_eq_sndFDeriv hW hv hz q p]
  have hsymm := (hv.contDiffAt (hW.mem_nhds hz)).isSymmSndFDerivAt (by norm_num)
  exact hsymm.eq (EuclideanSpace.single q 1) (EuclideanSpace.single p 1)

/-- **Unified tangential-plus-normal bootstrap**: on any open set `W ⊆ ℝ^{m+1}`, if `v` satisfies
`LocalCkHolder (k + 1) α` (`k ≥ 1`), every tangential partial `∂_p v` (`p ≠ 0`) satisfies
`LocalCkHolder (k + 1) α`, and the pure normal second partial `∂_{00} v` satisfies
`LocalCkHolder k α`, then `v` satisfies `LocalCkHolder (k + 2) α` with explicit linear bounds. -/
theorem localCkHolder_of_tangential_and_normal {m k : ℕ} (hk : 1 ≤ k)
    {α B_v K_v B_t K_t B_n K_n : ℝ≥0} {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hW : IsOpen W)
    (hv : LocalCkHolder (k + 1) α B_v K_v v W)
    (htang : ∀ p : Fin (m + 1), p ≠ 0 →
      LocalCkHolder (k + 1) α B_t K_t (fun z ↦ fderiv ℝ v z (EuclideanSpace.single p 1)) W)
    (hnorm : LocalCkHolder k α B_n K_n
      (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w (EuclideanSpace.single 0 1)) z
        (EuclideanSpace.single 0 1)) W) :
    let N : ℝ≥0 := ((m + 1 : ℕ) : ℝ≥0)
    let B₀' : ℝ≥0 := max B_v (N * max B_t B_n)
    let K₀' : ℝ≥0 := N * max K_t K_n
    LocalCkHolder (k + 2) α (max B_v (N * max B₀' B_t)) (N * max K₀' K_t) v W := by
  have hv2 : ContDiffOn ℝ 2 v W := hv.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ hk)
  have he0_norm : ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖₊ = 1 := by
    rw [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one]
    simp [PiLp.norm_single]
  have hpart0 : ∀ q : Fin (m + 1), LocalCkHolder k α (max B_t B_n) (max K_t K_n)
      (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w (EuclideanSpace.single 0 1)) z
        (EuclideanSpace.single q 1)) W := fun q ↦ by
    by_cases hq : q = 0
    · subst hq
      exact hnorm.mono Subset.rfl (le_max_right _ _) (le_max_right _ _)
    · have h0q := (htang q hq).directionalDeriv hW (EuclideanSpace.single 0 (1 : ℝ))
      rw [he0_norm, one_mul, one_mul] at h0q
      refine (h0q.congr hW fun z hz ↦ fderiv_partial_comm hW hv2 hz 0 q).mono Subset.rfl
        (le_max_left _ _) (le_max_left _ _)
  have hdiff0 : DifferentiableOn ℝ (fun w ↦ fderiv ℝ v w (EuclideanSpace.single 0 1)) W := by
    let ev : (Euc m →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 (1 : ℝ))
    exact ev.differentiable.comp_differentiableOn
      ((hv2.fderiv_of_isOpen hW (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        one_ne_zero)
  have hB0 : ∀ z ∈ W, ‖fderiv ℝ v z (EuclideanSpace.single 0 1)‖ ≤ (B_v : ℝ) := fun z hz ↦ by
    have h1 := (fderiv ℝ v z).le_opNorm (EuclideanSpace.single 0 (1 : ℝ))
    have h2 : ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ = 1 := by
      simp [PiLp.norm_single]
    rw [h2, mul_one] at h1
    have h3 : ‖fderiv ℝ v z‖ ≤ (B_v : ℝ) := by
      simpa only [norm_iteratedFDeriv_one] using hv.norm_le 1 (by omega) z hz
    exact h1.trans h3
  have hv0 : LocalCkHolder (k + 1) α
      (max B_v (((m + 1 : ℕ) : ℝ≥0) * max B_t B_n))
      (((m + 1 : ℕ) : ℝ≥0) * max K_t K_n)
      (fun w ↦ fderiv ℝ v w (EuclideanSpace.single 0 1)) W :=
    LocalCkHolder.of_partials hW hdiff0 hB0 hpart0
  have hpart : ∀ p : Fin (m + 1),
      LocalCkHolder (k + 1) α
        (max (max B_v (((m + 1 : ℕ) : ℝ≥0) * max B_t B_n)) B_t)
        (max (((m + 1 : ℕ) : ℝ≥0) * max K_t K_n) K_t)
        (fun z ↦ fderiv ℝ v z (EuclideanSpace.single p 1)) W := fun p ↦ by
    by_cases hp : p = 0
    · subst hp
      exact hv0.mono Subset.rfl (le_max_left _ _) (le_max_left _ _)
    · exact (htang p hp).mono Subset.rfl (le_max_right _ _) (le_max_right _ _)
  have hdiffv : DifferentiableOn ℝ v W :=
    (hv2.of_le (by norm_num)).differentiableOn one_ne_zero
  have hBv : ∀ z ∈ W, ‖v z‖ ≤ (B_v : ℝ) := fun z hz ↦ by
    simpa only [norm_iteratedFDeriv_zero] using hv.norm_le 0 (Nat.zero_le _) z hz
  exact LocalCkHolder.of_partials hW hdiffv hBv hpart

end Assembly

/-! ## Section 2: Chart pullback geometry and lower ellipticity of `ã₀₀` -/

section PullbackGeometry

/-- Image of a smaller open half-ball `halfBallOpen m r` (`r ≤ c.R`) under `c.Φ` equals
`(c.Φ '' ball 0 r) ∩ Ω`, hence is open in `ℝ^{m+1}`. -/
theorem GraphBoundaryChart.image_halfBallOpen_eq {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) {r : ℝ} (hr : r ≤ c.R) :
    c.Φ '' (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      (c.Φ '' ball 0 r) ∩ Ω := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzR : z ∈ ball 0 c.R := ball_subset_ball hr hz.1
    exact ⟨⟨z, hz.1, rfl⟩, (c.mem_Ω_iff z hzR).2 hz.2⟩
  · rintro ⟨⟨z, hzr, rfl⟩, hyΩ⟩
    have hzR : z ∈ ball 0 c.R := ball_subset_ball hr hzr
    exact ⟨z, ⟨hzr, (c.mem_Ω_iff z hzR).1 hyΩ⟩, rfl⟩

/-- The image of a smaller open half-ball `halfBallOpen m r` (`r ≤ c.R`) under `c.Φ` is open in
`ℝ^{m+1}` whenever `Ω` is open. -/
theorem GraphBoundaryChart.isOpen_image_halfBallOpen {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) {r : ℝ} (hr : r ≤ c.R) :
    IsOpen (c.Φ '' (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
  rw [GraphBoundaryChart.image_halfBallOpen_eq c hr]
  exact (c.isOpen_image_ball hr).inter hΩ_open

/-- Every open half-ball `halfBallOpen m r` is convex. -/
theorem convex_halfBallOpen {m : ℕ} {r : ℝ} :
    Convex ℝ (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  have hhalf : Convex ℝ {z : Euc m | (0 : ℝ) < z 0} := by
    intro x hx y hy a b ha hb hab
    have h1 : 0 ≤ a * x 0 := mul_nonneg ha (le_of_lt hx)
    have h2 : 0 ≤ b * y 0 := mul_nonneg hb (le_of_lt hy)
    change 0 < (a • x + b • y) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, one_mul, zero_add]
      exact hy
    · linarith [mul_pos ha_pos hx]
  exact (convex_ball (0 : Euc m) r).inter hhalf

/-- Entrywise formula for `pullbackMatrix` extracted from `sum_pullbackMatrix_eq`. -/
theorem pullbackMatrix_apply {m : ℕ}
    (a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Φ Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (z : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) :
    pullbackMatrix a Φ Ψ z p q =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a (Φ z) i j * (fderiv ℝ Ψ (Φ z) (EuclideanSpace.single i 1) p) *
          (fderiv ℝ Ψ (Φ z) (EuclideanSpace.single j 1) q) := by
  let B : Euc m →L[ℝ] Euc m →L[ℝ] ℝ :=
    (EuclideanSpace.proj p).smulRight (EuclideanSpace.proj q)
  have h := sum_pullbackMatrix_eq a Φ Ψ z B
  have hB : ∀ u v : Euc m, B u v = u p * v q := fun u v ↦ by
    simp [B, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have hL :
      ∑ p' : Fin (m + 1), ∑ q' : Fin (m + 1),
        pullbackMatrix a Φ Ψ z p' q' •
          B (EuclideanSpace.single p' 1) (EuclideanSpace.single q' 1) =
      pullbackMatrix a Φ Ψ z p q := by
    trans ∑ p' : Fin (m + 1), if p' = p then pullbackMatrix a Φ Ψ z p' q else 0
    · refine Finset.sum_congr rfl fun p' _ ↦ ?_
      by_cases hp : p' = p
      · subst hp
        simp only [↓reduceIte]
        trans ∑ q' : Fin (m + 1), if q' = q then pullbackMatrix a Φ Ψ z p' q' else 0
        · refine Finset.sum_congr rfl fun q' _ ↦ ?_
          rw [smul_eq_mul, hB]
          by_cases hq : q' = q
          · subst hq; simp
          · simp [Ne.symm hq, hq]
        · simp
      · simp only [hp, ↓reduceIte]
        refine Finset.sum_eq_zero fun q' _ ↦ ?_
        rw [smul_eq_mul, hB]
        simp [PiLp.single_apply, Ne.symm hp]
    · simp
  rw [hL] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hB, mul_assoc]

/-- **Uniform lower bound on `ã₀₀(z)` everywhere on `ball 0 c.R`**: if `a (c.Φ z)` satisfies
`lam * ‖ξ‖² ≤ (a (c.Φ z)).toQuadraticForm' ξ`, then `0 < c.L` and
`lam / c.L ^ 2 ≤ pullbackMatrix a c.Φ c.Ψ z 0 0`. -/
theorem pullbackMatrix_zero_zero_ge {m : ℕ} {k : WithTop ℕ∞} (hk : (1 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      lam * ‖ξ‖ ^ 2 ≤ (a (c.Φ z)).toQuadraticForm' ξ) :
    0 < c.L ∧ lam / c.L ^ 2 ≤ pullbackMatrix a c.Φ c.Ψ z 0 0 := by
  let ξ : Euc m := WithLp.toLp 2 (fun i : Fin (m + 1) ↦
    fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1) 0)
  have hquad : pullbackMatrix a c.Φ c.Ψ z 0 0 = (a (c.Φ z)).toQuadraticForm' ξ := by
    rw [pullbackMatrix_apply, Matrix.toQuadraticForm'_apply]
    simp only [dotProduct, Matrix.mulVec, ξ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hΦd : HasFDerivAt c.Φ (fderiv ℝ c.Φ z) z :=
    (((c.contDiffOn_Φ.of_le hk).differentiableOn one_ne_zero z hz).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasFDerivAt
  have hΨd : HasFDerivAt c.Ψ (fderiv ℝ c.Ψ (c.Φ z)) (c.Φ z) :=
    (((c.contDiffOn_Ψ.of_le hk).differentiableOn one_ne_zero (c.Φ z)
      (c.mapsTo_Φ hz)).differentiableAt (c.isOpen_V.mem_nhds (c.mapsTo_Φ hz))).hasFDerivAt
  have hev : (c.Ψ ∘ c.Φ) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦ c.leftInvOn hy
  have hid : (fderiv ℝ c.Ψ (c.Φ z)).comp (fderiv ℝ c.Φ z) =
      ContinuousLinearMap.id ℝ (Euc m) := by
    have hcomp := (hΨd.comp z hΦd).fderiv
    rw [hev.fderiv_eq, fderiv_id] at hcomp
    exact hcomp.symm
  let w : Euc m := fderiv ℝ c.Φ z (EuclideanSpace.single 0 1)
  have hΨw : fderiv ℝ c.Ψ (c.Φ z) w = EuclideanSpace.single 0 (1 : ℝ) := by
    simpa [w] using DFunLike.congr_fun hid (EuclideanSpace.single 0 (1 : ℝ))
  have hinner : ⟪ξ, w⟫ = 1 := by
    have hw_exp : w = ∑ i : Fin (m + 1), w i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    have h1 : fderiv ℝ c.Ψ (c.Φ z) w 0 =
        ∑ i : Fin (m + 1), w i * (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1) 0) := by
      conv_lhs => rw [hw_exp]
      simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
    rw [PiLp.inner_apply]
    have h2 : ∑ i : Fin (m + 1), ⟪ξ i, w i⟫ =
        ∑ i : Fin (m + 1), w i * (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1) 0) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [ξ, RCLike.inner_apply]
    rw [h2, ← h1, hΨw]
    simp
  have hcs : (1 : ℝ) ≤ ‖ξ‖ * ‖w‖ := by
    have h := abs_real_inner_le_norm ξ w
    rw [hinner, abs_one] at h
    exact h
  have hw_le : ‖w‖ ≤ c.L := by
    have h1 := (fderiv ℝ c.Φ z).le_opNorm (EuclideanSpace.single 0 (1 : ℝ))
    have h2 : ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ = 1 := by
      simp [PiLp.norm_single]
    rw [h2, mul_one] at h1
    exact h1.trans (c.norm_fderiv_Φ_le z hz)
  have h1_le : (1 : ℝ) ≤ ‖ξ‖ * c.L :=
    hcs.trans (mul_le_mul_of_nonneg_left hw_le (norm_nonneg ξ))
  have hcL_pos : 0 < c.L := by
    by_contra hle
    push Not at hle
    have : ‖ξ‖ * c.L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg ξ) hle
    linarith
  have hξ_ge : 1 / c.L ≤ ‖ξ‖ := (div_le_iff₀ hcL_pos).2 h1_le
  refine ⟨hcL_pos, ?_⟩
  rw [hquad]
  calc lam / c.L ^ 2 = lam * (1 / c.L) ^ 2 := by ring
    _ ≤ lam * ‖ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg ξ, one_div_pos.2 hcL_pos])
          hξ_ge) hlam.le
    _ ≤ (a (c.Φ z)).toQuadraticForm' ξ := hell ξ

end PullbackGeometry

/-! ## Section 3: Normal-derivative recovery from a principal-part elliptic PDE -/

section PrincipalPDE

/-- Pointwise chart identity solving for the pure normal second derivative `∂_{00}(u ∘ c.Φ)`
from a principal-part equation `∑ i j, a x i j * D²u(x)(e_i, e_j) = g x`. -/
theorem pullback_principal_pde_solve_normal {m : ℕ} {k : WithTop ℕ∞} (hk : (2 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) {r₀ : ℝ} (hr₀_le : r₀ ≤ c.R)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u (c.Φ '' (halfBallOpen m r₀ : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hpde : ∀ x ∈ c.Φ '' (halfBallOpen m r₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      g x)
    {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ (halfBallOpen m r₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (h00_ne : pullbackMatrix a c.Φ c.Ψ z 0 0 ≠ 0) :
    let v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := u ∘ c.Φ
    fderiv ℝ (fun w ↦ fderiv ℝ v w (EuclideanSpace.single 0 1)) z (EuclideanSpace.single 0 1) =
      (pullbackMatrix a c.Φ c.Ψ z 0 0)⁻¹ *
        (g (c.Φ z) -
          (∑ pq : Fin (m + 1) × Fin (m + 1),
            if pq = (0, 0) then (0 : ℝ) else
              pullbackMatrix a c.Φ c.Ψ z pq.1 pq.2 *
                fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single pq.1 1)
                  (EuclideanSpace.single pq.2 1)) -
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            a (c.Φ z) i j *
              fderiv ℝ v z
                (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z) (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1))) := by
  intro v
  let W : Set (Euc m) := halfBallOpen m r₀
  let W_amb : Set (Euc m) := c.Φ '' W
  have hW_open : IsOpen W := (halfBallOpen m r₀).isOpen
  have hWamb_open : IsOpen W_amb := GraphBoundaryChart.isOpen_image_halfBallOpen hΩ_open c hr₀_le
  have hzR : z ∈ ball (0 : Euc m) c.R := ball_subset_ball hr₀_le hz.1
  have hx_mem : c.Φ z ∈ W_amb := ⟨z, hz, rfl⟩
  have hmaps_Φ : MapsTo c.Φ W W_amb := mapsTo_image c.Φ W
  have hmaps_Ψ : MapsTo c.Ψ W_amb W := by
    rintro _ ⟨w, hw, rfl⟩
    rw [c.leftInvOn (ball_subset_ball hr₀_le hw.1)]
    exact hw
  have hv_cd : ContDiffOn ℝ 2 v W :=
    hu.comp ((c.contDiffOn_Φ.of_le hk).mono
      (fun w hw ↦ ball_subset_ball hr₀_le hw.1)) hmaps_Φ
  have hΨ_cd : ContDiffOn ℝ 2 c.Ψ W_amb :=
    (c.contDiffOn_Ψ.of_le hk).mono
      (fun y hy ↦ by rcases hy with ⟨w, hw, rfl⟩; exact c.mapsTo_Φ (ball_subset_ball hr₀_le hw.1))
  have huv : u =ᶠ[𝓝 (c.Φ z)] (v ∘ c.Ψ) := by
    refine Filter.eventually_of_mem (hWamb_open.mem_nhds hx_mem) fun y hy ↦ ?_
    rcases hy with ⟨w, hw, rfl⟩
    change u (c.Φ w) = u (c.Φ (c.Ψ (c.Φ w)))
    rw [c.leftInvOn (ball_subset_ball hr₀_le hw.1)]
  have hD2u_eq : fderiv ℝ (fderiv ℝ u) (c.Φ z) = fderiv ℝ (fderiv ℝ (v ∘ c.Ψ)) (c.Φ z) :=
    huv.fderiv.fderiv_eq
  have hpb := fderiv_fderiv_comp_eq_pullbackHess hWamb_open hW_open hv_cd hΨ_cd hmaps_Ψ hx_mem
  rw [c.leftInvOn hzR] at hpb
  have hpde_z := hpde (c.Φ z) hx_mem
  rw [hD2u_eq, hpb] at hpde_z
  have hexpand :
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a (c.Φ z) i j *
          pullbackHess m (fderiv ℝ v z) (fderiv ℝ (fderiv ℝ v) z)
            (fderiv ℝ c.Ψ (c.Φ z)) (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z))
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
        pullbackMatrix a c.Φ c.Ψ z p q *
          fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a (c.Φ z) i j *
          fderiv ℝ v z
            (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z) (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1))) := by
    have hsplit :
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a (c.Φ z) i j *
            pullbackHess m (fderiv ℝ v z) (fderiv ℝ (fderiv ℝ v) z)
              (fderiv ℝ c.Ψ (c.Φ z)) (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z))
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a (c.Φ z) i j *
            fderiv ℝ (fderiv ℝ v) z
              (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1))
              (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single j 1))) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a (c.Φ z) i j *
            fderiv ℝ v z
              (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z) (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1))) := by
      simp only [pullbackHess_apply, mul_add, Finset.sum_add_distrib]
      ring
    rw [hsplit]
    congr 1
    simpa only [smul_eq_mul] using
      (sum_pullbackMatrix_eq a c.Φ c.Ψ z (fderiv ℝ (fderiv ℝ v) z)).symm
  rw [hexpand] at hpde_z
  have hsum_split :
      ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
        pullbackMatrix a c.Φ c.Ψ z p q *
          fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
      pullbackMatrix a c.Φ c.Ψ z 0 0 *
          fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        ∑ pq : Fin (m + 1) × Fin (m + 1),
          if pq = (0, 0) then (0 : ℝ) else
            pullbackMatrix a c.Φ c.Ψ z pq.1 pq.2 *
              fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single pq.1 1)
                (EuclideanSpace.single pq.2 1) := by
    rw [← Fintype.sum_prod_type']
    have h0 : (0, 0) ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    congr 1
    rw [← Finset.add_sum_erase _ _ h0]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    simp [Finset.ne_of_mem_erase hpq]
  rw [hsum_split] at hpde_z
  rw [fderiv_partial_eq_sndFDeriv hW_open hv_cd hz 0 0]
  have hsolve :
      pullbackMatrix a c.Φ c.Ψ z 0 0 *
        fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      g (c.Φ z) -
        (∑ pq : Fin (m + 1) × Fin (m + 1),
          if pq = (0, 0) then (0 : ℝ) else
            pullbackMatrix a c.Φ c.Ψ z pq.1 pq.2 *
              fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single pq.1 1)
                (EuclideanSpace.single pq.2 1)) -
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a (c.Φ z) i j *
            fderiv ℝ v z
              (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z) (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) := by
    linarith
  rw [← hsolve, inv_mul_cancel_left₀ h00_ne]

/-- **Chart normal-derivative `C^{k+2,α}` regularity recovery** (`k ≥ 1`):
on a `C^{reg}` `GraphBoundaryChart` around `x₀` (`reg ≥ k + 3`) for a convex open set `Ω` and
`0 < r₀ < c.R`, if `a` is uniformly elliptic and `LocalCkHolder k α M_a M_a`, `u` is
`LocalCkHolder (k + 1) α`, all tangential chart derivatives `∂_p (u ∘ c.Φ)` (`p ≠ 0`) are
`LocalCkHolder (k + 1) α`, and `∑ a_{ij} ∂_{ij} u = g` with `g` in `LocalCkHolder k α`, then `u`
is `LocalCkHolder (k + 2) α` on `ball x₀ r_x ∩ Ω` with a uniform linear bound depending only on
`(c, r₀, k, α, lam, M_a)`. -/
theorem exists_localCkHolder_of_tangential_and_principal_pde {m k : ℕ} (hk1 : 1 ≤ k)
    {reg : WithTop ℕ∞} (hreg : ((k + 3 : ℕ) : WithTop ℕ∞) ≤ reg)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m reg Ω x₀) {α : ℝ≥0} (hα1 : α ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (M_a : ℝ≥0) {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < c.R) :
    ∃ r_x > 0, ∃ C : ℝ≥0,
      closedBall x₀ r_x ⊆ c.V ∧
      MapsTo c.Ψ (ball x₀ r_x) (ball 0 r₀) ∧
      ∀ {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {B_u K_u B_t K_t B_g K_g : ℝ≥0},
        (∀ x ∈ c.Φ '' (halfBallOpen m r₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) →
        (∀ i j : Fin (m + 1),
          LocalCkHolder k α M_a M_a (fun x ↦ a x i j)
            (c.Φ '' (halfBallOpen m r₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))))) →
        LocalCkHolder (k + 1) α B_u K_u u
          (c.Φ '' (halfBallOpen m r₀ : Set (EuclideanSpace ℝ (Fin (m + 1))))) →
        (∀ p : Fin (m + 1), p ≠ 0 →
          LocalCkHolder (k + 1) α B_t K_t
            (fun z ↦ fderiv ℝ (u ∘ c.Φ) z (EuclideanSpace.single p 1))
            (halfBallOpen m r₀ : Set (EuclideanSpace ℝ (Fin (m + 1))))) →
        LocalCkHolder k α B_g K_g g
          (c.Φ '' (halfBallOpen m r₀ : Set (EuclideanSpace ℝ (Fin (m + 1))))) →
        (∀ x ∈ c.Φ '' (halfBallOpen m r₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            a x i j *
              fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          g x) →
        LocalCkHolder (k + 2) α
          (C * (B_u + K_u + B_t + K_t + B_g + K_g))
          (C * (B_u + K_u + B_t + K_t + B_g + K_g))
          u (ball x₀ r_x ∩ Ω) := by
  have hr₀_R : r₀ ≤ c.R := hr₀_lt.le
  let W : Set (Euc m) := halfBallOpen m r₀
  let W_amb : Set (Euc m) := c.Φ '' W
  have hW_open : IsOpen W := (halfBallOpen m r₀).isOpen
  have hW_conv : Convex ℝ W := convex_halfBallOpen
  have hW_bdd : Bornology.IsBounded W := isBounded_ball.subset inter_subset_left
  have hWamb_open : IsOpen W_amb := GraphBoundaryChart.isOpen_image_halfBallOpen hΩ_open c hr₀_R
  have hsub_r0 : closedBall (0 : Euc m) r₀ ⊆ ball 0 c.R := closedBall_subset_ball hr₀_lt
  have hmaps_Φ : MapsTo c.Φ W W_amb := mapsTo_image c.Φ W
  have hx0_mem : x₀ ∈ c.Φ '' ball 0 r₀ := ⟨0, mem_ball_self hr₀_pos, c.Φ_zero⟩
  obtain ⟨r_open, hr_open, hball_sub⟩ :=
    Metric.isOpen_iff.1 (c.isOpen_image_ball hr₀_R) x₀ hx0_mem
  let r_x : ℝ := r_open / 2
  have hr_x_pos : 0 < r_x := half_pos hr_open
  have hcb_sub_img : closedBall x₀ r_x ⊆ c.Φ '' ball 0 r₀ :=
    (closedBall_subset_ball (half_lt_self hr_open)).trans hball_sub
  have hcb_sub_V : closedBall x₀ r_x ⊆ c.V :=
    hcb_sub_img.trans (fun _ ⟨z, hz, hy⟩ ↦ hy ▸ c.mapsTo_Φ (ball_subset_ball hr₀_R hz))
  have hmaps_Ψ_ball : MapsTo c.Ψ (ball x₀ r_x) (ball 0 r₀) := fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := hcb_sub_img (ball_subset_closedBall hy)
    rw [c.leftInvOn (ball_subset_ball hr₀_R hz)]
    exact hz
  let W_x : Set (Euc m) := ball x₀ r_x ∩ Ω
  have hWx_open : IsOpen W_x := isOpen_ball.inter hΩ_open
  have hWx_conv : Convex ℝ W_x := (convex_ball x₀ r_x).inter hΩ_conv
  have hWx_bdd : Bornology.IsBounded W_x := isBounded_ball.subset inter_subset_left
  have hWx_sub_Wamb : W_x ⊆ W_amb := by
    intro y hy
    dsimp only [W_amb, W]
    rw [GraphBoundaryChart.image_halfBallOpen_eq c hr₀_R]
    exact ⟨hcb_sub_img (ball_subset_closedBall hy.1), hy.2⟩
  have hmaps_Ψ_Wx : MapsTo c.Ψ W_x W := fun y hy ↦
    ⟨hmaps_Ψ_ball hy.1, (c.mapsTo_Ψ_inter ⟨hcb_sub_V (ball_subset_closedBall hy.1), hy.2⟩).2⟩
  -- Chart derivative regularity on `ball 0 r₀` and `ball x₀ r_x`
  have hDΦ_cd : ContDiffOn ℝ (k + 1) (fderiv ℝ c.Φ) (ball 0 c.R) :=
    c.contDiffOn_Φ.fderiv_of_isOpen isOpen_ball (le_trans (by norm_cast; omega) hreg)
  obtain ⟨B_DΦ, K_DΦ, hDΦ_ball⟩ :=
    LocalCkHolder.exists_of_contDiffOn_closedBall isOpen_ball hsub_r0 hα1 hDΦ_cd
  have hDΦ_W : LocalCkHolder k α B_DΦ K_DΦ (fderiv ℝ c.Φ) W :=
    hDΦ_ball.mono inter_subset_left le_rfl le_rfl
  have hDΨ_cd_V : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (fderiv ℝ c.Ψ) c.V :=
    c.contDiffOn_Ψ.fderiv_of_isOpen c.isOpen_V (le_trans (by norm_cast) hreg)
  have hDΨΦ_cd : ContDiffOn ℝ (k + 1) (fun z ↦ fderiv ℝ c.Ψ (c.Φ z)) (ball 0 c.R) :=
    (hDΨ_cd_V.of_le (by norm_cast; omega)).comp
      (c.contDiffOn_Φ.of_le (le_trans (by norm_cast; omega) hreg)) c.mapsTo_Φ
  obtain ⟨B_DΨΦ, K_DΨΦ, hDΨΦ_ball⟩ :=
    LocalCkHolder.exists_of_contDiffOn_closedBall isOpen_ball hsub_r0 hα1 hDΨΦ_cd
  have hDΨΦ_W : LocalCkHolder k α B_DΨΦ K_DΨΦ (fun z ↦ fderiv ℝ c.Ψ (c.Φ z)) W :=
    hDΨΦ_ball.mono inter_subset_left le_rfl le_rfl
  have hD2Ψ_cd_V : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ (fderiv ℝ c.Ψ)) c.V :=
    hDΨ_cd_V.fderiv_of_isOpen c.isOpen_V (by norm_cast)
  have hD2ΨΦ_cd : ContDiffOn ℝ (k + 1) (fun z ↦ fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z)) (ball 0 c.R) :=
    (hD2Ψ_cd_V.of_le (by norm_cast)).comp
      (c.contDiffOn_Φ.of_le (le_trans (by norm_cast; omega) hreg)) c.mapsTo_Φ
  obtain ⟨B_D2ΨΦ, K_D2ΨΦ, hD2ΨΦ_ball⟩ :=
    LocalCkHolder.exists_of_contDiffOn_closedBall isOpen_ball hsub_r0 hα1 hD2ΨΦ_cd
  have hD2ΨΦ_W : LocalCkHolder k α B_D2ΨΦ K_D2ΨΦ
      (fun z ↦ fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z)) W :=
    hD2ΨΦ_ball.mono inter_subset_left le_rfl le_rfl
  have hDΨ_k1_cd : ContDiffOn ℝ ((k + 1) + 1) (fderiv ℝ c.Ψ) c.V :=
    hDΨ_cd_V.of_le (by norm_cast)
  obtain ⟨B_DΨ, K_DΨ, hDΨ_ball⟩ :=
    LocalCkHolder.exists_of_contDiffOn_closedBall c.isOpen_V hcb_sub_V hα1 hDΨ_k1_cd
  have hDΨ_Wx : LocalCkHolder (k + 1) α B_DΨ K_DΨ (fderiv ℝ c.Ψ) W_x :=
    hDΨ_ball.mono inter_subset_left le_rfl le_rfl
  -- Lipschitz bounds for `c.Φ` on `W` and `c.Ψ` on `W_x`
  let L_Φ : ℝ≥0 := c.L.toNNReal
  let L_Ψ : ℝ≥0 := c.L'.toNNReal
  have hΦ_lip : LipschitzOnWith L_Φ c.Φ W := by
    refine hW_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := fderiv ℝ c.Φ)
      (fun z hz ↦ (((c.contDiffOn_Φ.of_le (le_trans (by norm_cast; omega) hreg)).differentiableOn
        one_ne_zero z (ball_subset_ball hr₀_R hz.1)).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball hr₀_R hz.1))).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (c.norm_fderiv_Φ_le z (ball_subset_ball hr₀_R hz.1)).trans
          (Real.le_coe_toNNReal _))
  have hΨ_lip : LipschitzOnWith L_Ψ c.Ψ W_x := by
    refine hWx_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := fderiv ℝ c.Ψ)
      (fun y hy ↦ (((c.contDiffOn_Ψ.of_le (le_trans (by norm_cast; omega) hreg)).differentiableOn
        one_ne_zero y (hcb_sub_V (ball_subset_closedBall hy.1))).differentiableAt
          (c.isOpen_V.mem_nhds (hcb_sub_V (ball_subset_closedBall hy.1)))).hasFDerivAt
          |>.hasFDerivWithinAt)
      (fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (c.norm_fderiv_Ψ_le y (hcb_sub_V (ball_subset_closedBall hy.1))).trans
          (Real.le_coe_toNNReal _))
  -- Explicit uniform constants for the unit-normalized problem
  let D_W : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
  let D_x : ℝ≥0 := (Metric.diam W_x).toNNReal ^ ((1 : ℝ) - α)
  let c_low : ℝ≥0 := (lam / (max c.L 1) ^ 2).toNNReal
  have hc_low_pos : 0 < c_low := by
    have h1 : 0 < lam / (max c.L 1) ^ 2 := div_pos hlam (sq_pos_of_pos (lt_of_lt_of_le one_pos
      (le_max_right _ _)))
    exact Real.toNNReal_pos.2 h1
  let aΦ_b := compBound D_W α L_Φ B_DΦ k M_a M_a
  let a1_b := bilinBound D_W 1 k aΦ_b.1 aΦ_b.2 B_DΨΦ K_DΨΦ
  let a2_b := bilinBound D_W 1 k a1_b.1 a1_b.2 B_DΨΦ K_DΨΦ
  let N_dim : ℝ≥0 := ((m + 1 : ℕ) : ℝ≥0)
  let B_at : ℝ≥0 := N_dim * (N_dim * a2_b.1)
  let K_at : ℝ≥0 := N_dim * (N_dim * a2_b.2)
  let inv_b := invBound D_W c_low k B_at K_at
  let gΦ_b := compBound D_W α L_Φ B_DΦ k 1 1
  let v_in := compBound D_W α L_Φ B_DΦ k 1 1
  let v_pr := bilinBound D_W 1 k v_in.1 v_in.2 B_DΦ K_DΦ
  let B_v : ℝ≥0 := max 1 v_pr.1
  let K_v : ℝ≥0 := v_pr.2
  let tang_b := bilinBound D_W 1 k B_at K_at 1 1
  let B_tang_sum : ℝ≥0 := (N_dim * N_dim) * tang_b.1
  let K_tang_sum : ℝ≥0 := (N_dim * N_dim) * tang_b.2
  let dvD2_b := bilinBound D_W 1 k B_v K_v B_D2ΨΦ K_D2ΨΦ
  let low_b := bilinBound D_W 1 k aΦ_b.1 aΦ_b.2 dvD2_b.1 dvD2_b.2
  let B_low_sum : ℝ≥0 := N_dim * (N_dim * low_b.1)
  let K_low_sum : ℝ≥0 := N_dim * (N_dim * low_b.2)
  let B_br : ℝ≥0 := gΦ_b.1 + B_tang_sum + B_low_sum
  let K_br : ℝ≥0 := gΦ_b.2 + K_tang_sum + K_low_sum
  let nrm_b := bilinBound D_W 1 k inv_b.1 inv_b.2 B_br K_br
  let B0' : ℝ≥0 := max B_v (N_dim * max 1 nrm_b.1)
  let K0' : ℝ≥0 := N_dim * max 1 nrm_b.2
  let B_v2 : ℝ≥0 := max B_v (N_dim * max B0' 1)
  let K_v2 : ℝ≥0 := N_dim * max K0' 1
  let u_in := compBound D_x α L_Ψ B_DΨ (k + 1) B_v2 K_v2
  let u_pr := bilinBound D_x 1 (k + 1) u_in.1 u_in.2 B_DΨ K_DΨ
  let C : ℝ≥0 := max (max B_v2 u_pr.1) u_pr.2
  -- Unit-normalized proof
  have hunit :
      ∀ {a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {u g : Euc m → ℝ},
        (∀ x ∈ W_amb, ∀ ξ : Euc m, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) →
        (∀ i j : Fin (m + 1), LocalCkHolder k α M_a M_a (fun x ↦ a x i j) W_amb) →
        LocalCkHolder (k + 1) α 1 1 u W_amb →
        (∀ p : Fin (m + 1), p ≠ 0 →
          LocalCkHolder (k + 1) α 1 1
            (fun z ↦ fderiv ℝ (u ∘ c.Φ) z (EuclideanSpace.single p 1)) W) →
        LocalCkHolder k α 1 1 g W_amb →
        (∀ x ∈ W_amb,
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            a x i j *
              fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          g x) →
        LocalCkHolder (k + 2) α C C u W_x := by
    intro a u g ha_ell ha_reg hu htang hg hpde
    have hΦ_cd_k : ContDiffOn ℝ k c.Φ W :=
      (c.contDiffOn_Φ.of_le (le_trans (by norm_cast; omega) hreg)).mono
        (fun z hz ↦ ball_subset_ball hr₀_R hz.1)
    have hΦ_cd_k1 : ContDiffOn ℝ (k + 1) c.Φ W :=
      (c.contDiffOn_Φ.of_le (le_trans (by norm_cast; omega) hreg)).mono
        (fun z hz ↦ ball_subset_ball hr₀_R hz.1)
    have hΨ_cd_k2 : ContDiffOn ℝ ((k + 1) + 1) c.Ψ W_x :=
      (c.contDiffOn_Ψ.of_le (le_trans (by norm_cast; omega) hreg)).mono
        (fun y hy ↦ hcb_sub_V (ball_subset_closedBall hy.1))
    -- 1. Pulled-back function `v = u ∘ c.Φ` in `LocalCkHolder (k + 1) α B_v K_v`
    let v : Euc m → ℝ := u ∘ c.Φ
    have hv_reg : LocalCkHolder (k + 1) α B_v K_v v W :=
      LocalCkHolder.comp_succ hW_open hW_conv hW_bdd hWamb_open hα1 hmaps_Φ hΦ_lip hΦ_cd_k1
        hDΦ_W hu
    have hv2 : ContDiffOn ℝ 2 v W :=
      hv_reg.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ hk1)
    -- 2. Pulled-back coefficients `ã_{pq}` in `LocalCkHolder k α B_at K_at`
    have haΦ : ∀ i j : Fin (m + 1),
        LocalCkHolder k α aΦ_b.1 aΦ_b.2 (fun z ↦ a (c.Φ z) i j) W := fun i j ↦
      LocalCkHolder.comp hW_open hW_conv hW_bdd hWamb_open hα1 hmaps_Φ hΦ_lip hΦ_cd_k hDΦ_W
        (ha_reg i j)
    have hcoord : ∀ (i p : Fin (m + 1)),
        LocalCkHolder k α B_DΨΦ K_DΨΦ
          (fun z ↦ fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1) p) W := fun i p ↦ by
      let ev : (Euc m →L[ℝ] Euc m) →L[ℝ] ℝ :=
        (EuclideanSpace.proj p).comp
          (ContinuousLinearMap.apply ℝ (Euc m) (EuclideanSpace.single i (1 : ℝ)))
      have hev : ‖ev‖₊ ≤ 1 := by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
        rw [one_mul, Real.norm_eq_abs]
        have h1 : |A (EuclideanSpace.single i 1) p| ≤ ‖A (EuclideanSpace.single i 1)‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (A (EuclideanSpace.single i 1)) p
        have h2 := A.le_opNorm (EuclideanSpace.single i (1 : ℝ))
        have h3 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
        rw [h3, mul_one] at h2
        exact h1.trans h2
      exact (hDΨΦ_W.comp_clm hW_open ev).mono Subset.rfl
        (by simpa using mul_le_mul_of_nonneg_right hev zero_le)
        (by simpa using mul_le_mul_of_nonneg_right hev zero_le)
    have hat : ∀ p q : Fin (m + 1),
        LocalCkHolder k α B_at K_at (fun z ↦ pullbackMatrix a c.Φ c.Ψ z p q) W := fun p q ↦ by
      have hterm : ∀ i j : Fin (m + 1),
          LocalCkHolder k α a2_b.1 a2_b.2
            (fun z ↦ a (c.Φ z) i j * (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1) p) *
              (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single j 1) q)) W := fun i j ↦
        LocalCkHolder.mul hW_open hW_conv hW_bdd hα1
          (LocalCkHolder.mul hW_open hW_conv hW_bdd hα1 (haΦ i j) (hcoord i p)) (hcoord j q)
      have hsum := LocalCkHolder.sum Finset.univ hW_open fun i (_ : i ∈ Finset.univ) ↦
        LocalCkHolder.sum Finset.univ hW_open fun j (_ : j ∈ Finset.univ) ↦ hterm i j
      have hsum' : LocalCkHolder k α B_at K_at
          (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            a (c.Φ z) i j * (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1) p) *
              (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single j 1) q)) W := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          B_at, K_at, N_dim] using hsum
      exact hsum'.congr hW_open fun z _ ↦ pullbackMatrix_apply a c.Φ c.Ψ z p q
    -- 3. Lower bound and reciprocal `(ã₀₀)⁻¹` in `LocalCkHolder k α inv_b.1 inv_b.2`
    have hlow : ∀ z ∈ W, (c_low : ℝ) ≤ |pullbackMatrix a c.Φ c.Ψ z 0 0| := fun z hz ↦ by
      have hzR : z ∈ ball (0 : Euc m) c.R := ball_subset_ball hr₀_R hz.1
      obtain ⟨hcL_pos, hge⟩ :=
        pullbackMatrix_zero_zero_ge (le_trans (by norm_cast; omega) hreg) c hzR hlam
          (ha_ell (c.Φ z) (hmaps_Φ hz))
      have hle_max : c.L ≤ max c.L 1 := le_max_left _ _
      have hsq : c.L ^ 2 ≤ (max c.L 1) ^ 2 :=
        sq_le_sq' (by linarith) hle_max
      have hdiv : lam / (max c.L 1) ^ 2 ≤ lam / c.L ^ 2 :=
        div_le_div_of_nonneg_left hlam.le (sq_pos_of_pos hcL_pos) hsq
      have hpos : 0 < pullbackMatrix a c.Φ c.Ψ z 0 0 :=
        lt_of_lt_of_le (div_pos hlam (sq_pos_of_pos hcL_pos)) hge
      rw [abs_of_pos hpos, Real.coe_toNNReal _ (by positivity)]
      exact hdiv.trans hge
    have hinv : LocalCkHolder k α inv_b.1 inv_b.2
        (fun z ↦ (pullbackMatrix a c.Φ c.Ψ z 0 0)⁻¹) W :=
      LocalCkHolder.inv hW_open hW_conv hW_bdd hα1 hc_low_pos (hat 0 0) hlow
    -- 4. `g ∘ c.Φ` in `LocalCkHolder k α gΦ_b.1 gΦ_b.2`
    have hgΦ : LocalCkHolder k α gΦ_b.1 gΦ_b.2 (g ∘ c.Φ) W :=
      LocalCkHolder.comp hW_open hW_conv hW_bdd hWamb_open hα1 hmaps_Φ hΦ_lip hΦ_cd_k hDΦ_W hg
    -- 5. Off-`(0,0)` second-derivative terms in `LocalCkHolder k α B_tang_sum K_tang_sum`
    have htang_sum : LocalCkHolder k α B_tang_sum K_tang_sum
        (fun z ↦ ∑ pq : Fin (m + 1) × Fin (m + 1),
          if pq = (0, 0) then (0 : ℝ) else
            pullbackMatrix a c.Φ c.Ψ z pq.1 pq.2 *
              fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single pq.1 1)
                (EuclideanSpace.single pq.2 1)) W := by
      have hterm : ∀ pq : Fin (m + 1) × Fin (m + 1),
          LocalCkHolder k α tang_b.1 tang_b.2
            (fun z ↦ if pq = (0, 0) then (0 : ℝ) else
              pullbackMatrix a c.Φ c.Ψ z pq.1 pq.2 *
                fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single pq.1 1)
                  (EuclideanSpace.single pq.2 1)) W := fun pq ↦ by
        by_cases hpq : pq = (0, 0)
        · simp only [hpq, ↓reduceIte]
          exact (LocalCkHolder.const k α (0 : ℝ) W).mono Subset.rfl (by simp) zero_le
        · simp only [hpq, ↓reduceIte]
          have hsec : LocalCkHolder k α 1 1
              (fun z ↦ fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single pq.1 1)
                (EuclideanSpace.single pq.2 1)) W := by
            have he_norm : ∀ i : Fin (m + 1),
                ‖EuclideanSpace.single i (1 : ℝ)‖₊ = 1 := fun i ↦ by
              rw [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one]
              simp [PiLp.norm_single]
            by_cases hq : pq.2 = 0
            · have hp : pq.1 ≠ 0 := fun hp0 ↦ hpq (Prod.ext hp0 hq)
              have hd := (htang pq.1 hp).directionalDeriv hW_open
                (EuclideanSpace.single pq.2 (1 : ℝ))
              rw [he_norm pq.2, mul_one] at hd
              refine hd.congr hW_open fun z hz ↦ ?_
              rw [← fderiv_partial_eq_sndFDeriv hW_open hv2 hz pq.2 pq.1,
                fderiv_partial_comm hW_open hv2 hz pq.2 pq.1]
            · have hd := (htang pq.2 hq).directionalDeriv hW_open
                (EuclideanSpace.single pq.1 (1 : ℝ))
              rw [he_norm pq.1, mul_one] at hd
              exact hd.congr hW_open fun z hz ↦
                (fderiv_partial_eq_sndFDeriv hW_open hv2 hz pq.2 pq.1).symm
          exact LocalCkHolder.mul hW_open hW_conv hW_bdd hα1 (hat pq.1 pq.2) hsec
      have hsum := LocalCkHolder.sum Finset.univ hW_open fun pq (_ : pq ∈ Finset.univ) ↦ hterm pq
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, B_tang_sum, K_tang_sum, N_dim] using hsum
    -- 6. Lower-order `Dv(z)(D²Ψ(c.Φ z) e_i e_j)` terms in `LocalCkHolder k α B_low_sum K_low_sum`
    have hlow_sum : LocalCkHolder k α B_low_sum K_low_sum
        (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a (c.Φ z) i j *
            fderiv ℝ v z
              (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z) (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1))) W := by
      let evB : (Euc m →L[ℝ] ℝ) →L[ℝ] Euc m →L[ℝ] ℝ := ContinuousLinearMap.id ℝ (Euc m →L[ℝ] ℝ)
      have hevB : ‖evB‖₊ ≤ 1 := by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
        exact ContinuousLinearMap.norm_id_le
      have hdv : LocalCkHolder k α B_v K_v (fderiv ℝ v) W := hv_reg.toFDeriv hW_open
      have hterm : ∀ i j : Fin (m + 1),
          LocalCkHolder k α low_b.1 low_b.2
            (fun z ↦ a (c.Φ z) i j *
              fderiv ℝ v z
                (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z) (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1))) W := fun i j ↦ by
        let ev2 : (Euc m →L[ℝ] Euc m →L[ℝ] Euc m) →L[ℝ] Euc m :=
          (ContinuousLinearMap.apply ℝ (Euc m) (EuclideanSpace.single j (1 : ℝ))).comp
            (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] Euc m) (EuclideanSpace.single i (1 : ℝ)))
        have hev2 : ‖ev2‖₊ ≤ 1 := by
          rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
          rw [one_mul]
          have h1 := (B (EuclideanSpace.single i 1)).le_opNorm (EuclideanSpace.single j (1 : ℝ))
          have h2 := B.le_opNorm (EuclideanSpace.single i (1 : ℝ))
          have h3 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
          have h4 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
          rw [h4, mul_one] at h1
          rw [h3, mul_one] at h2
          exact h1.trans h2
        have hD2ij : LocalCkHolder k α B_D2ΨΦ K_D2ΨΦ
            (fun z ↦ fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) W :=
          (hD2ΨΦ_W.comp_clm hW_open ev2).mono Subset.rfl
            (by simpa using mul_le_mul_of_nonneg_right hev2 zero_le)
            (by simpa using mul_le_mul_of_nonneg_right hev2 zero_le)
        have hdvD2 : LocalCkHolder k α dvD2_b.1 dvD2_b.2
            (fun z ↦ fderiv ℝ v z
              (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z) (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1))) W :=
          LocalCkHolder.bilin hW_open hW_conv hW_bdd hα1 evB hevB hdv hD2ij
        exact LocalCkHolder.mul hW_open hW_conv hW_bdd hα1 (haΦ i j) hdvD2
      have hsum := LocalCkHolder.sum Finset.univ hW_open fun i (_ : i ∈ Finset.univ) ↦
        LocalCkHolder.sum Finset.univ hW_open fun j (_ : j ∈ Finset.univ) ↦ hterm i j
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        B_low_sum, K_low_sum, N_dim] using hsum
    -- 7. Pure normal second derivative `∂_{00} v` in `LocalCkHolder k α nrm_b.1 nrm_b.2`
    have hbr := (hgΦ.sub hW_open htang_sum).sub hW_open hlow_sum
    have hnorm_rhs := LocalCkHolder.mul hW_open hW_conv hW_bdd hα1 hinv hbr
    have hnorm : LocalCkHolder k α nrm_b.1 nrm_b.2
        (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w (EuclideanSpace.single 0 1)) z
          (EuclideanSpace.single 0 1)) W := by
      refine hnorm_rhs.congr hW_open fun z hz ↦ ?_
      have h00_ne : pullbackMatrix a c.Φ c.Ψ z 0 0 ≠ 0 := by
        intro h0
        have := hlow z hz
        rw [h0, abs_zero] at this
        linarith [NNReal.coe_pos.2 hc_low_pos]
      exact pullback_principal_pde_solve_normal
        (le_trans (by norm_cast; omega) hreg) hΩ_open c hr₀_R
        (hu.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ hk1)) hpde hz h00_ne
    -- 8. Tangential + normal assembly on `W` gives `v ∈ LocalCkHolder (k + 2) α B_v2 K_v2`
    have hv_full : LocalCkHolder (k + 2) α B_v2 K_v2 v W :=
      localCkHolder_of_tangential_and_normal hk1 hW_open hv_reg htang hnorm
    -- 9. Pull back `u = v ∘ c.Ψ` on `W_x = ball x₀ r_x ∩ Ω`
    have hu_comp := LocalCkHolder.comp_succ hWx_open hWx_conv hWx_bdd hW_open hα1
      hmaps_Ψ_Wx hΨ_lip hΨ_cd_k2 hDΨ_Wx hv_full
    have hu_eq : EqOn u (v ∘ c.Ψ) W_x := fun y hy ↦ by
      change u y = u (c.Φ (c.Ψ y))
      rw [c.rightInvOn (hcb_sub_V (ball_subset_closedBall hy.1))]
    exact (hu_comp.congr hWx_open hu_eq).mono Subset.rfl (le_max_left _ _) (le_max_right _ _)
  -- General scaling via `N = B_u + K_u + B_t + K_t + B_g + K_g`
  refine ⟨r_x, hr_x_pos, C, hcb_sub_V, hmaps_Ψ_ball,
    fun {a u g B_u K_u B_t K_t B_g K_g} ha_ell ha_reg hu htang hg hpde ↦ ?_⟩
  let N : ℝ≥0 := B_u + K_u + B_t + K_t + B_g + K_g
  have hBu_le : B_u ≤ N := by
    rw [← NNReal.coe_le_coe]; dsimp only [N]; push_cast
    linarith [NNReal.coe_nonneg K_u, NNReal.coe_nonneg B_t, NNReal.coe_nonneg K_t,
      NNReal.coe_nonneg B_g, NNReal.coe_nonneg K_g]
  rcases eq_or_ne N 0 with hN0 | hN_ne
  · have hBu0 : B_u = 0 := le_antisymm (hBu_le.trans_eq hN0) zero_le
    have hu0 : EqOn u (fun _ ↦ (0 : ℝ)) W_x := fun x hx ↦ by
      have hle := hu.norm_le 0 (Nat.zero_le _) x (hWx_sub_Wamb hx)
      rw [norm_iteratedFDeriv_zero, hBu0, NNReal.coe_zero] at hle
      exact norm_le_zero_iff.1 hle
    have hconst := (LocalCkHolder.const (k + 2) α (0 : ℝ) W_x).congr hWx_open hu0
    change LocalCkHolder (k + 2) α (C * N) (C * N) u W_x
    rw [hN0, mul_zero]
    simpa only [nnNorm_zero] using hconst
  · have hN_pos : (0 : ℝ) < (N : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hN_ne)
    let invN : ℝ := (N : ℝ)⁻¹
    have hinvN_nn : 0 ≤ invN := inv_nonneg.2 hN_pos.le
    have hnn_invN : ‖invN‖₊ = N⁻¹ := by
      rw [← NNReal.coe_inj, coe_nnNorm, Real.norm_of_nonneg hinvN_nn, NNReal.coe_inv]
    have hle_one : ∀ X : ℝ≥0, X ≤ N → ‖invN‖₊ * X ≤ 1 := fun X hX ↦ by
      rw [hnn_invN]
      exact (mul_le_mul_of_nonneg_left hX zero_le).trans (by rw [inv_mul_cancel₀ hN_ne])
    have hu' : LocalCkHolder (k + 1) α 1 1 (fun x ↦ invN • u x) W_amb :=
      (hu.const_smul hWamb_open invN).mono Subset.rfl (hle_one B_u hBu_le)
        (hle_one K_u (by
          rw [← NNReal.coe_le_coe]; dsimp only [N]; push_cast
          linarith [NNReal.coe_nonneg B_u, NNReal.coe_nonneg B_t, NNReal.coe_nonneg K_t,
            NNReal.coe_nonneg B_g, NNReal.coe_nonneg K_g]))
    have htang' : ∀ p : Fin (m + 1), p ≠ 0 →
        LocalCkHolder (k + 1) α 1 1
          (fun z ↦ fderiv ℝ ((fun x ↦ invN • u x) ∘ c.Φ) z (EuclideanSpace.single p 1)) W :=
      fun p hp ↦ by
        have h1 := ((htang p hp).const_smul hW_open invN).mono Subset.rfl
          (hle_one B_t (by
            rw [← NNReal.coe_le_coe]; dsimp only [N]; push_cast
            linarith [NNReal.coe_nonneg B_u, NNReal.coe_nonneg K_u, NNReal.coe_nonneg K_t,
              NNReal.coe_nonneg B_g, NNReal.coe_nonneg K_g]))
          (hle_one K_t (by
            rw [← NNReal.coe_le_coe]; dsimp only [N]; push_cast
            linarith [NNReal.coe_nonneg B_u, NNReal.coe_nonneg K_u, NNReal.coe_nonneg B_t,
              NNReal.coe_nonneg B_g, NNReal.coe_nonneg K_g]))
        refine h1.congr hW_open fun z hz ↦ ?_
        have hdiff : DifferentiableAt ℝ (u ∘ c.Φ) z :=
          (((hu.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).comp
            ((c.contDiffOn_Φ.of_le (le_trans (by norm_cast; omega) hreg)).mono
              (fun (w : Euc m) (hw : w ∈ W) ↦ ball_subset_ball hr₀_R hw.1))
            hmaps_Φ).differentiableOn one_ne_zero z hz).differentiableAt (hW_open.mem_nhds hz)
        change fderiv ℝ (invN • (u ∘ c.Φ)) z (EuclideanSpace.single p 1) =
          invN • fderiv ℝ (u ∘ c.Φ) z (EuclideanSpace.single p 1)
        rw [fderiv_const_smul hdiff, smul_apply]
    have hg' : LocalCkHolder k α 1 1 (fun x ↦ invN • g x) W_amb :=
      (hg.const_smul hWamb_open invN).mono Subset.rfl
        (hle_one B_g (by
          rw [← NNReal.coe_le_coe]; dsimp only [N]; push_cast
          linarith [NNReal.coe_nonneg B_u, NNReal.coe_nonneg K_u, NNReal.coe_nonneg B_t,
            NNReal.coe_nonneg K_t, NNReal.coe_nonneg K_g]))
        (hle_one K_g (by
          rw [← NNReal.coe_le_coe]; dsimp only [N]; push_cast
          linarith [NNReal.coe_nonneg B_u, NNReal.coe_nonneg K_u, NNReal.coe_nonneg B_t,
            NNReal.coe_nonneg K_t, NNReal.coe_nonneg B_g]))
    have hpde' : ∀ x ∈ W_amb,
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a x i j *
            fderiv ℝ (fderiv ℝ (fun y ↦ invN • u y)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        invN • g x := fun x hx ↦ by
      have hu2 : ContDiffOn ℝ 2 u W_amb :=
        hu.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ hk1)
      have hev : fderiv ℝ (fun y ↦ invN • u y) =ᶠ[𝓝 x] invN • fderiv ℝ u :=
        Filter.eventually_of_mem (hWamb_open.mem_nhds hx) fun y hy ↦ by
          change fderiv ℝ (invN • u) y = invN • fderiv ℝ u y
          exact fderiv_const_smul (((hu2.of_le (by norm_num)).differentiableOn one_ne_zero y hy)
            |>.differentiableAt (hWamb_open.mem_nhds hy)) invN
      have hd2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
        ((hu2.fderiv_of_isOpen hWamb_open (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
          one_ne_zero x hx).differentiableAt (hWamb_open.mem_nhds hx)
      rw [hev.fderiv_eq, fderiv_const_smul hd2]
      simp only [smul_apply, smul_eq_mul]
      calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              a x i j * (invN * fderiv ℝ (fderiv ℝ u) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          = invN * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              a x i j * fderiv ℝ (fderiv ℝ u) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = invN * g x := by rw [hpde x hx]
    have hres := (hunit ha_ell ha_reg hu' htang' hg' hpde').const_smul hWx_open (N : ℝ)
    have hnnN : ‖(N : ℝ)‖₊ = N := by
      rw [← NNReal.coe_inj, coe_nnNorm, Real.norm_of_nonneg N.coe_nonneg]
    rw [hnnN, mul_comm N C] at hres
    refine hres.congr hWx_open fun x _ ↦ ?_
    simp only [smul_eq_mul, invN, mul_inv_cancel_left₀ hN_pos.ne']

end PrincipalPDE

end PaperLib.Analysis.PDE.MongeAmpere.Sb

end
