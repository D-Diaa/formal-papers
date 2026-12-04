module

public import PaperLib.RepresentationTheory.Continuous.CompactLieCartan
public import PaperLib.RepresentationTheory.Continuous.TraceMetric

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smoothness, Non-Degenerate Hessian, and Local Bi-Lipschitz Trace Geometry on Compact Lie Groups

This module develops local smooth representation calculus and bi-Lipschitz trace geometry on
compact Hausdorff smooth Lie groups:

1. **Smooth Cartan bootstrap and Hessian of `traceDistSq`**:
   Bootstrapping Cartan's differentiability theorem (`CompactLieCartan.lean`) via left translation
   `π (g y) = π (g x) * π (g (localChartInvMul (x, y)))` proves `ContDiffAt ℝ ∞` of
   `v ↦ π (LieGroup.localChartInv G E v)` and of `v ↦ traceDistSq Δ (LieGroup.localChartInv G E v)`
   at `0 : E`, together with vanishing first derivative and exact Hilbert–Schmidt Hessian formula at
   `0`.
2. **Annulus-escape differential injectivity and bi-Lipschitz trace distance**:
   For a finite jointly faithful unitary family `Δ : Fin k → TauCeti.IrrepModel ℂ G`, the local
   representation-difference map `TauCeti.IrrepModel.localRepDiff E Δ` has injective Fréchet
   derivative at `0 : E`, yielding both strict positive definiteness of the Hessian of
   `traceDistSq Δ ∘ localChartInv G E` at `0` and local bi-Lipschitz equivalence between
   `traceDist Δ (localChartInv G E v)` and `‖v‖`.

## Main declarations

* `ContRepresentation.contDiffAt_comp_localChartInv`,
  `TauCeti.IrrepModel.contDiffAt_rep_comp_localChartInv`,
  `TauCeti.IrrepModel.contDiffAt_traceDistSq_comp_localChartInv`:
  $C^\infty$ smoothness at `0 : E` of finite-dimensional norm-continuous representations and
  `traceDistSq` in local chart coordinates.
* `TauCeti.IrrepModel.localRepDiff`, `TauCeti.IrrepModel.localRepDiff_def`,
  `TauCeti.IrrepModel.localRepDiff_apply`, `TauCeti.IrrepModel.localRepDiff_zero`,
  `TauCeti.IrrepModel.contDiffAt_localRepDiff_zero`,
  `TauCeti.IrrepModel.differentiableAt_localRepDiff_zero`:
  local representation-difference map and its smoothness API.
* `TauCeti.IrrepModel.injective_fderiv_localRepDiff_zero`,
  `TauCeti.IrrepModel.exists_local_biLipschitz_traceDist`,
  `TauCeti.IrrepModel.hasFDerivAt_traceDistSq_comp_localChartInv_zero`,
  `TauCeti.IrrepModel.fderiv_fderiv_traceDistSq_comp_localChartInv_zero`,
  `TauCeti.IrrepModel.hessian_traceDistSq_comp_localChartInv_pos`:
  differential injectivity, local bi-Lipschitz trace distance, and strict positive definiteness of
  the Hessian of `traceDistSq` at `0 : E`.
-/

@[expose] public section

open Filter Finset Manifold Metric Set Topology
open scoped ContDiff InnerProductSpace

/-! ### 1. Smooth Cartan Bootstrap for Representations -/

section SmoothBootstrap

namespace ContRepresentation

variable {G E V : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

include E in
variable (E) in
/-- **Smooth Cartan bootstrap**: on a compact Hausdorff smooth Lie group `G` modeled on a
finite-dimensional real normed space `E`, every norm-continuous finite-dimensional complex
representation `π : ContRepresentation ℂ G V` is $C^\infty$ along `LieGroup.localChartInv G E`
at `0 : E`. -/
theorem contDiffAt_comp_localChartInv (π : ContRepresentation ℂ G V) (hπ : Continuous π) :
    ContDiffAt ℝ ∞ (fun v : E ↦ π (LieGroup.localChartInv G E v)) 0 := by
  let g := LieGroup.localChartInv G E
  let Q := LieGroup.localChartInvMul G E
  let f : E → (V →L[ℂ] V) := fun v ↦ π (g v)
  have hL0 : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    (differentiableAt_comp_localChartInv E π hπ).hasFDerivAt
  have hQ_smooth : ContDiffAt ℝ ∞ Q (0, 0) := LieGroup.contDiffAt_localChartInvMul_zero
  obtain ⟨F_Q, U_Q, hU_Q_nhds, -, hF_Q_deriv⟩ :=
    contDiffAt_one_iff.mp (hQ_smooth.of_le (by simp))
  have hQ_src : ∀ᶠ p : E × E in 𝓝 ((0 : E), (0 : E)),
      (g p.1)⁻¹ * g p.2 ∈ (chartAt E (1 : G)).source := by
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    have hg0 : ContinuousAt g 0 := LieGroup.continuousAt_localChartInv_zero
    exact ((ContinuousAt.comp_of_eq hg0 continuous_fst.continuousAt rfl).inv.mul
      (ContinuousAt.comp_of_eq hg0 continuous_snd.continuousAt rfl)).preimage_mem_nhds
      ((chartAt E (1 : G)).open_source.mem_nhds (by simp [g]))
  have hQ_diag : ∀ᶠ x : E in 𝓝 (0 : E),
      HasFDerivAt Q (F_Q (x, x)) (x, x) ∧
      (∀ᶠ y : E in 𝓝 x, (g x)⁻¹ * g y ∈ (chartAt E (1 : G)).source) := by
    have hprod : (U_Q ∩ {p : E × E | (g p.1)⁻¹ * g p.2 ∈ (chartAt E (1 : G)).source}) ∈
        𝓝 (0 : E) ×ˢ 𝓝 (0 : E) := by
      rw [← nhds_prod_eq]; exact inter_mem hU_Q_nhds hQ_src
    obtain ⟨W, hW_nhds, hW_sub⟩ := mem_prod_same_iff.mp hprod
    obtain ⟨V₀, hV₀W, hV₀_open, h0V₀⟩ := _root_.mem_nhds_iff.mp hW_nhds
    filter_upwards [hV₀_open.mem_nhds h0V₀] with x hx
    refine ⟨hF_Q_deriv (x, x) (hW_sub (Set.mk_mem_prod (hV₀W hx) (hV₀W hx))).1, ?_⟩
    filter_upwards [hV₀_open.mem_nhds hx] with y hy
    exact (hW_sub (Set.mk_mem_prod (hV₀W hx) (hV₀W hy))).2
  let D2Q : E → (E →L[ℝ] E) := fun x ↦ (fderiv ℝ Q (x, x)).comp (ContinuousLinearMap.inr ℝ E E)
  have hD2Q_smooth : ContDiffAt ℝ ∞ D2Q 0 :=
    ((ContinuousLinearMap.compL ℝ E (E × E) E).flip
      (ContinuousLinearMap.inr ℝ E E)).contDiff.contDiffAt.comp 0
      (ContDiffAt.comp (f := fun x : E ↦ (x, x)) (0 : E)
        (hQ_smooth.fderiv_right (m := ∞) (by simp))
        (contDiff_id.prodMk contDiff_id).contDiffAt)
  let Φ : (V →L[ℂ] V) → (E →L[ℝ] E) → (E →L[ℝ] (V →L[ℂ] V)) := fun A L ↦
    ((ContinuousLinearMap.mul ℝ (V →L[ℂ] V) A).comp (fderiv ℝ f 0)).comp L
  have hΦ_smooth : ContDiff ℝ ∞ (fun p : (V →L[ℂ] V) × (E →L[ℝ] E) ↦ Φ p.1 p.2) := by
    let ψ₁ : (V →L[ℂ] V) →L[ℝ] (E →L[ℝ] (V →L[ℂ] V)) :=
      ((ContinuousLinearMap.compL ℝ E (V →L[ℂ] V) (V →L[ℂ] V)).flip (fderiv ℝ f 0)).comp
        (ContinuousLinearMap.mul ℝ (V →L[ℂ] V))
    exact (ContinuousLinearMap.compL ℝ E E (V →L[ℂ] V)).isBoundedBilinearMap.contDiff.comp
      ((ψ₁.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hf_hasDeriv : ∀ᶠ x : E in 𝓝 (0 : E), HasFDerivAt f (Φ (f x) (D2Q x)) x := by
    filter_upwards [hQ_diag] with x ⟨hQx, hsrc_y⟩
    have hinr : HasFDerivAt (fun y : E ↦ (x, y)) (ContinuousLinearMap.inr ℝ E E) x :=
      ((hasFDerivAt_const (𝕜 := ℝ) x x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hQ_y : HasFDerivAt (fun y : E ↦ Q (x, y)) (D2Q x) x := by
      have h1 : HasFDerivAt (fun y : E ↦ Q (x, y))
          ((F_Q (x, x)).comp (ContinuousLinearMap.inr ℝ E E)) x := hQx.comp x hinr
      rwa [← hQx.fderiv] at h1
    have hL0_Q : HasFDerivAt f (fderiv ℝ f 0) (Q (x, x)) := by
      have h0 : Q (x, x) = 0 := LieGroup.localChartInvMul_self x
      rwa [h0]
    have hfQ : HasFDerivAt (fun y : E ↦ f (Q (x, y))) ((fderiv ℝ f 0).comp (D2Q x)) x :=
      HasFDerivAt.comp (f := fun y : E ↦ Q (x, y)) x hL0_Q hQ_y
    refine ((ContinuousLinearMap.mul ℝ (V →L[ℂ] V) (f x)).hasFDerivAt.comp x
      hfQ).congr_of_eventuallyEq ?_
    filter_upwards [hsrc_y] with y hy
    change f y = f x * f (Q (x, y))
    have hgy : g (Q (x, y)) = (g x)⁻¹ * g y := LieGroup.localChartInv_sub_chartAt_one hy
    simp only [f, hgy, ← map_mul, mul_inv_cancel_left]
  refine contDiffAt_infty.mpr fun n ↦ ?_
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    have hsub : ∀ᶠ v : E in 𝓝 (0 : E), chartAt E (1 : G) 1 + v ∈ (chartAt E (1 : G)).target :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        ((chartAt E (1 : G)).open_target.mem_nhds (by simp))
    obtain ⟨U, hU_nhds, hU_sub⟩ := eventually_iff_exists_mem.mp hsub
    exact ⟨U, hU_nhds, hπ.comp_continuousOn fun v hv ↦
      ((chartAt E (1 : G)).continuousOn_symm.continuousAt
        ((chartAt E (1 : G)).open_target.mem_nhds (hU_sub v hv))).comp_continuousWithinAt
        (continuous_const.add continuous_id).continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fun x ↦ Φ (f x) (D2Q x), eventually_iff_exists_mem.mp hf_hasDeriv,
      (hΦ_smooth.of_le (by simp)).contDiffAt.comp (0 : E)
        (ih.prodMk (hD2Q_smooth.of_le (by simp)))⟩

end ContRepresentation

namespace TauCeti.IrrepModel

variable {G E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

/-- Every irreducible continuous unitary model `M : TauCeti.IrrepModel ℂ G` is $C^\infty$ along
`LieGroup.localChartInv G E` at `0 : E`. -/
theorem contDiffAt_rep_comp_localChartInv (M : TauCeti.IrrepModel ℂ G) :
    ContDiffAt ℝ ∞ (fun v : E ↦ M.rep (LieGroup.localChartInv G E v)) 0 :=
  ContRepresentation.contDiffAt_comp_localChartInv E M.rep M.continuous_rep

/-- On a compact Hausdorff smooth Lie group `G`, `v ↦ traceDistSq Δ (localChartInv G E v)` is
$C^\infty$ at `0 : E`. -/
theorem contDiffAt_traceDistSq_comp_localChartInv {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) :
    ContDiffAt ℝ ∞ (fun v : E ↦ traceDistSq Δ (LieGroup.localChartInv G E v)) 0 := by
  have heq : (fun v : E ↦ traceDistSq Δ (LieGroup.localChartInv G E v)) =
      fun v : E ↦ (1 / 2 : ℝ) * ∑ m : Fin k, ∑ i : Fin (Δ m).dim,
        ‖(Δ m).rep (LieGroup.localChartInv G E v) ((Δ m).basis i) - (Δ m).basis i‖ ^ 2 :=
    funext fun v ↦ traceDistSq_eq_half_sum_norm_sub_sq Δ _
  rw [heq]
  refine contDiffAt_const.mul (ContDiffAt.sum fun m _ ↦ ContDiffAt.sum fun i _ ↦ ?_)
  let ev : (EuclideanSpace ℂ (Fin (Δ m).dim) →L[ℂ] EuclideanSpace ℂ (Fin (Δ m).dim)) →L[ℝ]
      EuclideanSpace ℂ (Fin (Δ m).dim) :=
    (ContinuousLinearMap.apply ℂ _ ((Δ m).basis i)).restrictScalars ℝ
  have hvec : ContDiffAt ℝ ∞
      (fun v : E ↦ ev ((Δ m).rep (LieGroup.localChartInv G E v)) - (Δ m).basis i) 0 :=
    (ev.contDiff.contDiffAt.comp 0 (contDiffAt_rep_comp_localChartInv (Δ m))).sub contDiffAt_const
  exact hvec.norm_sq ℂ

end TauCeti.IrrepModel

end SmoothBootstrap

/-! ### 2. Local Representation-Difference Map, Annulus Escape, Bi-Lipschitz & Hessian -/

section LocalBiLipschitzAndHessian

private lemma squaring_escape_ratio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E → E} {ρ : E → ℝ} {δ C_S : ℝ} (hδ : 0 < δ) (hCS : 0 < C_S) (hCSδ : C_S * δ ≤ 1 / 2)
    (hquad : ∀ u : E, ‖u‖ < δ → ‖S u - (2 : ℝ) • u‖ ≤ C_S * ‖u‖ ^ 2)
    (hsub : ∀ u : E, ‖u‖ < δ → ρ (S u) ≤ 2 * ρ u) (hnn : ∀ u : E, 0 ≤ ρ u)
    {u₀ : E} (hu₀_pos : 0 < ‖u₀‖) (hu₀_lt : ‖u₀‖ < (2 / 5 : ℝ) * δ) :
    ∃ w : E, (2 / 5 : ℝ) * δ ≤ ‖w‖ ∧ ‖w‖ ≤ δ ∧
      ρ w / ‖w‖ ≤ Real.exp 2 * (ρ u₀ / ‖u₀‖) := by
  have hCS_le : ∀ {u : E}, ‖u‖ < (2 / 5 : ℝ) * δ → C_S * ‖u‖ ≤ 1 / 2 := fun hu ↦
    (mul_le_mul_of_nonneg_left (hu.le.trans (by linarith)) hCS.le).trans hCSδ
  have hstep : ∀ u : E, ‖u‖ < (2 / 5 : ℝ) * δ →
      (2 - C_S * ‖u‖) * ‖u‖ ≤ ‖S u‖ ∧ ‖S u‖ ≤ δ ∧ ρ (S u) ≤ 2 * ρ u := fun u hu ↦ by
    have hu_δ : ‖u‖ < δ := hu.trans (by linarith)
    have hq := hquad u hu_δ; have h1 := hCS_le hu
    have hlo : (2 - C_S * ‖u‖) * ‖u‖ ≤ ‖S u‖ := by
      have htri := norm_sub_norm_le ((2 : ℝ) • u) ((2 : ℝ) • u - S u)
      rw [sub_sub_cancel, norm_sub_rev, norm_smul, Real.norm_ofNat] at htri; nlinarith
    have hhi : ‖S u‖ ≤ (2 + C_S * ‖u‖) * ‖u‖ := by
      have htri : ‖S u‖ ≤ ‖S u - (2 : ℝ) • u‖ + ‖(2 : ℝ) • u‖ := by
        simpa using norm_add_le (S u - (2 : ℝ) • u) ((2 : ℝ) • u)
      rw [norm_smul, Real.norm_ofNat] at htri; nlinarith
    exact ⟨hlo, by nlinarith [norm_nonneg u], hsub u hu_δ⟩
  let seq : ℕ → E := fun n ↦ S^[n] u₀
  have hseq_succ : ∀ n, seq (n + 1) = S (seq n) := fun n ↦ Function.iterate_succ_apply' S n u₀
  have hex_esc : ∃ n : ℕ, (2 / 5 : ℝ) * δ ≤ ‖seq n‖ := by
    by_contra! hall
    have hgrow : ∀ n : ℕ, (3 / 2 : ℝ) ^ n * ‖u₀‖ ≤ ‖seq n‖ := fun n ↦ by
      induction n with
      | zero => simp [seq]
      | succ n ih =>
        rw [hseq_succ]; have h1 := (hstep (seq n) (hall n)).1; have hCSn := hCS_le (hall n)
        have h32 : (3 / 2 : ℝ) * ‖seq n‖ ≤ ‖S (seq n)‖ := by nlinarith [norm_nonneg (seq n)]
        rw [pow_succ']; nlinarith
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 3 / 2)).atTop_mul_const hu₀_pos) ((2 / 5 : ℝ) * δ)).exists
    linarith [hgrow n, hall n]
  classical
  let N : ℕ := Nat.find hex_esc
  have hN_ge : (2 / 5 : ℝ) * δ ≤ ‖seq N‖ := Nat.find_spec hex_esc
  have hN_lt : ∀ m < N, ‖seq m‖ < (2 / 5 : ℝ) * δ := fun m hm ↦ not_le.mp (Nat.find_min hex_esc hm)
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := by omega
    rw [hN0] at hN_ge; simp only [seq, Function.iterate_zero, id_eq] at hN_ge; linarith
  have hN_le : ‖seq N‖ ≤ δ := by
    obtain ⟨M, hNM⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
    rw [hNM, hseq_succ]; exact (hstep (seq M) (hN_lt M (by omega))).2.1
  have hnorm_pos : ∀ m ≤ N, 0 < ‖seq m‖ := fun m hm ↦ by
    induction m with
    | zero => simpa [seq] using hu₀_pos
    | succ m ih =>
      have hlt := hN_lt m (Nat.lt_of_succ_le hm); rw [hseq_succ]
      have h1 := (hstep (seq m) hlt).1; have hCSm := hCS_le hlt
      nlinarith [ih (Nat.le_of_succ_le hm)]
  have hratio : ∀ m ≤ N, ρ (seq m) / ‖seq m‖ ≤
      Real.exp (∑ j ∈ Finset.range m, C_S * ‖seq j‖) * (ρ u₀ / ‖u₀‖) := fun m hm ↦ by
    induction m with
    | zero => simp [seq]
    | succ m ih =>
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      have ⟨hlo, _, htd⟩ := hstep (seq m) (hN_lt m hm_lt)
      have hCSm := hCS_le (hN_lt m hm_lt); have hden_pos : 0 < 2 - C_S * ‖seq m‖ := by linarith
      have hexp_step : 2 / (2 - C_S * ‖seq m‖) ≤ Real.exp (C_S * ‖seq m‖) := by
        rw [div_le_iff₀ hden_pos]
        nlinarith [Real.add_one_le_exp (C_S * ‖seq m‖), mul_nonneg hCS.le (norm_nonneg (seq m))]
      have hstep_ratio : ρ (seq (m + 1)) / ‖seq (m + 1)‖ ≤
          Real.exp (C_S * ‖seq m‖) * (ρ (seq m) / ‖seq m‖) := by
        rw [hseq_succ]
        calc ρ (S (seq m)) / ‖S (seq m)‖
            ≤ (2 * ρ (seq m)) / ((2 - C_S * ‖seq m‖) * ‖seq m‖) :=
              div_le_div₀ (by linarith [hnn (seq m)]) htd
                (mul_pos hden_pos (hnorm_pos m hm_lt.le)) hlo
          _ = (2 / (2 - C_S * ‖seq m‖)) * (ρ (seq m) / ‖seq m‖) := by
              have := (hnorm_pos m hm_lt.le).ne'; have := hden_pos.ne'; field_simp
          _ ≤ Real.exp (C_S * ‖seq m‖) * (ρ (seq m) / ‖seq m‖) :=
              mul_le_mul_of_nonneg_right hexp_step (div_nonneg (hnn _) (norm_nonneg _))
      rw [Finset.sum_range_succ, Real.exp_add, mul_comm (Real.exp _), mul_assoc]
      exact hstep_ratio.trans (mul_le_mul_of_nonneg_left (ih hm_lt.le) (Real.exp_pos _).le)
  have hrec : ∀ d ≤ N - 1, ‖seq (N - 1 - d)‖ ≤ (2 / 3 : ℝ) ^ d * ((2 / 5 : ℝ) * δ) := fun d hd ↦ by
    induction d with
    | zero => simpa using (hN_lt (N - 1) (by omega)).le
    | succ d ih =>
      have hlt := hN_lt (N - 1 - (d + 1)) (by omega)
      have h1 := (hstep (seq (N - 1 - (d + 1))) hlt).1; have hCSj := hCS_le hlt
      rw [← hseq_succ, show N - 1 - (d + 1) + 1 = N - 1 - d by omega] at h1
      have h32 : (3 / 2 : ℝ) * ‖seq (N - 1 - (d + 1))‖ ≤ ‖seq (N - 1 - d)‖ := by
        nlinarith [norm_nonneg (seq (N - 1 - (d + 1)))]
      rw [pow_succ']; nlinarith [ih (by omega)]
  have hsum_le : ∑ j ∈ Finset.range N, C_S * ‖seq j‖ ≤ 2 := by
    have h1 : ∑ j ∈ Finset.range N, C_S * ‖seq j‖ ≤
        (∑ j ∈ Finset.range N, (2 / 3 : ℝ) ^ (N - 1 - j)) * (C_S * ((2 / 5 : ℝ) * δ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have := Finset.mem_range.mp hj
      have hgj := hrec (N - 1 - j) (Nat.sub_le _ _)
      rw [show N - 1 - (N - 1 - j) = j by omega] at hgj
      linarith [mul_le_mul_of_nonneg_left hgj hCS.le]
    have h2 : ∑ j ∈ Finset.range N, (2 / 3 : ℝ) ^ (N - 1 - j) =
        ∑ d ∈ Finset.range N, (2 / 3 : ℝ) ^ d :=
      Finset.sum_bij (fun j _ ↦ N - 1 - j)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ _ ↦ by
          have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
        (fun d hd ↦ ⟨N - 1 - d, Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega),
          by have := Finset.mem_range.mp hd; omega⟩) (fun _ _ ↦ rfl)
    have h3 : ∑ d ∈ Finset.range N, (2 / 3 : ℝ) ^ d ≤ 3 := by
      rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ N := by positivity
      linarith [show ((2 / 3 : ℝ) ^ N - 1) / (2 / 3 - 1) = 3 * (1 - (2 / 3 : ℝ) ^ N) by ring]
    rw [h2] at h1
    have hCS25 : C_S * ((2 / 5 : ℝ) * δ) ≤ 1 / 5 := by nlinarith
    have hsum_nn : (0 : ℝ) ≤ ∑ d ∈ Finset.range N, (2 / 3 : ℝ) ^ d :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    nlinarith
  exact ⟨seq N, hN_ge, hN_le, (hratio N le_rfl).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum_le) (div_nonneg (hnn _) hu₀_pos.le))⟩

private lemma exists_lower_bound_of_injective_clm {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E →L[ℝ] F} (hL : Function.Injective L) :
    ∃ a > 0, ∀ v : E, a * ‖v‖ ≤ ‖L v‖ := by
  by_cases hnt : Nontrivial E
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    have hne : (Metric.sphere (0 : E) 1).Nonempty := ⟨‖x₀‖⁻¹ • x₀, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]⟩
    obtain ⟨w, hw_mem, hw_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne
      (continuous_norm.comp L.continuous).continuousOn
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_mem
    refine ⟨‖L w‖, norm_pos_iff.mpr fun h0 ↦ hw_ne (hL (h0.trans (map_zero L).symm)), fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hle : ‖L w‖ ≤ ‖L (‖v‖⁻¹ • v)‖ := isMinOn_iff.mp hw_min _ (by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne'])
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)] at hle
      exact (mul_le_mul_of_nonneg_right hle hv_pos.le).trans_eq (by
        rw [mul_comm (‖v‖⁻¹), mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one])
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨1, one_pos, fun v ↦ by simp [Subsingleton.elim v 0]⟩

private lemma hasFDerivAt_norm_sq_complex {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {h : E → F} {h' : E →L[ℝ] F} {x : E}
    (hh : HasFDerivAt h h' x) :
    HasFDerivAt (fun y : E ↦ ‖h y‖ ^ 2)
      ((2 : ℝ) • (((RCLike.reCLM : ℂ →L[ℝ] ℝ).comp ((innerSL ℂ (h x)).restrictScalars ℝ)).comp h'))
      x := by
  have hsq : (fun y : E ↦ ‖h y‖ ^ 2) = fun y : E ↦ RCLike.re ⟪h y, h y⟫_ℂ :=
    funext fun y ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (h y)).symm
  rw [hsq]
  refine (((RCLike.reCLM : ℂ →L[ℝ] ℝ).hasFDerivAt).comp x (hh.inner ℂ hh)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    smul_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, RCLike.reCLM_apply,
    map_add, smul_eq_mul]
  rw [← inner_conj_symm (h x) (h' v), RCLike.conj_re]
  ring

namespace TauCeti.IrrepModel

section LocalRepDiffDef

variable {G : Type*} (E : Type*) [Group G] [TopologicalSpace G] [NormedAddCommGroup E]
  [ChartedSpace E G]

/-- Local representation-difference map `v ↦ (m ↦ (Δ m).rep (localChartInv G E v) - 1)` centered
at `1 : G`. -/
noncomputable def localRepDiff {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (v : E) :
    ∀ m : Fin k, EuclideanSpace ℂ (Fin (Δ m).dim) →L[ℂ] EuclideanSpace ℂ (Fin (Δ m).dim) :=
  fun m ↦ (Δ m).rep (LieGroup.localChartInv G E v) - 1

/-- Definitional unfolding of `TauCeti.IrrepModel.localRepDiff`. -/
theorem localRepDiff_def {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) :
    localRepDiff E Δ = fun v m ↦ (Δ m).rep (LieGroup.localChartInv G E v) - 1 := rfl

/-- Pointwise evaluation formula for `TauCeti.IrrepModel.localRepDiff`. -/
@[grind =]
theorem localRepDiff_apply {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (v : E) (m : Fin k) :
    localRepDiff E Δ v m = (Δ m).rep (LieGroup.localChartInv G E v) - 1 := rfl

/-- `localRepDiff E Δ` vanishes at `0 : E`. -/
@[simp, grind =]
theorem localRepDiff_zero {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) :
    localRepDiff E Δ 0 = 0 := by
  ext m x; simp [localRepDiff]

private lemma traceDist_le_const_mul_norm_localRepDiff {k : ℕ} (Δ : Fin k → IrrepModel ℂ G)
    (v : E) :
    traceDist Δ (LieGroup.localChartInv G E v) ≤
      Real.sqrt ((∑ m : Fin k, ((Δ m).dim : ℝ)) / 2) * ‖localRepDiff E Δ v‖ := by
  rw [traceDist_apply, ← Real.sqrt_sq (norm_nonneg (localRepDiff E Δ v)),
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [traceDistSq_eq_half_sum_norm_sub_sq, show (∑ m : Fin k, ((Δ m).dim : ℝ)) / 2 *
      ‖localRepDiff E Δ v‖ ^ 2 = (1 / 2 : ℝ) * ((∑ m : Fin k, ((Δ m).dim : ℝ)) *
      ‖localRepDiff E Δ v‖ ^ 2) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  calc ∑ i : Fin (Δ m).dim,
        ‖(Δ m).rep (LieGroup.localChartInv G E v) ((Δ m).basis i) - (Δ m).basis i‖ ^ 2
      ≤ ∑ _i : Fin (Δ m).dim, ‖localRepDiff E Δ v‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h2 : ‖localRepDiff E Δ v m ((Δ m).basis i)‖ ≤ ‖localRepDiff E Δ v‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (by rw [(Δ m).basis.orthonormal.1 i, mul_one]; exact norm_le_pi_norm _ m)
        simpa [localRepDiff] using pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = ((Δ m).dim : ℝ) * ‖localRepDiff E Δ v‖ ^ 2 := by simp

private lemma norm_localRepDiff_le_const_mul_traceDist {k : ℕ} (Δ : Fin k → IrrepModel ℂ G)
    (v : E) :
    ‖localRepDiff E Δ v‖ ≤ Real.sqrt 2 * traceDist Δ (LieGroup.localChartInv G E v) := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (traceDist_nonneg Δ _))]
  intro m
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg 2) (traceDist_nonneg Δ _)) fun x ↦ ?_
  have hexp : localRepDiff E Δ v m x =
      ∑ i : Fin (Δ m).dim, ⟪(Δ m).basis i, x⟫_ℂ • localRepDiff E Δ v m ((Δ m).basis i) := by
    conv_lhs => rw [← (Δ m).basis.sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, OrthonormalBasis.repr_apply_apply]
  have hcs : ‖localRepDiff E Δ v m x‖ ≤
      Real.sqrt (∑ i : Fin (Δ m).dim, ‖localRepDiff E Δ v m ((Δ m).basis i)‖ ^ 2) * ‖x‖ := by
    calc ‖localRepDiff E Δ v m x‖
        ≤ ∑ i : Fin (Δ m).dim, ‖⟪(Δ m).basis i, x⟫_ℂ‖ * ‖localRepDiff E Δ v m ((Δ m).basis i)‖ := by
          rw [hexp]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_smul])
      _ ≤ Real.sqrt (∑ i : Fin (Δ m).dim, ‖⟪(Δ m).basis i, x⟫_ℂ‖ ^ 2) *
            Real.sqrt (∑ i : Fin (Δ m).dim, ‖localRepDiff E Δ v m ((Δ m).basis i)‖ ^ 2) := by
          have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun i : Fin (Δ m).dim ↦ ‖⟪(Δ m).basis i, x⟫_ℂ‖)
            (fun i : Fin (Δ m).dim ↦ ‖localRepDiff E Δ v m ((Δ m).basis i)‖)
          have hnn : 0 ≤ ∑ i : Fin (Δ m).dim,
              ‖⟪(Δ m).basis i, x⟫_ℂ‖ * ‖localRepDiff E Δ v m ((Δ m).basis i)‖ :=
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
          rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ i : Fin (Δ m).dim, ‖localRepDiff E Δ v m ((Δ m).basis i)‖ ^ 2) * ‖x‖ := by
          have hp : ∑ i : Fin (Δ m).dim, ‖⟪(Δ m).basis i, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := by
            simpa only [OrthonormalBasis.repr_apply_apply] using
              (Δ m).basis.sum_sq_norm_inner_right x
          rw [hp, Real.sqrt_sq (norm_nonneg x), mul_comm]
  refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  rw [traceDist_apply, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine Real.sqrt_le_sqrt ?_
  rw [traceDistSq_eq_half_sum_norm_sub_sq, show (2 : ℝ) * ((1 / 2 : ℝ) * _) = _ by ring]
  exact Finset.single_le_sum (f := fun j : Fin k ↦ ∑ i : Fin (Δ j).dim,
      ‖(Δ j).rep (LieGroup.localChartInv G E v) ((Δ j).basis i) - (Δ j).basis i‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)

end LocalRepDiffDef

section BiLipschitzAndHessian

variable {G E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

/-- Smoothness of `TauCeti.IrrepModel.localRepDiff E Δ` at `0 : E`. -/
theorem contDiffAt_localRepDiff_zero {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) :
    ContDiffAt ℝ ∞ (localRepDiff E Δ) 0 :=
  contDiffAt_pi.mpr fun m ↦ (contDiffAt_rep_comp_localChartInv (Δ m)).sub contDiffAt_const

/-- Fréchet differentiability of `TauCeti.IrrepModel.localRepDiff E Δ` at `0 : E`. -/
theorem differentiableAt_localRepDiff_zero {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) :
    DifferentiableAt ℝ (localRepDiff E Δ) 0 :=
  (contDiffAt_localRepDiff_zero (E := E) Δ).differentiableAt (by simp)

/-- **Annulus-escape differential injectivity**: for a finite jointly faithful family `Δ` on a
compact Hausdorff smooth Lie group `G` modeled on a finite-dimensional real normed space `E`,
the Fréchet derivative `fderiv ℝ (localRepDiff E Δ) 0` is injective. -/
theorem injective_fderiv_localRepDiff_zero {k : ℕ} {Δ : Fin k → IrrepModel ℂ G}
    (hΔ : IsJointlyFaithful Δ) :
    Function.Injective (fderiv ℝ (localRepDiff E Δ) 0) := by
  let g := LieGroup.localChartInv G E
  let φ := chartAt E (1 : G)
  let x₀ := φ 1
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  obtain ⟨r_S, hr_S_pos, C_S, hC_S_pos, hS_quad⟩ :=
    LieGroup.exists_norm_localChartSq_sub_two_smul_le_sq (G := G) (E := E)
  obtain ⟨r_tgt, hr_tgt_pos, hr_tgt⟩ := Metric.isOpen_iff.mp φ.open_target x₀ (mem_chart_target E 1)
  have hmul_src : ∀ᶠ u : E in 𝓝 (0 : E), g u * g u ∈ φ.source := by
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    have hg0 : ContinuousAt g 0 := LieGroup.continuousAt_localChartInv_zero
    exact (hg0.mul hg0).preimage_mem_nhds (φ.open_source.mem_nhds (by simp [g, φ]))
  obtain ⟨r_src, hr_src_pos, hr_src⟩ := Metric.mem_nhds_iff.mp hmul_src
  let δ : ℝ := min (min (r_S / 2) (r_tgt / 2)) (min (r_src / 2) (1 / (2 * C_S)))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos hr_S_pos) (half_pos hr_tgt_pos))
      (lt_min (half_pos hr_src_pos) (by positivity))
  have hδ_rS : δ < r_S :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_S_pos)
  have hδ_tgt : δ < r_tgt :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr_tgt_pos)
  have hδ_src : δ < r_src :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_src_pos)
  have hCS_δ : C_S * δ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hC_S_pos.le).trans_eq
      (by field_simp)
  let K : Set E := closedBall (0 : E) δ \ ball (0 : E) ((2 / 5 : ℝ) * δ)
  have hK_ne : K.Nonempty := ⟨(δ / ‖v‖) • v,
    by rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hv_pos.ne'],
    by rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hv_pos.ne']; linarith⟩
  have hq_cont : ContinuousOn (fun w : E ↦ traceDist Δ (g w) / ‖w‖) K := by
    refine ContinuousOn.div ((continuous_traceDist Δ).comp_continuousOn fun w hw ↦ ?_)
      continuous_norm.continuousOn fun w hw ↦ ?_
    · have hw_tgt : x₀ + w ∈ φ.target := hr_tgt (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (mem_closedBall_zero_iff.mp hw.1).trans_lt hδ_tgt)
      exact (φ.continuousOn_symm.continuousAt
        (φ.open_target.mem_nhds hw_tgt)).comp_continuousWithinAt
        (continuous_const.add continuous_id).continuousWithinAt
    · have hge : (2 / 5 : ℝ) * δ ≤ ‖w‖ := by simpa [mem_ball, dist_zero_right] using hw.2
      exact (by linarith : (0 : ℝ) < ‖w‖).ne'
  obtain ⟨w_min, hw_min_K, hw_min_le⟩ :=
    ((isCompact_closedBall 0 δ).diff isOpen_ball).exists_isMinOn hK_ne hq_cont
  set η : ℝ := traceDist Δ (g w_min) / ‖w_min‖
  have hη_pos : 0 < η := by
    have hw_ge : (2 / 5 : ℝ) * δ ≤ ‖w_min‖ := by simpa [mem_ball, dist_zero_right] using hw_min_K.2
    have hw_norm_pos : 0 < ‖w_min‖ := by linarith
    have hw_tgt : x₀ + w_min ∈ φ.target := hr_tgt (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (mem_closedBall_zero_iff.mp hw_min_K.1).trans_lt hδ_tgt)
    have hgw_ne : g w_min ≠ 1 :=
      ((LieGroup.localChartInv_eq_one_iff hw_tgt).not).mpr (norm_pos_iff.mp hw_norm_pos)
    exact div_pos (lt_of_le_of_ne (traceDist_nonneg Δ _)
      (Ne.symm (((traceDist_eq_zero_iff hΔ _).not).mpr hgw_ne))) hw_norm_pos
  let M_K : ℝ := Real.sqrt ((∑ m : Fin k, ((Δ m).dim : ℝ)) / 2)
  have hlittle := (differentiableAt_localRepDiff_zero (E := E) Δ).hasFDerivAt.isLittleO
  obtain ⟨r_o, hr_o_pos, hr_o⟩ :=
    Metric.mem_nhds_iff.mp (hlittle.def (by positivity : 0 < η / (Real.exp 2 * (M_K + 1))))
  let t₀ : ℝ := min (r_o / (2 * ‖v‖)) ((2 / 5 : ℝ) * δ / (2 * ‖v‖))
  have ht₀_pos : 0 < t₀ := lt_min (by positivity) (by positivity)
  let u₀ : E := t₀ • v
  have hu₀_norm : ‖u₀‖ = t₀ * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht₀_pos.le]
  have hu₀_pos : 0 < ‖u₀‖ := by rw [hu₀_norm]; positivity
  have hu₀_lt_ro : ‖u₀‖ < r_o := by
    rw [hu₀_norm]
    have h1 : t₀ * ‖v‖ ≤ (r_o / (2 * ‖v‖)) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hv_pos.le
    rw [show (r_o / (2 * ‖v‖)) * ‖v‖ = r_o / 2 by field_simp] at h1; linarith
  have hu₀_lt_ann : ‖u₀‖ < (2 / 5 : ℝ) * δ := by
    rw [hu₀_norm]
    have h1 : t₀ * ‖v‖ ≤ ((2 / 5 : ℝ) * δ / (2 * ‖v‖)) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hv_pos.le
    rw [show ((2 / 5 : ℝ) * δ / (2 * ‖v‖)) * ‖v‖ = (2 / 5 : ℝ) * δ / 2 by field_simp] at h1
    linarith
  have htd_u₀ : traceDist Δ (g u₀) / ‖u₀‖ < η / Real.exp 2 := by
    have ho : ‖localRepDiff E Δ u₀ - localRepDiff E Δ 0 -
        fderiv ℝ (localRepDiff E Δ) 0 (u₀ - 0)‖ ≤
        η / (Real.exp 2 * (M_K + 1)) * ‖u₀ - 0‖ := hr_o (mem_ball_zero_iff.mpr hu₀_lt_ro)
    have hfv0 : fderiv ℝ (localRepDiff E Δ) 0 u₀ = 0 := by simp [u₀, map_smul, hv]
    rw [localRepDiff_zero, sub_zero, sub_zero, hfv0, sub_zero] at ho
    have hstrict : M_K * (η / (Real.exp 2 * (M_K + 1))) < η / Real.exp 2 := by
      have h1 : M_K / (M_K + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have heq : M_K * (η / (Real.exp 2 * (M_K + 1))) = (M_K / (M_K + 1)) * (η / Real.exp 2) := by
        field_simp
      rw [heq]; exact (mul_lt_mul_of_pos_right h1 (by positivity)).trans_eq (one_mul _)
    rw [div_lt_iff₀ hu₀_pos]
    calc traceDist Δ (g u₀) ≤ M_K * ‖localRepDiff E Δ u₀‖ :=
          traceDist_le_const_mul_norm_localRepDiff E Δ u₀
      _ ≤ M_K * (η / (Real.exp 2 * (M_K + 1)) * ‖u₀‖) :=
          mul_le_mul_of_nonneg_left ho (Real.sqrt_nonneg _)
      _ = (M_K * (η / (Real.exp 2 * (M_K + 1)))) * ‖u₀‖ := by ring
      _ < (η / Real.exp 2) * ‖u₀‖ := mul_lt_mul_of_pos_right hstrict hu₀_pos
  obtain ⟨w, hw_ge, hw_le, hw_ratio⟩ := squaring_escape_ratio hδ_pos hC_S_pos hCS_δ
    (fun u hu ↦ hS_quad u (hu.trans hδ_rS))
    (fun u hu ↦ by
      have hmul : g (LieGroup.localChartSq G E u) = g u * g u :=
        LieGroup.localChartInv_localChartSq (hr_src (mem_ball_zero_iff.mpr (hu.trans hδ_src)))
      rw [hmul, two_mul]; exact traceDist_mul_le Δ (g u) (g u))
    (fun u ↦ traceDist_nonneg Δ (g u)) hu₀_pos hu₀_lt_ann
  have hw_K : w ∈ K := ⟨mem_closedBall_zero_iff.mpr hw_le, by simpa [mem_ball, dist_zero_right]⟩
  have hη_le : η ≤ traceDist Δ (g w) / ‖w‖ := isMinOn_iff.mp hw_min_le w hw_K
  have hlt : traceDist Δ (g w) / ‖w‖ < η :=
    hw_ratio.trans_lt ((mul_lt_mul_of_pos_left htd_u₀ (Real.exp_pos 2)).trans_eq
      (mul_div_cancel₀ η (Real.exp_pos 2).ne'))
  linarith

/-- **Local bi-Lipschitz trace distance**: for a finite jointly faithful unitary family `Δ` on a
compact Hausdorff smooth Lie group `G` modeled on a finite-dimensional real normed space `E`,
`traceDist Δ (LieGroup.localChartInv G E v)` is locally bi-Lipschitz equivalent to `‖v‖` near
`0 : E`. -/
theorem exists_local_biLipschitz_traceDist {k : ℕ} {Δ : Fin k → IrrepModel ℂ G}
    (hΔ : IsJointlyFaithful Δ) :
    ∃ r₀ > 0, ∃ c₀ > 0, ∃ C₀ > 0, ∀ v : E, ‖v‖ < r₀ →
      c₀ * ‖v‖ ≤ traceDist Δ (LieGroup.localChartInv G E v) ∧
      traceDist Δ (LieGroup.localChartInv G E v) ≤ C₀ * ‖v‖ := by
  let L := fderiv ℝ (localRepDiff E Δ) 0
  obtain ⟨a, ha_pos, ha_bound⟩ :=
    exists_lower_bound_of_injective_clm (injective_fderiv_localRepDiff_zero (E := E) hΔ)
  have hlittle := (differentiableAt_localRepDiff_zero (E := E) Δ).hasFDerivAt.isLittleO
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp (hlittle.def (half_pos ha_pos))
  let M_K : ℝ := Real.sqrt ((∑ m : Fin k, ((Δ m).dim : ℝ)) / 2)
  refine ⟨r₀, hr₀_pos, a / (2 * Real.sqrt 2), by positivity,
    M_K * (‖L‖ + a / 2) + 1, by positivity, fun v hv ↦ ?_⟩
  have ho : ‖localRepDiff E Δ v - L v‖ ≤ (a / 2) * ‖v‖ := by
    have h := hr₀ (mem_ball_zero_iff.mpr hv)
    simpa only [mem_ofPred_eq, localRepDiff_zero, sub_zero] using h
  have hnorm_lo : (a / 2) * ‖v‖ ≤ ‖localRepDiff E Δ v‖ := by
    have htri := norm_sub_norm_le (L v) (L v - localRepDiff E Δ v)
    rw [sub_sub_cancel, norm_sub_rev] at htri; linarith [ha_bound v]
  have hnorm_hi : ‖localRepDiff E Δ v‖ ≤ (‖L‖ + a / 2) * ‖v‖ := by
    have htri : ‖localRepDiff E Δ v‖ ≤ ‖localRepDiff E Δ v - L v‖ + ‖L v‖ := by
      simpa using norm_add_le (localRepDiff E Δ v - L v) (L v)
    nlinarith [L.le_opNorm v]
  refine ⟨?_, ?_⟩
  · have h2 : (a / 2) * ‖v‖ ≤ Real.sqrt 2 * traceDist Δ (LieGroup.localChartInv G E v) :=
      hnorm_lo.trans (norm_localRepDiff_le_const_mul_traceDist E Δ v)
    have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    calc (a / (2 * Real.sqrt 2)) * ‖v‖ = ((a / 2) * ‖v‖) / Real.sqrt 2 := by ring
      _ ≤ (Real.sqrt 2 * traceDist Δ (LieGroup.localChartInv G E v)) / Real.sqrt 2 :=
          div_le_div_of_nonneg_right h2 hsq2.le
      _ = traceDist Δ (LieGroup.localChartInv G E v) := mul_div_cancel_left₀ _ hsq2.ne'
  · calc traceDist Δ (LieGroup.localChartInv G E v) ≤ M_K * ‖localRepDiff E Δ v‖ :=
          traceDist_le_const_mul_norm_localRepDiff E Δ v
      _ ≤ M_K * ((‖L‖ + a / 2) * ‖v‖) := mul_le_mul_of_nonneg_left hnorm_hi (Real.sqrt_nonneg _)
      _ ≤ (M_K * (‖L‖ + a / 2) + 1) * ‖v‖ := by nlinarith [norm_nonneg v]

/-- The squared trace distance `v ↦ traceDistSq Δ (localChartInv G E v)` has vanishing first
Fréchet derivative at `0 : E`. -/
theorem hasFDerivAt_traceDistSq_comp_localChartInv_zero {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) :
    HasFDerivAt (fun v : E ↦ traceDistSq Δ (LieGroup.localChartInv G E v)) (0 : E →L[ℝ] ℝ) 0 := by
  have heq : (fun v : E ↦ traceDistSq Δ (LieGroup.localChartInv G E v)) =
      fun v : E ↦ (1 / 2 : ℝ) * ∑ m : Fin k, ∑ i : Fin (Δ m).dim,
        ‖(Δ m).rep (LieGroup.localChartInv G E v) ((Δ m).basis i) - (Δ m).basis i‖ ^ 2 :=
    funext fun v ↦ traceDistSq_eq_half_sum_norm_sub_sq Δ _
  rw [heq]
  have hsum : HasFDerivAt (fun v : E ↦ ∑ m : Fin k, ∑ i : Fin (Δ m).dim,
      ‖(Δ m).rep (LieGroup.localChartInv G E v) ((Δ m).basis i) - (Δ m).basis i‖ ^ 2)
      (∑ _m : Fin k, ∑ _i : Fin (Δ _m).dim, (0 : E →L[ℝ] ℝ)) 0 := by
    refine HasFDerivAt.fun_sum fun m _ ↦ HasFDerivAt.fun_sum fun i _ ↦ ?_
    let h : E → EuclideanSpace ℂ (Fin (Δ m).dim) :=
      fun v ↦ (Δ m).rep (LieGroup.localChartInv G E v) ((Δ m).basis i) - (Δ m).basis i
    let ev : (EuclideanSpace ℂ (Fin (Δ m).dim) →L[ℂ] EuclideanSpace ℂ (Fin (Δ m).dim)) →L[ℝ]
        EuclideanSpace ℂ (Fin (Δ m).dim) :=
      (ContinuousLinearMap.apply ℂ _ ((Δ m).basis i)).restrictScalars ℝ
    have hh_diff : DifferentiableAt ℝ h 0 :=
      (ev.differentiableAt.comp 0
        ((contDiffAt_rep_comp_localChartInv (E := E) (Δ m)).differentiableAt (by simp))).sub
        (differentiableAt_const _)
    have hh0 : h 0 = 0 := by simp [h]
    exact (hasFDerivAt_norm_sq_complex hh_diff.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [hh0])
  simpa using hsum.const_mul (1 / 2 : ℝ)

/-- Exact Hilbert–Schmidt formula for the Hessian (second Fréchet derivative) of
`v ↦ traceDistSq Δ (localChartInv G E v)` at `0 : E`. -/
theorem fderiv_fderiv_traceDistSq_comp_localChartInv_zero {k : ℕ} (Δ : Fin k → IrrepModel ℂ G)
    (v : E) :
    fderiv ℝ (fderiv ℝ (fun u : E ↦ traceDistSq Δ (LieGroup.localChartInv G E u))) 0 v v =
      ∑ m : Fin k, ∑ i : Fin (Δ m).dim,
        ‖(fderiv ℝ (fun u : E ↦ (Δ m).rep (LieGroup.localChartInv G E u)) 0 v)
          ((Δ m).basis i)‖ ^ 2 := by
  let g := LieGroup.localChartInv G E
  let h : ∀ m : Fin k, Fin (Δ m).dim → E → EuclideanSpace ℂ (Fin (Δ m).dim) :=
    fun m i u ↦ (Δ m).rep (g u) ((Δ m).basis i) - (Δ m).basis i
  have hh_smooth : ∀ m i, ContDiffAt ℝ ∞ (h m i) 0 := fun m i ↦ by
    let ev : (EuclideanSpace ℂ (Fin (Δ m).dim) →L[ℂ] EuclideanSpace ℂ (Fin (Δ m).dim)) →L[ℝ]
        EuclideanSpace ℂ (Fin (Δ m).dim) :=
      (ContinuousLinearMap.apply ℂ _ ((Δ m).basis i)).restrictScalars ℝ
    exact (ev.contDiff.contDiffAt.comp 0
      (contDiffAt_rep_comp_localChartInv (E := E) (Δ m))).sub contDiffAt_const
  have hh_ev_diff : ∀ m i, ∀ᶠ u : E in 𝓝 (0 : E), DifferentiableAt ℝ (h m i) u := fun m i ↦ by
    obtain ⟨F_h, U, hU, -, hF_h⟩ := contDiffAt_one_iff.mp ((hh_smooth m i).of_le (by simp))
    filter_upwards [hU] with u hu; exact (hF_h u hu).differentiableAt
  let B : ∀ m : Fin k,
      EuclideanSpace ℂ (Fin (Δ m).dim) →L[ℝ]
        (E →L[ℝ] EuclideanSpace ℂ (Fin (Δ m).dim)) →L[ℝ] (E →L[ℝ] ℝ) := fun m ↦
    let innerR : EuclideanSpace ℂ (Fin (Δ m).dim) →L[ℝ]
        (EuclideanSpace ℂ (Fin (Δ m).dim) →L[ℝ] ℝ) :=
      LinearMap.mkContinuous₂
        (LinearMap.mk₂ ℝ (fun x y : EuclideanSpace ℂ (Fin (Δ m).dim) ↦ RCLike.re ⟪x, y⟫_ℂ)
          (fun _ _ _ ↦ by simp [inner_add_left, map_add])
          (fun c x y ↦ by
            rw [← Complex.coe_smul, inner_smul_left]; simp [Complex.conj_ofReal])
          (fun _ _ _ ↦ by simp [inner_add_right, map_add])
          (fun c x y ↦ by
            rw [← Complex.coe_smul, inner_smul_right]; simp))
        1 fun x y ↦ by
          simpa using (RCLike.abs_re_le_norm ⟪x, y⟫_ℂ).trans (norm_inner_le_norm x y)
    (ContinuousLinearMap.compL ℝ E (EuclideanSpace ℂ (Fin (Δ m).dim)) ℝ).comp innerR
  have hB_apply : ∀ (m : Fin k) (x : EuclideanSpace ℂ (Fin (Δ m).dim))
      (L : E →L[ℝ] EuclideanSpace ℂ (Fin (Δ m).dim)) (w : E),
      B m x L w = RCLike.re ⟪x, L w⟫_ℂ := fun _ _ _ _ ↦ rfl
  have hfd_ev : (fderiv ℝ (fun u : E ↦ traceDistSq Δ (g u))) =ᶠ[𝓝 (0 : E)]
      fun u : E ↦ ∑ m : Fin k, ∑ i : Fin (Δ m).dim, B m (h m i u) (fderiv ℝ (h m i) u) := by
    have hall : ∀ᶠ u : E in 𝓝 (0 : E), ∀ m i, DifferentiableAt ℝ (h m i) u :=
      Filter.eventually_all.mpr fun m ↦ Filter.eventually_all.mpr fun i ↦ hh_ev_diff m i
    filter_upwards [hall] with u hu
    have heq : (fun y : E ↦ traceDistSq Δ (g y)) =
        fun y : E ↦ (1 / 2 : ℝ) * ∑ m : Fin k, ∑ i : Fin (Δ m).dim, ‖h m i y‖ ^ 2 :=
      funext fun y ↦ traceDistSq_eq_half_sum_norm_sub_sq Δ (g y)
    rw [heq]
    have hsum : HasFDerivAt (fun y : E ↦ ∑ m : Fin k, ∑ i : Fin (Δ m).dim, ‖h m i y‖ ^ 2)
        (∑ m : Fin k, ∑ i : Fin (Δ m).dim, (2 : ℝ) • B m (h m i u) (fderiv ℝ (h m i) u)) u :=
      HasFDerivAt.fun_sum fun m _ ↦ HasFDerivAt.fun_sum fun i _ ↦
        (hasFDerivAt_norm_sq_complex (hu m i).hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ rfl)
    rw [(hsum.const_mul (1 / 2 : ℝ)).fderiv]; ext w; simp [Finset.mul_sum, hB_apply]
  have hderiv_rhs : HasFDerivAt
      (fun u : E ↦ ∑ m : Fin k, ∑ i : Fin (Δ m).dim, B m (h m i u) (fderiv ℝ (h m i) u))
      (∑ m : Fin k, ∑ i : Fin (Δ m).dim,
        ((B m).flip (fderiv ℝ (h m i) 0)).comp (fderiv ℝ (h m i) 0)) 0 := by
    refine HasFDerivAt.fun_sum fun m _ ↦ HasFDerivAt.fun_sum fun i _ ↦ ?_
    have h1 := (B m).isBoundedBilinearMap.hasFDerivAt (h m i 0, fderiv ℝ (h m i) 0)
    have h2 := ((hh_smooth m i).differentiableAt (by simp)).hasFDerivAt.prodMk
      (((hh_smooth m i).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    refine (h1.comp 0 h2).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ContinuousLinearMap.ext fun z ↦ ?_)
    have hh0 : h m i 0 = 0 := by simp [h, g]
    simp [hh0, hB_apply]
  rw [(hderiv_rhs.congr_of_eventuallyEq hfd_ev).fderiv]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hB_apply]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hh_deriv : fderiv ℝ (h m i) 0 v =
      (fderiv ℝ (fun u : E ↦ (Δ m).rep (g u)) 0 v) ((Δ m).basis i) := by
    let ev : (EuclideanSpace ℂ (Fin (Δ m).dim) →L[ℂ] EuclideanSpace ℂ (Fin (Δ m).dim)) →L[ℝ]
        EuclideanSpace ℂ (Fin (Δ m).dim) :=
      (ContinuousLinearMap.apply ℂ _ ((Δ m).basis i)).restrictScalars ℝ
    have hfd_h : HasFDerivAt (h m i) (ev.comp (fderiv ℝ (fun u : E ↦ (Δ m).rep (g u)) 0)) 0 := by
      have hrep := ((contDiffAt_rep_comp_localChartInv (E := E) (Δ m)).differentiableAt
        (by simp)).hasFDerivAt
      have hev : HasFDerivAt (fun u : E ↦ ev ((Δ m).rep (g u)))
          (ev.comp (fderiv ℝ (fun u : E ↦ (Δ m).rep (g u)) 0)) 0 := ev.hasFDerivAt.comp 0 hrep
      have hsub := hev.sub_const ((Δ m).basis i)
      exact hsub
    rw [hfd_h.fderiv]; rfl
  rw [hh_deriv, inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- **Strict positive definiteness of the Hessian of `traceDistSq`**: for a finite jointly faithful
unitary family `Δ` on a compact Hausdorff smooth Lie group `G` modeled on finite-dimensional `E`,
the Hessian of `v ↦ traceDistSq Δ (localChartInv G E v)` at `0 : E` is strictly positive definite
on all nonzero `v : E`. -/
theorem hessian_traceDistSq_comp_localChartInv_pos {k : ℕ} {Δ : Fin k → IrrepModel ℂ G}
    (hΔ : IsJointlyFaithful Δ) {v : E} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (fun u : E ↦ traceDistSq Δ (LieGroup.localChartInv G E u))) 0 v v := by
  rw [fderiv_fderiv_traceDistSq_comp_localChartInv_zero]
  have hne : fderiv ℝ (localRepDiff E Δ) 0 v ≠ 0 := fun h0 ↦
    hv ((injective_fderiv_localRepDiff_zero hΔ) (h0.trans (map_zero _).symm))
  obtain ⟨m, hm⟩ : ∃ m : Fin k, fderiv ℝ (localRepDiff E Δ) 0 v m ≠ 0 := by
    by_contra! hall; exact hne (funext hall)
  have hfm_eq : fderiv ℝ (localRepDiff E Δ) 0 v m =
      fderiv ℝ (fun u : E ↦ (Δ m).rep (LieGroup.localChartInv G E u)) 0 v := by
    have h1 : HasFDerivAt (fun u : E ↦ localRepDiff E Δ u m)
        (fderiv ℝ (fun u : E ↦ (Δ m).rep (LieGroup.localChartInv G E u)) 0) 0 :=
      (((contDiffAt_rep_comp_localChartInv (E := E) (Δ m)).differentiableAt
        (by simp)).hasFDerivAt).sub_const 1
    have h2 : HasFDerivAt (localRepDiff E Δ) (fderiv ℝ (localRepDiff E Δ) 0) 0 :=
      (differentiableAt_localRepDiff_zero (E := E) Δ).hasFDerivAt
    have h2m : HasFDerivAt (fun u : E ↦ localRepDiff E Δ u m)
        ((ContinuousLinearMap.proj (R := ℝ) m).comp (fderiv ℝ (localRepDiff E Δ) 0)) 0 :=
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun j : Fin k ↦
          EuclideanSpace ℂ (Fin (Δ j).dim) →L[ℂ] EuclideanSpace ℂ (Fin (Δ j).dim))
        m).hasFDerivAt.comp 0 h2
    exact congrArg (fun L : E →L[ℝ] _ ↦ L v) (h2m.unique h1)
  rw [hfm_eq] at hm
  obtain ⟨i, hi⟩ : ∃ i : Fin (Δ m).dim,
      (fderiv ℝ (fun u : E ↦ (Δ m).rep (LieGroup.localChartInv G E u)) 0 v)
        ((Δ m).basis i) ≠ 0 := by
    by_contra! hall; apply hm
    exact ContinuousLinearMap.coe_injective ((Δ m).basis.toBasis.ext fun i ↦ by simpa using hall i)
  have hpos_i : 0 < ‖(fderiv ℝ (fun u : E ↦ (Δ m).rep (LieGroup.localChartInv G E u)) 0 v)
      ((Δ m).basis i)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
  have hle_m := Finset.single_le_sum (f := fun j : Fin (Δ m).dim ↦
      ‖(fderiv ℝ (fun u : E ↦ (Δ m).rep (LieGroup.localChartInv G E u)) 0 v) ((Δ m).basis j)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hle_all := Finset.single_le_sum (f := fun m' : Fin k ↦ ∑ j : Fin (Δ m').dim,
      ‖(fderiv ℝ (fun u : E ↦ (Δ m').rep (LieGroup.localChartInv G E u)) 0 v) ((Δ m').basis j)‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
  linarith

end BiLipschitzAndHessian

section Witnesses

private lemma circle_exp_pi_div_two_ne_one : Circle.exp (Real.pi / 2) ≠ (1 : Circle) := by
  intro h
  have hcoe : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = ((1 : Circle) : ℂ) :=
    congrArg Subtype.val h
  rw [Circle.coe_exp, Circle.coe_one, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I] at hcoe
  have him := congrArg Complex.im hcoe
  simp at him

/-- Positive witness on `Circle`: for the jointly faithful single-member family `z ↦ z`,
`traceDistSq` vanishes at `g` if and only if `g = 1`. -/
theorem traceDistSq_circle_id_eq_zero_iff (g : Circle) :
    traceDistSq (fun _ : Fin 1 ↦ circleZPowIrrepModel 1) g = 0 ↔ g = 1 :=
  traceDistSq_eq_zero_iff isJointlyFaithful_circle_id g

/-- Positive witness on `Circle`: for the jointly faithful family `z ↦ z`, `traceDistSq` is
strictly positive at `Circle.exp (Real.pi / 2)`. -/
theorem traceDistSq_circle_id_exp_pi_div_two_pos :
    0 < traceDistSq (fun _ : Fin 1 ↦ circleZPowIrrepModel 1) (Circle.exp (Real.pi / 2)) := by
  refine lt_of_le_of_ne (traceDistSq_nonneg _ _) (Ne.symm ?_)
  rw [ne_eq, traceDistSq_circle_id_eq_zero_iff]
  exact circle_exp_pi_div_two_ne_one

/-- Negative witness on `Circle`: the 1-element trivial representation family `z ↦ 1` is not
jointly faithful. -/
theorem not_isJointlyFaithful_circle_trivial :
    ¬ IsJointlyFaithful (fun _ : Fin 1 ↦ circleZPowIrrepModel 0) := by
  intro h
  refine circle_exp_pi_div_two_ne_one (h (Circle.exp (Real.pi / 2)) fun _ ↦ ?_)
  ext v
  simp [circleZPowIrrepModel_rep_apply]

/-- Negative witness on `Circle`: for the 1-element trivial representation family `z ↦ 1`,
`traceDistSq` vanishes at `Circle.exp (Real.pi / 2)` even though
`Circle.exp (Real.pi / 2) ≠ 1`. -/
theorem traceDistSq_circle_trivial_exp_pi_div_two :
    Circle.exp (Real.pi / 2) ≠ 1 ∧
      traceDistSq (fun _ : Fin 1 ↦ circleZPowIrrepModel 0) (Circle.exp (Real.pi / 2)) = 0 := by
  refine ⟨circle_exp_pi_div_two_ne_one, ?_⟩
  rw [traceDistSq_eq_half_sum_norm_sub_sq]
  simp [circleZPowIrrepModel_rep_apply]

end Witnesses

end TauCeti.IrrepModel

end LocalBiLipschitzAndHessian

