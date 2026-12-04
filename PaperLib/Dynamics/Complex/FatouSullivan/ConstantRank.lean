/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Complex.ClassK.Connectivity
public import TauCeti.Analysis.Complex.RiemannSurface.Degree

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import TauCeti.Analysis.Complex.RiemannSurface.Ramification

/-!
# Constant-Rank Level Curves and Rational Map Degree Agreement

Two finite-dimensional rigidity tools used in Sullivan's no-wandering-domains proof:

1. **Constant-rank level curve (`PaperLib.Dynamics.exists_const_curve_of_contDiffOn_lt`)**:
   every $C^1$ map $E \colon U \subseteq \mathbb{R}^M \to \mathbb{R}^N$ with $N < M$ admits a
   nonconstant continuous (in fact $C^1$ and locally injective) curve
   $\gamma \colon (-\delta, \delta) \to U$ along which $E \circ \gamma$ is constant, proved
   directly from the inverse function theorem at a point where the differential attains its
   maximal rank on $U$.
2. **Degree and rational map agreement**:
   - `PaperLib.Dynamics.two_le_degree_of_isClassK_empty`: every globally holomorphic non-Möbius
     class-$\mathbb{K}$ map has degree $\ge 2$.
   - `PaperLib.Dynamics.finite_ramificationPts_of_isClassK_empty`: every globally holomorphic
     class-$\mathbb{K}$ map has finitely many ramification points (`1 < localMultiplicity f z`).
   - `PaperLib.Dynamics.degree_conj_homeomorph_eq`: topological conjugacy between globally
     holomorphic nonconstant maps on `OnePoint ℂ` preserves degree.
   - `PaperLib.Dynamics.eq_of_eqOn_finset_of_degree_le`: two globally holomorphic nonconstant maps
     of degree $\le d$ on `OnePoint ℂ` that agree at $2d + 1$ points where they are finite are
     identically equal.

## Main declarations

* `PaperLib.Dynamics.exists_const_curve_of_contDiffOn_lt`
* `PaperLib.Dynamics.two_le_degree_of_isClassK_empty`
* `PaperLib.Dynamics.finite_ramificationPts_of_isClassK_empty`
* `PaperLib.Dynamics.degree_conj_homeomorph_eq`
* `PaperLib.Dynamics.eq_of_eqOn_finset_of_degree_le`
-/

public section

open _root_.Dynamics Filter Function Metric OnePoint Set Topology
open TauCeti.RiemannSurface
open scoped ContDiff Manifold OnePoint

namespace PaperLib.Dynamics

/-! ### 1. Constant-Rank Level Curves -/

section ConstantRank

private lemma exists_max_finrank_fderiv {M N : ℕ} {U : Set (Fin M → ℝ)} (hU_ne : U.Nonempty)
    (E : (Fin M → ℝ) → (Fin N → ℝ)) :
    ∃ t₀ ∈ U, ∀ t ∈ U,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ E t).toLinearMap) ≤
        Module.finrank ℝ (LinearMap.range (fderiv ℝ E t₀).toLinearMap) := by
  let S : Set ℕ :=
    { r | ∃ t ∈ U, Module.finrank ℝ (LinearMap.range (fderiv ℝ E t).toLinearMap) = r }
  obtain ⟨t₁, ht₁⟩ := hU_ne
  have hSne : S.Nonempty := ⟨_, t₁, ht₁, rfl⟩
  have hSbdd : BddAbove S := ⟨N, by
    rintro r ⟨t, _, rfl⟩
    calc Module.finrank ℝ (LinearMap.range (fderiv ℝ E t).toLinearMap)
        ≤ Module.finrank ℝ (Fin N → ℝ) := Submodule.finrank_le _
      _ = N := Module.finrank_fin_fun ℝ⟩
  have hmem : sSup S ∈ S := Nat.sSup_mem hSne hSbdd
  obtain ⟨t₀, ht₀, hr₀⟩ := hmem
  exact ⟨t₀, ht₀, fun t ht ↦ hr₀ ▸ le_csSup hSbdd ⟨t, ht, rfl⟩⟩

/-- **Constant-rank level curve theorem**: if $U \subseteq \mathbb{R}^M$ is a nonempty open set,
$E \colon \mathbb{R}^M \to \mathbb{R}^N$ is $C^1$ on $U$, and $N < M$, then there exist
$t_0 \in U$, $\delta > 0$, and a curve $\gamma \colon \mathbb{R} \to \mathbb{R}^M$ that is
continuous and injective on $(-\delta, \delta)$ with $\gamma(0) = t_0$,
$\gamma((-\delta, \delta)) \subseteq U$, and $E(\gamma(\tau)) = E(t_0)$ for all
$\tau \in (-\delta, \delta)$. -/
theorem exists_const_curve_of_contDiffOn_lt {M N : ℕ} (hNM : N < M)
    {U : Set (Fin M → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {E : (Fin M → ℝ) → (Fin N → ℝ)} (hE : ContDiffOn ℝ 1 E U) :
    ∃ (t₀ : Fin M → ℝ) (δ : ℝ) (γ : ℝ → (Fin M → ℝ)),
      t₀ ∈ U ∧ 0 < δ ∧ γ 0 = t₀ ∧
      ContinuousOn γ (Metric.ball 0 δ) ∧
      (∀ τ ∈ Metric.ball 0 δ, γ τ ∈ U) ∧
      (∀ τ ∈ Metric.ball 0 δ, E (γ τ) = E t₀) ∧
      InjOn γ (Metric.ball 0 δ) := by
  classical
  obtain ⟨t₀, ht₀, hmax⟩ := exists_max_finrank_fderiv hU_ne E
  set L₀ : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ) := fderiv ℝ E t₀
  set K : Submodule ℝ (Fin M → ℝ) := LinearMap.ker L₀.toLinearMap
  set R : Submodule ℝ (Fin N → ℝ) := LinearMap.range L₀.toLinearMap
  obtain ⟨K', hKK'⟩ := Submodule.exists_isCompl K
  obtain ⟨R', hRR'⟩ := Submodule.exists_isCompl R
  -- Split `Fin M → ℝ ≃ K' × K` via the complementary subspaces.
  let sumEquiv : (K' × K) ≃L[ℝ] (Fin M → ℝ) :=
    (Submodule.prodEquivOfIsCompl K' K hKK'.symm).toContinuousLinearEquiv
  let P : (Fin N → ℝ) →L[ℝ] R :=
    (Submodule.projectionOnto R R' hRR').toContinuousLinearMap
  have hP_on_R : ∀ y : R, P y.1 = y := fun y ↦ Submodule.projectionOnto_apply_left hRR' y
  -- `L₀` restricted to `K'` is a linear equivalence `K' ≃ R`.
  have hK'inj : Injective (fun x : K' ↦ P (L₀ x.1)) := by
    intro x₁ x₂ hx
    have hL : L₀ (x₁.1 - x₂.1) = 0 := by
      have hsub : P (L₀ (x₁.1 - x₂.1)) = 0 := by
        rw [map_sub, map_sub]
        exact sub_eq_zero.mpr hx
      have hmemR : L₀ (x₁.1 - x₂.1) ∈ R := LinearMap.mem_range_self L₀.toLinearMap _
      have hval := congrArg Subtype.val (hP_on_R ⟨L₀ (x₁.1 - x₂.1), hmemR⟩)
      exact hval.symm.trans (by rw [hsub]; rfl)
    have hmemK : x₁.1 - x₂.1 ∈ K := hL
    have hmemK' : x₁.1 - x₂.1 ∈ K' := K'.sub_mem x₁.2 x₂.2
    have hzero : x₁.1 - x₂.1 = 0 := by
      have hbot : x₁.1 - x₂.1 ∈ (⊥ : Submodule ℝ (Fin M → ℝ)) :=
        hKK'.inf_eq_bot ▸ ⟨hmemK, hmemK'⟩
      simpa using hbot
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hK'surj : Surjective (fun x : K' ↦ P (L₀ x.1)) := by
    rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := hy
    have hz_split : z = (sumEquiv.symm z).1.1 + (sumEquiv.symm z).2.1 := by
      have := sumEquiv.apply_symm_apply z
      exact this.symm
    refine ⟨(sumEquiv.symm z).1, ?_⟩
    have hker : L₀ (sumEquiv.symm z).2.1 = 0 := (sumEquiv.symm z).2.2
    have hLz : L₀ (sumEquiv.symm z).1.1 = y := by
      calc L₀ (sumEquiv.symm z).1.1
          = L₀ (sumEquiv.symm z).1.1 + L₀ (sumEquiv.symm z).2.1 := by rw [hker, add_zero]
        _ = L₀ ((sumEquiv.symm z).1.1 + (sumEquiv.symm z).2.1) := (map_add _ _ _).symm
        _ = L₀ z := by rw [← hz_split]
        _ = y := hz
    change P (L₀ (sumEquiv.symm z).1.1) = ⟨y, ⟨z, hz⟩⟩
    rw [hLz]
    exact hP_on_R ⟨y, ⟨z, hz⟩⟩
  let e₀Lin : K' →ₗ[ℝ] R :=
    P.toLinearMap.comp (L₀.toLinearMap.comp K'.subtype)
  let e₀ : K' ≃L[ℝ] R :=
    (LinearEquiv.ofBijective e₀Lin ⟨hK'inj, hK'surj⟩).toContinuousLinearEquiv
  -- `K` is nontrivial since `finrank R ≤ N < M`.
  have hK_pos : 0 < Module.finrank ℝ K := by
    have hadd : Module.finrank ℝ R + Module.finrank ℝ K = Module.finrank ℝ (Fin M → ℝ) :=
      LinearMap.finrank_range_add_finrank_ker L₀.toLinearMap
    have hM : Module.finrank ℝ (Fin M → ℝ) = M := Module.finrank_fin_fun ℝ
    have hRle : Module.finrank ℝ R ≤ N := by
      calc Module.finrank ℝ R ≤ Module.finrank ℝ (Fin N → ℝ) := Submodule.finrank_le _
        _ = N := Module.finrank_fin_fun ℝ
    omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hK_pos
  -- Define `Φ (x, y) = (P (E (sumEquiv (x, y))), y)` near `p₀ = sumEquiv.symm t₀`.
  let p₀ : K' × K := sumEquiv.symm t₀
  have hp₀ : sumEquiv p₀ = t₀ := sumEquiv.apply_symm_apply t₀
  let Φ : K' × K → R × K := fun p ↦ (P (E (sumEquiv p)), p.2)
  let DΦ : (K' × K) ≃L[ℝ] (R × K) := e₀.prodCongr (ContinuousLinearEquiv.refl ℝ K)
  have hE_at : ContDiffAt ℝ 1 E t₀ := hE.contDiffAt (hU_open.mem_nhds ht₀)
  have hE_fderiv : HasFDerivAt E L₀ t₀ :=
    (hE_at.differentiableAt one_ne_zero).hasFDerivAt
  have hΦ_contDiff : ContDiffAt ℝ 1 Φ p₀ := by
    refine ContDiffAt.prodMk ?_ contDiffAt_snd
    exact P.contDiff.contDiffAt.comp p₀
      ((hp₀ ▸ hE_at).comp p₀ sumEquiv.contDiff.contDiffAt)
  have hΦ_fderiv : HasFDerivAt Φ (DΦ : (K' × K) →L[ℝ] (R × K)) p₀ := by
    have h1 : HasFDerivAt (fun p : K' × K ↦ P (E (sumEquiv p)))
        (P.comp (L₀.comp sumEquiv.toContinuousLinearMap)) p₀ :=
      P.hasFDerivAt.comp p₀ ((hp₀ ▸ hE_fderiv).comp p₀ sumEquiv.hasFDerivAt)
    have h2 : HasFDerivAt (fun p : K' × K ↦ p.2) (ContinuousLinearMap.snd ℝ K' K) p₀ :=
      hasFDerivAt_snd
    have hprod := h1.prodMk h2
    have hlin : (DΦ : (K' × K) →L[ℝ] (R × K)) =
        (P.comp (L₀.comp sumEquiv.toContinuousLinearMap)).prod
          (ContinuousLinearMap.snd ℝ K' K) := by
      apply ContinuousLinearMap.ext
      rintro ⟨dx, dy⟩
      apply Prod.ext
      · change P (L₀ dx.1) = P (L₀ (dx.1 + dy.1))
        have hdy : L₀ dy.1 = 0 := dy.2
        rw [map_add, hdy, add_zero]
      · rfl
    exact hlin.symm ▸ hprod
  have hΦ_strict : HasStrictFDerivAt Φ (DΦ : (K' × K) →L[ℝ] (R × K)) p₀ :=
    hΦ_contDiff.hasStrictFDerivAt hΦ_fderiv one_ne_zero
  let Ψ : R × K → K' × K := hΦ_strict.localInverse Φ DΦ p₀
  let q₀ : R × K := Φ p₀
  have hΨ_contDiff : ContDiffAt ℝ 1 Ψ q₀ :=
    hΦ_contDiff.to_localInverse hΦ_fderiv one_ne_zero
  have hΨ_q₀ : Ψ q₀ = p₀ := hΦ_strict.localInverse_apply_image
  have hΨ_right : ∀ᶠ q in 𝓝 q₀, Φ (Ψ q) = q := hΦ_strict.eventually_right_inverse
  have hΨ_cont : ContinuousAt Ψ q₀ := hΦ_strict.localInverse_continuousAt
  -- Find an open ball around `q₀` where `Ψ` is `C¹`, right-inverse to `Φ`, and lands in `U`.
  have hW_memU : ∀ᶠ q in 𝓝 q₀, sumEquiv (Ψ q) ∈ U := by
    have hcomp : ContinuousAt (fun q ↦ sumEquiv (Ψ q)) q₀ :=
      sumEquiv.continuous.continuousAt.comp hΨ_cont
    have hmem : sumEquiv (Ψ q₀) ∈ U := by rw [hΨ_q₀, hp₀]; exact ht₀
    exact hcomp.preimage_mem_nhds (hU_open.mem_nhds hmem)
  have hW_diff : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ Ψ q :=
    (hΨ_contDiff.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt one_ne_zero
  have hW_cont : ∀ᶠ q in 𝓝 q₀, ContinuousAt Ψ q :=
    (hΨ_contDiff.eventually (by simp)).mono fun q hq ↦ hq.continuousAt
  obtain ⟨r₁, hr₁_pos, hq_all⟩ := Metric.eventually_nhds_iff_ball.mp
    (hW_memU.and (hΨ_right.and (hW_diff.and hW_cont)))
  have hΨ_contOn : ContinuousOn Ψ (Metric.ball q₀ r₁) := fun q hq ↦
    (hq_all q hq).2.2.2.continuousWithinAt
  -- Define `G q := E (sumEquiv (Ψ q))`. On `ball q₀ r₁`, `P (G q) = q.1`.
  let G : R × K → (Fin N → ℝ) := fun q ↦ E (sumEquiv (Ψ q))
  have hPG : ∀ q ∈ Metric.ball q₀ r₁, P (G q) = q.1 := fun q hq ↦
    congrArg Prod.fst (hq_all q hq).2.1
  -- Show that at every `q ∈ ball q₀ r₁`, `fderiv ℝ G q (0, v) = 0`.
  have hDG_ker : ∀ q ∈ Metric.ball q₀ r₁, fderiv ℝ G q (0, v) = 0 := by
    intro q hq
    have hqU : sumEquiv (Ψ q) ∈ U := (hq_all q hq).1
    have hΨd : DifferentiableAt ℝ Ψ q := (hq_all q hq).2.2.1
    have hEd : DifferentiableAt ℝ E (sumEquiv (Ψ q)) :=
      (hE.contDiffAt (hU_open.mem_nhds hqU)).differentiableAt one_ne_zero
    have hGd : HasFDerivAt G
        ((fderiv ℝ E (sumEquiv (Ψ q))).comp
          (sumEquiv.toContinuousLinearMap.comp (fderiv ℝ Ψ q))) q :=
      hEd.hasFDerivAt.comp q (sumEquiv.hasFDerivAt.comp q hΨd.hasFDerivAt)
    have hPG_eq : (fun x ↦ P (G x)) =ᶠ[𝓝 q] Prod.fst :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hq) hPG
    have hPG_fderiv : HasFDerivAt (fun x ↦ P (G x))
        (ContinuousLinearMap.fst ℝ R K) q :=
      hasFDerivAt_fst.congr_of_eventuallyEq hPG_eq
    have hPG_comp : P.comp (fderiv ℝ G q) = ContinuousLinearMap.fst ℝ R K :=
      (P.hasFDerivAt.comp q hGd.differentiableAt.hasFDerivAt).unique hPG_fderiv
    have hPG_apply : ∀ w : R × K, P (fderiv ℝ G q w) = w.1 := fun w ↦ by
      have := congrArg (fun T : (R × K) →L[ℝ] R ↦ T w) hPG_comp
      simpa using this
    -- Define `A : R →ₗ[ℝ] (Fin N → ℝ)` by `du ↦ fderiv ℝ G q (du, 0)`.
    let A : R →ₗ[ℝ] (Fin N → ℝ) :=
      (fderiv ℝ G q).toLinearMap.comp (LinearMap.inl ℝ R K)
    have hA_inj : Injective A := fun u₁ u₂ hu ↦ by
      have h1 : P (fderiv ℝ G q (u₁, 0)) = u₁ := hPG_apply (u₁, 0)
      have h2 : P (fderiv ℝ G q (u₂, 0)) = u₂ := hPG_apply (u₂, 0)
      change fderiv ℝ G q (u₁, 0) = fderiv ℝ G q (u₂, 0) at hu
      rw [← h1, ← h2, hu]
    -- `finrank (range A) = finrank R`, while `finrank (range (fderiv G q)) ≤ finrank R`.
    have hrangeA_le : LinearMap.range A ≤ LinearMap.range (fderiv ℝ G q).toLinearMap := by
      rintro _ ⟨u, rfl⟩
      exact ⟨(u, 0), rfl⟩
    have hrangeG_le :
        Module.finrank ℝ (LinearMap.range (fderiv ℝ G q).toLinearMap) ≤
          Module.finrank ℝ R := by
      rw [hGd.fderiv]
      have hsub : LinearMap.range ((fderiv ℝ E (sumEquiv (Ψ q))).comp
          (sumEquiv.toContinuousLinearMap.comp (fderiv ℝ Ψ q))).toLinearMap ≤
          LinearMap.range (fderiv ℝ E (sumEquiv (Ψ q))).toLinearMap := by
        rintro _ ⟨w, rfl⟩
        exact ⟨sumEquiv (fderiv ℝ Ψ q w), rfl⟩
      exact (Submodule.finrank_mono hsub).trans (hmax _ hqU)
    have hfinrankA : Module.finrank ℝ (LinearMap.range A) = Module.finrank ℝ R :=
      LinearMap.finrank_range_of_inj hA_inj
    have hrange_eq : LinearMap.range A = LinearMap.range (fderiv ℝ G q).toLinearMap :=
      Submodule.eq_of_le_of_finrank_le hrangeA_le (hfinrankA.symm ▸ hrangeG_le)
    -- Therefore `fderiv G q (0, v) = A u` for some `u : R`, and applying `P` forces `u = 0`.
    have hmem : fderiv ℝ G q (0, v) ∈ LinearMap.range A :=
      hrange_eq.symm ▸ LinearMap.mem_range_self (fderiv ℝ G q).toLinearMap (0, v)
    obtain ⟨u, hu⟩ := hmem
    have hu0 : u = 0 := by
      have h1 : P (fderiv ℝ G q (u, 0)) = u := hPG_apply (u, 0)
      have h2 : P (fderiv ℝ G q (0, v)) = 0 := hPG_apply (0, v)
      change fderiv ℝ G q (u, 0) = fderiv ℝ G q (0, v) at hu
      rw [← h1, hu, h2]
    rw [← hu, hu0, map_zero]
  -- Parameterize the curve `τ ↦ sumEquiv (Ψ (q₀.1, q₀.2 + τ • v))` on `ball 0 δ`.
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let δ : ℝ := r₁ / ‖v‖
  have hδ_pos : 0 < δ := div_pos hr₁_pos hv_pos
  let c : ℝ → R × K := fun τ ↦ (q₀.1, q₀.2 + τ • v)
  have hc_ball : ∀ τ ∈ Metric.ball (0 : ℝ) δ, c τ ∈ Metric.ball q₀ r₁ := by
    intro τ hτ
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_eq_norm]
    have h1 : ‖(q₀.2 + τ • v) - q₀.2‖ = |τ| * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [h1, max_eq_right (by positivity)]
    have hτ' : |τ| < r₁ / ‖v‖ := by simpa [Metric.mem_ball, Real.dist_eq, δ] using hτ
    exact (lt_div_iff₀ hv_pos).mp hτ'
  let γ : ℝ → (Fin M → ℝ) := fun τ ↦ sumEquiv (Ψ (c τ))
  refine ⟨t₀, δ, γ, ht₀, hδ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · simp [γ, c, hΨ_q₀, hp₀]
  · refine sumEquiv.continuous.comp_continuousOn ?_
    refine hΨ_contOn.comp ?_ (fun τ hτ ↦ hc_ball τ hτ)
    exact (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const)))
      |>.continuousOn
  · exact fun τ hτ ↦ (hq_all (c τ) (hc_ball τ hτ)).1
  · intro τ hτ
    have hhasFDeriv : ∀ s ∈ Metric.ball (0 : ℝ) δ,
        HasFDerivAt (E ∘ γ) (0 : ℝ →L[ℝ] (Fin N → ℝ)) s := by
      intro s hs
      have hcs : c s ∈ Metric.ball q₀ r₁ := hc_ball s hs
      have hΨd : DifferentiableAt ℝ Ψ (c s) := (hq_all (c s) hcs).2.2.1
      have hEd : DifferentiableAt ℝ E (sumEquiv (Ψ (c s))) :=
        (hE.contDiffAt (hU_open.mem_nhds (hq_all (c s) hcs).1)).differentiableAt one_ne_zero
      have hGd : DifferentiableAt ℝ G (c s) :=
        hEd.comp (c s) (sumEquiv.differentiableAt.comp (c s) hΨd)
      have h2 : HasFDerivAt (fun τ : ℝ ↦ q₀.2 + τ • v)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v) s := by
        have h2' := (hasFDerivAt_const (𝕜 := ℝ) q₀.2 s).add
          ((hasFDerivAt_id (𝕜 := ℝ) s).smul_const v)
        rwa [zero_add] at h2'
      have hc_fderiv : HasFDerivAt c
          ((0 : ℝ →L[ℝ] R).prod
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v)) s :=
        (hasFDerivAt_const (𝕜 := ℝ) q₀.1 s).prodMk h2
      have hcomp := hGd.hasFDerivAt.comp s hc_fderiv
      have hzero : (fderiv ℝ G (c s)).comp
          ((0 : ℝ →L[ℝ] R).prod
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v)) = 0 := by
        apply ContinuousLinearMap.ext
        intro a
        have hpair : ((0 : ℝ →L[ℝ] R).prod
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v)) a =
            a • (0, v) := by
          apply Prod.ext <;> simp
        change fderiv ℝ G (c s)
          (((0 : ℝ →L[ℝ] R).prod
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v)) a) = 0
        rw [hpair, _root_.map_smul, hDG_ker (c s) hcs, smul_zero]
      simpa [Function.comp_def, G, γ, hzero] using hcomp
    have hconst := (convex_ball (0 : ℝ) δ).is_const_of_fderivWithin_eq_zero
      (f := E ∘ γ)
      (fun s hs ↦ (hhasFDeriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hs]
        exact (hhasFDeriv s hs).fderiv)
      hτ (Metric.mem_ball_self hδ_pos)
    simpa [Function.comp_def, γ, c, hΨ_q₀, hp₀] using hconst
  · intro τ₁ hτ₁ τ₂ hτ₂ hγeq
    have hΨeq : Ψ (c τ₁) = Ψ (c τ₂) := sumEquiv.injective hγeq
    have hceq : c τ₁ = c τ₂ := by
      have h1 := (hq_all (c τ₁) (hc_ball τ₁ hτ₁)).2.1
      have h2 := (hq_all (c τ₂) (hc_ball τ₂ hτ₂)).2.1
      rw [← h1, ← h2, hΨeq]
    have hv_eq : q₀.2 + τ₁ • v = q₀.2 + τ₂ • v := congrArg Prod.snd hceq
    have hsmul : (τ₁ - τ₂) • v = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel hv_eq
    rcases smul_eq_zero.mp hsmul with hsub | hv0
    · exact sub_eq_zero.mp hsub
    · exact absurd hv0 hv

end ConstantRank

/-! ### 2. Degree, Ramification, and Rational Map Agreement on `OnePoint ℂ` -/

section DegreeAndAgreement

private lemma connectedSpace_onePoint_complex : ConnectedSpace (OnePoint ℂ) := by
  have hpre : IsPreconnected (Set.univ : Set (OnePoint ℂ)) := by
    have hdense : DenseRange (OnePoint.some : ℂ → OnePoint ℂ) := OnePoint.denseRange_coe
    rw [← hdense.closure_eq, ← Set.image_univ]
    have hcont : Continuous (OnePoint.some : ℂ → OnePoint ℂ) := OnePoint.continuous_coe
    exact (isPreconnected_univ.image OnePoint.some hcont.continuousOn).closure
  exact { toPreconnectedSpace := preconnectedSpace_iff_univ.mpr hpre,
          toNonempty := ⟨(∞ : OnePoint ℂ)⟩ }

private noncomputable def finiteMapOfMDiff {f : OnePoint ℂ → OnePoint ℂ}
    (hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hnc : ∃ x y, f x ≠ f y) :
    FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ) :=
  have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
  FiniteHolomorphicMap.ofMDifferentiable hmd hnc

private lemma coe_finiteMapOfMDiff {f : OnePoint ℂ → OnePoint ℂ}
    (hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hnc : ∃ x y, f x ≠ f y) :
    (finiteMapOfMDiff hmd hnc : OnePoint ℂ → OnePoint ℂ) = f := by
  have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
  exact FiniteHolomorphicMap.coe_ofMDifferentiable hmd hnc

private lemma isClassK_empty_exists_ne {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f) :
    ∃ x y, f x ≠ f y := by
  by_contra hall
  push Not at hall
  exact hf.not_eventuallyConst (z := (∞ : OnePoint ℂ)) (by simp)
    (eventuallyConst_iff_exists_eventuallyEq.mpr
      ⟨f (∞ : OnePoint ℂ), Eventually.of_forall fun z ↦ hall z (∞ : OnePoint ℂ)⟩)

/-- Every globally holomorphic non-Möbius class-$\mathbb{K}$ map (`E = ∅`) has degree at
least $2$. -/
theorem two_le_degree_of_isClassK_empty {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK ∅ f) (hnm : ¬ IsMobiusSphere f) :
    2 ≤ degree f := by
  have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun _ ↦ hf.mdifferentiableAt (by simp)
  set F := finiteMapOfMDiff hmd (isClassK_empty_exists_ne hf)
  have hcoe : (F : OnePoint ℂ → OnePoint ℂ) = f := coe_finiteMapOfMDiff _ _
  have hpos : 0 < degree f := hcoe ▸ degree_pos F
  by_contra hlt2
  have hd1 : degree F = 1 := by rw [hcoe]; omega
  have hinj : Injective f := by
    have h := EquivLike.injective (biholomorphOfDegreeEqOne F hd1)
    rwa [biholomorphOfDegreeEqOne_toFun, hcoe] at h
  exact hnm (hf.isMobiusSphere_iff_empty_and_injective.mpr ⟨rfl, hinj⟩)

/-- Every globally holomorphic class-$\mathbb{K}$ map (`E = ∅`) has only finitely many
ramification points (`1 < localMultiplicity f z`). -/
theorem finite_ramificationPts_of_isClassK_empty {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK ∅ f) :
    {z : OnePoint ℂ | 1 < localMultiplicity f z}.Finite := by
  have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun _ ↦ hf.mdifferentiableAt (by simp)
  set F := finiteMapOfMDiff hmd (isClassK_empty_exists_ne hf)
  have hcoe : (F : OnePoint ℂ → OnePoint ℂ) = f := coe_finiteMapOfMDiff _ _
  simpa [hcoe] using F.finite_setOf_one_lt_localMultiplicity

/-- If two globally holomorphic nonconstant maps $f, g \colon \widehat{\mathbb{C}} \to
\widehat{\mathbb{C}}$ are topologically conjugate via a homeomorphism $\Phi$, then they have the
same degree. -/
theorem degree_conj_homeomorph_eq {f : OnePoint ℂ → OnePoint ℂ}
    (hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hnc : ∃ x y, f x ≠ f y)
    (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hmd_g : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Φ ∘ f ∘ Φ.symm)) :
    degree (Φ ∘ f ∘ Φ.symm) = degree f := by
  have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
  set g : OnePoint ℂ → OnePoint ℂ := Φ ∘ f ∘ Φ.symm
  have hnc_g : ∃ x y, g x ≠ g y := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨Φ x, Φ y, fun h ↦ hxy (Φ.injective (by simpa [g] using h))⟩
  set F := finiteMapOfMDiff hmd hnc
  set G := finiteMapOfMDiff hmd_g hnc_g
  have hF : (F : OnePoint ℂ → OnePoint ℂ) = f := coe_finiteMapOfMDiff _ _
  have hG : (G : OnePoint ℂ → OnePoint ℂ) = g := coe_finiteMapOfMDiff _ _
  -- Avoid the finitely many critical values of `F` and pulled-back critical values of `G`.
  let bad : Set (OnePoint ℂ) :=
    (f '' {x | 1 < localMultiplicity f x}) ∪
      (Φ.symm '' (g '' {x | 1 < localMultiplicity g x}))
  have hbad : bad.Finite :=
    ((hF ▸ F.finite_setOf_one_lt_localMultiplicity).image f).union
      (((hG ▸ G.finite_setOf_one_lt_localMultiplicity).image g).image Φ.symm)
  have hinf : (Set.univ : Set (OnePoint ℂ)).Infinite :=
    Set.infinite_univ_iff.mpr (Infinite.of_injective OnePoint.some OnePoint.coe_injective)
  obtain ⟨y, _, hy_not_bad⟩ := (hinf.sdiff hbad).nonempty
  have hF_reg : ∀ x ∈ f ⁻¹' {y}, localMultiplicity f x = 1 := by
    intro x hx
    have hpos : 0 < localMultiplicity f x := hF ▸ localMultiplicity_pos F x
    have hle : ¬ 1 < localMultiplicity f x := fun hgt ↦
      hy_not_bad (Or.inl ⟨x, hgt, hx⟩)
    omega
  have hG_reg : ∀ x ∈ g ⁻¹' {Φ y}, localMultiplicity g x = 1 := by
    intro x hx
    have hpos : 0 < localMultiplicity g x := hG ▸ localMultiplicity_pos G x
    have hle : ¬ 1 < localMultiplicity g x := fun hgt ↦
      hy_not_bad (Or.inr ⟨Φ y, ⟨x, hgt, hx⟩, Φ.symm_apply_apply y⟩)
    omega
  have hdegF : degree f = (F.finite_fiber y).toFinset.card := by
    rw [← hF, degree_eq_fiber_sum F y, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hF]
    exact hF_reg x (by simpa [hF] using (F.finite_fiber y).mem_toFinset.mp hx)
  have hdegG : degree g = (G.finite_fiber (Φ y)).toFinset.card := by
    rw [← hG, degree_eq_fiber_sum G (Φ y), Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hG]
    exact hG_reg x (by simpa [hG] using (G.finite_fiber (Φ y)).mem_toFinset.mp hx)
  rw [hdegG, hdegF]
  refine Finset.card_bij (fun x _ ↦ Φ.symm x) ?_ ?_ ?_
  · intro x hx
    have hxg : g x = Φ y := by simpa [hG] using (G.finite_fiber (Φ y)).mem_toFinset.mp hx
    have hfx : f (Φ.symm x) = y := Φ.injective (by simpa [g] using hxg)
    exact (F.finite_fiber y).mem_toFinset.mpr (by simpa [hF] using hfx)
  · intro x₁ _ x₂ _ h
    exact Φ.symm.injective h
  · intro x hx
    have hfx : f x = y := by simpa [hF] using (F.finite_fiber y).mem_toFinset.mp hx
    refine ⟨Φ x, (G.finite_fiber (Φ y)).mem_toFinset.mpr ?_, Φ.symm_apply_apply x⟩
    simpa [hG, g] using congrArg Φ hfx

/-- **Rational map agreement lemma**: if two globally holomorphic nonconstant maps
$f, g \colon \widehat{\mathbb{C}} \to \widehat{\mathbb{C}}$ both have degree $\le d$ and agree
at $2d + 1$ distinct points where they take finite values, then $f = g$. -/
theorem eq_of_eqOn_finset_of_degree_le {d : ℕ} {f g : OnePoint ℂ → OnePoint ℂ}
    (hf_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hf_nc : ∃ x y, f x ≠ f y) (hf_deg : degree f ≤ d)
    (hg_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hg_nc : ∃ x y, g x ≠ g y) (hg_deg : degree g ≤ d)
    {S : Finset (OnePoint ℂ)} (hScard : 2 * d + 1 ≤ S.card)
    (hSeq : ∀ x ∈ S, f x = g x ∧ f x ≠ (∞ : OnePoint ℂ)) :
    f = g := by
  classical
  have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
  set F := finiteMapOfMDiff hf_md hf_nc
  set G := finiteMapOfMDiff hg_md hg_nc
  have hF : (F : OnePoint ℂ → OnePoint ℂ) = f := coe_finiteMapOfMDiff _ _
  have hG : (G : OnePoint ℂ → OnePoint ℂ) = g := coe_finiteMapOfMDiff _ _
  have hf_ne_infty : f ≠ fun _ ↦ (∞ : OnePoint ℂ) := by
    obtain ⟨x, y, hxy⟩ := hf_nc
    intro h
    exact hxy (by rw [congrFun h x, congrFun h y])
  have hg_ne_infty : g ≠ fun _ ↦ (∞ : OnePoint ℂ) := by
    obtain ⟨x, y, hxy⟩ := hg_nc
    intro h
    exact hxy (by rw [congrFun h x, congrFun h y])
  let mf : MeromorphicFunction (OnePoint ℂ) := ⟨f, hf_md, hf_ne_infty⟩
  let mg : MeromorphicFunction (OnePoint ℂ) := ⟨g, hg_md, hg_ne_infty⟩
  let mh : MeromorphicFunction (OnePoint ℂ) := mf - mg
  by_cases hh0 : mh = 0
  · have hmfmg : mf = mg := sub_eq_zero.mp hh0
    exact congrArg (fun m : MeromorphicFunction (OnePoint ℂ) ↦ (m : OnePoint ℂ → OnePoint ℂ)) hmfmg
  · exfalso
    -- Every `x ∈ S` is a zero of `mh`.
    have hS_zero : ∀ x ∈ S, mh x = ((0 : ℂ) : OnePoint ℂ) := by
      intro x hx
      obtain ⟨hfgx, hfx_ne⟩ := hSeq x hx
      have hgx_ne : g x ≠ (∞ : OnePoint ℂ) := hfgx ▸ hfx_ne
      change (mf - mg) x = ((0 : ℂ) : OnePoint ℂ)
      rw [MeromorphicFunction.sub_apply hfx_ne hgx_ne]
      congr 1
      have hfp : mf.finitePart x = mg.finitePart x := by
        apply OnePoint.coe_injective
        rw [MeromorphicFunction.coe_finitePart hfx_ne, MeromorphicFunction.coe_finitePart hgx_ne]
        exact hfgx
      exact sub_eq_zero.mpr hfp
    -- `mh` is nonconstant because `S` is nonempty (so `mh` vanishes somewhere) and `mh ≠ 0`.
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hSne
    have hh_nc : ∃ x y, mh x ≠ mh y := by
      by_contra hall
      push Not at hall
      have hzero : mh = 0 := by
        apply MeromorphicFunction.ext
        intro z
        rw [MeromorphicFunction.coe_zero, hall z x₀, hS_zero x₀ hx₀]
      exact hh0 hzero
    set H := finiteMapOfMDiff mh.mdifferentiable hh_nc
    have hH : (H : OnePoint ℂ → OnePoint ℂ) = mh := coe_finiteMapOfMDiff _ _
    -- Bound the poles of `H` by `D = F^*(∞) + G^*(∞)`.
    let ptInf : TauCeti.AlgebraicGeometry.WeilDivisor (OnePoint ℂ) :=
      TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (∞ : OnePoint ℂ)
    let D : TauCeti.AlgebraicGeometry.WeilDivisor (OnePoint ℂ) :=
      divisorPullback F ptInf + divisorPullback G ptInf
    have hD_nonneg : 0 ≤ D := add_nonneg
      (divisorPullback_nonneg (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint_nonneg _) F)
      (divisorPullback_nonneg (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint_nonneg _) G)
    have hD_deg : TauCeti.AlgebraicGeometry.WeilDivisor.degree D = (degree F : ℤ) + degree G := by
      rw [map_add, degree_divisorPullback_ofPoint, degree_divisorPullback_ofPoint]
    have hord_le : ∀ x : OnePoint ℂ,
        ((-D x : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun y ↦ OnePoint.affineChart (H y)) x := by
      intro x
      have hH_fp : (fun y ↦ OnePoint.affineChart (H y)) = mh.finitePart := by
        funext y
        simp [hH, MeromorphicFunction.finitePart_def]
      rw [hH_fp]
      have hsub_ev : mh.finitePart =ᶠ[𝓝[≠] x] mf.finitePart + (-mg.finitePart) := by
        have hadd := MeromorphicFunction.finitePart_add_eventuallyEq mf (-mg) x
        have hneg := MeromorphicFunction.finitePart_neg_eventuallyEq mg x
        filter_upwards [hadd, hneg] with y hy1 hy2
        change (mf - mg).finitePart y = mf.finitePart y + (-mg.finitePart y)
        rw [sub_eq_add_neg, hy1, Pi.add_apply, hy2, Pi.neg_apply]
      rw [meromorphicOrderAt_congr hsub_ev]
      have hmf_ord : ((-TauCeti.AlgebraicGeometry.WeilDivisor.coeff (divisorPullback F ptInf) x :
          ℤ) : WithTop ℤ) ≤ meromorphicOrderAt mf.finitePart x := by
        by_cases hfx : F x = (∞ : OnePoint ℂ)
        · have h1 := FiniteHolomorphicMap.meromorphicOrderAt_affineChart_comp_of_eq_infty F hfx
          have hfpF : (fun y ↦ OnePoint.affineChart (F y)) = mf.finitePart := by
            funext y; simp [hF, MeromorphicFunction.finitePart_def, mf]
          rw [hfpF] at h1
          rw [h1, coeff_divisorPullback, hfx,
            TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one]
        · have hge0 : (0 : WithTop ℤ) ≤ meromorphicOrderAt mf.finitePart x := by
            have hmf_ne : mf x ≠ (∞ : OnePoint ℂ) := by
              change f x ≠ (∞ : OnePoint ℂ)
              simpa [hF] using hfx
            have := (MeromorphicFunction.order_nonneg_iff (x := x) (f := mf)).mpr hmf_ne
            simpa [MeromorphicFunction.order_apply] using this
          refine le_trans ?_ hge0
          rw [coeff_divisorPullback,
            TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hfx, mul_zero]
          simp
      have hmg_ord : ((-TauCeti.AlgebraicGeometry.WeilDivisor.coeff (divisorPullback G ptInf) x :
          ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (-mg.finitePart) x := by
        rw [← TauCeti.RiemannSurface.meromorphicOrderAt_neg]
        by_cases hgx : G x = (∞ : OnePoint ℂ)
        · have h1 := FiniteHolomorphicMap.meromorphicOrderAt_affineChart_comp_of_eq_infty G hgx
          have hfpG : (fun y ↦ OnePoint.affineChart (G y)) = mg.finitePart := by
            funext y; simp [hG, MeromorphicFunction.finitePart_def, mg]
          rw [hfpG] at h1
          rw [h1, coeff_divisorPullback, hgx,
            TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one]
        · have hge0 : (0 : WithTop ℤ) ≤ meromorphicOrderAt mg.finitePart x := by
            have hmg_ne : mg x ≠ (∞ : OnePoint ℂ) := by
              change g x ≠ (∞ : OnePoint ℂ)
              simpa [hG] using hgx
            have := (MeromorphicFunction.order_nonneg_iff (x := x) (f := mg)).mpr hmg_ne
            simpa [MeromorphicFunction.order_apply] using this
          refine le_trans ?_ hge0
          rw [coeff_divisorPullback,
            TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hgx, mul_zero]
          simp
      have hmin := TauCeti.RiemannSurface.meromorphicOrderAt_add (f := mf.finitePart)
        (mg.meromorphicAt_finitePart x).neg
      refine le_trans ?_ hmin
      have ha_nn : 0 ≤ TauCeti.AlgebraicGeometry.WeilDivisor.coeff (divisorPullback F ptInf) x :=
        TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nonneg
          (divisorPullback_nonneg (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint_nonneg _) F) x
      have hb_nn : 0 ≤ TauCeti.AlgebraicGeometry.WeilDivisor.coeff (divisorPullback G ptInf) x :=
        TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nonneg
          (divisorPullback_nonneg (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint_nonneg _) G) x
      refine le_min ?_ ?_
      · refine le_trans ?_ hmf_ord
        exact_mod_cast (by
          change -(TauCeti.AlgebraicGeometry.WeilDivisor.coeff (divisorPullback F ptInf) x +
            TauCeti.AlgebraicGeometry.WeilDivisor.coeff (divisorPullback G ptInf) x) ≤ _
          omega)
      · refine le_trans ?_ hmg_ord
        exact_mod_cast (by
          change -(TauCeti.AlgebraicGeometry.WeilDivisor.coeff (divisorPullback F ptInf) x +
            TauCeti.AlgebraicGeometry.WeilDivisor.coeff (divisorPullback G ptInf) x) ≤ _
          omega)
    have hdegH_le : degree H ≤ 2 * d := by
      have hle := FiniteHolomorphicMap.degree_le_degree_of_neg_le_meromorphicOrderAt
        hD_nonneg H hord_le
      rw [hD_deg, hF, hG] at hle
      omega
    -- On the other hand, `S` embeds into the zero fiber `H ⁻¹' {0}`, so `2 * d + 1 ≤ degree H`.
    have hS_sub : S ⊆ (H.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset := by
      intro x hx
      exact (H.finite_fiber ((0 : ℂ) : OnePoint ℂ)).mem_toFinset.mpr
        (by simpa [hH] using hS_zero x hx)
    have hcard_le : S.card ≤ degree H := by
      rw [degree_eq_fiber_sum H ((0 : ℂ) : OnePoint ℂ)]
      calc S.card
          ≤ (H.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset.card := Finset.card_le_card hS_sub
        _ = ∑ _x ∈ (H.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset, 1 := by
            rw [Finset.card_eq_sum_ones]
        _ ≤ ∑ x ∈ (H.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset, localMultiplicity H x :=
            Finset.sum_le_sum fun x _ ↦ localMultiplicity_pos H x
    omega

end DegreeAndAgreement

end PaperLib.Dynamics
