module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Piecewise-Harmonic Unique Continuation and Localized Potentials

This module develops the functional-analytic and elliptic unique-continuation foundations for
piecewise-constant Calderón reconstruction and localized potentials in electrical impedance
tomography, formalized under standard Lean axioms.

First, using Douglas's range-inclusion theorem on complete real Hilbert spaces, we establish
Gebauer's localized-potentials dichotomy: for bounded linear operators `L₁ : H →L[ℝ] H₁` and
`L₂ : H →L[ℝ] H₂`, non-inclusion `¬ (range L₂* ≤ range L₁*)` of adjoint ranges is equivalent to
the existence, for every `K > 0` and `ε > 0`, of a sequence `(fᵢ)` in `H` driving the quadratic
energy difference `K ‖L₁ fᵢ‖² - ε ‖L₂ fᵢ‖²` to `-∞`, accompanied by explicit positive and negative
operator witnesses on `EuclideanSpace ℝ (Fin 2)`.

Second, we connect first-order weak-gradient orthogonality `∫_U ⟪∇w, ∇φ⟫ = 0` on `W^{1,2}(U)` to
distributional harmonicity `WeaklyHarmonicOn`, combine Weyl's regularity theorem with real-analytic
unique continuation to propagate almost-everywhere vanishing from any nonempty open subset to a
preconnected domain, and prove that puncturing a preconnected subset of `WithLp 2 (ℝ × E)`
(`[Nontrivial E]`) by a closed ball strictly inside an ambient ball preserves preconnectedness.

Third, on Lipschitz domains in `WithLp 2 (ℝ × E)`, we establish interior-closure regularity
`interior (closure P) = P`, vanishing ambient Lebesgue volume of bounded Lipschitz frontiers,
collar neighborhood isolation where a Lipschitz subdomain shares an open frontier patch with an
ambient Lipschitz domain, zero-Cauchy boundary unique continuation from a frontier patch with
vanishing `L²` trace and weak Neumann pairing, piecewise-constant conductivity propagation across
connected interiors with compactly punctured target cells, and the ball-source orthogonality
contradiction ruling out compactly supported `W^{1,2}` solutions against a uniform dipole source on
a ball.

## Main declarations

* `PaperLib.ImpedanceTomography.exists_seq_tendsto_atBot_of_not_range_adjoint_le`,
  `PaperLib.ImpedanceTomography.not_range_adjoint_le_iff_forall_exists_seq_tendsto_atBot`,
  `PaperLib.ImpedanceTomography.exists_seq_tendsto_atBot_euclideanSpace_fin_two`,
  `PaperLib.ImpedanceTomography.exists_not_tendsto_atBot_euclideanSpace_fin_two`: Gebauer's
  Hilbert-space localized-potentials dichotomy and non-degenerate witnesses on
  `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.ImpedanceTomography.weaklyHarmonicOn_value_of_forall_inner_gradient_eq_zero`,
  `PaperLib.ImpedanceTomography.value_ae_eq_zero_of_inner_gradient_eq_zero_of_open_subset`,
  `PaperLib.ImpedanceTomography.isPreconnected_diff_closedBall_withLp`: weak-gradient harmonicity,
  Weyl-analytic interior unique continuation, and punctured-domain preconnectedness in dimension
  at least `2`.
* `PaperLib.ImpedanceTomography.interior_closure_eq_of_isLipschitzDomainWith`,
  `PaperLib.ImpedanceTomography.volume_frontier_eq_zero_of_isLipschitzDomainWith`,
  `PaperLib.ImpedanceTomography.exists_open_nhd_inter_subset_of_frontier_patch`: Lipschitz-domain
  topological regularity, null frontier volume, and boundary-patch neighborhood isolation.
* `PaperLib.ImpedanceTomography.value_ae_eq_zero_of_zero_frontierTrace_patch`,
  `PaperLib.ImpedanceTomography.value_ae_eq_zero_across_connected_interior`,
  `PaperLib.ImpedanceTomography.not_exists_ae_zero_outside_closedBall_and_inner_gradient_eq_ball`:
  zero-Cauchy boundary unique continuation, piecewise-constant interface propagation, and the
  ball-source orthogonality contradiction.
-/

public section

noncomputable section

namespace PaperLib.ImpedanceTomography

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Gebauer's Hilbert-space localized-potentials dichotomy -/

section GebauerDichotomy

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Gebauer's Localized-Potentials Blowup.** For bounded linear operators `L₁ : H →L[ℝ] H₁` and
`L₂ : H →L[ℝ] H₂` between complete real Hilbert spaces, if the range of `L₂.adjoint` is not
contained in the range of `L₁.adjoint`, then for every `K > 0` and `ε > 0` there exists a sequence
`f : ℕ → H` along which `K * ‖L₁ (f i)‖ ^ 2 - ε * ‖L₂ (f i)‖ ^ 2` tends to `-∞`. -/
theorem exists_seq_tendsto_atBot_of_not_range_adjoint_le
    {L₁ : H →L[ℝ] H₁} {L₂ : H →L[ℝ] H₂}
    (h : ¬ (LinearMap.range (L₂.adjoint : H₂ →ₗ[ℝ] H) ≤
      LinearMap.range (L₁.adjoint : H₁ →ₗ[ℝ] H)))
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ f : ℕ → H,
      Tendsto (fun i ↦ K * ‖L₁ (f i)‖ ^ 2 - ε * ‖L₂ (f i)‖ ^ 2) atTop atBot := by
  have hnot : ¬ ∃ c : ℝ, 0 ≤ c ∧ ∀ g : H, ‖L₂ g‖ ≤ c * ‖L₁ g‖ := by
    intro hmaj
    apply h
    exact (ContinuousLinearMap.range_le_iff_exists_adjoint_norm_le L₂.adjoint L₁.adjoint).mpr
      (by simpa only [ContinuousLinearMap.adjoint_adjoint] using hmaj)
  push Not at hnot
  let c : ℝ := Real.sqrt (K / ε)
  obtain ⟨g, hcg⟩ := hnot c (Real.sqrt_nonneg _)
  have hsq : c ^ 2 * ‖L₁ g‖ ^ 2 < ‖L₂ g‖ ^ 2 := by
    rw [← mul_pow]
    exact sq_lt_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      abs_of_nonneg (norm_nonneg _)])
  have hKε : K * ‖L₁ g‖ ^ 2 < ε * ‖L₂ g‖ ^ 2 := by
    have hc2 : c ^ 2 = K / ε := Real.sq_sqrt (div_nonneg hK.le hε.le)
    rw [hc2, div_mul_eq_mul_div, div_lt_iff₀ hε] at hsq
    linarith
  set δ : ℝ := ε * ‖L₂ g‖ ^ 2 - K * ‖L₁ g‖ ^ 2
  have hδ : 0 < δ := sub_pos.mpr hKε
  refine ⟨fun i ↦ (i : ℝ) • g, ?_⟩
  have heq : (fun i : ℕ ↦ K * ‖L₁ ((i : ℝ) • g)‖ ^ 2 - ε * ‖L₂ ((i : ℝ) • g)‖ ^ 2) =
      fun i : ℕ ↦ -((i : ℝ) ^ 2 * δ) := by
    ext i
    simp only [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, δ]
    ring
  rw [heq]
  exact tendsto_neg_atTop_atBot.comp
    (Tendsto.atTop_mul_const hδ ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop))

/-- **Gebauer's Localized-Potentials Dichotomy.** For bounded linear operators `L₁ : H →L[ℝ] H₁`
and `L₂ : H →L[ℝ] H₂` between complete real Hilbert spaces, `range L₂.adjoint` fails to be
contained in `range L₁.adjoint` if and only if for every `K > 0` and `ε > 0` there exists a
sequence `f : ℕ → H` with `K * ‖L₁ (f i)‖ ^ 2 - ε * ‖L₂ (f i)‖ ^ 2 → -∞`. -/
theorem not_range_adjoint_le_iff_forall_exists_seq_tendsto_atBot
    (L₁ : H →L[ℝ] H₁) (L₂ : H →L[ℝ] H₂) :
    ¬ (LinearMap.range (L₂.adjoint : H₂ →ₗ[ℝ] H) ≤
        LinearMap.range (L₁.adjoint : H₁ →ₗ[ℝ] H)) ↔
      ∀ ⦃K ε : ℝ⦄, 0 < K → 0 < ε →
        ∃ f : ℕ → H,
          Tendsto (fun i ↦ K * ‖L₁ (f i)‖ ^ 2 - ε * ‖L₂ (f i)‖ ^ 2) atTop atBot := by
  refine ⟨fun h K ε hK hε ↦ exists_seq_tendsto_atBot_of_not_range_adjoint_le h hK hε,
    fun hblow hle ↦ ?_⟩
  obtain ⟨c, hc, hmaj⟩ :=
    (ContinuousLinearMap.range_le_iff_exists_adjoint_norm_le L₂.adjoint L₁.adjoint).mp hle
  simp only [ContinuousLinearMap.adjoint_adjoint] at hmaj
  obtain ⟨f, hf⟩ := hblow (show 0 < c ^ 2 + 1 by positivity) one_pos
  obtain ⟨N, hN⟩ := (tendsto_atBot.mp hf (-1)).exists_forall_of_atTop
  have hnonneg : 0 ≤ (c ^ 2 + 1) * ‖L₁ (f N)‖ ^ 2 - 1 * ‖L₂ (f N)‖ ^ 2 := by
    have h1 : ‖L₂ (f N)‖ ^ 2 ≤ (c * ‖L₁ (f N)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmaj (f N)) 2
    nlinarith [sq_nonneg ‖L₁ (f N)‖]
  linarith [hN N le_rfl]

end GebauerDichotomy

section GebauerWitnesses

/-- Concrete non-degenerate positive witness on `EuclideanSpace ℝ (Fin 2)`: the two orthogonal
coordinate projections `L₁, L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ` are both nonzero, satisfy
`¬ (range L₂.adjoint ≤ range L₁.adjoint)`, and admit a sequence driving
`K * ‖L₁ (f i)‖ ^ 2 - ε * ‖L₂ (f i)‖ ^ 2` to `-∞` for all `K, ε > 0`. -/
theorem exists_seq_tendsto_atBot_euclideanSpace_fin_two :
    ∃ L₁ L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      L₁ ≠ 0 ∧ L₂ ≠ 0 ∧
      ¬ (LinearMap.range (L₂.adjoint : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≤
          LinearMap.range (L₁.adjoint : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) ∧
      ∀ ⦃K ε : ℝ⦄, 0 < K → 0 < ε →
        ∃ f : ℕ → EuclideanSpace ℝ (Fin 2),
          Tendsto (fun i ↦ K * ‖L₁ (f i)‖ ^ 2 - ε * ‖L₂ (f i)‖ ^ 2) atTop atBot := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e₀
  let L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e₁
  have hL₁ : L₁ ≠ 0 := by
    intro h0
    have := DFunLike.congr_fun h0 e₀
    simp [L₁, e₀] at this
  have hL₂ : L₂ ≠ 0 := by
    intro h0
    have := DFunLike.congr_fun h0 e₁
    simp [L₂, e₁] at this
  have hnot : ¬ (LinearMap.range (L₂.adjoint : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≤
      LinearMap.range (L₁.adjoint : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) := by
    intro hle
    obtain ⟨c, -, hmaj⟩ :=
      (ContinuousLinearMap.range_le_iff_exists_adjoint_norm_le L₂.adjoint L₁.adjoint).mp hle
    simp only [ContinuousLinearMap.adjoint_adjoint] at hmaj
    have he₁ := hmaj e₁
    have h1 : ‖L₂ e₁‖ = 1 := by simp [L₂, e₁]
    have h0 : ‖L₁ e₁‖ = 0 := by simp [L₁, e₀, e₁, EuclideanSpace.inner_single_right]
    rw [h1, h0, mul_zero] at he₁
    linarith
  exact ⟨L₁, L₂, hL₁, hL₂, hnot,
    fun K ε hK hε ↦ exists_seq_tendsto_atBot_of_not_range_adjoint_le hnot hK hε⟩

/-- Concrete non-degenerate negative witness on `EuclideanSpace ℝ (Fin 2)`: taking both `L₁` and
`L₂` to be the identity operator gives `range L₂.adjoint ≤ range L₁.adjoint`, and for `K = ε = 1`
no sequence can drive `‖L₁ (f i)‖ ^ 2 - ‖L₂ (f i)‖ ^ 2` to `-∞`. -/
theorem exists_not_tendsto_atBot_euclideanSpace_fin_two :
    ∃ L₁ L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      L₁ ≠ 0 ∧ L₂ ≠ 0 ∧
      LinearMap.range (L₂.adjoint :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≤
        LinearMap.range (L₁.adjoint :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
      ¬ ∃ f : ℕ → EuclideanSpace ℝ (Fin 2),
          Tendsto (fun i ↦ (1 : ℝ) * ‖L₁ (f i)‖ ^ 2 - (1 : ℝ) * ‖L₂ (f i)‖ ^ 2) atTop atBot := by
  let I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hI : I ≠ 0 := fun h0 ↦ by
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (DFunLike.congr_fun h0 (EuclideanSpace.single 0 1))
    simp [I] at hcoord
  refine ⟨I, I, hI, hI, le_rfl, ?_⟩
  rintro ⟨f, hf⟩
  simp only [I, ContinuousLinearMap.id_apply, one_mul, sub_self] at hf
  obtain ⟨N, hN⟩ := (tendsto_atBot.mp hf (-1)).exists_forall_of_atTop
  linarith [hN N le_rfl]

end GebauerWitnesses

/-! ### Weak-gradient harmonicity, Weyl regularity & punctured-domain connectedness -/

section WeakGradientHarmonic

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- If `w ∈ W^{1,2}(U)` has weak gradient orthogonal in `L²(U)` to the gradient of every test
function `φ ∈ 𝓓(U, ℝ)`, then `W1p.value w` is weakly harmonic on `U`. -/
theorem weaklyHarmonicOn_value_of_forall_inner_gradient_eq_zero
    {U : Opens X} {w : W1p volume U 2}
    (hw : ∀ φ : 𝓓(U, ℝ), ∫ x in (U : Set X), ⟪W1p.gradient w x, ∇ (φ : X → ℝ) x⟫_ℝ = 0) :
    WeaklyHarmonicOn volume U (W1p.value w) := by
  rw [weaklyHarmonicOn_iff]
  refine ⟨(W1p.hasWeakFDerivOn w).locallyIntegrableOn, fun φ ↦ ?_⟩
  rw [(W1p.hasWeakFDerivOn w).integral_laplacian_smul_eq_neg_integral_inner φ]
  have heq : ∫ x, ⟪∇ (φ : X → ℝ) x, W1p.gradient w x⟫_ℝ =
      ∫ x in (U : Set X), ⟪W1p.gradient w x, ∇ (φ : X → ℝ) x⟫_ℝ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ by
      have hxφ : x ∉ tsupport (φ : X → ℝ) := fun h ↦ hxU (φ.tsupport_subset h)
      rw [gradient, fderiv_of_notMem_tsupport ℝ hxφ, map_zero, inner_zero_left]]
    exact setIntegral_congr_fun U.isOpen.measurableSet fun x _ ↦ real_inner_comm _ _
  rw [heq, hw φ, neg_zero]

/-- **Weak-Gradient Interior Unique Continuation.** If `U` is a preconnected open set in a
finite-dimensional real inner product space `X`, `w ∈ W^{1,2}(U)` satisfies
`∫_U ⟪∇w, ∇φ⟫ = 0` for all `φ ∈ 𝓓(U, ℝ)`, and `W1p.value w` vanishes almost everywhere on a
nonempty open subset `V ⊆ U`, then `W1p.value w` vanishes almost everywhere on all of `U`. -/
theorem value_ae_eq_zero_of_inner_gradient_eq_zero_of_open_subset
    {U : Opens X} (hconn : IsPreconnected (U : Set X)) {w : W1p volume U 2}
    (hw : ∀ φ : 𝓓(U, ℝ), ∫ x in (U : Set X), ⟪W1p.gradient w x, ∇ (φ : X → ℝ) x⟫_ℝ = 0)
    {V : Set X} (hV : IsOpen V) (hne : V.Nonempty) (hVU : V ⊆ (U : Set X))
    (hV0 : W1p.value w =ᵐ[volume.restrict V] 0) :
    W1p.value w =ᵐ[volume.restrict (U : Set X)] 0 := by
  obtain ⟨v, hv_harm, hwv⟩ :=
    (weaklyHarmonicOn_value_of_forall_inner_gradient_eq_zero hw).exists_harmonicOnNhd_ae_eq
  have hvV_ae : v =ᵐ[volume.restrict V] (0 : X → ℝ) :=
    Filter.EventuallyEq.trans
      (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hVU hwv)) hV0
  have hvV_eq : EqOn v 0 V :=
    Measure.eqOn_open_of_ae_eq hvV_ae hV (hv_harm.contDiffOn.continuousOn.mono hVU)
      continuousOn_const
  obtain ⟨x₀, hx₀⟩ := hne
  have hvU_eq : EqOn v 0 (U : Set X) :=
    hv_harm.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn (hVU hx₀)
      (eventually_of_mem (hV.mem_nhds hx₀) fun _ hy ↦ hvV_eq hy)
  filter_upwards [hwv, ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
  exact hx.trans (hvU_eq hxU)

end WeakGradientHarmonic

section PuncturedConnectedness

/-- Clopen-gluing helper: if `U` is preconnected, `P ⊆ U` is open, `K ⊆ P` is closed, and `P \ K`
is preconnected, then `U \ K` is preconnected. -/
private theorem isPreconnected_sdiff_of_isOpen_of_isClosed {α : Type*} [TopologicalSpace α]
    {U P K : Set α} (hU : IsPreconnected U) (hP : IsOpen P) (hK : IsClosed K)
    (hPU : P ⊆ U) (hKP : K ⊆ P) (hPK_conn : IsPreconnected (P \ K)) :
    IsPreconnected (U \ K) := by
  have aux : ∀ {O₁ O₂ : Set α}, IsOpen O₁ → IsOpen O₂ → U \ K ⊆ O₁ ∪ O₂ →
      ((U \ K) ∩ O₁).Nonempty → ((U \ K) ∩ O₂).Nonempty → P \ K ⊆ O₁ →
      ((U \ K) ∩ (O₁ ∩ O₂)).Nonempty := by
    intro O₁ O₂ hO₁ hO₂ hcov hne₁ hne₂ hPK₁
    have hUcov : U ⊆ (O₁ ∪ P) ∪ (O₂ \ K) := fun x hxU ↦ by
      by_cases hxK : x ∈ K
      · exact Or.inl (Or.inr (hKP hxK))
      · exact (hcov ⟨hxU, hxK⟩).imp Or.inl fun hx₂ ↦ ⟨hx₂, hxK⟩
    obtain ⟨x₁, hx₁⟩ := hne₁
    obtain ⟨x₂, hx₂⟩ := hne₂
    obtain ⟨y, hyU, hyW₁, hyW₂⟩ := hU (O₁ ∪ P) (O₂ \ K) (hO₁.union hP) (hO₂.sdiff hK) hUcov
      ⟨x₁, hx₁.1.1, Or.inl hx₁.2⟩ ⟨x₂, hx₂.1.1, hx₂.2, hx₂.1.2⟩
    exact ⟨y, ⟨hyU, hyW₂.2⟩, hyW₁.elim id fun hyP ↦ hPK₁ ⟨hyP, hyW₂.2⟩, hyW₂.1⟩
  intro O₁ O₂ hO₁ hO₂ hcov hne₁ hne₂
  have hPK_sub : P \ K ⊆ O₁ ∪ O₂ := (sdiff_le_sdiff_right hPU).trans hcov
  by_cases hA₁ : ((P \ K) ∩ O₁).Nonempty
  · by_cases hA₂ : ((P \ K) ∩ O₂).Nonempty
    · exact (hPK_conn O₁ O₂ hO₁ hO₂ hPK_sub hA₁ hA₂).mono
        (inter_subset_inter_left _ (sdiff_le_sdiff_right hPU))
    · rw [not_nonempty_iff_eq_empty] at hA₂
      exact aux hO₁ hO₂ hcov hne₁ hne₂ fun x hx ↦
        (hPK_sub hx).resolve_right fun hx₂ ↦ eq_empty_iff_forall_notMem.mp hA₂ x ⟨hx, hx₂⟩
  · rw [not_nonempty_iff_eq_empty] at hA₁
    obtain ⟨y, hyUK, hy₂, hy₁⟩ := aux hO₂ hO₁ (union_comm O₁ O₂ ▸ hcov) hne₂ hne₁ fun x hx ↦
      (hPK_sub hx).resolve_left fun hx₁ ↦ eq_empty_iff_forall_notMem.mp hA₁ x ⟨hx, hx₁⟩
    exact ⟨y, hyUK, hy₁, hy₂⟩

private theorem one_lt_rank_withLp_of_nontrivial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    1 < Module.rank ℝ (WithLp 2 (ℝ × E)) := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let v₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, 0)
  let v₁ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (0, e)
  have hli : LinearIndependent ℝ ![v₀, v₁] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hfst : a = 0 := by simpa [v₀, v₁] using congrArg WithLp.fst hab
    subst hfst
    have hsnd : b • e = 0 := by simpa [v₀, v₁] using congrArg WithLp.snd hab
    exact ⟨rfl, (smul_eq_zero.mp hsnd).resolve_right he⟩
  have h2 : (2 : Cardinal) ≤ Module.rank ℝ (WithLp 2 (ℝ × E)) := by
    simpa using hli.cardinal_lift_le_rank
  have h12 : (1 : Cardinal) < 2 := by norm_num
  exact h12.trans_le h2

/-- **Punctured-Domain Preconnectedness in Dimension at Least `2`.** In `WithLp 2 (ℝ × E)` with
`[Nontrivial E]`, if `U` is preconnected, `0 < r`, and `closedBall x₀ (2 * r) ⊆ U`, then
`U \ closedBall x₀ r` remains preconnected. -/
theorem isPreconnected_diff_closedBall_withLp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {U : Set (WithLp 2 (ℝ × E))} (hU : IsPreconnected U)
    {x₀ : WithLp 2 (ℝ × E)} {r : ℝ} (hr : 0 < r)
    (hball : closedBall x₀ (2 * r) ⊆ U) :
    IsPreconnected (U \ closedBall x₀ r) := by
  let X := WithLp 2 (ℝ × E)
  have hIoo : IsConnected (Ioo r (2 * r)) :=
    ⟨⟨3 * r / 2, by constructor <;> linarith⟩, isPreconnected_Ioo⟩
  have hSph : IsConnected (sphere (0 : X) 1) :=
    isConnected_sphere one_lt_rank_withLp_of_nontrivial 0 zero_le_one
  let f : ℝ × X → X := fun p ↦ x₀ + p.1 • p.2
  have hf_cont : Continuous f := continuous_const.add (continuous_fst.smul continuous_snd)
  have himg : f '' (Ioo r (2 * r) ×ˢ sphere (0 : X) 1) =
      ball x₀ (2 * r) \ closedBall x₀ r := by
    ext y
    constructor
    · rintro ⟨⟨t, u⟩, ⟨⟨ht₁, ht₂⟩, hu⟩, rfl⟩
      have hdist : dist (x₀ + t • u) x₀ = t := by
        rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr.trans ht₁),
          mem_sphere_zero_iff_norm.mp hu, mul_one]
      change x₀ + t • u ∈ ball x₀ (2 * r) \ closedBall x₀ r
      rw [Set.mem_sdiff, mem_ball, mem_closedBall, hdist, not_le]
      exact ⟨ht₂, ht₁⟩
    · rintro ⟨hy_ball, hy_not_cb⟩
      rw [mem_ball, dist_eq_norm] at hy_ball
      rw [mem_closedBall, dist_eq_norm, not_le] at hy_not_cb
      set t := ‖y - x₀‖
      have ht_pos : 0 < t := hr.trans hy_not_cb
      refine ⟨(t, t⁻¹ • (y - x₀)), ⟨⟨hy_not_cb, hy_ball⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr ht_pos), inv_mul_cancel₀ ht_pos.ne']
      · simp [f, smul_smul, mul_inv_cancel₀ ht_pos.ne']
  have hAnn : IsConnected (ball x₀ (2 * r) \ closedBall x₀ r) :=
    himg ▸ (hIoo.prod hSph).image f hf_cont.continuousOn
  exact isPreconnected_sdiff_of_isOpen_of_isClosed (P := ball x₀ (2 * r))
    hU isOpen_ball isClosed_closedBall
    (ball_subset_closedBall.trans hball) (closedBall_subset_ball (by linarith)) hAnn.isPreconnected

end PuncturedConnectedness

/-! ### Lipschitz boundary geometry: regular open interior, null frontier & patch isolation -/

section LipschitzDomainGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every Lipschitz domain `P ⊆ WithLp 2 (ℝ × E)` is regular open: `interior (closure P) = P`. -/
theorem interior_closure_eq_of_isLipschitzDomainWith
    {P : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0} (hP : P.IsLipschitzDomainWith L) :
    interior (closure P) = P := by
  obtain ⟨hP_open, hP_front⟩ := (Set.isLipschitzDomainWith_iff P L).mp hP
  refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal subset_closure hP_open)
  have hx_cl : x ∈ P ∪ frontier P := by
    rw [← closure_eq_self_union_frontier]
    exact interior_subset hx
  rcases hx_cl with hxP | hxF
  · exact hxP
  obtain ⟨e, φ, a, b, hex, hchart⟩ := (Set.isLipschitzDomainAtWith_iff P L x).mp (hP_front x hxF)
  obtain ⟨ha, hb, hφ0, -, -⟩ := (Set.isLipschitzChartWith_iff P L e φ a b).mp hchart
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  set t := min (a / 2) (δ / 2)
  have ht : 0 < t := lt_min (half_pos ha) (half_pos hδ)
  let z : WithLp 2 (ℝ × E) := WithLp.toLp 2 (-t, 0)
  have hy_clos : e.symm z ∈ closure P := by
    apply hball
    have hx_symm : x = e.symm 0 := by rw [← hex, e.symm_apply_apply]
    rw [mem_ball, hx_symm, e.symm.isometry.dist_eq, dist_zero_right]
    have hsq := WithLp.prod_norm_sq_eq_of_L2 z
    simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, norm_neg, Real.norm_eq_abs, abs_of_pos ht,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
    have hnorm : ‖z‖ = t := by nlinarith [norm_nonneg z]
    exact hnorm ▸ (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hz_cyl : z ∈ normalCylinder a b := by
    rw [mem_normalCylinder]
    simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero]
    have hta : t < a := (min_le_left _ _).trans_lt (half_lt_self ha)
    exact ⟨by linarith, by linarith, hb⟩
  have hz_img : z ∈ e '' closure P ∩ normalCylinder a b :=
    ⟨⟨e.symm z, hy_clos, e.apply_symm_apply z⟩, hz_cyl⟩
  rw [hchart.toIsLipschitzChart.image_closure_inter_normalCylinder] at hz_img
  have hle : φ z.snd ≤ z.fst := hz_img.1
  simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, hφ0] at hle
  linarith

/-- Connectedness of the strict sub-graph region in a shortened Lipschitz chart cylinder. -/
private theorem isConnected_lower_normalCylinder
    (e₁ : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {φ₁ : E → ℝ} {L₁ : ℝ≥0} {a' b' : ℝ}
    (ha' : 0 < a') (hb' : 0 < b') (hφ₁0 : φ₁ 0 = 0) (hLip₁ : LipschitzWith L₁ φ₁)
    (hLb' : (L₁ : ℝ) * b' < a') :
    IsConnected {x ∈ e₁ ⁻¹' normalCylinder a' b' | (e₁ x).fst < φ₁ (e₁ x).snd} := by
  have hφ_bound : ∀ y : E, ‖y‖ < b' → -a' < φ₁ y ∧ φ₁ y < a' := fun y hy ↦ by
    have hdist : |φ₁ y| ≤ (L₁ : ℝ) * ‖y‖ := by
      simpa [Real.dist_eq, hφ₁0] using hLip₁.dist_le_mul y 0
    refine abs_lt.mp (hdist.trans_lt ?_)
    rcases eq_or_lt_of_le (NNReal.coe_nonneg L₁) with hL0 | hL0
    · rw [← hL0, zero_mul]; exact ha'
    · exact (mul_lt_mul_of_pos_left hy hL0).trans hLb'
  let g : ℝ × E → WithLp 2 (ℝ × E) :=
    fun p ↦ e₁.symm (WithLp.toLp 2 ((1 - p.1) * (-a') + p.1 * φ₁ p.2, p.2))
  have hg_cont : Continuous g :=
    e₁.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 ℝ E).comp
      ((((continuous_const.sub continuous_fst).mul continuous_const).add
        (continuous_fst.mul (hLip₁.continuous.comp continuous_snd))).prodMk continuous_snd))
  have hdom : IsConnected (Ioo (0 : ℝ) 1 ×ˢ ball (0 : E) b') :=
    IsConnected.prod ⟨⟨1 / 2, by norm_num⟩, isPreconnected_Ioo⟩ (isConnected_ball hb')
  have himg : g '' (Ioo (0 : ℝ) 1 ×ˢ ball (0 : E) b') =
      {x ∈ e₁ ⁻¹' normalCylinder a' b' | (e₁ x).fst < φ₁ (e₁ x).snd} := by
    ext x
    constructor
    · rintro ⟨⟨t, y⟩, ⟨⟨ht0, ht1⟩, hy⟩, rfl⟩
      rw [mem_ball_zero_iff] at hy
      obtain ⟨hφ_lo, hφ_hi⟩ := hφ_bound y hy
      refine ⟨?_, ?_⟩
      · simp only [g, mem_preimage, e₁.apply_symm_apply, mem_normalCylinder,
          WithLp.toLp_fst, WithLp.toLp_snd]
        exact ⟨by nlinarith, by nlinarith, hy⟩
      · simp only [g, e₁.apply_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]
        nlinarith
    · rintro ⟨hxC₁, hxfst⟩
      have hx' := mem_normalCylinder.mp hxC₁
      obtain ⟨hφ_lo, -⟩ := hφ_bound (e₁ x).snd hx'.2.2
      have hden : 0 < φ₁ (e₁ x).snd + a' := by linarith
      refine ⟨(((e₁ x).fst + a') / (φ₁ (e₁ x).snd + a'), (e₁ x).snd),
        ⟨⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩,
          mem_ball_zero_iff.mpr hx'.2.2⟩, ?_⟩
      have hcalc : (1 - ((e₁ x).fst + a') / (φ₁ (e₁ x).snd + a')) * (-a') +
          ((e₁ x).fst + a') / (φ₁ (e₁ x).snd + a') * φ₁ (e₁ x).snd = (e₁ x).fst := by
        field_simp [hden.ne']
        ring
      apply e₁.injective
      rw [e₁.apply_symm_apply]
      exact (WithLp.ext_iff 2).mpr (Prod.ext hcalc rfl)
  exact himg ▸ hdom.image g hg_cont.continuousOn

/-- If `Ω` and `P₁ ≤ Ω` are Lipschitz domains in `WithLp 2 (ℝ × E)` and `x₀ ∈ frontier Ω` lies in
an open set `W` satisfying `W ∩ frontier Ω ⊆ frontier P₁`, then there exists an open neighborhood
`C₁ ⊆ W` of `x₀` such that `C₁ ∩ Ω ⊆ P₁` and `(C₁ \ closure Ω).Nonempty`. -/
theorem exists_open_nhd_inter_subset_of_frontier_patch
    {Ω P₁ : Opens (WithLp 2 (ℝ × E))} (hP₁Ω : P₁ ≤ Ω) {L L₁ : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hP₁ : (P₁ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L₁)
    {x₀ : WithLp 2 (ℝ × E)} (hx₀ : x₀ ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))))
    {W : Set (WithLp 2 (ℝ × E))} (hW : IsOpen W) (hx₀W : x₀ ∈ W)
    (hWF : W ∩ frontier (Ω : Set (WithLp 2 (ℝ × E))) ⊆
      frontier (P₁ : Set (WithLp 2 (ℝ × E)))) :
    ∃ C₁ : Set (WithLp 2 (ℝ × E)),
      IsOpen C₁ ∧ x₀ ∈ C₁ ∧ C₁ ⊆ W ∧
      C₁ ∩ (Ω : Set (WithLp 2 (ℝ × E))) ⊆ (P₁ : Set (WithLp 2 (ℝ × E))) ∧
      (C₁ \ closure (Ω : Set (WithLp 2 (ℝ × E)))).Nonempty := by
  obtain ⟨-, hP₁_front⟩ :=
    (Set.isLipschitzDomainWith_iff (P₁ : Set (WithLp 2 (ℝ × E))) L₁).mp hP₁
  obtain ⟨e₁, φ₁, a₁, b₁, he₁, hc₀⟩ :=
    (Set.isLipschitzDomainAtWith_iff (P₁ : Set (WithLp 2 (ℝ × E))) L₁ x₀).mp
      (hP₁_front x₀ (hWF ⟨hx₀W, hx₀⟩))
  obtain ⟨ha₁, hb₁, hφ₁0, hLip₁, -⟩ :=
    (Set.isLipschitzChartWith_iff (P₁ : Set (WithLp 2 (ℝ × E))) L₁ e₁ φ₁ a₁ b₁).mp hc₀
  obtain ⟨δ, hδ, hballW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hx₀W)
  set a' := min a₁ (δ / 2)
  have ha' : 0 < a' := lt_min ha₁ (half_pos hδ)
  have hLpos : (0 : ℝ) < 2 * (L₁ : ℝ) + 1 := by positivity
  set b' := min (min b₁ (δ / 2)) (a' / (2 * (L₁ : ℝ) + 1))
  have hb' : 0 < b' := lt_min (lt_min hb₁ (half_pos hδ)) (div_pos ha' hLpos)
  have hc : (P₁ : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L₁ e₁ φ₁ a' b' :=
    hc₀.mono_radii ha' hb' (min_le_left _ _) ((min_le_left _ _).trans (min_le_left _ _))
  have hLb' : (L₁ : ℝ) * b' < a' := by
    calc (L₁ : ℝ) * b' ≤ (L₁ : ℝ) * (a' / (2 * (L₁ : ℝ) + 1)) := by
          gcongr; exact min_le_right _ _
      _ < a' := by
          rw [mul_div_assoc', div_lt_iff₀ hLpos]
          nlinarith [(NNReal.coe_nonneg L₁ : (0 : ℝ) ≤ L₁)]
  let C₁ : Set (WithLp 2 (ℝ × E)) := e₁ ⁻¹' normalCylinder a' b'
  have hC₁_open : IsOpen C₁ := (isOpen_normalCylinder a' b').preimage e₁.continuous
  have hx₀C₁ : x₀ ∈ C₁ := by simpa [C₁, he₁] using zero_mem_normalCylinder (E := E) ha' hb'
  have hC₁W : C₁ ⊆ W := fun x hx ↦ by
    apply hballW
    rw [mem_ball, ← e₁.isometry.dist_eq, he₁, dist_zero_right]
    have hx' := mem_normalCylinder.mp hx
    have hf : ‖(e₁ x).fst‖ < a' := (Real.norm_eq_abs _).trans_lt (abs_lt.mpr ⟨hx'.1, hx'.2.1⟩)
    have htri : ‖e₁ x‖ ≤ ‖(e₁ x).fst‖ + ‖(e₁ x).snd‖ := by
      have hsq := WithLp.prod_norm_sq_eq_of_L2 (e₁ x)
      nlinarith [norm_nonneg (e₁ x), norm_nonneg (e₁ x).fst, norm_nonneg (e₁ x).snd]
    calc ‖e₁ x‖ ≤ ‖(e₁ x).fst‖ + ‖(e₁ x).snd‖ := htri
      _ < a' + b' := add_lt_add hf hx'.2.2
      _ ≤ δ / 2 + δ / 2 := add_le_add (min_le_right _ _)
          ((min_le_left _ _).trans (min_le_right _ _))
      _ = δ := add_halves δ
  let C₁neg : Set (WithLp 2 (ℝ × E)) := {x ∈ C₁ | (e₁ x).fst < φ₁ (e₁ x).snd}
  have hC₁neg_conn : IsConnected C₁neg :=
    isConnected_lower_normalCylinder e₁ ha' hb' hφ₁0 hLip₁ hLb'
  have hC₁neg_not_closP₁ : ∀ x ∈ C₁neg, x ∉ closure (P₁ : Set (WithLp 2 (ℝ × E))) := by
    intro x ⟨hxC₁, hxfst⟩ hxclos
    have hz : e₁ x ∈ e₁ '' closure (P₁ : Set _) ∩ normalCylinder a' b' :=
      ⟨⟨x, hxclos, rfl⟩, hxC₁⟩
    rw [hc.toIsLipschitzChart.image_closure_inter_normalCylinder] at hz
    exact not_le_of_gt hxfst hz.1
  have hC₁neg_diff_ne : (C₁neg \ closure (Ω : Set (WithLp 2 (ℝ × E)))).Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h_empty
    have hC₁_sub : C₁ ⊆ closure (Ω : Set (WithLp 2 (ℝ × E))) := fun x hxC₁ ↦ by
      rcases lt_or_ge (e₁ x).fst (φ₁ (e₁ x).snd) with hlt | hge
      · exact h_empty ⟨hxC₁, hlt⟩
      · have hz : e₁ x ∈ {w : WithLp 2 (ℝ × E) | φ₁ w.snd ≤ w.fst} ∩ normalCylinder a' b' :=
          ⟨hge, hxC₁⟩
        rw [← hc.toIsLipschitzChart.image_closure_inter_normalCylinder] at hz
        obtain ⟨y, hy, hye⟩ := hz.1
        exact e₁.injective hye ▸ closure_mono (SetLike.coe_subset_coe.mpr hP₁Ω) hy
    have hx₀_int : x₀ ∈ interior (closure (Ω : Set (WithLp 2 (ℝ × E)))) :=
      interior_maximal hC₁_sub hC₁_open hx₀C₁
    rw [interior_closure_eq_of_isLipschitzDomainWith hΩ] at hx₀_int
    exact (Ω.isOpen.frontier_eq ▸ hx₀).2 hx₀_int
  have hC₁neg_disj_Ω : ∀ x ∈ C₁neg, x ∉ (Ω : Set (WithLp 2 (ℝ × E))) := by
    intro y₁ hy₁ hy₁Ω
    obtain ⟨y₂, hy₂, hy₂_not_clos⟩ := hC₁neg_diff_ne
    by_cases hcov : C₁neg ⊆ (Ω : Set _) ∪ (closure (Ω : Set _))ᶜ
    · obtain ⟨z, -, hzΩ, hz_not_clos⟩ := hC₁neg_conn.isPreconnected _ _
        Ω.isOpen isClosed_closure.isOpen_compl hcov ⟨y₁, hy₁, hy₁Ω⟩ ⟨y₂, hy₂, hy₂_not_clos⟩
      exact hz_not_clos (subset_closure hzΩ)
    · obtain ⟨z, hzC₁neg, hz_not⟩ := not_subset.mp hcov
      rw [mem_union, mem_compl_iff, not_or, not_not] at hz_not
      have hzF : z ∈ frontier (Ω : Set _) := Ω.isOpen.frontier_eq.symm ▸ ⟨hz_not.2, hz_not.1⟩
      exact hC₁neg_not_closP₁ z hzC₁neg
        (frontier_subset_closure (hWF ⟨hC₁W hzC₁neg.1, hzF⟩))
  refine ⟨C₁, hC₁_open, hx₀C₁, hC₁W, fun x ⟨hxC₁, hxΩ⟩ ↦ ?_,
    let ⟨y, hy⟩ := hC₁neg_diff_ne; ⟨y, hy.1.1, hy.2⟩⟩
  rw [hc.mem_iff hxC₁]
  by_contra! hle
  rcases hle.lt_or_eq with hlt | heq
  · exact hC₁neg_disj_Ω x ⟨hxC₁, hlt⟩ hxΩ
  · obtain ⟨ε₀, hε₀, hball_x⟩ :=
      Metric.mem_nhds_iff.mp ((hC₁_open.inter Ω.isOpen).mem_nhds ⟨hxC₁, hxΩ⟩)
    have hx' := mem_normalCylinder.mp hxC₁
    set t := min (ε₀ / 2) (((e₁ x).fst + a') / 2)
    have ht : 0 < t := lt_min (half_pos hε₀) (half_pos (by linarith [hx'.1]))
    let z : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((e₁ x).fst - t, (e₁ x).snd)
    have hx'_mem : e₁.symm z ∈ C₁ ∩ (Ω : Set _) := by
      apply hball_x
      rw [mem_ball, ← e₁.isometry.dist_eq, e₁.apply_symm_apply, dist_eq_norm]
      have hsq := WithLp.prod_norm_sq_eq_of_L2 (z - e₁ x)
      simp only [z, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        sub_sub_cancel_left, sub_self, norm_neg, Real.norm_eq_abs, abs_of_pos ht, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
      have hnorm : ‖z - e₁ x‖ = t := by nlinarith [norm_nonneg (z - e₁ x)]
      exact hnorm ▸ (min_le_left _ _).trans_lt (half_lt_self hε₀)
    refine hC₁neg_disj_Ω (e₁.symm z) ⟨hx'_mem.1, ?_⟩ hx'_mem.2
    simp only [z, e₁.apply_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    linarith

end LipschitzDomainGeometry

section LipschitzFrontierVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The frontier of a bounded Lipschitz domain `P ⊆ WithLp 2 (ℝ × E)` has zero ambient Lebesgue
volume. -/
theorem volume_frontier_eq_zero_of_isLipschitzDomainWith
    {P : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hP : P.IsLipschitzDomainWith L) (hb : Bornology.IsBounded P) :
    volume (frontier P) = 0 := by
  obtain ⟨t, e, φ, a, b, hcharts, hcover⟩ := hP.exists_finset_isLipschitzChartWith_cover hb
  have hcov' : frontier P ⊆ ⋃ x ∈ t, frontier P ∩ e x ⁻¹' normalCylinder (a x) (b x) :=
    fun y hy ↦ by
      obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (hcover hy)
      exact mem_iUnion₂.mpr ⟨x, hxt, hy, hyx⟩
  have hdim : Module.finrank ℝ E < Module.finrank ℝ (WithLp 2 (ℝ × E)) := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_self]
    omega
  refine measure_mono_null hcov' ((measure_biUnion_null_iff t.countable_toSet).mpr fun x hx ↦ ?_)
  set S := frontier P ∩ e x ⁻¹' normalCylinder (a x) (b x)
  have hc := (hcharts x hx).2.2
  have hsub_ball :
      normalGraphEmbedding (φ x) ⁻¹' normalCylinder (a x) (b x) ⊆ ball (0 : E) (b x) :=
    fun y hy ↦ by simpa [mem_ball_zero_iff] using (mem_normalCylinder.mp hy).2.2
  have hvol_le : volume (normalGraphEmbedding (φ x) ⁻¹' normalCylinder (a x) (b x)) < ⊤ :=
    (measure_mono hsub_ball).trans_lt measure_ball_lt_top
  have hHE_ne_top : μHE[Module.finrank ℝ E] S ≠ ⊤ :=
    (hc.euclideanHausdorffMeasure_frontier_inter_le.trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hvol_le)).ne
  have hHE_full : μHE[Module.finrank ℝ (WithLp 2 (ℝ × E))] S = 0 :=
    (Measure.euclideanHausdorffMeasure_zero_or_top hdim S).resolve_right hHE_ne_top
  exact Measure.absolutelyContinuous_isAddHaarMeasure volume
    μHE[Module.finrank ℝ (WithLp 2 (ℝ × E))] hHE_full

end LipschitzFrontierVolume

/-! ### Zero-Cauchy boundary continuation, interface propagation & ball-source contradiction -/

section ZeroCauchyAndPropagation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Zero-Cauchy Boundary Unique Continuation.** Let `Ω ⊆ WithLp 2 (ℝ × E)` be a bounded Lipschitz
domain, let `V ≤ Ω` be a preconnected open subset, and let `W` be an open neighborhood of
`x₀ ∈ frontier Ω` such that `W ∩ Ω ⊆ V`. Suppose `w ∈ W^{1,2}(Ω)` satisfies:
1. its boundary trace vanishes on `W ∩ frontier Ω` (`LpToLpRestrictCLM` to `W` is `0`);
2. `∫_Ω ⟪∇w, ∇φ⟫ = 0` for every whole-space test function `φ` supported in `W` (zero weak Neumann
   data on `W ∩ frontier Ω`);
3. `∫_V ⟪∇(w|_V), ∇φ⟫ = 0` for every interior test function `φ ∈ 𝓓(V, ℝ)`.
Then `W1p.value (W1p.restrictL hVΩ w)` vanishes almost everywhere on `V`. -/
theorem value_ae_eq_zero_of_zero_frontierTrace_patch
    {Ω V : Opens (WithLp 2 (ℝ × E))} (hVΩ : V ≤ Ω) {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hV_conn : IsPreconnected (V : Set (WithLp 2 (ℝ × E))))
    {x₀ : WithLp 2 (ℝ × E)} (hx₀ : x₀ ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))))
    {W : Set (WithLp 2 (ℝ × E))} (hW : IsOpen W) (hx₀W : x₀ ∈ W)
    (hWV : W ∩ (Ω : Set (WithLp 2 (ℝ × E))) ⊆ (V : Set (WithLp 2 (ℝ × E))))
    {w : W1p volume Ω 2}
    (htr : LpToLpRestrictCLM (WithLp 2 (ℝ × E)) ℝ ℝ _ 2 W
      (W1p.frontierTrace ENNReal.ofNat_ne_top hΩ hb w) = 0)
    (hNeu : ∀ φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      tsupport (φ : WithLp 2 (ℝ × E) → ℝ) ⊆ W →
        ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
          ⟪W1p.gradient w x, ∇ (φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ = 0)
    (hHarmV : ∀ φ : 𝓓(V, ℝ),
      ∫ x in (V : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.gradient (W1p.restrictL hVΩ w) x, ∇ (φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ = 0) :
    W1p.value (W1p.restrictL hVΩ w) =ᵐ[volume.restrict (V : Set (WithLp 2 (ℝ × E)))] 0 := by
  obtain ⟨R, hR, hcbW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hx₀W)
  set r := R / 2
  have hr : 0 < r := half_pos hR
  have hcb2W : closedBall x₀ (2 * r) ⊆ W := by rwa [show 2 * r = R by ring]
  obtain ⟨ψ, M, hψ, -, hψ_one, -, hψ_ts, hM, hψM_all, hgM_all⟩ :=
    (isCompact_closedBall x₀ r).exists_contDiff_cutoff_with_bounds isOpen_ball
      (closedBall_subset_ball (by linarith : r < 2 * r))
  have hψM : ∀ x ∈ Ω, |ψ x| ≤ M := fun x _ ↦ hψM_all x
  have hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M := fun x _ ↦ hgM_all x
  have hψW : tsupport ψ ⊆ W := hψ_ts.trans (ball_subset_closedBall.trans hcb2W)
  let u₀ : W1p volume Ω 2 := W1p.contDiffSMul ψ hψ hM hψM hgM w
  have hu₀ : u₀ ∈ w1p0Submodule volume Ω 2 := by
    rw [W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top hΩ hb]
    let σ := (μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (Ω : Set _))
    have htr_ae : W1p.frontierTrace ENNReal.ofNat_ne_top hΩ hb w =ᵐ[σ.restrict W] 0 :=
      (LpToLpRestrictCLM_coeFn ℝ W _).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp htr)
    refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    filter_upwards [W1p.frontierTrace_contDiffSMul_ae ENNReal.ofNat_ne_top hΩ hb hψ hM hψM hgM w,
      (ae_restrict_iff' hW.measurableSet).mp htr_ae] with x hx h0
    rw [hx, Pi.zero_apply]
    by_cases hxW : x ∈ W
    · rw [h0 hxW, Pi.zero_apply, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun hxs ↦ hxW (hψW hxs)), zero_mul]
  let B₁ : Opens (WithLp 2 (ℝ × E)) := ⟨ball x₀ r, isOpen_ball⟩
  let U₀ : W1p volume ⊤ 2 := (W1p0.extendByZeroL (p := 2) (le_top : Ω ≤ ⊤) ⟨u₀, hu₀⟩).1
  let w_ball : W1p volume B₁ 2 := W1p.restrictL (le_top : B₁ ≤ ⊤) U₀
  have hψ_on_B₁ : ∀ x ∈ (B₁ : Set (WithLp 2 (ℝ × E))), ψ x = 1 ∧ ∇ ψ x = 0 := fun x hx ↦ by
    have hev : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.mem_of_superset
        (mem_interior_iff_mem_nhds.mp (hψ_one (ball_subset_closedBall hx))) fun _ hy ↦ hy
    exact ⟨hev.eq_of_nhds, by rw [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]⟩
  have hval_top :=
    W1p.value_extendByZeroL_contDiffSMul_ae (le_top : Ω ≤ ⊤) hψ hM hψM hgM w hu₀
  have hgrad_top :=
    W1p.gradient_extendByZeroL_contDiffSMul_ae (le_top : Ω ≤ ⊤) hψ hM hψM hgM w hu₀
  simp only [Opens.coe_top, Measure.restrict_univ] at hval_top hgrad_top
  have hval_ball : W1p.value w_ball =ᵐ[volume.restrict (B₁ : Set _)]
      (Ω : Set _).indicator (W1p.value w) := by
    filter_upwards [W1p.value_restrictL_ae (le_top : B₁ ≤ ⊤) U₀,
      ae_restrict_of_ae hval_top, ae_restrict_mem B₁.isOpen.measurableSet] with x h1 h2 hxB
    rw [h1, h2]
    by_cases hxΩ : x ∈ (Ω : Set _)
    · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, (hψ_on_B₁ x hxB).1, one_mul]
    · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ]
  have hgrad_ball : W1p.gradient w_ball =ᵐ[volume.restrict (B₁ : Set _)]
      (Ω : Set _).indicator (W1p.gradient w) := by
    filter_upwards [W1p.gradient_restrictL_ae (le_top : B₁ ≤ ⊤) U₀,
      ae_restrict_of_ae hgrad_top, ae_restrict_mem B₁.isOpen.measurableSet] with x h1 h2 hxB
    rw [h1, h2]
    by_cases hxΩ : x ∈ (Ω : Set _)
    · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, (hψ_on_B₁ x hxB).1,
        (hψ_on_B₁ x hxB).2, one_smul, smul_zero, add_zero]
    · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ]
  have hHarm_ball : ∀ φ : 𝓓(B₁, ℝ),
      ∫ x in (B₁ : Set _), ⟪W1p.gradient w_ball x, ∇ (φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ = 0 := by
    intro φ
    let Φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) := TestFunction.monoCLM ℝ φ
    have hΦ_coe : (Φ : WithLp 2 (ℝ × E) → ℝ) = (φ : WithLp 2 (ℝ × E) → ℝ) := by
      rw [TestFunction.monoCLM_apply]; simp [le_top]
    have hΦW : tsupport (Φ : WithLp 2 (ℝ × E) → ℝ) ⊆ W :=
      hΦ_coe ▸ φ.tsupport_subset.trans
        (ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hcb2W))
    have h1 : ∫ x in (B₁ : Set _), ⟪W1p.gradient w_ball x, ∇ (φ : _ → ℝ) x⟫_ℝ =
        ∫ x in (B₁ : Set _),
          (Ω : Set _).indicator
            (fun x ↦ ⟪W1p.gradient w x, ∇ (Φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ball] with x hx
      rw [hx, hΦ_coe]
      by_cases hxΩ : x ∈ (Ω : Set _) <;> simp [hxΩ]
    have h2 : ∫ x in (B₁ : Set _),
          (Ω : Set _).indicator
            (fun x ↦ ⟪W1p.gradient w x, ∇ (Φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ) x =
        ∫ x, (Ω : Set _).indicator
          (fun x ↦ ⟪W1p.gradient w x, ∇ (Φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ) x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxB ↦ ?_
      have hxt : x ∉ tsupport (Φ : WithLp 2 (ℝ × E) → ℝ) :=
        fun ht ↦ hxB (φ.tsupport_subset (hΦ_coe ▸ ht))
      by_cases hxΩ : x ∈ (Ω : Set _)
      · rw [indicator_of_mem hxΩ, gradient, fderiv_of_notMem_tsupport ℝ hxt, map_zero,
          inner_zero_right]
      · rw [indicator_of_notMem hxΩ]
    rw [h1, h2, integral_indicator Ω.isOpen.measurableSet]
    exact hNeu Φ hΦW
  let O_ext : Set (WithLp 2 (ℝ × E)) := (B₁ : Set _) \ closure (Ω : Set _)
  have hO_ext_ne : O_ext.Nonempty := by
    by_contra h_emp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h_emp
    have hx₀_int : x₀ ∈ interior (closure (Ω : Set _)) :=
      interior_maximal h_emp isOpen_ball (mem_ball_self hr)
    rw [interior_closure_eq_of_isLipschitzDomainWith hΩ] at hx₀_int
    exact (Ω.isOpen.frontier_eq ▸ hx₀).2 hx₀_int
  have hO_ext_zero : W1p.value w_ball =ᵐ[volume.restrict O_ext] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hval_ball,
      ae_restrict_mem (isOpen_ball.sdiff isClosed_closure).measurableSet] with x hx hxO
    rw [hx, indicator_of_notMem (fun hxΩ ↦ hxO.2 (subset_closure hxΩ)), Pi.zero_apply]
  have hw_ball_zero : W1p.value w_ball =ᵐ[volume.restrict (B₁ : Set _)] 0 :=
    value_ae_eq_zero_of_inner_gradient_eq_zero_of_open_subset isPreconnected_ball hHarm_ball
      (isOpen_ball.sdiff isClosed_closure) hO_ext_ne sdiff_subset hO_ext_zero
  let O_in : Set (WithLp 2 (ℝ × E)) := (B₁ : Set _) ∩ (Ω : Set _)
  have hO_in_ne : O_in.Nonempty :=
    mem_closure_iff.mp (frontier_subset_closure hx₀) (B₁ : Set _) isOpen_ball (mem_ball_self hr)
  have hO_in_V : O_in ⊆ (V : Set _) := fun x ⟨hxB, hxΩ⟩ ↦
    hWV ⟨hcb2W ((closedBall_subset_closedBall (by linarith)) (ball_subset_closedBall hxB)), hxΩ⟩
  have hO_in_zero : W1p.value (W1p.restrictL hVΩ w) =ᵐ[volume.restrict O_in] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hO_in_V (W1p.value_restrictL_ae hVΩ w),
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hval_ball,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hw_ball_zero,
      ae_restrict_mem (isOpen_ball.inter Ω.isOpen).measurableSet] with x h1 h2 h3 hxO
    rw [h1, ← indicator_of_mem hxO.2 (W1p.value w), ← h2, h3]
  exact value_ae_eq_zero_of_inner_gradient_eq_zero_of_open_subset hV_conn hHarmV
    (isOpen_ball.inter Ω.isOpen) hO_in_ne hO_in_V hO_in_zero

/-- **Piecewise-Constant Interface Propagation.** Suppose `U₀, P₁ ≤ U₁` are disjoint open subsets
of `WithLp 2 (ℝ × E)` such that `U₀` is nonempty and regular open (`U₀ = interior (closure U₀)`),
`P₁` is a bounded Lipschitz domain, `U₁` is preconnected and covered by `closure U₀ ∪ closure P₁`,
and `V = P₁ \ K` is preconnected for a compact subset `K ⊆ P₁`. If `w ∈ W^{1,2}(U₁)` vanishes
almost everywhere on `U₀` and satisfies `∫_{U₁} γ ⟪∇w, ∇φ⟫ = 0` for every `φ ∈ 𝓓(U₁, ℝ)` with
`tsupport φ` disjoint from `K`, where `γ = γ₀ > 0` on `P₁`, then `w` vanishes almost everywhere on
`V`. -/
theorem value_ae_eq_zero_across_connected_interior
    {U₀ P₁ U₁ V : Opens (WithLp 2 (ℝ × E))}
    (hU₀ : U₀ ≤ U₁) (hP₁ : P₁ ≤ U₁) (hVP : V ≤ P₁)
    (hne : (U₀ : Set (WithLp 2 (ℝ × E))).Nonempty)
    (hDisj : Disjoint (U₀ : Set (WithLp 2 (ℝ × E))) (P₁ : Set (WithLp 2 (ℝ × E))))
    (hreg : (U₀ : Set (WithLp 2 (ℝ × E))) =
      interior (closure (U₀ : Set (WithLp 2 (ℝ × E)))))
    {L : ℝ≥0} (hlip : (P₁ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hbdd : Bornology.IsBounded (P₁ : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (U₁ : Set (WithLp 2 (ℝ × E))))
    (hcov : (U₁ : Set (WithLp 2 (ℝ × E))) ⊆
      closure (U₀ : Set (WithLp 2 (ℝ × E))) ∪ closure (P₁ : Set (WithLp 2 (ℝ × E))))
    (hVconn : IsPreconnected (V : Set (WithLp 2 (ℝ × E))))
    {K : Set (WithLp 2 (ℝ × E))} (hKcpt : IsCompact K)
    (hKP : K ⊆ (P₁ : Set (WithLp 2 (ℝ × E))))
    (hVeq : (V : Set (WithLp 2 (ℝ × E))) = (P₁ : Set (WithLp 2 (ℝ × E))) \ K)
    {w : W1p volume U₁ 2}
    (hw0 :
      W1p.value (W1p.restrictL hU₀ w) =ᵐ[volume.restrict (U₀ : Set (WithLp 2 (ℝ × E)))] 0)
    {γ : WithLp 2 (ℝ × E) → ℝ} {γ₀ : ℝ} (hpos : 0 < γ₀)
    (hcurr : ∀ x ∈ (P₁ : Set (WithLp 2 (ℝ × E))), γ x = γ₀)
    (hpde : ∀ φ : 𝓓(U₁, ℝ), Disjoint (tsupport (φ : WithLp 2 (ℝ × E) → ℝ)) K →
      ∫ x in (U₁ : Set (WithLp 2 (ℝ × E))),
        γ x * ⟪W1p.gradient w x, ∇ (φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ = 0) :
    W1p.value (W1p.restrictL (hVP.trans hP₁) w)
      =ᵐ[volume.restrict (V : Set (WithLp 2 (ℝ × E)))] 0 := by
  let U_K : Opens (WithLp 2 (ℝ × E)) :=
    ⟨(U₁ : Set (WithLp 2 (ℝ × E))) \ K, U₁.isOpen.sdiff hKcpt.isClosed⟩
  have hUK_le : U_K ≤ U₁ := sdiff_subset
  have hUK_conn : IsPreconnected (U_K : Set (WithLp 2 (ℝ × E))) :=
    isPreconnected_sdiff_of_isOpen_of_isClosed hconn P₁.isOpen hKcpt.isClosed
      (SetLike.coe_subset_coe.mpr hP₁) hKP (hVeq ▸ hVconn)
  have hval_prev : ∀ᵐ x ∂volume.restrict (U₀ : Set (WithLp 2 (ℝ × E))), W1p.value w x = 0 := by
    filter_upwards [W1p.value_restrictL_ae hU₀ w, hw0] with x h1 h2
    exact h1.symm.trans h2
  have hgrad_prev := W1p.gradient_ae_eq_zero_of_value_ae_eq_zero hU₀ hval_prev
  have hfront_null : volume (frontier (P₁ : Set (WithLp 2 (ℝ × E)))) = 0 :=
    volume_frontier_eq_zero_of_isLipschitzDomainWith hlip hbdd
  have hdecomp : ∀ x ∈ (U₁ : Set (WithLp 2 (ℝ × E))),
      x ∉ (P₁ : Set (WithLp 2 (ℝ × E))) →
      x ∉ frontier (P₁ : Set (WithLp 2 (ℝ × E))) →
      x ∈ (U₀ : Set (WithLp 2 (ℝ × E))) := by
    intro x hxU hxP hxF
    have hx_not_clos : x ∉ closure (P₁ : Set (WithLp 2 (ℝ × E))) := by
      rw [closure_eq_self_union_frontier]
      exact fun h ↦ h.elim hxP hxF
    have hsub : (U₁ : Set (WithLp 2 (ℝ × E))) \ closure (P₁ : Set (WithLp 2 (ℝ × E))) ⊆
        closure (U₀ : Set (WithLp 2 (ℝ × E))) :=
      fun y ⟨hyU, hyC⟩ ↦ (hcov hyU).resolve_right hyC
    exact hreg.symm ▸
      interior_maximal hsub (U₁.isOpen.sdiff isClosed_closure) ⟨hxU, hx_not_clos⟩
  have hHarm_UK : ∀ ψ : 𝓓(U_K, ℝ),
      ∫ x in (U_K : Set _),
        ⟪W1p.gradient (W1p.restrictL hUK_le w) x, ∇ (ψ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ = 0 := by
    intro ψ
    let φ : 𝓓(U₁, ℝ) := TestFunction.monoCLM ℝ ψ
    have hφ_coe : (φ : WithLp 2 (ℝ × E) → ℝ) = (ψ : WithLp 2 (ℝ × E) → ℝ) := by
      rw [TestFunction.monoCLM_apply]; simp [hUK_le]
    have hdisj : Disjoint (tsupport (φ : WithLp 2 (ℝ × E) → ℝ)) K := by
      rw [hφ_coe, Set.disjoint_left]
      exact fun x hx ↦ (ψ.tsupport_subset hx).2
    have hpde0 := hpde φ hdisj
    rw [hφ_coe] at hpde0
    have hae_unext : (fun x ↦ γ x * ⟪W1p.gradient w x, ∇ (ψ : _ → ℝ) x⟫_ℝ)
        =ᵐ[volume.restrict (U₁ : Set _)]
        fun x ↦ γ₀ * ⟪W1p.gradient w x, ∇ (ψ : _ → ℝ) x⟫_ℝ := by
      filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' U₀.isOpen.measurableSet).mp
          hgrad_prev),
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hfront_null),
        ae_restrict_mem U₁.isOpen.measurableSet] with x hxg hxf hxU
      by_cases hxP : x ∈ (P₁ : Set _)
      · rw [hcurr x hxP]
      · rw [hxg (hdecomp x hxU hxP hxf), inner_zero_left, mul_zero, mul_zero]
    rw [integral_congr_ae hae_unext, integral_const_mul, mul_eq_zero] at hpde0
    have hint0 : ∫ x in (U₁ : Set _), ⟪W1p.gradient w x, ∇ (ψ : _ → ℝ) x⟫_ℝ = 0 :=
      hpde0.resolve_left hpos.ne'
    have hdom_eq : ∫ x in (U_K : Set (WithLp 2 (ℝ × E))),
          ⟪W1p.gradient w x, ∇ (ψ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ =
        ∫ x in (U₁ : Set (WithLp 2 (ℝ × E))),
          ⟪W1p.gradient w x, ∇ (ψ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ := by
      have h1 : ∫ x in (U_K : Set (WithLp 2 (ℝ × E))),
            ⟪W1p.gradient w x, ∇ (ψ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ =
          ∫ x, ⟪W1p.gradient w x, ∇ (ψ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxUK ↦ by
          have hxt : x ∉ tsupport (ψ : WithLp 2 (ℝ × E) → ℝ) :=
            fun ht ↦ hxUK (ψ.tsupport_subset ht)
          rw [gradient, fderiv_of_notMem_tsupport ℝ hxt, map_zero, inner_zero_right]
      have h2 : ∫ x in (U₁ : Set (WithLp 2 (ℝ × E))),
            ⟪W1p.gradient w x, ∇ (ψ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ =
          ∫ x, ⟪W1p.gradient w x, ∇ (ψ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ by
          have hxt : x ∉ tsupport (ψ : WithLp 2 (ℝ × E) → ℝ) :=
            fun ht ↦ hxU (hUK_le (ψ.tsupport_subset ht))
          rw [gradient, fderiv_of_notMem_tsupport ℝ hxt, map_zero, inner_zero_right]
      exact h1.trans h2.symm
    refine (integral_congr_ae ?_).trans (hdom_eq.trans hint0)
    filter_upwards [W1p.gradient_restrictL_ae hUK_le w] with x hx
    rw [hx]
  have hU₀_UK : (U₀ : Set (WithLp 2 (ℝ × E))) ⊆ (U_K : Set (WithLp 2 (ℝ × E))) :=
    fun x hx ↦ ⟨hU₀ hx, fun hxK ↦ Set.disjoint_left.mp hDisj hx (hKP hxK)⟩
  have hU₀_zero_UK :
      W1p.value (W1p.restrictL hUK_le w) =ᵐ[volume.restrict (U₀ : Set (WithLp 2 (ℝ × E)))] 0 :=
    Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset hU₀_UK (W1p.value_restrictL_ae hUK_le w)) hval_prev
  have hUK_zero :
      W1p.value (W1p.restrictL hUK_le w) =ᵐ[volume.restrict (U_K : Set (WithLp 2 (ℝ × E)))] 0 :=
    value_ae_eq_zero_of_inner_gradient_eq_zero_of_open_subset hUK_conn hHarm_UK
      U₀.isOpen hne hU₀_UK hU₀_zero_UK
  have hV_UK : (V : Set (WithLp 2 (ℝ × E))) ⊆ (U_K : Set (WithLp 2 (ℝ × E))) :=
    hVeq ▸ sdiff_le_sdiff_right (SetLike.coe_subset_coe.mpr hP₁)
  filter_upwards [W1p.value_restrictL_ae (hVP.trans hP₁) w,
    ae_restrict_of_ae_restrict_of_subset hV_UK (W1p.value_restrictL_ae hUK_le w),
    ae_restrict_of_ae_restrict_of_subset hV_UK hUK_zero] with x h1 h2 h3
  exact h1.trans (h2.symm.trans h3)

end ZeroCauchyAndPropagation

section BallSourceContradiction

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Ball-Source Orthogonality Contradiction.** Let `P ⊆ X` be an open subset containing
`closedBall x₀ (2 * r)` with `r > 0`, let `γ₀ : ℝ`, and let `e₁ : X` be a nonzero vector. Then
there does not exist `w ∈ W^{1,2}(P)` vanishing almost everywhere on `P \ closedBall x₀ r` and
satisfying `γ₀ * ∫_P ⟪∇w, ∇φ⟫ = ∫_{ball x₀ r} ⟪e₁, ∇φ⟫` for all `φ ∈ 𝓓(P, ℝ)`. -/
theorem not_exists_ae_zero_outside_closedBall_and_inner_gradient_eq_ball
    {P : Opens X} {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hBP : closedBall x₀ (2 * r) ⊆ (P : Set X))
    (γ₀ : ℝ) {e₁ : X} (he₁ : e₁ ≠ 0) :
    ¬ ∃ w : W1p volume P 2,
      W1p.value w =ᵐ[volume.restrict ((P : Set X) \ closedBall x₀ r)] 0 ∧
      ∀ φ : 𝓓(P, ℝ),
        γ₀ * ∫ x in (P : Set X), ⟪W1p.gradient w x, ∇ (φ : X → ℝ) x⟫_ℝ =
          ∫ x in ball x₀ r, ⟪e₁, ∇ (φ : X → ℝ) x⟫_ℝ := by
  rintro ⟨w, hw_out, hpde⟩
  let K : Set X := closedBall x₀ r
  let B₂ : Opens X := ⟨ball x₀ (2 * r), isOpen_ball⟩
  have hB₂P : B₂ ≤ P := ball_subset_closedBall.trans hBP
  have hKB₂ : K ⊆ (B₂ : Set X) := closedBall_subset_ball (by linarith)
  let U_out : Opens X := ⟨(P : Set X) \ K, P.isOpen.sdiff isClosed_closedBall⟩
  have hgrad_out : ∀ᵐ x ∂volume.restrict (U_out : Set X), W1p.gradient w x = 0 :=
    W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (V := U_out) sdiff_subset hw_out
  let w₂ : W1p volume B₂ 2 := W1p.restrictL hB₂P w
  have hw₂_cpt : w₂ ∈ w1p0Submodule volume B₂ 2 := by
    refine W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top (isCompact_closedBall x₀ r)
      hKB₂ ?_
    filter_upwards [W1p.value_restrictL_ae hB₂P w,
      ae_restrict_of_ae ((ae_restrict_iff' U_out.isOpen.measurableSet).mp hw_out),
      ae_restrict_mem B₂.isOpen.measurableSet] with x h1 h2 hxB₂ hxK
    exact h1.trans (h2 ⟨hB₂P hxB₂, hxK⟩)
  have hint_w₂ : ∫ x in (B₂ : Set X), ⟪W1p.gradient w₂ x, e₁⟫_ℝ = 0 :=
    W1p0.setIntegral_inner_gradient_eq_zero isBounded_ball ⟨w₂, hw₂_cpt⟩ e₁
  obtain ⟨χ, -, hχ, -, hχ_one, hχ_cpt, hχ_ts, -, -, -⟩ :=
    (isCompact_closedBall x₀ r).exists_contDiff_cutoff_with_bounds isOpen_ball hKB₂
  let g : X → ℝ := fun x ↦ χ x * ⟪e₁, x - x₀⟫_ℝ
  let φ : 𝓓(P, ℝ) := ⟨g,
    hχ.mul ((innerSL ℝ e₁).contDiff.comp (contDiff_id.sub contDiff_const)),
    hχ_cpt.mul_right, tsupport_mul_subset_left.trans (hχ_ts.trans hB₂P)⟩
  have hgrad_φ_K : ∀ x ∈ K, ∇ (φ : X → ℝ) x = e₁ := fun x hxK ↦ by
    have hev_χ : χ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp (hχ_one hxK)) fun _ hy ↦ hy
    have hev_g : (φ : X → ℝ) =ᶠ[𝓝 x] fun y ↦ ⟪e₁, y - x₀⟫_ℝ :=
      hev_χ.mono fun y hy ↦ by change χ y * ⟪e₁, y - x₀⟫_ℝ = _; rw [hy, one_mul]
    have hfd : HasFDerivAt (fun y : X ↦ ⟪e₁, y - x₀⟫_ℝ) (innerSL ℝ e₁) x :=
      ((innerSL ℝ e₁).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀))
    have hgr := (hev_g.hasFDerivAt_iff.mpr hfd).hasGradientAt.gradient
    refine hgr.trans (ext_inner_right ℝ fun z ↦ ?_)
    rw [toDual_symm_apply, innerSL_apply_apply]
  have hlhs : ∫ x in (P : Set X), ⟪W1p.gradient w x, ∇ (φ : X → ℝ) x⟫_ℝ = 0 := by
    have h1 : ∫ x in (P : Set X), ⟪W1p.gradient w x, ∇ (φ : X → ℝ) x⟫_ℝ =
        ∫ x in K, ⟪W1p.gradient w x, e₁⟫_ℝ := by
      have hPK : (P : Set X) ∩ K = K := inter_eq_right.mpr (hKB₂.trans hB₂P)
      rw [← hPK, ← setIntegral_indicator isClosed_closedBall.measurableSet]
      refine setIntegral_congr_ae P.isOpen.measurableSet ?_
      filter_upwards [(ae_restrict_iff' U_out.isOpen.measurableSet).mp hgrad_out] with x hx hxP
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK, hgrad_φ_K x hxK]
      · rw [indicator_of_notMem hxK, hx ⟨hxP, hxK⟩, inner_zero_left]
    have h2 : ∫ x in (B₂ : Set X), ⟪W1p.gradient w₂ x, e₁⟫_ℝ =
        ∫ x in K, ⟪W1p.gradient w x, e₁⟫_ℝ := by
      have hB₂K : (B₂ : Set X) ∩ K = K := inter_eq_right.mpr hKB₂
      rw [← hB₂K, ← setIntegral_indicator isClosed_closedBall.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_restrictL_ae hB₂P w,
        ae_restrict_of_ae ((ae_restrict_iff' U_out.isOpen.measurableSet).mp hgrad_out),
        ae_restrict_mem B₂.isOpen.measurableSet] with x hgw hgo hxB₂
      rw [hgw]
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK]
      · rw [indicator_of_notMem hxK, hgo ⟨hB₂P hxB₂, hxK⟩, inner_zero_left]
    rw [h1, ← h2, hint_w₂]
  have hrhs : 0 < ∫ x in ball x₀ r, ⟪e₁, ∇ (φ : X → ℝ) x⟫_ℝ := by
    have heq : ∫ x in ball x₀ r, ⟪e₁, ∇ (φ : X → ℝ) x⟫_ℝ =
        volume.real (ball x₀ r) * ‖e₁‖ ^ 2 := by
      calc ∫ x in ball x₀ r, ⟪e₁, ∇ (φ : X → ℝ) x⟫_ℝ
          = ∫ _ in ball x₀ r, ‖e₁‖ ^ 2 :=
            setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
              rw [hgrad_φ_K x (ball_subset_closedBall hx), real_inner_self_eq_norm_sq]
        _ = volume.real (ball x₀ r) * ‖e₁‖ ^ 2 := by simp [smul_eq_mul]
    rw [heq]
    have hvol : 0 < volume.real (ball x₀ r) :=
      ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hr⟩).ne'
        measure_ball_lt_top.ne
    have hnorm : 0 < ‖e₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he₁)
    positivity
  have heq_pde := hpde φ
  rw [hlhs, mul_zero] at heq_pde
  linarith

end BallSourceContradiction

end PaperLib.ImpedanceTomography
