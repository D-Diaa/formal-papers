module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Strict Fréchet Differentiability of Nemytskii Composition Operators

This module establishes the Fréchet and strict Fréchet differentiability of Nemytskii
superposition operators $\Psi(p, u)(x) = \Phi(p, u(x), x)$ on $P \times C(K, E)$ for a compact
topological space $K$ and real normed spaces $P, E, F$.

## Main declarations

* `ODE.isOpen_forall_mem_continuousMap`: openness of $\{q \in P \times C(K, E) \mid
  \forall x \in K,\ (q_1, q_2(x)) \in U\}$ for open $U \subseteq P \times E$ and compact $K$.
* `ODE.nemytskiiDerivCLM`, `ODE.nemytskiiDerivCLM_apply`,
  `ODE.nemytskiiDerivCLM_apply_of_continuousOn`: the linearized Nemytskii operator
  $(\delta p, \delta u) \mapsto (x \mapsto D\Phi(p_0, u_0(x), x)(\delta p, \delta u(x)))$ in
  $\mathcal{L}(P \times C(K, E), C(K, F))$.
* `ODE.continuousAt_nemytskiiDerivCLM`: continuity of $(p, u) \mapsto D\Psi(p, u)$ in the
  operator norm topology on open sets where $D\Phi$ is jointly continuous.
* `ODE.hasFDerivAt_nemytskii`, `ODE.hasStrictFDerivAt_nemytskii`: Fréchet and strict Fréchet
  differentiability of any $\Psi : P \times C(K, E) \to C(K, F)$ agreeing with $\Phi$ on the
  open locus $W$.
* `ODE.nemytskiiMap`, `ODE.nemytskiiMap_apply`, `ODE.hasStrictFDerivAt_nemytskiiMap`: canonical
  Nemytskii operator constructed from a jointly continuous $\Phi$ on $U \times K$ and its strict
  Fréchet differentiability.
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace ODE

/-! ### Open Domain Locus in `P × C(K, E)` -/

section OpenDomain

/-- For a compact space `K` and an open subset `U ⊆ P × E`, the locus of pairs `(p, u)` in
`P × C(K, E)` whose graph `(p, u x)` remains inside `U` is open in `P × C(K, E)`. -/
theorem isOpen_forall_mem_continuousMap {K P E : Type*}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace P] [TopologicalSpace E]
    {U : Set (P × E)} (hU : IsOpen U) :
    IsOpen {q : P × C(K, E) | ∀ x : K, (q.1, q.2 x) ∈ U} := by
  have hpre :
      {q : P × C(K, E) | ∀ x : K, (q.1, q.2 x) ∈ U} =
        (fun q : P × C(K, E) ↦ ContinuousMap.prodMk (ContinuousMap.const K q.1) q.2) ⁻¹'
          {g : C(K, P × E) | Set.range g ⊆ U} := by
    ext q
    simp [Set.range_subset_iff]
  rw [hpre]
  exact (ContinuousMap.isOpen_setOfPred_range_subset hU).preimage
    ContinuousMap.continuous_prodMk_const

end OpenDomain

/-! ### Pointwise Linearization and Operator-Norm Continuity -/

section NormHelpers

private lemma norm_pair_apply_le {K P E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup P] [NormedAddCommGroup E] (δq : P × C(K, E)) (x : K) :
    ‖(δq.1, δq.2 x)‖ ≤ ‖δq‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le_max le_rfl (δq.2.norm_coe_le_norm x)

private lemma norm_pair_sub_le {K P E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup P] [NormedAddCommGroup E] (q₀ q : P × C(K, E)) (x : K) :
    ‖(q.1, q.2 x) - (q₀.1, q₀.2 x)‖ ≤ ‖q - q₀‖ := by
  simpa using norm_pair_apply_le (q - q₀) x

private lemma continuous_nemytskiiDeriv_of_continuousOn {K P E G : Type*}
    [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G]
    {U : Set (P × E)} {DΦ : P × E → K → G}
    (hDΦ : ContinuousOn (fun qx : (P × E) × K ↦ DΦ qx.1 qx.2) (U ×ˢ Set.univ))
    {p₀ : P} {u₀ : C(K, E)} (hp₀ : ∀ x : K, (p₀, u₀ x) ∈ U) :
    Continuous (fun x : K ↦ DΦ (p₀, u₀ x) x) :=
  hDΦ.comp_continuous ((continuous_const.prodMk u₀.continuous).prodMk continuous_id)
    fun x ↦ ⟨hp₀ x, Set.mem_univ x⟩

end NormHelpers

section Linearization

variable {K P E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma exists_norm_opNorm_bound (A : C(K, P × E →L[ℝ] F)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : K, ‖A x‖ ≤ C := by
  rcases isEmpty_or_nonempty K with hK | hK
  · exact ⟨0, le_rfl, fun x ↦ (hK.false x).elim⟩
  · obtain ⟨xₘ, _, hxₘ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_norm.comp A.continuous).continuousOn
    exact ⟨‖A xₘ‖, norm_nonneg _, fun x ↦ hxₘ (Set.mem_univ x)⟩

private def mkNemytskiiDerivCLM (A : C(K, P × E →L[ℝ] F)) :
    (P × C(K, E)) →L[ℝ] C(K, F) :=
  let L : (P × C(K, E)) →ₗ[ℝ] C(K, F) :=
    { toFun := fun δq ↦
        ⟨fun x ↦ A x (δq.1, δq.2 x),
          Continuous.clm_apply A.continuous (continuous_const.prodMk δq.2.continuous)⟩
      map_add' := fun δq₁ δq₂ ↦ by
        ext x
        exact (A x).map_add (δq₁.1, δq₁.2 x) (δq₂.1, δq₂.2 x)
      map_smul' := fun c δq ↦ by
        ext x
        exact (A x).map_smul c (δq.1, δq.2 x) }
  let hC := Classical.choose_spec (exists_norm_opNorm_bound A)
  LinearMap.mkContinuous L (Classical.choose (exists_norm_opNorm_bound A)) fun δq ↦ by
    rw [ContinuousMap.norm_le _ (mul_nonneg hC.1 (norm_nonneg δq))]
    intro x
    exact ((A x).le_opNorm (δq.1, δq.2 x)).trans
      (mul_le_mul (hC.2 x) (norm_pair_apply_le δq x) (norm_nonneg _) hC.1)

/-- The pointwise linearization of a Nemytskii operator at `(p₀, u₀)` as a continuous linear map
`(P × C(K, E)) →L[ℝ] C(K, F)`, sending `(δp, δu)` to `x ↦ DΦ (p₀, u₀ x) x (δp, δu x)` whenever
`x ↦ DΦ (p₀, u₀ x) x` is continuous (in particular whenever `DΦ` is jointly continuous on
`U ×ˢ Set.univ` and `∀ x, (p₀, u₀ x) ∈ U`), and defaulting to `0` otherwise. -/
def nemytskiiDerivCLM (DΦ : P × E → K → (P × E →L[ℝ] F)) (p₀ : P) (u₀ : C(K, E)) :
    (P × C(K, E)) →L[ℝ] C(K, F) := by
  classical
  exact if h : Continuous (fun x : K ↦ DΦ (p₀, u₀ x) x) then
    mkNemytskiiDerivCLM ⟨fun x ↦ DΦ (p₀, u₀ x) x, h⟩
  else 0

/-- Evaluation of `ODE.nemytskiiDerivCLM` when `x ↦ DΦ (p₀, u₀ x) x` is continuous. -/
@[simp]
theorem nemytskiiDerivCLM_apply {DΦ : P × E → K → (P × E →L[ℝ] F)} {p₀ : P} {u₀ : C(K, E)}
    (h : Continuous (fun x : K ↦ DΦ (p₀, u₀ x) x)) (δq : P × C(K, E)) (x : K) :
    nemytskiiDerivCLM DΦ p₀ u₀ δq x = DΦ (p₀, u₀ x) x (δq.1, δq.2 x) := by
  classical
  rw [nemytskiiDerivCLM, dite_eq_left h]
  rfl

/-- Evaluation of `ODE.nemytskiiDerivCLM` from joint continuity of `DΦ` on `U ×ˢ Set.univ` and
pointwise membership `∀ x, (p₀, u₀ x) ∈ U`. -/
theorem nemytskiiDerivCLM_apply_of_continuousOn {U : Set (P × E)}
    {DΦ : P × E → K → (P × E →L[ℝ] F)}
    (hDΦ : ContinuousOn (fun qx : (P × E) × K ↦ DΦ qx.1 qx.2) (U ×ˢ Set.univ))
    {p₀ : P} {u₀ : C(K, E)} (hp₀ : ∀ x : K, (p₀, u₀ x) ∈ U) (δq : P × C(K, E)) (x : K) :
    nemytskiiDerivCLM DΦ p₀ u₀ δq x = DΦ (p₀, u₀ x) x (δq.1, δq.2 x) :=
  nemytskiiDerivCLM_apply (continuous_nemytskiiDeriv_of_continuousOn hDΦ hp₀) δq x

private lemma exists_ball_mem_and_norm_sub_lt {U : Set (P × E)} (hU : IsOpen U)
    {DΦ : P × E → K → (P × E →L[ℝ] F)}
    (hDΦ : ContinuousOn (fun qx : (P × E) × K ↦ DΦ qx.1 qx.2) (U ×ˢ Set.univ))
    {p₀ : P} {u₀ : C(K, E)} (hp₀ : ∀ x : K, (p₀, u₀ x) ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (v : P × E) (x : K),
      ‖v - (p₀, u₀ x)‖ < δ → v ∈ U ∧ ‖DΦ v x - DΦ (p₀, u₀ x) x‖ < ε := by
  let shift : (P × E) × K → (P × E) × K := fun dx ↦ ((p₀ + dx.1.1, u₀ dx.2 + dx.1.2), dx.2)
  have hshift : Continuous shift :=
    ((continuous_const.add (continuous_fst.comp continuous_fst)).prodMk
      ((u₀.continuous.comp continuous_snd).add (continuous_snd.comp continuous_fst))).prodMk
        continuous_snd
  have hS₀_open : IsOpen (shift ⁻¹' (U ×ˢ Set.univ)) := (hU.prod isOpen_univ).preimage hshift
  have hsub : ({0} : Set (P × E)) ×ˢ (Set.univ : Set K) ⊆ shift ⁻¹' (U ×ˢ Set.univ) := by
    rintro ⟨d, x⟩ ⟨hd, _⟩
    rw [Set.mem_singleton_iff] at hd
    subst hd
    simpa [shift] using hp₀ x
  obtain ⟨V₁, _, hV₁_open, _, h0V₁, hunivV₂, hV₁₂⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hS₀_open hsub
  have h0_mem : (0 : P × E) ∈ V₁ := h0V₁ (Set.mem_singleton 0)
  have hV₁_sub : V₁ ×ˢ Set.univ ⊆ shift ⁻¹' (U ×ˢ Set.univ) :=
    (Set.prod_mono_right hunivV₂).trans hV₁₂
  have hcont : ContinuousOn
      (fun dx : (P × E) × K ↦ DΦ (p₀ + dx.1.1, u₀ dx.2 + dx.1.2) dx.2) (V₁ ×ˢ Set.univ) :=
    hDΦ.comp hshift.continuousOn
      (Set.mapsTo_iff_image_subset.mpr (Set.image_subset_iff.mpr hV₁_sub))
  obtain ⟨W, hW_nhds, hW⟩ := isCompact_univ.mem_uniformity_of_prod
    (f := fun d x ↦ DΦ (p₀ + d.1, u₀ x + d.2) x)
    hcont h0_mem (Metric.dist_mem_uniformity hε)
  rw [hV₁_open.nhdsWithin_eq h0_mem] at hW_nhds
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hV₁_open.mem_nhds h0_mem) hW_nhds)
  refine ⟨δ, hδ, fun v x hv ↦ ?_⟩
  let d : P × E := (v.1 - p₀, v.2 - u₀ x)
  have hd_ball : d ∈ Metric.ball (0 : P × E) δ := by
    simpa [d, Metric.mem_ball, dist_zero_right, Prod.norm_def] using hv
  have hd_mem := hball hd_ball
  have hv_eq : (p₀ + d.1, u₀ x + d.2) = v := by ext <;> simp [d]
  have hmemU : v ∈ U := by
    have hshift_mem := hV₁_sub (Set.mk_mem_prod hd_mem.1 (Set.mem_univ x))
    simpa [shift, hv_eq] using hshift_mem.1
  have hdist : ‖DΦ v x - DΦ (p₀, u₀ x) x‖ < ε := by
    have h := hW d hd_mem.2 x (Set.mem_univ x)
    simpa [hv_eq, dist_eq_norm] using h
  exact ⟨hmemU, hdist⟩

/-- Continuity of the pointwise linearized Nemytskii operator `(p, u) ↦ nemytskiiDerivCLM DΦ p u`
at `(p₀, u₀)` in the operator-norm topology when `DΦ` is jointly continuous on `U ×ˢ Set.univ`
and `∀ x, (p₀, u₀ x) ∈ U`. -/
theorem continuousAt_nemytskiiDerivCLM {U : Set (P × E)} (hU : IsOpen U)
    {DΦ : P × E → K → (P × E →L[ℝ] F)}
    (hDΦ : ContinuousOn (fun qx : (P × E) × K ↦ DΦ qx.1 qx.2) (U ×ˢ Set.univ))
    {p₀ : P} {u₀ : C(K, E)} (hp₀ : ∀ x : K, (p₀, u₀ x) ∈ U) :
    ContinuousAt (fun q : P × C(K, E) ↦ nemytskiiDerivCLM DΦ q.1 q.2) (p₀, u₀) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := exists_ball_mem_and_norm_sub_lt hU hDΦ hp₀ (half_pos hε)
  refine ⟨δ, hδ, fun {q} hq ↦ ?_⟩
  have hq_mem : ∀ x : K, (q.1, q.2 x) ∈ U := fun x ↦
    (hball (q.1, q.2 x) x (lt_of_le_of_lt (norm_pair_sub_le (p₀, u₀) q x)
      (by simpa [dist_eq_norm] using hq))).1
  have hq_bound : ∀ x : K, ‖DΦ (q.1, q.2 x) x - DΦ (p₀, u₀ x) x‖ < ε / 2 := fun x ↦
    (hball (q.1, q.2 x) x (lt_of_le_of_lt (norm_pair_sub_le (p₀, u₀) q x)
      (by simpa [dist_eq_norm] using hq))).2
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun δq ↦ ?_)
    (half_lt_self hε)
  rw [ContinuousMap.norm_le _ (mul_nonneg (half_pos hε).le (norm_nonneg δq))]
  intro x
  rw [sub_apply, ContinuousMap.sub_apply,
    nemytskiiDerivCLM_apply_of_continuousOn hDΦ hq_mem,
    nemytskiiDerivCLM_apply_of_continuousOn hDΦ hp₀,
    ← sub_apply]
  exact ((DΦ (q.1, q.2 x) x - DΦ (p₀, u₀ x) x).le_opNorm (δq.1, δq.2 x)).trans
    (mul_le_mul (hq_bound x).le (norm_pair_apply_le δq x) (norm_nonneg _) (half_pos hε).le)

end Linearization

/-! ### Fréchet and Strict Fréchet Differentiability -/

section Differentiability

variable {K P E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fréchet differentiability of a Nemytskii operator `Ψ : P × C(K, E) → C(K, F)` at `(p₀, u₀)`
when `Ψ (p, u) x = Φ (p, u x) x` for all `(p, u)` in `{q | ∀ x, (q.1, q.2 x) ∈ U}` and `Φ` is
pointwise Fréchet differentiable on `U` with jointly continuous derivative `DΦ` on
`U ×ˢ Set.univ`. -/
theorem hasFDerivAt_nemytskii {U : Set (P × E)} (hU : IsOpen U)
    {Φ : P × E → K → F} {DΦ : P × E → K → (P × E →L[ℝ] F)}
    (hDΦ : ContinuousOn (fun qx : (P × E) × K ↦ DΦ qx.1 qx.2) (U ×ˢ Set.univ))
    (hΦ_deriv : ∀ q ∈ U, ∀ x : K, HasFDerivAt (fun v : P × E ↦ Φ v x) (DΦ q x) q)
    {Ψ : P × C(K, E) → C(K, F)}
    (hΨ : ∀ (p : P) (u : C(K, E)), (∀ x : K, (p, u x) ∈ U) → ∀ x : K, Ψ (p, u) x = Φ (p, u x) x)
    {p₀ : P} {u₀ : C(K, E)} (hp₀ : ∀ x : K, (p₀, u₀ x) ∈ U) :
    HasFDerivAt Ψ (nemytskiiDerivCLM DΦ p₀ u₀) (p₀, u₀) := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := exists_ball_mem_and_norm_sub_lt hU hDΦ hp₀ hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  have hq_mem : ∀ x : K, (q.1, q.2 x) ∈ U := fun x ↦
    (hball (q.1, q.2 x) x (lt_of_le_of_lt (norm_pair_sub_le (p₀, u₀) q x)
      (by simpa [dist_eq_norm] using hq))).1
  rw [ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))]
  intro x
  have hqx_ball : (q.1, q.2 x) ∈ Metric.ball (p₀, u₀ x) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt (norm_pair_sub_le (p₀, u₀) q x) (by simpa [dist_eq_norm] using hq)
  have hmvi : ‖Φ (q.1, q.2 x) x - Φ (p₀, u₀ x) x - DΦ (p₀, u₀ x) x ((q.1, q.2 x) - (p₀, u₀ x))‖ ≤
      c * ‖(q.1, q.2 x) - (p₀, u₀ x)‖ := by
    refine (convex_ball (p₀, u₀ x) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun v ↦ Φ v x) (f' := fun v ↦ DΦ v x) (φ := DΦ (p₀, u₀ x) x) ?_ ?_
      (Metric.mem_ball_self hδ) hqx_ball
    · intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      exact (hΦ_deriv w (hball w x hw).1 x).hasFDerivWithinAt
    · intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      exact (hball w x hw).2.le
  rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, hΨ q.1 q.2 hq_mem x,
    hΨ p₀ u₀ hp₀ x, nemytskiiDerivCLM_apply_of_continuousOn hDΦ hp₀ (q - (p₀, u₀)) x]
  exact hmvi.trans (mul_le_mul_of_nonneg_left (norm_pair_sub_le (p₀, u₀) q x) hc.le)

/-- Strict Fréchet differentiability of a Nemytskii operator `Ψ : P × C(K, E) → C(K, F)` at
`(p₀, u₀)` when `Ψ (p, u) x = Φ (p, u x) x` on `{q | ∀ x, (q.1, q.2 x) ∈ U}` and `Φ` is
pointwise Fréchet differentiable on `U` with jointly continuous derivative `DΦ` on
`U ×ˢ Set.univ`. -/
theorem hasStrictFDerivAt_nemytskii {U : Set (P × E)} (hU : IsOpen U)
    {Φ : P × E → K → F} {DΦ : P × E → K → (P × E →L[ℝ] F)}
    (hDΦ : ContinuousOn (fun qx : (P × E) × K ↦ DΦ qx.1 qx.2) (U ×ˢ Set.univ))
    (hΦ_deriv : ∀ q ∈ U, ∀ x : K, HasFDerivAt (fun v : P × E ↦ Φ v x) (DΦ q x) q)
    {Ψ : P × C(K, E) → C(K, F)}
    (hΨ : ∀ (p : P) (u : C(K, E)), (∀ x : K, (p, u x) ∈ U) → ∀ x : K, Ψ (p, u) x = Φ (p, u x) x)
    {p₀ : P} {u₀ : C(K, E)} (hp₀ : ∀ x : K, (p₀, u₀ x) ∈ U) :
    HasStrictFDerivAt Ψ (nemytskiiDerivCLM DΦ p₀ u₀) (p₀, u₀) := by
  have hW : {q : P × C(K, E) | ∀ x : K, (q.1, q.2 x) ∈ U} ∈ 𝓝 (p₀, u₀) :=
    (isOpen_forall_mem_continuousMap hU).mem_nhds hp₀
  have hder : ∀ᶠ q in 𝓝 (p₀, u₀), HasFDerivAt Ψ (nemytskiiDerivCLM DΦ q.1 q.2) q :=
    Filter.Eventually.mono hW fun q hq ↦ hasFDerivAt_nemytskii hU hDΦ hΦ_deriv hΨ hq
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hder
    (continuousAt_nemytskiiDerivCLM hU hDΦ hp₀)

end Differentiability

section NemytskiiMap

/-- Canonical Nemytskii composition map `P × C(K, E) → C(K, F)` associated to `Φ`, sending
`(p, u)` to `x ↦ Φ (p, u x) x` whenever that map is continuous on `K`, and `0` otherwise. -/
def nemytskiiMap {K P E F : Type*} [TopologicalSpace K] [TopologicalSpace E]
    [TopologicalSpace F] [Zero F] (Φ : P × E → K → F) (q : P × C(K, E)) : C(K, F) := by
  classical
  exact if h : Continuous (fun x : K ↦ Φ (q.1, q.2 x) x) then ⟨fun x ↦ Φ (q.1, q.2 x) x, h⟩ else 0

/-- Evaluation of `ODE.nemytskiiMap` when `x ↦ Φ (q.1, q.2 x) x` is continuous. -/
@[simp]
theorem nemytskiiMap_apply {K P E F : Type*} [TopologicalSpace K]
    [TopologicalSpace E] [TopologicalSpace F] [Zero F]
    {Φ : P × E → K → F} {q : P × C(K, E)}
    (h : Continuous (fun x : K ↦ Φ (q.1, q.2 x) x)) (x : K) :
    nemytskiiMap Φ q x = Φ (q.1, q.2 x) x := by
  classical
  rw [nemytskiiMap, dite_eq_left h]
  rfl

end NemytskiiMap

section NemytskiiMapDifferentiability

variable {K P E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Strict Fréchet differentiability of `ODE.nemytskiiMap Φ` at `(p₀, u₀)` when `Φ` and `DΦ` are
jointly continuous on `U ×ˢ Set.univ` and `Φ` is pointwise Fréchet differentiable on `U`. -/
theorem hasStrictFDerivAt_nemytskiiMap {U : Set (P × E)} (hU : IsOpen U)
    {Φ : P × E → K → F} {DΦ : P × E → K → (P × E →L[ℝ] F)}
    (hΦ : ContinuousOn (fun qx : (P × E) × K ↦ Φ qx.1 qx.2) (U ×ˢ Set.univ))
    (hDΦ : ContinuousOn (fun qx : (P × E) × K ↦ DΦ qx.1 qx.2) (U ×ˢ Set.univ))
    (hΦ_deriv : ∀ q ∈ U, ∀ x : K, HasFDerivAt (fun v : P × E ↦ Φ v x) (DΦ q x) q)
    {p₀ : P} {u₀ : C(K, E)} (hp₀ : ∀ x : K, (p₀, u₀ x) ∈ U) :
    HasStrictFDerivAt (nemytskiiMap Φ) (nemytskiiDerivCLM DΦ p₀ u₀) (p₀, u₀) := by
  refine hasStrictFDerivAt_nemytskii hU hDΦ hΦ_deriv (fun p u hpu x ↦ ?_) hp₀
  have hcont : Continuous (fun y : K ↦ Φ (p, u y) y) :=
    hΦ.comp_continuous ((continuous_const.prodMk u.continuous).prodMk continuous_id)
      fun y ↦ ⟨hpu y, Set.mem_univ y⟩
  exact nemytskiiMap_apply hcont x

end NemytskiiMapDifferentiability

end ODE
