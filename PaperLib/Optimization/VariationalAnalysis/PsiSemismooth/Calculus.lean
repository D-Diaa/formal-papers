module

public import PaperLib.Optimization.VariationalAnalysis.PsiSemismooth.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Pointwise, Domain, and Directional $\Psi$-Semismoothness Calculus

Core definitions and calculus rules for $\Psi$-semismooth and directionally (weakly)
$\Psi$-semismooth mappings on real normed spaces:

1. **Pointwise and domain definitions**: `IsPsiSemismoothAt`, `IsPsiSemismoothOn`,
   `IsPsiSemismoothAt.mono`, `isPsiSemismoothAt_iff_tendsto`, `isPsiSemismoothAt_iff_nhdsNE`,
   calmness (`exists_calm_bound_le_of_isPsiSemismoothAt`), and continuity
   (`continuousWithinAt_of_isPsiSemismoothAt`, `continuousAt_of_isPsiSemismoothAt`).
2. **Structural and closure calculus**: componentwise product equivalence
   (`isPsiSemismoothAt_pi_iff`), $C^1$ regularity (`isPsiSemismoothAt_of_hasFDerivAt_continuousOn`),
   sum rule (`IsPsiSemismoothAt.add`), chain rules (`IsPsiSemismoothAt.comp_of_continuousAt`,
   `IsPsiSemismoothAt.comp`), convex hull preservation (`IsPsiSemismoothAt.convexHull`), and
   graph/convex-closure invariance (`IsPsiSemismoothAt.mapClosure`,
   `IsPsiSemismoothAt.mapConvClosure`, `IsPsiSemismoothOn.mapClosure`,
   `IsPsiSemismoothOn.mapConvClosure`).
3. **Directional (weak) $\Psi$-semismoothness**: `IsWeaklyPsiSemismoothAt`,
   `IsWeaklyPsiSemismoothOn`, `IsPsiSemismoothAt.isWeaklyPsiSemismoothAt`, and
   `IsPsiSemismoothOn.isWeaklyPsiSemismoothOn`.

## Main declarations
- `VariationalAnalysis.IsPsiSemismoothAt`, `VariationalAnalysis.IsPsiSemismoothOn`,
  `VariationalAnalysis.IsPsiSemismoothAt.mono`, `VariationalAnalysis.isPsiSemismoothAt_iff_tendsto`,
  `VariationalAnalysis.isPsiSemismoothAt_iff_nhdsNE`,
  `VariationalAnalysis.exists_calm_bound_le_of_isPsiSemismoothAt`,
  `VariationalAnalysis.continuousWithinAt_of_isPsiSemismoothAt`,
  `VariationalAnalysis.continuousAt_of_isPsiSemismoothAt`.
- `VariationalAnalysis.isPsiSemismoothAt_pi_iff`,
  `VariationalAnalysis.isPsiSemismoothAt_of_hasFDerivAt_continuousOn`,
  `VariationalAnalysis.IsPsiSemismoothAt.add`,
  `VariationalAnalysis.IsPsiSemismoothAt.comp_of_continuousAt`,
  `VariationalAnalysis.IsPsiSemismoothAt.comp`,
  `VariationalAnalysis.IsPsiSemismoothAt.convexHull`,
  `VariationalAnalysis.IsPsiSemismoothAt.mapClosure`,
  `VariationalAnalysis.IsPsiSemismoothAt.mapConvClosure`,
  `VariationalAnalysis.IsPsiSemismoothOn.mapClosure`,
  `VariationalAnalysis.IsPsiSemismoothOn.mapConvClosure`.
- `VariationalAnalysis.IsWeaklyPsiSemismoothAt`, `VariationalAnalysis.IsWeaklyPsiSemismoothOn`,
  `VariationalAnalysis.IsPsiSemismoothAt.isWeaklyPsiSemismoothAt`,
  `VariationalAnalysis.IsPsiSemismoothOn.isWeaklyPsiSemismoothOn`.
-/

@[expose] public section

open Filter Set Metric ContinuousLinearMap
open scoped Topology ENNReal NNReal Pointwise

namespace VariationalAnalysis

section DefinitionsAndBasic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise $\Psi$-semismoothness of `Fmap : E → F` at `x ∈ Ω` with respect to `Ψ`. -/
def IsPsiSemismoothAt (Fmap : E → F) (Ψ : E → Set (E →L[ℝ] F)) (Ω : Set E) (x : E) : Prop :=
  x ∈ Ω ∧ {u | (Ψ u).Nonempty} ∈ 𝓝 x ∧ IsLocallyBoundedMapAt Ψ x ∧
    ∀ ε > 0, ∀ᶠ u in 𝓝[Ω \ {x}] x, ∀ A ∈ Ψ u, ‖Fmap u - Fmap x - A (u - x)‖ ≤ ε * ‖u - x‖

/-- Definitional unfolding of `IsPsiSemismoothAt`. -/
theorem isPsiSemismoothAt_def (Fmap : E → F) (Ψ : E → Set (E →L[ℝ] F)) (Ω : Set E) (x : E) :
    IsPsiSemismoothAt Fmap Ψ Ω x ↔
      x ∈ Ω ∧ {u | (Ψ u).Nonempty} ∈ 𝓝 x ∧ IsLocallyBoundedMapAt Ψ x ∧
        ∀ ε > 0, ∀ᶠ u in 𝓝[Ω \ {x}] x, ∀ A ∈ Ψ u,
          ‖Fmap u - Fmap x - A (u - x)‖ ≤ ε * ‖u - x‖ := Iff.rfl

/-- Logical characterization of `IsPsiSemismoothAt`. -/
@[simp, grind =] theorem isPsiSemismoothAt_iff {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)}
    {Ω : Set E} {x : E} :
    IsPsiSemismoothAt Fmap Ψ Ω x ↔
      x ∈ Ω ∧ {u | (Ψ u).Nonempty} ∈ 𝓝 x ∧ IsLocallyBoundedMapAt Ψ x ∧
        ∀ ε > 0, ∀ᶠ u in 𝓝[Ω \ {x}] x, ∀ A ∈ Ψ u,
          ‖Fmap u - Fmap x - A (u - x)‖ ≤ ε * ‖u - x‖ := Iff.rfl

/-- $\Psi$-semismoothness of `Fmap : E → F` on `Ω : Set E` with respect to `Ψ`. -/
def IsPsiSemismoothOn (Fmap : E → F) (Ψ : E → Set (E →L[ℝ] F)) (Ω : Set E) : Prop :=
  ∀ x ∈ Ω, IsPsiSemismoothAt Fmap Ψ Ω x

/-- Definitional unfolding of `IsPsiSemismoothOn`. -/
theorem isPsiSemismoothOn_def (Fmap : E → F) (Ψ : E → Set (E →L[ℝ] F)) (Ω : Set E) :
    IsPsiSemismoothOn Fmap Ψ Ω ↔ ∀ x ∈ Ω, IsPsiSemismoothAt Fmap Ψ Ω x := Iff.rfl

/-- Logical characterization of `IsPsiSemismoothOn`. -/
@[simp, grind =] theorem isPsiSemismoothOn_iff {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)}
    {Ω : Set E} :
    IsPsiSemismoothOn Fmap Ψ Ω ↔ ∀ x ∈ Ω, IsPsiSemismoothAt Fmap Ψ Ω x := Iff.rfl

/-- Sub-correspondence monotonicity of `IsPsiSemismoothAt`. -/
theorem IsPsiSemismoothAt.mono {Fmap : E → F} {Ψ₁ Ψ₂ : E → Set (E →L[ℝ] F)}
    {Ω : Set E} {x : E} (h : IsPsiSemismoothAt Fmap Ψ₂ Ω x)
    (hne : {u | (Ψ₁ u).Nonempty} ∈ 𝓝 x) (hsub : ∀ᶠ u in 𝓝 x, Ψ₁ u ⊆ Ψ₂ u) :
    IsPsiSemismoothAt Fmap Ψ₁ Ω x := by
  obtain ⟨hx, _, ⟨U, hU, M, hM⟩, hrem⟩ := h
  refine ⟨hx, hne, ⟨U ∩ {u | Ψ₁ u ⊆ Ψ₂ u}, Filter.inter_mem hU hsub, M,
    fun u ⟨huU, hu_sub⟩ A hA ↦ hM u huU A (hu_sub hA)⟩, fun ε hε ↦ ?_⟩
  filter_upwards [nhdsWithin_le_nhds hsub, hrem ε hε] with u hu_sub hu_rem A hA
  exact hu_rem A (hu_sub hA)

/-- Quotient supremum limit characterization of `IsPsiSemismoothAt`. -/
theorem isPsiSemismoothAt_iff_tendsto {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)}
    {Ω : Set E} {x : E} :
    IsPsiSemismoothAt Fmap Ψ Ω x ↔
      x ∈ Ω ∧ {u | (Ψ u).Nonempty} ∈ 𝓝 x ∧ IsLocallyBoundedMapAt Ψ x ∧
        Tendsto (fun u ↦ sSup ((fun A ↦ ‖Fmap u - Fmap x - A (u - x)‖) '' Ψ u) / ‖u - x‖)
          (𝓝[Ω \ {x}] x) (𝓝 0) := by
  refine and_congr_right fun _ ↦ and_congr_right fun hne ↦ and_congr_right fun hbdd ↦ ?_
  obtain ⟨U, hU, M, hM⟩ := hbdd
  have hbdd_ev : ∀ᶠ u in 𝓝[Ω \ {x}] x,
      BddAbove ((fun A ↦ ‖Fmap u - Fmap x - A (u - x)‖) '' Ψ u) := by
    filter_upwards [nhdsWithin_le_nhds hU] with u hu
    refine ⟨‖Fmap u - Fmap x‖ + max M 0 * ‖u - x‖, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    calc ‖Fmap u - Fmap x - A (u - x)‖ ≤ ‖Fmap u - Fmap x‖ + ‖A (u - x)‖ := norm_sub_le _ _
      _ ≤ ‖Fmap u - Fmap x‖ + ‖A‖ * ‖u - x‖ := add_le_add le_rfl (A.le_opNorm _)
      _ ≤ ‖Fmap u - Fmap x‖ + max M 0 * ‖u - x‖ := by
          gcongr; exact (hM u hu A hA).trans (le_max_left _ _)
  constructor
  · intro h; rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [nhdsWithin_le_nhds hne, self_mem_nhdsWithin, h (δ / 2) (half_pos hδ)]
      with u hu_ne huΩ hA
    have hux_pos : 0 < ‖u - x‖ := norm_pos_iff.2 (sub_ne_zero.2 huΩ.2)
    have hsup_nn : 0 ≤ sSup ((fun A ↦ ‖Fmap u - Fmap x - A (u - x)‖) '' Ψ u) :=
      Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ norm_nonneg _
    have hsup_le : sSup ((fun A ↦ ‖Fmap u - Fmap x - A (u - x)‖) '' Ψ u) ≤
        (δ / 2) * ‖u - x‖ :=
      csSup_le (hu_ne.image _) fun _ ⟨A, hA', hEq⟩ ↦ hEq ▸ hA A hA'
    rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg hsup_nn hux_pos.le)]
    exact ((div_le_iff₀ hux_pos).2 hsup_le).trans_lt (half_lt_self hδ)
  · intro ht ε hε
    filter_upwards [hbdd_ev, self_mem_nhdsWithin, Metric.tendsto_nhds.1 ht ε hε]
      with u hbu huΩ hdist A hA
    have hux_pos : 0 < ‖u - x‖ := norm_pos_iff.2 (sub_ne_zero.2 huΩ.2)
    rw [dist_zero_right, Real.norm_eq_abs] at hdist
    exact (le_csSup hbu ⟨A, hA, rfl⟩).trans
      ((div_le_iff₀ hux_pos).1 ((le_abs_self _).trans hdist.le))

/-- When `Ω` is open and `x ∈ Ω`, `IsPsiSemismoothAt` simplifies `𝓝[Ω \ {x}] x` to `𝓝[≠] x`. -/
theorem isPsiSemismoothAt_iff_nhdsNE {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)}
    {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    IsPsiSemismoothAt Fmap Ψ Ω x ↔
      {u | (Ψ u).Nonempty} ∈ 𝓝 x ∧ IsLocallyBoundedMapAt Ψ x ∧
        ∀ ε > 0, ∀ᶠ u in 𝓝[≠] x, ∀ A ∈ Ψ u, ‖Fmap u - Fmap x - A (u - x)‖ ≤ ε * ‖u - x‖ := by
  have hnhds : 𝓝[Ω \ {x}] x = 𝓝[≠] x := by
    rw [Set.sdiff_eq_compl_inter, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hΩ.mem_nhds hx))]
  simp only [isPsiSemismoothAt_iff, hx, true_and, hnhds]

/-- Pointwise calmness bound implied by `IsPsiSemismoothAt`. -/
theorem exists_calm_bound_le_of_isPsiSemismoothAt {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)}
    {Ω : Set E} {x : E} (h : IsPsiSemismoothAt Fmap Ψ Ω x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ u in 𝓝[Ω] x, ‖Fmap u - Fmap x‖ ≤ L * ‖u - x‖ := by
  obtain ⟨_, hne, ⟨U, hU, M, hM⟩, hrem⟩ := h
  refine ⟨max M 0 + 1, by positivity, eventually_nhdsWithin_iff.2 ?_⟩
  filter_upwards [hne, hU, eventually_nhdsWithin_iff.1 (hrem 1 zero_lt_one)]
    with u ⟨A, hA⟩ huU hu_rem huΩ
  by_cases hux : u = x
  · subst hux; simp
  · have hA_le : ‖A‖ ≤ max M 0 := (hM u huU A hA).trans (le_max_left _ _)
    calc ‖Fmap u - Fmap x‖ = ‖(Fmap u - Fmap x - A (u - x)) + A (u - x)‖ := by rw [sub_add_cancel]
      _ ≤ ‖Fmap u - Fmap x - A (u - x)‖ + ‖A (u - x)‖ := norm_add_le _ _
      _ ≤ 1 * ‖u - x‖ + ‖A‖ * ‖u - x‖ := add_le_add (hu_rem ⟨huΩ, hux⟩ A hA) (A.le_opNorm _)
      _ ≤ 1 * ‖u - x‖ + max M 0 * ‖u - x‖ := by gcongr
      _ = (max M 0 + 1) * ‖u - x‖ := by ring

/-- Within-domain continuity implied by `IsPsiSemismoothAt`. -/
theorem continuousWithinAt_of_isPsiSemismoothAt {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)}
    {Ω : Set E} {x : E} (h : IsPsiSemismoothAt Fmap Ψ Ω x) :
    ContinuousWithinAt Fmap Ω x := by
  obtain ⟨L, _, hcalm⟩ := exists_calm_bound_le_of_isPsiSemismoothAt h
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hcalm ?_
  have ht : Tendsto (fun u : E ↦ L * ‖u - x‖) (𝓝[Ω] x) (𝓝 (L * ‖x - x‖)) :=
    tendsto_const_nhds.mul (continuous_id.sub continuous_const).norm.continuousWithinAt
  rwa [sub_self, norm_zero, mul_zero] at ht

/-- Continuity at `x` implied by `IsPsiSemismoothAt` when `Ω` is open. -/
theorem continuousAt_of_isPsiSemismoothAt {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)}
    {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (h : IsPsiSemismoothAt Fmap Ψ Ω x) :
    ContinuousAt Fmap x :=
  (continuousWithinAt_of_isPsiSemismoothAt h).continuousAt (hΩ.mem_nhds h.1)

end DefinitionsAndBasic

section Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Componentwise characterization of `IsPsiSemismoothAt` for finite product targets. -/
theorem isPsiSemismoothAt_pi_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {F' : ι → Type*} [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace ℝ (F' i)]
    {Fmap : E → ∀ i, F' i} {Ψ : ∀ i, E → Set (E →L[ℝ] F' i)} {Ω : Set E} {x : E} :
    IsPsiSemismoothAt Fmap
        (fun u ↦ {A : E →L[ℝ] ∀ i, F' i | ∀ i, (ContinuousLinearMap.proj i).comp A ∈ Ψ i u})
        Ω x ↔
      ∀ i, IsPsiSemismoothAt (fun u ↦ Fmap u i) (Ψ i) Ω x := by
  classical
  let Ψpi : E → Set (E →L[ℝ] ∀ i, F' i) :=
    fun u ↦ {A | ∀ i, (ContinuousLinearMap.proj i).comp A ∈ Ψ i u}
  have hpi_ne : ∀ u, (Ψpi u).Nonempty ↔ ∀ i, (Ψ i u).Nonempty := fun u ↦
    ⟨fun ⟨A, hA⟩ i ↦ ⟨_, hA i⟩, fun h ↦
      ⟨ContinuousLinearMap.pi fun i ↦ Classical.choose (h i), fun i ↦ by
        simpa using Classical.choose_spec (h i)⟩⟩
  let upd (u : E) (hu : ∀ j, (Ψ j u).Nonempty) (i : ι) (Ai : E →L[ℝ] F' i) :
      E →L[ℝ] ∀ j, F' j :=
    ContinuousLinearMap.pi fun j ↦ if hij : j = i then hij ▸ Ai else Classical.choose (hu j)
  have hupd_mem : ∀ u hu i Ai, Ai ∈ Ψ i u → upd u hu i Ai ∈ Ψpi u := by
    intro u hu i Ai hAi j
    by_cases hij : j = i
    · subst hij; simpa [upd] using hAi
    · simpa [upd, hij] using Classical.choose_spec (hu j)
  constructor
  · intro ⟨hx, hne, ⟨U, hU, M, hM⟩, hrem⟩ i
    have hne_all : {u | ∀ j, (Ψ j u).Nonempty} ∈ 𝓝 x := by
      simpa only [Ψpi, hpi_ne] using hne
    refine ⟨hx, Filter.mem_of_superset hne_all fun u hu ↦ hu i,
      ⟨U ∩ {u | ∀ j, (Ψ j u).Nonempty}, Filter.inter_mem hU hne_all, max M 0,
        fun u ⟨huU, hu_all⟩ Ai hAi ↦ ?_⟩,
      fun ε hε ↦ ?_⟩
    · have hproj : ‖(ContinuousLinearMap.proj i : (∀ j, F' j) →L[ℝ] F' i)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
          (norm_le_pi_norm v i).trans_eq (one_mul _).symm
      have hAi_eq : Ai = (ContinuousLinearMap.proj i).comp (upd u hu_all i Ai) := by
        ext v; simp [upd]
      rw [hAi_eq]
      calc ‖(ContinuousLinearMap.proj i).comp (upd u hu_all i Ai)‖
          ≤ ‖(ContinuousLinearMap.proj i : (∀ j, F' j) →L[ℝ] F' i)‖ *
              ‖upd u hu_all i Ai‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * M := mul_le_mul hproj (hM u huU _ (hupd_mem u hu_all i Ai hAi))
            (norm_nonneg _) zero_le_one
        _ ≤ max M 0 := by linarith [le_max_left M 0]
    · filter_upwards [nhdsWithin_le_nhds hne_all, hrem ε hε] with u hu_all hu_rem Ai hAi
      have hvec : (Fmap u - Fmap x - upd u hu_all i Ai (u - x) : ∀ j, F' j) i =
          Fmap u i - Fmap x i - Ai (u - x) := by simp [upd]
      rw [← hvec]
      exact (norm_le_pi_norm (Fmap u - Fmap x - upd u hu_all i Ai (u - x)) i).trans
        (hu_rem _ (hupd_mem u hu_all i Ai hAi))
  · intro h; obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hne : {u | (Ψpi u).Nonempty} ∈ 𝓝 x := by
      have hinter : {u | ∀ i, (Ψ i u).Nonempty} = ⋂ i, {u | (Ψ i u).Nonempty} := by ext; simp
      simp only [Ψpi, hpi_ne, hinter]; exact Filter.iInter_mem.2 fun i ↦ (h i).2.1
    choose Uf hUf Mf hMf using fun i ↦ (h i).2.2.1
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ max (Mf i) 0
    have hM_nn : 0 ≤ M :=
      (le_max_right (Mf i₀) 0).trans (Finset.le_sup' (fun i ↦ max (Mf i) 0) (Finset.mem_univ i₀))
    refine ⟨(h i₀).1, hne, ⟨⋂ i, Uf i, Filter.iInter_mem.2 hUf, M, fun u hu A hA ↦ ?_⟩,
      fun ε hε ↦ ?_⟩
    · simp only [mem_iInter] at hu
      refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun v ↦ ?_
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM_nn (norm_nonneg v))]
      intro i
      have hMi : max (Mf i) 0 ≤ M := Finset.le_sup' (fun j ↦ max (Mf j) 0) (Finset.mem_univ i)
      calc ‖A v i‖ = ‖((ContinuousLinearMap.proj i).comp A) v‖ := rfl
        _ ≤ ‖(ContinuousLinearMap.proj i).comp A‖ * ‖v‖ :=
            ((ContinuousLinearMap.proj i).comp A).le_opNorm v
        _ ≤ Mf i * ‖v‖ := mul_le_mul_of_nonneg_right (hMf i u (hu i) _ (hA i)) (norm_nonneg v)
        _ ≤ max (Mf i) 0 * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)
        _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right hMi (norm_nonneg v)
    · filter_upwards [Filter.eventually_all.2 fun i ↦ (h i).2.2.2 ε hε] with u hu A hA
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (norm_nonneg _))]
      exact fun i ↦ hu i _ (hA i)

/-- Every $C^1$ mapping on an open set `Ω` is $\Psi$-semismooth with `Ψ y = {F' y}`. -/
theorem isPsiSemismoothAt_of_hasFDerivAt_continuousOn {Fmap : E → F} {F' : E → E →L[ℝ] F}
    {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω)
    (hderiv : ∀ y ∈ Ω, HasFDerivAt Fmap (F' y) y) (hcont : ContinuousOn F' Ω) :
    IsPsiSemismoothAt Fmap (fun y ↦ {F' y}) Ω x := by
  have hcontAt : ContinuousAt F' x := hcont.continuousAt (hΩ.mem_nhds hx)
  refine ⟨hx, Filter.univ_mem' fun _ ↦ singleton_nonempty _, ?_, fun ε hε ↦ ?_⟩
  · refine ⟨F' ⁻¹' Metric.ball (F' x) 1,
      hcontAt.tendsto (Metric.ball_mem_nhds (F' x) zero_lt_one), ‖F' x‖ + 1, fun u hu A hA ↦ ?_⟩
    rw [mem_singleton_iff] at hA; subst hA
    have hdist : ‖F' u - F' x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    calc ‖F' u‖ = ‖(F' u - F' x) + F' x‖ := by rw [sub_add_cancel]
      _ ≤ ‖F' u - F' x‖ + ‖F' x‖ := norm_add_le _ _
      _ ≤ ‖F' x‖ + 1 := by linarith
  · obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.1 hΩ x hx
    obtain ⟨r₂, hr₂, hr₂_ball⟩ := Metric.mem_nhds_iff.1
      (hcontAt.tendsto (Metric.ball_mem_nhds (F' x) (half_pos hε)))
    set r : ℝ := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr)] with u hu A hA
    rw [mem_singleton_iff] at hA; subst hA
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ ((hderiv y (hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hy))).sub
        (F' x).hasFDerivAt).hasFDerivWithinAt)
      (fun y hy ↦
        (mem_ball_iff_norm.1 (hr₂_ball (Metric.ball_subset_ball (min_le_right _ _) hy))).le)
      (convex_ball x r) (Metric.mem_ball_self hr) hu
    have hmv' : ‖Fmap u - Fmap x - F' x (u - x)‖ ≤ (ε / 2) * ‖u - x‖ := by
      simpa [show (Fmap u - F' x u) - (Fmap x - F' x x) = Fmap u - Fmap x - F' x (u - x) by
        rw [map_sub]; abel] using hmv
    have hu2 : ‖F' u - F' x‖ ≤ ε / 2 :=
      (mem_ball_iff_norm.1 (hr₂_ball (Metric.ball_subset_ball (min_le_right _ _) hu))).le
    calc ‖Fmap u - Fmap x - F' u (u - x)‖
        = ‖(Fmap u - Fmap x - F' x (u - x)) - (F' u - F' x) (u - x)‖ := by
            rw [sub_apply]; abel_nf
      _ ≤ ‖Fmap u - Fmap x - F' x (u - x)‖ + ‖(F' u - F' x) (u - x)‖ := norm_sub_le _ _
      _ ≤ (ε / 2) * ‖u - x‖ + ‖F' u - F' x‖ * ‖u - x‖ :=
          add_le_add hmv' ((F' u - F' x).le_opNorm _)
      _ ≤ (ε / 2) * ‖u - x‖ + (ε / 2) * ‖u - x‖ := by gcongr
      _ = ε * ‖u - x‖ := by ring

/-- Pointwise sum rule for $\Psi$-semismoothness. -/
theorem IsPsiSemismoothAt.add {F₁ F₂ : E → F} {Ψ₁ Ψ₂ : E → Set (E →L[ℝ] F)}
    {Ω : Set E} {x : E}
    (h₁ : IsPsiSemismoothAt F₁ Ψ₁ Ω x) (h₂ : IsPsiSemismoothAt F₂ Ψ₂ Ω x) :
    IsPsiSemismoothAt (F₁ + F₂) (fun u ↦ Ψ₁ u + Ψ₂ u) Ω x := by
  obtain ⟨hx, hne₁, ⟨U₁, hU₁, M₁, hM₁⟩, hrem₁⟩ := h₁
  obtain ⟨_, hne₂, ⟨U₂, hU₂, M₂, hM₂⟩, hrem₂⟩ := h₂
  refine ⟨hx, Filter.mem_of_superset (Filter.inter_mem hne₁ hne₂) fun u ⟨h1, h2⟩ ↦ h1.add h2,
    ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, M₁ + M₂, ?_⟩, fun ε hε ↦ ?_⟩
  · rintro u ⟨hu₁, hu₂⟩ A ⟨A₁, hA₁, A₂, hA₂, hEq⟩; subst hEq
    exact (norm_add_le _ _).trans (add_le_add (hM₁ u hu₁ A₁ hA₁) (hM₂ u hu₂ A₂ hA₂))
  · filter_upwards [hrem₁ (ε / 2) (half_pos hε), hrem₂ (ε / 2) (half_pos hε)]
      with u hu₁ hu₂ A ⟨A₁, hA₁, A₂, hA₂, hEq⟩; subst hEq
    have hsplit : (F₁ + F₂) u - (F₁ + F₂) x - (A₁ + A₂) (u - x) =
        (F₁ u - F₁ x - A₁ (u - x)) + (F₂ u - F₂ x - A₂ (u - x)) := by
      simp only [Pi.add_apply, add_apply]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add (hu₁ A₁ hA₁) (hu₂ A₂ hA₂)).trans_eq (by ring))

/-- Chain rule for $\Psi$-semismoothness when the inner mapping is continuous at `x`. -/
theorem IsPsiSemismoothAt.comp_of_continuousAt {F' F'' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
    {G : E → F'} {H : F' → F''}
    {ΨG : E → Set (E →L[ℝ] F')} {ΨH : F' → Set (F' →L[ℝ] F'')}
    {ΩE : Set E} {ΩF : Set F'} {x : E}
    (hH : IsPsiSemismoothAt H ΨH ΩF (G x)) (hG : IsPsiSemismoothAt G ΨG ΩE x)
    (hGcont : ContinuousAt G x) (hmaps : ∀ᶠ u in 𝓝[ΩE] x, G u ∈ ΩF) :
    IsPsiSemismoothAt (H ∘ G) (fun u ↦ {C | ∃ B ∈ ΨH (G u), ∃ A ∈ ΨG u, C = B.comp A})
      ΩE x := by
  obtain ⟨hx, hneG, ⟨UG, hUG, MG, hMG⟩, hremG⟩ := hG
  obtain ⟨_, hneH, ⟨UH, hUH, MH, hMH⟩, hremH⟩ := hH
  obtain ⟨LG, _, hcalmG⟩ := exists_calm_bound_le_of_isPsiSemismoothAt
    ⟨hx, hneG, ⟨UG, hUG, MG, hMG⟩, hremG⟩
  set MH' : ℝ := max MH 0; set LG' : ℝ := max LG 1
  have hLG'_pos : 0 < LG' := lt_of_lt_of_le zero_lt_one (le_max_right LG 1)
  refine ⟨hx, ?_, ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [Filter.inter_mem hneG (hGcont.tendsto hneH)] with u ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
    exact ⟨B.comp A, B, hB, A, hA, rfl⟩
  · refine ⟨UG ∩ G ⁻¹' UH, Filter.inter_mem hUG (hGcont.tendsto hUH), MH' * max MG 0, ?_⟩
    rintro u ⟨huG, huH⟩ C ⟨B, hB, A, hA, hEq⟩; subst hEq
    exact (ContinuousLinearMap.opNorm_comp_le B A).trans (mul_le_mul
      ((hMH (G u) huH B hB).trans (le_max_left _ _))
      ((hMG u huG A hA).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
  · have hε₁ : 0 < ε / (2 * (MH' + 1)) := by positivity
    have hε₂ : 0 < ε / (2 * LG') := by positivity
    filter_upwards [nhdsWithin_le_nhds (hGcont.tendsto hUH),
      nhdsWithin_le_nhds (hGcont.tendsto (eventually_nhdsWithin_iff.1 (hremH _ hε₂))),
      nhdsWithin_mono x Set.sdiff_subset hmaps,
      nhdsWithin_mono x Set.sdiff_subset hcalmG, hremG _ hε₁]
      with u huH huH_rem huΩF hu_calm huG_rem C ⟨B, hB, A, hA, hEq⟩; subst hEq
    have hterm2 : ‖B (G u - G x - A (u - x))‖ ≤ (ε / 2) * ‖u - x‖ := by
      calc ‖B (G u - G x - A (u - x))‖ ≤ ‖B‖ * ‖G u - G x - A (u - x)‖ := B.le_opNorm _
        _ ≤ MH' * ((ε / (2 * (MH' + 1))) * ‖u - x‖) := mul_le_mul
            ((hMH (G u) huH B hB).trans (le_max_left _ _)) (huG_rem A hA)
            (norm_nonneg _) (le_max_right _ _)
        _ ≤ (MH' + 1) * ((ε / (2 * (MH' + 1))) * ‖u - x‖) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (ε / 2) * ‖u - x‖ := by field_simp [show MH' + 1 ≠ 0 by positivity]
    have hterm1 : ‖H (G u) - H (G x) - B (G u - G x)‖ ≤ (ε / 2) * ‖u - x‖ := by
      by_cases hGx : G u = G x
      · simp only [hGx, sub_self, map_zero, norm_zero]
        exact mul_nonneg (half_pos hε).le (norm_nonneg _)
      · calc ‖H (G u) - H (G x) - B (G u - G x)‖
            ≤ (ε / (2 * LG')) * ‖G u - G x‖ := huH_rem ⟨huΩF, hGx⟩ B hB
          _ ≤ (ε / (2 * LG')) * (LG * ‖u - x‖) := mul_le_mul_of_nonneg_left hu_calm hε₂.le
          _ ≤ (ε / (2 * LG')) * (LG' * ‖u - x‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_max_left LG 1) (norm_nonneg _)) hε₂.le
          _ = (ε / 2) * ‖u - x‖ := by field_simp [hLG'_pos.ne']
    have hsplit : (H ∘ G) u - (H ∘ G) x - (B.comp A) (u - x) =
        (H (G u) - H (G x) - B (G u - G x)) + B (G u - G x - A (u - x)) := by
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
    rw [hsplit]; exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Chain rule for $\Psi$-semismoothness on an open domain `ΩE`. -/
theorem IsPsiSemismoothAt.comp {F' F'' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
    {G : E → F'} {H : F' → F''}
    {ΨG : E → Set (E →L[ℝ] F')} {ΨH : F' → Set (F' →L[ℝ] F'')}
    {ΩE : Set E} (hΩE : IsOpen ΩE) {ΩF : Set F'} {x : E}
    (hH : IsPsiSemismoothAt H ΨH ΩF (G x)) (hG : IsPsiSemismoothAt G ΨG ΩE x)
    (hmaps : MapsTo G ΩE ΩF) :
    IsPsiSemismoothAt (H ∘ G) (fun u ↦ {C | ∃ B ∈ ΨH (G u), ∃ A ∈ ΨG u, C = B.comp A})
      ΩE x :=
  hH.comp_of_continuousAt hG (continuousAt_of_isPsiSemismoothAt hΩE hG)
    (eventually_nhdsWithin_of_forall fun _ hu ↦ hmaps hu)

/-- Pointwise convex hull preserves `IsPsiSemismoothAt`. -/
theorem IsPsiSemismoothAt.convexHull {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)}
    {Ω : Set E} {x : E} (h : IsPsiSemismoothAt Fmap Ψ Ω x) :
    IsPsiSemismoothAt Fmap (fun u ↦ convexHull ℝ (Ψ u)) Ω x := by
  classical
  obtain ⟨hx, hne, ⟨U, hU, M, hM⟩, hrem⟩ := h
  refine ⟨hx, Filter.mem_of_superset hne fun u hu ↦ hu.mono (subset_convexHull ℝ _), ?_,
    fun ε hε ↦ ?_⟩
  · refine ⟨U, hU, max M 0, fun u hu A hA ↦ ?_⟩
    have hsub : Ψ u ⊆ Metric.closedBall (0 : E →L[ℝ] F) (max M 0) := fun B hB ↦
      Metric.mem_closedBall.2 <|
        (dist_zero_right B).trans_le ((hM u hu B hB).trans (le_max_left _ _))
    simpa [Metric.mem_closedBall, dist_zero_right] using
      convexHull_min hsub (convex_closedBall (0 : E →L[ℝ] F) (max M 0)) hA
  · filter_upwards [hrem ε hε] with u hu A hA
    rw [mem_convexHull_iff_exists_fintype] at hA
    obtain ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩ := hA
    have hsum_eq : Fmap u - Fmap x - (∑ i : ι, w i • z i) (u - x) =
        ∑ i : ι, w i • (Fmap u - Fmap x - z i (u - x)) := by
      simp only [sum_apply, smul_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1,
        one_smul]
    rw [hsum_eq]
    calc ‖∑ i : ι, w i • (Fmap u - Fmap x - z i (u - x))‖
        ≤ ∑ i : ι, ‖w i • (Fmap u - Fmap x - z i (u - x))‖ := norm_sum_le _ _
      _ = ∑ i : ι, w i * ‖Fmap u - Fmap x - z i (u - x)‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw0 i)]
      _ ≤ ∑ i : ι, w i * (ε * ‖u - x‖) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu (z i) (hz i)) (hw0 i)
      _ = (∑ i : ι, w i) * (ε * ‖u - x‖) := (Finset.sum_mul _ _ _).symm
      _ = ε * ‖u - x‖ := by rw [hw1, one_mul]

/-- On normed spaces, `IsPsiSemismoothAt` is preserved under `mapClosure` when `Ω` is open and
`Fmap` is continuous on a neighborhood of `x`. -/
theorem IsPsiSemismoothAt.mapClosure
    {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)} {Ω : Set E} (hΩ : IsOpen Ω) {x : E}
    (hcont : ∀ᶠ u in 𝓝 x, ContinuousAt Fmap u) (h : IsPsiSemismoothAt Fmap Ψ Ω x) :
    IsPsiSemismoothAt Fmap (VariationalAnalysis.mapClosure Ψ) Ω x := by
  have hx : x ∈ Ω := h.1
  have hne : {u : E | (VariationalAnalysis.mapClosure Ψ u).Nonempty} ∈ 𝓝 x :=
    Filter.mem_of_superset h.2.1 fun u hu ↦ hu.mono (subset_mapClosure Ψ u)
  have hbdd : IsLocallyBoundedMapAt (VariationalAnalysis.mapClosure Ψ) x :=
    isLocallyBoundedMapAt_mapClosure h.2.2.1
  refine ⟨hx, hne, hbdd, fun ε hε ↦ ?_⟩
  by_contra hnot; obtain ⟨U₀, hU₀, M, hM⟩ := hbdd
  have hnhds : 𝓝[Ω \ {x}] x = 𝓝[≠] x := by
    rw [Set.sdiff_eq_compl_inter, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hΩ.mem_nhds hx))]
  rw [hnhds] at hnot
  let Sbad : Set E := {u : E | u ≠ x ∧
    ¬ ∀ A ∈ VariationalAnalysis.mapClosure Ψ u, ‖Fmap u - Fmap x - A (u - x)‖ ≤ ε * ‖u - x‖}
  have hbad_mem : x ∈ closure Sbad := by
    rw [mem_closure_iff_nhds]; intro V hV; by_contra hdisj; apply hnot
    filter_upwards [nhdsWithin_le_nhds hV, self_mem_nhdsWithin] with u huV hux
    by_contra hbad; exact hdisj ⟨u, huV, ⟨hux, hbad⟩⟩
  have : (𝓝[Sbad] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hbad_mem
  obtain ⟨u₀, hu₀⟩ := exists_seq_tendsto (𝓝[Sbad] x)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_nhdsWithin_iff.1 hu₀).2
  let u : ℕ → E := fun k ↦ u₀ (k + N₀)
  have hux : Tendsto u atTop (𝓝 x) :=
    (tendsto_nhdsWithin_iff.1 hu₀).1.comp (tendsto_add_atTop_nat N₀)
  have hux_ne : ∀ k, u k ≠ x := fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1
  have hu_prop : ∀ k, ∃ A ∈ VariationalAnalysis.mapClosure Ψ (u k),
      ε * ‖u k - x‖ < ‖Fmap (u k) - Fmap x - A (u k - x)‖ := fun k ↦ by
    have hk := (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2; push Not at hk; exact hk
  choose A hA_mem hA_lt using hu_prop
  have hrem_ev : ∀ᶠ v in 𝓝 x, v ∈ Ω \ {x} →
      ∀ B ∈ Ψ v, ‖Fmap v - Fmap x - B (v - x)‖ ≤ (ε / 8) * ‖v - x‖ :=
    eventually_nhdsWithin_iff.1 (h.2.2.2 (ε / 8) (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hux.eventually (Filter.inter_mem (hΩ.mem_nhds hx) (Filter.inter_mem hcont hrem_ev)))
  have hex_seq : ∀ k : ℕ, ∃ v : E, ∃ B : E →L[ℝ] F, B ∈ Ψ v ∧
      dist v (u (k + N)) < min (1 / ((k : ℝ) + 1))
        (min ‖u (k + N) - x‖ (min (ε / 4) (1 / 2) * ‖u (k + N) - x‖ / (max M 0 + 1))) ∧
      dist B (A (k + N)) < ε / 4 ∧
      ‖Fmap v - Fmap (u (k + N))‖ ≤ (ε / 4) * ‖u (k + N) - x‖ ∧ v ∈ Ω \ {x} := by
    intro k
    have hk_ux_pos : 0 < ‖u (k + N) - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hux_ne (k + N)))
    obtain ⟨huΩ, hcont_u, _⟩ := hN (k + N) (Nat.le_add_left N k)
    obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.mem_nhds_iff.1 (hΩ.mem_nhds huΩ)
    obtain ⟨r₂, hr₂, hr₂_ball⟩ := Metric.mem_nhds_iff.1
      (Metric.tendsto_nhds.1 hcont_u ((ε / 4) * ‖u (k + N) - x‖) (by positivity))
    set η : ℝ := min (min r₁ r₂) (min (1 / ((k : ℝ) + 1))
      (min (min (ε / 4) ‖u (k + N) - x‖)
        (min (ε / 4) (1 / 2) * ‖u (k + N) - x‖ / (max M 0 + 1))))
    have hη : 0 < η := lt_min (lt_min hr₁ hr₂)
      (lt_min (by positivity) (lt_min (lt_min (by positivity) hk_ux_pos) (by positivity)))
    obtain ⟨⟨v, B⟩, hvB_ball, hB_mem⟩ :=
      mem_closure_iff_nhds.1 (hA_mem (k + N)) _ (Metric.ball_mem_nhds (u (k + N), A (k + N)) hη)
    have hvu_dist : dist v (u (k + N)) < η :=
      (le_max_left (dist v (u (k + N))) (dist B (A (k + N)))).trans_lt
        ((Prod.dist_eq (x := (v, B)) (y := (u (k + N), A (k + N)))).symm.trans_lt
          (Metric.mem_ball.1 hvB_ball))
    have hBA_dist : dist B (A (k + N)) < η :=
      (le_max_right (dist v (u (k + N))) (dist B (A (k + N)))).trans_lt
        ((Prod.dist_eq (x := (v, B)) (y := (u (k + N), A (k + N)))).symm.trans_lt
          (Metric.mem_ball.1 hvB_ball))
    have hvu_lt :
        dist v (u (k + N)) < min (ε / 4) (1 / 2) * ‖u (k + N) - x‖ / (max M 0 + 1) :=
      hvu_dist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hF_diff : ‖Fmap v - Fmap (u (k + N))‖ ≤ (ε / 4) * ‖u (k + N) - x‖ := by
      have h1 : dist (Fmap v) (Fmap (u (k + N))) < (ε / 4) * ‖u (k + N) - x‖ :=
        hr₂_ball (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hvu_dist)
      rw [dist_eq_norm] at h1; exact h1.le
    by_cases hvx : v = x
    · exfalso; rw [hvx] at hvu_lt
      have h1 : ‖u (k + N) - x‖ < min (ε / 4) (1 / 2) * ‖u (k + N) - x‖ / (max M 0 + 1) := by
        rwa [dist_eq_norm, norm_sub_rev] at hvu_lt
      have h2 : min (ε / 4) (1 / 2) * ‖u (k + N) - x‖ / (max M 0 + 1) ≤
          (1 / 2) * ‖u (k + N) - x‖ :=
        (div_le_self (by positivity) (by linarith [le_max_right M 0])).trans
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
      linarith
    · exact ⟨v, B, hB_mem,
        hvu_dist.trans_le ((min_le_right _ _).trans
          (min_le_min le_rfl (min_le_min (min_le_right _ _) le_rfl))),
        hBA_dist.trans_le ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))),
        hF_diff,
        ⟨hr₁_ball (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hvu_dist),
          hvx⟩⟩
  choose v B hB_mem hv_dist hB_dist hF_diff hvΩ using hex_seq
  have hv_tendsto : Tendsto v atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt (half_pos hδ)
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.1
      (Metric.tendsto_nhds.1 (hux.comp (tendsto_add_atTop_nat N)) (δ / 2) (half_pos hδ))
    refine eventually_atTop.2 ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hvu : dist (v k) (u (k + N)) < δ / 2 := by
      have h1 := (hv_dist k).trans_le (min_le_left _ _)
      have h2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K₁ : ℝ) + 1) := by
        gcongr; exact (le_max_left _ _).trans hk
      exact h1.trans_le (h2.trans hK₁.le)
    exact (dist_triangle (v k) (u (k + N)) x).trans_lt
      ((add_lt_add hvu (hK₂ k ((le_max_right _ _).trans hk))).trans_eq (add_halves δ))
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hv_tendsto.eventually (Filter.inter_mem hU₀ hrem_ev))
  obtain ⟨hvU₀, hv_rem⟩ := hK K le_rfl
  have hBK_norm : ‖B K‖ ≤ max M 0 :=
    (hM (v K) hvU₀ (B K) (subset_mapClosure Ψ (v K) (hB_mem K))).trans (le_max_left _ _)
  have hBA_norm : ‖B K - A (K + N)‖ ≤ ε / 4 := by
    simpa [dist_eq_norm] using (hB_dist K).le
  have hvu_ux : ‖v K - u (K + N)‖ ≤ ‖u (K + N) - x‖ := by
    have h1 := (hv_dist K).le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [dist_eq_norm] at h1
  have hvu_div : ‖v K - u (K + N)‖ ≤ (ε / 4) * ‖u (K + N) - x‖ / (max M 0 + 1) := by
    have h1 : ‖v K - u (K + N)‖ ≤ min (ε / 4) (1 / 2) * ‖u (K + N) - x‖ / (max M 0 + 1) := by
      have h2 := (hv_dist K).le.trans ((min_le_right _ _).trans (min_le_right _ _))
      rwa [dist_eq_norm] at h2
    exact h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)) (by positivity))
  have hvx_le : ‖v K - x‖ ≤ 2 * ‖u (K + N) - x‖ := by
    calc ‖v K - x‖ = ‖(v K - u (K + N)) + (u (K + N) - x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖v K - u (K + N)‖ + ‖u (K + N) - x‖ := norm_add_le _ _
      _ ≤ ‖u (K + N) - x‖ + ‖u (K + N) - x‖ := add_le_add hvu_ux le_rfl
      _ = 2 * ‖u (K + N) - x‖ := by ring
  have ht1 : ‖Fmap (u (K + N)) - Fmap (v K)‖ ≤ (ε / 4) * ‖u (K + N) - x‖ :=
    norm_sub_rev (Fmap (u (K + N))) (Fmap (v K)) ▸ hF_diff K
  have ht2 : ‖Fmap (v K) - Fmap x - B K (v K - x)‖ ≤ (ε / 4) * ‖u (K + N) - x‖ :=
    (hv_rem (hvΩ K) (B K) (hB_mem K)).trans
      ((mul_le_mul_of_nonneg_left hvx_le (by positivity)).trans_eq (by ring))
  have ht3 : ‖B K (v K - u (K + N))‖ ≤ (ε / 4) * ‖u (K + N) - x‖ := by
    calc ‖B K (v K - u (K + N))‖ ≤ ‖B K‖ * ‖v K - u (K + N)‖ := (B K).le_opNorm _
      _ ≤ max M 0 * ((ε / 4) * ‖u (K + N) - x‖ / (max M 0 + 1)) :=
          mul_le_mul hBK_norm hvu_div (norm_nonneg _) (le_max_right M 0)
      _ ≤ (max M 0 + 1) * ((ε / 4) * ‖u (K + N) - x‖ / (max M 0 + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (ε / 4) * ‖u (K + N) - x‖ := by field_simp [show max M 0 + 1 ≠ 0 by positivity]
  have ht4 : ‖(B K - A (K + N)) (u (K + N) - x)‖ ≤ (ε / 4) * ‖u (K + N) - x‖ :=
    ((B K - A (K + N)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hBA_norm (norm_nonneg _))
  have hsplit : Fmap (u (K + N)) - Fmap x - A (K + N) (u (K + N) - x) =
      (Fmap (u (K + N)) - Fmap (v K)) + (Fmap (v K) - Fmap x - B K (v K - x)) +
        B K (v K - u (K + N)) + (B K - A (K + N)) (u (K + N) - x) := by
    simp only [sub_apply, map_sub]; abel
  refine (hA_lt (K + N)).not_ge ?_; rw [hsplit]
  calc ‖(Fmap (u (K + N)) - Fmap (v K)) + (Fmap (v K) - Fmap x - B K (v K - x)) +
          B K (v K - u (K + N)) + (B K - A (K + N)) (u (K + N) - x)‖
      ≤ ‖(Fmap (u (K + N)) - Fmap (v K)) + (Fmap (v K) - Fmap x - B K (v K - x)) +
          B K (v K - u (K + N))‖ + ‖(B K - A (K + N)) (u (K + N) - x)‖ := norm_add_le _ _
    _ ≤ (‖(Fmap (u (K + N)) - Fmap (v K)) + (Fmap (v K) - Fmap x - B K (v K - x))‖ +
          ‖B K (v K - u (K + N))‖) + ‖(B K - A (K + N)) (u (K + N) - x)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((‖Fmap (u (K + N)) - Fmap (v K)‖ + ‖Fmap (v K) - Fmap x - B K (v K - x)‖) +
          ‖B K (v K - u (K + N))‖) + ‖(B K - A (K + N)) (u (K + N) - x)‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ ((ε / 4 * ‖u (K + N) - x‖ + ε / 4 * ‖u (K + N) - x‖) +
          ε / 4 * ‖u (K + N) - x‖) + ε / 4 * ‖u (K + N) - x‖ := by linarith
    _ = ε * ‖u (K + N) - x‖ := by ring

/-- On normed spaces, `IsPsiSemismoothAt` is preserved under `mapConvClosure`. -/
theorem IsPsiSemismoothAt.mapConvClosure
    {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)} {Ω : Set E} (hΩ : IsOpen Ω) {x : E}
    (hcont : ∀ᶠ u in 𝓝 x, ContinuousAt Fmap u) (h : IsPsiSemismoothAt Fmap Ψ Ω x) :
    IsPsiSemismoothAt Fmap (VariationalAnalysis.mapConvClosure Ψ) Ω x :=
  (h.mapClosure hΩ hcont).convexHull

/-- On normed spaces, `IsPsiSemismoothOn` is preserved under `mapClosure`. -/
theorem IsPsiSemismoothOn.mapClosure
    {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)} {Ω : Set E} (hΩ : IsOpen Ω)
    (h : IsPsiSemismoothOn Fmap Ψ Ω) :
    IsPsiSemismoothOn Fmap (VariationalAnalysis.mapClosure Ψ) Ω :=
  fun x hx ↦ (h x hx).mapClosure hΩ
    (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun u hu ↦
      continuousAt_of_isPsiSemismoothAt hΩ (h u hu))

/-- On normed spaces, `IsPsiSemismoothOn` is preserved under `mapConvClosure`. -/
theorem IsPsiSemismoothOn.mapConvClosure
    {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)} {Ω : Set E} (hΩ : IsOpen Ω)
    (h : IsPsiSemismoothOn Fmap Ψ Ω) :
    IsPsiSemismoothOn Fmap (VariationalAnalysis.mapConvClosure Ψ) Ω :=
  fun x hx ↦ (h x hx).mapConvClosure hΩ
    (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun u hu ↦
      continuousAt_of_isPsiSemismoothAt hΩ (h u hu))

end Calculus

section WeakPsiSemismooth
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise directional (weak) $\Psi$-semismoothness of `Fmap : E → F` at `x ∈ Ω` with respect to
`Ψ`. -/
def IsWeaklyPsiSemismoothAt (Fmap : E → F) (Ψ : E → Set (E →L[ℝ] F)) (Ω : Set E) (x : E) : Prop :=
  x ∈ Ω ∧ {u | (Ψ u).Nonempty} ∈ 𝓝 x ∧ IsLocallyBoundedMapAt Ψ x ∧
    ∀ d : E, ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      x + t • d ∈ Ω → ∀ A ∈ Ψ (x + t • d), ‖Fmap (x + t • d) - Fmap x - t • A d‖ ≤ ε * t

/-- Definitional unfolding of `IsWeaklyPsiSemismoothAt`. -/
theorem isWeaklyPsiSemismoothAt_def (Fmap : E → F) (Ψ : E → Set (E →L[ℝ] F)) (Ω : Set E)
    (x : E) :
    IsWeaklyPsiSemismoothAt Fmap Ψ Ω x ↔
      x ∈ Ω ∧ {u | (Ψ u).Nonempty} ∈ 𝓝 x ∧ IsLocallyBoundedMapAt Ψ x ∧
        ∀ d : E, ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
          x + t • d ∈ Ω → ∀ A ∈ Ψ (x + t • d),
            ‖Fmap (x + t • d) - Fmap x - t • A d‖ ≤ ε * t := Iff.rfl

/-- Logical characterization of `IsWeaklyPsiSemismoothAt`. -/
@[simp, grind =] theorem isWeaklyPsiSemismoothAt_iff {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)}
    {Ω : Set E} {x : E} :
    IsWeaklyPsiSemismoothAt Fmap Ψ Ω x ↔
      x ∈ Ω ∧ {u | (Ψ u).Nonempty} ∈ 𝓝 x ∧ IsLocallyBoundedMapAt Ψ x ∧
        ∀ d : E, ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
          x + t • d ∈ Ω → ∀ A ∈ Ψ (x + t • d),
            ‖Fmap (x + t • d) - Fmap x - t • A d‖ ≤ ε * t := Iff.rfl

/-- Domain-level directional (weak) $\Psi$-semismoothness of `Fmap : E → F` on `Ω`. -/
def IsWeaklyPsiSemismoothOn (Fmap : E → F) (Ψ : E → Set (E →L[ℝ] F)) (Ω : Set E) : Prop :=
  ∀ x ∈ Ω, IsWeaklyPsiSemismoothAt Fmap Ψ Ω x

/-- Definitional unfolding of `IsWeaklyPsiSemismoothOn`. -/
theorem isWeaklyPsiSemismoothOn_def (Fmap : E → F) (Ψ : E → Set (E →L[ℝ] F)) (Ω : Set E) :
    IsWeaklyPsiSemismoothOn Fmap Ψ Ω ↔ ∀ x ∈ Ω, IsWeaklyPsiSemismoothAt Fmap Ψ Ω x := Iff.rfl

/-- Logical characterization of `IsWeaklyPsiSemismoothOn`. -/
@[simp, grind =] theorem isWeaklyPsiSemismoothOn_iff {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)}
    {Ω : Set E} :
    IsWeaklyPsiSemismoothOn Fmap Ψ Ω ↔ ∀ x ∈ Ω, IsWeaklyPsiSemismoothAt Fmap Ψ Ω x := Iff.rfl

/-- Every $\Psi$-semismooth mapping at `x ∈ Ω` is directionally (weakly) $\Psi$-semismooth at
`x ∈ Ω`. -/
theorem IsPsiSemismoothAt.isWeaklyPsiSemismoothAt {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)}
    {Ω : Set E} {x : E} (h : IsPsiSemismoothAt Fmap Ψ Ω x) :
    IsWeaklyPsiSemismoothAt Fmap Ψ Ω x := by
  obtain ⟨hx, hne, hbdd, hrem⟩ := h
  refine ⟨hx, hne, hbdd, fun d ε hε ↦ ?_⟩
  by_cases hd : d = 0
  · subst hd
    filter_upwards [self_mem_nhdsWithin] with t ht _ _ _
    simp only [smul_zero, add_zero, sub_self, map_zero, norm_zero]
    exact mul_nonneg hε.le (Set.mem_Ioi.1 ht).le
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd
    have ht_cont : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have h1 : ContinuousAt (fun _ : ℝ ↦ x) 0 := continuousAt_const
      have h2 : ContinuousAt (fun t : ℝ ↦ t • d) 0 :=
        (continuousAt_id : ContinuousAt id (0 : ℝ)).smul continuousAt_const
      have ht0 : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] (0 : ℝ)) (𝓝 (x + (0 : ℝ) • d)) :=
        (h1.add h2).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      rwa [zero_smul, add_zero] at ht0
    have ht_ne : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • d ≠ x := by
      filter_upwards [self_mem_nhdsWithin] with t ht hEq
      have h0 : t • d = 0 := by simpa using congrArg (fun z : E ↦ z - x) hEq
      rcases smul_eq_zero.1 h0 with ht0 | hd0
      · exact (Set.mem_Ioi.1 ht).ne' ht0
      · exact hd hd0
    have ht_tendsto : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] (0 : ℝ)) (𝓝[≠] x) :=
      tendsto_nhdsWithin_iff.2 ⟨ht_cont, ht_ne⟩
    have hev_rem : ∀ᶠ u in 𝓝[≠] x, u ∈ Ω \ {x} →
        ∀ A ∈ Ψ u, ‖Fmap u - Fmap x - A (u - x)‖ ≤ (ε / ‖d‖) * ‖u - x‖ :=
      nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 (hrem (ε / ‖d‖) (div_pos hε hd_pos)))
    filter_upwards [self_mem_nhdsWithin, ht_ne, ht_tendsto.eventually hev_rem]
      with t ht ht_ne' htu huΩ A hA
    have ht_pos : 0 < t := Set.mem_Ioi.1 ht
    have hnorm : ‖t • d‖ = t * ‖d‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hsub := htu ⟨huΩ, ht_ne'⟩ A hA
    rw [add_sub_cancel_left, map_smul, hnorm] at hsub
    have hdiv : (ε / ‖d‖) * (t * ‖d‖) = ε * t := by field_simp [hd_pos.ne']
    exact hsub.trans_eq hdiv

/-- Every $\Psi$-semismooth mapping on `Ω` is directionally (weakly) $\Psi$-semismooth on `Ω`. -/
theorem IsPsiSemismoothOn.isWeaklyPsiSemismoothOn {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)}
    {Ω : Set E} (h : IsPsiSemismoothOn Fmap Ψ Ω) :
    IsWeaklyPsiSemismoothOn Fmap Ψ Ω :=
  fun x hx ↦ (h x hx).isWeaklyPsiSemismoothAt

end WeakPsiSemismooth

end VariationalAnalysis
