module

public import PaperLib.Analysis.Analytic.WhitneyApproximation
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Strong

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Jet
import TauCeti.Geometry.Manifold.ContMDiffMap.WeakWhitney.Basic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Strong Whitney Stability, Compact-Support Continuity, and Global Smooth Density

Reusable manifold and normed-space API for `ContMDiffMap.manifoldStrongWhitneyTopology` and
`ContMDiffMap.StrongCkControl`:

1. **Model-space derivative evaluation**: rewriting `chartIteratedFDeriv` and
   `StrongCkControl.mem_ball` on normed spaces directly in terms of `iteratedFDeriv`.
2. **Locally finite openness criteria**: assembling global `StrongCkControl` balls from
   compact chartwise stability bounds, giving `IsOpen` criteria for universal properties in
   `manifoldStrongWhitneyTopology` on σ-compact Hausdorff manifolds and normed spaces.
3. **Compact-support perturbation continuity & translation**: maps agreeing outside a compact
   set vary continuously in `manifoldStrongWhitneyTopology` under joint `C^k` continuity, and
   translations `g ↦ g + h` are continuous.
4. **Global `C^∞` / analytic density at finite order**: for finite-dimensional real normed
   spaces `E, F` and every regularity `r : ℕ∞ω`, `AnalyticOnNhd` and `C^∞` maps are dense in
   `C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯` under `manifoldStrongWhitneyTopology`.
5. **Globally positive decaying smooth multipliers**: constructing `φ ∈ C^∞(E, ℝ)` with
   `∀ x, 0 < φ x` whose derivatives up to order `k` are dominated by an arbitrary positive
   continuous envelope (yielding global `StrongCkControl` perturbation containment for smooth
   families modulated by `φ`), together with positivity openness and examples on `ℝ → ℝ`.

## Main declarations

- `ContMDiffMap.chartIteratedFDeriv_modelSpace_apply`
- `ContMDiffMap.StrongCkControl.mem_ball_modelSpace_iff`
- `ContMDiffMap.StrongCkControl.mem_ball_modelSpace_image_iff`
- `ContMDiffMap.exists_strongCkControl_ball_subset_of_locally_open`
- `ContMDiffMap.isOpen_setOf_forall_manifoldStrongWhitney_of_compact_open`
- `ContMDiffMap.isOpen_setOf_forall_modelSpace_manifoldStrongWhitney_of_compact_open`
- `ContMDiffMap.StrongCkControl.exists_continuous_pos_lt`
- `ContMDiffMap.continuous_add_const_manifoldStrongWhitney`
- `ContMDiffMap.continuous_const_add_manifoldStrongWhitney`
- `ContMDiffMap.exists_pos_forall_mem_ball_of_eqOn_compl_compact`
- `ContMDiffMap.continuousAt_manifoldStrongWhitney_of_eqOn_compl_compact`
- `ContMDiffMap.dense_setOf_analyticOnNhd_modelSpace_manifoldStrongWhitney`
- `ContMDiffMap.dense_setOf_contMDiff_infty_modelSpace_manifoldStrongWhitney`
- `ContMDiffMap.exists_contDiff_pos_norm_iteratedFDeriv_lt`
- `ContMDiffMap.exists_contDiff_pos_smul_mem_strongCkControl_ball`
- `ContMDiffMap.isOpen_setOf_pos_modelSpace_manifoldStrongWhitney`
- `ContMDiffMap.isOpen_setOf_pos_manifoldStrongWhitney_real`
- `ContMDiffMap.exists_contDiff_pos_norm_iteratedFDeriv_lt_inv_one_add_sq_real`
-/

public section

open Filter Function Set Topology Metric
open scoped ContDiff Manifold TauCeti.ManifoldStrongWhitney

namespace ContMDiffMap

/-! ### 1. Model-space chart derivative and `StrongCkControl` evaluation -/

section ModelSpaceBridge

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {r : ℕ∞ω}

/-- On a normed space with its identity model `𝓘(𝕜, E)`, `chartIteratedFDeriv` evaluates to the
ordinary `iteratedFDeriv 𝕜` on `E`. -/
theorem chartIteratedFDeriv_modelSpace_apply
    (f : C^r⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯) (x : E) (m : ℕ) (hm : m ≤ r)
    (y : (extChartAt 𝓘(𝕜, E) x).target) :
    chartIteratedFDeriv f x m hm y = iteratedFDeriv 𝕜 m f (y : E) :=
  (chartIteratedFDeriv_self_apply f x m hm y).trans
    (ContMDiffMap.iteratedFDerivContinuousMap_apply f m hm y)

/-- On a normed space `E`, membership in `(c : StrongCkControl 𝓘(𝕜, E) E r).ball f` reduces
directly to uniform bounds on `‖iteratedFDeriv 𝕜 m (fun y ↦ g y - f y) z‖` over `c.compact i`
for all `m ≤ c.order`. -/
theorem StrongCkControl.mem_ball_modelSpace_iff
    {c : StrongCkControl 𝓘(𝕜, E) E r} {f g : C^r⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯} :
    g ∈ c.ball f ↔
      ∀ i (m : ℕ), m ≤ c.order → ∀ z : E, (∃ hz : z ∈ (extChartAt 𝓘(𝕜, E) (c.center i)).target,
        (⟨z, hz⟩ : (extChartAt 𝓘(𝕜, E) (c.center i)).target) ∈ c.compact i) →
        ‖iteratedFDeriv 𝕜 m (fun y ↦ g y - f y) z‖ < c.tolerance i := by
  rw [StrongCkControl.mem_ball_iff_forall_norm_sub_lt]
  constructor
  · intro h i m hm z ⟨hz, hzc⟩
    have hi := h i m hm ⟨z, hz⟩ hzc
    rw [chartIteratedFDeriv_modelSpace_apply g (c.center i) m _ ⟨z, hz⟩,
      chartIteratedFDeriv_modelSpace_apply f (c.center i) m _ ⟨z, hz⟩,
      ← iteratedFDeriv_sub_apply
        ((g.contMDiff.contDiff.contDiffAt).of_le ((Nat.cast_le.mpr hm).trans c.order_le))
        ((f.contMDiff.contDiff.contDiffAt).of_le ((Nat.cast_le.mpr hm).trans c.order_le))] at hi
    exact hi
  · intro h i m hm z hzc
    rw [chartIteratedFDeriv_modelSpace_apply g (c.center i) m _ z,
      chartIteratedFDeriv_modelSpace_apply f (c.center i) m _ z,
      ← iteratedFDeriv_sub_apply
        ((g.contMDiff.contDiff.contDiffAt).of_le ((Nat.cast_le.mpr hm).trans c.order_le))
        ((f.contMDiff.contDiff.contDiffAt).of_le ((Nat.cast_le.mpr hm).trans c.order_le))]
    exact h i m hm z.1 ⟨z.2, hzc⟩

/-- Simplified model-space membership characterization using a compact set in `E` directly via
`Subtype.val '' (c.compact i : Set _)`. -/
theorem StrongCkControl.mem_ball_modelSpace_image_iff
    {c : StrongCkControl 𝓘(𝕜, E) E r} {f g : C^r⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯} :
    g ∈ c.ball f ↔
      ∀ i (m : ℕ), m ≤ c.order →
        ∀ z ∈ (Subtype.val '' (c.compact i : Set (extChartAt 𝓘(𝕜, E) (c.center i)).target)),
          ‖iteratedFDeriv 𝕜 m (fun y ↦ g y - f y) z‖ < c.tolerance i := by
  rw [StrongCkControl.mem_ball_modelSpace_iff]
  constructor
  · rintro h i m hm _ ⟨⟨z, hz⟩, hzc, rfl⟩
    exact h i m hm z ⟨hz, hzc⟩
  · intro h i m hm z ⟨hz, hzc⟩
    exact h i m hm z ⟨⟨z, hz⟩, hzc, rfl⟩

end ModelSpaceBridge

/-! ### 2. Locally finite openness criteria and continuous tolerance extraction -/

section LocallyFiniteOpenness

/-- **Strong Whitney local-to-global neighborhood lemma.** On a locally compact, σ-compact,
Hausdorff `C^r` manifold `M`, if at a map `f` a pointwise property `P : _ → M → Prop` is preserved
on every compact chart set `(extChartAt I x).symm '' K` within some positive `C^k`-seminorm ball
around `f` (`k ≤ r`), then `f` has a `StrongCkControl` ball of order `k` on which `∀ y, P g y`
holds globally. -/
theorem exists_strongCkControl_ball_subset_of_locally_open
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] [LocallyCompactSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [SigmaCompactSpace M] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {r : ℕ∞ω} [IsManifold I r M]
    {k : ℕ} (hk : (k : ℕ∞ω) ≤ r)
    (P : C^r⟮I, M; 𝓘(𝕜, F), F⟯ → M → Prop)
    (f : C^r⟮I, M; 𝓘(𝕜, F), F⟯)
    (hloc : ∀ (x : M) (K : TopologicalSpace.Compacts (extChartAt I x).target),
      ∃ (ε : ℝ) (hε : 0 < ε), ∀ g : C^r⟮I, M; 𝓘(𝕜, F), F⟯,
        g ∈ (StrongCkControl.single x K k hk hε).ball f →
        ∀ y ∈ (extChartAt I x).symm '' (Subtype.val '' (K : Set (extChartAt I x).target)),
          P g y) :
    ∃ c : StrongCkControl I M r, c.order = k ∧
      ∀ g ∈ c.ball f, ∀ y : M, P g y := by
  obtain ⟨α, center, K, hlf, hcover⟩ :=
    TauCeti.exists_locallyFinite_compact_extChartAt_cover (I := I) (M := M)
  choose ε hε_pos hε_stab using fun i : α ↦ hloc (center i) (K i)
  let c : StrongCkControl I M r :=
    { ι := α
      center := center
      compact := K
      order := k
      order_le := hk
      tolerance := ε
      tolerance_pos := hε_pos
      locallyFinite := hlf }
  refine ⟨c, rfl, fun g hg y ↦ ?_⟩
  have hy_mem : y ∈ ⋃ i, (extChartAt I (center i)).symm ''
      (Subtype.val '' (K i : Set (extChartAt I (center i)).target)) := by
    rw [hcover]
    exact Set.mem_univ y
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy_mem
  have hsingle : g ∈ (StrongCkControl.single (center i) (K i) k hk (hε_pos i)).ball f := by
    rw [StrongCkControl.ball_single, Seminorm.mem_ball]
    exact StrongCkControl.mem_ball.mp hg i
  exact hε_stab i g hsingle y hi

/-- Openness criterion in `ContMDiffMap.manifoldStrongWhitneyTopology`: if every `f` with
`∀ y, P f y` satisfies local `C^k`-stability on every compact chart set, then `{f | ∀ y, P f y}`
is open in the strong Whitney topology. -/
theorem isOpen_setOf_forall_manifoldStrongWhitney_of_compact_open
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] [LocallyCompactSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [SigmaCompactSpace M] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {r : ℕ∞ω} [IsManifold I r M]
    {k : ℕ} (hk : (k : ℕ∞ω) ≤ r)
    (P : C^r⟮I, M; 𝓘(𝕜, F), F⟯ → M → Prop)
    (hloc : ∀ f : C^r⟮I, M; 𝓘(𝕜, F), F⟯, (∀ y, P f y) →
      ∀ (x : M) (K : TopologicalSpace.Compacts (extChartAt I x).target),
        ∃ (ε : ℝ) (hε : 0 < ε), ∀ g : C^r⟮I, M; 𝓘(𝕜, F), F⟯,
          g ∈ (StrongCkControl.single x K k hk hε).ball f →
          ∀ y ∈ (extChartAt I x).symm '' (Subtype.val '' (K : Set (extChartAt I x).target)),
            P g y) :
    @IsOpen C^r⟮I, M; 𝓘(𝕜, F), F⟯ manifoldStrongWhitneyTopology
      {f : C^r⟮I, M; 𝓘(𝕜, F), F⟯ | ∀ y, P f y} := by
  let _ : TopologicalSpace C^r⟮I, M; 𝓘(𝕜, F), F⟯ := manifoldStrongWhitneyTopology
  refine isOpen_iff_mem_nhds.mpr fun f hf ↦ ?_
  obtain ⟨c, _, hc⟩ := exists_strongCkControl_ball_subset_of_locally_open hk P f (hloc f hf)
  exact mem_nhds_manifoldStrongWhitney_iff.mpr ⟨c, hc⟩

/-- Normed-space openness criterion in `ContMDiffMap.manifoldStrongWhitneyTopology`: on a
finite-dimensional normed space `E`, if at every `f` satisfying `∀ z, P f z`, every compact subset
`K ⊆ E` admits `ε > 0` such that uniform `C^k`-closeness within `ε` on `K` preserves `P g` on `K`,
then `{f | ∀ z, P f z}` is open in `manifoldStrongWhitneyTopology`. -/
theorem isOpen_setOf_forall_modelSpace_manifoldStrongWhitney_of_compact_open
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ∞ω} {k : ℕ} (hk : (k : ℕ∞ω) ≤ r)
    (P : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ → E → Prop)
    (hloc : ∀ f : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯, (∀ z, P f z) →
      ∀ K : Set E, IsCompact K → ∃ ε : ℝ, 0 < ε ∧
        ∀ g : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯,
          (∀ z ∈ K, ∀ m ≤ k, ‖iteratedFDeriv ℝ m (fun y ↦ g y - f y) z‖ < ε) →
          ∀ z ∈ K, P g z) :
    @IsOpen C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ manifoldStrongWhitneyTopology
      {f : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ | ∀ z, P f z} := by
  refine isOpen_setOf_forall_manifoldStrongWhitney_of_compact_open hk P fun f hf x K ↦ ?_
  let K_E : Set E := Subtype.val '' (K : Set (extChartAt 𝓘(ℝ, E) x).target)
  have hK_cpt : IsCompact K_E := K.isCompact.image continuous_subtype_val
  obtain ⟨ε, hε, hstab⟩ := hloc f hf K_E hK_cpt
  refine ⟨ε, hε, fun g hg y hy ↦ ?_⟩
  have hmem : g ∈ (chartCkSeminorm x K k hk).ball f ε := by
    rwa [← StrongCkControl.ball_single x K k hk hε f]
  have hball : ∀ z ∈ K_E, ∀ m ≤ k, ‖iteratedFDeriv ℝ m (fun w ↦ g w - f w) z‖ < ε := by
    intro z hz m hm
    obtain ⟨w, hw, rfl⟩ := hz
    have hsub := (mem_ball_chartCkSeminorm_iff x K k hk f g hε).mp hmem m hm w hw
    rw [chartIteratedFDeriv_modelSpace_apply g x m _ w,
      chartIteratedFDeriv_modelSpace_apply f x m _ w,
      ← iteratedFDeriv_sub_apply
        ((g.contMDiff.contDiff.contDiffAt).of_le ((Nat.cast_le.mpr hm).trans hk))
        ((f.contMDiff.contDiff.contDiffAt).of_le ((Nat.cast_le.mpr hm).trans hk))] at hsub
    exact hsub
  have hy_KE : y ∈ K_E := by
    simpa [K_E, extChartAt_model_space_eq_id] using hy
  exact hstab g hball y hy_KE

/-- Given a `StrongCkControl` on a finite-dimensional real normed space `E`, extract a globally
positive continuous function `δ : C(E, ℝ)` bounded strictly below `c.tolerance i` on every
`c.compact i`. -/
theorem StrongCkControl.exists_continuous_pos_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ∞ω} (c : StrongCkControl 𝓘(ℝ, E) E r) :
    ∃ δ : C(E, ℝ), (∀ x, 0 < δ x) ∧
      ∀ i, ∀ x ∈ (Subtype.val '' (c.compact i : Set (extChartAt 𝓘(ℝ, E) (c.center i)).target)),
        δ x < c.tolerance i := by
  let A : c.ι → Set E := fun i ↦ Subtype.val ''
    (c.compact i : Set (extChartAt 𝓘(ℝ, E) (c.center i)).target)
  have hA_lf : LocallyFinite A := by
    simpa [A, extChartAt_model_space_eq_id] using c.locallyFinite
  have hA_closed (i : c.ι) : IsClosed (A i) :=
    ((c.compact i).isCompact.image continuous_subtype_val).isClosed
  exact hA_lf.exists_continuous_pos_lt hA_closed (fun _ ↦ continuousOn_const)
    fun i _ _ ↦ c.tolerance_pos i

end LocallyFiniteOpenness

/-! ### 3. Translations and compact-support perturbation continuity -/

section CompactSupportContinuity

/-- Translating on the right by a fixed map `h` preserves every `StrongCkControl` ball and is
therefore continuous in `manifoldStrongWhitneyTopology`. -/
theorem continuous_add_const_manifoldStrongWhitney
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {r : ℕ∞ω} [IsManifold I r M]
    (h : C^r⟮I, M; 𝓘(𝕜, F), F⟯) :
    @Continuous C^r⟮I, M; 𝓘(𝕜, F), F⟯ C^r⟮I, M; 𝓘(𝕜, F), F⟯
      manifoldStrongWhitneyTopology manifoldStrongWhitneyTopology
      (fun g : C^r⟮I, M; 𝓘(𝕜, F), F⟯ ↦ g + h) := by
  let _ : TopologicalSpace C^r⟮I, M; 𝓘(𝕜, F), F⟯ := manifoldStrongWhitneyTopology
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, tendsto_iff_forall_eventually_mem]
  intro U hU
  obtain ⟨c, hc_sub⟩ := mem_nhds_manifoldStrongWhitney_iff.mp hU
  refine mem_of_superset (mem_nhds_manifoldStrongWhitney_iff.mpr ⟨c, Subset.rfl⟩) fun g hg ↦ ?_
  refine hc_sub ?_
  rw [StrongCkControl.mem_ball] at hg ⊢
  intro i
  simpa only [add_sub_add_right_eq_sub] using hg i

/-- Left translation `g ↦ h + g` is continuous in `manifoldStrongWhitneyTopology`. -/
theorem continuous_const_add_manifoldStrongWhitney
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {r : ℕ∞ω} [IsManifold I r M]
    (h : C^r⟮I, M; 𝓘(𝕜, F), F⟯) :
    @Continuous C^r⟮I, M; 𝓘(𝕜, F), F⟯ C^r⟮I, M; 𝓘(𝕜, F), F⟯
      manifoldStrongWhitneyTopology manifoldStrongWhitneyTopology
      (fun g : C^r⟮I, M; 𝓘(𝕜, F), F⟯ ↦ h + g) := by
  let _ : TopologicalSpace C^r⟮I, M; 𝓘(𝕜, F), F⟯ := manifoldStrongWhitneyTopology
  simpa only [add_comm h] using continuous_add_const_manifoldStrongWhitney h

private lemma iteratedFDeriv_comp_add_left {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) (a : E) (n : ℕ) :
    iteratedFDeriv 𝕜 n (fun x ↦ f (a + x)) = fun x ↦ iteratedFDeriv 𝕜 n f (a + x) := by
  induction n with
  | zero => ext x v; simp
  | succ n ih =>
    ext x v
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    simp [ih, fderiv_comp_add_left]

private lemma iteratedFDeriv_prod_inr_apply {E_A E F : Type*}
    [NormedAddCommGroup E_A] [NormedSpace ℝ E_A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : E_A × E → F} {k : ℕ} (hH : ContDiff ℝ k H) (a : E_A) (x : E) :
    ∀ m ≤ k, iteratedFDeriv ℝ m (fun y ↦ H (a, y)) x =
      (iteratedFDeriv ℝ m H (a, x)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ E_A E) := by
  intro m hm
  let inrL : E →L[ℝ] E_A × E := ContinuousLinearMap.inr ℝ E_A E
  have hcomp_eq : (fun y ↦ H (a, y)) = (fun z : E_A × E ↦ H ((a, 0) + z)) ∘ inrL := by
    funext y
    simp [inrL]
  have hadd : ContDiff ℝ m (fun z : E_A × E ↦ H ((a, 0) + z)) :=
    (hH.of_le (by exact_mod_cast hm)).comp (contDiff_const.add contDiff_id)
  rw [hcomp_eq, inrL.iteratedFDeriv_comp_right hadd x le_rfl, iteratedFDeriv_comp_add_left]
  simp [inrL]

/-- **Compact-support ball containment in `manifoldStrongWhitneyTopology`.** On a real normed
space `E`, if a family `G : E_A → C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯` satisfies
`G a = G a₀` outside a compact set `K ⊆ E` and `(a, x) ↦ G a x` is jointly `C^{c.order}` on
`E_A × E`, then `G a ∈ c.ball (G a₀)` for all `a` in an open ball around `a₀`. -/
theorem exists_pos_forall_mem_ball_of_eqOn_compl_compact
    {E_A E F : Type*}
    [NormedAddCommGroup E_A] [NormedSpace ℝ E_A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ∞ω} {G : E_A → C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯}
    (c : StrongCkControl 𝓘(ℝ, E) E r)
    (hG : ContDiff ℝ c.order (fun p : E_A × E ↦ G p.1 p.2))
    {a₀ : E_A} {K : Set E} (hK : IsCompact K)
    (heq : ∀ a : E_A, Set.EqOn (G a) (G a₀) Kᶜ) :
    ∃ δ > 0, ∀ a ∈ Metric.ball a₀ δ, G a ∈ c.ball (G a₀) := by
  classical
  let A : c.ι → Set E := fun i ↦ Subtype.val ''
    (c.compact i : Set (extChartAt 𝓘(ℝ, E) (c.center i)).target)
  have hA_lf : LocallyFinite A := by
    simpa [A, extChartAt_model_space_eq_id] using c.locallyFinite
  have hfin : {i : c.ι | (A i ∩ K).Nonempty}.Finite := by
    obtain ⟨W, hW_nhds, hW_fin⟩ := hA_lf.exists_mem_nhdsSet_finite hK
    refine hW_fin.subset fun i ⟨x, hxA, hxK⟩ ↦ ?_
    exact ⟨x, hxA, subset_of_mem_nhdsSet hW_nhds hxK⟩
  let S : Finset c.ι := hfin.toFinset
  have h_joint (m : ℕ) (hm : m ≤ c.order) :
      Continuous (fun p : E_A × E ↦ iteratedFDeriv ℝ m (fun y ↦ G p.1 y) p.2) := by
    have heq_f : (fun p : E_A × E ↦ iteratedFDeriv ℝ m (fun y ↦ G p.1 y) p.2) =
        fun p : E_A × E ↦
          (iteratedFDeriv ℝ m (fun q : E_A × E ↦ G q.1 q.2) p).compContinuousLinearMap
            (fun _ ↦ ContinuousLinearMap.inr ℝ E_A E) :=
      funext fun p ↦ iteratedFDeriv_prod_inr_apply hG p.1 p.2 m hm
    rw [heq_f]
    have hc_deriv : Continuous (fun p : E_A × E ↦
        iteratedFDeriv ℝ m (fun q : E_A × E ↦ G q.1 q.2) p) :=
      hG.continuous_iteratedFDeriv (by exact_mod_cast hm)
    let compL : ((E_A × E) [×m]→L[ℝ] F) →L[ℝ] (E [×m]→L[ℝ] F) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inr ℝ E_A E)
    exact compL.continuous.comp hc_deriv
  have hS_ball (i : c.ι) :
      ∃ δ > 0, ∀ a ∈ Metric.ball a₀ δ, ∀ m ≤ c.order, ∀ z ∈ A i,
        ‖iteratedFDeriv ℝ m (fun y ↦ G a y - G a₀ y) z‖ < c.tolerance i := by
    have hA_cpt : IsCompact (A i) := (c.compact i).isCompact.image continuous_subtype_val
    have h_diff_cont (m : Fin (c.order + 1)) :
        Continuous (fun p : E_A × E ↦
          ‖iteratedFDeriv ℝ m.1 (fun y ↦ G p.1 y - G a₀ y) p.2‖) := by
      have hm_le : m.1 ≤ c.order := Nat.lt_succ_iff.mp m.2
      have h1 := h_joint m.1 hm_le
      have h2 : Continuous (fun p : E_A × E ↦ iteratedFDeriv ℝ m.1 (fun y ↦ G a₀ y) p.2) :=
        h1.comp (continuous_const.prodMk continuous_snd)
      refine (h1.sub h2).norm.congr fun p ↦ ?_
      change ‖iteratedFDeriv ℝ m.1 (G p.1) p.2 - iteratedFDeriv ℝ m.1 (G a₀) p.2‖ =
        ‖iteratedFDeriv ℝ m.1 (fun y ↦ G p.1 y - G a₀ y) p.2‖
      rw [show (fun y ↦ G p.1 y - G a₀ y) = (G p.1 : E → F) - (G a₀ : E → F) from rfl,
        iteratedFDeriv_sub_apply
          (((G p.1).contMDiff.contDiff.contDiffAt).of_le ((Nat.cast_le.mpr hm_le).trans c.order_le))
          (((G a₀).contMDiff.contDiff.contDiffAt).of_le ((Nat.cast_le.mpr hm_le).trans c.order_le))]
    have hopen (m : Fin (c.order + 1)) :
        IsOpen {p : E_A × E |
          ‖iteratedFDeriv ℝ m.1 (fun y ↦ G p.1 y - G a₀ y) p.2‖ < c.tolerance i} :=
      isOpen_lt (h_diff_cont m) continuous_const
    have hfin_open : IsOpen (⋂ m : Fin (c.order + 1),
        {p : E_A × E |
          ‖iteratedFDeriv ℝ m.1 (fun y ↦ G p.1 y - G a₀ y) p.2‖ < c.tolerance i}) :=
      isOpen_iInter_of_finite hopen
    have hsub : ({a₀} : Set E_A) ×ˢ A i ⊆ ⋂ m : Fin (c.order + 1),
        {p : E_A × E |
          ‖iteratedFDeriv ℝ m.1 (fun y ↦ G p.1 y - G a₀ y) p.2‖ < c.tolerance i} := by
      rintro ⟨a, z⟩ ⟨ha, _⟩
      have ha_eq : a = a₀ := Set.mem_singleton_iff.mp ha
      refine Set.mem_iInter.mpr fun m ↦ ?_
      have hzero : iteratedFDeriv ℝ m.1 (fun _ : E ↦ (0 : F)) z = 0 := by ext; simp
      rw [Set.mem_ofPred_eq, ha_eq,
        show (fun y ↦ G a₀ y - G a₀ y) = fun _ ↦ (0 : F) by ext; simp, hzero, norm_zero]
      exact c.tolerance_pos i
    obtain ⟨U, V, hUo, _, ha₀U, hAV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton hA_cpt hfin_open hsub
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hUo a₀ (ha₀U rfl)
    refine ⟨δ, hδ_pos, fun a ha m hm z hz ↦ ?_⟩
    exact Set.mem_iInter.mp (hUV (Set.mk_mem_prod (hδ_sub ha) (hAV hz)))
      ⟨m, Nat.lt_succ_of_le hm⟩
  choose δ hδ_pos hδ_spec using hS_ball
  have hnotS (i : c.ι) (hiS : i ∉ S) (a : E_A) (m : ℕ) (z : E) (hz : z ∈ A i) :
      ‖iteratedFDeriv ℝ m (fun y ↦ G a y - G a₀ y) z‖ < c.tolerance i := by
    have hdisj : Disjoint (A i) K := Set.disjoint_left.mpr fun w hwA hwK ↦
      hiS (hfin.mem_toFinset.mpr ⟨w, hwA, hwK⟩)
    have hzKc : z ∈ Kᶜ := Set.disjoint_left.mp hdisj hz
    have hev : (fun y ↦ G a y - G a₀ y) =ᶠ[𝓝 z] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzKc] with y hy
      simp [heq a hy]
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds,
      show iteratedFDeriv ℝ m (0 : E → F) z = 0 by ext; simp, norm_zero]
    exact c.tolerance_pos i
  by_cases hS : S.Nonempty
  · refine ⟨S.inf' hS δ, (Finset.lt_inf'_iff hS).mpr fun i _ ↦ hδ_pos i, fun a ha ↦ ?_⟩
    rw [StrongCkControl.mem_ball_modelSpace_image_iff]
    intro i m hm z hz
    by_cases hiS : i ∈ S
    · exact hδ_spec i a (Metric.ball_subset_ball (Finset.inf'_le δ hiS) ha) m hm z hz
    · exact hnotS i hiS a m z hz
  · refine ⟨1, one_pos, fun a _ ↦ ?_⟩
    rw [StrongCkControl.mem_ball_modelSpace_image_iff]
    intro i m _ z hz
    exact hnotS i (fun hi ↦ hS ⟨i, hi⟩) a m z hz

/-- A family `G : E_A → C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯` agreeing with `G a₀` outside a compact
set `K ⊆ E` and jointly `C^r` on `E_A × E` is continuous at `a₀` in
`manifoldStrongWhitneyTopology`. -/
theorem continuousAt_manifoldStrongWhitney_of_eqOn_compl_compact
    {E_A E F : Type*}
    [NormedAddCommGroup E_A] [NormedSpace ℝ E_A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ∞ω} {G : E_A → C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯}
    (hG : ContDiff ℝ r (fun p : E_A × E ↦ G p.1 p.2))
    {a₀ : E_A} {K : Set E} (hK : IsCompact K)
    (heq : ∀ a : E_A, Set.EqOn (G a) (G a₀) Kᶜ) :
    @ContinuousAt E_A C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ _ manifoldStrongWhitneyTopology G a₀ := by
  let _ : TopologicalSpace C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ := manifoldStrongWhitneyTopology
  rw [ContinuousAt, tendsto_iff_forall_eventually_mem]
  intro U hU
  obtain ⟨c, hc_sub⟩ := mem_nhds_manifoldStrongWhitney_iff.mp hU
  obtain ⟨δ, hδ, hball⟩ :=
    exists_pos_forall_mem_ball_of_eqOn_compl_compact c (hG.of_le c.order_le) hK heq
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds a₀ hδ) fun a ha ↦ hc_sub (hball a ha)

end CompactSupportContinuity

/-! ### 4. Global real-analytic and `C^∞` density at finite order -/

section GlobalSmoothDensity

/-- **Density of real-analytic maps at arbitrary regularity `r : ℕ∞ω`.** For finite-dimensional real
normed spaces `E, F` and every `r : ℕ∞ω`, maps that are real-analytic on all of `E` form a dense
subset of `C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯` under `ContMDiffMap.manifoldStrongWhitneyTopology`. -/
theorem dense_setOf_analyticOnNhd_modelSpace_manifoldStrongWhitney
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (r : ℕ∞ω) :
    @Dense C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯
      manifoldStrongWhitneyTopology
      {f : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ | AnalyticOnNhd ℝ f Set.univ} := by
  let _ : TopologicalSpace C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ := manifoldStrongWhitneyTopology
  intro f
  refine (mem_closure_iff_nhds_basis (hasBasis_nhds_manifoldStrongWhitney f)).mpr fun c _ ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := c.exists_continuous_pos_lt
  have hf_cd : ContDiffOn ℝ c.order (f : E → F) Set.univ :=
    (f.contMDiff.contDiff.contDiffOn).of_le c.order_le
  obtain ⟨h, hh_an, hh_approx⟩ :=
    hf_cd.exists_analyticOnNhd_norm_iteratedFDeriv_sub_lt_normed
      isOpen_univ (δ.continuous.comp continuous_subtype_val) fun x ↦ hδ_pos x.1
  have hh_cd : ContDiff ℝ r h :=
    ((contDiffOn_univ.mp (hh_an.contDiffOn (𝕜 := ℝ) uniqueDiffOn_univ)).of_le le_top)
  let g : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ := ⟨h, hh_cd.contMDiff⟩
  refine ⟨g, hh_an, ?_⟩
  rw [StrongCkControl.mem_ball_modelSpace_image_iff]
  intro i m hm z hz
  rw [show (fun y ↦ g y - f y) = (g : E → F) - (f : E → F) from rfl, iteratedFDeriv_sub_apply
    ((g.contMDiff.contDiff.contDiffAt).of_le ((Nat.cast_le.mpr hm).trans c.order_le))
    ((f.contMDiff.contDiff.contDiffAt).of_le ((Nat.cast_le.mpr hm).trans c.order_le))]
  exact (hh_approx z (Set.mem_univ z) m hm).trans (hδ_lt i z hz)

/-- **Density of smooth (`C^∞`) maps at arbitrary regularity `r : ℕ∞ω`.** For finite-dimensional
real normed spaces `E, F` and every `r : ℕ∞ω`, the maps `g` satisfying
`ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g` form a dense subset of `C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯` under
`ContMDiffMap.manifoldStrongWhitneyTopology`. -/
theorem dense_setOf_contMDiff_infty_modelSpace_manifoldStrongWhitney
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (r : ℕ∞ω) :
    @Dense C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯
      manifoldStrongWhitneyTopology
      {f : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ | ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f} := by
  let _ : TopologicalSpace C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ := manifoldStrongWhitneyTopology
  refine (dense_setOf_analyticOnNhd_modelSpace_manifoldStrongWhitney (E := E) (F := F) r).mono ?_
  intro f hf
  exact ((contDiffOn_univ.mp (hf.contDiffOn (𝕜 := ℝ) uniqueDiffOn_univ)).of_le
    (by simp : (∞ : ℕ∞ω) ≤ ω)).contMDiff

/-- Alias for `dense_setOf_contMDiff_infty_modelSpace_manifoldStrongWhitney`. -/
theorem dense_setOf_contMDiff_top_modelSpace_manifoldStrongWhitney
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (r : ℕ∞ω) :
    @Dense C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯
      manifoldStrongWhitneyTopology
      {f : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ | ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f} :=
  dense_setOf_contMDiff_infty_modelSpace_manifoldStrongWhitney r

end GlobalSmoothDensity

/-! ### 5. Globally positive decaying smooth multipliers -/

section DecayingMultipliers

private theorem hasSum_half_pow_succ_real :
    HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) 1 := by
  have h1 : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    have hval : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rwa [hval] at h
  have h2 := h1.mul_right (1 / 2 : ℝ)
  have hfun : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ)) = fun m ↦ (1 / 2 : ℝ) ^ (m + 1) :=
    funext fun m ↦ by rw [pow_succ]
  rw [hfun] at h2
  simpa using h2

/-- **Globally positive fast-decaying smooth scalar multiplier.** On a finite-dimensional real
normed space `E`, for any order `k : ℕ` and continuous positive function `η : C(E, ℝ)`, there
exists `φ : E → ℝ` (`ContDiff ℝ ∞ φ`) with `∀ x, 0 < φ x` everywhere and
`‖iteratedFDeriv ℝ m φ x‖ < η x` for every `x : E` and `m ≤ k`. -/
theorem exists_contDiff_pos_norm_iteratedFDeriv_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (η : C(E, ℝ)) (hη : ∀ x, 0 < η x) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 < φ x) ∧
      ∀ x : E, ∀ m ≤ k, ‖iteratedFDeriv ℝ m φ x‖ < η x := by
  classical
  let L : CompactExhaustion E := CompactExhaustion.choice E
  let W : ℕ → Set E := fun m ↦ match m with
    | 0 => interior (L 1)
    | m + 1 => interior (L (m + 2)) \ L m
  have hW_open (m : ℕ) : IsOpen (W m) := by
    cases m with
    | zero => exact isOpen_interior
    | succ m => exact isOpen_interior.sdiff (L.isCompact m).isClosed
  have hW_cover : (univ : Set E) ⊆ ⋃ m, W m := fun x _ ↦ by
    have hx : ∃ n, x ∈ L n := mem_iUnion.mp (by rw [L.iUnion_eq]; exact mem_univ _)
    have hn₀ : x ∈ L (Nat.find hx) := Nat.find_spec hx
    cases hn : Nat.find hx with
    | zero => exact mem_iUnion.mpr ⟨0, L.subset_interior_succ 0 (hn ▸ hn₀)⟩
    | succ m =>
      exact mem_iUnion.mpr ⟨m + 1, L.subset_interior_succ (m + 1) (hn ▸ hn₀),
        Nat.find_min hx (by omega)⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    (M := E) isClosed_univ W hW_open hW_cover
  have hW_sub (n : ℕ) : W n ⊆ L (n + 1) := by
    cases n with
    | zero => exact interior_subset
    | succ _ => exact sdiff_subset.trans interior_subset
  have hts_L (n : ℕ) : tsupport (ρ n) ⊆ L (n + 1) := (hρ n).trans (hW_sub n)
  have hη_min (n : ℕ) : ∃ m > 0, ∀ z ∈ L (n + 1), m ≤ η z := by
    by_cases hne : (L (n + 1) : Set E).Nonempty
    · obtain ⟨z₀, _, hmin⟩ := (L.isCompact (n + 1)).exists_isMinOn hne η.continuous.continuousOn
      exact ⟨η z₀, hη z₀, fun z hz ↦ hmin hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun z hz ↦ by simp [hne] at hz⟩
  choose mη hmη_pos hmη_le using hη_min
  have hB_ex (n : ℕ) : ∃ B ≥ 0, ∀ x : E, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (ρ n) x‖ ≤ B := by
    have hBj (j : Fin (k + 1)) : ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ j.1 (ρ n) x‖ ≤ B := by
      have hcont : Continuous (fun x ↦ iteratedFDeriv ℝ j.1 (ρ n) x) :=
        ((ρ n).contMDiff.contDiff).continuous_iteratedFDeriv (by exact_mod_cast le_top)
      obtain ⟨B, hB⟩ := (L.isCompact (n + 1)).exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max B 0, fun x ↦ ?_⟩
      by_cases hx : x ∈ tsupport (ρ n)
      · exact (hB x (hts_L n hx)).trans (le_max_left _ _)
      · have hzero : (ρ n : E → ℝ) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport (ρ n)).isOpen_compl.mem_nhds hx] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        rw [(hzero.iteratedFDeriv ℝ j.1).eq_of_nhds,
          show iteratedFDeriv ℝ j.1 (0 : E → ℝ) x = 0 by ext; simp, norm_zero]
        exact le_max_right _ _
    choose Bj hBj using hBj
    refine ⟨(Finset.univ : Finset (Fin (k + 1))).sup' Finset.univ_nonempty (fun j ↦ max (Bj j) 0),
      (le_max_right (Bj ⟨0, Nat.succ_pos k⟩) 0).trans
        (Finset.le_sup' (f := fun j : Fin (k + 1) ↦ max (Bj j) 0) (Finset.mem_univ _)),
      fun x j hj ↦ (hBj ⟨j, Nat.lt_succ_of_le hj⟩ x).trans ((le_max_left _ _).trans
        (Finset.le_sup' (f := fun i : Fin (k + 1) ↦ max (Bj i) 0) (Finset.mem_univ _)))⟩
  choose B hB_nn hB_le using hB_ex
  let c : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1) * (mη n / (B n + 1))
  have hc_pos (n : ℕ) : 0 < c n :=
    mul_pos (by positivity) (div_pos (hmη_pos n) (by linarith [hB_nn n]))
  let φ : E → ℝ := fun x ↦ ∑ᶠ n, c n * ρ n x
  have hloc (x : E) : ∃ I : Finset ℕ, φ =ᶠ[𝓝 x] (fun y ↦ ∑ n ∈ I, c n * ρ n y) ∧
      (∀ n, ρ n x ≠ 0 → n ∈ I) ∧ (∀ n, x ∈ tsupport (ρ n) → n ∈ I) := by
    obtain ⟨W₀, hW₀, hfin⟩ := ρ.locallyFinite x
    refine ⟨hfin.toFinset, ?_, fun n hn ↦ hfin.mem_toFinset.mpr ⟨x, hn, mem_of_mem_nhds hW₀⟩,
      fun n hn ↦ ?_⟩
    · filter_upwards [hW₀] with y hy
      exact finsum_eq_sum_of_support_subset _ fun n hn ↦
        hfin.mem_toFinset.mpr ⟨y, Function.mem_support.mpr fun h0 ↦
          (Function.mem_support.mp hn) (by simp [h0]), hy⟩
    · obtain ⟨y, hyW, hy_supp⟩ := mem_closure_iff_nhds.mp hn W₀ hW₀
      exact hfin.mem_toFinset.mpr ⟨y, hy_supp, hyW⟩
  refine ⟨φ, contDiff_iff_contDiffAt.mpr fun x ↦ ?_, fun x ↦ ?_, fun x m hm ↦ ?_⟩
  · obtain ⟨I, hI, -, -⟩ := hloc x
    exact (ContDiffAt.sum fun n _ ↦ contDiffAt_const.mul ((ρ n).contMDiff.contDiff.contDiffAt
      )).congr_of_eventuallyEq hI
  · obtain ⟨I, hI, hI_supp, -⟩ := hloc x
    have hφx : φ x = ∑ n ∈ I, c n * ρ n x := hI.eq_of_nhds
    have hsum1 : ∑ n ∈ I, ρ n x = 1 := by
      rw [← ρ.sum_eq_one (mem_univ x)]
      exact (finsum_eq_sum_of_support_subset _ hI_supp).symm
    have hpos_ex : ∃ n ∈ I, 0 < ρ n x := by
      by_contra hno
      push Not at hno
      linarith [Finset.sum_eq_zero fun n hn ↦ le_antisymm (hno n hn) (ρ.nonneg n x)]
    obtain ⟨n₀, hn₀, hρ0⟩ := hpos_ex
    rw [hφx]
    linarith [mul_pos (hc_pos n₀) hρ0,
      Finset.single_le_sum (fun n _ ↦ mul_nonneg (hc_pos n).le (ρ.nonneg n x)) hn₀]
  · obtain ⟨I, hI, -, _⟩ := hloc x
    rw [(hI.iteratedFDeriv ℝ m).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply fun n _ ↦
        (contDiffAt_const.mul ((ρ n).contMDiff.contDiff.contDiffAt)).of_le
          (by exact_mod_cast le_top)]
    have hterm_le : ∀ n ∈ I, ‖iteratedFDeriv ℝ m (fun y ↦ c n * ρ n y) x‖ ≤
        (1 / 2 : ℝ) ^ (n + 1) * η x := fun n _ ↦ by
      by_cases hxn : x ∈ tsupport (ρ n)
      · have hconst : (fun y ↦ c n * ρ n y) = (c n • (ρ n : E → ℝ)) := rfl
        rw [hconst, iteratedFDeriv_const_smul_apply
          (((ρ n).contMDiff.contDiff.contDiffAt).of_le (by exact_mod_cast le_top)),
          norm_smul, Real.norm_of_nonneg (hc_pos n).le]
        have hmle : mη n ≤ η x := hmη_le n x (hts_L n hxn)
        have hBpos : 0 < B n + 1 := by linarith [hB_nn n]
        calc c n * ‖iteratedFDeriv ℝ m (ρ n) x‖
            ≤ c n * B n := mul_le_mul_of_nonneg_left (hB_le n x m hm) (hc_pos n).le
          _ = (1 / 2 : ℝ) ^ (n + 1) * (mη n * (B n / (B n + 1))) := by simp only [c]; ring
          _ ≤ (1 / 2 : ℝ) ^ (n + 1) * (η x * 1) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul hmle ?_ (div_nonneg (hB_nn n) hBpos.le) (hη x).le) (by positivity)
              rw [div_le_one hBpos]
              linarith
          _ = (1 / 2 : ℝ) ^ (n + 1) * η x := by rw [mul_one]
      · have hzero : (fun y ↦ c n * ρ n y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport (ρ n)).isOpen_compl.mem_nhds hxn] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        rw [(hzero.iteratedFDeriv ℝ m).eq_of_nhds,
          show iteratedFDeriv ℝ m (0 : E → ℝ) x = 0 by ext; simp, norm_zero]
        exact mul_nonneg (by positivity) (hη x).le
    have hsum_strict : ∑ n ∈ I, (1 / 2 : ℝ) ^ (n + 1) < 1 := by
      have hsumm : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
        hasSum_half_pow_succ_real.summable
      let N₀ : ℕ := (I.sup fun n ↦ n) + 1
      have hN₀ : N₀ ∉ I := fun hmem ↦ by
        have hle : N₀ ≤ I.sup fun n ↦ n := Finset.le_sup (f := fun n ↦ n) hmem
        simp only [N₀] at hle
        omega
      have hle_ins : ∑ n ∈ I, (1 / 2 : ℝ) ^ (n + 1) <
          ∑ n ∈ insert N₀ I, (1 / 2 : ℝ) ^ (n + 1) := by
        rw [Finset.sum_insert hN₀]
        linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (N₀ + 1) by positivity]
      have hins_le : ∑ n ∈ insert N₀ I, (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := by
        calc ∑ n ∈ insert N₀ I, (1 / 2 : ℝ) ^ (n + 1)
            ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) :=
              hsumm.sum_le_tsum (insert N₀ I) fun _ _ ↦ by positivity
          _ = 1 := hasSum_half_pow_succ_real.tsum_eq
      exact hle_ins.trans_le hins_le
    calc ‖∑ n ∈ I, iteratedFDeriv ℝ m (fun y ↦ c n * ρ n y) x‖
        ≤ ∑ n ∈ I, ‖iteratedFDeriv ℝ m (fun y ↦ c n * ρ n y) x‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ I, (1 / 2 : ℝ) ^ (n + 1) * η x := Finset.sum_le_sum hterm_le
      _ = (∑ n ∈ I, (1 / 2 : ℝ) ^ (n + 1)) * η x := by rw [← Finset.sum_mul]
      _ < 1 * η x := mul_lt_mul_of_pos_right hsum_strict (hη x)
      _ = η x := one_mul _

/-- **Global `StrongCkControl`-ball containment for `φ`-modulated families.** Given a control `c`
on `E` (`r ≤ ∞`), a map `f`, and a continuous positive envelope `M : C(E, ℝ)`, there exists
`φ ∈ C^∞(E, ℝ)` with `∀ x, 0 < φ x` such that adding `(fun x ↦ φ x • p x)` stays inside
`c.ball f` for every `C^r` map `p : E → F` whose derivatives through order `c.order` are bounded
pointwise by `M x`. -/
theorem exists_contDiff_pos_smul_mem_strongCkControl_ball
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ∞ω} (hr : r ≤ ∞) (f : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯)
    (c : StrongCkControl 𝓘(ℝ, E) E r) (M : C(E, ℝ)) (hM : ∀ x, 0 < M x) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 < φ x) ∧
      ∀ (p : E → F), ContDiff ℝ r p →
        (∀ x, ∀ m ≤ c.order, ‖iteratedFDeriv ℝ m p x‖ ≤ M x) →
        ∃ g : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯,
          (∀ x, g x = f x + φ x • p x) ∧ g ∈ c.ball f := by
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := c.exists_continuous_pos_lt
  let η : C(E, ℝ) :=
    { toFun := fun x ↦ δ x / (((2 ^ c.order : ℕ) : ℝ) + 1) / M x
      continuous_toFun :=
        (δ.continuous.div_const _).div M.continuous fun x ↦ ne_of_gt (hM x) }
  have hη_pos (x : E) : 0 < η x := div_pos (div_pos (hδ_pos x) (by positivity)) (hM x)
  obtain ⟨φ, hφ_cd, hφ_pos, hφ_lt⟩ := exists_contDiff_pos_norm_iteratedFDeriv_lt c.order η hη_pos
  refine ⟨φ, hφ_cd, hφ_pos, fun p hp hp_bound ↦ ?_⟩
  have hφ_cd_r : ContDiff ℝ r φ := hφ_cd.of_le hr
  have hφp_cd : ContDiff ℝ r (fun x ↦ f x + φ x • p x) :=
    f.contMDiff.contDiff.add (hφ_cd_r.smul hp)
  let g : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ := ⟨fun x ↦ f x + φ x • p x, hφp_cd.contMDiff⟩
  refine ⟨g, fun _ ↦ rfl, ?_⟩
  rw [StrongCkControl.mem_ball_modelSpace_image_iff]
  intro i m hm z hz
  have hdiff_eq : (fun y ↦ g y - f y) = fun y ↦ φ y • p y := by
    ext y
    simp [g]
  rw [hdiff_eq]
  have hleib := norm_iteratedFDeriv_smul_le hφ_cd_r hp z ((Nat.cast_le.mpr hm).trans c.order_le)
  have hterm (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      (m.choose j : ℝ) * ‖iteratedFDeriv ℝ j φ z‖ * ‖iteratedFDeriv ℝ (m - j) p z‖ ≤
        (m.choose j : ℝ) * η z * M z := by
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 := (hφ_lt z j (hjm.trans hm)).le
    have h2 := hp_bound z (m - j) (Nat.sub_le_of_le_add (by omega))
    calc (m.choose j : ℝ) * ‖iteratedFDeriv ℝ j φ z‖ * ‖iteratedFDeriv ℝ (m - j) p z‖
        ≤ (m.choose j : ℝ) * η z * ‖iteratedFDeriv ℝ (m - j) p z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
            (norm_nonneg _)
      _ ≤ (m.choose j : ℝ) * η z * M z :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg _) (hη_pos z).le)
  have hsum_ch : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast Nat.sum_range_choose m
  have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ ((2 ^ c.order : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hm
  calc ‖iteratedFDeriv ℝ m (fun y ↦ φ y • p y) z‖
      ≤ ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * ‖iteratedFDeriv ℝ j φ z‖ * ‖iteratedFDeriv ℝ (m - j) p z‖ := hleib
    _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * η z * M z :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) * (η z * M z) := by
        simp_rw [mul_assoc, ← Finset.sum_mul]
    _ = ((2 ^ m : ℕ) : ℝ) * (η z * M z) := by rw [hsum_ch]
    _ ≤ ((2 ^ c.order : ℕ) : ℝ) * (η z * M z) :=
        mul_le_mul_of_nonneg_right h2m_le (mul_nonneg (hη_pos z).le (hM z).le)
    _ = ((2 ^ c.order : ℕ) : ℝ) / (((2 ^ c.order : ℕ) : ℝ) + 1) * δ z := by
        simp only [η, ContinuousMap.coe_mk]; field_simp [(hM z).ne']
    _ < 1 * δ z := by
        refine mul_lt_mul_of_pos_right ?_ (hδ_pos z)
        rw [div_lt_one (by positivity)]
        linarith
    _ = δ z := one_mul _
    _ < c.tolerance i := hδ_lt i z hz

end DecayingMultipliers

/-! ### 6. Concrete witnesses on `ℝ → ℝ` -/

section Witnesses

/-- Active positivity witness: `{f : C^2⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ | ∀ x, 0 < f x}` is open in
the strong Whitney $C^2$-topology. -/
theorem isOpen_setOf_pos_manifoldStrongWhitney_real :
    @IsOpen C^2⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ manifoldStrongWhitneyTopology
      {f : C^2⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ | ∀ x : ℝ, 0 < f x} := by
  refine isOpen_setOf_forall_modelSpace_manifoldStrongWhitney_of_compact_open (k := 0) (by simp)
    (fun f x ↦ 0 < f x) fun f hf K hK ↦ ?_
  by_cases hKne : K.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne f.contMDiff.continuous.continuousOn
    refine ⟨f x₀, hf x₀, fun g hg z hz ↦ ?_⟩
    have h0 := hg z hz 0 le_rfl
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    have hfz : f x₀ ≤ f z := hmin hz
    linarith [(abs_lt.mp h0).1]
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, one_pos, fun _ _ z hz ↦ False.elim (by simp [hKne] at hz)⟩

/-- Active decaying-multiplier witness on `ℝ`: there is an everywhere-positive smooth scalar
function whose derivatives through order `2` are bounded strictly by `1 / (1 + x ^ 2)`. -/
theorem exists_contDiff_pos_norm_iteratedFDeriv_lt_inv_one_add_sq_real :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 < φ x) ∧
      ∀ x : ℝ, ∀ m ≤ 2, ‖iteratedFDeriv ℝ m φ x‖ < 1 / (1 + x ^ 2) := by
  let η : C(ℝ, ℝ) :=
    { toFun := fun x ↦ 1 / (1 + x ^ 2)
      continuous_toFun := continuous_const.div (continuous_const.add (continuous_id.pow 2))
        fun x ↦ ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)) }
  exact exists_contDiff_pos_norm_iteratedFDeriv_lt 2 η
    fun x ↦ div_pos one_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x))

end Witnesses

end ContMDiffMap
