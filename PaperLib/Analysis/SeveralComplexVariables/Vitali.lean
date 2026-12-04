module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Cauchy Estimates, Montel's Theorem, and Vitali Convergence in Several Complex Variables

This module establishes the multidimensional Vitali convergence theorem (following R. Narasimhan,
*Several Complex Variables*, Chicago Lectures in Mathematics, University of Chicago Press, 1971,
Chapter 1, Proposition 7) together with its sharp ball estimates, locally uniform limit
holomorphy, vector-valued identity principle, and sequential Montel normal-families theorem in
universe-polymorphic generality under standard Lean axioms.

1. **Sharp Cauchy Fréchet-derivative and ball Lipschitz bounds**
   (`Complex.norm_fderiv_le_of_forall_mem_ball_norm_le`,
   `Complex.norm_sub_le_of_forall_mem_ball_norm_le`): proved on arbitrary complex normed spaces
   `E` and `F` (requiring neither finite-dimensionality of `E` nor completeness of `F`) by
   complex-line slicing, the one-variable Cauchy circle estimate on radii `ρ → r⁻`, and the
   convex mean value theorem.
2. **Locally uniform holomorphic limits and vector-valued identity principle**
   (`Complex.differentiableOn_of_tendstoLocallyUniformlyOn`,
   `Complex.forall_eq_of_eqOn_open_of_differentiableOn`): holomorphy of locally uniform limits
   on locally compact complex normed spaces into complete complex normed spaces along nontrivial
   filters, and global equality on preconnected open sets of arbitrary complex normed spaces from
   equality on a nonempty open subset via Hahn--Banach duality.
3. **Sequential Montel theorem**
   (`Complex.exists_subseq_tendstoLocallyUniformlyOn_of_locallyBounded`): compact-open
   Arzelà--Ascoli subsequence extraction for locally bounded holomorphic sequences from an open
   subset of a finite-dimensional complex normed space into a proper complex normed space.
4. **Multidimensional Vitali convergence theorem**
   (`Complex.vitali_tendstoLocallyUniformlyOn_of_locallyBounded`,
   `Complex.vitali_tendstoLocallyUniformlyOn`, `Complex.vitali_tendstoUniformlyOn`,
   `Complex.vitali_tendstoUniformlyOn_of_isBounded`): upgrades pointwise convergence on a
   nonempty open subset `U ⊆ Ω` of a preconnected open domain `Ω` along any nontrivial countably
   generated filter to locally uniform convergence on `Ω` and uniform convergence on subdomains
   `Ω'` with compact (or bounded) closure inside `Ω`.
5. **Continuous-parameter and hypersurface sharpness witnesses**
   (`Complex.exists_vitali_exp_witness_fin_two`, `Complex.not_vitali_of_accPt_fin_two`):
   uniform convergence of $\exp(-z_0 / X) \to 1$ as $X \to +\infty$ on balls in $\mathbb{C}^2$,
   and failure of Vitali's conclusion in complex dimension two when the convergence locus is a
   complex hypersurface slice possessing an interior accumulation point but empty interior.

## Main declarations

* `Complex.norm_fderiv_le_of_forall_mem_ball_norm_le`: sharp Cauchy bound
  `‖fderiv ℂ f z₀‖ ≤ M / r` from `‖f z‖ ≤ M` on `Metric.ball z₀ r`.
* `Complex.norm_sub_le_of_forall_mem_ball_norm_le`: Lipschitz bound
  `‖f x - f y‖ ≤ (M / r) * ‖x - y‖` on `Metric.ball z₀ r` from `‖f z‖ ≤ M` on
  `Metric.ball z₀ (2 * r)`.
* `Complex.differentiableOn_of_tendstoLocallyUniformlyOn`: locally uniform limit of
  complex-differentiable maps from a locally compact complex normed space into a complete complex
  normed space is complex differentiable.
* `Complex.forall_eq_of_eqOn_open_of_differentiableOn`: vector-valued identity principle on
  preconnected open domains from equality on a nonempty open subset.
* `Complex.exists_subseq_tendstoLocallyUniformlyOn_of_locallyBounded`: sequential Montel theorem
  on open subsets of finite-dimensional complex normed spaces.
* `Complex.vitali_tendstoLocallyUniformlyOn_of_locallyBounded`,
  `Complex.vitali_tendstoLocallyUniformlyOn`, `Complex.vitali_tendstoUniformlyOn`,
  `Complex.vitali_tendstoUniformlyOn_of_isBounded`: locally bounded, uniformly bounded, and
  subdomain-uniform multidimensional Vitali convergence theorems along countably generated
  filters.
* `Complex.exists_vitali_exp_witness_fin_two`, `Complex.not_vitali_of_accPt_fin_two`: positive
  continuous-parameter witness and dimension-two hypersurface sharpness counterexample.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Complex

/-! ### Sharp Cauchy Fréchet-Derivative and Lipschitz Bounds on Balls -/

section CauchyEstimates

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Sharp Cauchy Fréchet-derivative estimate on an open ball.**
If `f : E → F` between arbitrary complex normed spaces is complex Fréchet differentiable on
`Metric.ball z₀ r` (`r > 0`) and satisfies `‖f z‖ ≤ M` (`M ≥ 0`) on `Metric.ball z₀ r`, then
`‖fderiv ℂ f z₀‖ ≤ M / r`. -/
theorem norm_fderiv_le_of_forall_mem_ball_norm_le
    {f : E → F} {z₀ : E} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ r))
    (hb : ∀ z ∈ Metric.ball z₀ r, ‖f z‖ ≤ M) :
    ‖fderiv ℂ f z₀‖ ≤ M / r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM hr.le) fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let γ : ℂ → E := fun w ↦ z₀ + w • v
  have hγ_hasDeriv : ∀ w : ℂ, HasDerivAt γ v w := fun w ↦ by
    have h1 : HasDerivAt (fun x : ℂ ↦ x • v) ((1 : ℂ) • v) w := (hasDerivAt_id w).smul_const v
    rw [one_smul] at h1
    exact h1.const_add z₀
  have hγ_diff : Differentiable ℂ γ := fun w ↦ (hγ_hasDeriv w).differentiableAt
  have hmaps_open : MapsTo γ (Metric.ball (0 : ℂ) (r / ‖v‖)) (Metric.ball z₀ r) := by
    intro w hw
    rw [mem_ball_zero_iff, lt_div_iff₀ hv_pos] at hw
    rw [mem_ball, dist_eq_norm]
    simpa [γ, norm_smul] using hw
  have hf_at : DifferentiableAt ℂ f z₀ :=
    (hf z₀ (mem_ball_self hr)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hderiv_zero : deriv (f ∘ γ) 0 = (fderiv ℂ f z₀) v := by
    have hfz : HasFDerivAt f (fderiv ℂ f z₀) (γ 0) := by
      rw [show γ 0 = z₀ by simp [γ]]
      exact hf_at.hasFDerivAt
    exact (hfz.comp_hasDerivAt 0 (hγ_hasDeriv 0)).deriv
  have hbound_ρ : ∀ ρ ∈ Ioo 0 r, ‖(fderiv ℂ f z₀) v‖ ≤ (M / ρ) * ‖v‖ := by
    rintro ρ ⟨hρ_pos, hρ_lt⟩
    set R : ℝ := ρ / ‖v‖
    have hR_pos : 0 < R := div_pos hρ_pos hv_pos
    have hcl_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) (r / ‖v‖) :=
      closedBall_subset_ball (div_lt_div_of_pos_right hρ_lt hv_pos)
    have hg_diff : DifferentiableOn ℂ (f ∘ γ) (Metric.ball (0 : ℂ) (r / ‖v‖)) :=
      hf.comp hγ_diff.differentiableOn hmaps_open
    have hd : DiffContOnCl ℂ (f ∘ γ) (Metric.ball (0 : ℂ) R) :=
      hg_diff.diffContOnCl_ball hcl_sub
    have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖(f ∘ γ) w‖ ≤ M := fun w hw ↦
      hb (γ w) (hmaps_open (hcl_sub (sphere_subset_closedBall hw)))
    have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR_pos hd hsphere
    rw [hderiv_zero] at hest
    refine hest.trans_eq ?_
    simp [R, div_div_eq_mul_div, mul_div_right_comm]
  have htend : Tendsto (fun ρ : ℝ ↦ (M / ρ) * ‖v‖) (𝓝[<] r) (𝓝 ((M / r) * ‖v‖)) :=
    ((continuousAt_const.div continuousAt_id hr.ne').mul continuousAt_const).tendsto.mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ ρ in 𝓝[<] r, ‖(fderiv ℂ f z₀) v‖ ≤ (M / ρ) * ‖v‖ := by
    filter_upwards [Ioo_mem_nhdsLT hr] with ρ hρ using hbound_ρ ρ hρ
  exact ge_of_tendsto htend hev

/-- **Ball Lipschitz estimate for bounded complex-differentiable maps.**
If `f : E → F` between arbitrary complex normed spaces is complex Fréchet differentiable on
`Metric.ball z₀ (2 * r)` (`r > 0`) and satisfies `‖f z‖ ≤ M` (`M ≥ 0`) on
`Metric.ball z₀ (2 * r)`, then `‖f x - f y‖ ≤ (M / r) * ‖x - y‖` for all
`x, y ∈ Metric.ball z₀ r`. -/
theorem norm_sub_le_of_forall_mem_ball_norm_le
    {f : E → F} {z₀ : E} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ (2 * r)))
    (hb : ∀ z ∈ Metric.ball z₀ (2 * r), ‖f z‖ ≤ M)
    {x y : E} (hx : x ∈ Metric.ball z₀ r) (hy : y ∈ Metric.ball z₀ r) :
    ‖f x - f y‖ ≤ (M / r) * ‖x - y‖ := by
  have hsub : ∀ w ∈ Metric.ball z₀ r, Metric.ball w r ⊆ Metric.ball z₀ (2 * r) := fun w hw ↦
    ball_subset_ball' (by linarith [mem_ball.mp hw])
  have hf_at : ∀ w ∈ Metric.ball z₀ r, DifferentiableAt ℂ f w := fun w hw ↦
    (hf w (hsub w hw (mem_ball_self hr))).differentiableAt
      (isOpen_ball.mem_nhds (hsub w hw (mem_ball_self hr)))
  have hfderiv : ∀ w ∈ Metric.ball z₀ r, ‖fderiv ℂ f w‖ ≤ M / r := fun w hw ↦
    norm_fderiv_le_of_forall_mem_ball_norm_le hr hM (hf.mono (hsub w hw))
      fun z hz ↦ hb z (hsub w hw hz)
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  exact (convex_ball z₀ r).norm_image_sub_le_of_norm_fderiv_le hf_at hfderiv hy hx

end CauchyEstimates

/-! ### Locally Uniform Limits and Vector-Valued Identity Principle -/

section WeierstrassAndIdentity

/-- **Holomorphy of locally uniform limits on locally compact complex normed spaces.**
If maps `f i : E → F` from a locally compact complex normed space `E` into a complete complex
normed space `F` are eventually complex Fréchet differentiable on an open set `Ω ⊆ E` along a
nontrivial filter `l` and converge locally uniformly on `Ω` to `g`, then `g` is complex Fréchet
differentiable on `Ω`. -/
theorem differentiableOn_of_tendstoLocallyUniformlyOn
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [LocallyCompactSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {l : Filter ι} [l.NeBot] {Ω : Set E} {f : ι → E → F} {g : E → F}
    (hΩ : IsOpen Ω) (hf : ∀ᶠ i in l, DifferentiableOn ℂ (f i) Ω)
    (hconv : TendstoLocallyUniformlyOn f g l Ω) :
    DifferentiableOn ℂ g Ω := by
  intro z₀ hz₀
  obtain ⟨K, ⟨hK_nhds, hK_cpt⟩, hKΩ⟩ := (compact_basis_nhds z₀).mem_iff.mp (hΩ.mem_nhds hz₀)
  have hunif_K : TendstoUniformlyOn f g l K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hconv K hKΩ hK_cpt
  have hunif_int : TendstoUniformlyOn f g l (interior K) := hunif_K.mono interior_subset
  have hf_int : ∀ᶠ i in l, DifferentiableOn ℂ (f i) (interior K) :=
    hf.mono fun _ hi ↦ hi.mono (interior_subset.trans hKΩ)
  have hg_int : DifferentiableOn ℂ g (interior K) :=
    hunif_int.differentiableOn hf_int isOpen_interior
  exact (hg_int z₀ (mem_interior_iff_mem_nhds.mpr hK_nhds)).differentiableAt
    (interior_mem_nhds.mpr hK_nhds) |>.differentiableWithinAt

/-- **Vector-valued identity principle on preconnected open domains.**
Let `Ω` be an open preconnected subset of an arbitrary complex normed space `E`, and let
`U ⊆ Ω` be a nonempty open subset. If `f, g : E → F` into a complex normed space `F` are complex
Fréchet differentiable on `Ω` and agree on `U`, then `f z = g z` for all `z ∈ Ω`. -/
theorem forall_eq_of_eqOn_open_of_differentiableOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Ω U : Set E} {f g : E → F}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_sub : U ⊆ Ω)
    (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω)
    (heq : Set.EqOn f g U) :
    ∀ z ∈ Ω, f z = g z := by
  obtain ⟨z₀, hz₀U⟩ := hU_ne
  intro z hz
  refine SeparatingDual.eq_iff_forall_dual_eq (R := ℂ) |>.mpr fun φ ↦ ?_
  have hφ_diff : DifferentiableOn ℂ (fun w ↦ φ (f w - g w)) Ω :=
    φ.differentiable.comp_differentiableOn (hf.sub hg)
  have hφ_nhds : (fun w ↦ φ (f w - g w)) =ᶠ[𝓝 z₀] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hU_open.mem_nhds hz₀U] with w hw
    simp [heq hw]
  have hzero := forall_eq_of_eventuallyEq_nhds_of_differentiableOn hΩ hconn hφ_diff
    (hU_sub hz₀U) hφ_nhds z hz
  exact sub_eq_zero.mp (by simpa [map_sub] using hzero)

end WeierstrassAndIdentity

/-! ### Montel's Normal-Families Theorem and Vitali's Convergence Theorem -/

section MontelAndVitali

section Helpers

private lemma properSpace_of_finiteDimensional_complex
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] :
    ProperSpace E := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact FiniteDimensional.proper ℝ E

private lemma secondCountable_of_properSpace
    (X : Type*) [PseudoMetricSpace X] [ProperSpace X] :
    SecondCountableTopology X := by
  rcases isEmpty_or_nonempty X with hX | hne
  · infer_instance
  · obtain ⟨x₀⟩ := hne
    have hcov : (univ : Set X) = ⋃ n : ℕ, Metric.closedBall x₀ (n : ℝ) := by
      ext x
      simp only [mem_univ, mem_iUnion, mem_closedBall, true_iff]
      exact exists_nat_ge (dist x x₀)
    have hsep : TopologicalSpace.IsSeparable (univ : Set X) := by
      rw [hcov]
      exact TopologicalSpace.isSeparable_iUnion.mpr fun n ↦
        (isCompact_closedBall x₀ (n : ℝ)).isSeparable
    obtain ⟨s, hs_cnt, hs_sub⟩ := hsep
    have : TopologicalSpace.SeparableSpace X := ⟨⟨s, hs_cnt, fun x ↦ hs_sub (mem_univ x)⟩⟩
    exact UniformSpace.secondCountable_of_separable X

private lemma equicontinuousOn_of_locallyBounded
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Ω : Set E} (hΩ : IsOpen Ω) {f : ι → E → F}
    (hf : ∀ i, DifferentiableOn ℂ (f i) Ω)
    (hb : ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, ∃ M : ℝ, ∀ i, ∀ w ∈ U, ‖f i w‖ ≤ M) :
    EquicontinuousOn f Ω := by
  intro z₀ hz₀
  refine EquicontinuousAt.equicontinuousWithinAt ?_ Ω
  obtain ⟨U, hU_nhds, M, hM_bound⟩ := hb z₀ hz₀
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU_nhds (hΩ.mem_nhds hz₀))
  set r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ_pos
  have htwo : 2 * r = δ := by ring
  have hball_U : Metric.ball z₀ (2 * r) ⊆ U := fun w hw ↦ (hδ_sub (htwo ▸ hw)).1
  have hball_Ω : Metric.ball z₀ (2 * r) ⊆ Ω := fun w hw ↦ (hδ_sub (htwo ▸ hw)).2
  set M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  refine Metric.equicontinuousAt_of_continuity_modulus (fun z ↦ (M' / r) * dist z₀ z) ?_ f ?_
  · have hcont : Continuous (fun z : E ↦ (M' / r) * dist z₀ z) :=
      continuous_const.mul (continuous_const.dist continuous_id)
    simpa using hcont.tendsto z₀
  · filter_upwards [ball_mem_nhds z₀ hr] with z hz i
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_sub_le_of_forall_mem_ball_norm_le hr hM'_nonneg ((hf i).mono hball_Ω)
      (fun w hw ↦ (hM_bound i w (hball_U hw)).trans (le_max_left M 0)) (mem_ball_self hr) hz

private lemma locallyBounded_seq_of_eventually_locallyBounded
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {l : Filter ι} {Ω : Set E} (hΩ : IsOpen Ω) {f : ι → E → F}
    (hb : ∀ z ∈ Ω, ∃ V ∈ 𝓝 z, ∃ M : ℝ, ∀ᶠ i in l, ∀ w ∈ V, ‖f i w‖ ≤ M)
    {u : ℕ → ι} (hu : Tendsto u atTop l)
    (hf_u : ∀ n, DifferentiableOn ℂ (f (u n)) Ω) :
    ∀ z ∈ Ω, ∃ V ∈ 𝓝 z, ∃ M : ℝ, ∀ n, ∀ w ∈ V, ‖f (u n) w‖ ≤ M := by
  intro z hz
  obtain ⟨V₀, hV₀, M₀, hM₀_ev⟩ := hb z hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually hM₀_ev)
  have hcont_at : ∀ k < N, ContinuousAt (f (u k)) z := fun k _ ↦
    ((hf_u k z hz).differentiableAt (hΩ.mem_nhds hz)).continuousAt
  have hfin_nhds :
      (⋂ k ∈ Finset.range N, {w : E | ‖f (u k) w‖ ≤ ‖f (u k) z‖ + 1}) ∈ 𝓝 z := by
    refine (Filter.biInter_finset_mem (Finset.range N)).mpr fun k hk ↦ ?_
    have hlt : ‖f (u k) z‖ < ‖f (u k) z‖ + 1 := lt_add_one _
    exact (hcont_at k (Finset.mem_range.mp hk)).norm.eventually (Iic_mem_nhds hlt)
  let B : ℝ := Finset.sum (Finset.range N) fun k ↦ ‖f (u k) z‖ + 1
  refine ⟨V₀ ∩ ⋂ k ∈ Finset.range N, {w : E | ‖f (u k) w‖ ≤ ‖f (u k) z‖ + 1},
    inter_mem hV₀ hfin_nhds, max M₀ B, fun n w hw ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn w hw.1).trans (le_max_left M₀ B)
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hn)
    have hwn : ‖f (u n) w‖ ≤ ‖f (u n) z‖ + 1 := (mem_iInter₂.mp hw.2) n hmem
    have hle_B : ‖f (u n) z‖ + 1 ≤ B :=
      Finset.single_le_sum (f := fun k ↦ ‖f (u k) z‖ + 1) (fun k _ ↦ by positivity) hmem
    exact (hwn.trans hle_B).trans (le_max_right M₀ B)

end Helpers

/-- **Sequential Montel theorem on finite-dimensional complex normed spaces.**
Let `Ω` be an open subset of a finite-dimensional complex normed space `E`, and let
`f : ℕ → E → F` be a sequence of maps into a proper complex normed space `F` such that every
`f n` is complex Fréchet differentiable on `Ω` and the sequence is locally bounded on `Ω`.
Then `(f n)` admits a strictly increasing subsequence converging locally uniformly on `Ω` to a
map `g : E → F` that is complex Fréchet differentiable on `Ω`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_of_locallyBounded
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ProperSpace F]
    {Ω : Set E} (hΩ : IsOpen Ω) {f : ℕ → E → F}
    (hf : ∀ n, DifferentiableOn ℂ (f n) Ω)
    (hb : ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, ∃ M : ℝ, ∀ n, ∀ w ∈ U, ‖f n w‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : E → F,
      DifferentiableOn ℂ g Ω ∧
      TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g Filter.atTop Ω := by
  classical
  have : ProperSpace E := properSpace_of_finiteDimensional_complex E
  have : SecondCountableTopology E := secondCountable_of_properSpace E
  have : SecondCountableTopology F := secondCountable_of_properSpace F
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  set F_cont : ℕ → C(Ω, F) := fun n ↦ ⟨Ω.domRestrict (f n), (hf n).continuousOn.domRestrict⟩
  have heq : Equicontinuous (fun n ↦ (F_cont n : Ω → F)) :=
    (equicontinuous_restrict_iff f).mpr (equicontinuousOn_of_locallyBounded hΩ hf hb)
  have hcpt : IsCompact (closure (range F_cont)) := by
    refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous heq fun x ↦ ?_
    obtain ⟨U, hU, M, hM⟩ := hb x.1 x.2
    refine ⟨Metric.closedBall 0 M, isCompact_closedBall 0 M, fun n ↦ ?_⟩
    simpa [F_cont, mem_closedBall, dist_zero_right] using hM n x.1 (mem_of_mem_nhds hU)
  obtain ⟨a, -, φ, hφ, hconv⟩ :=
    hcpt.tendsto_subseq (x := F_cont) fun n ↦ subset_closure ⟨n, rfl⟩
  let g : E → F := fun z ↦ if hz : z ∈ Ω then a ⟨z, hz⟩ else 0
  have hlim : (g ∘ (Subtype.val : Ω → E)) = fun x : Ω ↦ a x := by
    funext x
    simp [g, x.2]
  have hconvOn : TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, hlim]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hconv
  have hg_diff : DifferentiableOn ℂ g Ω :=
    differentiableOn_of_tendstoLocallyUniformlyOn hΩ
      (Eventually.of_forall fun k ↦ hf (φ k)) hconvOn
  exact ⟨φ, hφ, g, hg_diff, hconvOn⟩

/-- **Multidimensional Vitali convergence theorem (locally bounded filter form).**
Let `Ω` be an open preconnected subset of a finite-dimensional complex normed space `E`, let
`U ⊆ Ω` be a nonempty open subset, and let `l` be a nontrivial countably generated filter on `ι`.
If `f : ι → E → F` into a proper complex normed space `F` is eventually complex Fréchet
differentiable on `Ω` along `l`, eventually locally bounded on `Ω` along `l`, and converges
pointwise along `l` at every point of `U`, then `(f i)` converges locally uniformly on `Ω` along
`l` to a complex-differentiable map `g : E → F`. -/
theorem vitali_tendstoLocallyUniformlyOn_of_locallyBounded
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ProperSpace F]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {Ω U : Set E} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_sub : U ⊆ Ω)
    {f : ι → E → F} (hf : ∀ᶠ i in l, DifferentiableOn ℂ (f i) Ω)
    (hb : ∀ z ∈ Ω, ∃ V ∈ 𝓝 z, ∃ M : ℝ, ∀ᶠ i in l, ∀ w ∈ V, ‖f i w‖ ≤ M)
    (hconv : ∀ z ∈ U, ∃ w : F, Tendsto (fun i ↦ f i z) l (𝓝 w)) :
    ∃ g : E → F, DifferentiableOn ℂ g Ω ∧ TendstoLocallyUniformlyOn f g l Ω := by
  have : ProperSpace E := properSpace_of_finiteDimensional_complex E
  obtain ⟨u₀, hu₀⟩ := Filter.exists_seq_tendsto l
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hu₀.eventually hf)
  let u : ℕ → ι := fun k ↦ u₀ (k + N₀)
  have hu : Tendsto u atTop l := hu₀.comp (tendsto_add_atTop_nat N₀)
  have hf_u : ∀ k, DifferentiableOn ℂ (f (u k)) Ω := fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)
  obtain ⟨φ, hφ, g, hg_diff, hφ_conv⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_of_locallyBounded hΩ hf_u
      (locallyBounded_seq_of_eventually_locallyBounded hΩ hb hu hf_u)
  have hgU : ∀ z ∈ U, Tendsto (fun i ↦ f i z) l (𝓝 (g z)) := fun z hz ↦ by
    obtain ⟨w, hw⟩ := hconv z hz
    have hsub_tendsto : Tendsto (fun k ↦ f (u (φ k)) z) atTop (𝓝 w) :=
      hw.comp (hu.comp hφ.tendsto_atTop)
    rwa [tendsto_nhds_unique (hφ_conv.tendsto_at (hU_sub hz)) hsub_tendsto]
  refine ⟨g, hg_diff, (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mpr fun K hKΩ hK ↦ ?_⟩
  by_contra hnot_unif
  rw [Metric.tendstoUniformlyOn_iff] at hnot_unif
  push Not at hnot_unif
  obtain ⟨ε, hε, hfreq⟩ := hnot_unif
  let S : Set ι := {i : ι | ∃ x ∈ K, ε ≤ dist (g x) (f i x)}
  have hne_inf : (l ⊓ 𝓟 S).NeBot := frequently_iff_neBot.mp hfreq
  obtain ⟨v₀, hv₀⟩ := Filter.exists_seq_tendsto (l ⊓ 𝓟 S)
  have hv₀_l : Tendsto v₀ atTop l := hv₀.mono_right inf_le_left
  have hv₀_S : ∀ᶠ k in atTop, v₀ k ∈ S :=
    tendsto_principal.mp (hv₀.mono_right inf_le_right)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((hv₀_l.eventually hf).and hv₀_S)
  let v : ℕ → ι := fun k ↦ v₀ (k + M₀)
  have hv_l : Tendsto v atTop l := hv₀_l.comp (tendsto_add_atTop_nat M₀)
  have hf_v : ∀ k, DifferentiableOn ℂ (f (v k)) Ω :=
    fun k ↦ (hM₀ (k + M₀) (Nat.le_add_left M₀ k)).1
  have hv_S : ∀ k, v k ∈ S := fun k ↦ (hM₀ (k + M₀) (Nat.le_add_left M₀ k)).2
  obtain ⟨ψ, hψ, q, hq_diff, hψ_conv⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_of_locallyBounded hΩ hf_v
      (locallyBounded_seq_of_eventually_locallyBounded hΩ hb hv_l hf_v)
  have hqg_U : Set.EqOn q g U := fun z hz ↦
    tendsto_nhds_unique (hψ_conv.tendsto_at (hU_sub hz))
      ((hgU z hz).comp (hv_l.comp hψ.tendsto_atTop))
  have hqg_Ω : Set.EqOn q g Ω :=
    forall_eq_of_eqOn_open_of_differentiableOn hΩ hconn hU_open hU_ne hU_sub hq_diff hg_diff hqg_U
  have hunif_K : TendstoUniformlyOn (fun k ↦ f (v (ψ k))) g atTop K :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp
      (hψ_conv.congr_right hqg_Ω)) K hKΩ hK
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif_K ε hε)
  obtain ⟨x, hxK, hx_ge⟩ := hv_S (ψ K₀)
  exact (hK₀ K₀ le_rfl x hxK).not_ge hx_ge

/-- **Multidimensional Vitali convergence theorem (uniformly bounded form).**
Let `Ω` be an open preconnected subset of a finite-dimensional complex normed space `E`, let
`U ⊆ Ω` be a nonempty open subset, and let `l` be a nontrivial countably generated filter on `ι`.
If `f : ι → E → F` into a proper complex normed space `F` is eventually complex Fréchet
differentiable on `Ω`, eventually uniformly bounded by `M` on `Ω`, and pointwise convergent on
`U` along `l`, then `(f i)` converges locally uniformly on `Ω` along `l` to a complex
Fréchet-differentiable map `g : E → F` satisfying `‖g z‖ ≤ M` on `Ω`. -/
theorem vitali_tendstoLocallyUniformlyOn
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ProperSpace F]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {Ω U : Set E} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_sub : U ⊆ Ω)
    {f : ι → E → F} {M : ℝ} (hf : ∀ᶠ i in l, DifferentiableOn ℂ (f i) Ω)
    (hb : ∀ᶠ i in l, ∀ z ∈ Ω, ‖f i z‖ ≤ M)
    (hconv : ∀ z ∈ U, ∃ w : F, Tendsto (fun i ↦ f i z) l (𝓝 w)) :
    ∃ g : E → F, DifferentiableOn ℂ g Ω ∧ (∀ z ∈ Ω, ‖g z‖ ≤ M) ∧
      TendstoLocallyUniformlyOn f g l Ω := by
  have hb_loc : ∀ z ∈ Ω, ∃ V ∈ 𝓝 z, ∃ M' : ℝ, ∀ᶠ i in l, ∀ w ∈ V, ‖f i w‖ ≤ M' :=
    fun z hz ↦ ⟨Ω, hΩ.mem_nhds hz, M, hb⟩
  obtain ⟨g, hg_diff, hg_conv⟩ :=
    vitali_tendstoLocallyUniformlyOn_of_locallyBounded hΩ hconn hU_open hU_ne hU_sub hf hb_loc
      hconv
  refine ⟨g, hg_diff, fun z hz ↦ ?_, hg_conv⟩
  exact le_of_tendsto (hg_conv.tendsto_at hz).norm (hb.mono fun _ hi ↦ hi z hz)

/-- **Multidimensional Vitali theorem with uniform convergence on relatively compact subdomains.**
Under the hypotheses of `Complex.vitali_tendstoLocallyUniformlyOn`, for every subset `Ω' ⊆ E`
whose closure `closure Ω'` is compact and contained in `Ω`, `(f i)` converges uniformly on `Ω'`
along `l` to the holomorphic limit `g`. -/
theorem vitali_tendstoUniformlyOn
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ProperSpace F]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {Ω U Ω' : Set E} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_sub : U ⊆ Ω)
    (hΩ'_cpt : IsCompact (closure Ω')) (hΩ'_sub : closure Ω' ⊆ Ω)
    {f : ι → E → F} {M : ℝ} (hf : ∀ᶠ i in l, DifferentiableOn ℂ (f i) Ω)
    (hb : ∀ᶠ i in l, ∀ z ∈ Ω, ‖f i z‖ ≤ M)
    (hconv : ∀ z ∈ U, ∃ w : F, Tendsto (fun i ↦ f i z) l (𝓝 w)) :
    ∃ g : E → F, DifferentiableOn ℂ g Ω ∧ (∀ z ∈ Ω, ‖g z‖ ≤ M) ∧
      TendstoLocallyUniformlyOn f g l Ω ∧ TendstoUniformlyOn f g l Ω' := by
  have : ProperSpace E := properSpace_of_finiteDimensional_complex E
  obtain ⟨g, hg_diff, hg_bound, hg_loc⟩ :=
    vitali_tendstoLocallyUniformlyOn hΩ hconn hU_open hU_ne hU_sub hf hb hconv
  have hunif_cl : TendstoUniformlyOn f g l (closure Ω') :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hg_loc (closure Ω') hΩ'_sub hΩ'_cpt
  exact ⟨g, hg_diff, hg_bound, hg_loc, hunif_cl.mono subset_closure⟩

/-- **Multidimensional Vitali theorem on bounded subdomains compactly contained in `Ω`.**
When `Ω' ⊆ E` is metrically bounded (`Bornology.IsBounded Ω'`) with `closure Ω' ⊆ Ω`,
finite-dimensionality of `E` implies compactness of `closure Ω'`, yielding uniform convergence
on `Ω'`. -/
theorem vitali_tendstoUniformlyOn_of_isBounded
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ProperSpace F]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {Ω U Ω' : Set E} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_sub : U ⊆ Ω)
    (hΩ'_bdd : Bornology.IsBounded Ω') (hΩ'_sub : closure Ω' ⊆ Ω)
    {f : ι → E → F} {M : ℝ} (hf : ∀ᶠ i in l, DifferentiableOn ℂ (f i) Ω)
    (hb : ∀ᶠ i in l, ∀ z ∈ Ω, ‖f i z‖ ≤ M)
    (hconv : ∀ z ∈ U, ∃ w : F, Tendsto (fun i ↦ f i z) l (𝓝 w)) :
    ∃ g : E → F, DifferentiableOn ℂ g Ω ∧ (∀ z ∈ Ω, ‖g z‖ ≤ M) ∧
      TendstoLocallyUniformlyOn f g l Ω ∧ TendstoUniformlyOn f g l Ω' := by
  have : ProperSpace E := properSpace_of_finiteDimensional_complex E
  exact vitali_tendstoUniformlyOn hΩ hconn hU_open hU_ne hU_sub hΩ'_bdd.isCompact_closure
    hΩ'_sub hf hb hconv

end MontelAndVitali

/-! ### Continuous-Parameter Witness and Hypersurface Sharpness in Dimension Two -/

section Witnesses

/-- **Positive continuous-parameter Vitali witness on `Fin 2 → ℂ`.**
For `f_X(z) = exp (-z 0 / X)` on the open unit ball `Metric.ball 0 1 ⊆ (Fin 2 → ℂ)`, the family
is holomorphic and uniformly bounded by `Real.exp 1` for `X ≥ 1`, and converges as `X → +∞`
locally uniformly on `Metric.ball 0 1` and uniformly on `Metric.ball 0 (1 / 2)` to the constant
function `1`. -/
theorem exists_vitali_exp_witness_fin_two :
    let Ω : Set (Fin 2 → ℂ) := Metric.ball 0 1
    let Ω' : Set (Fin 2 → ℂ) := Metric.ball 0 (1 / 2)
    let f : ℝ → (Fin 2 → ℂ) → ℂ := fun X z ↦ Complex.exp (-z 0 / (X : ℂ))
    (∀ᶠ X : ℝ in atTop, DifferentiableOn ℂ (f X) Ω) ∧
      (∀ᶠ X : ℝ in atTop, ∀ z ∈ Ω, ‖f X z‖ ≤ Real.exp 1) ∧
      TendstoLocallyUniformlyOn f (fun _ ↦ (1 : ℂ)) atTop Ω ∧
      TendstoUniformlyOn f (fun _ ↦ (1 : ℂ)) atTop Ω' := by
  intro Ω Ω' f
  have hdiff : ∀ X : ℝ, Differentiable ℂ (f X) := fun X ↦ by
    let L : (Fin 2 → ℂ) →L[ℂ] ℂ :=
      (-(X : ℂ)⁻¹) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0
    have hfg : f X = fun z ↦ Complex.exp (L z) := by
      ext z
      simp [f, L, div_eq_inv_mul]
    rw [hfg]
    exact L.differentiable.cexp
  have hf_diff : ∀ᶠ X : ℝ in atTop, DifferentiableOn ℂ (f X) Ω :=
    Eventually.of_forall fun X ↦ (hdiff X).differentiableOn
  have hf_bound : ∀ᶠ X : ℝ in atTop, ∀ z ∈ Ω, ‖f X z‖ ≤ Real.exp 1 := by
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with X hX z hz
    have hX_pos : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hX
    have hz0 : ‖z 0‖ < 1 := (norm_le_pi_norm z 0).trans_lt (by simpa [Ω] using hz)
    have hnorm_le : ‖-z 0 / (X : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hX_pos.le]
      exact (div_le_one hX_pos).mpr (hz0.le.trans hX)
    rw [show f X z = Complex.exp (-z 0 / (X : ℂ)) from rfl, Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hnorm_le)
  have hpt : ∀ z : Fin 2 → ℂ, Tendsto (fun X : ℝ ↦ f X z) atTop (𝓝 (1 : ℂ)) := by
    intro z
    have hzero : Tendsto (fun X : ℝ ↦ -z 0 / (X : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdiv : Tendsto (fun X : ℝ ↦ ‖z 0‖ / X) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine hdiv.congr' ?_
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with X hX
      simp [Real.norm_of_nonneg (le_of_lt hX)]
    have hexp : Tendsto (Complex.exp ∘ fun X : ℝ ↦ -z 0 / (X : ℂ)) atTop (𝓝 (Complex.exp 0)) :=
      (Complex.continuous_exp.tendsto 0).comp hzero
    rwa [Complex.exp_zero] at hexp
  have hU_sub : Metric.ball (0 : Fin 2 → ℂ) (1 / 4) ⊆ Ω := ball_subset_ball (by norm_num)
  have hΩ'_sub : closure Ω' ⊆ Ω :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  obtain ⟨g, -, -, hg_loc, hg_unif⟩ :=
    vitali_tendstoUniformlyOn_of_isBounded isOpen_ball (convex_ball 0 1).isPreconnected
      isOpen_ball ⟨0, mem_ball_self (by norm_num)⟩ hU_sub isBounded_ball hΩ'_sub
      hf_diff hf_bound (fun z _ ↦ ⟨1, hpt z⟩)
  have hg_eq : Set.EqOn (fun _ : Fin 2 → ℂ ↦ (1 : ℂ)) g Ω := fun z hz ↦
    tendsto_nhds_unique (hpt z) (hg_loc.tendsto_at hz)
  exact ⟨hf_diff, hf_bound, hg_loc.congr_right hg_eq.symm,
    hg_unif.congr_right (hg_eq.symm.mono (ball_subset_ball (by norm_num)))⟩

/-- **Dimension-two sharpness of openness of `U` in Vitali's theorem.**
On `Ω = Metric.ball 0 2 ⊆ (Fin 2 → ℂ)`, the complex hypersurface slice
`A = {z | z 0 = 0 ∧ ‖z 1‖ < 1} ⊆ Ω` has `0 ∈ Ω` as an accumulation point (`AccPt 0 (𝓟 A)`), and
the sequence `f n z = (-1)^n * (z 0 / 2)` consists of holomorphic maps uniformly bounded by `1`
on `Ω` converging pointwise to `0` throughout `A`, yet `(f n)` admits no locally uniform limit
on `Ω`. -/
theorem not_vitali_of_accPt_fin_two :
    let Ω : Set (Fin 2 → ℂ) := Metric.ball 0 2
    let A : Set (Fin 2 → ℂ) := {z | z 0 = 0 ∧ ‖z 1‖ < 1}
    let f : ℕ → (Fin 2 → ℂ) → ℂ := fun n z ↦ (-1 : ℂ) ^ n * (z 0 / 2)
    IsOpen Ω ∧ IsPreconnected Ω ∧ A ⊆ Ω ∧ (0 : Fin 2 → ℂ) ∈ Ω ∧ AccPt 0 (𝓟 A) ∧
      (∀ n, DifferentiableOn ℂ (f n) Ω) ∧
      (∀ n, ∀ z ∈ Ω, ‖f n z‖ ≤ 1) ∧
      (∀ z ∈ A, Tendsto (fun n ↦ f n z) atTop (𝓝 (0 : ℂ))) ∧
      ¬ ∃ g : (Fin 2 → ℂ) → ℂ, TendstoLocallyUniformlyOn f g atTop Ω := by
  intro Ω A f
  have hAΩ : A ⊆ Ω := by
    rintro z ⟨hz0, hz1⟩
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 2)]
    intro i
    fin_cases i
    · simp [hz0]
    · exact hz1.trans (by norm_num)
  have hacc : AccPt (0 : Fin 2 → ℂ) (𝓟 A) := by
    rw [accPt_iff_frequently_nhdsNE]
    intro hnot
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hnot
    set t : ℝ := min (r / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr) (by norm_num)
    let z : Fin 2 → ℂ := fun i ↦ if i = 0 then 0 else (t : ℂ)
    have hz1_norm : ‖z 1‖ = t := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [z, h10, Real.norm_of_nonneg ht_pos.le]
    have hz_ball : z ∈ Metric.ball (0 : Fin 2 → ℂ) r := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
      intro i
      by_cases hi : i = 0
      · simp [z, hi, hr]
      · simp only [z, hi, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have hz_ne : z ≠ 0 := by
      intro h0
      have h1 : ‖z 1‖ = 0 := by simp [congr_fun h0 1]
      linarith [hz1_norm, ht_pos]
    have hz_A : z ∈ A :=
      ⟨by simp [z], hz1_norm.trans_lt ((min_le_right _ _).trans_lt (by norm_num))⟩
    exact hr_sub ⟨hz_ball, hz_ne⟩ hz_A
  have hf_diff : ∀ n, DifferentiableOn ℂ (f n) Ω := fun n ↦ by
    let L : (Fin 2 → ℂ) →L[ℂ] ℂ :=
      (((-1 : ℂ) ^ n / 2) : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0
    have hfg : f n = fun z ↦ L z := by
      ext z
      simp only [f, L, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    rw [hfg]
    exact L.differentiableOn
  have hf_bound : ∀ n, ∀ z ∈ Ω, ‖f n z‖ ≤ 1 := by
    intro n z hz
    have hz0 : ‖z 0‖ < 2 := (norm_le_pi_norm z 0).trans_lt (by simpa [Ω] using hz)
    simp only [f, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div,
      RCLike.norm_ofNat]
    linarith
  have hf_A : ∀ z ∈ A, Tendsto (fun n ↦ f n z) atTop (𝓝 (0 : ℂ)) := by
    rintro z ⟨hz0, -⟩
    simp [f, hz0]
  have hnot_conv : ¬ ∃ g : (Fin 2 → ℂ) → ℂ, TendstoLocallyUniformlyOn f g atTop Ω := by
    rintro ⟨g, hg⟩
    let zStar : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
    have hzStar : zStar ∈ Ω := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 2)]
      intro i
      by_cases hi : i = 0 <;> simp [zStar, hi]
    have ht : Tendsto (fun n ↦ f n zStar) atTop (𝓝 (g zStar)) := hg.tendsto_at hzStar
    have heven_tend : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      StrictMono.tendsto_atTop fun a b hab ↦ by omega
    have hodd_tend : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      StrictMono.tendsto_atTop fun a b hab ↦ by omega
    have heven_lim : Tendsto ((fun n ↦ f n zStar) ∘ fun k : ℕ ↦ 2 * k) atTop (𝓝 (2⁻¹ : ℂ)) := by
      have heq : ((fun n ↦ f n zStar) ∘ fun k : ℕ ↦ 2 * k) = fun _ ↦ (2⁻¹ : ℂ) := by
        ext k
        simp [f, zStar, pow_mul]
      rw [heq]
      exact tendsto_const_nhds
    have hodd_lim :
        Tendsto ((fun n ↦ f n zStar) ∘ fun k : ℕ ↦ 2 * k + 1) atTop (𝓝 (-(2⁻¹ : ℂ))) := by
      have heq : ((fun n ↦ f n zStar) ∘ fun k : ℕ ↦ 2 * k + 1) = fun _ ↦ -(2⁻¹ : ℂ) := by
        ext k
        simp [f, zStar, pow_add, pow_mul]
      rw [heq]
      exact tendsto_const_nhds
    have hg_pos : g zStar = (2⁻¹ : ℂ) := tendsto_nhds_unique (ht.comp heven_tend) heven_lim
    have hg_neg : g zStar = -(2⁻¹ : ℂ) := tendsto_nhds_unique (ht.comp hodd_tend) hodd_lim
    have hcontra : (2⁻¹ : ℂ) = -(2⁻¹ : ℂ) := hg_pos.symm.trans hg_neg
    norm_num at hcontra
  exact ⟨isOpen_ball, (convex_ball 0 2).isPreconnected, hAΩ, mem_ball_self (by norm_num),
    hacc, hf_diff, hf_bound, hf_A, hnot_conv⟩

end Witnesses

end Complex
