module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.FiberCount
public import TauCeti.Analysis.Complex.RiemannSurface.PowerMap
public import TauCeti.Geometry.Diffeomorphism.Action

import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.RootsOfUnity.Descent
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# Cartan local linearization and quotient Riemann surfaces

Let `S` be a connected Hausdorff Riemann surface and `𝒢 ≤ Aut(S)` a finite subgroup of
biholomorphisms of `S` (`S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S`). Around every point `p : S`, averaging a centered
holomorphic coordinate against the derivative character of the finite point stabilizer `𝒢_p`
produces a `𝒢_p`-equivariant local coordinate `Φ_p` in which `𝒢_p` acts faithfully by
multiplication by `m_p`-th roots of unity (`m_p = |𝒢_p|`). Passing to `w = Φ_p ^ m_p` on a
precisely `𝒢`-invariant open disc `D_p` equips the orbit space `MulAction.orbitRel.Quotient 𝒢 S`
with a complex-analytic manifold atlas over `ℂ` for which the orbit projection
`Quotient.mk (MulAction.orbitRel 𝒢 S)` is holomorphic of local multiplicity `|𝒢_p|` at `p`.

When `S` is compact, the orbit projection bundles as a finite holomorphic map
`quotientFiniteHolomorphicMap 𝒢` of degree `|𝒢|`, branch value locus `{q | 1 < m(q)}`, and rational
ramification formula `R(π) = |𝒢| ∑ (1 - 1 / c_i)` over the branch-order multiset
`branchOrderMultiset 𝒢`. On the Riemann sphere `OnePoint ℂ`, the cyclic rotation subgroup
`sphereCyclicSubgroup n` (`n ≥ 2`) provides a concrete non-vacuity realization of order `n` with
branch-order multiset `{n, n}` and quotient biholomorphic to `OnePoint ℂ`.

## Main declarations

Under `namespace PaperLib.Analysis.Complex.RiemannSurface`:

* `centeredChartAt`, `centeredChartAt_apply`, `centeredChartAt_symm_apply`: preferred holomorphic
  chart at `p : S` centered at `0`.
* `stabilizerDerivHom`, `coe_stabilizerDerivHom`, `stabilizerDerivHom_mem_rootsOfUnity`: the
  derivative character `𝒢_p →* ℂˣ` at `p : S` and its image in `rootsOfUnity |𝒢_p| ℂ`.
* `stabilizerDerivHom_injective`, `stabilizerRootsOfUnityEquiv`, `isCyclic_stabilizer`:
  faithfulness of the derivative character and cyclic isomorphism `𝒢_p ≃* rootsOfUnity |𝒢_p| ℂ`.
* `cartanCoord`, `cartanCoord_def`, `hasDerivAt_cartanCoord_comp_centeredChartAt_symm`: Cartan's
  averaged `𝒢_p`-equivariant coordinate near `p` with unit derivative at `0`.
* `quotientChartAt`, `instChartedSpaceOrbitRelQuotient`, `instIsManifoldOrbitRelQuotient`: the
  holomorphic chart family and complex manifold structure on `MulAction.orbitRel.Quotient 𝒢 S`.
* `mdifferentiable_quotientMk`, `mdifferentiable_comp_quotientMk_iff`: holomorphy and universal
  property of the orbit projection `S → S / 𝒢`.
* `quotientFiniteHolomorphicMap`, `localMultiplicity_quotientFiniteHolomorphicMap`,
  `degree_quotientFiniteHolomorphicMap`: the bundled finite holomorphic quotient map, its
  pointwise multiplicity `|𝒢_p|`, and its degree `|𝒢|`.
* `cardStabilizerOnOrbit`, `cardStabilizerOnOrbit_pos`,
  `mem_branchValues_quotientFiniteHolomorphicMap_iff`, `branchValues_quotientFiniteHolomorphicMap`,
  `branchOrderMultiset`, `branchOrderMultiset_def`, `two_le_of_mem_branchOrderMultiset`,
  `ramificationDegree_quotientFiniteHolomorphicMap`,
  `ramificationDegree_quotientFiniteHolomorphicMap_rat`: stabilizer orders on orbits, branch
  values, branch-order multiset, and ramification identities.
* `sphereRotation`, `orderOf_sphereRotation`, `sphereCyclicSubgroup`, `sphereCyclicSubgroup_def`,
  `stabilizer_sphereCyclicSubgroup_zero`, `stabilizer_sphereCyclicSubgroup_infty`,
  `stabilizer_sphereCyclicSubgroup_coe_of_ne_zero`,
  `card_stabilizer_sphereCyclicSubgroup_coe_of_ne_zero`, `branchValues_sphereCyclicSubgroup`,
  `branchOrderMultiset_sphereCyclicSubgroup`, `sphereCyclicQuotientBiholomorph`: cyclic rotations on
  `OnePoint ℂ`.
-/

public noncomputable section

namespace PaperLib.Analysis.Complex.RiemannSurface

open Filter Function IsManifold Metric MulAction Set TauCeti TauCeti.RiemannSurface Topology
open scoped ContDiff Manifold Pointwise

/-! ### Topological orbit space of a finite biholomorphism group -/

section TopologicalQuotient

variable {S : Type*} [TopologicalSpace S]

/-- A finite group acting continuously by homeomorphisms on a Hausdorff space has a Hausdorff orbit
space. -/
scoped instance instT2SpaceOrbitRelQuotientOfFinite {G : Type*} [Group G] [MulAction G S]
    [ContinuousConstSMul G S] [Finite G] [T2Space S] :
    T2Space (MulAction.orbitRel.Quotient G S) := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  have _ : CompactSpace G := Finite.compactSpace
  have _ : ContinuousSMul G S := ⟨continuous_prod_of_discrete_left.2 continuous_const_smul⟩
  have _ : ProperSMul G S := TauCeti.properSMul_of_compactSpace G S
  exact t2Space_quotient_mulAction_of_properSMul

/-- The orbit space of a compact space by a group action is compact. -/
scoped instance instCompactSpaceOrbitRelQuotient {G : Type*} [Group G] [MulAction G S]
    [CompactSpace S] :
    CompactSpace (MulAction.orbitRel.Quotient G S) := Quotient.compactSpace

/-- The orbit space of a connected space by a group action is connected. -/
scoped instance instConnectedSpaceOrbitRelQuotient {G : Type*} [Group G] [MulAction G S]
    [ConnectedSpace S] : ConnectedSpace (MulAction.orbitRel.Quotient G S) :=
  Quotient.mk_surjective.connectedSpace continuous_quot_mk
end TopologicalQuotient

/-! ### Identity theorem and local tangent-to-identity rigidity -/

section Rigidity

/-- On a preconnected Hausdorff Riemann surface, a holomorphic self-map agreeing with the identity
on a neighbourhood of one point is the identity everywhere. -/
private theorem eq_id_of_mdifferentiable_of_eventuallyEq {S : Type*} [TopologicalSpace S]
    [T2Space S] [PreconnectedSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    {h : S → S} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) {p : S} (hp : h =ᶠ[𝓝 p] id) (x : S) :
    h x = x := by
  let A : Set S := {y | h =ᶠ[𝓝 y] id}
  have hA_open : IsOpen A := isOpen_iff_mem_nhds.2 fun y hy ↦ Filter.Eventually.eventually_nhds hy
  have hA_sub : A ⊆ {y | h y = y} := fun y hy ↦ hy.self_of_nhds
  have hfix_closed : IsClosed {y : S | h y = y} := isClosed_eq hh.continuous continuous_id
  have hA_closed : IsClosed A := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    have hy_fix : h y = y := closure_minimal hA_sub hfix_closed hy
    set c := chartAt ℂ y
    have hyc : y ∈ c.source := mem_chart_source ℂ y
    let F : ℂ → ℂ := fun z ↦ c (h (c.symm z))
    have hFa : AnalyticAt ℂ F (c y) :=
      analyticAt_chart_comp_comp_symm (chart_mem_maximalAtlas y) (chart_mem_maximalAtlas y)
        hyc (hy_fix.symm ▸ hyc) (.of_forall hh)
    have hdom : c.target ∩ (fun z ↦ h (c.symm z)) ⁻¹' c.source ∈ 𝓝 (c y) :=
      inter_mem (c.open_target.mem_nhds (c.map_source hyc))
        ((hh.continuous.continuousAt.tendsto.comp (c.tendsto_symm hyc)).eventually
          (c.open_source.mem_nhds (hy_fix.symm ▸ hyc)))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hFa.eventually_analyticAt.and hdom)
    let B : Set ℂ := Metric.ball (c y) r
    have hFB : AnalyticOnNhd ℂ F B := fun z hz ↦ (hball z hz).1
    let U : Set S := c.source ∩ c ⁻¹' B
    have hU_open : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball
    have hyU : y ∈ U := ⟨hyc, mem_ball_self hr⟩
    obtain ⟨w, ⟨⟨hwc, hwB⟩, hwA⟩⟩ := mem_closure_iff.1 hy U hU_open hyU
    have hFw : F =ᶠ[𝓝 (c w)] id := by
      filter_upwards [(c.tendsto_symm hwc).eventually hwA,
        c.open_target.mem_nhds (c.map_source hwc)] with z hz hzt
      change c (h (c.symm z)) = z
      rw [hz, id_eq, c.right_inv hzt]
    have hFeq : EqOn F id B :=
      hFB.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
        (convex_ball (c y) r).isPreconnected hwB hFw
    change h =ᶠ[𝓝 y] id
    filter_upwards [hU_open.mem_nhds hyU] with z ⟨hzc, hzB⟩
    have hFcz : F (c z) = c z := hFeq hzB
    have hzc' : h (c.symm (c z)) ∈ c.source := (hball (c z) hzB).2.2
    rw [c.left_inv hzc] at hzc'
    change h z = z
    exact c.injOn hzc' hzc (by simpa only [F, c.left_inv hzc] using hFcz)
  have hA_univ : A = univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨p, hp⟩
  exact (eq_univ_iff_forall.1 hA_univ x).self_of_nhds

/-- An analytic germ fixing `0` with derivative `1` at `0` whose `m`-th iterate (`m > 0`) is the
identity near `0` is itself the identity near `0`. -/
private theorem eventuallyEq_id_of_analyticAt_of_deriv_eq_one_of_iterate {F : ℂ → ℂ}
    (hFa : AnalyticAt ℂ F 0) (hF0 : F 0 = 0) (hFd : deriv F 0 = 1) {m : ℕ} (hm : 0 < m)
    (hFm : F^[m] =ᶠ[𝓝 0] id) : F =ᶠ[𝓝 0] id := by
  by_contra hne
  let d : ℂ → ℂ := fun z ↦ F z - z
  have hd_an : AnalyticAt ℂ d 0 := hFa.sub analyticAt_id
  have hd0 : d 0 = 0 := by simp [d, hF0]
  have hd_not_zero : ¬ (d =ᶠ[𝓝 0] 0) := fun hd_eq ↦ hne (hd_eq.mono fun _ hz ↦ sub_eq_zero.1 hz)
  have hd_top : analyticOrderAt d 0 ≠ ⊤ := by rwa [ne_eq, analyticOrderAt_eq_top]
  set k := analyticOrderNatAt d 0
  have hk_cast : (k : ℕ∞) = analyticOrderAt d 0 := Nat.cast_analyticOrderNatAt hd_top
  have hk_ne_zero : k ≠ 0 := fun hk0 ↦
    (hd_an.analyticOrderAt_ne_zero.2 hd0) (by rw [← hk_cast, hk0, Nat.cast_zero])
  have hderiv_d : deriv d 0 = 0 := by
    have hd_has : HasDerivAt d (1 - 1) 0 :=
      (hFd ▸ hFa.differentiableAt.hasDerivAt).sub (hasDerivAt_id 0)
    simpa using hd_has.deriv
  have hk_ne_one : k ≠ 1 := fun hk1 ↦
    ((hd_an.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero).1
      (by simp [hd0, ← hk_cast, hk1])) hderiv_d
  have hk2 : 2 ≤ k := by omega
  obtain ⟨g, hg_an, hg0, hdg⟩ := hd_an.analyticOrderAt_eq_natCast.1 hk_cast.symm
  have hFg : ∀ᶠ z in 𝓝 0, F z = z + z ^ k * g z := by
    filter_upwards [hdg] with z hz
    simp only [d, sub_zero, smul_eq_mul] at hz
    linear_combination hz
  have hiter : ∀ j : ℕ, ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = (j : ℂ) * g 0 ∧
      ∀ᶠ z in 𝓝 0, F^[j] z = z + z ^ k * G z := fun j ↦ by
    induction j with
    | zero => exact ⟨fun _ ↦ 0, analyticAt_const, by simp, .of_forall fun _ ↦ by simp⟩
    | succ j ih =>
      obtain ⟨G, hGa, hG0, hGj⟩ := ih
      let u : ℂ → ℂ := fun z ↦ z + z ^ k * G z
      have hu_an : AnalyticAt ℂ u 0 := analyticAt_id.add ((analyticAt_id.pow k).mul hGa)
      have hu0 : u 0 = 0 := by simp [u, zero_pow hk_ne_zero]
      let G' : ℂ → ℂ := fun z ↦ G z + (1 + z ^ (k - 1) * G z) ^ k * g (u z)
      have hG'a : AnalyticAt ℂ G' 0 :=
        hGa.add (((analyticAt_const.add ((analyticAt_id.pow (k - 1)).mul hGa)).pow k).mul
          (hg_an.comp_of_eq hu_an hu0))
      have hG'0 : G' 0 = ((j + 1 : ℕ) : ℂ) * g 0 := by
        simp only [G', hG0, zero_pow (show k - 1 ≠ 0 by omega), zero_mul, add_zero, one_pow,
          one_mul, hu0, Nat.cast_add, Nat.cast_one]
        ring
      refine ⟨G', hG'a, hG'0, ?_⟩
      filter_upwards [hGj, hu_an.continuousAt.tendsto.eventually (hu0.symm ▸ hFg)] with z hz huz
      rw [Function.iterate_succ_apply', hz]
      change F (u z) = z + z ^ k * G' z
      have hu_fac : u z = z * (1 + z ^ (k - 1) * G z) := by
        have hpow : z * z ^ (k - 1) = z ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        simp only [u]
        linear_combination -G z * hpow
      rw [huz]
      simp only [G']
      calc u z + u z ^ k * g (u z)
          = z + z ^ k * G z + (z * (1 + z ^ (k - 1) * G z)) ^ k * g (u z) := by rw [← hu_fac]
        _ = z + z ^ k * (G z + (1 + z ^ (k - 1) * G z) ^ k * g (u z)) := by rw [mul_pow]; ring
  obtain ⟨Gm, hGma, hGm0, hGm⟩ := hiter m
  have hGm_zero_ev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Gm z = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hGm.and hFm), self_mem_nhdsWithin] with z ⟨hz1, hz2⟩ hz0
    change F^[m] z = z at hz2
    have hmul : z ^ k * Gm z = 0 := by linear_combination hz1.symm.trans hz2
    exact (mul_eq_zero.1 hmul).resolve_left (pow_ne_zero k hz0)
  have hGm_at_zero : Gm 0 = 0 := tendsto_nhds_unique
    (hGma.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hGm_zero_ev.mono fun _ hz ↦ hz.symm))
  exact mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') hg0 (hGm0.symm.trans hGm_at_zero)

end Rigidity

/-! ### Centered holomorphic coordinate and stabilizer derivative character -/

section StabilizerLinearization

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The preferred chart at `p : S` translated so that `p` maps to `0`. -/
def centeredChartAt (p : S) : OpenPartialHomeomorph S ℂ :=
  (chartAt ℂ p).trans (Homeomorph.subRight (chartAt ℂ p p)).toOpenPartialHomeomorph

/-- `centeredChartAt p` has the same domain as `chartAt ℂ p`. -/
@[simp, grind =] theorem centeredChartAt_source (p : S) :
    (centeredChartAt p).source = (chartAt ℂ p).source := by simp [centeredChartAt]

/-- Evaluation formula `centeredChartAt p x = chartAt ℂ p x - chartAt ℂ p p`. -/
@[grind =] theorem centeredChartAt_apply (p x : S) :
    centeredChartAt p x = chartAt ℂ p x - chartAt ℂ p p := by rfl

/-- `centeredChartAt p` sends `p` to `0`. -/
@[simp, grind =] theorem centeredChartAt_self (p : S) : centeredChartAt p p = 0 := sub_self _

/-- Inverse evaluation formula for `centeredChartAt p`. -/
@[grind =] theorem centeredChartAt_symm_apply (p : S) (z : ℂ) :
    (centeredChartAt p).symm z = (chartAt ℂ p).symm (z + chartAt ℂ p p) := by rfl

/-- `(centeredChartAt p).symm` sends `0` back to `p`. -/
@[simp, grind =] theorem centeredChartAt_symm_zero (p : S) : (centeredChartAt p).symm 0 = p := by
  simp [centeredChartAt_symm_apply, zero_add, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]

private theorem mem_centeredChartAt_source (p : S) : p ∈ (centeredChartAt p).source :=
  (centeredChartAt_source p).symm ▸ mem_chart_source ℂ p

private theorem zero_mem_centeredChartAt_target (p : S) : (0 : ℂ) ∈ (centeredChartAt p).target :=
  centeredChartAt_self p ▸ (centeredChartAt p).map_source (mem_centeredChartAt_source p)

/-- Local coordinate expression of `h ∈ 𝒢_p` in `centeredChartAt p`. -/
private def stabilizerChartRep (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) (p : S)
    (h : MulAction.stabilizer 𝒢 p) (z : ℂ) : ℂ :=
  centeredChartAt p ((h : 𝒢) • (centeredChartAt p).symm z)

private theorem stabilizerChartRep_zero (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) (p : S)
    (h : MulAction.stabilizer 𝒢 p) : stabilizerChartRep 𝒢 p h 0 = 0 := by
  have hp : (h : 𝒢) • p = p := h.2
  simp [stabilizerChartRep, hp]

private theorem mdifferentiable_sub_elem {𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)} (g : 𝒢) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : S ↦ g • x) :=
  (g : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S).mdifferentiable (by simp)

private theorem stabilizerChartRep_one_eventuallyEq (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) (p : S) :
    stabilizerChartRep 𝒢 p 1 =ᶠ[𝓝 0] id := by
  filter_upwards [(centeredChartAt p).open_target.mem_nhds (zero_mem_centeredChartAt_target p)]
    with z hz
  change centeredChartAt p ((1 : 𝒢) • (centeredChartAt p).symm z) = z
  rw [one_smul, (centeredChartAt p).right_inv hz]

private theorem stabilizerChartRep_mul_eventuallyEq (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) (p : S)
    (h₁ h₂ : MulAction.stabilizer 𝒢 p) :
    stabilizerChartRep 𝒢 p (h₁ * h₂) =ᶠ[𝓝 0]
      stabilizerChartRep 𝒢 p h₁ ∘ stabilizerChartRep 𝒢 p h₂ := by
  let ψ := centeredChartAt p
  have hp₂ : (h₂ : 𝒢) • p = p := h₂.2
  have hcont : ContinuousAt (fun z : ℂ ↦ (h₂ : 𝒢) • ψ.symm z) 0 :=
    (continuous_const_smul (h₂ : 𝒢)).continuousAt.comp_of_eq
      (ψ.continuousAt_symm (zero_mem_centeredChartAt_target p)) (centeredChartAt_symm_zero p)
  have hsrc : ∀ᶠ z in 𝓝 (0 : ℂ), (h₂ : 𝒢) • ψ.symm z ∈ ψ.source := by
    refine hcont.preimage_mem_nhds ?_
    rw [centeredChartAt_symm_zero p, hp₂]
    exact ψ.open_source.mem_nhds (mem_centeredChartAt_source p)
  filter_upwards [hsrc] with z hz
  simp only [stabilizerChartRep, Function.comp_apply, Subgroup.coe_mul, mul_smul]
  rw [(centeredChartAt p).left_inv hz]

private theorem stabilizerChartRep_pow_eventuallyEq (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) (p : S)
    (h : MulAction.stabilizer 𝒢 p) (j : ℕ) :
    stabilizerChartRep 𝒢 p (h ^ j) =ᶠ[𝓝 0] (stabilizerChartRep 𝒢 p h)^[j] := by
  induction j with
  | zero =>
    simpa only [pow_zero, Function.iterate_zero] using stabilizerChartRep_one_eventuallyEq 𝒢 p
  | succ j ih =>
    rw [pow_succ', Function.iterate_succ']
    exact (stabilizerChartRep_mul_eventuallyEq 𝒢 p h (h ^ j)).trans
      (ih.mono fun _ hz ↦ by simp only [Function.comp_apply, hz])

variable [IsManifold 𝓘(ℂ) 1 S]

private theorem centeredChartAt_mem_maximalAtlas (p : S) :
    centeredChartAt p ∈ maximalAtlas 𝓘(ℂ) 1 S := by
  refine (centeredChartAt p).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · exact ((contDiff_id.sub contDiff_const).contMDiff (n := 1)).comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas (chart_mem_maximalAtlas p)).mono inter_subset_left)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p)).comp
      (((contDiff_id.add contDiff_const).contMDiff (n := 1)).contMDiffOn.mono inter_subset_left)
      inter_subset_right

private theorem analyticAt_stabilizerChartRep (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) (p : S)
    (h : MulAction.stabilizer 𝒢 p) : AnalyticAt ℂ (stabilizerChartRep 𝒢 p h) 0 := by
  have hp : (h : 𝒢) • p = p := h.2
  have han := analyticAt_chart_comp_comp_symm (centeredChartAt_mem_maximalAtlas p)
    (centeredChartAt_mem_maximalAtlas p) (mem_centeredChartAt_source p)
    (hp.symm ▸ mem_centeredChartAt_source p) (.of_forall (mdifferentiable_sub_elem (h : 𝒢)))
  rwa [centeredChartAt_self p] at han

private def stabilizerDerivMonoidHom (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) (p : S) :
    MulAction.stabilizer 𝒢 p →* ℂ where
  toFun h := deriv (stabilizerChartRep 𝒢 p h) 0
  map_one' := by rw [(stabilizerChartRep_one_eventuallyEq 𝒢 p).deriv_eq, deriv_id]
  map_mul' h₁ h₂ := by
    rw [(stabilizerChartRep_mul_eventuallyEq 𝒢 p h₁ h₂).deriv_eq]
    have hd₁ : DifferentiableAt ℂ (stabilizerChartRep 𝒢 p h₁) (stabilizerChartRep 𝒢 p h₂ 0) :=
      (stabilizerChartRep_zero 𝒢 p h₂).symm ▸
        (analyticAt_stabilizerChartRep 𝒢 p h₁).differentiableAt
    rw [deriv_comp 0 hd₁ (analyticAt_stabilizerChartRep 𝒢 p h₂).differentiableAt,
      stabilizerChartRep_zero]

/-- The derivative character `λ_p : 𝒢_p →* ℂˣ` sending each element of the point stabilizer of `p`
to the complex derivative at `0` of its representation in `centeredChartAt p`. -/
def stabilizerDerivHom (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) (p : S) :
    MulAction.stabilizer 𝒢 p →* ℂˣ :=
  (stabilizerDerivMonoidHom 𝒢 p).toHomUnits

/-- Coordinate formula for `stabilizerDerivHom 𝒢 p h` as a complex derivative at `0`. -/
theorem coe_stabilizerDerivHom (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) (p : S)
    (h : MulAction.stabilizer 𝒢 p) :
    ((stabilizerDerivHom 𝒢 p h : ℂˣ) : ℂ) =
      deriv (fun z ↦ centeredChartAt p ((h : 𝒢) • (centeredChartAt p).symm z)) 0 := by rfl

/-- For any biholomorphism subgroup `𝒢`, the derivative character at `p` lands in
`rootsOfUnity (Nat.card (MulAction.stabilizer 𝒢 p)) ℂ`. -/
theorem stabilizerDerivHom_mem_rootsOfUnity (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S))
    (p : S) (h : MulAction.stabilizer 𝒢 p) :
    stabilizerDerivHom 𝒢 p h ∈ rootsOfUnity (Nat.card (MulAction.stabilizer 𝒢 p)) ℂ := by
  rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]

/-- Every value of `stabilizerDerivHom 𝒢 p` for finite `𝒢` has complex norm `1`. -/
@[simp, grind =] theorem norm_stabilizerDerivHom (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite 𝒢]
    (p : S) (h : MulAction.stabilizer 𝒢 p) : ‖((stabilizerDerivHom 𝒢 p h : ℂˣ) : ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_mem_rootsOfUnity (stabilizerDerivHom_mem_rootsOfUnity 𝒢 p h)

/-- **Faithfulness of the stabilizer derivative character.** On a connected Hausdorff Riemann
surface, a finite-order biholomorphism fixing `p` with derivative `1` at `p` is the identity. -/
theorem stabilizerDerivHom_injective [T2Space S] [ConnectedSpace S]
    (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite 𝒢] (p : S) :
    Function.Injective (stabilizerDerivHom 𝒢 p) := by
  rw [injective_iff_map_eq_one]
  intro h hh
  have hd : deriv (stabilizerChartRep 𝒢 p h) 0 = 1 := by
    have hh' : ((stabilizerDerivHom 𝒢 p h : ℂˣ) : ℂ) = 1 := congrArg Units.val hh
    rwa [coe_stabilizerDerivHom] at hh'
  let m := Nat.card (MulAction.stabilizer 𝒢 p)
  have hpow : h ^ m = 1 := pow_card_eq_one'
  have hiter : (stabilizerChartRep 𝒢 p h)^[m] =ᶠ[𝓝 0] id :=
    (stabilizerChartRep_pow_eventuallyEq 𝒢 p h m).symm.trans
      (hpow ▸ stabilizerChartRep_one_eventuallyEq 𝒢 p)
  have hrep_id : stabilizerChartRep 𝒢 p h =ᶠ[𝓝 0] id :=
    eventuallyEq_id_of_analyticAt_of_deriv_eq_one_of_iterate
      (analyticAt_stabilizerChartRep 𝒢 p h) (stabilizerChartRep_zero 𝒢 p h) hd Nat.card_pos hiter
  let ψ := centeredChartAt p
  have hp : (h : 𝒢) • p = p := h.2
  have hrep_nhds : ∀ᶠ z in 𝓝 (ψ p), stabilizerChartRep 𝒢 p h z = z :=
    (centeredChartAt_self p).symm ▸ hrep_id
  have hev_p : (fun x : S ↦ (h : 𝒢) • x) =ᶠ[𝓝 p] id := by
    filter_upwards [ψ.open_source.mem_nhds (mem_centeredChartAt_source p),
      (continuous_const_smul (h : 𝒢)).continuousAt.preimage_mem_nhds
        (hp.symm ▸ ψ.open_source.mem_nhds (mem_centeredChartAt_source p)),
      (ψ.continuousAt (mem_centeredChartAt_source p)).eventually hrep_nhds] with x hx hkx hrep
    change (h : 𝒢) • x = x
    exact ψ.injOn hkx hx (by simpa only [stabilizerChartRep, ψ, ψ.left_inv hx] using hrep)
  ext x
  exact eq_id_of_mdifferentiable_of_eventuallyEq (mdifferentiable_sub_elem (h : 𝒢)) hev_p x

/-- **Cyclic linearization isomorphism.** For a finite biholomorphism subgroup `𝒢` of a connected
Hausdorff Riemann surface `S`, the derivative character at `p` is a group isomorphism from the
point stabilizer `𝒢_p` onto the group of `|𝒢_p|`-th roots of unity. -/
def stabilizerRootsOfUnityEquiv [T2Space S] [ConnectedSpace S]
    (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite 𝒢] (p : S) :
    MulAction.stabilizer 𝒢 p ≃* rootsOfUnity (Nat.card (MulAction.stabilizer 𝒢 p)) ℂ := by
  let φ : MulAction.stabilizer 𝒢 p →* rootsOfUnity (Nat.card (MulAction.stabilizer 𝒢 p)) ℂ :=
    (stabilizerDerivHom 𝒢 p).codRestrict _ (stabilizerDerivHom_mem_rootsOfUnity 𝒢 p)
  have hφ_inj : Function.Injective φ := fun _ _ h ↦
    stabilizerDerivHom_injective 𝒢 p (Subtype.ext_iff.1 h)
  have : NeZero (Nat.card (MulAction.stabilizer 𝒢 p)) := ⟨Nat.card_pos.ne'⟩
  exact MulEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card φ).2
    ⟨hφ_inj, (Complex.card_rootsOfUnity _).symm⟩)

/-- Coercion of `stabilizerRootsOfUnityEquiv 𝒢 p h` to `ℂˣ` recovers `stabilizerDerivHom 𝒢 p h`. -/
@[simp, grind =] theorem coe_stabilizerRootsOfUnityEquiv [T2Space S] [ConnectedSpace S]
    (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite 𝒢] (p : S)
    (h : MulAction.stabilizer 𝒢 p) :
    ((stabilizerRootsOfUnityEquiv 𝒢 p h : rootsOfUnity (Nat.card (MulAction.stabilizer 𝒢 p)) ℂ) :
      ℂˣ) = stabilizerDerivHom 𝒢 p h := by rfl

/-- Every finite point stabilizer of biholomorphisms on a connected Hausdorff Riemann surface is
cyclic. -/
theorem isCyclic_stabilizer [T2Space S] [ConnectedSpace S]
    (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite 𝒢] (p : S) :
    IsCyclic (MulAction.stabilizer 𝒢 p) :=
  isCyclic_of_surjective (stabilizerRootsOfUnityEquiv 𝒢 p).symm
    (stabilizerRootsOfUnityEquiv 𝒢 p).symm.surjective

/-! ### Cartan's averaged linearizing coordinate -/

/-- Cartan's averaged holomorphic map at `p`:
`Φ_p(x) = |𝒢_p|⁻¹ ∑_{h ∈ 𝒢_p} λ_p(h)⁻¹ ψ_0(h • x)`. -/
def cartanCoord (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) (p : S) (x : S) : ℂ :=
  (Nat.card (MulAction.stabilizer 𝒢 p) : ℂ)⁻¹ *
    ∑ᶠ h : MulAction.stabilizer 𝒢 p,
      (((stabilizerDerivHom 𝒢 p h)⁻¹ : ℂˣ) : ℂ) * centeredChartAt p ((h : 𝒢) • x)

/-- Unfolding identity for `cartanCoord`. -/
theorem cartanCoord_def (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) (p : S) (x : S) :
    cartanCoord 𝒢 p x =
      (Nat.card (MulAction.stabilizer 𝒢 p) : ℂ)⁻¹ *
        ∑ᶠ h : MulAction.stabilizer 𝒢 p,
          (((stabilizerDerivHom 𝒢 p h)⁻¹ : ℂˣ) : ℂ) * centeredChartAt p ((h : 𝒢) • x) := by rfl

/-- `cartanCoord 𝒢 p` vanishes at the basepoint `p`. -/
@[simp, grind =] theorem cartanCoord_self (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) (p : S) :
    cartanCoord 𝒢 p p = 0 := by
  have hfix : ∀ h : MulAction.stabilizer 𝒢 p, (h : 𝒢) • p = p := fun h ↦ h.2
  simp [cartanCoord_def, hfix]

/-- Cartan's coordinate is `𝒢_p`-equivariant: `Φ_p(k • x) = λ_p(k) * Φ_p(x)`. -/
@[simp, grind =] theorem cartanCoord_smul (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite 𝒢] (p : S)
    (k : MulAction.stabilizer 𝒢 p) (x : S) :
    cartanCoord 𝒢 p ((k : 𝒢) • x) = ((stabilizerDerivHom 𝒢 p k : ℂˣ) : ℂ) * cartanCoord 𝒢 p x := by
  classical
  let _ : Fintype (MulAction.stabilizer 𝒢 p) := Fintype.ofFinite _
  simp only [cartanCoord_def, finsum_eq_sum_of_fintype]
  have hsum : (∑ h : MulAction.stabilizer 𝒢 p,
      (((stabilizerDerivHom 𝒢 p h)⁻¹ : ℂˣ) : ℂ) * centeredChartAt p ((h : 𝒢) • ((k : 𝒢) • x))) =
      ((stabilizerDerivHom 𝒢 p k : ℂˣ) : ℂ) *
        ∑ h' : MulAction.stabilizer 𝒢 p,
          (((stabilizerDerivHom 𝒢 p h')⁻¹ : ℂˣ) : ℂ) * centeredChartAt p ((h' : 𝒢) • x) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun h ↦ ?_
    change (((stabilizerDerivHom 𝒢 p h)⁻¹ : ℂˣ) : ℂ) *
        centeredChartAt p ((h : 𝒢) • ((k : 𝒢) • x)) =
      ((stabilizerDerivHom 𝒢 p k : ℂˣ) : ℂ) *
        ((((stabilizerDerivHom 𝒢 p (h * k))⁻¹ : ℂˣ) : ℂ) *
          centeredChartAt p (((h * k : MulAction.stabilizer 𝒢 p) : 𝒢) • x))
    rw [map_mul, mul_inv_rev, Units.val_mul, Subgroup.coe_mul, mul_smul]
    have hcancel : ((stabilizerDerivHom 𝒢 p k : ℂˣ) : ℂ) *
        (((stabilizerDerivHom 𝒢 p k)⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv _
    linear_combination centeredChartAt p ((h : 𝒢) • (k : 𝒢) • x) *
      (((stabilizerDerivHom 𝒢 p h)⁻¹ : ℂˣ) : ℂ) * hcancel.symm
  rw [hsum]
  ring

private theorem analyticAt_cartanCoord_comp_centeredChartAt_symm
    (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite 𝒢] (p : S) :
    AnalyticAt ℂ (fun z ↦ cartanCoord 𝒢 p ((centeredChartAt p).symm z)) 0 := by
  classical
  let _ : Fintype (MulAction.stabilizer 𝒢 p) := Fintype.ofFinite _
  have hsum : ∀ s : Finset (MulAction.stabilizer 𝒢 p),
      AnalyticAt ℂ (fun z ↦ ∑ h ∈ s,
        (((stabilizerDerivHom 𝒢 p h)⁻¹ : ℂˣ) : ℂ) * stabilizerChartRep 𝒢 p h z) 0 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) 0)
    | cons a s ha ih =>
      exact (((analyticAt_const (v := (((stabilizerDerivHom 𝒢 p a)⁻¹ : ℂˣ) : ℂ))).mul
        (analyticAt_stabilizerChartRep 𝒢 p a)).add ih).congr
        (.of_forall fun z ↦ by simp [Finset.sum_insert ha])
  exact ((analyticAt_const (v := (Nat.card (MulAction.stabilizer 𝒢 p) : ℂ)⁻¹)).mul
    (hsum Finset.univ)).congr (.of_forall fun z ↦ by
      simp [cartanCoord_def, finsum_eq_sum_of_fintype, stabilizerChartRep])

/-- In `centeredChartAt p`, Cartan's averaged map has complex derivative `1` at `0`. -/
theorem hasDerivAt_cartanCoord_comp_centeredChartAt_symm (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S))
    [Finite 𝒢] (p : S) :
    HasDerivAt (fun z ↦ cartanCoord 𝒢 p ((centeredChartAt p).symm z)) 1 0 := by
  classical
  let _ : Fintype (MulAction.stabilizer 𝒢 p) := Fintype.ofFinite _
  have hterm : ∀ h : MulAction.stabilizer 𝒢 p,
      HasDerivAt (fun z ↦ (((stabilizerDerivHom 𝒢 p h)⁻¹ : ℂˣ) : ℂ) *
        stabilizerChartRep 𝒢 p h z) 1 0 := fun h ↦ by
    have hd : HasDerivAt (stabilizerChartRep 𝒢 p h) ((stabilizerDerivHom 𝒢 p h : ℂˣ) : ℂ) 0 :=
      (analyticAt_stabilizerChartRep 𝒢 p h).differentiableAt.hasDerivAt
    simpa only [Units.inv_mul] using hd.const_mul (((stabilizerDerivHom 𝒢 p h)⁻¹ : ℂˣ) : ℂ)
  have hsum : HasDerivAt (fun z ↦ ∑ h : MulAction.stabilizer 𝒢 p,
      (((stabilizerDerivHom 𝒢 p h)⁻¹ : ℂˣ) : ℂ) * stabilizerChartRep 𝒢 p h z)
      (Fintype.card (MulAction.stabilizer 𝒢 p) : ℂ) 0 := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) fun h _ ↦ hterm h
  rw [← Nat.card_eq_fintype_card (α := MulAction.stabilizer 𝒢 p)] at hsum
  have hm : (Nat.card (MulAction.stabilizer 𝒢 p) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  exact ((hsum.const_mul (Nat.card (MulAction.stabilizer 𝒢 p) : ℂ)⁻¹).congr_deriv
    (inv_mul_cancel₀ hm)).congr_of_eventuallyEq (.of_forall fun z ↦ by
      simp [cartanCoord_def, finsum_eq_sum_of_fintype, stabilizerChartRep])

end StabilizerLinearization

/-! ### Precisely invariant linearizing slices and complex structure on the orbit space -/

section QuotientManifold

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite 𝒢]

private structure LinearizingSlice (p : S) where
  slice : SubMulAction (MulAction.stabilizer 𝒢 p) S
  radius : ℝ
  chart : OpenPartialHomeomorph S ℂ
  radius_pos : 0 < radius
  isOpen_slice : IsOpen (slice : Set S)
  mem_self : p ∈ slice
  mem_stabilizer : ∀ (g : 𝒢) (y : S), y ∈ slice → g • y ∈ slice → g ∈ MulAction.stabilizer 𝒢 p
  chart_mem_atlas : chart ∈ maximalAtlas 𝓘(ℂ) 1 S
  chart_source : chart.source = (slice : Set S)
  chart_target : chart.target = Metric.ball 0 radius
  chart_self : chart p = 0
  chart_eq_cartanCoord : ∀ x ∈ slice, chart x = cartanCoord 𝒢 p x

private theorem nonempty_linearizingSlice (p : S) : Nonempty (LinearizingSlice 𝒢 p) := by
  let B := {g : 𝒢 // g • p ≠ p}
  choose u v hu hv huv using fun g : B ↦ t2_separation_nhds g.2
  let W₀ : Set S := ⋂ g : B, ((fun y : S ↦ g.1 • y) ⁻¹' u g ∩ v g)
  have hW₀ : W₀ ∈ 𝓝 p := iInter_mem.2 fun g ↦
    inter_mem ((continuous_const_smul g.1).continuousAt (hu g)) (hv g)
  have hW₀_sep : ∀ (g : 𝒢) (y : S), y ∈ W₀ → g • y ∈ W₀ → g ∈ MulAction.stabilizer 𝒢 p := by
    intro g y hy hgy
    by_contra hnot
    exact (huv ⟨g, hnot⟩).le_bot ⟨(mem_iInter.1 hy ⟨g, hnot⟩).1, (mem_iInter.1 hgy ⟨g, hnot⟩).2⟩
  let ψ := centeredChartAt p
  let Gc : ℂ → ℂ := fun z ↦ cartanCoord 𝒢 p (ψ.symm z)
  have hfderiv : fderiv ℂ Gc 0 = (ContinuousLinearEquiv.refl ℂ ℂ : ℂ →L[ℂ] ℂ) := by
    rw [(hasDerivAt_cartanCoord_comp_centeredChartAt_symm 𝒢 p).hasFDerivAt.fderiv]
    ext
    simp
  have hs_nhds : ψ.target ∩ ψ.symm ⁻¹' W₀ ∈ 𝓝 (0 : ℂ) :=
    inter_mem (ψ.open_target.mem_nhds (zero_mem_centeredChartAt_target p))
      ((ψ.continuousAt_symm (zero_mem_centeredChartAt_target p)).preimage_mem_nhds
        (centeredChartAt_symm_zero p ▸ hW₀))
  obtain ⟨Θ, hΘ_coe, h0Θ, hΘ_sub, hΘ_an, hΘ_inv_an⟩ :=
    (analyticAt_cartanCoord_comp_centeredChartAt_symm 𝒢 p).exists_openPartialHomeomorph
      hfderiv hs_nhds
  let e₀ : OpenPartialHomeomorph S ℂ := ψ.trans Θ
  have he₀_atlas : e₀ ∈ maximalAtlas 𝓘(ℂ) 1 S := by
    refine e₀.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact ((hΘ_coe.symm ▸ hΘ_an).contDiffOn_of_completeSpace.contMDiffOn).comp
        ((contMDiffOn_of_mem_maximalAtlas (centeredChartAt_mem_maximalAtlas p)).mono
          inter_subset_left) inter_subset_right
    · exact (contMDiffOn_symm_of_mem_maximalAtlas (centeredChartAt_mem_maximalAtlas p)).comp
        (hΘ_inv_an.contDiffOn_of_completeSpace.contMDiffOn.mono inter_subset_left)
        inter_subset_right
  have hp_e₀ : p ∈ e₀.source := ⟨mem_centeredChartAt_source p, by simpa [ψ] using h0Θ⟩
  have he₀_apply : ∀ x ∈ e₀.source, e₀ x = cartanCoord 𝒢 p x := fun x hx ↦ by
    change Θ (ψ x) = cartanCoord 𝒢 p x
    rw [hΘ_coe]
    exact congrArg (cartanCoord 𝒢 p) (ψ.left_inv hx.1)
  have he₀_p : e₀ p = 0 := by rw [he₀_apply p hp_e₀, cartanCoord_self]
  have he₀_W₀ : e₀.source ⊆ W₀ := fun x hx ↦ by
    have h2 : ψ.symm (ψ x) ∈ W₀ := (hΘ_sub hx.2).2
    rwa [ψ.left_inv hx.1] at h2
  let V₁ : Set S := ⋂ h : MulAction.stabilizer 𝒢 p, (fun x : S ↦ (h : 𝒢) • x) ⁻¹' e₀.source
  have hV₁_open : IsOpen V₁ := isOpen_iInter_of_finite fun h ↦
    e₀.open_source.preimage (continuous_const_smul (h : 𝒢))
  have hp_V₁ : p ∈ V₁ := mem_iInter.2 fun h ↦ by
    have hp_fix : (h : 𝒢) • p = p := h.2
    simpa [hp_fix] using hp_e₀
  have hV₁_sub : V₁ ⊆ e₀.source := fun _ hx ↦ by simpa using mem_iInter.1 hx 1
  have hV₁_inv : ∀ (h : MulAction.stabilizer 𝒢 p) {x : S}, x ∈ V₁ → (h : 𝒢) • x ∈ V₁ :=
    fun h _ hx ↦ mem_iInter.2 fun k ↦ by
      simpa only [mem_preimage, ← mul_smul, ← Subgroup.coe_mul] using mem_iInter.1 hx (k * h)
  have himg_open : IsOpen (e₀.target ∩ e₀.symm ⁻¹' V₁) :=
    e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target hV₁_open
  have h0_img : (0 : ℂ) ∈ e₀.target ∩ e₀.symm ⁻¹' V₁ := ⟨he₀_p ▸ e₀.map_source hp_e₀, by
    change e₀.symm 0 ∈ V₁
    rwa [← he₀_p, e₀.left_inv hp_e₀]⟩
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.1 himg_open 0 h0_img
  let D_set : Set S := V₁ ∩ e₀ ⁻¹' Metric.ball 0 r
  have hD_open : IsOpen D_set :=
    (e₀.continuousOn.mono hV₁_sub).isOpen_inter_preimage hV₁_open isOpen_ball
  let D : SubMulAction (MulAction.stabilizer 𝒢 p) S :=
    { carrier := D_set
      smul_mem' := fun h x hx ↦ by
        have hxV : (h : 𝒢) • x ∈ V₁ := hV₁_inv h hx.1
        refine ⟨hxV, ?_⟩
        change e₀ ((h : 𝒢) • x) ∈ Metric.ball 0 r
        rw [he₀_apply _ (hV₁_sub hxV), cartanCoord_smul,
          ← he₀_apply _ (hV₁_sub hx.1), mem_ball_zero_iff, norm_mul, norm_stabilizerDerivHom,
          one_mul]
        exact mem_ball_zero_iff.1 hx.2 }
  let φ : OpenPartialHomeomorph S ℂ := e₀.restrOpen D_set hD_open
  have hφ_src : φ.source = D_set := inter_eq_right.2 (inter_subset_left.trans hV₁_sub)
  have hφ_tgt : φ.target = Metric.ball 0 r := by
    ext w
    refine ⟨fun hwt ↦ ?_, fun hw ↦ ?_⟩
    · have hw_src : φ.symm w ∈ φ.source := φ.map_target hwt
      have hw_eq : e₀ (φ.symm w) = w := φ.right_inv hwt
      rw [hφ_src] at hw_src
      simpa only [mem_preimage, hw_eq] using hw_src.2
    · obtain ⟨hwt, hwV⟩ := hr_ball hw
      have hw_src : e₀.symm w ∈ φ.source := by
        rw [hφ_src]
        exact ⟨hwV, by simpa only [mem_preimage, e₀.right_inv hwt] using hw⟩
      have hw_eq : φ (e₀.symm w) = w := e₀.right_inv hwt
      exact hw_eq ▸ φ.map_source hw_src
  have hφ_atlas : φ ∈ maximalAtlas 𝓘(ℂ) 1 S :=
    φ.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he₀_atlas).mono
        (hφ_src ▸ inter_subset_left.trans hV₁_sub))
      ((contMDiffOn_symm_of_mem_maximalAtlas he₀_atlas).mono
        (hφ_tgt ▸ fun _ hw ↦ (hr_ball hw).1))
  exact ⟨⟨D, r, φ, hr, hD_open, ⟨hp_V₁, by simp [he₀_p, hr]⟩,
    fun g y hy hgy ↦ hW₀_sep g y (he₀_W₀ (hV₁_sub hy.1)) (he₀_W₀ (hV₁_sub hgy.1)),
    hφ_atlas, hφ_src, hφ_tgt, he₀_p, fun x hx ↦ he₀_apply x (hV₁_sub hx.1)⟩⟩

private def sliceAt (p : S) : LinearizingSlice 𝒢 p :=
  Classical.choice (nonempty_linearizingSlice 𝒢 p)

variable [ConnectedSpace S]

private theorem sliceAt_chart_smul (p : S) (h : MulAction.stabilizer 𝒢 p) {x : S}
    (hx : x ∈ (sliceAt 𝒢 p).slice) :
    (sliceAt 𝒢 p).chart ((h : 𝒢) • x) =
      stabilizerRootsOfUnityEquiv 𝒢 p h • (sliceAt 𝒢 p).chart x := by
  have hkx : (h : 𝒢) • x ∈ (sliceAt 𝒢 p).slice := (sliceAt 𝒢 p).slice.smul_mem h hx
  rw [(sliceAt 𝒢 p).chart_eq_cartanCoord _ hkx, (sliceAt 𝒢 p).chart_eq_cartanCoord _ hx,
    cartanCoord_smul, rootsOfUnity.smul_eq_mul, coe_stabilizerRootsOfUnityEquiv]

private def sliceHomeomorph (p : S) :
    (sliceAt 𝒢 p).slice ≃ₜ
      rootsOfUnityBall (Nat.card (MulAction.stabilizer 𝒢 p)) (sliceAt 𝒢 p).radius where
  toFun x := ⟨(sliceAt 𝒢 p).chart x.1, mem_rootsOfUnityBall.2 <| mem_ball_zero_iff.1 <|
    (sliceAt 𝒢 p).chart_target ▸
      (sliceAt 𝒢 p).chart.map_source ((sliceAt 𝒢 p).chart_source.symm ▸ x.2)⟩
  invFun u := ⟨(sliceAt 𝒢 p).chart.symm u.1, SetLike.mem_coe.1 ((sliceAt 𝒢 p).chart_source ▸
    (sliceAt 𝒢 p).chart.map_target
      ((sliceAt 𝒢 p).chart_target.symm ▸ mem_ball_zero_iff.2 (mem_rootsOfUnityBall.1 u.2)))⟩
  left_inv x := Subtype.ext ((sliceAt 𝒢 p).chart.left_inv ((sliceAt 𝒢 p).chart_source.symm ▸ x.2))
  right_inv u := Subtype.ext ((sliceAt 𝒢 p).chart.right_inv
    ((sliceAt 𝒢 p).chart_target.symm ▸ mem_ball_zero_iff.2 (mem_rootsOfUnityBall.1 u.2)))
  continuous_toFun := Continuous.subtype_mk
    ((sliceAt 𝒢 p).chart.continuousOn.comp_continuous continuous_subtype_val
      fun x ↦ (sliceAt 𝒢 p).chart_source.symm ▸ x.2) _
  continuous_invFun := Continuous.subtype_mk
    ((sliceAt 𝒢 p).chart.continuousOn_symm.comp_continuous continuous_subtype_val
      fun u ↦ (sliceAt 𝒢 p).chart_target.symm ▸ mem_ball_zero_iff.2 (mem_rootsOfUnityBall.1 u.2)) _

private theorem sliceHomeomorph_orbitRel_iff (p : S) (x y : (sliceAt 𝒢 p).slice) :
    orbitRel (MulAction.stabilizer 𝒢 p) (sliceAt 𝒢 p).slice x y ↔
      orbitRel (rootsOfUnity (Nat.card (MulAction.stabilizer 𝒢 p)) ℂ)
        (rootsOfUnityBall (Nat.card (MulAction.stabilizer 𝒢 p)) (sliceAt 𝒢 p).radius)
        (sliceHomeomorph 𝒢 p x) (sliceHomeomorph 𝒢 p y) := by
  rw [orbitRel_apply, orbitRel_apply, mem_orbit_iff, mem_orbit_iff]
  refine (stabilizerRootsOfUnityEquiv 𝒢 p).toEquiv.exists_congr fun h ↦ ?_
  rw [← (sliceHomeomorph 𝒢 p).injective.eq_iff, Subtype.ext_iff, Subtype.ext_iff]
  simp only [sliceHomeomorph, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, SubMulAction.val_smul]
  change (sliceAt 𝒢 p).chart ((h : 𝒢) • (y : S)) = (sliceAt 𝒢 p).chart x ↔
    stabilizerRootsOfUnityEquiv 𝒢 p h • (sliceAt 𝒢 p).chart y = (sliceAt 𝒢 p).chart x
  rw [sliceAt_chart_smul 𝒢 p h y.2]

private def sliceQuotientHomeomorph (p : S) :
    orbitRel.Quotient (MulAction.stabilizer 𝒢 p) (sliceAt 𝒢 p).slice ≃ₜ
      Metric.ball (0 : ℂ) ((sliceAt 𝒢 p).radius ^ Nat.card (MulAction.stabilizer 𝒢 p)) :=
  have : NeZero (Nat.card (MulAction.stabilizer 𝒢 p)) := ⟨Nat.card_pos.ne'⟩
  (Homeomorph.Quotient.congr (sliceHomeomorph 𝒢 p) (sliceHomeomorph_orbitRel_iff 𝒢 p)).trans
    (rootsOfUnityBallQuotientHomeomorph (sliceAt 𝒢 p).radius_pos.le)

private instance instNonemptySliceQuotient (p : S) :
    Nonempty (orbitRel.Quotient (MulAction.stabilizer 𝒢 p) (sliceAt 𝒢 p).slice) :=
  ⟨Quotient.mk _ ⟨p, (sliceAt 𝒢 p).mem_self⟩⟩

private instance instNonemptySliceBall (p : S) :
    Nonempty (Metric.ball (0 : ℂ) ((sliceAt 𝒢 p).radius ^ Nat.card (MulAction.stabilizer 𝒢 p))) :=
  (Metric.nonempty_ball.2 (pow_pos (sliceAt 𝒢 p).radius_pos _)).to_subtype

/-- Holomorphic chart on `MulAction.orbitRel.Quotient 𝒢 S` centered at the orbit of `p : S`. -/
def quotientChartAt (p : S) :
    OpenPartialHomeomorph (MulAction.orbitRel.Quotient 𝒢 S) ℂ :=
  let hopen : IsOpenEmbedding (sliceAt 𝒢 p).slice.orbitRelQuotientMap :=
    (sliceAt 𝒢 p).slice.isOpenEmbedding_orbitRelQuotientMap (sliceAt 𝒢 p).isOpen_slice
      (sliceAt 𝒢 p).mem_stabilizer
  ((hopen.toOpenPartialHomeomorph _).symm.transHomeomorph (sliceQuotientHomeomorph 𝒢 p)).trans
    (isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)

private theorem quotientChartAt_source (p : S) :
    (quotientChartAt 𝒢 p).source = Set.range (sliceAt 𝒢 p).slice.orbitRelQuotientMap := by
  simp [quotientChartAt, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target]

private theorem quotientChartAt_target (p : S) :
    (quotientChartAt 𝒢 p).target =
      Metric.ball 0 ((sliceAt 𝒢 p).radius ^ Nat.card (MulAction.stabilizer 𝒢 p)) := by
  ext z
  simp [quotientChartAt, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target]

private theorem quotientChartAt_mk (p : S) {x : S} (hx : x ∈ (sliceAt 𝒢 p).slice) :
    quotientChartAt 𝒢 p (Quotient.mk (MulAction.orbitRel 𝒢 S) x) =
      (sliceAt 𝒢 p).chart x ^ Nat.card (MulAction.stabilizer 𝒢 p) := by
  have _ : NeZero (Nat.card (MulAction.stabilizer 𝒢 p)) := ⟨Nat.card_pos.ne'⟩
  have hopen : IsOpenEmbedding (sliceAt 𝒢 p).slice.orbitRelQuotientMap :=
    (sliceAt 𝒢 p).slice.isOpenEmbedding_orbitRelQuotientMap (sliceAt 𝒢 p).isOpen_slice
      (sliceAt 𝒢 p).mem_stabilizer
  have hsymm : (hopen.toOpenPartialHomeomorph _).symm
      (Quotient.mk (MulAction.orbitRel 𝒢 S) x) = Quotient.mk _ ⟨x, hx⟩ := by
    rw [← (sliceAt 𝒢 p).slice.orbitRelQuotientMap_mk ⟨x, hx⟩]
    exact (hopen.toOpenPartialHomeomorph _).left_inv trivial
  simp [quotientChartAt, hsymm, sliceQuotientHomeomorph, sliceHomeomorph]

private theorem quotientChartAt_symm_pow (p : S) {w : ℂ} (hw : ‖w‖ < (sliceAt 𝒢 p).radius) :
    (quotientChartAt 𝒢 p).symm (w ^ Nat.card (MulAction.stabilizer 𝒢 p)) =
      Quotient.mk (MulAction.orbitRel 𝒢 S) ((sliceAt 𝒢 p).chart.symm w) := by
  have hwb : w ∈ (sliceAt 𝒢 p).chart.target :=
    (sliceAt 𝒢 p).chart_target.symm ▸ mem_ball_zero_iff.2 hw
  have hx : (sliceAt 𝒢 p).chart.symm w ∈ (sliceAt 𝒢 p).slice := by
    rw [← SetLike.mem_coe, ← (sliceAt 𝒢 p).chart_source]
    exact (sliceAt 𝒢 p).chart.map_target hwb
  have hq_src : Quotient.mk (MulAction.orbitRel 𝒢 S) ((sliceAt 𝒢 p).chart.symm w) ∈
      (quotientChartAt 𝒢 p).source := by
    rw [quotientChartAt_source]
    exact ⟨Quotient.mk _ ⟨_, hx⟩, (sliceAt 𝒢 p).slice.orbitRelQuotientMap_mk _⟩
  have heq := quotientChartAt_mk 𝒢 p hx
  rw [(sliceAt 𝒢 p).chart.right_inv hwb] at heq
  exact heq ▸ (quotientChartAt 𝒢 p).left_inv hq_src

private theorem mem_quotientChartAt_source_iff (p : S) {x : S} :
    Quotient.mk (MulAction.orbitRel 𝒢 S) x ∈ (quotientChartAt 𝒢 p).source ↔
      ∃ g : 𝒢, g • x ∈ (sliceAt 𝒢 p).slice := by
  rw [quotientChartAt_source, SubMulAction.range_orbitRelQuotientMap]
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ⟨g • x, hg, Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)⟩⟩
  rintro ⟨y, hy, hxy⟩
  obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hxy)
  exact ⟨g, hy⟩

private theorem mdifferentiableAt_quotientChartAt_comp_mk (p : S) {x : S}
    (hx : Quotient.mk (MulAction.orbitRel 𝒢 S) x ∈ (quotientChartAt 𝒢 p).source) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y : S ↦ quotientChartAt 𝒢 p (Quotient.mk (MulAction.orbitRel 𝒢 S) y)) x := by
  obtain ⟨g, hg⟩ := (mem_quotientChartAt_source_iff 𝒢 p).1 hx
  have hev : (fun y : S ↦ quotientChartAt 𝒢 p (Quotient.mk (MulAction.orbitRel 𝒢 S) y)) =ᶠ[𝓝 x]
      fun y ↦ (sliceAt 𝒢 p).chart (g • y) ^ Nat.card (MulAction.stabilizer 𝒢 p) := by
    filter_upwards [(continuous_const_smul g).continuousAt
      ((sliceAt 𝒢 p).isOpen_slice.mem_nhds hg)] with y hy
    have hq : Quotient.mk (MulAction.orbitRel 𝒢 S) y =
        Quotient.mk (MulAction.orbitRel 𝒢 S) (g • y) :=
      (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)).symm
    rw [hq, quotientChartAt_mk 𝒢 p hy]
  have hchart_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (sliceAt 𝒢 p).chart (g • x) :=
    (contMDiffAt_of_mem_maximalAtlas (sliceAt 𝒢 p).chart_mem_atlas
      ((sliceAt 𝒢 p).chart_source.symm ▸ hg)).mdifferentiableAt one_ne_zero
  have hpow_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun z : ℂ ↦ z ^ Nat.card (MulAction.stabilizer 𝒢 p)) :=
    (contDiff_id.pow _).contMDiff.mdifferentiable one_ne_zero
  exact ((hpow_md _).comp x (hchart_md.comp x (mdifferentiable_sub_elem g x))).congr_of_eventuallyEq
    hev

private theorem differentiableOn_comp_quotientChartAt_symm (p : S)
    {F : MulAction.orbitRel.Quotient 𝒢 S → ℂ} {V : Set ℂ} (hV_open : IsOpen V)
    (hV_sub : V ⊆ (quotientChartAt 𝒢 p).target)
    (hF : ∀ w₀ : ℂ, ‖w₀‖ < (sliceAt 𝒢 p).radius →
      w₀ ^ Nat.card (MulAction.stabilizer 𝒢 p) ∈ V →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F ∘ Quotient.mk (MulAction.orbitRel 𝒢 S))
        ((sliceAt 𝒢 p).chart.symm w₀)) :
    DifferentiableOn ℂ (F ∘ (quotientChartAt 𝒢 p).symm) V := by
  let m := Nat.card (MulAction.stabilizer 𝒢 p)
  have _ : NeZero m := ⟨Nat.card_pos.ne'⟩
  have hV_ball : V ⊆ Metric.ball 0 ((sliceAt 𝒢 p).radius ^ m) :=
    hV_sub.trans (quotientChartAt_target 𝒢 p).subset
  let U : Set ℂ := Metric.ball 0 (sliceAt 𝒢 p).radius ∩ (· ^ m) ⁻¹' V
  have hU_open : IsOpen U := isOpen_ball.inter (hV_open.preimage (continuous_pow m))
  let G : ℂ → ℂ := fun w ↦ (F ∘ (quotientChartAt 𝒢 p).symm) (w ^ m)
  have hG_inv : ∀ w ∈ U, ∀ ζ : rootsOfUnity m ℂ, G (ζ • w) = G w := fun w _ ζ ↦ by
    simp only [G, rootsOfUnity.smul_pow]
  have hG_diff : DifferentiableOn ℂ G U := fun w₀ ⟨hw₀_ball, hw₀V⟩ ↦ by
    have hw₀ : ‖w₀‖ < (sliceAt 𝒢 p).radius := mem_ball_zero_iff.1 hw₀_ball
    have hw₀_tgt : w₀ ∈ (sliceAt 𝒢 p).chart.target :=
      (sliceAt 𝒢 p).chart_target.symm ▸ hw₀_ball
    have hsymm_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (sliceAt 𝒢 p).chart.symm w₀ :=
      (contMDiffOn_symm_of_mem_maximalAtlas (sliceAt 𝒢 p).chart_mem_atlas).contMDiffAt
        ((sliceAt 𝒢 p).chart.open_target.mem_nhds hw₀_tgt) |>.mdifferentiableAt one_ne_zero
    have hcomp : DifferentiableAt ℂ
        (fun w ↦ F (Quotient.mk (MulAction.orbitRel 𝒢 S) ((sliceAt 𝒢 p).chart.symm w))) w₀ :=
      mdifferentiableAt_iff_differentiableAt.1 ((hF w₀ hw₀ hw₀V).comp w₀ hsymm_md)
    refine (hcomp.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hw₀_ball] with w hw
    exact congrArg F (quotientChartAt_symm_pow 𝒢 p (mem_ball_zero_iff.1 hw))
  have hdesc := TauCeti.differentiableOn_descendPow hU_open hG_diff hG_inv
  have himg : (· ^ m) '' U = V := by
    rw [Set.image_inter_preimage, image_pow_ball (sliceAt 𝒢 p).radius_pos.le,
      inter_eq_right.2 hV_ball]
  rwa [TauCeti.descendPow_comp_pow, himg] at hdesc

/-- Complex-analytic chart atlas on the orbit space `MulAction.orbitRel.Quotient 𝒢 S` of a connected
Hausdorff Riemann surface by a finite subgroup of biholomorphisms. -/
scoped instance instChartedSpaceOrbitRelQuotient :
    ChartedSpace ℂ (MulAction.orbitRel.Quotient 𝒢 S) where
  atlas := Set.range (quotientChartAt 𝒢)
  chartAt q := quotientChartAt 𝒢 q.out
  mem_chart_source q := by
    have hout : Quotient.mk (MulAction.orbitRel 𝒢 S) q.out ∈ (quotientChartAt 𝒢 q.out).source :=
      (mem_quotientChartAt_source_iff 𝒢 q.out).2 ⟨1, by simpa using (sliceAt 𝒢 q.out).mem_self⟩
    rwa [Quotient.out_eq q] at hout
  chart_mem_atlas q := ⟨q.out, rfl⟩

private theorem chartAt_orbitRelQuotient_eq (q : MulAction.orbitRel.Quotient 𝒢 S) :
    chartAt ℂ q = quotientChartAt 𝒢 q.out :=
  rfl

private theorem quotientChartAt_mem_atlas (p : S) :
    quotientChartAt 𝒢 p ∈ atlas ℂ (MulAction.orbitRel.Quotient 𝒢 S) :=
  ⟨p, rfl⟩

/-- **Quotient complex manifold structure.** For a finite subgroup `𝒢` of biholomorphisms of a
connected Hausdorff Riemann surface `S`, the orbit space `MulAction.orbitRel.Quotient 𝒢 S` is a
complex-analytic `1`-dimensional manifold (`IsManifold 𝓘(ℂ) ω`). -/
scoped instance instIsManifoldOrbitRelQuotient :
    IsManifold 𝓘(ℂ) ω (MulAction.orbitRel.Quotient 𝒢 S) := by
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω _ fun e e' he he' ↦ ?_
  obtain ⟨p, rfl⟩ : e ∈ Set.range (quotientChartAt 𝒢) := he
  obtain ⟨p', rfl⟩ : e' ∈ Set.range (quotientChartAt 𝒢) := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, range_id, inter_univ, preimage_id_eq, id_eq,
    OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.coe_trans]
  have hV_open : IsOpen ((quotientChartAt 𝒢 p).target ∩
      (quotientChartAt 𝒢 p).symm ⁻¹' (quotientChartAt 𝒢 p').source) :=
    (quotientChartAt 𝒢 p).continuousOn_symm.isOpen_inter_preimage
      (quotientChartAt 𝒢 p).open_target (quotientChartAt 𝒢 p').open_source
  refine (differentiableOn_comp_quotientChartAt_symm 𝒢 p hV_open inter_subset_left
    fun w₀ hw₀ hw₀V ↦ ?_).contDiffOn hV_open
  have hpre : (quotientChartAt 𝒢 p).symm (w₀ ^ Nat.card (MulAction.stabilizer 𝒢 p)) ∈
      (quotientChartAt 𝒢 p').source := hw₀V.2
  rw [quotientChartAt_symm_pow 𝒢 p hw₀] at hpre
  exact mdifferentiableAt_quotientChartAt_comp_mk 𝒢 p' hpre

/-- **Holomorphy of the orbit projection.** The canonical projection
`S → MulAction.orbitRel.Quotient 𝒢 S` is holomorphic. -/
theorem mdifferentiable_quotientMk :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Quotient.mk (MulAction.orbitRel 𝒢 S)) := fun x ↦ by
  let q := Quotient.mk (MulAction.orbitRel 𝒢 S) x
  have hsrc : q ∈ (quotientChartAt 𝒢 q.out).source :=
    chartAt_orbitRelQuotient_eq 𝒢 q ▸ mem_chart_source ℂ q
  refine (mdifferentiableAt_iff_target (x := x)).2 ⟨continuous_quot_mk.continuousAt, ?_⟩
  simpa only [extChartAt_coe, modelWithCornersSelf_coe, id_eq, chartAt_orbitRelQuotient_eq,
    Function.comp_def] using mdifferentiableAt_quotientChartAt_comp_mk 𝒢 q.out hsrc

/-- **Universal property of the quotient Riemann surface.** A map out of
`MulAction.orbitRel.Quotient 𝒢 S` into a Riemann surface `Y` is holomorphic if and only if its
composition with the orbit projection is holomorphic. -/
theorem mdifferentiable_comp_quotientMk_iff {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 Y] {f : MulAction.orbitRel.Quotient 𝒢 S → Y} :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f ∘ Quotient.mk (MulAction.orbitRel 𝒢 S)) ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  refine ⟨fun hf q ↦ ?_, fun hf ↦ hf.comp (mdifferentiable_quotientMk 𝒢)⟩
  have hf_cont : Continuous f :=
    MulAction.isOpenQuotientMap_quotientMk.isQuotientMap.continuous_iff.2 hf.continuous
  refine (mdifferentiableAt_iff_target (x := q)).2 ⟨hf_cont.continuousAt, ?_⟩
  let p := q.out
  let e := quotientChartAt 𝒢 p
  let c' := chartAt ℂ (f q)
  have hqe : q ∈ e.source := Quotient.out_eq q ▸ (mem_quotientChartAt_source_iff 𝒢 p).2
    ⟨1, by simpa using (sliceAt 𝒢 p).mem_self⟩
  let V : Set ℂ := e.target ∩ (f ∘ e.symm) ⁻¹' c'.source
  have hV_open : IsOpen V :=
    (hf_cont.continuousOn.comp e.continuousOn_symm (mapsTo_univ _ _)).isOpen_inter_preimage
      e.open_target c'.open_source
  have hdiff_V : DifferentiableOn ℂ ((c' ∘ f) ∘ e.symm) V :=
    differentiableOn_comp_quotientChartAt_symm 𝒢 p hV_open inter_subset_left fun w₀ hw₀ hw₀V ↦ by
      let y₀ := (sliceAt 𝒢 p).chart.symm w₀
      have hpre : f (e.symm (w₀ ^ Nat.card (MulAction.stabilizer 𝒢 p))) ∈ c'.source := hw₀V.2
      rw [quotientChartAt_symm_pow 𝒢 p hw₀] at hpre
      have hc'_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c'
          ((f ∘ Quotient.mk (MulAction.orbitRel 𝒢 S)) y₀) :=
        (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (f q)) hpre).mdifferentiableAt
          one_ne_zero
      exact MDifferentiableAt.comp (g := c') y₀ hc'_at (hf y₀)
  have hqe_V : e q ∈ V := ⟨e.map_source hqe, by
    simp only [mem_preimage, Function.comp_apply, e.left_inv hqe]
    exact mem_chart_source ℂ (f q)⟩
  have hmd_e : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e q :=
    (contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas (quotientChartAt_mem_atlas 𝒢 p))
      hqe).mdifferentiableAt one_ne_zero
  refine ((mdifferentiableAt_iff_differentiableAt.2
    (hdiff_V.differentiableAt (hV_open.mem_nhds hqe_V))).comp q hmd_e).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hqe] with r hr
  simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq, e.left_inv hr,
    c']

/-! ### Local multiplicity, bundled quotient map, degree, and branch-order multiset -/

/-- At every `p : S`, the orbit projection `S → S / 𝒢` has local multiplicity `|𝒢_p|`. -/
theorem localMultiplicity_quotientMk (p : S) :
    localMultiplicity (Quotient.mk (MulAction.orbitRel 𝒢 S)) p =
      Nat.card (MulAction.stabilizer 𝒢 p) := by
  let e := (sliceAt 𝒢 p).chart
  let e' := quotientChartAt 𝒢 p
  have hp_e : p ∈ e.source := (sliceAt 𝒢 p).chart_source.symm ▸ (sliceAt 𝒢 p).mem_self
  have hp_e' : Quotient.mk (MulAction.orbitRel 𝒢 S) p ∈ e'.source :=
    (mem_quotientChartAt_source_iff 𝒢 p).2 ⟨1, by simpa using (sliceAt 𝒢 p).mem_self⟩
  have he'p : e' (Quotient.mk (MulAction.orbitRel 𝒢 S) p) = 0 := by
    rw [quotientChartAt_mk 𝒢 p (sliceAt 𝒢 p).mem_self, (sliceAt 𝒢 p).chart_self,
      zero_pow Nat.card_pos.ne']
  have hpow : (fun z ↦ e' (Quotient.mk (MulAction.orbitRel 𝒢 S) (e.symm z))) =ᶠ[𝓝 0]
      fun z : ℂ ↦ z ^ Nat.card (MulAction.stabilizer 𝒢 p) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (sliceAt 𝒢 p).radius_pos)] with z hz
    have hzt : z ∈ e.target := (sliceAt 𝒢 p).chart_target.symm ▸ hz
    have hzs : e.symm z ∈ (sliceAt 𝒢 p).slice := by
      rw [← SetLike.mem_coe, ← (sliceAt 𝒢 p).chart_source]
      exact e.map_target hzt
    rw [quotientChartAt_mk 𝒢 p hzs, e.right_inv hzt]
  exact localMultiplicity_eq_of_coordinate_eventuallyEq_pow_zero
    (sliceAt 𝒢 p).chart_mem_atlas (subset_maximalAtlas (quotientChartAt_mem_atlas 𝒢 p)) hp_e hp_e'
    (.of_forall (mdifferentiable_quotientMk 𝒢)) (sliceAt 𝒢 p).chart_self he'p hpow

/-- The canonical orbit projection `S → S / 𝒢` bundled as a `FiniteHolomorphicMap`. -/
def quotientFiniteHolomorphicMap :
    FiniteHolomorphicMap S (MulAction.orbitRel.Quotient 𝒢 S) where
  toFun := Quotient.mk (MulAction.orbitRel 𝒢 S)
  holomorphic := mdifferentiable_quotientMk 𝒢
  finite_fiber q := (Set.finite_range fun g : 𝒢 ↦ g • q.out).subset fun _ hx ↦
    TauCeti.MulAction.exists_smul_out_eq hx
  nonconstant := by
    let p₀ : S := Classical.arbitrary S
    have hpos : 0 < localMultiplicity (Quotient.mk (MulAction.orbitRel 𝒢 S)) p₀ := by
      rw [localMultiplicity_quotientMk]
      exact Nat.card_pos
    have hnc := (localMultiplicity_pos_iff (.of_forall (mdifferentiable_quotientMk 𝒢))).1 hpos
    by_contra hconst
    push Not at hconst
    exact hnc (eventuallyConst_iff_exists_eventuallyEq.2
      ⟨Quotient.mk _ p₀, .of_forall fun x ↦ hconst x p₀⟩)

/-- Coercion of `quotientFiniteHolomorphicMap 𝒢` to a function is `Quotient.mk`. -/
@[simp, grind =] theorem coe_quotientFiniteHolomorphicMap :
    ⇑(quotientFiniteHolomorphicMap 𝒢) = Quotient.mk (MulAction.orbitRel 𝒢 S) := by rfl

/-- At every `p : S`, `quotientFiniteHolomorphicMap 𝒢` has local multiplicity `|𝒢_p|`. -/
theorem localMultiplicity_quotientFiniteHolomorphicMap (p : S) :
    localMultiplicity (quotientFiniteHolomorphicMap 𝒢) p =
      Nat.card (MulAction.stabilizer 𝒢 p) := by
  rw [coe_quotientFiniteHolomorphicMap, localMultiplicity_quotientMk]

end QuotientManifold

section StabilizerOnOrbit

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S))

/-- Common stabilizer cardinality along a `𝒢`-orbit `q ∈ S / 𝒢`, well-defined since stabilizers of
points in the same orbit are conjugate. -/
def cardStabilizerOnOrbit : MulAction.orbitRel.Quotient 𝒢 S → ℕ :=
  TauCeti.MulAction.orbitRelQuotientLift (fun p ↦ Nat.card (MulAction.stabilizer 𝒢 p)) fun g p ↦ by
    let e : MulAction.stabilizer 𝒢 p ≃ MulAction.stabilizer 𝒢 (g • p) :=
      { toFun := fun h ↦ ⟨g * h.1 * g⁻¹, by
          have hp : h.1 • p = p := h.2
          rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, hp]⟩
        invFun := fun h ↦ ⟨g⁻¹ * h.1 * g, by
          have hgp : h.1 • (g • p) = g • p := h.2
          rw [mem_stabilizer_iff, mul_smul, mul_smul, hgp, inv_smul_smul]⟩
        left_inv := fun _ ↦ Subtype.ext (by group)
        right_inv := fun _ ↦ Subtype.ext (by group) }
    exact (Nat.card_congr e).symm

/-- On the orbit of `p`, `cardStabilizerOnOrbit 𝒢` equals `|𝒢_p|`. -/
@[simp, grind =] theorem cardStabilizerOnOrbit_mk (p : S) :
    cardStabilizerOnOrbit 𝒢 (Quotient.mk (MulAction.orbitRel 𝒢 S) p) =
      Nat.card (MulAction.stabilizer 𝒢 p) :=
  TauCeti.MulAction.orbitRelQuotientLift_mk p

/-- For finite `𝒢`, every orbit has positive stabilizer order. -/
theorem cardStabilizerOnOrbit_pos [Finite 𝒢] (q : MulAction.orbitRel.Quotient 𝒢 S) :
    0 < cardStabilizerOnOrbit 𝒢 q := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  rw [cardStabilizerOnOrbit_mk]
  exact Nat.card_pos

private theorem ncard_fiber_mul_cardStabilizerOnOrbit (q : MulAction.orbitRel.Quotient 𝒢 S) :
    (Quotient.mk (MulAction.orbitRel 𝒢 S) ⁻¹' {q}).ncard * cardStabilizerOnOrbit 𝒢 q =
      Nat.card 𝒢 := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  have hfib : Quotient.mk (MulAction.orbitRel 𝒢 S) ⁻¹'
      {Quotient.mk (MulAction.orbitRel 𝒢 S) p} = MulAction.orbit 𝒢 p := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, Quotient.eq]
    exact Iff.rfl
  rw [hfib, cardStabilizerOnOrbit_mk, ← Nat.card_coe_set_eq,
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer 𝒢 p),
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer 𝒢 p)]

end StabilizerOnOrbit

section BranchingAndDegree

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  (𝒢 : Subgroup (S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)) [Finite 𝒢]

/-- An orbit `q ∈ S / 𝒢` is a branch value of `quotientFiniteHolomorphicMap 𝒢` if and only if its
common point-stabilizer order exceeds `1`. -/
@[grind =] theorem mem_branchValues_quotientFiniteHolomorphicMap_iff
    (q : MulAction.orbitRel.Quotient 𝒢 S) :
    q ∈ (quotientFiniteHolomorphicMap 𝒢).branchValues ↔ 1 < cardStabilizerOnOrbit 𝒢 q := by
  rw [FiniteHolomorphicMap.mem_branchValues_iff]
  refine ⟨fun ⟨p, hp, hlt⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · rw [← hp]
    simpa [localMultiplicity_quotientMk] using hlt
  · obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    exact ⟨p, rfl, by simpa [localMultiplicity_quotientMk] using hlt⟩

/-- The branch-value set of `quotientFiniteHolomorphicMap 𝒢` is the locus of orbits with nontrivial
stabilizer. -/
theorem branchValues_quotientFiniteHolomorphicMap :
    (quotientFiniteHolomorphicMap 𝒢).branchValues =
      {q | 1 < cardStabilizerOnOrbit 𝒢 q} :=
  Set.ext (mem_branchValues_quotientFiniteHolomorphicMap_iff 𝒢)

variable [CompactSpace S]

/-- For a compact connected Riemann surface `S`, the orbit projection `S → S / 𝒢` has degree
`|𝒢|`. -/
theorem degree_quotientMk :
    degree (Quotient.mk (MulAction.orbitRel 𝒢 S)) = Nat.card 𝒢 := by
  let p₀ : S := Classical.arbitrary S
  let q₀ := Quotient.mk (MulAction.orbitRel 𝒢 S) p₀
  have hdeg := degree_eq_fiber_sum (quotientFiniteHolomorphicMap 𝒢) q₀
  simp only [coe_quotientFiniteHolomorphicMap] at hdeg
  have hconst : ∀ x ∈ ((quotientFiniteHolomorphicMap 𝒢).finite_fiber q₀).toFinset,
      localMultiplicity (Quotient.mk (MulAction.orbitRel 𝒢 S)) x =
        cardStabilizerOnOrbit 𝒢 q₀ := fun x hx ↦ by
    have hqx : Quotient.mk (MulAction.orbitRel 𝒢 S) x = q₀ :=
      ((quotientFiniteHolomorphicMap 𝒢).finite_fiber q₀).mem_toFinset.1 hx
    rw [localMultiplicity_quotientMk, ← cardStabilizerOnOrbit_mk 𝒢 x, hqx]
  calc degree (Quotient.mk (MulAction.orbitRel 𝒢 S))
      = ∑ x ∈ ((quotientFiniteHolomorphicMap 𝒢).finite_fiber q₀).toFinset,
          localMultiplicity (Quotient.mk (MulAction.orbitRel 𝒢 S)) x := hdeg
    _ = ∑ _ ∈ ((quotientFiniteHolomorphicMap 𝒢).finite_fiber q₀).toFinset,
          cardStabilizerOnOrbit 𝒢 q₀ := Finset.sum_congr rfl hconst
    _ = (Quotient.mk (MulAction.orbitRel 𝒢 S) ⁻¹' {q₀}).ncard * cardStabilizerOnOrbit 𝒢 q₀ := by
          rw [Finset.sum_const, smul_eq_mul,
            ← Set.ncard_eq_toFinset_card _ ((quotientFiniteHolomorphicMap 𝒢).finite_fiber q₀)]
          rfl
    _ = Nat.card 𝒢 := ncard_fiber_mul_cardStabilizerOnOrbit 𝒢 q₀

/-- `quotientFiniteHolomorphicMap 𝒢` has degree `|𝒢|`. -/
@[grind =] theorem degree_quotientFiniteHolomorphicMap :
    degree (quotientFiniteHolomorphicMap 𝒢) = Nat.card 𝒢 := by
  rw [coe_quotientFiniteHolomorphicMap, degree_quotientMk]

/-- The multiset of branch orders `{m(q) : q ∈ B_π}` of the finite quotient `S → S / 𝒢`. -/
def branchOrderMultiset : Multiset ℕ :=
  (quotientFiniteHolomorphicMap 𝒢).finite_branchValues.toFinset.val.map (cardStabilizerOnOrbit 𝒢)

/-- Unfolding identity for `branchOrderMultiset`. -/
theorem branchOrderMultiset_def :
    branchOrderMultiset 𝒢 =
      (quotientFiniteHolomorphicMap 𝒢).finite_branchValues.toFinset.val.map
        (cardStabilizerOnOrbit 𝒢) := by rfl

/-- Every entry of `branchOrderMultiset 𝒢` is at least `2`. -/
theorem two_le_of_mem_branchOrderMultiset {c : ℕ} (hc : c ∈ branchOrderMultiset 𝒢) :
    2 ≤ c := by
  rw [branchOrderMultiset_def, Multiset.mem_map] at hc
  obtain ⟨q, hq, rfl⟩ := hc
  have hlt := (mem_branchValues_quotientFiniteHolomorphicMap_iff 𝒢 q).1
    ((quotientFiniteHolomorphicMap 𝒢).finite_branchValues.mem_toFinset.1 hq)
  omega

/-- Natural-number ramification formula for `S → S / 𝒢`:
`R(π) = ∑_{q ∈ B_π} (|𝒢| / m(q)) * (m(q) - 1)`. -/
theorem ramificationDegree_quotientFiniteHolomorphicMap :
    ramificationDegree (quotientFiniteHolomorphicMap 𝒢) =
      ∑ q ∈ (quotientFiniteHolomorphicMap 𝒢).finite_branchValues.toFinset,
        (Nat.card 𝒢 / cardStabilizerOnOrbit 𝒢 q) * (cardStabilizerOnOrbit 𝒢 q - 1) := by
  classical
  let π := quotientFiniteHolomorphicMap 𝒢
  let B := π.finite_branchValues.toFinset
  have hcount := π.ncard_preimage_branchValues_add_ramificationDegree
  have hB_card : π.branchValues.ncard = B.card :=
    Set.ncard_eq_toFinset_card _ π.finite_branchValues
  have hpre_eq : π ⁻¹' π.branchValues = ⋃ q ∈ (B : Set _), π ⁻¹' {q} := by
    ext x
    simp [B]
  have hbiu : ∀ s : Finset (MulAction.orbitRel.Quotient 𝒢 S),
      (⋃ q ∈ (s : Set _), π ⁻¹' {q}).ncard = ∑ q ∈ s, (π ⁻¹' {q}).ncard := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      have hdisj : Disjoint (π ⁻¹' {a}) (⋃ q ∈ (s : Set _), π ⁻¹' {q}) :=
        Set.disjoint_left.2 fun x hxa hxs ↦ by
          obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.1 hxs
          exact ha ((hxb.symm.trans hxa) ▸ hb)
      have hfin_s : (⋃ q ∈ (s : Set _), π ⁻¹' {q}).Finite :=
        s.finite_toSet.biUnion fun q _ ↦ π.finite_fiber q
      rw [Finset.coe_cons, Set.biUnion_insert,
        Set.ncard_union_eq hdisj (π.finite_fiber a) hfin_s, Finset.sum_cons ha, ih]
  have hpre_ncard : (π ⁻¹' π.branchValues).ncard = ∑ q ∈ B, (π ⁻¹' {q}).ncard :=
    hpre_eq ▸ hbiu B
  have hfib_mul : ∀ q, (π ⁻¹' {q}).ncard * cardStabilizerOnOrbit 𝒢 q = Nat.card 𝒢 := fun q ↦ by
    simpa only [π, coe_quotientFiniteHolomorphicMap] using ncard_fiber_mul_cardStabilizerOnOrbit 𝒢 q
  have hfib_div : ∀ q, (π ⁻¹' {q}).ncard = Nat.card 𝒢 / cardStabilizerOnOrbit 𝒢 q := fun q ↦
    Nat.eq_div_of_mul_eq_left (cardStabilizerOnOrbit_pos 𝒢 q).ne' (hfib_mul q)
  have hterm : ∀ q ∈ B, (π ⁻¹' {q}).ncard +
      (Nat.card 𝒢 / cardStabilizerOnOrbit 𝒢 q) * (cardStabilizerOnOrbit 𝒢 q - 1) =
      Nat.card 𝒢 := fun q _ ↦ by
    have hm_pos := cardStabilizerOnOrbit_pos 𝒢 q
    rw [hfib_div q]
    calc Nat.card 𝒢 / cardStabilizerOnOrbit 𝒢 q +
          (Nat.card 𝒢 / cardStabilizerOnOrbit 𝒢 q) * (cardStabilizerOnOrbit 𝒢 q - 1)
        = (Nat.card 𝒢 / cardStabilizerOnOrbit 𝒢 q) * (1 + (cardStabilizerOnOrbit 𝒢 q - 1)) := by
          ring
      _ = (Nat.card 𝒢 / cardStabilizerOnOrbit 𝒢 q) * cardStabilizerOnOrbit 𝒢 q := by
          rw [Nat.add_sub_of_le hm_pos]
      _ = Nat.card 𝒢 := by rw [← hfib_div q, hfib_mul q]
  have hsum_add : (∑ q ∈ B, (π ⁻¹' {q}).ncard) +
      ∑ q ∈ B, (Nat.card 𝒢 / cardStabilizerOnOrbit 𝒢 q) * (cardStabilizerOnOrbit 𝒢 q - 1) =
      Nat.card 𝒢 * B.card := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      mul_comm]
  rw [degree_quotientFiniteHolomorphicMap, hB_card, hpre_ncard] at hcount
  exact Nat.add_left_cancel (hcount.trans hsum_add.symm)

/-- **Rational ramification formula for a finite group quotient:**
`R(π) = |𝒢| * ∑_{c ∈ branchOrderMultiset 𝒢} (1 - 1 / c)`. -/
theorem ramificationDegree_quotientFiniteHolomorphicMap_rat :
    (ramificationDegree (quotientFiniteHolomorphicMap 𝒢) : ℚ) =
      (Nat.card 𝒢 : ℚ) * ((branchOrderMultiset 𝒢).map (fun c : ℕ ↦ 1 - 1 / (c : ℚ))).sum := by
  let B := (quotientFiniteHolomorphicMap 𝒢).finite_branchValues.toFinset
  have hrhs : ((branchOrderMultiset 𝒢).map (fun c : ℕ ↦ 1 - 1 / (c : ℚ))).sum =
      ∑ q ∈ B, (1 - 1 / (cardStabilizerOnOrbit 𝒢 q : ℚ)) := by
    rw [branchOrderMultiset_def, Multiset.map_map]
    rfl
  rw [ramificationDegree_quotientFiniteHolomorphicMap, Nat.cast_sum, hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hm_pos : 0 < cardStabilizerOnOrbit 𝒢 q := cardStabilizerOnOrbit_pos 𝒢 q
  have hm_ne : (cardStabilizerOnOrbit 𝒢 q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
  have hdvd : cardStabilizerOnOrbit 𝒢 q ∣ Nat.card 𝒢 :=
    ⟨_, (ncard_fiber_mul_cardStabilizerOnOrbit 𝒢 q).symm.trans (mul_comm _ _)⟩
  rw [Nat.cast_mul, Nat.cast_div hdvd hm_ne, Nat.cast_sub hm_pos, Nat.cast_one]
  field_simp

end BranchingAndDegree

/-! ### Non-vacuity witness: cyclic rotations on the Riemann sphere `OnePoint ℂ` -/

section SphereCyclic

private theorem contMDiff_onePointMap_mul (v : ℂˣ) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (OnePoint.map fun z : ℂ ↦ (v : ℂ) * z) := fun x ↦ by
  induction x using OnePoint.rec with
  | infty =>
    have h0_src : (OnePoint.infty : OnePoint ℂ) ∈ OnePoint.invChart.source := by
      rw [OnePoint.invChart_source, mem_compl_singleton_iff]
      exact OnePoint.infty_ne_coe 0
    have hev : (OnePoint.map fun z : ℂ ↦ (v : ℂ) * z) =ᶠ[𝓝 (OnePoint.infty : OnePoint ℂ)]
        (OnePoint.invChart.symm ∘ fun w : ℂ ↦ ((v⁻¹ : ℂˣ) : ℂ) * w) ∘ OnePoint.invChart := by
      filter_upwards [OnePoint.invChart.open_source.mem_nhds h0_src] with y hy
      induction y using OnePoint.rec with
      | infty =>
        change (OnePoint.infty : OnePoint ℂ) =
          OnePoint.invChart.symm
            (((v⁻¹ : ℂˣ) : ℂ) * OnePoint.invChart (OnePoint.infty : OnePoint ℂ))
        rw [OnePoint.invChart_infty, mul_zero, OnePoint.invChart_symm_zero]
      | coe z =>
        rw [OnePoint.invChart_source, mem_compl_singleton_iff, ne_eq, OnePoint.coe_eq_coe] at hy
        have hvw : ((v⁻¹ : ℂˣ) : ℂ) * z⁻¹ ≠ 0 := mul_ne_zero (Units.ne_zero _) (inv_ne_zero hy)
        change (((v : ℂ) * z : ℂ) : OnePoint ℂ) =
          OnePoint.invChart.symm (((v⁻¹ : ℂˣ) : ℂ) * OnePoint.invChart (z : OnePoint ℂ))
        rw [OnePoint.invChart_coe, OnePoint.invChart_symm_of_ne_zero hvw, mul_inv_rev, inv_inv,
          Units.val_inv_eq_inv_val, inv_inv, mul_comm]
    have hlin : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℂ ↦ ((v⁻¹ : ℂˣ) : ℂ) * w) :=
      (contDiff_const.mul contDiff_id).contMDiff
    have hchart : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω OnePoint.invChart (OnePoint.infty : OnePoint ℂ) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (Or.inr rfl)) h0_src
    exact ((ContMDiff.comp OnePoint.contMDiff_invChart_symm hlin).contMDiffAt.comp
      (OnePoint.infty : OnePoint ℂ) hchart).congr_of_eventuallyEq hev
  | coe z₀ =>
    have hz_src : (z₀ : OnePoint ℂ) ∈ OnePoint.affineChart.source := by
      rw [OnePoint.affineChart_source, mem_compl_singleton_iff]
      exact OnePoint.coe_ne_infty z₀
    have hev : (OnePoint.map fun z : ℂ ↦ (v : ℂ) * z) =ᶠ[𝓝 (z₀ : OnePoint ℂ)]
        (((↑) : ℂ → OnePoint ℂ) ∘ fun z : ℂ ↦ (v : ℂ) * z) ∘ OnePoint.affineChart := by
      filter_upwards [OnePoint.affineChart.open_source.mem_nhds hz_src] with y hy
      induction y using OnePoint.rec with
      | infty =>
        rw [OnePoint.affineChart_source, mem_compl_singleton_iff] at hy
        exact absurd rfl hy
      | coe z => simp [OnePoint.affineChart_coe]
    have hlin : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℂ ↦ (v : ℂ) * z) :=
      (contDiff_const.mul contDiff_id).contMDiff
    have hchart : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω OnePoint.affineChart (z₀ : OnePoint ℂ) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (Or.inl rfl)) hz_src
    exact ((ContMDiff.comp OnePoint.contMDiff_coe hlin).contMDiffAt.comp
      (z₀ : OnePoint ℂ) hchart).congr_of_eventuallyEq hev

/-- Holomorphic scaling `z ↦ u * z` (`∞ ↦ ∞`) of the Riemann sphere `OnePoint ℂ` for `u : ℂˣ`. -/
private def sphereScale (u : ℂˣ) : OnePoint ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ where
  toEquiv :=
    { toFun := OnePoint.map fun z : ℂ ↦ (u : ℂ) * z
      invFun := OnePoint.map fun z : ℂ ↦ ((u⁻¹ : ℂˣ) : ℂ) * z
      left_inv := fun x ↦ by induction x using OnePoint.rec <;> simp
      right_inv := fun x ↦ by induction x using OnePoint.rec <;> simp }
  contMDiff_toFun := (contMDiff_onePointMap_mul u).of_le le_top
  contMDiff_invFun := (contMDiff_onePointMap_mul u⁻¹).of_le le_top

@[simp] private theorem sphereScale_infty (u : ℂˣ) :
    sphereScale u (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := rfl

@[simp] private theorem sphereScale_coe (u : ℂˣ) (z : ℂ) :
    sphereScale u (z : OnePoint ℂ) = (((u : ℂ) * z : ℂ) : OnePoint ℂ) := rfl

private def sphereScaleHom : ℂˣ →* (OnePoint ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) where
  toFun := sphereScale
  map_one' := by ext x; induction x using OnePoint.rec <;> simp
  map_mul' u₁ u₂ := by ext x; induction x using OnePoint.rec <;> simp [mul_assoc]

private theorem sphereScaleHom_injective : Function.Injective sphereScaleHom := fun u₁ u₂ h ↦ by
  have h1 := congrArg (fun φ : OnePoint ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ ↦ φ ((1 : ℂ) : OnePoint ℂ)) h
  exact Units.ext (OnePoint.coe_injective (by simpa [sphereScaleHom] using h1))

/-- Rotation biholomorphism `z ↦ exp(2πi / n) * z`, `∞ ↦ ∞` of the Riemann sphere `OnePoint ℂ`. -/
def sphereRotation (n : ℕ) : OnePoint ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
  sphereScaleHom (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n)) (Complex.exp_ne_zero _))

/-- `sphereRotation n` fixes `∞ : OnePoint ℂ`. -/
@[simp, grind =] theorem sphereRotation_infty (n : ℕ) :
    sphereRotation n (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by rfl

/-- On finite points `z : ℂ`, `sphereRotation n` multiplies by `exp(2πi / n)`. -/
@[simp, grind =] theorem sphereRotation_coe (n : ℕ) (z : ℂ) :
    sphereRotation n (z : OnePoint ℂ) =
      ((Complex.exp (2 * Real.pi * Complex.I / n) * z : ℂ) : OnePoint ℂ) := by rfl

/-- For `n ≠ 0`, `sphereRotation n` has exact group order `n`. -/
theorem orderOf_sphereRotation {n : ℕ} (hn : n ≠ 0) : orderOf (sphereRotation n) = n := by
  rw [sphereRotation, orderOf_injective sphereScaleHom sphereScaleHom_injective,
    ← orderOf_units, Units.val_mk0]
  exact (Complex.isPrimitiveRoot_exp n hn).eq_orderOf.symm

/-- The cyclic subgroup `𝒞_n = ⟨sphereRotation n⟩` of biholomorphisms of `OnePoint ℂ`. -/
def sphereCyclicSubgroup (n : ℕ) : Subgroup (OnePoint ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :=
  Subgroup.zpowers (sphereRotation n)

/-- Unfolding identity for `sphereCyclicSubgroup`. -/
theorem sphereCyclicSubgroup_def (n : ℕ) :
    sphereCyclicSubgroup n = Subgroup.zpowers (sphereRotation n) := by rfl

/-- For `n ≠ 0`, `sphereCyclicSubgroup n` has cardinality `n`. -/
@[simp, grind =] theorem card_sphereCyclicSubgroup {n : ℕ} (hn : n ≠ 0) :
    Nat.card (sphereCyclicSubgroup n) = n := by
  rw [sphereCyclicSubgroup_def, Nat.card_zpowers, orderOf_sphereRotation hn]

/-- `sphereCyclicSubgroup n` is finite for every `n : ℕ`. -/
instance instFiniteSphereCyclicSubgroup (n : ℕ) : Finite (sphereCyclicSubgroup n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hrot0 : sphereRotation 0 = 1 := by
      ext x; induction x using OnePoint.rec <;> simp [sphereRotation_coe]
    rw [sphereCyclicSubgroup_def, hrot0, Subgroup.zpowers_one_eq_bot]
    infer_instance
  · exact Nat.finite_of_card_ne_zero (by rw [card_sphereCyclicSubgroup hn]; exact hn)

private theorem sphereRotation_zpow_infty (n : ℕ) (k : ℤ) :
    (sphereRotation n ^ k) (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
  rw [sphereRotation, ← map_zpow]; exact sphereScale_infty _

private theorem sphereRotation_zpow_coe (n : ℕ) (k : ℤ) (z : ℂ) :
    (sphereRotation n ^ k) (z : OnePoint ℂ) =
      (((Complex.exp (2 * Real.pi * Complex.I / n) ^ k * z : ℂ)) : OnePoint ℂ) := by
  rw [sphereRotation, ← map_zpow]; simp [sphereScaleHom]

/-- The origin `0 : OnePoint ℂ` is fixed by the entire cyclic rotation group. -/
theorem stabilizer_sphereCyclicSubgroup_zero (n : ℕ) :
    MulAction.stabilizer (sphereCyclicSubgroup n) ((0 : ℂ) : OnePoint ℂ) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨g, hg⟩ -
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  rw [mem_stabilizer_iff, Subgroup.mk_smul, Diffeomorph.smul_def, sphereRotation_zpow_coe, mul_zero]

/-- The point at infinity `∞ : OnePoint ℂ` is fixed by the entire cyclic rotation group. -/
theorem stabilizer_sphereCyclicSubgroup_infty (n : ℕ) :
    MulAction.stabilizer (sphereCyclicSubgroup n) (OnePoint.infty : OnePoint ℂ) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨g, hg⟩ -
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  rw [mem_stabilizer_iff, Subgroup.mk_smul, Diffeomorph.smul_def, sphereRotation_zpow_infty]

/-- For `n ≠ 0`, the stabilizer of `0 : OnePoint ℂ` in `sphereCyclicSubgroup n` has order `n`. -/
theorem card_stabilizer_sphereCyclicSubgroup_zero {n : ℕ} (hn : n ≠ 0) :
    Nat.card (MulAction.stabilizer (sphereCyclicSubgroup n) ((0 : ℂ) : OnePoint ℂ)) = n := by
  rw [stabilizer_sphereCyclicSubgroup_zero, Subgroup.card_top, card_sphereCyclicSubgroup hn]

/-- For `n ≠ 0`, the stabilizer of `∞ : OnePoint ℂ` in `sphereCyclicSubgroup n` has order `n`. -/
theorem card_stabilizer_sphereCyclicSubgroup_infty {n : ℕ} (hn : n ≠ 0) :
    Nat.card (MulAction.stabilizer (sphereCyclicSubgroup n) (OnePoint.infty : OnePoint ℂ)) = n := by
  rw [stabilizer_sphereCyclicSubgroup_infty, Subgroup.card_top, card_sphereCyclicSubgroup hn]

/-- Every nonzero finite point `z ≠ 0` of `OnePoint ℂ` has trivial stabilizer in
`sphereCyclicSubgroup n`. -/
theorem stabilizer_sphereCyclicSubgroup_coe_of_ne_zero (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    MulAction.stabilizer (sphereCyclicSubgroup n) (z : OnePoint ℂ) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 ?_
  rintro ⟨g, hg⟩ hfix
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  rw [mem_stabilizer_iff, Subgroup.mk_smul, Diffeomorph.smul_def, sphereRotation_zpow_coe,
    OnePoint.coe_eq_coe, mul_left_eq_self₀] at hfix
  have hpow1 : Complex.exp (2 * Real.pi * Complex.I / n) ^ k = 1 := hfix.resolve_right hz
  apply Subtype.ext
  change sphereRotation n ^ k = 1
  rw [sphereRotation, ← map_zpow]
  have hu1 : Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n)) (Complex.exp_ne_zero _) ^ k =
      1 := Units.ext (by simpa using hpow1)
  rw [hu1, map_one]

/-- Every nonzero finite point `z ≠ 0` of `OnePoint ℂ` has stabilizer order `1` in
`sphereCyclicSubgroup n`. -/
theorem card_stabilizer_sphereCyclicSubgroup_coe_of_ne_zero (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Nat.card (MulAction.stabilizer (sphereCyclicSubgroup n) (z : OnePoint ℂ)) = 1 := by
  rw [stabilizer_sphereCyclicSubgroup_coe_of_ne_zero n hz, Subgroup.card_bot]

/-- For `2 ≤ n`, the branch values of `OnePoint ℂ → OnePoint ℂ / 𝒞_n` are precisely the distinct
orbits of `0` and `∞`. -/
theorem branchValues_sphereCyclicSubgroup {n : ℕ} (hn : 2 ≤ n) :
    (quotientFiniteHolomorphicMap (sphereCyclicSubgroup n)).branchValues =
      {Quotient.mk _ ((0 : ℂ) : OnePoint ℂ), Quotient.mk _ (OnePoint.infty : OnePoint ℂ)} := by
  have hn0 : n ≠ 0 := by omega
  ext q
  rw [mem_branchValues_quotientFiniteHolomorphicMap_iff]
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  rw [cardStabilizerOnOrbit_mk]
  induction x using OnePoint.rec with
  | infty =>
    rw [card_stabilizer_sphereCyclicSubgroup_infty hn0]
    simp [show 1 < n by omega]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · rw [card_stabilizer_sphereCyclicSubgroup_zero hn0]
      simp [show 1 < n by omega]
    · rw [card_stabilizer_sphereCyclicSubgroup_coe_of_ne_zero n hz]
      refine ⟨fun h ↦ absurd h (by omega), fun h ↦ ?_⟩
      rcases h with h0 | hinf
      · obtain ⟨⟨g, hg⟩, hg0⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h0)
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
        dsimp only at hg0
        rw [Subgroup.mk_smul, Diffeomorph.smul_def, sphereRotation_zpow_coe, mul_zero,
          OnePoint.coe_eq_coe] at hg0
        exact absurd hg0.symm hz
      · obtain ⟨⟨g, hg⟩, hginf⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hinf)
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
        dsimp only at hginf
        rw [Subgroup.mk_smul, Diffeomorph.smul_def, sphereRotation_zpow_infty] at hginf
        exact absurd hginf (OnePoint.infty_ne_coe z)

/-- **Non-vacuity branch-order multiset on the Riemann sphere.** For `2 ≤ n`, the cyclic rotation
subgroup `sphereCyclicSubgroup n` on `OnePoint ℂ` has branch-order multiset `{n, n}`. -/
theorem branchOrderMultiset_sphereCyclicSubgroup {n : ℕ} (hn : 2 ≤ n) :
    branchOrderMultiset (sphereCyclicSubgroup n) = {n, n} := by
  classical
  have hn0 : n ≠ 0 := by omega
  let q₀ : MulAction.orbitRel.Quotient (sphereCyclicSubgroup n) (OnePoint ℂ) :=
    Quotient.mk _ ((0 : ℂ) : OnePoint ℂ)
  let qinf : MulAction.orbitRel.Quotient (sphereCyclicSubgroup n) (OnePoint ℂ) :=
    Quotient.mk _ (OnePoint.infty : OnePoint ℂ)
  have hne : q₀ ≠ qinf := fun h ↦ by
    obtain ⟨⟨g, hg⟩, hginf⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    dsimp only at hginf
    rw [Subgroup.mk_smul, Diffeomorph.smul_def, sphereRotation_zpow_infty] at hginf
    exact OnePoint.infty_ne_coe 0 hginf
  have hfinset :
      (quotientFiniteHolomorphicMap (sphereCyclicSubgroup n)).finite_branchValues.toFinset =
      ({q₀, qinf} : Finset _) := by
    ext q
    rw [Set.Finite.mem_toFinset, branchValues_sphereCyclicSubgroup hn]
    simp [q₀, qinf]
  rw [branchOrderMultiset_def, hfinset, Finset.insert_val, Finset.singleton_val,
    Multiset.ndinsert_of_notMem (by simp [hne])]
  simp only [Multiset.map_cons, Multiset.map_singleton, q₀, qinf, cardStabilizerOnOrbit_mk,
    card_stabilizer_sphereCyclicSubgroup_zero hn0,
    card_stabilizer_sphereCyclicSubgroup_infty hn0]
  rfl

/-- **Quotient of `OnePoint ℂ` by `𝒞_n` is biholomorphic to `OnePoint ℂ`.** For `n ≠ 0`, the `n`-th
power map `z ↦ z ^ n` (`∞ ↦ ∞`) descends to a biholomorphism from
`OnePoint ℂ / sphereCyclicSubgroup n` onto `OnePoint ℂ`. -/
def sphereCyclicQuotientBiholomorph {n : ℕ} (hn : n ≠ 0) :
    MulAction.orbitRel.Quotient (sphereCyclicSubgroup n) (OnePoint ℂ) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯
      OnePoint ℂ := by
  have hinv : ∀ (g : sphereCyclicSubgroup n) (x : OnePoint ℂ),
      OnePoint.map (fun z : ℂ ↦ z ^ n) (g • x) = OnePoint.map (fun z : ℂ ↦ z ^ n) x := by
    rintro ⟨g, hg⟩ x
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    rw [Subgroup.mk_smul, Diffeomorph.smul_def]
    induction x using OnePoint.rec with
    | infty => rw [sphereRotation_zpow_infty]
    | coe z =>
      rw [sphereRotation_zpow_coe]
      simp only [OnePoint.map_some, OnePoint.coe_eq_coe, mul_pow]
      have hroot : (Complex.exp (2 * Real.pi * Complex.I / n) ^ k) ^ n = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm k (n : ℤ), zpow_mul, zpow_natCast,
          (Complex.isPrimitiveRoot_exp n hn).pow_eq_one, one_zpow]
      rw [hroot, one_mul]
  let f : MulAction.orbitRel.Quotient (sphereCyclicSubgroup n) (OnePoint ℂ) → OnePoint ℂ :=
    TauCeti.MulAction.orbitRelQuotientLift (OnePoint.map fun z : ℂ ↦ z ^ n) hinv
  have hf_comp : f ∘ Quotient.mk _ = OnePoint.map fun z : ℂ ↦ z ^ n :=
    TauCeti.MulAction.orbitRelQuotientLift_comp_mk
  have hf_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
    (mdifferentiable_comp_quotientMk_iff (sphereCyclicSubgroup n)).1
      (hf_comp ▸ mdifferentiable_onePointMap_pow hn)
  have hf_ne : ∃ q₁ q₂, f q₁ ≠ f q₂ :=
    ⟨Quotient.mk _ ((0 : ℂ) : OnePoint ℂ), Quotient.mk _ (OnePoint.infty : OnePoint ℂ),
      by simp [f, zero_pow hn]⟩
  let F : FiniteHolomorphicMap
      (MulAction.orbitRel.Quotient (sphereCyclicSubgroup n) (OnePoint ℂ)) (OnePoint ℂ) :=
    FiniteHolomorphicMap.ofMDifferentiable hf_md hf_ne
  have hcomp_eq : F.comp (quotientFiniteHolomorphicMap (sphereCyclicSubgroup n)) =
      FiniteHolomorphicMap.spherePow hn := by
    ext x
    simp [F, f]
  have hdeg_mul := degree_comp F (quotientFiniteHolomorphicMap (sphereCyclicSubgroup n))
  rw [hcomp_eq, FiniteHolomorphicMap.coe_spherePow, degree_onePointMap_pow,
    degree_quotientFiniteHolomorphicMap, card_sphereCyclicSubgroup hn] at hdeg_mul
  exact biholomorphOfDegreeEqOne F
    (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) (hdeg_mul.symm.trans (one_mul n).symm))

end SphereCyclic

end PaperLib.Analysis.Complex.RiemannSurface

end
