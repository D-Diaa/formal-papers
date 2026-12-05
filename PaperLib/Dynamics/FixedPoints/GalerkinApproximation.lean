module

public import PaperLib.Dynamics.FixedPoints.CompactPerturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Equivariant Galerkin Approximation and Compact Perturbation Degree

This module develops $G$-equivariant Galerkin approximation schemes on real inner product spaces
with isometric linear $G$-actions, establishes eventual admissibility of finite-dimensional
Galerkin maps and transition/refinement homotopies for compact $G$-equivariant perturbations
$x \mapsto x - K(x)$, and proves stabilization, scheme independence, homotopy invariance,
additivity, and Kronecker fixed-point existence for the resulting Galerkin degree.

## Main declarations

- `Dynamics.EquivariantGalerkinScheme`, `proj`, `projSub`, `shift`, `sup`: nested
  finite-dimensional $G$-invariant Galerkin schemes, orthogonal projections, and joins.
- `slice`, `galerkinMap`, `eventually_isAdmissibleGPair_galerkin`: domain slices, Galerkin maps
  $x \mapsto x - P_n K(x)$, and eventual $G$-admissibility.
- `inclSucc`, `complement`, `splitSuccEquiv`, `galerkinTransition`, `galerkinRefinement`,
  `eventually_isAdmissibleGHomotopy_galerkin`, `eventually_isAdmissibleGHomotopy_refinement`:
  orthogonal step splittings and eventual admissibility of transition and refinement homotopies.
- `Dynamics.GalerkinDegreeFamily`, `Dynamics.galerkinDegree`, `Dynamics.eventuallyConst_degAt`,
  `Dynamics.galerkinDegree_eq_of_schemes`, `Dynamics.galerkinDegree_homotopy`,
  `Dynamics.galerkinDegree_additivity`, `Dynamics.exists_fixedPoint_of_galerkinDegree_ne_zero`:
  stabilization, scheme independence, homotopy invariance, additivity, and fixed-point existence.
- `Dynamics.unitsIntFin2GalerkinScheme`, `Dynamics.invariantZeroGalerkinDegreeFamily`: concrete
  non-vacuity witnesses on $\mathbb{R}^2$ with $\mathbb{Z}^\times$ reflection action.
-/

@[expose] public section

open scoped Topology RealInnerProductSpace

namespace Dynamics

section InvariantSubmoduleAction
/-- Induced distributive $G$-action on a $G$-invariant real submodule $U \le H$. -/
@[instance_reducible]
def subspaceDistribMulAction {G H : Type*} [Group G] [AddCommGroup H] [Module ℝ H]
    [DistribMulAction G H] {U : Submodule ℝ H}
    (hinv : ∀ (g : G) (x : H), x ∈ U → g • x ∈ U) : DistribMulAction G U where
  smul g x := ⟨g • x.1, hinv g x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g₁ g₂ x := Subtype.ext (mul_smul g₁ g₂ x.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.1 y.1)

theorem coe_subspaceDistribMulAction_smul {G H : Type*} [Group G] [AddCommGroup H] [Module ℝ H]
    [DistribMulAction G H] {U : Submodule ℝ H}
    (hinv : ∀ (g : G) (x : H), x ∈ U → g • x ∈ U) (g : G) (x : U) :
    ((subspaceDistribMulAction hinv).smul g x : H) = g • (x : H) := rfl

private lemma norm_smul_eq_of_isIsometricSMul {G H : Type*} [Group G] [NormedAddCommGroup H]
    [DistribMulAction G H] [IsIsometricSMul G H] (g : G) (x : H) : ‖g • x‖ = ‖x‖ := by
  simpa only [dist_zero_right, smul_zero] using dist_smul g x (0 : H)

private lemma inner_smul_smul_of_isIsometricSMul {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [DistribMulAction G H] [IsIsometricSMul G H] (g : G) (x y : H) :
    ⟪g • x, g • y⟫ = ⟪x, y⟫ := by
  have h1 := norm_add_sq_real (g • x) (g • y); have h2 := norm_add_sq_real x y
  rw [← smul_add, norm_smul_eq_of_isIsometricSMul, norm_smul_eq_of_isIsometricSMul,
    norm_smul_eq_of_isIsometricSMul] at h1
  linarith
end InvariantSubmoduleAction

section EquivariantGalerkinSchemeDefs
/-- A $G$-equivariant Galerkin approximation scheme on a real inner product space $H$ consists of a
nested sequence of finite-dimensional $G$-invariant subspaces $\mathscr{H}_n \le H$ whose
orthogonal projections $P_n$ converge strongly to the identity on $H$. -/
@[ext]
structure EquivariantGalerkinScheme (G H : Type*) [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [DistribMulAction G H] where
  /-- The $n$-th finite-dimensional $G$-invariant subspace $\mathscr{H}_n \le H$. -/
  subspace : ℕ → Submodule ℝ H
  /-- Each subspace $\mathscr{H}_n$ is finite-dimensional over $\mathbb{R}$. -/
  finiteDimensional : ∀ n, FiniteDimensional ℝ (subspace n)
  /-- Each subspace $\mathscr{H}_n$ is $G$-invariant. -/
  invariant : ∀ n (g : G) (x : H), x ∈ subspace n → g • x ∈ subspace n
  /-- The subspaces are nested: $\mathscr{H}_n \le \mathscr{H}_{n+1}$. -/
  monotone : ∀ n, subspace n ≤ subspace (n + 1)
  /-- Strong convergence of the orthogonal projections $P_n x \to x$ for every $x \in H$. -/
  tendsto_proj : ∀ x : H, Filter.Tendsto (fun n ↦
    have : FiniteDimensional ℝ (subspace n) := finiteDimensional n
    have : CompleteSpace (subspace n) := FiniteDimensional.completeSpace ℝ (subspace n)
    (subspace n).starProjection x) Filter.atTop (𝓝 x)

namespace EquivariantGalerkinScheme
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [DistribMulAction G H] (S : EquivariantGalerkinScheme G H)
instance instFiniteDimensionalSubspace (n : ℕ) : FiniteDimensional ℝ (S.subspace n) :=
  S.finiteDimensional n

instance instCompleteSpaceSubspace (n : ℕ) : CompleteSpace (S.subspace n) :=
  FiniteDimensional.completeSpace ℝ (S.subspace n)

instance instHasOrthogonalProjectionSubspace (n : ℕ) : (S.subspace n).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (S.subspace n)

instance instDistribMulActionSubspace (n : ℕ) : DistribMulAction G (S.subspace n) :=
  subspaceDistribMulAction (S.invariant n)

@[simp, grind =] theorem coe_smul_subspace (n : ℕ) (g : G) (x : S.subspace n) :
    ((g • x : S.subspace n) : H) = g • (x : H) := rfl

instance instSMulCommClassSubspace [SMulCommClass G ℝ H] (n : ℕ) :
    SMulCommClass G ℝ (S.subspace n) := ⟨fun g r x ↦ Subtype.ext (smul_comm g r x.1)⟩

instance instIsIsometricSMulSubspace [IsIsometricSMul G H] (n : ℕ) :
    IsIsometricSMul G (S.subspace n) := ⟨fun g x y ↦ edist_smul_left g x.1 y.1⟩

/-- The ambient orthogonal projection $P_n : H \to H$ onto `S.subspace n`. -/
noncomputable def proj (n : ℕ) : H →L[ℝ] H := (S.subspace n).starProjection

theorem proj_def (n : ℕ) : S.proj n = (S.subspace n).starProjection := rfl

/-- The orthogonal projection $P_n : H \to \mathscr{H}_n$ into `S.subspace n`. -/
noncomputable def projSub (n : ℕ) : H →L[ℝ] S.subspace n := (S.subspace n).orthogonalProjectionOnto

theorem projSub_def (n : ℕ) : S.projSub n = (S.subspace n).orthogonalProjectionOnto := rfl

@[simp, grind =] theorem coe_projSub_apply (n : ℕ) (x : H) : (S.projSub n x : H) = S.proj n x :=
  rfl

theorem proj_apply_mem (n : ℕ) (x : H) : S.proj n x ∈ S.subspace n :=
  (S.subspace n).starProjection_apply_mem x

theorem proj_eq_self_of_mem (n : ℕ) {x : H} (hx : x ∈ S.subspace n) : S.proj n x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

@[simp] theorem proj_idem (n : ℕ) (x : H) : S.proj n (S.proj n x) = S.proj n x :=
  S.proj_eq_self_of_mem n (S.proj_apply_mem n x)

theorem proj_comp_self (n : ℕ) : S.proj n ∘L S.proj n = S.proj n :=
  ContinuousLinearMap.ext fun x ↦ S.proj_idem n x

theorem proj_norm_le_one (n : ℕ) : ‖S.proj n‖ ≤ 1 := (S.subspace n).starProjection_norm_le

theorem norm_proj_apply_le (n : ℕ) (x : H) : ‖S.proj n x‖ ≤ ‖x‖ :=
  (S.subspace n).norm_starProjection_apply_le x

theorem subspace_mono : Monotone S.subspace := monotone_nat_of_le_succ S.monotone

theorem proj_comp_succ (n : ℕ) : S.proj n ∘L S.proj (n + 1) = S.proj n :=
  Submodule.starProjection_comp_starProjection_of_le (S.monotone n)

theorem proj_succ_comp (n : ℕ) : S.proj (n + 1) ∘L S.proj n = S.proj n :=
  ContinuousLinearMap.ext fun x ↦
    S.proj_eq_self_of_mem (n + 1) (S.monotone n (S.proj_apply_mem n x))

theorem tendsto_proj_apply (x : H) : Filter.Tendsto (fun n ↦ S.proj n x) Filter.atTop (𝓝 x) :=
  S.tendsto_proj x

/-- Under an isometric $G$-action, each orthogonal projection `S.proj n` is $G$-equivariant. -/
theorem proj_isEquivariant [IsIsometricSMul G H] (n : ℕ) : MulAction.IsEquivariant G (S.proj n) :=
  by
    rw [MulAction.isEquivariant_iff]; intro g x
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (S.invariant n g (S.proj n x) (S.proj_apply_mem n x)) fun w hw ↦ ?_
    calc ⟪g • x - g • S.proj n x, w⟫
        = ⟪g • (x - S.proj n x), g • (g⁻¹ • w)⟫ := by rw [smul_sub, smul_inv_smul]
      _ = ⟪x - S.proj n x, g⁻¹ • w⟫ := inner_smul_smul_of_isIsometricSMul g _ _
      _ = 0 := Submodule.starProjection_inner_eq_zero x (g⁻¹ • w) (S.invariant n g⁻¹ w hw)

/-- Under an isometric $G$-action, each subtype projection `S.projSub n` is $G$-equivariant. -/
theorem projSub_isEquivariant [IsIsometricSMul G H] (n : ℕ) :
    MulAction.IsEquivariant G (S.projSub n) :=
  fun g x ↦ Subtype.ext (MulAction.isEquivariant_iff.mp (S.proj_isEquivariant n) g x)

/-- The index-shifted Galerkin scheme $n \mapsto \mathscr{H}_{n+1}$. -/
def shift : EquivariantGalerkinScheme G H where
  subspace n := S.subspace (n + 1)
  finiteDimensional n := S.finiteDimensional (n + 1)
  invariant n := S.invariant (n + 1)
  monotone n := S.monotone (n + 1)
  tendsto_proj x := (S.tendsto_proj x).comp (Filter.tendsto_add_atTop_nat 1)

@[simp, grind =] theorem shift_subspace (n : ℕ) : S.shift.subspace n = S.subspace (n + 1) := rfl

private lemma norm_sub_starProjection_le_of_le {U W : Submodule ℝ H}
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] (hUW : U ≤ W) (x : H) :
    ‖x - W.starProjection x‖ ≤ ‖x - U.starProjection x‖ := by
  rw [W.starProjection_minimal x]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    (⟨U.starProjection x, hUW (U.starProjection_apply_mem x)⟩ : W)

/-- Join of two $G$-equivariant Galerkin schemes, with subspaces
$n \mapsto S_1.\mathrm{subspace}(n) \sqcup S_2.\mathrm{subspace}(n)$. -/
def sup (S₁ S₂ : EquivariantGalerkinScheme G H) : EquivariantGalerkinScheme G H where
  subspace n := S₁.subspace n ⊔ S₂.subspace n
  finiteDimensional n := inferInstance
  invariant n g x hx := by
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
    rw [smul_add]; exact Submodule.add_mem_sup (S₁.invariant n g u hu) (S₂.invariant n g v hv)
  monotone n := sup_le_sup (S₁.monotone n) (S₂.monotone n)
  tendsto_proj x := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp (S₁.tendsto_proj_apply x))
    rw [norm_sub_rev, norm_sub_rev (S₁.proj n x)]
    have : CompleteSpace ↥(S₁.subspace n ⊔ S₂.subspace n) :=
      FiniteDimensional.completeSpace ℝ ↥(S₁.subspace n ⊔ S₂.subspace n)
    have : (S₁.subspace n ⊔ S₂.subspace n).HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace _
    exact norm_sub_starProjection_le_of_le _root_.le_sup_left x

@[simp, grind =] theorem sup_subspace (S₁ S₂ : EquivariantGalerkinScheme G H) (n : ℕ) :
    (S₁.sup S₂).subspace n = S₁.subspace n ⊔ S₂.subspace n := rfl

theorem le_sup_left (S₁ S₂ : EquivariantGalerkinScheme G H) (n : ℕ) :
    S₁.subspace n ≤ (S₁.sup S₂).subspace n := _root_.le_sup_left

theorem le_sup_right (S₁ S₂ : EquivariantGalerkinScheme G H) (n : ℕ) :
    S₂.subspace n ≤ (S₁.sup S₂).subspace n := _root_.le_sup_right
end EquivariantGalerkinScheme
end EquivariantGalerkinSchemeDefs

section GalerkinAdmissibility
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [DistribMulAction G H]
namespace EquivariantGalerkinScheme
section SingleScheme
variable (S : EquivariantGalerkinScheme G H)
/-- The slice $\Omega_n := \Omega \cap \mathscr{H}_n$ as a subset of `S.subspace n`. -/
def slice (n : ℕ) (Ω : Set H) : Set (S.subspace n) := (Subtype.val : S.subspace n → H) ⁻¹' Ω

theorem slice_def (n : ℕ) (Ω : Set H) : S.slice n Ω = (Subtype.val : S.subspace n → H) ⁻¹' Ω := rfl

@[simp, grind =] theorem mem_slice_iff (n : ℕ) {Ω : Set H} {x : S.subspace n} :
    x ∈ S.slice n Ω ↔ (x : H) ∈ Ω := Iff.rfl

@[simp] theorem slice_empty (n : ℕ) : S.slice n (∅ : Set H) = ∅ := rfl

theorem isOpen_slice (n : ℕ) {Ω : Set H} (hΩ : IsOpen Ω) : IsOpen (S.slice n Ω) :=
  hΩ.preimage continuous_subtype_val

theorem isBounded_slice (n : ℕ) {Ω : Set H} (hΩ : Bornology.IsBounded Ω) :
    Bornology.IsBounded (S.slice n Ω) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : S.subspace n)]
  rcases (Metric.isBounded_iff_subset_closedBall (0 : H)).mp hΩ with ⟨R, hR⟩
  exact ⟨R, fun x hx ↦ hR hx⟩

theorem isInvariantSet_slice (n : ℕ) {Ω : Set H} (hΩ : PaperLib.MulAction.IsInvariantSet G Ω) :
    PaperLib.MulAction.IsInvariantSet G (S.slice n Ω) := fun g _ hx ↦ hΩ g hx

theorem closure_slice_subset (n : ℕ) (Ω : Set H) : closure (S.slice n Ω) ⊆ S.slice n (closure Ω) :=
  continuous_subtype_val.closure_preimage_subset Ω

/-- The topological frontier of a slice of an open set $\Omega$ maps into $\partial \Omega$. -/
theorem frontier_slice_subset (n : ℕ) {Ω : Set H} (hΩ : IsOpen Ω) {x : S.subspace n}
    (hx : x ∈ frontier (S.slice n Ω)) : (x : H) ∈ frontier Ω := by
  have hx_not : x ∉ S.slice n Ω := (S.isOpen_slice n hΩ).interior_eq ▸ hx.2
  exact ⟨S.closure_slice_subset n Ω hx.1, hΩ.interior_eq.symm ▸ hx_not⟩

/-- The $n$-th Galerkin approximation map $x \mapsto x - P_n K(x)$ on `S.subspace n`. -/
noncomputable def galerkinMap (n : ℕ) (K : H → H) (x : S.subspace n) : S.subspace n :=
  x - S.projSub n (K x)

theorem galerkinMap_def (n : ℕ) (K : H → H) :
    S.galerkinMap n K = fun x : S.subspace n ↦ x - S.projSub n (K x) := rfl

@[simp, grind =] theorem galerkinMap_apply (n : ℕ) (K : H → H) (x : S.subspace n) :
    S.galerkinMap n K x = x - S.projSub n (K x) := rfl

theorem coe_galerkinMap_apply (n : ℕ) (K : H → H) (x : S.subspace n) :
    (S.galerkinMap n K x : H) = (x : H) - S.proj n (K x) := rfl

theorem galerkinMap_isEquivariant [IsIsometricSMul G H] (n : ℕ) {K : H → H}
    (hK : MulAction.IsEquivariant G K) : MulAction.IsEquivariant G (S.galerkinMap n K) := by
  rw [MulAction.isEquivariant_iff]; intro g x; apply Subtype.ext
  simp only [coe_galerkinMap_apply, coe_smul_subspace, smul_sub]
  rw [MulAction.isEquivariant_iff.mp hK g x.1,
    MulAction.isEquivariant_iff.mp (S.proj_isEquivariant n) g (K x.1)]

theorem galerkinMap_continuousOn (n : ℕ) {K : H → H} {Ω : Set H}
    (hK : ContinuousOn K (closure Ω)) : ContinuousOn (S.galerkinMap n K) (closure (S.slice n Ω)) :=
  continuousOn_id.sub ((S.projSub n).continuous.comp_continuousOn
    (hK.comp continuous_subtype_val.continuousOn fun _ hx ↦ S.closure_slice_subset n Ω hx))

private lemma tendsto_proj_of_tendsto {m : ℕ → ℕ} {u : ℕ → H} {x₀ : H}
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop) (hu : Filter.Tendsto u Filter.atTop (𝓝 x₀)) :
    Filter.Tendsto (fun k ↦ S.proj (m k) (u k)) Filter.atTop (𝓝 x₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
    simpa only [add_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hu).add
      (tendsto_iff_norm_sub_tendsto_zero.mp ((S.tendsto_proj_apply x₀).comp hm)))
  rw [show S.proj (m k) (u k) - x₀ = S.proj (m k) (u k - x₀) + (S.proj (m k) x₀ - x₀) by
    rw [map_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add (S.norm_proj_apply_le (m k) (u k - x₀)) le_rfl)
end SingleScheme
private lemma eventually_ne_zero_convex_proj_param (S₁ S₂ : EquivariantGalerkinScheme G H)
    {K : ℝ → H → H} {Ω : Set H}
    (hK_cont : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hK_comp : HasCompactImageClosure (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ frontier Ω))
    (hfree : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, x - K t x ≠ 0) :
    ∀ᶠ n in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω,
      x - t • S₁.proj n (K t x) - (1 - t) • S₂.proj n (K t x) ≠ 0 := by
  by_contra hnot; rw [Filter.not_eventually] at hnot
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hnot
  have hex : ∀ k, ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ frontier Ω,
      x - t • S₁.proj (φ k) (K t x) - (1 - t) • S₂.proj (φ k) (K t x) = 0 := fun k ↦ by
    have hk := hφ k; push Not at hk; exact hk
  choose t ht x hx heq using hex
  obtain ⟨⟨t₀, x₀⟩, ⟨ht₀, _⟩, ψ, hψ_mono, hψ_lim⟩ := (isCompact_Icc.prod hK_comp).tendsto_subseq
    (x := fun k ↦ (t k, K (t k) (x k)))
    (fun k ↦ ⟨ht k, subset_closure ⟨(t k, x k), ⟨ht k, hx k⟩, rfl⟩⟩)
  have hm := hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
  have ht_lim : Filter.Tendsto (fun k ↦ t (ψ k)) Filter.atTop (𝓝 t₀) :=
    (continuous_fst.tendsto _).comp hψ_lim
  have hK_lim : Filter.Tendsto (fun k ↦ K (t (ψ k)) (x (ψ k))) Filter.atTop (𝓝 x₀) :=
    (continuous_snd.tendsto _).comp hψ_lim
  have hx_lim : Filter.Tendsto (fun k ↦ x (ψ k)) Filter.atTop (𝓝 x₀) := by
    have hsum := (ht_lim.smul (S₁.tendsto_proj_of_tendsto hm hK_lim)).add
      ((tendsto_const_nhds (x := (1 : ℝ)).sub ht_lim).smul (S₂.tendsto_proj_of_tendsto hm hK_lim))
    rw [show t₀ • x₀ + (1 - t₀) • x₀ = x₀ by module] at hsum
    exact hsum.congr fun k ↦ by
      have h0 := heq (ψ k); rw [sub_sub, sub_eq_zero] at h0; exact h0.symm
  have hx₀_fr : x₀ ∈ frontier Ω := isClosed_frontier.mem_of_tendsto hx_lim
    (Filter.Eventually.of_forall fun k ↦ hx (ψ k))
  have hKx₀ : Filter.Tendsto (fun k ↦ K (t (ψ k)) (x (ψ k))) Filter.atTop (𝓝 (K t₀ x₀)) :=
    (hK_cont (t₀, x₀) ⟨ht₀, hx₀_fr.1⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht_lim.prodMk_nhds hx_lim)
        (Filter.Eventually.of_forall fun k ↦ ⟨ht (ψ k), (hx (ψ k)).1⟩))
  exact hfree t₀ ht₀ x₀ hx₀_fr (sub_eq_zero.mpr (tendsto_nhds_unique hK_lim hKx₀))

private lemma eventually_ne_zero_convex_proj (S₁ S₂ : EquivariantGalerkinScheme G H)
    {K : H → H} {Ω : Set H} (hK_cont : ContinuousOn K (closure Ω))
    (hK_comp : HasCompactImageClosure K (frontier Ω)) (hfree : ∀ x ∈ frontier Ω, x - K x ≠ 0) :
    ∀ᶠ n in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω,
      x - t • S₁.proj n (K x) - (1 - t) • S₂.proj n (K x) ≠ 0 := by
  refine eventually_ne_zero_convex_proj_param S₁ S₂ (K := fun _ ↦ K)
    (hK_cont.comp continuousOn_snd fun _ hp ↦ hp.2) ?_ (fun _ _ ↦ hfree)
  refine hK_comp.of_isClosed_subset isClosed_closure (closure_mono ?_)
  rintro _ ⟨⟨_, x⟩, ⟨_, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩

/-- For sufficiently large $n$, `S.galerkinMap n K` has no zeros on `S.subspace n ∩ frontier Ω`. -/
theorem eventually_galerkinMap_ne_zero_on_frontier (S : EquivariantGalerkinScheme G H)
    {K : H → H} {Ω : Set H} (hK_cont : ContinuousOn K (closure Ω))
    (hK_comp : HasCompactImageClosure K (frontier Ω)) (hfree : ∀ x ∈ frontier Ω, x - K x ≠ 0) :
    ∀ᶠ n in Filter.atTop, ∀ x : S.subspace n, (x : H) ∈ frontier Ω → S.galerkinMap n K x ≠ 0 := by
  filter_upwards [eventually_ne_zero_convex_proj S S hK_cont hK_comp hfree] with n hn x hx h0
  have h1 := hn 1 ⟨zero_le_one, le_rfl⟩ x.1 hx
  simp only [one_smul, sub_self, zero_smul, sub_zero] at h1; exact h1 (congr_arg Subtype.val h0)

/-- Eventual $G$-admissibility of the finite-dimensional Galerkin approximations
$(x \mapsto x - P_n K(x),\, \Omega_n)$. -/
theorem eventually_isAdmissibleGPair_galerkin [IsIsometricSMul G H]
    (S : EquivariantGalerkinScheme G H) {K : H → H} {Ω : Set H}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_inv : PaperLib.MulAction.IsInvariantSet G Ω)
    (hK_eq : MulAction.IsEquivariant G K) (hK_cont : ContinuousOn K (closure Ω))
    (hK_comp : HasCompactImageClosure K (frontier Ω)) (hfree : ∀ x ∈ frontier Ω, x - K x ≠ 0) :
    ∀ᶠ n in Filter.atTop, IsAdmissibleGPair G (S.galerkinMap n K) (S.slice n Ω) := by
  filter_upwards [S.eventually_galerkinMap_ne_zero_on_frontier hK_cont hK_comp hfree] with n hn
  exact ⟨S.isOpen_slice n hΩ_open, S.isBounded_slice n hΩ_bdd, S.isInvariantSet_slice n hΩ_inv,
    S.galerkinMap_isEquivariant n hK_eq, S.galerkinMap_continuousOn n hK_cont,
    fun x hx ↦ hn x (S.frontier_slice_subset n hΩ_open hx)⟩
end EquivariantGalerkinScheme
end GalerkinAdmissibility

section TransitionAndRefinementHomotopy
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [DistribMulAction G H]
namespace EquivariantGalerkinScheme
section TwoSchemes
variable (S S' : EquivariantGalerkinScheme G H) (hle : ∀ n, S.subspace n ≤ S'.subspace n)
/-- Continuous linear inclusion `S.subspace n →L[ℝ] S'.subspace n` for $S_n \le S'_n$. -/
def inclOfLe (n : ℕ) : S.subspace n →L[ℝ] S'.subspace n where
  toLinearMap := Submodule.inclusion (hle n)
  cont := continuous_subtype_val.subtype_mk _

theorem inclOfLe_def (n : ℕ) :
    S.inclOfLe S' hle n = ⟨Submodule.inclusion (hle n), continuous_subtype_val.subtype_mk _⟩ := rfl

@[simp, grind =] theorem coe_inclOfLe_apply (n : ℕ) (x : S.subspace n) :
    (S.inclOfLe S' hle n x : H) = (x : H) := rfl

theorem inclOfLe_isEquivariant (n : ℕ) : MulAction.IsEquivariant G (S.inclOfLe S' hle n) :=
  fun _ _ ↦ rfl
end TwoSchemes
section SingleStep
variable (S : EquivariantGalerkinScheme G H)
/-- Continuous linear inclusion $\mathscr{H}_n \hookrightarrow \mathscr{H}_{n+1}$. -/
def inclSucc (n : ℕ) : S.subspace n →L[ℝ] S.subspace (n + 1) := S.inclOfLe S.shift S.monotone n

theorem inclSucc_def (n : ℕ) : S.inclSucc n = S.inclOfLe S.shift S.monotone n := rfl

@[simp, grind =] theorem coe_inclSucc_apply (n : ℕ) (x : S.subspace n) :
    (S.inclSucc n x : H) = (x : H) := rfl

theorem inclSucc_isEquivariant (n : ℕ) : MulAction.IsEquivariant G (S.inclSucc n) :=
  S.inclOfLe_isEquivariant S.shift S.monotone n

/-- The orthogonal step complement $\mathscr{H}_n^\perp \cap \mathscr{H}_{n+1} \le H$. -/
noncomputable def complement (n : ℕ) : Submodule ℝ H := (S.subspace n)ᗮ ⊓ S.subspace (n + 1)

theorem complement_def (n : ℕ) : S.complement n = (S.subspace n)ᗮ ⊓ S.subspace (n + 1) := rfl

@[simp, grind =] theorem mem_complement_iff (n : ℕ) {w : H} :
    w ∈ S.complement n ↔ w ∈ (S.subspace n)ᗮ ∧ w ∈ S.subspace (n + 1) := Iff.rfl

/-- Under an isometric $G$-action, `S.complement n` is $G$-invariant. -/
theorem complement_invariant [IsIsometricSMul G H] (n : ℕ) (g : G) (w : H)
    (hw : w ∈ S.complement n) : g • w ∈ S.complement n := by
  refine ⟨(Submodule.mem_orthogonal _ _).mpr fun u hu ↦ ?_, S.invariant (n + 1) g w hw.2⟩
  calc ⟪u, g • w⟫ = ⟪g • (g⁻¹ • u), g • w⟫ := by rw [smul_inv_smul]
    _ = ⟪g⁻¹ • u, w⟫ := inner_smul_smul_of_isIsometricSMul g _ _
    _ = 0 := (Submodule.mem_orthogonal _ _).mp hw.1 (g⁻¹ • u) (S.invariant n g⁻¹ u hu)

instance instFiniteDimensionalComplement (n : ℕ) : FiniteDimensional ℝ (S.complement n) :=
  Submodule.finiteDimensional_of_le (inf_le_right : S.complement n ≤ S.subspace (n + 1))

noncomputable instance instDistribMulActionComplement [IsIsometricSMul G H] (n : ℕ) :
    DistribMulAction G (S.complement n) := subspaceDistribMulAction (S.complement_invariant n)

@[simp, grind =] theorem coe_smul_complement [IsIsometricSMul G H] (n : ℕ) (g : G)
    (w : S.complement n) : ((g • w : S.complement n) : H) = g • (w : H) := rfl

/-- Orthogonal splitting equivalence
$\mathscr{H}_{n+1} \simeq_L \mathscr{H}_n \times (\mathscr{H}_n^\perp \cap \mathscr{H}_{n+1})$. -/
noncomputable def splitSuccEquiv (n : ℕ) :
    S.subspace (n + 1) ≃L[ℝ] S.subspace n × S.complement n where
  toFun x := (S.projSub n x.1, ⟨x.1 - S.proj n x.1,
    ⟨Submodule.sub_starProjection_mem_orthogonal x.1,
      (S.subspace (n + 1)).sub_mem x.2 (S.monotone n (S.proj_apply_mem n x.1))⟩⟩)
  map_add' x y := Prod.ext (map_add (S.projSub n) x.1 y.1) <| Subtype.ext <| by
    change (x.1 + y.1) - S.proj n (x.1 + y.1) = (x.1 - S.proj n x.1) + (y.1 - S.proj n y.1)
    rw [map_add]; abel
  map_smul' r x := Prod.ext (map_smul (S.projSub n) r x.1) <| Subtype.ext <| by
    change (r • x.1) - S.proj n (r • x.1) = r • (x.1 - S.proj n x.1); rw [map_smul, smul_sub]
  invFun p := ⟨(p.1 : H) + (p.2 : H), (S.subspace (n + 1)).add_mem (S.monotone n p.1.2) p.2.2.2⟩
  left_inv x := Subtype.ext (add_sub_cancel (S.proj n x.1) x.1)
  right_inv p := by
    have h0 : S.proj n (p.2 : H) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff (K := S.subspace n)).mpr p.2.2.1
    have hproj : S.proj n ((p.1 : H) + (p.2 : H)) = (p.1 : H) := by
      rw [map_add, S.proj_eq_self_of_mem n p.1.2, h0, add_zero]
    refine Prod.ext (Subtype.ext hproj) (Subtype.ext ?_)
    change ((p.1 : H) + (p.2 : H)) - S.proj n ((p.1 : H) + (p.2 : H)) = (p.2 : H)
    rw [hproj, add_sub_cancel_left]
  continuous_toFun := ((S.projSub n).continuous.comp continuous_subtype_val).prodMk
    ((continuous_subtype_val.sub ((S.proj n).continuous.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[simp, grind =] theorem splitSuccEquiv_apply_fst (n : ℕ) (x : S.subspace (n + 1)) :
    (S.splitSuccEquiv n x).1 = S.projSub n x.1 := rfl

@[simp, grind =] theorem coe_splitSuccEquiv_apply_snd (n : ℕ) (x : S.subspace (n + 1)) :
    ((S.splitSuccEquiv n x).2 : H) = (x : H) - S.proj n x.1 := rfl

@[simp, grind =] theorem coe_splitSuccEquiv_symm_apply (n : ℕ)
    (p : S.subspace n × S.complement n) :
    ((S.splitSuccEquiv n).symm p : H) = (p.1 : H) + (p.2 : H) := rfl

/-- Under an isometric $G$-action, `S.splitSuccEquiv n` is $G$-equivariant. -/
theorem splitSuccEquiv_isEquivariant [IsIsometricSMul G H] (n : ℕ) :
    MulAction.IsEquivariant G (S.splitSuccEquiv n) := fun g x ↦
  Prod.ext (MulAction.isEquivariant_iff.mp (S.projSub_isEquivariant n) g x.1) (Subtype.ext <| by
    simp only [coe_splitSuccEquiv_apply_snd, Prod.smul_snd, coe_smul_complement, coe_smul_subspace]
    rw [MulAction.isEquivariant_iff.mp (S.proj_isEquivariant n) g x.1, smul_sub])
end SingleStep
section TwoSchemeRefinement
variable (S S' : EquivariantGalerkinScheme G H) (hle : ∀ n, S.subspace n ≤ S'.subspace n)
/-- Comparison homotopy between $S$ and a finer scheme $S'$ ($S_n \le S'_n$) on `S'.subspace n`:
$\mathfrak{h}_n(t, x) = x - t P_{S, n} K(x) - (1 - t) P_{S', n} K(x)$. -/
noncomputable def galerkinRefinement (n : ℕ) (K : H → H) (t : ℝ) (x : S'.subspace n) :
    S'.subspace n :=
  x - t • S.inclOfLe S' hle n (S.projSub n (K x)) - (1 - t) • S'.projSub n (K x)

theorem galerkinRefinement_def (n : ℕ) (K : H → H) :
    S.galerkinRefinement S' hle n K = fun (t : ℝ) (x : S'.subspace n) ↦
      x - t • S.inclOfLe S' hle n (S.projSub n (K x)) - (1 - t) • S'.projSub n (K x) := rfl

@[simp, grind =] theorem galerkinRefinement_apply (n : ℕ) (K : H → H) (t : ℝ) (x : S'.subspace n) :
    S.galerkinRefinement S' hle n K t x =
      x - t • S.inclOfLe S' hle n (S.projSub n (K x)) - (1 - t) • S'.projSub n (K x) := rfl

theorem coe_galerkinRefinement_apply (n : ℕ) (K : H → H) (t : ℝ) (x : S'.subspace n) :
    (S.galerkinRefinement S' hle n K t x : H) =
      (x : H) - t • S.proj n (K x) - (1 - t) • S'.proj n (K x) := rfl

@[simp] theorem galerkinRefinement_zero (n : ℕ) (K : H → H) :
    S.galerkinRefinement S' hle n K 0 = S'.galerkinMap n K := by ext x; simp

theorem galerkinRefinement_one_apply (n : ℕ) (K : H → H) (x : S'.subspace n) :
    S.galerkinRefinement S' hle n K 1 x = x - S.inclOfLe S' hle n (S.projSub n (K x)) := by simp
end TwoSchemeRefinement
section SingleTransition
variable (S : EquivariantGalerkinScheme G H)
/-- The Galerkin transition homotopy on `S.subspace (n + 1)`:
$\mathfrak{h}_n(t, x) = x - t P_n K(x) - (1 - t) P_{n+1} K(x)$. -/
noncomputable def galerkinTransition (n : ℕ) (K : H → H) (t : ℝ) (x : S.subspace (n + 1)) :
    S.subspace (n + 1) := S.galerkinRefinement S.shift S.monotone n K t x

theorem galerkinTransition_def (n : ℕ) (K : H → H) :
    S.galerkinTransition n K = fun (t : ℝ) (x : S.subspace (n + 1)) ↦
      x - t • S.inclSucc n (S.projSub n (K x)) - (1 - t) • S.projSub (n + 1) (K x) := rfl

@[simp, grind =] theorem galerkinTransition_apply (n : ℕ) (K : H → H) (t : ℝ)
    (x : S.subspace (n + 1)) : S.galerkinTransition n K t x =
      x - t • S.inclSucc n (S.projSub n (K x)) - (1 - t) • S.projSub (n + 1) (K x) := rfl

theorem coe_galerkinTransition_apply (n : ℕ) (K : H → H) (t : ℝ) (x : S.subspace (n + 1)) :
    (S.galerkinTransition n K t x : H) =
      (x : H) - t • S.proj n (K x) - (1 - t) • S.proj (n + 1) (K x) := rfl

@[simp] theorem galerkinTransition_zero (n : ℕ) (K : H → H) :
    S.galerkinTransition n K 0 = S.galerkinMap (n + 1) K :=
  S.galerkinRefinement_zero S.shift S.monotone n K

theorem galerkinTransition_one_apply (n : ℕ) (K : H → H) (x : S.subspace (n + 1)) :
    S.galerkinTransition n K 1 x = x - S.inclSucc n (S.projSub n (K x)) :=
  S.galerkinRefinement_one_apply S.shift S.monotone n K x

/-- Under `S.splitSuccEquiv n`, `S.galerkinTransition n K 1` acts as the identity on
`S.complement n` and as $u \mapsto u - P_n K(u + w)$ on `S.subspace n`. -/
theorem splitSuccEquiv_galerkinTransition_one (n : ℕ) (K : H → H) (x : S.subspace (n + 1)) :
    S.splitSuccEquiv n (S.galerkinTransition n K 1 x) =
      (S.projSub n x.1 - S.projSub n (K x.1), (S.splitSuccEquiv n x).2) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp [map_sub]
  · rw [coe_splitSuccEquiv_apply_snd, coe_splitSuccEquiv_apply_snd, galerkinTransition_one_apply]
    simp only [AddSubgroupClass.coe_sub, coe_inclSucc_apply, coe_projSub_apply, map_sub, proj_idem]
    abel

/-- Along $\mathscr{H}_n \times \{0\}$, `S.galerkinTransition n K 1` equals
`(S.galerkinMap n K u, 0)` under `S.splitSuccEquiv n`. -/
theorem splitSuccEquiv_galerkinTransition_one_inclSucc (n : ℕ) (K : H → H) (u : S.subspace n) :
    S.splitSuccEquiv n (S.galerkinTransition n K 1 (S.inclSucc n u)) = (S.galerkinMap n K u, 0) :=
  by
    rw [splitSuccEquiv_galerkinTransition_one]
    exact Prod.ext (Subtype.ext (by simp [S.proj_eq_self_of_mem n u.2]))
      (Subtype.ext (by simp [S.proj_eq_self_of_mem n u.2]))

/-- The decoupled suspension map $x \mapsto x - P_n K(P_n x)$ on `S.subspace (n + 1)`. -/
noncomputable def galerkinSuspended (n : ℕ) (K : H → H) (x : S.subspace (n + 1)) :
    S.subspace (n + 1) := x - S.inclSucc n (S.projSub n (K (S.proj n x)))

theorem galerkinSuspended_def (n : ℕ) (K : H → H) : S.galerkinSuspended n K =
    fun x : S.subspace (n + 1) ↦ x - S.inclSucc n (S.projSub n (K (S.proj n x))) := rfl

@[simp, grind =] theorem galerkinSuspended_apply (n : ℕ) (K : H → H) (x : S.subspace (n + 1)) :
    S.galerkinSuspended n K x = x - S.inclSucc n (S.projSub n (K (S.proj n x))) := rfl

/-- Under `S.splitSuccEquiv n`, `S.galerkinSuspended n K` is `Prod.map (S.galerkinMap n K) id`. -/
theorem splitSuccEquiv_galerkinSuspended (n : ℕ) (K : H → H) (p : S.subspace n × S.complement n) :
    S.splitSuccEquiv n (S.galerkinSuspended n K ((S.splitSuccEquiv n).symm p)) =
      Prod.map (S.galerkinMap n K) id p := by
  have hproj : S.proj n ((p.1 : H) + (p.2 : H)) = (p.1 : H) := by
    rw [map_add, S.proj_eq_self_of_mem n p.1.2, S.proj_def,
      (Submodule.starProjection_apply_eq_zero_iff (K := S.subspace n)).mpr p.2.2.1, add_zero]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp [hproj, map_sub]
  · rw [coe_splitSuccEquiv_apply_snd, galerkinSuspended_apply]
    simp only [AddSubgroupClass.coe_sub, coe_splitSuccEquiv_symm_apply, coe_inclSucc_apply,
      coe_projSub_apply, hproj, map_sub, proj_idem]
    change (p.1 : H) + (p.2 : H) - S.proj n (K p.1) - ((p.1 : H) - S.proj n (K p.1)) = (p.2 : H)
    abel

/-- Zeros of `S.galerkinTransition n K 1` are precisely images under `S.inclSucc n` of zeros of
`S.galerkinMap n K`. -/
theorem galerkinTransition_one_eq_zero_iff (n : ℕ) (K : H → H) (x : S.subspace (n + 1)) :
    S.galerkinTransition n K 1 x = 0 ↔
      ∃ u : S.subspace n, S.inclSucc n u = x ∧ S.galerkinMap n K u = 0 := by
  constructor
  · intro h0
    have hx' : (x : H) - S.proj n (K x.1) = 0 := by
      simpa only [coe_galerkinTransition_apply, one_smul, sub_self, zero_smul, sub_zero,
        ZeroMemClass.coe_zero] using congr_arg Subtype.val h0
    exact ⟨⟨x.1, (sub_eq_zero.mp hx') ▸ S.proj_apply_mem n (K x.1)⟩, Subtype.ext rfl,
      Subtype.ext (by rw [coe_galerkinMap_apply, ZeroMemClass.coe_zero]; exact hx')⟩
  · rintro ⟨u, rfl, hu⟩
    exact Subtype.ext (by
      simpa only [coe_galerkinTransition_apply, coe_galerkinMap_apply, one_smul, sub_self,
        zero_smul, sub_zero, coe_inclSucc_apply, ZeroMemClass.coe_zero] using
        congr_arg Subtype.val hu)
end SingleTransition
/-- Eventual admissibility of the comparison homotopy `S.galerkinRefinement S' hle n K` between
$S$ and a finer scheme $S'$ ($S_n \le S'_n$). -/
theorem eventually_isAdmissibleGHomotopy_refinement [SMulCommClass G ℝ H] [IsIsometricSMul G H]
    (S S' : EquivariantGalerkinScheme G H) (hle : ∀ n, S.subspace n ≤ S'.subspace n)
    {K : H → H} {Ω : Set H} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_inv : PaperLib.MulAction.IsInvariantSet G Ω) (hK_eq : MulAction.IsEquivariant G K)
    (hK_cont : ContinuousOn K (closure Ω)) (hK_comp : HasCompactImageClosure K (frontier Ω))
    (hfree : ∀ x ∈ frontier Ω, x - K x ≠ 0) :
    ∀ᶠ n in Filter.atTop,
      IsAdmissibleGHomotopy G (S.galerkinRefinement S' hle n K) (S'.slice n Ω) := by
  filter_upwards [eventually_ne_zero_convex_proj S S' hK_cont hK_comp hfree] with n hn
  have hKs : ContinuousOn (fun x : S'.subspace n ↦ K x.1) (closure (S'.slice n Ω)) :=
    hK_cont.comp continuous_subtype_val.continuousOn fun _ hx ↦ S'.closure_slice_subset n Ω hx
  have hP₁ := ((S.inclOfLe S' hle n).continuous.comp (S.projSub n).continuous).comp_continuousOn hKs
  have hP₂ := (S'.projSub n).continuous.comp_continuousOn hKs
  refine ⟨fun t ht ↦ ⟨S'.isOpen_slice n hΩ_open, S'.isBounded_slice n hΩ_bdd,
    S'.isInvariantSet_slice n hΩ_inv, fun g x ↦ Subtype.ext ?_,
    (continuousOn_id.sub ((continuousOn_const (c := t)).smul hP₁)).sub
      ((continuousOn_const (c := 1 - t)).smul hP₂),
    fun x hx h0 ↦ hn t ht x.1 (S'.frontier_slice_subset n hΩ_open hx) (congr_arg Subtype.val h0)⟩,
    (continuousOn_snd.sub (continuousOn_fst.smul
      (hP₁.comp (s := Set.Icc (0 : ℝ) 1 ×ˢ closure (S'.slice n Ω)) continuousOn_snd
        fun _ hp ↦ hp.2))).sub ((continuousOn_const.sub continuousOn_fst).smul
      (hP₂.comp (s := Set.Icc (0 : ℝ) 1 ×ˢ closure (S'.slice n Ω)) continuousOn_snd
        fun _ hp ↦ hp.2))⟩
  simp only [coe_galerkinRefinement_apply, coe_smul_subspace, smul_sub, smul_comm g]
  rw [MulAction.isEquivariant_iff.mp hK_eq g x.1,
    MulAction.isEquivariant_iff.mp (S.proj_isEquivariant n) g (K x.1),
    MulAction.isEquivariant_iff.mp (S'.proj_isEquivariant n) g (K x.1)]

/-- Eventual admissibility of the Galerkin transition homotopy `S.galerkinTransition n K` on
`S.slice (n + 1) Ω`. -/
theorem eventually_isAdmissibleGHomotopy_galerkin [SMulCommClass G ℝ H] [IsIsometricSMul G H]
    (S : EquivariantGalerkinScheme G H) {K : H → H} {Ω : Set H}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_inv : PaperLib.MulAction.IsInvariantSet G Ω)
    (hK_eq : MulAction.IsEquivariant G K) (hK_cont : ContinuousOn K (closure Ω))
    (hK_comp : HasCompactImageClosure K (frontier Ω)) (hfree : ∀ x ∈ frontier Ω, x - K x ≠ 0) :
    ∀ᶠ n in Filter.atTop,
      IsAdmissibleGHomotopy G (S.galerkinTransition n K) (S.slice (n + 1) Ω) :=
  S.eventually_isAdmissibleGHomotopy_refinement S.shift S.monotone
    hΩ_open hΩ_bdd hΩ_inv hK_eq hK_cont hK_comp hfree

/-- Eventual admissibility of $(t, x) \mapsto x - P_n K(t, x)$ for a one-parameter compact
$G$-equivariant homotopy $K : \mathbb{R} \to H \to H$. -/
theorem eventually_isAdmissibleGHomotopy_galerkin_param [IsIsometricSMul G H]
    (S : EquivariantGalerkinScheme G H) {K : ℝ → H → H} {Ω : Set H}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_inv : PaperLib.MulAction.IsInvariantSet G Ω)
    (hK_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, MulAction.IsEquivariant G (K t))
    (hK_cont : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hK_comp : HasCompactImageClosure (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ frontier Ω))
    (hfree : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, x - K t x ≠ 0) :
    ∀ᶠ n in Filter.atTop,
      IsAdmissibleGHomotopy G (fun t x ↦ S.galerkinMap n (K t) x) (S.slice n Ω) := by
  filter_upwards [eventually_ne_zero_convex_proj_param S S hK_cont hK_comp hfree] with n hn
  have hK_u : ContinuousOn (fun p : ℝ × S.subspace n ↦ K p.1 p.2.1)
      (Set.Icc (0 : ℝ) 1 ×ˢ closure (S.slice n Ω)) :=
    hK_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      fun _ hp ↦ ⟨hp.1, S.closure_slice_subset n Ω hp.2⟩
  refine ⟨fun t ht ↦ ⟨S.isOpen_slice n hΩ_open, S.isBounded_slice n hΩ_bdd,
    S.isInvariantSet_slice n hΩ_inv, S.galerkinMap_isEquivariant n (hK_eq t ht),
    S.galerkinMap_continuousOn n
      (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht, hx⟩),
    fun x hx h0 ↦ ?_⟩, continuousOn_snd.sub ((S.projSub n).continuous.comp_continuousOn hK_u)⟩
  have h1 := hn t ht x.1 (S.frontier_slice_subset n hΩ_open hx)
  rw [show x.1 - t • S.proj n (K t x.1) - (1 - t) • S.proj n (K t x.1) =
      x.1 - S.proj n (K t x.1) by module] at h1
  exact h1 (congr_arg Subtype.val h0)
end EquivariantGalerkinScheme
end TransitionAndRefinementHomotopy

private lemma ne_zero_frontier_of_disjoint_cov {H : Type*} [TopologicalSpace H] [Sub H] [Zero H]
    {K : H → H} {Ω Ω₁ Ω₂ : Set H} (hΩ_open : IsOpen Ω) (hΩ₁_open : IsOpen Ω₁)
    (hΩ₂_open : IsOpen Ω₂) (hdisj : Disjoint Ω₁ Ω₂) (hsub₁ : Ω₁ ⊆ Ω)
    (hfree : ∀ x ∈ frontier Ω, x - K x ≠ 0) (hcov : ∀ x ∈ Ω, x - K x = 0 → x ∈ Ω₁ ∪ Ω₂) :
    ∀ x ∈ frontier Ω₁, x - K x ≠ 0 := fun x hx h0 ↦ by
  have h1 : x ∉ Ω₁ := hΩ₁_open.interior_eq ▸ hx.2
  have h2 : x ∉ Ω₂ := fun hx₂ ↦ Set.disjoint_left.mp (hdisj.closure_left hΩ₂_open) hx.1 hx₂
  by_cases hxΩ : x ∈ Ω
  · exact (hcov x hxΩ h0).elim h1 h2
  · exact hfree x ⟨closure_mono hsub₁ hx.1, hΩ_open.interior_eq.symm ▸ hxΩ⟩ h0

section GalerkinDegreeStabilization
/-- An equivariant finite-dimensional degree assignment on finite-dimensional $G$-invariant
subspaces of $H$ valued in $R$, satisfying homotopy invariance and refinement-suspension
stability. -/
structure GalerkinDegreeFamily (G H R : Type*) [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [DistribMulAction G H] where
  /-- Degree assigned to $(f, D)$ on a finite-dimensional $G$-invariant subspace $U \le H$. -/
  deg : ∀ (U : Submodule ℝ H) [FiniteDimensional ℝ U],
    (∀ (g : G) (x : H), x ∈ U → g • x ∈ U) → (U → U) → Set U → R
  /-- Homotopy invariance along admissible $G$-homotopies on every subspace $U \le H$. -/
  homotopy : ∀ (U : Submodule ℝ H) [FiniteDimensional ℝ U]
    (hinv : ∀ (g : G) (x : H), x ∈ U → g • x ∈ U) (h : ℝ → U → U) (D : Set U),
    @IsAdmissibleGHomotopy G _ U _ _ (subspaceDistribMulAction hinv).toMulAction h D →
    ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, deg U hinv (h t₁) D = deg U hinv (h t₂) D
  /-- Refinement-suspension stability for nested finite-dimensional $G$-invariant subspaces
  $U \le V \le H$. -/
  refinement_suspension : ∀ (U V : Submodule ℝ H) [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (hU : ∀ (g : G) (x : H), x ∈ U → g • x ∈ U) (hV : ∀ (g : G) (x : H), x ∈ V → g • x ∈ V)
    (hUV : U ≤ V) (K : H → H) (Ω : Set H),
    have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
    have : U.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace U
    @IsAdmissibleGPair G _ U _ _ (subspaceDistribMulAction hU).toMulAction
      (fun x : U ↦ x - U.orthogonalProjectionOnto (K x)) (Subtype.val ⁻¹' Ω) →
    @IsAdmissibleGPair G _ V _ _ (subspaceDistribMulAction hV).toMulAction
      (fun x : V ↦ x - ⟨U.starProjection (K x), hUV (U.starProjection_apply_mem (K x))⟩)
      (Subtype.val ⁻¹' Ω) →
    deg U hU (fun x : U ↦ x - U.orthogonalProjectionOnto (K x)) (Subtype.val ⁻¹' Ω) =
    deg V hV (fun x : V ↦ x - ⟨U.starProjection (K x), hUV (U.starProjection_apply_mem (K x))⟩)
      (Subtype.val ⁻¹' Ω)
variable {G H R : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [DistribMulAction G H] (D : GalerkinDegreeFamily G H R)
/-- The $n$-th finite-dimensional Galerkin degree `D.deg` on `(S.galerkinMap n K, S.slice n Ω)`. -/
noncomputable def GalerkinDegreeFamily.degAt (S : EquivariantGalerkinScheme G H) (n : ℕ)
    (K : H → H) (Ω : Set H) : R :=
  D.deg (S.subspace n) (S.invariant n) (S.galerkinMap n K) (S.slice n Ω)

theorem GalerkinDegreeFamily.degAt_def (S : EquivariantGalerkinScheme G H) (n : ℕ) (K : H → H)
    (Ω : Set H) :
    D.degAt S n K Ω = D.deg (S.subspace n) (S.invariant n) (S.galerkinMap n K) (S.slice n Ω) :=
  rfl

private lemma degAt_eq_of_le {S S' : EquivariantGalerkinScheme G H}
    (hle : ∀ n, S.subspace n ≤ S'.subspace n) {K : H → H} {Ω : Set H} {n : ℕ}
    (hadm : IsAdmissibleGPair G (S.galerkinMap n K) (S.slice n Ω))
    (hhom : IsAdmissibleGHomotopy G (S.galerkinRefinement S' hle n K) (S'.slice n Ω)) :
    D.degAt S n K Ω = D.degAt S' n K Ω := by
  have h1 : D.degAt S n K Ω = D.deg (S'.subspace n) (S'.invariant n)
      (S.galerkinRefinement S' hle n K 1) (S'.slice n Ω) := by
    have hfun : S.galerkinRefinement S' hle n K 1 = fun x : S'.subspace n ↦
        x - ⟨(S.subspace n).starProjection (K x),
          hle n ((S.subspace n).starProjection_apply_mem (K x))⟩ := by
      ext x; simp [EquivariantGalerkinScheme.proj_def]
    have hadm1 := hhom.admissible_at ⟨zero_le_one, le_rfl⟩
    rw [hfun] at hadm1 ⊢
    exact D.refinement_suspension (S.subspace n) (S'.subspace n)
      (S.invariant n) (S'.invariant n) (hle n) K Ω hadm hadm1
  have h2 := D.homotopy (S'.subspace n) (S'.invariant n) (S.galerkinRefinement S' hle n K)
    (S'.slice n Ω) hhom 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
  rw [EquivariantGalerkinScheme.galerkinRefinement_zero] at h2; exact h1.trans h2

/-- Stabilization: for sufficiently large $n$, `D.degAt S n K Ω` is constant. -/
theorem eventuallyConst_degAt [SMulCommClass G ℝ H] [IsIsometricSMul G H]
    (S : EquivariantGalerkinScheme G H) {K : H → H} {Ω : Set H}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_inv : PaperLib.MulAction.IsInvariantSet G Ω)
    (hK_eq : MulAction.IsEquivariant G K) (hK_cont : ContinuousOn K (closure Ω))
    (hK_comp : HasCompactImageClosure K (frontier Ω)) (hfree : ∀ x ∈ frontier Ω, x - K x ≠ 0) :
    Filter.EventuallyConst (fun n ↦ D.degAt S n K Ω) Filter.atTop := by
  have hev : ∀ᶠ n in Filter.atTop, D.degAt S n K Ω = D.degAt S (n + 1) K Ω := by
    filter_upwards [S.eventually_isAdmissibleGPair_galerkin hΩ_open hΩ_bdd hΩ_inv hK_eq hK_cont
        hK_comp hfree, S.eventually_isAdmissibleGHomotopy_galerkin hΩ_open hΩ_bdd hΩ_inv hK_eq
        hK_cont hK_comp hfree] with n hadm hhom
    exact degAt_eq_of_le D (S' := S.shift) S.monotone hadm hhom
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  have hconst : ∀ m ≥ N, D.degAt S m K Ω = D.degAt S N K Ω := fun m hm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, ← hN (N + k) (Nat.le_add_right N k), ih (Nat.le_add_right N k)]
  have : Nonempty R := ⟨D.degAt S N K Ω⟩
  exact Filter.eventuallyConst_iff_exists_eventuallyEq.mpr
    ⟨D.degAt S N K Ω, Filter.eventually_atTop.mpr ⟨N, hconst⟩⟩

/-- The stabilized Galerkin degree of $x \mapsto x - K(x)$ on $\Omega$. -/
noncomputable def galerkinDegree [Zero R] (S : EquivariantGalerkinScheme G H) (K : H → H)
    (Ω : Set H) : R := by
  classical
  exact if h : ∃ d : R, ∀ᶠ n in Filter.atTop, D.degAt S n K Ω = d then h.choose else 0

theorem galerkinDegree_def [Zero R] (S : EquivariantGalerkinScheme G H) (K : H → H) (Ω : Set H) :
    galerkinDegree D S K Ω =
      @dite R (∃ d : R, ∀ᶠ n in Filter.atTop, D.degAt S n K Ω = d) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- If `D.degAt S n K Ω` eventually equals $d$, then `galerkinDegree D S K Ω = d`. -/
theorem galerkinDegree_eq_of_eventually [Zero R] (S : EquivariantGalerkinScheme G H) {K : H → H}
    {Ω : Set H} {d : R} (h : ∀ᶠ n in Filter.atTop, D.degAt S n K Ω = d) :
    galerkinDegree D S K Ω = d := by
  classical
  have hex : ∃ c : R, ∀ᶠ n in Filter.atTop, D.degAt S n K Ω = c := ⟨d, h⟩
  rw [galerkinDegree]; simp only [hex, ↓reduceDIte]
  obtain ⟨n, hn₁, hn₂⟩ := (hex.choose_spec.and h).exists; exact hn₁.symm.trans hn₂

/-- Under admissibility hypotheses, `D.degAt S n K Ω` eventually equals `galerkinDegree D S K Ω`.
-/
theorem eventually_degAt_eq_galerkinDegree [Zero R] [SMulCommClass G ℝ H] [IsIsometricSMul G H]
    (S : EquivariantGalerkinScheme G H) {K : H → H} {Ω : Set H}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_inv : PaperLib.MulAction.IsInvariantSet G Ω)
    (hK_eq : MulAction.IsEquivariant G K) (hK_cont : ContinuousOn K (closure Ω))
    (hK_comp : HasCompactImageClosure K (frontier Ω)) (hfree : ∀ x ∈ frontier Ω, x - K x ≠ 0) :
    ∀ᶠ n in Filter.atTop, D.degAt S n K Ω = galerkinDegree D S K Ω := by
  obtain ⟨d, hd⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.mp
    (eventuallyConst_degAt D S hΩ_open hΩ_bdd hΩ_inv hK_eq hK_cont hK_comp hfree)
  rwa [galerkinDegree_eq_of_eventually D S hd]

/-- Scheme independence: `galerkinDegree D S K Ω` is independent of the choice of scheme $S$. -/
theorem galerkinDegree_eq_of_schemes [Zero R] [SMulCommClass G ℝ H] [IsIsometricSMul G H]
    (S₁ S₂ : EquivariantGalerkinScheme G H) {K : H → H} {Ω : Set H}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_inv : PaperLib.MulAction.IsInvariantSet G Ω)
    (hK_eq : MulAction.IsEquivariant G K) (hK_cont : ContinuousOn K (closure Ω))
    (hK_comp : HasCompactImageClosure K (frontier Ω)) (hfree : ∀ x ∈ frontier Ω, x - K x ≠ 0) :
    galerkinDegree D S₁ K Ω = galerkinDegree D S₂ K Ω := by
  let S := S₁.sup S₂
  have hev : ∀ᶠ _n : ℕ in Filter.atTop, galerkinDegree D S₁ K Ω = galerkinDegree D S₂ K Ω := by
    filter_upwards [eventually_degAt_eq_galerkinDegree D S₁ hΩ_open hΩ_bdd hΩ_inv hK_eq hK_cont
        hK_comp hfree,
      eventually_degAt_eq_galerkinDegree D S₂ hΩ_open hΩ_bdd hΩ_inv hK_eq hK_cont hK_comp hfree,
      S₁.eventually_isAdmissibleGPair_galerkin hΩ_open hΩ_bdd hΩ_inv hK_eq hK_cont hK_comp hfree,
      S₂.eventually_isAdmissibleGPair_galerkin hΩ_open hΩ_bdd hΩ_inv hK_eq hK_cont hK_comp hfree,
      S₁.eventually_isAdmissibleGHomotopy_refinement S (S₁.le_sup_left S₂) hΩ_open hΩ_bdd hΩ_inv
        hK_eq hK_cont hK_comp hfree,
      S₂.eventually_isAdmissibleGHomotopy_refinement S (S₁.le_sup_right S₂) hΩ_open hΩ_bdd hΩ_inv
        hK_eq hK_cont hK_comp hfree] with n hn₁ hn₂ ha₁ ha₂ hh₁ hh₂
    rw [← hn₁, ← hn₂, degAt_eq_of_le D (S₁.le_sup_left S₂) ha₁ hh₁,
      ← degAt_eq_of_le D (S₁.le_sup_right S₂) ha₂ hh₂]
  exact hev.exists.choose_spec

/-- Homotopy invariance of the Galerkin degree along a compact $G$-equivariant homotopy $K$. -/
theorem galerkinDegree_homotopy [Zero R] [SMulCommClass G ℝ H] [IsIsometricSMul G H]
    (S : EquivariantGalerkinScheme G H) {K : ℝ → H → H} {Ω : Set H}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_inv : PaperLib.MulAction.IsInvariantSet G Ω)
    (hK_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, MulAction.IsEquivariant G (K t))
    (hK_cont : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hK_comp : HasCompactImageClosure (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ frontier Ω))
    (hfree : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, x - K t x ≠ 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    galerkinDegree D S (K t₁) Ω = galerkinDegree D S (K t₂) Ω := by
  have hsc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (K t) (closure Ω) := fun t ht ↦
    hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht, hx⟩
  have hsk : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasCompactImageClosure (K t) (frontier Ω) :=
    fun t ht ↦ hK_comp.of_isClosed_subset isClosed_closure
      (closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨(t, x), ⟨ht, hx⟩, rfl⟩))
  have hev : ∀ᶠ _n : ℕ in Filter.atTop,
      galerkinDegree D S (K t₁) Ω = galerkinDegree D S (K t₂) Ω := by
    filter_upwards [eventually_degAt_eq_galerkinDegree D S hΩ_open hΩ_bdd hΩ_inv (hK_eq t₁ ht₁)
        (hsc t₁ ht₁) (hsk t₁ ht₁) (hfree t₁ ht₁),
      eventually_degAt_eq_galerkinDegree D S hΩ_open hΩ_bdd hΩ_inv (hK_eq t₂ ht₂)
        (hsc t₂ ht₂) (hsk t₂ ht₂) (hfree t₂ ht₂),
      S.eventually_isAdmissibleGHomotopy_galerkin_param hΩ_open hΩ_bdd hΩ_inv hK_eq hK_cont
        hK_comp hfree] with n hn₁ hn₂ hh
    rw [← hn₁, ← hn₂]
    exact D.homotopy (S.subspace n) (S.invariant n)
      (fun t x ↦ S.galerkinMap n (K t) x) (S.slice n Ω) hh t₁ ht₁ t₂ ht₂
  exact hev.exists.choose_spec

/-- Sequential-compactness fixed-point existence lemma: if a closed set $C \subseteq H$ contains
zeros of `S.galerkinMap n K` inside `S.slice n Ω` for arbitrarily large $n$, then $K$ has a fixed
point in $\Omega \cap C$. -/
theorem exists_fixedPoint_of_frequently_galerkin_zero (S : EquivariantGalerkinScheme G H)
    {K : H → H} {Ω C : Set H} (hΩ_open : IsOpen Ω) (hC_closed : IsClosed C)
    (hK_cont : ContinuousOn K (closure Ω)) (hK_comp : HasCompactImageClosure K (closure Ω))
    (hfree : ∀ x ∈ frontier Ω, x - K x ≠ 0)
    (hfreq : ∃ᶠ n in Filter.atTop, ∃ x ∈ S.slice n Ω, (x : H) ∈ C ∧ S.galerkinMap n K x = 0) :
    ∃ x ∈ Ω ∩ C, K x = x := by
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose x hxΩ hxC hzero using hφ
  obtain ⟨x₀, _, ψ, hψ_mono, hψ_lim⟩ := hK_comp.tendsto_subseq
    fun k ↦ subset_closure ⟨(x k : H), subset_closure (hxΩ k), rfl⟩
  have hx_lim : Filter.Tendsto (fun k ↦ (x (ψ k) : H)) Filter.atTop (𝓝 x₀) :=
    (S.tendsto_proj_of_tendsto (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop) hψ_lim).congr
      fun k ↦ (sub_eq_zero.mp (congr_arg Subtype.val (hzero (ψ k)))).symm
  have hx₀_cl : x₀ ∈ closure Ω := isClosed_closure.mem_of_tendsto hx_lim
    (Filter.Eventually.of_forall fun k ↦ subset_closure (hxΩ (ψ k)))
  have hKx₀ : Filter.Tendsto (fun k ↦ K (x (ψ k) : H)) Filter.atTop (𝓝 (K x₀)) :=
    (hK_cont x₀ hx₀_cl).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hx_lim (Filter.Eventually.of_forall fun k ↦ subset_closure (hxΩ (ψ k))))
  have hfix : K x₀ = x₀ := tendsto_nhds_unique hKx₀ hψ_lim
  refine ⟨x₀, ⟨?_, hC_closed.mem_of_tendsto hx_lim (Filter.Eventually.of_forall fun k ↦ hxC (ψ k))⟩,
    hfix⟩
  by_contra hnotΩ
  exact hfree x₀ ⟨hx₀_cl, hΩ_open.interior_eq.symm ▸ hnotΩ⟩ (sub_eq_zero.mpr hfix.symm)

/-- Additivity of the Galerkin degree on disjoint open $G$-invariant subsets
$\Omega_1, \Omega_2 \subseteq \Omega$ covering all fixed points of $K$ in $\Omega$. -/
theorem galerkinDegree_additivity [AddCommMonoid R] [SMulCommClass G ℝ H] [IsIsometricSMul G H]
    (hadd : ∀ (U : Submodule ℝ H) [FiniteDimensional ℝ U]
      (hinv : ∀ (g : G) (x : H), x ∈ U → g • x ∈ U) (f : U → U) (A A₁ A₂ : Set U),
      Disjoint A₁ A₂ → A₁ ⊆ A → A₂ ⊆ A → ({x : U | x ∈ A ∧ f x = 0} ⊆ A₁ ∪ A₂) →
      D.deg U hinv f A = D.deg U hinv f A₁ + D.deg U hinv f A₂)
    (S : EquivariantGalerkinScheme G H) {K : H → H} {Ω Ω₁ Ω₂ : Set H}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_inv : PaperLib.MulAction.IsInvariantSet G Ω)
    (hΩ₁_open : IsOpen Ω₁) (hΩ₁_inv : PaperLib.MulAction.IsInvariantSet G Ω₁)
    (hΩ₂_open : IsOpen Ω₂) (hΩ₂_inv : PaperLib.MulAction.IsInvariantSet G Ω₂)
    (hdisj : Disjoint Ω₁ Ω₂) (hsub₁ : Ω₁ ⊆ Ω) (hsub₂ : Ω₂ ⊆ Ω)
    (hK_eq : MulAction.IsEquivariant G K) (hK_cont : ContinuousOn K (closure Ω))
    (hK_comp : HasCompactImageClosure K (closure Ω)) (hfree : ∀ x ∈ frontier Ω, x - K x ≠ 0)
    (hcov : ∀ x ∈ Ω, x - K x = 0 → x ∈ Ω₁ ∪ Ω₂) :
    galerkinDegree D S K Ω = galerkinDegree D S K Ω₁ + galerkinDegree D S K Ω₂ := by
  have hfree₁ := ne_zero_frontier_of_disjoint_cov hΩ_open hΩ₁_open hΩ₂_open hdisj hsub₁ hfree hcov
  have hfree₂ := ne_zero_frontier_of_disjoint_cov hΩ_open hΩ₂_open hΩ₁_open hdisj.symm hsub₂ hfree
    (fun x hx h0 ↦ (hcov x hx h0).symm)
  have hev_cov : ∀ᶠ n in Filter.atTop,
      {x : S.subspace n | x ∈ S.slice n Ω ∧ S.galerkinMap n K x = 0} ⊆
        S.slice n Ω₁ ∪ S.slice n Ω₂ := by
    by_contra hnot; rw [Filter.not_eventually] at hnot
    rcases exists_fixedPoint_of_frequently_galerkin_zero S hΩ_open
        (hΩ₁_open.union hΩ₂_open).isClosed_compl hK_cont hK_comp hfree (hnot.mono fun n hn ↦ by
          rw [Set.not_subset] at hn; rcases hn with ⟨x, ⟨hxΩ, h0⟩, hnot12⟩
          exact ⟨x, hxΩ, hnot12, h0⟩) with ⟨x₀, ⟨hx₀Ω, hx₀c⟩, hfix⟩
    exact hx₀c (hcov x₀ hx₀Ω (sub_eq_zero.mpr hfix.symm))
  have hev : ∀ᶠ _n : ℕ in Filter.atTop,
      galerkinDegree D S K Ω = galerkinDegree D S K Ω₁ + galerkinDegree D S K Ω₂ := by
    filter_upwards [eventually_degAt_eq_galerkinDegree D S hΩ_open hΩ_bdd hΩ_inv hK_eq hK_cont
        (hK_comp.mono frontier_subset_closure) hfree,
      eventually_degAt_eq_galerkinDegree D S hΩ₁_open (hΩ_bdd.subset hsub₁) hΩ₁_inv hK_eq
        (hK_cont.mono (closure_mono hsub₁))
        (hK_comp.mono (frontier_subset_closure.trans (closure_mono hsub₁))) hfree₁,
      eventually_degAt_eq_galerkinDegree D S hΩ₂_open (hΩ_bdd.subset hsub₂) hΩ₂_inv hK_eq
        (hK_cont.mono (closure_mono hsub₂))
        (hK_comp.mono (frontier_subset_closure.trans (closure_mono hsub₂))) hfree₂,
      hev_cov] with n hn hn₁ hn₂ hc
    rw [← hn, ← hn₁, ← hn₂]
    exact hadd (S.subspace n) (S.invariant n) (S.galerkinMap n K) (S.slice n Ω) (S.slice n Ω₁)
      (S.slice n Ω₂) (hdisj.preimage Subtype.val) (Set.preimage_mono hsub₁)
      (Set.preimage_mono hsub₂) hc
  exact hev.exists.choose_spec

/-- Equivariant $H_0$-fixed-point existence property for the Galerkin degree. -/
theorem exists_fixedPoint_fixedPointsSet_of_galerkinDegree [Zero R] [SMulCommClass G ℝ H]
    [IsIsometricSMul G H] (H₀ : Subgroup G) (P : R → Prop)
    (hex : ∀ (U : Submodule ℝ H) [FiniteDimensional ℝ U]
      (hinv : ∀ (g : G) (x : H), x ∈ U → g • x ∈ U) (f : U → U) (A : Set U),
      P (D.deg U hinv f A) → ∃ x ∈ A, (x : H) ∈ MulAction.fixedPointsSet H₀ H ∧ f x = 0)
    (S : EquivariantGalerkinScheme G H) {K : H → H} {Ω : Set H}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_inv : PaperLib.MulAction.IsInvariantSet G Ω)
    (hK_eq : MulAction.IsEquivariant G K) (hK_cont : ContinuousOn K (closure Ω))
    (hK_comp : HasCompactImageClosure K (closure Ω)) (hfree : ∀ x ∈ frontier Ω, x - K x ≠ 0)
    (hdeg : P (galerkinDegree D S K Ω)) :
    ∃ x ∈ Ω ∩ MulAction.fixedPointsSet H₀ H, K x = x := by
  have hclosed : IsClosed (MulAction.fixedPointsSet H₀ H) := by
    rw [show MulAction.fixedPointsSet H₀ H = ⋂ g : H₀, {x : H | (g : G) • x = x} by
      ext x; simp [MulAction.mem_fixedPointsSet_iff]]
    exact isClosed_iInter fun g ↦ isClosed_eq (continuous_const_smul (g : G)) continuous_id
  refine exists_fixedPoint_of_frequently_galerkin_zero S hΩ_open hclosed hK_cont hK_comp hfree
    ((eventually_degAt_eq_galerkinDegree D S hΩ_open hΩ_bdd hΩ_inv hK_eq hK_cont
      (hK_comp.mono frontier_subset_closure) hfree).mono fun n hn ↦
        hex (S.subspace n) (S.invariant n) (S.galerkinMap n K) (S.slice n Ω)
          (by rwa [← D.degAt_def, hn])).frequently

/-- Existence property for the Galerkin degree: if `galerkinDegree D S K Ω ≠ 0` and $D$ satisfies
finite-dimensional zero existence, then $K$ has a fixed point $x \in \Omega$. -/
theorem exists_fixedPoint_of_galerkinDegree_ne_zero [Zero R] [SMulCommClass G ℝ H]
    [IsIsometricSMul G H]
    (hex : ∀ (U : Submodule ℝ H) [FiniteDimensional ℝ U]
      (hinv : ∀ (g : G) (x : H), x ∈ U → g • x ∈ U) (f : U → U) (A : Set U),
      D.deg U hinv f A ≠ 0 → ∃ x ∈ A, f x = 0)
    (S : EquivariantGalerkinScheme G H) {K : H → H} {Ω : Set H}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_inv : PaperLib.MulAction.IsInvariantSet G Ω)
    (hK_eq : MulAction.IsEquivariant G K) (hK_cont : ContinuousOn K (closure Ω))
    (hK_comp : HasCompactImageClosure K (closure Ω)) (hfree : ∀ x ∈ frontier Ω, x - K x ≠ 0)
    (hdeg : galerkinDegree D S K Ω ≠ 0) : ∃ x ∈ Ω, K x = x := by
  rcases exists_fixedPoint_fixedPointsSet_of_galerkinDegree D (⊥ : Subgroup G) (· ≠ 0)
      (fun U _ hinv f A h ↦ (hex U hinv f A h).imp fun x ⟨hx, h0⟩ ↦
        ⟨hx, MulAction.mem_fixedPointsSet_iff.mpr fun g hg ↦ by
          rw [Subgroup.mem_bot.mp hg, one_smul], h0⟩)
      S hΩ_open hΩ_bdd hΩ_inv hK_eq hK_cont hK_comp hfree hdeg with ⟨x, ⟨hx, _⟩, hfix⟩
  exact ⟨x, hx, hfix⟩
end GalerkinDegreeStabilization

section NonVacuityWitnesses
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
private lemma isIsometricSMul_unitsInt (E : Type*) [NormedAddCommGroup E] :
    IsIsometricSMul ℤˣ E := ⟨fun g x y ↦ by
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp
  · simp [Units.smul_def, edist_neg_neg]⟩

private lemma unitsInt_smul_mem_submodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : Submodule ℝ E) (g : ℤˣ) (x : E) (hx : x ∈ U) : g • x ∈ U := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · simpa using hx
  · simpa [Units.smul_def] using U.neg_mem hx

/-- Concrete strictly nested $\mathbb{Z}^\times$-equivariant Galerkin scheme on $\mathbb{R}^2$
with $\mathscr{H}_0 = \mathrm{span}\{e_0\}$ and $\mathscr{H}_{n+1} = \mathbb{R}^2$. -/
noncomputable def unitsIntFin2GalerkinScheme : EquivariantGalerkinScheme ℤˣ E₂ where
  subspace
    | 0 => Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    | _ + 1 => ⊤
  finiteDimensional n := by cases n <;> infer_instance
  invariant n g x hx := by cases n <;> exact unitsInt_smul_mem_submodule _ g x hx
  monotone n := by cases n <;> exact le_top
  tendsto_proj x := tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (Submodule.starProjection_eq_self_iff.mpr trivial).symm⟩)

/-- The initial subspace of `unitsIntFin2GalerkinScheme` is strictly smaller than the next. -/
theorem unitsIntFin2GalerkinScheme_subspace_strict_lt :
    unitsIntFin2GalerkinScheme.subspace 0 < unitsIntFin2GalerkinScheme.subspace 1 := by
  refine lt_of_le_of_ne (unitsIntFin2GalerkinScheme.monotone 0) fun h ↦ ?_
  have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ unitsIntFin2GalerkinScheme.subspace 0 :=
    h ▸ (trivial : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
      unitsIntFin2GalerkinScheme.subspace 1)
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  simpa [EuclideanSpace.single] using congr_arg (fun v : E₂ ↦ v 1) hc

/-- Positive witness: for $K = 0$ on the unit ball of $\mathbb{R}^2$, the Galerkin maps of
`unitsIntFin2GalerkinScheme` are eventually $\mathbb{Z}^\times$-admissible. -/
theorem eventually_isAdmissibleGPair_unitsIntFin2_zero :
    ∀ᶠ n in Filter.atTop,
      IsAdmissibleGPair ℤˣ (unitsIntFin2GalerkinScheme.galerkinMap n (fun _ ↦ 0))
        (unitsIntFin2GalerkinScheme.slice n (Metric.ball (0 : E₂) 1)) := by
  have : IsIsometricSMul ℤˣ E₂ := isIsometricSMul_unitsInt E₂
  refine unitsIntFin2GalerkinScheme.eventually_isAdmissibleGPair_galerkin
    Metric.isOpen_ball Metric.isBounded_ball ?_ (fun _ _ ↦ by simp) continuousOn_const ?_ ?_
  · rw [PaperLib.MulAction.isInvariantSet_iff]; intro g x hx
    simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
    rwa [norm_smul_eq_of_isIsometricSMul g x]
  · change IsCompact (closure ((fun _ : E₂ ↦ (0 : E₂)) '' frontier (Metric.ball 0 1)))
    exact (isCompact_singleton (x := (0 : E₂))).of_isClosed_subset
      isClosed_closure (closure_minimal (by rintro _ ⟨_, _, rfl⟩; rfl) isClosed_singleton)
  · intro x hx h0; rw [sub_zero] at h0
    exact hx.2 (by rw [Metric.isOpen_ball.interior_eq, h0]; exact Metric.mem_ball_self zero_lt_one)

/-- Negative witness: for $K = \mathrm{id}$ on the unit ball of $\mathbb{R}^2$, the Galerkin maps
of `unitsIntFin2GalerkinScheme` are not eventually $\mathbb{Z}^\times$-admissible. -/
theorem not_eventually_isAdmissibleGPair_unitsIntFin2_id :
    ¬ ∀ᶠ n in Filter.atTop,
      IsAdmissibleGPair ℤˣ (unitsIntFin2GalerkinScheme.galerkinMap n id)
        (unitsIntFin2GalerkinScheme.slice n (Metric.ball (0 : E₂) 1)) := by
  intro hev; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hadm := hN (N + 1) (Nat.le_succ N)
  have : Nontrivial (unitsIntFin2GalerkinScheme.subspace (N + 1)) :=
    ⟨⟨⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), trivial⟩, 0, fun h ↦ by
      simpa [EuclideanSpace.single] using
        congr_arg (fun v : unitsIntFin2GalerkinScheme.subspace (N + 1) ↦ v.1 0) h⟩⟩
  have hmap : unitsIntFin2GalerkinScheme.galerkinMap (N + 1) id = fun _ ↦ 0 := by
    ext x; simp [unitsIntFin2GalerkinScheme.proj_eq_self_of_mem (N + 1) trivial]
  have hdom : unitsIntFin2GalerkinScheme.slice (N + 1) (Metric.ball (0 : E₂) 1) =
      Metric.ball 0 1 := by ext x; simp [Metric.mem_ball, dist_zero_right]
  rw [hmap, hdom] at hadm; exact not_isAdmissibleGPair_const_ball hadm

private lemma fixedPointsSet_top_unitsInt_subspace {U : Submodule ℝ E₂}
    (hinv : ∀ (g : ℤˣ) (x : E₂), x ∈ U → g • x ∈ U) :
    ∀ v ∈ @MulAction.fixedPointsSet ℤˣ _ (⊤ : Subgroup ℤˣ) U
      (subspaceDistribMulAction hinv).toMulAction, v = 0 := by
  intro v hv
  have h1 := (@MulAction.mem_fixedPointsSet_iff ℤˣ _ (⊤ : Subgroup ℤˣ) U
    (subspaceDistribMulAction hinv).toMulAction v).mp hv (-1 : ℤˣ) trivial
  have hval : -(v : E₂) = (v : E₂) := by
    simpa only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul,
      NegMemClass.coe_neg] using congr_arg Subtype.val h1
  apply Subtype.ext
  have h2 : (2 : ℝ) • (v : E₂) = 0 := by rw [two_smul]; nth_rw 2 [← hval]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma mark_invZero_subspace_eq {U : Submodule ℝ E₂}
    (hU : ∀ (g : ℤˣ) (x : E₂), x ∈ U → g • x ∈ U) {f : U → U} {D : Set U}
    (hf0 : f 0 = 0) (oL : OrbitType ℤˣ) :
    BurnsideRing.mark oL (@invariantZeroDegree ℤˣ _ _ U _
      (subspaceDistribMulAction hU).toMulAction f D) = by
      classical exact if (0 : U) ∈ D then 1 else 0 := by
  classical
  by_cases h0 : (0 : U) ∈ D
  · simp only [h0, ↓reduceIte]
    exact @mark_invariantZeroDegree_of_mem ℤˣ _ _ U _ (subspaceDistribMulAction hU).toMulAction oL
      f D ((@zero_mem_invariantZeroSet_iff ℤˣ _ U _
        (subspaceDistribMulAction hU) f D).mpr ⟨h0, hf0⟩)
  · simp only [h0, ↓reduceIte]
    exact @mark_invariantZeroDegree_of_notMem ℤˣ _ _ U _ (subspaceDistribMulAction hU).toMulAction
      oL f D (fun h ↦ h0 ((@zero_mem_invariantZeroSet_iff ℤˣ _ U _
        (subspaceDistribMulAction hU) f D).mp h).1)

/-- Concrete `GalerkinDegreeFamily` on $\mathbb{R}^2$ with $\mathbb{Z}^\times$ reflection action
and values in $A(\mathbb{Z}^\times)$, realized by `invariantZeroDegree ℤˣ`. -/
noncomputable def invariantZeroGalerkinDegreeFamily :
    GalerkinDegreeFamily ℤˣ E₂ (BurnsideRing ℤˣ) where
  deg U _ hinv f D :=
    @invariantZeroDegree ℤˣ _ _ U _ (subspaceDistribMulAction hinv).toMulAction f D
  homotopy U _ hinv h D hhom t₁ ht₁ t₂ ht₂ := by
    exact (@invariantZeroEquivariantDegreeTheory ℤˣ _ _ U _ _ (subspaceDistribMulAction hinv)
      (fixedPointsSet_top_unitsInt_subspace hinv)).homotopy h D hhom t₁ ht₁ t₂ ht₂
  refinement_suspension U V _ _ hU hV hUV K Ω hUadm _ := by
    have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
    have : U.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace U
    have hU0 : (0 : U) - U.orthogonalProjectionOnto (K (0 : E₂)) = 0 := by
      refine fixedPointsSet_top_unitsInt_subspace hU _ ?_
      rw [@MulAction.mem_fixedPointsSet_iff ℤˣ _ (⊤ : Subgroup ℤˣ) U
        (subspaceDistribMulAction hU).toMulAction]
      intro g _
      have h := (@MulAction.isEquivariant_iff ℤˣ U U (subspaceDistribMulAction hU).toSMul
        (subspaceDistribMulAction hU).toSMul _).mp hUadm.isEquivariant g (0 : U)
      simpa only [(subspaceDistribMulAction hU).smul_zero, ZeroMemClass.coe_zero] using h.symm
    have hV0 : (0 : V) - ⟨U.starProjection (K (0 : E₂)),
        hUV (U.starProjection_apply_mem _)⟩ = 0 :=
      Subtype.ext (by simpa using congr_arg Subtype.val hU0)
    refine BurnsideRing.mark_injective fun oL ↦ ?_
    rw [mark_invZero_subspace_eq hU hU0 oL, mark_invZero_subspace_eq hV hV0 oL]; rfl

/-- Evaluating `galerkinDegree` for `invariantZeroGalerkinDegreeFamily` and
`unitsIntFin2GalerkinScheme` on the unit ball with $K = 0$ yields $1 \in A(\mathbb{Z}^\times)$. -/
theorem galerkinDegree_invariantZero_ball_zero :
    galerkinDegree invariantZeroGalerkinDegreeFamily unitsIntFin2GalerkinScheme
      (fun _ ↦ 0) (Metric.ball (0 : E₂) 1) = 1 := by
  refine galerkinDegree_eq_of_eventually _ _ (Filter.Eventually.of_forall fun n ↦ ?_)
  refine BurnsideRing.mark_injective fun oL ↦ ?_
  rw [BurnsideRing.mark_one, GalerkinDegreeFamily.degAt_def]
  dsimp only [invariantZeroGalerkinDegreeFamily]
  rw [mark_invZero_subspace_eq (unitsIntFin2GalerkinScheme.invariant n) (by simp) oL]
  have h0 : (0 : unitsIntFin2GalerkinScheme.subspace n) ∈
      unitsIntFin2GalerkinScheme.slice n (Metric.ball (0 : E₂) 1) := by
    simp [Metric.mem_ball_self zero_lt_one]
  simp only [h0, ↓reduceIte]
end NonVacuityWitnesses

end Dynamics
