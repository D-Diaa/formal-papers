module

public import PaperLib.Topology.MetricSpace.EuclideanDistortion.OrbitDistortion
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Group
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Tangent

/-!
# Isotropy Local-to-Global Distortion Inequality on Riemannian Manifolds

This module develops wandering isometric group actions on metric spaces and Riemannian manifolds,
constructs the Riemannian isotropy representation on tangent spaces, and proves the local-to-global
Euclidean distortion bound under standard Lean axioms:

1. **Wandering group actions** (`MulAction.IsWandering`,
   `MulAction.isClosed_orbit_of_isWandering`, `MulAction.finite_stabilizer_of_isWandering`,
   `MulAction.exists_pos_dist_le_of_notMem_stabilizer_of_isWandering`): every orbit of a wandering
   action on a $T_1$ space is closed, every point stabilizer is finite, and non-stabilizing
   elements move any point by at least a positive uniform gap.
2. **Riemannian isotropy representation and exponential equivariance**
   (`TauCeti.RiemannianIsometry.isotropyLinearIsometryEquiv`, `Metric.isotropyHom`,
   `Metric.riemannianExp_isotropyHom`): an isometry fixing $p \in M$ acts linearly and
   isometrically on $T_p M$ via its differential and intertwines $\exp_p$.
3. **Local-to-global isotropy distortion bound**
   (`Metric.hilbertDistortion_tangentSpace_stabilizer_le`,
   `Metric.hilbertDistortion_tangentSpace_stabilizer_le_ofRiemannianMetric`): for a wandering
   action of $G$ by Riemannian isometries on a Riemannian manifold $M$,
   $c_2(T_p M / G_p) \le c_2(M / G)$ for every $p \in M$.
4. **Orthogonal-complement reduction for finite orthogonal groups**
   (`Metric.hilbertDistortion_orthogonalComplement_stabilizer_eq`,
   `Metric.hilbertDistortion_orthogonalComplement_stabilizer_le`): for a finite subgroup
   $G \le \mathrm{O}(W)$ of a finite-dimensional real inner product space $W$ and any subspace
   $V \le W$ with pointwise stabilizer $G_V$, $c_2(V^\perp / G_V) = c_2(W / G_V) \le c_2(W / G)$.
5. **Concrete positive and negative witnesses** (`MulAction.isWandering_int_real`,
   `MulAction.not_isWandering_multiplicative_real`,
   `Metric.isotropy_euclidean_reflection_witness`).
-/

public section

open Bundle Filter Function Manifold Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold MulAction NNReal Topology

universe u v

/-! ### Wandering Group Actions -/

namespace MulAction

section Wandering

/-- A group action `G ↷ X` on a topological space is **wandering** if every point `p : X` admits
an open neighborhood `U` such that `{g : G | (g • ·) '' U ∩ U ≠ ∅}` is finite. -/
@[expose]
def IsWandering (G : Type*) (X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] : Prop :=
  ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ Set.Finite {g : G | (fun x ↦ g • x) '' U ∩ U ≠ ∅}

/-- Definitional unfolding of `MulAction.IsWandering`. -/
theorem isWandering_def {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] :
    IsWandering G X =
      ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
        Set.Finite {g : G | (fun x ↦ g • x) '' U ∩ U ≠ ∅} :=
  rfl

/-- Characterization of `MulAction.IsWandering`. -/
@[simp]
theorem isWandering_iff {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] :
    IsWandering G X ↔
      ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
        Set.Finite {g : G | (fun x ↦ g • x) '' U ∩ U ≠ ∅} :=
  Iff.rfl

/-- Every finite group action on a topological space is wandering. -/
theorem isWandering_of_finite {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [Finite G] : IsWandering G X := fun _ ↦
  ⟨Set.univ, isOpen_univ, Set.mem_univ _, Set.toFinite _⟩

/-- Every orbit of a wandering action on a $T_1$ space is closed. -/
theorem isClosed_orbit_of_isWandering {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [T1Space X] (hw : IsWandering G X) (x : X) :
    IsClosed (orbit G x) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  obtain ⟨U, hUopen, hyU, hfin⟩ := hw y
  have hne : (U ∩ orbit G x).Nonempty :=
    _root_.mem_closure_iff.mp hy U hUopen hyU
  obtain ⟨z, hzU, g₀, rfl⟩ := hne
  let S : Set G := {h : G | (fun w ↦ h • w) '' U ∩ U ≠ ∅}
  have hsub : U ∩ orbit G x ⊆ (fun h : G ↦ h • (g₀ • x)) '' S := by
    intro w ⟨hwU, g, hgx⟩
    refine ⟨g * g₀⁻¹, ?_, ?_⟩
    · refine Set.nonempty_iff_ne_empty.mp ⟨w, ?_, hwU⟩
      refine ⟨g₀ • x, hzU, ?_⟩
      change (g * g₀⁻¹) • (g₀ • x) = w
      rw [mul_smul, inv_smul_smul]
      exact hgx
    · change (g * g₀⁻¹) • (g₀ • x) = w
      rw [mul_smul, inv_smul_smul]
      exact hgx
  have hUorb_fin : (U ∩ orbit G x).Finite :=
    (hfin.image (fun h : G ↦ h • (g₀ • x))).subset hsub
  have hy_cl : y ∈ closure (U ∩ orbit G x) := by
    rw [_root_.mem_closure_iff]
    intro W hW hyW
    obtain ⟨w, hwWU, hwo⟩ := _root_.mem_closure_iff.mp hy (W ∩ U) (hW.inter hUopen) ⟨hyW, hyU⟩
    exact ⟨w, hwWU.1, hwWU.2, hwo⟩
  rw [hUorb_fin.isClosed.closure_eq] at hy_cl
  exact hy_cl.2

/-- Every point stabilizer of a wandering action is finite as a subset of `G`. -/
theorem set_finite_stabilizer_of_isWandering {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] (hw : IsWandering G X) (p : X) :
    (stabilizer G p : Set G).Finite := by
  obtain ⟨U, _, hpU, hfin⟩ := hw p
  refine hfin.subset fun g hg ↦ ?_
  refine Set.nonempty_iff_ne_empty.mp ⟨p, ?_, hpU⟩
  exact ⟨p, hpU, mem_stabilizer_iff.mp hg⟩

/-- Every point stabilizer of a wandering action is a `Finite` type. -/
theorem finite_stabilizer_of_isWandering {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] (hw : IsWandering G X) (p : X) :
    Finite (stabilizer G p) :=
  (set_finite_stabilizer_of_isWandering hw p).to_subtype

end Wandering

/-- For a wandering action on a metric space, every group element outside the stabilizer of `p`
moves `p` by at least a uniform positive distance `δ > 0`. -/
theorem exists_pos_dist_le_of_notMem_stabilizer_of_isWandering {G X : Type*} [Group G]
    [MetricSpace X] [MulAction G X] (hw : IsWandering G X) (p : X) :
    ∃ δ > 0, ∀ g : G, g ∉ stabilizer G p → δ ≤ dist p (g • p) := by
  obtain ⟨U, hUopen, hpU, hfin⟩ := hw p
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen p hpU
  let S : Set G := {g : G | (fun x ↦ g • x) '' U ∩ U ≠ ∅}
  let S' : Set G := S \ (stabilizer G p : Set G)
  have hS'_fin : S'.Finite := hfin.sdiff
  by_cases hS' : S'.Nonempty
  · let F := hS'_fin.toFinset
    have hF : F.Nonempty := by simpa [F] using hS'
    obtain ⟨g₀, hg₀, hmin⟩ := F.exists_min_image (fun g : G ↦ dist p (g • p)) hF
    have hg₀_not : g₀ ∉ stabilizer G p := (hS'_fin.mem_toFinset.mp hg₀).2
    have hpos_g₀ : 0 < dist p (g₀ • p) :=
      dist_pos.mpr fun h ↦ hg₀_not (mem_stabilizer_iff.mpr h.symm)
    refine ⟨min ε (dist p (g₀ • p)), lt_min hε hpos_g₀, fun g hg ↦ ?_⟩
    by_cases hgS : g ∈ S
    · have hgF : g ∈ F := hS'_fin.mem_toFinset.mpr ⟨hgS, hg⟩
      exact (min_le_right _ _).trans (hmin g hgF)
    · have hnotU : g • p ∉ U := fun hgpU ↦
        hgS (Set.nonempty_iff_ne_empty.mp ⟨g • p, ⟨p, hpU, rfl⟩, hgpU⟩)
      have hnotball : g • p ∉ Metric.ball p ε := fun h ↦ hnotU (hball h)
      rw [Metric.mem_ball, dist_comm, not_lt] at hnotball
      exact (min_le_left _ _).trans hnotball
  · rw [Set.not_nonempty_iff_eq_empty] at hS'
    refine ⟨ε, hε, fun g hg ↦ ?_⟩
    have hgS : g ∉ S := fun hgS ↦ by
      have hmem : g ∈ S' := ⟨hgS, hg⟩
      rw [hS'] at hmem
      exact hmem
    have hnotU : g • p ∉ U := fun hgpU ↦
      hgS (Set.nonempty_iff_ne_empty.mp ⟨g • p, ⟨p, hpU, rfl⟩, hgpU⟩)
    have hnotball : g • p ∉ Metric.ball p ε := fun h ↦ hnotU (hball h)
    rw [Metric.mem_ball, dist_comm, not_lt] at hnotball
    exact hnotball

end MulAction

/-! ### Riemannian Isotropy Representation -/

namespace TauCeti.RiemannianIsometry

section Isotropy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private noncomputable def transportTangentSpace {p q : M} (h : q = p) :
    TangentSpace I q ≃ₗᵢ[ℝ] TangentSpace I p :=
  h ▸ LinearIsometryEquiv.refl ℝ (TangentSpace I q)

private theorem transportTangentSpace_apply {p q : M} (h : q = p) (v : TangentSpace I q) :
    transportTangentSpace (I := I) h v = h ▸ v := by
  subst h
  rfl

/-- The linear isometric automorphism on `TangentSpace I p` induced by a smooth Riemannian
self-isometry `Φ : TauCeti.Isom I M` fixing `p`. -/
noncomputable def isotropyLinearIsometryEquiv (Φ : TauCeti.Isom I M) {p : M} (hp : Φ p = p) :
    TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace I p :=
  (Φ.mfderivToLinearIsometryEquiv p).trans (transportTangentSpace hp)

private theorem isotropyLinearIsometryEquiv_heq (Φ : TauCeti.Isom I M) {p : M} (hp : Φ p = p)
    (v : TangentSpace I p) :
    HEq (Φ.isotropyLinearIsometryEquiv hp v) (mfderiv I I Φ p v) := by
  have h1 : Φ.isotropyLinearIsometryEquiv hp v =
      transportTangentSpace hp (Φ.mfderivToLinearIsometryEquiv p v) := rfl
  rw [h1, mfderivToLinearIsometryEquiv_apply, transportTangentSpace_apply]
  exact eqRec_heq hp (mfderiv I I Φ p v)

@[simp]
theorem isotropyLinearIsometryEquiv_one (p : M) :
    (1 : TauCeti.Isom I M).isotropyLinearIsometryEquiv (one_apply p) = 1 := by
  ext v
  refine eq_of_heq
    ((isotropyLinearIsometryEquiv_heq (1 : TauCeti.Isom I M) (one_apply p) v).trans ?_)
  have hid : (⇑(1 : TauCeti.Isom I M) : M → M) = id := coe_one
  have hcongr : HEq (mfderiv I I (1 : TauCeti.Isom I M) p v) (mfderiv I I (id : M → M) p v) := by
    rw [hid]
  refine hcongr.trans ?_
  rw [mfderiv_id]
  exact HEq.refl v

theorem isotropyLinearIsometryEquiv_mul (Φ Ψ : TauCeti.Isom I M) {p : M}
    (hΦ : Φ p = p) (hΨ : Ψ p = p) :
    (Φ * Ψ).isotropyLinearIsometryEquiv (show (Φ * Ψ) p = p by rw [mul_apply, hΨ, hΦ]) =
      Φ.isotropyLinearIsometryEquiv hΦ * Ψ.isotropyLinearIsometryEquiv hΨ := by
  ext v
  change ((Φ * Ψ).isotropyLinearIsometryEquiv _) v =
    (Φ.isotropyLinearIsometryEquiv hΦ) ((Ψ.isotropyLinearIsometryEquiv hΨ) v)
  refine eq_of_heq ((isotropyLinearIsometryEquiv_heq (Φ * Ψ) _ v).trans ?_)
  refine HEq.trans ?_ (isotropyLinearIsometryEquiv_heq Φ hΦ _).symm
  have h1 : mfderiv I I (Φ * Ψ) p v = mfderiv I I Φ (Ψ p) (mfderiv I I Ψ p v) := by
    rw [coe_mul]
    exact DFunLike.congr_fun
      (mfderiv_comp p (Φ.mdifferentiableAt (Ψ p)) (Ψ.mdifferentiableAt p)) v
  refine (heq_of_eq h1).trans ?_
  have hw : HEq (mfderiv I I Ψ p v) (Ψ.isotropyLinearIsometryEquiv hΨ v) :=
    (isotropyLinearIsometryEquiv_heq Ψ hΨ v).symm
  congr 2

/-- Equivariance of the Riemannian exponential map under a smooth isometry fixing `p`. -/
theorem riemannianExp_isotropyLinearIsometryEquiv [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space M] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (Φ : TauCeti.Isom I M) {p : M} (hp : Φ p = p) (v : TangentSpace I p) :
    TauCeti.Manifold.riemannianExp I M p (Φ.isotropyLinearIsometryEquiv hp v) =
      Φ (TauCeti.Manifold.riemannianExp I M p v) := by
  have hv : HEq (Φ.isotropyLinearIsometryEquiv hp v) (mfderiv I I Φ p v) :=
    isotropyLinearIsometryEquiv_heq Φ hp v
  have h := Φ.riemannianExp_mfderiv p v
  refine Eq.trans ?_ h
  congr 1
  exact hp.symm

end Isotropy

end TauCeti.RiemannianIsometry

/-! ### Local-to-Global Isotropy Distortion Theorem -/

namespace Metric

section IsotropyRepresentation

/-- Wrapper for the stabilizer subgroup of `p` under a group homomorphism
`ρ : G →* TauCeti.Isom I M`, endowed with its canonical linear isometric action on
`TangentSpace I p`. -/
@[expose]
def IsotropySubgroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {G : Type*} [Group G] (ρ : G →* TauCeti.Isom I M) (p : M) : Type _ :=
  {g : G // (ρ g) p = p}

instance instGroupIsotropySubgroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {G : Type*} [Group G] (ρ : G →* TauCeti.Isom I M) (p : M) :
    Group (IsotropySubgroup ρ p) where
  one := ⟨1, by rw [ρ.map_one, TauCeti.RiemannianIsometry.one_apply]⟩
  mul g₁ g₂ := ⟨g₁.1 * g₂.1, by rw [ρ.map_mul, TauCeti.RiemannianIsometry.mul_apply, g₂.2, g₁.2]⟩
  inv g := ⟨g.1⁻¹, by
    have hinv : ρ g.1⁻¹ = (ρ g.1)⁻¹ := ρ.map_inv g.1
    rw [hinv, TauCeti.RiemannianIsometry.inv_apply]
    conv_lhs => rhs; rw [← g.2]
    exact (ρ g.1).symm_apply_apply p⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel a.1)

/-- Equivalence between `IsotropySubgroup ρ p` and `MulAction.stabilizer G p` for any compatible
`MulAction G M`. -/
@[expose]
def isotropySubgroupEquivStabilizer
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {G : Type*} [Group G] [MulAction G M] (ρ : G →* TauCeti.Isom I M)
    (hρ : ∀ (g : G) (x : M), g • x = ρ g x) (p : M) :
    IsotropySubgroup ρ p ≃* MulAction.stabilizer G p where
  toFun g := ⟨g.1, MulAction.mem_stabilizer_iff.mpr (by rw [hρ]; exact g.2)⟩
  invFun g := ⟨g.1, by rw [← hρ]; exact MulAction.mem_stabilizer_iff.mp g.2⟩
  left_inv g := Subtype.ext rfl
  right_inv g := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Canonical linear isometric action of `IsotropySubgroup ρ p` on `TangentSpace I p`. -/
noncomputable instance instSMulIsotropySubgroupTangentSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {G : Type*} [Group G] (ρ : G →* TauCeti.Isom I M) (p : M) :
    SMul (IsotropySubgroup ρ p) (TangentSpace I p) where
  smul g v := (ρ g.1).isotropyLinearIsometryEquiv g.2 v

/-- Canonical `MulAction` of `IsotropySubgroup ρ p` on `TangentSpace I p`. -/
noncomputable instance instMulActionIsotropySubgroupTangentSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {G : Type*} [Group G] (ρ : G →* TauCeti.Isom I M) (p : M) :
    MulAction (IsotropySubgroup ρ p) (TangentSpace I p) where
  one_smul v := by
    change (ρ (1 : G)).isotropyLinearIsometryEquiv _ v = v
    have h1 : ρ (1 : G) = 1 := ρ.map_one
    have hp1 : (1 : TauCeti.Isom I M) p = p := TauCeti.RiemannianIsometry.one_apply p
    have hcongr :
        (ρ (1 : G)).isotropyLinearIsometryEquiv
          (by rw [ρ.map_one, TauCeti.RiemannianIsometry.one_apply]) =
        (1 : TauCeti.Isom I M).isotropyLinearIsometryEquiv hp1 := by
      congr 1
    rw [hcongr, TauCeti.RiemannianIsometry.isotropyLinearIsometryEquiv_one p]
    rfl
  mul_smul g₁ g₂ v := by
    change (ρ (g₁.1 * g₂.1)).isotropyLinearIsometryEquiv _ v =
      (ρ g₁.1).isotropyLinearIsometryEquiv g₁.2 ((ρ g₂.1).isotropyLinearIsometryEquiv g₂.2 v)
    have hmul : ρ (g₁.1 * g₂.1) = ρ g₁.1 * ρ g₂.1 := ρ.map_mul g₁.1 g₂.1
    have h12 : (ρ g₁.1 * ρ g₂.1) p = p := by
      rw [TauCeti.RiemannianIsometry.mul_apply, g₂.2, g₁.2]
    have hcongr :
        (ρ (g₁.1 * g₂.1)).isotropyLinearIsometryEquiv (g₁ * g₂).2 =
        (ρ g₁.1 * ρ g₂.1).isotropyLinearIsometryEquiv h12 := by
      congr 1
    rw [hcongr,
      TauCeti.RiemannianIsometry.isotropyLinearIsometryEquiv_mul (ρ g₁.1) (ρ g₂.1) g₁.2 g₂.2]
    rfl

/-- Canonical `IsIsometricSMul` instance for `IsotropySubgroup ρ p` acting on `TangentSpace I p`. -/
noncomputable instance instIsIsometricSMulIsotropySubgroupTangentSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {G : Type*} [Group G] (ρ : G →* TauCeti.Isom I M) (p : M) :
    IsIsometricSMul (IsotropySubgroup ρ p) (TangentSpace I p) where
  isometry_smul g := ((ρ g.1).isotropyLinearIsometryEquiv g.2).isometry

/-- The isotropy homomorphism from `IsotropySubgroup ρ p` into
`TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace I p`. -/
@[expose]
noncomputable def isotropyHom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {G : Type*} [Group G] (ρ : G →* TauCeti.Isom I M) (p : M) :
    IsotropySubgroup ρ p →* (TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace I p) where
  toFun g := (ρ g.1).isotropyLinearIsometryEquiv g.2
  map_one' := by
    change (ρ (1 : G)).isotropyLinearIsometryEquiv _ = 1
    have h1 : ρ (1 : G) = 1 := ρ.map_one
    have hp1 : (1 : TauCeti.Isom I M) p = p := TauCeti.RiemannianIsometry.one_apply p
    have hcongr :
        (ρ (1 : G)).isotropyLinearIsometryEquiv
          (by rw [ρ.map_one, TauCeti.RiemannianIsometry.one_apply]) =
        (1 : TauCeti.Isom I M).isotropyLinearIsometryEquiv hp1 := by
      congr 1
    rw [hcongr, TauCeti.RiemannianIsometry.isotropyLinearIsometryEquiv_one p]
  map_mul' g₁ g₂ := by
    change (ρ (g₁.1 * g₂.1)).isotropyLinearIsometryEquiv _ =
      (ρ g₁.1).isotropyLinearIsometryEquiv g₁.2 * (ρ g₂.1).isotropyLinearIsometryEquiv g₂.2
    have hmul : ρ (g₁.1 * g₂.1) = ρ g₁.1 * ρ g₂.1 := ρ.map_mul g₁.1 g₂.1
    have h12 : (ρ g₁.1 * ρ g₂.1) p = p := by
      rw [TauCeti.RiemannianIsometry.mul_apply, g₂.2, g₁.2]
    have hcongr :
        (ρ (g₁.1 * g₂.1)).isotropyLinearIsometryEquiv (g₁ * g₂).2 =
        (ρ g₁.1 * ρ g₂.1).isotropyLinearIsometryEquiv h12 := by
      congr 1
    rw [hcongr,
      TauCeti.RiemannianIsometry.isotropyLinearIsometryEquiv_mul (ρ g₁.1) (ρ g₂.1) g₁.2 g₂.2]

@[simp]
theorem isotropyHom_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {G : Type*} [Group G] (ρ : G →* TauCeti.Isom I M) (p : M)
    (g : IsotropySubgroup ρ p) (v : TangentSpace I p) :
    isotropyHom ρ p g v = g • v :=
  rfl

/-- Equivariance of the Riemannian exponential map under `IsotropySubgroup ρ p`. -/
theorem riemannianExp_isotropySubgroup_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {G : Type*} [Group G] (ρ : G →* TauCeti.Isom I M) (p : M)
    (g : IsotropySubgroup ρ p) (v : TangentSpace I p) :
    TauCeti.Manifold.riemannianExp I M p (g • v) =
      ρ g.1 (TauCeti.Manifold.riemannianExp I M p v) :=
  TauCeti.RiemannianIsometry.riemannianExp_isotropyLinearIsometryEquiv (ρ g.1) g.2 v

end IsotropyRepresentation

section IsotropyDistortionProof

private theorem hilbertDistortion_le_mul_of_isBiLipschitzDistortion
    {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {D : ℝ} (hD : 1 ≤ D) {f : X → Y} (hf : IsBiLipschitzDistortion D f) :
    hilbertDistortion X ≤ ENNReal.ofReal D * hilbertDistortion Y := by
  by_cases hY : hilbertDistortion Y = ⊤
  · rw [hY, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hD)).ne']
    exact le_top
  obtain ⟨a, ha, hbounds⟩ := isBiLipschitzDistortion_iff.mp hf
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  have hDpos : 0 < ENNReal.ofReal D := ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hD)
  have hlt : hilbertDistortion Y < b / ENNReal.ofReal D :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hDpos.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by rwa [mul_comm])
  rw [hilbertDistortion_def Y] at hlt
  rcases iInf_lt_iff.mp hlt with ⟨H, hlt⟩
  rcases iInf_lt_iff.mp hlt with ⟨_, hlt⟩
  rcases iInf_lt_iff.mp hlt with ⟨_, hlt⟩
  rcases iInf_lt_iff.mp hlt with ⟨_, hlt⟩
  rcases iInf_lt_iff.mp hlt with ⟨g, hg_lt⟩
  have hcomp_le : semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) (g ∘ f) ≤
      ENNReal.ofReal D * semimetricDistortion (dist : Y → Y → ℝ) (dist : H → H → ℝ) g := by
    by_cases htop : semimetricDistortion (dist : Y → Y → ℝ) (dist : H → H → ℝ) g = ⊤
    · rw [htop, ENNReal.mul_top hDpos.ne']
      exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hlt_sInf : semimetricDistortion (dist : Y → Y → ℝ) (dist : H → H → ℝ) g <
          semimetricDistortion (dist : Y → Y → ℝ) (dist : H → H → ℝ) g +
            (ε : ℝ≥0∞) / ENNReal.ofReal D :=
        ENNReal.lt_add_right htop
          (ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofReal_ne_top).ne'
      rw [semimetricDistortion_def] at hlt_sInf
      rcases sInf_lt_iff.mp hlt_sInf with ⟨r, ⟨C, hC, rfl, hgC⟩, hr_lt⟩
      obtain ⟨s, hs, hgs⟩ := hasSemimetricDistortion_iff.mp hgC
      have hcomp_C : semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) (g ∘ f) ≤
          ENNReal.ofReal (D * C) := by
        rw [semimetricDistortion_def]
        refine sInf_le ⟨D * C, one_le_mul_of_one_le_of_one_le hD hC, rfl, ?_⟩
        refine hasSemimetricDistortion_iff.mpr ⟨s * a, mul_pos hs ha, fun x₁ x₂ ↦ ?_⟩
        obtain ⟨hlo_f, hhi_f⟩ := hbounds x₁ x₂
        obtain ⟨hlo_g, hhi_g⟩ := hgs (f x₁) (f x₂)
        refine ⟨?_, ?_⟩
        · calc
            s * a * dist x₁ x₂ = s * (a * dist x₁ x₂) := mul_assoc s a (dist x₁ x₂)
            _ ≤ s * dist (f x₁) (f x₂) := mul_le_mul_of_nonneg_left hlo_f hs.le
            _ ≤ dist (g (f x₁)) (g (f x₂)) := hlo_g
        · have hC0 : 0 ≤ C := zero_le_one.trans hC
          calc
            dist (g (f x₁)) (g (f x₂)) ≤ s * C * dist (f x₁) (f x₂) := hhi_g
            _ ≤ s * C * (D * a * dist x₁ x₂) :=
                mul_le_mul_of_nonneg_left hhi_f (mul_nonneg hs.le hC0)
            _ = s * a * (D * C) * dist x₁ x₂ := by ring
      calc
        semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) (g ∘ f)
          ≤ ENNReal.ofReal (D * C) := hcomp_C
        _ = ENNReal.ofReal D * ENNReal.ofReal C := ENNReal.ofReal_mul hD0
        _ ≤ ENNReal.ofReal D * (semimetricDistortion (dist : Y → Y → ℝ) (dist : H → H → ℝ) g +
              (ε : ℝ≥0∞) / ENNReal.ofReal D) := by
            rw [semimetricDistortion_def]
            gcongr
        _ = ENNReal.ofReal D * semimetricDistortion (dist : Y → Y → ℝ) (dist : H → H → ℝ) g +
              ENNReal.ofReal D * ((ε : ℝ≥0∞) / ENNReal.ofReal D) := mul_add _ _ _
        _ ≤ ENNReal.ofReal D * semimetricDistortion (dist : Y → Y → ℝ) (dist : H → H → ℝ) g + ε :=
            add_le_add le_rfl ENNReal.mul_div_le
  calc
    hilbertDistortion X
      ≤ semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) (g ∘ f) :=
        hilbertDistortion_le_semimetricDistortion (g ∘ f)
    _ ≤ ENNReal.ofReal D * semimetricDistortion (dist : Y → Y → ℝ) (dist : H → H → ℝ) g :=
        hcomp_le
    _ ≤ ENNReal.ofReal D * (b / ENNReal.ofReal D) := by gcongr
    _ ≤ b := ENNReal.mul_div_le

private theorem hilbertDistortion_orbitRelQuotient_le_mul_of_equivariant
    {G : Type*} {X Y : Type*} [Group G] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MulAction G X] [MulAction G Y] [IsIsometricSMul G X] [IsIsometricSMul G Y]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {f : X → Y}
    (heq : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (hbounds : ∀ x₁ x₂ : X, a * dist x₁ x₂ ≤ dist (f x₁) (f x₂) ∧
      dist (f x₁) (f x₂) ≤ b * dist x₁ x₂) :
    hilbertDistortion (MulAction.orbitRel.Quotient G X) ≤
      ENNReal.ofReal (b / a) * hilbertDistortion (MulAction.orbitRel.Quotient G Y) := by
  let qf : MulAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient G Y :=
    Quotient.map' f fun _ _ ⟨g, hg⟩ ↦ ⟨g, by rw [← hg, heq g _]⟩
  have hba : 1 ≤ b / a := (one_le_div ha).mpr hab
  have hdist : IsBiLipschitzDistortion (b / a) qf := by
    refine IsBiLipschitzDistortion.of_dist_bounds ha le_rfl fun q₁ q₂ ↦ ?_
    refine Quotient.inductionOn₂ q₁ q₂ fun x₁ x₂ ↦ ?_
    change a * PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G X) x₁)
          (Quotient.mk (MulAction.orbitRel G X) x₂) ≤
        PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G Y) (f x₁))
          (Quotient.mk (MulAction.orbitRel G Y) (f x₂)) ∧
      PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G Y) (f x₁))
          (Quotient.mk (MulAction.orbitRel G Y) (f x₂)) ≤
        b * PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G X) x₁)
          (Quotient.mk (MulAction.orbitRel G X) x₂)
    constructor
    · rw [PaperLib.MulAction.orbitDist_mk]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨g, rfl⟩
      calc
        a * PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G X) x₁)
              (Quotient.mk (MulAction.orbitRel G X) x₂)
          ≤ a * dist (g • x₁) x₂ :=
            mul_le_mul_of_nonneg_left (PaperLib.MulAction.orbitDist_mk_le_dist_smul g x₁ x₂) ha.le
        _ ≤ dist (f (g • x₁)) (f x₂) := (hbounds (g • x₁) x₂).1
        _ = dist (g • f x₁) (f x₂) := by rw [heq g x₁]
    · have hb0 : 0 < b := ha.trans_le hab
      rw [PaperLib.MulAction.orbitDist_mk, mul_comm]
      refine (div_le_iff₀ hb0).mp <| le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨g, rfl⟩
      refine (div_le_iff₀ hb0).mpr ?_
      rw [mul_comm]
      calc
        PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G Y) (f x₁))
              (Quotient.mk (MulAction.orbitRel G Y) (f x₂))
          ≤ dist (g • f x₁) (f x₂) := PaperLib.MulAction.orbitDist_mk_le_dist_smul g (f x₁) (f x₂)
        _ = dist (f (g • x₁)) (f x₂) := by rw [heq g x₁]
        _ ≤ b * dist (g • x₁) x₂ := (hbounds (g • x₁) x₂).2
  exact hilbertDistortion_le_mul_of_isBiLipschitzDistortion hba hdist

private theorem hilbertDistortion_orbitRelQuotient_ball_eq
    {H F : Type*} [Group H] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MulAction H F] [IsIsometricSMul H F]
    (hsmul_add : ∀ (h : H) (c : ℝ) (v : F), h • (c • v) = c • (h • v))
    {r' : ℝ} (hr' : 0 < r')
    (B : Type*) [PseudoMetricSpace B]
    (val : B → F) (hval : Isometry val)
    (mkB : ∀ v : F, v ∈ Metric.ball (0 : F) r' → B)
    (hval_mkB : ∀ (v : F) (hv : v ∈ Metric.ball (0 : F) r'), val (mkB v hv) = v)
    [MulAction H B] [IsIsometricSMul H B]
    (hcoe_smul : ∀ (h : H) (v : B), val (h • v) = h • val v) :
    hilbertDistortion (MulAction.orbitRel.Quotient H F) =
      hilbertDistortion (MulAction.orbitRel.Quotient H B) := by
  let Q := MulAction.orbitRel.Quotient H F
  let SQ := SeparationQuotient Q
  have hSQ : hilbertDistortion Q = hilbertDistortion SQ := by
    refine le_antisymm
      (hilbertDistortion_isometry (Isometry.of_dist_eq SeparationQuotient.dist_mk))
      (@hilbertDistortion_isometry SQ Q SeparationQuotient.instMetricSpace.toPseudoMetricSpace _
        Quotient.out (Isometry.of_dist_eq fun a b ↦ ?_))
    have ha : SeparationQuotient.mk (Quotient.out a) = a := Quotient.out_eq a
    have hb : SeparationQuotient.mk (Quotient.out b) = b := Quotient.out_eq b
    conv_rhs => rw [← ha, ← hb]
    exact (SeparationQuotient.dist_mk a.out b.out).symm
  rw [hSQ]
  refine le_antisymm ?_ ?_
  · rw [hilbertDistortion_eq_iSup_finset SQ]
    refine iSup_le fun s ↦ ?_
    rcases s.eq_empty_or_nonempty.symm with hs_ne | rfl
    · choose rep hrep using fun q : s ↦ Quotient.exists_rep (Quotient.out q.1)
      let maxNorm : ℝ := (Finset.univ : Finset s).sup'
        (Finset.univ_nonempty_iff.mpr hs_ne.to_subtype) fun q ↦ ‖rep q‖ + 1
      have hmax_pos : 0 < maxNorm := by
        obtain ⟨q₀, hq₀⟩ := hs_ne
        have h1 : (0 : ℝ) < ‖rep ⟨q₀, hq₀⟩‖ + 1 := by positivity
        exact h1.trans_le (Finset.le_sup' (fun q : s ↦ ‖rep q‖ + 1) (Finset.mem_univ _))
      let α : ℝ := r' / (2 * maxNorm)
      have hα_pos : 0 < α := by positivity
      have hmem : ∀ q : s, α • rep q ∈ Metric.ball (0 : F) r' := fun q ↦ by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hα_pos.le]
        have hle : ‖rep q‖ < maxNorm := by
          have hq_le : ‖rep q‖ + 1 ≤ maxNorm :=
            Finset.le_sup' (fun q' : s ↦ ‖rep q'‖ + 1) (Finset.mem_univ q)
          linarith
        calc
          α * ‖rep q‖ ≤ α * maxNorm := mul_le_mul_of_nonneg_left hle.le hα_pos.le
          _ = r' / 2 := by
              simp only [α]
              field_simp
          _ < r' := half_lt_self hr'
      let scaleMap : s → MulAction.orbitRel.Quotient H B :=
        fun q ↦ Quotient.mk _ (mkB (α • rep q) (hmem q))
      have hscale_sim : ∀ q₁ q₂ : s, dist (scaleMap q₁) (scaleMap q₂) = α * dist q₁ q₂ := by
        intro q₁ q₂
        have hq_out : dist (Quotient.out q₁.1) (Quotient.out q₂.1) = dist q₁.1 q₂.1 := by
          have hmk : SeparationQuotient.mk (Quotient.out q₁.1) = q₁.1 := Quotient.out_eq q₁.1
          have hmk2 : SeparationQuotient.mk (Quotient.out q₂.1) = q₂.1 := Quotient.out_eq q₂.1
          conv_rhs => rw [← hmk, ← hmk2]
          exact (SeparationQuotient.dist_mk q₁.1.out q₂.1.out).symm
        change PaperLib.MulAction.orbitDist H
            (Quotient.mk _ (mkB (α • rep q₁) (hmem q₁)))
            (Quotient.mk _ (mkB (α • rep q₂) (hmem q₂))) =
          α * dist q₁.1 q₂.1
        rw [← hq_out, ← hrep q₁, ← hrep q₂]
        change PaperLib.MulAction.orbitDist H
            (Quotient.mk _ (mkB (α • rep q₁) (hmem q₁)))
            (Quotient.mk _ (mkB (α • rep q₂) (hmem q₂))) =
          α * PaperLib.MulAction.orbitDist H
            (Quotient.mk (MulAction.orbitRel H F) (rep q₁))
            (Quotient.mk (MulAction.orbitRel H F) (rep q₂))
        rw [PaperLib.MulAction.orbitDist_mk, PaperLib.MulAction.orbitDist_mk]
        have hset : (Set.range fun g : H ↦
            dist (g • mkB (α • rep q₁) (hmem q₁)) (mkB (α • rep q₂) (hmem q₂))) =
            ((fun d : ℝ ↦ α * d) '' Set.range fun g : H ↦ dist (g • rep q₁) (rep q₂)) := by
          ext d
          simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
          constructor
          · rintro ⟨g, rfl⟩
            refine ⟨g, ?_⟩
            rw [← hval.dist_eq, hcoe_smul, hval_mkB, hval_mkB,
              hsmul_add g α (rep q₁), dist_smul₀, Real.norm_of_nonneg hα_pos.le]
          · rintro ⟨g, rfl⟩
            refine ⟨g, ?_⟩
            rw [← hval.dist_eq, hcoe_smul, hval_mkB, hval_mkB,
              hsmul_add g α (rep q₁), dist_smul₀, Real.norm_of_nonneg hα_pos.le]
        rw [hset, Monotone.map_csInf_of_continuousAt
          (f := fun d : ℝ ↦ α * d) (continuous_const.mul continuous_id).continuousAt
          (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hα_pos.le)
          (Set.range_nonempty _) (PaperLib.MulAction.bddBelow_range_dist_smul_left _ _)]
      exact hilbertDistortion_le_of_dist_eq_mul hα_pos hscale_sim
    · have instSub : Subsingleton (∅ : Finset SQ) :=
        ⟨fun a ↦ (Finset.notMem_empty a.1 a.2).elim⟩
      rw [hilbertDistortion_of_subsingleton]
      exact one_le_hilbertDistortion _
  · rw [← hSQ]
    refine hilbertDistortion_orbitRelQuotient_le_of_submetric
      (φ := MonoidHom.id H) (ι := val) hval hcoe_smul fun v₁ v₂ g ↦ ⟨g, ?_⟩
    rw [← hval.dist_eq, hcoe_smul]

private theorem dist_le_mul_dist_riemannianExp_of_norm_mfderiv_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {p : M} {r c : ℝ} (hr : 0 < r) (hc : 1 < c)
    (hnorm : TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 r))
    (hbounds : ∀ v ∈ Metric.ball (0 : TangentSpace I p) r, ∀ w : TangentSpace I p,
      c⁻¹ * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) v w‖ ∧
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) v w‖ ≤ c * ‖w‖)
    {v₁ v₂ : TangentSpace I p}
    (hv₁ : v₁ ∈ Metric.ball (0 : TangentSpace I p) (r / 3))
    (hv₂ : v₂ ∈ Metric.ball (0 : TangentSpace I p) (r / 3)) :
    dist v₁ v₂ ≤
      c * dist (TauCeti.Manifold.riemannianExp I M p v₁)
        (TauCeti.Manifold.riemannianExp I M p v₂) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hr3 : Metric.ball (0 : TangentSpace I p) (r / 3) ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball (by linarith)
  have hv₁r : v₁ ∈ Metric.ball (0 : TangentSpace I p) r := hr3 hv₁
  have hv₂r : v₂ ∈ Metric.ball (0 : TangentSpace I p) r := hr3 hv₂
  set q₁ : M := TauCeti.Manifold.riemannianExp I M p v₁
  set q₂ : M := TauCeti.Manifold.riemannianExp I M p v₂
  have hq₁_dist : dist p q₁ = ‖v₁‖ :=
    hnorm.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv₁r
  have hq₂_dist : dist p q₂ = ‖v₂‖ :=
    hnorm.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv₂r
  have hdist_lt : dist q₁ q₂ < 2 * r / 3 := by
    calc
      dist q₁ q₂ ≤ dist q₁ p + dist p q₂ := dist_triangle q₁ p q₂
      _ = ‖v₁‖ + ‖v₂‖ := by rw [dist_comm q₁ p, hq₁_dist, hq₂_dist]
      _ < r / 3 + r / 3 :=
          add_lt_add (mem_ball_zero_iff.mp hv₁) (mem_ball_zero_iff.mp hv₂)
      _ = 2 * r / 3 := by ring
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨γ, hγ0, hγ1, hγdiff, hγlen⟩ :=
    TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt
      (I := I) (x := q₁) (y := q₂) (r := min (2 * r / 3) (dist q₁ q₂ + ε / c))
      (lt_min hdist_lt (lt_add_of_pos_right _ (div_pos hε hc0)))
  have hmaps : MapsTo γ (Icc 0 1) (TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r) := by
    intro t ht
    rw [hnorm.image_riemannianExp_ball Subset.rfl, Metric.mem_eball']
    have hsub : CMDiff[Icc 0 t] 1 γ := hγdiff.mono (Icc_subset_Icc le_rfl ht.2)
    have hq₁γt : edist q₁ (γ t) ≤ Manifold.pathELength I γ 0 t := by
      rw [← hγ0]
      exact TauCeti.IsRiemannianManifold.edist_le_pathELength hsub ht.1
    have hlen_t : Manifold.pathELength I γ 0 t ≤ Manifold.pathELength I γ 0 1 :=
      Manifold.pathELength_mono le_rfl ht.2
    have hlen_lt : Manifold.pathELength I γ 0 1 < ENNReal.ofReal (2 * r / 3) :=
      hγlen.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    calc
      edist p (γ t) ≤ edist p q₁ + edist q₁ (γ t) := edist_triangle p q₁ (γ t)
      _ = ENNReal.ofReal ‖v₁‖ + edist q₁ (γ t) := by rw [edist_dist, hq₁_dist]
      _ < ENNReal.ofReal (r / 3) + ENNReal.ofReal (2 * r / 3) :=
          ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top
            (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hv₁).le)
            ((hq₁γt.trans hlen_t).trans_lt hlen_lt)
      _ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  let logMap : M → TangentSpace I p :=
    TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 r)
  let w : ℝ → TangentSpace I p := logMap ∘ γ
  have hw_contDiff : ContDiffOn ℝ 1 w (Icc 0 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (hnorm.contMDiffOn_riemannianLog.of_le (by simp)).comp hγdiff hmaps
  have hw_disp : ‖w 1 - w 0‖ₑ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin w (Icc 0 1) t‖ₑ :=
    eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hw_contDiff zero_le_one
  have hw0 : w 0 = v₁ := by
    simp only [w, logMap, Function.comp_apply, hγ0]
    exact hnorm.riemannianLog_riemannianExp hv₁r
  have hw1 : w 1 = v₂ := by
    simp only [w, logMap, Function.comp_apply, hγ1]
    exact hnorm.riemannianLog_riemannianExp hv₂r
  have hint_le : (∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin w (Icc 0 1) t‖ₑ) ≤
      ENNReal.ofReal c * Manifold.pathELength I γ 0 1 := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
      Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      ← MeasureTheory.lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have htN : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hγt_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
      (hγdiff t htIcc).mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt htN
    have hlog_diff : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p) logMap (γ t) :=
      hnorm.mdifferentiableAt_riemannianLog (hmaps htIcc)
    have hderiv_eq : derivWithin w (Icc 0 1) t =
        mfderiv I 𝓘(ℝ, TangentSpace I p) logMap (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) := by
      have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) w t =
          (mfderiv I 𝓘(ℝ, TangentSpace I p) logMap (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ t) :=
        mfderiv_comp t hlog_diff hγt_diff
      have h1 : derivWithin w (Icc 0 1) t = deriv w t :=
        derivWithin_of_mem_nhds htN
      have h2 : deriv w t = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) w t (1 : ℝ) := by
        rw [mfderiv_eq_fderiv]
        rfl
      rw [h1, h2, hmf]
      rfl
    have hlog_bound : ‖mfderiv I 𝓘(ℝ, TangentSpace I p) logMap (γ t)
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))‖ ≤
        c * ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖ := by
      obtain ⟨u, hu, hu_eq⟩ := hmaps htIcc
      have hcomp : mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) u
          (mfderiv I 𝓘(ℝ, TangentSpace I p) logMap (TauCeti.Manifold.riemannianExp I M p u)
            (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) =
          mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) :=
        DFunLike.congr_fun (hnorm.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hu) _
      have hw := (hbounds u hu (mfderiv I 𝓘(ℝ, TangentSpace I p) logMap
        (TauCeti.Manifold.riemannianExp I M p u) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))).1
      rw [hcomp] at hw
      have hh := mul_le_mul_of_nonneg_left hw hc0.le
      rw [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul] at hh
      rw [← hu_eq]
      exact hh
    rw [hderiv_eq]
    calc
      ‖mfderiv I 𝓘(ℝ, TangentSpace I p) logMap (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))‖ₑ
        = ENNReal.ofReal ‖mfderiv I 𝓘(ℝ, TangentSpace I p) logMap (γ t)
            (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (c * ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖) :=
          ENNReal.ofReal_le_ofReal hlog_bound
      _ = ENNReal.ofReal c * ENNReal.ofReal ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖ :=
          ENNReal.ofReal_mul hc0.le
      _ = ENNReal.ofReal c * ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖ₑ := by rw [ofReal_norm]
  have hed_le : ENNReal.ofReal ‖w 1 - w 0‖ ≤ ENNReal.ofReal (c * (dist q₁ q₂ + ε / c)) := by
    rw [ofReal_norm]
    calc
      ‖w 1 - w 0‖ₑ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin w (Icc 0 1) t‖ₑ := hw_disp
      _ ≤ ENNReal.ofReal c * Manifold.pathELength I γ 0 1 := hint_le
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (dist q₁ q₂ + ε / c) := by
          gcongr
          exact hγlen.le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
      _ = ENNReal.ofReal (c * (dist q₁ q₂ + ε / c)) :=
          (ENNReal.ofReal_mul hc0.le).symm
  have hreal_le : dist v₁ v₂ ≤ c * (dist q₁ q₂ + ε / c) := by
    rw [dist_eq_norm, ← norm_neg, neg_sub, ← hw0, ← hw1]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0.le (by positivity))).mp hed_le
  have hmul_eq : c * (dist q₁ q₂ + ε / c) = c * dist q₁ q₂ + ε := by field_simp
  linarith

private theorem hilbertDistortion_orbitRelQuotient_expBall_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {G : Type*} [Group G] [MulAction G M] [IsIsometricSMul G M]
    (ρ : G →* TauCeti.Isom I M) (hρ : ∀ (g : G) (x : M), g • x = ρ g x)
    {p : M} {r r' δ : ℝ} (hnorm : TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 r))
    (hr'_le_r : r' ≤ r) (hr'_le_δ6 : r' ≤ δ / 6)
    (hgap : ∀ g : G, (ρ g) p ≠ p → δ ≤ dist p ((ρ g) p))
    (U : Type*) [PseudoMetricSpace U]
    (val : U → M) (hval : Isometry val)
    (hU_ball : ∀ q : U, ∃ v ∈ Metric.ball (0 : TangentSpace I p) r',
      TauCeti.Manifold.riemannianExp I M p v = val q)
    [MulAction (IsotropySubgroup ρ p) U] [IsIsometricSMul (IsotropySubgroup ρ p) U]
    (hcoe_smul : ∀ (g : IsotropySubgroup ρ p) (q : U), val (g • q) = (ρ g.1) (val q)) :
    hilbertDistortion (MulAction.orbitRel.Quotient (IsotropySubgroup ρ p) U) ≤
      hilbertDistortion (MulAction.orbitRel.Quotient G M) := by
  let ι : IsotropySubgroup ρ p →* G :=
    { toFun := fun g ↦ g.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  refine hilbertDistortion_orbitRelQuotient_le_of_submetric
    (φ := ι) (ι := val) hval
    (fun g q ↦ by rw [hcoe_smul g q, ← hρ g.1 (val q)]; rfl) fun q₁ q₂ g ↦ ?_
  by_cases hg : (ρ g) p = p
  · refine ⟨⟨g, hg⟩, ?_⟩
    rw [← hval.dist_eq, hcoe_smul ⟨g, hg⟩ q₁, hρ g (val q₁)]
  · refine ⟨(1 : IsotropySubgroup ρ p), ?_⟩
    obtain ⟨v₁, hv₁, hqv₁⟩ := hU_ball q₁
    obtain ⟨v₂, hv₂, hqv₂⟩ := hU_ball q₂
    have hv₁r : v₁ ∈ Metric.ball (0 : TangentSpace I p) r :=
      Metric.ball_subset_ball hr'_le_r hv₁
    have hv₂r : v₂ ∈ Metric.ball (0 : TangentSpace I p) r :=
      Metric.ball_subset_ball hr'_le_r hv₂
    have hdp1 : dist p (val q₁) < δ / 6 := by
      rw [← hqv₁, hnorm.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv₁r]
      exact (mem_ball_zero_iff.mp hv₁).trans_le hr'_le_δ6
    have hdp2 : dist p (val q₂) < δ / 6 := by
      rw [← hqv₂, hnorm.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv₂r]
      exact (mem_ball_zero_iff.mp hv₂).trans_le hr'_le_δ6
    have htri1 : dist ((1 : IsotropySubgroup ρ p) • q₁) q₂ ≤ dist p (val q₁) + dist p (val q₂) := by
      rw [one_smul, ← hval.dist_eq]
      calc
        dist (val q₁) (val q₂) ≤ dist (val q₁) p + dist p (val q₂) :=
          dist_triangle (val q₁) p (val q₂)
        _ = dist p (val q₁) + dist p (val q₂) := by rw [dist_comm (val q₁) p]
    have hgap_g : δ ≤ dist p ((ρ g) p) := hgap g hg
    have hgp_q1 : dist ((ρ g) p) (g • val q₁) = dist p (val q₁) := by
      rw [← hρ g p, dist_smul]
    have htri2 : δ - dist p (val q₁) - dist p (val q₂) ≤ dist (g • val q₁) (val q₂) := by
      have h1 : dist p ((ρ g) p) ≤ dist p (g • val q₁) + dist (g • val q₁) ((ρ g) p) :=
        dist_triangle p (g • val q₁) ((ρ g) p)
      have h2 : dist p (g • val q₁) ≤ dist p (val q₂) + dist (val q₂) (g • val q₁) :=
        dist_triangle p (val q₂) (g • val q₁)
      rw [dist_comm (g • val q₁) ((ρ g) p), hgp_q1] at h1
      rw [dist_comm (val q₂) (g • val q₁)] at h2
      linarith
    have hδ_gt : dist p (val q₁) + dist p (val q₂) ≤ δ - dist p (val q₁) - dist p (val q₂) := by
      have hdp0 : 0 ≤ δ / 6 := dist_nonneg.trans hdp1.le
      linarith
    exact htri1.trans (hδ_gt.trans htri2)

/-- **Local-to-global isotropy distortion inequality** (`Theorem \ref{thm.isotropy}`): for a
wandering isometric action of a discrete group $G$ on a Riemannian manifold $M$ via
$\rho \colon G \to \mathrm{Isom}(M)$ and any basepoint $p \in M$, the Euclidean distortion of the
isotropy orbit space $T_p M / G_p$ is at most that of $M / G$:
$c_2(T_p M / G_p) \le c_2(M / G)$. -/
theorem hilbertDistortion_tangentSpace_stabilizer_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {G : Type*} [Group G] [MulAction G M] [IsIsometricSMul G M]
    (ρ : G →* TauCeti.Isom I M) (hρ : ∀ (g : G) (x : M), g • x = ρ g x)
    (hw : MulAction.IsWandering G M) (p : M) :
    hilbertDistortion (MulAction.orbitRel.Quotient (IsotropySubgroup ρ p) (TangentSpace I p)) ≤
      hilbertDistortion (MulAction.orbitRel.Quotient G M) := by
  by_cases htop : hilbertDistortion (MulAction.orbitRel.Quotient G M) = ⊤
  · simp [htop]
  obtain ⟨δ, hδ, hgap⟩ := MulAction.exists_pos_dist_le_of_notMem_stabilizer_of_isWandering hw p
  have hgap' : ∀ g : G, (ρ g) p ≠ p → δ ≤ dist p ((ρ g) p) := by
    intro g hg
    have hg_not : g ∉ MulAction.stabilizer G p := by
      rw [MulAction.mem_stabilizer_iff, hρ]
      exact hg
    simpa only [hρ] using hgap g hg_not
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  have h1M : (1 : ℝ≥0∞) ≤ hilbertDistortion (MulAction.orbitRel.Quotient G M) :=
    one_le_hilbertDistortion _
  set C : ℝ := (hilbertDistortion (MulAction.orbitRel.Quotient G M)).toReal
  have hC1 : 1 ≤ C := by
    simpa only [C, ENNReal.toReal_one] using ENNReal.toReal_mono htop h1M
  have hCofReal : ENNReal.ofReal C = hilbertDistortion (MulAction.orbitRel.Quotient G M) :=
    ENNReal.ofReal_toReal htop
  obtain ⟨c, hc1, hc_sq⟩ : ∃ c : ℝ, 1 < c ∧ ENNReal.ofReal (c ^ 2 * C) < b := by
    rcases eq_top_or_lt_top b with rfl | hb_top
    · exact ⟨2, by norm_num, ENNReal.ofReal_lt_top⟩
    · set B : ℝ := b.toReal
      have hB_gt : C < B := (ENNReal.toReal_lt_toReal htop hb_top.ne).mpr hb
      have hB_pos : 0 < B := (zero_lt_one.trans_le hC1).trans hB_gt
      have hratio : 1 < B / C := (one_lt_div (zero_lt_one.trans_le hC1)).mpr hB_gt
      obtain ⟨q, hq1, hq_lt⟩ := exists_rat_btwn hratio
      let c : ℝ := Real.sqrt (q : ℝ)
      have hc1' : 1 < c := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hq1)
      have hcsq : c ^ 2 = (q : ℝ) := Real.sq_sqrt (by exact_mod_cast (zero_lt_one.trans hq1).le)
      refine ⟨c, hc1', ?_⟩
      rw [hcsq]
      have hlt_real : (q : ℝ) * C < B := (lt_div_iff₀ (zero_lt_one.trans_le hC1)).mp hq_lt
      rw [← ENNReal.ofReal_toReal hb_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr hlt_real
  have hc0 : 0 < c := zero_lt_one.trans hc1
  obtain ⟨r, hr, hnorm, hbounds, -⟩ :=
    TauCeti.Manifold.exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) p hc1
  let r' : ℝ := min (r / 3) (δ / 6)
  have hr' : 0 < r' := lt_min (by positivity) (by positivity)
  have hr'_le_r3 : r' ≤ r / 3 := min_le_left _ _
  have hr'_le_δ6 : r' ≤ δ / 6 := min_le_right _ _
  have hr'_le_r : r' ≤ r := hr'_le_r3.trans (by linarith)
  let B : Type _ := Metric.ball (0 : TangentSpace I p) r'
  let pmSubB : PseudoMetricSpace B := PseudoMetricSpace.induced Subtype.val inferInstance
  let instSMulB : SMul (IsotropySubgroup ρ p) B :=
    { smul := fun g v ↦ ⟨g • v.1, by
        rw [Metric.mem_ball, dist_zero_right]
        exact ((ρ g.1).isotropyLinearIsometryEquiv g.2).norm_map v.1 ▸
          mem_ball_zero_iff.mp v.2⟩ }
  let instMulActionB : MulAction (IsotropySubgroup ρ p) B :=
    { toSMul := instSMulB
      one_smul := fun v ↦ Subtype.ext (one_smul (IsotropySubgroup ρ p) v.1)
      mul_smul := fun g₁ g₂ v ↦ Subtype.ext (mul_smul g₁ g₂ v.1) }
  let instIsIsometricB : IsIsometricSMul (IsotropySubgroup ρ p) B :=
    { isometry_smul := fun g ↦ Isometry.of_dist_eq fun v₁ v₂ ↦ dist_smul g v₁.1 v₂.1 }
  have hball_eq : hilbertDistortion (MulAction.orbitRel.Quotient (IsotropySubgroup ρ p)
      (TangentSpace I p)) =
      @hilbertDistortion (MulAction.orbitRel.Quotient (IsotropySubgroup ρ p) B)
        (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace (IsotropySubgroup ρ p) B _
          pmSubB instMulActionB instIsIsometricB) :=
    @hilbertDistortion_orbitRelQuotient_ball_eq (IsotropySubgroup ρ p) (TangentSpace I p) _ _ _ _ _
      (fun g a v ↦ ((ρ g.1).isotropyLinearIsometryEquiv g.2).map_smul a v) r' hr'
      B pmSubB Subtype.val isometry_subtype_coe
      (fun v hv ↦ ⟨v, hv⟩) (fun _ _ ↦ rfl) instMulActionB instIsIsometricB fun _ _ ↦ rfl
  let fExp : B → M := fun v ↦ TauCeti.Manifold.riemannianExp I M p v.1
  have hfExp_upper : ∀ v₁ v₂ : B, dist (fExp v₁) (fExp v₂) ≤ c * dist v₁ v₂ := by
    intro v₁ v₂
    have hv₁r : v₁.1 ∈ Metric.ball (0 : TangentSpace I p) r :=
      Metric.ball_subset_ball hr'_le_r v₁.2
    have hv₂r : v₂.1 ∈ Metric.ball (0 : TangentSpace I p) r :=
      Metric.ball_subset_ball hr'_le_r v₂.2
    have hseg := (convex_ball (0 : TangentSpace I p) r).segment_subset hv₁r hv₂r
    have hed : edist (TauCeti.Manifold.riemannianExp I M p v₁.1)
        (TauCeti.Manifold.riemannianExp I M p v₂.1) ≤ ENNReal.ofReal (c * dist v₁.1 v₂.1) := by
      refine TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le
        (fun z hz ↦ (TauCeti.Manifold.contMDiffAt_riemannianExp
          (hnorm.subset_expDomain (hseg hz))).of_le (by simp))
        fun z hz ↦ ?_
      rw [dist_eq_norm, norm_sub_rev]
      exact (hbounds z (hseg hz) (v₂.1 - v₁.1)).2
    change dist (TauCeti.Manifold.riemannianExp I M p v₁.1)
        (TauCeti.Manifold.riemannianExp I M p v₂.1) ≤ c * dist v₁.1 v₂.1
    rw [edist_dist] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0.le dist_nonneg)).mp hed
  have hfExp_lower : ∀ v₁ v₂ : B, c⁻¹ * dist v₁ v₂ ≤ dist (fExp v₁) (fExp v₂) := by
    intro v₁ v₂
    have hv₁r3 : v₁.1 ∈ Metric.ball (0 : TangentSpace I p) (r / 3) :=
      Metric.ball_subset_ball hr'_le_r3 v₁.2
    have hv₂r3 : v₂.1 ∈ Metric.ball (0 : TangentSpace I p) (r / 3) :=
      Metric.ball_subset_ball hr'_le_r3 v₂.2
    exact (inv_mul_le_iff₀ hc0).mpr
      (dist_le_mul_dist_riemannianExp_of_norm_mfderiv_bounds hr hc1 hnorm hbounds hv₁r3 hv₂r3)
  let U : Set M := TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r'
  let pmSubU : PseudoMetricSpace U := PseudoMetricSpace.induced Subtype.val inferInstance
  let fExpU : B → U := fun v ↦ ⟨fExp v, ⟨v.1, v.2, rfl⟩⟩
  let instSMulU : SMul (IsotropySubgroup ρ p) U :=
    { smul := fun g q ↦ ⟨(ρ g.1) q.1, by
        obtain ⟨v, hv, hqv⟩ := q.2
        refine ⟨g • v, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]
          exact ((ρ g.1).isotropyLinearIsometryEquiv g.2).norm_map v ▸
            mem_ball_zero_iff.mp hv
        · rw [← hqv, riemannianExp_isotropySubgroup_smul ρ p g v]⟩ }
  let instMulActionU : MulAction (IsotropySubgroup ρ p) U :=
    { toSMul := instSMulU
      one_smul := fun q ↦ Subtype.ext (by
        change (ρ (1 : G)) q.1 = q.1
        rw [ρ.map_one, TauCeti.RiemannianIsometry.one_apply])
      mul_smul := fun g₁ g₂ q ↦ Subtype.ext (by
        change (ρ (g₁.1 * g₂.1)) q.1 = (ρ g₁.1) ((ρ g₂.1) q.1)
        rw [ρ.map_mul, TauCeti.RiemannianIsometry.mul_apply]) }
  let instIsIsometricU : IsIsometricSMul (IsotropySubgroup ρ p) U :=
    { isometry_smul := fun g ↦ Isometry.of_dist_eq fun q₁ q₂ ↦ by
        change dist ((ρ g.1) q₁.1) ((ρ g.1) q₂.1) = dist q₁.1 q₂.1
        rw [← hρ g.1 q₁.1, ← hρ g.1 q₂.1]
        exact dist_smul g.1 q₁.1 q₂.1 }
  let pmU : PseudoMetricSpace (MulAction.orbitRel.Quotient (IsotropySubgroup ρ p) U) :=
    @PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace (IsotropySubgroup ρ p) U _
      pmSubU instMulActionU instIsIsometricU
  have hstep1 :
      @hilbertDistortion (MulAction.orbitRel.Quotient (IsotropySubgroup ρ p) B)
        (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace (IsotropySubgroup ρ p) B _
          pmSubB instMulActionB instIsIsometricB) ≤
      ENNReal.ofReal (c ^ 2) *
        @hilbertDistortion (MulAction.orbitRel.Quotient (IsotropySubgroup ρ p) U) pmU := by
    have hdiv : c / c⁻¹ = c ^ 2 := by field_simp
    rw [← hdiv]
    exact @hilbertDistortion_orbitRelQuotient_le_mul_of_equivariant
      (IsotropySubgroup ρ p) B U _ pmSubB pmSubU
      instMulActionB instMulActionU instIsIsometricB instIsIsometricU c⁻¹ c (inv_pos.mpr hc0)
      ((inv_le_one_of_one_le₀ hc1.le).trans hc1.le) fExpU
      (fun g v ↦ Subtype.ext (riemannianExp_isotropySubgroup_smul ρ p g v.1))
      fun v₁ v₂ ↦ ⟨hfExp_lower v₁ v₂, hfExp_upper v₁ v₂⟩
  have hstep2 :
      @hilbertDistortion (MulAction.orbitRel.Quotient (IsotropySubgroup ρ p) U) pmU ≤
      hilbertDistortion (MulAction.orbitRel.Quotient G M) :=
    @hilbertDistortion_orbitRelQuotient_expBall_le E _ _ _ H _ I _ M _ _ _ _ _ _ G _ _ _
      ρ hρ p r r' δ hnorm hr'_le_r hr'_le_δ6 hgap'
      U pmSubU Subtype.val isometry_subtype_coe
      (fun q ↦ q.2) instMulActionU instIsIsometricU fun _ _ ↦ rfl
  calc
    hilbertDistortion (MulAction.orbitRel.Quotient (IsotropySubgroup ρ p) (TangentSpace I p))
      = @hilbertDistortion (MulAction.orbitRel.Quotient (IsotropySubgroup ρ p) B)
          (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace (IsotropySubgroup ρ p) B _
            pmSubB instMulActionB instIsIsometricB) := hball_eq
    _ ≤ ENNReal.ofReal (c ^ 2) *
          @hilbertDistortion (MulAction.orbitRel.Quotient (IsotropySubgroup ρ p) U) pmU := hstep1
    _ ≤ ENNReal.ofReal (c ^ 2) * hilbertDistortion (MulAction.orbitRel.Quotient G M) := by
        gcongr
    _ = ENNReal.ofReal (c ^ 2 * C) := by
        rw [← hCofReal, ENNReal.ofReal_mul (sq_nonneg c)]
    _ ≤ b := hc_sq.le

end IsotropyDistortionProof

/-! ### Orthogonal-Complement Reduction for Finite Orthogonal Groups -/

section PointwiseStabilizer

/-- The pointwise stabilizer of a submodule `V : Submodule ℝ W` inside a subgroup
`G : Subgroup (W ≃ₗᵢ[ℝ] W)`. -/
@[expose]
def pointwiseStabilizer {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) (V : Submodule ℝ W) : Subgroup (W ≃ₗᵢ[ℝ] W) where
  carrier := {g : W ≃ₗᵢ[ℝ] W | g ∈ G ∧ ∀ v ∈ V, g v = v}
  one_mem' := ⟨G.one_mem, fun _ _ ↦ rfl⟩
  mul_mem' := fun {a b} ha hb ↦
    ⟨G.mul_mem ha.1 hb.1, fun v hv ↦ by
      change a (b v) = v
      rw [hb.2 v hv, ha.2 v hv]⟩
  inv_mem' := fun {a} ha ↦
    ⟨G.inv_mem ha.1, fun v hv ↦ by
      change a.symm v = v
      exact a.symm_apply_eq.mpr (ha.2 v hv).symm⟩

theorem pointwiseStabilizer_def {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) (V : Submodule ℝ W) :
    (pointwiseStabilizer G V : Set (W ≃ₗᵢ[ℝ] W)) =
      {g : W ≃ₗᵢ[ℝ] W | g ∈ G ∧ ∀ v ∈ V, g v = v} :=
  rfl

@[simp]
theorem mem_pointwiseStabilizer_iff {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {G : Subgroup (W ≃ₗᵢ[ℝ] W)} {V : Submodule ℝ W} {g : W ≃ₗᵢ[ℝ] W} :
    g ∈ pointwiseStabilizer G V ↔ g ∈ G ∧ ∀ v ∈ V, g v = v :=
  Iff.rfl

theorem pointwiseStabilizer_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) (V : Submodule ℝ W) :
    pointwiseStabilizer G V ≤ G :=
  fun _ hg ↦ hg.1

/-- Canonical restriction of `pointwiseStabilizer G V` to `Vᗮ ≃ₗᵢ[ℝ] Vᗮ`. -/
@[expose]
noncomputable def restrictPointwiseStabilizer
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) (V : Submodule ℝ W)
    (g : pointwiseStabilizer G V) : Vᗮ ≃ₗᵢ[ℝ] Vᗮ where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨g.1 x.1, by
        rw [Submodule.mem_orthogonal]
        intro v hv
        have hfix : g.1 v = v := g.2.2 v hv
        calc
          ⟪v, g.1 x.1⟫_ℝ = ⟪g.1 v, g.1 x.1⟫_ℝ := by rw [hfix]
          _ = ⟪v, x.1⟫_ℝ := g.1.inner_map_map v x.1
          _ = 0 := x.2 v hv⟩
      invFun := fun x ↦ ⟨g.1.symm x.1, by
        rw [Submodule.mem_orthogonal]
        intro v hv
        have hfix : g.1 v = v := g.2.2 v hv
        calc
          ⟪v, g.1.symm x.1⟫_ℝ = ⟪g.1 v, g.1 (g.1.symm x.1)⟫_ℝ :=
              (g.1.inner_map_map v (g.1.symm x.1)).symm
          _ = ⟪v, x.1⟫_ℝ := by simp [hfix]
          _ = 0 := x.2 v hv⟩
      left_inv := fun x ↦ Subtype.ext (g.1.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (g.1.apply_symm_apply x.1)
      map_add' := fun x y ↦ Subtype.ext (g.1.map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (g.1.map_smul c x.1) }
  norm_map' := fun x ↦ g.1.norm_map x.1

@[simp]
theorem coe_restrictPointwiseStabilizer_apply
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) (V : Submodule ℝ W)
    (g : pointwiseStabilizer G V) (x : Vᗮ) :
    (restrictPointwiseStabilizer G V g x : W) = g.1 x.1 :=
  rfl

/-- Canonical group homomorphism `pointwiseStabilizer G V →* (Vᗮ ≃ₗᵢ[ℝ] Vᗮ)`. -/
@[expose]
noncomputable def restrictPointwiseStabilizerHom
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) (V : Submodule ℝ W) :
    pointwiseStabilizer G V →* (Vᗮ ≃ₗᵢ[ℝ] Vᗮ) where
  toFun := restrictPointwiseStabilizer G V
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

private theorem eq_sum_orthogonalProjectionOnto
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (V : Submodule ℝ W) [V.HasOrthogonalProjection] (w : W) :
    w = (V.orthogonalProjectionOnto w : W) + (Vᗮ.orthogonalProjectionOnto w : W) := by
  have h0 := Submodule.orthogonalDecomposition_symm_apply V (V.orthogonalDecomposition w)
  rw [V.orthogonalDecomposition.symm_apply_apply] at h0
  rw [Submodule.orthogonalDecomposition_apply] at h0
  exact h0

theorem restrictPointwiseStabilizerHom_injective
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) (V : Submodule ℝ W) [V.HasOrthogonalProjection] :
    Function.Injective (restrictPointwiseStabilizerHom G V) := by
  intro g₁ g₂ h
  ext w
  rw [eq_sum_orthogonalProjectionOnto V w]
  calc
    g₁.1 ((V.orthogonalProjectionOnto w : W) + (Vᗮ.orthogonalProjectionOnto w : W))
      = g₁.1 (V.orthogonalProjectionOnto w) + g₁.1 (Vᗮ.orthogonalProjectionOnto w) :=
          g₁.1.map_add _ _
    _ = (V.orthogonalProjectionOnto w : W) +
          (restrictPointwiseStabilizer G V g₁ (Vᗮ.orthogonalProjectionOnto w) : W) := by
        rw [g₁.2.2 _ (V.orthogonalProjectionOnto w).2]; rfl
    _ = (V.orthogonalProjectionOnto w : W) +
          (restrictPointwiseStabilizer G V g₂ (Vᗮ.orthogonalProjectionOnto w) : W) := by
        rw [show restrictPointwiseStabilizer G V g₁ = restrictPointwiseStabilizer G V g₂ from h]
    _ = g₂.1 (V.orthogonalProjectionOnto w) + g₂.1 (Vᗮ.orthogonalProjectionOnto w) := by
        rw [g₂.2.2 _ (V.orthogonalProjectionOnto w).2]; rfl
    _ = g₂.1 ((V.orthogonalProjectionOnto w : W) + (Vᗮ.orthogonalProjectionOnto w : W)) :=
        (g₂.1.map_add _ _).symm

/-- Orthogonal product reduction (`Corollary \ref{thm.wednesday}`, equality part):
for a subgroup $G \le \mathrm{O}(W)$ of a finite-dimensional real inner product space $W$ and any
subspace $V \le W$ with pointwise stabilizer $G_V$,
$c_2(V^\perp / G_V) = c_2(W / G_V)$. -/
theorem hilbertDistortion_orthogonalComplement_stabilizer_eq
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) (V : Submodule ℝ W) :
    let _ : SMul (pointwiseStabilizer G V) Vᗮ := ⟨fun g x ↦ restrictPointwiseStabilizer G V g x⟩
    let _ : MulAction (pointwiseStabilizer G V) Vᗮ :=
      { one_smul := fun _ ↦ Subtype.ext rfl, mul_smul := fun _ _ _ ↦ Subtype.ext rfl }
    let _ : IsIsometricSMul (pointwiseStabilizer G V) Vᗮ :=
      { isometry_smul := fun g ↦ (restrictPointwiseStabilizer G V g).isometry }
    let _ : SMul (pointwiseStabilizer G V) W := ⟨fun g w ↦ g.1 w⟩
    let _ : MulAction (pointwiseStabilizer G V) W :=
      { one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    let _ : IsIsometricSMul (pointwiseStabilizer G V) W :=
      { isometry_smul := fun g ↦ g.1.isometry }
    hilbertDistortion (MulAction.orbitRel.Quotient (pointwiseStabilizer G V) Vᗮ) =
      hilbertDistortion (MulAction.orbitRel.Quotient (pointwiseStabilizer G V) W) := by
  let _ : SMul (pointwiseStabilizer G V) Vᗮ := ⟨fun g x ↦ restrictPointwiseStabilizer G V g x⟩
  let _ : MulAction (pointwiseStabilizer G V) Vᗮ :=
    { one_smul := fun _ ↦ Subtype.ext rfl, mul_smul := fun _ _ _ ↦ Subtype.ext rfl }
  let _ : IsIsometricSMul (pointwiseStabilizer G V) Vᗮ :=
    { isometry_smul := fun g ↦ (restrictPointwiseStabilizer G V g).isometry }
  let _ : SMul (pointwiseStabilizer G V) W := ⟨fun g w ↦ g.1 w⟩
  let _ : MulAction (pointwiseStabilizer G V) W :=
    { one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let _ : IsIsometricSMul (pointwiseStabilizer G V) W :=
    { isometry_smul := fun g ↦ g.1.isometry }
  let eOrth : W ≃ᵢ WithLp 2 (↥V × ↥Vᗮ) :=
    { toEquiv := (Submodule.orthogonalDecomposition V).toLinearEquiv.toEquiv
      isometry_toFun := (Submodule.orthogonalDecomposition V).isometry }
  let eProd : WithLp 2 (↥V × ↥Vᗮ) ≃ᵢ ProdL2 Vᗮ V :=
    { toEquiv := ((WithLp.equiv 2 (↥V × ↥Vᗮ)).trans (Equiv.prodComm ↥V ↥Vᗮ)).trans
        (ProdL2.equivProd Vᗮ V).symm
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        rw [ProdL2.dist_eq, WithLp.prod_dist_eq_add (by norm_num)]
        have h1 : dist ((((WithLp.equiv 2 (↥V × ↥Vᗮ)).trans (Equiv.prodComm ↥V ↥Vᗮ)).trans
            (ProdL2.equivProd Vᗮ V).symm).toFun x).fst
            ((((WithLp.equiv 2 (↥V × ↥Vᗮ)).trans (Equiv.prodComm ↥V ↥Vᗮ)).trans
            (ProdL2.equivProd Vᗮ V).symm).toFun y).fst = dist x.snd y.snd := rfl
        have h2 : dist ((((WithLp.equiv 2 (↥V × ↥Vᗮ)).trans (Equiv.prodComm ↥V ↥Vᗮ)).trans
            (ProdL2.equivProd Vᗮ V).symm).toFun x).snd
            ((((WithLp.equiv 2 (↥V × ↥Vᗮ)).trans (Equiv.prodComm ↥V ↥Vᗮ)).trans
            (ProdL2.equivProd Vᗮ V).symm).toFun y).snd = dist x.fst y.fst := rfl
        rw [h1, h2]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
        rw [Real.sqrt_eq_rpow, add_comm, one_div] }
  let eW : W ≃ᵢ ProdL2 Vᗮ V := eOrth.trans eProd
  have heq : ∀ (g : pointwiseStabilizer G V) (w : W), eW (g • w) = g • eW w := by
    intro g w
    have hgw : g.1 w = (V.orthogonalProjectionOnto w : W) +
        (restrictPointwiseStabilizer G V g (Vᗮ.orthogonalProjectionOnto w) : W) := by
      conv_lhs => rw [eq_sum_orthogonalProjectionOnto V w]
      rw [g.1.map_add, g.2.2 _ (V.orthogonalProjectionOnto w).2]
      rfl
    have hproj1 : V.orthogonalProjectionOnto (g.1 w) = V.orthogonalProjectionOnto w := by
      rw [hgw, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (restrictPointwiseStabilizer G V g (Vᗮ.orthogonalProjectionOnto w)).2, add_zero]
    have hproj2 : Vᗮ.orthogonalProjectionOnto (g.1 w) =
        restrictPointwiseStabilizer G V g (Vᗮ.orthogonalProjectionOnto w) := by
      rw [hgw, map_add, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
        (V.orthogonalProjectionOnto w).2, zero_add,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    have heW_fst : ∀ u : W, (eW u).fst = Vᗮ.orthogonalProjectionOnto u := fun u ↦ by
      change ((Submodule.orthogonalDecomposition V u).snd) = Vᗮ.orthogonalProjectionOnto u
      rw [Submodule.orthogonalDecomposition_apply]
      rfl
    have heW_snd : ∀ u : W, (eW u).snd = V.orthogonalProjectionOnto u := fun u ↦ by
      change ((Submodule.orthogonalDecomposition V u).fst) = V.orthogonalProjectionOnto u
      rw [Submodule.orthogonalDecomposition_apply]
      rfl
    ext
    · change ((eW (g.1 w)).fst : W) =
        (restrictPointwiseStabilizer G V g (eW w).fst : W)
      rw [heW_fst, heW_fst, hproj2]
    · change ((eW (g.1 w)).snd : W) = ((eW w).snd : W)
      rw [heW_snd, heW_snd, hproj1]
  have h1 : hilbertDistortion (MulAction.orbitRel.Quotient (pointwiseStabilizer G V) W) =
      hilbertDistortion (MulAction.orbitRel.Quotient (pointwiseStabilizer G V) (ProdL2 Vᗮ V)) :=
    hilbertDistortion_orbitRelQuotient_eq_of_equivariant (MulEquiv.refl _) eW heq
  have h2 := hilbertDistortion_orbitRelQuotient_prodL2_trivial (G := pointwiseStabilizer G V)
    (X := Vᗮ) (Y := V)
  convert (h1.trans h2).symm
  rw [hilbertDistortion_hilbertSpace]
  exact (max_eq_left (one_le_hilbertDistortion _)).symm

private theorem exists_notMem_finset_submodule_real
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} (s : Finset ι) (U : ι → Submodule ℝ E) (hU : ∀ i ∈ s, U i ≠ ⊤) :
    ∃ x : E, ∀ i ∈ s, x ∉ U i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert b s _ ih =>
    obtain ⟨x, hx⟩ := ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)
    by_cases hxb : x ∉ U b
    · exact ⟨x, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hxb) (hx i)⟩
    · push Not at hxb
      obtain ⟨y, hy⟩ : ∃ y : E, y ∉ U b := by
        by_contra hall
        push Not at hall
        exact hU b (Finset.mem_insert_self b s) (Submodule.eq_top_iff'.mpr hall)
      have hbad : ∀ i ∈ s, Set.Subsingleton {t : ℝ | x + t • y ∈ U i} := by
        intro i hi t₁ ht₁ t₂ ht₂
        by_contra hne_t
        have hdiff : (t₁ - t₂) • y ∈ U i := by
          have h1 : (x + t₁ • y) - (x + t₂ • y) ∈ U i := (U i).sub_mem ht₁ ht₂
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at h1
        have hyi : y ∈ U i := by
          have h2 := (U i).smul_mem (t₁ - t₂)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne_t), one_smul] at h2
        exact hx i hi (by simpa using (U i).sub_mem ht₁ ((U i).smul_mem t₁ hyi))
      have hfin : (insert (0 : ℝ) (⋃ i ∈ s, {t : ℝ | x + t • y ∈ U i})).Finite :=
        (s.finite_toSet.biUnion fun i hi ↦ (hbad i hi).finite).insert 0
      obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hfin).nonempty
      rw [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_iUnion, not_or] at ht
      refine ⟨x + t • y, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with hib | his
      · subst hib
        intro hmem
        have hy' := (U i).smul_mem t⁻¹ (by simpa using (U i).sub_mem hmem hxb)
        rw [smul_smul, inv_mul_cancel₀ ht.2.1, one_smul] at hy'
        exact hy hy'
      · exact fun hmem ↦ ht.2.2 ⟨i, Set.mem_iUnion.mpr ⟨his, hmem⟩⟩

private theorem exists_stabilizer_eq_pointwiseStabilizer
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) [Finite G] (V : Submodule ℝ W) :
    ∃ p ∈ V, ∀ g ∈ G, (g p = p ↔ ∀ v ∈ V, g v = v) := by
  classical
  have instFin : Fintype G := Fintype.ofFinite G
  let s : Finset G := Finset.univ.filter fun g : G ↦ ¬ ∀ v ∈ V, g.1 v = v
  let U : G → Submodule ℝ V := fun g ↦
    { carrier := {x : V | g.1 x.1 = x.1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by change g.1 (a.1 + b.1) = a.1 + b.1; rw [g.1.map_add, ha, hb]
      smul_mem' := fun (c : ℝ) {a} ha ↦ by
        change g.1 (c • a.1) = c • a.1
        rw [g.1.map_smul, ha] }
  have hU : ∀ g ∈ s, U g ≠ ⊤ := fun g hg htop ↦
    (Finset.mem_filter.mp hg).2 fun v hv ↦ by
      have hmem : (⟨v, hv⟩ : V) ∈ U g := htop.symm ▸ Submodule.mem_top
      exact hmem
  obtain ⟨p, hp⟩ := exists_notMem_finset_submodule_real s U hU
  refine ⟨p.1, p.2, fun g hgG ↦ ⟨fun hgp v hv ↦ ?_, fun hfix ↦ hfix p.1 p.2⟩⟩
  by_contra hnot
  exact hp ⟨g, hgG⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hnot (h v hv)⟩) hgp

/-- Orthogonal-complement distortion inequality (`Corollary \ref{thm.wednesday}`, inequality part):
for a finite subgroup $G \le \mathrm{O}(W)$ of a finite-dimensional real inner product space $W$ and
any subspace $V \le W$ with pointwise stabilizer $G_V$,
$c_2(V^\perp / G_V) = c_2(W / G_V) \le c_2(W / G)$. -/
theorem hilbertDistortion_orthogonalComplement_stabilizer_le
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) [Finite G] (V : Submodule ℝ W) :
    let _ : SMul (pointwiseStabilizer G V) W := ⟨fun g w ↦ g.1 w⟩
    let _ : MulAction (pointwiseStabilizer G V) W :=
      { one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    let _ : IsIsometricSMul (pointwiseStabilizer G V) W :=
      { isometry_smul := fun g ↦ g.1.isometry }
    let _ : SMul G W := ⟨fun g w ↦ g.1 w⟩
    let _ : MulAction G W := { one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    let _ : IsIsometricSMul G W := { isometry_smul := fun g ↦ g.1.isometry }
    hilbertDistortion (MulAction.orbitRel.Quotient (pointwiseStabilizer G V) W) ≤
      hilbertDistortion (MulAction.orbitRel.Quotient G W) := by
  let _ : SMul (pointwiseStabilizer G V) W := ⟨fun g w ↦ g.1 w⟩
  let _ : MulAction (pointwiseStabilizer G V) W :=
    { one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let _ : IsIsometricSMul (pointwiseStabilizer G V) W :=
    { isometry_smul := fun g ↦ g.1.isometry }
  let _ : SMul G W := ⟨fun g w ↦ g.1 w⟩
  let _ : MulAction G W := { one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let _ : IsIsometricSMul G W := { isometry_smul := fun g ↦ g.1.isometry }
  obtain ⟨p, -, hp⟩ := exists_stabilizer_eq_pointwiseStabilizer G V
  let ρ : G →* TauCeti.Isom 𝓘(ℝ, W) W :=
    { toFun := fun g ↦
        { toDiffeomorph := g.1.toContinuousLinearEquiv.toDiffeomorph
          inner_mfderiv' := fun x v w ↦ by
            have hmf : mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) g.1 x = g.1.toContinuousLinearMap :=
              g.1.toContinuousLinearEquiv.toContinuousLinearMap.hasMFDerivAt.mfderiv
            change ⟪mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) g.1 x v, mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) g.1 x w⟫_ℝ =
              ⟪v, w⟫_ℝ
            rw [hmf]
            exact g.1.inner_map_map v w }
      map_one' := by
        ext x
        change ((1 : W ≃ₗᵢ[ℝ] W) x) = (1 : TauCeti.Isom 𝓘(ℝ, W) W) x
        rw [TauCeti.RiemannianIsometry.one_apply]
        rfl
      map_mul' := fun g₁ g₂ ↦ by
        ext x
        change ((g₁.1 * g₂.1) x) = ((_ : TauCeti.Isom 𝓘(ℝ, W) W) * _) x
        rw [TauCeti.RiemannianIsometry.mul_apply]
        rfl }
  have hw : MulAction.IsWandering G W := MulAction.isWandering_of_finite (G := G) (X := W)
  have hiso := hilbertDistortion_tangentSpace_stabilizer_le ρ (fun _ _ ↦ rfl) hw p
  let eGV : IsotropySubgroup ρ p ≃* pointwiseStabilizer G V :=
    { toFun := fun g ↦ ⟨g.1.1, g.1.2, (hp g.1.1 g.1.2).mp g.2⟩
      invFun := fun g ↦ ⟨⟨g.1, g.2.1⟩, (hp g.1 g.2.1).mpr g.2.2⟩
      left_inv := fun g ↦ Subtype.ext rfl
      right_inv := fun g ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  let eW : TangentSpace 𝓘(ℝ, W) p ≃ᵢ W :=
    { toEquiv := Equiv.refl W
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
        rfl }
  have heq_W : ∀ (g : IsotropySubgroup ρ p) (v : TangentSpace 𝓘(ℝ, W) p),
      eW (g • v) = eGV g • eW v := fun g v ↦ by
    change ((ρ g.1).isotropyLinearIsometryEquiv g.2 v : W) = g.1.1 (v : W)
    refine eq_of_heq ((TauCeti.RiemannianIsometry.isotropyLinearIsometryEquiv_heq
      (ρ g.1) g.2 v).trans ?_)
    have hmf : mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) (ρ g.1) p = g.1.1.toContinuousLinearMap :=
      g.1.1.toContinuousLinearEquiv.toContinuousLinearMap.hasMFDerivAt.mfderiv
    change HEq ((mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) (ρ g.1) p) v) (g.1.1 (v : W))
    rw [hmf]; exact HEq.refl (g.1.1 (v : W))
  have h1 : hilbertDistortion (MulAction.orbitRel.Quotient (pointwiseStabilizer G V) W) =
      hilbertDistortion (MulAction.orbitRel.Quotient (IsotropySubgroup ρ p)
        (TangentSpace 𝓘(ℝ, W) p)) :=
    (hilbertDistortion_orbitRelQuotient_eq_of_equivariant eGV eW heq_W).symm
  convert h1.trans_le hiso

end PointwiseStabilizer

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the integer translation action `ℤ ↷ ℝ` is wandering. -/
theorem isWandering_int_real :
    @MulAction.IsWandering (Multiplicative ℤ) ℝ _ _
      ({ smul := fun n x ↦ ((Multiplicative.toAdd n : ℤ) : ℝ) + x
         one_smul := fun x ↦ by
           change ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) + x = x; simp
         mul_smul := fun m n x ↦ by
           change ((Multiplicative.toAdd (m * n) : ℤ) : ℝ) + x =
             ((Multiplicative.toAdd m : ℤ) : ℝ) + (((Multiplicative.toAdd n : ℤ) : ℝ) + x)
           rw [toAdd_mul, Int.cast_add, add_assoc] } :
        MulAction (Multiplicative ℤ) ℝ) := by
  let instMul : MulAction (Multiplicative ℤ) ℝ :=
    { smul := fun n x ↦ ((Multiplicative.toAdd n : ℤ) : ℝ) + x
      one_smul := fun x ↦ by
        change ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) + x = x; simp
      mul_smul := fun m n x ↦ by
        change ((Multiplicative.toAdd (m * n) : ℤ) : ℝ) + x =
          ((Multiplicative.toAdd m : ℤ) : ℝ) + (((Multiplicative.toAdd n : ℤ) : ℝ) + x)
        rw [toAdd_mul, Int.cast_add, add_assoc] }
  rw [@MulAction.isWandering_iff (Multiplicative ℤ) ℝ _ _ instMul]
  intro p
  refine ⟨Metric.ball p (1 / 4), Metric.isOpen_ball, Metric.mem_ball_self (by norm_num), ?_⟩
  have hfin : (Multiplicative.toAdd ⁻¹' (Set.Icc (-1 : ℤ) 1)).Finite :=
    (Set.finite_Icc (-1 : ℤ) 1).preimage
      (fun a _ b _ (h : Multiplicative.toAdd a = Multiplicative.toAdd b) ↦
        Multiplicative.toAdd.injective h)
  refine hfin.subset ?_
  intro n hn
  obtain ⟨y, ⟨x, hx, hxy⟩, hy⟩ := Set.nonempty_iff_ne_empty.mpr hn
  change ((Multiplicative.toAdd n : ℤ) : ℝ) + x = y at hxy; rw [← hxy] at hy
  rw [Metric.mem_ball, Real.dist_eq] at hx hy
  have hcast : |((Multiplicative.toAdd n : ℤ) : ℝ)| < 1 := by
    calc |((Multiplicative.toAdd n : ℤ) : ℝ)|
        = |((((Multiplicative.toAdd n : ℤ) : ℝ) + x) - p) - (x - p)| := by ring_nf
      _ ≤ |(((Multiplicative.toAdd n : ℤ) : ℝ) + x) - p| + |x - p| := abs_sub _ _
      _ < 1 / 4 + 1 / 4 := add_lt_add hy hx
      _ < 1 := by norm_num
  have hint : |Multiplicative.toAdd n| < 1 := by exact_mod_cast hcast
  rw [Set.mem_preimage, Set.mem_Icc]
  exact (abs_lt.mp hint).imp le_of_lt le_of_lt

/-- Negative witness: the multiplicative action `ℝˣ ↷ ℝ` is not wandering at `0`. -/
theorem not_isWandering_multiplicative_real : ¬ MulAction.IsWandering ℝˣ ℝ := by
  rw [MulAction.isWandering_iff]
  push Not
  refine ⟨0, fun U hU h0U ↦ ?_⟩
  have hinj : Function.Injective (fun n : ℕ ↦ Units.mk0 ((n : ℝ) + 1) (by positivity)) := by
    intro a b hab
    have h1 : ((a : ℝ) + 1) = (b : ℝ) + 1 := congrArg Units.val hab
    have h2 : (a : ℝ) = (b : ℝ) := by linarith
    exact Nat.cast_injective h2
  refine Set.infinite_of_injective_forall_mem hinj fun n ↦ ?_
  refine ⟨0, ⟨0, h0U, ?_⟩, ?_⟩
  · change (((n : ℝ) + 1) * (0 : ℝ)) = 0
    ring
  · simpa using h0U

open scoped PaperLib.MulAction in
/-- Positive isotropy witness: for the sign-flip action `ℤˣ ↷ ℝ` fixing `0`,
`c_2(T_0 ℝ / G_0) = 1 = c_2(ℝ / ℤˣ)`. -/
theorem isotropy_euclidean_reflection_witness :
    let ρ : ℤˣ →* TauCeti.Isom 𝓘(ℝ, ℝ) ℝ :=
      { toFun := fun u ↦
          let e : ℝ ≃ₗᵢ[ℝ] ℝ :=
            { toFun := fun x ↦ ((u : ℤ) : ℝ) * x
              invFun := fun x ↦ (((u⁻¹ : ℤˣ) : ℤ) : ℝ) * x
              left_inv := fun x ↦ by
                rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
              right_inv := fun x ↦ by
                rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
              map_add' := fun x y ↦ mul_add _ x y
              map_smul' := fun r x ↦ by change ((u : ℤ) : ℝ) * (r * x) = r * _; ring
              norm_map' := fun x ↦ by
                change |((u : ℤ) : ℝ) * x| = |x|
                rcases Int.units_eq_one_or u with rfl | rfl <;> simp }
          { toDiffeomorph := e.toContinuousLinearEquiv.toDiffeomorph
            inner_mfderiv' := fun x v w ↦ by
              have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) e x = e.toContinuousLinearMap :=
                e.toContinuousLinearEquiv.toContinuousLinearMap.hasMFDerivAt.mfderiv
              change ⟪mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) e x v, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) e x w⟫_ℝ =
                ⟪v, w⟫_ℝ
              rw [hmf]; exact e.inner_map_map v w }
        map_one' := by
          ext x; change ((1 : ℤ) : ℝ) * x = (1 : TauCeti.Isom 𝓘(ℝ, ℝ) ℝ) x
          rw [TauCeti.RiemannianIsometry.one_apply]; simp
        map_mul' := fun u v ↦ by
          ext x; change (((u * v : ℤˣ) : ℤ) : ℝ) * x = ((_ : TauCeti.Isom 𝓘(ℝ, ℝ) ℝ) * _) x
          rw [TauCeti.RiemannianIsometry.mul_apply]
          change (((u * v : ℤˣ) : ℤ) : ℝ) * x = ((u : ℤ) : ℝ) * (((v : ℤ) : ℝ) * x)
          rw [Units.val_mul, Int.cast_mul, mul_assoc] }
    hilbertDistortion (MulAction.orbitRel.Quotient (IsotropySubgroup ρ (0 : ℝ))
      (TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) = 1 ∧
      hilbertDistortion (MulAction.orbitRel.Quotient ℤˣ ℝ) = 1 := by
  intro ρ
  refine ⟨le_antisymm ?_ (one_le_hilbertDistortion _),
    hilbertDistortion_orbitRelQuotient_units_int_real⟩
  calc
    hilbertDistortion (MulAction.orbitRel.Quotient (IsotropySubgroup ρ (0 : ℝ))
        (TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)))
      ≤ hilbertDistortion (MulAction.orbitRel.Quotient ℤˣ ℝ) :=
        hilbertDistortion_tangentSpace_stabilizer_le ρ (fun u x ↦ by
          change u • x = (((u : ℤ) : ℝ) * x); rw [Units.smul_def, zsmul_eq_mul])
          (MulAction.isWandering_of_finite (G := ℤˣ) (X := ℝ)) (0 : ℝ)
    _ = 1 := hilbertDistortion_orbitRelQuotient_units_int_real

end Witnesses

end Metric
