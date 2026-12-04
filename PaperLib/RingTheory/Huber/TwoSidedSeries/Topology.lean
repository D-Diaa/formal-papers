module

public import PaperLib.RingTheory.Huber.TwoSidedSeries.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Bases
public import TauCeti.RingTheory.Huber.PowerBounded

import Mathlib.Topology.Algebra.Algebra
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution
import TauCeti.Topology.Algebra.Nonarchimedean.Absorption

/-!
# Two-Sided Restricted Laurent Series: Uniform-Convergence Topology

For a complete Hausdorff nonarchimedean commutative ring `A`, this module equips the `A`-algebra
`twoSidedRestrictedSubmodule A A` of two-sided restricted Laurent series `A⟨X, X⁻¹⟩` with its
uniform-convergence nonarchimedean ring topology, generated at `0` by the additive subgroups
`W⟨X, X⁻¹⟩ = {f ∈ A⟨X, X⁻¹⟩ | ∀ n : ℤ, f n ∈ W}` as `W` ranges over open additive subgroups of `A`.
It proves that `A⟨X, X⁻¹⟩` is complete and Hausdorff, that the structure map `A →+* A⟨X, X⁻¹⟩` and
degree-reversal involution `σ` are continuous, that `X` and `X⁻¹` are power-bounded, and that
finite Laurent polynomials are dense in `A⟨X, X⁻¹⟩`.

## Main declarations

* `TauCeti.Huber.twoSidedNhd`, `TauCeti.Huber.twoSidedNhd_subgroups_basis`,
  `TauCeti.Huber.twoSidedTopology`, `TauCeti.Huber.twoSidedUniformSpace`,
  `TauCeti.Huber.hasBasis_nhds_zero_twoSidedTopology`: basic neighbourhoods `W⟨X, X⁻¹⟩` and the
  uniform-convergence ring topology and uniformity on `A⟨X, X⁻¹⟩`.
* `TauCeti.Huber.t0Space_twoSidedRestrictedSubmodule`,
  `TauCeti.Huber.completeSpace_twoSidedRestrictedSubmodule`: Hausdorffness and completeness of
  `A⟨X, X⁻¹⟩`.
* `TauCeti.Huber.continuous_algebraMap_twoSidedRestrictedSubmodule`,
  `TauCeti.Huber.continuous_twoSidedInvolutionAlgEquiv`,
  `TauCeti.Huber.twoSidedInvolutionHomeomorph`: continuity of the structure map and involution.
* `TauCeti.Huber.isBounded_range_twoSidedXUnit_zpow`, `TauCeti.Huber.isPowerBounded_twoSidedX`,
  `TauCeti.Huber.isPowerBounded_twoSidedXInv`: power-boundedness of `X` and `X⁻¹`.
* `TauCeti.Huber.dense_laurentPolynomials_twoSidedRestrictedSubmodule`,
  `TauCeti.Huber.twoSidedRestrictedSubmodule_ringHom_ext_of_continuous`,
  `TauCeti.Huber.instNontrivial_twoSidedRestrictedSubmodule`: density of finite Laurent polynomials,
  continuous ring-homomorphism extensionality, and nontriviality.
-/

public section

open Filter Pointwise Topology

namespace TauCeti.Huber

/-! ### Uniform-convergence topology on `A⟨X, X⁻¹⟩` -/

section UniformConvergenceTopology

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [NonarchimedeanRing A] [CompleteSpace A] [T0Space A]

/-- For an additive subgroup `W ⊆ A`, `twoSidedNhd W` is the additive subgroup `W⟨X, X⁻¹⟩` of
two-sided restricted series all of whose coefficients lie in `W`. -/
def twoSidedNhd (W : AddSubgroup A) : AddSubgroup (twoSidedRestrictedSubmodule A A) where
  carrier := {f | ∀ n : ℤ, (f : ℤ → A) n ∈ W}
  add_mem' hf hg n := W.add_mem (hf n) (hg n)
  zero_mem' _ := W.zero_mem
  neg_mem' hf n := W.neg_mem (hf n)

/-- Unfolding equation for the underlying set of `twoSidedNhd W`. -/
theorem twoSidedNhd_def (W : AddSubgroup A) :
    (twoSidedNhd W : Set (twoSidedRestrictedSubmodule A A)) =
      {f : twoSidedRestrictedSubmodule A A | ∀ n : ℤ, (f : ℤ → A) n ∈ W} := (rfl)

/-- A two-sided restricted series lies in `twoSidedNhd W` if and only if every coefficient lies in
`W`. -/
@[simp]
theorem mem_twoSidedNhd {W : AddSubgroup A} {f : twoSidedRestrictedSubmodule A A} :
    f ∈ twoSidedNhd W ↔ ∀ n : ℤ, (f : ℤ → A) n ∈ W := (Iff.rfl)

/-- Monotonicity of `twoSidedNhd` with respect to subgroup inclusion. -/
theorem twoSidedNhd_mono {V W : AddSubgroup A} (h : V ≤ W) :
    twoSidedNhd V ≤ twoSidedNhd W :=
  fun _ hf n ↦ h (hf n)

/-- `twoSidedNhd` preserves binary intersections of additive subgroups. -/
@[simp]
theorem twoSidedNhd_inf (V W : AddSubgroup A) :
    twoSidedNhd (V ⊓ W) = twoSidedNhd V ⊓ twoSidedNhd W := by
  ext f
  simp [forall_and]

/-- `twoSidedNhd` of the trivial subgroup `⊥` is `⊥`. -/
@[simp]
theorem twoSidedNhd_bot : twoSidedNhd (⊥ : AddSubgroup A) = ⊥ := by
  ext f
  simp only [mem_twoSidedNhd, AddSubgroup.mem_bot]
  exact ⟨fun h ↦ Subtype.ext (funext h), fun h n ↦ by simp [h]⟩

/-- A Laurent monomial `a · Xⁿ` belongs to `twoSidedNhd W` if and only if `a ∈ W`. -/
theorem twoSidedMonomial_mem_twoSidedNhd {W : AddSubgroup A} {n : ℤ} {a : A} :
    twoSidedMonomial n a ∈ twoSidedNhd W ↔ a ∈ W := by
  classical
  rw [mem_twoSidedNhd]
  refine ⟨fun h ↦ by simpa using h n, fun ha m ↦ ?_⟩
  rw [coe_twoSidedMonomial, Pi.single_apply]
  split_ifs with hm
  · exact ha
  · exact W.zero_mem

/-- A constant series `algebraMap A _ a` belongs to `twoSidedNhd W` if and only if `a ∈ W`. -/
theorem algebraMap_mem_twoSidedNhd {W : AddSubgroup A} {a : A} :
    algebraMap A (twoSidedRestrictedSubmodule A A) a ∈ twoSidedNhd W ↔ a ∈ W := by
  rw [← twoSidedMonomial_zero_left, twoSidedMonomial_mem_twoSidedNhd]

/-- If `V * V ⊆ W` for an open additive subgroup `W ⊆ A`, then `twoSidedNhd V` multiplies into
`twoSidedNhd W`. -/
theorem mul_mem_twoSidedNhd {V : AddSubgroup A} {W : OpenAddSubgroup A}
    (hVW : (V : Set A) * (V : Set A) ⊆ (W : Set A))
    {f g : twoSidedRestrictedSubmodule A A} (hf : f ∈ twoSidedNhd V)
    (hg : g ∈ twoSidedNhd V) : f * g ∈ twoSidedNhd W.toAddSubgroup := by
  intro n
  rw [coe_mul_twoSidedRestrictedSubmodule, DiscreteConvolution.addRingConvolution_eq_tsum_sub]
  exact tsum_mem (S := OpenAddSubgroup A) (s := W) W.isClosed fun y ↦
    hVW (Set.mul_mem_mul (hf (n - y)) (hg y))

/-- For any fixed `f ∈ A⟨X, X⁻¹⟩` and open additive subgroup `W ⊆ A`, there exists an open additive
subgroup `V ⊆ A` such that `f * twoSidedNhd V ⊆ twoSidedNhd W`. -/
theorem exists_twoSidedNhd_mul_mem (f : twoSidedRestrictedSubmodule A A) (W : OpenAddSubgroup A) :
    ∃ V : OpenAddSubgroup A, ∀ g : twoSidedRestrictedSubmodule A A,
      g ∈ twoSidedNhd V.toAddSubgroup → f * g ∈ twoSidedNhd W.toAddSubgroup := by
  classical
  obtain ⟨W₁, hW₁⟩ := NonarchimedeanRing.mul_subset W
  have hfin := (mem_twoSidedRestrictedSubmodule_iff_finite_notMem.mp f.2) W₁
  obtain ⟨Z, hZ⟩ := NonarchimedeanAddGroup.exists_openAddSubgroup_forall_mul_mem
    hfin.toFinset (fun i ↦ (f : ℤ → A) i) (fun _ ↦ (W : Set A))
    (fun _ _ ↦ W.isOpen.mem_nhds W.zero_mem)
  refine ⟨W₁ ⊓ Z, fun g hg n ↦ ?_⟩
  rw [coe_mul_twoSidedRestrictedSubmodule, DiscreteConvolution.addRingConvolution_eq_tsum_sub]
  refine tsum_mem (S := OpenAddSubgroup A) (s := W) W.isClosed fun y ↦ ?_
  by_cases hi : (f : ℤ → A) (n - y) ∈ (W₁ : Set A)
  · exact hW₁ (Set.mul_mem_mul hi (hg y).1)
  · exact hZ (n - y) (hfin.mem_toFinset.mpr hi) _ (hg y).2

/-- The subgroups `W⟨X, X⁻¹⟩`, indexed by open additive subgroups `W` of `A`, form a
`RingSubgroupsBasis` on `twoSidedRestrictedSubmodule A A`. -/
theorem twoSidedNhd_subgroups_basis :
    RingSubgroupsBasis fun W : OpenAddSubgroup A ↦ twoSidedNhd W.toAddSubgroup :=
  .of_comm _
    (fun U V ↦ ⟨U ⊓ V, le_inf (twoSidedNhd_mono inf_le_left) (twoSidedNhd_mono inf_le_right)⟩)
    (fun W ↦ by
      obtain ⟨V, hV⟩ := NonarchimedeanRing.mul_subset W
      exact ⟨V, by rintro _ ⟨f, hf, g, hg, rfl⟩; exact mul_mem_twoSidedNhd hV hf hg⟩)
    (fun f W ↦ by
      obtain ⟨V, hV⟩ := exists_twoSidedNhd_mul_mem f W
      exact ⟨V, fun g hg ↦ hV g hg⟩)

/-- The uniform-convergence topology on `twoSidedRestrictedSubmodule A A`, generated at `0` by the
additive subgroups `W⟨X, X⁻¹⟩` as `W` ranges over open additive subgroups of `A` (scoped under
`TwoSidedSeries` at priority `2000` so it overrides the ambient product-subtype topology only when
`open scoped TwoSidedSeries` is active). -/
@[expose, instance_reducible]
noncomputable def twoSidedTopology :
    TopologicalSpace (twoSidedRestrictedSubmodule A A) :=
  twoSidedNhd_subgroups_basis.topology

scoped[TwoSidedSeries] attribute [instance 2000] TauCeti.Huber.twoSidedTopology
open scoped TwoSidedSeries

/-- The additive-group uniformity on `twoSidedRestrictedSubmodule A A` associated with the
uniform-convergence topology `twoSidedTopology`. -/
@[expose, instance_reducible]
noncomputable def twoSidedUniformSpace :
    UniformSpace (twoSidedRestrictedSubmodule A A) :=
  IsTopologicalAddGroup.rightUniformSpace (twoSidedRestrictedSubmodule A A)

scoped[TwoSidedSeries] attribute [instance 2000] TauCeti.Huber.twoSidedUniformSpace

/-- The subgroups `W⟨X, X⁻¹⟩` form a neighbourhood basis of `0` in `A⟨X, X⁻¹⟩`. -/
theorem hasBasis_nhds_zero_twoSidedTopology :
    (𝓝 (0 : twoSidedRestrictedSubmodule A A)).HasBasis (fun _ : OpenAddSubgroup A ↦ True)
      fun W ↦ (twoSidedNhd W.toAddSubgroup : Set (twoSidedRestrictedSubmodule A A)) :=
  twoSidedNhd_subgroups_basis.hasBasis_nhds_zero

/-- `A⟨X, X⁻¹⟩` is a topological ring under the uniform-convergence topology. -/
theorem isTopologicalRing_twoSidedTopology :
    IsTopologicalRing (twoSidedRestrictedSubmodule A A) :=
  twoSidedNhd_subgroups_basis.toRingFilterBasis.isTopologicalRing

scoped[TwoSidedSeries] attribute [instance] TauCeti.Huber.isTopologicalRing_twoSidedTopology

/-- `A⟨X, X⁻¹⟩` is a nonarchimedean ring under the uniform-convergence topology. -/
theorem nonarchimedeanRing_twoSidedTopology :
    NonarchimedeanRing (twoSidedRestrictedSubmodule A A) :=
  twoSidedNhd_subgroups_basis.nonarchimedean

scoped[TwoSidedSeries] attribute [instance] TauCeti.Huber.nonarchimedeanRing_twoSidedTopology

/-- `A⟨X, X⁻¹⟩` is a uniform additive group for its additive-group uniformity. -/
theorem isUniformAddGroup_twoSidedUniformSpace :
    IsUniformAddGroup (twoSidedRestrictedSubmodule A A) :=
  isUniformAddGroup_of_addCommGroup

scoped[TwoSidedSeries] attribute [instance] TauCeti.Huber.isUniformAddGroup_twoSidedUniformSpace

/-- Each basic subgroup `W⟨X, X⁻¹⟩` is open in `A⟨X, X⁻¹⟩` when `W` is open in `A`. -/
theorem isOpen_twoSidedNhd {W : AddSubgroup A} (hW : IsOpen (W : Set A)) :
    IsOpen (twoSidedNhd W : Set (twoSidedRestrictedSubmodule A A)) :=
  (twoSidedNhd_subgroups_basis.openAddSubgroup ⟨W, hW⟩).isOpen'

/-- For each degree `n ∈ ℤ`, the `n`-th coefficient projection `A⟨X, X⁻¹⟩ → A` is continuous. -/
theorem continuous_coeff_twoSidedRestrictedSubmodule (n : ℤ) :
    Continuous fun f : twoSidedRestrictedSubmodule A A ↦ (f : ℤ → A) n := by
  refine continuous_of_continuousAt_zero (AddMonoidHom.mk'
    (fun f : twoSidedRestrictedSubmodule A A ↦ (f : ℤ → A) n) fun _ _ ↦ rfl) ?_
  rw [ContinuousAt, AddMonoidHom.mk'_apply, Submodule.coe_zero, Pi.zero_apply,
    hasBasis_nhds_zero_twoSidedTopology.tendsto_left_iff]
  intro V hV
  obtain ⟨W, hWV⟩ := NonarchimedeanAddGroup.is_nonarchimedean V hV
  exact ⟨W, trivial, fun f hf ↦ hWV (mem_twoSidedNhd.mp hf n)⟩

/-- For each degree `n ∈ ℤ`, the `n`-th coefficient projection `A⟨X, X⁻¹⟩ → A` is uniformly
continuous. -/
theorem uniformContinuous_coeff_twoSidedRestrictedSubmodule (n : ℤ) :
    UniformContinuous fun f : twoSidedRestrictedSubmodule A A ↦ (f : ℤ → A) n :=
  uniformContinuous_addMonoidHom_of_continuous (f := AddMonoidHom.mk'
    (fun f : twoSidedRestrictedSubmodule A A ↦ (f : ℤ → A) n) fun _ _ ↦ rfl)
    (continuous_coeff_twoSidedRestrictedSubmodule n)

/-- `A⟨X, X⁻¹⟩` is separated (`T0Space`, hence `T2Space` and `T3Space`) over a complete separated
nonarchimedean commutative ring `A`. -/
theorem t0Space_twoSidedRestrictedSubmodule :
    T0Space (twoSidedRestrictedSubmodule A A) :=
  t0Space_of_injective_of_continuous
    (f := fun (f : twoSidedRestrictedSubmodule A A) (n : ℤ) ↦ (f : ℤ → A) n)
    Subtype.val_injective
    (continuous_pi continuous_coeff_twoSidedRestrictedSubmodule)

scoped[TwoSidedSeries] attribute [instance 2000]
  TauCeti.Huber.t0Space_twoSidedRestrictedSubmodule

private theorem exists_mem_forall_sub_mem_twoSidedNhd
    {F : Filter (twoSidedRestrictedSubmodule A A)} (hF : Cauchy F) (W : OpenAddSubgroup A) :
    ∃ M ∈ F, ∀ x ∈ M, ∀ y ∈ M, y - x ∈ twoSidedNhd W.toAddSubgroup := by
  have hent : {p : twoSidedRestrictedSubmodule A A × twoSidedRestrictedSubmodule A A |
      p.2 - p.1 ∈ twoSidedNhd W.toAddSubgroup} ∈ uniformity (twoSidedRestrictedSubmodule A A) := by
    rw [uniformity_eq_comap_nhds_zero]
    exact Filter.mem_comap.mpr ⟨twoSidedNhd W.toAddSubgroup,
      hasBasis_nhds_zero_twoSidedTopology.mem_of_mem (i := W) trivial, fun _ h ↦ h⟩
  obtain ⟨M, hMF, hM⟩ := Filter.mem_prod_self_iff.mp (hF.2 hent)
  exact ⟨M, hMF, fun x hx y hy ↦ hM (Set.mk_mem_prod hx hy)⟩

private theorem exists_mem_forall_coeff_sub_mem_twoSided
    {F : Filter (twoSidedRestrictedSubmodule A A)} (hF : Cauchy F)
    {a : ℤ → A} (ha : ∀ n : ℤ, Tendsto (fun f : twoSidedRestrictedSubmodule A A ↦ (f : ℤ → A) n)
      F (𝓝 (a n)))
    (W : OpenAddSubgroup A) :
    ∃ M ∈ F, ∀ f ∈ M, ∀ n : ℤ, (f : ℤ → A) n - a n ∈ W.toAddSubgroup := by
  have : F.NeBot := hF.1
  obtain ⟨M, hMF, hM⟩ := exists_mem_forall_sub_mem_twoSidedNhd hF W
  refine ⟨M, hMF, fun f hf n ↦ ?_⟩
  have h : a n - (f : ℤ → A) n ∈ W.toAddSubgroup :=
    W.isClosed.mem_of_tendsto (Tendsto.sub (ha n) tendsto_const_nhds)
      (eventually_of_mem hMF fun f' hf' ↦ mem_twoSidedNhd.mp (hM f hf f' hf') n)
  simpa only [neg_sub] using W.toAddSubgroup.neg_mem h

/-- `A⟨X, X⁻¹⟩` is complete over a complete separated nonarchimedean commutative ring `A`. -/
theorem completeSpace_twoSidedRestrictedSubmodule :
    CompleteSpace (twoSidedRestrictedSubmodule A A) := by
  refine ⟨fun {F} hF ↦ ?_⟩
  choose a ha using fun n ↦
    CompleteSpace.complete (hF.map (uniformContinuous_coeff_twoSidedRestrictedSubmodule n))
  have hres : a ∈ twoSidedRestrictedSubmodule A A := by
    rw [mem_twoSidedRestrictedSubmodule_iff_finite_notMem]
    intro W
    obtain ⟨M, hMF, hM⟩ := exists_mem_forall_coeff_sub_mem_twoSided hF ha W
    obtain ⟨g, hg⟩ := hF.1.nonempty_of_mem hMF
    refine ((mem_twoSidedRestrictedSubmodule_iff_finite_notMem.mp g.2) W).subset fun n hn ↦ ?_
    intro hgn
    have hgn' : (g : ℤ → A) n ∈ W.toAddSubgroup := hgn
    have han : a n ∈ W.toAddSubgroup := by
      simpa only [sub_sub_cancel] using W.toAddSubgroup.sub_mem hgn' (hM g hg n)
    exact hn han
  refine ⟨⟨a, hres⟩, ?_⟩
  rw [← tendsto_id', ← tendsto_sub_nhds_zero_iff,
    hasBasis_nhds_zero_twoSidedTopology.tendsto_right_iff]
  intro W _
  obtain ⟨M, hMF, hM⟩ := exists_mem_forall_coeff_sub_mem_twoSided hF ha W
  filter_upwards [hMF] with f hf
  exact mem_twoSidedNhd.mpr (hM f hf)

scoped[TwoSidedSeries] attribute [instance 2000]
  TauCeti.Huber.completeSpace_twoSidedRestrictedSubmodule

/-- The canonical structure homomorphism `A →+* A⟨X, X⁻¹⟩` is continuous. -/
theorem continuous_algebraMap_twoSidedRestrictedSubmodule :
    Continuous (algebraMap A (twoSidedRestrictedSubmodule A A)) := by
  refine continuous_of_continuousAt_zero (algebraMap A (twoSidedRestrictedSubmodule A A)) ?_
  rw [ContinuousAt, map_zero, hasBasis_nhds_zero_twoSidedTopology.tendsto_right_iff]
  intro W _
  filter_upwards [W.isOpen.mem_nhds W.zero_mem] with a ha
  exact algebraMap_mem_twoSidedNhd.mpr ha

/-- Scalar multiplication by `A` on `A⟨X, X⁻¹⟩` is jointly continuous. -/
theorem continuousSMul_twoSidedRestrictedSubmodule :
    ContinuousSMul A (twoSidedRestrictedSubmodule A A) :=
  continuousSMul_of_algebraMap _ _ continuous_algebraMap_twoSidedRestrictedSubmodule

scoped[TwoSidedSeries] attribute [instance]
  TauCeti.Huber.continuousSMul_twoSidedRestrictedSubmodule

/-- Scalar multiplication by fixed elements of `A` on `A⟨X, X⁻¹⟩` is uniformly continuous. -/
theorem uniformContinuousConstSMul_twoSidedRestrictedSubmodule :
    UniformContinuousConstSMul A (twoSidedRestrictedSubmodule A A) :=
  uniformContinuousConstSMul_of_continuousConstSMul _ _

scoped[TwoSidedSeries] attribute [instance]
  TauCeti.Huber.uniformContinuousConstSMul_twoSidedRestrictedSubmodule

/-- The degree-reversal involution `σ` on `A⟨X, X⁻¹⟩` is continuous. -/
theorem continuous_twoSidedInvolutionAlgEquiv :
    Continuous (twoSidedInvolutionAlgEquiv A) := by
  refine continuous_of_continuousAt_zero (twoSidedInvolutionAlgEquiv A).toRingHom ?_
  rw [ContinuousAt, map_zero, hasBasis_nhds_zero_twoSidedTopology.tendsto_iff
    hasBasis_nhds_zero_twoSidedTopology]
  refine fun W _ ↦ ⟨W, trivial, fun f hf n ↦ ?_⟩
  change (twoSidedInvolutionAlgEquiv A f : ℤ → A) n ∈ W.toAddSubgroup
  rw [coe_twoSidedInvolutionAlgEquiv_apply]
  exact hf (-n)

variable (A) in
/-- The degree-reversal involution `σ` bundled as a self-inverse homeomorphism of `A⟨X, X⁻¹⟩`. -/
noncomputable def twoSidedInvolutionHomeomorph :
    twoSidedRestrictedSubmodule A A ≃ₜ twoSidedRestrictedSubmodule A A where
  toEquiv := (twoSidedInvolutionAlgEquiv A).toEquiv
  continuous_toFun := continuous_twoSidedInvolutionAlgEquiv
  continuous_invFun := by
    change Continuous (twoSidedInvolutionAlgEquiv A).symm
    rw [twoSidedInvolutionAlgEquiv_symm]
    exact continuous_twoSidedInvolutionAlgEquiv

variable (A) in
/-- The underlying equivalence of `twoSidedInvolutionHomeomorph A` is that of
`twoSidedInvolutionAlgEquiv A`. -/
theorem twoSidedInvolutionHomeomorph_def :
    (twoSidedInvolutionHomeomorph A).toEquiv = (twoSidedInvolutionAlgEquiv A).toEquiv := (rfl)

/-- Pointwise evaluation of `twoSidedInvolutionHomeomorph A` agrees with
`twoSidedInvolutionAlgEquiv A`. -/
@[simp]
theorem twoSidedInvolutionHomeomorph_apply (f : twoSidedRestrictedSubmodule A A) :
    twoSidedInvolutionHomeomorph A f = twoSidedInvolutionAlgEquiv A f := (rfl)

/-- `twoSidedInvolutionHomeomorph A` is self-inverse. -/
@[simp]
theorem twoSidedInvolutionHomeomorph_symm :
    (twoSidedInvolutionHomeomorph A).symm = twoSidedInvolutionHomeomorph A :=
  Homeomorph.ext fun f ↦ by
    change (twoSidedInvolutionAlgEquiv A).symm f = twoSidedInvolutionAlgEquiv A f
    rw [twoSidedInvolutionAlgEquiv_symm]

/-- The set `{Xᵏ | k ∈ ℤ}` of all integer powers of `X` is bounded in `A⟨X, X⁻¹⟩`. -/
theorem isBounded_range_twoSidedXUnit_zpow :
    IsBounded (Set.range fun k : ℤ ↦ ((twoSidedXUnit A ^ k :
      (twoSidedRestrictedSubmodule A A)ˣ) : twoSidedRestrictedSubmodule A A)) := by
  rw [isBounded_iff]
  intro U hU
  obtain ⟨W, -, hWU⟩ := hasBasis_nhds_zero_twoSidedTopology.mem_iff.mp hU
  refine ⟨twoSidedNhd W.toAddSubgroup,
    hasBasis_nhds_zero_twoSidedTopology.mem_of_mem (i := W) trivial, ?_⟩
  rintro _ ⟨f, hf, _, ⟨k, rfl⟩, rfl⟩
  refine hWU (mem_twoSidedNhd.mpr fun n ↦ ?_)
  change (↑(f * ((twoSidedXUnit A ^ k : (twoSidedRestrictedSubmodule A A)ˣ) :
    twoSidedRestrictedSubmodule A A)) : ℤ → A) n ∈ W.toAddSubgroup
  rw [val_twoSidedXUnit_zpow, coe_mul_twoSidedMonomial_one]
  exact hf (n - k)

/-- The Laurent variable `X` is power-bounded in `A⟨X, X⁻¹⟩`. -/
theorem isPowerBounded_twoSidedX : IsPowerBounded (twoSidedX A) := by
  rw [isPowerBounded_iff]
  refine isBounded_range_twoSidedXUnit_zpow.subset ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨(k : ℤ), by simp⟩

/-- The inverse Laurent variable `X⁻¹` is power-bounded in `A⟨X, X⁻¹⟩`. -/
theorem isPowerBounded_twoSidedXInv : IsPowerBounded (twoSidedXInv A) := by
  rw [isPowerBounded_iff]
  refine isBounded_range_twoSidedXUnit_zpow.subset ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨-(k : ℤ), by simp⟩

/-- Every monomial `a Xⁿ` (`n ∈ ℤ`, `a ∈ A`) lies in the `A`-subalgebra generated by `X` and
`X⁻¹`. -/
theorem twoSidedMonomial_mem_adjoin_twoSidedX_twoSidedXInv (n : ℤ) (a : A) :
    twoSidedMonomial n a ∈ Algebra.adjoin A ({twoSidedX A, twoSidedXInv A} :
      Set (twoSidedRestrictedSubmodule A A)) := by
  have heq : twoSidedMonomial n a =
      algebraMap A (twoSidedRestrictedSubmodule A A) a *
        ((twoSidedXUnit A ^ n : (twoSidedRestrictedSubmodule A A)ˣ) :
          twoSidedRestrictedSubmodule A A) := by
    rw [← twoSidedMonomial_zero_left, val_twoSidedXUnit_zpow,
      twoSidedMonomial_mul_twoSidedMonomial, zero_add, mul_one]
  rw [heq]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) ?_
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, val_twoSidedXUnit]
    exact pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, val_twoSidedXUnit_inv]
    exact pow_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))) (k + 1)

/-- The `A`-subalgebra generated by `X` and `X⁻¹` (finite Laurent polynomials) is dense in
`A⟨X, X⁻¹⟩`. -/
theorem dense_laurentPolynomials_twoSidedRestrictedSubmodule :
    Dense (Algebra.adjoin A ({twoSidedX A, twoSidedXInv A} :
      Set (twoSidedRestrictedSubmodule A A)) : Set (twoSidedRestrictedSubmodule A A)) := by
  classical
  intro f
  rw [mem_closure_iff_nhds]
  intro t ht
  rw [← nhds_translation_add_neg f, Filter.mem_comap] at ht
  obtain ⟨V, hV, hVt⟩ := ht
  obtain ⟨W, -, hWV⟩ := hasBasis_nhds_zero_twoSidedTopology.mem_iff.mp hV
  have hfin := (mem_twoSidedRestrictedSubmodule_iff_finite_notMem.mp f.2) W
  let p : twoSidedRestrictedSubmodule A A :=
    ∑ n ∈ hfin.toFinset, twoSidedMonomial n ((f : ℤ → A) n)
  have hp_mem : p ∈ Algebra.adjoin A ({twoSidedX A, twoSidedXInv A} :
      Set (twoSidedRestrictedSubmodule A A)) :=
    sum_mem fun n _ ↦ twoSidedMonomial_mem_adjoin_twoSidedX_twoSidedXInv n ((f : ℤ → A) n)
  refine ⟨p, hVt (hWV ?_), hp_mem⟩
  change p + -f ∈ twoSidedNhd W.toAddSubgroup
  rw [← sub_eq_add_neg, mem_twoSidedNhd]
  intro m
  rw [Submodule.coe_sub, Pi.sub_apply, coe_sum_twoSidedMonomial_apply]
  by_cases hm : m ∈ hfin.toFinset
  · simp [hm, W.zero_mem]
  · have hfm : (f : ℤ → A) m ∈ W := by
      by_contra hnot
      exact hm (hfin.mem_toFinset.mpr hnot)
    simpa [hm] using W.neg_mem hfm

/-- Two continuous ring homomorphisms out of `A⟨X, X⁻¹⟩` into a Hausdorff ring that agree on `A`
and at `X` are equal. -/
theorem twoSidedRestrictedSubmodule_ringHom_ext_of_continuous {B : Type*} [Ring B]
    [TopologicalSpace B] [T2Space B] {ψ₁ ψ₂ : twoSidedRestrictedSubmodule A A →+* B}
    (h₁ : Continuous ψ₁) (h₂ : Continuous ψ₂)
    (hC : ∀ a : A, ψ₁ (algebraMap A _ a) = ψ₂ (algebraMap A _ a))
    (hX : ψ₁ (twoSidedX A) = ψ₂ (twoSidedX A)) : ψ₁ = ψ₂ := by
  have hXInv : ψ₁ (twoSidedXInv A) = ψ₂ (twoSidedXInv A) := by
    let u₁ : Bˣ := Units.map ψ₁.toMonoidHom (twoSidedXUnit A)
    let u₂ : Bˣ := Units.map ψ₂.toMonoidHom (twoSidedXUnit A)
    have hu : u₁ = u₂ := Units.ext (by simpa [u₁, u₂] using hX)
    simpa [u₁, u₂] using congrArg (fun u : Bˣ ↦ (↑u⁻¹ : B)) hu
  have heq : Set.EqOn ψ₁ ψ₂ (Algebra.adjoin A ({twoSidedX A, twoSidedXInv A} :
      Set (twoSidedRestrictedSubmodule A A)) : Set (twoSidedRestrictedSubmodule A A)) := by
    intro x hx
    have hx' : x ∈ Algebra.adjoin A ({twoSidedX A, twoSidedXInv A} :
        Set (twoSidedRestrictedSubmodule A A)) := hx
    rw [Algebra.mem_adjoin_iff] at hx'
    refine Subring.closure_induction (fun y hy ↦ ?_) (by simp) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha ↦ by simp [ha])
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) hx'
    rcases hy with ⟨a, rfl⟩ | (rfl | rfl)
    · exact hC a
    · exact hX
    · exact hXInv
  exact RingHom.coe_inj
    (h₁.ext_on dense_laurentPolynomials_twoSidedRestrictedSubmodule h₂ heq)

/-- Over a nontrivial complete Hausdorff nonarchimedean commutative ring `A`, `A⟨X, X⁻¹⟩` is
nontrivial with `X ≠ 1`. -/
instance instNontrivial_twoSidedRestrictedSubmodule [Nontrivial A] :
    Nontrivial (twoSidedRestrictedSubmodule A A) := by
  refine ⟨⟨twoSidedX A, 1, fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun f : twoSidedRestrictedSubmodule A A ↦ (f : ℤ → A) 1) h
  rw [coe_twoSidedX, coe_one_twoSidedRestrictedSubmodule, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : ℤ) ≠ 0)] at h1
  exact one_ne_zero h1

end UniformConvergenceTopology

end TauCeti.Huber

end
