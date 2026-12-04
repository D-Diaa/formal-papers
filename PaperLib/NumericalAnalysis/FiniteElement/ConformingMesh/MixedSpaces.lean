module

public import PaperLib.Analysis.Sobolev.HDiv
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.VariationalForms
public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Mixed Raviart–Thomas and Broken Polynomial $L^2(\Omega)$ Spaces on Conforming Meshes

This module develops finite-dimensional Hilbert carriers on $(\sigma, Q)$-conforming simplicial
meshes `IsConformingMesh Ω mesh σ Q` (`[NeZero d]`) bridging `ConformingScalarFE`,
`localRTSpace`, and `SobolevDiv.HDiv`:

1. **`L^2(Ω)` embedding of conforming scalar finite elements (`scalarFEToL2`)**: isometric linear
   embedding `ConformingScalarFE hmesh k →ₗ[ℝ] Lp ℝ 2 (volume.restrict Ω)` matching
   `TauCeti.W1p.value ∘ scalarFEToW1p`.
2. **Broken polynomial $L^2(\Omega)$ subspace and orthogonal projection (`brokenPolyL2Submodule`,
   `brokenPolyL2Proj`, `submeshIndicatorL2`)**: finite-dimensional closed subspace of
   `Lp ℝ 2 (volume.restrict Ω)` agreeing cellwise `volume.restrict T.closedInterior`-a.e. with
   degree-`≤ k` polynomials, containing `scalarFEToL2 hmesh k`, together with its $L^2(\Omega)$
   orthogonal projection `brokenPolyL2Proj` and cell-subset indicator locality lemmas.
3. **Conforming Raviart–Thomas $H(\mathrm{div}, \Omega)$ space (`conformingRTSubmodule`,
   `radialIdentityHDiv`)**: finite-dimensional subspace of
   `SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩` consisting of `HDiv` vector fields whose cellwise
   restrictions lie in `localRTSpace d k`, together with the divergence containment theorem
   `div_mem_brokenPolyL2Submodule_of_mem_conformingRTSubmodule` and nontrivial divergence witness
   `radialIdentityHDiv`.

## Main declarations

* `FiniteElement.scalarFEToL2`, `FiniteElement.scalarFEToL2_def`,
  `FiniteElement.coeFn_scalarFEToL2_ae`, `FiniteElement.inner_scalarFEToL2`,
  `FiniteElement.norm_scalarFEToL2`, `FiniteElement.scalarFEToL2_injective`,
  `FiniteElement.scalarFEToL2_eq_value_scalarFEToW1p`.
* `FiniteElement.brokenPolyL2Submodule`, `FiniteElement.brokenPolyL2Submodule_def`,
  `FiniteElement.mem_brokenPolyL2Submodule_iff`, `FiniteElement.brokenPolyL2Submodule_mono`,
  `FiniteElement.scalarFEToL2_mem_brokenPolyL2Submodule`,
  `FiniteElement.const_mem_brokenPolyL2Submodule`, `FiniteElement.isClosed_brokenPolyL2Submodule`,
  `FiniteElement.brokenPolyL2Proj`, `FiniteElement.brokenPolyL2Proj_def`,
  `FiniteElement.brokenPolyL2Proj_mem`, `FiniteElement.brokenPolyL2Proj_inner_sub_eq_zero`,
  `FiniteElement.brokenPolyL2Proj_inner_eq`, `FiniteElement.brokenPolyL2Proj_setIntegral_eq`,
  `FiniteElement.brokenPolyL2Proj_setIntegral_scalarFE`,
  `FiniteElement.brokenPolyL2Proj_apply_eq_self`, `FiniteElement.brokenPolyL2Proj_idempotent`,
  `FiniteElement.norm_brokenPolyL2Proj_le`, `FiniteElement.brokenPolyL2Proj_unique`,
  `FiniteElement.submeshOpenSet`, `FiniteElement.isOpen_submeshOpenSet`,
  `FiniteElement.ae_eq_submeshOpenSet_closedInterior`, `FiniteElement.submeshIndicatorL2`,
  `FiniteElement.coeFn_submeshIndicatorL2_ae`,
  `FiniteElement.submeshIndicatorL2_mem_brokenPolyL2Submodule`,
  `FiniteElement.submeshIndicatorL2_inner_right`,
  `FiniteElement.setIntegral_submeshIndicatorL2_mul`,
  `FiniteElement.brokenPolyL2Proj_submeshIndicatorL2`,
  `FiniteElement.brokenPolyL2Proj_setIntegral_submesh`,
  `FiniteElement.brokenPolyL2Proj_setIntegral_submesh_scalarFE`.
* `FiniteElement.conformingRTSubmodule`, `FiniteElement.conformingRTSubmodule_def`,
  `FiniteElement.mem_conformingRTSubmodule_iff`, `FiniteElement.conformingRTSubmodule_mono`,
  `FiniteElement.div_mem_brokenPolyL2Submodule_of_mem_conformingRTSubmodule`,
  `FiniteElement.const_mem_conformingRTSubmodule`, `FiniteElement.radialIdentityHDiv`,
  `FiniteElement.field_radialIdentityHDiv_ae`, `FiniteElement.div_radialIdentityHDiv_ae`,
  `FiniteElement.radialIdentityHDiv_mem_conformingRTSubmodule`.
-/

public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

private lemma restrict_closedInterior_eq_restrict_domain {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    (volume.restrict Ω).restrict T.closedInterior = volume.restrict T.closedInterior := by
  rw [Measure.restrict_congr_set hmesh.ae_eq_closure,
    Measure.restrict_restrict (isClosed_closedInterior T).measurableSet,
    Set.inter_eq_left.mpr (hmesh.closedInterior_subset_closure hT)]

private lemma ae_eq_domain_of_forall_closedInterior {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {F : Type*} {f g : Euc[d] → F}
    (h : ∀ T ∈ mesh, f =ᵐ[volume.restrict T.closedInterior] g) :
    f =ᵐ[volume.restrict Ω] g := by
  rw [Measure.restrict_congr_set hmesh.ae_eq_closure, ← hmesh.iUnion_closedInterior]
  refine (ae_restrict_iff' (Finset.measurableSet_biUnion mesh fun T _ ↦
    (isClosed_closedInterior T).measurableSet)).mpr ?_
  have hnull : volume (⋃ T ∈ mesh, {x ∈ T.closedInterior | f x ≠ g x}) = 0 :=
    (measure_biUnion_null_iff mesh.countable_toSet).mpr fun T hT ↦ by
      have hae := ae_iff.mp (h T hT)
      rwa [Measure.restrict_apply₀' (isClosed_closedInterior T).nullMeasurableSet,
        Set.inter_comm] at hae
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx hmem
  obtain ⟨T, hT, hxT⟩ := Set.mem_iUnion₂.mp hmem
  by_contra hne
  exact hx (Set.mem_iUnion₂.mpr ⟨T, hT, hxT, hne⟩)

private lemma l2_real_inner_eq_setIntegral {d : ℕ} {Ω : Set Euc[d]}
    (f g : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪f, g⟫_ℝ = ∫ x in Ω, (f : Euc[d] → ℝ) x * (g : Euc[d] → ℝ) x := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])

private lemma l2_vec_inner_eq_setIntegral {d : ℕ} {Ω : Set Euc[d]}
    (f g : Lp Euc[d] 2 (volume.restrict Ω)) :
    ⟪f, g⟫_ℝ = ∫ x in Ω, ⟪(f : Euc[d] → Euc[d]) x, (g : Euc[d] → Euc[d]) x⟫_ℝ := by
  rw [L2.inner_def]

/-! ### 1. `L^2(Ω)` Embedding of Conforming Scalar Finite Elements -/

section ScalarFEToL2

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Canonical isometric linear `L^2(Ω)` embedding `ConformingScalarFE hmesh k →ₗ[ℝ] L^2(Ω)`. -/
def scalarFEToL2 (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    ConformingScalarFE hmesh k →ₗ[ℝ] Lp ℝ 2 (volume.restrict Ω) where
  toFun q := (memLp_scalarFE_value hmesh q).toLp (q : Euc[d] → ℝ)
  map_add' q₁ q₂ := by
    rw [← (memLp_scalarFE_value hmesh q₁).toLp_add (memLp_scalarFE_value hmesh q₂),
      MemLp.toLp_eq_toLp_iff]
    rfl
  map_smul' r q := by
    rw [RingHom.id_apply, ← (memLp_scalarFE_value hmesh q).toLp_const_smul r,
      MemLp.toLp_eq_toLp_iff]
    rfl

theorem scalarFEToL2_def (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (q : ConformingScalarFE hmesh k) :
    scalarFEToL2 hmesh k q = (memLp_scalarFE_value hmesh q).toLp (q : Euc[d] → ℝ) := by rfl

theorem coeFn_scalarFEToL2_ae (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : ConformingScalarFE hmesh k) :
    (scalarFEToL2 hmesh k q : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] (q : Euc[d] → ℝ) :=
  (memLp_scalarFE_value hmesh q).coeFn_toLp

theorem inner_scalarFEToL2 (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (p q : ConformingScalarFE hmesh k) :
    ⟪scalarFEToL2 hmesh k p, scalarFEToL2 hmesh k q⟫_ℝ = ⟪p, q⟫_ℝ := by
  rw [l2_real_inner_eq_setIntegral, ConformingFE.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scalarFEToL2_ae hmesh p, coeFn_scalarFEToL2_ae hmesh q] with x hp hq
  simp only [hp, hq, RCLike.inner_apply, conj_trivial, mul_comm]

@[simp, grind =]
theorem norm_scalarFEToL2 (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : ConformingScalarFE hmesh k) :
    ‖scalarFEToL2 hmesh k q‖ = ‖q‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_scalarFEToL2]

theorem scalarFEToL2_injective (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Function.Injective (scalarFEToL2 hmesh k) := by
  intro p q h
  rw [← sub_eq_zero]
  rw [← norm_eq_zero, ← norm_scalarFEToL2 hmesh, map_sub, h, sub_self, norm_zero]

theorem scalarFEToL2_eq_value_scalarFEToW1p [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q)
    {k : ℕ} (q : ConformingScalarFE hmesh k) :
    scalarFEToL2 hmesh k q = TauCeti.W1p.value (scalarFEToW1p hmesh q) := by
  refine Lp.ext ?_
  exact (coeFn_scalarFEToL2_ae hmesh q).trans (value_scalarFEToW1p_ae hmesh q).symm

end ScalarFEToL2

/-! ### 2. Broken Polynomial $L^2(\Omega)$ Subspace, Projection, and Submesh Locality -/

section BrokenPolyL2

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Finite-dimensional closed $L^2(\Omega)$ submodule of piecewise degree-`≤ k` broken polynomials
on a conforming mesh `(Ω, mesh)`. -/
def brokenPolyL2Submodule [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)) where
  carrier := {u | ∀ T ∈ mesh, ∃ q ∈ Module.polyFunSubmodule Euc[d] k,
    (u : Euc[d] → ℝ) =ᵐ[volume.restrict T.closedInterior] q}
  zero_mem' T hT := ⟨0, Submodule.zero_mem _, by
    have hz : (0 : Lp ℝ 2 (volume.restrict Ω)) =ᵐ[volume.restrict Ω] (0 : Euc[d] → ℝ) :=
      Lp.coeFn_zero _ _ _
    rw [← restrict_closedInterior_eq_restrict_domain hmesh hT]
    exact ae_restrict_of_ae hz⟩
  add_mem' {u v} hu hv T hT := by
    obtain ⟨pu, hpu, heu⟩ := hu T hT
    obtain ⟨pv, hpv, hev⟩ := hv T hT
    have hadd : ((u + v : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) =ᵐ[volume.restrict
        T.closedInterior] (u : Euc[d] → ℝ) + (v : Euc[d] → ℝ) := by
      rw [← restrict_closedInterior_eq_restrict_domain hmesh hT]
      exact ae_restrict_of_ae (Lp.coeFn_add u v)
    refine ⟨pu + pv, Submodule.add_mem _ hpu hpv, hadd.trans ?_⟩
    filter_upwards [heu, hev] with x hxu hxv
    simp [hxu, hxv]
  smul_mem' r {u} hu T hT := by
    obtain ⟨pu, hpu, heu⟩ := hu T hT
    have hsm : ((r • u : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) =ᵐ[volume.restrict
        T.closedInterior] r • (u : Euc[d] → ℝ) := by
      rw [← restrict_closedInterior_eq_restrict_domain hmesh hT]
      exact ae_restrict_of_ae (Lp.coeFn_smul r u)
    refine ⟨r • pu, Submodule.smul_mem _ r hpu, hsm.trans ?_⟩
    filter_upwards [heu] with x hxu
    simp [hxu]

theorem brokenPolyL2Submodule_def [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    (brokenPolyL2Submodule hmesh k : Set (Lp ℝ 2 (volume.restrict Ω))) =
      {u : Lp ℝ 2 (volume.restrict Ω) | ∀ T ∈ mesh, ∃ q ∈ Module.polyFunSubmodule Euc[d] k,
        (u : Euc[d] → ℝ) =ᵐ[volume.restrict T.closedInterior] q} := by rfl

@[simp, grind =]
theorem mem_brokenPolyL2Submodule_iff [NeZero d] {hmesh : IsConformingMesh Ω mesh σ Q} {k : ℕ}
    {u : Lp ℝ 2 (volume.restrict Ω)} :
    u ∈ brokenPolyL2Submodule hmesh k ↔
      ∀ T ∈ mesh, ∃ q ∈ Module.polyFunSubmodule Euc[d] k,
        (u : Euc[d] → ℝ) =ᵐ[volume.restrict T.closedInterior] q := by exact Iff.rfl

theorem brokenPolyL2Submodule_mono [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    brokenPolyL2Submodule hmesh k₁ ≤ brokenPolyL2Submodule hmesh k₂ := by
  intro u hu T hT
  obtain ⟨q, hq, heq⟩ := hu T hT
  exact ⟨q, Module.polyFunSubmodule_mono hk hq, heq⟩

theorem scalarFEToL2_mem_brokenPolyL2Submodule [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (q : ConformingScalarFE hmesh k) :
    scalarFEToL2 hmesh k q ∈ brokenPolyL2Submodule hmesh k := by
  intro T hT
  let p := localPolyRep hT (ConformingFE.toSubmoduleLM q)
  refine ⟨p, p.2, ?_⟩
  have h1 : (scalarFEToL2 hmesh k q : Euc[d] → ℝ) =ᵐ[volume.restrict T.closedInterior]
      (q : Euc[d] → ℝ) := by
    rw [← restrict_closedInterior_eq_restrict_domain hmesh hT]
    exact ae_restrict_of_ae (coeFn_scalarFEToL2_ae hmesh q)
  refine h1.trans ?_
  filter_upwards [ae_restrict_mem (isClosed_closedInterior T).measurableSet] with x hx
  exact eqOn_localPolyRep hT (ConformingFE.toSubmoduleLM q) hx

theorem const_mem_brokenPolyL2Submodule [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (c : ℝ) :
    @Lp.const _ _ _ 2 (volume.restrict Ω) _ ⟨by simpa using hmesh.isBounded.measure_lt_top⟩ c ∈
      brokenPolyL2Submodule hmesh k := by
  intro T hT
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hmesh.isBounded.measure_lt_top⟩
  have hca : (Lp.const 2 (volume.restrict Ω) c : Euc[d] → ℝ) =ᵐ[volume.restrict Ω]
      fun _ ↦ c := Lp.coeFn_const 2 (volume.restrict Ω) c
  refine ⟨fun _ ↦ c, Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.C c,
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp), fun _ ↦ by simp⟩, ?_⟩
  rw [← restrict_closedInterior_eq_restrict_domain hmesh hT]
  exact ae_restrict_of_ae hca

private lemma mem_polyFunSubmodule_eq_of_ae_closedInterior [NeZero d] (T : MeshSimplex[d])
    {k : ℕ} {p₁ p₂ : Euc[d] → ℝ} (hp₁ : p₁ ∈ Module.polyFunSubmodule Euc[d] k)
    (hp₂ : p₂ ∈ Module.polyFunSubmodule Euc[d] k)
    (hae : p₁ =ᵐ[volume.restrict T.closedInterior] p₂) : p₁ = p₂ := by
  have hcont₁ : Continuous p₁ :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp₁).1.continuous
  have hcont₂ : Continuous p₂ :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp₂).1.continuous
  have heq_int : ∀ x ∈ interior T.closedInterior, p₁ x = p₂ x := by
    have hae_int : p₁ =ᵐ[volume.restrict (interior T.closedInterior)] p₂ :=
      Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T) ▸ hae
    exact Measure.eqOn_open_of_ae_eq hae_int isOpen_interior hcont₁.continuousOn
      hcont₂.continuousOn
  have hInt : (interior (interior T.closedInterior)).Nonempty := by
    rw [interior_interior]; exact nonempty_interior_closedInterior T
  exact sub_eq_zero.mp (polyFunSubmodule_eq_zero_of_eqOn_zero hInt (Submodule.sub_mem _ hp₁ hp₂)
    fun x hx ↦ sub_eq_zero.mpr (heq_int x hx))

private noncomputable def brokenPolyL2CellRep [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q)
    (k : ℕ) :
    brokenPolyL2Submodule hmesh k →ₗ[ℝ] (mesh → Module.polyFunSubmodule Euc[d] k) where
  toFun u T := ⟨(u.2 T.1 T.2).choose, (u.2 T.1 T.2).choose_spec.1⟩
  map_add' u₁ u₂ := by
    ext T x
    have hu₁ := (u₁.2 T.1 T.2).choose_spec.2
    have hu₂ := (u₂.2 T.1 T.2).choose_spec.2
    have hu₁₂ := ((u₁ + u₂).2 T.1 T.2).choose_spec.2
    have hadd : ((u₁.1 + u₂.1 : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) =ᵐ[volume.restrict
        T.1.closedInterior] (u₁.1 : Euc[d] → ℝ) + (u₂.1 : Euc[d] → ℝ) := by
      rw [← restrict_closedInterior_eq_restrict_domain hmesh T.2]
      exact ae_restrict_of_ae (Lp.coeFn_add u₁.1 u₂.1)
    have hcomb : ((u₁ + u₂).2 T.1 T.2).choose =ᵐ[volume.restrict T.1.closedInterior]
        (u₁.2 T.1 T.2).choose + (u₂.2 T.1 T.2).choose :=
      hu₁₂.symm.trans (hadd.trans (hu₁.add hu₂))
    have heq := mem_polyFunSubmodule_eq_of_ae_closedInterior T.1
      ((u₁ + u₂).2 T.1 T.2).choose_spec.1
      (Submodule.add_mem _ (u₁.2 T.1 T.2).choose_spec.1 (u₂.2 T.1 T.2).choose_spec.1) hcomb
    simpa [Pi.add_apply] using congrFun heq x
  map_smul' r u := by
    ext T x
    have hu := (u.2 T.1 T.2).choose_spec.2
    have hru := ((r • u).2 T.1 T.2).choose_spec.2
    have hsm : ((r • u.1 : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) =ᵐ[volume.restrict
        T.1.closedInterior] r • (u.1 : Euc[d] → ℝ) := by
      rw [← restrict_closedInterior_eq_restrict_domain hmesh T.2]
      exact ae_restrict_of_ae (Lp.coeFn_smul r u.1)
    have hcomb : ((r • u).2 T.1 T.2).choose =ᵐ[volume.restrict T.1.closedInterior]
        r • (u.2 T.1 T.2).choose :=
      hru.symm.trans (hsm.trans (hu.const_smul r))
    have heq := mem_polyFunSubmodule_eq_of_ae_closedInterior T.1
      ((r • u).2 T.1 T.2).choose_spec.1
      (Submodule.smul_mem _ r (u.2 T.1 T.2).choose_spec.1) hcomb
    simpa [Pi.smul_apply] using congrFun heq x

instance instFiniteDimensionalBrokenPolyL2Submodule [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    FiniteDimensional ℝ (brokenPolyL2Submodule hmesh k) := by
  refine FiniteDimensional.of_injective (brokenPolyL2CellRep hmesh k) ?_
  rw [injective_iff_map_eq_zero]
  intro u hu
  refine Subtype.ext (Lp.ext (ae_eq_domain_of_forall_closedInterior hmesh fun T hT ↦ ?_))
  have hrep : (u.2 T hT).choose = 0 := by
    have h0 := congrArg (fun f : mesh → Module.polyFunSubmodule Euc[d] k ↦ (f ⟨T, hT⟩).1) hu
    exact h0
  have hzero : (0 : Lp ℝ 2 (volume.restrict Ω)) =ᵐ[volume.restrict T.closedInterior] 0 := by
    rw [← restrict_closedInterior_eq_restrict_domain hmesh hT]
    exact ae_restrict_of_ae (Lp.coeFn_zero _ _ _)
  exact ((u.2 T hT).choose_spec.2.trans (by rw [hrep])).trans hzero.symm

instance instCompleteSpaceBrokenPolyL2Submodule [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    CompleteSpace (brokenPolyL2Submodule hmesh k) :=
  FiniteDimensional.completeSpace ℝ (brokenPolyL2Submodule hmesh k)

theorem isClosed_brokenPolyL2Submodule [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    IsClosed (brokenPolyL2Submodule hmesh k : Set (Lp ℝ 2 (volume.restrict Ω))) :=
  (brokenPolyL2Submodule hmesh k).isClosed_of_finiteDimensional

/-- Orthogonal $L^2(\Omega)$-projection `Π_h : L^2(Ω) →L[ℝ] L^2(Ω)` onto
`brokenPolyL2Submodule hmesh k`. -/
def brokenPolyL2Proj [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  (brokenPolyL2Submodule hmesh k).starProjection

theorem brokenPolyL2Proj_def [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    brokenPolyL2Proj hmesh k u = (brokenPolyL2Submodule hmesh k).starProjection u := by rfl

theorem brokenPolyL2Proj_mem [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    brokenPolyL2Proj hmesh k u ∈ brokenPolyL2Submodule hmesh k :=
  (brokenPolyL2Submodule hmesh k).starProjection_apply_mem u

theorem brokenPolyL2Proj_inner_sub_eq_zero [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (u : Lp ℝ 2 (volume.restrict Ω)) {v : Lp ℝ 2 (volume.restrict Ω)}
    (hv : v ∈ brokenPolyL2Submodule hmesh k) :
    ⟪brokenPolyL2Proj hmesh k u - u, v⟫_ℝ = 0 := by
  rw [brokenPolyL2Proj_def, ← neg_sub u, inner_neg_left,
    (brokenPolyL2Submodule hmesh k).starProjection_inner_eq_zero u v hv, neg_zero]

theorem brokenPolyL2Proj_inner_eq [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (u : Lp ℝ 2 (volume.restrict Ω)) {v : Lp ℝ 2 (volume.restrict Ω)}
    (hv : v ∈ brokenPolyL2Submodule hmesh k) :
    ⟪brokenPolyL2Proj hmesh k u, v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have h := brokenPolyL2Proj_inner_sub_eq_zero hmesh k u hv
  rw [inner_sub_left] at h
  linarith

theorem brokenPolyL2Proj_setIntegral_eq [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (u : Lp ℝ 2 (volume.restrict Ω)) {v : Lp ℝ 2 (volume.restrict Ω)}
    (hv : v ∈ brokenPolyL2Submodule hmesh k) :
    ∫ x in Ω, (brokenPolyL2Proj hmesh k u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x =
      ∫ x in Ω, (u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x := by
  rw [← l2_real_inner_eq_setIntegral, ← l2_real_inner_eq_setIntegral]
  exact brokenPolyL2Proj_inner_eq hmesh k u hv

theorem brokenPolyL2Proj_setIntegral_scalarFE [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (u : Lp ℝ 2 (volume.restrict Ω)) (v : ConformingScalarFE hmesh k) :
    ∫ x in Ω, (brokenPolyL2Proj hmesh k u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x =
      ∫ x in Ω, (u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x := by
  have h1 : ∫ x in Ω, (brokenPolyL2Proj hmesh k u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x =
      ∫ x in Ω, (brokenPolyL2Proj hmesh k u : Euc[d] → ℝ) x *
        (scalarFEToL2 hmesh k v : Euc[d] → ℝ) x :=
    integral_congr_ae ((coeFn_scalarFEToL2_ae hmesh v).mono fun _ hx ↦ by dsimp only; rw [hx])
  have h2 : ∫ x in Ω, (u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x =
      ∫ x in Ω, (u : Euc[d] → ℝ) x * (scalarFEToL2 hmesh k v : Euc[d] → ℝ) x :=
    integral_congr_ae ((coeFn_scalarFEToL2_ae hmesh v).mono fun _ hx ↦ by dsimp only; rw [hx])
  rw [h1, h2]
  exact brokenPolyL2Proj_setIntegral_eq hmesh k u
    (scalarFEToL2_mem_brokenPolyL2Submodule hmesh k v)

theorem brokenPolyL2Proj_apply_eq_self [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q)
    {k : ℕ} {v : Lp ℝ 2 (volume.restrict Ω)} (hv : v ∈ brokenPolyL2Submodule hmesh k) :
    brokenPolyL2Proj hmesh k v = v :=
  (brokenPolyL2Submodule hmesh k).starProjection_eq_self_iff.mpr hv

@[simp]
theorem brokenPolyL2Proj_idempotent [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    brokenPolyL2Proj hmesh k (brokenPolyL2Proj hmesh k u) = brokenPolyL2Proj hmesh k u :=
  brokenPolyL2Proj_apply_eq_self hmesh (brokenPolyL2Proj_mem hmesh k u)

theorem norm_brokenPolyL2Proj_le [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    ‖brokenPolyL2Proj hmesh k u‖ ≤ ‖u‖ :=
  (brokenPolyL2Submodule hmesh k).norm_starProjection_apply_le u

theorem brokenPolyL2Proj_unique [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {u p : Lp ℝ 2 (volume.restrict Ω)} (hp : p ∈ brokenPolyL2Submodule hmesh k)
    (horth : ∀ v ∈ brokenPolyL2Submodule hmesh k, ⟪p - u, v⟫_ℝ = 0) :
    p = brokenPolyL2Proj hmesh k u := by
  refine ((brokenPolyL2Submodule hmesh k).eq_starProjection_of_mem_of_inner_eq_zero hp ?_).symm
  intro v hv
  rw [← neg_sub p u, inner_neg_left, horth v hv, neg_zero]

/-- Open union of simplex interiors `⋃ T ∈ S, interior T.closedInterior` for a cell subcollection
`S`. -/
def submeshOpenSet {d : ℕ} (S : Finset MeshSimplex[d]) : Set Euc[d] :=
  ⋃ T ∈ S, interior T.closedInterior

theorem isOpen_submeshOpenSet {d : ℕ} (S : Finset MeshSimplex[d]) :
    IsOpen (submeshOpenSet S) :=
  isOpen_biUnion fun _ _ ↦ isOpen_interior

theorem ae_eq_submeshOpenSet_closedInterior {d : ℕ} [NeZero d] (S : Finset MeshSimplex[d]) :
    submeshOpenSet S =ᵐ[volume] ⋃ T ∈ S, T.closedInterior := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · refine measure_mono_null (fun x ⟨hx, hnot⟩ ↦ ?_) measure_empty
    obtain ⟨T, hT, hxT⟩ := Set.mem_iUnion₂.mp hx
    exact hnot (Set.mem_iUnion₂.mpr ⟨T, hT, interior_subset hxT⟩)
  · refine measure_mono_null (t := ⋃ T ∈ S, frontier T.closedInterior) (fun x ⟨hx, hnot⟩ ↦ ?_)
      ((measure_biUnion_null_iff S.countable_toSet).mpr fun T _ ↦
        volume_frontier_closedInterior_eq_zero T)
    obtain ⟨T, hT, hxT⟩ := Set.mem_iUnion₂.mp hx
    refine Set.mem_iUnion₂.mpr ⟨T, hT, (isClosed_closedInterior T).frontier_eq ▸ ⟨hxT, ?_⟩⟩
    exact fun hint ↦ hnot (Set.mem_iUnion₂.mpr ⟨T, hT, hint⟩)

private noncomputable def submeshIndLp {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (_hmesh : IsConformingMesh Ω mesh σ Q)
    (S : Finset MeshSimplex[d]) (u : Lp ℝ 2 (volume.restrict Ω)) :
    Lp ℝ 2 (volume.restrict Ω) :=
  ((Lp.memLp u).indicator (isOpen_submeshOpenSet S).nullMeasurableSet).toLp
    ((submeshOpenSet S).indicator (u : Euc[d] → ℝ))

private lemma coeFn_submeshIndLp_ae {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (S : Finset MeshSimplex[d]) (u : Lp ℝ 2 (volume.restrict Ω)) :
    (submeshIndLp hmesh S u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω]
      (submeshOpenSet S).indicator (u : Euc[d] → ℝ) :=
  ((Lp.memLp u).indicator (isOpen_submeshOpenSet S).nullMeasurableSet).coeFn_toLp

/-- Continuous linear `L^2(Ω)` indicator operator multiplying by `1_{⋃_{T ∈ S} T}`. -/
def submeshIndicatorL2 (hmesh : IsConformingMesh Ω mesh σ Q) (S : Finset MeshSimplex[d]) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := submeshIndLp hmesh S
      map_add' := fun u₁ u₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [coeFn_submeshIndLp_ae hmesh S u₁,
          coeFn_submeshIndLp_ae hmesh S u₂,
          coeFn_submeshIndLp_ae hmesh S (u₁ + u₂),
          Lp.coeFn_add u₁ u₂,
          Lp.coeFn_add (submeshIndLp hmesh S u₁) (submeshIndLp hmesh S u₂)] with
          x hx1 hx2 hx12 ha1 ha2
        dsimp only [Pi.add_apply] at ha1 ha2 ⊢
        rw [hx12, ha2, hx1, hx2]
        by_cases hx : x ∈ submeshOpenSet S
        · simp only [Set.indicator_of_mem hx]; exact ha1
        · simp only [Set.indicator_of_notMem hx, add_zero]
      map_smul' := fun r u ↦ by
        refine Lp.ext ?_
        filter_upwards [coeFn_submeshIndLp_ae hmesh S u,
          coeFn_submeshIndLp_ae hmesh S (r • u),
          Lp.coeFn_smul r u,
          Lp.coeFn_smul r (submeshIndLp hmesh S u)] with
          x hxu hxru hs1 hs2
        dsimp only [Pi.smul_apply, RingHom.id_apply] at hs1 hs2 ⊢
        rw [hxru, hs2, hxu]
        by_cases hx : x ∈ submeshOpenSet S
        · simp only [Set.indicator_of_mem hx]; exact hs1
        · simp only [Set.indicator_of_notMem hx, smul_zero] }
    1
    (fun u ↦ by
      change ‖submeshIndLp hmesh S u‖ ≤ 1 * ‖u‖
      rw [one_mul, submeshIndLp, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top u).ne
        (eLpNorm_indicator_le (u : Euc[d] → ℝ) (isOpen_submeshOpenSet S).nullMeasurableSet))

theorem coeFn_submeshIndicatorL2_ae (hmesh : IsConformingMesh Ω mesh σ Q)
    (S : Finset MeshSimplex[d]) (u : Lp ℝ 2 (volume.restrict Ω)) :
    (submeshIndicatorL2 hmesh S u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω]
      (submeshOpenSet S).indicator (u : Euc[d] → ℝ) :=
  coeFn_submeshIndLp_ae hmesh S u

theorem submeshIndicatorL2_mem_brokenPolyL2Submodule [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} {S : Finset MeshSimplex[d]}
    (hS : S ⊆ mesh) {u : Lp ℝ 2 (volume.restrict Ω)} (hu : u ∈ brokenPolyL2Submodule hmesh k) :
    submeshIndicatorL2 hmesh S u ∈ brokenPolyL2Submodule hmesh k := by
  intro T hT
  have hae : (submeshIndicatorL2 hmesh S u : Euc[d] → ℝ) =ᵐ[volume.restrict T.closedInterior]
      (submeshOpenSet S).indicator (u : Euc[d] → ℝ) := by
    rw [← restrict_closedInterior_eq_restrict_domain hmesh hT]
    exact ae_restrict_of_ae (coeFn_submeshIndicatorL2_ae hmesh S u)
  by_cases hTS : T ∈ S
  · obtain ⟨q, hq, heq⟩ := hu T hT
    refine ⟨q, hq, hae.trans ?_⟩
    have hae_int : (submeshOpenSet S).indicator (u : Euc[d] → ℝ) =ᵐ[volume.restrict
        (interior T.closedInterior)] (u : Euc[d] → ℝ) := by
      refine (ae_restrict_iff' isOpen_interior.measurableSet).mpr (.of_forall fun x hx ↦ ?_)
      exact Set.indicator_of_mem (Set.mem_iUnion₂.mpr ⟨T, hTS, hx⟩) _
    rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T)]
    exact hae_int.trans (Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T) ▸ heq)
  · refine ⟨0, Submodule.zero_mem _, hae.trans ?_⟩
    rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T)]
    refine (ae_restrict_iff' isOpen_interior.measurableSet).mpr (.of_forall fun x hx ↦ ?_)
    have hnot : x ∉ submeshOpenSet S := fun hm ↦ by
      obtain ⟨T', hT', hxT'⟩ := Set.mem_iUnion₂.mp hm
      have hne : T ≠ T' := fun heq ↦ hTS (heq ▸ hT')
      exact Set.disjoint_left.mp (hmesh.disjoint_interior hT (hS hT') hne) hx hxT'
    exact Set.indicator_of_notMem hnot _

theorem submeshIndicatorL2_inner_right (hmesh : IsConformingMesh Ω mesh σ Q)
    (S : Finset MeshSimplex[d]) (u v : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪u, submeshIndicatorL2 hmesh S v⟫_ℝ = ⟪submeshIndicatorL2 hmesh S u, v⟫_ℝ := by
  rw [l2_real_inner_eq_setIntegral, l2_real_inner_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_submeshIndicatorL2_ae hmesh S u,
    coeFn_submeshIndicatorL2_ae hmesh S v] with x hu hv
  rw [hu, hv]
  by_cases hx : x ∈ submeshOpenSet S
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

theorem setIntegral_submeshIndicatorL2_mul [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q)
    {S : Finset MeshSimplex[d]} (hS : S ⊆ mesh) (u v : Lp ℝ 2 (volume.restrict Ω)) :
    ∫ x in Ω, (submeshIndicatorL2 hmesh S u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x =
      ∑ T ∈ S, ∫ x in T.closedInterior, (u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x := by
  classical
  have hint_prod : IntegrableOn (fun x ↦ (u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x) Ω volume :=
    ((Lp.memLp u).integrable_mul (Lp.memLp v)).congr (.of_forall fun _ ↦ rfl)
  have h1 : ∫ x in Ω, (submeshIndicatorL2 hmesh S u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x =
      ∫ x in Ω, (submeshOpenSet S).indicator (fun y ↦ (u : Euc[d] → ℝ) y * (v : Euc[d] → ℝ) y)
        x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_submeshIndicatorL2_ae hmesh S u] with x hx
    rw [hx]
    by_cases hxs : x ∈ submeshOpenSet S
    · simp [Set.indicator_of_mem hxs]
    · simp [Set.indicator_of_notMem hxs]
  have hinter : ∫ x in Ω,
      (submeshOpenSet S).indicator (fun y ↦ (u : Euc[d] → ℝ) y * (v : Euc[d] → ℝ) y) x =
      ∫ x in submeshOpenSet S ∩ Ω, (u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x := by
    rw [setIntegral_indicator (isOpen_submeshOpenSet S).measurableSet, Set.inter_comm]
  have hsub_sub : submeshOpenSet S ⊆ Ω := by
    intro x hx
    obtain ⟨T, hT, hxT⟩ := Set.mem_iUnion₂.mp hx
    exact hmesh.interior_subset (hS hT) hxT
  rw [h1, hinter, Set.inter_eq_left.mpr hsub_sub,
    setIntegral_congr_set (ae_eq_submeshOpenSet_closedInterior S)]
  have hint_cl : IntegrableOn (fun x ↦ (u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x) (closure Ω)
      volume := (integrableOn_congr_set_ae hmesh.ae_eq_closure).mp hint_prod
  have hcell_int : ∀ T ∈ S, IntegrableOn (fun x ↦ (u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x)
      T.closedInterior volume := fun T hT ↦
    hint_cl.mono_set (hmesh.closedInterior_subset_closure (hS hT))
  have hd : Set.Pairwise (S : Set MeshSimplex[d]) (AEDisjoint volume on fun T ↦ T.closedInterior) :=
    fun T₁ h₁ T₂ h₂ hne ↦ by
      refine measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_) (measure_union_null
        (volume_frontier_closedInterior_eq_zero T₁) (volume_frontier_closedInterior_eq_zero T₂))
      by_cases hi₁ : x ∈ interior T₁.closedInterior
      · exact Or.inr ((isClosed_closedInterior T₂).frontier_eq ▸
          ⟨hx₂, Set.disjoint_left.mp (hmesh.disjoint_interior (hS h₁) (hS h₂) hne) hi₁⟩)
      · exact Or.inl ((isClosed_closedInterior T₁).frontier_eq ▸ ⟨hx₁, hi₁⟩)
  clear h1 hinter hsub_sub hint_prod hint_cl
  induction S using Finset.induction_on with
  | empty => simp
  | insert T S hTS ih =>
    simp only [Finset.coe_insert, Set.pairwise_insert, Finset.forall_mem_insert,
      Finset.set_biUnion_insert] at hd hcell_int hS ⊢
    have hdisj : AEDisjoint volume T.closedInterior (⋃ T' ∈ S, T'.closedInterior) := by
      rw [AEDisjoint, Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff S.countable_toSet).mpr fun T' hT' ↦
        (hd.2 T' hT' (fun h ↦ hTS (h ▸ hT'))).1
    have hms : NullMeasurableSet (⋃ T' ∈ S, T'.closedInterior) volume :=
      (Finset.measurableSet_biUnion S fun T' _ ↦
        (isClosed_closedInterior T').measurableSet).nullMeasurableSet
    rw [setIntegral_union₀ hdisj hms hcell_int.1
      (integrableOn_finset_iUnion.mpr hcell_int.2), Finset.sum_insert hTS,
      ih (fun _ hm ↦ hS (Finset.mem_insert_of_mem hm)) hcell_int.2 hd.1]

theorem brokenPolyL2Proj_submeshIndicatorL2 [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q)
    (k : ℕ) {S : Finset MeshSimplex[d]} (hS : S ⊆ mesh) (u : Lp ℝ 2 (volume.restrict Ω)) :
    brokenPolyL2Proj hmesh k (submeshIndicatorL2 hmesh S u) =
      submeshIndicatorL2 hmesh S (brokenPolyL2Proj hmesh k u) := by
  symm
  refine brokenPolyL2Proj_unique hmesh
    (submeshIndicatorL2_mem_brokenPolyL2Submodule hmesh hS (brokenPolyL2Proj_mem hmesh k u)) ?_
  intro v hv
  rw [inner_sub_left, ← submeshIndicatorL2_inner_right, ← submeshIndicatorL2_inner_right]
  have heq := brokenPolyL2Proj_inner_eq hmesh k u
    (submeshIndicatorL2_mem_brokenPolyL2Submodule hmesh hS hv)
  linarith

theorem brokenPolyL2Proj_setIntegral_submesh [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q)
    (k : ℕ) {S : Finset MeshSimplex[d]} (hS : S ⊆ mesh) (u : Lp ℝ 2 (volume.restrict Ω))
    {v : Lp ℝ 2 (volume.restrict Ω)} (hv : v ∈ brokenPolyL2Submodule hmesh k) :
    ∑ T ∈ S, ∫ x in T.closedInterior,
        (brokenPolyL2Proj hmesh k u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x =
      ∑ T ∈ S, ∫ x in T.closedInterior, (u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x := by
  rw [← setIntegral_submeshIndicatorL2_mul hmesh hS (brokenPolyL2Proj hmesh k u) v,
    ← setIntegral_submeshIndicatorL2_mul hmesh hS u v,
    ← brokenPolyL2Proj_submeshIndicatorL2 hmesh k hS u]
  exact brokenPolyL2Proj_setIntegral_eq hmesh k (submeshIndicatorL2 hmesh S u) hv

theorem brokenPolyL2Proj_setIntegral_submesh_scalarFE [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) {S : Finset MeshSimplex[d]} (hS : S ⊆ mesh)
    (u : Lp ℝ 2 (volume.restrict Ω)) (v : ConformingScalarFE hmesh k) :
    ∑ T ∈ S, ∫ x in T.closedInterior,
        (brokenPolyL2Proj hmesh k u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x =
      ∑ T ∈ S, ∫ x in T.closedInterior, (u : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x := by
  have heq := brokenPolyL2Proj_setIntegral_submesh hmesh k hS u
    (scalarFEToL2_mem_brokenPolyL2Submodule hmesh k v)
  have hconv : ∀ (g : Lp ℝ 2 (volume.restrict Ω)),
      ∑ T ∈ S, ∫ x in T.closedInterior,
          (g : Euc[d] → ℝ) x * (scalarFEToL2 hmesh k v : Euc[d] → ℝ) x =
      ∑ T ∈ S, ∫ x in T.closedInterior, (g : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x := fun g ↦
    Finset.sum_congr rfl fun T hT ↦ integral_congr_ae <| by
      have hae : (scalarFEToL2 hmesh k v : Euc[d] → ℝ) =ᵐ[volume.restrict T.closedInterior] v := by
        rw [← restrict_closedInterior_eq_restrict_domain hmesh (hS hT)]
        exact ae_restrict_of_ae (coeFn_scalarFEToL2_ae hmesh v)
      exact hae.mono fun _ hx ↦ by dsimp only; rw [hx]
  rwa [hconv (brokenPolyL2Proj hmesh k u), hconv u] at heq

end BrokenPolyL2

/-! ### 3. Conforming Raviart–Thomas $H(\mathrm{div}, \Omega)$ Subspace and Divergence Inclusion -/

section ConformingRT

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

private def rtPolyVec {d : ℕ} (v : Fin d → MvPolynomial (Fin d) ℝ) (x : Euc[d]) : Euc[d] :=
  WithLp.toLp 2 fun i ↦ MvPolynomial.eval x.ofLp (v i)

/-- Finite-dimensional submodule $\mathbf{RT}_k(\mathcal{T}_h) \cap \mathbf{H}(\mathrm{div},\Omega)$
of vector fields in `SobolevDiv.HDiv` whose cellwise restrictions belong to `localRTSpace d k`. -/
def conformingRTSubmodule [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Submodule ℝ (SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩) where
  carrier := {σ | ∀ T ∈ mesh, ∃ v ∈ localRTSpace d k,
    (SobolevDiv.HDiv.field σ : Euc[d] → Euc[d]) =ᵐ[volume.restrict T.closedInterior]
      rtPolyVec v}
  zero_mem' T hT := ⟨0, Submodule.zero_mem _, by
    have hz : (SobolevDiv.HDiv.field (0 : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩) :
        Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω] 0 := by
      change ((SobolevDiv.HDiv.fieldL (0 : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩)) :
        Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω] 0
      rw [map_zero]
      exact Lp.coeFn_zero _ _ _
    rw [← restrict_closedInterior_eq_restrict_domain hmesh hT]
    refine (ae_restrict_of_ae hz).mono fun x hx ↦ ?_
    rw [hx]; ext i; simp [rtPolyVec]⟩
  add_mem' {σ₁ σ₂} h₁ h₂ T hT := by
    obtain ⟨v₁, hv₁, he₁⟩ := h₁ T hT
    obtain ⟨v₂, hv₂, he₂⟩ := h₂ T hT
    refine ⟨v₁ + v₂, Submodule.add_mem _ hv₁ hv₂, ?_⟩
    have hadd : (SobolevDiv.HDiv.field (σ₁ + σ₂) : Euc[d] → Euc[d]) =ᵐ[volume.restrict
        T.closedInterior]
        (SobolevDiv.HDiv.field σ₁ : Euc[d] → Euc[d]) +
          (SobolevDiv.HDiv.field σ₂ : Euc[d] → Euc[d]) := by
      change ((SobolevDiv.HDiv.fieldL (σ₁ + σ₂)) : Euc[d] → Euc[d]) =ᵐ[volume.restrict
        T.closedInterior] _
      rw [map_add, ← restrict_closedInterior_eq_restrict_domain hmesh hT]
      exact ae_restrict_of_ae (Lp.coeFn_add (SobolevDiv.HDiv.field σ₁) (SobolevDiv.HDiv.field σ₂))
    refine hadd.trans ?_
    filter_upwards [he₁, he₂] with x hx₁ hx₂
    ext i
    simp [rtPolyVec, hx₁, hx₂]
  smul_mem' r {σ} h T hT := by
    obtain ⟨v, hv, he⟩ := h T hT
    refine ⟨r • v, Submodule.smul_mem _ r hv, ?_⟩
    have hsm : (SobolevDiv.HDiv.field (r • σ) : Euc[d] → Euc[d]) =ᵐ[volume.restrict
        T.closedInterior] r • (SobolevDiv.HDiv.field σ : Euc[d] → Euc[d]) := by
      change ((SobolevDiv.HDiv.fieldL (r • σ)) : Euc[d] → Euc[d]) =ᵐ[volume.restrict
        T.closedInterior] _
      rw [map_smul, ← restrict_closedInterior_eq_restrict_domain hmesh hT]
      exact ae_restrict_of_ae (Lp.coeFn_smul r (SobolevDiv.HDiv.field σ))
    refine hsm.trans ?_
    filter_upwards [he] with x hx
    ext i
    simp [rtPolyVec, hx]

theorem conformingRTSubmodule_def [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    (conformingRTSubmodule hmesh k : Set (SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩)) =
      {σ | ∀ T ∈ mesh, ∃ v ∈ localRTSpace d k,
        (SobolevDiv.HDiv.field σ : Euc[d] → Euc[d]) =ᵐ[volume.restrict T.closedInterior]
          fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x.ofLp (v i)} := by rfl

@[simp, grind =]
theorem mem_conformingRTSubmodule_iff [NeZero d] {hmesh : IsConformingMesh Ω mesh σ Q} {k : ℕ}
    {τ : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩} :
    τ ∈ conformingRTSubmodule hmesh k ↔
      ∀ T ∈ mesh, ∃ v ∈ localRTSpace d k,
        (SobolevDiv.HDiv.field τ : Euc[d] → Euc[d]) =ᵐ[volume.restrict T.closedInterior]
          fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x.ofLp (v i) := by exact Iff.rfl

theorem conformingRTSubmodule_mono [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    conformingRTSubmodule hmesh k₁ ≤ conformingRTSubmodule hmesh k₂ := by
  intro τ hτ T hT
  obtain ⟨v, hv, he⟩ := hτ T hT
  exact ⟨v, localRTSpace_mono hk hv, he⟩

private lemma mvPolynomial_contDiff (r : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (fun x : Euc[d] ↦ MvPolynomial.eval x.ofLp r) := by
  induction r using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq =>
    simpa [MvPolynomial.eval_add] using hp.add hq
  | mul_X p i hp =>
    have hc : ContDiff ℝ ∞ (fun x : Euc[d] ↦ x i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    simpa [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hp.mul hc

private lemma fderiv_mvPolynomial_single (r : MvPolynomial (Fin d) ℝ) (i : Fin d) (x : Euc[d]) :
    fderiv ℝ (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp r) x (EuclideanSpace.single i 1) =
      MvPolynomial.eval x.ofLp (MvPolynomial.pderiv i r) := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [fderiv_const_apply]
  | add p q hp hq =>
    have hdp := (mvPolynomial_contDiff p).differentiable (by simp) x
    have hdq := (mvPolynomial_contDiff q).differentiable (by simp) x
    have hsum : (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp (p + q)) =
        (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp p) +
          fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp q := by ext y; simp
    rw [hsum, (hdp.hasFDerivAt.add hdq.hasFDerivAt).fderiv, add_apply, hp, hq,
      map_add, MvPolynomial.eval_add]
  | mul_X p j hp =>
    let coordCLM : Euc[d] →L[ℝ] ℝ := EuclideanSpace.proj j
    have hc := coordCLM.differentiableAt (x := x)
    have hdp := (mvPolynomial_contDiff p).differentiable (by simp) x
    have hmul : (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp (p * MvPolynomial.X j)) =
        fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp p * coordCLM y := by ext y; simp [coordCLM]
    rw [hmul, (hdp.hasFDerivAt.fun_mul hc.hasFDerivAt).fderiv, add_apply,
      smul_apply, smul_apply, coordCLM.fderiv,
      smul_eq_mul, smul_eq_mul, hp, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul,
      smul_eq_mul, map_add, MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_X,
      show coordCLM x = x j from rfl]
    have hsingle : coordCLM (EuclideanSpace.single i (1 : ℝ)) = if j = i then 1 else 0 := by
      simp [coordCLM, PiLp.single_apply, eq_comm]
    rw [hsingle]
    by_cases hij : j = i
    · subst hij; simp [Pi.single_eq_same]
    · simp [hij, Pi.single_eq_of_ne]

private lemma rtPolyVec_eq_of_ae_closedInterior [NeZero d] (T : MeshSimplex[d]) {k : ℕ}
    {v₁ v₂ : Fin d → MvPolynomial (Fin d) ℝ}
    (hv₁ : v₁ ∈ localRTSpace d k) (hv₂ : v₂ ∈ localRTSpace d k)
    (hae : rtPolyVec v₁ =ᵐ[volume.restrict T.closedInterior] rtPolyVec v₂) :
    v₁ = v₂ := by
  have hae_int : rtPolyVec v₁ =ᵐ[volume.restrict (interior T.closedInterior)] rtPolyVec v₂ :=
    Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T) ▸ hae
  have hcont₁ : Continuous (rtPolyVec v₁) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun i ↦ (mvPolynomial_contDiff (v₁ i)).continuous)
  have hcont₂ : Continuous (rtPolyVec v₂) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun i ↦ (mvPolynomial_contDiff (v₂ i)).continuous)
  have heq_int : EqOn (rtPolyVec v₁) (rtPolyVec v₂) (interior T.closedInterior) :=
    Measure.eqOn_open_of_ae_eq hae_int isOpen_interior hcont₁.continuousOn hcont₂.continuousOn
  funext i
  have hm₁ := mem_localBDMSpace_iff.mp (localRTSpace_le_localBDMSpace_succ d k hv₁) i
  have hm₂ := mem_localBDMSpace_iff.mp (localRTSpace_le_localBDMSpace_succ d k hv₂) i
  have hp₁ : (fun x : Euc[d] ↦ MvPolynomial.eval x.ofLp (v₁ i)) ∈
      Module.polyFunSubmodule Euc[d] (k + 1) :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨v₁ i, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hm₁, fun _ ↦ rfl⟩
  have hp₂ : (fun x : Euc[d] ↦ MvPolynomial.eval x.ofLp (v₂ i)) ∈
      Module.polyFunSubmodule Euc[d] (k + 1) :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨v₂ i, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hm₂, fun _ ↦ rfl⟩
  have hInt : (interior (interior T.closedInterior)).Nonempty := by
    rw [interior_interior]; exact nonempty_interior_closedInterior T
  have heval : (fun x : Euc[d] ↦ MvPolynomial.eval x.ofLp (v₁ i)) =
      (fun x : Euc[d] ↦ MvPolynomial.eval x.ofLp (v₂ i)) := by
    refine sub_eq_zero.mp (polyFunSubmodule_eq_zero_of_eqOn_zero hInt (Submodule.sub_mem _ hp₁ hp₂)
      fun x hx ↦ sub_eq_zero.mpr ?_)
    have hx' := congrArg (fun z : Euc[d] ↦ z.ofLp i) (heq_int hx)
    simpa [rtPolyVec] using hx'
  exact MvPolynomial.funext fun y ↦ congrFun heval (WithLp.toLp 2 y)

private noncomputable def conformingRTCellRep [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q)
    (k : ℕ) :
    conformingRTSubmodule hmesh k →ₗ[ℝ] (mesh → localRTSpace d k) where
  toFun τ T := ⟨(τ.2 T.1 T.2).choose, (τ.2 T.1 T.2).choose_spec.1⟩
  map_add' τ₁ τ₂ := by
    funext T
    refine Subtype.ext ?_
    have h₁ := (τ₁.2 T.1 T.2).choose_spec.2
    have h₂ := (τ₂.2 T.1 T.2).choose_spec.2
    have h₁₂ := ((τ₁ + τ₂).2 T.1 T.2).choose_spec.2
    have hadd : (SobolevDiv.HDiv.field (τ₁.1 + τ₂.1) : Euc[d] → Euc[d]) =ᵐ[volume.restrict
        T.1.closedInterior]
        (SobolevDiv.HDiv.field τ₁.1 : Euc[d] → Euc[d]) +
          (SobolevDiv.HDiv.field τ₂.1 : Euc[d] → Euc[d]) := by
      change ((SobolevDiv.HDiv.fieldL (τ₁.1 + τ₂.1)) : Euc[d] → Euc[d]) =ᵐ[volume.restrict
        T.1.closedInterior] _
      rw [map_add, ← restrict_closedInterior_eq_restrict_domain hmesh T.2]
      exact ae_restrict_of_ae (Lp.coeFn_add (SobolevDiv.HDiv.field τ₁.1)
        (SobolevDiv.HDiv.field τ₂.1))
    have hrt : rtPolyVec (((τ₁ + τ₂).2 T.1 T.2).choose) =ᵐ[volume.restrict T.1.closedInterior]
        rtPolyVec ((τ₁.2 T.1 T.2).choose + (τ₂.2 T.1 T.2).choose) := by
      refine h₁₂.symm.trans (hadd.trans ?_)
      filter_upwards [h₁, h₂] with x hx₁ hx₂
      ext i; simp [rtPolyVec, hx₁, hx₂]
    exact rtPolyVec_eq_of_ae_closedInterior T.1 ((τ₁ + τ₂).2 T.1 T.2).choose_spec.1
      (Submodule.add_mem _ (τ₁.2 T.1 T.2).choose_spec.1 (τ₂.2 T.1 T.2).choose_spec.1) hrt
  map_smul' r τ := by
    funext T
    refine Subtype.ext ?_
    have hτ := (τ.2 T.1 T.2).choose_spec.2
    have hrτ := ((r • τ).2 T.1 T.2).choose_spec.2
    have hsm : (SobolevDiv.HDiv.field (r • τ.1) : Euc[d] → Euc[d]) =ᵐ[volume.restrict
        T.1.closedInterior] r • (SobolevDiv.HDiv.field τ.1 : Euc[d] → Euc[d]) := by
      change ((SobolevDiv.HDiv.fieldL (r • τ.1)) : Euc[d] → Euc[d]) =ᵐ[volume.restrict
        T.1.closedInterior] _
      rw [map_smul, ← restrict_closedInterior_eq_restrict_domain hmesh T.2]
      exact ae_restrict_of_ae (Lp.coeFn_smul r (SobolevDiv.HDiv.field τ.1))
    have hrt : rtPolyVec (((r • τ).2 T.1 T.2).choose) =ᵐ[volume.restrict T.1.closedInterior]
        rtPolyVec (r • (τ.2 T.1 T.2).choose) := by
      refine hrτ.symm.trans (hsm.trans ?_)
      filter_upwards [hτ] with x hx
      ext i; simp [rtPolyVec, hx]
    exact rtPolyVec_eq_of_ae_closedInterior T.1 ((r • τ).2 T.1 T.2).choose_spec.1
      (Submodule.smul_mem _ r (τ.2 T.1 T.2).choose_spec.1) hrt

private instance instFiniteDimensionalLocalRTSpace (d k : ℕ) :
    FiniteDimensional ℝ (localRTSpace d k) := by
  have hle : localRTSpace d k ≤ localBDMSpace d (k + 1) := localRTSpace_le_localBDMSpace_succ d k
  have hbdm : FiniteDimensional ℝ (localBDMSpace d (k + 1)) := by
    have heq : (localBDMSpace d (k + 1)) ≃ₗ[ℝ]
        (Fin d → MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1)) :=
      { toFun := fun v i ↦ ⟨v.1 i,
          (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (mem_localBDMSpace_iff.mp v.2 i)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun f ↦ ⟨fun i ↦ (f i).1, mem_localBDMSpace_iff.mpr fun i ↦
          (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (f i).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have : FiniteDimensional ℝ (Fin d → MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1)) :=
      inferInstance
    exact heq.symm.finiteDimensional
  exact FiniteDimensional.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle)

instance instFiniteDimensionalConformingRTSubmodule [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    FiniteDimensional ℝ (conformingRTSubmodule hmesh k) := by
  refine FiniteDimensional.of_injective (conformingRTCellRep hmesh k) ?_
  rw [injective_iff_map_eq_zero]
  intro τ hτ
  refine Subtype.ext (SobolevDiv.HDiv.ext_field (Lp.ext
    (ae_eq_domain_of_forall_closedInterior hmesh fun T hT ↦ ?_)))
  have hrep : (τ.2 T hT).choose = 0 := congrArg (fun f : mesh → localRTSpace d k ↦ (f ⟨T, hT⟩).1) hτ
  have hzero : (SobolevDiv.HDiv.field (0 : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩) :
      Euc[d] → Euc[d]) =ᵐ[volume.restrict T.closedInterior] 0 := by
    change ((SobolevDiv.HDiv.fieldL (0 : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩)) :
      Euc[d] → Euc[d]) =ᵐ[volume.restrict T.closedInterior] 0
    rw [map_zero, ← restrict_closedInterior_eq_restrict_domain hmesh hT]
    exact ae_restrict_of_ae (Lp.coeFn_zero _ _ _)
  exact ((τ.2 T hT).choose_spec.2.trans (by
    filter_upwards with x; rw [hrep]; ext i; simp [rtPolyVec])).trans hzero.symm

instance instCompleteSpaceConformingRTSubmodule [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    CompleteSpace (conformingRTSubmodule hmesh k) :=
  FiniteDimensional.completeSpace ℝ (conformingRTSubmodule hmesh k)

private lemma integral_contDiff_tsupport_eq {d : ℕ} {Ω : Set Euc[d]} {T : MeshSimplex[d]}
    (hT : interior T.closedInterior ⊆ Ω) {g : Euc[d] → ℝ}
    (htsup : tsupport g ⊆ interior T.closedInterior) (f : Euc[d] → ℝ) :
    (∫ x, g x * f x = ∫ x in Ω, g x * f x) ∧
      (∫ x, g x * f x = ∫ x in T.closedInterior, g x * f x) := by
  have hzero : ∀ x ∉ interior T.closedInterior, g x * f x = 0 := fun x hx ↦ by
    have hx' : x ∉ tsupport g := fun hm ↦ hx (htsup hm)
    simp [image_eq_zero_of_notMem_tsupport hx']
  have h1 : ∫ x in Ω, g x * f x = ∫ x, g x * f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hzero x fun hm ↦ hx (hT hm)
  have h2 : ∫ x in T.closedInterior, g x * f x = ∫ x, g x * f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      hzero x fun hm ↦ hx (interior_subset hm)
  exact ⟨h1.symm, h2.symm⟩

private lemma integral_gradient_tsupport_eq_interior {d : ℕ} {Ω : Set Euc[d]}
    {T : MeshSimplex[d]} (hT : interior T.closedInterior ⊆ Ω) {g : Euc[d] → ℝ}
    (htsup : tsupport g ⊆ interior T.closedInterior) (F : Euc[d] → Euc[d]) :
    ∫ x in Ω, ⟪F x, _root_.gradient g x⟫_ℝ =
      ∫ x in interior T.closedInterior, ⟪F x, _root_.gradient g x⟫_ℝ := by
  have hzero : ∀ x ∉ interior T.closedInterior, ⟪F x, _root_.gradient g x⟫_ℝ = 0 := fun x hx ↦ by
    have hx' : x ∉ tsupport g := fun hm ↦ hx (htsup hm)
    have h0 : g =ᶠ[nhds x] 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hx')
        fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
    simp [_root_.gradient, h0.fderiv_eq]
  have h1 : ∫ x in Ω, ⟪F x, _root_.gradient g x⟫_ℝ = ∫ x, ⟪F x, _root_.gradient g x⟫_ℝ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hzero x fun hm ↦ hx (hT hm)
  have h2 : ∫ x in interior T.closedInterior, ⟪F x, _root_.gradient g x⟫_ℝ =
      ∫ x, ⟪F x, _root_.gradient g x⟫_ℝ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hzero x hx
  exact h1.trans h2.symm

private lemma setIntegral_closedInterior_rtPolyVec_inner_gradient [NeZero d]
    (T : MeshSimplex[d]) (v : Fin d → MvPolynomial (Fin d) ℝ)
    {g : Euc[d] → ℝ} (hg : ContDiff ℝ ∞ g) (htsup : tsupport g ⊆ interior T.closedInterior) :
    ∫ x in T.closedInterior, ⟪rtPolyVec v x, _root_.gradient g x⟫_ℝ =
      -∫ x in T.closedInterior, g x * MvPolynomial.eval x.ofLp (polyDiv v) := by
  have hint_prod : ∀ i : Fin d,
      IntegrableOn (fun x ↦ g x * MvPolynomial.eval x.ofLp (MvPolynomial.pderiv i (v i)))
        T.closedInterior volume := fun i ↦
    (hg.continuous.mul (mvPolynomial_contDiff _).continuous).continuousOn.integrableOn_compact
      (isCompact_closedInterior T)
  have hint_term : ∀ i : Fin d,
      IntegrableOn (fun x ↦ MvPolynomial.eval x.ofLp (v i) *
        fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) T.closedInterior volume := fun i ↦ by
    have hcf : Continuous (fun x : Euc[d] ↦ MvPolynomial.eval x.ofLp (v i) *
        fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) :=
      (mvPolynomial_contDiff (v i)).continuous.mul
        ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact hcf.continuousOn.integrableOn_compact (isCompact_closedInterior T)
  have hterm : ∀ i : Fin d,
      (∫ x in T.closedInterior, MvPolynomial.eval x.ofLp (v i) *
        fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) +
      (∫ x in T.closedInterior, g x * MvPolynomial.eval x.ofLp (MvPolynomial.pderiv i (v i))) =
      0 := fun i ↦ by
    let h : Euc[d] → ℝ := fun x ↦ g x * MvPolynomial.eval x.ofLp (v i)
    have hh_cd : ContDiff ℝ 1 h :=
      (hg.of_le (by simp)).mul ((mvPolynomial_contDiff (v i)).of_le (by simp))
    have hdiv := setIntegral_simplex_closedInterior_fderiv_apply T hh_cd
      (EuclideanSpace.single i (1 : ℝ))
    have hbdy : ∀ j : Fin (d + 1), ∫ x in simplexFace T j, h x ∂μHE[d - 1] = 0 := fun j ↦ by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hfr : x ∈ frontier T.closedInterior :=
        (frontier_closedInterior_eq_iUnion_simplexFace T).symm ▸ Set.mem_iUnion.mpr ⟨j, hx⟩
      have hnot : x ∉ tsupport g := fun hm ↦ hfr.2 (htsup hm)
      simp [h, image_eq_zero_of_notMem_tsupport hnot]
    simp_rw [hbdy, mul_zero, Finset.sum_const_zero] at hdiv
    have hfderiv : ∀ x : Euc[d],
        fderiv ℝ h x (EuclideanSpace.single i (1 : ℝ)) =
          MvPolynomial.eval x.ofLp (v i) * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) +
            g x * MvPolynomial.eval x.ofLp (MvPolynomial.pderiv i (v i)) := fun x ↦ by
      have hdg := hg.differentiable (by simp) x
      have hdv := (mvPolynomial_contDiff (v i)).differentiable (by simp) x
      have hf := (hdg.hasFDerivAt.fun_mul hdv.hasFDerivAt).fderiv
      change fderiv ℝ (fun y ↦ g y * MvPolynomial.eval y.ofLp (v i)) x
          (EuclideanSpace.single i 1) = _
      rw [hf, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        fderiv_mvPolynomial_single]
      ring
    simp_rw [hfderiv] at hdiv
    rwa [integral_add (hint_term i) (hint_prod i)] at hdiv
  have hinner : ∀ x : Euc[d], ⟪rtPolyVec v x, _root_.gradient g x⟫_ℝ =
      ∑ i : Fin d, MvPolynomial.eval x.ofLp (v i) *
        fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) := fun x ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgrad : (_root_.gradient g x) i = fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) := by
      have he1 : (_root_.gradient g x) i =
          ⟪EuclideanSpace.single i (1 : ℝ), _root_.gradient g x⟫_ℝ := by
        rw [PiLp.inner_apply]
        simp [PiLp.single_apply, mul_comm]
      rw [he1, real_inner_comm, ← InnerProductSpace.toDual_symm_apply]
      have hg_at : HasGradientAt g (_root_.gradient g x) x :=
        (hg.differentiable (by simp) x).hasGradientAt
      have hfd := hg_at.hasFDerivAt.fderiv
      rw [hfd, LinearIsometryEquiv.symm_apply_apply]
    rw [RCLike.inner_apply, conj_trivial, hgrad, mul_comm]
    rfl
  have hsum : (∫ x in T.closedInterior, ⟪rtPolyVec v x, _root_.gradient g x⟫_ℝ) +
      ∫ x in T.closedInterior, g x * MvPolynomial.eval x.ofLp (polyDiv v) = 0 := by
    simp_rw [hinner, polyDiv_apply, map_sum, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ ↦ hint_term i,
      integral_finsetSum _ fun i _ ↦ hint_prod i, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ hterm i
  linarith

/-- **Divergence containment**: the weak divergence of every flux in `conformingRTSubmodule hmesh k`
belongs to `brokenPolyL2Submodule hmesh k`. -/
theorem div_mem_brokenPolyL2Submodule_of_mem_conformingRTSubmodule [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {τ : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩} (hτ : τ ∈ conformingRTSubmodule hmesh k) :
    SobolevDiv.HDiv.div τ ∈ brokenPolyL2Submodule hmesh k := by
  intro T hT
  obtain ⟨v, hv, hfield⟩ := hτ T hT
  have hpd_mem : polyDiv v ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k :=
    polyDiv_mem_restrictTotalDegree_of_mem_localRTSpace hv
  let p : Euc[d] → ℝ := fun x ↦ MvPolynomial.eval x.ofLp (polyDiv v)
  refine ⟨p, Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨polyDiv v, hpd_mem, fun _ ↦ rfl⟩, ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hmesh.isBounded.measure_lt_top⟩
  have hint_div : IntegrableOn (SobolevDiv.HDiv.div τ : Euc[d] → ℝ) Ω volume :=
    (Lp.memLp (SobolevDiv.HDiv.div τ)).integrable one_le_two
  have hp_loc : LocallyIntegrableOn p (interior T.closedInterior) volume :=
    (mvPolynomial_contDiff (polyDiv v)).continuous.continuousOn.locallyIntegrableOn
      isOpen_interior.measurableSet
  have hloc : LocallyIntegrableOn (fun x ↦ (SobolevDiv.HDiv.div τ : Euc[d] → ℝ) x - p x)
      (interior T.closedInterior) volume :=
    (hint_div.mono_set (hmesh.interior_subset hT)).locallyIntegrableOn.sub hp_loc
  have hae_int : ∀ᵐ x ∂volume.restrict (interior T.closedInterior),
      (SobolevDiv.HDiv.div τ : Euc[d] → ℝ) x = p x := by
    rw [ae_restrict_iff' isOpen_interior.measurableSet]
    refine (IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_interior hloc ?_).mono
      fun x hx hmem ↦ sub_eq_zero.mp (hx hmem)
    intro g hg hsupp htsup
    have htsup_Ω : tsupport g ⊆ Ω := htsup.trans (hmesh.interior_subset hT)
    let φ : 𝓓(⟨Ω, hmesh.isOpen⟩, ℝ) := TestFunction.mk g hg hsupp htsup_Ω
    have hpair := (SobolevDiv.mem_hDivSubmodule_iff.mp τ.2) φ
    have hfield_int :
        ⟪SobolevDiv.HDiv.field τ,
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ω, hmesh.isOpen⟩ 2 φ)⟫_ℝ =
        ∫ x in Ω, ⟪(SobolevDiv.HDiv.field τ : Euc[d] → Euc[d]) x, _root_.gradient g x⟫_ℝ := by
      rw [l2_vec_inner_eq_setIntegral, TauCeti.W1p.gradient_ofTestFunctionₗ]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      rw [hx]; rfl
    have hdiv_int :
        ⟪SobolevDiv.HDiv.div τ,
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ω, hmesh.isOpen⟩ 2 φ)⟫_ℝ =
        ∫ x in Ω, g x * (SobolevDiv.HDiv.div τ : Euc[d] → ℝ) x := by
      rw [l2_real_inner_eq_setIntegral, TauCeti.W1p.value_ofTestFunctionₗ]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      rw [hx, mul_comm]; rfl
    rw [SobolevDiv.HDiv.coe_fst, SobolevDiv.HDiv.coe_snd, hfield_int, hdiv_int] at hpair
    have hfield_eq :
        ∫ x in Ω, ⟪(SobolevDiv.HDiv.field τ : Euc[d] → Euc[d]) x, _root_.gradient g x⟫_ℝ =
        ∫ x in T.closedInterior, ⟪rtPolyVec v x, _root_.gradient g x⟫_ℝ := by
      rw [integral_gradient_tsupport_eq_interior (hmesh.interior_subset hT) htsup,
        setIntegral_congr_set (ae_eq_volume_interior_closedInterior T)]
      exact setIntegral_congr_ae (isClosed_closedInterior T).measurableSet
        (ae_imp_of_ae_restrict hfield |>.mono fun x hx hmem ↦ by rw [hx hmem])
    have hdiv_rt := setIntegral_closedInterior_rtPolyVec_inner_gradient T v hg htsup
    have h1 := (integral_contDiff_tsupport_eq (hmesh.interior_subset hT) htsup
      (SobolevDiv.HDiv.div τ : Euc[d] → ℝ)).1
    have h2 := (integral_contDiff_tsupport_eq (hmesh.interior_subset hT) htsup p).2
    have heq : ∫ x, g x * (SobolevDiv.HDiv.div τ : Euc[d] → ℝ) x = ∫ x, g x * p x := by
      linarith [hpair, hfield_eq, hdiv_rt, h1, h2]
    have hint_gdiv : Integrable (fun x ↦ g x * (SobolevDiv.HDiv.div τ : Euc[d] → ℝ) x) :=
      φ.integrable_smul hint_div.locallyIntegrableOn
    have hp_loc_Ω : LocallyIntegrableOn p Ω volume :=
      (mvPolynomial_contDiff (polyDiv v)).continuous.continuousOn.locallyIntegrableOn
        hmesh.isOpen.measurableSet
    have hint_gp : Integrable (fun x ↦ g x * p x) :=
      φ.integrable_smul hp_loc_Ω
    change ∫ x, g x * ((SobolevDiv.HDiv.div τ : Euc[d] → ℝ) x - p x) = 0
    simp_rw [mul_sub]
    rw [integral_sub hint_gdiv hint_gp, heq, sub_self]
  exact (Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T)).symm ▸ hae_int

theorem const_mem_conformingRTSubmodule [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (c : Euc[d]) :
    @SobolevDiv.HDiv.const Euc[d] _ _ _ _ _ volume _ ⟨Ω, hmesh.isOpen⟩
        ⟨by simpa using hmesh.isBounded.measure_lt_top⟩ c ∈
      conformingRTSubmodule hmesh k := by
  intro T hT
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hmesh.isBounded.measure_lt_top⟩
  refine ⟨fun i ↦ MvPolynomial.C (c i), localBDMSpace_le_localRTSpace d k
    (mem_localBDMSpace_iff.mpr fun i ↦ by simp), ?_⟩
  have hfc : (SobolevDiv.HDiv.field (SobolevDiv.HDiv.const (mu := volume)
      (Ω := ⟨Ω, hmesh.isOpen⟩) c) : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω] fun _ ↦ c := by
    rw [SobolevDiv.HDiv.field_const]
    exact Lp.coeFn_const 2 (volume.restrict Ω) c
  rw [← restrict_closedInterior_eq_restrict_domain hmesh hT]
  refine (ae_restrict_of_ae hfc).mono fun x hx ↦ ?_
  rw [hx]
  ext i
  simp [rtPolyVec]

private noncomputable def radialCoordW1p {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (i : Fin d) : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 :=
  (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume)
    (Omega := ⟨Ω, hmesh.isOpen⟩) (p := 2) hmesh.isBounded (EuclideanSpace.proj i)).choose

/-- The radial identity vector field `x ↦ x` as an element of `H(div, Ω)` with weak divergence
equal to `d` a.e. on `Ω`. -/
def radialIdentityHDiv (hmesh : IsConformingMesh Ω mesh σ Q) :
    SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩ :=
  SobolevDiv.sobolevH1VecToHDivL (WithLp.toLp 2 (radialCoordW1p hmesh))

theorem field_radialIdentityHDiv_ae (hmesh : IsConformingMesh Ω mesh σ Q) :
    (SobolevDiv.HDiv.field (radialIdentityHDiv hmesh) : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω]
      id := by
  have hcoord : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict Ω,
      TauCeti.W1p.value (radialCoordW1p hmesh i) x = x i := fun i ↦
    (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume)
      (Omega := ⟨Ω, hmesh.isOpen⟩) (p := 2) hmesh.isBounded (EuclideanSpace.proj i)).choose_spec.1
  filter_upwards [SobolevDiv.field_sobolevH1VecToHDivL_ae (WithLp.toLp 2 (radialCoordW1p hmesh)),
    ae_all_iff.2 hcoord] with x h1 h2
  change SobolevDiv.HDiv.field (radialIdentityHDiv hmesh) x = x
  rw [radialIdentityHDiv, h1]
  ext i
  exact h2 i

theorem div_radialIdentityHDiv_ae (hmesh : IsConformingMesh Ω mesh σ Q) :
    (SobolevDiv.HDiv.div (radialIdentityHDiv hmesh) : Euc[d] → ℝ) =ᵐ[volume.restrict Ω]
      fun _ ↦ (d : ℝ) := by
  rw [radialIdentityHDiv, SobolevDiv.div_sobolevH1VecToHDivL, TauCeti.PDE.sobolevDivL_apply]
  have hcoord : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict Ω,
      (TauCeti.PDE.w1pPartialDerivL i (radialCoordW1p hmesh i) : Euc[d] → ℝ) x = 1 :=
    fun i ↦ by
      have hg : (TauCeti.W1p.gradient (radialCoordW1p hmesh i) : Euc[d] → Euc[d]) =ᵐ[
          volume.restrict Ω]
          fun _ ↦ (InnerProductSpace.toDual ℝ Euc[d]).symm (EuclideanSpace.proj i) :=
        (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume)
          (Omega := ⟨Ω, hmesh.isOpen⟩) (p := 2) hmesh.isBounded
          (EuclideanSpace.proj i)).choose_spec.2
      filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae i (radialCoordW1p hmesh i), hg] with
        x hx1 hx2
      rw [hx1, hx2, InnerProductSpace.toDual_symm_apply]
      simp
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin d))
      (fun i ↦ TauCeti.PDE.w1pPartialDerivL i (radialCoordW1p hmesh i)),
    ae_all_iff.2 hcoord] with x hsum h1
  change (∑ i : Fin d, TauCeti.PDE.w1pPartialDerivL i (radialCoordW1p hmesh i)) x = (d : ℝ)
  rw [hsum]
  simp [h1]

theorem radialIdentityHDiv_mem_conformingRTSubmodule [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    radialIdentityHDiv hmesh ∈ conformingRTSubmodule hmesh k := by
  intro T hT
  have h1 : (1 : MvPolynomial (Fin d) ℝ).IsHomogeneous 0 := MvPolynomial.isHomogeneous_one _ _
  have hv0 : polyMulX (1 : MvPolynomial (Fin d) ℝ) ∈ localRTSpace d 0 :=
    mem_localRTSpace_iff.mpr ⟨0, Submodule.zero_mem _, 1, h1, by simp⟩
  refine ⟨polyMulX 1, localRTSpace_mono (Nat.zero_le k) hv0, ?_⟩
  rw [← restrict_closedInterior_eq_restrict_domain hmesh hT]
  refine (ae_restrict_of_ae (field_radialIdentityHDiv_ae hmesh)).mono fun x hx ↦ ?_
  rw [hx]
  ext i
  simp [rtPolyVec, polyMulX_apply]

end ConformingRT

end FiniteElement

end
