/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.AccretiveSum.Basic
public import PaperLib.Analysis.Semigroups.WeightedEvolution.MultOp
public import PaperLib.Analysis.Semigroups.WeightedEvolution.TimeDeriv
public import PaperLib.Analysis.Semigroups.WeightedEvolution.WeightedLp
public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp

import PaperLib.Analysis.UnboundedOperator.AccretiveSum.Commutant
import PaperLib.Analysis.UnboundedOperator.AccretiveSum.Relation
import PaperLib.Analysis.Semigroups.WeightedEvolution.Commutator
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Canonical Spatial Operator Lifting $A_\rho$ on $L_{2,\rho}(\mathbb{R}; H)$

This module constructs the canonical pointwise lifting `spatialLift ρ A` of a partially defined
linear operator `A : H →ₗ.[ℝ] H` to `WeightedL2 ρ H := Lp H 2 (expWeightMeasure ρ)`,
proved under standard Lean axioms:

1. **Graph-based construction**: `spatialLiftDomain ρ A` consists of `u : WeightedL2 ρ H` admitting
   `v : WeightedL2 ρ H` with `(u t, v t) ∈ A.graph` for `volume`-a.e. `t : ℝ`, and
   `spatialLift ρ A` maps `u ↦ v`.
2. **Closedness, accretivity, m-accretivity, resolvent, and adjoint**:
   - if `A.IsClosed`, then `(spatialLift ρ A).IsClosed` (`isClosed_spatialLift`);
   - if `A.IsAccretive`, then `(spatialLift ρ A).IsAccretive` (`isAccretive_spatialLift`);
   - if `PaperLib.LinearPMap.IsMAccretive A`, then
     `PaperLib.LinearPMap.IsMAccretive (spatialLift ρ A)` (`isMAccretive_spatialLift`), with
     resolvent `PaperLib.LinearPMap.invAddSmul (spatialLift ρ A) ε =`
     `(PaperLib.LinearPMap.invAddSmul A ε).compLpL 2 (expWeightMeasure ρ)` and adjoint
     `(spatialLift ρ A)† = spatialLift ρ (A†)`.
3. **Elementary tensor smooth core**: `elementaryTestSubmodule ρ A.domain` lies in
   `(timeDeriv ρ H).domain ⊓ (spatialLift ρ A).domain` (and is dense when `A` is densely defined),
   and is a core for `spatialLift ρ A` whenever `A` is closed
   (`hasCore_elementaryTestSubmodule_spatialLift`), via `WithLp 2 (H × H)` orthogonal projection.
4. **Commutation with `timeDeriv` and `multOp`**: constant liftings `B.compLpL` commute with
   `timeDeriv ρ H` (`compLpL_pcomp_timeDeriv_le`), whence `(I + ε₁ ∂₀)⁻¹` and `(I + ε₂ A_ρ)⁻¹`
   commute (`invAddSmul_timeDeriv_comp_invAddSmul_spatialLift`); and if `M t A ⊆ A (M t)` a.e.,
   then `M(m₀) A_ρ ⊆ A_ρ M(m₀)` (`multOp_pcomp_spatialLift_le`).

## Main definitions

* `PaperLib.WeightedEvolution.spatialLiftDomain`, `PaperLib.WeightedEvolution.spatialLift`.

## Main results

* `PaperLib.WeightedEvolution.mem_spatialLiftDomain_iff`,
  `PaperLib.WeightedEvolution.mem_spatialLift_domain_iff`,
  `PaperLib.WeightedEvolution.mem_graph_spatialLift_ae`,
  `PaperLib.WeightedEvolution.spatialLift_eq_of_mem_graph_ae`.
* `PaperLib.WeightedEvolution.isClosed_spatialLift`,
  `PaperLib.WeightedEvolution.isAccretive_spatialLift`,
  `PaperLib.WeightedEvolution.isMAccretive_spatialLift`,
  `PaperLib.WeightedEvolution.invAddSmul_spatialLift_eq`,
  `PaperLib.WeightedEvolution.resolvent_spatialLift_eq`,
  `PaperLib.WeightedEvolution.adjoint_spatialLift_eq`.
* `PaperLib.WeightedEvolution.testFunWeightedL2_tensor_mem_spatialLift_domain`,
  `PaperLib.WeightedEvolution.spatialLift_testFunWeightedL2_tensor`,
  `PaperLib.WeightedEvolution.elementaryTestSubmodule_le_spatialLift_domain`,
  `PaperLib.WeightedEvolution.elementaryTestSubmodule_le_inf_timeDeriv_spatialLift`,
  `PaperLib.WeightedEvolution.dense_inf_timeDeriv_spatialLift_domain`,
  `PaperLib.WeightedEvolution.hasCore_elementaryTestSubmodule_spatialLift`,
  `PaperLib.WeightedEvolution.hasCore_inf_timeDeriv_spatialLift_domain`.
* `PaperLib.WeightedEvolution.compLpL_pcomp_timeDeriv_le`,
  `PaperLib.WeightedEvolution.invAddSmul_timeDeriv_comp_invAddSmul_spatialLift`,
  `PaperLib.WeightedEvolution.multOp_pcomp_spatialLift_le`.

## References

* R. Picard, *A structural observation for linear material laws in classical mathematical physics*,
  Math. Methods Appl. Sci. **32** (2009), no. 14, 1768–1803, `doi:10.1002/mma.1110`.
* G. Lumer and R. S. Phillips, *Dissipative operators in a Banach space*,
  Pacific J. Math. **11** (1961), 679–698, `doi:10.2140/pjm.1961.11.679`.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Springer, 2000, `doi:10.1007/b97696`.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983, `doi:10.1007/978-1-4612-5561-1`.
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*,
  Birkhäuser, 1995, `doi:10.1007/978-3-0348-9234-6`.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open PaperLib.LinearPMap (pcomp)
open scoped ContDiff ENNReal InnerProductSpace LinearPMap Distributions Topology

namespace PaperLib.WeightedEvolution

section DefinitionAndBasic

variable {ρ : ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem eq_of_mem_graph_ae {A : H →ₗ.[ℝ] H} {u v₁ v₂ : ℝ → H}
    (h₁ : ∀ᵐ t ∂volume, (u t, v₁ t) ∈ (A.graph : Set (H × H)))
    (h₂ : ∀ᵐ t ∂volume, (u t, v₂ t) ∈ (A.graph : Set (H × H))) :
    v₁ =ᵐ[expWeightMeasure ρ] v₂ := by
  refine (expWeightMeasure_absolutelyContinuous_volume ρ).ae_eq ?_
  filter_upwards [h₁, h₂] with t ht₁ ht₂
  have hsub : (u t - u t, v₁ t - v₂ t) ∈ (A.graph : Set (H × H)) := A.graph.sub_mem ht₁ ht₂
  rw [sub_self] at hsub
  exact sub_eq_zero.mp (A.graph_fst_eq_zero_snd hsub rfl)

/-- Domain `L_{2,ρ}(ℝ; dom(A))` of the canonical spatial lifting `spatialLift ρ A`, consisting of
`u : WeightedL2 ρ H` admitting `v : WeightedL2 ρ H` with `(u t, v t) ∈ A.graph` for
`volume`-a.e. `t : ℝ`. -/
def spatialLiftDomain (ρ : ℝ) (A : H →ₗ.[ℝ] H) : Submodule ℝ (WeightedL2 ρ H) where
  carrier := { u : WeightedL2 ρ H | ∃ v : WeightedL2 ρ H,
    ∀ᵐ t ∂volume, ((u : ℝ → H) t, (v : ℝ → H) t) ∈ (A.graph : Set (H × H)) }
  zero_mem' := by
    refine ⟨0, ?_⟩
    filter_upwards [(volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
      (Lp.coeFn_zero H 2 (expWeightMeasure ρ))] with t ht
    rw [ht]
    exact A.graph.zero_mem
  add_mem' := by
    rintro u₁ u₂ ⟨v₁, h₁⟩ ⟨v₂, h₂⟩
    refine ⟨v₁ + v₂, ?_⟩
    filter_upwards [(volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq (Lp.coeFn_add u₁ u₂),
      (volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq (Lp.coeFn_add v₁ v₂),
      h₁, h₂] with t hu hv ht₁ ht₂
    rw [hu, Pi.add_apply, hv, Pi.add_apply]
    exact A.graph.add_mem ht₁ ht₂
  smul_mem' := by
    rintro c u ⟨v, h⟩
    refine ⟨c • v, ?_⟩
    filter_upwards [(volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq (Lp.coeFn_smul c u),
      (volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq (Lp.coeFn_smul c v),
      h] with t hu hv ht
    rw [hu, Pi.smul_apply, hv, Pi.smul_apply]
    exact A.graph.smul_mem c ht

/-- Membership characterization for `spatialLiftDomain`. -/
theorem mem_spatialLiftDomain_iff {A : H →ₗ.[ℝ] H} (u : WeightedL2 ρ H) :
    u ∈ spatialLiftDomain ρ A ↔ ∃ v : WeightedL2 ρ H,
      ∀ᵐ t ∂volume, ((u : ℝ → H) t, (v : ℝ → H) t) ∈ (A.graph : Set (H × H)) := Iff.rfl

/-- Canonical spatial lifting `A_ρ : WeightedL2 ρ H →ₗ.[ℝ] WeightedL2 ρ H` acting pointwise a.e.
by `(u(t), (A_ρ u)(t)) ∈ A.graph`. -/
def spatialLift (ρ : ℝ) (A : H →ₗ.[ℝ] H) : WeightedL2 ρ H →ₗ.[ℝ] WeightedL2 ρ H where
  domain := spatialLiftDomain ρ A
  toFun :=
    { toFun := fun u ↦ u.2.choose
      map_add' := fun u₁ u₂ ↦ by
        apply Lp.ext
        have hsum : ∀ᵐ t ∂volume, (((u₁ + u₂ : WeightedL2 ρ H) : ℝ → H) t,
            ((u₁.2.choose + u₂.2.choose : WeightedL2 ρ H) : ℝ → H) t) ∈
              (A.graph : Set (H × H)) := by
          filter_upwards [(volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
              (Lp.coeFn_add u₁.1 u₂.1),
            (volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
              (Lp.coeFn_add u₁.2.choose u₂.2.choose),
            u₁.2.choose_spec, u₂.2.choose_spec] with t hu hv h1 h2
          rw [hu, Pi.add_apply, hv, Pi.add_apply]
          exact A.graph.add_mem h1 h2
        exact eq_of_mem_graph_ae (u₁ + u₂).2.choose_spec hsum
      map_smul' := fun c u ↦ by
        apply Lp.ext
        have hsmul : ∀ᵐ t ∂volume, (((c • u : WeightedL2 ρ H) : ℝ → H) t,
            ((c • u.2.choose : WeightedL2 ρ H) : ℝ → H) t) ∈ (A.graph : Set (H × H)) := by
          filter_upwards [(volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
              (Lp.coeFn_smul c u.1),
            (volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
              (Lp.coeFn_smul c u.2.choose),
            u.2.choose_spec] with t hu hv h1
          rw [hu, Pi.smul_apply, hv, Pi.smul_apply]
          exact A.graph.smul_mem c h1
        exact eq_of_mem_graph_ae (c • u).2.choose_spec hsmul }

/-- Domain characterization for `spatialLift ρ A`. -/
theorem mem_spatialLift_domain_iff {A : H →ₗ.[ℝ] H} (u : WeightedL2 ρ H) :
    u ∈ (spatialLift ρ A).domain ↔ ∃ v : WeightedL2 ρ H,
      ∀ᵐ t ∂volume, ((u : ℝ → H) t, (v : ℝ → H) t) ∈ (A.graph : Set (H × H)) := Iff.rfl

/-- Pointwise a.e. graph membership `(u t, (spatialLift ρ A u) t) ∈ A.graph`. -/
theorem mem_graph_spatialLift_ae {A : H →ₗ.[ℝ] H} (u : (spatialLift ρ A).domain) :
    ∀ᵐ t ∂volume, ((u : ℝ → H) t, ((spatialLift ρ A u : WeightedL2 ρ H) : ℝ → H) t) ∈
      (A.graph : Set (H × H)) :=
  u.2.choose_spec

/-- Uniqueness characterization for `spatialLift ρ A`: any `v : WeightedL2 ρ H` satisfying
`(u t, v t) ∈ A.graph` a.e. places `u ∈ (spatialLift ρ A).domain` with `spatialLift ρ A ⟨u, _⟩ = v`.
-/
theorem spatialLift_eq_of_mem_graph_ae {A : H →ₗ.[ℝ] H} {u v : WeightedL2 ρ H}
    (h : ∀ᵐ t ∂volume, ((u : ℝ → H) t, (v : ℝ → H) t) ∈ (A.graph : Set (H × H))) :
    ∃ hu : u ∈ (spatialLift ρ A).domain, spatialLift ρ A ⟨u, hu⟩ = v :=
  ⟨⟨v, h⟩, Lp.ext (eq_of_mem_graph_ae (⟨v, h⟩ : u ∈ (spatialLift ρ A).domain).choose_spec h)⟩

/-- If `A : H →ₗ.[ℝ] H` is closed, then `spatialLift ρ A` is closed. -/
theorem isClosed_spatialLift (ρ : ℝ) {A : H →ₗ.[ℝ] H} (hA : A.IsClosed) :
    (spatialLift ρ A).IsClosed := by
  rw [LinearPMap.IsClosed]
  refine IsSeqClosed.isClosed fun f p hf hp ↦ ?_
  have hu : Tendsto (fun n ↦ (f n).1) atTop (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp hp
  have hv : Tendsto (fun n ↦ (f n).2) atTop (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp hp
  obtain ⟨φ₁, hφ₁_mono, hφ₁⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂_mono, hφ₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hv.comp hφ₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hu_ae : ∀ᵐ t ∂volume,
      Tendsto (fun n ↦ ((f (ψ n)).1 : ℝ → H) t) atTop (𝓝 ((p.1 : ℝ → H) t)) :=
    (volume_absolutelyContinuous_expWeightMeasure ρ)
      (hφ₁.mono fun t ht ↦ ht.comp hφ₂_mono.tendsto_atTop)
  have hv_ae : ∀ᵐ t ∂volume,
      Tendsto (fun n ↦ ((f (ψ n)).2 : ℝ → H) t) atTop (𝓝 ((p.2 : ℝ → H) t)) :=
    (volume_absolutelyContinuous_expWeightMeasure ρ) hφ₂
  have hmem_ae : ∀ n : ℕ, ∀ᵐ t ∂volume,
      (((f (ψ n)).1 : ℝ → H) t, ((f (ψ n)).2 : ℝ → H) t) ∈ (A.graph : Set (H × H)) := fun n ↦ by
    obtain ⟨u, hu1, hu2⟩ := (spatialLift ρ A).mem_graph_iff.mp (hf (ψ n))
    rw [← hu1, ← hu2]
    exact mem_graph_spatialLift_ae u
  have hp_graph : ∀ᵐ t ∂volume,
      ((p.1 : ℝ → H) t, (p.2 : ℝ → H) t) ∈ (A.graph : Set (H × H)) := by
    filter_upwards [hu_ae, hv_ae, ae_all_iff.mpr hmem_ae] with t hut hvt htmem
    exact hA.mem_of_tendsto (hut.prodMk_nhds hvt) (Eventually.of_forall htmem)
  obtain ⟨hp_dom, hp_eq⟩ := spatialLift_eq_of_mem_graph_ae hp_graph
  exact (spatialLift ρ A).mem_graph_iff.mpr ⟨⟨p.1, hp_dom⟩, rfl, hp_eq⟩

end DefinitionAndBasic

section AccretiveAndAdjoint

variable {ρ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `A : H →ₗ.[ℝ] H` is accretive, then `spatialLift ρ A` is accretive. -/
theorem isAccretive_spatialLift (ρ : ℝ) {A : H →ₗ.[ℝ] H} (hA : A.IsAccretive) :
    (spatialLift ρ A).IsAccretive := by
  rw [LinearPMap.isAccretive_iff]
  intro u
  rw [RCLike.re_to_real, WeightedL2.inner_eq_integral_volume]
  refine integral_nonneg_of_ae ?_
  filter_upwards [mem_graph_spatialLift_ae u] with t ht
  obtain ⟨x, hx1, hx2⟩ := A.mem_graph_iff.mp ht
  have h1 : (u : ℝ → H) t = (x : H) := hx1.symm
  have h2 : ((spatialLift ρ A u : WeightedL2 ρ H) : ℝ → H) t = A x := hx2.symm
  rw [h1, h2]
  have hacc := (LinearPMap.isAccretive_iff A).mp hA x
  rw [RCLike.re_to_real] at hacc
  exact mul_nonneg (Real.exp_pos _).le hacc

private theorem mem_spatialLift_domain_compLpL_of_comp {A : H →ₗ.[ℝ] H} {B C : H →L[ℝ] H}
    (hBC : ∀ x : H, ∃ hx : B x ∈ A.domain, A ⟨B x, hx⟩ = C x) (u : WeightedL2 ρ H) :
    ∃ hu : B.compLpL 2 (expWeightMeasure ρ) u ∈ (spatialLift ρ A).domain,
      spatialLift ρ A ⟨B.compLpL 2 (expWeightMeasure ρ) u, hu⟩ =
        C.compLpL 2 (expWeightMeasure ρ) u := by
  have hgraph : ∀ᵐ t ∂volume,
      ((B.compLpL 2 (expWeightMeasure ρ) u : ℝ → H) t,
        (C.compLpL 2 (expWeightMeasure ρ) u : ℝ → H) t) ∈ (A.graph : Set (H × H)) := by
    filter_upwards [(volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
        (B.coeFn_compLpL (p := 2) (μ := expWeightMeasure ρ) u),
      (volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
        (C.coeFn_compLpL (p := 2) (μ := expWeightMeasure ρ) u)] with t hB hC
    rw [hB, hC]
    obtain ⟨hx, hAx⟩ := hBC ((u : ℝ → H) t)
    exact A.mem_graph_iff.mpr ⟨⟨B ((u : ℝ → H) t), hx⟩, rfl, hAx⟩
  exact spatialLift_eq_of_mem_graph_ae hgraph

variable [CompleteSpace H]

/-- If `A : H →ₗ.[ℝ] H` is m-accretive, then `spatialLift ρ A` is m-accretive for every `ρ : ℝ`. -/
theorem isMAccretive_spatialLift (ρ : ℝ) {A : H →ₗ.[ℝ] H}
    (hA : PaperLib.LinearPMap.IsMAccretive A) :
    PaperLib.LinearPMap.IsMAccretive (spatialLift ρ A) := by
  rw [PaperLib.LinearPMap.isMAccretive_iff]
  refine ⟨isAccretive_spatialLift ρ hA.isAccretive, 1, one_pos, fun y ↦ ?_⟩
  let R : H →L[ℝ] H := PaperLib.LinearPMap.invAddSmul A 1
  let C : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - R
  have hRC : ∀ x : H, ∃ hx : R x ∈ A.domain, A ⟨R x, hx⟩ = C x := fun x ↦ by
    refine ⟨PaperLib.LinearPMap.invAddSmul_mem_domain hA one_pos x, ?_⟩
    simpa only [C, inv_one, one_smul, sub_apply, ContinuousLinearMap.coe_id', id_eq] using
      PaperLib.LinearPMap.apply_invAddSmul_eq hA one_pos x
  obtain ⟨hxdom, hxeq⟩ := mem_spatialLift_domain_compLpL_of_comp (ρ := ρ) hRC y
  refine ⟨⟨R.compLpL 2 (expWeightMeasure ρ) y, hxdom⟩, ?_⟩
  change spatialLift ρ A ⟨R.compLpL 2 (expWeightMeasure ρ) y, hxdom⟩ +
      (1 : ℝ) • R.compLpL 2 (expWeightMeasure ρ) y = y
  rw [hxeq, one_smul]
  dsimp only [C]
  have hsub : (ContinuousLinearMap.id ℝ H - R).compLpL 2 (expWeightMeasure ρ) =
      ContinuousLinearMap.id ℝ (WeightedL2 ρ H) - R.compLpL 2 (expWeightMeasure ρ) := by
    refine ContinuousLinearMap.ext fun z ↦ Lp.ext ?_
    have hz : (ContinuousLinearMap.id ℝ (WeightedL2 ρ H) -
        R.compLpL 2 (expWeightMeasure ρ)) z = z - R.compLpL 2 (expWeightMeasure ρ) z := by
      simp only [sub_apply, ContinuousLinearMap.coe_id', id_eq]
    rw [hz]
    filter_upwards [(ContinuousLinearMap.id ℝ H - R).coeFn_compLpL (p := 2)
        (μ := expWeightMeasure ρ) z,
      Lp.coeFn_sub z (R.compLpL 2 (expWeightMeasure ρ) z),
      R.coeFn_compLpL (p := 2) (μ := expWeightMeasure ρ) z] with t h1 h2 h3
    rw [h1, h2, Pi.sub_apply, h3]
    simp only [sub_apply, ContinuousLinearMap.coe_id', id_eq]
  rw [hsub]
  simp

/-- Resolvent formula `(I + eps A_ρ)⁻¹ = ((I + eps A)⁻¹).compLpL 2 (expWeightMeasure ρ)` for
m-accretive `A` and `eps > 0`. -/
theorem invAddSmul_spatialLift_eq (ρ : ℝ) {A : H →ₗ.[ℝ] H}
    (hA : PaperLib.LinearPMap.IsMAccretive A) {eps : ℝ} (heps : 0 < eps) :
    PaperLib.LinearPMap.invAddSmul (spatialLift ρ A) eps =
      (PaperLib.LinearPMap.invAddSmul A eps).compLpL 2 (expWeightMeasure ρ) := by
  have hLift : PaperLib.LinearPMap.IsMAccretive (spatialLift ρ A) :=
    isMAccretive_spatialLift ρ hA
  let R : H →L[ℝ] H := PaperLib.LinearPMap.invAddSmul A eps
  let C : H →L[ℝ] H := eps⁻¹ • (ContinuousLinearMap.id ℝ H - R)
  have hRC : ∀ x : H, ∃ hx : R x ∈ A.domain, A ⟨R x, hx⟩ = C x := fun x ↦ by
    refine ⟨PaperLib.LinearPMap.invAddSmul_mem_domain hA heps x, ?_⟩
    simpa only [C, smul_apply, sub_apply, ContinuousLinearMap.coe_id', id_eq] using
      PaperLib.LinearPMap.apply_invAddSmul_eq hA heps x
  refine ContinuousLinearMap.ext fun y ↦ ?_
  obtain ⟨hxdom, hxeq⟩ := mem_spatialLift_domain_compLpL_of_comp (ρ := ρ) hRC y
  have hadd : R.compLpL 2 (expWeightMeasure ρ) y +
      eps • spatialLift ρ A ⟨R.compLpL 2 (expWeightMeasure ρ) y, hxdom⟩ = y := by
    rw [hxeq]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (R.compLpL 2 (expWeightMeasure ρ) y)
        (eps • C.compLpL 2 (expWeightMeasure ρ) y),
      Lp.coeFn_smul eps (C.compLpL 2 (expWeightMeasure ρ) y),
      R.coeFn_compLpL (p := 2) (μ := expWeightMeasure ρ) y,
      C.coeFn_compLpL (p := 2) (μ := expWeightMeasure ρ) y] with t hadd hsm hR hC
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hR, hC]
    change R ((y : ℝ → H) t) + eps • (eps⁻¹ • ((y : ℝ → H) t - R ((y : ℝ → H) t))) =
      (y : ℝ → H) t
    rw [smul_smul, mul_inv_cancel₀ heps.ne', one_smul]
    module
  have hleft := PaperLib.LinearPMap.invAddSmul_apply_add_smul hLift heps
    ⟨R.compLpL 2 (expWeightMeasure ρ) y, hxdom⟩
  rw [hadd] at hleft
  simpa only [R] using hleft

/-- Resolvent formula `(spatialLift ρ A).resolvent (-lam) = (A.resolvent (-lam)).compLpL ...` for
m-accretive `A` and `lam > 0`. -/
theorem resolvent_spatialLift_eq (ρ : ℝ) {A : H →ₗ.[ℝ] H}
    (hA : PaperLib.LinearPMap.IsMAccretive A) {lam : ℝ} (hlam : 0 < lam) :
    (spatialLift ρ A).resolvent (-lam) =
      (A.resolvent (-lam)).compLpL 2 (expWeightMeasure ρ) := by
  have heps : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hinv := invAddSmul_spatialLift_eq ρ hA heps
  rw [PaperLib.LinearPMap.invAddSmul_def, inv_inv, PaperLib.LinearPMap.invAddSmul_def, inv_inv,
    ContinuousLinearMap.smul_compLpL] at hinv
  have hne : (-lam : ℝ) ≠ 0 := neg_ne_zero.mpr hlam.ne'
  have heq := congrArg ((-lam)⁻¹ • ·) hinv
  simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using heq

/-- **Adjoint of spatial lifting**: if `A : H →ₗ.[ℝ] H` is m-accretive, then
`(spatialLift ρ A)† = spatialLift ρ (A†)`. -/
theorem adjoint_spatialLift_eq (ρ : ℝ) {A : H →ₗ.[ℝ] H}
    (hA : PaperLib.LinearPMap.IsMAccretive A) :
    (spatialLift ρ A)† = spatialLift ρ (A†) := by
  have hLift : PaperLib.LinearPMap.IsMAccretive (spatialLift ρ A) :=
    isMAccretive_spatialLift ρ hA
  have hAdjLift : PaperLib.LinearPMap.IsMAccretive (spatialLift ρ (A†)) :=
    isMAccretive_spatialLift ρ hA.adjoint
  have hfa : (spatialLift ρ A).IsFormalAdjoint (spatialLift ρ (A†)) := by
    intro u v
    rw [WeightedL2.inner_eq_integral_volume, WeightedL2.inner_eq_integral_volume]
    refine integral_congr_ae ?_
    filter_upwards [mem_graph_spatialLift_ae u, mem_graph_spatialLift_ae v] with t htu htv
    obtain ⟨x, hx1, hx2⟩ := A.mem_graph_iff.mp htu
    obtain ⟨y, hy1, hy2⟩ := A†.mem_graph_iff.mp htv
    have hx1' : (u : ℝ → H) t = (x : H) := hx1.symm
    have hx2' : ((spatialLift ρ A u : WeightedL2 ρ H) : ℝ → H) t = A x := hx2.symm
    have hy1' : (v : ℝ → H) t = (y : H) := hy1.symm
    have hy2' : ((spatialLift ρ (A†) v : WeightedL2 ρ H) : ℝ → H) t = A† y := hy2.symm
    have hadj := (LinearPMap.adjoint_isFormalAdjoint hA.dense_domain y x).symm
    rw [hx1', hx2', hy1', hy2']
    congr 1
    exact (real_inner_comm _ _).trans (hadj.trans (real_inner_comm _ _))
  have hle : spatialLift ρ (A†) ≤ (spatialLift ρ A)† := hfa.le_adjoint hLift.dense_domain
  exact (hAdjLift.eq_of_le_of_isAccretive hLift.isAccretive_adjoint hle).symm

end AccretiveAndAdjoint

section SmoothCore

variable {ρ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Every elementary tensor test function `t ↦ φ t • x` with `x ∈ A.domain` belongs to
`(spatialLift ρ A).domain`. -/
theorem testFunWeightedL2_tensor_mem_spatialLift_domain {A : H →ₗ.[ℝ] H}
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) {x : H} (hx : x ∈ A.domain) :
    testFunWeightedL2 ρ H (tensorTestFun φ x) ∈ (spatialLift ρ A).domain := by
  refine ⟨testFunWeightedL2 ρ H (tensorTestFun φ (A ⟨x, hx⟩)), ?_⟩
  filter_upwards [coeFn_testFunWeightedL2 ρ (tensorTestFun φ x),
    coeFn_testFunWeightedL2 ρ (tensorTestFun φ (A ⟨x, hx⟩))] with t h1 h2
  rw [h1, h2, tensorTestFun_apply, tensorTestFun_apply]
  exact A.graph.smul_mem (φ t) (A.mem_graph ⟨x, hx⟩)

omit [CompleteSpace H] in
/-- Evaluation of `spatialLift ρ A` on an elementary tensor test function `t ↦ φ t • x`
(`x ∈ A.domain`). -/
theorem spatialLift_testFunWeightedL2_tensor {A : H →ₗ.[ℝ] H}
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) {x : H} (hx : x ∈ A.domain)
    (hmem : testFunWeightedL2 ρ H (tensorTestFun φ x) ∈ (spatialLift ρ A).domain :=
      testFunWeightedL2_tensor_mem_spatialLift_domain φ hx) :
    spatialLift ρ A ⟨testFunWeightedL2 ρ H (tensorTestFun φ x), hmem⟩ =
      testFunWeightedL2 ρ H (tensorTestFun φ (A ⟨x, hx⟩)) := by
  have hgraph : ∀ᵐ t ∂volume,
      ((testFunWeightedL2 ρ H (tensorTestFun φ x) : ℝ → H) t,
        (testFunWeightedL2 ρ H (tensorTestFun φ (A ⟨x, hx⟩)) : ℝ → H) t) ∈
          (A.graph : Set (H × H)) := by
    filter_upwards [coeFn_testFunWeightedL2 ρ (tensorTestFun φ x),
      coeFn_testFunWeightedL2 ρ (tensorTestFun φ (A ⟨x, hx⟩))] with t h1 h2
    rw [h1, h2, tensorTestFun_apply, tensorTestFun_apply]
    exact A.graph.smul_mem (φ t) (A.mem_graph ⟨x, hx⟩)
  exact (spatialLift_eq_of_mem_graph_ae hgraph).2

omit [CompleteSpace H] in
/-- The elementary tensor test submodule `elementaryTestSubmodule ρ A.domain` is contained in
`(spatialLift ρ A).domain`. -/
theorem elementaryTestSubmodule_le_spatialLift_domain (ρ : ℝ) (A : H →ₗ.[ℝ] H) :
    elementaryTestSubmodule ρ A.domain ≤ (spatialLift ρ A).domain :=
  elementaryTestSubmodule_le_iff.mpr fun φ x ↦
    testFunWeightedL2_tensor_mem_spatialLift_domain φ x.2

/-- The elementary tensor test submodule `elementaryTestSubmodule ρ A.domain` is contained in the
common domain `(timeDeriv ρ H).domain ⊓ (spatialLift ρ A).domain`. -/
theorem elementaryTestSubmodule_le_inf_timeDeriv_spatialLift (ρ : ℝ) (A : H →ₗ.[ℝ] H) :
    elementaryTestSubmodule ρ A.domain ≤ (timeDeriv ρ H).domain ⊓ (spatialLift ρ A).domain :=
  le_inf (elementaryTestSubmodule_le_iff.mpr fun φ x ↦
      testFunWeightedL2_mem_timeDeriv_domain (tensorTestFun φ (x : H)))
    (elementaryTestSubmodule_le_spatialLift_domain ρ A)

/-- Whenever `A.domain` is dense in `H`, the common domain
`(timeDeriv ρ H).domain ⊓ (spatialLift ρ A).domain` is dense in `WeightedL2 ρ H`. -/
theorem dense_inf_timeDeriv_spatialLift_domain (ρ : ℝ) {A : H →ₗ.[ℝ] H}
    (hA : Dense (A.domain : Set H)) :
    Dense (((timeDeriv ρ H).domain ⊓ (spatialLift ρ A).domain : Submodule ℝ (WeightedL2 ρ H)) :
      Set (WeightedL2 ρ H)) :=
  (dense_elementaryTestSubmodule ρ hA).mono
    (elementaryTestSubmodule_le_inf_timeDeriv_spatialLift ρ A)

end SmoothCore

section SpatialGraphLift

private def spatialGraphSubmodule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : H →ₗ.[ℝ] H) : Submodule ℝ (WithLp 2 (H × H)) :=
  A.graph.comap
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H : WithLp 2 (H × H) →ₗ[ℝ] H × H)

private def spatialGraphProjFst {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ.[ℝ] H) : spatialGraphSubmodule A →L[ℝ] H :=
  ContinuousLinearMap.fst ℝ H H ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toContinuousLinearMap ∘L
    (spatialGraphSubmodule A).subtypeL

private def spatialGraphProjSnd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ.[ℝ] H) : spatialGraphSubmodule A →L[ℝ] H :=
  ContinuousLinearMap.snd ℝ H H ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toContinuousLinearMap ∘L
    (spatialGraphSubmodule A).subtypeL

private theorem spatialGraphProj_mem_graph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H →ₗ.[ℝ] H} (g : spatialGraphSubmodule A) :
    (spatialGraphProjFst A g, spatialGraphProjSnd A g) ∈ (A.graph : Set (H × H)) := by
  have hg : WithLp.prodContinuousLinearEquiv 2 ℝ H H (g : WithLp 2 (H × H)) ∈ A.graph := g.2
  simpa only [spatialGraphProjFst, spatialGraphProjSnd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearEquiv.coe_coe, Submodule.coe_subtypeL, Submodule.subtype_apply,
    Prod.mk.eta, SetLike.mem_coe] using hg

private theorem spatialGraphProj_mem_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H →ₗ.[ℝ] H} (g : spatialGraphSubmodule A) :
    spatialGraphProjFst A g ∈ A.domain :=
  A.mem_domain_of_mem_graph (spatialGraphProj_mem_graph g)

private theorem spatialGraphProj_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H →ₗ.[ℝ] H} (g : spatialGraphSubmodule A) :
    A ⟨spatialGraphProjFst A g, spatialGraphProj_mem_domain g⟩ = spatialGraphProjSnd A g :=
  ((A.image_iff _).mpr (spatialGraphProj_mem_graph g)).symm

private theorem mem_elementaryTestSubmodule_spatialLift_of_graph {ρ : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (A : H →ₗ.[ℝ] H)
    {s : WeightedL2 ρ (spatialGraphSubmodule A)}
    (hs : s ∈ elementaryTestSubmodule ρ (⊤ : Submodule ℝ (spatialGraphSubmodule A))) :
    let L₁ := (spatialGraphProjFst A).compLpL 2 (expWeightMeasure ρ)
    let L₂ := (spatialGraphProjSnd A).compLpL 2 (expWeightMeasure ρ)
    ∃ hsdom : L₁ s ∈ (spatialLift ρ A).domain,
      L₁ s ∈ elementaryTestSubmodule ρ A.domain ∧
      spatialLift ρ A ⟨L₁ s, hsdom⟩ = L₂ s := by
  intro L₁ L₂
  let S : Submodule ℝ (WeightedL2 ρ (spatialGraphSubmodule A)) :=
    { carrier := { s | ∃ hsdom : L₁ s ∈ (spatialLift ρ A).domain,
        L₁ s ∈ elementaryTestSubmodule ρ A.domain ∧
        spatialLift ρ A ⟨L₁ s, hsdom⟩ = L₂ s }
      zero_mem' := by
        change ∃ hsdom : L₁ 0 ∈ (spatialLift ρ A).domain,
          L₁ 0 ∈ elementaryTestSubmodule ρ A.domain ∧
          spatialLift ρ A ⟨L₁ 0, hsdom⟩ = L₂ 0
        rw [map_zero, map_zero]
        exact ⟨(spatialLift ρ A).domain.zero_mem, Submodule.zero_mem _, (spatialLift ρ A).map_zero⟩
      add_mem' := by
        rintro s₁ s₂ ⟨hdom₁, hel₁, heq₁⟩ ⟨hdom₂, hel₂, heq₂⟩
        change ∃ hsdom : L₁ (s₁ + s₂) ∈ (spatialLift ρ A).domain,
          L₁ (s₁ + s₂) ∈ elementaryTestSubmodule ρ A.domain ∧
          spatialLift ρ A ⟨L₁ (s₁ + s₂), hsdom⟩ = L₂ (s₁ + s₂)
        rw [map_add, map_add]
        refine ⟨(spatialLift ρ A).domain.add_mem hdom₁ hdom₂,
          (elementaryTestSubmodule ρ A.domain).add_mem hel₁ hel₂, ?_⟩
        have hadd := (spatialLift ρ A).map_add ⟨L₁ s₁, hdom₁⟩ ⟨L₁ s₂, hdom₂⟩
        change spatialLift ρ A ⟨L₁ s₁ + L₁ s₂, (spatialLift ρ A).domain.add_mem hdom₁ hdom₂⟩ =
          spatialLift ρ A ⟨L₁ s₁, hdom₁⟩ + spatialLift ρ A ⟨L₁ s₂, hdom₂⟩ at hadd
        rw [heq₁, heq₂] at hadd
        exact hadd
      smul_mem' := by
        rintro c s ⟨hdom, hel, heq⟩
        change ∃ hsdom : L₁ (c • s) ∈ (spatialLift ρ A).domain,
          L₁ (c • s) ∈ elementaryTestSubmodule ρ A.domain ∧
          spatialLift ρ A ⟨L₁ (c • s), hsdom⟩ = L₂ (c • s)
        rw [map_smul, map_smul]
        refine ⟨(spatialLift ρ A).domain.smul_mem c hdom,
          (elementaryTestSubmodule ρ A.domain).smul_mem c hel, ?_⟩
        have hsm := (spatialLift ρ A).map_smul c ⟨L₁ s, hdom⟩
        change spatialLift ρ A ⟨c • L₁ s, (spatialLift ρ A).domain.smul_mem c hdom⟩ =
          c • spatialLift ρ A ⟨L₁ s, hdom⟩ at hsm
        rw [heq] at hsm
        exact hsm }
  refine (elementaryTestSubmodule_le_iff (S := S).mpr fun φ g ↦ ?_) hs
  have hL₁_eq : L₁ (testFunWeightedL2 ρ (spatialGraphSubmodule A) (tensorTestFun φ (g : _))) =
      testFunWeightedL2 ρ H (tensorTestFun φ (spatialGraphProjFst A (g : _))) := by
    apply Lp.ext
    filter_upwards [(spatialGraphProjFst A).coeFn_compLpL (p := 2) (μ := expWeightMeasure ρ)
        (testFunWeightedL2 ρ (spatialGraphSubmodule A) (tensorTestFun φ (g : _))),
      (expWeightMeasure_absolutelyContinuous_volume ρ).ae_eq
        (coeFn_testFunWeightedL2 ρ (tensorTestFun φ (g : spatialGraphSubmodule A))),
      (expWeightMeasure_absolutelyContinuous_volume ρ).ae_eq
        (coeFn_testFunWeightedL2 ρ (tensorTestFun φ (spatialGraphProjFst A (g : _))))]
      with t h1 h2 h3
    rw [h1, h2, h3, tensorTestFun_apply, tensorTestFun_apply, map_smul]
  have hL₂_eq : L₂ (testFunWeightedL2 ρ (spatialGraphSubmodule A) (tensorTestFun φ (g : _))) =
      testFunWeightedL2 ρ H (tensorTestFun φ (spatialGraphProjSnd A (g : _))) := by
    apply Lp.ext
    filter_upwards [(spatialGraphProjSnd A).coeFn_compLpL (p := 2) (μ := expWeightMeasure ρ)
        (testFunWeightedL2 ρ (spatialGraphSubmodule A) (tensorTestFun φ (g : _))),
      (expWeightMeasure_absolutelyContinuous_volume ρ).ae_eq
        (coeFn_testFunWeightedL2 ρ (tensorTestFun φ (g : spatialGraphSubmodule A))),
      (expWeightMeasure_absolutelyContinuous_volume ρ).ae_eq
        (coeFn_testFunWeightedL2 ρ (tensorTestFun φ (spatialGraphProjSnd A (g : _))))]
      with t h1 h2 h3
    rw [h1, h2, h3, tensorTestFun_apply, tensorTestFun_apply, map_smul]
  have hmem := testFunWeightedL2_tensor_mem_spatialLift_domain (ρ := ρ) φ
    (spatialGraphProj_mem_domain (g : spatialGraphSubmodule A))
  refine ⟨hL₁_eq ▸ hmem, ?_, ?_⟩
  · rw [hL₁_eq]
    exact testFunWeightedL2_tensor_mem ρ φ
      (spatialGraphProj_mem_domain (g : spatialGraphSubmodule A))
  · simp only [hL₁_eq, hL₂_eq]
    rw [spatialLift_testFunWeightedL2_tensor φ
        (spatialGraphProj_mem_domain (g : spatialGraphSubmodule A)),
      spatialGraphProj_apply (g : spatialGraphSubmodule A)]

private theorem exists_preimage_spatialGraph_of_domain {ρ : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ.[ℝ] H}
    (hA : A.IsClosed) (u : (spatialLift ρ A).domain) :
    ∃ w : WeightedL2 ρ (spatialGraphSubmodule A),
      (spatialGraphProjFst A).compLpL 2 (expWeightMeasure ρ) w = (u : WeightedL2 ρ H) ∧
      (spatialGraphProjSnd A).compLpL 2 (expWeightMeasure ρ) w = spatialLift ρ A u := by
  let e : WithLp 2 (H × H) ≃L[ℝ] H × H := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  have hG_cl : _root_.IsClosed (spatialGraphSubmodule A : Set (WithLp 2 (H × H))) :=
    hA.preimage e.continuous
  have : CompleteSpace (spatialGraphSubmodule A) := hG_cl.completeSpace_coe
  let v : WeightedL2 ρ H := spatialLift ρ A u
  let p : ℝ → WithLp 2 (H × H) := fun t ↦
    e.symm (((u : WeightedL2 ρ H) : ℝ → H) t, (v : ℝ → H) t)
  let wfun : ℝ → spatialGraphSubmodule A := fun t ↦
    (spatialGraphSubmodule A).orthogonalProjectionOnto (p t)
  have hp_meas : AEStronglyMeasurable p (expWeightMeasure ρ) :=
    e.symm.continuous.comp_aestronglyMeasurable
      ((Lp.memLp (u : WeightedL2 ρ H)).aestronglyMeasurable.prodMk
        (Lp.memLp v).aestronglyMeasurable)
  have hw_meas : AEStronglyMeasurable wfun (expWeightMeasure ρ) :=
    (spatialGraphSubmodule A).orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable
      hp_meas
  have hbound_lp : MemLp
      (fun t ↦ ‖e.symm.toContinuousLinearMap‖ * (‖(u : ℝ → H) t‖ + ‖(v : ℝ → H) t‖)) 2
      (expWeightMeasure ρ) :=
    (((Lp.memLp (u : WeightedL2 ρ H)).norm).add ((Lp.memLp v).norm)).const_mul
      ‖e.symm.toContinuousLinearMap‖
  have hw_pt : ∀ t : ℝ,
      ‖wfun t‖ ≤ ‖e.symm.toContinuousLinearMap‖ * (‖(u : ℝ → H) t‖ + ‖(v : ℝ → H) t‖) :=
    fun t ↦ by
    have h1 : ‖wfun t‖ ≤ ‖p t‖ := by
      calc ‖wfun t‖ = ‖((wfun t : spatialGraphSubmodule A) : WithLp 2 (H × H))‖ := rfl
        _ = ‖(spatialGraphSubmodule A).starProjection (p t)‖ := by
            rw [Submodule.coe_orthogonalProjectionOnto_apply]
        _ ≤ ‖p t‖ := (spatialGraphSubmodule A).norm_starProjection_apply_le (p t)
    have h2 : ‖p t‖ ≤ ‖e.symm.toContinuousLinearMap‖ *
        ‖(((u : WeightedL2 ρ H) : ℝ → H) t, (v : ℝ → H) t)‖ :=
      e.symm.toContinuousLinearMap.le_opNorm _
    have h3 : ‖(((u : WeightedL2 ρ H) : ℝ → H) t, (v : ℝ → H) t)‖ ≤
        ‖(u : ℝ → H) t‖ + ‖(v : ℝ → H) t‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3
      (norm_nonneg e.symm.toContinuousLinearMap)))
  have hw_memLp : MemLp wfun 2 (expWeightMeasure ρ) :=
    hbound_lp.mono hw_meas (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg e.symm.toContinuousLinearMap)
        (add_nonneg (norm_nonneg (((u : WeightedL2 ρ H) : ℝ → H) t))
          (norm_nonneg ((v : ℝ → H) t))))]
      exact hw_pt t)
  let w : WeightedL2 ρ (spatialGraphSubmodule A) := hw_memLp.toLp wfun
  have hp_memG : ∀ᵐ t ∂(expWeightMeasure ρ), p t ∈ spatialGraphSubmodule A := by
    filter_upwards [(expWeightMeasure_absolutelyContinuous_volume ρ)
      (mem_graph_spatialLift_ae u)] with t ht
    change e (p t) ∈ A.graph
    have he : e (p t) = (((u : WeightedL2 ρ H) : ℝ → H) t, (v : ℝ → H) t) :=
      e.apply_symm_apply _
    rw [he]
    exact ht
  have hw_ae : (fun t ↦ (wfun t : WithLp 2 (H × H))) =ᵐ[expWeightMeasure ρ] p := by
    filter_upwards [hp_memG] with t ht
    change (((spatialGraphSubmodule A).orthogonalProjectionOnto (p t) :
      spatialGraphSubmodule A) : WithLp 2 (H × H)) = p t
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact (spatialGraphSubmodule A).starProjection_eq_self_iff.mpr ht
  refine ⟨w, Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [(spatialGraphProjFst A).coeFn_compLpL (p := 2) (μ := expWeightMeasure ρ) w,
      hw_memLp.coeFn_toLp, hw_ae] with t h1 h2 h3
    rw [h1, h2]
    have hproj : spatialGraphProjFst A (wfun t) =
        (e ((wfun t : spatialGraphSubmodule A) : WithLp 2 (H × H))).1 := rfl
    rw [hproj, h3]
    simp [p]
  · filter_upwards [(spatialGraphProjSnd A).coeFn_compLpL (p := 2) (μ := expWeightMeasure ρ) w,
      hw_memLp.coeFn_toLp, hw_ae] with t h1 h2 h3
    rw [h1, h2]
    have hproj : spatialGraphProjSnd A (wfun t) =
        (e ((wfun t : spatialGraphSubmodule A) : WithLp 2 (H × H))).2 := rfl
    rw [hproj, h3]
    simp [p, v]

variable {ρ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Core property**: if `A : H →ₗ.[ℝ] H` is closed, then `elementaryTestSubmodule ρ A.domain`
is a core for `spatialLift ρ A`. -/
theorem hasCore_elementaryTestSubmodule_spatialLift (ρ : ℝ) {A : H →ₗ.[ℝ] H} (hA : A.IsClosed) :
    (spatialLift ρ A).HasCore (elementaryTestSubmodule ρ A.domain) := by
  let e : WithLp 2 (H × H) ≃L[ℝ] H × H := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  have hG_cl : _root_.IsClosed (spatialGraphSubmodule A : Set (WithLp 2 (H × H))) :=
    hA.preimage e.continuous
  have : CompleteSpace (spatialGraphSubmodule A) := hG_cl.completeSpace_coe
  let L₁ := (spatialGraphProjFst A).compLpL 2 (expWeightMeasure ρ)
  let L₂ := (spatialGraphProjSnd A).compLpL 2 (expWeightMeasure ρ)
  have hcl : (spatialLift ρ A).IsClosed := isClosed_spatialLift ρ hA
  refine (hcl.hasCore_iff_graph_subset_closure
    (elementaryTestSubmodule_le_spatialLift_domain ρ A)).mpr ?_
  rintro ⟨a, b⟩ hab
  obtain ⟨u, rfl, rfl⟩ := (spatialLift ρ A).mem_graph_iff.mp hab
  obtain ⟨w, hLw1, hLw2⟩ := exists_preimage_spatialGraph_of_domain hA u
  have hdenseG : Dense (elementaryTestSubmodule ρ
      (⊤ : Submodule ℝ (spatialGraphSubmodule A)) :
        Set (WeightedL2 ρ (spatialGraphSubmodule A))) :=
    dense_elementaryTestSubmodule ρ dense_univ
  let L₁₂ : WeightedL2 ρ (spatialGraphSubmodule A) → WeightedL2 ρ H × WeightedL2 ρ H :=
    fun z ↦ (L₁ z, L₂ z)
  have hL₁₂_cont : Continuous L₁₂ := L₁.continuous.prodMk L₂.continuous
  have hw_cl : w ∈ _root_.closure
      (elementaryTestSubmodule ρ (⊤ : Submodule ℝ (spatialGraphSubmodule A)) :
        Set (WeightedL2 ρ (spatialGraphSubmodule A))) :=
    hdenseG.closure_eq ▸ Set.mem_univ w
  have himg := image_closure_subset_closure_image hL₁₂_cont ⟨w, hw_cl, rfl⟩
  change (L₁ w, L₂ w) ∈ _root_.closure (L₁₂ ''
      (elementaryTestSubmodule ρ (⊤ : Submodule ℝ (spatialGraphSubmodule A)) :
        Set (WeightedL2 ρ (spatialGraphSubmodule A)))) at himg
  rw [hLw1, hLw2] at himg
  refine closure_mono ?_ himg
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨hsdom, hsel, hseq⟩ := mem_elementaryTestSubmodule_spatialLift_of_graph A hs
  have hdomR : L₁ s ∈ ((spatialLift ρ A).domRestrict (elementaryTestSubmodule ρ A.domain)).domain :=
    (LinearPMap.domRestrict_domain (spatialLift ρ A)).symm ▸ Submodule.mem_inf.mpr ⟨hsel, hsdom⟩
  have hdom_eval :
      ((spatialLift ρ A).domRestrict (elementaryTestSubmodule ρ A.domain)) ⟨L₁ s, hdomR⟩ = L₂ s :=
    (LinearPMap.domRestrict_apply (x := ⟨L₁ s, hdomR⟩) (y := ⟨L₁ s, hsdom⟩) rfl).trans hseq
  exact ((spatialLift ρ A).domRestrict (elementaryTestSubmodule ρ A.domain)).mem_graph_iff.mpr
    ⟨⟨L₁ s, hdomR⟩, rfl, hdom_eval⟩

/-- Whenever `A` is closed, `(timeDeriv ρ H).domain ⊓ (spatialLift ρ A).domain` is a core for
`spatialLift ρ A`. -/
theorem hasCore_inf_timeDeriv_spatialLift_domain (ρ : ℝ) {A : H →ₗ.[ℝ] H} (hA : A.IsClosed) :
    (spatialLift ρ A).HasCore ((timeDeriv ρ H).domain ⊓ (spatialLift ρ A).domain) := by
  have hcore := hasCore_elementaryTestSubmodule_spatialLift ρ hA
  refine ((isClosed_spatialLift ρ hA).hasCore_iff_graph_subset_closure inf_le_right).mpr ?_
  have hclos : ((spatialLift ρ A).domRestrict (elementaryTestSubmodule ρ A.domain)).IsClosable :=
    (isClosed_spatialLift ρ hA).isClosable.leIsClosable LinearPMap.domRestrict_le
  have hgraph_sub :
      (((spatialLift ρ A).domRestrict (elementaryTestSubmodule ρ A.domain)).graph :
        Set (WeightedL2 ρ H × WeightedL2 ρ H)) ⊆
      (((spatialLift ρ A).domRestrict
        ((timeDeriv ρ H).domain ⊓ (spatialLift ρ A).domain)).graph :
          Set (WeightedL2 ρ H × WeightedL2 ρ H)) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨x, rfl, rfl⟩ :=
      ((spatialLift ρ A).domRestrict (elementaryTestSubmodule ρ A.domain)).mem_graph_iff.mp hab
    have hxE : (x : WeightedL2 ρ H) ∈ elementaryTestSubmodule ρ A.domain :=
      (Submodule.mem_inf.mp x.2).1
    have hxA : (x : WeightedL2 ρ H) ∈ (spatialLift ρ A).domain :=
      (Submodule.mem_inf.mp x.2).2
    have hxInf : (x : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain ⊓ (spatialLift ρ A).domain :=
      elementaryTestSubmodule_le_inf_timeDeriv_spatialLift ρ A hxE
    have hxDom : (x : WeightedL2 ρ H) ∈
        ((spatialLift ρ A).domRestrict
          ((timeDeriv ρ H).domain ⊓ (spatialLift ρ A).domain)).domain :=
      (LinearPMap.domRestrict_domain (spatialLift ρ A)).symm ▸ Submodule.mem_inf.mpr ⟨hxInf, hxA⟩
    have h1 := LinearPMap.domRestrict_apply (x := x) (y := ⟨(x : WeightedL2 ρ H), hxA⟩) rfl
    have h2 := LinearPMap.domRestrict_apply
      (x := ⟨(x : WeightedL2 ρ H), hxDom⟩) (y := ⟨(x : WeightedL2 ρ H), hxA⟩) rfl
    exact ((spatialLift ρ A).domRestrict _).mem_graph_iff.mpr
      ⟨⟨(x : WeightedL2 ρ H), hxDom⟩, rfl, h2.trans h1.symm⟩
  have hsub :
      (((spatialLift ρ A).domRestrict (elementaryTestSubmodule ρ A.domain)).closure.graph :
        Set (WeightedL2 ρ H × WeightedL2 ρ H)) ⊆
      _root_.closure (((spatialLift ρ A).domRestrict
        ((timeDeriv ρ H).domain ⊓ (spatialLift ρ A).domain)).graph :
          Set (WeightedL2 ρ H × WeightedL2 ρ H)) := by
    rw [← hclos.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
    exact closure_mono hgraph_sub
  simpa only [hcore.closure_eq] using hsub

end SpatialGraphLift

section Commutation

variable {ρ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Spatial bounded operators commute with `∂₀`**: for any `B : H →L[ℝ] H`,
`(B.compLpL 2 (expWeightMeasure ρ)) ∘ ∂₀ ≤ ∂₀ ∘ (B.compLpL 2 ...)`. -/
theorem compLpL_pcomp_timeDeriv_le (ρ : ℝ) (B : H →L[ℝ] H) :
    pcomp ((B.compLpL 2 (expWeightMeasure ρ) : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)
        (timeDeriv ρ H) ≤
      pcomp (timeDeriv ρ H)
        ((B.compLpL 2 (expWeightMeasure ρ) :
          WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) := by
  let M₀ : ℝ → (H →L[ℝ] H) := fun _ ↦ B
  have hM₀_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀ t x) volume := fun _ ↦
    (continuous_const : Continuous fun _ : ℝ ↦ B _).aestronglyMeasurable
  have hM₀_bdd : ∀ᵐ t ∂volume, ‖M₀ t‖ ≤ ‖B‖ := Eventually.of_forall fun _ ↦ le_rfl
  have hM₀_lip : ∀ s t : ℝ, ‖M₀ t - M₀ s‖ ≤ (0 : ℝ) * |t - s| := fun s t ↦ by
    simp [M₀]
  have hM₀'_meas : ∀ x : H, AEStronglyMeasurable (fun _ : ℝ ↦ (0 : H →L[ℝ] H) x) volume :=
    fun _ ↦ aestronglyMeasurable_const
  have hM₀'_bdd : ∀ᵐ (_ : ℝ) ∂volume, ‖(0 : H →L[ℝ] H)‖ ≤ (0 : ℝ) :=
    Eventually.of_forall fun _ ↦ by simp
  have hM₀_deriv : ∀ x : H, ∀ᵐ t ∂volume,
      HasDerivAt (fun s ↦ M₀ s x) ((0 : H →L[ℝ] H) x) t := fun x ↦
    Eventually.of_forall fun t ↦ by
      simpa only [M₀, zero_apply] using hasDerivAt_const t (B x)
  have hcomm := multOp_pcomp_timeDeriv_le (ρ := ρ) M₀ hM₀_bdd hM₀_lip (fun _ ↦ 0)
    hM₀'_meas hM₀'_bdd hM₀_deriv hM₀_meas
  have hM_const : multOp ρ M₀ hM₀_meas hM₀_bdd = B.compLpL 2 (expWeightMeasure ρ) :=
    multOp_const ρ B
  have h0_const : multOp ρ (fun _ ↦ (0 : H →L[ℝ] H)) hM₀'_meas hM₀'_bdd = 0 := by
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    filter_upwards [(expWeightMeasure_absolutelyContinuous_volume ρ).ae_eq
        (coeFn_multOp_apply_volume ρ hM₀'_meas hM₀'_bdd u),
      Lp.coeFn_zero H 2 (expWeightMeasure ρ)] with t h1 h2
    have h0u : ((0 : WeightedL2 ρ H →L[ℝ] WeightedL2 ρ H) u : ℝ → H) t =
        ((0 : WeightedL2 ρ H) : ℝ → H) t := by simp
    rw [h1, h0u, h2]
    simp
  rw [hM_const, h0_const] at hcomm
  refine ⟨fun x hx ↦ (Submodule.mem_inf.mp (hcomm.1 hx)).1, fun x y hxy ↦ ?_⟩
  have hx := hcomm.2 (x := x) (y := ⟨(y : WeightedL2 ρ H), Submodule.mem_inf.mpr ⟨y.2, trivial⟩⟩)
    hxy
  have hzero : (pcomp (timeDeriv ρ H)
        ((B.compLpL 2 (expWeightMeasure ρ) : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) -
        ((0 : WeightedL2 ρ H →L[ℝ] WeightedL2 ρ H) :
          WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)
      ⟨(y : WeightedL2 ρ H), Submodule.mem_inf.mpr ⟨y.2, trivial⟩⟩ =
      (pcomp (timeDeriv ρ H)
        ((B.compLpL 2 (expWeightMeasure ρ) : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)) y := by
    change (pcomp (timeDeriv ρ H)
        ((B.compLpL 2 (expWeightMeasure ρ) : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)) y -
      (0 : WeightedL2 ρ H) = _
    rw [sub_zero]
  exact hx.trans hzero

/-- **Resolvent commutation**: for `0 ≤ ρ`, m-accretive `A`, and `eps₁, eps₂ > 0`,
`(I + eps₁ ∂₀)⁻¹` and `(I + eps₂ A_ρ)⁻¹` commute. -/
theorem invAddSmul_timeDeriv_comp_invAddSmul_spatialLift (hρ : 0 ≤ ρ) {A : H →ₗ.[ℝ] H}
    (hA : PaperLib.LinearPMap.IsMAccretive A) {eps₁ eps₂ : ℝ} (heps₁ : 0 < eps₁)
    (heps₂ : 0 < eps₂) :
    PaperLib.LinearPMap.invAddSmul (timeDeriv ρ H) eps₁ ∘L
        PaperLib.LinearPMap.invAddSmul (spatialLift ρ A) eps₂ =
      PaperLib.LinearPMap.invAddSmul (spatialLift ρ A) eps₂ ∘L
        PaperLib.LinearPMap.invAddSmul (timeDeriv ρ H) eps₁ := by
  rw [invAddSmul_spatialLift_eq ρ hA heps₂]
  exact PaperLib.LinearPMap.invAddSmul_commute_of_pcomp_le (isMAccretive_timeDeriv hρ)
    ((PaperLib.LinearPMap.invAddSmul A eps₂).compLpL 2 (expWeightMeasure ρ))
    (compLpL_pcomp_timeDeriv_le ρ (PaperLib.LinearPMap.invAddSmul A eps₂)) heps₁

omit [CompleteSpace H] in
/-- **Time-varying multiplier commutation with `A_ρ`**: if `M t A ⊆ A (M t)` for a.e. `t`, then
`M(m₀) A_ρ ⊆ A_ρ M(m₀)`. -/
theorem multOp_pcomp_spatialLift_le (ρ : ℝ) {A : H →ₗ.[ℝ] H} {M : ℝ → (H →L[ℝ] H)}
    (hM_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) volume)
    {C : ℝ} (hM_bdd : ∀ᵐ t ∂volume, ‖M t‖ ≤ C)
    (hMA : ∀ᵐ t ∂volume, pcomp ((M t : H →ₗ[ℝ] H).toPMap ⊤) A ≤
      pcomp A ((M t : H →ₗ[ℝ] H).toPMap ⊤)) :
    pcomp ((multOp ρ M hM_meas hM_bdd : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)
        (spatialLift ρ A) ≤
      pcomp (spatialLift ρ A)
        ((multOp ρ M hM_meas hM_bdd : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) := by
  let Mop := multOp ρ M hM_meas hM_bdd
  have hstep : ∀ u : (spatialLift ρ A).domain,
      ∃ hu : Mop (u : WeightedL2 ρ H) ∈ (spatialLift ρ A).domain,
        spatialLift ρ A ⟨Mop (u : WeightedL2 ρ H), hu⟩ = Mop (spatialLift ρ A u) := by
    intro u
    refine spatialLift_eq_of_mem_graph_ae ?_
    filter_upwards [mem_graph_spatialLift_ae u,
      coeFn_multOp_apply_volume ρ hM_meas hM_bdd (u : WeightedL2 ρ H),
      coeFn_multOp_apply_volume ρ hM_meas hM_bdd (spatialLift ρ A u), hMA]
      with t hgraph huM hvM hMAt
    rw [huM, hvM]
    obtain ⟨x, hx1, hx2⟩ := A.mem_graph_iff.mp hgraph
    have hx1' : ((u : WeightedL2 ρ H) : ℝ → H) t = (x : H) := hx1.symm
    have hx2' : ((spatialLift ρ A u : WeightedL2 ρ H) : ℝ → H) t = A x := hx2.symm
    rw [hx1', hx2']
    have hxMA : (x : H) ∈ (pcomp ((M t : H →ₗ[ℝ] H).toPMap ⊤) A).domain := by
      simpa only [PaperLib.LinearPMap.continuousLinearMap_pcomp_domain] using x.2
    have hMxA : M t (x : H) ∈ A.domain :=
      (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain A (M t) (x : H)).mp (hMAt.1 hxMA)
    have hEq := hMAt.2 (x := ⟨(x : H), hxMA⟩)
      (y := ⟨(x : H),
        (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain A (M t) (x : H)).mpr hMxA⟩)
      rfl
    rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_apply,
      PaperLib.LinearPMap.pcomp_continuousLinearMap_apply] at hEq
    exact A.mem_graph_iff.mpr ⟨⟨M t (x : H), hMxA⟩, rfl, hEq.symm⟩
  refine ⟨fun u hu ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_domain] at hu
    exact (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain (spatialLift ρ A) Mop u).mpr
      (hstep ⟨u, hu⟩).choose
  · have hxA : (x : WeightedL2 ρ H) ∈ (spatialLift ρ A).domain :=
      (PaperLib.LinearPMap.continuousLinearMap_pcomp_domain Mop (spatialLift ρ A)) ▸ x.2
    have hMy : Mop (y : WeightedL2 ρ H) ∈ (spatialLift ρ A).domain :=
      (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain (spatialLift ρ A) Mop
        (y : WeightedL2 ρ H)).mp y.2
    obtain ⟨hxM, heq⟩ := hstep ⟨(x : WeightedL2 ρ H), hxA⟩
    rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_apply,
      PaperLib.LinearPMap.pcomp_continuousLinearMap_apply]
    have hxy' : (x : WeightedL2 ρ H) = (y : WeightedL2 ρ H) := hxy
    have hsub : (⟨Mop (y : WeightedL2 ρ H), hMy⟩ : (spatialLift ρ A).domain) =
        ⟨Mop (x : WeightedL2 ρ H), hxM⟩ := Subtype.ext (congrArg Mop hxy'.symm)
    rw [hsub]
    exact heq.symm

end Commutation

section Witnesses

-- Concrete non-vacuity witness on `WeightedL2 1 (EuclideanSpace ℝ (Fin 2))`:
-- `spatialLift 1 PaperLib.LinearPMap.rot2PMap` is m-accretive, its `(1 + A_1)⁻¹` resolvent
-- commutes with `(1 + ∂₀)⁻¹`, `elementaryTestSubmodule 1 rot2PMap.domain` is a dense core for
-- `spatialLift`, and `(spatialLift 1 rot2PMap)† = spatialLift 1 rot2PMap†`.
example :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : E →ₗ.[ℝ] E := PaperLib.LinearPMap.rot2PMap
    PaperLib.LinearPMap.IsMAccretive (spatialLift 1 A) ∧
    PaperLib.LinearPMap.invAddSmul (timeDeriv 1 E) 1 ∘L
        PaperLib.LinearPMap.invAddSmul (spatialLift 1 A) 1 =
      PaperLib.LinearPMap.invAddSmul (spatialLift 1 A) 1 ∘L
        PaperLib.LinearPMap.invAddSmul (timeDeriv 1 E) 1 ∧
    (spatialLift 1 A).HasCore (elementaryTestSubmodule 1 A.domain) ∧
    (spatialLift 1 A)† = spatialLift 1 (A†) := by
  intro E A
  have hA : PaperLib.LinearPMap.IsMAccretive A := PaperLib.LinearPMap.isMAccretive_rot2PMap
  exact ⟨isMAccretive_spatialLift 1 hA,
    invAddSmul_timeDeriv_comp_invAddSmul_spatialLift zero_le_one hA one_pos one_pos,
    hasCore_elementaryTestSubmodule_spatialLift 1 hA.isClosed,
    adjoint_spatialLift_eq 1 hA⟩

end Witnesses

end PaperLib.WeightedEvolution
