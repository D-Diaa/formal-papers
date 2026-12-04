/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HodgeStructure.HeisenbergLatticeClassification
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Universal Covering Model and Fundamental Group of the Heisenberg Bundle

For every integer `d ≥ 1`, this module constructs the contractible universal cover
`BundleCover d ≃ ℝ⁴`, the free properly discontinuous left action of the level-`d` Heisenberg
lattice `HeisenbergLattice d` given by
`(m, n, k) • (u, v, t, s) = (u + m, v + n, t + k + d n u, s)`,
and the orbit quotient manifold `HeisenbergBundleModel d = H_d \ ℝ⁴`. By covering space theory for
free properly discontinuous actions on simply connected spaces, we compute
`FundamentalGroup (HeisenbergBundleModel d) x ≃* HeisenbergLattice d`, and we construct the
continuous `S¹`-factorization map `mkModZ d : (ℝ × ℝ) × AddCircle 1 × ℝ → HeisenbergBundleModel d`
used to build continuous local inverses on the algebraic punctured line bundle.

## Main declarations

* `PaperLib.HeisenbergRealization.BundleCover`: coordinate model `ℝ⁴` for the universal cover.
* `PaperLib.HeisenbergRealization.HeisenbergBundleModel`: orbit space `H_d \ ℝ⁴`.
* `PaperLib.HeisenbergRealization.heisenbergBundleModelFundamentalGroupMulEquiv`: isomorphism
  `FundamentalGroup (HeisenbergBundleModel d) x ≃* HeisenbergLattice d`.
* `PaperLib.HeisenbergRealization.mkModZ`, `PaperLib.HeisenbergRealization.continuous_mkModZ`:
  continuous factorization through `(ℝ × ℝ) × AddCircle 1 × ℝ`.

*
  (`\label{subsec:ag-hodge-heisenberg-covering-model}`):
  - `\label{thm:ag-hodge-heisenberg-covering-model}`:
    `PaperLib.HeisenbergRealization.BundleCover`,
    `PaperLib.HeisenbergRealization.HeisenbergBundleModel`,
    `PaperLib.HeisenbergRealization.heisenbergBundleModelFundamentalGroupMulEquiv`,
    `PaperLib.HeisenbergRealization.mkModZ`,
    `PaperLib.HeisenbergRealization.continuous_mkModZ`.

## References

* J. W. Morgan, *The algebraic topology of smooth algebraic varieties*, *Publ. Math. IHÉS* **48**
  (1978), 137–204, §10. DOI: `10.1007/BF02684316`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §1.3, Proposition 1.40.
  ISBN: `978-0-521-79540-1`.
-/

public section

open Filter Topology

namespace PaperLib.HeisenbergRealization

/-- Coordinates `(u, v, t, s) ∈ ℝ⁴` on the universal cover of the punctured line bundle model. -/
@[ext]
structure BundleCover (d : ℕ) where
  /-- First real elliptic coordinate `u`. -/
  u : ℝ
  /-- Second real elliptic coordinate `v`. -/
  v : ℝ
  /-- Phase coordinate `t` in the `S¹` fiber. -/
  t : ℝ
  /-- Log-modulus coordinate `s` in the `ℝ_{>0}` fiber. -/
  s : ℝ

/-- Product topology on `BundleCover d ≃ ℝ⁴`. -/
instance instTopologicalSpaceBundleCover (d : ℕ) : TopologicalSpace (BundleCover d) :=
  TopologicalSpace.induced (fun p : BundleCover d ↦ (p.u, p.v, p.t, p.s)) inferInstance

private def bundleCoverHomeomorph (d : ℕ) : BundleCover d ≃ₜ ℝ × ℝ × ℝ × ℝ where
  toFun p := (p.u, p.v, p.t, p.s)
  invFun q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Continuity of the `u` coordinate on `BundleCover d`. -/
theorem continuous_bundleCover_u (d : ℕ) : Continuous (fun p : BundleCover d ↦ p.u) :=
  continuous_fst.comp (bundleCoverHomeomorph d).continuous

/-- Continuity of the `v` coordinate on `BundleCover d`. -/
theorem continuous_bundleCover_v (d : ℕ) : Continuous (fun p : BundleCover d ↦ p.v) :=
  continuous_fst.comp (continuous_snd.comp (bundleCoverHomeomorph d).continuous)

/-- Continuity of the `t` coordinate on `BundleCover d`. -/
theorem continuous_bundleCover_t (d : ℕ) : Continuous (fun p : BundleCover d ↦ p.t) :=
  continuous_fst.comp
    (continuous_snd.comp (continuous_snd.comp (bundleCoverHomeomorph d).continuous))

/-- Continuity of the `s` coordinate on `BundleCover d`. -/
theorem continuous_bundleCover_s (d : ℕ) : Continuous (fun p : BundleCover d ↦ p.s) :=
  continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (bundleCoverHomeomorph d).continuous))

private lemma continuous_to_bundleCover_iff {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f : X → BundleCover d} :
    Continuous f ↔
      Continuous (fun x ↦ (f x).u) ∧ Continuous (fun x ↦ (f x).v) ∧
      Continuous (fun x ↦ (f x).t) ∧ Continuous (fun x ↦ (f x).s) := by
  rw [(bundleCoverHomeomorph d).isInducing.continuous_iff]
  change Continuous (fun x ↦ ((f x).u, (f x).v, (f x).t, (f x).s)) ↔ _
  simp only [continuous_prodMk]

private instance instContractibleSpaceBundleCover (d : ℕ) : ContractibleSpace (BundleCover d) :=
  (bundleCoverHomeomorph d).contractibleSpace

private instance instSimplyConnectedSpaceBundleCover (d : ℕ) :
    SimplyConnectedSpace (BundleCover d) :=
  SimplyConnectedSpace.ofContractible (BundleCover d)

private instance instT2SpaceBundleCover (d : ℕ) : T2Space (BundleCover d) :=
  (bundleCoverHomeomorph d).isEmbedding.t2Space

private instance instLocallyCompactSpaceBundleCover (d : ℕ) :
    LocallyCompactSpace (BundleCover d) :=
  (bundleCoverHomeomorph d).isClosedEmbedding.locallyCompactSpace

/-- Free properly discontinuous deck action of `HeisenbergLattice d` on `BundleCover d`. -/
instance instMulActionBundleCover (d : ℕ) :
    MulAction (HeisenbergLattice d) (BundleCover d) where
  smul g p := ⟨p.u + g.x, p.v + g.y, p.t + g.z + (d : ℝ) * g.y * p.u, p.s⟩
  one_smul p := by
    ext
    · change p.u + ((0 : ℤ) : ℝ) = p.u; simp
    · change p.v + ((0 : ℤ) : ℝ) = p.v; simp
    · change p.t + ((0 : ℤ) : ℝ) + (d : ℝ) * ((0 : ℤ) : ℝ) * p.u = p.t; simp
    · rfl
  mul_smul g h p := by
    ext
    · change p.u + ((g.x + h.x : ℤ) : ℝ) = p.u + h.x + g.x; push_cast; ring
    · change p.v + ((g.y + h.y : ℤ) : ℝ) = p.v + h.y + g.y; push_cast; ring
    · change p.t + ((g.z + h.z + (d : ℤ) * g.y * h.x : ℤ) : ℝ) +
          (d : ℝ) * ((g.y + h.y : ℤ) : ℝ) * p.u =
        p.t + h.z + (d : ℝ) * h.y * p.u + g.z + (d : ℝ) * g.y * (p.u + h.x)
      push_cast; ring
    · rfl

/-- Action formula on the `u` coordinate. -/
@[simp] theorem smul_bundleCover_u {d : ℕ} (g : HeisenbergLattice d) (p : BundleCover d) :
    (g • p).u = p.u + g.x := by rfl

/-- Action formula on the `v` coordinate. -/
@[simp] theorem smul_bundleCover_v {d : ℕ} (g : HeisenbergLattice d) (p : BundleCover d) :
    (g • p).v = p.v + g.y := by rfl

/-- Action formula on the `t` coordinate. -/
@[simp] theorem smul_bundleCover_t {d : ℕ} (g : HeisenbergLattice d) (p : BundleCover d) :
    (g • p).t = p.t + g.z + (d : ℝ) * g.y * p.u := by rfl

/-- Action formula on the `s` coordinate. -/
@[simp] theorem smul_bundleCover_s {d : ℕ} (g : HeisenbergLattice d) (p : BundleCover d) :
    (g • p).s = p.s := by rfl

private instance instContinuousConstSMulBundleCover (d : ℕ) :
    ContinuousConstSMul (HeisenbergLattice d) (BundleCover d) where
  continuous_const_smul g := by
    rw [continuous_to_bundleCover_iff]
    refine ⟨(continuous_bundleCover_u d).add continuous_const,
      (continuous_bundleCover_v d).add continuous_const, ?_, continuous_bundleCover_s d⟩
    exact ((continuous_bundleCover_t d).add continuous_const).add
      (continuous_const.mul (continuous_bundleCover_u d))

private instance instIsCancelSMulBundleCover (d : ℕ) :
    IsCancelSMul (HeisenbergLattice d) (BundleCover d) where
  left_cancel' g _ _ h := smul_left_cancel g h
  right_cancel' g h p hEq := by
    have hx : (g.x : ℝ) = h.x := by
      have := congrArg BundleCover.u hEq
      simp only [smul_bundleCover_u] at this
      linarith
    have hy : (g.y : ℝ) = h.y := by
      have := congrArg BundleCover.v hEq
      simp only [smul_bundleCover_v] at this
      linarith
    have hz : (g.z : ℝ) = h.z := by
      have := congrArg BundleCover.t hEq
      simp only [smul_bundleCover_t] at this
      rw [hy] at this
      linarith
    exact HeisenbergLattice.ext (by exact_mod_cast hx) (by exact_mod_cast hy)
      (by exact_mod_cast hz)

private lemma tendsto_heisenbergLattice_coords (d : ℕ) :
    Tendsto (fun g : HeisenbergLattice d ↦ ((g.x : ℝ), (g.y : ℝ), (g.z : ℝ)))
      cofinite (cocompact (ℝ × ℝ × ℝ)) := by
  have hcast : Tendsto (Prod.map (Int.cast : ℤ → ℝ)
      (Prod.map (Int.cast : ℤ → ℝ) (Int.cast : ℤ → ℝ))) cofinite (cocompact _) := by
    simpa only [coprod_cofinite, Filter.coprod_cocompact] using
      Int.tendsto_coe_cofinite.prodMap_coprod
        (Int.tendsto_coe_cofinite.prodMap_coprod Int.tendsto_coe_cofinite)
  have hinj : Function.Injective (fun g : HeisenbergLattice d ↦ (g.x, g.y, g.z)) := by
    intro g h hEq
    simp only [Prod.mk.injEq] at hEq
    exact HeisenbergLattice.ext hEq.1 hEq.2.1 hEq.2.2
  exact hcast.comp hinj.tendsto_cofinite

private instance instProperlyDiscontinuousSMulBundleCover (d : ℕ) :
    ProperlyDiscontinuousSMul (HeisenbergLattice d) (BundleCover d) where
  finite_disjoint_inter_image {K L} hK hL := by
    let c : BundleCover d × BundleCover d → ℝ × ℝ × ℝ := fun w ↦
      (w.1.u - w.2.u, w.1.v - w.2.v, w.1.t - w.2.t - (d : ℝ) * (w.1.v - w.2.v) * w.2.u)
    have hc : Continuous c := by
      refine Continuous.prodMk
        (((continuous_bundleCover_u d).comp continuous_fst).sub
          ((continuous_bundleCover_u d).comp continuous_snd))
        (Continuous.prodMk
          (((continuous_bundleCover_v d).comp continuous_fst).sub
            ((continuous_bundleCover_v d).comp continuous_snd)) ?_)
      have hv : Continuous (fun w : BundleCover d × BundleCover d ↦ w.1.v - w.2.v) :=
        ((continuous_bundleCover_v d).comp continuous_fst).sub
          ((continuous_bundleCover_v d).comp continuous_snd)
      exact (((continuous_bundleCover_t d).comp continuous_fst).sub
        ((continuous_bundleCover_t d).comp continuous_snd)).sub
        ((continuous_const.mul hv).mul ((continuous_bundleCover_u d).comp continuous_snd))
    have hC : IsCompact (c '' (L ×ˢ K)) := (hL.prod hK).image hc
    refine (tendsto_cofinite_cocompact_iff.mp (tendsto_heisenbergLattice_coords d) _ hC).subset
      fun g hg ↦ ?_
    obtain ⟨_, ⟨p, hp, rfl⟩, hgp⟩ := hg
    refine ⟨(g • p, p), ⟨hgp, hp⟩, ?_⟩
    simp only [c, smul_bundleCover_u, smul_bundleCover_v, smul_bundleCover_t, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩

/-- The topological model `H_d \ ℝ⁴` for the punctured total space of the degree-`d` ample line
bundle over the square elliptic curve, obtained as the orbit space of the free properly
discontinuous action of `HeisenbergLattice d` on `ℝ⁴`. -/
abbrev HeisenbergBundleModel (d : ℕ) : Type :=
  MulAction.orbitRel.Quotient (HeisenbergLattice d) (BundleCover d)

/-- Canonical quotient map `BundleCover d → HeisenbergBundleModel d`. -/
abbrev modelMk {d : ℕ} : BundleCover d → HeisenbergBundleModel d :=
  Quotient.mk (MulAction.orbitRel (HeisenbergLattice d) (BundleCover d))

/-- Deck-action invariance of `modelMk`. -/
theorem modelMk_smul {d : ℕ} (g : HeisenbergLattice d) (p : BundleCover d) :
    modelMk (g • p) = modelMk p :=
  MulAction.orbitRel.Quotient.quotient_smul_eq

/-- **Fundamental group of the Heisenberg bundle model**: for every `d : ℕ` and every basepoint
`x : HeisenbergBundleModel d`, `π₁(H_d \ ℝ⁴, x)` is isomorphic to `HeisenbergLattice d`. -/
noncomputable def heisenbergBundleModelFundamentalGroupMulEquiv (d : ℕ)
    (x : HeisenbergBundleModel d) :
    FundamentalGroup (HeisenbergBundleModel d) x ≃* HeisenbergLattice d :=
  let hcov : IsQuotientCoveringMap (modelMk (d := d)) (HeisenbergLattice d) :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  (hcov.fundamentalGroupEquiv ⟨Quotient.out x, Quotient.out_eq x⟩).trans
    (HeisenbergLattice.opMulEquiv d).symm

/-- Factorization of `modelMk` modulo the central `ℤ`-action on the phase coordinate `t`. -/
noncomputable def mkModZ (d : ℕ) :
    (ℝ × ℝ) × AddCircle (1 : ℝ) × ℝ → HeisenbergBundleModel d :=
  fun x ↦ Quotient.liftOn' x.2.1 (fun t : ℝ ↦ modelMk (d := d) ⟨x.1.1, x.1.2, t, x.2.2⟩)
    fun t₁ t₂ h ↦ by
      rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at h
      obtain ⟨k, hk⟩ := h
      rw [zsmul_eq_mul, mul_one] at hk
      have hsmul : (⟨0, 0, -k⟩ : HeisenbergLattice d) •
          (⟨x.1.1, x.1.2, t₂, x.2.2⟩ : BundleCover d) = ⟨x.1.1, x.1.2, t₁, x.2.2⟩ := by
        ext
        · simp [smul_bundleCover_u]
        · simp [smul_bundleCover_v]
        · simp only [smul_bundleCover_t, Int.cast_neg, Int.cast_zero, mul_zero, zero_mul, add_zero]
          linarith
        · rfl
      rw [← hsmul, modelMk_smul]

/-- Evaluation of `mkModZ` on a lifted phase coordinate `t : ℝ`. -/
theorem mkModZ_mk (d : ℕ) (u v t s : ℝ) :
    mkModZ d ((u, v), (t : AddCircle (1 : ℝ)), s) = modelMk ⟨u, v, t, s⟩ := by rfl

/-- The `S¹`-factorization map `mkModZ d` is continuous. -/
theorem continuous_mkModZ (d : ℕ) : Continuous (mkModZ d) := by
  let π : (ℝ × ℝ) × ℝ × ℝ → (ℝ × ℝ) × AddCircle (1 : ℝ) × ℝ :=
    Prod.map id (Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) id)
  have hπ : IsOpenQuotientMap π :=
    IsOpenQuotientMap.id.prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id)
  refine hπ.isQuotientMap.continuous_iff.mpr ?_
  have hcomp : mkModZ d ∘ π =
      fun x : (ℝ × ℝ) × ℝ × ℝ ↦ modelMk (d := d) ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩ := rfl
  rw [hcomp]
  refine continuous_quot_mk.comp ?_
  rw [continuous_to_bundleCover_iff]
  exact ⟨continuous_fst.comp continuous_fst, continuous_snd.comp continuous_fst,
    continuous_fst.comp continuous_snd, continuous_snd.comp continuous_snd⟩

end PaperLib.HeisenbergRealization
