module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.ElementarySpace
public import Mathlib.Topology.Algebra.OpenSubgroup

import TauCeti.Algebra.Module.ZLattice.Cylinder
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Functoriality and Topological Embeddings of Elementary Schwartz Spaces

This module develops transfer properties of `SchwartzBruhat.ElementarySchwartzMap` under proper
open surjective continuous homomorphisms $\varphi : O \to A_1$ defined on an open subgroup
$O \le A_2$ of canonical model elementary abelian Lie groups $A_1, A_2$.

## Main declarations

- `SchwartzBruhat.isCompact_preimage_of_isOpenMap_of_isCompact_ker`: compact preimages under open
  surjective continuous homomorphisms with compact kernel.
- `SchwartzBruhat.coverProj_mem_openAddSubgroup`,
  `SchwartzBruhat.exists_coverLift_of_openAddSubgroup`,
  `SchwartzBruhat.surjective_coverLift_of_isOpenMap`,
  `SchwartzBruhat.exists_rightInverse_coverLift_of_isOpenMap`: connected-component containment in
  open subgroups, continuous real-linear lifting on `ConnectedCover`, surjectivity of the lift for
  open homomorphisms via Baire category, and existence of a continuous linear right inverse.
- `SchwartzBruhat.exists_polyScale_bilipschitz`: bilipschitz equivalence of `polyScale` along a
  proper open surjective homomorphism from an open subgroup.
- `SchwartzBruhat.ElementarySchwartzMap.pullbackCLM`,
  `SchwartzBruhat.ElementarySchwartzMap.pullbackCLM_def`,
  `SchwartzBruhat.ElementarySchwartzMap.pullbackCLM_apply_of_mem`,
  `SchwartzBruhat.ElementarySchwartzMap.pullbackCLM_apply_of_notMem`,
  `SchwartzBruhat.ElementarySchwartzMap.exists_seminorm_pullbackCLM_le`,
  `SchwartzBruhat.ElementarySchwartzMap.exists_le_seminorm_pullbackCLM`,
  `SchwartzBruhat.ElementarySchwartzMap.isEmbedding_pullbackCLM`,
  `SchwartzBruhat.ElementarySchwartzMap.pullbackCLM_translateCLM`: pullback-and-extend-by-zero
  continuous linear operator, quantitative upper and lower seminorm bounds, topological embedding,
  and translation equivariance.
- `SchwartzBruhat.ElementarySchwartzMap.compEquivCLE`,
  `SchwartzBruhat.ElementarySchwartzMap.compEquivCLE_apply`,
  `SchwartzBruhat.ElementarySchwartzMap.compEquivCLE_symm_apply`,
  `SchwartzBruhat.ElementarySchwartzMap.compEquivCLE_translateCLM`: continuous linear equivalence
  induced by a topological group isomorphism between elementary abelian Lie groups.

## Source correspondence

- Section D.1.9 (functoriality and topological embeddings of Schwartz spaces on elementary abelian
  Lie groups supporting Proposition D.1.9.2).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff Pointwise

namespace SchwartzBruhat

/-! ### Part 1: Compact preimages under open surjective homomorphisms -/

section CompactPreimage

/-- An open surjective continuous homomorphism of topological additive groups with compact kernel
from a locally compact group to a Hausdorff group has compact preimages of compact sets. -/
theorem isCompact_preimage_of_isOpenMap_of_isCompact_ker {A B : Type*}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
    [AddCommGroup B] [TopologicalSpace B] [T2Space B]
    (φ : A →ₜ+ B) (hopen : IsOpenMap φ) (hsurj : Function.Surjective φ)
    (hker : IsCompact ((φ : A →+ B).ker : Set A)) {S : Set B} (hS : IsCompact S) :
    IsCompact (φ ⁻¹' S) := by
  choose V hV_comp hV_nhds using fun x : A ↦ exists_compact_mem_nhds x
  have hS_cov : S ⊆ ⋃ x : A, φ '' interior (V x) := fun y _ ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    exact Set.mem_iUnion.mpr ⟨x, ⟨x, mem_interior_iff_mem_nhds.mpr (hV_nhds x), rfl⟩⟩
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun x ↦ φ '' interior (V x))
    (fun x ↦ hopen _ isOpen_interior) hS_cov
  let K : Set A := ⋃ x ∈ F, V x
  have hK : IsCompact K := F.isCompact_biUnion fun x _ ↦ hV_comp x
  have hsub : φ ⁻¹' S ⊆ K + ((φ : A →+ B).ker : Set A) := fun a ha ↦ by
    obtain ⟨x, hxF, v, hv_int, hφv⟩ := Set.mem_iUnion₂.mp (hF ha)
    refine ⟨v, Set.mem_iUnion₂.mpr ⟨x, hxF, interior_subset hv_int⟩, a - v, ?_, add_sub_cancel v a⟩
    change φ (a - v) = 0; rw [map_sub, hφv, sub_self]
  exact (hK.add hker).of_isClosed_subset (hS.isClosed.preimage φ.continuous) hsub

end CompactPreimage

/-! ### Part 2: Connected-component containment and linear lift on `ConnectedCover` -/

section ConnectedCoverLift

/-- Every open additive subgroup of `ElementaryAbelianGroup sig` contains the entire identity
component `Set.range (coverProj sig)`. -/
theorem coverProj_mem_openAddSubgroup {sig : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig)) (w : ConnectedCover sig) :
    coverProj sig w ∈ O := by
  have hclopen : IsClopen ((coverProj sig) ⁻¹' (O : Set (ElementaryAbelianGroup sig))) :=
    ⟨O.isClosed.preimage (coverProj sig).continuous, O.isOpen.preimage (coverProj sig).continuous⟩
  have h0 : (0 : ConnectedCover sig) ∈
      (coverProj sig) ⁻¹' (O : Set (ElementaryAbelianGroup sig)) := by
    change coverProj sig 0 ∈ O; rw [map_zero]; exact O.zero_mem
  have hw : w ∈ (coverProj sig) ⁻¹' (O : Set (ElementaryAbelianGroup sig)) := by
    rw [hclopen.eq_univ ⟨0, h0⟩]; trivial
  exact hw

private lemma exists_clm_lift_unitAddCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : E →ₜ+ UnitAddCircle) :
    ∃ f : E →L[ℝ] ℝ, ∀ v : E, (f v : UnitAddCircle) = χ v := by
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (-(1 / 2 : ℝ))
  have h0_src : (0 : ℝ) ∈ e.source := by
    change (0 : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1); norm_num
  have h0_tgt : (0 : UnitAddCircle) ∈ e.target := by simpa [e] using e.map_source h0_src
  have he0 : e.symm (0 : UnitAddCircle) = 0 := by simpa [e] using e.left_inv h0_src
  let V : Set UnitAddCircle := e.target ∩ e.symm ⁻¹' Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)
  have hV_open : IsOpen V :=
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target isOpen_Ioo
  have h0V : (0 : UnitAddCircle) ∈ V :=
    ⟨h0_tgt, by change e.symm 0 ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4); rw [he0]; norm_num⟩
  have h0pre : (0 : E) ∈ χ ⁻¹' V := by simpa [map_zero] using h0V
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hV_open.preimage χ.continuous) 0 h0pre
  have hadd_local : ∀ {u v : E}, u ∈ Metric.ball (0 : E) δ → v ∈ Metric.ball (0 : E) δ →
      u + v ∈ Metric.ball (0 : E) δ →
      e.symm (χ (u + v)) = e.symm (χ u) + e.symm (χ v) := fun {u v} hu hv huv ↦ by
    have huT : χ u ∈ e.target := (hball hu).1
    have hvT : χ v ∈ e.target := (hball hv).1
    have huvT : χ (u + v) ∈ e.target := (hball huv).1
    have huI : e.symm (χ u) ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) := (hball hu).2
    have hvI : e.symm (χ v) ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) := (hball hv).2
    have huvI : e.symm (χ (u + v)) ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) := (hball huv).2
    have hsum_src : e.symm (χ u) + e.symm (χ v) ∈ e.source :=
      ⟨by linarith [huI.1, hvI.1], by linarith [huI.2, hvI.2]⟩
    have huv_src : e.symm (χ (u + v)) ∈ e.source :=
      ⟨by linarith [huvI.1], by linarith [huvI.2]⟩
    refine e.injOn huv_src hsum_src ?_
    calc e (e.symm (χ (u + v))) = χ (u + v) := e.right_inv huvT
      _ = χ u + χ v := map_add χ u v
      _ = e (e.symm (χ u)) + e (e.symm (χ v)) := by rw [e.right_inv huT, e.right_inv hvT]
      _ = e (e.symm (χ u) + e.symm (χ v)) := by
        change ((e.symm (χ u) : ℝ) : UnitAddCircle) + ((e.symm (χ v) : ℝ) : UnitAddCircle) = _
        rw [← QuotientAddGroup.mk_add]; rfl
  have hnsmul_local : ∀ {w : E} {k : ℕ}, (∀ j ≤ k, j • w ∈ Metric.ball (0 : E) δ) →
      e.symm (χ (k • w)) = (k : ℝ) * e.symm (χ w) := by
    intro w k; induction k with
    | zero => intro _; simp [he0]
    | succ k ih =>
      intro hk
      have hw : w ∈ Metric.ball (0 : E) δ := by
        simpa [one_nsmul] using hk 1 (Nat.succ_le_succ (Nat.zero_le k))
      rw [add_nsmul, one_nsmul,
        hadd_local (hk k (Nat.le_succ k)) hw (by simpa [add_nsmul] using hk (k + 1) le_rfl),
        ih (fun j hj ↦ hk j (Nat.le_succ_of_le hj)), Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  let N : E → ℕ := fun v ↦ ⌊‖v‖ / δ⌋₊ + 1
  have hN_lt : ∀ v : E, ‖v‖ < (N v : ℝ) * δ := fun v ↦
    (div_lt_iff₀ hδ).mp (by simpa [N] using Nat.lt_floor_add_one (‖v‖ / δ))
  let liftFun : E → ℝ := fun v ↦ (N v : ℝ) * e.symm (χ ((N v : ℝ)⁻¹ • v))
  have hball_scaled : ∀ {v : E} {a b : ℕ}, 0 < a → 0 < b → ‖v‖ < (a : ℝ) * δ →
      ∀ j ≤ b, j • (((a : ℝ) * (b : ℝ))⁻¹ • v) ∈ Metric.ball (0 : E) δ :=
    fun {v a b} ha hb hva j hj ↦ by
      have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
      have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
      rw [Metric.mem_ball, dist_zero_right, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have h1 : (j : ℝ) * ((a : ℝ) * (b : ℝ))⁻¹ ≤ (a : ℝ)⁻¹ := by
        have hjle : (j : ℝ) ≤ b := Nat.cast_le.mpr hj
        rw [mul_inv, ← mul_assoc]
        calc (j : ℝ) * (a : ℝ)⁻¹ * (b : ℝ)⁻¹ ≤ (b : ℝ) * (a : ℝ)⁻¹ * (b : ℝ)⁻¹ := by gcongr
          _ = (a : ℝ)⁻¹ := by field_simp
      calc (j : ℝ) * ((a : ℝ) * (b : ℝ))⁻¹ * ‖v‖ ≤ (a : ℝ)⁻¹ * ‖v‖ := by gcongr
        _ < (a : ℝ)⁻¹ * ((a : ℝ) * δ) := by gcongr
        _ = δ := by field_simp
  have hscale_eq : ∀ {v : E} {n : ℕ}, 0 < n → ‖v‖ < (n : ℝ) * δ →
      liftFun v = (n : ℝ) * e.symm (χ ((n : ℝ)⁻¹ • v)) := fun {v n} hn hvn ↦ by
    let m : ℕ := N v
    have hm : 0 < m := Nat.succ_pos _
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let w : E := (((m : ℝ) * (n : ℝ))⁻¹) • v
    have hnw : n • w = (m : ℝ)⁻¹ • v := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 1; field_simp
    have hmw : m • w = (n : ℝ)⁻¹ • v := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 1; field_simp
    have h1 := hnsmul_local (hball_scaled hm hn (hN_lt v))
    have h2 := hnsmul_local (by
      simpa only [mul_comm (n : ℝ) (m : ℝ)] using hball_scaled hn hm hvn)
    rw [hnw] at h1; rw [hmw] at h2
    change (m : ℝ) * e.symm (χ ((m : ℝ)⁻¹ • v)) = _
    rw [h1, h2]; ring
  let liftHom : E →+ ℝ :=
    { toFun := liftFun
      map_zero' := by simp [liftFun, he0]
      map_add' := fun u v ↦ by
        let M : ℝ := max (max ‖u‖ ‖v‖) ‖u + v‖
        let n : ℕ := ⌊M / δ⌋₊ + 1
        have hn : 0 < n := Nat.succ_pos _
        have hnM : M < (n : ℝ) * δ :=
          (div_lt_iff₀ hδ).mp (by simpa [n] using Nat.lt_floor_add_one (M / δ))
        have hu_lt : ‖u‖ < (n : ℝ) * δ :=
          (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hnM)
        have hv_lt : ‖v‖ < (n : ℝ) * δ :=
          (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hnM)
        have huv_lt : ‖u + v‖ < (n : ℝ) * δ := (le_max_right _ _).trans_lt hnM
        have hmem : ∀ x : E, ‖x‖ < (n : ℝ) * δ → ((n : ℝ)⁻¹ • x) ∈ Metric.ball (0 : E) δ :=
          fun x hx ↦ by
            have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
            calc (n : ℝ)⁻¹ * ‖x‖ < (n : ℝ)⁻¹ * ((n : ℝ) * δ) := by gcongr
              _ = δ := by field_simp
        rw [hscale_eq hn huv_lt, hscale_eq hn hu_lt, hscale_eq hn hv_lt, smul_add,
          hadd_local (hmem u hu_lt) (hmem v hv_lt)
            (by rw [← smul_add]; exact hmem (u + v) huv_lt), mul_add] }
  have hcont0 : ContinuousAt liftHom (0 : E) := by
    have he_cont : ContinuousAt e.symm (χ 0) := by
      rw [map_zero]; exact e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds h0_tgt)
    refine (he_cont.comp (χ.continuous.continuousAt (x := (0 : E)))).congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    change e.symm (χ v) = liftFun v
    rw [hscale_eq Nat.zero_lt_one (by simpa using hv)]; simp
  refine ⟨liftHom.toRealLinearMap (continuous_of_continuousAt_zero liftHom hcont0), fun v ↦ ?_⟩
  change ((liftFun v : ℝ) : UnitAddCircle) = χ v
  let m : ℕ := N v
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hv_ball : ((m : ℝ)⁻¹ • v) ∈ Metric.ball (0 : E) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (m : ℝ)⁻¹ * ‖v‖ < (m : ℝ)⁻¹ * ((m : ℝ) * δ) := by gcongr; exact hN_lt v
      _ = δ := by field_simp
  have hright : ((e.symm (χ ((m : ℝ)⁻¹ • v)) : ℝ) : UnitAddCircle) = χ ((m : ℝ)⁻¹ • v) :=
    e.right_inv (hball hv_ball).1
  calc ((liftFun v : ℝ) : UnitAddCircle)
      = ((m • e.symm (χ ((m : ℝ)⁻¹ • v)) : ℝ) : UnitAddCircle) := by
        simp [liftFun, m, nsmul_eq_mul]
    _ = m • ((e.symm (χ ((m : ℝ)⁻¹ • v)) : ℝ) : UnitAddCircle) := by rw [QuotientAddGroup.mk_nsmul]
    _ = m • χ ((m : ℝ)⁻¹ • v) := by rw [hright]
    _ = χ (m • ((m : ℝ)⁻¹ • v)) := (map_nsmul χ m _).symm
    _ = χ v := by
      congr 1; rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hmR.ne', one_smul]

/-- Any continuous additive homomorphism from an open subgroup `O` of `ElementaryAbelianGroup sig₂`
to `ElementaryAbelianGroup sig₁` lifts along `coverProj` to a continuous real-linear map
`ConnectedCover sig₂ →L[ℝ] ConnectedCover sig₁`. -/
theorem exists_coverLift_of_openAddSubgroup {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁) :
    ∃ L : ConnectedCover sig₂ →L[ℝ] ConnectedCover sig₁,
      ∀ w : ConnectedCover sig₂,
        φ ⟨coverProj sig₂ w, coverProj_mem_openAddSubgroup O w⟩ = coverProj sig₁ (L w) := by
  let ψ : ConnectedCover sig₂ →ₜ+ ElementaryAbelianGroup sig₁ :=
    { toFun := fun w ↦ φ ⟨coverProj sig₂ w, coverProj_mem_openAddSubgroup O w⟩
      map_zero' := by
        have h : (⟨coverProj sig₂ 0, coverProj_mem_openAddSubgroup O 0⟩ : O) = 0 := by
          ext <;> simp
        rw [h, map_zero]
      map_add' := fun u v ↦ by
        have h : (⟨coverProj sig₂ (u + v), coverProj_mem_openAddSubgroup O (u + v)⟩ : O) =
            ⟨coverProj sig₂ u, coverProj_mem_openAddSubgroup O u⟩ +
              ⟨coverProj sig₂ v, coverProj_mem_openAddSubgroup O v⟩ := by ext <;> simp
        rw [h, map_add]
      continuous_toFun := φ.continuous.comp ((coverProj sig₂).continuous.subtype_mk _) }
  have hdisc : ∀ w : ConnectedCover sig₂, (ψ w).2.2 = 0 := by
    let g : ConnectedCover sig₂ → DiscreteFactor sig₁ := fun w ↦ (ψ w).2.2
    have hg_cont : Continuous g := (continuous_snd.comp continuous_snd).comp ψ.continuous
    have hclopen : IsClopen (g ⁻¹' {(0 : DiscreteFactor sig₁)}) :=
      ⟨(isClosed_discrete _).preimage hg_cont, (isOpen_discrete _).preimage hg_cont⟩
    have h0 : (0 : ConnectedCover sig₂) ∈ g ⁻¹' {(0 : DiscreteFactor sig₁)} := by
      change (ψ 0).2.2 = 0; rw [map_zero]; rfl
    intro w
    have hw : w ∈ g ⁻¹' {(0 : DiscreteFactor sig₁)} := by
      rw [hclopen.eq_univ ⟨0, h0⟩]; trivial
    exact hw
  let ψ_real : ConnectedCover sig₂ →+ EuclideanSpace ℝ (Fin sig₁.realDim) :=
    { toFun := fun w ↦ (ψ w).1, map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  let L₁ : ConnectedCover sig₂ →L[ℝ] EuclideanSpace ℝ (Fin sig₁.realDim) :=
    ψ_real.toRealLinearMap (continuous_fst.comp ψ.continuous)
  choose f hf using fun i : Fin sig₁.torusDim ↦ exists_clm_lift_unitAddCircle
    { toFun := fun w ↦ (ψ w).2.1 i
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp
      continuous_toFun :=
        (continuous_apply i).comp ((continuous_fst.comp continuous_snd).comp ψ.continuous) }
  let L₂ : ConnectedCover sig₂ →L[ℝ] EuclideanSpace ℝ (Fin sig₁.torusDim) :=
    (EuclideanSpace.equiv (Fin sig₁.torusDim) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi f)
  refine ⟨L₁.prod L₂, fun w ↦ ?_⟩
  ext i
  · rfl
  · exact (hf i w).symm
  · exact congrFun (congrArg Prod.fst (hdisc w)) i
  · exact congrFun (congrArg Prod.snd (hdisc w)) i

private lemma isOpenMap_coverProj (sig : ElementaryLieSignature) :
    IsOpenMap (coverProj sig) := by
  have htorus : IsOpenMap (fun y : EuclideanSpace ℝ (Fin sig.torusDim) ↦
      (fun i ↦ (y i : UnitAddCircle) : UnitAddTorus (Fin sig.torusDim))) :=
    (TauCeti.UnitAddTorus.isOpenQuotientMap_coe.comp
      (EuclideanSpace.equiv (Fin sig.torusDim) ℝ).toHomeomorph.isOpenQuotientMap).isOpenMap
  change IsOpenMap (Prod.map (id : EuclideanSpace ℝ (Fin sig.realDim) → _)
    fun y : EuclideanSpace ℝ (Fin sig.torusDim) ↦
      ((fun i ↦ (y i : UnitAddCircle) : UnitAddTorus (Fin sig.torusDim)),
        (0 : DiscreteFactor sig)))
  refine IsOpenMap.prodMap IsOpenMap.id fun U hU ↦ ?_
  have heq : (fun y : EuclideanSpace ℝ (Fin sig.torusDim) ↦
        ((fun i ↦ (y i : UnitAddCircle) : UnitAddTorus (Fin sig.torusDim)),
          (0 : DiscreteFactor sig))) '' U =
      ((fun y : EuclideanSpace ℝ (Fin sig.torusDim) ↦
        (fun i ↦ (y i : UnitAddCircle) : UnitAddTorus (Fin sig.torusDim))) '' U) ×ˢ
        {(0 : DiscreteFactor sig)} := by
    ext ⟨t, d⟩
    simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨by rintro ⟨y, hy, rfl, rfl⟩; exact ⟨⟨y, hy, rfl⟩, rfl⟩,
      by rintro ⟨⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl, rfl⟩⟩
  rw [heq]; exact (htorus U hU).prod (isOpen_discrete _)

private lemma interior_submodule_eq_empty_of_ne_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Submodule ℝ E} (hW : W ≠ ⊤) :
    interior (W : Set E) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  apply hW; rw [eq_top_iff]; intro v _
  by_cases hv : v = 0
  · subst hv; exact W.zero_mem
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t : ℝ := ε / (2 * ‖v‖)
    have ht_pos : 0 < t := by positivity
    have hmem : x + t • v ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have hcalc : t * ‖v‖ = ε / 2 := by dsimp only [t]; field_simp
      linarith
    have htv : t • v ∈ W := by
      simpa [add_sub_cancel_left] using
        W.sub_mem (interior_subset (hball hmem)) (interior_subset hx)
    simpa [smul_smul, inv_mul_cancel₀ ht_pos.ne'] using W.smul_mem t⁻¹ htv

/-- If `φ : O →ₜ+ ElementaryAbelianGroup sig₁` is an open map, any continuous linear lift
`L : ConnectedCover sig₂ →L[ℝ] ConnectedCover sig₁` of `φ ∘ coverProj sig₂` is surjective. -/
theorem surjective_coverLift_of_isOpenMap {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁) (hopen : IsOpenMap φ)
    (L : ConnectedCover sig₂ →L[ℝ] ConnectedCover sig₁)
    (hL : ∀ w, φ ⟨coverProj sig₂ w, coverProj_mem_openAddSubgroup O w⟩ = coverProj sig₁ (L w)) :
    Function.Surjective L := by
  let ι : ConnectedCover sig₂ → O := fun w ↦ ⟨coverProj sig₂ w, coverProj_mem_openAddSubgroup O w⟩
  have hι_open : IsOpenMap ι := fun V hV ↦ by
    have heq : ι '' V = Subtype.val ⁻¹' (coverProj sig₂ '' V) := by
      ext ⟨a, ha⟩; simp only [Set.mem_image, Set.mem_preimage, ι, Subtype.mk.injEq]
    rw [heq]; exact ((isOpenMap_coverProj sig₂) V hV).preimage continuous_subtype_val
  have hrange_open : IsOpen (Set.range (coverProj sig₁ ∘ L)) := by
    rw [← Set.image_univ, ← (funext hL : φ ∘ ι = coverProj sig₁ ∘ L)]
    exact (hopen.comp hι_open) Set.univ isOpen_univ
  let U : Set (ConnectedCover sig₁) := (coverProj sig₁) ⁻¹' Set.range (coverProj sig₁ ∘ L)
  have hU_open : IsOpen U := hrange_open.preimage (coverProj sig₁).continuous
  let shift : (Fin sig₁.torusDim → ℤ) → ConnectedCover sig₁ := fun m ↦
    (0, (EuclideanSpace.equiv (Fin sig₁.torusDim) ℝ).symm fun i ↦ (m i : ℝ))
  let S : (Fin sig₁.torusDim → ℤ) → Set (ConnectedCover sig₁) := fun m ↦
    (Homeomorph.addRight (shift m)) '' (L.range : Set (ConnectedCover sig₁))
  have hU_eq : U = ⋃ m : Fin sig₁.torusDim → ℤ, S m := by
    ext w
    simp only [U, S, Set.mem_preimage, Set.mem_range, Function.comp_apply, Set.mem_iUnion,
      Set.mem_image, Homeomorph.coe_addRight, SetLike.mem_coe, LinearMap.mem_range,
      ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨v, hv⟩
      have hx : (L v).1 = w.1 := congrArg (fun p : ElementaryAbelianGroup sig₁ ↦ p.1) hv
      have ht : ((fun i ↦ ((L v).2 i : UnitAddCircle)) : UnitAddTorus (Fin sig₁.torusDim)) =
          fun i ↦ (w.2 i : UnitAddCircle) := congrArg (fun p ↦ p.2.1) hv
      obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.mp ht
      refine ⟨m, L v, ⟨v, rfl⟩, ?_⟩
      ext i
      · simp [shift, hx]
      · simpa [shift] using (congrFun hm i).symm
    · rintro ⟨m, _, ⟨v, rfl⟩, rfl⟩
      refine ⟨v, ?_⟩
      ext i <;> simp [shift]
  by_contra hnsurj
  have hne_top : L.range ≠ ⊤ := fun htop ↦ hnsurj fun y ↦ by
    have : y ∈ L.range := by rw [htop]; trivial
    exact this
  have hrange_closed : IsClosed (L.range : Set (ConnectedCover sig₁)) :=
    Submodule.isClosed_of_finiteDimensional L.range
  have hrange_int : interior (L.range : Set (ConnectedCover sig₁)) = ∅ :=
    interior_submodule_eq_empty_of_ne_top hne_top
  have hU_compl_dense : Dense Uᶜ := by
    rw [hU_eq, Set.compl_iUnion]
    refine dense_iInter_of_isOpen
      (fun m ↦ ((Homeomorph.addRight (shift m)).isClosed_image.mpr hrange_closed).isOpen_compl)
      fun m ↦ ?_
    rw [dense_iff_closure_eq, closure_compl]
    have hint : interior (S m) = ∅ := by
      dsimp only [S]
      rw [← (Homeomorph.addRight (shift m)).image_interior, hrange_int, Set.image_empty]
    rw [hint, compl_empty]
  obtain ⟨x, hxU, hxUc⟩ := hU_compl_dense.inter_open_nonempty U hU_open ⟨0, ⟨0, by simp⟩⟩
  exact hxUc hxU

/-- Any continuous linear lift of an open homomorphism `φ : O →ₜ+ ElementaryAbelianGroup sig₁`
admits a continuous real-linear right inverse `R : ConnectedCover sig₁ →L[ℝ] ConnectedCover sig₂`.
-/
theorem exists_rightInverse_coverLift_of_isOpenMap {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁) (hopen : IsOpenMap φ)
    (L : ConnectedCover sig₂ →L[ℝ] ConnectedCover sig₁)
    (hL : ∀ w, φ ⟨coverProj sig₂ w, coverProj_mem_openAddSubgroup O w⟩ = coverProj sig₁ (L w)) :
    ∃ R : ConnectedCover sig₁ →L[ℝ] ConnectedCover sig₂,
      L.comp R = ContinuousLinearMap.id ℝ (ConnectedCover sig₁) := by
  have hsurj := surjective_coverLift_of_isOpenMap O φ hopen L hL
  obtain ⟨R₀, hR₀⟩ := L.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨R₀.toContinuousLinearMap, ContinuousLinearMap.ext fun w ↦ LinearMap.congr_fun hR₀ w⟩

end ConnectedCoverLift

/-! ### Part 3: Bilipschitz equivalence of `polyScale` -/

section PolyScaleBilipschitz

private def projScale (sig : ElementaryLieSignature) :
    ElementaryAbelianGroup sig →ₜ+
      EuclideanSpace ℝ (Fin sig.realDim) × (Fin sig.freeRank → ℝ) where
  toFun a := (a.1, fun i ↦ (a.2.2.1 i : ℝ))
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk
    ((continuous_of_discreteTopology (f := fun d : DiscreteFactor sig ↦
      fun i : Fin sig.freeRank ↦ (d.1 i : ℝ))).comp (continuous_snd.comp continuous_snd))

private lemma norm_intCast_pi {r : ℕ} (z : Fin r → ℤ) :
    ‖(fun i : Fin r ↦ (z i : ℝ))‖ = ‖z‖ := by
  rw [Pi.norm_def, Pi.norm_def]; congr 1

private lemma norm_projScale_le_polyScale {sig : ElementaryLieSignature}
    (a : ElementaryAbelianGroup sig) :
    ‖projScale sig a‖ ≤ polyScale a := by
  change max ‖a.1‖ ‖(fun i ↦ (a.2.2.1 i : ℝ))‖ ≤ ‖a.1‖ + ‖a.2.2.1‖
  rw [norm_intCast_pi]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

private lemma polyScale_le_two_mul_norm_projScale {sig : ElementaryLieSignature}
    (a : ElementaryAbelianGroup sig) :
    polyScale a ≤ 2 * ‖projScale sig a‖ := by
  change ‖a.1‖ + ‖a.2.2.1‖ ≤ 2 * max ‖a.1‖ ‖(fun i ↦ (a.2.2.1 i : ℝ))‖
  rw [norm_intCast_pi]
  linarith [le_max_left ‖a.1‖ ‖a.2.2.1‖, le_max_right ‖a.1‖ ‖a.2.2.1‖]

private lemma isCompact_projScale_le (sig : ElementaryLieSignature) (M : ℝ) :
    IsCompact {a : ElementaryAbelianGroup sig | ‖projScale sig a‖ ≤ M} := by
  let Zset : Set (Fin sig.freeRank → ℤ) := {z | ∀ i, z i ∈ Set.Icc (-⌈M⌉) ⌈M⌉}
  have hZ_fin : Zset.Finite := Set.Finite.pi' fun _ ↦ Set.finite_Icc (-⌈M⌉) ⌈M⌉
  let K : Set (ElementaryAbelianGroup sig) :=
    Metric.closedBall 0 M ×ˢ (Set.univ ×ˢ (Zset ×ˢ Set.univ))
  have hK : IsCompact K :=
    (ProperSpace.isCompact_closedBall 0 M).prod
      (isCompact_univ.prod (hZ_fin.isCompact.prod Set.finite_univ.isCompact))
  have hclosed : IsClosed {a : ElementaryAbelianGroup sig | ‖projScale sig a‖ ≤ M} :=
    isClosed_Iic.preimage (continuous_norm.comp (projScale sig).continuous)
  refine hK.of_isClosed_subset hclosed ?_
  rintro ⟨x, t, ⟨z, f⟩⟩ ha
  have hx : ‖x‖ ≤ M := (le_max_left _ _).trans ha
  have hz : ‖z‖ ≤ M := by
    have h1 : ‖(fun i ↦ (z i : ℝ))‖ ≤ M := (le_max_right _ _).trans ha
    rwa [norm_intCast_pi] at h1
  refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx, trivial, fun i ↦ ?_, trivial⟩
  have hi : |(z i : ℝ)| ≤ M := by
    simpa [Int.norm_eq_abs] using (norm_le_pi_norm z i).trans hz
  have hle_ceil : (z i : ℝ) ≤ (⌈M⌉ : ℝ) := (le_abs_self _).trans (hi.trans (Int.le_ceil M))
  have hge_neg : (-(⌈M⌉ : ℤ) : ℝ) ≤ (z i : ℝ) := by
    linarith [neg_abs_le (z i : ℝ), Int.le_ceil M]
  exact ⟨by exact_mod_cast hge_neg, by exact_mod_cast hle_ceil⟩

private lemma eq_zero_of_isCompact_addSubgroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : AddSubgroup E) (hK : IsCompact (K : Set E)) {v : E} (hv : v ∈ K) : v = 0 := by
  by_contra hne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hne
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 0 / ‖v‖)
  have hle : ‖n • v‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (K.nsmul_mem hv n)
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hle
  linarith [(div_lt_iff₀ hv_pos).mp hn, le_max_left R 0]

private lemma exists_coverSlice_eq (sig : ElementaryLieSignature) (a : ElementaryAbelianGroup sig) :
    ∃ y : EuclideanSpace ℝ (Fin sig.torusDim), coverSlice sig a.2.2 (a.1, y) = a := by
  obtain ⟨y₀, hy₀⟩ := TauCeti.UnitAddTorus.surjective_coe a.2.1
  refine ⟨(EuclideanSpace.equiv (Fin sig.torusDim) ℝ).symm y₀, ?_⟩
  ext i
  · rfl
  · exact congrFun hy₀ i
  · rfl
  · rfl

private lemma projScale_comp_eq_zero_of_fst_free_zero {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁)
    (a : O) (h1 : (a : ElementaryAbelianGroup sig₂).1 = 0)
    (h2 : (a : ElementaryAbelianGroup sig₂).2.2.1 = 0) :
    projScale sig₁ (φ a) = 0 := by
  let Target := EuclideanSpace ℝ (Fin sig₁.realDim) × (Fin sig₁.freeRank → ℝ)
  let Φ : O →ₜ+ Target := (projScale sig₁).comp φ
  let K₀ : AddSubgroup O :=
    { carrier := {b : O | (b : ElementaryAbelianGroup sig₂).1 = 0 ∧
        (b : ElementaryAbelianGroup sig₂).2.2.1 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := by
        rintro b c ⟨hb1, hb2⟩ ⟨hc1, hc2⟩; exact ⟨by simp [hb1, hc1], by simp [hb2, hc2]⟩
      neg_mem' := by rintro b ⟨hb1, hb2⟩; exact ⟨by simp [hb1], by simp [hb2]⟩ }
  let B₀ : Set (ElementaryAbelianGroup sig₂) :=
    {(0 : EuclideanSpace ℝ (Fin sig₂.realDim))} ×ˢ
      (Set.univ ×ˢ ({(0 : Fin sig₂.freeRank → ℤ)} ×ˢ Set.univ))
  have hB₀ : IsCompact B₀ :=
    isCompact_singleton.prod (isCompact_univ.prod
      (isCompact_singleton.prod Set.finite_univ.isCompact))
  have himg : Subtype.val '' (K₀ : Set O) = (O : Set (ElementaryAbelianGroup sig₂)) ∩ B₀ := by
    ext ⟨x, t, ⟨z, f⟩⟩
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_inter_iff, B₀, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_univ, true_and, and_true]
    exact ⟨by rintro ⟨⟨b, hb⟩, ⟨hb1, hb2⟩, rfl⟩; exact ⟨hb, hb1, hb2⟩,
      by rintro ⟨hb, hx, hz⟩; exact ⟨⟨(x, t, (z, f)), hb⟩, ⟨hx, hz⟩, rfl⟩⟩
  have himg_comp : IsCompact (Subtype.val '' (K₀ : Set O)) :=
    himg ▸ hB₀.of_isClosed_subset (O.isClosed.inter hB₀.isClosed) Set.inter_subset_right
  have hK₀_comp : IsCompact (K₀ : Set O) :=
    Topology.IsInducing.subtypeVal.isCompact_iff.mpr himg_comp
  exact eq_zero_of_isCompact_addSubgroup (K₀.map (Φ : O →+ Target))
    (hK₀_comp.image Φ.continuous) ⟨a, ⟨h1, h2⟩, rfl⟩

private lemma exists_discrete_zBasis {sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂)) :
    ∃ (s : ℕ) (v : Fin s → (Fin sig₂.freeRank → ℝ)) (av : Fin s → O),
      LinearIndependent ℝ v ∧
      (∀ j, (av j : ElementaryAbelianGroup sig₂).1 = 0 ∧
        (fun i ↦ ((av j : ElementaryAbelianGroup sig₂).2.2.1 i : ℝ)) = v j) ∧
      ∀ a : O, ∃ c : Fin s → ℤ,
        (fun i ↦ ((a : ElementaryAbelianGroup sig₂).2.2.1 i : ℝ)) = ∑ j, c j • v j := by
  let castZ : (Fin sig₂.freeRank → ℤ) →+ (Fin sig₂.freeRank → ℝ) :=
    AddMonoidHom.mk' (fun z i ↦ (z i : ℝ)) fun z₁ z₂ ↦ funext fun i ↦ Int.cast_add (z₁ i) (z₂ i)
  let D₀ : AddSubgroup (Fin sig₂.freeRank → ℝ) :=
    { carrier := {w | ∃ (z : Fin sig₂.freeRank → ℤ) (f : TorsionFactor sig₂),
        ((0 : EuclideanSpace ℝ (Fin sig₂.realDim)),
          (0 : UnitAddTorus (Fin sig₂.torusDim)), (z, f)) ∈ O ∧ castZ z = w}
      zero_mem' := ⟨0, 0, O.zero_mem, map_zero castZ⟩
      add_mem' := by
        rintro _ _ ⟨z₁, f₁, h₁, rfl⟩ ⟨z₂, f₂, h₂, rfl⟩
        exact ⟨z₁ + z₂, f₁ + f₂, by simpa using O.add_mem h₁ h₂, map_add castZ z₁ z₂⟩
      neg_mem' := by
        rintro _ ⟨z, f, h, rfl⟩
        exact ⟨-z, -f, by simpa using O.neg_mem h, map_neg castZ z⟩ }
  have hD₀_disc : DiscreteTopology D₀ := by
    refine discreteTopology_iff_isOpen_singleton_zero.mpr <|
      isOpen_induced_iff.mpr ⟨Metric.ball 0 1, Metric.isOpen_ball, ?_⟩
    ext ⟨w, ⟨z, f, _, hw⟩⟩
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff,
      Subtype.ext_iff, ZeroMemClass.coe_zero]
    constructor
    · intro hlt; rw [← hw] at hlt ⊢; ext i
      have hi : |(z i : ℝ)| < 1 := by
        have hle : ‖(z i : ℝ)‖ ≤ ‖castZ z‖ := norm_le_pi_norm (castZ z) i
        simpa [Real.norm_eq_abs] using hle.trans_lt hlt
      have hzi : z i = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hi)
      simp [castZ, hzi]
    · intro h0; rw [h0, norm_zero]; exact zero_lt_one
  obtain ⟨B, hB⟩ := D₀.exists_basis_span_range_comp_inl_eq
  let s : ℕ := Module.finrank ℤ D₀.toIntSubmodule
  let v : Fin s → (Fin sig₂.freeRank → ℝ) := B ∘ Sum.inl
  have hv_lin : LinearIndependent ℝ v := B.linearIndependent.comp Sum.inl Sum.inl_injective
  have hv_mem : ∀ j : Fin s, v j ∈ D₀ := fun j ↦ by
    rw [← hB]; exact Submodule.subset_span ⟨j, rfl⟩
  choose zv fv hzv_mem hzv_eq using hv_mem
  refine ⟨s, v, fun j ↦ ⟨(0, 0, (zv j, fv j)), hzv_mem j⟩, hv_lin,
    fun j ↦ ⟨rfl, hzv_eq j⟩, fun a ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_coverSlice_eq sig₂ (a : ElementaryAbelianGroup sig₂)
  have hdiff : (a : ElementaryAbelianGroup sig₂) -
      coverProj sig₂ ((a : ElementaryAbelianGroup sig₂).1, y) ∈ O :=
    O.sub_mem a.2 (coverProj_mem_openAddSubgroup O ((a : ElementaryAbelianGroup sig₂).1, y))
  have heq : (a : ElementaryAbelianGroup sig₂) -
      coverProj sig₂ ((a : ElementaryAbelianGroup sig₂).1, y) =
      (0, 0, (a : ElementaryAbelianGroup sig₂).2.2) := by
    have hsub := congrArg (fun p ↦ p - coverProj sig₂ ((a : ElementaryAbelianGroup sig₂).1, y))
      hy.symm
    rwa [coverSlice_eq_coverProj_add, add_sub_cancel_left] at hsub
  have hwD₀ : castZ (a : ElementaryAbelianGroup sig₂).2.2.1 ∈ D₀ := by
    rw [heq] at hdiff; exact ⟨_, _, hdiff, rfl⟩
  rw [← hB] at hwD₀
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hwD₀
  exact ⟨c, hc.symm⟩

private lemma injective_projScale_extension {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁)
    (hopen : IsOpenMap φ) (hsurj : Function.Surjective φ)
    (hker : IsCompact ((φ : O →+ ElementaryAbelianGroup sig₁).ker : Set O))
    {s : ℕ} {v : Fin s → (Fin sig₂.freeRank → ℝ)} {av : Fin s → O}
    (hv_lin : LinearIndependent ℝ v)
    (hav : ∀ j, (av j : ElementaryAbelianGroup sig₂).1 = 0 ∧
      (fun i ↦ ((av j : ElementaryAbelianGroup sig₂).2.2.1 i : ℝ)) = v j)
    (T : EuclideanSpace ℝ (Fin sig₂.realDim) × Submodule.span ℝ (Set.range v) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin sig₁.realDim) × (Fin sig₁.freeRank → ℝ))
    (T_disc : Submodule.span ℝ (Set.range v) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin sig₁.realDim) × (Fin sig₁.freeRank → ℝ))
    (hT_snd : ∀ y, T (0, y) = T_disc y)
    (hT_eq : ∀ (a : O) (ha : (fun i ↦ ((a : ElementaryAbelianGroup sig₂).2.2.1 i : ℝ)) ∈
      Submodule.span ℝ (Set.range v)),
      T ((a : ElementaryAbelianGroup sig₂).1, ⟨_, ha⟩) = projScale sig₁ (φ a)) :
    Function.Injective T := by
  let U_R := Submodule.span ℝ (Set.range v)
  let bU : Module.Basis (Fin s) ℝ U_R := Module.Basis.span hv_lin
  have hbU_val : ∀ j : Fin s, ((bU j : U_R) : Fin sig₂.freeRank → ℝ) = v j := fun j ↦
    congrArg Subtype.val (Module.Basis.span_apply hv_lin j)
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hTxy
  by_contra hne
  have hpos : 0 < ‖(x, y)‖ := norm_pos_iff.mpr hne
  let M₀ : ℝ := ∑ j : Fin s, (1 / 2 : ℝ) * ‖bU j‖
  let M₁ : ℝ := ‖T_disc.toContinuousLinearMap‖ * M₀
  have hpre_comp : IsCompact (φ ⁻¹' {b : ElementaryAbelianGroup sig₁ | ‖projScale sig₁ b‖ ≤ M₁}) :=
    isCompact_preimage_of_isOpenMap_of_isCompact_ker φ hopen hsurj hker
      (isCompact_projScale_le sig₁ M₁)
  have hproj_comp : IsCompact ((fun a : O ↦ projScale sig₂ (a : ElementaryAbelianGroup sig₂)) ''
      (φ ⁻¹' {b : ElementaryAbelianGroup sig₁ | ‖projScale sig₁ b‖ ≤ M₁})) :=
    hpre_comp.image ((projScale sig₂).continuous.comp continuous_subtype_val)
  obtain ⟨R, hR⟩ := hproj_comp.isBounded.subset_closedBall 0
  obtain ⟨k, hk⟩ := exists_nat_gt ((max R 0 + M₀) / ‖(x, y)‖)
  let ck : Fin s → ℤ := fun j ↦ round ((k : ℝ) * bU.repr y j)
  let ak : O :=
    ⟨coverProj sig₂ ((k : ℝ) • x, 0), coverProj_mem_openAddSubgroup O ((k : ℝ) • x, 0)⟩ +
      ∑ j : Fin s, ck j • av j
  let yk : U_R := ∑ j : Fin s, (ck j : ℝ) • bU j
  have hak_val : (ak : ElementaryAbelianGroup sig₂) =
      coverProj sig₂ ((k : ℝ) • x, 0) +
        ∑ j : Fin s, ck j • (av j : ElementaryAbelianGroup sig₂) := by
    simp [ak, AddSubgroupClass.coe_zsmul]
  have hak_fst : (ak : ElementaryAbelianGroup sig₂).1 = (k : ℝ) • x := by
    rw [hak_val, Prod.fst_add, Prod.fst_sum]
    simp [hav]
  have hak_z : (fun i ↦ ((ak : ElementaryAbelianGroup sig₂).2.2.1 i : ℝ)) = (yk : _) := by
    ext i
    rw [hak_val, Prod.snd_add, Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.snd_sum, Prod.fst_sum]
    simp only [coverProj_apply, coverSlice_snd_snd, Prod.fst_zero, zero_add, Finset.sum_apply,
      Pi.smul_apply, Int.cast_sum, yk, Submodule.coe_sum, SetLike.val_smul, smul_eq_mul, hbU_val]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Prod.smul_snd, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul,
      Int.cast_id, congrFun (hav j).2 i]
  have hdiff_norm : ‖yk - (k : ℝ) • y‖ ≤ M₀ := by
    have hy_repr : (k : ℝ) • y = ∑ j : Fin s, ((k : ℝ) * bU.repr y j) • bU j := by
      conv_lhs => rw [← bU.sum_repr y, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
    rw [hy_repr]
    have hsub : yk - ∑ j : Fin s, ((k : ℝ) * bU.repr y j) • bU j =
        ∑ j : Fin s, ((ck j : ℝ) - (k : ℝ) * bU.repr y j) • bU j := by
      dsimp only [yk]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦
        (sub_smul (ck j : ℝ) ((k : ℝ) * bU.repr y j) (bU j)).symm
    rw [hsub]
    calc ‖∑ j : Fin s, ((ck j : ℝ) - (k : ℝ) * bU.repr y j) • bU j‖
        ≤ ∑ j : Fin s, ‖((ck j : ℝ) - (k : ℝ) * bU.repr y j) • bU j‖ := norm_sum_le _ _
      _ = ∑ j : Fin s, |(ck j : ℝ) - (k : ℝ) * bU.repr y j| * ‖bU j‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin s, (1 / 2 : ℝ) * ‖bU j‖ := Finset.sum_le_sum fun j _ ↦ by
        gcongr; rw [abs_sub_comm]; exact abs_sub_round _
  have hΦak : projScale sig₁ (φ ak) = T_disc (yk - (k : ℝ) • y) := by
    have haU : (fun i ↦ ((ak : ElementaryAbelianGroup sig₂).2.2.1 i : ℝ)) ∈ U_R := by
      rw [hak_z]; exact yk.2
    have h1 := hT_eq ak haU
    have hu_eq : ((ak : ElementaryAbelianGroup sig₂).1, (⟨_, haU⟩ : U_R)) = ((k : ℝ) • x, yk) :=
      Prod.ext hak_fst (Subtype.ext hak_z)
    rw [hu_eq] at h1
    have h0 : T ((k : ℝ) • x, (k : ℝ) • y) = 0 := by
      change T ((k : ℝ) • (x, y)) = 0; rw [map_smul, hTxy, smul_zero]
    rw [← h1, ← sub_zero (T ((k : ℝ) • x, yk)), ← h0, ← map_sub]
    have hpair : ((k : ℝ) • x, yk) - ((k : ℝ) • x, (k : ℝ) • y) = (0, yk - (k : ℝ) • y) := by
      ext <;> simp
    rw [hpair, hT_snd]
  have hak_mem : ak ∈ φ ⁻¹' {b : ElementaryAbelianGroup sig₁ | ‖projScale sig₁ b‖ ≤ M₁} := by
    change ‖projScale sig₁ (φ ak)‖ ≤ M₁
    rw [hΦak]
    exact (T_disc.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg _))
  have hnorm_ak : ‖((k : ℝ) • x, yk)‖ ≤ R := by
    have hak_R : ‖projScale sig₂ (ak : ElementaryAbelianGroup sig₂)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨ak, hak_mem, rfl⟩
    have h1 : ‖projScale sig₂ (ak : ElementaryAbelianGroup sig₂)‖ =
        max ‖(k : ℝ) • x‖ ‖(yk : Fin sig₂.freeRank → ℝ)‖ := by
      change max ‖(ak : ElementaryAbelianGroup sig₂).1‖
          ‖(fun i ↦ ((ak : ElementaryAbelianGroup sig₂).2.2.1 i : ℝ))‖ = _
      rw [hak_fst, hak_z]
    simpa [Prod.norm_def, h1] using hak_R
  have htri : (k : ℝ) * ‖(x, y)‖ ≤ ‖((k : ℝ) • x, yk)‖ + ‖yk - (k : ℝ) • y‖ := by
    have hsmul : (k : ℝ) * ‖(x, y)‖ = ‖((k : ℝ) • x, (k : ℝ) • y)‖ := by
      change (k : ℝ) * ‖(x, y)‖ = ‖(k : ℝ) • (x, y)‖; rw [norm_smul, Real.norm_natCast]
    rw [hsmul]
    have heq : ((k : ℝ) • x, (k : ℝ) • y) = ((k : ℝ) • x, yk) + (0, (k : ℝ) • y - yk) := by
      ext <;> simp
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖((0 : EuclideanSpace ℝ (Fin sig₂.realDim)), (k : ℝ) • y - yk)‖ =
        ‖yk - (k : ℝ) • y‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_sub_rev]
    rw [h2]
  linarith [(div_lt_iff₀ hpos).mp hk, le_max_left R 0]

/-- Along any open surjective continuous homomorphism `φ : O →ₜ+ ElementaryAbelianGroup sig₁` with
compact kernel from an open subgroup `O ≤ ElementaryAbelianGroup sig₂`, the polynomial growth scale
`polyScale` is bilipschitz equivalent. -/
theorem exists_polyScale_bilipschitz {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁)
    (hopen : IsOpenMap φ) (hsurj : Function.Surjective φ)
    (hker : IsCompact ((φ : O →+ ElementaryAbelianGroup sig₁).ker : Set O)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : O,
      c * polyScale (a : ElementaryAbelianGroup sig₂) ≤ polyScale (φ a) ∧
      polyScale (φ a) ≤ C * polyScale (a : ElementaryAbelianGroup sig₂) := by
  let Target := EuclideanSpace ℝ (Fin sig₁.realDim) × (Fin sig₁.freeRank → ℝ)
  let Φ : O →ₜ+ Target := (projScale sig₁).comp φ
  obtain ⟨s, v, av, hv_lin, hav, ha_span⟩ := exists_discrete_zBasis O
  let U_R : Submodule ℝ (Fin sig₂.freeRank → ℝ) := Submodule.span ℝ (Set.range v)
  let bU : Module.Basis (Fin s) ℝ U_R := Module.Basis.span hv_lin
  have hbU_val : ∀ j : Fin s, ((bU j : U_R) : Fin sig₂.freeRank → ℝ) = v j := fun j ↦
    congrArg Subtype.val (Module.Basis.span_apply hv_lin j)
  let Φ_realHom : EuclideanSpace ℝ (Fin sig₂.realDim) →+ Target :=
    { toFun := fun x ↦ Φ ⟨coverProj sig₂ (x, 0), coverProj_mem_openAddSubgroup O (x, 0)⟩
      map_zero' := by
        have h : (⟨coverProj sig₂ (0, 0), coverProj_mem_openAddSubgroup O (0, 0)⟩ : O) = 0 := by
          ext <;> simp
        rw [h, map_zero]
      map_add' := fun x₁ x₂ ↦ by
        have h : (⟨coverProj sig₂ (x₁ + x₂, 0),
            coverProj_mem_openAddSubgroup O (x₁ + x₂, 0)⟩ : O) =
            ⟨coverProj sig₂ (x₁, 0), coverProj_mem_openAddSubgroup O (x₁, 0)⟩ +
              ⟨coverProj sig₂ (x₂, 0), coverProj_mem_openAddSubgroup O (x₂, 0)⟩ := by ext <;> simp
        rw [h, map_add] }
  have hΦ_realCont : Continuous Φ_realHom :=
    Φ.continuous.comp
      (((coverProj sig₂).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
  let T_real : EuclideanSpace ℝ (Fin sig₂.realDim) →ₗ[ℝ] Target :=
    (Φ_realHom.toRealLinearMap hΦ_realCont).toLinearMap
  let T_disc : U_R →ₗ[ℝ] Target := bU.constr ℝ fun j ↦ Φ (av j)
  let T : EuclideanSpace ℝ (Fin sig₂.realDim) × U_R →ₗ[ℝ] Target :=
    T_real.comp (LinearMap.fst ℝ _ _) + T_disc.comp (LinearMap.snd ℝ _ _)
  have ha_mem_U : ∀ a : O, (fun i ↦ ((a : ElementaryAbelianGroup sig₂).2.2.1 i : ℝ)) ∈ U_R :=
    fun a ↦ by
      obtain ⟨c, hc⟩ := ha_span a
      rw [hc]
      refine Submodule.sum_mem U_R fun j _ ↦ ?_
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem U_R _ (Submodule.subset_span ⟨j, rfl⟩)
  have hT_eq : ∀ (a : O) (ha : (fun i ↦ ((a : ElementaryAbelianGroup sig₂).2.2.1 i : ℝ)) ∈ U_R),
      T ((a : ElementaryAbelianGroup sig₂).1, ⟨_, ha⟩) = Φ a := fun a ha ↦ by
    obtain ⟨c, hc⟩ := ha_span a
    let a_real : O := ⟨coverProj sig₂ ((a : ElementaryAbelianGroup sig₂).1, 0),
      coverProj_mem_openAddSubgroup O ((a : ElementaryAbelianGroup sig₂).1, 0)⟩
    let a_disc : O := ∑ j : Fin s, c j • av j
    have ha_disc_val : (a_disc : ElementaryAbelianGroup sig₂) =
        ∑ j : Fin s, c j • (av j : ElementaryAbelianGroup sig₂) := by
      simp [a_disc, AddSubgroupClass.coe_zsmul]
    have hdiff_fst : ((a - (a_real + a_disc) : O) : ElementaryAbelianGroup sig₂).1 = 0 := by
      change (a : ElementaryAbelianGroup sig₂).1 -
        ((a_real : ElementaryAbelianGroup sig₂).1 + (a_disc : ElementaryAbelianGroup sig₂).1) = 0
      rw [ha_disc_val, Prod.fst_sum]; simp [a_real, hav]
    have hdiff_z : ((a - (a_real + a_disc) : O) : ElementaryAbelianGroup sig₂).2.2.1 = 0 := by
      ext i
      change (a : ElementaryAbelianGroup sig₂).2.2.1 i -
        ((a_real : ElementaryAbelianGroup sig₂).2.2.1 i +
          (a_disc : ElementaryAbelianGroup sig₂).2.2.1 i) = 0
      have h1 : ((a_disc : ElementaryAbelianGroup sig₂).2.2.1 i : ℝ) =
          ((a : ElementaryAbelianGroup sig₂).2.2.1 i : ℝ) := by
        rw [ha_disc_val, Prod.snd_sum, Prod.snd_sum, Prod.fst_sum]
        have hi := congrFun hc i
        simp only [Finset.sum_apply, zsmul_eq_mul] at hi ⊢
        rw [Int.cast_sum, hi]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Prod.smul_snd, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul]
        rw [congrFun (hav j).2 i]
        rfl
      have h2 : (a_disc : ElementaryAbelianGroup sig₂).2.2.1 i =
          (a : ElementaryAbelianGroup sig₂).2.2.1 i := by exact_mod_cast h1
      simp [a_real, h2]
    have hΦ_eq : Φ a = Φ a_real + Φ a_disc := by
      have h0 := projScale_comp_eq_zero_of_fst_free_zero O φ (a - (a_real + a_disc))
        hdiff_fst hdiff_z
      change Φ (a - (a_real + a_disc)) = 0 at h0
      rw [map_sub, sub_eq_zero, map_add] at h0; exact h0
    have hU_eq : (⟨_, ha⟩ : U_R) = ∑ j : Fin s, (c j : ℝ) • bU j := by
      ext i
      have hi := congrFun hc i
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hbU_val]
      simpa [Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul] using hi
    have hT_disc_eq : T_disc ⟨_, ha⟩ = Φ a_disc := by
      rw [hU_eq, map_sum, show a_disc = ∑ j : Fin s, c j • av j from rfl, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_zsmul, Int.cast_smul_eq_zsmul]
      exact congrArg (c j • ·) (bU.constr_basis ℝ _ j)
    change T_real (a : ElementaryAbelianGroup sig₂).1 + T_disc ⟨_, ha⟩ = Φ a
    rw [hΦ_eq, hT_disc_eq]; rfl
  have hT_inj : Function.Injective T :=
    injective_projScale_extension O φ hopen hsurj hker hv_lin hav T T_disc
      (fun y ↦ by change T_real 0 + T_disc y = T_disc y; rw [map_zero, zero_add]) hT_eq
  let T_clm := T.toContinuousLinearMap
  let e_range := LinearEquiv.ofInjective T hT_inj
  let S_clm := e_range.symm.toContinuousLinearMap
  let c₀ : ℝ := (‖S_clm‖ + 1)⁻¹
  let C₀ : ℝ := ‖T_clm‖ + 1
  refine ⟨c₀ / 2, 2 * C₀, by positivity, by positivity, fun a ↦ ?_⟩
  let ua : EuclideanSpace ℝ (Fin sig₂.realDim) × U_R :=
    ((a : ElementaryAbelianGroup sig₂).1, ⟨_, ha_mem_U a⟩)
  have hua_norm : ‖ua‖ = ‖projScale sig₂ (a : ElementaryAbelianGroup sig₂)‖ := rfl
  have hTua : T ua = projScale sig₁ (φ a) := hT_eq a (ha_mem_U a)
  have hlow_T : c₀ * ‖ua‖ ≤ ‖T ua‖ := by
    have hinv : S_clm ⟨T ua, ua, rfl⟩ = ua := e_range.symm_apply_apply ua
    have h1 : ‖ua‖ ≤ ‖S_clm‖ * ‖T ua‖ := by simpa [hinv] using S_clm.le_opNorm ⟨T ua, ua, rfl⟩
    rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ‖S_clm‖ + 1)]
    linarith [norm_nonneg (T ua)]
  have hup_T : ‖T ua‖ ≤ C₀ * ‖ua‖ := by
    have h1 : ‖T ua‖ ≤ ‖T_clm‖ * ‖ua‖ := T_clm.le_opNorm ua
    linarith [norm_nonneg ua]
  refine ⟨?_, ?_⟩
  · calc (c₀ / 2) * polyScale (a : ElementaryAbelianGroup sig₂)
        ≤ (c₀ / 2) * (2 * ‖projScale sig₂ (a : ElementaryAbelianGroup sig₂)‖) := by
          gcongr; exact polyScale_le_two_mul_norm_projScale _
      _ = c₀ * ‖ua‖ := by rw [hua_norm]; ring
      _ ≤ ‖T ua‖ := hlow_T
      _ = ‖projScale sig₁ (φ a)‖ := by rw [hTua]
      _ ≤ polyScale (φ a) := norm_projScale_le_polyScale _
  · calc polyScale (φ a)
        ≤ 2 * ‖projScale sig₁ (φ a)‖ := polyScale_le_two_mul_norm_projScale _
      _ = 2 * ‖T ua‖ := by rw [hTua]
      _ ≤ 2 * (C₀ * ‖ua‖) := by gcongr
      _ = (2 * C₀) * ‖projScale sig₂ (a : ElementaryAbelianGroup sig₂)‖ := by rw [hua_norm]; ring
      _ ≤ (2 * C₀) * polyScale (a : ElementaryAbelianGroup sig₂) := by
          gcongr; exact norm_projScale_le_polyScale _

end PolyScaleBilipschitz

/-! ### Part 4: Pullback CLM, topological embedding, and isomorphism equivalence -/

namespace ElementarySchwartzMap

section Pullback

private lemma coverSlice_add_coverProj {sig : ElementaryLieSignature} (d : DiscreteFactor sig)
    (w u : ConnectedCover sig) :
    coverSlice sig d w + coverProj sig u = coverSlice sig d (w + u) := by
  ext i <;> simp

private lemma coverProj_add_coverSlice {sig : ElementaryLieSignature} (u : ConnectedCover sig)
    (d : DiscreteFactor sig) (w : ConnectedCover sig) :
    coverProj sig u + coverSlice sig d w = coverSlice sig d (u + w) := by
  ext i <;> simp

private lemma coverSlice_mem_openAddSubgroup_iff {sig : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig)) (d : DiscreteFactor sig)
    (w : ConnectedCover sig) :
    coverSlice sig d w ∈ O ↔
      ((0 : EuclideanSpace ℝ (Fin sig.realDim)), (0 : UnitAddTorus (Fin sig.torusDim)), d) ∈ O := by
  rw [coverSlice_eq_coverProj_add]
  exact ⟨fun h ↦ by
      simpa [add_sub_cancel_left] using O.sub_mem h (coverProj_mem_openAddSubgroup O w),
    fun h ↦ O.add_mem (coverProj_mem_openAddSubgroup O w) h⟩

private lemma one_add_le_max_mul {α x y : ℝ} (hy : 0 ≤ y) (hxy : x ≤ α * y) :
    1 + x ≤ max 1 α * (1 + y) := by
  have h1 : (1 : ℝ) ≤ max 1 α := le_max_left _ _
  have h2 : α * y ≤ max 1 α * y := mul_le_mul_of_nonneg_right (le_max_right _ _) hy
  linarith

private lemma norm_iteratedFDeriv_comp_affine_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E₁ → ℂ} (hf : ContDiff ℝ ∞ f) (A : E₂ →L[ℝ] E₁) (b : E₁) (j : ℕ) (w : E₂) :
    ‖iteratedFDeriv ℝ j (fun u ↦ f (A u + b)) w‖ ≤
      ‖iteratedFDeriv ℝ j f (A w + b)‖ * ‖A‖ ^ j := by
  have hf_shift : ContDiff ℝ ∞ (fun v : E₁ ↦ f (v + b)) :=
    hf.comp (contDiff_id.add contDiff_const)
  change ‖iteratedFDeriv ℝ j ((fun v : E₁ ↦ f (v + b)) ∘ A) w‖ ≤ _
  rw [A.iteratedFDeriv_comp_right hf_shift w (mod_cast le_top),
    iteratedFDeriv_comp_add_right j b (A w)]
  calc ‖(iteratedFDeriv ℝ j f (A w + b)).compContinuousLinearMap fun _ ↦ A‖
      ≤ ‖iteratedFDeriv ℝ j f (A w + b)‖ * ∏ _i : Fin j, ‖A‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ j f (A w + b)‖ * ‖A‖ ^ j := by simp

private lemma pullback_coset_eq_affine {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁)
    {L : ConnectedCover sig₂ →L[ℝ] ConnectedCover sig₁}
    (hL : ∀ w, φ ⟨coverProj sig₂ w, coverProj_mem_openAddSubgroup O w⟩ = coverProj sig₁ (L w))
    {d : DiscreteFactor sig₂} (hd : ((0 : EuclideanSpace ℝ (Fin sig₂.realDim)),
      (0 : UnitAddTorus (Fin sig₂.torusDim)), d) ∈ O) :
    ∃ (d₁ : DiscreteFactor sig₁) (w₁ : ConnectedCover sig₁),
      ∀ (w : ConnectedCover sig₂) (hw : coverSlice sig₂ d w ∈ O),
        φ ⟨coverSlice sig₂ d w, hw⟩ = coverSlice sig₁ d₁ (L w + w₁) := by
  let b : ElementaryAbelianGroup sig₁ := φ ⟨(0, 0, d), hd⟩
  obtain ⟨y₁, hy₁⟩ := exists_coverSlice_eq sig₁ b
  refine ⟨b.2.2, (b.1, y₁), fun w hw ↦ ?_⟩
  have hsplit : (⟨coverSlice sig₂ d w, hw⟩ : O) =
      ⟨coverProj sig₂ w, coverProj_mem_openAddSubgroup O w⟩ + ⟨(0, 0, d), hd⟩ :=
    Subtype.ext (coverSlice_eq_coverProj_add sig₂ d w)
  calc φ ⟨coverSlice sig₂ d w, hw⟩
      = coverProj sig₁ (L w) + b := by rw [hsplit, map_add, hL w]
    _ = coverProj sig₁ (L w) + coverSlice sig₁ b.2.2 (b.1, y₁) := by rw [hy₁]
    _ = coverSlice sig₁ b.2.2 (L w + (b.1, y₁)) := coverProj_add_coverSlice _ _ _

private lemma pullback_smooth {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁) (h : ElementarySchwartzMap sig₁)
    (d : DiscreteFactor sig₂) :
    ContDiff ℝ ∞ (fun w : ConnectedCover sig₂ ↦
      @dite ℂ (coverSlice sig₂ d w ∈ O) (Classical.propDecidable _)
        (fun ha ↦ h (φ ⟨coverSlice sig₂ d w, ha⟩)) (fun _ ↦ 0)) := by
  obtain ⟨L, hL⟩ := exists_coverLift_of_openAddSubgroup O φ
  by_cases hd : ((0 : EuclideanSpace ℝ (Fin sig₂.realDim)),
      (0 : UnitAddTorus (Fin sig₂.torusDim)), d) ∈ O
  · obtain ⟨d₁, w₁, haff⟩ := pullback_coset_eq_affine O φ hL hd
    have heq : (fun w : ConnectedCover sig₂ ↦
          @dite ℂ (coverSlice sig₂ d w ∈ O) (Classical.propDecidable _)
            (fun ha ↦ h (φ ⟨coverSlice sig₂ d w, ha⟩)) (fun _ ↦ 0)) =
        fun w ↦ h (coverSlice sig₁ d₁ (L w + w₁)) := funext fun w ↦ by
      have hw := (coverSlice_mem_openAddSubgroup_iff O d w).mpr hd
      rw [dite_eq_left hw, haff w hw]
    rw [heq]; exact (h.smooth d₁).comp (L.contDiff.add contDiff_const)
  · have heq : (fun w : ConnectedCover sig₂ ↦
          @dite ℂ (coverSlice sig₂ d w ∈ O) (Classical.propDecidable _)
            (fun ha ↦ h (φ ⟨coverSlice sig₂ d w, ha⟩)) (fun _ ↦ 0)) =
        fun _ ↦ (0 : ℂ) := funext fun w ↦
      dite_eq_right (mt (coverSlice_mem_openAddSubgroup_iff O d w).mp hd)
    rw [heq]; exact contDiff_const

private lemma pullback_pointwise_bound {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁)
    {L : ConnectedCover sig₂ →L[ℝ] ConnectedCover sig₁}
    (hL : ∀ w, φ ⟨coverProj sig₂ w, coverProj_mem_openAddSubgroup O w⟩ = coverProj sig₁ (L w))
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ a : O, c * polyScale (a : ElementaryAbelianGroup sig₂) ≤ polyScale (φ a))
    (k j : ℕ) (h : ElementarySchwartzMap sig₁)
    (d : DiscreteFactor sig₂) (w : ConnectedCover sig₂) :
    (1 + ‖w.1‖ + ‖d.1‖) ^ k *
      ‖iteratedFDeriv ℝ j (fun u : ConnectedCover sig₂ ↦
        @dite ℂ (coverSlice sig₂ d u ∈ O) (Classical.propDecidable _)
          (fun ha ↦ h (φ ⟨coverSlice sig₂ d u, ha⟩)) (fun _ ↦ 0)) w‖ ≤
      ((max 1 c⁻¹) ^ k * (‖L‖ + 1) ^ j) * seminorm sig₁ k j h := by
  have hmax : (0 : ℝ) ≤ max 1 c⁻¹ := le_trans zero_le_one (le_max_left _ _)
  by_cases hd : ((0 : EuclideanSpace ℝ (Fin sig₂.realDim)),
      (0 : UnitAddTorus (Fin sig₂.torusDim)), d) ∈ O
  · obtain ⟨d₁, w₁, haff⟩ := pullback_coset_eq_affine O φ hL hd
    have hmem : ∀ u, coverSlice sig₂ d u ∈ O :=
      fun u ↦ (coverSlice_mem_openAddSubgroup_iff O d u).mpr hd
    have heq : (fun u : ConnectedCover sig₂ ↦
          @dite ℂ (coverSlice sig₂ d u ∈ O) (Classical.propDecidable _)
            (fun ha ↦ h (φ ⟨coverSlice sig₂ d u, ha⟩)) (fun _ ↦ 0)) =
        fun u ↦ h (coverSlice sig₁ d₁ (L u + w₁)) := funext fun u ↦ by
      rw [dite_eq_left (hmem u), haff u (hmem u)]
    rw [heq]
    have hderiv := norm_iteratedFDeriv_comp_affine_le (h.smooth d₁) L w₁ j w
    have hscale : ‖w.1‖ + ‖d.1‖ ≤ c⁻¹ * (‖(L w + w₁).1‖ + ‖d₁.1‖) := by
      have h1 := hlow ⟨coverSlice sig₂ d w, hmem w⟩
      rw [haff w (hmem w), polyScale_coverSlice, polyScale_coverSlice] at h1
      rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact h1
    have hwt : 1 + ‖w.1‖ + ‖d.1‖ ≤ max 1 c⁻¹ * (1 + ‖(L w + w₁).1‖ + ‖d₁.1‖) := by
      simpa [add_assoc] using one_add_le_max_mul (by positivity) hscale
    have hL_le : ‖L‖ ^ j ≤ (‖L‖ + 1) ^ j :=
      pow_le_pow_left₀ (norm_nonneg L) (le_add_of_nonneg_right zero_le_one) j
    calc (1 + ‖w.1‖ + ‖d.1‖) ^ k *
            ‖iteratedFDeriv ℝ j (fun u ↦ h (coverSlice sig₁ d₁ (L u + w₁))) w‖
        ≤ (max 1 c⁻¹ * (1 + ‖(L w + w₁).1‖ + ‖d₁.1‖)) ^ k *
            (‖iteratedFDeriv ℝ j (fun v ↦ h (coverSlice sig₁ d₁ v)) (L w + w₁)‖ * ‖L‖ ^ j) := by
          gcongr
      _ ≤ (max 1 c⁻¹ * (1 + ‖(L w + w₁).1‖ + ‖d₁.1‖)) ^ k *
            (‖iteratedFDeriv ℝ j (fun v ↦ h (coverSlice sig₁ d₁ v)) (L w + w₁)‖ *
              (‖L‖ + 1) ^ j) := by gcongr
      _ = ((max 1 c⁻¹) ^ k * (‖L‖ + 1) ^ j) *
            ((1 + ‖(L w + w₁).1‖ + ‖d₁.1‖) ^ k *
              ‖iteratedFDeriv ℝ j (fun v ↦ h (coverSlice sig₁ d₁ v)) (L w + w₁)‖) := by
          rw [mul_pow]; ring
      _ ≤ ((max 1 c⁻¹) ^ k * (‖L‖ + 1) ^ j) * seminorm sig₁ k j h :=
          mul_le_mul_of_nonneg_left (le_seminorm sig₁ k j h d₁ (L w + w₁)) (by positivity)
  · have heq : (fun u : ConnectedCover sig₂ ↦
          @dite ℂ (coverSlice sig₂ d u ∈ O) (Classical.propDecidable _)
            (fun ha ↦ h (φ ⟨coverSlice sig₂ d u, ha⟩)) (fun _ ↦ 0)) =
        fun _ ↦ (0 : ℂ) := funext fun u ↦
      dite_eq_right (mt (coverSlice_mem_openAddSubgroup_iff O d u).mp hd)
    rw [heq]
    have h0 : iteratedFDeriv ℝ j (fun _ : ConnectedCover sig₂ ↦ (0 : ℂ)) w = 0 := by simp
    rw [h0, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (apply_nonneg _ _)

private lemma pullback_decay {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁)
    (hopen : IsOpenMap φ) (hsurj : Function.Surjective φ)
    (hker : IsCompact ((φ : O →+ ElementaryAbelianGroup sig₁).ker : Set O))
    (h : ElementarySchwartzMap sig₁) (k j : ℕ) :
    ∃ C : ℝ, ∀ (d : DiscreteFactor sig₂) (w : ConnectedCover sig₂),
      (1 + ‖w.1‖ + ‖d.1‖) ^ k *
        ‖iteratedFDeriv ℝ j (fun u : ConnectedCover sig₂ ↦
          @dite ℂ (coverSlice sig₂ d u ∈ O) (Classical.propDecidable _)
            (fun ha ↦ h (φ ⟨coverSlice sig₂ d u, ha⟩)) (fun _ ↦ 0)) w‖ ≤ C := by
  obtain ⟨L, hL⟩ := exists_coverLift_of_openAddSubgroup O φ
  obtain ⟨c, _, hc, _, hbilip⟩ := exists_polyScale_bilipschitz O φ hopen hsurj hker
  exact ⟨((max 1 c⁻¹) ^ k * (‖L‖ + 1) ^ j) * seminorm sig₁ k j h,
    pullback_pointwise_bound O φ hL hc (fun a ↦ (hbilip a).1) k j h⟩

/-- Pullback and extension by zero along a proper open surjective continuous homomorphism
`φ : O →ₜ+ ElementaryAbelianGroup sig₁` from an open subgroup `O ≤ ElementaryAbelianGroup sig₂`,
mapping `h` to `a ↦ if ha : a ∈ O then h (φ ⟨a, ha⟩) else 0`. -/
def pullbackCLM {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁)
    (hopen : IsOpenMap φ) (hsurj : Function.Surjective φ)
    (hker : IsCompact ((φ : O →+ ElementaryAbelianGroup sig₁).ker : Set O)) :
    ElementarySchwartzMap sig₁ →L[ℂ] ElementarySchwartzMap sig₂ :=
  let F : ElementarySchwartzMap sig₁ →ₗ[ℂ] ElementarySchwartzMap sig₂ :=
    { toFun := fun h ↦
        { toFun := fun a ↦ @dite ℂ (a ∈ O) (Classical.propDecidable _)
            (fun ha ↦ h (φ ⟨a, ha⟩)) (fun _ ↦ 0)
          smooth' := fun d ↦ by exact pullback_smooth O φ h d
          decay' := fun k j ↦ by exact pullback_decay O φ hopen hsurj hker h k j }
      map_add' := fun f g ↦ by
        ext a
        change @dite ℂ (a ∈ O) (Classical.propDecidable _) _ _ =
          @dite ℂ (a ∈ O) (Classical.propDecidable _) _ _ +
            @dite ℂ (a ∈ O) (Classical.propDecidable _) _ _
        by_cases ha : a ∈ O <;> simp [ha]
      map_smul' := fun c f ↦ by
        ext a
        change @dite ℂ (a ∈ O) (Classical.propDecidable _) _ _ =
          c • @dite ℂ (a ∈ O) (Classical.propDecidable _) _ _
        by_cases ha : a ∈ O <;> simp [ha] }
  { toLinearMap := F
    cont := by
      obtain ⟨L, hL⟩ := exists_coverLift_of_openAddSubgroup O φ
      obtain ⟨c, _, hc, _, hbilip⟩ := exists_polyScale_bilipschitz O φ hopen hsurj hker
      have hmax : (0 : ℝ) ≤ max 1 c⁻¹ := le_trans zero_le_one (le_max_left _ _)
      refine WithSeminorms.continuous_of_isBounded (withSeminorms sig₁) (withSeminorms sig₂) F
        fun ⟨k, j⟩ ↦ ⟨{(k, j)}, ⟨(max 1 c⁻¹) ^ k * (‖L‖ + 1) ^ j, by positivity⟩, fun h ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, seminormFamily_apply]
          have hC_nn : 0 ≤ (max (1 : ℝ) c⁻¹) ^ k * (‖L‖ + 1) ^ j := by positivity
          exact seminorm_le_bound sig₂ k j _ (mul_nonneg hC_nn (apply_nonneg _ _))
            (pullback_pointwise_bound O φ hL hc (fun a ↦ (hbilip a).1) k j h)⟩ }

/-- Definitional pointwise formula for `pullbackCLM`. -/
theorem pullbackCLM_def {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁)
    (hopen : IsOpenMap φ) (hsurj : Function.Surjective φ)
    (hker : IsCompact ((φ : O →+ ElementaryAbelianGroup sig₁).ker : Set O))
    (h : ElementarySchwartzMap sig₁) (a : ElementaryAbelianGroup sig₂) :
    pullbackCLM O φ hopen hsurj hker h a =
      @dite ℂ (a ∈ O) (Classical.propDecidable _) (fun ha ↦ h (φ ⟨a, ha⟩)) (fun _ ↦ 0) := rfl

@[simp]
theorem pullbackCLM_apply_of_mem {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁)
    (hopen : IsOpenMap φ) (hsurj : Function.Surjective φ)
    (hker : IsCompact ((φ : O →+ ElementaryAbelianGroup sig₁).ker : Set O))
    (h : ElementarySchwartzMap sig₁) {a : ElementaryAbelianGroup sig₂} (ha : a ∈ O) :
    pullbackCLM O φ hopen hsurj hker h a = h (φ ⟨a, ha⟩) :=
  dite_eq_left ha

@[simp]
theorem pullbackCLM_apply_of_notMem {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁)
    (hopen : IsOpenMap φ) (hsurj : Function.Surjective φ)
    (hker : IsCompact ((φ : O →+ ElementaryAbelianGroup sig₁).ker : Set O))
    (h : ElementarySchwartzMap sig₁) {a : ElementaryAbelianGroup sig₂} (ha : a ∉ O) :
    pullbackCLM O φ hopen hsurj hker h a = 0 :=
  dite_eq_right ha

/-- Quantitative upper seminorm bound for `pullbackCLM`: for every `(k, j)` there exists
`C_up > 0` uniformly bounding `seminorm sig₂ k j (pullbackCLM O φ hopen hsurj hker h)` by
`C_up * seminorm sig₁ k j h`. -/
theorem exists_seminorm_pullbackCLM_le {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁)
    (hopen : IsOpenMap φ) (hsurj : Function.Surjective φ)
    (hker : IsCompact ((φ : O →+ ElementaryAbelianGroup sig₁).ker : Set O)) (k j : ℕ) :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ h : ElementarySchwartzMap sig₁,
      seminorm sig₂ k j (pullbackCLM O φ hopen hsurj hker h) ≤ C_up * seminorm sig₁ k j h := by
  obtain ⟨L, hL⟩ := exists_coverLift_of_openAddSubgroup O φ
  obtain ⟨c, _, hc, _, hbilip⟩ := exists_polyScale_bilipschitz O φ hopen hsurj hker
  have hmax_pos : 0 < max (1 : ℝ) c⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL_pos : 0 < ‖L‖ + 1 := by positivity
  refine ⟨(max 1 c⁻¹) ^ k * (‖L‖ + 1) ^ j, by positivity, fun h ↦
    seminorm_le_bound sig₂ k j _ (mul_nonneg (by positivity) (apply_nonneg _ _))
      (pullback_pointwise_bound O φ hL hc (fun a ↦ (hbilip a).1) k j h)⟩

/-- Quantitative lower seminorm bound for `pullbackCLM`: for every `(k, j)` there exists
`C_dn > 0` uniformly bounding `seminorm sig₁ k j h` by
`C_dn * seminorm sig₂ k j (pullbackCLM O φ hopen hsurj hker h)`. -/
theorem exists_le_seminorm_pullbackCLM {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁)
    (hopen : IsOpenMap φ) (hsurj : Function.Surjective φ)
    (hker : IsCompact ((φ : O →+ ElementaryAbelianGroup sig₁).ker : Set O)) (k j : ℕ) :
    ∃ C_dn : ℝ, 0 < C_dn ∧ ∀ h : ElementarySchwartzMap sig₁,
      seminorm sig₁ k j h ≤ C_dn * seminorm sig₂ k j (pullbackCLM O φ hopen hsurj hker h) := by
  obtain ⟨L, hL⟩ := exists_coverLift_of_openAddSubgroup O φ
  obtain ⟨R, hLR⟩ := exists_rightInverse_coverLift_of_isOpenMap O φ hopen L hL
  obtain ⟨_, C, _, hC, hbilip⟩ := exists_polyScale_bilipschitz O φ hopen hsurj hker
  have hmax_pos : 0 < max (1 : ℝ) C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_pos : 0 < ‖R‖ + 1 := by positivity
  refine ⟨(max 1 C) ^ k * (‖R‖ + 1) ^ j, by positivity, fun h ↦ ?_⟩
  refine seminorm_le_bound sig₁ k j h (mul_nonneg (by positivity) (apply_nonneg _ _)) fun d₁ w₁ ↦ ?_
  obtain ⟨a, ha⟩ := hsurj (coverSlice sig₁ d₁ w₁)
  let d₂ : DiscreteFactor sig₂ := (a : ElementaryAbelianGroup sig₂).2.2
  obtain ⟨y₂, hy₂⟩ := exists_coverSlice_eq sig₂ (a : ElementaryAbelianGroup sig₂)
  let w₂ : ConnectedCover sig₂ := ((a : ElementaryAbelianGroup sig₂).1, y₂)
  let F₂ : ConnectedCover sig₂ → ℂ := fun u ↦
    pullbackCLM O φ hopen hsurj hker h (coverSlice sig₂ d₂ u)
  have hF₁_eq : (fun v : ConnectedCover sig₁ ↦ h (coverSlice sig₁ d₁ v)) =
      fun v ↦ F₂ (R v + (w₂ - R w₁)) := funext fun v ↦ by
    have hshift : R v + (w₂ - R w₁) = w₂ + R (v - w₁) := by rw [map_sub]; abel
    rw [hshift]
    have hmem : coverSlice sig₂ d₂ (w₂ + R (v - w₁)) ∈ O := by
      rw [← coverSlice_add_coverProj, hy₂]
      exact O.add_mem a.2 (coverProj_mem_openAddSubgroup O (R (v - w₁)))
    have hsub : (⟨coverSlice sig₂ d₂ (w₂ + R (v - w₁)), hmem⟩ : O) =
        a + ⟨coverProj sig₂ (R (v - w₁)), coverProj_mem_openAddSubgroup O (R (v - w₁))⟩ :=
      Subtype.ext ((coverSlice_add_coverProj d₂ w₂ _).symm.trans (by rw [hy₂]; rfl))
    have hLRv : L (R (v - w₁)) = v - w₁ := by simpa using DFunLike.congr_fun hLR (v - w₁)
    dsimp only [F₂]
    rw [pullbackCLM_apply_of_mem O φ hopen hsurj hker h hmem, hsub, map_add, ha, hL, hLRv,
      coverSlice_add_coverProj, add_sub_cancel]
  have hderiv : ‖iteratedFDeriv ℝ j (fun v ↦ h (coverSlice sig₁ d₁ v)) w₁‖ ≤
      ‖iteratedFDeriv ℝ j F₂ w₂‖ * ‖R‖ ^ j := by
    rw [hF₁_eq]
    have h1 := norm_iteratedFDeriv_comp_affine_le
      ((pullbackCLM O φ hopen hsurj hker h).smooth d₂) R (w₂ - R w₁) j w₁
    rwa [add_sub_cancel] at h1
  have hscale : ‖w₁.1‖ + ‖d₁.1‖ ≤ C * (‖w₂.1‖ + ‖d₂.1‖) := by
    have h1 := (hbilip a).2
    rwa [ha, ← hy₂, polyScale_coverSlice, polyScale_coverSlice] at h1
  have hwt : 1 + ‖w₁.1‖ + ‖d₁.1‖ ≤ max 1 C * (1 + ‖w₂.1‖ + ‖d₂.1‖) := by
    simpa [add_assoc] using one_add_le_max_mul (by positivity) hscale
  have hR_le : ‖R‖ ^ j ≤ (‖R‖ + 1) ^ j :=
    pow_le_pow_left₀ (norm_nonneg R) (le_add_of_nonneg_right zero_le_one) j
  calc (1 + ‖w₁.1‖ + ‖d₁.1‖) ^ k *
          ‖iteratedFDeriv ℝ j (fun v ↦ h (coverSlice sig₁ d₁ v)) w₁‖
      ≤ (max 1 C * (1 + ‖w₂.1‖ + ‖d₂.1‖)) ^ k * (‖iteratedFDeriv ℝ j F₂ w₂‖ * ‖R‖ ^ j) := by
        gcongr
    _ ≤ (max 1 C * (1 + ‖w₂.1‖ + ‖d₂.1‖)) ^ k * (‖iteratedFDeriv ℝ j F₂ w₂‖ * (‖R‖ + 1) ^ j) := by
        gcongr
    _ = ((max 1 C) ^ k * (‖R‖ + 1) ^ j) *
          ((1 + ‖w₂.1‖ + ‖d₂.1‖) ^ k * ‖iteratedFDeriv ℝ j F₂ w₂‖) := by
        rw [mul_pow]; ring
    _ ≤ ((max 1 C) ^ k * (‖R‖ + 1) ^ j) *
          seminorm sig₂ k j (pullbackCLM O φ hopen hsurj hker h) :=
        mul_le_mul_of_nonneg_left
          (le_seminorm sig₂ k j (pullbackCLM O φ hopen hsurj hker h) d₂ w₂) (by positivity)

/-- `pullbackCLM` is a topological embedding
`ElementarySchwartzMap sig₁ ↪ ElementarySchwartzMap sig₂`. -/
theorem isEmbedding_pullbackCLM {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁)
    (hopen : IsOpenMap φ) (hsurj : Function.Surjective φ)
    (hker : IsCompact ((φ : O →+ ElementaryAbelianGroup sig₁).ker : Set O)) :
    Topology.IsEmbedding (pullbackCLM O φ hopen hsurj hker) := by
  let T := pullbackCLM O φ hopen hsurj hker
  refine ⟨Topology.isInducing_iff_nhds.mpr fun h₀ ↦ ?_, ?_⟩
  · refine le_antisymm T.continuous.continuousAt.tendsto.le_comap ?_
    change Tendsto id (Filter.comap T (𝓝 (T h₀))) (𝓝 h₀)
    rw [(withSeminorms sig₁).tendsto_nhds]
    intro ⟨k, j⟩ ε hε
    obtain ⟨C_dn, hC_dn, hlow⟩ := exists_le_seminorm_pullbackCLM O φ hopen hsurj hker k j
    have hnhds₂ : ∀ᶠ g in 𝓝 (T h₀), seminorm sig₂ k j (g - T h₀) < ε / C_dn :=
      ((withSeminorms sig₂).tendsto_nhds (id : ElementarySchwartzMap sig₂ → _) (T h₀)).mp
        tendsto_id (k, j) (ε / C_dn) (by positivity)
    filter_upwards [Filter.preimage_mem_comap hnhds₂] with h hh
    change seminorm sig₁ k j (h - h₀) < ε
    calc seminorm sig₁ k j (h - h₀)
        ≤ C_dn * seminorm sig₂ k j (T (h - h₀)) := hlow (h - h₀)
      _ = C_dn * seminorm sig₂ k j (T h - T h₀) := by rw [map_sub]
      _ < C_dn * (ε / C_dn) := mul_lt_mul_of_pos_left hh hC_dn
      _ = ε := mul_div_cancel₀ ε hC_dn.ne'
  · intro h₁ h₂ h12
    ext b
    obtain ⟨a, rfl⟩ := hsurj b
    change h₁ (φ a) = h₂ (φ a)
    have ha := DFunLike.congr_fun h12 (a : ElementaryAbelianGroup sig₂)
    simpa [T, a.2] using ha

/-- `pullbackCLM` intertwines translation by `φ a` with translation by `a` for every `a : O`. -/
theorem pullbackCLM_translateCLM {sig₁ sig₂ : ElementaryLieSignature}
    (O : OpenAddSubgroup (ElementaryAbelianGroup sig₂))
    (φ : O →ₜ+ ElementaryAbelianGroup sig₁)
    (hopen : IsOpenMap φ) (hsurj : Function.Surjective φ)
    (hker : IsCompact ((φ : O →+ ElementaryAbelianGroup sig₁).ker : Set O))
    (a : O) (h : ElementarySchwartzMap sig₁) :
    pullbackCLM O φ hopen hsurj hker (translateCLM (φ a) h) =
      translateCLM (a : ElementaryAbelianGroup sig₂) (pullbackCLM O φ hopen hsurj hker h) := by
  ext b
  change pullbackCLM O φ hopen hsurj hker (translateCLM (φ a) h) b =
    translateCLM (a : ElementaryAbelianGroup sig₂) (pullbackCLM O φ hopen hsurj hker h) b
  by_cases hb : b ∈ O
  · have hba : b - (a : ElementaryAbelianGroup sig₂) ∈ O := O.sub_mem hb a.2
    rw [pullbackCLM_apply_of_mem O φ hopen hsurj hker _ hb, translateCLM_apply, translateCLM_apply,
      pullbackCLM_apply_of_mem O φ hopen hsurj hker _ hba]
    have hsub : (⟨b - (a : ElementaryAbelianGroup sig₂), hba⟩ : O) = ⟨b, hb⟩ - a := rfl
    rw [hsub, map_sub φ]
  · have hba : b - (a : ElementaryAbelianGroup sig₂) ∉ O := fun hmem ↦
      hb (by simpa [sub_add_cancel] using O.add_mem hmem a.2)
    rw [pullbackCLM_apply_of_notMem O φ hopen hsurj hker _ hb, translateCLM_apply,
      pullbackCLM_apply_of_notMem O φ hopen hsurj hker _ hba]

private lemma topHom_props {sig₁ sig₂ : ElementaryLieSignature}
    (e : ElementaryAbelianGroup sig₂ ≃ₜ+ ElementaryAbelianGroup sig₁) :
    let φ : (⊤ : OpenAddSubgroup (ElementaryAbelianGroup sig₂)) →ₜ+ ElementaryAbelianGroup sig₁ :=
      { toFun := fun a ↦ e (a : ElementaryAbelianGroup sig₂)
        map_zero' := map_zero e
        map_add' := fun a b ↦ map_add e a.1 b.1
        continuous_toFun := e.continuous.comp continuous_subtype_val }
    IsOpenMap φ ∧ Function.Surjective φ ∧
      IsCompact ((φ : (⊤ : OpenAddSubgroup (ElementaryAbelianGroup sig₂)) →+
        ElementaryAbelianGroup sig₁).ker :
        Set (⊤ : OpenAddSubgroup (ElementaryAbelianGroup sig₂))) := by
  intro φ
  refine ⟨e.toHomeomorph.isOpenMap.comp
      (⊤ : OpenAddSubgroup (ElementaryAbelianGroup sig₂)).isOpen.isOpenMap_subtype_val,
    fun y ↦ ⟨⟨e.symm y, trivial⟩, e.apply_symm_apply y⟩, ?_⟩
  have hker_eq : ((φ : (⊤ : OpenAddSubgroup (ElementaryAbelianGroup sig₂)) →+
      ElementaryAbelianGroup sig₁).ker :
      Set (⊤ : OpenAddSubgroup (ElementaryAbelianGroup sig₂))) = {0} := by
    ext a
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, Set.mem_singleton_iff, Subtype.ext_iff,
      ZeroMemClass.coe_zero]
    exact ⟨fun h ↦ e.injective (h.trans (map_zero e).symm),
      fun h ↦ by change e a.1 = 0; rw [h, map_zero]⟩
  rw [hker_eq]
  exact isCompact_singleton

/-- Continuous `ℂ`-linear equivalence `ElementarySchwartzMap sig₁ ≃L[ℂ] ElementarySchwartzMap sig₂`
induced by composition with a topological group isomorphism
`e : ElementaryAbelianGroup sig₂ ≃ₜ+ ElementaryAbelianGroup sig₁`. -/
def compEquivCLE {sig₁ sig₂ : ElementaryLieSignature}
    (e : ElementaryAbelianGroup sig₂ ≃ₜ+ ElementaryAbelianGroup sig₁) :
    ElementarySchwartzMap sig₁ ≃L[ℂ] ElementarySchwartzMap sig₂ :=
  let φ₁ : (⊤ : OpenAddSubgroup (ElementaryAbelianGroup sig₂)) →ₜ+ ElementaryAbelianGroup sig₁ :=
    { toFun := fun a ↦ e (a : ElementaryAbelianGroup sig₂)
      map_zero' := map_zero e
      map_add' := fun a b ↦ map_add e a.1 b.1
      continuous_toFun := e.continuous.comp continuous_subtype_val }
  let φ₂ : (⊤ : OpenAddSubgroup (ElementaryAbelianGroup sig₁)) →ₜ+ ElementaryAbelianGroup sig₂ :=
    { toFun := fun b ↦ e.symm (b : ElementaryAbelianGroup sig₁)
      map_zero' := map_zero e.symm
      map_add' := fun a b ↦ map_add e.symm a.1 b.1
      continuous_toFun := e.symm.continuous.comp continuous_subtype_val }
  let T₁ := pullbackCLM (⊤ : OpenAddSubgroup (ElementaryAbelianGroup sig₂)) φ₁
    (by exact (topHom_props e).1) (by exact (topHom_props e).2.1) (by exact (topHom_props e).2.2)
  let T₂ := pullbackCLM (⊤ : OpenAddSubgroup (ElementaryAbelianGroup sig₁)) φ₂
    (by exact (topHom_props e.symm).1) (by exact (topHom_props e.symm).2.1)
    (by exact (topHom_props e.symm).2.2)
  ContinuousLinearEquiv.equivOfInverse T₁ T₂
    (fun h ↦ by
      ext b
      change T₂ (T₁ h) b = h b
      rw [pullbackCLM_apply_of_mem _ _ _ _ _ _ (trivial : b ∈ (⊤ : OpenAddSubgroup _))]
      change T₁ h (e.symm b) = h b
      rw [pullbackCLM_apply_of_mem _ _ _ _ _ _ (trivial : e.symm b ∈ (⊤ : OpenAddSubgroup _))]
      exact congrArg h (e.apply_symm_apply b))
    (fun f ↦ by
      ext a
      change T₁ (T₂ f) a = f a
      rw [pullbackCLM_apply_of_mem _ _ _ _ _ _ (trivial : a ∈ (⊤ : OpenAddSubgroup _))]
      change T₂ f (e a) = f a
      rw [pullbackCLM_apply_of_mem _ _ _ _ _ _ (trivial : e a ∈ (⊤ : OpenAddSubgroup _))]
      exact congrArg f (e.symm_apply_apply a))

@[simp, grind =]
theorem compEquivCLE_apply {sig₁ sig₂ : ElementaryLieSignature}
    (e : ElementaryAbelianGroup sig₂ ≃ₜ+ ElementaryAbelianGroup sig₁)
    (h : ElementarySchwartzMap sig₁) (a : ElementaryAbelianGroup sig₂) :
    compEquivCLE e h a = h (e a) := by
  dsimp only [compEquivCLE, ContinuousLinearEquiv.equivOfInverse_apply]
  exact pullbackCLM_apply_of_mem _ _ _ _ _ h (trivial : a ∈ (⊤ : OpenAddSubgroup _))

@[simp, grind =]
theorem compEquivCLE_symm_apply {sig₁ sig₂ : ElementaryLieSignature}
    (e : ElementaryAbelianGroup sig₂ ≃ₜ+ ElementaryAbelianGroup sig₁)
    (f : ElementarySchwartzMap sig₂) (b : ElementaryAbelianGroup sig₁) :
    (compEquivCLE e).symm f b = f (e.symm b) := by
  have h1 := congrArg (fun g : ElementarySchwartzMap sig₂ ↦ g (e.symm b))
    ((compEquivCLE e).apply_symm_apply f)
  rw [compEquivCLE_apply, e.apply_symm_apply] at h1
  exact h1

/-- `compEquivCLE e` intertwines translation by `e a` with translation by `a`. -/
theorem compEquivCLE_translateCLM {sig₁ sig₂ : ElementaryLieSignature}
    (e : ElementaryAbelianGroup sig₂ ≃ₜ+ ElementaryAbelianGroup sig₁)
    (a : ElementaryAbelianGroup sig₂) (h : ElementarySchwartzMap sig₁) :
    compEquivCLE e (translateCLM (e a) h) = translateCLM a (compEquivCLE e h) := by
  ext b
  change compEquivCLE e (translateCLM (e a) h) b = translateCLM a (compEquivCLE e h) b
  simp [map_sub]

end Pullback

end ElementarySchwartzMap

end SchwartzBruhat

end
