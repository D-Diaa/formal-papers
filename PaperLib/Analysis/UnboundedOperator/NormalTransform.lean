/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.BorelCalculus
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
public import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

import PaperLib.Analysis.UnboundedOperator.ClosedRange
import Mathlib.Analysis.PSeries
import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import PaperLib.Analysis.UnboundedOperator.SpectralCalculus
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-!
# Domain-Metric Characterization and Bounded Normal Transform

This module establishes the core property of `T† T`, the domain-and-metric characterization of
unbounded normality on Hilbert spaces over any `RCLike` field, and Rudin's bounded normal
transform `Z_N = N (1 + N† N)⁻¹/²` on complex Hilbert spaces.

## Main declarations

* `LinearPMap.adjointComp_eq_pcomp`, `LinearPMap.hasCore_adjointComp_domain`,
  `LinearPMap.hasCore_adjoint_pcomp_domain`: core property of `D(T† T)` for closed densely defined
  operators `T`.
* `LinearPMap.IsNormal.adjoint`, `LinearPMap.IsNormal.domain_adjoint_eq`,
  `LinearPMap.IsNormal.norm_adjoint_apply_eq`, `LinearPMap.isNormal_iff_domain_and_norm`,
  `LinearPMap.isNormal_iff_domain_and_pcomp`: domain-and-metric characterization of normality over
  general `RCLike` Hilbert spaces.
* `LinearPMap.IsNormal.resolventFactor`, `LinearPMap.IsNormal.sqrtResolventFactor`,
  `LinearPMap.IsNormal.boundedTransform`, `LinearPMap.IsNormal.isStarNormal_boundedTransform`,
  `LinearPMap.IsNormal.boundedTransform_star_mul_self_add_resolventFactor`,
  `LinearPMap.IsNormal.boundedTransform_spectralPVM_sphere_zero`: Rudin's bounded normal
  transform `Z_N = N (1 + N† N)⁻¹/²`, vanishing of its spectral projection on the unit circle,
  and an unbounded non-self-adjoint diagonal witness on `ℓ²(ℕ, ℂ)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal

/-! ### 2. Domain/Metric Characterization of Normality (`RCLike`) -/

namespace LinearPMap

section NormalCharacterization

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- `LinearPMap.adjointComp T` equals the maximal partial composition
`PaperLib.LinearPMap.pcomp T† T`. -/
theorem adjointComp_eq_pcomp {T : E →ₗ.[𝕜] F} :
    T.adjointComp = PaperLib.LinearPMap.pcomp T† T := by
  have hdom : T.adjointComp.domain = (PaperLib.LinearPMap.pcomp T† T).domain := by
    ext x
    rw [mem_adjointComp_domain, PaperLib.LinearPMap.mem_pcomp_domain]
  refine LinearPMap.ext hdom fun x hx1 hx2 ↦ ?_
  rw [adjointComp_apply, PaperLib.LinearPMap.pcomp_apply]

/-- **Core property of `T† ∘ T`** (Rudin, Theorem 13.32): for any closed densely defined operator
`T : E →ₗ.[𝕜] F` between Hilbert spaces, `(T.adjointComp).domain`
(`(PaperLib.LinearPMap.pcomp T† T).domain`) is a graph core for `T`
(`T.HasCore T.adjointComp.domain`). -/
theorem hasCore_adjointComp_domain {T : E →ₗ.[𝕜] F} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set E)) : T.HasCore T.adjointComp.domain := by
  set L := WithLp.prodContinuousLinearEquiv 2 𝕜 E F
  set G : Submodule 𝕜 (WithLp 2 (E × F)) :=
    T.graph.comap (L : WithLp 2 (E × F) →L[𝕜] E × F).toLinearMap
  set S : Submodule 𝕜 (WithLp 2 (E × F)) :=
    (T.domRestrict T.adjointComp.domain).graph.comap
      (L : WithLp 2 (E × F) →L[𝕜] E × F).toLinearMap
  have hSG : S ≤ G := by
    intro p hp
    exact le_graph_of_le domRestrict_le hp
  have hG_cl : _root_.IsClosed (G : Set (WithLp 2 (E × F))) := hcl.preimage L.continuous
  have hS_cl_G : S.topologicalClosure = G := by
    refine le_antisymm (Submodule.topologicalClosure_minimal _ hSG hG_cl) ?_
    intro p hpG
    have : CompleteSpace S.topologicalClosure :=
      (Submodule.isClosed_topologicalClosure S).completeSpace_coe
    set q : WithLp 2 (E × F) := p - S.topologicalClosure.starProjection p
    have hqG : q ∈ G := G.sub_mem hpG (Submodule.topologicalClosure_minimal _ hSG hG_cl
      (S.topologicalClosure.starProjection_apply_mem p))
    have hq_orth : q ∈ S.topologicalClosureᗮ :=
      S.topologicalClosure.sub_starProjection_mem_orthogonal p
    obtain ⟨u, hu1, hu2⟩ := T.mem_graph_iff.mp (show L q ∈ T.graph from hqG)
    have hperp : ∀ x : T.adjointComp.domain,
        ⟪(x : E) + T.adjointComp x, (u : E)⟫_𝕜 = 0 := fun x ↦ by
      have hxD : (x : E) ∈ (T.domRestrict T.adjointComp.domain).domain :=
        ⟨x.2, T.adjointComp_domain_le x.2⟩
      have hx_val : T.domRestrict T.adjointComp.domain ⟨x, hxD⟩ =
          T ⟨x, T.adjointComp_domain_le x.2⟩ := rfl
      have hs_mem : L.symm ((x : E), T ⟨x, T.adjointComp_domain_le x.2⟩) ∈ S := by
        change ((x : E), T ⟨x, T.adjointComp_domain_le x.2⟩) ∈
          (T.domRestrict T.adjointComp.domain).graph
        rw [mem_graph_iff]
        exact ⟨⟨x, hxD⟩, rfl, hx_val.symm⟩
      have horth := (Submodule.mem_orthogonal S.topologicalClosure q).mp hq_orth _
        (S.le_topologicalClosure hs_mem)
      rw [WithLp.prod_inner_apply] at horth
      simp only [L, WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.ofLp_toLp] at horth
      have hfst : (WithLp.ofLp q).1 = (u : E) := hu1.symm
      have hsnd : (WithLp.ofLp q).2 = T u := hu2.symm
      rw [hfst, hsnd] at horth
      rw [inner_add_left, inner_adjointComp hd x u.2]
      exact horth
    obtain ⟨x₀, hx₀⟩ := surjective_add_adjointComp T hcl hd (u : E)
    have hu0 : (u : E) = 0 := by
      have h0 := hperp x₀
      change ⟪(x₀ : E) + T.adjointComp x₀, (u : E)⟫_𝕜 = 0 at h0
      have hux : (x₀ : E) + T.adjointComp x₀ = (u : E) := hx₀
      rw [hux, inner_self_eq_zero] at h0
      exact h0
    have hu_sub : u = 0 := Subtype.ext hu0
    have hLq0 : L q = 0 := by
      ext
      · exact hu1.symm.trans hu0
      · exact hu2.symm.trans (by rw [hu_sub, map_zero]; rfl)
    have hq0 : q = 0 := L.injective (hLq0.trans L.map_zero.symm)
    have hp_mem : p = S.topologicalClosure.starProjection p := sub_eq_zero.mp hq0
    rw [hp_mem]
    exact S.topologicalClosure.starProjection_apply_mem p
  refine (hcl.hasCore_iff_graph_subset_closure T.adjointComp_domain_le).mpr ?_
  intro z hz
  have hzG : L.symm z ∈ (S.topologicalClosure : Set (WithLp 2 (E × F))) := by
    rw [hS_cl_G]
    change L (L.symm z) ∈ T.graph
    simpa using hz
  rw [Submodule.topologicalClosure_coe] at hzG
  have himg := image_closure_subset_closure_image L.continuous ⟨L.symm z, hzG, L.apply_symm_apply z⟩
  refine closure_mono ?_ himg
  rintro _ ⟨w, hw, rfl⟩
  exact hw

/-- Equivalent `pcomp` formulation of `hasCore_adjointComp_domain`. -/
theorem hasCore_adjoint_pcomp_domain {T : E →ₗ.[𝕜] F} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set E)) : T.HasCore (PaperLib.LinearPMap.pcomp T† T).domain := by
  rw [← adjointComp_eq_pcomp]
  exact hasCore_adjointComp_domain hcl hd

private lemma domain_le_adjoint_and_norm_eq_of_pcomp_eq {N : E →ₗ.[𝕜] E}
    (hcl : N.IsClosed) (hd : Dense (N.domain : Set E))
    (hcomm : PaperLib.LinearPMap.pcomp N† N = PaperLib.LinearPMap.pcomp N N†) :
    ∃ hle : N.domain ≤ N†.domain, ∀ x : N.domain, ‖N† ⟨(x : E), hle x.2⟩‖ = ‖N x‖ := by
  have hnorm_core : ∀ u : N.adjointComp.domain, ∃ hu : (u : E) ∈ N†.domain,
      ‖N† ⟨(u : E), hu⟩‖ = ‖N ⟨(u : E), N.adjointComp_domain_le u.2⟩‖ := by
    intro u
    have hu_pcomp : (u : E) ∈ (PaperLib.LinearPMap.pcomp N N†).domain := by
      rw [← hcomm, ← adjointComp_eq_pcomp]
      exact u.2
    obtain ⟨hu_adj, hNadj_dom⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hu_pcomp
    refine ⟨hu_adj, ?_⟩
    have hval := (LinearPMap.ext_iff.mp hcomm).2 (x := (u : E))
      (hf := by rw [← adjointComp_eq_pcomp]; exact u.2) (hg := hu_pcomp)
    have h1 : ⟪N ⟨(u : E), N.adjointComp_domain_le u.2⟩,
        N ⟨(u : E), N.adjointComp_domain_le u.2⟩⟫_𝕜 = ⟪N.adjointComp u, (u : E)⟫_𝕜 :=
      (inner_adjointComp hd u (N.adjointComp_domain_le u.2)).symm
    have h2 : ⟪N† ⟨(u : E), hu_adj⟩, N† ⟨(u : E), hu_adj⟩⟫_𝕜 =
        starRingEnd 𝕜 ⟪N ⟨N† ⟨(u : E), hu_adj⟩, hNadj_dom⟩, (u : E)⟫_𝕜 := by
      have hadj :=
        adjoint_isFormalAdjoint hd ⟨(u : E), hu_adj⟩ ⟨N† ⟨(u : E), hu_adj⟩, hNadj_dom⟩
      change ⟪N† ⟨(u : E), hu_adj⟩, N† ⟨(u : E), hu_adj⟩⟫_𝕜 =
        ⟪(u : E), N ⟨N† ⟨(u : E), hu_adj⟩, hNadj_dom⟩⟫_𝕜 at hadj
      rw [hadj, ← inner_conj_symm]
    have heq_inner : ⟪N† ⟨(u : E), hu_adj⟩, N† ⟨(u : E), hu_adj⟩⟫_𝕜 =
        starRingEnd 𝕜 ⟪N ⟨(u : E), N.adjointComp_domain_le u.2⟩,
          N ⟨(u : E), N.adjointComp_domain_le u.2⟩⟫_𝕜 := by
      rw [h1, h2, adjointComp_apply]
      have hp : (PaperLib.LinearPMap.pcomp N† N)
            ⟨(u : E), by rw [← adjointComp_eq_pcomp]; exact u.2⟩ =
          N† ⟨N ⟨(u : E), N.adjointComp_domain_le u.2⟩,
            (mem_adjointComp_domain.mp u.2).choose_spec⟩ :=
        PaperLib.LinearPMap.pcomp_apply_mk (N.adjointComp_domain_le u.2)
          (mem_adjointComp_domain.mp u.2).choose_spec
      have hq : (PaperLib.LinearPMap.pcomp N N†) ⟨(u : E), hu_pcomp⟩ =
          N ⟨N† ⟨(u : E), hu_adj⟩, hNadj_dom⟩ :=
        PaperLib.LinearPMap.pcomp_apply_mk hu_adj hNadj_dom
      rw [← hp, ← hq, hval]
    have hsq : ‖N† ⟨(u : E), hu_adj⟩‖ ^ 2 =
        ‖N ⟨(u : E), N.adjointComp_domain_le u.2⟩‖ ^ 2 := by
      have hre := congrArg RCLike.re heq_inner
      simpa only [inner_self_eq_norm_sq, RCLike.conj_re] using hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hcore := hasCore_adjointComp_domain hcl hd
  have hclos : (N.domRestrict N.adjointComp.domain).IsClosable :=
    hcl.isClosable.leIsClosable domRestrict_le
  have hgraph_cl : _root_.closure ((N.domRestrict N.adjointComp.domain).graph : Set (E × E)) =
      (N.graph : Set (E × E)) := by
    rw [← Submodule.topologicalClosure_coe, hclos.graph_closure_eq_closure_graph, hcore.closure_eq]
  have hall : ∀ x : N.domain, ∃ hx : (x : E) ∈ N†.domain, ‖N† ⟨(x : E), hx⟩‖ = ‖N x‖ := by
    intro x
    have hx_cl : ((x : E), N x) ∈
        _root_.closure ((N.domRestrict N.adjointComp.domain).graph : Set (E × E)) := by
      rw [hgraph_cl]
      exact N.mem_graph x
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hx_cl
    have hu_seq : ∀ n, ∃ u : N.adjointComp.domain,
        (seq n).1 = (u : E) ∧ (seq n).2 = N ⟨(u : E), N.adjointComp_domain_le u.2⟩ := by
      intro n
      obtain ⟨w, hw1, hw2⟩ := (N.domRestrict N.adjointComp.domain).mem_graph_iff.mp (hseq_mem n)
      exact ⟨⟨(w : E), w.2.1⟩, hw1.symm, hw2.symm⟩
    choose u hu1 hu2 using hu_seq
    have hu_lim : Tendsto (fun n ↦ (u n : E)) atTop (𝓝 (x : E)) := by
      have h1 := (continuous_fst.tendsto ((x : E), N x)).comp hseq_lim
      exact h1.congr fun n ↦ hu1 n
    have hNu_lim : Tendsto (fun n ↦ N ⟨(u n : E), N.adjointComp_domain_le (u n).2⟩)
        atTop (𝓝 (N x)) := by
      have h2 := (continuous_snd.tendsto ((x : E), N x)).comp hseq_lim
      exact h2.congr fun n ↦ hu2 n
    have hu_adj : ∀ n, (u n : E) ∈ N†.domain := fun n ↦ (hnorm_core (u n)).choose
    have hnorm_n : ∀ n, ‖N† ⟨(u n : E), hu_adj n⟩‖ =
        ‖N ⟨(u n : E), N.adjointComp_domain_le (u n).2⟩‖ :=
      fun n ↦ (hnorm_core (u n)).choose_spec
    have hcauchy : CauchySeq (fun n ↦ N† ⟨(u n : E), hu_adj n⟩) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hNu_lim.cauchySeq ε hε
      refine ⟨K, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hdiff_adj : N† ⟨(u m : E), hu_adj m⟩ - N† ⟨(u n : E), hu_adj n⟩ =
          N† ⟨((u m - u n : N.adjointComp.domain) : E), (hnorm_core (u m - u n)).choose⟩ := by
        rw [← map_sub]
        rfl
      have hdiff_N : N ⟨(u m : E), N.adjointComp_domain_le (u m).2⟩ -
          N ⟨(u n : E), N.adjointComp_domain_le (u n).2⟩ =
          N ⟨((u m - u n : N.adjointComp.domain) : E),
            N.adjointComp_domain_le (u m - u n).2⟩ := by
        rw [← map_sub]
        rfl
      rw [hdiff_adj, (hnorm_core (u m - u n)).choose_spec, ← hdiff_N, ← dist_eq_norm]
      exact hK m hm n hn
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    obtain ⟨hx_adj, hx_val⟩ := (adjoint_isClosed hd).mem_domain_of_tendsto hu_adj hu_lim hy
    refine ⟨hx_adj, ?_⟩
    have ht1 : Tendsto (fun n ↦ ‖N† ⟨(u n : E), hu_adj n⟩‖) atTop (𝓝 ‖N† ⟨(x : E), hx_adj⟩‖) := by
      rw [hx_val]
      exact hy.norm
    have ht2 : Tendsto (fun n ↦ ‖N ⟨(u n : E), N.adjointComp_domain_le (u n).2⟩‖)
        atTop (𝓝 ‖N x‖) := hNu_lim.norm
    simp_rw [hnorm_n] at ht1
    exact tendsto_nhds_unique ht1 ht2
  exact ⟨fun z hz ↦ (hall ⟨z, hz⟩).choose, fun x ↦ (hall x).choose_spec⟩

/-- **Adjoint of a normal unbounded operator is normal** (Rudin, Theorem 13.32). -/
theorem IsNormal.adjoint {N : E →ₗ.[𝕜] E} (hN : N.IsNormal) : N†.IsNormal := by
  rw [isNormal_def]
  refine ⟨adjoint_isClosed hN.dense_domain,
    LinearPMap.dense_adjoint_domain hN.isClosed.isClosable, ?_⟩
  rw [hN.isClosed.adjoint_adjoint hN.dense_domain]
  exact hN.adjoint_pcomp_eq.symm

/-- **Domain equality for unbounded normal operators** (Rudin, Theorem 13.32):
if `N` is normal, then `N†.domain = N.domain`. -/
theorem IsNormal.domain_adjoint_eq {N : E →ₗ.[𝕜] E} (hN : N.IsNormal) :
    N†.domain = N.domain := by
  have h1 := (domain_le_adjoint_and_norm_eq_of_pcomp_eq hN.isClosed hN.dense_domain
    hN.adjoint_pcomp_eq).1
  have h2 := (domain_le_adjoint_and_norm_eq_of_pcomp_eq hN.adjoint.isClosed
    hN.adjoint.dense_domain hN.adjoint.adjoint_pcomp_eq).1
  rw [hN.isClosed.adjoint_adjoint hN.dense_domain] at h2
  exact le_antisymm h2 h1

/-- **Metric identity for unbounded normal operators** (Rudin, Theorem 13.32):
if `N` is normal, then `‖N† x‖ = ‖N x‖` for every `x ∈ N.domain = N†.domain`. -/
theorem IsNormal.norm_adjoint_apply_eq {N : E →ₗ.[𝕜] E} (hN : N.IsNormal) (x : N.domain) :
    ‖N† ⟨(x : E), hN.domain_adjoint_eq.symm ▸ x.2⟩‖ = ‖N x‖ :=
  (domain_le_adjoint_and_norm_eq_of_pcomp_eq hN.isClosed hN.dense_domain
    hN.adjoint_pcomp_eq).2 x

private lemma inner_adjoint_apply_eq_of_norm_eq {N : E →ₗ.[𝕜] E}
    (hdom : N†.domain = N.domain)
    (hnorm : ∀ x : N.domain, ‖N† ⟨(x : E), hdom.symm ▸ x.2⟩‖ = ‖N x‖)
    (x y : N.domain) :
    ⟪N† ⟨(x : E), hdom.symm ▸ x.2⟩, N† ⟨(y : E), hdom.symm ▸ y.2⟩⟫_𝕜 = ⟪N x, N y⟫_𝕜 := by
  let S : N.domain →ₗ[𝕜] E :=
    N†.toFun.comp (Submodule.inclusion (le_of_eq hdom.symm))
  have hS_sq (u : N.domain) : ‖S u‖ ^ 2 = ‖N u‖ ^ 2 :=
    congrArg (· ^ 2) (hnorm u)
  have hre (u v : N.domain) : RCLike.re ⟪S u, S v⟫_𝕜 = RCLike.re ⟪N u, N v⟫_𝕜 := by
    have hadd := hS_sq (u + v)
    have hSadd : S (u + v) = S u + S v := S.map_add u v
    have hNadd : N (u + v) = N u + N v := N.map_add u v
    rw [hSadd, hNadd, @norm_add_sq 𝕜, @norm_add_sq 𝕜, hS_sq u, hS_sq v] at hadd
    linarith
  apply RCLike.ext
  · exact hre x y
  · obtain hI | hI_im := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
    · have him0 (z : 𝕜) : RCLike.im z = 0 := by
        have hre_z : ((RCLike.re z : ℝ) : 𝕜) = z := by
          have hz := RCLike.re_add_im z
          rw [hI, mul_zero, add_zero] at hz
          exact hz
        rw [← hre_z, RCLike.ofReal_im]
      rw [him0, him0]
    · have h1 := hre ((RCLike.I : 𝕜) • x) y
      have hS_smul : S ((RCLike.I : 𝕜) • x) = (RCLike.I : 𝕜) • S x := S.map_smul _ _
      have hN_smul : N ((RCLike.I : 𝕜) • x) = (RCLike.I : 𝕜) • N x := N.map_smul _ _
      rw [hS_smul, hN_smul, inner_smul_left, inner_smul_left] at h1
      simp only [RCLike.mul_re, RCLike.conj_re, RCLike.conj_im, RCLike.I_re, hI_im,
        zero_mul, neg_one_mul, zero_sub, neg_neg] at h1
      exact h1

/-- **Metric characterization of unbounded normal operators** (Rudin, Theorem 13.32):
`N` is normal if and only if `N` is closed, densely defined, `N†.domain = N.domain`, and
`‖N† x‖ = ‖N x‖` for all `x ∈ N.domain`. -/
theorem isNormal_iff_domain_and_norm (N : E →ₗ.[𝕜] E) :
    N.IsNormal ↔ N.IsClosed ∧ Dense (N.domain : Set E) ∧
      ∃ hdom : N†.domain = N.domain,
        ∀ x : N.domain, ‖N† ⟨(x : E), hdom.symm ▸ x.2⟩‖ = ‖N x‖ := by
  refine ⟨fun hN ↦ ⟨hN.isClosed, hN.dense_domain, hN.domain_adjoint_eq, hN.norm_adjoint_apply_eq⟩,
    ?_⟩
  rintro ⟨hcl, hd, hdom, hnorm⟩
  rw [isNormal_def]
  refine ⟨hcl, hd, ?_⟩
  have hinner := inner_adjoint_apply_eq_of_norm_eq hdom hnorm
  have hd_adj : Dense (N†.domain : Set E) := by rwa [hdom]
  have hdd : N†† = N := hcl.adjoint_adjoint hd
  have hsa1 : IsSelfAdjoint (PaperLib.LinearPMap.pcomp N† N) := by
    rw [← adjointComp_eq_pcomp]
    exact isSelfAdjoint_adjointComp N hcl hd
  have hsa2 : IsSelfAdjoint (PaperLib.LinearPMap.pcomp N N†) := by
    have heq : PaperLib.LinearPMap.pcomp N N† = (N†).adjointComp := by
      rw [adjointComp_eq_pcomp, hdd]
    rw [heq]
    exact isSelfAdjoint_adjointComp N† (adjoint_isClosed hd) hd_adj
  have hle : PaperLib.LinearPMap.pcomp N† N ≤ PaperLib.LinearPMap.pcomp N N† := by
    have hdom_le : (PaperLib.LinearPMap.pcomp N† N).domain ≤
        (PaperLib.LinearPMap.pcomp N N†).domain := by
      intro x hx
      obtain ⟨hxN, hNx_adj⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hx
      have hx_adj : x ∈ N†.domain := hdom.symm ▸ hxN
      have hpair : ∀ y : N†.domain,
          ⟪N† ⟨N ⟨x, hxN⟩, hNx_adj⟩, (y : E)⟫_𝕜 = ⟪N† ⟨x, hx_adj⟩, N† y⟫_𝕜 := by
        intro y
        have hyN : (y : E) ∈ N.domain := hdom ▸ y.2
        have hadj1 := adjoint_isFormalAdjoint hd ⟨N ⟨x, hxN⟩, hNx_adj⟩ ⟨(y : E), hyN⟩
        change ⟪N† ⟨N ⟨x, hxN⟩, hNx_adj⟩, (y : E)⟫_𝕜 = ⟪N ⟨x, hxN⟩, N ⟨(y : E), hyN⟩⟫_𝕜 at hadj1
        rw [hadj1]
        exact (hinner ⟨x, hxN⟩ ⟨(y : E), hyN⟩).symm
      have hmem_dd : N† ⟨x, hx_adj⟩ ∈ N††.domain :=
        mem_adjoint_domain_of_exists _ ⟨N† ⟨N ⟨x, hxN⟩, hNx_adj⟩, hpair⟩
      rw [hdd] at hmem_dd
      exact PaperLib.LinearPMap.mem_pcomp_domain.mpr ⟨hx_adj, hmem_dd⟩
    refine ⟨hdom_le, fun u v huv ↦ ?_⟩
    obtain ⟨huN, hNu_adj⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp u.2
    obtain ⟨hv_adj, hNv_dom⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp v.2
    rw [PaperLib.LinearPMap.pcomp_apply_mk huN hNu_adj,
      PaperLib.LinearPMap.pcomp_apply_mk hv_adj hNv_dom]
    have hpair : ∀ y : N†.domain,
        ⟪N† ⟨N ⟨(u : E), huN⟩, hNu_adj⟩, (y : E)⟫_𝕜 = ⟪N† ⟨(v : E), hv_adj⟩, N† y⟫_𝕜 := by
      intro y
      have hyN : (y : E) ∈ N.domain := hdom ▸ y.2
      have hsub_u_v : (⟨(u : E), hdom.symm ▸ huN⟩ : N†.domain) = ⟨(v : E), hv_adj⟩ :=
        Subtype.ext huv
      have hadj1 := adjoint_isFormalAdjoint hd ⟨N ⟨(u : E), huN⟩, hNu_adj⟩ ⟨(y : E), hyN⟩
      change ⟪N† ⟨N ⟨(u : E), huN⟩, hNu_adj⟩, (y : E)⟫_𝕜 =
        ⟪N ⟨(u : E), huN⟩, N ⟨(y : E), hyN⟩⟫_𝕜 at hadj1
      rw [hadj1, ← hsub_u_v]
      exact (hinner ⟨(u : E), huN⟩ ⟨(y : E), hyN⟩).symm
    have hv_dd_dom : N† ⟨(v : E), hv_adj⟩ ∈ N††.domain := hdd.symm ▸ hNv_dom
    have hval_dd : N†† ⟨N† ⟨(v : E), hv_adj⟩, hv_dd_dom⟩ =
        N† ⟨N ⟨(u : E), huN⟩, hNu_adj⟩ :=
      adjoint_apply_eq hd_adj _ hpair
    have hval_N : N ⟨N† ⟨(v : E), hv_adj⟩, hNv_dom⟩ =
        N†† ⟨N† ⟨(v : E), hv_adj⟩, hv_dd_dom⟩ :=
      ((LinearPMap.ext_iff.mp hdd).2 (x := N† ⟨(v : E), hv_adj⟩)
        (hf := hv_dd_dom) (hg := hNv_dom)).symm
    rw [hval_N, hval_dd]
  exact hsa1.eq_of_le hsa2 hle

/-- **Domain-and-composition characterization of unbounded normal operators**:
`N` is normal iff `N` is closed, densely defined, `N†.domain = N.domain`,
`(PaperLib.LinearPMap.pcomp N N†).domain = (PaperLib.LinearPMap.pcomp N† N).domain`, and
`PaperLib.LinearPMap.pcomp N N† = PaperLib.LinearPMap.pcomp N† N`. -/
theorem isNormal_iff_domain_and_pcomp (N : E →ₗ.[𝕜] E) :
    N.IsNormal ↔ N.IsClosed ∧ Dense (N.domain : Set E) ∧ N†.domain = N.domain ∧
      (PaperLib.LinearPMap.pcomp N N†).domain = (PaperLib.LinearPMap.pcomp N† N).domain ∧
      PaperLib.LinearPMap.pcomp N N† = PaperLib.LinearPMap.pcomp N† N :=
  ⟨fun hN ↦ ⟨hN.isClosed, hN.dense_domain, hN.domain_adjoint_eq,
      congrArg LinearPMap.domain hN.adjoint_pcomp_eq.symm, hN.adjoint_pcomp_eq.symm⟩,
   fun ⟨hcl, hd, _, _, hcomm⟩ ↦ by rw [isNormal_def]; exact ⟨hcl, hd, hcomm.symm⟩⟩

end NormalCharacterization

end LinearPMap

/-! ### 3. Rudin's Unbounded Normal Spectral Theorem (`ℂ`) -/

namespace LinearPMap

section NormalSpectralTheorem

open TauCeti (BoundedBorelFunction ProjValMeasure)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! #### 3.1 Rudin's Bounded Normal Transform `Z_N = N (1 + N† N)⁻¹/²` -/

/-- The bounded positive contraction `B_N = (1 + N† N)⁻¹ = -(N† N).resolvent (-1)`. -/
private def normalResOp {N : H →ₗ.[ℂ] H} (_ : N.IsNormal) : H →L[ℂ] H :=
  -(N.adjointComp.resolvent (-(1 : ℂ)))

private lemma adjointComp_isNonnegative {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    N.adjointComp.IsNonnegative :=
  (isNonnegative_iff _).mpr fun x ↦ by
    rw [← inner_re_symm]
    exact re_inner_adjointComp_nonneg hN.dense_domain x

private lemma neg_one_mem_resolventSet_adjointComp {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    -(1 : ℂ) ∈ N.adjointComp.resolventSet := by
  have hsa := isSelfAdjoint_adjointComp N hN.isClosed hN.dense_domain
  simpa using (adjointComp_isNonnegative hN).neg_ofReal_mem_resolventSet hsa zero_lt_one

private lemma normalResOp_mem_adjointComp_domain {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) (x : H) :
    normalResOp hN x ∈ N.adjointComp.domain := by
  rw [normalResOp, _root_.neg_apply]
  exact N.adjointComp.domain.neg_mem
    (resolvent_mem_domain (neg_one_mem_resolventSet_adjointComp hN) x)

private lemma normalResOp_mem_domain {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) (x : H) :
    normalResOp hN x ∈ N.domain :=
  N.adjointComp_domain_le (normalResOp_mem_adjointComp_domain hN x)

private lemma add_adjointComp_normalResOp {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) (x : H) :
    normalResOp hN x + N.adjointComp ⟨normalResOp hN x, normalResOp_mem_adjointComp_domain hN x⟩ =
      x := by
  have hz := neg_one_mem_resolventSet_adjointComp hN
  have hs := smul_sub_apply_resolvent hz x
  have hneg : (⟨normalResOp hN x, normalResOp_mem_adjointComp_domain hN x⟩ :
      N.adjointComp.domain) = -⟨N.adjointComp.resolvent (-(1 : ℂ)) x, resolvent_mem_domain hz x⟩ :=
    Subtype.ext rfl
  rw [hneg, map_neg]
  change -(N.adjointComp.resolvent (-(1 : ℂ)) x) +
      -(N.adjointComp ⟨N.adjointComp.resolvent (-(1 : ℂ)) x, resolvent_mem_domain hz x⟩) = x
  linear_combination (norm := module) hs

private lemma normalResOp_add_adjointComp {N : H →ₗ.[ℂ] H} (hN : N.IsNormal)
    (u : N.adjointComp.domain) :
    normalResOp hN ((u : H) + N.adjointComp u) = (u : H) := by
  have hz := neg_one_mem_resolventSet_adjointComp hN
  have hs := resolvent_smul_sub_apply hz u
  have harg : -(1 : ℂ) • (u : H) - N.adjointComp u = -((u : H) + N.adjointComp u) := by module
  rw [normalResOp, _root_.neg_apply, ← ContinuousLinearMap.map_neg, ← harg, hs]

private lemma normalResOp_nonneg {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    0 ≤ normalResOp hN := by
  have hsa := isSelfAdjoint_adjointComp N hN.isClosed hN.dense_domain
  simpa [normalResOp] using
    (adjointComp_isNonnegative hN).neg_resolvent_neg_ofReal_nonneg hsa zero_lt_one

private lemma normalResOp_isSelfAdjoint {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    IsSelfAdjoint (normalResOp hN) :=
  IsSelfAdjoint.of_nonneg (normalResOp_nonneg hN)

private lemma norm_normalResOp_le_one {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    ‖normalResOp hN‖ ≤ 1 := by
  have hsa := isSelfAdjoint_adjointComp N hN.isClosed hN.dense_domain
  rw [normalResOp, norm_neg]
  simpa using (adjointComp_isNonnegative hN).norm_resolvent_neg_ofReal_le hsa zero_lt_one

private lemma ker_normalResOp {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    LinearMap.ker (normalResOp hN : H →ₗ[ℂ] H) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h1 := add_adjointComp_normalResOp hN x
  have hx0 : normalResOp hN x = 0 := hx
  have hsub : (⟨normalResOp hN x, normalResOp_mem_adjointComp_domain hN x⟩ :
      N.adjointComp.domain) = 0 := Subtype.ext hx0
  rw [hsub, map_zero, hx0, add_zero] at h1
  exact h1.symm

private lemma range_normalResOp {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    LinearMap.range (normalResOp hN : H →ₗ[ℂ] H) = N.adjointComp.domain := by
  ext u
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ normalResOp_mem_adjointComp_domain hN x,
    fun hu ↦ ⟨u + N.adjointComp ⟨u, hu⟩, normalResOp_add_adjointComp hN ⟨u, hu⟩⟩⟩

private lemma normalResOp_adjoint_eq {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    normalResOp hN.adjoint = normalResOp hN := by
  have heq : (N†).adjointComp = N.adjointComp := by
    rw [adjointComp_eq_pcomp, adjointComp_eq_pcomp,
      hN.isClosed.adjoint_adjoint hN.dense_domain, hN.adjoint_pcomp_eq]
  simp only [normalResOp, heq]

/-- `normalResOp hN` intertwines `N`: for `x ∈ N.domain`, `B(N x) = N(B x)`. -/
private lemma intertwines_normalResOp {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    N.Intertwines N (normalResOp hN) := by
  refine ⟨fun x ↦ normalResOp_mem_domain hN (x : H), fun x ↦ ?_⟩
  set w : H := normalResOp hN (x : H)
  have hw_ac : w ∈ N.adjointComp.domain := normalResOp_mem_adjointComp_domain hN (x : H)
  have hw_eq : w + N.adjointComp ⟨w, hw_ac⟩ = (x : H) := add_adjointComp_normalResOp hN (x : H)
  have hNw_adj : N ⟨w, N.adjointComp_domain_le hw_ac⟩ ∈ N†.domain :=
    (mem_adjointComp_domain.mp hw_ac).choose_spec
  have hNadj_Nw : N† ⟨N ⟨w, N.adjointComp_domain_le hw_ac⟩, hNw_adj⟩ = (x : H) - w := by
    have h1 : N.adjointComp ⟨w, hw_ac⟩ = N† ⟨N ⟨w, N.adjointComp_domain_le hw_ac⟩, hNw_adj⟩ :=
      N.adjointComp_apply ⟨w, hw_ac⟩
    rw [← h1]
    exact eq_sub_of_add_eq' hw_eq
  have hsub_dom : (x : H) - w ∈ N.domain := N.domain.sub_mem x.2 (N.adjointComp_domain_le hw_ac)
  have hNw_pcomp : N ⟨w, N.adjointComp_domain_le hw_ac⟩ ∈ (PaperLib.LinearPMap.pcomp N N†).domain :=
    PaperLib.LinearPMap.mem_pcomp_domain.mpr ⟨hNw_adj, hNadj_Nw ▸ hsub_dom⟩
  have hNw_ac : N ⟨w, N.adjointComp_domain_le hw_ac⟩ ∈ N.adjointComp.domain := by
    rw [adjointComp_eq_pcomp, hN.adjoint_pcomp_eq]
    exact hNw_pcomp
  have hval : N.adjointComp ⟨N ⟨w, N.adjointComp_domain_le hw_ac⟩, hNw_ac⟩ =
      N x - N ⟨w, N.adjointComp_domain_le hw_ac⟩ := by
    have h1 : N.adjointComp ⟨N ⟨w, N.adjointComp_domain_le hw_ac⟩, hNw_ac⟩ =
        (PaperLib.LinearPMap.pcomp N N†) ⟨N ⟨w, N.adjointComp_domain_le hw_ac⟩, hNw_pcomp⟩ := by
      have heq_op : N.adjointComp = PaperLib.LinearPMap.pcomp N N† :=
        adjointComp_eq_pcomp.trans hN.adjoint_pcomp_eq
      exact (LinearPMap.ext_iff.mp heq_op).2 (x := N ⟨w, N.adjointComp_domain_le hw_ac⟩)
        (hf := hNw_ac) (hg := hNw_pcomp)
    rw [h1, PaperLib.LinearPMap.pcomp_apply_mk hNw_adj (hNadj_Nw ▸ hsub_dom)]
    have h2 : (⟨N† ⟨N ⟨w, N.adjointComp_domain_le hw_ac⟩, hNw_adj⟩, hNadj_Nw ▸ hsub_dom⟩ :
        N.domain) = x - ⟨w, N.adjointComp_domain_le hw_ac⟩ := Subtype.ext hNadj_Nw
    rw [h2, map_sub]
  have hsum : N ⟨w, N.adjointComp_domain_le hw_ac⟩ +
      N.adjointComp ⟨N ⟨w, N.adjointComp_domain_le hw_ac⟩, hNw_ac⟩ = N x := by
    rw [hval, add_sub_cancel]
  have hres := normalResOp_add_adjointComp hN ⟨N ⟨w, N.adjointComp_domain_le hw_ac⟩, hNw_ac⟩
  rw [hsum] at hres
  exact hres

private lemma norm_sq_normalResOp_add_norm_sq_apply {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) (x : H) :
    ‖normalResOp hN x‖ ^ 2 + ‖N ⟨normalResOp hN x, normalResOp_mem_domain hN x⟩‖ ^ 2 =
      RCLike.re ⟪normalResOp hN x, x⟫_ℂ := by
  set w : N.adjointComp.domain := ⟨normalResOp hN x, normalResOp_mem_adjointComp_domain hN x⟩
  have hx := add_adjointComp_normalResOp hN x
  have hinner : ⟪(w : H), x⟫_ℂ =
      ⟪(w : H), (w : H)⟫_ℂ +
        ⟪N ⟨(w : H), N.adjointComp_domain_le w.2⟩,
          N ⟨(w : H), N.adjointComp_domain_le w.2⟩⟫_ℂ := by
    conv_lhs => rw [← hx]
    rw [inner_add_right]
    congr 1
    have h1 : ⟪(w : H), N.adjointComp w⟫_ℂ =
        ⟪N ⟨(w : H), N.adjointComp_domain_le w.2⟩,
          N ⟨(w : H), N.adjointComp_domain_le w.2⟩⟫_ℂ := by
      have hadj := inner_adjointComp hN.dense_domain w (N.adjointComp_domain_le w.2)
      rw [← inner_conj_symm (w : H) (N.adjointComp w)]
      change starRingEnd ℂ ⟪N.adjointComp w, (w : H)⟫_ℂ = _
      rw [hadj]
      exact RCLike.conj_eq_iff_im.mpr (inner_self_im _)
    exact h1
  have hre := congrArg RCLike.re hinner
  simpa only [_root_.map_add RCLike.re, inner_self_eq_norm_sq] using hre.symm

/-- The bounded operator `C_N = N ∘ (1 + N† N)⁻¹ : H →L[ℂ] H`. -/
private def normalCompRes {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ N ⟨normalResOp hN x, normalResOp_mem_domain hN x⟩
      map_add' := fun x y ↦ by
        rw [← map_add]
        exact congrArg N (Subtype.ext ((normalResOp hN).map_add x y))
      map_smul' := fun c x ↦ by
        rw [← LinearPMap.map_smul]
        exact congrArg N (Subtype.ext ((normalResOp hN).map_smul c x)) }
    1 fun x ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hid := norm_sq_normalResOp_add_norm_sq_apply hN x
      have hcs : RCLike.re ⟪normalResOp hN x, x⟫_ℂ ≤ ‖normalResOp hN x‖ * ‖x‖ :=
        (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hB : ‖normalResOp hN x‖ ≤ ‖x‖ := by
        simpa using (normalResOp hN).le_of_opNorm_le (norm_normalResOp_le_one hN) x
      have hprod : ‖normalResOp hN x‖ * ‖x‖ ≤ ‖x‖ ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hB (norm_nonneg x)
      change ‖N ⟨normalResOp hN x, normalResOp_mem_domain hN x⟩‖ ^ 2 ≤ ‖x‖ ^ 2
      nlinarith [sq_nonneg ‖normalResOp hN x‖]

private lemma normalCompRes_apply {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) (x : H) :
    normalCompRes hN x = N ⟨normalResOp hN x, normalResOp_mem_domain hN x⟩ :=
  rfl

private lemma commute_normalResOp_normalCompRes {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    Commute (normalResOp hN) (normalCompRes hN) := by
  ext x
  simp only [mul_apply_eq_comp, normalCompRes_apply]
  exact (intertwines_normalResOp hN).apply_eq ⟨normalResOp hN x, normalResOp_mem_domain hN x⟩

private lemma adjoint_normalCompRes {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    (normalCompRes hN).adjoint = normalCompRes hN.adjoint := by
  have hd : Dense (N.domain : Set H) := hN.dense_domain
  have heq_dom : ∀ x ∈ (N.domain : Set H),
      (normalCompRes hN).adjoint x = normalCompRes hN.adjoint x := by
    intro x hx
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, normalCompRes_apply, normalCompRes_apply]
    have hx_adj : x ∈ N†.domain := hN.domain_adjoint_eq.symm ▸ hx
    have hinter := (intertwines_normalResOp hN.adjoint).apply_eq ⟨x, hx_adj⟩
    have hB_adj : normalResOp hN.adjoint = normalResOp hN := normalResOp_adjoint_eq hN
    have hdom_adj : normalResOp hN x ∈ N†.domain :=
      hN.domain_adjoint_eq.symm ▸ normalResOp_mem_domain hN x
    have hB_eq : normalResOp hN (N† ⟨x, hx_adj⟩) = N† ⟨normalResOp hN x, hdom_adj⟩ := by
      have h1 : normalResOp hN.adjoint (N† ⟨x, hx_adj⟩) =
          N† ⟨normalResOp hN.adjoint x, normalResOp_mem_domain hN.adjoint x⟩ := hinter
      have h2 : N† ⟨normalResOp hN.adjoint x, normalResOp_mem_domain hN.adjoint x⟩ =
          N† ⟨normalResOp hN x, hdom_adj⟩ :=
        congrArg N† (Subtype.ext (congrArg (fun T : H →L[ℂ] H ↦ T x) hB_adj))
      have h0 : normalResOp hN.adjoint (N† ⟨x, hx_adj⟩) =
          normalResOp hN (N† ⟨x, hx_adj⟩) :=
        congrArg (fun T : H →L[ℂ] H ↦ T (N† ⟨x, hx_adj⟩)) hB_adj
      exact h0.symm.trans (h1.trans h2)
    have hCadj_eq : N† ⟨normalResOp hN.adjoint x, normalResOp_mem_domain hN.adjoint x⟩ =
        N† ⟨normalResOp hN x, hdom_adj⟩ :=
      congrArg N† (Subtype.ext (congrArg (fun T : H →L[ℂ] H ↦ T x) hB_adj))
    rw [hCadj_eq, ← hB_eq]
    have hBs : IsSelfAdjoint (normalResOp hN) := normalResOp_isSelfAdjoint hN
    have hadj_B := ContinuousLinearMap.adjoint_inner_right (normalResOp hN) y (N† ⟨x, hx_adj⟩)
    have hBs_adj : (normalResOp hN).adjoint = normalResOp hN := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hBs.star_eq]
    rw [hBs_adj] at hadj_B
    have hpair := adjoint_isFormalAdjoint hd ⟨x, hx_adj⟩
      ⟨normalResOp hN y, normalResOp_mem_domain hN y⟩
    have hpair' : ⟪N† ⟨x, hx_adj⟩, normalResOp hN y⟫_ℂ =
        ⟪x, N ⟨normalResOp hN y, normalResOp_mem_domain hN y⟩⟫_ℂ := hpair
    rw [hadj_B, ← inner_conj_symm (normalResOp hN y) (N† ⟨x, hx_adj⟩),
      ← inner_conj_symm (N ⟨normalResOp hN y, normalResOp_mem_domain hN y⟩) x]
    exact congrArg (starRingEnd ℂ) hpair'.symm
  ext x
  exact hd.induction (fun z hz ↦ heq_dom z hz)
    (isClosed_eq (normalCompRes hN).adjoint.continuous (normalCompRes hN.adjoint).continuous) x

private lemma adjoint_mul_normalCompRes {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    (normalCompRes hN).adjoint * normalCompRes hN = normalResOp hN - normalResOp hN ^ 2 := by
  ext x
  rw [mul_apply_eq_comp, adjoint_normalCompRes hN, normalCompRes_apply]
  have hB_adj : normalResOp hN.adjoint = normalResOp hN := normalResOp_adjoint_eq hN
  set w : N.adjointComp.domain := ⟨normalResOp hN x, normalResOp_mem_adjointComp_domain hN x⟩
  have hNw_adj : N ⟨(w : H), N.adjointComp_domain_le w.2⟩ ∈ N†.domain :=
    (mem_adjointComp_domain.mp w.2).choose_spec
  have hNw_eq : normalCompRes hN x = N ⟨(w : H), N.adjointComp_domain_le w.2⟩ := rfl
  have hinter :=
    (intertwines_normalResOp hN.adjoint).apply_eq ⟨normalCompRes hN x, hNw_eq ▸ hNw_adj⟩
  have hdom_adj : normalResOp hN (normalCompRes hN x) ∈ N†.domain :=
    hN.domain_adjoint_eq.symm ▸ normalResOp_mem_domain hN (normalCompRes hN x)
  have hinter' : normalResOp hN (N† ⟨normalCompRes hN x, hNw_eq ▸ hNw_adj⟩) =
      N† ⟨normalResOp hN (normalCompRes hN x), hdom_adj⟩ := by
    have h1 : normalResOp hN.adjoint (N† ⟨normalCompRes hN x, hNw_eq ▸ hNw_adj⟩) =
        N† ⟨normalResOp hN.adjoint (normalCompRes hN x),
          normalResOp_mem_domain hN.adjoint (normalCompRes hN x)⟩ := hinter
    have h2 : N† ⟨normalResOp hN.adjoint (normalCompRes hN x),
          normalResOp_mem_domain hN.adjoint (normalCompRes hN x)⟩ =
        N† ⟨normalResOp hN (normalCompRes hN x), hdom_adj⟩ :=
      congrArg N† (Subtype.ext (congrArg (fun T : H →L[ℂ] H ↦ T (normalCompRes hN x)) hB_adj))
    have h0 : normalResOp hN.adjoint (N† ⟨normalCompRes hN x, hNw_eq ▸ hNw_adj⟩) =
        normalResOp hN (N† ⟨normalCompRes hN x, hNw_eq ▸ hNw_adj⟩) :=
      congrArg (fun T : H →L[ℂ] H ↦ T (N† ⟨normalCompRes hN x, hNw_eq ▸ hNw_adj⟩)) hB_adj
    exact h0.symm.trans (h1.trans h2)
  have hCadj_eq : N† ⟨normalResOp hN.adjoint (normalCompRes hN x),
      normalResOp_mem_domain hN.adjoint (normalCompRes hN x)⟩ =
      N† ⟨normalResOp hN (normalCompRes hN x), hdom_adj⟩ :=
    congrArg N† (Subtype.ext (congrArg (fun T : H →L[ℂ] H ↦ T (normalCompRes hN x)) hB_adj))
  rw [hCadj_eq, ← hinter']
  have hw_eq : N† ⟨normalCompRes hN x, hNw_eq ▸ hNw_adj⟩ = x - (w : H) := by
    have h1 := add_adjointComp_normalResOp hN x
    have h2 : N.adjointComp w = N† ⟨normalCompRes hN x, hNw_eq ▸ hNw_adj⟩ := by
      have ha := N.adjointComp_apply w
      refine ha.trans (congrArg N† (Subtype.ext ?_))
      exact hNw_eq.symm
    exact eq_sub_of_add_eq' (h2 ▸ h1)
  rw [hw_eq, ContinuousLinearMap.map_sub]
  simp only [_root_.sub_apply, sq, mul_apply_eq_comp]
  rfl

/-- The positive square root `G_N = CFC.sqrt B_N = (1 + N† N)⁻¹/² : H →L[ℂ] H`. -/
private def normalSqrtRes {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) : H →L[ℂ] H :=
  CFC.sqrt (normalResOp hN)

private lemma normalSqrtRes_nonneg {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    0 ≤ normalSqrtRes hN :=
  CFC.sqrt_nonneg _

private lemma normalSqrtRes_isSelfAdjoint {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    IsSelfAdjoint (normalSqrtRes hN) :=
  IsSelfAdjoint.of_nonneg (normalSqrtRes_nonneg hN)

private lemma normalSqrtRes_mul_self {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    normalSqrtRes hN * normalSqrtRes hN = normalResOp hN :=
  CFC.sqrt_mul_sqrt_self (normalResOp hN) (normalResOp_nonneg hN)

private lemma normalSqrtRes_adjoint_eq {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    normalSqrtRes hN.adjoint = normalSqrtRes hN := by
  simp only [normalSqrtRes, normalResOp_adjoint_eq hN]

private lemma ker_normalSqrtRes {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    LinearMap.ker (normalSqrtRes hN : H →ₗ[ℂ] H) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx0 : normalSqrtRes hN x = 0 := hx
  have hBx : normalResOp hN x = 0 := by
    have hmul := congrArg (fun T : H →L[ℂ] H ↦ T x) (normalSqrtRes_mul_self hN)
    change normalSqrtRes hN (normalSqrtRes hN x) = normalResOp hN x at hmul
    rw [hx0, ContinuousLinearMap.map_zero] at hmul
    exact hmul.symm
  exact (Submodule.eq_bot_iff _).mp (ker_normalResOp hN) x hBx

private lemma denseRange_normalSqrtRes {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    DenseRange (normalSqrtRes hN : H →ₗ[ℂ] H) := by
  have htop : (LinearMap.range (normalSqrtRes hN : H →ₗ[ℂ] H)).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro y hy
    have hker : y ∈ LinearMap.ker (normalSqrtRes hN : H →ₗ[ℂ] H) := by
      rw [LinearMap.mem_ker]
      refine ext_inner_left ℂ fun x ↦ ?_
      have h1 : ⟪normalSqrtRes hN x, y⟫_ℂ = ⟪x, normalSqrtRes hN y⟫_ℂ :=
        (normalSqrtRes_isSelfAdjoint hN).isSymmetric x y
      change ⟪x, normalSqrtRes hN y⟫_ℂ = ⟪x, (0 : H)⟫_ℂ
      rw [inner_zero_right, ← h1]
      exact (Submodule.mem_orthogonal _ y).mp hy _
        (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
    exact (Submodule.eq_bot_iff _).mp (ker_normalSqrtRes hN) y hker
  rw [DenseRange, dense_iff_closure_eq, ← Set.image_univ]
  have hcoe : ((LinearMap.range (normalSqrtRes hN : H →ₗ[ℂ] H)).topologicalClosure : Set H) =
      Set.univ := by rw [htop]; rfl
  simpa [Submodule.topologicalClosure_coe, LinearMap.coe_range] using hcoe

private lemma commute_normalSqrtRes_normalCompRes {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    Commute (normalSqrtRes hN) (normalCompRes hN) := by
  rw [normalSqrtRes, CFC.sqrt_eq_real_sqrt _ (normalResOp_nonneg hN)]
  exact (commute_normalResOp_normalCompRes hN).cfcₙ_real Real.sqrt

private lemma norm_sq_normalCompRes_add_norm_sq_normalResOp {N : H →ₗ.[ℂ] H} (hN : N.IsNormal)
    (z : H) :
    ‖normalCompRes hN z‖ ^ 2 + ‖normalResOp hN z‖ ^ 2 = ‖normalSqrtRes hN z‖ ^ 2 := by
  rw [normalCompRes_apply, add_comm, norm_sq_normalResOp_add_norm_sq_apply hN z]
  have hG := normalSqrtRes_mul_self hN
  have hGs := (normalSqrtRes_isSelfAdjoint hN).isSymmetric
  have h1 : ⟪normalResOp hN z, z⟫_ℂ = ⟪normalSqrtRes hN z, normalSqrtRes hN z⟫_ℂ := by
    have hmul := congrArg (fun T : H →L[ℂ] H ↦ T z) hG
    rw [mul_apply_eq_comp] at hmul
    rw [← hmul]
    exact hGs (normalSqrtRes hN z) z
  rw [h1, inner_self_eq_norm_sq]

/-- Rudin's bounded normal transform `Z_N = N (1 + N† N)⁻¹/² : H →L[ℂ] H`, defined by continuous
extension from the dense range of `G_N = (1 + N† N)⁻¹/²`. -/
private def normalBoundedTransform {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) : H →L[ℂ] H :=
  (normalCompRes hN : H →ₗ[ℂ] H).extendOfNorm (normalSqrtRes hN : H →ₗ[ℂ] H)

private lemma normalBoundedTransform_bound {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) (z : H) :
    ‖normalCompRes hN z‖ ≤ 1 * ‖normalSqrtRes hN z‖ := by
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  linarith [norm_sq_normalCompRes_add_norm_sq_normalResOp hN z, sq_nonneg ‖normalResOp hN z‖]

private lemma normalBoundedTransform_comp_sqrt {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) (z : H) :
    normalBoundedTransform hN (normalSqrtRes hN z) = normalCompRes hN z :=
  LinearMap.extendOfNorm_eq (denseRange_normalSqrtRes hN) ⟨1, normalBoundedTransform_bound hN⟩ z

private lemma norm_normalBoundedTransform_le_one {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    ‖normalBoundedTransform hN‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_normalSqrtRes hN) zero_le_one
    (normalBoundedTransform_bound hN)

private lemma normalSqrtRes_mem_domain_and_apply {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) (y : H) :
    ∃ hy : normalSqrtRes hN y ∈ N.domain,
      N ⟨normalSqrtRes hN y, hy⟩ = normalBoundedTransform hN y := by
  have hd : Dense (Set.range (normalSqrtRes hN)) := denseRange_normalSqrtRes hN
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp (by rw [hd.closure_eq]; trivial)
  choose z hz using hseq_mem
  have hz_lim : Tendsto (fun n ↦ normalSqrtRes hN (z n)) atTop (𝓝 y) := by
    simpa only [hz] using hseq_lim
  have hGG (u : H) : normalSqrtRes hN (normalSqrtRes hN u) = normalResOp hN u := by
    have hmul := congrArg (fun T : H →L[ℂ] H ↦ T u) (normalSqrtRes_mul_self hN)
    rw [mul_apply_eq_comp] at hmul
    exact hmul
  have hu_dom : ∀ n, normalSqrtRes hN (normalSqrtRes hN (z n)) ∈ N.domain := fun n ↦ by
    rw [hGG]; exact normalResOp_mem_domain hN (z n)
  have hu_lim : Tendsto (fun n ↦ normalSqrtRes hN (normalSqrtRes hN (z n))) atTop
      (𝓝 (normalSqrtRes hN y)) :=
    ((normalSqrtRes hN).continuous.tendsto y).comp hz_lim
  have hNu_lim : Tendsto (fun n ↦ N ⟨normalSqrtRes hN (normalSqrtRes hN (z n)), hu_dom n⟩) atTop
      (𝓝 (normalBoundedTransform hN y)) := by
    have heq : (fun n ↦ N ⟨normalSqrtRes hN (normalSqrtRes hN (z n)), hu_dom n⟩) =
        fun n ↦ normalBoundedTransform hN (normalSqrtRes hN (z n)) := by
      funext n
      rw [normalBoundedTransform_comp_sqrt hN (z n), normalCompRes_apply]
      congr 1; exact Subtype.ext (hGG (z n))
    rw [heq]
    exact ((normalBoundedTransform hN).continuous.tendsto y).comp hz_lim
  exact hN.isClosed.mem_domain_of_tendsto hu_dom hu_lim hNu_lim

private lemma commute_normalBoundedTransform_sqrt {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    Commute (normalBoundedTransform hN) (normalSqrtRes hN) := by
  have hd : DenseRange (normalSqrtRes hN : H →ₗ[ℂ] H) := denseRange_normalSqrtRes hN
  have heq_on : ∀ z : H,
      (normalBoundedTransform hN * normalSqrtRes hN) (normalSqrtRes hN z) =
        (normalSqrtRes hN * normalBoundedTransform hN) (normalSqrtRes hN z) := by
    intro z
    simp only [mul_apply_eq_comp]
    rw [normalBoundedTransform_comp_sqrt hN z]
    have hcomm := congrArg (fun T : H →L[ℂ] H ↦ T z) (commute_normalSqrtRes_normalCompRes hN).eq
    simp only [mul_apply_eq_comp] at hcomm
    have hc : normalSqrtRes hN (normalCompRes hN z) = normalCompRes hN (normalSqrtRes hN z) := hcomm
    rw [hc, normalBoundedTransform_comp_sqrt hN (normalSqrtRes hN z)]
  ext y
  exact hd.induction (fun _ ⟨z, hz⟩ ↦ hz ▸ heq_on z)
    (isClosed_eq ((normalBoundedTransform hN * normalSqrtRes hN).continuous)
      ((normalSqrtRes hN * normalBoundedTransform hN).continuous)) y

private lemma adjoint_normalBoundedTransform {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    (normalBoundedTransform hN).adjoint = normalBoundedTransform hN.adjoint := by
  have hd : DenseRange (normalSqrtRes hN : H →ₗ[ℂ] H) := denseRange_normalSqrtRes hN
  have heq_on : ∀ z : H,
      (normalBoundedTransform hN).adjoint (normalSqrtRes hN z) =
        normalBoundedTransform hN.adjoint (normalSqrtRes hN z) := by
    intro z
    refine ext_inner_left ℂ fun w ↦ ?_
    have hw : DenseRange (normalSqrtRes hN : H →ₗ[ℂ] H) := denseRange_normalSqrtRes hN
    refine hw.induction (fun _ ⟨u, hu⟩ ↦ ?_)
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) w
    subst hu
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪normalBoundedTransform hN (normalSqrtRes hN u), normalSqrtRes hN z⟫_ℂ =
      ⟪normalSqrtRes hN u, normalBoundedTransform hN.adjoint (normalSqrtRes hN z)⟫_ℂ
    rw [normalBoundedTransform_comp_sqrt hN u]
    have h1 : normalBoundedTransform hN.adjoint (normalSqrtRes hN z) =
        normalCompRes hN.adjoint z := by
      have hsq := normalSqrtRes_adjoint_eq hN
      rw [← hsq, normalBoundedTransform_comp_sqrt hN.adjoint z]
    rw [h1]
    have hcomm := congrArg (fun T : H →L[ℂ] H ↦ T z)
      (commute_normalSqrtRes_normalCompRes hN.adjoint).eq
    simp only [mul_apply_eq_comp, normalSqrtRes_adjoint_eq hN] at hcomm
    have hcomm' : normalSqrtRes hN (normalCompRes hN.adjoint z) =
        normalCompRes hN.adjoint (normalSqrtRes hN z) := hcomm
    have hadj_C := ContinuousLinearMap.adjoint_inner_right (normalCompRes hN)
      u (normalSqrtRes hN z)
    rw [adjoint_normalCompRes hN] at hadj_C
    rw [← hadj_C, ← hcomm']
    change ⟪u, (normalSqrtRes hN : H →ₗ[ℂ] H) (normalCompRes hN.adjoint z)⟫_ℂ =
      ⟪(normalSqrtRes hN : H →ₗ[ℂ] H) u, normalCompRes hN.adjoint z⟫_ℂ
    exact ((normalSqrtRes_isSelfAdjoint hN).isSymmetric u (normalCompRes hN.adjoint z)).symm
  ext y
  exact hd.induction (fun _ ⟨z, hz⟩ ↦ hz ▸ heq_on z)
    (isClosed_eq (normalBoundedTransform hN).adjoint.continuous
      (normalBoundedTransform hN.adjoint).continuous) y

private lemma adjoint_mul_normalBoundedTransform_add_res {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    (normalBoundedTransform hN).adjoint * normalBoundedTransform hN + normalResOp hN = 1 := by
  ext z
  have hker := ker_normalResOp hN
  suffices hB : normalResOp hN
      (((normalBoundedTransform hN).adjoint * normalBoundedTransform hN + normalResOp hN) z - z) =
      0 by
    exact sub_eq_zero.mp ((Submodule.eq_bot_iff _).mp hker _ hB)
  rw [ContinuousLinearMap.map_sub, _root_.add_apply, ContinuousLinearMap.map_add]
  have hGmul := normalSqrtRes_mul_self hN
  have hZ := commute_normalBoundedTransform_sqrt hN
  have hZa : Commute (normalBoundedTransform hN).adjoint (normalSqrtRes hN) := by
    rw [adjoint_normalBoundedTransform hN, ← normalSqrtRes_adjoint_eq hN]
    exact commute_normalBoundedTransform_sqrt hN.adjoint
  have h1 : normalResOp hN (((normalBoundedTransform hN).adjoint * normalBoundedTransform hN) z) =
      ((normalCompRes hN).adjoint * normalCompRes hN) z := by
    have hmul : (normalSqrtRes hN * normalSqrtRes hN) *
        ((normalBoundedTransform hN).adjoint * normalBoundedTransform hN) =
        (normalSqrtRes hN * (normalBoundedTransform hN).adjoint) *
          (normalBoundedTransform hN * normalSqrtRes hN) := by
      calc (normalSqrtRes hN * normalSqrtRes hN) *
            ((normalBoundedTransform hN).adjoint * normalBoundedTransform hN)
          = normalSqrtRes hN * (normalSqrtRes hN * (normalBoundedTransform hN).adjoint) *
              normalBoundedTransform hN := by simp only [mul_assoc]
        _ = normalSqrtRes hN * ((normalBoundedTransform hN).adjoint * normalSqrtRes hN) *
              normalBoundedTransform hN := by rw [hZa.symm.eq]
        _ = (normalSqrtRes hN * (normalBoundedTransform hN).adjoint) *
              (normalSqrtRes hN * normalBoundedTransform hN) := by simp only [mul_assoc]
        _ = (normalSqrtRes hN * (normalBoundedTransform hN).adjoint) *
              (normalBoundedTransform hN * normalSqrtRes hN) := by rw [hZ.symm.eq]
    have hZG : normalBoundedTransform hN * normalSqrtRes hN = normalCompRes hN := by
      ext u; exact normalBoundedTransform_comp_sqrt hN u
    have hGZa : normalSqrtRes hN * (normalBoundedTransform hN).adjoint =
        (normalCompRes hN).adjoint := by
      rw [hZa.symm.eq, adjoint_normalBoundedTransform hN, adjoint_normalCompRes hN,
        ← normalSqrtRes_adjoint_eq hN]
      ext u; exact normalBoundedTransform_comp_sqrt hN.adjoint u
    have hcongr := congrArg (fun T : H →L[ℂ] H ↦
      (T * ((normalBoundedTransform hN).adjoint * normalBoundedTransform hN)) z) hGmul
    have hcongr' : ((normalSqrtRes hN * normalSqrtRes hN) *
        ((normalBoundedTransform hN).adjoint * normalBoundedTransform hN)) z =
      normalResOp hN (((normalBoundedTransform hN).adjoint * normalBoundedTransform hN) z) :=
      hcongr
    rw [← hcongr', hmul, hZG, hGZa]
  rw [h1, adjoint_mul_normalCompRes hN]
  simp only [_root_.sub_apply, sq, mul_apply_eq_comp]
  abel

private lemma isStarNormal_normalBoundedTransform {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    IsStarNormal (normalBoundedTransform hN) := by
  refine ⟨?_⟩
  rw [Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint]
  have h1 := adjoint_mul_normalBoundedTransform_add_res hN
  have h2 := adjoint_mul_normalBoundedTransform_add_res hN.adjoint
  rw [adjoint_normalBoundedTransform hN.adjoint, normalResOp_adjoint_eq hN] at h2
  have heq : N†† = N := hN.isClosed.adjoint_adjoint hN.dense_domain
  have hNdd : N††.IsNormal := hN.adjoint.adjoint
  have hZ_dd : normalBoundedTransform hNdd = normalBoundedTransform hN := by
    have hd : DenseRange (normalSqrtRes hN : H →ₗ[ℂ] H) := denseRange_normalSqrtRes hN
    ext y
    refine hd.induction (fun _ hw ↦ ?_)
      (isClosed_eq (normalBoundedTransform hNdd).continuous
        (normalBoundedTransform hN).continuous) y
    obtain ⟨z, rfl⟩ := hw
    have hsq : normalSqrtRes hNdd = normalSqrtRes hN :=
      (normalSqrtRes_adjoint_eq hN.adjoint).trans (normalSqrtRes_adjoint_eq hN)
    have hsqz : normalSqrtRes hNdd z = normalSqrtRes hN z :=
      congrArg (fun T : H →L[ℂ] H ↦ T z) hsq
    have hl : normalBoundedTransform hNdd (normalSqrtRes hN z) =
        normalCompRes hNdd z := by
      rw [← hsqz]
      exact normalBoundedTransform_comp_sqrt hNdd z
    change normalBoundedTransform hNdd (normalSqrtRes hN z) =
      normalBoundedTransform hN (normalSqrtRes hN z)
    rw [hl, normalBoundedTransform_comp_sqrt hN z, normalCompRes_apply, normalCompRes_apply]
    have hdom1 := normalResOp_mem_domain hNdd z
    have hdom2 := normalResOp_mem_domain hN z
    have hres_eq : normalResOp hNdd z = normalResOp hN z :=
      congrArg (fun T : H →L[ℂ] H ↦ T z)
        ((normalResOp_adjoint_eq hN.adjoint).trans (normalResOp_adjoint_eq hN))
    have h_ext := (LinearPMap.ext_iff.mp heq).2 (x := normalResOp hN z)
      (hf := hres_eq ▸ hdom1) (hg := hdom2)
    have h_sub : N†† ⟨normalResOp hNdd z, hdom1⟩ =
        N†† ⟨normalResOp hN z, hres_eq ▸ hdom1⟩ :=
      congrArg N†† (Subtype.ext hres_eq)
    exact h_sub.trans h_ext
  rw [hZ_dd, ← adjoint_normalBoundedTransform hN] at h2
  exact (eq_sub_of_add_eq h1).trans (eq_sub_of_add_eq h2).symm

private lemma normalBoundedTransform_spectralPVM_sphere_zero {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    have := isStarNormal_normalBoundedTransform hN
    (normalBoundedTransform hN).spectralPVM.proj
      {w : _root_.spectrum ℂ (normalBoundedTransform hN) | ‖(w : ℂ)‖ = 1}
      (isClosed_eq continuous_subtype_val.norm continuous_const).measurableSet = 0 := by
  let Z := normalBoundedTransform hN
  have : IsStarNormal Z := isStarNormal_normalBoundedTransform hN
  set S₁ : Set (_root_.spectrum ℂ Z) := {w | ‖(w : ℂ)‖ = 1}
  have hS₁ : MeasurableSet S₁ :=
    (isClosed_eq continuous_subtype_val.norm continuous_const).measurableSet
  ext η
  simp only [_root_.zero_apply]
  set ξ : H := Z.spectralPVM.proj S₁ hS₁ η
  have hPξ : Z.spectralPVM.proj S₁ hS₁ ξ = ξ := Z.spectralPVM.proj_apply_proj S₁ hS₁ η
  let idSym : BoundedBorelFunction (_root_.spectrum ℂ Z) :=
    BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (_root_.spectrum ℂ Z))
  have hZξ : Z ξ = Z.borelCalculus (idSym * BoundedBorelFunction.indicator S₁ hS₁ 1) η := by
    rw [map_mul, Z.borelCalculus_restrict_id, Z.borelCalculus_indicator hS₁, mul_apply_eq_comp]
  have hnorm_Zξ : ‖Z ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [hZξ, Z.norm_sq_borelCalculus_apply, ← Z.spectralPVM_diag η,
      Z.spectralPVM.norm_sq_proj_apply S₁ hS₁ η]
    have hcongr : (fun w : _root_.spectrum ℂ Z ↦
          ‖(idSym * BoundedBorelFunction.indicator S₁ hS₁ 1) w‖ ^ 2) =
        S₁.indicator fun _ ↦ (1 : ℝ) := by
      funext w
      by_cases hw : w ∈ S₁
      · have hn : ‖(w : ℂ)‖ = 1 := hw
        simp [idSym, hw, hn]
      · simp [idSym, hw]
    rw [hcongr, integral_indicator_const _ hS₁, smul_eq_mul, mul_one, measureReal_def]
  have hBξ_inner : ⟪ξ, normalResOp hN ξ⟫_ℂ = 0 := by
    have hid := congrArg (fun T : H →L[ℂ] H ↦ ⟪ξ, T ξ⟫_ℂ)
      (adjoint_mul_normalBoundedTransform_add_res hN)
    rw [_root_.add_apply, one_apply_eq_self,
      mul_apply_eq_comp, inner_add_right, ContinuousLinearMap.adjoint_inner_right] at hid
    have hZ_inner : ⟪Z ξ, Z ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
      have h1 : ⟪Z ξ, Z ξ⟫_ℂ = ((‖Z ξ‖ ^ 2 : ℝ) : ℂ) := by
        simp [Complex.ofReal_pow]
      have h2 : ⟪ξ, ξ⟫_ℂ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
        simp [Complex.ofReal_pow]
      rw [h1, h2, Complex.ofReal_inj]
      exact hnorm_Zξ
    have hid' : ⟪Z ξ, Z ξ⟫_ℂ + ⟪ξ, normalResOp hN ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := hid
    linear_combination hid' - hZ_inner
  have hGξ : normalSqrtRes hN ξ = 0 := by
    have hG := normalSqrtRes_mul_self hN
    have hGs := (normalSqrtRes_isSelfAdjoint hN).isSymmetric
    have hsq : ⟪(normalSqrtRes hN : H →ₗ[ℂ] H) ξ, normalSqrtRes hN ξ⟫_ℂ = 0 := by
      have hmul : (normalSqrtRes hN : H →ₗ[ℂ] H) (normalSqrtRes hN ξ) = normalResOp hN ξ :=
        congrArg (fun T : H →L[ℂ] H ↦ T ξ) hG
      rw [hGs ξ (normalSqrtRes hN ξ), hmul, hBξ_inner]
    exact inner_self_eq_zero.mp hsq
  exact (Submodule.eq_bot_iff _).mp (ker_normalSqrtRes hN) ξ hGξ


/-- **Rudin's bounded normal transform** `Z_N = N (1 + N† N)⁻¹/² : H →L[ℂ] H` of an unbounded
normal operator `N` on a complex Hilbert space `H` (Rudin, Theorem 13.24). -/
def IsNormal.boundedTransform {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) : H →L[ℂ] H :=
  normalBoundedTransform hN

/-- The bounded positive contraction `B_N = (1 + N† N)⁻¹ : H →L[ℂ] H` associated to an unbounded
normal operator `N`. -/
def IsNormal.resolventFactor {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) : H →L[ℂ] H :=
  normalResOp hN

/-- The positive square root `G_N = (1 + N† N)⁻¹/² : H →L[ℂ] H` associated to an unbounded
normal operator `N`. -/
def IsNormal.sqrtResolventFactor {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) : H →L[ℂ] H :=
  normalSqrtRes hN

theorem IsNormal.resolventFactor_nonneg {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    0 ≤ hN.resolventFactor :=
  normalResOp_nonneg hN

theorem IsNormal.resolventFactor_isSelfAdjoint {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    IsSelfAdjoint hN.resolventFactor :=
  normalResOp_isSelfAdjoint hN

theorem IsNormal.ker_resolventFactor {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    LinearMap.ker (hN.resolventFactor : H →ₗ[ℂ] H) = ⊥ :=
  ker_normalResOp hN

theorem IsNormal.range_resolventFactor {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    LinearMap.range (hN.resolventFactor : H →ₗ[ℂ] H) = N.adjointComp.domain :=
  range_normalResOp hN

theorem IsNormal.resolventFactor_add_adjointComp {N : H →ₗ.[ℂ] H} (hN : N.IsNormal)
    (u : N.adjointComp.domain) :
    hN.resolventFactor ((u : H) + N.adjointComp u) = (u : H) :=
  normalResOp_add_adjointComp hN u

theorem IsNormal.sqrtResolventFactor_nonneg {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    0 ≤ hN.sqrtResolventFactor :=
  normalSqrtRes_nonneg hN

theorem IsNormal.sqrtResolventFactor_isSelfAdjoint {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    IsSelfAdjoint hN.sqrtResolventFactor :=
  normalSqrtRes_isSelfAdjoint hN

@[simp]
theorem IsNormal.sqrtResolventFactor_mul_self {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    hN.sqrtResolventFactor * hN.sqrtResolventFactor = hN.resolventFactor :=
  normalSqrtRes_mul_self hN

theorem IsNormal.sqrtResolventFactor_mem_domain {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) (y : H) :
    hN.sqrtResolventFactor y ∈ N.domain :=
  (normalSqrtRes_mem_domain_and_apply hN y).1

@[simp]
theorem IsNormal.boundedTransform_apply {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) (y : H) :
    hN.boundedTransform y = N ⟨hN.sqrtResolventFactor y, hN.sqrtResolventFactor_mem_domain y⟩ :=
  (normalSqrtRes_mem_domain_and_apply hN y).2.symm

theorem IsNormal.commute_boundedTransform_sqrtResolventFactor {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    Commute hN.boundedTransform hN.sqrtResolventFactor :=
  commute_normalBoundedTransform_sqrt hN

theorem IsNormal.isStarNormal_boundedTransform {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    IsStarNormal hN.boundedTransform :=
  isStarNormal_normalBoundedTransform hN

theorem IsNormal.norm_boundedTransform_le_one {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    ‖hN.boundedTransform‖ ≤ 1 :=
  norm_normalBoundedTransform_le_one hN

@[simp]
theorem IsNormal.boundedTransform_star_mul_self_add_resolventFactor
    {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    star hN.boundedTransform * hN.boundedTransform + hN.resolventFactor = 1 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact adjoint_mul_normalBoundedTransform_add_res hN

theorem IsNormal.boundedTransform_spectralPVM_sphere_zero {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    have := hN.isStarNormal_boundedTransform
    hN.boundedTransform.spectralPVM.proj
      {w : _root_.spectrum ℂ hN.boundedTransform | ‖(w : ℂ)‖ = 1}
      (isClosed_eq continuous_subtype_val.norm continuous_const).measurableSet = 0 :=
  normalBoundedTransform_spectralPVM_sphere_zero hN

end NormalSpectralTheorem

end LinearPMap

/-! ### 4. Unbounded Non-Self-Adjoint Normal Diagonal Witness on `ℓ²(ℕ, ℂ)` -/

namespace MeasureTheory

/-- **Diagonal operators on `ℓ²` are normal**: for any `Λ : ι → ℂ`, the maximal diagonal
operator `lpDiagonalOp Λ : lp (fun _ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ ↦ ℂ) 2` is normal (`IsNormal`). -/
theorem isNormal_lpDiagonalOp {ι : Type*} (Λ : ι → ℂ) :
    (lpDiagonalOp Λ).IsNormal := by
  have hdom : (lpDiagonalOp Λ)†.domain = (lpDiagonalOp Λ).domain := by
    rw [lpDiagonalOp_adjoint, lpDiagonalOp_domain, lpDiagonalOp_domain]
    ext f
    simp only [mem_lpDiagonalOpDomain_iff_summable, Function.comp_apply, norm_star]
  refine (LinearPMap.isNormal_iff_domain_and_norm (lpDiagonalOp Λ)).mpr
    ⟨lpDiagonalOp_isClosed Λ, lpDiagonalOp_denseDomain Λ, hdom, fun f ↦ ?_⟩
  have hval : (lpDiagonalOp Λ)† ⟨(f : lp (fun _ : ι ↦ ℂ) 2), hdom.symm ▸ f.2⟩ =
      lpDiagonalOp (star ∘ Λ) ⟨(f : lp (fun _ : ι ↦ ℂ) 2), by
        simpa only [← lpDiagonalOp_adjoint Λ] using hdom.symm ▸ f.2⟩ := by
    have heq := lpDiagonalOp_adjoint Λ
    exact (LinearPMap.ext_iff.mp heq).2 (x := (f : lp (fun _ : ι ↦ ℂ) 2))
      (hf := hdom.symm ▸ f.2) (hg := by simpa only [← heq] using hdom.symm ▸ f.2)
  rw [hval]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hnorm_sq (x : lp (fun _ : ι ↦ ℂ) 2) : ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
    have hre : (‖x‖ ^ 2 : ℂ) = ⟪x, x⟫_ℂ := (inner_self_eq_norm_sq_to_K x).symm
    rw [lp.inner_eq_tsum] at hre
    have hterm : (∑' i : ι, ⟪x i, x i⟫_ℂ) = ∑' i : ι, ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
      refine tsum_congr fun i ↦ by
        simp [Complex.ofReal_pow]
    rw [hterm, ← Complex.ofReal_tsum] at hre
    exact_mod_cast hre
  rw [hnorm_sq, hnorm_sq]
  refine tsum_congr fun i ↦ ?_
  simp only [lpDiagonalOp_apply, Function.comp_apply, norm_mul, norm_star]

end MeasureTheory

namespace LinearPMap

/-- **Non-vacuity witness for unbounded normal spectral theory**: on the infinite-dimensional
complex Hilbert space `ℓ²(ℕ, ℂ)`, there exists a closed densely defined normal operator `N`
whose domain is strictly smaller than the whole space (`N.domain ≠ ⊤`) and which is not
self-adjoint (`¬ IsSelfAdjoint N`). -/
theorem exists_unbounded_isNormal_not_isSelfAdjoint_lp2 :
    Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ∃ N : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        N.IsNormal ∧ N.domain ≠ ⊤ ∧ ¬ IsSelfAdjoint N := by
  let Λ : ℕ → ℂ := fun n ↦ ((n : ℝ) : ℂ) * (1 + Complex.I)
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := by
    refine ⟨⟨⟨fun n ↦ if n = 0 then (1 : ℂ) else 0, ?_⟩, 0, ?_⟩⟩
    · refine memℓp_gen (p := 2) ?_
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      simp [Finset.mem_singleton.not.mp hn]
    · intro h
      have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h
      simp at h0
  refine ⟨hnt, MeasureTheory.lpDiagonalOp Λ, MeasureTheory.isNormal_lpDiagonalOp Λ, ?_, ?_⟩
  · intro htop
    let f : lp (fun _ : ℕ ↦ ℂ) 2 :=
      ⟨fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ), by
        refine memℓp_gen (p := 2) ?_
        have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2) := by
          have h0 := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num : (1 : ℝ) < 2)
          have h1 := (summable_nat_add_iff 1).mpr h0
          refine h1.congr fun n ↦ ?_
          push_cast
          rw [Real.rpow_two, inv_pow]
        refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        have hpos : 0 < (n : ℝ) + 1 := by positivity
        rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          ENNReal.toReal_ofNat, Real.rpow_two]⟩
    have hf_dom : f ∈ (MeasureTheory.lpDiagonalOp Λ).domain := htop ▸ Submodule.mem_top
    rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
      at hf_dom
    have hlim := hf_dom.tendsto_cofinite_zero
    have hlim_atTop : Tendsto (fun n : ℕ ↦ ‖Λ n‖ ^ 2 * ‖f n‖ ^ 2) atTop (𝓝 0) := by
      rw [← Nat.cofinite_eq_atTop]; exact hlim
    have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖Λ n‖ ^ 2 * ‖f n‖ ^ 2) atTop (𝓝 2) := by
      have heq : (fun n : ℕ ↦ ‖Λ n‖ ^ 2 * ‖f n‖ ^ 2) =
          fun n : ℕ ↦ 2 * ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
        funext n
        have hpos : 0 < (n : ℝ) + 1 := by positivity
        have h1I : ‖1 + Complex.I‖ ^ 2 = 2 := by
          rw [Complex.sq_norm, Complex.normSq_add]
          simp [Complex.normSq_one, Complex.normSq_I]
          norm_num
        have hfn : ‖f n‖ = ((n : ℝ) + 1)⁻¹ := by
          dsimp [f]
          rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
        simp only [Λ, norm_mul, mul_pow, Complex.norm_real, Real.norm_natCast, h1I, hfn]
        ring
      rw [heq]
      have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa [sub_zero] using h0.congr (fun n ↦ by
          have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpos]; ring)
      simpa using (tendsto_const_nhds.mul (hrat.pow 2))
    have h02 : (0 : ℝ) = 2 := tendsto_nhds_unique hlim_atTop hnorm_lim
    norm_num at h02
  · intro hsa
    have h1 : (Λ 1).im = 0 := (MeasureTheory.isSelfAdjoint_lpDiagonalOp_iff Λ).mp hsa 1
    simp [Λ] at h1

end LinearPMap


