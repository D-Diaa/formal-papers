module

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Clarke Chain Rule for Bounded Linear Maps and Proximal Selection

Hilbert-space Clarke generalized gradient chain rules under bounded linear maps, proximal minimizer
selection inclusions in the Clarke subdifferential resolvent, and non-surjective strict-inclusion
witnesses:

1. **Clarke chain rule for continuous linear maps**: local Lipschitz preservation under composition
   with a bounded linear map `M : H₁ →L[ℝ] H`, directional derivative sub-homogeneity and equality
   under surjectivity, the chain inclusion
   `clarkeGradSubdiff (h ∘ M) x ⊆ M.adjoint '' clarkeGradSubdiff h (M x)` on arbitrary complete real
   Hilbert spaces, and exact equality when `M` is surjective.
2. **Proximal selection inclusion**: local and global minimizers `u` of
   `v ↦ h v + (2 * γ)⁻¹ * ‖v - x‖ ^ 2` satisfy
   `u ∈ MonotoneOperator.setResolvent (clarkeGradSubdiff h) γ x`.
3. **Nontriviality and strict-inclusion witnesses**: explicit witness on `ℝ` and
   `EuclideanSpace ℝ (Fin 2)` showing strict inclusion
   `clarkeGradSubdiff (h ∘ M) 0 ≠ M.adjoint '' clarkeGradSubdiff h (M 0)` when `M` fails
   surjectivity and `h` is Clarke irregular, alongside a surjective equality witness.

## Main declarations

- `VariationalAnalysis.IsLocallyLipschitzWithAt.comp_continuousLinearMap`,
  `VariationalAnalysis.IsLocallyLipschitzAt.comp_continuousLinearMap`,
  `VariationalAnalysis.clarkeDirDeriv_comp_clm_le`,
  `VariationalAnalysis.clarkeDirDeriv_comp_continuousLinearMap_eq_of_surjective`.
- `VariationalAnalysis.clarkeGradSubdiff_comp_continuousLinearMap_subset`,
  `VariationalAnalysis.clarkeGradSubdiff_comp_continuousLinearMap_eq_of_surjective`.
- `VariationalAnalysis.mem_setResolvent_clarkeGradSubdiff_of_isLocalMin`,
  `VariationalAnalysis.mem_setResolvent_clarkeGradSubdiff_of_isMinOn`.
- `VariationalAnalysis.clarkeGradSubdiff_comp_strict_ineq_witness`,
  `VariationalAnalysis.clarkeGradSubdiff_comp_surjective_witness`.
-/

public section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace VariationalAnalysis

private lemma limsup_comp_le {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

/-! ### Clarke Chain Rule for Continuous Linear Maps -/

section LinearChainRule

/-- Precomposing a locally `K`-Lipschitz function with a continuous linear map `M` preserves local
Lipschitz continuity with constant `K * ‖M‖`. -/
theorem IsLocallyLipschitzWithAt.comp_continuousLinearMap {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] F) {K : ℝ} {h : F → ℝ} {x : E}
    (hh : IsLocallyLipschitzWithAt K h (M x)) :
    IsLocallyLipschitzWithAt (K * ‖M‖) (h ∘ M) x := by
  rcases hh with ⟨hK, U, hU, hlip⟩
  refine ⟨mul_nonneg hK (norm_nonneg M), M ⁻¹' U,
    M.continuous.continuousAt.preimage_mem_nhds hU, fun y hy z hz ↦ ?_⟩
  calc |(h ∘ M) y - (h ∘ M) z|
      = |h (M y) - h (M z)| := rfl
    _ ≤ K * ‖M y - M z‖ := hlip (M y) hy (M z) hz
    _ = K * ‖M (y - z)‖ := by rw [M.map_sub]
    _ ≤ K * (‖M‖ * ‖y - z‖) := mul_le_mul_of_nonneg_left (M.le_opNorm (y - z)) hK
    _ = (K * ‖M‖) * ‖y - z‖ := (mul_assoc K ‖M‖ ‖y - z‖).symm

/-- Precomposing a locally Lipschitz function with a continuous linear map preserves local
Lipschitz continuity. -/
theorem IsLocallyLipschitzAt.comp_continuousLinearMap {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] F) {h : F → ℝ} {x : E} (hh : IsLocallyLipschitzAt h (M x)) :
    IsLocallyLipschitzAt (h ∘ M) x :=
  let ⟨K, hK⟩ := hh
  ⟨K * ‖M‖, hK.comp_continuousLinearMap M⟩

/-- Upper directional derivative chain bound `(h ∘ M)°(x; v) ≤ h°(M x; M v)` for any continuous
linear map `M`. -/
theorem clarkeDirDeriv_comp_clm_le {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] F) (h : F → ℝ) (x v : E) :
    clarkeDirDeriv (h ∘ M) x v ≤ clarkeDirDeriv h (M x) (M v) := by
  have htend : Tendsto (fun p : E × ℝ ↦ (M p.1, p.2))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (M x) ×ˢ 𝓝[>] (0 : ℝ)) :=
    (M.continuous.tendsto x).prodMap tendsto_id
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
  refine le_of_eq_of_le ?_ (limsup_comp_le htend
    (fun q : F × ℝ ↦ (((h (q.1 + q.2 • M v) - h q.1) / q.2 : ℝ) : EReal)))
  congr 1; ext p; dsimp only
  rw [Function.comp_apply, Function.comp_apply, M.map_add, M.map_smul]

/-- Exact directional derivative chain rule `(h ∘ M)°(x; v) = h°(M x; M v)` when `M` is a
surjective continuous linear map between Banach spaces. -/
theorem clarkeDirDeriv_comp_continuousLinearMap_eq_of_surjective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (M : E →L[ℝ] F) (hM : Function.Surjective M) (h : F → ℝ) (x v : E) :
    clarkeDirDeriv (h ∘ M) x v = clarkeDirDeriv h (M x) (M v) := by
  refine le_antisymm (clarkeDirDeriv_comp_clm_le M h x v) ?_
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def, Filter.limsup_eq, Filter.limsup_eq]
  refine sInf_le_sInf fun a ha ↦ ?_
  obtain ⟨U, hU, T, hT, hUT⟩ := Filter.eventually_prod_iff.1 ha
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.1 hU
  refine Filter.eventually_prod_iff.2
    ⟨fun z ↦ z ∈ M '' V, (M.isOpenMap hM V hVopen).mem_nhds ⟨x, hxV, rfl⟩, T, hT, ?_⟩
  rintro z ⟨y, hy, rfl⟩ t ht
  rw [← M.map_smul, ← M.map_add]
  exact hUT (hVU hy) ht

private lemma innerSL_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Function.Injective (innerSL ℝ : H → H →L[ℝ] ℝ) := fun x y hxy ↦ by
  have h0 : ⟪x - y, x - y⟫_ℝ = 0 := by
    have h1 := DFunLike.congr_fun hxy (x - y)
    simp only [innerSL_apply_apply] at h1; rw [inner_sub_left, h1, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by ext v; rfl

private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]

private lemma isCompact_toWeakDual_clarkeSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℝ} {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzWithAt K f x) :
    IsCompact (StrongDual.toWeakDual '' clarkeSubdiff f x) := by
  have hsub : StrongDual.toWeakDual '' clarkeSubdiff f x ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) K := by
    rintro _ ⟨ξ, hξ, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hf.norm_le_of_mem_clarkeSubdiff hξ
  have hcl : IsClosed (StrongDual.toWeakDual '' clarkeSubdiff f x) := by
    have heq : StrongDual.toWeakDual '' clarkeSubdiff f x =
        ⋂ v : H, {ξ : WeakDual ℝ H | (ξ v : EReal) ≤ clarkeDirDeriv f x v} := by
      ext ξ; simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq, mem_clarkeSubdiff_iff]
      exact ⟨fun ⟨_, hη, h⟩ v ↦ h ▸ hη v, fun h ↦ ⟨WeakDual.toStrongDual ξ, h, rfl⟩⟩
    rw [heq]; exact isClosed_iInter fun v ↦
      isClosed_le (continuous_coe_real_ereal.comp (WeakDual.eval_continuous v)) continuous_const
  exact (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := H) 0 K).of_isClosed_subset hcl hsub

private lemma isClosed_adjoint_image_clarkeGradSubdiff {H₁ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M : H₁ →L[ℝ] H) {Klip : ℝ} {h : H → ℝ} {y : H}
    (hKlip : IsLocallyLipschitzWithAt Klip h y) :
    IsClosed (M.adjoint '' clarkeGradSubdiff h y) := by
  let compMap : WeakDual ℝ H → WeakDual ℝ H₁ :=
    fun ξ ↦ StrongDual.toWeakDual ((WeakDual.toStrongDual ξ).comp M)
  have hcomp_cont : Continuous compMap :=
    WeakDual.continuous_of_continuous_eval fun v ↦ WeakDual.eval_continuous (M v)
  let W₁ : Set (WeakDual ℝ H₁) := compMap '' (StrongDual.toWeakDual '' clarkeSubdiff h y)
  have hW₁_closed : IsClosed W₁ :=
    ((isCompact_toWeakDual_clarkeSubdiff hKlip).image hcomp_cont).isClosed
  let φ : H₁ → WeakDual ℝ H₁ := fun g ↦ StrongDual.toWeakDual (innerSL ℝ g)
  have hpre : M.adjoint '' clarkeGradSubdiff h y = φ ⁻¹' W₁ := by
    ext g
    simp only [Set.mem_image, Set.mem_preimage, W₁, compMap, φ]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨StrongDual.toWeakDual (innerSL ℝ w),
        ⟨innerSL ℝ w, mem_clarkeGradSubdiff_iff.1 hw, rfl⟩, ?_⟩
      exact congrArg StrongDual.toWeakDual <| ContinuousLinearMap.ext fun v ↦
        (M.adjoint_inner_left v w).symm
    · rintro ⟨_, ⟨ξ, hξ, rfl⟩, hEq⟩
      let w : H := (InnerProductSpace.toDual ℝ H).symm ξ
      refine ⟨w, mem_clarkeGradSubdiff_iff.2 (by simpa [w, innerSL_toDual_symm] using hξ),
        innerSL_injective ?_⟩
      have hEq' : ξ.comp M = innerSL ℝ g := StrongDual.toWeakDual.injective hEq
      ext v
      have hv := DFunLike.congr_fun hEq' v
      have hvw : (innerSL ℝ (M.adjoint w)) v = ⟪w, M v⟫_ℝ := M.adjoint_inner_left v w
      have hwξ : innerSL ℝ w = ξ := innerSL_toDual_symm ξ
      simpa [hvw, ← hwξ] using hv
  rw [hpre]
  exact hW₁_closed.preimage (NormedSpace.Dual.toWeakDual_continuous.comp (innerSL ℝ).continuous)

/-- **Clarke linear chain inclusion**: for a continuous linear map `M : H₁ →L[ℝ] H` between
complete real Hilbert spaces and `h : H → ℝ` locally Lipschitz at `M x`,
`clarkeGradSubdiff (h ∘ M) x ⊆ M.adjoint '' clarkeGradSubdiff h (M x)`. -/
theorem clarkeGradSubdiff_comp_continuousLinearMap_subset {H₁ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M : H₁ →L[ℝ] H) {h : H → ℝ} {x : H₁} (hh : IsLocallyLipschitzAt h (M x)) :
    clarkeGradSubdiff (h ∘ M) x ⊆ M.adjoint '' clarkeGradSubdiff h (M x) := by
  obtain ⟨Klip, hKlip⟩ := hh
  let K : Set H := clarkeGradSubdiff h (M x)
  have hS_conv : Convex ℝ (M.adjoint '' K) :=
    (convex_clarkeGradSubdiff h (M x)).linear_image M.adjoint.toLinearMap
  have hS_closed : IsClosed (M.adjoint '' K) :=
    isClosed_adjoint_image_clarkeGradSubdiff M hKlip
  intro g hg
  by_contra hg_notMem
  obtain ⟨L, u, hL_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hg_notMem
  let v : H₁ := (InnerProductSpace.toDual ℝ H₁).symm L
  have hL_eq : ∀ z : H₁, L z = ⟪v, z⟫_ℝ := fun z ↦ by
    rw [← (InnerProductSpace.toDual ℝ H₁).apply_symm_apply L]
    exact InnerProductSpace.toDual_apply_apply
  obtain ⟨w, hw, hw_eq⟩ := hKlip.exists_mem_clarkeGradSubdiff_inner_eq (M v)
  have hlt_real : ⟪w, M v⟫_ℝ < ⟪g, v⟫_ℝ := by
    have h1 := hL_lt (M.adjoint w) ⟨w, hw, rfl⟩
    have h2 := hu_lt
    rw [hL_eq, M.adjoint_inner_right, real_inner_comm] at h1
    rw [hL_eq, real_inner_comm] at h2
    exact h1.trans h2
  have hlt_ereal : clarkeDirDeriv h (M x) (M v) < (⟪g, v⟫_ℝ : EReal) := by
    rw [← hw_eq, EReal.coe_lt_coe_iff]; exact hlt_real
  have hle_ereal : (⟪g, v⟫_ℝ : EReal) ≤ clarkeDirDeriv h (M x) (M v) :=
    (mem_clarkeGradSubdiff_iff_forall_inner_le.1 hg v).trans
      (clarkeDirDeriv_comp_clm_le M h x v)
  exact lt_irrefl _ (hle_ereal.trans_lt hlt_ereal)

/-- **Surjective Clarke linear chain rule**: when `M : H₁ →L[ℝ] H` is surjective between complete
real Hilbert spaces and `h : H → ℝ` is locally Lipschitz at `M x`,
`clarkeGradSubdiff (h ∘ M) x = M.adjoint '' clarkeGradSubdiff h (M x)`. -/
theorem clarkeGradSubdiff_comp_continuousLinearMap_eq_of_surjective {H₁ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M : H₁ →L[ℝ] H) (hM : Function.Surjective M) {h : H → ℝ} {x : H₁}
    (hh : IsLocallyLipschitzAt h (M x)) :
    clarkeGradSubdiff (h ∘ M) x = M.adjoint '' clarkeGradSubdiff h (M x) := by
  refine le_antisymm (clarkeGradSubdiff_comp_continuousLinearMap_subset M hh) ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_clarkeGradSubdiff_iff_forall_inner_le]
  intro v
  rw [M.adjoint_inner_left v w,
    clarkeDirDeriv_comp_continuousLinearMap_eq_of_surjective M hM h x v]
  exact mem_clarkeGradSubdiff_iff_forall_inner_le.1 hw (M v)

end LinearChainRule

/-! ### Proximal Minimizers as Clarke Resolvent Selections -/

section ProximalSelection

private lemma hasStrictFDerivAt_inv_two_mul_norm_sq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (γ : ℝ) (x u : H) :
    HasStrictFDerivAt (fun v : H ↦ (2 * γ)⁻¹ * ‖v - x‖ ^ 2)
      (innerSL ℝ (γ⁻¹ • (u - x))) u := by
  have h1 : HasStrictFDerivAt (fun v : H ↦ (2 * γ)⁻¹ * ‖v - x‖ ^ 2)
      ((2 * γ)⁻¹ • ((2 • innerSL ℝ (u - x)).comp (ContinuousLinearMap.id ℝ H))) u :=
    ((hasStrictFDerivAt_norm_sq (u - x)).comp u
      ((hasStrictFDerivAt_id u).sub_const x)).const_mul (2 * γ)⁻¹
  convert h1 using 1
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

/-- **Proximal selection inclusion (local minimizer)**: if `0 < γ`, `h : H → ℝ` is locally
Lipschitz at `u`, and `u` is a local minimizer of `v ↦ h v + (2 * γ)⁻¹ * ‖v - x‖ ^ 2`, then
`u ∈ MonotoneOperator.setResolvent (clarkeGradSubdiff h) γ x`. -/
theorem mem_setResolvent_clarkeGradSubdiff_of_isLocalMin {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {h : H → ℝ} {x u : H} {γ : ℝ}
    (hγ : 0 < γ) (hh : IsLocallyLipschitzAt h u)
    (hmin : IsLocalMin (fun v : H ↦ h v + (2 * γ)⁻¹ * ‖v - x‖ ^ 2) u) :
    u ∈ MonotoneOperator.setResolvent (clarkeGradSubdiff h) γ x := by
  rw [MonotoneOperator.mem_setResolvent_iff_mem hγ.ne', mem_clarkeGradSubdiff_iff_forall_inner_le]
  obtain ⟨K, hK⟩ := hh
  let q : H → ℝ := fun v ↦ (2 * γ)⁻¹ * ‖v - x‖ ^ 2
  have hq : HasStrictFDerivAt q (innerSL ℝ (γ⁻¹ • (u - x))) u :=
    hasStrictFDerivAt_inv_two_mul_norm_sq_sub γ x u
  intro v
  have h0 : (0 : EReal) ≤ clarkeDirDeriv (h + q) u v :=
    zero_mem_clarkeSubdiff_of_isLocalMin hmin v
  have hadd : clarkeDirDeriv (h + q) u v ≤ clarkeDirDeriv h u v + clarkeDirDeriv q u v :=
    clarkeDirDeriv_add_le (.inl ⟨K, hK⟩) v
  have hle : ((0 : ℝ) : EReal) ≤
      ((clarkeDirDeriv h u v).toReal : EReal) + ((⟪γ⁻¹ • (u - x), v⟫_ℝ : ℝ) : EReal) := by
    calc ((0 : ℝ) : EReal)
        = (0 : EReal) := rfl
      _ ≤ clarkeDirDeriv (h + q) u v := h0
      _ ≤ clarkeDirDeriv h u v + clarkeDirDeriv q u v := hadd
      _ = ((clarkeDirDeriv h u v).toReal : EReal) + ((⟪γ⁻¹ • (u - x), v⟫_ℝ : ℝ) : EReal) := by
          rw [hK.coe_toReal_clarkeDirDeriv v, hq.clarkeDirDeriv_eq v]; rfl
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  rw [← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff]
  have hneg : ⟪γ⁻¹ • (x - u), v⟫_ℝ = -⟪γ⁻¹ • (u - x), v⟫_ℝ := by
    rw [show x - u = -(u - x) by abel, smul_neg, inner_neg_left]
  linarith

/-- **Proximal selection inclusion (global minimizer)**: if `0 < γ`, `h : H → ℝ` is locally
Lipschitz at `u`, and `u` minimizes `v ↦ h v + (2 * γ)⁻¹ * ‖v - x‖ ^ 2` globally on `Set.univ`,
then `u ∈ MonotoneOperator.setResolvent (clarkeGradSubdiff h) γ x`. -/
theorem mem_setResolvent_clarkeGradSubdiff_of_isMinOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {h : H → ℝ} {x u : H} {γ : ℝ}
    (hγ : 0 < γ) (hh : IsLocallyLipschitzAt h u)
    (hmin : IsMinOn (fun v : H ↦ h v + (2 * γ)⁻¹ * ‖v - x‖ ^ 2) Set.univ u) :
    u ∈ MonotoneOperator.setResolvent (clarkeGradSubdiff h) γ x :=
  mem_setResolvent_clarkeGradSubdiff_of_isLocalMin hγ hh (hmin.isLocalMin Filter.univ_mem)

end ProximalSelection

/-! ### Strict Inclusion and Surjective Equality Witnesses -/

section Witnesses

private lemma euclidean2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- **Strict inclusion witness**: for the non-surjective linear map `M : ℝ →L[ℝ] EuclideanSpace ℝ
(Fin 2)` given by `M t = (t, 0)` and the Clarke irregular locally Lipschitz function
`h (u, v) = |u + v| - |u|`, `clarkeGradSubdiff (h ∘ M) 0 ≠ M.adjoint '' clarkeGradSubdiff h (M 0)`.
-/
theorem clarkeGradSubdiff_comp_strict_ineq_witness :
    ∃ (M : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (h : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsLocallyLipschitzAt h (M 0) ∧
      ¬ Function.Surjective M ∧
      clarkeGradSubdiff (h ∘ M) 0 ≠ M.adjoint '' clarkeGradSubdiff h (M 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let M : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ |z 0 + z 1| - |z 0|
  have hM0 : M 0 = 0 := M.map_zero
  have hM_coord0 : ∀ t : ℝ, (M t) 0 = t := fun t ↦ by simp [M, e₀]
  have hM_coord1 : ∀ t : ℝ, (M t) 1 = 0 := fun t ↦ by simp [M, e₀]
  have h_lip : IsLocallyLipschitzAt h (M 0) := by
    refine ⟨3, by norm_num, Set.univ, univ_mem, fun y _ z _ ↦ ?_⟩
    have h1 : |h y - h z| ≤ |(y 0 + y 1) - (z 0 + z 1)| + |y 0 - z 0| := by
      have ha := abs_sub_le (|y 0 + y 1| - |z 0 + z 1|) 0 (|y 0| - |z 0|)
      rw [sub_zero, zero_sub, abs_neg] at ha
      have hrew : h y - h z = (|y 0 + y 1| - |z 0 + z 1|) - (|y 0| - |z 0|) := by
        dsimp [h]; ring
      rw [hrew]
      exact ha.trans (add_le_add (abs_abs_sub_abs_le_abs_sub _ _)
        (abs_abs_sub_abs_le_abs_sub _ _))
    have h2 : |(y 0 + y 1) - (z 0 + z 1)| ≤ |y 0 - z 0| + |y 1 - z 1| := by
      rw [show (y 0 + y 1) - (z 0 + z 1) = (y 0 - z 0) + (y 1 - z 1) by ring]
      exact abs_add_le _ _
    have hn0 : |y 0 - z 0| ≤ ‖y - z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) 0
    have hn1 : |y 1 - z 1| ≤ ‖y - z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) 1
    linarith
  have hM_notSurj : ¬ Function.Surjective M := by
    intro hsurj
    obtain ⟨t, ht⟩ := hsurj e₁
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ht
    rw [hM_coord1 t] at hcoord
    have he1 : e₁ 1 = 1 := by simp [e₁]
    linarith
  have hcomp_zero : h ∘ M = 0 := by
    ext t
    simp [h, hM_coord0 t, hM_coord1 t]
  have hsub_comp : clarkeGradSubdiff (h ∘ M) 0 = {0} := by
    rw [hcomp_zero, clarkeGradSubdiff_zero]
  let w : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀ + e₁
  have hw0 : w 0 = 2 := by simp [w, e₀, e₁]
  have hw1 : w 1 = 1 := by simp [w, e₀, e₁]
  have hw_mem : w ∈ clarkeGradSubdiff h (M 0) := by
    rw [hM0, mem_clarkeGradSubdiff_iff_forall_inner_le]
    intro v
    have hinner : ⟪w, v⟫_ℝ = 2 * v 0 + v 1 := by
      rw [euclidean2_inner_eq, hw0, hw1, one_mul]
    rw [hinner]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
      fun t ↦ ((-t) • e₀ + (2 * t) • e₁, t ^ 2)
    have hγ₁ : Tendsto (fun t : ℝ ↦ (-t) • e₀ + (2 * t) • e₁) (𝓝[>] (0 : ℝ)) (𝓝 (0 : _)) := by
      have hcont : Continuous (fun t : ℝ ↦ (-t) • e₀ + (2 * t) • e₁) :=
        (continuous_neg.smul continuous_const).add
          ((continuous_const.mul continuous_id).smul continuous_const)
      have h0 : Tendsto (fun t : ℝ ↦ (-t) • e₀ + (2 * t) • e₁) (𝓝 (0 : ℝ)) (𝓝 (0 : _)) := by
        simpa using hcont.tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    have hγ₂ : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          simpa using (continuous_pow 2).tendsto (0 : ℝ)
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
        exact sq_pos_of_pos ht
    have hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (0 : EuclideanSpace ℝ (Fin 2)) ×ˢ 𝓝[>] (0 : ℝ)) :=
      hγ₁.prodMk hγ₂
    let δ : ℝ := (|v 0 + v 1| + |v 0| + 1)⁻¹
    have hδ : 0 < δ := by positivity
    have hev : (fun t : ℝ ↦ (((h ((γ t).1 + (γ t).2 • v) - h ((γ t).1)) / (γ t).2 : ℝ) : EReal))
        =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ ((2 * v 0 + v 1 : ℝ) : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ⟨ht0, htδ⟩
      have hden : 0 < |v 0 + v 1| + |v 0| + 1 := by positivity
      have hmul_lt : t * (|v 0 + v 1| + |v 0| + 1) < 1 := by
        rw [← lt_div_iff₀ hden, one_div]; exact htδ
      have hpos_sum : 0 < t + t ^ 2 * (v 0 + v 1) := by
        have h1 : -(t * (v 0 + v 1)) ≤ t * |v 0 + v 1| := by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _) ht0.le
        have h2 : t * |v 0 + v 1| < 1 := by
          nlinarith [abs_nonneg (v 0)]
        have h3 : 0 < 1 + t * (v 0 + v 1) := by linarith
        nlinarith
      have hneg_x0 : -t + t ^ 2 * v 0 < 0 := by
        have h1 : t * v 0 ≤ t * |v 0| := mul_le_mul_of_nonneg_left (le_abs_self _) ht0.le
        have h2 : t * |v 0| < 1 := by
          nlinarith [abs_nonneg (v 0 + v 1)]
        have h3 : t * v 0 < 1 := by linarith
        nlinarith
      have hc0 : (γ t).1 0 = -t := by simp [γ, e₀, e₁]
      have hc1 : (γ t).1 1 = 2 * t := by simp [γ, e₀, e₁]
      have hp0 : ((γ t).1 + (γ t).2 • v) 0 = -t + t ^ 2 * v 0 := by
        simp [γ, e₀, e₁]
      have hp1 : ((γ t).1 + (γ t).2 • v) 1 = 2 * t + t ^ 2 * v 1 := by
        simp [γ, e₀, e₁]
      have hval1 : h ((γ t).1) = 0 := by
        change |(γ t).1 0 + (γ t).1 1| - |(γ t).1 0| = 0
        rw [hc0, hc1, show -t + 2 * t = t by ring, abs_of_pos ht0, abs_neg, abs_of_pos ht0]
        ring
      have hval2 : h ((γ t).1 + (γ t).2 • v) = t ^ 2 * (2 * v 0 + v 1) := by
        change |((γ t).1 + (γ t).2 • v) 0 + ((γ t).1 + (γ t).2 • v) 1| -
          |((γ t).1 + (γ t).2 • v) 0| = t ^ 2 * (2 * v 0 + v 1)
        rw [hp0, hp1,
          show (-t + t ^ 2 * v 0) + (2 * t + t ^ 2 * v 1) = t + t ^ 2 * (v 0 + v 1) by ring,
          abs_of_pos hpos_sum, abs_of_neg hneg_x0]
        ring
      have ht2 : (γ t).2 = t ^ 2 := rfl
      rw [hval2, hval1, ht2]
      have hdiv : (t ^ 2 * (2 * v 0 + v 1) - 0) / t ^ 2 = 2 * v 0 + v 1 := by
        have ht2_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0.ne'
        rw [sub_zero]
        field_simp
      rw [hdiv]
    have hlim_eq : Filter.limsup
        (fun t : ℝ ↦ (((h ((γ t).1 + (γ t).2 • v) - h ((γ t).1)) / (γ t).2 : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) = ((2 * v 0 + v 1 : ℝ) : EReal) :=
      (Filter.limsup_congr hev).trans (Filter.limsup_const _)
    have hlim_le : Filter.limsup
        (fun t : ℝ ↦ (((h ((γ t).1 + (γ t).2 • v) - h ((γ t).1)) / (γ t).2 : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) ≤ clarkeDirDeriv h 0 v := by
      rw [clarkeDirDeriv_def]
      exact limsup_comp_le hγ
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (((h (q.1 + q.2 • v) - h q.1) / q.2 : ℝ) : EReal))
    exact hlim_eq.symm.trans_le hlim_le
  have hadj_w : M.adjoint w = 2 := by
    have hinner : ⟪(1 : ℝ), M.adjoint w⟫_ℝ = ⟪M 1, w⟫_ℝ := M.adjoint_inner_right 1 w
    have hlhs : ⟪(1 : ℝ), M.adjoint w⟫_ℝ = M.adjoint w := by simp
    have hrhs : ⟪M 1, w⟫_ℝ = 2 := by
      rw [euclidean2_inner_eq, hM_coord0 1, hM_coord1 1, hw0, hw1]; ring
    linarith
  refine ⟨M, h, h_lip, hM_notSurj, fun heq ↦ ?_⟩
  have h2_mem : (2 : ℝ) ∈ M.adjoint '' clarkeGradSubdiff h (M 0) := ⟨w, hw_mem, hadj_w⟩
  rw [← heq, hsub_comp, Set.mem_singleton_iff] at h2_mem
  norm_num at h2_mem

/-- **Positive surjective witness**: for the surjective coordinate projection
`M : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ` given by `M (u, v) = u` and the nonsmooth locally
Lipschitz function `h u = |u|`, `clarkeGradSubdiff (h ∘ M) 0` is nontrivial and equals
`M.adjoint '' clarkeGradSubdiff h (M 0)`. -/
theorem clarkeGradSubdiff_comp_surjective_witness :
    ∃ (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (h : ℝ → ℝ),
      IsLocallyLipschitzAt h (M 0) ∧
      Function.Surjective M ∧
      (clarkeGradSubdiff (h ∘ M) 0).Nontrivial ∧
      clarkeGradSubdiff (h ∘ M) 0 = M.adjoint '' clarkeGradSubdiff h (M 0) := by
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let h : ℝ → ℝ := fun u ↦ |u|
  have hM0 : M 0 = 0 := M.map_zero
  have hh : IsLocallyLipschitzAt h (M 0) := by
    rw [hM0]
    simpa [h, Real.norm_eq_abs] using (isLocallyLipschitzWithAt_norm (0 : ℝ)).isLocallyLipschitzAt
  have hM : Function.Surjective M := fun t ↦
    ⟨t • EuclideanSpace.single 0 (1 : ℝ), by simp [M]⟩
  have heq : clarkeGradSubdiff (h ∘ M) 0 = M.adjoint '' clarkeGradSubdiff h (M 0) :=
    clarkeGradSubdiff_comp_continuousLinearMap_eq_of_surjective M hM hh
  have h1_mem : (1 : ℝ) ∈ clarkeGradSubdiff h (M 0) := by
    rw [hM0, mem_clarkeGradSubdiff_iff_forall_inner_le]
    intro v
    have hdir : clarkeDirDeriv h 0 v = ((|v| : ℝ) : EReal) := by
      simpa [h, Real.norm_eq_abs] using clarkeDirDeriv_norm_zero v
    rw [hdir, EReal.coe_le_coe_iff]
    simpa using le_abs_self v
  have hm1_mem : (-1 : ℝ) ∈ clarkeGradSubdiff h (M 0) := by
    rw [hM0, mem_clarkeGradSubdiff_iff_forall_inner_le]
    intro v
    have hdir : clarkeDirDeriv h 0 v = ((|v| : ℝ) : EReal) := by
      simpa [h, Real.norm_eq_abs] using clarkeDirDeriv_norm_zero v
    rw [hdir, EReal.coe_le_coe_iff]
    simpa [neg_mul] using neg_le_abs v
  have hne : M.adjoint 1 ≠ M.adjoint (-1) := by
    intro hsame
    have h1 := M.adjoint_inner_left (EuclideanSpace.single 0 (1 : ℝ)) 1
    have h2 := M.adjoint_inner_left (EuclideanSpace.single 0 (1 : ℝ)) (-1)
    rw [hsame] at h1
    have hM1 : M (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by simp [M]
    rw [hM1] at h1 h2
    have h3 : (1 : ℝ) = -1 := by simpa using h1.symm.trans h2
    norm_num at h3
  exact ⟨M, h, hh, hM, ⟨M.adjoint 1, heq ▸ ⟨1, h1_mem, rfl⟩,
    M.adjoint (-1), heq ▸ ⟨-1, hm1_mem, rfl⟩, hne⟩, heq⟩

end Witnesses

end VariationalAnalysis
