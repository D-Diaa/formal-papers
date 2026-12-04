module

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
public import PaperLib.Analysis.VonNeumannAlgebra.JordanStarHom
public import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity

import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Ultraweakly Closed Images of Normal $*$-Homomorphisms and Split Jordan Maps

This module establishes the Kadison–Ringrose ultraweak closedness theorem (Proposition 7.1.15)
for ultraweakly continuous non-unital $*$-homomorphisms, non-unital $*$-anti-homomorphisms, and
orthogonally split sums $\sigma_1 + \sigma_2$ between concrete von Neumann algebras, together with
the resulting corner and ambient von Neumann algebra constructions.

## Main declarations

* `VonNeumannAlgebra.IsNonUnitalStarHom.exists_central_kernel_projection`,
  `VonNeumannAlgebra.IsNonUnitalStarAntiHom.exists_central_kernel_projection`: central support
  projection $z \in Z(M)$ of an ultraweakly continuous $*$-(anti-)homomorphism $\sigma$ (whose
  complement $1 - z$ is the central projection of $\ker(\sigma)$).
* `VonNeumannAlgebra.IsNonUnitalStarHom.isClosed_image_ultraweakOfCLM`,
  `VonNeumannAlgebra.IsNonUnitalStarAntiHom.isClosed_image_ultraweakOfCLM`,
  `VonNeumannAlgebra.isClosed_image_ultraweakOfCLM_add_of_mul_eq_zero`: ultraweak closedness of
  ranges.
* `VonNeumannAlgebra.cornerVonNeumannAlgebraOfHomAddAntiHom`,
  `VonNeumannAlgebra.mem_cornerVonNeumannAlgebraOfHomAddAntiHom_iff`,
  `VonNeumannAlgebra.vonNeumannAlgebraOfHomAddAntiHom`,
  `VonNeumannAlgebra.mem_vonNeumannAlgebraOfHomAddAntiHom_iff`,
  `VonNeumannAlgebra.vonNeumannAlgebraOfHomAddAntiHom_le`: concrete von Neumann algebra
  structures on the ranges of orthogonally split sums.
-/

public section

open Filter Topology
open scoped InnerProductSpace InnerProduct ComplexOrder lp

namespace VonNeumannAlgebra

section UltraweakClosedImage

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private lemma norm_liftCornerOp_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (p : H →L[ℂ] H) (S : cornerSubspace p →L[ℂ] cornerSubspace p) :
    ‖liftCornerOp p S‖ = ‖S‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun x ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  · calc ‖liftCornerOp p S x‖ = ‖S ((cornerSubspace p).orthogonalProjectionOnto x)‖ := rfl
      _ ≤ ‖S‖ * ‖(cornerSubspace p).orthogonalProjectionOnto x‖ := S.le_opNorm _
      _ ≤ ‖S‖ * ‖x‖ := by
          gcongr
          simpa using (cornerSubspace p).norm_orthogonalProjectionOnto_apply_le x
  · calc ‖S x‖ = ‖liftCornerOp p S x.1‖ := by
          simp [liftCornerOp_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      _ ≤ ‖liftCornerOp p S‖ * ‖x.1‖ := (liftCornerOp p S).le_opNorm x.1
      _ = ‖liftCornerOp p S‖ * ‖x‖ := rfl

private lemma continuous_ultraweak_liftCornerOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (p : H →L[ℂ] H) :
    Continuous
      (fun A : TauCeti.ContinuousLinearMapUltraweak ℂ (cornerSubspace p) (cornerSubspace p) ↦
        TauCeti.ContinuousLinearMapUltraweak.ofCLM (liftCornerOp p A.toCLM)) := by
  refine TauCeti.ContinuousLinearMapUltraweak.continuous_of_continuous_inner_ampliation_apply
    fun ξ η ↦ ?_
  let P : H →L[ℂ] cornerSubspace p := (cornerSubspace p).orthogonalProjectionOnto
  let ξ' : ℓ²(ℕ, cornerSubspace p) := lp.ampliation ℕ 2 P ξ
  let η' : ℓ²(ℕ, cornerSubspace p) := lp.ampliation ℕ 2 P η
  refine (TauCeti.ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply ξ' η').congr
    fun A ↦ ?_
  rw [lp.inner_ampliation_apply, lp.inner_ampliation_apply]
  refine tsum_congr fun n ↦ ?_
  have hξn : ξ' n = P (ξ n) := lp.ampliation_apply_apply P ξ n
  have hηn : η' n = P (η n) := lp.ampliation_apply_apply P η n
  rw [hξn, hηn]
  change ⟪P (η n), A.toCLM (P (ξ n))⟫_ℂ = ⟪η n, (cornerSubspace p).subtypeL (A.toCLM (P (ξ n)))⟫_ℂ
  rw [← Submodule.adjoint_orthogonalProjectionOnto, ContinuousLinearMap.adjoint_inner_right]

private lemma continuous_ultraweak_compressOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (p : H →L[ℂ] H) :
    Continuous fun A : TauCeti.ContinuousLinearMapUltraweak ℂ H H ↦
      TauCeti.ContinuousLinearMapUltraweak.ofCLM (compressOp p A.toCLM) := by
  refine TauCeti.ContinuousLinearMapUltraweak.continuous_of_continuous_inner_ampliation_apply
    fun ξ η ↦ ?_
  let ι : cornerSubspace p →L[ℂ] H := (cornerSubspace p).subtypeL
  let ξ' : ℓ²(ℕ, H) := lp.ampliation ℕ 2 ι ξ
  let η' : ℓ²(ℕ, H) := lp.ampliation ℕ 2 ι η
  refine (TauCeti.ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply ξ' η').congr
    fun A ↦ ?_
  rw [lp.inner_ampliation_apply, lp.inner_ampliation_apply]
  refine tsum_congr fun n ↦ ?_
  have hξn : ξ' n = ι (ξ n) := lp.ampliation_apply_apply ι ξ n
  have hηn : η' n = ι (η n) := lp.ampliation_apply_apply ι η n
  rw [hξn, hηn]
  change ⟪ι (η n), A.toCLM (ι (ξ n))⟫_ℂ =
    ⟪η n, (cornerSubspace p).orthogonalProjectionOnto (A.toCLM (ι (ξ n)))⟫_ℂ
  rw [← Submodule.adjoint_subtypeL, ContinuousLinearMap.adjoint_inner_right]

private def kernelNonUnitalStarSubalgebra {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (σ : M →ₗ[ℂ] N) (hstar : ∀ a : M, σ (star a) = star (σ a))
    (hideal : ∀ a b : M, σ a = 0 → σ (a * b) = 0 ∧ σ (b * a) = 0) :
    NonUnitalStarSubalgebra ℂ M where
  carrier := {x : M | σ x = 0}
  mul_mem' {a b} ha _ := (hideal a b ha).1
  add_mem' {a b} ha hb := by change σ (a + b) = 0; rw [map_add, ha, hb, add_zero]
  zero_mem' := σ.map_zero
  smul_mem' c {a} ha := by change σ (c • a) = 0; rw [map_smul, ha, smul_zero]
  star_mem' {a} ha := by change σ (star a) = 0; rw [hstar, ha, star_zero]

private lemma isClosed_ultraweak_kernel {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (σ : M →ₗ[ℂ] N) (hcont : IsUltraweakContinuous σ) :
    IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      {T : H₁ →L[ℂ] H₁ | ∃ hT : T ∈ M, σ ⟨T, hT⟩ = 0}) := by
  let g : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₁ H₁ // A.toCLM ∈ M} →
      TauCeti.ContinuousLinearMapUltraweak ℂ H₂ H₂ :=
    fun x ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM ((σ ⟨x.1.toCLM, x.2⟩ : N) : H₂ →L[ℂ] H₂)
  have hsub_closed : IsClosed {x : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₁ H₁ //
      A.toCLM ∈ M} | g x = 0} := isClosed_singleton.preimage hcont
  have hM_closed : IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      (M : Set (H₁ →L[ℂ] H₁))) := M.isClosed_image_ultraweakOfCLM
  have hdom_closed :
      IsClosed {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₁ H₁ | A.toCLM ∈ M} := by
    convert hM_closed using 1; ext ⟨T⟩; simp
  have himg : TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      {T : H₁ →L[ℂ] H₁ | ∃ hT : T ∈ M, σ ⟨T, hT⟩ = 0} =
      Subtype.val '' {x : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₁ H₁ // A.toCLM ∈ M} |
        g x = 0} := by
    ext ⟨T⟩; constructor
    · rintro ⟨S, ⟨hSM, hS0⟩, hST⟩
      have hEq : S = T := congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hST
      subst hEq
      refine ⟨⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM S, hSM⟩, ?_, rfl⟩
      change TauCeti.ContinuousLinearMapUltraweak.ofCLM ((σ ⟨S, hSM⟩ : N) : H₂ →L[ℂ] H₂) = 0
      rw [hS0]; rfl
    · rintro ⟨⟨⟨S⟩, hSM⟩, hS0, hST⟩
      have hEq : S = T := congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hST
      subst hEq
      refine ⟨S, ⟨hSM, Subtype.ext ?_⟩, rfl⟩
      exact congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hS0
  rw [himg]
  exact hdom_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hsub_closed

private lemma exists_approxUnit_cluster_proj_aux {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (ι : A → H₁ →L[ℂ] H₁)
    (hι_mul : ∀ x y : A, ι (x * y) = ι x * ι y) (hι_star : ∀ x : A, ι (star x) = star (ι x))
    (hι_norm : ∀ x : A, ‖ι x‖ = ‖x‖) (hι_cont : Continuous ι)
    (hι_uwt : IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' Set.range ι)) :
    ∃ e₀ : A, (∀ x : A, ι e₀ * ι x = ι x) ∧ star (ι e₀) = ι e₀ := by
  let l : Filter A := CStarAlgebra.approximateUnit A
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit A
  have : l.NeBot := hl.neBot
  let fWOT : A → (H₁ →WOT[ℂ] H₁) := fun e ↦ ContinuousLinearMapWOT.ofCLM (ι e)
  have hf_ball : Filter.map fWOT l ≤ 𝓟 (ContinuousLinearMapWOT.ofCLM ''
      Metric.closedBall (0 : H₁ →L[ℂ] H₁) 1) := by
    rw [le_principal_iff, Filter.mem_map]
    filter_upwards [hl.eventually_norm] with e he
    refine ⟨ι e, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, hι_norm]
    exact he
  have hcomp : IsCompact (ContinuousLinearMapWOT.ofCLM ''
      Metric.closedBall (0 : H₁ →L[ℂ] H₁) 1 : Set (H₁ →WOT[ℂ] H₁)) :=
    ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall 0 1
  obtain ⟨uWOT, ⟨e₀, -, rfl⟩, hcluster⟩ := hcomp.exists_clusterPt hf_ball
  let F : Filter A := l ⊓ comap fWOT (𝓝 (ContinuousLinearMapWOT.ofCLM e₀))
  have : F.NeBot := by
    rw [ClusterPt] at hcluster
    rw [← Filter.map_neBot_iff fWOT, Filter.push_pull, inf_comm]
    exact hcluster
  have hF_le : F ≤ l := inf_le_left
  have hF_wot : Tendsto fWOT F (𝓝 (ContinuousLinearMapWOT.ofCLM e₀)) :=
    tendsto_comap.mono_left inf_le_right
  have hF_norm : ∀ᶠ e in F, ‖ι e‖ ≤ 1 := by
    filter_upwards [hl.eventually_norm.filter_mono hF_le] with e he
    rwa [hι_norm]
  have hF_uwt : Tendsto (fun e : A ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (ι e)) F
      (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM e₀)) :=
    (TauCeti.ContinuousLinearMapUltraweak.tendsto_iff_tendsto_toWOT_of_eventually_norm_le
      hF_norm).mpr hF_wot
  have he₀_rng : e₀ ∈ Set.range ι := by
    have hmem : TauCeti.ContinuousLinearMapUltraweak.ofCLM e₀ ∈
        TauCeti.ContinuousLinearMapUltraweak.ofCLM '' Set.range ι :=
      hι_uwt.mem_of_tendsto hF_uwt (Eventually.of_forall fun e ↦ ⟨ι e, ⟨e, rfl⟩, rfl⟩)
    obtain ⟨T, hTJ, hTe⟩ := hmem
    have hEq : T = e₀ := congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hTe
    rwa [← hEq]
  obtain ⟨e₀', rfl⟩ := he₀_rng
  refine ⟨e₀', fun x ↦ ?_, ?_⟩
  · have hnorm_lim : Tendsto (fun e : A ↦ ι e * ι x) F (𝓝 (ι x)) :=
      ((hι_cont.tendsto x).comp ((hl.tendsto_mul_right x).mono_left hF_le)).congr fun e ↦
        hι_mul e x
    have hwot1 : Tendsto (fun e : A ↦ ContinuousLinearMapWOT.ofCLM (ι e * ι x)) F
        (𝓝 (ContinuousLinearMapWOT.ofCLM (ι x))) :=
      (ContinuousLinearMapWOT.continuous_ofCLM.tendsto (ι x)).comp hnorm_lim
    have hwot2 : Tendsto (fun e : A ↦ ContinuousLinearMapWOT.ofCLM (ι e * ι x)) F
        (𝓝 (ContinuousLinearMapWOT.ofCLM (ι e₀' * ι x))) :=
      ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun ξ η ↦
        (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hF_wot) (ι x ξ) η
    exact ContinuousLinearMapWOT.ofCLM_injective (tendsto_nhds_unique hwot2 hwot1)
  · have h1 : Tendsto (fun e : A ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (star (ι e))) F
        (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM (star (ι e₀')))) :=
      (continuous_star.tendsto (TauCeti.ContinuousLinearMapUltraweak.ofCLM (ι e₀'))).comp hF_uwt
    have h2 : Tendsto (fun e : A ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (star (ι e))) F
        (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM (ι e₀'))) := by
      refine hF_uwt.congr' ?_
      filter_upwards [hl.eventually_star_eq.filter_mono hF_le] with e he
      exact congrArg TauCeti.ContinuousLinearMapUltraweak.ofCLM
        ((hι_star e).symm.trans (congrArg ι he)).symm
    exact congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM (tendsto_nhds_unique h1 h2)

private lemma exists_approxUnit_cluster_proj {M : VonNeumannAlgebra H₁}
    (K : NonUnitalStarSubalgebra ℂ M)
    (hK_uwt : IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      {T : H₁ →L[ℂ] H₁ | ∃ hT : T ∈ M, (⟨T, hT⟩ : M) ∈ K})) :
    ∃ e₀ : K, (∀ x : K, (e₀.1 : H₁ →L[ℂ] H₁) * (x.1 : H₁ →L[ℂ] H₁) = (x.1 : H₁ →L[ℂ] H₁)) ∧
      star (e₀.1 : H₁ →L[ℂ] H₁) = (e₀.1 : H₁ →L[ℂ] H₁) := by
  have hK_closed : IsClosed (K : Set M) := by
    have hpre : (K : Set M) =
        (fun x : M ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (x : H₁ →L[ℂ] H₁)) ⁻¹'
          (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
            {T : H₁ →L[ℂ] H₁ | ∃ hT : T ∈ M, (⟨T, hT⟩ : M) ∈ K}) := by
      ext x; constructor
      · intro hx; exact ⟨x.1, ⟨x.2, hx⟩, rfl⟩
      · rintro ⟨T, ⟨hTM, hTK⟩, hxT⟩
        have hxEq : (⟨T, hTM⟩ : M) = x :=
          Subtype.ext (congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hxT)
        rwa [← hxEq]
    rw [hpre]
    exact hK_uwt.preimage
      (TauCeti.ContinuousLinearMapUltraweak.continuous_ofCLM.comp continuous_subtype_val)
  let _ : PartialOrder M := CStarAlgebra.spectralOrder M
  have _ : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
  let hCStar : NonUnitalCStarAlgebra K :=
    NonUnitalStarSubalgebra.nonUnitalCStarAlgebra K (h_closed := hK_closed)
  have hSOrdK : StarOrderedRing K := Subtype.starOrderedRing K (hs := hK_closed)
  have hrng : Set.range (fun x : K ↦ (x.1 : H₁ →L[ℂ] H₁)) =
      {T : H₁ →L[ℂ] H₁ | ∃ hT : T ∈ M, (⟨T, hT⟩ : M) ∈ K} := by
    ext T; constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1.2, x.2⟩
    · rintro ⟨hTM, hTK⟩; exact ⟨⟨⟨T, hTM⟩, hTK⟩, rfl⟩
  exact @exists_approxUnit_cluster_proj_aux _ _ _ _ K hCStar _ hSOrdK
    (fun x : K ↦ (x.1 : H₁ →L[ℂ] H₁)) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (continuous_subtype_val.comp continuous_subtype_val) (hrng.symm ▸ hK_uwt)

private lemma exists_central_kernel_projection_aux {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} (σ : M →ₗ[ℂ] N) (hcont : IsUltraweakContinuous σ)
    (hstar : ∀ a : M, σ (star a) = star (σ a))
    (hideal : ∀ a b : M, σ a = 0 → σ (a * b) = 0 ∧ σ (b * a) = 0) :
    ∃ z : H₁ →L[ℂ] H₁, z ∈ M.center ∧ IsStarProjection z ∧
      ∀ x : M, σ x = 0 ↔ z * x.1 = 0 := by
  let K : NonUnitalStarSubalgebra ℂ M := kernelNonUnitalStarSubalgebra σ hstar hideal
  obtain ⟨⟨⟨e₀, he₀M⟩, he₀σ⟩, he₀_mul, he₀_star⟩ :=
    exists_approxUnit_cluster_proj K (isClosed_ultraweak_kernel σ hcont)
  have he₀_proj : IsStarProjection e₀ := ⟨he₀_mul ⟨⟨e₀, he₀M⟩, he₀σ⟩, he₀_star⟩
  have hmul_e₀ (x : K) : (x.1 : H₁ →L[ℂ] H₁) * e₀ = (x.1 : H₁ →L[ℂ] H₁) := by
    simpa [star_mul, he₀_star] using congrArg star (he₀_mul (star x))
  have he₀_comm : e₀ ∈ M.commutant := by
    rw [mem_commutant_iff]; intro m hm
    let m' : M := ⟨m, hm⟩
    let me : K := ⟨m' * ⟨e₀, he₀M⟩, (hideal ⟨e₀, he₀M⟩ m' he₀σ).2⟩
    let em : K := ⟨⟨e₀, he₀M⟩ * m', (hideal ⟨e₀, he₀M⟩ m' he₀σ).1⟩
    calc m * e₀ = e₀ * (m * e₀) := (he₀_mul me).symm
      _ = (e₀ * m) * e₀ := by rw [mul_assoc]
      _ = e₀ * m := hmul_e₀ em
  refine ⟨1 - e₀, mem_center_iff.mpr ⟨sub_mem (one_mem M) he₀M,
      sub_mem (one_mem M.commutant) he₀_comm⟩,
    ⟨by change (1 - e₀) * (1 - e₀) = 1 - e₀
        simp only [sub_mul, mul_sub, one_mul, mul_one, he₀_proj.isIdempotentElem.eq, sub_self,
          sub_zero],
     by change star (1 - e₀) = 1 - e₀; rw [star_sub, star_one, he₀_star]⟩, fun x ↦ ?_⟩
  constructor
  · intro hx; rw [sub_mul, one_mul, he₀_mul ⟨x, hx⟩, sub_self]
  · intro hzx
    have he₀x : e₀ * x.1 = x.1 := (sub_eq_zero.mp (by simpa [sub_mul] using hzx)).symm
    have hEq : x = ⟨e₀, he₀M⟩ * x := Subtype.ext he₀x.symm
    rw [hEq]; exact (hideal ⟨e₀, he₀M⟩ x he₀σ).1

private noncomputable def rangeCornerStarSubalgebra {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} (σ : M →ₗ[ℂ] N)
    (hstar : ∀ a : M, σ (star a) = star (σ a))
    (hmul_range : ∀ a b : M, ∃ c : M, σ a * σ b = σ c)
    (hproj_one : IsStarProjection (σ 1))
    (habs : ∀ a : M, σ 1 * σ a = σ a ∧ σ a * σ 1 = σ a) :
    StarSubalgebra ℂ (cornerSubspace (σ 1 : H₂ →L[ℂ] H₂) →L[ℂ]
      cornerSubspace (σ 1 : H₂ →L[ℂ] H₂)) := by
  let E : H₂ →L[ℂ] H₂ := (σ 1 : H₂ →L[ℂ] H₂)
  have hE : IsStarProjection E := isStarProjection_coe hproj_one
  have hE_abs (a : M) : E * (σ a).1 = (σ a).1 ∧ (σ a).1 * E = (σ a).1 :=
    ⟨congrArg Subtype.val (habs a).1, congrArg Subtype.val (habs a).2⟩
  exact
    { carrier := {S | ∃ x : M, S = compressOp E (σ x : H₂ →L[ℂ] H₂)}
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        obtain ⟨c, hc⟩ := hmul_range a b
        refine ⟨c, ?_⟩
        apply Function.LeftInverse.injective (compressOp_liftCornerOp E)
        rw [liftCornerOp_mul, liftCornerOp_compressOp hE, liftCornerOp_compressOp hE,
          liftCornerOp_compressOp hE, (hE_abs a).1, (hE_abs a).2, (hE_abs b).1, (hE_abs b).2,
          (hE_abs c).1, (hE_abs c).2]
        exact congrArg Subtype.val hc
      one_mem' := ⟨1, (compressOp_self E).symm⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, by ext v; simp [compressOp_apply, map_add]⟩
      zero_mem' := ⟨0, by ext v; simp [compressOp_apply]⟩
      algebraMap_mem' := fun c ↦
        ⟨c • 1, by
          ext v
          change (c • v.1 : H₂) =
            ((cornerSubspace E).orthogonalProjectionOnto ((σ (c • 1)).1 v.1) : H₂)
          rw [map_smul]
          change (c • v.1 : H₂) =
            ((cornerSubspace E).orthogonalProjectionOnto (c • (E v.1)) : H₂)
          rw [mem_cornerSubspace_iff.mp v.2, map_smul,
            Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
          rfl⟩
      star_mem' := by
        rintro _ ⟨a, rfl⟩
        refine ⟨star a, ?_⟩
        apply Function.LeftInverse.injective (compressOp_liftCornerOp E)
        rw [liftCornerOp_star, liftCornerOp_compressOp hE, liftCornerOp_compressOp hE,
          (hE_abs a).1, (hE_abs a).2, (hE_abs (star a)).1, (hE_abs (star a)).2]
        exact (congrArg Subtype.val (hstar a)).symm }

private lemma isCompact_ultraweak_closedBall_vN {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) :
    IsCompact (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)) := by
  have hBall_wot : IsCompact (ContinuousLinearMapWOT.ofCLM ''
      ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1) : Set (H →WOT[ℂ] H)) := by
    have h1 : IsClosed (ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H))) := by
      rw [← M.centralizer_centralizer]
      exact (M : Set (H →L[ℂ] H)).centralizer.isClosed_image_ofCLM_centralizer
    rw [Set.image_inter ContinuousLinearMapWOT.ofCLM_injective]
    exact (ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall 0 1).inter_left h1
  let U : Set (TauCeti.ContinuousLinearMapUltraweak ℂ H H) :=
    TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)
  let g : U → (H →WOT[ℂ] H) := U.domRestrict fun A ↦ ContinuousLinearMapWOT.ofCLM A.toCLM
  have hind : IsInducing g :=
    TauCeti.ContinuousLinearMapUltraweak.isInducing_restrict_toWOT (C := 1)
      (by rintro _ ⟨S, ⟨_, hS⟩, rfl⟩; rwa [Metric.mem_closedBall, dist_zero_right] at hS)
  have hrange : Set.range g =
      ContinuousLinearMapWOT.ofCLM '' ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1) := by
    ext W; constructor
    · rintro ⟨⟨⟨S⟩, ⟨S', hS', hEq⟩⟩, rfl⟩
      have hSS : S' = S := congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hEq
      exact ⟨S, hSS ▸ hS', rfl⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM S, ⟨S, hS, rfl⟩⟩, rfl⟩
  have huniv : IsCompact (Set.univ : Set U) := by
    rw [hind.isCompact_iff, Set.image_univ, hrange]; exact hBall_wot
  simpa using huniv.image continuous_subtype_val

private lemma isClosed_ultraweak_of_isClosed_wot_closedBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R : StarSubalgebra ℂ (H →L[ℂ] H))
    (hball : IsClosed (ContinuousLinearMapWOT.ofCLM ''
      ((R : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1))) :
    IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' (R : Set (H →L[ℂ] H))) := by
  refine R.double_commutant_iff_isClosed_image_ultraweakOfCLM.mp ?_
  refine Set.Subset.antisymm (fun T hT ↦ ?_) Set.subset_centralizer_centralizer
  let r : ℝ := ‖T‖ + 1; have hr : 0 < r := by positivity
  let b : H →L[ℂ] H := ((r⁻¹ : ℝ) : ℂ) • T
  have hb_ball : b ∈ Metric.closedBall (0 : H →L[ℂ] H) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_of_pos hr]
    exact inv_mul_le_one_of_le₀ (by linarith) hr.le
  have hb_cc : b ∈ (R : Set (H →L[ℂ] H)).centralizer.centralizer := by
    intro C hC; simp only [b, mul_smul_comm, smul_mul_assoc, hT C hC]
  have hb_cl : ContinuousLinearMapWOT.ofCLM b ∈ closure (ContinuousLinearMapWOT.ofCLM ''
      ((R : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)) := by
    rw [R.closure_image_ofCLM_inter_closedBall]; exact ⟨b, ⟨hb_cc, hb_ball⟩, rfl⟩
  rw [hball.closure_eq] at hb_cl
  obtain ⟨b', ⟨hb'R, _⟩, hbb'⟩ := hb_cl
  have hbR : b ∈ R := ContinuousLinearMapWOT.ofCLM_injective hbb' ▸ hb'R
  have hT_eq : T = (r : ℂ) • b := by
    simp only [b, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one,
      one_smul]
  rw [hT_eq]; exact SMulMemClass.smul_mem (r : ℂ) hbR

private lemma isClosed_image_ultraweakOfCLM_aux {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} (σ : M →ₗ[ℂ] N) (hcont : IsUltraweakContinuous σ)
    (hstar : ∀ a : M, σ (star a) = star (σ a))
    (hideal : ∀ a b : M, σ a = 0 → σ (a * b) = 0 ∧ σ (b * a) = 0)
    (hmul_range : ∀ a b : M, ∃ c : M, σ a * σ b = σ c)
    (hproj_one : IsStarProjection (σ 1))
    (habs : ∀ a : M, σ 1 * σ a = σ a ∧ σ a * σ 1 = σ a)
    (hisom : ∀ {z : H₁ →L[ℂ] H₁} (hzM : z ∈ M) (hz : IsStarProjection z),
      Function.Injective (fun S : cornerVonNeumannAlgebra M hzM hz ↦ σ ⟨liftCornerOp z S.1, S.2⟩) →
      ∀ S : cornerVonNeumannAlgebra M hzM hz, ‖σ ⟨liftCornerOp z S.1, S.2⟩‖ = ‖S‖) :
    IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      {T : H₂ →L[ℂ] H₂ | ∃ x : M, T = (σ x : H₂ →L[ℂ] H₂)}) := by
  obtain ⟨z, hz_cent, hz_proj, hz_ker⟩ :=
    exists_central_kernel_projection_aux σ hcont hstar hideal
  have hzM : z ∈ M := (mem_center_iff.mp hz_cent).1
  let Mz := cornerVonNeumannAlgebra M hzM hz_proj
  let π : Mz → N := fun S ↦ σ ⟨liftCornerOp z S.1, S.2⟩
  have hπ_inj : Function.Injective π := by
    intro S₁ S₂ hS
    have hdiff : σ (⟨liftCornerOp z S₁.1, S₁.2⟩ - ⟨liftCornerOp z S₂.1, S₂.2⟩) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr hS
    have h0 := (hz_ker _).mp hdiff
    change z * (liftCornerOp z S₁.1 - liftCornerOp z S₂.1) = 0 at h0
    rw [mul_sub, (mul_liftCornerOp_eq hz_proj S₁.1).1, (mul_liftCornerOp_eq hz_proj S₂.1).1,
      sub_eq_zero] at h0
    exact Subtype.ext (Function.LeftInverse.injective (compressOp_liftCornerOp z) h0)
  have hπ_norm (S : Mz) : ‖π S‖ = ‖S‖ := hisom hzM hz_proj hπ_inj S
  have hπ_range (x : M) : ∃ S : Mz, π S = σ x := by
    refine ⟨⟨compressOp z x.1, compressOp_mem_cornerVonNeumannAlgebra hzM hz_proj x.2⟩, ?_⟩
    apply sub_eq_zero.mp; rw [← map_sub, hz_ker]
    change z * (liftCornerOp z (compressOp z x.1) - x.1) = 0
    rw [liftCornerOp_compressOp hz_proj, mul_sub]
    calc z * (z * x.1 * z) - z * x.1
      _ = (z * z) * x.1 * z - z * x.1 := by simp only [mul_assoc]
      _ = z * x.1 * z - z * x.1 := by rw [hz_proj.isIdempotentElem.eq]
      _ = (z * z) * x.1 - z * x.1 := by
          rw [mul_assoc, ← mul_comm_of_mem_center hz_cent x.2, ← mul_assoc]
      _ = 0 := by rw [hz_proj.isIdempotentElem.eq, sub_self]
  have hπ_uwt : IsUltraweakContinuous π := by
    rw [isUltraweakContinuous_iff] at hcont ⊢
    let liftMap :
        {A : TauCeti.ContinuousLinearMapUltraweak ℂ (cornerSubspace z) (cornerSubspace z) //
          A.toCLM ∈ Mz} →
        {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₁ H₁ // A.toCLM ∈ M} :=
      fun A ↦ ⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM (liftCornerOp z A.1.toCLM), A.2⟩
    have hlift_cont : Continuous liftMap :=
      ((continuous_ultraweak_liftCornerOp z).comp continuous_subtype_val).subtype_mk fun A ↦ A.2
    exact hcont.comp hlift_cont
  let E : H₂ →L[ℂ] H₂ := (σ 1 : H₂ →L[ℂ] H₂)
  have hE : IsStarProjection E := isStarProjection_coe hproj_one
  have hE_abs (a : M) : E * (σ a).1 = (σ a).1 ∧ (σ a).1 * E = (σ a).1 :=
    ⟨congrArg Subtype.val (habs a).1, congrArg Subtype.val (habs a).2⟩
  let R := rangeCornerStarSubalgebra σ hstar hmul_range hproj_one habs
  have hmemR (S : cornerSubspace E →L[ℂ] cornerSubspace E) :
      S ∈ R ↔ ∃ x : M, S = compressOp E (σ x : H₂ →L[ℂ] H₂) := Iff.rfl
  let U_Mz : Set (TauCeti.ContinuousLinearMapUltraweak ℂ (cornerSubspace z) (cornerSubspace z)) :=
    TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      ((Mz : Set (cornerSubspace z →L[ℂ] cornerSubspace z)) ∩ Metric.closedBall 0 1)
  have hU_Mz_compact : IsCompact U_Mz := isCompact_ultraweak_closedBall_vN Mz
  let φ : {A : TauCeti.ContinuousLinearMapUltraweak ℂ (cornerSubspace z) (cornerSubspace z) //
      A.toCLM ∈ Mz} → (cornerSubspace E →WOT[ℂ] cornerSubspace E) :=
    fun A ↦ ContinuousLinearMapWOT.ofCLM (compressOp E (π ⟨A.1.toCLM, A.2⟩ : H₂ →L[ℂ] H₂))
  have hφ_cont : Continuous φ :=
    TauCeti.ContinuousLinearMapUltraweak.continuous_toWOT.comp
      ((continuous_ultraweak_compressOp E).comp hπ_uwt)
  let K_sub :
      Set {A : TauCeti.ContinuousLinearMapUltraweak ℂ (cornerSubspace z) (cornerSubspace z) //
        A.toCLM ∈ Mz} := {A | A.1 ∈ U_Mz}
  have hK_compact : IsCompact K_sub := by
    rw [Subtype.isCompact_iff]
    convert hU_Mz_compact using 1
    ext A; simp only [Set.mem_image, K_sub, Set.mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨B, _, hB, rfl⟩; exact hB
    · rintro ⟨S, ⟨hSM, hSb⟩, rfl⟩; exact ⟨_, hSM, ⟨S, ⟨hSM, hSb⟩, rfl⟩, rfl⟩
  have hnorm_c (x : M) : ‖compressOp E (σ x : H₂ →L[ℂ] H₂)‖ = ‖(σ x : H₂ →L[ℂ] H₂)‖ := by
    have h1 : ‖liftCornerOp E (compressOp E (σ x : H₂ →L[ℂ] H₂))‖ =
        ‖compressOp E (σ x : H₂ →L[ℂ] H₂)‖ := norm_liftCornerOp_eq E _
    have h2 : liftCornerOp E (compressOp E (σ x : H₂ →L[ℂ] H₂)) = (σ x : H₂ →L[ℂ] H₂) := by
      rw [liftCornerOp_compressOp hE, (hE_abs x).1, (hE_abs x).2]
    exact h1.symm.trans (congrArg norm h2)
  have hR_ball_img : φ '' K_sub = ContinuousLinearMapWOT.ofCLM ''
      ((R : Set (cornerSubspace E →L[ℂ] cornerSubspace E)) ∩ Metric.closedBall 0 1) := by
    ext W; constructor
    · rintro ⟨⟨⟨S⟩, hSM⟩, ⟨S', ⟨hS'M, hS'b⟩, hEq⟩, rfl⟩
      have hSS : S' = S := congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hEq
      subst hSS
      refine ⟨compressOp E (π ⟨S', hSM⟩ : H₂ →L[ℂ] H₂), ⟨⟨⟨liftCornerOp z S', hSM⟩, rfl⟩, ?_⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hS'b ⊢
      exact (hnorm_c ⟨liftCornerOp z S', hSM⟩).trans_le ((hπ_norm ⟨S', hSM⟩).trans_le hS'b)
    · rintro ⟨T, ⟨hTR, hTb⟩, rfl⟩
      obtain ⟨x, rfl⟩ := (hmemR T).mp hTR
      obtain ⟨S, hSx⟩ := hπ_range x
      refine ⟨⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM S.1, S.2⟩,
        ⟨S.1, ⟨S.2, ?_⟩, rfl⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right] at hTb ⊢
        have hnormS : ‖S.1‖ = ‖(σ x : H₂ →L[ℂ] H₂)‖ := by
          simpa [hSx] using (hπ_norm S).symm
        exact (hnormS.trans (hnorm_c x).symm).trans_le hTb
      · simp [φ, hSx]
  have hR_uwt_closed : IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      (R : Set (cornerSubspace E →L[ℂ] cornerSubspace E))) :=
    isClosed_ultraweak_of_isClosed_wot_closedBall R
      (hR_ball_img ▸ (hK_compact.image hφ_cont).isClosed)
  let uE : TauCeti.ContinuousLinearMapUltraweak ℂ H₂ H₂ :=
    TauCeti.ContinuousLinearMapUltraweak.ofCLM E
  have hEq_set : TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      {T : H₂ →L[ℂ] H₂ | ∃ x : M, T = (σ x : H₂ →L[ℂ] H₂)} =
      {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₂ H₂ | uE * A * uE = A} ∩
      (fun A : TauCeti.ContinuousLinearMapUltraweak ℂ H₂ H₂ ↦
        TauCeti.ContinuousLinearMapUltraweak.ofCLM (compressOp E A.toCLM)) ⁻¹'
        (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
          (R : Set (cornerSubspace E →L[ℂ] cornerSubspace E))) := by
    ext ⟨T⟩; constructor
    · rintro ⟨T', ⟨x, rfl⟩, hEq⟩
      have hTT : (σ x : H₂ →L[ℂ] H₂) = T :=
        congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hEq
      subst hTT
      refine ⟨?_, ⟨compressOp E (σ x : H₂ →L[ℂ] H₂), (hmemR _).mpr ⟨x, rfl⟩, rfl⟩⟩
      ext : 1
      change E * (σ x).1 * E = (σ x).1
      rw [(hE_abs x).1, (hE_abs x).2]
    · rintro ⟨hETE, ⟨S, hSR, hST⟩⟩
      obtain ⟨x, rfl⟩ := (hmemR S).mp hSR
      have hcomp_eq : compressOp E (σ x : H₂ →L[ℂ] H₂) = compressOp E T :=
        congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hST
      have hETE' : E * T * E = T := congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hETE
      have hT_eq : (σ x : H₂ →L[ℂ] H₂) = T := by
        have hlift := congrArg (liftCornerOp E) hcomp_eq
        rw [liftCornerOp_compressOp hE, liftCornerOp_compressOp hE, hETE',
          (hE_abs x).1, (hE_abs x).2] at hlift
        exact hlift
      exact ⟨T, ⟨x, hT_eq.symm⟩, rfl⟩
  rw [hEq_set]
  exact (isClosed_eq ((continuous_mul_const uE).comp (continuous_const_mul uE)) continuous_id).inter
    (hR_uwt_closed.preimage (continuous_ultraweak_compressOp E))

/-- Every ultraweakly continuous non-unital $*$-homomorphism $\sigma$ between concrete von Neumann
algebras has a central support projection $z \in Z(M)$ (whose complement $1 - z$ is the central
projection of $\ker(\sigma)$) satisfying $\sigma(x) = 0 \iff z x = 0$ for all $x \in M$. -/
theorem IsNonUnitalStarHom.exists_central_kernel_projection {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {σ : M →ₗ[ℂ] N} (hσ : IsNonUnitalStarHom σ)
    (hcont : IsUltraweakContinuous σ) :
    ∃ z : H₁ →L[ℂ] H₁, z ∈ M.center ∧ IsStarProjection z ∧ ∀ x : M, σ x = 0 ↔ z * x.1 = 0 :=
  exists_central_kernel_projection_aux σ hcont hσ.1 fun a b ha ↦
    ⟨by rw [hσ.2, ha, zero_mul], by rw [hσ.2, ha, mul_zero]⟩

/-- Every ultraweakly continuous non-unital $*$-anti-homomorphism $\sigma$ between concrete von
Neumann algebras has a central support projection $z \in Z(M)$ (whose complement $1 - z$ is the
central projection of $\ker(\sigma)$) satisfying $\sigma(x) = 0 \iff z x = 0$ for all $x \in M$. -/
theorem IsNonUnitalStarAntiHom.exists_central_kernel_projection {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {σ : M →ₗ[ℂ] N} (hσ : IsNonUnitalStarAntiHom σ)
    (hcont : IsUltraweakContinuous σ) :
    ∃ z : H₁ →L[ℂ] H₁, z ∈ M.center ∧ IsStarProjection z ∧ ∀ x : M, σ x = 0 ↔ z * x.1 = 0 :=
  exists_central_kernel_projection_aux σ hcont hσ.1 fun a b ha ↦
    ⟨by rw [hσ.2, ha, mul_zero], by rw [hσ.2, ha, zero_mul]⟩

private noncomputable def cornerLiftLinearMap {M : VonNeumannAlgebra H₁}
    {z : H₁ →L[ℂ] H₁} (hzM : z ∈ M) (hz : IsStarProjection z) :
    cornerVonNeumannAlgebra M hzM hz →ₗ[ℂ] M where
  toFun S := ⟨liftCornerOp z S.1, S.2⟩
  map_add' x y := Subtype.ext (liftCornerOp_add z x.1 y.1)
  map_smul' c x := Subtype.ext (liftCornerOp_smul z c x.1)

/-- **Kadison–Ringrose Prop. 7.1.15 ($*$-homomorphism case):** the image of any ultraweakly
continuous non-unital $*$-homomorphism between concrete von Neumann algebras is ultraweakly
closed. -/
theorem IsNonUnitalStarHom.isClosed_image_ultraweakOfCLM {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {σ : M →ₗ[ℂ] N} (hσ : IsNonUnitalStarHom σ)
    (hcont : IsUltraweakContinuous σ) :
    IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      {T : H₂ →L[ℂ] H₂ | ∃ x : M, T = (σ x : H₂ →L[ℂ] H₂)}) :=
  isClosed_image_ultraweakOfCLM_aux σ hcont hσ.1
    (fun a b ha ↦ ⟨by rw [hσ.2, ha, zero_mul], by rw [hσ.2, ha, mul_zero]⟩)
    (fun a b ↦ ⟨a * b, (hσ.2 a b).symm⟩)
    hσ.isJordanStarHom.map_one_isStarProjection
    (fun a ↦ ⟨hσ.isJordanStarHom.map_one_mul a, hσ.isJordanStarHom.mul_map_one a⟩)
    (fun {z} hzM hz hinj S ↦ by
      let π : cornerVonNeumannAlgebra M hzM hz →ₗ[ℂ] N := σ.comp (cornerLiftLinearMap hzM hz)
      have hπ : IsNonUnitalStarHom π :=
        ⟨fun a ↦ by
            change σ ⟨liftCornerOp z (star a).1, _⟩ = star (σ ⟨liftCornerOp z a.1, a.2⟩)
            have hst : (⟨liftCornerOp z (star a).1, (star a).2⟩ : M) =
                star ⟨liftCornerOp z a.1, a.2⟩ := Subtype.ext (liftCornerOp_star z a.1)
            rw [hst, hσ.1],
          fun a b ↦ by
            change σ ⟨liftCornerOp z (a * b).1, _⟩ =
              σ ⟨liftCornerOp z a.1, a.2⟩ * σ ⟨liftCornerOp z b.1, b.2⟩
            have hml : (⟨liftCornerOp z (a * b).1, (a * b).2⟩ : M) =
                ⟨liftCornerOp z a.1, a.2⟩ * ⟨liftCornerOp z b.1, b.2⟩ :=
              Subtype.ext (liftCornerOp_mul z a.1 b.1)
            rw [hml, hσ.2]⟩
      exact hπ.norm_map_eq hinj S)

/-- **Kadison–Ringrose Prop. 7.1.15 ($*$-anti-homomorphism case):** the image of any ultraweakly
continuous non-unital $*$-anti-homomorphism between concrete von Neumann algebras is ultraweakly
closed. -/
theorem IsNonUnitalStarAntiHom.isClosed_image_ultraweakOfCLM {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {σ : M →ₗ[ℂ] N} (hσ : IsNonUnitalStarAntiHom σ)
    (hcont : IsUltraweakContinuous σ) :
    IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      {T : H₂ →L[ℂ] H₂ | ∃ x : M, T = (σ x : H₂ →L[ℂ] H₂)}) :=
  isClosed_image_ultraweakOfCLM_aux σ hcont hσ.1
    (fun a b ha ↦ ⟨by rw [hσ.2, ha, mul_zero], by rw [hσ.2, ha, zero_mul]⟩)
    (fun a b ↦ ⟨b * a, (hσ.2 b a).symm⟩)
    hσ.isJordanStarHom.map_one_isStarProjection
    (fun a ↦ ⟨hσ.isJordanStarHom.map_one_mul a, hσ.isJordanStarHom.mul_map_one a⟩)
    (fun {z} hzM hz hinj S ↦ by
      let π : cornerVonNeumannAlgebra M hzM hz →ₗ[ℂ] N := σ.comp (cornerLiftLinearMap hzM hz)
      have hπ : IsNonUnitalStarAntiHom π :=
        ⟨fun a ↦ by
            change σ ⟨liftCornerOp z (star a).1, _⟩ = star (σ ⟨liftCornerOp z a.1, a.2⟩)
            have hst : (⟨liftCornerOp z (star a).1, (star a).2⟩ : M) =
                star ⟨liftCornerOp z a.1, a.2⟩ := Subtype.ext (liftCornerOp_star z a.1)
            rw [hst, hσ.1],
          fun a b ↦ by
            change σ ⟨liftCornerOp z (a * b).1, _⟩ =
              σ ⟨liftCornerOp z b.1, b.2⟩ * σ ⟨liftCornerOp z a.1, a.2⟩
            have hml : (⟨liftCornerOp z (a * b).1, (a * b).2⟩ : M) =
                ⟨liftCornerOp z a.1, a.2⟩ * ⟨liftCornerOp z b.1, b.2⟩ :=
              Subtype.ext (liftCornerOp_mul z a.1 b.1)
            rw [hml, hσ.2]⟩
      exact hπ.norm_map_eq hinj S)

/-- For an ultraweakly continuous non-unital $*$-homomorphism $\sigma_1$ and $*$-anti-homomorphism
$\sigma_2$ with orthogonal units $\sigma_1(1)\sigma_2(1) = 0 = \sigma_2(1)\sigma_1(1)$, the
combined image $\{\sigma_1(x) + \sigma_2(y) \mid x, y \in M\}$ is ultraweakly closed in
$\mathcal{B}(H_2)$. -/
theorem isClosed_image_ultraweakOfCLM_add_of_mul_eq_zero {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {σ₁ σ₂ : M →ₗ[ℂ] N}
    (hσ₁ : IsNonUnitalStarHom σ₁) (hσ₂ : IsNonUnitalStarAntiHom σ₂)
    (hc₁ : IsUltraweakContinuous σ₁) (hc₂ : IsUltraweakContinuous σ₂)
    (horth12 : σ₁ 1 * σ₂ 1 = 0) (horth21 : σ₂ 1 * σ₁ 1 = 0) :
    IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      {T : H₂ →L[ℂ] H₂ | ∃ x y : M, T = ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂)}) := by
  let E₁ : H₂ →L[ℂ] H₂ := (σ₁ 1 : H₂ →L[ℂ] H₂)
  let E₂ : H₂ →L[ℂ] H₂ := (σ₂ 1 : H₂ →L[ℂ] H₂)
  have h12 : E₁ * E₂ = 0 := congrArg Subtype.val horth12
  have h21 : E₂ * E₁ = 0 := congrArg Subtype.val horth21
  have h1_abs (x : M) : E₁ * (σ₁ x).1 = (σ₁ x).1 ∧ (σ₁ x).1 * E₁ = (σ₁ x).1 :=
    ⟨congrArg Subtype.val (hσ₁.isJordanStarHom.map_one_mul x),
     congrArg Subtype.val (hσ₁.isJordanStarHom.mul_map_one x)⟩
  have h2_abs (y : M) : E₂ * (σ₂ y).1 = (σ₂ y).1 ∧ (σ₂ y).1 * E₂ = (σ₂ y).1 :=
    ⟨congrArg Subtype.val (hσ₂.isJordanStarHom.map_one_mul y),
     congrArg Subtype.val (hσ₂.isJordanStarHom.mul_map_one y)⟩
  have h12_kill (y : M) : E₁ * (σ₂ y).1 = 0 := by
    rw [← (h2_abs y).1, ← mul_assoc, h12, zero_mul]
  have h21_kill (x : M) : E₂ * (σ₁ x).1 = 0 := by
    rw [← (h1_abs x).1, ← mul_assoc, h21, zero_mul]
  let S₁ := TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
    {T : H₂ →L[ℂ] H₂ | ∃ x : M, T = (σ₁ x : H₂ →L[ℂ] H₂)}
  let S₂ := TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
    {T : H₂ →L[ℂ] H₂ | ∃ y : M, T = (σ₂ y : H₂ →L[ℂ] H₂)}
  have hS₁ : IsClosed S₁ := hσ₁.isClosed_image_ultraweakOfCLM hc₁
  have hS₂ : IsClosed S₂ := hσ₂.isClosed_image_ultraweakOfCLM hc₂
  let u₁ := TauCeti.ContinuousLinearMapUltraweak.ofCLM E₁
  let u₂ := TauCeti.ContinuousLinearMapUltraweak.ofCLM E₂
  have hEq : TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      {T : H₂ →L[ℂ] H₂ | ∃ x y : M, T = ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂)} =
      ((fun A ↦ u₁ * A) ⁻¹' S₁) ∩ ((fun A ↦ u₂ * A) ⁻¹' S₂) ∩
      {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₂ H₂ | u₁ * A + u₂ * A = A} := by
    ext ⟨T⟩; constructor
    · rintro ⟨T', ⟨x, y, rfl⟩, hEq⟩
      have hTT : ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂) = T :=
        congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hEq
      subst hTT
      have hE1T : E₁ * ((σ₁ x).1 + (σ₂ y).1) = (σ₁ x).1 := by
        rw [mul_add, (h1_abs x).1, h12_kill y, add_zero]
      have hE2T : E₂ * ((σ₁ x).1 + (σ₂ y).1) = (σ₂ y).1 := by
        rw [mul_add, h21_kill x, (h2_abs y).1, zero_add]
      refine ⟨⟨⟨(σ₁ x).1, ⟨x, rfl⟩, ?_⟩, ⟨(σ₂ y).1, ⟨y, rfl⟩, ?_⟩⟩, ?_⟩
      · ext : 1; exact hE1T.symm
      · ext : 1; exact hE2T.symm
      · ext : 1; change E₁ * ((σ₁ x).1 + (σ₂ y).1) + E₂ * ((σ₁ x).1 + (σ₂ y).1) = _
        rw [hE1T, hE2T]; rfl
    · rintro ⟨⟨⟨T₁, ⟨x, rfl⟩, h1⟩, ⟨T₂, ⟨y, rfl⟩, h2⟩⟩, hsum⟩
      have h1' : (σ₁ x).1 = E₁ * T := congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM h1
      have h2' : (σ₂ y).1 = E₂ * T := congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM h2
      have hsum' : E₁ * T + E₂ * T = T := congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hsum
      exact ⟨T, ⟨x, y, by change T = (σ₁ x).1 + (σ₂ y).1; rw [h1', h2', hsum']⟩, rfl⟩
  rw [hEq]
  exact ((hS₁.preimage (continuous_const_mul u₁)).inter
    (hS₂.preimage (continuous_const_mul u₂))).inter
    (isClosed_eq ((continuous_const_mul u₁).add (continuous_const_mul u₂)) continuous_id)

private noncomputable def cornerStarSubalgebra_of_hom_add_antiHom {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {σ₁ σ₂ : M →ₗ[ℂ] N}
    (hσ₁ : IsNonUnitalStarHom σ₁) (hσ₂ : IsNonUnitalStarAntiHom σ₂)
    (horth12 : σ₁ 1 * σ₂ 1 = 0) (horth21 : σ₂ 1 * σ₁ 1 = 0) :
    StarSubalgebra ℂ (cornerSubspace ((σ₁ 1 + σ₂ 1 : N) : H₂ →L[ℂ] H₂) →L[ℂ]
      cornerSubspace ((σ₁ 1 + σ₂ 1 : N) : H₂ →L[ℂ] H₂)) := by
  let E : H₂ →L[ℂ] H₂ := ((σ₁ 1 + σ₂ 1 : N) : H₂ →L[ℂ] H₂)
  have hE1 := hσ₁.isJordanStarHom.map_one_isStarProjection
  have hE2 := hσ₂.isJordanStarHom.map_one_isStarProjection
  have hE_proj_N : IsStarProjection (σ₁ 1 + σ₂ 1) :=
    ⟨by change (σ₁ 1 + σ₂ 1) * (σ₁ 1 + σ₂ 1) = σ₁ 1 + σ₂ 1
        rw [add_mul, mul_add, mul_add, hE1.isIdempotentElem.eq, hE2.isIdempotentElem.eq, horth12,
          horth21, add_zero, zero_add],
     by change star (σ₁ 1 + σ₂ 1) = σ₁ 1 + σ₂ 1
        rw [star_add, hE1.isSelfAdjoint.star_eq, hE2.isSelfAdjoint.star_eq]⟩
  have hE : IsStarProjection E := isStarProjection_coe hE_proj_N
  have h12_kill (x y : M) : σ₁ x * σ₂ y = 0 := by
    rw [← hσ₁.isJordanStarHom.mul_map_one x, ← hσ₂.isJordanStarHom.map_one_mul y,
      mul_assoc (σ₁ x), ← mul_assoc (σ₁ 1), horth12, zero_mul, mul_zero]
  have h21_kill (x y : M) : σ₂ y * σ₁ x = 0 := by
    rw [← hσ₂.isJordanStarHom.mul_map_one y, ← hσ₁.isJordanStarHom.map_one_mul x,
      mul_assoc (σ₂ y), ← mul_assoc (σ₂ 1), horth21, zero_mul, mul_zero]
  have hE_abs (x y : M) :
      E * ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂) = ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂) ∧
      ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂) * E = ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂) := by
    have hL : (σ₁ 1 + σ₂ 1) * (σ₁ x + σ₂ y) = σ₁ x + σ₂ y := by
      rw [add_mul, mul_add, mul_add, hσ₁.isJordanStarHom.map_one_mul, h12_kill, h21_kill,
        hσ₂.isJordanStarHom.map_one_mul, add_zero, zero_add]
    have hR : (σ₁ x + σ₂ y) * (σ₁ 1 + σ₂ 1) = σ₁ x + σ₂ y := by
      rw [add_mul, mul_add, mul_add, hσ₁.isJordanStarHom.mul_map_one, h12_kill, h21_kill,
        hσ₂.isJordanStarHom.mul_map_one, add_zero, zero_add]
    exact ⟨congrArg Subtype.val hL, congrArg Subtype.val hR⟩
  exact
    { carrier := {T | ∃ x y : M, T = compressOp E ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂)}
      mul_mem' := by
        rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
        refine ⟨x₁ * x₂, y₂ * y₁, ?_⟩
        apply Function.LeftInverse.injective (compressOp_liftCornerOp E)
        rw [liftCornerOp_mul, liftCornerOp_compressOp hE, liftCornerOp_compressOp hE,
          liftCornerOp_compressOp hE, (hE_abs x₁ y₁).1, (hE_abs x₁ y₁).2, (hE_abs x₂ y₂).1,
          (hE_abs x₂ y₂).2, (hE_abs (x₁ * x₂) (y₂ * y₁)).1, (hE_abs (x₁ * x₂) (y₂ * y₁)).2]
        have hprod : (σ₁ x₁ + σ₂ y₁) * (σ₁ x₂ + σ₂ y₂) = σ₁ (x₁ * x₂) + σ₂ (y₂ * y₁) := by
          rw [add_mul, mul_add, mul_add, h12_kill, h21_kill, add_zero, zero_add, hσ₁.2, hσ₂.2]
        exact congrArg Subtype.val hprod
      one_mem' := ⟨1, 1, (compressOp_self E).symm⟩
      add_mem' := by
        rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
        refine ⟨x₁ + x₂, y₁ + y₂, ?_⟩
        ext v; simp [compressOp_apply, map_add]; abel
      zero_mem' := ⟨0, 0, by ext v; simp [compressOp_apply]⟩
      algebraMap_mem' := fun c ↦
        ⟨c • 1, c • 1, by
          ext v
          change (c • v.1 : H₂) =
            ((cornerSubspace E).orthogonalProjectionOnto ((σ₁ (c • 1) + σ₂ (c • 1)).1 v.1) : H₂)
          rw [map_smul, map_smul, ← smul_add]
          change (c • v.1 : H₂) =
            ((cornerSubspace E).orthogonalProjectionOnto (c • (E v.1)) : H₂)
          rw [mem_cornerSubspace_iff.mp v.2, map_smul,
            Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
          rfl⟩
      star_mem' := by
        rintro _ ⟨x, y, rfl⟩
        refine ⟨star x, star y, ?_⟩
        apply Function.LeftInverse.injective (compressOp_liftCornerOp E)
        rw [liftCornerOp_star, liftCornerOp_compressOp hE, liftCornerOp_compressOp hE,
          (hE_abs x y).1, (hE_abs x y).2, (hE_abs (star x) (star y)).1,
          (hE_abs (star x) (star y)).2]
        have hst : star (σ₁ x + σ₂ y) = σ₁ (star x) + σ₂ (star y) := by
          rw [star_add, hσ₁.1, hσ₂.1]
        exact congrArg Subtype.val hst }

/-- When $\sigma_1$ (non-unital $*$-homomorphism) and $\sigma_2$ (non-unital $*$-anti-homomorphism)
are ultraweakly continuous with orthogonal units $E_1 = \sigma_1(1)$, $E_2 = \sigma_2(1)$, the
compressed sum algebra $\{\sigma_1(x) + \sigma_2(y) \mid x, y \in M\}$ on
`cornerSubspace (E₁ + E₂).1` is a concrete von Neumann algebra. -/
noncomputable def cornerVonNeumannAlgebraOfHomAddAntiHom {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {σ₁ σ₂ : M →ₗ[ℂ] N}
    (hσ₁ : IsNonUnitalStarHom σ₁) (hσ₂ : IsNonUnitalStarAntiHom σ₂)
    (hc₁ : IsUltraweakContinuous σ₁) (hc₂ : IsUltraweakContinuous σ₂)
    (horth12 : σ₁ 1 * σ₂ 1 = 0) (horth21 : σ₂ 1 * σ₁ 1 = 0) :
    VonNeumannAlgebra (cornerSubspace ((σ₁ 1 + σ₂ 1 : N) : H₂ →L[ℂ] H₂)) where
  toStarSubalgebra := cornerStarSubalgebra_of_hom_add_antiHom hσ₁ hσ₂ horth12 horth21
  centralizer_centralizer' := by
    let E : H₂ →L[ℂ] H₂ := ((σ₁ 1 + σ₂ 1 : N) : H₂ →L[ℂ] H₂)
    have hE1 := hσ₁.isJordanStarHom.map_one_isStarProjection
    have hE2 := hσ₂.isJordanStarHom.map_one_isStarProjection
    have hE_proj_N : IsStarProjection (σ₁ 1 + σ₂ 1) :=
      ⟨by change (σ₁ 1 + σ₂ 1) * (σ₁ 1 + σ₂ 1) = σ₁ 1 + σ₂ 1
          rw [add_mul, mul_add, mul_add, hE1.isIdempotentElem.eq, hE2.isIdempotentElem.eq, horth12,
            horth21, add_zero, zero_add],
       by change star (σ₁ 1 + σ₂ 1) = σ₁ 1 + σ₂ 1
          rw [star_add, hE1.isSelfAdjoint.star_eq, hE2.isSelfAdjoint.star_eq]⟩
    have hE : IsStarProjection E := isStarProjection_coe hE_proj_N
    have h12_kill (x y : M) : σ₁ x * σ₂ y = 0 := by
      rw [← hσ₁.isJordanStarHom.mul_map_one x, ← hσ₂.isJordanStarHom.map_one_mul y,
        mul_assoc (σ₁ x), ← mul_assoc (σ₁ 1), horth12, zero_mul, mul_zero]
    have h21_kill (x y : M) : σ₂ y * σ₁ x = 0 := by
      rw [← hσ₂.isJordanStarHom.mul_map_one y, ← hσ₁.isJordanStarHom.map_one_mul x,
        mul_assoc (σ₂ y), ← mul_assoc (σ₂ 1), horth21, zero_mul, mul_zero]
    have hE_abs (x y : M) :
        E * ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂) = ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂) ∧
        ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂) * E = ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂) := by
      have hL : (σ₁ 1 + σ₂ 1) * (σ₁ x + σ₂ y) = σ₁ x + σ₂ y := by
        rw [add_mul, mul_add, mul_add, hσ₁.isJordanStarHom.map_one_mul, h12_kill, h21_kill,
          hσ₂.isJordanStarHom.map_one_mul, add_zero, zero_add]
      have hR : (σ₁ x + σ₂ y) * (σ₁ 1 + σ₂ 1) = σ₁ x + σ₂ y := by
        rw [add_mul, mul_add, mul_add, hσ₁.isJordanStarHom.mul_map_one, h12_kill, h21_kill,
          hσ₂.isJordanStarHom.mul_map_one, add_zero, zero_add]
      exact ⟨congrArg Subtype.val hL, congrArg Subtype.val hR⟩
    let S := cornerStarSubalgebra_of_hom_add_antiHom hσ₁ hσ₂ horth12 horth21
    have hS_closed : IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
        (S : Set (cornerSubspace E →L[ℂ] cornerSubspace E))) := by
      have hBig := isClosed_image_ultraweakOfCLM_add_of_mul_eq_zero hσ₁ hσ₂ hc₁ hc₂ horth12 horth21
      have hpre : TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
          (S : Set (cornerSubspace E →L[ℂ] cornerSubspace E)) =
          (fun A : TauCeti.ContinuousLinearMapUltraweak ℂ (cornerSubspace E) (cornerSubspace E) ↦
            TauCeti.ContinuousLinearMapUltraweak.ofCLM (liftCornerOp E A.toCLM)) ⁻¹'
            (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
              {T : H₂ →L[ℂ] H₂ | ∃ x y : M, T = ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂)}) := by
        ext ⟨A⟩; constructor
        · rintro ⟨A', ⟨x, y, rfl⟩, hEq⟩
          have hAA : compressOp E ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂) = A :=
            congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hEq
          subst hAA
          refine ⟨((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂), ⟨x, y, rfl⟩, ?_⟩
          ext : 1; change ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂) = liftCornerOp E (compressOp E _)
          rw [liftCornerOp_compressOp hE, (hE_abs x y).1, (hE_abs x y).2]
        · rintro ⟨T, ⟨x, y, rfl⟩, hEq⟩
          have hlift : ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂) = liftCornerOp E A :=
            congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hEq
          refine ⟨A, ⟨x, y, ?_⟩, rfl⟩
          rw [hlift, compressOp_liftCornerOp]
      rw [hpre]
      exact hBig.preimage (continuous_ultraweak_liftCornerOp E)
    exact S.double_commutant_iff_isClosed_image_ultraweakOfCLM.mpr hS_closed

/-- Membership in `cornerVonNeumannAlgebraOfHomAddAntiHom`. -/
theorem mem_cornerVonNeumannAlgebraOfHomAddAntiHom_iff {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {σ₁ σ₂ : M →ₗ[ℂ] N}
    (hσ₁ : IsNonUnitalStarHom σ₁) (hσ₂ : IsNonUnitalStarAntiHom σ₂)
    (hc₁ : IsUltraweakContinuous σ₁) (hc₂ : IsUltraweakContinuous σ₂)
    (horth12 : σ₁ 1 * σ₂ 1 = 0) (horth21 : σ₂ 1 * σ₁ 1 = 0)
    {T : cornerSubspace ((σ₁ 1 + σ₂ 1 : N) : H₂ →L[ℂ] H₂) →L[ℂ]
      cornerSubspace ((σ₁ 1 + σ₂ 1 : N) : H₂ →L[ℂ] H₂)} :
    T ∈ cornerVonNeumannAlgebraOfHomAddAntiHom hσ₁ hσ₂ hc₁ hc₂ horth12 horth21 ↔
      ∃ x y : M, T = compressOp ((σ₁ 1 + σ₂ 1 : N) : H₂ →L[ℂ] H₂)
        ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂) := Iff.rfl

private noncomputable def starSubalgebra_of_hom_add_antiHom {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {σ₁ σ₂ : M →ₗ[ℂ] N}
    (hσ₁ : IsNonUnitalStarHom σ₁) (hσ₂ : IsNonUnitalStarAntiHom σ₂)
    (horth12 : σ₁ 1 * σ₂ 1 = 0) (horth21 : σ₂ 1 * σ₁ 1 = 0) (hunit : σ₁ 1 + σ₂ 1 = 1) :
    StarSubalgebra ℂ (H₂ →L[ℂ] H₂) := by
  have h12_kill (x y : M) : σ₁ x * σ₂ y = 0 := by
    rw [← hσ₁.isJordanStarHom.mul_map_one x, ← hσ₂.isJordanStarHom.map_one_mul y,
      mul_assoc (σ₁ x), ← mul_assoc (σ₁ 1), horth12, zero_mul, mul_zero]
  have h21_kill (x y : M) : σ₂ y * σ₁ x = 0 := by
    rw [← hσ₂.isJordanStarHom.mul_map_one y, ← hσ₁.isJordanStarHom.map_one_mul x,
      mul_assoc (σ₂ y), ← mul_assoc (σ₂ 1), horth21, zero_mul, mul_zero]
  exact
    { carrier := {T | ∃ x y : M, T = ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂)}
      mul_mem' := by
        rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
        have hprod : (σ₁ x₁ + σ₂ y₁) * (σ₁ x₂ + σ₂ y₂) = σ₁ (x₁ * x₂) + σ₂ (y₂ * y₁) := by
          rw [add_mul, mul_add, mul_add, h12_kill, h21_kill, add_zero, zero_add, hσ₁.2, hσ₂.2]
        exact ⟨x₁ * x₂, y₂ * y₁, congrArg Subtype.val hprod⟩
      one_mem' := ⟨1, 1, by rw [hunit]; rfl⟩
      add_mem' := by
        rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
        have hadd : (σ₁ x₁ + σ₂ y₁) + (σ₁ x₂ + σ₂ y₂) = σ₁ (x₁ + x₂) + σ₂ (y₁ + y₂) := by
          rw [map_add, map_add]; abel
        exact ⟨x₁ + x₂, y₁ + y₂, congrArg Subtype.val hadd⟩
      zero_mem' := ⟨0, 0, by simp⟩
      algebraMap_mem' := fun c ↦ by
        have hsmul : algebraMap ℂ N c = σ₁ (c • 1) + σ₂ (c • 1) := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, ← smul_add, hunit]
        exact ⟨c • 1, c • 1, congrArg Subtype.val hsmul⟩
      star_mem' := by
        rintro _ ⟨x, y, rfl⟩
        have hst : star (σ₁ x + σ₂ y) = σ₁ (star x) + σ₂ (star y) := by
          rw [star_add, hσ₁.1, hσ₂.1]
        exact ⟨star x, star y, congrArg Subtype.val hst⟩ }

/-- When $\sigma_1(1) + \sigma_2(1) = 1$, the combined image
$\{\sigma_1(x) + \sigma_2(y) \mid x, y \in M\}$ is a concrete von Neumann subalgebra of `N`. -/
noncomputable def vonNeumannAlgebraOfHomAddAntiHom {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {σ₁ σ₂ : M →ₗ[ℂ] N}
    (hσ₁ : IsNonUnitalStarHom σ₁) (hσ₂ : IsNonUnitalStarAntiHom σ₂)
    (hc₁ : IsUltraweakContinuous σ₁) (hc₂ : IsUltraweakContinuous σ₂)
    (horth12 : σ₁ 1 * σ₂ 1 = 0) (horth21 : σ₂ 1 * σ₁ 1 = 0) (hunit : σ₁ 1 + σ₂ 1 = 1) :
    VonNeumannAlgebra H₂ where
  toStarSubalgebra := starSubalgebra_of_hom_add_antiHom hσ₁ hσ₂ horth12 horth21 hunit
  centralizer_centralizer' :=
    (starSubalgebra_of_hom_add_antiHom hσ₁ hσ₂ horth12 horth21 hunit)
      |>.double_commutant_iff_isClosed_image_ultraweakOfCLM.mpr
      (isClosed_image_ultraweakOfCLM_add_of_mul_eq_zero hσ₁ hσ₂ hc₁ hc₂ horth12 horth21)

/-- Membership in `vonNeumannAlgebraOfHomAddAntiHom`. -/
theorem mem_vonNeumannAlgebraOfHomAddAntiHom_iff {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {σ₁ σ₂ : M →ₗ[ℂ] N}
    (hσ₁ : IsNonUnitalStarHom σ₁) (hσ₂ : IsNonUnitalStarAntiHom σ₂)
    (hc₁ : IsUltraweakContinuous σ₁) (hc₂ : IsUltraweakContinuous σ₂)
    (horth12 : σ₁ 1 * σ₂ 1 = 0) (horth21 : σ₂ 1 * σ₁ 1 = 0) (hunit : σ₁ 1 + σ₂ 1 = 1)
    {T : H₂ →L[ℂ] H₂} :
    T ∈ vonNeumannAlgebraOfHomAddAntiHom hσ₁ hσ₂ hc₁ hc₂ horth12 horth21 hunit ↔
      ∃ x y : M, T = ((σ₁ x + σ₂ y : N) : H₂ →L[ℂ] H₂) := Iff.rfl

/-- The von Neumann algebra `vonNeumannAlgebraOfHomAddAntiHom` is contained in `N`. -/
theorem vonNeumannAlgebraOfHomAddAntiHom_le {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {σ₁ σ₂ : M →ₗ[ℂ] N}
    (hσ₁ : IsNonUnitalStarHom σ₁) (hσ₂ : IsNonUnitalStarAntiHom σ₂)
    (hc₁ : IsUltraweakContinuous σ₁) (hc₂ : IsUltraweakContinuous σ₂)
    (horth12 : σ₁ 1 * σ₂ 1 = 0) (horth21 : σ₂ 1 * σ₁ 1 = 0) (hunit : σ₁ 1 + σ₂ 1 = 1) :
    vonNeumannAlgebraOfHomAddAntiHom hσ₁ hσ₂ hc₁ hc₂ horth12 horth21 hunit ≤ N := by
  rintro T ⟨x, y, rfl⟩; exact (σ₁ x + σ₂ y).2

end UltraweakClosedImage

end VonNeumannAlgebra
