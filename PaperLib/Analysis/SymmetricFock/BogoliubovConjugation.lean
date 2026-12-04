/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.ShaleStinespring

import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Bogoliubov Conjugation of Generalized Second Quantization and Wick's Theorem

Paper-independent Bogoliubov conjugation identities on `SymmetricFock.SymFock H` for
generalized second quantization `SymmetricFock.dGammaGen` and quasifree vacuum expectations
under `SymmetricFock.bogoliubovUnitary`:

1. **Conjugation of `dGammaGen`** (`bogoliubovUnitary_dGammaGen_bogoliubovUnitary_symm` and
   `bogoliubovUnitary_symm_dGammaGen_bogoliubovUnitary`): exact formula
   $$U_B\,\mathrm{d}\Gamma_J[T, y]\,U_B^\star =
     \mathrm{d}\Gamma_J\bigl[B T B^\star,\, \tfrac{1}{2} q_J^*(B q_J(y))\bigr]$$
   on $\mathcal{D}(\mathcal{N})$ for every admissible `T` and `y : H`.
2. **Concrete non-vacuity witness** (`bogoliubov_complex_witness`): explicit nontrivial squeezing on
   `H = ℂ` verifying nontrivial `dGammaGen` conjugation shifts under `bogoliubovUnitary`.
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Set Submodule Topology
open PaperLib.InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace lp NNReal

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

section Auxiliary

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma pmap_congr_op {P Q : SymFock H →ₗ.[ℂ] SymFock H} (hPQ : P = Q) {x y : SymFock H}
    (hx : x ∈ P.domain) (hy : y ∈ Q.domain) (hxy : x = y) : P ⟨x, hx⟩ = Q ⟨y, hy⟩ := by
  subst hPQ hxy; rfl

private lemma tendsto_finset_sum' {α κ E : Type*} [NormedAddCommGroup E] {l : Filter α}
    (s : Finset κ) {f : κ → α → E} {g : κ → E} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private def basisProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (b : HilbertBasis ι ℂ E) (S : Finset ι) : E →L[ℂ] E :=
  ∑ i ∈ S, rankOne ℂ (b i) (b i)

private lemma basisProj_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (b : HilbertBasis ι ℂ E) (S : Finset ι) (x : E) :
    basisProj b S x = ∑ i ∈ S, ⟪b i, x⟫_ℂ • b i := by
  simp [basisProj, rankOne_apply]

private lemma norm_basisProj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (b : HilbertBasis ι ℂ E) (S : Finset ι) : ‖basisProj b S‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), basisProj_apply]
  have hsq : ((‖∑ i ∈ S, ⟪b i, x⟫_ℂ • b i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hself : ((‖∑ i ∈ S, ⟪b i, x⟫_ℂ • b i‖ ^ 2 : ℝ) : ℂ) =
        ⟪∑ i ∈ S, ⟪b i, x⟫_ℂ • b i, ∑ i ∈ S, ⟪b i, x⟫_ℂ • b i⟫_ℂ := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hself, sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i
      (fun j _ hj ↦ by
        rw [inner_smul_left, inner_smul_right, b.orthonormal.2 (Ne.symm hj), mul_zero, mul_zero])
      (fun hni ↦ absurd hi hni)]
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp only [one_pow, RCLike.ofReal_one, mul_one, Complex.conj_mul', Complex.ofReal_pow]
  have hreal : ‖∑ i ∈ S, ⟪b i, x⟫_ℂ • b i‖ ^ 2 = ∑ i ∈ S, ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    exact_mod_cast hsq
  have hs : Summable fun i : ι ↦ ‖b.repr x i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (b.repr x)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hnorm_repr : ∑' i : ι, ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr x)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [← h, b.repr.norm_map]
  rw [hreal]
  calc ∑ i ∈ S, ‖⟪b i, x⟫_ℂ‖ ^ 2
      = ∑ i ∈ S, ‖b.repr x i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [b.repr_apply_apply]
    _ ≤ ∑' i : ι, ‖b.repr x i‖ ^ 2 := hs.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)
    _ = ‖x‖ ^ 2 := hnorm_repr

private lemma tendsto_basisProj_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (b : HilbertBasis ι ℂ E) (x : E) :
    Tendsto (fun S : Finset ι ↦ basisProj b S x) atTop (𝓝 x) :=
  (b.hasSum_repr x).congr fun S ↦ by
    rw [basisProj_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change b.repr x i • b i = ⟪b i, x⟫_ℂ • b i; rw [b.repr_apply_apply]

end Auxiliary

/-! ### 1. Bogoliubov Conjugation of `dGammaGen` -/

section DGammaGenConj

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma dGammaGen_splitBasis_conj_step {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (F G : WithLp 2 (H × H)) (Ψ : (numberOp (H := H)).domain)
    (hΨ_dom : (bogoliubovUnitary B).symm Ψ.1 ∈ (numberOp (H := H)).domain) :
    bogoliubovUnitary B
        (genCreateOp J F ⟨genAnnihilOp J G
            ⟨(bogoliubovUnitary B).symm Ψ.1, numberOp_domain_le_numberOpSqrt_domain hΨ_dom⟩,
          genAnnihilOp_mem_numberOpSqrt_domain J G hΨ_dom⟩) =
      genCreateOp J (B.toBlockOp F)
        ⟨genAnnihilOp J (B.toBlockOp G)
            ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩,
          genAnnihilOp_mem_numberOpSqrt_domain J (B.toBlockOp G) Ψ.2⟩ := by
  let U := bogoliubovUnitary B
  let Ψs : (numberOpSqrt (H := H)).domain := ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩
  let Φ₁ : (numberOpSqrt (H := H)).domain :=
    ⟨genAnnihilOp J G ⟨U.symm Ψ.1, numberOp_domain_le_numberOpSqrt_domain hΨ_dom⟩,
      genAnnihilOp_mem_numberOpSqrt_domain J G hΨ_dom⟩
  have hΦ₁_eq : U Φ₁.1 = genAnnihilOp J (B.toBlockOp G) Ψs := by
    have h1 := bogoliubovUnitary_genAnnihilOp B G Ψs
    exact (congrArg (fun x ↦ U (genAnnihilOp J G x))
      (Subtype.ext rfl : (⟨U.symm Ψ.1, numberOp_domain_le_numberOpSqrt_domain hΨ_dom⟩ :
        (numberOpSqrt (H := H)).domain) =
        ⟨U.symm Ψs.1, bogoliubovUnitary_symm_mem_numberOpSqrt_domain B Ψs.2⟩)).trans h1
  let Φ₂ : (numberOpSqrt (H := H)).domain :=
    ⟨genAnnihilOp J (B.toBlockOp G) Ψs,
      genAnnihilOp_mem_numberOpSqrt_domain J (B.toBlockOp G) Ψ.2⟩
  have h2 := bogoliubovUnitary_genCreateOp B F Φ₂
  have hsub : (⟨U.symm Φ₂.1, bogoliubovUnitary_symm_mem_numberOpSqrt_domain B Φ₂.2⟩ :
      (numberOpSqrt (H := H)).domain) = Φ₁ :=
    Subtype.ext (U.injective ((U.apply_symm_apply Φ₂.1).trans hΦ₁_eq.symm))
  exact (congrArg (fun x ↦ U (genCreateOp J F x)) hsub.symm).trans h2

private lemma bogoliubov_rankOne_comp {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (F G : WithLp 2 (H × H)) :
    B.toBlockOp ∘L rankOne ℂ F G ∘L B.toBlockOp† =
      rankOne ℂ (B.toBlockOp F) (B.toBlockOp G) := by
  ext x
  simp only [comp_apply, rankOne_apply, map_smul, ContinuousLinearMap.adjoint_inner_right]

private lemma dGammaGen_congr_op (J : H ≃ₗᵢ⋆[ℂ] H)
    {S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (hS : IsGenSecondQuantAdmissible S) (hT : IsGenSecondQuantAdmissible T) (h : S = T)
    (y : H) (Ψ : (numberOp (H := H)).domain) :
    dGammaGen J S hS y Ψ = dGammaGen J T hT y Ψ := by
  subst h; rfl

private lemma dGammaGen_split_zero_y {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J)
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT : IsGenSecondQuantAdmissible T)
    (y : H) (Ψ : (numberOp (H := H)).domain) :
    dGammaGen J T hT y Ψ =
      dGammaGen J T hT 0 Ψ +
        (2 : ℂ) • genAnnihilOp J (qMap J y)
          ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ := by
  have hfld : (fieldOp y ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ : SymFock H) =
      genAnnihilOp J (qMap J y) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ :=
    pmap_congr_op (genAnnihilOp_qMap hJ y).symm _ _ rfl
  have hf0 : (fieldOp (0 : H) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ : SymFock H) =
      0 := by
    have hnf := norm_fieldOp_le (0 : H) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩
    have hle : ‖(fieldOp (0 : H) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ : SymFock H)‖ ≤
      0 := by
      rw [norm_zero, mul_zero, zero_mul] at hnf
      exact hnf
    exact norm_le_zero_iff.mp hle
  have h1 := dGammaGen_apply J T hT y Ψ
  have h0 := dGammaGen_apply J T hT 0 Ψ
  change (dGammaGen J T hT y Ψ : SymFock H) = _
  rw [h1, h0, hf0, smul_zero, add_zero, hfld]

private lemma dGammaGen_zero_left {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J)
    (y : H) (Ψ : (numberOp (H := H)).domain) :
    dGammaGen J 0 isGenSecondQuantAdmissible_zero y Ψ =
      (2 : ℂ) • genAnnihilOp J (qMap J y)
        ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ := by
  rw [dGammaGen_split_zero_y hJ isGenSecondQuantAdmissible_zero y Ψ, dGammaGen_zero, zero_add]

omit [CompleteSpace H] in
private lemma norm_dGammaSector_apply_le (m : ℕ) (A : H →L[ℂ] H) {M : ℝ}
    (hA : ‖A‖ ≤ M) (ψ : SymSector H m) :
    ‖dGammaSector m A ψ‖ ≤ M * ((m : ℝ) * ‖ψ‖) :=
  ((dGammaSector m A).le_opNorm ψ).trans
    ((mul_le_mul_of_nonneg_right
      ((norm_dGammaSector_le m A).trans (mul_le_mul_of_nonneg_left hA (by positivity)))
      (norm_nonneg ψ)).trans_eq (by ring))

omit [CompleteSpace H] in
private lemma tendsto_derivPow_apply {α : Type*} {l : Filter α}
    {F : α → H →L[ℂ] H} {B : H →L[ℂ] H} {C : ℝ} (hF_norm : ∀ a, ‖F a‖ ≤ C)
    (hF_lim : ∀ x : H, Tendsto (fun a ↦ F a x) l (𝓝 (B x))) :
    ∀ (m : ℕ) (ψ : TensorPow H m),
      Tendsto (fun a ↦ TensorPow.derivPow (F a) m ψ) l (𝓝 (TensorPow.derivPow B m ψ))
  | 0, ψ => by simp only [TensorPow.derivPow_zero, zero_apply, tendsto_const_nhds]
  | m + 1, ψ => by
    have ih := tendsto_derivPow_apply hF_norm hF_lim m
    let S : Submodule ℂ (TensorPow H (m + 1)) :=
      { carrier := {χ | Tendsto (fun a ↦ TensorPow.derivPow (F a) (m + 1) χ) l
          (𝓝 (TensorPow.derivPow B (m + 1) χ))}
        zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, tendsto_const_nhds]
        add_mem' := fun {χ₁ χ₂} h₁ h₂ ↦ by
          dsimp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
          simpa only [map_add] using h₁.add h₂
        smul_mem' := fun c {χ} hχ ↦ by
          dsimp only [Set.mem_ofPred_eq] at hχ ⊢
          simpa only [map_smul] using hχ.const_smul c }
    have hmem (χ : TensorPow H (m + 1)) :
        χ ∈ S ↔ Tendsto (fun a ↦ TensorPow.derivPow (F a) (m + 1) χ) l
          (𝓝 (TensorPow.derivPow B (m + 1) χ)) := Iff.rfl
    have hcl : IsClosed (S : Set (TensorPow H (m + 1))) := by
      rw [← closure_subset_iff_isClosed]; intro χ hχ
      rw [SetLike.mem_coe, hmem, Metric.tendsto_nhds]; intro ε hε
      let M : ℝ := max ((m + 1 : ℝ) * C) ((m + 1 : ℝ) * ‖B‖) + 1
      have hM : 0 < M := by
        have hB : 0 ≤ (m + 1 : ℝ) * ‖B‖ := by positivity
        linarith [le_max_right ((m + 1 : ℝ) * C) ((m + 1 : ℝ) * ‖B‖)]
      obtain ⟨ξ, hξS, hdist⟩ := Metric.mem_closure_iff.mp hχ (ε / (3 * M)) (by positivity)
      rw [dist_eq_norm] at hdist
      filter_upwards [(Metric.tendsto_nhds.mp ((hmem ξ).mp hξS)) (ε / 3) (by positivity)] with a ha
      rw [dist_eq_norm] at ha ⊢
      have hnb (X : H →L[ℂ] H) {N : ℝ} (hXN : (m + 1 : ℝ) * ‖X‖ ≤ N) (z : TensorPow H (m + 1)) :
          ‖TensorPow.derivPow X (m + 1) z‖ ≤ N * ‖z‖ := by
        have hdp := TensorPow.norm_derivPow_le X (m + 1)
        push_cast at hdp
        exact ((TensorPow.derivPow X (m + 1)).le_opNorm z).trans
          (mul_le_mul_of_nonneg_right (hdp.trans hXN) (norm_nonneg z))
      have h1 : ‖TensorPow.derivPow (F a) (m + 1) (χ - ξ)‖ ≤ M * ‖χ - ξ‖ :=
        hnb (F a) (by
          have hna := mul_le_mul_of_nonneg_left (hF_norm a) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
          linarith [le_max_left ((m + 1 : ℝ) * C) ((m + 1 : ℝ) * ‖B‖)]) _
      have h2 : ‖TensorPow.derivPow B (m + 1) (ξ - χ)‖ ≤ M * ‖χ - ξ‖ :=
        (hnb B (N := M)
          (by linarith [le_max_right ((m + 1 : ℝ) * C) ((m + 1 : ℝ) * ‖B‖)]) _).trans_eq
          (by rw [norm_sub_rev])
      have hsub : TensorPow.derivPow (F a) (m + 1) χ - TensorPow.derivPow B (m + 1) χ =
          TensorPow.derivPow (F a) (m + 1) (χ - ξ) +
            (TensorPow.derivPow (F a) (m + 1) ξ - TensorPow.derivPow B (m + 1) ξ) +
            TensorPow.derivPow B (m + 1) (ξ - χ) := by
        rw [map_sub, map_sub]; abel
      have htri : ‖TensorPow.derivPow (F a) (m + 1) χ - TensorPow.derivPow B (m + 1) χ‖ ≤
          M * ‖χ - ξ‖ +
            ‖TensorPow.derivPow (F a) (m + 1) ξ - TensorPow.derivPow B (m + 1) ξ‖ +
            M * ‖χ - ξ‖ := by
        rw [hsub]
        exact (norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add h1 le_rfl)) h2)
      have hMdist : M * ‖χ - ξ‖ < ε / 3 :=
        (mul_lt_mul_of_pos_left hdist hM).trans_eq (by field_simp [hM.ne'])
      linarith
    have htmul (v : H) (ξ : TensorPow H m) : TensorPow.succIncl m (v ⊗ₜ[ℂ] ξ) ∈ S := by
      rw [hmem]
      let f₁ : H → TensorPow H (m + 1) := fun w ↦ TensorPow.succIncl m (w ⊗ₜ[ℂ] ξ)
      let f₂ : TensorPow H m → TensorPow H (m + 1) := fun χ ↦ TensorPow.succIncl m (v ⊗ₜ[ℂ] χ)
      have hf₁ : Continuous f₁ := (TensorPow.succIncl m).continuous.comp
        ((TensorProduct.mkL ℂ H (TensorPow H m)).continuous₂.comp
          (continuous_id.prodMk continuous_const))
      have hf₂ : Continuous f₂ := (TensorPow.succIncl m).continuous.comp
        ((TensorProduct.mkL ℂ H (TensorPow H m)).continuous₂.comp
          (continuous_const.prodMk continuous_id))
      have hfun : (fun a ↦ TensorPow.derivPow (F a) (m + 1) (TensorPow.succIncl m (v ⊗ₜ[ℂ] ξ))) =
          fun a ↦ f₁ (F a v) + f₂ (TensorPow.derivPow (F a) m ξ) := funext fun a ↦
        TensorPow.derivPow_succ_tmul (F a) m v ξ
      rw [hfun, TensorPow.derivPow_succ_tmul]
      exact ((hf₁.tendsto (B v)).comp (hF_lim v)).add ((hf₂.tendsto _).comp (ih ξ))
    have hrng : Set.range (TensorPow.succIncl (H := H) m) ⊆ (S : Set (TensorPow H (m + 1))) := by
      rintro _ ⟨x, rfl⟩
      exact TensorProduct.inductionOn x (fun v ξ ↦ htmul v ξ)
        (fun x y hx hy ↦ by rw [map_add]; exact S.add_mem hx hy)
    exact hcl.closure_subset_iff.mpr hrng (TensorPow.denseRange_succIncl m ψ)

omit [CompleteSpace H] in
private lemma tendsto_dGammaBounded_of_tendsto_sot {α : Type*} {l : Filter α}
    {F : α → H →L[ℂ] H} {B : H →L[ℂ] H} {C : ℝ} (hF_norm : ∀ a, ‖F a‖ ≤ C)
    (hF_lim : ∀ x : H, Tendsto (fun a ↦ F a x) l (𝓝 (B x)))
    (Ψ : (numberOp (H := H)).domain) :
    Tendsto (fun a ↦ dGammaBounded (F a) ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩)
      l (𝓝 (dGammaBounded B ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := max C ‖B‖ + 1
  have hM : 0 < M := by linarith [norm_nonneg B, le_max_right C ‖B‖]
  have hs_dom : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖(Ψ : SymFock H) n‖ ^ 2) :=
    (mem_numberOp_domain_iff _).mp Ψ.2
  have htend_tail : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, (n : ℝ) ^ 2 * ‖(Ψ : SymFock H) n‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ, (n : ℝ) ^ 2 * ‖(Ψ : SymFock H) n‖ ^ 2)) :=
    hs_dom.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp htend_tail) (ε ^ 2 / (8 * M ^ 2)) (by positivity))
  have hN_tail : (2 * M) ^ 2 * ∑' k : ℕ, ((k + N : ℕ) : ℝ) ^ 2 * ‖(Ψ : SymFock H) (k + N)‖ ^ 2 <
      ε ^ 2 / 2 := by
    have hsplit := hs_dom.sum_add_tsum_nat_add N
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by
      rw [← hsplit, add_sub_cancel_left]; exact tsum_nonneg fun _ ↦ by positivity),
      ← hsplit, add_sub_cancel_left] at hdist
    exact (mul_lt_mul_of_pos_left hdist (by positivity : 0 < (2 * M) ^ 2)).trans_eq
      (by field_simp [hM.ne']; norm_num)
  have hsec : ∀ n : ℕ, Tendsto (fun a ↦ ‖dGammaSector n (F a) ((Ψ : SymFock H) n) -
      dGammaSector n B ((Ψ : SymFock H) n)‖ ^ 2) l (𝓝 0) := fun n ↦ by
    have h1 : Tendsto (fun a ↦ dGammaSector n (F a) ((Ψ : SymFock H) n)) l
        (𝓝 (dGammaSector n B ((Ψ : SymFock H) n))) := by
      rw [tendsto_subtype_rng]
      exact tendsto_derivPow_apply hF_norm hF_lim n ((Ψ : SymFock H) n)
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h1).pow 2
  have hhead : Tendsto (fun a ↦ ∑ n ∈ Finset.range N,
      ‖dGammaSector n (F a) ((Ψ : SymFock H) n) -
        dGammaSector n B ((Ψ : SymFock H) n)‖ ^ 2) l (𝓝 0) := by
    simpa using tendsto_finset_sum' (Finset.range N) fun n _ ↦ hsec n
  filter_upwards [(Metric.tendsto_nhds.mp hhead) (ε ^ 2 / 2) (by positivity)] with a ha
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at ha
  rw [dist_eq_norm]; refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
  let Ξa := dGammaBounded (F a) ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩
  let ΞB := dGammaBounded B ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩
  have hnorm_sq : ‖Ξa - ΞB‖ ^ 2 = ∑' n : ℕ, ‖(Ξa - ΞB) n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (Ξa - ΞB)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hs_diff : Summable (fun n : ℕ ↦ ‖(Ξa - ΞB) n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (Ξa - ΞB)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have htail_bd : ∀ k : ℕ, ‖(Ξa - ΞB) (k + N)‖ ^ 2 ≤
      (2 * M) ^ 2 * (((k + N : ℕ) : ℝ) ^ 2 * ‖(Ψ : SymFock H) (k + N)‖ ^ 2) := fun k ↦ by
    have hFa : ‖F a‖ ≤ M := (hF_norm a).trans (le_trans (le_max_left C ‖B‖) (by linarith))
    have hB : ‖B‖ ≤ M := le_trans (le_max_right C ‖B‖) (by linarith)
    have h1 := norm_dGammaSector_apply_le (k + N) (F a) hFa ((Ψ : SymFock H) (k + N))
    have h2 := norm_dGammaSector_apply_le (k + N) B hB ((Ψ : SymFock H) (k + N))
    have hsub : ‖(Ξa - ΞB) (k + N)‖ ≤ 2 * M * (((k + N : ℕ) : ℝ) * ‖(Ψ : SymFock H) (k + N)‖) := by
      rw [lp.coeFn_sub, Pi.sub_apply, dGammaBounded_apply, dGammaBounded_apply]
      exact (norm_sub_le _ _).trans (by linarith)
    exact (pow_le_pow_left₀ (norm_nonneg _) hsub 2).trans_eq (by ring)
  have htsum_tail : (∑' k : ℕ, ‖(Ξa - ΞB) (k + N)‖ ^ 2) ≤
      (2 * M) ^ 2 * ∑' k : ℕ, ((k + N : ℕ) : ℝ) ^ 2 * ‖(Ψ : SymFock H) (k + N)‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum htail_bd ((summable_nat_add_iff N).mpr hs_diff)
      (((summable_nat_add_iff N).mpr hs_dom).mul_left _)
  have hhead_eq : ∑ n ∈ Finset.range N, ‖(Ξa - ΞB) n‖ ^ 2 =
      ∑ n ∈ Finset.range N,
        ‖dGammaSector n (F a) ((Ψ : SymFock H) n) - dGammaSector n B ((Ψ : SymFock H) n)‖ ^ 2 :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, dGammaBounded_apply, dGammaBounded_apply]
  rw [hnorm_sq, ← hs_diff.sum_add_tsum_nat_add N, hhead_eq]
  linarith [ha, hN_tail, htsum_tail]

private lemma hilbertSchmidtNorm_comp_comp_le_of_opNorm_le {L M R : H →L[ℂ] H}
    {cL cR : ℝ} (hcL : 0 ≤ cL) (hL : ‖L‖ ≤ cL) (hR : ‖R‖ ≤ cR)
    (hM : M.IsHilbertSchmidt) :
    (L ∘L M ∘L R).hilbertSchmidtNorm ≤ cL * M.hilbertSchmidtNorm * cR := by
  let c := (exists_hilbertBasis ℂ H).choose_spec.choose
  calc (L ∘L M ∘L R).hilbertSchmidtNorm
      ≤ ‖L‖ * M.hilbertSchmidtNorm * ‖R‖ :=
        hilbertSchmidtNorm_comp_comp_le L M R c (hM.hilbertSchmidtEnergy_ne_top c)
    _ ≤ cL * M.hilbertSchmidtNorm * cR :=
        mul_le_mul (mul_le_mul_of_nonneg_right hL (hilbertSchmidtNorm_nonneg M)) hR
          (norm_nonneg R) (mul_nonneg hcL (hilbertSchmidtNorm_nonneg M))

private lemma tendsto_hilbertSchmidtNorm_basisProj_sub_id_left {ι : Type*}
    (b : HilbertBasis ι ℂ H) {R : H →L[ℂ] H} (hR : R.IsHilbertSchmidt) :
    Tendsto (fun S : Finset ι ↦
      ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L R).hilbertSchmidtNorm) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let D : Finset ι → H →L[ℂ] H := fun S ↦ basisProj b S - ContinuousLinearMap.id ℂ H
  have hD₁ : ∀ S, ‖D S‖ ≤ 2 := fun S ↦ (norm_sub_le _ _).trans
    ((add_le_add (norm_basisProj_le b S) ContinuousLinearMap.norm_id_le).trans (by norm_num))
  let ιH := (exists_hilbertBasis ℂ H).choose
  let c := (exists_hilbertBasis ℂ H).choose_spec.choose
  have hs : Summable fun i ↦ ‖R (c i)‖ ^ 2 := hR.summable_norm_sq_apply c
  obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hs.hasSum) (ε ^ 2 / 8) (by positivity))
  have htail : (∑' i : ↑(F₀ : Set ιH)ᶜ, ‖R (c ↑i)‖ ^ 2) < ε ^ 2 / 8 := by
    have hsp := hs.sum_add_tsum_compl (s := F₀)
    have h0 := hF₀ F₀ le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by
      rw [← hsp, add_sub_cancel_left]; exact tsum_nonneg fun _ ↦ sq_nonneg _),
      ← hsp, add_sub_cancel_left] at h0
    exact h0
  have hhead_lim : Tendsto (fun S : Finset ι ↦ ∑ i ∈ F₀, ‖D S (R (c i))‖ ^ 2) atTop (𝓝 0) := by
    simpa [D] using tendsto_finset_sum' F₀ fun i _ ↦
      (tendsto_zero_iff_norm_tendsto_zero.mp
        (by simpa using (tendsto_basisProj_apply b (R (c i))).sub_const (R (c i)))).pow 2
  filter_upwards [(Metric.tendsto_nhds.mp hhead_lim) (ε ^ 2 / 2) (by positivity)] with S hS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hilbertSchmidtNorm_nonneg _)]
  refine (sq_lt_sq₀ (hilbertSchmidtNorm_nonneg _) hε.le).mp ?_
  have hDR := hR.comp_left (D S)
  have hle_tail : (∑' i : ↑(F₀ : Set ιH)ᶜ, ‖(D S ∘L R) (c ↑i)‖ ^ 2) ≤
      4 * ∑' i : ↑(F₀ : Set ιH)ᶜ, ‖R (c ↑i)‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun i ↦ by
      have h1 := ((D S).le_opNorm (R (c ↑i))).trans
        (mul_le_mul_of_nonneg_right (hD₁ S) (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring))
      ((hDR.summable_norm_sq_apply c).subtype _) ((hs.subtype _).mul_left _)
  rw [← hDR.tsum_norm_sq_apply c, ← (hDR.summable_norm_sq_apply c).sum_add_tsum_compl (s := F₀)]
  simp only [ContinuousLinearMap.comp_apply] at hle_tail ⊢
  linarith

private lemma basisProj_adjoint_eq {ι : Type*} (b : HilbertBasis ι ℂ H) (S : Finset ι) :
    (basisProj b S)† = basisProj b S := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (basisProj b S) (basisProj b S)).2 fun x y ↦ ?_).symm
  simp only [basisProj_apply]
  rw [inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

private lemma tendsto_hilbertSchmidtNorm_comp_basisProj_sub_id_right {ι : Type*}
    (b : HilbertBasis ι ℂ H) {R : H →L[ℂ] H} (hR : R.IsHilbertSchmidt) :
    Tendsto (fun S : Finset ι ↦
      (R ∘L (basisProj b S - ContinuousLinearMap.id ℂ H)).hilbertSchmidtNorm) atTop (𝓝 0) := by
  have hid : ((ContinuousLinearMap.id ℂ H)† : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun _ _ ↦ rfl).symm
  have heq : (fun S : Finset ι ↦
        (R ∘L (basisProj b S - ContinuousLinearMap.id ℂ H)).hilbertSchmidtNorm) =
      fun S ↦ ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L R†).hilbertSchmidtNorm :=
    funext fun S ↦ by
      rw [← hilbertSchmidtNorm_adjoint (R ∘L _), adjoint_comp, map_sub,
        basisProj_adjoint_eq b S, hid]
  rw [heq]
  exact tendsto_hilbertSchmidtNorm_basisProj_sub_id_left b hR.adjoint

private lemma tendsto_hilbertSchmidtNorm_basisProj_sub_zero {ι : Type*}
    (b : HilbertBasis ι ℂ H) {R : H →L[ℂ] H} (hR : R.IsHilbertSchmidt) :
    Tendsto (fun S : Finset ι ↦ (basisProj b S ∘L R ∘L basisProj b S - R).hilbertSchmidtNorm)
      atTop (𝓝 0) := by
  let cH := (exists_hilbertBasis ℂ H).choose_spec.choose
  have hlim : Tendsto (fun S : Finset ι ↦
      ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L R).hilbertSchmidtNorm +
        (R ∘L (basisProj b S - ContinuousLinearMap.id ℂ H)).hilbertSchmidtNorm) atTop (𝓝 0) := by
    simpa using (tendsto_hilbertSchmidtNorm_basisProj_sub_id_left b hR).add
      (tendsto_hilbertSchmidtNorm_comp_basisProj_sub_id_right b hR)
  refine squeeze_zero (fun _ ↦ hilbertSchmidtNorm_nonneg _) (fun S ↦ ?_) hlim
  have hsplit : basisProj b S ∘L R ∘L basisProj b S - R =
      ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L R) ∘L basisProj b S +
        R ∘L (basisProj b S - ContinuousLinearMap.id ℂ H) := by ext x; simp
  have hA : (((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L R) ∘L
      basisProj b S).IsHilbertSchmidt := (hR.comp_left _).comp_right _
  have htri : (basisProj b S ∘L R ∘L basisProj b S - R).hilbertSchmidtNorm ≤
      (((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L R) ∘L basisProj b S).hilbertSchmidtNorm +
        (R ∘L (basisProj b S - ContinuousLinearMap.id ℂ H)).hilbertSchmidtNorm := by
    rw [hsplit]
    exact hilbertSchmidtNorm_add_le _ _ cH (hA.hilbertSchmidtEnergy_ne_top cH)
  have hcomp : (((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L R) ∘L
        basisProj b S).hilbertSchmidtNorm ≤
      ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L R).hilbertSchmidtNorm := by
    have hc := hilbertSchmidtNorm_comp_comp_le_of_opNorm_le zero_le_one
      ContinuousLinearMap.norm_id_le (norm_basisProj_le b S)
      (hR.comp_left (basisProj b S - ContinuousLinearMap.id ℂ H))
    rwa [ContinuousLinearMap.id_comp, one_mul, mul_one] at hc
  linarith

private lemma comp_finset_sum {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {α : Type*} (s : Finset α) (A : F →L[ℂ] G) (B : α → E →L[ℂ] F) :
    A ∘L (∑ a ∈ s, B a) = ∑ a ∈ s, A ∘L B a := by
  ext x; simp [sum_apply]

private lemma finset_sum_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {α : Type*} (s : Finset α) (A : α → F →L[ℂ] G) (B : E →L[ℂ] F) :
    (∑ a ∈ s, A a) ∘L B = ∑ a ∈ s, A a ∘L B := by
  ext x; simp [sum_apply]

private lemma tendsto_hilbertSchmidtNorm_basisProj_conj_right {ι : Type*}
    (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) {R : H →L[ℂ] H} (hR : R.IsHilbertSchmidt) :
    Tendsto (fun S : Finset ι ↦
      ((basisProj b S ∘L A ∘L basisProj b S - A) ∘L R).hilbertSchmidtNorm) atTop (𝓝 0) := by
  let cH := (exists_hilbertBasis ℂ H).choose_spec.choose
  have h1 := tendsto_hilbertSchmidtNorm_basisProj_sub_id_left b hR
  have h2 := tendsto_hilbertSchmidtNorm_basisProj_sub_id_left b (hR.comp_left A)
  have hlim : Tendsto (fun S : Finset ι ↦
      ‖A‖ * ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L R).hilbertSchmidtNorm +
        ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L (A ∘L R)).hilbertSchmidtNorm)
      atTop (𝓝 0) := by
    simpa using (h1.const_mul ‖A‖).add h2
  refine squeeze_zero (fun _ ↦ hilbertSchmidtNorm_nonneg _) (fun S ↦ ?_) hlim
  have hsplit : (basisProj b S ∘L A ∘L basisProj b S - A) ∘L R =
      (basisProj b S ∘L A) ∘L ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L R) +
        (basisProj b S - ContinuousLinearMap.id ℂ H) ∘L (A ∘L R) := by
    ext x; simp
  have hA1 : ((basisProj b S ∘L A) ∘L
      ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L R)).IsHilbertSchmidt :=
    ((hR.comp_left _).comp_left _)
  have htri : ((basisProj b S ∘L A ∘L basisProj b S - A) ∘L R).hilbertSchmidtNorm ≤
      ((basisProj b S ∘L A) ∘L
        ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L R)).hilbertSchmidtNorm +
        ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L (A ∘L R)).hilbertSchmidtNorm := by
    rw [hsplit]
    exact hilbertSchmidtNorm_add_le _ _ cH (hA1.hilbertSchmidtEnergy_ne_top cH)
  have hbd1 : ((basisProj b S ∘L A) ∘L
        ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L R)).hilbertSchmidtNorm ≤
      ‖A‖ * ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L R).hilbertSchmidtNorm := by
    have hnorm : ‖basisProj b S ∘L A‖ ≤ ‖A‖ := by
      calc ‖basisProj b S ∘L A‖ ≤ ‖basisProj b S‖ * ‖A‖ := opNorm_comp_le _ _
        _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right (norm_basisProj_le b S) (norm_nonneg A)
        _ = ‖A‖ := one_mul _
    have hc := hilbertSchmidtNorm_comp_comp_le_of_opNorm_le (norm_nonneg A) hnorm
      ContinuousLinearMap.norm_id_le (hR.comp_left (basisProj b S - ContinuousLinearMap.id ℂ H))
    rwa [ContinuousLinearMap.comp_id, mul_one] at hc
  exact htri.trans (add_le_add hbd1 le_rfl)

private lemma tendsto_nuclearENorm_toReal_sandwiched_basisProj_conj {ι : Type*}
    (b : HilbertBasis ι ℂ H) {L R : H →L[ℂ] H} (hL : L.IsHilbertSchmidt) (hR : R.IsHilbertSchmidt)
    (A : H →L[ℂ] H) :
    Tendsto (fun S : Finset ι ↦
      (L ∘L (basisProj b S ∘L A ∘L basisProj b S - A) ∘L R).nuclearENorm.toReal) atTop (𝓝 0) := by
  have h1 := tendsto_hilbertSchmidtNorm_basisProj_conj_right b A hR
  have hlim : Tendsto (fun S : Finset ι ↦
      L.hilbertSchmidtNorm *
        ((basisProj b S ∘L A ∘L basisProj b S - A) ∘L R).hilbertSchmidtNorm) atTop (𝓝 0) := by
    simpa using h1.const_mul L.hilbertSchmidtNorm
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun S ↦ ?_) hlim
  have hassoc : L ∘L (basisProj b S ∘L A ∘L basisProj b S - A) ∘L R =
      L ∘L ((basisProj b S ∘L A ∘L basisProj b S - A) ∘L R) := by ext x; simp
  have hne : (L ∘L ((basisProj b S ∘L A ∘L basisProj b S - A) ∘L R)).nuclearENorm ≤
      ENNReal.ofReal (L.hilbertSchmidtNorm *
        ((basisProj b S ∘L A ∘L basisProj b S - A) ∘L R).hilbertSchmidtNorm) :=
    hL.nuclearENorm_comp_le_ofReal (hR.comp_left (basisProj b S ∘L A ∘L basisProj b S - A))
  have hnn : 0 ≤ L.hilbertSchmidtNorm *
      ((basisProj b S ∘L A ∘L basisProj b S - A) ∘L R).hilbertSchmidtNorm :=
    mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)
  rw [hassoc]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hne).trans_eq (ENNReal.toReal_ofReal hnn)

private lemma pairCreateOp_congr_op (J : H ≃ₗᵢ⋆[ℂ] H) {A B : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) (h : A = B)
    (Ψ : (numberOp (H := H)).domain) :
    pairCreateOp J A hA Ψ = pairCreateOp J B hB Ψ := by subst h; rfl

private lemma pairAnnihilOp_congr_op (J : H ≃ₗᵢ⋆[ℂ] H) {A B : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) (h : A = B)
    (Ψ : (numberOp (H := H)).domain) :
    pairAnnihilOp J A hA Ψ = pairAnnihilOp J B hB Ψ := by subst h; rfl

private lemma norm_pairCreateOp_sub_le (J : H ≃ₗᵢ⋆[ℂ] H) {K₁ K₂ : H →L[ℂ] H}
    (h₁ : K₁.IsHilbertSchmidt) (h₂ : K₂.IsHilbertSchmidt) (Ψ : (numberOp (H := H)).domain) :
    ‖pairCreateOp J K₁ h₁ Ψ - pairCreateOp J K₂ h₂ Ψ‖ ≤
      3 * (K₁ - K₂).hilbertSchmidtNorm * (‖numberOp Ψ‖ + ‖(Ψ : SymFock H)‖) := by
  have heq : pairCreateOp J K₁ h₁ Ψ - pairCreateOp J K₂ h₂ Ψ =
      pairCreateOp J (K₁ - K₂) (h₁.sub h₂) Ψ := by
    have hadd := pairCreateOp_add J (h₁.sub h₂) h₂ Ψ
    rw [pairCreateOp_congr_op J ((h₁.sub h₂).add h₂) h₁ (sub_add_cancel K₁ K₂) Ψ] at hadd
    exact (eq_sub_of_add_eq hadd.symm).symm
  rw [heq]
  exact norm_pairCreateOp_le J (K₁ - K₂) (h₁.sub h₂) Ψ

private lemma norm_pairAnnihilOp_sub_le (J : H ≃ₗᵢ⋆[ℂ] H) {K₁ K₂ : H →L[ℂ] H}
    (h₁ : K₁.IsHilbertSchmidt) (h₂ : K₂.IsHilbertSchmidt) (Ψ : (numberOp (H := H)).domain) :
    ‖pairAnnihilOp J K₁ h₁ Ψ - pairAnnihilOp J K₂ h₂ Ψ‖ ≤
      (K₁ - K₂).hilbertSchmidtNorm * ‖numberOp Ψ‖ := by
  have heq : pairAnnihilOp J K₁ h₁ Ψ - pairAnnihilOp J K₂ h₂ Ψ =
      pairAnnihilOp J (K₁ - K₂) (h₁.sub h₂) Ψ := by
    have hadd := pairAnnihilOp_add J (h₁.sub h₂) h₂ Ψ
    rw [pairAnnihilOp_congr_op J ((h₁.sub h₂).add h₂) h₁ (sub_add_cancel K₁ K₂) Ψ] at hadd
    exact (eq_sub_of_add_eq hadd.symm).symm
  rw [heq]
  exact norm_pairAnnihilOp_le J (K₁ - K₂) (h₁.sub h₂) Ψ

private lemma isGenSecondQuantAdmissible_finset_sum {α : Type*} (s : Finset α)
    (A : α → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
    (hA : ∀ a, IsGenSecondQuantAdmissible (A a)) :
    IsGenSecondQuantAdmissible (∑ a ∈ s, A a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isGenSecondQuantAdmissible_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a).add ih

private lemma dGammaGen_finset_sum_zero {α : Type*} (J : H ≃ₗᵢ⋆[ℂ] H) (s : Finset α)
    (A : α → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
    (hA : ∀ a, IsGenSecondQuantAdmissible (A a))
    (hSum : IsGenSecondQuantAdmissible (∑ a ∈ s, A a)) (Ψ : (numberOp (H := H)).domain) :
    (∑ a ∈ s, (dGammaGen J (A a) (hA a) 0 Ψ : SymFock H)) =
      dGammaGen J (∑ a ∈ s, A a) hSum 0 Ψ := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact ((dGammaGen_congr_op J hSum isGenSecondQuantAdmissible_zero Finset.sum_empty 0 Ψ).trans
      (dGammaGen_zero J Ψ)).symm
  | insert a s ha ih =>
    have hsA : IsGenSecondQuantAdmissible (∑ b ∈ s, A b) :=
      isGenSecondQuantAdmissible_finset_sum s A hA
    have hadd := dGammaGen_add J (hA a) hsA 0 0 Ψ
    rw [add_zero] at hadd
    rw [Finset.sum_insert ha, ih hsA]
    exact hadd.symm.trans
      (dGammaGen_congr_op J ((hA a).add hsA) hSum (Finset.sum_insert ha).symm 0 Ψ)

omit [CompleteSpace H] in
private lemma splitProj_comp_comp_splitProj {ι : Type*} (b : HilbertBasis ι ℂ H)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) (S : Finset ι) :
    let Q := blockOp (basisProj b S) (0 : H →L[ℂ] H) 0 (basisProj b S)
    Q ∘L T ∘L Q =
      ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ S, ∑ q ∈ (Finset.univ : Finset Bool) ×ˢ S,
        ⟪splitBasisVec b p, T (splitBasisVec b q)⟫_ℂ •
          rankOne ℂ (splitBasisVec b p) (splitBasisVec b q) := by
  intro Q
  ext x
  have hQ : Q = ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ S,
      rankOne ℂ (splitBasisVec b p) (splitBasisVec b p) := by
    ext z
    rw [sum_apply, Finset.sum_product, Fintype.sum_bool]
    simp only [rankOne_apply, splitBasisVec_false, splitBasisVec_true]
    have h1 : (∑ i ∈ S, ⟪WithLp.toLp 2 (b i, (0 : H)), z⟫_ℂ • WithLp.toLp 2 (b i, (0 : H))) =
        WithLp.toLp 2 (basisProj b S z.fst, (0 : H)) :=
      WithLp.ofLp_injective 2 <| Prod.ext
        (by simp [Prod.fst_sum, basisProj_apply, WithLp.prod_inner_apply])
        (by simp [Prod.snd_sum])
    have h2 : (∑ i ∈ S, ⟪WithLp.toLp 2 ((0 : H), b i), z⟫_ℂ • WithLp.toLp 2 ((0 : H), b i)) =
        WithLp.toLp 2 ((0 : H), basisProj b S z.snd) :=
      WithLp.ofLp_injective 2 <| Prod.ext
        (by simp [Prod.fst_sum])
        (by simp [Prod.snd_sum, basisProj_apply, WithLp.prod_inner_apply])
    rw [h2, h1]
    exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [Q]) (by simp [Q])
  rw [hQ]
  simp only [comp_apply, sum_apply, rankOne_apply, map_sum, map_smul, Finset.smul_sum, smul_smul,
    smul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [mul_comm]

omit [CompleteSpace H] in
private lemma norm_blockOp_diag_le {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) :
    ‖blockOp A (0 : H →L[ℂ] H) 0 A‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have happ : (blockOp A (0 : H →L[ℂ] H) 0 A) x = WithLp.toLp 2 (A x.fst, A x.snd) :=
    WithLp.ofLp_injective 2 <| Prod.ext (by simp [blockOp_apply]) (by simp [blockOp_apply])
  rw [happ, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  have hn₁ : ‖A x.fst‖ ^ 2 ≤ ‖x.fst‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      ((A.le_opNorm x.fst).trans (by simpa using mul_le_mul_of_nonneg_right hA (norm_nonneg x.fst)))
      2
  have hn₂ : ‖A x.snd‖ ^ 2 ≤ ‖x.snd‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      ((A.le_opNorm x.snd).trans (by simpa using mul_le_mul_of_nonneg_right hA (norm_nonneg x.snd)))
      2
  exact add_le_add hn₁ hn₂

private lemma isHilbertSchmidt_of_mem_traceClass {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    T.IsHilbertSchmidt := by
  obtain ⟨S₁, S₂, hS₁, _, hfac, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT
  rw [hfac]
  exact hS₁.comp_left _

private lemma tendsto_hsNorm_add4 {ι : Type*} (A₁ A₂ A₃ A₄ : Finset ι → H →L[ℂ] H)
    (h₁ : Tendsto (fun S ↦ (A₁ S).hilbertSchmidtNorm) atTop (𝓝 0))
    (h₂ : Tendsto (fun S ↦ (A₂ S).hilbertSchmidtNorm) atTop (𝓝 0))
    (h₃ : Tendsto (fun S ↦ (A₃ S).hilbertSchmidtNorm) atTop (𝓝 0))
    (h₄ : Tendsto (fun S ↦ (A₄ S).hilbertSchmidtNorm) atTop (𝓝 0))
    (hs₁ : ∀ S, (A₁ S).IsHilbertSchmidt) (hs₂ : ∀ S, (A₂ S).IsHilbertSchmidt)
    (hs₃ : ∀ S, (A₃ S).IsHilbertSchmidt) :
    Tendsto (fun S ↦ (A₁ S + (A₂ S + (A₃ S + A₄ S))).hilbertSchmidtNorm) atTop (𝓝 0) := by
  let cH := (exists_hilbertBasis ℂ H).choose_spec.choose
  refine squeeze_zero (fun _ ↦ hilbertSchmidtNorm_nonneg _) (fun S ↦ ?_)
    (by simpa using h₁.add (h₂.add (h₃.add h₄)))
  exact (hilbertSchmidtNorm_add_le _ _ cH ((hs₁ S).hilbertSchmidtEnergy_ne_top cH)).trans
    (add_le_add le_rfl ((hilbertSchmidtNorm_add_le _ _ cH
      ((hs₂ S).hilbertSchmidtEnergy_ne_top cH)).trans (add_le_add le_rfl
      (hilbertSchmidtNorm_add_le _ _ cH ((hs₃ S).hilbertSchmidtEnergy_ne_top cH)))))

private lemma tendsto_hsNorm_comp_hs_sandwich {ι : Type*} (b : HilbertBasis ι ℂ H)
    (L : H →L[ℂ] H) {M R : H →L[ℂ] H} (hM : M.IsHilbertSchmidt) :
    Tendsto (fun S : Finset ι ↦
      (L ∘L (basisProj b S ∘L M ∘L basisProj b S - M) ∘L R).hilbertSchmidtNorm)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ hilbertSchmidtNorm_nonneg _) (fun S ↦ ?_)
    (by
      have h := ((tendsto_hilbertSchmidtNorm_basisProj_sub_zero b hM).const_mul ‖L‖).mul_const ‖R‖
      simpa using h)
  have hass : L ∘L (basisProj b S ∘L M ∘L basisProj b S - M) ∘L R =
      (L ∘L (basisProj b S ∘L M ∘L basisProj b S - M)) ∘L R := by ext x; simp
  rw [hass]
  exact hilbertSchmidtNorm_comp_comp_le_of_opNorm_le (norm_nonneg L) le_rfl le_rfl
    (((hM.comp_left _).comp_right _).sub hM)

private lemma tendsto_hsNorm_left_hs_sandwich {ι : Type*} (b : HilbertBasis ι ℂ H)
    {L : H →L[ℂ] H} (hL : L.IsHilbertSchmidt) (A R : H →L[ℂ] H) :
    Tendsto (fun S : Finset ι ↦
      (L ∘L (basisProj b S ∘L A ∘L basisProj b S - A) ∘L R).hilbertSchmidtNorm)
      atTop (𝓝 0) := by
  let cH := (exists_hilbertBasis ℂ H).choose_spec.choose
  have h1 := tendsto_hilbertSchmidtNorm_comp_basisProj_sub_id_right b hL
  have h2 := tendsto_hilbertSchmidtNorm_basisProj_sub_id_left b (hL.comp_right A).adjoint
  have hlim : Tendsto (fun S ↦
      (L ∘L (basisProj b S - ContinuousLinearMap.id ℂ H)).hilbertSchmidtNorm * (‖A‖ * ‖R‖) +
        ‖R‖ * ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L (L ∘L A)†).hilbertSchmidtNorm)
      atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, zero_add] using
      (h1.mul_const (‖A‖ * ‖R‖)).add (h2.const_mul ‖R‖)
  refine squeeze_zero (fun _ ↦ hilbertSchmidtNorm_nonneg _) (fun S ↦ ?_) hlim
  let X₁ := (L ∘L (basisProj b S - ContinuousLinearMap.id ℂ H)) ∘L (A ∘L basisProj b S ∘L R)
  let X₂ := (L ∘L A) ∘L ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L R)
  have hsplit : L ∘L (basisProj b S ∘L A ∘L basisProj b S - A) ∘L R = X₁ + X₂ := by
    ext x; simp [X₁, X₂]
  have hX1 : X₁.hilbertSchmidtNorm ≤
      (L ∘L (basisProj b S - ContinuousLinearMap.id ℂ H)).hilbertSchmidtNorm * (‖A‖ * ‖R‖) := by
    have hn : ‖A ∘L (basisProj b S ∘L R)‖ ≤ ‖A‖ * ‖R‖ :=
      calc ‖A ∘L (basisProj b S ∘L R)‖
          ≤ ‖A‖ * ‖basisProj b S ∘L R‖ := opNorm_comp_le _ _
        _ ≤ ‖A‖ * (‖basisProj b S‖ * ‖R‖) :=
            mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg A)
        _ ≤ ‖A‖ * (1 * ‖R‖) := by gcongr; exact norm_basisProj_le b S
        _ = ‖A‖ * ‖R‖ := by ring
    have hc := hilbertSchmidtNorm_comp_comp_le_of_opNorm_le zero_le_one
      ContinuousLinearMap.norm_id_le hn (hL.comp_right (basisProj b S - ContinuousLinearMap.id ℂ H))
    rw [ContinuousLinearMap.id_comp, one_mul] at hc
    simpa only [X₁, ContinuousLinearMap.comp_assoc] using hc
  have hX2 : X₂.hilbertSchmidtNorm ≤
      ‖R‖ * ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L (L ∘L A)†).hilbertSchmidtNorm := by
    have hadj : X₂† = R† ∘L ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L (L ∘L A)†) := by
      simp only [X₂, adjoint_comp, map_sub, basisProj_adjoint_eq]
      have hid : ((ContinuousLinearMap.id ℂ H)† : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H :=
        ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun _ _ ↦ rfl).symm
      rw [hid]; ext x; simp
    rw [← hilbertSchmidtNorm_adjoint X₂, hadj]
    have hc := hilbertSchmidtNorm_comp_comp_le_of_opNorm_le (norm_nonneg (R†)) le_rfl
      ContinuousLinearMap.norm_id_le
      ((hL.comp_right A).adjoint.comp_left (basisProj b S - ContinuousLinearMap.id ℂ H))
    rw [ContinuousLinearMap.comp_id, mul_one, ContinuousLinearMap.adjoint.norm_map] at hc
    exact hc
  rw [hsplit]
  have h1s : X₁.IsHilbertSchmidt := (hL.comp_right _).comp_right _
  exact (hilbertSchmidtNorm_add_le X₁ X₂ cH (h1s.hilbertSchmidtEnergy_ne_top cH)).trans
    (add_le_add hX1 hX2)

private lemma tendsto_hsNorm_right_hs_sandwich {ι : Type*} (b : HilbertBasis ι ℂ H)
    (L A : H →L[ℂ] H) {R : H →L[ℂ] H} (hR : R.IsHilbertSchmidt) :
    Tendsto (fun S : Finset ι ↦
      (L ∘L (basisProj b S ∘L A ∘L basisProj b S - A) ∘L R).hilbertSchmidtNorm)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ hilbertSchmidtNorm_nonneg _) (fun S ↦ ?_)
    (by simpa using (tendsto_hilbertSchmidtNorm_basisProj_conj_right b A hR).const_mul ‖L‖)
  have hc := hilbertSchmidtNorm_comp_comp_le_of_opNorm_le (norm_nonneg L) le_rfl
    ContinuousLinearMap.norm_id_le (hR.comp_left (basisProj b S ∘L A ∘L basisProj b S - A))
  rwa [ContinuousLinearMap.comp_id, mul_one] at hc

private lemma tendsto_sandwich_blockEntry12 {ι : Type*} {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ) (b : HilbertBasis ι ℂ H)
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT : IsGenSecondQuantAdmissible T) :
    let Q : Finset ι → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
      fun S ↦ blockOp (basisProj b S) 0 0 (basisProj b S)
    let M : Finset ι → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
      fun S ↦ B.toBlockOp ∘L (Q S ∘L T ∘L Q S) ∘L B.toBlockOp†
    let T₀ := B.toBlockOp ∘L T ∘L B.toBlockOp†
    Tendsto (fun S : Finset ι ↦ ((M S).blockEntry12 - T₀.blockEntry12).hilbertSchmidtNorm)
      atTop (𝓝 0) := by
  intro Q M T₀
  have h22 : T.blockEntry22.IsHilbertSchmidt :=
    isHilbertSchmidt_of_mem_traceClass hT.mem_traceClass_blockEntry22
  have heq : ∀ S : Finset ι, (M S).blockEntry12 - T₀.blockEntry12 =
      B.U ∘L (basisProj b S ∘L T.blockEntry11 ∘L basisProj b S - T.blockEntry11) ∘L B.V† +
      (B.U ∘L (basisProj b S ∘L T.blockEntry12 ∘L basisProj b S - T.blockEntry12) ∘L
        (conjOp J B.U)† +
      (conjOp J B.V ∘L (basisProj b S ∘L T.blockEntry21 ∘L basisProj b S - T.blockEntry21) ∘L B.V† +
      conjOp J B.V ∘L (basisProj b S ∘L T.blockEntry22 ∘L basisProj b S - T.blockEntry22) ∘L
        (conjOp J B.U)†)) := fun S ↦ by
    rw [show (M S).blockEntry12 - T₀.blockEntry12 = (M S - T₀).blockEntry12 from by
      ext x; simp [blockEntry12_apply],
      show M S - T₀ = B.toBlockOp ∘L (Q S ∘L T ∘L Q S - T) ∘L B.toBlockOp† from by
        ext z; simp [M, T₀]]
    have hΔ : Q S ∘L T ∘L Q S - T =
        blockOp (basisProj b S ∘L T.blockEntry11 ∘L basisProj b S - T.blockEntry11)
          (basisProj b S ∘L T.blockEntry12 ∘L basisProj b S - T.blockEntry12)
          (basisProj b S ∘L T.blockEntry21 ∘L basisProj b S - T.blockEntry21)
          (basisProj b S ∘L T.blockEntry22 ∘L basisProj b S - T.blockEntry22) := by
      dsimp [Q]
      conv_lhs => arg 1; arg 2; rw [← blockOp_blockEntries T]
      conv_lhs => arg 2; rw [← blockOp_blockEntries T]
      rw [blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_sub]; simp
    rw [hΔ, B.toBlockOp_def, adjoint_blockOp, blockOp_comp_blockOp, blockOp_comp_blockOp,
      blockEntry12_blockOp]
    ext x; simp [add_assoc]
  simp_rw [heq]
  exact tendsto_hsNorm_add4 _ _ _ _
    (tendsto_hsNorm_right_hs_sandwich b B.U T.blockEntry11 B.isHilbertSchmidt_V.adjoint)
    (tendsto_hsNorm_comp_hs_sandwich b B.U hT.isHilbertSchmidt_blockEntry12)
    (tendsto_hsNorm_comp_hs_sandwich b (conjOp J B.V) hT.isHilbertSchmidt_blockEntry21)
    (tendsto_hsNorm_comp_hs_sandwich b (conjOp J B.V) h22)
    (fun _ ↦ B.isHilbertSchmidt_V.adjoint.comp_left _ |>.comp_left _)
    (fun _ ↦ (((hT.isHilbertSchmidt_blockEntry12.comp_left _).comp_right _).sub
      hT.isHilbertSchmidt_blockEntry12).comp_right _ |>.comp_left _)
    (fun _ ↦ (((hT.isHilbertSchmidt_blockEntry21.comp_left _).comp_right _).sub
      hT.isHilbertSchmidt_blockEntry21).comp_right _ |>.comp_left _)

private lemma tendsto_sandwich_blockEntry21 {ι : Type*} {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ) (b : HilbertBasis ι ℂ H)
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT : IsGenSecondQuantAdmissible T) :
    let Q : Finset ι → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
      fun S ↦ blockOp (basisProj b S) 0 0 (basisProj b S)
    let M : Finset ι → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
      fun S ↦ B.toBlockOp ∘L (Q S ∘L T ∘L Q S) ∘L B.toBlockOp†
    let T₀ := B.toBlockOp ∘L T ∘L B.toBlockOp†
    Tendsto (fun S : Finset ι ↦ ((M S).blockEntry21 - T₀.blockEntry21).hilbertSchmidtNorm)
      atTop (𝓝 0) := by
  intro Q M T₀
  have h22 : T.blockEntry22.IsHilbertSchmidt :=
    isHilbertSchmidt_of_mem_traceClass hT.mem_traceClass_blockEntry22
  have heq : ∀ S : Finset ι, (M S).blockEntry21 - T₀.blockEntry21 =
      B.V ∘L (basisProj b S ∘L T.blockEntry11 ∘L basisProj b S - T.blockEntry11) ∘L B.U† +
      (B.V ∘L (basisProj b S ∘L T.blockEntry12 ∘L basisProj b S - T.blockEntry12) ∘L
        (conjOp J B.V)† +
      (conjOp J B.U ∘L (basisProj b S ∘L T.blockEntry21 ∘L basisProj b S - T.blockEntry21) ∘L B.U† +
      conjOp J B.U ∘L (basisProj b S ∘L T.blockEntry22 ∘L basisProj b S - T.blockEntry22) ∘L
        (conjOp J B.V)†)) := fun S ↦ by
    rw [show (M S).blockEntry21 - T₀.blockEntry21 = (M S - T₀).blockEntry21 from by
      ext x; simp [blockEntry21_apply],
      show M S - T₀ = B.toBlockOp ∘L (Q S ∘L T ∘L Q S - T) ∘L B.toBlockOp† from by
        ext z; simp [M, T₀]]
    have hΔ : Q S ∘L T ∘L Q S - T =
        blockOp (basisProj b S ∘L T.blockEntry11 ∘L basisProj b S - T.blockEntry11)
          (basisProj b S ∘L T.blockEntry12 ∘L basisProj b S - T.blockEntry12)
          (basisProj b S ∘L T.blockEntry21 ∘L basisProj b S - T.blockEntry21)
          (basisProj b S ∘L T.blockEntry22 ∘L basisProj b S - T.blockEntry22) := by
      dsimp [Q]
      conv_lhs => arg 1; arg 2; rw [← blockOp_blockEntries T]
      conv_lhs => arg 2; rw [← blockOp_blockEntries T]
      rw [blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_sub]; simp
    rw [hΔ, B.toBlockOp_def, adjoint_blockOp, blockOp_comp_blockOp, blockOp_comp_blockOp,
      blockEntry21_blockOp]
    ext x; simp [add_assoc]
  simp_rw [heq]
  exact tendsto_hsNorm_add4 _ _ _ _
    (tendsto_hsNorm_left_hs_sandwich b B.isHilbertSchmidt_V T.blockEntry11 (B.U†))
    (tendsto_hsNorm_comp_hs_sandwich b B.V hT.isHilbertSchmidt_blockEntry12)
    (tendsto_hsNorm_comp_hs_sandwich b (conjOp J B.U) hT.isHilbertSchmidt_blockEntry21)
    (tendsto_hsNorm_comp_hs_sandwich b (conjOp J B.U) h22)
    (fun S ↦ (B.isHilbertSchmidt_V.comp_right
      (basisProj b S ∘L T.blockEntry11 ∘L basisProj b S - T.blockEntry11)).comp_right (B.U†))
    (fun _ ↦ (((hT.isHilbertSchmidt_blockEntry12.comp_left _).comp_right _).sub
      hT.isHilbertSchmidt_blockEntry12).comp_right _ |>.comp_left _)
    (fun _ ↦ (((hT.isHilbertSchmidt_blockEntry21.comp_left _).comp_right _).sub
      hT.isHilbertSchmidt_blockEntry21).comp_right _ |>.comp_left _)

private lemma tendsto_sandwich_blockEntry22 {ι : Type*} {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ) (b : HilbertBasis ι ℂ H)
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT : IsGenSecondQuantAdmissible T) :
    let Q : Finset ι → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
      fun S ↦ blockOp (basisProj b S) 0 0 (basisProj b S)
    let M : Finset ι → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
      fun S ↦ B.toBlockOp ∘L (Q S ∘L T ∘L Q S) ∘L B.toBlockOp†
    let T₀ := B.toBlockOp ∘L T ∘L B.toBlockOp†
    Tendsto (fun S : Finset ι ↦ ((M S).blockEntry22 - T₀.blockEntry22).nuclearENorm.toReal)
      atTop (𝓝 0) := by
  intro Q M T₀
  let Δ : Finset ι → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    fun S ↦ Q S ∘L T ∘L Q S - T
  have hΔ_block : ∀ S : Finset ι, Δ S =
      blockOp (basisProj b S ∘L T.blockEntry11 ∘L basisProj b S - T.blockEntry11)
        (basisProj b S ∘L T.blockEntry12 ∘L basisProj b S - T.blockEntry12)
        (basisProj b S ∘L T.blockEntry21 ∘L basisProj b S - T.blockEntry21)
        (basisProj b S ∘L T.blockEntry22 ∘L basisProj b S - T.blockEntry22) := fun S ↦ by
    dsimp [Δ, Q]
    conv_lhs => arg 1; arg 2; rw [← blockOp_blockEntries T]
    conv_lhs => arg 2; rw [← blockOp_blockEntries T]
    rw [blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_sub]; simp
  have hD11 := tendsto_nuclearENorm_toReal_sandwiched_basisProj_conj b B.isHilbertSchmidt_V
    B.isHilbertSchmidt_V.adjoint T.blockEntry11
  have hD12 := tendsto_hilbertSchmidtNorm_basisProj_sub_zero b hT.isHilbertSchmidt_blockEntry12
  have hD21 := tendsto_hilbertSchmidtNorm_basisProj_sub_zero b hT.isHilbertSchmidt_blockEntry21
  have hD22 : Tendsto (fun S : Finset ι ↦
      (basisProj b S ∘L T.blockEntry22 ∘L basisProj b S - T.blockEntry22).nuclearENorm.toReal)
      atTop (𝓝 0) := by
    obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
      exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT.mem_traceClass_blockEntry22
    have h1 := tendsto_hilbertSchmidtNorm_basisProj_sub_id_left b hS₂.adjoint
    have h2 := tendsto_hilbertSchmidtNorm_comp_basisProj_sub_id_right b hS₁
    have hlim22 : Tendsto (fun S : Finset ι ↦
        ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L (S₂†)).hilbertSchmidtNorm *
            S₁.hilbertSchmidtNorm +
          (S₂†).hilbertSchmidtNorm *
            (S₁ ∘L (basisProj b S - ContinuousLinearMap.id ℂ H)).hilbertSchmidtNorm)
        atTop (𝓝 0) := by
      simpa using (h1.mul_const S₁.hilbertSchmidtNorm).add (h2.const_mul (S₂†).hilbertSchmidtNorm)
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun S ↦ ?_) hlim22
    have hsplit : basisProj b S ∘L T.blockEntry22 ∘L basisProj b S - T.blockEntry22 =
        ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L (S₂†)) ∘L (S₁ ∘L basisProj b S) +
          S₂† ∘L (S₁ ∘L (basisProj b S - ContinuousLinearMap.id ℂ H)) := by
      rw [hfac]; ext x; simp
    have hS1Q : (S₁ ∘L basisProj b S).hilbertSchmidtNorm ≤ S₁.hilbertSchmidtNorm := by
      have hc := hilbertSchmidtNorm_comp_comp_le_of_opNorm_le zero_le_one
        ContinuousLinearMap.norm_id_le (norm_basisProj_le b S) hS₁
      rwa [ContinuousLinearMap.id_comp, one_mul, mul_one] at hc
    have ht1_nn : 0 ≤ ((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L (S₂†)).hilbertSchmidtNorm *
        S₁.hilbertSchmidtNorm :=
      mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)
    have ht2_nn : 0 ≤ (S₂†).hilbertSchmidtNorm *
        (S₁ ∘L (basisProj b S - ContinuousLinearMap.id ℂ H)).hilbertSchmidtNorm :=
      mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)
    have hne1 : (((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L (S₂†)) ∘L
          (S₁ ∘L basisProj b S)).nuclearENorm ≤
        ENNReal.ofReal
          (((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L (S₂†)).hilbertSchmidtNorm *
            S₁.hilbertSchmidtNorm) :=
      ((hS₂.adjoint.comp_left _).nuclearENorm_comp_le_ofReal (hS₁.comp_right _)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hS1Q (hilbertSchmidtNorm_nonneg _)))
    have hne2 := hS₂.adjoint.nuclearENorm_comp_le_ofReal
      (hS₁.comp_right (basisProj b S - ContinuousLinearMap.id ℂ H))
    have hne_all :
        (basisProj b S ∘L T.blockEntry22 ∘L basisProj b S - T.blockEntry22).nuclearENorm ≤
        ENNReal.ofReal (((basisProj b S - ContinuousLinearMap.id ℂ H) ∘L (S₂†)).hilbertSchmidtNorm *
            S₁.hilbertSchmidtNorm +
          (S₂†).hilbertSchmidtNorm *
            (S₁ ∘L (basisProj b S - ContinuousLinearMap.id ℂ H)).hilbertSchmidtNorm) := by
      rw [hsplit, ENNReal.ofReal_add ht1_nn ht2_nn]
      exact (nuclearENorm_add_le _ _).trans (add_le_add hne1 hne2)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hne_all).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg ht1_nn ht2_nn))
  let f11 : Finset ι → ℝ := fun S ↦
    (B.V ∘L (basisProj b S ∘L T.blockEntry11 ∘L basisProj b S - T.blockEntry11) ∘L
      (B.V†)).nuclearENorm.toReal
  let f12 : Finset ι → ℝ := fun S ↦
    (basisProj b S ∘L T.blockEntry12 ∘L basisProj b S - T.blockEntry12).hilbertSchmidtNorm
  let f21 : Finset ι → ℝ := fun S ↦
    (basisProj b S ∘L T.blockEntry21 ∘L basisProj b S - T.blockEntry21).hilbertSchmidtNorm
  let f22 : Finset ι → ℝ := fun S ↦
    (basisProj b S ∘L T.blockEntry22 ∘L basisProj b S - T.blockEntry22).nuclearENorm.toReal
  have hlim : Tendsto (fun S : Finset ι ↦
      f11 S + (B.V.hilbertSchmidtNorm * f12 S * ‖(conjOp J B.U)†‖ +
        (‖conjOp J B.U‖ * f21 S * (B.V†).hilbertSchmidtNorm +
          ‖conjOp J B.U‖ * f22 S * ‖(conjOp J B.U)†‖))) atTop (𝓝 0) := by
    have ht2 : Tendsto (fun S ↦ B.V.hilbertSchmidtNorm * f12 S * ‖(conjOp J B.U)†‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        (hD12.const_mul B.V.hilbertSchmidtNorm).mul_const ‖(conjOp J B.U)†‖
    have ht3 : Tendsto (fun S ↦ ‖conjOp J B.U‖ * f21 S * (B.V†).hilbertSchmidtNorm)
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        (hD21.const_mul ‖conjOp J B.U‖).mul_const (B.V†).hilbertSchmidtNorm
    have ht4 : Tendsto (fun S ↦ ‖conjOp J B.U‖ * f22 S * ‖(conjOp J B.U)†‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        (hD22.const_mul ‖conjOp J B.U‖).mul_const ‖(conjOp J B.U)†‖
    simpa only [add_zero] using hD11.add (ht2.add (ht3.add ht4))
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun S ↦ ?_) hlim
  let T₁ := B.V ∘L (Δ S).blockEntry11 ∘L B.V†
  let T₂ := B.V ∘L (Δ S).blockEntry12 ∘L (conjOp J B.U)†
  let T₃ := conjOp J B.U ∘L (Δ S).blockEntry21 ∘L B.V†
  let T₄ := conjOp J B.U ∘L (Δ S).blockEntry22 ∘L (conjOp J B.U)†
  have heq22 : (M S).blockEntry22 - T₀.blockEntry22 = T₁ + (T₂ + (T₃ + T₄)) := by
    rw [show (M S).blockEntry22 - T₀.blockEntry22 = (M S - T₀).blockEntry22 from by
      ext x; simp [blockEntry22_apply],
      show M S - T₀ = B.toBlockOp ∘L Δ S ∘L B.toBlockOp† from by ext z; simp [M, T₀, Δ]]
    conv_lhs =>
      arg 1
      rw [B.toBlockOp_def, ← blockOp_blockEntries (Δ S), adjoint_blockOp,
        blockOp_comp_blockOp, blockOp_comp_blockOp]
    rw [blockEntry22_blockOp]
    ext x; simp [T₁, T₂, T₃, T₄, add_assoc]
  have hΔ12 : (Δ S).blockEntry12.IsHilbertSchmidt := by
    rw [hΔ_block S, blockEntry12_blockOp]
    exact ((hT.isHilbertSchmidt_blockEntry12.comp_left _).comp_right _).sub
      hT.isHilbertSchmidt_blockEntry12
  have hΔ21 : (Δ S).blockEntry21.IsHilbertSchmidt := by
    rw [hΔ_block S, blockEntry21_blockOp]
    exact ((hT.isHilbertSchmidt_blockEntry21.comp_left _).comp_right _).sub
      hT.isHilbertSchmidt_blockEntry21
  have hΔ22 : (Δ S).blockEntry22 ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    rw [hΔ_block S, blockEntry22_blockOp]
    obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
      exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT.mem_traceClass_blockEntry22
    have hcomp_tc : basisProj b S ∘L T.blockEntry22 ∘L basisProj b S ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
      rw [hfac, show basisProj b S ∘L (S₂† ∘L S₁) ∘L basisProj b S =
        (basisProj b S ∘L S₂†) ∘L (S₁ ∘L basisProj b S) by ext x; simp]
      exact (hS₂.adjoint.comp_left _).comp_mem_traceClass (hS₁.comp_right _)
    exact Submodule.sub_mem _ hcomp_tc hT.mem_traceClass_blockEntry22
  have hne1 : T₁.nuclearENorm ≤ ENNReal.ofReal (f11 S) := by
    have hf11_eq : T₁.nuclearENorm.toReal = f11 S := by
      dsimp [T₁, f11]; rw [hΔ_block S, blockEntry11_blockOp]
    have hlt : T₁.nuclearENorm < ∞ :=
      B.isHilbertSchmidt_V.nuclearENorm_comp_lt_top (B.isHilbertSchmidt_V.adjoint.comp_left _)
    rw [← ENNReal.ofReal_toReal hlt.ne, hf11_eq]
  have hne2 : T₂.nuclearENorm ≤
      ENNReal.ofReal (B.V.hilbertSchmidtNorm * f12 S * ‖(conjOp J B.U)†‖) := by
    have hc : ((Δ S).blockEntry12 ∘L (conjOp J B.U)†).hilbertSchmidtNorm ≤
        f12 S * ‖(conjOp J B.U)†‖ := by
      have hc0 := @hilbertSchmidtNorm_comp_comp_le_of_opNorm_le H _ _ _
        (ContinuousLinearMap.id ℂ H) (Δ S).blockEntry12 ((conjOp J B.U)†)
        1 ‖(conjOp J B.U)†‖ zero_le_one ContinuousLinearMap.norm_id_le le_rfl hΔ12
      rw [ContinuousLinearMap.id_comp, one_mul] at hc0
      simpa only [hΔ_block S, blockEntry12_blockOp, f12] using hc0
    exact (B.isHilbertSchmidt_V.nuclearENorm_comp_le_ofReal (hΔ12.comp_right _)).trans
      (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left hc (hilbertSchmidtNorm_nonneg B.V)).trans_eq
          (mul_assoc _ _ _).symm))
  have hne3 : T₃.nuclearENorm ≤ ENNReal.ofReal
      (‖conjOp J B.U‖ * f21 S * (B.V†).hilbertSchmidtNorm) := by
    have hass : T₃ = (conjOp J B.U ∘L (Δ S).blockEntry21) ∘L B.V† := by ext x; simp [T₃]
    have hc : (conjOp J B.U ∘L (Δ S).blockEntry21).hilbertSchmidtNorm ≤
        ‖conjOp J B.U‖ * f21 S := by
      have hc0 := @hilbertSchmidtNorm_comp_comp_le_of_opNorm_le H _ _ _
        (conjOp J B.U) (Δ S).blockEntry21 (ContinuousLinearMap.id ℂ H)
        ‖conjOp J B.U‖ 1 (norm_nonneg (conjOp J B.U)) le_rfl ContinuousLinearMap.norm_id_le hΔ21
      rw [ContinuousLinearMap.comp_id, mul_one] at hc0
      simpa only [hΔ_block S, blockEntry21_blockOp, f21] using hc0
    rw [hass]
    exact ((hΔ21.comp_left (conjOp J B.U)).nuclearENorm_comp_le_ofReal
      B.isHilbertSchmidt_V.adjoint).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hc (hilbertSchmidtNorm_nonneg (B.V†))))
  have hne4 : T₄.nuclearENorm ≤
      ENNReal.ofReal (‖conjOp J B.U‖ * f22 S * ‖(conjOp J B.U)†‖) := by
    have hcomp := nuclearENorm_comp_comp_le (conjOp J B.U) (Δ S).blockEntry22
      ((conjOp J B.U)†)
    have hlt : (Δ S).blockEntry22.nuclearENorm < ∞ :=
      (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top).mp
        ((TauCeti.mem_nuclearOperators_iff_mem_traceClass).mpr hΔ22)
    have hf22_eq : (Δ S).blockEntry22.nuclearENorm.toReal = f22 S := by
      dsimp [f22]; rw [hΔ_block S, blockEntry22_blockOp]
    calc T₄.nuclearENorm
        ≤ ‖conjOp J B.U‖ₑ * (Δ S).blockEntry22.nuclearENorm * ‖(conjOp J B.U)†‖ₑ := hcomp
      _ = ENNReal.ofReal ‖conjOp J B.U‖ * ENNReal.ofReal (f22 S) *
            ENNReal.ofReal ‖(conjOp J B.U)†‖ := by
          rw [ofReal_norm, ofReal_norm, ← ENNReal.ofReal_toReal hlt.ne, hf22_eq]
      _ = ENNReal.ofReal (‖conjOp J B.U‖ * f22 S * ‖(conjOp J B.U)†‖) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg _),
            ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)]
  have hb2_nn : 0 ≤ B.V.hilbertSchmidtNorm * f12 S * ‖(conjOp J B.U)†‖ :=
    mul_nonneg (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))
      (norm_nonneg _)
  have hb3_nn : 0 ≤ ‖conjOp J B.U‖ * f21 S * (B.V†).hilbertSchmidtNorm :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _))
      (hilbertSchmidtNorm_nonneg _)
  have hb4_nn : 0 ≤ ‖conjOp J B.U‖ * f22 S * ‖(conjOp J B.U)†‖ :=
    mul_nonneg (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg) (norm_nonneg _)
  have hne_all : ((M S).blockEntry22 - T₀.blockEntry22).nuclearENorm ≤
      ENNReal.ofReal (f11 S + (B.V.hilbertSchmidtNorm * f12 S *
          ‖(conjOp J B.U)†‖ +
        (‖conjOp J B.U‖ * f21 S * (B.V†).hilbertSchmidtNorm +
          ‖conjOp J B.U‖ * f22 S * ‖(conjOp J B.U)†‖))) := by
    rw [heq22, ENNReal.ofReal_add ENNReal.toReal_nonneg
        (add_nonneg hb2_nn (add_nonneg hb3_nn hb4_nn)),
      ENNReal.ofReal_add hb2_nn (add_nonneg hb3_nn hb4_nn), ENNReal.ofReal_add hb3_nn hb4_nn]
    exact (nuclearENorm_add_le _ _).trans (add_le_add hne1
      ((nuclearENorm_add_le _ _).trans (add_le_add hne2
        ((nuclearENorm_add_le _ _).trans (add_le_add hne3 hne4)))))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hne_all).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg ENNReal.toReal_nonneg
      (add_nonneg hb2_nn (add_nonneg hb3_nn hb4_nn))))

private lemma tendsto_dGammaGen_sandwich_splitBasis {ι : Type*} {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ) (b : HilbertBasis ι ℂ H)
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT : IsGenSecondQuantAdmissible T)
    (Ψ : (numberOp (H := H)).domain) :
    let Q : Finset ι → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
      fun S ↦ blockOp (basisProj b S) 0 0 (basisProj b S)
    let M : Finset ι → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
      fun S ↦ B.toBlockOp ∘L (Q S ∘L T ∘L Q S) ∘L B.toBlockOp†
    ∀ (hM : ∀ S, IsGenSecondQuantAdmissible (M S)),
      Tendsto (fun S : Finset ι ↦ dGammaGen J (M S) (hM S) 0 Ψ)
        atTop (𝓝 (dGammaGen J (B.toBlockOp ∘L T ∘L B.toBlockOp†)
          (isGenSecondQuantAdmissible_bogoliubovConj B hT) 0 Ψ)) := by
  intro Q M hM
  let T₀ := B.toBlockOp ∘L T ∘L B.toBlockOp†
  have hT₀ : IsGenSecondQuantAdmissible T₀ := isGenSecondQuantAdmissible_bogoliubovConj B hT
  have hP_norm : ∀ S : Finset ι, ‖basisProj b S‖ ≤ 1 := norm_basisProj_le b
  have hQ_norm : ∀ S : Finset ι, ‖Q S‖ ≤ 1 := fun S ↦ norm_blockOp_diag_le (hP_norm S)
  have hQ_lim : ∀ x : WithLp 2 (H × H), Tendsto (fun S : Finset ι ↦ Q S x) atTop (𝓝 x) :=
    fun x ↦ ((WithLp.prod_continuous_toLp 2 H H).continuousAt.tendsto.comp
      ((tendsto_basisProj_apply b x.fst).prodMk_nhds (tendsto_basisProj_apply b x.snd))).congr'
      (Eventually.of_forall fun S ↦ by simp [Q])
  let C₁ : ℝ := ‖B.toBlockOp‖ * ‖T‖ * ‖B.toBlockOp†‖
  have hM_norm : ∀ S : Finset ι, ‖M S‖ ≤ C₁ := fun S ↦ by
    have h₁ := opNorm_comp_le (B.toBlockOp ∘L (Q S ∘L T ∘L Q S)) (B.toBlockOp†)
    have h₂ := opNorm_comp_le B.toBlockOp (Q S ∘L T ∘L Q S)
    have h₃ := opNorm_comp_le (Q S ∘L T) (Q S)
    have h₄ := opNorm_comp_le (Q S) T
    calc ‖M S‖ ≤ ‖B.toBlockOp ∘L (Q S ∘L T ∘L Q S)‖ * ‖B.toBlockOp†‖ := h₁
      _ ≤ (‖B.toBlockOp‖ * ‖Q S ∘L T ∘L Q S‖) * ‖B.toBlockOp†‖ :=
          mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
      _ ≤ (‖B.toBlockOp‖ * (‖Q S ∘L T‖ * ‖Q S‖)) * ‖B.toBlockOp†‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (‖B.toBlockOp‖ * ((‖Q S‖ * ‖T‖) * 1)) * ‖B.toBlockOp†‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul h₄ (hQ_norm S) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
            (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (‖B.toBlockOp‖ * ((1 * ‖T‖) * 1)) * ‖B.toBlockOp†‖ := by gcongr; exact hQ_norm S
      _ = C₁ := by dsimp [C₁]; ring
  have h11_norm : ∀ S : Finset ι, ‖(M S).blockEntry11‖ ≤ C₁ := fun S ↦
    (opNorm_blockEntry11_le (M S)).trans (hM_norm S)
  have h22_norm : ∀ S : Finset ι, ‖(M S).blockEntry22‖ ≤ C₁ := fun S ↦
    (opNorm_blockEntry22_le (M S)).trans (hM_norm S)
  have h11_lim : ∀ x : H,
      Tendsto (fun S : Finset ι ↦ (M S).blockEntry11 x) atTop (𝓝 (T₀.blockEntry11 x)) := by
    intro x
    let z := (B.toBlockOp†) (WithLp.toLp 2 (x, (0 : H)))
    have hQTQ : Tendsto (fun S : Finset ι ↦ Q S (T (Q S z - z)) + Q S (T z)) atTop (𝓝 (T z)) := by
      have h1 : Tendsto (fun S : Finset ι ↦ Q S (T (Q S z - z))) atTop (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun S ↦ ?_)
          (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp
            ((T.continuous.tendsto z).comp (hQ_lim z))).const_mul 1)
        rw [sub_zero]
        have hnb : ‖Q S (T (Q S z - z))‖ ≤ ‖T (Q S z - z)‖ :=
          ((Q S).le_opNorm _).trans (by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hQ_norm S) (norm_nonneg _))
        simpa only [map_sub] using hnb
      simpa using h1.add (hQ_lim (T z))
    have hQTQ' : Tendsto (fun S : Finset ι ↦ (Q S ∘L T ∘L Q S) z) atTop (𝓝 (T z)) :=
      hQTQ.congr fun S ↦ by simp
    have hlim := ((WithLp.fstL 2 ℂ H H).continuous.tendsto _).comp
      ((B.toBlockOp.continuous.tendsto _).comp hQTQ')
    refine hlim.congr fun S ↦ ?_
    change (B.toBlockOp ((Q S ∘L T ∘L Q S) z)).fst = (M S).blockEntry11 x
    rw [blockEntry11_apply]; rfl
  have h12_hs := tendsto_sandwich_blockEntry12 B b hT
  have h21_hs := tendsto_sandwich_blockEntry21 B b hT
  have h22_nuc := tendsto_sandwich_blockEntry22 B b hT
  have hterm1 := tendsto_dGammaBounded_of_tendsto_sot h11_norm h11_lim Ψ
  have hterm2 : Tendsto (fun S : Finset ι ↦ pairCreateOp J (M S).blockEntry12
      (hM S).isHilbertSchmidt_blockEntry12 Ψ) atTop
      (𝓝 (pairCreateOp J T₀.blockEntry12 hT₀.isHilbertSchmidt_blockEntry12 Ψ)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun S ↦ norm_pairCreateOp_sub_le J _ hT₀.isHilbertSchmidt_blockEntry12 Ψ)
      (by simpa using (h12_hs.const_mul 3).mul_const (‖numberOp Ψ‖ + ‖(Ψ : SymFock H)‖))
  have hterm3 : Tendsto (fun S : Finset ι ↦ pairAnnihilOp J (M S).blockEntry21
      (hM S).isHilbertSchmidt_blockEntry21 Ψ) atTop
      (𝓝 (pairAnnihilOp J T₀.blockEntry21 hT₀.isHilbertSchmidt_blockEntry21 Ψ)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun S ↦ norm_pairAnnihilOp_sub_le J _ hT₀.isHilbertSchmidt_blockEntry21 Ψ)
      (by simpa using h21_hs.mul_const ‖numberOp Ψ‖)
  have h22_op : ∀ x : H, Tendsto (fun S : Finset ι ↦ antiConjOp J (((M S).blockEntry22)†) x)
      atTop (𝓝 (antiConjOp J (T₀.blockEntry22†) x)) := fun x ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun S ↦ ?_) (by simpa using h22_nuc.mul_const ‖x‖)
    have hsub_eq : antiConjOp J (((M S).blockEntry22)†) x - antiConjOp J (T₀.blockEntry22†) x =
        antiConjOp J (((M S).blockEntry22 - T₀.blockEntry22)†) x := by
      simp [antiConjOp_apply, map_sub]
    rw [hsub_eq]
    refine ((antiConjOp J _).le_opNorm x).trans ?_
    rw [norm_antiConjOp, ContinuousLinearMap.adjoint.norm_map]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
    have hn : ((M S).blockEntry22 - T₀.blockEntry22).nuclearENorm ≠ ∞ := by
      have hsub := ((hM S).sub hT₀).mem_traceClass_blockEntry22
      rw [show (M S - T₀).blockEntry22 = (M S).blockEntry22 - T₀.blockEntry22 from by ext z; simp]
        at hsub
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule, lt_top_iff_ne_top] using hsub
    have hen : ‖(M S).blockEntry22 - T₀.blockEntry22‖ₑ ≤
        ENNReal.ofReal ((M S).blockEntry22 - T₀.blockEntry22).nuclearENorm.toReal := by
      have h0 := enorm_le_nuclearENorm ((M S).blockEntry22 - T₀.blockEntry22)
      rwa [← ENNReal.ofReal_toReal hn] at h0
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (by simpa [ofReal_norm] using hen)
  have hterm4 := tendsto_dGammaBounded_of_tendsto_sot
    (F := fun S ↦ antiConjOp J (((M S).blockEntry22)†))
    (B := antiConjOp J (T₀.blockEntry22†)) (C := C₁)
    (fun S ↦ by rw [norm_antiConjOp, ContinuousLinearMap.adjoint.norm_map]; exact h22_norm S)
    h22_op Ψ
  have htr_lim : Tendsto (fun S : Finset ι ↦ (M S).blockEntry22.operatorTrace)
      atTop (𝓝 T₀.blockEntry22.operatorTrace) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun S ↦ ?_) h22_nuc
    have hsub := ((hM S).sub hT₀).mem_traceClass_blockEntry22
    rw [show (M S - T₀).blockEntry22 = (M S).blockEntry22 - T₀.blockEntry22 from by ext z; simp]
      at hsub
    have hadd := operatorTrace_add_of_mem_traceClass hsub hT₀.mem_traceClass_blockEntry22
    rw [sub_add_cancel] at hadd
    rw [← eq_sub_of_add_eq hadd.symm]
    exact norm_operatorTrace_le_nuclearENorm hsub
  have hsum := (((hterm1.add hterm2).add hterm3).add hterm4).add
    (htr_lim.smul_const (Ψ : SymFock H))
  let Ψs : (numberOpSqrt (H := H)).domain := ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩
  have hf0 : (fieldOp (0 : H) Ψs : SymFock H) = 0 := by
    have hnf := norm_fieldOp_le (0 : H) Ψs
    have hle : ‖(fieldOp (0 : H) Ψs : SymFock H)‖ ≤ 0 := by
      rw [norm_zero, mul_zero, zero_mul] at hnf; exact hnf
    exact norm_le_zero_iff.mp hle
  have hdGammaGen_zero_apply : ∀ (A : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
      (hA : IsGenSecondQuantAdmissible A),
      (dGammaGen J A hA 0 Ψ : SymFock H) =
        (dGammaBounded A.blockEntry11 ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ :
          SymFock H) +
          (pairCreateOp J A.blockEntry12 hA.isHilbertSchmidt_blockEntry12 Ψ : SymFock H) +
          (pairAnnihilOp J A.blockEntry21 hA.isHilbertSchmidt_blockEntry21 Ψ : SymFock H) +
          (dGammaBounded (antiConjOp J (A.blockEntry22†))
            ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ : SymFock H) +
          A.blockEntry22.operatorTrace • (Ψ : SymFock H) := fun A hA ↦ by
    have hdg := dGammaGen_apply J A hA 0 Ψ
    have hfl : (fieldOp (0 : H) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ : SymFock H) =
        0 := hf0
    rw [hdg, hfl, smul_zero, add_zero]
  rw [hdGammaGen_zero_apply T₀ hT₀]
  exact hsum.congr' (Eventually.of_forall fun S ↦ (hdGammaGen_zero_apply (M S) (hM S)).symm)

private lemma bogoliubovUnitary_dGammaGen_zero_conj {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) (hT : IsGenSecondQuantAdmissible T)
    (Ψ : (numberOp (H := H)).domain) :
    bogoliubovUnitary B
        (dGammaGen J T hT 0 ⟨(bogoliubovUnitary B).symm Ψ.1,
          bogoliubovUnitary_symm_mem_numberOp_domain B Ψ.2⟩) =
      dGammaGen J (B.toBlockOp ∘L T ∘L B.toBlockOp†)
        (isGenSecondQuantAdmissible_bogoliubovConj B hT) 0 Ψ := by
  let U := bogoliubovUnitary B
  have hΨ_dom : U.symm Ψ.1 ∈ (numberOp (H := H)).domain :=
    bogoliubovUnitary_symm_mem_numberOp_domain B Ψ.2
  let Φ : (numberOp (H := H)).domain := ⟨U.symm Ψ.1, hΨ_dom⟩
  let ι := (exists_hilbertBasis ℂ H).choose
  let b : HilbertBasis ι ℂ H := (exists_hilbertBasis ℂ H).choose_spec.choose
  let Q : Finset ι → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    fun S ↦ blockOp (basisProj b S) 0 0 (basisProj b S)
  let M : Finset ι → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    fun S ↦ B.toBlockOp ∘L (Q S ∘L T ∘L Q S) ∘L B.toBlockOp†
  have hM_eq : ∀ S : Finset ι, M S =
      ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ S, ∑ q ∈ (Finset.univ : Finset Bool) ×ˢ S,
        ⟪splitBasisVec b p, T (splitBasisVec b q)⟫_ℂ •
          rankOne ℂ (B.toBlockOp (splitBasisVec b p)) (B.toBlockOp (splitBasisVec b q)) := by
    intro S
    have hsp := splitProj_comp_comp_splitProj b T S
    dsimp only at hsp
    have h1 : B.toBlockOp ∘L (Q S ∘L T ∘L Q S) ∘L B.toBlockOp† =
        B.toBlockOp ∘L (∑ p ∈ (Finset.univ : Finset Bool) ×ˢ S,
          ∑ q ∈ (Finset.univ : Finset Bool) ×ˢ S,
            ⟪splitBasisVec b p, T (splitBasisVec b q)⟫_ℂ •
              rankOne ℂ (splitBasisVec b p) (splitBasisVec b q)) ∘L B.toBlockOp† := by rw [hsp]
    dsimp only [M]
    rw [h1, finset_sum_comp, comp_finset_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [finset_sum_comp, comp_finset_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_comp, comp_smul, bogoliubov_rankOne_comp]
  have hadm₁ : ∀ p q : Bool × ι, IsGenSecondQuantAdmissible
      (⟪splitBasisVec b p, T (splitBasisVec b q)⟫_ℂ •
        rankOne ℂ (B.toBlockOp (splitBasisVec b p)) (B.toBlockOp (splitBasisVec b q))) :=
    fun p q ↦ (isGenSecondQuantAdmissible_rankOne _ _).smul _
  have hadm₂ : ∀ p : Bool × ι, ∀ S : Finset ι, IsGenSecondQuantAdmissible
      (∑ q ∈ (Finset.univ : Finset Bool) ×ˢ S,
        ⟪splitBasisVec b p, T (splitBasisVec b q)⟫_ℂ •
          rankOne ℂ (B.toBlockOp (splitBasisVec b p)) (B.toBlockOp (splitBasisVec b q))) :=
    fun p S ↦ isGenSecondQuantAdmissible_finset_sum ((Finset.univ : Finset Bool) ×ˢ S) _ (hadm₁ p)
  have hM_adm : ∀ S : Finset ι, IsGenSecondQuantAdmissible (M S) := fun S ↦ by
    rw [hM_eq S]; exact isGenSecondQuantAdmissible_finset_sum _ _ fun p ↦ hadm₂ p S
  have hsplit := tendsto_dGammaGen_splitHilbertBasis J hJ b T hT 0 Φ
  have hsplit_zero : Tendsto (fun S : Finset ι ↦
      ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ S,
        ∑ q ∈ (Finset.univ : Finset Bool) ×ˢ S,
          ⟪splitBasisVec b p, T (splitBasisVec b q)⟫_ℂ •
            genCreateOp J (splitBasisVec b p)
              ⟨genAnnihilOp J (splitBasisVec b q)
                  ⟨Φ.1, numberOp_domain_le_numberOpSqrt_domain Φ.2⟩,
                genAnnihilOp_mem_numberOpSqrt_domain J (splitBasisVec b q) Φ.2⟩)
      atTop (𝓝 (dGammaGen J T hT 0 Φ)) := by
    refine hsplit.congr fun S ↦ ?_
    have hqz : qMap J (0 : H) = 0 := map_zero _
    simp only [hqz, inner_zero_right, inner_zero_left, zero_smul, add_zero, Finset.sum_const_zero]
  have hlim₁ : Tendsto (fun S : Finset ι ↦
      U (∑ p ∈ (Finset.univ : Finset Bool) ×ˢ S,
        ∑ q ∈ (Finset.univ : Finset Bool) ×ˢ S,
          ⟪splitBasisVec b p, T (splitBasisVec b q)⟫_ℂ •
            genCreateOp J (splitBasisVec b p)
              ⟨genAnnihilOp J (splitBasisVec b q)
                  ⟨Φ.1, numberOp_domain_le_numberOpSqrt_domain Φ.2⟩,
                genAnnihilOp_mem_numberOpSqrt_domain J (splitBasisVec b q) Φ.2⟩))
      atTop (𝓝 (U (dGammaGen J T hT 0 Φ))) :=
    (U.continuous.tendsto _).comp hsplit_zero
  have hlim₁' : Tendsto (fun S : Finset ι ↦ (dGammaGen J (M S) (hM_adm S) 0 Ψ : SymFock H))
      atTop (𝓝 (U (dGammaGen J T hT 0 Φ))) := by
    refine hlim₁.congr fun S ↦ ?_
    rw [map_sum]
    have hterm : ∀ p ∈ (Finset.univ : Finset Bool) ×ˢ S,
        U (∑ q ∈ (Finset.univ : Finset Bool) ×ˢ S,
          ⟪splitBasisVec b p, T (splitBasisVec b q)⟫_ℂ •
            genCreateOp J (splitBasisVec b p)
              ⟨genAnnihilOp J (splitBasisVec b q)
                  ⟨Φ.1, numberOp_domain_le_numberOpSqrt_domain Φ.2⟩,
                genAnnihilOp_mem_numberOpSqrt_domain J (splitBasisVec b q) Φ.2⟩) =
        dGammaGen J (∑ q ∈ (Finset.univ : Finset Bool) ×ˢ S,
          ⟪splitBasisVec b p, T (splitBasisVec b q)⟫_ℂ •
            rankOne ℂ (B.toBlockOp (splitBasisVec b p)) (B.toBlockOp (splitBasisVec b q)))
          (hadm₂ p S) 0 Ψ := by
      intro p _
      rw [map_sum, ← dGammaGen_finset_sum_zero J ((Finset.univ : Finset Bool) ×ˢ S)
        (fun q ↦ ⟪splitBasisVec b p, T (splitBasisVec b q)⟫_ℂ •
          rankOne ℂ (B.toBlockOp (splitBasisVec b p)) (B.toBlockOp (splitBasisVec b q)))
        (hadm₁ p) (hadm₂ p S) Ψ]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, dGammaGen_smul_zero J _ (isGenSecondQuantAdmissible_rankOne _ _) Ψ,
        dGammaGen_rankOne_zero_pair]
      congr 1
      exact dGammaGen_splitBasis_conj_step B (splitBasisVec b p) (splitBasisVec b q) Ψ hΨ_dom
    rw [Finset.sum_congr rfl hterm,
      dGammaGen_finset_sum_zero J ((Finset.univ : Finset Bool) ×ˢ S)
        (fun p ↦ ∑ q ∈ (Finset.univ : Finset Bool) ×ˢ S,
          ⟪splitBasisVec b p, T (splitBasisVec b q)⟫_ℂ •
            rankOne ℂ (B.toBlockOp (splitBasisVec b p)) (B.toBlockOp (splitBasisVec b q)))
        (fun p ↦ hadm₂ p S)
        (isGenSecondQuantAdmissible_finset_sum _ _ fun p ↦ hadm₂ p S) Ψ]
    exact dGammaGen_congr_op J _ (hM_adm S) (hM_eq S).symm 0 Ψ
  have hlim₂ := tendsto_dGammaGen_sandwich_splitBasis B b hT Ψ hM_adm
  exact tendsto_nhds_unique hlim₁' hlim₂

/-- **Bogoliubov conjugation of generalized second quantization `dGammaGen`**:
for every Bogoliubov generator `B`, admissible operator `T` on `WithLp 2 (H × H)`, displacement
`y : H`, and `Ψ ∈ (numberOp).domain`,
`bogoliubovUnitary B (dGammaGen J T hT y ((bogoliubovUnitary B).symm Ψ)) =
  dGammaGen J (B.toBlockOp ∘L T ∘L B.toBlockOp†) hConj
    ((1 / 2 : ℂ) • qMapAdjoint J (B.toBlockOp (qMap J y))) Ψ`. -/
theorem bogoliubovUnitary_dGammaGen_bogoliubovUnitary_symm {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) (hT : IsGenSecondQuantAdmissible T)
    (y : H) (Ψ : (numberOp (H := H)).domain) :
    bogoliubovUnitary B
        (dGammaGen J T hT y ⟨(bogoliubovUnitary B).symm Ψ.1,
          bogoliubovUnitary_symm_mem_numberOp_domain B Ψ.2⟩) =
      dGammaGen J (B.toBlockOp ∘L T ∘L B.toBlockOp†)
        (isGenSecondQuantAdmissible_bogoliubovConj B hT)
        ((1 / 2 : ℂ) • qMapAdjoint J (B.toBlockOp (qMap J y))) Ψ := by
  let U := bogoliubovUnitary B
  let Ψs : (numberOpSqrt (H := H)).domain := ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩
  have hΨ_dom : U.symm Ψ.1 ∈ (numberOp (H := H)).domain :=
    bogoliubovUnitary_symm_mem_numberOp_domain B Ψ.2
  let Φ : (numberOp (H := H)).domain := ⟨U.symm Ψ.1, hΨ_dom⟩
  have hsplit_lhs : dGammaGen J T hT y Φ = dGammaGen J T hT 0 Φ +
      (2 : ℂ) • genAnnihilOp J (qMap J y)
        ⟨U.symm Ψ.1, numberOp_domain_le_numberOpSqrt_domain hΨ_dom⟩ :=
    dGammaGen_split_zero_y hJ hT y Φ
  have hlin_conj : U ((2 : ℂ) • genAnnihilOp J (qMap J y)
      ⟨U.symm Ψ.1, numberOp_domain_le_numberOpSqrt_domain hΨ_dom⟩) =
      (2 : ℂ) • genAnnihilOp J
        (qMap J ((1 / 2 : ℂ) • qMapAdjoint J (B.toBlockOp (qMap J y)))) Ψs := by
    rw [map_smul, bogoliubovUnitary_genAnnihilOp B (qMap J y) Ψs,
      qMap_half_qMapAdjoint_toBlockOp_qMap B y]
  have hquad_conj : U (dGammaGen J T hT 0 Φ) =
      dGammaGen J (B.toBlockOp ∘L T ∘L B.toBlockOp†)
        (isGenSecondQuantAdmissible_bogoliubovConj B hT) 0 Ψ :=
    bogoliubovUnitary_dGammaGen_zero_conj B T hT Ψ
  have hLHS : bogoliubovUnitary B
        (dGammaGen J T hT y ⟨(bogoliubovUnitary B).symm Ψ.1,
          bogoliubovUnitary_symm_mem_numberOp_domain B Ψ.2⟩) =
      U (dGammaGen J T hT y Φ) := rfl
  have hrhs := dGammaGen_split_zero_y hJ (isGenSecondQuantAdmissible_bogoliubovConj B hT)
    ((1 / 2 : ℂ) • qMapAdjoint J (B.toBlockOp (qMap J y))) Ψ
  change _ = (dGammaGen J (B.toBlockOp ∘L T ∘L B.toBlockOp†)
    (isGenSecondQuantAdmissible_bogoliubovConj B hT)
    ((1 / 2 : ℂ) • qMapAdjoint J (B.toBlockOp (qMap J y))) Ψ : SymFock H)
  rw [hrhs, hLHS, hsplit_lhs, map_add, hlin_conj, hquad_conj]
  rfl

/-- **Inverse Bogoliubov conjugation of generalized second quantization `dGammaGen`**:
for every Bogoliubov generator `B`, admissible operator `T` on `WithLp 2 (H × H)`, displacement
`y : H`, and `Ψ ∈ (numberOp).domain`,
`(bogoliubovUnitary B).symm (dGammaGen J T hT y (bogoliubovUnitary B Ψ)) =
  dGammaGen J (B.inv.toBlockOp ∘L T ∘L B.inv.toBlockOp†) hConj
    ((1 / 2 : ℂ) • qMapAdjoint J (B.inv.toBlockOp (qMap J y))) Ψ`. -/
theorem bogoliubovUnitary_symm_dGammaGen_bogoliubovUnitary {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) (hT : IsGenSecondQuantAdmissible T)
    (y : H) (Ψ : (numberOp (H := H)).domain) :
    (bogoliubovUnitary B).symm
        (dGammaGen J T hT y ⟨bogoliubovUnitary B Ψ.1,
          bogoliubovUnitary_mem_numberOp_domain B Ψ.2⟩) =
      dGammaGen J (B.inv.toBlockOp ∘L T ∘L B.inv.toBlockOp†)
        (isGenSecondQuantAdmissible_bogoliubovConj B.inv hT)
        ((1 / 2 : ℂ) • qMapAdjoint J (B.inv.toBlockOp (qMap J y))) Ψ := by
  let U := bogoliubovUnitary B
  let Φ : (numberOp (H := H)).domain := ⟨U Ψ.1, bogoliubovUnitary_mem_numberOp_domain B Ψ.2⟩
  have h1 : dGammaGen J T hT y Φ =
      U (dGammaGen J (B.inv.toBlockOp ∘L T ∘L B.inv.toBlockOp†)
          (isGenSecondQuantAdmissible_bogoliubovConj B.inv hT)
          ((1 / 2 : ℂ) • qMapAdjoint J (B.inv.toBlockOp (qMap J y))) Ψ) := by
    let S₀ := B.inv.toBlockOp ∘L T ∘L B.inv.toBlockOp†
    have hS₀ : IsGenSecondQuantAdmissible S₀ := isGenSecondQuantAdmissible_bogoliubovConj B.inv hT
    let y₀ := (1 / 2 : ℂ) • qMapAdjoint J (B.inv.toBlockOp (qMap J y))
    have hinv_block : B.toBlockOp ∘L S₀ ∘L B.toBlockOp† = T := by
      have hid₁ : B.toBlockOp ∘L B.inv.toBlockOp = 1 := by
        rw [← BogoliubovMap.toBlockOp_comp, BogoliubovMap.comp_inv, BogoliubovMap.toBlockOp_one]
      have hid₂ : B.inv.toBlockOp† ∘L B.toBlockOp† = 1 := by
        rw [← adjoint_comp, ← BogoliubovMap.toBlockOp_comp, BogoliubovMap.comp_inv,
          BogoliubovMap.toBlockOp_one, adjoint_one]
      calc B.toBlockOp ∘L (B.inv.toBlockOp ∘L T ∘L B.inv.toBlockOp†) ∘L B.toBlockOp†
          = (B.toBlockOp ∘L B.inv.toBlockOp) ∘L T ∘L (B.inv.toBlockOp† ∘L B.toBlockOp†) := by
              ext z; simp
        _ = 1 ∘L T ∘L 1 := by rw [hid₁, hid₂]
        _ = T := by ext z; simp
    have hy₀ : (1 / 2 : ℂ) • qMapAdjoint J (B.toBlockOp (qMap J y₀)) = y := by
      have hq : qMap J y₀ = B.inv.toBlockOp (qMap J y) :=
        qMap_half_qMapAdjoint_toBlockOp_qMap B.inv y
      have hBq : B.toBlockOp (qMap J y₀) = qMap J y := by
        rw [hq, ← ContinuousLinearMap.comp_apply, ← BogoliubovMap.toBlockOp_comp,
          BogoliubovMap.comp_inv, BogoliubovMap.toBlockOp_one]; rfl
      rw [hBq, qMapAdjoint_qMap hJ y, smul_smul]; norm_num
    have hfwd := bogoliubovUnitary_dGammaGen_bogoliubovUnitary_symm B S₀ hS₀ y₀ Φ
    have hΨ_sub : (⟨U.symm Φ.1, bogoliubovUnitary_symm_mem_numberOp_domain B Φ.2⟩ :
        (numberOp (H := H)).domain) = Ψ := Subtype.ext (U.symm_apply_apply Ψ.1)
    have hfwd' : U (dGammaGen J S₀ hS₀ y₀ Ψ) =
        dGammaGen J (B.toBlockOp ∘L S₀ ∘L B.toBlockOp†)
          (isGenSecondQuantAdmissible_bogoliubovConj B hS₀)
          ((1 / 2 : ℂ) • qMapAdjoint J (B.toBlockOp (qMap J y₀))) Φ := by
      rw [← hΨ_sub]; exact hfwd
    have hy₀_dgamma : dGammaGen J (B.toBlockOp ∘L S₀ ∘L B.toBlockOp†)
        (isGenSecondQuantAdmissible_bogoliubovConj B hS₀)
        ((1 / 2 : ℂ) • qMapAdjoint J (B.toBlockOp (qMap J y₀))) Φ =
        dGammaGen J (B.toBlockOp ∘L S₀ ∘L B.toBlockOp†)
          (isGenSecondQuantAdmissible_bogoliubovConj B hS₀) y Φ := by rw [hy₀]
    exact ((hfwd'.trans hy₀_dgamma).trans
      (dGammaGen_congr_op J (isGenSecondQuantAdmissible_bogoliubovConj B hS₀) hT hinv_block
        y Φ)).symm
  exact U.symm_apply_eq.mpr h1

end DGammaGenConj

/-! ### 2. Concrete Non-Vacuity Witness on `ℂ` -/

section ConcreteWitnesses

/-- Concrete nontrivial Bogoliubov conjugation witness on `H = ℂ`:
taking $V = 1$, $U = \sqrt{2}$, $F = (1, 0)$, and $y = 1$, conjugating `dGammaGen` with $T = 0$
yields `2 • genAnnihilOp J (B.toBlockOp (qMap J 1)) vacuum`. -/
theorem bogoliubov_complex_witness :
    let B := BogoliubovMap.ofPosComm complexConjEquiv isConjugation_complexConjEquiv
      (1 : ℂ →L[ℂ] ℂ) isHilbertSchmidt_id_complex zero_le_one
      isConjugation_complexConjEquiv.conjOp_one
    bogoliubovUnitary B
        (dGammaGen complexConjEquiv 0 isGenSecondQuantAdmissible_zero (1 : ℂ)
          ⟨(bogoliubovUnitary B).symm vacuum,
            bogoliubovUnitary_symm_mem_numberOp_domain B vacuum_mem_numberOp_domain⟩) =
      (2 : ℂ) • genAnnihilOp complexConjEquiv (B.toBlockOp (qMap complexConjEquiv (1 : ℂ)))
        ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ := by
  intro B
  let Ψ₀ : (numberOp (H := ℂ)).domain := ⟨vacuum, vacuum_mem_numberOp_domain⟩
  have h1 := bogoliubovUnitary_dGammaGen_bogoliubovUnitary_symm B 0 isGenSecondQuantAdmissible_zero
    (1 : ℂ) Ψ₀
  have h0 : (B.toBlockOp ∘L (0 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) ∘L B.toBlockOp†) = 0 := by
    ext x; simp
  have hcongr := dGammaGen_congr_op complexConjEquiv
    (isGenSecondQuantAdmissible_bogoliubovConj B isGenSecondQuantAdmissible_zero)
    isGenSecondQuantAdmissible_zero h0
    ((1 / 2 : ℂ) • qMapAdjoint complexConjEquiv (B.toBlockOp (qMap complexConjEquiv (1 : ℂ)))) Ψ₀
  have hzero := dGammaGen_zero_left isConjugation_complexConjEquiv
    ((1 / 2 : ℂ) • qMapAdjoint complexConjEquiv (B.toBlockOp (qMap complexConjEquiv (1 : ℂ)))) Ψ₀
  have hq := qMap_half_qMapAdjoint_toBlockOp_qMap B (1 : ℂ)
  change bogoliubovUnitary B
    (dGammaGen complexConjEquiv 0 isGenSecondQuantAdmissible_zero (1 : ℂ)
      ⟨(bogoliubovUnitary B).symm Ψ₀.1,
        bogoliubovUnitary_symm_mem_numberOp_domain B Ψ₀.2⟩) = _
  rw [h1, hcongr, hzero, hq]

end ConcreteWitnesses

end SymmetricFock

end
