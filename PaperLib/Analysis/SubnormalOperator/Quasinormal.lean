/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NormaloidOperator.Hyponormal
public import PaperLib.Analysis.OperatorTheory.SemispectralMeasure.Integral
public import PaperLib.Analysis.SubnormalOperator.Semispectral
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
import TauCeti.Analysis.Normed.Lp.MapCLM
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Quasinormal Operators, Subnormal Extensions, and Embry's Criterion

Further theory of subnormal and quasinormal bounded linear operators on complex Hilbert spaces:

- Closure of subnormality under restrictions to invariant subspaces (`IsSubnormal.restrict`) and
  finite `ℓ²` direct sums (`isSubnormal_piLp`).
- Simultaneous commuting unitary-and-self-adjoint dilation of an isometry commuting with a
  self-adjoint operator (`unitary_comm_extension_of_isometry_comm_selfAdjoint`), yielding Brown's
  theorem that every quasinormal operator is subnormal
  (`IsQuasinormal.commute_hyponormalIsometry_modulus`, `IsQuasinormal.isSubnormal`).
- Bundled semispectral measure `IsSubnormal.bundledSemispectralMeasure` on `ℂ` bridged to
  `IsSubnormal.semispectralMeasure` (`bundledSemispectralMeasure_op_eq`), with normalization,
  compact support, mixed-moment and radial-moment integral representations, and moment uniqueness.
- Embry's moment criterion for quasinormality (`isQuasinormal_iff_forall_adjoint_pow_mul_pow_eq`).

## Main declarations

- `ContinuousLinearMap.IsSubnormal.restrict`, `ContinuousLinearMap.isSubnormal_piLp`.
- `ContinuousLinearMap.unitary_comm_extension_of_isometry_comm_selfAdjoint`,
  `ContinuousLinearMap.IsQuasinormal.commute_hyponormalIsometry_modulus`,
  `ContinuousLinearMap.IsQuasinormal.isSubnormal`.
- `ContinuousLinearMap.IsSubnormal.bundledSemispectralMeasure`,
  `ContinuousLinearMap.IsSubnormal.bundledSemispectralMeasure_op_eq`,
  `ContinuousLinearMap.IsSubnormal.isNormalized_bundledSemispectralMeasure`,
  `ContinuousLinearMap.IsSubnormal.hasCompactSupport_bundledSemispectralMeasure`,
  `ContinuousLinearMap.IsSubnormal.adjoint_pow_mul_pow_eq_integral_bundledSemispectralMeasure`,
  `ContinuousLinearMap.IsSubnormal.adjoint_pow_mul_pow_eq_integral_norm_sq`,
  `ContinuousLinearMap.IsSubnormal.bundledSemispectralMeasure_eq_of_moments`.
- `ContinuousLinearMap.isQuasinormal_iff_forall_adjoint_pow_mul_pow_eq`.
-/

public section

noncomputable section

open MeasureTheory Filter Function Set TauCeti PaperLib.MeasureTheory.SemispectralMeasure
open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology ComplexOrder

namespace ContinuousLinearMap

universe u v

/-! ### Section 1: Invariant Restrictions and Finite `ℓ²` Direct Sums -/

section Closure

/-- The restriction of a subnormal operator to any invariant subspace is subnormal. -/
theorem IsSubnormal.restrict {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} (hT : T.IsSubnormal) {M : Submodule ℂ H}
    (hM : ∀ x ∈ M, T x ∈ M) : (T.restrict hM).IsSubnormal := by
  obtain ⟨K, _, _, _, ι, N, hN⟩ := hT
  refine ⟨K, inferInstance, inferInstance, inferInstance, ι.comp M.subtypeₗᵢ, N, hN.1,
    fun x ↦ hN.2 (x : H)⟩

/-- Finite `ℓ²` direct sum of subnormal operators on `PiLp 2 H` (`WithLp 2 (∀ r : Fin n, H r)`)
is subnormal. -/
theorem isSubnormal_piLp {n : ℕ} {H : Fin n → Type u} [∀ r, NormedAddCommGroup (H r)]
    [∀ r, InnerProductSpace ℂ (H r)]
    {T : ∀ r : Fin n, H r →L[ℂ] H r} (hT : ∀ r, (T r).IsSubnormal) :
    ((PiLp.continuousLinearEquiv 2 ℂ H).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.pi fun r ↦ (T r).comp (PiLp.proj 2 (β := H) r)))).IsSubnormal := by
  choose K instNACG instIPS instCS ι N hN using hT
  let _ := instNACG; let _ := instIPS; let _ := instCS
  let H_tot : Type u := PiLp 2 H
  let K_tot : Type u := PiLp 2 K
  let N_tot : K_tot →L[ℂ] K_tot :=
    (PiLp.continuousLinearEquiv 2 ℂ K).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun r ↦ (N r).comp (PiLp.proj 2 (β := K) r))
  let ι_lin : H_tot →ₗ[ℂ] K_tot :=
    (WithLp.linearEquiv 2 ℂ (∀ r, K r)).symm.toLinearMap.comp
      (LinearMap.pi fun r ↦ (ι r).toLinearMap.comp (PiLp.projₗ 2 (β := H) r))
  have hι_norm : ∀ x : H_tot, ‖ι_lin x‖ = ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ K_tot,
      @InnerProductSpace.norm_sq_eq_re_inner ℂ H_tot, PiLp.inner_apply, PiLp.inner_apply]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ (ι r).inner_map_map (x r) (x r)
  let N_adj_cand : K_tot →L[ℂ] K_tot :=
    (PiLp.continuousLinearEquiv 2 ℂ K).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun r ↦ (N r).adjoint.comp (PiLp.proj 2 (β := K) r))
  have hN_adj : N_tot.adjoint = N_adj_cand := by
    symm; refine (eq_adjoint_iff N_adj_cand N_tot).mpr fun x y ↦ ?_
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun r _ ↦ adjoint_inner_left (N r) (y r) (x r)
  have hN_normal : IsStarNormal N_tot := by
    rw [isStarNormal_iff_norm_eq_adjoint, hN_adj]
    intro y; refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ K_tot,
      @InnerProductSpace.norm_sq_eq_re_inner ℂ K_tot, PiLp.inner_apply, PiLp.inner_apply]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    change (‖N r (y r)‖ : ℂ) ^ 2 = (‖(N r).adjoint (y r)‖ : ℂ) ^ 2
    rw [isStarNormal_iff_norm_eq_adjoint.mp (hN r).1 (y r)]
  exact ⟨K_tot, inferInstance, inferInstance, inferInstance, ⟨ι_lin, hι_norm⟩, N_tot, hN_normal,
    fun x ↦ by ext r; exact (hN r).2 (x r)⟩

end Closure

/-! ### Section 2: Commuting Unitary-Self-Adjoint Dilation and Brown's Theorem -/

section QuasinormalSubnormal

private lemma isometry_adjoint_comp_self {H : Type u} {K : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (j : H →ₗᵢ[ℂ] K) :
    j.toContinuousLinearMap.adjoint ∘L j.toContinuousLinearMap = 1 := by
  ext x; refine ext_inner_right ℂ fun y ↦ ?_
  rw [comp_apply, adjoint_inner_left, one_apply_eq_self]
  exact j.inner_map_map x y

private def l2ConsFun {E : Type u} [NormedAddCommGroup E] (w : E)
    (f : lp (fun _ : ℕ ↦ E) 2) : ℕ → E
  | 0 => w
  | k + 1 => f k

private lemma memℓp_l2ShiftBwd {E : Type u} [NormedAddCommGroup E]
    (f : lp (fun _ : ℕ ↦ E) 2) : Memℓp (fun k : ℕ ↦ f (k + 1)) 2 := by
  refine memℓp_gen ?_
  exact (f.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).comp_injective
    fun _ _ h ↦ Nat.add_right_cancel h

private def l2ShiftBwdLin (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    lp (fun _ : ℕ ↦ E) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ E) 2 where
  toFun f := ⟨fun k ↦ f (k + 1), memℓp_l2ShiftBwd f⟩
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl

private lemma memℓp_l2Cons {E : Type u} [NormedAddCommGroup E] (w : E)
    (f : lp (fun _ : ℕ ↦ E) 2) : Memℓp (l2ConsFun w f) 2 := by
  refine memℓp_gen ?_
  rw [← summable_nat_add_iff 1]
  exact f.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private def l2ConsLin (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    E × lp (fun _ : ℕ ↦ E) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ E) 2 where
  toFun p := ⟨l2ConsFun p.1 p.2, memℓp_l2Cons p.1 p.2⟩
  map_add' _ _ := by ext k; cases k <;> rfl
  map_smul' _ _ := by ext k; cases k <;> rfl

/-- **Commuting unitary-and-self-adjoint dilation**: if `V : H →L[ℂ] H` is an isometry and
`A : H →L[ℂ] H` is self-adjoint and commutes with `V`, then there exist a Hilbert space
`K : Type u`, a linear isometry `j : H →ₗᵢ[ℂ] K`, a unitary operator `U : K →L[ℂ] K`, and a
self-adjoint operator `A_ext : K →L[ℂ] K` commuting with `U` that simultaneously extend `V` and
`A`. -/
theorem unitary_comm_extension_of_isometry_comm_selfAdjoint {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {V A : H →L[ℂ] H} (hV : Isometry V)
    (hA : IsSelfAdjoint A) (hVA : Commute V A) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (j : H →ₗᵢ[ℂ] K) (U A_ext : K →L[ℂ] K),
      U ∈ unitary (K →L[ℂ] K) ∧ IsSelfAdjoint A_ext ∧ Commute U A_ext ∧
        U.comp j.toContinuousLinearMap = j.toContinuousLinearMap.comp V ∧
        A_ext.comp j.toContinuousLinearMap = j.toContinuousLinearMap.comp A := by
  let W : Submodule ℂ H := V.adjoint.ker
  have : CompleteSpace W := V.adjoint.isClosed_ker.completeSpace_coe
  let L : Type u := lp (fun _ : ℕ ↦ W) 2
  let K : Type u := WithLp 2 (H × L)
  let V_li : H →ₗᵢ[ℂ] H := ⟨V.toLinearMap, fun x ↦ hV.norm_map_of_map_zero (map_zero V) x⟩
  have hVdV : V.adjoint ∘L V = 1 := isometry_adjoint_comp_self V_li
  have hVVd_proj : ∀ y : H, y - V (V.adjoint y) ∈ W := fun y ↦ by
    rw [LinearMap.mem_ker]; change V.adjoint (y - V (V.adjoint y)) = 0
    rw [map_sub, ← comp_apply, hVdV, one_apply_eq_self, sub_self]
  have horth_VW : ∀ (x : H) (w : W), ⟪V x, (w : H)⟫_ℂ = 0 := fun x w ↦ by
    rw [← adjoint_inner_right]
    have hw : V.adjoint (w : H) = 0 := LinearMap.mem_ker.mp w.2
    rw [hw, inner_zero_right]
  have hA_W : ∀ x ∈ W, A x ∈ W := fun x hx ↦ by
    have hx0 : V.adjoint x = 0 := LinearMap.mem_ker.mp hx
    have hadj_comm : V.adjoint * A = A * V.adjoint := by
      have h := congrArg star hVA.eq
      rw [star_mul, star_mul, hA.star_eq, star_eq_adjoint] at h
      exact h.symm
    have happ := DFunLike.congr_fun hadj_comm x
    change V.adjoint (A x) = A (V.adjoint x) at happ
    rw [LinearMap.mem_ker]; change V.adjoint (A x) = 0; rw [happ, hx0, map_zero]
  let A_W : W →L[ℂ] W := A.restrict hA_W
  have hA_W_sa : IsSelfAdjoint A_W := by
    rw [isSelfAdjoint_iff',
      adjoint_restrict hA_W (fun x hx ↦ by rw [hA.adjoint_eq]; exact hA_W x hx)]
    ext x; change (A.adjoint (x : H) : H) = A (x : H); rw [hA.adjoint_eq]
  let U_lin : K →ₗ[ℂ] K :=
    { toFun := fun z ↦
        WithLp.toLp 2 (V z.fst + ((z.snd 0 : W) : H), l2ShiftBwdLin W z.snd)
      map_add' := fun z₁ z₂ ↦ by
        apply WithLp.ofLp_injective 2; ext1
        · change V (z₁.fst + z₂.fst) + (((z₁.snd + z₂.snd) 0 : W) : H) =
            (V z₁.fst + ((z₁.snd 0 : W) : H)) + (V z₂.fst + ((z₂.snd 0 : W) : H))
          rw [map_add]; change V z₁.fst + V z₂.fst + ((z₁.snd 0 : H) + (z₂.snd 0 : H)) = _
          abel
        · ext k; rfl
      map_smul' := fun c z ↦ by
        apply WithLp.ofLp_injective 2; ext1
        · change V (c • z.fst) + (((c • z.snd) 0 : W) : H) =
            c • (V z.fst + ((z.snd 0 : W) : H))
          rw [map_smul, smul_add]; rfl
        · ext k; rfl }
  let U_inv_lin : K →ₗ[ℂ] K :=
    { toFun := fun z ↦
        WithLp.toLp 2 (V.adjoint z.fst,
          l2ConsLin W (⟨z.fst - V (V.adjoint z.fst), hVVd_proj z.fst⟩, z.snd))
      map_add' := fun z₁ z₂ ↦ by
        apply WithLp.ofLp_injective 2; ext1
        · exact map_add V.adjoint z₁.fst z₂.fst
        · ext k; cases k
          · change z₁.fst + z₂.fst - V (V.adjoint (z₁.fst + z₂.fst)) =
              (z₁.fst - V (V.adjoint z₁.fst)) + (z₂.fst - V (V.adjoint z₂.fst))
            rw [map_add, map_add]; abel
          · rfl
      map_smul' := fun c z ↦ by
        apply WithLp.ofLp_injective 2; ext1
        · exact map_smul V.adjoint c z.fst
        · ext k; cases k
          · change c • z.fst - V (V.adjoint (c • z.fst)) = c • (z.fst - V (V.adjoint z.fst))
            rw [map_smul, map_smul, smul_sub]
          · rfl }
  have hU_left_inv : ∀ z : K, U_inv_lin (U_lin z) = z := fun z ↦ by
    apply WithLp.ofLp_injective 2; ext1
    · change V.adjoint (V z.fst + ((z.snd 0 : W) : H)) = z.fst
      have hw0 : V.adjoint ((z.snd 0 : W) : H) = 0 := LinearMap.mem_ker.mp (z.snd 0).2
      rw [map_add, ← comp_apply, hVdV, one_apply_eq_self, hw0, add_zero]
    · ext k; cases k with
      | zero =>
        change (V z.fst + ((z.snd 0 : W) : H)) -
          V (V.adjoint (V z.fst + ((z.snd 0 : W) : H))) = ((z.snd 0 : W) : H)
        have hw0 : V.adjoint ((z.snd 0 : W) : H) = 0 := LinearMap.mem_ker.mp (z.snd 0).2
        rw [map_add, ← comp_apply, hVdV, one_apply_eq_self, hw0, add_zero,
          add_sub_cancel_left]
      | succ n => rfl
  have hU_right_inv : ∀ z : K, U_lin (U_inv_lin z) = z := fun z ↦ by
    apply WithLp.ofLp_injective 2; ext1
    · change V (V.adjoint z.fst) + (z.fst - V (V.adjoint z.fst)) = z.fst; abel
    · ext k; rfl
  have hU_norm : ∀ z : K, ‖U_lin z‖ = ‖z‖ := fun z ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ K,
      @InnerProductSpace.norm_sq_eq_re_inner ℂ K,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    congr 1
    have h1 : ⟪(U_lin z).fst, (U_lin z).fst⟫_ℂ = ⟪z.fst, z.fst⟫_ℂ + ⟪z.snd 0, z.snd 0⟫_ℂ := by
      change ⟪V z.fst + ((z.snd 0 : W) : H), V z.fst + ((z.snd 0 : W) : H)⟫_ℂ = _
      have horth : ⟪V z.fst, ((z.snd 0 : W) : H)⟫_ℂ = 0 := horth_VW z.fst (z.snd 0)
      have horth' : ⟪((z.snd 0 : W) : H), V z.fst⟫_ℂ = 0 := by
        rw [← inner_conj_symm, horth, map_zero]
      have hVV : ⟪V z.fst, V z.fst⟫_ℂ = ⟪z.fst, z.fst⟫_ℂ := V_li.inner_map_map z.fst z.fst
      rw [inner_add_left, inner_add_right, inner_add_right, horth, horth', add_zero, zero_add,
        hVV]
      rfl
    have hsplit : HasSum (fun k : ℕ ↦ ⟪z.snd k, z.snd k⟫_ℂ)
        (⟪l2ShiftBwdLin W z.snd, l2ShiftBwdLin W z.snd⟫_ℂ + ⟪z.snd 0, z.snd 0⟫_ℂ) := by
      refine (hasSum_nat_add_iff' 1).mp ?_
      rw [Finset.sum_range_one, add_sub_cancel_right]
      exact lp.hasSum_inner (l2ShiftBwdLin W z.snd) (l2ShiftBwdLin W z.snd)
    have heq_tsum := hsplit.unique (lp.hasSum_inner z.snd z.snd)
    change ⟪(U_lin z).fst, (U_lin z).fst⟫_ℂ +
        ⟪l2ShiftBwdLin W z.snd, l2ShiftBwdLin W z.snd⟫_ℂ = ⟪z.fst, z.fst⟫_ℂ + ⟪z.snd, z.snd⟫_ℂ
    rw [h1]; linear_combination heq_tsum
  let U_equiv : K ≃ₗᵢ[ℂ] K :=
    { toLinearMap := U_lin
      invFun := U_inv_lin
      left_inv := hU_left_inv
      right_inv := hU_right_inv
      norm_map' := hU_norm }
  let U : K →L[ℂ] K := U_equiv.toLinearIsometry.toContinuousLinearMap
  let U_inv : K →L[ℂ] K := U_equiv.symm.toLinearIsometry.toContinuousLinearMap
  have hU_unitary : U ∈ unitary (K →L[ℂ] K) := by
    refine IsUnit.mem_unitary_of_star_mul_self
      ⟨⟨U, U_inv, by ext z; exact U_equiv.apply_symm_apply z,
        by ext z; exact U_equiv.symm_apply_apply z⟩, rfl⟩ ?_
    rw [star_eq_adjoint]; ext z; refine ext_inner_right ℂ fun w ↦ ?_
    change ⟪U.adjoint (U z), w⟫_ℂ = ⟪z, w⟫_ℂ
    rw [adjoint_inner_left]; exact U_equiv.inner_map_map z w
  let A_L : L →L[ℂ] L := lp.mapCLM 2 (fun _ : ℕ ↦ A_W) (norm_nonneg A_W) (fun _ ↦ le_rfl)
  have hA_L_apply : ∀ (f : L) (k : ℕ), A_L f k = A_W (f k) := fun f k ↦ by
    change lp.evalCLM ℂ (fun _ : ℕ ↦ W) 2 k (A_L f) = A_W (f k)
    exact DFunLike.congr_fun
      (lp.evalCLM_comp_mapCLM (p := 2) (fun _ ↦ A_W) (norm_nonneg A_W) (fun _ ↦ le_rfl) k) f
  have hA_L_sa : IsSelfAdjoint A_L := by
    rw [isSelfAdjoint_iff']; symm; refine (eq_adjoint_iff A_L A_L).mpr fun f g ↦ ?_
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; congr 1; ext k
    rw [hA_L_apply, hA_L_apply, ← adjoint_inner_left, hA_W_sa.adjoint_eq]
  let A_ext : K →L[ℂ] K :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H L).symm.toContinuousLinearMap.comp
      ((A.comp (WithLp.fstL 2 ℂ H L)).prod (A_L.comp (WithLp.sndL 2 ℂ H L)))
  have hA_ext_sa : IsSelfAdjoint A_ext := by
    rw [isSelfAdjoint_iff']; symm; refine (eq_adjoint_iff A_ext A_ext).mpr fun z₁ z₂ ↦ ?_
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪A z₁.fst, z₂.fst⟫_ℂ + ⟪A_L z₁.snd, z₂.snd⟫_ℂ =
      ⟪z₁.fst, A z₂.fst⟫_ℂ + ⟪z₁.snd, A_L z₂.snd⟫_ℂ
    rw [← adjoint_inner_left A, hA.adjoint_eq, ← adjoint_inner_left A_L, hA_L_sa.adjoint_eq]
  have hUA_comm : Commute U A_ext := by
    rw [Commute, SemiconjBy]; ext z; apply WithLp.ofLp_injective 2; ext1
    · have h0 : ((A_L z.snd 0 : W) : H) = A ((z.snd 0 : W) : H) :=
        congrArg Subtype.val (hA_L_apply z.snd 0)
      have hVA_apply : ∀ x : H, V (A x) = A (V x) := fun x ↦ DFunLike.congr_fun hVA.eq x
      change V (A z.fst) + ((A_L z.snd 0 : W) : H) = A (V z.fst + ((z.snd 0 : W) : H))
      rw [h0, map_add, hVA_apply]
    · ext k
      exact (congrArg Subtype.val (hA_L_apply z.snd (k + 1))).trans
        (congrArg Subtype.val (hA_L_apply (l2ShiftBwdLin W z.snd) k)).symm
  let j : H →ₗᵢ[ℂ] K :=
    { toLinearMap := (WithLp.linearEquiv 2 ℂ (H × L)).symm.toLinearMap ∘ₗ LinearMap.inl ℂ H L
      norm_map' := WithLp.norm_toLp_fst 2 H L }
  refine ⟨K, inferInstance, inferInstance, inferInstance, j, U, A_ext, hU_unitary, hA_ext_sa,
    hUA_comm, ?_, ?_⟩
  · ext x; apply WithLp.ofLp_injective 2; ext1
    · change V x + (((0 : L) 0 : W) : H) = V x; simp
    · ext k; rfl
  · ext x; apply WithLp.ofLp_injective 2; ext1
    · rfl
    · ext k; change ((A_L 0 k : W) : H) = 0; rw [map_zero A_L]; rfl

/-- For a quasinormal operator `T`, Xia's canonical isometry `T.hyponormalIsometry` commutes
with the modulus `T.modulus`. -/
theorem IsQuasinormal.commute_hyponormalIsometry_modulus {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : T.IsQuasinormal) :
    Commute T.hyponormalIsometry T.modulus := by
  have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  have hUP : Commute T.polarFactor T.modulus :=
    (isQuasinormal_iff_commute_polarFactor_modulus T).mp hT
  have hP0 : T.ker.starProjection * T.modulus = 0 := by
    ext x
    have hmem : T.modulus x ∈ T.kerᗮ := by
      rw [← T.topologicalClosure_range_modulus]
      exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩
    exact (T.ker.starProjection_apply_eq_zero_iff).mpr hmem
  have h0P : T.modulus * T.ker.starProjection = 0 := by
    have h := congrArg adjoint hP0
    simpa only [mul_def, adjoint_comp, map_zero, T.isSelfAdjoint_modulus.adjoint_eq,
      (isSelfAdjoint_starProjection T.ker).adjoint_eq] using h
  rw [hyponormalIsometry_def]
  exact hUP.add_left (by rw [Commute, SemiconjBy, hP0, h0P])

/-- **Brown's theorem**: every quasinormal operator on a complex Hilbert space is subnormal. -/
theorem IsQuasinormal.isSubnormal {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsQuasinormal) : T.IsSubnormal := by
  obtain ⟨K, _, _, _, j, U, A_ext, hU, hA_sa, hUA, hUj, hAj⟩ :=
    unitary_comm_extension_of_isometry_comm_selfAdjoint
      hT.isHyponormal.isometry_hyponormalIsometry
      T.isSelfAdjoint_modulus hT.commute_hyponormalIsometry_modulus
  let N : K →L[ℂ] K := U * A_ext
  have hN_norm : IsStarNormal N := by
    refine ⟨?_⟩; rw [Commute, SemiconjBy]
    have hstarN : star N = A_ext * star U := by
      change star (U * A_ext) = A_ext * star U; rw [star_mul, hA_sa.star_eq]
    rw [hstarN]
    calc (A_ext * star U) * (U * A_ext)
        = A_ext * ((star U * U) * A_ext) := by simp only [mul_assoc]
      _ = A_ext * A_ext := by rw [(Unitary.mem_iff.mp hU).1, one_mul]
      _ = A_ext * (A_ext * (U * star U)) := by rw [(Unitary.mem_iff.mp hU).2, mul_one]
      _ = (U * A_ext) * (A_ext * star U) := by
          calc A_ext * (A_ext * (U * star U))
              = A_ext * ((A_ext * U) * star U) := by rw [mul_assoc]
            _ = A_ext * ((U * A_ext) * star U) := by rw [hUA.symm.eq]
            _ = (A_ext * U) * (A_ext * star U) := by simp only [mul_assoc]
            _ = (U * A_ext) * (A_ext * star U) := by rw [hUA.symm.eq]
  have hinter : N.comp j.toContinuousLinearMap = j.toContinuousLinearMap.comp T := by
    calc (U * A_ext).comp j.toContinuousLinearMap
        = U.comp (A_ext.comp j.toContinuousLinearMap) := comp_assoc U A_ext _
      _ = (U.comp j.toContinuousLinearMap).comp T.modulus := by rw [hAj, comp_assoc]
      _ = j.toContinuousLinearMap.comp (T.hyponormalIsometry ∘L T.modulus) := by
          rw [hUj, comp_assoc]
      _ = j.toContinuousLinearMap.comp T := by rw [T.hyponormalIsometry_comp_modulus]
  exact ⟨K, inferInstance, inferInstance, inferInstance, j, N, hN_norm,
    fun x ↦ DFunLike.congr_fun hinter x⟩

end QuasinormalSubnormal

/-! ### Section 3: Bundled Semispectral Measure and Moment Uniqueness -/

section BundledSemispectral

/-- **Bundled semispectral measure of a subnormal operator**: obtained by pushing forward the
spectral measure of a minimal normal extension `N` along `spectrum ℂ N → ℂ` and compressing along
`ι : H →ₗᵢ[ℂ] K`. Its operator evaluation equals `IsSubnormal.semispectralMeasure`. -/
def IsSubnormal.bundledSemispectralMeasure {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsSubnormal) :
    SemispectralMeasure ℂ H :=
  let h0 := hT.exists_isMinimalNormalExtension
  let K : Type u := h0.choose
  let _ : NormedAddCommGroup K := h0.choose_spec.choose
  let _ : InnerProductSpace ℂ K := h0.choose_spec.choose_spec.choose
  let _ : CompleteSpace K := h0.choose_spec.choose_spec.choose_spec.choose
  let ι : H →ₗᵢ[ℂ] K := h0.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let N : K →L[ℂ] K := h0.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hmin := h0.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let _ : IsStarNormal N := hmin.isNormalExtension.isStarNormal
  ((N.spectralPVM.toSemispectralMeasure).map ((↑) : spectrum ℂ N → ℂ)
    measurable_subtype_coe).conj ι.toContinuousLinearMap

private lemma exists_bundledSemispectralMeasure_eq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsSubnormal) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (ι : H →ₗᵢ[ℂ] K) (N : K →L[ℂ] K) (hmin : T.IsMinimalNormalExtension ι N),
      let _ : IsStarNormal N := hmin.isNormalExtension.isStarNormal
      hT.bundledSemispectralMeasure =
        ((N.spectralPVM.toSemispectralMeasure).map ((↑) : spectrum ℂ N → ℂ)
          measurable_subtype_coe).conj ι.toContinuousLinearMap :=
  let h0 := hT.exists_isMinimalNormalExtension
  ⟨h0.choose, h0.choose_spec.choose, h0.choose_spec.choose_spec.choose,
    h0.choose_spec.choose_spec.choose_spec.choose,
    h0.choose_spec.choose_spec.choose_spec.choose_spec.choose,
    h0.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose,
    h0.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec, rfl⟩

/-- The operator evaluation of `hT.bundledSemispectralMeasure` equals
`hT.semispectralMeasure`. -/
@[simp]
theorem IsSubnormal.bundledSemispectralMeasure_op_eq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsSubnormal)
    (Δ : Set ℂ) (hΔ : MeasurableSet Δ) :
    hT.bundledSemispectralMeasure.op Δ hΔ = hT.semispectralMeasure Δ hΔ := by
  obtain ⟨K, _, _, _, ι, N, hmin, hsem⟩ := exists_bundledSemispectralMeasure_eq hT
  let _ : IsStarNormal N := hmin.isNormalExtension.isStarNormal
  rw [hT.semispectralMeasure_eq_of_isMinimalNormalExtension hmin Δ hΔ, hsem,
    SemispectralMeasure.conj_op, SemispectralMeasure.map_op,
    TauCeti.ProjValMeasure.toSemispectralMeasure_op, hmin.semispectralMeasure_def]

/-- The bundled semispectral measure of a subnormal operator is normalized (`G(ℂ) = 1`). -/
theorem IsSubnormal.isNormalized_bundledSemispectralMeasure {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsSubnormal) :
    hT.bundledSemispectralMeasure.IsNormalized := by
  rw [SemispectralMeasure.isNormalized_iff, hT.bundledSemispectralMeasure_op_eq,
    hT.semispectralMeasure_univ]

/-- The bundled semispectral measure of a subnormal operator has compact support in `ℂ`. -/
theorem IsSubnormal.hasCompactSupport_bundledSemispectralMeasure {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : T.IsSubnormal) :
    hT.bundledSemispectralMeasure.HasCompactSupport := by
  obtain ⟨K, _, _, _, ι, N, hmin, hsem⟩ := exists_bundledSemispectralMeasure_eq hT
  let _ : IsStarNormal N := hmin.isNormalExtension.isStarNormal
  let F_K : SemispectralMeasure ℂ K :=
    (N.spectralPVM.toSemispectralMeasure).map ((↑) : spectrum ℂ N → ℂ) measurable_subtype_coe
  have hsupp_K : F_K.HasCompactSupport :=
    (SemispectralMeasure.hasCompactSupport_of_compactSpace
      N.spectralPVM.toSemispectralMeasure).map continuous_subtype_val measurable_subtype_coe
  obtain ⟨S, hSc, hSs⟩ := (SemispectralMeasure.hasCompactSupport_iff _).mp hsupp_K
  refine (SemispectralMeasure.hasCompactSupport_iff _).mpr ⟨S, hSc, ?_⟩
  rw [SemispectralMeasure.isSupportedIn_iff] at hSs ⊢
  intro ξ
  rw [hsem, F_K.conj_diag ι.toContinuousLinearMap ξ]
  exact hSs (ι ξ)

/-- **Mixed-moment representation of a subnormal operator**: for every `m, n : ℕ`,
`(T†)^m T^n = ∫ z̄^m z^n dG(z)` where `G = hT.bundledSemispectralMeasure`. -/
theorem IsSubnormal.adjoint_pow_mul_pow_eq_integral_bundledSemispectralMeasure {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : T.IsSubnormal) (m n : ℕ) :
    T.adjoint ^ m * T ^ n =
      integral hT.bundledSemispectralMeasure (fun z : ℂ ↦ star z ^ m * z ^ n) := by
  obtain ⟨K, _, _, _, ι, N, hmin, hsem⟩ := exists_bundledSemispectralMeasure_eq hT
  let _ : IsStarNormal N := hmin.isNormalExtension.isStarNormal
  let g : ℂ → ℂ := fun z ↦ star z ^ m * z ^ n
  have hg_cont : Continuous g := (Complex.continuous_conj.pow m).mul (continuous_pow n)
  have hg_meas : Measurable g := hg_cont.measurable
  let F_K : SemispectralMeasure ℂ K :=
    (N.spectralPVM.toSemispectralMeasure).map ((↑) : spectrum ℂ N → ℂ) measurable_subtype_coe
  have hsupp_K : F_K.HasCompactSupport :=
    (SemispectralMeasure.hasCompactSupport_of_compactSpace
      N.spectralPVM.toSemispectralMeasure).map continuous_subtype_val measurable_subtype_coe
  have hg_L1_K : MemL1 F_K g :=
    memL1_of_continuous_of_hasCompactSupport hsupp_K hg_meas hg_cont
  have hg_comp_L1 : MemL1 N.spectralPVM.toSemispectralMeasure
      (g ∘ ((↑) : spectrum ℂ N → ℂ)) :=
    (memL1_map_iff N.spectralPVM.toSemispectralMeasure measurable_subtype_coe hg_meas).mp hg_L1_K
  let idC : C(spectrum ℂ N, ℂ) := (ContinuousMap.id ℂ).restrict (spectrum ℂ N)
  let idBB : BoundedBorelFunction (spectrum ℂ N) := BoundedBorelFunction.ofContinuousMap idC
  let fBB : BoundedBorelFunction (spectrum ℂ N) := star idBB ^ m * idBB ^ n
  have hfBB_coe : (fBB : spectrum ℂ N → ℂ) = g ∘ ((↑) : spectrum ℂ N → ℂ) := by
    ext x; simp [fBB, idBB, idC, g]
  have hcalc_K : integral F_K g = N.adjoint ^ m * N ^ n := by
    rw [integral_map N.spectralPVM.toSemispectralMeasure ((↑) : spectrum ℂ N → ℂ)
      measurable_subtype_coe hg_meas hg_comp_L1, ← hfBB_coe,
      integral_toSemispectralMeasure_eq, N.integral_spectralPVM,
      show fBB = star idBB ^ m * idBB ^ n from rfl, map_mul, map_pow, map_star, map_pow,
      N.borelCalculus_restrict_id, star_eq_adjoint]
  have hconj : integral hT.bundledSemispectralMeasure g =
      ι.toContinuousLinearMap.adjoint ∘L (integral F_K g) ∘L ι.toContinuousLinearMap := by
    rw [hsem]; exact integral_conj F_K ι.toContinuousLinearMap hg_L1_K
  rw [hconj, hcalc_K]
  let J : H →L[ℂ] K := ι.toContinuousLinearMap
  have hpowN : (N ^ n).comp J = J.comp (T ^ n) := by ext h; exact hmin.isNormalExtension.pow n h
  have hpowM_adj : J.adjoint.comp (N.adjoint ^ m) = (T.adjoint ^ m).comp J.adjoint := by
    have hm : (N ^ m).comp J = J.comp (T ^ m) := by ext h; exact hmin.isNormalExtension.pow m h
    have hadj := congrArg adjoint hm
    have hpow_adj : ∀ (S : H →L[ℂ] H) (k : ℕ), (S ^ k).adjoint = S.adjoint ^ k := fun S k ↦ by
      simp only [← star_eq_adjoint, star_pow]
    have hpow_adjK : ∀ (S : K →L[ℂ] K) (k : ℕ), (S ^ k).adjoint = S.adjoint ^ k := fun S k ↦ by
      simp only [← star_eq_adjoint, star_pow]
    rw [adjoint_comp, adjoint_comp, hpow_adj, hpow_adjK] at hadj
    exact hadj
  calc T.adjoint ^ m * T ^ n
      = ((T.adjoint ^ m).comp (J.adjoint.comp J)).comp (T ^ n) := by
          rw [isometry_adjoint_comp_self ι, one_def, comp_id]; rfl
    _ = ((T.adjoint ^ m).comp J.adjoint).comp (J.comp (T ^ n)) := by simp only [comp_assoc]
    _ = (J.adjoint.comp (N.adjoint ^ m)).comp ((N ^ n).comp J) := by rw [← hpowM_adj, ← hpowN]
    _ = J.adjoint ∘L (N.adjoint ^ m * N ^ n) ∘L J := by simp only [mul_def, comp_assoc]

/-- **Radial modulus-squared moment formula**: pushing forward `hT.bundledSemispectralMeasure`
along `z ↦ ‖z‖²` into `ℝ≥0` represents `(T†)^n T^n = ∫ x^n d(φ_* G)(x)`. -/
theorem IsSubnormal.adjoint_pow_mul_pow_eq_integral_norm_sq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsSubnormal) (n : ℕ) :
    T.adjoint ^ n * T ^ n =
      integral (hT.bundledSemispectralMeasure.map (fun z : ℂ ↦ (⟨‖z‖ ^ 2, sq_nonneg ‖z‖⟩ : ℝ≥0))
        (((continuous_norm.pow 2).subtype_mk (fun z ↦ sq_nonneg ‖z‖)).measurable))
        (fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ) ^ n) := by
  have hφ_cont : Continuous (fun z : ℂ ↦ (⟨‖z‖ ^ 2, sq_nonneg ‖z‖⟩ : ℝ≥0)) :=
    (continuous_norm.pow 2).subtype_mk fun z ↦ sq_nonneg ‖z‖
  have hg_cont : Continuous (fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ) ^ n) :=
    (Complex.continuous_ofReal.comp NNReal.continuous_coe).pow n
  have hcomp_eq : ((fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ) ^ n) ∘
      (fun z : ℂ ↦ (⟨‖z‖ ^ 2, sq_nonneg ‖z‖⟩ : ℝ≥0))) =
      fun z : ℂ ↦ star z ^ n * z ^ n := by
    ext z; change (((‖z‖ ^ 2 : ℝ) : ℂ) ^ n) = star z ^ n * z ^ n
    have hnorm : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
      rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hnorm, mul_pow]
  have hcomp_L1 : MemL1 hT.bundledSemispectralMeasure
      ((fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ) ^ n) ∘ (fun z : ℂ ↦ (⟨‖z‖ ^ 2, sq_nonneg ‖z‖⟩ : ℝ≥0))) :=
    memL1_of_continuous_of_hasCompactSupport
      hT.hasCompactSupport_bundledSemispectralMeasure
      (hg_cont.measurable.comp hφ_cont.measurable) (hg_cont.comp hφ_cont)
  exact (hT.adjoint_pow_mul_pow_eq_integral_bundledSemispectralMeasure n n).trans
    (hcomp_eq ▸ (integral_map hT.bundledSemispectralMeasure
      (fun z : ℂ ↦ (⟨‖z‖ ^ 2, sq_nonneg ‖z‖⟩ : ℝ≥0)) hφ_cont.measurable
      hg_cont.measurable hcomp_L1).symm)

private lemma re_eq_half_add_star (z : ℂ) : (z.re : ℂ) = (2 : ℂ)⁻¹ * (z + star z) := by
  apply Complex.ext <;> simp; ring

private lemma im_eq_neg_half_I_sub_star (z : ℂ) :
    (z.im : ℂ) = (-(2 : ℂ)⁻¹ * Complex.I) * (z - star z) := by
  apply Complex.ext <;> simp; ring

private lemma integral_re_pow_mul_im_pow_eq_of_mixed_moments {μ ν : Measure ℂ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K : Set ℂ} (hK : IsCompact K)
    (hμ : μ Kᶜ = 0) (hν : ν Kᶜ = 0)
    (hmom : ∀ m n : ℕ, ∫ z : ℂ, star z ^ m * z ^ n ∂μ = ∫ z : ℂ, star z ^ m * z ^ n ∂ν)
    (p q : ℕ) :
    ∫ z : ℂ, z.re ^ p * z.im ^ q ∂μ = ∫ z : ℂ, z.re ^ p * z.im ^ q ∂ν := by
  have hint_cont : ∀ (f : ℂ → ℂ), Continuous f → Integrable f μ ∧ Integrable f ν :=
    fun f hf ↦ by
      rcases eq_empty_or_nonempty K with rfl | _
      · rw [show μ = 0 by simpa using hμ, show ν = 0 by simpa using hν]
        exact ⟨integrable_zero_measure, integrable_zero_measure⟩
      · obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn.norm
        exact ⟨Integrable.of_bound hf.aestronglyMeasurable M
            (by filter_upwards [mem_ae_iff.mpr hμ] with z hz; exact hM ⟨z, hz, rfl⟩),
          Integrable.of_bound hf.aestronglyMeasurable M
            (by filter_upwards [mem_ae_iff.mpr hν] with z hz; exact hM ⟨z, hz, rfl⟩)⟩
  suffices hc : ∫ z : ℂ, ((z.re ^ p * z.im ^ q : ℝ) : ℂ) ∂μ =
      ∫ z : ℂ, ((z.re ^ p * z.im ^ q : ℝ) : ℂ) ∂ν by
    rw [integral_complex_ofReal, integral_complex_ofReal] at hc
    exact Complex.ofReal_injective hc
  let c : ℕ → ℕ → ℂ := fun a b ↦ (2 : ℂ)⁻¹ ^ p * (-(2 : ℂ)⁻¹ * Complex.I) ^ q *
    (p.choose a : ℂ) * (q.choose b : ℂ) * (-1 : ℂ) ^ (q - b)
  let term : ℕ → ℕ → ℂ → ℂ := fun a b z ↦
    c a b * (star z ^ ((p - a) + (q - b)) * z ^ (a + b))
  have hterm_cont : ∀ a b, Continuous (term a b) := fun a b ↦
    continuous_const.mul ((continuous_star.pow _).mul (continuous_pow _))
  have hfun : (fun z : ℂ ↦ ((z.re ^ p * z.im ^ q : ℝ) : ℂ)) = fun z : ℂ ↦
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1), term a b z := by
    ext z; push_cast
    rw [re_eq_half_add_star z, im_eq_neg_half_I_sub_star z, mul_pow, mul_pow,
      add_pow z (star z) p, sub_eq_add_neg z (star z), add_pow z (-star z) q,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [term, c]
    rw [show (-star z) ^ (q - b) = (-1 : ℂ) ^ (q - b) * star z ^ (q - b) by
      rw [neg_eq_neg_one_mul (star z), mul_pow], pow_add, pow_add]
    ring
  rw [hfun,
    MeasureTheory.integral_finsetSum (Finset.range (p + 1))
      (fun a _ ↦ MeasureTheory.integrable_finsetSum _ fun b _ ↦ (hint_cont _ (hterm_cont a b)).1),
    MeasureTheory.integral_finsetSum (Finset.range (p + 1))
      (fun a _ ↦ MeasureTheory.integrable_finsetSum _ fun b _ ↦ (hint_cont _ (hterm_cont a b)).2)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum (Finset.range (q + 1))
      (fun b _ ↦ (hint_cont _ (hterm_cont a b)).1),
    MeasureTheory.integral_finsetSum (Finset.range (q + 1))
      (fun b _ ↦ (hint_cont _ (hterm_cont a b)).2)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only [term]
  rw [integral_const_mul, integral_const_mul, hmom ((p - a) + (q - b)) (a + b)]

/-- **Uniqueness of the bundled semispectral measure of a subnormal operator**: any compactly
supported semispectral measure `G'` on `ℂ` satisfying `(T†)^m T^n = ∫ z̄^m z^n dG'(z)` for all
`m, n : ℕ` coincides with `hT.bundledSemispectralMeasure`. -/
theorem IsSubnormal.bundledSemispectralMeasure_eq_of_moments {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsSubnormal)
    {G' : SemispectralMeasure ℂ H} (hsupp' : G'.HasCompactSupport)
    (hmom' : ∀ m n : ℕ, T.adjoint ^ m * T ^ n = integral G' (fun z : ℂ ↦ star z ^ m * z ^ n)) :
    G' = hT.bundledSemispectralMeasure := by
  refine SemispectralMeasure.ext_of_diag fun ξ ↦ ?_
  obtain ⟨K₁, hK₁c, hK₁s⟩ := (SemispectralMeasure.hasCompactSupport_iff G').mp hsupp'
  obtain ⟨K₂, hK₂c, hK₂s⟩ :=
    (SemispectralMeasure.hasCompactSupport_iff _).mp
      hT.hasCompactSupport_bundledSemispectralMeasure
  let S : Set ℂ := K₁ ∪ K₂
  have hSc : IsCompact S := hK₁c.union hK₂c
  have hμ₁ : G'.diag ξ Sᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left)
      ((G'.isSupportedIn_iff K₁).mp hK₁s ξ)
  have hμ₂ : hT.bundledSemispectralMeasure.diag ξ Sᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right)
      ((hT.bundledSemispectralMeasure.isSupportedIn_iff K₂).mp hK₂s ξ)
  have hmixed : ∀ m n : ℕ,
      ∫ z : ℂ, star z ^ m * z ^ n ∂(G'.diag ξ) =
        ∫ z : ℂ, star z ^ m * z ^ n ∂(hT.bundledSemispectralMeasure.diag ξ) := fun m n ↦ by
    let f : ℂ → ℂ := fun z ↦ star z ^ m * z ^ n
    have hf_cont : Continuous f := (Complex.continuous_conj.pow m).mul (continuous_pow n)
    have hf_L1' : MemL1 G' f := memL1_of_continuous_of_hasCompactSupport
      hsupp' hf_cont.measurable hf_cont
    have hf_L1 : MemL1 hT.bundledSemispectralMeasure f :=
      memL1_of_continuous_of_hasCompactSupport
        hT.hasCompactSupport_bundledSemispectralMeasure hf_cont.measurable hf_cont
    rw [← inner_integral_self G' hf_L1' ξ,
      ← inner_integral_self hT.bundledSemispectralMeasure hf_L1 ξ,
      ← hmom' m n, ← hT.adjoint_pow_mul_pow_eq_integral_bundledSemispectralMeasure m n]
  let e : ℂ ≃ₜ (Fin 2 → ℝ) :=
    { toFun := fun z i ↦ if i = 0 then z.re else z.im
      invFun := fun v ↦ ⟨v 0, v 1⟩
      left_inv := fun z ↦ by apply Complex.ext <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      continuous_toFun := continuous_pi fun i ↦ by
        fin_cases i
        · simpa using Complex.continuous_re
        · simpa using Complex.continuous_im
      continuous_invFun := by
        have h0 : Continuous fun v : Fin 2 → ℝ ↦ v 0 := continuous_apply 0
        have h1 : Continuous fun v : Fin 2 → ℝ ↦ v 1 := continuous_apply 1
        have hmk : Continuous fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ) :=
          Complex.equivRealProdCLM.symm.continuous
        exact hmk.comp (h0.prodMk h1) }
  have he_emb : MeasurableEmbedding e := e.isClosedEmbedding.measurableEmbedding
  have hS_img : IsCompact (e '' S) := hSc.image e.continuous
  have hpre_compl : e ⁻¹' (e '' S)ᶜ = Sᶜ := by ext z; simp
  have hmap₁ : ((G'.diag ξ).map e) (e '' S)ᶜ = 0 := by
    rw [Measure.map_apply he_emb.measurable hS_img.isClosed.measurableSet.compl, hpre_compl, hμ₁]
  have hmap₂ : ((hT.bundledSemispectralMeasure.diag ξ).map e) (e '' S)ᶜ = 0 := by
    rw [Measure.map_apply he_emb.measurable hS_img.isClosed.measurableSet.compl, hpre_compl, hμ₂]
  have hreal_mom : ∀ k : Fin 2 → ℕ,
      ∫ x : Fin 2 → ℝ, (∏ i : Fin 2, x i ^ k i) ∂((G'.diag ξ).map e) =
        ∫ x : Fin 2 → ℝ, (∏ i : Fin 2, x i ^ k i)
          ∂((hT.bundledSemispectralMeasure.diag ξ).map e) := fun k ↦ by
    rw [he_emb.integral_map, he_emb.integral_map]
    simp_rw [fun z : ℂ ↦ show (∏ i : Fin 2, e z i ^ k i) = z.re ^ k 0 * z.im ^ k 1 by
      rw [Fin.prod_univ_two]; simp [e]]
    exact integral_re_pow_mul_im_pow_eq_of_mixed_moments hSc hμ₁ hμ₂ hmixed (k 0) (k 1)
  exact he_emb.map_injective
    (TauCeti.Measure.ext_of_forall_integral_monomial_eq_of_support hS_img hmap₁ hmap₂ hreal_mom)

end BundledSemispectral

/-! ### Section 4: Embry's Quasinormality Criterion -/

section EmbryCriterion

/-- **Embry's characterization of quasinormality**: a bounded operator `T` on a real or complex
Hilbert space is quasinormal if and only if `(T†)^n T^n = (T† T)^n` for every `n : ℕ`. -/
theorem isQuasinormal_iff_forall_adjoint_pow_mul_pow_eq {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (T : H →L[𝕜] H) :
    T.IsQuasinormal ↔ ∀ n : ℕ, T.adjoint ^ n * T ^ n = (T.adjoint * T) ^ n := by
  constructor
  · intro hT n
    have hcomm_adj : Commute T.adjoint (T.adjoint * T) := by
      have h : T * (star T * T) = (star T * T) * T := by
        simpa only [star_eq_adjoint] using hT.eq
      have hstar := congrArg star h
      simp only [star_mul, star_star, mul_assoc] at hstar
      rw [Commute, SemiconjBy, ← star_eq_adjoint]
      simpa only [mul_assoc] using hstar.symm
    induction n with
    | zero => simp
    | succ k ih =>
      calc T.adjoint ^ (k + 1) * T ^ (k + 1)
          = T.adjoint * (T.adjoint ^ k * T ^ k) * T := by
              rw [pow_succ', pow_succ]; simp only [mul_assoc]
        _ = T.adjoint * (T.adjoint * T) ^ k * T := by rw [ih]
        _ = (T.adjoint * T) ^ k * (T.adjoint * T) := by
              rw [(hcomm_adj.pow_right k).eq, mul_assoc]
        _ = (T.adjoint * T) ^ (k + 1) := (pow_succ _ k).symm
  · intro h
    let A : H →L[𝕜] H := T.adjoint * T
    have hA_sa : A.adjoint = A := by
      rw [← star_eq_adjoint]; change star (star T * T) = star T * T; rw [star_mul, star_star]
    have h2 : T.adjoint * A * T = A * A := by simpa only [sq, A, mul_assoc] using h 2
    have h3 : T.adjoint * (T.adjoint * A * T) * T = A * A * A := by
      have eq3 := h 3
      have hp1 : T.adjoint ^ 3 * T ^ 3 = T.adjoint * (T.adjoint * A * T) * T := by
        simp only [pow_succ, pow_zero, one_mul, A, mul_assoc]
      have hp2 : A ^ 3 = A * A * A := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rwa [hp1, hp2] at eq3
    have hTAT : T.adjoint * (A * A) * T = A * A * A := by rwa [h2] at h3
    let D : H →L[𝕜] H := T * A - A * T
    have hD_adj : D.adjoint = A * T.adjoint - T.adjoint * A := by
      have hm1 : (T * A).adjoint = A.adjoint * T.adjoint := by
        simp only [← star_eq_adjoint, star_mul]
      have hm2 : (A * T).adjoint = T.adjoint * A.adjoint := by
        simp only [← star_eq_adjoint, star_mul]
      change (T * A - A * T).adjoint = A * T.adjoint - T.adjoint * A
      rw [map_sub adjoint (T * A) (A * T), hm1, hm2, hA_sa]
    have hDD : D.adjoint * D = 0 := by
      rw [hD_adj, sub_mul, mul_sub, mul_sub]
      rw [show (A * T.adjoint) * (T * A) = A * A * A by simp only [A, mul_assoc],
        show (A * T.adjoint) * (A * T) = A * (T.adjoint * A * T) by simp only [mul_assoc],
        show (T.adjoint * A) * (T * A) = (T.adjoint * A * T) * A by simp only [mul_assoc],
        show (T.adjoint * A) * (A * T) = T.adjoint * (A * A) * T by simp only [mul_assoc],
        h2, hTAT]
      simp only [mul_assoc, sub_self]
    have hD0 : D = 0 := by
      ext x; refine inner_self_eq_zero (𝕜 := 𝕜).mp ?_
      rw [← adjoint_inner_right, ← mul_apply_eq_comp, hDD, zero_apply, inner_zero_right]
    rw [isQuasinormal_iff, Commute, SemiconjBy]
    exact sub_eq_zero.mp hD0

end EmbryCriterion

end ContinuousLinearMap
