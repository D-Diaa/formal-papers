module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyDual
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ProjMartingale
import Mathlib.MeasureTheory.Function.FactorsThrough
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Forward Induced Symplectic Cocycle and Projective Martingale Limit

This module bridges the abstract projective martingale theorem (`ProjMartingale`) and the
forward Veech skew-product measure (`RauzyDual`) to the induced first-return Rauzy–Veech
symplectic cocycle on every fundamental representation `wedgeFund g k hkg` (`1 ≤ k ≤ g`):

1. **Projective and SVD utilities (`ProjSvdHelpers`)**: exact norm formulas for `T ∘L P.1`
   and `T ∘L (id - P.1)`, Eckart–Young upper bound `σ₁(T) ≤ ‖T ∘L (id - P.1)‖`,
   `2 ≤ finrank ℝ (wedgeFund g k hkg)`, and operator-norm bounds for `wedgeFundCLM`.
2. **Induced first-return cocycle (`InducedCocycle`)**: `rvInducedFRWord`, `rvOrbitFRList`,
   `rvInducedMatSp`, `rvInducedWedgeOp`, cocycle identities, exact cylinder correspondence,
   and log-norm integrability under `rvInvMeasure π γ₀`.
3. **Forward projective limit (`FwdProjLimit`)**: discrete measurable wrapper `RvDiscrete`,
   forward cylinder filtration, Markov transition identity via Doob–Dynkin factorization and
   `rvFwdJointMeasure_cond_step`, and extraction of the `y`-only equivariant forward projective
   limit `P^* : (𝒜 → ℝ) → Proj1 (wedgeFund g k hkg)` (`exists_rvFwdProjLimit`). -/

@[expose] public section

open scoped InnerProductSpace BigOperators ENNReal NNReal BoundedContinuousFunction Matrix
open MeasureTheory Filter Topology ContinuousLinearMap InnerProductSpace Set Function

namespace Dynamics

/-! ### 1. Projective, Submultiplicative, and SVD Helpers -/

section ProjSvdHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma norm_comp_proj1_of_unit (T : E →L[ℝ] E) {P : Proj1 E} {u : E}
    (hu : ‖u‖ = 1) (hP : P.1 = rankOne ℝ u u) :
    ‖T ∘L P.1‖ = ‖T u‖ := by
  rw [hP, comp_rankOne, norm_rankOne, hu, mul_one]

lemma proj1_comp_ne_zero_comm [CompleteSpace E] (P Q : Proj1 E) :
    P.1 ∘L Q.1 ≠ 0 ↔ Q.1 ∘L P.1 ≠ 0 := by
  have hadj : (P.1 ∘L Q.1).adjoint = Q.1 ∘L P.1 := by
    rw [ContinuousLinearMap.adjoint_comp, proj1_adjoint_eq, proj1_adjoint_eq]
  constructor <;> intro h h0
  · apply h
    have h1 : (P.1 ∘L Q.1).adjoint = 0 := by rw [hadj, h0]
    exact ContinuousLinearMap.adjoint.injective (by simpa using h1)
  · apply h
    rw [← hadj, h0, map_zero]

lemma norm_comp_proj1_pos {T : E →L[ℝ] E} (hT : Function.Injective T) (P : Proj1 E) :
    0 < ‖T ∘L P.1‖ := by
  rcases P.2 with ⟨u, hu, hP⟩
  rw [norm_comp_proj1_of_unit T hu hP, norm_pos_iff]
  intro hTu
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  exact hu0 (hT (hTu.trans (map_zero T).symm))

lemma norm_comp_sub_proj1_pos [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {T : E →L[ℝ] E} (hT : Function.Injective T) (P : Proj1 E) :
    0 < ‖T ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ := by
  rcases P.2 with ⟨u, hu, hP⟩
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hsp : Module.finrank ℝ (Submodule.span ℝ {u}) = 1 := finrank_span_singleton hu0
  have horth_pos : 0 < Module.finrank ℝ (Submodule.span ℝ {u})ᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
    omega
  have hne_bot : (Submodule.span ℝ {u})ᗮ ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot ℝ E] at horth_pos
    exact lt_irrefl 0 horth_pos
  obtain ⟨v, hv_orth, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have huv : ⟪u, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_orth
  have hPv : P.1 v = 0 := by rw [hP, rankOne_apply, huv, zero_smul]
  have happ : (T ∘L (ContinuousLinearMap.id ℝ E - P.1)) v = T v := by
    simp [hPv]
  have hTv0 : T v ≠ 0 := fun h ↦ hv0 (hT (h.trans (map_zero T).symm))
  rw [norm_pos_iff]
  intro h0
  exact hTv0 (by rw [← happ, h0]; rfl)

lemma sub_proj1_comp_of_adjoint_projAct [CompleteSpace E] {M : E →L[ℝ] E}
    (hM_adj : Function.Injective M.adjoint) (Q : Proj1 E) :
    M ∘L (ContinuousLinearMap.id ℝ E - (projAct M.adjoint hM_adj Q).1) =
      (ContinuousLinearMap.id ℝ E - Q.1) ∘L M ∘L
        (ContinuousLinearMap.id ℝ E - (projAct M.adjoint hM_adj Q).1) := by
  rcases Q.2 with ⟨v, hv, hQ⟩
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  have hQeq : Q = fvProjVec v hv0 := proj1_eq_projOfVec hv hQ
  have hMv : M.adjoint v ≠ 0 := fun h ↦ hv0 (hM_adj (h.trans (map_zero _).symm))
  set P := projAct M.adjoint hM_adj Q
  have hPeq : P = fvProjVec (M.adjoint v) hMv := by
    dsimp only [P]; rw [hQeq, projAct_projOfVec M.adjoint hM_adj hv0]
  have hQMP : Q.1 ∘L M ∘L (ContinuousLinearMap.id ℝ E - P.1) = 0 := by
    ext x
    change Q.1 (M (x - P.1 x)) = 0
    have hinner : ⟪v, M (x - P.1 x)⟫_ℝ = 0 := by
      rw [← adjoint_inner_left]
      have hPself : P.1 (M.adjoint v) = M.adjoint v := by
        rw [hPeq, fvProjVec_val, smul_apply, rankOne_apply, real_inner_self_eq_norm_sq, smul_smul,
          inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hMv)), one_smul]
      calc ⟪M.adjoint v, x - P.1 x⟫_ℝ
          = ⟪P.1 (M.adjoint v), x - P.1 x⟫_ℝ := by rw [hPself]
        _ = ⟪M.adjoint v, P.1.adjoint (x - P.1 x)⟫_ℝ := (adjoint_inner_right _ _ _).symm
        _ = ⟪M.adjoint v, P.1 (x - P.1 x)⟫_ℝ := by rw [proj1_adjoint_eq]
        _ = ⟪M.adjoint v, 0⟫_ℝ := by
            congr 1
            rw [map_sub]
            change P.1 x - (P.1 ∘L P.1) x = 0
            rw [proj1_idem, sub_self]
        _ = 0 := inner_zero_right _
    rw [hQ, rankOne_apply, hinner, zero_smul]
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, hQMP, sub_zero]

lemma norm_comp_projAct_mul [CompleteSpace E] (B M : E →L[ℝ] E)
    (hM : Function.Injective M) (P : Proj1 E) :
    ‖(B ∘L M) ∘L P.1‖ = ‖B ∘L (projAct M hM P).1‖ * ‖M ∘L P.1‖ := by
  rcases P.2 with ⟨u, hu, hP⟩
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hMu : M u ≠ 0 := fun h ↦ hu0 (hM (h.trans (map_zero M).symm))
  have hPeq : P = fvProjVec u hu0 := proj1_eq_projOfVec hu hP
  set v : E := ‖M u‖⁻¹ • M u
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hMu
  have hact : (projAct M hM P).1 = rankOne ℝ v v := by
    rw [hPeq, projAct_projOfVec M hM hu0]; rfl
  rw [norm_comp_proj1_of_unit (B ∘L M) hu hP, norm_comp_proj1_of_unit B hv hact,
    norm_comp_proj1_of_unit M hu hP]
  change ‖B (M u)‖ = ‖B v‖ * ‖M u‖
  simp only [v, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hMu))]
  have hMu_ne : ‖M u‖ ≠ 0 := norm_ne_zero_iff.mpr hMu
  field_simp [hMu_ne]

lemma singularValues_one_le_norm_comp_sub_proj1 [FiniteDimensional ℝ E]
    (T : E →L[ℝ] E) (P : Proj1 E) :
    (T : E →ₗ[ℝ] E).singularValues 1 ≤ ‖T ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ := by
  rcases P.2 with ⟨u, -, hP⟩
  let R : E →L[ℝ] E := T ∘L P.1
  have hle_span : LinearMap.range R.toLinearMap ≤ Submodule.span ℝ {T u} := by
    rintro _ ⟨x, rfl⟩
    change T (P.1 x) ∈ Submodule.span ℝ {T u}
    rw [hP, rankOne_apply, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hR_rank : R.rank ≤ 1 := by
    calc R.rank = Module.rank ℝ (LinearMap.range R.toLinearMap) := rfl
      _ ≤ Module.rank ℝ (Submodule.span ℝ {T u}) := Submodule.rank_mono hle_span
      _ ≤ Cardinal.mk ({T u} : Set E) := rank_span_le _
      _ = 1 := Cardinal.mk_singleton _
  have hsub : T - R = T ∘L (ContinuousLinearMap.id ℝ E - P.1) := by
    ext x; simp [R]
  rw [← T.singularValue_eq_linearMap_singularValues 1, ← hsub]
  exact_mod_cast T.singularValue_le_nnnorm_sub hR_rank

lemma two_le_finrank_wedgeFund {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g) :
    2 ≤ Module.finrank ℝ (wedgeFund g k hkg) := by
  let e0 : wedgeFund g k hkg :=
    ⟨wedgeBasis g k (topWedgeIdx g k hkg), topWedgeBasis_mem_wedgeFund hkg⟩
  let e1 : wedgeFund g k hkg :=
    ⟨wedgeBasis g k (secondWedgeIdx g k hk1 hkg), secondWedgeBasis_mem_wedgeFund hk1 hkg⟩
  let v : Fin 2 → wedgeFund g k hkg := ![e0, e1]
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, e0, e1, orthonormal_iff_ite.mp (wedgeBasis g k).orthonormal,
        secondWedgeIdx_ne_topWedgeIdx hk1 hkg, (secondWedgeIdx_ne_topWedgeIdx hk1 hkg).symm]
  have hle := hv_orth.linearIndependent.fintype_card_le_finrank
  simpa using hle

lemma one_le_singularValues_of_lt_half {g : ℕ}
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A)
    {i : Fin (2 * g)} (hi : i.1 < g) :
    1 ≤ (euclidOp g A).singularValues i := by
  obtain ⟨_, _, d, _, _, _, _, hd_pos, hd_anti, hd_rev, _, hd_sv⟩ := exists_symplectic_svd hA
  rw [← hd_sv i]
  have hi_le : i ≤ i.rev := by
    change i.1 ≤ i.rev.1
    simp only [Fin.val_rev]; omega
  have hge : (d i)⁻¹ ≤ d i := by rw [← hd_rev i]; exact hd_anti hi_le
  have hsq : 1 ≤ d i * d i := by
    have h1 := mul_le_mul_of_nonneg_left hge (hd_pos i).le
    rwa [mul_inv_cancel₀ (hd_pos i).ne'] at h1
  nlinarith [hd_pos i]

lemma one_le_norm_wedgeFundCLM {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g)
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A) :
    1 ≤ ‖wedgeFundCLM hkg A hA‖ := by
  have hnorm : ‖wedgeFundCLM hkg A hA‖ = (wedgeFundOp hkg A hA).singularValues 0 := by
    exact (wedgeFundOp hkg A hA).norm_toContinuousLinearMap_eq_singularValues_zero
  rw [hnorm, (wedgeFundOp_singularValues_zero_and_one hk1 hkg hA).1]
  refine Finset.one_le_prod₀ fun i _ ↦ ?_
  have hi : (⟨i.1, by omega⟩ : Fin (2 * g)).1 < g := by dsimp; omega
  exact one_le_singularValues_of_lt_half hA hi

lemma norm_wedgeFundCLM_le_pow {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g)
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A) :
    ‖wedgeFundCLM hkg A hA‖ ≤ ‖(euclidOp g A).toContinuousLinearMap‖ ^ k := by
  have hnorm : ‖wedgeFundCLM hkg A hA‖ = (wedgeFundOp hkg A hA).singularValues 0 :=
    (wedgeFundOp hkg A hA).norm_toContinuousLinearMap_eq_singularValues_zero
  have hA0 : ‖(euclidOp g A).toContinuousLinearMap‖ = (euclidOp g A).singularValues 0 :=
    (euclidOp g A).norm_toContinuousLinearMap_eq_singularValues_zero
  rw [hnorm, hA0, (wedgeFundOp_singularValues_zero_and_one hk1 hkg hA).1]
  calc ∏ i : Fin k, (euclidOp g A).singularValues i
      ≤ ∏ _i : Fin k, (euclidOp g A).singularValues 0 := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ LinearMap.singularValues_nonneg _ _) fun i _ ↦ ?_
        exact (euclidOp g A).singularValues_antitone (Nat.zero_le i.1)
    _ = ((euclidOp g A).singularValues 0) ^ k := by simp

lemma norm_euclidOp_sympMatInv {g : ℕ}
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A) :
    ‖(euclidOp g (sympMatInv A)).toContinuousLinearMap‖ =
      ‖(euclidOp g A).toContinuousLinearMap‖ := by
  have hJ_orth : ∀ x : EuclideanSpace ℝ (Fin (2 * g)),
      ‖euclidOp g (stdSympMat g) x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖euclidOp g (stdSympMat g) x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change ∑ i : Fin (2 * g), (stdSympMat g *ᵥ x.ofLp) i * (stdSympMat g *ᵥ x.ofLp) i =
        ∑ i : Fin (2 * g), x.ofLp i * x.ofLp i
      have h1 : ∀ i : Fin (2 * g),
          (stdSympMat g *ᵥ x.ofLp) i * (stdSympMat g *ᵥ x.ofLp) i =
            x.ofLp i.rev * x.ofLp i.rev := fun i ↦ by
        rw [stdSympMat_mulVec_apply]
        have hs : stdSympSign g i * stdSympSign g i = 1 := stdSympSign_mul_self g i
        calc (stdSympSign g i * x.ofLp i.rev) * (stdSympSign g i * x.ofLp i.rev)
            = (stdSympSign g i * stdSympSign g i) * (x.ofLp i.rev * x.ofLp i.rev) := by ring
          _ = x.ofLp i.rev * x.ofLp i.rev := by rw [hs, one_mul]
      simp_rw [h1]
      exact Fintype.sum_equiv (Equiv.ofBijective Fin.rev
        ⟨Fin.rev_injective, Fin.rev_surjective⟩) _ _ fun _ ↦ rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hle : ∀ B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ,
      ‖(euclidOp g (sympMatInv B)).toContinuousLinearMap‖ ≤
        ‖(euclidOp g B).toContinuousLinearMap‖ := fun B ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hmat : sympMatInv B = (-1 : ℝ) • (stdSympMat g * (Bᵀ * stdSympMat g)) := by
      rw [sympMatInv_def]
      ext i j; simp [Matrix.mul_assoc]
    have happ : euclidOp g (sympMatInv B) x =
        (-1 : ℝ) • euclidOp g (stdSympMat g)
          (euclidOp g Bᵀ (euclidOp g (stdSympMat g) x)) := by
      ext i
      change (sympMatInv B *ᵥ x.ofLp) i = _
      rw [hmat, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rfl
    have hadj : (euclidOp g Bᵀ).toContinuousLinearMap =
        (euclidOp g B).toContinuousLinearMap.adjoint := by
      refine (ContinuousLinearMap.eq_adjoint_iff (euclidOp g Bᵀ).toContinuousLinearMap
        (euclidOp g B).toContinuousLinearMap).mpr fun u v ↦ ?_
      change ⟪euclidOp g Bᵀ u, v⟫_ℝ = ⟪u, euclidOp g B v⟫_ℝ
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change ∑ i, v.ofLp i * (Bᵀ *ᵥ u.ofLp) i = ∑ i, (B *ᵥ v.ofLp) i * u.ofLp i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    change ‖euclidOp g (sympMatInv B) x‖ ≤ _
    rw [happ, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul, hJ_orth]
    calc ‖(euclidOp g Bᵀ).toContinuousLinearMap (euclidOp g (stdSympMat g) x)‖
        ≤ ‖(euclidOp g Bᵀ).toContinuousLinearMap‖ * ‖euclidOp g (stdSympMat g) x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(euclidOp g B).toContinuousLinearMap‖ * ‖x‖ := by
          rw [hadj, ContinuousLinearMap.adjoint.norm_map, hJ_orth]
  have hinv_inv : sympMatInv (sympMatInv A) = A := by
    have h1 := sympMatInv_mul (isSympMat_sympMatInv hA)
    have h2 := mul_sympMatInv hA
    calc sympMatInv (sympMatInv A) = sympMatInv (sympMatInv A) * 1 := (Matrix.mul_one _).symm
      _ = sympMatInv (sympMatInv A) * (sympMatInv A * A) := by rw [sympMatInv_mul hA]
      _ = (sympMatInv (sympMatInv A) * sympMatInv A) * A := (Matrix.mul_assoc _ _ _).symm
      _ = A := by rw [h1, Matrix.one_mul]
  refine le_antisymm (hle A) ?_
  have hback := hle (sympMatInv A)
  rwa [hinv_inv] at hback

lemma norm_wedgeFundCLM_sympMatInv_le_pow {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g)
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A) :
    ‖wedgeFundCLM hkg (sympMatInv A) (isSympMat_sympMatInv hA)‖ ≤
      ‖(euclidOp g A).toContinuousLinearMap‖ ^ k := by
  rw [← norm_euclidOp_sympMatInv hA]
  exact norm_wedgeFundCLM_le_pow hk1 hkg (isSympMat_sympMatInv hA)

end ProjSvdHelpers

/-! ### 2. Induced First-Return Symplectic Cocycle -/

section InducedCocycle

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

lemma isFirstReturnWord_rvInducedWord {π : PermPair 𝒜} {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) (x : 𝒜 → ℝ) :
    IsFirstReturnWord π γ₀ (rvInducedWord π γ₀ x) := by
  classical
  change IsFirstReturnWord π γ₀
    (if h : ∃ η : List Bool, IsFirstReturnWord π γ₀ η ∧ x ∈ rvSimplexCyl π (η ++ γ₀) then
      Classical.choose h
    else γ₀)
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact isFirstReturnWord_self hunb hγ₀_loop

/-- First-return word `η(x) ∈ FirstReturnWord π γ₀` attached to `x : 𝒜 → ℝ`. -/
noncomputable def rvInducedFRWord {π : PermPair 𝒜} {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) (x : 𝒜 → ℝ) :
    FirstReturnWord π γ₀ :=
  ⟨rvInducedWord π γ₀ x, isFirstReturnWord_rvInducedWord hγ₀_loop hunb x⟩

@[simp]
lemma rvInducedFRWord_val {π : PermPair 𝒜} {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) (x : 𝒜 → ℝ) :
    (rvInducedFRWord hγ₀_loop hunb x).1 = rvInducedWord π γ₀ x := rfl

/-- Orbit word `[η(y), η(F y), ..., η(F^{n-1} y)]` of length `n` along the induced map. -/
noncomputable def rvOrbitFRList {π : PermPair 𝒜} {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (n : ℕ) (y : 𝒜 → ℝ) : List (FirstReturnWord π γ₀) :=
  prefixWord (fun k (x : 𝒜 → ℝ) ↦ rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[k] x)) n y

lemma rvOrbitFRList_def {π : PermPair 𝒜} {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (n : ℕ) (y : 𝒜 → ℝ) :
    rvOrbitFRList hγ₀_loop hunb n y =
      prefixWord
        (fun k (x : 𝒜 → ℝ) ↦ rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[k] x)) n y := rfl

@[simp]
lemma rvOrbitFRList_zero {π : PermPair 𝒜} {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) (y : 𝒜 → ℝ) :
    rvOrbitFRList hγ₀_loop hunb 0 y = [] := rfl

@[simp]
lemma rvOrbitFRList_one {π : PermPair 𝒜} {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) (y : 𝒜 → ℝ) :
    rvOrbitFRList hγ₀_loop hunb 1 y = [rvInducedFRWord hγ₀_loop hunb y] := rfl

lemma rvOrbitFRList_length {π : PermPair 𝒜} {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) (n : ℕ) (y : 𝒜 → ℝ) :
    (rvOrbitFRList hγ₀_loop hunb n y).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rvOrbitFRList_def, prefixWord_succ, List.length_append, List.length_singleton,
      ← rvOrbitFRList_def, ih]

lemma rvOrbitFRList_add {π : PermPair 𝒜} {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) (n m : ℕ) (y : 𝒜 → ℝ) :
    rvOrbitFRList hγ₀_loop hunb (n + m) y =
      rvOrbitFRList hγ₀_loop hunb n y ++
        rvOrbitFRList hγ₀_loop hunb m ((rvInducedMap π γ₀)^[n] y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, rvOrbitFRList_def, prefixWord_succ, ← rvOrbitFRList_def, ih]
    conv_rhs => rw [rvOrbitFRList_def (n := m + 1), prefixWord_succ, ← rvOrbitFRList_def]
    rw [List.append_assoc]
    congr 2
    rw [add_comm n m, Function.iterate_add_apply]

lemma rvOrbitFRList_succ_left {π : PermPair 𝒜} {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) (n : ℕ) (y : 𝒜 → ℝ) :
    rvOrbitFRList hγ₀_loop hunb (n + 1) y =
      rvInducedFRWord hγ₀_loop hunb y :: rvOrbitFRList hγ₀_loop hunb n (rvInducedMap π γ₀ y) := by
  rw [add_comm n 1, rvOrbitFRList_add hγ₀_loop hunb 1 n y, rvOrbitFRList_one]
  rfl

private lemma rvLoopMatSp_congr {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    {γ₁ γ₂ : List Bool} (h1 : fvPathPerm γ₁ π = π) (h2 : fvPathPerm γ₂ π = π)
    (hγ : γ₁ = γ₂) :
    rvLoopMatSp hπ hm e h1 = rvLoopMatSp hπ hm e h2 := by
  subst hγ; rfl

/-- `n`-step induced symplectic cocycle matrix `A^{(n)}(y) ∈ Sp(2g, ℝ)` along the induced map. -/
noncomputable def rvInducedMatSp {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (n : ℕ) (y : 𝒜 → ℝ) : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
  rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn (rvOrbitFRList hγ₀_loop hunb n y))

lemma rvInducedMatSp_def {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (n : ℕ) (y : 𝒜 → ℝ) :
    rvInducedMatSp hπ hm e hγ₀_loop hunb n y =
      rvLoopMatSp hπ hm e
        (rvPathPerm_flatten_map_firstReturn (rvOrbitFRList hγ₀_loop hunb n y)) := rfl

lemma isSympMat_rvInducedMatSp {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (n : ℕ) (y : 𝒜 → ℝ) :
    IsSympMat g (rvInducedMatSp hπ hm e hγ₀_loop hunb n y) :=
  isSympMat_rvLoopMatSp hπ hm e he _

@[simp]
lemma rvInducedMatSp_zero {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) (y : 𝒜 → ℝ) :
    rvInducedMatSp hπ hm e hγ₀_loop hunb 0 y = 1 := by
  rw [rvInducedMatSp_def]
  exact rvLoopMatSp_nil hπ hm e

@[simp]
lemma rvInducedMatSp_one {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) (y : 𝒜 → ℝ) :
    rvInducedMatSp hπ hm e hγ₀_loop hunb 1 y =
      rvWordMatSp hπ hm e (rvInducedFRWord hγ₀_loop hunb y) := by
  rw [rvInducedMatSp_def, rvWordMatSp_def]
  exact rvLoopMatSp_congr hπ hm e _ _ (by simp)

lemma rvInducedMatSp_add {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (n m : ℕ) (y : 𝒜 → ℝ) :
    rvInducedMatSp hπ hm e hγ₀_loop hunb (n + m) y =
      rvInducedMatSp hπ hm e hγ₀_loop hunb m ((rvInducedMap π γ₀)^[n] y) *
        rvInducedMatSp hπ hm e hγ₀_loop hunb n y := by
  rw [rvInducedMatSp_def, rvInducedMatSp_def, rvInducedMatSp_def,
    ← rvLoopMatSp_append hπ hm e
      (rvPathPerm_flatten_map_firstReturn (rvOrbitFRList hγ₀_loop hunb n y))
      (rvPathPerm_flatten_map_firstReturn
        (rvOrbitFRList hγ₀_loop hunb m ((rvInducedMap π γ₀)^[n] y)))]
  exact rvLoopMatSp_congr hπ hm e _ _ (by
    simp only [rvOrbitFRList_add, List.map_append, List.flatten_append])

/-- `n`-step induced cocycle operator `A_k^{(n)}(y)` on `wedgeFund g k hkg`. -/
noncomputable def rvInducedWedgeOp {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (n : ℕ) (y : 𝒜 → ℝ) : wedgeFund g k hkg →L[ℝ] wedgeFund g k hkg :=
  wedgeFundCLM hkg (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)
    (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb n y)

lemma rvInducedWedgeOp_def {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (n : ℕ) (y : 𝒜 → ℝ) :
    rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y =
      wedgeFundCLM hkg (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)
        (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb n y) := rfl

lemma rvInducedWedgeOp_injective {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (n : ℕ) (y : 𝒜 → ℝ) :
    Function.Injective (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y) :=
  wedgeFundCLM_injective hkg _

@[simp]
lemma rvInducedWedgeOp_zero {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) (y : 𝒜 → ℝ) :
    rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb 0 y = ContinuousLinearMap.id ℝ _ := by
  rw [rvInducedWedgeOp_def]
  simp only [rvInducedMatSp_zero, wedgeFundCLM_one]
  rfl

@[simp]
lemma rvInducedWedgeOp_one {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) (y : 𝒜 → ℝ) :
    rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb 1 y =
      rvWordWedgeOp hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb y) := by
  rw [rvInducedWedgeOp_def, rvWordWedgeOp_def]
  congr 1
  exact rvInducedMatSp_one hπ hm e hγ₀_loop hunb y

lemma rvInducedWedgeOp_add {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (n m : ℕ) (y : 𝒜 → ℝ) :
    rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb (n + m) y =
      rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb m ((rvInducedMap π γ₀)^[n] y) ∘L
        rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y := by
  rw [rvInducedWedgeOp_def, rvInducedWedgeOp_def, rvInducedWedgeOp_def]
  change _ = wedgeFundCLM hkg _ _ * wedgeFundCLM hkg _ _
  rw [← wedgeFundCLM_mul]
  congr 1
  exact rvInducedMatSp_add hπ hm e hγ₀_loop hunb n m y

lemma rvInducedWedgeOp_adjoint_eq_wordOp {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (n : ℕ) (y : 𝒜 → ℝ) :
    (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y).adjoint =
      wordOp (rvWordWedgeOpAdj hπ hm hkg e he) (rvOrbitFRList hγ₀_loop hunb n y) :=
  (wordOp_rvWordWedgeOpAdj hπ hm hkg e he (rvOrbitFRList hγ₀_loop hunb n y)).symm

lemma rvOrbitFRList_of_mem_rvSimplexCyl {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hunb : IsUnbordered γ₀) (l : List (FirstReturnWord π γ₀)) {y : 𝒜 → ℝ}
    (hy : y ∈ rvSimplexCyl π ((l.map Subtype.val).flatten ++ γ₀)) :
    rvOrbitFRList hγ₀_loop hunb l.length y = l := by
  induction l generalizing y with
  | nil => rfl
  | cons η rest ih =>
    rw [List.length_cons, rvOrbitFRList_succ_left]
    have hfl : (((η :: rest).map Subtype.val).flatten ++ γ₀) =
        η.1 ++ ((rest.map Subtype.val).flatten ++ γ₀) := by
      simp [List.append_assoc]
    rw [hfl, rvSimplexCyl_append_eq_projAction hπ hm η.2.2.1] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    let wsRest : FirstReturnList π γ₀ rest.length :=
      ⟨rest.map Subtype.val, List.length_map _, fun w hw ↦ by
        obtain ⟨η', -, rfl⟩ := List.mem_map.mp hw; exact η'.2⟩
    have hy'0 : y' ∈ rvSimplexCyl π γ₀ :=
      rvSimplexCyl_firstReturnList_subset hπ hm wsRest hy'
    obtain ⟨hF, hW⟩ := rvInducedMap_projAction hπ hm hunb.1 η.2 hy'0
    rw [hF]
    have hη_eq : rvInducedFRWord hγ₀_loop hunb (rvProjAction (rvPathMatReal η.1 π) y') = η :=
      Subtype.ext hW
    rw [hη_eq, ih hy']

lemma exists_norm_euclidOp_rvLoopMatSp_le {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {γ : List Bool} (hloop : fvPathPerm γ π = π),
        ‖(euclidOp g (rvLoopMatSp hπ hm e hloop)).toContinuousLinearMap‖ ≤
          C * (fvMaxCS π γ : ℝ) := by
  let toE : ietSymplecticSpace π →L[ℝ] EuclideanSpace ℝ (Fin (2 * g)) :=
    ((WithLp.linearEquiv 2 ℝ (Fin (2 * g) → ℝ)).symm.toLinearMap.comp
      e.toLinearMap).toContinuousLinearMap
  let fromE : EuclideanSpace ℝ (Fin (2 * g)) →L[ℝ] (𝒜 → ℝ) :=
    ((ietSymplecticSpace π).subtype.comp
      (e.symm.toLinearMap.comp
        (WithLp.linearEquiv 2 ℝ (Fin (2 * g) → ℝ)).toLinearMap)).toContinuousLinearMap
  let C₀ : ℝ := max 1 (‖toE‖ * ‖fromE‖ * (Fintype.card 𝒜 : ℝ))
  refine ⟨C₀, le_max_left _ _, fun {γ} hloop ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  set u : ietSymplecticSpace π := e.symm (WithLp.ofLp x)
  have hval : euclidOp g (rvLoopMatSp hπ hm e hloop) x =
      toE (rvLoopEnd hπ hm hloop u) := by
    ext i
    change (rvLoopMatSp hπ hm e hloop *ᵥ x.ofLp) i = e (rvLoopEnd hπ hm hloop u) i
    rw [rvLoopMatSp_def, sympCoordMat_mulVec]
  have hmat_bound : ‖rvLoopEnd hπ hm hloop u‖ ≤
      (Fintype.card 𝒜 : ℝ) * (fvMaxCS π γ : ℝ) * ‖fromE x‖ := by
    change ‖(rvPathMatReal γ π)ᵀ *ᵥ u.1‖ ≤ _
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    change |∑ j : 𝒜, rvPathMatReal γ π j i * u.1 j| ≤ _
    calc |∑ j : 𝒜, rvPathMatReal γ π j i * u.1 j|
        ≤ ∑ j : 𝒜, |rvPathMatReal γ π j i * u.1 j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : 𝒜, rvPathMatReal γ π j i * |u.1 j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (rvPathMatReal_entry_nonneg γ π j i)]
      _ ≤ ∑ _j : 𝒜, (fvMaxCS π γ : ℝ) * ‖u.1‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul (rvPathMatReal_le_rvMaxColSum π γ j i)
            (norm_le_pi_norm u.1 j) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (Fintype.card 𝒜 : ℝ) * (fvMaxCS π γ : ℝ) * ‖fromE x‖ := by
          simp [fromE, u]; ring
  change ‖euclidOp g (rvLoopMatSp hπ hm e hloop) x‖ ≤ _
  rw [hval]
  calc ‖toE (rvLoopEnd hπ hm hloop u)‖
      ≤ ‖toE‖ * ‖rvLoopEnd hπ hm hloop u‖ := toE.le_opNorm _
    _ ≤ ‖toE‖ * ((Fintype.card 𝒜 : ℝ) * (fvMaxCS π γ : ℝ) * ‖fromE x‖) :=
        mul_le_mul_of_nonneg_left hmat_bound (norm_nonneg _)
    _ ≤ ‖toE‖ * ((Fintype.card 𝒜 : ℝ) * (fvMaxCS π γ : ℝ) * (‖fromE‖ * ‖x‖)) := by
        gcongr
        exact fromE.le_opNorm x
    _ = (‖toE‖ * ‖fromE‖ * (Fintype.card 𝒜 : ℝ)) * (fvMaxCS π γ : ℝ) * ‖x‖ := by ring
    _ ≤ C₀ * (fvMaxCS π γ : ℝ) * ‖x‖ := by
        gcongr
        exact le_max_right _ _

lemma integrable_log_norm_rvInducedMatSp_rvInvMeasure {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ} (hg : 1 ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    Integrable
      (fun y ↦ Real.log
        ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 y)).toContinuousLinearMap‖)
      (rvInvMeasure π γ₀) := by
  have _ : IsProbabilityMeasure (rvInvMeasure π γ₀) :=
    isProbabilityMeasure_rvInvMeasure hπ hm hγ₀_pos hunb
  obtain ⟨C, hC_ge, hC_bound⟩ := exists_norm_euclidOp_rvLoopMatSp_le hπ hm e
  have hint_Q : Integrable (fun y ↦ Real.log (fvMaxCS π (rvInducedWord π γ₀ y) : ℝ))
      (rvInvMeasure π γ₀) :=
    ((integrable_log_rvMaxColSum_rvInducedWord hπ hm hunb).smul_measure
      ENNReal.ofReal_ne_top).mono_measure (rvInvMeasure_le_smul_rvRefMeasure hπ hm hγ₀_pos hunb)
  have hmeas : Measurable (fun y ↦ Real.log
      ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 y)).toContinuousLinearMap‖) := by
    let f : List Bool → ℝ := fun w ↦
      let := Classical.propDecidable
      if h : fvPathPerm w π = π then
        Real.log ‖(euclidOp g (rvLoopMatSp hπ hm e h)).toContinuousLinearMap‖
      else 0
    have heq : (fun y ↦ Real.log
        ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 y)).toContinuousLinearMap‖) =
        fun y ↦ f (rvInducedWord π γ₀ y) := by
      funext y
      have hloop : fvPathPerm (rvInducedWord π γ₀ y) π = π :=
        (isFirstReturnWord_rvInducedWord hγ₀_loop hunb y).2.1
      dsimp only [f]
      split_ifs
      rw [rvInducedMatSp_one, rvWordMatSp_def]
      rfl
    rw [heq]
    exact measurable_comp_rvInducedWord hπ hm hunb.1 f
  refine ((integrable_const (Real.log C)).add hint_Q).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  have hsymp : IsSympMat g (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 y) :=
    isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb 1 y
  have hge1 : 1 ≤
      ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 y)).toContinuousLinearMap‖ := by
    rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
    exact one_le_singularValues_of_lt_half hsymp (i := ⟨0, by omega⟩) (by dsimp; omega)
  have hpos : 0 <
      ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 y)).toContinuousLinearMap‖ :=
    lt_of_lt_of_le one_pos hge1
  have hQ_pos : (0 : ℝ) < (fvMaxCS π (rvInducedWord π γ₀ y) : ℝ) :=
    Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm _)
  have hle : ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 y)).toContinuousLinearMap‖ ≤
      C * (fvMaxCS π (rvInducedWord π γ₀ y) : ℝ) := by
    rw [rvInducedMatSp_one, rvWordMatSp_def]
    exact hC_bound (rvInducedFRWord hγ₀_loop hunb y).2.2.1
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hge1)]
  calc Real.log ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 y)).toContinuousLinearMap‖
      ≤ Real.log (C * (fvMaxCS π (rvInducedWord π γ₀ y) : ℝ)) :=
        Real.log_le_log hpos hle
    _ = Real.log C + Real.log (fvMaxCS π (rvInducedWord π γ₀ y) : ℝ) :=
        Real.log_mul (by linarith) hQ_pos.ne'

end InducedCocycle

/-! ### 3. Discrete Measurable Wrapper and Forward Projective Martingale Limit -/

section FwdProjLimit

/-- Discrete measurable wrapper equipping any type with the discrete σ-algebra `⊤`. -/
@[ext]
structure RvDiscrete (α : Type*) where
  /-- The underlying value. -/
  val : α

instance (α : Type*) : MeasurableSpace (RvDiscrete α) := ⊤

instance (α : Type*) : DiscreteMeasurableSpace (RvDiscrete α) := ⟨fun _ ↦ trivial⟩

instance (α : Type*) [Countable α] : Countable (RvDiscrete α) :=
  Function.Injective.countable fun _ _ h ↦ RvDiscrete.ext h

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Uniform bounded distortion of `wordWeight` for `(rvDualMap, rvDualWeight)`. -/
lemma wordWeight_rvDualWeight_distortion {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (l : List (FirstReturnWord π γ₀)) (z₁ z₂ : RvClosedSimplex 𝒜) :
    wordWeight (fun η : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η.1)
        (rvDualWeight hπ hm γ₀) l z₁ ≤
      (rvDistConst π γ₀) ^ 2 *
        wordWeight (fun η : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η.1)
          (rvDualWeight hπ hm γ₀) l z₂ := by
  have _ : IsProbabilityMeasure (rvRefMeasure π γ₀) := isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  set D₀ : ℝ := rvDistConst π γ₀
  have hD₀_pos : 0 < D₀ := rvDistConst_pos hπ hm γ₀
  rw [wordWeight_rvDualWeight_eq_integral hπ hm hγ₀_pos l z₁,
    wordWeight_rvDualWeight_eq_integral hπ hm hγ₀_pos l z₂]
  set S := rvSimplexCyl π ((l.map Subtype.val).flatten ++ γ₀)
  have hZ₁ := veechZ_bounds hπ hm hγ₀_pos z₁
  have hZ₂ := veechZ_bounds hπ hm hγ₀_pos z₂
  have hI₁_le : ∫ y in S, veechKernel z₁.1 y ∂(rvRefMeasure π γ₀) ≤
      D₀ * (rvRefMeasure π γ₀).real S := by
    calc ∫ y in S, veechKernel z₁.1 y ∂(rvRefMeasure π γ₀)
        ≤ ∫ _y in S, D₀ ∂(rvRefMeasure π γ₀) := by
          refine integral_mono_ae (integrable_veechKernel hπ hm hγ₀_pos z₁).integrableOn
            (integrable_const _).integrableOn ?_
          filter_upwards [ae_restrict_of_ae (ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀)] with u hu
          exact (veechKernel_bounds hπ hm hγ₀_pos z₁ (subset_closure hu)).2
      _ = D₀ * (rvRefMeasure π γ₀).real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hI₂_ge : (rvRefMeasure π γ₀).real S ≤
      ∫ y in S, veechKernel z₂.1 y ∂(rvRefMeasure π γ₀) := by
    calc (rvRefMeasure π γ₀).real S
        = ∫ _y in S, (1 : ℝ) ∂(rvRefMeasure π γ₀) := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ y in S, veechKernel z₂.1 y ∂(rvRefMeasure π γ₀) := by
          refine integral_mono_ae (integrable_const _).integrableOn
            (integrable_veechKernel hπ hm hγ₀_pos z₂).integrableOn ?_
          filter_upwards [ae_restrict_of_ae (ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀)] with u hu
          exact (veechKernel_bounds hπ hm hγ₀_pos z₂ (subset_closure hu)).1
  have hI₁_nn : 0 ≤ ∫ y in S, veechKernel z₁.1 y ∂(rvRefMeasure π γ₀) := by
    refine setIntegral_nonneg_ae (measurableSet_rvSimplexCyl hπ hm _) ?_
    filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with u hu _
    exact le_trans zero_le_one (veechKernel_bounds hπ hm hγ₀_pos z₁ (subset_closure hu)).1
  have hZ₂_inv : D₀⁻¹ ≤ (veechZ π γ₀ z₂)⁻¹ := by
    rw [inv_le_inv₀ hD₀_pos (lt_of_lt_of_le one_pos hZ₂.1)]
    exact hZ₂.2
  calc (veechZ π γ₀ z₁)⁻¹ * ∫ y in S, veechKernel z₁.1 y ∂(rvRefMeasure π γ₀)
      ≤ 1 * (D₀ * (rvRefMeasure π γ₀).real S) :=
        mul_le_mul (inv_le_one_of_one_le₀ hZ₁.1) hI₁_le hI₁_nn zero_le_one
    _ = D₀ ^ 2 * (D₀⁻¹ * (rvRefMeasure π γ₀).real S) := by field_simp [hD₀_pos.ne']
    _ ≤ D₀ ^ 2 * ((veechZ π γ₀ z₂)⁻¹ * ∫ y in S, veechKernel z₂.1 y ∂(rvRefMeasure π γ₀)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hZ₂_inv hI₂_ge measureReal_nonneg (inv_nonneg.mpr (by linarith [hZ₂.1]))

private lemma ae_goodFwd_rvRefMeasure {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hunb : IsUnbordered γ₀) :
    ∀ᵐ y ∂(rvRefMeasure π γ₀), ∀ n : ℕ,
      ∃ l : { l : List (FirstReturnWord π γ₀) // l.length = n },
        y ∈ rvSimplexCyl π ((l.1.map Subtype.val).flatten ++ γ₀) := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff, rvRefMeasure_def, smul_apply,
    Measure.restrict_apply' (measurableSet_rvSimplexCyl hπ hm γ₀)]
  have hsub : { y | ¬ ∃ l : { l : List (FirstReturnWord π γ₀) // l.length = n },
        y ∈ rvSimplexCyl π ((l.1.map Subtype.val).flatten ++ γ₀) } ∩ rvSimplexCyl π γ₀ ⊆
      rvSimplexCyl π γ₀ \
        ⋃ ws : FirstReturnList π γ₀ n, rvSimplexCyl π (ws.1.flatten ++ γ₀) := by
    intro y ⟨hnot, hy0⟩
    refine ⟨hy0, fun hyU ↦ hnot ?_⟩
    obtain ⟨ws, hws⟩ := Set.mem_iUnion.mp hyU
    have hlift : ∀ (xs : List (List Bool)), (∀ η ∈ xs, IsFirstReturnWord π γ₀ η) →
        ∃ l : List (FirstReturnWord π γ₀), l.map Subtype.val = xs := by
      intro xs
      induction xs with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons a t ih =>
        intro hmem
        obtain ⟨lt, hlt⟩ := ih fun b hb ↦ hmem b (List.mem_cons_of_mem a hb)
        exact ⟨⟨a, hmem a List.mem_cons_self⟩ :: lt, by simp [hlt]⟩
    obtain ⟨l, hl⟩ := hlift ws.1 ws.2.2
    have hlen : l.length = n := by rw [← List.length_map Subtype.val, hl, ws.2.1]
    exact ⟨⟨l, hlen⟩, by rwa [hl]⟩
  have hzero : rvSimplexMeasure 𝒜
      ({ y | ¬ ∃ l : { l : List (FirstReturnWord π γ₀) // l.length = n },
        y ∈ rvSimplexCyl π ((l.1.map Subtype.val).flatten ++ γ₀) } ∩ rvSimplexCyl π γ₀) = 0 :=
    measure_mono_null hsub (rvSimplexMeasure_firstReturnList_sdiff hπ hm hunb n)
  rw [hzero, smul_zero]

private lemma pairwise_disjoint_rvSimplexCyl_len {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_ne : γ₀ ≠ []) (n : ℕ) :
    Pairwise fun l₁ l₂ : { l : List (FirstReturnWord π γ₀) // l.length = n } ↦
      Disjoint (rvSimplexCyl π ((l₁.1.map Subtype.val).flatten ++ γ₀))
        (rvSimplexCyl π ((l₂.1.map Subtype.val).flatten ++ γ₀)) := by
  intro l₁ l₂ hne
  let ws₁ : FirstReturnList π γ₀ n :=
    ⟨l₁.1.map Subtype.val, by simp [l₁.2], fun w hw ↦ by
      obtain ⟨η, -, rfl⟩ := List.mem_map.mp hw; exact η.2⟩
  let ws₂ : FirstReturnList π γ₀ n :=
    ⟨l₂.1.map Subtype.val, by simp [l₂.2], fun w hw ↦ by
      obtain ⟨η, -, rfl⟩ := List.mem_map.mp hw; exact η.2⟩
  have hws_ne : ws₁ ≠ ws₂ := fun h ↦ hne <| Subtype.ext <| by
    have hm_eq : l₁.1.map Subtype.val = l₂.1.map Subtype.val := congrArg Subtype.val h
    exact List.map_injective_iff.mpr Subtype.val_injective hm_eq
  have hdisj : Disjoint (rvSimplexCyl π (ws₁.1.flatten ++ γ₀))
      (rvSimplexCyl π (ws₂.1.flatten ++ γ₀)) :=
    rvSimplexCyl_firstReturnList_disjoint hπ hm hγ₀_ne n hws_ne
  exact hdisj

/-- **Forward Projective Martingale Limit on `(Δ₀, F, ν₀)`**: for every `1 ≤ k ≤ g`, there exists
a measurable map `P^* : (𝒜 → ℝ) → Proj1 (wedgeFund g k hkg)` such that for `rvInvMeasure π γ₀`-a.e.
`y`:
1. `P^* y = projAct (M_{η(y)}^*) (P^* (F y))` (backward/adjoint equivariance);
2. `‖A_k^{(n)}(y) ∘L (id - P^*(y))‖ / ‖A_k^{(n)}(y)‖ → 0` as `n → ∞`;
3. `‖A_k^{(n)}(y) v‖ / ‖A_k^{(n)}(y)‖ → ‖P^*(y) v‖` for every `v ∈ wedgeFund g k hkg`. -/
theorem exists_rvFwdProjLimit {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    ∃ P_fwd : (𝒜 → ℝ) → Proj1 (wedgeFund g k hkg), Measurable P_fwd ∧
      ∀ᵐ y ∂(rvInvMeasure π γ₀),
        P_fwd y = projAct (rvWordWedgeOpAdj hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb y))
          (rvWordWedgeOpAdj_injective hπ hm hkg e he _) (P_fwd (rvInducedMap π γ₀ y)) ∧
        Tendsto (fun n ↦
          ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y ∘L
            (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_fwd y).1)‖ /
            ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖) atTop (𝓝 0) ∧
        (∀ v : wedgeFund g k hkg, Tendsto (fun n ↦
          ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y v‖ /
            ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖) atTop (𝓝 ‖(P_fwd y).1 v‖)) := by
  classical
  have hprob_ref : IsProbabilityMeasure (rvRefMeasure π γ₀) :=
    isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  have hprob_inv : IsProbabilityMeasure (rvInvMeasure π γ₀) :=
    isProbabilityMeasure_rvInvMeasure hπ hm hγ₀_pos hunb
  obtain ⟨ν, hν_stat⟩ := exists_rvDualMeasure hπ hm hγ₀_pos hunb
  obtain ⟨μ, D, L, hD_pos, -, hμ_stat, hμ_dist, hμ_lip, hμ_null⟩ :=
    exists_rvFwdProjFamily hπ hm hk1 hkg e he hγ₀_loop hγ₀_pos hunb
  obtain ⟨l₀, μ₀, u₀, w₀, -, hμ₀_pos, hu₀, hwu₀, hBu₀, hBw₀, hBc₀⟩ :=
    exists_strictlyProximal_rvWordWedgeOpAdj hπ hm hk1 hkg e he hunb hγ₀_loop
  let Ω := RvClosedSimplex 𝒜 × (𝒜 → ℝ)
  let ℙ : Measure Ω := rvFwdJointMeasure π γ₀ ν
  have hprob_P : IsProbabilityMeasure ℙ := isProbabilityMeasure_rvFwdJointMeasure hπ hm hγ₀_pos ν
  let T : FirstReturnWord π γ₀ → RvClosedSimplex 𝒜 → RvClosedSimplex 𝒜 :=
    fun η ↦ rvDualMap hπ hm η.1
  let w : FirstReturnWord π γ₀ → RvClosedSimplex 𝒜 → ℝ := rvDualWeight hπ hm γ₀
  let G : FirstReturnWord π γ₀ → wedgeFund g k hkg →L[ℝ] wedgeFund g k hkg :=
    rvWordWedgeOpAdj hπ hm hkg e he
  let X₀ : Ω → RvClosedSimplex 𝒜 := Prod.fst
  let η : ℕ → Ω → FirstReturnWord π γ₀ :=
    fun j p ↦ rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[j] p.2)
  have hη_meas : ∀ j (i : FirstReturnWord π γ₀), MeasurableSet { p : Ω | η j p = i } := by
    intro j i
    have heq : { p : Ω | η j p = i } =
        Prod.snd ⁻¹' (((rvInducedMap π γ₀)^[j]) ⁻¹' (rvInducedWord π γ₀ ⁻¹' {i.1})) := by
      ext p; simp [η, Subtype.ext_iff]
    rw [heq]
    exact measurable_snd (((measurable_rvInducedMap hπ hm hunb.1).iterate j)
      (measurableSet_preimage_rvInducedWord hπ hm hunb.1 {i.1}))
  let cylMap : ℕ → Ω → RvClosedSimplex 𝒜 × RvDiscrete (List (FirstReturnWord π γ₀)) :=
    fun n p ↦ (p.1, ⟨prefixWord η n p⟩)
  have hprefix_meas : ∀ n l, MeasurableSet { p : Ω | prefixWord η n p = l } := by
    intro n
    induction n with
    | zero =>
      intro l
      by_cases hl : l = []
      · subst hl; simp
      · have hemp : { p : Ω | prefixWord η 0 p = l } = ∅ := by
          ext p; simp [Ne.symm hl]
        rw [hemp]; exact MeasurableSet.empty
    | succ n ih =>
      intro l
      by_cases hl : l = []
      · subst hl
        have hemp : { p : Ω | prefixWord η (n + 1) p = [] } = ∅ := by
          ext p; simp [prefixWord_succ]
        rw [hemp]; exact MeasurableSet.empty
      · have hsplit_l : { p : Ω | prefixWord η (n + 1) p = l } =
            { p : Ω | prefixWord η n p = l.dropLast } ∩ { p : Ω | η n p = l.getLast hl } := by
          ext p
          simp only [Set.mem_ofPred, Set.mem_inter_iff, prefixWord_succ]
          constructor
          · intro h
            have hdl := congrArg List.dropLast h
            have hgl := congrArg (fun xs : List (FirstReturnWord π γ₀) ↦ xs.getLast?) h
            rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
              List.append_nil] at hdl
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
              List.getLast?_eq_some_getLast hl] at hgl
            exact ⟨hdl, Option.some.inj hgl⟩
          · rintro ⟨h1, h2⟩
            rw [h1, h2]
            exact List.dropLast_append_getLast hl
        rw [hsplit_l]
        exact (ih l.dropLast).inter (hη_meas n (l.getLast hl))
  have hpref_orb : ∀ k (p : Ω), prefixWord η k p = rvOrbitFRList hγ₀_loop hunb k p.2 := by
    intro k p
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [prefixWord_succ, ih]
      conv_rhs => rw [rvOrbitFRList_def, prefixWord_succ, ← rvOrbitFRList_def]
  have hcyl_meas : ∀ n, Measurable (cylMap n) := by
    intro n
    refine measurable_fst.prodMk ?_
    intro S _
    have hsplit : (fun p : Ω ↦ (⟨prefixWord η n p⟩ : RvDiscrete (List (FirstReturnWord π γ₀))))
        ⁻¹' S = ⋃ l ∈ { l : List (FirstReturnWord π γ₀) | (⟨l⟩ : RvDiscrete _) ∈ S },
          { p : Ω | prefixWord η n p = l } := by
      ext p; simp
    rw [hsplit]
    exact MeasurableSet.biUnion (Set.to_countable _) fun l _ ↦ hprefix_meas n l
  have hcyl_le : ∀ n, MeasurableSpace.comap (cylMap n) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) :=
    fun n ↦ (hcyl_meas n).comap_le
  have hcyl_mono : Monotone fun n ↦ MeasurableSpace.comap (cylMap n) inferInstance := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    let takeDisc : RvDiscrete (List (FirstReturnWord π γ₀)) →
        RvDiscrete (List (FirstReturnWord π γ₀)) := fun r ↦ ⟨r.val.take n⟩
    let proj : RvClosedSimplex 𝒜 × RvDiscrete (List (FirstReturnWord π γ₀)) →
        RvClosedSimplex 𝒜 × RvDiscrete (List (FirstReturnWord π γ₀)) :=
      fun q ↦ (q.1, takeDisc q.2)
    have hproj_meas : Measurable proj :=
      measurable_fst.prodMk ((measurable_of_countable takeDisc).comp measurable_snd)
    have hcomp : cylMap n = proj ∘ cylMap (n + 1) := by
      funext p
      dsimp only [Function.comp_apply, proj, takeDisc, cylMap]
      congr 1
      apply RvDiscrete.ext
      dsimp only
      have hlen : (prefixWord η n p).length = n := by
        rw [hpref_orb, rvOrbitFRList_length]
      rw [prefixWord_succ, List.take_append_of_le_length hlen.ge,
        List.take_of_length_le hlen.le]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj_meas.comap_le
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    ⟨fun n ↦ MeasurableSpace.comap (cylMap n) inferInstance, hcyl_mono, hcyl_le⟩
  have hX₀ : Measurable[ℱ 0] X₀ := by
    change Measurable[MeasurableSpace.comap (cylMap 0) inferInstance] (Prod.fst ∘ cylMap 0)
    exact measurable_fst.comp (comap_measurable (cylMap 0))
  have hη_filt : ∀ k i, MeasurableSet[ℱ (k + 1)] { p : Ω | η k p = i } := by
    intro k i
    refine ⟨Set.univ ×ˢ { q : RvDiscrete (List (FirstReturnWord π γ₀)) | q.val.getLast? = some i },
      MeasurableSet.univ.prod trivial, ?_⟩
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred, cylMap,
      prefixWord_succ, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, Option.some.injEq]
  -- Null complement of good cylinder points under `ℙ`
  have hgood_P : ∀ᵐ p ∂ℙ, ∀ n : ℕ,
      ∃ l : { l : List (FirstReturnWord π γ₀) // l.length = n },
        p.2 ∈ rvSimplexCyl π ((l.1.map Subtype.val).flatten ++ γ₀) := by
    have href := ae_goodFwd_rvRefMeasure hπ hm hunb
    have hmap_le := (rvFwdJointMeasure_map_snd_bounds hπ hm hγ₀_pos ν).2
    rw [ae_iff] at href ⊢
    let B : Set (𝒜 → ℝ) := (⋂ n : ℕ, ⋃ l : { l : List (FirstReturnWord π γ₀) // l.length = n },
      rvSimplexCyl π ((l.1.map Subtype.val).flatten ++ γ₀))ᶜ
    have hB_eq : { y : 𝒜 → ℝ | ¬ ∀ n : ℕ,
        ∃ l : { l : List (FirstReturnWord π γ₀) // l.length = n },
          y ∈ rvSimplexCyl π ((l.1.map Subtype.val).flatten ++ γ₀) } = B := by
      ext y; simp [B]
    have hB_meas : MeasurableSet B :=
      (MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun l ↦
        measurableSet_rvSimplexCyl hπ hm _).compl
    have h1 := Measure.le_iff.mp hmap_le B hB_meas
    rw [hB_eq] at href
    rw [Measure.map_apply measurable_snd hB_meas, smul_apply, href, smul_zero] at h1
    have hpre : { p : Ω | ¬ ∀ n : ℕ,
        ∃ l : { l : List (FirstReturnWord π γ₀) // l.length = n },
          p.2 ∈ rvSimplexCyl π ((l.1.map Subtype.val).flatten ++ γ₀) } = Prod.snd ⁻¹' B := by
      ext p; simp [B]
    rw [hpre]
    exact nonpos_iff_eq_zero.mp h1
  -- Markov transition identity `hmarkov` via Doob–Dynkin + `rvFwdJointMeasure_cond_step`
  have hmarkov : ∀ (n : ℕ) (S : Set Ω), MeasurableSet[ℱ n] S →
      ∀ (φ : Ω → FirstReturnWord π γ₀ → ℝ≥0∞), (∀ i, Measurable[ℱ n] fun p ↦ φ p i) →
        ∑' i : FirstReturnWord π γ₀, ∫⁻ p in S ∩ { p | η n p = i }, φ p i ∂ℙ =
          ∫⁻ p in S, (∑' i : FirstReturnWord π γ₀,
            ENNReal.ofReal (w i (stateSeq T X₀ η n p)) * φ p i) ∂ℙ := by
    intro n S hS φ hφ
    rcases hS with ⟨S₀, hS₀_meas, rfl⟩
    have hfac : ∀ i : FirstReturnWord π γ₀,
        ∃ ψ : RvClosedSimplex 𝒜 × RvDiscrete (List (FirstReturnWord π γ₀)) → ℝ≥0∞,
          Measurable ψ ∧ (fun p : Ω ↦ φ p i) = ψ ∘ cylMap n :=
      fun i ↦ (hφ i).exists_eq_measurable_comp
    choose ψ hψ_meas hψ_eq using hfac
    let C : { l : List (FirstReturnWord π γ₀) // l.length = n } → Set Ω :=
      fun l ↦ Set.univ ×ˢ rvSimplexCyl π ((l.1.map Subtype.val).flatten ++ γ₀)
    have hC_meas : ∀ l, MeasurableSet (C l) := fun l ↦
      MeasurableSet.univ.prod (measurableSet_rvSimplexCyl hπ hm _)
    have hC_disj : Pairwise fun l₁ l₂ ↦ Disjoint (C l₁) (C l₂) := fun l₁ l₂ hne ↦
      Disjoint.set_prod_right (pairwise_disjoint_rvSimplexCyl_len hπ hm hunb.1 n hne) _ _
    have hC_full : ℙ (⋃ l, C l)ᶜ = 0 := by
      have hae_n : ∀ᵐ p ∂ℙ, p ∈ ⋃ l, C l := by
        filter_upwards [hgood_P] with p hp
        obtain ⟨l, hl⟩ := hp n
        exact Set.mem_iUnion.mpr ⟨l, Set.mem_univ _, hl⟩
      exact ae_iff.mp hae_n
    let G_l : { l : List (FirstReturnWord π γ₀) // l.length = n } →
        RvClosedSimplex 𝒜 → FirstReturnWord π γ₀ → ℝ≥0∞ :=
      fun l z i ↦ if (z, ⟨l.1⟩) ∈ S₀ then ψ i (z, ⟨l.1⟩) else 0
    have hGl_meas : ∀ l i, Measurable fun z ↦ G_l l z i := fun l i ↦ by
      have hSl : MeasurableSet { z : RvClosedSimplex 𝒜 | (z, ⟨l.1⟩) ∈ S₀ } :=
        (measurable_id.prodMk measurable_const) hS₀_meas
      have heq : (fun z ↦ G_l l z i) =
          { z : RvClosedSimplex 𝒜 | (z, ⟨l.1⟩) ∈ S₀ }.indicator (fun z ↦ ψ i (z, ⟨l.1⟩)) := by
        ext z; by_cases hz : (z, ⟨l.1⟩) ∈ S₀ <;> simp [G_l, hz]
      rw [heq]
      exact ((hψ_meas i).comp (measurable_id.prodMk measurable_const)).indicator hSl
    have hLHS_i : ∀ i : FirstReturnWord π γ₀,
        ∫⁻ p in cylMap n ⁻¹' S₀ ∩ { p | η n p = i }, φ p i ∂ℙ =
          ∑' l : { l : List (FirstReturnWord π γ₀) // l.length = n },
            ∫⁻ p in Set.univ ×ˢ rvSimplexCyl π ((l.1.map Subtype.val).flatten ++ i.1 ++ γ₀),
              G_l l p.1 i ∂ℙ := by
      intro i
      let D : { l : List (FirstReturnWord π γ₀) // l.length = n } → Set Ω :=
        fun l ↦ Set.univ ×ˢ rvSimplexCyl π ((l.1.map Subtype.val).flatten ++ i.1 ++ γ₀)
      have hD_meas : ∀ l, MeasurableSet (D l) := fun l ↦
        MeasurableSet.univ.prod (measurableSet_rvSimplexCyl hπ hm _)
      have hD_disj : Pairwise fun l₁ l₂ ↦ Disjoint (D l₁) (D l₂) := fun l₁ l₂ hne ↦ by
        refine Disjoint.set_prod_right ?_ _ _
        let a₁ : { l : List (FirstReturnWord π γ₀) // l.length = n + 1 } :=
          ⟨l₁.1 ++ [i], by simp [l₁.2]⟩
        let a₂ : { l : List (FirstReturnWord π γ₀) // l.length = n + 1 } :=
          ⟨l₂.1 ++ [i], by simp [l₂.2]⟩
        have ha_ne : a₁ ≠ a₂ := fun h ↦ hne <| Subtype.ext <|
          List.append_inj_left' (congrArg Subtype.val h) rfl
        have hdisj := pairwise_disjoint_rvSimplexCyl_len hπ hm hunb.1 (n + 1) ha_ne
        simpa [a₁, a₂, List.map_append, List.flatten_append] using hdisj
      have hD_sub : ∀ l, D l ⊆ C l := fun l p ⟨_, hp2⟩ ↦ by
        refine ⟨Set.mem_univ _, ?_⟩
        rw [List.append_assoc] at hp2
        have hperm := rvPathPerm_flatten_map_firstReturn l.1
        rw [rvSimplexCyl_append_eq_projAction hπ hm hperm] at hp2 ⊢
        obtain ⟨y, hy, hy_eq⟩ := hp2
        refine ⟨y, ?_, hy_eq⟩
        obtain ⟨σ, hσ⟩ := i.2.1
        refine ⟨hy.1, ?_⟩
        rw [← hσ, List.append_assoc] at hy
        exact rvCylinder_append_subset hπ hm γ₀ _ hy.2
      have hset_ae : (cylMap n ⁻¹' S₀ ∩ { p | η n p = i }) =ᵐ[ℙ]
          (cylMap n ⁻¹' S₀ ∩ ⋃ l, D l) := by
        filter_upwards [hgood_P] with p hp
        refine ⟨fun ⟨hpS, hpη⟩ ↦ ⟨hpS, ?_⟩, fun ⟨hpS, hpU⟩ ↦ ⟨hpS, ?_⟩⟩
        · obtain ⟨l', hl'⟩ := hp (n + 1)
          have hne' : l'.1 ≠ [] := fun h ↦ by
            have hlen := l'.2; simp [h] at hlen
          let l : { l : List (FirstReturnWord π γ₀) // l.length = n } :=
            ⟨l'.1.dropLast, by rw [List.length_dropLast, l'.2, Nat.add_sub_cancel]⟩
          have hl'_orb : prefixWord η (n + 1) p = l'.1 := by
            rw [hpref_orb]
            have h := rvOrbitFRList_of_mem_rvSimplexCyl hπ hm hγ₀_loop hunb l'.1 hl'
            rwa [l'.2] at h
          have hlast : l'.1.getLast hne' = i := by
            have hgl := congrArg List.getLast? hl'_orb
            rw [prefixWord_succ, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, List.getLast?_eq_some_getLast hne'] at hgl
            rw [← hpη]
            exact (Option.some.inj hgl).symm
          have hfl : (l'.1.map Subtype.val).flatten ++ γ₀ =
              (l.1.map Subtype.val).flatten ++ i.1 ++ γ₀ := by
            have hdl : l.1 ++ [i] = l'.1 := by
              rw [← hlast]; exact List.dropLast_append_getLast hne'
            rw [← hdl]
            simp [List.map_append, List.flatten_append]
          rw [hfl] at hl'
          exact Set.mem_iUnion.mpr ⟨l, Set.mem_univ _, hl'⟩
        · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hpU
          have hfl : ((l.1 ++ [i]).map Subtype.val).flatten ++ γ₀ =
              (l.1.map Subtype.val).flatten ++ i.1 ++ γ₀ := by
            simp [List.map_append, List.flatten_append]
          have horb := rvOrbitFRList_of_mem_rvSimplexCyl hπ hm hγ₀_loop hunb (l.1 ++ [i])
            (by rw [hfl]; exact hl.2)
          have hlen : (l.1 ++ [i]).length = n + 1 := by simp [l.2]
          rw [hlen] at horb
          have hgl := congrArg List.getLast? horb
          rw [rvOrbitFRList_def, prefixWord_succ,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at hgl
          exact Option.some.inj hgl
      have hS_meas : MeasurableSet (cylMap n ⁻¹' S₀) := hcyl_meas n hS₀_meas
      rw [setLIntegral_congr hset_ae, Set.inter_iUnion,
        lintegral_iUnion (fun l ↦ hS_meas.inter (hD_meas l))
          (fun l₁ l₂ hne ↦ (hD_disj hne).mono Set.inter_subset_right Set.inter_subset_right)]
      refine tsum_congr fun l ↦ ?_
      have hind_eq : (cylMap n ⁻¹' S₀ ∩ D l).indicator (fun p ↦ φ p i) =
          (D l).indicator (fun p ↦ G_l l p.1 i) := by
        ext p
        by_cases hpD : p ∈ D l
        · have hpC : p ∈ C l := hD_sub l hpD
          have horb : prefixWord η n p = l.1 := by
            rw [hpref_orb]
            have h := rvOrbitFRList_of_mem_rvSimplexCyl hπ hm hγ₀_loop hunb l.1 hpC.2
            rwa [l.2] at h
          have hcyl_p : cylMap n p = (p.1, ⟨l.1⟩) := by simp [cylMap, horb]
          have hφ_p : φ p i = ψ i (p.1, ⟨l.1⟩) := by
            rw [congrFun (hψ_eq i) p, Function.comp_apply, hcyl_p]
          by_cases hpS : (p.1, ⟨l.1⟩) ∈ S₀
          · have hpS' : p ∈ cylMap n ⁻¹' S₀ := by simpa [hcyl_p] using hpS
            simp [hpD, hpS, hpS', hφ_p, G_l]
          · have hpS' : p ∉ cylMap n ⁻¹' S₀ := by simpa [hcyl_p] using hpS
            simp [hpD, hpS, hpS', G_l]
        · simp [hpD]
      rw [← lintegral_indicator (hS_meas.inter (hD_meas l)), hind_eq,
        lintegral_indicator (hD_meas l)]
    have hRHS_eq : ∫⁻ p in cylMap n ⁻¹' S₀,
          (∑' i : FirstReturnWord π γ₀, ENNReal.ofReal (w i (stateSeq T X₀ η n p)) * φ p i) ∂ℙ =
        ∑' l : { l : List (FirstReturnWord π γ₀) // l.length = n },
          ∫⁻ p in C l,
            (∑' i : FirstReturnWord π γ₀,
              ENNReal.ofReal (w i (wordMap T l.1 p.1)) * G_l l p.1 i) ∂ℙ := by
      have hS_meas : MeasurableSet (cylMap n ⁻¹' S₀) := hcyl_meas n hS₀_meas
      have hset_ae : (cylMap n ⁻¹' S₀) =ᵐ[ℙ] (cylMap n ⁻¹' S₀ ∩ ⋃ l, C l) := by
        filter_upwards [compl_mem_ae_iff.mpr hC_full] with p hp
        have hp' : p ∈ ⋃ l, C l := by simpa using hp
        exact ⟨fun h ↦ ⟨h, hp'⟩, fun h ↦ h.1⟩
      rw [setLIntegral_congr hset_ae, Set.inter_iUnion,
        lintegral_iUnion (fun l ↦ hS_meas.inter (hC_meas l))
          (fun l₁ l₂ hne ↦ (hC_disj hne).mono Set.inter_subset_right Set.inter_subset_right)]
      refine tsum_congr fun l ↦ ?_
      have hind_eq : (cylMap n ⁻¹' S₀ ∩ C l).indicator
            (fun p ↦ ∑' i, ENNReal.ofReal (w i (stateSeq T X₀ η n p)) * φ p i) =
          (C l).indicator
            (fun p ↦ ∑' i, ENNReal.ofReal (w i (wordMap T l.1 p.1)) * G_l l p.1 i) := by
        ext p
        by_cases hpC : p ∈ C l
        · have horb : prefixWord η n p = l.1 := by
            rw [hpref_orb]
            have h := rvOrbitFRList_of_mem_rvSimplexCyl hπ hm hγ₀_loop hunb l.1 hpC.2
            rwa [l.2] at h
          have hcyl_p : cylMap n p = (p.1, ⟨l.1⟩) := by simp [cylMap, horb]
          have hstate : stateSeq T X₀ η n p = wordMap T l.1 p.1 := by
            change wordMap T (prefixWord η n p) p.1 = wordMap T l.1 p.1
            rw [horb]
          by_cases hpS : (p.1, ⟨l.1⟩) ∈ S₀
          · have hpS' : p ∈ cylMap n ⁻¹' S₀ := by simpa [hcyl_p] using hpS
            simp only [Set.mem_inter_iff, hpS', hpC, and_self, Set.indicator_of_mem, hstate]
            refine tsum_congr fun i ↦ ?_
            have hφ_p : φ p i = ψ i (p.1, ⟨l.1⟩) := by
              rw [congrFun (hψ_eq i) p, Function.comp_apply, hcyl_p]
            simp [G_l, hpS, hφ_p]
          · have hpS' : p ∉ cylMap n ⁻¹' S₀ := by simpa [hcyl_p] using hpS
            simp [hpS', hpC, G_l, hpS]
        · simp [hpC]
      rw [← lintegral_indicator (hS_meas.inter (hC_meas l)), hind_eq,
        lintegral_indicator (hC_meas l)]
    simp_rw [hLHS_i]
    rw [tsum_comm, hRHS_eq]
    refine tsum_congr fun l ↦ ?_
    exact rvFwdJointMeasure_cond_step hπ hm hγ₀_pos ν l.1 (hGl_meas l)
  -- Apply abstract projective martingale convergence theorem
  have hw_pos : ∀ i z, 0 < w i z := fun i z ↦ rvDualWeight_pos hπ hm hγ₀_pos i z
  have hw_cont : ∀ i, Continuous (w i) := fun i ↦ continuous_rvDualWeight hπ hm hγ₀_pos i
  have hw_sum : ∀ z, HasSum (fun i ↦ w i z) 1 := fun z ↦ rvDualWeight_hasSum hπ hm hγ₀_pos hunb z
  have hD_w_pos : 0 < (rvDistConst π γ₀) ^ 2 := pow_pos (rvDistConst_pos hπ hm γ₀) 2
  obtain ⟨P_lim, hPlim_meas, hae_lim⟩ :=
    exists_ae_projMartingale_dirac_limit (ℙ := ℙ) (ℱ := ℱ) (T := T) (w := w) (G := G)
      (fun i ↦ continuous_rvDualMap hπ hm i.1) hw_cont hw_pos hw_sum
      hD_w_pos (wordWeight_rvDualWeight_distortion hπ hm hγ₀_pos)
      (rvWordWedgeOpAdj_injective hπ hm hkg e he)
      (stronglyIrreducible_rvWordWedgeOpAdj hπ hm hk1 hkg e he hunb hγ₀_loop)
      hμ₀_pos hu₀ hwu₀ hBu₀ hBw₀ hBc₀ hD_pos hμ_stat hμ_dist hμ_lip hμ_null
      hX₀ hη_filt hmarkov
  -- Transfer a.e. property from `ℙ` to `ν.prod (rvRefMeasure π γ₀)` and slice to a fixed `z₀`
  have hprod_ac : ((ν : Measure (RvClosedSimplex 𝒜)).prod (rvRefMeasure π γ₀)) ≪ ℙ := by
    refine Measure.AbsolutelyContinuous.mk fun E hE hPE ↦ ?_
    have hD₀_pos : 0 < rvDistConst π γ₀ := rvDistConst_pos hπ hm γ₀
    have hdens_lb : ∀ᵐ p ∂((ν : Measure (RvClosedSimplex 𝒜)).prod (rvRefMeasure π γ₀)),
        ENNReal.ofReal (rvDistConst π γ₀)⁻¹ ≤
          ENNReal.ofReal (veechKernel p.1.1 p.2 / veechZ π γ₀ p.1) := by
      have hae_y : ∀ᵐ p ∂((ν : Measure (RvClosedSimplex 𝒜)).prod (rvRefMeasure π γ₀)),
          p.2 ∈ rvSimplexCyl π γ₀ :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
          (ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀)
      filter_upwards [hae_y] with p hp
      refine ENNReal.ofReal_le_ofReal ?_
      have hZ := veechZ_bounds hπ hm hγ₀_pos p.1
      have hZ_pos : 0 < veechZ π γ₀ p.1 := lt_of_lt_of_le one_pos hZ.1
      have hK := (veechKernel_bounds hπ hm hγ₀_pos p.1 (subset_closure hp)).1
      calc (rvDistConst π γ₀)⁻¹ = 1 / rvDistConst π γ₀ := (one_div _).symm
        _ ≤ veechKernel p.1.1 p.2 / rvDistConst π γ₀ :=
            div_le_div_of_nonneg_right hK hD₀_pos.le
        _ ≤ veechKernel p.1.1 p.2 / veechZ π γ₀ p.1 :=
            div_le_div_of_nonneg_left (le_trans zero_le_one hK) hZ_pos hZ.2
    have hle : ENNReal.ofReal (rvDistConst π γ₀)⁻¹ *
          ((ν : Measure (RvClosedSimplex 𝒜)).prod (rvRefMeasure π γ₀)) E ≤ ℙ E := by
      rw [show ℙ E = ∫⁻ p in E, ENNReal.ofReal (veechKernel p.1.1 p.2 / veechZ π γ₀ p.1)
          ∂((ν : Measure (RvClosedSimplex 𝒜)).prod (rvRefMeasure π γ₀)) from
        withDensity_apply _ hE]
      calc ENNReal.ofReal (rvDistConst π γ₀)⁻¹ *
              ((ν : Measure (RvClosedSimplex 𝒜)).prod (rvRefMeasure π γ₀)) E
          = ∫⁻ _p in E, ENNReal.ofReal (rvDistConst π γ₀)⁻¹
              ∂((ν : Measure (RvClosedSimplex 𝒜)).prod (rvRefMeasure π γ₀)) := by
            rw [setLIntegral_const]
        _ ≤ _ := lintegral_mono_ae (ae_restrict_of_ae hdens_lb)
    rw [hPE] at hle
    rcases mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle) with hc0 | hE0
    · exact absurd hc0 (ENNReal.ofReal_pos.mpr (inv_pos.mpr hD₀_pos)).ne'
    · exact hE0
  have hae_slice : ∀ᵐ z ∂(ν : Measure (RvClosedSimplex 𝒜)),
      ∀ᵐ y ∂(rvRefMeasure π γ₀),
        (∀ (φ : ℕ → ℕ) (L' : wedgeFund g k hkg →L[ℝ] wedgeFund g k hkg), StrictMono φ →
          Tendsto (fun m ↦ ‖cocycleOp G η (φ m) (z, y)‖⁻¹ • cocycleOp G η (φ m) (z, y))
            atTop (𝓝 L') →
          LinearMap.range L'.toLinearMap = LinearMap.range (P_lim (z, y)).1.toLinearMap) ∧
        Tendsto (fun n ↦ ‖(cocycleOp G η n (z, y)).adjoint ∘L
          (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_lim (z, y)).1)‖ /
          ‖(cocycleOp G η n (z, y)).adjoint‖) atTop (𝓝 0) ∧
        (∀ v : wedgeFund g k hkg, Tendsto (fun n ↦
          ‖(cocycleOp G η n (z, y)).adjoint v‖ / ‖(cocycleOp G η n (z, y)).adjoint‖)
          atTop (𝓝 ‖(P_lim (z, y)).1 v‖)) := by
    have hae_prod := hprod_ac.ae_le hae_lim
    exact (Measure.ae_ae_of_ae_prod hae_prod).mono fun z hz ↦
      hz.mono fun y hy ↦ ⟨hy.2.1, hy.2.2.2.1, hy.2.2.2.2⟩
  obtain ⟨z₀, hz₀⟩ := hae_slice.exists
  let P_fwd : (𝒜 → ℝ) → Proj1 (wedgeFund g k hkg) := fun y ↦ P_lim (z₀, y)
  have hPfwd_meas : Measurable P_fwd := hPlim_meas.comp (measurable_const.prodMk measurable_id)
  have hinv_ac : rvInvMeasure π γ₀ ≪ rvRefMeasure π γ₀ :=
    (Measure.absolutelyContinuous_of_le
      (rvInvMeasure_le_smul_rvRefMeasure hπ hm hγ₀_pos hunb)).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hae_inv : ∀ᵐ y ∂(rvInvMeasure π γ₀),
      (∀ (φ : ℕ → ℕ) (L' : wedgeFund g k hkg →L[ℝ] wedgeFund g k hkg), StrictMono φ →
        Tendsto (fun m ↦ ‖(rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb (φ m) y).adjoint‖⁻¹ •
          (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb (φ m) y).adjoint) atTop (𝓝 L') →
        LinearMap.range L'.toLinearMap = LinearMap.range (P_fwd y).1.toLinearMap) ∧
      Tendsto (fun n ↦
        ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y ∘L
          (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_fwd y).1)‖ /
        ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖) atTop (𝓝 0) ∧
      (∀ v : wedgeFund g k hkg, Tendsto (fun n ↦
        ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y v‖ /
        ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖) atTop (𝓝 ‖(P_fwd y).1 v‖)) := by
    filter_upwards [hinv_ac.ae_le hz₀] with y hy
    have hcoc_eq : ∀ n, cocycleOp G η n (z₀, y) =
        (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y).adjoint := fun n ↦ by
      rw [cocycleOp_def, hpref_orb, rvInducedWedgeOp_adjoint_eq_wordOp]
    have hcoc_adj : ∀ n, (cocycleOp G η n (z₀, y)).adjoint =
        rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y := fun n ↦ by
      rw [hcoc_eq n, ContinuousLinearMap.adjoint_adjoint]
    refine ⟨?_, ?_, ?_⟩
    · intro φ L' hφ hlim
      refine hy.1 φ L' hφ ?_
      simpa only [hcoc_eq] using hlim
    · simpa only [hcoc_adj] using hy.2.1
    · intro v; simpa only [hcoc_adj] using hy.2.2 v
  have hae_shift : ∀ᵐ y ∂(rvInvMeasure π γ₀),
      ∀ (φ : ℕ → ℕ) (L' : wedgeFund g k hkg →L[ℝ] wedgeFund g k hkg), StrictMono φ →
        Tendsto (fun m ↦
          ‖(rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb (φ m) (rvInducedMap π γ₀ y)).adjoint‖⁻¹ •
            (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb (φ m) (rvInducedMap π γ₀ y)).adjoint)
          atTop (𝓝 L') →
        LinearMap.range L'.toLinearMap =
          LinearMap.range (P_fwd (rvInducedMap π γ₀ y)).1.toLinearMap :=
    ((measurePreserving_rvInducedMap_rvInvMeasure hπ hm hγ₀_pos hunb).quasiMeasurePreserving.ae
      hae_inv).mono fun _ h ↦ h.1
  refine ⟨P_fwd, hPfwd_meas, ?_⟩
  filter_upwards [hae_inv, hae_shift] with y hy hFy
  refine ⟨?_, hy.2.1, hy.2.2⟩
  refine projLim_eq_projAct_of_left_shift
    (g := rvWordWedgeOpAdj hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb y))
    (rvWordWedgeOpAdj_injective hπ hm hkg e he _)
    (M := fun n ↦ (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y).adjoint)
    (N := fun n ↦ (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n (rvInducedMap π γ₀ y)).adjoint)
    (fun n h0 ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : wedgeFund g k hkg)
      have hinj : Function.Injective
          (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n (rvInducedMap π γ₀ y)).adjoint := by
        rw [rvInducedWedgeOp_def, wedgeFundCLM_adjoint]
        exact wedgeFundCLM_injective hkg _
      exact hv (hinj (by simp [h0])))
    (fun n ↦ by
      have h1 : rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb (n + 1) y =
          rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n (rvInducedMap π γ₀ y) ∘L
            rvWordWedgeOp hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb y) := by
        rw [add_comm n 1, rvInducedWedgeOp_add hπ hm hkg e he hγ₀_loop hunb 1 n y,
          rvInducedWedgeOp_one, Function.iterate_one]
      rw [h1, ContinuousLinearMap.adjoint_comp]
      rfl)
    hy.1 hFy

end FwdProjLimit

end Dynamics
