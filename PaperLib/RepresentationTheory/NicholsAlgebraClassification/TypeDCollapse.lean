module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.AltDiagonalCollapse
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Invertible Type-D Collapse Theorem

Pure-proof under standard Lean axioms of the Invertible Type-D collapse criterion
`not_finite_inducedYD_of_invertible_typeD` for induced Yetter–Drinfeld modules over an
algebraically closed characteristic-`0` field.
-/

@[expose] public section

open scoped TensorProduct

namespace NicholsAlgebra

/-! ### 1. Field-Theoretic Root Existence Helper -/

section RootHelpers

variable {K : Type*} [Field K]

private theorem exists_pow_eq [IsAlgClosed K] {L : ℕ} (hL : 0 < L) (γ : K) :
    ∃ α : K, α ^ L = γ := by
  let p : Polynomial K := Polynomial.X ^ L - Polynomial.C γ
  have hdeg : p.degree ≠ 0 := by
    have hnat : p.natDegree = L := by simp [p]
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨α, ?_⟩
  simpa [p, Polynomial.IsRoot.def, sub_eq_zero] using hα

private theorem exists_root_pow_ne_of_three_le [CharZero K] [IsAlgClosed K]
    {L : ℕ} (hL : 3 ≤ L) {γ a : K} (hγ : γ ≠ 0) :
    ∃ ζ : K, ζ ^ L = γ ∧ ζ ≠ a ∧ ζ ^ 2 ≠ 1 := by
  classical
  obtain ⟨r₀, hr₀⟩ := exists_pow_eq (K := K) (by omega : 0 < L) γ
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hγ (by rw [← hr₀, h0, zero_pow (by omega)])
  let p : Polynomial K := Polynomial.X ^ L - 1
  have hp_ne : p ≠ 0 := by
    intro h0
    have := congrArg (fun f : Polynomial K ↦ Polynomial.eval 0 f) h0
    simp [p, zero_pow (by omega : L ≠ 0)] at this
  have hp_natDeg : p.natDegree = L := by
    simpa [p] using Polynomial.natDegree_X_pow_sub_C (n := L) (a := (1 : K))
  have hp_sep : p.Separable := by
    rw [Polynomial.Separable]
    have hderiv : Polynomial.derivative p = Polynomial.C (L : K) * Polynomial.X ^ (L - 1) := by
      simp [p, Polynomial.derivative_X_pow]
    rw [hderiv]
    refine ⟨-1, Polynomial.C ((L : K)⁻¹) * Polynomial.X, ?_⟩
    have hL0 : (L : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : Polynomial.X * Polynomial.X ^ (L - 1) = (Polynomial.X : Polynomial K) ^ L := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc -1 * (Polynomial.X ^ L - 1) +
            Polynomial.C (L : K)⁻¹ * Polynomial.X * (Polynomial.C (L : K) * Polynomial.X ^ (L - 1))
        = -(Polynomial.X ^ L) + 1 +
            (Polynomial.C ((L : K)⁻¹ * (L : K))) * (Polynomial.X * Polynomial.X ^ (L - 1)) := by
          rw [Polynomial.C_mul]; ring
      _ = -(Polynomial.X ^ L) + 1 + 1 * Polynomial.X ^ L := by
          rw [inv_mul_cancel₀ hL0, map_one, hpow]
      _ = 1 := by ring
  have hnodup : p.roots.Nodup := Polynomial.nodup_roots hp_sep
  have hcard_roots : p.roots.card = L := by
    rw [← hp_natDeg]
    exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
  let U : Finset K := p.roots.toFinset
  have hU_card : U.card = L := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  let S : Finset K := U.image (fun ω ↦ r₀ * ω)
  have hS_card : S.card = L := by
    rw [Finset.card_image_of_injective U (mul_right_injective₀ hr₀_ne), hU_card]
  have hS_pow : ∀ z ∈ S, z ^ L = γ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨ω, hω, rfl⟩
    have hroot : Polynomial.IsRoot p ω :=
      (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp hω)
    have hωL : ω ^ L = 1 := by
      simpa [p, Polynomial.IsRoot.def, sub_eq_zero] using hroot
    rw [mul_pow, hr₀, hωL, mul_one]
  let F : Finset K := S.filter (fun z ↦ z = a ∨ z = 1 ∨ z = -1)
  have hF_lt : F.card < S.card := by
    by_cases hL4 : 4 ≤ L
    · have hsub : F ⊆ ({a, 1, -1} : Finset K) := by
        intro z hz
        simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        exact hz.2
      have hle : F.card ≤ 3 := le_trans (Finset.card_le_card hsub) (by
        calc ({a, 1, -1} : Finset K).card ≤ ({1, -1} : Finset K).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ ({-1} : Finset K).card + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by simp)
      omega
    · have hL3 : L = 3 := by omega
      have hnotboth : ¬ ((1 : K) ∈ S ∧ (-1 : K) ∈ S) := by
        rintro ⟨h1, hm1⟩
        have e1 : (1 : K) ^ 3 = γ := hL3 ▸ hS_pow 1 h1
        have em1 : (-1 : K) ^ 3 = γ := hL3 ▸ hS_pow (-1) hm1
        have hEq : (1 : K) = -1 := by
          have : (1 : K) ^ 3 = (-1 : K) ^ 3 := e1.trans em1.symm
          norm_num at this
        have h2 : (2 : K) = 0 := by linear_combination hEq
        exact two_ne_zero h2
      have hle : F.card ≤ 2 := by
        by_cases h1 : (1 : K) ∈ S
        · have hm1 : (-1 : K) ∉ S := fun hm ↦ hnotboth ⟨h1, hm⟩
          have hsub : F ⊆ ({a, 1} : Finset K) := by
            intro z hz
            simp only [F, Finset.mem_filter] at hz
            rcases hz.2 with rfl | rfl | rfl
            · simp
            · simp
            · exact absurd hz.1 hm1
          exact le_trans (Finset.card_le_card hsub) (by
            calc ({a, 1} : Finset K).card ≤ ({1} : Finset K).card + 1 := Finset.card_insert_le _ _
              _ = 2 := by simp)
        · have hsub : F ⊆ ({a, -1} : Finset K) := by
            intro z hz
            simp only [F, Finset.mem_filter] at hz
            rcases hz.2 with rfl | rfl | rfl
            · simp
            · exact absurd hz.1 h1
            · simp
          exact le_trans (Finset.card_le_card hsub) (by
            calc ({a, -1} : Finset K).card ≤ ({-1} : Finset K).card + 1 := Finset.card_insert_le _ _
              _ = 2 := by simp)
      omega
  obtain ⟨ζ, hζS, hζF⟩ := Finset.exists_mem_notMem_of_card_lt_card hF_lt
  simp only [F, Finset.mem_filter, hζS, true_and, not_or] at hζF
  refine ⟨ζ, hS_pow ζ hζS, hζF.1, fun hsq ↦ ?_⟩
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact hζF.2.1 h1
  · exact hζF.2.2 hm1

end RootHelpers

/-! ### 2. Invertible Type-D Collapse Theorem -/

section InvertibleTypeD

variable {K G W : Type*} [Field K] [Group G] [AddCommGroup W] [Module K W]

private def finShiftEquiv {M : ℕ} (hM : 0 < M) : Fin M ≃ Fin M where
  toFun j := ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩
  invFun j := ⟨(j.1 + M - 1) % M, Nat.mod_lt _ hM⟩
  left_inv j := Fin.ext (by
    dsimp only
    by_cases h : j.1 + 1 < M
    · rw [Nat.mod_eq_of_lt h, show j.1 + 1 + M - 1 = j.1 + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt j.2]
    · have hj : j.1 + 1 = M := by omega
      rw [hj, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega)
  right_inv j := Fin.ext (by
    dsimp only
    by_cases h : j.1 = 0
    · have h1 : (j.1 + M - 1) % M = M - 1 := by
        rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.sub_add_cancel hM, Nat.mod_self, h]
    · have h1 : (j.1 + M - 1) % M = j.1 - 1 := by
        rw [show j.1 + M - 1 = (j.1 - 1) + M by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt j.2])

private lemma inv_conj_pow {a b : G} (h : a * b = b⁻¹ * a) (k : ℕ) :
    a * b ^ k = (b ^ k)⁻¹ * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc a * b ^ (k + 1) = (a * b ^ k) * b := by rw [pow_succ, mul_assoc]
      _ = (b ^ k)⁻¹ * (a * b) := by rw [ih, mul_assoc]
      _ = (b ^ k)⁻¹ * (b⁻¹ * a) := by rw [h]
      _ = (b ^ (k + 1))⁻¹ * a := by rw [pow_succ', mul_inv_rev, mul_assoc]

private lemma isBraidedLinearMap_ydActEquiv {σ : G}
    (ρ : Subgroup.centralizer ({σ} : Set G) →* (W ≃ₗ[K] W)) (a : G) :
    IsBraidedLinearMap K (ydActEquiv K G (InducedYDModule K G σ ρ) a).toLinearMap := by
  rw [isBraidedLinearMap_iff]
  refine RackModuleBraidedSpace.tensor2_ext fun x y u v ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, ydActEquiv_apply]
  rw [InducedYDModule.braid_eq_ydBraid,
    ydBraid_tmul_of_mem_weightSpace (InducedYDModule.single_mem_weightSpace x u),
    ydBraid_tmul_of_mem_weightSpace
      (ydAct_mem_weightSpace a x.1 (InducedYDModule.single_mem_weightSpace x u))]
  simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, ydActEquiv_apply]
  congr 1
  rw [← mul_smul, ← mul_smul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    one_mul, conjAct_apply, inv_mul_cancel_right]

private theorem leftDiff_tensorMap_braided {V : Type*} [AddCommGroup V] [Module K V]
    [BraidedVectorSpace K V] {f : V →ₗ[K] V} (hf : IsBraidedLinearMap K f)
    (u : TensorAlgebra K V) :
    TensorProduct.map f (TensorAlgebra.map f).toLinearMap (leftDiff K V u) =
      leftDiff K V (TensorAlgebra.map f u) := by
  have hshift : ∀ (a : TensorAlgebra K V) (ξ : V ⊗[K] TensorAlgebra K V),
      TensorProduct.map f (TensorAlgebra.map f).toLinearMap (braidShift K V a ξ) =
        braidShift K V (TensorAlgebra.map f a)
          (TensorProduct.map f (TensorAlgebra.map f).toLinearMap ξ) := by
    intro a; induction a using TensorAlgebra.induction with
    | algebraMap _ => intro _; simp
    | ι v =>
      intro ξ
      rw [braidShift_ι, TensorAlgebra.map_apply_ι, braidShift_ι]
      induction ξ using TensorProduct.inductionOn with
      | tmul w _ =>
        simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, braidStep_tmul,
          isBraidedLinearMap_iff_tmul.mp hf v w]
        induction BraidedVectorSpace.braid (v ⊗ₜ[K] w) using TensorProduct.inductionOn with
        | tmul _ _ => simp
        | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul _ _ ihx ihy => intro _; rw [braidShift_mul, map_mul, braidShift_mul, ihx, ihy]
    | add _ _ ihx ihy => intro _; simp [map_add, ihx, ihy]
  induction u using TensorAlgebra.induction with
  | algebraMap _ => simp
  | ι _ => simp
  | mul a b iha ihb =>
    rw [leftDiff_mul, map_add, map_mul, leftDiff_mul, hshift, ihb]; congr 1
    rw [← iha]
    induction leftDiff K V a using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | add _ _ iha ihb => simp [map_add, iha, ihb]

private inductive HasTensorWeight {σ : G} {ρ : Subgroup.centralizer ({σ} : Set G) →* (W ≃ₗ[K] W)} :
    G → TensorAlgebra K (InducedYDModule K G σ ρ) → Prop
  | algebraMap (r : K) : HasTensorWeight 1 (algebraMap K _ r)
  | ι (h : G) (v : InducedYDModule K G σ ρ)
      (hv : v ∈ TauCeti.Comodule.weightSpace K G _ h) :
      HasTensorWeight h (TensorAlgebra.ι K v)
  | mul {h₁ h₂ : G} {a b : TensorAlgebra K (InducedYDModule K G σ ρ)}
      (ha : HasTensorWeight h₁ a) (hb : HasTensorWeight h₂ b) :
      HasTensorWeight (h₁ * h₂) (a * b)
  | add {h : G} {a b : TensorAlgebra K (InducedYDModule K G σ ρ)}
      (ha : HasTensorWeight h a) (hb : HasTensorWeight h b) :
      HasTensorWeight h (a + b)
  | smul {h : G} (r : K) {a : TensorAlgebra K (InducedYDModule K G σ ρ)}
      (ha : HasTensorWeight h a) : HasTensorWeight h (r • a)
  | neg {h : G} {a : TensorAlgebra K (InducedYDModule K G σ ρ)}
      (ha : HasTensorWeight h a) : HasTensorWeight h (-a)
  | sub {h : G} {a b : TensorAlgebra K (InducedYDModule K G σ ρ)}
      (ha : HasTensorWeight h a) (hb : HasTensorWeight h b) :
      HasTensorWeight h (a - b)

private theorem braidShift_of_hasTensorWeight {σ : G}
    {ρ : Subgroup.centralizer ({σ} : Set G) →* (W ≃ₗ[K] W)}
    {h : G} {u : TensorAlgebra K (InducedYDModule K G σ ρ)}
    (hu : HasTensorWeight h u) (ξ : InducedYDModule K G σ ρ ⊗[K]
      TensorAlgebra K (InducedYDModule K G σ ρ)) :
    braidShift K (InducedYDModule K G σ ρ) u ξ =
      TensorProduct.map (ydActEquiv K G (InducedYDModule K G σ ρ) h).toLinearMap
        (LinearMap.mulLeft K u) ξ := by
  suffices hlin : braidShift K (InducedYDModule K G σ ρ) u =
      TensorProduct.map (ydActEquiv K G (InducedYDModule K G σ ρ) h).toLinearMap
        (LinearMap.mulLeft K u) from LinearMap.congr_fun hlin ξ
  induction hu with
  | algebraMap r =>
    apply TensorProduct.ext'; intro w a
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
  | ι h v hv =>
    apply TensorProduct.ext'; intro w a
    simp only [braidShift_ι, braidStep_tmul, InducedYDModule.braid_eq_ydBraid,
      ydBraid_tmul_of_mem_weightSpace hv, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      mulLeftV_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe, ydActEquiv_apply,
      LinearMap.mulLeft_apply]
  | mul ha hb iha ihb =>
    apply TensorProduct.ext'; intro w a
    rw [braidShift_mul, ihb, iha]
    simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, ydActEquiv_apply,
      LinearMap.mulLeft_apply, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul, mul_assoc]
  | add ha hb iha ihb =>
    apply TensorProduct.ext'; intro w a
    rw [map_add, LinearMap.add_apply, iha, ihb]
    simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, add_mul, TensorProduct.tmul_add]
  | smul r ha iha =>
    apply TensorProduct.ext'; intro w a
    rw [map_smul, LinearMap.smul_apply, iha]
    simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, Algebra.smul_mul_assoc,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | neg ha iha =>
    apply TensorProduct.ext'; intro w a
    rw [map_neg, LinearMap.neg_apply, iha]
    simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, neg_mul, TensorProduct.tmul_neg]
  | sub ha hb iha ihb =>
    apply TensorProduct.ext'; intro w a
    rw [map_sub, LinearMap.sub_apply, iha, ihb]
    simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, sub_mul, TensorProduct.tmul_sub]

private theorem braidedSkewDeriv_mul_of_hasTensorWeight {σ : G}
    {ρ : Subgroup.centralizer ({σ} : Set G) →* (W ≃ₗ[K] W)}
    {h : G} {u : TensorAlgebra K (InducedYDModule K G σ ρ)}
    (hu : HasTensorWeight h u) (φ : Module.Dual K (InducedYDModule K G σ ρ))
    (y : TensorAlgebra K (InducedYDModule K G σ ρ)) :
    braidedSkewDeriv φ (u * y) =
      braidedSkewDeriv φ u * y +
        u * braidedSkewDeriv (φ.comp (ydActEquiv K G _ h).toLinearMap) y := by
  rw [braidedSkewDeriv_apply, leftDiff_mul, map_add, evalDual_mulRight,
    braidShift_of_hasTensorWeight hu]
  congr 1
  rw [braidedSkewDeriv_apply]
  induction leftDiff K (InducedYDModule K G σ ρ) y using TensorProduct.inductionOn with
  | tmul w a =>
    simp [Algebra.mul_smul_comm]
  | add _ _ h₁ h₂ => simp [map_add, mul_add, h₁, h₂]

private theorem exists_orbit_eigenfunctional [CharZero K] [Finite G] {σ : G}
    (ρ : Subgroup.centralizer ({σ} : Set G) →* (W ≃ₗ[K] W))
    {g r : G} {L : ℕ} (hL : 0 < L)
    (horb_inj : Function.Injective (fun k : Fin L ↦ conjAct (g ^ k.1) r))
    (hgL_r : conjAct (g ^ L) r = r)
    {x_r : InducedYDModule K G σ ρ}
    (hxr_wt : x_r ∈ TauCeti.Comodule.weightSpace K G _ r) (hxr_ne : x_r ≠ 0)
    {γ₁ α₁ : K} (hγ₁ : MonoidAlgebra.single (g ^ L) (1 : K) • x_r = γ₁ • x_r)
    (hα₁ : α₁ ^ L = γ₁) (hα₁_ne : α₁ ≠ 0) :
    ∃ φ : Module.Dual K (InducedYDModule K G σ ρ),
      φ x_r = 1 ∧
      (∀ (x : conjClass G σ) (w : W),
        (∀ k : Fin L, conjAct (g ^ k.1) r ≠ x.1) → φ (InducedYDModule.single ρ x w) = 0) ∧
      (∀ v : InducedYDModule K G σ ρ, φ (MonoidAlgebra.single g (1 : K) • v) = α₁ * φ v) := by
  classical
  let V := InducedYDModule K G σ ρ
  have hγ₁_ne : γ₁ ≠ 0 := by rw [← hα₁]; exact pow_ne_zero L hα₁_ne
  have hM_pos : 0 < orderOf (g ^ L) := orderOf_pos (g ^ L)
  set M := orderOf (g ^ L)
  have hM_ne : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM_pos)
  have hmul_smul : ∀ (a b : G) (v : V),
      MonoidAlgebra.single a (1 : K) • (MonoidAlgebra.single b (1 : K) • v) =
        MonoidAlgebra.single (a * b) (1 : K) • v := fun a b v ↦ by
    rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]
  have hgL_pow_xr : ∀ j : ℕ, MonoidAlgebra.single ((g ^ L) ^ j) (1 : K) • x_r = γ₁ ^ j • x_r := by
    intro j; induction j with
    | zero => simp [single_one_one_smul]
    | succ j ih =>
      rw [pow_succ', ← hmul_smul, ih, single_one_smul_smul, hγ₁, smul_smul, ← pow_succ]
  have hγ₁M : γ₁ ^ M = 1 := by
    have h1 := hgL_pow_xr M
    rw [pow_orderOf_eq_one (g ^ L), single_one_one_smul] at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by
      rw [sub_smul, ← h1, one_smul, sub_self])).resolve_right hxr_ne)
  -- Spectral projection P : V →ₗ[K] V onto the γ₁-eigenspace of g^L
  let P : V →ₗ[K] V :=
    (M : K)⁻¹ • ∑ j : Fin M, (γ₁⁻¹ ^ j.1) • (ydActEquiv K G V ((g ^ L) ^ j.1)).toLinearMap
  have hPxr : P x_r = x_r := by
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, LinearEquiv.coe_coe, ydActEquiv_apply,
      hgL_pow_xr, smul_smul]
    have hterm : ∀ j : Fin M, γ₁⁻¹ ^ j.1 * γ₁ ^ j.1 = 1 := fun j ↦ by
      rw [← mul_pow, inv_mul_cancel₀ hγ₁_ne, one_pow]
    simp_rw [hterm, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul K M x_r, smul_smul, inv_mul_cancel₀ hM_ne, one_smul]
  have hPgL : ∀ v : V, P (MonoidAlgebra.single (g ^ L) (1 : K) • v) = γ₁ • P v := by
    intro v
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, LinearEquiv.coe_coe, ydActEquiv_apply,
      hmul_smul, ← pow_succ]
    rw [smul_comm γ₁ (M : K)⁻¹]
    apply congrArg ((M : K)⁻¹ • ·)
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (finShiftEquiv hM_pos) _ _ fun j ↦ ?_
    rw [smul_smul]
    by_cases hj : j.1 + 1 < M
    · have he : (finShiftEquiv hM_pos j).1 = j.1 + 1 := Nat.mod_eq_of_lt hj
      rw [he]
      congr 1
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hγ₁_ne, one_mul]
    · have hjeq : j.1 + 1 = M := by omega
      have he : (finShiftEquiv hM_pos j).1 = 0 := by
        dsimp [finShiftEquiv]; rw [hjeq, Nat.mod_self]
      rw [he, hjeq, pow_orderOf_eq_one, pow_zero, pow_zero, mul_one]
      have hpow : γ₁⁻¹ ^ j.1 = γ₁ := by
        apply mul_right_cancel₀ (inv_ne_zero hγ₁_ne)
        rw [← pow_succ, hjeq, inv_pow, hγ₁M, inv_one, mul_inv_cancel₀ hγ₁_ne]
      rw [hpow]
  -- Pick a functional f₁ : V →ₗ[K] K with f₁ x_r = 1
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : Module.Dual K V, f₁ x_r = 1 := by
    let b := Module.Basis.ofVectorSpace K V
    have hsupp : (b.repr x_r).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h0 ↦ hxr_ne (b.repr.injective (by simpa using h0))
    obtain ⟨i, hi⟩ := hsupp
    have hci : b.repr x_r i ≠ 0 := Finsupp.mem_support_iff.mp hi
    refine ⟨(b.repr x_r i)⁻¹ • b.coord i, ?_⟩
    simp [Module.Basis.coord_apply, inv_mul_cancel₀ hci]
  let ψ : Module.Dual K V := f₁.comp P
  have hψxr : ψ x_r = 1 := by simp [ψ, hPxr, hf₁]
  have hψgL : ∀ v : V, ψ (MonoidAlgebra.single (g ^ L) (1 : K) • v) = γ₁ * ψ v := fun v ↦ by
    simp [ψ, hPgL v]
  -- Build φ on each weight fiber x : conjClass G σ
  let fiberMap : conjClass G σ → (W →ₗ[K] K) := fun x ↦
    if h : ∃ k : Fin L, conjAct (g ^ k.1) r = x.1 then
      (α₁ ^ (Classical.choose h).1) •
        (ψ ∘ₗ (ydActEquiv K G V (g ^ (Classical.choose h).1)⁻¹).toLinearMap ∘ₗ
          InducedYDModule.lsingle ρ x)
    else 0
  let φ : Module.Dual K V :=
    (Finsupp.lsum K fiberMap).comp (RackModuleBraidedSpace.equivFinsupp (conjCocycle ρ)).toLinearMap
  have hφ_single : ∀ (x : conjClass G σ) (w : W),
      φ (InducedYDModule.single ρ x w) = fiberMap x w := fun x w ↦ by
    change Finsupp.lsum K fiberMap (Finsupp.single x w) = fiberMap x w
    exact Finsupp.lsum_single K fiberMap x w
  have hφ_orb : ∀ (k : Fin L) (x : conjClass G σ) (hx : conjAct (g ^ k.1) r = x.1) (w : W),
      φ (InducedYDModule.single ρ x w) =
        α₁ ^ k.1 * ψ (MonoidAlgebra.single ((g ^ k.1)⁻¹) (1 : K) •
          InducedYDModule.single ρ x w) := by
    intro k x hx w
    rw [hφ_single]
    dsimp only [fiberMap]
    split_ifs with hex
    · have hk_eq : Classical.choose hex = k := horb_inj ((Classical.choose_spec hex).trans hx.symm)
      rw [hk_eq]
      rfl
    · exact absurd ⟨k, hx⟩ hex
  refine ⟨φ, ?_, ?_, ?_⟩
  · -- φ x_r = 1
    by_cases hr_mem : r ∈ conjClass G σ
    · have hxr_eq : x_r = InducedYDModule.single ρ ⟨r, hr_mem⟩ (x_r.toFinsupp ⟨r, hr_mem⟩) := by
        simpa [InducedYDModule.weightProj_apply_of_mem hr_mem x_r] using
          (TauCeti.Comodule.weightProj_of_mem hxr_wt).symm
      rw [hxr_eq, hφ_orb ⟨0, hL⟩ ⟨r, hr_mem⟩ (by simp)]
      dsimp only
      rw [pow_zero, one_mul, pow_zero, inv_one, single_one_one_smul, ← hxr_eq, hψxr]
    · exfalso; apply hxr_ne
      simpa [InducedYDModule.weightProj_apply_of_notMem hr_mem x_r] using
        (TauCeti.Comodule.weightProj_of_mem hxr_wt).symm
  · -- vanishes off the g-orbit of r
    intro x w hnot
    rw [hφ_single]
    dsimp only [fiberMap]
    split_ifs with h
    · rcases h with ⟨k, hk⟩; exact absurd hk (hnot k)
    · rfl
  · -- φ (g • v) = α₁ * φ v
    intro v
    have hlin : φ ∘ₗ (ydActEquiv K G V g).toLinearMap = α₁ • φ := by
      refine RackModuleBraidedSpace.linearMap_ext fun x w ↦ ?_
      change φ (MonoidAlgebra.single g (1 : K) • InducedYDModule.single ρ x w) =
        α₁ * φ (InducedYDModule.single ρ x w)
      let gx : conjClass G σ := ⟨conjAct g x.1, conjAct_mem_conjClass g x.2⟩
      have hgv_eq : MonoidAlgebra.single g (1 : K) • InducedYDModule.single ρ x w =
          InducedYDModule.single ρ gx (ρ (conjActionCocycle σ g x) w) :=
        InducedYDModule.single_one_smul_single g x w
      by_cases hex : ∃ k : Fin L, conjAct (g ^ k.1) r = x.1
      · rcases hex with ⟨k, hk⟩
        rw [hφ_orb k x hk w]
        by_cases hlt : k.1 + 1 < L
        · have hgx : conjAct (g ^ (k.1 + 1)) r = gx.1 := by
            simp only [gx, pow_succ', conjAct_mul_left, hk]
          rw [hgv_eq, hφ_orb ⟨k.1 + 1, hlt⟩ gx hgx, ← hgv_eq, hmul_smul,
            show (g ^ (k.1 + 1))⁻¹ * g = (g ^ k.1)⁻¹ by rw [pow_succ]; group,
            pow_succ', mul_assoc]
        · have hkeq : k.1 + 1 = L := by omega
          have hgx : conjAct (g ^ 0) r = gx.1 := by
            simp only [gx, pow_zero, conjAct_one_left]
            rw [← hk, ← conjAct_mul_left, ← pow_succ', hkeq, hgL_r]
          rw [hgv_eq, hφ_orb ⟨0, hL⟩ gx hgx, ← hgv_eq]
          dsimp only
          rw [pow_zero, one_mul, pow_zero, inv_one, single_one_one_smul]
          have hstep : MonoidAlgebra.single g (1 : K) • InducedYDModule.single ρ x w =
              MonoidAlgebra.single (g ^ L) (1 : K) •
                (MonoidAlgebra.single (g ^ k.1)⁻¹ (1 : K) • InducedYDModule.single ρ x w) := by
            rw [hmul_smul, show g ^ L * (g ^ k.1)⁻¹ = g by
              rw [show g ^ L = g * g ^ k.1 from
                (congrArg (g ^ ·) hkeq.symm).trans (pow_succ' g k.1)]
              group]
          rw [hstep, hψgL, ← hα₁,
            show α₁ ^ L = α₁ * α₁ ^ k.1 from
              (congrArg (α₁ ^ ·) hkeq.symm).trans (pow_succ' α₁ k.1), mul_assoc]
      · have hnot_gx : ¬ ∃ k : Fin L, conjAct (g ^ k.1) r = gx.1 := by
          rintro ⟨k, hk⟩
          by_cases hk0 : k.1 = 0
          · apply hex; refine ⟨⟨L - 1, by omega⟩, ?_⟩
            apply conjAct_right_injective g
            rw [← conjAct_mul_left, ← pow_succ', Nat.sub_add_cancel hL, hgL_r]
            simpa [gx, hk0] using hk
          · apply hex; refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩
            apply conjAct_right_injective g
            rw [← conjAct_mul_left, ← pow_succ', Nat.sub_add_cancel (by omega)]
            exact hk
        rw [hφ_single, hgv_eq, hφ_single]
        simp [fiberMap, hnot_gx, hex]
    exact LinearMap.congr_fun hlin v

private theorem not_finite_of_two_degree2_skew_pair [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] [BraidedVectorSpace K V]
    {z₀ z₁ : TensorAlgebra K V}
    (hε_z₀ : TensorAlgebra.algebraMapInv z₀ = 0)
    (hε_z₁ : TensorAlgebra.algebraMapInv z₁ = 0)
    {φ₀ ψ₀ φ₁ ψ₁ : Module.Dual K V}
    {c ζ : K} (hc_ne : c ≠ 0) (hζ_ne : ζ ≠ 0) (hζ_sq_ne : ζ ^ 2 ≠ 1)
    {IsRLeft : TensorAlgebra K V → Prop}
    (hIsRLeft_one : IsRLeft 1)
    (hIsRLeft_zero : IsRLeft 0)
    (hIsRLeft_add : ∀ {a b}, IsRLeft a → IsRLeft b → IsRLeft (a + b))
    (hIsRLeft_sub : ∀ {a b}, IsRLeft a → IsRLeft b → IsRLeft (a - b))
    (hIsRLeft_smul : ∀ (a : K) {b}, IsRLeft b → IsRLeft (a • b))
    (hIsRLeft_mul_z₀ : ∀ {y}, IsRLeft y → IsRLeft (z₀ * y))
    (hIsRLeft_mul_z₁ : ∀ {y}, IsRLeft y → IsRLeft (z₁ * y))
    (hD₀_z₀_mul : ∀ {y}, IsRLeft y →
      braidedSkewDeriv ψ₀ (braidedSkewDeriv φ₀ (z₀ * y)) =
        c • y + ζ • (z₀ * braidedSkewDeriv ψ₀ (braidedSkewDeriv φ₀ y)))
    (hD₀_z₁_mul : ∀ {y}, IsRLeft y →
      braidedSkewDeriv ψ₀ (braidedSkewDeriv φ₀ (z₁ * y)) =
        ζ⁻¹ • (z₁ * braidedSkewDeriv ψ₀ (braidedSkewDeriv φ₀ y)))
    (hD₁_z₀_mul : ∀ {y}, IsRLeft y →
      braidedSkewDeriv ψ₁ (braidedSkewDeriv φ₁ (z₀ * y)) =
        ζ⁻¹ • (z₀ * braidedSkewDeriv ψ₁ (braidedSkewDeriv φ₁ y)))
    (hD₁_z₁_mul : ∀ {y}, IsRLeft y →
      braidedSkewDeriv ψ₁ (braidedSkewDeriv φ₁ (z₁ * y)) =
        c • y + ζ • (z₁ * braidedSkewDeriv ψ₁ (braidedSkewDeriv φ₁ y))) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K V) := by
  let D₀ : TensorAlgebra K V →ₗ[K] TensorAlgebra K V :=
    (braidedSkewDeriv ψ₀).comp (braidedSkewDeriv φ₀)
  let D₁ : TensorAlgebra K V →ₗ[K] TensorAlgebra K V :=
    (braidedSkewDeriv ψ₁).comp (braidedSkewDeriv φ₁)
  let U : TensorAlgebra K V := z₀ * z₁ - ζ⁻¹ • (z₁ * z₀)
  have hIsRLeft_U_mul : ∀ {y}, IsRLeft y → IsRLeft (U * y) := fun {y} hy ↦ by
    rw [show U * y = z₀ * (z₁ * y) - ζ⁻¹ • (z₁ * (z₀ * y)) by
      simp [U, sub_mul, Algebra.smul_mul_assoc, mul_assoc]]
    exact hIsRLeft_sub (hIsRLeft_mul_z₀ (hIsRLeft_mul_z₁ hy))
      (hIsRLeft_smul _ (hIsRLeft_mul_z₁ (hIsRLeft_mul_z₀ hy)))
  have hIsRLeft_Upow : ∀ n : ℕ, IsRLeft (U ^ n) := fun n ↦ by
    induction n with
    | zero => rw [pow_zero]; exact hIsRLeft_one
    | succ n ih => rw [pow_succ']; exact hIsRLeft_U_mul ih
  have hD₁_U_mul : ∀ {y}, IsRLeft y → D₁ (U * y) = U * D₁ y := fun {y} hy ↦ by
    rw [show U * y = z₀ * (z₁ * y) - ζ⁻¹ • (z₁ * (z₀ * y)) by
      simp [U, sub_mul, Algebra.smul_mul_assoc, mul_assoc],
      map_sub, map_smul]
    change braidedSkewDeriv ψ₁ (braidedSkewDeriv φ₁ (z₀ * (z₁ * y))) -
        ζ⁻¹ • braidedSkewDeriv ψ₁ (braidedSkewDeriv φ₁ (z₁ * (z₀ * y))) = U * D₁ y
    rw [hD₁_z₀_mul (hIsRLeft_mul_z₁ hy), hD₁_z₁_mul hy,
      hD₁_z₁_mul (hIsRLeft_mul_z₀ hy), hD₁_z₀_mul hy]
    change ζ⁻¹ • (z₀ * (c • y + ζ • (z₁ * D₁ y))) -
        ζ⁻¹ • (c • (z₀ * y) + ζ • (z₁ * (ζ⁻¹ • (z₀ * D₁ y)))) = U * D₁ y
    simp only [mul_add, Algebra.mul_smul_comm, smul_add, smul_smul, inv_mul_cancel₀ hζ_ne,
      mul_inv_cancel₀ hζ_ne, one_smul, sub_mul, Algebra.smul_mul_assoc, mul_assoc, U]
    abel
  have hD₁_Upow : ∀ n : ℕ, D₁ (U ^ n) = 0 := fun n ↦ by
    induction n with
    | zero => simp [D₁]
    | succ n ih => rw [pow_succ', hD₁_U_mul (hIsRLeft_Upow n), ih, mul_zero]
  have hD₀_U_mul : ∀ {y}, IsRLeft y → D₀ (U * y) = (c * (1 - ζ⁻¹ ^ 2)) • (z₁ * y) + U * D₀ y :=
    fun {y} hy ↦ by
      rw [show U * y = z₀ * (z₁ * y) - ζ⁻¹ • (z₁ * (z₀ * y)) by
        simp [U, sub_mul, Algebra.smul_mul_assoc, mul_assoc],
        map_sub, map_smul]
      change braidedSkewDeriv ψ₀ (braidedSkewDeriv φ₀ (z₀ * (z₁ * y))) -
          ζ⁻¹ • braidedSkewDeriv ψ₀ (braidedSkewDeriv φ₀ (z₁ * (z₀ * y))) = _
      rw [hD₀_z₀_mul (hIsRLeft_mul_z₁ hy), hD₀_z₁_mul hy,
        hD₀_z₁_mul (hIsRLeft_mul_z₀ hy), hD₀_z₀_mul hy]
      change (c • (z₁ * y) + ζ • (z₀ * (ζ⁻¹ • (z₁ * D₀ y)))) -
          ζ⁻¹ • (ζ⁻¹ • (z₁ * (c • y + ζ • (z₀ * D₀ y)))) = _
      simp only [mul_add, Algebra.mul_smul_comm, smul_add, smul_smul, mul_inv_cancel₀ hζ_ne,
        inv_mul_cancel₀ hζ_ne, one_smul, sub_mul, Algebra.smul_mul_assoc, mul_assoc, U]
      rw [show c * (1 - ζ⁻¹ ^ 2) = c - ζ⁻¹ * (ζ⁻¹ * c) by ring, sub_smul]
      abel
  have hIsRLeft_D₀_Upow : ∀ n : ℕ, IsRLeft (D₀ (U ^ n)) := fun n ↦ by
    induction n with
    | zero =>
      simp only [pow_zero, D₀, LinearMap.comp_apply, braidedSkewDeriv_one, map_zero]
      exact hIsRLeft_zero
    | succ n ih =>
      rw [pow_succ', hD₀_U_mul (hIsRLeft_Upow n)]
      exact hIsRLeft_add (hIsRLeft_smul _ (hIsRLeft_mul_z₁ (hIsRLeft_Upow n))) (hIsRLeft_U_mul ih)
  let C : K := c ^ 2 * (1 - ζ⁻¹ ^ 2)
  have hC_ne : C ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 2 hc_ne) (sub_ne_zero.mpr fun h1 ↦ hζ_sq_ne ?_)
    rw [inv_pow] at h1; exact inv_eq_one.mp h1.symm
  have hD₁₀_Upow : ∀ n : ℕ, D₁ (D₀ (U ^ (n + 1))) = (((n + 1 : ℕ) : K) * C) • (U ^ n) := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_one, show U = U * 1 from (mul_one U).symm, hD₀_U_mul hIsRLeft_one,
        show D₀ 1 = 0 by simp [D₀], mul_zero, add_zero, map_smul]
      change (c * (1 - ζ⁻¹ ^ 2)) • braidedSkewDeriv ψ₁ (braidedSkewDeriv φ₁ (z₁ * 1)) = _
      rw [hD₁_z₁_mul hIsRLeft_one, show braidedSkewDeriv ψ₁ (braidedSkewDeriv φ₁ 1) = 0 by simp,
        mul_zero, smul_zero, add_zero, smul_smul, pow_zero, Nat.cast_one, one_mul]
      congr 1; dsimp [C]; ring
    | succ n ih =>
      rw [pow_succ' U (n + 1), hD₀_U_mul (hIsRLeft_Upow (n + 1)), map_add, map_smul]
      have h1 : D₁ (z₁ * U ^ (n + 1)) = c • U ^ (n + 1) := by
        change braidedSkewDeriv ψ₁ (braidedSkewDeriv φ₁ (z₁ * U ^ (n + 1))) = _
        rw [hD₁_z₁_mul (hIsRLeft_Upow (n + 1))]
        change c • U ^ (n + 1) + ζ • (z₁ * D₁ (U ^ (n + 1))) = _
        rw [hD₁_Upow (n + 1), mul_zero, smul_zero, add_zero]
      rw [h1, hD₁_U_mul (hIsRLeft_D₀_Upow (n + 1)), ih, Algebra.mul_smul_comm, ← pow_succ' U n,
        smul_smul, ← add_smul]
      congr 1; dsimp [C]; push_cast; ring
  let w₁ : List (Module.Dual K V) := [ψ₁, φ₁, ψ₀, φ₀]
  have hw₁_apply : ∀ a : TensorAlgebra K V, iteratedBraidedSkewDeriv w₁ a = D₁ (D₀ a) := fun a ↦ by
    simp [w₁, D₁, D₀]
  let wk : ℕ → List (Module.Dual K V) := Nat.rec [] fun _ prev ↦ prev ++ w₁
  have hε_U : TensorAlgebra.algebraMapInv U = 0 := by
    simp [U, hε_z₀, hε_z₁]
  have hiter_gt : ∀ k d : ℕ,
      iteratedBraidedSkewDeriv (wk k) (U ^ (k + d)) =
        (((k + d).descFactorial k : K) * C ^ k) • (U ^ d) := by
    intro k; induction k with
    | zero => intro d; simp [wk]
    | succ k ih =>
      intro d
      change iteratedBraidedSkewDeriv (wk k ++ w₁) (U ^ (k + 1 + d)) = _
      rw [iteratedBraidedSkewDeriv_append, LinearMap.comp_apply, hw₁_apply,
        show k + 1 + d = (k + d) + 1 by omega, hD₁₀_Upow (k + d), map_smul, ih d, smul_smul]
      congr 1
      have hdesc : (k + d + 1).descFactorial (k + 1) = (k + d + 1) * (k + d).descFactorial k :=
        Nat.succ_descFactorial_succ (k + d) k
      rw [hdesc, Nat.cast_mul, pow_succ]
      push_cast; ring
  have hiter_lt : ∀ k n : ℕ, n < k → iteratedBraidedSkewDeriv (wk k) (U ^ n) = 0 := by
    intro k; induction k with
    | zero => intro n hn; omega
    | succ k ih =>
      intro n hn
      change iteratedBraidedSkewDeriv (wk k ++ w₁) (U ^ n) = 0
      rw [iteratedBraidedSkewDeriv_append, LinearMap.comp_apply, hw₁_apply]
      cases n with
      | zero => simp [D₀, D₁]
      | succ m =>
        rw [hD₁₀_Upow m, map_smul, ih m (by omega), smul_zero]
  let Lfunc : ℕ → Module.Dual K (BraidedNicholsAlgebra K V) := fun k ↦
    Submodule.liftQ (braidedNicholsRadical K V)
      (TensorAlgebra.algebraMapInv.toLinearMap.comp (iteratedBraidedSkewDeriv (wk k)))
      (fun a ha ↦ ha (wk k))
  have hLfunc_mk : ∀ (k : ℕ) (a : TensorAlgebra K V),
      Lfunc k (BraidedNicholsAlgebra.mk K V a) =
        TensorAlgebra.algebraMapInv (iteratedBraidedSkewDeriv (wk k) a) := fun _ _ ↦ rfl
  have hLfunc_pow : ∀ k n : ℕ,
      Lfunc k (BraidedNicholsAlgebra.mk K V U ^ n) =
        if n = k then (k.factorial : K) * C ^ k else 0 := by
    intro k n
    rw [← map_pow, hLfunc_mk]
    split_ifs with hnk
    · subst hnk
      have h := hiter_gt n 0
      simp only [add_zero, pow_zero, Nat.descFactorial_self] at h
      rw [h, map_smul, map_one, smul_eq_mul, mul_one]
    · rcases lt_or_gt_of_ne hnk with hlt | hgt
      · rw [hiter_lt k n hlt, map_zero]
      · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = k + (d + 1) := ⟨n - k - 1, by omega⟩
        rw [hiter_gt k (d + 1), map_smul, map_pow, hε_U, zero_pow (Nat.succ_ne_zero d), smul_zero]
  have hli : LinearIndependent K (fun n : ℕ ↦ BraidedNicholsAlgebra.mk K V U ^ n) := by
    rw [linearIndependent_iff_injective_finsuppLinearCombination, injective_iff_map_eq_zero]
    intro l hl; ext k
    by_cases hk : k ∈ l.support
    · have hp := congrArg (Lfunc k) hl
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_zero,
        hLfunc_pow] at hp
      rw [Finset.sum_eq_single k (fun n _ hnk ↦ by simp [hnk])
        (fun habs ↦ absurd hk habs)] at hp
      simp only [↓reduceIte] at hp
      exact (smul_eq_zero.mp hp).resolve_right
        (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) (pow_ne_zero k hC_ne))
    · exact Finsupp.notMem_support_iff.mp hk
  exact fun _ ↦ Module.Finite.not_linearIndependent_of_infinite _ hli

private lemma braidedSkewDeriv_smul_dual {V : Type*} [AddCommGroup V] [Module K V]
    [BraidedVectorSpace K V] (r : K) (θ : Module.Dual K V) (u : TensorAlgebra K V) :
    braidedSkewDeriv (r • θ) u = r • braidedSkewDeriv θ u := by
  rw [braidedSkewDeriv_apply, braidedSkewDeriv_apply]
  induction leftDiff K V u using TensorProduct.inductionOn with
  | tmul _ _ => simp [mul_smul]
  | add _ _ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]

private lemma exists_weightSpace_common_eigenvector [IsAlgClosed K]
    [Finite G] [Module.Finite K W] [Nontrivial W]
    {σ : G} (ρ : Subgroup.centralizer ({σ} : Set G) →* (W ≃ₗ[K] W))
    {x h : G} (hx : x ∈ conjClass G σ) (hcomm : Commute h x) :
    ∃ (v : InducedYDModule K G σ ρ) (lam γ : K),
      v ∈ TauCeti.Comodule.weightSpace K G _ x ∧ v ≠ 0 ∧
      lam ≠ 0 ∧ γ ≠ 0 ∧
      MonoidAlgebra.single x (1 : K) • v = lam • v ∧
      MonoidAlgebra.single h (1 : K) • v = γ • v := by
  let V := InducedYDModule K G σ ρ
  let Vx : Submodule K V := TauCeti.Comodule.weightSpace K G V x
  have hVx_fin : Module.Finite K Vx := by
    have _ : Module.Finite K V := inferInstance
    infer_instance
  have hVx_nt : Nontrivial Vx := by
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    refine ⟨⟨⟨InducedYDModule.single ρ ⟨x, hx⟩ w₀,
        InducedYDModule.single_mem_weightSpace ⟨x, hx⟩ w₀⟩, 0, fun h0 ↦ hw₀ ?_⟩⟩
    have hv0 : InducedYDModule.single ρ ⟨x, hx⟩ w₀ = 0 := congrArg Subtype.val h0
    exact RackModuleBraidedSpace.lsingle_injective _ (hv0.trans (map_zero _).symm)
  have hhx : conjAct h x = x := (conjAct_eq_self_iff_commute h x).mpr hcomm
  let actVx : ∀ a : G, conjAct a x = x → Module.End K Vx := fun a ha ↦
    (ydActEquiv K G V a).toLinearMap.restrict fun v hv ↦ by
      have hm := ydAct_mem_weightSpace a x hv; rwa [ha] at hm
  have hcomm_Vx : actVx x (conjAct_self x) * actVx h hhx =
      actVx h hhx * actVx x (conjAct_self x) := by
    refine LinearMap.ext fun ⟨v, hv⟩ ↦ Subtype.ext ?_
    change MonoidAlgebra.single x (1 : K) • (MonoidAlgebra.single h (1 : K) • v) =
      MonoidAlgebra.single h (1 : K) • (MonoidAlgebra.single x (1 : K) • v)
    rw [← mul_smul, ← mul_smul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      one_mul, hcomm.symm.eq]
  obtain ⟨vSub, hvSub0, hv_eigs⟩ := exists_common_eigenvector_of_commute
    [actVx x (conjAct_self x), actVx h hhx] (by
      intro a ha b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | rfl | exact hcomm_Vx | exact hcomm_Vx.symm)
  obtain ⟨lam, hlam_sub⟩ := hv_eigs (actVx x (conjAct_self x)) (by simp)
  obtain ⟨γ, hγ_sub⟩ := hv_eigs (actVx h hhx) (by simp)
  have hv_ne : vSub.1 ≠ 0 := fun h0 ↦ hvSub0 (Subtype.ext h0)
  have hxv : MonoidAlgebra.single x (1 : K) • vSub.1 = lam • vSub.1 := congrArg Subtype.val hlam_sub
  have hhv : MonoidAlgebra.single h (1 : K) • vSub.1 = γ • vSub.1 := congrArg Subtype.val hγ_sub
  have hlam_ne : lam ≠ 0 := fun h0 ↦ hv_ne ((ydActEquiv K G V x).injective (by
    simpa [h0] using hxv))
  have hγ_ne : γ ≠ 0 := fun h0 ↦ hv_ne ((ydActEquiv K G V h).injective (by
    simpa [h0] using hhv))
  exact ⟨vSub.1, lam, γ, vSub.2, hv_ne, hlam_ne, hγ_ne, hxv, hhv⟩

private lemma cross_pair_sum_eq_zero {σ : G}
    {ρ : Subgroup.centralizer ({σ} : Set G) →* (W ≃ₗ[K] W)}
    {g a : G} {L : ℕ} {x_r x_s : InducedYDModule K G σ ρ}
    {φ₀ ψ₀ : Module.Dual K (InducedYDModule K G σ ρ)}
    {γ₁ γ₂ ζ C₀ : K} (hγ₁_ne : γ₁ ≠ 0) (hγ₂_ne : γ₂ ≠ 0)
    (hζL : ζ ^ L = γ₁ * γ₂) (hζ_sq_ne : ζ ^ 2 ≠ 1)
    (hgLxr : MonoidAlgebra.single (g ^ L) (1 : K) • x_r = γ₁ • x_r)
    (hgLxs : MonoidAlgebra.single (g ^ L) (1 : K) • x_s = γ₂ • x_s)
    (hφ₀_gL : ∀ v, φ₀ (MonoidAlgebra.single (g ^ L) (1 : K) • v) = γ₁ * φ₀ v)
    (hψ₀_gL : ∀ v, ψ₀ (MonoidAlgebra.single (g ^ L) (1 : K) • v) = γ₂ * ψ₀ v)
    (haL : a * g ^ L = (g ^ L)⁻¹ * a) :
    C₀ * (φ₀ (MonoidAlgebra.single a (1 : K) • x_r) * ψ₀ (MonoidAlgebra.single a (1 : K) • x_s) *
      ∑ k : Fin L, (ζ⁻¹ ^ 2) ^ k.1) = 0 := by
  let V := InducedYDModule K G σ ρ
  have hmul_smul : ∀ (p q : G) (v : V),
      MonoidAlgebra.single p (1 : K) • (MonoidAlgebra.single q (1 : K) • v) =
        MonoidAlgebra.single (p * q) (1 : K) • v := fun p q v ↦ by
    rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]
  have hcomm_inv : g ^ L * a = a * (g ^ L)⁻¹ := by
    calc g ^ L * a = g ^ L * (a * g ^ L) * (g ^ L)⁻¹ := by group
      _ = g ^ L * ((g ^ L)⁻¹ * a) * (g ^ L)⁻¹ := by rw [haL]
      _ = a * (g ^ L)⁻¹ := by group
  have hφ_a : (γ₁ - γ₁⁻¹) * φ₀ (MonoidAlgebra.single a (1 : K) • x_r) = 0 := by
    have h1 := hφ₀_gL (MonoidAlgebra.single a (1 : K) • x_r)
    have hgLinv_xr : MonoidAlgebra.single (g ^ L)⁻¹ (1 : K) • x_r = γ₁⁻¹ • x_r :=
      (ydActEquiv K G V (g ^ L)).injective (by
        simp only [ydActEquiv_apply, hmul_smul, mul_inv_cancel, single_one_one_smul,
          single_one_smul_smul, hgLxr, smul_smul, inv_mul_cancel₀ hγ₁_ne, one_smul])
    have h2 : MonoidAlgebra.single (g ^ L) (1 : K) • (MonoidAlgebra.single a (1 : K) • x_r) =
        γ₁⁻¹ • (MonoidAlgebra.single a (1 : K) • x_r) := by
      rw [hmul_smul, hcomm_inv, ← hmul_smul, hgLinv_xr, single_one_smul_smul]
    rw [h2, map_smul, smul_eq_mul] at h1
    linear_combination -h1
  have hψ_a : (γ₂ - γ₂⁻¹) * ψ₀ (MonoidAlgebra.single a (1 : K) • x_s) = 0 := by
    have h1 := hψ₀_gL (MonoidAlgebra.single a (1 : K) • x_s)
    have hgLinv_xs : MonoidAlgebra.single (g ^ L)⁻¹ (1 : K) • x_s = γ₂⁻¹ • x_s :=
      (ydActEquiv K G V (g ^ L)).injective (by
        simp only [ydActEquiv_apply, hmul_smul, mul_inv_cancel, single_one_one_smul,
          single_one_smul_smul, hgLxs, smul_smul, inv_mul_cancel₀ hγ₂_ne, one_smul])
    have h2 : MonoidAlgebra.single (g ^ L) (1 : K) • (MonoidAlgebra.single a (1 : K) • x_s) =
        γ₂⁻¹ • (MonoidAlgebra.single a (1 : K) • x_s) := by
      rw [hmul_smul, hcomm_inv, ← hmul_smul, hgLinv_xs, single_one_smul_smul]
    rw [h2, map_smul, smul_eq_mul] at h1
    linear_combination -h1
  by_cases h1 : γ₁ ^ 2 = 1
  · by_cases h2 : γ₂ ^ 2 = 1
    · have hsum0 : ∑ k : Fin L, (ζ⁻¹ ^ 2) ^ k.1 = 0 := by
        have hne : ζ⁻¹ ^ 2 - 1 ≠ 0 := by
          intro h0
          have hsq : ζ⁻¹ ^ 2 = 1 := sub_eq_zero.mp h0
          rw [inv_pow] at hsq
          exact hζ_sq_ne (inv_eq_one.mp hsq)
        have hgeom := geom_sum_mul (ζ⁻¹ ^ 2) L
        have hpow1 : (ζ⁻¹ ^ 2) ^ L = 1 := by
          rw [← pow_mul, mul_comm 2 L, pow_mul, inv_pow, hζL, inv_pow, mul_pow, h1, h2,
            mul_one, inv_one]
        rw [hpow1, sub_self] at hgeom
        rw [Fin.sum_univ_eq_sum_range]
        exact (mul_eq_zero.mp hgeom).resolve_right hne
      rw [hsum0, mul_zero, mul_zero]
    · have hsub2 : γ₂ - γ₂⁻¹ ≠ 0 := fun h0 ↦ h2 (by
        have : γ₂ = γ₂⁻¹ := sub_eq_zero.mp h0
        rw [sq]; conv_rhs => rw [← mul_inv_cancel₀ hγ₂_ne]; rw [← this])
      have hψ0 : ψ₀ (MonoidAlgebra.single a (1 : K) • x_s) = 0 :=
        (mul_eq_zero.mp hψ_a).resolve_left hsub2
      simp [hψ0]
  · have hsub1 : γ₁ - γ₁⁻¹ ≠ 0 := fun h0 ↦ h1 (by
      have : γ₁ = γ₁⁻¹ := sub_eq_zero.mp h0
      rw [sq]; conv_rhs => rw [← mul_inv_cancel₀ hγ₁_ne]; rw [← this])
    have hφ0 : φ₀ (MonoidAlgebra.single a (1 : K) • x_r) = 0 :=
      (mul_eq_zero.mp hφ_a).resolve_left hsub1
    simp [hφ0]

private lemma braidedSkewDeriv_comp_mul_of_leftDiff_sum {σ : G}
    {ρ : Subgroup.centralizer ({σ} : Set G) →* (W ≃ₗ[K] W)}
    {R S : Set G}
    (hR_actS : ∀ h ∈ S, ∀ x ∈ R, conjAct h x ∈ R)
    {h : G} {z : TensorAlgebra K (InducedYDModule K G σ ρ)}
    (hz_wt : HasTensorWeight h z)
    {L : ℕ} {C₀ : K} {coeff : Fin L → K} {elem : Fin L → G}
    {u_r u_s : Fin L → InducedYDModule K G σ ρ}
    (helemS : ∀ k, elem k ∈ S)
    (hus_wt : ∀ k, u_s k ∈ TauCeti.Comodule.weightSpace K G _ (elem k))
    (hleftDiff_z : leftDiff K (InducedYDModule K G σ ρ) z =
      C₀ • ∑ k : Fin L, coeff k • (u_r k ⊗ₜ[K] TensorAlgebra.ι K (u_s k)))
    {φ ψ : Module.Dual K (InducedYDModule K G σ ρ)} {a₁ a₂ : K}
    (hψR : ∀ (x : conjClass G σ) (w : W), x.1 ∈ R → ψ (InducedYDModule.single ρ x w) = 0)
    (hderiv_z_ψ : braidedSkewDeriv ψ z = 0)
    (hφh : ∀ v, φ (MonoidAlgebra.single h (1 : K) • v) = a₁ * φ v)
    (hψh : ∀ v, ψ (MonoidAlgebra.single h (1 : K) • v) = a₂ * ψ v)
    {y : TensorAlgebra K (InducedYDModule K G σ ρ)}
    (hy : ∀ θ : Module.Dual K (InducedYDModule K G σ ρ),
      (∀ (x : conjClass G σ) (w : W), x.1 ∈ R → θ (InducedYDModule.single ρ x w) = 0) →
      braidedSkewDeriv θ y = 0) :
    braidedSkewDeriv ψ (braidedSkewDeriv φ (z * y)) =
      braidedSkewDeriv ψ (braidedSkewDeriv φ z) * y +
        (a₁ * a₂) • (z * braidedSkewDeriv ψ (braidedSkewDeriv φ y)) := by
  let V := InducedYDModule K G σ ρ
  have hφ_comp : φ.comp (ydActEquiv K G V h).toLinearMap = a₁ • φ := LinearMap.ext fun v ↦ by
    simpa using hφh v
  have hψ_comp : ψ.comp (ydActEquiv K G V h).toLinearMap = a₂ • ψ := LinearMap.ext fun v ↦ by
    simpa using hψh v
  rw [braidedSkewDeriv_mul_of_hasTensorWeight hz_wt, hφ_comp, braidedSkewDeriv_smul_dual,
    Algebra.mul_smul_comm, map_add, map_smul,
    braidedSkewDeriv_mul_of_hasTensorWeight hz_wt ψ, hderiv_z_ψ, zero_mul,
    zero_add, hψ_comp, braidedSkewDeriv_smul_dual, Algebra.mul_smul_comm, smul_smul]
  congr 1
  rw [braidedSkewDeriv_apply φ z, hleftDiff_z, map_smul, map_sum,
    Algebra.smul_mul_assoc, Finset.sum_mul, map_smul, map_sum, map_smul, map_sum,
    Algebra.smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_smul, evalDual_tmul, Algebra.smul_mul_assoc, smul_smul]
  rw [braidedSkewDeriv_mul_of_hasTensorWeight (HasTensorWeight.ι (elem k) (u_s k) (hus_wt k)),
    braidedSkewDeriv_ι, hy _ (fun x w hxR ↦ by
      change ψ (MonoidAlgebra.single (elem k) (1 : K) • InducedYDModule.single ρ x w) = 0
      rw [InducedYDModule.single_one_smul_single]
      exact hψR _ _ (hR_actS (elem k) (helemS k) x.1 hxR)),
    mul_zero, add_zero]

/-- **Invertible Type-D Collapse Theorem (under standard Lean axioms)**:
Over an algebraically closed characteristic-`0` field `K`, for any finite group `G`, `σ ∈ G`,
finite-dimensional nontrivial `W`, and `ρ : C_G(σ) →* (W ≃ₗ[K] W)`, suppose there exist
disjoint subsets `R, S ⊆ conjClass G σ`, elements `r ∈ R`, `s ∈ S`, and `t ∈ G` such that:
1. `R` and `S` are stable under conjugation by `R ∪ S` and by `t`,
2. `(r * s) ^ 2 ≠ (s * r) ^ 2`, and
3. `conjAct t (r * s) = (r * s)⁻¹`.
Then `BraidedNicholsAlgebra K (InducedYDModule K G σ ρ)` is infinite-dimensional over `K`. -/
theorem not_finite_inducedYD_of_invertible_typeD [CharZero K] [IsAlgClosed K]
    [Finite G] [Module.Finite K W] [Nontrivial W]
    {σ : G} (ρ : Subgroup.centralizer ({σ} : Set G) →* (W ≃ₗ[K] W))
    {R S : Set G} (hRsub : R ⊆ conjClass G σ) (hSsub : S ⊆ conjClass G σ)
    (hdisj : Disjoint R S)
    {r s t : G} (hrR : r ∈ R) (hsS : s ∈ S)
    (hR_act : ∀ a ∈ R ∪ S, ∀ x ∈ R, conjAct a x ∈ R)
    (hS_act : ∀ a ∈ R ∪ S, ∀ y ∈ S, conjAct a y ∈ S)
    (hR_t : ∀ x ∈ R, conjAct t x ∈ R)
    (hS_t : ∀ y ∈ S, conjAct t y ∈ S)
    (hsq_ne : (r * s) ^ 2 ≠ (s * r) ^ 2)
    (ht_inv : conjAct t (r * s) = (r * s)⁻¹) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G σ ρ)) := by
  classical
  let V := InducedYDModule K G σ ρ
  let g : G := r * s
  have hmul_smul : ∀ (a b : G) (v : V),
      MonoidAlgebra.single a (1 : K) • (MonoidAlgebra.single b (1 : K) • v) =
        MonoidAlgebra.single (a * b) (1 : K) • v := fun a b v ↦ by
    rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]
  -- Step 1: orbit length L ≥ 3 of r under g
  have hex_L : ∃ k : ℕ, 0 < k ∧ conjAct (g ^ k) r = r :=
    ⟨orderOf g, orderOf_pos g, by rw [pow_orderOf_eq_one, conjAct_one_left]⟩
  set L := Nat.find hex_L
  have hL_spec : 0 < L ∧ conjAct (g ^ L) r = r := Nat.find_spec hex_L
  have hL_pos : 0 < L := hL_spec.1
  have hgL_r : conjAct (g ^ L) r = r := hL_spec.2
  have hL_min : ∀ k, 0 < k → k < L → conjAct (g ^ k) r ≠ r := fun k hk hlt ↦ fun heq ↦
    Nat.find_min hex_L hlt ⟨hk, heq⟩
  have hcomm_gL_r : Commute (g ^ L) r := (conjAct_eq_self_iff_commute _ _).mp hgL_r
  have hcomm_gL_s : Commute (g ^ L) s := by
    have h1 : Commute (g ^ L) g := Commute.pow_left (Commute.refl g) L
    have hs_eq : s = r⁻¹ * g := by simp [g]
    rw [hs_eq]
    exact hcomm_gL_r.inv_right.mul_right h1
  have hgL_s : conjAct (g ^ L) s = s := (conjAct_eq_self_iff_commute _ _).mpr hcomm_gL_s
  have hL_ge3 : 3 ≤ L := by
    by_contra hlt
    have hL12 : L = 1 ∨ L = 2 := by omega
    rcases hL12 with h1 | h2
    · have hcomm : Commute g r := by simpa [h1] using hcomm_gL_r
      have hrs : r * s = s * r := mul_left_cancel (a := r) (by
        simpa [g, mul_assoc] using hcomm.eq.symm)
      exact hsq_ne (by rw [hrs])
    · have hcomm : Commute (g ^ 2) r := by simpa [h2] using hcomm_gL_r
      have h3 : r * (s * r * s * r) = r * (r * s * r * s) := by
        simpa [g, sq, mul_assoc] using hcomm.eq
      have h4 := mul_left_cancel h3
      exact hsq_ne (by simpa [sq, mul_assoc] using h4.symm)
  have horb_r_inj : Function.Injective (fun k : Fin L ↦ conjAct (g ^ k.1) r) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hdiff : conjAct (g ^ (j.1 - i.1)) r = r := by
        apply conjAct_right_injective (g ^ i.1)
        rw [← conjAct_mul_left, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
        exact hij.symm
      exact hL_min (j.1 - i.1) (by omega) (by omega) hdiff
    · have hdiff : conjAct (g ^ (i.1 - j.1)) r = r := by
        apply conjAct_right_injective (g ^ j.1)
        rw [← conjAct_mul_left, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hgt)]
        exact hij
      exact hL_min (i.1 - j.1) (by omega) (by omega) hdiff
  have horb_s_inj : Function.Injective (fun k : Fin L ↦ conjAct (g ^ k.1) s) := by
    intro i j hij
    by_contra hne
    have hdiff_s : ∀ a b : Fin L, a.1 < b.1 →
        conjAct (g ^ a.1) s = conjAct (g ^ b.1) s → False := by
      intro a b hab heq
      have hcs : Commute (g ^ (b.1 - a.1)) s := (conjAct_eq_self_iff_commute _ _).mp (by
        apply conjAct_right_injective (g ^ a.1)
        rw [← conjAct_mul_left, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hab)]
        exact heq.symm)
      have hcg : Commute (g ^ (b.1 - a.1)) g := Commute.pow_left (Commute.refl g) _
      have hcr : Commute (g ^ (b.1 - a.1)) r := by
        have hr_eq : r = g * s⁻¹ := by simp [g]
        rw [hr_eq]; exact hcg.mul_right hcs.inv_right
      exact hL_min (b.1 - a.1) (by omega) (by omega) ((conjAct_eq_self_iff_commute _ _).mpr hcr)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hdiff_s i j hlt hij
    · exact hdiff_s j i hgt hij.symm
  -- Closure of R, S under g^k and t, t⁻¹
  have hR_g : ∀ x ∈ R, conjAct g x ∈ R := fun x hx ↦ by
    rw [show conjAct g x = conjAct r (conjAct s x) from conjAct_mul_left r s x]
    exact hR_act r (Or.inl hrR) _ (hR_act s (Or.inr hsS) x hx)
  have hS_g : ∀ y ∈ S, conjAct g y ∈ S := fun y hy ↦ by
    rw [show conjAct g y = conjAct r (conjAct s y) from conjAct_mul_left r s y]
    exact hS_act r (Or.inl hrR) _ (hS_act s (Or.inr hsS) y hy)
  have hR_gpow : ∀ (k : ℕ) (x : G), x ∈ R → conjAct (g ^ k) x ∈ R := fun k ↦ by
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih => intro x hx; rw [pow_succ', conjAct_mul_left]; exact hR_g _ (ih x hx)
  have hS_gpow : ∀ (k : ℕ) (y : G), y ∈ S → conjAct (g ^ k) y ∈ S := fun k ↦ by
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih => intro y hy; rw [pow_succ', conjAct_mul_left]; exact hS_g _ (ih y hy)
  have hR_ginv : ∀ x ∈ R, conjAct g⁻¹ x ∈ R := fun x hx ↦ by
    have h1 : g⁻¹ = g ^ (orderOf g - 1) := by
      apply mul_left_cancel (a := g)
      rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
    rw [h1]; exact hR_gpow _ x hx
  have hR_tinv : ∀ x ∈ R, conjAct t⁻¹ x ∈ R := fun x hx ↦ by
    have hpow : ∀ k : ℕ, ∀ y ∈ R, conjAct (t ^ k) y ∈ R := fun k ↦ by
      induction k with
      | zero => intro y hy; simpa using hy
      | succ k ih => intro y hy; rw [pow_succ', conjAct_mul_left]; exact hR_t _ (ih y hy)
    have h1 : t⁻¹ = t ^ (orderOf t - 1) := by
      apply mul_left_cancel (a := t)
      rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel (orderOf_pos t), pow_orderOf_eq_one]
    rw [h1]; exact hpow _ x hx
  -- Step 2: Common eigenvectors x_r ∈ V_r, x_s ∈ V_s
  obtain ⟨x_r, lam, γ₁, hxr_wt, hxr_ne, hlam_ne, hγ₁_ne, hrxr, hgLxr⟩ :=
    exists_weightSpace_common_eigenvector ρ (hRsub hrR) hcomm_gL_r
  obtain ⟨x_s, μ, γ₂, hxs_wt, hxs_ne, hμ_ne, hγ₂_ne, hsxs, hgLxs⟩ :=
    exists_weightSpace_common_eigenvector ρ (hSsub hsS) hcomm_gL_s
  -- Step 3: Pick ζ, α₁, α₂
  obtain ⟨ζ, hζL, hζ_ne_lm, hζ_sq_ne⟩ :=
    exists_root_pow_ne_of_three_le (K := K) hL_ge3 (a := lam * μ) (mul_ne_zero hγ₁_ne hγ₂_ne)
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ mul_ne_zero hγ₁_ne hγ₂_ne (by
    rw [← hζL, h0, zero_pow (Nat.ne_of_gt hL_pos)])
  obtain ⟨α₂, hα₂L⟩ := exists_pow_eq (K := K) hL_pos γ₂
  have hα₂_ne : α₂ ≠ 0 := fun h0 ↦ hγ₂_ne (by rw [← hα₂L, h0, zero_pow (Nat.ne_of_gt hL_pos)])
  let α₁ : K := ζ * α₂⁻¹
  have hα₁_ne : α₁ ≠ 0 := mul_ne_zero hζ_ne (inv_ne_zero hα₂_ne)
  have hα₁₂ : α₁ * α₂ = ζ := by simp [α₁, inv_mul_cancel_right₀ hα₂_ne]
  have hα₁L : α₁ ^ L = γ₁ := by
    apply mul_right_cancel₀ hγ₂_ne
    calc α₁ ^ L * γ₂ = α₁ ^ L * α₂ ^ L := by rw [hα₂L]
      _ = (α₁ * α₂) ^ L := (mul_pow α₁ α₂ L).symm
      _ = γ₁ * γ₂ := by rw [hα₁₂, hζL]
  -- Step 4: Construct u, z₀, z₁ and compute leftDiff
  let ιV : V →ₗ[K] TensorAlgebra K V := TensorAlgebra.ι K
  let TAct : G → (TensorAlgebra K V →ₐ[K] TensorAlgebra K V) := fun a ↦
    TensorAlgebra.map (ydActEquiv K G V a).toLinearMap
  have hTAct_mul : ∀ (a b : G) (x : TensorAlgebra K V), TAct a (TAct b x) = TAct (a * b) x := by
    intro a b x
    have heq : (TAct a).comp (TAct b) = TAct (a * b) := by
      apply TensorAlgebra.hom_ext; ext v
      simp [TAct, hmul_smul]
    exact AlgHom.congr_fun heq x
  let u : TensorAlgebra K V :=
    ιV x_r * ιV x_s - ιV (MonoidAlgebra.single r (1 : K) • x_s) * ιV x_r
  have hleftDiff_u : leftDiff K V u =
      x_r ⊗ₜ[K] ιV x_s - (lam * μ)⁻¹ • ((MonoidAlgebra.single g (1 : K) • x_r) ⊗ₜ[K]
        ιV (MonoidAlgebra.single g (1 : K) • x_s)) := by
    have hrxs_wt : MonoidAlgebra.single r (1 : K) • x_s ∈
        TauCeti.Comodule.weightSpace K G V (conjAct r s) := ydAct_mem_weightSpace r s hxs_wt
    have hrinv_xr : MonoidAlgebra.single r⁻¹ (1 : K) • x_r = lam⁻¹ • x_r :=
      (ydActEquiv K G V r).injective (by
        simp only [ydActEquiv_apply, hmul_smul, mul_inv_cancel, single_one_one_smul,
          single_one_smul_smul, hrxr, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul])
    have hsinv_xs : MonoidAlgebra.single s⁻¹ (1 : K) • x_s = μ⁻¹ • x_s :=
      (ydActEquiv K G V s).injective (by
        simp only [ydActEquiv_apply, hmul_smul, mul_inv_cancel, single_one_one_smul,
          single_one_smul_smul, hsxs, smul_smul, inv_mul_cancel₀ hμ_ne, one_smul])
    have hrsr_xr : MonoidAlgebra.single (conjAct r s) (1 : K) • x_r =
        lam⁻¹ • (MonoidAlgebra.single g (1 : K) • x_r) := by
      rw [show conjAct r s = g * r⁻¹ by simp [g, conjAct_apply], ← hmul_smul, hrinv_xr,
        single_one_smul_smul]
    have hr_xs : MonoidAlgebra.single r (1 : K) • x_s =
        μ⁻¹ • (MonoidAlgebra.single g (1 : K) • x_s) := by
      rw [show r = g * s⁻¹ by simp [g], ← hmul_smul, hsinv_xs, single_one_smul_smul]
    have hpair : ∀ (h : G) (a b : V), a ∈ TauCeti.Comodule.weightSpace K G V h →
        leftDiff K V (ιV a * ιV b) =
          a ⊗ₜ[K] ιV b + (MonoidAlgebra.single h (1 : K) • b) ⊗ₜ[K] ιV a := by
      intro h a b ha
      dsimp only [ιV]
      rw [leftDiff_mul, leftDiff_ι, leftDiff_ι, LinearMap.lTensor_tmul, LinearMap.mulRight_apply,
        one_mul, braidShift_ι, braidStep_tmul, InducedYDModule.braid_eq_ydBraid,
        ydBraid_tmul_of_mem_weightSpace ha, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
        mulLeftV_tmul, mul_one]
    have hsub : leftDiff K V u =
        x_r ⊗ₜ[K] ιV x_s -
          (MonoidAlgebra.single (conjAct r s) (1 : K) • x_r) ⊗ₜ[K]
            ιV (MonoidAlgebra.single r (1 : K) • x_s) := by
      rw [show u = ιV x_r * ιV x_s - ιV (MonoidAlgebra.single r (1 : K) • x_s) * ιV x_r from rfl,
        map_sub, hpair r x_r x_s hxr_wt, hpair (conjAct r s) _ x_r hrxs_wt]
      abel
    rw [hsub, hrsr_xr, hr_xs, map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      smul_smul, ← mul_inv_rev]
  have hleftDiff_TAct_u : ∀ a : G, leftDiff K V (TAct a u) =
      (MonoidAlgebra.single a (1 : K) • x_r) ⊗ₜ[K] ιV (MonoidAlgebra.single a (1 : K) • x_s) -
        (lam * μ)⁻¹ • ((MonoidAlgebra.single (a * g) (1 : K) • x_r) ⊗ₜ[K]
          ιV (MonoidAlgebra.single (a * g) (1 : K) • x_s)) := by
    intro a
    rw [← leftDiff_tensorMap_braided (isBraidedLinearMap_ydActEquiv ρ a) u, hleftDiff_u]
    simp [ιV, hmul_smul]
  let z₀ : TensorAlgebra K V := ∑ k : Fin L, (ζ⁻¹ ^ k.1) • TAct (g ^ k.1) u
  let z₁ : TensorAlgebra K V := TAct t z₀
  let C₀ : K := 1 - (lam * μ)⁻¹ * ζ
  have hC₀_ne : C₀ ≠ 0 := by
    intro h0
    have h1 : (lam * μ)⁻¹ * ζ = 1 := by linear_combination -h0
    have h2 : ζ = lam * μ := by
      calc ζ = (lam * μ) * ((lam * μ)⁻¹ * ζ) := by
            rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hlam_ne hμ_ne), one_mul]
        _ = lam * μ := by rw [h1, mul_one]
    exact hζ_ne_lm h2
  have hleftDiff_z₀ : leftDiff K V z₀ =
      C₀ • ∑ k : Fin L, (ζ⁻¹ ^ k.1) •
        ((MonoidAlgebra.single (g ^ k.1) (1 : K) • x_r) ⊗ₜ[K]
          ιV (MonoidAlgebra.single (g ^ k.1) (1 : K) • x_s)) := by
    simp only [z₀, map_sum, map_smul, hleftDiff_TAct_u, smul_sub, Finset.sum_sub_distrib]
    let f : Fin L → V ⊗[K] TensorAlgebra K V := fun k ↦
      (ζ⁻¹ ^ k.1) • ((MonoidAlgebra.single (g ^ k.1) (1 : K) • x_r) ⊗ₜ[K]
        ιV (MonoidAlgebra.single (g ^ k.1) (1 : K) • x_s))
    have hsum2 : (∑ k : Fin L, (ζ⁻¹ ^ k.1) • ((lam * μ)⁻¹ •
        ((MonoidAlgebra.single (g ^ k.1 * g) (1 : K) • x_r) ⊗ₜ[K]
          ιV (MonoidAlgebra.single (g ^ k.1 * g) (1 : K) • x_s)))) =
        ((lam * μ)⁻¹ * ζ) • ∑ k : Fin L, f k := by
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (finShiftEquiv hL_pos) _ _ fun k ↦ ?_
      dsimp only [f]
      rw [smul_smul, smul_smul, ← pow_succ]
      by_cases hk : k.1 + 1 < L
      · have he : (finShiftEquiv hL_pos k).1 = k.1 + 1 := Nat.mod_eq_of_lt hk
        rw [he]
        congr 1
        rw [pow_succ']
        have hsc : (lam * μ)⁻¹ * ζ * (ζ⁻¹ * ζ⁻¹ ^ k.1) = ζ⁻¹ ^ k.1 * (lam * μ)⁻¹ := by
          calc (lam * μ)⁻¹ * ζ * (ζ⁻¹ * ζ⁻¹ ^ k.1)
              = (lam * μ)⁻¹ * (ζ * ζ⁻¹) * ζ⁻¹ ^ k.1 := by ring
            _ = ζ⁻¹ ^ k.1 * (lam * μ)⁻¹ := by rw [mul_inv_cancel₀ hζ_ne, mul_one, mul_comm]
        exact hsc.symm
      · have hkeq : k.1 + 1 = L := by omega
        have he : (finShiftEquiv hL_pos k).1 = 0 := by
          dsimp [finShiftEquiv]; rw [hkeq, Nat.mod_self]
        rw [he, hkeq, hgLxr, hgLxs, map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
          smul_smul, smul_smul, pow_zero, pow_zero, mul_one, single_one_one_smul,
          single_one_one_smul]
        congr 1
        have hpow : ζ⁻¹ ^ k.1 * (γ₁ * γ₂) = ζ := by
          rw [← hζL,
            show ζ ^ L = ζ ^ k.1 * ζ from (congrArg (ζ ^ ·) hkeq.symm).trans (pow_succ ζ k.1),
            inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hζ_ne), one_mul]
        calc ζ⁻¹ ^ k.1 * (lam * μ)⁻¹ * γ₂ * γ₁
            = (lam * μ)⁻¹ * (ζ⁻¹ ^ k.1 * (γ₁ * γ₂)) := by ring
          _ = (lam * μ)⁻¹ * ζ := by rw [hpow]
    rw [hsum2, show C₀ = 1 - (lam * μ)⁻¹ * ζ from rfl, sub_smul, one_smul]
  have hleftDiff_z₁ : leftDiff K V z₁ =
      C₀ • ∑ k : Fin L, (ζ⁻¹ ^ k.1) •
        ((MonoidAlgebra.single (t * g ^ k.1) (1 : K) • x_r) ⊗ₜ[K]
          ιV (MonoidAlgebra.single (t * g ^ k.1) (1 : K) • x_s)) := by
    rw [show z₁ = TAct t z₀ from rfl,
      ← leftDiff_tensorMap_braided (isBraidedLinearMap_ydActEquiv ρ t) z₀, hleftDiff_z₀]
    simp [ιV, hmul_smul]
  -- Weights of z₀ (weight g) and z₁ (weight g⁻¹)
  have hu_wt : ∀ a : G, HasTensorWeight (conjAct a g) (TAct a u) := fun a ↦ by
    have hrxs_wt : MonoidAlgebra.single r (1 : K) • x_s ∈
        TauCeti.Comodule.weightSpace K G V (conjAct r s) := ydAct_mem_weightSpace r s hxs_wt
    have h1 : HasTensorWeight (conjAct a r * conjAct a s)
        (ιV (MonoidAlgebra.single a (1 : K) • x_r) * ιV (MonoidAlgebra.single a (1 : K) • x_s)) :=
      HasTensorWeight.mul
        (HasTensorWeight.ι _ _ (ydAct_mem_weightSpace a r hxr_wt))
        (HasTensorWeight.ι _ _ (ydAct_mem_weightSpace a s hxs_wt))
    have h2 : HasTensorWeight (conjAct a (conjAct r s) * conjAct a r)
        (ιV (MonoidAlgebra.single a (1 : K) • (MonoidAlgebra.single r (1 : K) • x_s)) *
          ιV (MonoidAlgebra.single a (1 : K) • x_r)) :=
      HasTensorWeight.mul
        (HasTensorWeight.ι _ _ (ydAct_mem_weightSpace a (conjAct r s) hrxs_wt))
        (HasTensorWeight.ι _ _ (ydAct_mem_weightSpace a r hxr_wt))
    have heq1 : conjAct a r * conjAct a s = conjAct a g := by
      rw [← conjAct_mul_right]
    have heq2 : conjAct a (conjAct r s) * conjAct a r = conjAct a g := by
      rw [← conjAct_mul_right, show conjAct r s * r = g by simp [g, conjAct_apply]]
    rw [heq1] at h1; rw [heq2] at h2
    simpa [u, TAct, ιV] using HasTensorWeight.sub h1 h2
  have hz₀_wt : HasTensorWeight g z₀ := by
    have hsum : ∀ s : Finset (Fin L),
        HasTensorWeight g (∑ k ∈ s, (ζ⁻¹ ^ k.1) • TAct (g ^ k.1) u) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        simpa [zero_smul] using HasTensorWeight.smul (0 : K) (by
          have := hu_wt 1; simpa using this : HasTensorWeight g (TAct 1 u))
      | insert k s hk ih =>
        rw [Finset.sum_insert hk]
        refine HasTensorWeight.add (HasTensorWeight.smul _ ?_) ih
        have hcomm : conjAct (g ^ k.1) g = g :=
          (conjAct_eq_self_iff_commute _ _).mpr (Commute.pow_left (Commute.refl g) k.1)
        simpa [hcomm] using hu_wt (g ^ k.1)
    exact hsum Finset.univ
  have hz₁_wt : HasTensorWeight g⁻¹ z₁ := by
    have hsum : ∀ s : Finset (Fin L),
        HasTensorWeight g⁻¹ (∑ k ∈ s, (ζ⁻¹ ^ k.1) • TAct (t * g ^ k.1) u) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        simpa [zero_smul] using HasTensorWeight.smul (0 : K) (by
          have := hu_wt t; rw [ht_inv] at this; exact this : HasTensorWeight g⁻¹ (TAct t u))
      | insert k s hk ih =>
        rw [Finset.sum_insert hk]
        refine HasTensorWeight.add (HasTensorWeight.smul _ ?_) ih
        have hconj : conjAct (t * g ^ k.1) g = g⁻¹ := by
          rw [conjAct_mul_left, (conjAct_eq_self_iff_commute _ _).mpr
            (Commute.pow_left (Commute.refl g) k.1), ht_inv]
        have := hu_wt (t * g ^ k.1); rwa [hconj] at this
    have hz₁_eq : z₁ = ∑ k : Fin L, (ζ⁻¹ ^ k.1) • TAct (t * g ^ k.1) u := by
      simp [z₁, z₀, map_sum, map_smul, hTAct_mul]
    rw [hz₁_eq]; exact hsum Finset.univ
  -- Step 5: Construct φ₀, ψ₀, φ₁, ψ₁
  obtain ⟨φ₀, hφ₀_xr, hφ₀_supp, hφ₀_g⟩ := exists_orbit_eigenfunctional ρ hL_pos horb_r_inj hgL_r
    hxr_wt hxr_ne hgLxr hα₁L hα₁_ne
  obtain ⟨ψ₀, hψ₀_xs, hψ₀_supp, hψ₀_g⟩ := exists_orbit_eigenfunctional ρ hL_pos horb_s_inj hgL_s
    hxs_wt hxs_ne hgLxs hα₂L hα₂_ne
  let φ₁ : Module.Dual K V := φ₀.comp (ydActEquiv K G V t⁻¹).toLinearMap
  let ψ₁ : Module.Dual K V := ψ₀.comp (ydActEquiv K G V t⁻¹).toLinearMap
  have hφ₀_ginv : ∀ v : V, φ₀ (MonoidAlgebra.single g⁻¹ (1 : K) • v) = α₁⁻¹ * φ₀ v := fun v ↦ by
    have h1 := hφ₀_g (MonoidAlgebra.single g⁻¹ (1 : K) • v)
    rw [hmul_smul, mul_inv_cancel, single_one_one_smul] at h1
    apply mul_left_cancel₀ hα₁_ne
    rw [← h1, ← mul_assoc, mul_inv_cancel₀ hα₁_ne, one_mul]
  have hψ₀_ginv : ∀ v : V, ψ₀ (MonoidAlgebra.single g⁻¹ (1 : K) • v) = α₂⁻¹ * ψ₀ v := fun v ↦ by
    have h1 := hψ₀_g (MonoidAlgebra.single g⁻¹ (1 : K) • v)
    rw [hmul_smul, mul_inv_cancel, single_one_one_smul] at h1
    apply mul_left_cancel₀ hα₂_ne
    rw [← h1, ← mul_assoc, mul_inv_cancel₀ hα₂_ne, one_mul]
  have ht_g_comm' : t * g = g⁻¹ * t := by
    rw [← ht_inv, conjAct_apply, inv_mul_cancel_right]
  have ht_g_comm : t⁻¹ * g = g⁻¹ * t⁻¹ := by
    have hinv : g⁻¹ * t⁻¹ = t⁻¹ * g := by
      have h := congrArg Inv.inv ht_g_comm'
      simpa [mul_inv_rev] using h
    exact hinv.symm
  have hφ₁_g : ∀ v : V, φ₁ (MonoidAlgebra.single g (1 : K) • v) = α₁⁻¹ * φ₁ v := fun v ↦ by
    change φ₀ (MonoidAlgebra.single t⁻¹ (1 : K) • (MonoidAlgebra.single g (1 : K) • v)) =
      α₁⁻¹ * φ₀ (MonoidAlgebra.single t⁻¹ (1 : K) • v)
    rw [hmul_smul, ht_g_comm, ← hmul_smul, hφ₀_ginv]
  have hφ₁_ginv : ∀ v : V, φ₁ (MonoidAlgebra.single g⁻¹ (1 : K) • v) = α₁ * φ₁ v := fun v ↦ by
    have h1 := hφ₁_g (MonoidAlgebra.single g⁻¹ (1 : K) • v)
    rw [hmul_smul, mul_inv_cancel, single_one_one_smul] at h1
    apply mul_left_cancel₀ (inv_ne_zero hα₁_ne)
    rw [← h1, ← mul_assoc, inv_mul_cancel₀ hα₁_ne, one_mul]
  have hψ₁_g : ∀ v : V, ψ₁ (MonoidAlgebra.single g (1 : K) • v) = α₂⁻¹ * ψ₁ v := fun v ↦ by
    change ψ₀ (MonoidAlgebra.single t⁻¹ (1 : K) • (MonoidAlgebra.single g (1 : K) • v)) =
      α₂⁻¹ * ψ₀ (MonoidAlgebra.single t⁻¹ (1 : K) • v)
    rw [hmul_smul, ht_g_comm, ← hmul_smul, hψ₀_ginv]
  have hψ₁_ginv : ∀ v : V, ψ₁ (MonoidAlgebra.single g⁻¹ (1 : K) • v) = α₂ * ψ₁ v := fun v ↦ by
    have h1 := hψ₁_g (MonoidAlgebra.single g⁻¹ (1 : K) • v)
    rw [hmul_smul, mul_inv_cancel, single_one_one_smul] at h1
    apply mul_left_cancel₀ (inv_ne_zero hα₂_ne)
    rw [← h1, ← mul_assoc, inv_mul_cancel₀ hα₂_ne, one_mul]
  -- Support vanishing: ψ₀, ψ₁ vanish on V_x for all x ∈ R
  have hvanish_R : ∀ (θ : Module.Dual K V),
      (∀ (x : conjClass G σ) (w : W), x.1 ∈ R → θ (InducedYDModule.single ρ x w) = 0) →
      ∀ (x : G) (v : V), x ∈ R → v ∈ TauCeti.Comodule.weightSpace K G V x → θ v = 0 := by
    intro θ hθ x v hx hv
    by_cases hxm : x ∈ conjClass G σ
    · have hv_eq : v = InducedYDModule.single ρ ⟨x, hxm⟩ (v.toFinsupp ⟨x, hxm⟩) := by
        have h := (TauCeti.Comodule.weightProj_of_mem hv).symm
        rwa [InducedYDModule.weightProj_apply_of_mem hxm v] at h
      rw [hv_eq]; exact hθ ⟨x, hxm⟩ _ hx
    · have hv0 : v = 0 := by
        have h := (TauCeti.Comodule.weightProj_of_mem hv).symm
        rwa [InducedYDModule.weightProj_apply_of_notMem hxm v] at h
      rw [hv0, map_zero]
  have hψ₀_R : ∀ (x : conjClass G σ) (w : W), x.1 ∈ R → ψ₀ (InducedYDModule.single ρ x w) = 0 := by
    intro x w hxR
    refine hψ₀_supp x w fun k hk ↦ ?_
    have hxS : x.1 ∈ S := hk ▸ hS_gpow k.1 s hsS
    exact Set.disjoint_left.mp hdisj hxR hxS
  have hψ₁_R : ∀ (x : conjClass G σ) (w : W), x.1 ∈ R → ψ₁ (InducedYDModule.single ρ x w) = 0 := by
    intro x w hxR
    change ψ₀ (MonoidAlgebra.single t⁻¹ (1 : K) • InducedYDModule.single ρ x w) = 0
    rw [InducedYDModule.single_one_smul_single]
    exact hψ₀_R _ _ (hR_tinv x.1 hxR)
  -- Step 6: Compute D₀, D₁ on z₀, z₁
  have hφ₀_gpow : ∀ (k : ℕ) (v : V),
      φ₀ (MonoidAlgebra.single (g ^ k) (1 : K) • v) = α₁ ^ k * φ₀ v := by
    intro k; induction k with
    | zero => intro v; simp [single_one_one_smul]
    | succ k ih => intro v; rw [pow_succ', ← hmul_smul, hφ₀_g, ih, pow_succ']; ring
  have hψ₀_gpow : ∀ (k : ℕ) (v : V),
      ψ₀ (MonoidAlgebra.single (g ^ k) (1 : K) • v) = α₂ ^ k * ψ₀ v := by
    intro k; induction k with
    | zero => intro v; simp [single_one_one_smul]
    | succ k ih => intro v; rw [pow_succ', ← hmul_smul, hψ₀_g, ih, pow_succ']; ring
  have hφ₀_ginvpow : ∀ (k : ℕ) (v : V),
      φ₀ (MonoidAlgebra.single ((g ^ k)⁻¹) (1 : K) • v) = α₁⁻¹ ^ k * φ₀ v := by
    intro k; induction k with
    | zero => intro v; simp [single_one_one_smul]
    | succ k ih =>
      intro v; rw [pow_succ, mul_inv_rev, ← hmul_smul, hφ₀_ginv, ih, pow_succ']; ring
  have hψ₀_ginvpow : ∀ (k : ℕ) (v : V),
      ψ₀ (MonoidAlgebra.single ((g ^ k)⁻¹) (1 : K) • v) = α₂⁻¹ ^ k * ψ₀ v := by
    intro k; induction k with
    | zero => intro v; simp [single_one_one_smul]
    | succ k ih =>
      intro v; rw [pow_succ, mul_inv_rev, ← hmul_smul, hψ₀_ginv, ih, pow_succ']; ring
  have ht_gpow : ∀ k : ℕ, t * g ^ k = (g ^ k)⁻¹ * t := inv_conj_pow ht_g_comm'
  have htinv_gpow : ∀ k : ℕ, t⁻¹ * g ^ k = (g ^ k)⁻¹ * t⁻¹ := inv_conj_pow ht_g_comm
  let c : K := (L : K) * C₀
  have hc_ne : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL_pos)) hC₀_ne
  -- Vanishing of any R-vanishing dual on z₀, z₁
  have hderiv_z₀_Rvanish : ∀ (θ : Module.Dual K V),
      (∀ (x : conjClass G σ) (w : W), x.1 ∈ R → θ (InducedYDModule.single ρ x w) = 0) →
      braidedSkewDeriv θ z₀ = 0 := by
    intro θ hθ
    rw [braidedSkewDeriv_apply, hleftDiff_z₀, map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
    intro k _
    rw [map_smul, evalDual_tmul,
      hvanish_R θ hθ (conjAct (g ^ k.1) r) _ (hR_gpow k.1 r hrR)
        (ydAct_mem_weightSpace (g ^ k.1) r hxr_wt), zero_smul, smul_zero]
  have hderiv_z₁_Rvanish : ∀ (θ : Module.Dual K V),
      (∀ (x : conjClass G σ) (w : W), x.1 ∈ R → θ (InducedYDModule.single ρ x w) = 0) →
      braidedSkewDeriv θ z₁ = 0 := by
    intro θ hθ
    rw [braidedSkewDeriv_apply, hleftDiff_z₁, map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
    intro k _
    rw [map_smul, evalDual_tmul,
      hvanish_R θ hθ (conjAct (t * g ^ k.1) r) _
        (by rw [conjAct_mul_left]; exact hR_t _ (hR_gpow k.1 r hrR))
        (ydAct_mem_weightSpace (t * g ^ k.1) r hxr_wt), zero_smul, smul_zero]
  have hD₀_z₀ : braidedSkewDeriv ψ₀ (braidedSkewDeriv φ₀ z₀) =
      algebraMap K (TensorAlgebra K V) c := by
    rw [braidedSkewDeriv_apply φ₀, hleftDiff_z₀]
    simp only [ιV, map_smul, map_sum, evalDual_tmul, hφ₀_gpow, hφ₀_xr, mul_one,
      braidedSkewDeriv_ι, smul_smul, hψ₀_gpow, hψ₀_xs, Algebra.algebraMap_eq_smul_one]
    rw [← Finset.sum_smul, smul_smul]
    congr 1
    have hterm : ∀ k : Fin L, ζ⁻¹ ^ k.1 * α₁ ^ k.1 * α₂ ^ k.1 = 1 := fun k ↦ by
      rw [mul_assoc, ← mul_pow, hα₁₂, ← mul_pow, inv_mul_cancel₀ hζ_ne, one_pow]
    calc C₀ * ∑ k : Fin L, ζ⁻¹ ^ k.1 * α₁ ^ k.1 * α₂ ^ k.1
        = C₀ * ∑ _k : Fin L, (1 : K) := by
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = c := by simp [c, mul_comm]
  have hD₁_z₁ : braidedSkewDeriv ψ₁ (braidedSkewDeriv φ₁ z₁) =
      algebraMap K (TensorAlgebra K V) c := by
    have hφ₁_simp : ∀ k : Fin L,
        φ₁ (MonoidAlgebra.single (t * g ^ k.1) (1 : K) • x_r) = α₁ ^ k.1 := fun k ↦ by
      simp only [φ₁, LinearMap.comp_apply, LinearEquiv.coe_coe, ydActEquiv_apply, hmul_smul,
        inv_mul_cancel_left, hφ₀_gpow, hφ₀_xr, mul_one]
    have hψ₁_simp : ∀ k : Fin L,
        ψ₁ (MonoidAlgebra.single (t * g ^ k.1) (1 : K) • x_s) = α₂ ^ k.1 := fun k ↦ by
      simp only [ψ₁, LinearMap.comp_apply, LinearEquiv.coe_coe, ydActEquiv_apply, hmul_smul,
        inv_mul_cancel_left, hψ₀_gpow, hψ₀_xs, mul_one]
    rw [braidedSkewDeriv_apply φ₁, hleftDiff_z₁]
    simp only [ιV, map_smul, map_sum, evalDual_tmul, hφ₁_simp, braidedSkewDeriv_ι, smul_smul,
      hψ₁_simp, Algebra.algebraMap_eq_smul_one]
    rw [← Finset.sum_smul, smul_smul]
    congr 1
    have hterm : ∀ k : Fin L, ζ⁻¹ ^ k.1 * α₁ ^ k.1 * α₂ ^ k.1 = 1 := fun k ↦ by
      rw [mul_assoc, ← mul_pow, hα₁₂, ← mul_pow, inv_mul_cancel₀ hζ_ne, one_pow]
    calc C₀ * ∑ k : Fin L, ζ⁻¹ ^ k.1 * α₁ ^ k.1 * α₂ ^ k.1
        = C₀ * ∑ _k : Fin L, (1 : K) := by
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = c := by simp [c, mul_comm]
  have hφ₀_gL : ∀ v, φ₀ (MonoidAlgebra.single (g ^ L) (1 : K) • v) = γ₁ * φ₀ v := fun v ↦ by
    rw [hφ₀_gpow, hα₁L]
  have hψ₀_gL : ∀ v, ψ₀ (MonoidAlgebra.single (g ^ L) (1 : K) • v) = γ₂ * ψ₀ v := fun v ↦ by
    rw [hψ₀_gpow, hα₂L]
  have hD₀_z₁ : braidedSkewDeriv ψ₀ (braidedSkewDeriv φ₀ z₁) = 0 := by
    rw [braidedSkewDeriv_apply φ₀, hleftDiff_z₁]
    simp only [ιV, map_smul, map_sum, evalDual_tmul, braidedSkewDeriv_ι, smul_smul,
      Algebra.algebraMap_eq_smul_one]
    rw [← Finset.sum_smul, smul_smul]
    have hterm : ∀ k : Fin L,
        ζ⁻¹ ^ k.1 * φ₀ (MonoidAlgebra.single (t * g ^ k.1) (1 : K) • x_r) *
          ψ₀ (MonoidAlgebra.single (t * g ^ k.1) (1 : K) • x_s) =
        (φ₀ (MonoidAlgebra.single t (1 : K) • x_r) * ψ₀ (MonoidAlgebra.single t (1 : K) • x_s)) *
          (ζ⁻¹ ^ 2) ^ k.1 := fun k ↦ by
      rw [ht_gpow k.1, ← hmul_smul, hφ₀_ginvpow, ← hmul_smul, hψ₀_ginvpow]
      have hαinv : α₁⁻¹ ^ k.1 * α₂⁻¹ ^ k.1 = ζ⁻¹ ^ k.1 := by
        rw [← mul_pow, ← mul_inv_rev, mul_comm α₂ α₁, hα₁₂]
      calc ζ⁻¹ ^ k.1 * (α₁⁻¹ ^ k.1 * φ₀ (MonoidAlgebra.single t (1 : K) • x_r)) *
              (α₂⁻¹ ^ k.1 * ψ₀ (MonoidAlgebra.single t (1 : K) • x_s))
          = (φ₀ (MonoidAlgebra.single t (1 : K) • x_r) *
                ψ₀ (MonoidAlgebra.single t (1 : K) • x_s)) *
              (ζ⁻¹ ^ k.1 * (α₁⁻¹ ^ k.1 * α₂⁻¹ ^ k.1)) := by ring
        _ = (φ₀ (MonoidAlgebra.single t (1 : K) • x_r) *
                ψ₀ (MonoidAlgebra.single t (1 : K) • x_s)) *
              (ζ⁻¹ ^ 2) ^ k.1 := by rw [hαinv, ← mul_pow, ← sq]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [cross_pair_sum_eq_zero hγ₁_ne hγ₂_ne hζL hζ_sq_ne hgLxr hgLxs hφ₀_gL hψ₀_gL (ht_gpow L),
      zero_smul]
  have hD₁_z₀ : braidedSkewDeriv ψ₁ (braidedSkewDeriv φ₁ z₀) = 0 := by
    rw [braidedSkewDeriv_apply φ₁, hleftDiff_z₀]
    simp only [ιV, map_smul, map_sum, evalDual_tmul, braidedSkewDeriv_ι, smul_smul,
      Algebra.algebraMap_eq_smul_one]
    rw [← Finset.sum_smul, smul_smul]
    have hterm : ∀ k : Fin L,
        ζ⁻¹ ^ k.1 * φ₁ (MonoidAlgebra.single (g ^ k.1) (1 : K) • x_r) *
          ψ₁ (MonoidAlgebra.single (g ^ k.1) (1 : K) • x_s) =
        (φ₀ (MonoidAlgebra.single t⁻¹ (1 : K) • x_r) *
            ψ₀ (MonoidAlgebra.single t⁻¹ (1 : K) • x_s)) *
          (ζ⁻¹ ^ 2) ^ k.1 := fun k ↦ by
      have h1 : φ₁ (MonoidAlgebra.single (g ^ k.1) (1 : K) • x_r) =
          α₁⁻¹ ^ k.1 * φ₀ (MonoidAlgebra.single t⁻¹ (1 : K) • x_r) := by
        change φ₀ (MonoidAlgebra.single t⁻¹ (1 : K) •
            (MonoidAlgebra.single (g ^ k.1) (1 : K) • x_r)) = _
        rw [hmul_smul, htinv_gpow k.1, ← hmul_smul, hφ₀_ginvpow]
      have h2 : ψ₁ (MonoidAlgebra.single (g ^ k.1) (1 : K) • x_s) =
          α₂⁻¹ ^ k.1 * ψ₀ (MonoidAlgebra.single t⁻¹ (1 : K) • x_s) := by
        change ψ₀ (MonoidAlgebra.single t⁻¹ (1 : K) •
            (MonoidAlgebra.single (g ^ k.1) (1 : K) • x_s)) = _
        rw [hmul_smul, htinv_gpow k.1, ← hmul_smul, hψ₀_ginvpow]
      rw [h1, h2]
      have hαinv : α₁⁻¹ ^ k.1 * α₂⁻¹ ^ k.1 = ζ⁻¹ ^ k.1 := by
        rw [← mul_pow, ← mul_inv_rev, mul_comm α₂ α₁, hα₁₂]
      calc ζ⁻¹ ^ k.1 * (α₁⁻¹ ^ k.1 * φ₀ (MonoidAlgebra.single t⁻¹ (1 : K) • x_r)) *
              (α₂⁻¹ ^ k.1 * ψ₀ (MonoidAlgebra.single t⁻¹ (1 : K) • x_s))
          = (φ₀ (MonoidAlgebra.single t⁻¹ (1 : K) • x_r) *
                ψ₀ (MonoidAlgebra.single t⁻¹ (1 : K) • x_s)) *
              (ζ⁻¹ ^ k.1 * (α₁⁻¹ ^ k.1 * α₂⁻¹ ^ k.1)) := by ring
        _ = (φ₀ (MonoidAlgebra.single t⁻¹ (1 : K) • x_r) *
                ψ₀ (MonoidAlgebra.single t⁻¹ (1 : K) • x_s)) *
              (ζ⁻¹ ^ 2) ^ k.1 := by rw [hαinv, ← mul_pow, ← sq]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [cross_pair_sum_eq_zero hγ₁_ne hγ₂_ne hζL hζ_sq_ne hgLxr hgLxs hφ₀_gL hψ₀_gL (htinv_gpow L),
      zero_smul]
  -- Step 7: Invariant IsRLeft and left-product formulas via extracted helper
  let IsRLeft : TensorAlgebra K V → Prop := fun y ↦
    ∀ θ : Module.Dual K V,
      (∀ (x : conjClass G σ) (w : W), x.1 ∈ R → θ (InducedYDModule.single ρ x w) = 0) →
      braidedSkewDeriv θ y = 0
  have hIsRLeft_one : IsRLeft 1 := fun θ _ ↦ braidedSkewDeriv_one θ
  have hIsRLeft_zero : IsRLeft 0 := fun θ _ ↦ map_zero _
  have hIsRLeft_add : ∀ {a b}, IsRLeft a → IsRLeft b → IsRLeft (a + b) := fun ha hb θ hθ ↦ by
    rw [map_add, ha θ hθ, hb θ hθ, add_zero]
  have hIsRLeft_sub : ∀ {a b}, IsRLeft a → IsRLeft b → IsRLeft (a - b) := fun ha hb θ hθ ↦ by
    rw [map_sub, ha θ hθ, hb θ hθ, sub_self]
  have hIsRLeft_smul : ∀ (a : K) {b}, IsRLeft b → IsRLeft (a • b) := fun a _ hb θ hθ ↦ by
    rw [map_smul, hb θ hθ, smul_zero]
  have hIsRLeft_mul_z₀ : ∀ {y}, IsRLeft y → IsRLeft (z₀ * y) := fun hy θ hθ ↦ by
    rw [braidedSkewDeriv_mul_of_hasTensorWeight hz₀_wt, hderiv_z₀_Rvanish θ hθ, zero_mul, zero_add]
    rw [hy _ (fun x w hxR ↦ by
      change θ (MonoidAlgebra.single g (1 : K) • InducedYDModule.single ρ x w) = 0
      rw [InducedYDModule.single_one_smul_single]
      exact hθ _ _ (hR_g x.1 hxR)), mul_zero]
  have hIsRLeft_mul_z₁ : ∀ {y}, IsRLeft y → IsRLeft (z₁ * y) := fun hy θ hθ ↦ by
    rw [braidedSkewDeriv_mul_of_hasTensorWeight hz₁_wt, hderiv_z₁_Rvanish θ hθ, zero_mul, zero_add]
    rw [hy _ (fun x w hxR ↦ by
      change θ (MonoidAlgebra.single g⁻¹ (1 : K) • InducedYDModule.single ρ x w) = 0
      rw [InducedYDModule.single_one_smul_single]
      exact hθ _ _ (hR_ginv x.1 hxR)), mul_zero]
  have hR_actS : ∀ h ∈ S, ∀ x ∈ R, conjAct h x ∈ R := fun h hhS x hxR ↦ hR_act h (Or.inr hhS) x hxR
  have hαinv_prod : α₁⁻¹ * α₂⁻¹ = ζ⁻¹ := by rw [← mul_inv_rev, mul_comm α₂ α₁, hα₁₂]
  have hD₀_z₀_mul : ∀ {y}, IsRLeft y →
      braidedSkewDeriv ψ₀ (braidedSkewDeriv φ₀ (z₀ * y)) =
        c • y + ζ • (z₀ * braidedSkewDeriv ψ₀ (braidedSkewDeriv φ₀ y)) := fun hy ↦ by
    rw [braidedSkewDeriv_comp_mul_of_leftDiff_sum hR_actS hz₀_wt
      (fun k ↦ hS_gpow k.1 s hsS) (fun k ↦ ydAct_mem_weightSpace (g ^ k.1) s hxs_wt) hleftDiff_z₀
      hψ₀_R (hderiv_z₀_Rvanish ψ₀ hψ₀_R) hφ₀_g hψ₀_g hy,
      hD₀_z₀, hα₁₂, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hD₀_z₁_mul : ∀ {y}, IsRLeft y →
      braidedSkewDeriv ψ₀ (braidedSkewDeriv φ₀ (z₁ * y)) =
        ζ⁻¹ • (z₁ * braidedSkewDeriv ψ₀ (braidedSkewDeriv φ₀ y)) := fun hy ↦ by
    rw [braidedSkewDeriv_comp_mul_of_leftDiff_sum hR_actS hz₁_wt
      (fun k ↦ by rw [conjAct_mul_left]; exact hS_t _ (hS_gpow k.1 s hsS))
      (fun k ↦ ydAct_mem_weightSpace (t * g ^ k.1) s hxs_wt) hleftDiff_z₁
      hψ₀_R (hderiv_z₁_Rvanish ψ₀ hψ₀_R) hφ₀_ginv hψ₀_ginv hy,
      hD₀_z₁, hαinv_prod, zero_mul, zero_add]
  have hD₁_z₀_mul : ∀ {y}, IsRLeft y →
      braidedSkewDeriv ψ₁ (braidedSkewDeriv φ₁ (z₀ * y)) =
        ζ⁻¹ • (z₀ * braidedSkewDeriv ψ₁ (braidedSkewDeriv φ₁ y)) := fun hy ↦ by
    rw [braidedSkewDeriv_comp_mul_of_leftDiff_sum hR_actS hz₀_wt
      (fun k ↦ hS_gpow k.1 s hsS) (fun k ↦ ydAct_mem_weightSpace (g ^ k.1) s hxs_wt) hleftDiff_z₀
      hψ₁_R (hderiv_z₀_Rvanish ψ₁ hψ₁_R) hφ₁_g hψ₁_g hy,
      hD₁_z₀, hαinv_prod, zero_mul, zero_add]
  have hD₁_z₁_mul : ∀ {y}, IsRLeft y →
      braidedSkewDeriv ψ₁ (braidedSkewDeriv φ₁ (z₁ * y)) =
        c • y + ζ • (z₁ * braidedSkewDeriv ψ₁ (braidedSkewDeriv φ₁ y)) := fun hy ↦ by
    rw [braidedSkewDeriv_comp_mul_of_leftDiff_sum hR_actS hz₁_wt
      (fun k ↦ by rw [conjAct_mul_left]; exact hS_t _ (hS_gpow k.1 s hsS))
      (fun k ↦ ydAct_mem_weightSpace (t * g ^ k.1) s hxs_wt) hleftDiff_z₁
      hψ₁_R (hderiv_z₁_Rvanish ψ₁ hψ₁_R) hφ₁_ginv hψ₁_ginv hy,
      hD₁_z₁, hα₁₂, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hε_u : ∀ a : G, TensorAlgebra.algebraMapInv (TAct a u) = 0 := fun a ↦ by
    simp [u, TAct, ιV, TensorAlgebra.algebraMapInv]
  have hε_z₀ : TensorAlgebra.algebraMapInv z₀ = 0 := by
    simp [z₀, map_sum, map_smul, hε_u]
  have hε_z₁ : TensorAlgebra.algebraMapInv z₁ = 0 := by
    rw [show z₁ = TAct t z₀ from rfl, TensorAlgebra.algebraMapInv_map, hε_z₀]
  exact not_finite_of_two_degree2_skew_pair hε_z₀ hε_z₁ hc_ne hζ_ne hζ_sq_ne
    hIsRLeft_one hIsRLeft_zero hIsRLeft_add hIsRLeft_sub hIsRLeft_smul
    hIsRLeft_mul_z₀ hIsRLeft_mul_z₁ hD₀_z₀_mul hD₀_z₁_mul hD₁_z₀_mul hD₁_z₁_mul

end InvertibleTypeD

end NicholsAlgebra
