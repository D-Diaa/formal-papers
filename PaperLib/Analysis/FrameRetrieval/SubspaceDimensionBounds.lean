module

public import PaperLib.Analysis.FrameRetrieval.SubspacePhaseRetrieval

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dimension Bounds for Real Subspace Phase Retrieval

General sum-of-dimensions and low-dimensional lower bounds for families of subspaces performing
real subspace phase retrieval in finite-dimensional real inner product spaces.

## Main declarations

- `InnerProductSpace.DoesSubspacePhaseRetrieval.two_mul_finrank_le_sum_finrank`: sum-of-dimensions
  lower bound `2 * finrank ℝ H ≤ (∑ i, finrank ℝ (W i)) + 1`.
- `InnerProductSpace.DoesSubspacePhaseRetrieval.two_mul_finrank_le_card_add_one_of_finrank_eq_one`:
  cardinality lower bound for 1-dimensional subspaces.
- `InnerProductSpace.DoesSubspacePhaseRetrieval.two_mul_finrank_le_mul_card_add_one`: cardinality
  lower bound when all subspaces have dimension at most `r`.
- `InnerProductSpace.DoesSubspacePhaseRetrieval.one_le_card_of_finrank_pos`: at least one
  subspace is required when `finrank ℝ H > 0`.
- `InnerProductSpace.DoesSubspacePhaseRetrieval.three_le_card_of_finrank_eq_two`: sharp lower
  bound of `3` proper nonzero subspaces in dimension `2`.
- `InnerProductSpace.DoesSubspacePhaseRetrieval.five_le_card_of_finrank_eq_three`: sharp lower
  bound of `5` proper nonzero subspaces in dimension `3`.
-/

public section

open scoped InnerProductSpace

namespace InnerProductSpace

/-! ### Sum-of-dimensions and low-dimensional lower bounds -/

section RealSubspaceBounds

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- If a finite family `W : I → Submodule ℝ H` does subspace phase retrieval over `ℝ`, then
`2 * finrank ℝ H ≤ (∑ i, finrank ℝ (W i)) + 1`. -/
theorem DoesSubspacePhaseRetrieval.two_mul_finrank_le_sum_finrank [Fintype I]
    {W : I → Submodule ℝ H} (hW : DoesSubspacePhaseRetrieval ℝ W) :
    2 * Module.finrank ℝ H ≤ (∑ i : I, Module.finrank ℝ (W i)) + 1 := by
  let u : ∀ i, OrthonormalBasis (Fin (Module.finrank ℝ (W i))) ℝ (W i) :=
    fun i ↦ stdOrthonormalBasis ℝ (W i)
  have hsr : DoesSignRetrieval (Sigma.uncurry fun i j ↦ (u i j : H)) :=
    (doesSubspacePhaseRetrieval_iff_forall_orthonormalBasis W).mp hW u
  have hle := hsr.two_mul_finrank_le
  simpa [Fintype.card_sigma, Fintype.card_fin] using hle

/-- If a finite family of 1-dimensional subspaces does real subspace phase retrieval, then
`2 * finrank ℝ H ≤ Fintype.card I + 1`. -/
theorem DoesSubspacePhaseRetrieval.two_mul_finrank_le_card_add_one_of_finrank_eq_one [Fintype I]
    {W : I → Submodule ℝ H} (hW : DoesSubspacePhaseRetrieval ℝ W)
    (hone : ∀ i, Module.finrank ℝ (W i) = 1) :
    2 * Module.finrank ℝ H ≤ Fintype.card I + 1 := by
  have h := hW.two_mul_finrank_le_sum_finrank
  simp only [hone, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  exact h

/-- If every subspace in a finite phase-retrieving family has dimension at most `r`, then
`2 * finrank ℝ H ≤ r * Fintype.card I + 1`. -/
theorem DoesSubspacePhaseRetrieval.two_mul_finrank_le_mul_card_add_one [Fintype I]
    {W : I → Submodule ℝ H} (hW : DoesSubspacePhaseRetrieval ℝ W) {r : ℕ}
    (hr : ∀ i, Module.finrank ℝ (W i) ≤ r) :
    2 * Module.finrank ℝ H ≤ r * Fintype.card I + 1 := by
  have h := hW.two_mul_finrank_le_sum_finrank
  have hsum : ∑ i : I, Module.finrank ℝ (W i) ≤ r * Fintype.card I := by
    calc ∑ i : I, Module.finrank ℝ (W i) ≤ ∑ _ : I, r := Finset.sum_le_sum fun i _ ↦ hr i
      _ = r * Fintype.card I := by simp [mul_comm]
  omega

/-- No empty family can do subspace phase retrieval in a positive-dimensional real inner product
space. -/
theorem DoesSubspacePhaseRetrieval.one_le_card_of_finrank_pos [Fintype I]
    {W : I → Submodule ℝ H} (hW : DoesSubspacePhaseRetrieval ℝ W)
    (hpos : 0 < Module.finrank ℝ H) : 1 ≤ Fintype.card I := by
  by_contra hlt
  have h0 : Fintype.card I = 0 := by omega
  have : IsEmpty I := Fintype.card_eq_zero_iff.mp h0
  have hnontriv : Nontrivial H := Module.finrank_pos_iff.mp hpos
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hspan := (doesSubspacePhaseRetrieval_iff_span_starProjection W).mp hW x hx
  have hbot : Submodule.span ℝ (Set.range fun i : I ↦ (W i).starProjection x) = ⊥ := by
    simp [Set.range_eq_empty]
  rw [hbot] at hspan
  exact bot_ne_top hspan

/-- Any family of proper nonzero subspaces doing phase retrieval in a 2-dimensional real inner
product space has cardinality at least `3`. -/
theorem DoesSubspacePhaseRetrieval.three_le_card_of_finrank_eq_two [Fintype I]
    {W : I → Submodule ℝ H} (hW : DoesSubspacePhaseRetrieval ℝ W)
    (hdim : Module.finrank ℝ H = 2)
    (hprop : ∀ i, 0 < Module.finrank ℝ (W i) ∧ Module.finrank ℝ (W i) < 2) :
    3 ≤ Fintype.card I := by
  have hone : ∀ i, Module.finrank ℝ (W i) = 1 := fun i ↦ by
    have hi := hprop i; omega
  have h := hW.two_mul_finrank_le_card_add_one_of_finrank_eq_one hone
  omega

private lemma not_doesSubspacePhaseRetrieval_three_dim_le_three
    {H' I' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [FiniteDimensional ℝ H']
    [Fintype I'] (hdim : Module.finrank ℝ H' = 3) (hcard : Fintype.card I' ≤ 3)
    (W : I' → Submodule ℝ H') (hprop : ∀ i, 0 < Module.finrank ℝ (W i) ∧ Module.finrank ℝ (W i) < 3)
    (hW : DoesSubspacePhaseRetrieval ℝ W) : False := by
  classical
  have hsum := hW.two_mul_finrank_le_sum_finrank
  rw [hdim] at hsum
  have hge5 : 5 ≤ ∑ i : I', Module.finrank ℝ (W i) := by omega
  have hcard3 : Fintype.card I' = 3 := by
    have : ∑ i : I', Module.finrank ℝ (W i) ≤ 2 * Fintype.card I' := by
      calc ∑ i : I', Module.finrank ℝ (W i) ≤ ∑ _ : I', 2 :=
            Finset.sum_le_sum fun i _ ↦ by have := (hprop i).2; omega
        _ = 2 * Fintype.card I' := by simp [mul_comm]
    omega
  have hcard_two : 2 ≤ (Finset.univ.filter fun i : I' ↦ Module.finrank ℝ (W i) = 2).card := by
    by_contra hlt
    have hle1 : (Finset.univ.filter fun i : I' ↦ Module.finrank ℝ (W i) = 2).card ≤ 1 := by omega
    have hsum_le : ∑ i : I', Module.finrank ℝ (W i) ≤ 4 := by
      calc ∑ i : I', Module.finrank ℝ (W i)
          = ∑ i : I', (1 + if Module.finrank ℝ (W i) = 2 then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have := hprop i; split_ifs <;> omega
        _ = Fintype.card I' +
              (Finset.univ.filter fun i : I' ↦ Module.finrank ℝ (W i) = 2).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
              Finset.sum_boole, Nat.cast_id]
        _ ≤ 4 := by omega
    omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hcard_two
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (W i₁) (W i₂)
  have hsup : Module.finrank ℝ ↥(W i₁ ⊔ W i₂) ≤ 3 := by
    have := Submodule.finrank_le (W i₁ ⊔ W i₂); omega
  have hinf_pos : 0 < Module.finrank ℝ ↥(W i₁ ⊓ W i₂) := by omega
  obtain ⟨x, hxmem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.nontrivial_iff_ne_bot.mp (Module.finrank_pos_iff.mp hinf_pos))
  have hx1 : (W i₁).starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hxmem.1
  have hx2 : (W i₂).starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hxmem.2
  have hother : ∃ i₃ : I', ∀ i : I', i = i₁ ∨ i = i₂ ∨ i = i₃ := by
    let S : Finset I' := {i₁, i₂}
    have hcard_sdiff : (Finset.univ \ S).card = 1 := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset I') S
      have hinter : Finset.univ ∩ S = S := Finset.univ_inter S
      have hS : S.card = 2 := Finset.card_pair hne
      rw [hinter, hS, Finset.card_univ, hcard3] at this; omega
    obtain ⟨i₃, hi₃⟩ := Finset.card_eq_one.mp hcard_sdiff
    refine ⟨i₃, fun i ↦ ?_⟩
    by_cases hmem : i ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem; tauto
    · have : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hmem⟩
      rw [hi₃, Finset.mem_singleton] at this; exact Or.inr (Or.inr this)
  obtain ⟨i₃, hall⟩ := hother
  have hle_span : Submodule.span ℝ (Set.range fun i : I' ↦ (W i).starProjection x) ≤
      Submodule.span ℝ ({x, (W i₃).starProjection x} : Set H') := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    dsimp only
    rcases hall i with rfl | rfl | rfl
    · rw [hx1]; exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [hx2]; exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hspan_top := (doesSubspacePhaseRetrieval_iff_span_starProjection W).mp hW x hx0
  have hle_fin : 3 ≤ Module.finrank ℝ
      (Submodule.span ℝ ({x, (W i₃).starProjection x} : Set H')) := by
    calc 3 = Module.finrank ℝ (⊤ : Submodule ℝ H') := by rw [finrank_top, hdim]
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : I' ↦ (W i).starProjection x)) := by
          rw [hspan_top]
      _ ≤ _ := Submodule.finrank_mono hle_span
  have hcard_le : Module.finrank ℝ
      (Submodule.span ℝ ({x, (W i₃).starProjection x} : Set H')) ≤ 2 := by
    have h := finrank_range_le_card (R := ℝ) (ι := Fin 2) ![x, (W i₃).starProjection x]
    dsimp only [Set.finrank] at h
    have hr : Set.range ![x, (W i₃).starProjection x] = {x, (W i₃).starProjection x} := by
      ext v; simp [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
    rw [hr, Fintype.card_fin] at h; exact h
  omega

private lemma not_doesSubspacePhaseRetrieval_three_dim_four_with_line
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [FiniteDimensional ℝ H']
    (hdim : Module.finrank ℝ H' = 3) (W : Fin 4 → Submodule ℝ H')
    (hprop : ∀ i, 0 < Module.finrank ℝ (W i) ∧ Module.finrank ℝ (W i) < 3)
    (hline : ∃ i₀ : Fin 4, Module.finrank ℝ (W i₀) = 1)
    (hW : DoesSubspacePhaseRetrieval ℝ W) : False := by
  classical
  obtain ⟨i₀, hi₀⟩ := hline
  let e : Fin 4 ≃ Fin 4 := Equiv.swap i₀ 3
  let W' : Fin 4 → Submodule ℝ H' := W ∘ e
  have hW' : DoesSubspacePhaseRetrieval ℝ W' := by
    rw [doesSubspacePhaseRetrieval_real_iff]
    intro x y hxy
    exact (doesSubspacePhaseRetrieval_real_iff W).mp hW x y fun i ↦ by
      simpa [W', e] using hxy (e.symm i)
  have h3 : Module.finrank ℝ (W' 3) = 1 := by
    change Module.finrank ℝ (W (e 3)) = 1
    rw [show e 3 = i₀ from Equiv.swap_apply_right i₀ 3]; exact hi₀
  have hprop' : ∀ i, 0 < Module.finrank ℝ (W' i) ∧ Module.finrank ℝ (W' i) < 3 := fun i ↦
    hprop (e i)
  by_cases htwo : ∃ i₁ : Fin 3, Module.finrank ℝ (W' i₁.castSucc) = 1
  · obtain ⟨i₁, hi₁⟩ := htwo
    have hsup_le : Module.finrank ℝ ↥(W' i₁.castSucc ⊔ W' 3) ≤ 2 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (W' i₁.castSucc) (W' 3); omega
    have horth : 0 < Module.finrank ℝ ↥(W' i₁.castSucc ⊔ W' 3)ᗮ := by
      have := Submodule.finrank_add_finrank_orthogonal (W' i₁.castSucc ⊔ W' 3); omega
    obtain ⟨x, hxmem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.nontrivial_iff_ne_bot.mp (Module.finrank_pos_iff.mp horth))
    have hpx1 : (W' i₁.castSucc).starProjection x = 0 := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (Submodule.zero_mem _) fun w hw ↦ ?_
      rw [sub_zero, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hxmem w (Submodule.mem_sup_left hw)
    have hpx3 : (W' 3).starProjection x = 0 := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (Submodule.zero_mem _) fun w hw ↦ ?_
      rw [sub_zero, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hxmem w (Submodule.mem_sup_right hw)
    have hle_span : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (W' i).starProjection x) ≤
        Submodule.span ℝ (Set.range fun j : {j : Fin 3 // j ≠ i₁} ↦
          (W' j.1.castSucc).starProjection x) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      dsimp only
      rcases Fin.lt_or_eq_of_le (Fin.le_last i) with hi | rfl
      · let j : Fin 3 := ⟨i, hi⟩
        by_cases hji : j = i₁
        · have hij : i = i₁.castSucc := by ext; simp [← hji, j]
          rw [hij, hpx1]; exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨⟨j, hji⟩, rfl⟩
      · change (W' 3).starProjection x ∈ _; rw [hpx3]; exact Submodule.zero_mem _
    have htop := (doesSubspacePhaseRetrieval_iff_span_starProjection W').mp hW' x hx0
    have h3le : 3 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : {j : Fin 3 // j ≠ i₁} ↦
        (W' j.1.castSucc).starProjection x)) := by
      calc 3 = Module.finrank ℝ (⊤ : Submodule ℝ H') := by rw [finrank_top, hdim]
        _ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin 4 ↦
              (W' i).starProjection x)) := by rw [htop]
        _ ≤ _ := Submodule.finrank_mono hle_span
    have hle2 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : {j : Fin 3 // j ≠ i₁} ↦
        (W' j.1.castSucc).starProjection x)) ≤ 2 := by
      have h := finrank_range_le_card (R := ℝ) (ι := {j : Fin 3 // j ≠ i₁})
        (fun j ↦ (W' j.1.castSucc).starProjection x)
      dsimp only [Set.finrank] at h
      have hcard2 : Fintype.card {j : Fin 3 // j ≠ i₁} = 2 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]; norm_num
      omega
    omega
  · have horth_dim : Module.finrank ℝ (W' 3)ᗮ = 2 := by
      have := Submodule.finrank_add_finrank_orthogonal (W' 3); omega
    let b3 := stdOrthonormalBasis ℝ (W' 3)ᗮ
    let e0 : H' := (b3 ⟨0, by rw [horth_dim]; decide⟩ : H')
    let e1 : H' := (b3 ⟨1, by rw [horth_dim]; decide⟩ : H')
    have he0_mem : e0 ∈ (W' 3)ᗮ := (b3 ⟨0, by rw [horth_dim]; decide⟩).2
    have he1_mem : e1 ∈ (W' 3)ᗮ := (b3 ⟨1, by rw [horth_dim]; decide⟩).2
    have he0_norm : ‖e0‖ = 1 := by
      change ‖(b3 ⟨0, _⟩ : H')‖ = 1; rw [Submodule.norm_coe]; exact b3.orthonormal.1 _
    have he1_norm : ‖e1‖ = 1 := by
      change ‖(b3 ⟨1, _⟩ : H')‖ = 1; rw [Submodule.norm_coe]; exact b3.orthonormal.1 _
    have he01 : ⟪e0, e1⟫_ℝ = 0 := by
      change ⟪b3 ⟨0, _⟩, b3 ⟨1, _⟩⟫_ℝ = 0
      exact b3.orthonormal.2 (by simp [Fin.ext_iff])
    let B : OrthonormalBasis (Fin 3) ℝ H' := (stdOrthonormalBasis ℝ H').reindex (finCongr hdim)
    let γ : ℝ → H' := fun θ ↦ Real.cos θ • e0 + Real.sin θ • e1
    let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun θ ↦
      Matrix.of fun r c ↦ ⟪B r, (W' c.castSucc).starProjection (γ θ)⟫_ℝ
    let detFn : ℝ → ℝ := fun θ ↦ (M θ).det
    have hdet_cont : Continuous detFn := by
      refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
      change Continuous fun θ ↦
        ⟪B r, (W' c.castSucc).starProjection (Real.cos θ • e0 + Real.sin θ • e1)⟫_ℝ
      fun_prop
    have hγ_neg : γ Real.pi = -γ 0 := by
      simp [γ, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
    have hdet_neg : detFn Real.pi = -detFn 0 := by
      have hM : M Real.pi = -M 0 := by
        ext r c
        simp only [M, Matrix.of_apply, Matrix.neg_apply, hγ_neg, map_neg, inner_neg_right]
      change (M Real.pi).det = -(M 0).det
      rw [hM, Matrix.det_neg, Fintype.card_fin]; norm_num
    have hroot : ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, detFn θ = 0 := by
      rcases le_total (detFn 0) 0 with h0 | h0
      · exact intermediate_value_Icc Real.pi_pos.le hdet_cont.continuousOn ⟨h0, by linarith⟩
      · exact intermediate_value_Icc' Real.pi_pos.le hdet_cont.continuousOn ⟨by linarith, h0⟩
    obtain ⟨θ, _, hθ⟩ := hroot
    have hγ_ne : γ θ ≠ 0 := by
      intro h0
      have hsq : ‖γ θ‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
      have hval : ‖γ θ‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, he0_norm, he1_norm, mul_one, mul_one,
          inner_smul_left, inner_smul_right, he01]
        simp [Real.cos_sq_add_sin_sq]
      linarith
    have hW3_zero : (W' 3).starProjection (γ θ) = 0 := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (Submodule.zero_mem _) fun w hw ↦ ?_
      rw [sub_zero, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp
        (Submodule.add_mem _ (Submodule.smul_mem _ _ he0_mem)
          (Submodule.smul_mem _ _ he1_mem)) w hw
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hθ
    let y : H' := ∑ c : Fin 3, v c • (W' c.castSucc).starProjection (γ θ)
    have hy0 : ∀ r : Fin 3, ⟪B r, y⟫_ℝ = 0 := fun r ↦ by
      simp only [y, inner_sum, inner_smul_right]
      simpa [Matrix.mulVec, dotProduct, M, mul_comm] using congrFun hv_mul r
    have hy_eq : y = 0 := by rw [← B.sum_repr' y]; simp [hy0]
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hv_ne
    have hdep : (W' c₀.castSucc).starProjection (γ θ) ∈
        Submodule.span ℝ (Set.range fun c : {c : Fin 3 // c ≠ c₀} ↦
          (W' c.1.castSucc).starProjection (γ θ)) := by
      have hsub_eq : (W' c₀.castSucc).starProjection (γ θ) =
          ∑ c ∈ Finset.univ.erase c₀,
            (-(v c / v c₀)) • (W' c.castSucc).starProjection (γ θ) := by
        have hsum0 : v c₀ • (W' c₀.castSucc).starProjection (γ θ) +
            ∑ c ∈ Finset.univ.erase c₀, v c • (W' c.castSucc).starProjection (γ θ) = 0 := by
          dsimp only [y] at hy_eq
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)] at hy_eq; exact hy_eq
        have h1 : (W' c₀.castSucc).starProjection (γ θ) =
            -(v c₀)⁻¹ • ∑ c ∈ Finset.univ.erase c₀, v c • (W' c.castSucc).starProjection (γ θ) := by
          rw [← inv_smul_smul₀ hc₀ ((W' c₀.castSucc).starProjection (γ θ)),
            eq_neg_of_add_eq_zero_left hsum0, smul_neg, neg_smul]
        rw [h1, neg_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [smul_smul, div_eq_inv_mul, ← neg_smul]
      rw [hsub_eq]
      exact Submodule.sum_mem _ fun c hc ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨c, (Finset.mem_erase.mp hc).1⟩, rfl⟩)
    have hle_span : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (W' i).starProjection (γ θ)) ≤
        Submodule.span ℝ (Set.range fun c : {c : Fin 3 // c ≠ c₀} ↦
          (W' c.1.castSucc).starProjection (γ θ)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      dsimp only
      rcases Fin.lt_or_eq_of_le (Fin.le_last i) with hi | rfl
      · let c : Fin 3 := ⟨i, hi⟩
        by_cases hcc : c = c₀
        · subst hcc; exact hdep
        · exact Submodule.subset_span ⟨⟨c, hcc⟩, rfl⟩
      · change (W' 3).starProjection (γ θ) ∈ _; rw [hW3_zero]; exact Submodule.zero_mem _
    have htop := (doesSubspacePhaseRetrieval_iff_span_starProjection W').mp hW' (γ θ) hγ_ne
    have h3le : 3 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun c : {c : Fin 3 // c ≠ c₀} ↦
        (W' c.1.castSucc).starProjection (γ θ))) := by
      calc 3 = Module.finrank ℝ (⊤ : Submodule ℝ H') := by rw [finrank_top, hdim]
        _ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin 4 ↦
              (W' i).starProjection (γ θ))) := by rw [htop]
        _ ≤ _ := Submodule.finrank_mono hle_span
    have hcard_le : Module.finrank ℝ (Submodule.span ℝ (Set.range fun c : {c : Fin 3 // c ≠ c₀} ↦
        (W' c.1.castSucc).starProjection (γ θ))) ≤ 2 := by
      have h := finrank_range_le_card (R := ℝ) (ι := {c : Fin 3 // c ≠ c₀})
        (fun c ↦ (W' c.1.castSucc).starProjection (γ θ))
      dsimp only [Set.finrank] at h
      have hcard2 : Fintype.card {c : Fin 3 // c ≠ c₀} = 2 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]; norm_num
      omega
    omega

private lemma cubic_line_exists_root {X0 Y0 d0 d1 d2 : ℝ} (hd0 : d0 ≠ 0) (hd1 : d1 ≠ 0)
    (hd2 : d2 ≠ 0) :
    ∃ t : ℝ, (X0 + t * d0) ^ 2 + (Y0 + t * d1) ^ 2 + (t * d2) ^ 2 -
      (X0 + t * d0) * (Y0 + t * d1) * (t * d2) - 4 = 0 := by
  let p : ℝ → ℝ := fun t ↦ (X0 + t * d0) ^ 2 + (Y0 + t * d1) ^ 2 + (t * d2) ^ 2 -
    (X0 + t * d0) * (Y0 + t * d1) * (t * d2) - 4
  have hcont : Continuous p := by unfold p; fun_prop
  let c3 : ℝ := -(d0 * d1 * d2)
  have hc3 : c3 ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hd0 hd1) hd2)
  let c2 : ℝ := d0 ^ 2 + d1 ^ 2 + d2 ^ 2 - X0 * d1 * d2 - Y0 * d0 * d2
  let c1 : ℝ := 2 * X0 * d0 + 2 * Y0 * d1 - X0 * Y0 * d2
  let c0 : ℝ := X0 ^ 2 + Y0 ^ 2 - 4
  have hp_eq : ∀ t : ℝ, p t = c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0 := fun t ↦ by
    simp only [p, c3, c2, c1, c0]; ring
  let M : ℝ := 1 + 2 * (|c2| + |c1| + |c0|) / |c3|
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hbound : ∀ t : ℝ, M ≤ |t| → |c2 * t ^ 2 + c1 * t + c0| ≤ |c3 * t ^ 3| / 2 := by
    intro t ht
    have ht1 : 1 ≤ |t| := le_trans hM ht
    have hc3pos : 0 < |c3| := abs_pos.mpr hc3
    have hM2 : 2 * (|c2| + |c1| + |c0|) ≤ |c3| * |t| := by
      have h1 : 2 * (|c2| + |c1| + |c0|) ≤ |c3| * M := by
        dsimp only [M]
        conv_rhs => rw [mul_add, mul_one, mul_div_cancel₀ _ hc3pos.ne']
        linarith [hc3pos]
      exact le_trans h1 (mul_le_mul_of_nonneg_left ht hc3pos.le)
    have hle : |c2 * t ^ 2 + c1 * t + c0| ≤ (|c2| + |c1| + |c0|) * |t| ^ 2 := by
      calc |c2 * t ^ 2 + c1 * t + c0|
          ≤ |c2 * t ^ 2 + c1 * t| + |c0| := abs_add_le _ _
        _ ≤ (|c2 * t ^ 2| + |c1 * t|) + |c0| := by gcongr; exact abs_add_le _ _
        _ = |c2| * |t| ^ 2 + |c1| * |t| + |c0| := by simp [abs_mul, abs_pow]
        _ ≤ (|c2| + |c1| + |c0|) * |t| ^ 2 := by
            have ht2 : |t| ≤ |t| ^ 2 := by nlinarith
            have h12 : 1 ≤ |t| ^ 2 := by nlinarith
            nlinarith [abs_nonneg c2, abs_nonneg c1, abs_nonneg c0]
    have hle2 : 2 * (|c2| + |c1| + |c0|) * |t| ^ 2 ≤ |c3 * t ^ 3| := by
      calc 2 * (|c2| + |c1| + |c0|) * |t| ^ 2
          ≤ (|c3| * |t|) * |t| ^ 2 := mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)
        _ = |c3| * |t| ^ 3 := by ring
        _ = |c3 * t ^ 3| := by rw [← abs_pow, ← abs_mul]
    linarith
  have hbM := hbound M (le_abs_self M)
  have hbnegM := hbound (-M) (by rw [abs_neg]; exact le_abs_self M)
  rcases lt_or_gt_of_ne hc3 with hc3neg | hc3pos
  · have h1 : p M ≤ 0 := by
      rw [hp_eq]
      have hmain : c3 * M ^ 3 < 0 := mul_neg_of_neg_of_pos hc3neg (pow_pos hMpos 3)
      rw [abs_of_neg hmain] at hbM; linarith [(abs_le.mp hbM).2]
    have h2 : 0 ≤ p (-M) := by
      rw [hp_eq]
      have hmain : 0 < c3 * (-M) ^ 3 := by
        rw [neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num]; nlinarith [pow_pos hMpos 3]
      rw [abs_of_pos hmain] at hbnegM; linarith [(abs_le.mp hbnegM).1]
    exact ⟨_, (intermediate_value_Icc' (by linarith : -M ≤
      M) hcont.continuousOn ⟨h1, h2⟩).choose_spec.2⟩
  · have h1 : p (-M) ≤ 0 := by
      rw [hp_eq]
      have hmain : c3 * (-M) ^ 3 < 0 := by
        rw [neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num]; nlinarith [pow_pos hMpos 3]
      rw [abs_of_neg hmain] at hbnegM; linarith [(abs_le.mp hbnegM).2]
    have h2 : 0 ≤ p M := by
      rw [hp_eq]
      have hmain : 0 < c3 * M ^ 3 := mul_pos hc3pos (pow_pos hMpos 3)
      rw [abs_of_pos hmain] at hbM; linarith [(abs_le.mp hbM).1]
    exact ⟨_, (intermediate_value_Icc (by linarith : -M ≤
      M) hcont.continuousOn ⟨h1, h2⟩).choose_spec.2⟩

private lemma hyperplane_normals_data
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [FiniteDimensional ℝ H']
    (hdim : Module.finrank ℝ H' = 3) (W : Fin 4 → Submodule ℝ H')
    (hhyp : ∀ i, Module.finrank ℝ (W i)ᗮ = 1) (hW : DoesSubspacePhaseRetrieval ℝ W) :
    ∃ a : Fin 4 → H',
      (∀ i x, (W i).starProjection x = x - ⟪a i, x⟫_ℝ • a i) ∧
      (∀ (f : Fin 3 → Fin 4), Function.Injective f → LinearIndependent ℝ (a ∘ f)) := by
  have hex_unit : ∀ i : Fin 4, ∃ a : H', ‖a‖ = 1 ∧ (W i)ᗮ = ℝ ∙ a := fun i ↦ by
    obtain ⟨v, hvmem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (W i)ᗮ) fun hbot ↦ by
      have := hhyp i; rw [hbot, finrank_bot] at this; exact one_ne_zero this.symm
    set a := ‖v‖⁻¹ • v
    have ha_norm : ‖a‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    refine ⟨a, ha_norm, (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.smul_mem _ _ hvmem)))
      (by rw [finrank_span_singleton (norm_ne_zero_iff.mp (by linarith)), hhyp i])).symm⟩
  choose a ha_norm ha_eq using hex_unit
  have hproj : ∀ i x, (W i).starProjection x = x - ⟪a i, x⟫_ℝ • a i := fun i x ↦ by
    have horth : (W i)ᗮ.starProjection x = ⟪a i, x⟫_ℝ • a i := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := (W i)ᗮ)
        (Submodule.smul_mem _ _ (by
          rw [ha_eq i]; exact Submodule.subset_span (Set.mem_singleton _))) fun w hw ↦ ?_
      rw [ha_eq i, Submodule.mem_span_singleton] at hw; rcases hw with ⟨c, rfl⟩
      rw [inner_smul_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, ha_norm i,
        real_inner_comm x (a i)]; simp
    have hadd := Submodule.starProjection_add_starProjection_orthogonal (K := W i) x
    rw [horth] at hadd; exact eq_sub_of_add_eq hadd
  refine ⟨a, hproj, fun f hf ↦ ?_⟩
  by_contra hdep
  have hspan_ne : Submodule.span ℝ (Set.range (a ∘ f)) ≠ ⊤ := fun htop ↦
    hdep (linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge (by rw [Fintype.card_fin,
      hdim]))
  obtain ⟨x, hxmem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hspan_ne ((Submodule.span ℝ (Set.range (a ∘ f))).orthogonal_eq_bot_iff.mp hbot))
  have horth : ∀ j : Fin 3, ⟪a (f j), x⟫_ℝ = 0 := fun j ↦
    (Submodule.mem_orthogonal _ x).mp hxmem (a (f j)) (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨i₃, hi₃⟩ : ∃ i₃ : Fin 4, ∀ j : Fin 3, f j ≠ i₃ := by
    by_contra hall; push Not at hall
    have hcard := Fintype.card_le_of_surjective f hall
    simp at hcard
  have hle_span : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (W i).starProjection x) ≤
      Submodule.span ℝ ({x, (W i₃).starProjection x} : Set H') := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    dsimp only
    by_cases hi : i = i₃
    · subst hi; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · have hex : ∃ j : Fin 3, f j = i := by
        have hsub : Finset.image f Finset.univ = Finset.univ.erase i₃ := by
          refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
            exact Finset.mem_erase.mpr ⟨hi₃ j, Finset.mem_univ _⟩
          · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have him : i ∈ Finset.image f Finset.univ := by
          rw [hsub]; exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp him; exact ⟨j, hj⟩
      obtain ⟨j, rfl⟩ := hex
      rw [hproj (f j) x, horth j, zero_smul, sub_zero]
      exact Submodule.subset_span (Set.mem_insert _ _)
  have htop := (doesSubspacePhaseRetrieval_iff_span_starProjection W).mp hW x hx0
  have h3le : 3 ≤ Module.finrank ℝ (Submodule.span ℝ ({x, (W i₃).starProjection x} : Set H')) := by
    calc 3 = Module.finrank ℝ (⊤ : Submodule ℝ H') := by rw [finrank_top, hdim]
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin 4 ↦
            (W i).starProjection x)) := by rw [htop]
      _ ≤ _ := Submodule.finrank_mono hle_span
  have hcard_le : Module.finrank ℝ (Submodule.span ℝ ({x, (W i₃).starProjection x} : Set H')) ≤
    2 := by
    have h := finrank_range_le_card (R := ℝ) (ι := Fin 2) ![x, (W i₃).starProjection x]
    dsimp only [Set.finrank] at h
    have hr : Set.range ![x, (W i₃).starProjection x] = {x, (W i₃).starProjection x} := by
      ext v; simp [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
    rw [hr, Fintype.card_fin] at h; exact h
  omega

private lemma hyperplane_dual_basis
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [FiniteDimensional ℝ H']
    (hdim : Module.finrank ℝ H' = 3) (a : Fin 4 → H')
    (hli3 : ∀ (f : Fin 3 → Fin 4), Function.Injective f → LinearIndependent ℝ (a ∘ f)) :
    ∃ (b : Fin 3 → H') (c : Fin 3 → ℝ),
      (∀ i j : Fin 3, ⟪a i.castSucc, b j⟫_ℝ = if i = j then 1 else 0) ∧
      (∀ v : H', v = ∑ j : Fin 3, ⟪a j.castSucc, v⟫_ℝ • b j) ∧
      a 3 = ∑ j : Fin 3, c j • a j.castSucc ∧
      (∀ j : Fin 3, c j ≠ 0) := by
  classical
  have hli012 : LinearIndependent ℝ (fun j : Fin 3 ↦ a j.castSucc) :=
    hli3 Fin.castSucc (Fin.castSucc_injective (n := 3))
  let L : H' →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v j ↦ ⟪a j.castSucc, v⟫_ℝ
      map_add' := fun u v ↦ funext fun j ↦ inner_add_right _ _ _
      map_smul' := fun r v ↦ funext fun j ↦ inner_smul_right _ _ _ }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have htop_span : Submodule.span ℝ (Set.range fun j : Fin 3 ↦ a j.castSucc) = ⊤ :=
      hli012.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hdim])
    have horth : v ∈ (Submodule.span ℝ (Set.range fun j : Fin 3 ↦ a j.castSucc))ᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ Submodule.span_induction
        (fun _ ⟨j, hj⟩ ↦ by rw [← hj]; exact congrFun hv j) (by simp)
        (fun _ _ _ _ ha hb ↦ by simp [inner_add_left, ha, hb])
        (fun c _ _ ha ↦ by simp [inner_smul_left, ha]) hw
    rw [htop_span] at horth
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (horth v Submodule.mem_top)
  have hL_bij : Function.Bijective L :=
    ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hdim, Module.finrank_fin_fun])).mp hL_inj⟩
  let eL := LinearEquiv.ofBijective L hL_bij
  let b : Fin 3 → H' := fun j ↦ eL.symm (Pi.single j (1 : ℝ))
  have hb_dual : ∀ i j : Fin 3, ⟪a i.castSucc, b j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦ by
    have h := congrFun (eL.apply_symm_apply (Pi.single j (1 : ℝ))) i
    rw [Pi.single_apply, eq_comm] at h
    exact h.symm
  have hv_expand : ∀ v : H', v = ∑ j : Fin 3, ⟪a j.castSucc, v⟫_ℝ • b j := fun v ↦ by
    apply hL_inj; ext i; simp [L, hb_dual]
  let c : Fin 3 → ℝ := fun j ↦ ⟪a 3, b j⟫_ℝ
  have ha3_eq : a 3 = ∑ j : Fin 3, c j • a j.castSucc := by
    have hdiff : ∀ k : Fin 3, ⟪a 3 - ∑ j : Fin 3, c j • a j.castSucc, b k⟫_ℝ = 0 := fun k ↦ by
      simp only [inner_sub_left, sum_inner, inner_smul_left, conj_trivial, c]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
        rw [hb_dual j k, ite_eq_right_iff.mpr fun h ↦ absurd h hjk, mul_zero])
        (fun h ↦ (h (Finset.mem_univ k)).elim)]
      rw [hb_dual k k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, sub_self]
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    conv_lhs => rhs; rw [hv_expand (a 3 - ∑ j : Fin 3, c j • a j.castSucc)]
    simp only [inner_sum, inner_smul_right, hdiff, mul_zero, Finset.sum_const_zero]
  have hc_ne : ∀ j : Fin 3, c j ≠ 0 := by
    intro j hj
    have hli' : LinearIndependent ℝ (a ∘ fun k : Fin 3 ↦ if k = j then 3 else k.castSucc) :=
      hli3 _ fun k₁ k₂ hk ↦ by
        by_cases h1 : k₁ = j <;> by_cases h2 : k₂ = j <;> simp only [h1, h2, ↓reduceIte] at hk
        · exact h1.trans h2.symm
        · exact absurd hk.symm (Fin.castSucc_lt_last k₂).ne
        · exact absurd hk (Fin.castSucc_lt_last k₁).ne
        · exact Fin.castSucc_injective (n := 3) hk
    have hsum : ∑ k : Fin 3, (if k = j then (-1 : ℝ) else c k) •
        a (if k = j then 3 else k.castSucc) = 0 := by
      have h0 := sub_eq_zero.mpr ha3_eq.symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have h1 : (if j = j then (-1 : ℝ) else c j) • a (if j = j then 3 else j.castSucc) = -a 3 := by
        simp
      have h2 : ∑ k ∈ Finset.univ.erase j, (if k = j then (-1 : ℝ) else c k) •
          a (if k = j then 3 else k.castSucc) =
          ∑ k ∈ Finset.univ.erase j, c k • a k.castSucc := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [hkj]
      rw [← Finset.add_sum_erase Finset.univ (fun k : Fin 3 ↦ c k • a k.castSucc)
        (Finset.mem_univ j), hj, zero_smul, zero_add] at h0
      rw [h1, h2]; abel_nf at h0 ⊢; exact h0
    have hcoeff := Fintype.linearIndependent_iff.mp hli' _ hsum j
    simp at hcoeff
  exact ⟨b, c, hb_dual, hv_expand, ha3_eq, hc_ne⟩

private lemma hyperplane_degenerate_fail
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {a : Fin 4 → H'} {b : Fin 3 → H'} {c : Fin 3 → ℝ} {B : Fin 3 → Fin 3 → ℝ}
    (hB : ∀ i j, B i j = ⟪b i, b j⟫_ℝ) (hB_symm : ∀ i j, B i j = B j i)
    (hb_dual : ∀ i j : Fin 3, ⟪a i.castSucc, b j⟫_ℝ = if i = j then 1 else 0)
    (ha3_eq : a 3 = ∑ j : Fin 3, c j • a j.castSucc)
    (hfail_pair : ∀ x y : H', x ≠ 0 → y ≠ 0 →
      (∀ i : Fin 4, ⟪x, y⟫_ℝ - ⟪a i, x⟫_ℝ * ⟪a i, y⟫_ℝ = 0) → False)
    {k i₁ i₂ : Fin 3} (hki₁ : k ≠ i₁) (hki₂ : k ≠ i₂) (hi₁₂ : i₁ ≠ i₂)
    (hci₁ : c i₁ ≠ 0) (hci₂ : c i₂ ≠ 0)
    (hdeg : c i₂ * B i₁ k = c i₁ * B i₂ k) : False := by
  let x : H' := b k
  let y : H' := (c i₁)⁻¹ • b i₁ - (c i₂)⁻¹ • b i₂
  refine hfail_pair x y ?_ ?_ fun i ↦ ?_
  · intro h0; have := hb_dual k k; change ⟪a k.castSucc, x⟫_ℝ = _ at this
    rw [h0, inner_zero_right] at this; norm_num at this
  · intro h0
    have h := congrArg (⟪a i₁.castSucc, ·⟫_ℝ) h0
    rw [inner_zero_right] at h
    simp only [y, inner_sub_right, inner_smul_right, hb_dual,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' hi₁₂] at h
    norm_num at h
    exact absurd h hci₁
  · have hxy : ⟪x, y⟫_ℝ = 0 := by
      simp only [x, y, inner_sub_right, inner_smul_right]
      rw [← hB k i₁, ← hB k i₂, hB_symm k i₁, hB_symm k i₂]
      field_simp [hci₁, hci₂]; linarith
    rw [hxy, zero_sub, neg_eq_zero]
    rcases Fin.lt_or_eq_of_le (Fin.le_last i) with hi | rfl
    · let m : Fin 3 := ⟨i, hi⟩
      change ⟪a m.castSucc, x⟫_ℝ * ⟪a m.castSucc, y⟫_ℝ = 0
      by_cases hmk : m = k
      · subst hmk
        rw [inner_sub_right, inner_smul_right, inner_smul_right, hb_dual m i₁, hb_dual m i₂]
        simp [hki₁, hki₂]
      · rw [show x = b k from rfl, hb_dual m k]; simp [hmk]
    · have hv : ∀ j : Fin 3, ⟪a 3, b j⟫_ℝ = c j := fun j ↦ by
        simp only [ha3_eq, sum_inner, inner_smul_left, conj_trivial, hb_dual]
        rw [Finset.sum_eq_single j (fun m _ hmj ↦ by
          rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hmj, mul_zero])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]
        simp
      have ha3y : ⟪a 3, y⟫_ℝ = 0 := by
        simp only [y, inner_sub_right, inner_smul_right, hv]
        field_simp [hci₁, hci₂]; ring
      change ⟪a 3, x⟫_ℝ * ⟪a 3, y⟫_ℝ = 0
      rw [ha3y, mul_zero]

private lemma cubic_line_system_exists (B : Fin 3 → Fin 3 → ℝ) (hB_symm : ∀ i j, B i j = B j i)
    (c : Fin 3 → ℝ) (hc0 : c 0 ≠ 0) (hc1 : c 1 ≠ 0) (hc2 : c 2 ≠ 0)
    (hdeg0 : c 1 * B 0 2 ≠ c 0 * B 1 2)
    (hdeg1 : c 2 * B 0 1 ≠ c 0 * B 2 1)
    (hdeg2 : c 2 * B 1 0 ≠ c 1 * B 2 0) :
    ∃ X Y Z : ℝ,
      (X ^ 2 - 4) * (Y ^ 2 - 4) = (2 * Z - X * Y) ^ 2 ∧
      (B 0 0 + B 1 1 + B 2 2 - 1) + B 0 2 * X + B 1 2 * Y + B 0 1 * Z = 0 ∧
      (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 - 1) + (c 0 * c 2) * X + (c 1 * c 2) * Y + (c 0 * c 1) * Z =
        0 := by
  let d0 : ℝ := c 1 * (c 0 * B 1 2 - c 2 * B 0 1)
  let d1 : ℝ := c 0 * (c 2 * B 0 1 - c 1 * B 0 2)
  let d2 : ℝ := c 2 * (c 1 * B 0 2 - c 0 * B 1 2)
  have hd0 : d0 ≠ 0 := mul_ne_zero hc1 (sub_ne_zero.mpr fun h ↦ hdeg1 (by
    rw [hB_symm 2 1]; exact h.symm))
  have hd1 : d1 ≠ 0 := mul_ne_zero hc0 (sub_ne_zero.mpr fun h ↦ hdeg2 (by
    rw [hB_symm 1 0, hB_symm 2 0]; exact h))
  have hd2 : d2 ≠ 0 := mul_ne_zero hc2 (sub_ne_zero.mpr hdeg0)
  let detXY : ℝ := B 0 2 * (c 1 * c 2) - B 1 2 * (c 0 * c 2)
  have hdetXY : detXY = d2 := by simp only [detXY, d2]; ring
  have hdetXY_ne : detXY ≠ 0 := by rw [hdetXY]; exact hd2
  have hden : B 0 2 * c 1 - B 1 2 * c 0 ≠ 0 := fun h ↦ hdeg0 (by linarith)
  have hden' : B 0 2 * c 1 - c 0 * B 1 2 ≠ 0 := fun h ↦ hdeg0 (by linarith)
  let K1 : ℝ := B 0 0 + B 1 1 + B 2 2 - 1
  let K2 : ℝ := c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 - 1
  let X0 : ℝ := (-K1 * (c 1 * c 2) + K2 * B 1 2) / detXY
  let Y0 : ℝ := (K1 * (c 0 * c 2) - K2 * B 0 2) / detXY
  obtain ⟨t, ht⟩ := cubic_line_exists_root (X0 := X0) (Y0 := Y0) hd0 hd1 hd2
  refine ⟨X0 + t * d0, Y0 + t * d1, t * d2, by linarith [ht], ?_, ?_⟩
  · simp only [K1, K2, X0, Y0, detXY, d0, d1, d2]; field_simp [hden, hden', hc2]; ring
  · simp only [K1, K2, X0, Y0, detXY, d0, d1, d2]; field_simp [hden, hden', hc2]; ring

private lemma inner_comb_dual {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {a : Fin 4 → H'} {b : Fin 3 → H'}
    (hb_dual : ∀ i j : Fin 3, ⟪a i.castSucc, b j⟫_ℝ = if i = j then 1 else 0)
    (u : Fin 3 → ℝ) (i : Fin 3) :
    ⟪a i.castSucc, ∑ j : Fin 3, u j • b j⟫_ℝ = u i := by
  simp only [inner_sum, inner_smul_right, hb_dual]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji.symm, mul_zero])
    (fun h ↦ (h (Finset.mem_univ i)).elim)]
  simp

private lemma hyperplane_quad_small
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [FiniteDimensional ℝ H']
    {a : Fin 4 → H'} {b : Fin 3 → H'} {c : Fin 3 → ℝ} {B : Fin 3 → Fin 3 → ℝ}
    {W : Fin 4 → Submodule ℝ H'} (hproj : ∀ i x, (W i).starProjection x = x - ⟪a i, x⟫_ℝ • a i)
    (hB_symm : ∀ i j, B i j = B j i)
    (hb_dual : ∀ i j : Fin 3, ⟪a i.castSucc, b j⟫_ℝ = if i = j then 1 else 0)
    (ha3_eq : a 3 = ∑ j : Fin 3, c j • a j.castSucc)
    (hinner_expand : ∀ x y : H',
      ⟪x, y⟫_ℝ = ∑ i : Fin 3, ∑ j : Fin 3, ⟪a i.castSucc, x⟫_ℝ * ⟪a j.castSucc, y⟫_ℝ * B i j)
    (hW : DoesSubspacePhaseRetrieval ℝ W)
    {X Y Z : ℝ} (hdisc : (X ^ 2 - 4) * (Y ^ 2 - 4) = (2 * Z - X * Y) ^ 2)
    (hL1 : (B 0 0 + B 1 1 + B 2 2 - 1) + B 0 2 * X + B 1 2 * Y + B 0 1 * Z = 0)
    (hL2 : (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 - 1) + (c 0 * c 2) * X + (c 1 * c 2) * Y +
      (c 0 * c 1) * Z = 0)
    (hX_le : |X| ≤ 2) (hY_le : |Y| ≤ 2) (hpos : 0 < Module.finrank ℝ H') : False := by
  have hX2 : 0 ≤ 1 - (X / 2) ^ 2 := by nlinarith [abs_le.mp hX_le]
  have hY2 : 0 ≤ 1 - (Y / 2) ^ 2 := by nlinarith [abs_le.mp hY_le]
  let s0 : ℝ := Real.sqrt (1 - (X / 2) ^ 2)
  let sg : ℝ := if 0 ≤ Z / 2 - X * Y / 4 then 1 else -1
  let s1 : ℝ := sg * Real.sqrt (1 - (Y / 2) ^ 2)
  have hs0_sq : s0 ^ 2 = 1 - (X / 2) ^ 2 := Real.sq_sqrt hX2
  have hsg2 : sg ^ 2 = 1 := by simp only [sg]; split_ifs <;> norm_num
  have hs1_sq : s1 ^ 2 = 1 - (Y / 2) ^ 2 := by
    rw [mul_pow, hsg2, one_mul, Real.sq_sqrt hY2]
  have hs_prod : s0 * s1 = Z / 2 - X * Y / 4 := by
    have hsg_sign : sg * (Z / 2 - X * Y / 4) = |Z / 2 - X * Y / 4| := by
      simp only [sg]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hnonneg : 0 ≤ sg * (s0 * s1) := by
      calc 0 ≤ Real.sqrt (1 - (X / 2) ^ 2) * Real.sqrt (1 - (Y / 2) ^ 2) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = sg * (s0 * s1) := by
          simp only [s0, s1]
          linear_combination -s0 * Real.sqrt (1 - (Y / 2) ^ 2) * hsg2
    have h_abs : sg * (s0 * s1) = |Z / 2 - X * Y / 4| := by
      rw [← abs_of_nonneg hnonneg, abs_mul, abs_mul]
      have hsg_abs : |sg| = 1 := by simp only [sg]; split_ifs <;> norm_num
      rw [hsg_abs, one_mul]
      exact (sq_eq_sq₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)).mp (by
        rw [mul_pow, sq_abs, sq_abs, sq_abs, hs0_sq, hs1_sq]; linarith [hdisc])
    have hsg_ne : sg ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hsg2; norm_num at hsg2
    exact sub_eq_zero.mp (mul_left_cancel₀ hsg_ne (by linear_combination h_abs - hsg_sign))
  let ur : Fin 3 → ℝ := ![X / 2, Y / 2, 1]
  let ui : Fin 3 → ℝ := ![s0, s1, 0]
  let xRe : H' := ∑ j : Fin 3, ur j • b j
  let xIm : H' := ∑ j : Fin 3, ui j • b j
  have har : ∀ j : Fin 3, ⟪a j.castSucc, xRe⟫_ℝ = ur j := inner_comb_dual hb_dual ur
  have hai : ∀ j : Fin 3, ⟪a j.castSucc, xIm⟫_ℝ = ui j := inner_comb_dual hb_dual ui
  have hxRe_ne : xRe ≠ 0 := fun h0 ↦ by
    have h := har 2; rw [h0, inner_zero_right] at h; norm_num [ur] at h
  have hnorm_sum : ⟪xRe, xRe⟫_ℝ + ⟪xIm, xIm⟫_ℝ = 1 := by
    rw [hinner_expand xRe xRe, hinner_expand xIm xIm]
    simp only [Fin.sum_univ_three, har, hai, ur, ui, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hB_symm 1 0, hB_symm 2 0,
        hB_symm 2 1]
    linear_combination (B 0 0) * hs0_sq + (B 1 1) * hs1_sq + (2 * B 0 1) * hs_prod + hL1
  have ha3r : ⟪a 3, xRe⟫_ℝ = ∑ j : Fin 3, c j * ur j := by
    simp only [ha3_eq, sum_inner, inner_smul_left, conj_trivial, har]
  have ha3i : ⟪a 3, xIm⟫_ℝ = ∑ j : Fin 3, c j * ui j := by
    simp only [ha3_eq, sum_inner, inner_smul_left, conj_trivial, hai]
  have hproj_zero : ∀ i : Fin 4, (W i).starProjection xRe = 0 := fun i ↦ by
    have ha_sq : ⟪a i, xRe⟫_ℝ ^ 2 + ⟪a i, xIm⟫_ℝ ^ 2 = 1 := by
      fin_cases i
      · change ⟪a (0 : Fin 3).castSucc, xRe⟫_ℝ ^ 2 + ⟪a (0 : Fin 3).castSucc, xIm⟫_ℝ ^ 2 = 1
        rw [har 0, hai 0]; norm_num [ur, ui]; linarith [hs0_sq]
      · change ⟪a (1 : Fin 3).castSucc, xRe⟫_ℝ ^ 2 + ⟪a (1 : Fin 3).castSucc, xIm⟫_ℝ ^ 2 = 1
        rw [har 1, hai 1]; norm_num [ur, ui]; linarith [hs1_sq]
      · change ⟪a (2 : Fin 3).castSucc, xRe⟫_ℝ ^ 2 + ⟪a (2 : Fin 3).castSucc, xIm⟫_ℝ ^ 2 = 1
        rw [har 2, hai 2]; norm_num [ur, ui]
      · change ⟪a 3, xRe⟫_ℝ ^ 2 + ⟪a 3, xIm⟫_ℝ ^ 2 = 1
        rw [ha3r, ha3i]
        simp only [Fin.sum_univ_three, ur, ui, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        linear_combination c 0 ^ 2 * hs0_sq + c 1 ^ 2 * hs1_sq + (2 * c 0 * c 1) * hs_prod + hL2
    have hid : ∀ v : H', ‖(W i).starProjection v‖ ^ 2 = ⟪v, v⟫_ℝ - ⟪a i, v⟫_ℝ ^ 2 := fun v ↦ by
      have h1 := Submodule.re_inner_starProjection_eq_normSq (K := W i) v
      rw [RCLike.re_to_real, ← Submodule.norm_coe,
        Submodule.coe_orthogonalProjectionOnto_apply] at h1
      rw [← h1, hproj i v, inner_sub_left, inner_smul_left, conj_trivial, mul_comm, sq]
    have hsq : ‖(W i).starProjection xRe‖ ^ 2 + ‖(W i).starProjection xIm‖ ^ 2 = 0 := by
      rw [hid xRe, hid xIm]; linarith [hnorm_sum, ha_sq]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖(W i).starProjection xIm‖]))
  have hspan := (doesSubspacePhaseRetrieval_iff_span_starProjection W).mp hW xRe hxRe_ne
  have hbot : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (W i).starProjection xRe) = ⊥ := by
    simp [hproj_zero]
  rw [hbot] at hspan
  have : Nontrivial H' := Module.finrank_pos_iff.mp hpos
  exact bot_ne_top hspan

private lemma hyperplane_quad_large
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {a : Fin 4 → H'} {b : Fin 3 → H'} {c : Fin 3 → ℝ} {B : Fin 3 → Fin 3 → ℝ}
    (hB_symm : ∀ i j, B i j = B j i)
    (hb_dual : ∀ i j : Fin 3, ⟪a i.castSucc, b j⟫_ℝ = if i = j then 1 else 0)
    (ha3_eq : a 3 = ∑ j : Fin 3, c j • a j.castSucc)
    (hinner_expand : ∀ x y : H',
      ⟪x, y⟫_ℝ = ∑ i : Fin 3, ∑ j : Fin 3, ⟪a i.castSucc, x⟫_ℝ * ⟪a j.castSucc, y⟫_ℝ * B i j)
    (hfail_pair : ∀ x y : H', x ≠ 0 → y ≠ 0 →
      (∀ i : Fin 4, ⟪x, y⟫_ℝ - ⟪a i, x⟫_ℝ * ⟪a i, y⟫_ℝ = 0) → False)
    {X Y Z : ℝ} (hdisc : (X ^ 2 - 4) * (Y ^ 2 - 4) = (2 * Z - X * Y) ^ 2)
    (hL1 : (B 0 0 + B 1 1 + B 2 2 - 1) + B 0 2 * X + B 1 2 * Y + B 0 1 * Z = 0)
    (hL2 : (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 - 1) + (c 0 * c 2) * X + (c 1 * c 2) * Y +
      (c 0 * c 1) * Z = 0)
    (hlarge : ¬ (|X| ≤ 2 ∧ |Y| ≤ 2)) : False := by
  have hge : 2 ≤ |X| ∧ 2 ≤ |Y| := by
    rw [not_and_or, not_le, not_le] at hlarge
    rcases hlarge with hX | hY
    · have hXgt : 0 < X ^ 2 - 4 := by nlinarith [sq_abs X]
      have hYge : 0 ≤ Y ^ 2 - 4 := by nlinarith [sq_nonneg (2 * Z - X * Y), hdisc]
      exact ⟨le_of_lt hX, by nlinarith [abs_nonneg Y, sq_abs Y]⟩
    · have hYgt : 0 < Y ^ 2 - 4 := by nlinarith [sq_abs Y]
      have hXge : 0 ≤ X ^ 2 - 4 := by nlinarith [sq_nonneg (2 * Z - X * Y), hdisc]
      exact ⟨by nlinarith [abs_nonneg X, sq_abs X], le_of_lt hY⟩
  have hX2 : 0 ≤ X ^ 2 - 4 := by nlinarith [sq_abs X, hge.1]
  have hY2 : 0 ≤ Y ^ 2 - 4 := by nlinarith [sq_abs Y, hge.2]
  let sx : ℝ := Real.sqrt (X ^ 2 - 4)
  let sg : ℝ := if 0 ≤ X * Y - 2 * Z then 1 else -1
  let sy : ℝ := sg * Real.sqrt (Y ^ 2 - 4)
  have hsx_sq : sx ^ 2 = X ^ 2 - 4 := Real.sq_sqrt hX2
  have hsg2 : sg ^ 2 = 1 := by simp only [sg]; split_ifs <;> norm_num
  have hsy_sq : sy ^ 2 = Y ^ 2 - 4 := by rw [mul_pow, hsg2, one_mul, Real.sq_sqrt hY2]
  have hsxy : sx * sy = X * Y - 2 * Z := by
    have hsg_sign : sg * (X * Y - 2 * Z) = |X * Y - 2 * Z| := by
      simp only [sg]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hnonneg : 0 ≤ sg * (sx * sy) := by
      calc 0 ≤ Real.sqrt (X ^ 2 - 4) * Real.sqrt (Y ^ 2 - 4) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = sg * (sx * sy) := by
          simp only [sx, sy]; linear_combination -sx * Real.sqrt (Y ^ 2 - 4) * hsg2
    have h_abs : sg * (sx * sy) = |X * Y - 2 * Z| := by
      rw [← abs_of_nonneg hnonneg, abs_mul, abs_mul]
      have hsg_abs : |sg| = 1 := by simp only [sg]; split_ifs <;> norm_num
      rw [hsg_abs, one_mul]
      exact (sq_eq_sq₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)).mp (by
        rw [mul_pow, sq_abs, sq_abs, sq_abs, hsx_sq, hsy_sq]; linarith [hdisc])
    have hsg_ne : sg ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hsg2; norm_num at hsg2
    exact sub_eq_zero.mp (mul_left_cancel₀ hsg_ne (by linear_combination h_abs - hsg_sign))
  let r0 : ℝ := (X + sx) / 2
  let r1 : ℝ := (Y + sy) / 2
  have hr0_ne : r0 ≠ 0 := fun h0 ↦ by
    dsimp only [r0] at h0
    have h1 : X = -sx := by linarith
    have : X ^ 2 = sx ^ 2 := by rw [h1, neg_sq]
    linarith [hsx_sq]
  have hr1_ne : r1 ≠ 0 := fun h0 ↦ by
    dsimp only [r1] at h0
    have h1 : Y = -sy := by linarith
    have : Y ^ 2 = sy ^ 2 := by rw [h1, neg_sq]
    linarith [hsy_sq]
  have hr0_sum : r0 + r0⁻¹ = X := by
    field_simp [hr0_ne]; simp only [r0]; linear_combination hsx_sq / 4
  have hr1_sum : r1 + r1⁻¹ = Y := by
    field_simp [hr1_ne]; simp only [r1]; linear_combination hsy_sq / 4
  have hr01_sum : r0 * r1⁻¹ + r1 * r0⁻¹ = Z := by
    have h0d : r0 - r0⁻¹ = sx := by
      field_simp [hr0_ne]; simp only [r0]; linear_combination -hsx_sq / 4
    have h1d : r1 - r1⁻¹ = sy := by
      field_simp [hr1_ne]; simp only [r1]; linear_combination -hsy_sq / 4
    have hprod : (r0 - r0⁻¹) * (r1 - r1⁻¹) = sx * sy := by rw [h0d, h1d]
    have hsum : (r0 + r0⁻¹) * (r1 + r1⁻¹) = X * Y := by rw [hr0_sum, hr1_sum]
    linarith [hprod, hsum, hsxy]
  let ux : Fin 3 → ℝ := ![r0, r1, 1]
  let uy : Fin 3 → ℝ := ![r0⁻¹, r1⁻¹, 1]
  let x : H' := ∑ j : Fin 3, ux j • b j
  let y : H' := ∑ j : Fin 3, uy j • b j
  have hax : ∀ j : Fin 3, ⟪a j.castSucc, x⟫_ℝ = ux j := inner_comb_dual hb_dual ux
  have hay : ∀ j : Fin 3, ⟪a j.castSucc, y⟫_ℝ = uy j := inner_comb_dual hb_dual uy
  have ha3x : ⟪a 3, x⟫_ℝ = ∑ j : Fin 3, c j * ux j := by
    simp only [ha3_eq, sum_inner, inner_smul_left, conj_trivial, hax]
  have ha3y : ⟪a 3, y⟫_ℝ = ∑ j : Fin 3, c j * uy j := by
    simp only [ha3_eq, sum_inner, inner_smul_left, conj_trivial, hay]
  refine hfail_pair x y ?_ ?_ fun i ↦ ?_
  · intro h0; have h := hax 2; rw [h0, inner_zero_right] at h; norm_num [ux] at h
  · intro h0; have h := hay 2; rw [h0, inner_zero_right] at h; norm_num [uy] at h
  · have h00 : r0 * r0⁻¹ = 1 := mul_inv_cancel₀ hr0_ne
    have h11 : r1 * r1⁻¹ = 1 := mul_inv_cancel₀ hr1_ne
    have hxy : ⟪x, y⟫_ℝ = 1 := by
      rw [hinner_expand]
      simp only [Fin.sum_univ_three, hax, hay, ux, uy, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hB_symm 1 0, hB_symm 2 0,
          hB_symm 2 1]
      linear_combination (B 0 0) * h00 + (B 1 1) * h11 + (B 0 1) * hr01_sum +
        (B 0 2) * hr0_sum + (B 1 2) * hr1_sum + hL1
    have ha_prod : ⟪a i, x⟫_ℝ * ⟪a i, y⟫_ℝ = 1 := by
      fin_cases i
      · change ⟪a (0 : Fin 3).castSucc, x⟫_ℝ * ⟪a (0 : Fin 3).castSucc, y⟫_ℝ = 1
        rw [hax 0, hay 0]; norm_num [ux, uy]; exact h00
      · change ⟪a (1 : Fin 3).castSucc, x⟫_ℝ * ⟪a (1 : Fin 3).castSucc, y⟫_ℝ = 1
        rw [hax 1, hay 1]; norm_num [ux, uy]; exact h11
      · change ⟪a (2 : Fin 3).castSucc, x⟫_ℝ * ⟪a (2 : Fin 3).castSucc, y⟫_ℝ = 1
        rw [hax 2, hay 2]; norm_num [ux, uy]
      · change ⟪a 3, x⟫_ℝ * ⟪a 3, y⟫_ℝ = 1
        rw [ha3x, ha3y]
        simp only [Fin.sum_univ_three, ux, uy, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        linear_combination c 0 ^ 2 * h00 + c 1 ^ 2 * h11 + (c 0 * c 1) * hr01_sum +
          (c 0 * c 2) * hr0_sum + (c 1 * c 2) * hr1_sum + hL2
    linarith

private lemma not_doesSubspacePhaseRetrieval_three_dim_four_hyperplanes
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [FiniteDimensional ℝ H']
    (hdim : Module.finrank ℝ H' = 3) (W : Fin 4 → Submodule ℝ H')
    (hhyp : ∀ i, Module.finrank ℝ (W i)ᗮ = 1)
    (hW : DoesSubspacePhaseRetrieval ℝ W) : False := by
  obtain ⟨a, hproj, hli3⟩ := hyperplane_normals_data hdim W hhyp hW
  obtain ⟨b, c, hb_dual, hv_expand, ha3_eq, hc_ne⟩ := hyperplane_dual_basis hdim a hli3
  let B : Fin 3 → Fin 3 → ℝ := fun i j ↦ ⟪b i, b j⟫_ℝ
  have hB_symm : ∀ i j, B i j = B j i := fun i j ↦ real_inner_comm (b j) (b i)
  have hinner_expand : ∀ x y : H',
      ⟪x, y⟫_ℝ = ∑ i : Fin 3, ∑ j : Fin 3, ⟪a i.castSucc, x⟫_ℝ * ⟪a j.castSucc, y⟫_ℝ * B i j := by
    intro x y
    conv_lhs => rw [hv_expand x, hv_expand y]
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, conj_trivial, B]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hfail_pair : ∀ x y : H', x ≠ 0 → y ≠ 0 →
      (∀ i : Fin 4, ⟪x, y⟫_ℝ - ⟪a i, x⟫_ℝ * ⟪a i, y⟫_ℝ = 0) → False := by
    intro x y hx hy hxy
    have hspan := (doesSubspacePhaseRetrieval_iff_span_starProjection W).mp hW x hx
    have horth : y ∈ (Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (W i).starProjection x))ᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ Submodule.span_induction
        (fun _ ⟨i, hi⟩ ↦ by
          dsimp only at hi ⊢
          rw [← hi, hproj i x, inner_sub_left, inner_smul_left, conj_trivial]
          exact hxy i)
        (by simp) (fun _ _ _ _ ha hb ↦ by simp [inner_add_left, ha, hb])
        (fun r _ _ ha ↦ by simp [inner_smul_left, ha]) hw
    rw [hspan] at horth
    exact hy ((inner_self_eq_zero (𝕜 := ℝ)).mp (horth y Submodule.mem_top))
  by_cases hdeg0 : c 1 * B 0 2 = c 0 * B 1 2
  · exact hyperplane_degenerate_fail (fun _ _ ↦ rfl) hB_symm hb_dual ha3_eq hfail_pair
      (by decide) (by decide) (by decide) (hc_ne 0) (hc_ne 1) hdeg0
  by_cases hdeg1 : c 2 * B 0 1 = c 0 * B 2 1
  · exact hyperplane_degenerate_fail (fun _ _ ↦ rfl) hB_symm hb_dual ha3_eq hfail_pair
      (by decide) (by decide) (by decide) (hc_ne 0) (hc_ne 2) hdeg1
  by_cases hdeg2 : c 2 * B 1 0 = c 1 * B 2 0
  · exact hyperplane_degenerate_fail (fun _ _ ↦ rfl) hB_symm hb_dual ha3_eq hfail_pair
      (by decide) (by decide) (by decide) (hc_ne 1) (hc_ne 2) hdeg2
  obtain ⟨X, Y, Z, hdisc, hL1, hL2⟩ :=
    cubic_line_system_exists B hB_symm c (hc_ne 0) (hc_ne 1) (hc_ne 2) hdeg0 hdeg1 hdeg2
  by_cases hsmall : |X| ≤ 2 ∧ |Y| ≤ 2
  · exact hyperplane_quad_small hproj hB_symm hb_dual ha3_eq hinner_expand hW
      hdisc hL1 hL2 hsmall.1 hsmall.2 (by omega)
  · exact hyperplane_quad_large hB_symm hb_dual ha3_eq hinner_expand hfail_pair hdisc hL1 hL2 hsmall

/-- Any family of proper nonzero subspaces doing phase retrieval in a 3-dimensional real inner
product space has cardinality at least `5`. -/
theorem DoesSubspacePhaseRetrieval.five_le_card_of_finrank_eq_three [Fintype I]
    {W : I → Submodule ℝ H} (hW : DoesSubspacePhaseRetrieval ℝ W)
    (hdim : Module.finrank ℝ H = 3)
    (hprop : ∀ i, 0 < Module.finrank ℝ (W i) ∧ Module.finrank ℝ (W i) < 3) :
    5 ≤ Fintype.card I := by
  by_contra hlt
  have hle : Fintype.card I ≤ 4 := by omega
  rcases Nat.lt_or_eq_of_le hle with hlt4 | h4
  · exact not_doesSubspacePhaseRetrieval_three_dim_le_three hdim (by omega) W hprop hW
  · let e : Fin 4 ≃ I := (Fintype.equivFinOfCardEq h4).symm
    let W4 : Fin 4 → Submodule ℝ H := W ∘ e
    have hW4 : DoesSubspacePhaseRetrieval ℝ W4 := by
      rw [doesSubspacePhaseRetrieval_real_iff]
      intro x y hxy
      exact (doesSubspacePhaseRetrieval_real_iff W).mp hW x y fun i ↦ by
        simpa [W4] using hxy (e.symm i)
    have hprop4 : ∀ i : Fin 4, 0 < Module.finrank ℝ (W4 i) ∧ Module.finrank ℝ (W4 i) < 3 :=
      fun i ↦ hprop (e i)
    by_cases hline : ∃ i : Fin 4, Module.finrank ℝ (W4 i) = 1
    · exact not_doesSubspacePhaseRetrieval_three_dim_four_with_line hdim W4 hprop4 hline hW4
    · push Not at hline
      have hhyp : ∀ i : Fin 4, Module.finrank ℝ (W4 i)ᗮ = 1 := fun i ↦ by
        have hi := hprop4 i
        have hne := hline i
        have := Submodule.finrank_add_finrank_orthogonal (W4 i)
        omega
      exact not_doesSubspacePhaseRetrieval_three_dim_four_hyperplanes hdim W4 hhyp hW4

end RealSubspaceBounds

end InnerProductSpace
