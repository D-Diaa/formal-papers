module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Operator.Algebra.Transitive

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Lomonosov's Invariant Subspace Theorem

This module proves Lomonosov's Lemma for transitive operator algebras and Lomonosov's Invariant
Subspace Theorem (1973) under standard Lean axioms, using Schauder's fixed-point theorem
(`TauCeti.schauderFixedPoint_closedConvex_continuousOn`), transitive operator algebras
(`Subalgebra.IsTransitive`), and finite-dimensionality of nonzero eigenspaces of compact
operators (`FiniteDimensional.of_isCompactOperator_id`).

Neither theorem requires completeness of the ambient normed space: compactness of the operator
supplies a compact closure directly, and completeness of the scalar field suffices for
finite-dimensionality of the fixed-point eigenspace.

## Main declarations

* `Subalgebra.IsTransitive.exists_mul_apply_eq_self_of_isCompactOperator`: **Lomonosov's Lemma**.
  If `𝒜` is a transitive unital algebra of continuous linear operators on a real or complex normed
  space `E` and `K` is a nonzero compact operator on `E`, then there exist `A ∈ 𝒜` and `x₀ ≠ 0`
  such that `A (K x₀) = x₀`.
* `ContinuousLinearMap.exists_proper_nonzero_closed_hyperinvariant_of_commute_isCompactOperator`:
  **Lomonosov's Invariant Subspace Theorem (hyperinvariant form)**. Every non-scalar continuous
  linear operator on a complex normed space commuting with a nonzero compact operator admits a
  proper nonzero closed hyperinvariant subspace.
* `ContinuousLinearMap.exists_proper_nonzero_closed_invariant_of_commute_isCompactOperator`:
  every non-scalar continuous linear operator on a complex normed space commuting with a nonzero
  compact operator admits a proper nonzero closed invariant subspace.
* `ContinuousLinearMap.exists_proper_nonzero_closed_invariant_of_isCompactOperator_pow`:
  every non-scalar continuous linear operator on a complex normed space having a nonzero compact
  power admits a proper nonzero closed invariant subspace.
* `ContinuousLinearMap.witness_lomonosov_nonScalar_prod`,
  `ContinuousLinearMap.witness_lomonosov_scalar_complex`, and
  `ContinuousLinearMap.witness_lomonosov_scalar_prod_no_hyperinvariant`: positive and sharpness
  witnesses on `ℂ × ℂ` and `ℂ`.
-/

public section

open Filter Metric Set Topology

namespace Subalgebra

section LomonosovLemma

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma exists_continuousOn_mapsTo_closedBall_of_finite_cover
    {𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)} {x₀ : E} {C : Set E} {s : Finset 𝒜}
    (hs : C ⊆ ⋃ a ∈ s, (a : E →L[𝕜] E) ⁻¹' ball x₀ 1) :
    ∃ ψ : E → E, ContinuousOn ψ C ∧ MapsTo ψ C (closedBall x₀ 1) ∧
      ∀ z ∈ C, ∃ A ∈ 𝒜, A z = ψ z := by
  let α : 𝒜 → E → ℝ := fun a z ↦ max 0 (1 - ‖(a : E →L[𝕜] E) z - x₀‖)
  let σ : E → ℝ := fun z ↦ ∑ a ∈ s, α a z
  have hα_nonneg : ∀ a z, 0 ≤ α a z := fun _ _ ↦ le_max_left _ _
  have hσ_pos : ∀ z ∈ C, 0 < σ z := by
    intro z hz
    obtain ⟨a, has, haz⟩ := mem_iUnion₂.mp (hs hz)
    have hdist : ‖(a : E →L[𝕜] E) z - x₀‖ < 1 := by
      simpa [mem_preimage, mem_ball, dist_eq_norm] using haz
    have hpos : 0 < α a z := lt_max_of_lt_right (sub_pos.mpr hdist)
    exact Finset.sum_pos' (fun b _ ↦ hα_nonneg b z) ⟨a, has, hpos⟩
  let ψ : E → E := fun z ↦ ∑ a ∈ s, (RCLike.ofReal (α a z / σ z) : 𝕜) • ((a : E →L[𝕜] E) z)
  refine ⟨ψ, ?_, ?_, ?_⟩
  · unfold ψ σ α
    fun_prop (disch := intro z hz; exact (hσ_pos z hz).ne')
  · intro z hz
    have hσz : 0 < σ z := hσ_pos z hz
    have hsum_real : ∑ a ∈ s, α a z / σ z = 1 := by
      rw [← Finset.sum_div, div_self hσz.ne']
    have hsum_𝕜 : ∑ a ∈ s, (RCLike.ofReal (α a z / σ z) : 𝕜) = 1 := by
      rw [← map_sum, hsum_real, map_one]
    have hsub : ψ z - x₀ =
        ∑ a ∈ s, (RCLike.ofReal (α a z / σ z) : 𝕜) • ((a : E →L[𝕜] E) z - x₀) := by
      simp only [ψ, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_𝕜, one_smul]
    have hnorm : ‖ψ z - x₀‖ ≤ 1 := by
      rw [hsub]
      calc ‖∑ a ∈ s, (RCLike.ofReal (α a z / σ z) : 𝕜) • ((a : E →L[𝕜] E) z - x₀)‖
          ≤ ∑ a ∈ s, ‖(RCLike.ofReal (α a z / σ z) : 𝕜) • ((a : E →L[𝕜] E) z - x₀)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ a ∈ s, α a z / σ z := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have hnonneg : 0 ≤ α a z / σ z := div_nonneg (hα_nonneg a z) hσz.le
            rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hnonneg]
            by_cases hα0 : α a z = 0
            · simp [hα0]
            · have hα_pos : 0 < α a z := lt_of_le_of_ne (hα_nonneg a z) (Ne.symm hα0)
              have hlt : ‖(a : E →L[𝕜] E) z - x₀‖ < 1 := by
                have : 0 < 1 - ‖(a : E →L[𝕜] E) z - x₀‖ := by
                  rcases max_cases (0 : ℝ) (1 - ‖(a : E →L[𝕜] E) z - x₀‖) with ⟨h, _⟩ | ⟨h, _⟩
                  · exfalso; linarith [h]
                  · linarith
                linarith
              exact mul_le_of_le_one_right hnonneg hlt.le
        _ = 1 := hsum_real
    simpa [mem_closedBall, dist_eq_norm] using hnorm
  · intro z _
    refine ⟨∑ a ∈ s, (RCLike.ofReal (α a z / σ z) : 𝕜) • (a : E →L[𝕜] E),
      𝒜.sum_mem fun a _ ↦ 𝒜.smul_mem a.2 _, ?_⟩
    simp [ψ]

/-- **Lomonosov's Lemma**: if `𝒜` is a transitive unital subalgebra of continuous linear operators
on a real or complex normed space `E`, and `K : E →L[𝕜] E` is a nonzero compact operator, then
there exist `A ∈ 𝒜` and a nonzero vector `x₀ : E` such that `A (K x₀) = x₀`. -/
theorem IsTransitive.exists_mul_apply_eq_self_of_isCompactOperator
    {𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)} (h𝒜 : 𝒜.IsTransitive)
    {K : E →L[𝕜] E} (hK : IsCompactOperator K) (hK0 : K ≠ 0) :
    ∃ A ∈ 𝒜, ∃ x₀ : E, x₀ ≠ 0 ∧ A (K x₀) = x₀ := by
  classical
  -- Rescale `K` to unit operator norm.
  have hK_pos : 0 < ‖K‖ := norm_pos_iff.mpr hK0
  let c : 𝕜 := (RCLike.ofReal ‖K‖)⁻¹
  let K₁ : E →L[𝕜] E := c • K
  have hK₁_norm : ‖K₁‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hK_pos, inv_mul_cancel₀ hK_pos.ne']
  have hK₁_comp : IsCompactOperator K₁ := hK.smul c
  have hK₁_ne : K₁ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hK₁_norm
    norm_num at hK₁_norm
  -- Pick `x₀` with `‖K₁ x₀‖ = 2`, hence `‖x₀‖ ≥ 2`.
  have hex : ∃ u : E, K₁ u ≠ 0 := by
    by_contra h
    push Not at h
    exact hK₁_ne (ContinuousLinearMap.ext fun u ↦ by simpa using h u)
  obtain ⟨u, hu⟩ := hex
  have hKu_pos : 0 < ‖K₁ u‖ := norm_pos_iff.mpr hu
  let x₀ : E := (RCLike.ofReal (2 / ‖K₁ u‖) : 𝕜) • u
  have hK₁x₀ : ‖K₁ x₀‖ = 2 := by
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity),
      div_mul_cancel₀ _ hKu_pos.ne']
  have hx₀_ge : 2 ≤ ‖x₀‖ := by
    have hle := K₁.le_opNorm x₀
    rw [hK₁_norm, one_mul, hK₁x₀] at hle
    exact hle
  -- Set `B := closedBall x₀ 1` and `C := closure (K₁ '' B)`.
  let B : Set E := closedBall x₀ 1
  let C : Set E := closure (K₁ '' B)
  have hC_compact : IsCompact C :=
    hK₁_comp.isCompact_closure_image_of_bounded (f := K₁.toLinearMap) isBounded_closedBall
  have hB_ne_zero : ∀ y ∈ B, y ≠ 0 := by
    intro y hy hy0
    subst hy0
    have hdist : ‖x₀‖ ≤ 1 := by
      simpa [B, mem_closedBall, dist_zero_left] using hy
    linarith
  have hC_ge_one : ∀ z ∈ C, 1 ≤ ‖z‖ := by
    have hsub : K₁ '' B ⊆ {z : E | 1 ≤ ‖z‖} := by
      rintro _ ⟨y, hy, rfl⟩
      have hy_dist : ‖y - x₀‖ ≤ 1 := by simpa [B, mem_closedBall, dist_eq_norm] using hy
      have hdiff : ‖K₁ y - K₁ x₀‖ ≤ 1 := by
        calc ‖K₁ y - K₁ x₀‖ = ‖K₁ (y - x₀)‖ := by rw [map_sub]
          _ ≤ ‖K₁‖ * ‖y - x₀‖ := K₁.le_opNorm _
          _ ≤ 1 * 1 := by rw [hK₁_norm]; gcongr
          _ = 1 := one_mul 1
      have htri : ‖K₁ x₀‖ - ‖K₁ y‖ ≤ ‖K₁ y - K₁ x₀‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
      change (1 : ℝ) ≤ ‖K₁ y‖
      linarith
    exact closure_minimal hsub (isClosed_le continuous_const continuous_norm)
  -- Cover compact `C` by finitely many preimages of `ball x₀ 1` under elements of `𝒜`.
  let U : 𝒜 → Set E := fun a ↦ (a : E →L[𝕜] E) ⁻¹' ball x₀ 1
  have hU_open : ∀ a : 𝒜, IsOpen (U a) := fun a ↦ isOpen_ball.preimage (a : E →L[𝕜] E).continuous
  have hC_cover : C ⊆ ⋃ a : 𝒜, U a := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h0
      have h1 := hC_ge_one z hz
      rw [h0, norm_zero] at h1
      linarith
    obtain ⟨a, ha⟩ := ((Subalgebra.isTransitive_iff 𝒜).mp h𝒜 z hz0).exists_mem_open
      isOpen_ball ⟨x₀, mem_ball_self zero_lt_one⟩
    exact mem_iUnion.mpr ⟨a, ha⟩
  obtain ⟨s, hs⟩ := hC_compact.elim_finite_subcover U hU_open hC_cover
  -- Apply Schauder's fixed-point theorem to `φ := ψ ∘ K₁` on `B`.
  obtain ⟨ψ, hψ_cont, hψ_maps, hψ_mem⟩ :=
    exists_continuousOn_mapsTo_closedBall_of_finite_cover hs
  let φ : E → E := ψ ∘ K₁
  have hK₁_maps : MapsTo K₁ B C := fun y hy ↦ subset_closure ⟨y, hy, rfl⟩
  have hφ_cont : ContinuousOn φ B := hψ_cont.comp K₁.continuous.continuousOn hK₁_maps
  have hφ_maps : MapsTo φ B B := hψ_maps.comp hK₁_maps
  have hφ_compact : IsCompact (closure (φ '' B)) := by
    have hψC : IsCompact (ψ '' C) := hC_compact.image_of_continuousOn hψ_cont
    refine hψC.of_isClosed_subset isClosed_closure (closure_minimal ?_ hψC.isClosed)
    rw [image_comp]
    exact image_mono subset_closure
  have : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨y₀, hy₀B, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    isClosed_closedBall (convex_closedBall x₀ 1) (nonempty_closedBall.2 zero_le_one)
    hφ_cont hφ_maps hφ_compact
  -- Reassemble the operator in `𝒜` witnessing `A (K y₀) = y₀`.
  obtain ⟨A₁, hA₁_mem, hA₁_eq⟩ := hψ_mem (K₁ y₀) (hK₁_maps hy₀B)
  refine ⟨c • A₁, 𝒜.smul_mem hA₁_mem c, y₀, hB_ne_zero y₀ hy₀B, ?_⟩
  calc (c • A₁) (K y₀) = c • A₁ (K y₀) := rfl
    _ = A₁ (c • K y₀) := (map_smul A₁ c (K y₀)).symm
    _ = A₁ (K₁ y₀) := rfl
    _ = ψ (K₁ y₀) := hA₁_eq
    _ = y₀ := hfix.eq

end LomonosovLemma

end Subalgebra

namespace ContinuousLinearMap

section LomonosovTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Lomonosov's Invariant Subspace Theorem (hyperinvariant form)**: let `T : E →L[ℂ] E` be a
continuous linear operator on a complex normed space that is not a scalar multiple of the identity.
If `T` commutes with a nonzero compact operator `K : E →L[ℂ] E`, then `T` admits a proper nonzero
closed hyperinvariant subspace: a closed submodule `M` with `M ≠ ⊥` and `M ≠ ⊤` that is invariant
under every continuous linear operator commuting with `T`. -/
theorem exists_proper_nonzero_closed_hyperinvariant_of_commute_isCompactOperator
    {T K : E →L[ℂ] E} (hT : ∀ c : ℂ, T ≠ c • ContinuousLinearMap.id ℂ E)
    (hK : IsCompactOperator K) (hK0 : K ≠ 0) (hcomm : Commute T K) :
    ∃ M : Submodule ℂ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ S : E →L[ℂ] E, Commute S T → M ∈ Module.End.invtSubmodule S.toLinearMap := by
  by_contra hno
  -- Failure of a proper nonzero closed hyperinvariant subspace makes the commutant transitive.
  let 𝒜 : Subalgebra ℂ (E →L[ℂ] E) := Subalgebra.centralizer ℂ ({T} : Set (E →L[ℂ] E))
  have hmem_𝒜 : ∀ S : E →L[ℂ] E, S ∈ 𝒜 ↔ Commute S T := fun S ↦ by
    simp [𝒜, Subalgebra.mem_centralizer_iff, Commute, SemiconjBy, eq_comm]
  have h𝒜 : 𝒜.IsTransitive := by
    rw [Subalgebra.isTransitive_iff_forall_closed_invariant]
    intro M hM hinv
    by_contra hne
    push Not at hne
    refine hno ⟨M, hM, hne.1, hne.2, fun S hST ↦ ?_⟩
    exact hinv ⟨S, (hmem_𝒜 S).mpr hST⟩
  -- Lomonosov's Lemma produces `A ∈ 𝒜` and `x₀ ≠ 0` with `(A ∘L K) x₀ = x₀`.
  obtain ⟨A, hA, x₀, hx₀, hAK⟩ := h𝒜.exists_mul_apply_eq_self_of_isCompactOperator hK hK0
  let L : E →L[ℂ] E := A.comp K
  have hL_comp : IsCompactOperator L := hK.clm_comp A
  have hAT : Commute A T := (hmem_𝒜 A).mp hA
  have hLT : Commute T L := hAT.symm.mul_right hcomm
  -- The `1`-eigenspace `E₁ = ker (L - id)` is closed, nontrivial, and finite-dimensional.
  let E₁ : Submodule ℂ E := LinearMap.ker (L - ContinuousLinearMap.id ℂ E).toLinearMap
  have hE₁_closed : IsClosed (E₁ : Set E) := by
    have heq : (E₁ : Set E) = (L - ContinuousLinearMap.id ℂ E) ⁻¹' {0} := by
      ext x
      simp [E₁]
    rw [heq]
    exact isClosed_singleton.preimage (L - ContinuousLinearMap.id ℂ E).continuous
  have hE₁_eq : ∀ v ∈ E₁, L v = v := fun v hv ↦ by
    have : L v - v = 0 := by simpa [E₁] using hv
    exact sub_eq_zero.mp this
  have hx₀_mem : x₀ ∈ E₁ := by
    change (L - ContinuousLinearMap.id ℂ E) x₀ = 0
    simp [L, hAK]
  have : Nontrivial E₁ := ⟨⟨⟨x₀, hx₀_mem⟩, 0, fun h ↦ hx₀ (congrArg Subtype.val h)⟩⟩
  have hE₁_invL : ∀ v ∈ E₁, L.toLinearMap v ∈ E₁ := fun v hv ↦ by
    change L v ∈ E₁
    rwa [hE₁_eq v hv]
  have hL_restr_id : (L.toLinearMap.restrict hE₁_invL : E₁ → E₁) = _root_.id := by
    ext v
    exact hE₁_eq v v.2
  have hId_comp : IsCompactOperator (_root_.id : E₁ → E₁) := by
    rw [← hL_restr_id]
    exact hL_comp.restrict hE₁_invL hE₁_closed
  have : FiniteDimensional ℂ E₁ := FiniteDimensional.of_isCompactOperator_id hId_comp
  -- Since `T` commutes with `L`, `T` restricts to a finite-dimensional endomorphism of `E₁`.
  have hE₁_invT : ∀ v ∈ E₁, T.toLinearMap v ∈ E₁ := fun v hv ↦ by
    change (L - ContinuousLinearMap.id ℂ E) (T v) = 0
    have hLTv : L (T v) = T (L v) := by
      have := DFunLike.congr_fun hLT.eq v
      exact this.symm
    simp [hLTv, hE₁_eq v hv]
  let T₁ : Module.End ℂ E₁ := T.toLinearMap.restrict hE₁_invT
  obtain ⟨μ, hμ⟩ := T₁.exists_eigenvalue
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_ne : (v : E) ≠ 0 := fun h ↦ hv.2 (Subtype.ext h)
  have hTv : T v = μ • (v : E) := congrArg Subtype.val hv.apply_eq_smul
  -- The `μ`-eigenspace of `T` is a proper nonzero closed hyperinvariant subspace.
  let M : Submodule ℂ E := LinearMap.ker (T - μ • ContinuousLinearMap.id ℂ E).toLinearMap
  have hM_closed : IsClosed (M : Set E) := by
    have heq : (M : Set E) = (T - μ • ContinuousLinearMap.id ℂ E) ⁻¹' {0} := by
      ext x
      simp [M]
    rw [heq]
    exact isClosed_singleton.preimage (T - μ • ContinuousLinearMap.id ℂ E).continuous
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    have hvM : (v : E) ∈ M := by
      change (T - μ • ContinuousLinearMap.id ℂ E) v = 0
      simp [hTv]
    rw [hbot, Submodule.mem_bot] at hvM
    exact hv_ne hvM
  have hM_ne_top : M ≠ ⊤ := by
    intro htop
    apply hT μ
    ext x
    have hxM : x ∈ M := by simp [htop]
    have hx0 : T x - μ • x = 0 := by simpa [M] using hxM
    exact sub_eq_zero.mp hx0
  refine hno ⟨M, hM_closed, hM_ne_bot, hM_ne_top, fun S hST ↦ ?_⟩
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  have hTx : T x = μ • x := sub_eq_zero.mp (by simpa [M] using hx)
  change (T - μ • ContinuousLinearMap.id ℂ E) (S x) = 0
  have hTSx : T (S x) = S (T x) := (DFunLike.congr_fun hST.eq x).symm
  simp [hTSx, hTx]

/-- **Lomonosov's Invariant Subspace Theorem (invariant form)**: every non-scalar continuous linear
operator on a complex normed space commuting with a nonzero compact operator admits a proper
nonzero closed invariant subspace. -/
theorem exists_proper_nonzero_closed_invariant_of_commute_isCompactOperator
    {T K : E →L[ℂ] E} (hT : ∀ c : ℂ, T ≠ c • ContinuousLinearMap.id ℂ E)
    (hK : IsCompactOperator K) (hK0 : K ≠ 0) (hcomm : Commute T K) :
    ∃ M : Submodule ℂ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      M ∈ Module.End.invtSubmodule T.toLinearMap := by
  obtain ⟨M, hclosed, hbot, htop, hhyper⟩ :=
    exists_proper_nonzero_closed_hyperinvariant_of_commute_isCompactOperator hT hK hK0 hcomm
  exact ⟨M, hclosed, hbot, htop, hhyper T (Commute.refl T)⟩

/-- **Lomonosov's Theorem for polynomially compact powers**: if a non-scalar continuous linear
operator `T : E →L[ℂ] E` on a complex normed space has a nonzero compact power `T ^ n`, then `T`
admits a proper nonzero closed invariant subspace. -/
theorem exists_proper_nonzero_closed_invariant_of_isCompactOperator_pow
    {T : E →L[ℂ] E} (hT : ∀ c : ℂ, T ≠ c • ContinuousLinearMap.id ℂ E)
    {n : ℕ} (hTn : IsCompactOperator (T ^ n)) (hTn0 : T ^ n ≠ 0) :
    ∃ M : Submodule ℂ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      M ∈ Module.End.invtSubmodule T.toLinearMap :=
  exists_proper_nonzero_closed_invariant_of_commute_isCompactOperator hT hTn hTn0
    (Commute.pow_right (Commute.refl T) n)

end LomonosovTheorem

section Witnesses

/-- Positive witness for Lomonosov's Invariant Subspace Theorem on `ℂ × ℂ`: the first-coordinate
projection is non-scalar, nonzero, and compact, and hence satisfies all hypotheses of
`exists_proper_nonzero_closed_hyperinvariant_of_commute_isCompactOperator` with `K = T`. -/
theorem witness_lomonosov_nonScalar_prod :
    ∃ T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ),
      (∀ c : ℂ, T ≠ c • ContinuousLinearMap.id ℂ (ℂ × ℂ)) ∧
      IsCompactOperator T ∧ T ≠ 0 ∧ Commute T T ∧
      ∃ M : Submodule ℂ (ℂ × ℂ), IsClosed (M : Set (ℂ × ℂ)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ S : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ), Commute S T →
          M ∈ Module.End.invtSubmodule S.toLinearMap := by
  let T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)
  have hT_nonscalar : ∀ c : ℂ, T ≠ c • ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
    intro c hc
    have h1 := DFunLike.congr_fun hc (1, 0)
    have h2 := DFunLike.congr_fun hc (0, 1)
    have hc1 : (1 : ℂ) = c := by simpa [T] using congrArg Prod.fst h1
    have hc0 : (0 : ℂ) = c := by simpa [T] using congrArg Prod.snd h2
    exact one_ne_zero (hc1.trans hc0.symm)
  have hT_comp : IsCompactOperator T := isCompactOperator_of_locallyCompactSpace_dom T
  have hT_ne : T ≠ 0 := by
    intro h0
    have := DFunLike.congr_fun h0 (1, 0)
    simpa [T] using congrArg Prod.fst this
  exact ⟨T, hT_nonscalar, hT_comp, hT_ne, Commute.refl T,
    exists_proper_nonzero_closed_hyperinvariant_of_commute_isCompactOperator
      hT_nonscalar hT_comp hT_ne (Commute.refl T)⟩

/-- Sharpness witness on `ℂ`: every scalar operator on the one-dimensional complex space `ℂ`
commutes with the nonzero compact identity operator yet admits no proper nonzero subspace at
all, showing that the non-scalar hypothesis cannot be omitted. -/
theorem witness_lomonosov_scalar_complex :
    ∃ T : ℂ →L[ℂ] ℂ, IsCompactOperator T ∧ T ≠ 0 ∧ Commute T T ∧
      ¬ ∃ M : Submodule ℂ ℂ, M ≠ ⊥ ∧ M ≠ ⊤ := by
  refine ⟨ContinuousLinearMap.id ℂ ℂ, isCompactOperator_of_locallyCompactSpace_dom _,
    fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using DFunLike.congr_fun h 1),
    Commute.refl _, ?_⟩
  rintro ⟨M, hbot, htop⟩
  obtain ⟨z, hzM, hz0⟩ := M.ne_bot_iff.mp hbot
  apply htop
  rw [Submodule.eq_top_iff']
  intro w
  have : w = (w * z⁻¹) • z := by
    simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz0]
  rw [this]
  exact M.smul_mem (w * z⁻¹) hzM

/-- Sharpness witness on `ℂ × ℂ`: the identity operator on the two-dimensional space `ℂ × ℂ`
commutes with the nonzero compact identity operator yet admits no proper nonzero closed
hyperinvariant subspace, showing that the non-scalar hypothesis is essential for hyperinvariance
even in dimension at least two. -/
theorem witness_lomonosov_scalar_prod_no_hyperinvariant :
    ∃ T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ), IsCompactOperator T ∧ T ≠ 0 ∧ Commute T T ∧
      ¬ ∃ M : Submodule ℂ (ℂ × ℂ), IsClosed (M : Set (ℂ × ℂ)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ S : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ), Commute S T →
          M ∈ Module.End.invtSubmodule S.toLinearMap := by
  refine ⟨ContinuousLinearMap.id ℂ (ℂ × ℂ), isCompactOperator_of_locallyCompactSpace_dom _,
    fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
      (by simpa using congrArg Prod.fst (DFunLike.congr_fun h (1, 0))),
    Commute.refl _, ?_⟩
  rintro ⟨M, hclosed, hbot, htop, hhyper⟩
  have htop_trans : (⊤ : Subalgebra ℂ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))).IsTransitive :=
    Subalgebra.isTransitive_top
  rw [Subalgebra.isTransitive_iff_forall_closed_invariant] at htop_trans
  rcases htop_trans M hclosed (fun a ↦ hhyper a.1 (Commute.one_right a.1)) with rfl | rfl
  · exact hbot rfl
  · exact htop rfl

end Witnesses

end ContinuousLinearMap
