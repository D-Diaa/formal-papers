module

public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Courant–Fischer Min–Max Formulas for Singular Values of Compact Operators

For a compact linear operator `T : E →L[𝕜] F` from a Hilbert space `E` to an inner product space
`F`, this module strengthens the general infimum/supremum approximation-number bounds of
`TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax` to exact attained Courant–Fischer
min–max and max–min formulas on unit spheres of subspaces.

## Main declarations

- `IsCompactOperator.exists_norm_eq_one_apply_eq_opNorm`,
  `IsCompactOperator.exists_mem_norm_eq_one_apply_eq_opNorm_subtypeL`,
  `IsCompactOperator.isGreatest_norm_apply_unit_mem`,
  `IsCompactOperator.sSup_norm_apply_unit_mem_eq_opNorm`: a compact operator from a Hilbert space
  attains its operator norm on the unit sphere of any nontrivial closed subspace.
- `ContinuousLinearMap.exists_mem_norm_eq_one_apply_eq_sInf`,
  `ContinuousLinearMap.isLeast_norm_apply_unit_mem`: a bounded operator attains its minimum norm on
  the unit sphere of any nontrivial finite-dimensional subspace.
- `IsCompactOperator.exists_finrank_eq_nnnorm_comp_orthogonal_eq_singularValue`,
  `IsCompactOperator.isLeast_sSup_unit_norm_orthogonal_singularValue`,
  `IsCompactOperator.singularValue_eq_sInf_sSup_orthogonal`: attained Courant–Fischer min–max
  characterization of singular values over `n`-dimensional subspaces and unit vectors in their
  orthogonal complements.
- `IsCompactOperator.exists_finrank_succ_eq_min_unit_norm_eq_singularValue`,
  `IsCompactOperator.isGreatest_sInf_unit_norm_singularValue`,
  `IsCompactOperator.singularValue_eq_sSup_sInf`: attained Courant–Fischer max–min
  characterization of singular values over `(n + 1)`-dimensional subspaces.
-/

public section

open Filter Topology InnerProductSpace
open scoped NNReal InnerProductSpace

namespace ContinuousLinearMap

section Helpers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private theorem norm_sum_smul_orthonormal_sq {ι : Type*} {v : ι → E} (hv : Orthonormal 𝕜 v)
    (s : Finset ι) (a : ι → 𝕜) :
    ‖∑ i ∈ s, a i • v i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  classical
  have hre : ∀ z : 𝕜, RCLike.re (starRingEnd 𝕜 z * z) = ‖z‖ ^ 2 := fun z ↦ by
    rw [RCLike.conj_mul]
    norm_cast
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, map_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hv.1 i]
    simp [hre]
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, hv.inner_eq_zero hji.symm, mul_zero, mul_zero, map_zero]
  · intro hi'
    exact (hi' hi).elim

private theorem exists_subspace_finrank_eq {M : Type*} [AddCommGroup M] [Module 𝕜 M] {k : ℕ}
    (hk : (k : Cardinal) ≤ Module.rank 𝕜 M) :
    ∃ V : Submodule 𝕜 M, FiniteDimensional 𝕜 V ∧ Module.finrank 𝕜 V = k := by
  let b := Module.Basis.ofVectorSpace 𝕜 M
  have hcard : Cardinal.lift (Cardinal.mk (Fin k)) ≤
      Cardinal.lift (Cardinal.mk (Module.Basis.ofVectorSpaceIndex 𝕜 M)) := by
    rw [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_id, b.mk_eq_rank'']
    exact hk
  obtain ⟨f⟩ := Cardinal.lift_mk_le.mp hcard
  let V : Submodule 𝕜 M := Submodule.span 𝕜 (Set.range (b ∘ f))
  have hfin : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  refine ⟨V, hfin, ?_⟩
  rw [finrank_span_eq_card (b.linearIndependent.comp f f.injective), Fintype.card_fin]

private theorem exists_le_finrank_eq (V₀ : Submodule 𝕜 E) [FiniteDimensional 𝕜 V₀] {k : ℕ}
    (hV₀ : Module.finrank 𝕜 V₀ ≤ k) (hk : (k : Cardinal) ≤ Module.rank 𝕜 E) :
    ∃ V : Submodule 𝕜 E, V₀ ≤ V ∧ FiniteDimensional 𝕜 V ∧ Module.finrank 𝕜 V = k := by
  have hcompl : IsCompl V₀ V₀ᗮ := V₀.isCompl_orthogonal
  have hrank_add : Module.rank 𝕜 V₀ + Module.rank 𝕜 V₀ᗮ = Module.rank 𝕜 E := by
    have h := Submodule.rank_sup_add_rank_inf_eq V₀ V₀ᗮ
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, rank_top, rank_bot, add_zero] at h
    exact h.symm
  have hrank_orth : ((k - Module.finrank 𝕜 V₀ : ℕ) : Cardinal) ≤ Module.rank 𝕜 V₀ᗮ := by
    by_contra hlt
    push Not at hlt
    have hfin_orth : Module.rank 𝕜 V₀ᗮ < Cardinal.aleph0 :=
      hlt.trans (Cardinal.natCast_lt_aleph0)
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin_orth
    rw [hm, Nat.cast_lt] at hlt
    have hlt_total : Module.rank 𝕜 E < (k : Cardinal) := by
      rw [← hrank_add, ← Module.finrank_eq_rank, hm, ← Nat.cast_add, Nat.cast_lt]
      omega
    exact hk.not_gt hlt_total
  obtain ⟨U, hU_fin, hU_dim⟩ := exists_subspace_finrank_eq (𝕜 := 𝕜) hrank_orth
  let U' : Submodule 𝕜 E := U.map V₀ᗮ.subtype
  have hU'_le : U' ≤ V₀ᗮ := Submodule.map_subtype_le V₀ᗮ U
  have hU'_fin : FiniteDimensional 𝕜 U' := Module.Finite.map U V₀ᗮ.subtype
  have hU'_dim : Module.finrank 𝕜 U' = k - Module.finrank 𝕜 V₀ := by
    rw [Submodule.finrank_map_subtype_eq V₀ᗮ U, hU_dim]
  have hdisj : Disjoint V₀ U' := hcompl.disjoint.mono_right hU'_le
  refine ⟨V₀ ⊔ U', le_sup_left, inferInstance, ?_⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq V₀ U'
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim
  omega

private theorem orthogonal_ne_bot_of_rank_lt {V : Submodule 𝕜 E} [FiniteDimensional 𝕜 V]
    (hV : Module.rank 𝕜 V < Module.rank 𝕜 E) : Vᗮ ≠ ⊥ := by
  intro hbot
  have htop : V = ⊤ := (Submodule.orthogonal_eq_bot_iff (K := V)).mp hbot
  rw [htop, rank_top] at hV
  exact lt_irrefl _ hV

private theorem svd_apply_right_vec {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {T : E →L[𝕜] F} {e : ι → E} {f : ι → F} {σ : ι → ℝ}
    (he : Orthonormal 𝕜 e)
    (hsum : HasSum (fun i ↦ (σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) T) (j : ι) :
    T (e j) = (σ j : 𝕜) • f j := by
  classical
  have happ : HasSum (fun i ↦ ((σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) (e j)) (T (e j)) :=
    hsum.mapL (ContinuousLinearMap.apply 𝕜 F (e j))
  refine happ.unique ?_
  convert hasSum_ite_eq j ((σ j : 𝕜) • f j) with i
  by_cases hij : i = j
  · subst hij
    simp [rankOne_apply, inner_self_eq_norm_sq_to_K, he.1 i]
  · simp [hij, rankOne_apply, he.inner_eq_zero hij]

private theorem svd_norm_apply_le_on_orthogonal {F ι : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {T : E →L[𝕜] F} {e : ι → E} {f : ι → F} {σ : ι → ℝ}
    (he : Orthonormal 𝕜 e) (hf : Orthonormal 𝕜 f) (hσ₀ : ∀ i, 0 ≤ σ i)
    (hsum : HasSum (fun i ↦ (σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) T)
    {s : Finset ι} {c : ℝ} (hc : 0 ≤ c) (hσ : ∀ i ∉ s, σ i ≤ c)
    {x : E} (hx : x ∈ (Submodule.span 𝕜 (e '' (s : Set ι)))ᗮ) :
    ‖T x‖ ≤ c * ‖x‖ := by
  have hx_zero : ∀ i ∈ s, ⟪e i, x⟫_𝕜 = 0 := fun i hi ↦
    (Submodule.mem_orthogonal _ _).mp hx (e i)
      (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
  have happ : HasSum (fun i ↦ ((σ i : 𝕜) * ⟪e i, x⟫_𝕜) • f i) (T x) :=
    (hsum.mapL (ContinuousLinearMap.apply 𝕜 F x)).congr_fun fun i ↦ by
      simp [rankOne_apply, smul_smul]
  have hlim : Tendsto (fun t : Finset ι ↦ ‖∑ i ∈ t, ((σ i : 𝕜) * ⟪e i, x⟫_𝕜) • f i‖ ^ 2)
      atTop (𝓝 (‖T x‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto (T x)).comp happ
  have hbound : ∀ t : Finset ι,
      ‖∑ i ∈ t, ((σ i : 𝕜) * ⟪e i, x⟫_𝕜) • f i‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := fun t ↦ by
    rw [norm_sum_smul_orthonormal_sq hf t]
    have hterm : ∀ i ∈ t, ‖(σ i : 𝕜) * ⟪e i, x⟫_𝕜‖ ^ 2 ≤ c ^ 2 * ‖⟪e i, x⟫_𝕜‖ ^ 2 := by
      intro i _
      by_cases his : i ∈ s
      · simp [hx_zero i his]
      · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hσ₀ i), mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hσ₀ i) (hσ i his) 2) (sq_nonneg _)
    calc ∑ i ∈ t, ‖(σ i : 𝕜) * ⟪e i, x⟫_𝕜‖ ^ 2
        ≤ ∑ i ∈ t, c ^ 2 * ‖⟪e i, x⟫_𝕜‖ ^ 2 := Finset.sum_le_sum hterm
      _ = c ^ 2 * ∑ i ∈ t, ‖⟪e i, x⟫_𝕜‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ c ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (he.sum_inner_products_le x) (sq_nonneg c)
      _ = (c * ‖x‖) ^ 2 := (mul_pow c ‖x‖ 2).symm
  have hsq : ‖T x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := le_of_tendsto hlim (Eventually.of_forall hbound)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

private theorem svd_le_norm_apply_on_span {F ι : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {T : E →L[𝕜] F} {e : ι → E} {f : ι → F} {σ : ι → ℝ}
    (he : Orthonormal 𝕜 e) (hf : Orthonormal 𝕜 f) (hσ₀ : ∀ i, 0 ≤ σ i)
    (hsum : HasSum (fun i ↦ (σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) T)
    {s : Finset ι} {c : ℝ} (hc : 0 ≤ c) (hσ : ∀ i ∈ s, c ≤ σ i)
    {x : E} (hx : x ∈ Submodule.span 𝕜 (e '' (s : Set ι))) :
    c * ‖x‖ ≤ ‖T x‖ := by
  classical
  have hx_repr : x = ∑ i ∈ s, ⟪e i, x⟫_𝕜 • e i := by
    have hsub : Submodule.span 𝕜 (e '' (s : Set ι)) ≤
        LinearMap.ker (LinearMap.id - ∑ i ∈ s, (innerₛₗ 𝕜 (e i)).smulRight (e i)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.sum_apply, Finset.sum_eq_single j]
      · simp [inner_self_eq_norm_sq_to_K, he.1 j]
      · intro i _ hij
        simp [he.inner_eq_zero hij]
      · intro hj'
        exact (hj' (Finset.mem_coe.mp hj)).elim
    have h0 := hsub hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
      sub_eq_zero] at h0
    simpa using h0
  have hTx : T x = ∑ i ∈ s, (⟪e i, x⟫_𝕜 * (σ i : 𝕜)) • f i := by
    conv_lhs => rw [hx_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, svd_apply_right_vec he hsum i, smul_smul]
  have hsq : (c * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [mul_pow, hTx, norm_sum_smul_orthonormal_sq hf s]
    conv_lhs => rw [hx_repr]
    rw [norm_sum_smul_orthonormal_sq he s, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hσ₀ i), mul_pow, mul_comm (‖⟪e i, x⟫_𝕜‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc (hσ i hi) 2) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq

end Helpers

section NormAttainment

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Norm attainment for compact operators.** A compact operator from a nontrivial Hilbert space
attains its operator norm at a unit vector. -/
theorem _root_.IsCompactOperator.exists_norm_eq_one_apply_eq_opNorm [CompleteSpace E] [Nontrivial E]
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) :
    ∃ x : E, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  by_cases hT0 : T = 0
  · subst hT0
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine ⟨((‖v‖⁻¹ : ℝ) : 𝕜) • v, ?_, by simp⟩
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_null, hsum, hsing⟩ :=
    hT.exists_orthonormal_hasSum_rankOne
  have hpos : 0 < TauCeti.decreasingRearrangement σ 0 := by
    rw [← hsing 0, singularValue_zero, coe_nnNorm]
    exact norm_pos_iff.mpr hT0
  obtain ⟨i₀, hi₀⟩ := TauCeti.exists_eq_decreasingRearrangement hσ_null hpos
  refine ⟨e i₀, he.1 i₀, ?_⟩
  rw [svd_apply_right_vec he hsum i₀, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (hσ_pos i₀).le, hf.1 i₀, mul_one, hi₀, ← hsing 0, singularValue_zero, coe_nnNorm]

/-- A compact operator from an inner product space attains its restricted operator norm on the unit
sphere of any nontrivial complete subspace. -/
theorem _root_.IsCompactOperator.exists_mem_norm_eq_one_apply_eq_opNorm_subtypeL
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) {K : Submodule 𝕜 E} [CompleteSpace K]
    (hK : K ≠ ⊥) :
    ∃ x ∈ K, ‖x‖ = 1 ∧ ‖T x‖ = ‖T ∘L K.subtypeL‖ := by
  have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK
  have hTK : IsCompactOperator (T ∘L K.subtypeL) := hT.comp_clm K.subtypeL
  obtain ⟨u, hu_norm, hu_eq⟩ := hTK.exists_norm_eq_one_apply_eq_opNorm
  exact ⟨u.1, u.2, hu_norm, hu_eq⟩

/-- On any nontrivial complete subspace `K`, the operator norm `‖T ∘L K.subtypeL‖` of a compact
operator `T` is the maximum of `‖T x‖` over unit vectors `x ∈ K`. -/
theorem _root_.IsCompactOperator.isGreatest_norm_apply_unit_mem
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) {K : Submodule 𝕜 E} [CompleteSpace K]
    (hK : K ≠ ⊥) :
    IsGreatest {r : ℝ | ∃ x ∈ K, ‖x‖ = 1 ∧ ‖T x‖ = r} ‖T ∘L K.subtypeL‖ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hxK, hx1, hx_eq⟩ := hT.exists_mem_norm_eq_one_apply_eq_opNorm_subtypeL hK
    exact ⟨x, hxK, hx1, hx_eq⟩
  · rintro r ⟨x, hxK, hx1, rfl⟩
    have hle := (T ∘L K.subtypeL).le_opNorm ⟨x, hxK⟩
    simpa [hx1] using hle

/-- On any nontrivial complete subspace `K`, the supremum of `‖T x‖` over unit vectors `x ∈ K`
equals `‖T ∘L K.subtypeL‖` for every compact operator `T`. -/
theorem _root_.IsCompactOperator.sSup_norm_apply_unit_mem_eq_opNorm
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) {K : Submodule 𝕜 E} [CompleteSpace K]
    (hK : K ≠ ⊥) :
    sSup {r : ℝ | ∃ x ∈ K, ‖x‖ = 1 ∧ ‖T x‖ = r} = ‖T ∘L K.subtypeL‖ :=
  (hT.isGreatest_norm_apply_unit_mem hK).csSup_eq

end NormAttainment

section FiniteDimMin

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Every bounded linear map attains its minimum norm on the unit sphere of any nontrivial
finite-dimensional subspace. -/
theorem exists_mem_norm_eq_one_apply_eq_sInf (T : E →L[𝕜] F) {W : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 W] (hW : W ≠ ⊥) :
    ∃ x ∈ W, ‖x‖ = 1 ∧ ∀ y ∈ W, ‖y‖ = 1 → ‖T x‖ ≤ ‖T y‖ := by
  have hcomp : IsCompact (Metric.sphere (0 : W) 1) := isCompact_sphere (0 : W) 1
  have hne : (Metric.sphere (0 : W) 1).Nonempty := by
    obtain ⟨v, hvW, hv0⟩ : ∃ v ∈ W, v ≠ 0 := by
      by_contra h
      push Not at h
      exact hW (eq_bot_iff.mpr fun v hv ↦ by simp [h v hv])
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    refine ⟨⟨((‖v‖⁻¹ : ℝ) : 𝕜) • v, W.smul_mem _ hvW⟩, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖((‖v‖⁻¹ : ℝ) : 𝕜) • v‖ = 1
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']
  have hcont : ContinuousOn (fun u : W ↦ ‖T u‖) (Metric.sphere (0 : W) 1) :=
    (T.continuous.comp continuous_subtype_val).norm.continuousOn
  obtain ⟨u, hu_mem, hu_min⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨u.1, u.2, by simpa [Metric.mem_sphere, dist_zero_right] using hu_mem, fun y hyW hy1 ↦ ?_⟩
  exact hu_min (show (⟨y, hyW⟩ : W) ∈ Metric.sphere (0 : W) 1 by
    simpa [Metric.mem_sphere, dist_zero_right] using hy1)

/-- The infimum of `‖T x‖` over unit vectors in a nontrivial finite-dimensional subspace `W` is
attained as a minimum (`IsLeast`). -/
theorem isLeast_norm_apply_unit_mem (T : E →L[𝕜] F) {W : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 W] (hW : W ≠ ⊥) :
    IsLeast {r : ℝ | ∃ x ∈ W, ‖x‖ = 1 ∧ ‖T x‖ = r}
      (sInf {r : ℝ | ∃ x ∈ W, ‖x‖ = 1 ∧ ‖T x‖ = r}) := by
  obtain ⟨x, hxW, hx1, hmin⟩ := T.exists_mem_norm_eq_one_apply_eq_sInf hW
  have hleast : IsLeast {r : ℝ | ∃ y ∈ W, ‖y‖ = 1 ∧ ‖T y‖ = r} ‖T x‖ := by
    refine ⟨⟨x, hxW, hx1, rfl⟩, ?_⟩
    rintro r ⟨y, hyW, hy1, rfl⟩
    exact hmin y hyW hy1
  rwa [hleast.csInf_eq]

end FiniteDimMin

section CourantFischer

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem exists_intermediate_finset {ι : Type*} {a b : Finset ι} {m : ℕ}
    (ha : a.card ≤ m) (hb : m ≤ b.card) (hab : a ⊆ b) :
    ∃ s : Finset ι, a ⊆ s ∧ s ⊆ b ∧ s.card = m := by
  classical
  have hdiff : m - a.card ≤ (b \ a).card := by
    rw [Finset.card_sdiff_of_subset hab]
    omega
  obtain ⟨u, hu_sub, hu_card⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint a u := Finset.disjoint_sdiff.mono_right hu_sub
  refine ⟨a ∪ u, Finset.subset_union_left,
    Finset.union_subset hab (hu_sub.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hu_card]
  omega

private theorem card_ge_succ_of_decreasingRearrangement_pos {ι : Type*} {σ : ι → ℝ}
    (hσ_null : Tendsto σ cofinite (𝓝 0)) {n : ℕ} {x : ℝ}
    (hx_eq : x = TauCeti.decreasingRearrangement σ n) (hx_pos : 0 < x)
    (hfin_ge : {i : ι | x ≤ σ i}.Finite) :
    n + 1 ≤ hfin_ge.toFinset.card := by
  classical
  by_contra hlt
  push Not at hlt
  have hfin_half : {i : ι | x / 2 < σ i}.Finite := by
    simpa only [Filter.eventually_cofinite, not_le] using
      hσ_null.eventually_le_const (half_pos hx_pos)
  let t := (hfin_half.toFinset.filter fun i ↦ σ i < x).image σ
  let u := insert (x / 2) t
  have hu_ne : u.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  let b := u.max' hu_ne
  have hb_pos : 0 ≤ b :=
    (half_pos hx_pos).le.trans (Finset.le_max' u _ (Finset.mem_insert_self _ _))
  have hb_lt : b < x := by
    refine (Finset.max'_lt_iff u hu_ne).mpr fun a ha ↦ ?_
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact half_lt_self hx_pos
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hi).2
  have hbound_not : ∀ i ∉ hfin_ge.toFinset, σ i ≤ b := by
    intro i hi
    have hlt_i : σ i < x := by
      simpa [Set.Finite.mem_toFinset] using hi
    by_cases hhalf : x / 2 < σ i
    · exact Finset.le_max' u _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨hfin_half.mem_toFinset.mpr hhalf, hlt_i⟩, rfl⟩))
    · exact (le_of_not_gt hhalf).trans (Finset.le_max' u _ (Finset.mem_insert_self _ _))
  have hrearr_le : TauCeti.decreasingRearrangement σ n ≤ b :=
    TauCeti.decreasingRearrangement_le_of_card_le hb_pos (by omega) hbound_not
  linarith

/-- **Attainment of the orthogonal-tail min–max formula for compact operators.** For a compact
operator `T : E →L[𝕜] F` and `n < rank E`, there exists an `n`-dimensional subspace `V ≤ E` on
whose orthogonal complement `T` has operator norm equal to `T.singularValue n`. -/
theorem _root_.IsCompactOperator.exists_finrank_eq_nnnorm_comp_orthogonal_eq_singularValue
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) {n : ℕ} (hn : (n : Cardinal) < Module.rank 𝕜 E) :
    ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧ Module.finrank 𝕜 V = n ∧
      ‖T ∘L Vᗮ.subtypeL‖₊ = T.singularValue n := by
  classical
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_null, hsum, hsing⟩ :=
    hT.exists_orthonormal_hasSum_rankOne
  have hσ₀ : ∀ i, 0 ≤ σ i := fun i ↦ (hσ_pos i).le
  by_cases h0 : T.singularValue n = 0
  · have hfin_iota : Finite ι := by
      have hfin := TauCeti.finite_setOf_decreasingRearrangement_lt
        hσ_null.bddAbove_range_of_cofinite n
      have hsub : (Set.univ : Set ι) ⊆ {i | TauCeti.decreasingRearrangement σ n < σ i} := by
        intro i _
        rw [Set.mem_ofPred_eq, ← hsing n, h0]
        simpa using hσ_pos i
      exact Set.finite_univ_iff.mp (hfin.subset hsub)
    cases nonempty_fintype ι
    have hcard : Fintype.card ι ≤ n := by
      have hlt : ∀ i ∈ (Finset.univ : Finset ι), TauCeti.decreasingRearrangement σ n < σ i := by
        intro i _
        rw [← hsing n, h0]
        simpa using hσ_pos i
      simpa using TauCeti.card_le_of_forall_decreasingRearrangement_lt
        hσ_null.bddAbove_range_of_cofinite hlt
    let V₀ : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range e)
    have hV₀_fin : FiniteDimensional 𝕜 V₀ := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range e)
    have hV₀_dim : Module.finrank 𝕜 V₀ ≤ n := by
      rw [finrank_span_eq_card he.linearIndependent]
      exact hcard
    obtain ⟨V, hV₀V, hV_fin, hV_dim⟩ := exists_le_finrank_eq V₀ hV₀_dim hn.le
    refine ⟨V, hV_fin, hV_dim, le_antisymm ?_ ?_⟩
    · rw [h0]
      refine le_of_eq (NNReal.coe_injective ?_)
      rw [coe_nnNorm, NNReal.coe_zero]
      refine le_antisymm ?_ (norm_nonneg _)
      refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x ↦ ?_
      rw [zero_mul]
      have hxV₀ : (x : E) ∈ (Submodule.span 𝕜 (e '' ((Finset.univ : Finset ι) : Set ι)))ᗮ := by
        have hEq : e '' ((Finset.univ : Finset ι) : Set ι) = Set.range e := by simp
        rw [hEq]
        exact Submodule.orthogonal_le hV₀V x.2
      simpa using svd_norm_apply_le_on_orthogonal he hf hσ₀ hsum (s := Finset.univ)
        (c := 0) le_rfl (fun i hi ↦ (hi (Finset.mem_univ i)).elim) hxV₀
    · exact T.singularValue_le_nnnorm_comp_orthogonal (by rw [← Module.finrank_eq_rank, hV_dim])
  · have hpos : (0 : ℝ) < (T.singularValue n : ℝ) := by
      exact_mod_cast pos_iff_ne_zero.mpr h0
    have hfin_gt : {i : ι | (T.singularValue n : ℝ) < σ i}.Finite := by
      rw [hsing n]
      exact TauCeti.finite_setOf_decreasingRearrangement_lt hσ_null.bddAbove_range_of_cofinite n
    have hfin_ge : {i : ι | (T.singularValue n : ℝ) ≤ σ i}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using hσ_null.eventually_lt_const hpos
    have hcard_gt : hfin_gt.toFinset.card ≤ n := by
      refine TauCeti.card_le_of_forall_decreasingRearrangement_lt
        hσ_null.bddAbove_range_of_cofinite fun i hi ↦ ?_
      rw [← hsing n]
      exact hfin_gt.mem_toFinset.mp hi
    have hcard_ge : n + 1 ≤ hfin_ge.toFinset.card :=
      card_ge_succ_of_decreasingRearrangement_pos hσ_null (hsing n) hpos hfin_ge
    have hsub : hfin_gt.toFinset ⊆ hfin_ge.toFinset := fun i hi ↦
      hfin_ge.mem_toFinset.mpr (show (T.singularValue n : ℝ) ≤ σ i from
        le_of_lt (hfin_gt.mem_toFinset.mp hi))
    obtain ⟨s, hgt_s, hs_ge, hs_card⟩ :=
      exists_intermediate_finset hcard_gt (by omega : n ≤ hfin_ge.toFinset.card) hsub
    let V : Submodule 𝕜 E := Submodule.span 𝕜 (e '' (s : Set ι))
    have hV_fin : FiniteDimensional 𝕜 V :=
      FiniteDimensional.span_of_finite 𝕜 (s.finite_toSet.image e)
    have hV_dim : Module.finrank 𝕜 V = n := by
      have hEq : e '' (s : Set ι) = Set.range (e ∘ (Subtype.val : s → ι)) := by
        ext y
        simp
      rw [show V = Submodule.span 𝕜 (Set.range (e ∘ (Subtype.val : s → ι))) by simp [V, hEq]]
      rw [finrank_span_eq_card (he.linearIndependent.comp _ Subtype.val_injective),
        Fintype.card_coe, hs_card]
    refine ⟨V, hV_fin, hV_dim, le_antisymm ?_ ?_⟩
    · refine NNReal.coe_le_coe.mp ?_
      rw [coe_nnNorm]
      refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun x ↦ ?_
      refine svd_norm_apply_le_on_orthogonal he hf hσ₀ hsum (s := s)
        (c := (T.singularValue n : ℝ)) (NNReal.coe_nonneg _) (fun i hi ↦ ?_) x.2
      by_contra hlt_i
      push Not at hlt_i
      exact hi (hgt_s (hfin_gt.mem_toFinset.mpr hlt_i))
    · exact T.singularValue_le_nnnorm_comp_orthogonal (by rw [← Module.finrank_eq_rank, hV_dim])

/-- **Courant–Fischer min–max characterization (attained minimum).** For a compact operator
`T : E →L[𝕜] F` and `n < rank E`, the `n`-th singular value is the least value of
`max {‖T x‖ | x ∈ Vᗮ, ‖x‖ = 1}` over all `n`-dimensional subspaces `V ≤ E`. -/
theorem _root_.IsCompactOperator.isLeast_sSup_unit_norm_orthogonal_singularValue
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) {n : ℕ} (hn : (n : Cardinal) < Module.rank 𝕜 E) :
    IsLeast
      {c : ℝ | ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧ Module.finrank 𝕜 V = n ∧
        c = sSup {r : ℝ | ∃ x ∈ Vᗮ, ‖x‖ = 1 ∧ ‖T x‖ = r}}
      (T.singularValue n : ℝ) := by
  constructor
  · obtain ⟨V, hV_fin, hV_dim, hV_eq⟩ :=
      hT.exists_finrank_eq_nnnorm_comp_orthogonal_eq_singularValue hn
    have hV_orth_ne : Vᗮ ≠ ⊥ := orthogonal_ne_bot_of_rank_lt (by
      rwa [← Module.finrank_eq_rank, hV_dim])
    refine ⟨V, hV_fin, hV_dim, ?_⟩
    rw [hT.sSup_norm_apply_unit_mem_eq_opNorm hV_orth_ne, ← coe_nnNorm, hV_eq]
  · rintro c ⟨V, hV_fin, hV_dim, rfl⟩
    have hV_orth_ne : Vᗮ ≠ ⊥ := orthogonal_ne_bot_of_rank_lt (by
      rwa [← Module.finrank_eq_rank, hV_dim])
    rw [hT.sSup_norm_apply_unit_mem_eq_opNorm hV_orth_ne, ← coe_nnNorm]
    exact_mod_cast T.singularValue_le_nnnorm_comp_orthogonal
      (by rw [← Module.finrank_eq_rank, hV_dim])

/-- **Courant–Fischer min–max formula.** For a compact operator `T : E →L[𝕜] F` and `n < rank E`,
`(T.singularValue n : ℝ)` equals the infimum over `n`-dimensional subspaces `V` of the supremum
of `‖T x‖` over unit vectors `x ∈ Vᗮ` (with both extrema attained). -/
theorem _root_.IsCompactOperator.singularValue_eq_sInf_sSup_orthogonal
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) {n : ℕ} (hn : (n : Cardinal) < Module.rank 𝕜 E) :
    (T.singularValue n : ℝ) =
      sInf {c : ℝ | ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧ Module.finrank 𝕜 V = n ∧
        c = sSup {r : ℝ | ∃ x ∈ Vᗮ, ‖x‖ = 1 ∧ ‖T x‖ = r}} :=
  (hT.isLeast_sSup_unit_norm_orthogonal_singularValue hn).csInf_eq.symm

/-- **Attainment of the max–min formula for compact operators.** For a compact operator
`T : E →L[𝕜] F` and `n < rank E`, there exists an `(n + 1)`-dimensional subspace `W ≤ E` on which
`T` is `(T.singularValue n)`-coercive on unit vectors and attains `T.singularValue n` at a unit
vector in `W`. -/
theorem _root_.IsCompactOperator.exists_finrank_succ_eq_min_unit_norm_eq_singularValue
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) {n : ℕ} (hn : (n : Cardinal) < Module.rank 𝕜 E) :
    ∃ W : Submodule 𝕜 E, FiniteDimensional 𝕜 W ∧ Module.finrank 𝕜 W = n + 1 ∧
      (∀ x ∈ W, ‖x‖ = 1 → (T.singularValue n : ℝ) ≤ ‖T x‖) ∧
      (∃ x ∈ W, ‖x‖ = 1 ∧ ‖T x‖ = (T.singularValue n : ℝ)) := by
  classical
  have hn1 : ((n + 1 : ℕ) : Cardinal) ≤ Module.rank 𝕜 E := by
    rcases lt_or_ge (Module.rank 𝕜 E) Cardinal.aleph0 with hfin | hinf
    · obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin
      rw [hm, Nat.cast_lt] at hn
      rw [hm, Nat.cast_le]
      omega
    · exact Cardinal.natCast_lt_aleph0.le.trans hinf
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_null, hsum, hsing⟩ :=
    hT.exists_orthonormal_hasSum_rankOne
  have hσ₀ : ∀ i, 0 ≤ σ i := fun i ↦ (hσ_pos i).le
  by_cases h0 : T.singularValue n = 0
  · have hfin_iota : Finite ι := by
      have hfin := TauCeti.finite_setOf_decreasingRearrangement_lt
        hσ_null.bddAbove_range_of_cofinite n
      have hsub : (Set.univ : Set ι) ⊆ {i | TauCeti.decreasingRearrangement σ n < σ i} := by
        intro i _
        rw [Set.mem_ofPred_eq, ← hsing n, h0]
        simpa using hσ_pos i
      exact Set.finite_univ_iff.mp (hfin.subset hsub)
    cases nonempty_fintype ι
    have hcard : Fintype.card ι ≤ n := by
      have hlt : ∀ i ∈ (Finset.univ : Finset ι), TauCeti.decreasingRearrangement σ n < σ i := by
        intro i _
        rw [← hsing n, h0]
        simpa using hσ_pos i
      simpa using TauCeti.card_le_of_forall_decreasingRearrangement_lt
        hσ_null.bddAbove_range_of_cofinite hlt
    let V₀ : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range e)
    have hV₀_fin : FiniteDimensional 𝕜 V₀ := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range e)
    have hV₀_orth_ne : V₀ᗮ ≠ ⊥ := orthogonal_ne_bot_of_rank_lt <| by
      rw [← Module.finrank_eq_rank, finrank_span_eq_card he.linearIndependent]
      exact (Nat.cast_le.mpr hcard).trans_lt hn
    obtain ⟨v, hv_orth, hv0⟩ : ∃ v ∈ V₀ᗮ, v ≠ 0 := by
      by_contra h
      push Not at h
      exact hV₀_orth_ne (eq_bot_iff.mpr fun v hv ↦ by simp [h v hv])
    have hpos_v : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let u : E := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
    have hu_orth : u ∈ V₀ᗮ := V₀ᗮ.smul_mem _ hv_orth
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hpos_v.ne']
    have hu_ker : ‖T u‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      have hxV₀ : u ∈ (Submodule.span 𝕜 (e '' ((Finset.univ : Finset ι) : Set ι)))ᗮ := by
        simpa [V₀] using hu_orth
      simpa using svd_norm_apply_le_on_orthogonal he hf hσ₀ hsum (s := Finset.univ)
        (c := 0) le_rfl (fun i hi ↦ (hi (Finset.mem_univ i)).elim) hxV₀
    let W₀ : Submodule 𝕜 E := Submodule.span 𝕜 {u}
    have hW₀_fin : FiniteDimensional 𝕜 W₀ :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton u)
    have hW₀_dim : Module.finrank 𝕜 W₀ = 1 :=
      finrank_span_singleton (norm_pos_iff.mp (by rw [hu_norm]; norm_num))
    obtain ⟨W, hW₀W, hW_fin, hW_dim⟩ := exists_le_finrank_eq W₀ (by omega) hn1
    refine ⟨W, hW_fin, hW_dim, fun x _ _ ↦ by simp [h0],
      ⟨u, hW₀W (Submodule.subset_span (Set.mem_singleton u)), hu_norm, by simp [h0, hu_ker]⟩⟩
  · have hpos : (0 : ℝ) < (T.singularValue n : ℝ) := by
      exact_mod_cast pos_iff_ne_zero.mpr h0
    have hrearr_pos : 0 < TauCeti.decreasingRearrangement σ n := by
      rwa [← hsing n]
    obtain ⟨i₀, hi₀⟩ := TauCeti.exists_eq_decreasingRearrangement hσ_null hrearr_pos
    rw [← hsing n] at hi₀
    have hfin_gt : {i : ι | (T.singularValue n : ℝ) < σ i}.Finite := by
      rw [hsing n]
      exact TauCeti.finite_setOf_decreasingRearrangement_lt hσ_null.bddAbove_range_of_cofinite n
    have hfin_ge : {i : ι | (T.singularValue n : ℝ) ≤ σ i}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using hσ_null.eventually_lt_const hpos
    have hi₀_ge : i₀ ∈ hfin_ge.toFinset := hfin_ge.mem_toFinset.mpr hi₀.ge
    have hi₀_not_gt : i₀ ∉ hfin_gt.toFinset := by
      simp [Set.Finite.mem_toFinset, hi₀]
    have hcard_gt : hfin_gt.toFinset.card ≤ n := by
      refine TauCeti.card_le_of_forall_decreasingRearrangement_lt
        hσ_null.bddAbove_range_of_cofinite fun i hi ↦ ?_
      rw [← hsing n]
      exact hfin_gt.mem_toFinset.mp hi
    have hcard_ge : n + 1 ≤ hfin_ge.toFinset.card :=
      card_ge_succ_of_decreasingRearrangement_pos hσ_null (hsing n) hpos hfin_ge
    have hsub : insert i₀ hfin_gt.toFinset ⊆ hfin_ge.toFinset := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hi₀_ge
      · exact hfin_ge.mem_toFinset.mpr (show (T.singularValue n : ℝ) ≤ σ i from
          le_of_lt (hfin_gt.mem_toFinset.mp hi))
    have hcard_ins : (insert i₀ hfin_gt.toFinset).card ≤ n + 1 := by
      rw [Finset.card_insert_of_notMem hi₀_not_gt]
      omega
    obtain ⟨s, hins_s, hs_ge, hs_card⟩ :=
      exists_intermediate_finset hcard_ins hcard_ge hsub
    let W : Submodule 𝕜 E := Submodule.span 𝕜 (e '' (s : Set ι))
    have hW_fin : FiniteDimensional 𝕜 W :=
      FiniteDimensional.span_of_finite 𝕜 (s.finite_toSet.image e)
    have hW_dim : Module.finrank 𝕜 W = n + 1 := by
      have hEq : e '' (s : Set ι) = Set.range (e ∘ (Subtype.val : s → ι)) := by
        ext y
        simp
      rw [show W = Submodule.span 𝕜 (Set.range (e ∘ (Subtype.val : s → ι))) by simp [W, hEq]]
      rw [finrank_span_eq_card (he.linearIndependent.comp _ Subtype.val_injective),
        Fintype.card_coe, hs_card]
    refine ⟨W, hW_fin, hW_dim, fun x hxW hx1 ↦ ?_, ?_⟩
    · have hle := svd_le_norm_apply_on_span he hf hσ₀ hsum (s := s)
        (c := (T.singularValue n : ℝ)) (NNReal.coe_nonneg _)
        (fun i hi ↦ hfin_ge.mem_toFinset.mp (hs_ge hi)) hxW
      simpa [hx1] using hle
    · refine ⟨e i₀, Submodule.subset_span ⟨i₀,
        Finset.mem_coe.mpr (hins_s (Finset.mem_insert_self _ _)), rfl⟩, he.1 i₀, ?_⟩
      rw [svd_apply_right_vec he hsum i₀, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (hσ_pos i₀).le, hf.1 i₀, mul_one, hi₀]

/-- **Courant–Fischer max–min characterization (attained maximum).** For a compact operator
`T : E →L[𝕜] F` and `n < rank E`, the `n`-th singular value is the greatest value of
`min {‖T x‖ | x ∈ W, ‖x‖ = 1}` over all `(n + 1)`-dimensional subspaces `W ≤ E`. -/
theorem _root_.IsCompactOperator.isGreatest_sInf_unit_norm_singularValue
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) {n : ℕ} (hn : (n : Cardinal) < Module.rank 𝕜 E) :
    IsGreatest
      {c : ℝ | ∃ W : Submodule 𝕜 E, FiniteDimensional 𝕜 W ∧ Module.finrank 𝕜 W = n + 1 ∧
        c = sInf {r : ℝ | ∃ x ∈ W, ‖x‖ = 1 ∧ ‖T x‖ = r}}
      (T.singularValue n : ℝ) := by
  constructor
  · obtain ⟨W, hW_fin, hW_dim, hW_ge, x₀, hx₀W, hx₀1, hx₀_eq⟩ :=
      hT.exists_finrank_succ_eq_min_unit_norm_eq_singularValue hn
    refine ⟨W, hW_fin, hW_dim, ?_⟩
    have hleast : IsLeast {r : ℝ | ∃ x ∈ W, ‖x‖ = 1 ∧ ‖T x‖ = r} (T.singularValue n : ℝ) := by
      refine ⟨⟨x₀, hx₀W, hx₀1, hx₀_eq⟩, ?_⟩
      rintro r ⟨x, hxW, hx1, rfl⟩
      exact hW_ge x hxW hx1
    exact hleast.csInf_eq.symm
  · rintro c ⟨W, hW_fin, hW_dim, rfl⟩
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hW_dim
      omega
    have hleast := T.isLeast_norm_apply_unit_mem hW_ne
    refine T.le_singularValue_of_lt_rank_of_unit_norm (V := W) ?_ fun x hxW hx1 ↦ ?_
    · rw [← Module.finrank_eq_rank, hW_dim]
      exact_mod_cast Nat.lt_succ_self n
    · exact hleast.2 ⟨x, hxW, hx1, rfl⟩

/-- **Courant–Fischer max–min formula.** For a compact operator `T : E →L[𝕜] F` and `n < rank E`,
`(T.singularValue n : ℝ)` equals the supremum over `(n + 1)`-dimensional subspaces `W` of the
infimum of `‖T x‖` over unit vectors `x ∈ W` (with both extrema attained). -/
theorem _root_.IsCompactOperator.singularValue_eq_sSup_sInf
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) {n : ℕ} (hn : (n : Cardinal) < Module.rank 𝕜 E) :
    (T.singularValue n : ℝ) =
      sSup {c : ℝ | ∃ W : Submodule 𝕜 E, FiniteDimensional 𝕜 W ∧ Module.finrank 𝕜 W = n + 1 ∧
        c = sInf {r : ℝ | ∃ x ∈ W, ‖x‖ = 1 ∧ ‖T x‖ = r}} :=
  (hT.isGreatest_sInf_unit_norm_singularValue hn).csSup_eq.symm

end CourantFischer

end ContinuousLinearMap
