module

public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Rota Universal Operators and Caradus' Criterion

This module develops Rota's notion of universal bounded linear operators on complex normed and
inner product spaces together with Caradus' (1969) sufficient criterion for universality.

An operator `U : H →L[ℂ] H` on a complex normed space is **Rota universal**
(`ContinuousLinearMap.IsRotaUniversal`) if every nonzero bounded operator `T : H →L[ℂ] H` is
similar, up to a nonzero complex scalar multiple, to the restriction of `U` to some closed
`U`-invariant subspace `M ⊆ H`. We establish invariance of Rota universality under nonzero scalar
multiplication and continuous linear similarity, together with elementary obstructions showing that
`0` (on any nontrivial space) and `1` (on any space admitting two nonzero orthogonal vectors, in
particular on every infinite-dimensional Hilbert space) are never Rota universal.

Using the reduced right Douglas factor (`ContinuousLinearMap.rightFactorThru`), every surjective
bounded operator `U` on a complete Hilbert space admits a bounded right inverse `R` mapping into
`U.kerᗮ`. When `U.ker` contains an isometric copy `V : H →ₗᵢ[ℂ] U.ker` of `H`, the norm-convergent
Neumann-type intertwining series `∑' n, R ^ n * V₀ * (ω • T) ^ n` (for a sufficiently small nonzero
scalar `ω`) realizes every operator `T : H →L[ℂ] H` as a scalar multiple of `U` restricted to a
closed invariant subspace (Caradus' general isometry criterion). On a separable Hilbert space,
infinite-dimensionality of `U.ker` (in particular, the presence of an infinite orthogonal sequence
of nonzero kernel vectors) produces such an isometry `V`, yielding the classical form of Caradus'
criterion. Finally, on `ℓ²(ℕ × ℕ, ℂ)`, we show that the infinite-multiplicity backward shift
`infMultBackwardShift` is Rota universal, whereas the zero and identity operators are not.

## Main declarations

* `ContinuousLinearMap.IsRotaUniversal`, `ContinuousLinearMap.isRotaUniversal_def`,
  `ContinuousLinearMap.isRotaUniversal_iff`: definition and defining equivalences for Rota
  universality of bounded operators on complex normed spaces.
* `ContinuousLinearMap.IsRotaUniversal.smul_of_ne_zero`,
  `ContinuousLinearMap.isRotaUniversal_smul_iff`,
  `ContinuousLinearMap.IsRotaUniversal.conj`,
  `ContinuousLinearMap.isRotaUniversal_conj_iff`: invariance of Rota universality under nonzero
  scalar multiples and continuous linear similarity.
* `ContinuousLinearMap.not_isRotaUniversal_zero`,
  `ContinuousLinearMap.not_isRotaUniversal_one_of_orthogonal`,
  `ContinuousLinearMap.not_isRotaUniversal_one_of_infiniteDimensional`: obstructions to Rota
  universality for `0` and `1`.
* `ContinuousLinearMap.exists_rightInverse_range_le_ker_orthogonal`: every surjective bounded
  operator on a complete Hilbert space admits a bounded right inverse with range in `U.kerᗮ`.
* `ContinuousLinearMap.isRotaUniversal_all_of_surjective_of_isometry_ker`,
  `ContinuousLinearMap.isRotaUniversal_of_surjective_of_isometry_ker`: Caradus' criterion in
  general linear-isometry form (including the `T = 0` realization).
* `ContinuousLinearMap.caradus_isRotaUniversal`,
  `ContinuousLinearMap.isRotaUniversal_of_surjective_of_infinite_orthogonal_ker`: classical
  Caradus criterion on separable Hilbert spaces with infinite-dimensional kernel.
* `ContinuousLinearMap.infMultBackwardShift`,
  `ContinuousLinearMap.infMultBackwardShift_def`,
  `ContinuousLinearMap.infMultBackwardShift_apply`,
  `ContinuousLinearMap.isRotaUniversal_infMultBackwardShift`,
  `ContinuousLinearMap.not_isRotaUniversal_zero_lpNatProd`,
  `ContinuousLinearMap.not_isRotaUniversal_one_lpNatProd`: the infinite-multiplicity backward
  shift, zero operator, and identity operator on `lp (fun _ : ℕ × ℕ ↦ ℂ) 2`.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace

namespace ContinuousLinearMap

/-! ### Definition, Invariance, and Elementary Obstructions -/

section Basic

variable {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup H'] [NormedSpace ℂ H']

/-- A bounded linear operator `U : H →L[ℂ] H` on a complex normed space is **Rota universal**
if every nonzero operator `T : H →L[ℂ] H` is similar, up to a nonzero complex scalar `ω`, to the
restriction of `U` to a closed `U`-invariant subspace `M ⊆ H`. -/
def IsRotaUniversal (U : H →L[ℂ] H) : Prop :=
  ∀ T : H →L[ℂ] H, T ≠ 0 →
    ∃ (M : Submodule ℂ H), IsClosed (M : Set H) ∧ (∀ x ∈ M, U x ∈ M) ∧
      ∃ (ω : ℂ), ω ≠ 0 ∧ ∃ (A : H ≃L[ℂ] M), ∀ x : H, U (A x) = ω • (A (T x) : H)

theorem isRotaUniversal_def (U : H →L[ℂ] H) :
    U.IsRotaUniversal =
      (∀ T : H →L[ℂ] H, T ≠ 0 →
        ∃ (M : Submodule ℂ H), IsClosed (M : Set H) ∧ (∀ x ∈ M, U x ∈ M) ∧
          ∃ (ω : ℂ), ω ≠ 0 ∧ ∃ (A : H ≃L[ℂ] M), ∀ x : H, U (A x) = ω • (A (T x) : H)) := by
  rfl

theorem isRotaUniversal_iff (U : H →L[ℂ] H) :
    U.IsRotaUniversal ↔
      ∀ T : H →L[ℂ] H, T ≠ 0 →
        ∃ (M : Submodule ℂ H), IsClosed (M : Set H) ∧ (∀ x ∈ M, U x ∈ M) ∧
          ∃ (ω : ℂ), ω ≠ 0 ∧ ∃ (A : H ≃L[ℂ] M), ∀ x : H, U (A x) = ω • (A (T x) : H) := by
  rfl

/-- Rota universality is preserved under scaling by any nonzero complex scalar. -/
theorem IsRotaUniversal.smul_of_ne_zero {U : H →L[ℂ] H} (hU : U.IsRotaUniversal)
    {c : ℂ} (hc : c ≠ 0) : (c • U).IsRotaUniversal := by
  intro T hT
  obtain ⟨M, hMclosed, hMinv, ω, hω, A, hA⟩ := hU T hT
  refine ⟨M, hMclosed, fun x hx ↦ M.smul_mem c (hMinv x hx), c * ω, mul_ne_zero hc hω, A,
    fun x ↦ ?_⟩
  rw [smul_apply, hA x, smul_smul]

/-- For a nonzero complex scalar `c`, `c • U` is Rota universal if and only if `U` is. -/
theorem isRotaUniversal_smul_iff {U : H →L[ℂ] H} {c : ℂ} (hc : c ≠ 0) :
    (c • U).IsRotaUniversal ↔ U.IsRotaUniversal :=
  ⟨fun h ↦ by simpa only [inv_smul_smul₀ hc] using h.smul_of_ne_zero (inv_ne_zero hc),
    fun h ↦ h.smul_of_ne_zero hc⟩

/-- Rota universality is invariant under similarity by any continuous linear equivalence
`e : H ≃L[ℂ] H'`. -/
theorem IsRotaUniversal.conj {U : H →L[ℂ] H} (hU : U.IsRotaUniversal) (e : H ≃L[ℂ] H') :
    ((e : H →L[ℂ] H') ∘L U ∘L (e.symm : H' →L[ℂ] H)).IsRotaUniversal := by
  intro T' hT'
  let T : H →L[ℂ] H := (e.symm : H' →L[ℂ] H) ∘L T' ∘L (e : H →L[ℂ] H')
  have hT : T ≠ 0 := by
    intro h0
    apply hT'
    ext y
    have hy : e.symm (T' (e (e.symm y))) = 0 := by
      simpa only [T, comp_apply, ContinuousLinearEquiv.coe_coe, zero_apply] using
        DFunLike.congr_fun h0 (e.symm y)
    rw [e.apply_symm_apply] at hy
    have hy' := congrArg e hy
    simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_apply] using hy'
  obtain ⟨M, hMclosed, hMinv, ω, hω, A, hA⟩ := hU T hT
  let M' : Submodule ℂ H' := M.map (e : H →ₗ[ℂ] H')
  have hM'mem : ∀ y : H', y ∈ M' ↔ e.symm y ∈ M := by
    intro y
    refine ⟨?_, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
    rintro ⟨x, hx, rfl⟩
    change e.symm (e x) ∈ M
    rwa [e.symm_apply_apply]
  have hM'closed : IsClosed (M' : Set H') := by
    have hset : (M' : Set H') = e.symm ⁻¹' (M : Set H) := Set.ext hM'mem
    rw [hset]
    exact hMclosed.preimage e.symm.continuous
  have hM'inv : ∀ y ∈ M', ((e : H →L[ℂ] H') ∘L U ∘L (e.symm : H' →L[ℂ] H)) y ∈ M' := by
    intro y hy
    rw [hM'mem] at hy ⊢
    change e.symm (e (U (e.symm y))) ∈ M
    rw [e.symm_apply_apply]
    exact hMinv _ hy
  let eM : M ≃L[ℂ] M' :=
    { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, (hM'mem y.1).mp y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul e c x.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let A' : H' ≃L[ℂ] M' := (e.symm.trans A).trans eM
  refine ⟨M', hM'closed, hM'inv, ω, hω, A', fun y ↦ ?_⟩
  change e (U (e.symm (e (A (e.symm y))))) = ω • e (A (e.symm (T' y)))
  rw [e.symm_apply_apply, hA (e.symm y), map_smul]
  have hTy : T (e.symm y) = e.symm (T' y) := by
    change e.symm (T' (e (e.symm y))) = e.symm (T' y)
    rw [e.apply_symm_apply]
  rw [hTy]

/-- Conjugation by a continuous linear equivalence `e : H ≃L[ℂ] H'` preserves and reflects Rota
universality. -/
theorem isRotaUniversal_conj_iff {U : H →L[ℂ] H} (e : H ≃L[ℂ] H') :
    ((e : H →L[ℂ] H') ∘L U ∘L (e.symm : H' →L[ℂ] H)).IsRotaUniversal ↔ U.IsRotaUniversal := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj e⟩
  have hconj := h.conj e.symm
  have heq : (e.symm : H' →L[ℂ] H) ∘L ((e : H →L[ℂ] H') ∘L U ∘L (e.symm : H' →L[ℂ] H)) ∘L
      (e.symm.symm : H →L[ℂ] H') = U := by
    ext x
    simp
  rwa [heq] at hconj

/-- The zero operator on a nontrivial complex normed space is not Rota universal. -/
theorem not_isRotaUniversal_zero [Nontrivial H] : ¬ (0 : H →L[ℂ] H).IsRotaUniversal := by
  intro h0
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hid : (ContinuousLinearMap.id ℂ H) ≠ 0 := fun h ↦
    hv (by simpa only [id_apply, zero_apply] using DFunLike.congr_fun h v)
  obtain ⟨M, _, _, ω, hω, A, hA⟩ := h0 (.id ℂ H) hid
  have hAv : ω • (A v : H) = 0 := by
    simpa only [zero_apply, id_apply] using (hA v).symm
  have hAv0 : (A v : H) = 0 := (smul_eq_zero.mp hAv).resolve_left hω
  exact hv (A.injective (by
    rw [map_zero]
    exact Subtype.ext hAv0))

end Basic

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If a complex inner product space contains two nonzero orthogonal vectors, then the identity
operator is not Rota universal. -/
theorem not_isRotaUniversal_one_of_orthogonal {e₁ e₂ : H}
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (horth : ⟪e₁, e₂⟫_ℂ = 0) :
    ¬ (1 : H →L[ℂ] H).IsRotaUniversal := by
  intro h1
  let T : H →L[ℂ] H := (innerSL ℂ e₁).smulRight e₁
  have hTne : T ≠ 0 := by
    intro hT0
    have hTe₁ : ⟪e₁, e₁⟫_ℂ • e₁ = 0 := by
      simpa only [T, smulRight_apply, innerSL_apply_apply, zero_apply] using
        DFunLike.congr_fun hT0 e₁
    have hinner : ⟪e₁, e₁⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr he₁
    exact he₁ ((smul_eq_zero.mp hTe₁).resolve_left hinner)
  have hTe₂ : T e₂ = 0 := by
    simp only [T, smulRight_apply, innerSL_apply_apply, horth, zero_smul]
  obtain ⟨M, _, _, ω, _, A, hA⟩ := h1 T hTne
  have hAe₂ : (A e₂ : H) = 0 := by
    have h := hA e₂
    rw [one_apply_eq_self, hTe₂, map_zero, Submodule.coe_zero, smul_zero] at h
    exact h
  exact he₂ (A.injective (by
    rw [map_zero]
    exact Subtype.ext hAe₂))

private theorem infinite_of_hilbertBasis_of_not_finite {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (hinf : ¬ Module.Finite ℂ E) : Infinite ι := by
  rw [← not_finite_iff_infinite]
  intro hfin
  have := Fintype.ofFinite ι
  exact hinf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

/-- The identity operator on an infinite-dimensional complex Hilbert space is not Rota
universal. -/
theorem not_isRotaUniversal_one_of_infiniteDimensional [CompleteSpace H]
    (hinf : ¬ Module.Finite ℂ H) : ¬ (1 : H →L[ℂ] H).IsRotaUniversal := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ H
  have : Infinite ι := infinite_of_hilbertBasis_of_not_finite b hinf
  obtain ⟨i₁, i₂, hne⟩ := exists_pair_ne ι
  exact not_isRotaUniversal_one_of_orthogonal (b.orthonormal.ne_zero i₁)
    (b.orthonormal.ne_zero i₂) (b.orthonormal.2 hne)

end InnerProduct

/-! ### Orthogonal Right Inverse and Caradus' Criterion -/

section Caradus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every surjective bounded linear operator `U : H →L[ℂ] H` on a complete Hilbert space admits a
bounded right inverse `R : H →L[ℂ] H` whose range is contained in `U.kerᗮ`. -/
theorem exists_rightInverse_range_le_ker_orthogonal [CompleteSpace H]
    {U : H →L[ℂ] H} (hU : Function.Surjective U) :
    ∃ R : H →L[ℂ] H, (∀ x, U (R x) = x) ∧ (∀ x, R x ∈ U.kerᗮ) := by
  have hle : (ContinuousLinearMap.id ℂ H).range ≤ U.range := by
    rintro y -
    exact hU y
  refine ⟨(ContinuousLinearMap.id ℂ H).rightFactorThru U, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa only [id_apply] using ContinuousLinearMap.apply_rightFactorThru hle x
  · exact ContinuousLinearMap.rightFactorThru_apply_mem_orthogonal_ker (.id ℂ H) U x

private theorem exists_subspace_equiv_of_intertwine_of_norm_le [CompleteSpace H]
    {U T A₀ : H →L[ℂ] H} {ω : ℂ} (hω : ω ≠ 0)
    (hinter : ∀ x : H, U (A₀ x) = ω • A₀ (T x)) (hnorm : ∀ x : H, ‖x‖ ≤ ‖A₀ x‖) :
    ∃ (M : Submodule ℂ H), IsClosed (M : Set H) ∧ (∀ x ∈ M, U x ∈ M) ∧
      ∃ (ω' : ℂ), ω' ≠ 0 ∧ ∃ (A : H ≃L[ℂ] M), ∀ x : H, U (A x) = ω' • (A (T x) : H) := by
  have hanti : AntilipschitzWith 1 A₀ := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub] using hnorm (x - y)
  let M : Submodule ℂ H := LinearMap.range (A₀ : H →ₗ[ℂ] H)
  have hM_closed : IsClosed (M : Set H) := by
    have hrange : (M : Set H) = Set.range A₀ := rfl
    rw [hrange]
    exact hanti.isClosed_range A₀.uniformContinuous
  have hM_inv : ∀ y ∈ M, U y ∈ M := by
    rintro _ ⟨x, rfl⟩
    refine ⟨ω • T x, ?_⟩
    change A₀ (ω • T x) = U (A₀ x)
    rw [map_smul, ← hinter x]
  have : CompleteSpace M := hM_closed.completeSpace_coe
  let Acod : H →L[ℂ] M := A₀.codRestrict M fun x ↦ ⟨x, rfl⟩
  have hAcod_ker : Acod.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx0 : A₀ x = 0 := congrArg Subtype.val hx
    exact hanti.injective (hx0.trans (map_zero A₀).symm)
  have hAcod_range : Acod.range = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨_, ⟨x, rfl⟩⟩
    exact ⟨x, rfl⟩
  let A : H ≃L[ℂ] M := ContinuousLinearEquiv.ofBijective Acod hAcod_ker hAcod_range
  refine ⟨M, hM_closed, hM_inv, ω, hω, A, fun x ↦ ?_⟩
  have hA_coe : ∀ z : H, (A z : H) = A₀ z := fun z ↦ by
    change (Acod z : H) = A₀ z
    rfl
  rw [hA_coe x, hA_coe (T x)]
  exact hinter x

private theorem tsum_mem_of_isClosed {K : Submodule ℂ H} (hK : IsClosed (K : Set H))
    {g : ℕ → H} (hg : Summable g) (hmem : ∀ n, g n ∈ K) : (∑' n, g n) ∈ K :=
  hK.mem_of_tendsto hg.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun _ ↦ Submodule.sum_mem K fun n _ ↦ hmem n)

private theorem summable_pow_mul_pow [CompleteSpace H] (R V₀ S₀ : H →L[ℂ] H)
    (hq_lt : ‖R‖ * ‖S₀‖ < 1) : Summable (fun n : ℕ ↦ R ^ n * V₀ * S₀ ^ n) := by
  have hq_nonneg : 0 ≤ ‖R‖ * ‖S₀‖ := by positivity
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left ‖V₀‖) fun n ↦ ?_
  cases n with
  | zero =>
    simp only [pow_zero, one_mul, mul_one, le_refl]
  | succ k =>
    have h1 : ‖R ^ (k + 1) * V₀ * S₀ ^ (k + 1)‖ ≤
        ‖R ^ (k + 1)‖ * ‖V₀‖ * ‖S₀ ^ (k + 1)‖ :=
      (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have hRpow : ‖R ^ (k + 1)‖ ≤ ‖R‖ ^ (k + 1) := norm_pow_le' R (Nat.succ_pos k)
    have hSpow : ‖S₀ ^ (k + 1)‖ ≤ ‖S₀‖ ^ (k + 1) := norm_pow_le' S₀ (Nat.succ_pos k)
    calc ‖R ^ (k + 1) * V₀ * S₀ ^ (k + 1)‖
        ≤ ‖R ^ (k + 1)‖ * ‖V₀‖ * ‖S₀ ^ (k + 1)‖ := h1
      _ ≤ ‖R‖ ^ (k + 1) * ‖V₀‖ * ‖S₀‖ ^ (k + 1) := by gcongr
      _ = ‖V₀‖ * (‖R‖ * ‖S₀‖) ^ (k + 1) := by rw [mul_pow]; ring

private theorem hasSum_clm_apply {f : ℕ → H →L[ℂ] H} {A : H →L[ℂ] H}
    (hf : HasSum f A) (x : H) : HasSum (fun n ↦ f n x) (A x) := by
  let ev : (H →L[ℂ] H) →+ H :=
    { toFun := fun T ↦ T x
      map_zero' := zero_apply x
      map_add' := fun T₁ T₂ ↦ add_apply T₁ T₂ x }
  have hcont : Continuous ev := by
    refine (LipschitzWith.of_dist_le_mul (K := ‖x‖₊) fun T₁ T₂ ↦ ?_).continuous
    simpa only [ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dist_eq_norm, ← sub_apply,
      coe_nnNorm, mul_comm ‖x‖] using (T₁ - T₂).le_opNorm x
  exact hf.map ev hcont

private theorem caradus_series_intertwine {U R V₀ S₀ : H →L[ℂ] H}
    (hUR : ∀ x, U (R x) = x) (hV₀_ker : ∀ x, V₀ x ∈ U.ker)
    (hf_sum : Summable (fun n : ℕ ↦ R ^ n * V₀ * S₀ ^ n)) (x : H) :
    U ((∑' n : ℕ, R ^ n * V₀ * S₀ ^ n) x) = (∑' n : ℕ, R ^ n * V₀ * S₀ ^ n) (S₀ x) := by
  let f : ℕ → (H →L[ℂ] H) := fun n ↦ R ^ n * V₀ * S₀ ^ n
  have hhas : ∀ y : H, HasSum (fun n ↦ f n y) ((∑' n : ℕ, f n) y) := fun y ↦
    hasSum_clm_apply hf_sum.hasSum y
  have hUsum : HasSum (fun n ↦ U (f n x)) (U ((∑' n : ℕ, f n) x)) := U.hasSum (hhas x)
  have hU0 : U (f 0 x) = 0 := by
    have h0 : f 0 = V₀ := by simp [f]
    rw [h0]
    exact hV₀_ker x
  have hUsucc : ∀ n : ℕ, U (f (n + 1) x) = f n (S₀ x) := fun n ↦ by
    have hstep : f (n + 1) x = R (f n (S₀ x)) := by
      dsimp only [f]
      rw [pow_succ' R n, pow_succ S₀ n]
      rfl
    rw [hstep, hUR]
  have hshift : HasSum (fun n ↦ f n (S₀ x)) (U ((∑' n : ℕ, f n) x)) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hUsum
    simpa only [Finset.sum_range_one, hU0, sub_zero, hUsucc] using h1
  exact hshift.unique (hhas (S₀ x))

private theorem caradus_series_norm_le {U R V₀ S₀ : H →L[ℂ] H}
    (hRorth : ∀ x, R x ∈ U.kerᗮ) (hV₀_ker : ∀ x, V₀ x ∈ U.ker)
    (hV₀_norm : ∀ x, ‖V₀ x‖ = ‖x‖)
    (hf_sum : Summable (fun n : ℕ ↦ R ^ n * V₀ * S₀ ^ n)) (x : H) :
    ‖x‖ ≤ ‖(∑' n : ℕ, R ^ n * V₀ * S₀ ^ n) x‖ := by
  let f : ℕ → (H →L[ℂ] H) := fun n ↦ R ^ n * V₀ * S₀ ^ n
  have hhas : HasSum (fun n ↦ f n x) ((∑' n : ℕ, f n) x) :=
    hasSum_clm_apply hf_sum.hasSum x
  have hf0 : f 0 = V₀ := by simp [f]
  have htail_sum : Summable (fun n ↦ f (n + 1) x) :=
    ((hasSum_nat_add_iff' 1).mpr hhas).summable
  have hsplit : (∑' n : ℕ, f n) x = V₀ x + ∑' n : ℕ, f (n + 1) x := by
    rw [← hhas.tsum_eq, hhas.summable.tsum_eq_zero_add, hf0]
  have htail_mem : (∑' n : ℕ, f (n + 1) x) ∈ U.kerᗮ :=
    tsum_mem_of_isClosed U.ker.isClosed_orthogonal htail_sum fun n ↦ by
      have hstep : f (n + 1) x = R (f n (S₀ x)) := by
        dsimp only [f]
        rw [pow_succ' R n, pow_succ S₀ n]
        rfl
      rw [hstep]
      exact hRorth _
  have horth : ⟪V₀ x, ∑' n : ℕ, f (n + 1) x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp htail_mem (V₀ x) (hV₀_ker x)
  have hsq : ‖x‖ ^ 2 ≤ ‖(∑' n : ℕ, f n) x‖ ^ 2 := by
    rw [hsplit, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (V₀ x) _ horth,
      ← sq, ← sq, ← sq, hV₀_norm x]
    linarith [sq_nonneg ‖∑' n : ℕ, f (n + 1) x‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- **Caradus' Criterion (General Linear-Isometry Form, including `T = 0`).**
If `U : H →L[ℂ] H` is a surjective bounded operator on a complete complex Hilbert space and
`V : H →ₗᵢ[ℂ] U.ker` is a linear isometry into its kernel, then for every bounded operator
`T : H →L[ℂ] H` (including `T = 0`), there exist a closed `U`-invariant subspace `M ⊆ H`, a nonzero
complex scalar `ω`, and a continuous linear equivalence `A : H ≃L[ℂ] M` such that
`U (A x) = ω • (A (T x) : H)` for all `x : H`. -/
theorem isRotaUniversal_all_of_surjective_of_isometry_ker [CompleteSpace H]
    {U : H →L[ℂ] H} (hU : Function.Surjective U)
    (V : H →ₗᵢ[ℂ] U.ker) (T : H →L[ℂ] H) :
    ∃ (M : Submodule ℂ H), IsClosed (M : Set H) ∧ (∀ x ∈ M, U x ∈ M) ∧
      ∃ (ω : ℂ), ω ≠ 0 ∧ ∃ (A : H ≃L[ℂ] M), ∀ x : H, U (A x) = ω • (A (T x) : H) := by
  obtain ⟨R, hUR, hRorth⟩ := exists_rightInverse_range_le_ker_orthogonal hU
  let r : ℝ := 2 * (‖R‖ * ‖T‖ + 1)
  have hr_pos : 0 < r := by positivity
  let ω : ℂ := ((r : ℝ) : ℂ)⁻¹
  have hω : ω ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  have hω_norm : ‖ω‖ = r⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  let S₀ : H →L[ℂ] H := ω • T
  let V₀ : H →L[ℂ] H := U.ker.subtypeL ∘L V.toContinuousLinearMap
  have hq_lt : ‖R‖ * ‖S₀‖ < 1 := by
    have hS₀ : ‖S₀‖ = r⁻¹ * ‖T‖ := by rw [norm_smul, hω_norm]
    have hdiv : ‖R‖ * ‖T‖ / r ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hr_pos two_pos]
      dsimp [r]
      linarith
    have hq_eq : ‖R‖ * ‖S₀‖ = ‖R‖ * ‖T‖ / r := by
      rw [hS₀, div_eq_mul_inv]
      ring
    linarith
  have hf_sum := summable_pow_mul_pow R V₀ S₀ hq_lt
  have hA₀_intertwine : ∀ x : H,
      U ((∑' n : ℕ, R ^ n * V₀ * S₀ ^ n) x) = ω • (∑' n : ℕ, R ^ n * V₀ * S₀ ^ n) (T x) :=
    fun x ↦ by
      rw [caradus_series_intertwine hUR (fun y ↦ (V y).2) hf_sum x]
      exact map_smul (∑' n : ℕ, R ^ n * V₀ * S₀ ^ n) ω (T x)
  have hA₀_norm : ∀ x : H, ‖x‖ ≤ ‖(∑' n : ℕ, R ^ n * V₀ * S₀ ^ n) x‖ :=
    fun x ↦ caradus_series_norm_le hRorth (fun y ↦ (V y).2) (fun y ↦ V.norm_map y) hf_sum x
  exact exists_subspace_equiv_of_intertwine_of_norm_le hω hA₀_intertwine hA₀_norm

/-- **Caradus' Criterion (General Linear-Isometry Form).**
If `U : H →L[ℂ] H` is surjective on a complete complex Hilbert space and admits a linear isometry
`V : H →ₗᵢ[ℂ] U.ker`, then `U` is Rota universal. -/
theorem isRotaUniversal_of_surjective_of_isometry_ker [CompleteSpace H]
    {U : H →L[ℂ] H} (hU : Function.Surjective U) (V : H →ₗᵢ[ℂ] U.ker) :
    U.IsRotaUniversal :=
  fun T _ ↦ isRotaUniversal_all_of_surjective_of_isometry_ker hU V T

private theorem countable_of_orthonormal_of_separableSpace {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [TopologicalSpace.SeparableSpace E]
    {v : ι → E} (hv : Orthonormal ℂ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i ↦ Metric.ball (v i) (1 / 2)) ?_
    (fun _ ↦ Metric.isOpen_ball)
    (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))
  intro i j hij
  change Disjoint (Metric.ball (v i) (1 / 2)) (Metric.ball (v j) (1 / 2))
  rw [Set.disjoint_left]
  intro z hzi hzj
  have hdist_lt : dist (v i) (v j) < 1 := by
    calc dist (v i) (v j) ≤ dist (v i) z + dist z (v j) := dist_triangle _ _ _
      _ = dist z (v i) + dist z (v j) := by rw [dist_comm]
      _ < 1 / 2 + 1 / 2 := add_lt_add hzi hzj
      _ = 1 := by norm_num
  have hdist_sq : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, sub_eq_add_neg, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (v i) (-v j)
        (by rw [inner_neg_right, hv.2 hij, neg_zero]),
      norm_neg, hv.1 i, hv.1 j]
    norm_num
  have hsq_lt : dist (v i) (v j) ^ 2 < 1 := by
    nlinarith [dist_nonneg (x := v i) (y := v j)]
  linarith

/-- **Caradus' Criterion (Classical Separable Form, 1969).**
Every surjective bounded linear operator `U : H →L[ℂ] H` on a separable complex Hilbert space whose
kernel is infinite-dimensional is Rota universal. -/
theorem caradus_isRotaUniversal [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {U : H →L[ℂ] H} (hU : Function.Surjective U) (hinf : ¬ Module.Finite ℂ U.ker) :
    U.IsRotaUniversal := by
  have : CompleteSpace U.ker := U.isClosed_ker.completeSpace_coe
  obtain ⟨ιH, bH, -⟩ := exists_hilbertBasis ℂ H
  obtain ⟨ιK, bK, -⟩ := exists_hilbertBasis ℂ U.ker
  have hcount : Countable ιH := countable_of_orthonormal_of_separableSpace bH.orthonormal
  have hinfK : Infinite ιK := infinite_of_hilbertBasis_of_not_finite bK hinf
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat ιH
  let f : ιH ↪ ιK := (⟨g, hg⟩ : ιH ↪ ℕ).trans (Infinite.natEmbedding ιK)
  have horth : Orthonormal ℂ (fun i : ιH ↦ bK (f i)) := bK.orthonormal.comp f f.injective
  let V : H →ₗᵢ[ℂ] U.ker :=
    horth.orthogonalFamily.linearIsometry.comp bH.repr.toLinearIsometry
  exact isRotaUniversal_of_surjective_of_isometry_ker hU V

/-- On a separable complex Hilbert space, a surjective bounded operator `U : H →L[ℂ] H` whose kernel
contains an infinite sequence of pairwise orthogonal nonzero vectors is Rota universal. -/
theorem isRotaUniversal_of_surjective_of_infinite_orthogonal_ker
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {U : H →L[ℂ] H} (hU : Function.Surjective U)
    {e : ℕ → H} (he_ne : ∀ n, e n ≠ 0) (he_ker : ∀ n, U (e n) = 0)
    (he_orth : Pairwise (fun i j ↦ ⟪e i, e j⟫_ℂ = 0)) :
    U.IsRotaUniversal := by
  refine caradus_isRotaUniversal hU fun hfin ↦ ?_
  let u : ℕ → U.ker := fun n ↦ ((‖e n‖ : ℂ)⁻¹) • ⟨e n, he_ker n⟩
  have hu : Orthonormal ℂ u := by
    refine ⟨fun n ↦ ?_, fun i j hij ↦ ?_⟩
    · change ‖((‖e n‖ : ℂ)⁻¹) • e n‖ = 1
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (he_ne n))]
    · change ⟪((‖e i‖ : ℂ)⁻¹) • e i, ((‖e j‖ : ℂ)⁻¹) • e j⟫_ℂ = 0
      rw [inner_smul_left, inner_smul_right, he_orth hij, mul_zero, mul_zero]
  have hli : LinearIndependent ℂ u := hu.linearIndependent
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

end Caradus

/-! ### Concrete Examples on `ℓ²(ℕ × ℕ, ℂ)` -/

section Examples

/-- The infinite-multiplicity backward shift on `ℓ²(ℕ × ℕ, ℂ)`, acting by
`(infMultBackwardShift x) (n, k) = x (n + 1, k)`. -/
def infMultBackwardShift : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2 :=
  have hg : Set.univ.InjOn (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := by
    rintro ⟨n₁, k₁⟩ _ ⟨n₂, k₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Nat.succ.inj h.1) h.2
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun p ↦ x (p.1 + 1, p.2), by
          change Memℓp (fun p : ℕ × ℕ ↦ x (p.1 + 1, p.2)) 2
          simpa only [Set.indicator_univ, Function.comp_def] using (lp.memℓp x).indicator_comp hg⟩
      map_add' := fun x y ↦ by ext ⟨n, k⟩; rfl
      map_smul' := fun c x ↦ by ext ⟨n, k⟩; rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp hg fun _ ↦ by
        simp only [Set.indicator_univ, Function.comp_apply]
        rfl)

theorem infMultBackwardShift_def (x : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (p : ℕ × ℕ) :
    infMultBackwardShift x p = x (p.1 + 1, p.2) := by
  rfl

@[simp, grind =]
theorem infMultBackwardShift_apply (x : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (n k : ℕ) :
    infMultBackwardShift x (n, k) = x (n + 1, k) := by
  rfl

/-- The infinite-multiplicity backward shift on `ℓ²(ℕ × ℕ, ℂ)` is Rota universal. -/
theorem isRotaUniversal_infMultBackwardShift : infMultBackwardShift.IsRotaUniversal := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ × ℕ ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  have hsurj : Function.Surjective infMultBackwardShift := by
    intro y
    have hg : {p : ℕ × ℕ | 1 ≤ p.1}.InjOn (fun p : ℕ × ℕ ↦ (p.1 - 1, p.2)) := by
      rintro ⟨n₁, k₁⟩ hp ⟨n₂, k₂⟩ hq h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (tsub_inj_left hp hq h.1) h.2
    refine ⟨⟨{p : ℕ × ℕ | 1 ≤ p.1}.indicator (y ∘ fun p : ℕ × ℕ ↦ (p.1 - 1, p.2)),
      (lp.memℓp y).indicator_comp hg⟩, ?_⟩
    ext ⟨n, k⟩
    rw [infMultBackwardShift_apply]
    change ({p : ℕ × ℕ | 1 ≤ p.1}.indicator (y ∘ fun p : ℕ × ℕ ↦ (p.1 - 1, p.2))) (n + 1, k) =
      y (n, k)
    simp
  let e : ℕ → lp (fun _ : ℕ × ℕ ↦ ℂ) 2 := fun k ↦ lp.single 2 (0, k) (1 : ℂ)
  refine isRotaUniversal_of_surjective_of_infinite_orthogonal_ker hsurj (e := e)
    (fun k h0 ↦ ?_) (fun k ↦ ?_) (fun i j hij ↦ ?_)
  · have h1 : ‖e k‖ = 1 := by simp [e, lp.norm_single]
    rw [h0, norm_zero] at h1
    norm_num at h1
  · ext ⟨n, j⟩
    rw [infMultBackwardShift_apply]
    simp [e, lp.single_apply]
  · simp only [e, lp.inner_single_left, lp.single_apply]
    rw [Pi.single_eq_of_ne (by simp [hij]), inner_zero_right]

/-- The zero operator on `ℓ²(ℕ × ℕ, ℂ)` is not Rota universal. -/
theorem not_isRotaUniversal_zero_lpNatProd :
    ¬ (0 : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2).IsRotaUniversal := by
  have : Nontrivial (lp (fun _ : ℕ × ℕ ↦ ℂ) 2) := by
    refine ⟨lp.single 2 (0, 0) (1 : ℂ), 0, fun h ↦ ?_⟩
    have h1 : ‖lp.single (E := fun _ : ℕ × ℕ ↦ ℂ) 2 (0, 0) (1 : ℂ)‖ = 1 := by
      simp [lp.norm_single]
    rw [h, norm_zero] at h1
    norm_num at h1
  exact not_isRotaUniversal_zero

/-- The identity operator on `ℓ²(ℕ × ℕ, ℂ)` is not Rota universal. -/
theorem not_isRotaUniversal_one_lpNatProd :
    ¬ (1 : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2).IsRotaUniversal := by
  let e₁ : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 := lp.single 2 (0, 0) (1 : ℂ)
  let e₂ : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 := lp.single 2 (0, 1) (1 : ℂ)
  refine not_isRotaUniversal_one_of_orthogonal (e₁ := e₁) (e₂ := e₂) ?_ ?_ ?_
  · intro h0
    have h1 : ‖e₁‖ = 1 := by simp [e₁, lp.norm_single]
    rw [h0, norm_zero] at h1
    norm_num at h1
  · intro h0
    have h1 : ‖e₂‖ = 1 := by simp [e₂, lp.norm_single]
    rw [h0, norm_zero] at h1
    norm_num at h1
  · simp [e₁, e₂, lp.inner_single_left, lp.single_apply]

end Examples

end ContinuousLinearMap
