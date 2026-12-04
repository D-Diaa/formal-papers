module

public import PaperLib.Analysis.BanachLocalTheory.Dvoretzky
public import TauCeti.Analysis.Normed.Module.CoveringNumber

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Distributions.Gaussian.Norm

/-!
# Schechtman's Gaussian Chaining for Optimal Dvoretzky Sections over `ℝ` and `ℂ`

This module develops the unified real and complex (`[RCLike 𝕜]`) Gaussian chaining argument of
Schechtman (1989) establishing optimal `O(ε² log N)` almost-Euclidean sections in finite-dimensional
normed spaces over `ℝ` and `ℂ`.

## Main declarations

* `ContinuousLinearEquiv.IsMaxVolumeEllipsoid.exists_orthonormal_one_half_le_norm_apply_rclike`:
  Dvoretzky–Rogers orthonormal contact extraction from John's ellipsoid over any `[RCLike 𝕜]`.
* `TauCeti.exists_finset_isCover_sphere_euclideanSpace_rclike`: volumetric covering bound
  `(1 + 2 / η) ^ (2 * k)` for the unit sphere of `EuclideanSpace 𝕜 (Fin k)`.
* `TauCeti.exists_almost_euclidean_embedding_schechtman`: Schechtman's dyadic Gaussian chaining
  producing a `𝕜`-linear `(1 ± δ)`-embedding `EuclideanSpace 𝕜 (Fin k) →L[𝕜] F` from a contraction
  `J₀ : EuclideanSpace 𝕜 (Fin m) →L[𝕜] F` with `1 / 2 ≤ ‖J₀ (e j)‖` whenever
  `24 * k * log 2 ≤ δ ^ 2 * log m / (131072 * π ^ 2)`.
* `TauCeti.exists_submodule_banachMazurDist_lt_of_embedding_rclike`: converts a two-sided
  `(1 ± ε / (ε + 3))`-embedding into a `k`-dimensional `𝕜`-submodule at Banach–Mazur distance
  `< 1 + ε` from `EuclideanSpace 𝕜 (Fin k)`.

## References

* Y. Gordon, *Some inequalities for Gaussian processes and applications*, Israel J. Math. 50
  (1985), 265–289.
* G. Schechtman, *A remark concerning the dependence on `ε` in Dvoretzky's theorem*, Geometric
  Aspects of Functional Analysis (1987–88), LNM 1376, 274–277.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Section 1: Dvoretzky–Rogers orthonormal contact extraction over `ℝ` and `ℂ` -/

namespace ContinuousLinearEquiv.IsMaxVolumeEllipsoid

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {J : E ≃L[𝕜] F}

private lemma exists_orthonormal_one_half_le_norm_apply_rclike_aux (hJ : J.IsMaxVolumeEllipsoid) :
    ∀ m : ℕ, 4 * m ≤ finrank 𝕜 E →
      ∃ v : Fin m → E, Orthonormal 𝕜 v ∧ ∀ j : Fin m, (1 / 2 : ℝ) ≤ ‖J (v j)‖
  | 0, _ => ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun {i} ↦ i.elim0⟩, fun j ↦ j.elim0⟩
  | k + 1, hk => by
    have hk_le : 4 * k ≤ finrank 𝕜 E := by omega
    obtain ⟨v, hv_orth, hv_norm⟩ := exists_orthonormal_one_half_le_norm_apply_rclike_aux hJ k hk_le
    obtain ⟨N, u, c, hu, hc, hcsum, hid⟩ := hJ.exists_sum_rankOne_eq_id
    set n := finrank 𝕜 E
    let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range v)
    let V : Submodule 𝕜 E := Sᗮ
    have hS_dim : finrank 𝕜 S = k := by
      rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
    have hV_dim : finrank 𝕜 V = n - k := by
      have hortho : finrank 𝕜 S + finrank 𝕜 V = n := Submodule.finrank_add_finrank_orthogonal S
      omega
    let w := stdOrthonormalBasis 𝕜 V
    have hparseval (r : Fin N) : ‖V.starProjection (u r)‖ ^ 2 = ∑ s, ‖⟪u r, (w s : E)⟫_𝕜‖ ^ 2 := by
      have hproj : V.starProjection (u r) = (V.orthogonalProjectionOnto (u r) : E) := rfl
      rw [hproj, Submodule.norm_coe, ← w.sum_sq_norm_inner_right (V.orthogonalProjectionOnto (u r))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hinner : ⟪w s, V.orthogonalProjectionOnto (u r)⟫_𝕜 = ⟪(w s : E), u r⟫_𝕜 :=
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (w s) (u r)
      rw [hinner, norm_inner_symm]
    have hjohn_w (s : Fin (finrank 𝕜 V)) : ∑ r, c r * ‖⟪u r, (w s : E)⟫_𝕜‖ ^ 2 = 1 := by
      have hid_w := congrArg (fun A : E →L[𝕜] E ↦ RCLike.re ⟪(w s : E), A (w s : E)⟫_𝕜) hid
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, rankOne_apply,
        ContinuousLinearMap.id_apply, inner_sum, inner_smul_right, map_sum,
        inner_self_eq_norm_sq_to_K, Submodule.norm_coe, w.norm_eq_one, one_pow,
        RCLike.ofReal_one, RCLike.one_re] at hid_w
      rw [← hid_w]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hprod : (c r : 𝕜) * (⟪u r, (w s : E)⟫_𝕜 * ⟪(w s : E), u r⟫_𝕜) =
          ((c r * ‖⟪u r, (w s : E)⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
        rw [← inner_conj_symm (w s : E) (u r), RCLike.mul_conj]
        push_cast
        rfl
      rw [hprod, RCLike.ofReal_re]
    have hsum_proj : ∑ r, c r * ‖V.starProjection (u r)‖ ^ 2 = (n - k : ℕ) := by
      simp_rw [hparseval, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [hjohn_w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one, hV_dim]
    have hexists_r : ∃ r : Fin N, (3 / 4 : ℝ) < ‖V.starProjection (u r)‖ ^ 2 := by
      by_contra! hle
      have hbound : ∑ r, c r * ‖V.starProjection (u r)‖ ^ 2 ≤ (3 / 4 : ℝ) * n := by
        calc ∑ r, c r * ‖V.starProjection (u r)‖ ^ 2
            ≤ ∑ r, c r * (3 / 4 : ℝ) :=
              Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hle r) (hc r).le
          _ = (∑ r, c r) * (3 / 4 : ℝ) := (Finset.sum_mul _ _ _).symm
          _ = (3 / 4 : ℝ) * n := by rw [hcsum, mul_comm]
      rw [hsum_proj] at hbound
      have hnk : (3 / 4 : ℝ) * n < ((n - k : ℕ) : ℝ) := by
        have hk4 : 4 * (k + 1) ≤ n := hk
        have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        rw [hcast]
        have hk_cast : 4 * ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hk4
        linarith
      linarith
    obtain ⟨r₀, hr₀⟩ := hexists_r
    set p : E := V.starProjection (u r₀)
    have hp_mem : p ∈ V := V.starProjection_apply_mem (u r₀)
    have hp_pos : 0 < ‖p‖ := by
      by_contra! hp0
      have hpz : ‖p‖ = 0 := le_antisymm hp0 (norm_nonneg _)
      rw [hpz] at hr₀
      norm_num at hr₀
    have hpyth : ‖u r₀ - p‖ ^ 2 + ‖p‖ ^ 2 = 1 := by
      have h1 : u r₀ - p ∈ Vᗮ := V.sub_starProjection_mem_orthogonal (u r₀)
      have horth : ⟪u r₀ - p, p⟫_𝕜 = 0 := by
        rw [← inner_conj_symm, h1 p hp_mem]
        simp
      have hsum_eq : (u r₀ - p) + p = u r₀ := sub_add_cancel _ _
      have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (u r₀ - p) p horth
      rw [hsum_eq, (hu r₀).1] at this
      linarith
    have hp_le_one : ‖p‖ ≤ 1 := by
      have hsq : ‖p‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ‖u r₀ - p‖]
      nlinarith [norm_nonneg p]
    have hrem_lt : ‖u r₀ - p‖ < 1 / 2 := by
      have hsq : ‖u r₀ - p‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
      nlinarith [norm_nonneg (u r₀ - p)]
    let v_last : E := ((‖p‖⁻¹ : ℝ) : 𝕜) • p
    have hv_last_norm : ‖v_last‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hp_pos),
        inv_mul_cancel₀ hp_pos.ne']
    have hv_last_J : (1 / 2 : ℝ) ≤ ‖J v_last‖ := by
      have hJp : (1 / 2 : ℝ) ≤ ‖J p‖ := by
        have htri : ‖J (u r₀)‖ ≤ ‖J p‖ + ‖J (u r₀ - p)‖ := by
          calc ‖J (u r₀)‖ = ‖J p + J (u r₀ - p)‖ := by rw [← map_add, add_sub_cancel]
            _ ≤ ‖J p‖ + ‖J (u r₀ - p)‖ := norm_add_le _ _
        have hJrem : ‖J (u r₀ - p)‖ ≤ ‖u r₀ - p‖ := by
          simpa using (J : E →L[𝕜] F).le_of_opNorm_le hJ.norm_le_one (u r₀ - p)
        rw [(hu r₀).2] at htri
        linarith
      have hJvl : ‖J v_last‖ = ‖p‖⁻¹ * ‖J p‖ := by
        rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hp_pos)]
      have h1_le_inv : 1 ≤ ‖p‖⁻¹ := one_le_inv₀ hp_pos |>.mpr hp_le_one
      calc (1 / 2 : ℝ) = 1 * (1 / 2) := (one_mul _).symm
        _ ≤ ‖p‖⁻¹ * ‖J p‖ := mul_le_mul h1_le_inv hJp (by norm_num) (inv_pos.mpr hp_pos).le
        _ = ‖J v_last‖ := hJvl.symm
    refine ⟨Fin.snoc v v_last, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [Fin.snoc_last, hv_last_norm]
      · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne', ↓reduceIte]
        have hvj : v j' ∈ S := Submodule.subset_span (Set.mem_range_self j')
        have hvl_mem : v_last ∈ V := V.smul_mem _ hp_mem
        rw [← inner_conj_symm, hvl_mem (v j') hvj]
        simp
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, (Fin.castSucc_lt_last i').ne, ↓reduceIte]
        have hvi : v i' ∈ S := Submodule.subset_span (Set.mem_range_self i')
        have hvl_mem : v_last ∈ V := V.smul_mem _ hp_mem
        exact hvl_mem (v i') hvi
      · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
        exact orthonormal_iff_ite.mp hv_orth i' j'
    · intro j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa [Fin.snoc_last] using hv_last_J
      · simpa [Fin.snoc_castSucc] using hv_norm j'

/-- **Dvoretzky–Rogers orthonormal contact lemma over `ℝ` or `ℂ`.** For a maximal-volume ellipsoid
`J : E ≃L[𝕜] F` (`[RCLike 𝕜]`), whenever `4 * m ≤ finrank 𝕜 E`, there exists a `𝕜`-orthonormal
family `v : Fin m → E` satisfying `1 / 2 ≤ ‖J (v j)‖` for all `j : Fin m`. -/
theorem exists_orthonormal_one_half_le_norm_apply_rclike (hJ : J.IsMaxVolumeEllipsoid) {m : ℕ}
    (hm : 4 * m ≤ finrank 𝕜 E) :
    ∃ v : Fin m → E, Orthonormal 𝕜 v ∧ ∀ j : Fin m, (1 / 2 : ℝ) ≤ ‖J (v j)‖ :=
  exists_orthonormal_one_half_le_norm_apply_rclike_aux hJ m hm

end ContinuousLinearEquiv.IsMaxVolumeEllipsoid

/-! ### Section 2: Volumetric covering of the unit sphere of `EuclideanSpace 𝕜 (Fin k)` -/

namespace TauCeti

section SphereCovering

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Exact metric embedding `EuclideanSpace 𝕜 (Fin k) → EuclideanSpace ℝ (Fin k ⊕ Fin k)` sending a
vector to its real and imaginary coordinates. -/
private def toRealCoords (k : ℕ) (u : EuclideanSpace 𝕜 (Fin k)) :
    EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  WithLp.toLp 2 (Sum.elim (fun j ↦ RCLike.re (u.ofLp j)) (fun j ↦ RCLike.im (u.ofLp j)))

/-- Left inverse `EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace 𝕜 (Fin k)` reconstructing a
vector from its real and imaginary parts. -/
private def fromRealCoords (k : ℕ) (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    EuclideanSpace 𝕜 (Fin k) :=
  WithLp.toLp 2 (fun j ↦ (z.ofLp (Sum.inl j) : 𝕜) + (z.ofLp (Sum.inr j) : 𝕜) * RCLike.I)

private lemma fromRealCoords_toRealCoords (k : ℕ) (u : EuclideanSpace 𝕜 (Fin k)) :
    fromRealCoords k (toRealCoords k u) = u := by
  ext j
  simp [fromRealCoords, toRealCoords, RCLike.re_add_im]

private lemma norm_toRealCoords (k : ℕ) (u : EuclideanSpace 𝕜 (Fin k)) :
    ‖toRealCoords k u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Fintype.sum_sum_type]
  simp only [toRealCoords, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.norm_sq_eq_def_ax, sq, sq]

private lemma dist_toRealCoords (k : ℕ) (u v : EuclideanSpace 𝕜 (Fin k)) :
    dist (toRealCoords k u) (toRealCoords k v) = dist u v := by
  rw [dist_eq_norm, dist_eq_norm, ← norm_toRealCoords k (u - v)]
  congr 1
  ext x
  rcases x with j | j <;> simp [toRealCoords]

/-- **Volumetric sphere covering over `ℝ` and `ℂ`.** For every `[RCLike 𝕜]`, `k : ℕ`, and `η > 0`,
the unit sphere of `EuclideanSpace 𝕜 (Fin k)` has a finite `η`-net `N` of cardinality at most
`(1 + 2 / η) ^ (2 * k)`. -/
theorem exists_finset_isCover_sphere_euclideanSpace_rclike {k : ℕ} {η : ℝ≥0} (hη : η ≠ 0) :
    ∃ N : Finset (EuclideanSpace 𝕜 (Fin k)),
      (N : Set (EuclideanSpace 𝕜 (Fin k))) ⊆ sphere 0 1 ∧
      IsCover η (sphere (0 : EuclideanSpace 𝕜 (Fin k)) 1) N ∧
      (N.card : ℝ) ≤ (1 + 2 / (η : ℝ)) ^ (2 * k) := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k)) :=
    toRealCoords k '' sphere (0 : EuclideanSpace 𝕜 (Fin k)) 1
  have hA : A ⊆ closedBall (0 : EuclideanSpace ℝ (Fin k ⊕ Fin k)) (1 : ℝ≥0) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_closedBall_zero_iff, norm_toRealCoords]
    exact (mem_sphere_zero_iff_norm.mp hu).le
  obtain ⟨M, hMA, hMcov, hMcard⟩ :=
    exists_finset_isCover_of_subset_closedBall (E := EuclideanSpace ℝ (Fin k ⊕ Fin k)) hη hA
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin k ⊕ Fin k)) = 2 * k := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
    omega
  rw [hdim] at hMcard
  refine ⟨M.image (fromRealCoords k), ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_image] at hx
    rcases hx with ⟨z, hzM, rfl⟩
    obtain ⟨u, huS, rfl⟩ := hMA hzM
    rwa [fromRealCoords_toRealCoords]
  · rw [isCover_iff_subset_iUnion_closedBall] at hMcov ⊢
    intro u hu
    have hmem := hMcov ⟨u, hu, rfl⟩
    simp only [mem_iUnion, exists_prop, mem_closedBall] at hmem ⊢
    obtain ⟨z, hzM, hzu⟩ := hmem
    obtain ⟨v, hvS, rfl⟩ := hMA hzM
    refine ⟨v, ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨toRealCoords k v, hzM,
        fromRealCoords_toRealCoords k v⟩)
    · rwa [dist_toRealCoords] at hzu
  · calc ((M.image (fromRealCoords k)).card : ℝ)
        ≤ (M.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ ≤ (1 + 2 * ((1 : ℝ≥0) : ℝ) / (η : ℝ)) ^ (2 * k) := hMcard
      _ = (1 + 2 / (η : ℝ)) ^ (2 * k) := by simp

end SphereCovering

/-! ### Section 3: Random `RCLike` Gaussian operators and sub-Gaussian increments -/

section GaussianOperator

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Reconstructs a vector in `EuclideanSpace 𝕜 (Fin m)` from real and imaginary parts as a
continuous `ℝ`-linear map of operator norm at most `1`. -/
private def realToRCLikeCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin m ⊕ Fin m) →L[ℝ] EuclideanSpace 𝕜 (Fin m) :=
  LinearMap.mkContinuous
    { toFun := fromRealCoords (𝕜 := 𝕜) m
      map_add' := fun x y ↦ by
        ext i
        simp only [fromRealCoords, PiLp.add_apply, WithLp.ofLp_toLp, RCLike.ofReal_add]
        ring
      map_smul' := fun r x ↦ by
        ext i
        simp only [fromRealCoords, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul,
          RCLike.ofReal_mul]
        rw [RCLike.real_smul_eq_coe_mul]
        ring }
    1
    (fun z ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, fromRealCoords, WithLp.ofLp_toLp,
        Real.norm_eq_abs, sq_abs]
      have hsq : ‖(z.ofLp (Sum.inl i) : 𝕜) + (z.ofLp (Sum.inr i) : 𝕜) * RCLike.I‖ ^ 2 ≤
          z.ofLp (Sum.inl i) ^ 2 + z.ofLp (Sum.inr i) ^ 2 := by
        rw [RCLike.norm_sq_eq_def_ax]
        simp only [map_add, RCLike.ofReal_re, RCLike.ofReal_im, RCLike.re_ofReal_mul,
          RCLike.I_re, mul_zero, add_zero, RCLike.im_ofReal_mul, zero_add]
        have himI : RCLike.im (RCLike.I : 𝕜) ^ 2 ≤ 1 := by
          rcases RCLike.I_mul_I_ax (K := 𝕜) with hI | hI
          · simp [hI]
          · have hnormI : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 := by
              have h1 : ‖(RCLike.I : 𝕜) * RCLike.I‖ = 1 := by rw [hI, norm_neg, norm_one]
              rwa [norm_mul, ← sq] at h1
            have hdef := RCLike.norm_sq_eq_def_ax (RCLike.I : 𝕜)
            rw [hnormI, RCLike.I_re, zero_mul, zero_add, ← sq] at hdef
            linarith
        nlinarith [sq_nonneg (z.ofLp (Sum.inr i))]
      exact hsq)

private lemma norm_realToRCLikeCLM_le (m : ℕ) :
    ‖realToRCLikeCLM (𝕜 := 𝕜) m‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Real seminorm on `EuclideanSpace ℝ (Fin m ⊕ Fin m)` pulled back along `J₀ ∘ realToRCLikeCLM`. -/
private def pulledSeminorm {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {m : ℕ} (J₀ : EuclideanSpace 𝕜 (Fin m) →L[𝕜] F) :
    Seminorm ℝ (EuclideanSpace ℝ (Fin m ⊕ Fin m)) where
  toFun z := ‖J₀ (realToRCLikeCLM m z)‖
  map_zero' := by simp
  add_le' x y := by rw [map_add, map_add]; exact norm_add_le _ _
  neg' x := by rw [map_neg, map_neg, norm_neg]
  smul' r x := by
    rw [map_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, norm_smul, RCLike.norm_ofReal,
      Real.norm_eq_abs]

private lemma lipschitzWith_one_pulledSeminorm {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {m : ℕ} {J₀ : EuclideanSpace 𝕜 (Fin m) →L[𝕜] F} (hJ₀ : ‖J₀‖ ≤ 1) :
    LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin m ⊕ Fin m) ↦ ‖J₀ (realToRCLikeCLM m z)‖) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    calc |‖J₀ (realToRCLikeCLM m x)‖ - ‖J₀ (realToRCLikeCLM m y)‖|
        ≤ ‖J₀ (realToRCLikeCLM m x) - J₀ (realToRCLikeCLM m y)‖ := abs_norm_sub_norm_le _ _
      _ = ‖J₀ (realToRCLikeCLM m (x - y))‖ := by rw [← map_sub, ← map_sub]
      _ ≤ 1 * ‖realToRCLikeCLM (𝕜 := 𝕜) m (x - y)‖ := J₀.le_of_opNorm_le hJ₀ _
      _ ≤ 1 * (1 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left
            ((realToRCLikeCLM (𝕜 := 𝕜) m).le_of_opNorm_le (norm_realToRCLikeCLM_le m) _)
            zero_le_one
      _ = ‖x - y‖ := by ring

/-- Real-and-imaginary matrix realization of a `𝕜`-linear operator
`EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin m)` from a real parameter
`w : EuclideanSpace ℝ ((Fin m × Fin k) ⊕ (Fin m × Fin k))`. -/
private def gaussianOp (m k : ℕ)
    (w : EuclideanSpace ℝ ((Fin m × Fin k) ⊕ (Fin m × Fin k))) :
    EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ WithLp.toLp 2 (fun i ↦
        ∑ j : Fin k, ((w.ofLp (Sum.inl (i, j)) : 𝕜) +
          (w.ofLp (Sum.inr (i, j)) : 𝕜) * RCLike.I) * a.ofLp j)
      map_add' := fun a b ↦ by
        ext i
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        ext i
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }

/-- Evaluation slice `w ↦ Φ_a w` mapping a Gaussian matrix parameter to the real/imaginary
coordinates of `gaussianOp m k w a`. -/
private def evalSlice (m k : ℕ) (a : EuclideanSpace 𝕜 (Fin k)) :
    EuclideanSpace ℝ ((Fin m × Fin k) ⊕ (Fin m × Fin k)) →L[ℝ]
      EuclideanSpace ℝ (Fin m ⊕ Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 (Sum.elim
        (fun i ↦ ∑ j : Fin k,
          (w.ofLp (Sum.inl (i, j)) * RCLike.re (a.ofLp j) -
            w.ofLp (Sum.inr (i, j)) * RCLike.im (a.ofLp j)))
        (fun i ↦ ∑ j : Fin k,
          (w.ofLp (Sum.inl (i, j)) * RCLike.im (a.ofLp j) +
            w.ofLp (Sum.inr (i, j)) * RCLike.re (a.ofLp j))))
      map_add' := fun w₁ w₂ ↦ by
        ext x
        rcases x with i | i <;>
          simp only [PiLp.add_apply, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib] <;>
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      map_smul' := fun r w ↦ by
        ext x
        rcases x with i | i <;>
          simp only [PiLp.smul_apply, Sum.elim_inl, Sum.elim_inr, RingHom.id_apply, smul_eq_mul,
            Finset.mul_sum] <;>
          exact Finset.sum_congr rfl fun j _ ↦ by ring }

private lemma evalSlice_add (m k : ℕ) (a b : EuclideanSpace 𝕜 (Fin k))
    (w : EuclideanSpace ℝ ((Fin m × Fin k) ⊕ (Fin m × Fin k))) :
    evalSlice m k (a + b) w = evalSlice m k a w + evalSlice m k b w := by
  ext x
  rcases x with i | i <;>
    simp only [evalSlice, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.add_apply, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, map_add,
      ← Finset.sum_add_distrib] <;>
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma evalSlice_sub (m k : ℕ) (a b : EuclideanSpace 𝕜 (Fin k))
    (w : EuclideanSpace ℝ ((Fin m × Fin k) ⊕ (Fin m × Fin k))) :
    evalSlice m k (a - b) w = evalSlice m k a w - evalSlice m k b w := by
  ext x
  rcases x with i | i <;>
    simp only [evalSlice, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.sub_apply, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, map_sub,
      ← Finset.sum_sub_distrib] <;>
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma evalSlice_ofReal_smul (m k : ℕ) (r : ℝ) (a : EuclideanSpace 𝕜 (Fin k))
    (w : EuclideanSpace ℝ ((Fin m × Fin k) ⊕ (Fin m × Fin k))) :
    evalSlice m k ((r : 𝕜) • a) w = r • evalSlice m k a w := by
  ext x
  rcases x with i | i <;>
    simp only [evalSlice, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.smul_apply, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
      RCLike.re_ofReal_mul, RCLike.im_ofReal_mul, Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma realToRCLikeCLM_evalSlice (m k : ℕ) (a : EuclideanSpace 𝕜 (Fin k))
    (w : EuclideanSpace ℝ ((Fin m × Fin k) ⊕ (Fin m × Fin k))) :
    realToRCLikeCLM m (evalSlice m k a w) = gaussianOp m k w a := by
  ext i
  simp only [realToRCLikeCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    fromRealCoords, evalSlice, LinearMap.coe_toContinuousLinearMap', gaussianOp, WithLp.ofLp_toLp,
    Sum.elim_inl, Sum.elim_inr, RCLike.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set x := w.ofLp (Sum.inl (i, j))
  set y := w.ofLp (Sum.inr (i, j))
  set c := a.ofLp j
  conv_rhs => rw [← RCLike.re_add_im c]
  rcases RCLike.I_mul_I_ax (K := 𝕜) with hI | hI
  · have him : RCLike.im c = 0 := by
      have h1 := RCLike.mul_im_I_ax c
      rw [hI, map_zero, mul_zero] at h1
      exact h1.symm
    simp [hI, him, RCLike.ofReal_mul]
  · push_cast
    calc ((x : 𝕜) * (RCLike.re c : 𝕜) - (y : 𝕜) * (RCLike.im c : 𝕜)) +
          ((x : 𝕜) * (RCLike.im c : 𝕜) + (y : 𝕜) * (RCLike.re c : 𝕜)) * RCLike.I
        = (x : 𝕜) * (RCLike.re c : 𝕜) + ((x : 𝕜) * (RCLike.im c : 𝕜) +
            (y : 𝕜) * (RCLike.re c : 𝕜)) * RCLike.I +
            (y : 𝕜) * (RCLike.im c : 𝕜) * (RCLike.I * RCLike.I) := by rw [hI]; ring
      _ = ((x : 𝕜) + (y : 𝕜) * RCLike.I) *
            ((RCLike.re c : 𝕜) + (RCLike.im c : 𝕜) * RCLike.I) := by ring

private lemma evalSlice_adjoint_apply (m k : ℕ) (a : EuclideanSpace 𝕜 (Fin k))
    (z : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    (evalSlice m k a).adjoint z = WithLp.toLp 2 (Sum.elim
      (fun p : Fin m × Fin k ↦
        z.ofLp (Sum.inl p.1) * RCLike.re (a.ofLp p.2) +
          z.ofLp (Sum.inr p.1) * RCLike.im (a.ofLp p.2))
      (fun p : Fin m × Fin k ↦
        -z.ofLp (Sum.inl p.1) * RCLike.im (a.ofLp p.2) +
          z.ofLp (Sum.inr p.1) * RCLike.re (a.ofLp p.2))) := by
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [evalSlice, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_evalSlice_adjoint (m k : ℕ) (p q : EuclideanSpace 𝕜 (Fin k))
    (z₁ z₂ : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    ⟪(evalSlice m k p).adjoint z₁, (evalSlice m k q).adjoint z₂⟫_ℝ =
      ⟪z₁, z₂⟫_ℝ * RCLike.re ⟪p, q⟫_𝕜 +
        (∑ i : Fin m, (z₁.ofLp (Sum.inl i) * z₂.ofLp (Sum.inr i) -
          z₁.ofLp (Sum.inr i) * z₂.ofLp (Sum.inl i))) * RCLike.im ⟪p, q⟫_𝕜 := by
  rw [evalSlice_adjoint_apply, evalSlice_adjoint_apply, PiLp.inner_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_add_distrib]
  have hre : RCLike.re ⟪p, q⟫_𝕜 =
      ∑ j : Fin k, (RCLike.re (p.ofLp j) * RCLike.re (q.ofLp j) +
        RCLike.im (p.ofLp j) * RCLike.im (q.ofLp j)) := by
    rw [PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, RCLike.mul_re, RCLike.conj_re, RCLike.conj_im]
    ring
  have him : RCLike.im ⟪p, q⟫_𝕜 =
      ∑ j : Fin k, (RCLike.re (p.ofLp j) * RCLike.im (q.ofLp j) -
        RCLike.im (p.ofLp j) * RCLike.re (q.ofLp j)) := by
    rw [PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, RCLike.mul_im, RCLike.conj_re, RCLike.conj_im]
    ring
  have hz : ⟪z₁, z₂⟫_ℝ =
      ∑ i : Fin m, (z₁.ofLp (Sum.inl i) * z₂.ofLp (Sum.inl i) +
        z₁.ofLp (Sum.inr i) * z₂.ofLp (Sum.inr i)) := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hz, hre, him, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_evalSlice_adjoint_of_norm_eq_one (m k : ℕ) {p : EuclideanSpace 𝕜 (Fin k)}
    (hp : ‖p‖ = 1) (z : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    ‖(evalSlice m k p).adjoint z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_evalSlice_adjoint]
  have hpp : ⟪p, p⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hp]; simp
  rw [hpp, RCLike.one_re, RCLike.one_im, mul_one, mul_zero, add_zero]

private lemma inner_evalSlice_adjoint_eq_zero (m k : ℕ) {p q : EuclideanSpace 𝕜 (Fin k)}
    (hpq : ⟪p, q⟫_𝕜 = 0) (z₁ z₂ : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    ⟪(evalSlice m k p).adjoint z₁, (evalSlice m k q).adjoint z₂⟫_ℝ = 0 := by
  rw [inner_evalSlice_adjoint, hpq, map_zero, map_zero, mul_zero, mul_zero, add_zero]

/-- Pushforward of `stdGaussian` along a single coisometry is `stdGaussian`. -/
private lemma map_coisometry_stdGaussian' {W V : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (Φ : W →L[ℝ] V) (hΦ : ∀ z : V, ‖Φ.adjoint z‖ = ‖z‖) :
    (stdGaussian W).map Φ = stdGaussian V := by
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian]
  let z : V := (InnerProductSpace.toDual ℝ V).symm L
  have hL : L = InnerProductSpace.toDual ℝ V z :=
    ((InnerProductSpace.toDual ℝ V).apply_symm_apply L).symm
  have hcomp : L.comp Φ = InnerProductSpace.toDual ℝ W (Φ.adjoint z) := by
    ext w
    rw [ContinuousLinearMap.comp_apply, hL, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hcomp, hL, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hΦ z]

/-- Pushforward of `stdGaussian` along two orthogonal coisometries is the product
`(stdGaussian V).prod (stdGaussian V)`. -/
private lemma map_prod_coisometry_stdGaussian {W V : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (Φ₁ Φ₂ : W →L[ℝ] V)
    (hΦ₁ : ∀ z : V, ‖Φ₁.adjoint z‖ = ‖z‖)
    (hΦ₂ : ∀ z : V, ‖Φ₂.adjoint z‖ = ‖z‖)
    (horth : ∀ z₁ z₂ : V, ⟪Φ₁.adjoint z₁, Φ₂.adjoint z₂⟫_ℝ = 0) :
    (stdGaussian W).map (Φ₁.prod Φ₂) = (stdGaussian V).prod (stdGaussian V) := by
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_prod, charFunDual_stdGaussian, charFunDual_stdGaussian,
    charFunDual_stdGaussian, ← Complex.exp_add]
  let L₁ : StrongDual ℝ V := L.comp (ContinuousLinearMap.inl ℝ V V)
  let L₂ : StrongDual ℝ V := L.comp (ContinuousLinearMap.inr ℝ V V)
  let z₁ : V := (InnerProductSpace.toDual ℝ V).symm L₁
  let z₂ : V := (InnerProductSpace.toDual ℝ V).symm L₂
  have hL₁ : L₁ = InnerProductSpace.toDual ℝ V z₁ :=
    ((InnerProductSpace.toDual ℝ V).apply_symm_apply L₁).symm
  have hL₂ : L₂ = InnerProductSpace.toDual ℝ V z₂ :=
    ((InnerProductSpace.toDual ℝ V).apply_symm_apply L₂).symm
  have hcomp : L.comp (Φ₁.prod Φ₂) =
      InnerProductSpace.toDual ℝ W (Φ₁.adjoint z₁ + Φ₂.adjoint z₂) := by
    ext w
    have hsplit : L (Φ₁ w, Φ₂ w) = L₁ (Φ₁ w) + L₂ (Φ₂ w) :=
      (L.comp_inl_add_comp_inr (Φ₁ w, Φ₂ w)).symm
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hsplit, hL₁, hL₂,
      InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  have hn₁ : ‖L₁‖ = ‖z₁‖ := by rw [hL₁, LinearIsometryEquiv.norm_map]
  have hn₂ : ‖L₂‖ = ‖z₂‖ := by rw [hL₂, LinearIsometryEquiv.norm_map]
  have hnorm_sq : ‖L.comp (Φ₁.prod Φ₂)‖ ^ 2 = ‖L₁‖ ^ 2 + ‖L₂‖ ^ 2 := by
    rw [hcomp, LinearIsometryEquiv.norm_map, norm_add_sq_real, horth z₁ z₂, hΦ₁ z₁, hΦ₂ z₂,
      hn₁, hn₂]
    ring
  congr 1
  change (- (‖L.comp (Φ₁.prod Φ₂)‖ : ℂ) ^ 2 / 2) =
    -(‖L₁‖ : ℂ) ^ 2 / 2 + -(‖L₂‖ : ℂ) ^ 2 / 2
  have hcast : ((‖L.comp (Φ₁.prod Φ₂)‖ : ℂ) ^ 2) = (‖L₁‖ : ℂ) ^ 2 + (‖L₂‖ : ℂ) ^ 2 := by
    exact_mod_cast hnorm_sq
  rw [hcast]
  ring

/-- Lower bound `√(log m) / 64 ≤ ∫ z, ‖J₀ (realToRCLikeCLM m z)‖ ∂stdGaussian V` from an operator
`J₀ : EuclideanSpace 𝕜 (Fin m) →L[𝕜] F` with `1 / 2 ≤ ‖J₀ (e j)‖` on the standard basis. -/
private lemma sqrt_log_div_le_integral_norm_realToRCLike {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {m : ℕ} (hm : 0 < m)
    (J₀ : EuclideanSpace 𝕜 (Fin m) →L[𝕜] F)
    (hJ₀_basis : ∀ j : Fin m, (1 / 2 : ℝ) ≤ ‖J₀ (EuclideanSpace.single j (1 : 𝕜))‖) :
    √(Real.log (m : ℝ)) / 64 ≤
      ∫ z, ‖J₀ (realToRCLikeCLM m z)‖ ∂stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin m)) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let ι₁ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin m) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (Sum.elim x.ofLp (fun _ ↦ 0))
        map_add' := fun x y ↦ by ext s; rcases s with i | i <;> simp [PiLp.add_apply]
        map_smul' := fun r x ↦ by ext s; rcases s with i | i <;> simp [PiLp.smul_apply] }
  let π₁ : EuclideanSpace ℝ (Fin m ⊕ Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i))
        map_add' := fun _ _ ↦ by ext i; simp [PiLp.add_apply]
        map_smul' := fun _ _ ↦ by ext i; simp [PiLp.smul_apply] }
  have hπ₁_adj : ∀ x : EuclideanSpace ℝ (Fin m), π₁.adjoint x = ι₁ x := fun x ↦ by
    apply ext_inner_left ℝ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply,
      Fintype.sum_sum_type]
    simp [π₁, ι₁, RCLike.inner_apply]
  have hπ₁_coiso : ∀ x : EuclideanSpace ℝ (Fin m), ‖π₁.adjoint x‖ = ‖x‖ := fun x ↦ by
    rw [hπ₁_adj, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    simp [ι₁]
  let flip : EuclideanSpace ℝ (Fin m ⊕ Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin m) :=
    { toFun := fun z ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ z.ofLp (Sum.inl i))
        (fun i ↦ -z.ofLp (Sum.inr i)))
      invFun := fun z ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ z.ofLp (Sum.inl i))
        (fun i ↦ -z.ofLp (Sum.inr i)))
      left_inv := fun z ↦ by ext s; rcases s with i | i <;> simp
      right_inv := fun z ↦ by ext s; rcases s with i | i <;> simp
      map_add' := fun x y ↦ by
        ext s
        rcases s with i | i
        · simp [PiLp.add_apply]
        · simp [PiLp.add_apply]; ring
      map_smul' := fun r x ↦ by ext s; rcases s with i | i <;> simp [PiLp.smul_apply]
      norm_map' := fun z ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp }
  let p : Seminorm ℝ (EuclideanSpace ℝ (Fin m ⊕ Fin m)) := pulledSeminorm (𝕜 := 𝕜) J₀
  let p₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin m)) := p.comp ι₁.toLinearMap
  let b_std := EuclideanSpace.basisFun (Fin m) ℝ
  have hp₁_basis : ∀ j : Fin m, (1 / 2 : ℝ) ≤ p₁ (b_std j) := fun j ↦ by
    have heq : realToRCLikeCLM (𝕜 := 𝕜) m (ι₁ (b_std j)) = EuclideanSpace.single j (1 : 𝕜) := by
      ext i
      simp only [realToRCLikeCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        fromRealCoords, ι₁, LinearMap.coe_toContinuousLinearMap', b_std,
        EuclideanSpace.basisFun_apply, Sum.elim_inl, Sum.elim_inr, RCLike.ofReal_zero, zero_mul,
        add_zero, PiLp.ofLp_single, Pi.single_apply]
      split_ifs with hij
      · subst hij; simp
      · simp
    change (1 / 2 : ℝ) ≤ ‖J₀ (realToRCLikeCLM (𝕜 := 𝕜) m (ι₁ (b_std j)))‖
    rw [heq]
    exact hJ₀_basis j
  have hM₁ : √(Real.log (m : ℝ)) / 64 ≤ ∫ x, p₁ x ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
    have h := p₁.mul_sqrt_log_finrank_div_le_integral_seminorm_stdGaussian b_std
      (by norm_num) hp₁_basis
    rw [finrank_euclideanSpace_fin] at h
    linarith [show (1 / 2 : ℝ) * √(Real.log (m : ℝ)) / 32 = √(Real.log (m : ℝ)) / 64 by ring]
  have hint : Integrable (fun z ↦ p z) (stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin m))) :=
    p.integrable_seminorm_stdGaussian
  have hp_cont : Continuous (fun z : EuclideanSpace ℝ (Fin m ⊕ Fin m) ↦ p z) := by
    change Continuous (fun z : EuclideanSpace ℝ (Fin m ⊕ Fin m) ↦ ‖J₀ (realToRCLikeCLM m z)‖)
    fun_prop
  have hp₁_cont : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ p₁ x) := by
    change Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖J₀ (realToRCLikeCLM m (ι₁ x))‖)
    fun_prop
  have hflip_int :
      ∫ z, p (flip z) ∂stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin m)) =
        ∫ z, p z ∂stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin m)) := by
    conv_rhs => rw [← stdGaussian_map flip]
    rw [integral_map flip.continuous.aemeasurable hp_cont.aestronglyMeasurable]
  have hproj_int :
      ∫ z, p₁ (π₁ z) ∂stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin m)) =
        ∫ x, p₁ x ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
    conv_rhs => rw [← map_coisometry_stdGaussian' π₁ hπ₁_coiso]
    rw [integral_map π₁.continuous.aemeasurable hp₁_cont.aestronglyMeasurable]
  have hpt : ∀ z : EuclideanSpace ℝ (Fin m ⊕ Fin m), 2 * p₁ (π₁ z) ≤ p z + p (flip z) := fun z ↦ by
    have hsum : z + flip z = (2 : ℝ) • ι₁ (π₁ z) := by
      ext s
      rcases s with i | i <;> simp [flip, ι₁, π₁, PiLp.add_apply, PiLp.smul_apply]
      ring
    have h2 : 2 * p₁ (π₁ z) = p ((2 : ℝ) • ι₁ (π₁ z)) := by
      change 2 * p (ι₁ (π₁ z)) = p ((2 : ℝ) • ι₁ (π₁ z))
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos two_pos]
    rw [h2, ← hsum]
    exact map_add_le_add p z (flip z)
  have hint_flip :
      Integrable (fun z ↦ p (flip z)) (stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin m))) :=
    (p.comp flip.toLinearMap).integrable_seminorm_stdGaussian
  have hint_proj :
      Integrable (fun z ↦ 2 * p₁ (π₁ z)) (stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin m))) :=
    ((p.comp (ι₁.comp π₁).toLinearMap).integrable_seminorm_stdGaussian).const_mul 2
  have hineq := integral_mono hint_proj (hint.add hint_flip) hpt
  rw [integral_const_mul] at hineq
  have hadd_eq :
      ∫ z, ((fun z ↦ p z) + (fun z ↦ p (flip z))) z
          ∂stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin m)) =
        (∫ z, p z ∂stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin m))) +
          ∫ z, p (flip z) ∂stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin m)) :=
    integral_add hint hint_flip
  rw [hadd_eq, hproj_int, hflip_int] at hineq
  change √(Real.log (m : ℝ)) / 64 ≤ ∫ z, p z ∂stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin m))
  linarith

/-- **Schechtman's sub-Gaussian increment tail bound.** For a contraction
`J₀ : EuclideanSpace 𝕜 (Fin m) →L[𝕜] F` and unit vectors `u, v ∈ EuclideanSpace 𝕜 (Fin k)` with
`‖u - v‖ ≤ ρ` (`0 < ρ`), the difference `‖J₀ (op w u)‖ - ‖J₀ (op w v)‖` has Gaussian tails of scale
`ρ` under `stdGaussian W`. -/
private lemma measureReal_stdGaussian_sub_norm_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {m k : ℕ}
    (J₀ : EuclideanSpace 𝕜 (Fin m) →L[𝕜] F) (hJ₀ : ‖J₀‖ ≤ 1)
    {u v : EuclideanSpace 𝕜 (Fin k)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {ρ t : ℝ} (hρ : 0 < ρ) (huv : ‖u - v‖ ≤ ρ) (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ ((Fin m × Fin k) ⊕ (Fin m × Fin k)))).real
        {w | t ≤ |‖J₀ (gaussianOp m k w u)‖ - ‖J₀ (gaussianOp m k w v)‖|} ≤
      2 * Real.exp (-2 * t ^ 2 / (Real.pi ^ 2 * ρ ^ 2)) := by
  let W := EuclideanSpace ℝ ((Fin m × Fin k) ⊕ (Fin m × Fin k))
  let V := EuclideanSpace ℝ (Fin m ⊕ Fin m)
  -- Phase-rotate `v` so that `⟪u, v'⟫_𝕜` is real nonnegative, without increasing `‖u - v‖` or
  -- changing `‖J₀ (op w v)‖`.
  let α : 𝕜 := ⟪u, v⟫_𝕜
  let lam : 𝕜 := if α = 0 then 1 else starRingEnd 𝕜 α / (‖α‖ : 𝕜)
  have hlam_norm : ‖lam‖ = 1 := by
    dsimp [lam]
    split_ifs with hα
    · simp
    · rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hα),
        div_self (norm_ne_zero_iff.mpr hα)]
  let v' : EuclideanSpace 𝕜 (Fin k) := lam • v
  have hv'_norm : ‖v'‖ = 1 := by rw [norm_smul, hlam_norm, hv, mul_one]
  have hinner_uv' : ⟪u, v'⟫_𝕜 = (‖α‖ : 𝕜) := by
    dsimp [v', lam]
    rw [inner_smul_right]
    split_ifs with hα
    · simp [α, hα]
    · have hα_ne : (‖α‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα)
      calc (starRingEnd 𝕜 α / (‖α‖ : 𝕜)) * α
          = (starRingEnd 𝕜 α * α) / (‖α‖ : 𝕜) := div_mul_eq_mul_div _ _ _
        _ = (‖α‖ : 𝕜) ^ 2 / (‖α‖ : 𝕜) := by rw [RCLike.conj_mul]
        _ = (‖α‖ : 𝕜) := by rw [sq, mul_div_cancel_right₀ _ hα_ne]
  have huv'_le : ‖u - v'‖ ≤ ‖u - v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq (𝕜 := 𝕜) u v',
      norm_sub_sq (𝕜 := 𝕜) u v, hu, hv, hv'_norm, hinner_uv', RCLike.ofReal_re]
    linarith [RCLike.re_le_norm α]
  have hnorm_v' : ∀ w : W, ‖J₀ (gaussianOp m k w v')‖ = ‖J₀ (gaussianOp m k w v)‖ := fun w ↦ by
    dsimp [v']
    rw [map_smul, map_smul, norm_smul, hlam_norm, one_mul]
  have hset_eq : {w : W | t ≤ |‖J₀ (gaussianOp m k w u)‖ - ‖J₀ (gaussianOp m k w v)‖|} =
      {w : W | t ≤ |‖J₀ (gaussianOp m k w u)‖ - ‖J₀ (gaussianOp m k w v')‖|} := by
    ext w; simp [hnorm_v' w]
  rw [hset_eq]
  -- Orthogonal midpoint decomposition `p₀ = (u + v') / 2`, `q₀ = (u - v') / 2`.
  let p₀ : EuclideanSpace 𝕜 (Fin k) := ((2⁻¹ : ℝ) : 𝕜) • (u + v')
  let q₀ : EuclideanSpace 𝕜 (Fin k) := ((2⁻¹ : ℝ) : 𝕜) • (u - v')
  have hpq_orth : ⟪p₀, q₀⟫_𝕜 = 0 := by
    dsimp [p₀, q₀]
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu, hv'_norm,
      ← inner_conj_symm v' u, hinner_uv', RCLike.conj_ofReal]
    simp
  have h2 : ((2⁻¹ : ℝ) : 𝕜) * (2 : 𝕜) = 1 := by
    rw [RCLike.ofReal_inv, RCLike.ofReal_ofNat, inv_mul_cancel₀ two_ne_zero]
  have hpq_add : p₀ + q₀ = u := by
    dsimp [p₀, q₀]
    rw [← smul_add, show (u + v') + (u - v') = (2 : 𝕜) • u by module, smul_smul, h2, one_smul]
  have hpq_sub : p₀ - q₀ = v' := by
    dsimp [p₀, q₀]
    rw [← smul_sub, show (u + v') - (u - v') = (2 : 𝕜) • v' by module, smul_smul, h2, one_smul]
  -- Handle degenerate cases `p₀ = 0` or `q₀ = 0` where the difference vanishes identically.
  by_cases hdeg : p₀ = 0 ∨ q₀ = 0
  · have hzero : ∀ w : W, |‖J₀ (gaussianOp m k w u)‖ - ‖J₀ (gaussianOp m k w v')‖| = 0 := fun w ↦ by
      rcases hdeg with hp0 | hq0
      · have huv_neg : v' = -u := by rw [← hpq_sub, ← hpq_add, hp0, zero_sub, zero_add]
        rw [huv_neg, map_neg, map_neg, norm_neg, sub_self, abs_zero]
      · have huv_eq : v' = u := by rw [← hpq_sub, ← hpq_add, hq0, sub_zero, add_zero]
        rw [huv_eq, sub_self, abs_zero]
    rcases ht.eq_or_lt with rfl | ht_pos
    · calc (stdGaussian W).real _
          ≤ (stdGaussian W).real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
        _ ≤ 2 * Real.exp (-2 * (0 : ℝ) ^ 2 / (Real.pi ^ 2 * ρ ^ 2)) := by
            have : -2 * (0 : ℝ) ^ 2 / (Real.pi ^ 2 * ρ ^ 2) = 0 := by simp
            rw [this, Real.exp_zero]; norm_num
    · have hempty : {w : W | t ≤ |‖J₀ (gaussianOp m k w u)‖ - ‖J₀ (gaussianOp m k w v')‖|} = ∅ := by
        ext w; simp [hzero w, ht_pos.not_ge]
      rw [hempty, measureReal_empty]
      positivity
  -- Nondegenerate case: normalize `p₀` and `q₀` to orthonormal unit vectors `p` and `q`.
  push Not at hdeg
  obtain ⟨hp₀_ne, hq₀_ne⟩ := hdeg
  have hp₀_pos : 0 < ‖p₀‖ := norm_pos_iff.mpr hp₀_ne
  have hq₀_pos : 0 < ‖q₀‖ := norm_pos_iff.mpr hq₀_ne
  let p : EuclideanSpace 𝕜 (Fin k) := ((‖p₀‖⁻¹ : ℝ) : 𝕜) • p₀
  let q : EuclideanSpace 𝕜 (Fin k) := ((‖q₀‖⁻¹ : ℝ) : 𝕜) • q₀
  have hp_norm : ‖p‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hp₀_pos),
      inv_mul_cancel₀ hp₀_pos.ne']
  have hq_norm : ‖q‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hq₀_pos),
      inv_mul_cancel₀ hq₀_pos.ne']
  have hpq_unit_orth : ⟪p, q⟫_𝕜 = 0 := by
    dsimp [p, q]
    rw [inner_smul_left, inner_smul_right, hpq_orth, mul_zero, mul_zero]
  have hp₀_eq : ((‖p₀‖ : ℝ) : 𝕜) • p = p₀ := by
    dsimp [p]
    rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hp₀_pos.ne', RCLike.ofReal_one, one_smul]
  have hq₀_eq : ((‖q₀‖ : ℝ) : 𝕜) • q = q₀ := by
    dsimp [q]
    rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hq₀_pos.ne', RCLike.ofReal_one, one_smul]
  have hq₀_le : 2 * ‖q₀‖ ≤ ρ := by
    have h1 : 2 * ‖q₀‖ = ‖u - v'‖ := by
      dsimp [q₀]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
      ring
    linarith [huv'_le, huv]
  -- Pushforward `(Φ_p, Φ_q)` is `(stdGaussian V).prod (stdGaussian V)`.
  have hprod_law : (stdGaussian W).map ((evalSlice m k p).prod (evalSlice m k q)) =
      (stdGaussian V).prod (stdGaussian V) :=
    map_prod_coisometry_stdGaussian (evalSlice m k p) (evalSlice m k q)
      (norm_evalSlice_adjoint_of_norm_eq_one m k hp_norm)
      (norm_evalSlice_adjoint_of_norm_eq_one m k hq_norm)
      (inner_evalSlice_adjoint_eq_zero m k hpq_unit_orth)
  have hlip_V : LipschitzWith 1 (fun z : V ↦ ‖J₀ (realToRCLikeCLM m z)‖) :=
    lipschitzWith_one_pulledSeminorm (𝕜 := 𝕜) hJ₀
  let f : V → V → ℝ := fun x y ↦
    ‖J₀ (realToRCLikeCLM m (‖p₀‖ • x + ‖q₀‖ • y))‖ -
      ‖J₀ (realToRCLikeCLM m (‖p₀‖ • x - ‖q₀‖ • y))‖
  have hpre : {w : W | t ≤ |‖J₀ (gaussianOp m k w u)‖ - ‖J₀ (gaussianOp m k w v')‖|} =
      ((evalSlice m k p).prod (evalSlice m k q)) ⁻¹' {z : V × V | t ≤ |f z.1 z.2|} := by
    ext w
    change t ≤ |‖J₀ (gaussianOp m k w u)‖ - ‖J₀ (gaussianOp m k w v')‖| ↔
      t ≤ |f (evalSlice m k p w) (evalSlice m k q w)|
    dsimp [f]
    have hu_eq : ‖J₀ (gaussianOp m k w u)‖ =
        ‖J₀ (realToRCLikeCLM m (‖p₀‖ • evalSlice m k p w + ‖q₀‖ • evalSlice m k q w))‖ := by
      conv_lhs =>
        rw [← realToRCLikeCLM_evalSlice, ← hpq_add, evalSlice_add, ← hp₀_eq, ← hq₀_eq,
          evalSlice_ofReal_smul m k ‖p₀‖ p w, evalSlice_ofReal_smul m k ‖q₀‖ q w]
    have hv_eq : ‖J₀ (gaussianOp m k w v')‖ =
        ‖J₀ (realToRCLikeCLM m (‖p₀‖ • evalSlice m k p w - ‖q₀‖ • evalSlice m k q w))‖ := by
      conv_lhs =>
        rw [← realToRCLikeCLM_evalSlice, ← hpq_sub, evalSlice_sub, ← hp₀_eq, ← hq₀_eq,
          evalSlice_ofReal_smul m k ‖p₀‖ p w, evalSlice_ofReal_smul m k ‖q₀‖ q w]
    rw [hu_eq, hv_eq]
  have hmeas_prod : MeasurableSet {z : V × V | t ≤ |f z.1 z.2|} := by
    have hf_cont : Continuous (fun z : V × V ↦ |f z.1 z.2|) := by
      dsimp [f]; fun_prop
    exact (isClosed_le continuous_const hf_cont).measurableSet
  -- For each fixed `x`, `f x` is `ρ`-Lipschitz with mean `0` (odd in `y`), so Gaussian
  -- concentration bounds the slice measure uniformly by `2 exp (-2 t² / (π² ρ²))`.
  set C : ℝ := 2 * Real.exp (-2 * t ^ 2 / (Real.pi ^ 2 * ρ ^ 2))
  have hC_nn : 0 ≤ C := by positivity
  have hslice : ∀ x : V, (stdGaussian V) (Prod.mk x ⁻¹' {z : V × V | t ≤ |f z.1 z.2|}) ≤
      ENNReal.ofReal C := fun x ↦ by
    let ρnn : ℝ≥0 := ⟨ρ, hρ.le⟩
    have hρnn : 0 < ρnn := NNReal.coe_pos.mp hρ
    have hlip : LipschitzWith ρnn (f x) := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      have h1 : |‖J₀ (realToRCLikeCLM m (‖p₀‖ • x + ‖q₀‖ • y₁))‖ -
          ‖J₀ (realToRCLikeCLM m (‖p₀‖ • x + ‖q₀‖ • y₂))‖| ≤ ‖q₀‖ * ‖y₁ - y₂‖ := by
        have hd := hlip_V.dist_le_mul (‖p₀‖ • x + ‖q₀‖ • y₁) (‖p₀‖ • x + ‖q₀‖ • y₂)
        rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at hd
        refine hd.trans_eq ?_
        have hsub : (‖p₀‖ • x + ‖q₀‖ • y₁) - (‖p₀‖ • x + ‖q₀‖ • y₂) = ‖q₀‖ • (y₁ - y₂) := by
          module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hq₀_pos]
      have h2 : |‖J₀ (realToRCLikeCLM m (‖p₀‖ • x - ‖q₀‖ • y₁))‖ -
          ‖J₀ (realToRCLikeCLM m (‖p₀‖ • x - ‖q₀‖ • y₂))‖| ≤ ‖q₀‖ * ‖y₁ - y₂‖ := by
        have hd := hlip_V.dist_le_mul (‖p₀‖ • x - ‖q₀‖ • y₁) (‖p₀‖ • x - ‖q₀‖ • y₂)
        rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at hd
        refine hd.trans_eq ?_
        have hsub : (‖p₀‖ • x - ‖q₀‖ • y₁) - (‖p₀‖ • x - ‖q₀‖ • y₂) = -(‖q₀‖ • (y₁ - y₂)) := by
          module
        rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hq₀_pos]
      have htri : |f x y₁ - f x y₂| ≤
          |‖J₀ (realToRCLikeCLM m (‖p₀‖ • x + ‖q₀‖ • y₁))‖ -
              ‖J₀ (realToRCLikeCLM m (‖p₀‖ • x + ‖q₀‖ • y₂))‖| +
            |‖J₀ (realToRCLikeCLM m (‖p₀‖ • x - ‖q₀‖ • y₁))‖ -
              ‖J₀ (realToRCLikeCLM m (‖p₀‖ • x - ‖q₀‖ • y₂))‖| := by
        dsimp [f]
        calc |(‖J₀ (realToRCLikeCLM m (‖p₀‖ • x + ‖q₀‖ • y₁))‖ -
                  ‖J₀ (realToRCLikeCLM m (‖p₀‖ • x - ‖q₀‖ • y₁))‖) -
                (‖J₀ (realToRCLikeCLM m (‖p₀‖ • x + ‖q₀‖ • y₂))‖ -
                  ‖J₀ (realToRCLikeCLM m (‖p₀‖ • x - ‖q₀‖ • y₂))‖)|
            = |(‖J₀ (realToRCLikeCLM m (‖p₀‖ • x + ‖q₀‖ • y₁))‖ -
                  ‖J₀ (realToRCLikeCLM m (‖p₀‖ • x + ‖q₀‖ • y₂))‖) -
                (‖J₀ (realToRCLikeCLM m (‖p₀‖ • x - ‖q₀‖ • y₁))‖ -
                  ‖J₀ (realToRCLikeCLM m (‖p₀‖ • x - ‖q₀‖ • y₂))‖)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      calc |f x y₁ - f x y₂| ≤ 2 * ‖q₀‖ * ‖y₁ - y₂‖ := by linarith
        _ ≤ (ρnn : ℝ) * ‖y₁ - y₂‖ :=
            mul_le_mul_of_nonneg_right hq₀_le (norm_nonneg _)
    have hmean : ∫ y, f x y ∂stdGaussian V = 0 := by
      have hneg : ∫ y, f x (-y) ∂stdGaussian V = ∫ y, f x y ∂stdGaussian V := by
        conv_rhs => rw [← stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := V))]
        rw [integral_map (LinearIsometryEquiv.neg ℝ (E := V)).continuous.aemeasurable
          hlip.continuous.aestronglyMeasurable]
        rfl
      have hodd : ∀ y : V, f x (-y) = -f x y := fun y ↦ by
        dsimp [f]
        rw [smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
        ring
      simp_rw [hodd, integral_neg] at hneg
      linarith
    have hconc := Probability.measureReal_stdGaussian_setOf_le_abs_sub_integral_le_of_lipschitz
      hlip hρnn ht
    rw [hmean] at hconc
    simp only [sub_zero] at hconc
    have hset_slice : Prod.mk x ⁻¹' {z : V × V | t ≤ |f z.1 z.2|} = {y : V | t ≤ |f x y|} := rfl
    rw [hset_slice]
    have hfin : (stdGaussian V) {y : V | t ≤ |f x y|} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hconc
  have hmeas_le : (stdGaussian W)
      {w : W | t ≤ |‖J₀ (gaussianOp m k w u)‖ - ‖J₀ (gaussianOp m k w v')‖|} ≤
      ENNReal.ofReal C := by
    rw [hpre, ← Measure.map_apply ((evalSlice m k p).prod (evalSlice m k q)).measurable hmeas_prod,
      hprod_law, Measure.prod_apply hmeas_prod]
    calc ∫⁻ x, (stdGaussian V) (Prod.mk x ⁻¹' {z : V × V | t ≤ |f z.1 z.2|}) ∂stdGaussian V
        ≤ ∫⁻ _, ENNReal.ofReal C ∂stdGaussian V := lintegral_mono hslice
      _ = ENNReal.ofReal C := by simp
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hC_nn hmeas_le

end GaussianOperator

/-! ### Section 4: Schechtman dyadic chaining and Banach–Mazur conversion -/

section SchechtmanChaining

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma nine_div_four_pow_ge_succ (r : ℕ) : (r : ℝ) + 1 ≤ (9 / 4 : ℝ) ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    push_cast
    rw [pow_succ]
    nlinarith

private lemma two_pow_mul_inv_pow_le {a b c : ℕ} (h : a + c ≤ b) :
    (2 : ℝ) ^ a * (2 : ℝ)⁻¹ ^ b ≤ (2 : ℝ)⁻¹ ^ c := by
  have h1 : (2 : ℝ)⁻¹ ^ b ≤ (2 : ℝ)⁻¹ ^ (a + c) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) h
  calc (2 : ℝ) ^ a * (2 : ℝ)⁻¹ ^ b
      ≤ (2 : ℝ) ^ a * (2 : ℝ)⁻¹ ^ (a + c) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((2 : ℝ) * 2⁻¹) ^ a * (2 : ℝ)⁻¹ ^ c := by rw [pow_add, mul_pow]; ring
    _ = (2 : ℝ)⁻¹ ^ c := by norm_num

private lemma partial_sum_three_fourths_le (R : ℕ) :
    ∑ r ∈ Finset.range R, (3 / 4 : ℝ) ^ r ≤ 4 := by
  have hgeom := geom_sum_eq (show (3 / 4 : ℝ) ≠ 1 by norm_num) R
  rw [hgeom]
  have hpos : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ R := by positivity
  have hrew : ((3 / 4 : ℝ) ^ R - 1) / (3 / 4 - 1) = 4 - 4 * (3 / 4 : ℝ) ^ R := by ring
  linarith

/-- **Schechtman's dyadic Gaussian chaining theorem over `ℝ` and `ℂ`.** Let
`J₀ : EuclideanSpace 𝕜 (Fin m) →L[𝕜] F` be a contraction (`‖J₀‖ ≤ 1`, `0 < m`) satisfying
`1 / 2 ≤ ‖J₀ (e j)‖` on the standard basis. Whenever `0 < k`, `0 < δ`, and
`24 * k * log 2 ≤ δ ^ 2 * log m / (131072 * π ^ 2)`, there exists a `𝕜`-linear map
`T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] F` such that
`(1 - δ) * ‖a‖ ≤ ‖T a‖ ≤ (1 + δ) * ‖a‖` for all `a : EuclideanSpace 𝕜 (Fin k)`. -/
theorem exists_almost_euclidean_embedding_schechtman {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (J₀ : EuclideanSpace 𝕜 (Fin m) →L[𝕜] F) (hJ₀ : ‖J₀‖ ≤ 1)
    (hJ₀_basis : ∀ j : Fin m, (1 / 2 : ℝ) ≤ ‖J₀ (EuclideanSpace.single j (1 : 𝕜))‖)
    {δ : ℝ} (hδ : 0 < δ)
    (hdim : 24 * (k : ℝ) * Real.log 2 ≤ δ ^ 2 * Real.log (m : ℝ) / (131072 * Real.pi ^ 2)) :
    ∃ T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] F,
      ∀ a : EuclideanSpace 𝕜 (Fin k), (1 - δ) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1 + δ) * ‖a‖ := by
  classical
  let V := EuclideanSpace ℝ (Fin m ⊕ Fin m)
  let W := EuclideanSpace ℝ ((Fin m × Fin k) ⊕ (Fin m × Fin k))
  set M : ℝ := ∫ z, ‖J₀ (realToRCLikeCLM m z)‖ ∂stdGaussian V
  have hM_ge : √(Real.log (m : ℝ)) / 64 ≤ M :=
    sqrt_log_div_le_integral_norm_realToRCLike hm J₀ hJ₀_basis
  have hlogm_pos : 0 < Real.log (m : ℝ) := by
    have h24 : 0 < 24 * (k : ℝ) * Real.log 2 := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    have hden : 0 < 131072 * Real.pi ^ 2 := by positivity
    have hnum : 0 < δ ^ 2 * Real.log (m : ℝ) := by
      have := h24.trans_le hdim
      rwa [lt_div_iff₀ hden, zero_mul] at this
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hδ)).mp hnum
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge
  have hM_sq : Real.log (m : ℝ) / 4096 ≤ M ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ √(Real.log (m : ℝ)) / 64) hM_ge 2
    rwa [div_pow, Real.sq_sqrt hlogm_pos.le, show (64 : ℝ) ^ 2 = 4096 by norm_num] at hsq
  have hkey : 24 * (k : ℝ) * Real.log 2 ≤ δ ^ 2 * M ^ 2 / (32 * Real.pi ^ 2) := by
    calc 24 * (k : ℝ) * Real.log 2
        ≤ δ ^ 2 * Real.log (m : ℝ) / (131072 * Real.pi ^ 2) := hdim
      _ = (δ ^ 2 / (32 * Real.pi ^ 2)) * (Real.log (m : ℝ) / 4096) := by ring
      _ ≤ (δ ^ 2 / (32 * Real.pi ^ 2)) * M ^ 2 :=
          mul_le_mul_of_nonneg_left hM_sq (by positivity)
      _ = δ ^ 2 * M ^ 2 / (32 * Real.pi ^ 2) := by ring
  -- Construct dyadic sphere nets `N r` of mesh `η r = 2^{-(r + 1)}`.
  let η : ℕ → ℝ≥0 := fun r ↦ (2 : ℝ≥0)⁻¹ ^ (r + 1)
  have hη_ne : ∀ r, η r ≠ 0 := fun r ↦ pow_ne_zero _ (inv_ne_zero two_ne_zero)
  have hnet_exists : ∀ r : ℕ, ∃ N : Finset (EuclideanSpace 𝕜 (Fin k)),
      (N : Set (EuclideanSpace 𝕜 (Fin k))) ⊆ sphere 0 1 ∧
      IsCover (η r) (sphere (0 : EuclideanSpace 𝕜 (Fin k)) 1) N ∧
      (N.card : ℝ) ≤ (2 : ℝ) ^ ((r + 3) * (2 * k)) := fun r ↦ by
    obtain ⟨N, hNsub, hNcov, hNcard⟩ :=
      exists_finset_isCover_sphere_euclideanSpace_rclike (𝕜 := 𝕜) (k := k) (hη_ne r)
    refine ⟨N, hNsub, hNcov, hNcard.trans ?_⟩
    have hbase : 1 + 2 / ((η r : ℝ≥0) : ℝ) ≤ (2 : ℝ) ^ (r + 3) := by
      have hη_val : ((η r : ℝ≥0) : ℝ) = (2 : ℝ)⁻¹ ^ (r + 1) := by simp [η]
      rw [hη_val, inv_pow, div_inv_eq_mul, show (2 : ℝ) * 2 ^ (r + 1) = 2 ^ (r + 2) by ring]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 2) := one_le_pow₀ one_le_two
      have h2 : (2 : ℝ) ^ (r + 3) = 2 * (2 : ℝ) ^ (r + 2) := pow_succ' 2 (r + 2)
      linarith
    calc (1 + 2 / ((η r : ℝ≥0) : ℝ)) ^ (2 * k)
        ≤ ((2 : ℝ) ^ (r + 3)) ^ (2 * k) := pow_le_pow_left₀ (by positivity) hbase _
      _ = (2 : ℝ) ^ ((r + 3) * (2 * k)) := (pow_mul _ _ _).symm
  choose N hN_sub hN_cov hN_card using hnet_exists
  -- Level-0 bad event on `N 0`.
  let B₀ : Set W := ⋃ v ∈ N 0, {w : W | (δ / 2) * M ≤ |‖J₀ (gaussianOp m k w v)‖ - M|}
  -- Level-`r` chaining bad event on close pairs in `N r × N (r + 1)`.
  let t : ℕ → ℝ := fun r ↦ (δ * M / 8) * (3 / 4 : ℝ) ^ r
  let pairs : ℕ → Finset (EuclideanSpace 𝕜 (Fin k) × EuclideanSpace 𝕜 (Fin k)) := fun r ↦
    (N r ×ˢ N (r + 1)).filter (fun p ↦ ‖p.1 - p.2‖ ≤ (2 : ℝ)⁻¹ ^ r)
  let Bstep : ℕ → Set W := fun r ↦
    ⋃ p ∈ pairs r, {w : W | t r ≤ |‖J₀ (gaussianOp m k w p.1)‖ - ‖J₀ (gaussianOp m k w p.2)‖|}
  -- Bound `(stdGaussian W) B₀ ≤ 1 / 4`.
  have hB₀_real : (stdGaussian W).real B₀ ≤ 1 / 4 := by
    have hlip_V : LipschitzWith 1 (fun z : V ↦ ‖J₀ (realToRCLikeCLM m z)‖) :=
      lipschitzWith_one_pulledSeminorm (𝕜 := 𝕜) hJ₀
    have hv_prob : ∀ v ∈ N 0,
        (stdGaussian W).real {w : W | (δ / 2) * M ≤ |‖J₀ (gaussianOp m k w v)‖ - M|} ≤
          2 * Real.exp (-(δ ^ 2 * M ^ 2 / (2 * Real.pi ^ 2))) := fun v hv ↦ by
      have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sub 0 hv)
      have hmap := map_coisometry_stdGaussian' (evalSlice m k v)
        (norm_evalSlice_adjoint_of_norm_eq_one m k hv1)
      have hpre : {w : W | (δ / 2) * M ≤ |‖J₀ (gaussianOp m k w v)‖ - M|} =
          evalSlice m k v ⁻¹' {z : V | (δ / 2) * M ≤ |‖J₀ (realToRCLikeCLM m z)‖ - M|} := by
        ext w
        change (δ / 2) * M ≤ |‖J₀ (gaussianOp m k w v)‖ - M| ↔
          (δ / 2) * M ≤ |‖J₀ (realToRCLikeCLM m (evalSlice m k v w))‖ - M|
        rw [realToRCLikeCLM_evalSlice]
      have hmeasV : MeasurableSet {z : V | (δ / 2) * M ≤ |‖J₀ (realToRCLikeCLM m z)‖ - M|} :=
        (isClosed_le continuous_const (by fun_prop)).measurableSet
      rw [hpre, Measure.real, ← Measure.map_apply (evalSlice m k v).measurable hmeasV, hmap]
      have hconc := Probability.measureReal_stdGaussian_setOf_le_abs_sub_integral_le_of_lipschitz
        hlip_V one_pos (show 0 ≤ (δ / 2) * M by positivity)
      refine hconc.trans_eq ?_
      congr 2; simp only [NNReal.coe_one, one_pow, mul_one]; ring
    have hexp_le : Real.exp (-(δ ^ 2 * M ^ 2 / (2 * Real.pi ^ 2))) ≤ (2 : ℝ)⁻¹ ^ (24 * k) := by
      have h1 : (24 * k : ℝ) * Real.log 2 ≤ δ ^ 2 * M ^ 2 / (2 * Real.pi ^ 2) := by
        have hpos : 0 ≤ δ ^ 2 * M ^ 2 / (32 * Real.pi ^ 2) := by positivity
        linarith [show δ ^ 2 * M ^ 2 / (2 * Real.pi ^ 2) =
          16 * (δ ^ 2 * M ^ 2 / (32 * Real.pi ^ 2)) by ring]
      calc Real.exp (-(δ ^ 2 * M ^ 2 / (2 * Real.pi ^ 2)))
          ≤ Real.exp (-((24 * k : ℕ) * Real.log 2)) :=
            Real.exp_le_exp.mpr (by push_cast; linarith)
        _ = (Real.exp (-Real.log 2)) ^ (24 * k) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ = (2 : ℝ)⁻¹ ^ (24 * k) := by rw [Real.exp_neg, Real.exp_log two_pos]
    calc (stdGaussian W).real B₀
        ≤ ∑ v ∈ N 0, (stdGaussian W).real {w : W | (δ / 2) * M ≤ |‖J₀ (gaussianOp m k w v)‖ - M|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ N 0, (2 * Real.exp (-(δ ^ 2 * M ^ 2 / (2 * Real.pi ^ 2)))) :=
          Finset.sum_le_sum hv_prob
      _ = ((N 0).card : ℝ) * (2 * Real.exp (-(δ ^ 2 * M ^ 2 / (2 * Real.pi ^ 2)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (3 * (2 * k)) * (2 * (2 : ℝ)⁻¹ ^ (24 * k)) := by
          gcongr
          simpa using hN_card 0
      _ = (2 : ℝ) ^ (6 * k + 1) * (2 : ℝ)⁻¹ ^ (24 * k) := by
          rw [pow_succ]; ring
      _ ≤ (2 : ℝ)⁻¹ ^ 2 := two_pow_mul_inv_pow_le (by omega)
      _ = 1 / 4 := by norm_num
  -- Bound `(stdGaussian W) (Bstep r) ≤ (2⁻¹) ^ (r + 3)` for every `r : ℕ`.
  have hBstep_real : ∀ r : ℕ, (stdGaussian W).real (Bstep r) ≤ (2 : ℝ)⁻¹ ^ (r + 3) := fun r ↦ by
    have hρ_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ r := by positivity
    have ht_nn : 0 ≤ t r := by dsimp [t]; positivity
    have hp_prob : ∀ p ∈ pairs r,
        (stdGaussian W).real
            {w : W | t r ≤ |‖J₀ (gaussianOp m k w p.1)‖ - ‖J₀ (gaussianOp m k w p.2)‖|} ≤
          2 * Real.exp (-(δ ^ 2 * M ^ 2 / (32 * Real.pi ^ 2) * (9 / 4 : ℝ) ^ r)) := fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_product] at hp
      have hp1 : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sub r hp.1.1)
      have hp2 : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sub (r + 1) hp.1.2)
      have hinc := measureReal_stdGaussian_sub_norm_le J₀ hJ₀ hp1 hp2 hρ_pos hp.2 ht_nn
      refine hinc.trans_eq ?_
      congr 2
      dsimp [t]
      have hpow : ((3 / 4 : ℝ) ^ r) ^ 2 / ((2 : ℝ)⁻¹ ^ r) ^ 2 = (9 / 4 : ℝ) ^ r := by
        rw [← pow_mul, ← pow_mul, mul_comm r 2, pow_mul, pow_mul, ← div_pow]
        congr 1; norm_num
      calc -2 * ((δ * M / 8) * (3 / 4 : ℝ) ^ r) ^ 2 / (Real.pi ^ 2 * ((2 : ℝ)⁻¹ ^ r) ^ 2)
          = -(δ ^ 2 * M ^ 2 / (32 * Real.pi ^ 2) *
              (((3 / 4 : ℝ) ^ r) ^ 2 / ((2 : ℝ)⁻¹ ^ r) ^ 2)) := by ring
        _ = -(δ ^ 2 * M ^ 2 / (32 * Real.pi ^ 2) * (9 / 4 : ℝ) ^ r) := by rw [hpow]
    have hexp_le : Real.exp (-(δ ^ 2 * M ^ 2 / (32 * Real.pi ^ 2) * (9 / 4 : ℝ) ^ r)) ≤
        (2 : ℝ)⁻¹ ^ (24 * (r + 1) * k) := by
      have h1 : ((24 * (r + 1) * k : ℕ) : ℝ) * Real.log 2 ≤
          δ ^ 2 * M ^ 2 / (32 * Real.pi ^ 2) * (9 / 4 : ℝ) ^ r := by
        calc ((24 * (r + 1) * k : ℕ) : ℝ) * Real.log 2
            = (24 * (k : ℝ) * Real.log 2) * ((r : ℝ) + 1) := by push_cast; ring
          _ ≤ (δ ^ 2 * M ^ 2 / (32 * Real.pi ^ 2)) * (9 / 4 : ℝ) ^ r :=
              mul_le_mul hkey (nine_div_four_pow_ge_succ r) (by positivity) (by positivity)
      calc Real.exp (-(δ ^ 2 * M ^ 2 / (32 * Real.pi ^ 2) * (9 / 4 : ℝ) ^ r))
          ≤ Real.exp (-(((24 * (r + 1) * k : ℕ) : ℝ) * Real.log 2)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-Real.log 2)) ^ (24 * (r + 1) * k) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ = (2 : ℝ)⁻¹ ^ (24 * (r + 1) * k) := by rw [Real.exp_neg, Real.exp_log two_pos]
    have hcard_pairs : ((pairs r).card : ℝ) ≤ (2 : ℝ) ^ ((4 * r + 14) * k) := by
      have h1 : (pairs r).card ≤ (N r).card * (N (r + 1)).card := by
        simpa [Finset.card_product] using Finset.card_filter_le (N r ×ˢ N (r + 1)) _
      calc ((pairs r).card : ℝ)
          ≤ ((N r).card : ℝ) * ((N (r + 1)).card : ℝ) := by exact_mod_cast h1
        _ ≤ (2 : ℝ) ^ ((r + 3) * (2 * k)) * (2 : ℝ) ^ ((r + 1 + 3) * (2 * k)) :=
            mul_le_mul (hN_card r) (hN_card (r + 1)) (Nat.cast_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ ((4 * r + 14) * k) := by
            rw [← pow_add]; congr 1; ring
    calc (stdGaussian W).real (Bstep r)
        ≤ ∑ p ∈ pairs r,
            (stdGaussian W).real
              {w : W | t r ≤ |‖J₀ (gaussianOp m k w p.1)‖ - ‖J₀ (gaussianOp m k w p.2)‖|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ pairs r,
            (2 * Real.exp (-(δ ^ 2 * M ^ 2 / (32 * Real.pi ^ 2) * (9 / 4 : ℝ) ^ r))) :=
          Finset.sum_le_sum hp_prob
      _ = ((pairs r).card : ℝ) *
            (2 * Real.exp (-(δ ^ 2 * M ^ 2 / (32 * Real.pi ^ 2) * (9 / 4 : ℝ) ^ r))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ ((4 * r + 14) * k) * (2 * (2 : ℝ)⁻¹ ^ (24 * (r + 1) * k)) := by gcongr
      _ = (2 : ℝ) ^ ((4 * r + 14) * k + 1) * (2 : ℝ)⁻¹ ^ (24 * (r + 1) * k) := by
          rw [pow_succ]; ring
      _ ≤ (2 : ℝ)⁻¹ ^ (r + 3) := two_pow_mul_inv_pow_le (by
          have hk1 : 1 ≤ k := hk
          nlinarith)
  -- Total bad probability is strictly less than `1` in `ℝ≥0∞`.
  let Bad : Set W := B₀ ∪ ⋃ r : ℕ, Bstep r
  have hBad_lt : (stdGaussian W) Bad < 1 := by
    have hB₀_enn : (stdGaussian W) B₀ ≤ ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hB₀_real
    have hBstep_enn : ∀ r : ℕ, (stdGaussian W) (Bstep r) ≤ (2⁻¹ : ℝ≥0∞) ^ (r + 3) := fun r ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hpow : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (r + 3)) = (2⁻¹ : ℝ≥0∞) ^ (r + 3) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
          ENNReal.ofReal_ofNat]
      rw [← hpow]
      exact ENNReal.ofReal_le_ofReal (hBstep_real r)
    have hsum_enn : ∑' r : ℕ, (2⁻¹ : ℝ≥0∞) ^ (r + 3) = ENNReal.ofReal (1 / 4) := by
      have hsplit : (fun r : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (r + 3)) =
          fun r : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ 3 * (2⁻¹ : ℝ≥0∞) ^ r := by
        ext r; rw [pow_add, mul_comm]
      rw [hsplit, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      have h14 : ENNReal.ofReal (1 / 4 : ℝ) = (2⁻¹ : ℝ≥0∞) ^ 2 := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 by norm_num, ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [h14, pow_succ, mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    have hhalf_lt : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) < 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
    calc (stdGaussian W) Bad
        ≤ (stdGaussian W) B₀ + (stdGaussian W) (⋃ r : ℕ, Bstep r) := measure_union_le _ _
      _ ≤ (stdGaussian W) B₀ + ∑' r : ℕ, (stdGaussian W) (Bstep r) := by
          gcongr; exact measure_iUnion_le _
      _ ≤ ENNReal.ofReal (1 / 4) + ∑' r : ℕ, (2⁻¹ : ℝ≥0∞) ^ (r + 3) :=
          add_le_add hB₀_enn (tsum_le_tsum hBstep_enn)
      _ = ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := by rw [hsum_enn]
      _ < 1 := hhalf_lt
  have hcompl_ne : (Set.univ \ Bad).Nonempty := by
    by_contra hempty
    have hsub : (Set.univ : Set W) ⊆ Bad := fun w hw ↦ by
      by_contra hw'
      exact hempty ⟨w, hw, hw'⟩
    have h1 : (1 : ℝ≥0∞) ≤ (stdGaussian W) Bad := by
      rw [← measure_univ (μ := stdGaussian W)]
      exact measure_mono hsub
    exact not_lt_of_ge h1 hBad_lt
  obtain ⟨w, -, hw_good⟩ := hcompl_ne
  have hw₀ : ∀ v ∈ N 0, |‖J₀ (gaussianOp m k w v)‖ - M| < (δ / 2) * M := fun v hv ↦ by
    by_contra! hle
    exact hw_good (Or.inl (Set.mem_biUnion hv hle))
  have hw_step : ∀ r : ℕ, ∀ p ∈ pairs r,
      |‖J₀ (gaussianOp m k w p.1)‖ - ‖J₀ (gaussianOp m k w p.2)‖| < t r := fun r p hp ↦ by
    by_contra! hle
    exact hw_good (Or.inr (Set.mem_iUnion.mpr ⟨r, Set.mem_biUnion hp hle⟩))
  -- Define `T := M⁻¹ • (J₀ ∘ gaussianOp m k w)` and verify uniform sphere bounds via chaining.
  let T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] F :=
    ((M⁻¹ : ℝ) : 𝕜) • (J₀.comp (gaussianOp m k w))
  have hT_sphere : ∀ u : EuclideanSpace 𝕜 (Fin k), ‖u‖ = 1 →
      |‖J₀ (gaussianOp m k w u)‖ - M| ≤ δ * M := fun u hu ↦ by
    have hpick : ∀ r : ℕ, ∃ v ∈ N r, ‖u - v‖ ≤ (2 : ℝ)⁻¹ ^ (r + 1) := fun r ↦ by
      have hcov := isCover_iff_subset_iUnion_closedBall.mp (hN_cov r)
        (mem_sphere_zero_iff_norm.mpr hu)
      simp only [mem_iUnion, exists_prop, mem_closedBall, dist_eq_norm] at hcov
      obtain ⟨v, hv, huv⟩ := hcov
      exact ⟨v, hv, by simpa [η] using huv⟩
    choose pnet hpnet_mem hpnet_dist using hpick
    have hpnet_tendsto : Tendsto pnet atTop (𝓝 u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hpow : Tendsto (fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ (r + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      refine squeeze_zero (fun r ↦ norm_nonneg _) (fun r ↦ ?_) hpow
      rw [norm_sub_rev]
      exact hpnet_dist r
    have hcont : Continuous (fun a : EuclideanSpace 𝕜 (Fin k) ↦
        |‖J₀ (gaussianOp m k w a)‖ - M|) := by fun_prop
    refine le_of_tendsto (hcont.continuousAt.tendsto.comp hpnet_tendsto)
      (Eventually.of_forall fun R ↦ ?_)
    have htele : ∀ R : ℕ,
        |‖J₀ (gaussianOp m k w (pnet R))‖ - M| ≤
          |‖J₀ (gaussianOp m k w (pnet 0))‖ - M| +
            ∑ r ∈ Finset.range R,
              |‖J₀ (gaussianOp m k w (pnet r))‖ - ‖J₀ (gaussianOp m k w (pnet (r + 1)))‖| := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have htri : |‖J₀ (gaussianOp m k w (pnet (n + 1)))‖ - M| ≤
            |‖J₀ (gaussianOp m k w (pnet n))‖ - M| +
              |‖J₀ (gaussianOp m k w (pnet n))‖ - ‖J₀ (gaussianOp m k w (pnet (n + 1)))‖| := by
          have := abs_sub_le (‖J₀ (gaussianOp m k w (pnet (n + 1)))‖)
            (‖J₀ (gaussianOp m k w (pnet n))‖) M
          rw [abs_sub_comm (‖J₀ (gaussianOp m k w (pnet (n + 1)))‖)
            (‖J₀ (gaussianOp m k w (pnet n))‖)] at this
          linarith
        linarith
    have hstep_le : ∀ r : ℕ,
        |‖J₀ (gaussianOp m k w (pnet r))‖ - ‖J₀ (gaussianOp m k w (pnet (r + 1)))‖| ≤ t r :=
      fun r ↦ by
        have hpair : (pnet r, pnet (r + 1)) ∈ pairs r := by
          rw [Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨hpnet_mem r, hpnet_mem (r + 1)⟩, ?_⟩
          have htri : ‖pnet r - pnet (r + 1)‖ ≤ ‖u - pnet r‖ + ‖u - pnet (r + 1)‖ := by
            calc ‖pnet r - pnet (r + 1)‖ = ‖(u - pnet (r + 1)) - (u - pnet r)‖ := by congr 1; abel
              _ ≤ ‖u - pnet (r + 1)‖ + ‖u - pnet r‖ := norm_sub_le _ _
              _ = ‖u - pnet r‖ + ‖u - pnet (r + 1)‖ := add_comm _ _
          have h1 := hpnet_dist r
          have h2 := hpnet_dist (r + 1)
          have hsum : (2 : ℝ)⁻¹ ^ (r + 1) + (2 : ℝ)⁻¹ ^ (r + 2) ≤ (2 : ℝ)⁻¹ ^ r := by
            have heq : (2 : ℝ)⁻¹ ^ (r + 1) + (2 : ℝ)⁻¹ ^ (r + 2) = (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ r := by
              ring
            have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ r := by positivity
            linarith
          linarith
        exact (hw_step r _ hpair).le
    calc |‖J₀ (gaussianOp m k w (pnet R))‖ - M|
        ≤ |‖J₀ (gaussianOp m k w (pnet 0))‖ - M| +
            ∑ r ∈ Finset.range R,
              |‖J₀ (gaussianOp m k w (pnet r))‖ - ‖J₀ (gaussianOp m k w (pnet (r + 1)))‖| := htele R
      _ ≤ (δ / 2) * M + ∑ r ∈ Finset.range R, t r :=
          add_le_add (hw₀ (pnet 0) (hpnet_mem 0)).le (Finset.sum_le_sum fun r _ ↦ hstep_le r)
      _ = (δ / 2) * M + (δ * M / 8) * ∑ r ∈ Finset.range R, (3 / 4 : ℝ) ^ r := by
          simp only [t, Finset.mul_sum]
      _ ≤ (δ / 2) * M + (δ * M / 8) * 4 := by
          gcongr
          exact partial_sum_three_fourths_le R
      _ = δ * M := by ring
  refine ⟨T, fun a ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let u : EuclideanSpace 𝕜 (Fin k) := ((‖a‖⁻¹ : ℝ) : 𝕜) • a
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr ha_pos),
      inv_mul_cancel₀ ha_pos.ne']
  have hTa : ‖T a‖ = ‖a‖ * M⁻¹ * ‖J₀ (gaussianOp m k w u)‖ := by
    have ha_eq : a = ((‖a‖ : ℝ) : 𝕜) • u := by
      dsimp [u]
      rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ ha_pos.ne', RCLike.ofReal_one, one_smul]
    conv_lhs => rw [ha_eq]
    simp only [T, smul_apply, ContinuousLinearMap.comp_apply, map_smul,
      norm_smul, RCLike.norm_ofReal, abs_of_pos ha_pos, abs_of_pos (inv_pos.mpr hM_pos)]
    ring
  have habs := abs_sub_le_iff.mp (hT_sphere u hu)
  rw [hTa]
  constructor
  · calc (1 - δ) * ‖a‖ = ‖a‖ * M⁻¹ * ((1 - δ) * M) := by
          field_simp [hM_pos.ne']
      _ ≤ ‖a‖ * M⁻¹ * ‖J₀ (gaussianOp m k w u)‖ :=
          mul_le_mul_of_nonneg_left (by linarith [habs.2]) (by positivity)
  · calc ‖a‖ * M⁻¹ * ‖J₀ (gaussianOp m k w u)‖
        ≤ ‖a‖ * M⁻¹ * ((1 + δ) * M) :=
          mul_le_mul_of_nonneg_left (by linarith [habs.1]) (by positivity)
      _ = (1 + δ) * ‖a‖ := by field_simp [hM_pos.ne']

/-- Converts a `𝕜`-linear two-sided `(1 ± ε / (ε + 3))`-embedding into a `k`-dimensional
`𝕜`-submodule at Banach–Mazur distance `< 1 + ε` from `EuclideanSpace 𝕜 (Fin k)`. -/
theorem exists_submodule_banachMazurDist_lt_of_embedding_rclike {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] X)
    (hT : ∀ a : EuclideanSpace 𝕜 (Fin k),
      (1 - ε / (ε + 3)) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1 + ε / (ε + 3)) * ‖a‖) :
    ∃ G : Submodule 𝕜 X, FiniteDimensional 𝕜 G ∧ finrank 𝕜 G = k ∧
      Nonempty (EuclideanSpace 𝕜 (Fin k) ≃L[𝕜] G) ∧
      banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin k)) G < 1 + ε := by
  set δ := ε / (ε + 3)
  have hδ : 0 < δ := by positivity
  have hδε : δ * (ε + 3) = ε := div_mul_cancel₀ _ (by positivity)
  have hδ1 : 0 < 1 - δ := by nlinarith
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun a ha ↦ norm_eq_zero.mp ?_
    have := (hT a).1
    rw [ha, norm_zero] at this
    nlinarith [norm_nonneg a]
  let G : Submodule 𝕜 X := LinearMap.range (T : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] X)
  let e₀ : EuclideanSpace 𝕜 (Fin k) ≃ₗ[𝕜] G :=
    LinearEquiv.ofInjective (T : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] X) hinj
  have hG_dim : finrank 𝕜 G = k := by
    rw [← e₀.finrank_eq, finrank_euclideanSpace_fin]
  have he (a : EuclideanSpace 𝕜 (Fin k)) : ‖e₀ a‖ = ‖T a‖ := by
    simp [e₀, G, ← Submodule.norm_coe]
  have hto (a : EuclideanSpace 𝕜 (Fin k)) : ‖e₀ a‖ ≤ (1 + δ) * ‖a‖ := by
    simpa [he] using (hT a).2
  have hinv (y : G) : ‖e₀.symm y‖ ≤ (1 - δ)⁻¹ * ‖y‖ := by
    obtain ⟨a, rfl⟩ := e₀.surjective y
    simpa [he, le_inv_mul_iff₀ hδ1] using (hT a).1
  let e : EuclideanSpace 𝕜 (Fin k) ≃L[𝕜] G :=
    e₀.toContinuousLinearEquivOfBounds (1 + δ) (1 - δ)⁻¹ hto hinv
  refine ⟨G, e₀.finiteDimensional, hG_dim, ⟨e⟩, (banachMazurDist_le e).trans_lt ?_⟩
  have h₁ : ‖(e : EuclideanSpace 𝕜 (Fin k) →L[𝕜] G)‖ ≤ 1 + δ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) hto
  have h₂ : ‖(e.symm : G →L[𝕜] EuclideanSpace 𝕜 (Fin k))‖ ≤ (1 - δ)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) hinv
  calc ‖(e : EuclideanSpace 𝕜 (Fin k) →L[𝕜] G)‖ *
        ‖(e.symm : G →L[𝕜] EuclideanSpace 𝕜 (Fin k))‖
      ≤ (1 + δ) * (1 - δ)⁻¹ := by gcongr
    _ < 1 + ε := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hδ1]
      nlinarith

end SchechtmanChaining

end TauCeti

end
