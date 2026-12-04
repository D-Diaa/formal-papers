module

public import PaperLib.Analysis.BanachLocalTheory.Dvoretzky
public import Mathlib.Analysis.Normed.Lp.PiLp

import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Probability.Distributions.Gaussian.Norm

/-!
# Complex/Real Dvoretzky Embeddings and Exponent-Limit Stability

This module extends the (under standard Lean axioms) Dvoretzky theorem from `Dvoretzky.lean` to
arbitrary
`[RCLike 𝕜]` normed spaces (`ℝ` and `ℂ`), and proves stability of uniform `(1 ± ε)` embeddings of
finite-dimensional `PiLp r (fun _ : Fin n ↦ 𝕜)` spaces under limits of the exponent `r`.

## Main declarations

* `TauCeti.exists_almost_euclidean_embedding_rclike`: every infinite-dimensional normed space `X`
  over `𝕜` (`[RCLike 𝕜]`) admits `(1 ± ε)`-embeddings of `EuclideanSpace 𝕜 (Fin k)` for all `k`
  and `ε > 0`.
* `TauCeti.exists_piLp_embedding_of_approx`: if `PiLp (ENNReal.ofReal r) (Fin n → 𝕜)` embeds
  `(1 ± ε)`-isometrically into `X` for exponents `r` arbitrarily close to `p ≥ 1`, then so does
  `PiLp (ENNReal.ofReal p) (Fin n → 𝕜)`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace TauCeti

/-! ### Helper: finite-dimensional subspaces and realification over `RCLike` -/

private lemma exists_submodule_finrank_eq {𝕜 X : Type*} [DivisionRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] (hX : ¬FiniteDimensional 𝕜 X) (n : ℕ) :
    ∃ M : Submodule 𝕜 X, FiniteDimensional 𝕜 M ∧ finrank 𝕜 M = n := by
  have hrank : (n : Cardinal) ≤ Module.rank 𝕜 X := by
    refine Cardinal.natCast_lt_aleph0.le.trans ?_
    by_contra! hlt
    exact hX (Module.rank_lt_aleph0_iff.mp hlt)
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hrank
  refine ⟨Submodule.span 𝕜 (Set.range f),
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f), ?_⟩
  rw [finrank_span_eq_card hf, Fintype.card_fin]

/-! ### Dvoretzky–Rogers contact extraction over `RCLike` -/

section RCLikeJohn

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma exists_orthonormal_one_half_le_norm_apply_rclike_aux
    {J : E ≃L[𝕜] F} (hJ : J.IsMaxVolumeEllipsoid) :
    ∀ m : ℕ, 4 * m ≤ finrank 𝕜 E →
      ∃ v : Fin m → E, Orthonormal 𝕜 v ∧ ∀ j : Fin m, (1 / 2 : ℝ) ≤ ‖J (v j)‖
  | 0, _ => ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun {i} ↦ i.elim0⟩, fun j ↦ j.elim0⟩
  | k + 1, hk => by
    have hk_le : 4 * k ≤ finrank 𝕜 E := by omega
    obtain ⟨v, hv_orth, hv_norm⟩ :=
      exists_orthonormal_one_half_le_norm_apply_rclike_aux hJ k hk_le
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
    have hparseval (r : Fin N) : ‖V.starProjection (u r)‖ ^ 2 = ∑ s, ‖⟪(w s : E), u r⟫_𝕜‖ ^ 2 := by
      have hproj : V.starProjection (u r) = (V.orthogonalProjectionOnto (u r) : E) := rfl
      rw [hproj, Submodule.norm_coe, ← w.sum_sq_norm_inner_right (V.orthogonalProjectionOnto (u r))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hinner : ⟪w s, V.orthogonalProjectionOnto (u r)⟫_𝕜 = ⟪(w s : E), u r⟫_𝕜 :=
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (w s) (u r)
      rw [hinner]
    have hjohn_w (s : Fin (finrank 𝕜 V)) : ∑ r, c r * ‖⟪(w s : E), u r⟫_𝕜‖ ^ 2 = 1 := by
      have hid_w := congrArg (fun A : E →L[𝕜] E ↦ RCLike.re ⟪(w s : E), A (w s : E)⟫_𝕜) hid
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, rankOne_apply,
        ContinuousLinearMap.id_apply, inner_sum, inner_smul_right, map_sum,
        inner_self_eq_norm_sq, Submodule.norm_coe, w.norm_eq_one, one_pow] at hid_w
      rw [← hid_w]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [RCLike.re_ofReal_mul, ← inner_conj_symm (u r) (w s : E), RCLike.conj_mul,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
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
        rw [Nat.cast_sub (by omega)]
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
        rw [← inner_conj_symm, h1 p hp_mem, map_zero]
      have hsum_eq : (u r₀ - p) + p = u r₀ := sub_add_cancel _ _
      have hsq := norm_add_sq (𝕜 := 𝕜) (u r₀ - p) p
      rw [hsum_eq, (hu r₀).1, horth, map_zero] at hsq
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
      have h1_le_inv : 1 ≤ ‖p‖⁻¹ := (one_le_inv₀ hp_pos).mpr hp_le_one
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
        rw [← inner_conj_symm, hvl_mem (v j') hvj, map_zero]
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

omit [FiniteDimensional 𝕜 E] in
private lemma inner_synthesis_orthonormal_rclike {m : ℕ} {v : Fin m → E} (hv : Orthonormal 𝕜 v)
    (x y : EuclideanSpace 𝕜 (Fin m)) :
    ⟪∑ i, x i • v i, ∑ j, y j • v j⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  rw [sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, inner_sum]
  have hsum : ∑ j : Fin m, ⟪v i, y j • v j⟫_𝕜 = y i := by
    have hterm : ∀ j ∈ Finset.univ, ⟪v i, y j • v j⟫_𝕜 = if i = j then y j else 0 := by
      intro j _
      rw [inner_smul_right, orthonormal_iff_ite.mp hv i j]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq Finset.univ i (fun j ↦ y j),
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
  rw [hsum, mul_comm, ← RCLike.inner_apply]

end RCLikeJohn

/-! ### Complex-case realification isometry (`RCLike.I ≠ 0`) -/

section ComplexRealification

variable {𝕜 : Type*} [RCLike 𝕜]

private def realProdEquivEuclidean (hI : (RCLike.I : 𝕜) ≠ 0) (m : ℕ) :
    EuclideanSpace ℝ (Fin m × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace 𝕜 (Fin m) :=
  { toFun := fun u ↦ WithLp.toLp 2 fun i ↦
      (u (i, 0) : 𝕜) + (u (i, 1) : 𝕜) * RCLike.I
    invFun := fun x ↦ WithLp.toLp 2 fun p ↦
      if p.2 = 0 then RCLike.re (x p.1) else RCLike.im (x p.1)
    map_add' := fun u v ↦ by
      ext i; simp only [PiLp.add_apply, RCLike.ofReal_add]; ring
    map_smul' := fun r u ↦ by
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
        RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]
      ring
    left_inv := fun u ↦ by
      have himI : RCLike.im (RCLike.I : 𝕜) = 1 :=
        RCLike.I_eq_zero_or_im_I_eq_one.resolve_left hI
      ext ⟨i, s⟩
      fin_cases s <;> simp [RCLike.I_re, himI]
    right_inv := fun x ↦ by
      ext i
      simp [RCLike.re_add_im]
    norm_map' := fun u ↦ by
      have himI : RCLike.im (RCLike.I : 𝕜) = 1 :=
        RCLike.I_eq_zero_or_im_I_eq_one.resolve_left hI
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Fin.sum_univ_two, RCLike.norm_sq_eq_def]
      simp [RCLike.I_re, himI, sq] }

private lemma real_inner_realProdEquivEuclidean (hI : (RCLike.I : 𝕜) ≠ 0) (m : ℕ)
    (u v : EuclideanSpace ℝ (Fin m × Fin 2)) :
    ⟪u, v⟫_ℝ = RCLike.re ⟪realProdEquivEuclidean hI m u, realProdEquivEuclidean hI m v⟫_𝕜 := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, realProdEquivEuclidean,
    LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    map_add, map_mul, RCLike.conj_ofReal, RCLike.conj_I]
  have hI2 : (RCLike.I : 𝕜) * RCLike.I = -1 := RCLike.I_mul_I.resolve_left hI
  have hexpand : ((v (i, 0) : 𝕜) + (v (i, 1) : 𝕜) * RCLike.I) *
      ((u (i, 0) : 𝕜) + (u (i, 1) : 𝕜) * -RCLike.I) =
      ((v (i, 0) * u (i, 0) + v (i, 1) * u (i, 1) : ℝ) : 𝕜) +
      ((u (i, 0) * v (i, 1) - u (i, 1) * v (i, 0) : ℝ) : 𝕜) * RCLike.I := by
    push_cast
    linear_combination -(v (i, 1) : 𝕜) * (u (i, 1) : 𝕜) * hI2
  rw [hexpand, map_add, RCLike.ofReal_re, RCLike.re_ofReal_mul, RCLike.I_re, mul_zero, add_zero]

private lemma map_coisometry_stdGaussian_aux {W E : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Φ : W →L[ℝ] E) (hΦ : ∀ x : E, ‖Φ.adjoint x‖ = ‖x‖) :
    (stdGaussian W).map Φ = stdGaussian E := by
  apply Measure.ext_of_charFun
  funext z
  rw [charFun_eq_charFunDual_toDualMap, charFunDual_map, charFun_eq_charFunDual_toDualMap]
  have hcomp : (InnerProductSpace.toDualMap ℝ E z).comp Φ = innerSL ℝ (Φ.adjoint z) := by
    ext w
    simp [InnerProductSpace.toDualMap_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hcomp, charFunDual_stdGaussian, charFunDual_stdGaussian]
  simp [hΦ z]

private lemma exists_almost_euclidean_section_complex {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (hI : (RCLike.I : 𝕜) ≠ 0)
    {m : ℕ} (J : EuclideanSpace 𝕜 (Fin m) →L[𝕜] F) (hJ : ‖J‖ ≤ 1)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hprob : let ψ := realProdEquivEuclidean hI m
      let M := ∫ x, ‖J (ψ x)‖ ∂stdGaussian (EuclideanSpace ℝ (Fin m × Fin 2))
      let δ := min ε 1 / 6
      2 * (1 + 2 / δ) ^ (2 * k) * exp (-2 * δ ^ 2 * M ^ 2 / π ^ 2) < 1) :
    ∃ S : EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin m),
      ∀ a : EuclideanSpace 𝕜 (Fin k),
        (1 - ε) * ‖a‖ ≤ ‖(J.comp S) a‖ ∧ ‖(J.comp S) a‖ ≤ (1 + ε) * ‖a‖ := by
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  have : IsScalarTower ℝ 𝕜 F := .restrictScalars ℝ 𝕜 F
  let E₀ := EuclideanSpace ℝ (Fin m × Fin 2)
  let ψ : E₀ ≃ₗᵢ[ℝ] EuclideanSpace 𝕜 (Fin m) := realProdEquivEuclidean hI m
  let J_R : E₀ →L[ℝ] F := (J.restrictScalars ℝ).comp ψ.toContinuousLinearEquiv.toContinuousLinearMap
  have hJ_R_apply (x : E₀) : J_R x = J (ψ x) := rfl
  have hJ_R_norm : ‖J_R‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, hJ_R_apply]
    exact (J.le_of_opNorm_le hJ (ψ x)).trans_eq (by rw [one_mul, ψ.norm_map])
  set M := ∫ x, ‖J_R x‖ ∂stdGaussian E₀
  set δ := min ε 1 / 6
  have hmin_pos : 0 < min ε 1 := lt_min hε one_pos
  have hδ_pos : 0 < δ := div_pos hmin_pos (by norm_num)
  have hδ_le : δ ≤ 1 / 6 := by
    dsimp [δ]
    linarith [min_le_right ε 1]
  have h3δ_le : 3 * δ ≤ ε := by
    dsimp [δ]
    linarith [min_le_left ε 1]
  have hprob' : 2 * (1 + 2 / δ) ^ (2 * k) * exp (-2 * δ ^ 2 * M ^ 2 / π ^ 2) < 1 := hprob
  have hM_pos : 0 < M := by
    by_contra! hM_le
    have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
    have hM_zero : M = 0 := le_antisymm hM_le hM_nn
    rw [hM_zero] at hprob'
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      exp_zero, mul_one] at hprob'
    have h1 : (1 : ℝ) ≤ (1 + 2 / δ) ^ (2 * k) := one_le_pow₀ (by linarith [div_pos two_pos hδ_pos])
    linarith
  have hcont_η : ContinuousAt (fun t : ℝ ↦
      2 * (1 + 2 / t) ^ (2 * k) * exp (-2 * δ ^ 2 * M ^ 2 / π ^ 2)) δ := by
    refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) continuousAt_const
    exact (continuousAt_const.add (continuousAt_const.div continuousAt_id hδ_pos.ne')).pow (2 * k)
  have hev : ∀ᶠ t in 𝓝[<] δ,
      2 * (1 + 2 / t) ^ (2 * k) * exp (-2 * δ ^ 2 * M ^ 2 / π ^ 2) < 1 :=
    nhdsWithin_le_nhds (hcont_η.eventually (gt_mem_nhds hprob'))
  have hpos_ev : ∀ᶠ t in 𝓝[<] δ, 0 < t :=
    nhdsWithin_le_nhds (lt_mem_nhds hδ_pos)
  have hnhds_lt : (𝓝[<] δ).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
  obtain ⟨ηr, ⟨⟨hprob_η, hη_pos⟩, hη_lt⟩⟩ := (hev.and hpos_ev |>.and self_mem_nhdsWithin).exists
  let η : ℝ≥0 := ⟨ηr, hη_pos.le⟩
  have hη_ne : η ≠ 0 := NNReal.coe_ne_zero.mp hη_pos.ne'
  let K₀ := EuclideanSpace ℝ (Fin k × Fin 2)
  let ψk : K₀ ≃ₗᵢ[ℝ] EuclideanSpace 𝕜 (Fin k) := realProdEquivEuclidean hI k
  obtain ⟨N₀, hN₀_sub, hN₀_cov, hN₀_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := K₀) hη_ne
  have hfinK₀ : finrank ℝ K₀ = 2 * k := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  rw [hfinK₀] at hN₀_card
  let W := PiLp 2 (fun _ : Fin k ↦ E₀)
  let Φ : EuclideanSpace 𝕜 (Fin k) → W →L[ℝ] E₀ := fun a ↦
    ψ.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (∑ j : Fin k,
        LinearMap.toContinuousLinearMap
          { toFun := fun g : W ↦ a j • ψ (g j)
            map_add' := fun g₁ g₂ ↦ by
              change a j • ψ (g₁ j + g₂ j) = a j • ψ (g₁ j) + a j • ψ (g₂ j)
              rw [map_add, smul_add]
            map_smul' := fun r g ↦ by
              change a j • ψ (r • g j) = r • (a j • ψ (g j))
              rw [map_smul, smul_comm] })
  have hΦ_apply (a : EuclideanSpace 𝕜 (Fin k)) (g : W) :
      Φ a g = ψ.symm (∑ j : Fin k, a j • ψ (g j)) := by
    simp [Φ]
  have hΦ_adj (a : EuclideanSpace 𝕜 (Fin k)) (ha : ‖a‖ = 1) (x : E₀) :
      ‖(Φ a).adjoint x‖ = ‖x‖ := by
    have hadj_eq : (Φ a).adjoint x = WithLp.toLp 2 (fun j : Fin k ↦
        ψ.symm (starRingEnd 𝕜 (a j) • ψ x)) := by
      apply ext_inner_left ℝ
      intro g
      rw [ContinuousLinearMap.adjoint_inner_right, hΦ_apply,
        real_inner_realProdEquivEuclidean hI m, ψ.apply_symm_apply, sum_inner, map_sum,
        PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_realProdEquivEuclidean hI m, ψ.apply_symm_apply, inner_smul_left,
        inner_smul_right]
    rw [hadj_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp only [LinearIsometryEquiv.norm_map, norm_smul, RCLike.norm_conj,
      mul_pow, ← Finset.sum_mul, ← PiLp.norm_sq_eq_of_L2, ha, one_pow, one_mul]
  let bad : K₀ → Set W := fun u ↦ {g : W | δ * M ≤ |‖J_R (Φ (ψk u) g)‖ - M|}
  have hbad_prob : ∀ u ∈ N₀, (stdGaussian W).real (bad u) ≤
      2 * exp (-2 * δ ^ 2 * M ^ 2 / π ^ 2) := by
    intro u huN
    have hu1 : ‖ψk u‖ = 1 := by
      rw [ψk.norm_map]; exact mem_sphere_zero_iff_norm.mp (hN₀_sub huN)
    have hmap := map_coisometry_stdGaussian_aux (Φ (ψk u)) (hΦ_adj (ψk u) hu1)
    have hpre : bad u = (Φ (ψk u)) ⁻¹' {x : E₀ | δ * M ≤ |‖J_R x‖ - M|} := rfl
    have hmeasE : MeasurableSet {x : E₀ | δ * M ≤ |‖J_R x‖ - M|} :=
      (isClosed_le continuous_const (by fun_prop)).measurableSet
    have hreal : (stdGaussian W).real (bad u) =
        (stdGaussian E₀).real {x : E₀ | δ * M ≤ |‖J_R x‖ - M|} := by
      rw [← hmap, hpre, Measure.real, Measure.real, Measure.map_apply (Φ (ψk u)).measurable hmeasE]
    rw [hreal]
    have hconc := Probability.measureReal_stdGaussian_setOf_mul_le_abs_norm_comp_sub_integral_le
      J_R hJ_R_norm one_pos hδ_pos
    simpa [M] using hconc
  have hunion_lt : (stdGaussian W).real (⋃ u ∈ N₀, bad u) < 1 := by
    calc (stdGaussian W).real (⋃ u ∈ N₀, bad u)
        ≤ ∑ u ∈ N₀, (stdGaussian W).real (bad u) := measureReal_biUnion_finset_le N₀ bad
      _ ≤ ∑ _u ∈ N₀, 2 * exp (-2 * δ ^ 2 * M ^ 2 / π ^ 2) := Finset.sum_le_sum hbad_prob
      _ = (N₀.card : ℝ) * (2 * exp (-2 * δ ^ 2 * M ^ 2 / π ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 + 2 / (η : ℝ)) ^ (2 * k) * (2 * exp (-2 * δ ^ 2 * M ^ 2 / π ^ 2)) :=
          mul_le_mul_of_nonneg_right hN₀_card (by positivity)
      _ = 2 * (1 + 2 / ηr) ^ (2 * k) * exp (-2 * δ ^ 2 * M ^ 2 / π ^ 2) := by
          change (1 + 2 / ηr) ^ (2 * k) * _ = _; ring
      _ < 1 := hprob_η
  have hcompl_ne : (univ \ ⋃ u ∈ N₀, bad u).Nonempty := by
    by_contra hempty
    have hsub_univ : (univ : Set W) ⊆ ⋃ u ∈ N₀, bad u := fun x hx ↦ by
      by_contra hx'; exact hempty ⟨x, hx, hx'⟩
    have h1 : (1 : ℝ) ≤ (stdGaussian W).real (⋃ u ∈ N₀, bad u) := by
      rw [← probReal_univ (μ := stdGaussian W)]
      exact measureReal_mono hsub_univ (measure_ne_top _ _)
    linarith
  obtain ⟨g, -, hg_not_bad⟩ := hcompl_ne
  simp only [mem_iUnion, not_exists] at hg_not_bad
  let S : EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin m) :=
    ((M⁻¹ : ℝ) : 𝕜) • ∑ j : Fin k, (EuclideanSpace.proj j).smulRight (ψ (g j))
  have hS_apply (a : EuclideanSpace 𝕜 (Fin k)) : S a = ((M⁻¹ : ℝ) : 𝕜) • ψ (Φ a g) := by
    rw [hΦ_apply, ψ.apply_symm_apply]
    simp only [S, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply]
    rfl
  let N : Finset (EuclideanSpace 𝕜 (Fin k)) := N₀.image ψk
  have hnear : ∀ w : EuclideanSpace 𝕜 (Fin k), ‖w‖ = 1 →
      ∃ v ∈ (N : Set (EuclideanSpace 𝕜 (Fin k))), ‖w - v‖ < δ := by
    intro w hw
    have hw₀ : ‖ψk.symm w‖ = 1 := by rw [ψk.symm.norm_map, hw]
    have hw_cov := isCover_iff_subset_iUnion_closedBall.mp hN₀_cov
      (mem_sphere_zero_iff_norm.mpr hw₀)
    simp only [mem_iUnion, exists_prop, mem_closedBall, dist_eq_norm] at hw_cov
    obtain ⟨u, huN, hwu⟩ := hw_cov
    refine ⟨ψk u, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ huN), ?_⟩
    calc ‖w - ψk u‖ = ‖ψk (ψk.symm w - u)‖ := by rw [map_sub, ψk.apply_symm_apply]
      _ = ‖ψk.symm w - u‖ := ψk.norm_map _
      _ ≤ ηr := hwu
      _ < δ := hη_lt
  have hnet_bounds : ∀ v ∈ (N : Set (EuclideanSpace 𝕜 (Fin k))),
      1 - δ < ‖((J.comp S).restrictScalars ℝ) v‖ ∧ ‖((J.comp S).restrictScalars ℝ) v‖ < 1 + δ := by
    intro v hvN
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hvN) with ⟨u, huN, rfl⟩
    have hv_good : |‖J_R (Φ (ψk u) g)‖ - M| < δ * M := lt_of_not_ge (hg_not_bad u huN)
    rw [abs_sub_lt_iff] at hv_good
    have hJSv : ‖((J.comp S).restrictScalars ℝ) (ψk u)‖ = M⁻¹ * ‖J_R (Φ (ψk u) g)‖ := by
      change ‖J (S (ψk u))‖ = _
      rw [hS_apply, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hM_pos),
        hJ_R_apply]
    rw [hJSv]
    constructor
    · rw [lt_inv_mul_iff₀ hM_pos]; linarith [hv_good.2]
    · rw [inv_mul_lt_iff₀ hM_pos]; linarith [hv_good.1]
  have hbounds := ((J.comp S).restrictScalars ℝ).norm_apply_bounds_of_net hnear
    (fun v hv ↦ (hnet_bounds v hv).1) (fun v hv ↦ (hnet_bounds v hv).2) hδ_le
  refine ⟨S, fun a ↦ ⟨?_, ?_⟩⟩
  · calc (1 - ε) * ‖a‖ ≤ (1 - 3 * δ) * ‖a‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a)
      _ ≤ ‖(J.comp S) a‖ := hbounds.1 a
  · calc ‖(J.comp S) a‖ ≤ (1 + 3 * δ) * ‖a‖ := hbounds.2 a
      _ ≤ (1 + ε) * ‖a‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a)

private lemma exists_almost_euclidean_embedding_complex {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (hI : (RCLike.I : 𝕜) ≠ 0) (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hdim : dvoretzkyDimBound (2 * k) ε ≤ finrank 𝕜 F) :
    ∃ T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] F,
      ∀ a : EuclideanSpace 𝕜 (Fin k),
        (1 - ε) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1 + ε) * ‖a‖ := by
  set n := finrank 𝕜 F
  set m := n / 4
  have hm4 : 4 * m ≤ n := Nat.mul_div_le n 4
  set δ := min ε 1 / 6
  have hmin_pos : 0 < min ε 1 := lt_min hε one_pos
  have hδ_pos : 0 < δ := div_pos hmin_pos (by norm_num)
  set A := (2048 * π ^ 2 / δ ^ 2) * (log 2 + ((2 * k : ℕ) : ℝ) * log (1 + 2 / δ) + 1)
  have hm_ge : ⌈exp A⌉₊ ≤ m := by
    have h1 : 4 * ⌈exp A⌉₊ ≤ n := by simpa only [dvoretzkyDimBound_def] using hdim
    omega
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.ceil_pos.mpr (exp_pos A)) hm_ge
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  obtain ⟨J, hJ⟩ := exists_isMaxVolumeEllipsoid (𝕜 := 𝕜)
    (E := EuclideanSpace 𝕜 (Fin n)) (F := F) (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n))
  obtain ⟨v, hv_orth, hv_norm⟩ := exists_orthonormal_one_half_le_norm_apply_rclike_aux hJ m
    (by rw [finrank_euclideanSpace_fin]; exact hm4)
  let Φ : EuclideanSpace 𝕜 (Fin m) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    LinearMap.isometryOfInner
      ((Fintype.linearCombination 𝕜 v).comp
        (WithLp.linearEquiv 2 𝕜 (Fin m → 𝕜)).toLinearMap)
      (fun x y ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          WithLp.linearEquiv_apply, Fintype.linearCombination_apply]
        exact inner_synthesis_orthonormal_rclike hv_orth x y)
  let J₀ : EuclideanSpace 𝕜 (Fin m) →L[𝕜] F :=
    (J : EuclideanSpace 𝕜 (Fin n) →L[𝕜] F).comp Φ.toContinuousLinearMap
  have hJ₀_norm : ‖J₀‖ ≤ 1 := by
    calc ‖J₀‖ ≤ ‖(J : EuclideanSpace 𝕜 (Fin n) →L[𝕜] F)‖ * ‖Φ.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 :=
          mul_le_mul hJ.norm_le_one Φ.norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  have : IsScalarTower ℝ 𝕜 F := .restrictScalars ℝ 𝕜 F
  let E₀ := EuclideanSpace ℝ (Fin m × Fin 2)
  let ψ := realProdEquivEuclidean hI m
  let J_R : E₀ →L[ℝ] F :=
    (J₀.restrictScalars ℝ).comp ψ.toContinuousLinearEquiv.toContinuousLinearMap
  let b_std := EuclideanSpace.basisFun (Fin m × Fin 2) ℝ
  have hJ_R_basis : ∀ p : Fin m × Fin 2, (1 / 2 : ℝ) ≤ ‖J_R (b_std p)‖ := by
    intro ⟨j, s⟩
    have hψ_b : ψ (b_std (j, s)) = (if s = 0 then (1 : 𝕜) else RCLike.I) •
        EuclideanSpace.single j (1 : 𝕜) := by
      ext i
      simp only [ψ, realProdEquivEuclidean, LinearIsometryEquiv.coe_mk,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, b_std, EuclideanSpace.basisFun_apply,
        EuclideanSpace.single, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      fin_cases s <;> by_cases hij : i = j <;> simp [hij]
    have hΦ_single : Φ (EuclideanSpace.single j (1 : 𝕜)) = v j := by
      simp [Φ, Fintype.linearCombination_apply]
    change (1 / 2 : ℝ) ≤ ‖J₀ (ψ (b_std (j, s)))‖
    rw [hψ_b, map_smul, norm_smul, show J₀ (EuclideanSpace.single j (1 : 𝕜)) = J (v j) by
      simp [J₀, hΦ_single]]
    have hcoeff : ‖if s = 0 then (1 : 𝕜) else RCLike.I‖ = 1 := by
      fin_cases s
      · simp
      · simp [RCLike.norm_I, hI]
    rw [hcoeff, one_mul]
    exact hv_norm j
  have hM₀_ge : (1 / 2 : ℝ) * √(log (finrank ℝ E₀)) / 32 ≤
      ∫ x, ‖J_R x‖ ∂stdGaussian E₀ :=
    J_R.toLinearMap.mul_sqrt_log_finrank_div_le_integral_norm_comp_stdGaussian b_std
      (by norm_num) hJ_R_basis
  have hfinE₀ : finrank ℝ E₀ = 2 * m := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  rw [hfinE₀] at hM₀_ge
  set M₀ := ∫ x, ‖J_R x‖ ∂stdGaussian E₀
  have hA_nonneg : 0 ≤ A := by
    have hlog2 : 0 ≤ log 2 := log_nonneg (by norm_num)
    have hlog_net : 0 ≤ log (1 + 2 / δ) := log_nonneg (by linarith [div_pos two_pos hδ_pos])
    positivity
  have hexp_le_2m : exp A ≤ ((2 * m : ℕ) : ℝ) := by
    have h1 : exp A ≤ (m : ℝ) := (Nat.le_ceil (exp A)).trans (Nat.cast_le.mpr hm_ge)
    have h2 : (m : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m two_pos
    exact h1.trans h2
  have hA_le_log2m : A ≤ log ((2 * m : ℕ) : ℝ) := by
    rw [← log_exp A]
    exact log_le_log (exp_pos A) hexp_le_2m
  have hlog2m_nonneg : 0 ≤ log ((2 * m : ℕ) : ℝ) := hA_nonneg.trans hA_le_log2m
  have hM₀_sq : log ((2 * m : ℕ) : ℝ) / 4096 ≤ M₀ ^ 2 := by
    have h1 : √(log ((2 * m : ℕ) : ℝ)) / 64 ≤ M₀ := by linarith
    have h2 : (√(log ((2 * m : ℕ) : ℝ)) / 64) ^ 2 ≤ M₀ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rwa [div_pow, sq_sqrt hlog2m_nonneg, show (64 : ℝ) ^ 2 = 4096 by norm_num] at h2
  have hexp_bound : log 2 + ((2 * k : ℕ) : ℝ) * log (1 + 2 / δ) + 1 ≤
      2 * δ ^ 2 * M₀ ^ 2 / π ^ 2 := by
    have hπ_pos : 0 < π ^ 2 := sq_pos_of_pos pi_pos
    have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    have hstep1 : (2 * δ ^ 2 / π ^ 2) * (log ((2 * m : ℕ) : ℝ) / 4096) ≤
        2 * δ ^ 2 * M₀ ^ 2 / π ^ 2 := by
      have := mul_le_mul_of_nonneg_left hM₀_sq (by positivity : 0 ≤ 2 * δ ^ 2 / π ^ 2)
      linarith [show (2 * δ ^ 2 / π ^ 2) * M₀ ^ 2 = 2 * δ ^ 2 * M₀ ^ 2 / π ^ 2 by ring]
    have hstep2 : log 2 + ((2 * k : ℕ) : ℝ) * log (1 + 2 / δ) + 1 ≤
        (2 * δ ^ 2 / π ^ 2) * (log ((2 * m : ℕ) : ℝ) / 4096) := by
      have := mul_le_mul_of_nonneg_left hA_le_log2m (by positivity : 0 ≤ δ ^ 2 / (2048 * π ^ 2))
      have hlhs : (δ ^ 2 / (2048 * π ^ 2)) * A =
          log 2 + ((2 * k : ℕ) : ℝ) * log (1 + 2 / δ) + 1 := by
        dsimp [A]; field_simp [hδ2_pos.ne', hπ_pos.ne']
      have hrhs : (δ ^ 2 / (2048 * π ^ 2)) * log ((2 * m : ℕ) : ℝ) =
          (2 * δ ^ 2 / π ^ 2) * (log ((2 * m : ℕ) : ℝ) / 4096) := by
        field_simp [hπ_pos.ne']; ring
      linarith
    linarith
  have hprob : 2 * (1 + 2 / δ) ^ (2 * k) * exp (-2 * δ ^ 2 * M₀ ^ 2 / π ^ 2) < 1 := by
    have hnet_pos : 0 < 1 + 2 / δ := by linarith [div_pos two_pos hδ_pos]
    have hrew : 2 * (1 + 2 / δ) ^ (2 * k) =
        exp (log 2 + ((2 * k : ℕ) : ℝ) * log (1 + 2 / δ)) := by
      rw [exp_add, exp_log two_pos, mul_comm ((2 * k : ℕ) : ℝ), exp_mul, exp_log hnet_pos,
        rpow_natCast]
    rw [hrew, ← exp_add]
    have hneg : log 2 + ((2 * k : ℕ) : ℝ) * log (1 + 2 / δ) +
        (-2 * δ ^ 2 * M₀ ^ 2 / π ^ 2) < 0 := by
      have heq : -2 * δ ^ 2 * M₀ ^ 2 / π ^ 2 = -(2 * δ ^ 2 * M₀ ^ 2 / π ^ 2) := by ring
      rw [heq]; linarith
    exact exp_lt_one_iff.mpr hneg
  obtain ⟨S, hS⟩ := exists_almost_euclidean_section_complex hI J₀ hJ₀_norm k hε hprob
  exact ⟨J₀.comp S, hS⟩

end ComplexRealification

/-! ### Main `RCLike` Dvoretzky embedding theorem -/

section RCLikeDvoretzky

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Infinite-dimensional Dvoretzky's theorem over `ℝ` or `ℂ` (`RCLike`).** Every
infinite-dimensional normed space `X` over `𝕜` admits `(1 ± ε)`-embeddings of
`EuclideanSpace 𝕜 (Fin k)` for every `k : ℕ` and `0 < ε`. -/
theorem exists_almost_euclidean_embedding_rclike (hX : ¬FiniteDimensional 𝕜 X) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] X,
      ∀ a : EuclideanSpace 𝕜 (Fin k),
        (1 - ε) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1 + ε) * ‖a‖ := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
    have : IsScalarTower ℝ 𝕜 X := .restrictScalars ℝ 𝕜 X
    have hre_coe (z : 𝕜) : ((RCLike.re z : ℝ) : 𝕜) = z := by
      simpa [hI] using RCLike.re_add_im z
    have hX_real : ¬FiniteDimensional ℝ X := by
      intro hfin
      have hfg : (⊤ : Submodule 𝕜 X).FG := by
        let b := Module.finBasis ℝ X
        refine Submodule.fg_iff_exists_fin_generating_family.mpr ⟨finrank ℝ X, b, ?_⟩
        refine eq_top_iff.mpr fun x _ ↦ ?_
        rw [← b.sum_repr x]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
      exact hX (Module.finite_def.mpr hfg)
    obtain ⟨T_R, hT_R⟩ := exists_almost_euclidean_embedding_of_not_finiteDimensional hX_real k hε
    let eR : EuclideanSpace 𝕜 (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
      { toFun := fun a ↦ WithLp.toLp 2 (fun i ↦ RCLike.re (a i))
        invFun := fun b ↦ WithLp.toLp 2 (fun i ↦ (b i : 𝕜))
        map_add' := fun a b ↦ by ext i; simp
        map_smul' := fun r a ↦ by
          ext i; simp [RCLike.real_smul_eq_coe_mul]
        left_inv := fun a ↦ by ext i; simp [hre_coe]
        right_inv := fun b ↦ by ext i; simp
        norm_map' := fun a ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
            PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          simp only [Real.norm_eq_abs, sq_abs]
          conv_rhs => rw [← hre_coe (a i)]
          rw [RCLike.norm_ofReal, sq_abs] }
    let T_lin : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] X :=
      { toFun := fun a ↦ T_R (eR a)
        map_add' := fun a b ↦ by simp
        map_smul' := fun c a ↦ by
          have heR : eR (c • a) = RCLike.re c • eR a := by
            ext i
            simp only [eR, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
              AddHom.coe_mk, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
            conv_lhs => rw [← hre_coe c, RCLike.re_ofReal_mul]
          rw [heR, map_smul, RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), hre_coe] }
    let T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] X :=
      T_lin.mkContinuous (1 + ε) fun a ↦ by
        simpa [T_lin, eR.norm_map] using (hT_R (eR a)).2
    refine ⟨T, fun a ↦ ?_⟩
    simpa [T, T_lin, eR.norm_map] using hT_R (eR a)
  · obtain ⟨F, hF_fin, hF_dim⟩ :=
      exists_submodule_finrank_eq hX (dvoretzkyDimBound (2 * k) ε)
    obtain ⟨T₀, hT₀⟩ :=
      exists_almost_euclidean_embedding_complex (F := F) hI k hε hF_dim.ge
    refine ⟨F.subtypeL.comp T₀, fun a ↦ ?_⟩
    simpa [Submodule.subtypeL_apply, Submodule.norm_coe] using hT₀ a

end RCLikeDvoretzky

/-! ### Exponent-limit stability of finite `PiLp` embeddings -/

section ExponentLimit

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma piLp_norm_le_of_le_real {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (h : r₁ ≤ r₂)
    (x : Fin n → 𝕜) :
    ‖WithLp.toLp (ENNReal.ofReal r₂) x‖ ≤ ‖WithLp.toLp (ENNReal.ofReal r₁) x‖ := by
  have : Fact (1 ≤ ENNReal.ofReal r₁) := ⟨ENNReal.one_le_ofReal.2 hr₁⟩
  have : Fact (1 ≤ ENNReal.ofReal r₂) := ⟨ENNReal.one_le_ofReal.2 (hr₁.trans h)⟩
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans_le hr₁
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le h
  have h1 : (ENNReal.ofReal r₁).toReal = r₁ := ENNReal.toReal_ofReal hr₁_pos.le
  have h2 : (ENNReal.ofReal r₂).toReal = r₂ := ENNReal.toReal_ofReal hr₂_pos.le
  set N₁ := ‖WithLp.toLp (ENNReal.ofReal r₁) x‖
  have hN₁_nn : 0 ≤ N₁ := norm_nonneg _
  have hN₁_pow : ∑ i : Fin n, ‖x i‖ ^ r₁ = N₁ ^ r₁ := by
    rw [show N₁ = (∑ i : Fin n, ‖x i‖ ^ r₁) ^ (1 / r₁) by
      simp [N₁, PiLp.norm_eq_sum (by rw [h1]; exact hr₁_pos), h1]]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hr₁_pos.ne', Real.rpow_one]
  have hle_coord (i : Fin n) : ‖x i‖ ≤ N₁ := by
    refine (Real.rpow_le_rpow_iff (norm_nonneg _) hN₁_nn hr₁_pos).1 ?_
    rw [← hN₁_pow]
    exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)
  have hsplit (t : ℝ) (ht : 0 ≤ t) : t ^ r₂ = t ^ (r₂ - r₁) * t ^ r₁ := by
    rw [← Real.rpow_add' ht (by linarith), sub_add_cancel]
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) hN₁_nn hr₂_pos).1 ?_
  have hN₂_pow : ‖WithLp.toLp (ENNReal.ofReal r₂) x‖ ^ r₂ = ∑ i : Fin n, ‖x i‖ ^ r₂ := by
    rw [PiLp.norm_eq_sum (by rw [h2]; exact hr₂_pos)]
    simp only [h2]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hr₂_pos.ne', Real.rpow_one]
  rw [hN₂_pow]
  calc ∑ i : Fin n, ‖x i‖ ^ r₂
      ≤ ∑ i : Fin n, N₁ ^ (r₂ - r₁) * ‖x i‖ ^ r₁ := Finset.sum_le_sum fun i _ ↦ by
        rw [hsplit _ (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hle_coord i) (sub_nonneg.2 h))
          (Real.rpow_nonneg (norm_nonneg _) _)
    _ = N₁ ^ r₂ := by rw [← Finset.mul_sum, hN₁_pow, ← hsplit _ hN₁_nn]

private lemma piLp_norm_le_mul_of_le_real {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (h : r₁ ≤ r₂)
    (x : Fin n → 𝕜) :
    ‖WithLp.toLp (ENNReal.ofReal r₁) x‖ ≤
      (n : ℝ) ^ (1 / r₁ - 1 / r₂) * ‖WithLp.toLp (ENNReal.ofReal r₂) x‖ := by
  have : Fact (1 ≤ ENNReal.ofReal r₁) := ⟨ENNReal.one_le_ofReal.2 hr₁⟩
  have : Fact (1 ≤ ENNReal.ofReal r₂) := ⟨ENNReal.one_le_ofReal.2 (hr₁.trans h)⟩
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hx1 : WithLp.toLp (ENNReal.ofReal r₁) x = 0 := Subsingleton.elim _ _
    have hx2 : WithLp.toLp (ENNReal.ofReal r₂) x = 0 := Subsingleton.elim _ _
    simp [hx1, hx2]
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans_le hr₁
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hlt
  have h1 : (ENNReal.ofReal r₁).toReal = r₁ := ENNReal.toReal_ofReal hr₁_pos.le
  have h2 : (ENNReal.ofReal r₂).toReal = r₂ := ENNReal.toReal_ofReal hr₂_pos.le
  set p := r₂ / r₁
  have hp_gt : 1 < p := (one_lt_div hr₁_pos).2 hlt
  set q := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt, ?_⟩
    dsimp [q]; field_simp [show p - 1 ≠ 0 by linarith]; ring
  have hhold := Real.inner_le_Lp_mul_Lq Finset.univ (fun i : Fin n ↦ ‖x i‖ ^ r₁)
    (fun _ : Fin n ↦ (1 : ℝ)) hpq
  have hhold' : ∑ i : Fin n, ‖x i‖ ^ r₁ ≤
      (∑ i : Fin n, ‖x i‖ ^ r₂) ^ (1 / p) * (n : ℝ) ^ (1 / q) := by
    convert hhold using 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    · congr 1
      · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), show r₁ * p = r₂ by dsimp [p]; field_simp [hr₁_pos.ne']]
      · simp [Real.one_rpow]
  rw [PiLp.norm_eq_sum (by rw [h1]; exact hr₁_pos),
    PiLp.norm_eq_sum (by rw [h2]; exact hr₂_pos)]
  simp only [h1, h2]
  calc (∑ i : Fin n, ‖x i‖ ^ r₁) ^ (1 / r₁)
      ≤ ((∑ i : Fin n, ‖x i‖ ^ r₂) ^ (1 / p) * (n : ℝ) ^ (1 / q)) ^ (1 / r₁) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hhold' (by positivity)
    _ = ((∑ i : Fin n, ‖x i‖ ^ r₂) ^ (1 / p)) ^ (1 / r₁) * ((n : ℝ) ^ (1 / q)) ^ (1 / r₁) :=
        Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) _) _) (by positivity)
    _ = (n : ℝ) ^ (1 / r₁ - 1 / r₂) * (∑ i : Fin n, ‖x i‖ ^ r₂) ^ (1 / r₂) := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (Nat.cast_nonneg n), mul_comm]
        congr 1
        · congr 1; dsimp [q, p]; field_simp [hr₁_pos.ne', hr₂_pos.ne', show r₂ - r₁ ≠ 0 by linarith]
        · congr 1; dsimp [p]; field_simp [hr₁_pos.ne', hr₂_pos.ne']

/-- **Exponent-limit stability of uniform `PiLp` embeddings.** If for every `δ > 0` there exists
`r ≥ 1` with `|r - p| < δ` such that `PiLp (ENNReal.ofReal r) (Fin n → 𝕜)` embeds `(1 ± ε)` into
`X` for all `n` and `ε > 0`, then `PiLp (ENNReal.ofReal p) (Fin n → 𝕜)` also embeds `(1 ± ε)`
into `X` for all `n` and `ε > 0`. -/
theorem exists_piLp_embedding_of_approx {p : ℝ} (hp : 1 ≤ p)
    (h : ∀ δ > 0, ∃ r : ℝ, 1 ≤ r ∧ |r - p| < δ ∧
      ∀ (n : ℕ) {ε : ℝ}, 0 < ε →
        ∃ T : PiLp (ENNReal.ofReal r) (fun _ : Fin n ↦ 𝕜) →L[𝕜] X,
          ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖) :
    ∀ (n : ℕ) {ε : ℝ}, 0 < ε →
      ∃ T : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜) →L[𝕜] X,
        ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  intro n ε hε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  set η := min (ε / 4) (1 / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ ε / 4 := min_le_left _ _
  have hη_quarter : η ≤ 1 / 4 := min_le_right _ _
  have hcont : ContinuousAt (fun t : ℝ ↦ (n : ℝ) ^ t) 0 :=
    Real.continuousAt_const_rpow (Nat.cast_pos.mpr hn).ne'
  have hlim : (n : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero _
  have hlt1 : (1 : ℝ) < 1 + η := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont η hη_pos
  have hδ' : ∃ r : ℝ, 1 ≤ r ∧ |r - p| < δ ∧
      ∀ (m : ℕ) {ε' : ℝ}, 0 < ε' →
        ∃ T : PiLp (ENNReal.ofReal r) (fun _ : Fin m ↦ 𝕜) →L[𝕜] X,
          ∀ x, (1 - ε') * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε') * ‖x‖ := h δ hδ_pos
  obtain ⟨r, hr1, hrp, hEmb⟩ := hδ'
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr1⟩
  have habs_inv : |1 / r - 1 / p| < δ := by
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have heq : 1 / r - 1 / p = (p - r) / (r * p) := by field_simp [hr_pos.ne', hp_pos.ne']
    rw [heq, abs_div, abs_sub_comm, abs_of_pos (mul_pos hr_pos hp_pos)]
    have hrp1 : 1 ≤ r * p := one_le_mul_of_one_le_of_one_le hr1 hp
    exact (div_le_self (abs_nonneg _) hrp1).trans_lt hrp
  have hpow_le : (n : ℝ) ^ |1 / r - 1 / p| ≤ 1 + η := by
    have hdist : dist ((n : ℝ) ^ |1 / r - 1 / p|) 1 < η := by
      rw [← hlim]
      exact hδ (by simpa [Real.dist_eq] using habs_inv)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  obtain ⟨T₀, hT₀⟩ := hEmb n hη_pos
  let e_r := PiLp.continuousLinearEquiv (ENNReal.ofReal r) 𝕜 (fun _ : Fin n ↦ 𝕜)
  let e_p := PiLp.continuousLinearEquiv (ENNReal.ofReal p) 𝕜 (fun _ : Fin n ↦ 𝕜)
  let equiv : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜) →L[𝕜]
      PiLp (ENNReal.ofReal r) (fun _ : Fin n ↦ 𝕜) :=
    e_r.symm.toContinuousLinearMap.comp e_p.toContinuousLinearMap
  have hequiv_apply (x : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜)) :
      equiv x = WithLp.toLp (ENNReal.ofReal r) x.ofLp := rfl
  have hcomp_bounds (x : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜)) :
      (1 + η)⁻¹ * ‖x‖ ≤ ‖equiv x‖ ∧ ‖equiv x‖ ≤ (1 + η) * ‖x‖ := by
    rw [hequiv_apply]
    have hx_eq : x = WithLp.toLp (ENNReal.ofReal p) x.ofLp := rfl
    rcases le_total p r with hpr | hrp'
    · have h1 := piLp_norm_le_of_le_real hp hpr x.ofLp
      have h2 := piLp_norm_le_mul_of_le_real hp hpr x.ofLp
      have habs : 1 / p - 1 / r = |1 / r - 1 / p| := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le
          (zero_lt_one.trans_le hp) hpr))]
      rw [habs] at h2
      constructor
      · rw [inv_mul_le_iff₀ (by linarith)]
        exact (hx_eq ▸ h2).trans (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
      · exact (hx_eq ▸ h1).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
    · have h1 := piLp_norm_le_of_le_real hr1 hrp' x.ofLp
      have h2 := piLp_norm_le_mul_of_le_real hr1 hrp' x.ofLp
      have habs : 1 / r - 1 / p = |1 / r - 1 / p| :=
        (abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le
          (zero_lt_one.trans_le hr1) hrp'))).symm
      rw [habs] at h2
      constructor
      · exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith))).trans
          (hx_eq ▸ h1)
      · exact (hx_eq ▸ h2).trans (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
  refine ⟨T₀.comp equiv, fun x ↦ ?_⟩
  have h1 := (hT₀ (equiv x)).1
  have h2 := (hT₀ (equiv x)).2
  have hc1 := (hcomp_bounds x).1
  have hc2 := (hcomp_bounds x).2
  have hη1 : 0 < 1 + η := by linarith
  have hlow_coeff : 1 - ε ≤ (1 - η) * (1 + η)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hη1]; nlinarith
  have hup_coeff : (1 + η) * (1 + η) ≤ 1 + ε := by nlinarith
  constructor
  · calc (1 - ε) * ‖x‖ ≤ (1 - η) * (1 + η)⁻¹ * ‖x‖ :=
          mul_le_mul_of_nonneg_right hlow_coeff (norm_nonneg _)
      _ = (1 - η) * ((1 + η)⁻¹ * ‖x‖) := mul_assoc _ _ _
      _ ≤ (1 - η) * ‖equiv x‖ := mul_le_mul_of_nonneg_left hc1 (by linarith)
      _ ≤ ‖T₀ (equiv x)‖ := h1
  · calc ‖T₀ (equiv x)‖ ≤ (1 + η) * ‖equiv x‖ := h2
      _ ≤ (1 + η) * ((1 + η) * ‖x‖) := mul_le_mul_of_nonneg_left hc2 (by linarith)
      _ = (1 + η) * (1 + η) * ‖x‖ := (mul_assoc _ _ _).symm
      _ ≤ (1 + ε) * ‖x‖ := mul_le_mul_of_nonneg_right hup_coeff (norm_nonneg _)

end ExponentLimit

end TauCeti

end

