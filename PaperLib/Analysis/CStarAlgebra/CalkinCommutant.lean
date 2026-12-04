module

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.CStarAlgebra.IdealLattice
public import PaperLib.Analysis.CStarAlgebra.Ultrapower
public import PaperLib.Order.Filter.BoundedUltralimit
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Kirchberg's Calkin Relative Commutant Theorem and Finite-Rank Lifting

On an infinite-dimensional complex Hilbert space `H` and an ultrafilter `U` on `ℕ`, this module
establishes two operator-algebraic results under standard Lean axioms:

1. **Kirchberg's Calkin relative commutant theorem**: the relative commutant of the Calkin algebra
   `ContinuousLinearMap.CalkinAlgebra ℂ H` in its `U`-ultrapower is trivial (`⊥`).
2. **Scalar-plus-compact and injective finite-rank self-adjoint lifting for `B(H)`**: every element
   of the relative commutant of `H →L[ℂ] H` in its `U`-ultrapower decomposes as a scalar plus a
   class of compact operators; whenever `U` is free and this relative commutant is nontrivial, it
   contains a non-scalar norm-one class represented by an injective sequence of norm-one
   self-adjoint finite-rank operators.

## Main declarations

- `CStarAlgebra.calkinRelativeCommutant_eq_bot`: Kirchberg's theorem that
  `ultrapowerCommutant U (ContinuousLinearMap.CalkinAlgebra ℂ H) = ⊥` when
  `¬ FiniteDimensional ℂ H`.
- `CStarAlgebra.ultrapowerCommutant_boundedLinearMap_subset_scalar_add_compact`: every element of
  `ultrapowerCommutant U (H →L[ℂ] H)` is a scalar plus the ultrapower class of a bounded sequence
  of compact operators.
- `CStarAlgebra.exists_compact_selfAdjoint_lift_of_mem_ultrapowerCommutant`: when `U.IsFree` and
  `ultrapowerCommutant U (H →L[ℂ] H) ≠ ⊥`, there exists an injective sequence
  `a : CStarLpProduct (fun _ : ℕ ↦ (H →L[ℂ] H))` representing a non-scalar norm-one element of the
  relative commutant whose terms are norm-one, self-adjoint, and finite-rank.
-/

public section

open Filter Set Submodule Topology
open scoped CStarAlgebra ENNReal InnerProductSpace

namespace CStarAlgebra

section CalkinRelativeCommutant

/-! ### Helper lemmas for Kirchberg's Calkin relative commutant theorem -/

private lemma star_algebraMap_ultrapower {A : Type*} [CStarAlgebra A]
    (U : Ultrafilter ℕ) (c : ℂ) :
    star (algebraMap ℂ (CStarUltrapower U A) c) =
      algebraMap ℂ (CStarUltrapower U A) (star c) := by
  rw [← AlgHomClass.commutes (CStarUltrapower.diagStarAlgHom U A), ← map_star,
    Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one,
    AlgHomClass.commutes (CStarUltrapower.diagStarAlgHom U A)]

private lemma ultrapowerCommutant_eq_bot_of_selfAdjoint {A : Type*} [CStarAlgebra A]
    (U : Ultrafilter ℕ) (hsa : ∀ r : CStarUltrapower U A, r ∈ ultrapowerCommutant U A →
      IsSelfAdjoint r → r ∈ (⊥ : Subalgebra ℂ (CStarUltrapower U A))) :
    ultrapowerCommutant U A = ⊥ := by
  refine le_antisymm (fun q hq ↦ ?_) bot_le
  let cRe : CStarUltrapower U A := algebraMap ℂ _ ((2 : ℂ)⁻¹)
  let cIm : CStarUltrapower U A := algebraMap ℂ _ ((2 * Complex.I : ℂ)⁻¹)
  let qRe : CStarUltrapower U A := cRe * (q + star q)
  let qIm : CStarUltrapower U A := cIm * (q - star q)
  have hq_star : star q ∈ ultrapowerCommutant U A := star_mem_ultrapowerCommutant hq
  have hqRe_comm : qRe ∈ ultrapowerCommutant U A :=
    Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.add_mem _ hq hq_star)
  have hqIm_comm : qIm ∈ ultrapowerCommutant U A :=
    Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.sub_mem _ hq hq_star)
  have hqRe_sa : IsSelfAdjoint qRe := by
    change star (cRe * (q + star q)) = cRe * (q + star q)
    have hcRe : star cRe = cRe := by dsimp only [cRe]; rw [star_algebraMap_ultrapower]; simp
    rw [star_mul, hcRe, star_add, star_star, add_comm, ← Algebra.commutes ((2 : ℂ)⁻¹) (q + star q)]
  have hqIm_sa : IsSelfAdjoint qIm := by
    change star (cIm * (q - star q)) = cIm * (q - star q)
    have h2I : star ((2 * Complex.I : ℂ)⁻¹) = -((2 * Complex.I : ℂ)⁻¹) := by
      rw [Complex.star_def, map_inv₀, map_mul, map_ofNat, Complex.conj_I, mul_neg, inv_neg]
    have hcIm : star cIm = -cIm := by
      rw [show cIm = algebraMap ℂ _ ((2 * Complex.I : ℂ)⁻¹) from rfl, star_algebraMap_ultrapower,
        h2I, map_neg]
    rw [star_mul, hcIm, star_sub, star_star, mul_neg,
      ← Algebra.commutes ((2 * Complex.I : ℂ)⁻¹) (star q - q), ← mul_neg, neg_sub]
  have hq_eq : q = qRe + algebraMap ℂ _ Complex.I * qIm := by
    have h1 : algebraMap ℂ (CStarUltrapower U A) Complex.I * qIm = cRe * (q - star q) := by
      dsimp only [qIm, cIm, cRe]; rw [← mul_assoc, ← map_mul]; congr 2
      have hI0 : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero; field_simp
    rw [h1]; dsimp only [qRe, cRe]; rw [← mul_add, add_add_sub_cancel,
      show q + q = algebraMap ℂ (CStarUltrapower U A) 2 * q by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one, add_mul, one_mul],
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), map_one, one_mul]
  rw [hq_eq]
  exact Subalgebra.add_mem _ (hsa qRe hqRe_comm hqRe_sa)
    (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hsa qIm hqIm_comm hqIm_sa))

private lemma exists_pos_dist_algebraMap_of_notMem_bot {A : Type*} [CStarAlgebra A]
    (U : Ultrafilter ℕ) (h1 : ‖(1 : A)‖ = 1) {r : CStarUltrapower U A}
    (hr : r ∉ (⊥ : Subalgebra ℂ (CStarUltrapower U A))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℂ, 2 * ε ≤ ‖r - algebraMap ℂ _ c‖ := by
  have hnorm_alg : ∀ c : ℂ, ‖algebraMap ℂ (CStarUltrapower U A) c‖ = ‖c‖ := fun c ↦ by
    rw [← AlgHomClass.commutes (CStarUltrapower.diagStarAlgHom U A),
      CStarUltrapower.norm_diagStarAlgHom, Algebra.algebraMap_eq_smul_one, norm_smul, h1, mul_one]
  have hisom : Isometry (algebraMap ℂ (CStarUltrapower U A)) :=
    AddMonoidHomClass.isometry_of_norm (algebraMap ℂ _) hnorm_alg
  let K : Set ℂ := Metric.closedBall 0 (2 * ‖r‖)
  have h0K : (0 : ℂ) ∈ K := by rw [Metric.mem_closedBall, dist_self]; positivity
  obtain ⟨c₀, _, hmin⟩ := (isCompact_closedBall (0 : ℂ) (2 * ‖r‖)).exists_isMinOn ⟨0, h0K⟩
    (continuous_const.sub hisom.continuous).norm.continuousOn
  have hpos : 0 < ‖r - algebraMap ℂ (CStarUltrapower U A) c₀‖ :=
    norm_sub_pos_iff.mpr fun heq ↦ hr (heq ▸ Subalgebra.algebraMap_mem _ c₀)
  refine ⟨‖r - algebraMap ℂ (CStarUltrapower U A) c₀‖ / 2, half_pos hpos, fun c ↦ ?_⟩
  rw [show 2 * (‖r - algebraMap ℂ (CStarUltrapower U A) c₀‖ / 2) =
    ‖r - algebraMap ℂ (CStarUltrapower U A) c₀‖ by ring]
  by_cases hc : c ∈ K
  · exact hmin hc
  · have hgt : 2 * ‖r‖ < ‖c‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hc
    have hle0 : ‖r - algebraMap ℂ (CStarUltrapower U A) c₀‖ ≤ ‖r‖ := by
      simpa [map_zero, sub_zero] using (hmin h0K :
        ‖r - algebraMap ℂ (CStarUltrapower U A) c₀‖ ≤
          ‖r - algebraMap ℂ (CStarUltrapower U A) 0‖)
    have hrev : ‖c‖ - ‖r‖ ≤ ‖r - algebraMap ℂ (CStarUltrapower U A) c‖ := by
      rw [← hnorm_alg c, norm_sub_rev]; exact norm_sub_norm_le _ _
    linarith

private lemma exists_selfAdjoint_lp_lift {A : Type*} [CStarAlgebra A] (U : Ultrafilter ℕ)
    {r : CStarUltrapower U A} (hr_sa : IsSelfAdjoint r) :
    ∃ x : CStarLpProduct (fun _ : ℕ ↦ A),
      CStarUltraproduct.mk U x = r ∧ ∀ n : ℕ, IsSelfAdjoint (x n) := by
  obtain ⟨x₀, hx₀⟩ := CStarUltraproduct.mk_surjective U r
  refine ⟨((2 : ℂ)⁻¹) • (x₀ + star x₀), ?_, fun n ↦ ?_⟩
  · rw [CStarUltraproduct.mk_smul, CStarUltraproduct.mk_add, CStarUltraproduct.mk_star, hx₀,
      hr_sa.star_eq, Algebra.smul_def,
      show r + r = algebraMap ℂ (CStarUltrapower U A) 2 * r by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one, add_mul, one_mul],
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), map_one, one_mul]
  · change star ((((2 : ℂ)⁻¹) • (x₀ + star x₀)) n) = (((2 : ℂ)⁻¹) • (x₀ + star x₀)) n
    rw [CStarLpProduct.smul_apply, CStarLpProduct.add_apply, CStarLpProduct.star_apply,
      star_smul, star_add, star_star, add_comm, show star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ by simp]

private lemma norm_sub_algebraMap_le_add {A : Type*} [CStarAlgebra A] (h1 : ‖(1 : A)‖ = 1)
    (a : A) (m t : ℝ) :
    ‖a - algebraMap ℂ A (m : ℂ)‖ ≤ ‖a - algebraMap ℂ A (t : ℂ)‖ + |t - m| := by
  have heq : (a - algebraMap ℂ A (m : ℂ)) - (a - algebraMap ℂ A (t : ℂ)) =
      ((t - m : ℝ) : ℂ) • (1 : A) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Complex.ofReal_sub,
      sub_smul]; abel
  calc ‖a - algebraMap ℂ A (m : ℂ)‖
      = ‖((a - algebraMap ℂ A (m : ℂ)) - (a - algebraMap ℂ A (t : ℂ))) +
          (a - algebraMap ℂ A (t : ℂ))‖ := by rw [sub_add_cancel]
    _ ≤ ‖(a - algebraMap ℂ A (m : ℂ)) - (a - algebraMap ℂ A (t : ℂ))‖ +
          ‖a - algebraMap ℂ A (t : ℂ)‖ := norm_add_le _ _
    _ = ‖a - algebraMap ℂ A (t : ℂ)‖ + |t - m| := by
      rw [heq, norm_smul, h1, mul_one, Complex.norm_real, Real.norm_eq_abs, add_comm]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma tendsto_zero_of_isCompactOperator_orthonormal {K : H →L[ℂ] H}
    (hK : IsCompactOperator (K : H → H)) {u : ℕ → H} (hu : Orthonormal ℂ u) :
    Tendsto (fun n ↦ ‖K (u n)‖) atTop (𝓝 0) := by
  by_contra hnt; rw [Metric.tendsto_atTop] at hnt; push Not at hnt; obtain ⟨ε, hε, hfreq⟩ := hnt
  have hfreq' : ∀ N : ℕ, ∃ n ≥ N, ε ≤ ‖K (u n)‖ := fun N ↦ by
    obtain ⟨n, hn, hlt⟩ := hfreq N
    exact ⟨n, hn, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hlt⟩
  let sub : ℕ → ℕ := Nat.rec (Classical.choose (hfreq' 0)) fun _ prev ↦
    Classical.choose (hfreq' (prev + 1))
  have hsub_mono : StrictMono sub := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hfreq' (sub k + 1))).1
  have hsub_ge : ∀ k : ℕ, ε ≤ ‖K (u (sub k))‖ := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hfreq' 0)).2
    | succ m => exact (Classical.choose_spec (hfreq' (sub m + 1))).2
  obtain ⟨y, -, φ, hφ_mono, hφ_lim⟩ :=
    (hK.isCompact_closure_image_closedBall (1 : ℝ)).tendsto_subseq
      fun k ↦ subset_closure ⟨u (sub k), by simp [Metric.mem_closedBall, hu.1 (sub k)], rfl⟩
  have hy_ge : ε ≤ ‖y‖ :=
    ge_of_tendsto hφ_lim.norm (Filter.Eventually.of_forall fun k ↦ hsub_ge (φ k))
  have hy_zero : ⟪y, y⟫_ℂ = 0 := by
    have hinner_lim : Tendsto (fun k ↦ ⟪y, K (u (sub (φ k)))⟫_ℂ) atTop (𝓝 ⟪y, y⟫_ℂ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hφ_lim
    have hsumm : Summable fun n : ℕ ↦ ‖⟪u n, (star K) y⟫_ℂ‖ ^ 2 :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ hu.sum_inner_products_le ((star K) y)
    have hnorm_lim' : Tendsto (fun n : ℕ ↦ ‖⟪u n, (star K) y⟫_ℂ‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsumm.tendsto_atTop_zero
      rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    have hinner_zero : Tendsto (fun k ↦ ⟪y, K (u (sub (φ k)))⟫_ℂ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (hnorm_lim'.comp (hsub_mono.comp hφ_mono).tendsto_atTop).congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        ← inner_conj_symm, RCLike.norm_conj]
    exact tendsto_nhds_unique hinner_lim hinner_zero
  rw [inner_self_eq_zero.mp hy_zero, norm_zero] at hy_ge; linarith

private lemma isUnit_of_isUnit_mul_self {R : Type*} [Ring R] {a : R} (h : IsUnit (a * a)) :
    IsUnit a := by
  obtain ⟨u, hu⟩ := h
  have h1 : a * (a * (u⁻¹ : Rˣ)) = 1 := by rw [← mul_assoc, ← hu, Units.mul_inv]
  have h2 : ((u⁻¹ : Rˣ) * a) * a = 1 := by rw [mul_assoc, ← hu, Units.inv_mul]
  have hcomm : (u⁻¹ : Rˣ) * a = a * (u⁻¹ : Rˣ) := by
    calc (u⁻¹ : Rˣ) * a = ((u⁻¹ : Rˣ) * a) * (a * (a * (u⁻¹ : Rˣ))) := by rw [h1, mul_one]
      _ = (((u⁻¹ : Rˣ) * a) * a) * (a * (u⁻¹ : Rˣ)) := by simp [mul_assoc]
      _ = a * (u⁻¹ : Rˣ) := by rw [h2, one_mul]
  exact ⟨⟨a, a * (u⁻¹ : Rˣ), h1, by rw [← hcomm, h2]⟩, rfl⟩

private lemma isSelfAdjoint_starProjection_aux (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    IsSelfAdjoint K.starProjection :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦
    K.inner_starProjection_left_eq_right u v

private lemma exists_unit_mem_orthogonal_norm_sub_lt {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {μ : ℝ} (hμ : (μ : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ T)
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] {η : ℝ} (hη : 0 < η) :
    ∃ x ∈ Vᗮ, ‖x‖ = 1 ∧ ‖(T - (μ : ℂ) • 1) x‖ < η := by
  by_contra hnone; push Not at hnone
  let S : H →L[ℂ] H := T - (μ : ℂ) • (1 : H →L[ℂ] H)
  have hS_sa : IsSelfAdjoint S := by
    change star (T - (μ : ℂ) • (1 : H →L[ℂ] H)) = T - (μ : ℂ) • (1 : H →L[ℂ] H)
    rw [star_sub, star_smul, star_one, hT.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hS_lb : ∀ x ∈ Vᗮ, η * ‖x‖ ≤ ‖S x‖ := fun x hx ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0; let u : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hge := hnone u (Vᗮ.smul_mem _ hx) (by simp [u, norm_smul, inv_mul_cancel₀ hnx.ne'])
      have hSu : ‖S u‖ = ‖x‖⁻¹ * ‖S x‖ := by
        change ‖S (((‖x‖⁻¹ : ℝ) : ℂ) • x)‖ = ‖x‖⁻¹ * ‖S x‖
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le)]
      rw [show (T - (μ : ℂ) • 1) u = S u from rfl, hSu] at hge
      have := mul_le_mul_of_nonneg_left hge hnx.le
      rwa [mul_comm ‖x‖ η, ← mul_assoc, mul_inv_cancel₀ hnx.ne', one_mul] at this
  have : CompleteSpace V := V.isClosed_of_finiteDimensional.completeSpace_coe
  have : V.HasOrthogonalProjection := inferInstance
  let P : H →L[ℂ] H := V.starProjection; let Q : H →L[ℂ] H := Vᗮ.starProjection
  have hQ_eq : Q = 1 - P := V.starProjection_orthogonal'
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_starProjection_aux V
  have hQ_sa : IsSelfAdjoint Q := isSelfAdjoint_starProjection_aux Vᗮ
  have hP_comp : IsCompactOperator (P : H → H) := by
    have hrange : LinearMap.range (P : H →ₗ[ℂ] H) ≤ V := by
      rintro y ⟨x, rfl⟩; exact Submodule.starProjection_apply_mem V x
    have hfr : (P : H →ₗ[ℂ] H).HasFiniteRange :=
      (Submodule.fg_iff_finiteDimensional _).mpr (Submodule.finiteDimensional_of_le hrange)
    exact hfr.isCompactOperator
  let N : H →L[ℂ] H := Q * S * S * Q + P
  have hN_unit : IsUnit N := by
    let c : NNReal := ⟨min (η ^ 2) 1, le_min (sq_nonneg η) zero_le_one⟩
    have hc : 0 < c := Subtype.mk_lt_mk.mpr (lt_min (sq_pos_of_pos hη) zero_lt_one)
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map N hc fun z ↦ ?_
    have hPz_mem : P z ∈ V := Submodule.starProjection_apply_mem V z
    have hQz_mem : Q z ∈ Vᗮ := Submodule.starProjection_apply_mem Vᗮ z
    have hinner1 : ⟪(Q * S * S * Q) z, z⟫_ℂ = ((‖S (Q z)‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪Q (S (S (Q z))), z⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hQ_sa.star_eq, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hS_sa.star_eq, inner_self_eq_norm_sq_to_K]; simp
    have hinner2 : ⟪P z, z⟫_ℂ = ((‖P z‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [← Submodule.starProjection_eq_self_iff.mpr hPz_mem]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hP_sa.star_eq, inner_self_eq_norm_sq_to_K]; simp
    have hNz : ⟪N z, z⟫_ℂ = (((‖S (Q z)‖ ^ 2 + ‖P z‖ ^ 2 : ℝ)) : ℂ) := by
      change ⟪(Q * S * S * Q) z + P z, z⟫_ℂ = _
      rw [inner_add_left, hinner1, hinner2]; push_cast; rfl
    have hpyth : ‖z‖ ^ 2 = ‖P z‖ ^ 2 + ‖Q z‖ ^ 2 := by
      calc ‖z‖ ^ 2 = ‖P z + Q z‖ ^ 2 := by rw [V.starProjection_add_starProjection_orthogonal z]
        _ = ‖P z‖ ^ 2 + ‖Q z‖ ^ 2 := by
          rw [norm_add_sq (𝕜 := ℂ), V.inner_right_of_mem_orthogonal hPz_mem hQz_mem]; simp
    have hS_sq : η ^ 2 * ‖Q z‖ ^ 2 ≤ ‖S (Q z)‖ ^ 2 := by
      linarith [pow_le_pow_left₀ (by positivity) (hS_lb (Q z) hQz_mem) 2, mul_pow η ‖Q z‖ 2]
    change ‖z‖ ^ 2 * min (η ^ 2) 1 ≤ ‖⟪N z, z⟫_ℂ‖
    rw [hNz, Complex.norm_real, Real.norm_of_nonneg (by positivity), hpyth]
    nlinarith [min_le_left (η ^ 2) 1, min_le_right (η ^ 2) 1, sq_nonneg ‖P z‖, sq_nonneg ‖Q z‖]
  have hpi_N : IsUnit (ContinuousLinearMap.calkinMk ℂ H N) :=
    (ContinuousLinearMap.calkinMk ℂ H).toRingHom.isUnit_map hN_unit
  have hpi_P : ContinuousLinearMap.calkinMk ℂ H P = 0 :=
    ContinuousLinearMap.calkinMk_eq_zero_iff.mpr hP_comp
  have hpi_Q : ContinuousLinearMap.calkinMk ℂ H Q = 1 := by
    rw [hQ_eq, map_sub, map_one, hpi_P, sub_zero]
  rw [show ContinuousLinearMap.calkinMk ℂ H N =
    ContinuousLinearMap.calkinMk ℂ H S * ContinuousLinearMap.calkinMk ℂ H S by
      simp [N, map_add, map_mul, hpi_P, hpi_Q]] at hpi_N
  rw [ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk, spectrum.mem_iff] at hμ
  refine hμ ?_; rw [Algebra.algebraMap_eq_smul_one]
  have hneg : (μ : ℂ) • (1 : ContinuousLinearMap.CalkinAlgebra ℂ H) -
      ContinuousLinearMap.calkinMk ℂ H T = -ContinuousLinearMap.calkinMk ℂ H S := by
    rw [show S = T - (μ : ℂ) • (1 : H →L[ℂ] H) from rfl, map_sub, map_smul, map_one, neg_sub]
  rw [hneg, IsUnit.neg_iff]; exact isUnit_of_isUnit_mul_self hpi_N

private lemma exists_extremal_essentialSpectrum (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ∃ μ₁ μ₂ : ℝ, (μ₁ : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ T ∧
      (μ₂ : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ T ∧ ‖ContinuousLinearMap.calkinMk ℂ H T -
        algebraMap ℂ _ (((μ₁ + μ₂) / 2 : ℝ) : ℂ)‖ ≤ (μ₂ - μ₁) / 2 := by
  have hq_sa : IsSelfAdjoint (ContinuousLinearMap.calkinMk ℂ H T) := by
    change star (ContinuousLinearMap.calkinMk ℂ H T) = _
    rw [ContinuousLinearMap.star_calkinMk, hT.star_eq]
  let S : Set ℝ := {t : ℝ | (t : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ T}
  have hreal : ∀ z ∈ ContinuousLinearMap.essentialSpectrum ℂ T, z = (z.re : ℂ) := fun z hz ↦ by
    rw [ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk] at hz
    exact hq_sa.mem_spectrum_eq_re hz
  have hS_ne : S.Nonempty := by
    obtain ⟨z, hz⟩ := ContinuousLinearMap.essentialSpectrum_nonempty hH T
    exact ⟨z.re, by simpa [S, ← hreal z hz] using hz⟩
  have hS_cpt : IsCompact S := by
    have heq : S = Complex.re '' ContinuousLinearMap.essentialSpectrum ℂ T := by
      ext t; exact ⟨fun ht ↦ ⟨(t : ℂ), ht, Complex.ofReal_re t⟩,
        fun ⟨z, hz, h⟩ ↦ h ▸ by simpa [S, ← hreal z hz] using hz⟩
    exact heq ▸ (ContinuousLinearMap.isCompact_essentialSpectrum T).image Complex.continuous_re
  obtain ⟨μ₁, hμ₁, hmin⟩ := hS_cpt.exists_isMinOn hS_ne continuousOn_id
  obtain ⟨μ₂, hμ₂, hmax⟩ := hS_cpt.exists_isMaxOn hS_ne continuousOn_id
  refine ⟨μ₁, μ₂, hμ₁, hμ₂, ?_⟩
  let m : ℝ := (μ₁ + μ₂) / 2; let T' : H →L[ℂ] H := T - (m : ℂ) • (1 : H →L[ℂ] H)
  have hT'_sa : IsSelfAdjoint T' := by
    change star (T - (m : ℂ) • (1 : H →L[ℂ] H)) = T - (m : ℂ) • (1 : H →L[ℂ] H)
    rw [star_sub, star_smul, star_one, hT.star_eq, Complex.star_def, Complex.conj_ofReal]
  have : IsStarNormal T' := hT'_sa.isStarNormal
  have hT'_norm : T'.IsEssentiallyNormal :=
    ContinuousLinearMap.IsEssentiallyNormal.of_isStarNormal T'
  have hpi_T' : ContinuousLinearMap.calkinMk ℂ H T' =
      ContinuousLinearMap.calkinMk ℂ H T - algebraMap ℂ _ (m : ℂ) := by
    rw [show T' = T - (m : ℂ) • (1 : H →L[ℂ] H) from rfl, map_sub, map_smul, map_one,
      Algebra.algebraMap_eq_smul_one]
  rw [← hpi_T', ContinuousLinearMap.norm_calkinMk, ← hT'_norm.sSup_norm_essentialSpectrum_eq hH]
  refine csSup_le ((ContinuousLinearMap.essentialSpectrum_nonempty hH T').image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk, hpi_T'] at hz
  have hzm : z + (m : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ T := by
    rw [ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk, spectrum.mem_iff]
    rw [spectrum.mem_iff] at hz; refine fun hu ↦ hz ?_
    rwa [show algebraMap ℂ (ContinuousLinearMap.CalkinAlgebra ℂ H) z -
        (ContinuousLinearMap.calkinMk ℂ H T - algebraMap ℂ _ (m : ℂ)) =
      algebraMap ℂ _ (z + (m : ℂ)) - ContinuousLinearMap.calkinMk ℂ H T by rw [map_add]; abel]
  have hzm_real : z + (m : ℂ) = (((z + (m : ℂ)).re : ℝ) : ℂ) := hreal _ hzm
  have hzm_S : (z + (m : ℂ)).re ∈ S := by
    change (((z + (m : ℂ)).re : ℝ) : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ T
    rwa [← hzm_real]
  dsimp only
  rw [show z = (((z + (m : ℂ)).re - m : ℝ) : ℂ) by
    rw [Complex.ofReal_sub, ← hzm_real, add_sub_cancel_right],
    Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hlo : μ₁ ≤ (z + (m : ℂ)).re := hmin hzm_S
  have hhi : (z + (m : ℂ)).re ≤ μ₂ := hmax hzm_S
  constructor <;> linarith [show m = (μ₁ + μ₂) / 2 from rfl]

private lemma exists_swap_isometry {u v : ℕ → H}
    (huv : Orthonormal ℂ (fun p : ℕ × Bool ↦ cond p.2 (v p.1) (u p.1))) :
    ∃ W : H →L[ℂ] H, ‖W‖ ≤ 1 ∧ ∀ m, W (u m) = v m ∧ W (v m) = u m := by
  classical
  let e : ℕ × Bool → H := fun p ↦ cond p.2 (v p.1) (u p.1)
  have he : Orthonormal ℂ e := huv
  let M : Submodule ℂ H := (Submodule.span ℂ (Set.range e)).topologicalClosure
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : M.HasOrthogonalProjection := inferInstance
  let f : ℕ × Bool → M := fun p ↦ ⟨e p, subset_closure (Submodule.subset_span ⟨p, rfl⟩)⟩
  have hf_orth : Orthonormal ℂ f :=
    ⟨fun p ↦ (Submodule.norm_coe (f p)).trans (he.1 p), fun {p q} hpq ↦ he.2 hpq⟩
  have hf_dense : ⊤ ≤ (Submodule.span ℂ (Set.range f)).topologicalClosure := by
    rintro ⟨x, hx⟩ -
    change (⟨x, hx⟩ : M) ∈ ((Submodule.span ℂ (Set.range f)).topologicalClosure : Set M)
    rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]; intro ε hε
    have hxM : x ∈ closure (Submodule.span ℂ (Set.range e) : Set H) := by
      rwa [← Submodule.topologicalClosure_coe]
    obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hxM ε hε
    have hyM : y ∈ M := subset_closure hy_span
    refine ⟨⟨y, hyM⟩, ?_, hy_dist⟩
    change (⟨y, hyM⟩ : M) ∈ Submodule.span ℂ (Set.range f)
    have hcomap : ∀ (w : H) (hw : w ∈ Submodule.span ℂ (Set.range e)) (hwM : w ∈ M),
        (⟨w, hwM⟩ : M) ∈ Submodule.span ℂ (Set.range f) := fun w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem z hz => rcases hz with ⟨p, rfl⟩; exact fun _ ↦ Submodule.subset_span ⟨p, rfl⟩
      | zero => exact fun _ ↦ Submodule.zero_mem _
      | add a b ha hb iha ihb =>
        exact fun _ ↦ Submodule.add_mem _ (iha (subset_closure ha)) (ihb (subset_closure hb))
      | smul c a ha iha => exact fun _ ↦ Submodule.smul_mem _ c (iha (subset_closure ha))
    exact hcomap y hy_span hyM
  let hb : HilbertBasis (ℕ × Bool) ℂ M := HilbertBasis.mk hf_orth hf_dense
  let boolNotEquiv : Bool ≃ Bool :=
    { toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not, right_inv := Bool.not_not }
  let swapPerm : (ℕ × Bool) ≃ (ℕ × Bool) := Equiv.prodCongr (Equiv.refl ℕ) boolNotEquiv
  have hswap_invol : ∀ p : ℕ × Bool, swapPerm (swapPerm p) = p := fun p ↦ by
    cases p; simp [swapPerm, boolNotEquiv]
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let permFun (σ : (ℕ × Bool) ≃ (ℕ × Bool))
      (g : lp (fun _ : ℕ × Bool ↦ ℂ) 2) : lp (fun _ : ℕ × Bool ↦ ℂ) 2 :=
    ⟨fun p ↦ g (σ p), (memℓp_gen_iff h2pos).mpr
      (((memℓp_gen_iff h2pos).mp (lp.memℓp g)).comp_injective σ.injective)⟩
  let permLp : lp (fun _ : ℕ × Bool ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ × Bool ↦ ℂ) 2 :=
    { toFun := permFun swapPerm, invFun := permFun swapPerm.symm
      left_inv := fun g ↦ by ext p; simp [permFun]
      right_inv := fun g ↦ by ext p; simp [permFun]
      map_add' := fun _ _ ↦ by ext p; rfl, map_smul' := fun _ _ ↦ by ext p; rfl
      norm_map' := fun g ↦ by
        change ‖permFun swapPerm g‖ = ‖g‖
        apply Real.rpow_left_injOn h2pos.ne' (norm_nonneg _) (norm_nonneg _); dsimp only
        rw [lp.norm_rpow_eq_tsum h2pos, lp.norm_rpow_eq_tsum h2pos]
        exact Equiv.tsum_eq swapPerm fun p ↦ ‖g p‖ ^ (2 : ℝ≥0∞).toReal }
  let swapM : M ≃ₗᵢ[ℂ] M := (hb.repr.trans permLp).trans hb.repr.symm
  let W : H →L[ℂ] H :=
    (M.subtypeL.comp swapM.toLinearIsometry.toContinuousLinearMap).comp M.orthogonalProjectionOnto +
      Mᗮ.starProjection
  have hW_apply : ∀ x : H,
      W x = M.subtypeL (swapM (M.orthogonalProjectionOnto x)) + Mᗮ.starProjection x := fun x ↦ by
    dsimp only [W]; rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap]; rfl
  have hW_norm : ‖W‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound W zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hxM : M.subtypeL (swapM (M.orthogonalProjectionOnto x)) ∈ M :=
      (swapM (M.orthogonalProjectionOnto x)).2
    have hxP : Mᗮ.starProjection x ∈ Mᗮ := Submodule.starProjection_apply_mem Mᗮ x
    have hW_sq : ‖W x‖ ^ 2 =
        ‖M.subtypeL (swapM (M.orthogonalProjectionOnto x))‖ ^ 2 + ‖Mᗮ.starProjection x‖ ^ 2 := by
      rw [hW_apply x, norm_add_sq (𝕜 := ℂ), M.inner_right_of_mem_orthogonal hxM hxP]; simp
    have hswap_n : ‖M.subtypeL (swapM (M.orthogonalProjectionOnto x))‖ = ‖M.starProjection x‖ := by
      change ‖(swapM (M.orthogonalProjectionOnto x) : H)‖ = ‖(M.orthogonalProjectionOnto x : H)‖
      rw [Submodule.norm_coe, Submodule.norm_coe, swapM.norm_map]
    have hx_sq : ‖x‖ ^ 2 = ‖M.starProjection x‖ ^ 2 + ‖Mᗮ.starProjection x‖ ^ 2 := by
      rw [show x = M.starProjection x + Mᗮ.starProjection x from
        (M.starProjection_add_starProjection_orthogonal x).symm, norm_add_sq (𝕜 := ℂ),
        M.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem M x) hxP]; simp
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hW_sq, hswap_n, hx_sq])
  refine ⟨W, hW_norm, fun m ↦ ?_⟩
  have hW_basis : ∀ p : ℕ × Bool, W (e p) = e (swapPerm p) := fun p ↦ by
    have hpM : e p ∈ M := subset_closure (Submodule.subset_span ⟨p, rfl⟩)
    have hproj : M.orthogonalProjectionOnto (e p) = f p :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hpM)
    have hperp : Mᗮ.starProjection (e p) = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero hpM
    have hfp : hb p = f p := congrFun (HilbertBasis.coe_mk hf_orth hf_dense) p
    have hfp' : hb (swapPerm p) = f (swapPerm p) :=
      congrFun (HilbertBasis.coe_mk hf_orth hf_dense) (swapPerm p)
    have hperm_single : permLp (lp.single 2 p (1 : ℂ)) = lp.single 2 (swapPerm p) (1 : ℂ) := by
      ext q
      change lp.single (E := fun _ : ℕ × Bool ↦ ℂ) 2 p (1 : ℂ) (swapPerm q) =
        lp.single (E := fun _ : ℕ × Bool ↦ ℂ) 2 (swapPerm p) (1 : ℂ) q
      simp only [lp.single_apply, Pi.single_apply]
      have hiff : swapPerm q = p ↔ q = swapPerm p :=
        ⟨fun h ↦ by rw [← h, hswap_invol], fun h ↦ by rw [h, hswap_invol]⟩
      by_cases h : q = swapPerm p
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr h) hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hiff.mp hp) h),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    have hswap : swapM (f p) = f (swapPerm p) := by
      change hb.repr.symm (permLp (hb.repr (f p))) = f (swapPerm p)
      rw [← hfp, hb.repr_self, hperm_single, hb.repr_symm_single, hfp']
    rw [hW_apply (e p), hproj, hswap, hperp, add_zero]; rfl
  exact ⟨by simpa [e, swapPerm, boolNotEquiv] using hW_basis (m, false),
    by simpa [e, swapPerm, boolNotEquiv] using hW_basis (m, true)⟩

private lemma exists_joint_orthonormal_approx_eigenvectors
    (b : ℕ → H →L[ℂ] H) (hb_sa : ∀ n, IsSelfAdjoint (b n)) (μ₁ μ₂ : ℕ → ℝ)
    (hμ₁ : ∀ n, (μ₁ n : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ (b n))
    (hμ₂ : ∀ n, (μ₂ n : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ (b n))
    (idx : ℕ → ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ u v : ℕ → H,
      Orthonormal ℂ (fun p : ℕ × Bool ↦ cond p.2 (v p.1) (u p.1)) ∧
      (∀ m, ‖(b (idx m) - (μ₁ (idx m) : ℂ) • 1) (u m)‖ < η) ∧
      (∀ m, ‖(b (idx m) - (μ₂ (idx m) : ℂ) • 1) (v m)‖ < η) := by
  let step (m : ℕ) (f : ∀ j < m, H × H) :
      {p : H × H //
        ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫_ℂ = 0 ∧
        (∀ j (hj : j < m), ⟪(f j hj).1, p.1⟫_ℂ = 0 ∧ ⟪(f j hj).2, p.1⟫_ℂ = 0 ∧
          ⟪(f j hj).1, p.2⟫_ℂ = 0 ∧ ⟪(f j hj).2, p.2⟫_ℂ = 0) ∧
        ‖(b (idx m) - (μ₁ (idx m) : ℂ) • 1) p.1‖ < η ∧
        ‖(b (idx m) - (μ₂ (idx m) : ℂ) • 1) p.2‖ < η} := by
    let S : Set H := ⋃ j : Fin m, {(f j.1 j.2).1, (f j.1 j.2).2}
    have hS_fin : S.Finite := Set.finite_iUnion fun _ ↦ Set.toFinite _
    let V : Submodule ℂ H := Submodule.span ℂ S
    have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ hS_fin
    have hex1 := exists_unit_mem_orthogonal_norm_sub_lt (hb_sa (idx m)) (hμ₁ (idx m)) V hη
    let x₁ : H := Classical.choose hex1; have hx₁ := Classical.choose_spec hex1
    let S' : Set H := insert x₁ S; let V' : Submodule ℂ H := Submodule.span ℂ S'
    have : FiniteDimensional ℂ V' := FiniteDimensional.span_of_finite ℂ (hS_fin.insert x₁)
    have hex2 := exists_unit_mem_orthogonal_norm_sub_lt (hb_sa (idx m)) (hμ₂ (idx m)) V' hη
    let x₂ : H := Classical.choose hex2; have hx₂ := Classical.choose_spec hex2
    have hx₁_orth : ∀ w ∈ S, ⟪w, x₁⟫_ℂ = 0 := fun w hw ↦
      V.inner_right_of_mem_orthogonal (Submodule.subset_span hw) hx₁.1
    have hx₂_orth : ∀ w ∈ S', ⟪w, x₂⟫_ℂ = 0 := fun w hw ↦
      V'.inner_right_of_mem_orthogonal (Submodule.subset_span hw) hx₂.1
    refine ⟨(x₁, x₂), hx₁.2.1, hx₂.2.1, hx₂_orth x₁ (Set.mem_insert _ _), fun j hj ↦ ?_,
      hx₁.2.2, hx₂.2.2⟩
    have h1 : (f j hj).1 ∈ S := Set.mem_iUnion.mpr ⟨⟨j, hj⟩, by simp⟩
    have h2 : (f j hj).2 ∈ S := Set.mem_iUnion.mpr ⟨⟨j, hj⟩, by simp⟩
    exact ⟨hx₁_orth _ h1, hx₁_orth _ h2, hx₂_orth _ (Set.mem_insert_of_mem _ h1),
      hx₂_orth _ (Set.mem_insert_of_mem _ h2)⟩
  let recPair : ℕ → H × H := WellFounded.fix Nat.lt_wfRel.wf fun m f ↦ (step m f).1
  have hrec : ∀ m : ℕ, recPair m = (step m fun j _ ↦ recPair j).1 := fun m ↦
    WellFounded.fix_eq Nat.lt_wfRel.wf (fun m f ↦ (step m f).1) m
  let u : ℕ → H := fun m ↦ (recPair m).1; let v : ℕ → H := fun m ↦ (recPair m).2
  have hprop : ∀ m : ℕ,
      ‖u m‖ = 1 ∧ ‖v m‖ = 1 ∧ ⟪u m, v m⟫_ℂ = 0 ∧
      (∀ j < m, ⟪u j, u m⟫_ℂ = 0 ∧ ⟪v j, u m⟫_ℂ = 0 ∧
        ⟪u j, v m⟫_ℂ = 0 ∧ ⟪v j, v m⟫_ℂ = 0) ∧
      ‖(b (idx m) - (μ₁ (idx m) : ℂ) • 1) (u m)‖ < η ∧
      ‖(b (idx m) - (μ₂ (idx m) : ℂ) • 1) (v m)‖ < η := fun m ↦ by
    simpa only [u, v, hrec m] using (step m fun j _ ↦ recPair j).2
  refine ⟨u, v, ⟨fun p ↦ ?_, fun {p q} hpq ↦ ?_⟩, fun m ↦ (hprop m).2.2.2.2.1,
    fun m ↦ (hprop m).2.2.2.2.2⟩
  · rcases p with ⟨m, (_ | _)⟩; exacts [(hprop m).1, (hprop m).2.1]
  · rcases p with ⟨m, c₁⟩; rcases q with ⟨n, c₂⟩
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have ho := (hprop n).2.2.2.1 m hlt
      cases c₁ <;> cases c₂ <;> dsimp only [cond] <;> simp [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2]
    · have hc : c₁ ≠ c₂ := fun h ↦ hpq (by rw [h])
      cases c₁ <;> cases c₂
      · exact absurd rfl hc
      · exact (hprop m).2.2.1
      · dsimp only [cond]; rw [← inner_conj_symm, (hprop m).2.2.1, map_zero]
      · exact absurd rfl hc
    · have ho := (hprop m).2.2.2.1 n hgt
      cases c₁ <;> cases c₂ <;> dsimp only [cond] <;>
        rw [← inner_conj_symm] <;> simp [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2]

private lemma calkin_commutator_norm_ge {B : H →L[ℂ] H} {W : H →L[ℂ] H} (hW_norm : ‖W‖ ≤ 1)
    {u v : ℕ → H} (huv : Orthonormal ℂ (fun p : ℕ × Bool ↦ cond p.2 (v p.1) (u p.1)))
    {μ₁ μ₂ ε : ℝ} (hε : 0 < ε) (hgap : 2 * ε ≤ μ₂ - μ₁) (φ : ℕ → ℕ) (hφ_inj : Function.Injective φ)
    (hu_err : ∀ k, ‖(B - (μ₁ : ℂ) • 1) (u (φ k))‖ < ε / 4)
    (hv_err : ∀ k, ‖(B - (μ₂ : ℂ) • 1) (v (φ k))‖ < ε / 4)
    (hW_u : ∀ k, W (u (φ k)) = v (φ k)) :
    ε ≤ ‖ContinuousLinearMap.calkinMk ℂ H B * ContinuousLinearMap.calkinMk ℂ H W -
          ContinuousLinearMap.calkinMk ℂ H W * ContinuousLinearMap.calkinMk ℂ H B‖ := by
  rw [← map_mul, ← map_mul, ← map_sub, ContinuousLinearMap.norm_calkinMk,
    ContinuousLinearMap.essentialNorm_eq_sInf_norm_add]
  refine le_csInf ⟨‖(B * W - W * B) + 0‖, 0, isCompactOperator_zero, rfl⟩ ?_
  rintro _ ⟨K, hK, rfl⟩
  have hu_seq : Orthonormal ℂ (fun k ↦ u (φ k)) :=
    (huv.comp (fun j ↦ (j, false)) (fun _ _ h ↦ by simpa using h)).comp φ hφ_inj
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp
    (tendsto_zero_of_isCompactOperator_orthonormal hK hu_seq)) (ε / 2) (half_pos hε)
  have hK_lt : ‖K (u (φ k))‖ < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk k le_rfl
  have hu_k := hu_err k; have hv_k := hv_err k
  have hdecomp : (B * W - W * B) (u (φ k)) = ((μ₂ - μ₁ : ℝ) : ℂ) • v (φ k) +
      (B - (μ₂ : ℂ) • 1) (v (φ k)) - W ((B - (μ₁ : ℂ) • 1) (u (φ k))) := by
    simp only [sub_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self, map_sub, map_smul,
      hW_u k, Complex.ofReal_sub, sub_smul]; abel
  have hW_err : ‖W ((B - (μ₁ : ℂ) • 1) (u (φ k)))‖ < ε / 4 :=
    (W.le_opNorm _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hW_norm).trans_lt hu_k)
  have hnorm_vk : ‖v (φ k)‖ = 1 := huv.1 (φ k, true)
  have hmain_norm : ‖((μ₂ - μ₁ : ℝ) : ℂ) • v (φ k)‖ = μ₂ - μ₁ := by
    rw [norm_smul, hnorm_vk, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 : ‖((μ₂ - μ₁ : ℝ) : ℂ) • v (φ k)‖ ≤ ‖(B * W - W * B) (u (φ k))‖ +
      ‖(B - (μ₂ : ℂ) • 1) (v (φ k))‖ + ‖W ((B - (μ₁ : ℂ) • 1) (u (φ k)))‖ := by
    calc ‖((μ₂ - μ₁ : ℝ) : ℂ) • v (φ k)‖
        = ‖(B * W - W * B) (u (φ k)) - (B - (μ₂ : ℂ) • 1) (v (φ k)) +
            W ((B - (μ₁ : ℂ) • 1) (u (φ k)))‖ := by rw [hdecomp]; abel_nf
      _ ≤ ‖(B * W - W * B) (u (φ k)) - (B - (μ₂ : ℂ) • 1) (v (φ k))‖ +
            ‖W ((B - (μ₁ : ℂ) • 1) (u (φ k)))‖ := norm_add_le _ _
      _ ≤ ‖(B * W - W * B) (u (φ k))‖ + ‖(B - (μ₂ : ℂ) • 1) (v (φ k))‖ +
            ‖W ((B - (μ₁ : ℂ) • 1) (u (φ k)))‖ := add_le_add (norm_sub_le _ _) le_rfl
  have htri : ‖(B * W - W * B) (u (φ k))‖ ≤
      ‖((B * W - W * B) + K) (u (φ k))‖ + ‖K (u (φ k))‖ := by
    conv_lhs => rw [show (B * W - W * B) (u (φ k)) =
      ((B * W - W * B) + K) (u (φ k)) - K (u (φ k)) by simp]
    exact norm_sub_le _ _
  calc ε ≤ ‖((B * W - W * B) + K) (u (φ k))‖ := by linarith
    _ ≤ ‖(B * W - W * B) + K‖ * ‖u (φ k)‖ := ((B * W - W * B) + K).le_opNorm _
    _ = ‖(B * W - W * B) + K‖ := by rw [hu_seq.1 k, mul_one]

/-- **Kirchberg's Calkin relative commutant theorem**: for an infinite-dimensional complex Hilbert
space `H` and any ultrafilter `U` on `ℕ`, the relative commutant of `CalkinAlgebra ℂ H` inside its
ultrapower `CStarUltrapower U (CalkinAlgebra ℂ H)` is trivial (`⊥`). -/
theorem calkinRelativeCommutant_eq_bot (hH : ¬ FiniteDimensional ℂ H) (U : Ultrafilter ℕ) :
    ultrapowerCommutant U (ContinuousLinearMap.CalkinAlgebra ℂ H) = ⊥ := by
  classical
  refine ultrapowerCommutant_eq_bot_of_selfAdjoint U fun r hr_comm hr_sa ↦ ?_
  by_contra hr_not_bot
  have h1norm : ‖(1 : ContinuousLinearMap.CalkinAlgebra ℂ H)‖ = 1 :=
    ContinuousLinearMap.norm_one_calkinAlgebra hH
  obtain ⟨ε, hε, hdist⟩ := exists_pos_dist_algebraMap_of_notMem_bot U h1norm hr_not_bot
  obtain ⟨x, hx_mk, hx_sa⟩ := exists_selfAdjoint_lp_lift U hr_sa
  have hlift : ∀ n : ℕ, ∃ b : H →L[ℂ] H, IsSelfAdjoint b ∧
      ContinuousLinearMap.calkinMk ℂ H b = x n ∧ ‖b‖ = ‖x n‖ := fun n ↦ by
    obtain ⟨b, hb_sa, hb_mk, hb_norm⟩ := TwoSidedIdeal.Quotient.exists_isSelfAdjoint_lift_norm_eq
      (ContinuousLinearMap.compactTwoSidedIdeal ℂ H) (hx_sa n)
    refine ⟨b, hb_sa, ?_, hb_norm⟩
    rwa [ContinuousLinearMap.calkinMk_eq_quotientMk, ← TwoSidedIdeal.Quotient.mkStarAlgHom_apply]
  choose b hb_sa hb_mk _ using hlift
  have hext : ∀ n : ℕ, ∃ μ₁ μ₂ : ℝ,
      (μ₁ : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ (b n) ∧
      (μ₂ : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ (b n) ∧
      ‖x n - algebraMap ℂ _ (((μ₁ + μ₂) / 2 : ℝ) : ℂ)‖ ≤ (μ₂ - μ₁) / 2 := fun n ↦ by
    simpa only [hb_mk n] using exists_extremal_essentialSpectrum hH (hb_sa n)
  choose μ₁ μ₂ hμ₁ hμ₂ hdiam_ge using hext
  let mid : ℕ → ℝ := fun n ↦ (μ₁ n + μ₂ n) / 2
  have hmid_mem : mid ⁻¹' Set.Icc (-‖x‖) ‖x‖ ∈ (U : Filter ℕ) :=
    Filter.Eventually.of_forall fun n ↦ by
      have hbd : ∀ {t : ℝ}, (t : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ (b n) → |t| ≤ ‖x‖ :=
        fun ht ↦ by
          have := ContinuousLinearMap.norm_le_essentialNorm_of_mem_essentialSpectrum ht
          rw [Complex.norm_real, Real.norm_eq_abs, ← ContinuousLinearMap.norm_calkinMk, hb_mk n]
            at this; exact this.trans (CStarLpProduct.norm_apply_le x n)
      have h1 := abs_le.mp (hbd (hμ₁ n)); have h2 := abs_le.mp (hbd (hμ₂ n))
      exact ⟨by linarith [show mid n = (μ₁ n + μ₂ n) / 2 from rfl],
        by linarith [show mid n = (μ₁ n + μ₂ n) / 2 from rfl]⟩
  obtain ⟨m, -, hmid_lim⟩ := (isCompact_Icc : IsCompact (Set.Icc (-‖x‖) ‖x‖)).ultrafilter_le_nhds'
    (U.map mid) hmid_mem
  let y : CStarLpProduct (fun _ : ℕ ↦ ContinuousLinearMap.CalkinAlgebra ℂ H) :=
    x - CStarLpProduct.diagStarAlgHom ℕ _ (algebraMap ℂ _ (m : ℂ))
  have hy_mk : CStarUltraproduct.mk U y = r - algebraMap ℂ _ (m : ℂ) := by
    change CStarUltraproduct.mk U
      (x - CStarLpProduct.diagStarAlgHom ℕ _ (algebraMap ℂ _ (m : ℂ))) = _
    rw [CStarUltraproduct.mk_sub, hx_mk, ← CStarUltrapower.diagStarAlgHom_apply,
      AlgHomClass.commutes]
  have hy_norm : 2 * ε ≤ ‖CStarUltraproduct.mk U y‖ := hy_mk ▸ hdist (m : ℂ)
  have hy_lim : Tendsto (fun n ↦ ‖y n‖) (U : Filter ℕ) (𝓝 ‖CStarUltraproduct.mk U y‖) := by
    rw [CStarUltraproduct.norm_mk]; exact tendsto_norm_ultralimitNorm U y
  have hA_mem : {n : ℕ | 2 * ε ≤ μ₂ n - μ₁ n} ∈ (U : Filter ℕ) := by
    have h1 : ∀ᶠ n in (U : Filter ℕ), (3 / 2 : ℝ) * ε < ‖y n‖ := hy_lim.eventually
      (isOpen_Ioi.mem_nhds (show (3 / 2 : ℝ) * ε < ‖CStarUltraproduct.mk U y‖ by linarith))
    have h2 : ∀ᶠ n in (U : Filter ℕ), |mid n - m| < ε / 2 := by
      filter_upwards [(Metric.tendsto_nhds.mp hmid_lim) (ε / 2) (half_pos hε)] with n hn
      rwa [Real.dist_eq] at hn
    filter_upwards [h1, h2] with n hn1 hn2
    have hyn : y n = x n - algebraMap ℂ _ (m : ℂ) := by
      dsimp only [y]
      rw [CStarLpProduct.sub_apply, CStarLpProduct.diagStarAlgHom_apply]
    have hny : ‖y n‖ ≤ (μ₂ n - μ₁ n) / 2 + |mid n - m| :=
      ((congrArg norm hyn).trans_le (norm_sub_algebraMap_le_add h1norm (x n) m (mid n))).trans
        (add_le_add (hdiam_ge n) le_rfl)
    linarith
  let idx : ℕ → ℕ := fun j ↦ (Nat.pairEquiv.symm j).1
  obtain ⟨u, v, huv, hu_err, hv_err⟩ := exists_joint_orthonormal_approx_eigenvectors b hb_sa μ₁ μ₂
    hμ₁ hμ₂ idx (by positivity : 0 < ε / 4)
  obtain ⟨W, hW_norm, hW_swap⟩ := exists_swap_isometry huv
  have hx_comm : CStarUltraproduct.mk U x ∈ ultrapowerCommutant U
      (ContinuousLinearMap.CalkinAlgebra ℂ H) := hx_mk.symm ▸ hr_comm
  have htend0 := mk_mem_ultrapowerCommutant_iff.mp hx_comm (ContinuousLinearMap.calkinMk ℂ H W)
  have hlt_ev : ∀ᶠ n in (U : Filter ℕ),
      ‖x n * ContinuousLinearMap.calkinMk ℂ H W -
        ContinuousLinearMap.calkinMk ℂ H W * x n‖ < ε := by
    filter_upwards [(Metric.tendsto_nhds.mp htend0) ε hε] with n hn
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn
  have hbot_ev : ∀ᶠ _ in (U : Filter ℕ), False := by
    filter_upwards [hA_mem, hlt_ev] with n hnA hnlt
    have hge := calkin_commutator_norm_ge hW_norm huv hε hnA (fun k ↦ Nat.pairEquiv (n, k))
      (fun _ _ hk ↦ congrArg Prod.snd (Nat.pairEquiv.injective hk))
      (fun k ↦ by simpa [idx] using hu_err (Nat.pairEquiv (n, k)))
      (fun k ↦ by simpa [idx] using hv_err (Nat.pairEquiv (n, k)))
      (fun k ↦ (hW_swap (Nat.pairEquiv (n, k))).1)
    rw [hb_mk n] at hge; exact absurd hge (not_le.mpr hnlt)
  exact U.neBot.ne (Filter.empty_mem_iff_bot.mp hbot_ev)

/-! ### Scalar-plus-compact and injective finite-rank lifting for `B(H)` -/

private lemma isSelfAdjoint_rankOne_self (v : H) :
    IsSelfAdjoint (InnerProductSpace.rankOne ℂ v v) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    change ⟪InnerProductSpace.rankOne ℂ v v x, y⟫_ℂ = ⟪x, InnerProductSpace.rankOne ℂ v v y⟫_ℂ
    rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      inner_smul_left, inner_smul_right, inner_conj_symm (𝕜 := ℂ) x v, mul_comm]

private lemma isSelfAdjoint_finiteRank_approx {K : H →L[ℂ] H}
    (hK : IsCompactOperator (K : H → H)) (hK_sa : IsSelfAdjoint K) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : H →L[ℂ] H,
      IsSelfAdjoint R ∧ (R : H →ₗ[ℂ] H).HasFiniteRange ∧ ‖R‖ ≤ ‖K‖ ∧ ‖K - R‖ ≤ ε := by
  obtain ⟨R₀, hR₀_fr, hKR₀⟩ :=
    ContinuousLinearMap.exists_hasFiniteRange_norm_sub_le hK (half_pos hε)
  let W : Submodule ℂ H := LinearMap.range (R₀ : H →ₗ[ℂ] H)
  have : FiniteDimensional ℂ W := (Submodule.fg_iff_finiteDimensional W).mp hR₀_fr
  have : CompleteSpace W := W.isClosed_of_finiteDimensional.completeSpace_coe
  have : W.HasOrthogonalProjection := inferInstance
  let P : H →L[ℂ] H := W.starProjection; let Q : H →L[ℂ] H := Wᗮ.starProjection
  have hQ_eq : Q = 1 - P := W.starProjection_orthogonal'
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_starProjection_aux W
  have hQ_sa : IsSelfAdjoint Q := isSelfAdjoint_starProjection_aux Wᗮ
  have hQR₀ : Q * R₀ = 0 := by
    ext x; simp only [mul_apply_eq_comp, zero_apply]
    exact Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ x)
  have hR₀Q : star R₀ * Q = 0 := by
    have := congrArg star hQR₀; rwa [star_mul, hQ_sa.star_eq, star_zero] at this
  let R : H →L[ℂ] H := P * K * P
  have hR_sa : IsSelfAdjoint R := by
    change star (P * K * P) = P * K * P
    rw [star_mul, star_mul, hP_sa.star_eq, hK_sa.star_eq, mul_assoc]
  have hR_fr : (R : H →ₗ[ℂ] H).HasFiniteRange := by
    have hle : LinearMap.range (R : H →ₗ[ℂ] H) ≤ W := by
      rintro y ⟨x, rfl⟩; change (P * K * P) x ∈ W; simp only [mul_apply_eq_comp]
      exact Submodule.starProjection_apply_mem W _
    exact (Submodule.fg_iff_finiteDimensional _).mpr (Submodule.finiteDimensional_of_le hle)
  have hR_norm : ‖R‖ ≤ ‖K‖ := by
    refine ContinuousLinearMap.opNorm_le_bound R (norm_nonneg K) fun x ↦ ?_
    calc ‖R x‖ = ‖P (K (P x))‖ := by simp [R, mul_apply_eq_comp]
      _ ≤ ‖K (P x)‖ := W.norm_starProjection_apply_le _
      _ ≤ ‖K‖ * ‖P x‖ := K.le_opNorm _
      _ ≤ ‖K‖ * ‖x‖ := mul_le_mul_of_nonneg_left (W.norm_starProjection_apply_le x) (norm_nonneg K)
  have hdiff_eq : K - R = Q * (K - R₀) + P * star (K - R₀) * Q := by
    have h1 : Q * (K - R₀) = K - P * K := by rw [mul_sub, hQR₀, sub_zero, hQ_eq, sub_mul, one_mul]
    have h2 : P * star (K - R₀) * Q = P * K - R := by
      rw [star_sub, hK_sa.star_eq, mul_sub, sub_mul, mul_assoc P (star R₀) Q, hR₀Q, mul_zero,
        sub_zero, hQ_eq, mul_sub, mul_one]
    rw [h1, h2, sub_add_sub_cancel]
  have hterm1 : ‖Q * (K - R₀)‖ ≤ ε / 2 := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (K - R₀)) fun x ↦ ?_).trans hKR₀
    simp only [mul_apply_eq_comp]
    exact (Wᗮ.norm_starProjection_apply_le _).trans ((K - R₀).le_opNorm x)
  have hterm2 : ‖P * star (K - R₀) * Q‖ ≤ ε / 2 := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (star (K - R₀))) fun x ↦ ?_).trans
      (by rwa [norm_star])
    simp only [mul_apply_eq_comp]
    exact (W.norm_starProjection_apply_le _).trans (((star (K - R₀)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Wᗮ.norm_starProjection_apply_le x) (norm_nonneg _)))
  refine ⟨R, hR_sa, hR_fr, hR_norm, ?_⟩
  calc ‖K - R‖ = ‖Q * (K - R₀) + P * star (K - R₀) * Q‖ := by rw [hdiff_eq]
    _ ≤ ‖Q * (K - R₀)‖ + ‖P * star (K - R₀) * Q‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hterm1 hterm2
    _ = ε := add_halves ε

private lemma perturb_unit_selfAdjoint_finiteRank (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT_norm : ‖T‖ = 1) (hT_sa : IsSelfAdjoint T)
    (hT_fr : (T : H →ₗ[ℂ] H).HasFiniteRange) (S : Finset (H →L[ℂ] H))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ B : H →L[ℂ] H,
      B ∉ S ∧ ‖B‖ = 1 ∧ IsSelfAdjoint B ∧ (B : H →ₗ[ℂ] H).HasFiniteRange ∧ ‖B - T‖ ≤ η := by
  classical
  let V : Submodule ℂ H := LinearMap.range (T : H →ₗ[ℂ] H)
  have : FiniteDimensional ℂ V := (Submodule.fg_iff_finiteDimensional V).mp hT_fr
  have h0_ess : ((0 : ℝ) : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ (0 : H →L[ℂ] H) := by
    rw [Complex.ofReal_zero,
      ContinuousLinearMap.calkin_essentialSpectrum_zero_of_not_finiteDimensional hH]
    exact Set.mem_singleton 0
  obtain ⟨v, hv_mem, hv_norm, -⟩ :=
    exists_unit_mem_orthogonal_norm_sub_lt (IsSelfAdjoint.zero (H →L[ℂ] H)) h0_ess V zero_lt_one
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv_norm]; simp
  have hTv : T v = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp <| by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hT_sa.star_eq]
    exact V.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ (T v)) hv_mem
  let P : H →L[ℂ] H := InnerProductSpace.rankOne ℂ v v
  have hP_norm : ‖P‖ = 1 := by rw [InnerProductSpace.norm_rankOne, hv_norm, mul_one]
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_rankOne_self v
  let B : ℝ → H →L[ℂ] H := fun t ↦ T + (t : ℂ) • P
  have hB_props : ∀ {t : ℝ}, 0 ≤ t → t ≤ η →
      ‖B t‖ = 1 ∧ IsSelfAdjoint (B t) ∧ ((B t) : H →ₗ[ℂ] H).HasFiniteRange ∧ ‖B t - T‖ ≤ η := by
    intro t ht0 htη; have ht1 : t ≤ 1 := htη.trans hη1
    have hB_sa : IsSelfAdjoint (B t) := by
      change star (T + (t : ℂ) • P) = T + (t : ℂ) • P
      rw [star_add, hT_sa.star_eq, star_smul, hP_sa.star_eq, Complex.star_def, Complex.conj_ofReal]
    have hB_fr : ((B t) : H →ₗ[ℂ] H).HasFiniteRange := by
      let W : Submodule ℂ H := V ⊔ (ℂ ∙ v)
      have hle : LinearMap.range ((B t) : H →ₗ[ℂ] H) ≤ W := by
        rintro w ⟨x, rfl⟩; change T x + (t : ℂ) • (InnerProductSpace.rankOne ℂ v v x) ∈ W
        rw [InnerProductSpace.rankOne_apply, smul_smul]
        exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x)
          (Submodule.mem_span_singleton.mpr ⟨(t : ℂ) * ⟪v, x⟫_ℂ, rfl⟩)
      have : FiniteDimensional ℂ W :=
        (Submodule.fg_iff_finiteDimensional W).mp (hT_fr.sup (Submodule.fg_span_singleton v))
      exact (Submodule.fg_iff_finiteDimensional _).mpr (Submodule.finiteDimensional_of_le hle)
    have hB_err : ‖B t - T‖ ≤ η := by
      rw [show B t - T = (t : ℂ) • P from add_sub_cancel_left T _, norm_smul, hP_norm, mul_one,
        Complex.norm_real, Real.norm_of_nonneg ht0]; exact htη
    have hB_norm : ‖B t‖ = 1 := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound (B t) zero_le_one fun x ↦ ?_
        rw [one_mul]; let z : H := P x; let y : H := x - z
        have hz_eq : z = ⟪v, x⟫_ℂ • v := InnerProductSpace.rankOne_apply v v x
        have hvy : ⟪v, y⟫_ℂ = 0 := by
          change ⟪v, x - ⟪v, x⟫_ℂ • v⟫_ℂ = 0
          rw [inner_sub_right, inner_smul_right, hvv, mul_one, sub_self]
        have hy_v : ⟪y, v⟫_ℂ = 0 := by rw [← inner_conj_symm, hvy, map_zero]
        have hyz_orth : ⟪y, z⟫_ℂ = 0 := by rw [hz_eq, inner_smul_right, hy_v, mul_zero]
        have hx_sq : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
          rw [show x = y + z by rw [sub_add_cancel], norm_add_sq (𝕜 := ℂ), hyz_orth]; simp
        have hTx : T x = T y := by
          rw [show x = y + z by rw [sub_add_cancel], map_add, hz_eq, map_smul, hTv, smul_zero,
            add_zero]
        have hTy_orth : ⟪T y, (t : ℂ) • z⟫_ℂ = 0 :=
          V.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ y)
            (Vᗮ.smul_mem _ (hz_eq ▸ Vᗮ.smul_mem _ hv_mem))
        have hBx_sq : ‖(B t) x‖ ^ 2 = ‖T y‖ ^ 2 + ‖(t : ℂ) • z‖ ^ 2 := by
          change ‖T x + (t : ℂ) • z‖ ^ 2 = _; rw [hTx, norm_add_sq (𝕜 := ℂ), hTy_orth]; simp
        have hTy_le : ‖T y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by simpa [hT_norm] using T.le_opNorm y) 2
        have htz_le : ‖(t : ℂ) • z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
          exact mul_le_of_le_one_left (norm_nonneg z) ht1
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
      · rw [← hT_norm]
        refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg (B t)) fun x ↦ ?_
        have hPx : P x = ⟪v, x⟫_ℂ • v := InnerProductSpace.rankOne_apply v v x
        have horth : ⟪T x, (t : ℂ) • P x⟫_ℂ = 0 :=
          V.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ x)
            (Vᗮ.smul_mem _ (hPx ▸ Vᗮ.smul_mem _ hv_mem))
        have heq : ‖(B t) x‖ ^ 2 = ‖T x‖ ^ 2 + ‖(t : ℂ) • P x‖ ^ 2 := by
          change ‖T x + (t : ℂ) • P x‖ ^ 2 = _; rw [norm_add_sq (𝕜 := ℂ), horth]; simp
        exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          (by linarith [sq_nonneg ‖(t : ℂ) • P x‖])).trans ((B t).le_opNorm x)
    exact ⟨hB_norm, hB_sa, hB_fr, hB_err⟩
  let τ : Fin (S.card + 1) → ℝ := fun k ↦ η / (k.1 + 1 : ℝ)
  have hτ_inj : Function.Injective fun k : Fin (S.card + 1) ↦ B (τ k) := by
    intro k₁ k₂ hk
    have hv_eq : (B (τ k₁)) v = (B (τ k₂)) v := congrArg (fun L : H →L[ℂ] H ↦ L v) hk
    have hBv : ∀ t : ℝ, (B t) v = (t : ℂ) • v := fun t ↦ by
      change T v + (t : ℂ) • (InnerProductSpace.rankOne ℂ v v v) = (t : ℂ) • v
      rw [hTv, zero_add, InnerProductSpace.rankOne_apply, hvv, one_smul]
    rw [hBv, hBv] at hv_eq
    have hnorm0 : |τ k₁ - τ k₂| = 0 := by
      have h1 := congrArg norm (show ((τ k₁ - τ k₂ : ℝ) : ℂ) • v = 0 by
        rw [Complex.ofReal_sub, sub_smul, hv_eq, sub_self])
      rwa [norm_smul, hv_norm, mul_one, norm_zero, Complex.norm_real, Real.norm_eq_abs] at h1
    have hτ_eq : τ k₁ = τ k₂ := sub_eq_zero.mp (abs_eq_zero.mp hnorm0)
    have hpos1 : (0 : ℝ) < k₁.1 + 1 := by positivity
    have hpos2 : (0 : ℝ) < k₂.1 + 1 := by positivity
    have hden_eq : (k₁.1 : ℝ) + 1 = (k₂.1 : ℝ) + 1 :=
      mul_left_cancel₀ hη0.ne' ((div_eq_div_iff hpos1.ne' hpos2.ne').mp hτ_eq).symm
    exact Fin.ext (by exact_mod_cast add_right_cancel hden_eq)
  let cand : Finset (H →L[ℂ] H) := Finset.univ.image fun k : Fin (S.card + 1) ↦ B (τ k)
  have hcard : cand.card = S.card + 1 := by
    rw [Finset.card_image_of_injective _ hτ_inj, Finset.card_fin]
  have hex : ∃ X ∈ cand, X ∉ S := by
    by_contra hsub; push Not at hsub; have := Finset.card_le_card hsub; omega
  obtain ⟨X, hX_cand, hX_notMem⟩ := hex
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hX_cand
  have hτ0 : 0 ≤ τ k := by dsimp only [τ]; positivity
  have hτη : τ k ≤ η := div_le_self hη0.le (by exact_mod_cast Nat.succ_pos k.1)
  obtain ⟨h1, h2, h3, h4⟩ := hB_props hτ0 hτη
  exact ⟨B (τ k), hX_notMem, h1, h2, h3, h4⟩

private lemma normalize_and_perturb_lp (hH : ¬ FiniteDimensional ℂ H)
    {U : Ultrafilter ℕ} (hU : U.IsFree) (r : CStarLpProduct (fun _ : ℕ ↦ (H →L[ℂ] H)))
    (hr_norm : ‖CStarUltraproduct.mk U r‖ = 1)
    (hr_sa : ∀ n : ℕ, IsSelfAdjoint (r n))
    (hr_fr : ∀ n : ℕ, (r n : H →ₗ[ℂ] H).HasFiniteRange) :
    ∃ a : CStarLpProduct (fun _ : ℕ ↦ (H →L[ℂ] H)),
      CStarUltraproduct.mk U a = CStarUltraproduct.mk U r ∧
      Function.Injective a ∧
      ∀ n : ℕ, ‖a n‖ = 1 ∧ IsSelfAdjoint (a n) ∧ (a n : H →ₗ[ℂ] H).HasFiniteRange := by
  classical
  have h0_ess : ((0 : ℝ) : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ (0 : H →L[ℂ] H) := by
    rw [Complex.ofReal_zero,
      ContinuousLinearMap.calkin_essentialSpectrum_zero_of_not_finiteDimensional hH]
    exact Set.mem_singleton 0
  obtain ⟨v₀, -, hv₀_norm, -⟩ := exists_unit_mem_orthogonal_norm_sub_lt
    (IsSelfAdjoint.zero (H →L[ℂ] H)) h0_ess (⊥ : Submodule ℂ H) zero_lt_one
  let P₀ : H →L[ℂ] H := InnerProductSpace.rankOne ℂ v₀ v₀
  have hP₀_norm : ‖P₀‖ = 1 := by rw [InnerProductSpace.norm_rankOne, hv₀_norm, mul_one]
  have hP₀_sa : IsSelfAdjoint P₀ := isSelfAdjoint_rankOne_self v₀
  have hP₀_fr : (P₀ : H →ₗ[ℂ] H).HasFiniteRange := by
    have hle : LinearMap.range (P₀ : H →ₗ[ℂ] H) ≤ (ℂ ∙ v₀) := by
      rintro y ⟨x, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨⟪v₀, x⟫_ℂ,
        (InnerProductSpace.rankOne_apply v₀ v₀ x).symm⟩
    have : FiniteDimensional ℂ (ℂ ∙ v₀) :=
      (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span_singleton v₀)
    exact (Submodule.fg_iff_finiteDimensional _).mpr (Submodule.finiteDimensional_of_le hle)
  let a₀Fun : ℕ → H →L[ℂ] H := fun n ↦
    if (1 / 2 : ℝ) ≤ ‖r n‖ then ((‖r n‖⁻¹ : ℝ) : ℂ) • r n else P₀
  have ha₀_props : ∀ n : ℕ,
      ‖a₀Fun n‖ = 1 ∧ IsSelfAdjoint (a₀Fun n) ∧ (a₀Fun n : H →ₗ[ℂ] H).HasFiniteRange := by
    intro n; dsimp only [a₀Fun]; split_ifs with hge
    · have hpos : 0 < ‖r n‖ := by linarith
      refine ⟨by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne'], ?_, ?_⟩
      · change star (((‖r n‖⁻¹ : ℝ) : ℂ) • r n) = _
        rw [star_smul, (hr_sa n).star_eq, Complex.star_def, Complex.conj_ofReal]
      · have hle : LinearMap.range ((((‖r n‖⁻¹ : ℝ) : ℂ) • r n : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
            LinearMap.range (r n : H →ₗ[ℂ] H) := by
          rintro y ⟨x, rfl⟩; exact ⟨((‖r n‖⁻¹ : ℝ) : ℂ) • x, (r n).map_smul _ x⟩
        have : FiniteDimensional ℂ (LinearMap.range (r n : H →ₗ[ℂ] H)) :=
          (Submodule.fg_iff_finiteDimensional _).mp (hr_fr n)
        exact (Submodule.fg_iff_finiteDimensional _).mpr (Submodule.finiteDimensional_of_le hle)
    · exact ⟨hP₀_norm, hP₀_sa, hP₀_fr⟩
  let a₀ : CStarLpProduct (fun _ : ℕ ↦ (H →L[ℂ] H)) :=
    CStarLpProduct.ofFun a₀Fun ⟨1, fun n ↦ (ha₀_props n).1.le⟩
  have ha₀_mk : CStarUltraproduct.mk U a₀ = CStarUltraproduct.mk U r := by
    rw [CStarUltraproduct.mk_eq_iff, ultralimitNorm_eq_iff_tendsto]
    have hr_norm_lim : Tendsto (fun n : ℕ ↦ ‖r n‖) (U : Filter ℕ) (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ ‖r n‖) (U : Filter ℕ)
          (𝓝 ‖CStarUltraproduct.mk U r‖) := by
        rw [CStarUltraproduct.norm_mk]; exact tendsto_norm_ultralimitNorm U r
      rwa [hr_norm] at h0
    have hev_ge : ∀ᶠ n in (U : Filter ℕ), (1 / 2 : ℝ) ≤ ‖r n‖ := by
      filter_upwards [hr_norm_lim.eventually
        (isOpen_Ioi.mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn; exact hn.le
    refine (show Tendsto (fun n : ℕ ↦ |1 - ‖r n‖|) (U : Filter ℕ) (𝓝 0) by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hr_norm_lim).abs).congr' ?_
    filter_upwards [hev_ge] with n hge
    have hpos : 0 < ‖r n‖ := by linarith
    have ha₀n : a₀ n = ((‖r n‖⁻¹ : ℝ) : ℂ) • r n := by
      rw [CStarLpProduct.ofFun_apply]; exact ite_eq_left_iff.mpr fun hn ↦ absurd hge hn
    rw [CStarLpProduct.sub_apply, ha₀n]
    rw [show ((‖r n‖⁻¹ : ℝ) : ℂ) • r n - r n = ((‖r n‖⁻¹ - 1 : ℝ) : ℂ) • r n by
      rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]]
    calc |1 - ‖r n‖| = |(‖r n‖⁻¹ - 1) * ‖r n‖| := by
            rw [sub_mul, inv_mul_cancel₀ hpos.ne', one_mul, abs_sub_comm]
      _ = |‖r n‖⁻¹ - 1| * ‖r n‖ := by rw [abs_mul, abs_of_pos hpos]
      _ = ‖((‖r n‖⁻¹ - 1 : ℝ) : ℂ) • r n‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  let step (n : ℕ) (f : ∀ j < n, H →L[ℂ] H) :
      {B : H →L[ℂ] H //
        B ∉ Finset.univ.image (fun j : Fin n ↦ f j.1 j.2) ∧
        ‖B‖ = 1 ∧ IsSelfAdjoint B ∧ (B : H →ₗ[ℂ] H).HasFiniteRange ∧
        ‖B - a₀Fun n‖ ≤ 1 / (n + 2 : ℝ)} := by
    have hex := perturb_unit_selfAdjoint_finiteRank hH (ha₀_props n).1 (ha₀_props n).2.1
      (ha₀_props n).2.2 (Finset.univ.image fun j : Fin n ↦ f j.1 j.2) (by positivity)
      (div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ n + 2) (by positivity))
    exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let aFun : ℕ → H →L[ℂ] H := WellFounded.fix Nat.lt_wfRel.wf fun n f ↦ (step n f).1
  have ha_rec : ∀ n : ℕ, aFun n = (step n fun j _ ↦ aFun j).1 := fun n ↦
    WellFounded.fix_eq Nat.lt_wfRel.wf (fun n f ↦ (step n f).1) n
  have ha_spec : ∀ n : ℕ,
      aFun n ∉ Finset.univ.image (fun j : Fin n ↦ aFun j.1) ∧
      ‖aFun n‖ = 1 ∧ IsSelfAdjoint (aFun n) ∧ (aFun n : H →ₗ[ℂ] H).HasFiniteRange ∧
      ‖aFun n - a₀Fun n‖ ≤ 1 / (n + 2 : ℝ) := fun n ↦ by
    simpa only [ha_rec n] using (step n fun j _ ↦ aFun j).2
  let a : CStarLpProduct (fun _ : ℕ ↦ (H →L[ℂ] H)) :=
    CStarLpProduct.ofFun aFun ⟨1, fun n ↦ (ha_spec n).2.1.le⟩
  have ha_mk : CStarUltraproduct.mk U a = CStarUltraproduct.mk U r := by
    rw [← ha₀_mk, CStarUltraproduct.mk_eq_iff, ultralimitNorm_eq_iff_tendsto]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU.le_atTop)
    rw [CStarLpProduct.sub_apply, CStarLpProduct.ofFun_apply, CStarLpProduct.ofFun_apply]
    exact ((ha_spec n).2.2.2.2).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have ha_inj : Function.Injective a := fun m n hmn ↦ by
    have hmn' : aFun m = aFun n := by simpa only [a, CStarLpProduct.ofFun_apply] using hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact absurd (Finset.mem_image.mpr ⟨⟨m, hlt⟩, Finset.mem_univ _, hmn'⟩) (ha_spec n).1
    · rfl
    · exact absurd (Finset.mem_image.mpr ⟨⟨n, hgt⟩, Finset.mem_univ _, hmn'.symm⟩) (ha_spec m).1
  refine ⟨a, ha_mk, ha_inj, fun n ↦ ?_⟩
  simp only [a, CStarLpProduct.ofFun_apply]
  exact ⟨(ha_spec n).2.1, (ha_spec n).2.2.1, (ha_spec n).2.2.2.1⟩

/-- **Scalar-plus-compact lifting for the relative commutant of `B(H)`**: on an
infinite-dimensional complex Hilbert space `H`, for any ultrafilter `U` on `ℕ`, every element
`q ∈ ultrapowerCommutant U (H →L[ℂ] H)` decomposes as a scalar plus the ultrapower class of a
norm-bounded sequence of compact operators. -/
theorem ultrapowerCommutant_boundedLinearMap_subset_scalar_add_compact
    (hH : ¬ FiniteDimensional ℂ H) (U : Ultrafilter ℕ)
    {q : CStarUltrapower U (H →L[ℂ] H)} (hq : q ∈ ultrapowerCommutant U (H →L[ℂ] H)) :
    ∃ (c : ℂ) (k : CStarLpProduct (fun _ : ℕ ↦ (H →L[ℂ] H))),
      (∀ n : ℕ, IsCompactOperator (k n)) ∧
        q = algebraMap ℂ _ c + CStarUltraproduct.mk U k := by
  classical
  have hπ_surj : Function.Surjective (ContinuousLinearMap.calkinStarAlgHom H) := fun z ↦ by
    obtain ⟨T, rfl⟩ := ContinuousLinearMap.calkinMk_surjective z
    exact ⟨T, ContinuousLinearMap.calkinStarAlgHom_apply T⟩
  have hmap_mem := mapStarAlgHom_mem_ultrapowerCommutant hπ_surj hq
  rw [calkinRelativeCommutant_eq_bot hH U, Algebra.mem_bot] at hmap_mem
  obtain ⟨c, hc⟩ := hmap_mem
  obtain ⟨x, hx⟩ := CStarUltraproduct.mk_surjective U (q - algebraMap ℂ _ c)
  have hess_lim : Tendsto (fun n : ℕ ↦ (x n).essentialNorm) (U : Filter ℕ) (𝓝 0) := by
    have hmk := CStarUltraproduct.mapStarAlgHom_mk (ω := U)
      (fun _ : ℕ ↦ ContinuousLinearMap.calkinStarAlgHom H) x
    have h0 : CStarUltraproduct.mk U
        (CStarLpProduct.mapStarAlgHom (fun _ : ℕ ↦ ContinuousLinearMap.calkinStarAlgHom H) x) =
        0 := by
      refine hmk.symm.trans ?_; rw [hx, map_sub, AlgHomClass.commutes, ← hc, sub_self]
    rw [CStarUltraproduct.mk_eq_zero_iff, ultralimitNorm_eq_iff_tendsto] at h0
    refine h0.congr fun n ↦ ?_
    have hmap := CStarLpProduct.mapStarAlgHom_apply
      (fun _ : ℕ ↦ ContinuousLinearMap.calkinStarAlgHom H) x n
    rw [hmap]
    exact (congrArg norm (ContinuousLinearMap.calkinStarAlgHom_apply _)).trans
      (ContinuousLinearMap.norm_calkinMk _)
  have hk_ex : ∀ n : ℕ, ∃ K : H →L[ℂ] H,
      IsCompactOperator (K : H → H) ∧ ‖x n - K‖ ≤ 2 * (x n).essentialNorm ∧ ‖K‖ ≤ 3 * ‖x‖ := by
    intro n; have hxn_le : ‖x n‖ ≤ ‖x‖ := CStarLpProduct.norm_apply_le x n
    have hess_le : (x n).essentialNorm ≤ ‖x‖ :=
      (ContinuousLinearMap.essentialNorm_le_opNorm (x n)).trans hxn_le
    by_cases h0 : (x n).essentialNorm = 0
    · refine ⟨x n, ?_, by simp [h0], by linarith [norm_nonneg x]⟩
      rwa [← ContinuousLinearMap.calkinMk_eq_zero_iff, ← norm_eq_zero,
        ContinuousLinearMap.norm_calkinMk]
    · have hpos := lt_of_le_of_ne (ContinuousLinearMap.essentialNorm_nonneg (x n)) (Ne.symm h0)
      obtain ⟨K, hK, hlt⟩ := ContinuousLinearMap.essentialNorm_lt_iff.mp
        (by linarith : (x n).essentialNorm < 2 * (x n).essentialNorm)
      have htri : ‖K‖ ≤ ‖x n - K‖ + ‖x n‖ := by
        conv_lhs => rw [show K = x n - (x n - K) by rw [sub_sub_cancel]]
        exact (norm_sub_le (x n) (x n - K)).trans_eq (add_comm _ _)
      exact ⟨K, hK, hlt.le, by linarith⟩
  choose k₀ hk₀_cpt hk₀_err hk₀_bdd using hk_ex
  let k : CStarLpProduct (fun _ : ℕ ↦ (H →L[ℂ] H)) :=
    CStarLpProduct.ofFun k₀ ⟨3 * ‖x‖, hk₀_bdd⟩
  have hxk : CStarUltraproduct.mk U x = CStarUltraproduct.mk U k := by
    rw [CStarUltraproduct.mk_eq_iff, ultralimitNorm_eq_iff_tendsto]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hess_lim)
    rw [CStarLpProduct.sub_apply, CStarLpProduct.ofFun_apply]; exact hk₀_err n
  exact ⟨c, k, fun n ↦ by simpa only [k, CStarLpProduct.ofFun_apply] using hk₀_cpt n,
    by rw [← hxk, hx, add_sub_cancel]⟩

/-- **Injective finite-rank self-adjoint lifting for a nontrivial relative commutant of `B(H)`**:
on an infinite-dimensional complex Hilbert space `H`, for any free ultrafilter `U` on `ℕ`, if
`ultrapowerCommutant U (H →L[ℂ] H) ≠ ⊥`, then there exists an injective bounded sequence
`a : CStarLpProduct (fun _ : ℕ ↦ (H →L[ℂ] H))` representing a non-scalar norm-one element of the
relative commutant such that each `a n` has operator norm `1`, is self-adjoint, and has
finite-dimensional range. -/
theorem exists_compact_selfAdjoint_lift_of_mem_ultrapowerCommutant
    (hH : ¬ FiniteDimensional ℂ H) {U : Ultrafilter ℕ} (hU : U.IsFree)
    (hcomm : ultrapowerCommutant U (H →L[ℂ] H) ≠ ⊥) :
    ∃ a : CStarLpProduct (fun _ : ℕ ↦ (H →L[ℂ] H)),
      CStarUltraproduct.mk U a ∈ ultrapowerCommutant U (H →L[ℂ] H) ∧
      CStarUltraproduct.mk U a ∉ (⊥ : Subalgebra ℂ (CStarUltrapower U (H →L[ℂ] H))) ∧
      ‖CStarUltraproduct.mk U a‖ = 1 ∧
      Function.Injective a ∧
      ∀ n : ℕ, ‖a n‖ = 1 ∧ IsSelfAdjoint (a n) ∧ (a n : H →ₗ[ℂ] H).HasFiniteRange := by
  classical
  have hex_sa : ∃ q ∈ ultrapowerCommutant U (H →L[ℂ] H),
      IsSelfAdjoint q ∧ q ∉ (⊥ : Subalgebra ℂ (CStarUltrapower U (H →L[ℂ] H))) := by
    by_contra hall; push Not at hall; exact hcomm (ultrapowerCommutant_eq_bot_of_selfAdjoint U hall)
  obtain ⟨q, hq_comm, hq_sa, hq_not_bot⟩ := hex_sa
  obtain ⟨c, k, hk_cpt, hq_eq⟩ :=
    ultrapowerCommutant_boundedLinearMap_subset_scalar_add_compact hH U hq_comm
  let kSa : CStarLpProduct (fun _ : ℕ ↦ (H →L[ℂ] H)) := ((2 : ℂ)⁻¹) • (k + star k)
  have hkSa_sa : ∀ n : ℕ, IsSelfAdjoint (kSa n) := fun n ↦ by
    change star ((((2 : ℂ)⁻¹) • (k + star k)) n) = (((2 : ℂ)⁻¹) • (k + star k)) n
    rw [CStarLpProduct.smul_apply, CStarLpProduct.add_apply, CStarLpProduct.star_apply,
      star_smul, star_add, star_star, add_comm, show star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ by simp]
  have hkSa_cpt : ∀ n : ℕ, IsCompactOperator (kSa n : H → H) := fun n ↦ by
    rw [← ContinuousLinearMap.calkinMk_eq_zero_iff]
    change ContinuousLinearMap.calkinMk ℂ H ((((2 : ℂ)⁻¹) • (k + star k)) n) = 0
    rw [CStarLpProduct.smul_apply, CStarLpProduct.add_apply, CStarLpProduct.star_apply,
      Algebra.smul_def, map_mul, map_add, ← ContinuousLinearMap.star_calkinMk,
      ContinuousLinearMap.calkinMk_eq_zero_iff.mpr (hk_cpt n), star_zero, add_zero, mul_zero]
  let c₀ : ℂ := (2 : ℂ)⁻¹ * (c + star c)
  have hk_mk : CStarUltraproduct.mk U k = q - algebraMap ℂ _ c := by
    rw [hq_eq, add_sub_cancel_left]
  have hkSa_mk : CStarUltraproduct.mk U kSa = q - algebraMap ℂ _ c₀ := by
    change CStarUltraproduct.mk U (((2 : ℂ)⁻¹) • (k + star k)) = _
    rw [CStarUltraproduct.mk_smul, CStarUltraproduct.mk_add, CStarUltraproduct.mk_star, hk_mk,
      star_sub, hq_sa.star_eq, star_algebraMap_ultrapower, Algebra.smul_def,
      show (q - algebraMap ℂ (CStarUltrapower U (H →L[ℂ] H)) c) +
          (q - algebraMap ℂ (CStarUltrapower U (H →L[ℂ] H)) (star c)) =
        algebraMap ℂ _ 2 * q - algebraMap ℂ _ (c + star c) by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one, map_add, add_mul, one_mul]; abel,
      mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), map_one,
      one_mul, ← map_mul]
  let q' : CStarUltrapower U (H →L[ℂ] H) := CStarUltraproduct.mk U kSa
  have hq'_comm : q' ∈ ultrapowerCommutant U (H →L[ℂ] H) := by
    rw [show q' = q - algebraMap ℂ _ c₀ from hkSa_mk]
    exact Subalgebra.sub_mem _ hq_comm (Subalgebra.algebraMap_mem _ c₀)
  have hq'_pos : 0 < ‖q'‖ := norm_pos_iff.mpr fun h0 ↦
    hq_not_bot ((sub_eq_zero.mp (hkSa_mk.symm.trans h0)) ▸ Subalgebra.algebraMap_mem _ c₀)
  let k₁ : CStarLpProduct (fun _ : ℕ ↦ (H →L[ℂ] H)) := ((‖q'‖⁻¹ : ℝ) : ℂ) • kSa
  let q₁ : CStarUltrapower U (H →L[ℂ] H) := CStarUltraproduct.mk U k₁
  have hq₁_comm : q₁ ∈ ultrapowerCommutant U (H →L[ℂ] H) := by
    rw [show q₁ = algebraMap ℂ _ ((‖q'‖⁻¹ : ℝ) : ℂ) * q' by
      change CStarUltraproduct.mk U (((‖q'‖⁻¹ : ℝ) : ℂ) • kSa) = _
      rw [CStarUltraproduct.mk_smul, Algebra.smul_def]]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hq'_comm
  have hq₁_norm : ‖q₁‖ = 1 := by
    have h0 : Tendsto (fun n : ℕ ↦ ‖kSa n‖) (U : Filter ℕ) (𝓝 ‖q'‖) := by
      change Tendsto _ _ (𝓝 ‖CStarUltraproduct.mk U kSa‖); rw [CStarUltraproduct.norm_mk]
      exact tendsto_norm_ultralimitNorm U kSa
    have hlim : Tendsto (fun n : ℕ ↦ ‖k₁ n‖) (U : Filter ℕ) (𝓝 1) := by
      rw [← inv_mul_cancel₀ hq'_pos.ne']
      exact ((tendsto_const_nhds (x := ‖q'‖⁻¹)).mul h0).congr fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [← Real.norm_of_nonneg (inv_nonneg.mpr hq'_pos.le), ← Complex.norm_real,
          ← norm_smul, ← CStarLpProduct.smul_apply]
    change ‖CStarUltraproduct.mk U k₁‖ = 1
    rw [CStarUltraproduct.norm_mk, ultralimitNorm_eq_iff_tendsto]; exact hlim
  have hr_ex : ∀ n : ℕ, ∃ R : H →L[ℂ] H, IsSelfAdjoint R ∧ (R : H →ₗ[ℂ] H).HasFiniteRange ∧
      ‖R‖ ≤ ‖k₁‖ ∧ ‖k₁ n - R‖ ≤ 1 / (n + 1 : ℝ) := fun n ↦ by
    have hk₁_cpt : IsCompactOperator (k₁ n : H → H) := by
      rw [← ContinuousLinearMap.calkinMk_eq_zero_iff]
      change ContinuousLinearMap.calkinMk ℂ H ((((‖q'‖⁻¹ : ℝ) : ℂ) • kSa) n) = 0
      rw [CStarLpProduct.smul_apply, Algebra.smul_def, map_mul,
        ContinuousLinearMap.calkinMk_eq_zero_iff.mpr (hkSa_cpt n), mul_zero]
    have hk₁_sa : IsSelfAdjoint (k₁ n) := by
      change star ((((‖q'‖⁻¹ : ℝ) : ℂ) • kSa) n) = (((‖q'‖⁻¹ : ℝ) : ℂ) • kSa) n
      rw [CStarLpProduct.smul_apply, star_smul, (hkSa_sa n).star_eq, Complex.star_def,
        Complex.conj_ofReal]
    obtain ⟨R, hR_sa, hR_fr, hR_le, hR_err⟩ :=
      isSelfAdjoint_finiteRank_approx hk₁_cpt hk₁_sa (by positivity : 0 < 1 / (n + 1 : ℝ))
    exact ⟨R, hR_sa, hR_fr, hR_le.trans (CStarLpProduct.norm_apply_le k₁ n), hR_err⟩
  choose r₀ hr₀_sa hr₀_fr hr₀_bdd hr₀_err using hr_ex
  let rLp : CStarLpProduct (fun _ : ℕ ↦ (H →L[ℂ] H)) := CStarLpProduct.ofFun r₀ ⟨‖k₁‖, hr₀_bdd⟩
  have hr_mk : CStarUltraproduct.mk U rLp = q₁ := by
    symm; rw [CStarUltraproduct.mk_eq_iff, ultralimitNorm_eq_iff_tendsto]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU.le_atTop)
    rw [CStarLpProduct.sub_apply, CStarLpProduct.ofFun_apply]; exact hr₀_err n
  obtain ⟨a, ha_eq_r, ha_inj, ha_props⟩ := normalize_and_perturb_lp hH hU rLp
    (by rw [hr_mk, hq₁_norm])
    (fun n ↦ by simpa only [rLp, CStarLpProduct.ofFun_apply] using hr₀_sa n)
    (fun n ↦ by simpa only [rLp, CStarLpProduct.ofFun_apply] using hr₀_fr n)
  have ha_mk : CStarUltraproduct.mk U a = q₁ := ha_eq_r.trans hr_mk
  have hq₁_not_bot : q₁ ∉ (⊥ : Subalgebra ℂ (CStarUltrapower U (H →L[ℂ] H))) := by
    rw [Algebra.mem_bot]; rintro ⟨d, hd⟩
    have hmap_a : CStarUltraproduct.mapStarAlgHom U
        (fun _ : ℕ ↦ ContinuousLinearMap.calkinStarAlgHom H) q₁ = 0 := by
      rw [← ha_mk]
      refine (CStarUltraproduct.mapStarAlgHom_mk
        (fun _ : ℕ ↦ ContinuousLinearMap.calkinStarAlgHom H) a).trans ?_
      rw [CStarUltraproduct.mk_eq_zero_iff, ultralimitNorm_eq_iff_tendsto]
      have hzero : ∀ n : ℕ,
          ‖(CStarLpProduct.mapStarAlgHom
            (fun _ : ℕ ↦ ContinuousLinearMap.calkinStarAlgHom H) a) n‖ = 0 := fun n ↦ by
        have hmap := CStarLpProduct.mapStarAlgHom_apply
          (fun _ : ℕ ↦ ContinuousLinearMap.calkinStarAlgHom H) a n
        rw [hmap]
        exact (congrArg norm (ContinuousLinearMap.calkinStarAlgHom_apply _)).trans
          (by rw [ContinuousLinearMap.calkinMk_eq_zero_iff.mpr
            (ha_props n).2.2.isCompactOperator, norm_zero])
      have hconst : (fun n : ℕ ↦ ‖(CStarLpProduct.mapStarAlgHom
          (fun _ : ℕ ↦ ContinuousLinearMap.calkinStarAlgHom H) a) n‖) = fun _ ↦ 0 :=
        funext hzero
      rw [hconst]
      exact tendsto_const_nhds
    have hd_alg0 : algebraMap ℂ
        (CStarUltrapower U (ContinuousLinearMap.CalkinAlgebra ℂ H)) d = 0 := by
      rw [← AlgHomClass.commutes (CStarUltraproduct.mapStarAlgHom U
        (fun _ : ℕ ↦ ContinuousLinearMap.calkinStarAlgHom H)), hd]
      exact hmap_a
    have hd_calkin_norm : ‖algebraMap ℂ (ContinuousLinearMap.CalkinAlgebra ℂ H) d‖ = ‖d‖ := by
      have hmk_d : algebraMap ℂ (ContinuousLinearMap.CalkinAlgebra ℂ H) d =
          ContinuousLinearMap.calkinMk ℂ H (d • (1 : H →L[ℂ] H)) := by
        rw [Algebra.smul_def, map_mul, map_one, AlgHomClass.commutes, mul_one]
      have h1e : ((1 : H →L[ℂ] H)).essentialNorm = 1 := ContinuousLinearMap.essentialNorm_id hH
      rw [hmk_d, ContinuousLinearMap.norm_calkinMk, ContinuousLinearMap.essentialNorm_smul,
        h1e, mul_one]
    have hd_norm : ‖d‖ = 0 := by
      have h0 := congrArg norm hd_alg0
      rw [← AlgHomClass.commutes
        (CStarUltrapower.diagStarAlgHom U (ContinuousLinearMap.CalkinAlgebra ℂ H)),
        CStarUltrapower.norm_diagStarAlgHom, norm_zero] at h0
      exact hd_calkin_norm.symm.trans h0
    rw [← hd, norm_eq_zero.mp hd_norm, map_zero, norm_zero] at hq₁_norm; norm_num at hq₁_norm
  exact ⟨a, by rwa [ha_mk], by rwa [ha_mk], by rwa [ha_mk], ha_inj, ha_props⟩

end CalkinRelativeCommutant

end CStarAlgebra
