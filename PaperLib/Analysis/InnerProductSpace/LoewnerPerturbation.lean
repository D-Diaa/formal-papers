module

public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Unconditional Operator Series and Self-Adjoint Loewner Casazza--Christensen Perturbation

Unconditional summability of families in Hilbert spaces from uniformly bounded finite partial sums,
complex-polarized operator series via Banach--Steinhaus uniform bounds, self-adjoint Loewner order
and invertibility bounds under Casazza--Christensen norm perturbations, and two-dimensional
sharpness and non-self-adjoint counterexamples.

## Main declarations

* `InnerProductSpace.summable_of_norm_finset_sum_le`: uniform boundedness of finite partial sums in
  a Hilbert space implies unconditional summability over an arbitrary index type.
* `InnerProductSpace.norm_tsum_le_of_norm_finset_sum_le`: norm bound on the unconditional sum of a
  family with uniformly bounded finite partial sums.
* `ContinuousLinearMap.ofFinsetSumBound`, `ContinuousLinearMap.ofFinsetSumBound_def`,
  `ContinuousLinearMap.ofFinsetSumBound_apply`, `ContinuousLinearMap.hasSum_ofFinsetSumBound`,
  `ContinuousLinearMap.opNorm_ofFinsetSumBound_le`: bundled continuous linear operator defined by
  pointwise unconditional summation under a uniform linear finite-partial-sum bound.
* `InnerProductSpace.summable_inner_adjoint_apply_of_summable_inner`,
  `InnerProductSpace.summable_adjoint_apply_of_summable_inner`,
  `InnerProductSpace.exists_finset_sum_adjoint_norm_le_of_summable_inner`: complex polarization and
  iterated Banach--Steinhaus bounds for operator series `∑ᵢ Ψᵢ* Φᵢ`.
* `ContinuousLinearMap.isSelfAdjoint_iff_forall_im_inner_self_eq_zero`,
  `ContinuousLinearMap.isPositive_iff_forall_im_eq_zero_and_re_nonneg`: quadratic-form
  characterizations of self-adjoint and positive bounded operators on complex Hilbert spaces.
* `ContinuousLinearMap.IsPositive.norm_apply_sq_le_opNorm_mul_re_inner`,
  `ContinuousLinearMap.isUnit_of_isSelfAdjoint_of_norm_le`: elementary norm-square quadratic-form
  inequality for positive operators and invertibility criterion for bounded-below self-adjoint
  operators.
* `ContinuousLinearMap.isUnit_of_norm_sub_le`, `ContinuousLinearMap.isPositive_of_norm_sub_le`,
  `ContinuousLinearMap.smul_le_of_norm_sub_le`, `ContinuousLinearMap.le_smul_of_norm_sub_le`,
  `ContinuousLinearMap.loewner_bounds_of_norm_sub_le`: self-adjoint Casazza--Christensen Loewner
  perturbation theorem preserving positivity and invertibility with two-sided Loewner bounds
  `((1 - α) / (1 + β)) • S ≤ M ≤ ((1 + α) / (1 - β)) • S`.
* `ContinuousLinearMap.loewner_bounds_sharp_diagonal_finTwo`,
  `ContinuousLinearMap.not_isSelfAdjoint_complex_perturbation_finTwo`: diagonal sharpness of both
  Loewner constants on `EuclideanSpace 𝕜 (Fin 2)` and necessity of self-adjointness on
  `EuclideanSpace ℂ (Fin 2)`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### Unconditional Hilbert Series from Uniformly Bounded Finite Partial Sums -/

namespace InnerProductSpace

section ParallelogramAverage

variable {𝕜 H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

include 𝕜 in
private lemma sum_bool_norm_signed_sum_sq :
    ∀ (N : ℕ) (v : Fin N → H),
      ∑ σ : Fin N → Bool, ‖∑ k : Fin N, (if σ k then v k else -v k)‖ ^ 2 =
        (2 : ℝ) ^ N * ∑ k : Fin N, ‖v k‖ ^ 2
  | 0, _ => by simp
  | N + 1, v => by
      let e : (Bool × (Fin N → Bool)) ≃ (Fin (N + 1) → Bool) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun σ ↦ (σ 0, Fin.tail σ)
          left_inv := fun ⟨b, τ⟩ ↦ by simp
          right_inv := fun σ ↦ Fin.cons_self_tail σ }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
      have hpair (τ : Fin N → Bool) :
          ∑ b : Bool,
              ‖∑ k : Fin (N + 1), (if e (b, τ) k then v k else -v k)‖ ^ 2 =
            2 * (‖∑ k : Fin N, (if τ k then v k.succ else -v k.succ)‖ ^ 2 + ‖v 0‖ ^ 2) := by
        rw [Fintype.sum_bool]
        simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          ↓reduceIte, Bool.false_eq_true]
        set s := ∑ k : Fin N, (if τ k then v k.succ else -v k.succ)
        rw [add_comm (v 0) s, add_comm (-v 0) s, ← sub_eq_add_neg s (v 0)]
        exact parallelogram_law_with_norm 𝕜 s (v 0)
      simp_rw [hpair]
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        sum_bool_norm_signed_sum_sq N (fun k ↦ v k.succ), Fin.sum_univ_succ]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul]
      push_cast
      ring

end ParallelogramAverage

section UnconditionalSummability

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

include 𝕜 in
/-- If all finite partial sums of a family `u : ι → H` in a Hilbert space are uniformly bounded in
norm by `C`, then `u` is unconditionally summable. -/
theorem summable_of_norm_finset_sum_le {u : ι → H} {C : ℝ}
    (hC : ∀ J : Finset ι, ‖∑ i ∈ J, u i‖ ≤ C) : Summable u := by
  by_contra hns
  rw [summable_iff_vanishing_norm] at hns
  push Not at hns
  obtain ⟨ε, hε, hex⟩ := hns
  classical
  have hC0 : 0 ≤ C := by simpa using hC ∅
  let step (S : Finset ι) : Finset ι := (hex S).choose
  have hstep_disj (S : Finset ι) : Disjoint (step S) S := (hex S).choose_spec.1
  have hstep_norm (S : Finset ι) : ε ≤ ‖∑ i ∈ step S, u i‖ := (hex S).choose_spec.2
  let U : ℕ → Finset ι := fun n ↦ Nat.rec ∅ (fun _ S ↦ S ∪ step S) n
  let F : ℕ → Finset ι := fun n ↦ step (U n)
  have hU_succ (n : ℕ) : U (n + 1) = U n ∪ F n := rfl
  have hF_sub : ∀ {n m : ℕ}, n < m → F n ⊆ U m := by
    intro n m hnm
    induction m with
    | zero => exact absurd hnm (Nat.not_lt_zero _)
    | succ m ih =>
      rw [hU_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hnm with hlt | rfl
      · exact (ih hlt).trans Finset.subset_union_left
      · exact Finset.subset_union_right
  have hF_disj : ∀ ⦃m n : ℕ⦄, m ≠ n → Disjoint (F m) (F n) := by
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact ((hstep_disj (U n)).mono_right (hF_sub hlt)).symm
    · exact absurd rfl hmn
    · exact (hstep_disj (U m)).mono_right (hF_sub hgt)
  let w (n : ℕ) : H := ∑ i ∈ F n, u i
  have hw_bound (N : ℕ) (σ : Fin N → Bool) :
      ‖∑ k : Fin N, (if σ k then w k else -w k)‖ ≤ 2 * C := by
    let Spos : Finset (Fin N) := Finset.univ.filter fun k ↦ σ k = true
    let Sneg : Finset (Fin N) := Finset.univ.filter fun k ↦ σ k = false
    have hsplit :
        (∑ k : Fin N, (if σ k then w k else -w k)) =
          (∑ k ∈ Spos, w k) - ∑ k ∈ Sneg, w k := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases σ k <;> simp
    have hpos_eq : (∑ k ∈ Spos, w k) = ∑ i ∈ Spos.biUnion (fun k : Fin N ↦ F k), u i := by
      symm
      exact Finset.sum_biUnion fun a _ b _ hab ↦ hF_disj (Fin.val_ne_of_ne hab)
    have hneg_eq : (∑ k ∈ Sneg, w k) = ∑ i ∈ Sneg.biUnion (fun k : Fin N ↦ F k), u i := by
      symm
      exact Finset.sum_biUnion fun a _ b _ hab ↦ hF_disj (Fin.val_ne_of_ne hab)
    rw [hsplit, hpos_eq, hneg_eq]
    calc
      ‖(∑ i ∈ Spos.biUnion (fun k : Fin N ↦ F k), u i) -
          ∑ i ∈ Sneg.biUnion (fun k : Fin N ↦ F k), u i‖
        ≤ ‖∑ i ∈ Spos.biUnion (fun k : Fin N ↦ F k), u i‖ +
            ‖∑ i ∈ Sneg.biUnion (fun k : Fin N ↦ F k), u i‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hC _) (hC _)
      _ = 2 * C := by ring
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * C ^ 2 / ε ^ 2)
  have hlow : (N : ℝ) * ε ^ 2 ≤ ∑ k : Fin N, ‖w k‖ ^ 2 := by
    calc
      (N : ℝ) * ε ^ 2 = ∑ _k : Fin N, ε ^ 2 := by simp
      _ ≤ ∑ k : Fin N, ‖w k‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ sq_le_sq' (by linarith [norm_nonneg (w k)]) (hstep_norm (U k))
  have hhigh : ∑ k : Fin N, ‖w k‖ ^ 2 ≤ 4 * C ^ 2 := by
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hsum_sq :
        (2 : ℝ) ^ N * ∑ k : Fin N, ‖w k‖ ^ 2 ≤ (2 : ℝ) ^ N * (4 * C ^ 2) := by
      rw [← sum_bool_norm_signed_sum_sq (𝕜 := 𝕜) N fun k ↦ w k]
      calc
        ∑ σ : Fin N → Bool, ‖∑ k : Fin N, (if σ k then w k else -w k)‖ ^ 2
          ≤ ∑ _σ : Fin N → Bool, (2 * C) ^ 2 :=
            Finset.sum_le_sum fun σ _ ↦
              sq_le_sq' (by linarith [norm_nonneg (∑ k : Fin N, (if σ k then w k else -w k))])
                (hw_bound N σ)
        _ = (2 : ℝ) ^ N * (4 * C ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_bool]
            ring
    exact le_of_mul_le_mul_left hsum_sq h2N
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  linarith [(div_lt_iff₀ hε2).mp hN]

include 𝕜 in
/-- If all finite partial sums of `u : ι → H` in a Hilbert space satisfy `‖∑ i ∈ J, u i‖ ≤ C` with
`0 ≤ C`, then the unconditional sum satisfies `‖∑' i, u i‖ ≤ C`. -/
theorem norm_tsum_le_of_norm_finset_sum_le {u : ι → H} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ J : Finset ι, ‖∑ i ∈ J, u i‖ ≤ C) : ‖∑' i, u i‖ ≤ C := by
  let C₀ : ℝ≥0 := ⟨C, hC0⟩
  have hnn : ‖∑' i, u i‖₊ ≤ C₀ :=
    le_of_tendsto (summable_of_norm_finset_sum_le (𝕜 := 𝕜) hC).hasSum.nnNorm
      (Eventually.of_forall fun J ↦ show ‖∑ i ∈ J, u i‖₊ ≤ C₀ from hC J)
  exact_mod_cast hnn

end UnconditionalSummability

end InnerProductSpace

namespace ContinuousLinearMap

section OfFinsetSumBound

variable {𝕜 E H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Continuous linear map `x ↦ ∑' i, T i x` into a Hilbert space constructed from a family
`T : ι → E →L[𝕜] H` whose finite partial sums satisfy `‖∑ i ∈ J, T i x‖ ≤ C * ‖x‖`. -/
noncomputable def ofFinsetSumBound (T : ι → E →L[𝕜] H) {C : ℝ} (hC0 : 0 ≤ C)
    (hbound : ∀ (J : Finset ι) (x : E), ‖∑ i ∈ J, T i x‖ ≤ C * ‖x‖) : E →L[𝕜] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' i, T i x
      map_add' := fun x y ↦ by
        have hx :=
          (InnerProductSpace.summable_of_norm_finset_sum_le (𝕜 := 𝕜) (fun J ↦ hbound J x)).hasSum
        have hy :=
          (InnerProductSpace.summable_of_norm_finset_sum_le (𝕜 := 𝕜) (fun J ↦ hbound J y)).hasSum
        simpa only [map_add] using (hx.add hy).tsum_eq
      map_smul' := fun c x ↦ by
        have hx :=
          (InnerProductSpace.summable_of_norm_finset_sum_le (𝕜 := 𝕜) (fun J ↦ hbound J x)).hasSum
        rw [RingHom.id_apply, ← (hx.const_smul c).tsum_eq]
        simp_rw [map_smul] }
    C fun x ↦ InnerProductSpace.norm_tsum_le_of_norm_finset_sum_le (𝕜 := 𝕜)
      (mul_nonneg hC0 (norm_nonneg x)) (fun J ↦ hbound J x)

/-- Pointwise evaluation of `ContinuousLinearMap.ofFinsetSumBound` as an unconditional `tsum`. -/
@[simp, grind =]
theorem ofFinsetSumBound_apply (T : ι → E →L[𝕜] H) {C : ℝ} (hC0 : 0 ≤ C)
    (hbound : ∀ (J : Finset ι) (x : E), ‖∑ i ∈ J, T i x‖ ≤ C * ‖x‖) (x : E) :
    ofFinsetSumBound T hC0 hbound x = ∑' i, T i x := by
  simp [ofFinsetSumBound]

/-- Function-level unfolding formula for `ContinuousLinearMap.ofFinsetSumBound`. -/
theorem ofFinsetSumBound_def (T : ι → E →L[𝕜] H) {C : ℝ} (hC0 : 0 ≤ C)
    (hbound : ∀ (J : Finset ι) (x : E), ‖∑ i ∈ J, T i x‖ ≤ C * ‖x‖) :
    ⇑(ofFinsetSumBound T hC0 hbound) = fun x ↦ ∑' i, T i x := by
  ext x
  exact ofFinsetSumBound_apply T hC0 hbound x

/-- Pointwise unconditional convergence `HasSum (fun i ↦ T i x) (ofFinsetSumBound T hC0 hbound x)`
for `ContinuousLinearMap.ofFinsetSumBound`. -/
theorem hasSum_ofFinsetSumBound (T : ι → E →L[𝕜] H) {C : ℝ} (hC0 : 0 ≤ C)
    (hbound : ∀ (J : Finset ι) (x : E), ‖∑ i ∈ J, T i x‖ ≤ C * ‖x‖) (x : E) :
    HasSum (fun i ↦ T i x) (ofFinsetSumBound T hC0 hbound x) := by
  rw [ofFinsetSumBound_apply]
  exact (InnerProductSpace.summable_of_norm_finset_sum_le (𝕜 := 𝕜) (fun J ↦ hbound J x)).hasSum

/-- The operator norm of `ContinuousLinearMap.ofFinsetSumBound T hC0 hbound` is at most `C`. -/
theorem opNorm_ofFinsetSumBound_le (T : ι → E →L[𝕜] H) {C : ℝ} (hC0 : 0 ≤ C)
    (hbound : ∀ (J : Finset ι) (x : E), ‖∑ i ∈ J, T i x‖ ≤ C * ‖x‖) :
    ‖ofFinsetSumBound T hC0 hbound‖ ≤ C := by
  rw [ofFinsetSumBound]
  exact LinearMap.mkContinuous_norm_le _ hC0 _

end OfFinsetSumBound

end ContinuousLinearMap

/-! ### Complex-Polarized Operator Series -/

namespace InnerProductSpace

section ComplexPolarizedSeries

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ i, CompleteSpace (K i)]

/-- Complex polarization turns diagonal summability `∀ x, Summable (fun i ↦ ⟪Φ i x, Ψ i x⟫_ℂ)`
into sesquilinear summability `Summable (fun i ↦ ⟪(Ψ i).adjoint (Φ i x), y⟫_ℂ)` for all `x, y`. -/
theorem summable_inner_adjoint_apply_of_summable_inner {Φ Ψ : ∀ i : ι, H →L[ℂ] K i}
    (hsum : ∀ x : H, Summable (fun i ↦ ⟪Φ i x, Ψ i x⟫_ℂ)) (x y : H) :
    Summable (fun i ↦ ⟪(Ψ i).adjoint (Φ i x), y⟫_ℂ) := by
  have hpol (i : ι) :
      ⟪(Ψ i).adjoint (Φ i x), y⟫_ℂ =
        (⟪Φ i (x + y), Ψ i (x + y)⟫_ℂ - ⟪Φ i (x - y), Ψ i (x - y)⟫_ℂ -
          Complex.I * ⟪Φ i (x + Complex.I • y), Ψ i (x + Complex.I • y)⟫_ℂ +
          Complex.I * ⟪Φ i (x - Complex.I • y), Ψ i (x - Complex.I • y)⟫_ℂ) / 4 := by
    have hp := inner_map_polarization' ((Ψ i).adjoint.comp (Φ i) : H →ₗ[ℂ] H) x y
    simpa only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      ContinuousLinearMap.adjoint_inner_left] using hp
  simp_rw [hpol]
  exact (((hsum (x + y)).sub (hsum (x - y))).sub
    ((hsum (x + Complex.I • y)).mul_left Complex.I) |>.add
    ((hsum (x - Complex.I • y)).mul_left Complex.I)).div_const 4

private lemma exists_finset_sum_adjoint_apply_norm_le {Φ Ψ : ∀ i : ι, H →L[ℂ] K i}
    (hsum : ∀ x : H, Summable (fun i ↦ ⟪Φ i x, Ψ i x⟫_ℂ)) (x : H) :
    ∃ M : ℝ, ∀ J : Finset ι, ‖∑ i ∈ J, (Ψ i).adjoint (Φ i x)‖ ≤ M := by
  let g (J : Finset ι) : H →L[ℂ] ℂ := innerSL ℂ (∑ i ∈ J, (Ψ i).adjoint (Φ i x))
  have hpw (y : H) : ∃ C : ℝ, ∀ J : Finset ι, ‖g J y‖ ≤ C := by
    have hsy : Summable (fun i ↦ ‖⟪(Ψ i).adjoint (Φ i x), y⟫_ℂ‖) :=
      (summable_inner_adjoint_apply_of_summable_inner hsum x y).norm
    refine ⟨∑' i, ‖⟪(Ψ i).adjoint (Φ i x), y⟫_ℂ‖, fun J ↦ ?_⟩
    calc
      ‖g J y‖ = ‖∑ i ∈ J, ⟪(Ψ i).adjoint (Φ i x), y⟫_ℂ‖ := by
        simp [g, innerSL_apply_apply]
      _ ≤ ∑ i ∈ J, ‖⟪(Ψ i).adjoint (Φ i x), y⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑' i, ‖⟪(Ψ i).adjoint (Φ i x), y⟫_ℂ‖ :=
        hsy.sum_le_tsum J fun _ _ ↦ norm_nonneg _
  obtain ⟨M, hM⟩ := banach_steinhaus (g := g) hpw
  refine ⟨M, fun J ↦ ?_⟩
  simpa only [g, innerSL_apply_norm] using hM J

/-- If `i ↦ ⟪Φ i x, Ψ i x⟫_ℂ` is unconditionally summable for every `x : H` on complex Hilbert
spaces, then `i ↦ (Ψ i).adjoint (Φ i x)` is unconditionally summable in `H` for every `x : H`. -/
theorem summable_adjoint_apply_of_summable_inner {Φ Ψ : ∀ i : ι, H →L[ℂ] K i}
    (hsum : ∀ x : H, Summable (fun i ↦ ⟪Φ i x, Ψ i x⟫_ℂ)) (x : H) :
    Summable (fun i ↦ (Ψ i).adjoint (Φ i x)) := by
  obtain ⟨M, hM⟩ := exists_finset_sum_adjoint_apply_norm_le hsum x
  exact summable_of_norm_finset_sum_le (𝕜 := ℂ) hM

/-- If `i ↦ ⟪Φ i x, Ψ i x⟫_ℂ` is unconditionally summable for every `x : H` on complex Hilbert
spaces, then there exists `C ≥ 0` bounding all finite partial sums
`‖∑ i ∈ J, (Ψ i).adjoint (Φ i x)‖ ≤ C * ‖x‖`. -/
theorem exists_finset_sum_adjoint_norm_le_of_summable_inner {Φ Ψ : ∀ i : ι, H →L[ℂ] K i}
    (hsum : ∀ x : H, Summable (fun i ↦ ⟪Φ i x, Ψ i x⟫_ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ι) (x : H), ‖∑ i ∈ J, (Ψ i).adjoint (Φ i x)‖ ≤ C * ‖x‖ := by
  let G (J : Finset ι) : H →L[ℂ] H := ∑ i ∈ J, (Ψ i).adjoint.comp (Φ i)
  have hpw (x : H) : ∃ M : ℝ, ∀ J : Finset ι, ‖G J x‖ ≤ M := by
    obtain ⟨M, hM⟩ := exists_finset_sum_adjoint_apply_norm_le hsum x
    refine ⟨M, fun J ↦ ?_⟩
    simpa only [G, sum_apply, ContinuousLinearMap.comp_apply] using hM J
  obtain ⟨C₀, hC₀⟩ := banach_steinhaus (g := G) hpw
  refine ⟨max C₀ 0, le_max_right _ _, fun J x ↦ ?_⟩
  have hGJ : ‖G J‖ ≤ max C₀ 0 := (hC₀ J).trans (le_max_left _ _)
  calc
    ‖∑ i ∈ J, (Ψ i).adjoint (Φ i x)‖ = ‖G J x‖ := by
      simp [G]
    _ ≤ ‖G J‖ * ‖x‖ := (G J).le_opNorm x
    _ ≤ max C₀ 0 * ‖x‖ := mul_le_mul_of_nonneg_right hGJ (norm_nonneg x)

end ComplexPolarizedSeries

end InnerProductSpace

namespace ContinuousLinearMap

section ComplexSelfAdjointQuadratic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded linear operator `S` on a complex Hilbert space is self-adjoint if and only if
`⟪S x, x⟫_ℂ` has zero imaginary part for every `x : H`. -/
theorem isSelfAdjoint_iff_forall_im_inner_self_eq_zero {S : H →L[ℂ] H} :
    IsSelfAdjoint S ↔ ∀ x : H, (⟪S x, x⟫_ℂ).im = 0 := by
  rw [S.isSelfAdjoint_iff_isSymmetric, LinearMap.isSymmetric_iff_inner_map_self_real]
  exact forall_congr' fun _ ↦ Complex.conj_eq_iff_im

end ComplexSelfAdjointQuadratic

section ComplexPositiveQuadratic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded linear operator `S` on a complex inner product space is positive if and only if
`⟪S x, x⟫_ℂ` has zero imaginary part and nonnegative real part for every `x : H`. -/
theorem isPositive_iff_forall_im_eq_zero_and_re_nonneg {S : H →L[ℂ] H} :
    S.IsPositive ↔ ∀ x : H, (⟪S x, x⟫_ℂ).im = 0 ∧ 0 ≤ (⟪S x, x⟫_ℂ).re := by
  rw [isPositive_def, LinearMap.isSymmetric_iff_inner_map_self_real, forall_and]
  refine and_congr (forall_congr' fun _ ↦ Complex.conj_eq_iff_im) (forall_congr' fun x ↦ ?_)
  rw [reApplyInnerSelf_apply, RCLike.re_to_complex]

end ComplexPositiveQuadratic

/-! ### Self-Adjoint Loewner Casazza--Christensen Perturbation -/

section PositiveNormSqBound

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every positive bounded operator `A` on an inner product space satisfies
`‖A x‖ ^ 2 ≤ ‖A‖ * RCLike.re ⟪A x, x⟫_𝕜` for all `x : H`. -/
theorem IsPositive.norm_apply_sq_le_opNorm_mul_re_inner {A : H →L[𝕜] H} (hA : A.IsPositive)
    (x : H) : ‖A x‖ ^ 2 ≤ ‖A‖ * RCLike.re ⟪A x, x⟫_𝕜 := by
  rcases eq_or_lt_of_le (norm_nonneg A) with h0 | hpos
  · have hA0 : A = 0 := norm_eq_zero.mp h0.symm
    simp [hA0]
  · let t : ℝ := ‖A‖⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hpos
    have hnonneg : 0 ≤ RCLike.re ⟪A (x - (t : 𝕜) • A x), x - (t : 𝕜) • A x⟫_𝕜 :=
      hA.re_inner_nonneg_left _
    have hsym : RCLike.re ⟪A (A x), x⟫_𝕜 = ‖A x‖ ^ 2 := by
      rw [hA.inner_left_eq_inner_right, inner_self_eq_norm_sq]
    have hexp :
        RCLike.re ⟪A (x - (t : 𝕜) • A x), x - (t : 𝕜) • A x⟫_𝕜 =
          RCLike.re ⟪A x, x⟫_𝕜 - 2 * t * ‖A x‖ ^ 2 +
            t ^ 2 * RCLike.re ⟪A (A x), A x⟫_𝕜 := by
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, hsym]
      ring
    have hcs : RCLike.re ⟪A (A x), A x⟫_𝕜 ≤ ‖A‖ * ‖A x‖ ^ 2 := by
      calc
        RCLike.re ⟪A (A x), A x⟫_𝕜 ≤ ‖⟪A (A x), A x⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖A (A x)‖ * ‖A x‖ := norm_inner_le_norm _ _
        _ ≤ (‖A‖ * ‖A x‖) * ‖A x‖ :=
          mul_le_mul_of_nonneg_right (A.le_opNorm (A x)) (norm_nonneg _)
        _ = ‖A‖ * ‖A x‖ ^ 2 := by ring
    have htA : t * ‖A‖ = 1 := inv_mul_cancel₀ hpos.ne'
    have hquad : t * ‖A x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜 := by
      have hmul : t ^ 2 * RCLike.re ⟪A (A x), A x⟫_𝕜 ≤ t * ‖A x‖ ^ 2 := by
        calc
          t ^ 2 * RCLike.re ⟪A (A x), A x⟫_𝕜 ≤ t ^ 2 * (‖A‖ * ‖A x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg t)
          _ = t * (t * ‖A‖) * ‖A x‖ ^ 2 := by ring
          _ = t * ‖A x‖ ^ 2 := by rw [htA, mul_one]
      linarith
    calc
      ‖A x‖ ^ 2 = ‖A‖ * (t * ‖A x‖ ^ 2) := by
        rw [← mul_assoc, mul_comm ‖A‖ t, htA, one_mul]
      _ ≤ ‖A‖ * RCLike.re ⟪A x, x⟫_𝕜 := mul_le_mul_of_nonneg_left hquad hpos.le

private lemma exists_pos_norm_le_of_isUnit {S : H →L[𝕜] H} (hS : IsUnit S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : H, δ * ‖x‖ ≤ ‖S x‖ := by
  obtain ⟨u, rfl⟩ := hS
  let K : ℝ := max ‖(↑u⁻¹ : H →L[𝕜] H)‖ 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K⁻¹, inv_pos.mpr hK, fun x ↦ ?_⟩
  rw [inv_mul_eq_div, div_le_iff₀ hK, mul_comm]
  have hx : (↑u⁻¹ : H →L[𝕜] H) ((↑u : H →L[𝕜] H) x) = x := by
    change ((↑u⁻¹ * ↑u : H →L[𝕜] H)) x = x
    simp
  calc
    ‖x‖ = ‖(↑u⁻¹ : H →L[𝕜] H) ((↑u : H →L[𝕜] H) x)‖ := by rw [hx]
    _ ≤ ‖(↑u⁻¹ : H →L[𝕜] H)‖ * ‖(↑u : H →L[𝕜] H) x‖ := (↑u⁻¹ : H →L[𝕜] H).le_opNorm _
    _ ≤ K * ‖(↑u : H →L[𝕜] H) x‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

private noncomputable def unitSphereRayleighInf (A : H →L[𝕜] H) : ℝ :=
  sInf ((fun x : H ↦ RCLike.re ⟪A x, x⟫_𝕜) '' {x : H | ‖x‖ = 1})

include 𝕜 in
private lemma unitSphere_nonempty [Nontrivial H] : ({x : H | ‖x‖ = 1} : Set H).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨((‖v‖⁻¹ : ℝ) : 𝕜) • v, ?_⟩
  rw [Set.mem_ofPred_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hnv),
    inv_mul_cancel₀ hnv.ne']

private lemma bddBelow_unitSphere_image (A : H →L[𝕜] H) :
    BddBelow ((fun x : H ↦ RCLike.re ⟪A x, x⟫_𝕜) '' {x : H | ‖x‖ = 1}) := by
  refine ⟨-‖A‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Set.mem_ofPred_eq] at hx
  have habs : |RCLike.re ⟪A x, x⟫_𝕜| ≤ ‖A‖ := by
    calc
      |RCLike.re ⟪A x, x⟫_𝕜| ≤ ‖⟪A x, x⟫_𝕜‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖A x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg x)
      _ = ‖A‖ := by rw [hx, mul_one, mul_one]
  exact neg_le_of_abs_le habs

private lemma unitSphereRayleighInf_pos_of_isPositive_of_norm_le [Nontrivial H]
    {A : H →L[𝕜] H} (hA : A.IsPositive) {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ x : H, δ * ‖x‖ ≤ ‖A x‖) : 0 < unitSphereRayleighInf A := by
  obtain ⟨u₀, hu₀⟩ := unitSphere_nonempty (𝕜 := 𝕜) (H := H)
  rw [Set.mem_ofPred_eq] at hu₀
  have hnormA : 0 < ‖A‖ := by
    calc
      0 < δ := hδ
      _ = δ * ‖u₀‖ := by rw [hu₀, mul_one]
      _ ≤ ‖A u₀‖ := hbound u₀
      _ ≤ ‖A‖ * ‖u₀‖ := A.le_opNorm u₀
      _ = ‖A‖ := by rw [hu₀, mul_one]
  have hpos_c : 0 < δ ^ 2 / ‖A‖ := div_pos (sq_pos_of_pos hδ) hnormA
  refine lt_of_lt_of_le hpos_c (le_csInf ((unitSphere_nonempty (𝕜 := 𝕜) (H := H)).image _) ?_)
  rintro _ ⟨u, hu, rfl⟩
  rw [Set.mem_ofPred_eq] at hu
  rw [div_le_iff₀ hnormA, mul_comm]
  calc
    δ ^ 2 = (δ * ‖u‖) ^ 2 := by rw [hu, mul_one]
    _ ≤ ‖A u‖ ^ 2 := (sq_le_sq₀ (mul_nonneg hδ.le (norm_nonneg u)) (norm_nonneg _)).mpr (hbound u)
    _ ≤ ‖A‖ * RCLike.re ⟪A u, u⟫_𝕜 := hA.norm_apply_sq_le_opNorm_mul_re_inner u

private lemma continuous_unitSphereRayleighInf [Nontrivial H] :
    Continuous (unitSphereRayleighInf (𝕜 := 𝕜) (H := H)) := by
  have hsub (A B : H →L[𝕜] H) : unitSphereRayleighInf A ≤ unitSphereRayleighInf B + ‖A - B‖ := by
    have hle : unitSphereRayleighInf A - ‖A - B‖ ≤ unitSphereRayleighInf B := by
      refine le_csInf ((unitSphere_nonempty (𝕜 := 𝕜) (H := H)).image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hAu : unitSphereRayleighInf A ≤ RCLike.re ⟪A u, u⟫_𝕜 :=
        csInf_le (bddBelow_unitSphere_image A) ⟨u, hu, rfl⟩
      rw [Set.mem_ofPred_eq] at hu
      have hdiff : RCLike.re ⟪A u, u⟫_𝕜 - RCLike.re ⟪B u, u⟫_𝕜 ≤ ‖A - B‖ := by
        calc
          RCLike.re ⟪A u, u⟫_𝕜 - RCLike.re ⟪B u, u⟫_𝕜
            = RCLike.re ⟪(A - B) u, u⟫_𝕜 := by rw [sub_apply, inner_sub_left, map_sub]
          _ ≤ ‖⟪(A - B) u, u⟫_𝕜‖ := RCLike.re_le_norm _
          _ ≤ ‖(A - B) u‖ * ‖u‖ := norm_inner_le_norm _ _
          _ ≤ (‖A - B‖ * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right ((A - B).le_opNorm u) (norm_nonneg u)
          _ = ‖A - B‖ := by rw [hu, mul_one, mul_one]
      linarith
    linarith
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun A B ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  exact ⟨by linarith [hsub B A, norm_sub_rev A B], by linarith [hsub A B]⟩

private lemma lower_norm_bound_of_norm_sub_le {S M : H →L[𝕜] H} {α β : ℝ}
    (hβ0 : 0 ≤ β) (hpert : ∀ x : H, ‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) (x : H) :
    ((1 - α) / (1 + β)) * ‖S x‖ ≤ ‖M x‖ := by
  have h1β : 0 < 1 + β := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h1β]
  have htri : ‖S x‖ ≤ ‖M x‖ + ‖(S - M) x‖ := by
    calc
      ‖S x‖ = ‖M x + (S - M) x‖ := by simp
      _ ≤ ‖M x‖ + ‖(S - M) x‖ := norm_add_le _ _
  linarith [hpert x]

private lemma upper_norm_bound_of_norm_sub_le {S M : H →L[𝕜] H} {α β : ℝ} (hβ1 : β < 1)
    (hpert : ∀ x : H, ‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) (x : H) :
    ‖M x‖ ≤ ((1 + α) / (1 - β)) * ‖S x‖ := by
  have h1β : 0 < 1 - β := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1β]
  have htri : ‖M x‖ ≤ ‖S x‖ + ‖(S - M) x‖ := by
    calc
      ‖M x‖ = ‖S x - (S - M) x‖ := by simp
      _ ≤ ‖S x‖ + ‖(S - M) x‖ := norm_sub_le _ _
  linarith [hpert x]

end PositiveNormSqBound

section LoewnerPerturbation

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- A self-adjoint bounded operator on a Hilbert space that is bounded below by `δ * ‖x‖` with
`0 < δ` is invertible (`IsUnit`). -/
theorem isUnit_of_isSelfAdjoint_of_norm_le {A : H →L[𝕜] H} (hA : IsSelfAdjoint A)
    {δ : ℝ} (hδ : 0 < δ) (hbound : ∀ x : H, δ * ‖x‖ ≤ ‖A x‖) : IsUnit A := by
  have hanti : AntilipschitzWith ⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩ A :=
    A.antilipschitz_of_bound fun x ↦ by
      change ‖x‖ ≤ δ⁻¹ * ‖A x‖
      rw [inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]
      exact hbound x
  rw [isUnit_iff_bijective, bijective_iff_dense_range_and_antilipschitz]
  refine ⟨?_, ⟨_, hanti⟩⟩
  rw [Submodule.topologicalClosure_eq_top_iff, A.orthogonal_range, hA.adjoint_eq,
    LinearMap.ker_eq_bot]
  exact hanti.injective

private lemma isPositive_of_isSelfAdjoint_of_unitSphereRayleighInf_nonneg
    {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) (hinf : 0 ≤ unitSphereRayleighInf A) :
    A.IsPositive := by
  refine isPositive_def'.mpr ⟨hA, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply]
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : H := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hu : u ∈ ({y : H | ‖y‖ = 1} : Set H) := by
      rw [Set.mem_ofPred_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hnx),
        inv_mul_cancel₀ hnx.ne']
    have hle : unitSphereRayleighInf A ≤ RCLike.re ⟪A u, u⟫_𝕜 :=
      csInf_le (bddBelow_unitSphere_image A) ⟨u, hu, rfl⟩
    have heq : RCLike.re ⟪A u, u⟫_𝕜 = (‖x‖⁻¹) ^ 2 * RCLike.re ⟪A x, x⟫_𝕜 := by
      simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
        RCLike.re_ofReal_mul]
      ring
    have hpos_inv : 0 < (‖x‖⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr hnx)
    nlinarith

private lemma isSelfAdjoint_real_smul {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) (r : ℝ) :
    IsSelfAdjoint ((r : 𝕜) • A) := by
  rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, hA.star_eq]

private lemma isPositive_of_homotopy_bounded_below {A B : H →L[𝕜] H}
    (hA_pos : A.IsPositive) (hB_sa : IsSelfAdjoint B) {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : H,
      δ * ‖x‖ ≤ ‖(((1 - t : ℝ) : 𝕜) • A + (t : 𝕜) • B) x‖) :
    B.IsPositive := by
  by_cases hnt : Nontrivial H
  · let path (t : ℝ) : H →L[𝕜] H := ((1 - t : ℝ) : 𝕜) • A + (t : 𝕜) • B
    have hpath_cont : Continuous path := by
      have hc1 : Continuous (fun t : ℝ ↦ ((1 - t : ℝ) : 𝕜)) :=
        RCLike.continuous_ofReal.comp (continuous_const.sub continuous_id)
      have hc2 : Continuous (fun t : ℝ ↦ (t : 𝕜)) := RCLike.continuous_ofReal
      exact (hc1.smul continuous_const).add (hc2.smul continuous_const)
    let f : ℝ → ℝ := unitSphereRayleighInf ∘ path
    have hf_cont : ContinuousOn f (Icc 0 1) :=
      (continuous_unitSphereRayleighInf.comp hpath_cont).continuousOn
    have hpath0 : path 0 = A := by simp [path]
    have hpath1 : path 1 = B := by simp [path]
    have hf0 : 0 < f 0 := by
      dsimp [f]
      rw [hpath0]
      exact unitSphereRayleighInf_pos_of_isPositive_of_norm_le hA_pos hδ
        (by simpa [hpath0] using hbound 0 ⟨le_rfl, zero_le_one⟩)
    have hf_ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := by
      intro t ht hft
      have hsa_t : IsSelfAdjoint (path t) :=
        (isSelfAdjoint_real_smul hA_pos.isSelfAdjoint (1 - t)).add
          (isSelfAdjoint_real_smul hB_sa t)
      have hpos_t : (path t).IsPositive :=
        isPositive_of_isSelfAdjoint_of_unitSphereRayleighInf_nonneg hsa_t
          (by dsimp [f] at hft; linarith)
      have hgt : 0 < f t :=
        unitSphereRayleighInf_pos_of_isPositive_of_norm_le hpos_t hδ (hbound t ht)
      exact hgt.ne' hft
    have hf1_nonneg : 0 ≤ f 1 := by
      by_contra hlt
      push Not at hlt
      have h0mem : (0 : ℝ) ∈ Icc (f 1) (f 0) := ⟨hlt.le, hf0.le⟩
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf_cont h0mem
      exact hf_ne_zero t ht hft
    rw [← hpath1]
    exact isPositive_of_isSelfAdjoint_of_unitSphereRayleighInf_nonneg
      (by simpa [hpath1] using hB_sa) hf1_nonneg
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
    have hB0 : B = 0 := ext fun x ↦ Subsingleton.elim _ _
    rw [hB0]
    exact isPositive_zero

/-- If `S` is invertible, `M` is self-adjoint, `α < 1`, `0 ≤ β`, and
`‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖` for all `x : H`, then `M` is invertible (`IsUnit M`). -/
theorem isUnit_of_norm_sub_le {S M : H →L[𝕜] H} (hS_unit : IsUnit S) (hM_sa : IsSelfAdjoint M)
    {α β : ℝ} (hα1 : α < 1) (hβ0 : 0 ≤ β)
    (hpert : ∀ x : H, ‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) : IsUnit M := by
  obtain ⟨δ, hδ, hS_low⟩ := exists_pos_norm_le_of_isUnit hS_unit
  have hc : 0 < (1 - α) / (1 + β) := div_pos (by linarith) (by linarith)
  refine isUnit_of_isSelfAdjoint_of_norm_le hM_sa (mul_pos hc hδ) fun x ↦ ?_
  calc
    ((1 - α) / (1 + β) * δ) * ‖x‖ = ((1 - α) / (1 + β)) * (δ * ‖x‖) := by ring
    _ ≤ ((1 - α) / (1 + β)) * ‖S x‖ := mul_le_mul_of_nonneg_left (hS_low x) hc.le
    _ ≤ ‖M x‖ := lower_norm_bound_of_norm_sub_le hβ0 hpert x

/-- Under the self-adjoint Casazza--Christensen perturbation bound
`‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖` with `S` positive and invertible, `M` self-adjoint, and
`0 ≤ α < 1`, `0 ≤ β < 1`, the operator `M` is positive. -/
theorem isPositive_of_norm_sub_le {S M : H →L[𝕜] H} (hS_pos : S.IsPositive) (hS_unit : IsUnit S)
    (hM_sa : IsSelfAdjoint M) {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hpert : ∀ x : H, ‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) : M.IsPositive := by
  obtain ⟨δ, hδ, hS_low⟩ := exists_pos_norm_le_of_isUnit hS_unit
  let μ : ℝ := max α β
  have hμ1 : μ < 1 := max_lt hα1 hβ1
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have hden : 0 < 1 - μ + α + β := by linarith
  have hδ₁ : 0 < (1 - μ) / (1 - μ + α + β) * δ := mul_pos (div_pos h1μ hden) hδ
  refine isPositive_of_homotopy_bounded_below hS_pos hM_sa hδ₁ fun t ht x ↦ ?_
  rcases ht with ⟨ht0, ht1⟩
  set Mt : H := (((1 - t : ℝ) : 𝕜) • S + (t : 𝕜) • M) x
  have hS_eq : S x = Mt + (t : 𝕜) • (S - M) x := by
    simp only [Mt, add_apply, smul_apply, sub_apply]
    module
  have hM_eq : M x = Mt - ((1 - t : ℝ) : 𝕜) • (S - M) x := by
    simp only [Mt, add_apply, smul_apply, sub_apply]
    module
  have hS_le : ‖S x‖ ≤ ‖Mt‖ + t * ‖(S - M) x‖ := by
    calc
      ‖S x‖ = ‖Mt + (t : 𝕜) • (S - M) x‖ := by rw [hS_eq]
      _ ≤ ‖Mt‖ + ‖(t : 𝕜) • (S - M) x‖ := norm_add_le _ _
      _ = ‖Mt‖ + t * ‖(S - M) x‖ := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht0]
  have hM_le : ‖M x‖ ≤ ‖Mt‖ + (1 - t) * ‖(S - M) x‖ := by
    calc
      ‖M x‖ = ‖Mt - ((1 - t : ℝ) : 𝕜) • (S - M) x‖ := by rw [hM_eq]
      _ ≤ ‖Mt‖ + ‖((1 - t : ℝ) : 𝕜) • (S - M) x‖ := norm_sub_le _ _
      _ = ‖Mt‖ + (1 - t) * ‖(S - M) x‖ := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.mpr ht1)]
  have hθ : α * t + β * (1 - t) ≤ μ := by
    have hαμ : α ≤ μ := le_max_left _ _
    have hβμ : β ≤ μ := le_max_right _ _
    nlinarith
  have hdiff_le : (1 - μ) * ‖(S - M) x‖ ≤ (α + β) * ‖Mt‖ := by
    have hp := hpert x
    have hnn : 0 ≤ ‖(S - M) x‖ := norm_nonneg _
    nlinarith
  have hSx_le : (1 - μ) * ‖S x‖ ≤ (1 - μ + α + β) * ‖Mt‖ := by
    have ht_diff : t * ‖(S - M) x‖ ≤ ‖(S - M) x‖ :=
      mul_le_of_le_one_left (norm_nonneg _) ht1
    nlinarith
  rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hden]
  have hlow_mul : (1 - μ) * (δ * ‖x‖) ≤ (1 - μ) * ‖S x‖ :=
    mul_le_mul_of_nonneg_left (hS_low x) h1μ.le
  linarith

/-- Lower Loewner Casazza--Christensen bound: under `‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖` with
`S` positive and invertible, `M` self-adjoint, and `0 ≤ α < 1`, `0 ≤ β < 1`, we have
`(((1 - α) / (1 + β) : ℝ) : 𝕜) • S ≤ M`. -/
theorem smul_le_of_norm_sub_le {S M : H →L[𝕜] H} (hS_pos : S.IsPositive) (hS_unit : IsUnit S)
    (hM_sa : IsSelfAdjoint M) {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hpert : ∀ x : H, ‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) :
    (((1 - α) / (1 + β) : ℝ) : 𝕜) • S ≤ M := by
  have hM_pos : M.IsPositive :=
    isPositive_of_norm_sub_le hS_pos hS_unit hM_sa hα0 hα1 hβ0 hβ1 hpert
  obtain ⟨δ, hδ, hS_low⟩ := exists_pos_norm_le_of_isUnit hS_unit
  let c₀ : ℝ := (1 - α) / (1 + β)
  have hc₀_pos : 0 < c₀ := div_pos (by linarith) (by linarith)
  have hstrict : ∀ c : ℝ, 0 ≤ c → c < c₀ → (M - (c : 𝕜) • S).IsPositive := by
    intro c hc0 hcc₀
    have hsa : IsSelfAdjoint (M - (c : 𝕜) • S) :=
      hM_sa.sub (isSelfAdjoint_real_smul hS_pos.isSelfAdjoint c)
    have hδc : 0 < (c₀ - c) * δ := mul_pos (sub_pos.mpr hcc₀) hδ
    refine isPositive_of_homotopy_bounded_below hM_pos hsa hδc fun t ht x ↦ ?_
    rcases ht with ⟨ht0, ht1⟩
    have hpath_eq :
        (((1 - t : ℝ) : 𝕜) • M + (t : 𝕜) • (M - (c : 𝕜) • S)) x =
          M x - ((t * c : ℝ) : 𝕜) • S x := by
      simp only [add_apply, sub_apply, smul_apply, RCLike.ofReal_mul]
      module
    have htc_nonneg : 0 ≤ t * c := mul_nonneg ht0 hc0
    have htc_le : t * c ≤ c := mul_le_of_le_one_left hc0 ht1
    rw [hpath_eq]
    calc
      ((c₀ - c) * δ) * ‖x‖ = (c₀ - c) * (δ * ‖x‖) := by ring
      _ ≤ (c₀ - c) * ‖S x‖ := mul_le_mul_of_nonneg_left (hS_low x) (sub_nonneg.mpr hcc₀.le)
      _ ≤ (c₀ - t * c) * ‖S x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (S x))
      _ = c₀ * ‖S x‖ - ‖((t * c : ℝ) : 𝕜) • S x‖ := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg htc_nonneg]
        ring
      _ ≤ ‖M x‖ - ‖((t * c : ℝ) : 𝕜) • S x‖ :=
        sub_le_sub_right (lower_norm_bound_of_norm_sub_le hβ0 hpert x) _
      _ ≤ ‖M x - ((t * c : ℝ) : 𝕜) • S x‖ := norm_sub_norm_le _ _
  rw [le_def, isPositive_def']
  refine ⟨hM_sa.sub (isSelfAdjoint_real_smul hS_pos.isSelfAdjoint c₀), fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, sub_apply, smul_apply, inner_sub_left, map_sub, inner_smul_left,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul, sub_nonneg]
  by_contra hlt
  push Not at hlt
  have hSx_nonneg : 0 ≤ RCLike.re ⟪S x, x⟫_𝕜 := hS_pos.re_inner_nonneg_left x
  have hMx_nonneg : 0 ≤ RCLike.re ⟪M x, x⟫_𝕜 := hM_pos.re_inner_nonneg_left x
  have hSx_pos : 0 < RCLike.re ⟪S x, x⟫_𝕜 := by
    rcases eq_or_lt_of_le hSx_nonneg with h0 | hp
    · linarith [mul_zero ((1 - α) / (1 + β)) ▸ h0 ▸ hlt]
    · exact hp
  let r : ℝ := RCLike.re ⟪M x, x⟫_𝕜 / RCLike.re ⟪S x, x⟫_𝕜
  have hr0 : 0 ≤ r := div_nonneg hMx_nonneg hSx_pos.le
  have hrc₀ : r < c₀ := (div_lt_iff₀ hSx_pos).mpr hlt
  have hc_pos :=
    (hstrict ((r + c₀) / 2) (by linarith) (by linarith)).re_inner_nonneg_left x
  rw [sub_apply, smul_apply, inner_sub_left, map_sub, inner_smul_left, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul, sub_nonneg] at hc_pos
  have hcr : r * RCLike.re ⟪S x, x⟫_𝕜 = RCLike.re ⟪M x, x⟫_𝕜 := div_mul_cancel₀ _ hSx_pos.ne'
  have hlt_c : r < (r + c₀) / 2 := by linarith
  nlinarith [mul_lt_mul_of_pos_right hlt_c hSx_pos]

/-- Upper Loewner Casazza--Christensen bound: under `‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖` with
`S` positive and invertible, `M` self-adjoint, `0 ≤ α`, and `β < 1`, we have
`M ≤ (((1 + α) / (1 - β) : ℝ) : 𝕜) • S`. -/
theorem le_smul_of_norm_sub_le {S M : H →L[𝕜] H} (hS_pos : S.IsPositive) (hS_unit : IsUnit S)
    (hM_sa : IsSelfAdjoint M) {α β : ℝ} (hα0 : 0 ≤ α) (hβ1 : β < 1)
    (hpert : ∀ x : H, ‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) :
    M ≤ (((1 + α) / (1 - β) : ℝ) : 𝕜) • S := by
  obtain ⟨δ, hδ, hS_low⟩ := exists_pos_norm_le_of_isUnit hS_unit
  let C₀ : ℝ := (1 + α) / (1 - β)
  have hC₀_pos : 0 < C₀ := div_pos (by linarith) (by linarith)
  have hstrict : ∀ C : ℝ, C₀ < C → ((C : 𝕜) • S - M).IsPositive := by
    intro C hCC₀
    have hC_pos : 0 < C := hC₀_pos.trans hCC₀
    have hCS_pos : ((C : 𝕜) • S).IsPositive :=
      hS_pos.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hC_pos.le)
    have hsa : IsSelfAdjoint ((C : 𝕜) • S - M) :=
      (isSelfAdjoint_real_smul hS_pos.isSelfAdjoint C).sub hM_sa
    have hδC : 0 < (C - C₀) * δ := mul_pos (sub_pos.mpr hCC₀) hδ
    refine isPositive_of_homotopy_bounded_below hCS_pos hsa hδC fun t ht x ↦ ?_
    rcases ht with ⟨ht0, ht1⟩
    have hpath_eq :
        (((1 - t : ℝ) : 𝕜) • ((C : 𝕜) • S) + (t : 𝕜) • ((C : 𝕜) • S - M)) x =
          (C : 𝕜) • S x - (t : 𝕜) • M x := by
      simp only [add_apply, sub_apply, smul_apply]
      module
    have htM : ‖(t : 𝕜) • M x‖ ≤ C₀ * ‖S x‖ := by
      calc
        ‖(t : 𝕜) • M x‖ = t * ‖M x‖ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht0]
        _ ≤ 1 * ‖M x‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
        _ = ‖M x‖ := one_mul _
        _ ≤ C₀ * ‖S x‖ := upper_norm_bound_of_norm_sub_le hβ1 hpert x
    rw [hpath_eq]
    calc
      ((C - C₀) * δ) * ‖x‖ = (C - C₀) * (δ * ‖x‖) := by ring
      _ ≤ (C - C₀) * ‖S x‖ := mul_le_mul_of_nonneg_left (hS_low x) (sub_nonneg.mpr hCC₀.le)
      _ = ‖(C : 𝕜) • S x‖ - C₀ * ‖S x‖ := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hC_pos.le]
        ring
      _ ≤ ‖(C : 𝕜) • S x‖ - ‖(t : 𝕜) • M x‖ := sub_le_sub_left htM _
      _ ≤ ‖(C : 𝕜) • S x - (t : 𝕜) • M x‖ := norm_sub_norm_le _ _
  rw [le_def, isPositive_def']
  refine ⟨(isSelfAdjoint_real_smul hS_pos.isSelfAdjoint C₀).sub hM_sa, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, sub_apply, smul_apply, inner_sub_left, map_sub, inner_smul_left,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul, sub_nonneg]
  by_contra hgt
  push Not at hgt
  let s : ℝ := RCLike.re ⟪S x, x⟫_𝕜
  have hs_nonneg : 0 ≤ s := hS_pos.re_inner_nonneg_left x
  let ε : ℝ := (RCLike.re ⟪M x, x⟫_𝕜 - C₀ * s) / (2 * (s + 1))
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgt) (by linarith)
  have hC_pos := (hstrict (C₀ + ε) (by linarith)).re_inner_nonneg_left x
  rw [sub_apply, smul_apply, inner_sub_left, map_sub, inner_smul_left, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul, sub_nonneg] at hC_pos
  have hεs : ε * s < (RCLike.re ⟪M x, x⟫_𝕜 - C₀ * s) / 2 := by
    have h1 : ε * s < ε * (s + 1) := mul_lt_mul_of_pos_left (by linarith) hε_pos
    have h2 : ε * (s + 1) = (RCLike.re ⟪M x, x⟫_𝕜 - C₀ * s) / 2 := by
      dsimp [ε]
      field_simp
    linarith
  change RCLike.re ⟪M x, x⟫_𝕜 ≤ (C₀ + ε) * s at hC_pos
  linarith

/-- **Self-Adjoint Casazza--Christensen Loewner Perturbation Theorem**: if `S : H →L[𝕜] H` is
positive and invertible, `M : H →L[𝕜] H` is self-adjoint, `0 ≤ α < 1`, `0 ≤ β < 1`, and
`‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖` for all `x : H`, then `M` is positive and invertible and
satisfies `(((1 - α) / (1 + β) : ℝ) : 𝕜) • S ≤ M ≤ (((1 + α) / (1 - β) : ℝ) : 𝕜) • S`. -/
theorem loewner_bounds_of_norm_sub_le {S M : H →L[𝕜] H} (hS_pos : S.IsPositive)
    (hS_unit : IsUnit S) (hM_sa : IsSelfAdjoint M) {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hpert : ∀ x : H, ‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) :
    M.IsPositive ∧ IsUnit M ∧
      (((1 - α) / (1 + β) : ℝ) : 𝕜) • S ≤ M ∧
      M ≤ (((1 + α) / (1 - β) : ℝ) : 𝕜) • S :=
  ⟨isPositive_of_norm_sub_le hS_pos hS_unit hM_sa hα0 hα1 hβ0 hβ1 hpert,
    isUnit_of_norm_sub_le hS_unit hM_sa hα1 hβ0 hpert,
    smul_le_of_norm_sub_le hS_pos hS_unit hM_sa hα0 hα1 hβ0 hβ1 hpert,
    le_smul_of_norm_sub_le hS_pos hS_unit hM_sa hα0 hβ1 hpert⟩

end LoewnerPerturbation

/-! ### Sharpness and Complex Non-Self-Adjoint Counterexample -/

section SharpnessAndCounterexample

/-- **Sharpness of the Casazza--Christensen Loewner constants**: on `EuclideanSpace 𝕜 (Fin 2)` for
any `0 ≤ α < 1` and `0 ≤ β < 1`, `S = 1` and `M = diag((1 - α)/(1 + β), (1 + α)/(1 - β))` satisfy
all hypotheses and conclusions of `loewner_bounds_of_norm_sub_le`, while neither Loewner constant
can be tightened by any `ε > 0`. -/
theorem loewner_bounds_sharp_diagonal_finTwo {𝕜 : Type*} [RCLike 𝕜] {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let d₀ : ℝ := (1 - α) / (1 + β)
    let d₁ : ℝ := (1 + α) / (1 - β)
    let S : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := 1
    let M : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
      (Matrix.diagonal ![(d₀ : 𝕜), (d₁ : 𝕜)]).toEuclideanLin.toContinuousLinearMap
    IsSelfAdjoint M ∧
      (∀ x, ‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) ∧
      M.IsPositive ∧ IsUnit M ∧
      (d₀ : 𝕜) • S ≤ M ∧ M ≤ (d₁ : 𝕜) • S ∧
      (∀ ε : ℝ, 0 < ε → ¬ (((d₀ + ε : ℝ) : 𝕜) • S ≤ M)) ∧
      (∀ ε : ℝ, 0 < ε → ¬ (M ≤ ((d₁ - ε : ℝ) : 𝕜) • S)) := by
  intro d₀ d₁ S M
  have h1β_pos : 0 < 1 + β := by linarith
  have h1β_sub : 0 < 1 - β := by linarith
  have hM_sa : IsSelfAdjoint M := by
    rw [isSelfAdjoint_iff_isSymmetric]
    change (Matrix.diagonal ![(d₀ : 𝕜), (d₁ : 𝕜)]).toEuclideanLin.IsSymmetric
    rw [Matrix.isSymmetric_toEuclideanLin_iff, Matrix.isHermitian_diagonal_iff]
    intro i
    fin_cases i <;> simp [IsSelfAdjoint, RCLike.star_def]
  have hd₀_rel : 1 - d₀ = α + β * d₀ := by
    dsimp [d₀]
    field_simp
    ring
  have hd₁_rel : d₁ - 1 = α + β * d₁ := by
    dsimp [d₁]
    field_simp
    ring
  have hpert : ∀ x : EuclideanSpace 𝕜 (Fin 2), ‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖ := by
    intro x
    let w : EuclideanSpace 𝕜 (Fin 2) := (α : 𝕜) • S x + (β : 𝕜) • M x
    have hw_norm_sq : ‖(S - M) x‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : ((S - M) x) 0 = w 0 := by
        dsimp only [S, M, w]
        simp only [sub_apply, ContinuousLinearMap.one_def, id_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
          Matrix.mulVec_diagonal, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero]
        have hc : (1 : 𝕜) - (d₀ : 𝕜) = (α : 𝕜) + (β : 𝕜) * (d₀ : 𝕜) := by exact_mod_cast hd₀_rel
        linear_combination hc * x.ofLp 0
      have h1 : ((S - M) x) 1 = -w 1 := by
        dsimp only [S, M, w]
        simp only [sub_apply, ContinuousLinearMap.one_def, id_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
          Matrix.mulVec_diagonal, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        have hc : (d₁ : 𝕜) - 1 = (α : 𝕜) + (β : 𝕜) * (d₁ : 𝕜) := by exact_mod_cast hd₁_rel
        linear_combination -hc * x.ofLp 1
      rw [h0, h1, norm_neg]
    have hw_eq : ‖(S - M) x‖ = ‖w‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hw_norm_sq
    calc
      ‖(S - M) x‖ = ‖(α : 𝕜) • S x + (β : 𝕜) • M x‖ := hw_eq
      _ ≤ ‖(α : 𝕜) • S x‖ + ‖(β : 𝕜) • M x‖ := norm_add_le _ _
      _ = α * ‖S x‖ + β * ‖M x‖ := by
        rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
          abs_of_nonneg hα0, abs_of_nonneg hβ0]
  obtain ⟨hM_pos, hM_unit, hlo, hhi⟩ :=
    loewner_bounds_of_norm_sub_le isPositive_one isUnit_one hM_sa hα0 hα1 hβ0 hβ1 hpert
  refine ⟨hM_sa, hpert, hM_pos, hM_unit, hlo, hhi, ?_, ?_⟩
  · intro ε hε hle
    let e₀ : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![(1 : 𝕜), 0]
    have hMe₀ : M e₀ = (d₀ : 𝕜) • e₀ := by
      dsimp only [M, e₀]
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec_diagonal, Algebra.smul_def, RCLike.algebraMap_eq_ofReal]
    have he₀ : ⟪e₀, e₀⟫_𝕜 = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      dsimp only [e₀]
      simp
    have hnonneg := hle.re_inner_nonneg_left e₀
    have heval : RCLike.re ⟪(M - ((d₀ + ε : ℝ) : 𝕜) • S) e₀, e₀⟫_𝕜 = -ε := by
      have hsub : (M - ((d₀ + ε : ℝ) : 𝕜) • S) e₀ = (d₀ : 𝕜) • e₀ - ((d₀ + ε : ℝ) : 𝕜) • e₀ := by
        dsimp only [S]
        rw [sub_apply, smul_apply, ContinuousLinearMap.one_def, id_apply, hMe₀]
      rw [hsub, inner_sub_left, inner_smul_left, inner_smul_left, he₀, mul_one, mul_one,
        RCLike.conj_ofReal, RCLike.conj_ofReal, map_sub, RCLike.ofReal_re, RCLike.ofReal_re]
      ring
    linarith
  · intro ε hε hle
    let e₁ : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![0, (1 : 𝕜)]
    have hMe₁ : M e₁ = (d₁ : 𝕜) • e₁ := by
      dsimp only [M, e₁]
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec_diagonal, Algebra.smul_def, RCLike.algebraMap_eq_ofReal]
    have he₁ : ⟪e₁, e₁⟫_𝕜 = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      dsimp only [e₁]
      simp
    have hnonneg := hle.re_inner_nonneg_left e₁
    have heval : RCLike.re ⟪(((d₁ - ε : ℝ) : 𝕜) • S - M) e₁, e₁⟫_𝕜 = -ε := by
      have hsub : (((d₁ - ε : ℝ) : 𝕜) • S - M) e₁ = ((d₁ - ε : ℝ) : 𝕜) • e₁ - (d₁ : 𝕜) • e₁ := by
        dsimp only [S]
        rw [sub_apply, smul_apply, ContinuousLinearMap.one_def, id_apply, hMe₁]
      rw [hsub, inner_sub_left, inner_smul_left, inner_smul_left, he₁, mul_one, mul_one,
        RCLike.conj_ofReal, RCLike.conj_ofReal, map_sub, RCLike.ofReal_re, RCLike.ofReal_re]
      ring
    linarith

/-- **Necessity of `IsSelfAdjoint M` in `loewner_bounds_of_norm_sub_le`**: on
`EuclideanSpace ℂ (Fin 2)`, `S = 1` and `M = (1 + I / 2) • 1` satisfy `S.IsPositive`, `IsUnit S`,
and `‖(S - M) x‖ ≤ (1 / 2) * ‖S x‖ + 0 * ‖M x‖` for all `x`, yet `M` is neither self-adjoint nor
positive. -/
theorem not_isSelfAdjoint_complex_perturbation_finTwo :
    let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
    let M : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (1 + Complex.I / 2 : ℂ) • 1
    S.IsPositive ∧ IsUnit S ∧
      (∀ x, ‖(S - M) x‖ ≤ (1 / 2 : ℝ) * ‖S x‖ + (0 : ℝ) * ‖M x‖) ∧
      ¬ IsSelfAdjoint M ∧ ¬ M.IsPositive := by
  intro S M
  have hpert : ∀ x : EuclideanSpace ℂ (Fin 2),
      ‖(S - M) x‖ ≤ (1 / 2 : ℝ) * ‖S x‖ + (0 : ℝ) * ‖M x‖ := by
    intro x
    have hdiff : (S - M) x = (-(Complex.I / 2) : ℂ) • x := by
      dsimp only [S, M]
      simp only [sub_apply, smul_apply, ContinuousLinearMap.one_def, id_apply]
      module
    have hnormI : ‖(-(Complex.I / 2) : ℂ)‖ = 1 / 2 := by
      rw [norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
    rw [hdiff, norm_smul, hnormI, zero_mul, add_zero]
    dsimp only [S]
    simp
  have hnot_sa : ¬ IsSelfAdjoint M := by
    rw [isSelfAdjoint_iff_forall_im_inner_self_eq_zero]
    intro him
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), 0]
    have he₀ : ⟪e₀, e₀⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      dsimp only [e₀]
      simp
    have h0 := him e₀
    have heval : (⟪M e₀, e₀⟫_ℂ).im = -(1 / 2 : ℝ) := by
      have hMe₀ : ⟪M e₀, e₀⟫_ℂ = starRingEnd ℂ (1 + Complex.I / 2) := by
        dsimp only [M]
        rw [smul_apply, ContinuousLinearMap.one_def, id_apply, inner_smul_left, he₀, mul_one]
      rw [hMe₀]
      norm_num [Complex.div_im]
    linarith
  have hnot_pos : ¬ M.IsPositive := fun hpos ↦ hnot_sa hpos.isSelfAdjoint
  exact ⟨by dsimp [S]; exact isPositive_one, by dsimp [S]; exact isUnit_one,
    hpert, hnot_sa, hnot_pos⟩

end SharpnessAndCounterexample

end ContinuousLinearMap
