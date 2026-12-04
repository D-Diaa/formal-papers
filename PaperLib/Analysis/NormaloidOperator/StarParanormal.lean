module

public import PaperLib.Analysis.NormaloidOperator.Hyponormal
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# `*-Paranormal` Operators: Quadratic Characterization, Normaloidity, and Istrăţescu Normality

This module develops the structural theory of `*-paranormal` bounded Hilbert-space operators
(`ContinuousLinearMap.IsStarParanormal`, defined in
`PaperLib.Analysis.NormaloidOperator.Hyponormal` by
`‖T.adjoint x‖ ^ 2 ≤ ‖(T ^ 2) x‖ * ‖x‖` for every `x : H`):

- The quadratic positive-operator characterization
  `ContinuousLinearMap.isStarParanormal_iff_quadratic_nonneg`:
  `(T.adjoint ^ 2) * (T ^ 2) - 2k (T * T.adjoint) + k^2 I ≥ 0` for all `k > 0`.
- Stability under scalar multiplication (`IsStarParanormal.smul`) and restriction to closed
  invariant subspaces (`IsStarParanormal.restrict`), together with the kernel inclusion
  `IsStarParanormal.ker_le_ker_adjoint`.
- The three-power norm inequality `IsStarParanormal.pow_three_norm_apply_le`:
  `‖(T ^ m) x‖ ^ 3 ≤ ‖(T ^ (m - 1)) x‖ ^ 2 * ‖(T ^ (m + 2)) x‖` for `m ≥ 1`.
- Membership in the normaloid hierarchy (`IsStarParanormal.isNormaloid`,
  `IsStarParanormal.isHereditarilyNormaloid`, `IsStarParanormal.isCompletelyNormaloid`) and
  Istrăţescu's compact and finite-dimensional normality theorems
  (`IsStarParanormal.isStarNormal_of_isCompactOperator`,
  `IsStarParanormal.isStarNormal_of_finiteDimensional`) over `ℂ`.
- Separation witnesses on `ℓ²(ℕ, ℂ)` via the weighted right shift `starParanormalShiftOp` with
  weights `(1, 1/2, 2, 2, ...)`, proving that `starParanormalShiftOp` is `*-paranormal` while
  failing to be paranormal, hyponormal, or normal.

## Main declarations

- `ContinuousLinearMap.isStarParanormal_iff_quadratic_nonneg`
- `ContinuousLinearMap.IsStarParanormal.smul`
- `ContinuousLinearMap.IsStarParanormal.restrict`
- `ContinuousLinearMap.IsStarParanormal.ker_le_ker_adjoint`
- `ContinuousLinearMap.IsStarParanormal.pow_three_norm_apply_le`
- `ContinuousLinearMap.IsStarParanormal.isNormaloid`
- `ContinuousLinearMap.IsStarParanormal.isHereditarilyNormaloid`
- `ContinuousLinearMap.IsStarParanormal.isCompletelyNormaloid`
- `ContinuousLinearMap.IsStarParanormal.isStarNormal_of_isCompactOperator`
- `ContinuousLinearMap.IsStarParanormal.isStarNormal_of_finiteDimensional`
- `ContinuousLinearMap.starParanormalShiftOp`, `ContinuousLinearMap.starParanormalShiftOp_apply`
- `ContinuousLinearMap.isStarParanormal_starParanormalShiftOp`
- `ContinuousLinearMap.not_isParanormal_starParanormalShiftOp`
- `ContinuousLinearMap.not_isHyponormal_starParanormalShiftOp`
- `ContinuousLinearMap.not_isStarNormal_starParanormalShiftOp`
-/

public section

open scoped InnerProductSpace ENNReal

namespace ContinuousLinearMap

/-! ### Section 1: Quadratic Characterization, Stability, and Kernel Inclusion -/

section StarParanormalQuadratic

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma quadraticOp_isSelfAdjoint (T : H →L[𝕜] H) (k : ℝ) :
    IsSelfAdjoint ((T.adjoint ^ 2) * (T ^ 2) - ((2 * k : ℝ) : 𝕜) • (T * T.adjoint) +
      ((k ^ 2 : ℝ) : 𝕜) • (1 : H →L[𝕜] H)) := by
  change star ((star T ^ 2) * (T ^ 2) - ((2 * k : ℝ) : 𝕜) • (T * star T) +
      ((k ^ 2 : ℝ) : 𝕜) • (1 : H →L[𝕜] H)) =
    (star T ^ 2) * (T ^ 2) - ((2 * k : ℝ) : 𝕜) • (T * star T) +
      ((k ^ 2 : ℝ) : 𝕜) • (1 : H →L[𝕜] H)
  simp only [star_add, star_sub, star_mul, star_pow, star_star, star_smul, star_one,
    RCLike.star_def, RCLike.conj_ofReal]

private lemma quadraticOp_inner_self (T : H →L[𝕜] H) (k : ℝ) (x : H) :
    ⟪((T.adjoint ^ 2) * (T ^ 2) - ((2 * k : ℝ) : 𝕜) • (T * T.adjoint) +
      ((k ^ 2 : ℝ) : 𝕜) • (1 : H →L[𝕜] H)) x, x⟫_𝕜 =
      ((‖(T ^ 2) x‖ ^ 2 - 2 * k * ‖T.adjoint x‖ ^ 2 + k ^ 2 * ‖x‖ ^ 2 : ℝ) : 𝕜) := by
  have h1 : ⟪((T.adjoint ^ 2) * (T ^ 2)) x, x⟫_𝕜 = (‖(T ^ 2) x‖ : 𝕜) ^ 2 := by
    change ⟪T.adjoint (T.adjoint ((T ^ 2) x)), x⟫_𝕜 = _
    rw [adjoint_inner_left, adjoint_inner_left,
      show T (T x) = (T ^ 2) x by rw [sq]; rfl, inner_self_eq_norm_sq_to_K]
  have h2 : ⟪(T * T.adjoint) x, x⟫_𝕜 = (‖T.adjoint x‖ : 𝕜) ^ 2 := by
    change ⟪T (T.adjoint x), x⟫_𝕜 = _
    rw [← adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  change ⟪((T.adjoint ^ 2) * (T ^ 2)) x - ((2 * k : ℝ) : 𝕜) • (T * T.adjoint) x +
      ((k ^ 2 : ℝ) : 𝕜) • x, x⟫_𝕜 = _
  rw [inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left, h1, h2,
    inner_self_eq_norm_sq_to_K, RCLike.conj_ofReal, RCLike.conj_ofReal]
  push_cast
  rfl

/-- **Quadratic characterization of `*-paranormal` operators**: `T` is `*-paranormal` if and
only if `(T.adjoint ^ 2) * (T ^ 2) - 2k (T * T.adjoint) + k ^ 2 • 1 ≥ 0` in the Loewner
order for every real `k > 0`. -/
theorem isStarParanormal_iff_quadratic_nonneg (T : H →L[𝕜] H) :
    T.IsStarParanormal ↔
      ∀ k : ℝ, 0 < k →
        (0 : H →L[𝕜] H) ≤
          (T.adjoint ^ 2) * (T ^ 2) - ((2 * k : ℝ) : 𝕜) • (T * T.adjoint) +
            ((k ^ 2 : ℝ) : 𝕜) • 1 := by
  have hloewner : ∀ k : ℝ,
      ((0 : H →L[𝕜] H) ≤
        (T.adjoint ^ 2) * (T ^ 2) - ((2 * k : ℝ) : 𝕜) • (T * T.adjoint) +
          ((k ^ 2 : ℝ) : 𝕜) • 1) ↔
        ∀ x : H, 0 ≤ ‖(T ^ 2) x‖ ^ 2 - 2 * k * ‖T.adjoint x‖ ^ 2 + k ^ 2 * ‖x‖ ^ 2 := by
    intro k
    rw [le_def, sub_zero, isPositive_iff', and_iff_right (quadraticOp_isSelfAdjoint T k)]
    refine forall_congr' fun x ↦ ?_
    rw [quadraticOp_inner_self T k x, RCLike.ofReal_nonneg]
  simp_rw [hloewner]
  constructor
  · intro hT k hk x
    have hmul : 2 * k * ‖T.adjoint x‖ ^ 2 ≤ 2 * k * (‖(T ^ 2) x‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (hT x) (by positivity)
    nlinarith [sq_nonneg (‖(T ^ 2) x‖ - k * ‖x‖)]
  · intro hquad x
    by_cases hx : ‖x‖ = 0
    · have hx0 : x = 0 := norm_eq_zero.mp hx
      simp [hx0]
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      by_cases hT2 : ‖(T ^ 2) x‖ = 0
      · by_contra hlt
        push Not at hlt
        have hapos : 0 < ‖T.adjoint x‖ ^ 2 := by simpa [hT2] using hlt
        let k : ℝ := ‖T.adjoint x‖ ^ 2 / ‖x‖ ^ 2
        have hkpos : 0 < k := div_pos hapos (sq_pos_of_pos hxpos)
        have hq := hquad k hkpos x
        rw [hT2, zero_pow (by norm_num), zero_sub] at hq
        have h2 : 2 * k * ‖T.adjoint x‖ ^ 2 ≤ k ^ 2 * ‖x‖ ^ 2 := by linarith
        have h3 : 2 * ‖T.adjoint x‖ ^ 2 ≤ k * ‖x‖ ^ 2 := by
          have := le_of_mul_le_mul_left (a := k) (by nlinarith : k * (2 * ‖T.adjoint x‖ ^ 2) ≤
            k * (k * ‖x‖ ^ 2)) hkpos
          exact this
        have hk_eq : k * ‖x‖ ^ 2 = ‖T.adjoint x‖ ^ 2 :=
          div_mul_cancel₀ _ (sq_pos_of_pos hxpos).ne'
        linarith
      · have hT2pos : 0 < ‖(T ^ 2) x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hT2)
        let k : ℝ := ‖(T ^ 2) x‖ / ‖x‖
        have hkpos : 0 < k := div_pos hT2pos hxpos
        have hq := hquad k hkpos x
        have hk_sq : k ^ 2 * ‖x‖ ^ 2 = ‖(T ^ 2) x‖ ^ 2 := by
          dsimp [k]
          rw [div_pow, div_mul_cancel₀ _ (sq_pos_of_pos hxpos).ne']
        have h2 : 2 * k * ‖T.adjoint x‖ ^ 2 ≤ 2 * ‖(T ^ 2) x‖ ^ 2 := by linarith
        have h3 : k * ‖T.adjoint x‖ ^ 2 ≤ ‖(T ^ 2) x‖ ^ 2 := by linarith
        have h4 : ‖T.adjoint x‖ ^ 2 ≤ ‖(T ^ 2) x‖ ^ 2 / k := (le_div_iff₀' hkpos).mpr h3
        have hrhs : ‖(T ^ 2) x‖ ^ 2 / k = ‖(T ^ 2) x‖ * ‖x‖ := by
          dsimp [k]
          field_simp [hT2pos.ne', hxpos.ne']
        rwa [hrhs] at h4

/-- Any scalar multiple `c • T` of a `*-paranormal` operator `T` is `*-paranormal`. -/
theorem IsStarParanormal.smul {T : H →L[𝕜] H} (c : 𝕜) (hT : T.IsStarParanormal) :
    (c • T).IsStarParanormal := by
  intro x
  have hadj : (c • T).adjoint = star c • T.adjoint := by
    change star (c • T) = star c • star T
    exact star_smul c T
  have hsq : (c • T) ^ 2 = c ^ 2 • T ^ 2 := by
    rw [sq, sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, ← sq]
  rw [hadj, hsq, smul_apply, smul_apply, norm_smul, norm_smul, norm_star, norm_pow, mul_pow,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (hT x) (sq_nonneg _)

/-- The restriction of a `*-paranormal` operator to any closed invariant subspace is
`*-paranormal`. -/
theorem IsStarParanormal.restrict {T : H →L[𝕜] H} (hT : T.IsStarParanormal)
    {M : Submodule 𝕜 H} [CompleteSpace M] (hM : ∀ x ∈ M, T x ∈ M) :
    (T.restrict hM).IsStarParanormal := by
  intro x
  have hadj : ((T.restrict hM).adjoint x : H) = M.starProjection (T.adjoint (x : H)) := by
    refine Subtype.ext_iff.mp (ext_inner_right 𝕜 (x := (T.restrict hM).adjoint x)
      (y := ⟨M.starProjection (T.adjoint (x : H)), M.starProjection_apply_mem _⟩) fun y ↦ ?_)
    rw [adjoint_inner_left, Submodule.coe_inner, Submodule.coe_inner, coe_restrict_apply,
      ← adjoint_inner_left]
    have h0 : ⟪T.adjoint (x : H) - M.starProjection (T.adjoint (x : H)), (y : H)⟫_𝕜 = 0 := by
      rw [← inner_conj_symm, M.sub_starProjection_mem_orthogonal _ (y : H) y.2, map_zero]
    exact sub_eq_zero.mp (by rwa [inner_sub_left] at h0)
  have h1 : ‖(T.restrict hM).adjoint x‖ ≤ ‖T.adjoint (x : H)‖ := by
    rw [← Submodule.norm_coe, hadj]
    exact M.norm_starProjection_apply_le _
  have hsq : ‖(T.restrict hM).adjoint x‖ ^ 2 ≤ ‖T.adjoint (x : H)‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
  have hpow : (((T.restrict hM) ^ 2) x : H) = (T ^ 2) (x : H) := by
    have hr := congrArg (fun f : M →L[𝕜] M ↦ (f x : H)) (restrict_pow hM 2)
    simpa [coe_restrict_apply] using hr.symm
  calc ‖(T.restrict hM).adjoint x‖ ^ 2 ≤ ‖T.adjoint (x : H)‖ ^ 2 := hsq
    _ ≤ ‖(T ^ 2) (x : H)‖ * ‖(x : H)‖ := hT (x : H)
    _ = ‖((T.restrict hM) ^ 2) x‖ * ‖x‖ := by
      rw [← Submodule.norm_coe x, ← Submodule.norm_coe (((T.restrict hM) ^ 2) x), hpow]

/-- The kernel of a `*-paranormal` operator is contained in the kernel of its adjoint. -/
theorem IsStarParanormal.ker_le_ker_adjoint {T : H →L[𝕜] H} (hT : T.IsStarParanormal) :
    T.ker ≤ (T.adjoint).ker := by
  intro x hx
  have hx0 : T x = 0 := LinearMap.mem_ker.mp hx
  have hT2 : (T ^ 2) x = 0 := by
    change T (T x) = 0
    rw [hx0, map_zero]
  have hle := hT x
  rw [hT2, norm_zero, zero_mul] at hle
  have hnorm0 : ‖T.adjoint x‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  exact LinearMap.mem_ker.mpr (norm_eq_zero.mp hnorm0)

end StarParanormalQuadratic

/-! ### Section 2: Power Norm Inequality, Normaloidity, and Compact/Finite-Dim Normality -/

section StarParanormalNormaloid

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Three-power pointwise norm inequality for `*-paranormal` operators: for every `m ≥ 1` and
`x : H`, `‖(T ^ m) x‖ ^ 3 ≤ ‖(T ^ (m - 1)) x‖ ^ 2 * ‖(T ^ (m + 2)) x‖`. -/
theorem IsStarParanormal.pow_three_norm_apply_le {T : H →L[𝕜] H} (hT : T.IsStarParanormal)
    {m : ℕ} (hm : 1 ≤ m) (x : H) :
    ‖(T ^ m) x‖ ^ 3 ≤ ‖(T ^ (m - 1)) x‖ ^ 2 * ‖(T ^ (m + 2)) x‖ := by
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hTm : (T ^ m) x = T ((T ^ (m - 1)) x) := by
    conv_lhs => rw [← hm1, pow_succ']
    rfl
  have hTm2 : (T ^ 2) ((T ^ m) x) = (T ^ (m + 2)) x := by
    change (T ^ 2 * T ^ m) x = (T ^ (m + 2)) x
    rw [← pow_add, add_comm 2 m]
  have hsq : ‖(T ^ m) x‖ ^ 2 ≤ ‖(T ^ (m - 1)) x‖ * ‖T.adjoint ((T ^ m) x)‖ := by
    calc ‖(T ^ m) x‖ ^ 2 = ‖⟪(T ^ m) x, (T ^ m) x⟫_𝕜‖ := by
          rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      _ = ‖⟪T ((T ^ (m - 1)) x), (T ^ m) x⟫_𝕜‖ := by rw [← hTm]
      _ = ‖⟪(T ^ (m - 1)) x, T.adjoint ((T ^ m) x)⟫_𝕜‖ := by rw [adjoint_inner_right]
      _ ≤ ‖(T ^ (m - 1)) x‖ * ‖T.adjoint ((T ^ m) x)‖ := norm_inner_le_norm _ _
  have hfour :
      ‖(T ^ m) x‖ ^ 4 ≤ (‖(T ^ (m - 1)) x‖ ^ 2 * ‖(T ^ (m + 2)) x‖) * ‖(T ^ m) x‖ := by
    calc ‖(T ^ m) x‖ ^ 4 = (‖(T ^ m) x‖ ^ 2) ^ 2 := by ring
      _ ≤ (‖(T ^ (m - 1)) x‖ * ‖T.adjoint ((T ^ m) x)‖) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hsq 2
      _ = ‖(T ^ (m - 1)) x‖ ^ 2 * ‖T.adjoint ((T ^ m) x)‖ ^ 2 := by ring
      _ ≤ ‖(T ^ (m - 1)) x‖ ^ 2 * (‖(T ^ 2) ((T ^ m) x)‖ * ‖(T ^ m) x‖) :=
          mul_le_mul_of_nonneg_left (hT ((T ^ m) x)) (sq_nonneg _)
      _ = (‖(T ^ (m - 1)) x‖ ^ 2 * ‖(T ^ (m + 2)) x‖) * ‖(T ^ m) x‖ := by
          rw [hTm2]; ring
  by_cases h0 : ‖(T ^ m) x‖ = 0
  · rw [h0, zero_pow (by norm_num)]
    positivity
  · have hpos : 0 < ‖(T ^ m) x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    refine le_of_mul_le_mul_right ?_ hpos
    simpa [show ‖(T ^ m) x‖ ^ 3 * ‖(T ^ m) x‖ = ‖(T ^ m) x‖ ^ 4 by ring] using hfour

/-- Every `*-paranormal` operator is normaloid (`‖T ^ n‖ = ‖T‖ ^ n` for all `n ≥ 1`). -/
theorem IsStarParanormal.isNormaloid {T : H →L[𝕜] H} (hT : T.IsStarParanormal) :
    T.IsNormaloid := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine le_antisymm (norm_pow_le' T (by omega)) ?_
    rcases Nat.lt_trichotomy n 2 with hn1 | rfl | hn2
    · have hne1 : n = 1 := by omega
      subst hne1
      simp
    · have hbound : ∀ x : H, ‖T.adjoint x‖ ≤ Real.sqrt ‖T ^ 2‖ * ‖x‖ := fun x ↦ by
        refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
        calc ‖T.adjoint x‖ ^ 2 ≤ ‖(T ^ 2) x‖ * ‖x‖ := hT x
          _ ≤ (‖T ^ 2‖ * ‖x‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_right ((T ^ 2).le_opNorm x) (norm_nonneg _)
          _ = (Real.sqrt ‖T ^ 2‖ * ‖x‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; ring
      have hadj_le : ‖T.adjoint‖ ≤ Real.sqrt ‖T ^ 2‖ :=
        opNorm_le_bound T.adjoint (Real.sqrt_nonneg _) hbound
      have hT_le : ‖T‖ ≤ Real.sqrt ‖T ^ 2‖ := by
        rwa [adjoint.norm_map] at hadj_le
      calc ‖T‖ ^ 2 ≤ (Real.sqrt ‖T ^ 2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hT_le 2
        _ = ‖T ^ 2‖ := Real.sq_sqrt (norm_nonneg _)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have ihm : ‖T ^ m‖ = ‖T‖ ^ m := ih m (by omega) hm1
      by_cases hT0 : ‖T‖ = 0
      · rw [hT0, zero_pow (by omega)]
        exact norm_nonneg _
      · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hT0)
        set A : ℝ := ‖T‖ ^ (2 * (m - 1)) * ‖T ^ (m + 2)‖
        have hA : 0 ≤ A := by positivity
        set C : ℝ := A ^ ((1 : ℝ) / 3)
        have hC : 0 ≤ C := Real.rpow_nonneg hA _
        have hC3 : C ^ 3 = A := by
          dsimp [C]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA]
          norm_num
        have hm1_bound : ∀ x : H, ‖(T ^ (m - 1)) x‖ ≤ ‖T‖ ^ (m - 1) * ‖x‖ := fun x ↦ by
          by_cases hm_eq : m - 1 = 0
          · simp [hm_eq]
          · exact ((T ^ (m - 1)).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (norm_pow_le' T (by omega)) (norm_nonneg _))
        have hTm_bound : ∀ x : H, ‖(T ^ m) x‖ ≤ C * ‖x‖ := fun x ↦ by
          refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
            (by norm_num : 3 ≠ 0)).mp ?_
          calc ‖(T ^ m) x‖ ^ 3 ≤ ‖(T ^ (m - 1)) x‖ ^ 2 * ‖(T ^ (m + 2)) x‖ :=
                hT.pow_three_norm_apply_le hm1 x
            _ ≤ (‖T‖ ^ (m - 1) * ‖x‖) ^ 2 * (‖T ^ (m + 2)‖ * ‖x‖) := by
                exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hm1_bound x) 2)
                  ((T ^ (m + 2)).le_opNorm x) (norm_nonneg _) (sq_nonneg _)
            _ = A * ‖x‖ ^ 3 := by
                dsimp [A]
                rw [mul_pow, ← pow_mul, show (m - 1) * 2 = 2 * (m - 1) by omega]
                ring
            _ = (C * ‖x‖) ^ 3 := by rw [mul_pow, hC3]
        have hTm_le : ‖T ^ m‖ ≤ C := opNorm_le_bound (T ^ m) hC hTm_bound
        have hcube : (‖T‖ ^ m) ^ 3 ≤ ‖T ^ (m + 2)‖ * ‖T‖ ^ (2 * (m - 1)) := by
          calc (‖T‖ ^ m) ^ 3 = ‖T ^ m‖ ^ 3 := by rw [ihm]
            _ ≤ C ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hTm_le 3
            _ = ‖T ^ (m + 2)‖ * ‖T‖ ^ (2 * (m - 1)) := by rw [hC3]; dsimp [A]; ring
        have hexp : (‖T‖ ^ m) ^ 3 = ‖T‖ ^ (m + 2) * ‖T‖ ^ (2 * (m - 1)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
        rw [hexp] at hcube
        exact le_of_mul_le_mul_right hcube (pow_pos hTpos _)

/-- Every `*-paranormal` operator is hereditarily normaloid. -/
theorem IsStarParanormal.isHereditarilyNormaloid {T : H →L[𝕜] H} (hT : T.IsStarParanormal) :
    T.IsHereditarilyNormaloid := fun _ hM_cl hM ↦
  have : CompleteSpace _ := hM_cl.completeSpace_coe
  (hT.restrict hM).isNormaloid

/-- Every `*-paranormal` operator is completely normaloid. -/
theorem IsStarParanormal.isCompletelyNormaloid {T : H →L[𝕜] H} (hT : T.IsStarParanormal) :
    T.IsCompletelyNormaloid :=
  hT.isHereditarilyNormaloid.isCompletelyNormaloid

end StarParanormalNormaloid

section ComplexCompactAndFiniteDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Istrăţescu's normality theorem for compact `*-paranormal` operators**: every compact
`*-paranormal` operator on a complete complex Hilbert space is normal. -/
theorem IsStarParanormal.isStarNormal_of_isCompactOperator {T : H →L[ℂ] H}
    (hT : T.IsStarParanormal) (hc : IsCompactOperator T) : IsStarNormal T :=
  hT.isCompletelyNormaloid.isStarNormal_of_isCompactOperator hc

/-- **Istrăţescu's normality theorem for finite-dimensional `*-paranormal` operators**: every
`*-paranormal` operator on a finite-dimensional complex Hilbert space is normal. -/
theorem IsStarParanormal.isStarNormal_of_finiteDimensional [FiniteDimensional ℂ H]
    {T : H →L[ℂ] H} (hT : T.IsStarParanormal) : IsStarNormal T :=
  hT.isCompletelyNormaloid.isStarNormal_of_finiteDimensional

end ComplexCompactAndFiniteDim

/-! ### Section 3: Weighted Right-Shift Separation Witness on `ℓ²(ℕ, ℂ)` -/

section Witnesses

private noncomputable def starParanormalWeight : ℕ → ℂ
  | 0 => 1
  | 1 => (2 : ℂ)⁻¹
  | _ + 2 => 2

private lemma norm_starParanormalWeight_le_two (n : ℕ) :
    ‖starParanormalWeight n‖ ≤ 2 := by
  rcases n with _ | _ | n
  · simp [starParanormalWeight]
  · simp [starParanormalWeight]; norm_num
  · simp [starParanormalWeight]

private lemma star_starParanormalWeight (n : ℕ) :
    starRingEnd ℂ (starParanormalWeight n) = starParanormalWeight n := by
  rcases n with _ | _ | n
  · simp [starParanormalWeight]
  · simp [starParanormalWeight, map_inv₀, map_ofNat]
  · simp [starParanormalWeight, map_ofNat]

private lemma weight_sq_le_next_two (n : ℕ) :
    ‖starParanormalWeight n‖ ^ 2 ≤
      ‖starParanormalWeight (n + 2)‖ * ‖starParanormalWeight (n + 1)‖ := by
  rcases n with _ | _ | n
  · simp [starParanormalWeight]
  · simp [starParanormalWeight]; norm_num
  · simp [starParanormalWeight]; norm_num

private noncomputable def starParanormalShiftFun (x : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ
  | 0 => 0
  | n + 1 => starParanormalWeight n * x n

private lemma memℓp_starParanormalShiftFun (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (starParanormalShiftFun x) 2 := by
  refine memℓp_gen ?_
  have hx : Summable fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal :=
    (lp.memℓp x).summable (by norm_num)
  have hshift :
      Summable fun n : ℕ ↦ ‖starParanormalShiftFun x (n + 1)‖ ^ (2 : ℝ≥0∞).toReal := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hx.mul_left 4)
    have hp : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [hp, Real.rpow_two, Real.rpow_two, starParanormalShiftFun, norm_mul, mul_pow]
    have hw : ‖starParanormalWeight n‖ ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_starParanormalWeight_le_two n) 2
      norm_num at this
      exact this
    exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  exact (summable_nat_add_iff 1).mp hshift

private noncomputable def starParanormalShiftLinear :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨starParanormalShiftFun x, memℓp_starParanormalShiftFun x⟩
  map_add' x y := by
    ext n
    change starParanormalShiftFun (x + y) n =
      starParanormalShiftFun x n + starParanormalShiftFun y n
    rcases n with _ | n
    · simp [starParanormalShiftFun]
    · simp only [starParanormalShiftFun, lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    ext n
    change starParanormalShiftFun (c • x) n = c * starParanormalShiftFun x n
    rcases n with _ | n
    · simp [starParanormalShiftFun]
    · simp only [starParanormalShiftFun, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      ring

private lemma starParanormalShiftLinear_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    starParanormalShiftLinear x n = starParanormalShiftFun x n := rfl

private lemma norm_starParanormalShiftLinear_le (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖starParanormalShiftLinear x‖ ≤ 2 * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 : ‖starParanormalShiftLinear x‖ ^ 2 =
      ∑' n : ℕ, ‖starParanormalShiftFun x n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp (starParanormalShiftLinear x)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, starParanormalShiftLinear_apply] at h
    exact h
  have h2 : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp x
    simpa using h
  have hs1 : Summable fun n : ℕ ↦ ‖starParanormalShiftFun x n‖ ^ 2 := by
    simpa using (memℓp_starParanormalShiftFun x).summable hp
  have hsx : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
    simpa using (lp.memℓp x).summable hp
  rw [h1, hs1.tsum_eq_zero_add]
  simp only [starParanormalShiftFun, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  have hs_shift : Summable fun n : ℕ ↦ ‖starParanormalWeight n * x n‖ ^ 2 := by
    simpa [starParanormalShiftFun] using (summable_nat_add_iff 1).mpr hs1
  calc ∑' n : ℕ, ‖starParanormalWeight n * x n‖ ^ 2
      ≤ ∑' n : ℕ, 4 * ‖x n‖ ^ 2 := by
        refine hs_shift.tsum_le_tsum (fun n ↦ ?_) (hsx.mul_left 4)
        rw [norm_mul, mul_pow]
        have hw : ‖starParanormalWeight n‖ ^ 2 ≤ 4 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (norm_starParanormalWeight_le_two n) 2
          norm_num at this
          exact this
        exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = 4 * ∑' n : ℕ, ‖x n‖ ^ 2 := tsum_mul_left
    _ = (2 * ‖x‖) ^ 2 := by rw [← h2]; ring

/-- The weighted right shift on `ℓ²(ℕ, ℂ)` with weights `(1, 1/2, 2, 2, ...)`. -/
noncomputable def starParanormalShiftOp :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  starParanormalShiftLinear.mkContinuous 2 norm_starParanormalShiftLinear_le

/-- Coordinate formula for `ContinuousLinearMap.starParanormalShiftOp`. -/
@[simp]
theorem starParanormalShiftOp_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    starParanormalShiftOp x n =
      if n = 0 then 0
      else if n = 1 then x 0
      else if n = 2 then (2 : ℂ)⁻¹ * x 1
      else 2 * x (n - 1) := by
  change starParanormalShiftFun x n = _
  rcases n with _ | _ | _ | n <;> simp [starParanormalShiftFun, starParanormalWeight]

private lemma starParanormalShiftOp_single (n : ℕ) (a : ℂ) :
    starParanormalShiftOp (lp.single 2 n a) =
      lp.single 2 (n + 1) (starParanormalWeight n * a) := by
  ext k
  change starParanormalShiftFun (lp.single 2 n a) k =
    (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) (starParanormalWeight n * a)) k
  rcases k with _ | k
  · rw [starParanormalShiftFun,
      lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) _ (Nat.succ_ne_zero n).symm]
  · by_cases h : k = n
    · subst h
      rw [starParanormalShiftFun,
        lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 2 k a,
        lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 2 (k + 1) (starParanormalWeight k * a)]
    · rw [starParanormalShiftFun,
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 n a h,
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) _ (Nat.add_right_cancel.mt h),
        mul_zero]

private lemma adjoint_starParanormalShiftOp_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    starParanormalShiftOp.adjoint x n = starParanormalWeight n * x (n + 1) := by
  have h1 : starParanormalShiftOp.adjoint x n =
      ⟪lp.single 2 n (1 : ℂ), starParanormalShiftOp.adjoint x⟫_ℂ := by
    rw [lp.inner_single_left]
    simp [RCLike.inner_apply]
  rw [h1, adjoint_inner_right, starParanormalShiftOp_single, mul_one, lp.inner_single_left]
  simp [RCLike.inner_apply, star_starParanormalWeight, mul_comm]

private lemma starParanormalShiftOp_sq_apply_add_three (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (starParanormalShiftOp ^ 2) x (n + 3) =
      starParanormalWeight (n + 2) * (starParanormalWeight (n + 1) * x (n + 1)) := by
  change starParanormalShiftFun (starParanormalShiftOp x) (n + 3) = _
  simp only [starParanormalShiftFun]
  change starParanormalWeight (n + 2) * starParanormalShiftFun x (n + 2) = _
  simp [starParanormalShiftFun]

/-- `starParanormalShiftOp` is `*-paranormal`. -/
theorem isStarParanormal_starParanormalShiftOp :
    starParanormalShiftOp.IsStarParanormal := by
  intro x
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hadj_tsum : ‖starParanormalShiftOp.adjoint x‖ ^ 2 =
      ∑' n : ℕ, ‖starParanormalShiftOp.adjoint x n‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum hp (starParanormalShiftOp.adjoint x)
  have hT2_tsum : ‖(starParanormalShiftOp ^ 2) x‖ ^ 2 =
      ∑' n : ℕ, ‖(starParanormalShiftOp ^ 2) x n‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum hp ((starParanormalShiftOp ^ 2) x)
  have hx_tsum : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum hp x
  have hs_T2 : Summable fun n : ℕ ↦ ‖(starParanormalShiftOp ^ 2) x n‖ ^ 2 := by
    simpa using (lp.memℓp ((starParanormalShiftOp ^ 2) x)).summable hp
  have hs_x : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
    simpa using (lp.memℓp x).summable hp
  have hterm : ∀ n : ℕ, ‖starParanormalShiftOp.adjoint x n‖ ^ 2 ≤
      ‖(starParanormalShiftOp ^ 2) x (n + 3)‖ * ‖x (n + 1)‖ := fun n ↦ by
    rw [adjoint_starParanormalShiftOp_apply, starParanormalShiftOp_sq_apply_add_three,
      norm_mul, norm_mul, norm_mul, mul_pow]
    calc ‖starParanormalWeight n‖ ^ 2 * ‖x (n + 1)‖ ^ 2
        ≤ (‖starParanormalWeight (n + 2)‖ * ‖starParanormalWeight (n + 1)‖) *
            ‖x (n + 1)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (weight_sq_le_next_two n) (sq_nonneg _)
      _ = ‖starParanormalWeight (n + 2)‖ * (‖starParanormalWeight (n + 1)‖ * ‖x (n + 1)‖) *
            ‖x (n + 1)‖ := by ring
  have hfin : ∀ s : Finset ℕ,
      ∑ n ∈ s, ‖starParanormalShiftOp.adjoint x n‖ ^ 2 ≤
        ‖(starParanormalShiftOp ^ 2) x‖ * ‖x‖ := fun s ↦ by
    have hs1 : ∑ n ∈ s, ‖(starParanormalShiftOp ^ 2) x (n + 3)‖ ^ 2 ≤
        ‖(starParanormalShiftOp ^ 2) x‖ ^ 2 := by
      rw [hT2_tsum]
      have hmap : ∑ n ∈ s, ‖(starParanormalShiftOp ^ 2) x (n + 3)‖ ^ 2 =
          ∑ m ∈ s.map ⟨(· + 3), add_left_injective 3⟩,
            ‖(starParanormalShiftOp ^ 2) x m‖ ^ 2 := by
        rw [Finset.sum_map]
        rfl
      rw [hmap]
      exact hs_T2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    have hs2 : ∑ n ∈ s, ‖x (n + 1)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hx_tsum]
      have hmap : ∑ n ∈ s, ‖x (n + 1)‖ ^ 2 =
          ∑ m ∈ s.map ⟨(· + 1), add_left_injective 1⟩, ‖x m‖ ^ 2 := by
        rw [Finset.sum_map]
        rfl
      rw [hmap]
      exact hs_x.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    calc (∑ n ∈ s, ‖starParanormalShiftOp.adjoint x n‖ ^ 2) ^ 2
        ≤ (∑ n ∈ s, ‖(starParanormalShiftOp ^ 2) x (n + 3)‖ * ‖x (n + 1)‖) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.sum_le_sum fun n _ ↦ hterm n) 2
      _ ≤ (∑ n ∈ s, ‖(starParanormalShiftOp ^ 2) x (n + 3)‖ ^ 2) *
            (∑ n ∈ s, ‖x (n + 1)‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq s _ _
      _ ≤ ‖(starParanormalShiftOp ^ 2) x‖ ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      _ = (‖(starParanormalShiftOp ^ 2) x‖ * ‖x‖) ^ 2 := by ring
  rw [hadj_tsum]
  exact Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin

/-- `starParanormalShiftOp` is not paranormal (witnessed at `e₀ = lp.single 2 0 1`). -/
theorem not_isParanormal_starParanormalShiftOp : ¬ starParanormalShiftOp.IsParanormal := by
  intro hp
  let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have h1 : starParanormalShiftOp e0 = lp.single 2 1 (1 : ℂ) := by
    simpa [e0, starParanormalWeight] using starParanormalShiftOp_single 0 1
  have h2 : (starParanormalShiftOp ^ 2) e0 = lp.single 2 2 (2 : ℂ)⁻¹ := by
    change starParanormalShiftOp (starParanormalShiftOp e0) = _
    rw [h1]
    simpa [starParanormalWeight] using starParanormalShiftOp_single 1 1
  have hle := hp e0
  rw [h1, h2, lp.norm_single (by norm_num), lp.norm_single (by norm_num),
    lp.norm_single (by norm_num)] at hle
  norm_num at hle

/-- `starParanormalShiftOp` is not hyponormal. -/
theorem not_isHyponormal_starParanormalShiftOp : ¬ starParanormalShiftOp.IsHyponormal :=
  fun h ↦ not_isParanormal_starParanormalShiftOp h.isParanormal

/-- `starParanormalShiftOp` is not normal (witnessed at `e₀ = lp.single 2 0 1`). -/
theorem not_isStarNormal_starParanormalShiftOp : ¬ IsStarNormal starParanormalShiftOp := by
  intro hN
  let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have h1 : starParanormalShiftOp e0 = lp.single 2 1 (1 : ℂ) := by
    simpa [e0, starParanormalWeight] using starParanormalShiftOp_single 0 1
  have hadj0 : starParanormalShiftOp.adjoint e0 = 0 := by
    ext n
    rw [adjoint_starParanormalShiftOp_apply]
    simp [e0, lp.single_apply]
  have heq := (isStarNormal_iff_norm_eq_adjoint.mp hN) e0
  rw [h1, hadj0, norm_zero, lp.norm_single (by norm_num)] at heq
  norm_num at heq

end Witnesses

end ContinuousLinearMap
