module

public import PaperLib.Analysis.MIsometry.Basic
public import PaperLib.Analysis.NormaloidOperator.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import PaperLib.Analysis.NormaloidOperator.SpectralReduction
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Normal and $p$-Hyponormal Rigidity of $m$-Isometries

This module establishes the algebraic, spectral, and fractional-power rigidity theory of
$m$-isometries, quasi-$m$-isometries, and $p$-hyponormal operators on Hilbert spaces.

1. **Normal defect factorization and algebraic collapse** (over any `[RCLike 𝕜]`): for a normal
   operator `T`, `(T.adjoint ^ k) ∘L (T ^ k) = (T.adjoint ∘L T) ^ k`, so the Agler–Stankus defect
   factors as `aglerDefect m T = (T.adjoint ∘L T - 1) ^ m` and its compression as
   `T.adjoint ∘L aglerDefect m T ∘L T = (T.adjoint ∘L T) * (T.adjoint ∘L T - 1) ^ m`. Using
   self-adjoint nilpotency rigidity (`IsSelfAdjoint.eq_zero_of_pow_eq_zero`), every normal
   $m$-isometry (`1 ≤ m`) collapses to a unitary operator and every normal quasi-$m$-isometry
   (`1 ≤ m`) collapses to a quasi-isometry (`(T.adjoint ∘L T) ^ 2 = T.adjoint ∘L T`). Moreover,
   every quasi-$m$-isometry (`1 ≤ m`) with a normal positive power `T ^ n` (`1 ≤ n`) is itself
   normal (`IsQuasiMIsometry.isStarNormal_of_isStarNormal_pow`).
2. **Complex spectral identities and localization** (`T : H →L[ℂ] H`): for normal `T`, the
   continuous functional calculus yields
   `spectrum ℂ (T.adjoint ∘L T) = (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) '' spectrum ℂ T`. Hence normal
   $m$-isometries have spectrum in `Metric.sphere 0 1` (and `{1}` when `0 ≤ T`), while normal
   quasi-$m$-isometries have spectrum in `{0} ∪ Metric.sphere 0 1` (and `{0, 1}` when `0 ≤ T`).
3. **$p$-hyponormal operators and the Chō–Itoh power-normality theorem** (`T : H →L[ℂ] H`): an
   operator is $p$-hyponormal (`IsPHyponormal p T`) when `0 < p` and
   `(T * star T) ^ p ≤ (star T * T) ^ p`. Combining Löwner–Heinz monotonicity
   (`IsPHyponormal.mono`), the intertwining identity
   `star T * (T * star T) ^ p * T = (star T * T) ^ (p + 1)`, and the tangent-line Hölder–McCarthy
   inequality, every $p$-hyponormal operator is paranormal (`IsPHyponormal.isParanormal`),
   normaloid, preserved by closed reducing subspaces (`IsPHyponormal.restrict_isReducing`), and
   completely normaloid (`IsPHyponormal.isCompletelyNormaloid`). Applying the spectral-annulus root
   theorem yields the Chō–Itoh theorem (`IsPHyponormal.isStarNormal_of_isStarNormal_pow`) and its
   unitary and spectral rigidity corollaries for power-normal $p$-hyponormal $m$-isometries.

## Main declarations

* Normal defect factorization and nilpotency collapse:
  `ContinuousLinearMap.adjoint_pow_comp_pow_of_isStarNormal`,
  `ContinuousLinearMap.aglerDefect_of_isStarNormal`,
  `ContinuousLinearMap.adjoint_comp_aglerDefect_comp_of_isStarNormal`,
  `IsSelfAdjoint.eq_zero_of_pow_eq_zero`, `IsSelfAdjoint.mul_sub_one_pow_eq_zero_iff`,
  `IsSelfAdjoint.mul_sub_one_pow_eq_zero_iff_sq_eq_self`,
  `ContinuousLinearMap.isMIsometry_iff_adjoint_comp_self_eq_one_of_isStarNormal`,
  `ContinuousLinearMap.isMIsometry_iff_isometry_of_isStarNormal`,
  `ContinuousLinearMap.IsMIsometry.mem_unitary_of_isStarNormal`,
  `ContinuousLinearMap.isMIsometry_iff_mem_unitary_of_isStarNormal`,
  `ContinuousLinearMap.IsQuasiMIsometry.sq_adjoint_comp_self_of_isStarNormal`,
  `ContinuousLinearMap.isQuasiMIsometry_iff_sq_adjoint_comp_self_of_isStarNormal`,
  `ContinuousLinearMap.isQuasiMIsometry_iff_isQuasiIsometryOp_of_isStarNormal`,
  `ContinuousLinearMap.IsQuasiMIsometry.isStarNormal_of_isStarNormal_pow`,
  `ContinuousLinearMap.IsMIsometry.isStarNormal_of_isStarNormal_pow`,
  `ContinuousLinearMap.IsMIsometry.mem_unitary_of_isStarNormal_pow`.
* Complex spectral localization: `ContinuousLinearMap.spectrum_adjoint_comp_self_of_isStarNormal`,
  `ContinuousLinearMap.IsMIsometry.spectrum_adjoint_comp_self_subset_one_of_isStarNormal`,
  `ContinuousLinearMap.IsMIsometry.spectrum_subset_circle_of_isStarNormal`,
  `ContinuousLinearMap.IsQuasiMIsometry.spectrum_adjoint_comp_self_subset_zero_one_of_isStarNormal`,
  `ContinuousLinearMap.IsQuasiMIsometry.spectrum_subset_zero_union_circle_of_isStarNormal`,
  `ContinuousLinearMap.IsMIsometry.spectrum_subset_one_of_nonneg`,
  `ContinuousLinearMap.IsQuasiMIsometry.spectrum_subset_zero_one_of_nonneg`,
  `ContinuousLinearMap.isMIsometry_iff_eq_one_of_nonneg`,
  `ContinuousLinearMap.isQuasiMIsometry_iff_sq_eq_self_of_nonneg`.
* $p$-hyponormal operators, Hölder–McCarthy inequalities, and Chō–Itoh power-normality:
  `ContinuousLinearMap.IsPHyponormal`, `ContinuousLinearMap.isPHyponormal_one_iff_isHyponormal`,
  `IsStarNormal.isPHyponormal`, `ContinuousLinearMap.IsPHyponormal.mono`,
  `ContinuousLinearMap.rpow_mul_star_mul_self`, `ContinuousLinearMap.star_mul_rpow_mul_star_mul`,
  `ContinuousLinearMap.re_inner_rpow_le_rpow_re_inner`,
  `ContinuousLinearMap.rpow_re_inner_le_re_inner_rpow`,
  `ContinuousLinearMap.IsPHyponormal.isParanormal`, `ContinuousLinearMap.IsPHyponormal.isNormaloid`,
  `ContinuousLinearMap.IsPHyponormal.restrict_isReducing`,
  `ContinuousLinearMap.IsPHyponormal.isCompletelyNormaloid`,
  `ContinuousLinearMap.IsPHyponormal.isStarNormal_of_isStarNormal_pow`,
  `ContinuousLinearMap.IsPHyponormal.mem_unitary_of_isStarNormal_pow_of_isMIsometry`,
  `ContinuousLinearMap.IsPHyponormal.isQuasiIsometryOp_of_isStarNormal_pow`,
  `ContinuousLinearMap.IsPHyponormal.spectrum_subset_circle_of_isStarNormal_pow`,
  `ContinuousLinearMap.IsPHyponormal.spectrum_subset_zero_circle_of_isStarNormal_pow`.
-/

@[expose] public section

open scoped InnerProductSpace ENNReal NNReal

namespace ContinuousLinearMap

/-! ### Section 1: Normal Defect Factorization and Self-Adjoint Nilpotency Collapse -/

section NormalRigidity

open Polynomial

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- For a normal bounded operator `T`, `(T.adjoint ^ k) ∘L (T ^ k) = (T.adjoint ∘L T) ^ k` for
every `k : ℕ`. -/
theorem adjoint_pow_comp_pow_of_isStarNormal (T : H →L[𝕜] H) [IsStarNormal T] (k : ℕ) :
    (T.adjoint ^ k) ∘L (T ^ k) = (T.adjoint ∘L T) ^ k := by
  have hcomm : Commute T.adjoint T := by
    simpa only [star_eq_adjoint] using IsStarNormal.star_comm_self (x := T)
  exact (hcomm.mul_pow k).symm

/-- Binomial factorization of the Agler–Stankus defect for normal operators:
`aglerDefect m T = (T.adjoint ∘L T - 1) ^ m`. -/
theorem aglerDefect_of_isStarNormal (m : ℕ) (T : H →L[𝕜] H) [IsStarNormal T] :
    aglerDefect m T = (T.adjoint ∘L T - 1) ^ m := by
  induction m with
  | zero => rw [aglerDefect_zero, pow_zero]
  | succ m ih =>
      have hcommT : Commute ((T.adjoint ∘L T - 1) ^ m) T := by
        have hc : Commute (T.adjoint ∘L T) T := (IsStarNormal.isQuasinormal inferInstance).symm
        exact (hc.sub_left (Commute.one_left T)).pow_left m
      rw [aglerDefect_succ, ih]
      change T.adjoint * ((T.adjoint ∘L T - 1) ^ m * T) - (T.adjoint ∘L T - 1) ^ m =
        (T.adjoint ∘L T - 1) ^ (m + 1)
      rw [hcommT.eq, ← mul_assoc, pow_succ', sub_mul, one_mul]; rfl

/-- Compression factorization of the Agler–Stankus defect for normal operators:
`T.adjoint ∘L aglerDefect m T ∘L T = (T.adjoint ∘L T) * (T.adjoint ∘L T - 1) ^ m`. -/
theorem adjoint_comp_aglerDefect_comp_of_isStarNormal (m : ℕ) (T : H →L[𝕜] H) [IsStarNormal T] :
    T.adjoint ∘L aglerDefect m T ∘L T = (T.adjoint ∘L T) * (T.adjoint ∘L T - 1) ^ m := by
  have hcommT : Commute ((T.adjoint ∘L T - 1) ^ m) T := by
    have hc : Commute (T.adjoint ∘L T) T := (IsStarNormal.isQuasinormal inferInstance).symm
    exact (hc.sub_left (Commute.one_left T)).pow_left m
  rw [aglerDefect_of_isStarNormal]
  change T.adjoint * ((T.adjoint ∘L T - 1) ^ m * T) = (T.adjoint ∘L T) * (T.adjoint ∘L T - 1) ^ m
  rw [hcommT.eq, ← mul_assoc]; rfl

/-- Self-adjoint nilpotency rigidity: any self-adjoint bounded operator `S : H →L[𝕜] H` satisfying
`S ^ m = 0` (for any `m : ℕ`) vanishes. -/
theorem _root_.IsSelfAdjoint.eq_zero_of_pow_eq_zero {S : H →L[𝕜] H} (hS : IsSelfAdjoint S)
    {m : ℕ} (hpow : S ^ m = 0) : S = 0 := by
  have hle : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have hpow2 : S ^ 2 ^ m = 0 := by
    rw [← Nat.add_sub_of_le hle, pow_add, hpow, zero_mul]
  have hnorm : ‖S‖ ^ 2 ^ m = 0 := by
    rw [← hS.norm_pow_two_pow m, hpow2, norm_zero]
  exact norm_eq_zero.mp (_root_.eq_zero_of_pow_eq_zero hnorm)

/-- For a self-adjoint operator `A : H →L[𝕜] H` and `1 ≤ m`, `A * (A - 1) ^ m = 0` if and only if
`A * (A - 1) = 0`. -/
theorem _root_.IsSelfAdjoint.mul_sub_one_pow_eq_zero_iff {A : H →L[𝕜] H} (hA : IsSelfAdjoint A)
    {m : ℕ} (hm : 1 ≤ m) : A * (A - 1) ^ m = 0 ↔ A * (A - 1) = 0 := by
  constructor
  · intro h
    set B : H →L[𝕜] H := A * (A - 1)
    have hcomm : Commute A (A - 1) := (Commute.refl A).sub_right (Commute.one_right A)
    have hB_sa : IsSelfAdjoint B :=
      (hA.commute_iff (hA.sub (IsSelfAdjoint.one _))).mp hcomm
    have hBm : B ^ m = 0 := by
      calc B ^ m = A ^ m * (A - 1) ^ m := hcomm.mul_pow m
        _ = (A ^ (m - 1) * A) * (A - 1) ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
        _ = A ^ (m - 1) * (A * (A - 1) ^ m) := mul_assoc _ _ _
        _ = 0 := by rw [h, mul_zero]
    exact hB_sa.eq_zero_of_pow_eq_zero hBm
  · intro h
    calc A * (A - 1) ^ m = A * ((A - 1) * (A - 1) ^ (m - 1)) := by
          rw [← pow_succ', Nat.sub_add_cancel hm]
      _ = (A * (A - 1)) * (A - 1) ^ (m - 1) := (mul_assoc _ _ _).symm
      _ = 0 := by rw [h, zero_mul]

/-- For a self-adjoint operator `A : H →L[𝕜] H` and `1 ≤ m`, `A * (A - 1) ^ m = 0` if and only if
`A` is idempotent (`A ^ 2 = A`). -/
theorem _root_.IsSelfAdjoint.mul_sub_one_pow_eq_zero_iff_sq_eq_self {A : H →L[𝕜] H}
    (hA : IsSelfAdjoint A) {m : ℕ} (hm : 1 ≤ m) :
    A * (A - 1) ^ m = 0 ↔ A ^ 2 = A := by
  rw [hA.mul_sub_one_pow_eq_zero_iff hm, mul_sub, mul_one, ← sq, sub_eq_zero]

/-- A normal operator `T` is an $m$-isometry (`1 ≤ m`) if and only if `T.adjoint ∘L T = 1`. -/
theorem isMIsometry_iff_adjoint_comp_self_eq_one_of_isStarNormal {m : ℕ} (hm : 1 ≤ m)
    (T : H →L[𝕜] H) [IsStarNormal T] :
    IsMIsometry m T ↔ T.adjoint ∘L T = 1 := by
  have hsa : IsSelfAdjoint (T.adjoint ∘L T - 1) :=
    (show IsSelfAdjoint (star T * T) from IsSelfAdjoint.star_mul_self T).sub (IsSelfAdjoint.one _)
  rw [isMIsometry_iff, aglerDefect_of_isStarNormal]
  exact ⟨fun h ↦ sub_eq_zero.mp (hsa.eq_zero_of_pow_eq_zero h),
    fun h ↦ by rw [h, sub_self, zero_pow (by omega)]⟩

/-- A normal operator `T` is an $m$-isometry (`1 ≤ m`) if and only if `T` is an `Isometry`. -/
theorem isMIsometry_iff_isometry_of_isStarNormal {m : ℕ} (hm : 1 ≤ m) (T : H →L[𝕜] H)
    [IsStarNormal T] :
    IsMIsometry m T ↔ Isometry T :=
  (isMIsometry_iff_adjoint_comp_self_eq_one_of_isStarNormal hm T).trans <|
    (isMIsometry_iff_adjoint_comp_self_eq_one_of_isStarNormal le_rfl T).symm.trans
      (isMIsometry_one_iff_isometry T)

/-- Every normal $m$-isometry (`1 ≤ m`) is a unitary operator. -/
theorem IsMIsometry.mem_unitary_of_isStarNormal {m : ℕ} {T : H →L[𝕜] H} (h : IsMIsometry m T)
    (hm : 1 ≤ m) [IsStarNormal T] :
    T ∈ unitary (H →L[𝕜] H) := by
  have h1 : star T * T = 1 := by
    simpa only [star_eq_adjoint, mul_def] using
      (isMIsometry_iff_adjoint_comp_self_eq_one_of_isStarNormal hm T).mp h
  exact Unitary.mem_iff.mpr ⟨h1, by rw [← (IsStarNormal.star_comm_self (x := T)).eq, h1]⟩

/-- A normal operator `T` is an $m$-isometry (`1 ≤ m`) if and only if `T` is unitary. -/
theorem isMIsometry_iff_mem_unitary_of_isStarNormal {m : ℕ} (hm : 1 ≤ m) (T : H →L[𝕜] H)
    [IsStarNormal T] :
    IsMIsometry m T ↔ T ∈ unitary (H →L[𝕜] H) :=
  ⟨fun h ↦ h.mem_unitary_of_isStarNormal hm, fun hu ↦
    (isMIsometry_iff_adjoint_comp_self_eq_one_of_isStarNormal hm T).mpr <| by
      simpa only [star_eq_adjoint, mul_def] using (Unitary.mem_iff.mp hu).1⟩

/-- For any normal quasi-$m$-isometry `T` (for any `m : ℕ`), `T.adjoint ∘L T` is idempotent. -/
theorem IsQuasiMIsometry.sq_adjoint_comp_self_of_isStarNormal {m : ℕ} {T : H →L[𝕜] H}
    [IsStarNormal T] (h : IsQuasiMIsometry m T) :
    (T.adjoint ∘L T) ^ 2 = T.adjoint ∘L T := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [isQuasiMIsometry_iff, aglerDefect_zero] at h
    have h0 : T.adjoint ∘L T = 0 := by simpa only [← mul_def, mul_one, one_mul] using h
    rw [h0, zero_pow two_ne_zero]
  · have hsa : IsSelfAdjoint (T.adjoint ∘L T) := IsSelfAdjoint.star_mul_self T
    rw [isQuasiMIsometry_iff, adjoint_comp_aglerDefect_comp_of_isStarNormal] at h
    exact (hsa.mul_sub_one_pow_eq_zero_iff_sq_eq_self (Nat.one_le_iff_ne_zero.mpr hm0)).mp h

/-- A normal operator `T` is a quasi-$m$-isometry (`1 ≤ m`) if and only if `T.adjoint ∘L T` is
idempotent (`(T.adjoint ∘L T) ^ 2 = T.adjoint ∘L T`). -/
theorem isQuasiMIsometry_iff_sq_adjoint_comp_self_of_isStarNormal {m : ℕ} (hm : 1 ≤ m)
    (T : H →L[𝕜] H) [IsStarNormal T] :
    IsQuasiMIsometry m T ↔ (T.adjoint ∘L T) ^ 2 = T.adjoint ∘L T := by
  have hsa : IsSelfAdjoint (T.adjoint ∘L T) := IsSelfAdjoint.star_mul_self T
  rw [isQuasiMIsometry_iff, adjoint_comp_aglerDefect_comp_of_isStarNormal]
  exact hsa.mul_sub_one_pow_eq_zero_iff_sq_eq_self hm

/-- A normal operator `T` is a quasi-$m$-isometry (`1 ≤ m`) if and only if `T` is a
quasi-isometry (`IsQuasiIsometryOp T`). -/
theorem isQuasiMIsometry_iff_isQuasiIsometryOp_of_isStarNormal {m : ℕ} (hm : 1 ≤ m)
    (T : H →L[𝕜] H) [IsStarNormal T] :
    IsQuasiMIsometry m T ↔ IsQuasiIsometryOp T :=
  (isQuasiMIsometry_iff_sq_adjoint_comp_self_of_isStarNormal hm T).trans <|
    (isQuasiMIsometry_iff_sq_adjoint_comp_self_of_isStarNormal le_rfl T).symm.trans
      (isQuasiIsometryOp_iff_isQuasiMIsometry_one T).symm

private lemma poly_eq_zero_of_forall_nat_eval_eq_zero {Q : ℝ[X]}
    (hQ : ∀ j : ℕ, Q.eval (j : ℝ) = 0) : Q = 0 := by
  by_contra hne
  let s : Finset ℝ := (Finset.range (Q.natDegree + 1)).image (Nat.cast : ℕ → ℝ)
  have hsub : ↑s ⊆ (Q.roots.toFinset : Set ℝ) := by
    intro r hr
    rw [Finset.mem_coe, Finset.mem_image] at hr
    obtain ⟨j, -, rfl⟩ := hr
    exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (IsRoot.def.mpr (hQ j)))
  have hcard : s.card ≤ Q.natDegree :=
    (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le Q.roots |>.trans Q.card_roots')
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
  omega

private lemma eq_zero_of_star_mul_self_eq_zero {X : H →L[𝕜] H} (h : star X * X = 0) : X = 0 := by
  refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
  rw [sq, ← CStarRing.norm_star_mul_self, h, norm_zero]

private lemma norm_sq_eq_re_inner_star_mul_self (S : H →L[𝕜] H) (x : H) :
    ‖S x‖ ^ 2 = RCLike.re ⟪(star S * S) x, x⟫_𝕜 := by
  rw [star_eq_adjoint, mul_def, comp_apply, adjoint_inner_left, inner_self_eq_norm_sq]

/-- Power-normality rigidity for quasi-$m$-isometries: if `1 ≤ m`, `1 ≤ n`, `T ^ n` is normal, and
`T : H →L[𝕜] H` is a quasi-$m$-isometry, then `T` is normal. -/
theorem IsQuasiMIsometry.isStarNormal_of_isStarNormal_pow {m n : ℕ} {T : H →L[𝕜] H}
    (hm : 1 ≤ m) (hn : 1 ≤ n) [IsStarNormal (T ^ n)] (h : IsQuasiMIsometry m T) :
    IsStarNormal T := by
  set N : H →L[𝕜] H := T ^ n
  set A : H →L[𝕜] H := star N * N
  have hA_sa : IsSelfAdjoint A := IsSelfAdjoint.star_mul_self N
  have hN_comm : N * star N = A := (IsStarNormal.star_comm_self (x := N)).symm.eq
  have hA_idem : A * A = A := by
    have hsq := (h.pow hm hn).sq_adjoint_comp_self_of_isStarNormal
    simpa only [N, A, sq, star_eq_adjoint, mul_def] using hsq
  have hA_pow : ∀ j : ℕ, A ^ (j + 1) = A := by
    intro j; induction j with
    | zero => exact pow_one A
    | succ j ih => rw [pow_succ, ih, hA_idem]
  have hnorm_Nj : ∀ (x : H) (j : ℕ), ‖(T ^ (n * (j + 1))) x‖ ^ 2 = RCLike.re ⟪A x, x⟫_𝕜 := by
    intro x j
    have hprod : star (N ^ (j + 1)) * N ^ (j + 1) = A := by
      calc star (N ^ (j + 1)) * N ^ (j + 1)
          = (N.adjoint ^ (j + 1)) ∘L (N ^ (j + 1)) := by rw [star_pow, star_eq_adjoint, mul_def]
        _ = A ^ (j + 1) := adjoint_pow_comp_pow_of_isStarNormal N (j + 1)
        _ = A := hA_pow j
    rw [pow_mul, norm_sq_eq_re_inner_star_mul_self, hprod]
  have hpoly_const : ∀ x : H, ‖T x‖ ^ 2 = RCLike.re ⟪A x, x⟫_𝕜 ∧
      ‖(T ^ 2) x‖ ^ 2 = RCLike.re ⟪A x, x⟫_𝕜 := fun x ↦ by
    obtain ⟨P, -, hPeval⟩ := (isQuasiMIsometry_iff_exists_polynomial hm T).mp h x
    let L : ℝ[X] := C (n : ℝ) * X + C ((n - 1 : ℕ) : ℝ)
    let Q : ℝ[X] := P.comp L - C (RCLike.re ⟪A x, x⟫_𝕜)
    have hQ0 : Q = 0 := poly_eq_zero_of_forall_nat_eval_eq_zero fun j ↦ by
      have hLj : L.eval (j : ℝ) = ((n * j + (n - 1) : ℕ) : ℝ) := by
        simp only [L, eval_add, eval_mul, eval_C, eval_X, Nat.cast_add, Nat.cast_mul]
      have hexp : n * j + (n - 1) + 1 = n * (j + 1) := by
        rw [add_assoc, Nat.sub_add_cancel hn, mul_add, mul_one]
      rw [eval_sub, eval_comp, eval_C, hLj, hPeval, hexp, hnorm_Nj, sub_self]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hPconst : ∀ r : ℝ, P.eval r = RCLike.re ⟪A x, x⟫_𝕜 := fun r ↦ by
      have ht := congr_arg (Polynomial.eval ((r - ((n - 1 : ℕ) : ℝ)) / (n : ℝ))) hQ0
      simp only [Q, L, eval_sub, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_zero] at ht
      rw [mul_div_cancel₀ _ hn_ne, sub_add_cancel] at ht
      exact sub_eq_zero.mp ht
    exact ⟨by simpa only [zero_add, pow_one] using (hPeval 0).symm.trans (hPconst (0 : ℕ)),
      by simpa only [Nat.reduceAdd] using (hPeval 1).symm.trans (hPconst (1 : ℕ))⟩
  have hstarTT : star T * T = A := sub_eq_zero.mp <|
    ((IsSelfAdjoint.star_mul_self T).sub hA_sa).eq_zero_iff_re_inner_self_eq_zero.mpr fun x ↦ by
      rw [sub_apply, inner_sub_left, map_sub, ← norm_sq_eq_re_inner_star_mul_self,
        (hpoly_const x).1, sub_self]
  have hstarTAT : star T * A * T = A := by
    have hsa' : IsSelfAdjoint (star T * A * T) := by
      change star (star T * A * T) = star T * A * T
      simp only [star_mul, star_star, hA_sa.star_eq, mul_assoc]
    refine sub_eq_zero.mp ((hsa'.sub hA_sa).eq_zero_iff_re_inner_self_eq_zero.mpr fun x ↦ ?_)
    have hT2 : RCLike.re ⟪(star T * A * T) x, x⟫_𝕜 = ‖(T ^ 2) x‖ ^ 2 := by
      have h1 : (star T * A * T) x = T.adjoint (A (T x)) := by
        simp only [star_eq_adjoint, mul_def, comp_apply]
      rw [h1, adjoint_inner_left, ← hstarTT, ← norm_sq_eq_re_inner_star_mul_self]
      congr 1
    rw [sub_apply, inner_sub_left, map_sub, hT2, (hpoly_const x).2, sub_self]
  have h1A_idem : (1 - A) * (1 - A) = 1 - A := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, hA_idem]; abel
  have hTA : T * A = T := by
    have hz : T * (1 - A) = 0 := eq_zero_of_star_mul_self_eq_zero <| by
      calc star (T * (1 - A)) * (T * (1 - A))
          = (1 - A) * (star T * T) * (1 - A) := by
            simp only [star_mul, star_sub, star_one, hA_sa.star_eq, mul_assoc]
        _ = (1 - A) * (A - A * A) := by rw [hstarTT, mul_assoc, mul_sub, mul_one]
        _ = 0 := by rw [hA_idem, sub_self, mul_zero]
    rw [mul_sub, mul_one] at hz
    exact (sub_eq_zero.mp hz).symm
  have hAT : A * T = T := by
    have hz : (1 - A) * T = 0 := eq_zero_of_star_mul_self_eq_zero <| by
      calc star ((1 - A) * T) * ((1 - A) * T)
          = star T * ((1 - A) * (1 - A)) * T := by
            simp only [star_mul, star_sub, star_one, hA_sa.star_eq, mul_assoc]
        _ = star T * T - star T * A * T := by
            rw [h1A_idem, mul_sub, mul_one, sub_mul]
        _ = 0 := by rw [hstarTT, hstarTAT, sub_self]
    rw [sub_mul, one_mul] at hz
    exact (sub_eq_zero.mp hz).symm
  have hstarTA : star T * A = star T := by
    simpa only [star_mul, hA_sa.star_eq] using congr_arg star hAT
  have hTTstarN : T * star T * N = N := by
    calc T * star T * N = T * star T * (T * T ^ (n - 1)) := by
          rw [← pow_succ', Nat.sub_add_cancel hn]
      _ = (T * (star T * T)) * T ^ (n - 1) := by simp only [mul_assoc]
      _ = T * T ^ (n - 1) := by rw [hstarTT, hTA]
      _ = N := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have hTTstar : T * star T = A := by
    calc T * star T = T * (star T * A) := by rw [hstarTA]
      _ = (T * star T * N) * star N := by rw [← hN_comm]; simp only [mul_assoc]
      _ = A := by rw [hTTstarN, hN_comm]
  exact ⟨by rw [Commute, SemiconjBy, hstarTT, hTTstar]⟩

/-- Power-normality rigidity for $m$-isometries: if `1 ≤ m`, `1 ≤ n`, `T ^ n` is normal, and
`T : H →L[𝕜] H` is an $m$-isometry, then `T` is normal. -/
theorem IsMIsometry.isStarNormal_of_isStarNormal_pow {m n : ℕ} {T : H →L[𝕜] H}
    (hm : 1 ≤ m) (hn : 1 ≤ n) [IsStarNormal (T ^ n)] (h : IsMIsometry m T) : IsStarNormal T :=
  h.isQuasiMIsometry.isStarNormal_of_isStarNormal_pow hm hn

/-- Every $m$-isometry (`1 ≤ m`) with a normal positive power `T ^ n` (`1 ≤ n`) is unitary. -/
theorem IsMIsometry.mem_unitary_of_isStarNormal_pow {m n : ℕ} {T : H →L[𝕜] H}
    (hm : 1 ≤ m) (hn : 1 ≤ n) [IsStarNormal (T ^ n)] (h : IsMIsometry m T) :
    T ∈ unitary (H →L[𝕜] H) := by
  have := h.isStarNormal_of_isStarNormal_pow hm hn; exact h.mem_unitary_of_isStarNormal hm

end NormalRigidity

/-! ### Section 2: Complex Spectral Identities and Circle Localization -/

section ComplexSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a normal operator `T : H →L[ℂ] H`, the complex spectrum of `T.adjoint ∘L T` is the image of
`spectrum ℂ T` under `z ↦ (‖z‖ ^ 2 : ℂ)`. -/
theorem spectrum_adjoint_comp_self_of_isStarNormal (T : H →L[ℂ] H) [IsStarNormal T] :
    spectrum ℂ (T.adjoint ∘L T) = (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) '' spectrum ℂ T := by
  have hcfc : cfc (fun z : ℂ ↦ star z * z) T = T.adjoint ∘L T := by
    rw [cfc_mul (star ·) (fun z : ℂ ↦ z) T, cfc_star (fun z : ℂ ↦ z) T, cfc_id' ℂ T,
      star_eq_adjoint, mul_def]
  have hfun : (fun z : ℂ ↦ star z * z) = fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ) := funext fun z ↦ by
    rw [mul_comm, RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_pow]
  rw [← hcfc, cfc_map_spectrum (fun z : ℂ ↦ star z * z) T, hfun]

/-- For a normal $m$-isometry `T : H →L[ℂ] H` (for any `m : ℕ`),
`spectrum ℂ (T.adjoint ∘L T) ⊆ {1}`. -/
theorem IsMIsometry.spectrum_adjoint_comp_self_subset_one_of_isStarNormal {m : ℕ}
    {T : H →L[ℂ] H} [IsStarNormal T] (h : IsMIsometry m T) :
    spectrum ℂ (T.adjoint ∘L T) ⊆ {1} := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [isMIsometry_iff, aglerDefect_zero] at h
    have : Subsingleton (H →L[ℂ] H) := subsingleton_of_zero_eq_one h.symm
    simp only [spectrum.of_subsingleton, Set.empty_subset]
  · rw [(isMIsometry_iff_adjoint_comp_self_eq_one_of_isStarNormal
      (Nat.one_le_iff_ne_zero.mpr hm0) T).mp h]
    intro z hz; rw [Set.mem_singleton_iff]; by_contra hne
    have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) (z - 1)) :=
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (algebraMap ℂ (H →L[ℂ] H))
    rw [map_sub, map_one] at hu; exact spectrum.mem_iff.mp hz hu

/-- Every normal $m$-isometry `T : H →L[ℂ] H` (for any `m : ℕ`) has spectrum contained in the unit
circle `Metric.sphere 0 1`. -/
theorem IsMIsometry.spectrum_subset_circle_of_isStarNormal {m : ℕ} {T : H →L[ℂ] H}
    [IsStarNormal T] (h : IsMIsometry m T) : spectrum ℂ T ⊆ Metric.sphere 0 1 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [isMIsometry_iff, aglerDefect_zero] at h
    have : Subsingleton (H →L[ℂ] H) := subsingleton_of_zero_eq_one h.symm
    simp only [spectrum.of_subsingleton, Set.empty_subset]
  · exact spectrum.subset_circle_of_unitary
      (h.mem_unitary_of_isStarNormal (Nat.one_le_iff_ne_zero.mpr hm0))

/-- For a normal quasi-$m$-isometry `T : H →L[ℂ] H` (for any `m : ℕ`),
`spectrum ℂ (T.adjoint ∘L T) ⊆ {0, 1}`. -/
theorem IsQuasiMIsometry.spectrum_adjoint_comp_self_subset_zero_one_of_isStarNormal {m : ℕ}
    {T : H →L[ℂ] H} [IsStarNormal T] (h : IsQuasiMIsometry m T) :
    spectrum ℂ (T.adjoint ∘L T) ⊆ {0, 1} :=
  (show IsIdempotentElem (T.adjoint ∘L T) by
    rw [IsIdempotentElem, ← sq]; exact h.sq_adjoint_comp_self_of_isStarNormal).spectrum_subset ℂ

/-- Every normal quasi-$m$-isometry `T : H →L[ℂ] H` (for any `m : ℕ`) has spectrum contained in
`{0} ∪ Metric.sphere 0 1`. -/
theorem IsQuasiMIsometry.spectrum_subset_zero_union_circle_of_isStarNormal {m : ℕ}
    {T : H →L[ℂ] H} [IsStarNormal T] (h : IsQuasiMIsometry m T) :
    spectrum ℂ T ⊆ {0} ∪ Metric.sphere 0 1 := fun z hz ↦ by
  have hmem : ((‖z‖ ^ 2 : ℝ) : ℂ) ∈ spectrum ℂ (T.adjoint ∘L T) := by
    rw [spectrum_adjoint_comp_self_of_isStarNormal]; exact ⟨z, hz, rfl⟩
  have h01 := h.spectrum_adjoint_comp_self_subset_zero_one_of_isStarNormal hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero,
    Complex.ofReal_eq_one] at h01
  rcases h01 with h0 | h1
  · exact Or.inl (Set.mem_singleton_iff.mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))
  · exact Or.inr (mem_sphere_zero_iff_norm.mpr
      ((sq_eq_one_iff.mp h1).resolve_right (by linarith [norm_nonneg z])))

private lemma eq_ofReal_and_nonneg_of_nonneg_mem_spectrum {T : H →L[ℂ] H} (hT : 0 ≤ T) {z : ℂ}
    (hz : z ∈ spectrum ℂ T) : z = (z.re : ℂ) ∧ 0 ≤ z.re := by
  have hsa : IsSelfAdjoint T := IsSelfAdjoint.of_nonneg hT
  have hrmem : z.re ∈ spectrum ℝ T := hsa.spectrumRestricts.apply_mem hz
  exact ⟨hsa.mem_spectrum_eq_re hz, spectrum_nonneg_of_nonneg hT hrmem⟩

/-- Every nonnegative (`0 ≤ T`) $m$-isometry `T : H →L[ℂ] H` (for any `m : ℕ`) has spectrum
contained in `{1}`. -/
theorem IsMIsometry.spectrum_subset_one_of_nonneg {m : ℕ} {T : H →L[ℂ] H} (hT : 0 ≤ T)
    (h : IsMIsometry m T) :
    spectrum ℂ T ⊆ {1} := by
  have : IsStarNormal T := (IsSelfAdjoint.of_nonneg hT).isStarNormal
  intro z hz
  obtain ⟨hzre, hnonneg⟩ := eq_ofReal_and_nonneg_of_nonneg_mem_spectrum hT hz
  have hnorm : ‖z‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (h.spectrum_subset_circle_of_isStarNormal hz)
  rw [hzre, Complex.norm_real, Real.norm_of_nonneg hnonneg] at hnorm
  rw [Set.mem_singleton_iff, hzre, hnorm, Complex.ofReal_one]

/-- Every nonnegative (`0 ≤ T`) quasi-$m$-isometry `T : H →L[ℂ] H` (for any `m : ℕ`) has spectrum
contained in `{0, 1}`. -/
theorem IsQuasiMIsometry.spectrum_subset_zero_one_of_nonneg {m : ℕ} {T : H →L[ℂ] H} (hT : 0 ≤ T)
    (h : IsQuasiMIsometry m T) :
    spectrum ℂ T ⊆ {0, 1} := by
  have : IsStarNormal T := (IsSelfAdjoint.of_nonneg hT).isStarNormal
  intro z hz
  obtain ⟨hzre, hnonneg⟩ := eq_ofReal_and_nonneg_of_nonneg_mem_spectrum hT hz
  rcases h.spectrum_subset_zero_union_circle_of_isStarNormal hz with hz0 | hzs
  · exact Or.inl (Set.mem_singleton_iff.mp hz0)
  · have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hzs
    rw [hzre, Complex.norm_real, Real.norm_of_nonneg hnonneg] at hnorm
    exact Or.inr (Set.mem_singleton_iff.mpr (by rw [hzre, hnorm, Complex.ofReal_one]))

/-- A nonnegative operator `T : H →L[ℂ] H` (`0 ≤ T`) is an $m$-isometry (`1 ≤ m`) if and only if
`T = 1`. -/
theorem isMIsometry_iff_eq_one_of_nonneg {m : ℕ} (hm : 1 ≤ m) {T : H →L[ℂ] H} (hT : 0 ≤ T) :
    IsMIsometry m T ↔ T = 1 := by
  have hsa : IsSelfAdjoint T := IsSelfAdjoint.of_nonneg hT
  have : IsStarNormal T := hsa.isStarNormal
  rw [isMIsometry_iff_adjoint_comp_self_eq_one_of_isStarNormal hm T]
  constructor
  · intro hsq
    have hT2 : T ^ 2 = 1 := by
      rw [sq, mul_def]
      rwa [← star_eq_adjoint, hsa.star_eq] at hsq
    simpa only [CFC.sqrt_one] using congr_arg CFC.sqrt hT2 |>.symm.trans (CFC.sqrt_sq T hT) |>.symm
  · rintro rfl
    rw [adjoint_one, ← mul_def, one_mul]

/-- A nonnegative operator `T : H →L[ℂ] H` (`0 ≤ T`) is a quasi-$m$-isometry (`1 ≤ m`) if and only
if `T` is idempotent (`T ^ 2 = T`). -/
theorem isQuasiMIsometry_iff_sq_eq_self_of_nonneg {m : ℕ} (hm : 1 ≤ m) {T : H →L[ℂ] H}
    (hT : 0 ≤ T) :
    IsQuasiMIsometry m T ↔ T ^ 2 = T := by
  have hsa : IsSelfAdjoint T := IsSelfAdjoint.of_nonneg hT
  have : IsStarNormal T := hsa.isStarNormal
  rw [isQuasiMIsometry_iff_sq_adjoint_comp_self_of_isStarNormal hm T]
  have hTT : T.adjoint ∘L T = T ^ 2 := by
    rw [← star_eq_adjoint, hsa.star_eq, ← mul_def, sq]
  rw [hTT]
  refine ⟨fun h4 ↦ ?_, fun h2 ↦ by rw [h2, h2]⟩
  have h2_nn : 0 ≤ T ^ 2 := by rw [sq]; nth_rw 1 [← hsa.star_eq]; exact star_mul_self_nonneg T
  exact (CFC.sq_eq_sq_iff (T ^ 2) T h2_nn hT).mp h4

end ComplexSpectrum

/-! ### Section 3: $p$-Hyponormal Operators, Hölder–McCarthy, and Chō–Itoh Power-Normality -/

section OrderHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma re_inner_le_re_inner_of_le {A B : H →L[ℂ] H} (hab : A ≤ B) (x : H) :
    (⟪A x, x⟫_ℂ).re ≤ (⟪B x, x⟫_ℂ).re := by
  have hpos : 0 ≤ (⟪(B - A) x, x⟫_ℂ).re := (le_def.mp hab).re_inner_nonneg_left x
  rw [sub_apply, inner_sub_left, Complex.sub_re] at hpos
  linarith

private lemma re_inner_nonneg_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) (x : H) :
    0 ≤ (⟪A x, x⟫_ℂ).re :=
  (nonneg_iff_isPositive.mp hA).re_inner_nonneg_left x

end OrderHelpers

section PHyponormalAndChoItoh

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded operator `T : H →L[ℂ] H` is *$p$-hyponormal* if `0 < p` and
`(T * star T) ^ p ≤ (star T * T) ^ p` in the Loewner partial order. -/
def IsPHyponormal (p : ℝ) (T : H →L[ℂ] H) : Prop :=
  0 < p ∧ (T * star T) ^ p ≤ (star T * T) ^ p

/-- Definitional unfolding lemma for `IsPHyponormal`. -/
theorem isPHyponormal_def (p : ℝ) (T : H →L[ℂ] H) :
    IsPHyponormal p T = (0 < p ∧ (T * star T) ^ p ≤ (star T * T) ^ p) := rfl

@[simp, grind =]
theorem isPHyponormal_iff (p : ℝ) (T : H →L[ℂ] H) :
    IsPHyponormal p T ↔ 0 < p ∧ (T * star T) ^ p ≤ (star T * T) ^ p := Iff.rfl

/-- An operator `T : H →L[ℂ] H` is $1$-hyponormal if and only if it is hyponormal
(`IsHyponormal T`). -/
theorem isPHyponormal_one_iff_isHyponormal (T : H →L[ℂ] H) :
    IsPHyponormal 1 T ↔ T.IsHyponormal := by
  rw [isPHyponormal_iff, isHyponormal_iff, and_iff_right zero_lt_one,
    CFC.rpow_one _ (mul_star_self_nonneg T), CFC.rpow_one _ (star_mul_self_nonneg T),
    star_eq_adjoint]

end PHyponormalAndChoItoh

end ContinuousLinearMap

namespace IsStarNormal

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every normal operator `T : H →L[ℂ] H` is $p$-hyponormal for every `0 < p`. -/
theorem isPHyponormal {p : ℝ} {T : H →L[ℂ] H} (hT : IsStarNormal T)
    (hp : 0 < p) :
    IsPHyponormal p T :=
  ⟨hp, by rw [hT.star_comm_self.eq]⟩

end IsStarNormal

namespace ContinuousLinearMap

section PHyponormalAndChoItoh

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Löwner–Heinz monotonicity of $p$-hyponormality**: if `0 < q ≤ p` and `T` is $p$-hyponormal,
then `T` is $q$-hyponormal. -/
theorem IsPHyponormal.mono {p q : ℝ} {T : H →L[ℂ] H} (hq : 0 < q) (hqp : q ≤ p)
    (h : IsPHyponormal p T) :
    IsPHyponormal q T := by
  obtain ⟨hp, hle⟩ := h
  refine ⟨hq, ?_⟩
  have hr : q / p ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hq.le hp.le, (div_le_one hp).mpr hqp⟩
  have hmon := CFC.rpow_le_rpow hr hle
  rwa [CFC.rpow_rpow_of_exponent_nonneg _ p (q / p) hp.le hr.1 (mul_star_self_nonneg T),
    CFC.rpow_rpow_of_exponent_nonneg _ p (q / p) hp.le hr.1 (star_mul_self_nonneg T),
    mul_div_cancel₀ q hp.ne'] at hmon

private lemma cfc_real_comp_clm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {A : H₂ →L[ℂ] H₂} {B : H₁ →L[ℂ] H₁} {S : H₁ →L[ℂ] H₂}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hinter : A ∘L S = S ∘L B) {f : ℝ → ℝ} (hf : Continuous f) :
    cfc f A ∘L S = S ∘L cfc f B := by
  open scoped ContinuousFunctionalCalculus in
  let s : Set ℝ := spectrum ℝ A ∪ spectrum ℝ B
  have hs_cpct : IsCompact s :=
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) A).union
      (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) B)
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hs_cpct
  let φ : C(s, ℝ) →⋆ₐ[ℝ] (H₂ →L[ℂ] H₂) := cfcHomSuperset hA Set.subset_union_left
  let ψ : C(s, ℝ) →⋆ₐ[ℝ] (H₁ →L[ℂ] H₁) := cfcHomSuperset hB Set.subset_union_right
  have hφ_cont : Continuous φ := cfcHomSuperset_continuous hA Set.subset_union_left
  have hψ_cont : Continuous ψ := cfcHomSuperset_continuous hB Set.subset_union_right
  have hpost : Continuous fun X : H₂ →L[ℂ] H₂ ↦ X ∘L S :=
    ((ContinuousLinearMap.compL ℂ H₁ H₂ H₂).flip S).continuous
  have hpre : Continuous fun Y : H₁ →L[ℂ] H₁ ↦ S ∘L Y :=
    (ContinuousLinearMap.compL ℂ H₁ H₁ H₂ S).continuous
  have hind : ∀ g : C(s, ℝ), φ g ∘L S = S ∘L ψ g := fun g ↦ by
    induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
        have hφr : φ (.const s r) = r • (1 : H₂ →L[ℂ] H₂) := by
          change φ (algebraMap ℝ C(s, ℝ) r) = _
          rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
        have hψr : ψ (.const s r) = r • (1 : H₁ →L[ℂ] H₁) := by
          change ψ (algebraMap ℝ C(s, ℝ) r) = _
          rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
        rw [hφr, hψr, smul_comp, comp_smul, one_def, one_def, id_comp, comp_id]
    | id =>
        rw [show φ (.restrict s (.id ℝ)) = A from cfcHomSuperset_id hA Set.subset_union_left,
          show ψ (.restrict s (.id ℝ)) = B from cfcHomSuperset_id hB Set.subset_union_right]
        exact hinter
    | star_id =>
        rw [star_trivial,
          show φ (.restrict s (.id ℝ)) = A from cfcHomSuperset_id hA Set.subset_union_left,
          show ψ (.restrict s (.id ℝ)) = B from cfcHomSuperset_id hB Set.subset_union_right]
        exact hinter
    | add g₁ g₂ h₁ h₂ =>
        rw [map_add, map_add, add_comp, comp_add, h₁, h₂]
    | mul g₁ g₂ h₁ h₂ =>
        rw [map_mul, map_mul, mul_def, mul_def, comp_assoc, h₂, ← comp_assoc, h₁, comp_assoc]
    | frequently g hg =>
        exact hg.mem_of_closed
          (isClosed_eq (hpost.comp hφ_cont) (hpre.comp hψ_cont))
  let F : C(ℝ, ℝ) := ⟨f, hf⟩
  have hFA : cfc f A = φ (F.restrict s) := by
    rw [cfc_apply f A hA hf.continuousOn]; rfl
  have hFB : cfc f B = ψ (F.restrict s) := by
    rw [cfc_apply f B hB hf.continuousOn]; rfl
  rw [hFA, hFB]
  exact hind (F.restrict s)

/-- Intertwining of nonnegative real operator powers: for `0 ≤ p`,
`(T * star T) ^ p * T = T * (star T * T) ^ p`. -/
theorem rpow_mul_star_mul_self (T : H →L[ℂ] H) {p : ℝ} (hp : 0 ≤ p) :
    (T * star T) ^ p * T = T * (star T * T) ^ p := by
  rw [CFC.rpow_eq_cfc_real (mul_star_self_nonneg T),
    CFC.rpow_eq_cfc_real (star_mul_self_nonneg T)]
  exact cfc_real_comp_clm (IsSelfAdjoint.mul_star_self T) (IsSelfAdjoint.star_mul_self T)
    (mul_assoc T (star T) T) (Real.continuous_rpow_const hp)

/-- Compression identity for positive real operator powers (`0 < p`):
`star T * (T * star T) ^ p * T = (star T * T) ^ (p + 1)`. -/
theorem star_mul_rpow_mul_star_mul (T : H →L[ℂ] H) {p : ℝ} (hp : 0 < p) :
    star T * (T * star T) ^ p * T = (star T * T) ^ (p + 1) := by
  let q : ℝ≥0 := ⟨p, hp.le⟩
  have hq : 0 < q := hp
  have h1q : 0 < (1 : ℝ≥0) + q := add_pos zero_lt_one hq
  calc star T * (T * star T) ^ p * T
      = star T * ((T * star T) ^ p * T) := mul_assoc _ _ _
    _ = star T * (T * (star T * T) ^ p) := by rw [rpow_mul_star_mul_self T hp.le]
    _ = (star T * T) * (star T * T) ^ p := (mul_assoc _ _ _).symm
    _ = (star T * T) ^ (1 : ℝ≥0) * (star T * T) ^ q := by
          rw [CFC.nnrpow_one _ (star_mul_self_nonneg T), CFC.nnrpow_eq_rpow hq]; rfl
    _ = (star T * T) ^ ((1 : ℝ≥0) + q) := (CFC.nnrpow_add zero_lt_one hq).symm
    _ = (star T * T) ^ (p + 1) := by
          rw [CFC.nnrpow_eq_rpow h1q]; exact congr_arg _ (add_comm (1 : ℝ) p)

private lemma scalar_rpow_le_tangent {r t t₀ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ht : 0 ≤ t) (ht₀ : 0 < t₀) :
    t ^ r ≤ (r * t₀ ^ (r - 1)) * t + (1 - r) * t₀ ^ r := by
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hr0 (sub_nonneg.mpr hr1) ht ht₀.le
    (add_sub_cancel r 1)
  have hpos : 0 < t₀ ^ (r - 1) := Real.rpow_pos_of_pos ht₀ (r - 1)
  have hmul := mul_le_mul_of_nonneg_right hamgm hpos.le
  have hlhs : t ^ r * t₀ ^ (1 - r) * t₀ ^ (r - 1) = t ^ r := by
    rw [mul_assoc, ← Real.rpow_add ht₀, show (1 - r) + (r - 1) = 0 by ring,
      Real.rpow_zero, mul_one]
  have hrhs : (r * t + (1 - r) * t₀) * t₀ ^ (r - 1) =
      (r * t₀ ^ (r - 1)) * t + (1 - r) * t₀ ^ r := by
    calc (r * t + (1 - r) * t₀) * t₀ ^ (r - 1)
        = (r * t₀ ^ (r - 1)) * t + (1 - r) * (t₀ ^ (1 : ℝ) * t₀ ^ (r - 1)) := by
          rw [Real.rpow_one]; ring
      _ = (r * t₀ ^ (r - 1)) * t + (1 - r) * t₀ ^ r := by
          rw [← Real.rpow_add ht₀, show (1 : ℝ) + (r - 1) = r by ring]
  linarith

/-- **Hölder–McCarthy inequality (`0 < r ≤ 1`)**: for a positive operator `A : H →L[ℂ] H` (`0 ≤ A`),
`0 < r ≤ 1`, and a unit vector `x : H` (`‖x‖ = 1`),
`(⟪(A ^ r) x, x⟫_ℂ).re ≤ ((⟪A x, x⟫_ℂ).re) ^ r`. -/
theorem re_inner_rpow_le_rpow_re_inner {A : H →L[ℂ] H} (hA : 0 ≤ A) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) {x : H} (hx : ‖x‖ = 1) :
    (⟪(A ^ r) x, x⟫_ℂ).re ≤ ((⟪A x, x⟫_ℂ).re) ^ r := by
  have hA_sa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  have htangent : ∀ t₀ : ℝ, 0 < t₀ →
      (⟪(A ^ r) x, x⟫_ℂ).re ≤ (r * t₀ ^ (r - 1)) * (⟪A x, x⟫_ℂ).re + (1 - r) * t₀ ^ r := by
    intro t₀ ht₀
    set a : ℝ := r * t₀ ^ (r - 1)
    set b : ℝ := (1 - r) * t₀ ^ r
    have hop_le : A ^ r ≤ a • A + algebraMap ℝ (H →L[ℂ] H) b := by
      rw [CFC.rpow_eq_cfc_real hA]
      have hlin : cfc (fun t : ℝ ↦ a * t + b) A = a • A + algebraMap ℝ (H →L[ℂ] H) b := by
        rw [cfc_add_const b (fun t : ℝ ↦ a * t) A, cfc_const_mul_id a A hA_sa]
      rw [← hlin]
      exact cfc_mono fun t ht ↦
        scalar_rpow_le_tangent hr0.le hr1 (spectrum_nonneg_of_nonneg hA ht) ht₀
    have hre := re_inner_le_re_inner_of_le hop_le x
    have hrhs : (⟪(a • A + algebraMap ℝ (H →L[ℂ] H) b) x, x⟫_ℂ).re =
        a * (⟪A x, x⟫_ℂ).re + b := by
      have happly : (a • A + algebraMap ℝ (H →L[ℂ] H) b) x = (a : ℂ) • A x + (b : ℂ) • x := by
        rw [Algebra.algebraMap_eq_smul_one, add_apply, ← algebraMap_smul ℂ a A,
          ← algebraMap_smul ℂ b (1 : H →L[ℂ] H), smul_apply, smul_apply, one_apply_eq_self]
        rfl
      rw [happly, inner_add_left, Complex.add_re, inner_smul_left, inner_smul_left,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, hx, one_pow, mul_one]
    rwa [hrhs] at hre
  have hAx_nn : 0 ≤ (⟪A x, x⟫_ℂ).re := re_inner_nonneg_of_nonneg hA x
  rcases eq_or_lt_of_le hAx_nn with hAx0 | hAx_pos
  · rw [← hAx0, Real.zero_rpow hr0.ne']
    by_contra! hc_pos
    set c : ℝ := (⟪(A ^ r) x, x⟫_ℂ).re
    set t₀ : ℝ := (c / 2) ^ (1 / r)
    have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (half_pos hc_pos) _
    have ht₀_r : t₀ ^ r = c / 2 := by
      rw [← Real.rpow_mul (half_pos hc_pos).le, one_div_mul_cancel hr0.ne', Real.rpow_one]
    have hbnd := htangent t₀ ht₀_pos
    rw [← hAx0, mul_zero, zero_add, ht₀_r] at hbnd
    have h1r : (1 - r) * (c / 2) ≤ c / 2 := by nlinarith
    linarith
  · set t₀ : ℝ := (⟪A x, x⟫_ℂ).re
    have hbnd := htangent t₀ hAx_pos
    have hsimp : (r * t₀ ^ (r - 1)) * t₀ + (1 - r) * t₀ ^ r = t₀ ^ r := by
      calc (r * t₀ ^ (r - 1)) * t₀ + (1 - r) * t₀ ^ r
          = r * (t₀ ^ (r - 1) * t₀ ^ (1 : ℝ)) + (1 - r) * t₀ ^ r := by rw [Real.rpow_one]; ring
        _ = r * t₀ ^ r + (1 - r) * t₀ ^ r := by
          rw [← Real.rpow_add hAx_pos, show r - 1 + 1 = r by ring]
        _ = t₀ ^ r := by ring
    rwa [hsimp] at hbnd

/-- **Hölder–McCarthy inequality (`1 ≤ s`)**: for a positive operator `A : H →L[ℂ] H` (`0 ≤ A`),
`1 ≤ s`, and a unit vector `x : H` (`‖x‖ = 1`),
`((⟪A x, x⟫_ℂ).re) ^ s ≤ (⟪(A ^ s) x, x⟫_ℂ).re`. -/
theorem rpow_re_inner_le_re_inner_rpow {A : H →L[ℂ] H} (hA : 0 ≤ A) {s : ℝ} (hs : 1 ≤ s)
    {x : H} (hx : ‖x‖ = 1) :
    ((⟪A x, x⟫_ℂ).re) ^ s ≤ (⟪(A ^ s) x, x⟫_ℂ).re := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hr0 : 0 < 1 / s := one_div_pos.mpr hs_pos
  have hr1 : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
  have hAs_nn : 0 ≤ A ^ s := CFC.rpow_nonneg
  have hinv : (A ^ s) ^ (1 / s) = A := by
    rw [CFC.rpow_rpow_of_exponent_nonneg A s (1 / s) hs_pos.le hr0.le hA,
      mul_one_div_cancel hs_pos.ne', CFC.rpow_one A hA]
  have hle := re_inner_rpow_le_rpow_re_inner hAs_nn hr0 hr1 hx
  rw [hinv] at hle
  have hpow := Real.rpow_le_rpow (re_inner_nonneg_of_nonneg hA x) hle hs_pos.le
  rwa [← Real.rpow_mul (re_inner_nonneg_of_nonneg hAs_nn x), one_div_mul_cancel hs_pos.ne',
    Real.rpow_one] at hpow

/-- **Ando–Chō–Itoh paranormality theorem**: every $p$-hyponormal operator `T : H →L[ℂ] H` is
paranormal (`‖T x‖ ^ 2 ≤ ‖(T ^ 2) x‖ * ‖x‖` for all `x : H`). -/
theorem IsPHyponormal.isParanormal {p : ℝ} {T : H →L[ℂ] H} (h : IsPHyponormal p T) :
    T.IsParanormal := by
  set q : ℝ := min p 1
  have hq : 0 < q := lt_min h.1 zero_lt_one
  have hq1 : q ≤ 1 := min_le_right p 1
  have hTq : IsPHyponormal q T := h.mono hq (min_le_left p 1)
  set B : H →L[ℂ] H := star T * T
  have hB_nn : 0 ≤ B := star_mul_self_nonneg T
  have hB_quad : ∀ v : H, (⟪B v, v⟫_ℂ).re = ‖T v‖ ^ 2 := fun v ↦
    (norm_sq_eq_re_inner_star_mul_self T v).symm
  have hunit : ∀ u : H, ‖u‖ = 1 → 0 < ‖T u‖ → ‖T u‖ ^ 2 ≤ ‖(T ^ 2) u‖ := fun u hu hTu ↦ by
    set y : H := ((‖T u‖⁻¹ : ℝ) : ℂ) • T u
    have hy : ‖y‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hTu.le),
        inv_mul_cancel₀ hTu.ne']
    have hupper : (⟪(B ^ q) y, y⟫_ℂ).re ≤ (‖T y‖ ^ 2) ^ q := by
      simpa only [hB_quad] using re_inner_rpow_le_rpow_re_inner hB_nn hq hq1 hy
    have hy_expand : (⟪(B ^ q) y, y⟫_ℂ).re = (⟪(B ^ q) (T u), T u⟫_ℂ).re / ‖T u‖ ^ 2 := by
      simp only [y, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      ring
    have hqhyp_step : (⟪(B ^ (q + 1)) u, u⟫_ℂ).re ≤ (⟪(B ^ q) (T u), T u⟫_ℂ).re := by
      have h1 := re_inner_le_re_inner_of_le hTq.2 (T u)
      have h2 : ⟪((T * star T) ^ q) (T u), T u⟫_ℂ = ⟪(B ^ (q + 1)) u, u⟫_ℂ := by
        rw [← star_mul_rpow_mul_star_mul T hq]
        change ⟪((T * star T) ^ q) (T u), T u⟫_ℂ =
          ⟪T.adjoint (((T * star T) ^ q) (T u)), u⟫_ℂ
        rw [adjoint_inner_left]
      rwa [h2] at h1
    have hlower : (‖T u‖ ^ 2) ^ (q + 1) ≤ (⟪(B ^ (q + 1)) u, u⟫_ℂ).re := by
      simpa only [hB_quad] using rpow_re_inner_le_re_inner_rpow hB_nn (by linarith) hu
    have hTu_sq_pos : 0 < ‖T u‖ ^ 2 := sq_pos_of_pos hTu
    have hchain_q : (‖T u‖ ^ 2) ^ q ≤ (‖T y‖ ^ 2) ^ q := by
      have hprod : (‖T u‖ ^ 2) ^ q * ‖T u‖ ^ 2 ≤ (⟪(B ^ q) (T u), T u⟫_ℂ).re := by
        rw [← Real.rpow_add_one hTu_sq_pos.ne']
        exact hlower.trans hqhyp_step
      exact ((le_div_iff₀ hTu_sq_pos).mpr hprod).trans (hy_expand.symm.trans_le hupper)
    have hsq_le : ‖T u‖ ^ 2 ≤ ‖T y‖ ^ 2 :=
      (Real.rpow_le_rpow_iff (sq_nonneg _) (sq_nonneg _) hq).mp hchain_q
    have hnorm_le : ‖T u‖ ≤ ‖T y‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
    have hTy : ‖T u‖ * ‖T y‖ = ‖(T ^ 2) u‖ := by
      have hTy_eq : T y = ((‖T u‖⁻¹ : ℝ) : ℂ) • (T ^ 2) u := by
        simp only [y, map_smul, sq, mul_def, comp_apply]
      rw [hTy_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hTu.le),
        ← mul_assoc, mul_inv_cancel₀ hTu.ne', one_mul]
    calc ‖T u‖ ^ 2 = ‖T u‖ * ‖T u‖ := sq _
      _ ≤ ‖T u‖ * ‖T y‖ := mul_le_mul_of_nonneg_left hnorm_le hTu.le
      _ = ‖(T ^ 2) u‖ := hTy
  intro x
  by_cases hTx : ‖T x‖ = 0
  · rw [hTx, zero_pow two_ne_zero]; positivity
  · have hTx_pos : 0 < ‖T x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTx)
    have hx_ne : x ≠ 0 := fun hx0 ↦ hTx (by simp only [hx0, map_zero, norm_zero])
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    set u : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']
    have hTu_eq : ‖T u‖ = ‖T x‖ / ‖x‖ := by
      rw [show T u = ((‖x‖⁻¹ : ℝ) : ℂ) • T x from map_smul T _ x, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), div_eq_inv_mul]
    have hT2u_eq : ‖(T ^ 2) u‖ = ‖(T ^ 2) x‖ / ‖x‖ := by
      rw [show (T ^ 2) u = ((‖x‖⁻¹ : ℝ) : ℂ) • (T ^ 2) x from map_smul (T ^ 2) _ x, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), div_eq_inv_mul]
    have hineq := hunit u hu (hTu_eq.symm ▸ div_pos hTx_pos hx_pos)
    rw [hTu_eq, hT2u_eq, div_pow, div_le_iff₀ (sq_pos_of_pos hx_pos)] at hineq
    calc ‖T x‖ ^ 2 ≤ ‖(T ^ 2) x‖ / ‖x‖ * ‖x‖ ^ 2 := hineq
      _ = ‖(T ^ 2) x‖ * ‖x‖ := by field_simp [hx_pos.ne']

/-- Every $p$-hyponormal operator `T : H →L[ℂ] H` is normaloid (`‖T ^ k‖ = ‖T‖ ^ k` for `k ≥ 1`). -/
theorem IsPHyponormal.isNormaloid {p : ℝ} {T : H →L[ℂ] H} (h : IsPHyponormal p T) :
    T.IsNormaloid :=
  (h.isParanormal.isKParanormal le_rfl).isNormaloid

private lemma isPHyponormal_of_intertwine {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {p : ℝ} {T : H₂ →L[ℂ] H₂} {S : H₁ →L[ℂ] H₁} {ι : H₁ →L[ℂ] H₂}
    (h : IsPHyponormal p T) (hι_inner : ∀ x y : H₁, ⟪ι x, ι y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hTι : T ∘L ι = ι ∘L S) (hTadj_ι : T.adjoint ∘L ι = ι ∘L S.adjoint) :
    IsPHyponormal p S := by
  obtain ⟨hp, hle⟩ := h
  refine ⟨hp, ?_⟩
  have hA_inter : (T * star T) ∘L ι = ι ∘L (S * star S) := by
    simp only [star_eq_adjoint, mul_def]
    rw [comp_assoc, hTadj_ι, ← comp_assoc, hTι, comp_assoc]
  have hB_inter : (star T * T) ∘L ι = ι ∘L (star S * S) := by
    simp only [star_eq_adjoint, mul_def]
    rw [comp_assoc, hTι, ← comp_assoc, hTadj_ι, comp_assoc]
  have hAp : ((T * star T) ^ p) ∘L ι = ι ∘L ((S * star S) ^ p) := by
    rw [CFC.rpow_eq_cfc_real (mul_star_self_nonneg T),
      CFC.rpow_eq_cfc_real (mul_star_self_nonneg S)]
    exact cfc_real_comp_clm (IsSelfAdjoint.mul_star_self T) (IsSelfAdjoint.mul_star_self S)
      hA_inter (Real.continuous_rpow_const hp.le)
  have hBp : ((star T * T) ^ p) ∘L ι = ι ∘L ((star S * S) ^ p) := by
    rw [CFC.rpow_eq_cfc_real (star_mul_self_nonneg T),
      CFC.rpow_eq_cfc_real (star_mul_self_nonneg S)]
    exact cfc_real_comp_clm (IsSelfAdjoint.star_mul_self T) (IsSelfAdjoint.star_mul_self S)
      hB_inter (Real.continuous_rpow_const hp.le)
  rw [le_def, isPositive_iff']
  refine ⟨(IsSelfAdjoint.of_nonneg CFC.rpow_nonneg).sub
    (IsSelfAdjoint.of_nonneg CFC.rpow_nonneg), fun y ↦ ?_⟩
  have hinner : ⟪((star S * S) ^ p - (S * star S) ^ p) y, y⟫_ℂ =
      ⟪((star T * T) ^ p - (T * star T) ^ p) (ι y), ι y⟫_ℂ := by
    rw [← hι_inner, sub_apply, map_sub, sub_apply,
      ← comp_apply ι ((star S * S) ^ p) y, ← hBp, comp_apply,
      ← comp_apply ι ((S * star S) ^ p) y, ← hAp, comp_apply]
  rw [hinner]
  exact (le_def.mp hle).inner_nonneg_left (ι y)

/-- Reducing-subspace heredity of $p$-hyponormality: if `T : H →L[ℂ] H` is $p$-hyponormal and
`M : Submodule ℂ H` is a complete reducing subspace for `T`, then `T.restrict hM.mapsTo` is
$p$-hyponormal. -/
theorem IsPHyponormal.restrict_isReducing {p : ℝ} {T : H →L[ℂ] H} (h : IsPHyponormal p T)
    {M : Submodule ℂ H} [CompleteSpace M] (hM : M.IsReducing (T : Module.End ℂ H)) :
    IsPHyponormal p (T.restrict hM.mapsTo) := by
  have hM_adj : ∀ x ∈ M, T.adjoint x ∈ M :=
    fun _ hx ↦ (isReducing_iff_mem_invtSubmodule_adjoint.mp hM).2 hx
  refine isPHyponormal_of_intertwine (ι := M.subtypeL) h (fun _ _ ↦ rfl) (by ext; rfl) ?_
  rw [adjoint_restrict hM.mapsTo hM_adj]; ext; rfl

/-- Every $p$-hyponormal operator `T : H →L[ℂ] H` is completely normaloid. -/
theorem IsPHyponormal.isCompletelyNormaloid {p : ℝ} {T : H →L[ℂ] H} (h : IsPHyponormal p T) :
    T.IsCompletelyNormaloid := fun M hM_cl hM ↦ by
  have : CompleteSpace M := hM_cl.completeSpace_coe
  exact (h.restrict_isReducing hM).isNormaloid

/-- **Chō–Itoh power-normality theorem**: if `T : H →L[ℂ] H` is $p$-hyponormal and `T ^ n` is
normal for some `1 ≤ n`, then `T` is normal. -/
theorem IsPHyponormal.isStarNormal_of_isStarNormal_pow {p : ℝ} {n : ℕ} {T : H →L[ℂ] H}
    (h : IsPHyponormal p T) (hn : 1 ≤ n) [IsStarNormal (T ^ n)] : IsStarNormal T :=
  h.isCompletelyNormaloid.isStarNormal_of_isStarNormal_pow hn

/-- Unitary rigidity of power-normal $p$-hyponormal $m$-isometries: if `T : H →L[ℂ] H` is
$p$-hyponormal, `T ^ n` is normal (`1 ≤ n`), and `T` is an $m$-isometry (`1 ≤ m`), then `T` is
unitary. -/
theorem IsPHyponormal.mem_unitary_of_isStarNormal_pow_of_isMIsometry {p : ℝ} {n m : ℕ}
    {T : H →L[ℂ] H} (h : IsPHyponormal p T) (hn : 1 ≤ n) [IsStarNormal (T ^ n)]
    (hm : 1 ≤ m) (hmT : IsMIsometry m T) : T ∈ unitary (H →L[ℂ] H) := by
  have := h.isStarNormal_of_isStarNormal_pow hn
  exact hmT.mem_unitary_of_isStarNormal hm

/-- Quasi-isometry collapse for power-normal $p$-hyponormal quasi-$m$-isometries: if `T : H →L[ℂ] H`
is $p$-hyponormal, `T ^ n` is normal (`1 ≤ n`), and `T` is a quasi-$m$-isometry (`1 ≤ m`), then
`T` is a quasi-isometry. -/
theorem IsPHyponormal.isQuasiIsometryOp_of_isStarNormal_pow {p : ℝ} {n m : ℕ}
    {T : H →L[ℂ] H} (h : IsPHyponormal p T) (hn : 1 ≤ n) [IsStarNormal (T ^ n)]
    (hm : 1 ≤ m) (hmT : IsQuasiMIsometry m T) : IsQuasiIsometryOp T := by
  have := h.isStarNormal_of_isStarNormal_pow hn
  exact (isQuasiMIsometry_iff_isQuasiIsometryOp_of_isStarNormal hm T).mp hmT

/-- Spectral circle localization for power-normal $p$-hyponormal $m$-isometries (for any
`m : ℕ`). -/
theorem IsPHyponormal.spectrum_subset_circle_of_isStarNormal_pow {p : ℝ} {n m : ℕ}
    {T : H →L[ℂ] H} (h : IsPHyponormal p T) (hn : 1 ≤ n) [IsStarNormal (T ^ n)]
    (hmT : IsMIsometry m T) : spectrum ℂ T ⊆ Metric.sphere 0 1 := by
  have := h.isStarNormal_of_isStarNormal_pow hn
  exact hmT.spectrum_subset_circle_of_isStarNormal

/-- Spectral `{0} ∪ Metric.sphere 0 1` localization for power-normal $p$-hyponormal
quasi-$m$-isometries (for any `m : ℕ`). -/
theorem IsPHyponormal.spectrum_subset_zero_circle_of_isStarNormal_pow {p : ℝ} {n m : ℕ}
    {T : H →L[ℂ] H} (h : IsPHyponormal p T) (hn : 1 ≤ n) [IsStarNormal (T ^ n)]
    (hmT : IsQuasiMIsometry m T) : spectrum ℂ T ⊆ {0} ∪ Metric.sphere 0 1 := by
  have := h.isStarNormal_of_isStarNormal_pow hn
  exact hmT.spectrum_subset_zero_union_circle_of_isStarNormal

end PHyponormalAndChoItoh

end ContinuousLinearMap
