module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Data.Nat.Choose.Sum

/-!
# Boolean Sums of Bounded Linear Operators and Berens–Butzer Saturation Theory

This module develops Banach-space Boolean sum operators `ContinuousLinearMap.booleanSum`
($\oplus^r T := I - (I - T)^r$) and Berens–Butzer operator saturation theory in `NormedSpace`
(`favardClass`, `IsInvariantClass`, `IsEventuallyInvariantClass`, `IsSaturatedWithOrder`,
`IsNondegenerateSaturatedWithOrder`, $\Theta$-invariance, an abstract multiplier saturation
criterion, boundary-mode obstruction at $j = 0$, and nontrivial examples on `ℝ × ℝ`).

## Main declarations

* `ContinuousLinearMap.booleanSum`, `ContinuousLinearMap.booleanSum_def`,
  `ContinuousLinearMap.booleanSum_apply`, `ContinuousLinearMap.booleanSum_zero`,
  `ContinuousLinearMap.booleanSum_one`, `ContinuousLinearMap.booleanSum_id`,
  `ContinuousLinearMap.booleanSum_zero_op`, `ContinuousLinearMap.booleanSum_apply_sub_self`,
  `ContinuousLinearMap.booleanSum_succ_apply_sub_self`,
  `ContinuousLinearMap.booleanSum_eq_neg_sum`, `ContinuousLinearMap.booleanSum_apply_eq_neg_sum`,
  `ContinuousLinearMap.commute_booleanSum`, `ContinuousLinearMap.commute_booleanSum_booleanSum`,
  `ContinuousLinearMap.booleanSum_apply_mem_of_forall_mem`,
  `ContinuousLinearMap.comp_booleanSum_of_comp_eq_smul`,
  `ContinuousLinearMap.apply_booleanSum_of_comp_eq_smul`,
  `ContinuousLinearMap.norm_booleanSum_le_sub_one`, `ContinuousLinearMap.norm_booleanSum_le`,
  `ContinuousLinearMap.norm_booleanSum_le_two_pow`,
  `ContinuousLinearMap.norm_booleanSum_apply_le_two_pow`,
  `ContinuousLinearMap.norm_booleanSum_apply_sub_self_le_two_pow`.
* `NormedSpace.IsInvariantClass`, `NormedSpace.isInvariantClass_def`,
  `NormedSpace.isInvariantClass_iff`, `NormedSpace.IsEventuallyInvariantClass`,
  `NormedSpace.isEventuallyInvariantClass_def`, `NormedSpace.isEventuallyInvariantClass_iff`,
  `NormedSpace.favardClass`, `NormedSpace.favardClass_def`, `NormedSpace.mem_favardClass_iff`,
  `NormedSpace.favardClass_congr_isTheta`, `NormedSpace.IsSaturatedWithOrder`,
  `NormedSpace.isSaturatedWithOrder_def`, `NormedSpace.isSaturatedWithOrder_iff`,
  `NormedSpace.isSaturatedWithOrder_iff_favardClass`,
  `NormedSpace.isSaturatedWithOrder_congr_isTheta`,
  `NormedSpace.IsNondegenerateSaturatedWithOrder`,
  `NormedSpace.isNondegenerateSaturatedWithOrder_def`,
  `NormedSpace.isNondegenerateSaturatedWithOrder_iff`,
  `NormedSpace.isNondegenerateSaturatedWithOrder_congr_isTheta`.
* `NormedSpace.proj_eq_zero_of_isLittleO_multiplier`,
  `NormedSpace.apply_eq_self_of_isLittleO_multiplier`,
  `NormedSpace.isSaturatedWithOrder_of_multiplier`,
  `NormedSpace.isInvariantClass_of_multiplier`,
  `NormedSpace.isEventuallyInvariantClass_of_multiplier`,
  `NormedSpace.isNondegenerateSaturatedWithOrder_of_multiplier`,
  `NormedSpace.not_tendsto_nonzero_at_zero_of_multiplier_zero_eq_one`,
  `NormedSpace.proj_zero_eq_zero_of_tendsto_nonzero_at_zero`,
  `NormedSpace.exists_nontrivial_isNondegenerateSaturatedWithOrder`,
  `NormedSpace.exists_nontrivial_not_isSaturatedWithOrder`.
-/

public section

open Filter Set
open scoped Topology Asymptotics

/-! ### Boolean Sums of Continuous Linear Endomorphisms -/

namespace ContinuousLinearMap

section Algebraic

variable {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [Module 𝕜 E]

/-- The `r`-th Boolean sum of a continuous linear endomorphism `T : E →L[𝕜] E`, defined by
`⊕^r T = I - (I - T)^r`. -/
@[expose]
def booleanSum (T : E →L[𝕜] E) (r : ℕ) : E →L[𝕜] E :=
  ContinuousLinearMap.id 𝕜 E - (ContinuousLinearMap.id 𝕜 E - T) ^ r

/-- Definitional formula for `ContinuousLinearMap.booleanSum`. -/
theorem booleanSum_def (T : E →L[𝕜] E) (r : ℕ) :
    T.booleanSum r = ContinuousLinearMap.id 𝕜 E - (ContinuousLinearMap.id 𝕜 E - T) ^ r := rfl

@[simp, grind =]
theorem booleanSum_apply (T : E →L[𝕜] E) (r : ℕ) (x : E) :
    T.booleanSum r x = x - ((ContinuousLinearMap.id 𝕜 E - T) ^ r) x := by
  simp [booleanSum_def]

@[simp, grind =]
theorem booleanSum_zero (T : E →L[𝕜] E) : T.booleanSum 0 = 0 := by
  simp [booleanSum_def, one_def]

@[simp, grind =]
theorem booleanSum_one (T : E →L[𝕜] E) : T.booleanSum 1 = T := by
  simp [booleanSum_def]

@[simp, grind =]
theorem booleanSum_id {r : ℕ} (hr : 1 ≤ r) :
    (ContinuousLinearMap.id 𝕜 E).booleanSum r = ContinuousLinearMap.id 𝕜 E := by
  rw [booleanSum_def, sub_self, zero_pow (Nat.ne_of_gt hr), sub_zero]

@[simp, grind =]
theorem booleanSum_zero_op (r : ℕ) : (0 : E →L[𝕜] E).booleanSum r = 0 := by
  rw [booleanSum_def, sub_zero, ← one_def, one_pow, sub_self]

/-- The approximation error of the `r`-th Boolean sum is `-((I - T)^r) x`. -/
theorem booleanSum_apply_sub_self (T : E →L[𝕜] E) (r : ℕ) (x : E) :
    T.booleanSum r x - x = -((ContinuousLinearMap.id 𝕜 E - T) ^ r) x := by
  simp [booleanSum_apply]

/-- Recursive error identity `⊕^(r+1) T x - x = (I - T) (⊕^r T x - x)`. -/
theorem booleanSum_succ_apply_sub_self (T : E →L[𝕜] E) (r : ℕ) (x : E) :
    T.booleanSum (r + 1) x - x = (ContinuousLinearMap.id 𝕜 E - T) (T.booleanSum r x - x) := by
  rw [booleanSum_apply_sub_self, booleanSum_apply_sub_self, pow_succ', mul_def, comp_apply, map_neg]

/-- Commutation is preserved by taking Boolean sums on the right. -/
theorem commute_booleanSum {S T : E →L[𝕜] E} (hST : Commute S T) (r : ℕ) :
    Commute S (T.booleanSum r) := by
  rw [booleanSum_def, ← one_def]
  exact (Commute.one_right S).sub_right (((Commute.one_right S).sub_right hST).pow_right r)

/-- Boolean sums of commuting continuous linear endomorphisms commute. -/
theorem commute_booleanSum_booleanSum {S T : E →L[𝕜] E} (hST : Commute S T) (u v : ℕ) :
    Commute (S.booleanSum u) (T.booleanSum v) :=
  commute_booleanSum (commute_booleanSum hST.symm u).symm v

end Algebraic

section BinomialAndRange

variable {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]

/-- Binomial expansion of the `r`-th Boolean sum:
`⊕^r T = - ∑ i ∈ Finset.Icc 1 r, ((-1 : 𝕜)^i * (r.choose i : 𝕜)) • T^i`. -/
theorem booleanSum_eq_neg_sum (T : E →L[𝕜] E) (r : ℕ) :
    T.booleanSum r = - ∑ i ∈ Finset.Icc 1 r, ((-1 : 𝕜) ^ i * (r.choose i : 𝕜)) • T ^ i := by
  rw [booleanSum_def, ← one_def]
  have hsub : (1 : E →L[𝕜] E) - T = -T + 1 := by abel
  rw [hsub, (Commute.one_right (-T)).add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  rw [show (1 : E →L[𝕜] E) -
      (∑ k ∈ Finset.range r, (-T) ^ (k + 1) * (r.choose (k + 1) : E →L[𝕜] E) + 1) =
      - ∑ k ∈ Finset.range r, (-T) ^ (k + 1) * (r.choose (k + 1) : E →L[𝕜] E) by abel]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le k),
      Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
      by have := Finset.mem_Icc.mp hi; omega⟩)
    fun k _ ↦ ?_
  rw [show (-T) ^ (k + 1) = ((-1 : 𝕜) ^ (k + 1)) • T ^ (k + 1) by rw [← neg_one_smul 𝕜 T, smul_pow],
    mul_comm, ← nsmul_eq_mul, smul_assoc]
  ext x; simp [nsmul_eq_mul]

/-- Pointwise binomial expansion of the `r`-th Boolean sum. -/
theorem booleanSum_apply_eq_neg_sum (T : E →L[𝕜] E) (r : ℕ) (x : E) :
    T.booleanSum r x = - ∑ i ∈ Finset.Icc 1 r, ((-1 : 𝕜) ^ i * (r.choose i : 𝕜)) • (T ^ i) x := by
  rw [booleanSum_eq_neg_sum]; simp

/-- If `T` maps `E` into a submodule `N`, then `T.booleanSum r` maps `E` into `N` for every
`r : ℕ`. -/
theorem booleanSum_apply_mem_of_forall_mem {T : E →L[𝕜] E} {N : Submodule 𝕜 E}
    (hT : ∀ x, T x ∈ N) (r : ℕ) (x : E) :
    T.booleanSum r x ∈ N := by
  rw [booleanSum_apply_eq_neg_sum]
  refine N.neg_mem (N.sum_mem fun i hi ↦ N.smul_mem _ ?_)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).1
  rw [pow_succ', mul_def, comp_apply]; exact hT _

end BinomialAndRange

section Intertwining

variable {𝕜 E F : Type*} [CommRing 𝕜] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜 F]
  [ContinuousConstSMul 𝕜 F]

/-- Intertwining eigenvalue formula: if `P.comp T = c • P`, then
`P.comp (T.booleanSum r) = (1 - (1 - c)^r) • P`. -/
theorem comp_booleanSum_of_comp_eq_smul
    {P : E →L[𝕜] F} {T : E →L[𝕜] E} {c : 𝕜} (hPT : P.comp T = c • P) (r : ℕ) :
    P.comp (T.booleanSum r) = (1 - (1 - c) ^ r) • P := by
  have hpow : ∀ n : ℕ, P.comp ((ContinuousLinearMap.id 𝕜 E - T) ^ n) = (1 - c) ^ n • P := by
    intro n; induction n with
    | zero => simp [one_def]
    | succ n ih =>
      rw [pow_succ, mul_def, ← comp_assoc, ih, smul_comp, comp_sub, comp_id, hPT,
        show P - c • P = (1 - c) • P by rw [sub_smul, one_smul], smul_smul, pow_succ]
  rw [booleanSum_def, comp_sub, comp_id, hpow, sub_smul, one_smul]

/-- Pointwise multiplier formula: if `∀ x, P (T x) = c • P x`, then
`P (T.booleanSum r x) = (1 - (1 - c)^r) • P x`. -/
theorem apply_booleanSum_of_comp_eq_smul
    {P : E →L[𝕜] F} {T : E →L[𝕜] E} {c : 𝕜} (hPT : ∀ x, P (T x) = c • P x) (r : ℕ) (x : E) :
    P (T.booleanSum r x) = (1 - (1 - c) ^ r) • P x := by
  have hcomp : P.comp T = c • P := by ext y; exact hPT y
  simpa using congrFun (congrArg DFunLike.coe (comp_booleanSum_of_comp_eq_smul hcomp r)) x

end Intertwining

section NormBounds

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Operator-norm bound for Boolean sums of `T` with `‖T‖ ≤ C`:
`‖T.booleanSum r‖ ≤ (1 + C)^r - 1` (valid for every `r : ℕ`). -/
theorem norm_booleanSum_le_sub_one {T : E →L[𝕜] E} {C : ℝ} (hT : ‖T‖ ≤ C) (r : ℕ) :
    ‖T.booleanSum r‖ ≤ (1 + C) ^ r - 1 := by
  rw [booleanSum_eq_neg_sum, norm_neg]
  calc
    ‖∑ i ∈ Finset.Icc 1 r, ((-1 : 𝕜) ^ i * (r.choose i : 𝕜)) • T ^ i‖
      ≤ ∑ i ∈ Finset.Icc 1 r, ‖((-1 : 𝕜) ^ i * (r.choose i : 𝕜)) • T ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.Icc 1 r, (r.choose i : ℝ) * C ^ i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hchoose : ‖(r.choose i : 𝕜)‖ ≤ (r.choose i : ℝ) := by
        simpa [nsmul_eq_mul, mul_one, norm_one] using
          (norm_nsmul_le (n := r.choose i) (a := (1 : 𝕜)))
      have hpow : ‖T ^ i‖ ≤ C ^ i :=
        (norm_pow_le' T (Finset.mem_Icc.mp hi).1).trans (pow_le_pow_left₀ (norm_nonneg T) hT i)
      exact mul_le_mul hchoose hpow (norm_nonneg _) (Nat.cast_nonneg _)
    _ = (1 + C) ^ r - 1 := by
      have hbin : (1 + C) ^ r = ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * C ^ i := by
        rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hbin, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, add_sub_cancel_right]
      refine Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          have := (Finset.mem_Icc.mp hi₁).1; have := (Finset.mem_Icc.mp hi₂).1; omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le k),
          Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩, by omega⟩)
        (fun i hi ↦ by have := (Finset.mem_Icc.mp hi).1; rw [show i - 1 + 1 = i by omega])

/-- General operator-norm bound `‖T.booleanSum r‖ ≤ (1 + C)^r` for `‖T‖ ≤ C`
(valid for all `r : ℕ`). -/
theorem norm_booleanSum_le {T : E →L[𝕜] E} {C : ℝ} (hT : ‖T‖ ≤ C) (r : ℕ) :
    ‖T.booleanSum r‖ ≤ (1 + C) ^ r :=
  (norm_booleanSum_le_sub_one hT r).trans (by linarith)

/-- Contraction norm bound: if `‖T‖ ≤ 1`, then `‖T.booleanSum r‖ ≤ 2^r`. -/
theorem norm_booleanSum_le_two_pow {T : E →L[𝕜] E} (hT : ‖T‖ ≤ 1) (r : ℕ) :
    ‖T.booleanSum r‖ ≤ 2 ^ r := by
  simpa [one_add_one_eq_two] using norm_booleanSum_le hT r

/-- Pointwise contraction norm bound: if `‖T‖ ≤ 1`, then `‖T.booleanSum r x‖ ≤ 2^r * ‖x‖`. -/
theorem norm_booleanSum_apply_le_two_pow {T : E →L[𝕜] E} (hT : ‖T‖ ≤ 1) (r : ℕ) (x : E) :
    ‖T.booleanSum r x‖ ≤ 2 ^ r * ‖x‖ :=
  ((T.booleanSum r).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_booleanSum_le_two_pow hT r) (norm_nonneg x))

/-- Pointwise contraction error bound: if `‖T‖ ≤ 1`, then `‖T.booleanSum r x - x‖ ≤ 2^r * ‖x‖`. -/
theorem norm_booleanSum_apply_sub_self_le_two_pow {T : E →L[𝕜] E} (hT : ‖T‖ ≤ 1) (r : ℕ) (x : E) :
    ‖T.booleanSum r x - x‖ ≤ 2 ^ r * ‖x‖ := by
  rw [booleanSum_apply_sub_self, norm_neg]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [one_def]
  · have hid : ‖ContinuousLinearMap.id 𝕜 E - T‖ ≤ 2 :=
      (norm_sub_le _ _).trans ((add_le_add norm_id_le hT).trans_eq one_add_one_eq_two)
    have hpow : ‖(ContinuousLinearMap.id 𝕜 E - T) ^ r‖ ≤ 2 ^ r :=
      (norm_pow_le' _ hr).trans (pow_le_pow_left₀ (norm_nonneg _) hid r)
    exact (((ContinuousLinearMap.id 𝕜 E - T) ^ r).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg x))

end NormBounds

end ContinuousLinearMap

/-! ### Berens–Butzer Operator Saturation Theory -/

namespace NormedSpace

section InvariantDefs

variable {ι E : Type*}

/-- Exact invariant class predicate: `F` is the invariant class of `I : ι → E → E` if an element
is fixed by every `I ρ` if and only if it belongs to `F`. -/
@[expose]
def IsInvariantClass (I : ι → E → E) (F : Set E) : Prop :=
  ∀ f, (∀ ρ, I ρ f = f) ↔ f ∈ F

/-- Definitional formula for `NormedSpace.IsInvariantClass`. -/
theorem isInvariantClass_def (I : ι → E → E) (F : Set E) :
    IsInvariantClass I F ↔ ∀ f, (∀ ρ, I ρ f = f) ↔ f ∈ F := Iff.rfl

/-- Equivalence characterization of `NormedSpace.IsInvariantClass`. -/
theorem isInvariantClass_iff {I : ι → E → E} {F : Set E} :
    IsInvariantClass I F ↔ ∀ f, (∀ ρ, I ρ f = f) ↔ f ∈ F := Iff.rfl

/-- Eventual invariant class predicate along a filter `l`: `f` is eventually fixed by `I ρ` along
`l` if and only if `f ∈ F`. -/
@[expose]
def IsEventuallyInvariantClass (I : ι → E → E) (l : Filter ι) (F : Set E) : Prop :=
  ∀ f, (∀ᶠ ρ in l, I ρ f = f) ↔ f ∈ F

/-- Definitional formula for `NormedSpace.IsEventuallyInvariantClass`. -/
theorem isEventuallyInvariantClass_def (I : ι → E → E) (l : Filter ι) (F : Set E) :
    IsEventuallyInvariantClass I l F ↔ ∀ f, (∀ᶠ ρ in l, I ρ f = f) ↔ f ∈ F := Iff.rfl

/-- Equivalence characterization of `NormedSpace.IsEventuallyInvariantClass`. -/
theorem isEventuallyInvariantClass_iff {I : ι → E → E} {l : Filter ι} {F : Set E} :
    IsEventuallyInvariantClass I l F ↔ ∀ f, (∀ᶠ ρ in l, I ρ f = f) ↔ f ∈ F := Iff.rfl

end InvariantDefs

section SaturationDefs

variable {ι E : Type*} [SeminormedAddCommGroup E]

/-- The Favard (saturation) class of `I : ι → E → E` along a filter `l` with order `φ : ι → ℝ`:
the set of elements `f : E` satisfying `I ρ f - f = O(φ ρ)` along `l`. -/
@[expose]
def favardClass (I : ι → E → E) (l : Filter ι) (φ : ι → ℝ) : Set E :=
  {f | (fun ρ ↦ I ρ f - f) =O[l] φ}

/-- Definitional formula for `NormedSpace.favardClass`. -/
theorem favardClass_def (I : ι → E → E) (l : Filter ι) (φ : ι → ℝ) :
    favardClass I l φ = {f | (fun ρ ↦ I ρ f - f) =O[l] φ} := rfl

@[simp, grind =]
theorem mem_favardClass_iff {I : ι → E → E} {l : Filter ι} {φ : ι → ℝ} {f : E} :
    f ∈ favardClass I l φ ↔ (fun ρ ↦ I ρ f - f) =O[l] φ := Iff.rfl

/-- Berens–Butzer saturation predicate: `I : ι → E → E` is saturated along `l` with order `φ` and
saturation class `K` if (i) `I ρ f - f = o(φ ρ)` forces `∀ ρ, I ρ f = f`, and
(ii) `I ρ f - f = O(φ ρ)` if and only if `f ∈ K`. -/
@[expose]
def IsSaturatedWithOrder (I : ι → E → E) (l : Filter ι) (φ : ι → ℝ) (K : Set E) : Prop :=
  (∀ f, (fun ρ ↦ I ρ f - f) =o[l] φ → ∀ ρ, I ρ f = f) ∧
  (∀ f, (fun ρ ↦ I ρ f - f) =O[l] φ ↔ f ∈ K)

/-- Definitional formula for `NormedSpace.IsSaturatedWithOrder`. -/
theorem isSaturatedWithOrder_def (I : ι → E → E) (l : Filter ι) (φ : ι → ℝ) (K : Set E) :
    IsSaturatedWithOrder I l φ K ↔
      (∀ f, (fun ρ ↦ I ρ f - f) =o[l] φ → ∀ ρ, I ρ f = f) ∧
      (∀ f, (fun ρ ↦ I ρ f - f) =O[l] φ ↔ f ∈ K) := Iff.rfl

/-- Equivalence characterization of `NormedSpace.IsSaturatedWithOrder`. -/
theorem isSaturatedWithOrder_iff {I : ι → E → E} {l : Filter ι} {φ : ι → ℝ} {K : Set E} :
    IsSaturatedWithOrder I l φ K ↔
      (∀ f, (fun ρ ↦ I ρ f - f) =o[l] φ → ∀ ρ, I ρ f = f) ∧
      (∀ f, (fun ρ ↦ I ρ f - f) =O[l] φ ↔ f ∈ K) := Iff.rfl

/-- Characterization of `IsSaturatedWithOrder` in terms of `favardClass`. -/
theorem isSaturatedWithOrder_iff_favardClass {I : ι → E → E} {l : Filter ι} {φ : ι → ℝ}
    {K : Set E} :
    IsSaturatedWithOrder I l φ K ↔
      (∀ f, (fun ρ ↦ I ρ f - f) =o[l] φ → ∀ ρ, I ρ f = f) ∧ K = favardClass I l φ :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Set.ext fun f ↦ (h2 f).symm⟩, fun ⟨h1, hK⟩ ↦ hK ▸ ⟨h1, fun _ ↦ Iff.rfl⟩⟩

/-- Nondegenerate Berens–Butzer saturation: `I` is saturated with order `φ` and class `K`, and
there exists a non-invariant element `f ∈ K` attaining the optimal order `O(φ)`. -/
@[expose]
def IsNondegenerateSaturatedWithOrder (I : ι → E → E) (l : Filter ι) (φ : ι → ℝ)
    (K : Set E) : Prop :=
  IsSaturatedWithOrder I l φ K ∧ ∃ f ∈ K, ¬ ∀ ρ, I ρ f = f

/-- Definitional formula for `NormedSpace.IsNondegenerateSaturatedWithOrder`. -/
theorem isNondegenerateSaturatedWithOrder_def (I : ι → E → E) (l : Filter ι) (φ : ι → ℝ)
    (K : Set E) :
    IsNondegenerateSaturatedWithOrder I l φ K ↔
      IsSaturatedWithOrder I l φ K ∧ ∃ f ∈ K, ¬ ∀ ρ, I ρ f = f := Iff.rfl

/-- Equivalence characterization of `NormedSpace.IsNondegenerateSaturatedWithOrder`. -/
theorem isNondegenerateSaturatedWithOrder_iff {I : ι → E → E} {l : Filter ι} {φ : ι → ℝ}
    {K : Set E} :
    IsNondegenerateSaturatedWithOrder I l φ K ↔
      IsSaturatedWithOrder I l φ K ∧ ∃ f ∈ K, ¬ ∀ ρ, I ρ f = f := Iff.rfl

/-- Invariance of `favardClass` under `Θ`-equivalence of order functions. -/
theorem favardClass_congr_isTheta {I : ι → E → E} {l : Filter ι} {φ ψ : ι → ℝ}
    (hφψ : φ =Θ[l] ψ) : favardClass I l φ = favardClass I l ψ :=
  Set.ext fun _ ↦ hφψ.isBigO_congr_right

/-- Invariance of `IsSaturatedWithOrder` under `Θ`-equivalence of order functions. -/
theorem isSaturatedWithOrder_congr_isTheta {I : ι → E → E} {l : Filter ι} {φ ψ : ι → ℝ}
    {K : Set E} (hφψ : φ =Θ[l] ψ) :
    IsSaturatedWithOrder I l φ K ↔ IsSaturatedWithOrder I l ψ K := by
  simp only [isSaturatedWithOrder_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun f hf ↦ h1 f (hφψ.isLittleO_congr_right.mpr hf),
      fun f ↦ hφψ.isBigO_congr_right.symm.trans (h2 f)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun f hf ↦ h1 f (hφψ.isLittleO_congr_right.mp hf),
      fun f ↦ hφψ.isBigO_congr_right.trans (h2 f)⟩⟩

/-- Invariance of `IsNondegenerateSaturatedWithOrder` under `Θ`-equivalence of order functions. -/
theorem isNondegenerateSaturatedWithOrder_congr_isTheta {I : ι → E → E} {l : Filter ι}
    {φ ψ : ι → ℝ} {K : Set E} (hφψ : φ =Θ[l] ψ) :
    IsNondegenerateSaturatedWithOrder I l φ K ↔ IsNondegenerateSaturatedWithOrder I l ψ K := by
  simp only [isNondegenerateSaturatedWithOrder_iff, isSaturatedWithOrder_congr_isTheta hφψ]

end SaturationDefs

/-! ### Abstract Multiplier Saturation Criterion -/

section MultiplierSaturation

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `P (I ρ f) = μ ρ • P f`, `(1 - μ ρ) / φ ρ → τ ≠ 0` along a nontrivial filter `l`, and
`I ρ f - f = o(φ ρ)`, then `P f = 0`. -/
theorem proj_eq_zero_of_isLittleO_multiplier {l : Filter ι} [l.NeBot]
    {P : E →L[ℝ] E} {I : ι → E →L[ℝ] E} {μ : ι → ℝ} {φ : ι → ℝ} {τ : ℝ} {f : E}
    (hPI : ∀ ρ, P (I ρ f) = μ ρ • P f) (hτ : τ ≠ 0)
    (hlim : Tendsto (fun ρ ↦ (1 - μ ρ) / φ ρ) l (𝓝 τ))
    (hφ : ∀ᶠ ρ in l, φ ρ ≠ 0) (hf : (fun ρ ↦ I ρ f - f) =o[l] φ) :
    P f = 0 := by
  have hP_bigO : (fun ρ ↦ P (I ρ f - f)) =O[l] (fun ρ ↦ I ρ f - f) :=
    Asymptotics.isBigO_iff.mpr ⟨‖P‖, Eventually.of_forall fun ρ ↦ P.le_opNorm _⟩
  have hzero : Tendsto (fun ρ ↦ ‖P (I ρ f - f)‖ / ‖φ ρ‖) l (𝓝 0) :=
    (hP_bigO.trans_isLittleO hf).norm_norm.tendsto_div_nhds_zero
  have hratio : (fun ρ ↦ ‖P (I ρ f - f)‖ / ‖φ ρ‖) =ᶠ[l]
      (fun ρ ↦ |(1 - μ ρ) / φ ρ| * ‖P f‖) := by
    filter_upwards [hφ] with ρ _
    have hsub : P (I ρ f - f) = (-(1 - μ ρ)) • P f := by
      rw [map_sub, hPI ρ, neg_sub, sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs, abs_div, div_mul_eq_mul_div]
  have hmul : |τ| * ‖P f‖ = 0 :=
    tendsto_nhds_unique (hlim.abs.mul_const ‖P f‖) (hzero.congr' hratio)
  exact (mul_eq_zero.mp hmul).elim (fun h ↦ absurd (abs_eq_zero.mp h) hτ) norm_eq_zero.mp

/-- Under a complete family `P : ℕ → E →L[ℝ] E` diagonalizing `I : ι → E →L[ℝ] E` with
`μ ρ 0 = 1` and `(1 - μ ρ j) / φ ρ → τ j ≠ 0` for `j ≥ 1`, any `f` satisfying
`I ρ f - f = o(φ ρ)` is fixed by every `I ρ`. -/
theorem apply_eq_self_of_isLittleO_multiplier {l : Filter ι} [l.NeBot]
    {P : ℕ → E →L[ℝ] E} {I : ι → E →L[ℝ] E} {μ : ι → ℕ → ℝ} {φ : ι → ℝ}
    (hcomplete : ∀ g : E, (∀ j, P j g = 0) → g = 0)
    (hPI : ∀ ρ j g, P j (I ρ g) = μ ρ j • P j g) (hμ0 : ∀ ρ, μ ρ 0 = 1)
    (hlim : ∀ j ≥ 1, ∃ τ ≠ 0, Tendsto (fun ρ ↦ (1 - μ ρ j) / φ ρ) l (𝓝 τ))
    (hφ : ∀ᶠ ρ in l, φ ρ ≠ 0) {f : E} (hf : (fun ρ ↦ I ρ f - f) =o[l] φ) :
    ∀ ρ, I ρ f = f := by
  have hPj : ∀ j ≥ 1, P j f = 0 := fun j hj ↦ by
    obtain ⟨τ, hτ, hτlim⟩ := hlim j hj
    exact proj_eq_zero_of_isLittleO_multiplier (fun ρ ↦ hPI ρ j f) hτ hτlim hφ hf
  intro ρ; apply sub_eq_zero.mp; apply hcomplete; intro j
  rw [map_sub, hPI ρ j f]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [hμ0 ρ, one_smul, sub_self]
  · rw [hPj j hj, smul_zero, sub_self]

/-- **Abstract Multiplier Saturation Criterion**: if `I : ι → E →L[ℝ] E` is diagonalized by a
complete family `P : ℕ → E →L[ℝ] E` with `μ ρ 0 = 1` and `(1 - μ ρ j) / φ ρ → τ j ≠ 0` for all
`j ≥ 1`, then `I` is saturated along `l` with order `φ` and saturation class `favardClass I l φ`. -/
theorem isSaturatedWithOrder_of_multiplier {l : Filter ι} [l.NeBot]
    {P : ℕ → E →L[ℝ] E} {I : ι → E →L[ℝ] E} {μ : ι → ℕ → ℝ} {φ : ι → ℝ}
    (hcomplete : ∀ g : E, (∀ j, P j g = 0) → g = 0)
    (hPI : ∀ ρ j g, P j (I ρ g) = μ ρ j • P j g) (hμ0 : ∀ ρ, μ ρ 0 = 1)
    (hlim : ∀ j ≥ 1, ∃ τ ≠ 0, Tendsto (fun ρ ↦ (1 - μ ρ j) / φ ρ) l (𝓝 τ))
    (hφ : ∀ᶠ ρ in l, φ ρ ≠ 0) :
    IsSaturatedWithOrder (fun ρ ↦ (I ρ : E → E)) l φ
      (favardClass (fun ρ ↦ (I ρ : E → E)) l φ) :=
  isSaturatedWithOrder_iff_favardClass.mpr
    ⟨fun _ hf ↦ apply_eq_self_of_isLittleO_multiplier hcomplete hPI hμ0 hlim hφ hf, rfl⟩

private lemma proj_eq_zero_of_eventually_fix {l : Filter ι} [l.NeBot]
    {P : E →L[ℝ] E} {I : ι → E →L[ℝ] E} {μ : ι → ℝ} {φ : ι → ℝ} {τ : ℝ} {f : E}
    (hPI : ∀ ρ, P (I ρ f) = μ ρ • P f) (hτ : τ ≠ 0)
    (hlim : Tendsto (fun ρ ↦ (1 - μ ρ) / φ ρ) l (𝓝 τ))
    (hφ : ∀ᶠ ρ in l, φ ρ ≠ 0) (hfix : ∀ᶠ ρ in l, I ρ f = f) : P f = 0 := by
  have hne : ∀ᶠ ρ in l, (1 - μ ρ) / φ ρ ≠ 0 := hlim.eventually (isOpen_ne.mem_nhds hτ)
  obtain ⟨ρ, hρfix, hρne, _⟩ := (hfix.and (hne.and hφ)).exists
  have h1sub : 1 - μ ρ ≠ 0 := fun h0 ↦ hρne (by simp [h0])
  have hPeq : P (I ρ f - f) = 0 := by rw [hρfix, sub_self, map_zero]
  rw [map_sub, hPI ρ] at hPeq
  have hsmul : (1 - μ ρ) • P f = 0 := by
    have : (μ ρ - 1) • P f = 0 := by rwa [sub_smul, one_smul]
    rwa [← neg_sub, neg_smul, neg_eq_zero]
  exact (smul_eq_zero.mp hsmul).resolve_left h1sub

/-- Exact invariant-class characterization for a diagonalized multiplier family:
`∀ ρ, I ρ f = f` if and only if `∀ j ≥ 1, P j f = 0`. -/
theorem isInvariantClass_of_multiplier {l : Filter ι} [l.NeBot]
    {P : ℕ → E →L[ℝ] E} {I : ι → E →L[ℝ] E} {μ : ι → ℕ → ℝ} {φ : ι → ℝ}
    (hcomplete : ∀ g : E, (∀ j, P j g = 0) → g = 0)
    (hPI : ∀ ρ j g, P j (I ρ g) = μ ρ j • P j g) (hμ0 : ∀ ρ, μ ρ 0 = 1)
    (hlim : ∀ j ≥ 1, ∃ τ ≠ 0, Tendsto (fun ρ ↦ (1 - μ ρ j) / φ ρ) l (𝓝 τ))
    (hφ : ∀ᶠ ρ in l, φ ρ ≠ 0) :
    IsInvariantClass (fun ρ ↦ (I ρ : E → E)) {f | ∀ j ≥ 1, P j f = 0} := by
  intro f; constructor
  · intro hfix j hj
    obtain ⟨τ, hτ, hτlim⟩ := hlim j hj
    exact proj_eq_zero_of_eventually_fix (fun ρ ↦ hPI ρ j f) hτ hτlim hφ
      (Eventually.of_forall hfix)
  · intro hPj ρ; apply sub_eq_zero.mp; apply hcomplete; intro j
    rw [map_sub, hPI ρ j f]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [hμ0 ρ, one_smul, sub_self]
    · rw [hPj j hj, smul_zero, sub_self]

/-- Eventual invariant-class characterization for a diagonalized multiplier family:
`∀ᶠ ρ in l, I ρ f = f` if and only if `∀ j ≥ 1, P j f = 0`. -/
theorem isEventuallyInvariantClass_of_multiplier {l : Filter ι} [l.NeBot]
    {P : ℕ → E →L[ℝ] E} {I : ι → E →L[ℝ] E} {μ : ι → ℕ → ℝ} {φ : ι → ℝ}
    (hcomplete : ∀ g : E, (∀ j, P j g = 0) → g = 0)
    (hPI : ∀ ρ j g, P j (I ρ g) = μ ρ j • P j g) (hμ0 : ∀ ρ, μ ρ 0 = 1)
    (hlim : ∀ j ≥ 1, ∃ τ ≠ 0, Tendsto (fun ρ ↦ (1 - μ ρ j) / φ ρ) l (𝓝 τ))
    (hφ : ∀ᶠ ρ in l, φ ρ ≠ 0) :
    IsEventuallyInvariantClass (fun ρ ↦ (I ρ : E → E)) l {f | ∀ j ≥ 1, P j f = 0} := by
  intro f; constructor
  · intro hfix j hj
    obtain ⟨τ, hτ, hτlim⟩ := hlim j hj
    exact proj_eq_zero_of_eventually_fix (fun ρ ↦ hPI ρ j f) hτ hτlim hφ hfix
  · intro hPj
    exact Eventually.of_forall
      ((isInvariantClass_of_multiplier hcomplete hPI hμ0 hlim hφ f).mpr hPj)

/-- Nondegenerate multiplier saturation: if additionally there exists a nonzero eigenmode `g` at
some index `j ≥ 1` with `P j g = g` and `I ρ g = μ ρ j • g`, then `I` is nondegenerately saturated
along `l` with order `φ`. -/
theorem isNondegenerateSaturatedWithOrder_of_multiplier {l : Filter ι} [l.NeBot]
    {P : ℕ → E →L[ℝ] E} {I : ι → E →L[ℝ] E} {μ : ι → ℕ → ℝ} {φ : ι → ℝ}
    (hcomplete : ∀ g : E, (∀ j, P j g = 0) → g = 0)
    (hPI : ∀ ρ j g, P j (I ρ g) = μ ρ j • P j g) (hμ0 : ∀ ρ, μ ρ 0 = 1)
    (hlim : ∀ j ≥ 1, ∃ τ ≠ 0, Tendsto (fun ρ ↦ (1 - μ ρ j) / φ ρ) l (𝓝 τ))
    (hφ : ∀ᶠ ρ in l, φ ρ ≠ 0)
    (heigen : ∃ j ≥ 1, ∃ g : E, g ≠ 0 ∧ P j g = g ∧ ∀ ρ, I ρ g = μ ρ j • g) :
    IsNondegenerateSaturatedWithOrder (fun ρ ↦ (I ρ : E → E)) l φ
      (favardClass (fun ρ ↦ (I ρ : E → E)) l φ) := by
  refine ⟨isSaturatedWithOrder_of_multiplier hcomplete hPI hμ0 hlim hφ, ?_⟩
  obtain ⟨j, hj, g, hg_ne, hPjg, hIg⟩ := heigen
  obtain ⟨τ, _, hτlim⟩ := hlim j hj
  refine ⟨g, ?_, fun hfix ↦ hg_ne (hPjg.symm.trans
    ((isInvariantClass_of_multiplier hcomplete hPI hμ0 hlim hφ g).mp hfix j hj))⟩
  rw [mem_favardClass_iff, Asymptotics.isBigO_iff]
  have hbdd : ∀ᶠ ρ in l, |(1 - μ ρ j) / φ ρ| ≤ |τ| + 1 := by
    filter_upwards [hτlim.eventually (Metric.ball_mem_nhds τ zero_lt_one)] with ρ hρ
    have hdist : |(1 - μ ρ j) / φ ρ - τ| < 1 := by simpa [Real.dist_eq] using hρ
    linarith [abs_sub_abs_le_abs_sub ((1 - μ ρ j) / φ ρ) τ]
  refine ⟨(|τ| + 1) * ‖g‖, ?_⟩
  filter_upwards [hbdd, hφ] with ρ hρbdd hρφ
  have hdiff : I ρ g - g = (-(1 - μ ρ j)) • g := by rw [hIg ρ, neg_sub, sub_smul, one_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs]
  have hmul : |1 - μ ρ j| ≤ (|τ| + 1) * |φ ρ| := by
    rwa [abs_div, div_le_iff₀ (abs_pos.mpr hρφ)] at hρbdd
  calc |1 - μ ρ j| * ‖g‖ ≤ ((|τ| + 1) * |φ ρ|) * ‖g‖ :=
        mul_le_mul_of_nonneg_right hmul (norm_nonneg g)
    _ = (|τ| + 1) * ‖g‖ * |φ ρ| := by ring

/-! ### Boundary-Index Obstruction (`j = 0`) and Nontrivial Witnesses -/

/-- Negative obstruction for the `j = 0` mode: if `μ ρ 0 = 1` for all `ρ` (necessary for the `0`-th
mode to be invariant), then `(1 - μ ρ 0) / φ ρ` cannot tend to any nonzero limit `τ ≠ 0` along a
nontrivial filter `l`. -/
theorem not_tendsto_nonzero_at_zero_of_multiplier_zero_eq_one {l : Filter ι} [l.NeBot]
    {μ : ι → ℕ → ℝ} {φ : ι → ℝ} (hμ0 : ∀ ρ, μ ρ 0 = 1) {τ : ℝ} (hτ : τ ≠ 0) :
    ¬ Tendsto (fun ρ ↦ (1 - μ ρ 0) / φ ρ) l (𝓝 τ) := fun hlim ↦
  hτ (tendsto_nhds_unique hlim (by
    rw [show (fun ρ ↦ (1 - μ ρ 0) / φ ρ) = fun _ ↦ (0 : ℝ) from funext fun ρ ↦ by simp [hμ0 ρ]]
    exact tendsto_const_nhds))

/-- Converse obstruction for the `j = 0` mode: if `(1 - μ ρ 0) / φ ρ → τ ≠ 0` along a nontrivial
filter `l` with `φ ρ ≠ 0` eventually, then every `I`-invariant element `f` satisfies `P 0 f = 0`,
ruling out any nontrivial `0`-th mode in the invariant class. -/
theorem proj_zero_eq_zero_of_tendsto_nonzero_at_zero {l : Filter ι} [l.NeBot]
    {P : ℕ → E →L[ℝ] E} {I : ι → E →L[ℝ] E} {μ : ι → ℕ → ℝ} {φ : ι → ℝ} {τ : ℝ}
    (hPI : ∀ ρ g, P 0 (I ρ g) = μ ρ 0 • P 0 g) (hτ : τ ≠ 0)
    (hlim : Tendsto (fun ρ ↦ (1 - μ ρ 0) / φ ρ) l (𝓝 τ))
    (hφ : ∀ᶠ ρ in l, φ ρ ≠ 0) {f : E} (hfix : ∀ ρ, I ρ f = f) :
    P 0 f = 0 :=
  proj_eq_zero_of_eventually_fix (fun ρ ↦ hPI ρ f) hτ hlim hφ (Eventually.of_forall hfix)

/-- Concrete positive example on `ℝ × ℝ`: the multiplier family
`I n (x, y) = (x, (1 - 1 / (n + 1)) * y)` is nondegenerately saturated along `atTop` with order
`φ n = 1 / (n + 1)` and invariant class `{p | p.2 = 0}`. -/
theorem exists_nontrivial_isNondegenerateSaturatedWithOrder :
    ∃ (I : ℕ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (φ : ℕ → ℝ) (K F : Set (ℝ × ℝ)),
      IsNondegenerateSaturatedWithOrder (fun n ↦ (I n : (ℝ × ℝ) → (ℝ × ℝ))) atTop φ K ∧
      IsInvariantClass (fun n ↦ (I n : (ℝ × ℝ) → (ℝ × ℝ))) F ∧
      ((1 : ℝ), (0 : ℝ)) ∈ F ∧ ((0 : ℝ), (1 : ℝ)) ∈ K \ F := by
  let P0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let P1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let P : ℕ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun j ↦ if j = 0 then P0 else if j = 1 then P1 else 0
  let φ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let μ : ℕ → ℕ → ℝ := fun n j ↦ if j = 0 then 1 else 1 - φ n
  let I : ℕ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun n ↦ P0 + (1 - φ n) • P1
  have hcomplete : ∀ g : ℝ × ℝ, (∀ j, P j g = 0) → g = 0 := fun g hg ↦
    Prod.ext (by simpa [P, P0] using congrArg Prod.fst (hg 0))
      (by simpa [P, P1] using congrArg Prod.snd (hg 1))
  have hPI : ∀ n j g, P j (I n g) = μ n j • P j g := fun n j g ↦ by
    by_cases hj0 : j = 0
    · subst hj0; ext <;> simp [P, P0, P1, I, μ]
    · by_cases hj1 : j = 1
      · subst hj1; ext <;> simp [P, P0, P1, I, μ]
      · simp [P, hj0, hj1]
  have hφ : ∀ᶠ n in atTop, φ n ≠ 0 := Eventually.of_forall fun n ↦ by dsimp [φ]; positivity
  have hlim : ∀ j ≥ 1, ∃ τ ≠ 0, Tendsto (fun n ↦ (1 - μ n j) / φ n) atTop (𝓝 τ) := fun j hj ↦
    ⟨1, one_ne_zero, by
      rw [show (fun n ↦ (1 - μ n j) / φ n) = fun _ ↦ (1 : ℝ) from funext fun n ↦ by
        have hpos : φ n ≠ 0 := by dsimp [φ]; positivity
        simp [μ, Nat.ne_of_gt hj, hpos]]
      exact tendsto_const_nhds⟩
  have heigen : ∃ j ≥ 1, ∃ g : ℝ × ℝ, g ≠ 0 ∧ P j g = g ∧ ∀ n, I n g = μ n j • g :=
    ⟨1, le_rfl, (0, 1), by simp, by ext <;> simp [P, P1], fun n ↦ by ext <;> simp [I, P0, P1, μ]⟩
  refine ⟨I, φ, favardClass (fun n ↦ (I n : (ℝ × ℝ) → (ℝ × ℝ))) atTop φ,
    {f | ∀ j ≥ 1, P j f = 0},
    isNondegenerateSaturatedWithOrder_of_multiplier hcomplete hPI (fun _ ↦ rfl) hlim hφ heigen,
    isInvariantClass_of_multiplier hcomplete hPI (fun _ ↦ rfl) hlim hφ, ?_, ?_, ?_⟩
  · intro j hj; by_cases hj1 : j = 1
    · subst hj1; ext <;> simp [P, P1]
    · simp [P, Nat.ne_of_gt hj, hj1]
  · rw [mem_favardClass_iff, Asymptotics.isBigO_iff]
    refine ⟨1, Eventually.of_forall fun n ↦ ?_⟩
    have hpos : 0 ≤ φ n := by dsimp [φ]; positivity
    rw [show I n (0, 1) - (0, 1) = (0, -φ n) by ext <;> simp [I, P0, P1]]
    simpa [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hpos] using hpos
  · intro hmem
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [P, P1] using congrArg Prod.snd (hmem 1 le_rfl))

/-- Concrete negative example on `ℝ × ℝ`: the faster-converging family
`I n (x, y) = (x, (1 - 1 / (n + 1)^2) * y)` is not saturated with slower order `φ n = 1 / (n + 1)`
for any candidate class `K`, because `(0, 1)` satisfies `I n (0, 1) - (0, 1) = o(φ n)` without
being fixed by `I`. -/
theorem exists_nontrivial_not_isSaturatedWithOrder :
    ∃ (I : ℕ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (φ : ℕ → ℝ),
      ∀ K : Set (ℝ × ℝ), ¬ IsSaturatedWithOrder (fun n ↦ (I n : (ℝ × ℝ) → (ℝ × ℝ))) atTop φ K := by
  let P0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let P1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let φ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let I : ℕ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun n ↦ P0 + (1 - (φ n) ^ 2) • P1
  refine ⟨I, φ, fun K hsat ↦ ?_⟩
  have hlittle : (fun n ↦ I n (0, 1) - (0, 1)) =o[atTop] φ := by
    rw [← Asymptotics.isLittleO_norm_left, Asymptotics.isLittleO_iff_tendsto']
    · have hratio : (fun n ↦ ‖I n (0, 1) - (0, 1)‖ / φ n) = φ := funext fun n ↦ by
        have hpos : 0 < φ n := by dsimp [φ]; positivity
        have hsq : 0 ≤ φ n ^ 2 := sq_nonneg (φ n)
        rw [show I n (0, 1) - (0, 1) = (0, -(φ n) ^ 2) by ext <;> simp [I, P0, P1], Prod.norm_def]
        simp only [norm_zero, norm_neg, Real.norm_eq_abs, abs_of_nonneg hsq, max_eq_right hsq]
        rw [sq, mul_div_cancel_right₀ _ hpos.ne']
      rw [hratio]
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · exact Eventually.of_forall fun n h0 ↦ absurd h0 (by dsimp [φ]; positivity)
  have h2 := congrArg Prod.snd (hsat.1 (0, 1) hlittle 0)
  simp [I, P0, P1, φ] at h2

end MultiplierSaturation

end NormedSpace
