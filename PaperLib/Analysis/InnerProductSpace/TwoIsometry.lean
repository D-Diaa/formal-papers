module

public import PaperLib.Analysis.InnerProductSpace.CrawfordNumber
public import PaperLib.Analysis.InnerProductSpace.OperatorNormIsometry.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic.TFAE

import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Co-Isometries, Shifts, Co-Shifts, and Two-Isometries

This module develops Hilbert-space shifts, co-isometries, co-shifts, and two-isometries under
standard Lean axioms, building on `PaperLib.Analysis.InnerProductSpace.CrawfordNumber`:

1. **Shifts, co-isometries, co-shifts, and two-isometries**: Hilbert-space definitions of
   `IsPureOperator`, `IsCoIsometry`, `IsShift`, `IsCoShift`, `IsTwoIsometry`, and
   `IsPureTwoIsometry`; the Wold residual-intersection characterization of shifts; Agler–Stankus
   norm-difference linearity `‖V ^ n x‖ ^ 2 = ‖x‖ ^ 2 + n (‖V x‖ ^ 2 - ‖x‖ ^ 2)` and expansiveness
   `‖x‖ ≤ ‖V x‖`; the three-way equivalence `w(V) = 1 ↔ ‖V‖ = 1 ↔ Isometry V` for two-isometries;
   `0 ∈ W(V)` and `c(V) = 0` for pure two-isometries, shifts, and co-shifts; and submultiplicativity
   `w(T₁ ∘L T₂) ≤ w(T₁) w(T₂)` whenever `Commute T₁ T₂` and `T₁ ∘L T₂` is an isometry (in
   particular, a shift).
2. **Concrete `ℓ²(ℕ, ℂ)` realizations**: shift and numerical-radius properties of
   `unilateralShift` (from `PaperLib.Analysis.InnerProductSpace.OperatorNormIsometry.Basic`) and
   the non-isometric `weightedDirichletShift` on `lp (fun _ : ℕ ↦ ℂ) 2` (with operator norm `√2`,
   `1 < w(D)`, and `c(D) = 0`).

## Main declarations

- `ContinuousLinearMap.IsPureOperator`, `ContinuousLinearMap.IsCoIsometry`,
  `ContinuousLinearMap.IsShift`, `ContinuousLinearMap.IsCoShift`,
  `ContinuousLinearMap.IsTwoIsometry`, `ContinuousLinearMap.IsPureTwoIsometry`
- `ContinuousLinearMap.isometry_iff_adjoint_comp_eq_one`,
  `ContinuousLinearMap.isCoIsometry_iff_comp_adjoint_eq_one`,
  `ContinuousLinearMap.isShift_iff_iInf_range_pow_eq_bot`
- `ContinuousLinearMap.IsTwoIsometry.of_isometry`, `ContinuousLinearMap.isTwoIsometry_iff_norm_sq`,
  `ContinuousLinearMap.isTwoIsometry_iff_norm_apply_pow_sq`,
  `ContinuousLinearMap.IsTwoIsometry.norm_le_norm_apply`,
  `ContinuousLinearMap.IsTwoIsometry.norm_le_norm_pow_apply`,
  `ContinuousLinearMap.IsTwoIsometry.one_le_norm_pow`,
  `ContinuousLinearMap.IsTwoIsometry.one_le_opNorm`,
  `ContinuousLinearMap.IsTwoIsometry.one_le_numericalRadius`,
  `ContinuousLinearMap.IsTwoIsometry.isometry_tfae`
- `ContinuousLinearMap.IsPureTwoIsometry.zero_mem_numericalRange`,
  `ContinuousLinearMap.IsPureTwoIsometry.crawfordNumber_eq_zero`,
  `ContinuousLinearMap.IsShift.isPureTwoIsometry`,
  `ContinuousLinearMap.IsShift.numericalRadius_eq_one`,
  `ContinuousLinearMap.IsShift.crawfordNumber_eq_zero`,
  `ContinuousLinearMap.IsCoShift.numericalRadius_eq_one`,
  `ContinuousLinearMap.IsCoShift.crawfordNumber_eq_zero`,
  `ContinuousLinearMap.numericalRadius_comp_le_of_commute_of_isometry`,
  `ContinuousLinearMap.numericalRadius_comp_le_of_commute_of_isShift`
- `ContinuousLinearMap.weightedDirichletShift`, `ContinuousLinearMap.isShift_unilateralShift`,
  `ContinuousLinearMap.isPureTwoIsometry_weightedDirichletShift`,
  `ContinuousLinearMap.norm_weightedDirichletShift`,
  `ContinuousLinearMap.one_lt_numericalRadius_weightedDirichletShift`,
  `ContinuousLinearMap.crawfordNumber_weightedDirichletShift`
-/

public section

open Filter Topology
open scoped InnerProduct InnerProductSpace ComplexConjugate ENNReal NNReal

namespace ContinuousLinearMap

/-! ### Shifts, Co-Isometries, Co-Shifts, and Two-Isometries -/

section ShiftsAndTwoIsometries

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- `V` is *pure* (in the Wold–Richter sense) if the intersection of ranges `⋂ n, ran(V ^ n)` is
trivial (`⊥`). -/
def IsPureOperator (V : H →L[𝕜] H) : Prop :=
  (⨅ n : ℕ, LinearMap.range ((V ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H)) = ⊥

lemma isPureOperator_def (V : H →L[𝕜] H) :
    V.IsPureOperator = ((⨅ n : ℕ, LinearMap.range ((V ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H)) = ⊥) := by rfl

theorem isPureOperator_iff (V : H →L[𝕜] H) :
    V.IsPureOperator ↔ (⨅ n : ℕ, LinearMap.range ((V ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H)) = ⊥ := by rfl

private lemma isometry_pow {T : H →L[𝕜] H} (hT : Isometry T) : ∀ n : ℕ, Isometry (T ^ n)
  | 0 => by rw [pow_zero]; exact isometry_id
  | n + 1 => by rw [pow_succ, mul_def]; exact (isometry_pow hT n).comp hT

variable [CompleteSpace H]

/-- A bounded operator `T : H →L[𝕜] H` is a *co-isometry* if its Hilbert-space adjoint `T.adjoint`
is an isometry. -/
def IsCoIsometry (T : H →L[𝕜] H) : Prop := Isometry T.adjoint

lemma isCoIsometry_def (T : H →L[𝕜] H) : T.IsCoIsometry = Isometry T.adjoint := by rfl

theorem isCoIsometry_iff (T : H →L[𝕜] H) :
    T.IsCoIsometry ↔ Isometry T.adjoint := by rfl

/-- A bounded operator on a complete Hilbert space is an isometry iff `T.adjoint ∘L T = 1`. -/
theorem isometry_iff_adjoint_comp_eq_one (T : H →L[𝕜] H) :
    Isometry T ↔ T.adjoint ∘L T = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ AddMonoidHomClass.isometry_of_norm T fun x ↦ ?_⟩
  · let f : H →ₗᵢ[𝕜] H := ⟨T.toLinearMap, h.norm_map_of_map_zero T.map_zero⟩
    ext x; refine ext_inner_right 𝕜 fun y ↦ ?_
    rw [comp_apply, adjoint_inner_left, one_apply_eq_self]
    exact f.inner_map_map x y
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜) (T x), ← adjoint_inner_left, ← comp_apply, h,
      one_apply_eq_self, ← norm_sq_eq_re_inner (𝕜 := 𝕜) x]

/-- `T` is a co-isometry iff `T ∘L T.adjoint = 1`. -/
theorem isCoIsometry_iff_comp_adjoint_eq_one (T : H →L[𝕜] H) :
    T.IsCoIsometry ↔ T ∘L T.adjoint = 1 := by
  rw [isCoIsometry_iff, isometry_iff_adjoint_comp_eq_one, adjoint_adjoint]

/-- `T` is a *shift* (or *pure isometry*) if `T` is an isometry and `(T.adjoint ^ n) x → 0`
strongly as `n → ∞` for every `x : H`. -/
def IsShift (T : H →L[𝕜] H) : Prop :=
  Isometry T ∧ ∀ x : H, Tendsto (fun n : ℕ ↦ ‖(T.adjoint ^ n) x‖) atTop (nhds 0)

lemma isShift_def (T : H →L[𝕜] H) :
    T.IsShift =
      (Isometry T ∧ ∀ x : H, Tendsto (fun n : ℕ ↦ ‖(T.adjoint ^ n) x‖) atTop (nhds 0)) := by rfl

theorem isShift_iff (T : H →L[𝕜] H) :
    T.IsShift ↔ Isometry T ∧ ∀ x : H, Tendsto (fun n : ℕ ↦ ‖(T.adjoint ^ n) x‖) atTop (nhds 0) :=
  by rfl

/-- `T` is a *co-shift* if its Hilbert-space adjoint `T.adjoint` is a shift. -/
def IsCoShift (T : H →L[𝕜] H) : Prop := T.adjoint.IsShift

lemma isCoShift_def (T : H →L[𝕜] H) : T.IsCoShift = T.adjoint.IsShift := by rfl

theorem isCoShift_iff (T : H →L[𝕜] H) : T.IsCoShift ↔ T.adjoint.IsShift := by rfl

/-- `V` is a *two-isometry* if `(V.adjoint ^ 2) ∘L (V ^ 2) - 2 • (V.adjoint ∘L V) + 1 = 0`. -/
def IsTwoIsometry (V : H →L[𝕜] H) : Prop :=
  (V.adjoint ^ 2) ∘L (V ^ 2) - 2 • (V.adjoint ∘L V) + 1 = 0

lemma isTwoIsometry_def (V : H →L[𝕜] H) :
    V.IsTwoIsometry = ((V.adjoint ^ 2) ∘L (V ^ 2) - 2 • (V.adjoint ∘L V) + 1 = 0) := by rfl

theorem isTwoIsometry_iff (V : H →L[𝕜] H) :
    V.IsTwoIsometry ↔ (V.adjoint ^ 2) ∘L (V ^ 2) - 2 • (V.adjoint ∘L V) + 1 = 0 := by rfl

/-- `V` is a *pure two-isometry* if `V` is both a two-isometry and pure. -/
def IsPureTwoIsometry (V : H →L[𝕜] H) : Prop := V.IsTwoIsometry ∧ V.IsPureOperator

lemma isPureTwoIsometry_def (V : H →L[𝕜] H) :
    V.IsPureTwoIsometry = (V.IsTwoIsometry ∧ V.IsPureOperator) := by rfl

theorem isPureTwoIsometry_iff (V : H →L[𝕜] H) :
    V.IsPureTwoIsometry ↔ V.IsTwoIsometry ∧ V.IsPureOperator := by rfl

private lemma adjoint_pow_eq (T : H →L[𝕜] H) (n : ℕ) : (T ^ n).adjoint = T.adjoint ^ n := by
  simp only [← star_eq_adjoint, star_pow]

/-- **Wold residual characterization of shifts**: `T` is a shift if and only if `T` is an isometry
and `⨅ n : ℕ, ran(T ^ n) = ⊥`. -/
theorem isShift_iff_iInf_range_pow_eq_bot (T : H →L[𝕜] H) :
    T.IsShift ↔ Isometry T ∧ (⨅ n : ℕ, LinearMap.range ((T ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H)) = ⊥ := by
  rw [isShift_iff]; refine and_congr_right fun hiso ↦ ?_
  let M : ℕ → Submodule 𝕜 H := fun n ↦ LinearMap.range ((T ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H)
  have hadj_comp : ∀ n : ℕ, (T.adjoint ^ n) ∘L (T ^ n) = 1 := fun n ↦ by
    induction n with
    | zero => simp [one_def]
    | succ n ih =>
      calc (T.adjoint ^ (n + 1)) ∘L (T ^ (n + 1))
          = (T.adjoint ^ n) ∘L (T.adjoint ∘L T) ∘L (T ^ n) := by
              rw [pow_succ, pow_succ', mul_def, mul_def, comp_assoc, comp_assoc]
        _ = (T.adjoint ^ n) ∘L (T ^ n) := by
              rw [(isometry_iff_adjoint_comp_eq_one T).mp hiso, one_def, id_comp]
        _ = 1 := ih
  refine ⟨fun hlim ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_, fun hbot x ↦ ?_⟩
  · have hconst : ∀ n : ℕ, ‖(T.adjoint ^ n) x‖ = ‖x‖ := fun n ↦ by
      obtain ⟨z, rfl⟩ := (Submodule.mem_iInf M).mp hx n
      have hz : (T.adjoint ^ n) ((T ^ n) z) = z := by
        simpa using congrArg (fun S : H →L[𝕜] H ↦ S z) (hadj_comp n)
      simp only [coe_coe]; rw [hz, (isometry_pow hiso n).norm_map_of_map_zero (T ^ n).map_zero z]
    exact norm_eq_zero.mp (tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n ↦ (hconst n).symm) (hlim x))
  · have hM_compl : ∀ n : ℕ, CompleteSpace (M n) := fun n ↦
      ((isometry_pow hiso n).isClosedEmbedding.isClosed_range :
        IsClosed (M n : Set H)).completeSpace_coe
    have hM_anti : Antitone M := antitone_nat_of_succ_le fun n y ⟨z, hz⟩ ↦
      ⟨T z, by rw [← hz]; change (T ^ n) (T z) = ((T ^ n) * T) z; rw [← pow_succ]; rfl⟩
    have horth_mono : Monotone (fun n : ℕ ↦ (M n)ᗮ) := fun _ _ hab ↦
      Submodule.orthogonal_le (hM_anti hab)
    let U : Submodule 𝕜 H := ⨆ n : ℕ, (M n)ᗮ
    have hU_orth : U.topologicalClosureᗮ = ⊥ := by
      rw [Submodule.orthogonal_closure, Submodule.eq_bot_iff]; intro z hz
      have hzM : z ∈ ⨅ n : ℕ, M n := (Submodule.mem_iInf M).mpr fun n ↦ by
        have := hM_compl n
        rw [← Submodule.orthogonal_orthogonal (M n), Submodule.mem_orthogonal]
        exact fun w hw ↦ (Submodule.mem_orthogonal U z).mp hz w (le_iSup (fun k ↦ (M k)ᗮ) n hw)
      rwa [hbot] at hzM
    have hU_top : U.topologicalClosure = ⊤ := by
      have : CompleteSpace U.topologicalClosure :=
        (Submodule.isClosed_topologicalClosure U).completeSpace_coe
      rw [← Submodule.orthogonal_orthogonal U.topologicalClosure, hU_orth,
        Submodule.bot_orthogonal_eq_top]
    have hkill : ∀ (n : ℕ) {y : H}, y ∈ (M n)ᗮ → (T.adjoint ^ n) y = 0 := fun n y hy ↦ by
      refine inner_self_eq_zero (𝕜 := 𝕜).mp ?_
      rw [← adjoint_pow_eq, adjoint_inner_left]
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal (M n) y).mp hy _ ⟨_, rfl⟩)
    have hT_le : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun w ↦ by
      rw [one_mul, hiso.norm_map_of_map_zero T.map_zero]
    have hadj_le : ∀ w : H, ‖T.adjoint w‖ ≤ ‖w‖ := fun w ↦
      (adjoint.norm_map T ▸ T.adjoint.le_opNorm w).trans
        (by simpa using mul_le_mul_of_nonneg_right hT_le (norm_nonneg w))
    have hadj_norm : ∀ (n : ℕ) (w : H), ‖(T.adjoint ^ n) w‖ ≤ ‖w‖ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => intro w; rw [pow_succ', mul_def, comp_apply]; exact (hadj_le _).trans (ih w)
    rw [Metric.tendsto_atTop]; intro ε hε
    have hx_cl : x ∈ closure (U : Set H) := by
      change x ∈ (U.topologicalClosure : Set H); rw [hU_top]; trivial
    obtain ⟨y, hyU, hdist⟩ := Metric.mem_closure_iff.mp hx_cl ε hε
    obtain ⟨N, hyN⟩ := (Submodule.mem_iSup_of_directed _ horth_mono.directed_le).mp hyU
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_norm, show (T.adjoint ^ n) x = (T.adjoint ^ n) (x - y) by
      rw [map_sub, hkill n (horth_mono hn hyN), sub_zero]]
    exact (hadj_norm n (x - y)).trans_lt (by rwa [dist_eq_norm] at hdist)

/-- Every isometry on a Hilbert space is a two-isometry. -/
theorem IsTwoIsometry.of_isometry {V : H →L[𝕜] H} (hV : Isometry V) : V.IsTwoIsometry := by
  have h1 : V.adjoint ∘L V = 1 := (isometry_iff_adjoint_comp_eq_one V).mp hV
  have h2 : (V.adjoint ^ 2) ∘L (V ^ 2) = 1 :=
    calc (V.adjoint ^ 2) ∘L (V ^ 2)
        = V.adjoint ∘L (V.adjoint ∘L V) ∘L V := by
            rw [sq, sq, mul_def, mul_def, comp_assoc, comp_assoc]
      _ = 1 := by rw [h1, one_def, id_comp, ← one_def, h1]
  rw [isTwoIsometry_iff, h2, h1, two_smul]; abel

/-- Pointwise norm-square characterization of a two-isometry:
`V.IsTwoIsometry ↔ ∀ x : H, ‖(V ^ 2) x‖ ^ 2 - 2 * ‖V x‖ ^ 2 + ‖x‖ ^ 2 = 0`. -/
theorem isTwoIsometry_iff_norm_sq (V : H →L[𝕜] H) :
    V.IsTwoIsometry ↔ ∀ x : H, ‖(V ^ 2) x‖ ^ 2 - 2 * ‖V x‖ ^ 2 + ‖x‖ ^ 2 = 0 := by
  set S : H →L[𝕜] H := (V.adjoint ^ 2) ∘L (V ^ 2) - 2 • (V.adjoint ∘L V) + 1
  have hS_sa : IsSelfAdjoint S := by
    rw [isSelfAdjoint_iff']
    simp only [S, map_add, map_sub, map_nsmul, adjoint_comp, ← adjoint_pow_eq V 2,
      adjoint_adjoint, adjoint_one]
  have hS_quad : ∀ x : H, RCLike.re ⟪x, S x⟫_𝕜 = ‖(V ^ 2) x‖ ^ 2 - 2 * ‖V x‖ ^ 2 + ‖x‖ ^ 2 :=
    fun x ↦ by
      simp only [S, add_apply, sub_apply, two_smul, comp_apply, one_apply_eq_self, inner_add_right,
        inner_sub_right, ← adjoint_pow_eq V 2, adjoint_inner_right, map_add, map_sub]
      rw [inner_self_eq_norm_sq (𝕜 := 𝕜) ((V ^ 2) x), inner_self_eq_norm_sq (𝕜 := 𝕜) (V x),
        inner_self_eq_norm_sq (𝕜 := 𝕜) x]; ring
  rw [isTwoIsometry_iff]; change S = 0 ↔ _
  refine ⟨fun hS x ↦ by rw [← hS_quad x, hS, zero_apply, inner_zero_right, map_zero], fun h ↦ ?_⟩
  refine norm_le_zero_iff.mp ?_
  rw [← hS_sa.numericalRadius_eq_opNorm, numericalRadius_le_iff le_rfl]; intro x _
  have him : ⟪x, S x⟫_𝕜 = (RCLike.re ⟪x, S x⟫_𝕜 : 𝕜) :=
    (RCLike.conj_eq_iff_re.mp (by rw [inner_conj_symm, hS_sa.isSymmetric.apply_clm x x])).symm
  rw [him, hS_quad x, h x, RCLike.ofReal_zero, norm_zero]

/-- **Agler–Stankus power-norm identity**: `V` is a two-isometry if and only if
`‖(V ^ n) x‖ ^ 2 = ‖x‖ ^ 2 + (n : ℝ) * (‖V x‖ ^ 2 - ‖x‖ ^ 2)` for every `x : H` and `n : ℕ`. -/
theorem isTwoIsometry_iff_norm_apply_pow_sq (V : H →L[𝕜] H) :
    V.IsTwoIsometry ↔ ∀ (x : H) (n : ℕ),
      ‖(V ^ n) x‖ ^ 2 = ‖x‖ ^ 2 + (n : ℝ) * (‖V x‖ ^ 2 - ‖x‖ ^ 2) := by
  rw [isTwoIsometry_iff_norm_sq]
  refine ⟨fun h x ↦ ?_, fun h x ↦ by have h2 := h x 2; push_cast at h2; linarith⟩
  have hdiff : ∀ k : ℕ, ‖(V ^ (k + 1)) x‖ ^ 2 - ‖(V ^ k) x‖ ^ 2 = ‖V x‖ ^ 2 - ‖x‖ ^ 2 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := h ((V ^ k) x)
      have h1 : (V ^ 2) ((V ^ k) x) = (V ^ (k + 2)) x := by
        change (V ^ 2 * V ^ k) x = _; rw [← pow_add, add_comm]
      have h2 : V ((V ^ k) x) = (V ^ (k + 1)) x := by rw [pow_succ']; rfl
      rw [h1, h2] at hk; linarith
  intro n; induction n with
  | zero => simp
  | succ n ih => have hd := hdiff n; push_cast; linarith

/-- Every two-isometry is expansive (`‖x‖ ≤ ‖V x‖` for all `x : H`). -/
theorem IsTwoIsometry.norm_le_norm_apply {V : H →L[𝕜] H} (hV : V.IsTwoIsometry) (x : H) :
    ‖x‖ ≤ ‖V x‖ := by
  refine (sq_le_sq₀ (norm_nonneg x) (norm_nonneg (V x))).mp ?_
  by_contra hlt; push Not at hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ ^ 2 / (‖x‖ ^ 2 - ‖V x‖ ^ 2))
  have hpow := (isTwoIsometry_iff_norm_apply_pow_sq V).mp hV x n
  linarith [sq_nonneg ‖(V ^ n) x‖, (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn]

/-- Every power of a two-isometry is expansive (`‖x‖ ≤ ‖(V ^ n) x‖` for all `n : ℕ` and `x : H`). -/
theorem IsTwoIsometry.norm_le_norm_pow_apply {V : H →L[𝕜] H} (hV : V.IsTwoIsometry) (n : ℕ)
    (x : H) : ‖x‖ ≤ ‖(V ^ n) x‖ := by
  refine (sq_le_sq₀ (norm_nonneg x) (norm_nonneg ((V ^ n) x))).mp ?_
  rw [(isTwoIsometry_iff_norm_apply_pow_sq V).mp hV x n]
  have h0 : 0 ≤ ‖V x‖ ^ 2 - ‖x‖ ^ 2 :=
    sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg x) (norm_nonneg (V x))).mpr (hV.norm_le_norm_apply x))
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) h0)

/-- On a nontrivial Hilbert space, every power of a two-isometry satisfies `1 ≤ ‖V ^ n‖`. -/
theorem IsTwoIsometry.one_le_norm_pow [Nontrivial H] {V : H →L[𝕜] H} (hV : V.IsTwoIsometry)
    (n : ℕ) : 1 ≤ ‖V ^ n‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hle := (hV.norm_le_norm_pow_apply n v).trans ((V ^ n).le_opNorm v)
  exact le_of_mul_le_mul_right (by simpa using hle) (norm_pos_iff.mpr hv)

/-- On a nontrivial Hilbert space, every two-isometry satisfies `1 ≤ ‖V‖`. -/
theorem IsTwoIsometry.one_le_opNorm [Nontrivial H] {V : H →L[𝕜] H} (hV : V.IsTwoIsometry) :
    1 ≤ ‖V‖ := by simpa using hV.one_le_norm_pow 1

/-- **Pure two-isometry numerical range zero theorem**: on a nontrivial complete Hilbert space,
every pure two-isometry `V` satisfies `0 ∈ V.numericalRange`. -/
theorem IsPureTwoIsometry.zero_mem_numericalRange [Nontrivial H] {V : H →L[𝕜] H}
    (hV : V.IsPureTwoIsometry) : (0 : 𝕜) ∈ V.numericalRange := by
  let R : Submodule 𝕜 H := LinearMap.range (V : H →ₗ[𝕜] H)
  have hanti : AntilipschitzWith 1 V :=
    AddMonoidHomClass.antilipschitz_of_bound V fun x ↦ by simpa using hV.1.norm_le_norm_apply x
  have : CompleteSpace R := (hanti.isClosed_range V.uniformContinuous).completeSpace_coe
  have hR_orth_ne : Rᗮ ≠ ⊥ := fun hbot ↦ by
    have hR_top : R = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal R, hbot, Submodule.bot_orthogonal_eq_top]
    have hsurj : Function.Surjective V := LinearMap.range_eq_top.mp hR_top
    have hpow_surj : ∀ n : ℕ, Function.Surjective (V ^ n) := fun n ↦ by
      induction n with
      | zero => rw [pow_zero]; exact Function.surjective_id
      | succ n ih => rw [pow_succ, mul_def]; exact ih.comp hsurj
    have hpow_top : ∀ n : ℕ, LinearMap.range ((V ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H) = ⊤ :=
      fun n ↦ LinearMap.range_eq_top.mpr (hpow_surj n)
    have hpure := (isPureOperator_iff V).mp hV.2
    simp_rw [hpow_top, iInf_const] at hpure
    exact bot_ne_top hpure.symm
  obtain ⟨w, hwR, hw0⟩ := (Submodule.ne_bot_iff Rᗮ).mp hR_orth_ne
  set u : H := ((‖w‖ : 𝕜)⁻¹) • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  exact mem_numericalRange_iff.mpr ⟨u, hu_norm, inner_eq_zero_symm.mp
    ((Submodule.mem_orthogonal R u).mp (Rᗮ.smul_mem _ hwR) (V u) ⟨u, rfl⟩)⟩

/-- Every pure two-isometry on a complete Hilbert space has Crawford number `0`. -/
theorem IsPureTwoIsometry.crawfordNumber_eq_zero {V : H →L[𝕜] H} (hV : V.IsPureTwoIsometry) :
    V.crawfordNumber = 0 := by
  by_cases hsub : Subsingleton H
  · exact V.crawfordNumber_eq_zero_of_subsingleton
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    exact crawfordNumber_eq_zero_of_zero_mem_numericalRange hV.zero_mem_numericalRange

/-- Every shift on a complete Hilbert space is a pure two-isometry. -/
theorem IsShift.isPureTwoIsometry {T : H →L[𝕜] H} (hT : T.IsShift) : T.IsPureTwoIsometry :=
  ⟨IsTwoIsometry.of_isometry hT.1, ((isShift_iff_iInf_range_pow_eq_bot T).mp hT).2⟩

/-- Every shift on a complete Hilbert space has Crawford number `0`. -/
theorem IsShift.crawfordNumber_eq_zero {T : H →L[𝕜] H} (hT : T.IsShift) :
    T.crawfordNumber = 0 := hT.isPureTwoIsometry.crawfordNumber_eq_zero

/-- Every co-shift on a complete Hilbert space has Crawford number `0`. -/
theorem IsCoShift.crawfordNumber_eq_zero {T : H →L[𝕜] H} (hT : T.IsCoShift) :
    T.crawfordNumber = 0 := by
  rw [← T.crawfordNumber_adjoint]; exact IsShift.crawfordNumber_eq_zero hT

end ShiftsAndTwoIsometries

section ComplexShiftsAndTwoIsometries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On a nontrivial complete complex Hilbert space, every two-isometry satisfies
`1 ≤ V.numericalRadius`. -/
theorem IsTwoIsometry.one_le_numericalRadius [Nontrivial H] {V : H →L[ℂ] H}
    (hV : V.IsTwoIsometry) : 1 ≤ V.numericalRadius := by
  have hconst : ∀ᶠ n : ℕ in atTop, (1 : ℝ≥0∞) ≤ (‖V ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (1 : ℝ≥0∞) ≤ (‖V ^ n‖₊ : ℝ≥0∞) := by exact_mod_cast hV.one_le_norm_pow n
    calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ (1 / (n : ℝ)) := (ENNReal.one_rpow _).symm
      _ ≤ (‖V ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) := ENNReal.rpow_le_rpow h1 (by positivity)
  have hsr : (1 : ℝ≥0∞) ≤ spectralRadius ℂ V :=
    ge_of_tendsto (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius V) hconst
  have hsr_real : 1 ≤ (spectralRadius ℂ V).toReal := by
    simpa using ENNReal.toReal_mono V.spectralRadius_ne_top hsr
  exact hsr_real.trans V.toReal_spectralRadius_le_numericalRadius

/-- **Isometry rigidity of unit-numerical-radius two-isometries**: for a two-isometry `V` on a
nontrivial complete complex Hilbert space, `V.numericalRadius = 1`, `‖V‖ = 1`, and `Isometry V` are
equivalent. -/
theorem IsTwoIsometry.isometry_tfae [Nontrivial H] {V : H →L[ℂ] H} (hV : V.IsTwoIsometry) :
    [V.numericalRadius = 1, ‖V‖ = 1, Isometry V].TFAE := by
  tfae_have 3 → 2 := fun hiso ↦ le_antisymm
    (V.opNorm_le_bound zero_le_one fun x ↦ by rw [one_mul, hiso.norm_map_of_map_zero V.map_zero])
    hV.one_le_opNorm
  tfae_have 2 → 1 := fun hnorm ↦
    le_antisymm (V.numericalRadius_le_opNorm.trans_eq hnorm) hV.one_le_numericalRadius
  tfae_have 1 → 3 := fun hw ↦ AddMonoidHomClass.isometry_of_norm V fun x ↦ by
    refine le_antisymm ((sq_le_sq₀ (norm_nonneg (V x)) (norm_nonneg x)).mp ?_)
      (hV.norm_le_norm_apply x)
    by_contra hgt; push Not at hgt
    have hdiff_pos : 0 < ‖V x‖ ^ 2 - ‖x‖ ^ 2 := sub_pos.mpr hgt
    obtain ⟨n, hn⟩ := exists_nat_gt ((4 * ‖x‖ ^ 2) / (‖V x‖ ^ 2 - ‖x‖ ^ 2))
    have hvn_norm : ‖V ^ n‖ ≤ 2 :=
      (V ^ n).opNorm_le_two_mul_numericalRadius.trans <| by
        simpa [hw] using
          mul_le_mul_of_nonneg_left (V.numericalRadius_pow_le_of_seminormed n) zero_le_two
    have hub : ‖(V ^ n) x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
      have h1 : ‖(V ^ n) x‖ ≤ 2 * ‖x‖ :=
        ((V ^ n).le_opNorm x).trans (mul_le_mul_of_nonneg_right hvn_norm (norm_nonneg x))
      calc ‖(V ^ n) x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = 4 * ‖x‖ ^ 2 := by ring
    have hpow := (isTwoIsometry_iff_norm_apply_pow_sq V).mp hV x n
    have hmul := (div_lt_iff₀ hdiff_pos).mp hn
    nlinarith [sq_nonneg ‖x‖]
  tfae_finish

/-- Every isometry on a nontrivial complete complex Hilbert space has numerical radius `1`. -/
theorem numericalRadius_eq_one_of_isometry [Nontrivial H] {V : H →L[ℂ] H} (hV : Isometry V) :
    V.numericalRadius = 1 :=
  le_antisymm (V.numericalRadius_le_opNorm.trans <| V.opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul, hV.norm_map_of_map_zero V.map_zero])
    (IsTwoIsometry.of_isometry hV).one_le_numericalRadius

/-- Every co-isometry on a nontrivial complete complex Hilbert space has numerical radius `1`. -/
theorem IsCoIsometry.numericalRadius_eq_one [Nontrivial H] {V : H →L[ℂ] H} (hV : V.IsCoIsometry) :
    V.numericalRadius = 1 := by
  rw [← V.numericalRadius_adjoint]; exact numericalRadius_eq_one_of_isometry hV

/-- The numerical radius is multiplicative on isometries on any complete complex Hilbert space:
`(V₁ ∘L V₂).numericalRadius = V₁.numericalRadius * V₂.numericalRadius`. -/
theorem numericalRadius_comp_of_isometry {V₁ V₂ : H →L[ℂ] H} (h₁ : Isometry V₁)
    (h₂ : Isometry V₂) :
    (V₁ ∘L V₂).numericalRadius = V₁.numericalRadius * V₂.numericalRadius := by
  by_cases hsub : Subsingleton H
  · simp [numericalRadius_eq_zero_of_subsingleton]
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    have hcomp : Isometry (V₁ ∘L V₂) := h₁.comp h₂
    rw [numericalRadius_eq_one_of_isometry hcomp, numericalRadius_eq_one_of_isometry h₁,
      numericalRadius_eq_one_of_isometry h₂, mul_one]

/-- Every shift on a nontrivial complete complex Hilbert space has numerical radius `1`. -/
theorem IsShift.numericalRadius_eq_one [Nontrivial H] {T : H →L[ℂ] H} (hT : T.IsShift) :
    T.numericalRadius = 1 := numericalRadius_eq_one_of_isometry hT.1

/-- Every co-shift on a nontrivial complete complex Hilbert space has numerical radius `1`. -/
theorem IsCoShift.numericalRadius_eq_one [Nontrivial H] {T : H →L[ℂ] H} (hT : T.IsCoShift) :
    T.numericalRadius = 1 := (show T.IsCoIsometry from hT.1).numericalRadius_eq_one

/-- **Submultiplicativity of numerical radius for commuting factors of an isometry**: if `T₁, T₂`
commute on a complete complex Hilbert space and `T₁ ∘L T₂` is an isometry, then
`(T₁ ∘L T₂).numericalRadius ≤ T₁.numericalRadius * T₂.numericalRadius`. -/
theorem numericalRadius_comp_le_of_commute_of_isometry {T₁ T₂ : H →L[ℂ] H}
    (hcomm : Commute T₁ T₂) (hiso : Isometry (T₁ ∘L T₂)) :
    (T₁ ∘L T₂).numericalRadius ≤ T₁.numericalRadius * T₂.numericalRadius := by
  by_cases hsub : Subsingleton H
  · simp [numericalRadius_eq_zero_of_subsingleton]
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    rw [numericalRadius_eq_one_of_isometry hiso]
    have hprod_ge : ∀ᶠ n : ℕ in atTop,
        (1 : ℝ≥0∞) ≤
          (‖T₁ ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) * (‖T₂ ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 : (1 : ℝ≥0∞) ≤ (‖T₁ ^ n‖₊ : ℝ≥0∞) * (‖T₂ ^ n‖₊ : ℝ≥0∞) := by
        have hn_norm : (1 : ℝ) ≤ ‖(T₁ ∘L T₂) ^ n‖ :=
          (IsTwoIsometry.of_isometry hiso).one_le_norm_pow n
        have hmul_le : ‖(T₁ ∘L T₂) ^ n‖ ≤ ‖T₁ ^ n‖ * ‖T₂ ^ n‖ := by
          change ‖(T₁ * T₂) ^ n‖ ≤ _; rw [hcomm.mul_pow n]; exact norm_mul_le (T₁ ^ n) (T₂ ^ n)
        have h1' : (1 : ℝ≥0) ≤ ‖T₁ ^ n‖₊ * ‖T₂ ^ n‖₊ := by exact_mod_cast hn_norm.trans hmul_le
        exact_mod_cast h1'
      calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ (1 / (n : ℝ)) := (ENNReal.one_rpow _).symm
        _ ≤ ((‖T₁ ^ n‖₊ : ℝ≥0∞) * (‖T₂ ^ n‖₊ : ℝ≥0∞)) ^ (1 / (n : ℝ)) :=
            ENNReal.rpow_le_rpow h1 (by positivity)
        _ = (‖T₁ ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) * (‖T₂ ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    have htend := ENNReal.Tendsto.mul
      (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius T₁)
      (Or.inr T₂.spectralRadius_ne_top)
      (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius T₂)
      (Or.inr T₁.spectralRadius_ne_top)
    have hsr_real : 1 ≤ (spectralRadius ℂ T₁).toReal * (spectralRadius ℂ T₂).toReal := by
      simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono
        (ENNReal.mul_ne_top T₁.spectralRadius_ne_top T₂.spectralRadius_ne_top)
        (ge_of_tendsto htend hprod_ge)
    exact hsr_real.trans <| mul_le_mul T₁.toReal_spectralRadius_le_numericalRadius
      T₂.toReal_spectralRadius_le_numericalRadius ENNReal.toReal_nonneg T₁.numericalRadius_nonneg

/-- **Submultiplicativity of numerical radius for commuting factors of a shift**: if `T₁, T₂`
commute on a complete complex Hilbert space and `T₁ ∘L T₂` is a shift, then
`(T₁ ∘L T₂).numericalRadius ≤ T₁.numericalRadius * T₂.numericalRadius`. -/
theorem numericalRadius_comp_le_of_commute_of_isShift {T₁ T₂ : H →L[ℂ] H}
    (hcomm : Commute T₁ T₂) (hshift : (T₁ ∘L T₂).IsShift) :
    (T₁ ∘L T₂).numericalRadius ≤ T₁.numericalRadius * T₂.numericalRadius :=
  numericalRadius_comp_le_of_commute_of_isometry hcomm hshift.1

end ComplexShiftsAndTwoIsometries

/-! ### Unilateral Shift and Weighted Dirichlet Shift on `ℓ²(ℕ, ℂ)` -/

section SequenceShifts

private lemma l2_summable_norm_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
  simpa [Real.rpow_two] using x.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma l2_norm_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) : ‖x‖ ^ 2 = ∑' k : ℕ, ‖x k‖ ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x

private lemma nontrivial_l2Nat : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
  ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ by
    simpa using congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z 0) h⟩⟩

private lemma unilateralShift_pow_apply_lt (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∀ (n j : ℕ), j < n → (unilateralShift ^ n) x j = 0
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, 0, _ => by rw [pow_succ', mul_def, comp_apply, unilateralShift_apply_zero]
  | n + 1, j + 1, hj => by
      rw [pow_succ', mul_def, comp_apply, unilateralShift_apply_succ]
      exact unilateralShift_pow_apply_lt x n j (Nat.lt_of_succ_lt_succ hj)

/-- `unilateralShift` on `lp (fun _ : ℕ ↦ ℂ) 2` is a shift (`IsShift`). -/
theorem isShift_unilateralShift : unilateralShift.IsShift := by
  rw [isShift_iff_iInf_range_pow_eq_bot]
  have hiso : Isometry unilateralShift :=
    (isometry_iff_adjoint_comp_eq_one unilateralShift).mpr
      isMaximalPartialIsometry_unilateralShift.2.1
  refine ⟨hiso, (Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_⟩
  apply lp.ext; funext j
  let R : ℕ → Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun n ↦
    LinearMap.range (unilateralShift ^ n).toLinearMap
  obtain ⟨z, hz⟩ := (Submodule.mem_iInf R).mp hy (j + 1)
  have hj := unilateralShift_pow_apply_lt z (j + 1) j (Nat.lt_succ_self j)
  rw [coe_coe] at hz; rw [hz] at hj; simpa [lp.coeFn_zero] using hj

/-- `unilateralShift` has numerical radius `1`. -/
@[simp] theorem numericalRadius_unilateralShift : unilateralShift.numericalRadius = 1 := by
  have := nontrivial_l2Nat; exact isShift_unilateralShift.numericalRadius_eq_one

/-- `unilateralShift` has Crawford number `0`. -/
@[simp] theorem crawfordNumber_unilateralShift : unilateralShift.crawfordNumber = 0 :=
  isShift_unilateralShift.crawfordNumber_eq_zero

private noncomputable def dirichletWeight (i : ℕ) : ℝ :=
  if i = 0 then 0 else √(((i : ℝ) + 1) / (i : ℝ))

private lemma dirichletWeight_zero : dirichletWeight 0 = 0 := rfl

private lemma dirichletWeight_succ (k : ℕ) :
    dirichletWeight (k + 1) = √(((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
  simp [dirichletWeight, add_assoc, one_add_one_eq_two]

private lemma dirichletWeight_nonneg (i : ℕ) : 0 ≤ dirichletWeight i := by
  by_cases hi : i = 0
  · simp [dirichletWeight, hi]
  · simp only [dirichletWeight, hi, ↓reduceIte]; exact Real.sqrt_nonneg _

private lemma dirichletWeight_le_sqrt_two (i : ℕ) : dirichletWeight i ≤ √2 := by
  rcases i with _ | k
  · simp [dirichletWeight]
  · rw [dirichletWeight_succ]
    exact Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity)).mpr (by linarith))

private lemma norm_dirichletTerm_sq_le (x : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    ‖(dirichletWeight i : ℂ) * unilateralShift x i‖ ^ 2 ≤ 2 * ‖unilateralShift x i‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (dirichletWeight_nonneg i), mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hle := pow_le_pow_left₀ (dirichletWeight_nonneg i) (dirichletWeight_le_sqrt_two i) 2
  rwa [Real.sq_sqrt zero_le_two] at hle

private lemma memℓp_weightedDirichletShift (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun i : ℕ ↦ (dirichletWeight i : ℂ) * unilateralShift x i) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (norm_dirichletTerm_sq_le x)
    ((l2_summable_norm_sq (unilateralShift x)).mul_left 2)

/-- The *weighted Dirichlet shift* on `lp (fun _ : ℕ ↦ ℂ) 2`, sending
`eₖ ↦ √((k + 2) / (k + 1)) eₖ₊₁`: a canonical non-isometric pure two-isometry with operator norm
`√2`, numerical radius strictly greater than `1`, and Crawford number `0`. -/
noncomputable def weightedDirichletShift :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ (dirichletWeight i : ℂ) * unilateralShift x i,
        memℓp_weightedDirichletShift x⟩
      map_add' := fun x y ↦ by
        apply lp.ext; funext i; simp only [lp.coeFn_add, Pi.add_apply, map_add, mul_add]
      map_smul' := fun c x ↦ by
        apply lp.ext; funext i
        simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul,
          mul_left_comm] }
    (√2)
    (fun x ↦ by
      have hux : ‖unilateralShift x‖ = ‖x‖ :=
        isShift_unilateralShift.1.norm_map_of_map_zero unilateralShift.map_zero x
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt zero_le_two, l2_norm_sq,
        ← hux, l2_norm_sq (unilateralShift x), ← tsum_mul_left]
      exact (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (norm_dirichletTerm_sq_le x)
        ((l2_summable_norm_sq (unilateralShift x)).mul_left 2)).tsum_le_tsum
        (norm_dirichletTerm_sq_le x) ((l2_summable_norm_sq (unilateralShift x)).mul_left 2))

/-- Evaluation of `weightedDirichletShift` at index `0`. -/
@[simp] theorem weightedDirichletShift_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    weightedDirichletShift x 0 = 0 := by
  change (dirichletWeight 0 : ℂ) * unilateralShift x 0 = 0; simp [dirichletWeight_zero]

/-- Evaluation of `weightedDirichletShift` at index `k + 1`. -/
@[simp] theorem weightedDirichletShift_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    weightedDirichletShift x (k + 1) = (√(((k : ℝ) + 2) / ((k : ℝ) + 1)) : ℂ) * x k := by
  change (dirichletWeight (k + 1) : ℂ) * unilateralShift x (k + 1) = _
  rw [dirichletWeight_succ, unilateralShift_apply_succ]

private lemma norm_weightedDirichletShift_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖weightedDirichletShift x‖ ^ 2 = ∑' k : ℕ, (((k : ℝ) + 2) / ((k : ℝ) + 1)) * ‖x k‖ ^ 2 := by
  rw [l2_norm_sq (weightedDirichletShift x),
    ← (l2_summable_norm_sq (weightedDirichletShift x)).sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, weightedDirichletShift_apply_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  refine tsum_congr fun k ↦ ?_
  rw [weightedDirichletShift_apply_succ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  push_cast; rw [Real.sq_sqrt (by positivity)]

private lemma summable_rat_weight_norm_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) {c : ℝ} (hc : 1 ≤ c) :
    Summable (fun k : ℕ ↦ (((k : ℝ) + c) / ((k : ℝ) + 1)) * ‖x k‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (div_nonneg (by linarith) (by positivity))
      (sq_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
      (sq_nonneg _))
    ((l2_summable_norm_sq x).mul_left c)

private lemma weightedDirichletShift_pow_apply_lt (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∀ (n j : ℕ), j < n → (weightedDirichletShift ^ n) x j = 0
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, 0, _ => by rw [pow_succ', mul_def, comp_apply, weightedDirichletShift_apply_zero]
  | n + 1, j + 1, hj => by
      rw [pow_succ', mul_def, comp_apply, weightedDirichletShift_apply_succ,
        weightedDirichletShift_pow_apply_lt x n j (Nat.lt_of_succ_lt_succ hj), mul_zero]

/-- `weightedDirichletShift` is a pure two-isometry on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isPureTwoIsometry_weightedDirichletShift : weightedDirichletShift.IsPureTwoIsometry := by
  refine ⟨(isTwoIsometry_iff_norm_sq weightedDirichletShift).mpr fun x ↦ ?_,
    (isPureOperator_iff weightedDirichletShift).mpr ((Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_)⟩
  · have hx_sum := l2_summable_norm_sq x
    have hD2x : ‖(weightedDirichletShift ^ 2) x‖ ^ 2 =
        ∑' k : ℕ, (((k : ℝ) + 3) / ((k : ℝ) + 1)) * ‖x k‖ ^ 2 := by
      change ‖weightedDirichletShift (weightedDirichletShift x)‖ ^ 2 = _
      rw [norm_weightedDirichletShift_sq (weightedDirichletShift x),
        ← (summable_rat_weight_norm_sq (weightedDirichletShift x)
          (by norm_num : (1 : ℝ) ≤ 2)).sum_add_tsum_nat_add 1]
      simp only [Finset.sum_range_one, weightedDirichletShift_apply_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
      refine tsum_congr fun k ↦ ?_
      rw [weightedDirichletShift_apply_succ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
      push_cast
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hk2 : (1 + (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk1, hk2]; ring
    have hs1 := summable_rat_weight_norm_sq x (by norm_num : (1 : ℝ) ≤ 2)
    have hs2 := summable_rat_weight_norm_sq x (by norm_num : (1 : ℝ) ≤ 3)
    rw [hD2x, norm_weightedDirichletShift_sq x, l2_norm_sq x, ← tsum_mul_left,
      ← hs2.tsum_sub (hs1.mul_left 2), ← (hs2.sub (hs1.mul_left 2)).tsum_add hx_sum]
    convert tsum_zero with k
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk1]; ring
  · apply lp.ext; funext j
    let R : ℕ → Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun n ↦
      LinearMap.range (weightedDirichletShift ^ n).toLinearMap
    obtain ⟨z, hz⟩ := (Submodule.mem_iInf R).mp hy (j + 1)
    have hj := weightedDirichletShift_pow_apply_lt z (j + 1) j (Nat.lt_succ_self j)
    rw [coe_coe] at hz; rw [hz] at hj; simpa [lp.coeFn_zero] using hj

/-- `weightedDirichletShift` has operator norm `√2`. -/
@[simp] theorem norm_weightedDirichletShift : ‖weightedDirichletShift‖ = √2 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg 2) _) ?_
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hDe₀ : ‖weightedDirichletShift e₀‖ ^ 2 = 2 := by
    rw [norm_weightedDirichletShift_sq e₀, tsum_eq_single 0]
    · simp [e₀]
    · intro k hk; simp [e₀, hk]
  have hDe₀_norm : ‖weightedDirichletShift e₀‖ = √2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hDe₀]
  have hle := weightedDirichletShift.le_opNorm e₀
  rwa [hDe₀_norm, he₀_norm, mul_one] at hle

/-- `weightedDirichletShift` is a pure two-isometry whose numerical radius is strictly greater than
`1`. -/
theorem one_lt_numericalRadius_weightedDirichletShift :
    1 < weightedDirichletShift.numericalRadius := by
  have := nontrivial_l2Nat
  refine lt_of_le_of_ne isPureTwoIsometry_weightedDirichletShift.1.one_le_numericalRadius
    fun heq ↦ ?_
  have hnorm1 : ‖weightedDirichletShift‖ = 1 :=
    ((isPureTwoIsometry_weightedDirichletShift.1.isometry_tfae).out 1 2).mp heq.symm
  rw [norm_weightedDirichletShift] at hnorm1
  have hsq := congrArg (· ^ 2) hnorm1
  rw [Real.sq_sqrt zero_le_two] at hsq; norm_num at hsq

/-- `weightedDirichletShift` has Crawford number `0`. -/
@[simp] theorem crawfordNumber_weightedDirichletShift :
    weightedDirichletShift.crawfordNumber = 0 :=
  isPureTwoIsometry_weightedDirichletShift.crawfordNumber_eq_zero

end SequenceShifts

end ContinuousLinearMap
