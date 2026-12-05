module

public import PaperLib.LinearAlgebra.StructuredTensor.Dominance
public import Mathlib.Order.Interval.Basic

/-!
# Interval Cubic Tensors, Power P-Tensors, and Rohn Corner Criteria

Reusable foundations for interval cubic tensors `PaperLib.IntervalTensor m n R`, Ding–Luo–Qi
power $P$-tensors `PaperLib.CubicTensor.IsPowPTensor`, mode permutations
`PaperLib.CubicTensor.permModes`, Rohn corner tensors `PaperLib.IntervalTensor.corner`, and
even-order corner equivalences.

## Main definitions

* **Power $P$-tensors and mode permutations**: `PaperLib.CubicTensor.IsPowPTensor` and
  `PaperLib.CubicTensor.permModes`.
* **Interval cubic tensors**: `PaperLib.IntervalTensor`, `PaperLib.IntervalTensor.lower`,
  `PaperLib.IntervalTensor.upper`, `PaperLib.IntervalTensor.ofBounds`,
  `PaperLib.IntervalTensor.pure`, `PaperLib.IntervalTensor.permModes`,
  `PaperLib.IntervalTensor.center`, `PaperLib.IntervalTensor.radius`,
  `PaperLib.IntervalTensor.IsSymmetric`, `PaperLib.IntervalTensor.signDiagMatrix`,
  `PaperLib.IntervalTensor.corner`.
* **Interval positivity classes**: `PaperLib.IntervalTensor.IsIntervalZTensor`,
  `PaperLib.IntervalTensor.IsIntervalPTensor`, `PaperLib.IntervalTensor.IsIntervalPowPTensor`,
  `PaperLib.IntervalTensor.IsIntervalPosDef`.

## Main results

* **Power $P$-tensor criteria**: `PaperLib.CubicTensor.isPowPTensor_iff_isPTensor_of_even`,
  `PaperLib.CubicTensor.IsPosDef.isPowPTensor`, `PaperLib.CubicTensor.IsPowPTensor.diag_pos`,
  `PaperLib.CubicTensor.IsSymmetric.isPowPTensor_iff_isPosDef_of_even`,
  `PaperLib.CubicTensor.isPowPTensor_identity`, `PaperLib.CubicTensor.rowSum_permModes`,
  `PaperLib.CubicTensor.IsSymmetric.permModes`.
* **Corner equivalences**: `PaperLib.IntervalTensor.corner_mem`,
  `PaperLib.IntervalTensor.isIntervalZTensor_iff_upper`,
  `PaperLib.IntervalTensor.isIntervalPosDef_iff_forall_corner`,
  `PaperLib.IntervalTensor.isIntervalPowPTensor_iff_forall_corner_of_even`,
  `PaperLib.IntervalTensor.isIntervalPTensor_iff_forall_corner_of_even`.
* **Non-vacuity and parity sharpness witnesses**:
  `PaperLib.IntervalTensor.nonDiagIntervalPosWitness`,
  `PaperLib.IntervalTensor.oddOrderCornerWitness`, and
  `PaperLib.IntervalTensor.exists_forall_corner_isPowPTensor_not_isIntervalPowPTensor_odd`.

## References

* W. Ding, Z. Luo, and L. Qi, *$P$-tensors, $P_0$-tensors, and their applications*,
  Linear Algebra Appl. 555 (2018), 336–354. doi:10.1016/j.laa.2018.06.028
* Y. Song and L. Qi, *Properties of some classes of structured tensors*,
  J. Optim. Theory Appl. 165 (2015), 854–873. doi:10.1007/s10957-014-0616-5
* J. Rohn, *Systems of linear interval equations*, Linear Algebra Appl. 126 (1989), 39–78.
  doi:10.1016/0024-3795(89)90004-9
* J. Rohn, *Positive definiteness and stability of interval matrices*,
  SIAM J. Matrix Anal. Appl. 15 (1994), 175–184. doi:10.1137/s0895479891219216
* L. Qi and Z. Luo, *Tensor Analysis: Spectral Theory and Special Tensors*, SIAM, 2017.
  doi:10.1137/1.9781611974751
-/

public section

open scoped Matrix

namespace PaperLib.CubicTensor

open _root_.CubicTensor

/-! ### Section 1: Ding–Luo–Qi power P-tensors and mode permutations -/

section PowerPTensor
variable {m n : ℕ}

/-- A real cubic tensor `A : CubicTensor m n ℝ` is a **power P-tensor** (Ding–Luo–Qi) if every
nonzero `x : Fin n → ℝ` has a coordinate `i : Fin n` with `0 < x i ^ (m - 1) * A.vecContract x i`.
For even `m > 0`, this coincides with `CubicTensor.IsPTensor`. -/
@[expose] def IsPowPTensor (A : _root_.CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, 0 < x i ^ (m - 1) * A.vecContract x i

/-- Definitional expansion of `CubicTensor.IsPowPTensor`. -/
theorem isPowPTensor_def (A : _root_.CubicTensor m n ℝ) :
    IsPowPTensor A =
      (∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, 0 < x i ^ (m - 1) * A.vecContract x i) := rfl

/-- Characterization of `CubicTensor.IsPowPTensor`. -/
@[grind =] theorem isPowPTensor_iff (A : _root_.CubicTensor m n ℝ) :
    IsPowPTensor A ↔
      ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, 0 < x i ^ (m - 1) * A.vecContract x i := Iff.rfl

private lemma even_sub_two_pow_pos_of_ne {a : ℝ} (he : Even m) (hm : 0 < m) (ha : a ≠ 0) :
    0 < a ^ (m - 2) := by
  have he2 : Even (m - 2) := by rcases he with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
  exact he2.pow_pos ha

private lemma pow_pred_eq_pow_sub_two_mul {a : ℝ} (hm2 : 2 ≤ m) :
    a ^ (m - 1) = a ^ (m - 2) * a := by
  rw [← pow_succ, show m - 2 + 1 = m - 1 from by omega]

/-- For even order `m > 0`, `IsPowPTensor` coincides with Song–Qi's `IsPTensor`. -/
theorem isPowPTensor_iff_isPTensor_of_even (he : Even m) (hm : 0 < m)
    (A : _root_.CubicTensor m n ℝ) :
    IsPowPTensor A ↔ A.IsPTensor := by
  have hm2 : 2 ≤ m := by rcases he with ⟨k, rfl⟩; omega
  constructor <;> intro h x hx <;> obtain ⟨i, hi⟩ := h x hx
  · have hxi : x i ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by omega : m - 1 ≠ 0), zero_mul] at hi; exact lt_irrefl 0 hi
    have hmul : x i ^ (m - 1) * A.vecContract x i = x i ^ (m - 2) * (x i * A.vecContract x i) := by
      rw [pow_pred_eq_pow_sub_two_mul hm2, mul_assoc]
    rw [hmul] at hi
    exact ⟨i, pos_of_mul_pos_right hi (even_sub_two_pow_pos_of_ne he hm hxi).le⟩
  · have hxi : x i ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hi; exact lt_irrefl 0 hi
    refine ⟨i, ?_⟩
    rw [pow_pred_eq_pow_sub_two_mul hm2, mul_assoc]
    exact mul_pos (even_sub_two_pow_pos_of_ne he hm hxi) hi

/-- For order `m = 2`, `IsPowPTensor` coincides with `IsPTensor`. -/
theorem isPowPTensor_two_iff (A : _root_.CubicTensor 2 n ℝ) : IsPowPTensor A ↔ A.IsPTensor :=
  isPowPTensor_iff_isPTensor_of_even ⟨1, rfl⟩ (by decide) A

private lemma single_one_ne_zero' (i : Fin n) : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := fun h ↦ by
  have hi := congrFun h i; simp at hi

private lemma vecContract_single_one_self' (hm : 0 < m) (A : _root_.CubicTensor m n ℝ) (i : Fin n) :
    A.vecContract (Pi.single i 1) i = A (fun _ ↦ i) := by
  rw [vecContract_apply_of_pos hm, Finset.sum_eq_single (fun _ : Fin m ↦ i)]
  · simp
  · intro idx _ hne; split_ifs with h0
    · by_contra hmul0
      have hall : ∀ k : Fin m, idx k = i := fun k ↦ by
        by_contra hki
        have hkne : k ≠ ⟨0, hm⟩ := fun hk0 ↦ hki (by simpa [hk0] using h0)
        exact hmul0 (by
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ k⟩)
            (by simp [Pi.single_eq_of_ne hki]), mul_zero])
      exact hne (funext hall)
    · rfl
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Diagonal entries of a power P-tensor of order `2 ≤ m` are strictly positive. -/
theorem IsPowPTensor.diag_pos (hm : 2 ≤ m) {A : _root_.CubicTensor m n ℝ} (hA : IsPowPTensor A)
    (i : Fin n) : 0 < A (fun _ ↦ i) := by
  obtain ⟨j, hj⟩ := hA (Pi.single i 1) (single_one_ne_zero' i)
  have hji : j = i := by
    by_contra hne
    have h0 : (Pi.single i (1 : ℝ) : Fin n → ℝ) j = 0 := Pi.single_eq_of_ne hne 1
    rw [h0, zero_pow (by omega : m - 1 ≠ 0), zero_mul] at hj
    exact lt_irrefl 0 hj
  subst hji
  rwa [Pi.single_eq_same, one_pow, one_mul, vecContract_single_one_self' (by omega) A j] at hj

/-- For an even-order (`0 < m`) symmetric tensor, `IsPowPTensor` is equivalent to `IsPosDef`. -/
theorem IsSymmetric.isPowPTensor_iff_isPosDef_of_even (he : Even m) (hm : 0 < m)
    {A : _root_.CubicTensor m n ℝ} (hA : A.IsSymmetric) : IsPowPTensor A ↔ A.IsPosDef := by
  rw [isPowPTensor_iff_isPTensor_of_even he hm, hA.isPTensor_iff_isPosDef hm]

/-- Every positive definite tensor of even order `0 < m` is a power P-tensor. -/
theorem IsPosDef.isPowPTensor (he : Even m) (hm : 0 < m) {A : _root_.CubicTensor m n ℝ}
    (hA : A.IsPosDef) : IsPowPTensor A :=
  (isPowPTensor_iff_isPTensor_of_even he hm A).mpr (hA.isPTensor hm)

/-- The identity cubic tensor is a power P-tensor when `0 < m` and `m` is odd or even (hence for
every `0 < m`). -/
theorem isPowPTensor_identity (hm : 0 < m) :
    IsPowPTensor (identity m n : _root_.CubicTensor m n ℝ) := by
  rcases Nat.even_or_odd m with he | ho
  · exact IsPosDef.isPowPTensor he hm (isPosDef_identity he hm)
  · intro x hx
    by_contra hno; push Not at hno
    have he1 : Even (m - 1) := by rcases ho with ⟨k, rfl⟩; exact ⟨k, by omega⟩
    have hsum : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨i, hi⟩ := hsum
    have hpos : 0 < x i ^ (m - 1) * (identity m n : _root_.CubicTensor m n ℝ).vecContract x i := by
      rw [identity_def, vecContract_diagonal hm, one_mul, ← pow_add]
      have he2 : Even (m - 1 + (m - 1)) := he1.add he1
      exact he2.pow_pos hi
    exact (hno i).not_gt hpos

/-- For positive odd `m`, `identity m n` is a power P-tensor that is not a Song–Qi P-tensor
when `0 < n`. -/
theorem isPowPTensor_not_isPTensor_identity_of_odd (ho : Odd m) (hm : 0 < m) (hn : 0 < n) :
    IsPowPTensor (identity m n : _root_.CubicTensor m n ℝ) ∧
      ¬ (identity m n : _root_.CubicTensor m n ℝ).IsPTensor :=
  ⟨isPowPTensor_identity hm, not_isPTensor_of_odd ho hn _⟩

end PowerPTensor

/-! ### Section 2: Mode permutations of cubic tensors -/

section PermModes
variable {m n : ℕ} {R : Type*}

/-- Mode-permuted cubic tensor `(A.permModes σ) idx = A (idx ∘ σ)` for `σ : Equiv.Perm (Fin m)`.
-/
@[expose] def permModes (A : _root_.CubicTensor m n R) (σ : Equiv.Perm (Fin m)) :
    _root_.CubicTensor m n R :=
  fun idx ↦ A (idx ∘ σ)

/-- Definitional expansion of `CubicTensor.permModes`. -/
theorem permModes_def (A : _root_.CubicTensor m n R) (σ : Equiv.Perm (Fin m)) :
    permModes A σ = fun idx ↦ A (idx ∘ σ) := rfl

/-- Entry evaluation of `CubicTensor.permModes`. -/
@[simp, grind =] theorem permModes_apply (A : _root_.CubicTensor m n R) (σ : Equiv.Perm (Fin m))
    (idx : Fin m → Fin n) : permModes A σ idx = A (idx ∘ σ) := rfl

/-- Permuting by the identity permutation leaves `A` unchanged. -/
@[simp] theorem permModes_one (A : _root_.CubicTensor m n R) : permModes A 1 = A := rfl

/-- Composition law for `CubicTensor.permModes`. -/
theorem permModes_permModes (A : _root_.CubicTensor m n R) (σ τ : Equiv.Perm (Fin m)) :
    permModes (permModes A σ) τ = permModes A (τ * σ) := by
  funext idx; rfl

/-- Mode permutation preserves tensor symmetry. -/
theorem IsSymmetric.permModes {A : _root_.CubicTensor m n R} (hA : A.IsSymmetric)
    (σ : Equiv.Perm (Fin m)) : (permModes A σ).IsSymmetric := by
  intro π idx
  rw [permModes_apply, permModes_apply, show (idx ∘ π) ∘ σ = idx ∘ (π * σ) from rfl, hA, hA]

/-- Mode permutation fixing mode `0` preserves every mode-0 row sum when `0 < m`. -/
theorem rowSum_permModes [AddCommMonoid R] (hm : 0 < m) (A : _root_.CubicTensor m n R)
    {σ : Equiv.Perm (Fin m)} (hσ : σ ⟨0, hm⟩ = ⟨0, hm⟩) (i : Fin n) :
    (permModes A σ).rowSum i = A.rowSum i := by
  rw [rowSum_apply_of_pos hm, rowSum_apply_of_pos hm]
  let e : (Fin m → Fin n) ≃ (Fin m → Fin n) :=
    ⟨(· ∘ σ), (· ∘ σ.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun jdx _ ↦ ?_
  have hσ_symm : σ.symm ⟨0, hm⟩ = ⟨0, hm⟩ := σ.symm_apply_eq.mpr hσ.symm
  have hj0 : (e.symm jdx) ⟨0, hm⟩ = jdx ⟨0, hm⟩ := by simp [e, hσ_symm]
  simp only [permModes_apply, hj0]
  split_ifs with hji
  · congr 1; funext k; simp [e]
  · rfl

/-- Monotonicity of `permModes` under componentwise `≤`. -/
theorem permModes_le_permModes [LE R] {A B : _root_.CubicTensor m n R} (hAB : A ≤ B)
    (σ : Equiv.Perm (Fin m)) : permModes A σ ≤ permModes B σ := fun idx ↦ hAB (idx ∘ σ)

end PermModes

end PaperLib.CubicTensor


/-! ### Section 3: Interval cubic tensors, Rohn corners, and interval positivity -/

namespace PaperLib

/-- A nonempty closed interval tensor `[lower, upper]` of order-`m`, dimension-`n` cubic tensors
over `R`, realized on Mathlib's `NonemptyInterval (CubicTensor m n R)`. -/
abbrev IntervalTensor (m n : ℕ) (R : Type*) [LE R] :=
  NonemptyInterval (_root_.CubicTensor m n R)

namespace IntervalTensor

section CoreAPI
variable {m n : ℕ} {R : Type*}

/-- The lower endpoint tensor `lower` of an interval tensor `AI : IntervalTensor m n R`. -/
@[expose] def lower [LE R] (AI : IntervalTensor m n R) : _root_.CubicTensor m n R := AI.fst

/-- The upper endpoint tensor `upper` of an interval tensor `AI : IntervalTensor m n R`. -/
@[expose] def upper [LE R] (AI : IntervalTensor m n R) : _root_.CubicTensor m n R := AI.snd

theorem lower_def [LE R] (AI : IntervalTensor m n R) : AI.lower = AI.fst := rfl

theorem upper_def [LE R] (AI : IntervalTensor m n R) : AI.upper = AI.snd := rfl

@[simp, grind =] theorem lower_apply [LE R] (AI : IntervalTensor m n R)
    (idx : Fin m → Fin n) : AI.lower idx = AI.fst idx := rfl

@[simp, grind =] theorem upper_apply [LE R] (AI : IntervalTensor m n R)
    (idx : Fin m → Fin n) : AI.upper idx = AI.snd idx := rfl

/-- Construct an `IntervalTensor m n R` from lower and upper bounds `L ≤ U`. -/
@[expose] def ofBounds [LE R] (L U : _root_.CubicTensor m n R) (hLU : L ≤ U) :
    IntervalTensor m n R :=
  ⟨⟨L, U⟩, hLU⟩

theorem ofBounds_def [LE R] (L U : _root_.CubicTensor m n R) (hLU : L ≤ U) :
    ofBounds L U hLU = ⟨⟨L, U⟩, hLU⟩ := rfl

@[simp, grind =] theorem lower_ofBounds [LE R] (L U : _root_.CubicTensor m n R) (hLU : L ≤ U) :
    (ofBounds L U hLU).lower = L := rfl

@[simp, grind =] theorem upper_ofBounds [LE R] (L U : _root_.CubicTensor m n R) (hLU : L ≤ U) :
    (ofBounds L U hLU).upper = U := rfl

/-- Lower bound is entrywise `≤` upper bound. -/
theorem lower_le_upper [LE R] (AI : IntervalTensor m n R) : AI.lower ≤ AI.upper := AI.fst_le_snd

/-- Extensionality for `IntervalTensor m n R` via its lower and upper endpoints. -/
@[ext] theorem ext [LE R] {AI BI : IntervalTensor m n R}
    (hl : AI.lower = BI.lower) (hu : AI.upper = BI.upper) : AI = BI :=
  NonemptyInterval.ext (Prod.ext hl hu)

/-- Singleton interval tensor `[A, A]`. -/
@[expose] def pure [Preorder R] (A : _root_.CubicTensor m n R) : IntervalTensor m n R :=
  NonemptyInterval.pure A

theorem pure_def [Preorder R] (A : _root_.CubicTensor m n R) :
    pure A = NonemptyInterval.pure A := rfl

@[simp, grind =] theorem lower_pure [Preorder R] (A : _root_.CubicTensor m n R) :
    (pure A).lower = A := rfl

@[simp, grind =] theorem upper_pure [Preorder R] (A : _root_.CubicTensor m n R) :
    (pure A).upper = A := rfl

/-- Membership characterization for `A ∈ AI` in an interval tensor over a partial order. -/
@[simp, grind =] theorem mem_iff [PartialOrder R] {AI : IntervalTensor m n R}
    {A : _root_.CubicTensor m n R} : A ∈ AI ↔ AI.lower ≤ A ∧ A ≤ AI.upper := Iff.rfl

/-- Lower bound belongs to the interval tensor. -/
theorem lower_mem [PartialOrder R] (AI : IntervalTensor m n R) : AI.lower ∈ AI :=
  ⟨le_rfl, AI.lower_le_upper⟩

/-- Upper bound belongs to the interval tensor. -/
theorem upper_mem [PartialOrder R] (AI : IntervalTensor m n R) : AI.upper ∈ AI :=
  ⟨AI.lower_le_upper, le_rfl⟩

/-- Entrywise monotonicity of row sums across interval tensors. -/
theorem rowSum_mono [AddCommMonoid R] [PartialOrder R] [AddLeftMono R]
    {AI : IntervalTensor m n R} {A : _root_.CubicTensor m n R} (hA : A ∈ AI) (i : Fin n) :
    AI.lower.rowSum i ≤ A.rowSum i ∧ A.rowSum i ≤ AI.upper.rowSum i := by
  by_cases hm : 0 < m
  · simp only [_root_.CubicTensor.rowSum_apply_of_pos hm]
    refine ⟨Finset.sum_le_sum fun idx _ ↦ ?_, Finset.sum_le_sum fun idx _ ↦ ?_⟩ <;>
      split_ifs <;> simp [hA.1 _, hA.2 _]
  · simp [_root_.CubicTensor.rowSum_def, hm]

/-- Mode-permuted interval tensor `[AI.lower.permModes σ, AI.upper.permModes σ]`. -/
@[expose] def permModes [LE R] (AI : IntervalTensor m n R) (σ : Equiv.Perm (Fin m)) :
    IntervalTensor m n R :=
  ofBounds (CubicTensor.permModes AI.lower σ) (CubicTensor.permModes AI.upper σ)
    (CubicTensor.permModes_le_permModes AI.lower_le_upper σ)

theorem permModes_def [LE R] (AI : IntervalTensor m n R) (σ : Equiv.Perm (Fin m)) :
    AI.permModes σ = ofBounds (CubicTensor.permModes AI.lower σ) (CubicTensor.permModes AI.upper σ)
      (CubicTensor.permModes_le_permModes AI.lower_le_upper σ) := rfl

@[simp, grind =] theorem lower_permModes [LE R] (AI : IntervalTensor m n R)
    (σ : Equiv.Perm (Fin m)) : (AI.permModes σ).lower = CubicTensor.permModes AI.lower σ := rfl

@[simp, grind =] theorem upper_permModes [LE R] (AI : IntervalTensor m n R)
    (σ : Equiv.Perm (Fin m)) : (AI.permModes σ).upper = CubicTensor.permModes AI.upper σ := rfl

/-- Membership in `AI.permModes σ` via inverse permutation. -/
theorem mem_permModes_iff [PartialOrder R] (AI : IntervalTensor m n R) (σ : Equiv.Perm (Fin m))
    (B : _root_.CubicTensor m n R) : B ∈ AI.permModes σ ↔ CubicTensor.permModes B σ.symm ∈ AI := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩
    · have hl := h1 (idx ∘ σ.symm)
      change (AI.permModes σ).lower (idx ∘ σ.symm) ≤ B (idx ∘ σ.symm) at hl
      rw [lower_permModes, CubicTensor.permModes_apply] at hl
      simpa [CubicTensor.permModes_apply, Function.comp_assoc] using hl
    · have hu := h2 (idx ∘ σ.symm)
      change B (idx ∘ σ.symm) ≤ (AI.permModes σ).upper (idx ∘ σ.symm) at hu
      rw [upper_permModes, CubicTensor.permModes_apply] at hu
      simpa [CubicTensor.permModes_apply, Function.comp_assoc] using hu
  · intro ⟨h1, h2⟩
    refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩
    · have hl := h1 (idx ∘ σ)
      change (AI.permModes σ).lower idx ≤ B idx
      rw [lower_permModes, CubicTensor.permModes_apply]
      simpa [CubicTensor.permModes_apply, Function.comp_assoc] using hl
    · have hu := h2 (idx ∘ σ)
      change B idx ≤ (AI.permModes σ).upper idx
      rw [upper_permModes, CubicTensor.permModes_apply]
      simpa [CubicTensor.permModes_apply, Function.comp_assoc] using hu

end CoreAPI

section CenterRadiusAndCorners
variable {m n : ℕ}

/-- Center tensor `A^c = (lower + upper) / 2` of a real interval tensor. -/
@[expose] noncomputable def center (AI : IntervalTensor m n ℝ) : _root_.CubicTensor m n ℝ :=
  fun idx ↦ (AI.lower idx + AI.upper idx) / 2

theorem center_def (AI : IntervalTensor m n ℝ) :
    AI.center = fun idx ↦ (AI.lower idx + AI.upper idx) / 2 := rfl

@[simp, grind =] theorem center_apply (AI : IntervalTensor m n ℝ) (idx : Fin m → Fin n) :
    AI.center idx = (AI.lower idx + AI.upper idx) / 2 := rfl

/-- Radius tensor `Δ = (upper - lower) / 2` of a real interval tensor. -/
@[expose] noncomputable def radius (AI : IntervalTensor m n ℝ) : _root_.CubicTensor m n ℝ :=
  fun idx ↦ (AI.upper idx - AI.lower idx) / 2

theorem radius_def (AI : IntervalTensor m n ℝ) :
    AI.radius = fun idx ↦ (AI.upper idx - AI.lower idx) / 2 := rfl

@[simp, grind =] theorem radius_apply (AI : IntervalTensor m n ℝ) (idx : Fin m → Fin n) :
    AI.radius idx = (AI.upper idx - AI.lower idx) / 2 := rfl

/-- Every entry of the radius tensor `AI.radius` is nonnegative. -/
theorem radius_nonneg (AI : IntervalTensor m n ℝ) (idx : Fin m → Fin n) : 0 ≤ AI.radius idx := by
  rw [radius_apply]; linarith [AI.lower_le_upper idx]

/-- `AI.center - AI.radius = AI.lower`. -/
@[simp, grind =] theorem center_sub_radius (AI : IntervalTensor m n ℝ) :
    AI.center - AI.radius = AI.lower := by
  funext idx; simp only [Pi.sub_apply, center_apply, radius_apply]; ring

/-- `AI.center + AI.radius = AI.upper`. -/
@[simp, grind =] theorem center_add_radius (AI : IntervalTensor m n ℝ) :
    AI.center + AI.radius = AI.upper := by
  funext idx; simp only [Pi.add_apply, center_apply, radius_apply]; ring

/-- Membership in `AI` is equivalent to `|A idx - AI.center idx| ≤ AI.radius idx` everywhere. -/
theorem mem_iff_abs_sub_center_le (AI : IntervalTensor m n ℝ) (A : _root_.CubicTensor m n ℝ) :
    A ∈ AI ↔ ∀ idx : Fin m → Fin n, |A idx - AI.center idx| ≤ AI.radius idx := by
  rw [mem_iff]
  simp only [Pi.le_def, lower_apply, upper_apply, abs_le, center_apply, radius_apply]
  constructor
  · rintro ⟨hl, hu⟩ idx; constructor <;> linarith [hl idx, hu idx]
  · intro h
    refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩ <;> [linarith [(h idx).1]; linarith [(h idx).2]]

/-- A real interval tensor `AI` is **symmetric** if both `AI.center` and `AI.radius` are
symmetric. -/
@[expose] def IsSymmetric (AI : IntervalTensor m n ℝ) : Prop :=
  AI.center.IsSymmetric ∧ AI.radius.IsSymmetric

theorem isSymmetric_def (AI : IntervalTensor m n ℝ) :
    AI.IsSymmetric = (AI.center.IsSymmetric ∧ AI.radius.IsSymmetric) := rfl

@[simp, grind =] theorem isSymmetric_iff (AI : IntervalTensor m n ℝ) :
    AI.IsSymmetric ↔ AI.center.IsSymmetric ∧ AI.radius.IsSymmetric := Iff.rfl

/-- Symmetry of a real interval tensor is equivalent to symmetry of both `lower` and `upper`. -/
theorem isSymmetric_iff_bounds (AI : IntervalTensor m n ℝ) :
    AI.IsSymmetric ↔ AI.lower.IsSymmetric ∧ AI.upper.IsSymmetric := by
  constructor
  · rintro ⟨hc, hr⟩
    refine ⟨?_, ?_⟩
    · rw [← center_sub_radius AI]; exact _root_.CubicTensor.isSymmetric_sub hc hr
    · rw [← center_add_radius AI]; exact _root_.CubicTensor.isSymmetric_add hc hr
  · rintro ⟨hl, hu⟩
    refine ⟨fun π idx ↦ ?_, fun π idx ↦ ?_⟩
    · simp only [center_apply, hl π idx, hu π idx]
    · simp only [radius_apply, hl π idx, hu π idx]

/-- Diagonal sign matrix `T_z = Matrix.diagonal z` associated to `z : Fin n → ℝ`. -/
@[expose] def signDiagMatrix (z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal z

theorem signDiagMatrix_def (z : Fin n → ℝ) : signDiagMatrix z = Matrix.diagonal z := rfl

@[simp, grind =] theorem signDiagMatrix_apply (z : Fin n → ℝ) (i j : Fin n) :
    signDiagMatrix z i j = if i = j then z i else 0 := by
  simp [signDiagMatrix, Matrix.diagonal_apply]

/-- Rohn corner tensor `A^z := A^c - Δ ×_{[m]} diag(z)` for `z : Fin n → ℝ`. -/
@[expose] noncomputable def corner (AI : IntervalTensor m n ℝ) (z : Fin n → ℝ) :
    _root_.CubicTensor m n ℝ :=
  AI.center - AI.radius.allModeMatrixProd (signDiagMatrix z)

theorem corner_def (AI : IntervalTensor m n ℝ) (z : Fin n → ℝ) :
    AI.corner z = AI.center - AI.radius.allModeMatrixProd (signDiagMatrix z) := rfl

private lemma allModeMatrixProd_signDiagMatrix_apply (B : _root_.CubicTensor m n ℝ) (z : Fin n → ℝ)
    (idx : Fin m → Fin n) :
    (B.allModeMatrixProd (signDiagMatrix z)) idx = B idx * ∏ k : Fin m, z (idx k) := by
  rw [_root_.CubicTensor.allModeMatrixProd_apply, Finset.sum_eq_single idx]
  · congr 1; exact Finset.prod_congr rfl fun k _ ↦ by simp
  · intro jdx _ hne
    have hneq : ∃ k : Fin m, idx k ≠ jdx k := by
      by_contra hall; push Not at hall; exact hne (funext fun k ↦ (hall k).symm)
    obtain ⟨k, hk⟩ := hneq
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Entry formula for Rohn corner tensor `AI.corner z`. -/
@[simp, grind =] theorem corner_apply (AI : IntervalTensor m n ℝ) (z : Fin n → ℝ)
    (idx : Fin m → Fin n) :
    AI.corner z idx = AI.center idx - AI.radius idx * ∏ k : Fin m, z (idx k) := by
  simp only [corner_def, Pi.sub_apply, allModeMatrixProd_signDiagMatrix_apply]

/-- Every Rohn corner tensor `AI.corner z` with `∀ j, |z j| = 1` belongs to `AI`. -/
theorem corner_mem (AI : IntervalTensor m n ℝ) {z : Fin n → ℝ} (hz : ∀ j, |z j| = 1) :
    AI.corner z ∈ AI := by
  rw [mem_iff_abs_sub_center_le]
  intro idx
  have hprod : |∏ k : Fin m, z (idx k)| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun k _ ↦ hz (idx k)
  rw [corner_apply, sub_sub_cancel_left, abs_neg, abs_mul, hprod, mul_one,
    abs_of_nonneg (AI.radius_nonneg idx)]

/-- For symmetric `AI`, every Rohn corner tensor `AI.corner z` is symmetric. -/
theorem IsSymmetric.corner {AI : IntervalTensor m n ℝ} (hAI : AI.IsSymmetric) (z : Fin n → ℝ) :
    (AI.corner z).IsSymmetric := by
  rw [corner_def]
  exact _root_.CubicTensor.isSymmetric_sub hAI.1 (hAI.2.allModeMatrixProd (signDiagMatrix z))

end CenterRadiusAndCorners

section IntervalClassesAndCorners
variable {m n : ℕ}

/-- An interval tensor `AI` is an **interval Z-tensor** if every `A ∈ AI` is a Z-tensor. -/
@[expose] def IsIntervalZTensor {R : Type*} [Zero R] [PartialOrder R]
    (AI : IntervalTensor m n R) : Prop :=
  ∀ A : _root_.CubicTensor m n R, A ∈ AI → A.IsZTensor

theorem isIntervalZTensor_def {R : Type*} [Zero R] [PartialOrder R] (AI : IntervalTensor m n R) :
    AI.IsIntervalZTensor = (∀ A : _root_.CubicTensor m n R, A ∈ AI → A.IsZTensor) := rfl

@[grind =] theorem isIntervalZTensor_iff {R : Type*} [Zero R] [PartialOrder R]
    (AI : IntervalTensor m n R) :
    AI.IsIntervalZTensor ↔ ∀ A : _root_.CubicTensor m n R, A ∈ AI → A.IsZTensor := Iff.rfl

/-- An interval tensor `AI` is an **interval P-tensor** if every `A ∈ AI` is a
`CubicTensor.IsPTensor`. -/
@[expose] def IsIntervalPTensor (AI : IntervalTensor m n ℝ) : Prop :=
  ∀ A : _root_.CubicTensor m n ℝ, A ∈ AI → A.IsPTensor

theorem isIntervalPTensor_def (AI : IntervalTensor m n ℝ) :
    AI.IsIntervalPTensor = (∀ A : _root_.CubicTensor m n ℝ, A ∈ AI → A.IsPTensor) := rfl

@[grind =] theorem isIntervalPTensor_iff (AI : IntervalTensor m n ℝ) :
    AI.IsIntervalPTensor ↔ ∀ A : _root_.CubicTensor m n ℝ, A ∈ AI → A.IsPTensor := Iff.rfl

/-- An interval tensor `AI` is an **interval power P-tensor** if every `A ∈ AI` is a Ding–Luo–Qi
power P-tensor (`CubicTensor.IsPowPTensor`). -/
@[expose] def IsIntervalPowPTensor (AI : IntervalTensor m n ℝ) : Prop :=
  ∀ A : _root_.CubicTensor m n ℝ, A ∈ AI → CubicTensor.IsPowPTensor A

theorem isIntervalPowPTensor_def (AI : IntervalTensor m n ℝ) :
    AI.IsIntervalPowPTensor =
      (∀ A : _root_.CubicTensor m n ℝ, A ∈ AI → CubicTensor.IsPowPTensor A) := rfl

@[grind =] theorem isIntervalPowPTensor_iff (AI : IntervalTensor m n ℝ) :
    AI.IsIntervalPowPTensor ↔ ∀ A : _root_.CubicTensor m n ℝ, A ∈ AI → CubicTensor.IsPowPTensor A :=
  Iff.rfl

/-- An interval tensor `AI` is a **positive definite interval tensor** if every `A ∈ AI` is
positive definite (`CubicTensor.IsPosDef`). -/
@[expose] def IsIntervalPosDef (AI : IntervalTensor m n ℝ) : Prop :=
  ∀ A : _root_.CubicTensor m n ℝ, A ∈ AI → A.IsPosDef

theorem isIntervalPosDef_def (AI : IntervalTensor m n ℝ) :
    AI.IsIntervalPosDef = (∀ A : _root_.CubicTensor m n ℝ, A ∈ AI → A.IsPosDef) := rfl

@[grind =] theorem isIntervalPosDef_iff (AI : IntervalTensor m n ℝ) :
    AI.IsIntervalPosDef ↔ ∀ A : _root_.CubicTensor m n ℝ, A ∈ AI → A.IsPosDef := Iff.rfl

/-- For even order `m > 0`, `IsIntervalPowPTensor` coincides with `IsIntervalPTensor`. -/
theorem isIntervalPowPTensor_iff_isIntervalPTensor_of_even (he : Even m) (hm : 0 < m)
    (AI : IntervalTensor m n ℝ) : AI.IsIntervalPowPTensor ↔ AI.IsIntervalPTensor :=
  forall₂_congr fun A _ ↦ CubicTensor.isPowPTensor_iff_isPTensor_of_even he hm A

/-- An interval tensor `AI` is an interval Z-tensor iff its upper bound `AI.upper` is a Z-tensor.
-/
theorem isIntervalZTensor_iff_upper {R : Type*} [Zero R] [PartialOrder R]
    (AI : IntervalTensor m n R) : AI.IsIntervalZTensor ↔ AI.upper.IsZTensor :=
  ⟨fun h ↦ h AI.upper AI.upper_mem,
   fun hu _ hA idx hne ↦ (hA.2 idx).trans (hu idx hne)⟩

private lemma entry_mul_cornerSign_ge (AI : IntervalTensor m n ℝ) {A : _root_.CubicTensor m n ℝ}
    (hA : A ∈ AI) (z : Fin n → ℝ) (hz : ∀ j, |z j| = 1) (idx : Fin m → Fin n) :
    AI.corner z idx * ∏ k : Fin m, z (idx k) ≤ A idx * ∏ k : Fin m, z (idx k) := by
  have hrad := (mem_iff_abs_sub_center_le AI A).mp hA idx
  have hzprod : (∏ k : Fin m, z (idx k)) * (∏ k : Fin m, z (idx k)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rcases abs_eq zero_le_one |>.mp (hz (idx k)) with h1 | h1 <;> simp [h1]
  have hmul : AI.corner z idx * ∏ k : Fin m, z (idx k) =
      AI.center idx * ∏ k : Fin m, z (idx k) - AI.radius idx := by
    rw [corner_apply, sub_mul, mul_assoc, hzprod, mul_one]
  have hdiff : (AI.center idx - A idx) * ∏ k : Fin m, z (idx k) ≤ AI.radius idx := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul, Finset.abs_prod, Finset.prod_eq_one (fun k _ ↦ hz (idx k)), mul_one,
      abs_sub_comm]
    exact hrad
  linarith

/-- Sign vector `z j := if 0 ≤ x j then 1 else -1` for Rohn corner comparisons. -/
private noncomputable def rohnSignVec (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ if 0 ≤ x j then 1 else -1

private lemma abs_rohnSignVec (x : Fin n → ℝ) (j : Fin n) : |rohnSignVec x j| = 1 := by
  dsimp [rohnSignVec]; split_ifs <;> norm_num

private lemma eq_rohnSignVec_mul_abs (x : Fin n → ℝ) (j : Fin n) :
    x j = rohnSignVec x j * |x j| := by
  dsimp [rohnSignVec]; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · push Not at h; rw [abs_of_neg h]; ring

private lemma homogForm_corner_le (AI : IntervalTensor m n ℝ) {A : _root_.CubicTensor m n ℝ}
    (hA : A ∈ AI)
    (x : Fin n → ℝ) : (AI.corner (rohnSignVec x)).homogForm x ≤ A.homogForm x := by
  rw [_root_.CubicTensor.homogForm_def, _root_.CubicTensor.homogForm_def]
  refine Finset.sum_le_sum fun idx _ ↦ ?_
  have hprod : ∏ k : Fin m, x (idx k) =
      (∏ k : Fin m, rohnSignVec x (idx k)) * (∏ k : Fin m, |x (idx k)|) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ eq_rohnSignVec_mul_abs x (idx k)
  rw [hprod, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (entry_mul_cornerSign_ge AI hA (rohnSignVec x) (abs_rohnSignVec x) idx)
    (Finset.prod_nonneg fun k _ ↦ abs_nonneg _)

/-- **Rohn corner characterization of positive definite interval tensors**: `AI` is positive
definite iff every Rohn corner `AI.corner z` (`∀ j, |z j| = 1`) is positive definite. -/
theorem isIntervalPosDef_iff_forall_corner (AI : IntervalTensor m n ℝ) :
    AI.IsIntervalPosDef ↔ ∀ z : Fin n → ℝ, (∀ j, |z j| = 1) → (AI.corner z).IsPosDef := by
  constructor
  · intro h z hz; exact h (AI.corner z) (AI.corner_mem hz)
  · intro hc A hA x hx
    exact lt_of_lt_of_le (hc (rohnSignVec x) (abs_rohnSignVec x) x hx)
      (homogForm_corner_le AI hA x)

private lemma odd_pow_of_abs_eq_one {k : ℕ} {a : ℝ} (hk : Odd k) (ha : |a| = 1) : a ^ k = a := by
  rcases abs_eq zero_le_one |>.mp ha with rfl | rfl
  · simp
  · exact hk.neg_one_pow

private lemma pow_pred_mul_vecContract_corner_le (hm_even : Even m) (hm : 0 < m)
    (AI : IntervalTensor m n ℝ) {A : _root_.CubicTensor m n ℝ} (hA : A ∈ AI)
    (x : Fin n → ℝ) (i : Fin n) :
    x i ^ (m - 1) * (AI.corner (rohnSignVec x)).vecContract x i ≤
      x i ^ (m - 1) * A.vecContract x i := by
  have hm_odd : Odd (m - 1) := by rcases hm_even with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
  have hxp : x i ^ (m - 1) = rohnSignVec x i * |x i| ^ (m - 1) := by
    conv_lhs => rw [eq_rohnSignVec_mul_abs x i, mul_pow,
      odd_pow_of_abs_eq_one hm_odd (abs_rohnSignVec x i)]
  rw [_root_.CubicTensor.vecContract_apply_of_pos hm,
    _root_.CubicTensor.vecContract_apply_of_pos hm,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun idx _ ↦ ?_
  split_ifs with h0
  · have hrest : ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) =
        (∏ k ∈ Finset.univ.erase ⟨0, hm⟩, rohnSignVec x (idx k)) *
          (∏ k ∈ Finset.univ.erase ⟨0, hm⟩, |x (idx k)|) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ eq_rohnSignVec_mul_abs x (idx k)
    have hzall : rohnSignVec x i * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, rohnSignVec x (idx k) =
        ∏ k : Fin m, rohnSignVec x (idx k) := by
      rw [← h0]; exact Finset.mul_prod_erase Finset.univ (fun k ↦ rohnSignVec x (idx k))
        (Finset.mem_univ _)
    have hcoeff_nn : 0 ≤ |x i| ^ (m - 1) * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, |x (idx k)| :=
      mul_nonneg (pow_nonneg (abs_nonneg _) _) (Finset.prod_nonneg fun k _ ↦ abs_nonneg _)
    have hlhs : x i ^ (m - 1) *
        (AI.corner (rohnSignVec x) idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)) =
        (AI.corner (rohnSignVec x) idx * ∏ k : Fin m, rohnSignVec x (idx k)) *
          (|x i| ^ (m - 1) * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, |x (idx k)|) := by
      rw [hxp, hrest, ← hzall]; ring
    have hrhs : x i ^ (m - 1) * (A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)) =
        (A idx * ∏ k : Fin m, rohnSignVec x (idx k)) *
          (|x i| ^ (m - 1) * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, |x (idx k)|) := by
      rw [hxp, hrest, ← hzall]; ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right
      (entry_mul_cornerSign_ge AI hA (rohnSignVec x) (abs_rohnSignVec x) idx) hcoeff_nn
  · rfl

/-- **Even-order Rohn corner characterization of interval power P-tensors** (repairing Beheshti–
Fathi–Zangiabadi's lemma for even `m > 0`): when `m > 0` is even, `AI` is an interval power
P-tensor (equivalently, an interval P-tensor) iff every Rohn corner `AI.corner z` is a power
P-tensor. -/
theorem isIntervalPowPTensor_iff_forall_corner_of_even (hm_even : Even m) (hm : 0 < m)
    (AI : IntervalTensor m n ℝ) :
    AI.IsIntervalPowPTensor ↔
      ∀ z : Fin n → ℝ, (∀ j, |z j| = 1) → CubicTensor.IsPowPTensor (AI.corner z) := by
  constructor
  · intro h z hz; exact h (AI.corner z) (AI.corner_mem hz)
  · intro hc A hA x hx
    obtain ⟨i, hi⟩ := hc (rohnSignVec x) (abs_rohnSignVec x) x hx
    exact ⟨i, lt_of_lt_of_le hi (pow_pred_mul_vecContract_corner_le hm_even hm AI hA x i)⟩

/-- Even-order Rohn corner characterization for `IsIntervalPTensor`. -/
theorem isIntervalPTensor_iff_forall_corner_of_even (hm_even : Even m) (hm : 0 < m)
    (AI : IntervalTensor m n ℝ) :
    AI.IsIntervalPTensor ↔ ∀ z : Fin n → ℝ, (∀ j, |z j| = 1) → (AI.corner z).IsPTensor := by
  simp_rw [← isIntervalPowPTensor_iff_isIntervalPTensor_of_even hm_even hm AI,
    ← CubicTensor.isPowPTensor_iff_isPTensor_of_even hm_even hm]
  exact isIntervalPowPTensor_iff_forall_corner_of_even hm_even hm AI

end IntervalClassesAndCorners

/-! ### Section 4: Non-vacuity and odd-order sharpness witnesses -/

section Witnesses

/-- Symmetric `IntervalTensor 2 2 ℝ` with diagonal `[2, 3]` and off-diagonal `[0, 1]`: a positive
definite interval tensor that is not an interval Z-tensor. -/
noncomputable def nonDiagIntervalPosWitness : IntervalTensor 2 2 ℝ :=
  ofBounds
    (_root_.CubicTensor.ofMatrix (Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 0))
    (_root_.CubicTensor.ofMatrix (Matrix.of fun i j ↦ if i = j then (3 : ℝ) else 1))
    (fun idx ↦ by
      simp only [_root_.CubicTensor.ofMatrix_apply, Matrix.of_apply]
      split_ifs <;> norm_num)

/-- `nonDiagIntervalPosWitness` is symmetric. -/
theorem isSymmetric_nonDiagIntervalPosWitness : nonDiagIntervalPosWitness.IsSymmetric := by
  rw [isSymmetric_iff_bounds]
  refine ⟨?_, ?_⟩
  · rw [nonDiagIntervalPosWitness, lower_ofBounds, _root_.CubicTensor.isSymmetric_ofMatrix_iff]
    ext i j; simp [Matrix.transpose_apply, eq_comm]
  · rw [nonDiagIntervalPosWitness, upper_ofBounds, _root_.CubicTensor.isSymmetric_ofMatrix_iff]
    ext i j; simp [Matrix.transpose_apply, eq_comm]

/-- Every member of `nonDiagIntervalPosWitness` is positive definite. -/
theorem isIntervalPosDef_nonDiagIntervalPosWitness :
    nonDiagIntervalPosWitness.IsIntervalPosDef := by
  intro A hA x hx
  have hx0 : x 0 ^ 2 + x 1 ^ 2 > 0 := by
    by_contra hle; push Not at hle
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hsum : A.homogForm x =
      A ![0, 0] * x 0 ^ 2 + (A ![0, 1] + A ![1, 0]) * (x 0 * x 1) + A ![1, 1] * x 1 ^ 2 := by
    rw [_root_.CubicTensor.homogForm_two_eq_dotProduct_mulVec]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, _root_.CubicTensor.toMatrix_apply]
    ring
  have hl00 : nonDiagIntervalPosWitness.lower ![0, 0] = 2 := by
    rw [nonDiagIntervalPosWitness, lower_ofBounds, _root_.CubicTensor.ofMatrix_apply]; simp
  have hl11 : nonDiagIntervalPosWitness.lower ![1, 1] = 2 := by
    rw [nonDiagIntervalPosWitness, lower_ofBounds, _root_.CubicTensor.ofMatrix_apply]; simp
  have hl01 : nonDiagIntervalPosWitness.lower ![0, 1] = 0 := by
    rw [nonDiagIntervalPosWitness, lower_ofBounds, _root_.CubicTensor.ofMatrix_apply]; simp
  have hu01 : nonDiagIntervalPosWitness.upper ![0, 1] = 1 := by
    rw [nonDiagIntervalPosWitness, upper_ofBounds, _root_.CubicTensor.ofMatrix_apply]; simp
  have hl10 : nonDiagIntervalPosWitness.lower ![1, 0] = 0 := by
    rw [nonDiagIntervalPosWitness, lower_ofBounds, _root_.CubicTensor.ofMatrix_apply]; simp
  have hu10 : nonDiagIntervalPosWitness.upper ![1, 0] = 1 := by
    rw [nonDiagIntervalPosWitness, upper_ofBounds, _root_.CubicTensor.ofMatrix_apply]; simp
  have h00 : (2 : ℝ) ≤ A ![0, 0] := hl00 ▸ hA.1 ![0, 0]
  have h11 : (2 : ℝ) ≤ A ![1, 1] := hl11 ▸ hA.1 ![1, 1]
  have h01l : (0 : ℝ) ≤ A ![0, 1] := hl01 ▸ hA.1 ![0, 1]
  have h01u : A ![0, 1] ≤ 1 := hu01 ▸ hA.2 ![0, 1]
  have h10l : (0 : ℝ) ≤ A ![1, 0] := hl10 ▸ hA.1 ![1, 0]
  have h10u : A ![1, 0] ≤ 1 := hu10 ▸ hA.2 ![1, 0]
  have hcross : |A ![0, 1] + A ![1, 0]| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hquad : -(2 * (x 0 ^ 2 + x 1 ^ 2) / 2) ≤ (A ![0, 1] + A ![1, 0]) * (x 0 * x 1) := by
    have hab : |(A ![0, 1] + A ![1, 0]) * (x 0 * x 1)| ≤ 2 * (|x 0| * |x 1|) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul hcross (le_refl _) (by positivity) (by positivity)
    have hsq : 2 * (|x 0| * |x 1|) ≤ x 0 ^ 2 + x 1 ^ 2 := by
      nlinarith [sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]
    linarith [neg_abs_le ((A ![0, 1] + A ![1, 0]) * (x 0 * x 1))]
  have hd0 : 2 * x 0 ^ 2 ≤ A ![0, 0] * x 0 ^ 2 :=
    mul_le_mul_of_nonneg_right h00 (sq_nonneg _)
  have hd1 : 2 * x 1 ^ 2 ≤ A ![1, 1] * x 1 ^ 2 :=
    mul_le_mul_of_nonneg_right h11 (sq_nonneg _)
  rw [hsum]; linarith

/-- `nonDiagIntervalPosWitness` is not an interval Z-tensor (`upper ![0, 1] = 1 > 0`). -/
theorem not_isIntervalZTensor_nonDiagIntervalPosWitness :
    ¬ nonDiagIntervalPosWitness.IsIntervalZTensor := by
  rw [isIntervalZTensor_iff_upper]
  intro hu
  have h01 := hu ![0, 1] ⟨0, 1, by decide⟩
  simp only [nonDiagIntervalPosWitness, upper_ofBounds, _root_.CubicTensor.ofMatrix_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  norm_num at h01

/-- Symmetric order-3, dimension-2 interval tensor with diagonal `[1/2, 3]` and off-diagonal
`[0, 1]`, refuting the odd-order Rohn corner equivalence for power P-tensors. -/
noncomputable def oddOrderCornerWitness : IntervalTensor 3 2 ℝ :=
  ofBounds
    (fun idx ↦ if idx 0 = idx 1 ∧ idx 1 = idx 2 then (1 / 2 : ℝ) else 0)
    (fun idx ↦ if idx 0 = idx 1 ∧ idx 1 = idx 2 then (3 : ℝ) else 1)
    (fun idx ↦ by by_cases h : idx 0 = idx 1 ∧ idx 1 = idx 2 <;> simp [h]; norm_num)

/-- Symmetric member of `oddOrderCornerWitness` with diagonal `1/2` and off-diagonal `1`, which
fails `CubicTensor.IsPowPTensor` at `![1, -1]`. -/
noncomputable def oddOrderCornerBadMember : _root_.CubicTensor 3 2 ℝ :=
  fun idx ↦ if idx 0 = idx 1 ∧ idx 1 = idx 2 then (1 / 2 : ℝ) else 1

/-- `oddOrderCornerBadMember` lies in `oddOrderCornerWitness`. -/
theorem oddOrderCornerBadMember_mem : oddOrderCornerBadMember ∈ oddOrderCornerWitness := by
  rw [mem_iff]
  refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩
  · rw [oddOrderCornerWitness, lower_ofBounds]
    dsimp [oddOrderCornerBadMember]
    by_cases h : idx 0 = idx 1 ∧ idx 1 = idx 2 <;> simp [h]
  · rw [oddOrderCornerWitness, upper_ofBounds]
    dsimp [oddOrderCornerBadMember]
    by_cases h : idx 0 = idx 1 ∧ idx 1 = idx 2 <;> simp [h]; norm_num

private lemma vecContract_three_two_formula (A : _root_.CubicTensor 3 2 ℝ) (x : Fin 2 → ℝ)
    (i : Fin 2) :
    A.vecContract x i = ∑ j : Fin 2, ∑ k : Fin 2, A ![i, j, k] * (x j * x k) := by
  rw [_root_.CubicTensor.vecContract_apply_of_pos (by decide : 0 < 3)]
  let e : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 :=
    ⟨fun idx ↦ (idx 0, idx 1, idx 2), fun p ↦ ![p.1, p.2.1, p.2.2],
      fun idx ↦ funext fun l ↦ by fin_cases l <;> rfl, fun _ ↦ rfl⟩
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hesymm (a b c : Fin 2) : e.symm (a, b, c) = ![a, b, c] := rfl
  simp only [hesymm, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have h0 : (![i, j, k] : Fin 3 → Fin 2) ⟨0, by decide⟩ = i := rfl
    have herase : Finset.univ.erase (⟨0, by decide⟩ : Fin 3) = {1, 2} := by decide
    simp only [h0, ↓reduceIte, herase]
    have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
    rw [Finset.prod_insert h12, Finset.prod_singleton]
    rfl
  · intro a _ ha
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    simp [ha]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- `oddOrderCornerBadMember` is not a power P-tensor (tested at `![1, -1]`). -/
theorem not_isPowPTensor_oddOrderCornerBadMember :
    ¬ CubicTensor.IsPowPTensor oddOrderCornerBadMember := by
  intro hP
  have hne : (![(1 : ℝ), -1] : Fin 2 → ℝ) ≠ 0 := fun e ↦ by
    have h0 := congrFun e 0; norm_num at h0
  obtain ⟨i, hi⟩ := hP ![1, -1] hne
  rw [vecContract_three_two_formula] at hi
  fin_cases i <;>
    simp [Fin.sum_univ_two, oddOrderCornerBadMember] at hi <;>
    norm_num at hi

private lemma oddOrderCorner_diag_bounds {z : Fin 2 → ℝ} (hz : ∀ j, |z j| = 1) (i : Fin 2) :
    oddOrderCornerWitness.corner z (fun _ ↦ i) = 7 / 4 - 5 / 4 * z i := by
  have hz3 : (∏ _k : Fin 3, z i) = z i := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rcases abs_eq zero_le_one |>.mp (hz i) with h | h <;> rw [h] <;> norm_num
  have hl : oddOrderCornerWitness.lower (fun _ ↦ i) = 1 / 2 := by
    rw [oddOrderCornerWitness, lower_ofBounds]; simp
  have hu : oddOrderCornerWitness.upper (fun _ ↦ i) = 3 := by
    rw [oddOrderCornerWitness, upper_ofBounds]; simp
  rw [corner_apply, center_apply, radius_apply, hl, hu, hz3]
  ring

private lemma oddOrderCorner_off_bounds {z : Fin 2 → ℝ} (i j k : Fin 2)
    (hne : ¬ (i = j ∧ j = k)) :
    oddOrderCornerWitness.corner z ![i, j, k] =
      1 / 2 - 1 / 2 * (z i * z j * z k) := by
  have hz3 : (∏ l : Fin 3, z ((![i, j, k] : Fin 3 → Fin 2) l)) = z i * z j * z k := by
    rw [Fin.prod_univ_three]; rfl
  have hl : oddOrderCornerWitness.lower ![i, j, k] = 0 := by
    rw [oddOrderCornerWitness, lower_ofBounds]; simp [hne]
  have hu : oddOrderCornerWitness.upper ![i, j, k] = 1 := by
    rw [oddOrderCornerWitness, upper_ofBounds]; simp [hne]
  rw [corner_apply, center_apply, radius_apply, hl, hu, hz3]
  ring

private lemma corner_three_two_vecContract {z : Fin 2 → ℝ} (hz : ∀ j, |z j| = 1) (x : Fin 2 → ℝ) :
    (oddOrderCornerWitness.corner z).vecContract x 0 =
        (7 / 4 - 5 / 4 * z 0) * x 0 ^ 2 + (1 - z 1) * x 0 * x 1 +
          (1 / 2 - 1 / 2 * z 0) * x 1 ^ 2 ∧
      (oddOrderCornerWitness.corner z).vecContract x 1 =
        (1 / 2 - 1 / 2 * z 1) * x 0 ^ 2 + (1 - z 0) * x 0 * x 1 +
          (7 / 4 - 5 / 4 * z 1) * x 1 ^ 2 := by
  have hdiag (i : Fin 2) : (oddOrderCornerWitness.corner z) ![i, i, i] = 7 / 4 - 5 / 4 * z i := by
    rw [show (![i, i, i] : Fin 3 → Fin 2) = fun _ ↦ i from
      funext fun k ↦ by fin_cases k <;> rfl]
    exact oddOrderCorner_diag_bounds hz i
  have hoff001 := oddOrderCorner_off_bounds (z := z) 0 0 1 (by decide)
  have hoff010 := oddOrderCorner_off_bounds (z := z) 0 1 0 (by decide)
  have hoff011 := oddOrderCorner_off_bounds (z := z) 0 1 1 (by decide)
  have hoff100 := oddOrderCorner_off_bounds (z := z) 1 0 0 (by decide)
  have hoff101 := oddOrderCorner_off_bounds (z := z) 1 0 1 (by decide)
  have hoff110 := oddOrderCorner_off_bounds (z := z) 1 1 0 (by decide)
  have hz0sq : z 0 * z 0 = 1 := by
    rcases abs_eq zero_le_one |>.mp (hz 0) with h | h <;> simp [h]
  have hz1sq : z 1 * z 1 = 1 := by
    rcases abs_eq zero_le_one |>.mp (hz 1) with h | h <;> simp [h]
  constructor
  · rw [vecContract_three_two_formula, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      hdiag 0, hoff001, hoff010, hoff011]
    have h001 : z 0 * z 0 * z 1 = z 1 := by rw [hz0sq, one_mul]
    have h010 : z 0 * z 1 * z 0 = z 1 := by rw [mul_right_comm, hz0sq, one_mul]
    have h011 : z 0 * z 1 * z 1 = z 0 := by rw [mul_assoc, hz1sq, mul_one]
    rw [h001, h010, h011]; ring
  · rw [vecContract_three_two_formula, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      hdiag 1, hoff100, hoff101, hoff110]
    have h100 : z 1 * z 0 * z 0 = z 1 := by rw [mul_assoc, hz0sq, mul_one]
    have h101 : z 1 * z 0 * z 1 = z 0 := by rw [mul_right_comm, hz1sq, one_mul]
    have h110 : z 1 * z 1 * z 0 = z 0 := by rw [hz1sq, one_mul]
    rw [h100, h101, h110]; ring

/-- Every Rohn corner of `oddOrderCornerWitness` is a power P-tensor, even though
`oddOrderCornerWitness` fails `IsIntervalPowPTensor`. -/
theorem exists_forall_corner_isPowPTensor_not_isIntervalPowPTensor_odd :
    ∃ AI : IntervalTensor 3 2 ℝ,
      AI.IsSymmetric ∧
      (∀ z : Fin 2 → ℝ, (∀ j, |z j| = 1) → CubicTensor.IsPowPTensor (AI.corner z)) ∧
      ¬ AI.IsIntervalPowPTensor := by
  refine ⟨oddOrderCornerWitness, ?_, fun z hz x hx ↦ ?_, ?_⟩
  · rw [isSymmetric_iff_bounds]
    refine ⟨fun π idx ↦ ?_, fun π idx ↦ ?_⟩ <;>
      simp only [oddOrderCornerWitness, lower_ofBounds, upper_ofBounds] <;>
      · have heq : (∀ a b : Fin 3, idx (π a) = idx (π b)) ↔ (∀ a b : Fin 3, idx a = idx b) :=
          ⟨fun h a b ↦ by simpa using h (π.symm a) (π.symm b), fun h a b ↦ h (π a) (π b)⟩
        have h1 : (idx (π 0) = idx (π 1) ∧ idx (π 1) = idx (π 2)) ↔
            (∀ a b : Fin 3, idx (π a) = idx (π b)) := by
          constructor
          · intro ⟨h01, h12⟩ a b; fin_cases a <;> fin_cases b <;> simp_all
          · intro h; exact ⟨h 0 1, h 1 2⟩
        have h2 : (idx 0 = idx 1 ∧ idx 1 = idx 2) ↔ (∀ a b : Fin 3, idx a = idx b) := by
          constructor
          · intro ⟨h01, h12⟩ a b; fin_cases a <;> fin_cases b <;> simp_all
          · intro h; exact ⟨h 0 1, h 1 2⟩
        have hc : (idx (π 0) = idx (π 1) ∧ idx (π 1) = idx (π 2)) ↔
            (idx 0 = idx 1 ∧ idx 1 = idx 2) := by rw [h1, h2, heq]
        by_cases hA : idx (π 0) = idx (π 1) ∧ idx (π 1) = idx (π 2)
        · have hB := hc.mp hA; simp [hA, hB]
        · have hB : ¬ (idx 0 = idx 1 ∧ idx 1 = idx 2) := fun h ↦ hA (hc.mpr h)
          simp [hA, hB]
  · have hsum_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hno; push Not at hno
      exact hx (funext fun i ↦ by fin_cases i <;> tauto)
    obtain ⟨h0_eq, h1_eq⟩ := corner_three_two_vecContract hz x
    have hexp : (3 - 1 : ℕ) = 2 := rfl
    rcases abs_eq zero_le_one |>.mp (hz 0) with hz0 | hz0 <;>
      rcases abs_eq zero_le_one |>.mp (hz 1) with hz1 | hz1
    · rw [hz0, hz1] at h0_eq h1_eq
      rcases le_total (|x 1|) (|x 0|) with hle | hle
      · refine ⟨0, ?_⟩
        have hx0ne : x 0 ≠ 0 := fun h0 ↦ by
          rw [h0, abs_zero] at hle
          have hx10 : x 1 = 0 := abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
          rcases hsum_ne with h | h <;> exact h (by assumption)
        have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0ne
        have hsq : x 1 ^ 2 ≤ x 0 ^ 2 := by
          rw [← sq_abs (x 1), ← sq_abs (x 0)]
          exact sq_le_sq' (by linarith [abs_nonneg (x 1)]) hle
        rw [hexp, h0_eq]; nlinarith [hsq]
      · refine ⟨1, ?_⟩
        have hx1ne : x 1 ≠ 0 := fun h1 ↦ by
          rw [h1, abs_zero] at hle
          have hx00 : x 0 = 0 := abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
          rcases hsum_ne with h | h <;> exact h (by assumption)
        have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1ne
        have hsq : x 0 ^ 2 ≤ x 1 ^ 2 := by
          rw [← sq_abs (x 0), ← sq_abs (x 1)]
          exact sq_le_sq' (by linarith [abs_nonneg (x 0)]) hle
        rw [hexp, h1_eq]; nlinarith [hsq]
    · rw [hz0, hz1] at h0_eq h1_eq
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := by
          rcases hsum_ne with h | h
          · exact h
          · exact absurd hx1 h
        refine ⟨0, ?_⟩
        rw [hexp, h0_eq, hx1]
        have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
        nlinarith
      · refine ⟨1, ?_⟩
        rw [hexp, h1_eq]
        have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
        nlinarith [sq_nonneg (x 0)]
    · rw [hz0, hz1] at h0_eq h1_eq
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := by
          rcases hsum_ne with h | h
          · exact absurd hx0 h
          · exact h
        refine ⟨1, ?_⟩
        rw [hexp, h1_eq, hx0]
        have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
        nlinarith
      · refine ⟨0, ?_⟩
        rw [hexp, h0_eq]
        have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
        nlinarith [sq_nonneg (x 1)]
    · rw [hz0, hz1] at h0_eq h1_eq
      rcases le_total (|x 1|) (|x 0|) with hle | hle
      · refine ⟨0, ?_⟩
        have hx0ne : x 0 ≠ 0 := fun h0 ↦ by
          rw [h0, abs_zero] at hle
          have hx10 : x 1 = 0 := abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
          rcases hsum_ne with h | h <;> exact h (by assumption)
        have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0ne
        have hsq : x 1 ^ 2 ≤ x 0 ^ 2 := by
          rw [← sq_abs (x 1), ← sq_abs (x 0)]
          exact sq_le_sq' (by linarith [abs_nonneg (x 1)]) hle
        rw [hexp, h0_eq]; nlinarith [hsq, sq_nonneg (x 0 + x 1)]
      · refine ⟨1, ?_⟩
        have hx1ne : x 1 ≠ 0 := fun h1 ↦ by
          rw [h1, abs_zero] at hle
          have hx00 : x 0 = 0 := abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
          rcases hsum_ne with h | h <;> exact h (by assumption)
        have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1ne
        have hsq : x 0 ^ 2 ≤ x 1 ^ 2 := by
          rw [← sq_abs (x 0), ← sq_abs (x 1)]
          exact sq_le_sq' (by linarith [abs_nonneg (x 0)]) hle
        rw [hexp, h1_eq]; nlinarith [hsq, sq_nonneg (x 0 + x 1)]
  · intro hInt
    exact not_isPowPTensor_oddOrderCornerBadMember
      (hInt oddOrderCornerBadMember oddOrderCornerBadMember_mem)

end Witnesses

end IntervalTensor

end PaperLib
