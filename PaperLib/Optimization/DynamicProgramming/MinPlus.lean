module

public import PaperLib.Optimization.Combinatorial.ShortestPath
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Min-Plus Matrix Algebra, Layered Shortest Paths, and DAG Dynamic Programming

Reusable min-plus matrix-vector algebra over `WithTop α`, two-level action/route reduction,
zero/top-padding invariance, multi-stage layered transition products and shortest paths, strict
upper-triangular DAG forward dynamic programming with a bridge to `Quiver.shortestPathDist`, and
explicit `WithTop ℝ` witnesses.

## Main declarations
- `Optimization.minPlusDot`, `Optimization.minPlusDot_def`, `Optimization.minPlusDot_apply`,
  `Optimization.minPlusDot_comm`.
- `Optimization.minPlusMulVec`, `Optimization.minPlusMulVec_def`,
  `Optimization.minPlusMulVec_apply`, `Optimization.minPlusMul`, `Optimization.minPlusMul_def`,
  `Optimization.minPlusMul_apply`, `Optimization.minPlusId`, `Optimization.minPlusId_def`,
  `Optimization.minPlusId_apply`.
- `Optimization.top_minPlusMulVec`, `Optimization.minPlusMulVec_top`,
  `Optimization.minPlusMulVec_minPlusId`, `Optimization.minPlusId_minPlusMul`,
  `Optimization.minPlusMul_minPlusId`, `Optimization.minPlusMul_assoc`,
  `Optimization.minPlusMulVec_minPlusMul`, `Optimization.const_add_minPlusMulVec`,
  `Optimization.minPlusMulVec_add_const`, `Optimization.minPlusMulVec_mono`,
  `Optimization.minPlusMulVec_inf`.
- `Optimization.trop_minPlusMulVec`, `Optimization.trop_minPlusMul`, `Optimization.trop_minPlusId`.
- `Optimization.minPlus_twoLevel_reduction`.
- `Optimization.padMinPlusVec`, `Optimization.padMinPlusVec_def`,
  `Optimization.padMinPlusVec_apply`, `Optimization.padMinPlusMat`,
  `Optimization.padMinPlusMat_def`, `Optimization.padMinPlusMat_apply`,
  `Optimization.minPlusMulVec_padMinPlusMat`, `Optimization.minPlusMul_padMinPlusMat`.
- `Optimization.minPlusChainPropagate`, `Optimization.minPlusChainPropagate_def`,
  `Optimization.minPlusChainPropagate_zero`, `Optimization.minPlusChainPropagate_succ`,
  `Optimization.minPlusChainProduct`, `Optimization.minPlusChainProduct_def`,
  `Optimization.minPlusChainProduct_of_not_le`, `Optimization.minPlusChainProduct_self`,
  `Optimization.minPlusChainProduct_succ_of_le`, `Optimization.minPlusChainProduct_succ_self`,
  `Optimization.minPlusChainProduct_trans`,
  `Optimization.minPlusChainPropagate_eq_minPlusMulVec`,
  `Optimization.minPlusChainProduct_eq_inf_pathCost`,
  `Optimization.inf_minPlusChainPropagate_eq_inf_pathCost`.
- `Optimization.dagForwardDP`, `Optimization.dagForwardDP_zero`, `Optimization.dagForwardDP_pos`,
  `Optimization.dagForwardDP_pos_eq_minPlusMulVec`, `Optimization.dagForwardDP_eq_inf_chainCost`,
  `Optimization.dagForwardDP_isGLB_chainCost`, `Optimization.dagForwardDP_eq_iInf_chainCost`,
  `Optimization.dagQuiver`, `Optimization.dagQuiver_def`,
  `Optimization.dagQuiver_isConservativeWeight`, `Optimization.dagForwardDP_eq_shortestPathDist`,
  `Optimization.dagForwardDP_coe_eq_shortestPathDist`.
- `Optimization.minPlusMulVec_fin3_fin2_example`,
  `Optimization.exists_minPlusMulVec_fin3_fin2_witness`,
  `Optimization.padMinPlus_fin3_fin2_example`.
-/

@[expose] public section

open scoped Matrix

namespace Optimization

section PrivateHelpers

private lemma withTop_add_inf {α ι : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] (c : WithTop α) (s : Finset ι) (f : ι → WithTop α) :
    c + s.inf f = s.inf fun i ↦ c + f i := by
  refine le_antisymm (Finset.le_inf fun i hi ↦ add_le_add_right (Finset.inf_le hi) c) ?_
  rcases eq_or_ne c ⊤ with rfl | hc
  · rw [WithTop.top_add]
    exact le_top
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf s hs f
      rw [hmin]
      exact Finset.inf_le hi

private lemma withTop_inf_add {α ι : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] (s : Finset ι) (f : ι → WithTop α) (c : WithTop α) :
    s.inf f + c = s.inf fun i ↦ f i + c := by
  simpa only [add_comm] using withTop_add_inf c s f

private lemma withTop_add_inf_bin {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] (a b c : WithTop α) :
    a + (b ⊓ c) = (a + b) ⊓ (a + c) := by
  rcases le_total b c with h | h
  · rw [inf_eq_left.mpr h, inf_eq_left.mpr (add_le_add_right h a)]
  · rw [inf_eq_right.mpr h, inf_eq_right.mpr (add_le_add_right h a)]

private lemma sum_Ico_succ_top_subtype {β : Type*} [AddCommMonoid β]
    {a b : ℕ} (hab : a ≤ b) (f : ∀ t : ℕ, t ∈ Finset.Ico a (b + 1) → β) :
    (∑ t : Finset.Ico a (b + 1), f t.1 t.2) =
      (∑ t : Finset.Ico a b,
        f t.1 (Finset.Ico_subset_Ico_right (Nat.le_succ b) t.2)) +
      f b (Finset.mem_Ico.mpr ⟨hab, Nat.lt_succ_self b⟩) := by
  classical
  let g : ℕ → β := fun t ↦ if ht : t ∈ Finset.Ico a (b + 1) then f t ht else 0
  have h1 : (∑ t : Finset.Ico a (b + 1), f t.1 t.2) = ∑ t ∈ Finset.Ico a (b + 1), g t := by
    rw [← Finset.sum_coe_sort (Finset.Ico a (b + 1))]
    exact Finset.sum_congr rfl fun t _ ↦ (dite_eq_left t.2).symm
  have h2 : (∑ t : Finset.Ico a b, f t.1 (Finset.Ico_subset_Ico_right (Nat.le_succ b) t.2)) =
      ∑ t ∈ Finset.Ico a b, g t := by
    rw [← Finset.sum_coe_sort (Finset.Ico a b)]
    exact Finset.sum_congr rfl fun t _ ↦
      (dite_eq_left (Finset.Ico_subset_Ico_right (Nat.le_succ b) t.2)).symm
  have h3 : g b = f b (Finset.mem_Ico.mpr ⟨hab, Nat.lt_succ_self b⟩) :=
    dite_eq_left (Finset.mem_Ico.mpr ⟨hab, Nat.lt_succ_self b⟩)
  have hico : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [h1, h2, ← h3, hico, Finset.sum_insert Finset.right_notMem_Ico, add_comm]

end PrivateHelpers

/-! ### Core min-plus matrix operations and algebraic laws -/

section CoreOps

section CoreDefs

variable {α : Type*} [Add α] [LinearOrder α]

/-- Min-plus inner product `inf_i (u i + v i)` over `WithTop α`. -/
def minPlusDot {m : Type*} [Fintype m] (u v : m → WithTop α) : WithTop α :=
  Finset.univ.inf fun i ↦ u i + v i

/-- Definitional formula for `Optimization.minPlusDot`. -/
lemma minPlusDot_def {m : Type*} [Fintype m] (u v : m → WithTop α) :
    minPlusDot u v = Finset.univ.inf fun i ↦ u i + v i := rfl

/-- Pointwise evaluation of `Optimization.minPlusDot`. -/
@[simp, grind =]
lemma minPlusDot_apply {m : Type*} [Fintype m] (u v : m → WithTop α) :
    minPlusDot u v = Finset.univ.inf fun i ↦ u i + v i := rfl

/-- Min-plus transpose matrix-vector product `(Aᵀ ⊗ v) j = inf_i (A i j + v i)` in `WithTop α`. -/
def minPlusMulVec {m n : Type*} [Fintype m]
    (A : m → n → WithTop α) (v : m → WithTop α) (j : n) : WithTop α :=
  Finset.univ.inf fun i ↦ A i j + v i

/-- Definitional formula for `Optimization.minPlusMulVec`. -/
lemma minPlusMulVec_def {m n : Type*} [Fintype m]
    (A : m → n → WithTop α) (v : m → WithTop α) :
    minPlusMulVec A v = fun j ↦ Finset.univ.inf fun i ↦ A i j + v i := rfl

/-- Coordinatewise evaluation of `Optimization.minPlusMulVec`. -/
@[simp, grind =]
lemma minPlusMulVec_apply {m n : Type*} [Fintype m]
    (A : m → n → WithTop α) (v : m → WithTop α) (j : n) :
    minPlusMulVec A v j = Finset.univ.inf fun i ↦ A i j + v i := rfl

/-- Min-plus matrix product `(A ⊗ B) i k = inf_j (A i j + B j k)` in `WithTop α`. -/
def minPlusMul {l m n : Type*} [Fintype m]
    (A : l → m → WithTop α) (B : m → n → WithTop α) (i : l) (k : n) : WithTop α :=
  Finset.univ.inf fun j ↦ A i j + B j k

/-- Definitional formula for `Optimization.minPlusMul`. -/
lemma minPlusMul_def {l m n : Type*} [Fintype m]
    (A : l → m → WithTop α) (B : m → n → WithTop α) :
    minPlusMul A B = fun i k ↦ Finset.univ.inf fun j ↦ A i j + B j k := rfl

/-- Entrywise evaluation of `Optimization.minPlusMul`. -/
@[simp, grind =]
lemma minPlusMul_apply {l m n : Type*} [Fintype m]
    (A : l → m → WithTop α) (B : m → n → WithTop α) (i : l) (k : n) :
    minPlusMul A B i k = Finset.univ.inf fun j ↦ A i j + B j k := rfl

/-- Left absorbing `⊤` matrix law for `minPlusMulVec`. -/
theorem top_minPlusMulVec {m n : Type*} [Fintype m] (v : m → WithTop α) :
    minPlusMulVec (⊤ : m → n → WithTop α) v = ⊤ := by
  ext j
  simp

/-- Right absorbing `⊤` vector law for `minPlusMulVec`. -/
theorem minPlusMulVec_top {m n : Type*} [Fintype m] (A : m → n → WithTop α) :
    minPlusMulVec A (⊤ : m → WithTop α) = ⊤ := by
  ext j
  simp

end CoreDefs

section IdDefs

variable {α : Type*} [Zero α]

/-- Min-plus identity matrix on `m`: `0` on the diagonal and `⊤` off the diagonal. -/
def minPlusId (m : Type*) [DecidableEq m] : m → m → WithTop α :=
  fun i j ↦ if i = j then 0 else ⊤

/-- Definitional formula for `Optimization.minPlusId`. -/
lemma minPlusId_def (m : Type*) [DecidableEq m] :
    (minPlusId (α := α) m) = fun i j ↦ if i = j then 0 else ⊤ := rfl

/-- Entrywise evaluation of `Optimization.minPlusId`. -/
@[simp, grind =]
lemma minPlusId_apply (m : Type*) [DecidableEq m] (i j : m) :
    (minPlusId (α := α) m) i j = if i = j then 0 else ⊤ := rfl

end IdDefs

section IdLaws

variable {α : Type*} [AddZeroClass α] [LinearOrder α]

/-- Identity law for `minPlusMulVec` with `minPlusId`. -/
theorem minPlusMulVec_minPlusId {m : Type*} [Fintype m] [DecidableEq m] (v : m → WithTop α) :
    minPlusMulVec (minPlusId m) v = v := by
  ext j
  rw [minPlusMulVec_apply]
  refine le_antisymm ((Finset.inf_le (Finset.mem_univ j)).trans (by simp))
    (Finset.le_inf fun i _ ↦ ?_)
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Left identity law for `minPlusMul` with `minPlusId`. -/
theorem minPlusId_minPlusMul {l m : Type*} [Fintype l] [DecidableEq l]
    (A : l → m → WithTop α) :
    minPlusMul (minPlusId l) A = A := by
  ext i k
  rw [minPlusMul_apply]
  refine le_antisymm ((Finset.inf_le (Finset.mem_univ i)).trans (by simp))
    (Finset.le_inf fun j _ ↦ ?_)
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Right identity law for `minPlusMul` with `minPlusId`. -/
theorem minPlusMul_minPlusId {l m : Type*} [Fintype m] [DecidableEq m]
    (A : l → m → WithTop α) :
    minPlusMul A (minPlusId m) = A := by
  ext i k
  rw [minPlusMul_apply]
  refine le_antisymm ((Finset.inf_le (Finset.mem_univ k)).trans (by simp))
    (Finset.le_inf fun j _ ↦ ?_)
  by_cases h : j = k
  · subst h; simp
  · simp [h]

end IdLaws

/-- Commutativity of the min-plus inner product `minPlusDot`. -/
theorem minPlusDot_comm {α m : Type*} [Fintype m] [AddCommSemigroup α] [LinearOrder α]
    (u v : m → WithTop α) :
    minPlusDot u v = minPlusDot v u := by
  simp only [minPlusDot_apply, add_comm]

variable {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Associativity of min-plus matrix multiplication `minPlusMul`. -/
theorem minPlusMul_assoc {k l m n : Type*} [Fintype l] [Fintype m]
    (A : k → l → WithTop α) (B : l → m → WithTop α) (C : m → n → WithTop α) :
    minPlusMul (minPlusMul A B) C = minPlusMul A (minPlusMul B C) := by
  ext i r
  simp only [minPlusMul_apply]
  trans Finset.univ.inf fun b : m ↦ Finset.univ.inf fun a : l ↦ (A i a + B a b) + C b r
  · exact Finset.inf_congr rfl fun b _ ↦ withTop_inf_add Finset.univ (fun a ↦ A i a + B a b) (C b r)
  · rw [Finset.inf_comm]
    refine Finset.inf_congr rfl fun a _ ↦ ?_
    have hinner :
        (Finset.univ.inf fun b : m ↦ (A i a + B a b) + C b r) =
          Finset.univ.inf fun b : m ↦ A i a + (B a b + C b r) :=
      Finset.inf_congr rfl fun b _ ↦ add_assoc (A i a) (B a b) (C b r)
    rw [hinner, ← withTop_add_inf (A i a) Finset.univ (fun b ↦ B a b + C b r)]

/-- Compatibility of `minPlusMulVec` with `minPlusMul`:
`minPlusMulVec B (minPlusMulVec A v) = minPlusMulVec (minPlusMul A B) v`. -/
theorem minPlusMulVec_minPlusMul {l m n : Type*} [Fintype l] [Fintype m]
    (A : l → m → WithTop α) (B : m → n → WithTop α) (v : l → WithTop α) :
    minPlusMulVec B (minPlusMulVec A v) = minPlusMulVec (minPlusMul A B) v := by
  ext k
  simp only [minPlusMulVec_apply, minPlusMul_apply]
  trans Finset.univ.inf fun j : m ↦ Finset.univ.inf fun i : l ↦ B j k + (A i j + v i)
  · exact Finset.inf_congr rfl fun j _ ↦ withTop_add_inf (B j k) Finset.univ (fun i ↦ A i j + v i)
  · rw [Finset.inf_comm]
    refine Finset.inf_congr rfl fun i _ ↦ ?_
    have hinner :
        (Finset.univ.inf fun j : m ↦ B j k + (A i j + v i)) =
          Finset.univ.inf fun j : m ↦ (A i j + B j k) + v i :=
      Finset.inf_congr rfl fun j _ ↦ by
        rw [add_comm (B j k), add_assoc, add_comm (v i) (B j k), ← add_assoc]
    rw [hinner, ← withTop_inf_add Finset.univ (fun j ↦ A i j + B j k) (v i)]

/-- Left additive scalar shift on the transition matrix pulls out of `minPlusMulVec`. -/
theorem const_add_minPlusMulVec {m n : Type*} [Fintype m] (c : WithTop α)
    (A : m → n → WithTop α) (v : m → WithTop α) :
    minPlusMulVec (fun i j ↦ c + A i j) v = fun j ↦ c + minPlusMulVec A v j := by
  ext j
  simp only [minPlusMulVec_apply, add_assoc]
  exact (withTop_add_inf c Finset.univ fun i ↦ A i j + v i).symm

/-- Right additive scalar shift on the input vector commutes with `minPlusMulVec`. -/
theorem minPlusMulVec_add_const {m n : Type*} [Fintype m]
    (A : m → n → WithTop α) (v : m → WithTop α) (c : WithTop α) :
    minPlusMulVec A (fun i ↦ v i + c) = fun j ↦ minPlusMulVec A v j + c := by
  ext j
  simp only [minPlusMulVec_apply, ← add_assoc]
  exact (withTop_inf_add Finset.univ (fun i ↦ A i j + v i) c).symm

/-- Pointwise monotonicity of `minPlusMulVec` in both matrix and vector arguments. -/
@[gcongr]
theorem minPlusMulVec_mono {m n : Type*} [Fintype m]
    {A B : m → n → WithTop α} {u v : m → WithTop α}
    (hAB : A ≤ B) (huv : u ≤ v) :
    minPlusMulVec A u ≤ minPlusMulVec B v := by
  intro j
  exact Finset.inf_mono_fun fun i _ ↦ add_le_add (hAB i j) (huv i)

/-- Distributivity of `minPlusMulVec` over pointwise binary infima. -/
theorem minPlusMulVec_inf {m n : Type*} [Fintype m]
    (A : m → n → WithTop α) (u v : m → WithTop α) :
    minPlusMulVec A (u ⊓ v) = minPlusMulVec A u ⊓ minPlusMulVec A v := by
  ext j
  simp only [Pi.inf_apply, minPlusMulVec_apply]
  rw [← Finset.inf_inf]
  exact Finset.inf_congr rfl fun i _ ↦ withTop_add_inf_bin (A i j) (u i) (v i)

/-- Two-level action/route reduction: addition distributes over inner infima and nested infima
commute over arbitrary finite index types (including empty ones). -/
theorem minPlus_twoLevel_reduction {I R : Type*} [Fintype I] [Fintype R]
    (v : I → WithTop α) (T : I → R → WithTop α) :
    (Finset.univ.inf fun i : I ↦ v i + Finset.univ.inf fun r : R ↦ T i r) =
      (Finset.univ.inf fun i : I ↦ Finset.univ.inf fun r : R ↦ v i + T i r) ∧
    (Finset.univ.inf fun i : I ↦ v i + Finset.univ.inf fun r : R ↦ T i r) =
      (Finset.univ.inf fun r : R ↦ Finset.univ.inf fun i : I ↦ v i + T i r) := by
  have h1 :
      (Finset.univ.inf fun i : I ↦ v i + Finset.univ.inf fun r : R ↦ T i r) =
        Finset.univ.inf fun i : I ↦ Finset.univ.inf fun r : R ↦ v i + T i r :=
    Finset.inf_congr rfl fun i _ ↦ withTop_add_inf (v i) Finset.univ (T i)
  exact ⟨h1, h1.trans (Finset.inf_comm Finset.univ Finset.univ fun i r ↦ v i + T i r)⟩

end CoreOps

/-! ### Bridge to `MinTropical (WithTop α)` matrix algebra -/

section TropicalBridge

/-- Tropicalization identifies `minPlusId m` with the identity matrix in
`MinTropical (WithTop α)`. -/
theorem trop_minPlusId {α : Type*} [Zero α] (m : Type*) [DecidableEq m] (i j : m) :
    MinTropical.trop (minPlusId (α := α) m i j) =
      (1 : Matrix m m (MinTropical (WithTop α))) i j := by
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h, h]

/-- Tropicalization identifies `minPlusMul A B` with standard matrix multiplication in
`MinTropical (WithTop α)`. -/
theorem trop_minPlusMul {α l m n : Type*} [AddCommMonoid α] [LinearOrder α] [Fintype m]
    (A : l → m → WithTop α) (B : m → n → WithTop α) (i : l) (k : n) :
    MinTropical.trop (minPlusMul A B i k) =
      (Matrix.of (fun r s ↦ MinTropical.trop (A r s)) *
        Matrix.of (fun r s ↦ MinTropical.trop (B r s))) i k := by
  rw [minPlusMul_apply, MinTropical.Finset.trop_inf, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MinTropical.trop_add, Matrix.of_apply, Matrix.of_apply]

/-- Tropicalization identifies `minPlusMulVec A v` with `(Aᵀ *ᵥ v)` in
`MinTropical (WithTop α)`. -/
theorem trop_minPlusMulVec {α m n : Type*} [AddCancelCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] [Fintype m]
    (A : m → n → WithTop α) (v : m → WithTop α) (j : n) :
    MinTropical.trop (minPlusMulVec A v j) =
      ((Matrix.of fun j i ↦ MinTropical.trop (A i j)) *ᵥ
        (fun i ↦ MinTropical.trop (v i))) j := by
  rw [minPlusMulVec_apply, MinTropical.Finset.trop_inf, Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MinTropical.trop_add, Matrix.of_apply]

end TropicalBridge

/-! ### Padding and masking invariance -/

section Padding

section PaddingDefs

variable {α : Type*}

/-- Embed a vector `v : Fin m → WithTop α` into `Fin M → WithTop α` (`hm : m ≤ M`) by
padding with `⊤` outside `< m`. -/
def padMinPlusVec {m M : ℕ} (hm : m ≤ M) (v : Fin m → WithTop α) : Fin M → WithTop α :=
  fun i ↦ Fin.addCases v (fun _ : Fin (M - m) ↦ ⊤) (i.cast (Nat.add_sub_of_le hm).symm)

/-- Definitional formula for `Optimization.padMinPlusVec`. -/
lemma padMinPlusVec_def {m M : ℕ} (hm : m ≤ M) (v : Fin m → WithTop α) :
    padMinPlusVec hm v =
      fun i ↦ Fin.addCases v (fun _ : Fin (M - m) ↦ ⊤) (i.cast (Nat.add_sub_of_le hm).symm) := rfl

/-- Coordinatewise evaluation of `Optimization.padMinPlusVec`. -/
@[simp, grind =]
lemma padMinPlusVec_apply {m M : ℕ} (hm : m ≤ M) (v : Fin m → WithTop α) (i : Fin M) :
    padMinPlusVec hm v i = if hi : i.1 < m then v ⟨i.1, hi⟩ else ⊤ := by
  simp only [padMinPlusVec, Fin.addCases, Fin.val_cast]
  split_ifs <;> first | rfl | simp

/-- Embed a matrix `A : Fin m → Fin n → WithTop α` into `Fin M → Fin N → WithTop α`
(`hm : m ≤ M`, `hn : n ≤ N`) by padding with `⊤` outside `< m, < n`. -/
def padMinPlusMat {m n M N : ℕ} (hm : m ≤ M) (hn : n ≤ N)
    (A : Fin m → Fin n → WithTop α) : Fin M → Fin N → WithTop α :=
  fun i j ↦
    Fin.addCases
      (fun i₀ ↦
        Fin.addCases (A i₀) (fun _ : Fin (N - n) ↦ ⊤) (j.cast (Nat.add_sub_of_le hn).symm))
      (fun _ : Fin (M - m) ↦ ⊤)
      (i.cast (Nat.add_sub_of_le hm).symm)

/-- Definitional formula for `Optimization.padMinPlusMat`. -/
lemma padMinPlusMat_def {m n M N : ℕ} (hm : m ≤ M) (hn : n ≤ N)
    (A : Fin m → Fin n → WithTop α) :
    padMinPlusMat hm hn A = fun i j ↦
      Fin.addCases
        (fun i₀ ↦
          Fin.addCases (A i₀) (fun _ : Fin (N - n) ↦ ⊤) (j.cast (Nat.add_sub_of_le hn).symm))
        (fun _ : Fin (M - m) ↦ ⊤)
        (i.cast (Nat.add_sub_of_le hm).symm) := rfl

/-- Entrywise evaluation of `Optimization.padMinPlusMat`. -/
@[simp, grind =]
lemma padMinPlusMat_apply {m n M N : ℕ} (hm : m ≤ M) (hn : n ≤ N)
    (A : Fin m → Fin n → WithTop α) (i : Fin M) (j : Fin N) :
    padMinPlusMat hm hn A i j =
      if hi : i.1 < m then (if hj : j.1 < n then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else ⊤) else ⊤ := by
  simp only [padMinPlusMat, Fin.addCases, Fin.val_cast]
  split_ifs <;> first | rfl | simp

end PaddingDefs

variable {α : Type*} [AddZeroClass α] [LinearOrder α]

/-- Padding by `⊤` commutes with min-plus matrix-vector multiplication. -/
theorem minPlusMulVec_padMinPlusMat {m n M N : ℕ} (hm : m ≤ M) (hn : n ≤ N)
    (A : Fin m → Fin n → WithTop α) (v : Fin m → WithTop α) :
    minPlusMulVec (padMinPlusMat hm hn A) (padMinPlusVec hm v) =
      padMinPlusVec hn (minPlusMulVec A v) := by
  ext j
  rw [minPlusMulVec_apply, padMinPlusVec_apply]
  by_cases hj : j.1 < n
  · rw [dite_eq_left hj, minPlusMulVec_apply]
    refine le_antisymm (Finset.le_inf fun i₀ _ ↦ ?_) (Finset.le_inf fun i _ ↦ ?_)
    · refine (Finset.inf_le (Finset.mem_univ (Fin.castLE hm i₀))).trans ?_
      simp [hj]
    · by_cases hi : i.1 < m
      · refine (Finset.inf_le (Finset.mem_univ (⟨i.1, hi⟩ : Fin m))).trans ?_
        simp [hi, hj]
      · simp [hi]
  · rw [dite_eq_right hj]
    refine eq_top_iff.mpr (Finset.le_inf fun i _ ↦ ?_)
    by_cases hi : i.1 < m <;> simp [hi, hj]

/-- Padding by `⊤` commutes with min-plus matrix multiplication. -/
theorem minPlusMul_padMinPlusMat {l m n L M N : ℕ} (hl : l ≤ L) (hm : m ≤ M) (hn : n ≤ N)
    (A : Fin l → Fin m → WithTop α) (B : Fin m → Fin n → WithTop α) :
    minPlusMul (padMinPlusMat hl hm A) (padMinPlusMat hm hn B) =
      padMinPlusMat hl hn (minPlusMul A B) := by
  ext i k
  rw [minPlusMul_apply, padMinPlusMat_apply]
  by_cases hi : i.1 < l
  · rw [dite_eq_left hi]
    by_cases hk : k.1 < n
    · rw [dite_eq_left hk, minPlusMul_apply]
      refine le_antisymm (Finset.le_inf fun j₀ _ ↦ ?_) (Finset.le_inf fun j _ ↦ ?_)
      · refine (Finset.inf_le (Finset.mem_univ (Fin.castLE hm j₀))).trans ?_
        simp [hi, hk]
      · by_cases hj : j.1 < m
        · refine (Finset.inf_le (Finset.mem_univ (⟨j.1, hj⟩ : Fin m))).trans ?_
          simp [hi, hj, hk]
        · simp [hi, hj]
    · rw [dite_eq_right hk]
      refine eq_top_iff.mpr (Finset.le_inf fun j _ ↦ ?_)
      by_cases hj : j.1 < m <;> simp [hi, hj, hk]
  · rw [dite_eq_right hi]
    refine eq_top_iff.mpr (Finset.le_inf fun j _ ↦ ?_)
    simp [hi]

end Padding

/-! ### Multi-stage layered transition products and shortest paths -/

section LayeredChain

section LayeredChainPropagateDefs

variable {α : Type*} [Add α] [LinearOrder α]

/-- Forward multi-stage min-plus state-cost propagation from initial cost vector `v₀` along
layer transition matrices `A t : Fin (m t) → Fin (m (t + 1)) → WithTop α`. -/
def minPlusChainPropagate (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α)
    (v₀ : Fin (m 0) → WithTop α) : ∀ t : ℕ, Fin (m t) → WithTop α
  | 0 => v₀
  | t + 1 => minPlusMulVec (A t) (minPlusChainPropagate m A v₀ t)

/-- Definitional recursion formula for `Optimization.minPlusChainPropagate`. -/
lemma minPlusChainPropagate_def (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α)
    (v₀ : Fin (m 0) → WithTop α) (t : ℕ) :
    minPlusChainPropagate m A v₀ t =
      Nat.rec v₀ (fun k rec ↦ minPlusMulVec (A k) rec) t := by
  induction t with
  | zero => rfl
  | succ k ih => rw [minPlusChainPropagate, ih]

/-- Initial stage evaluation of `Optimization.minPlusChainPropagate`. -/
@[simp, grind =]
lemma minPlusChainPropagate_zero (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α)
    (v₀ : Fin (m 0) → WithTop α) :
    minPlusChainPropagate m A v₀ 0 = v₀ := rfl

/-- One-step propagation unfolding for `Optimization.minPlusChainPropagate`. -/
@[simp, grind =]
lemma minPlusChainPropagate_succ (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α)
    (v₀ : Fin (m 0) → WithTop α) (t : ℕ) :
    minPlusChainPropagate m A v₀ (t + 1) =
      minPlusMulVec (A t) (minPlusChainPropagate m A v₀ t) := rfl

end LayeredChainPropagateDefs

section LayeredChainProductDefs

variable {α : Type*} [AddZeroClass α] [LinearOrder α]

/-- Multi-stage min-plus transition product from stage `a` to stage `b` (`⊤` when `¬ a ≤ b`,
`minPlusId` when `a = b`, and associative `minPlusMul` composition for `a ≤ b`). -/
def minPlusChainProduct (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α)
    (a b : ℕ) : Fin (m a) → Fin (m b) → WithTop α :=
  if h : a ≤ b then
    fun i j ↦
      Nat.rec (motive := fun d ↦ Fin (m a) → Fin (m (a + d)) → WithTop α)
        (minPlusId (Fin (m a))) (fun d rec ↦ minPlusMul rec (A (a + d)))
        (b - a) i (j.cast (congrArg m (Nat.add_sub_cancel' h).symm))
  else ⊤

/-- Definitional formula for `Optimization.minPlusChainProduct`. -/
lemma minPlusChainProduct_def (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α) (a b : ℕ) :
    minPlusChainProduct m A a b =
      if h : a ≤ b then
        fun i j ↦
          Nat.rec (motive := fun d ↦ Fin (m a) → Fin (m (a + d)) → WithTop α)
            (minPlusId (Fin (m a))) (fun d rec ↦ minPlusMul rec (A (a + d)))
            (b - a) i (j.cast (congrArg m (Nat.add_sub_cancel' h).symm))
      else ⊤ := rfl

/-- When `¬ a ≤ b`, `minPlusChainProduct m A a b` is identically `⊤`. -/
theorem minPlusChainProduct_of_not_le (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α) {a b : ℕ} (h : ¬ a ≤ b) :
    minPlusChainProduct m A a b = ⊤ := by
  rw [minPlusChainProduct_def, dite_eq_right h]

private lemma chainShift_cast (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α)
    (a : ℕ) {d d' : ℕ} (hd : d' = d) (h : a + d' = a + d)
    (i : Fin (m a)) (j : Fin (m (a + d))) :
    Nat.rec (motive := fun k ↦ Fin (m a) → Fin (m (a + k)) → WithTop α)
      (minPlusId (Fin (m a))) (fun k rec ↦ minPlusMul rec (A (a + k)))
      d' i (j.cast (congrArg m h.symm)) =
    Nat.rec (motive := fun k ↦ Fin (m a) → Fin (m (a + k)) → WithTop α)
      (minPlusId (Fin (m a))) (fun k rec ↦ minPlusMul rec (A (a + k)))
      d i j := by
  subst hd
  rfl

private lemma minPlusChainProduct_add (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α) (a d : ℕ) :
    minPlusChainProduct m A a (a + d) =
      Nat.rec (motive := fun k ↦ Fin (m a) → Fin (m (a + k)) → WithTop α)
        (minPlusId (Fin (m a))) (fun k rec ↦ minPlusMul rec (A (a + k))) d := by
  ext i j
  rw [minPlusChainProduct_def]
  split_ifs with h
  · exact chainShift_cast m A a (Nat.add_sub_cancel_left a d) (Nat.add_sub_cancel' h) i j
  · exact False.elim (h (Nat.le_add_right a d))

/-- At equal stages `a = b`, `minPlusChainProduct m A a a` is `minPlusId (Fin (m a))`. -/
@[simp]
theorem minPlusChainProduct_self (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α) (a : ℕ) :
    minPlusChainProduct m A a a = minPlusId (Fin (m a)) := by
  simpa using minPlusChainProduct_add m A a 0

/-- Inductive transition step for `minPlusChainProduct` when `a ≤ b`. -/
theorem minPlusChainProduct_succ_of_le (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α) {a b : ℕ} (hab : a ≤ b) :
    minPlusChainProduct m A a (b + 1) =
      minPlusMul (minPlusChainProduct m A a b) (A b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  ext i k
  have h1 : minPlusChainProduct m A a (a + (d + 1)) =
      Nat.rec (motive := fun s ↦ Fin (m a) → Fin (m (a + s)) → WithTop α)
        (minPlusId (Fin (m a))) (fun s rec ↦ minPlusMul rec (A (a + s))) (d + 1) :=
    minPlusChainProduct_add m A a (d + 1)
  have h0 : minPlusChainProduct m A a (a + d) =
      Nat.rec (motive := fun s ↦ Fin (m a) → Fin (m (a + s)) → WithTop α)
        (minPlusId (Fin (m a))) (fun s rec ↦ minPlusMul rec (A (a + s))) d :=
    minPlusChainProduct_add m A a d
  change minPlusChainProduct m A a (a + (d + 1)) i k =
    minPlusMul (minPlusChainProduct m A a (a + d)) (A (a + d)) i k
  rw [h1, h0]

/-- Single-step transition product `minPlusChainProduct m A a (a + 1)` equals `A a`. -/
@[simp]
theorem minPlusChainProduct_succ_self (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α) (a : ℕ) :
    minPlusChainProduct m A a (a + 1) = A a := by
  rw [minPlusChainProduct_succ_of_le m A le_rfl, minPlusChainProduct_self, minPlusId_minPlusMul]

end LayeredChainProductDefs

variable {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Chapman–Kolmogorov semigroup law for `minPlusChainProduct` across ordered stages
`a ≤ b ≤ c`. -/
theorem minPlusChainProduct_trans (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    minPlusChainProduct m A a c =
      minPlusMul (minPlusChainProduct m A a b) (minPlusChainProduct m A b c) := by
  induction c, hbc using Nat.le_induction with
  | base => rw [minPlusChainProduct_self, minPlusMul_minPlusId]
  | succ c hbc ih =>
    rw [minPlusChainProduct_succ_of_le m A (hab.trans hbc),
      minPlusChainProduct_succ_of_le m A hbc, ih, minPlusMul_assoc]

/-- Multi-stage propagation from `a` to `b` (`a ≤ b`) equals min-plus matrix-vector
multiplication by `minPlusChainProduct m A a b`. -/
theorem minPlusChainPropagate_eq_minPlusMulVec (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α)
    (v₀ : Fin (m 0) → WithTop α) {a b : ℕ} (hab : a ≤ b) :
    minPlusChainPropagate m A v₀ b =
      minPlusMulVec (minPlusChainProduct m A a b) (minPlusChainPropagate m A v₀ a) := by
  induction b, hab using Nat.le_induction with
  | base => rw [minPlusChainProduct_self, minPlusMulVec_minPlusId]
  | succ b hab ih =>
    rw [minPlusChainPropagate_succ, ih, minPlusMulVec_minPlusMul,
      ← minPlusChainProduct_succ_of_le m A hab]

/-- **Multi-stage transition product as shortest path cost**: for `a ≤ b`,
`minPlusChainProduct m A a b i j` equals the infimum of cumulative transition costs
`∑ t ∈ Finset.Ico a b, A t (p t) (p (t + 1))` over all stage-indexed paths `p` from `(a, i)`
to `(b, j)`. -/
theorem minPlusChainProduct_eq_inf_pathCost (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α)
    {a b : ℕ} (hab : a ≤ b) (i : Fin (m a)) (j : Fin (m b)) :
    minPlusChainProduct m A a b i j =
      Finset.univ.inf fun p :
        { p : (k : Finset.Icc a b) → Fin (m k) //
          p ⟨a, Finset.left_mem_Icc.mpr hab⟩ = i ∧
          p ⟨b, Finset.right_mem_Icc.mpr hab⟩ = j } ↦
        ∑ t : Finset.Ico a b,
          A t.1
            (p.1 ⟨t.1, Finset.mem_Icc.mpr
              ⟨(Finset.mem_Ico.mp t.2).1, (Finset.mem_Ico.mp t.2).2.le⟩⟩)
            (p.1 ⟨t.1 + 1, Finset.mem_Icc.mpr
              ⟨Nat.le_succ_of_le (Finset.mem_Ico.mp t.2).1, (Finset.mem_Ico.mp t.2).2⟩⟩) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [minPlusChainProduct_self, minPlusId_apply]
    have hzero : ∀ q : (k : Finset.Icc a a) → Fin (m k),
        (∑ t : Finset.Ico a a,
          A t.1
            (q ⟨t.1, Finset.mem_Icc.mpr
              ⟨(Finset.mem_Ico.mp t.2).1, (Finset.mem_Ico.mp t.2).2.le⟩⟩)
            (q ⟨t.1 + 1, Finset.mem_Icc.mpr
              ⟨Nat.le_succ_of_le (Finset.mem_Ico.mp t.2).1, (Finset.mem_Ico.mp t.2).2⟩⟩)) = 0 := by
      intro q
      exact Finset.sum_eq_zero fun t _ ↦ False.elim (by have := Finset.mem_Ico.mp t.2; omega)
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      let p₀ : { p : (k : Finset.Icc a a) → Fin (m k) //
          p ⟨a, Finset.left_mem_Icc.mpr le_rfl⟩ = i ∧
          p ⟨a, Finset.right_mem_Icc.mpr le_rfl⟩ = i } :=
        ⟨fun k ↦ i.cast (congrArg m (by have := Finset.mem_Icc.mp k.2; omega)),
          by simp, by simp⟩
      have hrhs : (0 : WithTop α) ≤ Finset.univ.inf fun p :
          { p : (k : Finset.Icc a a) → Fin (m k) //
            p ⟨a, Finset.left_mem_Icc.mpr le_rfl⟩ = i ∧
            p ⟨a, Finset.right_mem_Icc.mpr le_rfl⟩ = i } ↦
          ∑ t : Finset.Ico a a,
            A t.1
              (p.1 ⟨t.1, Finset.mem_Icc.mpr
                ⟨(Finset.mem_Ico.mp t.2).1, (Finset.mem_Ico.mp t.2).2.le⟩⟩)
              (p.1 ⟨t.1 + 1, Finset.mem_Icc.mpr
                ⟨Nat.le_succ_of_le (Finset.mem_Ico.mp t.2).1, (Finset.mem_Ico.mp t.2).2⟩⟩) :=
        Finset.le_inf fun p _ ↦ (hzero p.1).symm.le
      exact le_antisymm hrhs ((Finset.inf_le (Finset.mem_univ p₀)).trans_eq (hzero p₀.1))
    · rw [ite_eq_right hij]
      refine (eq_top_iff.mpr (Finset.le_inf fun p _ ↦ ?_)).symm
      exfalso
      exact hij (p.2.1.symm.trans p.2.2)
  | @succ b hab ih =>
    rw [minPlusChainProduct_succ_of_le m A hab, minPlusMul_apply]
    have hstep :
        (Finset.univ.inf fun k : Fin (m b) ↦ minPlusChainProduct m A a b i k + A b k j) =
          Finset.univ.inf fun k : Fin (m b) ↦
            Finset.univ.inf fun p :
              { p : (u : Finset.Icc a b) → Fin (m u) //
                p ⟨a, Finset.left_mem_Icc.mpr hab⟩ = i ∧
                p ⟨b, Finset.right_mem_Icc.mpr hab⟩ = k } ↦
              (∑ t : Finset.Ico a b,
                A t.1
                  (p.1 ⟨t.1, Finset.mem_Icc.mpr
                    ⟨(Finset.mem_Ico.mp t.2).1, (Finset.mem_Ico.mp t.2).2.le⟩⟩)
                  (p.1 ⟨t.1 + 1, Finset.mem_Icc.mpr
                    ⟨Nat.le_succ_of_le (Finset.mem_Ico.mp t.2).1,
                      (Finset.mem_Ico.mp t.2).2⟩⟩)) + A b k j := by
      refine Finset.inf_congr rfl fun k _ ↦ ?_
      rw [ih k]
      exact withTop_inf_add Finset.univ _ (A b k j)
    rw [hstep]
    have hab1 : a ≤ b + 1 := Nat.le_succ_of_le hab
    refine le_antisymm (Finset.le_inf fun q _ ↦ ?_)
      (Finset.le_inf fun k _ ↦ Finset.le_inf fun p _ ↦ ?_)
    · let k : Fin (m b) := q.1 ⟨b, Finset.mem_Icc.mpr ⟨hab, Nat.le_succ b⟩⟩
      let p : { p : (u : Finset.Icc a b) → Fin (m u) //
          p ⟨a, Finset.left_mem_Icc.mpr hab⟩ = i ∧
          p ⟨b, Finset.right_mem_Icc.mpr hab⟩ = k } :=
        ⟨fun u ↦ q.1 ⟨u.1, Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp u.2).1, Nat.le_succ_of_le (Finset.mem_Icc.mp u.2).2⟩⟩,
          q.2.1, rfl⟩
      refine (Finset.inf_le (Finset.mem_univ k)).trans
        ((Finset.inf_le (Finset.mem_univ p)).trans_eq ?_)
      have hsum := sum_Ico_succ_top_subtype hab fun t ht ↦
        A t
          (q.1 ⟨t, Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp ht).1, (Finset.mem_Ico.mp ht).2.le⟩⟩)
          (q.1 ⟨t + 1, Finset.mem_Icc.mpr
            ⟨Nat.le_succ_of_le (Finset.mem_Ico.mp ht).1, (Finset.mem_Ico.mp ht).2⟩⟩)
      rw [hsum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ ↦ rfl) ?_
      exact congrArg (A b k) q.2.2.symm
    · let qFun : (u : Finset.Icc a (b + 1)) → Fin (m u) := fun u ↦
        if hu : u.1 ≤ b then
          p.1 ⟨u.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp u.2).1, hu⟩⟩
        else
          j.cast (congrArg m (by have := (Finset.mem_Icc.mp u.2).2; omega))
      have hq0 : qFun ⟨a, Finset.left_mem_Icc.mpr hab1⟩ = i := by
        dsimp only [qFun]
        rw [dite_eq_left hab]
        exact p.2.1
      have hq1 : qFun ⟨b + 1, Finset.right_mem_Icc.mpr hab1⟩ = j := by
        dsimp only [qFun]
        rw [dite_eq_right (Nat.not_succ_le_self b)]
        rfl
      let q : { q : (u : Finset.Icc a (b + 1)) → Fin (m u) //
          q ⟨a, Finset.left_mem_Icc.mpr hab1⟩ = i ∧
          q ⟨b + 1, Finset.right_mem_Icc.mpr hab1⟩ = j } := ⟨qFun, hq0, hq1⟩
      refine (Finset.inf_le (Finset.mem_univ q)).trans_eq ?_
      have hsum := sum_Ico_succ_top_subtype hab fun t ht ↦
        A t
          (q.1 ⟨t, Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp ht).1, (Finset.mem_Ico.mp ht).2.le⟩⟩)
          (q.1 ⟨t + 1, Finset.mem_Icc.mpr
            ⟨Nat.le_succ_of_le (Finset.mem_Ico.mp ht).1, (Finset.mem_Ico.mp ht).2⟩⟩)
      rw [hsum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ ↦ ?_) ?_
      · have ht_lt : t.1 < b := (Finset.mem_Ico.mp t.2).2
        have ht1 : t.1 + 1 ≤ b := ht_lt
        dsimp only [q, qFun]
        rw [dite_eq_left ht_lt.le, dite_eq_left ht1]
      · dsimp only [q, qFun]
        rw [dite_eq_left le_rfl, dite_eq_right (Nat.not_succ_le_self b), p.2.2]
        rfl

/-- **Multi-stage DP minimum path cost**: the global minimum of `minPlusChainPropagate m A v₀ t`
over stage-`t` states equals the minimum total initial-plus-transition cost over all stage-indexed
paths from stage `0` to stage `t`. -/
theorem inf_minPlusChainPropagate_eq_inf_pathCost (m : ℕ → ℕ)
    (A : ∀ t : ℕ, Fin (m t) → Fin (m (t + 1)) → WithTop α)
    (v₀ : Fin (m 0) → WithTop α) (t : ℕ) :
    Finset.univ.inf (minPlusChainPropagate m A v₀ t) =
      Finset.univ.inf fun p : (k : Finset.Icc 0 t) → Fin (m k) ↦
        v₀ (p ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le t)⟩) +
          ∑ s : Finset.Ico 0 t,
            A s.1
              (p ⟨s.1, Finset.mem_Icc.mpr
                ⟨(Finset.mem_Ico.mp s.2).1, (Finset.mem_Ico.mp s.2).2.le⟩⟩)
              (p ⟨s.1 + 1, Finset.mem_Icc.mpr
                ⟨Nat.le_succ_of_le (Finset.mem_Ico.mp s.2).1, (Finset.mem_Ico.mp s.2).2⟩⟩) := by
  have h0t : 0 ≤ t := Nat.zero_le t
  rw [minPlusChainPropagate_eq_minPlusMulVec m A v₀ h0t, minPlusChainPropagate_zero]
  have hmul :
      Finset.univ.inf (minPlusMulVec (minPlusChainProduct m A 0 t) v₀) =
        Finset.univ.inf fun j : Fin (m t) ↦ Finset.univ.inf fun i : Fin (m 0) ↦
          Finset.univ.inf fun p :
            { p : (k : Finset.Icc 0 t) → Fin (m k) //
              p ⟨0, Finset.left_mem_Icc.mpr h0t⟩ = i ∧
              p ⟨t, Finset.right_mem_Icc.mpr h0t⟩ = j } ↦
            v₀ i +
              ∑ s : Finset.Ico 0 t,
                A s.1
                  (p.1 ⟨s.1, Finset.mem_Icc.mpr
                    ⟨(Finset.mem_Ico.mp s.2).1, (Finset.mem_Ico.mp s.2).2.le⟩⟩)
                  (p.1 ⟨s.1 + 1, Finset.mem_Icc.mpr
                    ⟨Nat.le_succ_of_le (Finset.mem_Ico.mp s.2).1,
                      (Finset.mem_Ico.mp s.2).2⟩⟩) := by
    refine Finset.inf_congr rfl fun j _ ↦ Finset.inf_congr rfl fun i _ ↦ ?_
    have hij := minPlusChainProduct_eq_inf_pathCost m A h0t i j
    rw [hij, withTop_inf_add]
    exact Finset.inf_congr rfl fun p _ ↦ add_comm _ (v₀ i)
  rw [hmul]
  refine le_antisymm (Finset.le_inf fun p _ ↦ ?_)
    (Finset.le_inf fun j _ ↦ Finset.le_inf fun i _ ↦ Finset.le_inf fun p _ ↦ ?_)
  · let i : Fin (m 0) := p ⟨0, Finset.left_mem_Icc.mpr h0t⟩
    let j : Fin (m t) := p ⟨t, Finset.right_mem_Icc.mpr h0t⟩
    refine (Finset.inf_le (Finset.mem_univ j)).trans
      ((Finset.inf_le (Finset.mem_univ i)).trans
        (Finset.inf_le (Finset.mem_univ (⟨p, rfl, rfl⟩ :
          { q : (k : Finset.Icc 0 t) → Fin (m k) //
            q ⟨0, Finset.left_mem_Icc.mpr h0t⟩ = i ∧
            q ⟨t, Finset.right_mem_Icc.mpr h0t⟩ = j }))))
  · refine (Finset.inf_le (Finset.mem_univ p.1)).trans_eq ?_
    rw [p.2.1]

end LayeredChain

/-! ### Strict-upper-triangular DAG forward DP and shortest-path bridge -/

section DagForwardDP

section DagForwardDPDefs

variable {α : Type*} [AddZeroClass α] [LinearOrder α]

/-- Forward dynamic programming value vector on vertex set `Fin (n + 1)` with source `0`:
`dagForwardDP A 0 = 0` and for `i > 0`, `inf_{p < i} (dagForwardDP A p + A p i)`. -/
def dagForwardDP {n : ℕ}
    (A : Fin (n + 1) → Fin (n + 1) → WithTop α) (i : Fin (n + 1)) : WithTop α :=
  if i.1 = 0 then 0
  else
    (Finset.univ.filter (· < i)).attach.inf fun p ↦
      dagForwardDP A p.1 + A p.1 i
termination_by i.1
decreasing_by
  exact (Finset.mem_filter.mp p.2).2

/-- Source boundary condition `dagForwardDP A 0 = 0`. -/
@[simp, grind =]
theorem dagForwardDP_zero {n : ℕ}
    (A : Fin (n + 1) → Fin (n + 1) → WithTop α) :
    dagForwardDP A 0 = 0 := by
  rw [dagForwardDP]
  simp

/-- Predecessor recurrence for `dagForwardDP` at positive vertices `0 < i`. -/
theorem dagForwardDP_pos {n : ℕ}
    (A : Fin (n + 1) → Fin (n + 1) → WithTop α) {i : Fin (n + 1)} (hi : 0 < i) :
    dagForwardDP A i =
      (Finset.univ.filter (· < i)).inf fun p ↦ dagForwardDP A p + A p i := by
  have hne : i.1 ≠ 0 := by omega
  rw [dagForwardDP, ite_eq_right hne]
  exact Finset.inf_attach (Finset.univ.filter (· < i)) fun p ↦ dagForwardDP A p + A p i

end DagForwardDPDefs

/-- When `A` is strictly upper triangular (`∀ p i, i ≤ p → A p i = ⊤`), `dagForwardDP` satisfies
the min-plus Bellman fixed-point equation `dagForwardDP A i = minPlusMulVec A (dagForwardDP A) i`
at every `0 < i`. -/
theorem dagForwardDP_pos_eq_minPlusMulVec {α : Type*} [AddCommMonoid α] [LinearOrder α] {n : ℕ}
    (A : Fin (n + 1) → Fin (n + 1) → WithTop α)
    (hA : ∀ p i, i ≤ p → A p i = ⊤) {i : Fin (n + 1)} (hi : 0 < i) :
    dagForwardDP A i = minPlusMulVec A (dagForwardDP A) i := by
  rw [dagForwardDP_pos A hi, minPlusMulVec_apply]
  refine le_antisymm (Finset.le_inf fun p _ ↦ ?_) (Finset.le_inf fun p _ ↦ ?_)
  · rcases lt_or_ge p i with hp | hp
    · exact (Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)).trans_eq
        (add_comm _ _)
    · rw [hA p i hp, WithTop.top_add]
      exact le_top
  · exact (Finset.inf_le (Finset.mem_univ p)).trans_eq (add_comm _ _)

section DagChains

variable {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- **DAG forward DP as minimum strictly-increasing chain cost**: `dagForwardDP A i` equals the
infimum over all `r ≤ n` and `StrictMono` chains `c : Fin (r + 1) → Fin (n + 1)` with `c 0 = 0`
and `c (Fin.last r) = i` of `∑ k : Fin r, A (c k.castSucc) (c k.succ)`. -/
theorem dagForwardDP_eq_inf_chainCost {n : ℕ}
    (A : Fin (n + 1) → Fin (n + 1) → WithTop α) (i : Fin (n + 1)) :
    dagForwardDP A i =
      (Finset.Iic n).inf fun r ↦
        Finset.univ.inf fun c :
          { c : Fin (r + 1) → Fin (n + 1) //
            StrictMono c ∧ c 0 = 0 ∧ c (Fin.last r) = i } ↦
          ∑ k : Fin r, A (c.1 k.castSucc) (c.1 k.succ) := by
  suffices ∀ (k : ℕ) (i : Fin (n + 1)), i.1 = k →
      dagForwardDP A i =
        (Finset.Iic n).inf fun r ↦
          Finset.univ.inf fun c :
            { c : Fin (r + 1) → Fin (n + 1) //
              StrictMono c ∧ c 0 = 0 ∧ c (Fin.last r) = i } ↦
            ∑ k : Fin r, A (c.1 k.castSucc) (c.1 k.succ) from
    this i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hik
    by_cases hi : i = 0
    · subst hi
      rw [dagForwardDP_zero]
      let c₀ : { c : Fin (0 + 1) → Fin (n + 1) //
          StrictMono c ∧ c 0 = 0 ∧ c (Fin.last 0) = 0 } :=
        ⟨fun _ ↦ 0, fun a b hab ↦ False.elim (by omega), rfl, rfl⟩
      refine le_antisymm (Finset.le_inf fun r _ ↦ Finset.le_inf fun c _ ↦ ?_) ?_
      · rcases r with _ | r
        · simp
        · exfalso
          have hlt : (0 : Fin (r + 2)) < Fin.last (r + 1) := Fin.last_pos
          have h0lt : (0 : Fin (n + 1)) < 0 := by
            calc (0 : Fin (n + 1)) = c.1 0 := c.2.2.1.symm
              _ < c.1 (Fin.last (r + 1)) := c.2.1 hlt
              _ = 0 := c.2.2.2
          exact lt_irrefl 0 h0lt
      · refine le_trans (Finset.inf_le (Finset.mem_Iic.mpr (Nat.zero_le n))) ?_
        exact le_trans (Finset.inf_le (Finset.mem_univ c₀)) (by simp)
    · have hipos : 0 < i := Fin.pos_of_ne_zero hi
      rw [dagForwardDP_pos A hipos]
      have hprev :
          (Finset.univ.filter (· < i)).inf (fun p ↦ dagForwardDP A p + A p i) =
            (Finset.univ.filter (· < i)).inf fun p ↦
              (Finset.Iic n).inf fun r ↦
                Finset.univ.inf fun c :
                  { c : Fin (r + 1) → Fin (n + 1) //
                    StrictMono c ∧ c 0 = 0 ∧ c (Fin.last r) = p } ↦
                  (∑ m : Fin r, A (c.1 m.castSucc) (c.1 m.succ)) + A p i := by
        refine Finset.inf_congr rfl fun p hp ↦ ?_
        have hpk : p.1 < k := hik ▸ (Finset.mem_filter.mp hp).2
        rw [ih p.1 hpk p rfl, withTop_inf_add]
        refine Finset.inf_congr rfl fun r _ ↦ ?_
        exact withTop_inf_add Finset.univ _ (A p i)
      rw [hprev]
      refine le_antisymm
        (Finset.le_inf fun r' hr' ↦ Finset.le_inf fun c' _ ↦ ?_)
        (Finset.le_inf fun p hp ↦ Finset.le_inf fun r _ ↦ Finset.le_inf fun c _ ↦ ?_)
      · rcases r' with _ | r
        · exfalso
          exact hi (c'.2.2.2.symm.trans c'.2.2.1)
        · let p : Fin (n + 1) := c'.1 (Fin.last r).castSucc
          have hpi : p < i := by
            calc p = c'.1 (Fin.last r).castSucc := rfl
              _ < c'.1 (Fin.last (r + 1)) := c'.2.1 (Fin.castSucc_lt_last (Fin.last r))
              _ = i := c'.2.2.2
          let c : { c : Fin (r + 1) → Fin (n + 1) //
              StrictMono c ∧ c 0 = 0 ∧ c (Fin.last r) = p } :=
            ⟨fun m ↦ c'.1 m.castSucc,
              c'.2.1.comp Fin.strictMono_castSucc, c'.2.2.1, rfl⟩
          refine le_trans (Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpi⟩))
            (le_trans
              (Finset.inf_le (Finset.mem_Iic.mpr (Nat.le_of_succ_le (Finset.mem_Iic.mp hr'))))
              ((Finset.inf_le (Finset.mem_univ c)).trans_eq ?_))
          rw [Fin.sum_univ_castSucc]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ ?_) ?_
          · exact congrArg (A (c'.1 m.castSucc.castSucc))
              (congrArg c'.1 (Fin.castSucc_succ m).symm)
          · rw [Fin.succ_last, c'.2.2.2]
      · have hpi : p < i := (Finset.mem_filter.mp hp).2
        let c'Fun : Fin (r + 2) → Fin (n + 1) := Fin.snoc c.1 i
        have hc'Mono : StrictMono c'Fun := by
          intro a b hab
          cases b using Fin.lastCases with
          | last =>
            obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_of_lt hab)
            dsimp only [c'Fun]
            rw [Fin.snoc_castSucc, Fin.snoc_last]
            exact (c.2.1.monotone (Fin.le_last a')).trans_lt (c.2.2.2.symm ▸ hpi)
          | cast b' =>
            obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last
              (Fin.ne_of_lt (hab.trans (Fin.castSucc_lt_last b')))
            dsimp only [c'Fun]
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact c.2.1 (Fin.castSucc_lt_castSucc_iff.mp hab)
        have hc'0 : c'Fun 0 = 0 := by
          have h0 : (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc := rfl
          dsimp only [c'Fun]
          rw [h0, Fin.snoc_castSucc, c.2.2.1]
        have hc'Last : c'Fun (Fin.last (r + 1)) = i := by
          dsimp only [c'Fun]
          simp
        have hr1 : r + 1 ≤ n := by
          have hcard := Fintype.card_le_of_injective c'Fun hc'Mono.injective
          simp only [Fintype.card_fin] at hcard
          omega
        let c' : { c : Fin (r + 2) → Fin (n + 1) //
            StrictMono c ∧ c 0 = 0 ∧ c (Fin.last (r + 1)) = i } :=
          ⟨c'Fun, hc'Mono, hc'0, hc'Last⟩
        refine le_trans (Finset.inf_le (Finset.mem_Iic.mpr hr1))
          ((Finset.inf_le (Finset.mem_univ c')).trans_eq ?_)
        rw [Fin.sum_univ_castSucc]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ ?_) ?_
        · dsimp only [c', c'Fun]
          rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        · dsimp only [c', c'Fun]
          rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, c.2.2.2]

/-- Greatest-lower-bound characterization of `dagForwardDP A i` over all `r : ℕ` and
`StrictMono` chains `c : Fin (r + 1) → Fin (n + 1)` from `0` to `i`. -/
theorem dagForwardDP_isGLB_chainCost {n : ℕ}
    (A : Fin (n + 1) → Fin (n + 1) → WithTop α) (i : Fin (n + 1)) :
    IsGLB
      { x : WithTop α | ∃ (r : ℕ) (c : Fin (r + 1) → Fin (n + 1)),
        StrictMono c ∧ c 0 = 0 ∧ c (Fin.last r) = i ∧
        x = ∑ k : Fin r, A (c k.castSucc) (c k.succ) }
      (dagForwardDP A i) := by
  rw [dagForwardDP_eq_inf_chainCost A i]
  refine ⟨?_, ?_⟩
  · rintro x ⟨r, c, hcMono, hc0, hclast, rfl⟩
    have hr : r ≤ n := by
      have hcard := Fintype.card_le_of_injective c hcMono.injective
      simp only [Fintype.card_fin] at hcard
      omega
    exact le_trans (Finset.inf_le (Finset.mem_Iic.mpr hr))
      (Finset.inf_le (Finset.mem_univ (⟨c, hcMono, hc0, hclast⟩ :
        { c : Fin (r + 1) → Fin (n + 1) //
          StrictMono c ∧ c 0 = 0 ∧ c (Fin.last r) = i })))
  · intro y hy
    refine Finset.le_inf fun r _ ↦ Finset.le_inf fun c _ ↦ ?_
    exact hy ⟨r, c.1, c.2.1, c.2.2.1, c.2.2.2, rfl⟩

end DagChains

section DagInfChains

variable {α : Type*} [AddCommMonoid α] [ConditionallyCompleteLinearOrder α]
  [IsOrderedAddMonoid α]

/-- Indexed-infimum (`⨅`) characterization of `dagForwardDP A i` over all `r : ℕ` and
`StrictMono` chains `c : Fin (r + 1) → Fin (n + 1)` from `0` to `i` when `α` is a conditionally
complete linear order. -/
theorem dagForwardDP_eq_iInf_chainCost {n : ℕ}
    (A : Fin (n + 1) → Fin (n + 1) → WithTop α) (i : Fin (n + 1)) :
    dagForwardDP A i =
      ⨅ (r : ℕ) (c : { c : Fin (r + 1) → Fin (n + 1) //
        StrictMono c ∧ c 0 = 0 ∧ c (Fin.last r) = i }),
        ∑ k : Fin r, A (c.1 k.castSucc) (c.1 k.succ) := by
  have hglb := dagForwardDP_isGLB_chainCost A i
  have hne :
      { x : WithTop α | ∃ (r : ℕ) (c : Fin (r + 1) → Fin (n + 1)),
        StrictMono c ∧ c 0 = 0 ∧ c (Fin.last r) = i ∧
        x = ∑ k : Fin r, A (c k.castSucc) (c k.succ) }.Nonempty := by
    by_cases hi : i = 0
    · subst hi
      exact ⟨0, 0, fun _ ↦ 0, fun a b hab ↦ False.elim (by omega), rfl, rfl, by simp⟩
    · have hipos : 0 < i := Fin.pos_of_ne_zero hi
      let c₁ : Fin 2 → Fin (n + 1) := ![0, i]
      have hc₁ : StrictMono c₁ := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [c₁]
      exact ⟨A 0 i, 1, c₁, hc₁, rfl, rfl, by simp [c₁]⟩
  have hbdd : BddBelow
      { x : WithTop α | ∃ (r : ℕ) (c : Fin (r + 1) → Fin (n + 1)),
        StrictMono c ∧ c 0 = 0 ∧ c (Fin.last r) = i ∧
        x = ∑ k : Fin r, A (c k.castSucc) (c k.succ) } :=
    hglb.bddBelow
  rw [hglb.unique (isGLB_csInf hne hbdd)]
  refine le_antisymm (le_ciInf fun r ↦ ?_) (le_csInf hne ?_)
  · rcases isEmpty_or_nonempty { c : Fin (r + 1) → Fin (n + 1) //
        StrictMono c ∧ c 0 = 0 ∧ c (Fin.last r) = i } with hemp | hne_r
    · rw [WithTop.iInf_empty]
      exact le_top
    · exact le_ciInf fun c ↦ csInf_le hbdd ⟨r, c.1, c.2.1, c.2.2.1, c.2.2.2, rfl⟩
  · rintro x ⟨r, c, hcMono, hc0, hclast, rfl⟩
    have hbdd_r : ∀ r' : ℕ, BddBelow
        (Set.range fun c' : { c' : Fin (r' + 1) → Fin (n + 1) //
          StrictMono c' ∧ c' 0 = 0 ∧ c' (Fin.last r') = i } ↦
          ∑ k : Fin r', A (c'.1 k.castSucc) (c'.1 k.succ)) := fun r' ↦ by
      rcases isEmpty_or_nonempty { c' : Fin (r' + 1) → Fin (n + 1) //
          StrictMono c' ∧ c' 0 = 0 ∧ c' (Fin.last r') = i } with hemp | hner'
      · rw [Set.range_eq_empty]
        exact bddBelow_empty
      · refine ⟨dagForwardDP A i, ?_⟩
        rintro y ⟨c', rfl⟩
        exact hglb.1 ⟨r', c'.1, c'.2.1, c'.2.2.1, c'.2.2.2, rfl⟩
    have hbdd_outer : BddBelow
        (Set.range fun r' : ℕ ↦ ⨅ c' : { c' : Fin (r' + 1) → Fin (n + 1) //
          StrictMono c' ∧ c' 0 = 0 ∧ c' (Fin.last r') = i },
          ∑ k : Fin r', A (c'.1 k.castSucc) (c'.1 k.succ)) := by
      refine ⟨dagForwardDP A i, ?_⟩
      rintro y ⟨r', rfl⟩
      rcases isEmpty_or_nonempty { c' : Fin (r' + 1) → Fin (n + 1) //
          StrictMono c' ∧ c' 0 = 0 ∧ c' (Fin.last r') = i } with hemp | hner'
      · dsimp only
        rw [WithTop.iInf_empty]
        exact le_top
      · exact le_ciInf fun c' ↦ hglb.1 ⟨r', c'.1, c'.2.1, c'.2.2.1, c'.2.2.2, rfl⟩
    exact (ciInf_le hbdd_outer r).trans
      (ciInf_le (hbdd_r r) ⟨c, hcMono, hc0, hclast⟩)

end DagInfChains

/-- Canonical strict-increasing DAG quiver on `Fin (n + 1)`, with an arrow `u ⟶ v` whenever
`u < v`. -/
@[instance_reducible]
def dagQuiver (n : ℕ) : Quiver (Fin (n + 1)) where
  Hom u v := PLift (u < v)

/-- Definitional formula for `Optimization.dagQuiver`. -/
lemma dagQuiver_def (n : ℕ) : dagQuiver n = ⟨fun u v : Fin (n + 1) ↦ PLift (u < v)⟩ := rfl

section DagQuiverBridge

attribute [local instance] dagQuiver

private lemma dagQuiver_le_of_path {n : ℕ} {u v : Fin (n + 1)} (p : Quiver.Path u v) : u ≤ v := by
  induction p with
  | nil => exact le_rfl
  | cons _ e ih => exact ih.trans e.down.le

/-- Every arc-weight function on `dagQuiver n` is conservative because `dagQuiver n` admits no
nonempty closed directed walks. -/
theorem dagQuiver_isConservativeWeight {α : Type*} [AddMonoid α] [Preorder α] {n : ℕ}
    (c : ∀ {u v : Fin (n + 1)}, (u ⟶ v) → α) :
    Quiver.IsConservativeWeight c := by
  intro u p
  cases p with
  | nil => simp
  | cons p' e =>
    exfalso
    have hle : u ≤ _ := dagQuiver_le_of_path p'
    exact absurd (hle.trans_lt e.down) (lt_irrefl u)

variable {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- **DAG forward DP equals quiver shortest-path distance**: on `dagQuiver n`, `dagForwardDP`
initialized with arc costs `c` equals `Quiver.shortestPathDist c 0 i`. -/
theorem dagForwardDP_eq_shortestPathDist {n : ℕ}
    (c : ∀ {u v : Fin (n + 1)}, (u ⟶ v) → α) (i : Fin (n + 1)) :
    dagForwardDP (fun u v ↦ if h : u < v then (c ⟨h⟩ : WithTop α) else ⊤) i =
      Quiver.shortestPathDist c 0 i := by
  let A : Fin (n + 1) → Fin (n + 1) → WithTop α :=
    fun u v ↦ if h : u < v then (c ⟨h⟩ : WithTop α) else ⊤
  have hrange :
      (Set.range fun p : Quiver.Path (0 : Fin (n + 1)) i ↦
        ((p.addWeight c : α) : WithTop α)) =
      { x : WithTop α | ∃ (r : ℕ) (ch : Fin (r + 1) → Fin (n + 1)),
        StrictMono ch ∧ ch 0 = 0 ∧ ch (Fin.last r) = i ∧
        x = ∑ k : Fin r, A (ch k.castSucc) (ch k.succ) } := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      induction p with
      | nil =>
        refine ⟨0, fun _ ↦ 0, fun a b hab ↦ False.elim (by omega), rfl, rfl, by simp⟩
      | @cons u v p' e ih =>
        obtain ⟨r, ch, hmono, h0, hlast, hcost⟩ := ih
        dsimp only at hcost
        refine ⟨r + 1, Fin.snoc ch v, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          cases b using Fin.lastCases with
          | last =>
            obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_of_lt hab)
            rw [Fin.snoc_castSucc, Fin.snoc_last]
            exact (hmono.monotone (Fin.le_last a')).trans_lt (hlast ▸ e.down)
          | cast b' =>
            obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last
              (Fin.ne_of_lt (hab.trans (Fin.castSucc_lt_last b')))
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hmono (Fin.castSucc_lt_castSucc_iff.mp hab)
        · have hzero : (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc := rfl
          rw [hzero, Fin.snoc_castSucc, h0]
        · simp
        · simp only [Quiver.Path.addWeight_cons]
          rw [WithTop.coe_add, hcost, Fin.sum_univ_castSucc]
          have huv : A u v = (c e : WithTop α) := by
            obtain ⟨huv⟩ := e
            exact dite_eq_left huv
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
          · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
          · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hlast, huv]
    · rintro ⟨r, ch, hmono, h0, hlast, rfl⟩
      induction r generalizing i with
      | zero =>
        have hi0 : i = 0 := hlast.symm.trans h0
        subst hi0
        exact ⟨Quiver.Path.nil, by simp⟩
      | succ r ih =>
        let u : Fin (n + 1) := ch (Fin.last r).castSucc
        let ch' : Fin (r + 1) → Fin (n + 1) := fun k ↦ ch k.castSucc
        have hmono' : StrictMono ch' := hmono.comp Fin.strictMono_castSucc
        obtain ⟨p', hp'⟩ := ih u ch' hmono' h0 rfl
        dsimp only at hp'
        have hui : u < i := hlast ▸ hmono (Fin.castSucc_lt_last (Fin.last r))
        let e : u ⟶ i := ⟨hui⟩
        refine ⟨p'.cons e, ?_⟩
        simp only [Quiver.Path.addWeight_cons]
        rw [WithTop.coe_add, hp', Fin.sum_univ_castSucc]
        have huv : A u i = (c e : WithTop α) := dite_eq_left hui
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
        · dsimp only [ch']
          rw [Fin.castSucc_succ]
        · rw [Fin.succ_last, hlast, huv]
  have hglb := dagForwardDP_isGLB_chainCost A i
  rw [← hrange] at hglb
  exact (Quiver.shortestPathDist_eq_of_isGLB hglb).symm

/-- **Matrix-entry form of the DAG quiver shortest-path bridge**: for any finite weight matrix
`w : Fin (n + 1) → Fin (n + 1) → α`, `dagForwardDP (fun u v ↦ (w u v : WithTop α)) i` agrees
with `Quiver.shortestPathDist` on `dagQuiver n`. -/
theorem dagForwardDP_coe_eq_shortestPathDist {n : ℕ}
    (w : Fin (n + 1) → Fin (n + 1) → α) (i : Fin (n + 1)) :
    dagForwardDP (fun u v ↦ (w u v : WithTop α)) i =
      Quiver.shortestPathDist (V := Fin (n + 1)) (fun {u v} _ ↦ w u v) 0 i := by
  have hcongr :
      dagForwardDP (fun u v ↦ (w u v : WithTop α)) i =
        dagForwardDP (fun u v ↦ if _ : u < v then (w u v : WithTop α) else ⊤) i := by
    suffices ∀ (k : ℕ) (i : Fin (n + 1)), i.1 = k →
        dagForwardDP (fun u v ↦ (w u v : WithTop α)) i =
          dagForwardDP (fun u v ↦ if _ : u < v then (w u v : WithTop α) else ⊤) i from
      this i.1 i rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hik
      by_cases hi : i = 0
      · subst hi; simp
      · have hipos : 0 < i := Fin.pos_of_ne_zero hi
        rw [dagForwardDP_pos _ hipos, dagForwardDP_pos _ hipos]
        refine Finset.inf_congr rfl fun p hp ↦ ?_
        have hpi : p < i := (Finset.mem_filter.mp hp).2
        rw [ih p.1 (hik ▸ hpi) p rfl, dite_eq_left hpi]
  exact hcongr.trans (dagForwardDP_eq_shortestPathDist (fun {u v} _ ↦ w u v) i)

end DagQuiverBridge

end DagForwardDP

/-! ### Explicit `WithTop ℝ` and padding invariance witnesses -/

section Witnesses

/-- Concrete `Fin 3 × Fin 2` min-plus matrix-vector product witness over `WithTop ℝ`:
`minPlusMulVec ![![2, 5], ![1, ⊤], ![3, 0]] ![0, 1, 3] = ![2, 3]`. -/
theorem minPlusMulVec_fin3_fin2_example :
    minPlusMulVec (![![2, 5], ![1, ⊤], ![3, 0]] : Fin 3 → Fin 2 → WithTop ℝ)
      (![0, 1, 3] : Fin 3 → WithTop ℝ) = ![2, 3] := by
  have hle : ∀ x y : ℝ, x ≤ y → (x : WithTop ℝ) ≤ y := fun _ _ h ↦ WithTop.coe_le_coe.mpr h
  ext j
  rw [minPlusMulVec_apply]
  fin_cases j
  · refine le_antisymm
      ((Finset.inf_le (Finset.mem_univ (0 : Fin 3))).trans_eq (by norm_num))
      (Finset.le_inf fun i _ ↦ ?_)
    fin_cases i
    · simp
    · exact hle 2 (1 + 1) (by norm_num)
    · exact hle 2 (3 + 3) (by norm_num)
  · refine le_antisymm
      ((Finset.inf_le (Finset.mem_univ (2 : Fin 3))).trans_eq (by norm_num))
      (Finset.le_inf fun i _ ↦ ?_)
    fin_cases i
    · exact hle 3 (5 + 0) (by norm_num)
    · simp
    · simp

/-- Concrete `Fin 4 × Fin 3` padded min-plus matrix-vector product witness over `WithTop ℝ`. -/
theorem padMinPlus_fin3_fin2_example :
    minPlusMulVec
      (padMinPlusMat (by omega : 3 ≤ 4) (by omega : 2 ≤ 3)
        (![![2, 5], ![1, ⊤], ![3, 0]] : Fin 3 → Fin 2 → WithTop ℝ))
      (padMinPlusVec (by omega : 3 ≤ 4) (![0, 1, 3] : Fin 3 → WithTop ℝ)) =
      ![2, 3, ⊤] := by
  rw [minPlusMulVec_padMinPlusMat, minPlusMulVec_fin3_fin2_example]
  ext j
  fin_cases j <;> rfl

/-- Joint existential witness over `WithTop ℝ` for `minPlusMulVec` with a `⊤` entry and
padding invariance from `Fin 3 → Fin 2` to `Fin 4 → Fin 3`. -/
theorem exists_minPlusMulVec_fin3_fin2_witness :
    ∃ (A : Fin 3 → Fin 2 → WithTop ℝ) (J : Fin 3 → WithTop ℝ),
      A 1 1 = ⊤ ∧
      minPlusMulVec A J = ![2, 3] ∧
      minPlusMulVec (padMinPlusMat (by omega : 3 ≤ 4) (by omega : 2 ≤ 3) A)
        (padMinPlusVec (by omega : 3 ≤ 4) J) =
        padMinPlusVec (by omega : 2 ≤ 3) ![2, 3] :=
  ⟨![![2, 5], ![1, ⊤], ![3, 0]], ![0, 1, 3], rfl, minPlusMulVec_fin3_fin2_example,
    by rw [minPlusMulVec_padMinPlusMat, minPlusMulVec_fin3_fin2_example]⟩

end Witnesses

end Optimization
