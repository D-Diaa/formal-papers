module

public import PaperLib.Probability.SingularSPDE.RoughTensorAlgebra
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Monoid

/-!
# Formal Tensor Series, Dual Shuffle Algebra, Group-Like Tensors, and Time-Extended Signatures

In Lean with standard axioms, algebraic and analytic infrastructure for formal tensor series
$T((\mathbb{R}^d))$, the dual shuffle algebra $(T((\mathbb{R}^d)^*), \shuffle)$, the group-like set
$G(\mathbb{R}^d)$, and time-extended smooth path signatures.

## Main declarations

- `ProbabilityTheory.FullTensor`, `ProbabilityTheory.fullTensorOne`,
  `ProbabilityTheory.fullTensorMul`, `ProbabilityTheory.fullTensorTrunc`,
  `ProbabilityTheory.fullTensorInv`, `ProbabilityTheory.smoothFullSignature`.
- `ProbabilityTheory.TensorWord`, `ProbabilityTheory.DualTensor`, `ProbabilityTheory.dualWord`,
  `ProbabilityTheory.dualEmpty`, `ProbabilityTheory.tensorPairing`,
  `ProbabilityTheory.dualTensorOrder`, `ProbabilityTheory.tensorPairing_eq_trunc`,
  `ProbabilityTheory.eq_of_forall_smoothFullSignature_pairing_eq`.
- `ProbabilityTheory.rightExtendWord`, `ProbabilityTheory.shuffleMulWord`,
  `ProbabilityTheory.shuffleMul`, `ProbabilityTheory.shuffleMul_dualWord_succ_succ`,
  `ProbabilityTheory.shuffleMul_comm`,
  `ProbabilityTheory.tensorPairing_shuffleMul_smoothFullSignature`.
- `ProbabilityTheory.IsGroupLike`, `ProbabilityTheory.isGroupLike_iff_level_zero_and_shuffle`,
  `ProbabilityTheory.isGroupLike_smoothFullSignature`,
  `ProbabilityTheory.isClosed_setOf_isGroupLike`, `ProbabilityTheory.isGroupLike_of_tendsto`.
- `ProbabilityTheory.timeExtend`,
  `ProbabilityTheory.integral_tensorPairing_smoothFullSignature_eq_timeExtend`,
  `ProbabilityTheory.integral_sq_tensorPairing_smoothFullSignature_eq_timeExtend_shuffleMul`.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped Topology

namespace ProbabilityTheory

/-! ### Full formal tensor series $T((\mathbb{R}^d))$ and full smooth signatures -/

section FullTensorAlgebra

/-- Formal tensor series $T((\mathbb{R}^d)) = \prod_{k=0}^\infty (\mathbb{R}^d)^{\otimes k}$ with
coordinatewise vector-space operations and product topology. -/
abbrev FullTensor (d : ℕ) : Type := ∀ k : ℕ, (Fin k → Fin d) → ℝ

/-- Multiplicative unit $\mathbf{1} = (1, 0, 0, \dots) \in T((\mathbb{R}^d))$. -/
def fullTensorOne (d : ℕ) : FullTensor d := fun k _ ↦ if k = 0 then 1 else 0

@[simp, grind =] theorem fullTensorOne_apply (d k : ℕ) (w : Fin k → Fin d) :
    fullTensorOne d k w = if k = 0 then 1 else 0 := rfl

section FullTensorOps
variable {d : ℕ}

/-- Cauchy tensor product $\mathbf{u} \otimes \mathbf{v}$ on $T((\mathbb{R}^d))$. -/
def fullTensorMul (u v : FullTensor d) : FullTensor d := fun k w ↦ ∑ j : Fin (k + 1),
  u j.1 (fun (i : Fin j.1) ↦ w ⟨i.1, by omega⟩) *
    v (k - j.1) (fun (i : Fin (k - j.1)) ↦ w ⟨j.1 + i.1, by omega⟩)

@[simp, grind =] theorem fullTensorMul_apply (u v : FullTensor d) (k : ℕ) (w : Fin k → Fin d) :
    fullTensorMul u v k w = ∑ j : Fin (k + 1),
      u j.1 (fun (i : Fin j.1) ↦ w ⟨i.1, by omega⟩) *
        v (k - j.1) (fun (i : Fin (k - j.1)) ↦ w ⟨j.1 + i.1, by omega⟩) := rfl

@[simp, grind =] theorem fullTensorOne_mul (v : FullTensor d) :
    fullTensorMul (fullTensorOne d) v = v := by
  funext k w; rw [fullTensorMul_apply, Finset.sum_eq_single (0 : Fin (k + 1))]
  · simp only [Fin.val_zero, fullTensorOne_apply, ↓reduceIte, one_mul, Nat.sub_zero, zero_add]
  · intro j _ hj; exact by simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

@[simp, grind =] theorem mul_fullTensorOne (u : FullTensor d) :
    fullTensorMul u (fullTensorOne d) = u := by
  funext k w; rw [fullTensorMul_apply, Finset.sum_eq_single (Fin.last k)]
  · simp only [Fin.val_last, Nat.sub_self, fullTensorOne_apply, ↓reduceIte, mul_one]
  · intro j _ hj; exact by simp [show k - j.1 ≠ 0 from fun h ↦ hj (Fin.ext (by simp; omega))]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Left additivity of `fullTensorMul`. -/
theorem fullTensorMul_add_left (u₁ u₂ v : FullTensor d) :
    fullTensorMul (u₁ + u₂) v = fullTensorMul u₁ v + fullTensorMul u₂ v := by
  funext k w; simp only [Pi.add_apply, fullTensorMul_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `fullTensorMul`. -/
theorem fullTensorMul_add_right (u v₁ v₂ : FullTensor d) :
    fullTensorMul u (v₁ + v₂) = fullTensorMul u v₁ + fullTensorMul u v₂ := by
  funext k w; simp only [Pi.add_apply, fullTensorMul_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `fullTensorMul`. -/
theorem fullTensorMul_smul_left (c : ℝ) (u v : FullTensor d) :
    fullTensorMul (c • u) v = c • fullTensorMul u v := by
  funext k w; simp only [Pi.smul_apply, smul_eq_mul, fullTensorMul_apply, Finset.mul_sum, mul_assoc]

/-- Right scalar homogeneity of `fullTensorMul`. -/
theorem fullTensorMul_smul_right (c : ℝ) (u v : FullTensor d) :
    fullTensorMul u (c • v) = c • fullTensorMul u v := by
  funext k w; simp only [Pi.smul_apply, smul_eq_mul, fullTensorMul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma fullTensorMul_sub_right (u v₁ v₂ : FullTensor d) :
    fullTensorMul u (v₁ - v₂) = fullTensorMul u v₁ - fullTensorMul u v₂ := by
  rw [sub_eq_add_neg, fullTensorMul_add_right, ← neg_one_smul ℝ v₂, fullTensorMul_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

/-- Level-$N$ truncation projection $\pi_{\le N} : T((\mathbb{R}^d)) \to T^{(N)}(\mathbb{R}^d)$. -/
def fullTensorTrunc (N : ℕ) (a : FullTensor d) : TruncatedTensor d N := fun k w ↦ a k.1 w

@[simp, grind =] theorem fullTensorTrunc_apply (N : ℕ) (a : FullTensor d) (k : Fin (N + 1))
    (w : Fin k.1 → Fin d) : fullTensorTrunc N a k w = a k.1 w := rfl

@[simp, grind =] theorem fullTensorTrunc_one (N : ℕ) :
    fullTensorTrunc N (fullTensorOne d) = tensorOne d N := by funext k w; simp

@[simp, grind =] theorem fullTensorTrunc_mul (N : ℕ) (u v : FullTensor d) :
    fullTensorTrunc N (fullTensorMul u v) =
      tensorMul (fullTensorTrunc N u) (fullTensorTrunc N v) := by funext k w; simp

private lemma eq_of_forall_fullTensorTrunc_eq {a b : FullTensor d}
    (h : ∀ N, fullTensorTrunc N a = fullTensorTrunc N b) : a = b :=
  funext fun k ↦ funext fun w ↦ congrFun (congrFun (h k) ⟨k, Nat.lt_succ_self k⟩) w

/-- Associativity of the Cauchy tensor product on $T((\mathbb{R}^d))$. -/
theorem fullTensorMul_assoc (u v w : FullTensor d) :
    fullTensorMul (fullTensorMul u v) w = fullTensorMul u (fullTensorMul v w) :=
  eq_of_forall_fullTensorTrunc_eq fun N ↦ by simp only [fullTensorTrunc_mul, tensorMul_assoc]

/-- Recursive multiplicative inverse $\mathbf{u}^{-1} \in T((\mathbb{R}^d))$ for unital tensors. -/
def fullTensorInv (u : FullTensor d) : FullTensor d
  | 0, _ => 1
  | k + 1, w => -∑ j : Fin (k + 1),
      u (j.1 + 1) (fun (i : Fin (j.1 + 1)) ↦ w ⟨i.1, by omega⟩) *
        fullTensorInv u (k - j.1) (fun (i : Fin (k - j.1)) ↦ w ⟨j.1 + 1 + i.1, by omega⟩)
termination_by k _ => k
decreasing_by omega

@[simp, grind =] theorem fullTensorInv_zero (u : FullTensor d) (w : Fin 0 → Fin d) :
    fullTensorInv u 0 w = 1 := by rw [fullTensorInv]

theorem fullTensorInv_succ (u : FullTensor d) (k : ℕ) (w : Fin (k + 1) → Fin d) :
    fullTensorInv u (k + 1) w = -∑ j : Fin (k + 1),
      u (j.1 + 1) (fun (i : Fin (j.1 + 1)) ↦ w ⟨i.1, by omega⟩) *
        fullTensorInv u (k - j.1) (fun (i : Fin (k - j.1)) ↦ w ⟨j.1 + 1 + i.1, by omega⟩) := by
  rw [fullTensorInv]

/-- Right-inverse identity $\mathbf{u} \otimes \mathbf{u}^{-1} = \mathbf{1}$ for unital tensors. -/
theorem fullTensorMul_fullTensorInv {u : FullTensor d} (hu : ∀ w, u 0 w = 1) :
    fullTensorMul u (fullTensorInv u) = fullTensorOne d := by
  funext k w; cases k with
  | zero =>
    rw [fullTensorMul_apply, Finset.sum_eq_single (0 : Fin 1)]; · simp [hu]
    · intro j _ hj; exact absurd (Fin.ext (by omega)) hj
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  | succ k =>
    rw [fullTensorMul_apply, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, zero_add, Fin.val_succ, fullTensorOne_apply,
      Nat.succ_ne_zero, ↓reduceIte]
    rw [hu, one_mul, fullTensorInv_succ]
    have hcast : ∀ {a b : ℕ} (hab : a = b) (f : Fin a → Fin d) (g : Fin b → Fin d),
        (∀ i : Fin a, f i = g ⟨i.1, hab ▸ i.2⟩) → fullTensorInv u a f = fullTensorInv u b g := by
      rintro a _ rfl f g h; congr 1; exact funext h
    have hsum : ∑ x : Fin (k + 1),
        u (x.1 + 1) (fun (i : Fin (x.1 + 1)) ↦ w ⟨i.1, by omega⟩) *
          fullTensorInv u (k + 1 - (x.1 + 1))
            (fun (i : Fin (k + 1 - (x.1 + 1))) ↦ w ⟨x.1 + 1 + i.1, by omega⟩) =
        ∑ x : Fin (k + 1), u (x.1 + 1) (fun (i : Fin (x.1 + 1)) ↦ w ⟨i.1, by omega⟩) *
          fullTensorInv u (k - x.1) (fun (i : Fin (k - x.1)) ↦ w ⟨x.1 + 1 + i.1, by omega⟩) :=
      Finset.sum_congr rfl fun x _ ↦ congrArg _ (hcast (by omega) _ _ fun _ ↦ rfl)
    rw [hsum, neg_add_cancel]

/-- Left-inverse identity $\mathbf{u}^{-1} \otimes \mathbf{u} = \mathbf{1}$ for unital tensors. -/
theorem fullTensorInv_fullTensorMul {u : FullTensor d} (hu : ∀ w, u 0 w = 1) :
    fullTensorMul (fullTensorInv u) u = fullTensorOne d := by
  have hv : ∀ w, fullTensorInv u 0 w = 1 := fullTensorInv_zero u
  have hinv2 : fullTensorInv (fullTensorInv u) = u := calc
    fullTensorInv (fullTensorInv u)
      = fullTensorMul (fullTensorMul u (fullTensorInv u)) (fullTensorInv (fullTensorInv u)) := by
          rw [fullTensorMul_fullTensorInv hu, fullTensorOne_mul]
    _ = fullTensorMul u (fullTensorMul (fullTensorInv u) (fullTensorInv (fullTensorInv u))) :=
          fullTensorMul_assoc ..
    _ = u := by rw [fullTensorMul_fullTensorInv hv, mul_fullTensorOne]
  simpa only [hinv2] using fullTensorMul_fullTensorInv hv

/-- Truncation commutes with unital tensor inversion. -/
theorem fullTensorTrunc_inv {u : FullTensor d} (hu : ∀ w, u 0 w = 1) (N : ℕ) :
    fullTensorTrunc N (fullTensorInv u) = tensorInv (fullTensorTrunc N u) :=
  tensorMul_left_cancel_of_eq_one (u := fullTensorTrunc N u) (fun w ↦ hu w)
    (by rw [← fullTensorTrunc_mul, fullTensorMul_fullTensorInv hu, fullTensorTrunc_one])
    (tensorMul_tensorInv fun w ↦ hu w)

/-- Full smooth signature $S(x)_{s, t} \in T((\mathbb{R}^d))$ of a path $x$. -/
noncomputable def smoothFullSignature (x : ℝ → Fin d → ℝ) (s t : ℝ) : FullTensor d :=
  fun k w ↦ smoothSignatureLevel x k s t w

@[simp, grind =] theorem smoothFullSignature_apply (x : ℝ → Fin d → ℝ) (s t : ℝ) (k : ℕ)
    (w : Fin k → Fin d) : smoothFullSignature x s t k w = smoothSignatureLevel x k s t w := rfl

@[simp, grind =] theorem fullTensorTrunc_smoothFullSignature (N : ℕ) (x : ℝ → Fin d → ℝ)
    (s t : ℝ) : fullTensorTrunc N (smoothFullSignature x s t) = smoothSignature N x s t := rfl

@[simp, grind =] theorem smoothFullSignature_self (x : ℝ → Fin d → ℝ) (s : ℝ) :
    smoothFullSignature x s s = fullTensorOne d := by
  funext k w; cases k with | zero => rfl | succ k => simp

/-- **Chen's multiplicative identity** $S(x)_{s, u} \otimes S(x)_{u, t} = S(x)_{s, t}$ in
$T((\mathbb{R}^d))$ for a $C^1$ path $x$. -/
theorem smoothFullSignature_chen {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) (s u t : ℝ) :
    fullTensorMul (smoothFullSignature x s u) (smoothFullSignature x u t) =
      smoothFullSignature x s t := by
  refine eq_of_forall_fullTensorTrunc_eq fun N ↦ ?_
  let a := min s (min u t); let b := max s (max u t)
  have hs : s ∈ Set.Icc a b := ⟨min_le_left s _, le_max_left s _⟩
  have hu : u ∈ Set.Icc a b :=
    ⟨(min_le_right s _).trans (min_le_left u t), (le_max_left u t).trans (le_max_right s _)⟩
  have ht : t ∈ Set.Icc a b :=
    ⟨(min_le_right s _).trans (min_le_right u t), (le_max_right u t).trans (le_max_right s _)⟩
  simpa only [fullTensorTrunc_mul, fullTensorTrunc_smoothFullSignature] using
    (isTensorChenMultiplicative_smoothSignature (N := N) (a := a) (b := b) hx).2
      ⟨s, hs⟩ ⟨u, hu⟩ ⟨t, ht⟩

/-- Time-reversal inverse law $S(x)_{s, t}^{-1} = S(x)_{t, s}$ for a $C^1$ path $x$. -/
theorem fullTensorInv_smoothFullSignature {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) (s t : ℝ) :
    fullTensorInv (smoothFullSignature x s t) = smoothFullSignature x t s := by
  have h1 := smoothFullSignature_chen hx s t s
  rw [smoothFullSignature_self] at h1
  have h2 := congrArg (fullTensorMul (fullTensorInv (smoothFullSignature x s t))) h1
  rw [← fullTensorMul_assoc, fullTensorInv_fullTensorMul (fun _ ↦ rfl), fullTensorOne_mul,
    mul_fullTensorOne] at h2
  exact h2.symm

end FullTensorOps
end FullTensorAlgebra

/-! ### Dual tensor algebra $T((\mathbb{R}^d)^*)$ and duality pairing -/

section DualTensorAlgebra

/-- Multi-indices (words) over $\{0, \dots, d - 1\}$ packaged with their length. -/
abbrev TensorWord (d : ℕ) : Type := Σ k : ℕ, Fin k → Fin d

/-- Dual tensor algebra $T((\mathbb{R}^d)^*)$ of finitely supported linear combinations of words. -/
abbrev DualTensor (d : ℕ) : Type := TensorWord d →₀ ℝ

section DualOps
variable {d : ℕ}

/-- Dual basis element $e_w^* \in T((\mathbb{R}^d)^*)$ indexed by a word $w$ of length $k$. -/
noncomputable def dualWord (k : ℕ) (w : Fin k → Fin d) : DualTensor d := Finsupp.single ⟨k, w⟩ 1

lemma dualWord_def (k : ℕ) (w : Fin k → Fin d) : dualWord k w = Finsupp.single ⟨k, w⟩ 1 := rfl

/-- Empty-word dual basis element $e_\varnothing^* \in T((\mathbb{R}^d)^*)$. -/
noncomputable def dualEmpty (d : ℕ) : DualTensor d := dualWord 0 Fin.elim0

private lemma dualWord_zero_eq_dualEmpty (w : Fin 0 → Fin d) : dualWord 0 w = dualEmpty d := by
  rw [dualEmpty, Subsingleton.elim w Fin.elim0]

/-- Canonical duality pairing $\langle l, \mathbf{a} \rangle$ between `DualTensor d` and
`FullTensor d`. -/
def tensorPairing (l : DualTensor d) (a : FullTensor d) : ℝ := l.sum fun p c ↦ c * a p.1 p.2

/-- Definitional unfolding of `tensorPairing`. -/
theorem tensorPairing_def (l : DualTensor d) (a : FullTensor d) :
    tensorPairing l a = l.sum fun p c ↦ c * a p.1 p.2 := rfl

@[simp, grind =] theorem tensorPairing_dualWord (k : ℕ) (w : Fin k → Fin d) (a : FullTensor d) :
    tensorPairing (dualWord k w) a = a k w := by
  rw [tensorPairing_def, dualWord_def, Finsupp.sum_single_index (by simp), one_mul]

@[simp, grind =] theorem tensorPairing_dualEmpty (a : FullTensor d) :
    tensorPairing (dualEmpty d) a = a 0 Fin.elim0 := tensorPairing_dualWord 0 Fin.elim0 a

@[simp, grind =] theorem tensorPairing_zero_left (a : FullTensor d) : tensorPairing 0 a = 0 := by
  simp [tensorPairing_def]

/-- Left additivity of `tensorPairing`. -/
theorem tensorPairing_add_left (l₁ l₂ : DualTensor d) (a : FullTensor d) :
    tensorPairing (l₁ + l₂) a = tensorPairing l₁ a + tensorPairing l₂ a :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Left scalar homogeneity of `tensorPairing`. -/
theorem tensorPairing_smul_left (c : ℝ) (l : DualTensor d) (a : FullTensor d) :
    tensorPairing (c • l) a = c * tensorPairing l a := by
  rw [tensorPairing_def, tensorPairing_def, Finsupp.sum_smul_index (fun _ ↦ zero_mul _),
    Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

@[simp, grind =] theorem tensorPairing_neg_left (l : DualTensor d) (a : FullTensor d) :
    tensorPairing (-l) a = -tensorPairing l a := by
  simpa only [neg_one_smul, neg_one_mul] using tensorPairing_smul_left (-1) l a

/-- Left subtraction law for `tensorPairing`. -/
theorem tensorPairing_sub_left (l₁ l₂ : DualTensor d) (a : FullTensor d) :
    tensorPairing (l₁ - l₂) a = tensorPairing l₁ a - tensorPairing l₂ a := by
  rw [sub_eq_add_neg, tensorPairing_add_left, tensorPairing_neg_left, ← sub_eq_add_neg]

private lemma tensorPairing_list_sum_left (L : List (DualTensor d)) (a : FullTensor d) :
    tensorPairing L.sum a = (L.map fun l ↦ tensorPairing l a).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih => rw [List.sum_cons, tensorPairing_add_left, ih, List.map_cons, List.sum_cons]

/-- Right additivity of `tensorPairing`. -/
theorem tensorPairing_add_right (l : DualTensor d) (a₁ a₂ : FullTensor d) :
    tensorPairing l (a₁ + a₂) = tensorPairing l a₁ + tensorPairing l a₂ := by
  simp only [tensorPairing_def, Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Right scalar homogeneity of `tensorPairing`. -/
theorem tensorPairing_smul_right (l : DualTensor d) (c : ℝ) (a : FullTensor d) :
    tensorPairing l (c • a) = c * tensorPairing l a := by
  simp only [tensorPairing_def, Finsupp.sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tensorPairing_sum_right {n : ℕ} (l : DualTensor d) (s : Finset (Fin n → Bool))
    (f : (Fin n → Bool) → FullTensor d) :
    tensorPairing l (∑ i ∈ s, f i) = ∑ i ∈ s, tensorPairing l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorPairing_def]
  | insert i s hi ih => rw [Finset.sum_insert hi, tensorPairing_add_right, ih, Finset.sum_insert hi]

/-- Continuity of $\mathbf{a} \mapsto \langle l, \mathbf{a} \rangle$ on `FullTensor d`. -/
theorem continuous_tensorPairing (l : DualTensor d) :
    Continuous (fun a : FullTensor d ↦ tensorPairing l a) := by
  simp only [tensorPairing_def, Finsupp.sum]
  exact continuous_finsetSum l.support fun p _ ↦
    continuous_const.mul ((continuous_apply p.2).comp (continuous_apply p.1))

/-- Maximum word length occurring in the support of $l \in T((\mathbb{R}^d)^*)$. -/
def dualTensorOrder (l : DualTensor d) : ℕ := l.support.sup Sigma.fst

@[simp, grind =] theorem dualTensorOrder_zero : dualTensorOrder (0 : DualTensor d) = 0 := by
  simp [dualTensorOrder]

@[simp, grind =] theorem dualTensorOrder_dualWord (k : ℕ) (w : Fin k → Fin d) :
    dualTensorOrder (dualWord k w) = k := by
  rw [dualTensorOrder, dualWord_def, Finsupp.support_single _ one_ne_zero, Finset.sup_singleton]

/-- Pairing of $l \in T((\mathbb{R}^d)^*)$ against $x \in T^{(N)}(\mathbb{R}^d)$. -/
def truncTensorPairing {N : ℕ} (l : DualTensor d) (x : TruncatedTensor d N) : ℝ :=
  l.sum fun p c ↦ if h : p.1 < N + 1 then c * x ⟨p.1, h⟩ p.2 else 0

/-- `tensorPairing l a` depends only on `fullTensorTrunc (dualTensorOrder l) a`. -/
theorem tensorPairing_eq_trunc (l : DualTensor d) (a : FullTensor d) :
    tensorPairing l a = truncTensorPairing l (fullTensorTrunc (dualTensorOrder l) a) := by
  simp only [tensorPairing_def, truncTensorPairing, Finsupp.sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  split_ifs with hlt
  · rfl
  · exact absurd (Nat.lt_succ_of_le (Finset.le_sup (f := Sigma.fst) hp)) hlt

private def smoothStepDeriv (s : ℝ) : ℝ := max 0 (6 * s * (1 - s))

private noncomputable def smoothStep (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, smoothStepDeriv s

private lemma continuous_smoothStepDeriv : Continuous smoothStepDeriv :=
  continuous_const.max
    ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))

private lemma hasDerivAt_smoothStep (t : ℝ) : HasDerivAt smoothStep (smoothStepDeriv t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_smoothStepDeriv.intervalIntegrable 0 t)
    (continuous_smoothStepDeriv.stronglyMeasurableAtFilter volume (𝓝 t))
    continuous_smoothStepDeriv.continuousAt

private lemma contDiff_smoothStep : ContDiff ℝ 1 smoothStep :=
  contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothStep t).differentiableAt,
    by simpa only [funext fun t ↦ (hasDerivAt_smoothStep t).deriv] using continuous_smoothStepDeriv⟩

private lemma smoothStepDeriv_eq_zero {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) : smoothStepDeriv s = 0 := by
  simp only [smoothStepDeriv, max_eq_left_iff]; rcases hs with h0 | h1 <;> nlinarith

private lemma smoothStep_one_sub_zero : smoothStep 1 - smoothStep 0 = 1 := by
  have hcongr : ∫ s in (0 : ℝ)..1, smoothStepDeriv s = ∫ s in (0 : ℝ)..1, (6 * s - 6 * s ^ 2) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs; simp only [smoothStepDeriv]
      rw [max_eq_right (by nlinarith [hs.1, hs.2])]; ring
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) (6 * s - 6 * s ^ 2) s := fun s _ ↦
    (((hasDerivAt_pow 2 s).const_mul 3).fun_sub
      ((hasDerivAt_pow 3 s).const_mul 2)).congr_deriv (by ring)
  have hc : Continuous (fun s : ℝ ↦ 6 * s - 6 * s ^ 2) :=
    (continuous_const.mul continuous_id).sub (continuous_const.mul (continuous_pow 2))
  rw [smoothStep, smoothStep, intervalIntegral.integral_same, sub_zero, hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]; norm_num

private lemma smoothSignatureLevel_congr_deriv_of_le {x y : ℝ → Fin d → ℝ} {s t : ℝ} (hst : s ≤ t)
    (h : ∀ r ∈ Set.Icc s t, deriv x r = deriv y r) :
    ∀ (m : ℕ) (w : Fin m → Fin d), smoothSignatureLevel x m s t w = smoothSignatureLevel y m s t w
  | 0, _ => rfl
  | m + 1, w => by
      rw [smoothSignatureLevel_succ, smoothSignatureLevel_succ]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hst] at hr
      rw [smoothSignatureLevel_congr_deriv_of_le hr.1
        (fun u hu ↦ h u ⟨hu.1, hu.2.trans hr.2⟩) m _, h r hr]

private def fullTensorFinProd : (n : ℕ) → (Fin n → FullTensor d) → FullTensor d
  | 0, _ => fullTensorOne d
  | n + 1, B => fullTensorMul (fullTensorFinProd n (fun i ↦ B i.castSucc)) (B (Fin.last n))

private lemma level_zero_of_eq_zero {B : FullTensor d} (hB : ∀ ξ, B 0 ξ = 0) {a : ℕ} (ha : a = 0)
    (f : Fin a → Fin d) : B a f = 0 := by subst ha; exact hB f

private lemma fullTensorFinProd_lt_eq_zero :
    ∀ {n : ℕ} {B : Fin n → FullTensor d}, (∀ r ξ, B r 0 ξ = 0) →
      ∀ {m : ℕ}, m < n → ∀ (u : Fin m → Fin d), fullTensorFinProd n B m u = 0
  | 0, _, _, m, hm, _ => absurd hm (Nat.not_lt_zero m)
  | n + 1, B, hB0, m, hm, u => by
      rw [fullTensorFinProd, fullTensorMul_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hjm : j.1 = m
      · rw [level_zero_of_eq_zero (hB0 (Fin.last n)) (by omega) _, mul_zero]
      · rw [fullTensorFinProd_lt_eq_zero (fun r ξ ↦ hB0 r.castSucc ξ) (by omega) _, zero_mul]

private lemma fullTensorFinProd_diag :
    ∀ (n : ℕ) {B : Fin n → FullTensor d}, (∀ r ξ, B r 0 ξ = 0) →
      ∀ (u : Fin n → Fin d), fullTensorFinProd n B n u = ∏ r : Fin n, B r 1 (fun _ ↦ u r)
  | 0, _, _, _ => by simp [fullTensorFinProd]
  | n + 1, B, hB0, u => by
      rw [fullTensorFinProd, fullTensorMul_apply,
        Finset.sum_eq_single ((Fin.last n).castSucc), Fin.prod_univ_castSucc]
      · simp only [Fin.val_castSucc, Fin.val_last]
        have hL : (fun (i : Fin n) ↦ u ⟨i.1, by omega⟩) = fun i ↦ u i.castSucc := rfl
        have hcast : ∀ {a : ℕ} (ha : a = 1) (f : Fin a → Fin d),
            B (Fin.last n) a f = B (Fin.last n) 1 (fun _ ↦ f ⟨0, ha ▸ zero_lt_one⟩) := by
          intro a ha f; subst ha; congr 1; funext x
          exact congrArg f (Subsingleton.elim x ⟨0, zero_lt_one⟩)
        rw [hL, fullTensorFinProd_diag n (fun r ξ ↦ hB0 r.castSucc ξ), hcast (by omega) _]; rfl
      · intro j _ hj
        have hne : j.1 ≠ n := fun h ↦ hj (Fin.ext (by simpa using h))
        by_cases hlt : j.1 < n
        · rw [fullTensorFinProd_lt_eq_zero (fun r ξ ↦ hB0 r.castSucc ξ) hlt _, zero_mul]
        · rw [level_zero_of_eq_zero (hB0 (Fin.last n)) (by omega) _, mul_zero]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim

private lemma fullTensorMul_sum_bool {n : ℕ} (s : Finset (Fin n → Bool))
    (f : (Fin n → Bool) → FullTensor d) (v : FullTensor d) :
    fullTensorMul (∑ ε ∈ s, f ε) v = ∑ ε ∈ s, fullTensorMul (f ε) v := by
  classical
  induction s using Finset.induction_on with
  | empty => funext m ξ; simp [fullTensorMul_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, fullTensorMul_add_left, ih, Finset.sum_insert ha]

private lemma fullTensorFinProd_sub_one :
    ∀ (n : ℕ) (A : Fin n → FullTensor d),
      fullTensorFinProd n (fun r ↦ A r - fullTensorOne d) =
        ∑ ε : Fin n → Bool, (∏ r : Fin n, if ε r then (1 : ℝ) else -1) •
          fullTensorFinProd n (fun r ↦ if ε r then A r else fullTensorOne d)
  | 0, _ => by simp [fullTensorFinProd]
  | n + 1, A => by
      rw [fullTensorFinProd, fullTensorFinProd_sub_one n (fun i ↦ A i.castSucc),
        ← (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Bool).sum_comp,
        Fintype.sum_prod_type, Finset.sum_comm, fullTensorMul_sum_bool]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [Fintype.sum_bool, fullTensorMul_sub_right, fullTensorMul_smul_left,
        fullTensorMul_smul_left]
      dsimp only [Fin.snocEquiv, Equiv.coe_fn_mk, fullTensorFinProd]
      simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true,
        ↓reduceIte, mul_one, mul_neg, neg_smul, ← sub_eq_add_neg]

/-- **Separation of `DualTensor d` by smooth path signatures**: two dual tensors pairing
identically against $S(x)_{0, T}$ for all $C^1$ paths $x$ and horizons $T \in \mathbb{R}$ are
equal. -/
theorem eq_of_forall_smoothFullSignature_pairing_eq {l₁ l₂ : DualTensor d}
    (h : ∀ (x : ℝ → Fin d → ℝ) (T : ℝ), ContDiff ℝ 1 x →
      tensorPairing l₁ (smoothFullSignature x 0 T) =
        tensorPairing l₂ (smoothFullSignature x 0 T)) : l₁ = l₂ := by
  suffices h0 : ∀ l : DualTensor d,
      (∀ (x : ℝ → Fin d → ℝ) (T : ℝ), ContDiff ℝ 1 x →
        tensorPairing l (smoothFullSignature x 0 T) = 0) → l = 0 from
    sub_eq_zero.mp <| h0 (l₁ - l₂) fun x T hx ↦ by rw [tensorPairing_sub_left, h x T hx, sub_self]
  intro l h; by_contra hl
  obtain ⟨⟨k, w⟩, hmem, hsup⟩ :=
    Finset.exists_mem_eq_sup l.support (Finsupp.support_nonempty_iff.mpr hl) Sigma.fst
  let segPath (b : Bool) (c : Fin d) (m : ℕ) (t : ℝ) (i : Fin d) : ℝ :=
    if b = true ∧ c = i then smoothStep (t - m) else 0
  have hseg_cd : ∀ b c m, ContDiff ℝ 1 (segPath b c m) := fun b c m ↦ contDiff_pi' fun i ↦ by
    by_cases hb : b = true ∧ c = i
    · have heq : (fun t ↦ segPath b c m t i) = smoothStep ∘ ((id : ℝ → ℝ) - fun _ ↦ (m : ℝ)) :=
        funext fun t ↦ by simp [segPath, hb]
      rw [heq]; exact contDiff_smoothStep.comp (contDiff_id.sub contDiff_const)
    · simpa only [segPath, hb, ↓reduceIte] using contDiff_const
  let stepPath (ε : Fin k → Bool) (t : ℝ) (i : Fin d) : ℝ :=
    ∑ r : Fin k, segPath (ε r) (w r) r.1 t i
  have hstep_cd : ∀ ε, ContDiff ℝ 1 (stepPath ε) := fun ε ↦
    contDiff_pi' fun i ↦ ContDiff.sum fun r _ ↦ contDiff_pi.mp (hseg_cd (ε r) (w r) r.1) i
  have hderiv_seg : ∀ b c m u,
      deriv (segPath b c m) u = fun i ↦ if b = true ∧ c = i then smoothStepDeriv (u - m) else 0 :=
    fun b c m u ↦ funext fun i ↦ by
      rw [← (hasDerivAt_coord_of_contDiff (hseg_cd b c m) i u).deriv]
      by_cases hb : b = true ∧ c = i
      · simp only [segPath, hb]
        exact (((hasDerivAt_smoothStep (u - m)).comp u
          ((hasDerivAt_id u).sub_const (m : ℝ))).congr_deriv (mul_one _)).deriv
      · simp [segPath, hb]
  let A : Fin k → FullTensor d := fun r ↦
    smoothFullSignature (segPath true (w r) r.1) r.1 (r.1 + 1)
  have hseg : ∀ (ε : Fin k → Bool) (r : Fin k),
      smoothFullSignature (stepPath ε) r.1 (r.1 + 1) =
        if ε r then A r else fullTensorOne d := fun ε r ↦ by
    have hcongr : smoothFullSignature (stepPath ε) r.1 (r.1 + 1) =
        smoothFullSignature (segPath (ε r) (w r) r.1) r.1 (r.1 + 1) := by
      funext m ξ; refine smoothSignatureLevel_congr_deriv_of_le (by linarith) (fun u hu ↦ ?_) m ξ
      funext i; rw [← (hasDerivAt_coord_of_contDiff (hstep_cd ε) i u).deriv]
      have hd_sum : HasDerivAt (fun t ↦ stepPath ε t i)
          (∑ q : Fin k, if ε q = true ∧ w q = i then smoothStepDeriv (u - q.1) else 0) u :=
        HasDerivAt.fun_sum fun q _ ↦ by
          have hdq := hasDerivAt_coord_of_contDiff (hseg_cd (ε q) (w q) q.1) i u
          rwa [hderiv_seg] at hdq
      rw [hd_sum.deriv, Finset.sum_eq_single r, hderiv_seg]
      · intro q _ hqr
        have hout : u - q.1 ≤ 0 ∨ 1 ≤ u - q.1 := by
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hqr) with hlt | hgt
          · right; have : (q.1 : ℝ) + 1 ≤ r.1 := by exact_mod_cast hlt
            linarith [hu.1]
          · left; have : (r.1 : ℝ) + 1 ≤ q.1 := by exact_mod_cast hgt
            linarith [hu.2]
        simp [smoothStepDeriv_eq_zero hout]
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
    rw [hcongr]; cases hε : ε r
    · simp only [Bool.false_eq_true, ↓reduceIte]; funext m ξ
      have hfalse : segPath false (w r) r.1 = 0 := by funext t i; simp [segPath]
      rw [hfalse]
      cases m with | zero => rfl | succ m => simp [smoothFullSignature, smoothSignatureLevel_succ]
    · rfl
  have hprod_chen : ∀ (ε : Fin k → Bool) (n : ℕ) (hn : n ≤ k),
      fullTensorFinProd n (fun r : Fin n ↦
          if ε ⟨r.1, Nat.lt_of_lt_of_le r.2 hn⟩ then A ⟨r.1, Nat.lt_of_lt_of_le r.2 hn⟩
          else fullTensorOne d) = smoothFullSignature (stepPath ε) 0 n := by
    intro ε n; induction n with
    | zero => intro _; simp [fullTensorFinProd]
    | succ n ih =>
      intro hn; rw [fullTensorFinProd]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hn), ← hseg ε ⟨n, hn⟩, Nat.cast_succ,
        smoothFullSignature_chen (hstep_cd ε) 0 n (n + 1)]
  let B : Fin k → FullTensor d := fun r ↦ A r - fullTensorOne d
  have hB0 : ∀ r ξ, B r 0 ξ = 0 := fun _ _ ↦ sub_self 1
  have hB1 : ∀ r (u : Fin 1 → Fin d), B r 1 u = if w r = u 0 then 1 else 0 := fun r u ↦ by
    change smoothSignatureLevel (segPath true (w r) r.1) 1 r.1 (r.1 + 1) u -
      fullTensorOne d 1 u = _
    rw [smoothSignatureLevel_one (hseg_cd true (w r) r.1)]
    by_cases hwu : w r = u 0 <;>
      simp [segPath, hwu, add_sub_cancel_left, smoothStep_one_sub_zero]
  have hpair_zero : tensorPairing l (fullTensorFinProd k B) = 0 := by
    rw [fullTensorFinProd_sub_one k A, tensorPairing_sum_right]
    exact Finset.sum_eq_zero fun ε _ ↦ by
      rw [tensorPairing_smul_right, hprod_chen ε k le_rfl, h (stepPath ε) k (hstep_cd ε), mul_zero]
  have hpair_eq : tensorPairing l (fullTensorFinProd k B) = l ⟨k, w⟩ := by
    rw [tensorPairing_def, Finsupp.sum, Finset.sum_eq_single ⟨k, w⟩]
    · rw [fullTensorFinProd_diag k hB0 w, Finset.prod_eq_one (fun r _ ↦ by simp [hB1]), mul_one]
    · intro ⟨m, u⟩ hmu hne
      rcases lt_or_eq_of_le ((Finset.le_sup (f := Sigma.fst) hmu).trans_eq hsup) with hlt | hmeq
      · rw [fullTensorFinProd_lt_eq_zero hB0 hlt u, mul_zero]
      · subst hmeq; rw [fullTensorFinProd_diag m hB0 u]
        have hdiff : ∃ r : Fin m, w r ≠ u r := by
          by_contra! hall; exact hne (Sigma.ext rfl (heq_of_eq (funext hall).symm))
        obtain ⟨r, hr⟩ := hdiff
        rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hB1, hr]), mul_zero]
    · exact fun hm ↦ (hm hmem).elim
  exact Finsupp.mem_support_iff.mp hmem (hpair_eq.symm.trans hpair_zero)

end DualOps
end DualTensorAlgebra

/-! ### Shuffle product $\shuffle$ on `DualTensor d` and smooth-signature multiplicativity -/

section ShuffleProduct
variable {d : ℕ}

private lemma Finsupp_single_eq_smul_dualWord (p : TensorWord d) (c : ℝ) :
    Finsupp.single p c = c • dualWord p.1 p.2 := by
  rw [dualWord_def, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Right letter-concatenation operator $(- \otimes e_c^*)$ on $T((\mathbb{R}^d)^*)$. -/
noncomputable def rightExtendWord (c : Fin d) (l : DualTensor d) : DualTensor d :=
  l.sum fun p r ↦ r • dualWord (p.1 + 1) (Fin.snoc p.2 c)

@[simp, grind =] theorem rightExtendWord_dualWord (c : Fin d) (k : ℕ) (w : Fin k → Fin d) :
    rightExtendWord c (dualWord k w) = dualWord (k + 1) (Fin.snoc w c) := by
  rw [rightExtendWord, dualWord_def, Finsupp.sum_single_index (by simp), one_smul]

@[simp, grind =] theorem rightExtendWord_zero (c : Fin d) :
    rightExtendWord c (0 : DualTensor d) = 0 := by simp [rightExtendWord]

/-- Additivity of `rightExtendWord c`. -/
theorem rightExtendWord_add (c : Fin d) (l₁ l₂ : DualTensor d) :
    rightExtendWord c (l₁ + l₂) = rightExtendWord c l₁ + rightExtendWord c l₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)

/-- Scalar homogeneity of `rightExtendWord c`. -/
theorem rightExtendWord_smul (c : Fin d) (r : ℝ) (l : DualTensor d) :
    rightExtendWord c (r • l) = r • rightExtendWord c l := by
  rw [rightExtendWord, rightExtendWord,
    Finsupp.sum_smul_index (fun p ↦ zero_smul ℝ (dualWord (p.1 + 1) (Fin.snoc p.2 c)))]
  simp only [Finsupp.sum, Finset.smul_sum, mul_smul]

/-- Continuity of $s \mapsto \langle l, S(x)_{a, s} \rangle$ for a $C^1$ path $x$. -/
theorem continuous_tensorPairing_smoothFullSignature {x : ℝ → Fin d → ℝ}
    (hx : ContDiff ℝ 1 x) (l : DualTensor d) (a : ℝ) :
    Continuous (fun s ↦ tensorPairing l (smoothFullSignature x a s)) :=
  (continuous_tensorPairing l).comp
    (continuous_pi fun k ↦ continuous_pi fun w ↦ continuous_smoothSignatureLevel hx k a w)

/-- Integral duality formula $\langle l \otimes e_c^*, S(x)_{s, t} \rangle =
\int_s^t \langle l, S(x)_{s, r} \rangle\,x'_c(r)\,\mathrm{d}r$. -/
theorem tensorPairing_rightExtendWord_smoothFullSignature {x : ℝ → Fin d → ℝ}
    (hx : ContDiff ℝ 1 x) (c : Fin d) (l : DualTensor d) (s t : ℝ) :
    tensorPairing (rightExtendWord c l) (smoothFullSignature x s t) =
      ∫ r in s..t, tensorPairing l (smoothFullSignature x s r) * deriv x r c := by
  have hc_deriv : Continuous (fun r ↦ deriv x r c) :=
    (continuous_apply c).comp (hx.continuous_deriv le_rfl)
  refine Finsupp.induction_linear l (by simp) (fun l₁ l₂ h₁ h₂ ↦ ?_) fun ⟨k, w⟩ a ↦ ?_
  · have hf₁ : Continuous (fun r ↦ tensorPairing l₁ (smoothFullSignature x s r) * deriv x r c) :=
      (continuous_tensorPairing_smoothFullSignature hx l₁ s).mul hc_deriv
    have hf₂ : Continuous (fun r ↦ tensorPairing l₂ (smoothFullSignature x s r) * deriv x r c) :=
      (continuous_tensorPairing_smoothFullSignature hx l₂ s).mul hc_deriv
    rw [rightExtendWord_add, tensorPairing_add_left, h₁, h₂,
      ← intervalIntegral.integral_add (hf₁.intervalIntegrable s t) (hf₂.intervalIntegrable s t)]
    exact intervalIntegral.integral_congr fun r _ ↦ by rw [tensorPairing_add_left, add_mul]
  · rw [Finsupp_single_eq_smul_dualWord, rightExtendWord_smul, tensorPairing_smul_left]
    simp_rw [tensorPairing_smul_left, tensorPairing_dualWord, smoothFullSignature_apply, mul_assoc]
    rw [intervalIntegral.integral_const_mul, rightExtendWord_dualWord, tensorPairing_dualWord,
      smoothFullSignature_apply, smoothSignatureLevel_succ]
    exact congrArg (a * ·)
      (intervalIntegral.integral_congr fun r _ ↦ by simp [Fin.snoc_castSucc, Fin.snoc_last])

/-- Shuffle product of two basis words $p, q \in \mathrm{TensorWord}\,d$. -/
noncomputable def shuffleMulWord (p q : TensorWord d) : DualTensor d :=
  ((shuffleWords p.1 q.1 p.2 q.2).map fun w ↦ dualWord (p.1 + q.1) w).sum

/-- Bilinear shuffle product $l_1 \shuffle l_2$ on $T((\mathbb{R}^d)^*)$. -/
noncomputable def shuffleMul (l₁ l₂ : DualTensor d) : DualTensor d :=
  l₁.sum fun p c₁ ↦ l₂.sum fun q c₂ ↦ (c₁ * c₂) • shuffleMulWord p q

@[simp, grind =] theorem shuffleMul_dualWord (a b : ℕ) (u : Fin a → Fin d) (v : Fin b → Fin d) :
    shuffleMul (dualWord a u) (dualWord b v) = shuffleMulWord ⟨a, u⟩ ⟨b, v⟩ := by
  rw [shuffleMul, dualWord_def, dualWord_def, Finsupp.sum_single_index (by simp [Finsupp.sum]),
    Finsupp.sum_single_index (by simp), one_mul, one_smul]

@[simp, grind =] theorem shuffleMul_zero_left (l : DualTensor d) : shuffleMul 0 l = 0 := by
  simp [shuffleMul]

@[simp, grind =] theorem shuffleMul_zero_right (l : DualTensor d) : shuffleMul l 0 = 0 := by
  simp [shuffleMul]

/-- Left additivity of `shuffleMul`. -/
theorem shuffleMul_add_left (l₁ l₂ m : DualTensor d) :
    shuffleMul (l₁ + l₂) m = shuffleMul l₁ m + shuffleMul l₂ m :=
  Finsupp.sum_add_index' (fun _ ↦ by simp [Finsupp.sum])
    (fun _ _ _ ↦ by simp only [Finsupp.sum, add_mul, add_smul, Finset.sum_add_distrib])

/-- Right additivity of `shuffleMul`. -/
theorem shuffleMul_add_right (l m₁ m₂ : DualTensor d) :
    shuffleMul l (m₁ + m₂) = shuffleMul l m₁ + shuffleMul l m₂ := by
  have hinner : ∀ p c₁, ((m₁ + m₂).sum fun q c₂ ↦ (c₁ * c₂) • shuffleMulWord p q) =
      (m₁.sum fun q c₂ ↦ (c₁ * c₂) • shuffleMulWord p q) +
        (m₂.sum fun q c₂ ↦ (c₁ * c₂) • shuffleMulWord p q) :=
    fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [mul_add, add_smul])
  rw [shuffleMul, shuffleMul, shuffleMul]; simp_rw [hinner]
  simp only [Finsupp.sum, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `shuffleMul`. -/
theorem shuffleMul_smul_left (c : ℝ) (l₁ l₂ : DualTensor d) :
    shuffleMul (c • l₁) l₂ = c • shuffleMul l₁ l₂ := by
  rw [shuffleMul, shuffleMul, Finsupp.sum_smul_index (fun _ ↦ by simp [Finsupp.sum])]
  simp only [Finsupp.sum, Finset.smul_sum, mul_assoc, mul_smul]

/-- Right scalar homogeneity of `shuffleMul`. -/
theorem shuffleMul_smul_right (c : ℝ) (l₁ l₂ : DualTensor d) :
    shuffleMul l₁ (c • l₂) = c • shuffleMul l₁ l₂ := by
  have hinner : ∀ p c₁, ((c • l₂).sum fun q c₂ ↦ (c₁ * c₂) • shuffleMulWord p q) =
      c • (l₂.sum fun q c₂ ↦ (c₁ * c₂) • shuffleMulWord p q) := fun _ _ ↦ by
    rw [Finsupp.sum_smul_index (fun _ ↦ by simp)]
    simp only [Finsupp.sum, Finset.smul_sum, ← mul_smul]
    exact Finset.sum_congr rfl fun _ _ ↦ congrArg (· • _) (by ring)
  rw [shuffleMul, shuffleMul]; simp_rw [hinner]; simp only [Finsupp.sum, Finset.smul_sum]

/-- **Shuffle identity on basis words for smooth full signatures**. -/
theorem tensorPairing_shuffleMulWord_smoothFullSignature {x : ℝ → Fin d → ℝ}
    (hx : ContDiff ℝ 1 x) (p q : TensorWord d) (s t : ℝ) :
    tensorPairing (shuffleMulWord p q) (smoothFullSignature x s t) =
      smoothSignatureLevel x p.1 s t p.2 * smoothSignatureLevel x q.1 s t q.2 := by
  rw [shuffleMulWord, tensorPairing_list_sum_left, List.map_map]
  have hmap : ((shuffleWords p.1 q.1 p.2 q.2).map
      ((fun l ↦ tensorPairing l (smoothFullSignature x s t)) ∘ dualWord (p.1 + q.1))) =
      (shuffleWords p.1 q.1 p.2 q.2).map (smoothSignatureLevel x (p.1 + q.1) s t) :=
    List.map_congr_left fun _ _ ↦ by simp
  rw [hmap, ← smoothSignatureLevel_mul_eq_shuffleWords hx p.1 q.1 s t p.2 q.2]

/-- **Shuffle product identity for smooth full signatures**:
$\langle l_1 \shuffle l_2, S(x)_{s, t} \rangle =
\langle l_1, S(x)_{s, t} \rangle \cdot \langle l_2, S(x)_{s, t} \rangle$. -/
theorem tensorPairing_shuffleMul_smoothFullSignature {x : ℝ → Fin d → ℝ}
    (hx : ContDiff ℝ 1 x) (l₁ l₂ : DualTensor d) (s t : ℝ) :
    tensorPairing (shuffleMul l₁ l₂) (smoothFullSignature x s t) =
      tensorPairing l₁ (smoothFullSignature x s t) *
        tensorPairing l₂ (smoothFullSignature x s t) := by
  refine Finsupp.induction_linear l₁ (by simp)
    (fun u v hu hv ↦ by rw [shuffleMul_add_left, tensorPairing_add_left, tensorPairing_add_left,
      hu, hv, add_mul]) fun ⟨a, u⟩ c₁ ↦ ?_
  refine Finsupp.induction_linear l₂ (by simp)
    (fun w z hw hz ↦ by rw [shuffleMul_add_right, tensorPairing_add_left, tensorPairing_add_left,
      hw, hz, mul_add]) fun ⟨b, v⟩ c₂ ↦ ?_
  rw [Finsupp_single_eq_smul_dualWord, Finsupp_single_eq_smul_dualWord,
    shuffleMul_smul_left, shuffleMul_smul_right, shuffleMul_dualWord,
    tensorPairing_smul_left, tensorPairing_smul_left, tensorPairing_smul_left,
    tensorPairing_smul_left, tensorPairing_dualWord, tensorPairing_dualWord,
    smoothFullSignature_apply, smoothFullSignature_apply,
    tensorPairing_shuffleMulWord_smoothFullSignature hx ⟨a, u⟩ ⟨b, v⟩ s t]
  ring

@[simp, grind =] theorem shuffleMul_dualEmpty_left (l : DualTensor d) :
    shuffleMul (dualEmpty d) l = l :=
  eq_of_forall_smoothFullSignature_pairing_eq fun x T hx ↦ by
    rw [tensorPairing_shuffleMul_smoothFullSignature hx, tensorPairing_dualEmpty,
      smoothFullSignature_apply, smoothSignatureLevel_zero, one_mul]

@[simp, grind =] theorem shuffleMul_dualEmpty_right (l : DualTensor d) :
    shuffleMul l (dualEmpty d) = l :=
  eq_of_forall_smoothFullSignature_pairing_eq fun x T hx ↦ by
    rw [tensorPairing_shuffleMul_smoothFullSignature hx, tensorPairing_dualEmpty,
      smoothFullSignature_apply, smoothSignatureLevel_zero, mul_one]

/-- **Commutativity of the shuffle product**: $l_1 \shuffle l_2 = l_2 \shuffle l_1$. -/
theorem shuffleMul_comm (l₁ l₂ : DualTensor d) : shuffleMul l₁ l₂ = shuffleMul l₂ l₁ :=
  eq_of_forall_smoothFullSignature_pairing_eq fun x T hx ↦ by
    rw [tensorPairing_shuffleMul_smoothFullSignature hx,
      tensorPairing_shuffleMul_smoothFullSignature hx, mul_comm]

private lemma hasDerivAt_smoothSig_succ {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x)
    (m : ℕ) (w : Fin (m + 1) → Fin d) (r : ℝ) :
    HasDerivAt (fun s ↦ smoothSignatureLevel x (m + 1) 0 s w)
      (smoothSignatureLevel x m 0 r (fun i ↦ w i.castSucc) * deriv x r (w (Fin.last m))) r := by
  have hc := (continuous_smoothSignatureLevel hx m 0 (fun i ↦ w i.castSucc)).mul
    ((continuous_apply (w (Fin.last m))).comp (hx.continuous_deriv le_rfl))
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    (hc.stronglyMeasurableAtFilter volume (𝓝 r)) hc.continuousAt

/-- **Recursive shuffle formula** on non-empty basis words:
$e_u^* \shuffle e_v^* = (e_{u'}^* \shuffle e_v^*) \otimes e_{u_a}^* +
(e_u^* \shuffle e_{v'}^*) \otimes e_{v_b}^*$. -/
theorem shuffleMul_dualWord_succ_succ (a b : ℕ) (u : Fin (a + 1) → Fin d)
    (v : Fin (b + 1) → Fin d) :
    shuffleMul (dualWord (a + 1) u) (dualWord (b + 1) v) =
      rightExtendWord (u (Fin.last a))
        (shuffleMul (dualWord a (fun i ↦ u i.castSucc)) (dualWord (b + 1) v)) +
      rightExtendWord (v (Fin.last b))
        (shuffleMul (dualWord (a + 1) u) (dualWord b (fun i ↦ v i.castSucc))) := by
  refine eq_of_forall_smoothFullSignature_pairing_eq fun x T hx ↦ ?_
  rw [tensorPairing_shuffleMul_smoothFullSignature hx, tensorPairing_add_left,
    tensorPairing_rightExtendWord_smoothFullSignature hx,
    tensorPairing_rightExtendWord_smoothFullSignature hx]
  simp only [tensorPairing_dualWord, smoothFullSignature_apply,
    tensorPairing_shuffleMul_smoothFullSignature hx]
  have hcont : ∀ (p q : ℕ) (w₁ : Fin p → Fin d) (w₂ : Fin q → Fin d) (c : Fin d),
      Continuous (fun r ↦ (smoothSignatureLevel x p 0 r w₁ *
        smoothSignatureLevel x q 0 r w₂) * deriv x r c) := fun p q w₁ w₂ c ↦
    ((continuous_smoothSignatureLevel hx p 0 w₁).mul
      (continuous_smoothSignatureLevel hx q 0 w₂)).mul
      ((continuous_apply c).comp (hx.continuous_deriv le_rfl))
  have hc1 := hcont a (b + 1) (fun i ↦ u i.castSucc) v (u (Fin.last a))
  have hc2 := hcont (a + 1) b u (fun i ↦ v i.castSucc) (v (Fin.last b))
  have hc12 : Continuous (fun r ↦
      (smoothSignatureLevel x a 0 r (fun i ↦ u i.castSucc) * smoothSignatureLevel x (b + 1) 0 r v) *
        deriv x r (u (Fin.last a)) +
      (smoothSignatureLevel x (a + 1) 0 r u * smoothSignatureLevel x b 0 r (fun i ↦ v i.castSucc)) *
        deriv x r (v (Fin.last b))) := hc1.add hc2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ smoothSignatureLevel x (a + 1) 0 s u * smoothSignatureLevel x (b + 1) 0 s v)
    (fun r _ ↦ ((hasDerivAt_smoothSig_succ hx a u r).fun_mul
      (hasDerivAt_smoothSig_succ hx b v r)).congr_deriv (by ring))
    (hc12.intervalIntegrable 0 T)
  rw [smoothSignatureLevel_self_succ, zero_mul, sub_zero,
    intervalIntegral.integral_add (hc1.intervalIntegrable 0 T)
      (hc2.intervalIntegrable 0 T)] at hftc
  exact hftc.symm

end ShuffleProduct

/-! ### Group-like elements $G(\mathbb{R}^d) \subset T((\mathbb{R}^d))$ -/

section GroupLike
variable {d : ℕ}

/-- An element $\mathbf{a} \in T((\mathbb{R}^d))$ is **group-like**
($\mathbf{a} \in G(\mathbb{R}^d)$) if $\mathbf{a} \ne 0$ and pairing against $\mathbf{a}$ is a
shuffle homomorphism. -/
def IsGroupLike (a : FullTensor d) : Prop :=
  a ≠ 0 ∧ ∀ l₁ l₂ : DualTensor d,
    tensorPairing (shuffleMul l₁ l₂) a = tensorPairing l₁ a * tensorPairing l₂ a

/-- Every group-like element has scalar level-$0$ entry equal to $1$: $\pi_0(\mathbf{a}) = 1$. -/
theorem IsGroupLike.level_zero {a : FullTensor d} (ha : IsGroupLike a) :
    a 0 Fin.elim0 = 1 := by
  have hne : ∃ p : TensorWord d, a p.1 p.2 ≠ 0 := by
    by_contra! hzero; exact ha.1 (funext fun k ↦ funext fun w ↦ hzero ⟨k, w⟩)
  obtain ⟨⟨k, w⟩, hkw⟩ := hne
  have hid := ha.2 (dualWord k w) (dualEmpty d)
  rw [shuffleMul_dualEmpty_right, tensorPairing_dualWord, tensorPairing_dualEmpty] at hid
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp (show a k w * (a 0 Fin.elim0 - 1) = 0 by linarith)).resolve_left hkw)

/-- Characterization of `IsGroupLike` via $\pi_0(\mathbf{a}) = 1$ and shuffle multiplicativity. -/
theorem isGroupLike_iff_level_zero_and_shuffle {a : FullTensor d} :
    IsGroupLike a ↔ a 0 Fin.elim0 = 1 ∧ ∀ l₁ l₂ : DualTensor d,
      tensorPairing (shuffleMul l₁ l₂) a = tensorPairing l₁ a * tensorPairing l₂ a := by
  refine ⟨fun ha ↦ ⟨ha.level_zero, ha.2⟩, fun ⟨h0, hsh⟩ ↦ ⟨?_, hsh⟩⟩
  intro ha0; have h1 : a 0 Fin.elim0 = 0 := by rw [ha0]; rfl
  linarith

/-- **Smooth signatures are group-like**: for every $C^1$ path $x : \mathbb{R} \to \mathbb{R}^d$
and all $s, t \in \mathbb{R}$, $S(x)_{s, t} \in G(\mathbb{R}^d)$. -/
theorem isGroupLike_smoothFullSignature {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) (s t : ℝ) :
    IsGroupLike (smoothFullSignature x s t) :=
  isGroupLike_iff_level_zero_and_shuffle.mpr
    ⟨rfl, fun l₁ l₂ ↦ tensorPairing_shuffleMul_smoothFullSignature hx l₁ l₂ s t⟩

/-- The unit tensor $\mathbf{1} \in T((\mathbb{R}^d))$ is group-like. -/
theorem isGroupLike_fullTensorOne (d : ℕ) : IsGroupLike (fullTensorOne d) := by
  simpa only [smoothFullSignature_self] using
    isGroupLike_smoothFullSignature (x := fun _ (_ : Fin d) ↦ (0 : ℝ)) contDiff_const 0 0

/-- $G(\mathbb{R}^d) = \{\mathbf{a} \mid \mathrm{IsGroupLike}\,\mathbf{a}\}$ is closed in the
product topology of coordinatewise convergence on `FullTensor d`. -/
theorem isClosed_setOf_isGroupLike (d : ℕ) : IsClosed {a : FullTensor d | IsGroupLike a} := by
  have heq : {a : FullTensor d | IsGroupLike a} = {a | a 0 Fin.elim0 = 1} ∩
      ⋂ (l₁ : DualTensor d) (l₂ : DualTensor d),
        {a | tensorPairing (shuffleMul l₁ l₂) a = tensorPairing l₁ a * tensorPairing l₂ a} := by
    ext a; simp [isGroupLike_iff_level_zero_and_shuffle]
  rw [heq]
  exact (isClosed_eq ((continuous_apply Fin.elim0).comp (continuous_apply 0))
    continuous_const).inter (isClosed_iInter fun l₁ ↦ isClosed_iInter fun l₂ ↦
      isClosed_eq (continuous_tensorPairing (shuffleMul l₁ l₂))
        ((continuous_tensorPairing l₁).mul (continuous_tensorPairing l₂)))

/-- Coordinatewise convergence of group-like formal tensor series preserves `IsGroupLike`. -/
theorem isGroupLike_of_tendsto {ι : Type*} {F : Filter ι} [NeBot F] {f : ι → FullTensor d}
    {a : FullTensor d} (hf : ∀ᶠ i in F, IsGroupLike (f i))
    (hlim : ∀ k w, Tendsto (fun i ↦ f i k w) F (𝓝 (a k w))) : IsGroupLike a :=
  (isClosed_setOf_isGroupLike d).mem_of_tendsto
    (tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr (hlim k)) hf

end GroupLike

/-! ### Time-channel extension `timeExtend`, time-integral identities, and witnesses -/

section TimeExtensionAndWitnesses

/-- Right time-channel extension $l \mapsto l \otimes e_0^*$ on $T((\mathbb{R}^{1 + d})^*)$. -/
noncomputable def timeExtend {d : ℕ} (l : DualTensor (1 + d)) : DualTensor (1 + d) :=
  l.sum fun p c ↦ c • dualWord (p.1 + 1) (Fin.snoc p.2 0)

@[simp, grind =] theorem timeExtend_dualWord {d : ℕ} (k : ℕ) (w : Fin k → Fin (1 + d)) :
    timeExtend (dualWord k w) = dualWord (k + 1) (Fin.snoc w 0) := rightExtendWord_dualWord 0 k w

@[simp, grind =] theorem timeExtend_zero {d : ℕ} : timeExtend (0 : DualTensor (1 + d)) = 0 :=
  rightExtendWord_zero 0

/-- Additivity of `timeExtend`. -/
theorem timeExtend_add {d : ℕ} (l₁ l₂ : DualTensor (1 + d)) :
    timeExtend (l₁ + l₂) = timeExtend l₁ + timeExtend l₂ := rightExtendWord_add 0 l₁ l₂

/-- Scalar homogeneity of `timeExtend`. -/
theorem timeExtend_smul {d : ℕ} (c : ℝ) (l : DualTensor (1 + d)) :
    timeExtend (c • l) = c • timeExtend l := rightExtendWord_smul 0 c l

/-- **Fundamental time-integral identity** for smooth time-augmented paths: if
$\hat{x} : \mathbb{R} \to \mathbb{R}^{1 + d}$ is $C^1$ with $\hat{x}_t(0) = t$, then
$\int_a^t \langle l, S(\hat{x})_{a, s} \rangle\,\mathrm{d}s =
\langle \mathrm{timeExtend}\,l, S(\hat{x})_{a, t} \rangle$. -/
theorem integral_tensorPairing_smoothFullSignature_eq_timeExtend {d : ℕ}
    {xHat : ℝ → Fin (1 + d) → ℝ} (hxHat : ContDiff ℝ 1 xHat) (htime : ∀ t, xHat t 0 = t)
    (l : DualTensor (1 + d)) (a t : ℝ) :
    ∫ s in a..t, tensorPairing l (smoothFullSignature xHat a s) =
      tensorPairing (timeExtend l) (smoothFullSignature xHat a t) := by
  have hderiv0 : ∀ s, deriv xHat s 0 = 1 := fun s ↦ by
    have hd := hasDerivAt_coord_of_contDiff hxHat 0 s
    rw [show (fun r ↦ xHat r 0) = id from funext htime] at hd
    exact hd.unique (hasDerivAt_id s)
  change _ = tensorPairing (rightExtendWord 0 l) (smoothFullSignature xHat a t)
  rw [tensorPairing_rightExtendWord_smoothFullSignature hxHat]
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [hderiv0 s, mul_one]

/-- **Quadratic time-integral identity**:
$\int_a^t \langle l, S(\hat{x})_{a, s} \rangle^2\,\mathrm{d}s =
\langle \mathrm{timeExtend}(l \shuffle l), S(\hat{x})_{a, t} \rangle$. -/
theorem integral_sq_tensorPairing_smoothFullSignature_eq_timeExtend_shuffleMul {d : ℕ}
    {xHat : ℝ → Fin (1 + d) → ℝ} (hxHat : ContDiff ℝ 1 xHat) (htime : ∀ t, xHat t 0 = t)
    (l : DualTensor (1 + d)) (a t : ℝ) :
    ∫ s in a..t, (tensorPairing l (smoothFullSignature xHat a s)) ^ 2 =
      tensorPairing (timeExtend (shuffleMul l l)) (smoothFullSignature xHat a t) := by
  simp_rw [sq, ← tensorPairing_shuffleMul_smoothFullSignature hxHat l l a]
  exact integral_tensorPairing_smoothFullSignature_eq_timeExtend hxHat htime (shuffleMul l l) a t

/-- Explicit shuffle product of two length-$1$ basis words:
$e_{(i)}^* \shuffle e_{(j)}^* = e_{(i, j)}^* + e_{(j, i)}^*$. -/
theorem shuffleMul_singleton_singleton {d : ℕ} (i j : Fin d) :
    shuffleMul (dualWord 1 (fun _ ↦ i)) (dualWord 1 (fun _ ↦ j)) =
      dualWord 2 (Fin.snoc (fun _ : Fin 1 ↦ i) j) +
        dualWord 2 (Fin.snoc (fun _ : Fin 1 ↦ j) i) := by
  rw [shuffleMul_dualWord_succ_succ 0 0 (fun _ ↦ i) (fun _ ↦ j),
    dualWord_zero_eq_dualEmpty, dualWord_zero_eq_dualEmpty,
    shuffleMul_dualEmpty_left, shuffleMul_dualEmpty_right,
    rightExtendWord_dualWord, rightExtendWord_dualWord, add_comm]

private lemma shuffleMul_singleton_self {d : ℕ} (i : Fin d) :
    shuffleMul (dualWord 1 (fun _ ↦ i)) (dualWord 1 (fun _ ↦ i)) =
      (2 : ℝ) • dualWord 2 (fun _ ↦ i) := by
  have hsnoc : Fin.snoc (fun _ : Fin 1 ↦ i) i = (fun _ : Fin 2 ↦ i) := by funext r; simp [Fin.snoc]
  rw [shuffleMul_singleton_singleton, hsnoc, ← two_smul ℝ]

/-- Non-idempotence witness for `shuffleMul`: a length-$1$ basis word differs from its shuffle
square. -/
theorem shuffleMul_singleton_self_ne {d : ℕ} (i : Fin d) :
    shuffleMul (dualWord 1 (fun _ ↦ i)) (dualWord 1 (fun _ ↦ i)) ≠ dualWord 1 (fun _ ↦ i) := by
  intro h; have hord := congrArg dualTensorOrder h
  have h2 : dualTensorOrder ((2 : ℝ) • dualWord 2 (fun _ ↦ i)) = 2 := by
    rw [dualWord_def, Finsupp.smul_single, smul_eq_mul, mul_one,
      dualTensorOrder, Finsupp.support_single _ two_ne_zero, Finset.sup_singleton]
  rw [shuffleMul_singleton_self, h2, dualTensorOrder_dualWord] at hord; omega

/-- Positive nontriviality witness for `IsGroupLike`: in dimension $d + 1$, there exists a
group-like formal tensor series distinct from `fullTensorOne`. -/
theorem exists_isGroupLike_ne_fullTensorOne (d : ℕ) :
    ∃ a : FullTensor (d + 1), IsGroupLike a ∧ a ≠ fullTensorOne (d + 1) := by
  let x : ℝ → Fin (d + 1) → ℝ := fun t _ ↦ t
  have hx : ContDiff ℝ 1 x := contDiff_pi' fun _ ↦ contDiff_id
  refine ⟨smoothFullSignature x 0 1, isGroupLike_smoothFullSignature hx 0 1, fun heq ↦ ?_⟩
  have h1 : smoothFullSignature x 0 1 1 (fun _ ↦ 0) =
      fullTensorOne (d + 1) 1 (fun _ ↦ 0) := by rw [heq]
  rw [smoothFullSignature_apply, smoothSignatureLevel_one hx] at h1; norm_num [x] at h1

/-- Negative witness: the zero formal tensor series is never group-like. -/
theorem not_isGroupLike_zero (d : ℕ) : ¬ IsGroupLike (0 : FullTensor d) := fun h ↦ h.1 rfl

/-- Sharpness witness: in dimension $d + 1$, there exists a unital tensor ($a_0 = 1$) that fails
shuffle multiplicativity and is therefore not group-like. -/
theorem exists_unital_not_isGroupLike (d : ℕ) :
    ∃ a : FullTensor (d + 1), (∀ w, a 0 w = 1) ∧ ¬ IsGroupLike a := by
  let a : FullTensor (d + 1) := fun k _ ↦ if k ≤ 1 then 1 else 0
  refine ⟨a, fun _ ↦ rfl, fun ha ↦ ?_⟩
  let l : DualTensor (d + 1) := dualWord 1 (fun _ ↦ 0)
  have hsh := ha.2 l l
  rw [shuffleMul_singleton_self, tensorPairing_smul_left, tensorPairing_dualWord,
    tensorPairing_dualWord] at hsh
  norm_num [a] at hsh

end TimeExtensionAndWitnesses

end ProbabilityTheory
