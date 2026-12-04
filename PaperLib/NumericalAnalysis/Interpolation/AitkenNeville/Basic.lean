module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Positivity

/-!
# Univariate Aitken–Neville Recursion and Centered Midpoint Binomial Weights

Contiguous sub-stencil univariate Lagrange interpolation, Aitken–Neville linear step weights,
polynomial and pointwise Aitken–Neville recursions, iterated multi-step Aitken–Neville tables from
arbitrary base stencil degree, and centered uniform-grid midpoint binomial weights.

## Main declarations

* `PaperLib.Lagrange.stencilInterp`: univariate Lagrange interpolating polynomial of `f` on the
  contiguous `(l + 1)`-node sub-stencil `x j, x (j + 1), …, x (j + l)`, with
  `PaperLib.Lagrange.stencilInterp_def`, `PaperLib.Lagrange.stencilInterp_zero`,
  `PaperLib.Lagrange.eval_stencilInterp_eq_sum`, `PaperLib.Lagrange.eval_stencilInterp_node`,
  `PaperLib.Lagrange.eval_stencilInterp_node_of_injective`,
  `PaperLib.Lagrange.degree_stencilInterp_lt`, `PaperLib.Lagrange.natDegree_stencilInterp_le`,
  `PaperLib.Lagrange.stencilInterp_eq_self`, `PaperLib.Lagrange.stencilInterp_const`,
  `PaperLib.Lagrange.stencilInterp_add`, `PaperLib.Lagrange.stencilInterp_sub`,
  `PaperLib.Lagrange.stencilInterp_smul`, `PaperLib.Lagrange.stencilInterp_shift`, and
  `PaperLib.Lagrange.eval_stencilInterp_affine`.
* `PaperLib.Lagrange.nevilleWeightLeft`, `PaperLib.Lagrange.nevilleWeightRight`: left and right
  linear weights in a single univariate Aitken–Neville step from degree `l` to `l + 1`, with
  partition-of-unity, nodal boundary, and strict `(0, 1)` interior positivity properties on `ℝ`.
* `PaperLib.Lagrange.stencilInterp_succ`, `PaperLib.Lagrange.eval_stencilInterp_succ`: polynomial
  and pointwise univariate Aitken–Neville recursion identities.
* `PaperLib.Lagrange.nevilleUp`, `PaperLib.Lagrange.nevilleUp_stencilInterp_eq`,
  `PaperLib.Lagrange.nevilleUp_two_mul_sub_one_eq`: iterated linear Aitken–Neville recursion
  starting from degree-`r` sub-stencil values.
* `PaperLib.Lagrange.nevilleWeightLeft_uniform_midpoint`,
  `PaperLib.Lagrange.nevilleWeightRight_uniform_midpoint`: closed-form Aitken–Neville step weights
  at the central cell midpoint on a uniform grid.
* `PaperLib.Lagrange.wenoMidpointOptWeight`, `PaperLib.Lagrange.wenoMidpointOptWeight_pos`,
  `PaperLib.Lagrange.wenoMidpointOptWeight_symm`,
  `PaperLib.Lagrange.sum_wenoMidpointOptWeight_eq_one`,
  `PaperLib.Lagrange.eval_stencilInterp_two_mul_sub_one_midpoint`: centered binomial optimal linear
  weights and exact decomposition of the degree-`(2r - 1)` midpoint value into `r` degree-`r`
  sub-stencil midpoint values, together with explicit six-node (`r = 3`) quintic exactness
  benchmarks.

## References

* A. C. Aitken, *On Interpolation by Iteration of Proportional Parts, without the Use of
  Differences*, Proc. Edinb. Math. Soc. **3** (1932), 56–76, `doi:10.1017/S0013091500013808`.
* G.-S. Jiang and C.-W. Shu, *Efficient Implementation of Weighted ENO Schemes*, J. Comput. Phys.
  **126** (1996), no. 1, 202–228, `doi:10.1006/jcph.1996.0130`.
* M. J. D. Powell, *Approximation Theory and Methods*, Cambridge University Press, 1981,
  `doi:10.1017/CBO9781139171502`.
* A. Quarteroni, R. Sacco, and F. Saleri, *Numerical Mathematics*, 2nd ed., Texts in Applied
  Mathematics, Springer, 2007, `doi:10.1007/b98885`.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Texts in Applied
  Mathematics, Springer, 2002, `doi:10.1007/978-0-387-21738-3`.
* E. Süli and D. F. Mayers, *An Introduction to Numerical Analysis*, Cambridge University Press,
  2003, `doi:10.1017/CBO9780511801181`.
-/

public section

open scoped Polynomial

namespace PaperLib.Lagrange

/-! ### Contiguous sub-stencil Lagrange interpolation -/

private lemma injOn_fin_of_injOn_Icc {α : Type*} {x : ℕ → α} {j l : ℕ}
    (hx : Set.InjOn x (Set.Icc j (j + l))) :
    Set.InjOn (fun m : Fin (l + 1) ↦ x (j + m)) (Finset.univ : Finset (Fin (l + 1))) := by
  intro a _ b _ hab
  have ha : j + a.val ∈ Set.Icc j (j + l) := ⟨by omega, by omega⟩
  have hb : j + b.val ∈ Set.Icc j (j + l) := ⟨by omega, by omega⟩
  have hval := hx ha hb hab
  exact Fin.ext (by omega)

section StencilInterp

variable {F : Type*} [Field F]

/-- Univariate Lagrange interpolating polynomial of `f : F → F` on the contiguous `(l + 1)`-node
sub-stencil `x j, x (j + 1), …, x (j + l)`. -/
noncomputable def stencilInterp (x : ℕ → F) (f : F → F) (j l : ℕ) : Polynomial F :=
  _root_.Lagrange.interpolate (Finset.univ : Finset (Fin (l + 1))) (fun m ↦ x (j + m))
    (fun m ↦ f (x (j + m)))

theorem stencilInterp_def (x : ℕ → F) (f : F → F) (j l : ℕ) :
    stencilInterp x f j l =
      _root_.Lagrange.interpolate (Finset.univ : Finset (Fin (l + 1))) (fun m ↦ x (j + m))
        (fun m ↦ f (x (j + m))) := by
  rfl

@[simp, grind =]
theorem stencilInterp_zero (x : ℕ → F) (f : F → F) (j : ℕ) :
    stencilInterp x f j 0 = Polynomial.C (f (x j)) := by
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext m
    simp [Fin.eq_zero m]
  rw [stencilInterp_def, huniv, _root_.Lagrange.interpolate_singleton]
  simp

/-- Pointwise evaluation of `PaperLib.Lagrange.stencilInterp` expanded in the sub-stencil Lagrange
basis. -/
theorem eval_stencilInterp_eq_sum (x : ℕ → F) (f : F → F) (j l : ℕ) (t : F) :
    (stencilInterp x f j l).eval t =
      ∑ m : Fin (l + 1),
        f (x (j + m)) *
          (_root_.Lagrange.basis Finset.univ (fun q : Fin (l + 1) ↦ x (j + q)) m).eval t := by
  simp [stencilInterp_def, _root_.Lagrange.interpolate_apply, Polynomial.eval_finsetSum]

/-- `PaperLib.Lagrange.stencilInterp` depends on `f` only through its values at the stencil
nodes `x (j + m)` for `m ≤ l`. -/
theorem stencilInterp_congr (x : ℕ → F) {f g : F → F} {j l : ℕ}
    (hfg : ∀ m ≤ l, f (x (j + m)) = g (x (j + m))) :
    stencilInterp x f j l = stencilInterp x g j l :=
  _root_.Lagrange.interpolate_eq_of_values_eq_on _ _ fun m _ ↦
    hfg m.val (Nat.lt_succ_iff.mp m.isLt)

/-- For pairwise distinct stencil nodes on `Set.Icc j (j + l)`,
`PaperLib.Lagrange.stencilInterp x f j l` evaluates to `f (x (j + m))` at every stencil node
`x (j + m)` with `m ≤ l`. -/
theorem eval_stencilInterp_node {x : ℕ → F} (f : F → F) {j l m : ℕ}
    (hx : Set.InjOn x (Set.Icc j (j + l))) (hm : m ≤ l) :
    (stencilInterp x f j l).eval (x (j + m)) = f (x (j + m)) := by
  let idx : Fin (l + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  simpa [stencilInterp_def, idx] using
    _root_.Lagrange.eval_interpolate_at_node (fun q : Fin (l + 1) ↦ f (x (j + q)))
      (injOn_fin_of_injOn_Icc hx) (Finset.mem_univ idx)

/-- For globally injective nodes `x`, `PaperLib.Lagrange.stencilInterp x f j l` evaluates to
`f (x (j + m))` at every stencil node `x (j + m)` with `m ≤ l`. -/
theorem eval_stencilInterp_node_of_injective {x : ℕ → F} (f : F → F) {j l m : ℕ}
    (hx : Function.Injective x) (hm : m ≤ l) :
    (stencilInterp x f j l).eval (x (j + m)) = f (x (j + m)) :=
  eval_stencilInterp_node f hx.injOn hm

/-- For pairwise distinct stencil nodes on `Set.Icc j (j + l)`,
`PaperLib.Lagrange.stencilInterp x f j l` agrees with `f` at `x k` for every
`k ∈ Set.Icc j (j + l)`. -/
theorem eval_stencilInterp_of_mem_Icc {x : ℕ → F} (f : F → F) {j l k : ℕ}
    (hx : Set.InjOn x (Set.Icc j (j + l))) (hk : k ∈ Set.Icc j (j + l)) :
    (stencilInterp x f j l).eval (x k) = f (x k) := by
  rcases hk with ⟨hjk, hkl⟩
  have hk_eq : j + (k - j) = k := by omega
  rw [← hk_eq, eval_stencilInterp_node f hx (by omega)]

private lemma natDegree_basisDivisor_le (a b : F) :
    (_root_.Lagrange.basisDivisor a b).natDegree ≤ 1 := by
  by_cases hab : a = b
  · subst hab
    simp [_root_.Lagrange.natDegree_basisDivisor_self]
  · rw [_root_.Lagrange.natDegree_basisDivisor_of_ne hab]

/-- Every `(l + 1)`-node sub-stencil Lagrange interpolant has `natDegree` at most `l`. -/
theorem natDegree_stencilInterp_le (x : ℕ → F) (f : F → F) (j l : ℕ) :
    (stencilInterp x f j l).natDegree ≤ l := by
  rw [stencilInterp_def, _root_.Lagrange.interpolate_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le l, fun m _ ↦ ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [_root_.Lagrange.basis]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ q ∈ Finset.univ.erase m,
        (_root_.Lagrange.basisDivisor (x (j + m)) (x (j + q))).natDegree
      ≤ ∑ _q ∈ Finset.univ.erase m, 1 :=
        Finset.sum_le_sum fun q _ ↦ natDegree_basisDivisor_le _ _
    _ = l := by simp

/-- Every `(l + 1)`-node sub-stencil Lagrange interpolant has `degree` strictly less than
`l + 1`. -/
theorem degree_stencilInterp_lt (x : ℕ → F) (f : F → F) (j l : ℕ) :
    (stencilInterp x f j l).degree < (l + 1 : ℕ) :=
  lt_of_le_of_lt Polynomial.degree_le_natDegree
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (natDegree_stencilInterp_le x f j l)))

/-- Polynomial reproduction: for pairwise distinct nodes on `Set.Icc j (j + l)`,
`PaperLib.Lagrange.stencilInterp` reproduces every polynomial `p` of `natDegree` at most `l`. -/
theorem stencilInterp_eq_self {x : ℕ → F} {p : Polynomial F} {j l : ℕ}
    (hx : Set.InjOn x (Set.Icc j (j + l))) (hp : p.natDegree ≤ l) :
    stencilInterp x (fun t ↦ p.eval t) j l = p := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (l + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  exact (_root_.Lagrange.eq_interpolate (injOn_fin_of_injOn_Icc hx) hdeg).symm

/-- Polynomial reproduction for globally injective nodes `x`. -/
theorem stencilInterp_eq_self_of_injective {x : ℕ → F} {p : Polynomial F} {j l : ℕ}
    (hx : Function.Injective x) (hp : p.natDegree ≤ l) :
    stencilInterp x (fun t ↦ p.eval t) j l = p :=
  stencilInterp_eq_self hx.injOn hp

/-- Constant reproduction: for pairwise distinct nodes on `Set.Icc j (j + l)`,
`PaperLib.Lagrange.stencilInterp` maps the constant function `fun _ ↦ c` to `Polynomial.C c`. -/
theorem stencilInterp_const {x : ℕ → F} (c : F) {j l : ℕ}
    (hx : Set.InjOn x (Set.Icc j (j + l))) :
    stencilInterp x (fun _ ↦ c) j l = Polynomial.C c := by
  simpa using stencilInterp_eq_self (p := Polynomial.C c) hx (by simp)

/-- Constant reproduction for globally injective nodes `x`. -/
theorem stencilInterp_const_of_injective {x : ℕ → F} (c : F) {j l : ℕ}
    (hx : Function.Injective x) :
    stencilInterp x (fun _ ↦ c) j l = Polynomial.C c :=
  stencilInterp_const c hx.injOn

@[simp, grind =]
theorem stencilInterp_zero_fn (x : ℕ → F) (j l : ℕ) :
    stencilInterp x (fun _ ↦ (0 : F)) j l = 0 := by
  simp [stencilInterp_def]

/-- Additivity of `PaperLib.Lagrange.stencilInterp` in the interpolated function. -/
theorem stencilInterp_add (x : ℕ → F) (f g : F → F) (j l : ℕ) :
    stencilInterp x (fun t ↦ f t + g t) j l = stencilInterp x f j l + stencilInterp x g j l :=
  (_root_.Lagrange.interpolate (Finset.univ : Finset (Fin (l + 1))) (fun m ↦ x (j + m))).map_add
    _ _

/-- Subtraction linearity of `PaperLib.Lagrange.stencilInterp` in the interpolated function. -/
theorem stencilInterp_sub (x : ℕ → F) (f g : F → F) (j l : ℕ) :
    stencilInterp x (fun t ↦ f t - g t) j l = stencilInterp x f j l - stencilInterp x g j l :=
  (_root_.Lagrange.interpolate (Finset.univ : Finset (Fin (l + 1))) (fun m ↦ x (j + m))).map_sub
    _ _

/-- Scalar linearity of `PaperLib.Lagrange.stencilInterp` in the interpolated function. -/
theorem stencilInterp_smul (x : ℕ → F) (c : F) (f : F → F) (j l : ℕ) :
    stencilInterp x (fun t ↦ c • f t) j l = c • stencilInterp x f j l :=
  (_root_.Lagrange.interpolate (Finset.univ : Finset (Fin (l + 1))) (fun m ↦ x (j + m))).map_smul
    c _

/-- Index-shift invariance of `PaperLib.Lagrange.stencilInterp`: shifting the node sequence by
`s` shifts the starting stencil index by `s`. -/
theorem stencilInterp_shift (x : ℕ → F) (f : F → F) (s j l : ℕ) :
    stencilInterp (fun m ↦ x (s + m)) f j l = stencilInterp x f (s + j) l := by
  simp only [stencilInterp_def]
  have hnodes :
      (fun m : Fin (l + 1) ↦ x (s + (j + m))) = fun m : Fin (l + 1) ↦ x (s + j + m) :=
    funext fun m ↦ by rw [Nat.add_assoc]
  have hvals :
      (fun m : Fin (l + 1) ↦ f (x (s + (j + m)))) = fun m : Fin (l + 1) ↦ f (x (s + j + m)) :=
    funext fun m ↦ by rw [Nat.add_assoc]
  rw [hnodes, hvals]

private lemma basis_affine_eval {ι : Type*} [DecidableEq ι] {s : Finset ι} {ξ : ι → F}
    {a h : F} (hh : h ≠ 0) (m : ι) (τ : F) :
    (_root_.Lagrange.basis s (fun q ↦ a + ξ q * h) m).eval (a + τ * h) =
      (_root_.Lagrange.basis s ξ m).eval τ := by
  simp only [_root_.Lagrange.basis, _root_.Lagrange.basisDivisor, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  have h1 : a + ξ m * h - (a + ξ q * h) = (ξ m - ξ q) * h := by ring
  have h2 : a + τ * h - (a + ξ q * h) = (τ - ξ q) * h := by ring
  rw [h1, h2]
  calc ((ξ m - ξ q) * h)⁻¹ * ((τ - ξ q) * h)
      = (ξ m - ξ q)⁻¹ * (τ - ξ q) * (h⁻¹ * h) := by rw [mul_inv_rev]; ring
    _ = (ξ m - ξ q)⁻¹ * (τ - ξ q) := by rw [inv_mul_cancel₀ hh, mul_one]

/-- Affine invariance of pointwise sub-stencil Lagrange evaluation under `u ↦ a + u * h` for
`h ≠ 0`. -/
theorem eval_stencilInterp_affine {a h : F} (hh : h ≠ 0) (x : ℕ → F) (f : F → F) (j l : ℕ)
    (τ : F) :
    (stencilInterp (fun m ↦ a + x m * h) f j l).eval (a + τ * h) =
      (stencilInterp x (fun u ↦ f (a + u * h)) j l).eval τ := by
  rw [eval_stencilInterp_eq_sum, eval_stencilInterp_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [basis_affine_eval hh m τ]

end StencilInterp

/-! ### Univariate Aitken–Neville step weights and polynomial/pointwise recursion -/

section NevilleField

variable {F : Type*} [Field F]

/-- Left linear weight `(t - x (j + l + 1)) / (x j - x (j + l + 1))` in a single univariate
Aitken–Neville step from degree `l` to `l + 1`. -/
noncomputable def nevilleWeightLeft (x : ℕ → F) (j l : ℕ) (t : F) : F :=
  (t - x (j + l + 1)) / (x j - x (j + l + 1))

/-- Right linear weight `(x j - t) / (x j - x (j + l + 1))` in a single univariate Aitken–Neville
step from degree `l` to `l + 1`. -/
noncomputable def nevilleWeightRight (x : ℕ → F) (j l : ℕ) (t : F) : F :=
  (x j - t) / (x j - x (j + l + 1))

theorem nevilleWeightLeft_def (x : ℕ → F) (j l : ℕ) (t : F) :
    nevilleWeightLeft x j l t = (t - x (j + l + 1)) / (x j - x (j + l + 1)) := by
  rfl

theorem nevilleWeightRight_def (x : ℕ → F) (j l : ℕ) (t : F) :
    nevilleWeightRight x j l t = (x j - t) / (x j - x (j + l + 1)) := by
  rfl

/-- Partition of unity for the left and right Aitken–Neville step weights when the outer stencil
endpoints `x j` and `x (j + l + 1)` are distinct. -/
theorem nevilleWeightLeft_add_nevilleWeightRight {x : ℕ → F} {j l : ℕ}
    (hx : x j ≠ x (j + l + 1)) (t : F) :
    nevilleWeightLeft x j l t + nevilleWeightRight x j l t = 1 := by
  rw [nevilleWeightLeft_def, nevilleWeightRight_def, ← add_div,
    show t - x (j + l + 1) + (x j - t) = x j - x (j + l + 1) by ring,
    div_self (sub_ne_zero.mpr hx)]

/-- Expression of `PaperLib.Lagrange.nevilleWeightRight` as
`1 - PaperLib.Lagrange.nevilleWeightLeft` when `x j ≠ x (j + l + 1)`. -/
theorem nevilleWeightRight_eq_one_sub {x : ℕ → F} {j l : ℕ}
    (hx : x j ≠ x (j + l + 1)) (t : F) :
    nevilleWeightRight x j l t = 1 - nevilleWeightLeft x j l t :=
  eq_sub_of_add_eq' (nevilleWeightLeft_add_nevilleWeightRight hx t)

/-- At the left endpoint `x j`, `PaperLib.Lagrange.nevilleWeightLeft` equals `1` when
`x j ≠ x (j + l + 1)`. -/
theorem nevilleWeightLeft_self {x : ℕ → F} {j l : ℕ} (hx : x j ≠ x (j + l + 1)) :
    nevilleWeightLeft x j l (x j) = 1 :=
  div_self (sub_ne_zero.mpr hx)

@[simp, grind =]
theorem nevilleWeightLeft_right (x : ℕ → F) (j l : ℕ) :
    nevilleWeightLeft x j l (x (j + l + 1)) = 0 := by
  rw [nevilleWeightLeft_def, sub_self, zero_div]

@[simp, grind =]
theorem nevilleWeightRight_self (x : ℕ → F) (j l : ℕ) :
    nevilleWeightRight x j l (x j) = 0 := by
  rw [nevilleWeightRight_def, sub_self, zero_div]

/-- At the right endpoint `x (j + l + 1)`, `PaperLib.Lagrange.nevilleWeightRight` equals `1` when
`x j ≠ x (j + l + 1)`. -/
theorem nevilleWeightRight_right {x : ℕ → F} {j l : ℕ} (hx : x j ≠ x (j + l + 1)) :
    nevilleWeightRight x j l (x (j + l + 1)) = 1 :=
  div_self (sub_ne_zero.mpr hx)

/-- Index-shift invariance of `PaperLib.Lagrange.nevilleWeightLeft`. -/
theorem nevilleWeightLeft_shift (x : ℕ → F) (s j l : ℕ) (t : F) :
    nevilleWeightLeft (fun m ↦ x (s + m)) j l t = nevilleWeightLeft x (s + j) l t := by
  simp only [nevilleWeightLeft_def]
  have hidx : s + (j + l + 1) = s + j + l + 1 := by omega
  rw [hidx]

/-- Index-shift invariance of `PaperLib.Lagrange.nevilleWeightRight`. -/
theorem nevilleWeightRight_shift (x : ℕ → F) (s j l : ℕ) (t : F) :
    nevilleWeightRight (fun m ↦ x (s + m)) j l t = nevilleWeightRight x (s + j) l t := by
  simp only [nevilleWeightRight_def]
  have hidx : s + (j + l + 1) = s + j + l + 1 := by omega
  rw [hidx]

/-- **Polynomial Aitken–Neville recursion**: for pairwise distinct nodes on
`Set.Icc j (j + l + 1)`, the `(l + 2)`-node interpolant `stencilInterp x f j (l + 1)` is a linear
polynomial combination of the two overlapping `(l + 1)`-node interpolants `stencilInterp x f j l`
and `stencilInterp x f (j + 1) l`. -/
theorem stencilInterp_succ {x : ℕ → F} (f : F → F) {j l : ℕ}
    (hx : Set.InjOn x (Set.Icc j (j + l + 1))) :
    stencilInterp x f j (l + 1) =
      Polynomial.C (x j - x (j + l + 1))⁻¹ *
        ((Polynomial.X - Polynomial.C (x (j + l + 1))) * stencilInterp x f j l +
          (Polynomial.C (x j) - Polynomial.X) * stencilInterp x f (j + 1) l) := by
  set q : Polynomial F :=
    Polynomial.C (x j - x (j + l + 1))⁻¹ *
      ((Polynomial.X - Polynomial.C (x (j + l + 1))) * stencilInterp x f j l +
        (Polynomial.C (x j) - Polynomial.X) * stencilInterp x f (j + 1) l)
  have hx' : Set.InjOn x (Set.Icc j (j + (l + 1))) := by
    simpa [Nat.add_assoc] using hx
  have hx_left : Set.InjOn x (Set.Icc j (j + l)) :=
    hx.mono (Set.Icc_subset_Icc le_rfl (by omega))
  have hx_right : Set.InjOn x (Set.Icc (j + 1) (j + 1 + l)) :=
    hx.mono (Set.Icc_subset_Icc (by omega) (by omega))
  have hne : x j ≠ x (j + l + 1) := fun hEq ↦ by
    have hj_eq := hx ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ hEq
    omega
  have hsub : x j - x (j + l + 1) ≠ 0 := sub_ne_zero.mpr hne
  have hlin₁ : (Polynomial.X - Polynomial.C (x (j + l + 1))).natDegree ≤ 1 := by
    rw [Polynomial.natDegree_X_sub_C]
  have hlin₂ : (Polynomial.C (x j) - Polynomial.X).natDegree ≤ 1 := by
    rw [show Polynomial.C (x j) - Polynomial.X = -(Polynomial.X - Polynomial.C (x j)) by ring,
      Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  have hq_natDeg : q.natDegree ≤ l + 1 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le).trans
        (by linarith [natDegree_stencilInterp_le x f j l])
    · exact (Polynomial.natDegree_mul_le).trans
        (by linarith [natDegree_stencilInterp_le x f (j + 1) l])
  have hq_deg : q.degree < (Finset.univ : Finset (Fin (l + 2))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq_natDeg))
  symm
  refine _root_.Lagrange.eq_interpolate_of_eval_eq _ (injOn_fin_of_injOn_Icc hx') hq_deg
    fun m _ ↦ ?_
  have hm_lt : m.val < l + 2 := m.isLt
  have hterm₁ :
      (x (j + m) - x (j + l + 1)) * (stencilInterp x f j l).eval (x (j + m)) =
        (x (j + m) - x (j + l + 1)) * f (x (j + m)) := by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm_lt) with hm_end | hm_le
    · rw [hm_end, ← Nat.add_assoc, sub_self, zero_mul, zero_mul]
    · rw [eval_stencilInterp_node f hx_left (Nat.lt_succ_iff.mp hm_le)]
  have hterm₂ :
      (x j - x (j + m)) * (stencilInterp x f (j + 1) l).eval (x (j + m)) =
        (x j - x (j + m)) * f (x (j + m)) := by
    rcases Nat.eq_zero_or_pos m.val with hm_zero | hm_pos
    · rw [hm_zero, Nat.add_zero, sub_self, zero_mul, zero_mul]
    · have hshift : j + m.val = j + 1 + (m.val - 1) := by omega
      rw [hshift, eval_stencilInterp_node f hx_right (by omega)]
  simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, hterm₁, hterm₂]
  rw [show (x (j + m) - x (j + l + 1)) * f (x (j + m)) + (x j - x (j + m)) * f (x (j + m)) =
      (x j - x (j + l + 1)) * f (x (j + m)) by ring,
    inv_mul_cancel_left₀ hsub]

/-- Polynomial Aitken–Neville recursion for globally injective nodes `x`. -/
theorem stencilInterp_succ_of_injective {x : ℕ → F} (f : F → F) {j l : ℕ}
    (hx : Function.Injective x) :
    stencilInterp x f j (l + 1) =
      Polynomial.C (x j - x (j + l + 1))⁻¹ *
        ((Polynomial.X - Polynomial.C (x (j + l + 1))) * stencilInterp x f j l +
          (Polynomial.C (x j) - Polynomial.X) * stencilInterp x f (j + 1) l) :=
  stencilInterp_succ f hx.injOn

/-- **Pointwise Aitken–Neville recursion**: for pairwise distinct nodes on
`Set.Icc j (j + l + 1)`, evaluating `stencilInterp x f j (l + 1)` at `t` combines the two
degree-`l` sub-stencil evaluations with `PaperLib.Lagrange.nevilleWeightLeft` and
`PaperLib.Lagrange.nevilleWeightRight`. -/
theorem eval_stencilInterp_succ {x : ℕ → F} (f : F → F) {j l : ℕ}
    (hx : Set.InjOn x (Set.Icc j (j + l + 1))) (t : F) :
    (stencilInterp x f j (l + 1)).eval t =
      nevilleWeightLeft x j l t * (stencilInterp x f j l).eval t +
        nevilleWeightRight x j l t * (stencilInterp x f (j + 1) l).eval t := by
  rw [stencilInterp_succ f hx]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, nevilleWeightLeft_def, nevilleWeightRight_def, div_eq_mul_inv]
  ring

/-- Pointwise Aitken–Neville recursion for globally injective nodes `x`. -/
theorem eval_stencilInterp_succ_of_injective {x : ℕ → F} (f : F → F) {j l : ℕ}
    (hx : Function.Injective x) (t : F) :
    (stencilInterp x f j (l + 1)).eval t =
      nevilleWeightLeft x j l t * (stencilInterp x f j l).eval t +
        nevilleWeightRight x j l t * (stencilInterp x f (j + 1) l).eval t :=
  eval_stencilInterp_succ f hx.injOn t

/-- Iterated linear Aitken–Neville recursion starting from base values `base : ℕ → F` at stencil
degree `r`: `nevilleUp x t base r s j` performs `s` Aitken–Neville steps up to degree `r + s` at
starting index `j`. -/
noncomputable def nevilleUp (x : ℕ → F) (t : F) (base : ℕ → F) (r : ℕ) : ℕ → ℕ → F
  | 0, j => base j
  | s + 1, j =>
      nevilleWeightLeft x j (r + s) t * nevilleUp x t base r s j +
        nevilleWeightRight x j (r + s) t * nevilleUp x t base r s (j + 1)

@[simp, grind =]
theorem nevilleUp_zero (x : ℕ → F) (t : F) (base : ℕ → F) (r j : ℕ) :
    nevilleUp x t base r 0 j = base j := by
  rfl

@[simp, grind =]
theorem nevilleUp_succ (x : ℕ → F) (t : F) (base : ℕ → F) (r s j : ℕ) :
    nevilleUp x t base r (s + 1) j =
      nevilleWeightLeft x j (r + s) t * nevilleUp x t base r s j +
        nevilleWeightRight x j (r + s) t * nevilleUp x t base r s (j + 1) := by
  rfl

/-- `PaperLib.Lagrange.nevilleUp x t base r s j` depends on `base` only on `Set.Icc j (j + s)`. -/
theorem nevilleUp_congr_base (x : ℕ → F) (t : F) {base₁ base₂ : ℕ → F} (r s j : ℕ)
    (hbase : ∀ m ∈ Set.Icc j (j + s), base₁ m = base₂ m) :
    nevilleUp x t base₁ r s j = nevilleUp x t base₂ r s j := by
  induction s generalizing j with
  | zero => exact hbase j ⟨le_rfl, by omega⟩
  | succ s ih =>
      rw [nevilleUp_succ, nevilleUp_succ,
        ih j fun m hm ↦ hbase m ⟨hm.1, hm.2.trans (by omega)⟩,
        ih (j + 1) fun m hm ↦ hbase m ⟨(by omega : j ≤ j + 1).trans hm.1, hm.2.trans (by omega)⟩]

/-- Additivity of `PaperLib.Lagrange.nevilleUp` in the initial table `base`. -/
theorem nevilleUp_add (x : ℕ → F) (t : F) (base₁ base₂ : ℕ → F) (r s j : ℕ) :
    nevilleUp x t (fun m ↦ base₁ m + base₂ m) r s j =
      nevilleUp x t base₁ r s j + nevilleUp x t base₂ r s j := by
  induction s generalizing j with
  | zero => rfl
  | succ s ih =>
      rw [nevilleUp_succ, nevilleUp_succ, nevilleUp_succ, ih j, ih (j + 1)]
      ring

/-- Scalar linearity of `PaperLib.Lagrange.nevilleUp` in the initial table `base`. -/
theorem nevilleUp_smul (x : ℕ → F) (t : F) (c : F) (base : ℕ → F) (r s j : ℕ) :
    nevilleUp x t (fun m ↦ c • base m) r s j = c • nevilleUp x t base r s j := by
  induction s generalizing j with
  | zero => rfl
  | succ s ih =>
      rw [nevilleUp_succ, nevilleUp_succ, ih j, ih (j + 1)]
      simp only [smul_eq_mul]
      ring

/-- Index-shift invariance of `PaperLib.Lagrange.nevilleUp`. -/
theorem nevilleUp_shift (x : ℕ → F) (t : F) (base : ℕ → F) (k r s j : ℕ) :
    nevilleUp (fun m ↦ x (k + m)) t (fun m ↦ base (k + m)) r s j =
      nevilleUp x t base r s (k + j) := by
  induction s generalizing j with
  | zero => rfl
  | succ s ih =>
      rw [nevilleUp_succ, nevilleUp_succ, nevilleWeightLeft_shift, nevilleWeightRight_shift,
        ih j, ih (j + 1), Nat.add_assoc]

/-- **Multi-step Aitken–Neville evaluation identity**: starting from degree-`r` sub-stencil point
values `m ↦ (stencilInterp x f m r).eval t`, `s` steps of `PaperLib.Lagrange.nevilleUp` at
index `j` recover `(stencilInterp x f j (r + s)).eval t` whenever `x` is injective on
`Set.Icc j (j + r + s)`. -/
theorem nevilleUp_stencilInterp_eq {x : ℕ → F} (f : F → F) (t : F) {r s j : ℕ}
    (hx : Set.InjOn x (Set.Icc j (j + r + s))) :
    nevilleUp x t (fun m ↦ (stencilInterp x f m r).eval t) r s j =
      (stencilInterp x f j (r + s)).eval t := by
  induction s generalizing j with
  | zero => simp
  | succ s ih =>
      have hx_left : Set.InjOn x (Set.Icc j (j + r + s)) :=
        hx.mono (Set.Icc_subset_Icc le_rfl (by omega))
      have hx_right : Set.InjOn x (Set.Icc (j + 1) (j + 1 + r + s)) :=
        hx.mono (Set.Icc_subset_Icc (by omega) (by omega))
      have hx_step : Set.InjOn x (Set.Icc j (j + (r + s) + 1)) :=
        hx.mono (Set.Icc_subset_Icc le_rfl (by omega))
      rw [nevilleUp_succ, ih hx_left, ih hx_right, ← eval_stencilInterp_succ f hx_step t,
        Nat.add_assoc]

/-- Multi-step Aitken–Neville evaluation identity for globally injective nodes `x`. -/
theorem nevilleUp_stencilInterp_eq_of_injective {x : ℕ → F} (f : F → F) (t : F) (r s j : ℕ)
    (hx : Function.Injective x) :
    nevilleUp x t (fun m ↦ (stencilInterp x f m r).eval t) r s j =
      (stencilInterp x f j (r + s)).eval t :=
  nevilleUp_stencilInterp_eq f t hx.injOn

/-- Classical degree-`0` Aitken–Neville recursion starting directly from nodal values
`m ↦ f (x m)`. -/
theorem nevilleUp_zero_degree_eq {x : ℕ → F} (f : F → F) (t : F) {s j : ℕ}
    (hx : Set.InjOn x (Set.Icc j (j + s))) :
    nevilleUp x t (fun m ↦ f (x m)) 0 s j = (stencilInterp x f j s).eval t := by
  have hx' : Set.InjOn x (Set.Icc j (j + 0 + s)) := by simpa using hx
  simpa using nevilleUp_stencilInterp_eq f t (r := 0) hx'

/-- Centered `2r`-node Aitken–Neville recursion: for `1 ≤ r`, `r - 1` steps of
`PaperLib.Lagrange.nevilleUp` from the `r` degree-`r` sub-stencil values recover
`(stencilInterp x f 0 (2 * r - 1)).eval t`. -/
theorem nevilleUp_two_mul_sub_one_eq {x : ℕ → F} (f : F → F) (t : F) {r : ℕ} (hr : 1 ≤ r)
    (hx : Set.InjOn x (Set.Icc 0 (2 * r - 1))) :
    nevilleUp x t (fun m ↦ (stencilInterp x f m r).eval t) r (r - 1) 0 =
      (stencilInterp x f 0 (2 * r - 1)).eval t := by
  have hlen : r + (r - 1) = 2 * r - 1 := by omega
  have hx' : Set.InjOn x (Set.Icc 0 (0 + r + (r - 1))) := by simpa [hlen] using hx
  rw [nevilleUp_stencilInterp_eq f t hx', hlen]

end NevilleField

/-! ### Real order bounds for Aitken–Neville step weights -/

section NevilleReal

/-- On `ℝ`, `PaperLib.Lagrange.nevilleWeightLeft x j l t` is strictly positive whenever `t` lies
strictly between `x j` and `x (j + l + 1)`. -/
theorem nevilleWeightLeft_pos {x : ℕ → ℝ} {j l : ℕ} {t : ℝ}
    (hleft : x j < t) (hright : t < x (j + l + 1)) :
    0 < nevilleWeightLeft x j l t := by
  rw [nevilleWeightLeft_def]
  exact div_pos_of_neg_of_neg (by linarith) (by linarith)

/-- On `ℝ`, `PaperLib.Lagrange.nevilleWeightRight x j l t` is strictly positive whenever `t` lies
strictly between `x j` and `x (j + l + 1)`. -/
theorem nevilleWeightRight_pos {x : ℕ → ℝ} {j l : ℕ} {t : ℝ}
    (hleft : x j < t) (hright : t < x (j + l + 1)) :
    0 < nevilleWeightRight x j l t := by
  rw [nevilleWeightRight_def]
  exact div_pos_of_neg_of_neg (by linarith) (by linarith)

/-- On `ℝ`, `PaperLib.Lagrange.nevilleWeightLeft x j l t` lies strictly in `(0, 1)` whenever
`x j < t < x (j + l + 1)`. -/
theorem nevilleWeightLeft_mem_Ioo {x : ℕ → ℝ} {j l : ℕ} {t : ℝ}
    (hleft : x j < t) (hright : t < x (j + l + 1)) :
    nevilleWeightLeft x j l t ∈ Set.Ioo 0 1 := by
  have hsum := nevilleWeightLeft_add_nevilleWeightRight (hleft.trans hright).ne t
  have hpos_l := nevilleWeightLeft_pos hleft hright
  have hpos_r := nevilleWeightRight_pos hleft hright
  exact ⟨hpos_l, by linarith⟩

/-- On `ℝ`, `PaperLib.Lagrange.nevilleWeightRight x j l t` lies strictly in `(0, 1)` whenever
`x j < t < x (j + l + 1)`. -/
theorem nevilleWeightRight_mem_Ioo {x : ℕ → ℝ} {j l : ℕ} {t : ℝ}
    (hleft : x j < t) (hright : t < x (j + l + 1)) :
    nevilleWeightRight x j l t ∈ Set.Ioo 0 1 := by
  have hsum := nevilleWeightLeft_add_nevilleWeightRight (hleft.trans hright).ne t
  have hpos_l := nevilleWeightLeft_pos hleft hright
  have hpos_r := nevilleWeightRight_pos hleft hright
  exact ⟨hpos_r, by linarith⟩

end NevilleReal

/-! ### Uniform-grid midpoint specialization and centered binomial weights -/

section UniformMidpoint

/-- Midpoint identity on a uniform grid `m ↦ a + m * h` for `1 ≤ r`: the average of nodes `r - 1`
and `r` equals `a + (r - 1 / 2) * h`. -/
theorem uniform_midpoint_eq (a h : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    ((a + ((r - 1 : ℕ) : ℝ) * h) + (a + (r : ℝ) * h)) / 2 = a + ((r : ℝ) - 1 / 2) * h := by
  rw [Nat.cast_sub hr]
  ring

/-- Closed-form left Aitken–Neville weight at the central midpoint `a + (r - 1 / 2) * h` on any
uniform grid `m ↦ a + m * h` with `h ≠ 0`. -/
theorem nevilleWeightLeft_uniform_midpoint {a h : ℝ} (hh : h ≠ 0) (r k l : ℕ) :
    nevilleWeightLeft (fun m ↦ a + (m : ℝ) * h) k l (a + ((r : ℝ) - 1 / 2) * h) =
      (2 * ((l : ℝ) - (r : ℝ) + (k : ℝ) + 1) + 1) / (2 * ((l : ℝ) + 1)) := by
  rw [nevilleWeightLeft_def]
  have hnum : a + ((r : ℝ) - 1 / 2) * h - (a + ((k + l + 1 : ℕ) : ℝ) * h) =
      (2 * ((l : ℝ) - (r : ℝ) + (k : ℝ) + 1) + 1) * (-h / 2) := by push_cast; ring
  have hden : a + (k : ℝ) * h - (a + ((k + l + 1 : ℕ) : ℝ) * h) =
      (2 * ((l : ℝ) + 1)) * (-h / 2) := by push_cast; ring
  have hnh : -h / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hh) two_ne_zero
  rw [hnum, hden, mul_div_mul_right _ _ hnh]

/-- Closed-form right Aitken–Neville weight at the central midpoint `a + (r - 1 / 2) * h` on any
uniform grid `m ↦ a + m * h` with `h ≠ 0`. -/
theorem nevilleWeightRight_uniform_midpoint {a h : ℝ} (hh : h ≠ 0) (r k l : ℕ) :
    nevilleWeightRight (fun m ↦ a + (m : ℝ) * h) k l (a + ((r : ℝ) - 1 / 2) * h) =
      (2 * ((r : ℝ) - (k : ℝ)) - 1) / (2 * ((l : ℝ) + 1)) := by
  rw [nevilleWeightRight_def]
  have hnum : a + (k : ℝ) * h - (a + ((r : ℝ) - 1 / 2) * h) =
      (2 * ((r : ℝ) - (k : ℝ)) - 1) * (-h / 2) := by ring
  have hden : a + (k : ℝ) * h - (a + ((k + l + 1 : ℕ) : ℝ) * h) =
      (2 * ((l : ℝ) + 1)) * (-h / 2) := by push_cast; ring
  have hnh : -h / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hh) two_ne_zero
  rw [hnum, hden, mul_div_mul_right _ _ hnh]

/-- Centered optimal linear weight `((2 * r).choose (2 * k + 1) : ℝ) / 2 ^ (2 * r - 1)` of the
`k`-th degree-`r` sub-stencil (`0 ≤ k < r`) at the central midpoint of a uniform `2r`-node
stencil. -/
noncomputable def wenoMidpointOptWeight (r k : ℕ) : ℝ :=
  ((2 * r).choose (2 * k + 1) : ℝ) / (2 : ℝ) ^ (2 * r - 1)

theorem wenoMidpointOptWeight_def (r k : ℕ) :
    wenoMidpointOptWeight r k = ((2 * r).choose (2 * k + 1) : ℝ) / (2 : ℝ) ^ (2 * r - 1) := by
  rfl

@[simp, grind =]
theorem wenoMidpointOptWeight_eq_zero_of_le {r k : ℕ} (hk : r ≤ k) :
    wenoMidpointOptWeight r k = 0 := by
  rw [wenoMidpointOptWeight_def, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]

/-- Nonnegativity of `PaperLib.Lagrange.wenoMidpointOptWeight` for all `r k : ℕ`. -/
theorem wenoMidpointOptWeight_nonneg (r k : ℕ) :
    0 ≤ wenoMidpointOptWeight r k := by
  rw [wenoMidpointOptWeight_def]
  positivity

/-- Strict positivity of `PaperLib.Lagrange.wenoMidpointOptWeight r k` for every active
sub-stencil `k < r`. -/
theorem wenoMidpointOptWeight_pos {r k : ℕ} (hk : k < r) :
    0 < wenoMidpointOptWeight r k := by
  rw [wenoMidpointOptWeight_def]
  have hchoose : 0 < (2 * r).choose (2 * k + 1) := Nat.choose_pos (by omega)
  exact div_pos (Nat.cast_pos.mpr hchoose) (by positivity)

/-- Reflection symmetry of the centered midpoint optimal weights:
`wenoMidpointOptWeight r (r - 1 - k) = wenoMidpointOptWeight r k` for `k < r`. -/
theorem wenoMidpointOptWeight_symm {r k : ℕ} (hk : k < r) :
    wenoMidpointOptWeight r (r - 1 - k) = wenoMidpointOptWeight r k := by
  rw [wenoMidpointOptWeight_def, wenoMidpointOptWeight_def,
    show 2 * (r - 1 - k) + 1 = 2 * r - (2 * k + 1) by omega,
    Nat.choose_symm (by omega)]

private lemma sum_range_two_mul_eq {α : Type*} [AddCommMonoid α] (g : ℕ → α) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), g j = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private lemma sum_choose_odd_eq_two_pow {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Finset.range r, (2 * r).choose (2 * k + 1) = 2 ^ (2 * r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  calc ∑ k ∈ Finset.range (m + 1), (2 * (m + 1)).choose (2 * k + 1)
      = ∑ k ∈ Finset.range (m + 1),
          ((2 * m + 1).choose (2 * k) + (2 * m + 1).choose (2 * k + 1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ]
    _ = ∑ j ∈ Finset.range (2 * (m + 1)), (2 * m + 1).choose j :=
        (sum_range_two_mul_eq (fun j ↦ (2 * m + 1).choose j) (m + 1)).symm
    _ = 2 ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.sum_range_choose]
    _ = 2 ^ (2 * (m + 1) - 1) := rfl

/-- Partition of unity for the centered midpoint optimal weights: for `1 ≤ r`,
`∑ k ∈ Finset.range r, wenoMidpointOptWeight r k = 1`. -/
theorem sum_wenoMidpointOptWeight_eq_one {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Finset.range r, wenoMidpointOptWeight r k = 1 := by
  simp_rw [wenoMidpointOptWeight_def, div_eq_mul_inv, ← Finset.sum_mul]
  have hsum : (∑ k ∈ Finset.range r, ((2 * r).choose (2 * k + 1) : ℝ)) =
      (2 : ℝ) ^ (2 * r - 1) := by
    exact_mod_cast sum_choose_odd_eq_two_pow hr
  rw [hsum, mul_inv_cancel₀ (by positivity)]

/-! #### Factorial and Vandermonde helpers for the midpoint linear combination -/

private lemma oddProd_mul_two_pow_mul_factorial (n : ℕ) :
    (∏ s ∈ Finset.range n, (2 * s + 1)) * 2 ^ n * n.factorial = (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ,
        show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      calc (∏ s ∈ Finset.range n, (2 * s + 1)) * (2 * n + 1) * (2 ^ n * 2) *
              ((n + 1) * n.factorial)
          = ((∏ s ∈ Finset.range n, (2 * s + 1)) * 2 ^ n * n.factorial) *
              ((2 * n + 1 + 1) * (2 * n + 1)) := by ring
        _ = (2 * n + 1 + 1) * ((2 * n + 1) * (2 * n).factorial) := by rw [ih]; ring

private lemma oddProd_succ_mul_two_pow_mul_factorial (n : ℕ) :
    (∏ s ∈ Finset.range (n + 1), (2 * s + 1)) * 2 ^ n * n.factorial =
      (2 * n + 1).factorial := by
  calc (∏ s ∈ Finset.range (n + 1), (2 * s + 1)) * 2 ^ n * n.factorial
      = ((∏ s ∈ Finset.range n, (2 * s + 1)) * 2 ^ n * n.factorial) * (2 * n + 1) := by
          rw [Finset.prod_range_succ]; ring
    _ = (2 * n + 1).factorial := by
          rw [oddProd_mul_two_pow_mul_factorial, Nat.factorial_succ, mul_comm]

private lemma prod_range_half_odd (n : ℕ) :
    (∏ s ∈ Finset.range (n + 1), (((2 * s + 1 : ℕ) : ℝ) / 2)) =
      ((2 * n + 1).factorial : ℝ) / ((2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ)) := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have hid : (∏ s ∈ Finset.range (n + 1), ((2 * s + 1 : ℕ) : ℝ)) *
      (2 : ℝ) ^ n * (n.factorial : ℝ) = ((2 * n + 1).factorial : ℝ) := by
    exact_mod_cast oddProd_succ_mul_two_pow_mul_factorial n
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow1 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have hpow2 : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := by positivity
  rw [div_eq_div_iff hpow1 (mul_ne_zero hpow2 hfac), ← hid,
    show 2 * n + 1 = n + (n + 1) by omega, pow_add]
  ring

private lemma prod_fin_midpoint_sub (j N r : ℕ) (hj : j < r) (hrN : r ≤ j + N) :
    (∏ q : Fin (N + 1), (((r : ℝ) - 1 / 2) - ((j + q : ℕ) : ℝ))) =
      (-1 : ℝ) ^ (j + N - r + 1) *
        (((2 * (r - 1 - j) + 1).factorial : ℝ) *
          ((2 * (j + N - r) + 1).factorial : ℝ)) /
        ((2 : ℝ) ^ (2 * N) * ((r - 1 - j).factorial : ℝ) *
          ((j + N - r).factorial : ℝ)) := by
  rw [Fin.prod_univ_eq_prod_range (fun m : ℕ ↦ ((r : ℝ) - 1 / 2) - ((j + m : ℕ) : ℝ)) (N + 1)]
  set n₁ : ℕ := r - 1 - j
  set n₂ : ℕ := j + N - r
  have hsplit : N + 1 = (n₁ + 1) + (n₂ + 1) := by omega
  rw [hsplit, Finset.prod_range_add]
  have hleft :
      (∏ x ∈ Finset.range (n₁ + 1), ((r : ℝ) - 1 / 2 - ((j + x : ℕ) : ℝ))) =
        ((2 * n₁ + 1).factorial : ℝ) / ((2 : ℝ) ^ (2 * n₁ + 1) * (n₁.factorial : ℝ)) := by
    rw [← Finset.prod_range_reflect]
    have hcongr : ∀ s ∈ Finset.range (n₁ + 1),
        (r : ℝ) - 1 / 2 - ((j + (n₁ + 1 - 1 - s) : ℕ) : ℝ) =
          ((2 * s + 1 : ℕ) : ℝ) / 2 := by
      intro s hs
      have hs_le : s ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hidx : j + (n₁ + 1 - 1 - s) = r - 1 - s := by omega
      rw [hidx, Nat.cast_sub (by omega : s ≤ r - 1), Nat.cast_sub (by omega : 1 ≤ r)]
      push_cast
      ring
    rw [Finset.prod_congr rfl hcongr, prod_range_half_odd]
  have hright :
      (∏ x ∈ Finset.range (n₂ + 1), ((r : ℝ) - 1 / 2 - ((j + (n₁ + 1 + x) : ℕ) : ℝ))) =
        (-1 : ℝ) ^ (n₂ + 1) *
          (((2 * n₂ + 1).factorial : ℝ) / ((2 : ℝ) ^ (2 * n₂ + 1) * (n₂.factorial : ℝ))) := by
    have hcongr : ∀ s ∈ Finset.range (n₂ + 1),
        (r : ℝ) - 1 / 2 - ((j + (n₁ + 1 + s) : ℕ) : ℝ) =
          (-1 : ℝ) * (((2 * s + 1 : ℕ) : ℝ) / 2) := by
      intro s _
      have hidx : j + (n₁ + 1 + s) = r + s := by omega
      rw [hidx]
      push_cast
      ring
    rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, prod_range_half_odd]
  rw [hleft, hright]
  have hexp : (2 * n₁ + 1) + (2 * n₂ + 1) = 2 * N := by omega
  have hpow_eq : (2 : ℝ) ^ (2 * n₁ + 1) * (2 : ℝ) ^ (2 * n₂ + 1) = (2 : ℝ) ^ (2 * N) := by
    rw [← pow_add, hexp]
  calc (((2 * n₁ + 1).factorial : ℝ) / ((2 : ℝ) ^ (2 * n₁ + 1) * (n₁.factorial : ℝ))) *
          ((-1 : ℝ) ^ (n₂ + 1) *
            (((2 * n₂ + 1).factorial : ℝ) / ((2 : ℝ) ^ (2 * n₂ + 1) * (n₂.factorial : ℝ))))
      = (-1 : ℝ) ^ (n₂ + 1) *
          (((2 * n₁ + 1).factorial : ℝ) * ((2 * n₂ + 1).factorial : ℝ)) /
          (((2 : ℝ) ^ (2 * n₁ + 1) * (2 : ℝ) ^ (2 * n₂ + 1)) *
            (n₁.factorial : ℝ) * (n₂.factorial : ℝ)) := by ring
    _ = (-1 : ℝ) ^ (n₂ + 1) *
          (((2 * n₁ + 1).factorial : ℝ) * ((2 * n₂ + 1).factorial : ℝ)) /
          ((2 : ℝ) ^ (2 * N) * (n₁.factorial : ℝ) * (n₂.factorial : ℝ)) := by rw [hpow_eq]

private lemma prod_range_sub_eq_factorial (m : ℕ) :
    (∏ q ∈ Finset.range m, ((m : ℝ) - (q : ℝ))) = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hshift :
          (∏ q ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℝ) - (q : ℝ))) =
            ((m + 1 : ℕ) : ℝ) * ∏ q ∈ Finset.range m, ((m : ℝ) - (q : ℝ)) := by
        rw [Finset.prod_range_succ' (fun q : ℕ ↦ ((m + 1 : ℕ) : ℝ) - (q : ℝ)) m]
        have hprod :
            (∏ q ∈ Finset.range m, (((m + 1 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ))) =
              ∏ q ∈ Finset.range m, ((m : ℝ) - (q : ℝ)) :=
          Finset.prod_congr rfl fun q _ ↦ by push_cast; ring
        rw [hprod]
        push_cast
        ring
      rw [hshift, ih, Nat.factorial_succ]
      push_cast
      ring

private lemma prod_erase_range_sub (N a : ℕ) (ha : a ≤ N) :
    (∏ q ∈ (Finset.range (N + 1)).erase a, ((a : ℝ) - (q : ℝ))) =
      (-1 : ℝ) ^ (N - a) * (a.factorial : ℝ) * ((N - a).factorial : ℝ) := by
  induction N with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0
      simp
  | succ N ih =>
      rcases eq_or_lt_of_le ha with rfl | ha_lt
      · have herase : (Finset.range (N + 2)).erase (N + 1) = Finset.range (N + 1) := by
          ext q
          simp only [Finset.mem_erase, Finset.mem_range]
          omega
        rw [herase, prod_range_sub_eq_factorial, Nat.sub_self]
        simp
      · have ha_le : a ≤ N := Nat.lt_succ_iff.mp ha_lt
        have herase :
            (Finset.range (N + 2)).erase a = insert (N + 1) ((Finset.range (N + 1)).erase a) := by
          ext q
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_range]
          omega
        have hnotMem : N + 1 ∉ (Finset.range (N + 1)).erase a := by
          simp [Finset.mem_erase, Finset.mem_range]
        have hsub_succ : N + 1 - a = N - a + 1 := by omega
        rw [herase, Finset.prod_insert hnotMem, ih ha_le, hsub_succ, pow_succ,
          Nat.factorial_succ]
        have hdiff : (a : ℝ) - ((N + 1 : ℕ) : ℝ) = -(((N - a + 1 : ℕ) : ℝ)) := by
          rw [show (N - a + 1 : ℕ) = N + 1 - a by omega, Nat.cast_sub ha]
          ring
        rw [hdiff]
        push_cast
        ring

private lemma prod_erase_fin_sub (j N : ℕ) (q₀ : Fin (N + 1)) :
    (∏ q ∈ (Finset.univ : Finset (Fin (N + 1))).erase q₀,
        (((j + q₀ : ℕ) : ℝ) - ((j + q : ℕ) : ℝ))) =
      (-1 : ℝ) ^ (N - q₀.val) * (q₀.val.factorial : ℝ) * ((N - q₀.val).factorial : ℝ) := by
  have hmap :
      ((Finset.univ : Finset (Fin (N + 1))).erase q₀).map ⟨Fin.val, Fin.val_injective⟩ =
        (Finset.range (N + 1)).erase q₀.val := by
    ext m
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
      Function.Embedding.coeFn_mk, Finset.mem_range]
    constructor
    · rintro ⟨q, ⟨hne, -⟩, rfl⟩
      exact ⟨fun hEq ↦ hne (Fin.ext hEq), q.isLt⟩
    · rintro ⟨hne, hlt⟩
      exact ⟨⟨m, hlt⟩, ⟨fun hEq ↦ hne (congrArg Fin.val hEq), trivial⟩, rfl⟩
  rw [← prod_erase_range_sub N q₀.val (Nat.lt_succ_iff.mp q₀.isLt), ← hmap, Finset.prod_map]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  dsimp
  push_cast
  ring

private lemma midpoint_sub_nat_ne_zero (r m : ℕ) :
    (r : ℝ) - 1 / 2 - (m : ℝ) ≠ 0 := by
  intro hEq
  have h2 : (2 * r : ℤ) - 1 - 2 * (m : ℤ) = 0 := by
    have hcast : (((2 * r : ℤ) - 1 - 2 * (m : ℤ) : ℤ) : ℝ) = 0 := by
      push_cast
      linarith
    exact Int.cast_eq_zero.mp hcast
  omega

private lemma eval_basis_uniform_midpoint (j N r : ℕ) (hj : j < r) (hrN : r ≤ j + N)
    (q₀ : Fin (N + 1)) :
    (_root_.Lagrange.basis Finset.univ (fun q : Fin (N + 1) ↦ ((j + q : ℕ) : ℝ)) q₀).eval
        ((r : ℝ) - 1 / 2) =
      ((-1 : ℝ) ^ (j + N - r + 1) *
        (((2 * (r - 1 - j) + 1).factorial : ℝ) *
          ((2 * (j + N - r) + 1).factorial : ℝ))) /
        (((2 : ℝ) ^ (2 * N) * ((r - 1 - j).factorial : ℝ) * ((j + N - r).factorial : ℝ)) *
          (((r : ℝ) - 1 / 2 - ((j + q₀ : ℕ) : ℝ)) *
            ((-1 : ℝ) ^ (N - q₀.val) * (q₀.val.factorial : ℝ) *
              ((N - q₀.val).factorial : ℝ)))) := by
  rw [_root_.Lagrange.basis, Polynomial.eval_prod]
  have hdiv :
      (∏ q ∈ (Finset.univ : Finset (Fin (N + 1))).erase q₀,
          (_root_.Lagrange.basisDivisor ((j + q₀ : ℕ) : ℝ) ((j + q : ℕ) : ℝ)).eval
            ((r : ℝ) - 1 / 2)) =
        (∏ q ∈ (Finset.univ : Finset (Fin (N + 1))).erase q₀,
            (((r : ℝ) - 1 / 2) - ((j + q : ℕ) : ℝ))) /
          (∏ q ∈ (Finset.univ : Finset (Fin (N + 1))).erase q₀,
            (((j + q₀ : ℕ) : ℝ) - ((j + q : ℕ) : ℝ))) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    simp [_root_.Lagrange.basisDivisor, div_eq_inv_mul]
  have hmul_erase := Finset.mul_prod_erase (Finset.univ : Finset (Fin (N + 1)))
    (fun q : Fin (N + 1) ↦ ((r : ℝ) - 1 / 2) - ((j + q : ℕ) : ℝ)) (Finset.mem_univ q₀)
  have hne := midpoint_sub_nat_ne_zero r (j + q₀)
  have hnum :
      (∏ q ∈ (Finset.univ : Finset (Fin (N + 1))).erase q₀,
          (((r : ℝ) - 1 / 2) - ((j + q : ℕ) : ℝ))) =
        (∏ q : Fin (N + 1), (((r : ℝ) - 1 / 2) - ((j + q : ℕ) : ℝ))) /
          (((r : ℝ) - 1 / 2) - ((j + q₀ : ℕ) : ℝ)) := by
    rw [← hmul_erase, mul_div_cancel_left₀ _ hne]
  rw [hdiv, hnum, prod_fin_midpoint_sub j N r hj hrN, prod_erase_fin_sub j N q₀,
    div_div, div_div, mul_assoc]

private lemma wenoMidpointOptWeight_mul_eval_basis_eq {r k m : ℕ} (hr : 1 ≤ r) (hk : k < r)
    (hm : m < 2 * r) (hkm : k ≤ m) (hmk : m ≤ k + r) :
    wenoMidpointOptWeight r k *
        (_root_.Lagrange.basis Finset.univ (fun q : Fin (r + 1) ↦ ((k + q : ℕ) : ℝ))
          ⟨m - k, by omega⟩).eval ((r : ℝ) - 1 / 2) =
      (((m.choose k * (2 * r - 1 - m).choose (r - 1 - k) : ℕ) : ℝ) /
          (((2 * r - 1).choose (r - 1) : ℕ) : ℝ)) *
        (_root_.Lagrange.basis Finset.univ
          (fun q : Fin (2 * r - 1 + 1) ↦ ((0 + q : ℕ) : ℝ))
          ⟨m, by omega⟩).eval ((r : ℝ) - 1 / 2) := by
  rw [wenoMidpointOptWeight_def,
    eval_basis_uniform_midpoint k r r hk (by omega) ⟨m - k, by omega⟩,
    eval_basis_uniform_midpoint 0 (2 * r - 1) r (by omega) (by omega) ⟨m, by omega⟩]
  simp only [Nat.zero_add, show k + r - r = k by omega, show r - 1 - 0 = r - 1 by omega,
    show 2 * r - 1 - r = r - 1 by omega, show r - 1 + 1 = r by omega,
    show 2 * (r - 1) + 1 = 2 * r - 1 by omega, show k + (m - k) = m by omega,
    show r - (m - k) = k + r - m by omega]
  set b₁ : ℕ := r - 1 - k
  set b₂ : ℕ := k + r - m
  have hc_opt :
      ((2 * r).choose (2 * k + 1) : ℝ) *
        (((2 * b₁ + 1).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) =
        ((2 * r).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k + 1 ≤ 2 * r)
    rw [show 2 * r - (2 * k + 1) = 2 * b₁ + 1 by omega] at hnat
    have hcast : (((2 * r).choose (2 * k + 1) * (2 * k + 1).factorial *
        (2 * b₁ + 1).factorial : ℕ) : ℝ) = ((2 * r).factorial : ℝ) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    linarith
  have hc_m :
      (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have hc_rem :
      ((2 * r - 1 - m).choose b₁ : ℝ) * (b₁.factorial : ℝ) * (b₂.factorial : ℝ) =
        ((2 * r - 1 - m).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : b₁ ≤ 2 * r - 1 - m)
    rw [show 2 * r - 1 - m - b₁ = b₂ by omega] at hnat
    exact_mod_cast hnat
  have hc_glob :
      (((2 * r - 1).choose (r - 1) : ℕ) : ℝ) *
        (((r - 1).factorial : ℝ) * (r.factorial : ℝ)) = ((2 * r - 1).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : r - 1 ≤ 2 * r - 1)
    rw [show 2 * r - 1 - (r - 1) = r by omega] at hnat
    have hcast : (((2 * r - 1).choose (r - 1) * (r - 1).factorial * r.factorial : ℕ) : ℝ) =
        ((2 * r - 1).factorial : ℝ) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    linarith
  have hfac_r : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    conv_lhs => rw [show r = r - 1 + 1 by omega, Nat.factorial_succ]
    push_cast
    rw [show ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) by rw [Nat.cast_sub hr]; ring]
  have hfac_2r : ((2 * r).factorial : ℝ) = 2 * (r : ℝ) * ((2 * r - 1).factorial : ℝ) := by
    conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    rw [show ((2 * r - 1 : ℕ) : ℝ) + 1 = 2 * (r : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring]
  have hpow_combine :
      (2 : ℝ) ^ (2 * r - 1) * (2 : ℝ) ^ (2 * r) = 2 * (2 : ℝ) ^ (2 * (2 * r - 1)) := by
    rw [← pow_add, ← pow_succ', show 2 * r - 1 + 2 * r = 2 * (2 * r - 1) + 1 by omega]
  have hsign :
      (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (2 * r - 1 - m) = (-1 : ℝ) ^ r * (-1 : ℝ) ^ b₂ := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hτ_ne : (r : ℝ) - 1 / 2 - (m : ℝ) ≠ 0 := midpoint_sub_nat_ne_zero r m
  generalize (r : ℝ) - 1 / 2 - (m : ℝ) = δ at hτ_ne ⊢
  have hchoose_pos : (((2 * r - 1).choose (r - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hsign1_ne : (-1 : ℝ) ^ b₂ ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsign2_ne : (-1 : ℝ) ^ (2 * r - 1 - m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac_ne (n : ℕ) : (n.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow1_ne : (2 : ℝ) ^ (2 * r - 1) ≠ 0 := by positivity
  have hpow2_ne : (2 : ℝ) ^ (2 * r) ≠ 0 := by positivity
  have hpow3_ne : (2 : ℝ) ^ (2 * (2 * r - 1)) ≠ 0 := by positivity
  push_cast
  field_simp [hτ_ne, hchoose_pos, hsign1_ne, hsign2_ne, hpow1_ne, hpow2_ne, hpow3_ne,
    hfac_ne b₁, hfac_ne k, hfac_ne (m - k), hfac_ne b₂, hfac_ne (r - 1), hfac_ne m,
    hfac_ne (2 * r - 1 - m)]
  calc ((2 * r).choose (2 * k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1) *
          ((2 * b₁ + 1).factorial : ℝ) * ((2 * k + 1).factorial : ℝ) *
          ((2 * r - 1).choose (r - 1) : ℝ) * (2 : ℝ) ^ (2 * (2 * r - 1)) *
          ((r - 1).factorial : ℝ) ^ 2 * (-1 : ℝ) ^ (2 * r - 1 - m) *
          (m.factorial : ℝ) * ((2 * r - 1 - m).factorial : ℝ)
      = ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (2 * r - 1 - m)) *
          (((2 * r).choose (2 * k + 1) : ℝ) *
            (((2 * b₁ + 1).factorial : ℝ) * ((2 * k + 1).factorial : ℝ))) *
          ((2 * r - 1).choose (r - 1) : ℝ) * ((r - 1).factorial : ℝ) ^ 2 *
          (2 : ℝ) ^ (2 * (2 * r - 1)) * (m.factorial : ℝ) *
          ((2 * r - 1 - m).factorial : ℝ) := by ring
    _ = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ b₂) *
          ((((2 * r - 1).choose (r - 1) : ℕ) : ℝ) *
            (((r - 1).factorial : ℝ) * ((r : ℝ) * ((r - 1).factorial : ℝ)))) *
          ((2 * r - 1).factorial : ℝ) * (2 * (2 : ℝ) ^ (2 * (2 * r - 1))) *
          (m.factorial : ℝ) * ((2 * r - 1 - m).factorial : ℝ) := by
            rw [hsign, hc_opt, hfac_2r]; ring
    _ = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ b₂) *
          ((2 * r - 1).factorial : ℝ) ^ 2 *
          ((2 : ℝ) ^ (2 * r - 1) * (2 : ℝ) ^ (2 * r)) *
          ((m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ)) *
          (((2 * r - 1 - m).choose b₁ : ℝ) * (b₁.factorial : ℝ) * (b₂.factorial : ℝ)) := by
            rw [← hfac_r, hc_glob, hpow_combine, hc_m, hc_rem]; ring
    _ = (2 : ℝ) ^ (2 * r - 1) * (2 : ℝ) ^ (2 * r) * (b₁.factorial : ℝ) * (k.factorial : ℝ) *
          (-1 : ℝ) ^ b₂ * ((m - k).factorial : ℝ) * (b₂.factorial : ℝ) *
          (m.choose k : ℝ) * ((2 * r - 1 - m).choose b₁ : ℝ) * (-1 : ℝ) ^ r *
          ((2 * r - 1).factorial : ℝ) ^ 2 := by ring

private lemma sum_vandermonde_midpoint {r m : ℕ} (hr : 1 ≤ r) (hm : m < 2 * r) :
    ∑ k ∈ Finset.range r, m.choose k * (2 * r - 1 - m).choose (r - 1 - k) =
      (2 * r - 1).choose (r - 1) := by
  conv_rhs =>
    rw [show 2 * r - 1 = m + (2 * r - 1 - m) by omega, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show (r - 1).succ = r by omega]

private lemma sub_stencil_term_eq_sum_fin {r k : ℕ} (hr : 1 ≤ r) (hk : k < r) (g : ℝ → ℝ) :
    wenoMidpointOptWeight r k * (stencilInterp (fun m : ℕ ↦ (m : ℝ)) g k r).eval
        ((r : ℝ) - 1 / 2) =
      ∑ m : Fin (2 * r - 1 + 1),
        (((m.val.choose k * (2 * r - 1 - m.val).choose (r - 1 - k) : ℕ) : ℝ) /
          (((2 * r - 1).choose (r - 1) : ℕ) : ℝ)) *
          (g ((0 + m.val : ℕ) : ℝ) *
            (_root_.Lagrange.basis Finset.univ
              (fun q : Fin (2 * r - 1 + 1) ↦ ((0 + q : ℕ) : ℝ)) m).eval ((r : ℝ) - 1 / 2)) := by
  rw [eval_stencilInterp_eq_sum, Finset.mul_sum]
  let emb : Fin (r + 1) ↪ Fin (2 * r - 1 + 1) :=
    ⟨fun q ↦ ⟨k + q.val, by omega⟩, fun a b hab ↦ Fin.ext (by
      have hval := congrArg Fin.val hab
      dsimp at hval
      omega)⟩
  let term : Fin (2 * r - 1 + 1) → ℝ := fun m ↦
    (((m.val.choose k * (2 * r - 1 - m.val).choose (r - 1 - k) : ℕ) : ℝ) /
      (((2 * r - 1).choose (r - 1) : ℕ) : ℝ)) *
      (g ((0 + m.val : ℕ) : ℝ) *
        (_root_.Lagrange.basis Finset.univ
          (fun q : Fin (2 * r - 1 + 1) ↦ ((0 + q : ℕ) : ℝ)) m).eval ((r : ℝ) - 1 / 2))
  have hmatch :
      (∑ q : Fin (r + 1),
        wenoMidpointOptWeight r k *
          (g ((k + q.val : ℕ) : ℝ) *
            (_root_.Lagrange.basis Finset.univ
              (fun p : Fin (r + 1) ↦ ((k + p : ℕ) : ℝ)) q).eval ((r : ℝ) - 1 / 2))) =
        ∑ m ∈ Finset.univ.map emb, term m := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hm_lt : k + q.val < 2 * r := by omega
    have hbasis := wenoMidpointOptWeight_mul_eval_basis_eq hr hk hm_lt (by omega) (by omega)
    have hq_eq : (⟨k + q.val - k, by omega⟩ : Fin (r + 1)) = q := by
      ext
      simp
    rw [hq_eq] at hbasis
    have hemb : emb q = ⟨k + q.val, by omega⟩ := rfl
    rw [hemb]
    dsimp [term]
    rw [Nat.zero_add]
    calc wenoMidpointOptWeight r k *
            (g ((k + q.val : ℕ) : ℝ) *
              (_root_.Lagrange.basis Finset.univ
                (fun p : Fin (r + 1) ↦ ((k + p : ℕ) : ℝ)) q).eval ((r : ℝ) - 1 / 2))
        = g ((k + q.val : ℕ) : ℝ) *
            (wenoMidpointOptWeight r k *
              (_root_.Lagrange.basis Finset.univ
                (fun p : Fin (r + 1) ↦ ((k + p : ℕ) : ℝ)) q).eval ((r : ℝ) - 1 / 2)) := by ring
      _ = g ((k + q.val : ℕ) : ℝ) *
            ((((k + q.val).choose k * (2 * r - 1 - (k + q.val)).choose (r - 1 - k) : ℕ) : ℝ) /
              (((2 * r - 1).choose (r - 1) : ℕ) : ℝ) *
              (_root_.Lagrange.basis Finset.univ
                (fun p : Fin (2 * r - 1 + 1) ↦ ((0 + p : ℕ) : ℝ)) ⟨k + q.val, by omega⟩).eval
                ((r : ℝ) - 1 / 2)) := by rw [hbasis]
      _ = _ := by ring
  rw [hmatch]
  refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm_notMem ↦ ?_
  have hnot_range : ¬ (k ≤ m.val ∧ m.val ≤ k + r) := by
    rintro ⟨hkm, hmk⟩
    apply hm_notMem
    rw [Finset.mem_map]
    exact ⟨⟨m.val - k, by omega⟩, Finset.mem_univ _,
      Fin.ext (by change k + (m.val - k) = m.val; omega)⟩
  have hm_lt : m.val < 2 * r := by omega
  have hchoose_zero : m.val.choose k * (2 * r - 1 - m.val).choose (r - 1 - k) = 0 := by
    by_cases hkm : k ≤ m.val
    · have hgt : k + r < m.val := by omega
      rw [Nat.choose_eq_zero_of_lt (by omega : 2 * r - 1 - m.val < r - 1 - k), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega : m.val < k), zero_mul]
  dsimp [term]
  rw [hchoose_zero, Nat.cast_zero, zero_div, zero_mul]

/-- **Exact midpoint linear combination on a uniform grid**: for `1 ≤ r` and any uniform grid
`x m = a + m * h` (`h ≠ 0`), the midpoint evaluation of the global degree-`(2r - 1)` Lagrange
interpolant equals the convex combination of the `r` degree-`r` sub-stencil midpoint evaluations
weighted by `PaperLib.Lagrange.wenoMidpointOptWeight r k`. -/
theorem eval_stencilInterp_two_mul_sub_one_midpoint {r : ℕ} (hr : 1 ≤ r) (a : ℝ) {h : ℝ}
    (hh : h ≠ 0) (f : ℝ → ℝ) :
    (stencilInterp (fun m ↦ a + (m : ℝ) * h) f 0 (2 * r - 1)).eval
        (a + ((r : ℝ) - 1 / 2) * h) =
      ∑ k ∈ Finset.range r,
        wenoMidpointOptWeight r k *
          (stencilInterp (fun m ↦ a + (m : ℝ) * h) f k r).eval (a + ((r : ℝ) - 1 / 2) * h) := by
  let g : ℝ → ℝ := fun u ↦ f (a + u * h)
  rw [eval_stencilInterp_affine hh (fun m : ℕ ↦ (m : ℝ)) f 0 (2 * r - 1) ((r : ℝ) - 1 / 2)]
  have hrhs_aff :
      (∑ k ∈ Finset.range r,
        wenoMidpointOptWeight r k *
          (stencilInterp (fun m ↦ a + (m : ℝ) * h) f k r).eval (a + ((r : ℝ) - 1 / 2) * h)) =
        ∑ k ∈ Finset.range r,
          wenoMidpointOptWeight r k *
            (stencilInterp (fun m : ℕ ↦ (m : ℝ)) g k r).eval ((r : ℝ) - 1 / 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eval_stencilInterp_affine hh (fun m : ℕ ↦ (m : ℝ)) f k r ((r : ℝ) - 1 / 2)]
  rw [hrhs_aff]
  have hrhs_expand :
      (∑ k ∈ Finset.range r,
        wenoMidpointOptWeight r k *
          (stencilInterp (fun m : ℕ ↦ (m : ℝ)) g k r).eval ((r : ℝ) - 1 / 2)) =
        ∑ k ∈ Finset.range r,
          ∑ m : Fin (2 * r - 1 + 1),
            (((m.val.choose k * (2 * r - 1 - m.val).choose (r - 1 - k) : ℕ) : ℝ) /
              (((2 * r - 1).choose (r - 1) : ℕ) : ℝ)) *
              (g ((0 + m.val : ℕ) : ℝ) *
                (_root_.Lagrange.basis Finset.univ
                  (fun q : Fin (2 * r - 1 + 1) ↦ ((0 + q : ℕ) : ℝ)) m).eval
                  ((r : ℝ) - 1 / 2)) :=
    Finset.sum_congr rfl fun k hk ↦ sub_stencil_term_eq_sum_fin hr (Finset.mem_range.mp hk) g
  rw [hrhs_expand, Finset.sum_comm, eval_stencilInterp_eq_sum]
  symm
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have hm_lt : m.val < 2 * r := by omega
  have hvand :
      (∑ k ∈ Finset.range r,
        ((m.val.choose k * (2 * r - 1 - m.val).choose (r - 1 - k) : ℕ) : ℝ)) =
        (((2 * r - 1).choose (r - 1) : ℕ) : ℝ) := by
    exact_mod_cast sum_vandermonde_midpoint hr hm_lt
  have hchoose_ne : (((2 * r - 1).choose (r - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [hvand, mul_inv_cancel₀ hchoose_ne, one_mul]

/-! ### Six-node (`r = 3`) centered midpoint weights and quintic exactness benchmark -/

/-- Left outer optimal midpoint weight `3 / 16` for six-node (`r = 3`) centered reconstruction. -/
theorem wenoMidpointOptWeight_three_zero : wenoMidpointOptWeight 3 0 = 3 / 16 := by
  rw [wenoMidpointOptWeight_def]
  norm_num [Nat.choose]

/-- Central optimal midpoint weight `5 / 8` for six-node (`r = 3`) centered reconstruction. -/
theorem wenoMidpointOptWeight_three_one : wenoMidpointOptWeight 3 1 = 5 / 8 := by
  rw [wenoMidpointOptWeight_def]
  norm_num [Nat.choose]

/-- Right outer optimal midpoint weight `3 / 16` for six-node (`r = 3`) centered reconstruction. -/
theorem wenoMidpointOptWeight_three_two : wenoMidpointOptWeight 3 2 = 3 / 16 := by
  rw [wenoMidpointOptWeight_def]
  norm_num [Nat.choose]

/-- Six-node (`r = 3`) quintic midpoint benchmark: although each degree-`3` sub-stencil only
interpolates four nodes, their `(3 / 16, 5 / 8, 3 / 16)` convex combination at the central
midpoint `a + (5 / 2) * h` reproduces the quintic monomial `t ↦ t ^ 5` identically on every
non-degenerate uniform grid (`h ≠ 0`). -/
theorem eval_stencilInterp_quintic_midpoint_three (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    3 / 16 *
        (stencilInterp (fun m ↦ a + (m : ℝ) * h) (fun t ↦ t ^ 5) 0 3).eval
          (a + 5 / 2 * h) +
      5 / 8 *
        (stencilInterp (fun m ↦ a + (m : ℝ) * h) (fun t ↦ t ^ 5) 1 3).eval
          (a + 5 / 2 * h) +
      3 / 16 *
        (stencilInterp (fun m ↦ a + (m : ℝ) * h) (fun t ↦ t ^ 5) 2 3).eval
          (a + 5 / 2 * h) =
      (a + 5 / 2 * h) ^ 5 := by
  have hinj : Function.Injective (fun m : ℕ ↦ a + (m : ℝ) * h) := fun m₁ m₂ hm ↦ by
    have hmul : (m₁ : ℝ) * h = (m₂ : ℝ) * h := by linarith
    exact Nat.cast_injective (mul_right_cancel₀ hh hmul)
  have hmid : a + 5 / 2 * h = a + ((3 : ℕ) - 1 / 2 : ℝ) * h := by norm_num
  have hcomb := eval_stencilInterp_two_mul_sub_one_midpoint (r := 3) (by omega) a hh (fun t ↦ t ^ 5)
  have hpoly :
      stencilInterp (fun m ↦ a + (m : ℝ) * h) (fun t ↦ t ^ 5) 0 (2 * 3 - 1) =
        Polynomial.X ^ 5 := by
    have hfn : (fun t : ℝ ↦ t ^ 5) = fun t ↦ ((Polynomial.X : ℝ[X]) ^ 5).eval t :=
      funext fun t ↦ by simp
    rw [hfn]
    exact stencilInterp_eq_self_of_injective hinj (by simp)
  rw [hpoly, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, wenoMidpointOptWeight_three_zero,
    wenoMidpointOptWeight_three_one, wenoMidpointOptWeight_three_two] at hcomb
  rw [hmid, ← hcomb]

end UniformMidpoint

end PaperLib.Lagrange
