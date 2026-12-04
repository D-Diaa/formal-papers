module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Complete Homogeneous Symmetric Satake Polynomials and the Local $L^2$-Pole Criterion

At an unramified non-archimedean place $v$ of residue cardinality $q > 1$, the local Dirichlet
coefficients of a standard degree-$n$ automorphic $L$-function are the complete homogeneous
symmetric polynomials $h_k(\alpha_0, \ldots, \alpha_{n-1})$ in the Satake parameters
$\alpha : \mathrm{Fin}\,n \to \mathbb{C}$, with rational generating series
$\sum_{k=0}^\infty h_k(\alpha) z^k = \prod_{i=0}^{n-1} (1 - \alpha_i z)^{-1}$ inside the polydisc
$\max_i \|\alpha_i z\| < 1$. Following H. Jacquet and J. A. Shalika (1981, *On Euler products and
the classification of automorphic representations I*, Amer. J. Math. 103, Section 2) and
S. Gelbart and F. Shahidi (1988, *Analytic Properties of Automorphic L-Functions*, Chapter I), all
$n$ linear factors $1 - \alpha_i z$ lie in the denominator of the local Euler factor, preventing
any pole cancellation when multiple Satake parameters attain the maximal modulus. Consequently,
convergence of the diagonal local $L^2$ series $\sum_{k=0}^\infty \|h_k(\alpha)\|^2 / q^k$ is
equivalent to the strict bound $\|\alpha_i\| < \sqrt{q}$ for every $i$, and for Hermitian self-dual
Satake tuples forces the open unitary critical strip $q^{-1/2} < \|\alpha_i\| < q^{1/2}$.

## Main declarations

- `AutomorphicForm.satakeCompleteSym`, `AutomorphicForm.satakeCompleteSym_zero_deg`,
  `AutomorphicForm.satakeCompleteSym_zero_vars`, `AutomorphicForm.satakeCompleteSym_succ_vars`,
  `AutomorphicForm.satakeCompleteSym_succ_vars_eq_sum_range`,
  `AutomorphicForm.satakeCompleteSym_one_deg`, `AutomorphicForm.satakeCompleteSym_fin_one`,
  `AutomorphicForm.satakeCompleteSym_smul`, `AutomorphicForm.star_satakeCompleteSym`,
  `AutomorphicForm.satakeCompleteSym_comp_equiv`
- `AutomorphicForm.satakeEulerDenom`, `AutomorphicForm.satakeEulerFactor`,
  `AutomorphicForm.satakeEulerDenom_ne_zero_of_norm_lt_one`,
  `AutomorphicForm.hasSum_satakeCompleteSym_mul_pow`,
  `AutomorphicForm.summable_norm_satakeCompleteSym_mul_pow`,
  `AutomorphicForm.tsum_satakeCompleteSym_mul_pow`
- `AutomorphicForm.exists_norm_satakeCompleteSym_le_mul_pow`,
  `AutomorphicForm.summable_norm_satakeCompleteSym_sq_div_pow_iff`
- `AutomorphicForm.IsHermitianSelfDualSatake`,
  `AutomorphicForm.IsHermitianSelfDualSatake.exists_norm_eq_inv`,
  `AutomorphicForm.IsHermitianSelfDualSatake.norm_prod_eq_one`,
  `AutomorphicForm.isHermitianSelfDualSatake_of_norm_eq_one`,
  `AutomorphicForm.unitary_satake_strip_bounds`
- `AutomorphicForm.temperedSatakeTriple`, `AutomorphicForm.complementarySatakePair`,
  `AutomorphicForm.trivialRepSatakePair`,
  `AutomorphicForm.one_le_norm_satakeCompleteSym_sq_div_pow_trivial_rep`,
  `AutomorphicForm.not_summable_trivial_rep_satake_pair`
-/

@[expose] public section

namespace AutomorphicForm

open Finset
open scoped Topology

/-! ### 1. Complete Homogeneous Symmetric Satake Polynomials and Algebraic Symmetries -/

section CompleteSymmetric

/-- Complete homogeneous symmetric polynomial $h_k(\alpha_0, \ldots, \alpha_{n-1}) \in \mathbb{C}$
of degree $k$ in $n$ complex Satake parameters $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$, defined
recursively by $h_0(\alpha) = 1$, $h_{k+1}(\emptyset) = 0$, and
$h_{k+1}(\alpha_0, \ldots, \alpha_n) = h_{k+1}(\alpha_0, \ldots, \alpha_{n-1}) +
\alpha_n h_k(\alpha_0, \ldots, \alpha_n)$. -/
def satakeCompleteSym : (n : ℕ) → (Fin n → ℂ) → ℕ → ℂ
  | _, _, 0 => 1
  | 0, _, _ + 1 => 0
  | n + 1, α, k + 1 =>
    satakeCompleteSym n (Fin.init α) (k + 1) + α (Fin.last n) * satakeCompleteSym (n + 1) α k
termination_by n _ k => (n, k)

/-- Degree-zero complete homogeneous symmetric Satake polynomial: $h_0(\alpha) = 1$. -/
@[simp]
theorem satakeCompleteSym_zero_deg (n : ℕ) (α : Fin n → ℂ) :
    satakeCompleteSym n α 0 = 1 := by
  unfold satakeCompleteSym
  rfl

/-- Zero-variable complete homogeneous symmetric Satake polynomial: $h_k(\emptyset) = 1$ at
$k = 0$ and $0$ for $k \ge 1$. -/
@[simp]
theorem satakeCompleteSym_zero_vars (α : Fin 0 → ℂ) (k : ℕ) :
    satakeCompleteSym 0 α k = if k = 0 then 1 else 0 := by
  cases k with
  | zero =>
    simp
  | succ m =>
    unfold satakeCompleteSym
    simp

/-- Recursive step in $(n + 1)$ variables and degree $(k + 1)$:
$h_{k+1}(\alpha_0, \ldots, \alpha_n) = h_{k+1}(\alpha_0, \ldots, \alpha_{n-1}) +
\alpha_n h_k(\alpha_0, \ldots, \alpha_n)$. -/
@[simp]
theorem satakeCompleteSym_succ_vars (n : ℕ) (α : Fin (n + 1) → ℂ) (k : ℕ) :
    satakeCompleteSym (n + 1) α (k + 1) =
      satakeCompleteSym n (Fin.init α) (k + 1) +
        α (Fin.last n) * satakeCompleteSym (n + 1) α k := by
  conv_lhs => unfold satakeCompleteSym

/-- Last-variable Cauchy convolution formula:
$h_k(\alpha_0, \ldots, \alpha_n) =
\sum_{j=0}^k h_j(\alpha_0, \ldots, \alpha_{n-1})\,\alpha_n^{k - j}$. -/
theorem satakeCompleteSym_succ_vars_eq_sum_range (n : ℕ) (α : Fin (n + 1) → ℂ) (k : ℕ) :
    satakeCompleteSym (n + 1) α k =
      ∑ j ∈ Finset.range (k + 1),
        satakeCompleteSym n (Fin.init α) j * (α (Fin.last n)) ^ (k - j) := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    rw [satakeCompleteSym_succ_vars, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [Nat.sub_self, pow_zero, mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : m + 1 - j = m - j + 1 := Nat.succ_sub hle
    rw [hsub, pow_succ]
    ring

/-- Degree-one complete homogeneous symmetric Satake polynomial:
$h_1(\alpha_0, \ldots, \alpha_{n-1}) = \sum_{i=0}^{n-1} \alpha_i$. -/
@[simp]
theorem satakeCompleteSym_one_deg (n : ℕ) (α : Fin n → ℂ) :
    satakeCompleteSym n α 1 = ∑ i : Fin n, α i := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [satakeCompleteSym_succ_vars, satakeCompleteSym_zero_deg, mul_one, ih,
      Fin.sum_univ_castSucc]
    rfl

/-- Single-variable evaluation: $h_k(\alpha_0) = \alpha_0^k$. -/
@[simp]
theorem satakeCompleteSym_fin_one (α : Fin 1 → ℂ) (k : ℕ) :
    satakeCompleteSym 1 α k = (α 0) ^ k := by
  rw [satakeCompleteSym_succ_vars_eq_sum_range]
  have hlast : Fin.last 0 = (0 : Fin 1) := rfl
  rw [hlast]
  induction k with
  | zero =>
    simp
  | succ m _ =>
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      simp [hj0]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ (m + 1))) hmem

/-- Scaling homogeneity of degree $k$: $h_k(c \alpha) = c^k h_k(\alpha)$. -/
theorem satakeCompleteSym_smul (n : ℕ) (c : ℂ) (α : Fin n → ℂ) (k : ℕ) :
    satakeCompleteSym n (fun i ↦ c * α i) k = c ^ k * satakeCompleteSym n α k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | m
    · simp
    · simp
  | succ m ih =>
    rw [satakeCompleteSym_succ_vars_eq_sum_range, satakeCompleteSym_succ_vars_eq_sum_range,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hinit : Fin.init (fun i : Fin (m + 1) ↦ c * α i) = fun i : Fin m ↦ c * Fin.init α i := rfl
    rw [hinit, ih (Fin.init α) j, mul_pow]
    calc
      c ^ j * satakeCompleteSym m (Fin.init α) j * (c ^ (k - j) * α (Fin.last m) ^ (k - j)) =
          (c ^ j * c ^ (k - j)) *
            (satakeCompleteSym m (Fin.init α) j * α (Fin.last m) ^ (k - j)) := by
        ring
      _ = c ^ k * (satakeCompleteSym m (Fin.init α) j * α (Fin.last m) ^ (k - j)) := by
        rw [← pow_add, Nat.add_sub_of_le hle]

/-- Complex conjugation commutes with `AutomorphicForm.satakeCompleteSym`:
$\overline{h_k(\alpha)} = h_k(\overline{\alpha})$. -/
theorem star_satakeCompleteSym (n : ℕ) (α : Fin n → ℂ) (k : ℕ) :
    star (satakeCompleteSym n α k) = satakeCompleteSym n (fun i ↦ star (α i)) k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | m
    · simp
    · simp
  | succ m ih =>
    rw [satakeCompleteSym_succ_vars_eq_sum_range, satakeCompleteSym_succ_vars_eq_sum_range,
      star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinit : Fin.init (fun i : Fin (m + 1) ↦ star (α i)) =
        fun i : Fin m ↦ star (Fin.init α i) := rfl
    rw [star_mul', star_pow, ih (Fin.init α) j, hinit]

private lemma satakeCompleteSym_swap_last_two (m : ℕ) (α : Fin (m + 2) → ℂ) (k : ℕ) :
    satakeCompleteSym (m + 2)
        (α ∘ Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))) k =
      satakeCompleteSym (m + 2) α k := by
  let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))
  let α' : Fin (m + 2) → ℂ := α ∘ τ
  change satakeCompleteSym (m + 2) α' k = satakeCompleteSym (m + 2) α k
  have hβ : Fin.init (Fin.init α') = Fin.init (Fin.init α) := by
    ext i
    simp only [Fin.init, Function.comp_apply, α', τ]
    have hi1 : i.castSucc.castSucc ≠ Fin.castSucc (Fin.last m) := by
      intro h
      exact (Fin.castSucc_ne_last i) (Fin.castSucc_injective (m + 1) h)
    have hi2 : i.castSucc.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
    rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
  have hx : Fin.init α' (Fin.last m) = α (Fin.last (m + 1)) := by
    simp [Fin.init, α', τ]
  have hy : α' (Fin.last (m + 1)) = Fin.init α (Fin.last m) := by
    simp [Fin.init, α', τ, Equiv.swap_apply_right]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | r
    · simp
    · rw [satakeCompleteSym_succ_vars (m + 1) α' 0,
        satakeCompleteSym_succ_vars m (Fin.init α') 0,
        satakeCompleteSym_succ_vars (m + 1) α 0,
        satakeCompleteSym_succ_vars m (Fin.init α) 0]
      simp only [satakeCompleteSym_zero_deg, mul_one, hβ, hx, hy]
      ring
    · have ih0 : satakeCompleteSym (m + 2) α' r = satakeCompleteSym (m + 2) α r :=
        ih r (by omega)
      have ih1 : satakeCompleteSym (m + 2) α' (r + 1) = satakeCompleteSym (m + 2) α (r + 1) :=
        ih (r + 1) (by omega)
      have hstepA : satakeCompleteSym (m + 1) (Fin.init α) (r + 1) =
          satakeCompleteSym (m + 2) α (r + 1) -
            α (Fin.last (m + 1)) * satakeCompleteSym (m + 2) α r :=
        eq_sub_of_add_eq (satakeCompleteSym_succ_vars (m + 1) α r).symm
      have hstepB : satakeCompleteSym (m + 1) (Fin.init α') (r + 1) =
          satakeCompleteSym (m + 2) α' (r + 1) -
            α' (Fin.last (m + 1)) * satakeCompleteSym (m + 2) α' r :=
        eq_sub_of_add_eq (satakeCompleteSym_succ_vars (m + 1) α' r).symm
      calc
        satakeCompleteSym (m + 2) α' (r + 2) =
            satakeCompleteSym m (Fin.init (Fin.init α')) (r + 2) +
              Fin.init α' (Fin.last m) * satakeCompleteSym (m + 1) (Fin.init α') (r + 1) +
              α' (Fin.last (m + 1)) * satakeCompleteSym (m + 2) α' (r + 1) := by
          rw [satakeCompleteSym_succ_vars (m + 1) α' (r + 1),
            satakeCompleteSym_succ_vars m (Fin.init α') (r + 1)]
        _ = satakeCompleteSym m (Fin.init (Fin.init α)) (r + 2) +
              Fin.init α (Fin.last m) * satakeCompleteSym (m + 1) (Fin.init α) (r + 1) +
              α (Fin.last (m + 1)) * satakeCompleteSym (m + 2) α (r + 1) := by
          rw [hβ, hx, hy, hstepB, hstepA, hy, ih0, ih1]
          ring
        _ = satakeCompleteSym (m + 2) α (r + 2) := by
          rw [satakeCompleteSym_succ_vars (m + 1) α (r + 1),
            satakeCompleteSym_succ_vars m (Fin.init α) (r + 1)]

private def restrictPermOfFixLast {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hfix : σ (Fin.last m) = Fin.last m) : Equiv.Perm (Fin m) where
  toFun i :=
    (σ i.castSucc).castPred (by
      intro hEq
      have hinj : i.castSucc = Fin.last m := σ.injective (hEq.trans hfix.symm)
      exact Fin.castSucc_ne_last i hinj)
  invFun i :=
    (σ.symm i.castSucc).castPred (by
      intro hEq
      have hfix_inv : σ.symm (Fin.last m) = Fin.last m := by
        simpa using congrArg σ.symm hfix.symm
      have hinj : i.castSucc = Fin.last m := σ.symm.injective (hEq.trans hfix_inv.symm)
      exact Fin.castSucc_ne_last i hinj)
  left_inv i := by
    simp
  right_inv i := by
    simp

private lemma init_comp_of_fix_last {m : ℕ} (α : Fin (m + 1) → ℂ)
    (σ : Equiv.Perm (Fin (m + 1))) (hfix : σ (Fin.last m) = Fin.last m) :
    Fin.init (α ∘ σ) = Fin.init α ∘ restrictPermOfFixLast σ hfix := by
  ext i
  simp [Fin.init, restrictPermOfFixLast]

/-- Permutation invariance of `AutomorphicForm.satakeCompleteSym` under $\mathfrak{S}_n$:
$h_k(\alpha \circ \sigma) = h_k(\alpha)$ for every permutation $\sigma$ of $\mathrm{Fin}\,n$. -/
theorem satakeCompleteSym_comp_equiv (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    satakeCompleteSym n (α ∘ σ) k = satakeCompleteSym n α k := by
  induction n generalizing k with
  | zero =>
    have hEq : α ∘ σ = α := Subsingleton.elim _ _
    rw [hEq]
  | succ d ih =>
    have hfix_case : ∀ (β : Fin (d + 1) → ℂ) (ρ : Equiv.Perm (Fin (d + 1))),
        ρ (Fin.last d) = Fin.last d →
        satakeCompleteSym (d + 1) (β ∘ ρ) k = satakeCompleteSym (d + 1) β k := by
      intro β ρ hfix
      rw [satakeCompleteSym_succ_vars_eq_sum_range, satakeCompleteSym_succ_vars_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [init_comp_of_fix_last β ρ hfix, Function.comp_apply, hfix,
        ih (Fin.init β) (restrictPermOfFixLast ρ hfix) j]
    by_cases hlast : σ (Fin.last d) = Fin.last d
    · exact hfix_case α σ hlast
    · cases d with
      | zero =>
        have hzero : σ (Fin.last 0) = Fin.last 0 := Fin.eq_zero (σ (Fin.last 0))
        exact absurd hzero hlast
      | succ m =>
        let j : Fin (m + 1) := (σ (Fin.last (m + 1))).castPred hlast
        have hj : j.castSucc = σ (Fin.last (m + 1)) := Fin.castSucc_castPred _ hlast
        let π₁ : Equiv.Perm (Fin (m + 2)) :=
          Equiv.swap j.castSucc (Fin.castSucc (Fin.last m))
        let τ : Equiv.Perm (Fin (m + 2)) :=
          Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))
        let ρ : Equiv.Perm (Fin (m + 2)) := (τ * π₁) * σ
        have hπ₁_fix : π₁ (Fin.last (m + 1)) = Fin.last (m + 1) :=
          Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last j).symm
            (Fin.castSucc_ne_last (Fin.last m)).symm
        have hρ_fix : ρ (Fin.last (m + 1)) = Fin.last (m + 1) := by
          simp only [ρ, Equiv.Perm.coe_mul, Function.comp_apply, ← hj, π₁, τ]
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
        have hcomp : α ∘ σ = ((α ∘ π₁) ∘ τ) ∘ ρ := by
          ext x
          simp [ρ, π₁, τ]
        rw [hcomp, hfix_case ((α ∘ π₁) ∘ τ) ρ hρ_fix,
          satakeCompleteSym_swap_last_two m (α ∘ π₁) k, hfix_case α π₁ hπ₁_fix]

end CompleteSymmetric

/-! ### 2. Local Degree-$n$ Euler Factor and Convergent Rational Generating Series -/

section EulerGeneratingSeries

/-- Local Satake Euler denominator $D_n(\alpha, z) = \prod_{i=0}^{n-1} (1 - \alpha_i z)$. -/
def satakeEulerDenom (n : ℕ) (α : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∏ i : Fin n, (1 - α i * z)

/-- Definitional equation for `AutomorphicForm.satakeEulerDenom`. -/
theorem satakeEulerDenom_def (n : ℕ) (α : Fin n → ℂ) (z : ℂ) :
    satakeEulerDenom n α z = ∏ i : Fin n, (1 - α i * z) := rfl

@[simp]
theorem satakeEulerDenom_zero_vars (α : Fin 0 → ℂ) (z : ℂ) :
    satakeEulerDenom 0 α z = 1 := by
  simp [satakeEulerDenom]

@[simp]
theorem satakeEulerDenom_succ_vars (n : ℕ) (α : Fin (n + 1) → ℂ) (z : ℂ) :
    satakeEulerDenom (n + 1) α z =
      satakeEulerDenom n (Fin.init α) z * (1 - α (Fin.last n) * z) := by
  simp [satakeEulerDenom, Fin.prod_univ_castSucc, Fin.init]

@[simp]
theorem satakeEulerDenom_at_zero (n : ℕ) (α : Fin n → ℂ) :
    satakeEulerDenom n α 0 = 1 := by
  simp [satakeEulerDenom]

/-- Local unramified degree-$n$ Satake Euler factor
$L_n(\alpha, z) = D_n(\alpha, z)^{-1} = (\prod_{i=0}^{n-1} (1 - \alpha_i z))^{-1}$. -/
noncomputable def satakeEulerFactor (n : ℕ) (α : Fin n → ℂ) (z : ℂ) : ℂ :=
  (satakeEulerDenom n α z)⁻¹

/-- Definitional equation for `AutomorphicForm.satakeEulerFactor`. -/
theorem satakeEulerFactor_def (n : ℕ) (α : Fin n → ℂ) (z : ℂ) :
    satakeEulerFactor n α z = (satakeEulerDenom n α z)⁻¹ := rfl

@[simp]
theorem satakeEulerFactor_zero_vars (α : Fin 0 → ℂ) (z : ℂ) :
    satakeEulerFactor 0 α z = 1 := by
  simp [satakeEulerFactor]

@[simp]
theorem satakeEulerFactor_at_zero (n : ℕ) (α : Fin n → ℂ) :
    satakeEulerFactor n α 0 = 1 := by
  simp [satakeEulerFactor]

/-- Permutation invariance of `AutomorphicForm.satakeEulerDenom`. -/
theorem satakeEulerDenom_comp_equiv (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (z : ℂ) :
    satakeEulerDenom n (α ∘ σ) z = satakeEulerDenom n α z := by
  simp only [satakeEulerDenom, Function.comp_apply]
  exact Equiv.prod_comp σ fun i ↦ 1 - α i * z

/-- Permutation invariance of `AutomorphicForm.satakeEulerFactor`. -/
theorem satakeEulerFactor_comp_equiv (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (z : ℂ) :
    satakeEulerFactor n (α ∘ σ) z = satakeEulerFactor n α z := by
  rw [satakeEulerFactor, satakeEulerFactor, satakeEulerDenom_comp_equiv]

/-- Non-vanishing of `AutomorphicForm.satakeEulerDenom` on the open polydisc
$\max_i \|\alpha_i z\| < 1$. -/
theorem satakeEulerDenom_ne_zero_of_norm_lt_one (n : ℕ) (α : Fin n → ℂ) (z : ℂ)
    (hz : ∀ i : Fin n, ‖α i * z‖ < 1) :
    satakeEulerDenom n α z ≠ 0 := by
  rw [satakeEulerDenom]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr ?_
  intro hEq
  have hnorm : (1 : ℝ) = ‖α i * z‖ := by
    simpa using congrArg norm hEq
  exact absurd (hz i) (not_lt_of_ge hnorm.le)

private lemma hasSum_and_summable_norm_satakeCompleteSym (n : ℕ) (α : Fin n → ℂ) (z : ℂ)
    (hz : ∀ i : Fin n, ‖α i * z‖ < 1) :
    Summable (fun k : ℕ ↦ ‖satakeCompleteSym n α k * z ^ k‖) ∧
      HasSum (fun k : ℕ ↦ satakeCompleteSym n α k * z ^ k) (satakeEulerFactor n α z) := by
  induction n with
  | zero =>
    have hfun : (fun k : ℕ ↦ satakeCompleteSym 0 α k * z ^ k) =
        fun k : ℕ ↦ if k = 0 then (1 : ℂ) else 0 := by
      ext k
      rcases k with _ | m
      · simp
      · simp
    have hnorm : (fun k : ℕ ↦ ‖satakeCompleteSym 0 α k * z ^ k‖) =
        fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k
      rcases k with _ | m
      · simp
      · simp
    rw [hfun, hnorm, satakeEulerFactor_zero_vars]
    exact ⟨(hasSum_ite_eq 0 (1 : ℝ)).summable, hasSum_ite_eq 0 (1 : ℂ)⟩
  | succ m ih =>
    have hz_init : ∀ i : Fin m, ‖Fin.init α i * z‖ < 1 := fun i ↦ hz i.castSucc
    have hz_last : ‖α (Fin.last m) * z‖ < 1 := hz (Fin.last m)
    obtain ⟨hf_norm, hf_sum⟩ := ih (Fin.init α) hz_init
    let f : ℕ → ℂ := fun j ↦ satakeCompleteSym m (Fin.init α) j * z ^ j
    let g : ℕ → ℂ := fun j ↦ (α (Fin.last m) * z) ^ j
    have hg_sum : HasSum g (1 - α (Fin.last m) * z)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hz_last
    have hg_norm : Summable (fun j : ℕ ↦ ‖g j‖) := by
      have hg_eq : (fun j : ℕ ↦ ‖g j‖) = fun j : ℕ ↦ ‖α (Fin.last m) * z‖ ^ j := by
        ext j
        exact norm_pow (α (Fin.last m) * z) j
      rw [hg_eq]
      exact summable_geometric_of_lt_one (norm_nonneg _) hz_last
    have hconv : (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), f j * g (k - j)) =
        fun k : ℕ ↦ satakeCompleteSym (m + 1) α k * z ^ k := by
      ext k
      rw [satakeCompleteSym_succ_vars_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [f, g]
      rw [mul_pow]
      calc
        satakeCompleteSym m (Fin.init α) j * z ^ j *
            (α (Fin.last m) ^ (k - j) * z ^ (k - j)) =
          satakeCompleteSym m (Fin.init α) j * α (Fin.last m) ^ (k - j) *
            (z ^ j * z ^ (k - j)) := by
          ring
        _ = satakeCompleteSym m (Fin.init α) j * α (Fin.last m) ^ (k - j) * z ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hle]
    have hnorm_conv : Summable (fun k : ℕ ↦ ‖satakeCompleteSym (m + 1) α k * z ^ k‖) := by
      have hnorm_eq :
          (fun k : ℕ ↦ ‖∑ j ∈ Finset.range (k + 1), f j * g (k - j)‖) =
            fun k : ℕ ↦ ‖satakeCompleteSym (m + 1) α k * z ^ k‖ :=
        congrArg (fun h k ↦ ‖h k‖) hconv
      rw [← hnorm_eq]
      exact summable_norm_sum_mul_range_of_summable_norm hf_norm hg_norm
    have hhas : HasSum (fun k : ℕ ↦ satakeCompleteSym (m + 1) α k * z ^ k)
        (satakeEulerFactor (m + 1) α z) := by
      have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
      rw [hconv, hf_sum.tsum_eq, hg_sum.tsum_eq] at hprod
      have hval : satakeEulerFactor m (Fin.init α) z * (1 - α (Fin.last m) * z)⁻¹ =
          satakeEulerFactor (m + 1) α z := by
        rw [satakeEulerFactor, satakeEulerFactor, satakeEulerDenom_succ_vars, mul_inv]
      rwa [hval] at hprod
    exact ⟨hnorm_conv, hhas⟩

/-- Convergent rational generating series for `AutomorphicForm.satakeCompleteSym`: inside the open
polydisc $\max_i \|\alpha_i z\| < 1$, $\sum_{k=0}^\infty h_k(\alpha) z^k$ has sum
`satakeEulerFactor n α z` $= (\prod_i (1 - \alpha_i z))^{-1}$. -/
theorem hasSum_satakeCompleteSym_mul_pow (n : ℕ) (α : Fin n → ℂ) (z : ℂ)
    (hz : ∀ i : Fin n, ‖α i * z‖ < 1) :
    HasSum (fun k : ℕ ↦ satakeCompleteSym n α k * z ^ k) (satakeEulerFactor n α z) :=
  (hasSum_and_summable_norm_satakeCompleteSym n α z hz).2

/-- Absolute convergence of $\sum_{k=0}^\infty h_k(\alpha) z^k$ inside the open polydisc
$\max_i \|\alpha_i z\| < 1$. -/
theorem summable_norm_satakeCompleteSym_mul_pow (n : ℕ) (α : Fin n → ℂ) (z : ℂ)
    (hz : ∀ i : Fin n, ‖α i * z‖ < 1) :
    Summable (fun k : ℕ ↦ ‖satakeCompleteSym n α k * z ^ k‖) :=
  (hasSum_and_summable_norm_satakeCompleteSym n α z hz).1

/-- Infinite-sum evaluation $\sum_{k=0}^\infty h_k(\alpha) z^k = (\prod_i (1 - \alpha_i z))^{-1}$
for $\max_i \|\alpha_i z\| < 1$. -/
theorem tsum_satakeCompleteSym_mul_pow (n : ℕ) (α : Fin n → ℂ) (z : ℂ)
    (hz : ∀ i : Fin n, ‖α i * z‖ < 1) :
    (∑' k : ℕ, satakeCompleteSym n α k * z ^ k) = satakeEulerFactor n α z :=
  (hasSum_satakeCompleteSym_mul_pow n α z hz).tsum_eq

end EulerGeneratingSeries

/-! ### 3. The Jacquet–Shalika Complete-Symmetric $L^2$-Pole Criterion -/

section JacquetShalikaPoleCriterion

/-- Geometric majorant for complete homogeneous symmetric polynomials: if $\|\alpha_i\| < \rho$
for all $i$ with $\rho > 0$, then there exists $C > 0$ such that
$\|h_k(\alpha)\| \le C \rho^k$ for every $k \in \mathbb{N}$. -/
theorem exists_norm_satakeCompleteSym_le_mul_pow (n : ℕ) (α : Fin n → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hα : ∀ i : Fin n, ‖α i‖ < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖satakeCompleteSym n α k‖ ≤ C * ρ ^ k := by
  induction n generalizing ρ with
  | zero =>
    refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
    rcases k with _ | m
    · simp
    · simp [hρ.le]
  | succ m ih =>
    have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty :=
      ⟨Fin.last m, Finset.mem_univ _⟩
    let m₀ : ℝ := Finset.univ.sup' hne fun i ↦ ‖α i‖
    have hm₀_nonneg : 0 ≤ m₀ :=
      le_trans (norm_nonneg (α (Fin.last m)))
        (Finset.le_sup' (fun i : Fin (m + 1) ↦ ‖α i‖) (Finset.mem_univ (Fin.last m)))
    have hm₀_lt : m₀ < ρ := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hα i
    set ρ' : ℝ := (m₀ + ρ) / 2 with hρ'_def
    have hρ'_pos : 0 < ρ' := by linarith
    have hm₀_lt_ρ' : m₀ < ρ' := by linarith
    have hρ'_lt_ρ : ρ' < ρ := by linarith
    have hinit : ∀ i : Fin m, ‖Fin.init α i‖ < ρ' := fun i ↦
      lt_of_le_of_lt
        (Finset.le_sup' (fun j : Fin (m + 1) ↦ ‖α j‖) (Finset.mem_univ i.castSucc))
        hm₀_lt_ρ'
    obtain ⟨C₀, hC₀_pos, hC₀_bound⟩ := ih (Fin.init α) hρ'_pos hinit
    set u : ℝ := ρ' / ρ with hu_def
    have hu_nonneg : 0 ≤ u := div_nonneg hρ'_pos.le hρ.le
    have hu_lt_one : u < 1 := (div_lt_one hρ).mpr hρ'_lt_ρ
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_lt_one
    refine ⟨C₀ / (1 - u), div_pos hC₀_pos h1u_pos, fun k ↦ ?_⟩
    have hlast_le : ‖α (Fin.last m)‖ ≤ ρ := (hα (Fin.last m)).le
    have hgeom_le : ∑ j ∈ Finset.range (k + 1), u ^ j ≤ (1 - u)⁻¹ := by
      have hgeom := geom_sum_eq (ne_of_lt hu_lt_one) (k + 1)
      have hpow_nonneg : 0 ≤ u ^ (k + 1) := pow_nonneg hu_nonneg (k + 1)
      have hneg_eq : (u ^ (k + 1) - 1) / (u - 1) = (1 - u ^ (k + 1)) / (1 - u) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      rw [hgeom, hneg_eq, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith) h1u_pos.le
    calc
      ‖satakeCompleteSym (m + 1) α k‖
          = ‖∑ j ∈ Finset.range (k + 1),
              satakeCompleteSym m (Fin.init α) j * α (Fin.last m) ^ (k - j)‖ := by
        rw [satakeCompleteSym_succ_vars_eq_sum_range]
      _ ≤ ∑ j ∈ Finset.range (k + 1),
            ‖satakeCompleteSym m (Fin.init α) j * α (Fin.last m) ^ (k - j)‖ :=
        norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (k + 1),
            ‖satakeCompleteSym m (Fin.init α) j‖ * ‖α (Fin.last m)‖ ^ (k - j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, norm_pow]
      _ ≤ ∑ j ∈ Finset.range (k + 1), (C₀ * ρ' ^ j) * ρ ^ (k - j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul (hC₀_bound j) (pow_le_pow_left₀ (norm_nonneg _) hlast_le (k - j))
          (pow_nonneg (norm_nonneg _) (k - j)) (mul_nonneg hC₀_pos.le (pow_nonneg hρ'_pos.le j))
      _ = C₀ * ρ ^ k * ∑ j ∈ Finset.range (k + 1), u ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow_split : ρ ^ k = ρ ^ j * ρ ^ (k - j) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        have hu_pow : ρ ^ j * u ^ j = ρ' ^ j := by
          rw [← mul_pow, hu_def, mul_div_cancel₀ _ hρ.ne']
        rw [hpow_split]
        calc
          C₀ * ρ' ^ j * ρ ^ (k - j) = C₀ * (ρ ^ j * u ^ j) * ρ ^ (k - j) := by
            rw [hu_pow]
          _ = C₀ * (ρ ^ j * ρ ^ (k - j)) * u ^ j := by
            ring
      _ ≤ C₀ * ρ ^ k * (1 - u)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom_le (mul_nonneg hC₀_pos.le (pow_nonneg hρ.le k))
      _ = C₀ / (1 - u) * ρ ^ k := by
        rw [div_eq_mul_inv]
        ring

/-- **Jacquet–Shalika Complete-Symmetric $L^2$-Pole Theorem**: for any $n \in \mathbb{N}$,
$\alpha : \mathrm{Fin}\,n \to \mathbb{C}$, and $q > 1$, the local complete-symmetric $L^2$ series
$\sum_{k=0}^\infty \|h_k(\alpha)\|^2 / q^k$ is summable if and only if
$\|\alpha_i\| < \sqrt{q}$ for every $i : \mathrm{Fin}\,n$. -/
theorem summable_norm_satakeCompleteSym_sq_div_pow_iff (n : ℕ) (α : Fin n → ℂ) {q : ℝ}
    (hq : 1 < q) :
    Summable (fun k : ℕ ↦ ‖satakeCompleteSym n α k‖ ^ 2 / q ^ k) ↔
      ∀ i : Fin n, ‖α i‖ < Real.sqrt q := by
  have hq_pos : 0 < q := by linarith
  have hsqrt_gt_one : 1 < Real.sqrt q := by
    nlinarith [Real.sq_sqrt hq_pos.le, Real.sqrt_nonneg q]
  have hsqrt_pos : 0 < Real.sqrt q := by linarith
  constructor
  · intro hsumm
    by_contra hnot
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    obtain ⟨j₀, -, hj₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun j : Fin n ↦ ‖α j‖) huniv_ne
    let R : ℝ := ‖α j₀‖
    have hR_ge_sqrt : Real.sqrt q ≤ R :=
      le_trans hi₀ (hj₀_max i₀ (Finset.mem_univ i₀))
    have hR_pos : 0 < R := lt_of_lt_of_le hsqrt_pos hR_ge_sqrt
    have hαj₀_ne : α j₀ ≠ 0 := norm_ne_zero_iff.mp hR_pos.ne'
    let S : ℝ := ∑' k : ℕ, ‖satakeCompleteSym n α k‖ ^ 2 / q ^ k
    have hS_nonneg : 0 ≤ S :=
      tsum_nonneg fun k ↦ div_nonneg (sq_nonneg _) (pow_nonneg hq_pos.le k)
    set D : ℝ := (4 : ℝ) ^ n * (S + 1) with hD_def
    have h4n_ge_one : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hD_ge_one : 1 ≤ D := by nlinarith
    have h2D_pos : 0 < 2 * D := by linarith
    set r : ℝ := 1 - 1 / (2 * D) with hr_def
    have hinv_le_half : 1 / (2 * D) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hinv_pos : 0 < 1 / (2 * D) := one_div_pos.mpr h2D_pos
    have hr_ge_half : 1 / 2 ≤ r := by linarith
    have hr_pos : 0 < r := by linarith
    have hr_lt_one : r < 1 := by linarith
    have h1mr : 1 - r = 1 / (2 * D) := by linarith
    have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
    let z : ℂ := (r : ℂ) / α j₀
    have hz_norm : ‖z‖ = r / R := by
      simp [z, R, abs_of_pos hr_pos]
    have hz_lt_one : ∀ j : Fin n, ‖α j * z‖ < 1 := by
      intro j
      have hj_le : ‖α j‖ ≤ R := hj₀_max j (Finset.mem_univ j)
      rw [norm_mul, hz_norm]
      have hprod_le : ‖α j‖ * (r / R) ≤ R * (r / R) :=
        mul_le_mul_of_nonneg_right hj_le (div_nonneg hr_pos.le hR_pos.le)
      have hcancel : R * (r / R) = r := mul_div_cancel₀ r hR_pos.ne'
      linarith
    have hdenom_ne : satakeEulerDenom n α z ≠ 0 :=
      satakeEulerDenom_ne_zero_of_norm_lt_one n α z hz_lt_one
    have htsum_eq : (∑' k : ℕ, satakeCompleteSym n α k * z ^ k) =
        (satakeEulerDenom n α z)⁻¹ :=
      tsum_satakeCompleteSym_mul_pow n α z hz_lt_one
    have hdenom_le : ‖satakeEulerDenom n α z‖ ≤ (1 - r) * (2 : ℝ) ^ n := by
      rw [satakeEulerDenom, norm_prod,
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖1 - α j * z‖) (Finset.mem_univ j₀)]
      have hj₀_term : ‖1 - α j₀ * z‖ = 1 - r := by
        have hmul : α j₀ * z = (r : ℂ) := mul_div_cancel₀ (r : ℂ) hαj₀_ne
        rw [hmul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h1mr_pos]
      have herase_le :
          ∏ j ∈ Finset.univ.erase j₀, ‖1 - α j * z‖ ≤ (2 : ℝ) ^ n := by
        calc
          ∏ j ∈ Finset.univ.erase j₀, ‖1 - α j * z‖
              ≤ ∏ _j ∈ Finset.univ.erase j₀, (2 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
            have htri : ‖1 - α j * z‖ ≤ ‖(1 : ℂ)‖ + ‖α j * z‖ := norm_sub_le 1 (α j * z)
            have hlt : ‖α j * z‖ < 1 := hz_lt_one j
            rw [norm_one] at htri
            linarith
          _ = (2 : ℝ) ^ (Finset.univ.erase j₀).card := by
            simp
          _ ≤ (2 : ℝ) ^ n := by
            have hcard : (Finset.univ.erase j₀).card ≤ n := by
              have hc := Finset.card_le_univ (Finset.univ.erase j₀)
              simpa only [Fintype.card_fin] using hc
            exact pow_le_pow_right₀ (by norm_num) hcard
      rw [hj₀_term]
      exact mul_le_mul_of_nonneg_left herase_le h1mr_pos.le
    have hlower_tsum : 1 ≤ (1 - r) * (2 : ℝ) ^ n *
        ‖∑' k : ℕ, satakeCompleteSym n α k * z ^ k‖ := by
      have hmul_inv : satakeEulerDenom n α z * (satakeEulerDenom n α z)⁻¹ = 1 :=
        mul_inv_cancel₀ hdenom_ne
      calc
        (1 : ℝ) = ‖satakeEulerDenom n α z * (satakeEulerDenom n α z)⁻¹‖ := by
          rw [hmul_inv, norm_one]
        _ = ‖satakeEulerDenom n α z‖ * ‖(satakeEulerDenom n α z)⁻¹‖ := norm_mul _ _
        _ = ‖satakeEulerDenom n α z‖ * ‖∑' k : ℕ, satakeCompleteSym n α k * z ^ k‖ := by
          rw [htsum_eq]
        _ ≤ (1 - r) * (2 : ℝ) ^ n * ‖∑' k : ℕ, satakeCompleteSym n α k * z ^ k‖ :=
          mul_le_mul_of_nonneg_right hdenom_le (norm_nonneg _)
    let a : ℕ → ℝ := fun k ↦ ‖satakeCompleteSym n α k‖ / (Real.sqrt q) ^ k
    let b : ℕ → ℝ := fun k ↦ r ^ k
    have ha_sq_eq : (fun k : ℕ ↦ a k ^ 2) =
        fun k : ℕ ↦ ‖satakeCompleteSym n α k‖ ^ 2 / q ^ k := by
      ext k
      dsimp only [a]
      rw [div_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hq_pos.le]
    have ha_sq_summ : Summable (fun k : ℕ ↦ a k ^ 2) := by
      rw [ha_sq_eq]
      exact hsumm
    have hr2_nonneg : 0 ≤ r ^ 2 := sq_nonneg r
    have hr2_lt_one : r ^ 2 < 1 := by nlinarith
    have hb_sq_eq : (fun k : ℕ ↦ b k ^ 2) = fun k : ℕ ↦ (r ^ 2) ^ k := by
      ext k
      dsimp only [b]
      rw [← pow_mul, mul_comm k 2, pow_mul]
    have hb_sq_hasSum : HasSum (fun k : ℕ ↦ b k ^ 2) (1 - r ^ 2)⁻¹ := by
      rw [hb_sq_eq]
      exact hasSum_geometric_of_lt_one hr2_nonneg hr2_lt_one
    let t : ℝ := (2 : ℝ) ^ n
    have ht_pos : 0 < t := pow_pos (by norm_num) n
    have ht_sq : t ^ 2 = (4 : ℝ) ^ n := by
      dsimp only [t]
      rw [← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    have hquad : ∀ k : ℕ, 2 * t * (a k * b k) ≤ t ^ 2 * a k ^ 2 + b k ^ 2 := by
      intro k
      nlinarith [sq_nonneg (t * a k - b k)]
    have hab_summ : Summable (fun k : ℕ ↦ a k * b k) := by
      have hdom_summ : Summable (fun k : ℕ ↦ (2 * t)⁻¹ * (t ^ 2 * a k ^ 2 + b k ^ 2)) :=
        ((ha_sq_summ.mul_left (t ^ 2)).add hb_sq_hasSum.summable).mul_left (2 * t)⁻¹
      refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hdom_summ
      · exact mul_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg hsqrt_pos.le k))
          (pow_nonneg hr_pos.le k)
      · have h2t_pos : 0 < 2 * t := by linarith
        have hstep := hquad k
        calc
          a k * b k = (2 * t)⁻¹ * (2 * t * (a k * b k)) := by
            field_simp [h2t_pos.ne']
          _ ≤ (2 * t)⁻¹ * (t ^ 2 * a k ^ 2 + b k ^ 2) :=
            mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr h2t_pos.le)
    have hterm_le : ∀ k : ℕ, ‖satakeCompleteSym n α k * z ^ k‖ ≤ a k * b k := by
      intro k
      have hz_le : ‖z‖ ≤ r / Real.sqrt q := by
        rw [hz_norm]
        exact div_le_div_of_nonneg_left hr_pos.le hsqrt_pos hR_ge_sqrt
      rw [norm_mul, norm_pow]
      calc
        ‖satakeCompleteSym n α k‖ * ‖z‖ ^ k
            ≤ ‖satakeCompleteSym n α k‖ * (r / Real.sqrt q) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_le k) (norm_nonneg _)
        _ = a k * b k := by
          dsimp only [a, b]
          rw [div_pow]
          ring
    let M : ℝ := ∑' k : ℕ, a k * b k
    have htsum_norm_le : ‖∑' k : ℕ, satakeCompleteSym n α k * z ^ k‖ ≤ M := by
      have hfn_norm_summ : Summable (fun k : ℕ ↦ ‖satakeCompleteSym n α k * z ^ k‖) :=
        summable_norm_satakeCompleteSym_mul_pow n α z hz_lt_one
      exact le_trans (norm_tsum_le_tsum_norm hfn_norm_summ)
        (hfn_norm_summ.tsum_le_tsum hterm_le hab_summ)
    have hlower_M : 1 ≤ (1 - r) * t * M :=
      le_trans hlower_tsum
        (mul_le_mul_of_nonneg_left htsum_norm_le (mul_nonneg h1mr_pos.le ht_pos.le))
    have hupper_M : 2 * t * M ≤ (4 : ℝ) ^ n * S + (1 - r ^ 2)⁻¹ := by
      have hsum_lhs : (∑' k : ℕ, 2 * t * (a k * b k)) = 2 * t * M := tsum_mul_left
      have hsum_rhs_summ : Summable (fun k : ℕ ↦ t ^ 2 * a k ^ 2 + b k ^ 2) :=
        (ha_sq_summ.mul_left (t ^ 2)).add hb_sq_hasSum.summable
      have hsum_ineq := (hab_summ.mul_left (2 * t)).tsum_le_tsum hquad hsum_rhs_summ
      rw [hsum_lhs, (ha_sq_summ.mul_left (t ^ 2)).tsum_add hb_sq_hasSum.summable, tsum_mul_left,
        ha_sq_eq, hb_sq_hasSum.tsum_eq, ht_sq] at hsum_ineq
      exact hsum_ineq
    have hmul_ineq : 2 ≤ (1 - r) * (4 : ℝ) ^ n * S + (1 - r) * (1 - r ^ 2)⁻¹ := by
      calc
        (2 : ℝ) ≤ 2 * ((1 - r) * t * M) := by linarith
        _ = (1 - r) * (2 * t * M) := by ring
        _ ≤ (1 - r) * ((4 : ℝ) ^ n * S + (1 - r ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hupper_M h1mr_pos.le
        _ = (1 - r) * (4 : ℝ) ^ n * S + (1 - r) * (1 - r ^ 2)⁻¹ := by ring
    have h1pr_pos : 0 < 1 + r := by linarith
    have hfrac_simp : (1 - r) * (1 - r ^ 2)⁻¹ = 1 / (1 + r) := by
      have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [hfac]
      field_simp [h1mr_pos.ne', h1pr_pos.ne']
    have hfrac_le : 1 / (1 + r) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ h1pr_pos (by norm_num)]
      linarith
    have hfirst_le : (1 - r) * (4 : ℝ) ^ n * S ≤ 1 / 2 := by
      have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ n := pow_pos (by norm_num) n
      have hS1_pos : 0 < S + 1 := by linarith
      have hsimp : (1 - r) * (4 : ℝ) ^ n * S = S / (2 * (S + 1)) := by
        rw [h1mr, hD_def]
        field_simp [h4n_pos.ne', hS1_pos.ne']
      rw [hsimp, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [hfrac_simp] at hmul_ineq
    linarith
  · intro hbound
    let m : ℝ :=
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' h (fun i ↦ ‖α i‖)
      else 0
    have hm_nonneg : 0 ≤ m := by
      dsimp only [m]
      split_ifs with h
      · obtain ⟨i₀, hi₀⟩ := h
        exact le_trans (norm_nonneg (α i₀)) (Finset.le_sup' (fun i : Fin n ↦ ‖α i‖) hi₀)
      · exact le_rfl
    have hm_lt : m < Real.sqrt q := by
      dsimp only [m]
      split_ifs with h
      · exact (Finset.sup'_lt_iff h).mpr fun i _ ↦ hbound i
      · exact hsqrt_pos
    set ρ : ℝ := (m + Real.sqrt q) / 2 with hρ_def
    have hρ_pos : 0 < ρ := by linarith
    have hρ_lt_sqrt : ρ < Real.sqrt q := by linarith
    have hα_lt_ρ : ∀ i : Fin n, ‖α i‖ < ρ := by
      intro i
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
      have hi_le_m : ‖α i‖ ≤ m := by
        dsimp only [m]
        simp only [hne, ↓reduceDIte]
        exact Finset.le_sup' (fun j : Fin n ↦ ‖α j‖) (Finset.mem_univ i)
      linarith
    obtain ⟨C, hC_pos, hC_bound⟩ := exists_norm_satakeCompleteSym_le_mul_pow n α hρ_pos hα_lt_ρ
    have hρ_sq_lt_q : ρ ^ 2 < q := by
      have hsq : ρ ^ 2 < (Real.sqrt q) ^ 2 :=
        pow_lt_pow_left₀ hρ_lt_sqrt hρ_pos.le (by decide)
      rwa [Real.sq_sqrt hq_pos.le] at hsq
    have hratio_nonneg : 0 ≤ ρ ^ 2 / q := div_nonneg (sq_nonneg ρ) hq_pos.le
    have hratio_lt_one : ρ ^ 2 / q < 1 := (div_lt_one hq_pos).mpr hρ_sq_lt_q
    have hgeom_summ : Summable (fun k : ℕ ↦ C ^ 2 * (ρ ^ 2 / q) ^ k) :=
      (summable_geometric_of_lt_one hratio_nonneg hratio_lt_one).mul_left (C ^ 2)
    refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (sq_nonneg _) (pow_nonneg hq_pos.le k))
      (fun k ↦ ?_) hgeom_summ
    have hsq_le : ‖satakeCompleteSym n α k‖ ^ 2 ≤ (C * ρ ^ k) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hC_bound k) 2
    calc
      ‖satakeCompleteSym n α k‖ ^ 2 / q ^ k ≤ (C * ρ ^ k) ^ 2 / q ^ k :=
        div_le_div_of_nonneg_right hsq_le (pow_nonneg hq_pos.le k)
      _ = C ^ 2 * (ρ ^ 2) ^ k / q ^ k := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      _ = C ^ 2 * (ρ ^ 2 / q) ^ k := by
        rw [mul_div_assoc, ← div_pow]

end JacquetShalikaPoleCriterion

/-! ### 4. Hermitian Self-Dual Satake Parameters, the Unitary Strip, and Sharpness -/

section UnitaryStripAndSharpness

/-- A Satake tuple $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$ is Hermitian self-dual if every
entry is nonzero and the multiset of complex conjugates $\{\!\!\{\overline{\alpha_i}\}\!\!\}$ equals
the multiset of multiplicative inverses $\{\!\!\{\alpha_i^{-1}\}\!\!\}$. -/
def IsHermitianSelfDualSatake (n : ℕ) (α : Fin n → ℂ) : Prop :=
  (∀ i : Fin n, α i ≠ 0) ∧
    Multiset.map star (List.ofFn α : Multiset ℂ) =
      (List.ofFn (fun i ↦ (α i)⁻¹) : Multiset ℂ)

/-- Definitional equation for `AutomorphicForm.IsHermitianSelfDualSatake`. -/
theorem isHermitianSelfDualSatake_def (n : ℕ) (α : Fin n → ℂ) :
    IsHermitianSelfDualSatake n α =
      ((∀ i : Fin n, α i ≠ 0) ∧
        Multiset.map star (List.ofFn α : Multiset ℂ) =
          (List.ofFn (fun i ↦ (α i)⁻¹) : Multiset ℂ)) := rfl

@[simp]
theorem isHermitianSelfDualSatake_iff (n : ℕ) (α : Fin n → ℂ) :
    IsHermitianSelfDualSatake n α ↔
      (∀ i : Fin n, α i ≠ 0) ∧
        Multiset.map star (List.ofFn α : Multiset ℂ) =
          (List.ofFn (fun i ↦ (α i)⁻¹) : Multiset ℂ) := Iff.rfl

/-- In any Hermitian self-dual Satake tuple, every reciprocal modulus $\|\alpha_i\|^{-1}$ appears
among the moduli $\|\alpha_j\|$. -/
theorem IsHermitianSelfDualSatake.exists_norm_eq_inv {n : ℕ} {α : Fin n → ℂ}
    (hH : IsHermitianSelfDualSatake n α) (i : Fin n) :
    ∃ j : Fin n, ‖α j‖ = ‖α i‖⁻¹ := by
  have hmem : (α i)⁻¹ ∈ (List.ofFn (fun k : Fin n ↦ (α k)⁻¹) : Multiset ℂ) := by
    rw [Multiset.mem_coe, List.mem_ofFn]
    exact ⟨i, rfl⟩
  rw [← hH.2, Multiset.mem_map] at hmem
  obtain ⟨z, hz_mem, hz_eq⟩ := hmem
  rw [Multiset.mem_coe, List.mem_ofFn] at hz_mem
  obtain ⟨j, rfl⟩ := hz_mem
  refine ⟨j, ?_⟩
  have hnorm_eq : ‖star (α j)‖ = ‖(α i)⁻¹‖ := congrArg norm hz_eq
  simpa [norm_star, norm_inv] using hnorm_eq

/-- Every Hermitian self-dual Satake tuple has unitary central character:
$\|\prod_{i=0}^{n-1} \alpha_i\| = 1$. -/
theorem IsHermitianSelfDualSatake.norm_prod_eq_one {n : ℕ} {α : Fin n → ℂ}
    (hH : IsHermitianSelfDualSatake n α) :
    ‖∏ i : Fin n, α i‖ = 1 := by
  have hprod_ne : (∏ i : Fin n, α i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hH.1 i
  have hpos : 0 < ‖∏ i : Fin n, α i‖ := norm_pos_iff.mpr hprod_ne
  have hmprod : (Multiset.map star (List.ofFn α : Multiset ℂ)).prod =
      (List.ofFn (fun i : Fin n ↦ (α i)⁻¹) : Multiset ℂ).prod :=
    congrArg Multiset.prod hH.2
  have hmap_fn : Multiset.map star (List.ofFn α : Multiset ℂ) =
      (List.ofFn (fun i : Fin n ↦ star (α i)) : Multiset ℂ) := by
    rw [Multiset.map_coe, List.map_ofFn]
    rfl
  rw [hmap_fn] at hmprod
  have hprod_fn : ∀ f : Fin n → ℂ, (List.ofFn f : Multiset ℂ).prod = ∏ i : Fin n, f i := by
    intro f
    rw [Multiset.prod_coe, List.prod_ofFn]
  rw [hprod_fn, hprod_fn, ← star_prod, Finset.prod_inv_distrib] at hmprod
  have hnorm_inv : ‖∏ i : Fin n, α i‖ = ‖∏ i : Fin n, α i‖⁻¹ := by
    have hcongr := congrArg norm hmprod
    simpa [norm_star, norm_inv] using hcongr
  have hsq : ‖∏ i : Fin n, α i‖ ^ 2 = 1 := by
    calc
      ‖∏ i : Fin n, α i‖ ^ 2 = ‖∏ i : Fin n, α i‖ * ‖∏ i : Fin n, α i‖ := sq _
      _ = ‖∏ i : Fin n, α i‖ * ‖∏ i : Fin n, α i‖⁻¹ := by nth_rw 2 [hnorm_inv]
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  nlinarith

/-- Every tempered Satake tuple ($\|\alpha_i\| = 1$ for all $i$) is Hermitian self-dual. -/
theorem isHermitianSelfDualSatake_of_norm_eq_one (n : ℕ) (α : Fin n → ℂ)
    (hunit : ∀ i : Fin n, ‖α i‖ = 1) :
    IsHermitianSelfDualSatake n α := by
  have hne : ∀ i : Fin n, α i ≠ 0 := fun i ↦ by
    apply norm_ne_zero_iff.mp
    rw [hunit i]
    exact one_ne_zero
  refine ⟨hne, ?_⟩
  rw [Multiset.map_coe, List.map_ofFn]
  have hfn_eq : (star ∘ α) = fun i : Fin n ↦ (α i)⁻¹ := by
    ext i
    have hmul : α i * star (α i) = 1 := by
      rw [RCLike.star_def, RCLike.mul_conj, hunit i]
      simp
    exact eq_inv_of_mul_eq_one_right hmul
  rw [hfn_eq]

/-- **Unitary Hermitian Self-Dual Strip Theorem**: if $1 < q$, $\alpha$ is Hermitian self-dual,
and $\sum_{k=0}^\infty \|h_k(\alpha)\|^2 / q^k$ is summable, then every Satake parameter satisfies
$(\sqrt{q})^{-1} < \|\alpha_i\| < \sqrt{q}$. -/
theorem unitary_satake_strip_bounds (n : ℕ) (α : Fin n → ℂ) {q : ℝ} (hq : 1 < q)
    (hH : IsHermitianSelfDualSatake n α)
    (hsumm : Summable (fun k : ℕ ↦ ‖satakeCompleteSym n α k‖ ^ 2 / q ^ k)) (i : Fin n) :
    (Real.sqrt q)⁻¹ < ‖α i‖ ∧ ‖α i‖ < Real.sqrt q := by
  have hupper_all : ∀ j : Fin n, ‖α j‖ < Real.sqrt q :=
    (summable_norm_satakeCompleteSym_sq_div_pow_iff n α hq).mp hsumm
  obtain ⟨j, hj⟩ := hH.exists_norm_eq_inv i
  have hnorm_pos : 0 < ‖α i‖ := norm_pos_iff.mpr (hH.1 i)
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  have hinv_lt : ‖α i‖⁻¹ < Real.sqrt q := by
    rw [← hj]
    exact hupper_all j
  exact ⟨(inv_lt_comm₀ hnorm_pos hsqrt_pos).mp hinv_lt, hupper_all i⟩

/-- Every real reciprocal Satake pair $(c, c^{-1}) \in \mathbb{C}^2$ ($c \in \mathbb{R}$,
$c \neq 0$) is Hermitian self-dual. -/
theorem isHermitianSelfDualSatake_real_inv_pair {c : ℝ} (hc : c ≠ 0) :
    IsHermitianSelfDualSatake 2 ![(c : ℂ), ((c : ℂ))⁻¹] := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  refine ⟨?_, ?_⟩
  · exact Fin.forall_fin_two.mpr ⟨hcC, inv_ne_zero hcC⟩
  · have hlist1 : List.ofFn ![(c : ℂ), ((c : ℂ))⁻¹] = [(c : ℂ), ((c : ℂ))⁻¹] := by
      simp [List.ofFn_succ]
    have hlist2 : List.ofFn (fun i : Fin 2 ↦ (![(c : ℂ), ((c : ℂ))⁻¹] i)⁻¹) =
        [((c : ℂ))⁻¹, (c : ℂ)] := by
      simp [List.ofFn_succ]
    rw [hlist1, hlist2, Multiset.map_coe]
    simp only [List.map_cons, List.map_nil, RCLike.star_def, Complex.conj_ofReal, map_inv₀]
    exact Multiset.pair_comm (c : ℂ) ((c : ℂ))⁻¹

/-- Determinant $1$ identity for any nonzero real reciprocal Satake pair
$(c, c^{-1}) \in \mathbb{C}^2$. -/
theorem prod_real_inv_pair {c : ℝ} (hc : c ≠ 0) :
    (∏ i : Fin 2, (![(c : ℂ), ((c : ℂ))⁻¹] : Fin 2 → ℂ) i) = 1 := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [Fin.prod_univ_two]
  exact mul_inv_cancel₀ hcC

/-- Concrete tempered rank-$3$ unitary Satake tuple $(1, -1, i) \in \mathbb{C}^3$. -/
def temperedSatakeTriple : Fin 3 → ℂ :=
  ![1, -1, Complex.I]

/-- Every entry of `AutomorphicForm.temperedSatakeTriple` has unit modulus $\|\alpha_i\| = 1$. -/
theorem norm_temperedSatakeTriple (i : Fin 3) :
    ‖temperedSatakeTriple i‖ = 1 := by
  fin_cases i
  · simp [temperedSatakeTriple]
  · simp [temperedSatakeTriple]
  · simp [temperedSatakeTriple]

/-- `AutomorphicForm.temperedSatakeTriple` is Hermitian self-dual. -/
theorem isHermitianSelfDualSatake_temperedSatakeTriple :
    IsHermitianSelfDualSatake 3 temperedSatakeTriple :=
  isHermitianSelfDualSatake_of_norm_eq_one 3 temperedSatakeTriple norm_temperedSatakeTriple

/-- Local complete-symmetric $L^2$-summability of `AutomorphicForm.temperedSatakeTriple` for every
$q > 1$. -/
theorem summable_temperedSatakeTriple {q : ℝ} (hq : 1 < q) :
    Summable (fun k : ℕ ↦ ‖satakeCompleteSym 3 temperedSatakeTriple k‖ ^ 2 / q ^ k) := by
  rw [summable_norm_satakeCompleteSym_sq_div_pow_iff 3 temperedSatakeTriple hq]
  have hsqrt_gt_one : 1 < Real.sqrt q := by
    have hq_pos : 0 < q := by linarith
    nlinarith [Real.sq_sqrt hq_pos.le, Real.sqrt_nonneg q]
  intro i
  rw [norm_temperedSatakeTriple i]
  exact hsqrt_gt_one

/-- Concrete degree-$1$ trace evaluation $h_1(1, -1, i) = i$. -/
theorem satakeCompleteSym_temperedSatakeTriple_one :
    satakeCompleteSym 3 temperedSatakeTriple 1 = Complex.I := by
  rw [satakeCompleteSym_one_deg, Fin.sum_univ_three]
  simp [temperedSatakeTriple]

/-- Concrete local Euler denominator $D_3((1, -1, i), z) = (1 - z^2)(1 - i z)$. -/
theorem satakeEulerDenom_temperedSatakeTriple (z : ℂ) :
    satakeEulerDenom 3 temperedSatakeTriple z = (1 - z ^ 2) * (1 - Complex.I * z) := by
  rw [satakeEulerDenom, Fin.prod_univ_three]
  simp only [temperedSatakeTriple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Concrete local Euler factor evaluation $L_3((1, -1, i), 0) = 1$. -/
theorem satakeEulerFactor_temperedSatakeTriple_zero :
    satakeEulerFactor 3 temperedSatakeTriple 0 = 1 :=
  satakeEulerFactor_at_zero 3 temperedSatakeTriple

/-- Non-tempered rank-$2$ complementary-series Satake pair
$(q^{1/4}, q^{-1/4}) \in \mathbb{C}^2$. -/
noncomputable def complementarySatakePair (q : ℝ) : Fin 2 → ℂ :=
  ![((q ^ ((1 : ℝ) / 4) : ℝ) : ℂ), (((q ^ ((1 : ℝ) / 4) : ℝ) : ℂ))⁻¹]

/-- For $q > 1$, `AutomorphicForm.complementarySatakePair` is Hermitian self-dual. -/
theorem isHermitianSelfDualSatake_complementarySatakePair {q : ℝ} (hq : 1 < q) :
    IsHermitianSelfDualSatake 2 (complementarySatakePair q) := by
  have hpos : 0 < q ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith) ((1 : ℝ) / 4)
  exact isHermitianSelfDualSatake_real_inv_pair hpos.ne'

/-- For $q > 1$, `AutomorphicForm.complementarySatakePair` has determinant $1$. -/
theorem prod_complementarySatakePair {q : ℝ} (hq : 1 < q) :
    (∏ i : Fin 2, complementarySatakePair q i) = 1 := by
  have hpos : 0 < q ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith) ((1 : ℝ) / 4)
  exact prod_real_inv_pair hpos.ne'

/-- For $q > 1$, `AutomorphicForm.complementarySatakePair` is strictly non-tempered:
$\|\alpha_0\| = q^{1/4} \neq 1$. -/
theorem norm_complementarySatakePair_zero_ne_one {q : ℝ} (hq : 1 < q) :
    ‖complementarySatakePair q 0‖ ≠ 1 := by
  have hgt : 1 < q ^ ((1 : ℝ) / 4) := Real.one_lt_rpow hq (by norm_num)
  have hpos : 0 < q ^ ((1 : ℝ) / 4) := by linarith
  simp only [complementarySatakePair, Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hpos]
  exact hgt.ne'

/-- For $q > 1$, `AutomorphicForm.complementarySatakePair` satisfies local complete-symmetric
$L^2$-summability. -/
theorem summable_complementarySatakePair {q : ℝ} (hq : 1 < q) :
    Summable (fun k : ℕ ↦ ‖satakeCompleteSym 2 (complementarySatakePair q) k‖ ^ 2 / q ^ k) := by
  rw [summable_norm_satakeCompleteSym_sq_div_pow_iff 2 (complementarySatakePair q) hq]
  have hgt1 : 1 < q ^ ((1 : ℝ) / 4) := Real.one_lt_rpow hq (by norm_num)
  have hpos : 0 < q ^ ((1 : ℝ) / 4) := by linarith
  have hlt_sqrt : q ^ ((1 : ℝ) / 4) < Real.sqrt q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hq (by norm_num)
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [complementarySatakePair, Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos]
    exact hlt_sqrt
  · have hval1 : complementarySatakePair q 1 = (((q ^ ((1 : ℝ) / 4) : ℝ) : ℂ))⁻¹ := rfl
    rw [hval1, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact lt_trans (inv_lt_one_of_one_lt₀ hgt1) (lt_trans hgt1 hlt_sqrt)

/-- For $q > 1$, both Satake parameters of `AutomorphicForm.complementarySatakePair` lie strictly
inside the Jacquet–Shalika critical strip $(q^{-1/2}, q^{1/2})$. -/
theorem complementarySatakePair_strip_bounds {q : ℝ} (hq : 1 < q) (i : Fin 2) :
    (Real.sqrt q)⁻¹ < ‖complementarySatakePair q i‖ ∧
      ‖complementarySatakePair q i‖ < Real.sqrt q :=
  unitary_satake_strip_bounds 2 (complementarySatakePair q) hq
    (isHermitianSelfDualSatake_complementarySatakePair hq)
    (summable_complementarySatakePair hq) i

/-- Closed rational evaluation $L_2((16^{1/4}, 16^{-1/4}), 1/4) = 16 / 7$. -/
theorem satakeEulerFactor_complementarySatakePair_sixteen :
    satakeEulerFactor 2 (complementarySatakePair 16) ((1 : ℂ) / 4) = (16 : ℂ) / 7 := by
  have h16 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
    have hpow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [hpow, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [satakeEulerFactor, satakeEulerDenom, Fin.prod_univ_two]
  simp only [complementarySatakePair, h16, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_ofNat]
  norm_num

/-- Unramified $\mathrm{PGL}_2$ trivial-representation Satake pair
$(\sqrt{q}, (\sqrt{q})^{-1}) \in \mathbb{C}^2$. -/
noncomputable def trivialRepSatakePair (q : ℝ) : Fin 2 → ℂ :=
  ![(Real.sqrt q : ℂ), ((Real.sqrt q : ℂ))⁻¹]

/-- At the $\mathrm{PGL}_2$ trivial representation $(\sqrt{q}, (\sqrt{q})^{-1})$ ($q > 1$), every
weighted $L^2$ summand satisfies $\|h_k(\sqrt{q}, (\sqrt{q})^{-1})\|^2 / q^k \ge 1$. -/
theorem one_le_norm_satakeCompleteSym_sq_div_pow_trivial_rep {q : ℝ} (hq : 1 < q) (k : ℕ) :
    1 ≤ ‖satakeCompleteSym 2 (trivialRepSatakePair q) k‖ ^ 2 / q ^ k := by
  have hq_pos : 0 < q := by linarith
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hinit : Fin.init (trivialRepSatakePair q) = ![(Real.sqrt q : ℂ)] := by
    ext i
    fin_cases i
    rfl
  have hlast : trivialRepSatakePair q (Fin.last 1) = ((Real.sqrt q : ℂ))⁻¹ := rfl
  have hreal_sum : satakeCompleteSym 2 (trivialRepSatakePair q) k =
      ((∑ j ∈ Finset.range (k + 1),
        (Real.sqrt q) ^ j * (Real.sqrt q)⁻¹ ^ (k - j) : ℝ) : ℂ) := by
    rw [satakeCompleteSym_succ_vars_eq_sum_range, hinit, hlast, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [satakeCompleteSym_fin_one]
    simp
  let S_k : ℝ := ∑ j ∈ Finset.range (k + 1), (Real.sqrt q) ^ j * (Real.sqrt q)⁻¹ ^ (k - j)
  have hterm_ge : (Real.sqrt q) ^ k ≤ S_k := by
    dsimp only [S_k]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hrest_nonneg :
        0 ≤ ∑ j ∈ Finset.range k, (Real.sqrt q) ^ j * (Real.sqrt q)⁻¹ ^ (k - j) :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (pow_nonneg hsqrt_pos.le j) (pow_nonneg (inv_nonneg.mpr hsqrt_pos.le) (k - j))
    linarith
  have hSk_nonneg : 0 ≤ S_k := le_trans (pow_nonneg hsqrt_pos.le k) hterm_ge
  have hnorm_ge : (Real.sqrt q) ^ k ≤ ‖satakeCompleteSym 2 (trivialRepSatakePair q) k‖ := by
    rw [hreal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hSk_nonneg]
    exact hterm_ge
  have hsq_ge : q ^ k ≤ ‖satakeCompleteSym 2 (trivialRepSatakePair q) k‖ ^ 2 := by
    calc
      q ^ k = ((Real.sqrt q) ^ 2) ^ k := by rw [Real.sq_sqrt hq_pos.le]
      _ = ((Real.sqrt q) ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k, pow_mul]
      _ ≤ ‖satakeCompleteSym 2 (trivialRepSatakePair q) k‖ ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hsqrt_pos.le k) hnorm_ge 2
  exact (one_le_div (pow_pos hq_pos k)).mpr hsq_ge

/-- **$\mathrm{PGL}_2$ Trivial-Representation Boundary Counterexample**: for $q > 1$, the boundary
Satake pair $\alpha = (\sqrt{q}, (\sqrt{q})^{-1}) \in \mathbb{C}^2$ is Hermitian self-dual and has
determinant $\prod_i \alpha_i = 1$, yet $\sum_{k=0}^\infty \|h_k(\alpha)\|^2 / q^k$ is not
summable. -/
theorem not_summable_trivial_rep_satake_pair {q : ℝ} (hq : 1 < q) :
    IsHermitianSelfDualSatake 2 ![(Real.sqrt q : ℂ), ((Real.sqrt q : ℂ))⁻¹] ∧
      (∏ i : Fin 2, (![(Real.sqrt q : ℂ), ((Real.sqrt q : ℂ))⁻¹] : Fin 2 → ℂ) i) = 1 ∧
      ¬ Summable (fun k : ℕ ↦
        ‖satakeCompleteSym 2 ![(Real.sqrt q : ℂ), ((Real.sqrt q : ℂ))⁻¹] k‖ ^ 2 / q ^ k) := by
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  refine ⟨isHermitianSelfDualSatake_real_inv_pair hsqrt_pos.ne',
    prod_real_inv_pair hsqrt_pos.ne', ?_⟩
  intro hsumm
  have hlt :=
    (summable_norm_satakeCompleteSym_sq_div_pow_iff 2
      ![(Real.sqrt q : ℂ), ((Real.sqrt q : ℂ))⁻¹] hq).mp hsumm 0
  simp only [Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos] at hlt
  exact lt_irrefl (Real.sqrt q) hlt

end UnitaryStripAndSharpness

end AutomorphicForm
