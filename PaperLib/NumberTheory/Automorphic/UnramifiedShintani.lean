module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Unramified Shintani–Casselman–Shalika Whittaker Evaluation and Cauchy–Rankin–Selberg Identities

For an unramified generic representation of $\mathrm{GL}_n(F_v)$ over a non-archimedean local field
$F_v$ with Satake parameter tuple $\alpha = (\alpha_0, \dots, \alpha_{n - 1}) \in \mathbb{C}^n$,
the Shintani and Casselman–Shalika formulas identify the normalized spherical Whittaker values along
the mirabolic ray $\mathrm{diag}(\varpi_v^d, 1, \dots, 1)$ ($d \ge 0$) with the degree-$d$ complete
homogeneous symmetric polynomials $h_{n, d}(\alpha)$. This module develops $h_{n, d}(\alpha)$ in
arbitrary rank $n$ (Weyl-group $S_n$ permutation invariance, homogeneity, contragredient
conjugation, stars-and-bars diagonal evaluation, and sharp Ramanujan–Satake norm bounds), proves
the analytic $\mathrm{GL}_n$ generating identity and $\mathrm{GL}_n \times \mathrm{GL}_1$ local
Rankin–Selberg evaluation, and establishes the unconditional $\mathrm{GL}_2 \times \mathrm{GL}_2$
Ramanujan–Rankin–Selberg Cauchy identity together with Clebsch–Gordan Hecke multiplicativity,
tempered unit-circle specializations, and boundary sharpness counterexamples.

## Main declarations

- `Automorphic.UnramifiedShintani.completeSymPoly`,
  `Automorphic.UnramifiedShintani.shintaniRankTwo`
- `Automorphic.UnramifiedShintani.completeSymPoly_zero_deg`,
  `Automorphic.UnramifiedShintani.completeSymPoly_one_deg`,
  `Automorphic.UnramifiedShintani.completeSymPoly_succ_deg_succ`,
  `Automorphic.UnramifiedShintani.completeSymPoly_mul_left`,
  `Automorphic.UnramifiedShintani.completeSymPoly_conj`,
  `Automorphic.UnramifiedShintani.completeSymPoly_comp_equiv`,
  `Automorphic.UnramifiedShintani.completeSymPoly_const`,
  `Automorphic.UnramifiedShintani.norm_completeSymPoly_le`
- `Automorphic.UnramifiedShintani.summable_completeSymPoly_mul_pow`,
  `Automorphic.UnramifiedShintani.tsum_completeSymPoly_mul_pow`,
  `Automorphic.UnramifiedShintani.tsum_completeSymPoly_mul_gl1`,
  `Automorphic.UnramifiedShintani.tsum_choose_mul_pow`
- `Automorphic.UnramifiedShintani.completeSymPoly_two_eq_shintaniRankTwo`,
  `Automorphic.UnramifiedShintani.sub_mul_shintaniRankTwo`,
  `Automorphic.UnramifiedShintani.shintaniRankTwo_self`,
  `Automorphic.UnramifiedShintani.shintaniRankTwo_one_mul`,
  `Automorphic.UnramifiedShintani.shintaniRankTwo_succ_mul_succ`,
  `Automorphic.UnramifiedShintani.shintaniRankTwo_mul_shintaniRankTwo`
- `Automorphic.UnramifiedShintani.summable_shintaniRankTwo_mul_pow`,
  `Automorphic.UnramifiedShintani.tsum_shintaniRankTwo_mul_pow`,
  `Automorphic.UnramifiedShintani.inv_central_mul_tsum_shintaniRankTwo`,
  `Automorphic.UnramifiedShintani.euler_poly_mul_tsum_shintaniRankTwo`,
  `Automorphic.UnramifiedShintani.tsum_shintaniRankTwo_norm_sq_tempered`,
  `Automorphic.UnramifiedShintani.tsum_sq_succ_mul_pow`
- `Automorphic.UnramifiedShintani.shintaniRankTwo_I_neg_I_even`,
  `Automorphic.UnramifiedShintani.tsum_shintaniRankTwo_I_neg_I`,
  `Automorphic.UnramifiedShintani.not_summable_shintaniRankTwo_boundary_one`,
  `Automorphic.UnramifiedShintani.tsum_shintaniRankTwo_one_one_half`,
  `Automorphic.UnramifiedShintani.tsum_shintaniRankTwo_ne_euler_product_half`

## References

- T. Shintani, *On an explicit formula for class-$1$ ``Whittaker functions'' on $\mathrm{GL}_n$ over
  $\mathfrak{P}$-adic fields*, Proc. Japan Acad. **52** (1976), 180–182.
- W. Casselman and J. Shalika, *The unramified principal series of $p$-adic groups. II. The
  Whittaker function*, Compositio Math. **41** (1980), 207–231.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. **103** (1981), 499–558, §2.
- D. Bump, *Automorphic Forms and Representations*, Cambridge Univ. Press, 1997, §3.8.
-/

@[expose] public section

open Finset

namespace Automorphic.UnramifiedShintani

/-! ### 1. Complete Homogeneous Symmetric Polynomials and Rank-2 Shintani Values -/

/-- Degree-`d` complete homogeneous symmetric polynomial $h_{n, d}(\alpha)$ in `n` complex Satake
parameters `α : Fin n → ℂ`, giving the unramified Shintani–Casselman–Shalika spherical Whittaker
value along the mirabolic ray $\mathrm{diag}(\varpi^d, 1, \dots, 1)$. -/
noncomputable def completeSymPoly : (n : ℕ) → ℕ → (Fin n → ℂ) → ℂ
  | 0, d, _ => if d = 0 then 1 else 0
  | n + 1, d, α =>
      ∑ k ∈ Finset.range (d + 1),
        α (Fin.last n) ^ k * completeSymPoly n (d - k) (α ∘ Fin.castSucc)

/-- Rank-`0` unfolding equation for `completeSymPoly`. -/
theorem completeSymPoly_zero_rank (d : ℕ) (α : Fin 0 → ℂ) :
    completeSymPoly 0 d α = if d = 0 then 1 else 0 := rfl

/-- Recursive step in rank `n + 1` for `completeSymPoly`. -/
theorem completeSymPoly_succ_rank (n d : ℕ) (α : Fin (n + 1) → ℂ) :
    completeSymPoly (n + 1) d α =
      ∑ k ∈ Finset.range (d + 1),
        α (Fin.last n) ^ k * completeSymPoly n (d - k) (α ∘ Fin.castSucc) := rfl

/-- Explicit rank-`2` Shintani–Schur character value
$S_d(\alpha_1, \alpha_2) = \sum_{k = 0}^d \alpha_1^k \alpha_2^{d - k}$ for unramified
$\mathrm{GL}_2$ Satake parameters $(\alpha_1, \alpha_2) \in \mathbb{C}^2$. -/
noncomputable def shintaniRankTwo (α₁ α₂ : ℂ) (d : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (d + 1), α₁ ^ k * α₂ ^ (d - k)

/-- Definitional unfolding of `shintaniRankTwo`. -/
theorem shintaniRankTwo_def (α₁ α₂ : ℂ) (d : ℕ) :
    shintaniRankTwo α₁ α₂ d = ∑ k ∈ Finset.range (d + 1), α₁ ^ k * α₂ ^ (d - k) := rfl

/-! ### 2. Algebraic, Weyl-Symmetry, Conjugation, and Norm Properties in Rank `n` -/

/-- Normalization at degree `0`: $h_{n, 0}(\alpha) = 1$ for every rank `n` and tuple `α`. -/
@[scoped simp]
theorem completeSymPoly_zero_deg (n : ℕ) (α : Fin n → ℂ) : completeSymPoly n 0 α = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [completeSymPoly_succ_rank, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.sub_zero,
      one_mul, ih]

/-- Pascal-type recurrence in the last Satake parameter:
$h_{n + 1, d + 1}(\alpha) = h_{n, d + 1}(\alpha_{< n}) + \alpha_n h_{n + 1, d}(\alpha)$. -/
theorem completeSymPoly_succ_deg_succ (n d : ℕ) (α : Fin (n + 1) → ℂ) :
    completeSymPoly (n + 1) (d + 1) α =
      completeSymPoly n (d + 1) (α ∘ Fin.castSucc) +
        α (Fin.last n) * completeSymPoly (n + 1) d α := by
  rw [completeSymPoly_succ_rank, Finset.sum_range_succ', pow_zero, Nat.sub_zero, one_mul, add_comm]
  congr 1
  rw [completeSymPoly_succ_rank, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ', Nat.succ_sub_succ_eq_sub, mul_assoc]

/-- Degree-`1` trace evaluation: $h_{n, 1}(\alpha) = \sum_{i = 0}^{n - 1} \alpha_i$. -/
theorem completeSymPoly_one_deg (n : ℕ) (α : Fin n → ℂ) :
    completeSymPoly n 1 α = ∑ i : Fin n, α i := by
  induction n with
  | zero => simp [completeSymPoly_zero_rank]
  | succ n ih =>
    rw [completeSymPoly_succ_deg_succ, completeSymPoly_zero_deg, mul_one, ih, Fin.sum_univ_castSucc]
    rfl

/-- Rank-`1` geometric evaluation: $h_{1, d}(\alpha) = \alpha_0^d$. -/
theorem completeSymPoly_one_rank (d : ℕ) (α : Fin 1 → ℂ) : completeSymPoly 1 d α = α 0 ^ d := by
  induction d with
  | zero => rw [completeSymPoly_zero_deg, pow_zero]
  | succ d ih =>
    rw [completeSymPoly_succ_deg_succ, completeSymPoly_zero_rank]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, ih]
    change α 0 * α 0 ^ d = α 0 ^ (d + 1)
    rw [pow_succ']

/-- Degree-`2` symmetric-square identity:
$2 h_{n, 2}(\alpha) = (\sum_i \alpha_i)^2 + \sum_i \alpha_i^2$. -/
theorem completeSymPoly_two_deg (n : ℕ) (α : Fin n → ℂ) :
    2 * completeSymPoly n 2 α = (∑ i : Fin n, α i) ^ 2 + ∑ i : Fin n, α i ^ 2 := by
  induction n with
  | zero => simp [completeSymPoly_zero_rank]
  | succ n ih =>
    rw [completeSymPoly_succ_deg_succ, completeSymPoly_one_deg]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have ih' := ih (α ∘ Fin.castSucc)
    simp only [Function.comp_apply] at ih' ⊢
    linear_combination ih'

/-- Homogeneity of degree `d`: scaling every Satake parameter by `c` scales $h_{n, d}$ by $c^d$. -/
theorem completeSymPoly_mul_left (n d : ℕ) (c : ℂ) (α : Fin n → ℂ) :
    completeSymPoly n d (fun i ↦ c * α i) = c ^ d * completeSymPoly n d α := by
  induction n generalizing d with
  | zero =>
    rw [completeSymPoly_zero_rank, completeSymPoly_zero_rank]
    by_cases hd : d = 0
    · subst hd
      simp
    · simp [hd]
  | succ n ih =>
    rw [completeSymPoly_succ_rank, completeSymPoly_succ_rank, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    change (c * α (Fin.last n)) ^ k * completeSymPoly n (d - k) (fun i ↦ c * α i.castSucc) = _
    rw [ih (d - k), mul_pow]
    calc
      c ^ k * α (Fin.last n) ^ k * (c ^ (d - k) * completeSymPoly n (d - k) (α ∘ Fin.castSucc))
        = (c ^ k * c ^ (d - k)) *
            (α (Fin.last n) ^ k * completeSymPoly n (d - k) (α ∘ Fin.castSucc)) := by ring
      _ = c ^ d * (α (Fin.last n) ^ k * completeSymPoly n (d - k) (α ∘ Fin.castSucc)) := by
          rw [← pow_add, Nat.add_sub_of_le hkle]

/-- Evaluation at the zero tuple: $h_{n, d}(0)$ equals $1$ at $d = 0$ and $0$ for $d \ge 1$. -/
theorem completeSymPoly_zero_tuple (n d : ℕ) :
    completeSymPoly n d 0 = if d = 0 then 1 else 0 := by
  have hz : (0 : Fin n → ℂ) = fun i ↦ (0 : ℂ) * (0 : Fin n → ℂ) i := by
    ext i
    simp
  rw [hz, completeSymPoly_mul_left]
  by_cases hd : d = 0
  · subst hd
    simp [completeSymPoly_zero_deg]
  · simp [hd, zero_pow hd]

/-- Compatibility of `completeSymPoly` with complex conjugation (`starRingEnd ℂ`). -/
theorem completeSymPoly_conj (n d : ℕ) (α : Fin n → ℂ) :
    completeSymPoly n d (fun i ↦ starRingEnd ℂ (α i)) =
      starRingEnd ℂ (completeSymPoly n d α) := by
  induction n generalizing d with
  | zero =>
    rw [completeSymPoly_zero_rank, completeSymPoly_zero_rank]
    by_cases hd : d = 0
    · subst hd
      simp
    · simp [hd]
  | succ n ih =>
    rw [completeSymPoly_succ_rank, completeSymPoly_succ_rank, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcomp : ((fun i ↦ starRingEnd ℂ (α i)) ∘ Fin.castSucc) =
        fun i ↦ starRingEnd ℂ ((α ∘ Fin.castSucc) i) := rfl
    rw [hcomp, ih (d - k) (α ∘ Fin.castSucc), map_mul, map_pow]

private lemma swap_castSucc_apply_last {m : ℕ} (i j : Fin m) :
    Equiv.swap (Fin.castSucc i) (Fin.castSucc j) (Fin.last m) = Fin.last m :=
  Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm

private lemma swap_castSucc_apply_castSucc {m : ℕ} (i j k : Fin m) :
    Equiv.swap (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc k) =
      Fin.castSucc (Equiv.swap i j k) := by
  by_cases hki : k = i
  · subst hki
    simp
  · by_cases hkj : k = j
    · subst hkj
      simp
    · have hci : Fin.castSucc k ≠ Fin.castSucc i := fun h ↦ hki (Fin.castSucc_injective m h)
      have hcj : Fin.castSucc k ≠ Fin.castSucc j := fun h ↦ hkj (Fin.castSucc_injective m h)
      rw [Equiv.swap_apply_of_ne_of_ne hci hcj, Equiv.swap_apply_of_ne_of_ne hki hkj]

private lemma swap_conj_three {X : Type*} [DecidableEq X] {u v w : X}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    Equiv.swap u w = Equiv.swap u v * Equiv.swap v w * Equiv.swap u v := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hxu : x = u
  · subst hxu
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left]
    exact (Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm).symm
  · by_cases hxv : x = v
    · subst hxv
      rw [Equiv.swap_apply_of_ne_of_ne huv.symm hvw, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne huv huw, Equiv.swap_apply_left]
    · by_cases hxw : x = w
      · subst hxw
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm]
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxw, Equiv.swap_apply_of_ne_of_ne hxu hxv]
        rw [Equiv.swap_apply_of_ne_of_ne hxv hxw, Equiv.swap_apply_of_ne_of_ne hxu hxv]

private lemma perm_fin_succ_succ_invariant {n : ℕ} {F : (Fin (n + 2) → ℂ) → ℂ}
    (hcast : ∀ (β : Fin (n + 2) → ℂ) (i j : Fin (n + 1)),
      F (β ∘ Equiv.swap (Fin.castSucc i) (Fin.castSucc j)) = F β)
    (hadj : ∀ β : Fin (n + 2) → ℂ,
      F (β ∘ Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1))) = F β)
    (α : Fin (n + 2) → ℂ) (σ : Equiv.Perm (Fin (n + 2))) :
    F (α ∘ σ) = F α := by
  have hlast_swap : ∀ (β : Fin (n + 2) → ℂ) (ix : Fin (n + 1)),
      F (β ∘ Equiv.swap (Fin.castSucc ix) (Fin.last (n + 1))) = F β := by
    intro β ix
    by_cases hix : ix = Fin.last n
    · subst hix
      exact hadj β
    · have huv : Fin.castSucc ix ≠ Fin.castSucc (Fin.last n) :=
        fun h ↦ hix (Fin.castSucc_injective (n + 1) h)
      have hvw : Fin.castSucc (Fin.last n) ≠ Fin.last (n + 1) := Fin.castSucc_ne_last (Fin.last n)
      have huw : Fin.castSucc ix ≠ Fin.last (n + 1) := Fin.castSucc_ne_last ix
      rw [swap_conj_three huv hvw huw]
      change F (((β ∘ Equiv.swap (Fin.castSucc ix) (Fin.castSucc (Fin.last n))) ∘
        Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1))) ∘
        Equiv.swap (Fin.castSucc ix) (Fin.castSucc (Fin.last n))) = F β
      rw [hcast _ ix (Fin.last n), hadj _, hcast β ix (Fin.last n)]
  have hsingle : ∀ (β : Fin (n + 2) → ℂ) (x y : Fin (n + 2)),
      x ≠ y → F (β ∘ Equiv.swap x y) = F β := by
    intro β x y hxy
    rcases Fin.eq_castSucc_or_eq_last x with ⟨ix, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last y with ⟨iy, rfl⟩ | rfl
      · exact hcast β ix iy
      · exact hlast_swap β ix
    · rcases Fin.eq_castSucc_or_eq_last y with ⟨iy, rfl⟩ | rfl
      · rw [Equiv.swap_comm]
        exact hlast_swap β iy
      · exact False.elim (hxy rfl)
  induction σ using Equiv.Perm.swap_induction_on generalizing α with
  | one =>
    change F α = F α
    rfl
  | swap_mul τ x y hxy ihτ =>
    change F ((α ∘ Equiv.swap x y) ∘ τ) = F α
    rw [ihτ (α ∘ Equiv.swap x y), hsingle α x y hxy]

private lemma completeSymPoly_succ_succ_deg_two_step (n d : ℕ) (γ : Fin (n + 2) → ℂ) :
    completeSymPoly (n + 2) (d + 2) γ =
      completeSymPoly n (d + 2) ((γ ∘ Fin.castSucc) ∘ Fin.castSucc) +
        (γ (Fin.castSucc (Fin.last n)) + γ (Fin.last (n + 1))) *
          completeSymPoly (n + 2) (d + 1) γ -
        (γ (Fin.castSucc (Fin.last n)) * γ (Fin.last (n + 1))) *
          completeSymPoly (n + 2) d γ := by
  have h1 := completeSymPoly_succ_deg_succ (n + 1) (d + 1) γ
  have h2 := completeSymPoly_succ_deg_succ n (d + 1) (γ ∘ Fin.castSucc)
  have h3 := completeSymPoly_succ_deg_succ (n + 1) d γ
  have hc : (γ ∘ Fin.castSucc) (Fin.last n) = γ (Fin.castSucc (Fin.last n)) := rfl
  rw [hc] at h2
  linear_combination h1 + h2 - γ (Fin.castSucc (Fin.last n)) * h3

private lemma completeSymPoly_swap_last_pair (n d : ℕ) (α β : Fin (n + 2) → ℂ)
    (h₀ : ∀ i : Fin n, α (Fin.castSucc (Fin.castSucc i)) = β (Fin.castSucc (Fin.castSucc i)))
    (hx : α (Fin.castSucc (Fin.last n)) = β (Fin.last (n + 1)))
    (hy : α (Fin.last (n + 1)) = β (Fin.castSucc (Fin.last n))) :
    completeSymPoly (n + 2) d α = completeSymPoly (n + 2) d β := by
  have hbase : ((α ∘ Fin.castSucc) ∘ Fin.castSucc) = ((β ∘ Fin.castSucc) ∘ Fin.castSucc) := by
    ext i
    exact h₀ i
  suffices hpair :
      completeSymPoly (n + 2) d α = completeSymPoly (n + 2) d β ∧
        completeSymPoly (n + 2) (d + 1) α = completeSymPoly (n + 2) (d + 1) β from hpair.1
  induction d with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [completeSymPoly_zero_deg, completeSymPoly_zero_deg]
    · rw [completeSymPoly_one_deg, completeSymPoly_one_deg]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rw [Finset.sum_congr rfl fun i _ ↦ h₀ i, hx, hy]
      ring
  | succ d ih =>
    refine ⟨ih.2, ?_⟩
    rw [completeSymPoly_succ_succ_deg_two_step, completeSymPoly_succ_succ_deg_two_step]
    rw [hbase, ih.1, ih.2, hx, hy]
    ring

/-- Full Weyl-group ($S_n$) permutation symmetry: for every `σ : Equiv.Perm (Fin n)`,
$h_{n, d}(\alpha \circ \sigma) = h_{n, d}(\alpha)$. -/
theorem completeSymPoly_comp_equiv (n d : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    completeSymPoly n d (α ∘ σ) = completeSymPoly n d α := by
  induction n generalizing d with
  | zero =>
    have hsub : α ∘ σ = α := by
      ext i
      exact Fin.elim0 i
    rw [hsub]
  | succ m ihm =>
    cases m with
    | zero =>
      rw [completeSymPoly_one_rank, completeSymPoly_one_rank]
      simp [Fin.eq_zero (σ 0)]
    | succ n =>
      refine perm_fin_succ_succ_invariant (F := completeSymPoly (n + 2) d) ?_ ?_ α σ
      · intro β i j
        rw [completeSymPoly_succ_rank, completeSymPoly_succ_rank]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hlast_eq : (β ∘ Equiv.swap (Fin.castSucc i) (Fin.castSucc j)) (Fin.last (n + 1)) =
            β (Fin.last (n + 1)) := by simp [Function.comp_apply, swap_castSucc_apply_last]
        have hcomp_eq : ((β ∘ Equiv.swap (Fin.castSucc i) (Fin.castSucc j)) ∘ Fin.castSucc) =
            (β ∘ Fin.castSucc) ∘ Equiv.swap i j := by
          ext r
          simp [Function.comp_apply, swap_castSucc_apply_castSucc]
        rw [hlast_eq, hcomp_eq, ihm (d - k) (β ∘ Fin.castSucc) (Equiv.swap i j)]
      · intro β
        refine completeSymPoly_swap_last_pair n d
          (β ∘ Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1))) β ?_ ?_ ?_
        · intro i
          simp only [Function.comp_apply]
          have h1 : Fin.castSucc (Fin.castSucc i) ≠ Fin.castSucc (Fin.last n) :=
            fun h ↦ Fin.castSucc_ne_last i (Fin.castSucc_injective (n + 1) h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 (Fin.castSucc_ne_last (Fin.castSucc i))]
        · simp [Function.comp_apply]
        · simp [Function.comp_apply]

private lemma completeSymPoly_ones_succ (m d : ℕ) :
    completeSymPoly (m + 1) d (fun _ ↦ 1) = (Nat.choose (d + m) d : ℂ) := by
  induction m generalizing d with
  | zero => rw [completeSymPoly_one_rank, one_pow, add_zero, Nat.choose_self, Nat.cast_one]
  | succ m ihm =>
    induction d with
    | zero => rw [completeSymPoly_zero_deg, zero_add, Nat.choose_zero_right, Nat.cast_one]
    | succ d ihd =>
      rw [completeSymPoly_succ_deg_succ, one_mul]
      change completeSymPoly (m + 1) (d + 1) (fun _ ↦ 1) + _ = _
      rw [ihm (d + 1), ihd, ← Nat.cast_add]
      congr 1
      have h1 : d + 1 + m = d + m + 1 := by omega
      have h2 : d + (m + 1) = d + m + 1 := by omega
      have h3 : d + 1 + (m + 1) = (d + m + 1) + 1 := by omega
      rw [h1, h2, h3, add_comm]
      exact (Nat.choose_succ_succ (d + m + 1) d).symm

/-- Stars-and-bars diagonal evaluation: when every Satake parameter equals `c`,
$h_{n, d}(c, \dots, c) = \binom{d + n - 1}{d} c^d$ for all `n, d : ℕ`. -/
theorem completeSymPoly_const (n d : ℕ) (c : ℂ) :
    completeSymPoly n d (fun _ ↦ c) = (Nat.choose (d + n - 1) d : ℂ) * c ^ d := by
  cases n with
  | zero =>
    rw [completeSymPoly_zero_rank]
    cases d with
    | zero => simp
    | succ _ => simp
  | succ m =>
    have hc : (fun _ : Fin (m + 1) ↦ c) = fun i ↦ c * (fun _ : Fin (m + 1) ↦ (1 : ℂ)) i := by
      ext i
      simp
    have hsub : d + (m + 1) - 1 = d + m := by omega
    rw [hc, completeSymPoly_mul_left, completeSymPoly_ones_succ, hsub, mul_comm]

private lemma norm_completeSymPoly_succ_le (m d : ℕ) {α : Fin (m + 1) → ℂ} {R : ℝ}
    (hα : ∀ i : Fin (m + 1), ‖α i‖ ≤ R) :
    ‖completeSymPoly (m + 1) d α‖ ≤ (Nat.choose (d + m) d : ℝ) * R ^ d := by
  have hR : 0 ≤ R := le_trans (norm_nonneg (α 0)) (hα 0)
  induction m generalizing d with
  | zero =>
    rw [completeSymPoly_one_rank, norm_pow, add_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg (α 0)) (hα 0) d
  | succ m ihm =>
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [completeSymPoly_succ_deg_succ]
      have hleft := ihm (d + 1) (fun i ↦ hα i.castSucc)
      have hright := mul_le_mul (hα (Fin.last (m + 1))) ihd (norm_nonneg _) hR
      have hchoose : Nat.choose (d + 1 + m) (d + 1) + Nat.choose (d + (m + 1)) d =
          Nat.choose (d + 1 + (m + 1)) (d + 1) := by
        have h1 : d + 1 + m = d + m + 1 := by omega
        have h2 : d + (m + 1) = d + m + 1 := by omega
        have h3 : d + 1 + (m + 1) = (d + m + 1) + 1 := by omega
        rw [h1, h2, h3, add_comm]
        exact (Nat.choose_succ_succ (d + m + 1) d).symm
      calc
        ‖completeSymPoly (m + 1) (d + 1) (α ∘ Fin.castSucc) +
            α (Fin.last (m + 1)) * completeSymPoly (m + 2) d α‖
          ≤ ‖completeSymPoly (m + 1) (d + 1) (α ∘ Fin.castSucc)‖ +
              ‖α (Fin.last (m + 1))‖ * ‖completeSymPoly (m + 2) d α‖ := by
            refine le_trans (norm_add_le _ _) ?_
            rw [norm_mul]
        _ ≤ (Nat.choose (d + 1 + m) (d + 1) : ℝ) * R ^ (d + 1) +
              R * ((Nat.choose (d + (m + 1)) d : ℝ) * R ^ d) := add_le_add hleft hright
        _ = (Nat.choose (d + 1 + (m + 1)) (d + 1) : ℝ) * R ^ (d + 1) := by
            rw [← hchoose, Nat.cast_add, pow_succ]
            ring

/-- Sharp stars-and-bars Ramanujan–Satake norm bound: if `‖α i‖ ≤ R` for every `i : Fin n`, then
`‖completeSymPoly n d α‖ ≤ Nat.choose (d + n - 1) d * R ^ d`. -/
theorem norm_completeSymPoly_le {n d : ℕ} {α : Fin n → ℂ} {R : ℝ}
    (hα : ∀ i : Fin n, ‖α i‖ ≤ R) :
    ‖completeSymPoly n d α‖ ≤ (Nat.choose (d + n - 1) d : ℝ) * R ^ d := by
  cases n with
  | zero =>
    rw [completeSymPoly_zero_rank]
    cases d with
    | zero => simp
    | succ _ => simp
  | succ m =>
    have hsub : d + (m + 1) - 1 = d + m := by omega
    rw [hsub]
    exact norm_completeSymPoly_succ_le m d hα

private lemma choose_stars_bars_succ_le_pow (m d : ℕ) :
    Nat.choose (d + m) d ≤ (d + 1) ^ (m + 1) := by
  induction m generalizing d with
  | zero =>
    rw [add_zero, Nat.choose_self, pow_one]
    omega
  | succ m ihm =>
    induction d with
    | zero => simp
    | succ d ihd =>
      have h3 : d + 1 + (m + 1) = (d + m + 1) + 1 := by omega
      have h2 : d + (m + 1) = d + m + 1 := by omega
      rw [h3, Nat.choose_succ_succ (d + m + 1) d]
      have hstep1 : Nat.choose (d + m + 1) d ≤ (d + 1) * (d + 2) ^ (m + 1) := by
        rw [← h2]
        refine le_trans ihd ?_
        rw [pow_succ']
        exact Nat.mul_le_mul_left (d + 1) (Nat.pow_le_pow_left (by omega) (m + 1))
      have hstep2 : Nat.choose (d + m + 1) (d + 1) ≤ (d + 2) ^ (m + 1) := by
        have h1 : d + m + 1 = d + 1 + m := by omega
        rw [h1]
        exact ihm (d + 1)
      calc
        Nat.choose (d + m + 1) d + Nat.choose (d + m + 1) (d + 1)
          ≤ (d + 1) * (d + 2) ^ (m + 1) + (d + 2) ^ (m + 1) := Nat.add_le_add hstep1 hstep2
        _ = (d + 2) ^ (m + 2) := by
            rw [pow_succ']
            ring

/-- Polynomial-growth Satake bound: for `0 ≤ R` and `∀ i, ‖α i‖ ≤ R`,
`‖completeSymPoly n d α‖ ≤ (d + 1) ^ n * R ^ d`. -/
theorem norm_completeSymPoly_le_pow {n d : ℕ} {α : Fin n → ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hα : ∀ i : Fin n, ‖α i‖ ≤ R) :
    ‖completeSymPoly n d α‖ ≤ (d + 1 : ℝ) ^ n * R ^ d := by
  refine le_trans (norm_completeSymPoly_le hα) (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR d))
  cases n with
  | zero =>
    cases d with
    | zero => simp
    | succ _ => simp
  | succ m =>
    have hsub : d + (m + 1) - 1 = d + m := by omega
    rw [hsub]
    exact_mod_cast choose_stars_bars_succ_le_pow m d

/-- Tempered Ramanujan–Satake bound on the unit circle: if `‖α i‖ = 1` for all `i : Fin n`,
then `‖completeSymPoly n d α‖ ≤ Nat.choose (d + n - 1) d`. -/
theorem norm_completeSymPoly_tempered_le {n d : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, ‖α i‖ = 1) :
    ‖completeSymPoly n d α‖ ≤ (Nat.choose (d + n - 1) d : ℝ) := by
  simpa using norm_completeSymPoly_le (d := d) (fun i ↦ le_of_eq (hα i))

/-! ### 3. Generating Function and Unramified `GL_n × GL_1` Cauchy–Rankin–Selberg Identity -/

/-- Nonvanishing of `1 - a` in `ℂ` whenever `‖a‖ < 1`. -/
theorem one_sub_ne_zero_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1) : 1 - a ≠ 0 := by
  intro hzero
  have hn : (1 : ℝ) = ‖a‖ := by simpa using congrArg norm (sub_eq_zero.mp hzero)
  linarith

private lemma completeSymPoly_succ_mul_pow_eq_sum (n d : ℕ) (α : Fin (n + 1) → ℂ) (X : ℂ) :
    completeSymPoly (n + 1) d α * X ^ d =
      ∑ k ∈ Finset.range (d + 1),
        (α (Fin.last n) * X) ^ k *
          (completeSymPoly n (d - k) (α ∘ Fin.castSucc) * X ^ (d - k)) := by
  rw [completeSymPoly_succ_rank, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  calc
    α (Fin.last n) ^ k * completeSymPoly n (d - k) (α ∘ Fin.castSucc) * X ^ d
      = α (Fin.last n) ^ k * completeSymPoly n (d - k) (α ∘ Fin.castSucc) *
          (X ^ k * X ^ (d - k)) := by rw [← pow_add, Nat.add_sub_of_le hkle]
    _ = (α (Fin.last n) * X) ^ k *
          (completeSymPoly n (d - k) (α ∘ Fin.castSucc) * X ^ (d - k)) := by
        rw [mul_pow]
        ring

/-- Absolute summability of the unramified $\mathrm{GL}_n$ Shintani generating series
$\sum_{d = 0}^\infty h_{n, d}(\alpha) X^d$ whenever `‖α i * X‖ < 1` for every `i : Fin n`. -/
theorem summable_norm_completeSymPoly_mul_pow {n : ℕ} {α : Fin n → ℂ} {X : ℂ}
    (hX : ∀ i : Fin n, ‖α i * X‖ < 1) :
    Summable (fun d : ℕ ↦ ‖completeSymPoly n d α * X ^ d‖) := by
  induction n with
  | zero =>
    refine summable_of_ne_finset_zero (s := {0}) fun d hd ↦ ?_
    simp [completeSymPoly_zero_rank, Finset.notMem_singleton.mp hd]
  | succ n ih =>
    have hgeom : ‖‖α (Fin.last n) * X‖‖ < 1 := by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hX (Fin.last n)
    have hf : Summable (fun k : ℕ ↦ ‖(α (Fin.last n) * X) ^ k‖) := by
      simpa only [norm_pow] using summable_geometric_of_norm_lt_one hgeom
    refine (summable_norm_sum_mul_range_of_summable_norm hf (ih fun i ↦ hX i.castSucc)).congr
      fun d ↦ congrArg norm (completeSymPoly_succ_mul_pow_eq_sum n d α X).symm

/-- Summability of $\sum_{d = 0}^\infty h_{n, d}(\alpha) X^d$ when `∀ i, ‖α i * X‖ < 1`. -/
theorem summable_completeSymPoly_mul_pow {n : ℕ} {α : Fin n → ℂ} {X : ℂ}
    (hX : ∀ i : Fin n, ‖α i * X‖ < 1) :
    Summable (fun d : ℕ ↦ completeSymPoly n d α * X ^ d) :=
  (summable_norm_completeSymPoly_mul_pow hX).of_norm

/-- Unramified $\mathrm{GL}_n$ Shintani–Cauchy generating identity: when `‖α i * X‖ < 1` for all
`i`, $\sum_{d = 0}^\infty h_{n, d}(\alpha) X^d = \prod_{i = 0}^{n - 1} (1 - \alpha_i X)^{-1}$. -/
theorem tsum_completeSymPoly_mul_pow {n : ℕ} {α : Fin n → ℂ} {X : ℂ}
    (hX : ∀ i : Fin n, ‖α i * X‖ < 1) :
    (∑' d : ℕ, completeSymPoly n d α * X ^ d) = ∏ i : Fin n, (1 - α i * X)⁻¹ := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero, tsum_eq_single 0]
    · simp
    · intro d hd
      simp [completeSymPoly_zero_rank, hd]
  | succ n ih =>
    have hgeom : ‖‖α (Fin.last n) * X‖‖ < 1 := by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hX (Fin.last n)
    have hf : Summable (fun k : ℕ ↦ ‖(α (Fin.last n) * X) ^ k‖) := by
      simpa only [norm_pow] using summable_geometric_of_norm_lt_one hgeom
    have hg := summable_norm_completeSymPoly_mul_pow (α := α ∘ Fin.castSucc) (fun i ↦ hX i.castSucc)
    simp_rw [completeSymPoly_succ_mul_pow_eq_sum]
    rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg]
    rw [tsum_geometric_of_norm_lt_one (hX (Fin.last n))]
    rw [ih (α := α ∘ Fin.castSucc) (fun i ↦ hX i.castSucc), Fin.prod_univ_castSucc, mul_comm]
    rfl

/-- Cleared-denominator Euler-factor identity
$(\prod_i (1 - \alpha_i X)) \sum_{d = 0}^\infty h_{n, d}(\alpha) X^d = 1$. -/
theorem prod_one_sub_mul_tsum_completeSymPoly {n : ℕ} {α : Fin n → ℂ} {X : ℂ}
    (hX : ∀ i : Fin n, ‖α i * X‖ < 1) :
    (∏ i : Fin n, (1 - α i * X)) * (∑' d : ℕ, completeSymPoly n d α * X ^ d) = 1 := by
  rw [tsum_completeSymPoly_mul_pow hX, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (one_sub_ne_zero_of_norm_lt_one (hX i))

/-- Summability of the twisted unramified $\mathrm{GL}_n \times \mathrm{GL}_1$ Rankin–Selberg series
$\sum_{d = 0}^\infty h_{n, d}(\alpha) \beta^d X^d$ when `∀ i, ‖α i * β * X‖ < 1`. -/
theorem summable_completeSymPoly_mul_gl1 {n : ℕ} {α : Fin n → ℂ} {β X : ℂ}
    (hX : ∀ i : Fin n, ‖α i * β * X‖ < 1) :
    Summable (fun d : ℕ ↦ completeSymPoly n d α * β ^ d * X ^ d) := by
  have hY : ∀ i : Fin n, ‖α i * (β * X)‖ < 1 := fun i ↦ by simpa [mul_assoc] using hX i
  refine (summable_completeSymPoly_mul_pow hY).congr fun d ↦ ?_
  rw [mul_pow, mul_assoc]

/-- Unramified $\mathrm{GL}_n \times \mathrm{GL}_1$ Cauchy–Rankin–Selberg Euler factor evaluation:
$\sum_{d = 0}^\infty h_{n, d}(\alpha) \beta^d X^d = \prod_i (1 - \alpha_i \beta X)^{-1}$. -/
theorem tsum_completeSymPoly_mul_gl1 {n : ℕ} {α : Fin n → ℂ} {β X : ℂ}
    (hX : ∀ i : Fin n, ‖α i * β * X‖ < 1) :
    (∑' d : ℕ, completeSymPoly n d α * β ^ d * X ^ d) =
      ∏ i : Fin n, (1 - α i * β * X)⁻¹ := by
  have hY : ∀ i : Fin n, ‖α i * (β * X)‖ < 1 := fun i ↦ by simpa [mul_assoc] using hX i
  have hcongr : (fun d : ℕ ↦ completeSymPoly n d α * β ^ d * X ^ d) =
      fun d : ℕ ↦ completeSymPoly n d α * (β * X) ^ d := by
    ext d
    rw [mul_pow, mul_assoc]
  rw [hcongr, tsum_completeSymPoly_mul_pow hY]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [mul_assoc]

/-- Negative-binomial power series identity deduced from diagonal `completeSymPoly`: for all `n`
and `‖c * X‖ < 1`, $\sum_{d = 0}^\infty \binom{d + n - 1}{d} c^d X^d = (1 - c X)^{-n}$. -/
theorem tsum_choose_mul_pow {n : ℕ} {c X : ℂ} (hX : ‖c * X‖ < 1) :
    (∑' d : ℕ, (Nat.choose (d + n - 1) d : ℂ) * c ^ d * X ^ d) = (1 - c * X)⁻¹ ^ n := by
  have htsum := tsum_completeSymPoly_mul_pow (α := fun _ : Fin n ↦ c) (fun _ ↦ hX)
  simp_rw [completeSymPoly_const] at htsum
  rw [htsum]
  simp

/-! ### 4. Rank-2 Shintani–Schur Formula, Divided Differences, and Hecke Multiplicativity -/

/-- Agreement of `completeSymPoly 2 d ![α₁, α₂]` with `shintaniRankTwo α₁ α₂ d`. -/
theorem completeSymPoly_two_eq_shintaniRankTwo (α₁ α₂ : ℂ) (d : ℕ) :
    completeSymPoly 2 d ![α₁, α₂] = shintaniRankTwo α₁ α₂ d := by
  rw [completeSymPoly_succ_rank, shintaniRankTwo_def]
  have h1 : (∑ k ∈ Finset.range (d + 1),
      ![α₁, α₂] (Fin.last 1) ^ k * completeSymPoly 1 (d - k) (![α₁, α₂] ∘ Fin.castSucc)) =
        ∑ k ∈ Finset.range (d + 1), α₂ ^ k * α₁ ^ (d - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [completeSymPoly_one_rank]
    rfl
  rw [h1, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : d + 1 - 1 - k = d - k := by omega
  have hsub2 : d - (d - k) = k := by omega
  rw [hsub1, hsub2, mul_comm]

/-- Degree-`0` evaluation $S_0(\alpha_1, \alpha_2) = 1$. -/
@[scoped simp]
theorem shintaniRankTwo_zero (α₁ α₂ : ℂ) : shintaniRankTwo α₁ α₂ 0 = 1 := by
  simp [shintaniRankTwo_def]

/-- Degree-`1` Hecke trace evaluation $S_1(\alpha_1, \alpha_2) = \alpha_1 + \alpha_2$. -/
theorem shintaniRankTwo_one (α₁ α₂ : ℂ) : shintaniRankTwo α₁ α₂ 1 = α₁ + α₂ := by
  rw [shintaniRankTwo_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  ring

/-- Degree-`2` symmetric-square evaluation
$S_2(\alpha_1, \alpha_2) = \alpha_1^2 + \alpha_1 \alpha_2 + \alpha_2^2$. -/
theorem shintaniRankTwo_two (α₁ α₂ : ℂ) :
    shintaniRankTwo α₁ α₂ 2 = α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2 := by
  rw [shintaniRankTwo_def]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  ring

/-- Weyl transposition symmetry $S_d(\alpha_1, \alpha_2) = S_d(\alpha_2, \alpha_1)$. -/
theorem shintaniRankTwo_comm (α₁ α₂ : ℂ) (d : ℕ) :
    shintaniRankTwo α₁ α₂ d = shintaniRankTwo α₂ α₁ d := by
  rw [shintaniRankTwo_def, shintaniRankTwo_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : d + 1 - 1 - k = d - k := by omega
  have hsub2 : d - (d - k) = k := by omega
  rw [hsub1, hsub2, mul_comm]

/-- Homogeneity $S_d(c \alpha_1, c \alpha_2) = c^d S_d(\alpha_1, \alpha_2)$. -/
theorem shintaniRankTwo_mul_left (c α₁ α₂ : ℂ) (d : ℕ) :
    shintaniRankTwo (c * α₁) (c * α₂) d = c ^ d * shintaniRankTwo α₁ α₂ d := by
  rw [← completeSymPoly_two_eq_shintaniRankTwo, ← completeSymPoly_two_eq_shintaniRankTwo]
  have hvec : (![c * α₁, c * α₂] : Fin 2 → ℂ) = fun i ↦ c * ![α₁, α₂] i := by
    ext i
    fin_cases i
    · rfl
    · rfl
  rw [hvec, completeSymPoly_mul_left]

/-- Complex conjugation compatibility for `shintaniRankTwo`. -/
theorem shintaniRankTwo_conj (α₁ α₂ : ℂ) (d : ℕ) :
    shintaniRankTwo (starRingEnd ℂ α₁) (starRingEnd ℂ α₂) d =
      starRingEnd ℂ (shintaniRankTwo α₁ α₂ d) := by
  rw [shintaniRankTwo_def, shintaniRankTwo_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, map_pow]

/-- Upper step recurrence
$S_{d + 1}(\alpha_1, \alpha_2) = \alpha_1^{d + 1} + \alpha_2 S_d(\alpha_1, \alpha_2)$. -/
theorem shintaniRankTwo_succ (α₁ α₂ : ℂ) (d : ℕ) :
    shintaniRankTwo α₁ α₂ (d + 1) = α₁ ^ (d + 1) + α₂ * shintaniRankTwo α₁ α₂ d := by
  rw [shintaniRankTwo_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
  congr 1
  rw [shintaniRankTwo_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : d + 1 - k = d - k + 1 := by omega
  rw [hsub, pow_succ]
  ring

/-- Lower step recurrence
$S_{d + 1}(\alpha_1, \alpha_2) = \alpha_1 S_d(\alpha_1, \alpha_2) + \alpha_2^{d + 1}$. -/
theorem shintaniRankTwo_succ' (α₁ α₂ : ℂ) (d : ℕ) :
    shintaniRankTwo α₁ α₂ (d + 1) = α₁ * shintaniRankTwo α₁ α₂ d + α₂ ^ (d + 1) := by
  rw [shintaniRankTwo_comm α₁ α₂ (d + 1), shintaniRankTwo_succ, shintaniRankTwo_comm α₂ α₁ d]
  ring

/-- Divided-difference identity
$(\alpha_1 - \alpha_2) S_d(\alpha_1, \alpha_2) = \alpha_1^{d + 1} - \alpha_2^{d + 1}$. -/
theorem sub_mul_shintaniRankTwo (α₁ α₂ : ℂ) (d : ℕ) :
    (α₁ - α₂) * shintaniRankTwo α₁ α₂ d = α₁ ^ (d + 1) - α₂ ^ (d + 1) := by
  linear_combination shintaniRankTwo_succ α₁ α₂ d - shintaniRankTwo_succ' α₁ α₂ d

/-- Regular semisimple Weyl character formula
$S_d(\alpha_1, \alpha_2) = (\alpha_1^{d + 1} - \alpha_2^{d + 1}) / (\alpha_1 - \alpha_2)$ when
`α₁ ≠ α₂`. -/
theorem shintaniRankTwo_eq_div_of_ne {α₁ α₂ : ℂ} (h : α₁ ≠ α₂) (d : ℕ) :
    shintaniRankTwo α₁ α₂ d = (α₁ ^ (d + 1) - α₂ ^ (d + 1)) / (α₁ - α₂) := by
  rw [eq_div_iff (sub_ne_zero.mpr h), mul_comm]
  exact sub_mul_shintaniRankTwo α₁ α₂ d

/-- Degenerate diagonal evaluation $S_d(\alpha, \alpha) = (d + 1) \alpha^d$. -/
theorem shintaniRankTwo_self (α : ℂ) (d : ℕ) :
    shintaniRankTwo α α d = (d + 1 : ℂ) * α ^ d := by
  rw [shintaniRankTwo_def]
  have hconst : ∀ k ∈ Finset.range (d + 1), α ^ k * α ^ (d - k) = α ^ d := fun k hk ↦ by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rfl

/-- Norm bound `‖shintaniRankTwo α₁ α₂ d‖ ≤ (d + 1) * R ^ d` when `‖α₁‖ ≤ R` and `‖α₂‖ ≤ R`. -/
theorem norm_shintaniRankTwo_le {α₁ α₂ : ℂ} {R : ℝ} (h₁ : ‖α₁‖ ≤ R) (h₂ : ‖α₂‖ ≤ R) (d : ℕ) :
    ‖shintaniRankTwo α₁ α₂ d‖ ≤ (d + 1 : ℝ) * R ^ d := by
  rw [← completeSymPoly_two_eq_shintaniRankTwo]
  have hα : ∀ i : Fin 2, ‖(![α₁, α₂] : Fin 2 → ℂ) i‖ ≤ R := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  have hb := norm_completeSymPoly_le (d := d) hα
  have h1 : d + 2 - 1 = d + 1 := by omega
  rw [h1, Nat.choose_succ_self_right] at hb
  push_cast at hb
  exact hb

/-- Deligne–Ramanujan unit-circle bound: if `‖α₁‖ = 1` and `‖α₂‖ = 1`, then
`‖shintaniRankTwo α₁ α₂ d‖ ≤ d + 1`. -/
theorem norm_shintaniRankTwo_tempered_le {α₁ α₂ : ℂ} (h₁ : ‖α₁‖ = 1) (h₂ : ‖α₂‖ = 1) (d : ℕ) :
    ‖shintaniRankTwo α₁ α₂ d‖ ≤ d + 1 := by
  simpa using norm_shintaniRankTwo_le (le_of_eq h₁) (le_of_eq h₂) d

/-- Three-term $\mathrm{GL}_2$ Hecke recursion for `1 ≤ d`:
$S_1(\alpha_1, \alpha_2) S_d(\alpha_1, \alpha_2) =
S_{d + 1}(\alpha_1, \alpha_2) + \alpha_1 \alpha_2 S_{d - 1}(\alpha_1, \alpha_2)$. -/
theorem shintaniRankTwo_one_mul (α₁ α₂ : ℂ) {d : ℕ} (hd : 1 ≤ d) :
    shintaniRankTwo α₁ α₂ 1 * shintaniRankTwo α₁ α₂ d =
      shintaniRankTwo α₁ α₂ (d + 1) + α₁ * α₂ * shintaniRankTwo α₁ α₂ (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub, shintaniRankTwo_one]
  linear_combination α₂ * shintaniRankTwo_succ' α₁ α₂ m - shintaniRankTwo_succ' α₁ α₂ (m + 1)

/-- Bilinear shift identity for rank-`2` Shintani values: $S_{j + 1} S_{m + 1} =
S_{j + m + 2} + \alpha_1 \alpha_2 S_j S_m$. -/
theorem shintaniRankTwo_succ_mul_succ (α₁ α₂ : ℂ) (j m : ℕ) :
    shintaniRankTwo α₁ α₂ (j + 1) * shintaniRankTwo α₁ α₂ (m + 1) =
      shintaniRankTwo α₁ α₂ (j + m + 2) +
        α₁ * α₂ * shintaniRankTwo α₁ α₂ j * shintaniRankTwo α₁ α₂ m := by
  induction j with
  | zero => simpa using shintaniRankTwo_one_mul α₁ α₂ (Nat.le_add_left 1 m)
  | succ j ih =>
    have hj := shintaniRankTwo_succ α₁ α₂ (j + 1)
    have hm := shintaniRankTwo_succ α₁ α₂ m
    have hjm := shintaniRankTwo_succ α₁ α₂ (j + m + 2)
    have hj0 := shintaniRankTwo_succ α₁ α₂ j
    have hpow : α₁ ^ (j + 2) * α₁ ^ (m + 1) = α₁ ^ (j + m + 3) := by
      rw [← pow_add]
      congr 1
      omega
    have hidx : j + 1 + m + 2 = j + m + 3 := by omega
    rw [hidx]
    calc
      shintaniRankTwo α₁ α₂ (j + 2) * shintaniRankTwo α₁ α₂ (m + 1)
        = α₁ ^ (j + 2) * (α₁ ^ (m + 1) + α₂ * shintaniRankTwo α₁ α₂ m) +
            α₂ * (shintaniRankTwo α₁ α₂ (j + m + 2) +
              α₁ * α₂ * shintaniRankTwo α₁ α₂ j * shintaniRankTwo α₁ α₂ m) := by
          rw [hj, add_mul, mul_assoc α₂, ih, hm]
      _ = (α₁ ^ (j + m + 3) + α₂ * shintaniRankTwo α₁ α₂ (j + m + 2)) +
            α₁ * α₂ * (α₁ ^ (j + 1) + α₂ * shintaniRankTwo α₁ α₂ j) *
              shintaniRankTwo α₁ α₂ m := by
          rw [← hpow, pow_succ α₁ (j + 1)]
          ring
      _ = shintaniRankTwo α₁ α₂ (j + m + 3) +
            α₁ * α₂ * shintaniRankTwo α₁ α₂ (j + 1) * shintaniRankTwo α₁ α₂ m := by
          rw [← hjm, ← hj0]

/-- Full $\mathrm{GL}_2$ Clebsch–Gordan / Hecke prime-power product formula:
$S_a(\alpha_1, \alpha_2) S_b(\alpha_1, \alpha_2) =
\sum_{r = 0}^{\min(a, b)} (\alpha_1 \alpha_2)^r S_{a + b - 2 r}(\alpha_1, \alpha_2)$. -/
theorem shintaniRankTwo_mul_shintaniRankTwo (α₁ α₂ : ℂ) (a b : ℕ) :
    shintaniRankTwo α₁ α₂ a * shintaniRankTwo α₁ α₂ b =
      ∑ r ∈ Finset.range (min a b + 1),
        (α₁ * α₂) ^ r * shintaniRankTwo α₁ α₂ (a + b - 2 * r) := by
  induction a generalizing b with
  | zero => simp
  | succ a iha =>
    cases b with
    | zero => simp
    | succ m =>
      rw [Nat.add_min_add_right a m 1, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero]
      have htop : a + 1 + (m + 1) = a + m + 2 := by omega
      rw [htop, add_comm _ (shintaniRankTwo α₁ α₂ (a + m + 2))]
      rw [shintaniRankTwo_succ_mul_succ, mul_assoc (α₁ * α₂), iha m]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsub : a + m + 2 - 2 * (r + 1) = a + m - 2 * r := by omega
      rw [hsub, pow_succ']
      ring

/-! ### 5. Unramified `GL_2 × GL_2` Ramanujan–Rankin–Selberg Cauchy Identity -/

private lemma norm_pair_mul_lt_one {α₁ α₂ β₁ β₂ X : ℂ}
    (hX : max ‖α₁‖ ‖α₂‖ * max ‖β₁‖ ‖β₂‖ * ‖X‖ < 1) :
    ‖α₁ * β₁ * X‖ < 1 ∧ ‖α₁ * β₂ * X‖ < 1 ∧ ‖α₂ * β₁ * X‖ < 1 ∧ ‖α₂ * β₂ * X‖ < 1 := by
  have hM1 : 0 ≤ max ‖α₁‖ ‖α₂‖ := le_trans (norm_nonneg α₁) (le_max_left _ _)
  have hb (a b : ℂ) (ha : ‖a‖ ≤ max ‖α₁‖ ‖α₂‖) (hb' : ‖b‖ ≤ max ‖β₁‖ ‖β₂‖) :
      ‖a * b * X‖ < 1 := by
    rw [norm_mul, norm_mul]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (mul_le_mul ha hb' (norm_nonneg b) hM1) (norm_nonneg X)) hX
  exact ⟨hb α₁ β₁ (le_max_left _ _) (le_max_left _ _),
    hb α₁ β₂ (le_max_left _ _) (le_max_right _ _),
    hb α₂ β₁ (le_max_right _ _) (le_max_left _ _),
    hb α₂ β₂ (le_max_right _ _) (le_max_right _ _)⟩

/-- Nonvanishing of the central-character factor `1 - α₁ * α₂ * β₁ * β₂ * X ^ 2` when
`max ‖α₁‖ ‖α₂‖ * max ‖β₁‖ ‖β₂‖ * ‖X‖ < 1`. -/
theorem one_sub_central_ne_zero_of_norm_lt_one {α₁ α₂ β₁ β₂ X : ℂ}
    (hX : max ‖α₁‖ ‖α₂‖ * max ‖β₁‖ ‖β₂‖ * ‖X‖ < 1) :
    1 - α₁ * α₂ * β₁ * β₂ * X ^ 2 ≠ 0 := by
  obtain ⟨h11, _, _, h22⟩ := norm_pair_mul_lt_one hX
  refine one_sub_ne_zero_of_norm_lt_one ?_
  have heq : α₁ * α₂ * β₁ * β₂ * X ^ 2 = (α₁ * β₁ * X) * (α₂ * β₂ * X) := by ring
  rw [heq, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (le_of_lt h22)) h11

private noncomputable def gl2CauchyCoeff (α₁ α₂ β₁ β₂ : ℂ) (d : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (d + 1),
    shintaniRankTwo α₁ α₂ k * shintaniRankTwo α₁ α₂ (d - k) * (β₁ ^ k * β₂ ^ (d - k))

private lemma gl2CauchyCoeff_zero (α₁ α₂ β₁ β₂ : ℂ) : gl2CauchyCoeff α₁ α₂ β₁ β₂ 0 = 1 := by
  simp [gl2CauchyCoeff]

private lemma gl2CauchyCoeff_one (α₁ α₂ β₁ β₂ : ℂ) :
    gl2CauchyCoeff α₁ α₂ β₁ β₂ 1 = shintaniRankTwo α₁ α₂ 1 * shintaniRankTwo β₁ β₂ 1 := by
  rw [gl2CauchyCoeff, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  rw [shintaniRankTwo_zero, shintaniRankTwo_one, shintaniRankTwo_one]
  ring

private lemma gl2CauchyCoeff_add_two (α₁ α₂ β₁ β₂ : ℂ) (d : ℕ) :
    gl2CauchyCoeff α₁ α₂ β₁ β₂ (d + 2) =
      shintaniRankTwo α₁ α₂ (d + 2) * shintaniRankTwo β₁ β₂ (d + 2) +
        α₁ * α₂ * β₁ * β₂ * gl2CauchyCoeff α₁ α₂ β₁ β₂ d := by
  rw [gl2CauchyCoeff, Finset.sum_range_succ _ (d + 2), Finset.sum_range_succ' _ (d + 1)]
  simp only [Nat.sub_self, shintaniRankTwo_zero, mul_one, one_mul, pow_zero, Nat.sub_zero]
  have hmid :
      ∑ j ∈ Finset.range (d + 1),
          shintaniRankTwo α₁ α₂ (j + 1) * shintaniRankTwo α₁ α₂ (d + 2 - (j + 1)) *
            (β₁ ^ (j + 1) * β₂ ^ (d + 2 - (j + 1))) =
        (∑ j ∈ Finset.range (d + 1),
            shintaniRankTwo α₁ α₂ (d + 2) * (β₁ ^ (j + 1) * β₂ ^ (d + 2 - (j + 1)))) +
          α₁ * α₂ * β₁ * β₂ * gl2CauchyCoeff α₁ α₂ β₁ β₂ d := by
    rw [gl2CauchyCoeff, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : d + 2 - (j + 1) = d - j + 1 := by omega
    have hidx : j + (d - j) + 2 = d + 2 := by omega
    rw [hsub, shintaniRankTwo_succ_mul_succ α₁ α₂ j (d - j), hidx]
    rw [pow_succ β₁ j, pow_succ β₂ (d - j)]
    ring
  have hfull_beta : shintaniRankTwo β₁ β₂ (d + 2) = β₂ ^ (d + 2) +
      (∑ j ∈ Finset.range (d + 1), β₁ ^ (j + 1) * β₂ ^ (d + 2 - (j + 1))) + β₁ ^ (d + 2) := by
    rw [shintaniRankTwo_def, Finset.sum_range_succ _ (d + 2), Finset.sum_range_succ' _ (d + 1)]
    simp only [Nat.sub_self, pow_zero, mul_one, one_mul, Nat.sub_zero]
    ring
  rw [hmid, ← Finset.mul_sum, hfull_beta]
  ring

private lemma summable_norm_gl2CauchyCoeff_and_tsum {α₁ α₂ β₁ β₂ X : ℂ}
    (hX : max ‖α₁‖ ‖α₂‖ * max ‖β₁‖ ‖β₂‖ * ‖X‖ < 1) :
    Summable (fun d : ℕ ↦ ‖gl2CauchyCoeff α₁ α₂ β₁ β₂ d * X ^ d‖) ∧
      (∑' d : ℕ, gl2CauchyCoeff α₁ α₂ β₁ β₂ d * X ^ d) =
        (1 - α₁ * β₁ * X)⁻¹ * (1 - α₁ * β₂ * X)⁻¹ *
          (1 - α₂ * β₁ * X)⁻¹ * (1 - α₂ * β₂ * X)⁻¹ := by
  obtain ⟨h11, h12, h21, h22⟩ := norm_pair_mul_lt_one hX
  have hY (b : ℂ) (h1 : ‖α₁ * b * X‖ < 1) (h2 : ‖α₂ * b * X‖ < 1) :
      ∀ i : Fin 2, ‖(![α₁, α₂] : Fin 2 → ℂ) i * (b * X)‖ < 1 := by
    intro i
    fin_cases i
    · simpa [mul_assoc] using h1
    · simpa [mul_assoc] using h2
  have hY1 := hY β₁ h11 h21
  have hY2 := hY β₂ h12 h22
  have hf_norm : Summable (fun j : ℕ ↦ ‖shintaniRankTwo α₁ α₂ j * (β₁ * X) ^ j‖) := by
    simpa only [completeSymPoly_two_eq_shintaniRankTwo] using
      summable_norm_completeSymPoly_mul_pow hY1
  have hg_norm : Summable (fun k : ℕ ↦ ‖shintaniRankTwo α₁ α₂ k * (β₂ * X) ^ k‖) := by
    simpa only [completeSymPoly_two_eq_shintaniRankTwo] using
      summable_norm_completeSymPoly_mul_pow hY2
  have htsum_pair (b : ℂ) (hYb : ∀ i : Fin 2, ‖(![α₁, α₂] : Fin 2 → ℂ) i * (b * X)‖ < 1) :
      (∑' j : ℕ, shintaniRankTwo α₁ α₂ j * (b * X) ^ j) =
        (1 - α₁ * b * X)⁻¹ * (1 - α₂ * b * X)⁻¹ := by
    have ht := tsum_completeSymPoly_mul_pow hYb
    simp only [completeSymPoly_two_eq_shintaniRankTwo, Fin.prod_univ_two] at ht
    simpa [mul_assoc] using ht
  have hterm : (fun d : ℕ ↦ gl2CauchyCoeff α₁ α₂ β₁ β₂ d * X ^ d) = fun d : ℕ ↦
      ∑ k ∈ Finset.range (d + 1), (shintaniRankTwo α₁ α₂ k * (β₁ * X) ^ k) *
        (shintaniRankTwo α₁ α₂ (d - k) * (β₂ * X) ^ (d - k)) := by
    ext d
    rw [gl2CauchyCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show X ^ d = X ^ k * X ^ (d - k) by rw [← pow_add, Nat.add_sub_of_le hkle]]
    rw [mul_pow, mul_pow]
    ring
  refine ⟨(summable_norm_sum_mul_range_of_summable_norm hf_norm hg_norm).congr
    fun d ↦ congrArg norm (congrFun hterm.symm d), ?_⟩
  rw [hterm, ← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm]
  rw [htsum_pair β₁ hY1, htsum_pair β₂ hY2]
  ring

private lemma gl2CauchyCoeff_shift_diff (α₁ α₂ β₁ β₂ X : ℂ) (d : ℕ) :
    shintaniRankTwo α₁ α₂ (d + 2) * shintaniRankTwo β₁ β₂ (d + 2) * X ^ (d + 2) =
      gl2CauchyCoeff α₁ α₂ β₁ β₂ (d + 2) * X ^ (d + 2) -
        (α₁ * α₂ * β₁ * β₂ * X ^ 2) * (gl2CauchyCoeff α₁ α₂ β₁ β₂ d * X ^ d) := by
  have hrec := gl2CauchyCoeff_add_two α₁ α₂ β₁ β₂ d
  have hpow : X ^ (d + 2) = X ^ d * X ^ 2 := by ring
  linear_combination -X ^ (d + 2) * hrec +
    α₁ * α₂ * β₁ * β₂ * gl2CauchyCoeff α₁ α₂ β₁ β₂ d * hpow

/-- Absolute summability of the unramified $\mathrm{GL}_2 \times \mathrm{GL}_2$ Whittaker
Rankin–Selberg series whenever `max ‖α₁‖ ‖α₂‖ * max ‖β₁‖ ‖β₂‖ * ‖X‖ < 1`. -/
theorem summable_norm_shintaniRankTwo_mul_pow {α₁ α₂ β₁ β₂ X : ℂ}
    (hX : max ‖α₁‖ ‖α₂‖ * max ‖β₁‖ ‖β₂‖ * ‖X‖ < 1) :
    Summable (fun d : ℕ ↦ ‖shintaniRankTwo α₁ α₂ d * shintaniRankTwo β₁ β₂ d * X ^ d‖) := by
  have hC := (summable_norm_gl2CauchyCoeff_and_tsum hX).1
  have hC_shift : Summable (fun d : ℕ ↦ ‖gl2CauchyCoeff α₁ α₂ β₁ β₂ (d + 2) * X ^ (d + 2)‖) :=
    (summable_nat_add_iff 2).mpr hC
  refine (summable_nat_add_iff 2).mp (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun d ↦ ?_) (hC_shift.add (hC.mul_left ‖α₁ * α₂ * β₁ * β₂ * X ^ 2‖)))
  rw [gl2CauchyCoeff_shift_diff]
  refine le_trans (norm_sub_le _ _) ?_
  gcongr
  exact norm_mul_le _ _

/-- Summability of $\sum_{d = 0}^\infty S_d(\alpha_1, \alpha_2) S_d(\beta_1, \beta_2) X^d$ when
`max ‖α₁‖ ‖α₂‖ * max ‖β₁‖ ‖β₂‖ * ‖X‖ < 1`. -/
theorem summable_shintaniRankTwo_mul_pow {α₁ α₂ β₁ β₂ X : ℂ}
    (hX : max ‖α₁‖ ‖α₂‖ * max ‖β₁‖ ‖β₂‖ * ‖X‖ < 1) :
    Summable (fun d : ℕ ↦ shintaniRankTwo α₁ α₂ d * shintaniRankTwo β₁ β₂ d * X ^ d) :=
  (summable_norm_shintaniRankTwo_mul_pow hX).of_norm

/-- Exact unramified $\mathrm{GL}_2 \times \mathrm{GL}_2$ Ramanujan–Rankin–Selberg Cauchy evaluation
(Bump Proposition 3.8.1): for `max ‖α₁‖ ‖α₂‖ * max ‖β₁‖ ‖β₂‖ * ‖X‖ < 1`,
$\sum_{d = 0}^\infty S_d(\alpha_1, \alpha_2) S_d(\beta_1, \beta_2) X^d =
(1 - \alpha_1 \alpha_2 \beta_1 \beta_2 X^2) \prod_{i, j = 1}^2 (1 - \alpha_i \beta_j X)^{-1}$. -/
theorem tsum_shintaniRankTwo_mul_pow {α₁ α₂ β₁ β₂ X : ℂ}
    (hX : max ‖α₁‖ ‖α₂‖ * max ‖β₁‖ ‖β₂‖ * ‖X‖ < 1) :
    (∑' d : ℕ, shintaniRankTwo α₁ α₂ d * shintaniRankTwo β₁ β₂ d * X ^ d) =
      (1 - α₁ * α₂ * β₁ * β₂ * X ^ 2) *
        ((1 - α₁ * β₁ * X)⁻¹ * (1 - α₁ * β₂ * X)⁻¹ *
          (1 - α₂ * β₁ * X)⁻¹ * (1 - α₂ * β₂ * X)⁻¹) := by
  obtain ⟨hC_norm, hC_tsum⟩ := summable_norm_gl2CauchyCoeff_and_tsum hX
  have hC := hC_norm.of_norm
  have hC_shift : Summable (fun d : ℕ ↦ gl2CauchyCoeff α₁ α₂ β₁ β₂ (d + 2) * X ^ (d + 2)) :=
    (summable_nat_add_iff 2).mpr hC
  have hsplit_S := (summable_shintaniRankTwo_mul_pow hX).sum_add_tsum_nat_add 2
  have hsplit_C := hC.sum_add_tsum_nat_add 2
  have hrange2 : (∑ i ∈ Finset.range 2,
      shintaniRankTwo α₁ α₂ i * shintaniRankTwo β₁ β₂ i * X ^ i) =
        ∑ i ∈ Finset.range 2, gl2CauchyCoeff α₁ α₂ β₁ β₂ i * X ^ i := by
    rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    simp [gl2CauchyCoeff_zero, gl2CauchyCoeff_one]
  rw [← hsplit_S, hrange2]
  simp_rw [gl2CauchyCoeff_shift_diff]
  rw [hC_shift.tsum_sub (hC.mul_left _), tsum_mul_left, ← hC_tsum]
  linear_combination hsplit_C

/-- Eisenstein-normalized local $\mathrm{GL}_2 \times \mathrm{GL}_2$ degree-`4` Rankin–Selberg
identity: multiplying the Shintani Cauchy series by `(1 - α₁ * α₂ * β₁ * β₂ * X ^ 2)⁻¹` yields
the four-factor inverse Euler product. -/
theorem inv_central_mul_tsum_shintaniRankTwo {α₁ α₂ β₁ β₂ X : ℂ}
    (hX : max ‖α₁‖ ‖α₂‖ * max ‖β₁‖ ‖β₂‖ * ‖X‖ < 1) :
    (1 - α₁ * α₂ * β₁ * β₂ * X ^ 2)⁻¹ *
        (∑' d : ℕ, shintaniRankTwo α₁ α₂ d * shintaniRankTwo β₁ β₂ d * X ^ d) =
      (1 - α₁ * β₁ * X)⁻¹ * (1 - α₁ * β₂ * X)⁻¹ *
        (1 - α₂ * β₁ * X)⁻¹ * (1 - α₂ * β₂ * X)⁻¹ := by
  rw [tsum_shintaniRankTwo_mul_pow hX, ← mul_assoc]
  rw [inv_mul_cancel₀ (one_sub_central_ne_zero_of_norm_lt_one hX), one_mul]

/-- Cleared-denominator polynomial form of the $\mathrm{GL}_2 \times \mathrm{GL}_2$
Ramanujan–Rankin–Selberg identity. -/
theorem euler_poly_mul_tsum_shintaniRankTwo {α₁ α₂ β₁ β₂ X : ℂ}
    (hX : max ‖α₁‖ ‖α₂‖ * max ‖β₁‖ ‖β₂‖ * ‖X‖ < 1) :
    (1 - α₁ * β₁ * X) * (1 - α₁ * β₂ * X) * (1 - α₂ * β₁ * X) * (1 - α₂ * β₂ * X) *
        (∑' d : ℕ, shintaniRankTwo α₁ α₂ d * shintaniRankTwo β₁ β₂ d * X ^ d) =
      1 - α₁ * α₂ * β₁ * β₂ * X ^ 2 := by
  obtain ⟨h11, h12, h21, h22⟩ := norm_pair_mul_lt_one hX
  rw [tsum_shintaniRankTwo_mul_pow hX]
  calc
    (1 - α₁ * β₁ * X) * (1 - α₁ * β₂ * X) * (1 - α₂ * β₁ * X) * (1 - α₂ * β₂ * X) *
        ((1 - α₁ * α₂ * β₁ * β₂ * X ^ 2) * ((1 - α₁ * β₁ * X)⁻¹ * (1 - α₁ * β₂ * X)⁻¹ *
          (1 - α₂ * β₁ * X)⁻¹ * (1 - α₂ * β₂ * X)⁻¹))
      = (1 - α₁ * α₂ * β₁ * β₂ * X ^ 2) * (((1 - α₁ * β₁ * X) * (1 - α₁ * β₁ * X)⁻¹) *
          ((1 - α₁ * β₂ * X) * (1 - α₁ * β₂ * X)⁻¹) *
          ((1 - α₂ * β₁ * X) * (1 - α₂ * β₁ * X)⁻¹) *
          ((1 - α₂ * β₂ * X) * (1 - α₂ * β₂ * X)⁻¹)) := by ring
    _ = 1 - α₁ * α₂ * β₁ * β₂ * X ^ 2 := by
        rw [mul_inv_cancel₀ (one_sub_ne_zero_of_norm_lt_one h11)]
        rw [mul_inv_cancel₀ (one_sub_ne_zero_of_norm_lt_one h12)]
        rw [mul_inv_cancel₀ (one_sub_ne_zero_of_norm_lt_one h21)]
        rw [mul_inv_cancel₀ (one_sub_ne_zero_of_norm_lt_one h22)]
        ring

/-- Self-contragredient tempered specialization of $\mathrm{GL}_2 \times \mathrm{GL}_2$
Rankin–Selberg: when `‖α₁‖ = 1`, `‖α₂‖ = 1`, and `‖X‖ < 1`, the normalized $|S_d|^2$ series splits
off $(1 - X)^{-2}$. -/
theorem tsum_shintaniRankTwo_norm_sq_tempered {α₁ α₂ X : ℂ}
    (h₁ : ‖α₁‖ = 1) (h₂ : ‖α₂‖ = 1) (hX : ‖X‖ < 1) :
    (1 - X ^ 2)⁻¹ * (∑' d : ℕ, (‖shintaniRankTwo α₁ α₂ d‖ : ℂ) ^ 2 * X ^ d) =
      (1 - X)⁻¹ ^ 2 *
        (1 - α₁ * starRingEnd ℂ α₂ * X)⁻¹ * (1 - α₂ * starRingEnd ℂ α₁ * X)⁻¹ := by
  have hrad : max ‖α₁‖ ‖α₂‖ * max ‖starRingEnd ℂ α₁‖ ‖starRingEnd ℂ α₂‖ * ‖X‖ < 1 := by
    simp [h₁, h₂, hX]
  have hmul₁ : α₁ * starRingEnd ℂ α₁ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h₁]
    norm_num
  have hmul₂ : α₂ * starRingEnd ℂ α₂ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h₂]
    norm_num
  have hinv := inv_central_mul_tsum_shintaniRankTwo hrad
  have hcent : α₁ * α₂ * starRingEnd ℂ α₁ * starRingEnd ℂ α₂ * X ^ 2 = X ^ 2 := by
    linear_combination (α₂ * starRingEnd ℂ α₂ * X ^ 2) * hmul₁ + X ^ 2 * hmul₂
  have hterm : (fun d : ℕ ↦
      shintaniRankTwo α₁ α₂ d * shintaniRankTwo (starRingEnd ℂ α₁) (starRingEnd ℂ α₂) d * X ^ d) =
        fun d : ℕ ↦ (‖shintaniRankTwo α₁ α₂ d‖ : ℂ) ^ 2 * X ^ d := by
    ext d
    rw [shintaniRankTwo_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [hcent, hterm, hmul₁, hmul₂] at hinv
  simp only [one_mul] at hinv
  rw [hinv]
  ring

/-- Closed-form sum $\sum_{d = 0}^\infty (d + 1)^2 Z^d = (1 + Z) (1 - Z)^{-3}$ for `‖Z‖ < 1`. -/
theorem tsum_sq_succ_mul_pow {Z : ℂ} (hZ : ‖Z‖ < 1) :
    (∑' d : ℕ, (d + 1 : ℂ) ^ 2 * Z ^ d) = (1 + Z) * (1 - Z)⁻¹ ^ 3 := by
  have hmain := tsum_shintaniRankTwo_mul_pow (α₁ := 1) (α₂ := 1) (β₁ := 1) (β₂ := 1)
    (by simpa using hZ)
  simp_rw [shintaniRankTwo_self, one_pow, mul_one, ← sq] at hmain
  rw [hmain]
  simp only [one_mul]
  rw [show 1 - Z ^ 2 = (1 + Z) * (1 - Z) by ring]
  calc
    (1 + Z) * (1 - Z) * ((1 - Z)⁻¹ ^ 2 * (1 - Z)⁻¹ * (1 - Z)⁻¹)
      = (1 + Z) * ((1 - Z) * (1 - Z)⁻¹) * (1 - Z)⁻¹ ^ 3 := by ring
    _ = (1 + Z) * (1 - Z)⁻¹ ^ 3 := by
        rw [mul_inv_cancel₀ (one_sub_ne_zero_of_norm_lt_one hZ), mul_one]

/-! ### 6. Concrete Tempered Unit-Circle Satake Evaluations and `GL_1 × GL_1` Specialization -/

/-- Divisor-count evaluation at `(1, 1)`: $S_d(1, 1) = d + 1$. -/
theorem shintaniRankTwo_one_one (d : ℕ) : shintaniRankTwo 1 1 d = d + 1 := by
  rw [shintaniRankTwo_self, one_pow, mul_one]

private lemma norm_pair_unit_mul_lt {a b X : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hX : ‖X‖ < 1) :
    ∀ i : Fin 2, ‖(![a, b] : Fin 2 → ℂ) i * X‖ < 1 := by
  intro i
  fin_cases i
  · simpa [norm_mul, ha] using hX
  · simpa [norm_mul, hb] using hX

/-- Generating function at `(1, 1)`: for `‖X‖ < 1`,
$\sum_{d = 0}^\infty (d + 1) X^d = (1 - X)^{-2}$. -/
theorem tsum_shintaniRankTwo_one_one {X : ℂ} (hX : ‖X‖ < 1) :
    (∑' d : ℕ, (d + 1 : ℂ) * X ^ d) = (1 - X)⁻¹ ^ 2 := by
  have ht := tsum_completeSymPoly_mul_pow (norm_pair_unit_mul_lt norm_one norm_one hX)
  simp only [completeSymPoly_two_eq_shintaniRankTwo, shintaniRankTwo_one_one,
    Fin.prod_univ_two] at ht
  simpa [sq] using ht

/-- Even-degree Shintani value for the quadratic tempered pair `(1, -1)`: $S_{2 m}(1, -1) = 1$. -/
theorem shintaniRankTwo_one_neg_one_even (m : ℕ) : shintaniRankTwo 1 (-1) (2 * m) = 1 := by
  rw [shintaniRankTwo_eq_div_of_ne (by norm_num), one_pow, pow_add (-1 : ℂ) (2 * m) 1,
    pow_mul (-1 : ℂ) 2 m]
  norm_num

/-- Odd-degree vanishing for the quadratic tempered pair `(1, -1)`: $S_{2 m + 1}(1, -1) = 0$. -/
theorem shintaniRankTwo_one_neg_one_odd (m : ℕ) : shintaniRankTwo 1 (-1) (2 * m + 1) = 0 := by
  rw [shintaniRankTwo_eq_div_of_ne (by norm_num), show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
    one_pow, pow_mul (-1 : ℂ) 2 (m + 1)]
  norm_num

/-- Generating function for `(1, -1)`: for `‖X‖ < 1`,
$\sum_{d = 0}^\infty S_d(1, -1) X^d = (1 - X^2)^{-1}$. -/
theorem tsum_shintaniRankTwo_one_neg_one {X : ℂ} (hX : ‖X‖ < 1) :
    (∑' d : ℕ, shintaniRankTwo 1 (-1) d * X ^ d) = (1 - X ^ 2)⁻¹ := by
  have ht := tsum_completeSymPoly_mul_pow
    (norm_pair_unit_mul_lt (a := 1) (b := -1) norm_one (by rw [norm_neg, norm_one]) hX)
  simp only [completeSymPoly_two_eq_shintaniRankTwo, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at ht
  rw [ht, ← mul_inv]
  congr 1
  ring

/-- Odd-degree vanishing for the purely imaginary dihedral pair `(I, -I)`:
$S_{2 m + 1}(i, -i) = 0$. -/
theorem shintaniRankTwo_I_neg_I_odd (m : ℕ) :
    shintaniRankTwo Complex.I (-Complex.I) (2 * m + 1) = 0 := by
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hsub := sub_mul_shintaniRankTwo Complex.I (-Complex.I) (2 * m + 1)
  rw [show Complex.I - -Complex.I = 2 * Complex.I by ring] at hsub
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul Complex.I 2 (m + 1),
    pow_mul (-Complex.I) 2 (m + 1), neg_sq, Complex.I_sq, sub_self] at hsub
  exact (mul_eq_zero.mp hsub).resolve_left h2I

/-- Even-degree alternating evaluation for `(I, -I)`: $S_{2 m}(i, -i) = (-1)^m$. -/
theorem shintaniRankTwo_I_neg_I_even (m : ℕ) :
    shintaniRankTwo Complex.I (-Complex.I) (2 * m) = (-1 : ℂ) ^ m := by
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hsub := sub_mul_shintaniRankTwo Complex.I (-Complex.I) (2 * m)
  rw [show Complex.I - -Complex.I = 2 * Complex.I by ring] at hsub
  have hrhs : Complex.I ^ (2 * m + 1) - (-Complex.I) ^ (2 * m + 1) =
      (2 * Complex.I) * (-1 : ℂ) ^ m := by
    rw [pow_succ Complex.I (2 * m), pow_succ (-Complex.I) (2 * m)]
    rw [pow_mul Complex.I 2 m, pow_mul (-Complex.I) 2 m, neg_sq, Complex.I_sq]
    ring
  rw [hrhs] at hsub
  exact mul_left_cancel₀ h2I hsub

/-- Generating function for `(I, -I)`: for `‖X‖ < 1`,
$\sum_{d = 0}^\infty S_d(i, -i) X^d = (1 + X^2)^{-1}$. -/
theorem tsum_shintaniRankTwo_I_neg_I {X : ℂ} (hX : ‖X‖ < 1) :
    (∑' d : ℕ, shintaniRankTwo Complex.I (-Complex.I) d * X ^ d) = (1 + X ^ 2)⁻¹ := by
  have ht := tsum_completeSymPoly_mul_pow
    (norm_pair_unit_mul_lt (a := Complex.I) (b := -Complex.I)
      Complex.norm_I (by rw [norm_neg, Complex.norm_I]) hX)
  simp only [completeSymPoly_two_eq_shintaniRankTwo, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at ht
  rw [ht, ← mul_inv]
  congr 1
  linear_combination -X ^ 2 * Complex.I_sq

/-- Self-Rankin–Selberg evaluation at `(I, -I)`: for `‖X‖ < 1`,
$\sum_{d = 0}^\infty S_d(i, -i)^2 X^d = (1 - X^2)^{-1}$. -/
theorem tsum_rankinSelberg_I_neg_I_self {X : ℂ} (hX : ‖X‖ < 1) :
    (∑' d : ℕ, shintaniRankTwo Complex.I (-Complex.I) d *
        shintaniRankTwo Complex.I (-Complex.I) d * X ^ d) = (1 - X ^ 2)⁻¹ := by
  have hrad : max ‖Complex.I‖ ‖-Complex.I‖ * max ‖Complex.I‖ ‖-Complex.I‖ * ‖X‖ < 1 := by
    simpa [Complex.norm_I] using hX
  rw [tsum_shintaniRankTwo_mul_pow hrad]
  have hI2 : Complex.I * Complex.I = -1 := by simp
  rw [show Complex.I * -Complex.I * Complex.I * -Complex.I * X ^ 2 = X ^ 2 by
    linear_combination (Complex.I * Complex.I - 1) * X ^ 2 * hI2]
  rw [show 1 - Complex.I * Complex.I * X = 1 + X by linear_combination -X * hI2]
  rw [show 1 - Complex.I * -Complex.I * X = 1 - X by linear_combination X * hI2]
  rw [show 1 - -Complex.I * Complex.I * X = 1 - X by linear_combination X * hI2]
  rw [show 1 - -Complex.I * -Complex.I * X = 1 + X by linear_combination -X * hI2]
  have hn_minus : 1 - X ≠ 0 := one_sub_ne_zero_of_norm_lt_one hX
  have hn_plus : 1 + X ≠ 0 := by
    simpa [sub_neg_eq_add] using one_sub_ne_zero_of_norm_lt_one (a := -X) (by simpa using hX)
  rw [show 1 - X ^ 2 = (1 + X) * (1 - X) by ring]
  calc
    (1 + X) * (1 - X) * ((1 + X)⁻¹ * (1 - X)⁻¹ * (1 - X)⁻¹ * (1 + X)⁻¹)
      = ((1 + X) * (1 + X)⁻¹) * ((1 - X) * (1 - X)⁻¹) * ((1 + X)⁻¹ * (1 - X)⁻¹) := by ring
    _ = ((1 + X) * (1 - X))⁻¹ := by
        rw [mul_inv_cancel₀ hn_plus, mul_inv_cancel₀ hn_minus, one_mul, one_mul, ← mul_inv]

/-- Summability of the $\mathrm{GL}_1 \times \mathrm{GL}_1$ Shintani geometric series when
`‖α * β * X‖ < 1`. -/
theorem summable_completeSymPoly_gl1_mul_gl1 {α β X : ℂ} (hX : ‖α * β * X‖ < 1) :
    Summable (fun d : ℕ ↦ completeSymPoly 1 d ![α] * completeSymPoly 1 d ![β] * X ^ d) := by
  refine (summable_geometric_of_norm_lt_one hX).congr fun d ↦ ?_
  rw [completeSymPoly_one_rank, completeSymPoly_one_rank]
  simp only [Matrix.cons_val_zero]
  rw [mul_pow, mul_pow]

/-- Exact $\mathrm{GL}_1 \times \mathrm{GL}_1$ geometric evaluation
$\sum_{d = 0}^\infty h_{1, d}(\alpha) h_{1, d}(\beta) X^d = (1 - \alpha \beta X)^{-1}$. -/
theorem tsum_completeSymPoly_gl1_mul_gl1 {α β X : ℂ} (hX : ‖α * β * X‖ < 1) :
    (∑' d : ℕ, completeSymPoly 1 d ![α] * completeSymPoly 1 d ![β] * X ^ d) =
      (1 - α * β * X)⁻¹ := by
  have hterm : (fun d : ℕ ↦ completeSymPoly 1 d ![α] * completeSymPoly 1 d ![β] * X ^ d) =
      fun d : ℕ ↦ (α * β * X) ^ d := by
    ext d
    rw [completeSymPoly_one_rank, completeSymPoly_one_rank]
    simp only [Matrix.cons_val_zero]
    rw [mul_pow, mul_pow]
  rw [hterm]
  exact tsum_geometric_of_norm_lt_one hX

/-! ### 7. Boundary Divergence and Non-Triviality of the Central-Character Factor -/

/-- Boundary divergence at `α = 1`, `X = 1`: $\sum_{d = 0}^\infty h_{1, d}(1) \cdot 1^d$ is not
summable in `ℂ`. -/
theorem not_summable_completeSymPoly_boundary_one :
    ¬ Summable (fun d : ℕ ↦ completeSymPoly 1 d ![1] * (1 : ℂ) ^ d) := by
  intro hsum
  have hconst : (fun d : ℕ ↦ completeSymPoly 1 d ![1] * (1 : ℂ) ^ d) = fun _ : ℕ ↦ (1 : ℂ) := by
    ext d
    rw [completeSymPoly_one_rank]
    simp
  rw [hconst] at hsum
  exact one_ne_zero
    (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℂ))) hsum.tendsto_atTop_zero)

/-- Boundary divergence at `α₁ = β₁ = 1`, `α₂ = β₂ = 0`, `X = 1` (`‖α₁ * β₁ * X‖ = 1`):
$\sum_{d = 0}^\infty S_d(1, 0)^2 \cdot 1^d$ is not summable in `ℂ`. -/
theorem not_summable_shintaniRankTwo_boundary_one :
    ¬ Summable (fun d : ℕ ↦ shintaniRankTwo 1 0 d * shintaniRankTwo 1 0 d * (1 : ℂ) ^ d) := by
  intro hsum
  have hs10 : ∀ d : ℕ, shintaniRankTwo 1 0 d = 1 := fun d ↦ by
    simpa using sub_mul_shintaniRankTwo 1 0 d
  have hconst :
      (fun d : ℕ ↦ shintaniRankTwo 1 0 d * shintaniRankTwo 1 0 d * (1 : ℂ) ^ d) =
        fun _ : ℕ ↦ (1 : ℂ) := by
    ext d
    simp [hs10 d]
  rw [hconst] at hsum
  exact one_ne_zero
    (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℂ))) hsum.tendsto_atTop_zero)

/-- Boundary divergence on the tempered diagonal `α = β = (1, 1)` at `X = 1`:
$\sum_{d = 0}^\infty S_d(1, 1)^2 \cdot 1^d$ is not summable in `ℂ`. -/
theorem not_summable_shintaniRankTwo_one_one_boundary :
    ¬ Summable (fun d : ℕ ↦ shintaniRankTwo 1 1 d * shintaniRankTwo 1 1 d * (1 : ℂ) ^ d) := by
  intro hsum
  have htend := (Complex.continuous_re.tendsto 0).comp hsum.tendsto_atTop_zero
  simp only [Complex.zero_re] at htend
  have hge_one : ∀ d : ℕ,
      (1 : ℝ) ≤ (shintaniRankTwo 1 1 d * shintaniRankTwo 1 1 d * (1 : ℂ) ^ d).re := by
    intro d
    rw [shintaniRankTwo_one_one, one_pow, mul_one]
    have hc : (d + 1 : ℂ) = ((d + 1 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  linarith [ge_of_tendsto htend (Filter.Eventually.of_forall hge_one)]

/-- Concrete evaluation at `α = β = (1, 1)` and `X = 1 / 2`:
$\sum_{d = 0}^\infty S_d(1, 1)^2 (1 / 2)^d = 12$. -/
theorem tsum_shintaniRankTwo_one_one_half :
    (∑' d : ℕ, shintaniRankTwo 1 1 d * shintaniRankTwo 1 1 d * (1 / 2 : ℂ) ^ d) = 12 := by
  have hsq := tsum_sq_succ_mul_pow (Z := (1 / 2 : ℂ)) (by norm_num)
  simp_rw [shintaniRankTwo_one_one, ← sq]
  rw [hsq]
  norm_num

/-- Degree-`4` local Euler factor value at `α = β = (1, 1)` and `X = 1 / 2`:
$\prod_{i, j = 1}^2 (1 - 1 / 2)^{-1} = 16$. -/
theorem euler_product_one_one_half :
    (1 - (1 / 2 : ℂ))⁻¹ * (1 - (1 / 2 : ℂ))⁻¹ *
        (1 - (1 / 2 : ℂ))⁻¹ * (1 - (1 / 2 : ℂ))⁻¹ = 16 := by norm_num

/-- Restoration of the exact Euler factor `16` after multiplying the unnormalized Whittaker sum
`12` by `(1 - (1 / 2) ^ 2)⁻¹ = 4 / 3`. -/
theorem inv_central_mul_tsum_one_one_half :
    (1 - (1 / 2 : ℂ) ^ 2)⁻¹ *
        (∑' d : ℕ, shintaniRankTwo 1 1 d * shintaniRankTwo 1 1 d * (1 / 2 : ℂ) ^ d) = 16 := by
  rw [tsum_shintaniRankTwo_one_one_half]
  norm_num

/-- Sharpness witness proving that the central-character factor `(1 - α₁ * α₂ * β₁ * β₂ * X ^ 2)`
cannot be omitted when `α₁ * α₂ * β₁ * β₂ * X ^ 2 ≠ 0`: at `α = β = (1, 1)` and `X = 1 / 2`,
the unnormalized Whittaker sum equals `12` whereas the degree-`4` Euler product equals `16`. -/
theorem tsum_shintaniRankTwo_ne_euler_product_half :
    (∑' d : ℕ, shintaniRankTwo 1 1 d * shintaniRankTwo 1 1 d * (1 / 2 : ℂ) ^ d) ≠
      (1 - (1 / 2 : ℂ))⁻¹ * (1 - (1 / 2 : ℂ))⁻¹ *
        (1 - (1 / 2 : ℂ))⁻¹ * (1 - (1 / 2 : ℂ))⁻¹ := by
  rw [tsum_shintaniRankTwo_one_one_half, euler_product_one_one_half]
  norm_num

end Automorphic.UnramifiedShintani
