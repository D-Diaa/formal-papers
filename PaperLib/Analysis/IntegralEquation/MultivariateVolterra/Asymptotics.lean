module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Set.Card
public import TauCeti.Topology.Order.DecreasingRearrangement

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Singular-Value Asymptotics and Weak Tractability for Multivariate Volterra Operators

This module develops the spectral counting asymptotics, decreasing-rearrangement inversion,
Stirling prefactor scaling, and non-asymptotic $\ell^2$-tail weak-tractability bounds for the
half-integer singular values of the $d$-dimensional tensor-product Volterra integration operator on
$L^2([0, 1]^d)$.

For the 1D Volterra operator $(Vf)(x) = \int_0^x f(t)\,\mathrm{d}t$, the singular values are
`MeasureTheory.halfShiftInv k = ((k + 1 / 2) * π)⁻¹` ($k \in \mathbb{N}$); in dimension $d$, the
singular values of the $d$-fold tensor product are `MeasureTheory.halfShiftSingular d k =
(π ^ d * ∏ i, (k i + 1 / 2))⁻¹` ($k \in \mathbb{N}^d$).

## Main declarations

- `MeasureTheory.halfShiftAtom`, `MeasureTheory.halfShiftInv`, `MeasureTheory.halfIntProd`,
  `MeasureTheory.halfShiftSingular`, `MeasureTheory.halfIntCount`,
  `MeasureTheory.halfIntStrictCount`: core definitions with `_def`/`_apply` and positivity/bound
  APIs (`halfIntProd_pos`, `halfShiftSingular_pos`, `halfShiftSingular_le`,
  `finite_setOf_halfIntProd_le`, `tendsto_halfShiftSingular_cofinite`).
- `MeasureTheory.halfIntCount_isEquivalent`, `MeasureTheory.halfIntStrictCount_isEquivalent`:
  hyperbolic divisor-counting asymptotics $N_d(T), N_d^<(T) \sim T (\log T)^{d - 1} / (d - 1)!$
  for all $d \ge 1$.
- `MeasureTheory.decreasingRearrangement_halfShiftSingular_isEquivalent`,
  `MeasureTheory.decreasingRearrangement_halfShiftSingular_atTop_degree`: asymptotic inversion to
  `TauCeti.decreasingRearrangement`, yielding $s_{j-1} \sim ((d - 1)!\,\pi^d)^{-1} (\log j)^{d-1}/j$
  and asymptotic decay degree $1$.
- `MeasureTheory.inv_factorial_mul_pi_pow_isEquivalent`,
  `MeasureTheory.inv_factorial_mul_pi_pow_isTheta`: Stirling scaling of the leading singular-value
  prefactor $((d - 1)!\,\pi^d)^{-1}$ as $d \to \infty$.
- `MeasureTheory.summable_halfShiftInv_sq`, `MeasureTheory.tsum_halfShiftInv_sq_le`,
  `MeasureTheory.summable_halfShiftSingular_sq`, `MeasureTheory.tsum_halfShiftSingular_sq_le`,
  `MeasureTheory.decreasingRearrangement_halfShiftSingular_sq_mul_le`,
  `MeasureTheory.halfShiftSingular_superlevel_le`: Hilbert–Schmidt $\ell^2$-tail bound $(5 / 9)^d$
  and uniform weak-tractability superlevel bound $(n + 1) \le (5 / 9)^d / \varepsilon^2$.
- Concrete 1D and 2D witness evaluations and strict decay checks
  (`halfIntCount_one_two`, `halfIntCount_two_one`, `halfShiftSingular_one_zero`,
  `decreasingRearrangement_halfShiftSingular_one`,
  `decreasingRearrangement_halfShiftSingular_one_strictAnti`,
  `decreasingRearrangement_halfShiftSingular_two_zero`).
-/

@[expose] public section

open Filter Finset Set
open scoped Asymptotics Nat Real Topology

namespace MeasureTheory

/-! ### 1. Half-Shifted Atoms, Singular Values, and Counting Functions -/

section BasicDefs

/-- The $k$-th half-integer singular-frequency atom $(k + \tfrac{1}{2})\pi$ ($k \in \mathbb{N}$). -/
noncomputable def halfShiftAtom (k : ℕ) : ℝ :=
  ((k : ℝ) + 1 / 2) * π

/-- Function-level definitional equation for `MeasureTheory.halfShiftAtom`. -/
theorem halfShiftAtom_def : halfShiftAtom = fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * π := rfl

/-- Pointwise evaluation equation for `MeasureTheory.halfShiftAtom`. -/
theorem halfShiftAtom_apply (k : ℕ) : halfShiftAtom k = ((k : ℝ) + 1 / 2) * π := rfl

/-- Positivity of `halfShiftAtom k`. -/
theorem halfShiftAtom_pos (k : ℕ) : 0 < halfShiftAtom k := by
  rw [halfShiftAtom_apply]; positivity

/-- Nonnegativity of `halfShiftAtom k`. -/
theorem halfShiftAtom_nonneg (k : ℕ) : 0 ≤ halfShiftAtom k := (halfShiftAtom_pos k).le

@[simp]
theorem halfShiftAtom_ne_zero (k : ℕ) : halfShiftAtom k ≠ 0 := (halfShiftAtom_pos k).ne'

/-- Lower bound `π / 2 ≤ halfShiftAtom k`. -/
theorem pi_div_two_le_halfShiftAtom (k : ℕ) : π / 2 ≤ halfShiftAtom k := by
  rw [halfShiftAtom_apply]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [Real.pi_pos]

/-- Strict monotonicity of `halfShiftAtom`. -/
theorem strictMono_halfShiftAtom : StrictMono halfShiftAtom := fun a b hab ↦ by
  rw [halfShiftAtom_apply, halfShiftAtom_apply]
  have hab' : (a : ℝ) < b := Nat.cast_lt.mpr hab
  nlinarith [Real.pi_pos]

/-- The $k$-th 1D Volterra singular value $((k + \tfrac{1}{2})\pi)^{-1}$. -/
noncomputable def halfShiftInv (k : ℕ) : ℝ := (halfShiftAtom k)⁻¹

/-- Function-level definitional equation for `MeasureTheory.halfShiftInv`. -/
theorem halfShiftInv_def : halfShiftInv = fun k : ℕ ↦ (halfShiftAtom k)⁻¹ := rfl

/-- Pointwise evaluation equation for `MeasureTheory.halfShiftInv`. -/
theorem halfShiftInv_apply (k : ℕ) : halfShiftInv k = (halfShiftAtom k)⁻¹ := rfl

/-- Positivity of `halfShiftInv k`. -/
theorem halfShiftInv_pos (k : ℕ) : 0 < halfShiftInv k := inv_pos.mpr (halfShiftAtom_pos k)

/-- Nonnegativity of `halfShiftInv k`. -/
theorem halfShiftInv_nonneg (k : ℕ) : 0 ≤ halfShiftInv k := (halfShiftInv_pos k).le

@[simp]
theorem halfShiftInv_ne_zero (k : ℕ) : halfShiftInv k ≠ 0 := (halfShiftInv_pos k).ne'

/-- Upper bound `halfShiftInv k ≤ 2 / π`. -/
theorem halfShiftInv_le (k : ℕ) : halfShiftInv k ≤ 2 / π := by
  rw [halfShiftInv_apply, show (2 : ℝ) / π = (π / 2)⁻¹ by field_simp]
  exact inv_anti₀ (by positivity) (pi_div_two_le_halfShiftAtom k)

/-- Strict antitonicity of `halfShiftInv`. -/
theorem strictAnti_halfShiftInv : StrictAnti halfShiftInv := fun a _ hab ↦
  inv_strictAnti₀ (halfShiftAtom_pos a) (strictMono_halfShiftAtom hab)

/-- The $d$-dimensional half-integer lattice product $\prod_{i=0}^{d-1} (k_i + \tfrac{1}{2})$. -/
noncomputable def halfIntProd (d : ℕ) (k : Fin d → ℕ) : ℝ :=
  ∏ i, ((k i : ℝ) + 1 / 2)

/-- Function-level definitional equation for `MeasureTheory.halfIntProd`. -/
theorem halfIntProd_def (d : ℕ) : halfIntProd d = fun k : Fin d → ℕ ↦ ∏ i, ((k i : ℝ) + 1 / 2) :=
  rfl

/-- Pointwise evaluation equation for `MeasureTheory.halfIntProd`. -/
theorem halfIntProd_apply (d : ℕ) (k : Fin d → ℕ) :
    halfIntProd d k = ∏ i, ((k i : ℝ) + 1 / 2) := rfl

@[simp, grind =]
theorem halfIntProd_zero (k : Fin 0 → ℕ) : halfIntProd 0 k = 1 := by simp [halfIntProd_apply]

/-- Successor-dimension factorization `halfIntProd (d + 1) (Fin.cons m k)`. -/
theorem halfIntProd_cons (d m : ℕ) (k : Fin d → ℕ) :
    halfIntProd (d + 1) (Fin.cons m k) = ((m : ℝ) + 1 / 2) * halfIntProd d k := by
  simp [halfIntProd_apply, Fin.prod_univ_succ]

/-- Positivity of `halfIntProd d k`. -/
theorem halfIntProd_pos (d : ℕ) (k : Fin d → ℕ) : 0 < halfIntProd d k := by
  rw [halfIntProd_apply]; exact Finset.prod_pos fun i _ ↦ by positivity

/-- Nonnegativity of `halfIntProd d k`. -/
theorem halfIntProd_nonneg (d : ℕ) (k : Fin d → ℕ) : 0 ≤ halfIntProd d k :=
  (halfIntProd_pos d k).le

@[simp]
theorem halfIntProd_ne_zero (d : ℕ) (k : Fin d → ℕ) : halfIntProd d k ≠ 0 :=
  (halfIntProd_pos d k).ne'

/-- Lower bound `(1 / 2 : ℝ) ^ d ≤ halfIntProd d k`. -/
theorem half_pow_le_halfIntProd (d : ℕ) (k : Fin d → ℕ) : (1 / 2 : ℝ) ^ d ≤ halfIntProd d k := by
  rw [halfIntProd_apply]
  calc
    (1 / 2 : ℝ) ^ d = ∏ _i : Fin d, (1 / 2 : ℝ) := by simp
    _ ≤ ∏ i : Fin d, ((k i : ℝ) + 1 / 2) := by
      gcongr with i
      linarith [Nat.cast_nonneg (α := ℝ) (k i)]

/-- Coordinate bound from `halfIntProd d k ≤ T`. -/
private theorem coord_le_of_halfIntProd_le {d : ℕ} {k : Fin d → ℕ} {T : ℝ}
    (hk : halfIntProd d k ≤ T) (i : Fin d) : ((k i : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (d - 1) ≤ T := by
  have hcard : (Finset.univ.erase i).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hprod_rest : (1 / 2 : ℝ) ^ (d - 1) ≤ ∏ j ∈ Finset.univ.erase i, ((k j : ℝ) + 1 / 2) := by
    calc
      (1 / 2 : ℝ) ^ (d - 1) = ∏ _j ∈ Finset.univ.erase i, (1 / 2 : ℝ) := by
        rw [Finset.prod_const, hcard]
      _ ≤ ∏ j ∈ Finset.univ.erase i, ((k j : ℝ) + 1 / 2) := by
        gcongr with j
        linarith [Nat.cast_nonneg (α := ℝ) (k j)]
  have hprod : ((k i : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (d - 1) ≤ halfIntProd d k := by
    rw [halfIntProd_apply, ← Finset.mul_prod_erase Finset.univ (fun j ↦ (k j : ℝ) + 1 / 2)
      (Finset.mem_univ i)]
    exact mul_le_mul_of_nonneg_left hprod_rest (by positivity)
  exact hprod.trans hk

/-- The $d$-dimensional tensor-product Volterra singular value
$(\pi^d \prod_{i=0}^{d-1} (k_i + \tfrac{1}{2}))^{-1}$. -/
noncomputable def halfShiftSingular (d : ℕ) (k : Fin d → ℕ) : ℝ :=
  (π ^ d * halfIntProd d k)⁻¹

/-- Function-level definitional equation for `MeasureTheory.halfShiftSingular`. -/
theorem halfShiftSingular_def (d : ℕ) :
    halfShiftSingular d = fun k : Fin d → ℕ ↦ (π ^ d * halfIntProd d k)⁻¹ := rfl

/-- Pointwise evaluation equation for `MeasureTheory.halfShiftSingular`. -/
theorem halfShiftSingular_apply (d : ℕ) (k : Fin d → ℕ) :
    halfShiftSingular d k = (π ^ d * halfIntProd d k)⁻¹ := rfl

@[simp, grind =]
theorem halfShiftSingular_zero (k : Fin 0 → ℕ) : halfShiftSingular 0 k = 1 := by
  simp [halfShiftSingular_apply]

/-- Product decomposition `halfShiftSingular d k = ∏ i, halfShiftInv (k i)`. -/
theorem halfShiftSingular_eq_prod_halfShiftInv (d : ℕ) (k : Fin d → ℕ) :
    halfShiftSingular d k = ∏ i, halfShiftInv (k i) := by
  rw [halfShiftSingular_apply, halfIntProd_apply, mul_inv, ← Finset.prod_inv_distrib]
  simp only [halfShiftInv_apply, halfShiftAtom_apply, mul_inv, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  ring

/-- Successor-dimension factorization `halfShiftSingular (d + 1) (Fin.cons m k)`. -/
theorem halfShiftSingular_cons (d m : ℕ) (k : Fin d → ℕ) :
    halfShiftSingular (d + 1) (Fin.cons m k) = halfShiftInv m * halfShiftSingular d k := by
  simp only [halfShiftSingular_eq_prod_halfShiftInv, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]

/-- Positivity of `halfShiftSingular d k`. -/
theorem halfShiftSingular_pos (d : ℕ) (k : Fin d → ℕ) : 0 < halfShiftSingular d k := by
  rw [halfShiftSingular_apply]
  exact inv_pos.mpr (mul_pos (pow_pos Real.pi_pos d) (halfIntProd_pos d k))

/-- Nonnegativity of `halfShiftSingular d k`. -/
theorem halfShiftSingular_nonneg (d : ℕ) (k : Fin d → ℕ) : 0 ≤ halfShiftSingular d k :=
  (halfShiftSingular_pos d k).le

@[simp]
theorem halfShiftSingular_ne_zero (d : ℕ) (k : Fin d → ℕ) : halfShiftSingular d k ≠ 0 :=
  (halfShiftSingular_pos d k).ne'

/-- Uniform upper bound `halfShiftSingular d k ≤ (2 / π) ^ d`. -/
theorem halfShiftSingular_le (d : ℕ) (k : Fin d → ℕ) : halfShiftSingular d k ≤ (2 / π) ^ d := by
  have hdiv : (2 / π : ℝ) ^ d = (π ^ d * (1 / 2 : ℝ) ^ d)⁻¹ := by
    rw [show (2 / π : ℝ) = (π * (1 / 2 : ℝ))⁻¹ by ring, inv_pow, mul_pow]
  rw [halfShiftSingular_apply, hdiv]
  refine inv_anti₀ (mul_pos (pow_pos Real.pi_pos d) (by positivity)) ?_
  exact mul_le_mul_of_nonneg_left (half_pow_le_halfIntProd d k) (pow_nonneg Real.pi_pos.le d)

/-- The non-strict hyperbolic divisor counting function
$\#\{k \in \mathbb{N}^d : \prod_{i=0}^{d-1} (k_i + \tfrac{1}{2}) \le T\}$. -/
noncomputable def halfIntCount (d : ℕ) (T : ℝ) : ℕ :=
  ({k : Fin d → ℕ | halfIntProd d k ≤ T}).ncard

/-- Function-level definitional equation for `MeasureTheory.halfIntCount`. -/
theorem halfIntCount_def (d : ℕ) :
    halfIntCount d = fun T : ℝ ↦ ({k : Fin d → ℕ | halfIntProd d k ≤ T}).ncard := rfl

/-- Pointwise evaluation equation for `MeasureTheory.halfIntCount`. -/
theorem halfIntCount_apply (d : ℕ) (T : ℝ) :
    halfIntCount d T = ({k : Fin d → ℕ | halfIntProd d k ≤ T}).ncard := rfl

/-- The strict hyperbolic divisor counting function
$\#\{k \in \mathbb{N}^d : \prod_{i=0}^{d-1} (k_i + \tfrac{1}{2}) < T\}$. -/
noncomputable def halfIntStrictCount (d : ℕ) (T : ℝ) : ℕ :=
  ({k : Fin d → ℕ | halfIntProd d k < T}).ncard

/-- Function-level definitional equation for `MeasureTheory.halfIntStrictCount`. -/
theorem halfIntStrictCount_def (d : ℕ) :
    halfIntStrictCount d = fun T : ℝ ↦ ({k : Fin d → ℕ | halfIntProd d k < T}).ncard := rfl

/-- Pointwise evaluation equation for `MeasureTheory.halfIntStrictCount`. -/
theorem halfIntStrictCount_apply (d : ℕ) (T : ℝ) :
    halfIntStrictCount d T = ({k : Fin d → ℕ | halfIntProd d k < T}).ncard := rfl

/-- Finiteness of the sublevel set `{k : Fin d → ℕ | halfIntProd d k ≤ T}` for `d > 0`. -/
theorem finite_setOf_halfIntProd_le (d : ℕ) (hd : 0 < d) (T : ℝ) :
    {k : Fin d → ℕ | halfIntProd d k ≤ T}.Finite := by
  let _ := hd
  let N : ℕ := ⌊2 ^ (d - 1) * max T 0⌋₊
  refine (Set.Finite.pi' fun _ : Fin d ↦ Set.finite_Iic N).subset fun k hk i ↦ ?_
  have hcoord := coord_le_of_halfIntProd_le hk i
  have hle : (k i : ℝ) ≤ 2 ^ (d - 1) * max T 0 := by
    have h1 : ((k i : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (d - 1) ≤ max T 0 :=
      hcoord.trans (le_max_left T 0)
    have h2 : (k i : ℝ) * (1 / 2 : ℝ) ^ (d - 1) ≤ max T 0 :=
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans h1
    have hpow : (2 : ℝ) ^ (d - 1) * ((k i : ℝ) * (1 / 2 : ℝ) ^ (d - 1)) = (k i : ℝ) := by
      rw [mul_left_comm, ← mul_pow]; norm_num
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (d - 1)]
  exact Nat.le_floor hle

/-- Finiteness of the strict sublevel set `{k : Fin d → ℕ | halfIntProd d k < T}` for `d > 0`. -/
theorem finite_setOf_halfIntProd_lt (d : ℕ) (hd : 0 < d) (T : ℝ) :
    {k : Fin d → ℕ | halfIntProd d k < T}.Finite :=
  (finite_setOf_halfIntProd_le d hd T).subset fun _ (hk : halfIntProd d _ < T) ↦ hk.le

/-- Monotonicity of `halfIntCount d` in the threshold `T`. -/
theorem halfIntCount_mono (d : ℕ) (hd : 0 < d) : Monotone (halfIntCount d) := fun _ T₂ hT ↦
  Set.ncard_le_ncard (fun _ hk ↦ le_trans hk hT) (finite_setOf_halfIntProd_le d hd T₂)

/-- Comparison `halfIntStrictCount d T ≤ halfIntCount d T` for `d > 0`. -/
theorem halfIntStrictCount_le_halfIntCount (d : ℕ) (hd : 0 < d) (T : ℝ) :
    halfIntStrictCount d T ≤ halfIntCount d T :=
  Set.ncard_le_ncard (fun _ (hk : halfIntProd d _ < T) ↦ hk.le)
    (finite_setOf_halfIntProd_le d hd T)

/-- Vanishing of `halfIntCount d T` for `T ≤ 0`. -/
@[simp, grind =]
theorem halfIntCount_of_nonpos (d : ℕ) {T : ℝ} (hT : T ≤ 0) : halfIntCount d T = 0 := by
  rw [halfIntCount_apply, show {k : Fin d → ℕ | halfIntProd d k ≤ T} = ∅ from by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hT.trans_lt (halfIntProd_pos d k)]
  exact Set.ncard_empty _

/-- Vanishing of `halfIntStrictCount d T` for `T ≤ 0`. -/
@[simp, grind =]
theorem halfIntStrictCount_of_nonpos (d : ℕ) {T : ℝ} (hT : T ≤ 0) :
    halfIntStrictCount d T = 0 := by
  rw [halfIntStrictCount_apply, show {k : Fin d → ℕ | halfIntProd d k < T} = ∅ from by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact hT.trans (halfIntProd_nonneg d k)]
  exact Set.ncard_empty _

/-- Cofinite nullness of the singular-value family `halfShiftSingular d` for `d > 0`. -/
theorem tendsto_halfShiftSingular_cofinite (d : ℕ) (hd : 0 < d) :
    Tendsto (halfShiftSingular d) cofinite (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha ↦ Eventually.of_forall fun k ↦
    ha.trans (halfShiftSingular_pos d k), fun ε hε ↦ ?_⟩
  rw [Filter.eventually_cofinite]
  have hsub : {k : Fin d → ℕ | ¬ halfShiftSingular d k < ε} ⊆
      {k : Fin d → ℕ | halfIntProd d k ≤ (ε * π ^ d)⁻¹} := by
    intro k hk
    simp only [Set.mem_ofPred_eq, not_lt, halfShiftSingular_apply] at hk ⊢
    have hprod_pos : 0 < π ^ d * halfIntProd d k :=
      mul_pos (pow_pos Real.pi_pos d) (halfIntProd_pos d k)
    have hle : π ^ d * halfIntProd d k ≤ ε⁻¹ := (le_inv_comm₀ hε hprod_pos).mp hk
    rw [← le_div_iff₀' (pow_pos Real.pi_pos d), div_eq_mul_inv, ← mul_inv] at hle
    exact hle
  exact (finite_setOf_halfIntProd_le d hd (ε * π ^ d)⁻¹).subset hsub

private theorem tendsto_halfShiftSingular_cofinite_all (d : ℕ) :
    Tendsto (halfShiftSingular d) cofinite (𝓝 0) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Filter.cofinite_eq_bot]
  · exact tendsto_halfShiftSingular_cofinite d hd

end BasicDefs

/-! ### 2. Hyperbolic Divisor-Counting Asymptotics -/

section DivisorAsymptotic

private def finOneNatEquiv : (Fin 1 → ℕ) ≃ ℕ where
  toFun k := k 0
  invFun m _ := m
  left_inv k := by ext i; rw [Fin.eq_zero i]
  right_inv _ := rfl

private theorem halfIntCount_one_eq {T : ℝ} (hT : 1 / 2 ≤ T) :
    halfIntCount 1 T = ⌊T - 1 / 2⌋₊ + 1 := by
  rw [halfIntCount_apply]
  have hbij : Set.BijOn finOneNatEquiv {k : Fin 1 → ℕ | halfIntProd 1 k ≤ T}
      ↑(Finset.range (⌊T - 1 / 2⌋₊ + 1)) := by
    refine ⟨fun k hk ↦ ?_, fun _ _ _ _ h ↦ finOneNatEquiv.injective h, fun m hm ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, halfIntProd_apply, Fin.prod_univ_one] at hk
      simp only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff, finOneNatEquiv,
        Equiv.coe_fn_mk]
      exact Nat.le_floor (by linarith)
    · simp only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] at hm
      refine ⟨fun _ ↦ m, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, halfIntProd_apply, Fin.prod_univ_one]
      have hm' : (m : ℝ) ≤ T - 1 / 2 := (Nat.le_floor_iff (by linarith)).mp hm
      linarith
  rw [hbij.ncard_eq, Set.ncard_coe_finset, Finset.card_range]

private theorem halfIntCount_one_isEquivalent :
    (fun T : ℝ ↦ (halfIntCount 1 T : ℝ)) ~[atTop] fun T ↦ T := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one (eventually_gt_atTop 0 |>.mono fun _ hx ↦ hx.ne')]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop (max (1 / 2 : ℝ) (1 / ε))] with T hT
  have hT1 : 1 / 2 ≤ T := (le_max_left _ _).trans hT
  have hT2 : 1 / ε ≤ T := (le_max_right _ _).trans hT
  have hTpos : 0 < T := by linarith
  dsimp only [Pi.div_apply]
  rw [halfIntCount_one_eq hT1, Nat.cast_add, Nat.cast_one]
  have hlow : T - 1 / 2 < (⌊T - 1 / 2⌋₊ : ℝ) + 1 := by
    linarith [Nat.lt_floor_add_one (T - 1 / 2)]
  have hupp : (⌊T - 1 / 2⌋₊ : ℝ) + 1 ≤ T + 1 / 2 := by
    linarith [Nat.floor_le (by linarith : 0 ≤ T - 1 / 2)]
  have habs : |((⌊T - 1 / 2⌋₊ : ℝ) + 1) / T - 1| ≤ 1 / (2 * T) := by
    rw [abs_le, div_sub_one hTpos.ne']
    constructor
    · rw [le_div_iff₀ hTpos]
      have hmul : -(1 / (2 * T)) * T = -(1 / 2) := by field_simp
      linarith
    · rw [div_le_iff₀ hTpos]
      have hmul : 1 / (2 * T) * T = 1 / 2 := by field_simp
      linarith
  have hlt : 1 / (2 * T) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have : 1 ≤ T * ε := (div_le_iff₀ hε).mp hT2
    nlinarith
  simpa [Real.dist_eq] using habs.trans_lt hlt

private theorem halfIntCount_succ_eq_sum {d : ℕ} (hd : 0 < d) (T : ℝ) :
    halfIntCount (d + 1) T =
      ∑ m ∈ Finset.range (⌊2 ^ d * T⌋₊ + 1), halfIntCount d (T / ((m : ℝ) + 1 / 2)) := by
  let S : ℕ → Finset (Fin d → ℕ) := fun m ↦
    (finite_setOf_halfIntProd_le d hd (T / ((m : ℝ) + 1 / 2))).toFinset
  let F : Finset (Fin (d + 1) → ℕ) :=
    (Finset.range (⌊2 ^ d * T⌋₊ + 1)).biUnion fun m ↦ (S m).image (Fin.cons m)
  have hset : {k : Fin (d + 1) → ℕ | halfIntProd (d + 1) k ≤ T} = ↑F := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, S, Set.Finite.mem_toFinset, F]
    constructor
    · intro hk
      have hcons : k = Fin.cons (k 0) (Fin.tail k) := by
        ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      have hk0 : halfIntProd (d + 1) (Fin.cons (k 0) (Fin.tail k)) ≤ T := hcons ▸ hk
      rw [halfIntProd_cons] at hk0
      have hpow : (1 / 2 : ℝ) ^ d ≤ halfIntProd d (Fin.tail k) := half_pow_le_halfIntProd d _
      have hm_le : (k 0 : ℝ) ≤ 2 ^ d * T := by
        have h1 : ((k 0 : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ d ≤ T :=
          (mul_le_mul_of_nonneg_left hpow (by positivity)).trans hk0
        have h2 : (k 0 : ℝ) * (1 / 2 : ℝ) ^ d ≤ T :=
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans h1
        have h3 : (2 : ℝ) ^ d * ((k 0 : ℝ) * (1 / 2 : ℝ) ^ d) = (k 0 : ℝ) := by
          rw [mul_left_comm, ← mul_pow]; norm_num
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) d]
      refine ⟨k 0, Nat.lt_succ_of_le (Nat.le_floor hm_le), Fin.tail k, ?_, hcons.symm⟩
      exact (le_div_iff₀' (by positivity)).mpr hk0
    · rintro ⟨m, _, k', hk', rfl⟩
      rw [halfIntProd_cons]
      exact (le_div_iff₀' (by positivity)).mp hk'
  rw [halfIntCount_apply, hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ by
      ext i; exact congrArg (fun f : Fin (d + 1) → ℕ ↦ f i.succ) hab)]
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← halfIntCount_apply]
  · intro m₁ _ m₂ _ hne
    refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hk₁
    obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hk₂
    exact hne (by simpa using (congrArg (fun f : Fin (d + 1) → ℕ ↦ f 0) h2).symm)

private theorem antitoneOn_inv_mul_log_div (d : ℕ) {T : ℝ} (hT : 1 / 2 ≤ T) :
    AntitoneOn (fun x : ℝ ↦ x⁻¹ * (Real.log (T / x)) ^ (d - 1)) (Set.Icc (1 / 2) T) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := by linarith [hx.1]
  have hy0 : 0 < y := by linarith [hy.1]
  have hlog_y : 0 ≤ Real.log (T / y) := Real.log_nonneg ((one_le_div hy0).mpr hy.2)
  have hlog_le : Real.log (T / y) ≤ Real.log (T / x) :=
    Real.log_le_log (div_pos (by linarith) hy0) (div_le_div_of_nonneg_left (by linarith) hx0 hxy)
  exact mul_le_mul (inv_anti₀ hx0 hxy) (pow_le_pow_left₀ hlog_y hlog_le (d - 1))
    (pow_nonneg hlog_y (d - 1)) (inv_nonneg.mpr hx0.le)

private theorem integral_inv_mul_log_div {d : ℕ} (hd : 0 < d) {T b : ℝ}
    (hT : 0 < T) (hb : 1 / 2 ≤ b) :
    ∫ x in (1 / 2 : ℝ)..b, x⁻¹ * (Real.log (T / x)) ^ (d - 1) =
      ((Real.log (2 * T)) ^ d - (Real.log (T / b)) ^ d) / d := by
  let F : ℝ → ℝ := fun x ↦ -(Real.log (T / x)) ^ d / d
  have hderiv : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) b,
      HasDerivAt F (x⁻¹ * (Real.log (T / x)) ^ (d - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le hb] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hlog : HasDerivAt (fun t ↦ Real.log (T / t)) (-x⁻¹) x := by
      have h1 : HasDerivAt (fun t ↦ Real.log T - Real.log t) (0 - x⁻¹) x :=
        (hasDerivAt_const x (Real.log T)).sub (Real.hasDerivAt_log hx0.ne')
      rw [zero_sub] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx0] with t ht
      exact Real.log_div hT.ne' ht.ne'
    have hpow := (hlog.pow d).neg.div_const (d : ℝ)
    convert hpow using 1
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp
  have hint : IntervalIntegrable (fun x ↦ x⁻¹ * (Real.log (T / x)) ^ (d - 1)) volume (1 / 2) b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hb]
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    refine ((continuousAt_inv₀ hx0.ne').mul ?_).continuousWithinAt
    exact ((Real.continuousAt_log (div_pos hT hx0).ne').comp
      (continuousAt_const.div continuousAt_id hx0.ne')).pow (d - 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, show T / (1 / 2 : ℝ) = 2 * T by ring]
  ring

private theorem isEquivalent_log_const_mul_pow {c : ℝ} (hc : 0 < c) (d : ℕ) :
    (fun T : ℝ ↦ (Real.log (c * T)) ^ d) ~[atTop] fun T ↦ (Real.log T) ^ d := by
  have hlog : (fun T : ℝ ↦ Real.log (c * T)) ~[atTop] fun T ↦ Real.log T := by
    have h1 : (fun T : ℝ ↦ Real.log c + Real.log T) ~[atTop] fun T ↦ Real.log T :=
      (Asymptotics.IsEquivalent.refl).const_add_of_norm_tendsto_atTop
        (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop)
    refine h1.congr_left ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (Real.log_mul hc.ne' hT.ne').symm
  exact hlog.pow d

private theorem tendsto_const_div_log_pow_atTop (c : ℝ) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun T : ℝ ↦ c / (Real.log T) ^ d) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hd.ne').comp Real.tendsto_log_atTop)

private theorem tendsto_log_two_mul_pow_sub_div_log_pow {d : ℕ} (hd : 0 < d) :
    Tendsto (fun T : ℝ ↦ (Real.log (2 * T)) ^ (d - 1) / (Real.log T) ^ d) atTop (𝓝 0) := by
  have hdiv : (fun T : ℝ ↦ (Real.log (2 * T)) ^ (d - 1) / (Real.log T) ^ d) =ᶠ[atTop]
      fun T ↦ ((Real.log (2 * T)) ^ (d - 1) / (Real.log T) ^ (d - 1)) * (Real.log T)⁻¹ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hlog : Real.log T ≠ 0 := (Real.log_pos hT).ne'
    conv_lhs => rhs; rw [← Nat.sub_add_cancel hd, pow_succ]
    field_simp
  rw [tendsto_congr' hdiv]
  have h1 : Tendsto (fun T : ℝ ↦ (Real.log (2 * T)) ^ (d - 1) / (Real.log T) ^ (d - 1))
      atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp
      (isEquivalent_log_const_mul_pow two_pos _)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact pow_ne_zero _ (Real.log_pos hT).ne'
  simpa using h1.mul Real.tendsto_log_atTop.inv_tendsto_atTop

private theorem halfIntCount_step_sum_bounds {d : ℕ} (hd : 0 < d) {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop,
      (1 - δ) * ((Real.log T) ^ d / d) ≤
        (∑ m ∈ Finset.range (⌊T / T₀ - 1 / 2⌋₊ + 1),
          ((m : ℝ) + 1 / 2)⁻¹ * (Real.log (T / ((m : ℝ) + 1 / 2))) ^ (d - 1)) ∧
        (∑ m ∈ Finset.range (⌊T / T₀ - 1 / 2⌋₊ + 1),
          ((m : ℝ) + 1 / 2)⁻¹ * (Real.log (T / ((m : ℝ) + 1 / 2))) ^ (d - 1)) ≤
        (1 + δ) * ((Real.log T) ^ d / d) := by
  let B : ℝ := (Real.log (2 * T₀)) ^ d
  have hratio : Tendsto (fun T : ℝ ↦ (Real.log (2 * T)) ^ d / (Real.log T) ^ d) atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp
      (isEquivalent_log_const_mul_pow two_pos d)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact pow_ne_zero _ (Real.log_pos hT).ne'
  have h1 := (Metric.tendsto_nhds.mp hratio) (δ / 2) (half_pos hδ)
  have h2 := (Metric.tendsto_nhds.mp (tendsto_const_div_log_pow_atTop B hd)) (δ / 2) (half_pos hδ)
  have h3 := (Metric.tendsto_nhds.mp (tendsto_log_two_mul_pow_sub_div_log_pow hd))
    (δ / (4 * d)) (by positivity)
  filter_upwards [eventually_ge_atTop (2 * T₀), eventually_gt_atTop (1 : ℝ), h1, h2, h3]
    with T hT2 hT1 hratio_T hB_T hm0_T
  set K : ℕ := ⌊T / T₀ - 1 / 2⌋₊
  have hTpos : 0 < T := by linarith
  have hKT : (K : ℝ) + 1 / 2 ≤ T / T₀ := by
    have hK_le : (K : ℝ) ≤ T / T₀ - 1 / 2 := Nat.floor_le (by
      have : 2 ≤ T / T₀ := (le_div_iff₀ (by linarith)).mpr (by linarith)
      linarith)
    linarith
  have hT_K : T / ((K : ℝ) + 1 / 2) ≤ 2 * T₀ := by
    have hK_lt : T / T₀ - 1 / 2 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpos : T / (2 * T₀) ≤ (K : ℝ) + 1 / 2 := by
      have : T / (2 * T₀) ≤ T / T₀ - 1 := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 ≤ T / (2 * T₀) := (one_le_div (by positivity)).mpr hT2
        linarith [(div_mul_cancel₀ T (by linarith : T₀ ≠ 0)).symm,
          (div_mul_cancel₀ T (by positivity : 2 * T₀ ≠ 0)).symm]
      linarith
    rw [div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) K])]
    have : T / (2 * T₀) * (2 * T₀) = T := div_mul_cancel₀ T (by positivity)
    nlinarith
  have hT_K_ge : T₀ ≤ T / ((K : ℝ) + 1 / 2) := by
    rw [le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) K])]
    nlinarith [hKT, div_mul_cancel₀ T (by linarith : T₀ ≠ 0)]
  have hlog_TK_nn : 0 ≤ Real.log (T / ((K : ℝ) + 1 / 2)) := Real.log_nonneg (by linarith)
  have hlog_TK_le : Real.log (T / ((K : ℝ) + 1 / 2)) ≤ Real.log (2 * T₀) :=
    Real.log_le_log (by positivity) hT_K
  let f : ℝ → ℝ := fun x ↦ x⁻¹ * (Real.log (T / x)) ^ (d - 1)
  have hTT₀_le : T / T₀ ≤ T := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have hanti : AntitoneOn f (Set.Icc (1 / 2) (1 / 2 + (K : ℝ))) :=
    (antitoneOn_inv_mul_log_div d (by linarith)).mono (Set.Icc_subset_Icc_right (by linarith))
  have hint_eq : ∫ x in (1 / 2 : ℝ)..1 / 2 + (K : ℝ), f x =
      ((Real.log (2 * T)) ^ d - (Real.log (T / ((K : ℝ) + 1 / 2))) ^ d) / d := by
    have := integral_inv_mul_log_div hd hTpos (b := 1 / 2 + (K : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) K])
    simpa [f, add_comm (2⁻¹ : ℝ)] using this
  have hsum_ge_int : ∫ x in (1 / 2 : ℝ)..1 / 2 + (K : ℝ), f x ≤
      ∑ m ∈ Finset.range (K + 1), f ((m : ℝ) + 1 / 2) := by
    have h1 := hanti.integral_le_sum
    have h2 : ∑ i ∈ Finset.range K, f (1 / 2 + (i : ℝ)) ≤
        ∑ m ∈ Finset.range (K + 1), f ((m : ℝ) + 1 / 2) := by
      simp_rw [add_comm (1 / 2 : ℝ)]
      rw [Finset.sum_range_succ]
      have hfK : 0 ≤ f ((K : ℝ) + 1 / 2) := by dsimp only [f]; positivity
      linarith
    exact h1.trans h2
  have hsum_le_int : ∑ m ∈ Finset.range (K + 1), f ((m : ℝ) + 1 / 2) ≤
      f (1 / 2) + ∫ x in (1 / 2 : ℝ)..1 / 2 + (K : ℝ), f x := by
    rw [Finset.sum_range_succ']
    have h1 := hanti.sum_le_integral
    simp only [Nat.cast_zero, zero_add]
    have h2 : ∑ x ∈ Finset.range K, f (1 / 2 + ((x + 1 : ℕ) : ℝ)) =
        ∑ x ∈ Finset.range K, f (((x + 1 : ℕ) : ℝ) + 1 / 2) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring_nf
    linarith
  dsimp only [f] at hsum_ge_int hsum_le_int
  have hlogT_pow_pos : 0 < (Real.log T) ^ d := pow_pos (Real.log_pos hT1) d
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h_err1 : (1 - δ / 2) * (Real.log T) ^ d ≤ (Real.log (2 * T)) ^ d ∧
      (Real.log (2 * T)) ^ d ≤ (1 + δ / 2) * (Real.log T) ^ d := by
    rw [Real.dist_eq, abs_lt] at hratio_T
    constructor
    · exact ((lt_div_iff₀ hlogT_pow_pos).mp (by linarith)).le
    · exact ((div_lt_iff₀ hlogT_pow_pos).mp (by linarith)).le
  have h_err2 : (Real.log (T / ((K : ℝ) + 1 / 2))) ^ d ≤ (δ / 2) * (Real.log T) ^ d := by
    rw [Real.dist_eq, sub_zero, abs_lt] at hB_T
    exact (pow_le_pow_left₀ hlog_TK_nn hlog_TK_le d).trans
      (((div_lt_iff₀ hlogT_pow_pos).mp hB_T.2).le)
  have h_err3 : f (1 / 2) ≤ (δ / 2) * ((Real.log T) ^ d / d) := by
    have hf0 : f (1 / 2) = 2 * (Real.log (2 * T)) ^ (d - 1) := by
      simp [f, mul_comm T 2]
    rw [Real.dist_eq, sub_zero, abs_lt] at hm0_T
    have hmul : (Real.log (2 * T)) ^ (d - 1) ≤ (δ / (4 * d)) * (Real.log T) ^ d :=
      ((div_lt_iff₀ hlogT_pow_pos).mp hm0_T.2).le
    rw [hf0]
    have hcalc : 2 * (δ / (4 * d) * (Real.log T) ^ d) = (δ / 2) * ((Real.log T) ^ d / d) := by
      field_simp; ring
    linarith
  have hint_lower : (1 - δ) * ((Real.log T) ^ d / d) ≤
      ∫ x in (1 / 2 : ℝ)..1 / 2 + (K : ℝ), f x := by
    rw [hint_eq]
    have hnum : (1 - δ) * (Real.log T) ^ d ≤
        (Real.log (2 * T)) ^ d - (Real.log (T / ((K : ℝ) + 1 / 2))) ^ d := by
      linarith [h_err1.1, h_err2]
    calc
      (1 - δ) * ((Real.log T) ^ d / d) = ((1 - δ) * (Real.log T) ^ d) / d := by ring
      _ ≤ ((Real.log (2 * T)) ^ d - (Real.log (T / ((K : ℝ) + 1 / 2))) ^ d) / d :=
        div_le_div_of_nonneg_right hnum hd_pos.le
  have hint_upper : ∫ x in (1 / 2 : ℝ)..1 / 2 + (K : ℝ), f x ≤
      (1 + δ / 2) * ((Real.log T) ^ d / d) := by
    rw [hint_eq]
    have hpow_nn : 0 ≤ (Real.log (T / ((K : ℝ) + 1 / 2))) ^ d := pow_nonneg hlog_TK_nn d
    have hnum : (Real.log (2 * T)) ^ d - (Real.log (T / ((K : ℝ) + 1 / 2))) ^ d ≤
        (1 + δ / 2) * (Real.log T) ^ d := by linarith [h_err1.2, hpow_nn]
    calc
      ((Real.log (2 * T)) ^ d - (Real.log (T / ((K : ℝ) + 1 / 2))) ^ d) / d
        ≤ ((1 + δ / 2) * (Real.log T) ^ d) / d := div_le_div_of_nonneg_right hnum hd_pos.le
      _ = (1 + δ / 2) * ((Real.log T) ^ d / d) := by ring
  dsimp only [f] at h_err3 hint_lower hint_upper
  refine ⟨hint_lower.trans hsum_ge_int, hsum_le_int.trans (by linarith)⟩

/-- Upper bound for the inductive tail sum in `halfIntCount_succ_isEquivalent`. -/
private theorem halfIntCount_tail_sum_le {d : ℕ} (hd : 0 < d) {T T₀ : ℝ}
    (hT₀ : 2 ≤ T₀) (hT2 : 2 * T₀ ≤ T) :
    ∑ m ∈ Finset.Ico (⌊T / T₀ - 1 / 2⌋₊ + 1) (⌊2 ^ d * T⌋₊ + 1),
        (halfIntCount d (T / ((m : ℝ) + 1 / 2)) : ℝ) ≤
      (2 ^ d * T + 1) * (halfIntCount d T₀ : ℝ) := by
  set K : ℕ := ⌊T / T₀ - 1 / 2⌋₊
  set M : ℕ := ⌊2 ^ d * T⌋₊
  have hterm : ∀ m ∈ Finset.Ico (K + 1) (M + 1),
      (halfIntCount d (T / ((m : ℝ) + 1 / 2)) : ℝ) ≤ (halfIntCount d T₀ : ℝ) := by
    intro m hm
    have hm_gt_r : T / T₀ - 1 / 2 < (m : ℝ) :=
      (Nat.floor_lt (by
        have : 2 ≤ T / T₀ := (le_div_iff₀ (by linarith)).mpr (by linarith)
        linarith)).mp (Finset.mem_Ico.mp hm).1
    have hTT₀ : T / T₀ * T₀ = T := div_mul_cancel₀ T (by linarith)
    have hu_le : T / ((m : ℝ) + 1 / 2) ≤ T₀ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact Nat.cast_le.mpr (halfIntCount_mono d hd hu_le)
  calc
    ∑ m ∈ Finset.Ico (K + 1) (M + 1), (halfIntCount d (T / ((m : ℝ) + 1 / 2)) : ℝ)
      ≤ ∑ _m ∈ Finset.Ico (K + 1) (M + 1), (halfIntCount d T₀ : ℝ) := Finset.sum_le_sum hterm
    _ = ((M + 1 - (K + 1) : ℕ) : ℝ) * (halfIntCount d T₀ : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ ((M + 1 : ℕ) : ℝ) * (halfIntCount d T₀ : ℝ) := by gcongr; omega
    _ ≤ (2 ^ d * T + 1) * (halfIntCount d T₀ : ℝ) := by
        gcongr; rw [Nat.cast_add, Nat.cast_one]
        have hTpos : 0 ≤ T := by linarith
        linarith [Nat.floor_le (by positivity : 0 ≤ 2 ^ d * T)]

/-- Two-sided inductive comparison for the main sum in `halfIntCount_succ_isEquivalent`. -/
private theorem halfIntCount_main_sum_bounds {d : ℕ} {T T₀ δ : ℝ} (hT₀ : 2 ≤ T₀) (hT2 : 2 * T₀ ≤ T)
    (hih_T₀ : ∀ u ≥ T₀,
      (1 - δ) * (u * (Real.log u) ^ (d - 1) / ((d - 1)! : ℝ)) ≤ (halfIntCount d u : ℝ) ∧
      (halfIntCount d u : ℝ) ≤
        (1 + δ) * (u * (Real.log u) ^ (d - 1) / ((d - 1)! : ℝ))) :
    (1 - δ) * (T / ((d - 1)! : ℝ)) * (∑ m ∈ Finset.range (⌊T / T₀ - 1 / 2⌋₊ + 1),
        ((m : ℝ) + 1 / 2)⁻¹ * (Real.log (T / ((m : ℝ) + 1 / 2))) ^ (d - 1)) ≤
      (∑ m ∈ Finset.range (⌊T / T₀ - 1 / 2⌋₊ + 1),
        (halfIntCount d (T / ((m : ℝ) + 1 / 2)) : ℝ)) ∧
    (∑ m ∈ Finset.range (⌊T / T₀ - 1 / 2⌋₊ + 1),
        (halfIntCount d (T / ((m : ℝ) + 1 / 2)) : ℝ)) ≤
      (1 + δ) * (T / ((d - 1)! : ℝ)) * (∑ m ∈ Finset.range (⌊T / T₀ - 1 / 2⌋₊ + 1),
        ((m : ℝ) + 1 / 2)⁻¹ * (Real.log (T / ((m : ℝ) + 1 / 2))) ^ (d - 1)) := by
  have hTT₀ : T / T₀ * T₀ = T := div_mul_cancel₀ T (by linarith)
  have hterm : ∀ m ∈ Finset.range (⌊T / T₀ - 1 / 2⌋₊ + 1),
      (1 - δ) * (T / ((d - 1)! : ℝ)) *
        (((m : ℝ) + 1 / 2)⁻¹ * (Real.log (T / ((m : ℝ) + 1 / 2))) ^ (d - 1)) ≤
      (halfIntCount d (T / ((m : ℝ) + 1 / 2)) : ℝ) ∧
      (halfIntCount d (T / ((m : ℝ) + 1 / 2)) : ℝ) ≤
      (1 + δ) * (T / ((d - 1)! : ℝ)) *
        (((m : ℝ) + 1 / 2)⁻¹ * (Real.log (T / ((m : ℝ) + 1 / 2))) ^ (d - 1)) := by
    intro m hm
    have hm_le : (m : ℝ) ≤ T / T₀ - 1 / 2 :=
      (Nat.le_floor_iff (by
        have : 2 ≤ T / T₀ := (le_div_iff₀ (by linarith)).mpr (by linarith)
        linarith)).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    have hu_ge : T₀ ≤ T / ((m : ℝ) + 1 / 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hb := hih_T₀ (T / ((m : ℝ) + 1 / 2)) hu_ge
    have hrew : (T / ((m : ℝ) + 1 / 2)) * (Real.log (T / ((m : ℝ) + 1 / 2))) ^ (d - 1) /
        ((d - 1)! : ℝ) =
        (T / ((d - 1)! : ℝ)) *
          (((m : ℝ) + 1 / 2)⁻¹ * (Real.log (T / ((m : ℝ) + 1 / 2))) ^ (d - 1)) := by ring
    rw [hrew] at hb
    simpa only [mul_assoc] using hb
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m hm ↦ (hterm m hm).1
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m hm ↦ (hterm m hm).2

/-- Inductive step `d → d + 1` for `halfIntCount_isEquivalent`. -/
private theorem halfIntCount_succ_isEquivalent {d : ℕ} (hd : 0 < d)
    (ih : (fun T : ℝ ↦ (halfIntCount d T : ℝ)) ~[atTop]
      fun T ↦ T * (Real.log T) ^ (d - 1) / ((d - 1)! : ℝ)) :
    (fun T : ℝ ↦ (halfIntCount (d + 1) T : ℝ)) ~[atTop]
      fun T ↦ T * (Real.log T) ^ d / (d ! : ℝ) := by
  have hdenom_pos : ∀ᶠ T : ℝ in atTop, T * (Real.log T) ^ d / (d ! : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have := Real.log_pos hT; positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hdenom_pos]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set δ : ℝ := min (ε / 5) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_eps : 5 * δ ≤ ε := by linarith [min_le_left (ε / 5) (1 / 4)]
  have hih := (Asymptotics.isEquivalent_iff_tendsto_one <| by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    have := Real.log_pos hu; positivity).mp ih
  obtain ⟨T₀_raw, hT₀_raw⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hih δ hδ)
  set T₀ : ℝ := max T₀_raw 2
  have hT₀ : 2 ≤ T₀ := le_max_right _ _
  have hih_T₀ : ∀ u ≥ T₀,
      (1 - δ) * (u * (Real.log u) ^ (d - 1) / ((d - 1)! : ℝ)) ≤ (halfIntCount d u : ℝ) ∧
      (halfIntCount d u : ℝ) ≤
        (1 + δ) * (u * (Real.log u) ^ (d - 1) / ((d - 1)! : ℝ)) := by
    intro u hu
    have hdist := hT₀_raw u ((le_max_left _ _).trans hu)
    have hu_pos : 0 < u := by linarith
    have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith)
    have hdu_pos : 0 < u * (Real.log u) ^ (d - 1) / ((d - 1)! : ℝ) := by positivity
    dsimp only [Pi.div_apply] at hdist
    rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨((lt_div_iff₀ hdu_pos).mp (by linarith)).le,
      ((div_lt_iff₀ hdu_pos).mp (by linarith)).le⟩
  have hstep := halfIntCount_step_sum_bounds hd hT₀ hδ
  have htail_lim : Tendsto (fun T : ℝ ↦
      (2 ^ d * T + 1) * (halfIntCount d T₀ : ℝ) / (T * (Real.log T) ^ d / (d ! : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦
        ((2 ^ d + T⁻¹) * (halfIntCount d T₀ : ℝ) * (d ! : ℝ)) / (Real.log T) ^ d)
        atTop (𝓝 0) := by
      have hnum : Tendsto (fun T : ℝ ↦ (2 ^ d + T⁻¹) * (halfIntCount d T₀ : ℝ) * (d ! : ℝ))
          atTop (𝓝 ((2 ^ d + 0) * (halfIntCount d T₀ : ℝ) * (d ! : ℝ))) :=
        ((tendsto_const_nhds.add tendsto_inv_atTop_zero).mul_const _).mul_const _
      exact hnum.div_atTop ((tendsto_pow_atTop hd.ne').comp Real.tendsto_log_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : T ≠ 0 := by linarith
    field_simp
  have htail_ev := (Metric.tendsto_nhds.mp htail_lim) δ hδ
  filter_upwards [eventually_ge_atTop (2 * T₀), eventually_gt_atTop (1 : ℝ), hstep, htail_ev]
    with T hT2 hT1 hstep_T htail_T
  have hTpos : 0 < T := by linarith
  set K : ℕ := ⌊T / T₀ - 1 / 2⌋₊
  set M : ℕ := ⌊2 ^ d * T⌋₊
  have hKM : K ≤ M := by
    refine Nat.floor_mono ?_
    have h1 : T / T₀ ≤ T := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    have h2 : T ≤ 2 ^ d * T := by
      have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  have hsplit : (halfIntCount (d + 1) T : ℝ) =
      (∑ m ∈ Finset.range (K + 1), (halfIntCount d (T / ((m : ℝ) + 1 / 2)) : ℝ)) +
      (∑ m ∈ Finset.Ico (K + 1) (M + 1), (halfIntCount d (T / ((m : ℝ) + 1 / 2)) : ℝ)) := by
    rw [halfIntCount_succ_eq_sum hd T, Nat.cast_sum,
      ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hKM)]
  have hmain_bounds := halfIntCount_main_sum_bounds hT₀ hT2 hih_T₀
  have htail_nn : 0 ≤ ∑ m ∈ Finset.Ico (K + 1) (M + 1),
      (halfIntCount d (T / ((m : ℝ) + 1 / 2)) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have htail_ub := halfIntCount_tail_sum_le hd hT₀ hT2
  have hfac : ((d - 1)! : ℝ) * (d : ℝ) = (d ! : ℝ) := by
    have : (d - 1)! * d = d ! := by
      have hsucc : (d - 1) + 1 = d := Nat.sub_add_cancel hd
      calc (d - 1)! * d = d * (d - 1)! := mul_comm _ _
        _ = ((d - 1) + 1) * (d - 1)! := by rw [hsucc]
        _ = ((d - 1) + 1)! := (Nat.factorial_succ (d - 1)).symm
        _ = d ! := by rw [hsucc]
    exact_mod_cast this
  have hcomb : (T / ((d - 1)! : ℝ)) * ((Real.log T) ^ d / d) =
      T * (Real.log T) ^ d / (d ! : ℝ) := by rw [← hfac]; ring
  set D : ℝ := T * (Real.log T) ^ d / (d ! : ℝ)
  have hD_pos : 0 < D := by have := Real.log_pos hT1; positivity
  have hmain_lower : (1 - δ) * (1 - δ) * D ≤ (halfIntCount (d + 1) T : ℝ) := by
    have h1 : (T / ((d - 1)! : ℝ)) * ((1 - δ) * ((Real.log T) ^ d / d)) ≤
        (T / ((d - 1)! : ℝ)) * (∑ m ∈ Finset.range (K + 1),
          ((m : ℝ) + 1 / 2)⁻¹ * (Real.log (T / ((m : ℝ) + 1 / 2))) ^ (d - 1)) :=
      mul_le_mul_of_nonneg_left hstep_T.1 (div_nonneg hTpos.le (Nat.cast_nonneg ((d - 1)!)))
    have h2 : (1 - δ) * D ≤ (T / ((d - 1)! : ℝ)) * (∑ m ∈ Finset.range (K + 1),
        ((m : ℝ) + 1 / 2)⁻¹ * (Real.log (T / ((m : ℝ) + 1 / 2))) ^ (d - 1)) := by
      linarith [show (1 - δ) * D = (T / ((d - 1)! : ℝ)) * ((1 - δ) * ((Real.log T) ^ d / d)) by
        rw [← hcomb]; ring]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - δ)
    linarith [hmain_bounds.1, hsplit, htail_nn]
  have hmain_upper : (halfIntCount (d + 1) T : ℝ) ≤ ((1 + δ) * (1 + δ) + δ) * D := by
    have h1 : (T / ((d - 1)! : ℝ)) * (∑ m ∈ Finset.range (K + 1),
        ((m : ℝ) + 1 / 2)⁻¹ * (Real.log (T / ((m : ℝ) + 1 / 2))) ^ (d - 1)) ≤
        (T / ((d - 1)! : ℝ)) * ((1 + δ) * ((Real.log T) ^ d / d)) :=
      mul_le_mul_of_nonneg_left hstep_T.2 (div_nonneg hTpos.le (Nat.cast_nonneg ((d - 1)!)))
    have h2 : (T / ((d - 1)! : ℝ)) * (∑ m ∈ Finset.range (K + 1),
        ((m : ℝ) + 1 / 2)⁻¹ * (Real.log (T / ((m : ℝ) + 1 / 2))) ^ (d - 1)) ≤ (1 + δ) * D := by
      linarith [show (1 + δ) * D = (T / ((d - 1)! : ℝ)) * ((1 + δ) * ((Real.log T) ^ d / d)) by
        rw [← hcomb]; ring]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + δ)
    have htail_bd : (2 ^ d * T + 1) * (halfIntCount d T₀ : ℝ) ≤ δ * D := by
      rw [Real.dist_eq, sub_zero, abs_lt] at htail_T
      exact ((div_lt_iff₀ hD_pos).mp htail_T.2).le
    linarith [hmain_bounds.2, hsplit, htail_ub, htail_bd]
  have hratio_lower : 1 - ε < (halfIntCount (d + 1) T : ℝ) / D := by
    have h1 : 1 - 2 * δ ≤ (1 - δ) * (1 - δ) := by nlinarith
    exact (by linarith : 1 - ε < (1 - δ) * (1 - δ)).trans_le ((le_div_iff₀ hD_pos).mpr hmain_lower)
  have hratio_upper : (halfIntCount (d + 1) T : ℝ) / D < 1 + ε := by
    have h1 : (1 + δ) * (1 + δ) + δ ≤ 1 + 4 * δ := by nlinarith [hδ.le, hδ4]
    exact ((div_le_iff₀ hD_pos).mpr hmain_upper).trans_lt (by linarith)
  dsimp only [Pi.div_apply]
  dsimp only [D] at hratio_lower hratio_upper
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Non-strict hyperbolic divisor-counting asymptotic: for every `d ≥ 1`,
`halfIntCount d T ~ T * (Real.log T) ^ (d - 1) / (d - 1)!` as `T → ∞`. -/
theorem halfIntCount_isEquivalent (d : ℕ) (hd : 0 < d) :
    (fun T : ℝ ↦ (halfIntCount d T : ℝ)) ~[atTop]
      fun T ↦ T * (Real.log T) ^ (d - 1) / ((d - 1)! : ℝ) := by
  induction d, hd using Nat.le_induction with
  | base => simpa using halfIntCount_one_isEquivalent
  | succ d hd ih => simpa only [Nat.add_sub_cancel] using halfIntCount_succ_isEquivalent hd ih

/-- Strict hyperbolic divisor-counting asymptotic: for every `d ≥ 1`,
`halfIntStrictCount d T ~ T * (Real.log T) ^ (d - 1) / (d - 1)!` as `T → ∞`. -/
theorem halfIntStrictCount_isEquivalent (d : ℕ) (hd : 0 < d) :
    (fun T : ℝ ↦ (halfIntStrictCount d T : ℝ)) ~[atTop]
      fun T ↦ T * (Real.log T) ^ (d - 1) / ((d - 1)! : ℝ) := by
  let M : ℝ → ℝ := fun T ↦ T * (Real.log T) ^ (d - 1) / ((d - 1)! : ℝ)
  have hM_ne : ∀ᶠ T : ℝ in atTop, M T ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have := Real.log_pos hT; positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hM_ne]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη_eps : 2 * η ≤ ε := by linarith [min_le_left (ε / 2) (1 / 2)]
  set c : ℝ := 1 - η
  have hc_pos : 0 < c := by linarith
  have hc_lt1 : c < 1 := by linarith
  have hcount := (Asymptotics.isEquivalent_iff_tendsto_one hM_ne).mp
    (halfIntCount_isEquivalent d hd)
  have hcount_c := hcount.comp (tendsto_id.const_mul_atTop hc_pos)
  have hM_ratio : Tendsto (fun T : ℝ ↦ M (c * T) / M T) atTop (𝓝 c) := by
    have hlog_rat : Tendsto (fun T : ℝ ↦ (Real.log (c * T)) ^ (d - 1) / (Real.log T) ^ (d - 1))
        atTop (𝓝 1) := by
      refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp
        (isEquivalent_log_const_mul_pow hc_pos _)
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      exact pow_ne_zero _ (Real.log_pos hT).ne'
    have hmul := (tendsto_const_nhds (x := c)).mul hlog_rat
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : T ≠ 0 := by linarith
    have hlog0 : Real.log T ≠ 0 := (Real.log_pos hT).ne'
    dsimp only [M]; field_simp
  have hcomp_lim : Tendsto (fun T : ℝ ↦ (halfIntCount d (c * T) : ℝ) / M T) atTop (𝓝 c) := by
    have hprod := hcount_c.mul hM_ratio
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 / c)] with T hT
    have hcT : 1 < c * T := by
      have : 1 / c * c = 1 := one_div_mul_cancel hc_pos.ne'
      nlinarith
    have hMc_ne : M (c * T) ≠ 0 := by
      have := Real.log_pos hcT; dsimp only [M]; positivity
    dsimp only [Function.comp_apply, Pi.div_apply, id_eq]
    field_simp
  have h1 := (Metric.tendsto_nhds.mp hcount) ε hε
  have h2 := (Metric.tendsto_nhds.mp hcomp_lim) η hη_pos
  filter_upwards [eventually_gt_atTop (1 : ℝ), h1, h2] with T hT1 hup hlow
  have hTpos : 0 < T := by linarith
  have hMpos : 0 < M T := by have := Real.log_pos hT1; dsimp only [M]; positivity
  have hle_strict : halfIntCount d (c * T) ≤ halfIntStrictCount d T :=
    Set.ncard_le_ncard (fun _ hk ↦ lt_of_le_of_lt hk (mul_lt_of_lt_one_left hTpos hc_lt1))
      (finite_setOf_halfIntProd_lt d hd T)
  have hstrict_le : halfIntStrictCount d T ≤ halfIntCount d T :=
    halfIntStrictCount_le_halfIntCount d hd T
  dsimp only [Pi.div_apply] at hup ⊢
  rw [Real.dist_eq, abs_lt] at hup hlow ⊢
  have hlow_r : c - η < (halfIntStrictCount d T : ℝ) / M T := by
    have hle_r : (halfIntCount d (c * T) : ℝ) / M T ≤ (halfIntStrictCount d T : ℝ) / M T :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_strict) hMpos.le
    linarith
  have hup_r : (halfIntStrictCount d T : ℝ) / M T < 1 + ε := by
    have hle_r : (halfIntStrictCount d T : ℝ) / M T ≤ (halfIntCount d T : ℝ) / M T :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hstrict_le) hMpos.le
    linarith
  constructor <;> linarith

end DivisorAsymptotic

/-! ### 3. Inversion to `TauCeti.decreasingRearrangement` -/

section Inversion

private theorem decreasingRearrangement_halfShiftSingular_pos {d : ℕ} (hd : 0 < d) (n : ℕ) :
    0 < TauCeti.decreasingRearrangement (halfShiftSingular d) n := by
  have hbdd : BddAbove (Set.range (halfShiftSingular d)) :=
    (tendsto_halfShiftSingular_cofinite d hd).bddAbove_range_of_cofinite
  let f : Fin (n + 1) → (Fin d → ℕ) := fun m _ ↦ m.1
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    ext; exact congrArg (fun g : Fin d → ℕ ↦ g ⟨0, hd⟩) hab
  let s : Finset (Fin d → ℕ) := Finset.univ.image f
  have hs_card : s.card = n + 1 := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have ha_pos : 0 < s.inf' hs_ne (halfShiftSingular d) :=
    (Finset.lt_inf'_iff hs_ne).mpr fun k _ ↦ halfShiftSingular_pos d k
  exact ha_pos.trans_le (TauCeti.le_decreasingRearrangement hbdd hs_card fun k hk ↦
    Finset.inf'_le _ hk)

private theorem halfIntStrictCount_le_pred_of_rearrangement {d : ℕ} (hd : 0 < d)
    {j : ℕ} (hj : 0 < j) :
    halfIntStrictCount d
        (π ^ d * TauCeti.decreasingRearrangement (halfShiftSingular d) (j - 1))⁻¹ ≤ j := by
  set n : ℕ := j - 1
  set s_n : ℝ := TauCeti.decreasingRearrangement (halfShiftSingular d) n
  have hs_pos : 0 < s_n := decreasingRearrangement_halfShiftSingular_pos hd n
  have hbdd : BddAbove (Set.range (halfShiftSingular d)) :=
    (tendsto_halfShiftSingular_cofinite d hd).bddAbove_range_of_cofinite
  have hset_eq : {k : Fin d → ℕ | halfIntProd d k < (π ^ d * s_n)⁻¹} =
      {k : Fin d → ℕ | s_n < halfShiftSingular d k} := by
    ext k
    simp only [Set.mem_ofPred_eq, halfShiftSingular_apply]
    have hprod_pos : 0 < π ^ d * halfIntProd d k :=
      mul_pos (pow_pos Real.pi_pos d) (halfIntProd_pos d k)
    rw [lt_inv_comm₀ hs_pos hprod_pos, ← lt_div_iff₀' (pow_pos Real.pi_pos d),
      div_eq_mul_inv, ← mul_inv, mul_comm s_n]
  have hfin : {k : Fin d → ℕ | s_n < halfShiftSingular d k}.Finite := by
    rw [← hset_eq]; exact finite_setOf_halfIntProd_lt d hd _
  have hcard : hfin.toFinset.card ≤ n :=
    TauCeti.card_le_of_forall_decreasingRearrangement_lt hbdd fun k hk ↦
      hfin.mem_toFinset.mp hk
  rw [halfIntStrictCount_apply, hset_eq, ← hfin.coe_toFinset, Set.ncard_coe_finset]
  omega

private theorem le_halfIntCount_of_rearrangement {d : ℕ} (hd : 0 < d) {j : ℕ} (hj : 0 < j) :
    j ≤ halfIntCount d
      (π ^ d * TauCeti.decreasingRearrangement (halfShiftSingular d) (j - 1))⁻¹ := by
  classical
  set n : ℕ := j - 1
  set s_n : ℝ := TauCeti.decreasingRearrangement (halfShiftSingular d) n
  have hs_pos : 0 < s_n := decreasingRearrangement_halfShiftSingular_pos hd n
  have hbdd : BddAbove (Set.range (halfShiftSingular d)) :=
    (tendsto_halfShiftSingular_cofinite d hd).bddAbove_range_of_cofinite
  have hfin : {k : Fin d → ℕ | s_n / 2 < halfShiftSingular d k}.Finite := by
    have hle := (tendsto_halfShiftSingular_cofinite d hd).eventually_lt_const (half_pos hs_pos)
    rw [Filter.eventually_cofinite] at hle
    exact hle.subset fun k hk hlt ↦ (not_lt.mpr hk.le) hlt
  let B : Finset (Fin d → ℕ) := hfin.toFinset.filter fun k ↦ halfShiftSingular d k < s_n
  have hgap : ∃ b : ℝ, 0 ≤ b ∧ b < s_n ∧
      ∀ k : Fin d → ℕ, b < halfShiftSingular d k → s_n ≤ halfShiftSingular d k := by
    by_cases hB : B.Nonempty
    · refine ⟨B.sup' hB (halfShiftSingular d), ?_, ?_, fun k hk ↦ ?_⟩
      · obtain ⟨k₀, hk₀⟩ := hB
        exact (halfShiftSingular_nonneg d k₀).trans (Finset.le_sup' _ hk₀)
      · exact (Finset.sup'_lt_iff hB).mpr fun k hk ↦ (Finset.mem_filter.mp hk).2
      · by_contra! hlt
        have hk_mem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr <| by
          obtain ⟨k₀, hk₀⟩ := hB
          exact (hfin.mem_toFinset.mp (Finset.mem_filter.mp hk₀).1).trans
            ((Finset.le_sup' (halfShiftSingular d) hk₀).trans_lt hk)
        exact hk.not_ge (Finset.le_sup' (halfShiftSingular d) (Finset.mem_filter.mpr ⟨hk_mem, hlt⟩))
    · refine ⟨s_n / 2, (half_pos hs_pos).le, half_lt_self hs_pos, fun k hk ↦ ?_⟩
      by_contra! hlt
      exact hB ⟨k, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hk, hlt⟩⟩
  obtain ⟨b, hb0, hb_lt, hgap_b⟩ := hgap
  obtain ⟨u, hu_card, hu_gt⟩ := (TauCeti.lt_decreasingRearrangement_iff hbdd hb0 n).mp hb_lt
  have hsub : (u : Set (Fin d → ℕ)) ⊆ {k : Fin d → ℕ | halfIntProd d k ≤ (π ^ d * s_n)⁻¹} := by
    intro k hk
    have hle : s_n ≤ halfShiftSingular d k := hgap_b k (hu_gt k hk)
    simp only [Set.mem_ofPred_eq, halfShiftSingular_apply] at hle ⊢
    have hprod_pos : 0 < π ^ d * halfIntProd d k :=
      mul_pos (pow_pos Real.pi_pos d) (halfIntProd_pos d k)
    have h1 := (le_inv_comm₀ hs_pos hprod_pos).mp hle
    rw [← le_div_iff₀' (pow_pos Real.pi_pos d), div_eq_mul_inv, ← mul_inv, mul_comm s_n] at h1
    exact h1
  have hnc : u.card ≤ halfIntCount d (π ^ d * s_n)⁻¹ := by
    rw [halfIntCount_apply, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (finite_setOf_halfIntProd_le d hd _)
  omega

/-- Inversion of the divisor-counting asymptotic to `TauCeti.decreasingRearrangement`:
for every `d ≥ 1`, `s_{j - 1} ~ ((d - 1)! * π ^ d)⁻¹ * (Real.log j) ^ (d - 1) / j` as `j → ∞`. -/
theorem decreasingRearrangement_halfShiftSingular_isEquivalent (d : ℕ) (hd : 0 < d) :
    (fun j : ℕ ↦ TauCeti.decreasingRearrangement (halfShiftSingular d) (j - 1)) ~[atTop]
      fun j : ℕ ↦ (((d - 1)! : ℝ) * π ^ d)⁻¹ * (Real.log j) ^ (d - 1) / j := by
  let s : ℕ → ℝ := fun j ↦ TauCeti.decreasingRearrangement (halfShiftSingular d) (j - 1)
  let T : ℕ → ℝ := fun j ↦ (π ^ d * s j)⁻¹
  let L : ℝ → ℝ := fun u ↦ u * (Real.log u) ^ (d - 1) / ((d - 1)! : ℝ)
  have hs_pos : ∀ j : ℕ, 0 < s j := fun j ↦ decreasingRearrangement_halfShiftSingular_pos hd (j - 1)
  have hs_zero : Tendsto s atTop (𝓝 0) :=
    (TauCeti.tendsto_decreasingRearrangement (tendsto_halfShiftSingular_cofinite d hd)).comp
      (tendsto_sub_atTop_nat 1)
  have hT_atTop : Tendsto T atTop atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun j ↦ mul_pos (pow_pos Real.pi_pos d) (hs_pos j))
    simpa using (tendsto_const_nhds (x := π ^ d)).mul hs_zero
  have hL_ne : ∀ᶠ j : ℕ in atTop, L (T j) ≠ 0 := by
    filter_upwards [hT_atTop.eventually_gt_atTop 1] with j hj
    have := Real.log_pos hj; dsimp only [L]; positivity
  have hcount_T : (fun j : ℕ ↦ (halfIntCount d (T j) : ℝ)) ~[atTop] fun j ↦ L (T j) :=
    (halfIntCount_isEquivalent d hd).comp_tendsto hT_atTop
  have hstrict_T : (fun j : ℕ ↦ (halfIntStrictCount d (T j) : ℝ)) ~[atTop] fun j ↦ L (T j) :=
    (halfIntStrictCount_isEquivalent d hd).comp_tendsto hT_atTop
  have hj_ratio : Tendsto (fun j : ℕ ↦ (j : ℝ) / L (T j)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((Asymptotics.isEquivalent_iff_tendsto_one hL_ne).mp hstrict_T)
      ((Asymptotics.isEquivalent_iff_tendsto_one hL_ne).mp hcount_T) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, hT_atTop.eventually_gt_atTop 1] with j hj hTj
      have hL_pos : 0 < L (T j) := by have := Real.log_pos hTj; dsimp only [L]; positivity
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (halfIntStrictCount_le_pred_of_rearrangement hd hj)) hL_pos.le
    · filter_upwards [eventually_ge_atTop 1, hT_atTop.eventually_gt_atTop 1] with j hj hTj
      have hL_pos : 0 < L (T j) := by have := Real.log_pos hTj; dsimp only [L]; positivity
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (le_halfIntCount_of_rearrangement hd hj)) hL_pos.le
  have hj_equiv : (fun j : ℕ ↦ (j : ℝ)) ~[atTop] fun j ↦ L (T j) :=
    Asymptotics.isEquivalent_of_tendsto_one hj_ratio
  have hlog_LT : (fun j : ℕ ↦ Real.log (L (T j))) ~[atTop] fun j : ℕ ↦ Real.log (T j) := by
    have hT_ne : ∀ᶠ j : ℕ in atTop, Real.log (T j) ≠ 0 := by
      filter_upwards [hT_atTop.eventually_gt_atTop 1] with j hj
      exact (Real.log_pos hj).ne'
    rw [Asymptotics.isEquivalent_iff_tendsto_one hT_ne]
    have hloglog : Tendsto (fun j : ℕ ↦ Real.log (Real.log (T j)) / Real.log (T j))
        atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (Real.tendsto_log_atTop.comp hT_atTop)
    have hconst : Tendsto (fun j : ℕ ↦ Real.log ((d - 1)! : ℝ) / Real.log (T j)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hT_atTop)
    have hlim : Tendsto (fun j : ℕ ↦
        1 + ((d - 1 : ℕ) : ℝ) * (Real.log (Real.log (T j)) / Real.log (T j)) -
          Real.log ((d - 1)! : ℝ) / Real.log (T j)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.mul hloglog)).sub hconst
    refine hlim.congr' ?_
    filter_upwards [hT_atTop.eventually_gt_atTop 1] with j hj
    have hTj_pos : 0 < T j := zero_lt_one.trans hj
    have hlog_pos : 0 < Real.log (T j) := Real.log_pos hj
    have hfact_pos : (0 : ℝ) < ((d - 1)! : ℝ) := by positivity
    dsimp only [L, Pi.div_apply]
    rw [Real.log_div (mul_pos hTj_pos (pow_pos hlog_pos _)).ne' hfact_pos.ne',
      Real.log_mul hTj_pos.ne' (pow_pos hlog_pos _).ne', Real.log_pow]
    field_simp
  have hlog_eq : (fun j : ℕ ↦ Real.log (T j)) ~[atTop] fun j : ℕ ↦ Real.log (j : ℝ) :=
    hlog_LT.symm.trans (Asymptotics.IsEquivalent.log hj_equiv.symm tendsto_natCast_atTop_atTop)
  have hcomb :
      (fun j : ℕ ↦ (((d - 1)! : ℝ) * π ^ d)⁻¹ * (Real.log (T j)) ^ (d - 1) / L (T j)) ~[atTop]
        fun j : ℕ ↦ (((d - 1)! : ℝ) * π ^ d)⁻¹ * (Real.log (j : ℝ)) ^ (d - 1) / (j : ℝ) :=
    ((Asymptotics.IsEquivalent.refl).mul (hlog_eq.pow (d - 1))).div hj_equiv.symm
  refine hcomb.congr_left ?_
  filter_upwards [hT_atTop.eventually_gt_atTop 1] with j hj
  have hlog_ne : Real.log (T j) ≠ 0 := (Real.log_pos hj).ne'
  have hpi_ne : π ^ d ≠ 0 := (pow_pos Real.pi_pos d).ne'
  have hs_ne : s j ≠ 0 := (hs_pos j).ne'
  dsimp only [L, T, s]
  rw [show (((d - 1)! : ℝ) * π ^ d)⁻¹ *
        Real.log (π ^ d * TauCeti.decreasingRearrangement (halfShiftSingular d) (j - 1))⁻¹ ^
          (d - 1) /
      ((π ^ d * TauCeti.decreasingRearrangement (halfShiftSingular d) (j - 1))⁻¹ *
        Real.log (π ^ d * TauCeti.decreasingRearrangement (halfShiftSingular d) (j - 1))⁻¹ ^
          (d - 1) / ((d - 1)! : ℝ)) =
      TauCeti.decreasingRearrangement (halfShiftSingular d) (j - 1) from by
    have hpow_ne :
        Real.log (1 / (π ^ d * TauCeti.decreasingRearrangement (halfShiftSingular d) (j - 1))) ^
          (d - 1) ≠ 0 := by
      simpa only [one_div] using pow_ne_zero (d - 1) hlog_ne
    have hfact_ne : ((d - 1)! : ℝ) ≠ 0 := by positivity
    field_simp]

/-- Asymptotic polynomial decay degree: `-Real.log (s_{j - 1}) / Real.log j → 1` as `j → ∞`. -/
theorem decreasingRearrangement_halfShiftSingular_atTop_degree (d : ℕ) (hd : 0 < d) :
    Tendsto (fun j : ℕ ↦
      -Real.log (TauCeti.decreasingRearrangement (halfShiftSingular d) (j - 1)) / Real.log j)
      atTop (𝓝 1) := by
  obtain ⟨q, hq_lim, hq_eq⟩ :=
    (decreasingRearrangement_halfShiftSingular_isEquivalent d hd).exists_eq_mul
  set c : ℝ := (((d - 1)! : ℝ) * π ^ d)⁻¹
  have hc_pos : 0 < c := by positivity
  have hlog_q : Tendsto (fun j : ℕ ↦ Real.log (q j) / Real.log j) atTop (𝓝 0) :=
    (show Tendsto (fun j : ℕ ↦ Real.log (q j)) atTop (𝓝 0) by
      simpa using hq_lim.log one_ne_zero).div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog_c : Tendsto (fun j : ℕ ↦ Real.log c / Real.log j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hloglog : Tendsto (fun j : ℕ ↦ ((d - 1 : ℕ) : ℝ) * (Real.log (Real.log j) / Real.log j))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hlim : Tendsto (fun j : ℕ ↦
      -(Real.log (q j) / Real.log j) - Real.log c / Real.log j -
        ((d - 1 : ℕ) : ℝ) * (Real.log (Real.log j) / Real.log j) + 1) atTop (𝓝 1) := by
    simpa using (((hlog_q.neg.sub hlog_c).sub hloglog).add (tendsto_const_nhds (x := (1 : ℝ))))
  refine hlim.congr' ?_
  filter_upwards [hq_eq, hq_lim.eventually_const_lt zero_lt_one, eventually_ge_atTop 2]
    with j hj hq_pos hj2
  have hj_pos : (0 : ℝ) < j := by positivity
  have hj_gt1 : (1 : ℝ) < j := by exact_mod_cast hj2
  have hlog_pos : 0 < Real.log j := Real.log_pos hj_gt1
  have hpow_pos : 0 < (Real.log j) ^ (d - 1) := pow_pos hlog_pos (d - 1)
  dsimp only [Pi.mul_apply] at hj
  rw [hj, Real.log_mul hq_pos.ne' (div_pos (mul_pos hc_pos hpow_pos) hj_pos).ne',
    Real.log_div (mul_pos hc_pos hpow_pos).ne' hj_pos.ne',
    Real.log_mul hc_pos.ne' hpow_pos.ne', Real.log_pow]
  field_simp; ring

end Inversion

/-! ### 4. Stirling Equivalence and Two-Sided Exponential Prefactor Scaling -/

section StirlingScaling

/-- Stirling equivalence for the leading singular-value prefactor `((d - 1)! * π ^ d)⁻¹`
as `d → ∞`. -/
theorem inv_factorial_mul_pi_pow_isEquivalent :
    (fun d : ℕ ↦ (((d - 1)! : ℝ) * π ^ d)⁻¹) ~[atTop]
      fun d : ℕ ↦
        (π * Real.sqrt (2 * π))⁻¹ * (Real.sqrt ((d : ℝ) - 1))⁻¹ *
          (Real.exp 1 / (π * ((d : ℝ) - 1))) ^ (d - 1) := by
  have hstirl : (fun d : ℕ ↦ ((d - 1)! : ℝ)) ~[atTop]
      fun d : ℕ ↦
        Real.sqrt (2 * ((d : ℝ) - 1) * π) * (((d : ℝ) - 1) / Real.exp 1) ^ (d - 1) := by
    refine (Stirling.factorial_isEquivalent_stirling.comp_tendsto
      (tendsto_sub_atTop_nat 1)).congr_right ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    simp only [Function.comp_apply, Nat.cast_sub hd, Nat.cast_one]
  have hmul : (fun d : ℕ ↦ ((d - 1)! : ℝ) * π ^ d) ~[atTop]
      fun d : ℕ ↦
        (π * Real.sqrt (2 * π)) * Real.sqrt ((d : ℝ) - 1) *
          (π * ((d : ℝ) - 1) / Real.exp 1) ^ (d - 1) := by
    refine (hstirl.mul (Asymptotics.IsEquivalent.refl (u := fun d : ℕ ↦ π ^ d))).congr_right ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hsqrt : Real.sqrt (2 * ((d : ℝ) - 1) * π) =
        Real.sqrt (2 * π) * Real.sqrt ((d : ℝ) - 1) := by
      rw [show 2 * ((d : ℝ) - 1) * π = (2 * π) * ((d : ℝ) - 1) by ring,
        Real.sqrt_mul (by positivity)]
    have hpow : π ^ d = π * π ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    dsimp only [Pi.mul_apply]
    rw [hsqrt, hpow, mul_assoc (Real.sqrt (2 * π) * Real.sqrt ((d : ℝ) - 1)) _ (π * π ^ (d - 1)),
      mul_left_comm ((((d : ℝ) - 1) / Real.exp 1) ^ (d - 1)) π (π ^ (d - 1)),
      ← mul_pow, show ((d : ℝ) - 1) / Real.exp 1 * π = π * ((d : ℝ) - 1) / Real.exp 1 by ring]
    ring
  refine hmul.inv.congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with d _
  rw [Pi.inv_apply, mul_inv, mul_inv, ← inv_pow, inv_div]

/-- Two-sided Θ-equivalence dropping the constant factor `(π * Real.sqrt (2 * π))⁻¹`. -/
theorem inv_factorial_mul_pi_pow_isTheta :
    (fun d : ℕ ↦ (((d - 1)! : ℝ) * π ^ d)⁻¹) =Θ[atTop]
      fun d : ℕ ↦
        (Real.sqrt ((d : ℝ) - 1))⁻¹ * (Real.exp 1 / (π * ((d : ℝ) - 1))) ^ (d - 1) := by
  have hc : (π * Real.sqrt (2 * π))⁻¹ ≠ 0 := by positivity
  have h1 : (fun d : ℕ ↦ (((d - 1)! : ℝ) * π ^ d)⁻¹) =Θ[atTop]
      fun d : ℕ ↦
        (π * Real.sqrt (2 * π))⁻¹ *
          ((Real.sqrt ((d : ℝ) - 1))⁻¹ * (Real.exp 1 / (π * ((d : ℝ) - 1))) ^ (d - 1)) :=
    inv_factorial_mul_pi_pow_isEquivalent.isTheta.trans_eventuallyEq
      (Eventually.of_forall fun d ↦ by ring)
  exact (Asymptotics.isTheta_const_mul_right hc).mp h1

end StirlingScaling

/-! ### 5. Hilbert–Schmidt $\ell^2$-Tail and Weak-Tractability Bounds -/

section WeakTractability

private theorem hasSum_inv_succ_sub :
    HasSum (fun m : ℕ ↦ (m + 1 : ℝ)⁻¹ - (m + 2 : ℝ)⁻¹) 1 := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ ?_) 1 |>.mpr ?_
  · exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
  · have hsum (N : ℕ) :
        ∑ m ∈ Finset.range N, ((m + 1 : ℝ)⁻¹ - (m + 2 : ℝ)⁻¹) = 1 - ((N + 1 : ℕ) : ℝ)⁻¹ := by
      have h := Finset.sum_range_sub' (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) N
      simpa [show ∀ m : ℕ, ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 by intro m; push_cast; ring,
        show ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by intro m; push_cast; ring] using h
    simp_rw [hsum]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop)

private theorem halfShiftInv_succ_sq_le (m : ℕ) :
    halfShiftInv (m + 1) ^ 2 ≤ π⁻¹ ^ 2 * ((m + 1 : ℝ)⁻¹ - (m + 2 : ℝ)⁻¹) := by
  have hge : ((m : ℝ) + 1) * ((m : ℝ) + 2) ≤ ((m + 1 : ℕ) + 1 / 2 : ℝ) ^ 2 := by
    push_cast; nlinarith
  have hinv : (((m + 1 : ℕ) + 1 / 2 : ℝ) ^ 2)⁻¹ ≤ ((m + 1 : ℝ)⁻¹ - (m + 2 : ℝ)⁻¹) := by
    have hsub : (m + 1 : ℝ)⁻¹ - (m + 2 : ℝ)⁻¹ = (((m : ℝ) + 1) * ((m : ℝ) + 2))⁻¹ := by
      field_simp; ring
    rw [hsub]
    exact inv_anti₀ (by positivity) hge
  calc
    halfShiftInv (m + 1) ^ 2 = π⁻¹ ^ 2 * (((m + 1 : ℕ) + 1 / 2 : ℝ) ^ 2)⁻¹ := by
      rw [halfShiftInv_apply, halfShiftAtom_apply, mul_inv, mul_pow, inv_pow]; ring
    _ ≤ π⁻¹ ^ 2 * ((m + 1 : ℝ)⁻¹ - (m + 2 : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hinv (by positivity)

/-- Summability of the squared 1D Volterra singular values `halfShiftInv k ^ 2`. -/
theorem summable_halfShiftInv_sq : Summable (fun k : ℕ ↦ halfShiftInv k ^ 2) := by
  have hshift : Summable (fun m : ℕ ↦ halfShiftInv (m + 1) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) halfShiftInv_succ_sq_le
      (hasSum_inv_succ_sub.summable.mul_left (π⁻¹ ^ 2))
  exact (summable_nat_add_iff 1).mp hshift

/-- Explicit Hilbert–Schmidt upper bound `∑' k, halfShiftInv k ^ 2 ≤ 5 / 9`. -/
theorem tsum_halfShiftInv_sq_le : ∑' k : ℕ, halfShiftInv k ^ 2 ≤ 5 / 9 := by
  have h0 : halfShiftInv 0 ^ 2 = 4 / π ^ 2 := by
    rw [halfShiftInv_apply, halfShiftAtom_apply]; norm_num; ring
  have hshift : ∑' m : ℕ, halfShiftInv (m + 1) ^ 2 ≤ 1 / π ^ 2 := by
    have hs1 : Summable (fun m : ℕ ↦ halfShiftInv (m + 1) ^ 2) :=
      (summable_nat_add_iff 1).mpr summable_halfShiftInv_sq
    have hs2 := hasSum_inv_succ_sub.mul_left (π⁻¹ ^ 2)
    calc
      ∑' m : ℕ, halfShiftInv (m + 1) ^ 2
        ≤ ∑' m : ℕ, π⁻¹ ^ 2 * ((m + 1 : ℝ)⁻¹ - (m + 2 : ℝ)⁻¹) :=
          hs1.tsum_le_tsum halfShiftInv_succ_sq_le hs2.summable
      _ = 1 / π ^ 2 := by rw [hs2.tsum_eq]; ring
  have hpi2 : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three]
  calc
    ∑' k : ℕ, halfShiftInv k ^ 2
      = halfShiftInv 0 ^ 2 + ∑' m : ℕ, halfShiftInv (m + 1) ^ 2 :=
        summable_halfShiftInv_sq.tsum_eq_zero_add
    _ ≤ 4 / π ^ 2 + 1 / π ^ 2 := by linarith
    _ = 5 / π ^ 2 := by ring
    _ ≤ 5 / 9 := by gcongr

private theorem summable_and_tsum_halfShiftSingular_sq (d : ℕ) :
    Summable (fun k : Fin d → ℕ ↦ halfShiftSingular d k ^ 2) ∧
      ∑' k : Fin d → ℕ, halfShiftSingular d k ^ 2 = (∑' m : ℕ, halfShiftInv m ^ 2) ^ d := by
  induction d with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype, Finset.univ_unique]
    simp
  | succ d ih =>
    let e : ℕ × (Fin d → ℕ) ≃ (Fin (d + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun k ↦ (k 0, Fin.tail k)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun k ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i }
    have hprod_sum : Summable (fun p : ℕ × (Fin d → ℕ) ↦
        halfShiftInv p.1 ^ 2 * halfShiftSingular d p.2 ^ 2) :=
      summable_halfShiftInv_sq.mul_of_nonneg ih.1 (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
    have hcomp : (fun p : ℕ × (Fin d → ℕ) ↦ halfShiftSingular (d + 1) (e p) ^ 2) =
        fun p ↦ halfShiftInv p.1 ^ 2 * halfShiftSingular d p.2 ^ 2 := by
      ext ⟨m, k⟩
      dsimp only [e, Equiv.coe_fn_mk]
      rw [halfShiftSingular_cons, mul_pow]
    have hsum : Summable (fun k : Fin (d + 1) → ℕ ↦ halfShiftSingular (d + 1) k ^ 2) :=
      e.summable_iff.mp (by simpa [Function.comp_def, hcomp] using hprod_sum)
    have htsum : ∑' k : Fin (d + 1) → ℕ, halfShiftSingular (d + 1) k ^ 2 =
        (∑' m : ℕ, halfShiftInv m ^ 2) ^ (d + 1) := by
      rw [← e.tsum_eq, hcomp, ← summable_halfShiftInv_sq.tsum_mul_tsum ih.1 hprod_sum, ih.2,
        pow_succ']
    exact ⟨hsum, htsum⟩

/-- Summability of squared $d$-dimensional singular values `halfShiftSingular d k ^ 2`. -/
theorem summable_halfShiftSingular_sq (d : ℕ) :
    Summable (fun k : Fin d → ℕ ↦ halfShiftSingular d k ^ 2) :=
  (summable_and_tsum_halfShiftSingular_sq d).1

/-- Exact tensor-power Hilbert–Schmidt bound
`∑' k : Fin d → ℕ, halfShiftSingular d k ^ 2 ≤ (5 / 9 : ℝ) ^ d`. -/
theorem tsum_halfShiftSingular_sq_le (d : ℕ) :
    (∑' k : Fin d → ℕ, halfShiftSingular d k ^ 2) ≤ (5 / 9 : ℝ) ^ d := by
  rw [(summable_and_tsum_halfShiftSingular_sq d).2]
  exact pow_le_pow_left₀ (tsum_nonneg fun _ ↦ sq_nonneg _) tsum_halfShiftInv_sq_le d

/-- Tail bound `((n : ℝ) + 1) * (s_n) ^ 2 ≤ (5 / 9) ^ d` for the decreasing rearrangement. -/
theorem decreasingRearrangement_halfShiftSingular_sq_mul_le (d n : ℕ) :
    ((n : ℝ) + 1) * TauCeti.decreasingRearrangement (halfShiftSingular d) n ^ 2 ≤
      (5 / 9 : ℝ) ^ d := by
  set s_n : ℝ := TauCeti.decreasingRearrangement (halfShiftSingular d) n
  have hbdd : BddAbove (Set.range (halfShiftSingular d)) :=
    (tendsto_halfShiftSingular_cofinite_all d).bddAbove_range_of_cofinite
  have hs_nn : 0 ≤ s_n := TauCeti.decreasingRearrangement_nonneg n
  by_contra! hlt
  have hs_pos : 0 < s_n := lt_of_le_of_ne hs_nn fun h ↦ by
    rw [← h, zero_pow two_ne_zero, mul_zero] at hlt
    exact (by positivity : (0 : ℝ) < (5 / 9 : ℝ) ^ d).not_gt hlt
  set c : ℝ := Real.sqrt ((5 / 9 : ℝ) ^ d / ((n : ℝ) + 1))
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hc_lt : c < s_n :=
    (Real.sqrt_lt' hs_pos).mpr ((div_lt_iff₀' (by positivity)).mpr hlt)
  obtain ⟨a, hca, has⟩ := exists_between hc_lt
  have ha_pos : 0 < a := hc_nn.trans_lt hca
  obtain ⟨u, hu_card, hu_gt⟩ := (TauCeti.lt_decreasingRearrangement_iff hbdd ha_pos.le n).mp has
  have hsum_le : ((n : ℝ) + 1) * a ^ 2 ≤ (5 / 9 : ℝ) ^ d := by
    calc
      ((n : ℝ) + 1) * a ^ 2 = ∑ _k ∈ u, a ^ 2 := by
        rw [Finset.sum_const, hu_card, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ k ∈ u, halfShiftSingular d k ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ ha_pos.le (hu_gt k hk).le 2
      _ ≤ ∑' k : Fin d → ℕ, halfShiftSingular d k ^ 2 :=
        (summable_halfShiftSingular_sq d).sum_le_tsum u fun _ _ ↦ sq_nonneg _
      _ ≤ (5 / 9 : ℝ) ^ d := tsum_halfShiftSingular_sq_le d
  have hsq_lt : (5 / 9 : ℝ) ^ d / ((n : ℝ) + 1) < a ^ 2 := by
    have h1 := pow_lt_pow_left₀ hca hc_nn two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at h1
  have : (5 / 9 : ℝ) ^ d < ((n : ℝ) + 1) * a ^ 2 := (div_lt_iff₀' (by positivity)).mp hsq_lt
  linarith

/-- Weak-tractability superlevel bound: if `ε < s_n`, then `n + 1 ≤ (5 / 9) ^ d / ε ^ 2`. -/
theorem halfShiftSingular_superlevel_le (d n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (h : ε < TauCeti.decreasingRearrangement (halfShiftSingular d) n) :
    ((n : ℝ) + 1) ≤ (5 / 9 : ℝ) ^ d / ε ^ 2 := by
  have hsq : ε ^ 2 ≤ TauCeti.decreasingRearrangement (halfShiftSingular d) n ^ 2 :=
    (pow_lt_pow_left₀ h hε.le two_ne_zero).le
  have hmul : ((n : ℝ) + 1) * ε ^ 2 ≤
      ((n : ℝ) + 1) * TauCeti.decreasingRearrangement (halfShiftSingular d) n ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    (hmul.trans (decreasingRearrangement_halfShiftSingular_sq_mul_le d n))

end WeakTractability

/-! ### 6. Concrete Evaluations and Decay Witnesses -/

section ConcreteWitnesses

/-- Concrete 1D counting evaluation `halfIntCount 1 2 = 2`. -/
theorem halfIntCount_one_two : halfIntCount 1 2 = 2 := by
  rw [halfIntCount_one_eq (by norm_num)]
  norm_num [Nat.floor_eq_iff]

/-- Concrete 2D counting evaluation `halfIntCount 2 1 = 3`. -/
theorem halfIntCount_two_one : halfIntCount 2 1 = 3 := by
  let S : Finset (Fin 2 → ℕ) := {fun _ ↦ 0, ![0, 1], ![1, 0]}
  have hset : {k : Fin 2 → ℕ | halfIntProd 2 k ≤ 1} = ↑S := by
    ext k
    simp only [Set.mem_ofPred_eq, halfIntProd_apply, Fin.prod_univ_two, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton, S]
    constructor
    · intro hk
      have hk0 : k 0 ≤ 1 := by
        by_contra! h
        have h0 : (2 : ℝ) + 1 / 2 ≤ (k 0 : ℝ) + 1 / 2 := by
          have : (2 : ℝ) ≤ k 0 := by exact_mod_cast h
          linarith
        have h1 : (1 / 2 : ℝ) ≤ (k 1 : ℝ) + 1 / 2 := by
          linarith [Nat.cast_nonneg (α := ℝ) (k 1)]
        nlinarith
      have hk1 : k 1 ≤ 1 := by
        by_contra! h
        have h1 : (2 : ℝ) + 1 / 2 ≤ (k 1 : ℝ) + 1 / 2 := by
          have : (2 : ℝ) ≤ k 1 := by exact_mod_cast h
          linarith
        have h0 : (1 / 2 : ℝ) ≤ (k 0 : ℝ) + 1 / 2 := by
          linarith [Nat.cast_nonneg (α := ℝ) (k 0)]
        nlinarith
      interval_cases h0 : k 0 <;> interval_cases h1 : k 1
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; ext i; fin_cases i <;> simp [h0, h1]
      · exfalso
        have hmul : ((k 0 : ℝ) + 1 / 2) * ((k 1 : ℝ) + 1 / 2) = 9 / 4 := by
          rw [h0, h1]; norm_num
        linarith
    · rintro (rfl | rfl | rfl) <;> norm_num
  have hcard : S.card = 3 := by
    have h01 : (fun _ : Fin 2 ↦ (0 : ℕ)) ≠ ![0, 1] := fun h ↦ by
      have := congrFun h 1; simp at this
    have h02 : (fun _ : Fin 2 ↦ (0 : ℕ)) ≠ ![1, 0] := fun h ↦ by
      have := congrFun h 0; simp at this
    have h12 : (![0, 1] : Fin 2 → ℕ) ≠ ![1, 0] := fun h ↦ by
      have := congrFun h 0; simp at this
    simp [S, h01, h02, h12]
  rw [halfIntCount_apply, hset, Set.ncard_coe_finset, hcard]

/-- Concrete 1D leading singular value `halfShiftSingular 1 (fun _ ↦ 0) = 2 / π`. -/
theorem halfShiftSingular_one_zero : halfShiftSingular 1 (fun _ ↦ 0) = 2 / π := by
  rw [halfShiftSingular_apply, halfIntProd_apply, Fin.prod_univ_one]
  norm_num; ring

/-- Exact 1D identification of the decreasing rearrangement with `halfShiftInv`. -/
theorem decreasingRearrangement_halfShiftSingular_one (n : ℕ) :
    TauCeti.decreasingRearrangement (halfShiftSingular 1) n = halfShiftInv n := by
  have hbdd : BddAbove (Set.range (halfShiftSingular 1)) :=
    (tendsto_halfShiftSingular_cofinite 1 zero_lt_one).bddAbove_range_of_cofinite
  let f : ℕ ↪ (Fin 1 → ℕ) := ⟨fun k _ ↦ k, fun _ _ hab ↦ congrFun hab 0⟩
  have hval (k : ℕ) : halfShiftSingular 1 (f k) = halfShiftInv k := by
    simp only [halfShiftSingular_eq_prod_halfShiftInv, Fin.prod_univ_one]; rfl
  have hle : TauCeti.decreasingRearrangement (halfShiftSingular 1) n ≤ halfShiftInv n := by
    refine TauCeti.decreasingRearrangement_le_of_card_le (halfShiftInv_nonneg n)
      (s := (Finset.range n).map f) (by simp) fun k hk ↦ ?_
    have hk_eq : k = f (k 0) := by ext i; rw [Fin.eq_zero i]; rfl
    have hk0 : n ≤ k 0 := by
      by_contra! hlt
      exact hk (Finset.mem_map.mpr ⟨k 0, Finset.mem_range.mpr hlt, hk_eq.symm⟩)
    rw [hk_eq, hval]
    exact strictAnti_halfShiftInv.antitone hk0
  have hge : halfShiftInv n ≤ TauCeti.decreasingRearrangement (halfShiftSingular 1) n := by
    refine TauCeti.le_decreasingRearrangement hbdd
      (s := (Finset.range (n + 1)).map f) (by simp) fun k hk ↦ ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hk
    rw [hval]
    exact strictAnti_halfShiftInv.antitone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  exact le_antisymm hle hge

/-- Strict decay of the 1D singular-value rearrangement. -/
theorem decreasingRearrangement_halfShiftSingular_one_strictAnti :
    StrictAnti (TauCeti.decreasingRearrangement (halfShiftSingular 1)) := fun _ _ hab ↦ by
  rw [decreasingRearrangement_halfShiftSingular_one,
    decreasingRearrangement_halfShiftSingular_one]
  exact strictAnti_halfShiftInv hab

/-- Concrete 2D leading singular value `s_0(V_2) = (2 / π) ^ 2`. -/
theorem decreasingRearrangement_halfShiftSingular_two_zero :
    TauCeti.decreasingRearrangement (halfShiftSingular 2) 0 = (2 / π) ^ 2 := by
  have hbdd : BddAbove (Set.range (halfShiftSingular 2)) :=
    (tendsto_halfShiftSingular_cofinite 2 (by norm_num)).bddAbove_range_of_cofinite
  refine le_antisymm ?_ ?_
  · exact TauCeti.decreasingRearrangement_le_of_card_le (by positivity) (s := ∅) (by simp)
      fun k _ ↦ halfShiftSingular_le 2 k
  · refine TauCeti.le_decreasingRearrangement hbdd (s := {fun _ ↦ 0}) (by simp) ?_
    intro k hk
    rw [Finset.mem_singleton.mp hk, halfShiftSingular_apply, halfIntProd_apply, Fin.prod_univ_two]
    norm_num; ring_nf; exact le_rfl

end ConcreteWitnesses

end MeasureTheory
