/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Iterated Differentiability, Weighted Derivations, and First-Order Hyers–Ulam Stability

Foundational calculus and stability theory for weighted linear ordinary differential operators on
subsets of `ℝ`:

1. **Iterated classical differentiability (`PaperLib.ODE.IsTimesDifferentiableOn`)**: recursive
   `n`-fold differentiability via `deriv`, equivalence with `Function.iterate` and
   `iteratedDeriv`, locality on open sets, and closure under linear combinations, smooth scalar
   multiplication, and smooth coordinate compositions.
2. **Weighted derivations and first-order operators (`PaperLib.ODE.weightedDeriv`,
   `PaperLib.ODE.iteratedWeightedDeriv`, `PaperLib.ODE.firstOrderWeightOp`)**: the derivation
   `(φ D)(y) = φ y'` and its iterates `(φ D)^k` on real normed spaces, and
   `(φ D + z I)(y) = φ y' + z y` on complex normed spaces, with linearity, open-set congruence,
   regularity preservation, and unit-weight identification with `iteratedDeriv`.
3. **First-order Hyers–Ulam stability (`PaperLib.ODE.HasFirstOrderHyersUlamConstantOn`,
   `PaperLib.ODE.IsFirstOrderHyersUlamStableOn`,
   `PaperLib.ODE.HasFirstOrderInhomogeneousHyersUlamConstantOn`,
   `PaperLib.ODE.IsFirstOrderInhomogeneousHyersUlamStableOn`)**: homogeneous and inhomogeneous
   quantitative and existential stability on `I ⊆ ℝ` for complex normed spaces, equivalence with
   `derivWithin` on open sets, homogeneous–inhomogeneous equivalence, and exact constant invariance
   under smooth coordinate diffeomorphisms intertwining the weights.
4. **Bourbaki majorant and Cauchy filter-limit estimate**: segmentwise and convex-set bounds
   `‖w v - w u‖ ≤ |G v - G u|` from `‖deriv w t‖ ≤ G' t`, and filter-limit proximity
   `‖c - w t‖ ≤ |L - G t|` in complete real normed spaces.
5. **Concrete witnesses**: sharp constant `K = 1` for `y' + y = 0` on `(0, ∞)` (both achievability
   and failure for all `K < 1`) and failure of Hyers–Ulam stability for `y' = 0` on `(0, ∞)`.

## Main declarations

* Iterated classical differentiability: `PaperLib.ODE.IsTimesDifferentiableOn`,
  `PaperLib.ODE.isTimesDifferentiableOn_iff_forall_iterate_deriv`,
  `PaperLib.ODE.IsTimesDifferentiableOn.congr_of_isOpen`,
  `PaperLib.ODE.IsTimesDifferentiableOn.of_contDiffOn_top`,
  `PaperLib.ODE.IsTimesDifferentiableOn.mul_of_contDiffOn_top`,
  `PaperLib.ODE.IsTimesDifferentiableOn.ofReal_mul_of_contDiffOn_top`,
  `PaperLib.ODE.IsTimesDifferentiableOn.comp_of_contDiffOn_top`.
* Weighted operators: `PaperLib.ODE.weightedDeriv`, `PaperLib.ODE.weightedDeriv_const_smul`,
  `PaperLib.ODE.iteratedWeightedDeriv`, `PaperLib.ODE.iteratedWeightedDeriv_const_smul`,
  `PaperLib.ODE.firstOrderWeightOp`, `PaperLib.ODE.firstOrderWeightOp_const_smul`,
  `PaperLib.ODE.IsTimesDifferentiableOn.weightedDeriv`,
  `PaperLib.ODE.IsTimesDifferentiableOn.iteratedWeightedDeriv`,
  `PaperLib.ODE.IsTimesDifferentiableOn.firstOrderWeightOp`,
  `PaperLib.ODE.iteratedWeightedDeriv_const_one_eq_iteratedDeriv`.
* First-order Hyers–Ulam stability: `PaperLib.ODE.HasFirstOrderHyersUlamConstantOn`,
  `PaperLib.ODE.IsFirstOrderHyersUlamStableOn`,
  `PaperLib.ODE.HasFirstOrderInhomogeneousHyersUlamConstantOn`,
  `PaperLib.ODE.IsFirstOrderInhomogeneousHyersUlamStableOn`,
  `PaperLib.ODE.hasFirstOrderHyersUlamConstantOn_iff_derivWithin_of_isOpen`,
  `PaperLib.ODE.exists_inhomogeneous_sol_norm_sub_le_of_hasFirstOrderHyersUlamConstantOn`,
  `PaperLib.ODE.hasFirstOrderInhomogeneousHyersUlamConstantOn_zero_iff`,
  `PaperLib.ODE.hasFirstOrderInhomogeneousHyersUlamConstantOn_iff_homogeneous`,
  `PaperLib.ODE.isFirstOrderInhomogeneousHyersUlamStableOn_iff_homogeneous`,
  `PaperLib.ODE.hasFirstOrderHyersUlamConstantOn_iff_of_diffeo`,
  `PaperLib.ODE.isFirstOrderHyersUlamStableOn_iff_of_diffeo`.
* Bourbaki majorant and witnesses: `PaperLib.ODE.norm_sub_le_of_norm_hasDerivAt_le_on_Icc`,
  `PaperLib.ODE.norm_sub_le_abs_of_norm_deriv_le`,
  `PaperLib.ODE.exists_tendsto_norm_sub_le_of_norm_deriv_le`,
  `PaperLib.ODE.hasFirstOrderHyersUlamConstantOn_const_one_one_Ioi_zero`,
  `PaperLib.ODE.not_hasFirstOrderHyersUlamConstantOn_const_one_one_Ioi_zero_of_lt_one`,
  `PaperLib.ODE.not_isFirstOrderHyersUlamStableOn_const_one_zero_Ioi_zero`.

## References

* C. Alsina and R. Ger, *On some inequalities and stability results related to the exponential
  function*, J. Inequal. Appl. **1998** (1998), no. 4, 246904, `doi:10.1155/s102558349800023x`.
* D. H. Hyers, G. Isac, and T. M. Rassias, *Stability of Functional Equations in Several
  Variables*, Birkhäuser, Boston, 1998, `doi:10.1007/978-1-4612-1790-9`.
* S.-M. Jung, *Hyers–Ulam–Rassias Stability of Functional Equations in Nonlinear Analysis*,
  Springer, 2011, `doi:10.1007/978-1-4419-9637-4`.
* S.-E. Takahasi, T. Miura, and S. Miyajima, *On the Hyers–Ulam stability of the Banach
  space-valued differential equation $y' = \lambda y$*, Bull. Korean Math. Soc. **39** (2002),
  no. 2, 309–315, `doi:10.4134/bkms.2002.39.2.309`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace PaperLib.ODE

/-! ### 1. Iterated Classical Differentiability -/

section IteratedDifferentiability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recursive `n`-fold classical differentiability of `x : ℝ → E` on `I : Set ℝ`, requiring
`DifferentiableOn ℝ x I` at each positive order and iterating via the global derivative `deriv`. -/
def IsTimesDifferentiableOn : ℕ → (ℝ → E) → Set ℝ → Prop
  | 0, _, _ => True
  | n + 1, x, I => DifferentiableOn ℝ x I ∧ IsTimesDifferentiableOn n (deriv x) I

theorem isTimesDifferentiableOn_def (n : ℕ) (x : ℝ → E) (I : Set ℝ) :
    IsTimesDifferentiableOn n x I =
      match n with
      | 0 => True
      | m + 1 => DifferentiableOn ℝ x I ∧ IsTimesDifferentiableOn m (deriv x) I := by
  cases n <;> rfl

@[simp, grind .] theorem isTimesDifferentiableOn_zero (x : ℝ → E) (I : Set ℝ) :
    IsTimesDifferentiableOn 0 x I := by trivial

@[grind =] theorem isTimesDifferentiableOn_succ_iff {n : ℕ} {x : ℝ → E} {I : Set ℝ} :
    IsTimesDifferentiableOn (n + 1) x I ↔
      DifferentiableOn ℝ x I ∧ IsTimesDifferentiableOn n (deriv x) I := by rfl

@[grind =] theorem isTimesDifferentiableOn_one_iff {x : ℝ → E} {I : Set ℝ} :
    IsTimesDifferentiableOn 1 x I ↔ DifferentiableOn ℝ x I := by
  simp [isTimesDifferentiableOn_succ_iff]

/-- Equivalence between `PaperLib.ODE.IsTimesDifferentiableOn n x I` and `DifferentiableOn` of
all iterates `deriv^[k] x` for `k < n`. -/
theorem isTimesDifferentiableOn_iff_forall_iterate_deriv {n : ℕ} {x : ℝ → E} {I : Set ℝ} :
    IsTimesDifferentiableOn n x I ↔ ∀ k < n, DifferentiableOn ℝ (deriv^[k] x) I := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [isTimesDifferentiableOn_succ_iff, ih]
    refine ⟨fun ⟨hx, hd⟩ k hk ↦ ?_,
      fun h ↦ ⟨by simpa using h 0 (Nat.zero_lt_succ n), fun k hk ↦ ?_⟩⟩
    · cases k with
      | zero => simpa using hx
      | succ k => rw [Function.iterate_succ_apply]; exact hd k (Nat.lt_of_succ_lt_succ hk)
    · simpa [Function.iterate_succ_apply] using h (k + 1) (Nat.succ_lt_succ hk)

/-- Equivalence between `PaperLib.ODE.IsTimesDifferentiableOn` and `DifferentiableOn` of
`iteratedDeriv`. -/
theorem isTimesDifferentiableOn_iff_forall_iteratedDeriv {n : ℕ} {x : ℝ → E} {I : Set ℝ} :
    IsTimesDifferentiableOn n x I ↔ ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k x) I := by
  simp_rw [iteratedDeriv_eq_iterate]; exact isTimesDifferentiableOn_iff_forall_iterate_deriv

/-- Monotonicity of `PaperLib.ODE.IsTimesDifferentiableOn` in the differentiation order
`m ≤ n`. -/
theorem IsTimesDifferentiableOn.of_le {m n : ℕ} {x : ℝ → E} {I : Set ℝ}
    (hx : IsTimesDifferentiableOn n x I) (hmn : m ≤ n) : IsTimesDifferentiableOn m x I := by
  rw [isTimesDifferentiableOn_iff_forall_iterate_deriv] at hx ⊢
  exact fun k hk ↦ hx k (lt_of_lt_of_le hk hmn)

/-- Taking `k` derivatives lowers the `PaperLib.ODE.IsTimesDifferentiableOn` order from `n + k`
to `n`. -/
theorem IsTimesDifferentiableOn.iterate_deriv {n k : ℕ} {x : ℝ → E} {I : Set ℝ}
    (hx : IsTimesDifferentiableOn (n + k) x I) : IsTimesDifferentiableOn n (deriv^[k] x) I := by
  rw [isTimesDifferentiableOn_iff_forall_iterate_deriv] at hx ⊢
  intro j hj; rw [← Function.iterate_add_apply]; exact hx (j + k) (Nat.add_lt_add_right hj k)

/-- Positive-order `PaperLib.ODE.IsTimesDifferentiableOn` implies `DifferentiableOn`. -/
theorem IsTimesDifferentiableOn.differentiableOn {n : ℕ} {x : ℝ → E} {I : Set ℝ}
    (hx : IsTimesDifferentiableOn n x I) (hn : 0 < n) : DifferentiableOn ℝ x I :=
  isTimesDifferentiableOn_iff_forall_iterate_deriv.mp hx 0 hn

/-- Positive-order `PaperLib.ODE.IsTimesDifferentiableOn` on open `I` implies `DifferentiableAt`
on `I`. -/
theorem IsTimesDifferentiableOn.differentiableAt {n : ℕ} {x : ℝ → E} {I : Set ℝ} {t : ℝ}
    (hx : IsTimesDifferentiableOn n x I) (hn : 0 < n) (hI : IsOpen I) (ht : t ∈ I) :
    DifferentiableAt ℝ x t := (hx.differentiableOn hn).differentiableAt (hI.mem_nhds ht)

/-- Positive-order `PaperLib.ODE.IsTimesDifferentiableOn` implies `ContinuousOn`. -/
theorem IsTimesDifferentiableOn.continuousOn {n : ℕ} {x : ℝ → E} {I : Set ℝ}
    (hx : IsTimesDifferentiableOn n x I) (hn : 0 < n) : ContinuousOn x I :=
  (hx.differentiableOn hn).continuousOn

/-- Restriction of `PaperLib.ODE.IsTimesDifferentiableOn` to a subset `I ⊆ J`. -/
theorem IsTimesDifferentiableOn.mono {n : ℕ} {x : ℝ → E} {I J : Set ℝ}
    (hx : IsTimesDifferentiableOn n x J) (hIJ : I ⊆ J) : IsTimesDifferentiableOn n x I := by
  rw [isTimesDifferentiableOn_iff_forall_iterate_deriv] at hx ⊢
  exact fun k hk ↦ (hx k hk).mono hIJ

private lemma eqOn_deriv_of_isOpen {x y : ℝ → E} {I : Set ℝ} (hI : IsOpen I)
    (hxy : Set.EqOn x y I) : Set.EqOn (deriv x) (deriv y) I :=
  fun _ ht ↦ (Filter.eventuallyEq_of_mem (hI.mem_nhds ht) hxy).deriv_eq

/-- Locality of `PaperLib.ODE.IsTimesDifferentiableOn` under `Set.EqOn` on an open set `I`. -/
theorem IsTimesDifferentiableOn.congr_of_isOpen {n : ℕ} {x y : ℝ → E} {I : Set ℝ}
    (hx : IsTimesDifferentiableOn n x I) (hI : IsOpen I) (hxy : Set.EqOn x y I) :
    IsTimesDifferentiableOn n y I := by
  induction n generalizing x y with
  | zero => trivial
  | succ n ih => exact ⟨hx.1.congr hxy.symm, ih hx.2 (eqOn_deriv_of_isOpen hI hxy)⟩

/-- Constant functions are `n`-times differentiable on every set `I`. -/
theorem isTimesDifferentiableOn_const (n : ℕ) (c : E) (I : Set ℝ) :
    IsTimesDifferentiableOn n (fun _ ↦ c) I := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih => refine ⟨differentiableOn_const c, ?_⟩; rw [deriv_const']; exact ih 0

/-- The zero function is `n`-times differentiable on every set `I`. -/
@[simp] theorem isTimesDifferentiableOn_zero_fun (n : ℕ) (I : Set ℝ) :
    IsTimesDifferentiableOn n (0 : ℝ → E) I := isTimesDifferentiableOn_const n 0 I

/-- Closure of `PaperLib.ODE.IsTimesDifferentiableOn` under pointwise addition on an open set
`I`. -/
theorem IsTimesDifferentiableOn.add {n : ℕ} {x y : ℝ → E} {I : Set ℝ}
    (hx : IsTimesDifferentiableOn n x I) (hy : IsTimesDifferentiableOn n y I) (hI : IsOpen I) :
    IsTimesDifferentiableOn n (fun t ↦ x t + y t) I := by
  induction n generalizing x y with
  | zero => trivial
  | succ n ih =>
    refine ⟨hx.1.add hy.1, (ih hx.2 hy.2).congr_of_isOpen hI fun t ht ↦ ?_⟩
    exact (deriv_fun_add (hx.1.differentiableAt (hI.mem_nhds ht))
      (hy.1.differentiableAt (hI.mem_nhds ht))).symm

/-- Closure of `PaperLib.ODE.IsTimesDifferentiableOn` under finite sums on an open set `I`. -/
theorem IsTimesDifferentiableOn.sum {ι : Type*} {s : Finset ι} {n : ℕ} {f : ι → ℝ → E} {I : Set ℝ}
    (hI : IsOpen I) (hf : ∀ i ∈ s, IsTimesDifferentiableOn n (f i) I) :
    IsTimesDifferentiableOn n (fun t ↦ ∑ i ∈ s, f i t) I := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTimesDifferentiableOn_const n (0 : E) I
  | insert a s ha ih =>
    have ha_d := hf a (Finset.mem_insert_self a s)
    have hs_d := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using ha_d.add hs_d hI

/-- Closure of `PaperLib.ODE.IsTimesDifferentiableOn` under pointwise negation. -/
theorem IsTimesDifferentiableOn.neg {n : ℕ} {x : ℝ → E} {I : Set ℝ}
    (hx : IsTimesDifferentiableOn n x I) : IsTimesDifferentiableOn n (fun t ↦ -x t) I := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih => refine ⟨hx.1.neg, ?_⟩; rw [deriv.fun_neg']; exact ih hx.2

/-- Closure of `PaperLib.ODE.IsTimesDifferentiableOn` under pointwise subtraction on an open set
`I`. -/
theorem IsTimesDifferentiableOn.sub {n : ℕ} {x y : ℝ → E} {I : Set ℝ}
    (hx : IsTimesDifferentiableOn n x I) (hy : IsTimesDifferentiableOn n y I) (hI : IsOpen I) :
    IsTimesDifferentiableOn n (fun t ↦ x t - y t) I := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg hI

/-- Closure of `PaperLib.ODE.IsTimesDifferentiableOn` under scalar multiplication by a constant in
a normed field commuting with `ℝ`. -/
theorem IsTimesDifferentiableOn.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {n : ℕ} {x : ℝ → E} {I : Set ℝ}
    (hx : IsTimesDifferentiableOn n x I) (c : 𝕜) :
    IsTimesDifferentiableOn n (fun t ↦ c • x t) I := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    refine ⟨hx.1.const_smul c, ?_⟩
    rw [show deriv (fun t ↦ c • x t) = fun t ↦ c • deriv x t from
      funext fun _ ↦ deriv_fun_const_smul_field c x]
    exact ih hx.2

/-- Every `ContDiffOn ℝ ⊤` function on an open set `I` is `n`-times classically differentiable on
`I` for all `n : ℕ`. -/
theorem IsTimesDifferentiableOn.of_contDiffOn_top {n : ℕ} {x : ℝ → E} {I : Set ℝ}
    (hI : IsOpen I) (hx : ContDiffOn ℝ ⊤ x I) : IsTimesDifferentiableOn n x I := by
  rw [isTimesDifferentiableOn_iff_forall_iterate_deriv]
  intro k _
  have hk : (k : ℕ∞ω) < ⊤ := WithTop.coe_lt_top _
  exact (hx.differentiableOn_iteratedDerivWithin hk hI.uniqueDiffOn).congr
    (iteratedDerivWithin_of_isOpen_eq_iterate hI).symm

/-- Closure of `PaperLib.ODE.IsTimesDifferentiableOn` under pointwise scalar multiplication by a
`ContDiffOn ℝ ⊤` normed-algebra-valued weight on an open set `I`. -/
theorem IsTimesDifferentiableOn.smul_of_contDiffOn_top
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [Module 𝔸 E] [IsBoundedSMul 𝔸 E]
    [IsScalarTower ℝ 𝔸 E] {n : ℕ} {φ : ℝ → 𝔸} {x : ℝ → E} {I : Set ℝ}
    (hx : IsTimesDifferentiableOn n x I) (hI : IsOpen I) (hφ : ContDiffOn ℝ ⊤ φ I) :
    IsTimesDifferentiableOn n (fun t ↦ φ t • x t) I := by
  induction n generalizing φ x with
  | zero => trivial
  | succ n ih =>
    have hφ_diff : DifferentiableOn ℝ φ I := hφ.differentiableOn (by simp)
    have hφ' : ContDiffOn ℝ ⊤ (deriv φ) I := hφ.deriv_of_isOpen hI le_top
    refine ⟨hφ_diff.smul hx.1,
      ((ih hx.2 hφ).add (ih (hx.of_le (Nat.le_succ n)) hφ') hI).congr_of_isOpen hI fun t ht ↦ ?_⟩
    exact (deriv_fun_smul (hφ_diff.differentiableAt (hI.mem_nhds ht))
      (hx.1.differentiableAt (hI.mem_nhds ht))).symm

/-- Closure of `PaperLib.ODE.IsTimesDifferentiableOn` under right composition with a
`ContDiffOn ℝ ⊤` map `τ : ℝ → ℝ` mapping an open set `I` into an open set `J`. -/
theorem IsTimesDifferentiableOn.comp_of_contDiffOn_top {n : ℕ} {Y : ℝ → E} {τ : ℝ → ℝ}
    {I J : Set ℝ} (hY : IsTimesDifferentiableOn n Y J) (hI : IsOpen I) (hJ : IsOpen J)
    (hτ_maps : Set.MapsTo τ I J) (hτ : ContDiffOn ℝ ⊤ τ I) :
    IsTimesDifferentiableOn n (Y ∘ τ) I := by
  induction n generalizing Y with
  | zero => trivial
  | succ n ih =>
    have hτ_diff : DifferentiableOn ℝ τ I := hτ.differentiableOn (by simp)
    have hτ' : ContDiffOn ℝ ⊤ (deriv τ) I := hτ.deriv_of_isOpen hI le_top
    refine ⟨hY.1.comp hτ_diff hτ_maps,
      ((ih hY.2).smul_of_contDiffOn_top hI hτ').congr_of_isOpen hI fun t ht ↦ ?_⟩
    exact (deriv.scomp t (hY.1.differentiableAt (hJ.mem_nhds (hτ_maps ht)))
      (hτ_diff.differentiableAt (hI.mem_nhds ht))).symm

end IteratedDifferentiability

section ComplexIteratedDifferentiability

/-- Closure of `PaperLib.ODE.IsTimesDifferentiableOn` on `ℝ → ℂ` under left multiplication by
`c : ℂ`. -/
theorem IsTimesDifferentiableOn.const_mul {n : ℕ} {x : ℝ → ℂ} {I : Set ℝ}
    (hx : IsTimesDifferentiableOn n x I) (c : ℂ) :
    IsTimesDifferentiableOn n (fun t ↦ c * x t) I := hx.const_smul c

/-- Closure of `PaperLib.ODE.IsTimesDifferentiableOn` on `ℝ → ℂ` under pointwise multiplication by
a `ContDiffOn ℝ ⊤` complex weight `φ : ℝ → ℂ` on an open set `I`. -/
theorem IsTimesDifferentiableOn.mul_of_contDiffOn_top {n : ℕ} {φ x : ℝ → ℂ} {I : Set ℝ}
    (hx : IsTimesDifferentiableOn n x I) (hI : IsOpen I) (hφ : ContDiffOn ℝ ⊤ φ I) :
    IsTimesDifferentiableOn n (fun t ↦ φ t * x t) I := hx.smul_of_contDiffOn_top hI hφ

/-- Closure of `PaperLib.ODE.IsTimesDifferentiableOn` on `ℝ → ℂ` under pointwise multiplication by
a `ContDiffOn ℝ ⊤` real weight `φ : ℝ → ℝ` on an open set `I`. -/
theorem IsTimesDifferentiableOn.ofReal_mul_of_contDiffOn_top {n : ℕ} {φ : ℝ → ℝ} {x : ℝ → ℂ}
    {I : Set ℝ} (hx : IsTimesDifferentiableOn n x I) (hI : IsOpen I) (hφ : ContDiffOn ℝ ⊤ φ I) :
    IsTimesDifferentiableOn n (fun t ↦ (φ t : ℂ) * x t) I := by
  simpa only [Complex.real_smul] using hx.smul_of_contDiffOn_top hI hφ

end ComplexIteratedDifferentiability

/-! ### 2. Weighted Derivations and First-Order Operators -/

section WeightedDerivations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order weighted derivation `(φ D)(y)(t) = φ(t) y'(t)` for `φ : ℝ → ℝ` and `y : ℝ → E`. -/
noncomputable def weightedDeriv (φ : ℝ → ℝ) (y : ℝ → E) (t : ℝ) : E := φ t • deriv y t

theorem weightedDeriv_def (φ : ℝ → ℝ) (y : ℝ → E) :
    weightedDeriv φ y = fun t ↦ φ t • deriv y t := by rfl

@[grind =] theorem weightedDeriv_apply (φ : ℝ → ℝ) (y : ℝ → E) (t : ℝ) :
    weightedDeriv φ y t = φ t • deriv y t := by rfl

/-- `PaperLib.ODE.weightedDeriv` vanishes on constant functions. -/
theorem weightedDeriv_const (φ : ℝ → ℝ) (c : E) :
    weightedDeriv φ (fun _ ↦ c) = 0 := by ext t; simp [weightedDeriv_apply]

@[simp] theorem weightedDeriv_zero_fun (φ : ℝ → ℝ) : weightedDeriv φ (0 : ℝ → E) = 0 :=
  weightedDeriv_const φ 0

/-- Congruence of `PaperLib.ODE.weightedDeriv` on an open set `I` under `Set.EqOn` in weight and
state. -/
theorem weightedDeriv_congr_of_isOpen {φ₁ φ₂ : ℝ → ℝ} {y₁ y₂ : ℝ → E} {I : Set ℝ}
    (hI : IsOpen I) (hφ : Set.EqOn φ₁ φ₂ I) (hy : Set.EqOn y₁ y₂ I) :
    Set.EqOn (weightedDeriv φ₁ y₁) (weightedDeriv φ₂ y₂) I := fun _ ht ↦ by
  simp only [weightedDeriv_apply, hφ ht, eqOn_deriv_of_isOpen hI hy ht]

/-- Congruence of `PaperLib.ODE.weightedDeriv` on an open set `I` under `Set.EqOn` of the state
function. -/
theorem weightedDeriv_congr_fun_of_isOpen {φ : ℝ → ℝ} {y₁ y₂ : ℝ → E} {I : Set ℝ}
    (hI : IsOpen I) (hy : Set.EqOn y₁ y₂ I) :
    Set.EqOn (weightedDeriv φ y₁) (weightedDeriv φ y₂) I :=
  weightedDeriv_congr_of_isOpen hI (Set.eqOn_refl φ I) hy

/-- Congruence of `PaperLib.ODE.weightedDeriv` under `Set.EqOn` of the weight on any set `I`. -/
theorem weightedDeriv_congr_weight {φ₁ φ₂ : ℝ → ℝ} {I : Set ℝ}
    (hφ : Set.EqOn φ₁ φ₂ I) (y : ℝ → E) :
    Set.EqOn (weightedDeriv φ₁ y) (weightedDeriv φ₂ y) I :=
  fun _ ht ↦ by simp [weightedDeriv_apply, hφ ht]

/-- Pointwise additivity of `PaperLib.ODE.weightedDeriv` at a point of differentiability. -/
theorem weightedDeriv_add_apply (φ : ℝ → ℝ) {y₁ y₂ : ℝ → E} {t : ℝ}
    (hy₁ : DifferentiableAt ℝ y₁ t) (hy₂ : DifferentiableAt ℝ y₂ t) :
    weightedDeriv φ (fun s ↦ y₁ s + y₂ s) t = weightedDeriv φ y₁ t + weightedDeriv φ y₂ t := by
  simp only [weightedDeriv_apply, deriv_fun_add hy₁ hy₂, smul_add]

/-- Additivity of `PaperLib.ODE.weightedDeriv` on an open set `I` for differentiable
functions. -/
theorem weightedDeriv_add_of_isOpen (φ : ℝ → ℝ) {y₁ y₂ : ℝ → E} {I : Set ℝ}
    (hI : IsOpen I) (hy₁ : DifferentiableOn ℝ y₁ I) (hy₂ : DifferentiableOn ℝ y₂ I) :
    Set.EqOn (weightedDeriv φ (fun s ↦ y₁ s + y₂ s))
      (fun s ↦ weightedDeriv φ y₁ s + weightedDeriv φ y₂ s) I :=
  fun _ ht ↦ weightedDeriv_add_apply φ
    (hy₁.differentiableAt (hI.mem_nhds ht)) (hy₂.differentiableAt (hI.mem_nhds ht))

/-- Global compatibility of `PaperLib.ODE.weightedDeriv` with negation. -/
theorem weightedDeriv_neg (φ : ℝ → ℝ) (y : ℝ → E) :
    weightedDeriv φ (fun s ↦ -y s) = fun s ↦ -weightedDeriv φ y s := by
  ext t; simp [weightedDeriv_apply]

/-- Pointwise compatibility of `PaperLib.ODE.weightedDeriv` with subtraction at a differentiable
point. -/
theorem weightedDeriv_sub_apply (φ : ℝ → ℝ) {y₁ y₂ : ℝ → E} {t : ℝ}
    (hy₁ : DifferentiableAt ℝ y₁ t) (hy₂ : DifferentiableAt ℝ y₂ t) :
    weightedDeriv φ (fun s ↦ y₁ s - y₂ s) t = weightedDeriv φ y₁ t - weightedDeriv φ y₂ t := by
  simp only [weightedDeriv_apply, deriv_fun_sub hy₁ hy₂, smul_sub]

/-- Compatibility of `PaperLib.ODE.weightedDeriv` with subtraction on an open set `I`. -/
theorem weightedDeriv_sub_of_isOpen (φ : ℝ → ℝ) {y₁ y₂ : ℝ → E} {I : Set ℝ}
    (hI : IsOpen I) (hy₁ : DifferentiableOn ℝ y₁ I) (hy₂ : DifferentiableOn ℝ y₂ I) :
    Set.EqOn (weightedDeriv φ (fun s ↦ y₁ s - y₂ s))
      (fun s ↦ weightedDeriv φ y₁ s - weightedDeriv φ y₂ s) I :=
  fun _ ht ↦ weightedDeriv_sub_apply φ
    (hy₁.differentiableAt (hI.mem_nhds ht)) (hy₂.differentiableAt (hI.mem_nhds ht))

/-- Global homogeneity of `PaperLib.ODE.weightedDeriv` under scalar multiplication by a constant
in a normed field commuting with `ℝ`. -/
theorem weightedDeriv_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (φ : ℝ → ℝ) (c : 𝕜) (y : ℝ → E) :
    weightedDeriv φ (fun s ↦ c • y s) = fun s ↦ c • weightedDeriv φ y s := by
  ext t
  simp only [weightedDeriv_apply, show deriv (fun s ↦ c • y s) t = c • deriv y t from
    deriv_fun_const_smul_field c y, smul_comm]

/-- `PaperLib.ODE.weightedDeriv φ` lowers `PaperLib.ODE.IsTimesDifferentiableOn` order by `1` on
open `I`. -/
theorem IsTimesDifferentiableOn.weightedDeriv {n : ℕ} {φ : ℝ → ℝ} {y : ℝ → E} {I : Set ℝ}
    (hy : IsTimesDifferentiableOn (n + 1) y I) (hI : IsOpen I) (hφ : ContDiffOn ℝ ⊤ φ I) :
    IsTimesDifferentiableOn n (PaperLib.ODE.weightedDeriv φ y) I :=
  hy.2.smul_of_contDiffOn_top hI hφ

/-- Iterated `k`-fold weighted derivation `(φ D)^k(y)` for `φ : ℝ → ℝ` and `y : ℝ → E`. -/
noncomputable def iteratedWeightedDeriv (φ : ℝ → ℝ) (k : ℕ) (y : ℝ → E) : ℝ → E :=
  (weightedDeriv φ)^[k] y

theorem iteratedWeightedDeriv_def (φ : ℝ → ℝ) (k : ℕ) (y : ℝ → E) :
    iteratedWeightedDeriv φ k y = (weightedDeriv φ)^[k] y := by rfl

@[simp, grind =] theorem iteratedWeightedDeriv_zero (φ : ℝ → ℝ) (y : ℝ → E) :
    iteratedWeightedDeriv φ 0 y = y := by rfl

@[simp, grind =] theorem iteratedWeightedDeriv_one (φ : ℝ → ℝ) (y : ℝ → E) :
    iteratedWeightedDeriv φ 1 y = weightedDeriv φ y := by rfl

/-- Right-nested recursion `(φ D)^{k + 1} y = (φ D)^k (φ D y)`. -/
theorem iteratedWeightedDeriv_succ (φ : ℝ → ℝ) (k : ℕ) (y : ℝ → E) :
    iteratedWeightedDeriv φ (k + 1) y = iteratedWeightedDeriv φ k (weightedDeriv φ y) :=
  Function.iterate_succ_apply (weightedDeriv φ) k y

/-- Left-nested recursion `(φ D)^{k + 1} y = (φ D) ((φ D)^k y)`. -/
theorem iteratedWeightedDeriv_succ' (φ : ℝ → ℝ) (k : ℕ) (y : ℝ → E) :
    iteratedWeightedDeriv φ (k + 1) y = weightedDeriv φ (iteratedWeightedDeriv φ k y) :=
  Function.iterate_succ_apply' (weightedDeriv φ) k y

@[simp] theorem iteratedWeightedDeriv_zero_fun (φ : ℝ → ℝ) (k : ℕ) :
    iteratedWeightedDeriv φ k (0 : ℝ → E) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iteratedWeightedDeriv_succ', ih]

/-- Global compatibility of `PaperLib.ODE.iteratedWeightedDeriv` with negation. -/
theorem iteratedWeightedDeriv_neg (φ : ℝ → ℝ) (k : ℕ) (y : ℝ → E) :
    iteratedWeightedDeriv φ k (fun s ↦ -y s) = fun s ↦ -iteratedWeightedDeriv φ k y s := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [iteratedWeightedDeriv_succ, weightedDeriv_neg, ih, ← iteratedWeightedDeriv_succ]

/-- Global homogeneity of `PaperLib.ODE.iteratedWeightedDeriv` under scalar multiplication by a
constant in a normed field commuting with `ℝ`. -/
theorem iteratedWeightedDeriv_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (φ : ℝ → ℝ) (k : ℕ) (c : 𝕜) (y : ℝ → E) :
    iteratedWeightedDeriv φ k (fun s ↦ c • y s) =
      fun s ↦ c • iteratedWeightedDeriv φ k y s := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [iteratedWeightedDeriv_succ, weightedDeriv_const_smul, ih, ← iteratedWeightedDeriv_succ]

/-- Congruence of `PaperLib.ODE.iteratedWeightedDeriv` on open `I` under `Set.EqOn` in weight and
state. -/
theorem iteratedWeightedDeriv_congr_of_isOpen {φ₁ φ₂ : ℝ → ℝ} {y₁ y₂ : ℝ → E} {I : Set ℝ}
    (hI : IsOpen I) (hφ : Set.EqOn φ₁ φ₂ I) (k : ℕ) (hy : Set.EqOn y₁ y₂ I) :
    Set.EqOn (iteratedWeightedDeriv φ₁ k y₁) (iteratedWeightedDeriv φ₂ k y₂) I := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    rw [iteratedWeightedDeriv_succ', iteratedWeightedDeriv_succ']
    exact weightedDeriv_congr_of_isOpen hI hφ ih

/-- Congruence of `PaperLib.ODE.iteratedWeightedDeriv` on open `I` under `Set.EqOn` of the
state. -/
theorem iteratedWeightedDeriv_congr_fun_of_isOpen {φ : ℝ → ℝ} {y₁ y₂ : ℝ → E} {I : Set ℝ}
    (hI : IsOpen I) (k : ℕ) (hy : Set.EqOn y₁ y₂ I) :
    Set.EqOn (iteratedWeightedDeriv φ k y₁) (iteratedWeightedDeriv φ k y₂) I :=
  iteratedWeightedDeriv_congr_of_isOpen hI (Set.eqOn_refl φ I) k hy

/-- `PaperLib.ODE.iteratedWeightedDeriv φ k` lowers `PaperLib.ODE.IsTimesDifferentiableOn` order
from `n + k` to `n` on an open set `I` when `ContDiffOn ℝ ⊤ φ I`. -/
theorem IsTimesDifferentiableOn.iteratedWeightedDeriv {n k : ℕ} {φ : ℝ → ℝ} {y : ℝ → E}
    {I : Set ℝ} (hy : IsTimesDifferentiableOn (n + k) y I) (hI : IsOpen I)
    (hφ : ContDiffOn ℝ ⊤ φ I) :
    IsTimesDifferentiableOn n (PaperLib.ODE.iteratedWeightedDeriv φ k y) I := by
  induction k generalizing n y with
  | zero => simpa using hy
  | succ k ih =>
    rw [iteratedWeightedDeriv_succ]
    have hy' : IsTimesDifferentiableOn ((n + k) + 1) y I := by simpa [Nat.add_assoc] using hy
    exact ih (hy'.weightedDeriv hI hφ)

/-- Additivity of `PaperLib.ODE.iteratedWeightedDeriv φ k` on open `I` for `k`-times
differentiable inputs when `ContDiffOn ℝ ⊤ φ I`. -/
theorem iteratedWeightedDeriv_add_of_isOpen {φ : ℝ → ℝ} {y₁ y₂ : ℝ → E} {I : Set ℝ} {k : ℕ}
    (hI : IsOpen I) (hφ : ContDiffOn ℝ ⊤ φ I) (hy₁ : IsTimesDifferentiableOn k y₁ I)
    (hy₂ : IsTimesDifferentiableOn k y₂ I) :
    Set.EqOn (iteratedWeightedDeriv φ k (fun s ↦ y₁ s + y₂ s))
      (fun s ↦ iteratedWeightedDeriv φ k y₁ s + iteratedWeightedDeriv φ k y₂ s) I := by
  induction k generalizing y₁ y₂ with
  | zero => exact fun _ _ ↦ rfl
  | succ k ih =>
    intro t ht
    rw [iteratedWeightedDeriv_succ,
      iteratedWeightedDeriv_congr_fun_of_isOpen hI k
        (weightedDeriv_add_of_isOpen φ hI hy₁.1 hy₂.1) ht,
      ih (hy₁.weightedDeriv hI hφ) (hy₂.weightedDeriv hI hφ) ht,
      ← iteratedWeightedDeriv_succ, ← iteratedWeightedDeriv_succ]

/-- Subtraction compatibility of `PaperLib.ODE.iteratedWeightedDeriv φ k` on open `I` when
`ContDiffOn ℝ ⊤ φ I`. -/
theorem iteratedWeightedDeriv_sub_of_isOpen {φ : ℝ → ℝ} {y₁ y₂ : ℝ → E} {I : Set ℝ} {k : ℕ}
    (hI : IsOpen I) (hφ : ContDiffOn ℝ ⊤ φ I) (hy₁ : IsTimesDifferentiableOn k y₁ I)
    (hy₂ : IsTimesDifferentiableOn k y₂ I) :
    Set.EqOn (iteratedWeightedDeriv φ k (fun s ↦ y₁ s - y₂ s))
      (fun s ↦ iteratedWeightedDeriv φ k y₁ s - iteratedWeightedDeriv φ k y₂ s) I := by
  intro t ht
  have hsub : (fun s ↦ y₁ s - y₂ s) = fun s ↦ y₁ s + -y₂ s := funext fun _ ↦ sub_eq_add_neg _ _
  rw [hsub, iteratedWeightedDeriv_add_of_isOpen hI hφ hy₁ hy₂.neg ht]
  simp [iteratedWeightedDeriv_neg, sub_eq_add_neg]

@[simp] theorem weightedDeriv_const_one (y : ℝ → E) :
    weightedDeriv (fun _ ↦ 1) y = deriv y := by ext t; simp [weightedDeriv_apply]

/-- For unit weight `φ ≡ 1`, `PaperLib.ODE.iteratedWeightedDeriv` coincides globally with
`iteratedDeriv`. -/
theorem iteratedWeightedDeriv_const_one_eq_iteratedDeriv (k : ℕ) (y : ℝ → E) (t : ℝ) :
    iteratedWeightedDeriv (fun _ ↦ 1) k y t = iteratedDeriv k y t := by
  have hw : weightedDeriv (fun _ ↦ (1 : ℝ)) = (deriv : (ℝ → E) → (ℝ → E)) :=
    funext weightedDeriv_const_one
  rw [iteratedWeightedDeriv_def, hw, ← iteratedDeriv_eq_iterate]

/-- On an open set `I` where `φ` is identically `1`, `PaperLib.ODE.iteratedWeightedDeriv φ k y`
agrees with `iteratedDeriv k y`. -/
theorem iteratedWeightedDeriv_eq_iteratedDeriv_of_isOpen {φ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hφ : ∀ t ∈ I, φ t = 1) (k : ℕ) (y : ℝ → E) :
    ∀ t ∈ I, iteratedWeightedDeriv φ k y t = iteratedDeriv k y t := fun t ht ↦ by
  rw [iteratedWeightedDeriv_congr_of_isOpen hI hφ k (Set.eqOn_refl y I) ht,
    iteratedWeightedDeriv_const_one_eq_iteratedDeriv]

end WeightedDerivations

section FirstOrderOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

/-- First-order linear weighted differential operator `(φ D + z I)(y)(t) = φ(t) y'(t) + z y(t)`
for `φ : ℝ → ℝ`, `z : ℂ`, and `y : ℝ → E`. -/
noncomputable def firstOrderWeightOp (φ : ℝ → ℝ) (z : ℂ) (y : ℝ → E) (t : ℝ) : E :=
  φ t • deriv y t + z • y t

theorem firstOrderWeightOp_def (φ : ℝ → ℝ) (z : ℂ) (y : ℝ → E) :
    firstOrderWeightOp φ z y = fun t ↦ φ t • deriv y t + z • y t := by rfl

@[grind =] theorem firstOrderWeightOp_apply (φ : ℝ → ℝ) (z : ℂ) (y : ℝ → E) (t : ℝ) :
    firstOrderWeightOp φ z y t = φ t • deriv y t + z • y t := by rfl

/-- Decomposition of `PaperLib.ODE.firstOrderWeightOp` into `PaperLib.ODE.weightedDeriv` plus
`z • y t`. -/
theorem firstOrderWeightOp_eq_weightedDeriv_add (φ : ℝ → ℝ) (z : ℂ) (y : ℝ → E) (t : ℝ) :
    firstOrderWeightOp φ z y t = weightedDeriv φ y t + z • y t := by rfl

@[simp] theorem firstOrderWeightOp_zero_fun (φ : ℝ → ℝ) (z : ℂ) :
    firstOrderWeightOp φ z (0 : ℝ → E) = 0 := by ext t; simp [firstOrderWeightOp_apply]

/-- Global compatibility of `PaperLib.ODE.firstOrderWeightOp` with negation. -/
theorem firstOrderWeightOp_neg (φ : ℝ → ℝ) (z : ℂ) (y : ℝ → E) :
    firstOrderWeightOp φ z (fun s ↦ -y s) = fun s ↦ -firstOrderWeightOp φ z y s := by
  ext t; simp only [firstOrderWeightOp_apply, deriv.fun_neg, smul_neg, neg_add]

/-- Global homogeneity of `PaperLib.ODE.firstOrderWeightOp` under complex scalar
multiplication. -/
theorem firstOrderWeightOp_const_smul [IsScalarTower ℝ ℂ E] (φ : ℝ → ℝ) (z c : ℂ) (y : ℝ → E) :
    firstOrderWeightOp φ z (fun s ↦ c • y s) = fun s ↦ c • firstOrderWeightOp φ z y s := by
  ext t
  simp only [firstOrderWeightOp_apply, show deriv (fun s ↦ c • y s) t = c • deriv y t from
    deriv_fun_const_smul_field c y, smul_add, smul_comm (φ t) c, smul_comm z c]

/-- Congruence of `PaperLib.ODE.firstOrderWeightOp` on open `I` under `Set.EqOn` in weight and
state. -/
theorem firstOrderWeightOp_congr_of_isOpen {φ₁ φ₂ : ℝ → ℝ} {y₁ y₂ : ℝ → E} {I : Set ℝ}
    (z : ℂ) (hI : IsOpen I) (hφ : Set.EqOn φ₁ φ₂ I) (hy : Set.EqOn y₁ y₂ I) :
    Set.EqOn (firstOrderWeightOp φ₁ z y₁) (firstOrderWeightOp φ₂ z y₂) I := fun _ ht ↦ by
  simp only [firstOrderWeightOp_apply, hφ ht, hy ht, eqOn_deriv_of_isOpen hI hy ht]

/-- Congruence of `PaperLib.ODE.firstOrderWeightOp` on open `I` under `Set.EqOn` of the state
function. -/
theorem firstOrderWeightOp_congr_fun_of_isOpen {φ : ℝ → ℝ} {y₁ y₂ : ℝ → E} {I : Set ℝ}
    (z : ℂ) (hI : IsOpen I) (hy : Set.EqOn y₁ y₂ I) :
    Set.EqOn (firstOrderWeightOp φ z y₁) (firstOrderWeightOp φ z y₂) I :=
  firstOrderWeightOp_congr_of_isOpen z hI (Set.eqOn_refl φ I) hy

/-- Congruence of `PaperLib.ODE.firstOrderWeightOp` under `Set.EqOn` of the weight on any set
`I`. -/
theorem firstOrderWeightOp_congr_weight {φ₁ φ₂ : ℝ → ℝ} {I : Set ℝ}
    (hφ : Set.EqOn φ₁ φ₂ I) (z : ℂ) (y : ℝ → E) :
    Set.EqOn (firstOrderWeightOp φ₁ z y) (firstOrderWeightOp φ₂ z y) I :=
  fun _ ht ↦ by simp [firstOrderWeightOp_apply, hφ ht]

/-- Pointwise additivity of `PaperLib.ODE.firstOrderWeightOp` at a point of differentiability. -/
theorem firstOrderWeightOp_add_apply (φ : ℝ → ℝ) (z : ℂ) {y₁ y₂ : ℝ → E} {t : ℝ}
    (hy₁ : DifferentiableAt ℝ y₁ t) (hy₂ : DifferentiableAt ℝ y₂ t) :
    firstOrderWeightOp φ z (fun s ↦ y₁ s + y₂ s) t =
      firstOrderWeightOp φ z y₁ t + firstOrderWeightOp φ z y₂ t := by
  simp only [firstOrderWeightOp_apply, deriv_fun_add hy₁ hy₂, smul_add]; abel

/-- Additivity of `PaperLib.ODE.firstOrderWeightOp` on an open set `I` for differentiable
functions. -/
theorem firstOrderWeightOp_add_of_isOpen (φ : ℝ → ℝ) (z : ℂ) {y₁ y₂ : ℝ → E} {I : Set ℝ}
    (hI : IsOpen I) (hy₁ : DifferentiableOn ℝ y₁ I) (hy₂ : DifferentiableOn ℝ y₂ I) :
    Set.EqOn (firstOrderWeightOp φ z (fun s ↦ y₁ s + y₂ s))
      (fun s ↦ firstOrderWeightOp φ z y₁ s + firstOrderWeightOp φ z y₂ s) I :=
  fun _ ht ↦ firstOrderWeightOp_add_apply φ z
    (hy₁.differentiableAt (hI.mem_nhds ht)) (hy₂.differentiableAt (hI.mem_nhds ht))

/-- Pointwise subtraction compatibility of `PaperLib.ODE.firstOrderWeightOp` at a differentiable
point. -/
theorem firstOrderWeightOp_sub_apply (φ : ℝ → ℝ) (z : ℂ) {y₁ y₂ : ℝ → E} {t : ℝ}
    (hy₁ : DifferentiableAt ℝ y₁ t) (hy₂ : DifferentiableAt ℝ y₂ t) :
    firstOrderWeightOp φ z (fun s ↦ y₁ s - y₂ s) t =
      firstOrderWeightOp φ z y₁ t - firstOrderWeightOp φ z y₂ t := by
  simp only [firstOrderWeightOp_apply, deriv_fun_sub hy₁ hy₂, smul_sub]; abel

/-- Compatibility of `PaperLib.ODE.firstOrderWeightOp` with subtraction on an open set `I`. -/
theorem firstOrderWeightOp_sub_of_isOpen (φ : ℝ → ℝ) (z : ℂ) {y₁ y₂ : ℝ → E} {I : Set ℝ}
    (hI : IsOpen I) (hy₁ : DifferentiableOn ℝ y₁ I) (hy₂ : DifferentiableOn ℝ y₂ I) :
    Set.EqOn (firstOrderWeightOp φ z (fun s ↦ y₁ s - y₂ s))
      (fun s ↦ firstOrderWeightOp φ z y₁ s - firstOrderWeightOp φ z y₂ s) I :=
  fun _ ht ↦ firstOrderWeightOp_sub_apply φ z
    (hy₁.differentiableAt (hI.mem_nhds ht)) (hy₂.differentiableAt (hI.mem_nhds ht))

/-- `PaperLib.ODE.firstOrderWeightOp φ z` lowers `PaperLib.ODE.IsTimesDifferentiableOn` order by
`1` on open `I`. -/
theorem IsTimesDifferentiableOn.firstOrderWeightOp [IsScalarTower ℝ ℂ E] {n : ℕ} {φ : ℝ → ℝ}
    {y : ℝ → E} {I : Set ℝ} (hy : IsTimesDifferentiableOn (n + 1) y I) (z : ℂ) (hI : IsOpen I)
    (hφ : ContDiffOn ℝ ⊤ φ I) :
    IsTimesDifferentiableOn n (PaperLib.ODE.firstOrderWeightOp φ z y) I :=
  (hy.weightedDeriv hI hφ).add ((hy.of_le (Nat.le_succ n)).const_smul z) hI

end FirstOrderOperators

section ComplexWeightedOperators

/-- Global homogeneity of `PaperLib.ODE.weightedDeriv` on `ℝ → ℂ` under complex constant
multiplication. -/
theorem weightedDeriv_const_mul (φ : ℝ → ℝ) (c : ℂ) (y : ℝ → ℂ) :
    weightedDeriv φ (fun s ↦ c * y s) = fun s ↦ c * weightedDeriv φ y s :=
  weightedDeriv_const_smul φ c y

/-- Global homogeneity of `PaperLib.ODE.iteratedWeightedDeriv` on `ℝ → ℂ` under complex constant
multiplication. -/
theorem iteratedWeightedDeriv_const_mul (φ : ℝ → ℝ) (k : ℕ) (c : ℂ) (y : ℝ → ℂ) :
    iteratedWeightedDeriv φ k (fun s ↦ c * y s) =
      fun s ↦ c * iteratedWeightedDeriv φ k y s :=
  iteratedWeightedDeriv_const_smul φ k c y

/-- Global homogeneity of `PaperLib.ODE.firstOrderWeightOp` on `ℝ → ℂ` under complex constant
multiplication. -/
theorem firstOrderWeightOp_const_mul (φ : ℝ → ℝ) (z c : ℂ) (y : ℝ → ℂ) :
    firstOrderWeightOp φ z (fun s ↦ c * y s) = fun s ↦ c * firstOrderWeightOp φ z y s :=
  firstOrderWeightOp_const_smul φ z c y

end ComplexWeightedOperators

/-! ### 3. First-Order Hyers–Ulam Stability and Coordinate Invariance -/

section FirstOrderStability

/-- Quantitative Hyers–Ulam stability constant `K > 0` on `I : Set ℝ` for the homogeneous
first-order weighted equation `φ(t) y'(t) + z y(t) = 0` in a complex normed space `E`: every
differentiable `ε`-approximate solution on `I` lies within uniform distance `K * ε` on `I` of an
exact differentiable solution. -/
def HasFirstOrderHyersUlamConstantOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] (φ : ℝ → ℝ) (z : ℂ) (I : Set ℝ) (K : ℝ) : Prop :=
  0 < K ∧ ∀ ε > 0, ∀ x : ℝ → E, DifferentiableOn ℝ x I →
    (∀ t ∈ I, ‖firstOrderWeightOp φ z x t‖ ≤ ε) →
    ∃ y : ℝ → E, DifferentiableOn ℝ y I ∧
      (∀ t ∈ I, firstOrderWeightOp φ z y t = 0) ∧
      ∀ t ∈ I, ‖y t - x t‖ ≤ K * ε

theorem hasFirstOrderHyersUlamConstantOn_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] (φ : ℝ → ℝ) (z : ℂ) (I : Set ℝ) (K : ℝ) :
    HasFirstOrderHyersUlamConstantOn E φ z I K =
      (0 < K ∧ ∀ ε > 0, ∀ x : ℝ → E, DifferentiableOn ℝ x I →
        (∀ t ∈ I, ‖firstOrderWeightOp φ z x t‖ ≤ ε) →
        ∃ y : ℝ → E, DifferentiableOn ℝ y I ∧
          (∀ t ∈ I, firstOrderWeightOp φ z y t = 0) ∧
          ∀ t ∈ I, ‖y t - x t‖ ≤ K * ε) := by rfl

@[grind =] theorem hasFirstOrderHyersUlamConstantOn_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {φ : ℝ → ℝ} {z : ℂ} {I : Set ℝ} {K : ℝ} :
    HasFirstOrderHyersUlamConstantOn E φ z I K ↔
      0 < K ∧ ∀ ε > 0, ∀ x : ℝ → E, DifferentiableOn ℝ x I →
        (∀ t ∈ I, ‖firstOrderWeightOp φ z x t‖ ≤ ε) →
        ∃ y : ℝ → E, DifferentiableOn ℝ y I ∧
          (∀ t ∈ I, firstOrderWeightOp φ z y t = 0) ∧
          ∀ t ∈ I, ‖y t - x t‖ ≤ K * ε := by rfl

/-- Existential Hyers–Ulam stability on `I : Set ℝ` for `φ(t) y'(t) + z y(t) = 0` in a complex
normed space `E`. -/
def IsFirstOrderHyersUlamStableOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] (φ : ℝ → ℝ) (z : ℂ) (I : Set ℝ) : Prop :=
  ∃ K : ℝ, HasFirstOrderHyersUlamConstantOn E φ z I K

theorem isFirstOrderHyersUlamStableOn_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] (φ : ℝ → ℝ) (z : ℂ) (I : Set ℝ) :
    IsFirstOrderHyersUlamStableOn E φ z I =
      ∃ K : ℝ, HasFirstOrderHyersUlamConstantOn E φ z I K := by rfl

@[grind =] theorem isFirstOrderHyersUlamStableOn_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {φ : ℝ → ℝ} {z : ℂ} {I : Set ℝ} :
    IsFirstOrderHyersUlamStableOn E φ z I ↔
      ∃ K : ℝ, HasFirstOrderHyersUlamConstantOn E φ z I K := by rfl

/-- Every Hyers–Ulam stability constant `K` is strictly positive. -/
theorem HasFirstOrderHyersUlamConstantOn.pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {φ : ℝ → ℝ} {z : ℂ} {I : Set ℝ} {K : ℝ}
    (h : HasFirstOrderHyersUlamConstantOn E φ z I K) : 0 < K := h.1

/-- Any explicit Hyers–Ulam constant witnesses `PaperLib.ODE.IsFirstOrderHyersUlamStableOn`. -/
theorem HasFirstOrderHyersUlamConstantOn.isFirstOrderHyersUlamStableOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] {φ : ℝ → ℝ} {z : ℂ}
    {I : Set ℝ} {K : ℝ} (h : HasFirstOrderHyersUlamConstantOn E φ z I K) :
    IsFirstOrderHyersUlamStableOn E φ z I := ⟨K, h⟩

/-- Enlarging the constant `K ≤ K'` preserves `PaperLib.ODE.HasFirstOrderHyersUlamConstantOn`. -/
theorem HasFirstOrderHyersUlamConstantOn.mono_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {φ : ℝ → ℝ} {z : ℂ} {I : Set ℝ} {K K' : ℝ}
    (h : HasFirstOrderHyersUlamConstantOn E φ z I K) (hKK' : K ≤ K') :
    HasFirstOrderHyersUlamConstantOn E φ z I K' := by
  refine ⟨lt_of_lt_of_le h.1 hKK', fun ε hε x hx hx_op ↦ ?_⟩
  obtain ⟨y, hy_diff, hy_sol, hy_est⟩ := h.2 ε hε x hx hx_op
  exact ⟨y, hy_diff, hy_sol, fun t ht ↦
    (hy_est t ht).trans (mul_le_mul_of_nonneg_right hKK' hε.le)⟩

/-- `PaperLib.ODE.HasFirstOrderHyersUlamConstantOn` depends only on the values of `φ` on `I`. -/
theorem hasFirstOrderHyersUlamConstantOn_congr_weight {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {φ₁ φ₂ : ℝ → ℝ} {z : ℂ} {I : Set ℝ}
    {K : ℝ} (hφ : Set.EqOn φ₁ φ₂ I) :
    HasFirstOrderHyersUlamConstantOn E φ₁ z I K ↔ HasFirstOrderHyersUlamConstantOn E φ₂ z I K := by
  have hop : ∀ w : ℝ → E, ∀ t ∈ I, firstOrderWeightOp φ₁ z w t = firstOrderWeightOp φ₂ z w t :=
    fun w _ ht ↦ firstOrderWeightOp_congr_weight hφ z w ht
  simp only [hasFirstOrderHyersUlamConstantOn_iff]
  refine and_congr_right' (forall₂_congr fun ε _ ↦ forall₂_congr fun x _ ↦ ?_)
  refine imp_congr (forall₂_congr fun t ht ↦ by rw [hop x t ht]) ?_
  exact exists_congr fun y ↦ and_congr_right' <| and_congr_left' <|
    forall₂_congr fun t ht ↦ by rw [hop y t ht]

/-- `PaperLib.ODE.IsFirstOrderHyersUlamStableOn` depends only on the values of `φ` on `I`. -/
theorem isFirstOrderHyersUlamStableOn_congr_weight {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {φ₁ φ₂ : ℝ → ℝ} {z : ℂ} {I : Set ℝ}
    (hφ : Set.EqOn φ₁ φ₂ I) :
    IsFirstOrderHyersUlamStableOn E φ₁ z I ↔ IsFirstOrderHyersUlamStableOn E φ₂ z I :=
  exists_congr fun _ ↦ hasFirstOrderHyersUlamConstantOn_congr_weight hφ

/-- On an open set `I`, `PaperLib.ODE.HasFirstOrderHyersUlamConstantOn` is equivalent to the
corresponding condition formulated with `derivWithin · I`. -/
theorem hasFirstOrderHyersUlamConstantOn_iff_derivWithin_of_isOpen {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] {φ : ℝ → ℝ} {z : ℂ}
    {I : Set ℝ} {K : ℝ} (hI : IsOpen I) :
    HasFirstOrderHyersUlamConstantOn E φ z I K ↔
      0 < K ∧ ∀ ε > 0, ∀ x : ℝ → E, DifferentiableOn ℝ x I →
        (∀ t ∈ I, ‖φ t • derivWithin x I t + z • x t‖ ≤ ε) →
        ∃ y : ℝ → E, DifferentiableOn ℝ y I ∧
          (∀ t ∈ I, φ t • derivWithin y I t + z • y t = 0) ∧
          ∀ t ∈ I, ‖y t - x t‖ ≤ K * ε := by
  have heq : ∀ w : ℝ → E, ∀ t ∈ I,
      firstOrderWeightOp φ z w t = φ t • derivWithin w I t + z • w t :=
    fun w t ht ↦ by rw [firstOrderWeightOp_apply, derivWithin_of_isOpen hI ht]
  rw [hasFirstOrderHyersUlamConstantOn_def]
  refine and_congr_right' (forall₂_congr fun ε _ ↦ forall₂_congr fun x _ ↦ ?_)
  refine imp_congr (forall₂_congr fun t ht ↦ by rw [heq x t ht]) ?_
  exact exists_congr fun y ↦ and_congr_right' <| and_congr_left' <|
    forall₂_congr fun t ht ↦ by rw [heq y t ht]

/-- Quantitative Hyers–Ulam stability constant `K > 0` on `I : Set ℝ` for the inhomogeneous
first-order weighted equation `φ(t) y'(t) + z y(t) = f(t)` in a complex normed space `E`: every
differentiable `ε`-approximate solution on `I` lies within uniform distance `K * ε` on `I` of an
exact differentiable solution. -/
def HasFirstOrderInhomogeneousHyersUlamConstantOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (φ : ℝ → ℝ) (z : ℂ) (f : ℝ → E) (I : Set ℝ)
    (K : ℝ) : Prop :=
  0 < K ∧ ∀ ε > 0, ∀ x : ℝ → E, DifferentiableOn ℝ x I →
    (∀ t ∈ I, ‖firstOrderWeightOp φ z x t - f t‖ ≤ ε) →
    ∃ y : ℝ → E, DifferentiableOn ℝ y I ∧
      (∀ t ∈ I, firstOrderWeightOp φ z y t = f t) ∧
      ∀ t ∈ I, ‖y t - x t‖ ≤ K * ε

theorem hasFirstOrderInhomogeneousHyersUlamConstantOn_def {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (φ : ℝ → ℝ) (z : ℂ) (f : ℝ → E) (I : Set ℝ) (K : ℝ) :
    HasFirstOrderInhomogeneousHyersUlamConstantOn φ z f I K =
      (0 < K ∧ ∀ ε > 0, ∀ x : ℝ → E, DifferentiableOn ℝ x I →
        (∀ t ∈ I, ‖firstOrderWeightOp φ z x t - f t‖ ≤ ε) →
        ∃ y : ℝ → E, DifferentiableOn ℝ y I ∧
          (∀ t ∈ I, firstOrderWeightOp φ z y t = f t) ∧
          ∀ t ∈ I, ‖y t - x t‖ ≤ K * ε) := by rfl

@[grind =] theorem hasFirstOrderInhomogeneousHyersUlamConstantOn_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] {φ : ℝ → ℝ} {z : ℂ}
    {f : ℝ → E} {I : Set ℝ} {K : ℝ} :
    HasFirstOrderInhomogeneousHyersUlamConstantOn φ z f I K ↔
      0 < K ∧ ∀ ε > 0, ∀ x : ℝ → E, DifferentiableOn ℝ x I →
        (∀ t ∈ I, ‖firstOrderWeightOp φ z x t - f t‖ ≤ ε) →
        ∃ y : ℝ → E, DifferentiableOn ℝ y I ∧
          (∀ t ∈ I, firstOrderWeightOp φ z y t = f t) ∧
          ∀ t ∈ I, ‖y t - x t‖ ≤ K * ε := by rfl

/-- Existential Hyers–Ulam stability on `I : Set ℝ` for the inhomogeneous equation
`φ(t) y'(t) + z y(t) = f(t)` in a complex normed space `E`. -/
def IsFirstOrderInhomogeneousHyersUlamStableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (φ : ℝ → ℝ) (z : ℂ) (f : ℝ → E) (I : Set ℝ) : Prop :=
  ∃ K : ℝ, HasFirstOrderInhomogeneousHyersUlamConstantOn φ z f I K

theorem isFirstOrderInhomogeneousHyersUlamStableOn_def {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (φ : ℝ → ℝ) (z : ℂ) (f : ℝ → E) (I : Set ℝ) :
    IsFirstOrderInhomogeneousHyersUlamStableOn φ z f I =
      ∃ K : ℝ, HasFirstOrderInhomogeneousHyersUlamConstantOn φ z f I K := by rfl

@[grind =] theorem isFirstOrderInhomogeneousHyersUlamStableOn_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] {φ : ℝ → ℝ} {z : ℂ}
    {f : ℝ → E} {I : Set ℝ} :
    IsFirstOrderInhomogeneousHyersUlamStableOn φ z f I ↔
      ∃ K : ℝ, HasFirstOrderInhomogeneousHyersUlamConstantOn φ z f I K := by rfl

/-- Every inhomogeneous Hyers–Ulam stability constant `K` is strictly positive. -/
theorem HasFirstOrderInhomogeneousHyersUlamConstantOn.pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {φ : ℝ → ℝ} {z : ℂ} {f : ℝ → E} {I : Set ℝ} {K : ℝ}
    (h : HasFirstOrderInhomogeneousHyersUlamConstantOn φ z f I K) : 0 < K := h.1

/-- Any explicit inhomogeneous Hyers–Ulam constant witnesses
`PaperLib.ODE.IsFirstOrderInhomogeneousHyersUlamStableOn`. -/
theorem HasFirstOrderInhomogeneousHyersUlamConstantOn.isFirstOrderInhomogeneousHyersUlamStableOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] {φ : ℝ → ℝ} {z : ℂ}
    {f : ℝ → E} {I : Set ℝ} {K : ℝ}
    (h : HasFirstOrderInhomogeneousHyersUlamConstantOn φ z f I K) :
    IsFirstOrderInhomogeneousHyersUlamStableOn φ z f I := ⟨K, h⟩

/-- Enlarging the constant `K ≤ K'` preserves
`PaperLib.ODE.HasFirstOrderInhomogeneousHyersUlamConstantOn`. -/
theorem HasFirstOrderInhomogeneousHyersUlamConstantOn.mono_const {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] {φ : ℝ → ℝ} {z : ℂ} {f : ℝ → E}
    {I : Set ℝ} {K K' : ℝ} (h : HasFirstOrderInhomogeneousHyersUlamConstantOn φ z f I K)
    (hKK' : K ≤ K') : HasFirstOrderInhomogeneousHyersUlamConstantOn φ z f I K' := by
  refine ⟨lt_of_lt_of_le h.1 hKK', fun ε hε x hx hx_op ↦ ?_⟩
  obtain ⟨y, hy_diff, hy_sol, hy_est⟩ := h.2 ε hε x hx hx_op
  exact ⟨y, hy_diff, hy_sol, fun t ht ↦
    (hy_est t ht).trans (mul_le_mul_of_nonneg_right hKK' hε.le)⟩

/-- With zero forcing `f = 0`, `PaperLib.ODE.HasFirstOrderInhomogeneousHyersUlamConstantOn`
coincides with `PaperLib.ODE.HasFirstOrderHyersUlamConstantOn`. -/
theorem hasFirstOrderInhomogeneousHyersUlamConstantOn_zero_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] {φ : ℝ → ℝ} {z : ℂ} {I : Set ℝ}
    {K : ℝ} :
    HasFirstOrderInhomogeneousHyersUlamConstantOn φ z (0 : ℝ → E) I K ↔
      HasFirstOrderHyersUlamConstantOn E φ z I K := by
  simp only [hasFirstOrderInhomogeneousHyersUlamConstantOn_iff,
    hasFirstOrderHyersUlamConstantOn_iff, Pi.zero_apply, sub_zero]

/-- **Inhomogeneous forcing reduction**: on an open set `I`, if `φ y' + z y = 0` has Hyers–Ulam
constant `K` on `I` and `y_p` is a differentiable particular solution of `φ y_p' + z y_p = f` on
`I`, then every differentiable approximate solution satisfying `‖φ x' + z x - f‖ ≤ ε` on `I` lies
within `K * ε` of an exact differentiable solution of `φ y' + z y = f` on `I`. -/
theorem exists_inhomogeneous_sol_norm_sub_le_of_hasFirstOrderHyersUlamConstantOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] {φ : ℝ → ℝ} {z : ℂ} {I : Set ℝ}
    {K : ℝ} (hK : HasFirstOrderHyersUlamConstantOn E φ z I K) (hI : IsOpen I)
    {f y_p : ℝ → E} (hyp_diff : DifferentiableOn ℝ y_p I)
    (hyp_sol : ∀ t ∈ I, firstOrderWeightOp φ z y_p t = f t)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ → E} (hx_diff : DifferentiableOn ℝ x I)
    (hx_approx : ∀ t ∈ I, ‖firstOrderWeightOp φ z x t - f t‖ ≤ ε) :
    ∃ y : ℝ → E, DifferentiableOn ℝ y I ∧
      (∀ t ∈ I, firstOrderWeightOp φ z y t = f t) ∧
      ∀ t ∈ I, ‖y t - x t‖ ≤ K * ε := by
  have hsub_op : ∀ t ∈ I, ‖firstOrderWeightOp φ z (fun s ↦ x s - y_p s) t‖ ≤ ε := fun t ht ↦ by
    rw [firstOrderWeightOp_sub_apply φ z (hx_diff.differentiableAt (hI.mem_nhds ht))
      (hyp_diff.differentiableAt (hI.mem_nhds ht)), hyp_sol t ht]
    exact hx_approx t ht
  obtain ⟨y₀, hy₀_diff, hy₀_sol, hy₀_est⟩ :=
    hK.2 ε hε (fun s ↦ x s - y_p s) (hx_diff.sub hyp_diff) hsub_op
  refine ⟨fun s ↦ y₀ s + y_p s, hy₀_diff.add hyp_diff, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [firstOrderWeightOp_add_apply φ z (hy₀_diff.differentiableAt (hI.mem_nhds ht))
      (hyp_diff.differentiableAt (hI.mem_nhds ht)), hy₀_sol t ht, hyp_sol t ht, zero_add]
  · rw [show y₀ t + y_p t - x t = y₀ t - (x t - y_p t) by abel]
    exact hy₀_est t ht

/-- **Homogeneous–inhomogeneous equivalence of Hyers–Ulam constants**: on an open set `I`, given an
exact differentiable particular solution `y_p` of `φ y_p' + z y_p = f`, a constant `K` is a
Hyers–Ulam constant on `I` for `φ y' + z y = f` if and only if `K` is a Hyers–Ulam constant on `I`
for `φ y' + z y = 0`. -/
theorem hasFirstOrderInhomogeneousHyersUlamConstantOn_iff_homogeneous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] {φ : ℝ → ℝ} {z : ℂ}
    {f y_p : ℝ → E} {I : Set ℝ} {K : ℝ} (hI : IsOpen I)
    (hyp_diff : DifferentiableOn ℝ y_p I)
    (hyp_sol : ∀ t ∈ I, firstOrderWeightOp φ z y_p t = f t) :
    HasFirstOrderInhomogeneousHyersUlamConstantOn φ z f I K ↔
      HasFirstOrderHyersUlamConstantOn E φ z I K := by
  refine ⟨fun hK ↦ ⟨hK.1, fun ε hε x₀ hx₀ hx₀_op ↦ ?_⟩,
    fun hK ↦ ⟨hK.1, fun ε hε x hx hx_op ↦
      exists_inhomogeneous_sol_norm_sub_le_of_hasFirstOrderHyersUlamConstantOn
        hK hI hyp_diff hyp_sol hε hx hx_op⟩⟩
  have hadd_op : ∀ t ∈ I,
      ‖firstOrderWeightOp φ z (fun s ↦ x₀ s + y_p s) t - f t‖ ≤ ε := fun t ht ↦ by
    rw [firstOrderWeightOp_add_apply φ z (hx₀.differentiableAt (hI.mem_nhds ht))
      (hyp_diff.differentiableAt (hI.mem_nhds ht)), hyp_sol t ht, add_sub_cancel_right]
    exact hx₀_op t ht
  obtain ⟨y, hy_diff, hy_sol, hy_est⟩ :=
    hK.2 ε hε (fun s ↦ x₀ s + y_p s) (hx₀.add hyp_diff) hadd_op
  refine ⟨fun s ↦ y s - y_p s, hy_diff.sub hyp_diff, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [firstOrderWeightOp_sub_apply φ z (hy_diff.differentiableAt (hI.mem_nhds ht))
      (hyp_diff.differentiableAt (hI.mem_nhds ht)), hy_sol t ht, hyp_sol t ht, sub_self]
  · rw [show y t - y_p t - x₀ t = y t - (x₀ t + y_p t) by abel]
    exact hy_est t ht

/-- **Homogeneous–inhomogeneous equivalence of Hyers–Ulam stability**: on an open set `I`, given an
exact differentiable particular solution `y_p` of `φ y_p' + z y_p = f`, the inhomogeneous and
homogeneous equations are simultaneously Hyers–Ulam stable on `I`. -/
theorem isFirstOrderInhomogeneousHyersUlamStableOn_iff_homogeneous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] {φ : ℝ → ℝ} {z : ℂ}
    {f y_p : ℝ → E} {I : Set ℝ} (hI : IsOpen I)
    (hyp_diff : DifferentiableOn ℝ y_p I)
    (hyp_sol : ∀ t ∈ I, firstOrderWeightOp φ z y_p t = f t) :
    IsFirstOrderInhomogeneousHyersUlamStableOn φ z f I ↔
      IsFirstOrderHyersUlamStableOn E φ z I :=
  exists_congr fun _ ↦
    hasFirstOrderInhomogeneousHyersUlamConstantOn_iff_homogeneous hI hyp_diff hyp_sol

/-- Chain-rule intertwining of `PaperLib.ODE.firstOrderWeightOp` under pullback along a
differentiable map `τ : I → J` between open sets satisfying `φ_I t * deriv τ t = φ_J (τ t)` on
`I`. -/
theorem firstOrderWeightOp_comp_of_intertwine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {φ_I φ_J : ℝ → ℝ} {z : ℂ} {I J : Set ℝ} {τ : ℝ → ℝ} (hI : IsOpen I)
    (hJ : IsOpen J) (hτ_diff : DifferentiableOn ℝ τ I) (hτ_maps : Set.MapsTo τ I J)
    (hφ : ∀ t ∈ I, φ_I t * deriv τ t = φ_J (τ t)) {Y : ℝ → E} (hY : DifferentiableOn ℝ Y J) :
    ∀ t ∈ I, firstOrderWeightOp φ_I z (Y ∘ τ) t = firstOrderWeightOp φ_J z Y (τ t) := by
  intro t ht
  have hτ_at : DifferentiableAt ℝ τ t := hτ_diff.differentiableAt (hI.mem_nhds ht)
  have hY_at : DifferentiableAt ℝ Y (τ t) := hY.differentiableAt (hJ.mem_nhds (hτ_maps ht))
  have hchain : deriv (Y ∘ τ) t = deriv τ t • deriv Y (τ t) := deriv.scomp t hY_at hτ_at
  calc
    firstOrderWeightOp φ_I z (Y ∘ τ) t
      = φ_I t • (deriv τ t • deriv Y (τ t)) + z • Y (τ t) := by
          simp only [firstOrderWeightOp_apply, Function.comp_apply, hchain]
    _ = (φ_I t * deriv τ t) • deriv Y (τ t) + z • Y (τ t) := by rw [smul_smul]
    _ = φ_J (τ t) • deriv Y (τ t) + z • Y (τ t) := by rw [hφ t ht]
    _ = firstOrderWeightOp φ_J z Y (τ t) := rfl

private lemma intertwine_symm_of_diffeo {φ_I φ_J : ℝ → ℝ} {I J : Set ℝ} {τ σ : ℝ → ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hτ_diff : DifferentiableOn ℝ τ I)
    (hσ_diff : DifferentiableOn ℝ σ J) (hσ_maps : Set.MapsTo σ J I)
    (hτσ : ∀ u ∈ J, τ (σ u) = u) (hφ : ∀ t ∈ I, φ_I t * deriv τ t = φ_J (τ t)) :
    ∀ u ∈ J, φ_J u * deriv σ u = φ_I (σ u) := by
  intro u hu
  have hσ_at : DifferentiableAt ℝ σ u := hσ_diff.differentiableAt (hJ.mem_nhds hu)
  have hτ_at : DifferentiableAt ℝ τ (σ u) :=
    hτ_diff.differentiableAt (hI.mem_nhds (hσ_maps hu))
  have hev : (τ ∘ σ) =ᶠ[𝓝 u] id := Filter.eventuallyEq_of_mem (hJ.mem_nhds hu) fun v hv ↦ hτσ v hv
  have hmul_one : deriv τ (σ u) * deriv σ u = 1 := by
    have hd : deriv (τ ∘ σ) u = 1 := by rw [hev.deriv_eq, deriv_id]
    rwa [deriv_comp u hτ_at hσ_at] at hd
  calc
    φ_J u * deriv σ u = φ_J (τ (σ u)) * deriv σ u := by rw [hτσ u hu]
    _ = (φ_I (σ u) * deriv τ (σ u)) * deriv σ u := by rw [hφ (σ u) (hσ_maps hu)]
    _ = φ_I (σ u) * (deriv τ (σ u) * deriv σ u) := by ring
    _ = φ_I (σ u) := by rw [hmul_one, mul_one]

/-- One-way transfer of a Hyers–Ulam stability constant `K` from `(φ_J, J)` to `(φ_I, I)` along
mutually inverse differentiable maps `τ : I → J` and `σ : J → I` intertwining the weights. -/
theorem hasFirstOrderHyersUlamConstantOn_of_diffeo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {φ_I φ_J : ℝ → ℝ} {z : ℂ} {I J : Set ℝ}
    {τ σ : ℝ → ℝ} {K : ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hτ_diff : DifferentiableOn ℝ τ I) (hσ_diff : DifferentiableOn ℝ σ J)
    (hτ_maps : Set.MapsTo τ I J) (hσ_maps : Set.MapsTo σ J I)
    (hστ : ∀ t ∈ I, σ (τ t) = t) (hτσ : ∀ u ∈ J, τ (σ u) = u)
    (hφ : ∀ t ∈ I, φ_I t * deriv τ t = φ_J (τ t))
    (hKJ : HasFirstOrderHyersUlamConstantOn E φ_J z J K) :
    HasFirstOrderHyersUlamConstantOn E φ_I z I K := by
  have hφ_symm := intertwine_symm_of_diffeo hI hJ hτ_diff hσ_diff hσ_maps hτσ hφ
  refine ⟨hKJ.1, fun ε hε x hx hx_op ↦ ?_⟩
  have hX_op : ∀ u ∈ J, ‖firstOrderWeightOp φ_J z (x ∘ σ) u‖ ≤ ε := fun u hu ↦ by
    rw [firstOrderWeightOp_comp_of_intertwine hJ hI hσ_diff hσ_maps hφ_symm hx u hu]
    exact hx_op (σ u) (hσ_maps hu)
  obtain ⟨Y, hY_diff, hY_sol, hY_est⟩ := hKJ.2 ε hε (x ∘ σ) (hx.comp hσ_diff hσ_maps) hX_op
  refine ⟨Y ∘ τ, hY_diff.comp hτ_diff hτ_maps, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [firstOrderWeightOp_comp_of_intertwine hI hJ hτ_diff hτ_maps hφ hY_diff t ht]
    exact hY_sol (τ t) (hτ_maps ht)
  · simpa only [Function.comp_apply, hστ t ht] using hY_est (τ t) (hτ_maps ht)

/-- **Diffeomorphism invariance of quantitative Hyers–Ulam constants**: mutually inverse
differentiable coordinate changes `τ : I → J` and `σ : J → I` between open sets intertwining
`φ_I t * deriv τ t = φ_J (τ t)` preserve `PaperLib.ODE.HasFirstOrderHyersUlamConstantOn` with the
exact same constant `K`. -/
theorem hasFirstOrderHyersUlamConstantOn_iff_of_diffeo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {φ_I φ_J : ℝ → ℝ} {z : ℂ} {I J : Set ℝ}
    {τ σ : ℝ → ℝ} {K : ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hτ_diff : DifferentiableOn ℝ τ I) (hσ_diff : DifferentiableOn ℝ σ J)
    (hτ_maps : Set.MapsTo τ I J) (hσ_maps : Set.MapsTo σ J I)
    (hστ : ∀ t ∈ I, σ (τ t) = t) (hτσ : ∀ u ∈ J, τ (σ u) = u)
    (hφ : ∀ t ∈ I, φ_I t * deriv τ t = φ_J (τ t)) :
    HasFirstOrderHyersUlamConstantOn E φ_I z I K ↔
      HasFirstOrderHyersUlamConstantOn E φ_J z J K :=
  ⟨hasFirstOrderHyersUlamConstantOn_of_diffeo hJ hI hσ_diff hτ_diff hσ_maps hτ_maps hτσ hστ
      (intertwine_symm_of_diffeo hI hJ hτ_diff hσ_diff hσ_maps hτσ hφ),
    hasFirstOrderHyersUlamConstantOn_of_diffeo hI hJ hτ_diff hσ_diff hτ_maps hσ_maps hστ hτσ hφ⟩

/-- **Diffeomorphism invariance of first-order Hyers–Ulam stability** between open sets under
intertwined differentiable coordinate changes. -/
theorem isFirstOrderHyersUlamStableOn_iff_of_diffeo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {φ_I φ_J : ℝ → ℝ} {z : ℂ} {I J : Set ℝ}
    {τ σ : ℝ → ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hτ_diff : DifferentiableOn ℝ τ I) (hσ_diff : DifferentiableOn ℝ σ J)
    (hτ_maps : Set.MapsTo τ I J) (hσ_maps : Set.MapsTo σ J I)
    (hστ : ∀ t ∈ I, σ (τ t) = t) (hτσ : ∀ u ∈ J, τ (σ u) = u)
    (hφ : ∀ t ∈ I, φ_I t * deriv τ t = φ_J (τ t)) :
    IsFirstOrderHyersUlamStableOn E φ_I z I ↔ IsFirstOrderHyersUlamStableOn E φ_J z J :=
  exists_congr fun _ ↦ hasFirstOrderHyersUlamConstantOn_iff_of_diffeo
    hI hJ hτ_diff hσ_diff hτ_maps hσ_maps hστ hτσ hφ

end FirstOrderStability

/-! ### 4. Bourbaki Majorant and Cauchy Filter-Limit Bound -/

section BourbakiMajorant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Bourbaki derivative-majorant inequality on `[u, v]`**: if `w : ℝ → E` is differentiable at
every point of `Set.Icc u v` (`u ≤ v`), `G : ℝ → ℝ` has derivative `G' t` at every point of
`Set.Icc u v`, and `‖deriv w t‖ ≤ G' t` on `Set.Icc u v`, then `‖w v - w u‖ ≤ G v - G u`. -/
theorem norm_sub_le_of_norm_hasDerivAt_le_on_Icc {w : ℝ → E} {G G' : ℝ → ℝ} {u v : ℝ}
    (huv : u ≤ v) (hw : ∀ t ∈ Set.Icc u v, DifferentiableAt ℝ w t)
    (hG : ∀ t ∈ Set.Icc u v, HasDerivAt G (G' t) t)
    (hbound : ∀ t ∈ Set.Icc u v, ‖deriv w t‖ ≤ G' t) :
    ‖w v - w u‖ ≤ G v - G u := by
  have hw_cont : ContinuousOn (fun t ↦ w t - w u) (Set.Icc u v) :=
    fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt.sub continuousWithinAt_const
  have hw_rderiv : ∀ t ∈ Set.Ico u v,
      HasDerivWithinAt (fun s ↦ w s - w u) (deriv w t) (Set.Ici t) t :=
    fun t ht ↦ ((hw t (Set.Ico_subset_Icc_self ht)).hasDerivAt.sub_const (w u)).hasDerivWithinAt
  have hG_cont : ContinuousOn (fun t ↦ G t - G u) (Set.Icc u v) :=
    fun t ht ↦ (hG t ht).continuousAt.continuousWithinAt.sub continuousWithinAt_const
  have hG_rderiv : ∀ t ∈ Set.Ico u v,
      HasDerivWithinAt (fun s ↦ G s - G u) (G' t) (Set.Ici t) t :=
    fun t ht ↦ ((hG t (Set.Ico_subset_Icc_self ht)).sub_const (G u)).hasDerivWithinAt
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' hw_cont hw_rderiv (by simp)
    hG_cont hG_rderiv (fun t ht ↦ hbound t (Set.Ico_subset_Icc_self ht))
    (Set.right_mem_Icc.mpr huv)

/-- **Symmetric Bourbaki majorant bound on a convex set**: if `w : ℝ → E` is differentiable at
every point of a convex set `I ⊆ ℝ`, `G` has derivative `G' t` on `I`, and `‖deriv w t‖ ≤ G' t`
on `I`, then `‖w v - w u‖ ≤ |G v - G u|` for all `u, v ∈ I`. -/
theorem norm_sub_le_abs_of_norm_deriv_le {I : Set ℝ} (hI : Convex ℝ I) {w : ℝ → E}
    {G G' : ℝ → ℝ} (hw : ∀ t ∈ I, DifferentiableAt ℝ w t)
    (hG : ∀ t ∈ I, HasDerivAt G (G' t) t) (hbound : ∀ t ∈ I, ‖deriv w t‖ ≤ G' t) :
    ∀ u ∈ I, ∀ v ∈ I, ‖w v - w u‖ ≤ |G v - G u| := by
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · have hsub : Set.Icc u v ⊆ I := hI.ordConnected.out hu hv
    exact (norm_sub_le_of_norm_hasDerivAt_le_on_Icc huv
      (fun t ht ↦ hw t (hsub ht)) (fun t ht ↦ hG t (hsub ht))
      (fun t ht ↦ hbound t (hsub ht))).trans (le_abs_self _)
  · have hsub : Set.Icc v u ⊆ I := hI.ordConnected.out hv hu
    calc
      ‖w v - w u‖ = ‖w u - w v‖ := norm_sub_rev (w v) (w u)
      _ ≤ G u - G v := norm_sub_le_of_norm_hasDerivAt_le_on_Icc hvu
          (fun t ht ↦ hw t (hsub ht)) (fun t ht ↦ hG t (hsub ht))
          (fun t ht ↦ hbound t (hsub ht))
      _ ≤ |G u - G v| := le_abs_self _
      _ = |G v - G u| := abs_sub_comm (G u) (G v)

/-- **Cauchy filter-limit existence and error bound from a derivative majorant**: in a complete
real normed space `E`, if `‖deriv w t‖ ≤ G' t` on a convex set `I ⊆ ℝ` and `G` converges to `L`
along a nontrivial filter `l ≤ 𝓟 I`, then `w` converges along `l` to a limit `c : E` satisfying
`‖c - w t‖ ≤ |L - G t|` for every `t ∈ I`. -/
theorem exists_tendsto_norm_sub_le_of_norm_deriv_le [CompleteSpace E] {I : Set ℝ}
    (hI : Convex ℝ I) {w : ℝ → E} {G G' : ℝ → ℝ}
    (hw : ∀ t ∈ I, DifferentiableAt ℝ w t) (hG : ∀ t ∈ I, HasDerivAt G (G' t) t)
    (hbound : ∀ t ∈ I, ‖deriv w t‖ ≤ G' t) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓟 I)
    {L : ℝ} (hGL : Filter.Tendsto G l (𝓝 L)) :
    ∃ c : E, Filter.Tendsto w l (𝓝 c) ∧ ∀ t ∈ I, ‖c - w t‖ ≤ |L - G t| := by
  have hmaj := norm_sub_le_abs_of_norm_deriv_le hI hw hG hbound
  have hI_mem : I ∈ l := Filter.le_principal_iff.mp hl
  obtain ⟨_, hcG⟩ := Metric.cauchy_iff.mp hGL.cauchy_map
  have hcauchy_w : Cauchy (Filter.map w l) := by
    refine Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    obtain ⟨V, hV_mem, hV_dist⟩ := hcG ε hε
    refine ⟨w '' (G ⁻¹' V ∩ I),
      Filter.image_mem_map (Filter.inter_mem hV_mem hI_mem), ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    calc
      dist (w u) (w v) = ‖w u - w v‖ := dist_eq_norm (w u) (w v)
      _ ≤ |G u - G v| := hmaj v hv.2 u hu.2
      _ = dist (G u) (G v) := (Real.dist_eq (G u) (G v)).symm
      _ < ε := hV_dist (G u) hu.1 (G v) hv.1
  obtain ⟨c, hc⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy_w
  refine ⟨c, hc, fun t ht ↦ ?_⟩
  exact le_of_tendsto_of_tendsto ((hc.sub tendsto_const_nhds).norm)
    ((hGL.sub tendsto_const_nhds).abs)
    (Filter.eventually_of_mem hI_mem fun s hs ↦ hmaj t ht s hs)

end BourbakiMajorant

/-! ### 5. Concrete Stability and Instability Witnesses -/

section Witnesses

/-- **Positive witness**: the constant-coefficient equation `y'(t) + y(t) = 0` on `(0, ∞)` has
Hyers–Ulam stability constant `K = 1`. -/
theorem hasFirstOrderHyersUlamConstantOn_const_one_one_Ioi_zero :
    HasFirstOrderHyersUlamConstantOn ℂ (fun _ ↦ 1) 1 (Set.Ioi 0) 1 := by
  refine ⟨zero_lt_one, fun ε hε x hx hx_op ↦ ?_⟩
  let w : ℝ → ℂ := fun t ↦ Complex.exp t * x t
  let G : ℝ → ℝ := fun t ↦ ε * Real.exp t
  have hw_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt w (Complex.exp t * firstOrderWeightOp (fun _ ↦ 1) 1 x t) t := by
    intro t ht
    have hx_at : DifferentiableAt ℝ x t := hx.differentiableAt (isOpen_Ioi.mem_nhds ht)
    have hexp_at : HasDerivAt (fun s : ℝ ↦ Complex.exp s) (Complex.exp t) t := by
      simpa using (Complex.hasDerivAt_exp (t : ℂ)).comp_ofReal
    convert hexp_at.mul hx_at.hasDerivAt using 1
    simp only [firstOrderWeightOp_apply, one_smul]; ring
  have hw_diff : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ w t :=
    fun t ht ↦ (hw_deriv t ht).differentiableAt
  have hG_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt G (ε * Real.exp t) t :=
    fun t _ ↦ (Real.hasDerivAt_exp t).const_mul ε
  have hw_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖deriv w t‖ ≤ ε * Real.exp t := by
    intro t ht
    rw [(hw_deriv t ht).deriv, norm_mul, Complex.norm_exp_ofReal]
    calc
      Real.exp t * ‖firstOrderWeightOp (fun _ ↦ 1) 1 x t‖
        ≤ Real.exp t * ε := mul_le_mul_of_nonneg_left (hx_op t ht) (Real.exp_pos t).le
      _ = ε * Real.exp t := mul_comm _ _
  have hG_lim : Filter.Tendsto G (𝓝[>] 0) (𝓝 ε) := by
    have h0 : ε * Real.exp 0 = ε := by simp
    rw [← h0]
    exact ((Real.continuous_exp.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).const_mul ε
  obtain ⟨c, _, hc_est⟩ := exists_tendsto_norm_sub_le_of_norm_deriv_le (convex_Ioi 0)
    hw_diff hG_deriv hw_bound (Filter.le_principal_iff.mpr self_mem_nhdsWithin) hG_lim
  let y : ℝ → ℂ := fun t ↦ c * Complex.exp (-t)
  have hy_hasDeriv : ∀ t : ℝ, HasDerivAt y (-c * Complex.exp (-t)) t := fun t ↦ by
    have hneg : HasDerivAt (fun s : ℝ ↦ (-s : ℂ)) (-1 : ℂ) t := by
      simpa using (hasDerivAt_neg t).ofReal_comp
    simpa [y] using hneg.cexp.const_mul c
  refine ⟨y, fun t _ ↦ (hy_hasDeriv t).differentiableAt.differentiableWithinAt,
    fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [firstOrderWeightOp_apply, (hy_hasDeriv t).deriv, y, one_smul]; ring
  · have hw_inv : w t * Complex.exp (-t) = x t := by
      calc
        w t * Complex.exp (-t) = x t * (Complex.exp t * Complex.exp (-t)) := by dsimp [w]; ring
        _ = x t * Complex.exp ((t : ℂ) + -(t : ℂ)) := by rw [← Complex.exp_add]
        _ = x t := by simp
    have hyx : y t - x t = (c - w t) * Complex.exp (-t) := by rw [← hw_inv]; dsimp [y]; ring
    have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have habs : |ε - G t| = ε * (Real.exp t - 1) := by
      have hneg : ε - ε * Real.exp t ≤ 0 := by nlinarith
      dsimp [G]; rw [abs_of_nonpos hneg]; ring
    rw [hyx, norm_mul, show (-t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal]
    calc
      ‖c - w t‖ * Real.exp (-t)
        ≤ |ε - G t| * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (hc_est t ht) (Real.exp_pos (-t)).le
      _ = ε * (Real.exp t * Real.exp (-t) - Real.exp (-t)) := by rw [habs]; ring
      _ = ε * (1 - Real.exp (-t)) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ 1 * ε := by nlinarith [Real.exp_pos (-t)]

/-- Existential Hyers–Ulam stability of `y'(t) + y(t) = 0` on `(0, ∞)`. -/
theorem isFirstOrderHyersUlamStableOn_const_one_one_Ioi_zero :
    IsFirstOrderHyersUlamStableOn ℂ (fun _ ↦ 1) 1 (Set.Ioi 0) :=
  hasFirstOrderHyersUlamConstantOn_const_one_one_Ioi_zero.isFirstOrderHyersUlamStableOn

/-- **Sharpness witness**: no constant `K < 1` is a Hyers–Ulam stability constant for
`y'(t) + y(t) = 0` on `(0, ∞)`. -/
theorem not_hasFirstOrderHyersUlamConstantOn_const_one_one_Ioi_zero_of_lt_one {K : ℝ}
    (hK : K < 1) : ¬ HasFirstOrderHyersUlamConstantOn ℂ (fun _ ↦ 1) 1 (Set.Ioi 0) K := by
  intro hHU
  let x : ℝ → ℂ := fun _ ↦ (1 : ℂ)
  have hx_diff : DifferentiableOn ℝ x (Set.Ioi 0) := differentiableOn_const 1
  have hx_op : ∀ t ∈ Set.Ioi (0 : ℝ), ‖firstOrderWeightOp (fun _ ↦ 1) 1 x t‖ ≤ 1 :=
    fun _ _ ↦ by simp [firstOrderWeightOp_apply, x]
  obtain ⟨y, hy_diff, hy_sol, hy_est⟩ := hHU.2 1 zero_lt_one x hx_diff hx_op
  let w : ℝ → ℂ := fun t ↦ Complex.exp t * y t
  have hw_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt w 0 t := by
    intro t ht
    have hy_at : DifferentiableAt ℝ y t := hy_diff.differentiableAt (isOpen_Ioi.mem_nhds ht)
    have hexp_at : HasDerivAt (fun s : ℝ ↦ Complex.exp s) (Complex.exp t) t := by
      simpa using (Complex.hasDerivAt_exp (t : ℂ)).comp_ofReal
    have h0 := hy_sol t ht
    simp only [firstOrderWeightOp_apply, one_smul] at h0
    convert hexp_at.mul hy_at.hasDerivAt using 1
    calc
      (0 : ℂ) = Complex.exp t * (deriv y t + y t) := by rw [h0, mul_zero]
      _ = Complex.exp t * y t + Complex.exp t * deriv y t := by ring
  have hw_const : ∀ t ∈ Set.Ioi (0 : ℝ), w t = w 1 := by
    have hw_at : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ w t :=
      fun t ht ↦ (hw_deriv t ht).differentiableAt
    have hw_dzero : ∀ t ∈ Set.Ioi (0 : ℝ), ‖deriv w t‖ ≤ 0 :=
      fun t ht ↦ by simp [(hw_deriv t ht).deriv]
    intro t ht
    have hle := norm_sub_le_abs_of_norm_deriv_le (convex_Ioi 0) hw_at
      (fun s _ ↦ hasDerivAt_const s (0 : ℝ)) hw_dzero 1 zero_lt_one t ht
    simpa [sub_eq_zero] using hle
  let c₀ : ℂ := w 1
  have hy_eq : ∀ t ∈ Set.Ioi (0 : ℝ), y t = c₀ * Complex.exp (-t) := fun t ht ↦ by
    have hwt : Complex.exp t * y t = c₀ := hw_const t ht
    calc
      y t = (Complex.exp t * y t) * Complex.exp (-t) := by
        rw [mul_comm (Complex.exp t), mul_assoc, ← Complex.exp_add, add_neg_cancel,
          Complex.exp_zero, mul_one]
      _ = c₀ * Complex.exp (-t) := by rw [hwt]
  have h1K : 0 < 1 - K := sub_pos.mpr hK
  let t : ℝ := ‖c₀‖ / (1 - K) + 1
  have ht : t ∈ Set.Ioi (0 : ℝ) := by
    change 0 < ‖c₀‖ / (1 - K) + 1
    positivity
  have hnorm_y : ‖y t‖ = ‖c₀‖ * Real.exp (-t) := by
    rw [hy_eq t ht, norm_mul, show (-t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal]
  have h1 : 1 - ‖y t‖ ≤ K := by
    have hsub : ‖(1 : ℂ)‖ - ‖y t‖ ≤ ‖(1 : ℂ) - y t‖ := norm_sub_norm_le _ _
    have hest : ‖y t - 1‖ ≤ K := by simpa [x] using hy_est t ht
    rw [norm_one, norm_sub_rev] at hsub
    exact hsub.trans hest
  have hle_exp : (1 - K) * Real.exp t ≤ ‖c₀‖ := by
    have hle : 1 - K ≤ ‖c₀‖ * Real.exp (-t) := by linarith
    calc
      (1 - K) * Real.exp t ≤ (‖c₀‖ * Real.exp (-t)) * Real.exp t :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos t).le
      _ = ‖c₀‖ * (Real.exp (-t) * Real.exp t) := by ring
      _ = ‖c₀‖ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hexp_lb : (1 - K) * (t + 1) ≤ (1 - K) * Real.exp t :=
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) h1K.le
  have hval : (1 - K) * (t + 1) = ‖c₀‖ + 2 * (1 - K) := by
    dsimp [t]
    have hne : 1 - K ≠ 0 := h1K.ne'
    field_simp [hne]
    ring
  linarith

/-- **Negative witness**: the equation `y'(t) = 0` (`φ ≡ 1`, `z = 0`) is not Hyers–Ulam stable on
`(0, ∞)`. -/
theorem not_isFirstOrderHyersUlamStableOn_const_one_zero_Ioi_zero :
    ¬ IsFirstOrderHyersUlamStableOn ℂ (fun _ ↦ 1) 0 (Set.Ioi 0) := by
  rintro ⟨K, hK⟩
  have hK_pos : 0 < K := hK.pos
  let x : ℝ → ℂ := fun t ↦ (t : ℂ)
  have hx_deriv : ∀ t : ℝ, HasDerivAt x 1 t :=
    fun t ↦ by simpa [x] using (hasDerivAt_id t).ofReal_comp
  have hx_diff : DifferentiableOn ℝ x (Set.Ioi 0) :=
    fun t _ ↦ (hx_deriv t).differentiableAt.differentiableWithinAt
  have hx_op : ∀ t ∈ Set.Ioi (0 : ℝ), ‖firstOrderWeightOp (fun _ ↦ 1) 0 x t‖ ≤ 1 :=
    fun t _ ↦ by simp [firstOrderWeightOp_apply, (hx_deriv t).deriv]
  obtain ⟨y, hy_diff, hy_sol, hy_est⟩ := hK.2 1 zero_lt_one x hx_diff hx_op
  have hy_const : ∀ t ∈ Set.Ioi (0 : ℝ), y t = y 1 := by
    have hy_at : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ y t :=
      fun t ht ↦ hy_diff.differentiableAt (isOpen_Ioi.mem_nhds ht)
    have hy_dzero : ∀ t ∈ Set.Ioi (0 : ℝ), ‖deriv y t‖ ≤ 0 := fun t ht ↦ by
      have h0 := hy_sol t ht
      simp only [firstOrderWeightOp_apply, one_smul, zero_smul, add_zero] at h0
      simp [h0]
    intro t ht
    have hle := norm_sub_le_abs_of_norm_deriv_le (convex_Ioi 0) hy_at
      (fun s _ ↦ hasDerivAt_const s (0 : ℝ)) hy_dzero 1 zero_lt_one t ht
    simpa [sub_eq_zero] using hle
  let T : ℝ := 2 * K + 2
  have hT_pos : T ∈ Set.Ioi (0 : ℝ) := by change 0 < 2 * K + 2; linarith
  have h1 : ‖y 1 - (1 : ℂ)‖ ≤ K := by simpa [x] using hy_est 1 zero_lt_one
  have hT : ‖y 1 - (T : ℂ)‖ ≤ K := by
    have h := hy_est T hT_pos
    rwa [hy_const T hT_pos, mul_one] at h
  have hdist : T - 1 ≤ 2 * K := by
    have hnorm : ‖((T - 1 : ℝ) : ℂ)‖ = T - 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [T]; linarith)]
    calc
      T - 1 = ‖(T : ℂ) - (1 : ℂ)‖ := by rw [← Complex.ofReal_one, ← Complex.ofReal_sub, hnorm]
      _ = ‖(y 1 - (1 : ℂ)) - (y 1 - (T : ℂ))‖ := by ring_nf
      _ ≤ ‖y 1 - (1 : ℂ)‖ + ‖y 1 - (T : ℂ)‖ := norm_sub_le _ _
      _ ≤ K + K := add_le_add h1 hT
      _ = 2 * K := by ring
  dsimp [T] at hdist
  linarith

end Witnesses

end PaperLib.ODE
