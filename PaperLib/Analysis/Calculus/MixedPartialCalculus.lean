/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Coordinate Partial Derivatives, Multivariate Mixed Partials, Leibniz, and Faà di Bruno

Directional coordinate partial derivatives `ContDiff.partialDir`, finite-order permutation
symmetry of `iteratedFDeriv` for real $C^m$ maps, subset-indexed mixed partial derivatives
`ContDiff.mixedPartial` with Schwarz order independence, the multivariate mixed-partial Leibniz
product rule `ContDiff.mixedPartial_mul`, and the multivariate mixed-partial Faà di Bruno formula
`ContDiff.mixedPartial_comp` for holomorphic outer compositions.

## Main declarations

* `ContDiff.partialDir`, `ContDiff.partialDir_def`, `ContDiff.partialDir_apply`,
  `ContDiff.partialDir_congr_of_eventuallyEq`, `ContDiff.partialDir_congrOn`,
  `ContDiff.partialDir_const`, `ContDiff.partialDir_zero_fun`, `ContDiff.partialDir_neg`,
  `ContDiff.partialDir_const_smul`, `ContDiff.partialDir_fun_smul`, `ContDiff.partialDir_add`,
  `ContDiff.partialDir_sub`, `ContDiff.partialDir_sum`, `ContDiff.partialDir_mul`,
  `ContDiff.partialDir_prod`, `ContDiff.partialDir_comp_holomorphic`,
  `ContDiff.partialDir_eq_fderiv`, `ContDiff.contDiffOn_partialDir`.
* `ContDiff.iteratedFDeriv_comp_perm`: total permutation symmetry of `iteratedFDeriv ℝ m f x` for
  finite-$C^m$ maps.
* `ContDiff.foldPartial`, `ContDiff.foldPartial_def`, `ContDiff.mixedPartial`,
  `ContDiff.mixedPartial_def`, `ContDiff.mixedPartial_apply`, `ContDiff.mixedPartial_empty`,
  `ContDiff.mixedPartial_singleton`, `ContDiff.mixedPartial_zero_fun`,
  `ContDiff.mixedPartial_const`, `ContDiff.mixedPartial_const_smul`, `ContDiff.mixedPartial_neg`,
  `ContDiff.contDiffOn_mixedPartial`, `ContDiff.mixedPartial_eq_iteratedFDeriv`,
  `ContDiff.mixedPartial_eq_partialDir_erase`, `ContDiff.mixedPartial_insert`,
  `ContDiff.mixedPartial_add`, `ContDiff.mixedPartial_sub`.
* `ContDiff.mixedPartial_mul`, `ContDiff.mixedPartial_fun_mul`: multivariate mixed-partial Leibniz
  product rule.
* `ContDiff.mixedPartial_comp`, `ContDiff.mixedPartial_univ_comp`, `ContDiff.mixedPartial_pow`,
  `ContDiff.mixedPartial_univ_pow`: multivariate mixed-partial Faà di Bruno formula and
  full-coordinate / power specializations.
* `ContDiff.mixedPartial_cexp_linear`, `ContDiff.mixedPartial_sq_pair`,
  `ContDiff.mixedPartial_sq_bilinear_witness`: concrete non-vacuity evaluations.
-/

public section

noncomputable section

open Filter Set Finset
open scoped ContDiff Topology

namespace ContDiff

/-! ### 1. Directional coordinate partial derivatives -/

section PartialDir

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional coordinate partial derivative of `f : (ι → ℝ) → E` in coordinate `j` at `t`,
defined as the ordinary derivative of the slice `u ↦ f (Function.update t j u)` at `t j`. Takes
the totalized fallback value `0` when the coordinate slice is not differentiable at `t j`. -/
def partialDir [DecidableEq ι] (j : ι) (f : (ι → ℝ) → E) (t : ι → ℝ) : E :=
  deriv (fun u : ℝ ↦ f (Function.update t j u)) (t j)

/-- Unapplied definitional equation for `ContDiff.partialDir`. -/
theorem partialDir_def [DecidableEq ι] (j : ι) (f : (ι → ℝ) → E) :
    partialDir j f = fun t ↦ deriv (fun u : ℝ ↦ f (Function.update t j u)) (t j) := by
  funext t
  rw [partialDir]

/-- Applied definitional equation for `ContDiff.partialDir`. -/
theorem partialDir_apply [DecidableEq ι] (j : ι) (f : (ι → ℝ) → E) (t : ι → ℝ) :
    partialDir j f t = deriv (fun u : ℝ ↦ f (Function.update t j u)) (t j) := by
  rw [partialDir]

/-- Local congruence of `ContDiff.partialDir` along a coordinate slice germ. -/
theorem partialDir_congr_of_eventuallyEq [DecidableEq ι] {j : ι} {f g : (ι → ℝ) → E}
    {t : ι → ℝ}
    (h : (fun u : ℝ ↦ f (Function.update t j u)) =ᶠ[𝓝 (t j)]
      fun u : ℝ ↦ g (Function.update t j u)) :
    partialDir j f t = partialDir j g t := by
  rw [partialDir_apply, partialDir_apply]
  exact h.deriv_eq

/-- Two functions agreeing on an open set `T` have the same `partialDir` at every `t ∈ T`. -/
theorem partialDir_congrOn [DecidableEq ι] (j : ι) {T : Set (ι → ℝ)} (hT : IsOpen T)
    {f g : (ι → ℝ) → E} (hfg : Set.EqOn f g T) {t : ι → ℝ} (ht : t ∈ T) :
    partialDir j f t = partialDir j g t := by
  refine partialDir_congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (Function.update t j) (t j) :=
    ((continuous_update j).comp (continuous_const.prodMk continuous_id)).continuousAt
  have hmem : (Function.update t j) ⁻¹' T ∈ 𝓝 (t j) :=
    hcont.preimage_mem_nhds (by simpa only [Function.update_eq_self] using hT.mem_nhds ht)
  filter_upwards [hmem] with u hu
  exact hfg hu

@[simp]
theorem partialDir_const [DecidableEq ι] (j : ι) (c : E) (t : ι → ℝ) :
    partialDir j (fun _ ↦ c) t = 0 := by
  simp [partialDir_apply]

@[simp]
theorem partialDir_zero_fun [DecidableEq ι] (j : ι) (t : ι → ℝ) :
    partialDir j (0 : (ι → ℝ) → E) t = 0 := by
  simp [partialDir_apply]

@[simp]
theorem partialDir_neg [DecidableEq ι] (j : ι) (f : (ι → ℝ) → E) (t : ι → ℝ) :
    partialDir j (fun y ↦ -f y) t = -partialDir j f t := by
  rw [partialDir_apply, partialDir_apply]
  exact deriv.fun_neg (f := fun u ↦ f (Function.update t j u)) (x := t j)

@[simp]
theorem partialDir_const_smul [DecidableEq ι] (j : ι) (c : ℝ) (f : (ι → ℝ) → E) (t : ι → ℝ) :
    partialDir j (fun y ↦ c • f y) t = c • partialDir j f t := by
  rw [partialDir_apply, partialDir_apply]
  exact deriv_fun_const_smul_field c (fun u ↦ f (Function.update t j u))

theorem partialDir_smul [DecidableEq ι] (j : ι) (c : ℝ) (f : (ι → ℝ) → E) (t : ι → ℝ) :
    partialDir j (c • f) t = c • partialDir j f t :=
  partialDir_const_smul j c f t

/-- Product rule for `partialDir` applied to a scalar-valued multiple `c • f`. -/
theorem partialDir_fun_smul [DecidableEq ι] {j : ι} {c : (ι → ℝ) → ℝ} {f : (ι → ℝ) → E}
    {t : ι → ℝ}
    (hc : DifferentiableAt ℝ (fun u : ℝ ↦ c (Function.update t j u)) (t j))
    (hf : DifferentiableAt ℝ (fun u : ℝ ↦ f (Function.update t j u)) (t j)) :
    partialDir j (fun y ↦ c y • f y) t =
      partialDir j c t • f t + c t • partialDir j f t := by
  rw [partialDir_apply, partialDir_apply, partialDir_apply,
    deriv_fun_smul hc hf, Function.update_eq_self, add_comm]

/-- Linearity of `partialDir` on sums of slice-differentiable functions. -/
theorem partialDir_add [DecidableEq ι] {j : ι} {f g : (ι → ℝ) → E} {t : ι → ℝ}
    (hf : DifferentiableAt ℝ (fun u : ℝ ↦ f (Function.update t j u)) (t j))
    (hg : DifferentiableAt ℝ (fun u : ℝ ↦ g (Function.update t j u)) (t j)) :
    partialDir j (fun y ↦ f y + g y) t = partialDir j f t + partialDir j g t := by
  rw [partialDir_apply, partialDir_apply, partialDir_apply]
  exact deriv_fun_add hf hg

/-- Linearity of `partialDir` on differences of slice-differentiable functions. -/
theorem partialDir_sub [DecidableEq ι] {j : ι} {f g : (ι → ℝ) → E} {t : ι → ℝ}
    (hf : DifferentiableAt ℝ (fun u : ℝ ↦ f (Function.update t j u)) (t j))
    (hg : DifferentiableAt ℝ (fun u : ℝ ↦ g (Function.update t j u)) (t j)) :
    partialDir j (fun y ↦ f y - g y) t = partialDir j f t - partialDir j g t := by
  rw [partialDir_apply, partialDir_apply, partialDir_apply]
  exact deriv_fun_sub hf hg

/-- Linearity of `partialDir` on finite sums of slice-differentiable functions. -/
theorem partialDir_sum [DecidableEq ι] {κ : Type*} (u : Finset κ) (j : ι) (F : κ → (ι → ℝ) → E)
    {t : ι → ℝ}
    (hF : ∀ k ∈ u, DifferentiableAt ℝ (fun r : ℝ ↦ F k (Function.update t j r)) (t j)) :
    partialDir j (fun y ↦ ∑ k ∈ u, F k y) t = ∑ k ∈ u, partialDir j (F k) t := by
  simp_rw [partialDir_apply]
  exact deriv_fun_sum hF

/-- Product rule for `partialDir` of `f * g` in a normed `ℝ`-algebra. -/
theorem partialDir_mul [DecidableEq ι] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {j : ι} {f g : (ι → ℝ) → A} {t : ι → ℝ}
    (hf : DifferentiableAt ℝ (fun u : ℝ ↦ f (Function.update t j u)) (t j))
    (hg : DifferentiableAt ℝ (fun u : ℝ ↦ g (Function.update t j u)) (t j)) :
    partialDir j (f * g) t = partialDir j f t * g t + f t * partialDir j g t := by
  rw [partialDir_apply, partialDir_apply, partialDir_apply]
  simp only [Pi.mul_apply]
  simpa only [Function.update_eq_self] using deriv_fun_mul hf hg

/-- Pointwise-function product rule for `partialDir` in a normed `ℝ`-algebra. -/
theorem partialDir_fun_mul [DecidableEq ι] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {j : ι} {f g : (ι → ℝ) → A} {t : ι → ℝ}
    (hf : DifferentiableAt ℝ (fun u : ℝ ↦ f (Function.update t j u)) (t j))
    (hg : DifferentiableAt ℝ (fun u : ℝ ↦ g (Function.update t j u)) (t j)) :
    partialDir j (fun y ↦ f y * g y) t = partialDir j f t * g t + f t * partialDir j g t :=
  partialDir_mul hf hg

private lemma differentiableAt_finset_prod {κ : Type*} {A : Type*} [NormedCommRing A]
    [NormedAlgebra ℝ A] {u : Finset κ} {F : κ → ℝ → A} {r : ℝ}
    (hF : ∀ k ∈ u, DifferentiableAt ℝ (F k) r) :
    DifferentiableAt ℝ (fun x ↦ ∏ k ∈ u, F k x) r := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a u ha ih =>
    rw [Finset.forall_mem_insert] at hF
    have hfun : (fun x ↦ ∏ k ∈ insert a u, F k x) = fun x ↦ F a x * ∏ k ∈ u, F k x :=
      funext fun _ ↦ Finset.prod_insert ha
    rw [hfun]
    exact hF.1.mul (ih hF.2)

/-- Finite-product rule for `partialDir` in a commutative normed `ℝ`-algebra. -/
theorem partialDir_prod [DecidableEq ι] {κ : Type*} [DecidableEq κ]
    {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (u : Finset κ) (j : ι) (F : κ → (ι → ℝ) → A) {t : ι → ℝ}
    (hF : ∀ k ∈ u, DifferentiableAt ℝ (fun r : ℝ ↦ F k (Function.update t j r)) (t j)) :
    partialDir j (fun y ↦ ∏ k ∈ u, F k y) t =
      ∑ k ∈ u, partialDir j (F k) t * ∏ c ∈ u.erase k, F c t := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.forall_mem_insert] at hF
    have hprod : DifferentiableAt ℝ (fun r : ℝ ↦ ∏ k ∈ u, F k (Function.update t j r)) (t j) :=
      differentiableAt_finset_prod hF.2
    have hfun : (fun y ↦ ∏ k ∈ insert a u, F k y) =
        fun y ↦ F a y * ∏ k ∈ u, F k y := funext fun y ↦ Finset.prod_insert ha
    rw [hfun, partialDir_fun_mul hF.1 hprod, ih hF.2, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : a ≠ k := fun h ↦ ha (h ▸ hk)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

/-- Chain rule for `partialDir` composed with a complex-differentiable outer map `φ : ℂ → ℂ`. -/
theorem partialDir_comp_holomorphic [DecidableEq ι] {g : (ι → ℝ) → ℂ} {φ : ℂ → ℂ} {j : ι}
    {t : ι → ℝ} (hφ : DifferentiableAt ℂ φ (g t))
    (hg : DifferentiableAt ℝ (fun u : ℝ ↦ g (Function.update t j u)) (t j)) :
    partialDir j (fun y ↦ φ (g y)) t = deriv φ (g t) * partialDir j g t := by
  rw [partialDir_apply, partialDir_apply]
  have hφ' : DifferentiableAt ℂ φ (g (Function.update t j (t j))) := by
    simpa only [Function.update_eq_self] using hφ
  have hcomp := deriv.scomp (t j) hφ' hg
  rw [show (fun u ↦ φ (g (Function.update t j u))) = φ ∘ fun u ↦ g (Function.update t j u)
      from rfl, hcomp, Function.update_eq_self, smul_eq_mul, mul_comm]

/-- A Fréchet derivative `L` of `f` at `t` induces the coordinate slice derivative
`L (Pi.single j 1)`. -/
theorem hasDerivAt_update_of_hasFDerivAt [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → E}
    {L : (ι → ℝ) →L[ℝ] E} {t : ι → ℝ} (hf : HasFDerivAt f L t) (j : ι) :
    HasDerivAt (fun u : ℝ ↦ f (Function.update t j u)) (L (Pi.single j 1)) (t j) := by
  have := Fintype.ofFinite ι
  have hf' : HasFDerivAt f L (Function.update t j (t j)) := by
    simpa only [Function.update_eq_self] using hf
  exact hf'.comp_hasDerivAt (t j) (hasDerivAt_update t j (t j))

/-- A Fréchet derivative `L` of `f` at `t` evaluates to `partialDir j f t` on `Pi.single j 1`. -/
theorem partialDir_eq_of_hasFDerivAt [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → E}
    {L : (ι → ℝ) →L[ℝ] E} {t : ι → ℝ} (hf : HasFDerivAt f L t) (j : ι) :
    partialDir j f t = L (Pi.single j 1) := by
  rw [partialDir_apply]
  exact (hasDerivAt_update_of_hasFDerivAt hf j).deriv

/-- Fréchet differentiability at `t` implies differentiability along every coordinate slice. -/
theorem differentiableAt_update_of_differentiableAt [Finite ι] [DecidableEq ι]
    {f : (ι → ℝ) → E} {t : ι → ℝ} (hf : DifferentiableAt ℝ f t) (j : ι) :
    DifferentiableAt ℝ (fun u : ℝ ↦ f (Function.update t j u)) (t j) :=
  (hasDerivAt_update_of_hasFDerivAt hf.hasFDerivAt j).differentiableAt

/-- For a Fréchet-differentiable map at `t`, `partialDir j f t = fderiv ℝ f t (Pi.single j 1)`. -/
theorem partialDir_eq_fderiv [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → E} {t : ι → ℝ}
    (hf : DifferentiableAt ℝ f t) (j : ι) :
    partialDir j f t = fderiv ℝ f t (Pi.single j 1) :=
  partialDir_eq_of_hasFDerivAt hf.hasFDerivAt j

section OpenContDiff

variable [Fintype ι]

/-- On an open set `T`, `ContDiffOn ℝ n f T` (`1 ≤ n`) implies Fréchet differentiability at
every `t ∈ T`. -/
theorem differentiableAt_of_contDiffOn {n : ℕ∞ω} {T : Set (ι → ℝ)} (hT : IsOpen T)
    {f : (ι → ℝ) → E} (hf : ContDiffOn ℝ n f T) (hn : 1 ≤ n) {t : ι → ℝ} (ht : t ∈ T) :
    DifferentiableAt ℝ f t :=
  (hf.contDiffAt (hT.mem_nhds ht)).differentiableAt (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))

/-- On an open set `T`, `ContDiffOn ℝ 1 f T` implies slice differentiability at every `t ∈ T`. -/
theorem differentiableAt_update_of_contDiffOn [DecidableEq ι] {T : Set (ι → ℝ)} (hT : IsOpen T)
    {f : (ι → ℝ) → E} (hf : ContDiffOn ℝ 1 f T) {t : ι → ℝ} (ht : t ∈ T) (j : ι) :
    DifferentiableAt ℝ (fun u : ℝ ↦ f (Function.update t j u)) (t j) :=
  differentiableAt_update_of_differentiableAt
    (differentiableAt_of_contDiffOn hT hf le_rfl ht) j

/-- On an open set `T`, a `C^n` (`1 ≤ n`) map `f` satisfies
`partialDir j f t = fderiv ℝ f t (Pi.single j 1)` at every `t ∈ T`. -/
theorem partialDir_eq_fderiv_of_contDiffOn [DecidableEq ι] {n : ℕ∞ω} {T : Set (ι → ℝ)}
    (hT : IsOpen T) {f : (ι → ℝ) → E} (hf : ContDiffOn ℝ n f T) (hn : 1 ≤ n) (j : ι)
    {t : ι → ℝ} (ht : t ∈ T) :
    partialDir j f t = fderiv ℝ f t (Pi.single j 1) :=
  partialDir_eq_fderiv (differentiableAt_of_contDiffOn hT hf hn ht) j

/-- If `f` is `C^(n + 1)` on an open set `T`, then `partialDir j f` is `C^n` on `T`. -/
theorem contDiffOn_partialDir [DecidableEq ι] {n : ℕ∞ω} {T : Set (ι → ℝ)} (hT : IsOpen T)
    {f : (ι → ℝ) → E} (hf : ContDiffOn ℝ (n + 1) f T) (j : ι) :
    ContDiffOn ℝ n (partialDir j f) T := by
  have h1 : (1 : ℕ∞ω) ≤ n + 1 := le_add_of_nonneg_left zero_le
  exact ((hf.fderiv_of_isOpen hT le_rfl).clm_apply contDiffOn_const).congr fun t ht ↦
    partialDir_eq_fderiv_of_contDiffOn hT hf h1 j ht

/-- Sum rule for `partialDir` on `C¹` functions on an open set. -/
theorem partialDir_add_of_contDiffOn [DecidableEq ι] {T : Set (ι → ℝ)} (hT : IsOpen T)
    {f g : (ι → ℝ) → E} (hf : ContDiffOn ℝ 1 f T) (hg : ContDiffOn ℝ 1 g T)
    (j : ι) {t : ι → ℝ} (ht : t ∈ T) :
    partialDir j (fun y ↦ f y + g y) t = partialDir j f t + partialDir j g t :=
  partialDir_add (differentiableAt_update_of_contDiffOn hT hf ht j)
    (differentiableAt_update_of_contDiffOn hT hg ht j)

/-- Difference rule for `partialDir` on `C¹` functions on an open set. -/
theorem partialDir_sub_of_contDiffOn [DecidableEq ι] {T : Set (ι → ℝ)} (hT : IsOpen T)
    {f g : (ι → ℝ) → E} (hf : ContDiffOn ℝ 1 f T) (hg : ContDiffOn ℝ 1 g T)
    (j : ι) {t : ι → ℝ} (ht : t ∈ T) :
    partialDir j (fun y ↦ f y - g y) t = partialDir j f t - partialDir j g t :=
  partialDir_sub (differentiableAt_update_of_contDiffOn hT hf ht j)
    (differentiableAt_update_of_contDiffOn hT hg ht j)

/-- Product rule for `partialDir` on `C¹` functions into a normed `ℝ`-algebra on an open set. -/
theorem partialDir_mul_of_contDiffOn [DecidableEq ι] {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] {T : Set (ι → ℝ)} (hT : IsOpen T) {f g : (ι → ℝ) → A}
    (hf : ContDiffOn ℝ 1 f T) (hg : ContDiffOn ℝ 1 g T) (j : ι) {t : ι → ℝ} (ht : t ∈ T) :
    partialDir j (f * g) t = partialDir j f t * g t + f t * partialDir j g t :=
  partialDir_mul (differentiableAt_update_of_contDiffOn hT hf ht j)
    (differentiableAt_update_of_contDiffOn hT hg ht j)

end OpenContDiff

end PartialDir

/-! ### 2. Permutation symmetry of `iteratedFDeriv` for finite-$C^m$ maps -/

section IteratedFDerivPerm

private lemma iteratedFDeriv_swap_zero_one
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ ((m + 2 : ℕ) : ℕ∞) f x) (v : Fin (m + 2) → E) :
    iteratedFDeriv ℝ (m + 2) f x (v ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (m + 2) f x v := by
  have hCD : ContDiffAt ℝ ((2 : ℕ) : ℕ∞) (iteratedFDeriv ℝ m f) x := by
    have hle : ((2 : ℕ) : ℕ∞ω) + (m : ℕ∞ω) ≤ ((m + 2 : ℕ) : ℕ∞ω) := by norm_cast; omega
    exact hf.iteratedFDeriv_right hle
  have hsym : IsSymmSndFDerivAt ℝ (iteratedFDeriv ℝ m f) x :=
    hCD.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact le_rfl)
  have h_eq : ∀ w : Fin (m + 2) → E,
      iteratedFDeriv ℝ (m + 2) f x w =
        fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m f)) x (w 0) (w 1) (Fin.tail (Fin.tail w)) := by
    intro w
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_eq_comp_left]
    let iso := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F).symm
    have hfd : fderiv ℝ (fun y ↦ iso (fderiv ℝ (iteratedFDeriv ℝ m f) y)) x =
        (iso : (E →L[ℝ] E [×m]→L[ℝ] F) →L[ℝ] (E [×(m + 1)]→L[ℝ] F)).comp
          (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m f)) x) := by
      simpa [Function.comp_def] using
        iso.toContinuousLinearEquiv.comp_fderiv (f := fderiv ℝ (iteratedFDeriv ℝ m f)) (x := x)
    change (fderiv ℝ (fun y ↦ iso (fderiv ℝ (iteratedFDeriv ℝ m f) y)) x (w 0)) (Fin.tail w) = _
    rw [hfd]
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearMap.comp_apply, continuousMultilinearCurryLeftEquiv_symm_apply, iso]
    rfl
  rw [h_eq (v ∘ Equiv.swap 0 1), h_eq v]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have htail : Fin.tail (Fin.tail (v ∘ Equiv.swap 0 1)) = Fin.tail (Fin.tail v) := by
    ext i
    simp only [Fin.tail, Function.comp_apply]
    have h0 : Fin.succ (Fin.succ i) ≠ 0 := Fin.succ_ne_zero _
    have h1 : Fin.succ (Fin.succ i) ≠ 1 := fun heq ↦
      Fin.succ_ne_zero i (Fin.succ_inj.mp heq)
    rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  rw [htail, hsym.eq (v 1) (v 0)]

/-- **Total permutation symmetry of `iteratedFDeriv`**: for a real $C^m$ function at `x`,
`iteratedFDeriv ℝ m f x` is invariant under arbitrary permutations of its `m` arguments. -/
theorem iteratedFDeriv_comp_perm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ (m : ℕ∞) f x) (v : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    iteratedFDeriv ℝ m f x (v ∘ σ) = iteratedFDeriv ℝ m f x v := by
  induction m generalizing f x with
  | zero =>
    congr 1
    exact Subsingleton.elim _ _
  | succ m ih =>
    rcases m with _ | m
    · congr 1
      ext i
      rw [Fin.eq_zero i]
      simp [Fin.eq_zero (σ 0)]
    · have hfix0 : ∀ (τ : Equiv.Perm (Fin (m + 2))) (hτ0 : τ 0 = 0) (w : Fin (m + 2) → E),
          iteratedFDeriv ℝ (m + 2) f x (w ∘ τ) = iteratedFDeriv ℝ (m + 2) f x w := by
        intro τ hτ0 w
        have hτ_symm0 : τ.symm 0 = 0 := τ.symm_apply_eq.mpr hτ0.symm
        let τ' : Equiv.Perm (Fin (m + 1)) :=
          { toFun := fun i ↦ Fin.pred (τ i.succ) (fun h ↦
              Fin.succ_ne_zero i (τ.injective (h.trans hτ0.symm)))
            invFun := fun i ↦ Fin.pred (τ.symm i.succ) (fun h ↦
              Fin.succ_ne_zero i (τ.symm.injective (h.trans hτ_symm0.symm)))
            left_inv := fun i ↦ by apply Fin.ext; simp [Equiv.symm_apply_apply]
            right_inv := fun i ↦ by apply Fin.ext; simp [Equiv.apply_symm_apply] }
        have htail_τ : ∀ u : Fin (m + 2) → E, Fin.tail (u ∘ τ) = (Fin.tail u) ∘ τ' := fun u ↦ by
          ext i
          simp [Fin.tail, τ']
        have hcd_m1 : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞) f x := hf.of_le (by norm_cast; omega)
        obtain ⟨U, hU_nhds, hU_cd⟩ := hcd_m1.contDiffOn (m := (m + 1 : ℕ)) le_rfl (by simp)
        obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.mp hU_nhds
        let domEquiv := ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E F τ'
        have hev_eq : (fun y ↦ domEquiv (iteratedFDeriv ℝ (m + 1) f y)) =ᶠ[𝓝 x]
            iteratedFDeriv ℝ (m + 1) f := by
          filter_upwards [hU₀_open.mem_nhds hxU₀] with y hy
          ext u
          have hfy : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞) f y :=
            (hU_cd y (hU₀_sub hy)).contDiffAt (mem_of_superset (hU₀_open.mem_nhds hy) hU₀_sub)
          exact ih hfy u τ'
        have hfd_eq : fderiv ℝ (domEquiv ∘ iteratedFDeriv ℝ (m + 1) f) x =
            fderiv ℝ (iteratedFDeriv ℝ (m + 1) f) x := hev_eq.fderiv_eq
        have hcle := domEquiv.toContinuousLinearEquiv.comp_fderiv
          (f := iteratedFDeriv ℝ (m + 1) f) (x := x)
        simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hcle
        rw [hcle] at hfd_eq
        have h0 :=
          congrArg (fun M : E →L[ℝ] (E [×(m + 1)]→L[ℝ] F) ↦ M (w 0) (Fin.tail w)) hfd_eq
        change (domEquiv.toContinuousLinearEquiv
          (fderiv ℝ (iteratedFDeriv ℝ (m + 1) f) x (w 0))) (Fin.tail w) =
            fderiv ℝ (iteratedFDeriv ℝ (m + 1) f) x (w 0) (Fin.tail w) at h0
        change (fderiv ℝ (iteratedFDeriv ℝ (m + 1) f) x (w 0)).domDomCongr τ' (Fin.tail w) =
          fderiv ℝ (iteratedFDeriv ℝ (m + 1) f) x (w 0) (Fin.tail w) at h0
        rw [ContinuousMultilinearMap.domDomCongr_apply] at h0
        rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, Function.comp_apply,
          hτ0, htail_τ]
        exact h0
      rcases eq_or_ne (σ 0) 0 with h0 | hne0
      · exact hfix0 σ h0 v
      · let j := σ 0
        let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 1 * Equiv.swap 1 j * σ
        have hτ0 : τ 0 = 0 := by
          dsimp only [τ]
          simp only [Equiv.Perm.mul_apply, j, Equiv.swap_apply_right]
        have hswap1j0 : (Equiv.swap (1 : Fin (m + 2)) j) 0 = 0 :=
          Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hne0.symm
        have hdecomp : σ = Equiv.swap 1 j * Equiv.swap 0 1 * τ := by
          ext i
          dsimp only [τ]
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_self]
        rw [hdecomp]
        change iteratedFDeriv ℝ (m + 2) f x (((v ∘ Equiv.swap 1 j) ∘ Equiv.swap 0 1) ∘ τ) = _
        rw [hfix0 τ hτ0 _, iteratedFDeriv_swap_zero_one hf _,
          hfix0 (Equiv.swap 1 j) hswap1j0 v]

end IteratedFDerivPerm

/-! ### 3. List-folded and subset-indexed mixed partial derivatives -/

section MixedPartial

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated partial derivative folded along a coordinate list `l : List ι`, applying `partialDir`
from right to left so the head coordinate is differentiated outermost. -/
def foldPartial [DecidableEq ι] (l : List ι) (f : (ι → ℝ) → E) (t : ι → ℝ) : E :=
  l.foldr partialDir f t

/-- Unapplied definitional equation for `ContDiff.foldPartial`. -/
theorem foldPartial_def [DecidableEq ι] (l : List ι) (f : (ι → ℝ) → E) :
    foldPartial l f = l.foldr partialDir f := by
  funext t
  rw [foldPartial.eq_def]

@[simp]
theorem foldPartial_nil [DecidableEq ι] (f : (ι → ℝ) → E) (t : ι → ℝ) :
    foldPartial ([] : List ι) f t = f t := by
  rw [foldPartial_def]
  rfl

theorem foldPartial_cons [DecidableEq ι] (j : ι) (l : List ι) (f : (ι → ℝ) → E) (t : ι → ℝ) :
    foldPartial (j :: l) f t = partialDir j (foldPartial l f) t := by
  rw [foldPartial_def, foldPartial_def]
  rfl

theorem foldPartial_const_smul [DecidableEq ι] (l : List ι) (c : ℝ) (f : (ι → ℝ) → E)
    (t : ι → ℝ) :
    foldPartial l (fun y ↦ c • f y) t = c • foldPartial l f t := by
  induction l generalizing t with
  | nil => simp
  | cons j l ih =>
    rw [foldPartial_cons, foldPartial_cons]
    have hfun : foldPartial l (fun y ↦ c • f y) = fun y ↦ c • foldPartial l f y := funext ih
    rw [hfun, partialDir_const_smul]

theorem foldPartial_neg [DecidableEq ι] (l : List ι) (f : (ι → ℝ) → E) (t : ι → ℝ) :
    foldPartial l (fun y ↦ -f y) t = -foldPartial l f t := by
  induction l generalizing t with
  | nil => simp
  | cons j l ih =>
    rw [foldPartial_cons, foldPartial_cons]
    have hfun : foldPartial l (fun y ↦ -f y) = fun y ↦ -foldPartial l f y := funext ih
    rw [hfun, partialDir_neg]

private lemma foldPartial_const_of_ne_nil [DecidableEq ι] :
    ∀ (l : List ι) (_ : l ≠ []) (c : E) (t : ι → ℝ), foldPartial l (fun _ ↦ c) t = 0
  | [], hne, _, _ => (hne rfl).elim
  | [j], _, c, t => by
    have h0 : foldPartial ([] : List ι) (fun _ ↦ c) = fun _ ↦ c :=
      funext (foldPartial_nil (fun _ ↦ c))
    rw [foldPartial_cons, h0, partialDir_const]
  | j :: k :: l, _, c, t => by
    have ih : foldPartial (k :: l) (fun _ ↦ c) = fun _ ↦ (0 : E) :=
      funext (foldPartial_const_of_ne_nil (k :: l) (by simp) c)
    rw [foldPartial_cons, ih, partialDir_const]

theorem foldPartial_congrOn [DecidableEq ι] {T : Set (ι → ℝ)} (hT : IsOpen T)
    (l : List ι) {f g : (ι → ℝ) → E} (hfg : Set.EqOn f g T) {t : ι → ℝ} (ht : t ∈ T) :
    foldPartial l f t = foldPartial l g t := by
  induction l generalizing t with
  | nil => simpa using hfg ht
  | cons j l ih =>
    rw [foldPartial_cons, foldPartial_cons]
    exact partialDir_congrOn j hT (fun _ hy ↦ ih hy) ht

/-- Smoothness preservation for `foldPartial l f` on an open set `T`. -/
theorem contDiffOn_foldPartial [Fintype ι] [DecidableEq ι] {T : Set (ι → ℝ)} (hT : IsOpen T)
    (l : List ι) {m : ℕ∞ω} {f : (ι → ℝ) → E} (hf : ContDiffOn ℝ (l.length + m) f T) :
    ContDiffOn ℝ m (foldPartial l f) T := by
  induction l generalizing m with
  | nil =>
    have h0 : foldPartial ([] : List ι) f = f := funext (foldPartial_nil f)
    rw [h0]
    simpa using hf
  | cons j l ih =>
    have hlen : ((j :: l).length : ℕ∞ω) + m = (l.length : ℕ∞ω) + (m + 1) := by
      simp [add_comm, add_left_comm]
    rw [hlen] at hf
    have hcons : foldPartial (j :: l) f = partialDir j (foldPartial l f) :=
      funext (foldPartial_cons j l f)
    rw [hcons]
    exact contDiffOn_partialDir hT (ih hf) j

/-- On an open set `T`, `foldPartial l f t` equals `iteratedFDeriv ℝ l.length f t` evaluated on
the standard coordinate vectors `Pi.single (l.get k) 1`. -/
theorem foldPartial_eq_iteratedFDeriv [Fintype ι] [DecidableEq ι]
    {T : Set (ι → ℝ)} (hT : IsOpen T) (l : List ι) {f : (ι → ℝ) → E}
    (hf : ContDiffOn ℝ l.length f T) {t : ι → ℝ} (ht : t ∈ T) :
    foldPartial l f t = iteratedFDeriv ℝ l.length f t (fun k ↦ Pi.single (l.get k) 1) := by
  induction l generalizing t with
  | nil => simp
  | cons j l ih =>
    have hf' : ContDiffOn ℝ l.length f T := hf.of_le (by exact_mod_cast Nat.le_succ l.length)
    let v : Fin l.length → (ι → ℝ) := fun k ↦ Pi.single (l.get k) 1
    have heq : Set.EqOn (foldPartial l f) (fun y ↦ iteratedFDeriv ℝ l.length f y v) T :=
      fun y hy ↦ ih hf' hy
    rw [foldPartial_cons, partialDir_congrOn j hT heq ht]
    have hAt : ContDiffAt ℝ ((l.length + 1 : ℕ) : ℕ∞ω) f t := hf.contDiffAt (hT.mem_nhds ht)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ l.length f) t :=
      hAt.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self l.length)
    let ev : ((ι → ℝ) [×l.length]→L[ℝ] E) →L[ℝ] E :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin l.length ↦ (ι → ℝ)) E v
    have hcomp : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ l.length f y v)
        (ev.comp (fderiv ℝ (iteratedFDeriv ℝ l.length f) t)) t :=
      ev.hasFDerivAt.comp t hdiff.hasFDerivAt
    rw [partialDir_eq_of_hasFDerivAt hcomp j]
    simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply, ev]
    dsimp only [List.length_cons]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

/-- Permutation invariance of `foldPartial l f t` on an open set `T` for $C^{|l|}$ functions. -/
theorem foldPartial_perm [Fintype ι] [DecidableEq ι] {T : Set (ι → ℝ)} (hT : IsOpen T)
    {l₁ l₂ : List ι} (hp : List.Perm l₁ l₂) {f : (ι → ℝ) → E}
    (hf : ContDiffOn ℝ l₁.length f T) {t : ι → ℝ} (ht : t ∈ T) :
    foldPartial l₁ f t = foldPartial l₂ f t := by
  induction hp generalizing t with
  | nil => rfl
  | @cons x l₁ l₂ h ih =>
    have hf' : ContDiffOn ℝ l₁.length f T := hf.of_le (by exact_mod_cast Nat.le_succ l₁.length)
    rw [foldPartial_cons, foldPartial_cons]
    exact partialDir_congrOn x hT (fun _ hy ↦ ih hf' hy) ht
  | @swap x y l =>
    have hf2 : ContDiffOn ℝ ((y :: x :: l).length : ℕ) f T := hf
    have hf1 : ContDiffOn ℝ ((x :: y :: l).length : ℕ) f T := by simpa using hf
    rw [foldPartial_eq_iteratedFDeriv hT (y :: x :: l) hf2 ht,
      foldPartial_eq_iteratedFDeriv hT (x :: y :: l) hf1 ht]
    have hAt : ContDiffAt ℝ ((l.length + 2 : ℕ) : ℕ∞) f t := hf2.contDiffAt (hT.mem_nhds ht)
    have hperm := iteratedFDeriv_comp_perm hAt
      (fun k : Fin (l.length + 2) ↦ Pi.single ((x :: y :: l).get k) (1 : ℝ)) (Equiv.swap 0 1)
    refine Eq.trans ?_ hperm
    change iteratedFDeriv ℝ (l.length + 2) f t _ = iteratedFDeriv ℝ (l.length + 2) f t _
    congr 1
    ext k r
    rcases k with ⟨k, hk⟩
    rcases k with _ | _ | k <;> rfl
  | @trans l₁ l₂ l₃ h₁ h₂ ih₁ ih₂ =>
    have hf₂ : ContDiffOn ℝ l₂.length f T := by rwa [← h₁.length_eq]
    exact (ih₁ hf ht).trans (ih₂ hf₂ ht)

/-- Subset-indexed mixed partial derivative `mixedPartial s f t`, obtained by applying
`partialDir` in the canonical sorted order `s.sort (· ≤ ·)`. -/
def mixedPartial [LinearOrder ι] (s : Finset ι) (f : (ι → ℝ) → E) (t : ι → ℝ) : E :=
  foldPartial (s.sort (· ≤ ·)) f t

/-- Unapplied definitional equation for `ContDiff.mixedPartial`. -/
theorem mixedPartial_def [LinearOrder ι] (s : Finset ι) (f : (ι → ℝ) → E) :
    mixedPartial s f = foldPartial (s.sort (· ≤ ·)) f := by
  funext t
  rw [mixedPartial]

/-- Applied definitional equation for `ContDiff.mixedPartial`. -/
theorem mixedPartial_apply [LinearOrder ι] (s : Finset ι) (f : (ι → ℝ) → E) (t : ι → ℝ) :
    mixedPartial s f t = (s.sort (· ≤ ·)).foldr partialDir f t := by
  rw [mixedPartial, foldPartial]

@[simp]
theorem mixedPartial_empty [LinearOrder ι] (f : (ι → ℝ) → E) (t : ι → ℝ) :
    mixedPartial (∅ : Finset ι) f t = f t := by
  simp [mixedPartial_apply]

@[simp]
theorem mixedPartial_singleton [LinearOrder ι] (j : ι) (f : (ι → ℝ) → E) (t : ι → ℝ) :
    mixedPartial ({j} : Finset ι) f t = partialDir j f t := by
  simp [mixedPartial_apply, partialDir_apply]

@[simp]
theorem mixedPartial_zero_fun [LinearOrder ι] (s : Finset ι) (t : ι → ℝ) :
    mixedPartial s (0 : (ι → ℝ) → E) t = 0 := by
  rcases Finset.eq_empty_or_nonempty s with rfl | ⟨j, hj⟩
  · simp
  · have hne : s.sort (· ≤ ·) ≠ [] := by
      intro h
      have hm : j ∈ s.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hj
      rw [h] at hm
      simp at hm
    rw [mixedPartial_def]
    exact foldPartial_const_of_ne_nil (s.sort (· ≤ ·)) hne (0 : E) t

@[simp]
theorem mixedPartial_fun_zero [LinearOrder ι] (s : Finset ι) (t : ι → ℝ) :
    mixedPartial s (fun _ : ι → ℝ ↦ (0 : E)) t = 0 :=
  mixedPartial_zero_fun s t

theorem mixedPartial_const [LinearOrder ι] (s : Finset ι) (hs : s.Nonempty) (c : E)
    (t : ι → ℝ) :
    mixedPartial s (fun _ ↦ c) t = 0 := by
  rcases hs with ⟨j, hj⟩
  have hne : s.sort (· ≤ ·) ≠ [] := by
    intro h
    have hm : j ∈ s.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hj
    rw [h] at hm
    simp at hm
  rw [mixedPartial_def]
  exact foldPartial_const_of_ne_nil (s.sort (· ≤ ·)) hne c t

@[simp]
theorem mixedPartial_const_smul [LinearOrder ι] (s : Finset ι) (c : ℝ) (f : (ι → ℝ) → E)
    (t : ι → ℝ) :
    mixedPartial s (fun y ↦ c • f y) t = c • mixedPartial s f t := by
  rw [mixedPartial_def, mixedPartial_def]
  exact foldPartial_const_smul (s.sort (· ≤ ·)) c f t

@[simp]
theorem mixedPartial_neg [LinearOrder ι] (s : Finset ι) (f : (ι → ℝ) → E) (t : ι → ℝ) :
    mixedPartial s (fun y ↦ -f y) t = -mixedPartial s f t := by
  rw [mixedPartial_def, mixedPartial_def]
  exact foldPartial_neg (s.sort (· ≤ ·)) f t

theorem mixedPartial_congrOn [LinearOrder ι] {T : Set (ι → ℝ)} (hT : IsOpen T)
    (s : Finset ι) {f g : (ι → ℝ) → E} (hfg : Set.EqOn f g T) {t : ι → ℝ} (ht : t ∈ T) :
    mixedPartial s f t = mixedPartial s g t := by
  rw [mixedPartial_def, mixedPartial_def]
  exact foldPartial_congrOn hT (s.sort (· ≤ ·)) hfg ht

/-- Smoothness preservation: if `f` is `C^(s.card + m)` on an open set `T`, then
`mixedPartial s f` is `C^m` on `T`. -/
theorem contDiffOn_mixedPartial [Fintype ι] [LinearOrder ι] {T : Set (ι → ℝ)} (hT : IsOpen T)
    (s : Finset ι) {m : ℕ∞ω} {f : (ι → ℝ) → E} (hf : ContDiffOn ℝ (s.card + m) f T) :
    ContDiffOn ℝ m (mixedPartial s f) T := by
  have hlen : (s.sort (· ≤ ·)).length = s.card := Finset.length_sort _
  rw [mixedPartial_def]
  exact contDiffOn_foldPartial hT (s.sort (· ≤ ·)) (by rwa [hlen])

private lemma iteratedFDeriv_congr_order {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E' → F') (t : E') {m n : ℕ} (h : m = n) (v : Fin m → E') :
    iteratedFDeriv ℝ m f t v = iteratedFDeriv ℝ n f t (v ∘ Fin.cast h.symm) := by
  cases h
  rfl

/-- On an open set `T`, `mixedPartial s f t` equals `iteratedFDeriv ℝ s.card f t` evaluated on
the standard basis vectors along `s.sort (· ≤ ·)`. -/
theorem mixedPartial_eq_iteratedFDeriv [Fintype ι] [LinearOrder ι]
    {T : Set (ι → ℝ)} (hT : IsOpen T) (s : Finset ι) {f : (ι → ℝ) → E}
    (hf : ContDiffOn ℝ s.card f T) {t : ι → ℝ} (ht : t ∈ T) :
    mixedPartial s f t =
      iteratedFDeriv ℝ s.card f t
        (fun k ↦ Pi.single ((s.sort (· ≤ ·)).get (k.cast (Finset.length_sort _).symm)) 1) := by
  have hlen : (s.sort (· ≤ ·)).length = s.card := Finset.length_sort _
  have heq := foldPartial_eq_iteratedFDeriv hT (s.sort (· ≤ ·)) (by rwa [hlen]) ht
  rw [mixedPartial_def, heq]
  exact iteratedFDeriv_congr_order f t hlen _

/-- **Schwarz–Clairaut coordinate extraction**: for any `j ∈ s`, `C^(s.card)` regularity on an
open set `T` ensures `mixedPartial s f t = partialDir j (mixedPartial (s.erase j) f) t`. -/
theorem mixedPartial_eq_partialDir_erase [Fintype ι] [LinearOrder ι]
    {T : Set (ι → ℝ)} (hT : IsOpen T) {s : Finset ι} {j : ι} (hj : j ∈ s)
    {f : (ι → ℝ) → E} (hf : ContDiffOn ℝ s.card f T) {t : ι → ℝ} (ht : t ∈ T) :
    mixedPartial s f t = partialDir j (mixedPartial (s.erase j) f) t := by
  have hnd1 : (s.sort (· ≤ ·)).Nodup := s.sort_nodup (· ≤ ·)
  have hnd2 : (j :: (s.erase j).sort (· ≤ ·)).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, (s.erase j).sort_nodup (· ≤ ·)⟩
    simp [Finset.mem_sort]
  have hperm : List.Perm (s.sort (· ≤ ·)) (j :: (s.erase j).sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    simp only [Finset.mem_sort, List.mem_cons, Finset.mem_erase]
    constructor
    · intro hx
      by_cases hxj : x = j
      · exact Or.inl hxj
      · exact Or.inr ⟨hxj, hx⟩
    · rintro (rfl | ⟨_, hx⟩)
      · exact hj
      · exact hx
  have hlen : (s.sort (· ≤ ·)).length = s.card := Finset.length_sort _
  rw [mixedPartial_def, foldPartial_perm hT hperm (by rwa [hlen]) ht, foldPartial_cons,
    ← mixedPartial_def]

/-- Insertion step for `mixedPartial`: if `a ∉ s`, `IsOpen T`, and
`ContDiffOn ℝ (s.card + 1) f T`, then
`mixedPartial (insert a s) f t = partialDir a (mixedPartial s f) t`. -/
theorem mixedPartial_insert [Fintype ι] [LinearOrder ι]
    {T : Set (ι → ℝ)} (hT : IsOpen T) {s : Finset ι} {a : ι} (ha : a ∉ s)
    {f : (ι → ℝ) → E} (hf : ContDiffOn ℝ (s.card + 1) f T) {t : ι → ℝ} (ht : t ∈ T) :
    mixedPartial (insert a s) f t = partialDir a (mixedPartial s f) t := by
  have hf' : ContDiffOn ℝ (insert a s).card f T := by
    rwa [Finset.card_insert_of_notMem ha]
  have h := mixedPartial_eq_partialDir_erase hT (Finset.mem_insert_self a s) hf' ht
  rwa [Finset.erase_insert ha] at h

/-- Linearity of `mixedPartial` on sums of `C^(s.card)` functions on an open set `T`. -/
theorem mixedPartial_add [Fintype ι] [LinearOrder ι] {T : Set (ι → ℝ)} (hT : IsOpen T)
    (s : Finset ι) {f g : (ι → ℝ) → E} (hf : ContDiffOn ℝ s.card f T)
    (hg : ContDiffOn ℝ s.card g T) {t : ι → ℝ} (ht : t ∈ T) :
    mixedPartial s (fun y ↦ f y + g y) t = mixedPartial s f t + mixedPartial s g t := by
  induction s using Finset.induction_on generalizing t with
  | empty => simp
  | @insert a s ha ih =>
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    rw [hcard] at hf hg
    have hfs : ContDiffOn ℝ s.card f T := hf.of_le (by exact_mod_cast Nat.le_succ s.card)
    have hgs : ContDiffOn ℝ s.card g T := hg.of_le (by exact_mod_cast Nat.le_succ s.card)
    have hfg : ContDiffOn ℝ (s.card + 1) (fun y ↦ f y + g y) T := hf.add hg
    rw [mixedPartial_insert hT ha hfg ht, mixedPartial_insert hT ha hf ht,
      mixedPartial_insert hT ha hg ht]
    have hcongr : partialDir a (mixedPartial s (fun y ↦ f y + g y)) t =
        partialDir a (fun y ↦ mixedPartial s f y + mixedPartial s g y) t :=
      partialDir_congrOn a hT (fun _ hy ↦ ih hfs hgs hy) ht
    rw [hcongr]
    have h1f : ContDiffOn ℝ 1 (mixedPartial s f) T :=
      contDiffOn_mixedPartial hT s (by simpa [add_comm] using hf)
    have h1g : ContDiffOn ℝ 1 (mixedPartial s g) T :=
      contDiffOn_mixedPartial hT s (by simpa [add_comm] using hg)
    exact partialDir_add_of_contDiffOn hT h1f h1g a ht

/-- Linearity of `mixedPartial` on differences of `C^(s.card)` functions on an open set `T`. -/
theorem mixedPartial_sub [Fintype ι] [LinearOrder ι] {T : Set (ι → ℝ)} (hT : IsOpen T)
    (s : Finset ι) {f g : (ι → ℝ) → E} (hf : ContDiffOn ℝ s.card f T)
    (hg : ContDiffOn ℝ s.card g T) {t : ι → ℝ} (ht : t ∈ T) :
    mixedPartial s (fun y ↦ f y - g y) t = mixedPartial s f t - mixedPartial s g t := by
  simpa only [sub_eq_add_neg, mixedPartial_neg] using mixedPartial_add hT s hf hg.neg ht

end MixedPartial

/-! ### 4. Multivariate mixed-partial Leibniz rule -/

section Leibniz

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- **Multivariate mixed-partial Leibniz rule**: for `C^(s.card)` maps `f, g : (ι → ℝ) → A` on an
open set `T` into a normed `ℝ`-algebra `A`,
`mixedPartial s (f * g) t = ∑ u ∈ s.powerset, mixedPartial u f t * mixedPartial (s \ u) g t`. -/
theorem mixedPartial_mul {T : Set (ι → ℝ)} (hT : IsOpen T) (s : Finset ι)
    {f g : (ι → ℝ) → A} (hf : ContDiffOn ℝ s.card f T) (hg : ContDiffOn ℝ s.card g T)
    {t : ι → ℝ} (ht : t ∈ T) :
    mixedPartial s (f * g) t =
      ∑ u ∈ s.powerset, mixedPartial u f t * mixedPartial (s \ u) g t := by
  induction s using Finset.induction_on generalizing t with
  | empty => simp
  | @insert a s ha ih =>
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    rw [hcard] at hf hg
    have hfs : ContDiffOn ℝ s.card f T := hf.of_le (by exact_mod_cast Nat.le_succ s.card)
    have hgs : ContDiffOn ℝ s.card g T := hg.of_le (by exact_mod_cast Nat.le_succ s.card)
    have hfg : ContDiffOn ℝ (s.card + 1) (f * g) T := hf.mul hg
    rw [mixedPartial_insert hT ha hfg ht]
    have hcongr : partialDir a (mixedPartial s (f * g)) t =
        partialDir a
          (fun y ↦ ∑ u ∈ s.powerset, mixedPartial u f y * mixedPartial (s \ u) g y) t :=
      partialDir_congrOn a hT (fun _ hy ↦ ih hfs hgs hy) ht
    rw [hcongr]
    have hreg : ∀ u ∈ s.powerset,
        ContDiffOn ℝ (u.card + 1) f T ∧ ContDiffOn ℝ ((s \ u).card + 1) g T := by
      intro u hu
      have hus : u ⊆ s := Finset.mem_powerset.mp hu
      have h1 : u.card + 1 ≤ s.card + 1 := Nat.add_le_add_right (Finset.card_le_card hus) 1
      have h2 : (s \ u).card + 1 ≤ s.card + 1 :=
        Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) 1
      exact ⟨hf.of_le (by exact_mod_cast h1), hg.of_le (by exact_mod_cast h2)⟩
    have h1u : ∀ u ∈ s.powerset, ContDiffOn ℝ 1 (mixedPartial u f) T := fun u hu ↦
      contDiffOn_mixedPartial hT u (hreg u hu).1
    have h1su : ∀ u ∈ s.powerset, ContDiffOn ℝ 1 (mixedPartial (s \ u) g) T := fun u hu ↦
      contDiffOn_mixedPartial hT (s \ u) (hreg u hu).2
    have hdiff : ∀ u ∈ s.powerset,
        DifferentiableAt ℝ (fun r : ℝ ↦
          mixedPartial u f (Function.update t a r) *
            mixedPartial (s \ u) g (Function.update t a r)) (t a) := fun u hu ↦
      (differentiableAt_update_of_contDiffOn hT (h1u u hu) ht a).mul
        (differentiableAt_update_of_contDiffOn hT (h1su u hu) ht a)
    rw [partialDir_sum s.powerset a _ hdiff]
    have hterm : ∀ u ∈ s.powerset,
        partialDir a (fun y ↦ mixedPartial u f y * mixedPartial (s \ u) g y) t =
          mixedPartial (insert a u) f t * mixedPartial ((insert a s) \ insert a u) g t +
            mixedPartial u f t * mixedPartial ((insert a s) \ u) g t := by
      intro u hu
      have hus : u ⊆ s := Finset.mem_powerset.mp hu
      have hau : a ∉ u := fun h ↦ ha (hus h)
      have hasu : a ∉ s \ u := fun h ↦ ha (Finset.sdiff_subset h)
      rw [partialDir_fun_mul (differentiableAt_update_of_contDiffOn hT (h1u u hu) ht a)
        (differentiableAt_update_of_contDiffOn hT (h1su u hu) ht a)]
      rw [← mixedPartial_insert hT hau (hreg u hu).1 ht,
        ← mixedPartial_insert hT hasu (hreg u hu).2 ht]
      have hsdiff1 : (insert a s) \ insert a u = s \ u := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxs, h⟩
          · exact False.elim (h (Or.inl rfl))
          · exact ⟨hxs, fun hxu ↦ h (Or.inr hxu)⟩
        · rintro ⟨hxs, hxu⟩
          refine ⟨Or.inr hxs, ?_⟩
          rintro (rfl | h)
          · exact ha hxs
          · exact hxu h
      have hsdiff2 : (insert a s) \ u = insert a (s \ u) := Finset.insert_sdiff_of_notMem s hau
      rw [hsdiff1, hsdiff2, add_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_powerset_insert ha,
      add_comm]

/-- Pointwise-function form of `ContDiff.mixedPartial_mul`. -/
theorem mixedPartial_fun_mul {T : Set (ι → ℝ)} (hT : IsOpen T) (s : Finset ι)
    {f g : (ι → ℝ) → A} (hf : ContDiffOn ℝ s.card f T) (hg : ContDiffOn ℝ s.card g T)
    {t : ι → ℝ} (ht : t ∈ T) :
    mixedPartial s (fun y ↦ f y * g y) t =
      ∑ u ∈ s.powerset, mixedPartial u f t * mixedPartial (s \ u) g t :=
  mixedPartial_mul hT s hf hg ht

end Leibniz

/-! ### 5. Partition combinatorics and multivariate mixed-partial Faà di Bruno -/

section FaaDiBruno

section PartitionEquiv

variable {ι : Type*} [DecidableEq ι]

private def extendSingleton {s : Finset ι} {a : ι} (ha : a ∉ s) (P : Finpartition s) :
    Finpartition (insert a s) :=
  P.extend (Finset.singleton_ne_empty a) (Finset.disjoint_singleton_right.mpr ha)
    (Finset.union_singleton a s)

private lemma extendSingleton_parts {s : Finset ι} {a : ι} (ha : a ∉ s) (P : Finpartition s) :
    (extendSingleton ha P).parts = insert {a} P.parts := rfl

private lemma card_extendSingleton {s : Finset ι} {a : ι} (ha : a ∉ s) (P : Finpartition s) :
    (extendSingleton ha P).parts.card = P.parts.card + 1 :=
  Finpartition.card_extend P {a} (insert a s)

private def insertIntoPart {s : Finset ι} {a : ι} (ha : a ∉ s) (P : Finpartition s)
    (b : Finset ι) (hb : b ∈ P.parts) : Finpartition (insert a s) where
  parts := insert (insert a b) (P.parts.erase b)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
      Finset.mem_coe, Set.mem_singleton_iff] at hx hy
    change Disjoint x y
    rcases hx with rfl | ⟨hxP, hxb⟩ <;> rcases hy with rfl | ⟨hyP, hyb⟩
    · exact (hxy rfl).elim
    · rw [Finset.disjoint_insert_left]
      exact ⟨fun h ↦ ha (P.le hyP h), P.disjoint hb hyP (Ne.symm hyb)⟩
    · rw [Finset.disjoint_insert_right]
      exact ⟨fun h ↦ ha (P.le hxP h), P.disjoint hxP hb hxb⟩
    · exact P.disjoint hxP hyP hxy
  sup_parts := by
    rw [Finset.sup_insert, id_eq]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sup, id_eq, Finset.mem_erase]
    constructor
    · rintro ((rfl | hxb) | ⟨c, ⟨_, hcP⟩, hxc⟩)
      · exact Or.inl rfl
      · exact Or.inr (P.le hb hxb)
      · exact Or.inr (P.le hcP hxc)
    · rintro (rfl | hxs)
      · exact Or.inl (Or.inl rfl)
      · have hxP : x ∈ P.parts.sup id := by
          rw [P.sup_parts]
          exact hxs
        obtain ⟨c, hcP, hxc⟩ := Finset.mem_sup.mp hxP
        by_cases hcb : c = b
        · exact Or.inl (Or.inr (hcb ▸ hxc))
        · exact Or.inr ⟨c, ⟨hcb, hcP⟩, hxc⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase]
    rintro (h | ⟨_, h⟩)
    · exact Finset.insert_ne_empty a b h.symm
    · exact P.bot_notMem h

private lemma insertIntoPart_parts {s : Finset ι} {a : ι} (ha : a ∉ s) (P : Finpartition s)
    (b : Finset ι) (hb : b ∈ P.parts) :
    (insertIntoPart ha P b hb).parts = insert (insert a b) (P.parts.erase b) := rfl

private lemma insert_notMem_erase {s : Finset ι} {a : ι} (ha : a ∉ s) (P : Finpartition s)
    (b : Finset ι) : insert a b ∉ P.parts.erase b := fun h ↦
  ha (P.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a b))

private lemma card_insertIntoPart {s : Finset ι} {a : ι} (ha : a ∉ s) (P : Finpartition s)
    (b : Finset ι) (hb : b ∈ P.parts) :
    (insertIntoPart ha P b hb).parts.card = P.parts.card := by
  rw [insertIntoPart_parts, Finset.card_insert_of_notMem (insert_notMem_erase ha P b),
    Finset.card_erase_add_one hb]

private def avoidSingleton {s : Finset ι} {a : ι} (ha : a ∉ s)
    (Q : Finpartition (insert a s)) : Finpartition s :=
  (Q.avoid {a}).copy (by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hxa⟩ ↦ hx.resolve_left hxa, fun hx ↦ ⟨Or.inr hx, fun h ↦ ha (h ▸ hx)⟩⟩)

private lemma mem_avoidSingleton {s : Finset ι} {a : ι} (ha : a ∉ s)
    (Q : Finpartition (insert a s)) {c : Finset ι} :
    c ∈ (avoidSingleton ha Q).parts ↔ ∃ d ∈ Q.parts, d ≠ {a} ∧ d \ {a} = c := by
  change c ∈ (Q.avoid {a}).parts ↔ _
  rw [Finpartition.mem_avoid]
  refine exists_congr fun d ↦ and_congr_right fun hd ↦ and_congr_left fun _ ↦ ?_
  change ¬d ⊆ {a} ↔ d ≠ {a}
  constructor
  · intro h heq
    exact h (heq ▸ Finset.Subset.rfl)
  · intro h hsub
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · exact Q.ne_empty hd rfl
    · exact h rfl

private lemma mem_avoidSingleton_of_part_ne {s : Finset ι} {a : ι} (ha : a ∉ s)
    (Q : Finpartition (insert a s)) (hne : Q.part a ≠ {a}) :
    Q.part a \ {a} ∈ (avoidSingleton ha Q).parts :=
  (mem_avoidSingleton ha Q).mpr ⟨Q.part a, Q.part_mem.mpr (Finset.mem_insert_self a s), hne, rfl⟩

private lemma sigma_none_eq {s : Finset ι} {P₁ P₂ : Finpartition s} (hP : P₁ = P₂) :
    (⟨P₁, none⟩ : Σ P : Finpartition s, Option P.parts) = ⟨P₂, none⟩ := by
  subst hP
  rfl

private lemma sigma_some_eq {s : Finset ι} {P₁ P₂ : Finpartition s} (hP : P₁ = P₂)
    {b₁ : P₁.parts} {b₂ : P₂.parts} (hb : b₁.1 = b₂.1) :
    (⟨P₁, some b₁⟩ : Σ P : Finpartition s, Option P.parts) = ⟨P₂, some b₂⟩ := by
  subst hP
  congr 2
  exact Subtype.ext hb

/-- Explicit bijection `(Σ P : Finpartition s, Option P.parts) ≃ Finpartition (insert a s)` for
`a ∉ s`: `none` creates the new singleton block `{a}`, while `some b` inserts `a` into `b`. -/
private def finpartitionInsertEquiv {s : Finset ι} {a : ι} (ha : a ∉ s) :
    (Σ P : Finpartition s, Option P.parts) ≃ Finpartition (insert a s) where
  toFun
    | ⟨P, none⟩ => extendSingleton ha P
    | ⟨P, some b⟩ => insertIntoPart ha P b.1 b.2
  invFun Q :=
    if h : Q.part a = {a} then
      ⟨avoidSingleton ha Q, none⟩
    else
      ⟨avoidSingleton ha Q, some ⟨Q.part a \ {a}, mem_avoidSingleton_of_part_ne ha Q h⟩⟩
  left_inv x := by
    rcases x with ⟨P, _ | ⟨b, hb⟩⟩
    · dsimp only
      have hQa : (extendSingleton ha P).part a = {a} := (extendSingleton ha P).part_eq_of_mem
        (by rw [extendSingleton_parts]; exact Finset.mem_insert_self _ _)
        (Finset.mem_singleton_self a)
      split_ifs
      refine sigma_none_eq ?_
      ext c
      rw [mem_avoidSingleton]
      simp only [extendSingleton_parts, Finset.mem_insert]
      constructor
      · rintro ⟨d, rfl | hd, hne, rfl⟩
        · exact (hne rfl).elim
        · have had : a ∉ d := fun h' ↦ ha (P.le hd h')
          simpa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem had] using hd
      · intro hc
        have hne : c ≠ {a} := fun heq ↦ ha (P.le hc (heq ▸ Finset.mem_singleton_self a))
        have hac : a ∉ c := fun h' ↦ ha (P.le hc h')
        exact ⟨c, Or.inr hc, hne, by
          simp [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hac]⟩
    · dsimp only
      set Q := insertIntoPart ha P b hb
      have hQa : Q.part a = insert a b := Q.part_eq_of_mem
        (by simp [Q, insertIntoPart_parts]) (Finset.mem_insert_self a b)
      have hab : a ∉ b := fun h' ↦ ha (P.le hb h')
      have hne : Q.part a ≠ {a} := by
        rw [hQa]
        intro heq
        obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hb
        have hy' : y ∈ ({a} : Finset ι) := heq ▸ Finset.mem_insert_of_mem hy
        rw [Finset.mem_singleton] at hy'
        exact hab (hy' ▸ hy)
      split_ifs with h
      · exact (hne h).elim
      · have hPeq : avoidSingleton ha Q = P := by
          ext c
          rw [mem_avoidSingleton]
          simp only [Q, insertIntoPart_parts, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨d, rfl | ⟨_, hdP⟩, _, rfl⟩
            · simpa [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hab] using hb
            · have had : a ∉ d := fun h' ↦ ha (P.le hdP h')
              simpa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem had] using hdP
          · intro hc
            have hne_c : c ≠ {a} := fun heq ↦ ha (P.le hc (heq ▸ Finset.mem_singleton_self a))
            have hac : a ∉ c := fun h' ↦ ha (P.le hc h')
            by_cases hcb : c = b
            · subst hcb
              have hne_ins : insert a c ≠ {a} := by
                rw [← hQa]
                exact hne
              exact ⟨insert a c, Or.inl rfl, hne_ins, by
                simp [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hab]⟩
            · exact ⟨c, Or.inr ⟨hcb, hc⟩, hne_c, by
                simp [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hac]⟩
        refine sigma_some_eq hPeq ?_
        dsimp only
        rw [hQa, Finset.sdiff_singleton_eq_erase, Finset.erase_insert hab]
  right_inv Q := by
    dsimp only
    split_ifs with hQa
    · ext c
      simp only [extendSingleton_parts, Finset.mem_insert, mem_avoidSingleton]
      have ha_mem : {a} ∈ Q.parts := hQa ▸ Q.part_mem.mpr (Finset.mem_insert_self a s)
      constructor
      · rintro (rfl | ⟨d, hdQ, hne, rfl⟩)
        · exact ha_mem
        · have had : a ∉ d := fun h ↦
            hne (Q.eq_of_mem_parts hdQ ha_mem h (Finset.mem_singleton_self a))
          simpa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem had] using hdQ
      · intro hcQ
        by_cases hca : c = {a}
        · exact Or.inl hca
        · have hac : a ∉ c := fun h ↦
            hca (Q.eq_of_mem_parts hcQ ha_mem h (Finset.mem_singleton_self a))
          exact Or.inr ⟨c, hcQ, hca, by
            simp [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hac]⟩
    · ext c
      simp only [insertIntoPart_parts, Finset.mem_insert, Finset.mem_erase, mem_avoidSingleton]
      have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
      have hpart_mem : Q.part a ∈ Q.parts := Q.part_mem.mpr ha_mem
      have ha_in_part : a ∈ Q.part a := Q.mem_part ha_mem
      have hinsa : insert a (Q.part a \ {a}) = Q.part a := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim (fun hxa ↦ hxa ▸ ha_in_part) fun ⟨hx, _⟩ ↦ hx,
          fun hx ↦ if hxa : x = a then Or.inl hxa else Or.inr ⟨hx, hxa⟩⟩
      rw [hinsa]
      constructor
      · rintro (rfl | ⟨hc_ne, d, hdQ, hd_a, rfl⟩)
        · exact hpart_mem
        · have hd_ne : d ≠ Q.part a := fun h ↦ hc_ne (h ▸ rfl)
          have had : a ∉ d := fun h ↦
            hd_ne (Q.eq_of_mem_parts hdQ hpart_mem h ha_in_part)
          simpa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem had] using hdQ
      · intro hcQ
        by_cases hcp : c = Q.part a
        · exact Or.inl hcp
        · have hac : a ∉ c := fun h ↦ hcp (Q.eq_of_mem_parts hcQ hpart_mem h ha_in_part)
          have hc_ne : c ≠ Q.part a \ {a} := by
            intro h
            have hsub : c ⊆ Q.part a := h ▸ Finset.sdiff_subset
            obtain ⟨y, hy⟩ := Q.nonempty_of_mem_parts hcQ
            exact hcp (Q.eq_of_mem_parts hcQ hpart_mem hy (hsub hy))
          have hca : c ≠ {a} := fun h ↦ hac (h ▸ Finset.mem_singleton_self a)
          exact Or.inr ⟨hc_ne, c, hcQ, hca, by
            simp [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hac]⟩

end PartitionEquiv

private lemma differentiableOn_iteratedDeriv_of_differentiableOn {U : Set ℂ} (hU : IsOpen U)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k h) U := by
  induction k with
  | zero => simpa using hh
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv hU

private lemma contDiffOn_comp_holomorphic {ι : Type*} [Fintype ι] {T : Set (ι → ℝ)}
    {g : (ι → ℝ) → ℂ} {n : ℕ∞ω} (hg : ContDiffOn ℝ n g T) {U : Set ℂ} (hU : IsOpen U)
    (hgU : ∀ t ∈ T, g t ∈ U) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) :
    ContDiffOn ℝ n (fun y ↦ h (g y)) T :=
  ((hh.contDiffOn (n := n) hU).restrict_scalars ℝ).comp hg hgU

/-- **Multivariate mixed-partial Faà di Bruno formula**: if `g : (ι → ℝ) → ℂ` is `C^(s.card)` on
an open set `T` taking values in an open set `U ⊆ ℂ` on which `h : ℂ → ℂ` is holomorphic, then
for every `s : Finset ι` and `t ∈ T`, `mixedPartial s (fun y ↦ h (g y)) t` equals
`∑ P : Finpartition s, iteratedDeriv P.parts.card h (g t) * ∏ b ∈ P.parts, mixedPartial b g t`. -/
theorem mixedPartial_comp {ι : Type*} [Fintype ι] [LinearOrder ι]
    {T : Set (ι → ℝ)} (hT : IsOpen T) (s : Finset ι) {g : (ι → ℝ) → ℂ}
    (hg : ContDiffOn ℝ s.card g T) {U : Set ℂ} (hU : IsOpen U) (hgU : ∀ t ∈ T, g t ∈ U)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) {t : ι → ℝ} (ht : t ∈ T) :
    mixedPartial s (fun y ↦ h (g y)) t =
      ∑ P : Finpartition s,
        iteratedDeriv P.parts.card h (g t) * ∏ b ∈ P.parts, mixedPartial b g t := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    rw [mixedPartial_empty]
    change h (g t) = ∑ P : Finpartition (⊥ : Finset ι), _
    rw [Fintype.sum_unique]
    let D : Finpartition (⊥ : Finset ι) := default
    have hparts : D.parts = ∅ :=
      Finset.eq_empty_of_forall_notMem fun b hb ↦
        D.ne_empty hb (Finset.subset_empty.mp (D.le hb))
    change h (g t) = iteratedDeriv D.parts.card h (g t) * ∏ b ∈ D.parts, mixedPartial b g t
    rw [hparts]
    simp
  | @insert a s ha ih =>
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    rw [hcard] at hg
    have hgs : ContDiffOn ℝ s.card g T := hg.of_le (by exact_mod_cast Nat.le_succ s.card)
    have hcomp_reg : ContDiffOn ℝ (s.card + 1) (fun y ↦ h (g y)) T :=
      contDiffOn_comp_holomorphic hg hU hgU hh
    rw [mixedPartial_insert hT ha hcomp_reg ht]
    have hcongr : partialDir a (mixedPartial s (fun y ↦ h (g y))) t =
        partialDir a (fun y ↦ ∑ P : Finpartition s,
          iteratedDeriv P.parts.card h (g y) * ∏ b ∈ P.parts, mixedPartial b g y) t :=
      partialDir_congrOn a hT (fun _ hy ↦ ih hgs hy) ht
    rw [hcongr]
    have hg1 : ContDiffOn ℝ 1 g T :=
      hg.of_le (by exact_mod_cast Nat.le_add_left 1 s.card)
    have h_outer : ∀ k : ℕ, ContDiffOn ℝ 1 (fun y ↦ iteratedDeriv k h (g y)) T := fun k ↦
      contDiffOn_comp_holomorphic hg1 hU hgU
        (differentiableOn_iteratedDeriv_of_differentiableOn hU hh k)
    have hb_reg : ∀ {P : Finpartition s} {b : Finset ι}, b ∈ P.parts →
        ContDiffOn ℝ (b.card + 1) g T := fun {P b} hb ↦
      hg.of_le (by exact_mod_cast Nat.add_le_add_right (Finset.card_le_card (P.le hb)) 1)
    have hb1 : ∀ {P : Finpartition s} {b : Finset ι}, b ∈ P.parts →
        ContDiffOn ℝ 1 (mixedPartial b g) T := fun hb ↦
      contDiffOn_mixedPartial hT _ (hb_reg hb)
    have hprod1 : ∀ P : Finpartition s,
        DifferentiableAt ℝ (fun r : ℝ ↦ ∏ b ∈ P.parts, mixedPartial b g (Function.update t a r))
          (t a) := fun P ↦
      differentiableAt_finset_prod fun b hb ↦
        differentiableAt_update_of_contDiffOn hT (hb1 hb) ht a
    have hdiff_sum : ∀ P ∈ (Finset.univ : Finset (Finpartition s)),
        DifferentiableAt ℝ (fun r : ℝ ↦
          iteratedDeriv P.parts.card h (g (Function.update t a r)) *
            ∏ b ∈ P.parts, mixedPartial b g (Function.update t a r)) (t a) := fun P _ ↦
      (differentiableAt_update_of_contDiffOn hT (h_outer P.parts.card) ht a).mul (hprod1 P)
    rw [partialDir_sum Finset.univ a _ hdiff_sum]
    have hP_deriv : ∀ P : Finpartition s,
        partialDir a (fun y ↦
          iteratedDeriv P.parts.card h (g y) * ∏ b ∈ P.parts, mixedPartial b g y) t =
        iteratedDeriv (P.parts.card + 1) h (g t) *
          (mixedPartial {a} g t * ∏ b ∈ P.parts, mixedPartial b g t) +
        ∑ b : P.parts, iteratedDeriv P.parts.card h (g t) *
          (mixedPartial (insert a b.1) g t * ∏ c ∈ P.parts.erase b.1, mixedPartial c g t) := by
      intro P
      have hda := differentiableAt_update_of_contDiffOn hT (h_outer P.parts.card) ht a
      rw [partialDir_fun_mul hda (hprod1 P)]
      have hhol : DifferentiableAt ℂ (iteratedDeriv P.parts.card h) (g t) :=
        (differentiableOn_iteratedDeriv_of_differentiableOn hU hh P.parts.card).differentiableAt
          (hU.mem_nhds (hgU t ht))
      rw [partialDir_comp_holomorphic hhol (differentiableAt_update_of_contDiffOn hT hg1 ht a),
        ← iteratedDeriv_succ, ← mixedPartial_singleton a g t]
      rw [partialDir_prod P.parts a (fun b y ↦ mixedPartial b g y)
        (fun b hb ↦ differentiableAt_update_of_contDiffOn hT (hb1 hb) ht a)]
      have hsum_attach :
          (∑ b ∈ P.parts,
            partialDir a (mixedPartial b g) t * ∏ c ∈ P.parts.erase b, mixedPartial c g t) =
          ∑ b : P.parts,
            mixedPartial (insert a b.1) g t * ∏ c ∈ P.parts.erase b.1, mixedPartial c g t := by
        rw [← Finset.sum_coe_sort P.parts
          (fun b ↦ partialDir a (mixedPartial b g) t * ∏ c ∈ P.parts.erase b, mixedPartial c g t)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hab : a ∉ b.1 := fun h ↦ ha (P.le b.2 h)
        rw [mixedPartial_insert hT hab (hb_reg b.2) ht]
      rw [hsum_attach, Finset.mul_sum]
      ring_nf
    simp_rw [hP_deriv]
    rw [← Fintype.sum_equiv (finpartitionInsertEquiv ha) _ _ (fun _ ↦ rfl), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Fintype.sum_option]
    dsimp only [finpartitionInsertEquiv, Equiv.coe_fn_mk]
    congr 1
    · have ha_notMem : {a} ∉ P.parts := fun h ↦ ha (P.le h (Finset.mem_singleton_self a))
      rw [card_extendSingleton ha P, extendSingleton_parts, Finset.prod_insert ha_notMem]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [card_insertIntoPart ha P b.1 b.2, insertIntoPart_parts,
        Finset.prod_insert (insert_notMem_erase ha P b.1)]

/-- Full-coordinate specialization of `ContDiff.mixedPartial_comp` for `s = Finset.univ` on
`Fin d → ℝ`. -/
theorem mixedPartial_univ_comp {d : ℕ} {T : Set (Fin d → ℝ)} (hT : IsOpen T)
    {g : (Fin d → ℝ) → ℂ} (hg : ContDiffOn ℝ d g T) {U : Set ℂ} (hU : IsOpen U)
    (hgU : ∀ t ∈ T, g t ∈ U) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U)
    {t : Fin d → ℝ} (ht : t ∈ T) :
    mixedPartial Finset.univ (fun y ↦ h (g y)) t =
      ∑ P : Finpartition (Finset.univ : Finset (Fin d)),
        iteratedDeriv P.parts.card h (g t) * ∏ b ∈ P.parts, mixedPartial b g t := by
  have hcard : (Finset.univ : Finset (Fin d)).card = d := Finset.card_fin d
  exact mixedPartial_comp hT Finset.univ (by rwa [hcard]) hU hgU hh ht

/-- Holomorphic power specialization of `ContDiff.mixedPartial_comp` for `h z = z ^ k`. -/
theorem mixedPartial_pow {ι : Type*} [Fintype ι] [LinearOrder ι]
    {T : Set (ι → ℝ)} (hT : IsOpen T) (s : Finset ι) (k : ℕ) {g : (ι → ℝ) → ℂ}
    (hg : ContDiffOn ℝ s.card g T) {t : ι → ℝ} (ht : t ∈ T) :
    mixedPartial s (fun y ↦ g y ^ k) t =
      ∑ P : Finpartition s,
        (if P.parts.card ≤ k then
            (∏ l ∈ Finset.range P.parts.card, ((k : ℂ) - l)) * g t ^ (k - P.parts.card)
          else 0) * ∏ b ∈ P.parts, mixedPartial b g t := by
  have hh : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ k) Set.univ :=
    (differentiable_id.pow k).differentiableOn
  rw [mixedPartial_comp hT s hg isOpen_univ (fun _ _ ↦ Set.mem_univ _) hh ht]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  congr 1
  rw [iteratedDeriv_pow]
  split_ifs with hle
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    exact Nat.cast_sub ((Finset.mem_range.mp hl).le.trans hle)
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hle)]
    simp

/-- Full-coordinate power specialization of `ContDiff.mixedPartial_comp` on `Fin d → ℝ`. -/
theorem mixedPartial_univ_pow {d k : ℕ} {T : Set (Fin d → ℝ)} (hT : IsOpen T)
    {g : (Fin d → ℝ) → ℂ} (hg : ContDiffOn ℝ d g T) {t : Fin d → ℝ} (ht : t ∈ T) :
    mixedPartial (Finset.univ : Finset (Fin d)) (fun y ↦ g y ^ k) t =
      ∑ P : Finpartition (Finset.univ : Finset (Fin d)),
        (if P.parts.card ≤ k then
            (∏ l ∈ Finset.range P.parts.card, ((k : ℂ) - l)) * g t ^ (k - P.parts.card)
          else 0) * ∏ b ∈ P.parts, mixedPartial b g t := by
  have hcard : (Finset.univ : Finset (Fin d)).card = d := Finset.card_fin d
  exact mixedPartial_pow hT Finset.univ k (by rwa [hcard]) ht

end FaaDiBruno

/-! ### 6. Non-vacuity evaluations and concrete witnesses -/

section Witnesses

private lemma hasDerivAt_cexp_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (j : ι) (t : ι → ℝ) (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * ∑ i, (Function.update t j r i : ℂ) * c i))
      ((Complex.I * c j) *
        Complex.exp (Complex.I * ∑ i, (Function.update t j u i : ℂ) * c i)) u := by
  have hsum : (fun r : ℝ ↦ Complex.I * ∑ i, (Function.update t j r i : ℂ) * c i) =
      fun r : ℝ ↦ Complex.I * ((r : ℂ) * c j + ∑ i ∈ Finset.univ.erase j, (t i : ℂ) * c i) := by
    ext r
    congr 1
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (Function.update t j r i : ℂ) * c i)
      (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * ∑ i, (Function.update t j r i : ℂ) * c i)
      (Complex.I * c j) u := by
    rw [hsum]
    have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * c j + ∑ i ∈ Finset.univ.erase j, (t i : ℂ) * c i)
        (1 * c j) u := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (c j)).add_const
        (∑ i ∈ Finset.univ.erase j, (t i : ℂ) * c i))
    simpa [one_mul] using h1.const_mul Complex.I
  have hexp :=
    (Complex.hasDerivAt_exp (Complex.I * ∑ i, (Function.update t j u i : ℂ) * c i)).scomp u hlin
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using hexp

/-- First-order coordinate partial derivative of a complex plane wave `exp (I * ∑ y_i c_i)`. -/
theorem partialDir_cexp_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (j : ι) (t : ι → ℝ) :
    partialDir j (fun y ↦ Complex.exp (Complex.I * ∑ i, (y i : ℂ) * c i)) t =
      (Complex.I * c j) * Complex.exp (Complex.I * ∑ i, (t i : ℂ) * c i) := by
  rw [partialDir_apply]
  have h := (hasDerivAt_cexp_linear c j t (t j)).deriv
  simpa only [Function.update_eq_self] using h

/-- **Plane-wave exponential witness**: for any finite linearly ordered set `ι`, frequencies
`c : ι → ℂ`, and subset `s : Finset ι`, `mixedPartial s (fun y ↦ exp (I * ∑ y_i c_i)) t` equals
`(∏ j ∈ s, I * c j) * exp (I * ∑ t_i c_i)`. -/
theorem mixedPartial_cexp_linear {ι : Type*} [Fintype ι] [LinearOrder ι]
    (c : ι → ℂ) (s : Finset ι) (t : ι → ℝ) :
    mixedPartial s (fun y ↦ Complex.exp (Complex.I * ∑ i, (y i : ℂ) * c i)) t =
      (∏ j ∈ s, Complex.I * c j) * Complex.exp (Complex.I * ∑ i, (t i : ℂ) * c i) := by
  let ψ : (ι → ℝ) → ℂ := fun y ↦ Complex.exp (Complex.I * ∑ i, (y i : ℂ) * c i)
  have hψ : ContDiff ℝ ∞ ψ := by
    have hinner : ContDiff ℝ ∞ (fun y : ι → ℝ ↦ Complex.I * ∑ i, (y i : ℂ) * c i) := by
      refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
      exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) i)).mul contDiff_const
    exact ((Complex.contDiff_exp (n := ∞) (𝕜 := ℂ)).restrict_scalars ℝ).comp hinner
  induction s using Finset.induction_on generalizing t with
  | empty => simp
  | @insert a s ha ih =>
    have hreg : ContDiffOn ℝ (s.card + 1) ψ Set.univ :=
      (hψ.of_le (by norm_cast; exact le_top)).contDiffOn
    rw [mixedPartial_insert isOpen_univ ha hreg (Set.mem_univ t)]
    have hcongr : partialDir a (mixedPartial s ψ) t =
        partialDir a (fun y ↦ (∏ j ∈ s, Complex.I * c j) * ψ y) t :=
      partialDir_congrOn a isOpen_univ (fun y _ ↦ ih y) (Set.mem_univ t)
    have hc : DifferentiableAt ℝ (fun _ : ℝ ↦ (∏ j ∈ s, Complex.I * c j)) (t a) :=
      differentiableAt_const _
    have hψa : DifferentiableAt ℝ (fun r : ℝ ↦ ψ (Function.update t a r)) (t a) :=
      (hasDerivAt_cexp_linear c a t (t a)).differentiableAt
    rw [hcongr, partialDir_fun_mul hc hψa, partialDir_const, zero_mul, zero_add]
    rw [partialDir_cexp_linear c a t, Finset.prod_insert ha]
    ring

/-- **Degree-2 composition identity on $\mathbb{R}^2$**: for `C²` maps `g : (Fin 2 → ℝ) → ℂ` on
an open set `T`, `mixedPartial {0, 1} (fun y ↦ g y ^ 2) t` expands as the exact sum over the two
partitions `{{0}, {1}}` and `{{0, 1}}`. -/
theorem mixedPartial_sq_pair {T : Set (Fin 2 → ℝ)} (hT : IsOpen T) {g : (Fin 2 → ℝ) → ℂ}
    (hg : ContDiffOn ℝ 2 g T) {t : Fin 2 → ℝ} (ht : t ∈ T) :
    mixedPartial ({0, 1} : Finset (Fin 2)) (fun y ↦ g y ^ 2) t =
      2 * (partialDir 0 g t * partialDir 1 g t) +
        2 * g t * mixedPartial ({0, 1} : Finset (Fin 2)) g t := by
  have hcard : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [mixedPartial_pow hT {0, 1} 2 (by rwa [hcard]) ht]
  have ha : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  rw [show ({0, 1} : Finset (Fin 2)) = insert 0 ({1} : Finset (Fin 2)) from rfl]
  rw [← Fintype.sum_equiv (finpartitionInsertEquiv ha) _ _ (fun _ ↦ rfl), Fintype.sum_sigma]
  let P1 : Finpartition ({1} : Finset (Fin 2)) :=
    Finpartition.indiscrete (Finset.singleton_ne_empty 1)
  have hP1_eq : ∀ P : Finpartition ({1} : Finset (Fin 2)), P = P1 := fun P ↦ by
    ext b
    constructor
    · intro hb
      rcases Finset.subset_singleton_iff.mp (P.le hb) with rfl | rfl
      · exact (P.ne_empty hb rfl).elim
      · simp [P1]
    · intro hb
      have hb1 : b = {1} := by simpa [P1] using hb
      subst hb1
      obtain ⟨c, hc⟩ := P.parts_nonempty (Finset.singleton_ne_empty 1)
      rcases Finset.subset_singleton_iff.mp (P.le hc) with rfl | rfl
      · exact (P.ne_empty hc rfl).elim
      · exact hc
  rw [Finset.sum_eq_single P1
    (fun P _ hne ↦ (hne (hP1_eq P)).elim) (fun h ↦ (h (mem_univ P1)).elim), Fintype.sum_option]
  have h1mem : ({1} : Finset (Fin 2)) ∈ P1.parts := by simp [P1]
  have hparts_uniq : ∀ b : P1.parts, b = ⟨{1}, h1mem⟩ := fun ⟨x, hx⟩ ↦ by
    simp only [P1, Finpartition.indiscrete_parts, Finset.mem_singleton] at hx
    exact Subtype.ext hx
  rw [Finset.sum_eq_single ⟨{1}, h1mem⟩ (fun b _ hne ↦ (hne (hparts_uniq b)).elim)
    (fun h ↦ (h (mem_univ _)).elim)]
  dsimp only [finpartitionInsertEquiv, Equiv.coe_fn_mk]
  have hparts_ext : (extendSingleton ha P1).parts = {{0}, {1}} := by
    rw [extendSingleton_parts]
    simp [P1]
  have hparts_ins : (insertIntoPart ha P1 {1} h1mem).parts = {{0, 1}} := by
    rw [insertIntoPart_parts]
    simp [P1]
  have hdisj : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have hnotmem : ({0} : Finset (Fin 2)) ∉ ({{1}} : Finset (Finset (Fin 2))) :=
    Finset.notMem_singleton.mpr hdisj
  simp only [hparts_ext, hparts_ins, Finset.card_pair hdisj, Finset.card_singleton,
    Finset.prod_insert hnotmem, Finset.prod_singleton, Nat.reduceLeDiff, ↓reduceIte,
    Nat.cast_ofNat, Nat.sub_self, pow_zero, mul_one, Nat.add_one_sub_one, pow_one,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, sub_zero, Nat.cast_one]
  norm_num

/-- **Concrete nonzero degree-2 composition witness**: for `g y = y 0 * y 1 + y 0 + y 1` at
`t = (1, 1)`, `mixedPartial {0, 1} (fun y ↦ g y ^ 2) t = 14 ≠ 0`, with both partition terms
`2 * (2 * 2) = 8` and `2 * 3 * 1 = 6` nonzero. -/
theorem mixedPartial_sq_bilinear_witness :
    let g : (Fin 2 → ℝ) → ℂ := fun y ↦ (y 0 : ℂ) * (y 1 : ℂ) + (y 0 : ℂ) + (y 1 : ℂ)
    let t : Fin 2 → ℝ := fun _ ↦ 1
    mixedPartial ({0, 1} : Finset (Fin 2)) (fun y ↦ g y ^ 2) t = 14 ∧
      mixedPartial ({0, 1} : Finset (Fin 2)) (fun y ↦ g y ^ 2) t ≠ 0 := by
  intro g t
  have hg : ContDiff ℝ 2 g := by
    have h0 : ContDiff ℝ 2 (fun y : Fin 2 → ℝ ↦ (y 0 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) 0)
    have h1 : ContDiff ℝ 2 (fun y : Fin 2 → ℝ ↦ (y 1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) 1)
    exact ((h0.mul h1).add h0).add h1
  have hd0 : partialDir 0 g t = 2 := by
    rw [partialDir_apply]
    have hslice : (fun u : ℝ ↦ g (Function.update t 0 u)) = fun u : ℝ ↦ 2 * (u : ℂ) + 1 := by
      ext u; simp [g, t]; ring
    rw [hslice]
    exact (by simpa using ((Complex.ofRealCLM.hasDerivAt (x := t 0)).const_mul
      (2 : ℂ)).add_const (1 : ℂ) : HasDerivAt (fun u : ℝ ↦ 2 * (u : ℂ) + 1) 2 (t 0)).deriv
  have hd1 : partialDir 1 g t = 2 := by
    rw [partialDir_apply]
    have hslice : (fun u : ℝ ↦ g (Function.update t 1 u)) = fun u : ℝ ↦ 2 * (u : ℂ) + 1 := by
      ext u; simp [g, t]; ring
    rw [hslice]
    exact (by simpa using ((Complex.ofRealCLM.hasDerivAt (x := t 1)).const_mul
      (2 : ℂ)).add_const (1 : ℂ) : HasDerivAt (fun u : ℝ ↦ 2 * (u : ℂ) + 1) 2 (t 1)).deriv
  have hd01 : mixedPartial ({0, 1} : Finset (Fin 2)) g t = 1 := by
    have ha : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    have hreg2 : ContDiffOn ℝ (({1} : Finset (Fin 2)).card + 1) g Set.univ := hg.contDiffOn
    rw [show ({0, 1} : Finset (Fin 2)) = insert 0 ({1} : Finset (Fin 2)) from rfl,
      mixedPartial_insert isOpen_univ ha hreg2 (Set.mem_univ t)]
    have hp1 : mixedPartial ({1} : Finset (Fin 2)) g = fun y : Fin 2 → ℝ ↦ (y 0 : ℂ) + 1 := by
      ext y
      rw [mixedPartial_singleton, partialDir_apply]
      have hslice : (fun u : ℝ ↦ g (Function.update y 1 u)) =
          fun u : ℝ ↦ ((y 0 : ℂ) + 1) * (u : ℂ) + (y 0 : ℂ) := by
        ext u; simp [g]; ring
      rw [hslice]
      exact (by simpa using ((Complex.ofRealCLM.hasDerivAt (x := y 1)).const_mul
        ((y 0 : ℂ) + 1)).add_const (y 0 : ℂ) :
        HasDerivAt (fun u : ℝ ↦ ((y 0 : ℂ) + 1) * (u : ℂ) + (y 0 : ℂ))
          ((y 0 : ℂ) + 1) (y 1)).deriv
    rw [hp1, partialDir_apply]
    exact (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t 0)).add_const (1 : ℂ) :
      HasDerivAt (fun u : ℝ ↦ (u : ℂ) + 1) 1 (t 0)).deriv
  have hgt : g t = 3 := by
    simp [g, t]
    norm_num
  have hval : mixedPartial ({0, 1} : Finset (Fin 2)) (fun y ↦ g y ^ 2) t = 14 := by
    rw [mixedPartial_sq_pair isOpen_univ hg.contDiffOn (Set.mem_univ t), hd0, hd1, hd01, hgt]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end Witnesses

end ContDiff
