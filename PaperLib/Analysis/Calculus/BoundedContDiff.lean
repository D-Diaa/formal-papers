/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.CubicTaylor
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Domain-Restricted $C^q_b(D)$ Spaces, Coordinate Partial Norms, and Symmetry

Coordinate partial derivatives, multi-index symmetry on domains accumulated by interior points,
domain-restricted bounded $C^q_b(D)$ function spaces, equivalence between Fréchet operator norms
and Euclidean coordinate partial norms, multiplicative stability, open $C^q_b(D)$ balls
$\mathfrak{B}^q(f, d, D)$, and concrete examples and non-examples.

## Main declarations

* `ContDiff.iteratedPartialWithin`, `ContDiff.iteratedPartial`, `ContDiff.multiIndexTuple`,
  `ContDiff.multiIndexPartialWithin`, `ContDiff.iteratedFDeriv_perm_eq`,
  `ContDiff.iteratedFDerivWithin_perm_eq`, `ContDiff.iteratedPartialWithin_eq_of_card_filter_eq`,
  `ContDiff.iteratedPartialWithin_eq_multiIndexPartialWithin`.
* `ContDiff.IsContDiffBoundedValOn`, `ContDiff.contDiffBoundedNormOn`,
  `ContDiff.isContDiffBoundedValOn_univ_iff`, `ContDiff.contDiffBoundedNormOn_univ_eq`,
  `ContDiff.IsContDiffBoundedValOn.mul`, `ContDiff.contDiffBoundedNormOn_mul_le`.
* `ContDiff.IsContDiffBoundedOn`, `ContDiff.contDiffCoordNormOn`,
  `ContDiff.isContDiffBoundedValOn_iff_isContDiffBoundedOn`,
  `ContDiff.contDiffCoordNormOn_le_contDiffBoundedNormOn`,
  `ContDiff.contDiffBoundedNormOn_le_mul_contDiffCoordNormOn`,
  `ContDiff.IsContDiffBoundedOn.mul`, `ContDiff.contDiffCoordNormOn_mul_le`.
* `ContDiff.contDiffBoundedOnBall`, `ContDiff.mem_contDiffBoundedOnBall_iff`.
* `ContDiff.isContDiffBoundedOn_univ_sin_coord`,
  `ContDiff.isContDiffBoundedOn_closedBall_norm_sq`,
  `ContDiff.not_isContDiffBoundedOn_univ_norm_sq`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff Pointwise

namespace ContDiff

private lemma fold_max_mul_nonneg {α : Type*} (s : Finset α) {c : ℝ} (hc : 0 ≤ c) (g : α → ℝ) :
    s.fold max 0 (fun j ↦ c * g j) = c * s.fold max 0 g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih, mul_max_of_nonneg _ _ hc]

private lemma sSup_image_smul_nonneg {X : Type*} (D : Set X) {c : ℝ} (hc : 0 ≤ c)
    (g h : X → ℝ) (hgh : ∀ x ∈ D, h x = c * g x) :
    sSup (h '' D) = c * sSup (g '' D) := by
  have hr : h '' D = c • (g '' D) := by
    ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨g x, ⟨x, hx, rfl⟩, (hgh x hx).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, hgh x hx⟩
  rw [hr, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-! ### 1. Coordinate partial derivatives, multi-indices, and domain symmetry -/

section IteratedPartial

private lemma length_flatMap_replicate {n : ℕ} (α : Fin n → ℕ) :
    ((List.finRange n).flatMap fun i ↦ List.replicate (α i) i).length = ∑ i : Fin n, α i := by
  rw [List.length_flatMap]
  have hmap : List.map (fun i : Fin n ↦ (List.replicate (α i) i).length) (List.finRange n) =
      List.ofFn α := List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [hmap, List.sum_ofFn]

private lemma count_replicate_fin {n : ℕ} (a b : Fin n) (k : ℕ) :
    (List.replicate k a).count b = if a = b then k else 0 := by
  by_cases h : a = b
  · subst h; simp
  · simp [List.count_replicate, h]

private lemma count_flatMap_replicate {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    ((List.finRange n).flatMap fun j ↦ List.replicate (α j) j).count i = α i := by
  rw [List.count_flatMap, Function.comp_def]
  have hmap : List.map (fun j : Fin n ↦ (List.replicate (α j) j).count i) (List.finRange n) =
      List.ofFn (fun j : Fin n ↦ if j = i then α j else 0) :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp [count_replicate_fin]
  rw [hmap, List.sum_ofFn]; simp

/-- Coordinate partial derivative of order `k` of `f : EuclideanSpace ℝ (Fin n) → ℝ` within
domain `D` at `x` along the coordinate direction tuple `idx : Fin k → Fin n`. -/
def iteratedPartialWithin {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (idx : Fin k → Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  iteratedFDerivWithin ℝ k f D x (fun j ↦ EuclideanSpace.single (idx j) 1)

theorem iteratedPartialWithin_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (idx : Fin k → Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    iteratedPartialWithin D k idx f =
      fun x ↦ iteratedFDerivWithin ℝ k f D x (fun j ↦ EuclideanSpace.single (idx j) 1) := by
  funext x; rw [iteratedPartialWithin]

@[simp]
theorem iteratedPartialWithin_apply {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (idx : Fin k → Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    iteratedPartialWithin D k idx f x =
      iteratedFDerivWithin ℝ k f D x (fun j ↦ EuclideanSpace.single (idx j) 1) := by
  rw [iteratedPartialWithin]

/-- Unconstrained coordinate partial derivative of order `k` of `f : EuclideanSpace ℝ (Fin n) → ℝ`
at `x` along `idx : Fin k → Fin n`. -/
def iteratedPartial {n : ℕ} (k : ℕ) (idx : Fin k → Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  iteratedPartialWithin Set.univ k idx f x

theorem iteratedPartial_def {n : ℕ} (k : ℕ) (idx : Fin k → Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    iteratedPartial k idx f = iteratedPartialWithin Set.univ k idx f := by
  funext x; rw [iteratedPartial]

@[simp]
theorem iteratedPartial_apply {n : ℕ} (k : ℕ) (idx : Fin k → Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedPartial k idx f x =
      iteratedFDeriv ℝ k f x (fun j ↦ EuclideanSpace.single (idx j) 1) := by
  rw [iteratedPartial, iteratedPartialWithin_apply, iteratedFDerivWithin_univ]

/-- Bridge between `iteratedPartialWithin Set.univ` and `iteratedPartial`. -/
theorem iteratedPartialWithin_univ {n : ℕ} (k : ℕ) (idx : Fin k → Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    iteratedPartialWithin Set.univ k idx f = iteratedPartial k idx f :=
  (iteratedPartial_def k idx f).symm

/-- Canonical ordered coordinate tuple of length `∑ i, α i` repeating each coordinate `i : Fin n`
exactly `α i` times. -/
def multiIndexTuple {n : ℕ} (α : Fin n → ℕ) : Fin (∑ i, α i) → Fin n :=
  fun j ↦ ((List.finRange n).flatMap fun i ↦ List.replicate (α i) i)[j.1]'(by
    rw [length_flatMap_replicate]; exact j.2)

theorem multiIndexTuple_def {n : ℕ} (α : Fin n → ℕ) :
    multiIndexTuple α = fun j ↦
      ((List.finRange n).flatMap fun i ↦ List.replicate (α i) i)[j.1]'(by
        rw [length_flatMap_replicate]; exact j.2) := by
  funext j; rw [multiIndexTuple]

theorem multiIndexTuple_apply {n : ℕ} (α : Fin n → ℕ) (j : Fin (∑ i, α i)) :
    multiIndexTuple α j =
      ((List.finRange n).flatMap fun i ↦ List.replicate (α i) i)[j.1]'(by
        rw [length_flatMap_replicate]; exact j.2) := by
  rw [multiIndexTuple]

private lemma ofFn_multiIndexTuple {n : ℕ} (α : Fin n → ℕ) :
    List.ofFn (multiIndexTuple α) = (List.finRange n).flatMap fun i ↦ List.replicate (α i) i :=
  List.ext_getElem (by rw [List.length_ofFn, length_flatMap_replicate]) fun _ _ _ ↦ by
    simp [multiIndexTuple]

/-- Each coordinate `i : Fin n` occurs in `multiIndexTuple α` with multiplicity `α i`. -/
theorem card_filter_multiIndexTuple_eq {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    (Finset.univ.filter fun j : Fin (∑ r, α r) ↦ multiIndexTuple α j = i).card = α i := by
  have hcnt := count_flatMap_replicate α i
  rw [← ofFn_multiIndexTuple, List.count_ofFn] at hcnt
  simpa [beq_iff_eq] using hcnt

/-- Within-domain multi-index partial derivative $D_D^\alpha f(x)$ via `multiIndexTuple α`. -/
def multiIndexPartialWithin {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) (α : Fin n → ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  iteratedPartialWithin D (∑ i, α i) (multiIndexTuple α) f x

theorem multiIndexPartialWithin_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) (α : Fin n → ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    multiIndexPartialWithin D α f =
      iteratedPartialWithin D (∑ i, α i) (multiIndexTuple α) f := by
  funext x; rw [multiIndexPartialWithin]

@[simp]
theorem multiIndexPartialWithin_apply {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) (α : Fin n → ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    multiIndexPartialWithin D α f x =
      iteratedPartialWithin D (∑ i, α i) (multiIndexTuple α) f x := by
  rw [multiIndexPartialWithin]

theorem iteratedPartialWithin_zero {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (idx : Fin 0 → Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedPartialWithin D 0 idx f x = f x := by simp [iteratedPartialWithin_apply]

theorem iteratedPartialWithin_const_of_ne {n k : ℕ} (hk : k ≠ 0)
    (D : Set (EuclideanSpace ℝ (Fin n))) (idx : Fin k → Fin n) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    iteratedPartialWithin D k idx (fun _ ↦ c) x = 0 := by
  rw [iteratedPartialWithin_apply, iteratedFDerivWithin_const_of_ne hk]; simp

theorem abs_iteratedPartialWithin_le_norm_iteratedFDerivWithin {n : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) (idx : Fin k → Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |iteratedPartialWithin D k idx f x| ≤ ‖iteratedFDerivWithin ℝ k f D x‖ := by
  rw [iteratedPartialWithin_apply, ← Real.norm_eq_abs]
  refine ((iteratedFDerivWithin ℝ k f D x).le_opNorm
    (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))).trans_eq ?_
  simp [PiLp.norm_single]

theorem iteratedPartialWithin_add {n k : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) (hf : ContDiffWithinAt ℝ k f D x)
    (hg : ContDiffWithinAt ℝ k g D x) (idx : Fin k → Fin n) :
    iteratedPartialWithin D k idx (fun y ↦ f y + g y) x =
      iteratedPartialWithin D k idx f x + iteratedPartialWithin D k idx g x := by
  rw [iteratedPartialWithin_apply, show (fun y ↦ f y + g y) = f + g from rfl,
    iteratedFDerivWithin_add_apply hf hg hD hx]; simp

theorem iteratedPartialWithin_smul {n k : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) (hf : ContDiffWithinAt ℝ k f D x)
    (idx : Fin k → Fin n) :
    iteratedPartialWithin D k idx (fun y ↦ c * f y) x = c * iteratedPartialWithin D k idx f x := by
  rw [iteratedPartialWithin_apply, show (fun y ↦ c * f y) = c • f from rfl,
    iteratedFDerivWithin_const_smul_apply hf hD hx]; simp [smul_eq_mul]

theorem iteratedPartialWithin_neg {n k : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) (idx : Fin k → Fin n) :
    iteratedPartialWithin D k idx (fun y ↦ -f y) x = -iteratedPartialWithin D k idx f x := by
  rw [iteratedPartialWithin_apply, show (fun y ↦ -f y) = -f from rfl,
    iteratedFDerivWithin_neg_apply hD hx]; simp

theorem iteratedPartialWithin_subset {n k : ℕ} {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hsub : D₁ ⊆ D₂) (hD₁ : UniqueDiffOn ℝ D₁) (hD₂ : UniqueDiffOn ℝ D₂)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ k f D₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D₁) (idx : Fin k → Fin n) :
    iteratedPartialWithin D₁ k idx f x = iteratedPartialWithin D₂ k idx f x := by
  simp only [iteratedPartialWithin_apply]
  rw [iteratedFDerivWithin_subset hsub hD₁ hD₂ hf hx]

private lemma iteratedFDeriv_succ_apply_clm_right {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) f x) (u : E) (w : Fin k → E) :
    iteratedFDeriv ℝ (k + 1) f x (Fin.snoc w u) =
      iteratedFDeriv ℝ k (fun z ↦ fderiv ℝ f z u) x w := by
  have h1 : ContDiffAt ℝ (k : ℕ∞ω) (fderiv ℝ f) x :=
    hf.fderiv_right (by exact_mod_cast le_rfl)
  let L : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F u
  have hL := congrArg (fun T ↦ T w) (L.iteratedFDeriv_comp_left h1 le_rfl)
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] at hL
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  exact hL.symm

private lemma iteratedFDeriv_perm_last_two {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) f x) (v : Fin (k + 2) → E) :
    iteratedFDeriv ℝ (k + 2) f x
        (v ∘ Equiv.swap (Fin.castSucc (Fin.last k)) (Fin.last (k + 1))) =
      iteratedFDeriv ℝ (k + 2) f x v := by
  let i₁ : Fin (k + 2) := Fin.castSucc (Fin.last k)
  let i₂ : Fin (k + 2) := Fin.last (k + 1)
  let s : Equiv.Perm (Fin (k + 2)) := Equiv.swap i₁ i₂
  have h_eval (u : Fin (k + 2) → E) :
      iteratedFDeriv ℝ (k + 2) f x u =
        iteratedFDeriv ℝ k (fun z ↦ fderiv ℝ (fderiv ℝ f) z (u i₁) (u i₂)) x
          (Fin.init (Fin.init u)) := by
    have h1 : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (fderiv ℝ f) x :=
      hf.fderiv_right (by exact_mod_cast le_rfl)
    have h2 : ContDiffAt ℝ (k : ℕ∞ω) (fderiv ℝ (fderiv ℝ f)) x :=
      h1.fderiv_right (by exact_mod_cast le_rfl)
    let L : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] F :=
      (ContinuousLinearMap.apply ℝ F (u i₂)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) (u i₁))
    have hL := congrArg (fun T ↦ T (Fin.init (Fin.init u))) (L.iteratedFDeriv_comp_left h2 le_rfl)
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, L] at hL
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
    exact hL.symm
  have hinit : Fin.init (Fin.init (v ∘ s)) = Fin.init (Fin.init v) := by
    ext j
    have hj1 : j.castSucc.castSucc ≠ i₁ := Fin.ne_of_lt (Fin.castSucc_lt_last j)
    have hj2 : j.castSucc.castSucc ≠ i₂ := Fin.ne_of_lt (Fin.lt_trans (Fin.castSucc_lt_last j)
      (Fin.castSucc_lt_last (Fin.last k)))
    simp [Fin.init, s, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
  have hs1 : (v ∘ s) i₁ = v i₂ := by simp [s, i₁, i₂]
  have hs2 : (v ∘ s) i₂ = v i₁ := by simp [s, i₁, i₂]
  rw [h_eval (v ∘ s), h_eval v, hinit, hs1, hs2]
  obtain ⟨U, hU_mem, hU_cd⟩ :=
    hf.contDiffOn (m := ((k + 2 : ℕ) : ℕ∞ω)) le_rfl (fun h ↦ by cases h)
  obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU_mem
  have hev : (fun z ↦ fderiv ℝ (fderiv ℝ f) z (v i₂) (v i₁)) =ᶠ[𝓝 x]
      fun z ↦ fderiv ℝ (fderiv ℝ f) z (v i₁) (v i₂) := by
    filter_upwards [hV_open.mem_nhds hxV] with y hy
    have hy_cd : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) f y :=
      hU_cd.contDiffAt (mem_of_superset (hV_open.mem_nhds hy) hVU)
    exact (hy_cd.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)).eq
      (v i₂) (v i₁)
  exact congrArg (fun T ↦ T (Fin.init (Fin.init v))) (hev.iteratedFDeriv ℝ k).eq_of_nhds

private lemma perm_restrict_init {m : ℕ} (τ : Equiv.Perm (Fin (m + 1)))
    (hτ : τ (Fin.last m) = Fin.last m) :
    ∃ τ₀ : Equiv.Perm (Fin m), ∀ i : Fin m, τ i.castSucc = (τ₀ i).castSucc := by
  have hcast : ∀ i : Fin m, τ i.castSucc ≠ Fin.last m := fun i h ↦
    (Fin.castSucc_lt_last i).ne (τ.injective (h.trans hτ.symm))
  have hcast_inv : ∀ i : Fin m, τ.symm i.castSucc ≠ Fin.last m := fun i h ↦
    (Fin.castSucc_lt_last i).ne (τ.symm.injective (h.trans (τ.symm_apply_eq.mpr hτ.symm).symm))
  refine ⟨⟨fun i ↦ Fin.castPred (τ i.castSucc) (hcast i),
    fun i ↦ Fin.castPred (τ.symm i.castSucc) (hcast_inv i),
    fun i ↦ Fin.ext (by simp), fun i ↦ Fin.ext (by simp)⟩, fun i ↦ ?_⟩
  exact (Fin.castSucc_castPred (τ i.castSucc) (hcast i)).symm

/-- **Full permutation symmetry of `iteratedFDeriv` at $C^k$ points** on arbitrary real normed
spaces. -/
theorem iteratedFDeriv_perm_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (k : ℕ) {f : E → F} {x : E}, ContDiffAt ℝ (k : ℕ∞ω) f x →
      ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → E),
        iteratedFDeriv ℝ k f x (v ∘ σ) = iteratedFDeriv ℝ k f x v := by
  intro k; induction k with
  | zero =>
    intro f x _ σ v
    have hσ : σ = 1 := Subsingleton.elim _ _; subst hσ; rfl
  | succ m ih =>
    have hfix : ∀ {f : E → F} {x : E}, ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) f x →
        ∀ (τ : Equiv.Perm (Fin (m + 1))), τ (Fin.last m) = Fin.last m →
          ∀ v : Fin (m + 1) → E,
            iteratedFDeriv ℝ (m + 1) f x (v ∘ τ) = iteratedFDeriv ℝ (m + 1) f x v := by
      intro f x hf τ hτ v
      obtain ⟨τ₀, hτ₀⟩ := perm_restrict_init τ hτ
      let u := v (Fin.last m)
      have hvτ_last : (v ∘ τ) (Fin.last m) = u := by simp [u, hτ]
      have hinit : Fin.init (v ∘ τ) = Fin.init v ∘ τ₀ := by ext i; simp [Fin.init, hτ₀]
      have hg : ContDiffAt ℝ (m : ℕ∞ω) (fun z ↦ fderiv ℝ f z u) x :=
        (ContinuousLinearMap.apply ℝ F u).contDiff.contDiffAt.comp x
          (hf.fderiv_right (by exact_mod_cast le_rfl))
      conv_lhs => rw [← Fin.snoc_init_self (v ∘ τ), hvτ_last,
        iteratedFDeriv_succ_apply_clm_right hf u (Fin.init (v ∘ τ)), hinit, ih hg τ₀ (Fin.init v)]
      conv_rhs => rw [← Fin.snoc_init_self v,
        iteratedFDeriv_succ_apply_clm_right hf u (Fin.init v)]
    intro f x hf σ v
    cases m with
    | zero =>
      have hσ : σ = 1 := Equiv.ext fun i ↦ Fin.ext
        ((Nat.lt_one_iff.mp (σ i).isLt).trans (Nat.lt_one_iff.mp i.isLt).symm)
      subst hσ; rfl
    | succ k =>
      let i₁ : Fin (k + 2) := Fin.castSucc (Fin.last k)
      let i₂ : Fin (k + 2) := Fin.last (k + 1)
      let a : Fin (k + 2) := σ.symm i₂
      by_cases ha : a = i₂
      · exact hfix hf σ (by simpa [a, i₂] using (congrArg σ ha).symm) v
      · let τ₁ : Equiv.Perm (Fin (k + 2)) := Equiv.swap a i₁
        let s : Equiv.Perm (Fin (k + 2)) := Equiv.swap i₁ i₂
        have hτ₁_fix : τ₁ i₂ = i₂ := Equiv.swap_apply_of_ne_of_ne (Ne.symm ha)
          (Fin.castSucc_lt_last _).ne.symm
        have hσ'_fix : (σ * τ₁ * s) i₂ = i₂ := by
          simp only [Equiv.Perm.mul_apply, s, i₁, i₂, Equiv.swap_apply_right, τ₁]
          simp [a, i₂]
        have hf' : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) f x := hf
        have hcomp : ((v ∘ σ ∘ τ₁) ∘ s) = v ∘ ⇑(σ * τ₁ * s) := funext fun _ ↦ rfl
        calc
          iteratedFDeriv ℝ (k + 2) f x (v ∘ σ)
              = iteratedFDeriv ℝ (k + 2) f x ((v ∘ σ) ∘ τ₁) := (hfix hf' τ₁ hτ₁_fix (v ∘ σ)).symm
          _ = iteratedFDeriv ℝ (k + 2) f x ((v ∘ σ ∘ τ₁) ∘ s) :=
            (iteratedFDeriv_perm_last_two hf' (v ∘ σ ∘ τ₁)).symm
          _ = iteratedFDeriv ℝ (k + 2) f x (v ∘ ⇑(σ * τ₁ * s)) := by rw [hcomp]
          _ = iteratedFDeriv ℝ (k + 2) f x v := hfix hf' (σ * τ₁ * s) hσ'_fix v

/-- **Permutation symmetry of `iteratedFDerivWithin` on domains accumulated by interior
points**: under `UniqueDiffOn ℝ D`, `ContDiffOn ℝ m f D`, `k ≤ m`, and
`x ∈ D ∩ closure (interior D)`, `iteratedFDerivWithin ℝ k f D x` is invariant under
permutations of its arguments.

`x ∈ closure (interior D)` (automatic when `D` is open or convex with nonempty interior) is
essential because `UniqueDiffOn` alone permits Cantor-product domains where mixed partials need
not commute. -/
theorem iteratedFDerivWithin_perm_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set E} (hD : UniqueDiffOn ℝ D)
    {m : WithTop ℕ∞} {f : E → F} (hf : ContDiffOn ℝ m f D) {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ m)
    {x : E} (hx : x ∈ D) (hx_cl : x ∈ closure (interior D)) (v : Fin k → E)
    (σ : Equiv.Perm (Fin k)) :
    iteratedFDerivWithin ℝ k f D x (v ∘ σ) = iteratedFDerivWithin ℝ k f D x v := by
  have hcont := hf.continuousOn_iteratedFDerivWithin hk hD
  have heq : Set.EqOn (fun u ↦ iteratedFDerivWithin ℝ k f D u (v ∘ σ))
      (fun u ↦ iteratedFDerivWithin ℝ k f D u v) (interior D) := fun u hu ↦ by
    have hf_at : ContDiffAt ℝ (k : ℕ∞ω) f u :=
      (hf.of_le hk).contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hu) interior_subset)
    dsimp only
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hD hf_at (interior_subset hu)]
    exact iteratedFDeriv_perm_eq k hf_at σ v
  have _ : (𝓝[interior D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
  exact tendsto_nhds_unique ((hcont.eval_const (v ∘ σ) x hx).mono interior_subset)
    (((hcont.eval_const v x hx).mono interior_subset).congr'
      (eventually_nhdsWithin_of_forall fun _ hu ↦ (heq hu).symm))

theorem iteratedFDerivWithin_perm_eq_of_isOpen {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set E} (hD : IsOpen D)
    {m : WithTop ℕ∞} {f : E → F} (hf : ContDiffOn ℝ m f D) {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ m)
    {x : E} (hx : x ∈ D) (v : Fin k → E) (σ : Equiv.Perm (Fin k)) :
    iteratedFDerivWithin ℝ k f D x (v ∘ σ) = iteratedFDerivWithin ℝ k f D x v :=
  iteratedFDerivWithin_perm_eq hD.uniqueDiffOn hf hk hx
    (subset_closure (by rwa [hD.interior_eq])) v σ

theorem iteratedFDerivWithin_perm_eq_of_convex {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set E} (hconv : Convex ℝ D)
    (hint : (interior D).Nonempty) {m : WithTop ℕ∞} {f : E → F} (hf : ContDiffOn ℝ m f D)
    {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ m) {x : E} (hx : x ∈ D) (v : Fin k → E)
    (σ : Equiv.Perm (Fin k)) :
    iteratedFDerivWithin ℝ k f D x (v ∘ σ) = iteratedFDerivWithin ℝ k f D x v :=
  iteratedFDerivWithin_perm_eq (uniqueDiffOn_convex hconv hint) hf hk hx
    (by simpa [hconv.closure_interior_eq_closure_of_nonempty_interior hint] using subset_closure hx)
    v σ

theorem iteratedPartialWithin_eq_of_perm {n k : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ k f D)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) (hx_cl : x ∈ closure (interior D))
    (idx : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    iteratedPartialWithin D k (idx ∘ σ) f x = iteratedPartialWithin D k idx f x :=
  iteratedFDerivWithin_perm_eq hD hf le_rfl hx hx_cl
    (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ)) σ

private lemma exists_perm_of_card_filter_eq {n k₁ k₂ : ℕ} {idx₁ : Fin k₁ → Fin n}
    {idx₂ : Fin k₂ → Fin n}
    (hcard : ∀ i : Fin n,
      (Finset.univ.filter fun j : Fin k₁ ↦ idx₁ j = i).card =
        (Finset.univ.filter fun j : Fin k₂ ↦ idx₂ j = i).card) :
    ∃ e : Fin k₁ ≃ Fin k₂, idx₁ = idx₂ ∘ e := by
  have hfib : ∀ i : Fin n,
      Fintype.card {j : Fin k₁ // idx₁ j = i} = Fintype.card {j : Fin k₂ // idx₂ j = i} :=
    fun i ↦ by simp only [Fintype.card_subtype]; exact hcard i
  let e : ∀ i : Fin n, {j : Fin k₁ // idx₁ j = i} ≃ {j : Fin k₂ // idx₂ j = i} :=
    fun i ↦ Fintype.equivOfCardEq (hfib i)
  refine ⟨(Equiv.sigmaFiberEquiv idx₁).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv idx₂)), funext fun j ↦ ?_⟩
  exact ((e (idx₁ j) ⟨j, rfl⟩).2).symm

/-- **Fiber-histogram invariance of `iteratedPartialWithin`**: coordinate tuples with equal
coordinate multiplicities give identical partial derivatives on `D ∩ closure (interior D)`. -/
theorem iteratedPartialWithin_eq_of_card_filter_eq {n k : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ k f D)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) (hx_cl : x ∈ closure (interior D))
    {idx₁ idx₂ : Fin k → Fin n}
    (hcard : ∀ i : Fin n,
      (Finset.univ.filter fun j : Fin k ↦ idx₁ j = i).card =
        (Finset.univ.filter fun j : Fin k ↦ idx₂ j = i).card) :
    iteratedPartialWithin D k idx₁ f x = iteratedPartialWithin D k idx₂ f x := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_card_filter_eq hcard
  rw [hσ]
  exact iteratedPartialWithin_eq_of_perm hD hf hx hx_cl idx₂ σ

/-- Identification of `iteratedPartialWithin` with `multiIndexPartialWithin` whenever the
coordinate fiber histogram matches `α`. -/
theorem iteratedPartialWithin_eq_multiIndexPartialWithin {n k : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : UniqueDiffOn ℝ D)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ k f D)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) (hx_cl : x ∈ closure (interior D))
    (idx : Fin k → Fin n) (α : Fin n → ℕ)
    (hcard : ∀ i : Fin n, (Finset.univ.filter fun j : Fin k ↦ idx j = i).card = α i) :
    iteratedPartialWithin D k idx f x = multiIndexPartialWithin D α f x := by
  have hk_eq : k = ∑ i : Fin n, α i := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := idx) (s := Finset.univ)
      (t := Finset.univ) (fun j _ ↦ Finset.mem_univ (idx j))
    simpa [hcard] using hsum
  subst hk_eq
  refine iteratedPartialWithin_eq_of_card_filter_eq hD hf hx hx_cl fun i ↦ ?_
  rw [hcard i, card_filter_multiIndexTuple_eq]

theorem iteratedPartialWithin_eq_multiIndexPartialWithin_of_isOpen {n k : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ k f D) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D)
    (idx : Fin k → Fin n) (α : Fin n → ℕ)
    (hcard : ∀ i : Fin n, (Finset.univ.filter fun j : Fin k ↦ idx j = i).card = α i) :
    iteratedPartialWithin D k idx f x = multiIndexPartialWithin D α f x :=
  iteratedPartialWithin_eq_multiIndexPartialWithin hD.uniqueDiffOn hf hx
    (subset_closure (by rwa [hD.interior_eq])) idx α hcard

theorem iteratedPartialWithin_eq_multiIndexPartialWithin_of_convex {n k : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ D) (hint : (interior D).Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ k f D) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ D) (idx : Fin k → Fin n) (α : Fin n → ℕ)
    (hcard : ∀ i : Fin n, (Finset.univ.filter fun j : Fin k ↦ idx j = i).card = α i) :
    iteratedPartialWithin D k idx f x = multiIndexPartialWithin D α f x :=
  iteratedPartialWithin_eq_multiIndexPartialWithin (uniqueDiffOn_convex hconv hint) hf hx
    (by simpa [hconv.closure_interior_eq_closure_of_nonempty_interior hint] using subset_closure hx)
    idx α hcard

theorem iteratedPartial_eq_of_card_filter_eq {n k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ k f) (x : EuclideanSpace ℝ (Fin n)) {idx₁ idx₂ : Fin k → Fin n}
    (hcard : ∀ i : Fin n,
      (Finset.univ.filter fun j : Fin k ↦ idx₁ j = i).card =
        (Finset.univ.filter fun j : Fin k ↦ idx₂ j = i).card) :
    iteratedPartial k idx₁ f x = iteratedPartial k idx₂ f x :=
  iteratedPartialWithin_eq_of_card_filter_eq uniqueDiffOn_univ hf.contDiffOn (Set.mem_univ x)
    (by simp) hcard

end IteratedPartial

/-! ### 2. Domain-restricted $C_b^q(D)$ predicate and operator-norm `contDiffBoundedNormOn` -/

section BoundedValOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Domain-restricted bounded `C^q` class: `f : E → F` is `ContDiffOn ℝ q f D` and every
iterated Fréchet derivative `iteratedFDerivWithin ℝ j f D` (`j ≤ q`) is uniformly bounded on `D`.
-/
def IsContDiffBoundedValOn (q : ℕ) (D : Set E) (f : E → F) : Prop :=
  ContDiffOn ℝ q f D ∧ ∀ j ≤ q, ∃ C : ℝ, ∀ x ∈ D, ‖iteratedFDerivWithin ℝ j f D x‖ ≤ C

theorem isContDiffBoundedValOn_def (q : ℕ) (D : Set E) (f : E → F) :
    IsContDiffBoundedValOn q D f ↔
      ContDiffOn ℝ q f D ∧ ∀ j ≤ q, ∃ C : ℝ, ∀ x ∈ D, ‖iteratedFDerivWithin ℝ j f D x‖ ≤ C := by
  rw [IsContDiffBoundedValOn]

theorem isContDiffBoundedValOn_iff (q : ℕ) (D : Set E) (f : E → F) :
    IsContDiffBoundedValOn q D f ↔
      ContDiffOn ℝ q f D ∧ ∀ j ≤ q, ∃ C : ℝ, ∀ x ∈ D, ‖iteratedFDerivWithin ℝ j f D x‖ ≤ C := by
  rw [IsContDiffBoundedValOn]

/-- Operator-norm $C_b^q(D)$ norm $\max_{0 \le j \le q} \sup_{x \in D} \|D_D^j f(x)\|$. -/
def contDiffBoundedNormOn (q : ℕ) (D : Set E) (f : E → F) : ℝ :=
  (Finset.Icc 0 q).fold max 0
    (fun j ↦ sSup ((fun x ↦ ‖iteratedFDerivWithin ℝ j f D x‖) '' D))

theorem contDiffBoundedNormOn_def (q : ℕ) (D : Set E) (f : E → F) :
    contDiffBoundedNormOn q D f = (Finset.Icc 0 q).fold max 0
      (fun j ↦ sSup ((fun x ↦ ‖iteratedFDerivWithin ℝ j f D x‖) '' D)) := by
  rw [contDiffBoundedNormOn]

theorem IsContDiffBoundedValOn.contDiffOn {q : ℕ} {D : Set E} {f : E → F}
    (hf : IsContDiffBoundedValOn q D f) : ContDiffOn ℝ q f D := hf.1

theorem IsContDiffBoundedValOn.of_le {q₁ q₂ : ℕ} {D : Set E} {f : E → F}
    (hf : IsContDiffBoundedValOn q₂ D f) (hq : q₁ ≤ q₂) : IsContDiffBoundedValOn q₁ D f :=
  ⟨hf.1.of_le (by exact_mod_cast hq), fun j hj ↦ hf.2 j (hj.trans hq)⟩

theorem IsContDiffBoundedValOn.mono {q : ℕ} {D₁ D₂ : Set E} {f : E → F}
    (hf : IsContDiffBoundedValOn q D₂ f) (hsub : D₁ ⊆ D₂) (hD₁ : UniqueDiffOn ℝ D₁)
    (hD₂ : UniqueDiffOn ℝ D₂) : IsContDiffBoundedValOn q D₁ f := by
  refine ⟨hf.1.mono hsub, fun j hj ↦ ?_⟩
  obtain ⟨C, hC⟩ := hf.2 j hj
  refine ⟨C, fun x hx ↦ ?_⟩
  rw [iteratedFDerivWithin_subset hsub hD₁ hD₂ (hf.1.of_le (by exact_mod_cast hj)) hx]
  exact hC x (hsub hx)

theorem isContDiffBoundedValOn_const (q : ℕ) (D : Set E) (c : F) :
    IsContDiffBoundedValOn q D (fun _ : E ↦ c) := by
  refine ⟨contDiffOn_const, fun j _ ↦ ⟨‖c‖, fun x _ ↦ ?_⟩⟩
  cases j with
  | zero => simp [norm_iteratedFDerivWithin_zero]
  | succ m => rw [iteratedFDerivWithin_succ_const]; simp

theorem IsContDiffBoundedValOn.add {q : ℕ} {D : Set E} {f g : E → F}
    (hD : UniqueDiffOn ℝ D) (hf : IsContDiffBoundedValOn q D f)
    (hg : IsContDiffBoundedValOn q D g) : IsContDiffBoundedValOn q D (fun x ↦ f x + g x) := by
  refine ⟨hf.1.add hg.1, fun j hj ↦ ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 j hj; obtain ⟨Cg, hCg⟩ := hg.2 j hj
  refine ⟨Cf + Cg, fun x hx ↦ ?_⟩
  rw [show (fun y ↦ f y + g y) = f + g from rfl,
    iteratedFDerivWithin_add_apply ((hf.1.of_le (by exact_mod_cast hj)) x hx)
      ((hg.1.of_le (by exact_mod_cast hj)) x hx) hD hx]
  exact (norm_add_le _ _).trans (add_le_add (hCf x hx) (hCg x hx))

theorem IsContDiffBoundedValOn.smul {q : ℕ} {D : Set E} (hD : UniqueDiffOn ℝ D) (c : ℝ)
    {f : E → F} (hf : IsContDiffBoundedValOn q D f) :
    IsContDiffBoundedValOn q D (fun x ↦ c • f x) := by
  refine ⟨hf.1.const_smul c, fun j hj ↦ ?_⟩
  obtain ⟨C, hC⟩ := hf.2 j hj
  refine ⟨|c| * C, fun x hx ↦ ?_⟩
  rw [show (fun y ↦ c • f y) = c • f from rfl,
    iteratedFDerivWithin_const_smul_apply ((hf.1.of_le (by exact_mod_cast hj)) x hx) hD hx,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg c)

theorem IsContDiffBoundedValOn.neg {q : ℕ} {D : Set E} (hD : UniqueDiffOn ℝ D) {f : E → F}
    (hf : IsContDiffBoundedValOn q D f) : IsContDiffBoundedValOn q D (fun x ↦ -f x) := by
  simpa using hf.smul hD (-1 : ℝ)

theorem IsContDiffBoundedValOn.sub {q : ℕ} {D : Set E} (hD : UniqueDiffOn ℝ D) {f g : E → F}
    (hf : IsContDiffBoundedValOn q D f) (hg : IsContDiffBoundedValOn q D g) :
    IsContDiffBoundedValOn q D (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hD (hg.neg hD)

/-- Equivalence with `ContDiff.IsContDiffBoundedVal` when `D = Set.univ`. -/
theorem isContDiffBoundedValOn_univ_iff (q : ℕ) (f : E → F) :
    IsContDiffBoundedValOn q Set.univ f ↔ IsContDiffBoundedVal q f := by
  simp [isContDiffBoundedValOn_iff, isContDiffBoundedVal_iff, contDiffOn_univ,
    iteratedFDerivWithin_univ]

/-- Restriction of `IsContDiffBoundedVal q f` to any `UniqueDiffOn` domain `D`. -/
theorem IsContDiffBoundedVal.isContDiffBoundedValOn {q : ℕ} {D : Set E} (hD : UniqueDiffOn ℝ D)
    {f : E → F} (hf : IsContDiffBoundedVal q f) : IsContDiffBoundedValOn q D f :=
  ((isContDiffBoundedValOn_univ_iff q f).mpr hf).mono (Set.subset_univ D) hD uniqueDiffOn_univ

theorem contDiffBoundedNormOn_nonneg (q : ℕ) (D : Set E) (f : E → F) :
    0 ≤ contDiffBoundedNormOn q D f := by
  rw [contDiffBoundedNormOn_def, Finset.le_fold_max]; exact Or.inl le_rfl

@[simp]
theorem contDiffBoundedNormOn_empty (q : ℕ) (f : E → F) :
    contDiffBoundedNormOn q (∅ : Set E) f = 0 := by
  refine le_antisymm ?_ (contDiffBoundedNormOn_nonneg q ∅ f)
  rw [contDiffBoundedNormOn_def, Finset.fold_max_le]; exact ⟨le_rfl, fun j _ ↦ by simp⟩

@[simp]
theorem contDiffBoundedNormOn_zero_fun (q : ℕ) (D : Set E) :
    contDiffBoundedNormOn q D (0 : E → F) = 0 := by
  refine le_antisymm ?_ (contDiffBoundedNormOn_nonneg q D 0)
  rw [contDiffBoundedNormOn_def, Finset.fold_max_le]
  exact ⟨le_rfl, fun j _ ↦ Real.sSup_le (by rintro _ ⟨x, _, rfl⟩; simp) le_rfl⟩

theorem contDiffBoundedNormOn_const {q : ℕ} {D : Set E} (hD : D.Nonempty) (c : F) :
    contDiffBoundedNormOn q D (fun _ : E ↦ c) = ‖c‖ := by
  rw [contDiffBoundedNormOn_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.fold_max_le]
    refine ⟨norm_nonneg c, fun j _ ↦ Real.sSup_le ?_ (norm_nonneg c)⟩
    rintro _ ⟨x, _, rfl⟩
    cases j with
    | zero => simp [norm_iteratedFDerivWithin_zero]
    | succ m => rw [iteratedFDerivWithin_succ_const]; simp
  · obtain ⟨x₀, hx₀⟩ := hD
    rw [Finset.le_fold_max]
    refine Or.inr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le q⟩, ?_⟩
    exact le_csSup ⟨‖c‖, by rintro _ ⟨y, _, rfl⟩; simp [norm_iteratedFDerivWithin_zero]⟩
      ⟨x₀, hx₀, by simp [norm_iteratedFDerivWithin_zero]⟩

/-- Upper-bound characterization for `contDiffBoundedNormOn`. -/
theorem contDiffBoundedNormOn_le_iff {q : ℕ} {D : Set E} {f : E → F} {M : ℝ} (hM : 0 ≤ M)
    (hf : IsContDiffBoundedValOn q D f) :
    contDiffBoundedNormOn q D f ≤ M ↔
      ∀ j ≤ q, ∀ x ∈ D, ‖iteratedFDerivWithin ℝ j f D x‖ ≤ M := by
  rw [contDiffBoundedNormOn_def, Finset.fold_max_le]
  refine ⟨fun ⟨_, h⟩ j hj x hx ↦ ?_, fun h ↦ ⟨hM, fun j hj ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := hf.2 j hj
    have hb : BddAbove ((fun z ↦ ‖iteratedFDerivWithin ℝ j f D z‖) '' D) :=
      ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact hC z hz⟩
    exact (le_csSup hb ⟨x, hx, rfl⟩).trans (h j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩))
  · rw [Finset.mem_Icc] at hj
    exact Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h j hj.2 x hx) hM

theorem norm_iteratedFDerivWithin_le_contDiffBoundedNormOn {q j : ℕ} {D : Set E} {f : E → F}
    (hf : IsContDiffBoundedValOn q D f) (hj : j ≤ q) {x : E} (hx : x ∈ D) :
    ‖iteratedFDerivWithin ℝ j f D x‖ ≤ contDiffBoundedNormOn q D f :=
  ((contDiffBoundedNormOn_le_iff (contDiffBoundedNormOn_nonneg q D f) hf).mp le_rfl) j hj x hx

theorem norm_apply_le_contDiffBoundedNormOn {q : ℕ} {D : Set E} {f : E → F}
    (hf : IsContDiffBoundedValOn q D f) {x : E} (hx : x ∈ D) :
    ‖f x‖ ≤ contDiffBoundedNormOn q D f := by
  simpa [norm_iteratedFDerivWithin_zero] using
    norm_iteratedFDerivWithin_le_contDiffBoundedNormOn hf (Nat.zero_le q) hx

theorem contDiffBoundedNormOn_mono_order {q₁ q₂ : ℕ} {D : Set E} {f : E → F} (hq : q₁ ≤ q₂) :
    contDiffBoundedNormOn q₁ D f ≤ contDiffBoundedNormOn q₂ D f := by
  rw [contDiffBoundedNormOn_def, Finset.fold_max_le]
  refine ⟨contDiffBoundedNormOn_nonneg q₂ D f, fun j hj ↦ ?_⟩
  rw [Finset.mem_Icc] at hj; rw [contDiffBoundedNormOn_def, Finset.le_fold_max]
  exact Or.inr ⟨j, Finset.mem_Icc.mpr ⟨hj.1, hj.2.trans hq⟩, le_rfl⟩

theorem contDiffBoundedNormOn_mono_set {q : ℕ} {D₁ D₂ : Set E} {f : E → F}
    (hsub : D₁ ⊆ D₂) (hD₁ : UniqueDiffOn ℝ D₁) (hD₂ : UniqueDiffOn ℝ D₂)
    (hf : IsContDiffBoundedValOn q D₂ f) :
    contDiffBoundedNormOn q D₁ f ≤ contDiffBoundedNormOn q D₂ f := by
  rw [contDiffBoundedNormOn_le_iff (contDiffBoundedNormOn_nonneg q D₂ f) (hf.mono hsub hD₁ hD₂)]
  intro j hj x hx
  rw [iteratedFDerivWithin_subset hsub hD₁ hD₂ (hf.1.of_le (by exact_mod_cast hj)) hx]
  exact norm_iteratedFDerivWithin_le_contDiffBoundedNormOn hf hj (hsub hx)

theorem contDiffBoundedNormOn_add_le {q : ℕ} {D : Set E} {f g : E → F}
    (hD : UniqueDiffOn ℝ D) (hf : IsContDiffBoundedValOn q D f)
    (hg : IsContDiffBoundedValOn q D g) :
    contDiffBoundedNormOn q D (fun x ↦ f x + g x) ≤
      contDiffBoundedNormOn q D f + contDiffBoundedNormOn q D g := by
  rw [contDiffBoundedNormOn_le_iff
    (add_nonneg (contDiffBoundedNormOn_nonneg q D f) (contDiffBoundedNormOn_nonneg q D g))
    (hf.add hD hg)]
  intro j hj x hx
  rw [show (fun y ↦ f y + g y) = f + g from rfl,
    iteratedFDerivWithin_add_apply ((hf.1.of_le (by exact_mod_cast hj)) x hx)
      ((hg.1.of_le (by exact_mod_cast hj)) x hx) hD hx]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_iteratedFDerivWithin_le_contDiffBoundedNormOn hf hj hx)
    (norm_iteratedFDerivWithin_le_contDiffBoundedNormOn hg hj hx))

theorem contDiffBoundedNormOn_smul {q : ℕ} {D : Set E} (hD : UniqueDiffOn ℝ D) (c : ℝ)
    {f : E → F} (hf : ContDiffOn ℝ q f D) :
    contDiffBoundedNormOn q D (fun x ↦ c • f x) = |c| * contDiffBoundedNormOn q D f := by
  rw [contDiffBoundedNormOn_def, contDiffBoundedNormOn_def,
    ← fold_max_mul_nonneg (Finset.Icc 0 q) (abs_nonneg c)]
  refine Finset.fold_congr fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  refine sSup_image_smul_nonneg D (abs_nonneg c) _ _ fun x hx ↦ ?_
  rw [show (fun z ↦ c • f z) = c • f from rfl,
    iteratedFDerivWithin_const_smul_apply ((hf.of_le (by exact_mod_cast hj.2)) x hx) hD hx,
    norm_smul, Real.norm_eq_abs]

theorem contDiffBoundedNormOn_neg {q : ℕ} {D : Set E} (hD : UniqueDiffOn ℝ D) (f : E → F) :
    contDiffBoundedNormOn q D (fun x ↦ -f x) = contDiffBoundedNormOn q D f := by
  rw [contDiffBoundedNormOn_def, contDiffBoundedNormOn_def]
  refine Finset.fold_congr fun j _ ↦ congrArg sSup (Set.image_congr fun x hx ↦ ?_)
  rw [show (fun z ↦ -f z) = -f from rfl, iteratedFDerivWithin_neg_apply hD hx, norm_neg]

theorem contDiffBoundedNormOn_sub_le {q : ℕ} {D : Set E} (hD : UniqueDiffOn ℝ D) {f g : E → F}
    (hf : IsContDiffBoundedValOn q D f) (hg : IsContDiffBoundedValOn q D g) :
    contDiffBoundedNormOn q D (fun x ↦ f x - g x) ≤
      contDiffBoundedNormOn q D f + contDiffBoundedNormOn q D g := by
  simpa [sub_eq_add_neg, contDiffBoundedNormOn_neg hD g] using
    contDiffBoundedNormOn_add_le hD hf (hg.neg hD)

theorem contDiffBoundedNormOn_univ_eq (q : ℕ) (f : E → F) :
    contDiffBoundedNormOn q Set.univ f = contDiffBoundedNorm q f := by
  rw [contDiffBoundedNormOn_def, contDiffBoundedNorm_def]
  exact Finset.fold_congr fun j _ ↦ by simp [Set.image_univ, iteratedFDerivWithin_univ]

theorem contDiffBoundedNormOn_le_contDiffBoundedNorm {q : ℕ} {D : Set E}
    (hD : UniqueDiffOn ℝ D) {f : E → F} (hf : IsContDiffBoundedVal q f) :
    contDiffBoundedNormOn q D f ≤ contDiffBoundedNorm q f := by
  rw [← contDiffBoundedNormOn_univ_eq]
  exact contDiffBoundedNormOn_mono_set (Set.subset_univ D) hD uniqueDiffOn_univ
    ((isContDiffBoundedValOn_univ_iff q f).mpr hf)

section Mul

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private lemma norm_iteratedFDerivWithin_mul_le_two_pow {q j : ℕ} {D : Set E}
    (hD : UniqueDiffOn ℝ D) {f g : E → A} (hf : IsContDiffBoundedValOn q D f)
    (hg : IsContDiffBoundedValOn q D g) (hj : j ≤ q) {x : E} (hx : x ∈ D) :
    ‖iteratedFDerivWithin ℝ j (fun y ↦ f y * g y) D x‖ ≤
      (2 : ℝ) ^ q * contDiffBoundedNormOn q D f * contDiffBoundedNormOn q D g := by
  have hle := norm_iteratedFDerivWithin_mul_le hf.1 hg.1 hD hx (by exact_mod_cast hj)
  have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i f D x‖ * ‖iteratedFDerivWithin ℝ (j - i) g D x‖) ≤
      ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * contDiffBoundedNormOn q D f * contDiffBoundedNormOn q D g := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    have h1 := norm_iteratedFDerivWithin_le_contDiffBoundedNormOn hf (hi.trans hj) hx
    have h2 := norm_iteratedFDerivWithin_le_contDiffBoundedNormOn hg ((Nat.sub_le j i).trans hj) hx
    have hnn1 := contDiffBoundedNormOn_nonneg q D f
    have hnn2 := contDiffBoundedNormOn_nonneg q D g
    gcongr
  have hpow2 : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hj
  have hnn : 0 ≤ contDiffBoundedNormOn q D f * contDiffBoundedNormOn q D g :=
    mul_nonneg (contDiffBoundedNormOn_nonneg q D f) (contDiffBoundedNormOn_nonneg q D g)
  calc
    ‖iteratedFDerivWithin ℝ j (fun y ↦ f y * g y) D x‖
        ≤ (2 : ℝ) ^ j * (contDiffBoundedNormOn q D f * contDiffBoundedNormOn q D g) := by
          refine hle.trans (hsum.trans_eq ?_)
          simp_rw [mul_assoc, ← Finset.sum_mul, hpow2]
    _ ≤ (2 : ℝ) ^ q * contDiffBoundedNormOn q D f * contDiffBoundedNormOn q D g := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h2j hnn

theorem IsContDiffBoundedValOn.mul {q : ℕ} {D : Set E} (hD : UniqueDiffOn ℝ D) {f g : E → A}
    (hf : IsContDiffBoundedValOn q D f) (hg : IsContDiffBoundedValOn q D g) :
    IsContDiffBoundedValOn q D (fun x ↦ f x * g x) :=
  ⟨hf.1.mul hg.1, fun _ hj ↦
    ⟨_, fun _ hx ↦ norm_iteratedFDerivWithin_mul_le_two_pow hD hf hg hj hx⟩⟩

theorem contDiffBoundedNormOn_mul_le {q : ℕ} {D : Set E} (hD : UniqueDiffOn ℝ D) {f g : E → A}
    (hf : IsContDiffBoundedValOn q D f) (hg : IsContDiffBoundedValOn q D g) :
    contDiffBoundedNormOn q D (fun x ↦ f x * g x) ≤
      (2 : ℝ) ^ q * contDiffBoundedNormOn q D f * contDiffBoundedNormOn q D g := by
  have hM : 0 ≤ (2 : ℝ) ^ q * contDiffBoundedNormOn q D f * contDiffBoundedNormOn q D g :=
    mul_nonneg (mul_nonneg (by positivity) (contDiffBoundedNormOn_nonneg q D f))
      (contDiffBoundedNormOn_nonneg q D g)
  rw [contDiffBoundedNormOn_le_iff hM (hf.mul hD hg)]
  exact fun _ hj _ hx ↦ norm_iteratedFDerivWithin_mul_le_two_pow hD hf hg hj hx

end Mul

end BoundedValOn

/-! ### 3. Coordinate-partial $C_b^q(D)$ predicate, norm equivalence, and open balls -/

section BoundedCoordOn

/-- Domain-restricted coordinate-partial $C_b^q(D)$ class: `f` is `ContDiffOn ℝ q f D` and every
coordinate partial derivative of order `k ≤ q` is uniformly bounded on `D`. -/
def IsContDiffBoundedOn {n : ℕ} (q : ℕ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ q f D ∧
    ∀ k ≤ q, ∀ idx : Fin k → Fin n, ∃ C : ℝ, ∀ x ∈ D, |iteratedPartialWithin D k idx f x| ≤ C

theorem isContDiffBoundedOn_def {n : ℕ} (q : ℕ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsContDiffBoundedOn q D f ↔
      ContDiffOn ℝ q f D ∧
        ∀ k ≤ q, ∀ idx : Fin k → Fin n,
          ∃ C : ℝ, ∀ x ∈ D, |iteratedPartialWithin D k idx f x| ≤ C := by
  rw [IsContDiffBoundedOn]

theorem isContDiffBoundedOn_iff {n : ℕ} (q : ℕ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsContDiffBoundedOn q D f ↔
      ContDiffOn ℝ q f D ∧
        ∀ k ≤ q, ∀ idx : Fin k → Fin n,
          ∃ C : ℝ, ∀ x ∈ D, |iteratedPartialWithin D k idx f x| ≤ C := by
  rw [IsContDiffBoundedOn]

/-- Coordinate-partial $C_b^q(D)$ norm
$\max_{0 \le k \le q} \max_{\alpha \in \{1,\dots,n\}^k} \sup_{x \in D} |D_D^\alpha f(x)|$. -/
def contDiffCoordNormOn {n : ℕ} (q : ℕ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (Finset.Icc 0 q).fold max 0 (fun k ↦
    Finset.univ.fold max 0 (fun idx : Fin k → Fin n ↦
      sSup ((fun x ↦ |iteratedPartialWithin D k idx f x|) '' D)))

theorem contDiffCoordNormOn_def {n : ℕ} (q : ℕ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    contDiffCoordNormOn q D f =
      (Finset.Icc 0 q).fold max 0 (fun k ↦
        Finset.univ.fold max 0 (fun idx : Fin k → Fin n ↦
          sSup ((fun x ↦ |iteratedPartialWithin D k idx f x|) '' D))) := by
  rw [contDiffCoordNormOn]

theorem IsContDiffBoundedOn.contDiffOn {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsContDiffBoundedOn q D f) : ContDiffOn ℝ q f D :=
  hf.1

theorem IsContDiffBoundedOn.of_le {n q₁ q₂ : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsContDiffBoundedOn q₂ D f) (hq : q₁ ≤ q₂) :
    IsContDiffBoundedOn q₁ D f :=
  ⟨hf.1.of_le (by exact_mod_cast hq), fun k hk ↦ hf.2 k (hk.trans hq)⟩

theorem IsContDiffBoundedOn.mono {n q : ℕ} {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsContDiffBoundedOn q D₂ f) (hsub : D₁ ⊆ D₂)
    (hD₁ : UniqueDiffOn ℝ D₁) (hD₂ : UniqueDiffOn ℝ D₂) : IsContDiffBoundedOn q D₁ f := by
  refine ⟨hf.1.mono hsub, fun k hk idx ↦ ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k hk idx
  refine ⟨C, fun x hx ↦ ?_⟩
  rw [iteratedPartialWithin_subset hsub hD₁ hD₂ (hf.1.of_le (by exact_mod_cast hk)) hx]
  exact hC x (hsub hx)

theorem isContDiffBoundedOn_const {n : ℕ} (q : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ) :
    IsContDiffBoundedOn q D (fun _ ↦ c) := by
  refine ⟨contDiffOn_const, fun k _ idx ↦ ⟨|c|, fun x _ ↦ ?_⟩⟩
  cases k with
  | zero => simp
  | succ m => rw [iteratedPartialWithin_const_of_ne (Nat.succ_ne_zero m)]; simp

theorem IsContDiffBoundedOn.add {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsContDiffBoundedOn q D f) (hg : IsContDiffBoundedOn q D g) :
    IsContDiffBoundedOn q D (fun x ↦ f x + g x) := by
  refine ⟨hf.1.add hg.1, fun k hk idx ↦ ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk idx; obtain ⟨Cg, hCg⟩ := hg.2 k hk idx
  refine ⟨Cf + Cg, fun x hx ↦ ?_⟩
  rw [iteratedPartialWithin_add hD hx ((hf.1.of_le (by exact_mod_cast hk)) x hx)
    ((hg.1.of_le (by exact_mod_cast hk)) x hx)]
  exact (abs_add_le _ _).trans (add_le_add (hCf x hx) (hCg x hx))

theorem IsContDiffBoundedOn.smul {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsContDiffBoundedOn q D f) : IsContDiffBoundedOn q D (fun x ↦ c * f x) := by
  refine ⟨hf.1.const_smul c, fun k hk idx ↦ ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k hk idx
  refine ⟨|c| * C, fun x hx ↦ ?_⟩
  rw [iteratedPartialWithin_smul hD c hx ((hf.1.of_le (by exact_mod_cast hk)) x hx), abs_mul]
  exact mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg c)

theorem IsContDiffBoundedOn.neg {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsContDiffBoundedOn q D f) : IsContDiffBoundedOn q D (fun x ↦ -f x) := by
  simpa using hf.smul hD (-1 : ℝ)

theorem IsContDiffBoundedOn.sub {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsContDiffBoundedOn q D f) (hg : IsContDiffBoundedOn q D g) :
    IsContDiffBoundedOn q D (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hD (hg.neg hD)

theorem contDiffCoordNormOn_nonneg {n : ℕ} (q : ℕ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : 0 ≤ contDiffCoordNormOn q D f := by
  rw [contDiffCoordNormOn_def, Finset.le_fold_max]; exact Or.inl le_rfl

@[simp]
theorem contDiffCoordNormOn_empty {n : ℕ} (q : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    contDiffCoordNormOn q (∅ : Set (EuclideanSpace ℝ (Fin n))) f = 0 := by
  refine le_antisymm ?_ (contDiffCoordNormOn_nonneg q ∅ f)
  rw [contDiffCoordNormOn_def, Finset.fold_max_le]
  refine ⟨le_rfl, fun k _ ↦ ?_⟩
  rw [Finset.fold_max_le]; exact ⟨le_rfl, fun _ _ ↦ by simp⟩

@[simp]
theorem contDiffCoordNormOn_zero_fun {n : ℕ} (q : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))) :
    contDiffCoordNormOn q D (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
  refine le_antisymm ?_ (contDiffCoordNormOn_nonneg q D 0)
  rw [contDiffCoordNormOn_def, Finset.fold_max_le]
  refine ⟨le_rfl, fun k _ ↦ ?_⟩
  rw [Finset.fold_max_le]
  exact ⟨le_rfl, fun _ _ ↦ Real.sSup_le (by rintro _ ⟨x, _, rfl⟩; simp) le_rfl⟩

theorem contDiffCoordNormOn_const {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : D.Nonempty) (c : ℝ) : contDiffCoordNormOn q D (fun _ ↦ c) = |c| := by
  rw [contDiffCoordNormOn_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.fold_max_le]
    refine ⟨abs_nonneg c, fun k _ ↦ ?_⟩
    rw [Finset.fold_max_le]
    refine ⟨abs_nonneg c, fun idx _ ↦ Real.sSup_le ?_ (abs_nonneg c)⟩
    rintro _ ⟨x, _, rfl⟩
    cases k with
    | zero => simp
    | succ m => dsimp only; rw [iteratedPartialWithin_const_of_ne (Nat.succ_ne_zero m)]; simp
  · obtain ⟨x₀, hx₀⟩ := hD
    rw [Finset.le_fold_max]
    refine Or.inr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le q⟩, ?_⟩
    rw [Finset.le_fold_max]
    exact Or.inr ⟨Fin.elim0, Finset.mem_univ _,
      le_csSup ⟨|c|, by rintro _ ⟨y, _, rfl⟩; simp⟩ ⟨x₀, hx₀, by simp⟩⟩

/-- Upper-bound characterization for `contDiffCoordNormOn`. -/
theorem contDiffCoordNormOn_le_iff {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : IsContDiffBoundedOn q D f) :
    contDiffCoordNormOn q D f ≤ M ↔
      ∀ k ≤ q, ∀ idx : Fin k → Fin n, ∀ x ∈ D, |iteratedPartialWithin D k idx f x| ≤ M := by
  rw [contDiffCoordNormOn_def, Finset.fold_max_le]
  simp only [Finset.fold_max_le]
  refine ⟨fun ⟨_, h⟩ k hk idx x hx ↦ ?_, fun h ↦ ⟨hM, fun k hk ↦ ⟨hM, fun idx _ ↦ ?_⟩⟩⟩
  · obtain ⟨C, hC⟩ := hf.2 k hk idx
    have hb : BddAbove ((fun z ↦ |iteratedPartialWithin D k idx f z|) '' D) :=
      ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact hC z hz⟩
    exact (le_csSup hb ⟨x, hx, rfl⟩).trans
      ((h k (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk⟩)).2 idx (Finset.mem_univ idx))
  · rw [Finset.mem_Icc] at hk
    exact Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h k hk.2 idx x hx) hM

theorem abs_iteratedPartialWithin_le_contDiffCoordNormOn {n q k : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsContDiffBoundedOn q D f) (hk : k ≤ q) (idx : Fin k → Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    |iteratedPartialWithin D k idx f x| ≤ contDiffCoordNormOn q D f :=
  ((contDiffCoordNormOn_le_iff (contDiffCoordNormOn_nonneg q D f) hf).mp le_rfl) k hk idx x hx

theorem abs_apply_le_contDiffCoordNormOn {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsContDiffBoundedOn q D f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    |f x| ≤ contDiffCoordNormOn q D f := by
  simpa using abs_iteratedPartialWithin_le_contDiffCoordNormOn hf (Nat.zero_le q) Fin.elim0 hx

theorem contDiffCoordNormOn_mono_order {n q₁ q₂ : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hq : q₁ ≤ q₂) :
    contDiffCoordNormOn q₁ D f ≤ contDiffCoordNormOn q₂ D f := by
  rw [contDiffCoordNormOn_def, Finset.fold_max_le]
  refine ⟨contDiffCoordNormOn_nonneg q₂ D f, fun k hk ↦ ?_⟩
  rw [Finset.mem_Icc] at hk; rw [contDiffCoordNormOn_def, Finset.le_fold_max]
  exact Or.inr ⟨k, Finset.mem_Icc.mpr ⟨hk.1, hk.2.trans hq⟩, le_rfl⟩

theorem contDiffCoordNormOn_mono_set {n q : ℕ} {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hsub : D₁ ⊆ D₂) (hD₁ : UniqueDiffOn ℝ D₁)
    (hD₂ : UniqueDiffOn ℝ D₂) (hf : IsContDiffBoundedOn q D₂ f) :
    contDiffCoordNormOn q D₁ f ≤ contDiffCoordNormOn q D₂ f := by
  rw [contDiffCoordNormOn_le_iff (contDiffCoordNormOn_nonneg q D₂ f) (hf.mono hsub hD₁ hD₂)]
  intro k hk idx x hx
  rw [iteratedPartialWithin_subset hsub hD₁ hD₂ (hf.1.of_le (by exact_mod_cast hk)) hx]
  exact abs_iteratedPartialWithin_le_contDiffCoordNormOn hf hk idx (hsub hx)

theorem contDiffCoordNormOn_add_le {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsContDiffBoundedOn q D f) (hg : IsContDiffBoundedOn q D g) :
    contDiffCoordNormOn q D (fun x ↦ f x + g x) ≤
      contDiffCoordNormOn q D f + contDiffCoordNormOn q D g := by
  rw [contDiffCoordNormOn_le_iff
    (add_nonneg (contDiffCoordNormOn_nonneg q D f) (contDiffCoordNormOn_nonneg q D g))
    (hf.add hD hg)]
  intro k hk idx x hx
  rw [iteratedPartialWithin_add hD hx ((hf.1.of_le (by exact_mod_cast hk)) x hx)
    ((hg.1.of_le (by exact_mod_cast hk)) x hx)]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_iteratedPartialWithin_le_contDiffCoordNormOn hf hk idx hx)
    (abs_iteratedPartialWithin_le_contDiffCoordNormOn hg hk idx hx))

theorem contDiffCoordNormOn_neg {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    contDiffCoordNormOn q D (fun x ↦ -f x) = contDiffCoordNormOn q D f := by
  rw [contDiffCoordNormOn_def, contDiffCoordNormOn_def]
  refine Finset.fold_congr fun k _ ↦ Finset.fold_congr fun idx _ ↦
    congrArg sSup (Set.image_congr fun x hx ↦ ?_)
  rw [iteratedPartialWithin_neg hD f hx idx, abs_neg]

theorem contDiffCoordNormOn_smul {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ q f D) :
    contDiffCoordNormOn q D (fun x ↦ c * f x) = |c| * contDiffCoordNormOn q D f := by
  rw [contDiffCoordNormOn_def, contDiffCoordNormOn_def,
    ← fold_max_mul_nonneg (Finset.Icc 0 q) (abs_nonneg c)]
  refine Finset.fold_congr fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [← fold_max_mul_nonneg Finset.univ (abs_nonneg c)]
  refine Finset.fold_congr fun idx _ ↦
    sSup_image_smul_nonneg D (abs_nonneg c) _ _ fun x hx ↦ ?_
  rw [iteratedPartialWithin_smul hD c hx ((hf.of_le (by exact_mod_cast hk.2)) x hx), abs_mul]

theorem contDiffCoordNormOn_sub_le {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsContDiffBoundedOn q D f) (hg : IsContDiffBoundedOn q D g) :
    contDiffCoordNormOn q D (fun x ↦ f x - g x) ≤
      contDiffCoordNormOn q D f + contDiffCoordNormOn q D g := by
  simpa [sub_eq_add_neg, contDiffCoordNormOn_neg hD g] using
    contDiffCoordNormOn_add_le hD hf (hg.neg hD)

private lemma euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Pointwise bound of `‖iteratedFDerivWithin ℝ k f D x‖` by `(n : ℝ) ^ k` times a uniform bound on
order-`k` coordinate partial derivatives at `x`. -/
theorem norm_iteratedFDerivWithin_le_pow_mul_of_abs_iteratedPartialWithin_le {n k : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ idx : Fin k → Fin n, |iteratedPartialWithin D k idx f x| ≤ M) :
    ‖iteratedFDerivWithin ℝ k f D x‖ ≤ (n : ℝ) ^ k * M := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  let T := iteratedFDerivWithin ℝ k f D x
  have hv_sum : v = fun r : Fin k ↦ ∑ i : Fin n, v r i • EuclideanSpace.single i (1 : ℝ) :=
    funext fun r ↦ euclideanSpace_eq_sum_single (v r)
  have hT_expand : T v = ∑ idx : Fin k → Fin n,
      (∏ r : Fin k, v r (idx r)) * iteratedPartialWithin D k idx f x := by
    calc
      T v = T.toMultilinearMap (fun r ↦ ∑ i : Fin n, v r i • EuclideanSpace.single i (1 : ℝ)) :=
            congrArg T hv_sum
      _ = ∑ idx : Fin k → Fin n,
            T.toMultilinearMap (fun r ↦ v r (idx r) • EuclideanSpace.single (idx r) (1 : ℝ)) :=
          T.toMultilinearMap.map_sum _
      _ = ∑ idx : Fin k → Fin n,
            (∏ r : Fin k, v r (idx r)) * iteratedPartialWithin D k idx f x := by
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          rw [T.toMultilinearMap.map_smul_univ, smul_eq_mul]; rfl
  rw [Real.norm_eq_abs, hT_expand]
  have hterm : ∀ idx : Fin k → Fin n,
      |(∏ r : Fin k, v r (idx r)) * iteratedPartialWithin D k idx f x| ≤
        M * ∏ r : Fin k, ‖v r‖ := fun idx ↦ by
    rw [abs_mul, Finset.abs_prod]
    have hprod : (∏ r : Fin k, |v r (idx r)|) ≤ ∏ r : Fin k, ‖v r‖ := by
      gcongr with r
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v r) (idx r)
    exact (mul_le_mul hprod (hbound idx) (abs_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (mul_comm _ _)
  calc
    |∑ idx : Fin k → Fin n, (∏ r : Fin k, v r (idx r)) * iteratedPartialWithin D k idx f x|
        ≤ ∑ idx : Fin k → Fin n,
            |(∏ r : Fin k, v r (idx r)) * iteratedPartialWithin D k idx f x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _idx : Fin k → Fin n, (M * ∏ r : Fin k, ‖v r‖) := Finset.sum_le_sum fun idx _ ↦ hterm idx
    _ = (n : ℝ) ^ k * M * ∏ r : Fin k, ‖v r‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun]
          simp only [Fintype.card_fin]; push_cast; ring

/-- Equivalence between operator-norm boundedness `IsContDiffBoundedValOn` and
coordinate-partial boundedness `IsContDiffBoundedOn` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isContDiffBoundedValOn_iff_isContDiffBoundedOn {n q : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsContDiffBoundedValOn q D f ↔ IsContDiffBoundedOn q D f := by
  refine ⟨fun ⟨hcd, hb⟩ ↦ ⟨hcd, fun k hk idx ↦ ?_⟩, fun ⟨hcd, hb⟩ ↦ ⟨hcd, fun k hk ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := hb k hk
    exact ⟨C, fun x hx ↦
      (abs_iteratedPartialWithin_le_norm_iteratedFDerivWithin D k idx f x).trans (hC x hx)⟩
  · classical
    choose C hC using hb k hk
    let M : ℝ := Finset.univ.fold max 0 (fun idx : Fin k → Fin n ↦ max 0 (C idx))
    have hM0 : 0 ≤ M := by rw [Finset.le_fold_max]; exact Or.inl le_rfl
    refine ⟨(n : ℝ) ^ k * M, fun x hx ↦ ?_⟩
    refine norm_iteratedFDerivWithin_le_pow_mul_of_abs_iteratedPartialWithin_le hM0 fun idx ↦ ?_
    refine (hC idx x hx).trans ((le_max_right 0 (C idx)).trans ?_)
    rw [Finset.le_fold_max]; exact Or.inr ⟨idx, Finset.mem_univ _, le_rfl⟩

theorem isContDiffBoundedOn_univ_iff {n q : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsContDiffBoundedOn q Set.univ f ↔ IsContDiffBoundedVal q f :=
  isContDiffBoundedValOn_iff_isContDiffBoundedOn.symm.trans (isContDiffBoundedValOn_univ_iff q f)

theorem contDiffCoordNormOn_le_contDiffBoundedNormOn {n q : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsContDiffBoundedValOn q D f) :
    contDiffCoordNormOn q D f ≤ contDiffBoundedNormOn q D f := by
  rw [contDiffCoordNormOn_le_iff (contDiffBoundedNormOn_nonneg q D f)
    (isContDiffBoundedValOn_iff_isContDiffBoundedOn.mp hf)]
  intro k hk idx x hx
  exact (abs_iteratedPartialWithin_le_norm_iteratedFDerivWithin D k idx f x).trans
    (norm_iteratedFDerivWithin_le_contDiffBoundedNormOn hf hk hx)

theorem contDiffBoundedNormOn_le_mul_contDiffCoordNormOn {n q : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsContDiffBoundedOn q D f) :
    contDiffBoundedNormOn q D f ≤ ((max n 1 : ℕ) : ℝ) ^ q * contDiffCoordNormOn q D f := by
  have hM0 : 0 ≤ ((max n 1 : ℕ) : ℝ) ^ q * contDiffCoordNormOn q D f :=
    mul_nonneg (by positivity) (contDiffCoordNormOn_nonneg q D f)
  rw [contDiffBoundedNormOn_le_iff hM0 (isContDiffBoundedValOn_iff_isContDiffBoundedOn.mpr hf)]
  intro k hk x hx
  have h1 := norm_iteratedFDerivWithin_le_pow_mul_of_abs_iteratedPartialWithin_le
    (contDiffCoordNormOn_nonneg q D f)
    (fun idx ↦ abs_iteratedPartialWithin_le_contDiffCoordNormOn hf hk idx hx)
  have hpow : (n : ℝ) ^ k ≤ ((max n 1 : ℕ) : ℝ) ^ q :=
    (pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast le_max_left n 1) k).trans
      (pow_le_pow_right₀ (by exact_mod_cast le_max_right n 1) hk)
  exact h1.trans (mul_le_mul_of_nonneg_right hpow (contDiffCoordNormOn_nonneg q D f))

theorem contDiffBoundedNormOn_le_pow_mul_contDiffCoordNormOn {n q : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsContDiffBoundedOn q D f) :
    contDiffBoundedNormOn q D f ≤ (n : ℝ) ^ q * contDiffCoordNormOn q D f := by
  have hmax : max n 1 = n := max_eq_left NeZero.one_le
  simpa [hmax] using contDiffBoundedNormOn_le_mul_contDiffCoordNormOn hf

theorem IsContDiffBoundedOn.mul {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsContDiffBoundedOn q D f) (hg : IsContDiffBoundedOn q D g) :
    IsContDiffBoundedOn q D (fun x ↦ f x * g x) := by
  rw [← isContDiffBoundedValOn_iff_isContDiffBoundedOn] at hf hg ⊢
  exact hf.mul hD hg

theorem contDiffCoordNormOn_mul_le_zero {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsContDiffBoundedOn 0 D f)
    (hg : IsContDiffBoundedOn 0 D g) :
    contDiffCoordNormOn 0 D (fun x ↦ f x * g x) ≤
      contDiffCoordNormOn 0 D f * contDiffCoordNormOn 0 D g := by
  have hprod : IsContDiffBoundedOn 0 D (fun x ↦ f x * g x) := by
    refine ⟨hf.1.mul hg.1, fun k hk idx ↦ ?_⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    refine ⟨contDiffCoordNormOn 0 D f * contDiffCoordNormOn 0 D g, fun x hx ↦ ?_⟩
    simpa [abs_mul] using mul_le_mul (abs_apply_le_contDiffCoordNormOn hf hx)
      (abs_apply_le_contDiffCoordNormOn hg hx) (abs_nonneg _) (contDiffCoordNormOn_nonneg 0 D f)
  rw [contDiffCoordNormOn_le_iff
    (mul_nonneg (contDiffCoordNormOn_nonneg 0 D f) (contDiffCoordNormOn_nonneg 0 D g)) hprod]
  intro k hk idx x hx
  obtain rfl : k = 0 := Nat.le_zero.mp hk
  simpa [abs_mul] using mul_le_mul (abs_apply_le_contDiffCoordNormOn hf hx)
    (abs_apply_le_contDiffCoordNormOn hg hx) (abs_nonneg _) (contDiffCoordNormOn_nonneg 0 D f)

theorem contDiffCoordNormOn_mul_le_one {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsContDiffBoundedOn 1 D f) (hg : IsContDiffBoundedOn 1 D g) :
    contDiffCoordNormOn 1 D (fun x ↦ f x * g x) ≤
      2 * contDiffCoordNormOn 1 D f * contDiffCoordNormOn 1 D g := by
  have hfn := contDiffCoordNormOn_nonneg 1 D f
  have hgn := contDiffCoordNormOn_nonneg 1 D g
  rw [contDiffCoordNormOn_le_iff (by positivity) (hf.mul hD hg)]
  intro k hk idx x hx
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simp only [iteratedPartialWithin_zero, abs_mul]
    have h1 := mul_le_mul (abs_apply_le_contDiffCoordNormOn hf hx)
      (abs_apply_le_contDiffCoordNormOn hg hx) (abs_nonneg _) hfn
    nlinarith [mul_nonneg hfn hgn]
  · have hfd : DifferentiableWithinAt ℝ f D x :=
      (hf.1.of_le (by norm_num)).differentiableOn one_ne_zero x hx
    have hgd : DifferentiableWithinAt ℝ g D x :=
      (hg.1.of_le (by norm_num)).differentiableOn one_ne_zero x hx
    have h1 : iteratedPartialWithin D 1 idx (fun y ↦ f y * g y) x =
        f x * iteratedPartialWithin D 1 idx g x + iteratedPartialWithin D 1 idx f x * g x := by
      simp only [iteratedPartialWithin_apply, iteratedFDerivWithin_one_apply (hD x hx)]
      rw [show (fun y ↦ f y * g y) = f * g from rfl, fderivWithin_mul (hD x hx) hfd hgd]
      simp [smul_eq_mul, mul_comm]
    rw [h1]
    have hle := abs_add_le (f x * iteratedPartialWithin D 1 idx g x)
      (iteratedPartialWithin D 1 idx f x * g x)
    simp only [abs_mul] at hle
    have hf0 := abs_apply_le_contDiffCoordNormOn hf hx
    have hg0 := abs_apply_le_contDiffCoordNormOn hg hx
    have hf1 := abs_iteratedPartialWithin_le_contDiffCoordNormOn hf le_rfl idx hx
    have hg1 := abs_iteratedPartialWithin_le_contDiffCoordNormOn hg le_rfl idx hx
    calc
      |f x * iteratedPartialWithin D 1 idx g x + iteratedPartialWithin D 1 idx f x * g x|
          ≤ contDiffCoordNormOn 1 D f * contDiffCoordNormOn 1 D g +
              contDiffCoordNormOn 1 D f * contDiffCoordNormOn 1 D g :=
            hle.trans (add_le_add (mul_le_mul hf0 hg1 (abs_nonneg _) hfn)
              (mul_le_mul hf1 hg0 (abs_nonneg _) hfn))
      _ = 2 * contDiffCoordNormOn 1 D f * contDiffCoordNormOn 1 D g := by ring

theorem contDiffCoordNormOn_mul_le {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffOn ℝ D) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsContDiffBoundedOn q D f) (hg : IsContDiffBoundedOn q D g) :
    contDiffCoordNormOn q D (fun x ↦ f x * g x) ≤
      (2 * ((max n 1 : ℕ) : ℝ) ^ 2) ^ q *
        contDiffCoordNormOn q D f * contDiffCoordNormOn q D g := by
  have h1 := contDiffCoordNormOn_le_contDiffBoundedNormOn
    ((isContDiffBoundedValOn_iff_isContDiffBoundedOn).mpr (hf.mul hD hg))
  have h2 := contDiffBoundedNormOn_mul_le hD
    (isContDiffBoundedValOn_iff_isContDiffBoundedOn.mpr hf)
    (isContDiffBoundedValOn_iff_isContDiffBoundedOn.mpr hg)
  have hf_eq := contDiffBoundedNormOn_le_mul_contDiffCoordNormOn hf
  have hg_eq := contDiffBoundedNormOn_le_mul_contDiffCoordNormOn hg
  have hfn := contDiffBoundedNormOn_nonneg q D f
  have hgn := contDiffBoundedNormOn_nonneg q D g
  have hcf := contDiffCoordNormOn_nonneg q D f
  have hcg := contDiffCoordNormOn_nonneg q D g
  calc
    contDiffCoordNormOn q D (fun x ↦ f x * g x)
        ≤ (2 : ℝ) ^ q * contDiffBoundedNormOn q D f * contDiffBoundedNormOn q D g := h1.trans h2
    _ ≤ (2 : ℝ) ^ q * (((max n 1 : ℕ) : ℝ) ^ q * contDiffCoordNormOn q D f) *
          (((max n 1 : ℕ) : ℝ) ^ q * contDiffCoordNormOn q D g) := by gcongr
    _ = (2 * ((max n 1 : ℕ) : ℝ) ^ 2) ^ q *
          contDiffCoordNormOn q D f * contDiffCoordNormOn q D g := by
        rw [mul_pow, ← pow_mul]; ring

/-- Open ball $\mathfrak{B}^q(f, d, D)$ in the $C_b^q(D)$ coordinate norm. -/
def contDiffBoundedOnBall {n : ℕ} (q : ℕ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (d : ℝ) : Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {g | IsContDiffBoundedOn q D g ∧ contDiffCoordNormOn q D (g - f) < d}

theorem contDiffBoundedOnBall_def {n : ℕ} (q : ℕ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (d : ℝ) :
    contDiffBoundedOnBall q D f d =
      {g | IsContDiffBoundedOn q D g ∧ contDiffCoordNormOn q D (g - f) < d} := by
  rw [contDiffBoundedOnBall]

@[simp]
theorem mem_contDiffBoundedOnBall_iff {n : ℕ} (q : ℕ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) (d : ℝ) :
    g ∈ contDiffBoundedOnBall q D f d ↔
      IsContDiffBoundedOn q D g ∧ contDiffCoordNormOn q D (g - f) < d := by
  rw [contDiffBoundedOnBall_def, Set.mem_ofPred_eq]

theorem self_mem_contDiffBoundedOnBall {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsContDiffBoundedOn q D f) {d : ℝ} (hd : 0 < d) :
    f ∈ contDiffBoundedOnBall q D f d := by
  rw [mem_contDiffBoundedOnBall_iff]; refine ⟨hf, ?_⟩; simpa using hd

theorem contDiffBoundedOnBall_mono_radius {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    contDiffBoundedOnBall q D f d₁ ⊆ contDiffBoundedOnBall q D f d₂ := fun _ ⟨hg, hlt⟩ ↦
  ⟨hg, hlt.trans_le hd⟩

theorem contDiffBoundedOnBall_mono_order {n q₁ q₂ : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hq : q₁ ≤ q₂) (d : ℝ) :
    contDiffBoundedOnBall q₂ D f d ⊆ contDiffBoundedOnBall q₁ D f d := fun _ ⟨hg, hlt⟩ ↦
  ⟨hg.of_le hq, (contDiffCoordNormOn_mono_order hq).trans_lt hlt⟩

theorem contDiffBoundedOnBall_nonempty {n q : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsContDiffBoundedOn q D f) {d : ℝ} (hd : 0 < d) :
    (contDiffBoundedOnBall q D f d).Nonempty :=
  ⟨f, self_mem_contDiffBoundedOnBall hf hd⟩

end BoundedCoordOn

/-! ### 4. Positive and negative zero-axiom witnesses -/

section Witnesses

private lemma norm_iteratedFDeriv_sin_coord_le_one {n : ℕ} (i : Fin n) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sin (y i)) x‖ ≤ 1 := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  have hcomp : (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sin (y i)) = Real.sin ∘ L := rfl
  rw [hcomp, L.iteratedFDeriv_comp_right Real.contDiff_sin x le_top]
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v ↦ ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hsin : ‖iteratedFDeriv ℝ j Real.sin (L x)‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_sin_le_one j (L x)
  have hL : (∏ r : Fin j, ‖L (v r)‖) ≤ ∏ r : Fin j, ‖v r‖ := by
    gcongr with r
    simpa [L] using PiLp.norm_apply_le (v r) i
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul hsin hL (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one)

/-- Positive witness on `Set.univ`: `x ↦ Real.sin (x i)` belongs to `IsContDiffBoundedValOn q`
on `Set.univ`. -/
theorem isContDiffBoundedValOn_univ_sin_coord (n q : ℕ) (i : Fin n) :
    IsContDiffBoundedValOn q Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sin (x i)) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  rw [isContDiffBoundedValOn_univ_iff, isContDiffBoundedVal_iff]
  exact ⟨Real.contDiff_sin.comp L.contDiff, fun j _ ↦
    ⟨1, fun x ↦ norm_iteratedFDeriv_sin_coord_le_one i j x⟩⟩

theorem isContDiffBoundedOn_univ_sin_coord (n q : ℕ) (i : Fin n) :
    IsContDiffBoundedOn q Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sin (x i)) :=
  isContDiffBoundedValOn_iff_isContDiffBoundedOn.mp (isContDiffBoundedValOn_univ_sin_coord n q i)

theorem contDiffCoordNormOn_univ_sin_coord_le_one (n q : ℕ) (i : Fin n) :
    contDiffCoordNormOn q Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sin (x i)) ≤ 1 := by
  have hf := isContDiffBoundedValOn_univ_sin_coord n q i
  refine (contDiffCoordNormOn_le_contDiffBoundedNormOn hf).trans ?_
  rw [contDiffBoundedNormOn_le_iff zero_le_one hf]
  intro j _ x _
  rw [iteratedFDerivWithin_univ]
  exact norm_iteratedFDeriv_sin_coord_le_one i j x

/-- Positive bounded-domain witness: `x ↦ ‖x‖ ^ 2` belongs to `IsContDiffBoundedOn q` on
`Metric.closedBall 0 R` for every `q : ℕ` and `R > 0`. -/
theorem isContDiffBoundedOn_closedBall_norm_sq (n q : ℕ) {R : ℝ} (hR : 0 < R) :
    IsContDiffBoundedOn q (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
      (fun x ↦ ‖x‖ ^ 2) := by
  let D : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_convex (convex_closedBall 0 R)
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self hR)⟩
  have hcd : ContDiff ℝ q (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  rw [← isContDiffBoundedValOn_iff_isContDiffBoundedOn]
  refine ⟨hcd.contDiffOn, fun j hj ↦ ?_⟩
  have hcont : ContinuousOn (fun x ↦ ‖iteratedFDerivWithin ℝ j (fun y ↦ ‖y‖ ^ 2) D x‖) D :=
    (hcd.contDiffOn.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hD).norm
  have hb : BddAbove ((fun x ↦ ‖iteratedFDerivWithin ℝ j (fun y ↦ ‖y‖ ^ 2) D x‖) '' D) :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).image_of_continuousOn hcont).bddAbove
  exact ⟨_, fun x hx ↦ le_csSup hb ⟨x, hx, rfl⟩⟩

/-- Negative witness on `Set.univ`: for `n ≥ 1`, `x ↦ ‖x‖ ^ 2` is not in
`IsContDiffBoundedOn q Set.univ` for any `q : ℕ`. -/
theorem not_isContDiffBoundedOn_univ_norm_sq (n q : ℕ) [NeZero n] :
    ¬ IsContDiffBoundedOn q Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) := by
  intro hf
  obtain ⟨C, hC⟩ := hf.2 0 (Nat.zero_le q) Fin.elim0
  let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (Real.sqrt (max C 0 + 1))
  have hle := hC x (Set.mem_univ x)
  simp only [iteratedPartialWithin_zero] at hle
  have hsq : |‖x‖ ^ 2| = max C 0 + 1 := by
    rw [show ‖x‖ = |Real.sqrt (max C 0 + 1)| by simp [x, PiLp.norm_single], sq_abs,
      abs_of_nonneg (sq_nonneg _), Real.sq_sqrt (by positivity)]
  rw [hsq] at hle
  linarith [le_max_left C 0]

/-- Negative open-ball witness: `contDiffBoundedOnBall q D f d` is empty whenever `d ≤ 0`. -/
theorem not_mem_contDiffBoundedOnBall_of_nonpos {n q : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (f g : EuclideanSpace ℝ (Fin n) → ℝ) {d : ℝ}
    (hd : d ≤ 0) : g ∉ contDiffBoundedOnBall q D f d := by
  intro ⟨_, hlt⟩; linarith [contDiffCoordNormOn_nonneg q D (g - f)]

/-- Negative unbounded witness: `x ↦ ‖x‖ ^ 2` never lies in `contDiffBoundedOnBall q Set.univ`
when `n ≥ 1`. -/
theorem norm_sq_not_mem_contDiffBoundedOnBall_univ (n q : ℕ) [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (d : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ∉ contDiffBoundedOnBall q Set.univ f d :=
  fun ⟨hg, _⟩ ↦ not_isContDiffBoundedOn_univ_norm_sq n q hg

end Witnesses

end ContDiff
