/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Filtered Frobenius Modules, Newton--Hodge Endpoints, and Weak Admissibility

Decreasing Hodge filtrations, `p`-adic Newton endpoints, Tate twists, Tannakian closure, and the
Colmez--Fontaine weak admissibility polygon rule (Fontaine 1994, Colmez--Fontaine 2000).
-/

@[expose] public section

open Matrix

namespace NumberTheory.EulerSystems.AdmissiblePolygonRule
section DecreasingFiltrationOrder
/-- Guarded natural-number subtraction `a - b` certified by `b ≤ a`. -/
def aprSubGuard (a b : ℕ) (h : b ≤ a) : ℕ := (⟨a - b, Nat.add_sub_of_le h⟩ : {k : ℕ // b + k =
  a}).1
/-- Unfolding `aprSubGuard a b h` to `a - b`. -/
@[scoped simp] theorem aprSubGuard_eq (a b : ℕ) (h : b ≤ a) : aprSubGuard a b h = a - b := rfl
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
/-- Predicate asserting that a `ℤ`-indexed family of `K`-subspaces is decreasing. -/
def IsDecFiltration (fil : ℤ → Submodule K V) : Prop := ∀ ⦃i j : ℤ⦄, i ≤ j → fil j ≤ fil i
/-- Predicate asserting that `fil` reaches `⊤` at `a` and `⊥` at `b` on `a ≤ b`. -/
def IsSupportedOn (fil : ℤ → Submodule K V) (a b : ℤ) : Prop := a ≤ b ∧ fil a = ⊤ ∧ fil b = ⊥
/-- Exhaustive separated decreasing filtration predicate on `[a, b]`. -/
def IsBoundedFiltration (fil : ℤ → Submodule K V) (a b : ℤ) : Prop := IsDecFiltration fil ∧
  IsSupportedOn fil a b
private theorem isDecFiltration_eq_top_of_le {fil : ℤ → Submodule K V} (hdec : IsDecFiltration fil)
  {a i : ℤ} (htop : fil a = ⊤) (hia : i ≤ a) : fil i = ⊤ := top_unique (htop ▸ hdec hia)
private theorem isDecFiltration_eq_bot_of_ge {fil : ℤ → Submodule K V} (hdec : IsDecFiltration fil)
  {b i : ℤ} (hbot : fil b = ⊥) (hbi : b ≤ i) : fil i = ⊥ := bot_unique (hbot ▸ hdec hbi)
private theorem isBoundedFiltration_widen {fil : ℤ → Submodule K V} {a b a' b' : ℤ} (hbnd :
  IsBoundedFiltration fil a b) (ha : a' ≤ a) (hb : b ≤ b') : IsBoundedFiltration fil a' b' :=
  ⟨hbnd.1, le_trans ha (le_trans hbnd.2.1 hb), isDecFiltration_eq_top_of_le hbnd.1 hbnd.2.2.1 ha,
  isDecFiltration_eq_bot_of_ge hbnd.1 hbnd.2.2.2 hb⟩
/-- Induced decreasing filtration `i ↦ (fil i).comap W.subtype` on `W ≤ V`. -/
def subspaceFiltration (W : Submodule K V) (fil : ℤ → Submodule K V) : ℤ → Submodule K ↥W := fun i
  ↦ (fil i).comap W.subtype
/-- Strict quotient decreasing filtration `i ↦ (fil i).map W.mkQ` on `V ⧸ W`. -/
def quotientFiltration (W : Submodule K V) (fil : ℤ → Submodule K V) : ℤ → Submodule K (V ⧸ W) :=
  fun i ↦ (fil i).map W.mkQ
/-- Induced `subspaceFiltration W fil` preserves `IsBoundedFiltration` on `[a, b]`. -/
theorem subspaceFiltration_isBounded (W : Submodule K V) {fil : ℤ → Submodule K V} {a b : ℤ} (hbnd
  : IsBoundedFiltration fil a b) : IsBoundedFiltration (subspaceFiltration W fil) a b := ⟨fun _ _
  hij ↦ Submodule.comap_mono (hbnd.1 hij), hbnd.2.1,
    by simp [subspaceFiltration, hbnd.2.2.1], by simp [subspaceFiltration, hbnd.2.2.2]⟩
/-- Induced `quotientFiltration W fil` preserves `IsBoundedFiltration` on `[a, b]`. -/
theorem quotientFiltration_isBounded (W : Submodule K V) {fil : ℤ → Submodule K V} {a b : ℤ} (hbnd
  : IsBoundedFiltration fil a b) : IsBoundedFiltration (quotientFiltration W fil) a b := ⟨fun _ _
  hij ↦ Submodule.map_mono (hbnd.1 hij), hbnd.2.1,
    Submodule.ext fun _ ↦ by simp [quotientFiltration, hbnd.2.2.1],
    by simp [quotientFiltration, hbnd.2.2.2]⟩
private theorem isBoundedFiltration_shift {fil : ℤ → Submodule K V} {a b : ℤ} (hbnd :
  IsBoundedFiltration fil a b) (r : ℤ) : IsBoundedFiltration (fun i ↦ fil (i + r)) (a - r) (b - r)
  :=
  ⟨fun _ _ hij ↦ hbnd.1 (by omega), sub_le_sub_right hbnd.2.1 r,
    (congrArg fil (sub_add_cancel a r)).trans hbnd.2.2.1,
    (congrArg fil (sub_add_cancel b r)).trans hbnd.2.2.2⟩
private theorem finrank_eq_zero_of_eq_cutoff {fil : ℤ → Submodule K V} {a : ℤ} (hbnd :
  IsBoundedFiltration fil a a) : Module.finrank K V = 0 := by
  have _ : Subsingleton V := subsingleton_of_forall_eq 0 fun _ ↦ (Submodule.mem_bot K).mp
    (hbnd.2.2.2 ▸ hbnd.2.2.1 ▸ Submodule.mem_top)
  exact Module.finrank_zero_of_subsingleton
private theorem finrank_subspaceFiltration_eq_inf (W : Submodule K V) (fil : ℤ → Submodule K V) (i
  : ℤ) : Module.finrank K ↥(subspaceFiltration W fil i) = Module.finrank K ↥(W ⊓ fil i) := by
  have himg : (subspaceFiltration W fil i).map W.subtype = W ⊓ fil i := by rw [subspaceFiltration,
    Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
  exact himg ▸ ((subspaceFiltration W fil i).equivMapOfInjective W.subtype
    (Submodule.injective_subtype W)).finrank_eq
end DecreasingFiltrationOrder
section DecreasingFiltrationDim
private theorem sum_ico_int_succ_right {M : Type*} [AddCommMonoid M] (f : ℤ → M) {a b : ℤ} (hab : a
  ≤ b) : ∑ i ∈ Finset.Ico a (b + 1), f i = (∑ i ∈ Finset.Ico a b, f i) + f b := by
  rw [show Finset.Ico a (b + 1) = insert b (Finset.Ico a b) by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega, Finset.sum_insert (by simp), add_comm]
private theorem sum_ico_int_sub {G : Type*} [AddCommGroup G] (g : ℤ → G) {a b : ℤ} (hab : a ≤ b) :
  ∑ i ∈ Finset.Ico a b, (g i - g (i + 1)) = g a - g b := by
  suffices h : ∀ k : ℕ, ∑ i ∈ Finset.Ico a (a + (k : ℤ)), (g i - g (i + 1)) =
      g a - g (a + (k : ℤ)) by
    have htel := h (b - a).toNat
    rwa [show a + ((b - a).toNat : ℤ) = b by omega] at htel
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
    rw [show a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 by omega,
      sum_ico_int_succ_right _ (by omega : a ≤ a + (n : ℤ)), ih, sub_add_sub_cancel]
private theorem sum_ico_int_shift {M : Type*} [AddCommMonoid M] (f : ℤ → M) (a b r : ℤ) : ∑ i ∈
  Finset.Ico a b, f (i + r) = ∑ j ∈ Finset.Ico (a + r) (b + r), f j := Finset.sum_bij (fun i _ ↦ i
  + r)
    (fun _ hi ↦ Finset.mem_Ico.mpr ⟨by linarith [(Finset.mem_Ico.mp hi).1],
      by linarith [(Finset.mem_Ico.mp hi).2]⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - r, Finset.mem_Ico.mpr ⟨by linarith [(Finset.mem_Ico.mp hj).1],
      by linarith [(Finset.mem_Ico.mp hj).2]⟩, by ring⟩) fun _ _ ↦ rfl
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
/-- Graded step dimension `dim_K (fil i / (fil i ⊓ fil (i + 1)))` guarded by `aprSubGuard`. -/
noncomputable def gradedStepDim (fil : ℤ → Submodule K V) (i : ℤ) : ℕ := aprSubGuard
  (Module.finrank K ↥(fil i)) (Module.finrank K ↥(fil i ⊓ fil (i + 1))) (Submodule.finrank_mono
  inf_le_left)
/-- Decreasing-filtration step dimension `finrank (fil i) - finrank (fil (i + 1))`. -/
theorem gradedStepDim_of_isDec {fil : ℤ → Submodule K V} (hdec : IsDecFiltration fil) (i : ℤ) :
  gradedStepDim fil i = aprSubGuard (Module.finrank K ↥(fil i)) (Module.finrank K ↥(fil (i + 1)))
  (Submodule.finrank_mono (hdec (Int.le_add_one le_rfl))) := by
  simp only [gradedStepDim, aprSubGuard_eq]
  rw [inf_of_le_right (hdec (Int.le_add_one le_rfl))]
private theorem gradedStepDim_sub_eq {fil : ℤ → Submodule K V} (hdec : IsDecFiltration fil) (i : ℤ)
  : (gradedStepDim fil i : ℤ) = (Module.finrank K ↥(fil i) : ℤ) - (Module.finrank K ↥(fil (i + 1))
  : ℤ) := by
  have h : gradedStepDim fil i + Module.finrank K ↥(fil (i + 1)) = Module.finrank K ↥(fil i) := by
    rw [gradedStepDim_of_isDec hdec i, aprSubGuard_eq]
    exact Nat.sub_add_cancel (Submodule.finrank_mono (hdec (Int.le_add_one le_rfl)))
  omega
/-- Total graded dimension identity `∑_{i ∈ Ico a b} dim_K gr^i(V) = dim_K V`. -/
theorem sum_gradedStepDim_eq_finrank {fil : ℤ → Submodule K V} {a b : ℤ} (hbnd :
  IsBoundedFiltration fil a b) : ∑ i ∈ Finset.Ico a b, gradedStepDim fil i = Module.finrank K V :=
  by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ ↦ gradedStepDim_sub_eq hbnd.1 i, sum_ico_int_sub _
    hbnd.2.1, hbnd.2.2.1, hbnd.2.2.2, finrank_top, finrank_bot, Nat.cast_zero, sub_zero]
/-- Hodge polygon endpoint `t_H(fil, a, b) = ∑_{i ∈ Ico a b} i · dim_K gr^i(V)`. -/
noncomputable def hodgeEndpoint (fil : ℤ → Submodule K V) (a b : ℤ) : ℤ := ∑ i ∈ Finset.Ico a b, i
  * (gradedStepDim fil i : ℤ)
/-- Invariance of `hodgeEndpoint fil a b` under widening `[a, b]` to `[a', b']`. -/
theorem hodgeEndpoint_window_invariant {fil : ℤ → Submodule K V} {a b a' b' : ℤ} (hbnd :
  IsBoundedFiltration fil a b) (ha : a' ≤ a) (hb : b ≤ b') : hodgeEndpoint fil a' b' =
  hodgeEndpoint fil a b := by
  refine (Finset.sum_subset (Finset.Ico_subset_Ico ha hb) fun x hx hnot ↦ ?_).symm
  rw [Finset.mem_Ico] at hx hnot
  push Not at hnot
  rw [gradedStepDim_of_isDec hbnd.1 x, aprSubGuard_eq]
  by_cases hxa : x < a
  · rw [isDecFiltration_eq_top_of_le hbnd.1 hbnd.2.2.1 (le_of_lt hxa),
      isDecFiltration_eq_top_of_le hbnd.1 hbnd.2.2.1 (by omega), tsub_self, Nat.cast_zero, mul_zero]
  · rw [isDecFiltration_eq_bot_of_ge hbnd.1 hbnd.2.2.2 (hnot (not_lt.mp hxa)),
      isDecFiltration_eq_bot_of_ge hbnd.1 hbnd.2.2.2 (by omega), tsub_self, Nat.cast_zero, mul_zero]
private theorem hodgeEndpoint_eq_add_sum_finrank {fil : ℤ → Submodule K V} {a b : ℤ} (hbnd :
  IsBoundedFiltration fil a b) : hodgeEndpoint fil a b = a * (Module.finrank K V : ℤ) + ∑ i ∈
  Finset.Ico (a + 1) b, (Module.finrank K ↥(fil i) : ℤ) := by
  by_cases hab_eq : a = b
  · subst hab_eq
    rw [hodgeEndpoint, Finset.Ico_self, Finset.sum_empty, finrank_eq_zero_of_eq_cutoff hbnd,
      Nat.cast_zero, mul_zero, zero_add, Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  · let f : ℤ → ℤ := fun i ↦ (Module.finrank K ↥(fil i) : ℤ)
    have hsplit : hodgeEndpoint fil a b = (∑ i ∈ Finset.Ico a b, (i * f i - (i + 1) * f (i + 1))) +
      ∑ i ∈ Finset.Ico a b, f (i + 1) := by
      rw [hodgeEndpoint, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [gradedStepDim_sub_eq hbnd.1 i]
      dsimp [f]
      ring
    rw [hsplit, sum_ico_int_sub (fun i ↦ i * f i) hbnd.2.1, sum_ico_int_shift f a b 1,
      sum_ico_int_succ_right f (lt_of_le_of_ne hbnd.2.1 hab_eq)]
    dsimp [f]
    rw [hbnd.2.2.1, hbnd.2.2.2, finrank_top, finrank_bot, Nat.cast_zero]
    ring
/-- Lower Hodge endpoint bound `a · dim_K V ≤ t_H(fil, a, b)`. -/
theorem hodgeEndpoint_ge_low_mul_finrank {fil : ℤ → Submodule K V} {a b : ℤ} (hbnd :
  IsBoundedFiltration fil a b) : a * (Module.finrank K V : ℤ) ≤ hodgeEndpoint fil a b := by
  rw [hodgeEndpoint_eq_add_sum_finrank hbnd]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.Ico (a + 1) b) ↦ Nat.cast_nonneg (α := ℤ)
    (Module.finrank K ↥(fil i))]
/-- Upper Hodge endpoint bound `t_H(fil, a, b) ≤ (b - 1) · dim_K V`. -/
theorem hodgeEndpoint_le_high_sub_one_mul_finrank {fil : ℤ → Submodule K V} {a b : ℤ} (hbnd :
  IsBoundedFiltration fil a b) : hodgeEndpoint fil a b ≤ (b - 1) * (Module.finrank K V : ℤ) := by
  by_cases hab : a = b
  · subst hab
    simp [hodgeEndpoint, finrank_eq_zero_of_eq_cutoff hbnd]
  · rw [← sum_gradedStepDim_eq_finrank hbnd, Nat.cast_sum, Finset.mul_sum, hodgeEndpoint]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (Int.le_sub_one_of_lt
      (Finset.mem_Ico.mp hi).2) (Nat.cast_nonneg _)
/-- Modular Grassmannian step-dimension bound `dim gr^i(W) ≤ dim gr^i(V)`. -/
theorem gradedStepDim_subspace_le (W : Submodule K V) {fil : ℤ → Submodule K V} (hdec :
  IsDecFiltration fil) (i : ℤ) : gradedStepDim (subspaceFiltration W fil) i ≤ gradedStepDim fil i
  := by
  have hdecW : IsDecFiltration (subspaceFiltration W fil) := fun _ _ hij ↦ Submodule.comap_mono
    (hdec hij)
  rw [gradedStepDim_of_isDec hdecW i, gradedStepDim_of_isDec hdec i]
  simp only [aprSubGuard_eq, finrank_subspaceFiltration_eq_inf]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ fil i) (fil (i + 1))
  have hsup := Submodule.finrank_mono (sup_le inf_le_right (hdec (Int.le_add_one le_rfl)) : (W ⊓
    fil i) ⊔ fil (i + 1) ≤ fil i)
  rw [inf_assoc, inf_of_le_right (hdec (Int.le_add_one le_rfl))] at hmod
  omega
private theorem subspace_add_quotient_finrank (W : Submodule K V) (fil : ℤ → Submodule K V) (i : ℤ)
  : Module.finrank K ↥(subspaceFiltration W fil i) + Module.finrank K ↥(quotientFiltration W fil i)
  = Module.finrank K ↥(fil i) := by
  let f : ↥(fil i) →ₗ[K] V ⧸ W := W.mkQ.comp (fil i).subtype
  have hrng : LinearMap.range f = quotientFiltration W fil i :=
    Submodule.ext fun _ ↦ by simp [f, quotientFiltration]
  have himg : (LinearMap.ker f).map (fil i).subtype = W ⊓ fil i := Submodule.ext fun v ↦ by
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_inf]
    exact ⟨fun ⟨⟨x, hx⟩, hxW, hxv⟩ ↦ hxv ▸ ⟨hxW, hx⟩, fun ⟨hvW, hvi⟩ ↦ ⟨⟨v, hvi⟩, hvW, rfl⟩⟩
  have hker : Module.finrank K ↥(LinearMap.ker f) = Module.finrank K ↥(W ⊓ fil i) := himg ▸
    ((LinearMap.ker f).equivMapOfInjective (fil i).subtype (Submodule.injective_subtype (fil
    i))).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrng, hker, ← finrank_subspaceFiltration_eq_inf] at hrn
  omega
/-- Exact Hodge endpoint additivity `t_H(W) + t_H(V ⧸ W) = t_H(V)` along a short exact sequence. -/
theorem hodgeEndpoint_subspace_add_quotient (W : Submodule K V) {fil : ℤ → Submodule K V} {a b : ℤ}
  (hbnd : IsBoundedFiltration fil a b) : hodgeEndpoint (subspaceFiltration W fil) a b +
  hodgeEndpoint (quotientFiltration W fil) a b = hodgeEndpoint fil a b := by
  rw [hodgeEndpoint_eq_add_sum_finrank (subspaceFiltration_isBounded W hbnd),
    hodgeEndpoint_eq_add_sum_finrank (quotientFiltration_isBounded W hbnd),
    hodgeEndpoint_eq_add_sum_finrank hbnd]
  have hnat : Module.finrank K ↥W + Module.finrank K (V ⧸ W) = Module.finrank K V := (add_comm _
    _).trans (Submodule.finrank_quotient_add_finrank W)
  have htot : a * (Module.finrank K ↥W : ℤ) + a * (Module.finrank K (V ⧸ W) : ℤ) = a *
    (Module.finrank K V : ℤ) :=
    (mul_add a _ _).symm.trans (congrArg (a * ·) (by exact_mod_cast hnat))
  have hsteps : (∑ i ∈ Finset.Ico (a + 1) b, (Module.finrank K ↥(subspaceFiltration W fil i) : ℤ))
    + (∑ i ∈ Finset.Ico (a + 1) b, (Module.finrank K ↥(quotientFiltration W fil i) : ℤ)) = ∑ i ∈
    Finset.Ico (a + 1) b, (Module.finrank K ↥(fil i) : ℤ) := Finset.sum_add_distrib.symm.trans
      (Finset.sum_congr rfl fun i _ ↦ by exact_mod_cast subspace_add_quotient_finrank W fil i)
  linarith
private theorem hodgeEndpoint_shift_fil {fil : ℤ → Submodule K V} {a b : ℤ} (hbnd :
  IsBoundedFiltration fil a b) (r : ℤ) : hodgeEndpoint (fun i ↦ fil (i + r)) (a - r) (b - r) =
  hodgeEndpoint fil a b - r * (Module.finrank K V : ℤ) := by
  rw [hodgeEndpoint_eq_add_sum_finrank (isBoundedFiltration_shift hbnd r),
    hodgeEndpoint_eq_add_sum_finrank hbnd, sum_ico_int_shift (fun j ↦ (Module.finrank K ↥(fil j) :
    ℤ)) (a - r + 1) (b - r) r,
    show a - r + 1 + r = a + 1 by ring, sub_add_cancel]
  ring
end DecreasingFiltrationDim
/-- Concrete rank-`d` filtered `φ`-module over a field `K` on `Fin d → K`. -/
structure FilteredPhiModule (K : Type*) [Field K] (d : ℕ) where
  /-- Matrix representing the `K`-linear Frobenius operator on `Fin d → K`. -/
  frobMat : Matrix (Fin d) (Fin d) K
  /-- Exhaustive separated decreasing Hodge filtration on `Fin d → K`. -/
  fil : ℤ → Submodule K (Fin d → K)
  /-- Lower integer cutoff index at which `fil` reaches `⊤`. -/
  lowWt : ℤ
  /-- Upper integer cutoff index at which `fil` reaches `⊥`. -/
  highWt : ℤ
section FilteredPhiGeneral
variable {K : Type*} [Field K] {d : ℕ}
/-- Canonical `K`-linear Frobenius endomorphism `Matrix.toLin' M.frobMat` on `Fin d → K`. -/
def frobLin (M : FilteredPhiModule K d) : (Fin d → K) →ₗ[K] (Fin d → K) := Matrix.toLin' M.frobMat
/-- Evaluation of `frobLin M` agrees with `M.frobMat.mulVec`. -/
@[scoped simp] theorem frobLin_apply (M : FilteredPhiModule K d) (v : Fin d → K) : frobLin M v =
  M.frobMat.mulVec v := rfl
/-- Well-formedness predicate: bounded decreasing filtration on `[lowWt, highWt]` and `det ≠ 0`. -/
def IsWellFormedFilteredPhi (M : FilteredPhiModule K d) : Prop := IsBoundedFiltration M.fil M.lowWt
  M.highWt ∧ M.frobMat.det ≠ 0
/-- Ambient Hodge polygon endpoint `t_H(M)` computed on `[M.lowWt, M.highWt]`. -/
noncomputable def modHodgeEndpoint (M : FilteredPhiModule K d) : ℤ := hodgeEndpoint M.fil M.lowWt
  M.highWt
/-- Bounds `M.lowWt · d ≤ t_H(M) ≤ (M.highWt - 1) · d` for a well-formed filtered `φ`-module. -/
theorem modHodgeEndpoint_bounds (M : FilteredPhiModule K d) (hwf : IsWellFormedFilteredPhi M) :
  M.lowWt * (d : ℤ) ≤ modHodgeEndpoint M ∧ modHodgeEndpoint M ≤ (M.highWt - 1) * (d : ℤ) := by
  have h1 := hodgeEndpoint_ge_low_mul_finrank hwf.1
  have h2 := hodgeEndpoint_le_high_sub_one_mul_finrank hwf.1
  rw [Module.finrank_fin_fun K] at h1 h2
  exact ⟨h1, h2⟩
/-- Predicate asserting that `W ≤ (Fin d → K)` is invariant under `M.frobMat`. -/
def IsPhiStable (M : FilteredPhiModule K d) (W : Submodule K (Fin d → K)) : Prop := ∀ v ∈ W,
  M.frobMat.mulVec v ∈ W
private theorem isPhiStable_bot (M : FilteredPhiModule K d) : IsPhiStable M ⊥ := fun _ hv ↦ by
  rw [Submodule.mem_bot] at hv ⊢
  rw [hv, Matrix.mulVec_zero]
private theorem isPhiStable_top (M : FilteredPhiModule K d) : IsPhiStable M ⊤ := fun _ _ ↦
  Submodule.mem_top
/-- Factorization `M.frobMat.det = det(φ|_W) · det(φ_{V/W})` for a `φ`-stable `W`. -/
theorem frob_det_eq_restrict_mul_quotient (M : FilteredPhiModule K d) {W : Submodule K (Fin d → K)}
  (hW : IsPhiStable M W) : M.frobMat.det = LinearMap.det ((frobLin M).restrict hW) * LinearMap.det
  (W.mapQ W (frobLin M) fun _ hx ↦ hW _ hx) := (LinearMap.det_toLin' M.frobMat).symm.trans
  (LinearMap.det_eq_det_mul_det W (frobLin M) fun _ hx ↦ hW _ hx)
/-- Subspace Hodge polygon endpoint `t_H(W)` on `[M.lowWt, M.highWt]`. -/
noncomputable def subspaceHodgeEndpoint (M : FilteredPhiModule K d) (W : Submodule K (Fin d → K)) :
  ℤ := hodgeEndpoint (subspaceFiltration W M.fil) M.lowWt M.highWt
/-- Quotient Hodge polygon endpoint `t_H(D ⧸ W)` on `[M.lowWt, M.highWt]`. -/
noncomputable def quotientHodgeEndpoint (M : FilteredPhiModule K d) (W : Submodule K (Fin d → K)) :
  ℤ := hodgeEndpoint (quotientFiltration W M.fil) M.lowWt M.highWt
private theorem subspaceHodge_on_window (M : FilteredPhiModule K d) (hbnd : IsBoundedFiltration
  M.fil M.lowWt M.highWt) (W : Submodule K (Fin d → K)) {a b : ℤ} (ha : a ≤ M.lowWt) (hb : M.highWt
  ≤ b) : subspaceHodgeEndpoint M W = a * (Module.finrank K ↥W : ℤ) + ∑ i ∈ Finset.Ico (a + 1) b,
  (Module.finrank K ↥(W ⊓ M.fil i) : ℤ) := by
  have hbW := subspaceFiltration_isBounded W hbnd
  rw [subspaceHodgeEndpoint, ← hodgeEndpoint_window_invariant hbW ha hb,
    hodgeEndpoint_eq_add_sum_finrank (isBoundedFiltration_widen hbW ha hb)]
  simp only [finrank_subspaceFiltration_eq_inf]
private theorem subspaceHodgeEndpoint_bot (M : FilteredPhiModule K d) (hbnd : IsBoundedFiltration
  M.fil M.lowWt M.highWt) : subspaceHodgeEndpoint M ⊥ = 0 := by
  rw [subspaceHodge_on_window M hbnd ⊥ le_rfl le_rfl, finrank_bot, Nat.cast_zero, mul_zero,
    zero_add]
  exact Finset.sum_eq_zero fun _ _ ↦ by rw [bot_inf_eq, finrank_bot, Nat.cast_zero]
private theorem subspaceHodgeEndpoint_top (M : FilteredPhiModule K d) (hbnd : IsBoundedFiltration
  M.fil M.lowWt M.highWt) : subspaceHodgeEndpoint M ⊤ = modHodgeEndpoint M := by
  rw [subspaceHodge_on_window M hbnd ⊤ le_rfl le_rfl, modHodgeEndpoint,
    hodgeEndpoint_eq_add_sum_finrank hbnd, finrank_top]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [top_inf_eq])
/-- Exact short-exact-sequence Hodge additivity `t_H(W) + t_H(D ⧸ W) = t_H(D)`. -/
theorem subspace_add_quotient_hodgeEndpoint (M : FilteredPhiModule K d) (hbnd : IsBoundedFiltration
  M.fil M.lowWt M.highWt) (W : Submodule K (Fin d → K)) : subspaceHodgeEndpoint M W +
  quotientHodgeEndpoint M W = modHodgeEndpoint M := hodgeEndpoint_subspace_add_quotient W hbnd
end FilteredPhiGeneral
section NewtonAndTateTwist
variable (p : ℕ) [Fact p.Prime] {d : ℕ}
/-- Guarded `p`-adic valuation `v_p(q)` of a nonzero rational `q ≠ 0` at a prime `p`. -/
noncomputable def aprPadicVal (q : ℚ) (hq : q ≠ 0) : ℤ :=
  (⟨padicValRat p (Units.mk0 q hq).val, by
    have _ : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    omega⟩ : {z : ℤ // z + (p : ℤ) ≠ z}).1
/-- Unfolding `aprPadicVal p q hq` to `padicValRat p q`. -/
@[scoped simp] theorem aprPadicVal_eq (q : ℚ) (hq : q ≠ 0) : aprPadicVal p q hq = padicValRat p q
  := rfl
/-- Guarded `p`-adic Newton valuation endpoint `v_p(det A)` of an invertible rational matrix `A`. -/
noncomputable def matNewtonVal (A : Matrix (Fin d) (Fin d) ℚ) (hdet : A.det ≠ 0) : ℤ := aprPadicVal
  p A.det hdet
/-- Unfolding `matNewtonVal p A hdet` to `padicValRat p A.det`. -/
@[scoped simp] theorem matNewtonVal_eq (A : Matrix (Fin d) (Fin d) ℚ) (hdet : A.det ≠ 0) :
  matNewtonVal p A hdet = padicValRat p A.det := rfl
/-- Newton valuation endpoint `t_N(M) = v_p(det M.frobMat)` of a rational filtered `φ`-module. -/
noncomputable def newtonValEndpoint (M : FilteredPhiModule ℚ d) (hdet : M.frobMat.det ≠ 0) : ℤ :=
  matNewtonVal p M.frobMat hdet
/-- Unfolding `newtonValEndpoint p M hdet` to `padicValRat p M.frobMat.det`. -/
@[scoped simp] theorem newtonValEndpoint_eq (M : FilteredPhiModule ℚ d) (hdet : M.frobMat.det ≠ 0)
  : newtonValEndpoint p M hdet = padicValRat p M.frobMat.det := rfl
/-- Multiplicativity `t_N(A · B) = t_N(A) + t_N(B)` of the `p`-adic matrix Newton endpoint. -/
theorem matNewtonVal_mul (A B : Matrix (Fin d) (Fin d) ℚ) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
  matNewtonVal p (A * B) ((Matrix.det_mul A B).symm ▸ mul_ne_zero hA hB) = matNewtonVal p A hA +
  matNewtonVal p B hB := (congrArg (padicValRat p) (Matrix.det_mul A B)).trans (padicValRat.mul hA
  hB)
/-- Similarity invariance `t_N(P · A · P⁻¹) = t_N(A)` under `IsUnit P.det`. -/
theorem matNewtonVal_conj (P A : Matrix (Fin d) (Fin d) ℚ) (hP : IsUnit P.det) (hA : A.det ≠ 0) :
    matNewtonVal p (P * A * P⁻¹) (by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_ne_zero (mul_ne_zero hP.ne_zero hA) (inv_ne_zero hP.ne_zero)) =
      matNewtonVal p A hA := by
  simp only [matNewtonVal_eq, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    mul_right_comm, mul_inv_cancel₀ hP.ne_zero, one_mul]
/-- Block-upper-triangular Newton endpoint additivity `t_N([[A, B], [0, D]]) = t_N(A) + t_N(D)`. -/
theorem matNewtonVal_blockUpper {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℚ) (B : Matrix (Fin d₁)
  (Fin d₂) ℚ) (D : Matrix (Fin d₂) (Fin d₂) ℚ) (hA : A.det ≠ 0) (hD : D.det ≠ 0) :
    matNewtonVal p (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B 0 D)) (by
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
      exact mul_ne_zero hA hD) = matNewtonVal p A hA + matNewtonVal p D hD := by
  simp only [matNewtonVal_eq, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
  exact padicValRat.mul hA hD
/-- Subspace Newton valuation endpoint `t_N(W) = v_p(det(φ|_W))` on a `φ`-stable `W`. -/
noncomputable def subspaceNewtonEndpoint (M : FilteredPhiModule ℚ d) (hdet : M.frobMat.det ≠ 0) (W
  : Submodule ℚ (Fin d → ℚ)) (hW : IsPhiStable M W) : ℤ := aprPadicVal p (LinearMap.det ((frobLin
  M).restrict hW)) (left_ne_zero_of_mul (frob_det_eq_restrict_mul_quotient M hW ▸ hdet))
/-- Quotient Newton valuation endpoint `t_N(D ⧸ W) = v_p(det(φ_{D/W}))` for a `φ`-stable `W`. -/
noncomputable def quotientNewtonEndpoint (M : FilteredPhiModule ℚ d) (hdet : M.frobMat.det ≠ 0) (W
  : Submodule ℚ (Fin d → ℚ)) (hW : IsPhiStable M W) : ℤ := aprPadicVal p (LinearMap.det (W.mapQ W
  (frobLin M) fun _ hx ↦ hW _ hx)) (right_ne_zero_of_mul (frob_det_eq_restrict_mul_quotient M hW ▸
  hdet))
private theorem subspaceNewtonEndpoint_bot (M : FilteredPhiModule ℚ d) (hdet : M.frobMat.det ≠ 0) :
  subspaceNewtonEndpoint p M hdet ⊥ (isPhiStable_bot M) = 0 := by
  simp only [subspaceNewtonEndpoint, aprPadicVal_eq]
  rw [LinearMap.det_eq_one_of_subsingleton, padicValRat.one]
private theorem subspaceNewtonEndpoint_top (M : FilteredPhiModule ℚ d) (hdet : M.frobMat.det ≠ 0) :
  subspaceNewtonEndpoint p M hdet ⊤ (isPhiStable_top M) = newtonValEndpoint p M hdet := by
  have hfac := frob_det_eq_restrict_mul_quotient M (isPhiStable_top M)
  rw [@LinearMap.det_eq_one_of_subsingleton _ _ _ _ _ (Submodule.Quotient.subsingleton_iff.mpr
    rfl), mul_one] at hfac
  simp only [subspaceNewtonEndpoint, newtonValEndpoint_eq, aprPadicVal_eq, ← hfac]
/-- Exact short-exact-sequence Newton additivity `t_N(W) + t_N(D ⧸ W) = t_N(D)`. -/
theorem subspace_add_quotient_newtonEndpoint (M : FilteredPhiModule ℚ d) (hdet : M.frobMat.det ≠ 0)
  (W : Submodule ℚ (Fin d → ℚ)) (hW : IsPhiStable M W) : subspaceNewtonEndpoint p M hdet W hW +
  quotientNewtonEndpoint p M hdet W hW = newtonValEndpoint p M hdet := by
  simp only [subspaceNewtonEndpoint, quotientNewtonEndpoint, newtonValEndpoint_eq, aprPadicVal_eq]
  rw [← padicValRat.mul (left_ne_zero_of_mul (frob_det_eq_restrict_mul_quotient M hW ▸ hdet))
    (right_ne_zero_of_mul (frob_det_eq_restrict_mul_quotient M hW ▸ hdet)), ←
    frob_det_eq_restrict_mul_quotient M hW]
/-- Ambient Newton--Hodge polygon defect `Δ_NH(M) = t_N(M) - t_H(M)`. -/
noncomputable def newtonHodgeDefect (M : FilteredPhiModule ℚ d) (hdet : M.frobMat.det ≠ 0) : ℤ :=
  newtonValEndpoint p M hdet - modHodgeEndpoint M
/-- Rational prime-power Frobenius scaling unit `(p : ℚ) ^ (-r)` guarded by `[Fact p.Prime]`. -/
def tateScaleUnit (r : ℤ) : ℚˣ := (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (Fact.out :
  p.Prime).ne_zero)) ^ (-r)
/-- Tate twist `M(r)` scaling Frobenius by `p ^ (-r)` and shifting `Fil^i(M(r)) = Fil^{i + r} M`. -/
def tateTwist (M : FilteredPhiModule ℚ d) (r : ℤ) : FilteredPhiModule ℚ d := ⟨(tateScaleUnit p
  r).val • M.frobMat, fun i ↦ M.fil (i + r), M.lowWt - r, M.highWt - r⟩
private theorem tateTwist_det (M : FilteredPhiModule ℚ d) (r : ℤ) : (tateTwist p M r).frobMat.det =
  ((tateScaleUnit p r).val ^ d) * M.frobMat.det := by
  simp [tateTwist, Fintype.card_fin]
/-- Tate twisting preserves `IsWellFormedFilteredPhi`. -/
theorem tateTwist_isWellFormed (M : FilteredPhiModule ℚ d) (hwf : IsWellFormedFilteredPhi M) (r :
  ℤ) : IsWellFormedFilteredPhi (tateTwist p M r) := ⟨isBoundedFiltration_shift hwf.1 r,
  (tateTwist_det p M r).symm ▸ mul_ne_zero (pow_ne_zero d (Units.ne_zero _)) hwf.2⟩
/-- Tate twist shifts the Hodge endpoint by `-r · d`: `t_H(M(r)) = t_H(M) - r · d`. -/
theorem modHodgeEndpoint_tateTwist (M : FilteredPhiModule ℚ d) (hwf : IsWellFormedFilteredPhi M) (r
  : ℤ) : modHodgeEndpoint (tateTwist p M r) = modHodgeEndpoint M - r * (d : ℤ) :=
  (hodgeEndpoint_shift_fil hwf.1 r).trans (by rw [Module.finrank_fin_fun ℚ, modHodgeEndpoint])
/-- Valuation identity `v_p((tateScaleUnit p r).val) = -r` at prime `p`. -/
theorem padicValRat_tateScaleUnit (r : ℤ) : padicValRat p (tateScaleUnit p r).val = -r := by rw
  [tateScaleUnit, Units.val_zpow_eq_zpow_val, Units.val_mk0, padicValRat.zpow, padicValRat.self
  (Fact.out : p.Prime).one_lt, mul_one]
/-- Tate twist shifts the Newton valuation endpoint by `-r · d`: `t_N(M(r)) = t_N(M) - r · d`. -/
theorem newtonValEndpoint_tateTwist (M : FilteredPhiModule ℚ d) (hwf : IsWellFormedFilteredPhi M)
  (r : ℤ) : newtonValEndpoint p (tateTwist p M r) (tateTwist_isWellFormed p M hwf r).2 =
  newtonValEndpoint p M hwf.2 - r * (d : ℤ) := by
  simp only [newtonValEndpoint_eq, tateTwist_det, padicValRat.mul (pow_ne_zero d (Units.ne_zero _))
    hwf.2, padicValRat.pow, padicValRat_tateScaleUnit]
  ring
/-- Exact invariance `Δ_NH(M(r)) = Δ_NH(M)` of the Newton--Hodge defect under Tate twists. -/
theorem newtonHodgeDefect_tateTwist (M : FilteredPhiModule ℚ d) (hwf : IsWellFormedFilteredPhi M)
  (r : ℤ) : newtonHodgeDefect p (tateTwist p M r) (tateTwist_isWellFormed p M hwf r).2 =
  newtonHodgeDefect p M hwf.2 := by
  simp only [newtonHodgeDefect, newtonValEndpoint_tateTwist p M hwf r, modHodgeEndpoint_tateTwist p
    M hwf r]
  ring
end NewtonAndTateTwist
section WeakAdmissibilityAndRankCriteria
/-- Filtration jump weight `w(v) = t_H(span {v})` of a vector `v ∈ (Fin d → K)`. -/
noncomputable def vecJumpWeight {K : Type*} [Field K] {d : ℕ} (M : FilteredPhiModule K d) (v : Fin
  d → K) : ℤ := subspaceHodgeEndpoint M (Submodule.span K {v})
/-- Characterization `vecJumpWeight M v = w ↔ v ∈ M.fil w ∧ v ∉ M.fil (w + 1)` for `v ≠ 0`. -/
theorem vecJumpWeight_eq_iff {K : Type*} [Field K] {d : ℕ} (M : FilteredPhiModule K d) (hbnd :
  IsBoundedFiltration M.fil M.lowWt M.highWt) {v : Fin d → K} (hv : v ≠ 0) (w : ℤ) : vecJumpWeight
  M v = w ↔ v ∈ M.fil w ∧ v ∉ M.fil (w + 1) := by
  set L : Submodule K (Fin d → K) := Submodule.span K {v}
  have hmem_inf : ∀ j, v ∈ M.fil j → L ⊓ M.fil j = L := fun j hj ↦
    inf_of_le_left (by rwa [Submodule.span_singleton_le_iff_mem])
  have hnot_inf : ∀ j, v ∉ M.fil j → L ⊓ M.fil j = ⊥ := fun j hj ↦ by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨hx1, hx2⟩
    rcases Submodule.mem_span_singleton.mp hx1 with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact False.elim (hj (inv_smul_smul₀ hc v ▸ (M.fil j).smul_mem c⁻¹ hx2))
  have hexists : ∃ w₀ : ℤ, v ∈ M.fil w₀ ∧ v ∉ M.fil (w₀ + 1) := by
    have hsum := sum_gradedStepDim_eq_finrank (subspaceFiltration_isBounded L hbnd)
    rw [finrank_span_singleton hv] at hsum
    obtain ⟨w₀, _, hw₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.symm ▸ one_ne_zero)
    rw [gradedStepDim_of_isDec (subspaceFiltration_isBounded L hbnd).1 w₀, aprSubGuard_eq,
      finrank_subspaceFiltration_eq_inf, finrank_subspaceFiltration_eq_inf] at hw₀
    refine ⟨w₀, by_contra fun h1 ↦ hw₀ (by rw [hnot_inf w₀ h1, finrank_bot, Nat.zero_sub]),
      fun h2 ↦ hw₀ ?_⟩
    rw [hmem_inf (w₀ + 1) h2, hmem_inf w₀ (hbnd.1 (Int.le_add_one le_rfl) h2), tsub_self]
  suffices hval : ∀ w₀ : ℤ, v ∈ M.fil w₀ → v ∉ M.fil (w₀ + 1) → vecJumpWeight M v = w₀ by
    refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ hval w h1 h2⟩
    rcases hexists with ⟨w₀, hw1, hw2⟩
    exact (heq.symm.trans (hval w₀ hw1 hw2)) ▸ ⟨hw1, hw2⟩
  intro w₀ hw1 hw2
  have hw_low : M.lowWt ≤ w₀ := by_contra fun hlt ↦ hw2
    ((isDecFiltration_eq_top_of_le hbnd.1 hbnd.2.2.1 (by omega : w₀ + 1 ≤ M.lowWt)) ▸
      Submodule.mem_top)
  have hw_high : w₀ < M.highWt := by_contra fun hge ↦ hv ((Submodule.mem_bot K).mp
    ((isDecFiltration_eq_bot_of_ge hbnd.1 hbnd.2.2.2 (not_lt.mp hge)) ▸ hw1))
  unfold vecJumpWeight subspaceHodgeEndpoint hodgeEndpoint
  have hdim : ∀ j : ℤ, Module.finrank K ↥(L ⊓ M.fil j) = if j ≤ w₀ then 1 else 0 := fun j ↦ by
    split_ifs with hj
    · rw [hmem_inf j (hbnd.1 hj hw1), finrank_span_singleton hv]
    · rw [hnot_inf j fun h ↦ hw2 (hbnd.1 (by omega) h), finrank_bot]
  have hterm : ∀ i ∈ Finset.Ico M.lowWt M.highWt, i * (gradedStepDim (subspaceFiltration L M.fil) i
    : ℤ) = if i = w₀ then w₀ else 0 :=
    fun i _ ↦ by
      rw [gradedStepDim_of_isDec (subspaceFiltration_isBounded L hbnd).1 i, aprSubGuard_eq,
        finrank_subspaceFiltration_eq_inf, finrank_subspaceFiltration_eq_inf, hdim i, hdim (i + 1)]
      by_cases hiw : i = w₀
      · subst hiw
        simp [show ¬ i + 1 ≤ i by omega]
      · by_cases hle_i : i ≤ w₀
        · simp [hiw, hle_i, show i + 1 ≤ w₀ by omega]
        · simp [hiw, hle_i, show ¬ i + 1 ≤ w₀ by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hw_low, hw_high]
private theorem exists_eigenvec_of_finrank_one {K : Type*} [Field K] {d : ℕ} {A : Matrix (Fin d)
  (Fin d) K} {W : Submodule K (Fin d → K)} (hstab : ∀ v ∈ W, A.mulVec v ∈ W) (hdim : Module.finrank
  K ↥W = 1) : ∃ (v : Fin d → K) (c : K), v ∈ W ∧ v ≠ 0 ∧ Submodule.span K {v} = W ∧ A.mulVec v = c
  • v := by
  rcases finrank_eq_one_iff'.mp hdim with ⟨⟨v, hvW⟩, hv0, hspan⟩
  rcases hspan ⟨A.mulVec v, hstab v hvW⟩ with ⟨c, hc_eq⟩
  refine ⟨v, c, hvW, fun h ↦ hv0 (Subtype.ext h), le_antisymm ?_ fun x hx ↦ ?_, (congrArg
    Subtype.val hc_eq).symm⟩
  · rwa [Submodule.span_singleton_le_iff_mem]
  · rcases hspan ⟨x, hx⟩ with ⟨a, ha⟩
    exact Submodule.mem_span_singleton.mpr ⟨a, congrArg Subtype.val ha⟩
private theorem rank2_subspace_tri {M : FilteredPhiModule ℚ 2} {W : Submodule ℚ (Fin 2 → ℚ)} (hW :
  IsPhiStable M W) : W = ⊥ ∨ W = ⊤ ∨ ∃ (v : Fin 2 → ℚ) (c : ℚ), v ≠ 0 ∧ Submodule.span ℚ {v} = W ∧
  M.frobMat.mulVec v = c • v := by
  have hdim_amb : Module.finrank ℚ (Fin 2 → ℚ) = 2 := Module.finrank_fin_fun ℚ
  have hle : Module.finrank ℚ ↥W ≤ 2 := (Submodule.finrank_le W).trans_eq hdim_amb
  by_cases hw0 : Module.finrank ℚ ↥W = 0
  · exact Or.inl (Submodule.finrank_eq_zero.mp hw0)
  · by_cases hw2 : Module.finrank ℚ ↥W = 2
    · exact Or.inr (Or.inl (Submodule.eq_top_of_finrank_eq (hw2.trans hdim_amb.symm)))
    · rcases exists_eigenvec_of_finrank_one hW (by omega) with ⟨v, c, _, hv_ne, hW_eq, heig⟩
      exact Or.inr (Or.inr ⟨v, c, hv_ne, hW_eq, heig⟩)
variable (p : ℕ) [Fact p.Prime] {d : ℕ}
private theorem isPhiStable_tateTwist_iff (M : FilteredPhiModule ℚ d) (r : ℤ) (W : Submodule ℚ (Fin
  d → ℚ)) : IsPhiStable (tateTwist p M r) W ↔ IsPhiStable M W := by
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ by
    simpa only [tateTwist, Matrix.smul_mulVec] using W.smul_mem _ (h v hv)⟩
  have hinv := W.smul_mem ((tateScaleUnit p r)⁻¹ : ℚˣ).val (h v hv)
  rwa [tateTwist, Matrix.smul_mulVec, smul_smul, Units.inv_mul, one_smul] at hinv
private theorem subspaceNewtonEndpoint_tateTwist (M : FilteredPhiModule ℚ d) (hwf :
  IsWellFormedFilteredPhi M) (r : ℤ) (W : Submodule ℚ (Fin d → ℚ)) (hW : IsPhiStable M W) :
  subspaceNewtonEndpoint p (tateTwist p M r) (tateTwist_isWellFormed p M hwf r).2 W
  ((isPhiStable_tateTwist_iff p M r W).mpr hW) = subspaceNewtonEndpoint p M hwf.2 W hW - r *
  (Module.finrank ℚ ↥W : ℤ) := by
  simp only [subspaceNewtonEndpoint, aprPadicVal_eq]
  have hres : (frobLin (tateTwist p M r)).restrict ((isPhiStable_tateTwist_iff p M r W).mpr hW) =
    (tateScaleUnit p r).val • (frobLin M).restrict hW := by
    ext ⟨v, _⟩
    simp [frobLin, tateTwist]
  rw [hres, LinearMap.det_smul, padicValRat.mul (pow_ne_zero _ (Units.ne_zero _))
    (left_ne_zero_of_mul (frob_det_eq_restrict_mul_quotient M hW ▸ hwf.2)), padicValRat.pow,
    padicValRat_tateScaleUnit]
  ring
/-- Subspace Newton--Hodge polygon defect `Δ_NH(W) = t_N(W) - t_H(W)`. -/
noncomputable def subspacePolygonDefect (M : FilteredPhiModule ℚ d) (hdet : M.frobMat.det ≠ 0) (W :
  Submodule ℚ (Fin d → ℚ)) (hW : IsPhiStable M W) : ℤ := subspaceNewtonEndpoint p M hdet W hW -
  subspaceHodgeEndpoint M W
/-- Quotient Newton--Hodge polygon defect `Δ_NH(D ⧸ W) = t_N(D ⧸ W) - t_H(D ⧸ W)`. -/
noncomputable def quotientPolygonDefect (M : FilteredPhiModule ℚ d) (hdet : M.frobMat.det ≠ 0) (W :
  Submodule ℚ (Fin d → ℚ)) (hW : IsPhiStable M W) : ℤ := quotientNewtonEndpoint p M hdet W hW -
  quotientHodgeEndpoint M W
/-- Exact quotient defect identity `Δ_NH(D ⧸ U) = Δ_NH(D) - Δ_NH(U)`. -/
theorem quotientPolygonDefect_eq (M : FilteredPhiModule ℚ d) (hwf : IsWellFormedFilteredPhi M) (U :
  Submodule ℚ (Fin d → ℚ)) (hU : IsPhiStable M U) : quotientPolygonDefect p M hwf.2 U hU =
  newtonHodgeDefect p M hwf.2 - subspacePolygonDefect p M hwf.2 U hU := by
  unfold quotientPolygonDefect newtonHodgeDefect subspacePolygonDefect
  linarith [subspace_add_quotient_hodgeEndpoint M hwf.1 U, subspace_add_quotient_newtonEndpoint p M
    hwf.2 U hU]
/-- Exact-sequence two-out-of-three polygon balance along `0 → U → D → D ⧸ U → 0`. -/
theorem exact_two_of_three_defect (M : FilteredPhiModule ℚ d) (hwf : IsWellFormedFilteredPhi M) (U
  : Submodule ℚ (Fin d → ℚ)) (hU : IsPhiStable M U) (hD : newtonHodgeDefect p M hwf.2 = 0) :
  subspacePolygonDefect p M hwf.2 U hU = 0 ↔ quotientPolygonDefect p M hwf.2 U hU = 0 := by
  have hq := quotientPolygonDefect_eq p M hwf U hU
  omega
/-- Colmez--Fontaine weak admissibility predicate on a rational filtered `φ`-module. -/
def IsWeaklyAdmissible (M : FilteredPhiModule ℚ d) : Prop := ∃ hwf : IsWellFormedFilteredPhi M,
  modHodgeEndpoint M = newtonValEndpoint p M hwf.2 ∧ ∀ (W : Submodule ℚ (Fin d → ℚ)) (hW :
  IsPhiStable M W), subspaceHodgeEndpoint M W ≤ subspaceNewtonEndpoint p M hwf.2 W hW
/-- Equivalent polygon-defect characterization: `Δ_NH(M) = 0` and `0 ≤ Δ_NH(W)` for all `W`. -/
theorem isWeaklyAdmissible_iff_defect_nonneg (M : FilteredPhiModule ℚ d) : IsWeaklyAdmissible p M ↔
  ∃ hwf : IsWellFormedFilteredPhi M, newtonHodgeDefect p M hwf.2 = 0 ∧ ∀ (W : Submodule ℚ (Fin d →
  ℚ)) (hW : IsPhiStable M W), 0 ≤ subspacePolygonDefect p M hwf.2 W hW := exists_congr fun _ ↦
  and_congr (eq_comm.trans sub_eq_zero.symm) (forall₂_congr fun _ _ ↦ sub_nonneg.symm)
private theorem tateTwist_weaklyAdmissible (M : FilteredPhiModule ℚ d) (r : ℤ) (hwa :
  IsWeaklyAdmissible p M) : IsWeaklyAdmissible p (tateTwist p M r) := by
  rcases hwa with ⟨hwf, hbal, hsub⟩
  refine ⟨tateTwist_isWellFormed p M hwf r, ?_, fun W hW ↦ ?_⟩
  · rw [modHodgeEndpoint_tateTwist p M hwf r, newtonValEndpoint_tateTwist p M hwf r, hbal]
  · have hWM := (isPhiStable_tateTwist_iff p M r W).mp hW
    have hH : subspaceHodgeEndpoint (tateTwist p M r) W = subspaceHodgeEndpoint M W - r *
      (Module.finrank ℚ ↥W : ℤ) := hodgeEndpoint_shift_fil (subspaceFiltration_isBounded W hwf.1) r
    linarith [hsub W hWM, hH, subspaceNewtonEndpoint_tateTwist p M hwf r W hWM]
/-- Weak admissibility is invariant under all integer Tate twists `M(r)`. -/
theorem tateTwist_weaklyAdmissible_iff (M : FilteredPhiModule ℚ d) (r : ℤ) : IsWeaklyAdmissible p
  (tateTwist p M r) ↔ IsWeaklyAdmissible p M := by
  refine ⟨fun hr ↦ ?_, tateTwist_weaklyAdmissible p M r⟩
  rcases M with ⟨A, fil, a, b⟩
  have hinv : tateTwist p (tateTwist p ⟨A, fil, a, b⟩ r) (-r) = ⟨A, fil, a, b⟩ := by
    simp only [tateTwist, FilteredPhiModule.mk.injEq, smul_smul, ← Units.val_mul, tateScaleUnit,
      ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
    exact ⟨trivial, funext fun i ↦ congrArg fil (by omega), by omega, by omega⟩
  exact hinv ▸ tateTwist_weaklyAdmissible p _ (-r) hr
/-- Rank-`1` classification: when `d = 1`, weak admissibility is equivalent to `t_H(M) = t_N(M)`. -/
theorem rank1_weaklyAdmissible_iff (hd : d = 1) (M : FilteredPhiModule ℚ d) (hwf :
  IsWellFormedFilteredPhi M) : IsWeaklyAdmissible p M ↔ modHodgeEndpoint M = newtonValEndpoint p M
  hwf.2 := by
  refine ⟨fun ⟨_, hbal, _⟩ ↦ hbal, fun hbal ↦ ⟨hwf, hbal, fun W hW ↦ ?_⟩⟩
  have hdim_amb : Module.finrank ℚ (Fin d → ℚ) = 1 := by rw [Module.finrank_fin_fun ℚ, hd]
  have hle : Module.finrank ℚ ↥W ≤ 1 := (Submodule.finrank_le W).trans_eq hdim_amb
  by_cases hw0 : Module.finrank ℚ ↥W = 0
  · obtain rfl : W = ⊥ := Submodule.finrank_eq_zero.mp hw0
    rw [subspaceHodgeEndpoint_bot M hwf.1, subspaceNewtonEndpoint_bot p M hwf.2]
  · obtain rfl : W = ⊤ := Submodule.eq_top_of_finrank_eq
      ((by omega : Module.finrank ℚ ↥W = 1).trans hdim_amb.symm)
    rw [subspaceHodgeEndpoint_top M hwf.1, subspaceNewtonEndpoint_top p M hwf.2, hbal]
private theorem eigenline_subspaceNewtonEndpoint (M : FilteredPhiModule ℚ d) (hdet : M.frobMat.det
  ≠ 0) {v : Fin d → ℚ} (hv : v ≠ 0) {c : ℚ} (heig : M.frobMat.mulVec v = c • v) : ∃ (hc : c ≠ 0)
  (hL : IsPhiStable M (Submodule.span ℚ {v})), subspaceNewtonEndpoint p M hdet (Submodule.span ℚ
  {v}) hL = aprPadicVal p c hc := by
  have hc : c ≠ 0 := fun hc0 ↦ hv ((Submodule.mem_bot ℚ).mp ((show LinearMap.ker (frobLin M) = ⊥ by
    by_contra hne
    exact hdet ((LinearMap.det_toLin' M.frobMat) ▸ LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)) ▸
      (by rwa [hc0, zero_smul] at heig : v ∈ LinearMap.ker (frobLin M))))
  have hL : IsPhiStable M (Submodule.span ℚ {v}) := fun w hw ↦ by
    rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
    rw [Matrix.mulVec_smul, heig, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨a * c, rfl⟩
  refine ⟨hc, hL, ?_⟩
  simp only [subspaceNewtonEndpoint, aprPadicVal_eq]
  let e := LinearEquiv.toSpanNonzeroSingleton ℚ (Fin d → ℚ) v hv
  have hconj : e.symm.toLinearMap ∘ₗ ((frobLin M).restrict hL) ∘ₗ e.toLinearMap =
      LinearMap.mulLeft ℚ c := LinearMap.ext_ring (e.injective (by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply, LinearMap.mulLeft_apply, mul_one]
    exact Subtype.ext ((congrArg M.frobMat.mulVec (one_smul ℚ v)).trans heig)))
  rw [← LinearMap.det_conj ((frobLin M).restrict hL) e.symm]
  simp [LinearEquiv.symm_symm, hconj]
/-- Rank-`2` eigenline criterion for weak admissibility of an endpoint-balanced module. -/
theorem rank2_weaklyAdmissible_iff_eigenlines (M : FilteredPhiModule ℚ 2) (hwf :
  IsWellFormedFilteredPhi M) (hbal : modHodgeEndpoint M = newtonValEndpoint p M hwf.2) :
  IsWeaklyAdmissible p M ↔ ∀ (v : Fin 2 → ℚ) (c : ℚ) (hc : c ≠ 0), v ≠ 0 → M.frobMat.mulVec v = c •
  v → vecJumpWeight M v ≤ aprPadicVal p c hc := by
  refine ⟨fun ⟨_, _, hsub⟩ v c hc hv heig ↦ ?_, fun heig_cond ↦ ⟨hwf, hbal, fun W hW ↦ ?_⟩⟩
  · rcases eigenline_subspaceNewtonEndpoint p M hwf.2 hv heig with ⟨_, hL, hN⟩
    have hineq := hsub (Submodule.span ℚ {v}) hL
    rwa [hN, aprPadicVal_eq, ← aprPadicVal_eq p c hc] at hineq
  · rcases rank2_subspace_tri hW with rfl | rfl | ⟨v, c, hv_ne, hW_eq, heig⟩
    · rw [subspaceHodgeEndpoint_bot M hwf.1, subspaceNewtonEndpoint_bot p M hwf.2]
    · rw [subspaceHodgeEndpoint_top M hwf.1, subspaceNewtonEndpoint_top p M hwf.2, hbal]
    · rcases eigenline_subspaceNewtonEndpoint p M hwf.2 hv_ne heig with ⟨hc_ne, hL, hN⟩
      have hcond := heig_cond v c hc_ne hv_ne heig
      subst hW_eq
      rwa [hN]
end WeakAdmissibilityAndRankCriteria
section TannakianClosureK
variable {K : Type*} [Field K] {d₁ d₂ : ℕ}
private def blockSplitEquiv : (Fin (d₁ + d₂) → K) ≃ₗ[K] (Fin d₁ → K) × (Fin d₂ → K) :=
  (LinearEquiv.funCongrLeft K K finSumFinEquiv).trans (LinearEquiv.sumArrowLequivProdArrow (Fin d₁)
  (Fin d₂) K K)
private def fstProjLin : (Fin (d₁ + d₂) → K) →ₗ[K] (Fin d₁ → K) := LinearMap.funLeft K K
  (finSumFinEquiv ∘ Sum.inl)
private def sndProjLin : (Fin (d₁ + d₂) → K) →ₗ[K] (Fin d₂ → K) := LinearMap.funLeft K K
  (finSumFinEquiv ∘ Sum.inr)
private def inlVecLin : (Fin d₁ → K) →ₗ[K] (Fin (d₁ + d₂) → K) :=
  blockSplitEquiv.symm.toLinearMap.comp (LinearMap.inl K (Fin d₁ → K) (Fin d₂ → K))
private def inrVecLin : (Fin d₂ → K) →ₗ[K] (Fin (d₁ + d₂) → K) :=
  blockSplitEquiv.symm.toLinearMap.comp (LinearMap.inr K (Fin d₁ → K) (Fin d₂ → K))
private theorem fstProj_inl (u : Fin d₁ → K) : fstProjLin (inlVecLin (d₂ := d₂) u) = u :=
  funext fun _ ↦ by simp [fstProjLin, inlVecLin, blockSplitEquiv]
private theorem sndProj_inl (u : Fin d₁ → K) : sndProjLin (inlVecLin (d₂ := d₂) u) = 0 :=
  funext fun _ ↦ by simp [sndProjLin, inlVecLin, blockSplitEquiv]
private theorem fstProj_inr (w : Fin d₂ → K) : fstProjLin (inrVecLin (d₁ := d₁) w) = 0 :=
  funext fun _ ↦ by simp [fstProjLin, inrVecLin, blockSplitEquiv]
private theorem sndProj_inr (w : Fin d₂ → K) : sndProjLin (inrVecLin (d₁ := d₁) w) = w :=
  funext fun _ ↦ by simp [sndProjLin, inrVecLin, blockSplitEquiv]
private theorem inl_fst_add_inr_snd (v : Fin (d₁ + d₂) → K) : inlVecLin (fstProjLin v) + inrVecLin
  (sndProjLin v) = v := by
  have h : (fstProjLin v, sndProjLin v) = blockSplitEquiv v := rfl
  simp [inlVecLin, inrVecLin, ← map_add, h]
private def blockSubmodProj (S : Submodule K (Fin (d₁ + d₂) → K)) : ↥S →ₗ[K] ↥(S.map sndProjLin) :=
  sndProjLin.comp S.subtype |>.codRestrict (S.map sndProjLin) fun x ↦ ⟨x.1, x.2, rfl⟩
private noncomputable def blockSubmodKerEquiv (S : Submodule K (Fin (d₁ + d₂) → K)) :
    ↥(S.comap inlVecLin) ≃ₗ[K] ↥(LinearMap.ker (blockSubmodProj S)) :=
  LinearEquiv.ofBijective
    ((inlVecLin.comp (S.comap inlVecLin).subtype |>.codRestrict S fun u ↦ u.2).codRestrict
      (LinearMap.ker (blockSubmodProj S)) fun u ↦ Subtype.ext (sndProj_inl u.1))
    ⟨fun _ _ h ↦ Subtype.ext (Function.LeftInverse.injective fstProj_inl
      (congrArg (fun z ↦ z.1.1) h)), fun ⟨⟨v, hvS⟩, hvN⟩ ↦ by
        have hid := inl_fst_add_inr_snd v
        rw [show sndProjLin v = 0 from congrArg Subtype.val hvN, map_zero, add_zero] at hid
        exact ⟨⟨fstProjLin v, by rwa [Submodule.mem_comap, hid]⟩, Subtype.ext (Subtype.ext hid)⟩⟩
private noncomputable def blockSubmodQuotEquiv (S : Submodule K (Fin (d₁ + d₂) → K)) : (↥S ⧸
  LinearMap.ker (blockSubmodProj S)) ≃ₗ[K] ↥(S.map sndProjLin) := (blockSubmodProj
  S).quotKerEquivOfSurjective fun ⟨_, ⟨v, hvS, rfl⟩⟩ ↦ ⟨⟨v, hvS⟩, rfl⟩
private theorem finrank_block_submod (S : Submodule K (Fin (d₁ + d₂) → K)) : Module.finrank K ↥S =
  Module.finrank K ↥(S.comap inlVecLin) + Module.finrank K ↥(S.map sndProjLin) := by
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker (blockSubmodProj S))
  rw [(blockSubmodQuotEquiv S).finrank_eq, ← (blockSubmodKerEquiv S).finrank_eq, add_comm] at hq
  exact hq.symm
private theorem split_subspace_comap_inl (U₁ : Submodule K (Fin d₁ → K)) (U₂ : Submodule K (Fin d₂
  → K)) : (U₁.comap fstProjLin ⊓ U₂.comap sndProjLin).comap inlVecLin = U₁ :=
  Submodule.ext fun _ ↦ by simp [fstProj_inl, sndProj_inl]
private theorem split_subspace_map_snd (U₁ : Submodule K (Fin d₁ → K))
    (U₂ : Submodule K (Fin d₂ → K)) :
    (U₁.comap fstProjLin ⊓ U₂.comap sndProjLin).map sndProjLin = U₂ :=
  Submodule.ext fun w ↦ ⟨fun ⟨_, ⟨_, hw⟩, hvw⟩ ↦ hvw ▸ hw, fun hw ↦
    ⟨inrVecLin w, ⟨by simp [fstProj_inr], by simpa [sndProj_inr] using hw⟩, sndProj_inr w⟩⟩
/-- Block-upper-triangular extension `0 → M₁ → M → M₂ → 0` of filtered `φ`-modules. -/
def blockExtFilteredPhi (M₁ : FilteredPhiModule K d₁) (M₂ : FilteredPhiModule K d₂) (B : Matrix
  (Fin d₁) (Fin d₂) K) : FilteredPhiModule K (d₁ + d₂) := ⟨Matrix.reindex finSumFinEquiv
  finSumFinEquiv (Matrix.fromBlocks M₁.frobMat B 0 M₂.frobMat), fun i ↦ (M₁.fil i).comap
  (LinearMap.funLeft K K (finSumFinEquiv ∘ Sum.inl)) ⊓ (M₂.fil i).comap (LinearMap.funLeft K K
  (finSumFinEquiv ∘ Sum.inr)), min M₁.lowWt M₂.lowWt, max M₁.highWt M₂.highWt⟩
/-- Direct sum `M₁ ⊕ M₂` of filtered `φ`-modules (`blockExtFilteredPhi M₁ M₂ 0`). -/
def directSumFilteredPhi (M₁ : FilteredPhiModule K d₁) (M₂ : FilteredPhiModule K d₂) :
  FilteredPhiModule K (d₁ + d₂) := blockExtFilteredPhi M₁ M₂ 0
/-- Block extension of two well-formed filtered `φ`-modules is well-formed. -/
theorem blockExt_isWellFormed (M₁ : FilteredPhiModule K d₁) (M₂ : FilteredPhiModule K d₂) (B :
  Matrix (Fin d₁) (Fin d₂) K) (hwf₁ : IsWellFormedFilteredPhi M₁) (hwf₂ : IsWellFormedFilteredPhi
  M₂) : IsWellFormedFilteredPhi (blockExtFilteredPhi M₁ M₂ B) := by
  refine ⟨⟨fun _ _ hij ↦ inf_le_inf (Submodule.comap_mono (hwf₁.1.1 hij)) (Submodule.comap_mono
    (hwf₂.1.1 hij)), le_trans (min_le_left _ _) (le_trans hwf₁.1.2.1 (le_max_left _ _)), ?_, ?_⟩,
    ?_⟩
  · simp [blockExtFilteredPhi, isDecFiltration_eq_top_of_le hwf₁.1.1 hwf₁.1.2.2.1 (min_le_left _ _),
      isDecFiltration_eq_top_of_le hwf₂.1.1 hwf₂.1.2.2.1 (min_le_right _ _)]
  · dsimp [blockExtFilteredPhi]
    rw [isDecFiltration_eq_bot_of_ge hwf₁.1.1 hwf₁.1.2.2.2 (le_max_left _ _),
      isDecFiltration_eq_bot_of_ge hwf₂.1.1 hwf₂.1.2.2.2 (le_max_right _ _), Submodule.eq_bot_iff]
    rintro v ⟨h1, h2⟩
    simpa [show fstProjLin v = 0 from (Submodule.mem_bot K).mp h1,
      show sndProjLin v = 0 from (Submodule.mem_bot K).mp h2] using (inl_fst_add_inr_snd v).symm
  · simp only [blockExtFilteredPhi, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hwf₁.2 hwf₂.2
private theorem blockExt_subspaceHodge_expand {M₁ : FilteredPhiModule K d₁} {M₂ : FilteredPhiModule
  K d₂} {B : Matrix (Fin d₁) (Fin d₂) K} (hwf₁ : IsWellFormedFilteredPhi M₁) (hwf₂ :
  IsWellFormedFilteredPhi M₂) (W : Submodule K (Fin (d₁ + d₂) → K)) : subspaceHodgeEndpoint
  (blockExtFilteredPhi M₁ M₂ B) W - (subspaceHodgeEndpoint M₁ (W.comap inlVecLin) +
  subspaceHodgeEndpoint M₂ (W.map sndProjLin)) = ∑ i ∈ Finset.Ico (min M₁.lowWt M₂.lowWt + 1) (max
  M₁.highWt M₂.highWt), ((Module.finrank K ↥((W ⊓ (blockExtFilteredPhi M₁ M₂ B).fil i).map
  sndProjLin) : ℤ) - (Module.finrank K ↥(W.map sndProjLin ⊓ M₂.fil i) : ℤ)) := by
  rw [subspaceHodge_on_window _ (blockExt_isWellFormed M₁ M₂ B hwf₁ hwf₂).1 W
      (le_rfl : min M₁.lowWt M₂.lowWt ≤ _) (le_rfl : _ ≤ max M₁.highWt M₂.highWt),
    subspaceHodge_on_window M₁ hwf₁.1 _ (min_le_left M₁.lowWt M₂.lowWt)
      (le_max_left M₁.highWt M₂.highWt),
    subspaceHodge_on_window M₂ hwf₂.1 _ (min_le_right M₁.lowWt M₂.lowWt)
      (le_max_right M₁.highWt M₂.highWt), finrank_block_submod W, Finset.sum_sub_distrib]
  have hstep : ∀ i, Module.finrank K ↥(W ⊓ (blockExtFilteredPhi M₁ M₂ B).fil i) = Module.finrank K
    ↥(W.comap inlVecLin ⊓ M₁.fil i) +
        Module.finrank K ↥((W ⊓ (blockExtFilteredPhi M₁ M₂ B).fil i).map sndProjLin) := fun i ↦ by
    rw [finrank_block_submod, show (W ⊓ (blockExtFilteredPhi M₁ M₂ B).fil i).comap inlVecLin =
      W.comap inlVecLin ⊓ M₁.fil i from Submodule.ext fun _ ↦ by
        change _ ∧ fstProjLin (inlVecLin _) ∈ M₁.fil i ∧ sndProjLin (inlVecLin _) ∈ M₂.fil i ↔ _
        simp [fstProj_inl, sndProj_inl]]
  simp only [hstep, Nat.cast_add, Finset.sum_add_distrib]
  ring
private theorem blockExt_split_subspace_hodge {M₁ : FilteredPhiModule K d₁} {M₂ : FilteredPhiModule
  K d₂} {B : Matrix (Fin d₁) (Fin d₂) K} (hwf₁ : IsWellFormedFilteredPhi M₁) (hwf₂ :
  IsWellFormedFilteredPhi M₂) (U₁ : Submodule K (Fin d₁ → K)) (U₂ : Submodule K (Fin d₂ → K)) :
  subspaceHodgeEndpoint (blockExtFilteredPhi M₁ M₂ B) (U₁.comap fstProjLin ⊓ U₂.comap sndProjLin) =
  subspaceHodgeEndpoint M₁ U₁ + subspaceHodgeEndpoint M₂ U₂ := by
  have hexp := blockExt_subspaceHodge_expand (B := B) hwf₁ hwf₂ (U₁.comap fstProjLin ⊓ U₂.comap
    sndProjLin)
  rw [split_subspace_comap_inl, split_subspace_map_snd] at hexp
  refine sub_eq_zero.mp (hexp.trans (Finset.sum_eq_zero fun i _ ↦ ?_))
  have hinf : (U₁.comap fstProjLin ⊓ U₂.comap sndProjLin) ⊓ (blockExtFilteredPhi M₁ M₂ B).fil i =
    (U₁ ⊓ M₁.fil i).comap fstProjLin ⊓ (U₂ ⊓ M₂.fil i).comap sndProjLin :=
    Submodule.ext fun _ ↦ by simp [blockExtFilteredPhi, fstProjLin, sndProjLin, and_assoc,
      and_left_comm]
  rw [hinf, split_subspace_map_snd, sub_self]
/-- Additivity `t_H(blockExt M₁ M₂ B) = t_H(M₁) + t_H(M₂)` of the Hodge endpoint. -/
theorem blockExt_modHodgeEndpoint (M₁ : FilteredPhiModule K d₁) (M₂ : FilteredPhiModule K d₂) (B :
  Matrix (Fin d₁) (Fin d₂) K) (hwf₁ : IsWellFormedFilteredPhi M₁) (hwf₂ : IsWellFormedFilteredPhi
  M₂) : modHodgeEndpoint (blockExtFilteredPhi M₁ M₂ B) = modHodgeEndpoint M₁ + modHodgeEndpoint M₂
  := by
  have h := blockExt_split_subspace_hodge (B := B) hwf₁ hwf₂ ⊤ ⊤
  rwa [show (⊤ : Submodule K (Fin d₁ → K)).comap fstProjLin ⊓
      (⊤ : Submodule K (Fin d₂ → K)).comap sndProjLin = ⊤ by simp,
    subspaceHodgeEndpoint_top _ (blockExt_isWellFormed M₁ M₂ B hwf₁ hwf₂).1,
    subspaceHodgeEndpoint_top M₁ hwf₁.1, subspaceHodgeEndpoint_top M₂ hwf₂.1] at h
private theorem blockExt_fst_frob (M₁ : FilteredPhiModule K d₁) (M₂ : FilteredPhiModule K d₂) (B :
  Matrix (Fin d₁) (Fin d₂) K) (v : Fin (d₁ + d₂) → K) : fstProjLin (frobLin (blockExtFilteredPhi M₁
  M₂ B) v) = frobLin M₁ (fstProjLin v) + B.mulVec (sndProjLin v) := by
  ext i
  change (∑ l : Fin (d₁ + d₂), (Matrix.fromBlocks M₁.frobMat B 0 M₂.frobMat) (finSumFinEquiv.symm
    (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv.symm l) * v l) = M₁.frobMat.mulVec (fstProjLin v)
    i + B.mulVec (sndProjLin v) i
  rw [finSumFinEquiv.symm_apply_apply, ← finSumFinEquiv.sum_comp]
  simp [Fintype.sum_sum_type, Matrix.mulVec, dotProduct, fstProjLin, sndProjLin]
private theorem blockExt_snd_frob (M₁ : FilteredPhiModule K d₁) (M₂ : FilteredPhiModule K d₂) (B :
  Matrix (Fin d₁) (Fin d₂) K) (v : Fin (d₁ + d₂) → K) : sndProjLin (frobLin (blockExtFilteredPhi M₁
  M₂ B) v) = frobLin M₂ (sndProjLin v) := by
  ext j
  change (∑ l : Fin (d₁ + d₂), (Matrix.fromBlocks M₁.frobMat B 0 M₂.frobMat) (finSumFinEquiv.symm
    (finSumFinEquiv (Sum.inr j))) (finSumFinEquiv.symm l) * v l) = (M₂.frobMat.mulVec (sndProjLin
    v)) j
  rw [finSumFinEquiv.symm_apply_apply, ← finSumFinEquiv.sum_comp]
  simp [Fintype.sum_sum_type, Matrix.mulVec, dotProduct, sndProjLin]
private theorem blockExt_frob_inl (M₁ : FilteredPhiModule K d₁) (M₂ : FilteredPhiModule K d₂) (B :
  Matrix (Fin d₁) (Fin d₂) K) (u : Fin d₁ → K) : frobLin (blockExtFilteredPhi M₁ M₂ B) (inlVecLin
  u) = inlVecLin (frobLin M₁ u) := by
  rw [← inl_fst_add_inr_snd (frobLin (blockExtFilteredPhi M₁ M₂ B) (inlVecLin u)),
    blockExt_fst_frob, blockExt_snd_frob, fstProj_inl, sndProj_inl, Matrix.mulVec_zero, add_zero,
    map_zero, map_zero, add_zero]
end TannakianClosureK
section TannakianClosureQ
variable (p : ℕ) [Fact p.Prime] {d₁ d₂ : ℕ}
/-- Additivity `t_N(blockExt M₁ M₂ B) = t_N(M₁) + t_N(M₂)` of the `p`-adic Newton endpoint. -/
theorem blockExt_newtonValEndpoint (M₁ : FilteredPhiModule ℚ d₁) (M₂ : FilteredPhiModule ℚ d₂) (B :
  Matrix (Fin d₁) (Fin d₂) ℚ) (hwf₁ : IsWellFormedFilteredPhi M₁) (hwf₂ : IsWellFormedFilteredPhi
  M₂) : newtonValEndpoint p (blockExtFilteredPhi M₁ M₂ B) (blockExt_isWellFormed M₁ M₂ B hwf₁
  hwf₂).2 = newtonValEndpoint p M₁ hwf₁.2 + newtonValEndpoint p M₂ hwf₂.2 :=
  matNewtonVal_blockUpper p M₁.frobMat B M₂.frobMat hwf₁.2 hwf₂.2
private theorem blockExt_subspace_comparison {M₁ : FilteredPhiModule ℚ d₁} {M₂ : FilteredPhiModule
  ℚ d₂} {B : Matrix (Fin d₁) (Fin d₂) ℚ} (hwf₁ : IsWellFormedFilteredPhi M₁) (hwf₂ :
  IsWellFormedFilteredPhi M₂) {W : Submodule ℚ (Fin (d₁ + d₂) → ℚ)} (hW : IsPhiStable
  (blockExtFilteredPhi M₁ M₂ B) W) : ∃ (hW₁ : IsPhiStable M₁ (W.comap inlVecLin)) (hW₂ :
  IsPhiStable M₂ (W.map sndProjLin)), subspaceHodgeEndpoint (blockExtFilteredPhi M₁ M₂ B) W ≤
  subspaceHodgeEndpoint M₁ (W.comap inlVecLin) + subspaceHodgeEndpoint M₂ (W.map sndProjLin) ∧
  subspaceNewtonEndpoint p (blockExtFilteredPhi M₁ M₂ B) (blockExt_isWellFormed M₁ M₂ B hwf₁
  hwf₂).2 W hW = subspaceNewtonEndpoint p M₁ hwf₁.2 (W.comap inlVecLin) hW₁ +
  subspaceNewtonEndpoint p M₂ hwf₂.2 (W.map sndProjLin) hW₂ := by
  have hW₁ : IsPhiStable M₁ (W.comap inlVecLin) := fun u hu ↦ by
    change inlVecLin (frobLin M₁ u) ∈ W
    rw [← blockExt_frob_inl M₁ M₂ B u]
    exact hW (inlVecLin u) hu
  have hW₂ : IsPhiStable M₂ (W.map sndProjLin) := fun _ ⟨v, hv, hvw⟩ ↦ ⟨frobLin
    (blockExtFilteredPhi M₁ M₂ B) v, hW v hv, hvw ▸ blockExt_snd_frob M₁ M₂ B v⟩
  refine ⟨hW₁, hW₂, sub_nonpos.mp ((blockExt_subspaceHodge_expand hwf₁ hwf₂ W).trans_le
    (Finset.sum_nonpos fun i _ ↦ ?_)), ?_⟩
  · have hmap_i := Submodule.finrank_mono
      (s := (W ⊓ (blockExtFilteredPhi M₁ M₂ B).fil i).map sndProjLin)
      (t := W.map sndProjLin ⊓ M₂.fil i)
      fun _ ⟨v, ⟨hvW, hvF⟩, hvy⟩ ↦ ⟨⟨v, hvW, hvy⟩, hvy ▸ hvF.2⟩
    omega
  · simp only [subspaceNewtonEndpoint, aprPadicVal_eq]
    let gW : ↥W →ₗ[ℚ] ↥W := (frobLin (blockExtFilteredPhi M₁ M₂ B)).restrict hW
    let g₁ := (frobLin M₁).restrict hW₁
    let g₂ := (frobLin M₂).restrict hW₂
    let πW := blockSubmodProj W
    have hN_stab : LinearMap.ker πW ≤ (LinearMap.ker πW).comap gW := fun x hx ↦ by
      have hx0 : sndProjLin x.1 = 0 := congrArg Subtype.val hx
      exact Subtype.ext ((blockExt_snd_frob M₁ M₂ B x.1).trans (hx0.symm ▸ map_zero _))
    have hfac := @LinearMap.det_eq_det_mul_det ℚ ↥W _ _ _ _ (LinearMap.ker πW)
      (Module.Free.of_basis (Module.Basis.ofVectorSpace ℚ ↥(LinearMap.ker πW))) inferInstance
      (Module.Free.of_basis (Module.Basis.ofVectorSpace ℚ (↥W ⧸ LinearMap.ker πW))) gW hN_stab
    let e₁ := blockSubmodKerEquiv W
    have hconj₁ : e₁.toLinearMap ∘ₗ g₁ ∘ₗ e₁.symm.toLinearMap = gW.restrict hN_stab :=
      LinearMap.ext fun z ↦ by
        obtain ⟨u, rfl⟩ := e₁.surjective z
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearEquiv.symm_apply_apply]
        exact Subtype.ext (Subtype.ext (blockExt_frob_inl M₁ M₂ B u.1).symm)
    have hdet₁ : @LinearMap.det ↥(LinearMap.ker πW) _ ℚ _ _ (gW.restrict hN_stab) =
        LinearMap.det g₁ := hconj₁ ▸ @LinearMap.det_conj ↥(W.comap inlVecLin) _ ℚ _ _
          ↥(LinearMap.ker πW) _ _ g₁ e₁
    let e₂ := blockSubmodQuotEquiv W
    have hconj₂ : e₂.toLinearMap ∘ₗ ((LinearMap.ker πW).mapQ (LinearMap.ker πW) gW hN_stab) ∘ₗ
        e₂.symm.toLinearMap = g₂ := LinearMap.ext fun y ↦ by
      obtain ⟨q, rfl⟩ := e₂.surjective y
      refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.symm_apply_apply, Submodule.mapQ_apply]
      exact Subtype.ext (blockExt_snd_frob M₁ M₂ B x.1)
    rw [hdet₁, ← LinearMap.det_conj _ e₂, hconj₂] at hfac
    change padicValRat p (LinearMap.det gW) = padicValRat p (LinearMap.det g₁) + padicValRat p
      (LinearMap.det g₂)
    rw [hfac]
    exact padicValRat.mul (left_ne_zero_of_mul (frob_det_eq_restrict_mul_quotient M₁ hW₁ ▸ hwf₁.2))
      (left_ne_zero_of_mul (frob_det_eq_restrict_mul_quotient M₂ hW₂ ▸ hwf₂.2))
/-- Extension closure: any block extension of weakly admissible modules is weakly admissible. -/
theorem blockExt_weaklyAdmissible (M₁ : FilteredPhiModule ℚ d₁) (M₂ : FilteredPhiModule ℚ d₂) (B :
  Matrix (Fin d₁) (Fin d₂) ℚ) (h₁ : IsWeaklyAdmissible p M₁) (h₂ : IsWeaklyAdmissible p M₂) :
  IsWeaklyAdmissible p (blockExtFilteredPhi M₁ M₂ B) := by
  rcases h₁ with ⟨hwf₁, hbal₁, hsub₁⟩
  rcases h₂ with ⟨hwf₂, hbal₂, hsub₂⟩
  refine ⟨blockExt_isWellFormed M₁ M₂ B hwf₁ hwf₂, ?_, fun _ hW ↦ ?_⟩
  · rw [blockExt_modHodgeEndpoint M₁ M₂ B hwf₁ hwf₂,
      blockExt_newtonValEndpoint p M₁ M₂ B hwf₁ hwf₂, hbal₁, hbal₂]
  · rcases blockExt_subspace_comparison p hwf₁ hwf₂ hW with ⟨hW₁, hW₂, hH, hN⟩
    linarith [hsub₁ _ hW₁, hsub₂ _ hW₂]
private theorem split_subspace_wa_ineq {M₁ : FilteredPhiModule ℚ d₁} {M₂ : FilteredPhiModule ℚ d₂}
  {B : Matrix (Fin d₁) (Fin d₂) ℚ} (hwf₁ : IsWellFormedFilteredPhi M₁) (hwf₂ :
  IsWellFormedFilteredPhi M₂) (hext : IsWeaklyAdmissible p (blockExtFilteredPhi M₁ M₂ B)) {U₁ :
  Submodule ℚ (Fin d₁ → ℚ)} {U₂ : Submodule ℚ (Fin d₂ → ℚ)} (hU₁ : IsPhiStable M₁ U₁) (hU₂ :
  IsPhiStable M₂ U₂) (hW : IsPhiStable (blockExtFilteredPhi M₁ M₂ B) (U₁.comap fstProjLin ⊓
  U₂.comap sndProjLin)) : subspaceHodgeEndpoint M₁ U₁ + subspaceHodgeEndpoint M₂ U₂ ≤
  subspaceNewtonEndpoint p M₁ hwf₁.2 U₁ hU₁ + subspaceNewtonEndpoint p M₂ hwf₂.2 U₂ hU₂ := by
  rcases hext with ⟨_, _, hsubE⟩
  rcases blockExt_subspace_comparison p hwf₁ hwf₂ hW with ⟨hW₁, hW₂, _, hN⟩
  revert hW₁ hW₂ hN
  rw [split_subspace_comap_inl U₁ U₂, split_subspace_map_snd U₁ U₂]
  intro _ _ hN
  linarith [hsubE _ hW, blockExt_split_subspace_hodge (B := B) hwf₁ hwf₂ U₁ U₂]
private theorem left_subspace_ineq {M₁ : FilteredPhiModule ℚ d₁} {M₂ : FilteredPhiModule ℚ d₂} {B :
  Matrix (Fin d₁) (Fin d₂) ℚ} (hwf₁ : IsWellFormedFilteredPhi M₁) (hwf₂ : IsWellFormedFilteredPhi
  M₂) (hext : IsWeaklyAdmissible p (blockExtFilteredPhi M₁ M₂ B)) {U₁ : Submodule ℚ (Fin d₁ → ℚ)}
  (hU₁ : IsPhiStable M₁ U₁) : subspaceHodgeEndpoint M₁ U₁ ≤ subspaceNewtonEndpoint p M₁ hwf₁.2 U₁
  hU₁ := by
  have hW : IsPhiStable (blockExtFilteredPhi M₁ M₂ B) (U₁.comap fstProjLin ⊓ (⊥ : Submodule ℚ (Fin
    d₂ → ℚ)).comap sndProjLin) :=
    fun v ⟨hv1, hv2⟩ ↦ ⟨by
      simpa [← frobLin_apply, blockExt_fst_frob, show sndProjLin v = 0 from hv2] using hU₁ _ hv1,
      by simp [← frobLin_apply, blockExt_snd_frob, show sndProjLin v = 0 from hv2]⟩
  have h := split_subspace_wa_ineq p hwf₁ hwf₂ hext hU₁ (isPhiStable_bot M₂) hW
  rw [subspaceHodgeEndpoint_bot M₂ hwf₂.1, subspaceNewtonEndpoint_bot p M₂ hwf₂.2] at h
  linarith
/-- Direct-sum closure: `M₁ ⊕ M₂` is weakly admissible iff both `M₁` and `M₂` are. -/
theorem directSum_weaklyAdmissible_iff (M₁ : FilteredPhiModule ℚ d₁) (M₂ : FilteredPhiModule ℚ d₂)
  (hwf₁ : IsWellFormedFilteredPhi M₁) (hwf₂ : IsWellFormedFilteredPhi M₂) : IsWeaklyAdmissible p
  (directSumFilteredPhi M₁ M₂) ↔ IsWeaklyAdmissible p M₁ ∧ IsWeaklyAdmissible p M₂ := by
  refine ⟨fun hsum ↦ ?_, fun ⟨h₁, h₂⟩ ↦ blockExt_weaklyAdmissible p M₁ M₂ 0 h₁ h₂⟩
  unfold directSumFilteredPhi at hsum
  have hright : ∀ {U₂ : Submodule ℚ (Fin d₂ → ℚ)} (hU₂ : IsPhiStable M₂ U₂),
      subspaceHodgeEndpoint M₂ U₂ ≤ subspaceNewtonEndpoint p M₂ hwf₂.2 U₂ hU₂ := fun {U₂} hU₂ ↦ by
    have hW : IsPhiStable (blockExtFilteredPhi M₁ M₂ 0) ((⊥ : Submodule ℚ (Fin d₁ → ℚ)).comap
      fstProjLin ⊓ U₂.comap sndProjLin) :=
      fun v ⟨hv1, hv2⟩ ↦ ⟨by
        simp [← frobLin_apply, blockExt_fst_frob, show fstProjLin v = 0 from hv1],
        by simpa [← frobLin_apply, blockExt_snd_frob] using hU₂ _ hv2⟩
    have h := split_subspace_wa_ineq p hwf₁ hwf₂ hsum (isPhiStable_bot M₁) hU₂ hW
    rw [subspaceHodgeEndpoint_bot M₁ hwf₁.1, subspaceNewtonEndpoint_bot p M₁ hwf₁.2] at h
    linarith
  have hiL := left_subspace_ineq p hwf₁ hwf₂ hsum (isPhiStable_top M₁)
  have hiR := hright (isPhiStable_top M₂)
  rw [subspaceHodgeEndpoint_top M₁ hwf₁.1, subspaceNewtonEndpoint_top p M₁ hwf₁.2] at hiL
  rw [subspaceHodgeEndpoint_top M₂ hwf₂.1, subspaceNewtonEndpoint_top p M₂ hwf₂.2] at hiR
  rcases hsum with ⟨hwfS, hbalS, hsubS⟩
  have hE := hbalS
  rw [blockExt_modHodgeEndpoint M₁ M₂ 0 hwf₁ hwf₂, blockExt_newtonValEndpoint p M₁ M₂ 0 hwf₁ hwf₂]
    at hE
  exact ⟨⟨hwf₁, by linarith, fun _ hU₁ ↦ left_subspace_ineq p hwf₁ hwf₂ ⟨hwfS, hbalS, hsubS⟩ hU₁⟩,
    ⟨hwf₂, by linarith, fun _ hU₂ ↦ hright hU₂⟩⟩
end TannakianClosureQ
section DualFilteredPhiK
variable {K : Type*} [Field K] {d : ℕ}
private noncomputable def dotDualEquiv : (Fin d → K) ≃ₗ[K] Module.Dual K (Fin d → K) :=
  let rawMap : (Fin d → K) →ₗ[K] Module.Dual K (Fin d → K) :=
    { toFun := fun w ↦ ⟨⟨fun u ↦ dotProduct w u, dotProduct_add w⟩, fun _ _ ↦ by simp⟩
      map_add' := fun w₁ w₂ ↦ LinearMap.ext fun u ↦ add_dotProduct w₁ w₂ u
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  LinearEquiv.ofBijective rawMap (by
    have hinj : Function.Injective rawMap := fun w₁ w₂ h ↦ funext fun i ↦ by
      have hi : dotProduct w₁ (Pi.single i 1) = dotProduct w₂ (Pi.single i 1) :=
        LinearMap.congr_fun h (Pi.single i 1)
      rwa [dotProduct_single, mul_one, dotProduct_single, mul_one] at hi
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩)
/-- Orthogonal annihilator `U^⊥ = {w | ∀ u ∈ U, dotProduct w u = 0}` inside `Fin d → K`. -/
def orthAnnihilator (U : Submodule K (Fin d → K)) : Submodule K (Fin d → K) where
  carrier := {w | ∀ u ∈ U, dotProduct w u = 0}
  add_mem' ha hb u hu := by rw [add_dotProduct, ha u hu, hb u hu, add_zero]
  zero_mem' u _ := zero_dotProduct u
  smul_mem' _ _ hw u hu := by rw [smul_dotProduct, hw u hu, smul_zero]
private theorem orthAnnihilator_top : orthAnnihilator (⊤ : Submodule K (Fin d → K)) = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun w hw ↦ funext fun k ↦ by
    simpa using hw (Pi.single k 1) Submodule.mem_top
private noncomputable def orthAnnihilatorEquivDualQuot (U : Submodule K (Fin d → K)) :
    ↥(orthAnnihilator U) ≃ₗ[K] Module.Dual K ((Fin d → K) ⧸ U) :=
  (LinearEquiv.ofBijective
    ((dotDualEquiv.toLinearMap.comp (orthAnnihilator U).subtype).codRestrict U.dualAnnihilator
      fun ⟨w, hw⟩ ↦ (Submodule.mem_dualAnnihilator (dotDualEquiv w)).mpr fun u hu ↦ hw u hu)
    ⟨fun x₁ x₂ h ↦ Subtype.ext (dotDualEquiv.injective (by simpa using congrArg Subtype.val h)),
      fun ⟨φ, hφ⟩ ↦ ⟨⟨dotDualEquiv.symm φ, fun u hu ↦ by
        change (dotDualEquiv (dotDualEquiv.symm φ)) u = 0
        rw [dotDualEquiv.apply_symm_apply]
        exact (Submodule.mem_dualAnnihilator φ).mp hφ u hu⟩,
        Subtype.ext (dotDualEquiv.apply_symm_apply φ)⟩⟩).trans U.dualQuotEquivDualAnnihilator.symm
/-- Dimension complementarity `finrank ↥(orthAnnihilator U) + finrank ↥U = d`. -/
theorem finrank_orthAnnihilator_add (U : Submodule K (Fin d → K)) : Module.finrank K
  ↥(orthAnnihilator U) + Module.finrank K ↥U = d := by
  linarith [(orthAnnihilatorEquivDualQuot U).finrank_eq.trans Subspace.dual_finrank_eq,
    (Submodule.finrank_quotient_add_finrank U).trans (Module.finrank_fin_fun K)]
/-- Double orthogonal annihilator identity `orthAnnihilator (orthAnnihilator U) = U`. -/
theorem orthAnnihilator_orthAnnihilator (U : Submodule K (Fin d → K)) : orthAnnihilator
  (orthAnnihilator U) = U := (Submodule.eq_of_le_of_finrank_eq (fun u hu w hw ↦ (dotProduct_comm w
  u).symm.trans (hw u hu))
    (by linarith [finrank_orthAnnihilator_add (orthAnnihilator U),
      finrank_orthAnnihilator_add U])).symm
/-- Dual filtered `φ`-module `D^∨` guarded by `IsUnit M.frobMat.det`. -/
noncomputable def dualFilteredPhi (M : FilteredPhiModule K d) (hunit : IsUnit M.frobMat.det) :
  FilteredPhiModule K d := ⟨((M.frobMat.nonsingInvUnit hunit)⁻¹ : (Matrix (Fin d) (Fin d)
  K)ˣ).valᵀ, fun i ↦ orthAnnihilator (M.fil (1 - i)), 1 - M.highWt, 1 - M.lowWt⟩
/-- Dual filtered `φ`-module preserves `IsWellFormedFilteredPhi`. -/
theorem dualFilteredPhi_isWellFormed (M : FilteredPhiModule K d) (hwf : IsWellFormedFilteredPhi M)
  : IsWellFormedFilteredPhi (dualFilteredPhi M hwf.2.isUnit) := by
  refine ⟨⟨fun i j hij w hw u hu ↦ hw u (hwf.1.1 (by omega : 1 - j ≤ 1 - i) hu),
    sub_le_sub_left hwf.1.2.1 1, ?_, ?_⟩, ?_⟩
  · dsimp [dualFilteredPhi]
    rw [show 1 - (1 - M.highWt) = M.highWt by ring, hwf.1.2.2.2]
    exact Submodule.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ u hu ↦ by
      rw [(Submodule.mem_bot K).mp hu, dotProduct_zero]⟩
  · simp [dualFilteredPhi, show 1 - (1 - M.lowWt) = M.lowWt by ring, hwf.1.2.2.1,
      orthAnnihilator_top]
  · change ((M.frobMat⁻¹)ᵀ).det ≠ 0
    simp [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hwf.2]
private theorem dual_subspaceHodgeEndpoint (M : FilteredPhiModule K d) (hwf :
  IsWellFormedFilteredPhi M) (W : Submodule K (Fin d → K)) : subspaceHodgeEndpoint (dualFilteredPhi
  M hwf.2.isUnit) W = subspaceHodgeEndpoint M (orthAnnihilator W) - modHodgeEndpoint M := by
  set U := orthAnnihilator W
  have hUW : orthAnnihilator U = W := orthAnnihilator_orthAnnihilator W
  rw [subspaceHodge_on_window _ (dualFilteredPhi_isWellFormed M hwf).1 W (le_rfl : 1 - M.highWt ≤
    _) (le_rfl : _ ≤ 1 - M.lowWt), subspaceHodge_on_window M hwf.1 U le_rfl le_rfl,
    modHodgeEndpoint, hodgeEndpoint_eq_add_sum_finrank hwf.1, Module.finrank_fin_fun]
  by_cases hab : M.lowWt = M.highWt
  · obtain rfl : d = 0 := (Module.finrank_fin_fun K (n := d)).symm.trans
      (finrank_eq_zero_of_eq_cutoff (hab ▸ hwf.1))
    rw [Module.finrank_zero_of_subsingleton (M := ↥W), Module.finrank_zero_of_subsingleton (M :=
      ↥U),
      Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]
    simp
  · have hdimW : (Module.finrank K ↥W : ℤ) = (d : ℤ) - (Module.finrank K ↥U : ℤ) := by
      have h0 := hUW ▸ finrank_orthAnnihilator_add U
      omega
    have hbij : (∑ i ∈ Finset.Ico (1 - M.highWt + 1) (1 - M.lowWt), (Module.finrank K ↥(W ⊓
      (dualFilteredPhi M hwf.2.isUnit).fil i) : ℤ)) = ∑ j ∈ Finset.Ico (M.lowWt + 1) M.highWt, ((d
      : ℤ) - (Module.finrank K ↥U : ℤ) - (Module.finrank K ↥(M.fil j) : ℤ) + (Module.finrank K ↥(U
      ⊓ M.fil j) : ℤ)) := Finset.sum_bij (fun i _ ↦ 1 - i)
        (fun _ hi ↦ Finset.mem_Ico.mpr ⟨by linarith [(Finset.mem_Ico.mp hi).2],
          by linarith [(Finset.mem_Ico.mp hi).1]⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨1 - j, Finset.mem_Ico.mpr ⟨by linarith [(Finset.mem_Ico.mp hj).2],
          by linarith [(Finset.mem_Ico.mp hj).1]⟩, by ring⟩) fun i _ ↦ by
          have hinf_ann : W ⊓ (dualFilteredPhi M hwf.2.isUnit).fil i = orthAnnihilator (U ⊔ M.fil
            (1 - i)) := by
            rw [← hUW]
            refine Submodule.ext fun x ↦ ⟨fun ⟨hx1, hx2⟩ z hz ↦
              (Submodule.mem_sup.mp hz).elim fun u ⟨hu, v, hv, hzv⟩ ↦ by
                rw [← hzv, dotProduct_add, hx1 u hu, hx2 v hv, add_zero],
              fun hx ↦ ⟨fun u hu ↦ hx u (Submodule.mem_sup_left hu), fun v hv ↦ hx v
                (Submodule.mem_sup_right hv)⟩⟩
          have h1 := finrank_orthAnnihilator_add (U ⊔ M.fil (1 - i))
          have h2 := Submodule.finrank_sup_add_finrank_inf_eq U (M.fil (1 - i))
          have h3 := congrArg (fun S : Submodule K (Fin d → K) ↦ Module.finrank K ↥S) hinf_ann
          omega
    have hcard : ((Finset.Ico (M.lowWt + 1) M.highWt).card : ℤ) = M.highWt - M.lowWt - 1 := by
      have := lt_of_le_of_ne hwf.1.2.1 hab
      rw [Int.card_Ico]
      omega
    rw [hbij]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      nsmul_eq_mul, hcard, hdimW]
    ring
/-- Ambient Hodge duality `t_H(D^∨) = -t_H(D)`. -/
theorem modHodgeEndpoint_dual (M : FilteredPhiModule K d) (hwf : IsWellFormedFilteredPhi M) :
  modHodgeEndpoint (dualFilteredPhi M hwf.2.isUnit) = -modHodgeEndpoint M := by
  have htop := dual_subspaceHodgeEndpoint M hwf ⊤
  rwa [subspaceHodgeEndpoint_top _ (dualFilteredPhi_isWellFormed M hwf).1, orthAnnihilator_top,
    subspaceHodgeEndpoint_bot M hwf.1, zero_sub] at htop
end DualFilteredPhiK
section DualFilteredPhiQ
variable (p : ℕ) [Fact p.Prime] {d : ℕ}
/-- Ambient Newton duality `t_N(D^∨) = -t_N(D)` over `ℚ`. -/
theorem newtonValEndpoint_dual (M : FilteredPhiModule ℚ d) (hwf : IsWellFormedFilteredPhi M) :
  newtonValEndpoint p (dualFilteredPhi M hwf.2.isUnit) (dualFilteredPhi_isWellFormed M hwf).2 =
  -newtonValEndpoint p M hwf.2 := by
  simp only [newtonValEndpoint_eq, dualFilteredPhi, Matrix.det_transpose]
  change padicValRat p (M.frobMat⁻¹).det = -padicValRat p M.frobMat.det
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', padicValRat.inv]
private theorem orthAnnihilator_isPhiStable_and_newton (M : FilteredPhiModule ℚ d) (hwf :
  IsWellFormedFilteredPhi M) (W : Submodule ℚ (Fin d → ℚ)) (hW : IsPhiStable (dualFilteredPhi M
  hwf.2.isUnit) W) : ∃ hU : IsPhiStable M (orthAnnihilator W), subspaceNewtonEndpoint p
  (dualFilteredPhi M hwf.2.isUnit) (dualFilteredPhi_isWellFormed M hwf).2 W hW =
  subspaceNewtonEndpoint p M hwf.2 (orthAnnihilator W) hU - newtonValEndpoint p M hwf.2 := by
  set Ddual := dualFilteredPhi M hwf.2.isUnit
  set U := orthAnnihilator W
  have hwfD := dualFilteredPhi_isWellFormed M hwf
  let gW : ↥W →ₗ[ℚ] ↥W := (frobLin Ddual).restrict hW
  have hgW_surj : Function.Surjective gW := LinearMap.injective_iff_surjective.mp
    (LinearMap.ker_eq_bot.mp (by
      by_contra hne
      exact left_ne_zero_of_mul (frob_det_eq_restrict_mul_quotient Ddual hW ▸ hwfD.2)
        (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)))
  have hpair_inv : ∀ x y : Fin d → ℚ,
      dotProduct ((M.frobMat⁻¹)ᵀ.mulVec x) (M.frobMat.mulVec y) = dotProduct x y := fun x y ↦ by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ hwf.2.isUnit, Matrix.vecMul_one]
  have hU : IsPhiStable M U := fun u hu w hw ↦ by
    obtain ⟨⟨w₀, hw₀⟩, hgw⟩ := hgW_surj ⟨w, hw⟩
    have hw_eq : w = (M.frobMat⁻¹)ᵀ.mulVec w₀ := (congrArg Subtype.val hgw).symm
    rw [hw_eq, dotProduct_comm, hpair_inv w₀ u, dotProduct_comm]
    exact hu w₀ hw₀
  refine ⟨hU, ?_⟩
  let eDual : ↥W ≃ₗ[ℚ] Module.Dual ℚ ((Fin d → ℚ) ⧸ U) := (LinearEquiv.ofEq W (orthAnnihilator U)
    (orthAnnihilator_orthAnnihilator W).symm).trans (orthAnnihilatorEquivDualQuot U)
  let gQ := U.mapQ U (frobLin M) fun _ hx ↦ hU _ hx
  have hid_comp : gQ.dualMap.comp (eDual.toLinearMap.comp (gW.comp eDual.symm.toLinearMap)) =
      LinearMap.id := LinearMap.ext fun ψ ↦ by
    obtain ⟨x, rfl⟩ := eDual.surjective ψ
    refine LinearMap.ext fun q ↦ Submodule.Quotient.induction_on U q fun y ↦ ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, LinearMap.dualMap_apply, LinearMap.id_apply]
    change (orthAnnihilatorEquivDualQuot U ⟨(gW x).1, _⟩) (Submodule.Quotient.mk (frobLin M y)) =
      (orthAnnihilatorEquivDualQuot U ⟨x.1, _⟩) (Submodule.Quotient.mk y)
    simp only [orthAnnihilatorEquivDualQuot, LinearEquiv.trans_apply,
      Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk]
    exact hpair_inv x.1 y
  have hd := congrArg LinearMap.det hid_comp
  rw [LinearMap.det_comp, LinearMap.det_dualMap, LinearMap.det_id,
    LinearMap.det_conj gW eDual] at hd
  have hval_sum : quotientNewtonEndpoint p M hwf.2 U hU + subspaceNewtonEndpoint p Ddual hwfD.2 W
    hW = 0 := by
    simp only [quotientNewtonEndpoint, subspaceNewtonEndpoint, aprPadicVal_eq]
    change padicValRat p (LinearMap.det gQ) + padicValRat p (LinearMap.det gW) = 0
    rw [← padicValRat.mul (right_ne_zero_of_mul (frob_det_eq_restrict_mul_quotient M hU ▸ hwf.2))
      (left_ne_zero_of_mul (frob_det_eq_restrict_mul_quotient Ddual hW ▸ hwfD.2)), hd,
      padicValRat.one]
  linarith [subspace_add_quotient_newtonEndpoint p M hwf.2 U hU]
/-- Dual subspace polygon-defect identity `Δ_NH(W) = Δ_NH(W^⊥) - Δ_NH(D)`. -/
theorem dual_subspacePolygonDefect_eq (M : FilteredPhiModule ℚ d) (hwf : IsWellFormedFilteredPhi M)
  (W : Submodule ℚ (Fin d → ℚ)) (hW : IsPhiStable (dualFilteredPhi M hwf.2.isUnit) W) : ∃ hU :
  IsPhiStable M (orthAnnihilator W), subspacePolygonDefect p (dualFilteredPhi M hwf.2.isUnit)
  (dualFilteredPhi_isWellFormed M hwf).2 W hW = subspacePolygonDefect p M hwf.2 (orthAnnihilator W)
  hU - newtonHodgeDefect p M hwf.2 := by
  rcases orthAnnihilator_isPhiStable_and_newton p M hwf W hW with ⟨hU, hN⟩
  refine ⟨hU, ?_⟩
  unfold subspacePolygonDefect newtonHodgeDefect
  linarith [dual_subspaceHodgeEndpoint M hwf W]
/-- Dual closure: if `M` is weakly admissible, then `dualFilteredPhi M` is weakly admissible. -/
theorem dual_weaklyAdmissible (M : FilteredPhiModule ℚ d) (hwa : IsWeaklyAdmissible p M) : ∃ hwf :
  IsWellFormedFilteredPhi M, IsWeaklyAdmissible p (dualFilteredPhi M hwf.2.isUnit) := by
  rcases (isWeaklyAdmissible_iff_defect_nonneg p M).mp hwa with ⟨hwf, hbal0, hsub⟩
  refine ⟨hwf, (isWeaklyAdmissible_iff_defect_nonneg p _).mpr ⟨dualFilteredPhi_isWellFormed M hwf,
    ?_, fun W hW ↦ ?_⟩⟩
  · unfold newtonHodgeDefect at hbal0 ⊢
    rw [newtonValEndpoint_dual p M hwf, modHodgeEndpoint_dual M hwf]
    omega
  · rcases dual_subspacePolygonDefect_eq p M hwf W hW with ⟨hU, hdef⟩
    linarith [hsub (orthAnnihilator W) hU]
end DualFilteredPhiQ
section CrystallinePeriodBound
/-- Crystalline Frobenius-invariant `Fil^0` subspace `V_cris = F₀ ⊓ {x | φ_E(x) = x}`. -/
def crisInvariants {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E] (F₀ : Submodule
  K E) (φE : E →ₗ[K] E) : Submodule K E := F₀ ⊓ LinearMap.eqLocus φE LinearMap.id
/-- Inclusion `crisInvariants F₀ φE ≤ F₀` into the `0`-th filtration step. -/
theorem crisInvariants_le_filZero {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]
  (F₀ : Submodule K E) (φE : E →ₗ[K] E) : crisInvariants F₀ φE ≤ F₀ := inf_le_left
/-- Fontaine's dimension bound `finrank K V_cris ≤ finrank K V` for injective comparisons. -/
theorem crisInvariants_finrank_le {K : Type*} [Field K] {E V : Type*} [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {F₀ : Submodule K E} {φE : E →ₗ[K] E} (α :
  ↥(crisInvariants F₀ φE) →ₗ[K] V) (hinj : Function.Injective α) : Module.finrank K
  ↥(crisInvariants F₀ φE) ≤ Module.finrank K V := LinearMap.finrank_le_finrank_of_injective hinj
/-- Admissibility predicate `Function.Injective α ∧ finrank V_cris = finrank V`. -/
def IsCrisAdmissibleComparison {K : Type*} [Field K] {E V : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] {F₀ : Submodule K E} {φE : E →ₗ[K] E}
    (α : ↥(crisInvariants F₀ φE) →ₗ[K] V) : Prop :=
  Function.Injective α ∧ Module.finrank K ↥(crisInvariants F₀ φE) = Module.finrank K V
/-- Equality `dim_K V_cris = dim_K V` on an injective comparison `α` holds iff `α` is bijective. -/
theorem isCrisAdmissibleComparison_iff_bijective {K : Type*} [Field K] {E V : Type*} [AddCommGroup
  E] [Module K E] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {F₀ : Submodule K E} {φE :
  E →ₗ[K] E} (α : ↥(crisInvariants F₀ φE) →ₗ[K] V) : IsCrisAdmissibleComparison α ↔
  Function.Bijective α := by
  refine ⟨fun ⟨hinj, hdim⟩ ↦ ?_, fun hbij ↦ ⟨hbij.1, (LinearEquiv.ofBijective α hbij).finrank_eq⟩⟩
  have _ : Module.Finite K ↥(crisInvariants F₀ φE) := Module.Finite.of_injective α hinj
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
/-- Concrete two-step crystalline invariant space `V_cris(M) ≤ (Fin d → ℚ) × (Fin d → ℚ)`. -/
def twoStepCrisInvariants (p : ℕ) [Fact p.Prime] {d : ℕ} (M : FilteredPhiModule ℚ d) : Submodule ℚ
  ((Fin d → ℚ) × (Fin d → ℚ)) := crisInvariants ((M.fil 0).comap (LinearMap.fst ℚ (Fin d → ℚ) (Fin
  d → ℚ)) ⊓ (M.fil 1).comap (LinearMap.snd ℚ (Fin d → ℚ) (Fin d → ℚ))) (LinearMap.prodMap (frobLin
  M) ((tateScaleUnit p 1).val • frobLin M))
/-- Period comparison summation map `(x₀, x₁) ↦ x₀ + x₁` from `V_cris(M)` to `Fin d → ℚ`. -/
def crisEvalComparison (p : ℕ) [Fact p.Prime] {d : ℕ} (M : FilteredPhiModule ℚ d) :
  ↥(twoStepCrisInvariants p M) →ₗ[ℚ] (Fin d → ℚ) := (LinearMap.fst ℚ (Fin d → ℚ) (Fin d → ℚ) +
  LinearMap.snd ℚ (Fin d → ℚ) (Fin d → ℚ)).comp (twoStepCrisInvariants p M).subtype
private theorem crisEvalComparison_injective (p : ℕ) [Fact p.Prime] {d : ℕ} (M : FilteredPhiModule
  ℚ d) : Function.Injective (crisEvalComparison p M) := by
  refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun ⟨⟨x₀, x₁⟩, _, hφ⟩ hker ↦ ?_)
  have hx₁ : x₁ = -x₀ := eq_neg_of_add_eq_zero_right hker
  have h0 : frobLin M x₀ = x₀ := congrArg Prod.fst hφ
  have h1 : (tateScaleUnit p 1).val • frobLin M x₁ = x₁ := congrArg Prod.snd hφ
  rw [hx₁, map_neg, h0, smul_neg, neg_inj] at h1
  have hsub : ((tateScaleUnit p 1).val - 1) • x₀ = 0 := by rw [sub_smul, h1, one_smul, sub_self]
  have hne : (tateScaleUnit p 1).val - 1 ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
    have hv := congrArg (padicValRat p) heq
    rw [padicValRat_tateScaleUnit, padicValRat.one] at hv
    omega
  have hx₀ : x₀ = 0 := (smul_eq_zero.mp hsub).resolve_left hne
  exact Subtype.ext (Prod.ext hx₀ (by simp [hx₁, hx₀]))
/-- Unconditional two-step crystalline dimension bound `finrank ℚ V_cris(M) ≤ d`. -/
theorem twoStepCrisInvariants_finrank_le (p : ℕ) [Fact p.Prime] {d : ℕ} (M : FilteredPhiModule ℚ d)
  : Module.finrank ℚ ↥(twoStepCrisInvariants p M) ≤ d := (crisInvariants_finrank_le
  (crisEvalComparison p M) (crisEvalComparison_injective p M)).trans_eq (Module.finrank_fin_fun ℚ)
/-- Standard decreasing step filtration jumping from `⊤` at `0` to `S` on `[1, w]` and `⊥` above. -/
def stepOneFil {K : Type*} [Field K] {d : ℕ} (S : Submodule K (Fin d → K)) (w i : ℤ) : Submodule K
  (Fin d → K) := if i ≤ 0 then ⊤ else if i ≤ w then S else ⊥
private theorem stepOneFil_isDec {K : Type*} [Field K] {d : ℕ} (S : Submodule K (Fin d → K))
    (w : ℤ) : IsDecFiltration (stepOneFil S w) := fun i j hij ↦ by
  by_cases hi0 : i ≤ 0
  · simp [stepOneFil, hi0]
  · by_cases hjw : j ≤ w
    · simp [stepOneFil, hi0, show ¬ j ≤ 0 by omega, le_trans hij hjw, hjw]
    · simp [stepOneFil, show ¬ j ≤ 0 by omega, hjw]
private theorem stepOneFil_isBounded {K : Type*} [Field K] {d : ℕ} (S : Submodule K (Fin d → K)) {w
  a b : ℤ} (ha : a ≤ 0) (hw : 0 ≤ w) (hb : w < b) : IsBoundedFiltration (stepOneFil S w) a b :=
  ⟨stepOneFil_isDec S w, ⟨by omega, by simp [stepOneFil, ha],
    by simp [stepOneFil, show ¬ b ≤ 0 by omega, show ¬ b ≤ w by omega]⟩⟩
/-- Filtration predicates satisfied by `stepOneFil S w` on `[a, b]` (`a ≤ 0 ≤ w < b`). -/
theorem stepOneFil_filtration_props {K : Type*} [Field K] {d : ℕ} (S : Submodule K (Fin d → K)) {w
  a b : ℤ} (ha : a ≤ 0) (hw : 0 ≤ w) (hb : w < b) : IsDecFiltration (stepOneFil S w) ∧
  IsSupportedOn (stepOneFil S w) a b ∧ IsBoundedFiltration (stepOneFil S w) a b :=
  ⟨stepOneFil_isDec S w, (stepOneFil_isBounded S ha hw hb).2, stepOneFil_isBounded S ha hw hb⟩
/-- Closed formula `hodgeEndpoint (stepOneFil S w) a b = w · finrank S` (`a ≤ 0 ≤ w < b`). -/
theorem stepOneFil_hodgeEndpoint {K : Type*} [Field K] {d : ℕ} (S : Submodule K (Fin d → K)) {w a b
  : ℤ} (ha : a ≤ 0) (hw : 0 ≤ w) (hb : w < b) : hodgeEndpoint (stepOneFil S w) a b = w *
  (Module.finrank K ↥S : ℤ) := by
  have hb0 := stepOneFil_isBounded S (le_rfl : (0 : ℤ) ≤ 0) hw (by omega : w < w + 1)
  rw [hodgeEndpoint_window_invariant hb0 ha (by omega : w + 1 ≤ b),
    hodgeEndpoint_eq_add_sum_finrank hb0, Finset.sum_congr rfl fun i hi ↦ congrArg
      (fun T : Submodule K (Fin d → K) ↦ (Module.finrank K ↥T : ℤ)) (by
        rw [Finset.mem_Ico] at hi
        simp [stepOneFil, show ¬ i ≤ 0 by omega, show i ≤ w by omega] : stepOneFil S w i = S),
    Finset.sum_const, Int.card_Ico]
  simp only [zero_mul, zero_add, nsmul_eq_mul, show ((w + 1 - 1).toNat : ℤ) = w by omega]
end CrystallinePeriodBound
end NumberTheory.EulerSystems.AdmissiblePolygonRule
