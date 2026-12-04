/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Nonsmooth Semialgebraic Kurdyka–Łojasiewicz Theorem

This module defines semialgebraic extended-real functions `VariationalAnalysis.IsSemialgebraicEReal`
on `Fin n → ℝ`, develops their closure calculus (coerced semialgebraic maps, polynomials, indicators
of semialgebraic sets, sums, linear pullbacks, and coordinate reindexings), and proves the
**Bolte–Daniilidis–Lewis (2007) Nonsmooth Semialgebraic Kurdyka–Łojasiewicz Theorem** in Lean with
standard axioms
via Miller's power-law valuation theorem and definable Skolem curve selection.

## Main declarations

- `VariationalAnalysis.IsSemialgebraicEReal`, `isSemialgebraicEReal_def`,
  `isSemialgebraicEReal_iff`, `isSemialgebraicEReal_const`, `isSemialgebraicEReal_coe`,
  `isSemialgebraicEReal_coe_fin1`, `isSemialgebraicEReal_mvPolynomial`,
  `isSemialgebraicEReal_charIndicator`, `isSemialgebraicEReal_add`,
  `isSemialgebraicEReal_comp_linearMap`, `isSemialgebraicEReal_comp_linearEquiv`,
  `isSemialgebraicEReal_preimage_coord`.
- `VariationalAnalysis.exists_lojasiewiczProfile_subdiffKL_of_isSemialgebraicEReal`,
  `hasLocalSubdiffKLAt_of_isSemialgebraicEReal`, `isSubdiffKLFun_of_isSemialgebraicEReal`,
  `isSubdiffKLFun_of_isSemialgebraicEReal_comp`.
- `VariationalAnalysis.exists_nontrivial_isSemialgebraicEReal`,
  `exists_nontrivial_not_isSemialgebraicEReal`.
-/

@[expose] public section

open Filter Set MvPolynomial Real.OMinimalStructure
open scoped Topology NNReal

namespace VariationalAnalysis

/-! ### Semialgebraic Extended-Real Functions and Closure Calculus -/

section SemialgebraicEReal

/-- An extended-real function `φ : (Fin n → ℝ) → EReal` is *semialgebraic* if it never takes
`-∞` and its real graph `{(x, t) ∈ ℝ^(n + 1) | φ x = t}` is semialgebraic in the sense of
`TauCeti.IsSemialgebraic`. -/
def IsSemialgebraicEReal {n : ℕ} (φ : (Fin n → ℝ) → EReal) : Prop :=
  (∀ x, φ x ≠ ⊥) ∧
    TauCeti.IsSemialgebraic {z : Fin (n + 1) → ℝ | φ (Fin.init z) = (z (Fin.last n) : EReal)}

/-- Definitional unfolding of `VariationalAnalysis.IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_def {n : ℕ} (φ : (Fin n → ℝ) → EReal) :
    IsSemialgebraicEReal φ =
      ((∀ x, φ x ≠ ⊥) ∧
        TauCeti.IsSemialgebraic
          {z : Fin (n + 1) → ℝ | φ (Fin.init z) = (z (Fin.last n) : EReal)}) := rfl

/-- Simplification equivalence for `VariationalAnalysis.IsSemialgebraicEReal`. -/
@[simp, grind =]
theorem isSemialgebraicEReal_iff {n : ℕ} {φ : (Fin n → ℝ) → EReal} :
    IsSemialgebraicEReal φ ↔
      (∀ x, φ x ≠ ⊥) ∧
        TauCeti.IsSemialgebraic
          {z : Fin (n + 1) → ℝ | φ (Fin.init z) = (z (Fin.last n) : EReal)} := Iff.rfl

/-- Every constant finite function `fun _ ↦ (c : EReal)` is semialgebraic. -/
theorem isSemialgebraicEReal_const {n : ℕ} (c : ℝ) :
    IsSemialgebraicEReal (fun _ : Fin n → ℝ ↦ (c : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot c, ?_⟩
  convert TauCeti.isSemialgebraic_eval_eq_zero (X (Fin.last n) - C c) using 1
  ext z; simp [sub_eq_zero, eq_comm]

/-- Coercion of a scalar `TauCeti.IsSemialgebraicMap` (encoded with `Unit` codomain) to `EReal`
is `IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_coe {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : TauCeti.IsSemialgebraicMap (fun x (_ : Unit) ↦ f x)) :
    IsSemialgebraicEReal (fun x ↦ (f x : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  let σ : Fin n ⊕ Unit → Fin (n + 1) := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  convert (TauCeti.isSemialgebraicMap_def.1 hf).preimage_comp σ using 1
  ext z
  rw [mem_ofPred_eq, mem_preimage, TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
  simp only [mem_univ, true_and, EReal.coe_eq_coe_iff]
  have hcomp : (z ∘ σ) ∘ Sum.inl = Fin.init z := funext fun _ ↦ rfl
  rw [hcomp]; rfl

/-- Coercion of a scalar `TauCeti.IsSemialgebraicMap` (encoded with `Fin 1` codomain) to `EReal`
is `IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_coe_fin1 {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : TauCeti.IsSemialgebraicMap (fun x : Fin n → ℝ ↦ (![f x] : Fin 1 → ℝ))) :
    IsSemialgebraicEReal (fun x ↦ (f x : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  let σ : Fin n ⊕ Fin 1 → Fin (n + 1) := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  convert (TauCeti.isSemialgebraicMap_def.1 hf).preimage_comp σ using 1
  ext z
  rw [mem_ofPred_eq, mem_preimage, TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]
  simp only [mem_univ, true_and, EReal.coe_eq_coe_iff]
  have hcomp : (z ∘ σ) ∘ Sum.inl = Fin.init z := funext fun _ ↦ rfl
  rw [hcomp]
  exact ⟨fun h ↦ by ext i; fin_cases i; simpa [σ] using h,
    fun h ↦ by simpa [σ] using congrFun h 0⟩

/-- Every multivariate polynomial `MvPolynomial.eval · P` coerced to `EReal` is
`IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraicEReal (fun x : Fin n → ℝ ↦ (MvPolynomial.eval x P : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  convert TauCeti.isSemialgebraic_eval_eq_zero
    (MvPolynomial.rename Fin.castSucc P - X (Fin.last n)) using 1
  ext z
  simp only [mem_ofPred_eq, EReal.coe_eq_coe_iff, map_sub, eval_rename, eval_X, sub_eq_zero]; rfl

/-- The characteristic indicator `charIndicator S` of any semialgebraic set `S` is
`IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_charIndicator {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) :
    IsSemialgebraicEReal (charIndicator S) := by
  refine ⟨fun x ↦ charIndicator_ne_bot S x, ?_⟩
  convert (hS.preimage_comp Fin.castSucc).inter
    (TauCeti.isSemialgebraic_eval_eq_zero (X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℝ)) using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, eval_X]
  by_cases hz : Fin.init z ∈ S
  · have hz' : z ∘ Fin.castSucc ∈ S := hz
    simp only [charIndicator_of_mem hz, hz', true_and]
    rw [← EReal.coe_zero, EReal.coe_eq_coe_iff, eq_comm]
  · have hz' : z ∘ Fin.castSucc ∉ S := hz
    simp [charIndicator_of_notMem hz, hz']

/-- The pointwise sum of two `IsSemialgebraicEReal` functions is `IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_add {n : ℕ} {φ₁ φ₂ : (Fin n → ℝ) → EReal}
    (h₁ : IsSemialgebraicEReal φ₁) (h₂ : IsSemialgebraicEReal φ₂) :
    IsSemialgebraicEReal (fun x ↦ φ₁ x + φ₂ x) := by
  refine ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨h₁.1 x, h₂.1 x⟩, ?_⟩
  let D := Real.semialgebraicOMinimalStructure
  rw [← Real.mem_semialgebraicOMinimalStructure_definableSets_iff]
  change D.IsDefinable _
  have hG₁ : D.IsDefinable {z | φ₁ (Fin.init z) = (z (Fin.last n) : EReal)} :=
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff.2 h₁.2
  have hG₂ : D.IsDefinable {z | φ₂ (Fin.init z) = (z (Fin.last n) : EReal)} :=
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff.2 h₂.2
  let σ₁ : Fin (n + 1) → Fin ((n + 1) + 2) :=
    Fin.lastCases (Fin.natAdd (n + 1) 0) (fun i ↦ Fin.castAdd 2 i.castSucc)
  let σ₂ : Fin (n + 1) → Fin ((n + 1) + 2) :=
    Fin.lastCases (Fin.natAdd (n + 1) 1) (fun i ↦ Fin.castAdd 2 i.castSucc)
  let Psum : MvPolynomial (Fin ((n + 1) + 2)) ℝ :=
    X (Fin.natAdd (n + 1) 0) + X (Fin.natAdd (n + 1) 1) - X (Fin.castAdd 2 (Fin.last n))
  refine (((hG₁.preimage_coord σ₁).inter (hG₂.preimage_coord σ₂)).inter
    (IsDefinable.poly_zero D Psum)).exists_append.of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff, Psum, map_sub, map_add, eval_X, sub_eq_zero]
  have hinit₁ (y : Fin 2 → ℝ) : Fin.init (Fin.append z y ∘ σ₁) = Fin.init z :=
    funext fun i ↦ by simp [Fin.init, σ₁, Fin.append_left]
  have hinit₂ (y : Fin 2 → ℝ) : Fin.init (Fin.append z y ∘ σ₂) = Fin.init z :=
    funext fun i ↦ by simp [Fin.init, σ₂, Fin.append_left]
  have hlast₁ (y : Fin 2 → ℝ) : (Fin.append z y ∘ σ₁) (Fin.last n) = y 0 := by
    simp [σ₁, Fin.append_right]
  have hlast₂ (y : Fin 2 → ℝ) : (Fin.append z y ∘ σ₂) (Fin.last n) = y 1 := by
    simp [σ₂, Fin.append_right]
  constructor
  · rintro ⟨y, ⟨h1y, h2y⟩, hsum⟩
    rw [hinit₁, hlast₁] at h1y; rw [hinit₂, hlast₂] at h2y
    rw [Fin.append_right, Fin.append_right, Fin.append_left] at hsum
    rw [h1y, h2y, ← EReal.coe_add, hsum]
  · intro hadd
    have htop₁ : φ₁ (Fin.init z) ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.top_add_of_ne_bot (h₂.1 _)] at hadd; exact EReal.coe_ne_top _ hadd.symm
    have htop₂ : φ₂ (Fin.init z) ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.add_top_of_ne_bot (h₁.1 _)] at hadd; exact EReal.coe_ne_top _ hadd.symm
    refine ⟨![(φ₁ (Fin.init z)).toReal, (φ₂ (Fin.init z)).toReal],
      ⟨by rw [hinit₁, hlast₁]; exact (EReal.coe_toReal htop₁ (h₁.1 _)).symm,
       by rw [hinit₂, hlast₂]; exact (EReal.coe_toReal htop₂ (h₂.1 _)).symm⟩, ?_⟩
    rw [Fin.append_right, Fin.append_right, Fin.append_left]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact EReal.coe_eq_coe_iff.1 <| by
      rw [EReal.coe_add, EReal.coe_toReal htop₁ (h₁.1 _), EReal.coe_toReal htop₂ (h₂.1 _), hadd]

/-- Pullback of an `IsSemialgebraicEReal` function along any linear map
`L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)` is `IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_comp_linearMap {m n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : IsSemialgebraicEReal φ) (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    IsSemialgebraicEReal (fun x ↦ φ (L x)) := by
  refine ⟨fun x ↦ hφ.1 (L x), ?_⟩
  let p : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℝ :=
    Fin.lastCases (X (Fin.last m))
      (fun i ↦ ∑ j : Fin m, C (L (Pi.single j 1) i) * X j.castSucc)
  convert hφ.2.preimage_eval p using 1
  ext z
  simp only [mem_preimage, mem_ofPred_eq]
  have hinit : Fin.init (fun k ↦ MvPolynomial.eval z (p k)) = L (Fin.init z) := by
    ext i
    simp only [Fin.init, p, Fin.lastCases_castSucc, map_sum, map_mul, eval_C, eval_X]
    have hdecomp : Fin.init z = ∑ j : Fin m, (Fin.init z j) • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hdecomp, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]; rfl
  have hlast : MvPolynomial.eval z (p (Fin.last n)) = z (Fin.last m) := by simp [p]
  rw [hinit, hlast]

/-- Pullback of an `IsSemialgebraicEReal` function along a linear equivalence is
`IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_comp_linearEquiv {m n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : IsSemialgebraicEReal φ) (e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsSemialgebraicEReal (φ ∘ e) :=
  isSemialgebraicEReal_comp_linearMap hφ e.toLinearMap

/-- Pullback of an `IsSemialgebraicEReal` function along a coordinate reindexing `σ : Fin n → Fin m`
(including coordinate projections and embeddings) is `IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_preimage_coord {m n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : IsSemialgebraicEReal φ) (σ : Fin n → Fin m) :
    IsSemialgebraicEReal (fun x : Fin m → ℝ ↦ φ (x ∘ σ)) :=
  isSemialgebraicEReal_comp_linearMap hφ
    { toFun := fun x ↦ x ∘ σ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

end SemialgebraicEReal

/-! ### Coordinate Dual Representation and Fréchet Subdifferential Definability -/

section DefinableSubdiff

private def coordDual {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

private lemma coordDual_apply {n : ℕ} (v y : Fin n → ℝ) :
    coordDual v y = ∑ i : Fin n, v i * y i := by
  simp [coordDual, sum_apply, smul_eq_mul]

private lemma coordDual_of_clm {n : ℕ} (ξ : (Fin n → ℝ) →L[ℝ] ℝ) :
    coordDual (fun i ↦ ξ (Pi.single i 1)) = ξ := by
  ext y
  rw [coordDual_apply]
  have hdecomp : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hdecomp, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma norm_coordDual {n : ℕ} (v : Fin n → ℝ) :
    ‖coordDual v‖ = ∑ i : Fin n, |v i| := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun y ↦ ?_
    rw [coordDual_apply, Real.norm_eq_abs, Finset.sum_mul]
    calc |∑ i : Fin n, v i * y i|
        ≤ ∑ i : Fin n, |v i * y i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |v i| * |y i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin n, |v i| * ‖y‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i)
            (abs_nonneg _)
  · let y : Fin n → ℝ := fun i ↦ if 0 ≤ v i then 1 else -1
    have hy_norm : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
      dsimp [y]; split_ifs <;> simp
    have hval : coordDual v y = ∑ i : Fin n, |v i| := by
      rw [coordDual_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [y]; split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.1 h)]
    calc ∑ i : Fin n, |v i|
        = ‖coordDual v y‖ := by
          rw [hval, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      _ ≤ ‖coordDual v‖ * ‖y‖ := (coordDual v).le_opNorm y
      _ ≤ ‖coordDual v‖ * 1 := mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)
      _ = ‖coordDual v‖ := mul_one _

private lemma isDefinableFun_l1Norm {D : Real.OMinimalStructure} (n : ℕ) :
    D.IsDefinableFun Set.univ (fun v : Fin n → ℝ ↦ ∑ i : Fin n, |v i|) := by
  have hsum : ∀ s : Finset (Fin n),
      D.IsDefinableFun Set.univ (fun v : Fin n → ℝ ↦ ∑ i ∈ s, |v i|) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using IsDefinableFun.const (IsDefinable.univ D n) 0
    | insert a s ha ih =>
      exact ((IsDefinableFun.proj (IsDefinable.univ D n) a).abs.add ih).congr fun v _ ↦ by
        simp [Finset.sum_insert ha]
  exact hsum Finset.univ

private lemma real_le_mul_pi_norm_iff {n : ℕ} {A ε : ℝ} (hε : 0 < ε) (d : Fin n → ℝ) :
    A ≤ ε * ‖d‖ ↔ A ≤ 0 ∨ ∃ i : Fin n, A ≤ ε * d i ∨ A ≤ -(ε * d i) := by
  constructor
  · intro hle
    by_cases h0 : ‖d‖ = 0
    · left; rw [h0, mul_zero] at hle; exact hle
    · right
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact h0 (by rw [Pi.norm_def, hempty]; simp)
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j ↦ ‖d j‖₊)
      have hnorm : ‖d‖ = |d i| := by rw [Pi.norm_def, hi, coe_nnNorm, Real.norm_eq_abs]
      rw [hnorm] at hle
      refine ⟨i, ?_⟩
      rcases le_total 0 (d i) with hd | hd
      · left; rwa [abs_of_nonneg hd] at hle
      · right; rw [abs_of_nonpos hd] at hle; linarith
  · rintro (h0 | ⟨i, h1 | h2⟩)
    · exact h0.trans (mul_nonneg hε.le (norm_nonneg d))
    · have hd : d i ≤ ‖d‖ := (le_abs_self (d i)).trans
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i)
      exact h1.trans (mul_le_mul_of_nonneg_left hd hε.le)
    · have hd : -d i ≤ ‖d‖ := (neg_le_abs (d i)).trans
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i)
      calc A ≤ -(ε * d i) := h2
        _ = ε * (-d i) := by ring
        _ ≤ ε * ‖d‖ := mul_le_mul_of_nonneg_left hd hε.le

private lemma isDefinable_frechetSubdiff_graph {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : IsSemialgebraicEReal φ) :
    Real.semialgebraicOMinimalStructure.IsDefinable
      {z : Fin (n + n) → ℝ | coordDual (splitRight z) ∈ frechetSubdiff φ (splitLeft z)} := by
  let D := Real.semialgebraicOMinimalStructure
  let Gφ : Set (Fin (n + 1) → ℝ) := {z | φ (Fin.init z) = (z (Fin.last n) : EReal)}
  have hGφ : D.IsDefinable Gφ :=
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff.2 hφ.2
  let N : ℕ := (((n + n) + 1) + 1) + 1
  let ix : Fin n → Fin (N + (n + 1)) :=
    fun i ↦ Fin.castAdd (n + 1) (Fin.castAdd n i).castSucc.castSucc.castSucc
  let iv : Fin n → Fin (N + (n + 1)) :=
    fun i ↦ Fin.castAdd (n + 1) (Fin.natAdd n i).castSucc.castSucc.castSucc
  let ir : Fin (N + (n + 1)) := Fin.castAdd (n + 1) (Fin.last (n + n)).castSucc.castSucc
  let iε : Fin (N + (n + 1)) := Fin.castAdd (n + 1) (Fin.last ((n + n) + 1)).castSucc
  let iδ : Fin (N + (n + 1)) := Fin.castAdd (n + 1) (Fin.last (((n + n) + 1) + 1))
  let iy : Fin n → Fin (N + (n + 1)) := fun i ↦ Fin.natAdd N i.castSucc
  let is' : Fin (N + (n + 1)) := Fin.natAdd N (Fin.last n)
  let σd : Fin ((n + n) + 1) → Fin (N + (n + 1)) := Fin.lastCases iδ (Fin.addCases iy ix)
  let H₁ := {w : Fin (N + (n + 1)) → ℝ | w ∘ σd ∈
    {u : Fin ((n + n) + 1) → ℝ |
      dist (splitLeft (Fin.init u)) (splitRight (Fin.init u)) < u (Fin.last (n + n))}}
  let H₂ := {w : Fin (N + (n + 1)) → ℝ | w ∘ Fin.natAdd N ∈ Gφ}
  let Pdiff : MvPolynomial (Fin (N + (n + 1))) ℝ :=
    X ir + (∑ i : Fin n, X (iv i) * (X (iy i) - X (ix i))) - X is'
  let Q := {w : Fin (N + (n + 1)) → ℝ | MvPolynomial.eval w Pdiff ≤ 0} ∪
    ⋃ i : Fin n,
      ({w | MvPolynomial.eval w Pdiff ≤ MvPolynomial.eval w (X iε * (X (iy i) - X (ix i)))} ∪
       {w | MvPolynomial.eval w Pdiff ≤ MvPolynomial.eval w (-(X iε * (X (iy i) - X (ix i))))})
  have hBody : D.IsDefinable ((H₁ ∩ H₂)ᶜ ∪ Q) :=
    (((IsDefinable.dist_lt D n).preimage_coord σd).inter
      (hGφ.preimage_coord (Fin.natAdd N))).compl.union
      (((IsDefinable.poly_le D Pdiff 0).of_eq (by ext w; simp)).union
        (IsDefinable.iUnion_fin fun i ↦
          (IsDefinable.poly_le D Pdiff (X iε * (X (iy i) - X (ix i)))).union
            (IsDefinable.poly_le D Pdiff (-(X iε * (X (iy i) - X (ix i)))))))
  have hL3 := ((IsDefinable.const_lt_coord D 0 (Fin.last (((n + n) + 1) + 1))).inter
    hBody.forall_append).exists_snoc
  have hL4 :=
    ((IsDefinable.const_lt_coord D 0 (Fin.last ((n + n) + 1))).compl.union hL3).forall_snoc
  let σxr : Fin (n + 1) → Fin ((n + n) + 1) :=
    Fin.lastCases (Fin.last (n + n)) (fun i ↦ (Fin.castAdd n i).castSucc)
  refine ((hGφ.preimage_coord σxr).inter hL4).exists_snoc.of_eq (Set.ext fun z ↦ ?_)
  set x : Fin n → ℝ := splitLeft z
  set v : Fin n → ℝ := splitRight z
  have hxr : ∀ r : ℝ, Fin.snoc z r ∘ σxr = Fin.snoc x r := fun r ↦ by
    ext k; refine Fin.lastCases (by simp [σxr]) (fun i ↦ by
      simp only [Function.comp_apply, σxr, Fin.lastCases_castSucc, Fin.snoc_castSucc]; rfl) k
  have hbody_iff : ∀ (r ε δ : ℝ) (ys : Fin (n + 1) → ℝ),
      Fin.append (Fin.snoc (Fin.snoc (Fin.snoc z r) ε) δ) ys ∈ (H₁ ∩ H₂)ᶜ ∪ Q ↔
      (dist (Fin.init ys) x < δ → φ (Fin.init ys) = (ys (Fin.last n) : EReal) →
        (r + (∑ i : Fin n, v i * (Fin.init ys i - x i)) - ys (Fin.last n) ≤ 0 ∨
          ∃ i : Fin n,
            r + (∑ j : Fin n, v j * (Fin.init ys j - x j)) - ys (Fin.last n) ≤
              ε * (Fin.init ys i - x i) ∨
            r + (∑ j : Fin n, v j * (Fin.init ys j - x j)) - ys (Fin.last n) ≤
              -(ε * (Fin.init ys i - x i)))) := fun r ε δ ys ↦ by
    set w := Fin.append (Fin.snoc (Fin.snoc (Fin.snoc z r) ε) δ) ys
    have hw_x (i : Fin n) : w (ix i) = x i := by
      simp only [w, ix, Fin.append_left, Fin.snoc_castSucc]; rfl
    have hw_v (i : Fin n) : w (iv i) = v i := by
      simp only [w, iv, Fin.append_left, Fin.snoc_castSucc]; rfl
    have hw_r : w ir = r := by simp [w, ir, Fin.append_left]
    have hw_ε : w iε = ε := by simp [w, iε, Fin.append_left]
    have hw_δ : w iδ = δ := by simp [w, iδ, Fin.append_left]
    have hw_y (i : Fin n) : w (iy i) = Fin.init ys i := Fin.append_right _ ys i.castSucc
    have hw_s : w is' = ys (Fin.last n) := Fin.append_right _ ys (Fin.last n)
    have hσd_L : splitLeft (Fin.init (w ∘ σd)) = Fin.init ys := funext fun i ↦ by
      change w (σd (Fin.castAdd n i).castSucc) = _
      dsimp only [σd]; rw [Fin.lastCases_castSucc, Fin.addCases_left, hw_y]
    have hσd_R : splitRight (Fin.init (w ∘ σd)) = x := funext fun i ↦ by
      change w (σd (Fin.natAdd n i).castSucc) = _
      dsimp only [σd]; rw [Fin.lastCases_castSucc, Fin.addCases_right, hw_x]
    have hσd_last : (w ∘ σd) (Fin.last (n + n)) = δ := by
      change w (σd (Fin.last (n + n))) = _; dsimp only [σd]; rw [Fin.lastCases_last, hw_δ]
    have hH₂_iff : w ∈ H₂ ↔ φ (Fin.init ys) = (ys (Fin.last n) : EReal) := by
      have : w ∘ Fin.natAdd N = ys := funext fun k ↦ Fin.append_right _ _ k
      change w ∘ Fin.natAdd N ∈ Gφ ↔ _; rw [this]; rfl
    have hPdiff : MvPolynomial.eval w Pdiff =
        r + (∑ i : Fin n, v i * (Fin.init ys i - x i)) - ys (Fin.last n) := by
      simp only [Pdiff, map_sub, map_add, map_sum, map_mul, eval_X, hw_r, hw_v, hw_y, hw_x, hw_s]
    have hH₁_iff : w ∈ H₁ ↔ dist (Fin.init ys) x < δ := by
      change dist (splitLeft (Fin.init (w ∘ σd))) (splitRight (Fin.init (w ∘ σd))) <
        (w ∘ σd) (Fin.last (n + n)) ↔ _
      rw [hσd_L, hσd_R, hσd_last]
    have hQ_iff : w ∈ Q ↔
        (r + (∑ i : Fin n, v i * (Fin.init ys i - x i)) - ys (Fin.last n) ≤ 0 ∨
          ∃ i : Fin n,
            r + (∑ j : Fin n, v j * (Fin.init ys j - x j)) - ys (Fin.last n) ≤
              ε * (Fin.init ys i - x i) ∨
            r + (∑ j : Fin n, v j * (Fin.init ys j - x j)) - ys (Fin.last n) ≤
              -(ε * (Fin.init ys i - x i))) := by
      simp only [Q, mem_union, mem_iUnion]
      change (MvPolynomial.eval w Pdiff ≤ 0 ∨
        ∃ i : Fin n,
          MvPolynomial.eval w Pdiff ≤ MvPolynomial.eval w (X iε * (X (iy i) - X (ix i))) ∨
          MvPolynomial.eval w Pdiff ≤ MvPolynomial.eval w (-(X iε * (X (iy i) - X (ix i))))) ↔ _
      simp only [hPdiff, map_neg, map_mul, map_sub, eval_X, hw_ε, hw_y, hw_x]
    rw [mem_union, mem_compl_iff, mem_inter_iff, hH₁_iff, hH₂_iff, hQ_iff]
    exact ⟨fun h ha hb ↦ h.elim (fun hab ↦ False.elim (hab ⟨ha, hb⟩)) id,
      fun h ↦ (em (dist (Fin.init ys) x < δ ∧
        φ (Fin.init ys) = (ys (Fin.last n) : EReal))).elim
        (fun hab ↦ Or.inr (h hab.1 hab.2)) Or.inl⟩
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, Fin.snoc_last,
    hxr, Gφ, Fin.init_snoc, not_lt]
  rw [mem_frechetSubdiff_iff_exists_pos]
  constructor
  · rintro ⟨r, hφx, hall⟩
    refine ⟨hφ.1 x, by rw [hφx]; exact EReal.coe_ne_top r, fun ε hε ↦ ?_⟩
    rcases hall ε with hle0 | ⟨δ, hδ, hys⟩
    · exact absurd hε hle0.not_gt
    · refine ⟨δ, hδ, fun y hy_norm ↦ ?_⟩
      generalize hφy : φ y = zy
      induction zy with
      | bot => exact False.elim (hφ.1 y hφy)
      | top => exact le_top
      | coe s =>
        have hstep := (hbody_iff r ε δ (Fin.snoc y s)).1 (hys (Fin.snoc y s))
        rw [Fin.init_snoc, Fin.snoc_last] at hstep
        have hle := (real_le_mul_pi_norm_iff hε (y - x)).2
          (hstep (by simpa [dist_eq_norm] using hy_norm) hφy)
        rw [hφx, EReal.toReal_coe, EReal.coe_le_coe_iff, coordDual_apply]
        change r + (∑ i : Fin n, v i * (y i - x i)) - ε * ‖y - x‖ ≤ s
        linarith
  · rintro ⟨hbot, htop, hall⟩
    refine ⟨(φ x).toReal, (EReal.coe_toReal htop hbot).symm, fun ε ↦ ?_⟩
    by_cases hε : 0 < ε
    · right
      obtain ⟨δ, hδ, hball⟩ := hall ε hε
      refine ⟨δ, hδ, fun ys ↦ (hbody_iff (φ x).toReal ε δ ys).2 fun hdist hφy ↦ ?_⟩
      have hineq := hball (Fin.init ys) (by simpa [dist_eq_norm] using hdist)
      rw [hφy, EReal.coe_le_coe_iff, coordDual_apply] at hineq
      have hineq' : (φ x).toReal + (∑ i : Fin n, v i * (Fin.init ys i - x i)) -
          ε * ‖Fin.init ys - x‖ ≤ ys (Fin.last n) := hineq
      exact (real_le_mul_pi_norm_iff hε (Fin.init ys - x)).1 (by linarith)
    · exact Or.inl (not_lt.1 hε)

private lemma isDefinableFun_fiber_sInf {n : ℕ} {δ₀ : ℝ}
    {A : Set (Fin (1 + (n + n)) → ℝ)}
    (hA : Real.semialgebraicOMinimalStructure.IsDefinable A)
    (hsub : ∀ t ∈ Set.Ioo 0 δ₀, ∃ z : Fin (n + n) → ℝ, Fin.append ![t] z ∈ A) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun
      {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀}
      (fun u ↦ sInf {r : ℝ | ∃ z : Fin (n + n) → ℝ,
        Fin.append ![u 0] z ∈ A ∧ r = ∑ i : Fin n, |splitRight z i|}) := by
  let D := Real.semialgebraicOMinimalStructure
  let l1 : (Fin n → ℝ) → ℝ := fun v ↦ ∑ i : Fin n, |v i|
  have hl1_def : D.IsDefinableFun Set.univ l1 := isDefinableFun_l1Norm n
  let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
  have hU₀ : D.IsDefinable U₀ :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
  let σA₁ : Fin (1 + (n + n)) → Fin (2 + (n + n)) :=
    Fin.addCases (fun _ ↦ Fin.castAdd (n + n) 0) (fun j ↦ Fin.natAdd 2 j)
  have hlb : D.IsDefinable {u : Fin 2 → ℝ | ∀ z : Fin (n + n) → ℝ,
      Fin.append ![u 0] z ∈ A → u 1 ≤ l1 (splitRight z)} := by
    have hcomp_l1 : D.IsDefinableFun Set.univ
        (fun w : Fin (2 + (n + n)) → ℝ ↦ l1 (splitRight (splitRight w))) :=
      hl1_def.comp_map ⟨IsDefinable.univ D _, fun i ↦
        IsDefinableFun.proj (IsDefinable.univ D _) (Fin.natAdd 2 (Fin.natAdd n i))⟩
        (fun _ _ ↦ trivial)
    have hle_set : D.IsDefinable {w : Fin (2 + (n + n)) → ℝ |
        w (Fin.castAdd (n + n) 1) ≤ l1 (splitRight (splitRight w))} :=
      (IsDefinable.le_fun (IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd (n + n) 1))
        hcomp_l1).of_eq (by ext w; simp)
    refine (((hA.preimage_coord σA₁).compl).union hle_set).forall_append.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Fin.append_left, splitRight_append]
    refine forall_congr' fun z ↦ ?_
    have hσeq : Fin.append u z ∘ σA₁ = Fin.append ![u 0] z := by
      ext k; refine Fin.addCases (fun i ↦ by fin_cases i; simp [σA₁, Fin.append_left])
        (fun j ↦ by simp [σA₁, Fin.append_right]) k
    rw [hσeq]; tauto
  let σA₂ : Fin (1 + (n + n)) → Fin (3 + (n + n)) :=
    Fin.addCases (fun _ ↦ Fin.castAdd (n + n) 0) (fun j ↦ Fin.natAdd 3 j)
  have hub : D.IsDefinable {u : Fin 2 → ℝ | ∀ ε > (0 : ℝ), ∃ z : Fin (n + n) → ℝ,
      Fin.append ![u 0] z ∈ A ∧ l1 (splitRight z) < u 1 + ε} := by
    have hcomp_l1 : D.IsDefinableFun Set.univ
        (fun w : Fin (3 + (n + n)) → ℝ ↦ l1 (splitRight (splitRight w))) :=
      hl1_def.comp_map ⟨IsDefinable.univ D _, fun i ↦
        IsDefinableFun.proj (IsDefinable.univ D _) (Fin.natAdd 3 (Fin.natAdd n i))⟩
        (fun _ _ ↦ trivial)
    have hsum_fun : D.IsDefinableFun Set.univ
        (fun w : Fin (3 + (n + n)) → ℝ ↦
          w (Fin.castAdd (n + n) 1) + w (Fin.castAdd (n + n) (Fin.last 2))) :=
      (IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd (n + n) 1)).add
        (IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd (n + n) (Fin.last 2)))
    have hlt_set : D.IsDefinable {w : Fin (3 + (n + n)) → ℝ |
        l1 (splitRight (splitRight w)) <
          w (Fin.castAdd (n + n) 1) + w (Fin.castAdd (n + n) (Fin.last 2))} :=
      (IsDefinable.lt_fun hcomp_l1 hsum_fun).of_eq (by ext w; simp)
    have hex_z := ((hA.preimage_coord σA₂).inter hlt_set).exists_append
    refine ((IsDefinable.const_lt_coord D 0 (Fin.last 2)).compl.union hex_z).forall_snoc.of_eq
      (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, Fin.snoc_last]
    refine forall_congr' fun ε ↦ ?_
    have hiff : (∃ z : Fin (n + n) → ℝ, Fin.append (Fin.snoc u ε) z ∘ σA₂ ∈ A ∧
        l1 (splitRight (splitRight (Fin.append (Fin.snoc u ε) z))) <
          Fin.append (Fin.snoc u ε) z (Fin.castAdd (n + n) 1) +
          Fin.append (Fin.snoc u ε) z (Fin.castAdd (n + n) (Fin.last 2))) ↔
      (∃ z : Fin (n + n) → ℝ, Fin.append ![u 0] z ∈ A ∧ l1 (splitRight z) < u 1 + ε) := by
      refine exists_congr fun z ↦ ?_
      have hσeq : Fin.append (Fin.snoc u ε) z ∘ σA₂ = Fin.append ![u 0] z := by
        ext k; refine Fin.addCases (fun i ↦ by
          fin_cases i; change Fin.append (Fin.snoc u ε) z (Fin.castAdd (n + n) 0) = u 0
          rw [Fin.append_left]; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) ε u 0)
          (fun j ↦ by simp [σA₂, Fin.append_right]) k
      have h1 : Fin.append (Fin.snoc u ε) z (Fin.castAdd (n + n) 1) = u 1 := by
        rw [Fin.append_left]; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) ε u 1
      have h2 : Fin.append (Fin.snoc u ε) z (Fin.castAdd (n + n) (Fin.last 2)) = ε := by
        rw [Fin.append_left]; exact Fin.snoc_last (α := fun _ ↦ ℝ) ε u
      rw [hσeq, h1, h2, splitRight_append]
    rw [hiff]; tauto
  refine ((hU₀.preimage_coord Fin.castSucc).inter (hlb.inter hub)).of_eq (Set.ext fun u ↦ ?_)
  change (Fin.init u ∈ U₀ ∧
      (∀ z : Fin (n + n) → ℝ, Fin.append ![u 0] z ∈ A → u 1 ≤ l1 (splitRight z)) ∧
      (∀ ε > (0 : ℝ), ∃ z : Fin (n + n) → ℝ,
        Fin.append ![u 0] z ∈ A ∧ l1 (splitRight z) < u 1 + ε)) ↔
    (Fin.init u ∈ U₀ ∧ u 1 = sInf {r : ℝ | ∃ z : Fin (n + n) → ℝ,
      Fin.append ![u 0] z ∈ A ∧ r = l1 (splitRight z)})
  refine and_congr_right fun hu0 ↦ ?_
  have hne : ({r : ℝ | ∃ z : Fin (n + n) → ℝ,
      Fin.append ![u 0] z ∈ A ∧ r = l1 (splitRight z)}).Nonempty := by
    obtain ⟨z, hz⟩ := hsub (u 0) hu0; exact ⟨l1 (splitRight z), z, hz, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ z : Fin (n + n) → ℝ,
      Fin.append ![u 0] z ∈ A ∧ r = l1 (splitRight z)} :=
    ⟨0, by rintro _ ⟨z, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm (le_csInf hne (by rintro _ ⟨z, hz, rfl⟩; exact h1 z hz))
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨z, hz, hlt⟩ := h2 ε hε
    exact (csInf_le hbdd ⟨z, hz, rfl⟩).trans hlt.le
  · intro heq; rw [heq]
    refine ⟨fun z hz ↦ csInf_le hbdd ⟨z, hz, rfl⟩, fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
    exact ⟨z, hz, hlt⟩

private lemma exists_skolem_curve_of_fiber_sInf {n : ℕ} {δ₀ : ℝ}
    {A : Set (Fin (1 + (n + n)) → ℝ)} {g : ℝ → ℝ}
    (hA : Real.semialgebraicOMinimalStructure.IsDefinable A)
    (hg_def : Real.semialgebraicOMinimalStructure.IsDefinableFun
      {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ g (u 0)))
    (hex : ∀ t ∈ Set.Ioo 0 δ₀, ∃ z : Fin (n + n) → ℝ,
      Fin.append ![t] z ∈ A ∧ ∑ i : Fin n, |splitRight z i| ≤ 2 * g t + t) :
    ∃ s : (Fin 1 → ℝ) → (Fin (n + n) → ℝ),
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ s ∧
      ∀ t ∈ Set.Ioo 0 δ₀,
        Fin.append ![t] (s ![t]) ∈ A ∧
        ∑ i : Fin n, |splitRight (s ![t]) i| ≤ 2 * g t + t := by
  let D := Real.semialgebraicOMinimalStructure
  let W : Set (Fin (1 + (n + n)) → ℝ) := {w | 0 < w 0 ∧ w 0 < δ₀}
  have hW : D.IsDefinable W :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
  have hl1_W : D.IsDefinableFun W (fun w ↦ ∑ i : Fin n, |splitRight (splitRight w) i|) :=
    (isDefinableFun_l1Norm (D := D) n).comp_map
      ⟨hW, fun i ↦ IsDefinableFun.proj hW (Fin.natAdd 1 (Fin.natAdd n i))⟩ (fun _ _ ↦ trivial)
  have hg_W : D.IsDefinableFun W (fun w ↦ g (w 0)) :=
    hg_def.comp_map (f := fun w : Fin (1 + (n + n)) → ℝ ↦ ![w 0])
      ⟨hW, fun i ↦ by fin_cases i; exact IsDefinableFun.proj hW 0⟩ (fun _ hw ↦ hw)
  have hrhs_W : D.IsDefinableFun W (fun w ↦ 2 * g (w 0) + w 0) :=
    ((IsDefinableFun.const hW 2).mul hg_W).add (IsDefinableFun.proj hW 0)
  have hB : D.IsDefinable {w : Fin (1 + (n + n)) → ℝ | w 0 ∈ Set.Ioo 0 δ₀ ∧ w ∈ A ∧
      ∑ i : Fin n, |splitRight (splitRight w) i| ≤ 2 * g (w 0) + w 0} :=
    (hA.inter (IsDefinable.le_fun hl1_W hrhs_W)).of_eq (by
      ext w; simp only [W, mem_inter_iff, mem_ofPred_eq, mem_Ioo]; tauto)
  obtain ⟨s, hs_map, hs_sel⟩ := exists_definableMap_skolem (p := 1) (m := n + n) hB
  refine ⟨s, hs_map, fun t ht ↦ ?_⟩
  have h0 (z : Fin (n + n) → ℝ) : Fin.append ![t] z 0 = t := rfl
  obtain ⟨z, hzA, hzle⟩ := hex t ht
  have hsel := hs_sel ![t] ⟨z, ht, hzA, by rw [h0 z, splitRight_append]; exact hzle⟩
  exact ⟨hsel.2.1, by have h2 := hsel.2.2; rw [h0, splitRight_append] at h2; exact h2⟩

end DefinableSubdiff

/-! ### 1D O-Minimal Asymptotics Helpers -/

section OMinimalHelpers

private lemma isEventuallyDefinableFun_inv {D : Real.OMinimalStructure} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {f : ℝ → ℝ}
    (hf : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ f (u 0))) :
    D.IsEventuallyDefinableFun (fun u ↦ f u⁻¹) := by
  let U : Set (Fin 1 → ℝ) := {u | δ₀⁻¹ < u 0}
  have hU : D.IsDefinable U := IsDefinable.const_lt_coord D δ₀⁻¹ 0
  have hinv : D.IsDefinableMap U (fun u : Fin 1 → ℝ ↦ ![(u 0)⁻¹]) :=
    ⟨hU, fun i ↦ by
      fin_cases i
      exact (IsDefinableFun.proj hU 0).inv fun _ hu ↦ ((inv_pos.2 hδ₀).trans hu).ne'⟩
  refine ⟨δ₀⁻¹, hf.comp_map hinv fun _ hu ↦ ?_⟩
  have hpos : (0 : ℝ) < _ := (inv_pos.2 hδ₀).trans hu
  exact ⟨inv_pos.2 hpos, (inv_lt_comm₀ hpos hδ₀).2 hu⟩

private lemma exists_Ioo_disjoint_biUnion_of_finite {α : Type*} {s : Set α} (hs : s.Finite)
    {f : α → Set ℝ} (hf : ∀ a ∈ s, ∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ f a = ∅) :
    ∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ (⋃ a ∈ s, f a) = ∅ := by
  classical
  by_cases hne : hs.toFinset.Nonempty
  · choose δ hδ hdisj using fun a (ha : a ∈ s) ↦ hf a ha
    refine ⟨hs.toFinset.inf' hne (fun a ↦ if h : a ∈ s then δ a h else 1),
      (Finset.lt_inf'_iff hne).2 fun a ha ↦ by simp [hs.mem_toFinset.1 ha, hδ],
      Set.eq_empty_of_forall_notMem fun x ⟨hx, hxu⟩ ↦ ?_⟩
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 hxu
    have hle := Finset.inf'_le (fun b ↦ if h : b ∈ s then δ b h else 1) (hs.mem_toFinset.2 ha)
    simp only [ha, ↓reduceDIte] at hle
    exact Set.notMem_empty x <| hdisj a ha ▸ ⟨⟨hx.1, hx.2.trans_le hle⟩, hxa⟩
  · refine ⟨1, one_pos, Set.eq_empty_of_forall_notMem fun x ⟨_, hxu⟩ ↦ ?_⟩
    obtain ⟨a, ha, _⟩ := Set.mem_iUnion₂.1 hxu
    exact hne ⟨a, hs.mem_toFinset.2 ha⟩

private lemma exists_Ioo_disjoint_or_subset_of_fupi {S : Set ℝ}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) :
    ∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ S = ∅ ∨ Set.Ioo 0 δ ⊆ S := by
  obtain ⟨F, 𝒥, hF, h𝒥, hopen, hEq⟩ := Set.isFiniteUnionOfPointsAndIntervals_iff_biUnion.1 hS
  by_cases hex : ∃ I ∈ 𝒥, ∃ δ > (0 : ℝ), Set.Ioo 0 δ ⊆ I
  · rcases hex with ⟨I, hI, δ, hδ, hsub⟩
    exact ⟨δ, hδ, Or.inr (hsub.trans (hEq.symm ▸ (Set.subset_biUnion_of_mem (u := id) hI).trans
      Set.subset_union_right))⟩
  · push Not at hex
    have hI_disj : ∀ I ∈ 𝒥, ∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ I = ∅ := fun I hI ↦ by
      rcases hopen I hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      · exact ⟨1, one_pos, by simp⟩
      · exact False.elim (hex Set.univ hI 1 one_pos (subset_univ _))
      · have hb : b ≤ 0 := by by_contra! h; exact hex (Set.Iio b) hI b h fun _ ht ↦ ht.2
        exact ⟨1, one_pos, Set.eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
          have : t < b := h2; linarith [h1.1]⟩
      · have ha : 0 < a := by
          by_contra! h; exact hex (Set.Ioi a) hI 1 one_pos fun _ ht ↦ h.trans_lt ht.1
        exact ⟨a, ha, Set.eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
          have : a < t := h2; linarith [h1.2]⟩
      · by_cases ha : 0 < a
        · exact ⟨a, ha, Set.eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]⟩
        · push Not at ha
          have hb : b ≤ 0 := by
            by_contra! h; exact hex (Set.Ioo a b) hI b h fun _ ht ↦ ⟨ha.trans_lt ht.1, ht.2⟩
          exact ⟨1, one_pos, Set.eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
            linarith [h1.1, h2.2]⟩
    have hF_disj : ∀ c ∈ F, ∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ {c} = ∅ := fun c _ ↦ by
      by_cases hc : 0 < c
      · exact ⟨c, hc, Set.eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
          rw [Set.mem_singleton_iff] at h2; linarith [h1.2]⟩
      · exact ⟨1, one_pos, Set.eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
          rw [Set.mem_singleton_iff] at h2; linarith [h1.1]⟩
    obtain ⟨δ₁, hδ₁, h1⟩ := exists_Ioo_disjoint_biUnion_of_finite h𝒥 hI_disj
    obtain ⟨δ₂, hδ₂, h2⟩ := exists_Ioo_disjoint_biUnion_of_finite hF hF_disj
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Or.inl (Set.eq_empty_of_forall_notMem fun t ⟨ht, htS⟩ ↦ ?_)⟩
    rw [hEq] at htS
    rcases htS with htF | htJ
    · exact Set.notMem_empty t <|
        h2 ▸ ⟨⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, Set.mem_iUnion₂.2 ⟨t, htF, rfl⟩⟩
    · exact Set.notMem_empty t <| h1 ▸ ⟨⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, htJ⟩

private lemma eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun
    {D : Real.OMinimalStructure} {f : ℝ → ℝ} (hf : D.IsEventuallyDefinableFun f) :
    (∀ᶠ u in atTop, f u = 0) ∨ (∀ᶠ u in atTop, f u ≠ 0) := by
  obtain ⟨a, ha⟩ := hf
  let M : ℝ := max a 0 + 1
  have hM : 0 < M := by positivity
  have haM : a < M := (le_max_left a 0).trans_lt (lt_add_one _)
  let U : Set (Fin 1 → ℝ) := {t | 0 < t 0 ∧ t 0 < M⁻¹}
  have hU : D.IsDefinable U :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 M⁻¹)
  have hinv_map : D.IsDefinableMap U (fun t : Fin 1 → ℝ ↦ ![(t 0)⁻¹]) :=
    ⟨hU, fun i ↦ by fin_cases i; exact (IsDefinableFun.proj hU 0).inv fun _ h ↦ h.1.ne'⟩
  have hf_inv : D.IsDefinableFun U (fun t ↦ f (t 0)⁻¹) :=
    ha.comp_map hinv_map fun _ ht ↦ haM.trans ((lt_inv_comm₀ ht.1 hM).mp ht.2)
  have hZ : D.IsDefinable {t : Fin 1 → ℝ | t ∈ U ∧ f (t 0)⁻¹ = 0} :=
    IsDefinable.eq_fun hf_inv (IsDefinableFun.const hU 0)
  obtain ⟨δ, hδ, hdisj | hsub⟩ :=
    exists_Ioo_disjoint_or_subset_of_fupi hZ.isFiniteUnionOfPointsAndIntervals_fin_one
  · right
    refine (eventually_gt_atTop (max M δ⁻¹)).mono fun u hu h0 ↦ ?_
    have huM : M < u := (le_max_left _ _).trans_lt hu
    have huδ : δ⁻¹ < u := (le_max_right _ _).trans_lt hu
    have hu_pos : 0 < u := hM.trans huM
    have hmem : u⁻¹ ∈ Set.Ioo 0 δ ∩ {t : ℝ | ![t] ∈ {t : Fin 1 → ℝ | t ∈ U ∧ f (t 0)⁻¹ = 0}} := by
      refine ⟨⟨inv_pos.2 hu_pos, (inv_lt_comm₀ hu_pos hδ).2 huδ⟩, ?_⟩
      simp only [mem_ofPred_eq, U, Matrix.cons_val_zero, inv_inv]
      exact ⟨⟨inv_pos.2 hu_pos, inv_strictAnti₀ hM huM⟩, h0⟩
    rw [hdisj] at hmem; exact hmem
  · left
    refine (eventually_gt_atTop δ⁻¹).mono fun u hu ↦ ?_
    have hu_pos : 0 < u := (inv_pos.2 hδ).trans hu
    have hmem := hsub ⟨inv_pos.2 hu_pos, (inv_lt_comm₀ hu_pos hδ).2 hu⟩
    simpa only [mem_ofPred_eq, Matrix.cons_val_zero, inv_inv] using hmem.2

private lemma tendsto_mul_deriv_zero_of_bounded_isEventuallyDefinableFun
    {f : ℝ → ℝ} (hf : Real.semialgebraicOMinimalStructure.IsEventuallyDefinableFun f)
    (hbdd : ∃ M : ℝ, ∀ᶠ u in atTop, |f u| ≤ M) :
    ∃ a > (0 : ℝ), (∀ u > a, DifferentiableAt ℝ f u) ∧
      Tendsto (fun u ↦ u * deriv f u) atTop (𝓝 0) := by
  rcases eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun hf with hzero | hne
  · obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 hzero
    let a : ℝ := max a₀ 0 + 1
    have hda : ∀ u > a, HasDerivAt f 0 u := fun u hu ↦ by
      refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu] with v hv
      exact ha₀ v (by rw [mem_Ioi] at hv; dsimp [a] at hv; linarith [le_max_left a₀ 0])
    refine ⟨a, by positivity, fun u hu ↦ (hda u hu).differentiableAt,
      tendsto_const_nhds.congr' ((eventually_gt_atTop a).mono fun u hu ↦ by
        dsimp only; rw [(hda u hu).deriv, mul_zero])⟩
  · obtain ⟨a, ha_pos, f', _, hf'_deriv, e, ⟨c, ⟨_, hc_ne, hpow, _, hlog⟩, _⟩, _⟩ :=
      exists_unique_power_asymptotics_of_isPolynomiallyBounded
        Real.isPolynomiallyBounded_semialgebraicOMinimalStructure hf hne
    have he_le : e ≤ 0 := by
      by_contra! he_pos
      obtain ⟨M, hM⟩ := hbdd
      have hc_half : 0 < |c| / 2 := half_pos (abs_pos.2 hc_ne)
      have hev1 : ∀ᶠ u in atTop, |c| / 2 < |f u * u ^ (-e)| :=
        hpow.abs.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.2 hc_ne)))
      have hev2 : ∀ᶠ u in atTop, (|M| + 1) / (|c| / 2) < u ^ e :=
        (tendsto_rpow_atTop he_pos).eventually (eventually_gt_atTop _)
      obtain ⟨u, hu_pos, h1, h2, h3⟩ :=
        ((eventually_gt_atTop (0 : ℝ)).and (hev1.and (hev2.and hM))).exists
      have hfu : |f u| = |f u * u ^ (-e)| * u ^ e := by
        rw [abs_mul, mul_assoc, abs_of_pos (Real.rpow_pos_of_pos hu_pos (-e)),
          ← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hgt : |M| + 1 < |f u| := by
        rw [hfu]
        have hmul := mul_lt_mul'' h1 h2 hc_half.le (by positivity)
        rwa [mul_div_cancel₀ _ hc_half.ne'] at hmul
      linarith [le_abs_self M]
    have hlim_u : Tendsto (fun u ↦ u * f' u) atTop (𝓝 0) := by
      rcases eq_or_lt_of_le he_le with rfl | he_neg
      · have hmul := hlog.mul (by simpa using hpow : Tendsto f atTop (𝓝 c))
        rw [zero_mul] at hmul
        exact hmul.congr' (hne.mono fun u hu ↦ div_mul_cancel₀ _ hu)
      · have hrpow0 : Tendsto (fun u : ℝ ↦ u ^ e) atTop (𝓝 0) := by
          simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.2 he_neg)
        have hf_lim : Tendsto f atTop (𝓝 0) := by
          have hprod := hpow.mul hrpow0
          rw [mul_zero] at hprod
          refine hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
          rw [mul_assoc, ← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero, mul_one]
        have hmul := hlog.mul hf_lim
        rw [mul_zero] at hmul
        exact hmul.congr' (hne.mono fun u hu ↦ div_mul_cancel₀ _ hu)
    refine ⟨a, ha_pos, fun u hu ↦ (hf'_deriv u hu).differentiableAt,
      hlim_u.congr' ((eventually_gt_atTop a).mono fun u hu ↦ by
        dsimp only; rw [(hf'_deriv u hu).deriv])⟩

private lemma tendsto_mul_deriv_nhdsGT_zero_of_bounded {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {γ : ℝ → ℝ}
    (hγ_def : Real.semialgebraicOMinimalStructure.IsDefinableFun
      {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ γ (u 0)))
    (hbdd : ∃ M : ℝ, ∀ t ∈ Set.Ioo 0 δ₀, |γ t| ≤ M) :
    ∃ δ₁ ∈ Set.Ioo 0 δ₀, (∀ t ∈ Set.Ioo 0 δ₁, DifferentiableAt ℝ γ t) ∧
      Tendsto (fun t ↦ t * deriv γ t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨a, ha_pos, hdiff_f, hlim_f⟩ :=
    tendsto_mul_deriv_zero_of_bounded_isEventuallyDefinableFun
      (isEventuallyDefinableFun_inv hδ₀ hγ_def)
      ⟨M, (eventually_gt_atTop δ₀⁻¹).mono fun u hu ↦
        hM u⁻¹ ⟨inv_pos.2 ((inv_pos.2 hδ₀).trans hu),
          (inv_lt_comm₀ ((inv_pos.2 hδ₀).trans hu) hδ₀).2 hu⟩⟩
  let δ₁ : ℝ := min (δ₀ / 2) (a⁻¹ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀) (half_pos (inv_pos.2 ha_pos))
  have hδ₁_lt : δ₁ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ₁_inv : δ₁ < a⁻¹ := (min_le_right _ _).trans_lt (half_lt_self (inv_pos.2 ha_pos))
  have hchain : ∀ t ∈ Set.Ioo 0 δ₁,
      HasDerivAt γ (deriv (fun u ↦ γ u⁻¹) t⁻¹ * (-(t ^ 2)⁻¹)) t := fun t ht ↦ by
    have hta : a < t⁻¹ := (lt_inv_comm₀ ha_pos ht.1).2 (ht.2.trans hδ₁_inv)
    refine (((hdiff_f t⁻¹ hta).hasDerivAt).comp t
      (hasDerivAt_inv ht.1.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with r hr; simp [Function.comp_apply]
  refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, fun t ht ↦ (hchain t ht).differentiableAt, ?_⟩
  have hneg :
      Tendsto (fun t : ℝ ↦ -(t⁻¹ * deriv (fun u ↦ γ u⁻¹) t⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero, Function.comp_def] using (hlim_f.comp tendsto_inv_nhdsGT_zero).neg
  refine hneg.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with t ht
  rw [(hchain t ht).deriv]; field_simp [ht.1.ne']

end OMinimalHelpers

/-! ### Nonsmooth Semialgebraic Kurdyka–Łojasiewicz Theorem -/

section MainTheorem

private lemma shift_satisfiesSubdiffKLOn_iff {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {U : Set (Fin n → ℝ)} {c_star η : ℝ} {ψ : ℝ → ℝ} :
    SatisfiesSubdiffKLOn (fun x ↦ φ x + ((-c_star : ℝ) : EReal)) U 0 η ψ ↔
      SatisfiesSubdiffKLOn φ U c_star η ψ := by
  have hsubdiff (x : Fin n → ℝ) :
      limitingSubdiff (fun y ↦ φ y + ((-c_star : ℝ) : EReal)) x = limitingSubdiff φ x := by
    ext ξ; rw [mem_limitingSubdiff_add_coe_iff_of_contDiffAt contDiffAt_const,
      fderiv_const_apply, sub_zero]
  have hbot_iff (x : Fin n → ℝ) : φ x + ((-c_star : ℝ) : EReal) ≠ ⊥ ↔ φ x ≠ ⊥ := by
    induction φ x <;> simp
  have htop_iff (x : Fin n → ℝ) : φ x + ((-c_star : ℝ) : EReal) ≠ ⊤ ↔ φ x ≠ ⊤ := by
    induction φ x <;> simp
  have htoReal (x : Fin n → ℝ) (hb : φ x ≠ ⊥) (ht : φ x ≠ ⊤) :
      (φ x + ((-c_star : ℝ) : EReal)).toReal = (φ x).toReal - c_star := by
    conv_lhs => rw [← EReal.coe_toReal ht hb, ← EReal.coe_add, EReal.toReal_coe]
    ring
  simp only [satisfiesSubdiffKLOn_iff, hsubdiff, hbot_iff, htop_iff, zero_add, sub_zero]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦
    forall_congr' fun hb ↦ forall_congr' fun ht ↦ ?_
  rw [htoReal x hb ht, show ((φ x).toReal - c_star ∈ Set.Ioo 0 η) ↔
    (φ x).toReal ∈ Set.Ioo c_star (c_star + η) from
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]

private lemma isDefinable_subdiff_level_fiber {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : IsSemialgebraicEReal φ) (x₀ : Fin n → ℝ) :
    Real.semialgebraicOMinimalStructure.IsDefinable
      {w : Fin (1 + (n + n)) → ℝ | 0 < w 0 ∧ dist (splitLeft (splitRight w)) x₀ ≤ 1 ∧
        φ (splitLeft (splitRight w)) = (w 0 : EReal) ∧
        coordDual (splitRight (splitRight w)) ∈
          frechetSubdiff φ (splitLeft (splitRight w))} := by
  let D := Real.semialgebraicOMinimalStructure
  have hGφ : D.IsDefinable {z | φ (Fin.init z) = (z (Fin.last n) : EReal)} :=
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff.2 hφ.2
  have h1 : D.IsDefinable {w : Fin (1 + (n + n)) → ℝ | 0 < w 0} :=
    IsDefinable.const_lt_coord D 0 0
  have h2 : D.IsDefinable
      {w : Fin (1 + (n + n)) → ℝ | dist (splitLeft (splitRight w)) x₀ ≤ 1} := by
    refine ((isDefinable_pi_Icc D (fun i ↦ x₀ i - 1) (fun i ↦ x₀ i + 1)).preimage_coord
      (fun i : Fin n ↦ Fin.natAdd 1 (Fin.castAdd n i))).of_eq (Set.ext fun w ↦ ?_)
    simp only [mem_ofPred_eq, mem_univ_pi, mem_Icc, Function.comp_apply,
      dist_pi_le_iff zero_le_one, Real.dist_eq, abs_le]
    refine forall_congr' fun i ↦ ?_
    change (x₀ i - 1 ≤ w _ ∧ w _ ≤ x₀ i + 1) ↔ (-1 ≤ w _ - x₀ i ∧ w _ - x₀ i ≤ 1)
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  let σφ : Fin (n + 1) → Fin (1 + (n + n)) :=
    Fin.lastCases 0 (fun i ↦ Fin.natAdd 1 (Fin.castAdd n i))
  have h3 : D.IsDefinable
      {w : Fin (1 + (n + n)) → ℝ | φ (splitLeft (splitRight w)) = (w 0 : EReal)} :=
    (hGφ.preimage_coord σφ).of_eq (Set.ext fun w ↦ by
      have hinit : Fin.init (w ∘ σφ) = splitLeft (splitRight w) := funext fun i ↦ by
        simp only [Fin.init, Function.comp_apply, σφ, Fin.lastCases_castSucc]; rfl
      change (φ (Fin.init (w ∘ σφ)) = ((w ∘ σφ) (Fin.last n) : EReal)) ↔ _
      rw [hinit]; simp [σφ])
  have h4 := (isDefinable_frechetSubdiff_graph hφ).preimage_splitRight (p := 1)
  exact ((h1.inter h2).inter (h3.inter h4)).of_eq (by ext w; simp [mem_inter_iff]; tauto)

private lemma exists_lojasiewiczProfile_subdiffKL_of_zero {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsSemialgebraicEReal φ) (x₀ : Fin n → ℝ) :
    ∃ U ∈ 𝓝 x₀, ∃ η c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
      SatisfiesSubdiffKLOn φ U 0 η (TauCeti.lojasiewiczProfile c θ) := by
  let D := Real.semialgebraicOMinimalStructure
  let A : Set (Fin (1 + (n + n)) → ℝ) :=
    {w | 0 < w 0 ∧ dist (splitLeft (splitRight w)) x₀ ≤ 1 ∧
      φ (splitLeft (splitRight w)) = (w 0 : EReal) ∧
      coordDual (splitRight (splitRight w)) ∈ frechetSubdiff φ (splitLeft (splitRight w))}
  have hA_def : D.IsDefinable A := isDefinable_subdiff_level_fiber hφ x₀
  let Tset : Set (Fin 1 → ℝ) := {u | ∃ z : Fin (n + n) → ℝ, Fin.append u z ∈ A}
  obtain ⟨δ₀, hδ₀, hdisj | hsub⟩ :=
    exists_Ioo_disjoint_or_subset_of_fupi
      hA_def.exists_append.isFiniteUnionOfPointsAndIntervals_fin_one
  · refine ⟨Metric.ball x₀ (1 / 2), Metric.ball_mem_nhds x₀ (by positivity),
      δ₀ / 2, 1, 0, one_pos, ⟨le_rfl, zero_lt_one⟩,
      TauCeti.isDesingularizingOn_lojasiewiczProfile (half_pos hδ₀) one_pos ⟨le_rfl, zero_lt_one⟩,
      fun x hx _ _ hval ξ hξ ↦ ?_⟩
    rcases hξ with ⟨_, _, u, η, hmem, hu, hφu, _⟩
    have hball_ev : ∀ᶠ k in atTop, dist (u k) x₀ ≤ 1 :=
      (hu.eventually (Metric.isOpen_ball.mem_nhds hx)).mono fun k hk ↦
        (Metric.mem_ball.1 hk).le.trans (by norm_num)
    have hval_ev : ∀ᶠ k in atTop, (φ (u k)).toReal ∈ Set.Ioo 0 δ₀ :=
      hφu.eventually (isOpen_Ioo.mem_nhds ⟨hval.1, hval.2.trans (by linarith)⟩)
    obtain ⟨k, hk_dist, hk_val⟩ := (hball_ev.and hval_ev).exists
    let vk : Fin n → ℝ := fun i ↦ η k (Pi.single i 1)
    have hvk : coordDual vk = η k := coordDual_of_clm (η k)
    have hk_T : (φ (u k)).toReal ∈ Set.Ioo 0 δ₀ ∩ {t : ℝ | ![t] ∈ Tset} := by
      refine ⟨hk_val, Fin.append (u k) vk, ?_⟩
      have h0 : Fin.append ![(φ (u k)).toReal] (Fin.append (u k) vk) 0 = (φ (u k)).toReal := rfl
      refine ⟨by rw [h0]; exact hk_val.1,
        by simpa only [splitRight_append, splitLeft_append] using hk_dist,
        by rw [h0]; simpa only [splitRight_append, splitLeft_append] using
          (EReal.coe_toReal (hmem k).2.1 (hmem k).1).symm,
        by simpa only [splitRight_append, splitLeft_append, hvk] using hmem k⟩
    rw [hdisj] at hk_T; exact False.elim hk_T
  · let g : ℝ → ℝ := fun t ↦ sInf {r : ℝ | ∃ z : Fin (n + n) → ℝ,
      Fin.append ![t] z ∈ A ∧ r = ∑ i : Fin n, |splitRight z i|}
    have hgt_ne : ∀ t ∈ Set.Ioo 0 δ₀, ({r : ℝ | ∃ z : Fin (n + n) → ℝ,
        Fin.append ![t] z ∈ A ∧ r = ∑ i : Fin n, |splitRight z i|}).Nonempty := fun t ht ↦ by
      obtain ⟨z, hz⟩ := hsub ht; exact ⟨_, z, hz, rfl⟩
    have hgt_bdd : ∀ t : ℝ, BddBelow {r : ℝ | ∃ z : Fin (n + n) → ℝ,
        Fin.append ![t] z ∈ A ∧ r = ∑ i : Fin n, |splitRight z i|} :=
      fun _ ↦ ⟨0, by rintro _ ⟨z, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
    have hg_nonneg : ∀ t ∈ Set.Ioo 0 δ₀, 0 ≤ g t := fun t ht ↦
      le_csInf (hgt_ne t ht) (by
        rintro _ ⟨z, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hg_le : ∀ (t : ℝ) (z : Fin (n + n) → ℝ),
        Fin.append ![t] z ∈ A → g t ≤ ∑ i : Fin n, |splitRight z i| :=
      fun t z hz ↦ csInf_le (hgt_bdd t) ⟨z, hz, rfl⟩
    have hg_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ g (u 0)) :=
      isDefinableFun_fiber_sInf hA_def fun t ht ↦ hsub ht
    obtain ⟨s, hs_map, hs_sel⟩ := exists_skolem_curve_of_fiber_sInf hA_def hg_def fun t ht ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hgt_ne t ht)
        (lt_add_of_pos_right (g t) ht.1)
      exact ⟨z, hz, by linarith [hg_nonneg t ht]⟩
    let γ : ℝ → Fin n → ℝ := fun t ↦ splitLeft (s ![t])
    let v : ℝ → Fin n → ℝ := fun t ↦ splitRight (s ![t])
    let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
    have hU₀ : D.IsDefinable U₀ :=
      (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
    have hγ_coord : ∀ i : Fin n, ∃ δi ∈ Set.Ioo 0 δ₀,
        (∀ t ∈ Set.Ioo 0 δi, DifferentiableAt ℝ (fun r ↦ γ r i) t) ∧
        Tendsto (fun t ↦ t * deriv (fun r ↦ γ r i) t) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
      have hdef_i : D.IsDefinableFun U₀ (fun u ↦ γ (u 0) i) :=
        ((hs_map.2 (Fin.castAdd n i)).mono hU₀ (subset_univ _)).congr fun u _ ↦ by
          have hu : ![u 0] = u := by ext j; fin_cases j; rfl
          dsimp only [γ]; rw [hu]; rfl
      refine tendsto_mul_deriv_nhdsGT_zero_of_bounded hδ₀ hdef_i ⟨|x₀ i| + 1, fun t ht ↦ ?_⟩
      have hdist : dist (γ t) x₀ ≤ 1 := by
        simpa only [γ, splitRight_append] using (hs_sel t ht).1.2.1
      have hi : |γ t i - x₀ i| ≤ 1 := by
        simpa [Real.dist_eq] using (dist_pi_le_iff zero_le_one).1 hdist i
      linarith [abs_sub_abs_le_abs_sub (γ t i) (x₀ i)]
    choose δc hδc_mem hδc_diff hδc_lim using hγ_coord
    let δ₂ : ℝ := if h : (Finset.univ : Finset (Fin n)).Nonempty
      then Finset.univ.inf' h δc else δ₀ / 2
    have hδ₂_pos : 0 < δ₂ := by
      dsimp [δ₂]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).2 fun i _ ↦ (hδc_mem i).1
      · exact half_pos hδ₀
    have hδ₂_le : ∀ i : Fin n, δ₂ ≤ δc i := fun i ↦ by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
      simp only [δ₂, hne, ↓reduceDIte]; exact Finset.inf'_le δc (Finset.mem_univ i)
    have hδ₂_lt : δ₂ < δ₀ := by
      dsimp [δ₂]; split_ifs with h
      · obtain ⟨i, hi⟩ := h; exact (Finset.inf'_le δc hi).trans_lt (hδc_mem i).2
      · exact half_lt_self hδ₀
    have hcurve_ineq : ∀ t ∈ Set.Ioo 0 δ₂, 1 ≤ (2 * g t + t) * ‖deriv γ t‖ := fun t ht ↦ by
      have ht₀ : t ∈ Set.Ioo 0 δ₀ := ⟨ht.1, ht.2.trans hδ₂_lt⟩
      have hγ_deriv : HasDerivAt γ (fun i ↦ deriv (fun r ↦ γ r i) t) t :=
        hasDerivAt_pi.2 fun i ↦ (hδc_diff i t ⟨ht.1, ht.2.trans_le (hδ₂_le i)⟩).hasDerivAt
      have hξ_mem : coordDual (v t) ∈ frechetSubdiff φ (γ t) := by
        simpa only [γ, v, splitRight_append] using (hs_sel t ht₀).1.2.2.2
      have hφγ : ∀ r ∈ Set.Ioo 0 δ₀, φ (γ r) = (r : EReal) := fun r hr ↦ by
        have h := (hs_sel r hr).1.2.2.1
        rw [show Fin.append ![r] (s ![r]) 0 = r from rfl, splitRight_append] at h; exact h
      have h1_le : 1 ≤ coordDual (v t) (deriv γ t) := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let ξ := coordDual (v t)
        let ε' : ℝ := ε / (‖deriv γ t‖ + 1)
        have hε' : 0 < ε' := div_pos hε (by positivity)
        have hev1 : ∀ᶠ r in 𝓝 t,
            (((t + ξ (γ r - γ t) - ε' * ‖γ r - γ t‖ : ℝ) : EReal) ≤ φ (γ r)) := by
          have hsub' := hξ_mem.2.2 ε' hε'
          rw [hφγ t ht₀, EReal.toReal_coe] at hsub'
          exact hγ_deriv.continuousAt.eventually hsub'
        have hev2 : ∀ᶠ r in 𝓝[<] t, 1 ≤ ξ (slope γ t r) + ε' * ‖slope γ t r‖ := by
          filter_upwards [nhdsWithin_le_nhds hev1,
            nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht₀),
            self_mem_nhdsWithin] with r hr1 hr2 hrt
          rw [hφγ r hr2, EReal.coe_le_coe_iff] at hr1
          have htr : 0 < t - r := sub_pos.2 hrt
          have hsub_ineq : t - r ≤ ξ (γ t - γ r) + ε' * ‖γ t - γ r‖ := by
            have hneg : ξ (γ r - γ t) = -ξ (γ t - γ r) := by rw [← map_neg, neg_sub]
            rw [hneg, norm_sub_rev] at hr1; linarith
          have hdiv := div_le_div_of_nonneg_right hsub_ineq htr.le
          rw [div_self htr.ne', add_div] at hdiv
          have hsl : slope γ t r = (t - r)⁻¹ • (γ t - γ r) := by
            rw [slope_def_module, ← neg_sub t r, inv_neg, neg_smul, ← smul_neg, neg_sub]
          have h1 : ξ (γ t - γ r) / (t - r) = ξ (slope γ t r) := by
            rw [hsl, map_smul, smul_eq_mul, div_eq_inv_mul]
          have h2 : ε' * ‖γ t - γ r‖ / (t - r) = ε' * ‖slope γ t r‖ := by
            rw [hsl, norm_smul, Real.norm_of_nonneg (inv_pos.2 htr).le]; ring
          rwa [h1, h2] at hdiv
        have hslope_lim : Tendsto (slope γ t) (𝓝[<] t) (𝓝 (deriv γ t)) :=
          (hasDerivAt_iff_tendsto_slope.1 (hγ_deriv.deriv ▸ hγ_deriv)).mono_left
            (nhdsWithin_mono t fun r (hr : r < t) ↦ ne_of_lt hr)
        have hlim_le : 1 ≤ ξ (deriv γ t) + ε' * ‖deriv γ t‖ :=
          ge_of_tendsto (((ξ.continuous.tendsto _).comp hslope_lim).add
            (tendsto_const_nhds.mul ((continuous_norm.tendsto _).comp hslope_lim))) hev2
        have hε'_bound : ε' * ‖deriv γ t‖ ≤ ε := by
          dsimp [ε']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg (deriv γ t)]
        linarith
      calc 1 ≤ coordDual (v t) (deriv γ t) := h1_le
        _ ≤ ‖coordDual (v t) (deriv γ t)‖ := Real.le_norm_self _
        _ ≤ ‖coordDual (v t)‖ * ‖deriv γ t‖ := (coordDual (v t)).le_opNorm _
        _ ≤ (2 * g t + t) * ‖deriv γ t‖ :=
            mul_le_mul_of_nonneg_right (by rw [norm_coordDual]; exact (hs_sel t ht₀).2)
              (norm_nonneg _)
    have ht_deriv_lim : Tendsto (fun t ↦ t * ‖deriv γ t‖) (𝓝[>] 0) (𝓝 0) := by
      have hpi : Tendsto (fun t ↦ fun i : Fin n ↦ t * deriv (fun r ↦ γ r i) t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_pi_nhds.2 fun i ↦ by simpa using hδc_lim i
      have hnorm := (continuous_norm.tendsto (0 : Fin n → ℝ)).comp hpi
      rw [norm_zero] at hnorm
      refine hnorm.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ₂_pos] with t ht
      have hderiv_pi : deriv γ t = fun i ↦ deriv (fun r ↦ γ r i) t :=
        (hasDerivAt_pi.2 fun i ↦
          (hδc_diff i t ⟨ht.1, ht.2.trans_le (hδ₂_le i)⟩).hasDerivAt).deriv
      change ‖t • (fun i ↦ deriv (fun r ↦ γ r i) t)‖ = t * ‖deriv γ t‖
      rw [hderiv_pi, norm_smul, Real.norm_of_nonneg ht.1.le]
    have hG_def : D.IsEventuallyDefinableFun (fun u ↦ g u⁻¹) :=
      isEventuallyDefinableFun_inv hδ₀ hg_def
    rcases eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun hG_def with hG0 | hGne
    · exfalso
      have hg0_nhds : ∀ᶠ t in 𝓝[>] 0, g t = 0 :=
        (tendsto_inv_nhdsGT_zero.eventually hG0).mono fun t ht ↦ by simpa using ht
      have hge1 : ∀ᶠ t in 𝓝[>] 0, (1 : ℝ) ≤ t * ‖deriv γ t‖ := by
        filter_upwards [Ioo_mem_nhdsGT hδ₂_pos, hg0_nhds] with t ht hgt0
        have := hcurve_ineq t ht; rwa [hgt0, mul_zero, zero_add] at this
      have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto ht_deriv_lim hge1
      norm_num at h10
    · obtain ⟨_, _, _, _, _, e, ⟨c, ⟨_, hc_ne, hpow, _, _⟩, _⟩, _⟩ :=
        exists_unique_power_asymptotics_of_isPolynomiallyBounded
          Real.isPolynomiallyBounded_semialgebraicOMinimalStructure hG_def hGne
      have hg_lim : Tendsto (fun t : ℝ ↦ g t * t ^ e) (𝓝[>] 0) (𝓝 c) := by
        refine (hpow.comp tendsto_inv_nhdsGT_zero).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        dsimp only [Function.comp_apply]
        rw [inv_inv, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
      have hc_pos : 0 < c := lt_of_le_of_ne (ge_of_tendsto hg_lim <| by
        filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
        exact mul_nonneg (hg_nonneg t ht) (Real.rpow_pos_of_pos ht.1 e).le) (Ne.symm hc_ne)
      let θ : ℝ := -e
      have hθ_lt : θ < 1 := by
        by_contra! hθ_ge
        have hgt_bdd : ∀ᶠ t in 𝓝[>] 0, g t ≤ (c + 1) * t := by
          filter_upwards [hg_lim.eventually (Iio_mem_nhds (lt_add_one c)),
            Ioo_mem_nhdsGT (lt_min hδ₀ one_pos)] with t hlt ht
          have hexp : t ^ (θ - 1) ≤ 1 :=
            Real.rpow_le_one ht.1.le (ht.2.trans_le (min_le_right _ _)).le (sub_nonneg.2 hθ_ge)
          have hdiv : g t / t ≤ c + 1 := by
            rw [show g t / t = (g t * t ^ e) * t ^ (θ - 1) by
              rw [mul_assoc, ← Real.rpow_add ht.1,
                show e + (θ - 1) = -1 by dsimp [θ]; ring, Real.rpow_neg_one, div_eq_mul_inv]]
            calc (g t * t ^ e) * t ^ (θ - 1)
                ≤ (g t * t ^ e) * 1 := mul_le_mul_of_nonneg_left hexp
                  (mul_nonneg (hg_nonneg t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
                    (Real.rpow_pos_of_pos ht.1 e).le)
              _ ≤ c + 1 := by linarith
          rwa [div_le_iff₀ ht.1] at hdiv
        have hge1 : ∀ᶠ t in 𝓝[>] 0, (1 : ℝ) ≤ (2 * (c + 1) + 1) * (t * ‖deriv γ t‖) := by
          filter_upwards [Ioo_mem_nhdsGT hδ₂_pos, hgt_bdd] with t ht hgt
          calc (1 : ℝ) ≤ (2 * g t + t) * ‖deriv γ t‖ := hcurve_ineq t ht
            _ ≤ ((2 * (c + 1) + 1) * t) * ‖deriv γ t‖ :=
                mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ = (2 * (c + 1) + 1) * (t * ‖deriv γ t‖) := by ring
        have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto
          (by simpa using ht_deriv_lim.const_mul (2 * (c + 1) + 1)) hge1
        norm_num at h10
      let θ₀ : ℝ := max θ 0
      have hθ₀_mem : θ₀ ∈ Set.Ico 0 1 := ⟨le_max_right _ _, max_lt hθ_lt zero_lt_one⟩
      obtain ⟨η₁, hη₁_pos, hη₁_bound⟩ := Metric.mem_nhdsWithin_iff.1
        ((hg_lim.eventually (Ioi_mem_nhds (half_lt_self hc_pos))).and
          (Ioo_mem_nhdsGT (lt_min hδ₀ one_pos)))
      have hlb_all : ∀ t ∈ Set.Ioo 0 η₁, (c / 2) * t ^ θ₀ ≤ g t := fun t ht ↦ by
        have hspec := hη₁_bound
          ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2, ht.1⟩
        have hrpow_le : t ^ θ₀ ≤ t ^ θ :=
          Real.rpow_le_rpow_of_exponent_ge ht.1 (hspec.2.2.trans_le (min_le_right _ _)).le
            (le_max_left θ 0)
        have hmul := mul_le_mul_of_nonneg_right hspec.1.le (Real.rpow_pos_of_pos ht.1 θ).le
        rw [mul_assoc, ← Real.rpow_add ht.1, show e + θ = 0 by dsimp [θ]; ring,
          Real.rpow_zero, mul_one] at hmul
        exact (mul_le_mul_of_nonneg_left hrpow_le (half_pos hc_pos).le).trans hmul
      have hc'_pos : 0 < 2 / c := div_pos two_pos hc_pos
      refine ⟨Metric.ball x₀ (1 / 2), Metric.ball_mem_nhds x₀ (by positivity),
        η₁ / 2, 2 / c, θ₀, hc'_pos, hθ₀_mem,
        TauCeti.isDesingularizingOn_lojasiewiczProfile (half_pos hη₁_pos) hc'_pos hθ₀_mem,
        fun x hx _ _ hval ξ hξ ↦ ?_⟩
      rcases hξ with ⟨_, _, u, η_seq, hmem, hu, hφu, hη_lim⟩
      have hdist_ev : ∀ᶠ k in atTop, dist (u k) x₀ ≤ 1 :=
        (hu.eventually (Metric.isOpen_ball.mem_nhds hx)).mono fun k hk ↦
          (Metric.mem_ball.1 hk).le.trans (by norm_num)
      have hval_ev : ∀ᶠ k in atTop, (φ (u k)).toReal ∈ Set.Ioo 0 η₁ :=
        hφu.eventually (isOpen_Ioo.mem_nhds ⟨hval.1, by linarith [hval.2, hη₁_pos]⟩)
      have hseq_le : ∀ᶠ k in atTop, (c / 2) * (φ (u k)).toReal ^ θ₀ ≤ ‖η_seq k‖ := by
        filter_upwards [hdist_ev, hval_ev] with k hk_dist hk_val
        let vk : Fin n → ℝ := fun i ↦ η_seq k (Pi.single i 1)
        have hvk : coordDual vk = η_seq k := coordDual_of_clm (η_seq k)
        have hmemA : Fin.append ![(φ (u k)).toReal] (Fin.append (u k) vk) ∈ A := by
          have h0 : Fin.append ![(φ (u k)).toReal] (Fin.append (u k) vk) 0 =
              (φ (u k)).toReal := rfl
          refine ⟨by rw [h0]; exact hk_val.1,
            by simpa only [splitRight_append, splitLeft_append] using hk_dist,
            by rw [h0]; simpa only [splitRight_append, splitLeft_append] using
              (EReal.coe_toReal (hmem k).2.1 (hmem k).1).symm,
            by simpa only [splitRight_append, splitLeft_append, hvk] using hmem k⟩
        have hnorm_eq : ∑ i : Fin n, |splitRight (Fin.append (u k) vk) i| = ‖η_seq k‖ := by
          rw [splitRight_append, ← norm_coordDual, hvk]
        exact (hlb_all _ hk_val).trans (hnorm_eq ▸ hg_le _ (Fin.append (u k) vk) hmemA)
      have hlhs_lim : Tendsto (fun k ↦ (c / 2) * (φ (u k)).toReal ^ θ₀) atTop
          (𝓝 ((c / 2) * (φ x).toReal ^ θ₀)) :=
        tendsto_const_nhds.mul
          (((Real.hasDerivAt_rpow_const (Or.inl hval.1.ne')).continuousAt.tendsto).comp hφu)
      have hξ_lb : (c / 2) * (φ x).toReal ^ θ₀ ≤ ‖ξ‖ :=
        le_of_tendsto_of_tendsto hlhs_lim ((continuous_norm.tendsto ξ).comp hη_lim) hseq_le
      rw [sub_zero, TauCeti.deriv_lojasiewiczProfile hθ₀_mem.2 hval.1]
      have hmul := mul_le_mul_of_nonneg_left hξ_lb
        (mul_pos hc'_pos (Real.rpow_pos_of_pos hval.1 (-θ₀))).le
      have hcancel : (2 / c) * (φ x).toReal ^ (-θ₀) * ((c / 2) * (φ x).toReal ^ θ₀) = 1 := by
        calc (2 / c) * (φ x).toReal ^ (-θ₀) * ((c / 2) * (φ x).toReal ^ θ₀)
            = ((2 / c) * (c / 2)) * ((φ x).toReal ^ (-θ₀) * (φ x).toReal ^ θ₀) := by ring
          _ = 1 * 1 := by
              rw [← Real.rpow_add hval.1, neg_add_cancel, Real.rpow_zero]
              field_simp [hc_pos.ne']
          _ = 1 := mul_one 1
      rwa [hcancel] at hmul

/-- **Bolte–Daniilidis–Lewis Nonsmooth Semialgebraic Kurdyka–Łojasiewicz Theorem (power
profile)**: every semialgebraic extended-real functional `φ : (Fin n → ℝ) → EReal` satisfies the
subdifferential KL inequality near every point `x₀` at level `(φ x₀).toReal` with a power
desingularizing profile `TauCeti.lojasiewiczProfile c θ` (`0 < c`, `θ ∈ Set.Ico 0 1`). -/
theorem exists_lojasiewiczProfile_subdiffKL_of_isSemialgebraicEReal {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsSemialgebraicEReal φ) (x₀ : Fin n → ℝ) :
    ∃ U ∈ 𝓝 x₀, ∃ η c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
      SatisfiesSubdiffKLOn φ U (φ x₀).toReal η (TauCeti.lojasiewiczProfile c θ) := by
  have hshift : IsSemialgebraicEReal (fun x ↦ φ x + ((-(φ x₀).toReal : ℝ) : EReal)) :=
    isSemialgebraicEReal_add hφ (isSemialgebraicEReal_const (-(φ x₀).toReal))
  obtain ⟨U, hU, η, c, θ, hc, hθ, hkl⟩ := exists_lojasiewiczProfile_subdiffKL_of_zero hshift x₀
  exact ⟨U, hU, η, c, θ, hc, hθ, shift_satisfiesSubdiffKLOn_iff.1 hkl⟩

/-- Every semialgebraic extended-real functional `φ : (Fin n → ℝ) → EReal` satisfies
`HasLocalSubdiffKLAt φ x₀` at every finite point `x₀` (`φ x₀ ≠ ⊤`). -/
theorem hasLocalSubdiffKLAt_of_isSemialgebraicEReal {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : IsSemialgebraicEReal φ) {x₀ : Fin n → ℝ} (htop : φ x₀ ≠ ⊤) :
    HasLocalSubdiffKLAt φ x₀ := by
  obtain ⟨U, hU, η, c, θ, _, _, hkl⟩ :=
    exists_lojasiewiczProfile_subdiffKL_of_isSemialgebraicEReal hφ x₀
  exact ⟨hφ.1 x₀, htop, U, hU, η, TauCeti.lojasiewiczProfile c θ, hkl⟩

/-- **Bolte–Daniilidis–Lewis Nonsmooth Semialgebraic KL Theorem**: every semialgebraic
extended-real functional `φ : (Fin n → ℝ) → EReal` is a subdifferential KL function. -/
theorem isSubdiffKLFun_of_isSemialgebraicEReal {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : IsSemialgebraicEReal φ) :
    IsSubdiffKLFun φ :=
  fun _ ⟨_, hξ⟩ ↦ hasLocalSubdiffKLAt_of_isSemialgebraicEReal hφ hξ.2.1

/-- Coordinate-free finite-dimensional nonsmooth semialgebraic KL theorem: if `φ : E → EReal` on a
real normed space `E` pulls back to an `IsSemialgebraicEReal` functional along a continuous linear
equivalence `e : (Fin n → ℝ) ≃L[ℝ] E`, then `IsSubdiffKLFun φ`. -/
theorem isSubdiffKLFun_of_isSemialgebraicEReal_comp {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} (e : (Fin n → ℝ) ≃L[ℝ] E) (hφ : IsSemialgebraicEReal (φ ∘ e)) :
    IsSubdiffKLFun φ :=
  (isSubdiffKLFun_comp_continuousLinearEquiv e).1 (isSubdiffKLFun_of_isSemialgebraicEReal hφ)

end MainTheorem

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive witness: the quadratic polynomial `x ↦ (x 0) ^ 2` on `Fin 1 → ℝ` is
`IsSemialgebraicEReal` and hence `IsSubdiffKLFun`. -/
theorem exists_nontrivial_isSemialgebraicEReal :
    ∃ φ : (Fin 1 → ℝ) → EReal, IsSemialgebraicEReal φ ∧ IsSubdiffKLFun φ := by
  have h : IsSemialgebraicEReal (fun x : Fin 1 → ℝ ↦ (((x 0) ^ 2 : ℝ) : EReal)) := by
    convert isSemialgebraicEReal_mvPolynomial (X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ) using 1
    ext x; simp
  exact ⟨_, h, isSubdiffKLFun_of_isSemialgebraicEReal h⟩

/-- `[Nontrivial]` negative witness: the characteristic indicator of `ℤ` in `Fin 1 → ℝ` is not
`IsSemialgebraicEReal` (since `ℤ` is not o-minimal). -/
theorem exists_nontrivial_not_isSemialgebraicEReal :
    ∃ φ : (Fin 1 → ℝ) → EReal, (∀ x, φ x ≠ ⊥) ∧ ¬ IsSemialgebraicEReal φ := by
  let Z : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.range (Int.cast : ℤ → ℝ)}
  refine ⟨charIndicator Z, fun x ↦ charIndicator_ne_bot Z x, fun h ↦ ?_⟩
  have hG : Real.semialgebraicOMinimalStructure.IsDefinable
      {z : Fin 2 → ℝ | charIndicator Z (Fin.init z) = (z (Fin.last 1) : EReal)} :=
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff.2 h.2
  have hZ_def : Real.semialgebraicOMinimalStructure.IsDefinable Z := by
    refine hG.exists_snoc.of_eq (Set.ext fun x ↦ ?_)
    simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    by_cases hx : x ∈ Z
    · simp only [charIndicator_of_mem hx, hx, iff_true]; exact ⟨0, rfl⟩
    · simp only [charIndicator_of_notMem hx, hx, iff_false, not_exists]
      intro t ht; exact EReal.coe_ne_top t ht.symm
  exact Real.OMinimalStructure.not_isDefinable_intCast Real.semialgebraicOMinimalStructure hZ_def

end Witnesses

end VariationalAnalysis
