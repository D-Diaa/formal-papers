/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.WilkieExponential
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.ModelTheory.OMinimality.Monotonicity.Defs
import PaperLib.ModelTheory.OMinimality.Monotonicity.Global
import PaperLib.ModelTheory.OMinimality.Monotonicity.Local
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonsmooth O-Minimal Kurdyka–Łojasiewicz Theorem

This module proves the **Bolte–Daniilidis–Lewis Nonsmooth O-Minimal Kurdyka–Łojasiewicz (`KL`)
Theorem** for arbitrary geometric o-minimal structures `D : Real.OMinimalStructure` on `ℝ` (under
standard Lean axioms), together with its specialization to `Real.anExpOMinimalStructure`
($\mathbb{R}_{\mathrm{an}, \exp}$):

1. `VariationalAnalysis.IsDefinableEReal` and closure under real definable functions, constants,
   polynomials, characteristic indicators, extended-real addition, linear pullbacks, coordinate
   reindexing, o-minimal enlargement (`isDefinableEReal_of_le`), and semialgebraic inclusion.
2. First-order definability of the Fréchet subdifferential graph in any `D : Real.OMinimalStructure`
   and definable Skolem curve selection along near-minimal dual-norm subgradients.
3. Bounded o-minimal curve asymptotics $t \|\gamma'(t)\|_\infty \to 0$ as $t \to 0^+$ without
   polynomial boundedness and Kurdyka's (1998) integral desingularizer $\psi(r) = \int_0^r g^{-1}$.
4. Local concave desingularizer existence (`exists_desingularizing_subdiffKL_of_isDefinableEReal`),
   `HasLocalSubdiffKLAt`, `IsSubdiffKLFun`, coordinate-free finite-dimensional invariance,
   specialization to `Real.anExpOMinimalStructure`, and non-vacuity / sharpness witnesses.

## Main declarations

- `VariationalAnalysis.IsDefinableEReal`, `VariationalAnalysis.isDefinableEReal_def`,
  `VariationalAnalysis.isDefinableEReal_iff`, `VariationalAnalysis.isDefinableEReal_coe`,
  `VariationalAnalysis.isDefinableEReal_const`, `VariationalAnalysis.isDefinableEReal_mvPolynomial`,
  `VariationalAnalysis.isDefinableEReal_charIndicator`, `VariationalAnalysis.isDefinableEReal_add`,
  `VariationalAnalysis.isDefinableEReal_comp_linearMap`,
  `VariationalAnalysis.isDefinableEReal_comp_linearEquiv`,
  `VariationalAnalysis.isDefinableEReal_preimage_coord`,
  `VariationalAnalysis.isDefinableEReal_of_le`,
  `VariationalAnalysis.isDefinable_of_isSemialgebraic`,
  `VariationalAnalysis.isDefinableEReal_of_isSemialgebraicEReal`.
- `VariationalAnalysis.exists_desingularizing_subdiffKL_of_isDefinableEReal`,
  `VariationalAnalysis.hasLocalSubdiffKLAt_of_isDefinableEReal`,
  `VariationalAnalysis.isSubdiffKLFun_of_isDefinableEReal`,
  `VariationalAnalysis.isSubdiffKLFun_of_isDefinableEReal_comp`,
  `VariationalAnalysis.isSubdiffKLFun_of_isAnExpDefinableEReal`,
  `VariationalAnalysis.isSubdiffKLFun_of_isAnExpDefinableEReal_comp`.
- `VariationalAnalysis.exists_nontrivial_isDefinableEReal`,
  `VariationalAnalysis.exists_nontrivial_isDefinableEReal_anExp`,
  `VariationalAnalysis.exists_nontrivial_not_isDefinableEReal`.
-/

@[expose] public section

open Filter Set Real.OMinimalStructure FirstOrder.Language MeasureTheory
open scoped Topology

namespace VariationalAnalysis

/-! ### Definable Extended-Real Functionals -/

section DefinableERealDefs

/-- An extended-real functional `φ : (Fin n → ℝ) → EReal` is *definable in `D`* if it never
takes the value `⊥` and its finite real graph `{(x, t) ∈ ℝ^n × ℝ | φ x = t}` is definable in
`D : Real.OMinimalStructure`. -/
def IsDefinableEReal (D : Real.OMinimalStructure) {n : ℕ} (φ : (Fin n → ℝ) → EReal) : Prop :=
  (∀ x, φ x ≠ ⊥) ∧
    D.IsDefinable {z : Fin (n + 1) → ℝ | φ (Fin.init z) = (z (Fin.last n) : EReal)}

/-- Definitional unfolding of `VariationalAnalysis.IsDefinableEReal`. -/
theorem isDefinableEReal_def (D : Real.OMinimalStructure) {n : ℕ} (φ : (Fin n → ℝ) → EReal) :
    IsDefinableEReal D φ = ((∀ x, φ x ≠ ⊥) ∧
      D.IsDefinable {z : Fin (n + 1) → ℝ | φ (Fin.init z) = (z (Fin.last n) : EReal)}) := rfl

/-- Characterization of `VariationalAnalysis.IsDefinableEReal`. -/
@[simp, grind =]
theorem isDefinableEReal_iff {D : Real.OMinimalStructure} {n : ℕ} {φ : (Fin n → ℝ) → EReal} :
    IsDefinableEReal D φ ↔ (∀ x, φ x ≠ ⊥) ∧
      D.IsDefinable {z : Fin (n + 1) → ℝ | φ (Fin.init z) = (z (Fin.last n) : EReal)} := Iff.rfl

/-- Every globally definable scalar function `f : (Fin n → ℝ) → ℝ` is definable as an
extended-real functional `x ↦ (f x : EReal)`. -/
theorem isDefinableEReal_coe {D : Real.OMinimalStructure} {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun Set.univ f) : IsDefinableEReal D (fun x ↦ (f x : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, hf.of_eq (Set.ext fun z ↦ ?_)⟩
  simp only [mem_ofPred_eq, mem_univ, true_and, EReal.coe_eq_coe_iff, eq_comm]

/-- Every constant real function is definable as an extended-real functional in `D`. -/
theorem isDefinableEReal_const (D : Real.OMinimalStructure) {n : ℕ} (c : ℝ) :
    IsDefinableEReal D (fun _ : Fin n → ℝ ↦ (c : EReal)) :=
  isDefinableEReal_coe (IsDefinableFun.const (IsDefinable.univ D n) c)

/-- Every real multivariate polynomial is definable as an extended-real functional in `D`. -/
theorem isDefinableEReal_mvPolynomial (D : Real.OMinimalStructure) {n : ℕ}
    (P : MvPolynomial (Fin n) ℝ) :
    IsDefinableEReal D (fun x : Fin n → ℝ ↦ (MvPolynomial.eval x P : EReal)) :=
  isDefinableEReal_coe (IsDefinableFun.of_mvPolynomial D (IsDefinable.univ D n) P)

/-- The characteristic indicator `charIndicator S` of a `D`-definable set `S` is definable in `D`.
-/
theorem isDefinableEReal_charIndicator {D : Real.OMinimalStructure} {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : D.IsDefinable S) : IsDefinableEReal D (charIndicator S) := by
  refine ⟨fun x ↦ charIndicator_ne_bot S x,
    ((hS.preimage_coord Fin.castSucc).inter
      (IsDefinable.poly_zero D (MvPolynomial.X (Fin.last n)))).of_eq (Set.ext fun z ↦ ?_)⟩
  simp only [mem_inter_iff, mem_ofPred_eq, MvPolynomial.eval_X]
  change (Fin.init z ∈ S ∧ z (Fin.last n) = 0) ↔
    charIndicator S (Fin.init z) = (z (Fin.last n) : EReal)
  by_cases hx : Fin.init z ∈ S
  · rw [charIndicator_of_mem hx, ← EReal.coe_zero, EReal.coe_eq_coe_iff, eq_comm]; simp [hx]
  · rw [charIndicator_of_notMem hx]; simp [hx, (EReal.coe_ne_top _).symm]

/-- Pointwise extended-real sum of two `D`-definable functionals is `D`-definable. -/
theorem isDefinableEReal_add {D : Real.OMinimalStructure} {n : ℕ} {φ₁ φ₂ : (Fin n → ℝ) → EReal}
    (h₁ : IsDefinableEReal D φ₁) (h₂ : IsDefinableEReal D φ₂) :
    IsDefinableEReal D (fun x ↦ φ₁ x + φ₂ x) := by
  refine ⟨fun x ↦ (EReal.add_ne_bot_iff.2 ⟨h₁.1 x, h₂.1 x⟩), ?_⟩
  let σ₁ : Fin (n + 1) → Fin ((n + 1) + 2) :=
    Fin.lastCases (Fin.natAdd (n + 1) 0) (fun i ↦ Fin.castAdd 2 i.castSucc)
  let σ₂ : Fin (n + 1) → Fin ((n + 1) + 2) :=
    Fin.lastCases (Fin.natAdd (n + 1) 1) (fun i ↦ Fin.castAdd 2 i.castSucc)
  let Psum : MvPolynomial (Fin ((n + 1) + 2)) ℝ :=
    MvPolynomial.X (Fin.natAdd (n + 1) 0) + MvPolynomial.X (Fin.natAdd (n + 1) 1) -
      MvPolynomial.X (Fin.castAdd 2 (Fin.last n))
  refine (((h₁.2.preimage_coord σ₁).inter (h₂.2.preimage_coord σ₂)).inter
    (IsDefinable.poly_zero D Psum)).exists_append.of_eq (Set.ext fun z ↦ ?_)
  have hinit1 : ∀ y : Fin 2 → ℝ, Fin.init (Fin.append z y ∘ σ₁) = Fin.init z := fun _ ↦
    funext fun i ↦ by
      simp only [Fin.init, Function.comp_apply, σ₁, Fin.lastCases_castSucc, Fin.append_left]
  have hinit2 : ∀ y : Fin 2 → ℝ, Fin.init (Fin.append z y ∘ σ₂) = Fin.init z := fun _ ↦
    funext fun i ↦ by
      simp only [Fin.init, Function.comp_apply, σ₂, Fin.lastCases_castSucc, Fin.append_left]
  have hlast1 : ∀ y : Fin 2 → ℝ, (Fin.append z y ∘ σ₁) (Fin.last n) = y 0 := fun y ↦ by
    change Fin.append z y (σ₁ (Fin.last n)) = y 0
    dsimp only [σ₁]; rw [Fin.lastCases_last, Fin.append_right]
  have hlast2 : ∀ y : Fin 2 → ℝ, (Fin.append z y ∘ σ₂) (Fin.last n) = y 1 := fun y ↦ by
    change Fin.append z y (σ₂ (Fin.last n)) = y 1
    dsimp only [σ₂]; rw [Fin.lastCases_last, Fin.append_right]
  simp only [mem_ofPred_eq, mem_inter_iff, map_sub, map_add, MvPolynomial.eval_X, Psum,
    Fin.append_right, Fin.append_left, sub_eq_zero]
  change (∃ y : Fin 2 → ℝ,
    (φ₁ (Fin.init (Fin.append z y ∘ σ₁)) = ((Fin.append z y ∘ σ₁) (Fin.last n) : EReal) ∧
     φ₂ (Fin.init (Fin.append z y ∘ σ₂)) = ((Fin.append z y ∘ σ₂) (Fin.last n) : EReal)) ∧
    y 0 + y 1 = z (Fin.last n)) ↔ _
  simp only [hinit1, hinit2, hlast1, hlast2]
  refine ⟨fun ⟨y, ⟨hy1, hy2⟩, hsum⟩ ↦ by rw [hy1, hy2, ← EReal.coe_add, hsum], fun heq ↦ ?_⟩
  have hne_top : φ₁ (Fin.init z) + φ₂ (Fin.init z) ≠ ⊤ := by rw [heq]; exact EReal.coe_ne_top _
  have h1_top : φ₁ (Fin.init z) ≠ ⊤ :=
    fun ht ↦ hne_top (by rw [ht, EReal.top_add_of_ne_bot (h₂.1 _)])
  have h2_top : φ₂ (Fin.init z) ≠ ⊤ :=
    fun ht ↦ hne_top (by rw [ht, EReal.add_top_of_ne_bot (h₁.1 _)])
  refine ⟨![(φ₁ (Fin.init z)).toReal, (φ₂ (Fin.init z)).toReal],
    ⟨(EReal.coe_toReal h1_top (h₁.1 _)).symm, (EReal.coe_toReal h2_top (h₂.1 _)).symm⟩, ?_⟩
  exact EReal.coe_eq_coe_iff.1 (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [EReal.coe_add, EReal.coe_toReal h1_top (h₁.1 _), EReal.coe_toReal h2_top (h₂.1 _), heq])

/-- Precomposition of a `D`-definable extended-real functional with a linear map is `D`-definable.
-/
theorem isDefinableEReal_comp_linearMap {D : Real.OMinimalStructure} {m n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    IsDefinableEReal D (fun x ↦ φ (L x)) := by
  refine ⟨fun x ↦ hφ.1 (L x), ?_⟩
  let F : (Fin (m + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun z ↦ Fin.snoc (L (Fin.init z)) (z (Fin.last m))
  have hF_map : D.IsDefinableMap Set.univ F := by
    refine ⟨IsDefinable.univ D (m + 1), fun k ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · exact (IsDefinableFun.proj (IsDefinable.univ D (m + 1)) (Fin.last m)).congr fun z _ ↦ by
        simp [F]
    · let P : MvPolynomial (Fin (m + 1)) ℝ :=
        ∑ j : Fin m, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j.castSucc
      refine (IsDefinableFun.of_mvPolynomial D (IsDefinable.univ D (m + 1)) P).congr fun z _ ↦ ?_
      have hdecomp : Fin.init z = ∑ j : Fin m, z j.castSucc • Pi.single j (1 : ℝ) := by
        ext j; simp [Fin.init, Finset.sum_apply, Pi.single_apply]
      simp only [F, Fin.snoc_castSucc, P, map_sum, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      conv_rhs => rw [hdecomp, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine (hφ.2.preimage_map hF_map).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq, mem_univ, true_and, F, Fin.init_snoc, Fin.snoc_last]

/-- Precomposition of a `D`-definable extended-real functional with a linear equivalence is
`D`-definable. -/
theorem isDefinableEReal_comp_linearEquiv {D : Real.OMinimalStructure} {m n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsDefinableEReal D (fun x ↦ φ (e x)) := isDefinableEReal_comp_linearMap hφ e.toLinearMap

/-- Coordinate reindexing of a `D`-definable extended-real functional is `D`-definable. -/
theorem isDefinableEReal_preimage_coord {D : Real.OMinimalStructure} {m n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (σ : Fin n → Fin m) :
    IsDefinableEReal D (fun x : Fin m → ℝ ↦ φ (x ∘ σ)) :=
  isDefinableEReal_comp_linearMap hφ
    { toFun := fun x ↦ x ∘ σ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Enlarging the o-minimal structure preserves definability of extended-real functionals. -/
theorem isDefinableEReal_of_le {D₁ D₂ : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (h : D₁ ≤ D₂) (hφ : IsDefinableEReal D₁ φ) :
    IsDefinableEReal D₂ φ := ⟨hφ.1, (Real.OMinimalStructure.le_iff.mp h) _ _ hφ.2⟩

/-- Every real semialgebraic set is definable in every geometric o-minimal structure `D` on `ℝ`. -/
theorem isDefinable_of_isSemialgebraic (D : Real.OMinimalStructure) {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : TauCeti.IsSemialgebraic S) : D.IsDefinable S :=
  hS.induction (motive := fun A ↦ D.IsDefinable A)
    (fun p ↦ IsDefinable.poly_zero D p)
    (fun p ↦ (IsDefinable.poly_le D p 0).compl.of_eq (Set.ext fun x ↦ by simp))
    (fun _ _ ih ↦ ih.compl) (fun _ _ _ _ ih₁ ih₂ ↦ ih₁.union ih₂)

/-- Every semialgebraic extended-real functional is definable in every geometric o-minimal
structure `D` on `ℝ`. -/
theorem isDefinableEReal_of_isSemialgebraicEReal (D : Real.OMinimalStructure) {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsSemialgebraicEReal φ) : IsDefinableEReal D φ :=
  ⟨hφ.1, isDefinable_of_isSemialgebraic D hφ.2⟩

end DefinableERealDefs

/-! ### Coordinate Dual Representation, Fréchet Subdifferential Graph, and Skolem Selection -/

section SubdiffDefinability

private lemma IsDefinable.forall_append {D : Real.OMinimalStructure} {n m : ℕ}
    {A : Set (Fin (n + m) → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinable {x : Fin n → ℝ | ∀ y : Fin m → ℝ, Fin.append x y ∈ A} :=
  hA.compl.exists_append.compl.of_eq (by ext x; simp)

private def coordDual {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

private lemma coordDual_apply {n : ℕ} (v y : Fin n → ℝ) :
    coordDual v y = ∑ i : Fin n, v i * y i := by simp [coordDual, smul_eq_mul]

private lemma coordDual_of_clm {n : ℕ} (ξ : (Fin n → ℝ) →L[ℝ] ℝ) :
    coordDual (fun i ↦ ξ (Pi.single i 1)) = ξ := by
  ext y; rw [coordDual_apply]
  have hdecomp : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hdecomp, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma norm_coordDual {n : ℕ} (v : Fin n → ℝ) : ‖coordDual v‖ = ∑ i : Fin n, |v i| := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      fun y ↦ ?_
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

private lemma isDefinableFun_l1Norm {D : Real.OMinimalStructure} {n : ℕ} :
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
    · exact h1.trans (mul_le_mul_of_nonneg_left
        ((le_abs_self (d i)).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i)) hε.le)
    · exact h2.trans (by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left
          ((neg_le_abs (d i)).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i)) hε.le)

private lemma isDefinable_frechetSubdiff_graph {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) :
    D.IsDefinable
      {z : Fin (n + n) → ℝ | coordDual (splitRight z) ∈ frechetSubdiff φ (splitLeft z)} := by
  let Gφ : Set (Fin (n + 1) → ℝ) := {z | φ (Fin.init z) = (z (Fin.last n) : EReal)}
  have hGφ : D.IsDefinable Gφ := hφ.2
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
  let U_w : Set (Fin (N + (n + 1)) → ℝ) := Set.univ
  have hU_w := IsDefinable.univ D (N + (n + 1))
  have hsum_v : ∀ s : Finset (Fin n),
      D.IsDefinableFun U_w (fun w ↦ ∑ i ∈ s, w (iv i) * (w (iy i) - w (ix i))) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => exact (IsDefinableFun.const hU_w 0).congr fun _ _ ↦ by simp
    | insert a s ha ih =>
      exact (((IsDefinableFun.proj hU_w (iv a)).mul
        ((IsDefinableFun.proj hU_w (iy a)).sub (IsDefinableFun.proj hU_w (ix a)))).add ih).congr
        fun w _ ↦ by simp [Finset.sum_insert ha]
  let diffFn : (Fin (N + (n + 1)) → ℝ) → ℝ :=
    fun w ↦ w ir + (∑ i : Fin n, w (iv i) * (w (iy i) - w (ix i))) - w is'
  have hdiffFn : D.IsDefinableFun U_w diffFn :=
    ((IsDefinableFun.proj hU_w ir).add (hsum_v Finset.univ)).sub (IsDefinableFun.proj hU_w is')
  let Q := {w : Fin (N + (n + 1)) → ℝ | diffFn w ≤ 0} ∪
    ⋃ i : Fin n, ({w | diffFn w ≤ w iε * (w (iy i) - w (ix i))} ∪
      {w | diffFn w ≤ -(w iε * (w (iy i) - w (ix i)))})
  have hQ : D.IsDefinable Q :=
    ((IsDefinable.le_fun hdiffFn (IsDefinableFun.const hU_w 0)).of_eq (by ext x; simp [U_w])).union
      (IsDefinable.iUnion_fin fun i ↦
        let term := (IsDefinableFun.proj hU_w iε).mul
          ((IsDefinableFun.proj hU_w (iy i)).sub (IsDefinableFun.proj hU_w (ix i)))
        ((IsDefinable.le_fun hdiffFn term).of_eq (by ext x; simp [U_w])).union
          ((IsDefinable.le_fun hdiffFn term.neg).of_eq (by ext x; simp [U_w])))
  have hBody : D.IsDefinable ((H₁ ∩ H₂)ᶜ ∪ Q) :=
    (((IsDefinable.dist_lt D n).preimage_coord σd).inter
      (hGφ.preimage_coord (Fin.natAdd N))).compl.union hQ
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
      change w (σd (Fin.castAdd n i).castSucc) = _; dsimp only [σd]
      rw [Fin.lastCases_castSucc, Fin.addCases_left, hw_y]
    have hσd_R : splitRight (Fin.init (w ∘ σd)) = x := funext fun i ↦ by
      change w (σd (Fin.natAdd n i).castSucc) = _; dsimp only [σd]
      rw [Fin.lastCases_castSucc, Fin.addCases_right, hw_x]
    have hσd_last : (w ∘ σd) (Fin.last (n + n)) = δ := by
      change w (σd (Fin.last (n + n))) = _; dsimp only [σd]; rw [Fin.lastCases_last, hw_δ]
    have hH₂_iff : w ∈ H₂ ↔ φ (Fin.init ys) = (ys (Fin.last n) : EReal) := by
      have : w ∘ Fin.natAdd N = ys := funext fun k ↦ Fin.append_right _ _ k
      change w ∘ Fin.natAdd N ∈ Gφ ↔ _; rw [this]; rfl
    have hH₁_iff : w ∈ H₁ ↔ dist (Fin.init ys) x < δ := by
      change dist (splitLeft (Fin.init (w ∘ σd))) (splitRight (Fin.init (w ∘ σd))) <
        (w ∘ σd) (Fin.last (n + n)) ↔ _
      rw [hσd_L, hσd_R, hσd_last]
    have hdiff_eq : diffFn w =
        r + (∑ i : Fin n, v i * (Fin.init ys i - x i)) - ys (Fin.last n) := by
      simp only [diffFn, hw_r, hw_v, hw_y, hw_x, hw_s]
    have hQ_iff : w ∈ Q ↔
        (r + (∑ i : Fin n, v i * (Fin.init ys i - x i)) - ys (Fin.last n) ≤ 0 ∨
          ∃ i : Fin n,
            r + (∑ j : Fin n, v j * (Fin.init ys j - x j)) - ys (Fin.last n) ≤
              ε * (Fin.init ys i - x i) ∨
            r + (∑ j : Fin n, v j * (Fin.init ys j - x j)) - ys (Fin.last n) ≤
              -(ε * (Fin.init ys i - x i))) := by
      simp only [Q, mem_union, mem_iUnion]
      change (diffFn w ≤ 0 ∨ ∃ i : Fin n,
        diffFn w ≤ w iε * (w (iy i) - w (ix i)) ∨
        diffFn w ≤ -(w iε * (w (iy i) - w (ix i)))) ↔ _
      rw [hdiff_eq, hw_ε]; simp only [hw_y, hw_x]
    rw [mem_union, mem_compl_iff, mem_inter_iff, hH₁_iff, hH₂_iff, hQ_iff]
    exact ⟨fun h ha hb ↦ h.elim (fun hab ↦ False.elim (hab ⟨ha, hb⟩)) id,
      fun h ↦ (em (dist (Fin.init ys) x < δ ∧
        φ (Fin.init ys) = (ys (Fin.last n) : EReal))).elim
        (fun hab ↦ Or.inr (h hab.1 hab.2)) Or.inl⟩
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, Fin.snoc_last,
    hxr, Gφ, Fin.init_snoc, not_lt]
  rw [mem_frechetSubdiff_iff_exists_pos]
  refine ⟨fun ⟨r, hφx, hall⟩ ↦ ⟨hφ.1 x, by rw [hφx]; exact EReal.coe_ne_top r, fun ε hε ↦ ?_⟩,
    fun ⟨hbot, htop, hall⟩ ↦ ⟨(φ x).toReal, (EReal.coe_toReal htop hbot).symm, fun ε ↦ ?_⟩⟩
  · rcases hall ε with hle0 | ⟨δ, hδ, hys⟩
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
  · by_cases hε : 0 < ε
    · right
      obtain ⟨δ, hδ, hball⟩ := hall ε hε
      refine ⟨δ, hδ, fun ys ↦ (hbody_iff (φ x).toReal ε δ ys).2 fun hdist hφy ↦ ?_⟩
      have hineq := hball (Fin.init ys) (by simpa [dist_eq_norm] using hdist)
      rw [hφy, EReal.coe_le_coe_iff, coordDual_apply] at hineq
      have hineq' : (φ x).toReal + (∑ i : Fin n, v i * (Fin.init ys i - x i)) -
          ε * ‖Fin.init ys - x‖ ≤ ys (Fin.last n) := hineq
      exact (real_le_mul_pi_norm_iff hε (Fin.init ys - x)).1 (by linarith)
    · exact Or.inl (not_lt.1 hε)

private lemma isDefinableFun_fiber_sInf {D : Real.OMinimalStructure} {n : ℕ} {δ₀ : ℝ}
    {A : Set (Fin (1 + (n + n)) → ℝ)} (hA : D.IsDefinable A)
    (hsub : ∀ t ∈ Set.Ioo 0 δ₀, ∃ z : Fin (n + n) → ℝ, Fin.append ![t] z ∈ A) :
    D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀}
      (fun u ↦ sInf {r : ℝ | ∃ z : Fin (n + n) → ℝ,
        Fin.append ![u 0] z ∈ A ∧ r = ∑ i : Fin n, |splitRight z i|}) := by
  let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
  have hU₀ : D.IsDefinable U₀ :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
  let σA₁ : Fin (1 + (n + n)) → Fin (2 + (n + n)) :=
    Fin.addCases (fun _ ↦ 0) (fun j ↦ Fin.natAdd 2 j)
  let Q₁ : Set (Fin 2 → ℝ) := {q | ∀ z : Fin (n + n) → ℝ,
    Fin.append ![q 0] z ∈ A → q 1 ≤ ∑ i : Fin n, |splitRight z i|}
  have hQ₁ : D.IsDefinable Q₁ := by
    have hU₁ := IsDefinable.univ D (2 + (n + n))
    have hl1₁ : D.IsDefinableFun Set.univ (fun w : Fin (2 + (n + n)) → ℝ ↦
        ∑ i : Fin n, |splitRight (fun j ↦ w (Fin.natAdd 2 j)) i|) :=
      (isDefinableFun_l1Norm (D := D) (n := n)).comp_map
        ⟨hU₁, fun i ↦ IsDefinableFun.proj hU₁ (Fin.natAdd 2 (Fin.natAdd n i))⟩ (fun _ _ ↦ trivial)
    refine (((hA.preimage_coord σA₁).inter
      (IsDefinable.le_fun (IsDefinableFun.proj hU₁ 1) hl1₁).compl).exists_append).compl.of_eq
      (Set.ext fun q ↦ ?_)
    have hσA₁ : ∀ z : Fin (n + n) → ℝ, Fin.append q z ∘ σA₁ = Fin.append ![q 0] z := fun z ↦
      funext (Fin.addCases (fun i ↦ by
          fin_cases i
          exact (Fin.append_left q z (0 : Fin 2)).trans
            (Fin.append_left ![q 0] z (0 : Fin 1)).symm)
        (fun j ↦ by
          simp only [Function.comp_apply, σA₁, Fin.addCases_right, Fin.append_right]))
    have hq1 (z : Fin (n + n) → ℝ) : Fin.append q z 1 = q 1 := by
      rw [show (1 : Fin (2 + (n + n))) = Fin.castAdd (n + n) 1 from
        Fin.ext (Nat.mod_eq_of_lt (a := 1) (b := 2 + (n + n)) (by omega)), Fin.append_left]
    simp only [Q₁, mem_compl_iff, mem_ofPred_eq, mem_inter_iff, mem_univ, true_and,
      not_exists, not_and, not_le, hσA₁, hq1, Fin.append_right]
    simp only [not_lt]
  let σA₂ : Fin (1 + (n + n)) → Fin (3 + (n + n)) :=
    Fin.addCases (fun _ ↦ 0) (fun j ↦ Fin.natAdd 3 j)
  have hQ₂ : D.IsDefinable {q : Fin 2 → ℝ | ∀ ε : ℝ, 0 < ε →
      ∃ z : Fin (n + n) → ℝ,
        Fin.append ![q 0] z ∈ A ∧ ∑ i : Fin n, |splitRight z i| < q 1 + ε} := by
    have hU₂ := IsDefinable.univ D (3 + (n + n))
    have hl1₂ : D.IsDefinableFun Set.univ (fun w : Fin (3 + (n + n)) → ℝ ↦
        ∑ i : Fin n, |splitRight (fun j ↦ w (Fin.natAdd 3 j)) i|) :=
      (isDefinableFun_l1Norm (D := D) (n := n)).comp_map
        ⟨hU₂, fun i ↦ IsDefinableFun.proj hU₂ (Fin.natAdd 3 (Fin.natAdd n i))⟩ (fun _ _ ↦ trivial)
    have hrhs₂ : D.IsDefinableFun Set.univ (fun w : Fin (3 + (n + n)) → ℝ ↦ w 1 + w 2) :=
      (IsDefinableFun.proj hU₂ 1).add (IsDefinableFun.proj hU₂ 2)
    have hInner := ((hA.preimage_coord σA₂).inter
      (IsDefinable.le_fun hrhs₂ hl1₂).compl).exists_append (n := 3) (m := n + n)
    refine (((IsDefinable.const_lt_coord D 0 (Fin.last 2)).compl.union hInner).forall_snoc).of_eq
      (Set.ext fun q ↦ ?_)
    have hσA₂ : ∀ (ε : ℝ) (z : Fin (n + n) → ℝ),
        Fin.append (Fin.snoc q ε) z ∘ σA₂ = Fin.append ![q 0] z := fun ε z ↦
      funext (Fin.addCases (fun i ↦ by
          fin_cases i
          exact (Fin.append_left (Fin.snoc q ε) z (0 : Fin 3)).trans
            (Fin.append_left ![q 0] z (0 : Fin 1)).symm)
        (fun j ↦ by
          simp only [Function.comp_apply, σA₂, Fin.addCases_right, Fin.append_right]))
    have hq1 (ε : ℝ) (z : Fin (n + n) → ℝ) : Fin.append (Fin.snoc q ε) z 1 = q 1 := by
      rw [show (1 : Fin (3 + (n + n))) = Fin.castAdd (n + n) (Fin.castSucc 1) from
        Fin.ext (Nat.mod_eq_of_lt (a := 1) (b := 3 + (n + n)) (by omega)),
        Fin.append_left, Fin.snoc_castSucc]
    have hq2 (ε : ℝ) (z : Fin (n + n) → ℝ) : Fin.append (Fin.snoc q ε) z 2 = ε := by
      rw [show (2 : Fin (3 + (n + n))) = Fin.castAdd (n + n) (Fin.last 2) from
        Fin.ext (Nat.mod_eq_of_lt (a := 2) (b := 3 + (n + n)) (by omega)),
        Fin.append_left, Fin.snoc_last]
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_univ, true_and,
      Fin.snoc_last, not_lt, not_le, imp_iff_not_or, hσA₂, hq1, hq2, Fin.append_right]
  refine ((hU₀.preimage_coord Fin.castSucc).inter (hQ₁.inter hQ₂)).of_eq (Set.ext fun q ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff, Q₁, U₀, Fin.init, Fin.castSucc_zero,
    show (Fin.last 1 : Fin 2) = 1 from rfl]
  refine and_congr_right fun hq0 ↦ ?_
  let S : Set ℝ := {r : ℝ | ∃ z : Fin (n + n) → ℝ,
    Fin.append ![q 0] z ∈ A ∧ r = ∑ i : Fin n, |splitRight z i|}
  have hSne : S.Nonempty := by obtain ⟨z, hz⟩ := hsub (q 0) hq0; exact ⟨_, z, hz, rfl⟩
  have hSbdd : BddBelow S :=
    ⟨0, by rintro _ ⟨z, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
  refine ⟨fun ⟨hlb, happrox⟩ ↦ le_antisymm
      (le_csInf hSne fun r ⟨z, hz, hr⟩ ↦ hr ▸ hlb z hz)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_),
    fun h ↦ h ▸ ⟨fun z hz ↦ csInf_le hSbdd ⟨z, hz, rfl⟩, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨z, hz, hlt⟩ := happrox ε hε; exact (csInf_le hSbdd ⟨z, hz, rfl⟩).trans hlt.le
  · obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right (sInf S) hε)
    exact ⟨z, hz, hlt⟩

private lemma exists_skolem_curve_of_fiber_sInf {D : Real.OMinimalStructure} {n : ℕ} {δ₀ : ℝ}
    {A : Set (Fin (1 + (n + n)) → ℝ)} {g : ℝ → ℝ}
    (hA : D.IsDefinable A)
    (hg_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ g (u 0)))
    (hex : ∀ t ∈ Set.Ioo 0 δ₀, ∃ z : Fin (n + n) → ℝ,
      Fin.append ![t] z ∈ A ∧ ∑ i : Fin n, |splitRight z i| ≤ 2 * g t + t) :
    ∃ s : (Fin 1 → ℝ) → (Fin (n + n) → ℝ),
      D.IsDefinableMap Set.univ s ∧
      ∀ t ∈ Set.Ioo 0 δ₀,
        Fin.append ![t] (s ![t]) ∈ A ∧
        ∑ i : Fin n, |splitRight (s ![t]) i| ≤ 2 * g t + t := by
  let W : Set (Fin (1 + (n + n)) → ℝ) := {w | 0 < w 0 ∧ w 0 < δ₀}
  have hW : D.IsDefinable W :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
  have hl1_W : D.IsDefinableFun W (fun w ↦ ∑ i : Fin n, |splitRight (splitRight w) i|) :=
    (isDefinableFun_l1Norm (D := D) (n := n)).comp_map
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

end SubdiffDefinability

/-! ### O-Minimal Curve Asymptotics and Kurdyka's Integral Desingularizer -/

section OMinimalCurveHelpers

private lemma exists_pos_le_and_lt_of_fin_pos {n : ℕ} {b : ℝ} (hb : 0 < b)
    {f : Fin n → ℝ} (hf : ∀ i, f i ∈ Set.Ioo 0 b) :
    ∃ δ > (0 : ℝ), δ < b ∧ ∀ i, δ ≤ f i := by
  by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨i₀, hi₀⟩ := id h
    refine ⟨Finset.univ.inf' h f, (Finset.lt_inf'_iff h).2 fun i _ ↦ (hf i).1,
      (Finset.inf'_le f hi₀).trans_lt (hf i₀).2, fun i ↦ Finset.inf'_le f (Finset.mem_univ i)⟩
  · refine ⟨b / 2, half_pos hb, half_lt_self hb, fun i ↦ False.elim (h ⟨i, Finset.mem_univ i⟩)⟩

private lemma exists_Ioo_disjoint_of_finite {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {F : Set ℝ} (hF : F.Finite) :
    ∃ δ₁ ∈ Set.Ioo 0 δ₀, Disjoint (Set.Ioo 0 δ₁) F := by
  classical
  let G : Finset ℝ := hF.toFinset.filter (fun t ↦ 0 < t ∧ t < δ₀)
  by_cases hG : G.Nonempty
  · let m := G.min' hG
    have hm : m ∈ G := Finset.min'_mem G hG
    refine ⟨m, (Finset.mem_filter.mp hm).2, Set.disjoint_left.mpr fun t ht htF ↦ ?_⟩
    exact ht.2.not_ge (Finset.min'_le G t (Finset.mem_filter.mpr
      ⟨hF.mem_toFinset.mpr htF, ht.1, ht.2.trans (Finset.mem_filter.mp hm).2.2⟩))
  · rw [Finset.not_nonempty_iff_eq_empty] at hG
    refine ⟨δ₀ / 2, ⟨half_pos hδ₀, half_lt_self hδ₀⟩, Set.disjoint_left.mpr fun t ht htF ↦ ?_⟩
    have htG : t ∈ G := Finset.mem_filter.mpr
      ⟨hF.mem_toFinset.mpr htF, ht.1, ht.2.trans (half_lt_self hδ₀)⟩
    rw [hG] at htG; exact Finset.notMem_empty t htG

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
    obtain ⟨δ₁, hδ₁, h1⟩ := exists_Ioo_disjoint_biUnion_of_finite h𝒥 hI_disj
    obtain ⟨δ₂, hδ₂, hdisjF⟩ := exists_Ioo_disjoint_of_finite one_pos hF
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂.1,
      Or.inl (Set.eq_empty_of_forall_notMem fun t ⟨ht, htS⟩ ↦ ?_)⟩
    rw [hEq] at htS
    rcases htS with htF | htJ
    · exact Set.disjoint_left.mp hdisjF ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ htF
    · exact Set.notMem_empty t <| h1 ▸ ⟨⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, htJ⟩

private lemma definableFun_lang_of_fin_one {D : Real.OMinimalStructure} {U : Set (Fin 1 → ℝ)}
    {f : ℝ → ℝ} (hf : D.IsDefinableFun U (fun x ↦ f (x 0))) :
    (Set.univ : Set ℝ).DefinableFun D.lang
      (fun x : Fin 1 → ℝ ↦ by classical exact if x ∈ U then f (x 0) else 0) := by
  classical
  have hdef : D.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ if x ∈ U then f (x 0) else 0) := by
    rw [← union_compl_self U]
    exact IsDefinableFun.glue hf (IsDefinableFun.const hf.definable_domain.compl 0)
      (fun x hx ↦ by simp [hx]) (fun x hx ↦ by simp [hx.2])
  rw [Set.DefinableFun]
  have hlang : (Set.univ : Set ℝ).Definable D.lang
      {z : Fin 2 → ℝ | z (Fin.last 1) = if Fin.init z ∈ U then f (Fin.init z 0) else 0} :=
    definable_lang_iff.mpr (hdef.of_eq (by ext z; simp))
  let σ : Fin 2 → Option (Fin 1) := ![some 0, none]
  convert hlang.preimage_comp σ using 1
  ext w
  have h0 : Fin.init (w ∘ σ) = fun i : Fin 1 ↦ w (some i) := by ext i; fin_cases i; rfl
  change ((if (fun i ↦ w (some i)) ∈ U then f (w (some 0)) else 0) = w none) ↔
    (w (σ (Fin.last 1)) = if Fin.init (w ∘ σ) ∈ U then f (Fin.init (w ∘ σ) 0) else 0)
  rw [h0]; exact eq_comm

private lemma exists_Ioo_isConstOrStrictMonoOn_of_isDefinableFun {D : Real.OMinimalStructure}
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {f : ℝ → ℝ}
    (hf : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ f (u 0))) :
    ∃ δ₁ ∈ Set.Ioo 0 δ₀, Set.IsConstOrStrictMonoOn f (Set.Ioo 0 δ₁) := by
  classical
  let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
  let g : ℝ → ℝ := fun t ↦ if ![t] ∈ U₀ then f t else 0
  have hg_def : (Set.univ : Set ℝ).DefinableFun D.lang (fun x : Fin 1 → ℝ ↦ g (x 0)) := by
    convert definableFun_lang_of_fin_one hf using 1
    ext x
    have hx : ![x 0] = x := by ext i; fin_cases i; rfl
    dsimp only [g]; rw [hx]; by_cases h : x ∈ U₀ <;> simp [U₀, h]
  obtain ⟨P, 𝒥, hpart⟩ :=
    FirstOrder.Language.exists_isMonotonicityPartition_of_definableFun
      hg_def (Set.IsOpenIntervalOrRay.Ioo 0 δ₀)
  obtain ⟨δ', hδ'_mem, hdisjP⟩ := exists_Ioo_disjoint_of_finite hδ₀ hpart.finite_points
  let δ₁ : ℝ := δ' / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ'_mem.1
  have hδ₁_lt' : δ₁ < δ' := half_lt_self hδ'_mem.1
  have hδ₁_lt₀ : δ₁ < δ₀ := hδ₁_lt'.trans hδ'_mem.2
  have hδ₁_in : δ₁ ∈ Set.Ioo 0 δ₀ := ⟨hδ₁_pos, hδ₁_lt₀⟩
  have hδ₁_mem_u : δ₁ ∈ P ∪ ⋃₀ 𝒥 := hpart.eq_union ▸ hδ₁_in
  obtain ⟨J, hJ, hδ₁J⟩ := hδ₁_mem_u.resolve_left (Set.disjoint_left.mp hdisjP ⟨hδ₁_pos, hδ₁_lt'⟩)
  have hno_left : ∀ a : ℝ, 0 < a → a < δ₁ → a ∉ J →
      (∀ y, a < y → y < δ₁ → y ∈ J) → False := by
    intro a ha_pos ha_lt ha_notJ h_inJ
    have ha_mem_u : a ∈ P ∪ ⋃₀ 𝒥 := hpart.eq_union ▸ ⟨ha_pos, ha_lt.trans hδ₁_lt₀⟩
    obtain ⟨J', hJ', haJ'⟩ := ha_mem_u.resolve_left
      (Set.disjoint_left.mp hdisjP ⟨ha_pos, ha_lt.trans hδ₁_lt'⟩)
    have hJ'_open : IsOpen J' := by
      rcases hpart.isOpenIntervalOrRay_of_mem hJ' with
        rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      exacts [isOpen_empty, isOpen_univ, isOpen_Iio, isOpen_Ioi, isOpen_Ioo]
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hJ'_open a haJ'
    let y : ℝ := a + min (r / 2) ((δ₁ - a) / 2)
    have hy_inJ' : y ∈ J' := hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr ha_lt)))]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos))
    exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hJ' hJ (fun h ↦ ha_notJ (h ▸ haJ')))
      hy_inJ' (h_inJ y (lt_add_of_pos_right a (lt_min (half_pos hr_pos)
        (half_pos (sub_pos.mpr ha_lt))))
        (by have := min_le_right (r / 2) ((δ₁ - a) / 2); dsimp [y]; linarith))
  have hsubJ : Set.Ioo 0 δ₁ ⊆ J := by
    rcases Set.isOpenIntervalOrRay_iff.mp (hpart.isOpenIntervalOrRay_of_mem hJ) with
      rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · exact False.elim hδ₁J
    · exact subset_univ _
    · exact fun t ht ↦ ht.2.trans hδ₁J
    · intro t ht
      by_cases hat : a < t
      · exact hat
      · exact False.elim (hno_left a (ht.1.trans_le (not_lt.mp hat)) hδ₁J (lt_irrefl a)
          fun _ hy _ ↦ hy)
    · intro t ht
      refine ⟨?_, ht.2.trans hδ₁J.2⟩
      by_cases hat : a < t
      · exact hat
      · exact False.elim (hno_left a (ht.1.trans_le (not_lt.mp hat)) hδ₁J.1
          (fun h ↦ lt_irrefl a h.1) fun _ hy1 hy2 ↦ ⟨hy1, hy2.trans hδ₁J.2⟩)
  have hEq : Set.EqOn g f (Set.Ioo 0 δ₁) := fun t ht ↦ by
    have htU : ![t] ∈ U₀ := ⟨ht.1, ht.2.trans hδ₁_lt₀⟩
    simp [g, htU]
  refine ⟨δ₁, hδ₁_in, ?_⟩
  rcases Set.isConstOrStrictMonoOn_iff.mp
      ((hpart.isConstOrStrictMonoOn_of_mem hJ).mono hsubJ) with ⟨c, hc⟩ | hmono | hanti
  · exact .const fun t ht ↦ (hEq ht).symm.trans (hc t ht)
  · exact .strictMonoOn fun s hs t ht hst ↦ by rw [← hEq hs, ← hEq ht]; exact hmono hs ht hst
  · exact .strictAntiOn fun s hs t ht hst ↦ by rw [← hEq hs, ← hEq ht]; exact hanti hs ht hst

private lemma tendsto_mul_deriv_nhdsGT_zero_of_monotoneOn_deriv {δ₁ M : ℝ} (hδ₁ : 0 < δ₁)
    {γ : ℝ → ℝ} (hdiff : ∀ t ∈ Set.Ioo 0 δ₁, DifferentiableAt ℝ γ t)
    (hmono : MonotoneOn (deriv γ) (Set.Ioo 0 δ₁))
    (hbdd : ∀ t ∈ Set.Ioo 0 δ₁, |γ t| ≤ M) :
    Tendsto (fun t ↦ t * deriv γ t) (𝓝[>] 0) (𝓝 0) := by
  by_cases hnonneg : ∀ t ∈ Set.Ioo 0 δ₁, 0 ≤ deriv γ t
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
        nhdsWithin_le_nhds).mul_const (deriv γ (δ₁ / 2))) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₁)] with t ht
      exact mul_nonneg ht.1.le (hnonneg t ⟨ht.1, ht.2.trans (half_lt_self hδ₁)⟩)
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₁)] with t ht
      exact mul_le_mul_of_nonneg_left
        (hmono ⟨ht.1, ht.2.trans (half_lt_self hδ₁)⟩ ⟨half_pos hδ₁, half_lt_self hδ₁⟩ ht.2.le)
        ht.1.le
  · push Not at hnonneg
    obtain ⟨t₀, ht₀, ht₀_neg⟩ := hnonneg
    have hnonpos : ∀ t ∈ Set.Ioo 0 t₀, deriv γ t ≤ 0 := fun t ht ↦
      (hmono ⟨ht.1, ht.2.trans ht₀.2⟩ ht₀ ht.2.le).trans ht₀_neg.le
    have hcont₀ : ContinuousOn γ (Set.Ioo 0 t₀) := fun t ht ↦
      (hdiff t ⟨ht.1, ht.2.trans ht₀.2⟩).continuousAt.continuousWithinAt
    have hdiff₀ : DifferentiableOn ℝ γ (interior (Set.Ioo 0 t₀)) := by
      rw [interior_Ioo]
      exact fun t ht ↦ (hdiff t ⟨ht.1, ht.2.trans ht₀.2⟩).differentiableWithinAt
    have hanti : AntitoneOn γ (Set.Ioo 0 t₀) :=
      antitoneOn_of_deriv_nonpos (convex_Ioo 0 t₀) hcont₀ hdiff₀ (by rwa [interior_Ioo])
    let S : Set ℝ := γ '' Set.Ioo 0 t₀
    have hSne : S.Nonempty := ⟨γ (t₀ / 2), t₀ / 2, ⟨half_pos ht₀.1, half_lt_self ht₀.1⟩, rfl⟩
    have hSbdd : BddAbove S := ⟨M, by
      rintro _ ⟨t, ht, rfl⟩
      exact (le_abs_self (γ t)).trans (hbdd t ⟨ht.1, ht.2.trans ht₀.2⟩)⟩
    let L : ℝ := sSup S
    have hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 L) := by
      refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · obtain ⟨_, ⟨s, hs, rfl⟩, has⟩ := exists_lt_of_lt_csSup hSne ha
        filter_upwards [Ioo_mem_nhdsGT hs.1] with t ht
        exact has.trans_le (hanti ⟨ht.1, ht.2.trans hs.2⟩ hs ht.2.le)
      · filter_upwards [Ioo_mem_nhdsGT ht₀.1] with t ht
        exact (le_csSup hSbdd ⟨t, ht, rfl⟩).trans_lt hb
    have hhalf_lim : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
          nhdsWithin_le_nhds).div_const 2)
        (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun t ht ↦ half_pos ht.1)
    have hdiff_lim : Tendsto (fun t : ℝ ↦ 2 * (γ (t / 2) - γ t)) (𝓝[>] 0) (𝓝 0) := by
      have hsub := ((hγ_lim.comp hhalf_lim).sub hγ_lim).const_mul (2 : ℝ)
      rw [sub_self, mul_zero] at hsub
      exact hsub
    have hneg_lim : Tendsto (fun t : ℝ ↦ -(t * deriv γ t)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff_lim ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT ht₀.1] with t ht
        exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos ht.1.le (hnonpos t ht))
      · filter_upwards [Ioo_mem_nhdsGT ht₀.1] with t ht
        have hIcc_sub : Set.Icc (t / 2) t ⊆ Set.Ioo 0 t₀ := fun x hx ↦
          ⟨(half_pos ht.1).trans_le hx.1, hx.2.trans_lt ht.2⟩
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope γ (half_lt_self ht.1)
          (fun x hx ↦ (hdiff x
            ⟨(hIcc_sub hx).1, (hIcc_sub hx).2.trans ht₀.2⟩).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hdiff x ⟨(hIcc_sub (Ioo_subset_Icc_self hx)).1,
            (hIcc_sub (Ioo_subset_Icc_self hx)).2.trans ht₀.2⟩).differentiableWithinAt)
        have hmul_le : t * deriv γ ξ ≤ t * deriv γ t := mul_le_mul_of_nonneg_left
          (hmono ⟨(half_pos ht.1).trans hξ.1, hξ.2.trans (ht.2.trans ht₀.2)⟩
            ⟨ht.1, ht.2.trans ht₀.2⟩ hξ.2.le) ht.1.le
        have hξ_eq : t * deriv γ ξ = 2 * (γ t - γ (t / 2)) := by
          have hsub : t - t / 2 = t / 2 := by ring
          rw [hslope, hsub, show t * ((γ t - γ (t / 2)) / (t / 2)) =
            2 * ((t / 2) * ((γ t - γ (t / 2)) / (t / 2))) by ring,
            mul_div_cancel₀ _ (half_pos ht.1).ne']
        linarith
    simpa using hneg_lim.neg

private lemma tendsto_mul_deriv_nhdsGT_zero_of_bounded {D : Real.OMinimalStructure}
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {γ : ℝ → ℝ}
    (hγ_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ γ (u 0)))
    (hbdd : ∃ M : ℝ, ∀ t ∈ Set.Ioo 0 δ₀, |γ t| ≤ M) :
    ∃ δ₁ ∈ Set.Ioo 0 δ₀, (∀ t ∈ Set.Ioo 0 δ₁, DifferentiableAt ℝ γ t) ∧
      Tendsto (fun t ↦ t * deriv γ t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
  have hUo : IsOpen U₀ :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  obtain ⟨δ₁', hδ₁'_mem, hdisj_nd⟩ :=
    exists_Ioo_disjoint_of_finite hδ₀ (finite_not_differentiableAt_of_isDefinableFun hUo hγ_def)
  have hdiff₁' : ∀ t ∈ Set.Ioo 0 δ₁', DifferentiableAt ℝ γ t := fun t ht ↦ by
    by_contra hnd
    exact Set.disjoint_left.mp hdisj_nd ht ⟨⟨ht.1, ht.2.trans hδ₁'_mem.2⟩, hnd⟩
  let U₁' : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₁'}
  have hU₁' : D.IsDefinable U₁' :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₁')
  have hderiv_def : D.IsDefinableFun U₁' (fun u ↦ deriv γ (u 0)) := by
    have hpd := IsDefinableFun.partialDeriv hUo hγ_def 0
    have hupd : ∀ x : Fin 1 → ℝ, (fun t : ℝ ↦ γ (Function.update x 0 t 0)) = γ := fun _ ↦ by
      ext t; simp
    have hsub : U₁' ⊆ {x : Fin 1 → ℝ | x ∈ U₀ ∧
        DifferentiableAt ℝ (fun t : ℝ ↦ γ (Function.update x 0 t 0)) (x 0)} := fun x hx ↦ by
      dsimp only [mem_ofPred_eq]; rw [hupd x]
      exact ⟨⟨hx.1, hx.2.trans hδ₁'_mem.2⟩, hdiff₁' (x 0) hx⟩
    exact (hpd.mono hU₁' hsub).congr fun x _ ↦ by
      change deriv (fun t : ℝ ↦ γ (Function.update x 0 t 0)) (x 0) = deriv γ (x 0)
      rw [hupd]
  obtain ⟨δ₁, hδ₁_mem, hreg⟩ :=
    exists_Ioo_isConstOrStrictMonoOn_of_isDefinableFun hδ₁'_mem.1 hderiv_def
  have hδ₁_in : δ₁ ∈ Set.Ioo 0 δ₀ := ⟨hδ₁_mem.1, hδ₁_mem.2.trans hδ₁'_mem.2⟩
  have hdiff₁ : ∀ t ∈ Set.Ioo 0 δ₁, DifferentiableAt ℝ γ t := fun t ht ↦
    hdiff₁' t ⟨ht.1, ht.2.trans hδ₁_mem.2⟩
  have hbdd₁ : ∀ t ∈ Set.Ioo 0 δ₁, |γ t| ≤ M := fun t ht ↦ hM t ⟨ht.1, ht.2.trans hδ₁_in.2⟩
  refine ⟨δ₁, hδ₁_in, hdiff₁, ?_⟩
  rcases Set.isConstOrStrictMonoOn_iff.mp hreg with ⟨c, hc⟩ | hmono | hanti
  · exact tendsto_mul_deriv_nhdsGT_zero_of_monotoneOn_deriv hδ₁_mem.1 hdiff₁
      (fun x hx y hy _ ↦ by rw [hc x hx, hc y hy]) hbdd₁
  · exact tendsto_mul_deriv_nhdsGT_zero_of_monotoneOn_deriv hδ₁_mem.1 hdiff₁ hmono.monotoneOn hbdd₁
  · have hderiv_neg : ∀ t ∈ Set.Ioo 0 δ₁, deriv (-γ) t = -deriv γ t := fun t ht ↦
      (hdiff₁ t ht).hasDerivAt.neg.deriv
    have hlim_neg := tendsto_mul_deriv_nhdsGT_zero_of_monotoneOn_deriv hδ₁_mem.1
      (fun t ht ↦ (hdiff₁ t ht).neg) (fun x hx y hy hxy ↦ by
        rw [hderiv_neg x hx, hderiv_neg y hy]; exact neg_le_neg (hanti.antitoneOn hx hy hxy))
      (fun t ht ↦ by change |-γ t| ≤ M; rw [abs_neg]; exact hbdd₁ t ht)
    have hlim_neg' : Tendsto (fun t ↦ -(t * deriv γ t)) (𝓝[>] 0) (𝓝 0) :=
      hlim_neg.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ₁_mem.1) fun t ht ↦
        show t * deriv (-γ) t = -(t * deriv γ t) by rw [hderiv_neg t ht, mul_neg])
    simpa using hlim_neg'.neg

private lemma intervalIntegrable_and_integral_abs_deriv_of_monotoneOn {δ₃ a b : ℝ}
    {f : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < δ₃)
    (hdiff : ∀ t ∈ Set.Ioo 0 δ₃, DifferentiableAt ℝ f t)
    (hmono : MonotoneOn f (Set.Ioo 0 δ₃)) :
    IntervalIntegrable (fun x ↦ |deriv f x|) volume a b ∧
      (∫ x in a..b, |deriv f x|) = |f b - f a| := by
  have huIcc : Set.uIcc a b ⊆ Set.Ioo 0 δ₃ := by
    rw [Set.uIcc_of_le hab]; exact fun x hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hnonneg : ∀ x ∈ Set.Ioo 0 δ₃, 0 ≤ deriv f x := fun x hx ↦ by
    refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 (hdiff x hx).hasDerivAt) ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx), self_mem_nhdsWithin] with y hy hne
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hyx | hxy
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (hmono hy hx hyx.le)) (sub_nonpos.2 hyx.le)
    · exact div_nonneg (sub_nonneg.2 (hmono hx hy hxy.le)) (sub_nonneg.2 hxy.le)
  have hderiv_u : ∀ x ∈ Set.uIcc a b, HasDerivAt f (deriv f x) x := fun x hx ↦
    (hdiff x (huIcc hx)).hasDerivAt
  have hint : IntervalIntegrable (deriv f) volume a b :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (fun x hx ↦ (hdiff x (huIcc hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv_u x (Set.Ioo_subset_Icc_self hx))
      (fun x hx ↦ hnonneg x (huIcc (Set.Ioo_subset_Icc_self hx)))
  have hcongr : Set.EqOn (deriv f) (fun x ↦ |deriv f x|) (Set.uIcc a b) := fun x hx ↦
    (abs_of_nonneg (hnonneg x (huIcc hx))).symm
  refine ⟨hint.congr (hcongr.mono Set.uIoc_subset_uIcc), ?_⟩
  rw [← intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hint,
    abs_of_nonneg (sub_nonneg.2 (hmono ⟨ha, hab.trans_lt hb⟩ ⟨ha.trans_le hab, hb⟩ hab))]

private lemma intervalIntegrable_and_integral_abs_deriv_of_isConstOrStrictMonoOn {δ₃ a b : ℝ}
    {f : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < δ₃)
    (hdiff : ∀ t ∈ Set.Ioo 0 δ₃, DifferentiableAt ℝ f t)
    (hreg : Set.IsConstOrStrictMonoOn f (Set.Ioo 0 δ₃)) :
    IntervalIntegrable (fun x ↦ |deriv f x|) volume a b ∧
      (∫ x in a..b, |deriv f x|) = |f b - f a| := by
  have huIcc : Set.uIcc a b ⊆ Set.Ioo 0 δ₃ := by
    rw [Set.uIcc_of_le hab]; exact fun x hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  rcases Set.isConstOrStrictMonoOn_iff.mp hreg with ⟨c, hc⟩ | hmono | hanti
  · have hzero : Set.EqOn (fun x ↦ |deriv f x|) (fun _ ↦ 0) (Set.uIcc a b) := fun x hx ↦ by
      have hd : HasDerivAt f 0 x := (hasDerivAt_const x c).congr_of_eventuallyEq
        (Filter.mem_of_superset ((isOpen_Ioo (a := 0) (b := δ₃)).mem_nhds (huIcc hx))
          fun y hy ↦ hc y hy)
      dsimp only; rw [hd.deriv, abs_zero]
    refine ⟨intervalIntegrable_const.congr (hzero.symm.mono Set.uIoc_subset_uIcc), ?_⟩
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero,
      hc b ⟨ha.trans_le hab, hb⟩, hc a ⟨ha, hab.trans_lt hb⟩, sub_self, abs_zero]
  · exact intervalIntegrable_and_integral_abs_deriv_of_monotoneOn ha hab hb hdiff hmono.monotoneOn
  · have hderiv_neg : ∀ t ∈ Set.Ioo 0 δ₃, |deriv (-f) t| = |deriv f t| := fun t ht ↦ by
      rw [(hdiff t ht).hasDerivAt.neg.deriv, abs_neg]
    obtain ⟨hint, heq⟩ := intervalIntegrable_and_integral_abs_deriv_of_monotoneOn ha hab hb
      (fun t ht ↦ (hdiff t ht).neg) (fun x hx y hy hxy ↦ neg_le_neg (hanti.antitoneOn hx hy hxy))
    refine ⟨hint.congr (fun x hx ↦ hderiv_neg x (huIcc (Set.uIoc_subset_uIcc hx))), ?_⟩
    rw [← intervalIntegral.integral_congr (fun x hx ↦ hderiv_neg x (huIcc hx)), heq]
    change |-f b - -f a| = |f b - f a|
    rw [show -f b - -f a = -(f b - f a) by ring, abs_neg]

private lemma exists_isDesingularizingOn_of_curve_ineq {D : Real.OMinimalStructure} {n : ℕ}
    {δ₀ δ₂ M : ℝ} (hδ₂_pos : 0 < δ₂) (hδ₂_lt : δ₂ < δ₀)
    {g : ℝ → ℝ} {γ : ℝ → Fin n → ℝ}
    (hg_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ g (u 0)))
    (hγ_def : ∀ i : Fin n,
      D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ γ (u 0) i))
    (hγ_diff : ∀ t ∈ Set.Ioo 0 δ₂, ∀ i : Fin n, DifferentiableAt ℝ (fun r ↦ γ r i) t)
    (hγ_bdd : ∀ t ∈ Set.Ioo 0 δ₀, ∀ i : Fin n, |γ t i| ≤ M)
    (hcurve_ineq : ∀ t ∈ Set.Ioo 0 δ₂, 1 ≤ (2 * g t + t) * ‖deriv γ t‖)
    (ht_deriv_lim : Tendsto (fun t ↦ t * ‖deriv γ t‖) (𝓝[>] 0) (𝓝 0)) :
    ∃ (η : ℝ) (ψ : ℝ → ℝ),
      0 < η ∧ η < δ₀ ∧
      TauCeti.IsDesingularizingOn η ψ ∧
      ∀ t ∈ Set.Ioo 0 η, ContinuousAt g t ∧ 1 ≤ deriv ψ t * g t := by
  let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
  have hUo : IsOpen U₀ :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  obtain ⟨δ_c1, hδ_c1_mem, hdisj_c1⟩ :=
    exists_Ioo_disjoint_of_finite hδ₂_pos (finite_not_contDiffAt_one_of_isDefinableFun hUo hg_def)
  have hg_c1 : ∀ t ∈ Set.Ioo 0 δ_c1, ContDiffAt ℝ 1 g t := fun t ht ↦ by
    by_contra hnc
    exact Set.disjoint_left.mp hdisj_c1 ht ⟨⟨ht.1, ht.2.trans (hδ_c1_mem.2.trans hδ₂_lt)⟩, hnc⟩
  let U_c1 : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ_c1}
  have hU_c1 : D.IsDefinable U_c1 :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ_c1)
  obtain ⟨δ_g, hδ_g_mem, hg_reg_g⟩ := exists_Ioo_isConstOrStrictMonoOn_of_isDefinableFun
    hδ_c1_mem.1 (hg_def.mono hU_c1 fun _ hx ↦ ⟨hx.1, hx.2.trans (hδ_c1_mem.2.trans hδ₂_lt)⟩)
  let U_g : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ_g}
  have hU_g : D.IsDefinable U_g :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ_g)
  have hγ_coord_reg : ∀ i : Fin n, ∃ δi ∈ Set.Ioo 0 δ_g,
      Set.IsConstOrStrictMonoOn (fun r ↦ γ r i) (Set.Ioo 0 δi) := fun i ↦
    exists_Ioo_isConstOrStrictMonoOn_of_isDefinableFun hδ_g_mem.1
      ((hγ_def i).mono hU_g fun _ hx ↦
        ⟨hx.1, hx.2.trans (hδ_g_mem.2.trans (hδ_c1_mem.2.trans hδ₂_lt))⟩)
  choose δ_γ hδ_γ_mem hδ_γ_reg using hγ_coord_reg
  obtain ⟨δ_lim, hδ_lim_pos, hδ_lim_bound⟩ := Metric.mem_nhdsWithin_iff.1
    (ht_deriv_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  obtain ⟨δ_coord, hδ_coord_pos, hδ_coord_lt, hδ_coord_le_i⟩ :=
    exists_pos_le_and_lt_of_fin_pos hδ_g_mem.1 hδ_γ_mem
  let δ₃ : ℝ := min δ_coord δ_lim
  have hδ₃_pos : 0 < δ₃ := lt_min hδ_coord_pos hδ_lim_pos
  have hδ₃_le_g : δ₃ ≤ δ_g := (min_le_left _ _).trans hδ_coord_lt.le
  have hδ₃_lt_c1 : δ₃ < δ_c1 := hδ₃_le_g.trans_lt hδ_g_mem.2
  have hδ₃_lt_δ₂ : δ₃ < δ₂ := hδ₃_lt_c1.trans hδ_c1_mem.2
  have hδ₃_lt_δ₀ : δ₃ < δ₀ := hδ₃_lt_δ₂.trans hδ₂_lt
  have hg_cont : ContinuousOn g (Set.Ioo 0 δ₃) := fun t ht ↦
    (hg_c1 t ⟨ht.1, ht.2.trans hδ₃_lt_c1⟩).continuousAt.continuousWithinAt
  have hg_reg : Set.IsConstOrStrictMonoOn g (Set.Ioo 0 δ₃) :=
    hg_reg_g.mono (Set.Ioo_subset_Ioo_right hδ₃_le_g)
  have hγ_reg : ∀ i : Fin n, Set.IsConstOrStrictMonoOn (fun r ↦ γ r i) (Set.Ioo 0 δ₃) := fun i ↦
    (hδ_γ_reg i).mono (Set.Ioo_subset_Ioo_right ((min_le_left _ _).trans (hδ_coord_le_i i)))
  have hγ_diff₃ : ∀ t ∈ Set.Ioo 0 δ₃, ∀ i : Fin n, DifferentiableAt ℝ (fun r ↦ γ r i) t :=
    fun t ht i ↦ hγ_diff t ⟨ht.1, ht.2.trans hδ₃_lt_δ₂⟩ i
  have hgt_bound : ∀ t ∈ Set.Ioo 0 δ₃,
      t < g t ∧ (g t)⁻¹ ≤ 3 * ∑ i : Fin n, |deriv (fun r ↦ γ r i) t| := fun t ht ↦ by
    have hineq := hcurve_ineq t ⟨ht.1, ht.2.trans hδ₃_lt_δ₂⟩
    have hlim_t : t * ‖deriv γ t‖ < 1 / 3 := hδ_lim_bound
      ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using
        ht.2.trans_le (min_le_right _ _), ht.1⟩
    have hnorm_nn : 0 ≤ ‖deriv γ t‖ := norm_nonneg _
    have hgt : t < g t := by by_contra! hle; nlinarith
    have hg_pos : 0 < g t := ht.1.trans hgt
    have hinv_le : (g t)⁻¹ ≤ 3 * ‖deriv γ t‖ := by
      rw [inv_eq_one_div, div_le_iff₀ hg_pos]; nlinarith
    have hderiv_pi : deriv γ t = fun i ↦ deriv (fun r ↦ γ r i) t :=
      (hasDerivAt_pi.2 fun i ↦ (hγ_diff₃ t ht i).hasDerivAt).deriv
    have hnorm_sum : ‖deriv γ t‖ ≤ ∑ i : Fin n, |deriv (fun r ↦ γ r i) t| := by
      rw [hderiv_pi]
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2 fun i ↦ ?_
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (deriv (fun r ↦ γ r j) t))
        (Finset.mem_univ i)
    exact ⟨hgt, hinv_le.trans (mul_le_mul_of_nonneg_left hnorm_sum (by norm_num))⟩
  let η : ℝ := δ₃ / 2
  have hη_pos : 0 < η := half_pos hδ₃_pos
  have hη_lt_δ₃ : η < δ₃ := half_lt_self hδ₃_pos
  have hη_lt_δ₀ : η < δ₀ := hη_lt_δ₃.trans hδ₃_lt_δ₀
  have hη_in : η ∈ Set.Ioo 0 δ₃ := ⟨hη_pos, hη_lt_δ₃⟩
  have hgη_pos : 0 < g η := hη_pos.trans (hgt_bound η hη_in).1
  have h_lower : (∀ t ∈ Set.Ioo 0 η, g η ≤ g t) →
      ∃ (η' : ℝ) (ψ : ℝ → ℝ), 0 < η' ∧ η' < δ₀ ∧ TauCeti.IsDesingularizingOn η' ψ ∧
        ∀ t ∈ Set.Ioo 0 η', ContinuousAt g t ∧ 1 ≤ deriv ψ t * g t := fun hlb ↦ by
    let c₀ : ℝ := (g η)⁻¹
    have hc₀ : 0 < c₀ := inv_pos.2 hgη_pos
    refine ⟨η, TauCeti.lojasiewiczProfile c₀ 0, hη_pos, hη_lt_δ₀,
      TauCeti.isDesingularizingOn_lojasiewiczProfile hη_pos hc₀ ⟨le_rfl, zero_lt_one⟩,
      fun t ht ↦ ⟨(hg_c1 t ⟨ht.1, ht.2.trans (hη_lt_δ₃.trans hδ₃_lt_c1)⟩).continuousAt, ?_⟩⟩
    rw [TauCeti.deriv_lojasiewiczProfile zero_lt_one ht.1]
    simp only [neg_zero, Real.rpow_zero, mul_one, c₀]
    calc (1 : ℝ) = (g η)⁻¹ * g η := (inv_mul_cancel₀ hgη_pos.ne').symm
      _ ≤ (g η)⁻¹ * g t := mul_le_mul_of_nonneg_left (hlb t ht) hc₀.le
  rcases Set.isConstOrStrictMonoOn_iff.mp hg_reg with ⟨c, hc⟩ | hg_mono | hg_anti
  · exact h_lower fun t ht ↦ by rw [hc t ⟨ht.1, ht.2.trans hη_lt_δ₃⟩, hc η hη_in]
  · have hg_pos : ∀ t ∈ Set.Ioo 0 δ₃, 0 < g t := fun t ht ↦ ht.1.trans (hgt_bound t ht).1
    have hinv_cont : ContinuousOn (fun x ↦ (g x)⁻¹) (Set.Ioo 0 δ₃) :=
      hg_cont.inv₀ fun x hx ↦ (hg_pos x hx).ne'
    have hinv_anti : AntitoneOn (fun x ↦ (g x)⁻¹) (Set.Ioo 0 δ₃) := fun x hx y hy hxy ↦
      inv_anti₀ (hg_pos x hx) (hg_mono.monotoneOn hx hy hxy)
    have hint_ab : ∀ {a b : ℝ}, 0 < a → a ≤ b → b < δ₃ →
        IntervalIntegrable (fun x ↦ (g x)⁻¹) volume a b ∧
        (∫ x in a..b, (g x)⁻¹) ≤ 6 * max M 0 * (n : ℝ) := by
      intro a b ha hab hb
      have hIcc_sub : Set.Icc a b ⊆ Set.Ioo 0 δ₃ := fun x hx ↦
        ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
      have huIcc_sub : Set.uIcc a b ⊆ Set.Ioo 0 δ₃ := by rwa [Set.uIcc_of_le hab]
      have hinv_int_ab : IntervalIntegrable (fun x ↦ (g x)⁻¹) volume a b :=
        (hinv_cont.mono huIcc_sub).intervalIntegrable
      have hcoord := fun i : Fin n ↦
        intervalIntegrable_and_integral_abs_deriv_of_isConstOrStrictMonoOn ha hab hb
          (fun t ht ↦ hγ_diff₃ t ht i) (hγ_reg i)
      have hsum_int : IntervalIntegrable (fun x ↦ ∑ i : Fin n, |deriv (fun r ↦ γ r i) x|)
          volume a b :=
        (IntervalIntegrable.sum Finset.univ fun i _ ↦ (hcoord i).1).congr
          fun x _ ↦ Finset.sum_apply x Finset.univ _
      have hle_int : (∫ x in a..b, (g x)⁻¹) ≤
          ∫ x in a..b, (3 * ∑ i : Fin n, |deriv (fun r ↦ γ r i) x|) :=
        intervalIntegral.integral_mono_on hab hinv_int_ab (hsum_int.const_mul 3) fun x hx ↦
          (hgt_bound x (hIcc_sub hx)).2
      have hsum_eq : (∫ x in a..b, (3 * ∑ i : Fin n, |deriv (fun r ↦ γ r i) x|)) =
          3 * ∑ i : Fin n, |γ b i - γ a i| := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun i _ ↦ (hcoord i).1]
        exact congrArg (3 * ·) (Finset.sum_congr rfl fun i _ ↦ (hcoord i).2)
      have hsum_le : ∑ i : Fin n, |γ b i - γ a i| ≤ 2 * max M 0 * (n : ℝ) := by
        calc ∑ i : Fin n, |γ b i - γ a i|
            ≤ ∑ _i : Fin n, (2 * max M 0) := Finset.sum_le_sum fun i _ ↦ by
              have hb_in : b ∈ Set.Ioo 0 δ₀ := ⟨ha.trans_le hab, hb.trans hδ₃_lt_δ₀⟩
              have ha_in : a ∈ Set.Ioo 0 δ₀ := ⟨ha, (hab.trans_lt hb).trans hδ₃_lt_δ₀⟩
              calc |γ b i - γ a i|
                  ≤ |γ b i| + |γ a i| := abs_sub _ _
                _ ≤ M + M := add_le_add (hγ_bdd b hb_in i) (hγ_bdd a ha_in i)
                _ ≤ max M 0 + max M 0 := add_le_add (le_max_left M 0) (le_max_left M 0)
                _ = 2 * max M 0 := by ring
          _ = 2 * max M 0 * (n : ℝ) := by simp [mul_comm]
      refine ⟨hinv_int_ab, hle_int.trans ?_⟩
      rw [hsum_eq]; nlinarith
    have hg_inv_int : IntegrableOn (fun x ↦ (g x)⁻¹) (Set.Ioc 0 η) volume := by
      let a_seq : ℕ → ℝ := fun k ↦ η / ((k : ℝ) + 2)
      have ha_pos : ∀ k : ℕ, 0 < a_seq k := fun k ↦ div_pos hη_pos (by positivity)
      have ha_lt : ∀ k : ℕ, a_seq k < η := fun k ↦ by
        dsimp [a_seq]; rw [div_lt_iff₀ (by positivity)]; nlinarith
      have ha_lim : Tendsto a_seq atTop (𝓝 0) := by
        simpa [a_seq, zero_div] using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
        (I := 6 * max M 0 * (n : ℝ)) (a := a_seq) (b := η)
        (fun k ↦ (hint_ab (ha_pos k) (ha_lt k).le hη_lt_δ₃).1.1) ha_lim
        (Eventually.of_forall fun k ↦ ?_)
      rw [← intervalIntegral.integral_of_le (ha_lt k).le]
      have hcongr_norm : Set.EqOn (fun x ↦ ‖(g x)⁻¹‖) (fun x ↦ (g x)⁻¹) (Set.uIcc (a_seq k) η) := by
        rw [Set.uIcc_of_le (ha_lt k).le]
        intro x hx; dsimp only
        rw [Real.norm_of_nonneg (inv_nonneg.2 (hg_pos x ⟨(ha_pos k).trans_le hx.1,
          hx.2.trans_lt hη_lt_δ₃⟩).le)]
      rw [intervalIntegral.integral_congr hcongr_norm]
      exact (hint_ab (ha_pos k) (ha_lt k).le hη_lt_δ₃).2
    let ψ : ℝ → ℝ := fun r ↦ if 0 < r then ∫ x in (0 : ℝ)..r, (g x)⁻¹ else 0
    have hψ_eq : ∀ r ∈ Set.Ico 0 η, ψ r = ∫ x in (0 : ℝ)..r, (g x)⁻¹ := fun r hr ↦ by
      dsimp [ψ]
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · simp
      · exact ite_eq_left_iff.2 (fun h ↦ False.elim (h hr_pos))
    have hψ_deriv : ∀ r ∈ Set.Ioo 0 η, HasDerivAt ψ (g r)⁻¹ r := fun r hr ↦ by
      have hr_in : r ∈ Set.Ioo 0 δ₃ := ⟨hr.1, hr.2.trans hη_lt_δ₃⟩
      have hF : HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..s, (g x)⁻¹) (g r)⁻¹ r := by
        refine intervalIntegral.integral_hasDerivAt_right ?_
          (hinv_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr_in)
          ((hinv_cont r hr_in).continuousAt (isOpen_Ioo.mem_nhds hr_in))
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le]
        exact hg_inv_int.mono_set (Set.Ioc_subset_Ioc_right hr.2.le)
      refine hF.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr.1] with s (hs : 0 < s)
      exact ite_eq_left_iff.2 (fun h ↦ False.elim (h hs))
    have hψ_cont : ContinuousOn ψ (Set.Ico 0 η) := by
      intro r hr
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · rw [ContinuousWithinAt, show ψ 0 = 0 by simp [ψ]]
        have hdom : Tendsto
            (fun s : ℝ ↦ ∫ x : ℝ, (Set.Ioc 0 s).indicator (fun y ↦ (g y)⁻¹) x
              ∂(volume.restrict (Set.Ioc 0 η)))
            (𝓝[Set.Ico 0 η] 0) (𝓝 (∫ _x : ℝ, (0 : ℝ) ∂(volume.restrict (Set.Ioc 0 η)))) := by
          refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖(g x)⁻¹‖)
            (Eventually.of_forall fun _ ↦
              hg_inv_int.aestronglyMeasurable.indicator measurableSet_Ioc)
            (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ norm_indicator_le_norm_self _ _)
            hg_inv_int.norm ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          refine tendsto_const_nhds.congr' ?_
          have hmem_nhds : Set.Ico 0 (min x η) ∈ 𝓝[Set.Ico 0 η] 0 := mem_nhdsWithin.2
            ⟨Set.Iio (min x η), isOpen_Iio, lt_min hx.1 hη_pos, fun y hy ↦ ⟨hy.2.1, hy.1⟩⟩
          filter_upwards [hmem_nhds] with s hs
          have hnot : x ∉ Set.Ioc 0 s := fun hxs ↦ hxs.2.not_gt (hs.2.trans_le (min_le_left x η))
          simp [hnot]
        rw [integral_zero] at hdom
        refine hdom.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ∈ Set.Ico 0 η)
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.2 (Set.Ioc_subset_Ioc_right hs.2.le),
          ← intervalIntegral.integral_of_le hs.1, ← hψ_eq s hs]
      · exact (hψ_deriv r ⟨hr_pos, hr.2⟩).continuousAt.continuousWithinAt
    have hψ_conc : ConcaveOn ℝ (Set.Ico 0 η) ψ := by
      refine AntitoneOn.concaveOn_of_deriv (convex_Ico 0 η) hψ_cont ?_ ?_
      · rw [interior_Ico]
        exact fun r hr ↦ (hψ_deriv r hr).differentiableAt.differentiableWithinAt
      · rw [interior_Ico]
        intro r hr s hs hrs
        rw [(hψ_deriv r hr).deriv, (hψ_deriv s hs).deriv]
        exact hinv_anti ⟨hr.1, hr.2.trans hη_lt_δ₃⟩ ⟨hs.1, hs.2.trans hη_lt_δ₃⟩ hrs
    refine ⟨η, ψ, hη_pos, hη_lt_δ₀,
      ⟨hη_pos, by simp [ψ], hψ_cont, hψ_conc, fun r hr ↦
        ⟨(hψ_deriv r hr).differentiableAt, (hψ_deriv r hr).deriv ▸
          inv_pos.2 (hg_pos r ⟨hr.1, hr.2.trans hη_lt_δ₃⟩)⟩⟩,
      fun t ht ↦ ⟨(hg_c1 t ⟨ht.1, ht.2.trans (hη_lt_δ₃.trans hδ₃_lt_c1)⟩).continuousAt, ?_⟩⟩
    rw [(hψ_deriv t ht).deriv, inv_mul_cancel₀ (hg_pos t ⟨ht.1, ht.2.trans hη_lt_δ₃⟩).ne']
  · exact h_lower fun t ht ↦ (hg_anti ⟨ht.1, ht.2.trans hη_lt_δ₃⟩ hη_in ht.2).le

end OMinimalCurveHelpers

/-! ### Nonsmooth O-Minimal Kurdyka–Łojasiewicz Theorem -/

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
  simp only [satisfiesSubdiffKLOn_iff, hsubdiff, hbot_iff, htop_iff, zero_add, sub_zero]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦
    forall_congr' fun hb ↦ forall_congr' fun ht ↦ ?_
  have htoReal : (φ x + ((-c_star : ℝ) : EReal)).toReal = (φ x).toReal - c_star := by
    conv_lhs => rw [← EReal.coe_toReal ht hb, ← EReal.coe_add, EReal.toReal_coe]
    ring
  rw [htoReal, show ((φ x).toReal - c_star ∈ Set.Ioo 0 η) ↔
    (φ x).toReal ∈ Set.Ioo c_star (c_star + η) from
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]

private lemma isDefinable_subdiff_level_fiber {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (x₀ : Fin n → ℝ) :
    D.IsDefinable
      {w : Fin (1 + (n + n)) → ℝ | 0 < w 0 ∧ dist (splitLeft (splitRight w)) x₀ ≤ 1 ∧
        φ (splitLeft (splitRight w)) = (w 0 : EReal) ∧
        coordDual (splitRight (splitRight w)) ∈
          frechetSubdiff φ (splitLeft (splitRight w))} := by
  have h1 := IsDefinable.const_lt_coord D (n := 1 + (n + n)) 0 0
  have hU_f := IsDefinable.univ D (1 + (n + n))
  have h2 : D.IsDefinable {w : Fin (1 + (n + n)) → ℝ | dist (splitLeft (splitRight w)) x₀ ≤ 1} :=
    (IsDefinable.iInter_fin fun i : Fin n ↦
      IsDefinable.le_fun ((IsDefinableFun.proj hU_f (Fin.natAdd 1 (Fin.castAdd n i))).sub
        (IsDefinableFun.const hU_f (x₀ i))).abs (IsDefinableFun.const hU_f 1)).of_eq
      (Set.ext fun w ↦ by
        simp only [mem_iInter, mem_ofPred_eq, mem_univ, true_and,
          dist_pi_le_iff zero_le_one, Real.dist_eq]; rfl)
  let σφ : Fin (n + 1) → Fin (1 + (n + n)) :=
    Fin.lastCases 0 (fun i ↦ Fin.natAdd 1 (Fin.castAdd n i))
  have h3 : D.IsDefinable
      {w : Fin (1 + (n + n)) → ℝ | φ (splitLeft (splitRight w)) = (w 0 : EReal)} :=
    (hφ.2.preimage_coord σφ).of_eq (Set.ext fun w ↦ by
      have hinit : Fin.init (w ∘ σφ) = splitLeft (splitRight w) := funext fun i ↦ by
        simp only [Fin.init, Function.comp_apply, σφ, Fin.lastCases_castSucc]; rfl
      change (φ (Fin.init (w ∘ σφ)) = ((w ∘ σφ) (Fin.last n) : EReal)) ↔ _
      rw [hinit]; simp [σφ])
  have h4 := (isDefinable_frechetSubdiff_graph hφ).preimage_splitRight (p := 1)
  exact ((h1.inter h2).inter (h3.inter h4)).of_eq (by ext w; simp [mem_inter_iff]; tauto)

private lemma exists_desingularizing_subdiffKL_of_zero {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (x₀ : Fin n → ℝ) :
    ∃ U ∈ 𝓝 x₀, ∃ (η : ℝ) (ψ : ℝ → ℝ),
      SatisfiesSubdiffKLOn φ U 0 η ψ := by
  let A : Set (Fin (1 + (n + n)) → ℝ) :=
    {w | 0 < w 0 ∧ dist (splitLeft (splitRight w)) x₀ ≤ 1 ∧
      φ (splitLeft (splitRight w)) = (w 0 : EReal) ∧
      coordDual (splitRight (splitRight w)) ∈ frechetSubdiff φ (splitLeft (splitRight w))}
  have hA_def : D.IsDefinable A := isDefinable_subdiff_level_fiber hφ x₀
  have hmemA_of : ∀ (u₀ : Fin n → ℝ) (η₀ : (Fin n → ℝ) →L[ℝ] ℝ),
      dist u₀ x₀ ≤ 1 → 0 < (φ u₀).toReal → η₀ ∈ frechetSubdiff φ u₀ →
      Fin.append ![(φ u₀).toReal] (Fin.append u₀ (fun i ↦ η₀ (Pi.single i 1))) ∈ A :=
    fun u₀ η₀ hdist hpos hmem ↦
      ⟨hpos, by simpa only [splitRight_append, splitLeft_append] using hdist,
        by rw [show Fin.append ![(φ u₀).toReal]
              (Fin.append u₀ (fun i ↦ η₀ (Pi.single i 1))) 0 = (φ u₀).toReal from rfl]
           simpa only [splitRight_append, splitLeft_append] using
             (EReal.coe_toReal hmem.2.1 hmem.1).symm,
        by simpa only [splitRight_append, splitLeft_append, coordDual_of_clm] using hmem⟩
  let Tset : Set (Fin 1 → ℝ) := {u | ∃ z : Fin (n + n) → ℝ, Fin.append u z ∈ A}
  rcases exists_Ioo_disjoint_or_subset_of_fupi
      hA_def.exists_append.isFiniteUnionOfPointsAndIntervals_fin_one with ⟨δ₀, hδ₀, hdisj | hsub⟩
  · refine ⟨Metric.ball x₀ (1 / 2), Metric.ball_mem_nhds x₀ (by positivity),
      δ₀ / 2, TauCeti.lojasiewiczProfile 1 0,
      TauCeti.isDesingularizingOn_lojasiewiczProfile (half_pos hδ₀) one_pos ⟨le_rfl, zero_lt_one⟩,
      fun x hx _ _ hval ξ hξ ↦ ?_⟩
    rw [zero_add] at hval
    rcases hξ with ⟨_, _, u, η, hmem, hu, hφu, _⟩
    obtain ⟨k, hk_dist, hk_val⟩ :=
      (((hu.eventually (Metric.isOpen_ball.mem_nhds hx)).mono fun k hk ↦
        show dist (u k) x₀ ≤ 1 from le_trans (le_of_lt (Metric.mem_ball.1 hk)) (by norm_num)).and
        (hφu.eventually (isOpen_Ioo.mem_nhds ⟨hval.1, hval.2.trans (half_lt_self hδ₀)⟩))).exists
    have hk_T : (φ (u k)).toReal ∈ Set.Ioo 0 δ₀ ∩ {t : ℝ | ![t] ∈ Tset} :=
      ⟨hk_val, Fin.append (u k) (fun i ↦ η k (Pi.single i 1)),
        hmemA_of (u k) (η k) hk_dist hk_val.1 (hmem k)⟩
    rw [hdisj] at hk_T; exact False.elim hk_T
  · have hsub' : ∀ t ∈ Set.Ioo 0 δ₀, ∃ z : Fin (n + n) → ℝ, Fin.append ![t] z ∈ A :=
      fun _ ht ↦ hsub ht
    let g : ℝ → ℝ := fun t ↦ sInf {r : ℝ | ∃ z : Fin (n + n) → ℝ,
      Fin.append ![t] z ∈ A ∧ r = ∑ i : Fin n, |splitRight z i|}
    have hgt_ne : ∀ t ∈ Set.Ioo 0 δ₀, ({r : ℝ | ∃ z : Fin (n + n) → ℝ,
        Fin.append ![t] z ∈ A ∧ r = ∑ i : Fin n, |splitRight z i|}).Nonempty := fun t ht ↦ by
      obtain ⟨z, hz⟩ := hsub' t ht; exact ⟨_, z, hz, rfl⟩
    have hg_nonneg : ∀ t ∈ Set.Ioo 0 δ₀, 0 ≤ g t := fun t ht ↦ le_csInf (hgt_ne t ht)
      (by rintro _ ⟨z, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hg_le : ∀ (t : ℝ) (z : Fin (n + n) → ℝ),
        Fin.append ![t] z ∈ A → g t ≤ ∑ i : Fin n, |splitRight z i| := fun t z hz ↦
      csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
        ⟨z, hz, rfl⟩
    have hg_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ g (u 0)) :=
      isDefinableFun_fiber_sInf hA_def hsub'
    obtain ⟨s, hs_map, hs_sel⟩ := exists_skolem_curve_of_fiber_sInf hA_def hg_def fun t ht ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt (hgt_ne t ht) (lt_add_of_pos_right (g t) ht.1)
      exact ⟨z, hz, by linarith [hg_nonneg t ht]⟩
    let γ : ℝ → Fin n → ℝ := fun t ↦ splitLeft (s ![t])
    let v : ℝ → Fin n → ℝ := fun t ↦ splitRight (s ![t])
    have hγ_def : ∀ i : Fin n,
        D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ γ (u 0) i) := fun i ↦
      ((hs_map.2 (Fin.castAdd n i)).mono
        ((IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀))
        (subset_univ _)).congr fun u _ ↦ by
          have hu : ![u 0] = u := by ext j; fin_cases j; rfl
          dsimp only [γ]; rw [hu]; rfl
    let M : ℝ := (∑ i : Fin n, |x₀ i|) + 1
    have hγ_bdd : ∀ t ∈ Set.Ioo 0 δ₀, ∀ i : Fin n, |γ t i| ≤ M := fun t ht i ↦ by
      have hi : |γ t i - x₀ i| ≤ 1 := by
        simpa only [Real.dist_eq] using (dist_pi_le_iff zero_le_one).1
          (show dist (γ t) x₀ ≤ 1 by simpa only [γ, splitRight_append] using (hs_sel t ht).1.2.1) i
      have hxi : |x₀ i| ≤ M - 1 := by
        simpa [M] using Finset.single_le_sum (fun j _ ↦ abs_nonneg (x₀ j)) (Finset.mem_univ i)
      linarith [abs_sub_abs_le_abs_sub (γ t i) (x₀ i)]
    choose δc hδc_mem hδc_diff hδc_lim using fun i : Fin n ↦
      tendsto_mul_deriv_nhdsGT_zero_of_bounded hδ₀ (hγ_def i) ⟨M, fun t ht ↦ hγ_bdd t ht i⟩
    obtain ⟨δ₂, hδ₂_pos, hδ₂_lt, hδ₂_le⟩ := exists_pos_le_and_lt_of_fin_pos hδ₀ hδc_mem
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
        have hev2 : ∀ᶠ r in 𝓝[<] t, 1 ≤ ξ (slope γ t r) + ε' * ‖slope γ t r‖ := by
          filter_upwards [nhdsWithin_le_nhds (hγ_deriv.continuousAt.eventually
              (by simpa only [hφγ t ht₀, EReal.toReal_coe] using hξ_mem.2.2 ε' hε')),
            nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht₀), self_mem_nhdsWithin] with r hr1 hr2 hrt
          rw [hφγ r hr2, EReal.coe_le_coe_iff] at hr1
          have htr : 0 < t - r := sub_pos.2 hrt
          have hsub_ineq : t - r ≤ ξ (γ t - γ r) + ε' * ‖γ t - γ r‖ := by
            have hneg : ξ (γ r - γ t) = -ξ (γ t - γ r) := by rw [← map_neg, neg_sub]
            rw [hneg, norm_sub_rev] at hr1; linarith
          have hdiv := div_le_div_of_nonneg_right hsub_ineq htr.le
          have hsl : slope γ t r = (t - r)⁻¹ • (γ t - γ r) := by
            rw [slope_def_module, ← neg_sub t r, inv_neg, neg_smul, ← smul_neg, neg_sub]
          rw [div_self htr.ne', add_div,
            show ξ (γ t - γ r) / (t - r) = ξ (slope γ t r) by
              rw [hsl, map_smul, smul_eq_mul, div_eq_inv_mul],
            show ε' * ‖γ t - γ r‖ / (t - r) = ε' * ‖slope γ t r‖ by
              rw [hsl, norm_smul, Real.norm_of_nonneg (inv_pos.2 htr).le]; ring] at hdiv
          exact hdiv
        have hslope_lim : Tendsto (slope γ t) (𝓝[<] t) (𝓝 (deriv γ t)) :=
          (hasDerivAt_iff_tendsto_slope.1 (hγ_deriv.deriv ▸ hγ_deriv)).mono_left
            (nhdsWithin_mono t fun r (hr : r < t) ↦ ne_of_lt hr)
        have hlim_le := ge_of_tendsto (((ξ.continuous.tendsto _).comp hslope_lim).add
          (tendsto_const_nhds.mul ((continuous_norm.tendsto _).comp hslope_lim))) hev2
        have hε'_bound : ε' * ‖deriv γ t‖ ≤ ε := by
          dsimp [ε']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg (deriv γ t)]
        linarith
      exact h1_le.trans ((Real.le_norm_self _).trans (((coordDual (v t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by rw [norm_coordDual]; exact (hs_sel t ht₀).2)
          (norm_nonneg _))))
    have ht_deriv_lim : Tendsto (fun t ↦ t * ‖deriv γ t‖) (𝓝[>] 0) (𝓝 0) := by
      have hnorm := (continuous_norm.tendsto (0 : Fin n → ℝ)).comp
        (tendsto_pi_nhds.2 fun i ↦ by simpa using hδc_lim i)
      rw [norm_zero] at hnorm
      refine hnorm.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ₂_pos) fun t ht ↦ ?_)
      change ‖t • (fun i ↦ deriv (fun r ↦ γ r i) t)‖ = t * ‖deriv γ t‖
      rw [(hasDerivAt_pi.2 fun i ↦
        (hδc_diff i t ⟨ht.1, ht.2.trans_le (hδ₂_le i)⟩).hasDerivAt).deriv,
        norm_smul, Real.norm_of_nonneg ht.1.le]
    obtain ⟨η, ψ, hη_pos, hη_lt, hdes, hg_kl⟩ :=
      exists_isDesingularizingOn_of_curve_ineq hδ₂_pos hδ₂_lt hg_def hγ_def
        (fun t ht i ↦ hδc_diff i t ⟨ht.1, ht.2.trans_le (hδ₂_le i)⟩) hγ_bdd hcurve_ineq ht_deriv_lim
    refine ⟨Metric.ball x₀ (1 / 2), Metric.ball_mem_nhds x₀ (by positivity), η, ψ, hdes,
      fun x hx _ _ hval ξ hξ ↦ ?_⟩
    rw [zero_add] at hval
    rcases hξ with ⟨_, _, u, η_seq, hmem, hu, hφu, hη_lim⟩
    have hseq_le : ∀ᶠ k in atTop, g (φ (u k)).toReal ≤ ‖η_seq k‖ := by
      filter_upwards [(hu.eventually (Metric.isOpen_ball.mem_nhds hx)).mono fun k hk ↦
          show dist (u k) x₀ ≤ 1 from le_trans (le_of_lt (Metric.mem_ball.1 hk)) (by norm_num),
        hφu.eventually (isOpen_Ioo.mem_nhds hval)] with k hk_dist hk_val
      have hnorm_eq : ∑ i : Fin n,
          |splitRight (Fin.append (u k) (fun i ↦ η_seq k (Pi.single i 1))) i| = ‖η_seq k‖ := by
        rw [splitRight_append, ← norm_coordDual, coordDual_of_clm]
      exact hnorm_eq ▸ hg_le _ (Fin.append (u k) (fun i ↦ η_seq k (Pi.single i 1)))
        (hmemA_of (u k) (η_seq k) hk_dist hk_val.1 (hmem k))
    have hξ_lb : g (φ x).toReal ≤ ‖ξ‖ := le_of_tendsto_of_tendsto
      ((hg_kl (φ x).toReal hval).1.tendsto.comp hφu)
      ((continuous_norm.tendsto ξ).comp hη_lim) hseq_le
    rw [sub_zero]
    exact (hg_kl (φ x).toReal hval).2.trans
      (mul_le_mul_of_nonneg_left hξ_lb (hdes.deriv_pos hval).le)

/-- **Bolte–Daniilidis–Lewis Nonsmooth O-Minimal Kurdyka–Łojasiewicz Theorem**: every
`D`-definable extended-real functional `φ : (Fin n → ℝ) → EReal` (in an arbitrary geometric
o-minimal structure `D` on `ℝ`) admits a local concave desingularizing function `ψ` satisfying
the subdifferential KL inequality near every point `x₀` at level `(φ x₀).toReal`. -/
theorem exists_desingularizing_subdiffKL_of_isDefinableEReal {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (x₀ : Fin n → ℝ) :
    ∃ U ∈ 𝓝 x₀, ∃ (η : ℝ) (ψ : ℝ → ℝ),
      SatisfiesSubdiffKLOn φ U (φ x₀).toReal η ψ := by
  have hshift := isDefinableEReal_add hφ (isDefinableEReal_const D (-(φ x₀).toReal))
  obtain ⟨U, hU, η, ψ, hkl⟩ := exists_desingularizing_subdiffKL_of_zero hshift x₀
  exact ⟨U, hU, η, ψ, shift_satisfiesSubdiffKLOn_iff.1 hkl⟩

/-- Every `D`-definable extended-real functional `φ : (Fin n → ℝ) → EReal` satisfies
`HasLocalSubdiffKLAt φ x₀` at every finite point `x₀` (`φ x₀ ≠ ⊤`). -/
theorem hasLocalSubdiffKLAt_of_isDefinableEReal {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) {x₀ : Fin n → ℝ} (htop : φ x₀ ≠ ⊤) :
    HasLocalSubdiffKLAt φ x₀ := by
  obtain ⟨U, hU, η, ψ, hkl⟩ := exists_desingularizing_subdiffKL_of_isDefinableEReal hφ x₀
  exact ⟨hφ.1 x₀, htop, U, hU, η, ψ, hkl⟩

/-- **Bolte–Daniilidis–Lewis Nonsmooth O-Minimal KL Theorem**: every `D`-definable extended-real
functional `φ : (Fin n → ℝ) → EReal` is a subdifferential KL function. -/
theorem isSubdiffKLFun_of_isDefinableEReal {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) : IsSubdiffKLFun φ :=
  fun _ ⟨_, hξ⟩ ↦ hasLocalSubdiffKLAt_of_isDefinableEReal hφ hξ.2.1

/-- Coordinate-free finite-dimensional nonsmooth o-minimal KL theorem: if `φ : E → EReal` on a
real normed space `E` pulls back to a `D`-definable functional along a continuous linear
equivalence `e : (Fin n → ℝ) ≃L[ℝ] E`, then `IsSubdiffKLFun φ`. -/
theorem isSubdiffKLFun_of_isDefinableEReal_comp {D : Real.OMinimalStructure} {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} (e : (Fin n → ℝ) ≃L[ℝ] E) (hφ : IsDefinableEReal D (φ ∘ e)) :
    IsSubdiffKLFun φ :=
  (isSubdiffKLFun_comp_continuousLinearEquiv e).1 (isSubdiffKLFun_of_isDefinableEReal hφ)

/-- Specialization to $\mathbb{R}_{\mathrm{an}, \exp}$: every extended-real functional definable
in `Real.anExpOMinimalStructure` is a subdifferential KL function. -/
theorem isSubdiffKLFun_of_isAnExpDefinableEReal {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal Real.anExpOMinimalStructure φ) :
    IsSubdiffKLFun φ := isSubdiffKLFun_of_isDefinableEReal hφ

/-- Coordinate-free finite-dimensional specialization to $\mathbb{R}_{\mathrm{an}, \exp}$:
if `φ : E → EReal` pulls back to an `Real.anExpOMinimalStructure`-definable functional along
`e : (Fin n → ℝ) ≃L[ℝ] E`, then `IsSubdiffKLFun φ`. -/
theorem isSubdiffKLFun_of_isAnExpDefinableEReal_comp {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} (e : (Fin n → ℝ) ≃L[ℝ] E)
    (hφ : IsDefinableEReal Real.anExpOMinimalStructure (φ ∘ e)) :
    IsSubdiffKLFun φ :=
  isSubdiffKLFun_of_isDefinableEReal_comp e hφ

end MainTheorem

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive witness under standard Lean axioms: for every geometric o-minimal
structure `D` on `ℝ`, the quadratic polynomial `x ↦ (x 0) ^ 2` on `Fin 1 → ℝ` is `D`-definable
and hence `IsSubdiffKLFun`. -/
theorem exists_nontrivial_isDefinableEReal (D : Real.OMinimalStructure) :
    ∃ φ : (Fin 1 → ℝ) → EReal, IsDefinableEReal D φ ∧ IsSubdiffKLFun φ := by
  have h := isDefinableEReal_mvPolynomial D (MvPolynomial.X (0 : Fin 1) ^ 2)
  exact ⟨_, h, isSubdiffKLFun_of_isDefinableEReal h⟩

/-- `[Nontrivial]` non-semialgebraic positive witness in $\mathbb{R}_{\mathrm{an}, \exp}$: the
exponential functional `x ↦ (Real.exp (x 0) : EReal)` on `Fin 1 → ℝ` is definable in
`Real.anExpOMinimalStructure`, fails `IsSemialgebraicEReal` (since `Real.exp` is not
polynomially bounded), and satisfies `IsSubdiffKLFun`. -/
theorem exists_nontrivial_isDefinableEReal_anExp :
    ∃ φ : (Fin 1 → ℝ) → EReal,
      IsDefinableEReal Real.anExpOMinimalStructure φ ∧
        ¬ IsSemialgebraicEReal φ ∧ IsSubdiffKLFun φ := by
  let φ : (Fin 1 → ℝ) → EReal := fun x ↦ (Real.exp (x 0) : EReal)
  have hdef : IsDefinableEReal Real.anExpOMinimalStructure φ :=
    isDefinableEReal_coe
      (Real.isExpansion_exp_anExpOMinimalStructure Real.expUnaryFun_mem_expFunctionFamily)
  have hnot_sa : ¬ IsSemialgebraicEReal φ := fun hsa ↦ by
    have hexp_def : Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) := by
      refine IsDefinable.of_eq
        (Real.mem_semialgebraicOMinimalStructure_definableSets_iff.2 hsa.2) (Set.ext fun z ↦ ?_)
      simp only [mem_ofPred_eq, mem_univ, true_and, φ, EReal.coe_eq_coe_iff, eq_comm]
    exact Real.OMinimalStructure.not_isPolynomiallyBounded_of_eventuallyDefinable_exp
      ⟨0, hexp_def.mono (IsDefinable.const_lt_coord Real.semialgebraicOMinimalStructure 0 0)
        (subset_univ _)⟩ Real.isPolynomiallyBounded_semialgebraicOMinimalStructure
  exact ⟨φ, hdef, hnot_sa, isSubdiffKLFun_of_isAnExpDefinableEReal hdef⟩

/-- `[Nontrivial]` negative witness: the characteristic indicator of `ℤ` in `Fin 1 → ℝ` is not
`IsDefinableEReal` in any geometric o-minimal structure `D` on `ℝ` (since `ℤ` is not o-minimal). -/
theorem exists_nontrivial_not_isDefinableEReal :
    ∃ φ : (Fin 1 → ℝ) → EReal,
      (∀ x, φ x ≠ ⊥) ∧ ∀ D : Real.OMinimalStructure, ¬ IsDefinableEReal D φ := by
  let Z : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.range (Int.cast : ℤ → ℝ)}
  refine ⟨charIndicator Z, fun x ↦ charIndicator_ne_bot Z x, fun D h ↦ ?_⟩
  refine Real.OMinimalStructure.not_isDefinable_intCast D
    (h.2.exists_snoc.of_eq (Set.ext fun x ↦ ?_))
  simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
  change (∃ t : ℝ, charIndicator Z x = (t : EReal)) ↔ x ∈ Z
  by_cases hx : x ∈ Z
  · rw [charIndicator_of_mem hx]; exact ⟨fun _ ↦ hx, fun _ ↦ ⟨0, EReal.coe_zero.symm⟩⟩
  · rw [charIndicator_of_notMem hx]
    exact ⟨fun ⟨t, ht⟩ ↦ absurd ht.symm (EReal.coe_ne_top t), fun h ↦ absurd h hx⟩

end Witnesses

end VariationalAnalysis
