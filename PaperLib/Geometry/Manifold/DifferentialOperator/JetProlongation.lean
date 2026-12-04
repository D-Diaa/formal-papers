/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.DifferentialOperator.MultiIndex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Linear Differential Operators, Prolongations, and Principal Symbols

This module develops coordinate-chart linear homogeneous differential operators of arbitrary order
`k`, their iterated prolongations `D_h : J^h → J^{h - k}`, their principal symbols
`σ_h(D) : S^h → S^{h - k}`, top-order symbol compatibility, and inductive symbol-injectivity
propagation, all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Charted differential operators (`DifferentialOperator.ChartDiffOp`)**: operator-valued
   coefficients `coeff ℓ α z : F →L[𝕜] G` for `|α| = ℓ ≤ k`, action `apply`, and `k`-jet bundle
   map `jetMap`.
2. **Principal symbols (`DifferentialOperator.ChartDiffOp.principalSymbol`)**: top-order symbol
   `σ_h(D)` for `h ≥ k` and the inductive injectivity propagation theorem
   `DifferentialOperator.ChartDiffOp.principalSymbol_injective_succ`.
3. **Iterated prolongations (`diffStep`, `prolongOp`, `prolongation`)**: single-step coordinate
   differentiation `diffStep`, inductive prolonged operators `prolongOp`, `(h - k)`-th prolongation
   `prolongation`, truncation compatibility `prolongation_trunc`, top-order symbol compatibility
   `prolongation_comp_ofSymbol`, and section jet compatibility
   `prolongation_apply_chartJetOfSection`.

## Main definitions

* `DifferentialOperator.ChartDiffOp`: coordinate-chart linear homogeneous differential operator of
  order `k` in `n` variables.
* `DifferentialOperator.ChartDiffOp.apply`, `DifferentialOperator.ChartDiffOp.jetMap`: action of a
  differential operator on sections and its associated `k`-jet bundle linear map.
* `DifferentialOperator.ChartDiffOp.principalSymbol`: `h`-th principal symbol `σ_h(D)` (`h ≥ k`).
* `DifferentialOperator.ChartDiffOp.diffStep`, `DifferentialOperator.ChartDiffOp.prolongOp`,
  `DifferentialOperator.ChartDiffOp.prolongation`: single-step coordinate differentiation,
  `m`-th prolonged operator, and `(h - k)`-th jet prolongation map `D_h : J^h → J^{h - k}`.

## Main results

* `DifferentialOperator.ChartDiffOp.principalSymbol_injective_succ`: injectivity of `σ_h(D)`
  propagates inductively to `σ_{h + 1}(D)`.
* `DifferentialOperator.ChartDiffOp.partialDeriv_apply_eq_diffStep`: differentiating `D.apply b s`
  along `b i` agrees with `(D.diffStep b i).apply b s`.
* `DifferentialOperator.ChartDiffOp.prolongation_trunc`: prolongation commutes with jet
  truncation.
* `DifferentialOperator.ChartDiffOp.prolongation_comp_ofSymbol`: top-order symbol compatibility
  `D_{m + k + 1} ∘ ofSymbol = ofSymbol ∘ σ_{m + k + 1}(D)`.
* `DifferentialOperator.ChartDiffOp.contDiffAt_prolongOp_coeff`,
  `DifferentialOperator.ChartDiffOp.prolongOp_apply_section`,
  `DifferentialOperator.ChartDiffOp.prolongation_apply_chartJetOfSection`: analytic regularity
  of prolonged coefficients and compatibility of prolongations with section jets.

## References

* H. Goldschmidt, *Integrability criteria for systems of nonlinear partial differential equations*,
  J. Differential Geometry **1** (1967), `doi:10.4310/jdg/1214428094`.
* I. Kolář, P. W. Michor, and J. Slovák, *Natural Operations in Differential Geometry*,
  Springer, 1993, `doi:10.1007/978-3-662-02950-3`.
* D. J. Saunders, *The Geometry of Jet Bundles*, Cambridge University Press, 1989,
  `doi:10.1017/cbo9780511526411`.
* D. C. Spencer, *Overdetermined systems of linear partial differential equations*,
  Bull. Amer. Math. Soc. (1969), `doi:10.1090/s0002-9904-1969-12129-4`.
-/

public section

noncomputable section

open Filter Module Topology
open scoped ContDiff BigOperators

namespace DifferentialOperator

/-- A linear homogeneous differential operator of order `k` on an `n`-dimensional coordinate chart,
represented by its operator-valued coefficients `coeff ℓ α z : F →L[𝕜] G` for `|α| = ℓ ≤ k`. -/
structure ChartDiffOp (𝕜 E F G : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (n k : ℕ) where
  /-- Operator coefficient for each degree `ℓ ≤ k` and weight-`ℓ` multi-index `α`. -/
  coeff : (ℓ : Fin (k + 1)) → SymMultiIndex n ℓ → E → (F →L[𝕜] G)

section ChartDiffOp

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

namespace ChartDiffOp

/-- Apply the differential operator `D` to a section `s : E → F` at `z : E`. -/
@[expose] def apply {n k : ℕ} (D : ChartDiffOp 𝕜 E F G n k) (b : Basis (Fin n) 𝕜 E)
    (s : E → F) (z : E) : G :=
  ∑ ℓ : Fin (k + 1), ∑ α : SymMultiIndex n ℓ, D.coeff ℓ α z (iteratedPartialDeriv b α s z)

/-- Defining formula for `ChartDiffOp.apply`. -/
theorem apply_def {n k : ℕ} (D : ChartDiffOp 𝕜 E F G n k) (b : Basis (Fin n) 𝕜 E)
    (s : E → F) (z : E) :
    D.apply b s z =
      ∑ ℓ : Fin (k + 1), ∑ α : SymMultiIndex n ℓ, D.coeff ℓ α z (iteratedPartialDeriv b α s z) :=
  rfl

/-- The `𝕜`-linear bundle map `J^k → G` associated to `D` at `z : E`. -/
@[expose] def jetMap {n k : ℕ} (D : ChartDiffOp 𝕜 E F G n k) (z : E) :
    ChartJet n F k →ₗ[𝕜] G where
  toFun J := ∑ ℓ : Fin (k + 1), ∑ α : SymMultiIndex n ℓ, D.coeff ℓ α z (J ℓ α)
  map_add' J₁ J₂ := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c J := by
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- Evaluation formula for `ChartDiffOp.jetMap`. -/
theorem jetMap_apply {n k : ℕ} (D : ChartDiffOp 𝕜 E F G n k) (z : E) (J : ChartJet n F k) :
    D.jetMap z J = ∑ ℓ : Fin (k + 1), ∑ α : SymMultiIndex n ℓ, D.coeff ℓ α z (J ℓ α) :=
  rfl

/-- Applying `D` to a section `s` at `z` equals evaluating `D.jetMap z` on the `k`-jet of `s`. -/
theorem apply_eq_jetMap {n k : ℕ} (D : ChartDiffOp 𝕜 E F G n k) (b : Basis (Fin n) 𝕜 E)
    (s : E → F) (z : E) :
    D.apply b s z = D.jetMap z (chartJetOfSection b s z k) :=
  rfl

/-- The `h`-th principal symbol `σ_h(D) : S^h → S^{h - k}` (`h ≥ k`) at `z : E`. -/
@[expose] def principalSymbol {n k : ℕ} (D : ChartDiffOp 𝕜 E F G n k) (h : ℕ) (hk : k ≤ h)
    (z : E) : (SymMultiIndex n h → F) →ₗ[𝕜] (SymMultiIndex n (h - k) → G) where
  toFun ξ β :=
    ∑ α : SymMultiIndex n k,
      D.coeff ⟨k, Nat.lt_succ_self k⟩ α z (ξ ((β.add α).cast (by omega)))
  map_add' ξ₁ ξ₂ := by
    ext β
    simp [Finset.sum_add_distrib]
  map_smul' c ξ := by
    ext β
    simp [Finset.smul_sum]

/-- Evaluation formula for `ChartDiffOp.principalSymbol`. -/
@[simp]
theorem principalSymbol_apply {n k : ℕ} (D : ChartDiffOp 𝕜 E F G n k) (h : ℕ) (hk : k ≤ h)
    (z : E) (ξ : SymMultiIndex n h → F) (β : SymMultiIndex n (h - k)) :
    D.principalSymbol h hk z ξ β =
      ∑ α : SymMultiIndex n k,
        D.coeff ⟨k, Nat.lt_succ_self k⟩ α z (ξ ((β.add α).cast (by omega))) :=
  rfl

/-- **Inductive symbol-injectivity propagation**: if `σ_h(D)` is injective at `z` for some
`h ≥ k`, then `σ_{h + 1}(D)` is also injective at `z`. -/
theorem principalSymbol_injective_succ {n k : ℕ} (D : ChartDiffOp 𝕜 E F G n k)
    {h : ℕ} (hk : k ≤ h) {z : E}
    (hinj : Function.Injective (D.principalSymbol h hk z)) :
    Function.Injective (D.principalSymbol (h + 1) (Nat.le_succ_of_le hk) z) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hinj ⊢
  intro ξ hξ
  rw [LinearMap.mem_ker] at hξ
  ext γ
  obtain ⟨i, α₀, rfl⟩ := γ.exists_ad
  let η : SymMultiIndex n h → F := fun α ↦ ξ (α.ad i)
  have hη : η ∈ LinearMap.ker (D.principalSymbol h hk z) := by
    rw [LinearMap.mem_ker]
    ext β
    have hstep := congrFun hξ ((β.ad i).cast (by omega))
    simp only [principalSymbol_apply, Pi.zero_apply] at hstep ⊢
    rw [← hstep]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    dsimp only [η]
    refine congrArg (D.coeff ⟨k, Nat.lt_succ_self k⟩ α z) (congrArg ξ ?_)
    ext j
    simp [add_right_comm]
  exact congrFun (hinj η hη) α₀

/-- Differentiate a `ChartDiffOp` of order `r` once along `b i` to obtain a `ChartDiffOp` of
order `r + 1` acting on `∂_i (D s)`. -/
@[expose] def diffStep {n r : ℕ} (b : Basis (Fin n) 𝕜 E) (i : Fin n)
    (D : ChartDiffOp 𝕜 E F G n r) : ChartDiffOp 𝕜 E F G n (r + 1) where
  coeff ℓ α z :=
    let term1 : F →L[𝕜] G :=
      if hℓ : (ℓ : ℕ) ≤ r then
        partialDeriv b i (fun y ↦ D.coeff ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ (α.cast rfl) y) z
      else
        0
    let term2 : F →L[𝕜] G :=
      ∑ ℓ' : Fin (r + 1), ∑ α' : SymMultiIndex n ℓ',
        if (⟨⟨(ℓ' : ℕ) + 1, by omega⟩, α'.ad i⟩ : JetMultiIndex n (r + 1)) = ⟨ℓ, α⟩ then
          D.coeff ℓ' α' z
        else
          0
    term1 + term2

/-- Coefficient formula for the differentiated operator `D.diffStep b i`. -/
theorem diffStep_coeff {n r : ℕ} (b : Basis (Fin n) 𝕜 E) (i : Fin n)
    (D : ChartDiffOp 𝕜 E F G n r) (ℓ : Fin (r + 2)) (α : SymMultiIndex n ℓ) (z : E) :
    (D.diffStep b i).coeff ℓ α z =
      (if hℓ : (ℓ : ℕ) ≤ r then
        partialDeriv b i (fun y ↦ D.coeff ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ (α.cast rfl) y) z
      else
        0) +
      ∑ ℓ' : Fin (r + 1), ∑ α' : SymMultiIndex n ℓ',
        if (⟨⟨(ℓ' : ℕ) + 1, by omega⟩, α'.ad i⟩ : JetMultiIndex n (r + 1)) = ⟨ℓ, α⟩ then
          D.coeff ℓ' α' z
        else
          0 :=
  rfl

/-- Differentiating `D.apply b s` along `b i` equals `(D.diffStep b i).apply b s` for `C^{r+1}`
coefficients and `C^{r+1}` section `s`. -/
theorem partialDeriv_apply_eq_diffStep {n r : ℕ} (b : Basis (Fin n) 𝕜 E) (i : Fin n)
    (D : ChartDiffOp 𝕜 E F G n r) {s : E → F} {z : E}
    (hcoeff : ∀ (ℓ : Fin (r + 1)) (α : SymMultiIndex n ℓ),
      DifferentiableAt 𝕜 (D.coeff ℓ α) z)
    (hs : ContDiffAt 𝕜 (r + 2) s z) :
    partialDeriv b i (D.apply b s) z = (D.diffStep b i).apply b s z := by
  -- Step 1: Differentiate the double sum termwise via the product rule for `CLM.apply`.
  have happ : D.apply b s =
      ∑ ℓ : Fin (r + 1), ∑ α : SymMultiIndex n ℓ,
        fun y ↦ D.coeff ℓ α y (iteratedPartialDeriv b α s y) := by
    ext y
    simp [apply]
  have hdiff_term : ∀ (ℓ : Fin (r + 1)) (α : SymMultiIndex n ℓ),
      DifferentiableAt 𝕜 (fun y ↦ D.coeff ℓ α y (iteratedPartialDeriv b α s y)) z := by
    intro ℓ α
    exact (hcoeff ℓ α).clm_apply ((contDiffAt_iteratedPartialDeriv b α (r := 1)
      (hs.of_le (by exact_mod_cast (show 1 + (ℓ : ℕ) ≤ r + 2 by omega)))).differentiableAt
      one_ne_zero)
  rw [happ, partialDeriv_def,
    fderiv_sum (fun ℓ _ ↦ DifferentiableAt.sum fun α _ ↦ hdiff_term ℓ α)]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  have hsum_out :
      ∑ ℓ : Fin (r + 1),
          fderiv 𝕜 (∑ α : SymMultiIndex n ℓ,
            fun y ↦ D.coeff ℓ α y (iteratedPartialDeriv b α s y)) z (b i) =
        ∑ ℓ : Fin (r + 1), ∑ α : SymMultiIndex n ℓ,
          fderiv 𝕜 (fun y ↦ D.coeff ℓ α y (iteratedPartialDeriv b α s y)) z (b i) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [fderiv_sum (fun α _ ↦ hdiff_term ℓ α)]
    simp
  rw [hsum_out]
  have hsum_step :
      ∑ ℓ : Fin (r + 1), ∑ α : SymMultiIndex n ℓ,
          fderiv 𝕜 (fun y ↦ D.coeff ℓ α y (iteratedPartialDeriv b α s y)) z (b i) =
        ∑ ℓ : Fin (r + 1), ∑ α : SymMultiIndex n ℓ,
          (partialDeriv b i (D.coeff ℓ α) z (iteratedPartialDeriv b α s z) +
            D.coeff ℓ α z (iteratedPartialDeriv b (α.ad i) s z)) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    have hα_cont : ContDiffAt 𝕜 2 (iteratedPartialDeriv b α s) z :=
      contDiffAt_iteratedPartialDeriv b α
        (hs.of_le (by exact_mod_cast (show 2 + (ℓ : ℕ) ≤ r + 2 by omega)))
    rw [fderiv_clm_apply (hcoeff ℓ α) (hα_cont.differentiableAt (by simp)),
      add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    have hpd : fderiv 𝕜 (iteratedPartialDeriv b α s) z (b i) =
        iteratedPartialDeriv b (α.ad i) s z :=
      partialDeriv_iteratedPartialDeriv b i α
        (hs.of_le (by exact_mod_cast (show (ℓ : ℕ) + 2 ≤ r + 2 by omega)))
    rw [hpd, add_comm]
    rfl
  rw [hsum_step]
  -- Step 2: Match the differentiated-coefficient and incremented-order sums against `diffStep`.
  simp only [diffStep, apply, add_apply, Finset.sum_add_distrib]
  congr 1
  · conv_rhs => rw [Fin.sum_univ_castSucc]
    have hlast0 :
        ∑ α : SymMultiIndex n (Fin.last (r + 1)),
            (if hℓ : ((Fin.last (r + 1) : Fin (r + 2)) : ℕ) ≤ r then
              partialDeriv b i (fun y ↦ D.coeff ⟨_, Nat.lt_succ_of_le hℓ⟩ (α.cast rfl) y) z
            else 0) (iteratedPartialDeriv b α s z) = 0 := by
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hnot : ¬ ((Fin.last (r + 1) : Fin (r + 2)) : ℕ) ≤ r := by simp
      rw [dite_eq_right_of_eq_false (eq_false hnot), zero_apply]
    rw [hlast0, add_zero]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    have hle : (ℓ.castSucc : ℕ) ≤ r := Nat.le_of_lt_succ ℓ.2
    rw [dite_eq_left_of_eq_true (eq_true hle)]
    rfl
  · simp only [sum_apply]
    conv_rhs =>
      rw [← Fintype.sum_sigma']
      arg 2
      ext p
      rw [← Fintype.sum_sigma']
    conv_rhs => rw [Finset.sum_comm]
    rw [← Fintype.sum_sigma']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    let target : JetMultiIndex n (r + 1) := ⟨⟨(q.1 : ℕ) + 1, by omega⟩, q.2.ad i⟩
    rw [Finset.sum_eq_single target]
    · simp [target]
    · intro p _ hne
      rw [ite_eq_right (fun h ↦ False.elim (hne h.symm)), zero_apply]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ target))

/-- Inductively prolonged operator of order `m + k` with codomain `SymMultiIndex n m → G`,
recording all `m`-th order coordinate derivatives of `D`. -/
@[expose] def prolongOp {n k : ℕ} (b : Basis (Fin n) 𝕜 E) (D : ChartDiffOp 𝕜 E F G n k) :
    (m : ℕ) → ChartDiffOp 𝕜 E F (SymMultiIndex n m → G) n (m + k)
  | 0 =>
    { coeff := fun ℓ α z ↦
        ContinuousLinearMap.pi fun _ : SymMultiIndex n 0 ↦
          D.coeff (ℓ.cast (zero_add (k + 1))) (α.cast rfl) z }
  | m + 1 =>
    { coeff := fun ℓ α z ↦
        ContinuousLinearMap.pi fun γ : SymMultiIndex n (m + 1) ↦
          (ContinuousLinearMap.proj γ.splitAd.2).comp
            (((prolongOp b D m).diffStep b γ.splitAd.1).coeff
              (ℓ.cast (by omega : m + 1 + k + 1 = m + k + 1 + 1)) (α.cast rfl) z) }

/-- Zero-order coefficient formula for `prolongOp b D 0`. -/
theorem prolongOp_zero_coeff {n k : ℕ} (b : Basis (Fin n) 𝕜 E) (D : ChartDiffOp 𝕜 E F G n k)
    (ℓ : Fin (0 + k + 1)) (α : SymMultiIndex n ℓ) (z : E) :
    (prolongOp b D 0).coeff ℓ α z =
      ContinuousLinearMap.pi fun _ : SymMultiIndex n 0 ↦
        D.coeff (ℓ.cast (zero_add (k + 1))) (α.cast rfl) z :=
  rfl

/-- Inductive coefficient formula for `prolongOp b D (m + 1)`. -/
theorem prolongOp_succ_coeff {n k m : ℕ} (b : Basis (Fin n) 𝕜 E) (D : ChartDiffOp 𝕜 E F G n k)
    (ℓ : Fin (m + 1 + k + 1)) (α : SymMultiIndex n ℓ) (z : E) :
    (prolongOp b D (m + 1)).coeff ℓ α z =
      ContinuousLinearMap.pi fun γ : SymMultiIndex n (m + 1) ↦
        (ContinuousLinearMap.proj γ.splitAd.2).comp
          (((prolongOp b D m).diffStep b γ.splitAd.1).coeff
            (ℓ.cast (by omega : m + 1 + k + 1 = m + k + 1 + 1)) (α.cast rfl) z) :=
  rfl

/-- The `(h - k)`-th prolongation `D_h : J^h → J^{h - k}` of `D` at `z : E` (`k ≤ h`). -/
@[expose] def prolongation {n k : ℕ} (D : ChartDiffOp 𝕜 E F G n k) (b : Basis (Fin n) 𝕜 E)
    (h : ℕ) (hk : k ≤ h) (z : E) :
    ChartJet n F h →ₗ[𝕜] ChartJet n G (h - k) where
  toFun J m β :=
    have hm : ∀ ℓ : Fin (m + k + 1), (ℓ : ℕ) < h + 1 := by
      intro ℓ
      have h1 := m.2
      have h2 := ℓ.2
      omega
    (prolongOp b D m).jetMap z (fun ℓ α ↦ J ⟨ℓ, hm ℓ⟩ α) β
  map_add' J₁ J₂ := by
    ext m β
    simp only [jetMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, map_add,
      Finset.sum_add_distrib]
  map_smul' c J := by
    ext m β
    simp only [jetMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Finset.sum_apply,
      map_smul, Finset.smul_sum, RingHom.id_apply]

/-- Evaluation formula for the `(h - k)`-th prolongation `D.prolongation b h hk z J`. -/
theorem prolongation_apply {n k : ℕ} (D : ChartDiffOp 𝕜 E F G n k) (b : Basis (Fin n) 𝕜 E)
    (h : ℕ) (hk : k ≤ h) (z : E) (J : ChartJet n F h) (m : Fin (h - k + 1))
    (β : SymMultiIndex n m) :
    D.prolongation b h hk z J m β =
      (prolongOp b D m).jetMap z
        (fun ℓ α ↦ J ⟨ℓ, by have := m.2; have := ℓ.2; omega⟩ α) β :=
  rfl

/-- Truncation commutes with prolongation: `D_{h + 1} J` restricted to orders `≤ h - k` agrees
with `D_h (trunc J)`. -/
theorem prolongation_trunc {n k : ℕ} (D : ChartDiffOp 𝕜 E F G n k)
    (b : Basis (Fin n) 𝕜 E) {h : ℕ} (hk : k ≤ h) (z : E) (J : ChartJet n F (h + 1))
    (m : Fin (h - k + 1)) (β : SymMultiIndex n m) :
    D.prolongation b (h + 1) (Nat.le_succ_of_le hk) z J ⟨m, by omega⟩ β =
      D.prolongation b h hk z (ChartJet.trunc (𝕜 := 𝕜) J) m β :=
  rfl

private theorem prolongOp_succ_apply {n k m : ℕ} (b : Basis (Fin n) 𝕜 E)
    (D : ChartDiffOp 𝕜 E F G n k) (z : E)
    (J : ∀ ℓ : Fin (m + 1 + k + 1), SymMultiIndex n ℓ → F)
    (β : SymMultiIndex n (m + 1)) :
    (prolongOp b D (m + 1)).jetMap z J β =
      ((prolongOp b D m).diffStep b β.splitAd.1).jetMap z
        (fun ℓ α ↦ J (ℓ.cast (by omega)) (α.cast rfl)) β.splitAd.2 := by
  simp only [jetMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, prolongOp,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  refine (Equiv.sum_comp (finCongr (by omega : m + k + 1 + 1 = m + 1 + k + 1))
    (fun ℓ : Fin (m + 1 + k + 1) ↦
      ∑ α : SymMultiIndex n ℓ,
        (((prolongOp b D m).diffStep b β.splitAd.1).coeff
          (ℓ.cast (by omega)) (α.cast rfl) z (J ℓ α)) β.splitAd.2)).symm

private theorem prolongOp_top_coeff {n k : ℕ} (b : Basis (Fin n) 𝕜 E)
    (D : ChartDiffOp 𝕜 E F G n k) (m : ℕ) (z : E)
    (η : SymMultiIndex n (m + k) → F) (β : SymMultiIndex n m) :
    ∑ α : SymMultiIndex n (m + k),
        (prolongOp b D m).coeff ⟨m + k, Nat.lt_succ_self (m + k)⟩ α z (η α) β =
      ∑ α₀ : SymMultiIndex n k,
        D.coeff ⟨k, Nat.lt_succ_self k⟩ α₀ z (η ((β.add α₀).cast (by omega))) := by
  induction m with
  | zero =>
    have hβ : β = SymMultiIndex.zero n := by
      ext i
      exact Nat.eq_zero_of_le_zero (β.apply_le i)
    subst hβ
    simp only [prolongOp, ContinuousLinearMap.pi_apply]
    have h0 : 0 + k = k := zero_add k
    have h_eq :
        ∀ (r : ℕ) (hr : r = k) (γ : SymMultiIndex n r),
          D.coeff ((⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)).cast (congrArg (· + 1) hr))
              (γ.cast rfl) z =
            D.coeff ⟨k, Nat.lt_succ_self k⟩ (γ.cast hr) z := by
      intro r hr γ
      subst hr
      rfl
    refine Finset.sum_bij (fun α _ ↦ α.cast h0) (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ by
        ext j
        exact congrFun (congrArg (fun γ : SymMultiIndex n k ↦ (γ : Fin n → ℕ)) h) j)
      (fun a _ ↦ ⟨a.cast h0.symm, Finset.mem_univ _, by ext j; simp⟩)
      (fun α _ ↦ ?_)
    have hcast : ((SymMultiIndex.zero n).add (α.cast h0)).cast (by omega : 0 + k = 0 + k) = α := by
      ext j
      simp
    rw [hcast]
    exact DFunLike.congr_fun (h_eq (0 + k) h0 α) (η α)
  | succ m ih =>
    -- Step 1: Express the top-order sum via `jetMap` on a top-degree-supported jet `J` and
    -- rewrite using `prolongOp_succ_apply`, dropping all degrees `< m + k + 1`.
    let p := β.splitAd
    have hp : p.2.ad p.1 = β := β.splitAd_spec
    let J : ∀ ℓ : Fin (m + 1 + k + 1), SymMultiIndex n ℓ → F :=
      fun ℓ α ↦ if hℓ : (ℓ : ℕ) = m + 1 + k then η (α.cast hℓ) else 0
    have hstep_jet :
        ∑ α : SymMultiIndex n (m + 1 + k),
            (prolongOp b D (m + 1)).coeff ⟨m + 1 + k, Nat.lt_succ_self (m + 1 + k)⟩ α z (η α) β =
          (prolongOp b D (m + 1)).jetMap z J β := by
      simp only [jetMap, LinearMap.coe_mk, AddHom.coe_mk, J]
      rw [Fin.sum_univ_castSucc, Pi.add_apply]
      symm
      refine (congrArg (· + _) ?_).trans ((zero_add _).trans ?_)
      · simp only [Finset.sum_apply, Fin.val_castSucc]
        refine Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
        have hne : (ℓ : ℕ) ≠ m + 1 + k := by omega
        rw [dite_eq_right_of_eq_false (eq_false hne), map_zero, Pi.zero_apply]
      · simp only [Finset.sum_apply, dite_eq_left_of_eq_true (eq_true (Fin.val_last (m + 1 + k)))]
        rfl
    rw [hstep_jet, prolongOp_succ_apply]
    simp only [jetMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_castSucc]
    simp only [Pi.add_apply]
    have hlow :
        (∑ ℓ : Fin (m + k + 1), ∑ α : SymMultiIndex n ℓ,
            ((prolongOp b D m).diffStep b p.1).coeff ℓ.castSucc α z
              (J (ℓ.castSucc.cast (by omega)) (α.cast rfl))) p.2 = 0 := by
      simp only [Finset.sum_apply]
      refine Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
      have hne : (ℓ : ℕ) ≠ m + 1 + k := by omega
      simp only [J, Fin.val_cast, Fin.val_castSucc,
        dite_eq_right_of_eq_false (eq_false hne), map_zero, Pi.zero_apply]
    change
      (∑ ℓ : Fin (m + k + 1), ∑ α : SymMultiIndex n ℓ,
          ((prolongOp b D m).diffStep b p.1).coeff ℓ.castSucc α z
            (J (ℓ.castSucc.cast (by omega)) (α.cast rfl))) p.2 +
        (∑ α : SymMultiIndex n (m + k + 1),
          ((prolongOp b D m).diffStep b p.1).coeff (Fin.last (m + k + 1)) α z
            (J ((Fin.last (m + k + 1)).cast (by omega)) (α.cast rfl))) p.2 =
      ∑ α₀ : SymMultiIndex n k,
        D.coeff ⟨k, Nat.lt_succ_self k⟩ α₀ z (η ((β.add α₀).cast (by omega)))
    rw [hlow, zero_add]
    -- Step 2: Isolate the unique `Fin.last (m + k)` summand of `diffStep` at top degree.
    have htop :
        (∑ α : SymMultiIndex n (m + k + 1),
            ((prolongOp b D m).diffStep b p.1).coeff (Fin.last (m + k + 1)) α z
              (J ((Fin.last (m + k + 1)).cast (by omega)) (α.cast rfl))) p.2 =
          ∑ α' : SymMultiIndex n (m + k),
            (prolongOp b D m).coeff ⟨m + k, Nat.lt_succ_self (m + k)⟩ α' z
              (η ((α'.ad p.1).cast (by omega))) p.2 := by
      simp only [diffStep, add_apply, sum_apply]
      have hnot : ¬ ((Fin.last (m + k + 1) : Fin (m + k + 1 + 1)) : ℕ) ≤ m + k := by
        simp
      simp only [dite_eq_right_of_eq_false (eq_false hnot), zero_apply, zero_add]
      have hpush :
          (∑ α : SymMultiIndex n (m + k + 1),
              (∑ ℓ' : Fin (m + k + 1), ∑ α' : SymMultiIndex n ℓ',
                (if (⟨⟨(ℓ' : ℕ) + 1, by omega⟩, α'.ad p.1⟩ : JetMultiIndex n (m + k + 1)) =
                    ⟨Fin.last (m + k + 1), α⟩ then
                  (prolongOp b D m).coeff ℓ' α' z
                else 0) (J ((Fin.last (m + k + 1)).cast (by omega)) (α.cast rfl))) p.2) =
            ∑ α : SymMultiIndex n (m + k + 1), ∑ ℓ' : Fin (m + k + 1),
              (∑ α' : SymMultiIndex n ℓ',
                (if (⟨⟨(ℓ' : ℕ) + 1, by omega⟩, α'.ad p.1⟩ : JetMultiIndex n (m + k + 1)) =
                    ⟨Fin.last (m + k + 1), α⟩ then
                  (prolongOp b D m).coeff ℓ' α' z
                else 0) (J ((Fin.last (m + k + 1)).cast (by omega)) (α.cast rfl))) p.2 :=
        Finset.sum_congr rfl fun α _ ↦ Finset.sum_apply p.2 Finset.univ _
      rw [Finset.sum_apply, hpush, Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
        Fin.sum_univ_castSucc]
      have hlow' :
          ∑ ℓ' : Fin (m + k), ∑ α : SymMultiIndex n (m + k + 1),
              (∑ α' : SymMultiIndex n ℓ',
                (if (⟨⟨(ℓ' : ℕ) + 1, by omega⟩, α'.ad p.1⟩ : JetMultiIndex n (m + k + 1)) =
                    ⟨Fin.last (m + k + 1), α⟩ then
                  (prolongOp b D m).coeff ℓ'.castSucc α' z
                else 0) (J ((Fin.last (m + k + 1)).cast (by omega)) (α.cast rfl))) p.2 = 0 := by
        refine Finset.sum_eq_zero fun ℓ' _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun α' _ ↦ ?_
        have hjet :
            (⟨⟨(ℓ' : ℕ) + 1, by omega⟩, α'.ad p.1⟩ : JetMultiIndex n (m + k + 1)) ≠
              ⟨Fin.last (m + k + 1), α⟩ := by
          intro heq
          have h1 := congrArg (fun q : JetMultiIndex n (m + k + 1) ↦ (q.1 : ℕ)) heq
          simp at h1
          omega
        rw [ite_eq_right (fun h ↦ False.elim (hjet h)), zero_apply, Pi.zero_apply]
      refine (congrArg (· + _) hlow').trans ((zero_add _).trans ?_)
      simp only [Finset.sum_apply]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      let targetAd : SymMultiIndex n (m + k + 1) :=
        (α'.ad p.1).cast (by simp : ((Fin.last (m + k) : Fin (m + k + 1)) : ℕ) + 1 = m + k + 1)
      rw [Finset.sum_eq_single targetAd]
      · have hjet :
            (⟨⟨((Fin.last (m + k) : Fin (m + k + 1)) : ℕ) + 1, by omega⟩, α'.ad p.1⟩ :
                JetMultiIndex n (m + k + 1)) =
              ⟨Fin.last (m + k + 1), targetAd⟩ := by
          ext <;> simp [targetAd]
        rw [ite_eq_left hjet]
        simp only [J, Fin.val_cast, Fin.val_last, SymMultiIndex.cast_rfl,
          dite_eq_left_of_eq_true (eq_true (by omega : m + k + 1 = m + 1 + k))]
        rfl
      · intro α _ hne
        have hjet :
            (⟨⟨((Fin.last (m + k) : Fin (m + k + 1)) : ℕ) + 1, by omega⟩, α'.ad p.1⟩ :
                JetMultiIndex n (m + k + 1)) ≠
              ⟨Fin.last (m + k + 1), α⟩ := by
          intro heq
          apply hne
          ext j
          have hj := congrFun
            (congrArg (fun q : JetMultiIndex n (m + k + 1) ↦ (q.2 : Fin n → ℕ)) heq) j
          simpa [targetAd, SymMultiIndex.cast_apply] using hj.symm
        rw [ite_eq_right (fun h ↦ False.elim (hjet h)), zero_apply, Pi.zero_apply]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    -- Step 3: Apply the induction hypothesis at order `m` and align multi-indices.
    rw [htop, ih (fun α' ↦ η ((α'.ad p.1).cast (by omega))) p.2]
    refine Finset.sum_congr rfl fun α₀ _ ↦ ?_
    congr 2
    ext j
    have hpj := congrFun (congrArg (fun γ : SymMultiIndex n (m + 1) ↦ (γ : Fin n → ℕ)) hp) j
    simp only [SymMultiIndex.cast_apply, SymMultiIndex.ad_apply, SymMultiIndex.add_apply] at hpj ⊢
    omega

/-- Top-order symbol compatibility: `D_{m + k + 1} ∘ ofSymbol = ofSymbol ∘ σ_{m + k + 1}(D)`. -/
theorem prolongation_comp_ofSymbol {n k m : ℕ} (D : ChartDiffOp 𝕜 E F G n k)
    (b : Basis (Fin n) 𝕜 E) (z : E) (ξ : SymMultiIndex n (m + k + 1) → F)
    {r : ℕ} (hr : r ≤ m + 1) (β : SymMultiIndex n r) :
    D.prolongation b (m + k + 1) (by omega) z (ChartJet.ofSymbol (𝕜 := 𝕜) (h := m + k) ξ)
        ⟨r, by omega⟩ β =
      ChartJet.ofSymbol (𝕜 := 𝕜) (h := m)
        (fun γ : SymMultiIndex n (m + 1) ↦
          D.principalSymbol (m + k + 1) (by omega) z ξ (γ.cast (by omega)))
        ⟨r, Nat.lt_succ_of_le hr⟩ β := by
  simp only [prolongation, jetMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    ChartJet.ofSymbol_apply]
  by_cases hr' : r = m + 1
  · subst hr'
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    have hmk : (m + 1) + k = m + k + 1 := by omega
    rw [Fin.sum_univ_castSucc]
    have hlow :
        ∑ ℓ : Fin (m + 1 + k), ∑ α : SymMultiIndex n ℓ,
            (prolongOp b D (m + 1)).coeff ℓ.castSucc α z
              (if h : (ℓ.castSucc : ℕ) = m + k + 1 then ξ (α.cast h) else 0) β = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
      have hne : (ℓ.castSucc : ℕ) ≠ m + k + 1 := by simp; omega
      rw [dite_eq_right_of_eq_false (eq_false hne), map_zero, Pi.zero_apply]
    refine (congrArg (· + _) hlow).trans ((zero_add _).trans ?_)
    have htop := prolongOp_top_coeff b D (m + 1) z (fun α ↦ ξ (α.cast hmk)) β
    have hlast :
        ∑ α : SymMultiIndex n (m + 1 + k),
            (prolongOp b D (m + 1)).coeff (Fin.last (m + 1 + k)) α z
              (if h : ((Fin.last (m + 1 + k) : Fin (m + 1 + k + 1)) : ℕ) = m + k + 1 then
                ξ (α.cast h)
              else 0) β =
          ∑ α : SymMultiIndex n (m + 1 + k),
            (prolongOp b D (m + 1)).coeff ⟨m + 1 + k, Nat.lt_succ_self (m + 1 + k)⟩ α z
              (ξ (α.cast hmk)) β := by
      simp only [Fin.val_last, dite_eq_left_of_eq_true (eq_true hmk)]
      rfl
    refine hlast.trans (htop.trans ?_)
    simp only [principalSymbol_apply]
    refine Finset.sum_congr rfl fun α₀ _ ↦ ?_
    refine congrArg (D.coeff ⟨k, Nat.lt_succ_self k⟩ α₀ z) (congrArg ξ ?_)
    ext j
    simp
  · rw [dite_eq_right_of_eq_false (eq_false hr')]
    refine Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    have hne : (ℓ : ℕ) ≠ m + k + 1 := by omega
    rw [dite_eq_right_of_eq_false (eq_false hne), map_zero, Pi.zero_apply]

private theorem contDiffAt_clm_pi {ι : Type*} [Fintype ι] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] {r : WithTop ℕ∞} {f : ι → E → (F →L[𝕜] H)}
    {z : E} (hf : ∀ γ : ι, ContDiffAt 𝕜 r (f γ) z) :
    ContDiffAt 𝕜 r (fun y ↦ ContinuousLinearMap.pi (fun γ ↦ f γ y)) z := by
  classical
  have heq :
      (fun y ↦ ContinuousLinearMap.pi (fun γ ↦ f γ y)) =
        fun y ↦ ∑ γ : ι, (ContinuousLinearMap.single 𝕜 (fun _ : ι ↦ H) γ).comp (f γ y) := by
    ext y w γ
    simp [ContinuousLinearMap.single_apply, Pi.single_apply]
  rw [heq]
  exact ContDiffAt.sum fun γ _ ↦ (contDiffAt_const (c := ContinuousLinearMap.single 𝕜
    (fun _ : ι ↦ H) γ)).clm_comp (hf γ)

/-- Differentiability of prolonged operator coefficients. -/
theorem contDiffAt_prolongOp_coeff {n k : ℕ} (b : Basis (Fin n) 𝕜 E)
    (D : ChartDiffOp 𝕜 E F G n k) {z : E}
    (hcoeff : ∀ (ℓ : Fin (k + 1)) (α : SymMultiIndex n ℓ), ContDiffAt 𝕜 ω (D.coeff ℓ α) z)
    (m : ℕ) (ℓ : Fin (m + k + 1)) (α : SymMultiIndex n ℓ) :
    ContDiffAt 𝕜 ω ((prolongOp b D m).coeff ℓ α) z := by
  induction m generalizing z with
  | zero =>
    exact contDiffAt_clm_pi fun _ ↦ hcoeff (ℓ.cast (zero_add (k + 1))) (α.cast rfl)
  | succ m ih =>
    refine contDiffAt_clm_pi fun γ ↦ ?_
    refine (contDiffAt_const (c := ContinuousLinearMap.proj γ.splitAd.2)).clm_comp ?_
    simp only [diffStep]
    refine ContDiffAt.add ?_ (ContDiffAt.sum fun ℓ' _ ↦ ContDiffAt.sum fun α' _ ↦ ?_)
    · split_ifs with hℓ
      · exact contDiffAt_partialDeriv b γ.splitAd.1
          (by simpa using ih hcoeff ⟨_, Nat.lt_succ_of_le hℓ⟩ (α.cast rfl))
      · exact contDiffAt_const
    · split_ifs
      · exact ih hcoeff ℓ' α'
      · exact contDiffAt_const

/-- Applying the `m`-th prolonged operator `prolongOp b D m` to a `C^ω` section `s` computes the
iterated coordinate derivatives `∂^β (D s)` for `|β| = m`. -/
theorem prolongOp_apply_section {n k : ℕ} (b : Basis (Fin n) 𝕜 E)
    (D : ChartDiffOp 𝕜 E F G n k) {z : E}
    (hcoeff : ∀ (ℓ : Fin (k + 1)) (α : SymMultiIndex n ℓ), ContDiffAt 𝕜 ω (D.coeff ℓ α) z)
    {s : E → F} (hs : ContDiffAt 𝕜 ω s z) (m : ℕ) (β : SymMultiIndex n m) :
    (prolongOp b D m).apply b s z β = iteratedPartialDeriv b β (D.apply b s) z := by
  induction m generalizing z with
  | zero =>
    have hβ : β = SymMultiIndex.zero n := by
      ext i
      exact Nat.eq_zero_of_le_zero (β.apply_le i)
    subst hβ
    simp only [prolongOp, apply, iteratedPartialDeriv_zero, Finset.sum_apply,
      ContinuousLinearMap.pi_apply]
    exact Equiv.sum_comp (finCongr (zero_add (k + 1)))
      (fun ℓ : Fin (k + 1) ↦ ∑ α : SymMultiIndex n ℓ,
        D.coeff ℓ α z (iteratedPartialDeriv b α s z))
  | succ m ih =>
    -- Step 1: Relate `(prolongOp b D (m + 1)).apply` to `∂_{p.1}` of `(prolongOp b D m).apply`.
    set p := β.splitAd
    have hp : p.2.ad p.1 = β := β.splitAd_spec
    have hstep :
        (prolongOp b D (m + 1)).apply b s z β =
          partialDeriv b p.1 (fun y ↦ (prolongOp b D m).apply b s y p.2) z := by
      have hpd := partialDeriv_apply_eq_diffStep b p.1 (prolongOp b D m)
        (fun ℓ α ↦ (contDiffAt_prolongOp_coeff b D hcoeff m ℓ α).differentiableAt (by simp))
        (hs.of_le (by simp))
      have h1 := congrFun hpd p.2
      have hpi :
          partialDeriv b p.1 ((prolongOp b D m).apply b s) z p.2 =
            partialDeriv b p.1 (fun y ↦ (prolongOp b D m).apply b s y p.2) z := by
        have hd : ∀ γ : SymMultiIndex n m,
            DifferentiableAt 𝕜 (fun y ↦ (prolongOp b D m).apply b s y γ) z := by
          intro γ
          have happ_m :
              (fun y ↦ (prolongOp b D m).apply b s y γ) =
                ∑ ℓ : Fin (m + k + 1), ∑ α : SymMultiIndex n ℓ,
                  fun y ↦ (prolongOp b D m).coeff ℓ α y (iteratedPartialDeriv b α s y) γ := by
            ext y
            simp [apply]
          rw [happ_m]
          refine DifferentiableAt.sum fun ℓ _ ↦ DifferentiableAt.sum fun α _ ↦ ?_
          exact differentiableAt_pi.mp
            (((contDiffAt_prolongOp_coeff b D hcoeff m ℓ α).differentiableAt (by simp)).clm_apply
              ((contDiffAt_iteratedPartialDeriv b α (r := 1) (hs.of_le (by simp))).differentiableAt
                one_ne_zero)) γ
        have hfp := congrFun (congrArg (fun L ↦ L (b p.1)) (fderiv_pi hd)) p.2
        simpa [partialDeriv_def] using hfp
      have happ_succ :
          (prolongOp b D (m + 1)).apply b s z β =
            ((prolongOp b D m).diffStep b p.1).apply b s z p.2 :=
        prolongOp_succ_apply b D z
          (fun ℓ α ↦ iteratedPartialDeriv b α s z) β
      rw [happ_succ, ← h1, hpi]
    -- Step 2: Propagate the induction hypothesis on a neighborhood of `z` and differentiate.
    have hev_s : ∀ᶠ y in 𝓝 z, ContDiffAt 𝕜 ω s y := hs.eventually (by simp)
    have hev_c : ∀ᶠ y in 𝓝 z,
        ∀ (ℓ : Fin (k + 1)) (α : SymMultiIndex n ℓ), ContDiffAt 𝕜 ω (D.coeff ℓ α) y := by
      have hall : ∀ᶠ y in 𝓝 z,
          ∀ p' : Σ ℓ : Fin (k + 1), SymMultiIndex n ℓ, ContDiffAt 𝕜 ω (D.coeff p'.1 p'.2) y :=
        eventually_all.mpr fun p' ↦ (hcoeff p'.1 p'.2).eventually (by simp)
      exact hall.mono fun y hy ↦ fun ℓ α ↦ hy ⟨ℓ, α⟩
    have heq : (fun y ↦ (prolongOp b D m).apply b s y p.2) =ᶠ[𝓝 z]
        iteratedPartialDeriv b p.2 (D.apply b s) :=
      (hev_s.and hev_c).mono fun y ⟨hys, hyc⟩ ↦ ih hyc hys p.2
    have hcontD : ContDiffAt 𝕜 ω (D.apply b s) z := by
      refine ContDiffAt.sum fun ℓ _ ↦ ContDiffAt.sum fun α _ ↦ ?_
      exact (hcoeff ℓ α).clm_apply (contDiffAt_iteratedPartialDeriv b α (by simpa using hs))
    rw [hstep, partialDeriv_congr_of_eventuallyEq b p.1 heq,
      partialDeriv_iteratedPartialDeriv b p.1 p.2 (hcontD.of_le (by simp)), hp]

/-- Prolonging the `h`-jet of a section `s` computes the `(h - k)`-jet of `D s`. -/
theorem prolongation_apply_chartJetOfSection {n k : ℕ} (D : ChartDiffOp 𝕜 E F G n k)
    (b : Basis (Fin n) 𝕜 E) {z : E}
    (hcoeff : ∀ (ℓ : Fin (k + 1)) (α : SymMultiIndex n ℓ), ContDiffAt 𝕜 ω (D.coeff ℓ α) z)
    {s : E → F} (hs : ContDiffAt 𝕜 ω s z) {h : ℕ} (hk : k ≤ h) :
    D.prolongation b h hk z (chartJetOfSection b s z h) =
      chartJetOfSection b (D.apply b s) z (h - k) := by
  ext m β
  exact prolongOp_apply_section b D hcoeff hs m β

end ChartDiffOp

end ChartDiffOp

end DifferentialOperator

end
