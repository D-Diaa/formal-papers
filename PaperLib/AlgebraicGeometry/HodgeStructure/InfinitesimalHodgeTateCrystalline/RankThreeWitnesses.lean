/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HodgeStructure.InfinitesimalHodgeTateCrystalline.CrystallineOrdinarity
public import PaperLib.AlgebraicGeometry.HodgeStructure.InfinitesimalHodgeTateCrystalline.RegularHodgeWeights
public import PaperLib.AlgebraicGeometry.HodgeStructure.InfinitesimalHodgeTateCrystalline.WeilDeligneMatching
import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
import PaperLib.LinearAlgebra.Charpoly.Algebraic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FinCases
import TauCeti.FieldTheory.Finite.Irreducible

/-!
# Dual-BGG Crystalline Bridge and Rank-3 `ℚ_[l]` Ordinarity Witnesses

Under standard Lean axioms, this module develops:
1. The dual-BGG labeled filtered $(\varphi, N)$-module `bggLabeledFilteredPhiModule` on $K_0^n$
   for dominant weight tuples `a`, together with `bgg_mazur_eichlerShimura_ordinarity_bridge`.
2. Concrete rank-3 `ℚ_[l]` witnesses for every prime `l` with Hodge slopes `(0, 1, 2)`
   (`padicOrdinaryThreeDimModule` and `padicSupersingularThreeDimModule`).

## Main declarations

* `PaperLib.PadicHodge.bggLabeledFilteredPhiModule`,
  `PaperLib.PadicHodge.bgg_mazur_eichlerShimura_ordinarity_bridge`.
* `PaperLib.PadicHodge.padicOrdinaryThreeDimModule`,
  `PaperLib.PadicHodge.isOrdinary_padicOrdinaryThreeDimModule`,
  `PaperLib.PadicHodge.padicSupersingularThreeDimModule`,
  `PaperLib.PadicHodge.isWeaklyAdmissible_and_irreducible_padicSupersingularThreeDimModule`.

## References

* G. Faltings, *Crystalline cohomology and $p$-adic Galois-representations*, Algebraic Analysis,
  Geometry, and Number Theory (1989), 25–80.
* J.-M. Fontaine, *Représentations $\ell$-adiques potentiellement semi-stables*,
  Astérisque 223 (1994), 321–347.

## Formalization notes

* All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
open scoped TensorProduct Polynomial
namespace PaperLib.PadicHodge

open PaperLib.FilteredPhiNModule (LabeledFilteredPhiModule)
open Module (finrank finrank_baseChange)
open Submodule (IsAdaptedZBasis)

private noncomputable def weightedTensorFiltration (K₀ K : Type*) [Field K₀] [Field K]
    [Algebra K₀ K] {n : ℕ} (w : Fin n → ℤ) : ℤ → Submodule K (K ⊗[K₀] (Fin n → K₀)) :=
  let b := (Pi.basisFun K₀ (Fin n)).baseChange K
  fun i ↦ Submodule.span K (b '' {j : Fin n | i ≤ w j})

private lemma isAdaptedZBasis_weightedTensorFiltration (K₀ K : Type*) [Field K₀] [Field K]
    [Algebra K₀ K] {n : ℕ} (w : Fin n → ℤ) :
    IsAdaptedZBasis (weightedTensorFiltration K₀ K w)
      ((Pi.basisFun K₀ (Fin n)).baseChange K) w :=
  fun _ ↦ rfl

private lemma mem_weightedTensorFiltration_iff (K₀ K : Type*) [Field K₀] [Field K]
    [Algebra K₀ K] {n : ℕ} (w : Fin n → ℤ) (i : ℤ) (y : K ⊗[K₀] (Fin n → K₀)) :
    y ∈ weightedTensorFiltration K₀ K w i ↔
      ∀ j : Fin n, ((Pi.basisFun K₀ (Fin n)).baseChange K).repr y j ≠ 0 → i ≤ w j := by
  let b := (Pi.basisFun K₀ (Fin n)).baseChange K
  change y ∈ Submodule.span K (b '' {j : Fin n | i ≤ w j}) ↔ _
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨k, hk, rfl⟩
      intro j hj
      have hrep : b.repr (b k) j = if k = j then 1 else 0 := by
        rw [b.repr_self, Finsupp.single_apply]
      rw [hrep] at hj
      split_ifs at hj with hkj
      · exact hkj ▸ hk
      · exact absurd rfl hj
    | zero =>
      intro j hj
      simp at hj
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      intro j hj
      rw [map_add, Finsupp.coe_add, Pi.add_apply] at hj
      by_cases h1 : b.repr x₁ j = 0
      · exact hx₂ j (fun h2 ↦ hj (by dsimp only [b] at h1; rw [h1, h2, add_zero]))
      · exact hx₁ j h1
    | smul c x _ hx =>
      intro j hj
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hj
      exact hx j (right_ne_zero_of_mul hj)
  · intro hy
    rw [← b.sum_repr y]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : b.repr y j = 0
    · simp [hj]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hy j hj, rfl⟩)

private lemma toFilteredPhiNModule_semilinearPow_apply {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L]
    {D : Type*} [AddCommGroup D] [Module K₀ D]
    (M : LabeledFilteredPhiModule p K₀ σ E L D) (τ : K₀ →ₐ[E] L) (k : ℕ) (x : D) :
    PaperLib.FilteredPhiNModule.semilinearPow (M.toFilteredPhiNModule τ) k x =
      M.semilinearPow k x := by
  induction k with
  | zero =>
    rw [PaperLib.FilteredPhiNModule.semilinearPow_zero,
      LabeledFilteredPhiModule.semilinearPow_zero]
  | succ k ih =>
    rw [PaperLib.FilteredPhiNModule.semilinearPow_succ,
      LabeledFilteredPhiModule.semilinearPow_succ,
      M.toFilteredPhiNModule_frobenius, ih]

private lemma toFilteredPhiNModule_linearizedFrobenius_apply {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L]
    {D : Type*} [AddCommGroup D] [Module K₀ D]
    (M : LabeledFilteredPhiModule p K₀ σ E L D) (τ : K₀ →ₐ[E] L)
    (f : ℕ) (hσ : σ ^ f = 1) (x : D) :
    PaperLib.FilteredPhiNModule.linearizedFrobenius (M.toFilteredPhiNModule τ) f hσ x =
      M.linearizedFrobenius f hσ x := by
  rw [PaperLib.FilteredPhiNModule.linearizedFrobenius_apply,
    LabeledFilteredPhiModule.linearizedFrobenius_apply,
    toFilteredPhiNModule_semilinearPow_apply]

/-! ### 1. Dual-BGG, Mazur Admissibility, Eichler--Shimura, and Ordinarity Bridge -/
section DualBGGEichlerShimuraBridge

/-- Labeled filtered $(\varphi, N)$-module on $K_0^n$ whose $\tau$-filtration is Faltings'
dual-BGG Hodge filtration of `(a τ).dual` pulled back along the canonical
tensor basis isomorphism. -/
noncomputable def bggLabeledFilteredPhiModule {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] {n : ℕ}
    (φ : (Fin n → K₀) ≃ₛₗ[σ.toRingHom] (Fin n → K₀))
    (N : Module.End K₀ (Fin n → K₀)) (hN_nil : IsNilpotent N)
    (hNφ : ∀ x, N (φ x) = (p : K₀) • φ (N x))
    (a : (K₀ →ₐ[E] L) → TauCeti.DominantWeight n) :
    LabeledFilteredPhiModule p K₀ σ E L (Fin n → K₀) where
  frobenius := φ
  monodromy := N
  filTau τ := Submodule.pullbackZFiltration
    (((Pi.basisFun K₀ (Fin n)).baseChange (TauScalar τ.toRingHom)).equivFun).toLinearMap
    (bggHodgeFiltration (TauScalar τ.toRingHom) (a τ).dual)
  monodromy_nilpotent := hN_nil
  monodromy_frobenius := hNφ
  filTau_esd τ := Submodule.IsExhaustiveSeparatedDecreasing.pullback_linearEquiv _
    (isExhaustiveSeparatedDecreasing_bggHodgeFiltration (TauScalar τ.toRingHom)
      (a τ).dual)

@[simp]
theorem bggLabeledFilteredPhiModule_frobenius {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] {n : ℕ}
    (φ : (Fin n → K₀) ≃ₛₗ[σ.toRingHom] (Fin n → K₀))
    (N : Module.End K₀ (Fin n → K₀)) (hN_nil : IsNilpotent N)
    (hNφ : ∀ x, N (φ x) = (p : K₀) • φ (N x))
    (a : (K₀ →ₐ[E] L) → TauCeti.DominantWeight n) :
    (bggLabeledFilteredPhiModule (p := p) φ N hN_nil hNφ a).frobenius = φ := by
  rw [bggLabeledFilteredPhiModule]

@[simp]
theorem bggLabeledFilteredPhiModule_monodromy {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] {n : ℕ}
    (φ : (Fin n → K₀) ≃ₛₗ[σ.toRingHom] (Fin n → K₀))
    (N : Module.End K₀ (Fin n → K₀)) (hN_nil : IsNilpotent N)
    (hNφ : ∀ x, N (φ x) = (p : K₀) • φ (N x))
    (a : (K₀ →ₐ[E] L) → TauCeti.DominantWeight n) :
    (bggLabeledFilteredPhiModule (p := p) φ N hN_nil hNφ a).monodromy = N := by
  rw [bggLabeledFilteredPhiModule]

/-- Evaluation of `filTau` on `bggLabeledFilteredPhiModule`. -/
theorem bggLabeledFilteredPhiModule_filTau {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] {n : ℕ}
    (φ : (Fin n → K₀) ≃ₛₗ[σ.toRingHom] (Fin n → K₀))
    (N : Module.End K₀ (Fin n → K₀)) (hN_nil : IsNilpotent N)
    (hNφ : ∀ x, N (φ x) = (p : K₀) • φ (N x))
    (a : (K₀ →ₐ[E] L) → TauCeti.DominantWeight n) (τ : K₀ →ₐ[E] L) :
    (bggLabeledFilteredPhiModule (p := p) φ N hN_nil hNφ a).filTau τ =
      Submodule.pullbackZFiltration
        (((Pi.basisFun K₀ (Fin n)).baseChange (TauScalar τ.toRingHom)).equivFun).toLinearMap
        (bggHodgeFiltration (TauScalar τ.toRingHom) (a τ).dual) := by
  rw [bggLabeledFilteredPhiModule]

/-- Sorted Hodge slopes of `bggLabeledFilteredPhiModule` at `τ` equal `bggShiftedHTWeight`. -/
theorem hodgeSlopesAtTau_bggLabeledFilteredPhiModule {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] {n : ℕ}
    (φ : (Fin n → K₀) ≃ₛₗ[σ.toRingHom] (Fin n → K₀))
    (N : Module.End K₀ (Fin n → K₀)) (hN_nil : IsNilpotent N)
    (hNφ : ∀ x, N (φ x) = (p : K₀) • φ (N x))
    (a : (K₀ →ₐ[E] L) → TauCeti.DominantWeight n) (τ : K₀ →ₐ[E] L)
    (r : Fin (Module.finrank K₀ (Fin n → K₀))) :
    (bggLabeledFilteredPhiModule (p := p) φ N hN_nil hNφ a).hodgeSlopesAtTau τ r =
      bggShiftedHTWeight (a τ).dual
        (r.cast (Module.finrank_fin_fun K₀ (n := n))) := by
  let K := TauScalar τ.toRingHom
  let w := (a τ).dual
  let b := (Pi.basisFun K₀ (Fin n)).baseChange K
  rw [LabeledFilteredPhiModule.hodgeSlopesAtTau_def, bggLabeledFilteredPhiModule_filTau]
  dsimp only
  change hodgeSlopesSorted (Submodule.pullbackZFiltration b.equivFun.toLinearMap
      (bggHodgeFiltration K w)) _ = bggShiftedHTWeight w _
  rw [hodgeSlopesSorted_pullback_linearEquiv b.equivFun
    (isExhaustiveSeparatedDecreasing_bggHodgeFiltration K w)]
  have hdim : Module.finrank K (Fin n → K) = n := Module.finrank_fin_fun K (n := n)
  have hsorted : hodgeSlopesSorted (bggHodgeFiltration K w) =
      (bggShiftedHTWeight w ∘ (finCongr hdim)) ∘
        Tuple.sort (bggShiftedHTWeight w ∘ (finCongr hdim)) :=
    hodgeSlopesSorted_eq_sort_of_isAdaptedZBasis_equiv
      (isAdaptedZBasis_bggHodgeFiltration K w) (finCongr hdim)
  have hmono : Monotone (bggShiftedHTWeight w ∘ (finCongr hdim)) :=
    (strictMono_bggShiftedHTWeight w).monotone.comp (fun _ _ h ↦ h)
  rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono] at hsorted
  rw [hsorted]
  exact congrArg (bggShiftedHTWeight w) (Fin.ext rfl)

/-- Hodge slopes of `bggLabeledFilteredPhiModule` at each `τ` are strictly increasing. -/
theorem strictMono_hodgeSlopesAtTau_bggLabeledFilteredPhiModule {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] {n : ℕ}
    (φ : (Fin n → K₀) ≃ₛₗ[σ.toRingHom] (Fin n → K₀))
    (N : Module.End K₀ (Fin n → K₀)) (hN_nil : IsNilpotent N)
    (hNφ : ∀ x, N (φ x) = (p : K₀) • φ (N x))
    (a : (K₀ →ₐ[E] L) → TauCeti.DominantWeight n) (τ : K₀ →ₐ[E] L) :
    StrictMono ((bggLabeledFilteredPhiModule (p := p) φ N hN_nil hNφ a).hodgeSlopesAtTau τ) := by
  intro i j hij
  rw [hodgeSlopesAtTau_bggLabeledFilteredPhiModule, hodgeSlopesAtTau_bggLabeledFilteredPhiModule]
  exact strictMono_bggShiftedHTWeight (a τ).dual hij

/-- Averaged Hodge slopes of `bggLabeledFilteredPhiModule` are strictly increasing. -/
theorem strictMono_avgHodgeSlopes_bggLabeledFilteredPhiModule {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L]
    [Fintype (K₀ →ₐ[E] L)] [Nonempty (K₀ →ₐ[E] L)] {n : ℕ}
    (φ : (Fin n → K₀) ≃ₛₗ[σ.toRingHom] (Fin n → K₀))
    (N : Module.End K₀ (Fin n → K₀)) (hN_nil : IsNilpotent N)
    (hNφ : ∀ x, N (φ x) = (p : K₀) • φ (N x))
    (a : (K₀ →ₐ[E] L) → TauCeti.DominantWeight n) :
    StrictMono (bggLabeledFilteredPhiModule (p := p) φ N hN_nil hNφ a).avgHodgeSlopes := by
  intro i j hij
  rw [LabeledFilteredPhiModule.avgHodgeSlopes_def]
  refine div_lt_div_of_pos_right ?_ (Nat.cast_pos.mpr Fintype.card_pos)
  refine Finset.sum_lt_sum (fun τ _ ↦ ?_) ⟨Classical.arbitrary _, Finset.mem_univ _, ?_⟩
  · exact Int.cast_le.mpr
      ((strictMono_hodgeSlopesAtTau_bggLabeledFilteredPhiModule φ N hN_nil hNφ a τ).monotone
        hij.le)
  · exact Int.cast_lt.mpr
      (strictMono_hodgeSlopesAtTau_bggLabeledFilteredPhiModule φ N hN_nil hNφ a _ hij)

/-- Conjugate-dual symmetry of Hodge slopes for `bggLabeledFilteredPhiModule`. -/
theorem hodgeSlopesAtTau_bggLabeledFilteredPhiModule_conjugate {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] {n : ℕ}
    (φ : (Fin n → K₀) ≃ₛₗ[σ.toRingHom] (Fin n → K₀))
    (N : Module.End K₀ (Fin n → K₀)) (hN_nil : IsNilpotent N)
    (hNφ : ∀ x, N (φ x) = (p : K₀) • φ (N x))
    {c : (K₀ →ₐ[E] L) → (K₀ →ₐ[E] L)} {a : (K₀ →ₐ[E] L) → TauCeti.DominantWeight n}
    (hc : IsConjugateDualWeights c a) (τ : K₀ →ₐ[E] L)
    (r : Fin (Module.finrank K₀ (Fin n → K₀))) :
    (bggLabeledFilteredPhiModule (p := p) φ N hN_nil hNφ a).hodgeSlopesAtTau (c τ) r =
      (n - 1 : ℤ) -
        (bggLabeledFilteredPhiModule (p := p) φ N hN_nil hNφ a).hodgeSlopesAtTau τ r.rev := by
  rw [hodgeSlopesAtTau_bggLabeledFilteredPhiModule, hodgeSlopesAtTau_bggLabeledFilteredPhiModule]
  rw [isConjugateDualWeights_iff.mp hc τ]
  have hrev : (r.cast (Module.finrank_fin_fun K₀ (n := n))).rev =
      r.rev.cast (Module.finrank_fin_fun K₀ (n := n)) := by
    apply Fin.ext
    simp [Fin.val_rev]
  rw [bggShiftedHTWeight_dual (a τ).dual
    (r.cast (Module.finrank_fin_fun K₀ (n := n))), hrev]

/-- Dual-BGG, Mazur, Eichler--Shimura, Weil--Deligne, and ordinarity bridge theorem. -/
theorem bgg_mazur_eichlerShimura_ordinarity_bridge {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L]
    [Fintype (K₀ →ₐ[E] L)] {n : ℕ}
    (φ : (Fin n → K₀) ≃ₛₗ[σ.toRingHom] (Fin n → K₀))
    (a : (K₀ →ₐ[E] L) → TauCeti.DominantWeight n)
    (f : ℕ) (hf : 0 < f) (hσ : σ ^ f = 1) (hcard : Fintype.card (K₀ →ₐ[E] L) = f)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hvp : 0 ≤ v (p : K₀))
    (hWA : (bggLabeledFilteredPhiModule (p := p) φ 0 IsNilpotent.zero
      (fun _ ↦ by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero])
      a).IsWeaklyAdmissible v)
    (qwHalf : K₀) (α : Fin n → K₀)
    (hcp : ((bggLabeledFilteredPhiModule (p := p) φ 0 IsNilpotent.zero
      (fun _ ↦ by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero])
      a).linearizedFrobenius f hσ).toLinearMap.charpoly =
      eichlerShimuraPoly n qwHalf α) :
    ∃ hsplit : ((bggLabeledFilteredPhiModule (p := p) φ 0 IsNilpotent.zero
        (fun _ ↦ by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero])
        a).linearizedFrobenius f hσ).toLinearMap.charpoly.Splits,
      KottwitzPolygon.IsMazurAdmissible
        (bggLabeledFilteredPhiModule (p := p) φ 0 IsNilpotent.zero
          (fun _ ↦ by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero])
          a).avgHodgeSlopes
        ((bggLabeledFilteredPhiModule (p := p) φ 0 IsNilpotent.zero
          (fun _ ↦ by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero])
          a).linearizedNewtonSlopes f hσ v hsplit) ∧
      (∀ (τ₀ : K₀ →ₐ[E] L) (χ : Multiplicative ℤ →* K₀ˣ),
        let Mτ := (bggLabeledFilteredPhiModule (p := p) φ 0 IsNilpotent.zero
          (fun _ ↦ by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero])
          a).toFilteredPhiNModule τ₀
        Representation.weilDeligneInvLFactor ⊥
          (PaperLib.FilteredPhiNModule.isWeilDeligne_weilDeligneOfCrystalline
            Mτ f hσ χ).isMonodromy
          (Multiplicative.ofAdd (1 : ℤ)) = eichlerShimuraInvLPoly n qwHalf α) ∧
      (HasWeaklyAdmissibleFlagWithHodgeJumps
          (bggLabeledFilteredPhiModule (p := p) φ 0 IsNilpotent.zero
            (fun _ ↦ by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero])
            a) v ↔
        IsOrdinaryLabeledFilteredPhiModule
          (bggLabeledFilteredPhiModule (p := p) φ 0 IsNilpotent.zero
            (fun _ ↦ by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero])
            a)
          f hσ v hsplit) ∧
      (∀ {c : (K₀ →ₐ[E] L) → (K₀ →ₐ[E] L)}, IsConjugateDualWeights c a →
        ∀ τ r, (bggLabeledFilteredPhiModule (p := p) φ 0 IsNilpotent.zero
          (fun _ ↦ by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero])
          a).hodgeSlopesAtTau (c τ) r =
          (n - 1 : ℤ) - (bggLabeledFilteredPhiModule (p := p) φ 0 IsNilpotent.zero
            (fun _ ↦ by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero])
            a).hodgeSlopesAtTau τ r.rev) := by
  let M := bggLabeledFilteredPhiModule (p := p) φ 0 IsNilpotent.zero
    (fun _ ↦ by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]) a
  have hsplit : (M.linearizedFrobenius f hσ).toLinearMap.charpoly.Splits := by
    rw [hcp, eichlerShimuraPoly_def]
    exact Finset.prod_induction (fun j ↦ Polynomial.X - Polynomial.C (qwHalf * α j))
      (fun p ↦ p.Splits) (fun _ _ ha hb ↦ ha.mul hb) Polynomial.Splits.one
      fun _ _ ↦ Polynomial.Splits.X_sub_C _
  have : Nonempty (K₀ →ₐ[E] L) := Fintype.card_pos_iff.mp (hcard.symm ▸ hf)
  refine ⟨hsplit,
    M.isMazurAdmissible_avgHodgeSlopes_newtonSlopes f hf hσ hcard hv hvp hWA hsplit,
    fun τ₀ χ ↦ ?_,
    hasWeaklyAdmissibleFlagWithHodgeJumps_iff_isOrdinary_of_strictMono M f hf hσ hcard hv hvp
      hWA hsplit (strictMono_avgHodgeSlopes_bggLabeledFilteredPhiModule φ 0 _ _ a),
    fun hc τ r ↦ hodgeSlopesAtTau_bggLabeledFilteredPhiModule_conjugate φ 0 _ _ hc τ r⟩
  dsimp only
  refine weilDeligneInvLFactor_eq_eichlerShimuraInvLPoly_of_charpoly_eq
    (M.toFilteredPhiNModule τ₀) f hσ χ qwHalf α ?_
  have hit : ∀ (k : ℕ) (x : Fin n → K₀),
      (M.toFilteredPhiNModule τ₀).frobenius^[k] x = M.semilinearPow k x := by
    intro k x
    induction k with
    | zero => rw [Function.iterate_zero_apply, LabeledFilteredPhiModule.semilinearPow_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, M.toFilteredPhiNModule_frobenius,
        LabeledFilteredPhiModule.semilinearPow_succ]
  have hunr : (PaperLib.FilteredPhiNModule.unramifiedFrobPower
      (M.toFilteredPhiNModule τ₀) f hσ).toLinearMap =
      (M.linearizedFrobenius f hσ).toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      PaperLib.FilteredPhiNModule.unramifiedFrobPower_apply,
      LabeledFilteredPhiModule.linearizedFrobenius_apply, hit f x]
  rw [hunr, hcp]

end DualBGGEichlerShimuraBridge

/-! ### 2. Concrete Rank-3 `ℚ_[l]` Ordinary and Supersingular Witnesses -/
section RankThreePadicWitnesses

private noncomputable def padicUnitL (l : ℕ) [hp : Fact l.Prime] : ℚ_[l]ˣ :=
  Units.mk0 (l : ℚ_[l]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)

private lemma padic_addValuation_unitL_pow (l : ℕ) [hp : Fact l.Prime] (k : ℕ) :
    Padic.addValuation.intVal (((padicUnitL l ^ k : ℚ_[l]ˣ) : ℚ_[l])) = (k : ℤ) := by
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpow : (((padicUnitL l ^ k : ℚ_[l]ˣ) : ℚ_[l])) = (l : ℚ_[l]) ^ k := by
    simp [padicUnitL]
  have hval : Padic.addValuation (p := l) ((l : ℚ_[l]) ^ k) = ((k : ℤ) : WithTop ℤ) := by
    rw [Padic.addValuation.apply (pow_ne_zero k hl), Padic.valuation_pow (l : ℚ_[l]) k,
      Padic.valuation_p, mul_one]
  rw [hpow, AddValuation.intVal_def, hval, WithTop.untopD_coe]

/-- Explicit 3-dimensional ordinary crystalline module over `ℚ_[l]` with Frobenius
`diag(1, l, l^2)` and Hodge slopes `(0, 1, 2)`. -/
noncomputable def padicOrdinaryThreeDimModule (l : ℕ) [hp : Fact l.Prime] :
    LabeledFilteredPhiModule l ℚ_[l] (RingEquiv.refl ℚ_[l]) ℚ_[l] ℚ_[l] (Fin 3 → ℚ_[l]) where
  frobenius :=
    { toFun v := ![v 0, (l : ℚ_[l]) * v 1, (l : ℚ_[l]) ^ 2 * v 2]
      invFun v := ![v 0, (l : ℚ_[l])⁻¹ * v 1, ((l : ℚ_[l]) ^ 2)⁻¹ * v 2]
      left_inv v := by
        have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        funext i; fin_cases i <;> simp [hl]
      right_inv v := by
        have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        funext i; fin_cases i <;> simp [hl]
      map_add' x y := by funext i; fin_cases i <;> simp [mul_add]
      map_smul' r x := by funext i; fin_cases i <;> simp [smul_eq_mul, mul_left_comm] }
  monodromy := 0
  filTau τ := weightedTensorFiltration ℚ_[l] (TauScalar τ.toRingHom) ![0, 1, 2]
  monodromy_nilpotent := IsNilpotent.zero
  monodromy_frobenius _ := by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]
  filTau_esd τ :=
    (isAdaptedZBasis_weightedTensorFiltration ℚ_[l] (TauScalar τ.toRingHom)
      ![0, 1, 2]).isExhaustiveSeparatedDecreasing

private lemma padicOrdinary_frobenius_apply (l : ℕ) [Fact l.Prime] (v : Fin 3 → ℚ_[l]) :
    (padicOrdinaryThreeDimModule l).frobenius v =
      ![v 0, (l : ℚ_[l]) * v 1, (l : ℚ_[l]) ^ 2 * v 2] := by
  rw [padicOrdinaryThreeDimModule]; rfl

private lemma padicOrdinary_hodgeSlopes (l : ℕ) [Fact l.Prime]
    (τ : ℚ_[l] →ₐ[ℚ_[l]] ℚ_[l]) (r : Fin (Module.finrank ℚ_[l] (Fin 3 → ℚ_[l]))) :
    (padicOrdinaryThreeDimModule l).hodgeSlopesAtTau τ r =
      (![0, 1, 2] : Fin 3 → ℤ) (r.cast (Module.finrank_fin_fun ℚ_[l] (n := 3))) := by
  have hr : Module.finrank (TauScalar τ.toRingHom)
      (TauScalar τ.toRingHom ⊗[ℚ_[l]] (Fin 3 → ℚ_[l])) = 3 := by
    rw [finrank_baseChange, Module.finrank_fin_fun]
  have hsorted : hodgeSlopesSorted ((padicOrdinaryThreeDimModule l).filTau τ) =
      ((![0, 1, 2] : Fin 3 → ℤ) ∘ (finCongr hr)) ∘
        Tuple.sort ((![0, 1, 2] : Fin 3 → ℤ) ∘ (finCongr hr)) :=
    hodgeSlopesSorted_eq_sort_of_isAdaptedZBasis_equiv
      (isAdaptedZBasis_weightedTensorFiltration ℚ_[l] (TauScalar τ.toRingHom) ![0, 1, 2])
      (finCongr hr)
  have hmono : Monotone ((![0, 1, 2] : Fin 3 → ℤ) ∘ (finCongr hr)) := by
    have hsw : Monotone (![0, 1, 2] : Fin 3 → ℤ) := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    exact hsw.comp (fun _ _ h ↦ h)
  rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono] at hsorted
  rw [LabeledFilteredPhiModule.hodgeSlopesAtTau_def]
  have hcast := congrFun hsorted
    (r.cast (by rw [finrank_baseChange, Module.finrank_fin_fun]))
  dsimp only [Function.comp_apply, Equiv.refl_apply, finCongr_apply] at hcast
  exact hcast.trans (congrArg (![0, 1, 2] : Fin 3 → ℤ) (Fin.ext rfl))

private def ordPrefixSubmodule (l : ℕ) [Fact l.Prime] (m : ℕ) :
    Submodule ℚ_[l] (Fin 3 → ℚ_[l]) where
  carrier := {v : Fin 3 → ℚ_[l] | ∀ k : Fin 3, m ≤ k.1 → v k = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy k hk := by simp [hx k hk, hy k hk]
  smul_mem' c x hx k hk := by simp [hx k hk]

private noncomputable def ordPrefixEquiv (l : ℕ) [Fact l.Prime] (m : ℕ) (hm : m ≤ 3) :
    (Fin m → ℚ_[l]) ≃ₗ[ℚ_[l]] ordPrefixSubmodule l m where
  toFun c :=
    ⟨fun k ↦ if h : k.1 < m then c ⟨k.1, h⟩ else 0,
      fun k hk ↦ by simp [Nat.not_lt.mpr hk]⟩
  invFun v r := v.1 ⟨r.1, lt_of_lt_of_le r.2 hm⟩
  left_inv c := by
    funext r
    have hr : r.1 < 3 := lt_of_lt_of_le r.2 hm
    change (if h : r.1 < m then c ⟨r.1, h⟩ else 0) = c r
    simp [r.2]
  right_inv v := by
    ext k
    change (if h : k.1 < m then v.1 ⟨k.1, lt_of_lt_of_le h hm⟩ else 0) = v.1 k
    split_ifs with hk
    · rfl
    · exact (v.2 k (Nat.le_of_not_lt hk)).symm
  map_add' x y := by
    ext k
    change (if h : k.1 < m then (x + y) ⟨k.1, h⟩ else 0) =
      (if h : k.1 < m then x ⟨k.1, h⟩ else 0) + (if h : k.1 < m then y ⟨k.1, h⟩ else 0)
    split_ifs <;> simp
  map_smul' r x := by
    ext k
    change (if h : k.1 < m then (r • x) ⟨k.1, h⟩ else 0) =
      r * (if h : k.1 < m then x ⟨k.1, h⟩ else 0)
    split_ifs <;> simp

private lemma ordPrefix_hodgeEndpoint (l : ℕ) [Fact l.Prime] (m : ℕ) (hm : m ≤ 3)
    (hS : (padicOrdinaryThreeDimModule l).IsPhiNStable (ordPrefixSubmodule l m))
    (τ : ℚ_[l] →ₐ[ℚ_[l]] ℚ_[l]) :
    Submodule.hodgeEndpoint
      (((padicOrdinaryThreeDimModule l).subobject (ordPrefixSubmodule l m) hS).filTau τ) =
      ∑ r : Fin m, (r.1 : ℤ) := by
  let K := TauScalar τ.toRingHom
  let bm := (Pi.basisFun ℚ_[l] (Fin m)).baseChange K
  let b3 := (Pi.basisFun ℚ_[l] (Fin 3)).baseChange K
  let ι := ((ordPrefixSubmodule l m).subtype.comp (ordPrefixEquiv l m hm).toLinearMap).baseChange K
  have hι_basis : ∀ r : Fin m, ι (bm r) = b3 ⟨r.1, lt_of_lt_of_le r.2 hm⟩ := by
    intro r
    dsimp only [bm, b3, ι]
    rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply, LinearMap.baseChange_tmul]
    congr 1
    ext k
    change (if h : k.1 < m then Pi.basisFun ℚ_[l] (Fin m) r ⟨k.1, h⟩ else 0) =
      Pi.basisFun ℚ_[l] (Fin 3) ⟨r.1, lt_of_lt_of_le r.2 hm⟩ k
    simp only [Pi.basisFun_apply, Pi.single_apply]
    by_cases hk : k.1 < m
    · simp only [hk, ↓reduceDIte]
      have heq : (⟨k.1, hk⟩ = r) ↔ (k = ⟨r.1, lt_of_lt_of_le r.2 hm⟩) := by
        simp [Fin.ext_iff, eq_comm]
      simp [heq]
    · simp only [hk, ↓reduceDIte]
      have hne : k ≠ ⟨r.1, lt_of_lt_of_le r.2 hm⟩ := fun h ↦ hk (h.symm ▸ r.2)
      simp [hne]
  have hrepr : ∀ (x : K ⊗[ℚ_[l]] (Fin m → ℚ_[l])) (k : Fin 3),
      b3.repr (ι x) k = if h : k.1 < m then bm.repr x ⟨k.1, h⟩ else 0 := by
    intro x k
    have hx : x = ∑ r : Fin m, bm.repr x r • bm r := (bm.sum_repr x).symm
    conv_lhs => rw [hx, map_sum]
    simp_rw [map_smul, hι_basis, map_sum, map_smul, b3.repr_self, Finset.sum_apply',
      Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k.1, hk⟩]
      · simp
      · intro r _ hr
        have hne : (⟨r.1, lt_of_lt_of_le r.2 hm⟩ : Fin 3) ≠ k := fun heq ↦
          hr (Fin.ext (congrArg (Fin.val (n := 3)) heq))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : (⟨r.1, lt_of_lt_of_le r.2 hm⟩ : Fin 3) ≠ k := fun heq ↦ hk (heq ▸ r.2)
      simp [hne]
  have hfil : Submodule.pullbackZFiltration
      ((ordPrefixEquiv l m hm).baseChange ℚ_[l] K _ _).toLinearMap
      (((padicOrdinaryThreeDimModule l).subobject (ordPrefixSubmodule l m) hS).filTau τ) =
      weightedTensorFiltration ℚ_[l] K (fun r : Fin m ↦ (r.1 : ℤ)) := by
    ext i x
    rw [Submodule.pullbackZFiltration_def, LabeledFilteredPhiModule.subobject_filTau,
      Submodule.pullbackZFiltration_def, Submodule.mem_comap, Submodule.mem_comap,
      ← LinearMap.comp_apply]
    change (((ordPrefixSubmodule l m).subtype.baseChange K).comp
        ((ordPrefixEquiv l m hm).toLinearMap.baseChange K)) x ∈
        (padicOrdinaryThreeDimModule l).filTau τ i ↔
      x ∈ weightedTensorFiltration ℚ_[l] K (fun r : Fin m ↦ (r.1 : ℤ)) i
    rw [← LinearMap.baseChange_comp]
    change ι x ∈ weightedTensorFiltration ℚ_[l] K ![0, 1, 2] i ↔
      x ∈ weightedTensorFiltration ℚ_[l] K (fun r : Fin m ↦ (r.1 : ℤ)) i
    rw [mem_weightedTensorFiltration_iff, mem_weightedTensorFiltration_iff]
    constructor
    · intro h r hr
      rcases r with ⟨rv, hrv⟩
      have hr3 : rv < 3 := lt_of_lt_of_le hrv hm
      have hk_ne : b3.repr (ι x) ⟨rv, hr3⟩ ≠ 0 := by
        rw [hrepr x]; simp only [hrv, ↓reduceDIte]; exact hr
      have hk := h ⟨rv, hr3⟩ hk_ne
      interval_cases rv <;> simpa using hk
    · intro h k hk
      rw [hrepr x k] at hk
      split_ifs at hk with hkm
      · have hle := h ⟨k.1, hkm⟩ hk
        rcases k with ⟨kv, hkv⟩
        interval_cases kv <;> simpa using hle
      · exact absurd rfl hk
  rw [← Submodule.hodgeEndpoint_pullback_linearEquiv
      ((ordPrefixEquiv l m hm).baseChange ℚ_[l] K _ _)
      (((padicOrdinaryThreeDimModule l).subobject (ordPrefixSubmodule l m) hS).filTau τ),
    hfil]
  have hr : Module.finrank K (K ⊗[ℚ_[l]] (Fin m → ℚ_[l])) = m := by
    rw [finrank_baseChange, Module.finrank_fin_fun]
  have hsorted : hodgeSlopesSorted (weightedTensorFiltration ℚ_[l] K (fun r : Fin m ↦ (r.1 : ℤ))) =
      ((fun r : Fin m ↦ (r.1 : ℤ)) ∘ (finCongr hr)) ∘
        Tuple.sort ((fun r : Fin m ↦ (r.1 : ℤ)) ∘ (finCongr hr)) :=
    hodgeSlopesSorted_eq_sort_of_isAdaptedZBasis_equiv
      (isAdaptedZBasis_weightedTensorFiltration ℚ_[l] K (fun r : Fin m ↦ (r.1 : ℤ))) (finCongr hr)
  have hsw : Monotone (fun r : Fin m ↦ (r.1 : ℤ)) := fun _ _ h ↦ Int.ofNat_le.mpr h
  have hmono : Monotone ((fun r : Fin m ↦ (r.1 : ℤ)) ∘ (finCongr hr)) := hsw.comp (fun _ _ h ↦ h)
  have hF_w := (isAdaptedZBasis_weightedTensorFiltration ℚ_[l] K
    (fun r : Fin m ↦ (r.1 : ℤ))).isExhaustiveSeparatedDecreasing
  rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono] at hsorted
  rw [← sum_hodgeSlopesSorted (hF := hF_w), hsorted]
  have hsum_eq : (∑ x, (((fun r : Fin m ↦ (r.1 : ℤ)) ∘ (finCongr hr)) ∘
      Equiv.refl _) x) = ∑ x, (fun r : Fin m ↦ (r.1 : ℤ)) (finCongr hr x) := rfl
  rw [hsum_eq]
  exact Equiv.sum_comp (finCongr hr) (fun r : Fin m ↦ (r.1 : ℤ))

private lemma ordPrefix_newtonEndpoint (l : ℕ) [hp : Fact l.Prime] (m : ℕ) (hm : m ≤ 3)
    (hS : (padicOrdinaryThreeDimModule l).IsPhiNStable (ordPrefixSubmodule l m))
    (hsigma : (Padic.addValuation (p := l)).IsSigmaInvariant (RingEquiv.refl ℚ_[l]).toRingHom) :
    ((padicOrdinaryThreeDimModule l).subobject (ordPrefixSubmodule l m) hS).frobenius.newtonEndpoint
      Padic.addValuation = ∑ r : Fin m, (r.1 : ℤ) := by
  let M' := (padicOrdinaryThreeDimModule l).subobject (ordPrefixSubmodule l m) hS
  let τ₀ := AlgHom.id ℚ_[l] ℚ_[l]
  let M₀ := M'.toFilteredPhiNModule τ₀
  have hdet_eq := PaperLib.FilteredPhiNModule.intVal_det_linearizedFrobenius M₀ 1 rfl hsigma
  let bm := (Pi.basisFun ℚ_[l] (Fin m)).map (ordPrefixEquiv l m hm)
  have hact : ∀ r : Fin m, (PaperLib.FilteredPhiNModule.linearizedFrobenius M₀ 1 rfl).toLinearMap
      (bm r) = ((l : ℚ_[l]) ^ r.1) • bm r := by
    intro r
    apply Subtype.ext
    change ((PaperLib.FilteredPhiNModule.linearizedFrobenius M₀ 1 rfl) (bm r) : Fin 3 → ℚ_[l]) =
      (((l : ℚ_[l]) ^ r.1) • bm r : Fin 3 → ℚ_[l])
    have h1 := toFilteredPhiNModule_linearizedFrobenius_apply M' τ₀ 1 rfl (bm r)
    have h2 := LabeledFilteredPhiModule.coe_subobject_linearizedFrobenius
      (padicOrdinaryThreeDimModule l) (ordPrefixSubmodule l m) hS 1 rfl (bm r)
    have h3 := LabeledFilteredPhiModule.linearizedFrobenius_apply
      (padicOrdinaryThreeDimModule l) 1 rfl (bm r : Fin 3 → ℚ_[l])
    rw [h1, h2, h3, LabeledFilteredPhiModule.semilinearPow_succ,
      LabeledFilteredPhiModule.semilinearPow_zero]
    funext k
    have hk_eq : (bm r : Fin 3 → ℚ_[l]) k = if k.1 = r.1 then 1 else 0 := by
      change (if h : k.1 < m then Pi.basisFun ℚ_[l] (Fin m) r ⟨k.1, h⟩ else 0) = _
      by_cases hkm : k.1 < m
      · simp only [hkm, ↓reduceDIte, Pi.basisFun_apply, Pi.single_apply, Fin.ext_iff]
      · simp only [hkm, ↓reduceDIte]
        have hne : k.1 ≠ r.1 := fun heq ↦ hkm (heq ▸ r.2)
        simp [hne]
    have hfr : ∀ v : Fin 3 → ℚ_[l],
        ((padicOrdinaryThreeDimModule l).frobenius v) k = (l : ℚ_[l]) ^ k.1 * v k := by
      intro v; rw [padicOrdinary_frobenius_apply]; fin_cases k <;> simp
    rw [Pi.smul_apply, smul_eq_mul, hfr, hk_eq]
    split_ifs with hkr
    · rw [hkr, mul_one]
    · simp
  have hmat : LinearMap.toMatrix bm bm
      (PaperLib.FilteredPhiNModule.linearizedFrobenius M₀ 1 rfl).toLinearMap =
      Matrix.diagonal (fun r : Fin m ↦ (l : ℚ_[l]) ^ r.1) := by
    refine Matrix.ext fun r s ↦ ?_
    rw [LinearMap.toMatrix_apply, hact s, map_smul, bm.repr_self, Finsupp.coe_smul,
      Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hrs : r = s <;> simp [hrs, eq_comm]
  have hdet : LinearMap.det
      (PaperLib.FilteredPhiNModule.linearizedFrobenius M₀ 1 rfl).toLinearMap =
      (l : ℚ_[l]) ^ (∑ r : Fin m, r.1) := by
    rw [← LinearMap.det_toMatrix bm, hmat, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  rw [hdet, Nat.cast_one, one_mul] at hdet_eq
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hval : Padic.addValuation (p := l) ((l : ℚ_[l]) ^ (∑ r : Fin m, r.1)) =
      (((∑ r : Fin m, r.1 : ℕ) : ℤ) : WithTop ℤ) := by
    rw [Padic.addValuation.apply (pow_ne_zero _ hl), Padic.valuation_pow (l : ℚ_[l]) _,
      Padic.valuation_p, mul_one]
  rw [← M'.toFilteredPhiNModule_frobenius τ₀]
  change M₀.newtonEndpoint Padic.addValuation = _
  rw [← hdet_eq, AddValuation.intVal_def, hval, WithTop.untopD_coe]
  simp

/-- `padicOrdinaryThreeDimModule l` is weakly admissible, flagged, and ordinary. -/
theorem isOrdinary_padicOrdinaryThreeDimModule (l : ℕ) [hp : Fact l.Prime] :
    (padicOrdinaryThreeDimModule l).IsWeaklyAdmissible Padic.addValuation ∧
      HasWeaklyAdmissibleFlagWithHodgeJumps (padicOrdinaryThreeDimModule l) Padic.addValuation ∧
        ∃ hsplit : (((padicOrdinaryThreeDimModule l).linearizedFrobenius 1
            rfl).toLinearMap.charpoly).Splits,
          IsOrdinaryLabeledFilteredPhiModule (padicOrdinaryThreeDimModule l) 1 rfl
            Padic.addValuation hsplit := by
  let M := padicOrdinaryThreeDimModule l
  let σ := RingEquiv.refl ℚ_[l]
  have hsigma : (Padic.addValuation (p := l)).IsSigmaInvariant σ.toRingHom :=
    (AddValuation.isSigmaInvariant_iff).mpr fun _ ↦ rfl
  have huniq : (Finset.univ : Finset (ℚ_[l] →ₐ[ℚ_[l]] ℚ_[l])) = {AlgHom.id ℚ_[l] ℚ_[l]} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ _, fun τ _ ↦ AlgHom.ext fun x ↦ τ.commutes x⟩
  have hcard : Fintype.card (ℚ_[l] →ₐ[ℚ_[l]] ℚ_[l]) = 1 := by
    change (Finset.univ : Finset (ℚ_[l] →ₐ[ℚ_[l]] ℚ_[l])).card = 1
    rw [huniq, Finset.card_singleton]
  have hvp : (0 : WithTop ℤ) ≤ Padic.addValuation (p := l) (l : ℚ_[l]) := by
    rw [Padic.addValuation.apply (Nat.cast_ne_zero.mpr hp.out.ne_zero), Padic.valuation_p]; decide
  let e3 : (ℚ_[l] × (ℚ_[l] × ℚ_[l])) ≃ₗ[ℚ_[l]] (Fin 3 → ℚ_[l]) :=
    { toFun x := ![x.1, x.2.1, x.2.2]
      invFun v := (v 0, (v 1, v 2))
      left_inv x := by rcases x with ⟨a, b, c⟩; rfl
      right_inv v := by funext i; fin_cases i <;> rfl
      map_add' x y := by funext i; fin_cases i <;> rfl
      map_smul' r x := by funext i; fin_cases i <;> rfl }
  have hWA : M.IsWeaklyAdmissible Padic.addValuation := by
    refine LabeledFilteredPhiModule.isWeaklyAdmissible_of_forall_tau M fun τ ↦ ?_
    let K := TauScalar τ.toRingHom
    let R0 := _root_.FilteredPhiNModule.rankOne l ℚ_[l] σ K (padicUnitL l ^ 0) 0
    let R1 := _root_.FilteredPhiNModule.rankOne l ℚ_[l] σ K (padicUnitL l ^ 1) 1
    let R2 := _root_.FilteredPhiNModule.rankOne l ℚ_[l] σ K (padicUnitL l ^ 2) 2
    have hR0 : R0.IsWeaklyAdmissible Padic.addValuation :=
      (_root_.FilteredPhiNModule.isWeaklyAdmissible_rankOne_iff l σ K _ 0 hsigma).mpr
        (padic_addValuation_unitL_pow l 0)
    have hR1 : R1.IsWeaklyAdmissible Padic.addValuation :=
      (_root_.FilteredPhiNModule.isWeaklyAdmissible_rankOne_iff l σ K _ 1 hsigma).mpr
        (padic_addValuation_unitL_pow l 1)
    have hR2 : R2.IsWeaklyAdmissible Padic.addValuation :=
      (_root_.FilteredPhiNModule.isWeaklyAdmissible_rankOne_iff l σ K _ 2 hsigma).mpr
        (padic_addValuation_unitL_pow l 2)
    have hR012 : (PaperLib.FilteredPhiNModule.directSum R0
        (PaperLib.FilteredPhiNModule.directSum R1 R2)).IsWeaklyAdmissible Padic.addValuation :=
      (PaperLib.FilteredPhiNModule.isWeaklyAdmissible_directSum_iff R0
        (PaperLib.FilteredPhiNModule.directSum R1 R2) hsigma).mpr
        ⟨hR0, (PaperLib.FilteredPhiNModule.isWeaklyAdmissible_directSum_iff R1 R2 hsigma).mpr
          ⟨hR1, hR2⟩⟩
    refine PaperLib.FilteredPhiNModule.isWeaklyAdmissible_of_equiv hsigma e3
      (fun x ↦ by
        rcases x with ⟨a, b, c⟩; funext i
        rw [LabeledFilteredPhiModule.toFilteredPhiNModule_frobenius]
        change (M.frobenius (e3 (a, (b, c)))) i =
          (e3 ((PaperLib.FilteredPhiNModule.directSum R0
            (PaperLib.FilteredPhiNModule.directSum R1 R2)).frobenius (a, (b, c)))) i
        rw [padicOrdinary_frobenius_apply, PaperLib.FilteredPhiNModule.directSum_frobenius_apply,
          PaperLib.FilteredPhiNModule.directSum_frobenius_apply]
        change (![a, (l : ℚ_[l]) * b, (l : ℚ_[l]) ^ 2 * c] : Fin 3 → ℚ_[l]) i =
          ![R0.frobenius a, R1.frobenius b, R2.frobenius c] i
        have h0 : R0.frobenius a = a := by
          change (_root_.FilteredPhiNModule.rankOneFrobenius σ (padicUnitL l ^ 0)) a = a
          rw [_root_.FilteredPhiNModule.rankOneFrobenius_apply]; simp [σ]
        have h1 : R1.frobenius b = (l : ℚ_[l]) * b := by
          change (_root_.FilteredPhiNModule.rankOneFrobenius σ (padicUnitL l ^ 1)) b =
            (l : ℚ_[l]) * b
          rw [_root_.FilteredPhiNModule.rankOneFrobenius_apply]; simp [padicUnitL, σ]
        have h2 : R2.frobenius c = (l : ℚ_[l]) ^ 2 * c := by
          change (_root_.FilteredPhiNModule.rankOneFrobenius σ (padicUnitL l ^ 2)) c =
            (l : ℚ_[l]) ^ 2 * c
          rw [_root_.FilteredPhiNModule.rankOneFrobenius_apply]; simp [padicUnitL, σ]
        rw [h0, h1, h2])
      (fun x ↦ by
        rw [LabeledFilteredPhiModule.toFilteredPhiNModule_monodromy,
          PaperLib.FilteredPhiNModule.directSum_monodromy_apply,
          PaperLib.FilteredPhiNModule.directSum_monodromy_apply]
        change (0 : Fin 3 → ℚ_[l]) = ![0, 0, 0]
        funext i; fin_cases i <;> rfl)
      ?_ hR012
    let b3 := (Pi.basisFun ℚ_[l] (Fin 3)).baseChange K
    let bProd := ((Pi.basisFun ℚ_[l] (Fin 3)).map e3.symm).baseChange K
    have hbProd : ∀ j : Fin 3, (e3.baseChange ℚ_[l] K _ _) (bProd j) = b3 j := by
      intro j; dsimp only [bProd, b3]
      rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply, Module.Basis.map_apply,
        LinearEquiv.baseChange_tmul, e3.apply_symm_apply]
    have hbProd0 : bProd 0 = (1 : K) ⊗ₜ[ℚ_[l]] (1, (0, 0)) := by
      dsimp only [bProd]; rw [Module.Basis.baseChange_apply, Module.Basis.map_apply]
      simp [e3, Pi.basisFun_apply]
    have hbProd1 : bProd 1 = (1 : K) ⊗ₜ[ℚ_[l]] (0, (1, 0)) := by
      dsimp only [bProd]; rw [Module.Basis.baseChange_apply, Module.Basis.map_apply]
      simp [e3, Pi.basisFun_apply]
    have hbProd2 : bProd 2 = (1 : K) ⊗ₜ[ℚ_[l]] (0, (0, 1)) := by
      dsimp only [bProd]; rw [Module.Basis.baseChange_apply, Module.Basis.map_apply]
      simp [e3, Pi.basisFun_apply]
    have h1_ne : ((1 : K) ⊗ₜ[ℚ_[l]] (1 : ℚ_[l])) ≠ 0 := by
      intro h0; have := congrArg (TensorProduct.rid ℚ_[l] K) h0; simp at this
    ext i x
    rw [Submodule.pullbackZFiltration_def, Submodule.mem_comap,
      LabeledFilteredPhiModule.toFilteredPhiNModule_filtration]
    change (e3.baseChange ℚ_[l] K _ _) x ∈ weightedTensorFiltration ℚ_[l] K ![0, 1, 2] i ↔
      x ∈ (PaperLib.FilteredPhiNModule.directSum R0
        (PaperLib.FilteredPhiNModule.directSum R1 R2)).filtration i
    let c0 := bProd.repr x 0; let c1 := bProd.repr x 1; let c2 := bProd.repr x 2
    have hx_decomp : x = c0 • bProd 0 + c1 • bProd 1 + c2 • bProd 2 := by
      conv_lhs => rw [← bProd.sum_repr x, Fin.sum_univ_three]
    have hex_repr : ∀ j : Fin 3, b3.repr ((e3.baseChange ℚ_[l] K _ _) x) j = bProd.repr x j := by
      intro j; simp only [hx_decomp, map_add, map_smul, hbProd 0, hbProd 1, hbProd 2, b3.repr_self]
      fin_cases j <;> simp [c0, c1, c2]
    rw [mem_weightedTensorFiltration_iff, PaperLib.FilteredPhiNModule.directSum_filtration,
      Submodule.pullbackZFiltration_def, Submodule.mem_comap, Submodule.mem_prod,
      PaperLib.FilteredPhiNModule.directSum_filtration, Submodule.pullbackZFiltration_def,
      Submodule.mem_comap, Submodule.mem_prod]
    simp only [LinearEquiv.coe_toLinearMap]
    have hpr1 : (TensorProduct.prodRight ℚ_[l] K K ℚ_[l] (ℚ_[l] × ℚ_[l]) x).1 =
        c0 • ((1 : K) ⊗ₜ[ℚ_[l]] (1 : ℚ_[l])) := by
      conv_lhs => rw [hx_decomp, hbProd0, hbProd1, hbProd2]
      simp [TensorProduct.prodRight_tmul, TensorProduct.smul_tmul']
    have hpr2 : (TensorProduct.prodRight ℚ_[l] K K ℚ_[l] ℚ_[l]
        (TensorProduct.prodRight ℚ_[l] K K ℚ_[l] (ℚ_[l] × ℚ_[l]) x).2) =
        (c1 • ((1 : K) ⊗ₜ[ℚ_[l]] (1 : ℚ_[l])), c2 • ((1 : K) ⊗ₜ[ℚ_[l]] (1 : ℚ_[l]))) := by
      conv_lhs => rw [hx_decomp, hbProd0, hbProd1, hbProd2]
      simp [TensorProduct.prodRight_tmul, TensorProduct.smul_tmul']
    rw [hpr1, hpr2]
    change (∀ j : Fin 3, b3.repr ((e3.baseChange ℚ_[l] K _ _) x) j ≠ 0 → i ≤ ![0, 1, 2] j) ↔
      c0 • ((1 : K) ⊗ₜ[ℚ_[l]] (1 : ℚ_[l])) ∈ Submodule.stepZFiltration K (K ⊗[ℚ_[l]] ℚ_[l]) 0 i ∧
      c1 • ((1 : K) ⊗ₜ[ℚ_[l]] (1 : ℚ_[l])) ∈ Submodule.stepZFiltration K (K ⊗[ℚ_[l]] ℚ_[l]) 1 i ∧
      c2 • ((1 : K) ⊗ₜ[ℚ_[l]] (1 : ℚ_[l])) ∈ Submodule.stepZFiltration K (K ⊗[ℚ_[l]] ℚ_[l]) 2 i
    have h0' : c0 • ((1 : K) ⊗ₜ[ℚ_[l]] (1 : ℚ_[l])) ∈
        Submodule.stepZFiltration K (K ⊗[ℚ_[l]] ℚ_[l]) 0 i ↔ (c0 ≠ 0 → i ≤ 0) := by
      rw [Submodule.stepZFiltration_apply]; split_ifs with hi <;> simp [hi, smul_eq_zero, h1_ne]
    have h1' : c1 • ((1 : K) ⊗ₜ[ℚ_[l]] (1 : ℚ_[l])) ∈
        Submodule.stepZFiltration K (K ⊗[ℚ_[l]] ℚ_[l]) 1 i ↔ (c1 ≠ 0 → i ≤ 1) := by
      rw [Submodule.stepZFiltration_apply]; split_ifs with hi <;> simp [hi, smul_eq_zero, h1_ne]
    have h2' : c2 • ((1 : K) ⊗ₜ[ℚ_[l]] (1 : ℚ_[l])) ∈
        Submodule.stepZFiltration K (K ⊗[ℚ_[l]] ℚ_[l]) 2 i ↔ (c2 ≠ 0 → i ≤ 2) := by
      rw [Submodule.stepZFiltration_apply]; split_ifs with hi <;> simp [hi, smul_eq_zero, h1_ne]
    rw [h0', h1', h2']; simp_rw [hex_repr]
    exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨ha, hb, hc⟩ j ↦ by fin_cases j <;> assumption⟩
  let U : Fin (Module.finrank ℚ_[l] (Fin 3 → ℚ_[l]) + 1) →
      Submodule ℚ_[l] (Fin 3 → ℚ_[l]) := fun j ↦ ordPrefixSubmodule l j.1
  have hU_stable : ∀ j, M.IsPhiNStable (U j) := by
    intro j; rw [LabeledFilteredPhiModule.isPhiNStable_iff]
    refine ⟨fun v hv k hk ↦ ?_, fun v _ k _ ↦ rfl⟩
    have hfv : M.frobenius v k = (l : ℚ_[l]) ^ k.1 * v k := by
      change ((padicOrdinaryThreeDimModule l).frobenius v) k = _
      rw [padicOrdinary_frobenius_apply]; fin_cases k <;> simp
    rw [hfv, hv k hk, mul_zero]
  have hU_flag : HasWeaklyAdmissibleFlagWithHodgeJumps M Padic.addValuation := by
    rw [hasWeaklyAdmissibleFlagWithHodgeJumps_iff]
    refine ⟨U, hU_stable, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext v
      simp only [U, ordPrefixSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        Nat.zero_le, forall_true_left, Submodule.mem_bot]
      exact ⟨fun h ↦ funext h, fun h ↦ by subst h; simp⟩
    · ext v
      have hlast : (Fin.last (Module.finrank ℚ_[l] (Fin 3 → ℚ_[l]))).1 = 3 := by simp
      simp only [U, ordPrefixSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, hlast, Submodule.mem_top, iff_true]
      intro k hk; omega
    · intro i j hij v hv k hk; exact hv k (le_trans hij hk)
    · intro j
      have hdim3 : Module.finrank ℚ_[l] (Fin 3 → ℚ_[l]) = 3 :=
        Module.finrank_fin_fun ℚ_[l] (n := 3)
      have hj : j.1 ≤ 3 := Nat.le_of_lt_succ (lt_of_lt_of_eq j.2 (congrArg (· + 1) hdim3))
      refine isWeaklyAdmissible_subobject_of_totalEndpoints_eq hsigma hWA (hU_stable j) ?_
      rw [LabeledFilteredPhiModule.totalHodgeEndpoint_def,
        LabeledFilteredPhiModule.totalNewtonEndpoint_def, hcard, Nat.cast_one, one_mul,
        ordPrefix_newtonEndpoint l j.1 hj (hU_stable j) hsigma, huniq, Finset.sum_singleton]
      exact ordPrefix_hodgeEndpoint l j.1 hj (hU_stable j) (AlgHom.id ℚ_[l] ℚ_[l])
    · intro j
      have hdim3 : Module.finrank ℚ_[l] (Fin 3 → ℚ_[l]) = 3 :=
        Module.finrank_fin_fun ℚ_[l] (n := 3)
      have h1 : j.castSucc.1 ≤ 3 := by
        rw [Fin.val_castSucc]
        exact Nat.le_of_lt (lt_of_lt_of_eq j.2 hdim3)
      have h2 : j.succ.1 ≤ 3 := by
        rw [Fin.val_succ]
        exact Nat.succ_le_of_lt (lt_of_lt_of_eq j.2 hdim3)
      rw [← (ordPrefixEquiv l j.succ.1 h2).finrank_eq,
        ← (ordPrefixEquiv l j.castSucc.1 h1).finrank_eq,
        Module.finrank_fin_fun ℚ_[l] (n := j.succ.1),
        Module.finrank_fin_fun ℚ_[l] (n := j.castSucc.1), Fin.val_succ, Fin.val_castSucc]
    · intro τ j
      have hdim3 : Module.finrank ℚ_[l] (Fin 3 → ℚ_[l]) = 3 :=
        Module.finrank_fin_fun ℚ_[l] (n := 3)
      have hj : j.1 ≤ 3 := Nat.le_of_lt_succ (lt_of_lt_of_eq j.2 (congrArg (· + 1) hdim3))
      rw [ordPrefix_hodgeEndpoint l j.1 hj (hU_stable j) τ]
      have hdim : Module.finrank ℚ_[l] ↥(U j) = j.1 := by
        rw [← (ordPrefixEquiv l j.1 hj).finrank_eq, Module.finrank_fin_fun ℚ_[l] (n := j.1)]
      rw [← Equiv.sum_comp (finCongr hdim) (fun r : Fin j.1 ↦ (r.1 : ℤ))]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [padicOrdinary_hodgeSlopes]
      rcases r with ⟨rv, hrv⟩
      have hr : rv < 3 := by omega
      interval_cases rv <;> rfl
  have hcp : (M.linearizedFrobenius 1 rfl).toLinearMap.charpoly =
      (Polynomial.X - Polynomial.C (1 : ℚ_[l])) *
        (Polynomial.X - Polynomial.C (l : ℚ_[l])) *
        (Polynomial.X - Polynomial.C ((l : ℚ_[l]) ^ 2)) := by
    have hlin : (M.linearizedFrobenius 1 rfl).toLinearMap =
        Matrix.toLin' (Matrix.diagonal ![1, (l : ℚ_[l]), (l : ℚ_[l]) ^ 2]) := by
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      have hv := LabeledFilteredPhiModule.linearizedFrobenius_apply M 1 rfl v
      rw [LinearEquiv.coe_coe, hv, LabeledFilteredPhiModule.semilinearPow_succ,
        LabeledFilteredPhiModule.semilinearPow_zero, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      change ((padicOrdinaryThreeDimModule l).frobenius v) i = _
      rw [padicOrdinary_frobenius_apply]
      fin_cases i <;> simp
    rw [hlin, Matrix.charpoly_toLin', Matrix.charpoly_diagonal, Fin.prod_univ_three]
    simp [mul_assoc]
  have hsplit : (M.linearizedFrobenius 1 rfl).toLinearMap.charpoly.Splits := by
    rw [hcp]
    exact Polynomial.Splits.mul
      (Polynomial.Splits.mul (Polynomial.Splits.X_sub_C _) (Polynomial.Splits.X_sub_C _))
      (Polynomial.Splits.X_sub_C _)
  exact ⟨hWA, hU_flag, hsplit,
    isOrdinaryLabeledFilteredPhiModule_of_hasWeaklyAdmissibleFlagWithHodgeJumps
      M 1 Nat.one_pos rfl hcard hsigma hvp hWA hsplit hU_flag⟩

/-- Monic integer cubic polynomial over `ℤ` whose reduction modulo `l` is an irreducible
cubic over `ZMod l`. -/
noncomputable def padicSupersingularCubic (l : ℕ) [Fact l.Prime] : ℤ[X] :=
  let q := Classical.choose (TauCeti.exists_monic_irreducible_natDegree_eq (ZMod l) 3 (by decide))
  Polynomial.C ((q.coeff 0).val : ℤ) + Polynomial.C ((q.coeff 1).val : ℤ) * Polynomial.X +
    Polynomial.C ((q.coeff 2).val : ℤ) * Polynomial.X ^ 2 + Polynomial.X ^ 3

/-- `padicSupersingularCubic l` is monic. -/
theorem monic_padicSupersingularCubic (l : ℕ) [Fact l.Prime] :
    (padicSupersingularCubic l).Monic := by
  dsimp only [padicSupersingularCubic]
  monicity!

/-- `padicSupersingularCubic l` has degree `3`. -/
theorem natDegree_padicSupersingularCubic (l : ℕ) [Fact l.Prime] :
    (padicSupersingularCubic l).natDegree = 3 := by
  dsimp only [padicSupersingularCubic]
  compute_degree!

/-- Reduction of `padicSupersingularCubic l` modulo `l` is irreducible over `ZMod l`. -/
theorem irreducible_map_padicSupersingularCubic_zmod (l : ℕ) [hp : Fact l.Prime] :
    Irreducible ((padicSupersingularCubic l).map (Int.castRingHom (ZMod l))) := by
  let q := Classical.choose (TauCeti.exists_monic_irreducible_natDegree_eq (ZMod l) 3 (by decide))
  have hq : q.Monic ∧ Irreducible q ∧ q.natDegree = 3 :=
    Classical.choose_spec (TauCeti.exists_monic_irreducible_natDegree_eq (ZMod l) 3 (by decide))
  have hmap : (padicSupersingularCubic l).map (Int.castRingHom (ZMod l)) = q := by
    rw [padicSupersingularCubic]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val]
    ext k
    rcases k with _ | _ | _ | _ | k
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]
      simp [q]
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]
      simp [q]
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]
      simp [q]
    · have h3 : q.coeff 3 = 1 := by rw [← hq.2.2]; exact hq.1.leadingCoeff
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow, h3]
      simp
    · have hlt : q.natDegree < k + 4 := by rw [hq.2.2]; omega
      have h0 : k + 4 ≠ 0 := by omega
      have h1 : k + 4 ≠ 1 := by omega
      have h2 : k + 4 ≠ 2 := by omega
      have h3 : k + 4 ≠ 3 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow, h0, h1, h2, h3, ↓reduceIte,
        add_zero]
  rw [hmap]
  exact hq.2.1

private lemma not_isRoot_map_padicSupersingularCubic_padic (l : ℕ) [hp : Fact l.Prime]
    (r : ℚ_[l]) :
    ((padicSupersingularCubic l).map (Int.castRingHom ℚ_[l])).eval r ≠ 0 := by
  intro heval
  let Q := padicSupersingularCubic l
  have hnorm_le : ‖r‖ ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hr0 : r ≠ 0 := by
      intro h0; subst h0; norm_num at hlt
    have hval_neg : r.valuation < 0 := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge ((Padic.norm_le_one_iff_val_nonneg r).mpr hge) hlt
    have hr2 : (2 : ℝ) ≤ ‖r‖ := by
      rw [Padic.norm_eq_zpow_neg_valuation hr0]
      have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hp.out.two_le
      have hexp : (1 : ℤ) ≤ -r.valuation := by omega
      calc (2 : ℝ) ≤ (l : ℝ) ^ (1 : ℤ) := by simpa using hl2
        _ ≤ (l : ℝ) ^ (-r.valuation) := zpow_le_zpow_right₀ (by linarith) hexp
    have hle_int : ∀ z : ℤ, ‖(z : ℚ_[l])‖ ≤ 1 := fun z ↦ (z : ℤ_[l]).2
    have hdegQ : (Q.map (Int.castRingHom ℚ_[l])).natDegree = 3 := by
      rw [(monic_padicSupersingularCubic l).natDegree_map, natDegree_padicSupersingularCubic]
    have hc3 : Q.coeff 3 = 1 := by
      rw [← natDegree_padicSupersingularCubic l]
      exact (monic_padicSupersingularCubic l).leadingCoeff
    have hc0 : (Q.map (Int.castRingHom ℚ_[l])).eval r =
        (((Q.coeff 0 : ℤ) : ℚ_[l]) + ((Q.coeff 1 : ℤ) : ℚ_[l]) * r +
          ((Q.coeff 2 : ℤ) : ℚ_[l]) * r ^ 2) + r ^ 3 := by
      rw [Polynomial.eval_eq_sum_range, hdegQ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Polynomial.coeff_map, Int.coe_castRingHom, pow_zero, mul_one, pow_one, hc3,
        Int.cast_one, one_mul]
    have heq : r ^ 3 = -(((Q.coeff 0 : ℤ) : ℚ_[l]) + ((Q.coeff 1 : ℤ) : ℚ_[l]) * r +
        ((Q.coeff 2 : ℤ) : ℚ_[l]) * r ^ 2) :=
      eq_neg_of_add_eq_zero_right (hc0 ▸ heval)
    have hbound : ‖r‖ ^ 3 ≤ 1 + ‖r‖ + ‖r‖ ^ 2 := by
      rw [← norm_pow, heq, norm_neg]
      have h1 : ‖((Q.coeff 0 : ℤ) : ℚ_[l]) + ((Q.coeff 1 : ℤ) : ℚ_[l]) * r +
          ((Q.coeff 2 : ℤ) : ℚ_[l]) * r ^ 2‖ ≤
          ‖((Q.coeff 0 : ℤ) : ℚ_[l])‖ + ‖((Q.coeff 1 : ℤ) : ℚ_[l]) * r‖ +
            ‖((Q.coeff 2 : ℤ) : ℚ_[l]) * r ^ 2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have h2 : ‖((Q.coeff 0 : ℤ) : ℚ_[l])‖ + ‖((Q.coeff 1 : ℤ) : ℚ_[l]) * r‖ +
          ‖((Q.coeff 2 : ℤ) : ℚ_[l]) * r ^ 2‖ ≤ 1 + ‖r‖ + ‖r‖ ^ 2 := by
        simp only [norm_mul, norm_pow]
        have ha := hle_int (Q.coeff 0)
        have hb := hle_int (Q.coeff 1)
        have hc := hle_int (Q.coeff 2)
        nlinarith [norm_nonneg r]
      exact h1.trans h2
    nlinarith
  let rInt : ℤ_[l] := ⟨r, hnorm_le⟩
  have heval_int : (Q.map (Int.castRingHom ℤ_[l])).eval rInt = 0 := by
    apply Subtype.ext
    change (algebraMap ℤ_[l] ℚ_[l])
        ((Q.map (Int.castRingHom ℤ_[l])).eval₂ (RingHom.id ℤ_[l]) rInt) = 0
    rw [Polynomial.hom_eval₂, RingHom.comp_id]
    have hmap : Int.castRingHom ℚ_[l] = (algebraMap ℤ_[l] ℚ_[l]).comp (Int.castRingHom ℤ_[l]) :=
      RingHom.ext fun z ↦ by simp
    rw [hmap, ← Polynomial.map_map, Polynomial.eval_map] at heval
    exact heval
  have heval_zmod : (Q.map (Int.castRingHom (ZMod l))).eval (PadicInt.toZMod rInt) = 0 := by
    have hcomp : Int.castRingHom (ZMod l) = PadicInt.toZMod.comp (Int.castRingHom ℤ_[l]) :=
      RingHom.ext fun z ↦ by simp
    rw [hcomp, ← Polynomial.map_map, Polynomial.eval_map]
    change (Q.map (Int.castRingHom ℤ_[l])).eval₂ (PadicInt.toZMod.comp (RingHom.id ℤ_[l]))
        (PadicInt.toZMod rInt) = 0
    rw [← Polynomial.hom_eval₂]
    change PadicInt.toZMod ((Q.map (Int.castRingHom ℤ_[l])).eval rInt) = 0
    rw [heval_int, map_zero]
  have hirr := irreducible_map_padicSupersingularCubic_zmod l
  have hdvd : Polynomial.X - Polynomial.C (PadicInt.toZMod rInt) ∣
      Q.map (Int.castRingHom (ZMod l)) :=
    Polynomial.dvd_iff_isRoot.mpr heval_zmod
  rcases hirr.dvd_iff.mp hdvd with hdeg1 | hdeg2
  · have := Polynomial.natDegree_eq_zero_of_isUnit hdeg1
    simp at this
  · have hdegQ : (Q.map (Int.castRingHom (ZMod l))).natDegree = 3 := by
      rw [(monic_padicSupersingularCubic l).natDegree_map, natDegree_padicSupersingularCubic]
    have hle := Polynomial.natDegree_le_of_dvd hdeg2.dvd (Polynomial.X_sub_C_ne_zero _)
    rw [hdegQ] at hle
    simp at hle

private lemma irreducible_cubic_of_no_root {K : Type*} [Field K] {f : K[X]}
    (hf_deg : f.natDegree = 3) (hf_root : ∀ r : K, f.eval r ≠ 0) :
    Irreducible f := by
  have hf_ne : f ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hf_deg; omega
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro g h hgh
  have hg0 : g ≠ 0 := fun h0 ↦ hf_ne (by simp [hgh, h0])
  have hh0 : h ≠ 0 := fun h0 ↦ hf_ne (by simp [hgh, h0])
  have hsum : g.natDegree + h.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hf_deg]
  by_cases hg1 : g.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg1]
    exact Polynomial.isUnit_C.mpr (Ne.isUnit fun h0 ↦
      hg0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg1, h0, map_zero]))
  · by_cases hh1 : h.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hh1]
      exact Polynomial.isUnit_C.mpr (Ne.isUnit fun h0 ↦
        hh0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hh1, h0, map_zero]))
    · have h1 : g.natDegree = 1 ∨ h.natDegree = 1 := by omega
      exfalso
      rcases h1 with hdeg1 | hdeg1
      · rcases Polynomial.exists_root_of_natDegree_eq_one hdeg1 with ⟨r, hr⟩
        exact hf_root r (by rw [hgh, Polynomial.eval_mul, hr, zero_mul])
      · rcases Polynomial.exists_root_of_natDegree_eq_one hdeg1 with ⟨r, hr⟩
        exact hf_root r (by rw [hgh, Polynomial.eval_mul, hr, mul_zero])

/-- `padicSupersingularCubic l` remains irreducible over `ℚ_[l]`. -/
theorem irreducible_map_padicSupersingularCubic_padic (l : ℕ) [Fact l.Prime] :
    Irreducible ((padicSupersingularCubic l).map (Int.castRingHom ℚ_[l])) :=
  irreducible_cubic_of_no_root
    (by rw [(monic_padicSupersingularCubic l).natDegree_map, natDegree_padicSupersingularCubic])
    (not_isRoot_map_padicSupersingularCubic_padic l)

private noncomputable def supersingularMatrix (l : ℕ) [Fact l.Prime] :
    Matrix (Fin 3) (Fin 3) ℚ_[l] :=
  (l : ℚ_[l]) • Matrix.companion 3 ((padicSupersingularCubic l).map (Int.castRingHom ℚ_[l]))

private lemma det_supersingularMatrix_ne_zero (l : ℕ) [hp : Fact l.Prime] :
    (supersingularMatrix l).det ≠ 0 := by
  let Ql := (padicSupersingularCubic l).map (Int.castRingHom ℚ_[l])
  have hirr := irreducible_map_padicSupersingularCubic_padic l
  have hc0 : Ql.coeff 0 ≠ 0 := by
    intro h0
    have hdvd : Polynomial.X ∣ Ql := Polynomial.X_dvd_iff.mpr h0
    rcases hirr.dvd_iff.mp hdvd with hX | hQ
    · exact Polynomial.not_isUnit_X hX
    · have hle := Polynomial.natDegree_le_of_dvd hQ.dvd Polynomial.X_ne_zero
      rw [(monic_padicSupersingularCubic l).natDegree_map,
        natDegree_padicSupersingularCubic] at hle
      simp at hle
  rw [supersingularMatrix, Matrix.det_smul, Fintype.card_fin, Matrix.det_companion]
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  exact mul_ne_zero (pow_ne_zero 3 hl) (mul_ne_zero (by norm_num) hc0)

/-- Explicit 3-dimensional weakly admissible but irreducible (non-ordinary) crystalline module
over `ℚ_[l]` with Frobenius `l • companion(padicSupersingularCubic l)` and Hodge slopes `(0, 1,
  2)`. -/
noncomputable def padicSupersingularThreeDimModule (l : ℕ) [hp : Fact l.Prime] :
    LabeledFilteredPhiModule l ℚ_[l] (RingEquiv.refl ℚ_[l]) ℚ_[l] ℚ_[l] (Fin 3 → ℚ_[l]) where
  frobenius :=
    let e := (Matrix.toLin' (supersingularMatrix l)).equivOfDetNeZero (by
      rw [← LinearMap.det_toMatrix (Pi.basisFun ℚ_[l] (Fin 3)),
        LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
      exact det_supersingularMatrix_ne_zero l)
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' r x := e.map_smul r x }
  monodromy := 0
  filTau τ := weightedTensorFiltration ℚ_[l] (TauScalar τ.toRingHom) ![0, 1, 2]
  monodromy_nilpotent := IsNilpotent.zero
  monodromy_frobenius _ := by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]
  filTau_esd τ :=
    (isAdaptedZBasis_weightedTensorFiltration ℚ_[l] (TauScalar τ.toRingHom)
      ![0, 1, 2]).isExhaustiveSeparatedDecreasing

private lemma padic_addValuation_coeff0_supersingular (l : ℕ) [hp : Fact l.Prime] :
    Padic.addValuation (p := l)
      (((padicSupersingularCubic l).map (Int.castRingHom ℚ_[l])).coeff 0) = 0 := by
  let q := Classical.choose (TauCeti.exists_monic_irreducible_natDegree_eq (ZMod l) 3 (by decide))
  have hq : q.Monic ∧ Irreducible q ∧ q.natDegree = 3 :=
    Classical.choose_spec (TauCeti.exists_monic_irreducible_natDegree_eq (ZMod l) 3 (by decide))
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h0
    have hdvd : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr h0
    rcases hq.2.1.dvd_iff.mp hdvd with hX | hQ
    · exact Polynomial.not_isUnit_X hX
    · have hle := Polynomial.natDegree_le_of_dvd hQ.dvd Polynomial.X_ne_zero
      rw [hq.2.2] at hle
      simp at hle
  let n0 : ℕ := (q.coeff 0).val
  have hn0_pos : 0 < n0 :=
    Nat.pos_of_ne_zero (fun h ↦ hq0 (by simpa [n0, ZMod.val_eq_zero] using h))
  have hn0_ne : (n0 : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hn0_pos.ne'
  have hc0_z : (padicSupersingularCubic l).coeff 0 = (n0 : ℤ) := by
    dsimp only [padicSupersingularCubic]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]
    simp [n0, q]
  have hc0_eq : ((padicSupersingularCubic l).map (Int.castRingHom ℚ_[l])).coeff 0 =
      (n0 : ℚ_[l]) := by
    rw [Polynomial.coeff_map, hc0_z]
    simp
  rw [hc0_eq, Padic.addValuation.apply hn0_ne]
  let x0 : ℤ_[l] := (n0 : ℤ_[l])
  have hval_nonneg : 0 ≤ (n0 : ℚ_[l]).valuation :=
    (Padic.norm_le_one_iff_val_nonneg _).mp x0.2
  have hval_not_pos : ¬ 1 ≤ (n0 : ℚ_[l]).valuation := by
    intro h1
    have hnorm : ‖x0‖ < 1 := by
      change ‖(n0 : ℚ_[l])‖ < 1
      rw [Padic.norm_eq_zpow_neg_valuation hn0_ne]
      exact zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by omega)
    have hdvd : (l : ℤ_[l]) ∣ x0 := (PadicInt.norm_lt_one_iff_dvd x0).mp hnorm
    have hzmod : PadicInt.toZMod x0 = 0 := by
      rcases hdvd with ⟨k, hk⟩
      rw [hk, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    have hq_zero : q.coeff 0 = 0 := by
      simpa [x0, n0, ZMod.natCast_zmod_val] using hzmod
    exact hq0 hq_zero
  have hval0 : (n0 : ℚ_[l]).valuation = 0 := by omega
  simp [hval0]

private lemma totalEndpoints_subsingleton {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)]
    {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    (hdim : Module.finrank K₀ D = 0)
    (M : LabeledFilteredPhiModule p K₀ σ E L D)
    {v : AddValuation K₀ (WithTop ℤ)} :
    M.totalHodgeEndpoint = 0 ∧ M.totalNewtonEndpoint v = 0 := by
  let _hsub : Subsingleton D := Module.finrank_zero_iff.mp hdim
  have hh : M.totalHodgeEndpoint = 0 := by
    rw [LabeledFilteredPhiModule.totalHodgeEndpoint_def]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    rw [← M.sum_hodgeSlopesAtTau τ]
    refine Finset.sum_eq_zero fun r _ ↦ absurd r.2 (by omega)
  have hn : M.frobenius.newtonEndpoint v = 0 := by
    rw [LinearEquiv.newtonEndpoint_def, Module.Basis.newtonEndpoint_def]
    have hdet : ((Module.finBasis K₀ D).semilinearToMatrix M.frobenius.toLinearMap).det = 1 := by
      let _hEmpty : IsEmpty (Fin (Module.finrank K₀ D)) := by rw [hdim]; exact Fin.isEmpty
      exact Matrix.det_isEmpty
    rw [hdet, AddValuation.intVal_one]
  refine ⟨hh, ?_⟩
  rw [LabeledFilteredPhiModule.totalNewtonEndpoint_def, hn, mul_zero]

private lemma totalEndpoints_subobject_top {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)]
    {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    (M : LabeledFilteredPhiModule p K₀ σ E L D)
    (hT : M.IsPhiNStable ⊤)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) :
    (M.subobject ⊤ hT).totalHodgeEndpoint = M.totalHodgeEndpoint ∧
      (M.subobject ⊤ hT).totalNewtonEndpoint v = M.totalNewtonEndpoint v := by
  have hh : (M.subobject ⊤ hT).totalHodgeEndpoint = M.totalHodgeEndpoint := by
    rw [LabeledFilteredPhiModule.totalHodgeEndpoint_def,
      LabeledFilteredPhiModule.totalHodgeEndpoint_def]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [LabeledFilteredPhiModule.subobject_filTau]
    have heq : (⊤ : Submodule K₀ D).subtype.baseChange (TauScalar τ.toRingHom) =
        ((Submodule.topEquiv : (⊤ : Submodule K₀ D) ≃ₗ[K₀] D).baseChange K₀
          (TauScalar τ.toRingHom) _ _).toLinearMap := by
      refine LinearMap.ext fun x ↦ ?_
      induction x using TensorProduct.inductionOn with
      | tmul _ _ => rfl
      | add _ _ hx hy => rw [map_add, map_add, hx, hy]
    rw [heq]
    exact Submodule.hodgeEndpoint_pullback_linearEquiv
      ((Submodule.topEquiv : (⊤ : Submodule K₀ D) ≃ₗ[K₀] D).baseChange K₀
        (TauScalar τ.toRingHom) _ _) (M.filTau τ)
  have hn : (M.subobject ⊤ hT).frobenius.newtonEndpoint v = M.frobenius.newtonEndpoint v :=
    (PaperLib.FilteredPhiNModule.newtonEndpoint_eq_of_equiv hv
      (Submodule.topEquiv : (⊤ : Submodule K₀ D) ≃ₗ[K₀] D)
      (M.subobject ⊤ hT).frobenius M.frobenius
      (fun x ↦ (M.coe_subobject_frobenius ⊤ hT x).symm)).symm
  refine ⟨hh, ?_⟩
  rw [LabeledFilteredPhiModule.totalNewtonEndpoint_def,
    LabeledFilteredPhiModule.totalNewtonEndpoint_def, hn]

private lemma padicSupersingular_linearizedFrobenius_eq (l : ℕ) [Fact l.Prime] :
    ((padicSupersingularThreeDimModule l).linearizedFrobenius 1 rfl).toLinearMap =
      Matrix.toLin' (supersingularMatrix l) := by
  refine LinearMap.ext fun v ↦ ?_
  have hv := LabeledFilteredPhiModule.linearizedFrobenius_apply
    (padicSupersingularThreeDimModule l) 1 rfl v
  change ((padicSupersingularThreeDimModule l).linearizedFrobenius 1 rfl v) = _
  rw [hv, LabeledFilteredPhiModule.semilinearPow_succ,
    LabeledFilteredPhiModule.semilinearPow_zero]
  rw [padicSupersingularThreeDimModule]
  rfl

private lemma padicSupersingular_charpoly_eq (l : ℕ) [Fact l.Prime] :
    ((padicSupersingularThreeDimModule l).linearizedFrobenius 1 rfl).toLinearMap.charpoly =
      ((padicSupersingularCubic l).map (Int.castRingHom ℚ_[l])).scaleRoots (l : ℚ_[l]) := by
  let Ql := (padicSupersingularCubic l).map (Int.castRingHom ℚ_[l])
  have hQl_monic : Ql.Monic := (monic_padicSupersingularCubic l).map _
  have hQl_nat : Ql.natDegree = 3 := by
    rw [(monic_padicSupersingularCubic l).natDegree_map, natDegree_padicSupersingularCubic]
  have hQl_deg : Ql.degree = (3 : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hQl_monic.ne_zero, hQl_nat]
  rw [padicSupersingular_linearizedFrobenius_eq, Matrix.charpoly_toLin', supersingularMatrix,
    Matrix.charpoly_smul, Matrix.charpoly_companion hQl_monic hQl_deg]

private lemma padicSupersingular_charpoly_eval_ne_zero (l : ℕ) [hp : Fact l.Prime] (r : ℚ_[l]) :
    ((padicSupersingularThreeDimModule l).linearizedFrobenius 1 rfl).toLinearMap.charpoly.eval r ≠
      0 := by
  intro hr
  let Ql := (padicSupersingularCubic l).map (Int.castRingHom ℚ_[l])
  have hQl_nat : Ql.natDegree = 3 := by
    rw [(monic_padicSupersingularCubic l).natDegree_map, natDegree_padicSupersingularCubic]
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [padicSupersingular_charpoly_eq] at hr
  have hscale : (Ql.scaleRoots (l : ℚ_[l])).eval r =
      (l : ℚ_[l]) ^ 3 * Ql.eval ((l : ℚ_[l])⁻¹ * r) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
      Polynomial.natDegree_scaleRoots, hQl_nat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi3 : i ≤ 3 := by rw [Finset.mem_range] at hi; omega
    rw [Polynomial.coeff_scaleRoots, hQl_nat, mul_pow]
    have hpow : (l : ℚ_[l]) ^ (3 - i) = (l : ℚ_[l]) ^ 3 * ((l : ℚ_[l])⁻¹) ^ i := by
      have h3 : (l : ℚ_[l]) ^ 3 = (l : ℚ_[l]) ^ (3 - i) * (l : ℚ_[l]) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hi3]
      rw [h3, mul_assoc, ← mul_pow, mul_inv_cancel₀ hl, one_pow, mul_one]
    rw [hpow]
    ring
  rw [hscale, mul_eq_zero, pow_eq_zero_iff (by decide)] at hr
  rcases hr with hl0 | hev
  · exact hl hl0
  · exact not_isRoot_map_padicSupersingularCubic_padic l ((l : ℚ_[l])⁻¹ * r) hev

private lemma padicSupersingular_charpoly_irreducible (l : ℕ) [Fact l.Prime] :
    Irreducible
      ((padicSupersingularThreeDimModule l).linearizedFrobenius 1 rfl).toLinearMap.charpoly := by
  refine irreducible_cubic_of_no_root ?_ (padicSupersingular_charpoly_eval_ne_zero l)
  rw [padicSupersingular_charpoly_eq, Polynomial.natDegree_scaleRoots,
    (monic_padicSupersingularCubic l).natDegree_map, natDegree_padicSupersingularCubic]

private lemma padicSupersingular_sub_bot_or_top (l : ℕ) [Fact l.Prime]
    (D' : Submodule ℚ_[l] (Fin 3 → ℚ_[l]))
    (hD' : (padicSupersingularThreeDimModule l).IsPhiNStable D') :
    D' = ⊥ ∨ D' = ⊤ := by
  let M := padicSupersingularThreeDimModule l
  let φ := (M.linearizedFrobenius 1 rfl).toLinearMap
  let fN := ((M.subobject D' hD').linearizedFrobenius 1 rfl).toLinearMap
  let fQ := ((M.quotient D' hD').linearizedFrobenius 1 rfl).toLinearMap
  have hmul : φ.charpoly = fN.charpoly * fQ.charpoly :=
    LinearMap.charpoly_eq_mul_of_exact Subtype.coe_injective (Submodule.mkQ_surjective D')
      (LinearMap.exact_subtype_mkQ D')
      (by
        refine LinearMap.ext fun ⟨x, hx⟩ ↦ ?_
        have hcoe := M.coe_subobject_linearizedFrobenius D' hD' 1 rfl ⟨x, hx⟩
        exact hcoe.symm)
      (by
        refine LinearMap.ext fun x ↦ ?_
        have h1 := LabeledFilteredPhiModule.linearizedFrobenius_apply M 1 rfl x
        have h2 := LabeledFilteredPhiModule.linearizedFrobenius_apply
          (M.quotient D' hD') 1 rfl (Submodule.Quotient.mk x)
        change Submodule.Quotient.mk ((M.linearizedFrobenius 1 rfl) x) =
          ((M.quotient D' hD').linearizedFrobenius 1 rfl) (Submodule.Quotient.mk x)
        rw [h1, h2, LabeledFilteredPhiModule.semilinearPow_succ,
          LabeledFilteredPhiModule.semilinearPow_zero,
          LabeledFilteredPhiModule.semilinearPow_succ,
          LabeledFilteredPhiModule.semilinearPow_zero,
          LabeledFilteredPhiModule.quotient_frobenius_mk])
  rcases (padicSupersingular_charpoly_irreducible l).isUnit_or_isUnit hmul with hN_unit | hQ_unit
  · left
    have hdeg0 : Module.finrank ℚ_[l] D' = 0 := by
      rw [← LinearMap.charpoly_natDegree fN]
      exact Polynomial.natDegree_eq_zero_of_isUnit hN_unit
    exact Submodule.finrank_eq_zero.mp hdeg0
  · right
    have hdeg0 : Module.finrank ℚ_[l] ((Fin 3 → ℚ_[l]) ⧸ D') = 0 := by
      rw [← LinearMap.charpoly_natDegree fQ]
      exact Polynomial.natDegree_eq_zero_of_isUnit hQ_unit
    have hsum := Submodule.finrank_quotient_add_finrank D'
    rw [hdeg0, zero_add, Module.finrank_fin_fun] at hsum
    exact Submodule.eq_top_of_finrank_eq (by rw [hsum, Module.finrank_fin_fun])

private lemma padicSupersingular_newtonSlopes (l : ℕ) [hp : Fact l.Prime] :
    (((padicSupersingularThreeDimModule l).linearizedFrobenius 1
        rfl).toLinearMap.charpoly.reverse.newtonSlopes
        (toRealAddValuation Padic.addValuation)) = Multiset.replicate 3 1 := by
  let M := padicSupersingularThreeDimModule l
  let Ql := (padicSupersingularCubic l).map (Int.castRingHom ℚ_[l])
  let φ := (M.linearizedFrobenius 1 rfl).toLinearMap
  have hQl_nat : Ql.natDegree = 3 := by
    rw [(monic_padicSupersingularCubic l).natDegree_map, natDegree_padicSupersingularCubic]
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hcp : φ.charpoly = Ql.scaleRoots (l : ℚ_[l]) := padicSupersingular_charpoly_eq l
  have hQl0_val := padic_addValuation_coeff0_supersingular l
  have hQl0_ne : Ql.coeff 0 ≠ 0 := fun h0 ↦ by
    rw [h0, (Padic.addValuation (p := l)).map_zero] at hQl0_val
    exact absurd hQl0_val WithTop.top_ne_zero
  have hcp0_ne : φ.charpoly.coeff 0 ≠ 0 := by
    rw [hcp, Polynomial.coeff_scaleRoots, hQl_nat]; exact mul_ne_zero hQl0_ne (pow_ne_zero 3 hl)
  have hcp_nat : φ.charpoly.natDegree = 3 := by rw [hcp, Polynomial.natDegree_scaleRoots, hQl_nat]
  have hcp_monic : φ.charpoly.Monic := LinearMap.charpoly_monic φ
  let frev := φ.charpoly.reverse
  have hrev0 : frev.coeff 0 = 1 := by
    have hlead := hcp_monic.leadingCoeff; rw [Polynomial.leadingCoeff, hcp_nat] at hlead
    dsimp only [frev]; rw [Polynomial.coeff_reverse, hcp_nat, Polynomial.revAt_zero, hlead]
  have hrev3 : frev.coeff 3 = φ.charpoly.coeff 0 := by
    dsimp only [frev]
    rw [Polynomial.coeff_reverse, hcp_nat, Polynomial.revAt_le (le_refl 3), Nat.sub_self]
  have hrev_nat : frev.natDegree = 3 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hrev3]; exact hcp0_ne))
    have hle : frev.natDegree ≤ φ.charpoly.natDegree := Polynomial.reverse_natDegree_le φ.charpoly
    omega
  have hrev_trail : frev.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hrev0]; exact one_ne_zero))
  have hrev_trail_coeff : frev.trailingCoeff = 1 := by
    rw [Polynomial.trailingCoeff_eq_coeff_zero (by rw [hrev0]; exact one_ne_zero), hrev0]
  have hrev_lead_coeff : frev.leadingCoeff = Ql.coeff 0 * (l : ℚ_[l]) ^ 3 := by
    rw [Polynomial.leadingCoeff, hrev_nat, hrev3, hcp, Polynomial.coeff_scaleRoots, hQl_nat]
  let vR := toRealAddValuation (Padic.addValuation (p := l))
  have hvR_top : ∀ x : ℚ_[l], vR x = ⊤ ↔ x = 0 := fun _ ↦ toRealAddValuation_eq_top_iff _
  have hv_l_pow : ∀ k : ℕ, Padic.addValuation (p :=
    l) ((l : ℚ_[l]) ^ k) = ((k : ℤ) : WithTop ℤ) := fun k ↦ by
    rw [Padic.addValuation.apply (pow_ne_zero k hl), Padic.valuation_pow (l : ℚ_[l]) k,
      Padic.valuation_p, mul_one]
  have hvR_tr_eq : vR frev.trailingCoeff = ((0 : ℝ) : WithTop ℝ) := by
    rw [hrev_trail_coeff, toRealAddValuation_apply, (Padic.addValuation (p := l)).map_one]
    change WithTop.map Int.cast ((0 : ℤ) : WithTop ℤ) = _; simp
  have hvR_ld_eq : vR frev.leadingCoeff = ((3 : ℝ) : WithTop ℝ) := by
    rw [hrev_lead_coeff, toRealAddValuation_apply, (Padic.addValuation (p := l)).map_mul,
      hQl0_val, zero_add, hv_l_pow 3]
    change WithTop.map Int.cast ((3 : ℤ) : WithTop ℤ) = _; simp
  have hmem : ∀ s ∈ frev.newtonSlopes vR, s = 1 := by
    refine (Polynomial.forall_mem_newtonSlopes_eq_iff
      (by rw [hvR_tr_eq]; exact WithTop.coe_ne_top)
      (by rw [hvR_ld_eq]; exact WithTop.coe_ne_top)).mpr ⟨?_, ?_⟩
    · rw [hvR_tr_eq, hvR_ld_eq, hrev_nat, hrev_trail]; simp
    · intro n
      rw [hvR_tr_eq, hrev_trail, WithTop.untop₀_coe, Nat.cast_zero, sub_zero, zero_add, one_mul]
      by_cases hn : n ≤ 3
      · have hcoeff : frev.coeff n = Ql.coeff (3 - n) * (l : ℚ_[l]) ^ n := by
          dsimp only [frev]
          rw [Polynomial.coeff_reverse, hcp_nat, Polynomial.revAt_le hn, hcp,
            Polynomial.coeff_scaleRoots, hQl_nat, Nat.sub_sub_self hn]
        have hq_coeff : ∃ z : ℤ, Ql.coeff (3 - n) = (z : ℚ_[l]) :=
          ⟨(padicSupersingularCubic l).coeff (3 - n), by simp [Ql]⟩
        rcases hq_coeff with ⟨z, hz⟩
        have hz_nonneg : (0 : WithTop ℤ) ≤ Padic.addValuation (p := l) (z : ℚ_[l]) := by
          by_cases hz0 : (z : ℚ_[l]) = 0
          · rw [hz0, (Padic.addValuation (p := l)).map_zero]; exact le_top
          · rw [Padic.addValuation.apply hz0, WithTop.coe_nonneg]
            exact (Padic.norm_le_one_iff_val_nonneg _).mp (z : ℤ_[l]).2
        rw [hcoeff, hz, toRealAddValuation_apply, (Padic.addValuation (p := l)).map_mul,
          hv_l_pow n]
        cases hzv : Padic.addValuation (p := l) (z : ℚ_[l]) with
        | top => rw [WithTop.top_add, WithTop.map_top]; exact le_top
        | coe k =>
          rw [hzv, WithTop.coe_nonneg] at hz_nonneg
          rw [← WithTop.coe_add, WithTop.map_coe, WithTop.coe_le_coe]
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hz_nonneg
          push_cast; linarith
      · have h0 : frev.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, (hvR_top 0).mpr rfl]; exact le_top
  have hcard_slopes : (frev.newtonSlopes vR).card = 3 := by
    rw [Polynomial.card_newtonSlopes frev vR (fun x hx ↦ (hvR_top x).mp hx), hrev_nat, hrev_trail]
  exact Multiset.eq_replicate.mpr ⟨hcard_slopes, hmem⟩

private lemma padicSupersingular_hodgeSlopes (l : ℕ) [Fact l.Prime]
    (r : Fin (Module.finrank ℚ_[l] (Fin 3 → ℚ_[l]))) :
    (padicSupersingularThreeDimModule l).hodgeSlopesAtTau (AlgHom.id ℚ_[l] ℚ_[l]) r =
      (![0, 1, 2] : Fin 3 → ℤ) (r.cast (Module.finrank_fin_fun ℚ_[l] (n := 3))) := by
  let τ := AlgHom.id ℚ_[l] ℚ_[l]
  have hr : Module.finrank (TauScalar τ.toRingHom)
      (TauScalar τ.toRingHom ⊗[ℚ_[l]] (Fin 3 → ℚ_[l])) = 3 := by
    rw [finrank_baseChange, Module.finrank_fin_fun]
  have hfil : (padicSupersingularThreeDimModule l).filTau τ =
      weightedTensorFiltration ℚ_[l] (TauScalar τ.toRingHom) ![0, 1, 2] := by
    rw [padicSupersingularThreeDimModule]
  have hsorted : hodgeSlopesSorted ((padicSupersingularThreeDimModule l).filTau τ) =
      ((![0, 1, 2] : Fin 3 → ℤ) ∘ (finCongr hr)) ∘
        Tuple.sort ((![0, 1, 2] : Fin 3 → ℤ) ∘ (finCongr hr)) := by
    rw [hfil]
    exact hodgeSlopesSorted_eq_sort_of_isAdaptedZBasis_equiv
      (isAdaptedZBasis_weightedTensorFiltration ℚ_[l] (TauScalar τ.toRingHom) ![0, 1, 2])
      (finCongr hr)
  have hmono : Monotone ((![0, 1, 2] : Fin 3 → ℤ) ∘ (finCongr hr)) := by
    have hsw : Monotone (![0, 1, 2] : Fin 3 → ℤ) := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    exact hsw.comp (fun _ _ h ↦ h)
  rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono] at hsorted
  rw [LabeledFilteredPhiModule.hodgeSlopesAtTau_def]
  have hcast := congrFun hsorted (r.cast (by rw [finrank_baseChange, Module.finrank_fin_fun]))
  dsimp only [τ, Function.comp_apply, Equiv.refl_apply, finCongr_apply] at hcast
  exact hcast.trans (congrArg (![0, 1, 2] : Fin 3 → ℤ) (Fin.ext rfl))

private lemma padicSupersingular_isWeaklyAdmissible (l : ℕ) [hp : Fact l.Prime] :
    (padicSupersingularThreeDimModule l).IsWeaklyAdmissible Padic.addValuation := by
  let M := padicSupersingularThreeDimModule l
  let Ql := (padicSupersingularCubic l).map (Int.castRingHom ℚ_[l])
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hsigma : (Padic.addValuation (p := l)).IsSigmaInvariant (RingEquiv.refl ℚ_[l]).toRingHom :=
    (AddValuation.isSigmaInvariant_iff).mpr fun _ ↦ rfl
  have huniq : (Finset.univ : Finset (ℚ_[l] →ₐ[ℚ_[l]] ℚ_[l])) = {AlgHom.id ℚ_[l] ℚ_[l]} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ _, fun τ _ ↦ AlgHom.ext fun x ↦ τ.commutes x⟩
  have hcard : Fintype.card (ℚ_[l] →ₐ[ℚ_[l]] ℚ_[l]) = 1 := by
    change (Finset.univ : Finset (ℚ_[l] →ₐ[ℚ_[l]] ℚ_[l])).card = 1
    rw [huniq, Finset.card_singleton]
  have hh : M.totalHodgeEndpoint = 3 := by
    rw [LabeledFilteredPhiModule.totalHodgeEndpoint_def, huniq, Finset.sum_singleton,
      ← M.sum_hodgeSlopesAtTau (AlgHom.id ℚ_[l] ℚ_[l]),
      ← Equiv.sum_comp (finCongr (Module.finrank_fin_fun ℚ_[l] (n := 3))).symm
        (M.hodgeSlopesAtTau (AlgHom.id ℚ_[l] ℚ_[l])), Fin.sum_univ_three]
    change M.hodgeSlopesAtTau (AlgHom.id ℚ_[l] ℚ_[l]) _ +
      M.hodgeSlopesAtTau (AlgHom.id ℚ_[l] ℚ_[l]) _ +
      M.hodgeSlopesAtTau (AlgHom.id ℚ_[l] ℚ_[l]) _ = 3
    rw [padicSupersingular_hodgeSlopes, padicSupersingular_hodgeSlopes,
      padicSupersingular_hodgeSlopes]
    norm_num
  have hn : M.totalNewtonEndpoint Padic.addValuation = 3 := by
    let M₀ := M.toFilteredPhiNModule (AlgHom.id ℚ_[l] ℚ_[l])
    have hdet_eq := PaperLib.FilteredPhiNModule.intVal_det_linearizedFrobenius M₀ 1 rfl hsigma
    have hdet : LinearMap.det
        (PaperLib.FilteredPhiNModule.linearizedFrobenius M₀ 1 rfl).toLinearMap =
        (l : ℚ_[l]) ^ 3 * (-1 : ℚ_[l]) ^ 3 * Ql.coeff 0 := by
      have hlin : (PaperLib.FilteredPhiNModule.linearizedFrobenius M₀ 1 rfl).toLinearMap =
          ((padicSupersingularThreeDimModule l).linearizedFrobenius 1 rfl).toLinearMap :=
        LinearMap.ext fun x ↦ toFilteredPhiNModule_linearizedFrobenius_apply M _ 1 rfl x
      rw [hlin, padicSupersingular_linearizedFrobenius_eq,
        ← LinearMap.det_toMatrix (Pi.basisFun ℚ_[l] (Fin 3)),
        LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin', supersingularMatrix,
        Matrix.det_smul, Fintype.card_fin, Matrix.det_companion, mul_assoc]
    rw [hdet, Nat.cast_one, one_mul] at hdet_eq
    have hv_l3 : Padic.addValuation (p := l) ((l : ℚ_[l]) ^ 3) = ((3 : ℤ) : WithTop ℤ) := by
      rw [Padic.addValuation.apply (pow_ne_zero 3 hl), Padic.valuation_pow (l : ℚ_[l]) 3,
        Padic.valuation_p, mul_one]; rfl
    have hv_det : Padic.addValuation (p := l)
        ((l : ℚ_[l]) ^ 3 * (-1 : ℚ_[l]) ^ 3 * Ql.coeff 0) = ((3 : ℤ) : WithTop ℤ) := by
      rw [(Padic.addValuation (p := l)).map_mul, (Padic.addValuation (p := l)).map_mul,
        hv_l3, padic_addValuation_coeff0_supersingular l, add_zero]
      have hm1 : Padic.addValuation (p := l) ((-1 : ℚ_[l]) ^ 3) = 0 := by
        rw [show (-1 : ℚ_[l]) ^ 3 = -1 by ring, (Padic.addValuation (p := l)).map_neg,
          (Padic.addValuation (p := l)).map_one]
      rw [hm1, add_zero]
    have hne : M.frobenius.newtonEndpoint Padic.addValuation = 3 := by
      rw [← M.toFilteredPhiNModule_frobenius (AlgHom.id ℚ_[l] ℚ_[l])]
      change M₀.newtonEndpoint Padic.addValuation = 3
      rw [← hdet_eq, AddValuation.intVal_def, hv_det, WithTop.untopD_coe]
    rw [LabeledFilteredPhiModule.totalNewtonEndpoint_def, hcard, Nat.cast_one, one_mul, hne]
  rw [LabeledFilteredPhiModule.isWeaklyAdmissible_iff]
  refine ⟨hh.trans hn.symm, fun D' hD' ↦ ?_⟩
  rcases padicSupersingular_sub_bot_or_top l D' hD' with rfl | rfl
  · rcases totalEndpoints_subsingleton (by simp) (M.subobject ⊥ hD') with ⟨h0, h1⟩; rw [h0, h1]
  · rcases totalEndpoints_subobject_top M hD' hsigma with ⟨h0, h1⟩; rw [h0, h1, hh, hn]

/-- `padicSupersingularThreeDimModule l` is weakly admissible, irreducible, and non-ordinary. -/
theorem isWeaklyAdmissible_and_irreducible_padicSupersingularThreeDimModule
    (l : ℕ) [Fact l.Prime] :
    (padicSupersingularThreeDimModule l).IsWeaklyAdmissible Padic.addValuation ∧
      Irreducible (((padicSupersingularThreeDimModule l).linearizedFrobenius 1
        rfl).toLinearMap.charpoly) ∧
      ¬ (((padicSupersingularThreeDimModule l).linearizedFrobenius 1
        rfl).toLinearMap.charpoly).Splits ∧
      ¬ HasWeaklyAdmissibleFlag (padicSupersingularThreeDimModule l) Padic.addValuation ∧
      (((padicSupersingularThreeDimModule l).linearizedFrobenius 1
        rfl).toLinearMap.charpoly.reverse.newtonSlopes
        (toRealAddValuation Padic.addValuation)) = Multiset.replicate 3 1 := by
  have hirr := padicSupersingular_charpoly_irreducible l
  have hno_split : ¬ ((padicSupersingularThreeDimModule l).linearizedFrobenius 1
      rfl).toLinearMap.charpoly.Splits := by
    intro hs; have hc := Polynomial.Splits.natDegree_eq_card_roots hs
    rw [padicSupersingular_charpoly_eq, Polynomial.natDegree_scaleRoots,
      (monic_padicSupersingularCubic l).natDegree_map, natDegree_padicSupersingularCubic,
      ← padicSupersingular_charpoly_eq] at hc
    have hpos : 0 < ((padicSupersingularThreeDimModule l).linearizedFrobenius 1
        rfl).toLinearMap.charpoly.roots.card := by rw [← hc]; decide
    obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    exact padicSupersingular_charpoly_eval_ne_zero l r (Polynomial.mem_roots'.mp hr).2
  have hno_flag : ¬ HasWeaklyAdmissibleFlag (padicSupersingularThreeDimModule l)
      Padic.addValuation := by
    intro hf; rw [hasWeaklyAdmissibleFlag_iff] at hf
    rcases hf with ⟨U, hU, h0, _, _, _, hstep⟩
    have h1 := hstep ⟨0, by rw [Module.finrank_fin_fun]; decide⟩
    have h0' : U (⟨0, by rw [Module.finrank_fin_fun]; decide⟩ :
        Fin (Module.finrank ℚ_[l] (Fin 3 → ℚ_[l]))).castSucc = ⊥ := h0
    have hU1 : U (⟨0, by rw [Module.finrank_fin_fun]; decide⟩ :
        Fin (Module.finrank ℚ_[l] (Fin 3 → ℚ_[l]))).succ =
        U ⟨1, by rw [Module.finrank_fin_fun]; decide⟩ := congrArg U (Fin.ext rfl)
    rw [h0', hU1, finrank_bot, zero_add] at h1
    rcases padicSupersingular_sub_bot_or_top l
        (U ⟨1, by rw [Module.finrank_fin_fun]; decide⟩) (hU _) with heq | heq
    · rw [heq, finrank_bot] at h1; omega
    · rw [heq, finrank_top, Module.finrank_fin_fun] at h1; omega
  exact ⟨padicSupersingular_isWeaklyAdmissible l, hirr, hno_split, hno_flag,
    padicSupersingular_newtonSlopes l⟩

end RankThreePadicWitnesses
end PaperLib.PadicHodge
