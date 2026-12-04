/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HodgeStructure.InfinitesimalHodgeTateCrystalline.WeakAdmissibilityClosure
public import PaperLib.NumberTheory.ShimuraVariety.PelStratification.KottwitzPolygon

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Labeled Filtered $(\varphi, N)$-Modules and Mazur's Newton-above-Hodge Inequality

Under standard Lean axioms, this module develops:
1. $E$-labeled filtered $(\varphi, N)$-modules `LabeledFilteredPhiModule` carrying a filtration
   `filTau τ` at every embedding `τ : K₀ →ₐ[E] L`, together with `toFilteredPhiNModule`,
   `IsPhiNStable`, `tateTwist`, `semilinearPow`, `linearizedFrobenius`, `subobject`, `quotient`,
   `hodgeSlopesAtTau`, `linearizedNewtonSlopes`, and `IsWeaklyAdmissible`.
2. **Mazur's Newton-above-Hodge inequality** (`mazur_inequality_of_split_slopes` and
   `isMazurAdmissible_avgHodgeSlopes_newtonSlopes`): for any weakly admissible labeled module whose
   linearized Frobenius $\Phi = \varphi^f$ splits over $K_0$, the average Hodge polygon lies on or
   below the linearized Newton polygon with matching endpoints.
3. Direct sums (`directSum`, `isWeaklyAdmissible_directSum_iff`) and concrete `ℚ_[p]` admissible and
   non-admissible labeled swap-module witnesses.

## Main declarations

* `PaperLib.FilteredPhiNModule.LabeledFilteredPhiModule`,
  `PaperLib.FilteredPhiNModule.LabeledFilteredPhiModule.toFilteredPhiNModule`,
  `PaperLib.FilteredPhiNModule.LabeledFilteredPhiModule.tateTwist`,
  `PaperLib.FilteredPhiNModule.LabeledFilteredPhiModule.subobject`,
  `PaperLib.FilteredPhiNModule.LabeledFilteredPhiModule.quotient`.
* `PaperLib.FilteredPhiNModule.LabeledFilteredPhiModule.linearizedFrobenius`,
  `PaperLib.FilteredPhiNModule.LabeledFilteredPhiModule.IsWeaklyAdmissible`,
  `PaperLib.FilteredPhiNModule.LabeledFilteredPhiModule.isWeaklyAdmissible_of_forall_tau`.
* `PaperLib.FilteredPhiNModule.LabeledFilteredPhiModule.mazur_inequality_of_split_slopes`,
  `LabeledFilteredPhiModule.isMazurAdmissible_avgHodgeSlopes_newtonSlopes`,
  `LabeledFilteredPhiModule.isWeaklyAdmissible_directSum_iff`.
* `PaperLib.FilteredPhiNModule.labeledSwapPadicModule`,
  `PaperLib.FilteredPhiNModule.isMazurAdmissible_labeledSwapPadicModule`,
  `PaperLib.FilteredPhiNModule.not_isWeaklyAdmissible_labeledShiftedSwapPadicModule`.

## References

* J.-M. Fontaine, *Représentations $\ell$-adiques potentiellement semi-stables*,
  Astérisque 223 (1994), 321–347.
* B. Mazur, *Frobenius and the Hodge filtration*, Bull. Amer. Math. Soc. 78 (1972), 653–667.
* N. M. Katz, *Slope filtration of $F$-crystals*, Astérisque 63 (1979), 113–164.
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220.

## Formalization notes

* All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped TensorProduct

namespace PaperLib.FilteredPhiNModule

open PaperLib.PadicHodge (TauScalar isExhaustiveSeparatedDecreasing_shift hodgeSlopesSorted
  monotone_hodgeSlopesSorted sum_hodgeSlopesSorted sum_hodgeSlopesSorted_le_hodgeEndpoint_comap)

open Submodule hiding map_top sum_mem mk_eq_zero
open Submodule renaming hodgeEndpoint_stepZFiltration → hEsZ,
  mem_comap → mCp, hodgeEndpoint_pullback_linearEquiv → hEpb,
  stepZFiltration_apply → sZFa, hodgeEndpoint → sHE

open LinearMap (baseChange_id rTensor_tmul lTensor_surjective mem_ker ker_eq_bot det_toMatrix
  charpoly_toMatrix inl inr inl_injective inr_injective charpoly_natDegree toMatrix_apply ker)

open LinearMap renaming baseChange_comp → bCcp, comp_apply → cAp, range → lRng, snd → lSnd,
  congr_fun → lCf, finrank_maxGenEigenspace_eq → fMge,
  toMatrix_directSum_collectedBasis_eq_blockDiagonal' → tMdB

open LinearEquiv renaming coe_toLinearMap → cLM
open Module (finrank finrank_baseChange finBasis)
open Finset (sum_le_sum mem_univ sum_mul sum_comm prod_eq_multiset_prod sum_eq_multiset_sum)
open Finset renaming sum_congr → sCg, mem_filter → mFl, mem_range → mRg,
  sum_sub_distrib → sSd, sum_add_distrib → sAd, sum_const → sCs, card_univ → cUv,
  sum_coe_sort → sCst

open Polynomial (IsRoot Splits)
open Polynomial renaming mem_roots → mRt, count_roots → cRt
open Function (Injective Exact Surjective)
open Multiset (count card_map sum_coe sort_eq mem_map mem_sort)
open Multiset renaming mem_toFinset → mTf
open Module.End renaming mem_maxGenEigenspace → mMge, det_eq_prod_roots_charpoly_of_splits → dEpR,
  independent_maxGenEigenspace → iMGE

open TauCeti (prefixSum prefixSum_zero prefixSum_succ prefixSum_eq_sum_castLE)
open _root_.FilteredPhiNModule renaming
  isWeaklyAdmissible_iff_isAcyclic_and_ffDeg_eq_zero → wAac,
  isWeaklyAdmissible_swapPadicModule → wAsw, swapPadicModule_filtration → swFl,
  subobject_filtration → sFl, subobject_frobenius → sFr,
  swapPadicModule → swapPM

private abbrev FMod := _root_.FilteredPhiNModule

private abbrev AVZ (K₀ : Type*) [DivisionRing K₀] := AddValuation K₀ (WithTop ℤ)

private abbrev SInv {K₀ : Type*} [DivisionRing K₀] (σ : K₀ ≃+* K₀) (v : AVZ K₀) :=
  v.IsSigmaInvariant σ.toRingHom

private lemma pba {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid W]
    [Module K W] (f : V →ₗ[K] W) (F : ℤ → Submodule K W) (i : ℤ) :
    pullbackZFiltration f F i = (F i).comap f := rfl

private lemma bcl {K₀ K A B : Type*} [Field K₀] [Field K] [Algebra K₀ K] [AddCommGroup A] [Module
    K₀ A] [AddCommGroup B] [Module K₀ B] (e : A ≃ₗ[K₀] B) : (e.baseChange K₀ K A B).toLinearMap =
    e.toLinearMap.baseChange K := rfl

private lemma cBc {K₀ K A B C : Type*} [Field K₀] [Field K] [Algebra K₀ K] [AddCommGroup A]
    [Module K₀ A] [AddCommGroup B] [Module K₀ B] [AddCommGroup C] [Module K₀ C] (f : A →ₗ[K₀] B)
    (g : B →ₗ[K₀] C) (h : A →ₗ[K₀] C) (hfg : g ∘ₗ f = h) (S : Submodule K (K ⊗[K₀] C)) :
    (S.comap (g.baseChange K)).comap (f.baseChange K) = S.comap (h.baseChange K) := by
  rw [← comap_comp, ← bCcp, hfg]

private lemma iBc {K₀ K E₁ E₂ : Type*} [Field K₀] [Field K] [Algebra K₀ K] [AddCommGroup E₁]
    [Module K₀ E₁] [AddCommGroup E₂] [Module K₀ E₂] {f : E₁ →ₗ[K₀] E₂} (hf : Injective f) :
    Injective (f.baseChange K) :=
  let ⟨r, hr⟩ := f.exists_leftInverse_of_injective (ker_eq_bot.mpr hf)
  Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun
    (by rw [← bCcp, hr, baseChange_id] : (r.baseChange K) ∘ₗ (f.baseChange K) = _) z

private lemma sum_fin_eq {α : Type*} [AddCommMonoid α] {m n : ℕ} (h : m = n) (f : Fin m → α) (g :
    Fin n → α) (hfg : ∀ i : Fin m, f i = g (i.cast h)) : ∑ i, f i = ∑ j, g j := by
  subst h; exact sCg rfl fun i _ ↦ hfg i

private lemma hEd {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀} {K : Type*} [Field K]
    [Algebra K₀ K] {D : Type*} [AddCommGroup D] [Module K₀ D] (M : FMod p K₀ σ K D) :
    M.hodgeEndpoint = sHE M.filtration := _root_.FilteredPhiNModule.hodgeEndpoint_def M

private lemma nEd {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀} {K : Type*} [Field K]
    [Algebra K₀ K] {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    (M : FMod p K₀ σ K D) (v : AVZ K₀) :
    M.newtonEndpoint v = M.frobenius.newtonEndpoint v :=
  _root_.FilteredPhiNModule.newtonEndpoint_def M v

private lemma ivP {K₀ : Type*} [Field K₀] (v : AVZ K₀) (s : Multiset K₀)
    (hs : ∀ x ∈ s, x ≠ 0) : v.intVal s.prod = (s.map v.intVal).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [v.intVal_one]
  | cons a t ih =>
    have ht : ∀ x ∈ t, x ≠ 0 := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      v.intVal_mul_of_ne_zero (hs a (Multiset.mem_cons_self a t))
        (Multiset.prod_ne_zero fun h0 ↦ ht 0 h0 rfl), ih ht]

private lemma cp0N {K₀ D : Type*} [Field K₀] [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    (Φ : D ≃ₗ[K₀] D) : Φ.toLinearMap.charpoly.coeff 0 ≠ 0 := by
  have hd := Matrix.det_eq_sign_charpoly_coeff
    (LinearMap.toMatrix (finBasis K₀ D) (finBasis K₀ D) Φ.toLinearMap)
  rw [det_toMatrix, charpoly_toMatrix, Fintype.card_fin] at hd
  have h0 : Φ.toLinearMap.charpoly.coeff 0 = (-1) ^ finrank K₀ D * Φ.toLinearMap.det := by
    rw [hd, ← mul_assoc, ← sq, ← pow_mul, mul_comm _ 2, pow_mul]; simp
  exact h0 ▸ mul_ne_zero (pow_ne_zero _ (by norm_num))
    (by rw [← LinearEquiv.coe_det]; exact Units.ne_zero _)

private abbrev nEq := @newtonEndpoint_eq_of_equiv

private abbrev dF₁ := @directSum_frobenius_inl

private abbrev dM₁ := @directSum_monodromy_inl

private abbrev ds_inl := @directSum_filtration_comap_inl

private abbrev ds_inr := @directSum_filtration_comap_inr

private abbrev ds_snd := @directSum_filtration_map_snd

open Module LinearMap Submodule

private abbrev MGE {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (f : Module.End R M)
    (μ : R) := Module.End.maxGenEigenspace f μ

/-- `E`-labeled filtered `(φ, N)`-module. -/
@[ext] structure LabeledFilteredPhiModule (p : ℕ) (K₀ : Type*) [Field K₀] (σ : K₀ ≃+* K₀)
    (E L : Type*) [Field E] [Field L] [Algebra E K₀] [Algebra E L] (D : Type*) [AddCommGroup D]
    [Module K₀ D] where
  /-- Frobenius semilinear equivalence on `D`. -/
  frobenius : D ≃ₛₗ[σ.toRingHom] D
  /-- Monodromy operator on `D`. -/
  monodromy : D →ₗ[K₀] D
  /-- Hodge filtration at embedding `τ`. -/
  filTau : ∀ τ : K₀ →ₐ[E] L, ℤ → Submodule (TauScalar τ.toRingHom) (TauScalar τ.toRingHom ⊗[K₀] D)
  /-- Nilpotency of the monodromy operator `N`. -/
  monodromy_nilpotent : IsNilpotent monodromy
  /-- Compatibility relation `N (φ x) = p • φ (N x)`. -/
  monodromy_frobenius : ∀ x : D, monodromy (frobenius x) = (p : K₀) • frobenius (monodromy x)
  /-- Exhaustiveness, separatedness, and antitonicity of `filTau τ`. -/
  filTau_esd : ∀ τ : K₀ →ₐ[E] L, IsExhaustiveSeparatedDecreasing (filTau τ)

private abbrev TS {K₀ L : Type*} [NonAssocSemiring K₀] [NonAssocSemiring L] (τ : K₀ →+* L) :=
    PadicHodge.TauScalar τ

namespace LabeledFilteredPhiModule

variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀} {E L : Type*} [Field E] [Field L]
  [Algebra E K₀] [Algebra E L]

private lemma pwC {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K₀ M₁] [AddCommGroup M₂] [Module K₀
    M₂] {σ' : K₀ →+* K₀} (g : M₁ →ₛₗ[σ'] M₂) (T₁ : M₁ →ₗ[K₀] M₁) (T₂ : M₂ →ₗ[K₀] M₂) (hc : ∀ z, T₂
    (g z) = g (T₁ z)) (μ : K₀) (k : ℕ) (z : M₁) : ((T₂ - (σ' μ) • 1) ^ k) (g z) = g (((T₁ - μ • 1)
    ^ k) z) := by
  induction k with | zero => simp | succ k ih =>
    simp only [pow_succ', Module.End.mul_eq_comp, cAp, ih, LinearMap.sub_apply,
      LinearMap.smul_apply,
      one_apply_eq_self]; rw [map_sub, g.map_smulₛₗ, hc]

private lemma tkF {α : Type*} (l : List α) (p : α → Bool) : ∀ k (hk : k ≤ l.length), (∀ i (hi : i
    < k), p (l[i]'(hi.trans_le hk)) = true) → (∀ i (hi : i < l.length), k ≤ i → p (l[i]'hi) =
    false) → l.take k = l.filter p
  | 0, _, _, h2 => (List.filter_eq_nil_iff.mpr fun _ h ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
      exact Bool.eq_false_iff.mp (h2 i hi (Nat.zero_le _))).symm
  | k + 1, hk, h1, h2 => by cases l with | nil => simp at hk | cons x xs =>
      have hx : p x = true := h1 0 (Nat.zero_lt_succ _)
      rw [List.take_succ_cons, List.filter_cons]; simp only [hx, ↓reduceIte]
      exact congrArg (x :: ·) (tkF xs p k (Nat.succ_le_succ_iff.mp hk) (fun i hi ↦ h1 (i + 1)
        (Nat.succ_lt_succ hi)) fun i hi hki ↦ h2 (i + 1) (Nat.succ_lt_succ hi) (by omega))

private lemma pD {n : ℕ} (f g : Fin n → ℚ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (h : ∀ i (hi : i < b), a ≤ i → f ⟨i, hi.trans_le hb⟩ ≤ g ⟨i, hi.trans_le hb⟩) :
    prefixSum b f - prefixSum a f ≤ prefixSum b g - prefixSum a g := by
  induction b, hab using Nat.le_induction with | base => simp | succ m ham ih =>
    rw [prefixSum_succ (by omega : m < n), prefixSum_succ (by omega : m < n)]
    linarith [ih (by omega) fun i hi ha ↦ h i (by omega) ha, h m (by omega) ham]

private lemma psB {n : ℕ} (μ ν : Fin n → ℚ) (hμ : Monotone μ) (hν : Monotone ν) (hn : prefixSum n
    μ ≤ prefixSum n ν) (hj : ∀ k : ℕ, 0 < k → (hkn : k < n) → ν ⟨k - 1, by omega⟩ < ν ⟨k, hkn⟩ →
    prefixSum k μ ≤ prefixSum k ν) : ∀ k ≤ n, prefixSum k μ ≤ prefixSum k ν := by
  classical intro k hk
  by_cases hk0 : k = 0; · subst hk0; simp [prefixSum_zero]
  by_cases hkn : k = n; · subst hkn; exact hn
  have hlt : k < n := lt_of_le_of_ne hk hkn
  by_cases hjk : ν ⟨k - 1, by omega⟩ < ν ⟨k, hlt⟩; · exact hj k (Nat.pos_of_ne_zero hk0) hlt hjk
  let A := (Finset.range (k + 1)).filter fun j ↦ prefixSum j μ ≤ prefixSum j ν
  let B := (Finset.range (n + 1)).filter fun j ↦ k < j ∧ prefixSum j μ ≤ prefixSum j ν
  have hA0 : 0 ∈ A := mFl.mpr ⟨mRg.mpr (by omega), by simp [prefixSum_zero]⟩
  have hBn : n ∈ B := mFl.mpr ⟨mRg.mpr (by omega), hlt, hn⟩
  let a := A.max' ⟨0, hA0⟩; let b := B.min' ⟨n, hBn⟩
  have ha : a < k + 1 ∧ prefixSum a μ ≤ prefixSum a ν := by
    simpa [A, mFl, mRg] using A.max'_mem ⟨0, hA0⟩
  have hb : b < n + 1 ∧ k < b ∧ prefixSum b μ ≤ prefixSum b ν := by
    simpa [B, mFl, mRg] using B.min'_mem ⟨n, hBn⟩
  have hνc (i : ℕ) (hai : a ≤ i) (hib : i < b) : ν ⟨i, by omega⟩ = ν ⟨a, by omega⟩ := by
    induction i, hai using Nat.le_induction with | base => rfl | succ i hai ih =>
      have hne : ¬ ν ⟨i, by omega⟩ < ν ⟨i + 1, by omega⟩ := fun h ↦ by
        have hp := hj (i + 1) (by omega) (by omega) h
        rcases le_or_gt (i + 1) k with hle | hgt
        · exact absurd (A.le_max' _ (mFl.mpr ⟨mRg.mpr (by omega), hp⟩)) (by omega)
        · exact absurd (B.min'_le _ (mFl.mpr ⟨mRg.mpr (by omega), hgt, hp⟩)) (by omega)
      exact (le_antisymm (hν (Fin.mk_le_mk.mpr (by omega))) (le_of_not_gt hne)).symm ▸ ih (by omega)
  rcases le_total (μ ⟨k, hlt⟩) (ν ⟨a, by omega⟩) with hle | hge
  · linarith [ha.2, pD μ ν (by omega) hlt.le fun i _ hai ↦ (hμ (Fin.mk_le_mk.mpr (by omega))).trans
      (hle.trans_eq (hνc i hai (by omega)).symm)]
  · linarith [hb.2.2,
    pD ν μ hb.2.1.le (by omega) fun i _ hki ↦ (hνc i (by omega) (by omega)).trans_le
      (hge.trans (hμ (Fin.mk_le_mk.mpr hki)))]

section Base

variable {D : Type*} [AddCommGroup D] [Module K₀ D] (M : LabeledFilteredPhiModule p K₀ σ E L D)

/-- Underlying module at `τ`. -/
def toFilteredPhiNModule (τ : K₀ →ₐ[E] L) : FilteredPhiNModule p K₀ σ (TauScalar τ.toRingHom) D :=
  { frobenius := M.frobenius, monodromy := M.monodromy, filtration := M.filTau τ,
    monodromy_nilpotent := M.monodromy_nilpotent, monodromy_frobenius := M.monodromy_frobenius,
    filtration_exhaustiveSeparatedDecreasing := M.filTau_esd τ }

@[simp, grind =] theorem toFilteredPhiNModule_frobenius (τ : K₀ →ₐ[E] L) : (M.toFilteredPhiNModule
    τ).frobenius = M.frobenius := by rw [toFilteredPhiNModule]

@[simp, grind =] theorem toFilteredPhiNModule_monodromy (τ : K₀ →ₐ[E] L) : (M.toFilteredPhiNModule
    τ).monodromy = M.monodromy := by rw [toFilteredPhiNModule]

@[simp, grind =] theorem toFilteredPhiNModule_filtration (τ : K₀ →ₐ[E] L) :
    (M.toFilteredPhiNModule τ).filtration = M.filTau τ := by rw [toFilteredPhiNModule]

private def tB : FMod p K₀ σ K₀ D :=
  { frobenius := M.frobenius, monodromy := M.monodromy,
    filtration := stepZFiltration K₀ (K₀ ⊗[K₀] D) 0, monodromy_nilpotent := M.monodromy_nilpotent,
    monodromy_frobenius := M.monodromy_frobenius,
    filtration_exhaustiveSeparatedDecreasing :=
      isExhaustiveSeparatedDecreasing_stepZFiltration 0 }

/-- `(φ, N)`-stability of `D' ≤ D`. -/
def IsPhiNStable (D' : Submodule K₀ D) : Prop := (∀ x ∈ D', M.frobenius x ∈ D') ∧ ∀ x ∈ D',
    M.monodromy x ∈ D'

/-- Unfolded definition of `LabeledFilteredPhiModule.IsPhiNStable`. -/
theorem isPhiNStable_def (D' : Submodule K₀ D) : M.IsPhiNStable D' = ((∀ x ∈ D', M.frobenius x ∈
    D') ∧ ∀ x ∈ D', M.monodromy x ∈ D') := by rw [IsPhiNStable]

/-- The whole space `⊤` is `(φ, N)`-stable. -/
theorem isPhiNStable_top : M.IsPhiNStable ⊤ := ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- The zero subspace `⊥` is `(φ, N)`-stable. -/
theorem isPhiNStable_bot : M.IsPhiNStable ⊥ :=
  ⟨fun _ h ↦ by rw [(mem_bot K₀).mp h, map_zero]; exact zero_mem _,
   fun _ h ↦ by rw [(mem_bot K₀).mp h, map_zero]; exact zero_mem _⟩

/-- Tate twist `M(k)`. -/
def tateTwist (hp : (p : K₀) ≠ 0) (k : ℤ) : LabeledFilteredPhiModule p K₀ σ E L D :=
  { frobenius := (PaperLib.FilteredPhiNModule.tateTwist M.tB hp k).frobenius,
    monodromy := M.monodromy,
    filTau τ i := M.filTau τ (i + k), monodromy_nilpotent := M.monodromy_nilpotent,
    monodromy_frobenius x := by
      have hm := (PaperLib.FilteredPhiNModule.tateTwist M.tB hp k).monodromy_frobenius x
      rw [PaperLib.FilteredPhiNModule.tateTwist_monodromy] at hm
      exact hm,
    filTau_esd τ := isExhaustiveSeparatedDecreasing_shift (M.filTau_esd τ) k }

@[simp, grind =] theorem tateTwist_frobenius_apply (hp : (p : K₀) ≠ 0) (k : ℤ) (x : D) :
    (M.tateTwist hp k).frobenius x = ((p : K₀) ^ (-k)) • M.frobenius x := by
  rw [tateTwist]; exact PaperLib.FilteredPhiNModule.tateTwist_frobenius_apply M.tB hp k x

@[simp, grind =] theorem tateTwist_monodromy (hp : (p : K₀) ≠ 0) (k : ℤ) : (M.tateTwist hp
    k).monodromy = M.monodromy := by rw [tateTwist]

@[simp, grind =] theorem tateTwist_filTau (hp : (p : K₀) ≠ 0) (k : ℤ) (τ : K₀ →ₐ[E] L) (i : ℤ) :
    (M.tateTwist hp k).filTau τ i = M.filTau τ (i + k) := by rw [tateTwist]

/-- Additivity of Tate twists: `M(k₁)(k₂) = M(k₁ + k₂)`. -/
theorem tateTwist_tateTwist (hp : (p : K₀) ≠ 0) (k₁ k₂ : ℤ) :
    (M.tateTwist hp k₁).tateTwist hp k₂ = M.tateTwist hp (k₁ + k₂) := by
  ext x <;> [ (simp only [tateTwist_frobenius_apply, smul_smul, ← zpow_add₀ hp]; congr 2; ring);
    rfl; simp [add_assoc, add_comm k₂ k₁]]

/-- $k$-th Frobenius iterate $\varphi^k$. -/
def semilinearPow (k : ℕ) : D ≃ₛₗ[(σ ^ k).toRingHom] D :=
  PaperLib.FilteredPhiNModule.semilinearPow M.tB k

@[simp, grind =] theorem semilinearPow_zero (x : D) : M.semilinearPow 0 x = x := by
  rw [semilinearPow]; exact PaperLib.FilteredPhiNModule.semilinearPow_zero M.tB x

@[simp, grind =] theorem semilinearPow_succ (k : ℕ) (x : D) : M.semilinearPow (k + 1) x =
    M.frobenius (M.semilinearPow k x) := by
  rw [semilinearPow]; exact PaperLib.FilteredPhiNModule.semilinearPow_succ M.tB k x

/-- Linearized Frobenius `Φ = φ^f`. -/
def linearizedFrobenius (f : ℕ) (hσ : σ ^ f = 1) : D ≃ₗ[K₀] D :=
  PaperLib.FilteredPhiNModule.linearizedFrobenius M.tB f hσ

/-- Unfolded definition of `LabeledFilteredPhiModule.linearizedFrobenius`. -/
theorem linearizedFrobenius_def (f : ℕ) (hσ : σ ^ f = 1) : ⇑(M.linearizedFrobenius f hσ) =
    ⇑(M.semilinearPow f) := by
  rw [linearizedFrobenius, semilinearPow]
  exact PaperLib.FilteredPhiNModule.linearizedFrobenius_def M.tB f hσ

@[simp, grind =] theorem linearizedFrobenius_apply (f : ℕ) (hσ : σ ^ f = 1) (x : D) :
    M.linearizedFrobenius f hσ x = M.semilinearPow f x := by rw [linearizedFrobenius_def]

/-- Frobenius commutes with `linearizedFrobenius`. -/
theorem frobenius_linearizedFrobenius (f : ℕ) (hσ : σ ^ f = 1) (x : D) : M.frobenius
    (M.linearizedFrobenius f hσ x) = M.linearizedFrobenius f hσ (M.frobenius x) := by
  exact PaperLib.FilteredPhiNModule.frobenius_linearizedFrobenius M.tB f hσ x

/-- Compatibility `N (Φ x) = p^f • Φ (N x)` for `Φ = φ^f`. -/
theorem monodromy_linearizedFrobenius (f : ℕ) (hσ : σ ^ f = 1) (x : D) : M.monodromy
    (M.linearizedFrobenius f hσ x) = ((p : K₀) ^ f) • M.linearizedFrobenius f hσ (M.monodromy x)
    := by
  simp only [linearizedFrobenius_apply]; exact Nat.rec (fun y ↦ by
    rw [semilinearPow_zero, semilinearPow_zero, pow_zero, one_smul]) (fun k ih y ↦ by
    rw [semilinearPow_succ, M.monodromy_frobenius, ih, M.frobenius.map_smulₛₗ, show σ.toRingHom
      ((p : K₀) ^ k) = (p : K₀) ^ k by simp, smul_smul, pow_succ', semilinearPow_succ]) f x

/-- Total Hodge endpoint `∑ τ, t_H(Fil_τ)`. -/
noncomputable def totalHodgeEndpoint [Fintype (K₀ →ₐ[E] L)] : ℤ := ∑ τ : K₀ →ₐ[E] L,
    sHE (M.filTau τ)

/-- Unfolded definition of `LabeledFilteredPhiModule.totalHodgeEndpoint`. -/
theorem totalHodgeEndpoint_def [Fintype (K₀ →ₐ[E] L)] : M.totalHodgeEndpoint = ∑ τ : K₀ →ₐ[E] L,
    sHE (M.filTau τ) := by rw [totalHodgeEndpoint]

end Base

/-- Equivalence characterization of `LabeledFilteredPhiModule.IsPhiNStable`. -/
@[grind =] theorem isPhiNStable_iff {D : Type*} [AddCommGroup D] [Module K₀ D] {M :
    LabeledFilteredPhiModule p K₀ σ E L D} {D' : Submodule K₀ D} : M.IsPhiNStable D' ↔ (∀ x ∈ D',
    M.frobenius x ∈ D') ∧ ∀ x ∈ D', M.monodromy x ∈ D' := Iff.rfl

section FinD

variable {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D] (M :
  LabeledFilteredPhiModule p K₀ σ E L D)

section WithSub

variable (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D')

/-- Subobject on `D'`. -/
noncomputable def subobject : LabeledFilteredPhiModule p K₀ σ E L ↥D' :=
  { frobenius := M.tB.restrictFrobenius D' hD', monodromy := (M.tB.subobject D' hD').monodromy,
    filTau τ := pullbackZFiltration (D'.subtype.baseChange (TS τ.toRingHom)) (M.filTau τ),
    monodromy_nilpotent := (M.tB.subobject D' hD').monodromy_nilpotent,
    monodromy_frobenius := (M.tB.subobject D' hD').monodromy_frobenius,
    filTau_esd τ := (M.filTau_esd τ).pullback_of_injective (iBc D'.injective_subtype) }

@[simp, grind =] theorem coe_subobject_frobenius (x : ↥D') : ((M.subobject D' hD').frobenius x :
    D) = M.frobenius x := by rw [subobject]; rfl

@[simp, grind =] theorem coe_subobject_monodromy (x : ↥D') : ((M.subobject D' hD').monodromy x :
    D) = M.monodromy x := by rw [subobject]; rfl

@[simp, grind =] theorem subobject_filTau (τ : K₀ →ₐ[E] L) : (M.subobject D' hD').filTau τ =
    pullbackZFiltration (D'.subtype.baseChange (TauScalar τ.toRingHom)) (M.filTau τ) := by
  rw [subobject]

/-- Quotient by `D'`. -/
noncomputable def quotient : LabeledFilteredPhiModule p K₀ σ E L (D ⧸ D') :=
  { frobenius := (M.tB.quotient D' hD').frobenius, monodromy := (M.tB.quotient D' hD').monodromy,
    filTau τ := pushforwardZFiltration (D'.mkQ.baseChange (TS τ.toRingHom)) (M.filTau τ),
    monodromy_nilpotent := (M.tB.quotient D' hD').monodromy_nilpotent,
    monodromy_frobenius := (M.tB.quotient D' hD').monodromy_frobenius,
    filTau_esd τ := (show pushforwardZFiltration (D'.mkQ.baseChange (TS τ.toRingHom)) (M.filTau τ)
      = ((M.toFilteredPhiNModule τ).quotient D' hD').filtration from
      ((M.toFilteredPhiNModule τ).quotient_filtration D' hD').symm) ▸
      ((M.toFilteredPhiNModule τ).quotient D' hD').filtration_exhaustiveSeparatedDecreasing }

@[simp, grind =] theorem quotient_frobenius_mk (x : D) : (M.quotient D' hD').frobenius
    (Submodule.Quotient.mk x) = Submodule.Quotient.mk (M.frobenius x) := by
  rw [quotient]; exact M.tB.quotient_frobenius_mk D' hD' x

@[simp, grind =] theorem quotient_monodromy_mk (x : D) : (M.quotient D' hD').monodromy
    (Submodule.Quotient.mk x) = Submodule.Quotient.mk (M.monodromy x) := by
  rw [quotient]; exact M.tB.quotient_monodromy_mk D' hD' x

@[simp, grind =] theorem quotient_filTau (τ : K₀ →ₐ[E] L) : (M.quotient D' hD').filTau τ =
    pushforwardZFiltration (D'.mkQ.baseChange (TauScalar τ.toRingHom)) (M.filTau τ) := by
  rw [quotient]

end WithSub

open LabeledFilteredPhiModule renaming subobject_filTau → soFt,
  toFilteredPhiNModule_filtration → tfFl, coe_subobject_frobenius → csFb,
  totalHodgeEndpoint_def → tHEd

/-- Coercion of `linearizedFrobenius` on a stable subobject. -/
theorem coe_subobject_linearizedFrobenius (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D') (f : ℕ)
    (hσ : σ ^ f = 1) (x : ↥D') : ((M.subobject D' hD').linearizedFrobenius f hσ x : D) =
    M.linearizedFrobenius f hσ x := by
  simp only [linearizedFrobenius_apply]
  exact Nat.rec (fun _ ↦ by rw [semilinearPow_zero, semilinearPow_zero])
    (fun k ih y ↦ by rw [semilinearPow_succ, semilinearPow_succ, csFb, ih]) f x

/-- Hodge slopes at `τ`. -/
noncomputable def hodgeSlopesAtTau (τ : K₀ →ₐ[E] L) : Fin (finrank K₀ D) → ℤ := fun r ↦
    hodgeSlopesSorted (M.filTau τ) (r.cast (finrank_baseChange (R := TS τ.toRingHom) (S := K₀) (M'
    := D)).symm)

/-- Unfolded definition of `LabeledFilteredPhiModule.hodgeSlopesAtTau`. -/
theorem hodgeSlopesAtTau_def (τ : K₀ →ₐ[E] L) : M.hodgeSlopesAtTau τ = fun r ↦ hodgeSlopesSorted
    (M.filTau τ) (r.cast (finrank_baseChange (R := TauScalar τ.toRingHom)
      (S := K₀) (M' := D)).symm) := funext fun _ ↦ by rw [hodgeSlopesAtTau]

/-- Monotonicity of `hodgeSlopesAtTau τ`. -/
theorem monotone_hodgeSlopesAtTau (τ : K₀ →ₐ[E] L) : Monotone (M.hodgeSlopesAtTau τ) :=
  fun _ _ h ↦ by simp only [hodgeSlopesAtTau_def]; exact monotone_hodgeSlopesSorted (M.filTau τ) h

/-- Sum of `hodgeSlopesAtTau τ` equals the Hodge endpoint of `filTau τ`. -/
theorem sum_hodgeSlopesAtTau (τ : K₀ →ₐ[E] L) : ∑ r : Fin (finrank K₀ D), M.hodgeSlopesAtTau τ r =
    sHE (M.filTau τ) := by
  rw [← sum_hodgeSlopesSorted (M.filTau_esd τ)]; simp only [hodgeSlopesAtTau_def]; exact
    sum_fin_eq (finrank_baseChange (R := TS τ.toRingHom) (S := K₀) (M' := D)).symm _ _ fun _ ↦ rfl

private noncomputable abbrev lf₀ (M : LabeledFilteredPhiModule p K₀ σ E L D) (f : ℕ) (hσ : σ ^ f =
    1) :=
    (M.linearizedFrobenius f hσ).toLinearMap

private lemma lNs (Φ : D ≃ₗ[K₀] D) (v : AVZ K₀) (f : ℕ) (hs : Φ.toLinearMap.charpoly.Splits) :
    ((Φ.toLinearMap.charpoly.roots.map fun α ↦ (v.intVal α : ℚ) / (f : ℚ)).sort (· ≤ ·)).length =
    finrank K₀ D := by
  rw [Multiset.length_sort, card_map, ← hs.natDegree_eq_card_roots, charpoly_natDegree]

/-- Sorted Newton slopes `v(α)/f`. -/
noncomputable def linearizedNewtonSlopes (f : ℕ) (hσ : σ ^ f = 1) (v : AddValuation K₀ (WithTop
    ℤ)) (hsplit : (M.linearizedFrobenius f hσ).toLinearMap.charpoly.Splits) : Fin (finrank K₀ D) →
    ℚ := fun r ↦ (((M.linearizedFrobenius f hσ).toLinearMap.charpoly.roots.map fun α ↦
  (v.intVal α : ℚ) / (f : ℚ)).sort (· ≤ ·))[r.1]'(by rw [lNs _ v f hsplit]; exact r.2)

/-- Unfolded definition of `LabeledFilteredPhiModule.linearizedNewtonSlopes`. -/
theorem linearizedNewtonSlopes_def (f : ℕ) (hσ : σ ^ f = 1) (v : AddValuation K₀ (WithTop ℤ))
    (hsplit : (M.linearizedFrobenius f hσ).toLinearMap.charpoly.Splits) :
    M.linearizedNewtonSlopes f hσ v hsplit = fun r ↦ (((M.linearizedFrobenius f
      hσ).toLinearMap.charpoly.roots.map fun α ↦ (v.intVal α : ℚ) / (f : ℚ)).sort (· ≤ ·))[r.1]'
      (by rw [Multiset.length_sort, card_map, ← hsplit.natDegree_eq_card_roots,
        charpoly_natDegree]; exact r.2) := funext fun _ ↦ by rw [linearizedNewtonSlopes]

/-- Monotonicity of `linearizedNewtonSlopes`. -/
theorem monotone_linearizedNewtonSlopes (f : ℕ) (hσ : σ ^ f = 1) (v : AddValuation K₀ (WithTop ℤ))
    (hsplit : (M.linearizedFrobenius f hσ).toLinearMap.charpoly.Splits) :
    Monotone (M.linearizedNewtonSlopes f hσ v hsplit) := fun i j hij ↦ by
  simp only [linearizedNewtonSlopes_def]; rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
  exact List.pairwise_iff_get.mp (Multiset.pairwise_sort _ (· ≤ ·))
    ⟨i.1, (lNs _ v f hsplit).symm ▸ i.2⟩ ⟨j.1, (lNs _ v f hsplit).symm ▸ j.2⟩ hlt

private lemma sGf {α : Type*} [AddCommMonoid α] (l : List α) {n : ℕ} (h : l.length = n) : (∑ r :
    Fin n, l[r.1]'(h ▸ r.2)) = l.sum := by
  subst h; rw [← List.sum_ofFn]; exact congrArg List.sum List.ofFn_getElem

private lemma rN0 {Φ : D ≃ₗ[K₀] D} {α : K₀} (h : α ∈ Φ.toLinearMap.charpoly.roots) : α ≠ 0 :=
  fun h0 ↦ cp0N Φ <| by rw [Polynomial.coeff_zero_eq_eval_zero, ← IsRoot, ← h0]; exact
    (mRt Φ.toLinearMap.charpoly_monic.ne_zero).mp h

/-- Sum of `linearizedNewtonSlopes` equals the Newton endpoint of `φ`. -/
theorem sum_linearizedNewtonSlopes (f : ℕ) (hf : 0 < f) (hσ : σ ^ f = 1) {v : AddValuation K₀
    (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) (hsplit : (M.linearizedFrobenius f
    hσ).toLinearMap.charpoly.Splits) : ∑ r : Fin (finrank K₀ D), M.linearizedNewtonSlopes f hσ v
    hsplit r = (M.frobenius.newtonEndpoint v : ℚ) := by
  let Φ := M.linearizedFrobenius f hσ; let s := Φ.toLinearMap.charpoly.roots.map fun α ↦ (v.intVal
    α : ℚ) / (f : ℚ)
  have h3 := ivP v Φ.toLinearMap.charpoly.roots fun _ h ↦ rN0 h; rw [← dEpR hsplit,
    show M.linearizedFrobenius f hσ = PaperLib.FilteredPhiNModule.linearizedFrobenius M.tB f hσ
      from rfl,
    intVal_det_linearizedFrobenius M.tB f hσ hv, nEd] at h3
  rw [show (∑ r : Fin (finrank K₀ D), M.linearizedNewtonSlopes f hσ v hsplit r) = s.sum from by
      simp only [linearizedNewtonSlopes_def]; rw [sGf (s.sort (· ≤ ·)) (lNs Φ v f hsplit),
        ← sum_coe, sort_eq],
    show s.sum = ((Φ.toLinearMap.charpoly.roots.map v.intVal).sum : ℚ) / (f : ℚ) from by
      simp only [s, div_eq_mul_inv, Multiset.sum_map_mul_right, Int.cast_multiset_sum,
        Multiset.map_map]; rfl, ← h3, show M.tB.frobenius = M.frobenius from rfl]
  push_cast; exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hf.ne')

private lemma neM [DecidableEq K₀] (f : ℕ) (hσ : σ ^ f = 1) {v : AVZ K₀} (hv : SInv σ v) (U :
    Finset K₀) (hUs : U ⊆ (lf₀ M f hσ).charpoly.roots.toFinset) (hU : M.IsPhiNStable (⨆ μ ∈ U, MGE
    (lf₀ M f hσ) μ)) : (f : ℤ) * ((M.subobject _ hU).frobenius.newtonEndpoint v) = ∑ μ ∈ U, (count
    μ (lf₀ M f hσ).charpoly.roots : ℤ) * v.intVal μ := by
  let Φ₀ := lf₀ M f hσ; let W := ⨆ μ ∈ U, MGE Φ₀ μ; let ΦW := lf₀ (M.subobject W hU) f hσ
  have hΦ := M.coe_subobject_linearizedFrobenius W hU f hσ; let A (μ : U) :=
    comap W.subtype (MGE Φ₀ μ.1)
  have hInt : DirectSum.IsInternal A :=
    DirectSum.isInternal_biSup_submodule_of_iSupIndep (U : Set K₀)
    ((iMGE Φ₀).comp Subtype.coe_injective)
  have hmap (μ : U) : Set.MapsTo ΦW (A μ) (A μ) := fun ⟨x, hx⟩ hmx ↦ by
    rw [SetLike.mem_coe, mCp, mMge] at hmx; obtain ⟨m, hm⟩ := hmx
    have hc := pwC Φ₀ Φ₀ Φ₀ (fun _ ↦ rfl) μ.1 m x
    rw [RingHom.id_apply, show x = W.subtype ⟨x, hx⟩ from rfl, hm, map_zero] at hc
    rw [SetLike.mem_coe, mCp, mMge]; exact ⟨m, by
      dsimp only [ΦW, lf₀]; rw [coe_subtype, cLM, hΦ ⟨x, hx⟩]; exact hc⟩
  have hdetW : ΦW.det = ∏ μ : U, (ΦW.restrict (hmap μ)).det := by
    let b (μ : U) := finBasis K₀ ↥(A μ); rw [← det_toMatrix (hInt.collectedBasis b) ΦW,
      tMdB hInt hInt b b hmap, Matrix.det_blockDiagonal']
    exact Finset.prod_congr rfl fun μ _ ↦ det_toMatrix (b μ) _
  have hblk (μ : U) : (ΦW.restrict (hmap μ)).det = μ.1 ^ (count μ.1 Φ₀.charpoly.roots) := by
    let T := ΦW.restrict (hmap μ); let g := W.subtype.comp (A μ).subtype
    have hcp := LinearMap.charpoly_eq_pow_of_isNilpotent_sub_smul T μ.1 ⟨finrank K₀ D, by
      ext ⟨⟨x, hx⟩, hmx⟩; simpa [RingHom.id_apply, g] using ((pwC g T Φ₀ (fun w ↦ (hΦ w.1).symm)
        μ.1 _ _).symm).trans (mem_ker.mp <| Module.End.mem_genEigenspace_nat.mp <|
        Module.End.maxGenEigenspace_eq_genEigenspace_finrank Φ₀ μ.1 ▸ hmx)⟩
    let eμ : ↥(A μ) ≃ₗ[K₀] ↥(MGE Φ₀ μ.1) := comapSubtypeEquivOfLe (le_biSup (fun ν ↦ MGE Φ₀ ν) μ.2)
    rw [dEpR (hcp ▸ (Splits.X_sub_C μ.1).pow _), hcp, Polynomial.roots_pow,
      Polynomial.roots_X_sub_C,
      Multiset.prod_nsmul, Multiset.prod_singleton, eμ.finrank_eq, fMge, cRt]
  have hr (μ : U) : μ.1 ≠ 0 := rN0 (mTf.mp (hUs μ.2))
  have hdet : (f : ℤ) * ((M.subobject W hU).frobenius.newtonEndpoint v) = v.intVal ΦW.det :=
    (intVal_det_linearizedFrobenius (M.subobject W hU).tB f hσ hv).symm
  rw [hdet, hdetW, prod_eq_multiset_prod,
    ivP v _ (fun _ h ↦ let ⟨μ, _, e⟩ := mem_map.mp h; e ▸ hblk μ ▸ pow_ne_zero _ (hr μ)),
    Multiset.map_map, ← sum_eq_multiset_sum]
  exact (sCg rfl fun μ _ ↦ by simp only [Function.comp_apply, hblk μ,
    v.intVal_pow_of_ne_zero (hr μ)]).trans
    (sCst U fun μ ↦ (count μ Φ₀.charpoly.roots : ℤ) * v.intVal μ)

private lemma stM [DecidableEq K₀] (f : ℕ) (hσ : σ ^ f = 1) {v : AVZ K₀} (hv : SInv σ v) (hvp : 0
    ≤ v (p : K₀)) (c : ℤ) : M.IsPhiNStable (⨆ μ ∈ ((lf₀ M f hσ).charpoly.roots.toFinset.filter fun
    μ ↦ v.intVal μ ≤ c), MGE (lf₀ M f hσ) μ) := by
  let Φ₀ := lf₀ M f hσ; let T := Φ₀.charpoly.roots.toFinset.filter fun μ ↦ v.intVal μ ≤ c
  let W := ⨆ μ ∈ T, MGE Φ₀ μ; have hnz := Φ₀.charpoly_monic.ne_zero
  have hcp : Φ₀.charpoly.map σ.toRingHom = Φ₀.charpoly := map_charpoly_linearizedFrobenius M.tB f hσ
  refine ⟨fun x hx ↦ (iSup₂_le fun μ hμ x hx ↦ ?_ : W ≤ W.comap M.frobenius.toLinearMap) hx, ?_⟩
  · obtain ⟨hr, hvc⟩ := mFl.mp hμ; rw [mMge] at hx; obtain ⟨m, hm⟩ := hx
    refine mCp.mpr (mem_iSup_of_mem (σ.toRingHom μ) (mem_iSup_of_mem (mFl.mpr ⟨mTf.mpr ((mRt
      hnz).mpr <| by rw [IsRoot, ← hcp, Polynomial.eval_map, Polynomial.eval₂_at_apply, ((mRt
        hnz).mp (mTf.mp hr)).eq_zero, map_zero]), by rw [hv.intVal_apply]; exact hvc⟩)
      ((mMge Φ₀ (σ.toRingHom μ) _).mpr ⟨m, (pwC M.frobenius.toLinearMap _ _ (fun z ↦
        (M.frobenius_linearizedFrobenius f hσ z).symm) μ m x).trans (by rw [hm, map_zero])⟩)))
  · by_cases hp0 : (p : K₀) = 0
    · intro x _; obtain ⟨y, rfl⟩ := M.frobenius.surjective x
      rw [M.monodromy_frobenius, hp0, zero_smul]; exact W.zero_mem
    · exact fun x hx ↦ (iSup₂_le fun μ hμ x hx ↦ by
        rw [mCp]; by_cases hNx : M.monodromy x = 0; · rw [hNx]; exact W.zero_mem
        let qinv := ((p : K₀) ^ f)⁻¹; obtain ⟨hr, hvc⟩ := mFl.mp hμ
        have hm' : M.monodromy x ∈ MGE Φ₀ (qinv * μ) := by
          rw [mMge] at hx; obtain ⟨m, hm⟩ := hx
          have hc (z : D) : Φ₀ (M.monodromy z) = M.monodromy ((qinv • Φ₀) z) := by
            dsimp only [Φ₀, lf₀]; rw [LinearMap.smul_apply, LinearMap.map_smul, cLM,
              M.monodromy_linearizedFrobenius f hσ z, smul_smul,
                inv_mul_cancel₀ (pow_ne_zero f hp0),
              one_smul]
          have hp := pwC (σ' := RingHom.id K₀) M.monodromy (qinv • Φ₀) Φ₀ hc (qinv * μ) m x
          rw [RingHom.id_apply, show qinv • Φ₀ - (qinv * μ) • (1 : D →ₗ[K₀] D) = qinv • (Φ₀ - μ •
            1) by rw [smul_sub, smul_smul], smul_pow, LinearMap.smul_apply, hm, smul_zero, map_zero]
            at hp; rw [mMge]; exact ⟨m, hp⟩
        have hpos : 0 < finrank K₀ ↥(MGE Φ₀ (qinv * μ)) := finrank_pos_iff.mpr ⟨⟨⟨M.monodromy x,
          hm'⟩, 0, fun h ↦ hNx (congrArg Subtype.val h)⟩⟩
        rw [fMge, Polynomial.rootMultiplicity_pos hnz] at hpos
        have hval : v.intVal (qinv * μ) ≤ c := by
          rw [v.intVal_mul_of_ne_zero (inv_ne_zero (pow_ne_zero f hp0)) (rN0 (mTf.mp hr)),
            v.intVal_inv, v.intVal_pow_of_ne_zero hp0]
          nlinarith [WithTop.coe_le_coe.mp (v.coe_intVal_of_ne_zero hp0 ▸ hvp)]
        exact mem_iSup_of_mem (qinv * μ) (mem_iSup_of_mem (mFl.mpr ⟨mTf.mpr ((mRt hnz).mpr hpos),
          hval⟩) hm') : W ≤ W.comap M.monodromy) hx

/-- Stability of generalized eigenspaces of `Φ = φ^f` up to valuation cutoff `c`. -/
theorem isPhiNStable_biSup_maxGenEigenspace_le [DecidableEq K₀] (f : ℕ) (hσ : σ ^ f = 1)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) (hvp : 0 ≤ v (p : K₀))
    (c : ℤ) : M.IsPhiNStable (⨆ μ ∈ (((M.linearizedFrobenius f
      hσ).toLinearMap.charpoly.roots.toFinset.filter fun μ ↦ v.intVal μ ≤ c)),
      Module.End.maxGenEigenspace (M.linearizedFrobenius f hσ).toLinearMap μ) :=
  M.stM f hσ hv hvp c

/-- Valuation-weighted Newton endpoint on generalized eigenspace spans of `Φ = φ^f`. -/
theorem intVal_newtonEndpoint_biSup_maxGenEigenspace [DecidableEq K₀] (f : ℕ) (hσ : σ ^ f = 1)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) (U : Finset K₀)
    (hUs : U ⊆ (M.linearizedFrobenius f hσ).toLinearMap.charpoly.roots.toFinset)
    (hU : M.IsPhiNStable (⨆ μ ∈ U,
      Module.End.maxGenEigenspace (M.linearizedFrobenius f hσ).toLinearMap μ)) :
    (f : ℤ) * ((M.subobject _ hU).frobenius.newtonEndpoint v) =
      ∑ μ ∈ U, (Multiset.count μ (M.linearizedFrobenius f hσ).toLinearMap.charpoly.roots : ℤ) *
        v.intVal μ :=
  M.neM f hσ hv U hUs hU

/-- Dimension of a finite sum of generalized eigenspaces of `Φ = φ^f`. -/
theorem finrank_biSup_maxGenEigenspace [DecidableEq K₀] (f : ℕ) (hσ : σ ^ f = 1) (U : Finset K₀) :
    finrank K₀ ↥(⨆ μ ∈ U,
      Module.End.maxGenEigenspace (M.linearizedFrobenius f hσ).toLinearMap μ) =
      ∑ μ ∈ U, Multiset.count μ (M.linearizedFrobenius f hσ).toLinearMap.charpoly.roots := by
  let Φ₀ := (M.linearizedFrobenius f hσ).toLinearMap
  have hind : iSupIndep fun μ : U ↦ MGE Φ₀ μ.1 := (iMGE Φ₀).comp Subtype.coe_injective
  rw [show (⨆ μ ∈ U, MGE Φ₀ μ) = ⨆ μ : U, MGE Φ₀ μ.1 from iSup_subtype',
    TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind, sCst U fun μ ↦ finrank K₀ ↥(MGE Φ₀ μ),
    sCg rfl fun μ _ ↦ (fMge _ _).trans (cRt _).symm]

section FintypeFin

variable [Fintype (K₀ →ₐ[E] L)]

/-- Total Newton endpoint `|Hom_E(K₀, L)| * t_N(φ)`. -/
noncomputable def totalNewtonEndpoint (v : AddValuation K₀ (WithTop ℤ)) : ℤ := (Fintype.card (K₀
    →ₐ[E] L) : ℤ) * M.frobenius.newtonEndpoint v

/-- Unfolded definition of `LabeledFilteredPhiModule.totalNewtonEndpoint`. -/
theorem totalNewtonEndpoint_def (v : AddValuation K₀ (WithTop ℤ)) : M.totalNewtonEndpoint v =
    (Fintype.card (K₀ →ₐ[E] L) : ℤ) * M.frobenius.newtonEndpoint v := by rw [totalNewtonEndpoint]

/-- Weak admissibility of labeled module. -/
def IsWeaklyAdmissible (v : AddValuation K₀ (WithTop ℤ)) : Prop := M.totalHodgeEndpoint =
    M.totalNewtonEndpoint v ∧ ∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'), (M.subobject D'
    hD').totalHodgeEndpoint ≤ (M.subobject D' hD').totalNewtonEndpoint v

/-- Unfolded definition of `LabeledFilteredPhiModule.IsWeaklyAdmissible`. -/
theorem isWeaklyAdmissible_def (v : AddValuation K₀ (WithTop ℤ)) : M.IsWeaklyAdmissible v =
    (M.totalHodgeEndpoint = M.totalNewtonEndpoint v ∧ ∀ (D' : Submodule K₀ D) (hD' :
    M.IsPhiNStable D'), (M.subobject D' hD').totalHodgeEndpoint ≤ (M.subobject D'
    hD').totalNewtonEndpoint v) := by rw [IsWeaklyAdmissible]

omit M in
/-- Equivalence characterization of `LabeledFilteredPhiModule.IsWeaklyAdmissible`. -/
@[grind =] theorem isWeaklyAdmissible_iff {M : LabeledFilteredPhiModule p K₀ σ E L D} {v :
    AddValuation K₀ (WithTop ℤ)} : M.IsWeaklyAdmissible v ↔ M.totalHodgeEndpoint =
    M.totalNewtonEndpoint v ∧ ∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'), (M.subobject D'
    hD').totalHodgeEndpoint ≤ (M.subobject D' hD').totalNewtonEndpoint v := Iff.rfl

open LabeledFilteredPhiModule renaming totalNewtonEndpoint_def → tNEd

/-- Fiberwise weak admissibility at every `τ` implies labeled weak admissibility. -/
theorem isWeaklyAdmissible_of_forall_tau {v : AddValuation K₀ (WithTop ℤ)} (h : ∀ τ : K₀ →ₐ[E] L,
    (M.toFilteredPhiNModule τ).IsWeaklyAdmissible v) : M.IsWeaklyAdmissible v := by
  refine ⟨?_, fun D' hD' ↦ ?_⟩ <;> simp only [tHEd, tNEd]
  · rw [sCg rfl fun τ _ ↦ by rw [← tfFl M τ, ← hEd,
      ← (h τ).1, nEd, toFilteredPhiNModule_frobenius], sCs, cUv, nsmul_eq_mul]
  · refine (sum_le_sum fun τ _ ↦ ?_).trans_eq (by rw [sCs, cUv, nsmul_eq_mul]); have hD'τ :
      (M.toFilteredPhiNModule τ).IsPhiNStable D' := isPhiNStable_iff.mp hD'; have hsub := (h τ).2
      D' hD'τ; have heq : (M.subobject D' hD').frobenius = (M.toFilteredPhiNModule
      τ).restrictFrobenius D' hD'τ := LinearEquiv.ext fun _ ↦ Subtype.ext rfl; rw [hEd,
      (M.toFilteredPhiNModule τ).subobject_filtration, tfFl, nEd, (M.toFilteredPhiNModule
      τ).subobject_frobenius, ← heq] at hsub; rwa [soFt]

/-- Shift formula for `totalNewtonEndpoint` under Tate twist. -/
theorem totalNewtonEndpoint_tateTwist {hp : (p : K₀) ≠ 0} (k : ℤ) {v : AddValuation K₀ (WithTop
    ℤ)} (hv : v (p : K₀) = (1 : ℤ)) : (M.tateTwist hp k).totalNewtonEndpoint v =
    M.totalNewtonEndpoint v - (Fintype.card (K₀ →ₐ[E] L) : ℤ) * (k * (finrank K₀ D : ℤ)) := by
  have h1 := newtonEndpoint_tateTwist M.tB (hp := hp) k hv; simp only [nEd] at h1; rw [tNEd, tNEd,
    show (M.tateTwist hp k).frobenius = (PaperLib.FilteredPhiNModule.tateTwist M.tB hp k).frobenius
      by rw [tateTwist], h1]
  change _ * (M.frobenius.newtonEndpoint v - k * (finrank K₀ D : ℤ)) = _; ring

/-- Shift formula for `totalHodgeEndpoint` under Tate twist. -/
theorem totalHodgeEndpoint_tateTwist (hp : (p : K₀) ≠ 0) (k : ℤ) : (M.tateTwist hp
    k).totalHodgeEndpoint = M.totalHodgeEndpoint - (Fintype.card (K₀ →ₐ[E] L) : ℤ) * (k * (finrank
    K₀ D : ℤ)) := by
  rw [tHEd, tHEd, sCg rfl fun τ _ ↦ by
    rw [show (M.tateTwist hp k).filTau τ = fun i ↦ M.filTau τ (i + k) from funext fun i ↦
      tateTwist_filTau M hp k τ i, hodgeEndpoint_shift (M.filTau_esd τ) k], sSd, sCs, cUv,
    nsmul_eq_mul]

/-- Invariance of labeled weak admissibility under Tate twist. -/
theorem isWeaklyAdmissible_tateTwist_iff {hp : (p : K₀) ≠ 0} (k : ℤ) {v : AddValuation K₀ (WithTop
    ℤ)} (hv : v (p : K₀) = (1 : ℤ)) : (M.tateTwist hp k).IsWeaklyAdmissible v ↔
    M.IsWeaklyAdmissible v := by
  have hs (D' : Submodule K₀ D) : (M.tateTwist hp k).IsPhiNStable D' ↔ M.IsPhiNStable D' :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ (by
      have hm := D'.smul_mem ((p : K₀) ^ k) (h1 x hx)
      rwa [tateTwist_frobenius_apply, smul_smul, ← zpow_add₀ hp, add_neg_cancel, zpow_zero,
        one_smul] at hm),
      h2⟩, fun ⟨h1,
        h2⟩ ↦ ⟨fun x hx ↦ (by rw [tateTwist_frobenius_apply]; exact D'.smul_mem _ (h1 x hx)), h2⟩⟩
  have hd (D' h1) : ((M.tateTwist hp k).subobject D' ((hs D').mpr h1)).totalHodgeEndpoint -
      ((M.tateTwist hp k).subobject D' ((hs D').mpr h1)).totalNewtonEndpoint v =
      (M.subobject D' h1).totalHodgeEndpoint - (M.subobject D' h1).totalNewtonEndpoint v := by
    rw [show (M.tateTwist hp k).subobject D' ((hs D').mpr h1) = (M.subobject D' h1).tateTwist hp k
      by ext x <;> [rw [csFb, tateTwist_frobenius_apply, tateTwist_frobenius_apply,
        Submodule.coe_smul, csFb]; rfl; simp only [soFt, pba, mCp, tateTwist_filTau]],
      totalHodgeEndpoint_tateTwist, totalNewtonEndpoint_tateTwist _ k hv]; ring
  rw [isWeaklyAdmissible_iff, isWeaklyAdmissible_iff, totalHodgeEndpoint_tateTwist,
    totalNewtonEndpoint_tateTwist M k hv]
  exact ⟨fun ⟨_, hle⟩ ↦ ⟨by omega, fun D' h1 ↦ by linarith [hle D' ((hs D').mpr h1), hd D' h1]⟩,
    fun ⟨_, hle⟩ ↦ ⟨by omega, fun D' h2 ↦ by
      linarith [hle D' ((hs D').mp h2), hd D' ((hs D').mp h2)]⟩⟩

/-- Averaged Hodge slopes `μ_r`. -/
noncomputable def avgHodgeSlopes : Fin (finrank K₀ D) → ℚ := fun r ↦ (∑ τ : K₀ →ₐ[E] L,
    (M.hodgeSlopesAtTau τ r : ℚ)) / (Fintype.card (K₀ →ₐ[E] L) : ℚ)

/-- Unfolded definition of `LabeledFilteredPhiModule.avgHodgeSlopes`. -/
theorem avgHodgeSlopes_def : M.avgHodgeSlopes = fun r ↦ (∑ τ : K₀ →ₐ[E] L, (M.hodgeSlopesAtTau τ r
    : ℚ)) / (Fintype.card (K₀ →ₐ[E] L) : ℚ) := funext fun _ ↦ by rw [avgHodgeSlopes]

/-- Monotonicity of `avgHodgeSlopes`. -/
theorem monotone_avgHodgeSlopes : Monotone M.avgHodgeSlopes := fun _ _ h ↦ by
  simp only [avgHodgeSlopes_def]; exact div_le_div_of_nonneg_right (sum_le_sum fun τ _ ↦
    Int.cast_le.mpr (M.monotone_hodgeSlopesAtTau τ h)) (Nat.cast_nonneg _)

/-- Sum of `avgHodgeSlopes` equals normalized `totalHodgeEndpoint`. -/
theorem sum_avgHodgeSlopes : ∑ r : Fin (finrank K₀ D), M.avgHodgeSlopes r = (M.totalHodgeEndpoint
    : ℚ) / (Fintype.card (K₀ →ₐ[E] L) : ℚ) := by
  simp only [avgHodgeSlopes_def, tHEd, div_eq_mul_inv, ← sum_mul]; rw [sum_comm]; congr 1;
    push_cast; exact sCg rfl fun τ _ ↦ by norm_cast; exact M.sum_hodgeSlopesAtTau τ

/-- Sum of lowest `dim D'` Hodge slopes across `τ` is bounded by `t_N^tot(D')`. -/
theorem mazur_inequality_of_stable_subspace {v : AddValuation K₀ (WithTop ℤ)} (hWA :
    M.IsWeaklyAdmissible v) (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D') : ∑ τ : K₀ →ₐ[E] L, ∑
    r : Fin (finrank K₀ D'), M.hodgeSlopesAtTau τ ⟨r.1, lt_of_lt_of_le r.2 (finrank_le D')⟩ ≤
    (M.subobject D' hD').totalNewtonEndpoint v := by
  refine (sum_le_sum fun τ _ ↦ ?_).trans (hWA.2 D' hD'); let Wτ := lRng
    (D'.subtype.baseChange (TS τ.toRingHom)); let eτ : (TS τ.toRingHom ⊗[K₀] ↥D') ≃ₗ[TS
    τ.toRingHom] Wτ := LinearEquiv.ofInjective _ (iBc D'.injective_subtype); have hdim : finrank
    (TS τ.toRingHom) Wτ = finrank K₀ ↥D' := eτ.symm.finrank_eq.trans finrank_baseChange
  have hfil : pullbackZFiltration eτ.toLinearMap (pullbackZFiltration Wτ.subtype (M.filTau τ)) =
      (M.subobject D' hD').filTau τ := by ext i z; simp [soFt, eτ]; rfl
  rw [← hfil]; erw [hEpb eτ]; refine le_trans (le_of_eq ?_)
    (sum_hodgeSlopesSorted_le_hodgeEndpoint_comap (M.filTau_esd τ) Wτ)
  exact sum_fin_eq hdim.symm _ _ fun _ ↦ by rw [hodgeSlopesAtTau_def]; rfl

/-- Averaged lowest `dim D'` Hodge slopes are bounded by `t_N(D')`. -/
theorem mazur_avg_inequality_of_stable_subspace {v : AddValuation K₀ (WithTop ℤ)} (hWA :
    M.IsWeaklyAdmissible v) (hc : 0 < Fintype.card (K₀ →ₐ[E] L)) (D' : Submodule K₀ D) (hD' :
    M.IsPhiNStable D') : ∑ r : Fin (finrank K₀ D'), M.avgHodgeSlopes ⟨r.1, lt_of_lt_of_le r.2
    (finrank_le D')⟩ ≤ ((M.subobject D' hD').frobenius.newtonEndpoint v : ℚ) := by
  have h1 := Int.cast_le (R := ℚ) |>.mpr (M.mazur_inequality_of_stable_subspace hWA D' hD'); rw
    [tNEd, Int.cast_mul, Int.cast_natCast] at h1; simp only [avgHodgeSlopes_def, div_eq_mul_inv, ←
    sum_mul]; rw [sum_comm, ← div_eq_mul_inv, div_le_iff₀ (Nat.cast_pos.mpr hc)]; simpa [mul_comm]
    using h1

private lemma lT (v : AVZ K₀) (hv : SInv σ v) :
    (M.subobject ⊤ M.isPhiNStable_top).totalHodgeEndpoint = M.totalHodgeEndpoint ∧
    (M.subobject ⊤ M.isPhiNStable_top).totalNewtonEndpoint v = M.totalNewtonEndpoint v :=
  ⟨sCg rfl fun τ _ ↦ soFt M ⊤ _ τ ▸ hEpb (topEquiv.baseChange K₀ (TS τ.toRingHom) _ _) _,
   by simp only [tNEd]; congr 1; exact (nEq hv topEquiv _ M.frobenius fun x ↦ by
     change M.frobenius x.1 = _; exact (csFb M ⊤ M.isPhiNStable_top x).symm).symm⟩

section WithSplit

variable (f : ℕ) (hf : 0 < f) (hσ : σ ^ f = 1) (hcard : Fintype.card (K₀ →ₐ[E] L) = f) {v :
  AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) (hvp : 0 ≤ v (p : K₀)) (hWA :
  M.IsWeaklyAdmissible v) (hsplit : (M.linearizedFrobenius f hσ).toLinearMap.charpoly.Splits)

include hf hcard hv hvp hWA

omit hvp in
private lemma sumEq : ∑ i, M.avgHodgeSlopes i = ∑ i, M.linearizedNewtonSlopes f hσ v hsplit i :=
    by
  rw [M.sum_avgHodgeSlopes, M.sum_linearizedNewtonSlopes f hf hσ hv hsplit, hWA.1, tNEd, hcard,
    Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hf.ne')]

/-- **Mazur's Newton-above-Hodge Inequality**. -/
theorem mazur_inequality_of_split_slopes : ∀ k ≤ finrank K₀ D, prefixSum k M.avgHodgeSlopes ≤
    prefixSum k (M.linearizedNewtonSlopes f hσ v hsplit) := by
  classical
  let Φ := M.linearizedFrobenius f hσ; let Φ₀ := Φ.toLinearMap; let ν :=
    M.linearizedNewtonSlopes f hσ v hsplit
  let hν := M.monotone_linearizedNewtonSlopes f hσ v hsplit; have hf0 : (0 : ℚ) < f :=
    Nat.cast_pos.mpr hf
  refine psB M.avgHodgeSlopes ν M.monotone_avgHodgeSlopes hν (by
    simpa only [prefixSum_eq_sum_castLE le_rfl, Fin.castLE_rfl, id_eq] using
      (M.sumEq f hf hσ hcard hv hWA hsplit).le) fun k hk0 hkn hjump ↦ ?_
  let rts := Φ₀.charpoly.roots; let g (α : K₀) : ℚ := (v.intVal α : ℚ) / f
  let s := rts.map g; let l := s.sort (· ≤ ·); have hlen := lNs Φ v f hsplit
  obtain ⟨α, _, hq_eq⟩ := mem_map.mp ((mem_sort (· ≤ ·)).mp (by
    change ν ⟨k - 1, by omega⟩ ∈ l; simp only [ν,
      linearizedNewtonSlopes_def]; exact List.getElem_mem _))
  let c := v.intVal α; let q : ℚ := (c : ℚ) / f; let rfilt := rts.filter fun μ ↦ v.intVal μ ≤ c
  let T := rts.toFinset.filter fun μ ↦ v.intVal μ ≤ c; let W := ⨆ μ ∈ T, MGE Φ₀ μ
  have hW := M.stM f hσ hv hvp c; have htk := List.length_take_of_le (hlen ▸ hkn.le)
  have hq : q = ν ⟨k - 1, by omega⟩ := hq_eq
  have htake : l.take k = l.filter fun x ↦ decide (x ≤ q) := tkF l _ k (hlen ▸ hkn.le)
    (fun i hi ↦ decide_eq_true (hq ▸ hν (Fin.mk_le_mk.mpr (by omega) : (⟨i, hi.trans hkn⟩ : Fin _) ≤
      ⟨k - 1, by omega⟩))) fun i hi hki ↦ decide_eq_false (not_le.mpr (lt_of_lt_of_le (hq ▸ hjump)
      (hν (Fin.mk_le_mk.mpr hki : (⟨k, hkn⟩ : Fin _) ≤ ⟨i, hlen ▸ hi⟩))))
  have hms : (l.take k : Multiset ℚ) = rfilt.map g := by
    rw [htake, ← Multiset.filter_coe (p :=
      (· ≤ q)) l, sort_eq s (· ≤ ·)]; change s.filter (· ≤ q) = _
    rw [Multiset.filter_map]; congr 1; ext μ
    simp only [rfilt, Function.comp_apply, g, q, div_le_div_iff_of_pos_right hf0, Int.cast_le]
  have hcnt (μ : K₀) (hμ : μ ∈ T) : count μ rfilt = count μ rts := by
    rw [Multiset.count_filter, ite_eq_left_iff.mpr fun h ↦ absurd (mFl.mp hμ).2 h]
  have hrT : rfilt.toFinset = T :=
    Multiset.toFinset_filter _ _; have hcard_W : finrank K₀ ↥W = k := by
    have hind : iSupIndep fun μ : T ↦ MGE Φ₀ μ.1 := (iMGE Φ₀).comp Subtype.coe_injective
    rw [show W = ⨆ μ : T, MGE Φ₀ μ.1 from iSup_subtype',
      TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep
      hind, sCst T (fun μ ↦ finrank K₀ ↥(MGE Φ₀ μ)),
        sCg rfl fun μ _ ↦ (fMge _ _).trans (cRt _).symm,
      ← hrT, ← sCg rfl fun μ hμ ↦ hcnt μ (hrT ▸ hμ), Multiset.toFinset_sum_count_eq,
        ← card_map g rfilt,
      ← hms, Multiset.coe_card, htk]
  have hsum_ν : prefixSum k ν = ((M.subobject W hW).frobenius.newtonEndpoint v : ℚ) := by
    have hsm : (rfilt.map g).sum = ((∑ μ ∈ T, (count μ rts : ℤ) * v.intVal μ : ℤ) : ℚ) / f := by
      rw [Finset.sum_multiset_map_count, hrT]; simp only [g, nsmul_eq_mul, div_eq_mul_inv,
        ← mul_assoc,
        ← sum_mul]; congr 1; push_cast; exact sCg rfl fun μ hμ ↦ by rw [hcnt μ hμ]
    rw [prefixSum_eq_sum_castLE hkn.le, ← show (l.take k).sum =
      ∑ j : Fin k, ν (Fin.castLE hkn.le j) from
      (sGf (l.take k) htk).symm.trans (sCg rfl fun j _ ↦ by
        simp only [ν, linearizedNewtonSlopes_def, List.getElem_take]; rfl), ← sum_coe, hms, hsm,
      ← M.neM f hσ hv T (Finset.filter_subset _ _) hW, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ hf0.ne']
  rw [hsum_ν, prefixSum_eq_sum_castLE hkn.le]; exact (sum_fin_eq hcard_W.symm _ _ fun _ ↦
    rfl).trans_le (M.mazur_avg_inequality_of_stable_subspace hWA (hcard.symm ▸ hf) W hW)

/-- Averaged Hodge and linearized Newton slopes satisfy `IsMazurAdmissible`. -/
theorem isMazurAdmissible_avgHodgeSlopes_newtonSlopes : KottwitzPolygon.IsMazurAdmissible
    M.avgHodgeSlopes (M.linearizedNewtonSlopes f hσ v hsplit) := by
  rw [KottwitzPolygon.isMazurAdmissible_iff, KottwitzPolygon.polygonLE_iff_forall_le]; exact
    ⟨M.monotone_linearizedNewtonSlopes f hσ v hsplit, M.mazur_inequality_of_split_slopes f hf hσ
    hcard hv hvp hWA hsplit, M.sumEq f hf hσ hcard hv hWA hsplit⟩

end WithSplit

end FintypeFin

end FinD

section LabeledDS

variable {D₁ D₂ : Type*} [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂] (M₁ :
  LabeledFilteredPhiModule p K₀ σ E L D₁) (M₂ : LabeledFilteredPhiModule p K₀ σ E L D₂)

/-- Direct sum of labeled modules. -/
noncomputable def directSum : LabeledFilteredPhiModule p K₀ σ E L (D₁ × D₂) :=
  { frobenius := (PaperLib.FilteredPhiNModule.directSum M₁.tB M₂.tB).frobenius,
    monodromy := (PaperLib.FilteredPhiNModule.directSum M₁.tB M₂.tB).monodromy,
    filTau τ := (PaperLib.FilteredPhiNModule.directSum (M₁.toFilteredPhiNModule τ)
      (M₂.toFilteredPhiNModule τ)).filtration,
    monodromy_nilpotent := (PaperLib.FilteredPhiNModule.directSum M₁.tB M₂.tB).monodromy_nilpotent,
    monodromy_frobenius := (PaperLib.FilteredPhiNModule.directSum M₁.tB M₂.tB).monodromy_frobenius,
    filTau_esd τ := (PaperLib.FilteredPhiNModule.directSum (M₁.toFilteredPhiNModule τ)
      (M₂.toFilteredPhiNModule τ)).filtration_exhaustiveSeparatedDecreasing }

@[simp, grind =] theorem directSum_frobenius_apply (x : D₁ × D₂) : (M₁.directSum M₂).frobenius x =
    (M₁.frobenius x.1, M₂.frobenius x.2) := by
  rw [directSum]; exact PaperLib.FilteredPhiNModule.directSum_frobenius_apply M₁.tB M₂.tB x

@[simp, grind =] theorem directSum_monodromy_apply (x : D₁ × D₂) : (M₁.directSum M₂).monodromy x =
    (M₁.monodromy x.1, M₂.monodromy x.2) := by
  rw [directSum]; exact PaperLib.FilteredPhiNModule.directSum_monodromy_apply M₁.tB M₂.tB x

@[simp, grind =] theorem directSum_filTau (τ : K₀ →ₐ[E] L) : (M₁.directSum M₂).filTau τ =
    (PaperLib.FilteredPhiNModule.directSum (M₁.toFilteredPhiNModule τ)
      (M₂.toFilteredPhiNModule τ)).filtration := by
  rw [directSum]

section LabeledDSFin

open LabeledFilteredPhiModule renaming subobject_filTau → soFt,
  toFilteredPhiNModule_filtration → tfFl, coe_subobject_frobenius → csFb,
  totalHodgeEndpoint_def → tHEd, totalNewtonEndpoint_def → tNEd

variable [Fintype (K₀ →ₐ[E] L)] [FiniteDimensional K₀ D₁] [FiniteDimensional K₀ D₂]

private lemma lS {v : AVZ K₀} (hv : SInv σ v) {M₁ : LabeledFilteredPhiModule p K₀ σ E L D₁}
    {M₂ : LabeledFilteredPhiModule p K₀ σ E L D₂}
    (hWA₂ : M₂.IsWeaklyAdmissible v) {ι : D₁ →ₗ[K₀] D₂} (hι : Injective ι) (hφ : ∀ x, M₂.frobenius
    (ι x) = ι (M₁.frobenius x)) (hN : ∀ x, M₂.monodromy (ι x) = ι (M₁.monodromy x)) (hfil : ∀ τ i,
    (M₂.filTau τ i).comap (ι.baseChange (TS τ.toRingHom)) = M₁.filTau τ i) (U : Submodule K₀ D₁)
    (hU : M₁.IsPhiNStable U) : (M₁.subobject U hU).totalHodgeEndpoint ≤ (M₁.subobject U
    hU).totalNewtonEndpoint v := by
  have hV : M₂.IsPhiNStable (U.map ι) := ⟨by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU.1 x hx,
    (hφ x).symm⟩, by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU.2 x hx, (hN x).symm⟩⟩
  let e := equivMapOfInjective ι hι U; refine le_trans (le_of_eq (sCg rfl fun τ _ ↦ by
    rw [soFt, soFt, ← hEpb (e.baseChange K₀ (TS τ.toRingHom) _ _) _]
    congr 1; funext i; rw [pba, pba, pba, bcl e, ← hfil τ i, cBc U.subtype ι _ rfl,
      cBc e.toLinearMap (U.map ι).subtype (ι ∘ₗ U.subtype) rfl])) ((hWA₂.2 _ hV).trans_eq (by
    simp only [tNEd]; congr 1
    exact nEq hv e _ _ fun x ↦ Subtype.ext (hφ x.1)))

/-- Additivity of `totalNewtonEndpoint` under labeled direct sum. -/
theorem totalNewtonEndpoint_directSum {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant
    σ.toRingHom) : (M₁.directSum M₂).totalNewtonEndpoint v = M₁.totalNewtonEndpoint v +
    M₂.totalNewtonEndpoint v := by
  have h1 := newtonEndpoint_directSum M₁.tB M₂.tB hv; simp only [nEd] at h1; rw [tNEd, tNEd, tNEd,
    show (M₁.directSum M₂).frobenius =
      (PaperLib.FilteredPhiNModule.directSum M₁.tB M₂.tB).frobenius by rw [directSum], h1]
  change _ * (M₁.frobenius.newtonEndpoint v + M₂.frobenius.newtonEndpoint v) = _; ring

/-- Additivity of `totalHodgeEndpoint` under labeled direct sum. -/
theorem totalHodgeEndpoint_directSum : (M₁.directSum M₂).totalHodgeEndpoint =
    M₁.totalHodgeEndpoint + M₂.totalHodgeEndpoint := by
  simp only [tHEd, directSum_filTau, ← sAd]; refine sCg rfl fun τ _ ↦ ?_; simpa only [hEd, tfFl]
    using hodgeEndpoint_directSum (M₁.toFilteredPhiNModule τ) (M₂.toFilteredPhiNModule τ)

/-- Direct sum `M₁ ⊕ M₂` is weakly admissible iff both `M₁` and `M₂` are. -/
theorem isWeaklyAdmissible_directSum_iff {v : AddValuation K₀ (WithTop ℤ)} (hv :
    v.IsSigmaInvariant σ.toRingHom) : (M₁.directSum M₂).IsWeaklyAdmissible v ↔
    M₁.IsWeaklyAdmissible v ∧ M₂.IsWeaklyAdmissible v := by
  refine ⟨fun hWA ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hs₁ := lS hv (M₁ := M₁) (M₂ := M₁.directSum M₂) hWA (ι := inl K₀ D₁ D₂) inl_injective
      (dF₁ M₁.tB M₂.tB) (dM₁ M₁.tB M₂.tB) fun τ i ↦ by rw [directSum_filTau]; exact ds_inl _ _ i
    have hs₂ := lS hv (M₁ := M₂) (M₂ := M₁.directSum M₂) hWA (ι := inr K₀ D₁ D₂) inr_injective
      (fun x ↦ by
        rw [LabeledFilteredPhiModule.directSum_frobenius_apply]
        exact Prod.ext M₁.frobenius.map_zero rfl)
      (fun x ↦ by
        rw [LabeledFilteredPhiModule.directSum_monodromy_apply]
        exact Prod.ext M₁.monodromy.map_zero rfl)
      fun τ i ↦ by rw [directSum_filTau]; exact ds_inr _ _ i
    have := (M₁.lT v hv).1 ▸ (M₁.lT v hv).2 ▸ hs₁ ⊤ M₁.isPhiNStable_top
    have := (M₂.lT v hv).1 ▸ (M₂.lT v hv).2 ▸ hs₂ ⊤ M₂.isPhiNStable_top
    have := totalHodgeEndpoint_directSum M₁ M₂; have := totalNewtonEndpoint_directSum M₁ M₂ hv
    have := hWA.1; exact ⟨⟨by omega, hs₁⟩, ⟨by omega, hs₂⟩⟩
  · refine ⟨by rw [totalHodgeEndpoint_directSum, totalNewtonEndpoint_directSum M₁ M₂ hv, h1.1,
    h2.1],
      fun D' hD' ↦ ?_⟩
    let s₂ := lSnd K₀ D₁ D₂; let U₁ := D'.comap (inl K₀ D₁ D₂); let U₂ := D'.map s₂
    have hU₁ : M₁.IsPhiNStable U₁ := ⟨fun x hx ↦ by have hm := hD'.1 (x, 0) hx; rwa
      [directSum_frobenius_apply, map_zero] at hm, fun x hx ↦ by have hm := hD'.2 (x, 0) hx; rwa
      [directSum_monodromy_apply, map_zero] at hm⟩
    have hU₂ : M₂.IsPhiNStable U₂ :=
      ⟨by rintro _ ⟨w, hw, rfl⟩
          exact ⟨_, hD'.1 _ hw, congrArg Prod.snd (directSum_frobenius_apply M₁ M₂ w)⟩,
       by rintro _ ⟨w, hw, rfl⟩
          exact ⟨_, hD'.2 _ hw, congrArg Prod.snd (directSum_monodromy_apply M₁ M₂ w)⟩⟩
    let S₁ := M₁.subobject U₁ hU₁; let S₂ := M₂.subobject U₂ hU₂; let SD :=
      (M₁.directSum M₂).subobject D' hD'
    let ι := ((inl K₀ D₁ D₂).comp U₁.subtype).codRestrict D' fun h ↦ h.2
    let π := (s₂.comp D'.subtype).codRestrict U₂ fun ⟨w, hw⟩ ↦ ⟨w, hw, rfl⟩
    have hι : Injective ι := fun _ _ h ↦ Subtype.ext (inl_injective (congrArg Subtype.val h))
    have hπ : Surjective π := fun ⟨_, w, hw, rfl⟩ ↦ ⟨⟨w, hw⟩, rfl⟩
    have hex : Exact ι π := fun ⟨⟨x, y⟩, hxy⟩ ↦ ⟨fun h0 ↦ by
        have hy : y = 0 := congrArg Subtype.val h0; subst hy; exact ⟨⟨x, hxy⟩, rfl⟩,
      fun ⟨⟨z, _⟩, hz⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (congrArg Subtype.val hz); rfl⟩
    have hN : SD.frobenius.newtonEndpoint v =
      S₁.frobenius.newtonEndpoint v + S₂.frobenius.newtonEndpoint v :=
      LinearEquiv.newtonEndpoint_eq_add_of_exact hv hι hπ hex
        (fun x ↦ Subtype.ext (Prod.ext
          ((congrArg Prod.fst (directSum_frobenius_apply M₁ M₂ (ι x).1)).trans
            (csFb M₁ U₁ hU₁ x))
          ((congrArg Prod.snd (directSum_frobenius_apply M₁ M₂ (ι x).1)).trans
            M₂.frobenius.map_zero)))
        (fun x ↦ Subtype.ext ((congrArg Prod.snd (directSum_frobenius_apply M₁ M₂ x.1)).trans
          (csFb M₂ U₂ hU₂ (π x)).symm))
    refine (sum_le_sum fun τ _ ↦ hodgeEndpoint_le_add_of_exact (K := TS τ.toRingHom) (iBc hι)
      (lTensor_surjective (TS τ.toRingHom) hπ) (lTensor_exact (TS τ.toRingHom) hex hπ)
      (S₁.filTau_esd τ) (SD.filTau_esd τ) (S₂.filTau_esd τ)
      (fun i ↦ by rw [soFt, soFt, pba, pba, cBc ι D'.subtype (inl K₀ D₁ D₂ ∘ₗ U₁.subtype) rfl,
        ← cBc U₁.subtype _ _ rfl, directSum_filTau, ds_inl, tfFl])
      (fun i ↦ by rw [map_le_iff_le_comap, soFt, soFt, pba, pba, cBc π U₂.subtype
        (s₂ ∘ₗ D'.subtype) rfl, ← cBc D'.subtype _ _ rfl]; exact comap_mono (by rw
        [← map_le_iff_le_comap, directSum_filTau, ds_snd, tfFl]))).trans ?_
    simp only [sAd, ← tHEd]; exact (add_le_add (h1.2 U₁ hU₁) (h2.2 U₂ hU₂)).trans_eq
      (by simp only [tNEd, SD, S₁, S₂, hN]; ring)

end LabeledDSFin

end LabeledDS

end LabeledFilteredPhiModule

open Padic (addValuation)
open LabeledFilteredPhiModule renaming toFilteredPhiNModule_filtration → tfFl,
  totalHodgeEndpoint_def → tHEd, totalNewtonEndpoint_def → tNEd

variable (p : ℕ) [hp : Fact p.Prime]

private lemma pb0 {V K : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Field K] [Algebra ℚ_[p] K] (U :
    Submodule ℚ_[p] V) : pullbackZFiltration (U.subtype.baseChange K) (stepZFiltration K (K
    ⊗[ℚ_[p]] V) 0) = stepZFiltration K (K ⊗[ℚ_[p]] ↥U) 0 := by
  ext i z; rw [pullbackZFiltration_apply, mCp, sZFa, sZFa]; split_ifs; · simp
  · rw [mem_bot, mem_bot]; exact (iBc U.injective_subtype).eq_iff' (map_zero _)

/-- Labeled lift of `swapPadicModule p`. -/
noncomputable def labeledSwapPadicModule : LabeledFilteredPhiModule p ℚ_[p] (RingEquiv.refl ℚ_[p])
    ℚ_[p] ℚ_[p] (Fin 2 → ℚ_[p]) :=
  { frobenius := (swapPM p).frobenius, monodromy := (swapPM p).monodromy,
    filTau τ := stepZFiltration (TS τ.toRingHom) (TS τ.toRingHom ⊗[ℚ_[p]] (Fin 2 → ℚ_[p])) 0,
    monodromy_nilpotent := (swapPM p).monodromy_nilpotent,
    monodromy_frobenius := (swapPM p).monodromy_frobenius,
    filTau_esd _ := isExhaustiveSeparatedDecreasing_stepZFiltration 0 }

/-- Mazur admissibility witness for `labeledSwapPadicModule p`: characteristic polynomial
$(X - 1)(X + 1)$, weak admissibility, Newton and averaged Hodge slopes both equal to `0`, and
Mazur admissibility. -/
theorem isMazurAdmissible_labeledSwapPadicModule :
    let M := labeledSwapPadicModule p
    let Φ := M.linearizedFrobenius 1 (pow_one _)
    ∃ hsplit : Φ.toLinearMap.charpoly.Splits,
      Φ.toLinearMap.charpoly =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) ∧
      M.IsWeaklyAdmissible addValuation ∧
      M.avgHodgeSlopes = 0 ∧
      M.linearizedNewtonSlopes 1 (pow_one _) addValuation hsplit = 0 ∧
      KottwitzPolygon.IsMazurAdmissible M.avgHodgeSlopes
        (M.linearizedNewtonSlopes 1 (pow_one _) addValuation hsplit) := by
  let M := labeledSwapPadicModule p; let Φ := M.linearizedFrobenius 1 (pow_one _)
  have hcp : Φ.toLinearMap.charpoly = (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C
      (-1)) := by
    rw [← charpoly_toMatrix _ (Pi.basisFun ℚ_[p] (Fin 2)),
      show LinearMap.toMatrix (Pi.basisFun ℚ_[p] (Fin 2)) (Pi.basisFun ℚ_[p] (Fin 2))
        Φ.toLinearMap = !![0, 1; 1, 0] by
          ext i j; fin_cases i <;> fin_cases j <;>
            · dsimp only [Φ, M]
              rw [toMatrix_apply, cLM, LabeledFilteredPhiModule.linearizedFrobenius_apply,
                LabeledFilteredPhiModule.semilinearPow_succ M 0,
                LabeledFilteredPhiModule.semilinearPow_zero]
              dsimp only [M]; simp only [Pi.basisFun_repr, Pi.basisFun_apply]
              rw [show (labeledSwapPadicModule p).frobenius = (swapPM p).frobenius from
                rfl]
              rfl,
      Matrix.charpoly, Matrix.det_fin_two]
    simp; ring
  have hsplit := hcp ▸ (Splits.X_sub_C 1).mul (Splits.X_sub_C (-1))
  have hsw := wAsw p; have h0 := hsw.1; rw [hEd, nEd, swFl, hEsZ, zero_mul] at h0
  have hWA := LabeledFilteredPhiModule.isWeaklyAdmissible_of_forall_tau M fun τ ↦
    ⟨by rw [nEd, hEd, LabeledFilteredPhiModule.toFilteredPhiNModule_frobenius, tfFl, show M.filTau τ
        = stepZFiltration _ _ 0 from rfl, hEsZ, zero_mul]; exact h0,
     fun D' hD' ↦ by
       have hD'_sw : (swapPM p).IsPhiNStable D' := hD'; have hsub := hsw.2 D' hD'_sw
       rw [hEd, sFl, swFl, pb0 p D', hEsZ, zero_mul, nEd, sFr] at hsub
       rwa [hEd, sFl, tfFl, show M.filTau τ = stepZFiltration _ _ 0 from rfl, pb0 p D', hEsZ,
         zero_mul, nEd, sFr]⟩
  have havg : M.avgHodgeSlopes = 0 := by
    ext r
    rw [LabeledFilteredPhiModule.avgHodgeSlopes_def]
    dsimp only
    rw [Fintype.sum_unique, Fintype.card_unique]
    simp only [Nat.cast_one, div_one, Pi.zero_apply, Int.cast_eq_zero]
    rw [LabeledFilteredPhiModule.hodgeSlopesAtTau_def]
    let τ : ℚ_[p] →ₐ[ℚ_[p]] ℚ_[p] := default
    let K := TS τ.toRingHom
    let b := (Pi.basisFun ℚ_[p] (Fin 2)).baseChange K
    have hadapt : Submodule.IsAdaptedZBasis (M.filTau τ) b (fun _ ↦ 0) := fun i ↦ by
      change stepZFiltration K (K ⊗[ℚ_[p]] (Fin 2 → ℚ_[p])) 0 i =
        Submodule.span K (b '' {j | i ≤ 0})
      rw [sZFa]; split_ifs with hi
      · rw [show {j : Fin 2 | i ≤ 0} = Set.univ from Set.eq_univ_of_forall fun _ ↦ hi,
          Set.image_univ, b.span_eq]
      · rw [show {j : Fin 2 | i ≤ 0} = ∅ from Set.eq_empty_of_forall_notMem fun _ h ↦ hi h,
          Set.image_empty, Submodule.span_empty]
    have hs := PaperLib.PadicHodge.hodgeSlopesSorted_eq_sort_of_isAdaptedZBasis_equiv hadapt
      (finCongr (by rw [finrank_baseChange, Module.finrank_fin_fun]))
    simp only [Function.comp_def] at hs
    exact congrFun hs _
  have hnewt : M.linearizedNewtonSlopes 1 (pow_one _) addValuation hsplit = 0 := by
    ext r
    rw [LabeledFilteredPhiModule.linearizedNewtonSlopes_def]
    have hroots : Φ.toLinearMap.charpoly.roots = {(1 : ℚ_[p]), (-1 : ℚ_[p])} := by
      rw [hcp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
        (Polynomial.X_sub_C_ne_zero (-1))), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      rfl
    have hmem : ∀ q ∈ (Φ.toLinearMap.charpoly.roots.map fun α ↦
        ((addValuation (p := p)).intVal α : ℚ) / ((1 : ℕ) : ℚ)).sort (· ≤ ·), q = 0 := by
      intro q hq
      rw [Multiset.mem_sort, hroots, Multiset.mem_map] at hq
      rcases hq with ⟨α, hα, rfl⟩
      rcases by simpa using hα with rfl | rfl <;>
        simp [AddValuation.intVal_one, AddValuation.intVal_neg]
    exact hmem _ (List.getElem_mem _)
  exact ⟨hsplit, hcp, hWA, havg, hnewt, M.isMazurAdmissible_avgHodgeSlopes_newtonSlopes 1 one_pos
    (pow_one _) Fintype.card_unique (AddValuation.isSigmaInvariant_id _)
    ((AddValuation.isUnramifiedPadicValuation_padic (p := p)).1 ▸ WithTop.coe_le_coe.mpr (by omega))
    hWA hsplit⟩

/-- Shifting `filTau` by `1` on `labeledSwapPadicModule p` breaks weak admissibility. -/
theorem not_isWeaklyAdmissible_labeledShiftedSwapPadicModule : ¬ (LabeledFilteredPhiModule.mk
    (swapPM p).frobenius (swapPM p).monodromy (fun τ ↦ stepZFiltration
    (TauScalar τ.toRingHom) (TauScalar τ.toRingHom ⊗[ℚ_[p]] (Fin 2 → ℚ_[p])) 1) (swapPM
    p).monodromy_nilpotent (swapPM p).monodromy_frobenius (fun _ ↦
    isExhaustiveSeparatedDecreasing_stepZFiltration 1) : LabeledFilteredPhiModule p ℚ_[p]
    (RingEquiv.refl ℚ_[p]) ℚ_[p] ℚ_[p] (Fin 2 → ℚ_[p])).IsWeaklyAdmissible addValuation := by
  intro ⟨heq, _⟩; rw [tHEd, tNEd, Fintype.sum_unique] at heq; have h0 := (wAsw p).1
  rw [hEd, nEd, swFl, hEsZ, zero_mul] at h0; dsimp only at heq
  rw [hEsZ, finrank_baseChange, Module.finrank_fin_fun, h0] at heq; simp at heq

end PaperLib.FilteredPhiNModule
