/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelFontaineLaffaille
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelTangentBase
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.CiWilesLenstra
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symplectic Wiles Numerical Criterion, Selmer Length, and Ground Realizations for $\mathrm{GSp}(4)$

Building on `SiegelFontaineLaffaille` and `SiegelTangentBase`, formalizes the commutative-algebraic
Wiles numerical criterion over a discrete valuation ring $\mathcal{O}$ together with closed
ground realizations and sharpness counterexamples:

1. **Symplectic Wiles Numerical Criterion**: proves `sympWiles_numerical_inequality`
   ($\mathrm{length}_{\mathcal{O}}(\mathcal{O}/\eta_{\mathbb{T}}) \le
   \mathrm{length}_{\mathcal{O}}(I_R/I_R^2)$) unconditionally for any balanced presentation
   $R = \mathcal{O}\llbracket X_0, \dots, X_{c-1}\rrbracket / (f_0, \dots, f_{c-1})
   \twoheadrightarrow \mathbb{T}$, and `sympWiles_numerical_criterion_iff` (for finite free
   Gorenstein $R$ and reduced finite free $\mathbb{T}$, equality holds iff $R \simeq \mathbb{T}$
   is a complete intersection), plus `sympWiles_selmer_length_criterion_iff`.
2. **Ground Realizations & Sharpness**: `ZMod 11` balanced oddness witness ($4 - 4 = 0$),
   `ℤ_[11]` Wiles equality (`length = 1 = 1`) and strict-drop sharpness (`0 < 1`) on
   `padicCongruentPair`, non-reduced failure (`⊤ > 0`), and even complex conjugation failure
   ($4 - 10 = -6$).

## References

* A. Wiles, *Ann. of Math.* (2) **141** (1995), 443--551, §3 & Appendix.
* H. W. Lenstra Jr., in *Elliptic Curves, Modular Forms, & Fermat's Last Theorem*, 1995, 99--109.
* R. Taylor and A. Wiles, *Ann. of Math.* (2) **141** (1995), 553--572.
* G. Boxer, F. Calegari, T. Gee, and V. Pilloni, *Publ. Math. IHÉS* **134** (2021), 153--501.
-/

public section

noncomputable section

open IsLocalRing Matrix Module
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelFontaineLaffaille
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelTangentBase
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.CiWilesLenstra
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SiegelBorelContraction
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly
open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelTangentSelmer

/-! ### 1. Symplectic Wiles Numerical Criterion (`length(I_R / I_R²) ≥ length(𝒪 / η_𝕋)`) -/

section SymplecticWilesNumericalCriterion

/-- A commutative `𝒪`-algebra `R` is **Gorenstein over `𝒪`** (`R ≃ₗ[R] Hom_𝒪(R, 𝒪)`) if there is
`τ : R →ₗ[𝒪] 𝒪` whose Frobenius pairing `r ↦ (s ↦ τ(r * s))` is bijective. -/
@[expose] def IsGorensteinOverDVR (𝒪 R : Type*) [CommRing 𝒪] [CommRing R] [Algebra 𝒪 R] : Prop :=
  ∃ τ : R →ₗ[𝒪] 𝒪, Function.Bijective (fun r : R ↦ τ.comp (LinearMap.mulLeft 𝒪 r))

/-- Linear-part Jacobian matrix `(∂fᵢ/∂Xⱼ(0))_{j, i}` of `f : Fin c → MvPowerSeries (Fin c) 𝒪`. -/
@[expose] def sympJacMatrix {𝒪 : Type*} [CommRing 𝒪] {c : ℕ}
    (f : Fin c → MvPowerSeries (Fin c) 𝒪) : Matrix (Fin c) (Fin c) 𝒪 :=
  Matrix.of fun j i ↦ MvPowerSeries.coeff (Finsupp.single j 1) (f i)

/-- Entrywise evaluation of `sympJacMatrix`. -/
@[simp] theorem sympJacMatrix_apply {𝒪 : Type*} [CommRing 𝒪] {c : ℕ}
    (f : Fin c → MvPowerSeries (Fin c) 𝒪) (j i : Fin c) :
    sympJacMatrix f j i = MvPowerSeries.coeff (Finsupp.single j 1) (f i) := rfl

/-- **Monotonicity of Hida Congruence Ideals**: for surjective `φ : R →ₐ[𝒪] 𝕋` with
`π.comp φ = π_R`, `hidaCongruenceIdeal π_R ≤ hidaCongruenceIdeal π`. -/
theorem hidaCongruenceIdeal_le_of_surjective {𝒪 R 𝕋 : Type*} [CommRing 𝒪] [CommRing R]
    [CommRing 𝕋] [Algebra 𝒪 R] [Algebra 𝒪 𝕋] (φ : R →ₐ[𝒪] 𝕋) (hφ : Function.Surjective φ)
    (π_R : R →ₐ[𝒪] 𝒪) (π : 𝕋 →ₐ[𝒪] 𝒪) (hcomm : π.comp φ = π_R) :
    hidaCongruenceIdeal π_R ≤ hidaCongruenceIdeal π := by
  rw [hidaCongruenceIdeal_eq_map, hidaCongruenceIdeal_eq_map, Ideal.map_le_iff_le_comap]
  intro z hz; rw [Ideal.mem_comap]
  have hφz : φ z ∈ (heckeAugIdeal π).annihilator := by
    rw [Submodule.mem_annihilator]; intro y hy
    obtain ⟨x, rfl⟩ := hφ y
    have hx : x ∈ heckeAugIdeal π_R := by
      change π_R x = 0; rw [← hcomm, AlgHom.comp_apply]; exact hy
    rw [smul_eq_mul, ← map_mul, show z * x = 0 from by
      simpa [smul_eq_mul, mul_comm] using Submodule.mem_annihilator.mp hz x hx, map_zero]
  change π_R z ∈ Ideal.map π.toRingHom (heckeAugIdeal π).annihilator
  rw [← hcomm, AlgHom.comp_apply]
  exact Ideal.mem_map_of_mem π.toRingHom hφz

private def divX' {R : Type*} [CommRing R] {c : ℕ} (j : Fin c) (g : MvPowerSeries (Fin c) R) :
    MvPowerSeries (Fin c) R :=
  fun e ↦ if ∀ k : Fin c, k < j → e k = 0 then MvPowerSeries.coeff (e + Finsupp.single j 1) g else 0

private theorem constantCoeff_divX' {R : Type*} [CommRing R] {c : ℕ} (j : Fin c)
    (g : MvPowerSeries (Fin c) R) :
    MvPowerSeries.constantCoeff (divX' j g) = MvPowerSeries.coeff (Finsupp.single j 1) g := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change (if ∀ k : Fin c, k < j → (0 : Fin c →₀ ℕ) k = 0 then
    MvPowerSeries.coeff (0 + Finsupp.single j 1) g else 0) = _
  simp

private theorem eq_C_add_sum_divX' {R : Type*} [CommRing R] {c : ℕ} (g : MvPowerSeries (Fin c) R) :
    g = MvPowerSeries.C (MvPowerSeries.constantCoeff g) +
      ∑ j : Fin c, divX' j g * MvPowerSeries.X j := by
  ext d; rw [map_add, map_sum]
  by_cases hd : d = 0
  · subst hd
    rw [MvPowerSeries.coeff_zero_C, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      Finset.sum_eq_zero fun j _ ↦ MvPowerSeries.coeff_zero_mul_X (divX' j g) j, add_zero]
  · rw [MvPowerSeries.coeff_C_of_ne_zero hd, zero_add]
    have hsupp : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd
    let j₀ : Fin c := d.support.min' hsupp
    have hj₀ : d j₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem d.support hsupp)
    have hle₀ : Finsupp.single j₀ 1 ≤ d := fun k ↦ by
      by_cases hk : k = j₀
      · subst hk; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hk]; exact Nat.zero_le _
    rw [Finset.sum_eq_single j₀]
    · rw [MvPowerSeries.X_def, MvPowerSeries.coeff_mul_monomial, mul_one, ite_eq_left hle₀]
      symm
      change (if ∀ k, k < j₀ → (d - Finsupp.single j₀ 1 : Fin c →₀ ℕ) k = 0 then
        MvPowerSeries.coeff (d - Finsupp.single j₀ 1 + Finsupp.single j₀ 1) g else 0) = _
      rw [ite_eq_left fun k hk ↦ by
        have hk0 : d k = 0 := Finsupp.notMem_support_iff.mp
          fun hm ↦ not_lt_of_ge (Finset.min'_le _ k hm) hk
        rw [Finsupp.tsub_apply, hk0, Nat.zero_sub], tsub_add_cancel_of_le hle₀]
    · intro j _ hne; rw [MvPowerSeries.X_def, MvPowerSeries.coeff_mul_monomial, mul_one]
      split_ifs with hle
      · change (if ∀ k, k < j → (d - Finsupp.single j 1 : Fin c →₀ ℕ) k = 0 then _ else 0) = 0
        rw [ite_eq_right]; intro hz
        have hj_mem : j ∈ d.support := Finsupp.mem_support_iff.mpr <| by
          have := hle j; rw [Finsupp.single_eq_same] at this; omega
        have h0 := hz j₀ (lt_of_le_of_ne (Finset.min'_le _ j hj_mem) hne.symm)
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne.symm, Nat.sub_zero] at h0
        exact hj₀ h0
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ j₀) h

private theorem π_mk_eq_constantCoeff {𝒪 : Type*} [CommRing 𝒪] {c : ℕ}
    {J : Ideal (MvPowerSeries (Fin c) 𝒪)} (π_R : (MvPowerSeries (Fin c) 𝒪 ⧸ J) →ₐ[𝒪] 𝒪)
    (hπX : ∀ j : Fin c, π_R (Ideal.Quotient.mk J (MvPowerSeries.X j)) = 0)
    (g : MvPowerSeries (Fin c) 𝒪) :
    π_R (Ideal.Quotient.mk J g) = MvPowerSeries.constantCoeff g := by
  conv_lhs => rw [eq_C_add_sum_divX' g]
  rw [map_add, map_add, map_sum, map_sum,
    show π_R (Ideal.Quotient.mk J (MvPowerSeries.C (MvPowerSeries.constantCoeff g))) =
      MvPowerSeries.constantCoeff g from π_R.commutes _,
    Finset.sum_eq_zero fun j _ ↦ by rw [map_mul, map_mul, hπX j, mul_zero], add_zero]

private theorem coeff_linear_sum' {R : Type*} [CommRing R] {c : ℕ} (w : Fin c → R) (j : Fin c) :
    MvPowerSeries.coeff (Finsupp.single j 1)
      (∑ k : Fin c, MvPowerSeries.C (w k) * (MvPowerSeries.X k : MvPowerSeries (Fin c) R)) =
      w j := by
  classical
  rw [map_sum, Finset.sum_eq_single j]
  · rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_index_single_self_X, mul_one]
  · intro k _ hne; rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_index_single_X,
      ite_eq_right (Ne.symm hne), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

private theorem coeff_single_mul_of_const_zero {R : Type*} [CommRing R] {c : ℕ}
    (u h : MvPowerSeries (Fin c) R) (hh0 : MvPowerSeries.constantCoeff h = 0) (j : Fin c) :
    MvPowerSeries.coeff (Finsupp.single j 1) (u * h) =
      MvPowerSeries.constantCoeff u * MvPowerSeries.coeff (Finsupp.single j 1) h := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (0, Finsupp.single j 1)]
  · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨p1, p2⟩ hp hne; rw [Finset.mem_antidiagonal] at hp
    have hp2_0 : p2 = 0 := by
      by_contra h2ne
      have hk0 : ∀ k, k ≠ j → p1 k = 0 ∧ p2 k = 0 := fun k hk ↦ by
        have h0 := congrFun (congrArg DFunLike.coe hp) k
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hk] at h0; exact Nat.add_eq_zero_iff.mp h0
      have hj : p1 j + p2 j = 1 := by
        have h0 := congrFun (congrArg DFunLike.coe hp) j
        rwa [Finsupp.add_apply, Finsupp.single_eq_same] at h0
      have hp2j : p2 j ≠ 0 := fun hz ↦ h2ne <| Finsupp.ext fun k ↦
        if hk : k = j then hk ▸ hz else (hk0 k hk).2
      have hp1_0 : p1 = 0 := Finsupp.ext fun k ↦ by
        rw [Finsupp.zero_apply]
        by_cases hk : k = j
        · subst hk; omega
        · exact (hk0 k hk).1
      subst hp1_0; rw [zero_add] at hp; exact hne (Prod.ext rfl hp)
    subst hp2_0; rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hh0, mul_zero]
  · exact fun h ↦ absurd (by simp) h

private theorem det_mem_hidaCongruenceIdeal {𝒪 : Type*} [CommRing 𝒪] {c : ℕ}
    (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    (π_R : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] 𝒪)
    (hf0 : ∀ i : Fin c, MvPowerSeries.constantCoeff (f i) = 0)
    (hπX : ∀ j : Fin c,
      π_R (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPowerSeries.X j)) = 0) :
    Ideal.span {(sympJacMatrix f).det} ≤ hidaCongruenceIdeal π_R := by
  let J := Ideal.span (Set.range f)
  let B : Matrix (Fin c) (Fin c) (MvPowerSeries (Fin c) 𝒪 ⧸ J) :=
    Matrix.of fun i j ↦ Ideal.Quotient.mk J (divX' j (f i))
  let xVec : Fin c → (MvPowerSeries (Fin c) 𝒪 ⧸ J) :=
    fun j ↦ Ideal.Quotient.mk J (MvPowerSeries.X j)
  have hBx : Matrix.mulVec B xVec = 0 := funext fun i ↦ by
    have hsum : (∑ j : Fin c, B i j * xVec j) = Ideal.Quotient.mk J (f i) := by
      conv_rhs => rw [eq_C_add_sum_divX' (f i), hf0 i, map_zero, zero_add]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; rfl
    exact hsum.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩))
  have hdetX : ∀ j : Fin c, B.det * xVec j = 0 := fun j ↦ by
    have hadj := congrFun (congrArg (fun M ↦ Matrix.mulVec M xVec) (Matrix.adjugate_mul B)) j
    rw [← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul] at hadj
    exact hadj.symm
  have hdet_ann : B.det ∈ (heckeAugIdeal π_R).annihilator := by
    rw [Submodule.mem_annihilator]; intro y hy
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hg0 : MvPowerSeries.constantCoeff g = 0 := by
      rw [← π_mk_eq_constantCoeff π_R hπX g]; exact hy
    rw [smul_eq_mul, eq_C_add_sum_divX' g, hg0, map_zero, zero_add, map_sum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [map_mul, ← mul_assoc, mul_comm B.det, mul_assoc, hdetX j, mul_zero]
  have hπdet : π_R B.det = (sympJacMatrix f).det := by
    change π_R.toRingHom B.det = _; rw [RingHom.map_det]
    have hmat : π_R.toRingHom.mapMatrix B = (sympJacMatrix f).transpose := by
      ext i j; exact (π_mk_eq_constantCoeff π_R hπX _).trans (constantCoeff_divX' j (f i))
    rw [hmat, Matrix.det_transpose]
  rw [Ideal.span_le, Set.singleton_subset_iff, hidaCongruenceIdeal_eq_map, ← hπdet]
  exact Ideal.mem_map_of_mem π_R.toRingHom hdet_ann

private theorem mk_mem_augSq_of_lin0 {𝒪 : Type*} [CommRing 𝒪] {c : ℕ}
    {J : Ideal (MvPowerSeries (Fin c) 𝒪)} (π_R : (MvPowerSeries (Fin c) 𝒪 ⧸ J) →ₐ[𝒪] 𝒪)
    (hπX : ∀ j : Fin c, π_R (Ideal.Quotient.mk J (MvPowerSeries.X j)) = 0)
    {g : MvPowerSeries (Fin c) 𝒪} (hg0 : MvPowerSeries.constantCoeff g = 0)
    (hglin : ∀ j : Fin c, MvPowerSeries.coeff (Finsupp.single j 1) g = 0) :
    Ideal.Quotient.mk J g ∈ (heckeAugIdeal π_R) ^ 2 := by
  rw [eq_C_add_sum_divX' g, hg0, map_zero, zero_add, map_sum, sq]
  exact Ideal.sum_mem _ fun j _ ↦ by
    rw [map_mul]; exact Ideal.mul_mem_mul (by
      change π_R _ = 0; rw [π_mk_eq_constantCoeff π_R hπX, constantCoeff_divX']; exact hglin j)
      (hπX j)

private def cotangentEquivCokerBalanced {𝒪 : Type*} [CommRing 𝒪] {c : ℕ}
    (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    (π_R : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] 𝒪)
    (hf0 : ∀ i : Fin c, MvPowerSeries.constantCoeff (f i) = 0)
    (hπX : ∀ j : Fin c,
      π_R (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPowerSeries.X j)) = 0) :
    (heckeAugIdeal π_R).Cotangent ≃ₗ[𝒪]
      ((Fin c → 𝒪) ⧸ LinearMap.range (sympJacMatrix f).mulVecLin) := by
  classical
  let S := MvPowerSeries (Fin c) 𝒪; let J := Ideal.span (Set.range f); let T := S ⧸ J
  let I := heckeAugIdeal π_R; let L := LinearMap.range (sympJacMatrix f).mulVecLin
  let linPart : S →ₗ[𝒪] (Fin c → 𝒪) :=
    LinearMap.pi fun j ↦ MvPowerSeries.coeff (Finsupp.single j 1)
  let barLin : S →ₗ[𝒪] ((Fin c → 𝒪) ⧸ L) := L.mkQ.comp linPart
  have hJ_const : ∀ g ∈ J, MvPowerSeries.constantCoeff g = 0 := fun g hg ↦ by
    rw [← π_mk_eq_constantCoeff π_R hπX g, Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero]
  have hJ_ker : J.restrictScalars 𝒪 ≤ LinearMap.ker barLin := fun g hg ↦ by
    rw [Submodule.restrictScalars_mem] at hg; rw [LinearMap.mem_ker]
    refine Submodule.span_induction (fun x ⟨i, hi⟩ ↦ by
      subst hi; change L.mkQ (linPart (f i)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨Pi.single i 1, funext fun j ↦ by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, sympJacMatrix]; rfl⟩)
      (map_zero _) (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun u x hx ih ↦ by
        have hmul : linPart (u * x) = MvPowerSeries.constantCoeff u • linPart x :=
          funext fun j ↦ coeff_single_mul_of_const_zero u x (hJ_const x hx) j
        change L.mkQ (linPart (u * x)) = 0
        rw [hmul, map_smul, show L.mkQ (linPart x) = 0 from ih, smul_zero]) hg
  let onT : T →ₗ[𝒪] ((Fin c → 𝒪) ⧸ L) := Submodule.liftQ (J.restrictScalars 𝒪) barLin hJ_ker
  let onI : I →ₗ[𝒪] ((Fin c → 𝒪) ⧸ L) := onT.comp (I.restrictScalars 𝒪).subtype
  have hker_onI : (I • ⊤ : Submodule T I).restrictScalars 𝒪 ≤ LinearMap.ker onI := fun z hz ↦ by
    rw [Submodule.restrictScalars_mem] at hz; rw [LinearMap.mem_ker]
    refine Submodule.smul_induction_on hz (fun t ht y _ ↦ ?_)
      (fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    obtain ⟨gx, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨gy, hgy⟩ := Ideal.Quotient.mk_surjective y.1
    have hgx0 : MvPowerSeries.constantCoeff gx = 0 := by
      rw [← π_mk_eq_constantCoeff π_R hπX gx]; exact ht
    have hgy0 : MvPowerSeries.constantCoeff gy = 0 := by
      rw [← π_mk_eq_constantCoeff π_R hπX gy, hgy]; exact y.2
    have hlin0 : linPart (gx * gy) = 0 := funext fun j ↦ by
      change MvPowerSeries.coeff (Finsupp.single j 1) (gx * gy) = 0
      rw [coeff_single_mul_of_const_zero gx gy hgy0 j, hgx0, zero_mul]
    change onT (Ideal.Quotient.mk J gx * y.1) = 0; rw [← hgy, ← map_mul]
    change L.mkQ (linPart (gx * gy)) = 0; rw [hlin0, map_zero]
  let fwd : I.Cotangent →ₗ[𝒪] ((Fin c → 𝒪) ⧸ L) :=
    Submodule.liftQ ((I • ⊤ : Submodule T I).restrictScalars 𝒪) onI hker_onI
  let mkLin : (Fin c → 𝒪) →ₗ[𝒪] I.Cotangent :=
    { toFun := fun w ↦ I.toCotangent
        ⟨Ideal.Quotient.mk J (∑ j : Fin c, MvPowerSeries.C (w j) * MvPowerSeries.X j), by
          change π_R _ = 0; rw [map_sum, map_sum]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [map_mul, map_mul, hπX j, mul_zero]⟩
      map_add' := fun u v ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext
        change Ideal.Quotient.mk J _ = Ideal.Quotient.mk J _ + Ideal.Quotient.mk J _
        rw [← map_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.add_apply, map_add, add_mul]
      map_smul' := fun a w ↦ by
        rw [RingHom.id_apply, ← LinearMap.map_smul_of_tower]; congr 1; apply Subtype.ext
        change Ideal.Quotient.mk J _ = a • Ideal.Quotient.mk J _
        conv_rhs => rw [Algebra.smul_def,
          show algebraMap 𝒪 T a = Ideal.Quotient.mk J (MvPowerSeries.C a) from rfl,
          ← map_mul, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc] }
  have hL_ker : L ≤ LinearMap.ker mkLin := by
    rintro _ ⟨v, rfl⟩; rw [LinearMap.mem_ker]
    change I.toCotangent ⟨Ideal.Quotient.mk J _, _⟩ = 0
    rw [Ideal.toCotangent_eq_zero]
    let g : S :=
      (∑ j : Fin c, MvPowerSeries.C ((sympJacMatrix f).mulVec v j) * MvPowerSeries.X j) -
        ∑ i : Fin c, MvPowerSeries.C (v i) * f i
    have hg_eq : Ideal.Quotient.mk J g = Ideal.Quotient.mk J
        (∑ j : Fin c, MvPowerSeries.C ((sympJacMatrix f).mulVec v j) * MvPowerSeries.X j) := by
      rw [map_sub, sub_eq_self, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Set.mem_range_self i)), mul_zero]
    change Ideal.Quotient.mk J
      (∑ j : Fin c, MvPowerSeries.C ((sympJacMatrix f).mulVec v j) * MvPowerSeries.X j) ∈ I ^ 2
    rw [← hg_eq]
    refine mk_mem_augSq_of_lin0 π_R hπX (by
      simp [g, map_sub, map_sum, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X, hf0])
      fun j ↦ by
        rw [map_sub, coeff_linear_sum', map_sum, Matrix.mulVec, dotProduct]
        refine sub_eq_zero.mpr <| Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MvPowerSeries.coeff_C_mul, mul_comm]; rfl
  let bwd := Submodule.liftQ L mkLin hL_ker
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun w ↦ ?_) (LinearMap.ext fun q ↦ ?_)
  · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective L w
    change L.mkQ (linPart (∑ j : Fin c, MvPowerSeries.C (u j) * MvPowerSeries.X j)) = L.mkQ u
    congr 1; exact funext fun j ↦ coeff_linear_sum' u j
  · obtain ⟨⟨z, hz⟩, rfl⟩ := I.toCotangent_surjective q
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hg0 : MvPowerSeries.constantCoeff g = 0 := by
      rw [← π_mk_eq_constantCoeff π_R hπX g]; exact hz
    change I.toCotangent ⟨Ideal.Quotient.mk J _, _⟩ = I.toCotangent ⟨Ideal.Quotient.mk J g, hz⟩
    rw [Ideal.toCotangent_eq]
    exact mk_mem_augSq_of_lin0 π_R hπX (by
      simp [map_sub, map_sum, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X, hg0])
      fun j ↦ by
        rw [map_sub, coeff_linear_sum']
        change MvPowerSeries.coeff (Finsupp.single j 1) g -
          MvPowerSeries.coeff (Finsupp.single j 1) g = 0
        exact sub_self _

private theorem length_coker_eq_top_of_det_eq_zero {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {c : ℕ} (A : Matrix (Fin c) (Fin c) 𝒪) (hdet : A.det = 0) :
    Module.length 𝒪 ((Fin c → 𝒪) ⧸ LinearMap.range A.mulVecLin) = ⊤ := by
  classical
  let K := FractionRing 𝒪; let ι : 𝒪 →+* K := algebraMap 𝒪 K
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (by
    change (ι.mapMatrix A).transpose.det = 0
    rw [Matrix.det_transpose, ← RingHom.map_det, hdet, map_zero])
  have hfrac : ∀ j : Fin c, ∃ p : 𝒪 × nonZeroDivisors 𝒪, v j = IsLocalization.mk' K p.1 p.2 :=
    fun j ↦ by obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors 𝒪) (v j)
               exact ⟨(a, s), hs.symm⟩
  choose p hp using hfrac
  let d : 𝒪 := ∏ j : Fin c, (p j).2.1
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ nonZeroDivisors.ne_zero (p j).2.2
  let u : Fin c → 𝒪 := fun j ↦ (∏ k ∈ Finset.univ.erase j, (p k).2.1) * (p j).1
  have hu : ∀ j, ι (u j) = ι d * v j := fun j ↦ by
    rw [hp j]
    have hmul := Finset.mul_prod_erase Finset.univ (fun k ↦ (p k).2.1) (Finset.mem_univ j)
    have h1 := IsLocalization.mk'_spec' K (p j).1 (p j).2
    calc ι (u j) = ι (∏ k ∈ Finset.univ.erase j, (p k).2.1) *
          (ι (p j).2.1 * IsLocalization.mk' K (p j).1 (p j).2) := by rw [map_mul, h1]
      _ = ι d * IsLocalization.mk' K (p j).1 (p j).2 := by
            rw [← mul_assoc, ← map_mul, mul_comm _ (p j).2.1, hmul]
  have hu_ne : ∃ j : Fin c, u j ≠ 0 := by
    by_contra hall; push Not at hall; apply hv_ne; ext j
    exact (mul_eq_zero.mp (by rw [← hu j, hall j, map_zero])).resolve_left fun h ↦
      hd (IsFractionRing.injective 𝒪 K (h.trans (map_zero ι).symm))
  have huA : ∀ i : Fin c, (∑ j : Fin c, u j * A j i) = 0 := fun i ↦
    IsFractionRing.injective 𝒪 K <| by
      rw [map_zero, map_sum]
      calc (∑ j : Fin c, ι (u j * A j i)) = ι d * (∑ j : Fin c, A.map ι j i * v j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
              rw [map_mul, hu j, Matrix.map_apply]; ring
        _ = 0 := by
              rw [show (∑ j : Fin c, A.map ι j i * v j) = 0 from congrFun hv_ker i, mul_zero]
  let L : (Fin c → 𝒪) →ₗ[𝒪] 𝒪 :=
    { toFun := fun w ↦ ∑ j : Fin c, u j * w j
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
  have hker : LinearMap.range A.mulVecLin ≤ LinearMap.ker L := by
    rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]
    change (∑ j : Fin c, u j * (∑ i : Fin c, A j i * x i)) = 0
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    calc (∑ j : Fin c, u j * (A j i * x i)) = (∑ j : Fin c, u j * A j i) * x i := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [huA i, zero_mul]
  let qL := Submodule.liftQ _ L hker
  obtain ⟨j₀, hj₀⟩ := hu_ne
  have hI_ne : (LinearMap.range qL : Ideal 𝒪) ≠ ⊥ := fun hbot ↦ hj₀ <| by
    have hmem : u j₀ ∈ LinearMap.range qL := ⟨Submodule.Quotient.mk (Pi.single j₀ (1 : 𝒪)), by
      change (∑ j : Fin c, u j * (Pi.single j₀ (1 : 𝒪) : Fin c → 𝒪) j) = u j₀
      simp [Pi.single_apply]⟩
    rw [hbot, Submodule.mem_bot] at hmem; exact hmem
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI_ne hϖ
  have htop : Module.length 𝒪 (LinearMap.range qL) = ⊤ := by
    let eOI : 𝒪 ≃ₗ[𝒪] LinearMap.range qL :=
      (LinearEquiv.ofInjective (LinearMap.mulLeft 𝒪 (ϖ ^ a))
        (mul_right_injective₀ (pow_ne_zero a hϖ.ne_zero))).trans
      (LinearEquiv.ofEq _ _ (by
        ext x; rw [LinearMap.mem_range, show x ∈ LinearMap.range qL ↔ x ∈ Ideal.span {ϖ ^ a} from
          by rw [ha], Ideal.mem_span_singleton]
        exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩))
    rw [← eOI.length_eq]; by_contra hne
    let k := (Module.length 𝒪 𝒪).toNat + 1
    have hle := Module.length_le_of_surjective (IsLocalRing.maximalIdeal 𝒪 ^ k).mkQ
      (Submodule.Quotient.mk_surjective _)
    rw [dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 k, dvr_length_quot_maximalIdeal 𝒪, mul_one,
      ← ENat.natCast_toNat hne, ENat.natCast_le_natCast] at hle
    omega
  exact eq_top_iff.mpr <| htop ▸ Module.length_le_of_surjective qL.rangeRestrict
    fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

/-- **Unconditional Symplectic Wiles Numerical Inequality**: for ANY balanced presentation
$R = \mathcal{O}\llbracket X_0, \dots, X_{c-1}\rrbracket / (f_0, \dots, f_{c-1})$ surjecting onto
$\mathbb{T}$ with $\pi \circ \varphi = \pi_R$ over a DVR $\mathcal{O}$,
$\mathrm{length}_{\mathcal{O}}(\mathcal{O} / \eta_{\mathbb{T}}) \le
\mathrm{length}_{\mathcal{O}}(I_R / I_R^2)$. -/
theorem sympWiles_numerical_inequality
    {𝒪 𝕋 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋]
    {c : ℕ} (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    (φ : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] 𝕋)
    (hφ : Function.Surjective φ)
    (π_R : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] 𝒪)
    (π : 𝕋 →ₐ[𝒪] 𝒪) (hcomm : π.comp φ = π_R)
    (hf0 : ∀ i : Fin c, MvPowerSeries.constantCoeff (f i) = 0)
    (hπX : ∀ j : Fin c,
      π_R (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPowerSeries.X j)) = 0) :
    Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π) ≤
      Module.length 𝒪 (Ideal.Cotangent (heckeAugIdeal π_R)) := by
  rw [(cotangentEquivCokerBalanced f π_R hf0 hπX).length_eq]
  by_cases hdet : (sympJacMatrix f).det = 0
  · rw [length_coker_eq_top_of_det_eq_zero (sympJacMatrix f) hdet]; exact le_top
  · rw [dvr_length_quotient_range_mulVecLin (sympJacMatrix f) hdet]
    exact dvr_ideal_le_iff_length_quot_ge.mp
      ((det_mem_hidaCongruenceIdeal f π_R hf0 hπX).trans
        (hidaCongruenceIdeal_le_of_surjective φ hφ π_R π hcomm))

private theorem gorenstein_strict_drop_of_not_injective
    {𝒪 R 𝕋 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [CommRing R] [Algebra 𝒪 R] [Module.Free 𝒪 R]
    [CommRing 𝕋] [Algebra 𝒪 𝕋] [Module.Free 𝒪 𝕋]
    (hGor : IsGorensteinOverDVR 𝒪 R) (ϖ : 𝒪) (hϖ : Irreducible ϖ)
    (φ : R →ₐ[𝒪] 𝕋) (hφ : Function.Surjective φ)
    (π_R : R →ₐ[𝒪] 𝒪) (π : 𝕋 →ₐ[𝒪] 𝒪) (hcomm : π.comp φ = π_R)
    (hlocal : ∃ N : ℕ, (heckeAugIdeal π_R) ^ N ≤ Ideal.span {algebraMap 𝒪 R ϖ})
    (hη_ne : hidaCongruenceIdeal π ≠ ⊥) (hninj : ¬ Function.Injective φ) :
    hidaCongruenceIdeal π_R < hidaCongruenceIdeal π := by
  classical
  obtain ⟨τ, hτ_bij⟩ := hGor
  let Φ : R ≃ₗ[𝒪] Module.Dual 𝒪 R := LinearEquiv.ofBijective
    { toFun := fun r ↦ τ.comp (LinearMap.mulLeft 𝒪 r)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [Algebra.smul_mul_assoc] } hτ_bij
  have hΦ : ∀ r s : R, Φ r s = τ (r * s) := fun _ _ ↦ rfl
  let δ : R := Φ.symm π_R.toLinearMap
  have hδ_eval : ∀ s : R, τ (δ * s) = π_R s := fun s ↦
    LinearMap.congr_fun (Φ.apply_symm_apply π_R.toLinearMap) s
  have hδ_ann : δ ∈ (heckeAugIdeal π_R).annihilator := by
    rw [Submodule.mem_annihilator]; intro y hy
    apply Φ.injective; ext s; rw [map_zero, LinearMap.zero_apply, hΦ, smul_eq_mul,
      mul_assoc, hδ_eval, map_mul, show π_R y = 0 from hy, zero_mul]
  have hηR_eq : hidaCongruenceIdeal π_R = Ideal.span {π_R δ} := le_antisymm (by
    rw [hidaCongruenceIdeal_eq_map, Ideal.map_le_iff_le_comap]; intro z hz
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    have hz_eq : z = (τ z) • δ := Φ.injective <| LinearMap.ext fun s ↦ by
      rw [hΦ, map_smul, LinearMap.smul_apply, hΦ, hδ_eval, smul_eq_mul]
      have hmem : s - algebraMap 𝒪 R (π_R s) ∈ heckeAugIdeal π_R := by
        change π_R (s - algebraMap 𝒪 R (π_R s)) = 0
        rw [map_sub, π_R.commutes]; exact sub_self _
      have hzs : z * (s - algebraMap 𝒪 R (π_R s)) = 0 := by
        simpa [smul_eq_mul] using Submodule.mem_annihilator.mp hz _ hmem
      have hzmul : z * s = π_R s • z := sub_eq_zero.mp <| by
        rw [mul_sub] at hzs
        rwa [Algebra.smul_def, mul_comm ((algebraMap 𝒪 R) (π_R s)) z]
      rw [hzmul, map_smul, smul_eq_mul, mul_comm]
    change ∃ c, π_R z = π_R δ * c
    exact ⟨τ z, by conv_lhs => rw [hz_eq]; rw [map_smul, smul_eq_mul, mul_comm]⟩)
    (by rw [Ideal.span_le, Set.singleton_subset_iff, hidaCongruenceIdeal_eq_map]
        exact Ideal.mem_map_of_mem π_R.toRingHom hδ_ann)
  obtain ⟨x, hx_ne, hφx⟩ : ∃ x : R, x ≠ 0 ∧ φ x = 0 := by
    by_contra hall; push Not at hall; apply hninj; intro a b hab
    exact sub_eq_zero.mp (by_contra fun hne ↦ hall (a - b) hne (by rw [map_sub, hab, sub_self]))
  let bR := Module.Free.chooseBasis 𝒪 R
  have hsat : ∀ y : R, φ (ϖ • y) = 0 → φ y = 0 := fun y hy ↦
    (smul_eq_zero.mp (by rwa [map_smul] at hy)).resolve_left hϖ.ne_zero
  have hprim : ∃ x₀ : R, φ x₀ = 0 ∧ ¬ ∃ t : R, x₀ = ϖ • t := by
    let S := (bR.repr x).support
    have hS : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hx_ne (bR.repr.injective
        ((Finsupp.support_eq_empty.mp hempty).trans (map_zero bR.repr).symm))
    choose nVal uVal hval_eq using fun i : S ↦
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (Finsupp.mem_support_iff.mp i.2) hϖ
    have himg : (Finset.univ.image fun i : S ↦ nVal i).Nonempty := by
      obtain ⟨i, hi⟩ := hS; exact ⟨nVal ⟨i, hi⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let m : ℕ := (Finset.univ.image fun i : S ↦ nVal i).min' himg
    have hm_le : ∀ i : S, m ≤ nVal i := fun i ↦
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg)
    let x₀ : R := ∑ i : S, ((uVal i : 𝒪) * ϖ ^ (nVal i - m)) • bR i.1
    have hsum_apply : ∀ (t : Finset S) (F : S → (Module.Free.ChooseBasisIndex 𝒪 R →₀ 𝒪)) (j),
        (∑ i ∈ t, F i) j = ∑ i ∈ t, F i j := fun t F j ↦
      Finset.induction_on t rfl fun a s has ih ↦ by
        rw [Finset.sum_insert has, Finset.sum_insert has, Finsupp.add_apply, ih]
    have hx_eq : x = ϖ ^ m • x₀ := bR.repr.injective <| Finsupp.ext fun j ↦ by
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, map_sum, hsum_apply]
      by_cases hj : j ∈ S
      · rw [Finset.sum_eq_single (⟨j, hj⟩ : S)]
        · rw [map_smul, bR.repr_self, Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul,
            smul_eq_mul, mul_one, hval_eq ⟨j, hj⟩, mul_left_comm, ← pow_add,
            Nat.add_sub_of_le (hm_le ⟨j, hj⟩)]
        · intro i _ hne; rw [map_smul, bR.repr_self, Finsupp.smul_single,
            Finsupp.single_eq_of_ne (fun h ↦ hne (Subtype.ext h.symm))]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · rw [Finsupp.notMem_support_iff.mp hj, Finset.sum_eq_zero, smul_zero]
        intro i _; rw [map_smul, bR.repr_self, Finsupp.smul_single,
          Finsupp.single_eq_of_ne (fun h ↦ by subst h; exact hj i.2)]
    have hφx₀ : φ x₀ = 0 := by
      have : ∀ k : ℕ, ∀ y : R, φ (ϖ ^ k • y) = 0 → φ y = 0 := fun k ↦ by
        induction k with
        | zero => intro y hy; simpa using hy
        | succ k ih => intro y hy; rw [pow_succ', mul_smul] at hy; exact ih y (hsat _ hy)
      exact this m x₀ (hx_eq ▸ hφx)
    refine ⟨x₀, hφx₀, fun ⟨t, ht⟩ ↦ hϖ.not_isUnit ?_⟩
    have hrepr := congrArg (fun r ↦ bR.repr r i₀.1) ht
    have hL : bR.repr x₀ i₀.1 = (uVal i₀ : 𝒪) := by
      rw [map_sum, hsum_apply, Finset.sum_eq_single i₀]
      · rw [map_smul, bR.repr_self, Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul,
          mul_one, hi₀, Nat.sub_self, pow_zero, mul_one]
      · intro i _ hne; rw [map_smul, bR.repr_self, Finsupp.smul_single,
          Finsupp.single_eq_of_ne (fun h ↦ hne (Subtype.ext h.symm))]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hL, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hrepr
    exact isUnit_of_mul_isUnit_left (hrepr ▸ (uVal i₀).isUnit)
  obtain ⟨x₀, hφx₀, hx₀_prim⟩ := hprim; obtain ⟨N, hN⟩ := hlocal
  have hstep : ∀ k : ℕ, ∀ v : R, φ v = 0 → (¬ ∃ t : R, v = ϖ • t) →
      (∀ z ∈ (heckeAugIdeal π_R) ^ k, ∃ t : R, z * v = ϖ • t) →
      ∃ w : R, φ w = 0 ∧ (¬ ∃ t : R, w = ϖ • t) ∧
        ∀ y ∈ heckeAugIdeal π_R, ∃ t : R, y * w = ϖ • t := fun k ↦ by
    induction k with
    | zero => intro v _ hvp h0
              exact absurd (by simpa using h0 1 (by rw [pow_zero, Ideal.one_eq_top]; trivial)) hvp
    | succ k ih =>
      intro v hφv hvp hk
      by_cases hall : ∀ y ∈ heckeAugIdeal π_R, ∃ t : R, y * v = ϖ • t
      · exact ⟨v, hφv, hvp, hall⟩
      · push Not at hall; obtain ⟨y, hy, hyp⟩ := hall
        refine ih (y * v) (by rw [map_mul, hφv, mul_zero]) (fun ⟨t, ht⟩ ↦ hyp t ht) fun z hz ↦ ?_
        rw [← mul_assoc]
        exact hk (z * y) (pow_succ (heckeAugIdeal π_R) k ▸ Ideal.mul_mem_mul hz hy)
  obtain ⟨w, hφw, hw_prim, hw_soc⟩ := hstep N x₀ hφx₀ hx₀_prim fun z hz ↦ by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hN hz)
    exact ⟨t * x₀, by rw [← ht, Algebra.smul_def]; ring⟩
  let a : 𝒪 := τ w
  have hdiv : ∀ s : R, ϖ ∣ τ ((w - a • δ) * s) := fun s ↦ by
    have hmem : s - algebraMap 𝒪 R (π_R s) ∈ heckeAugIdeal π_R := by
      change π_R (s - algebraMap 𝒪 R (π_R s)) = 0
      rw [map_sub, π_R.commutes]; exact sub_self _
    obtain ⟨t, ht⟩ := hw_soc (s - algebraMap 𝒪 R (π_R s)) hmem
    have hws : w * s - π_R s • w = ϖ • t := by
      rw [← ht, Algebra.smul_def]; ring
    have h1 : (w - a • δ) * s = (w * s - π_R s • w) + (π_R s • w - a • (δ * s)) := by
      rw [sub_mul, Algebra.smul_mul_assoc]; abel
    rw [h1, hws, map_add, map_sub, map_smul, map_smul, map_smul, hδ_eval, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_comm (π_R s) a, sub_self, add_zero]
    exact dvd_mul_right ϖ (τ t)
  let ψ : Module.Dual 𝒪 R :=
    { toFun := fun s ↦ Classical.choose (hdiv s)
      map_add' := fun s₁ s₂ ↦ mul_left_cancel₀ hϖ.ne_zero <| by
        have h1 := Classical.choose_spec (hdiv s₁)
        have h2 := Classical.choose_spec (hdiv s₂)
        have h12 := Classical.choose_spec (hdiv (s₁ + s₂))
        calc ϖ * Classical.choose (hdiv (s₁ + s₂))
            = τ ((w - a • δ) * (s₁ + s₂)) := h12.symm
          _ = τ ((w - a • δ) * s₁) + τ ((w - a • δ) * s₂) := by rw [mul_add, map_add]
          _ = ϖ * (Classical.choose (hdiv s₁) + Classical.choose (hdiv s₂)) := by
                conv_lhs => rw [h1, h2]
                ring
      map_smul' := fun c s ↦ mul_left_cancel₀ hϖ.ne_zero <| by
        have h1 := Classical.choose_spec (hdiv s)
        have hc := Classical.choose_spec (hdiv (c • s))
        rw [RingHom.id_apply, smul_eq_mul]
        calc ϖ * Classical.choose (hdiv (c • s))
            = τ ((w - a • δ) * (c • s)) := hc.symm
          _ = c * τ ((w - a • δ) * s) := by
                rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
          _ = ϖ * (c * Classical.choose (hdiv s)) := by
                conv_lhs => rw [h1]
                ring }
  let t₀ : R := Φ.symm ψ
  have hwt : w - a • δ = ϖ • t₀ := Φ.injective <| LinearMap.ext fun s ↦ by
    rw [hΦ, map_smul, LinearMap.smul_apply, hΦ, smul_eq_mul,
      show τ (t₀ * s) = ψ s from LinearMap.congr_fun (Φ.apply_symm_apply ψ) s]
    exact Classical.choose_spec (hdiv s)
  have ha_unit : IsUnit a := by
    by_contra hna
    have hm := (IsLocalRing.mem_maximalIdeal a).mpr hna
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
      Ideal.mem_span_singleton] at hm
    obtain ⟨a', ha'⟩ := hm
    exact hw_prim ⟨t₀ + a' • δ, by rw [smul_add, ← hwt, smul_smul, ← ha']; abel⟩
  let z𝕋 : 𝕋 := φ (-((↑ha_unit.unit⁻¹ : 𝒪) • t₀))
  have hφδ : φ δ = ϖ • z𝕋 := by
    have hδeq : δ = (↑ha_unit.unit⁻¹ : 𝒪) • w + ϖ • (-((↑ha_unit.unit⁻¹ : 𝒪) • t₀)) := calc
      δ = (↑ha_unit.unit⁻¹ : 𝒪) • (a • δ) := by rw [smul_smul, ha_unit.val_inv_mul, one_smul]
      _ = (↑ha_unit.unit⁻¹ : 𝒪) • (w - ϖ • t₀) := by
            rw [show a • δ = w - ϖ • t₀ by linear_combination -hwt]
      _ = _ := by rw [smul_sub, smul_neg, smul_comm, sub_eq_add_neg]
    rw [hδeq, map_add, map_smul, map_smul, hφw, smul_zero, zero_add]
  have hz𝕋_ann : z𝕋 ∈ (heckeAugIdeal π).annihilator := by
    rw [Submodule.mem_annihilator]; intro y hy; obtain ⟨x, rfl⟩ := hφ y
    have hx : x ∈ heckeAugIdeal π_R := by
      change π_R x = 0; rw [← hcomm, AlgHom.comp_apply]; exact hy
    have h0 : ϖ • (φ x * z𝕋) = 0 := by
      rw [← Algebra.mul_smul_comm, ← hφδ, ← map_mul, mul_comm,
        show δ * x = 0 from Submodule.mem_annihilator.mp hδ_ann x hx, map_zero]
    rw [smul_eq_mul, mul_comm]; exact (smul_eq_zero.mp h0).resolve_left hϖ.ne_zero
  refine lt_of_le_of_ne (hidaCongruenceIdeal_le_of_surjective φ hφ π_R π hcomm) fun heq ↦ ?_
  have hη_le : hidaCongruenceIdeal π ≤ Ideal.span {ϖ} * hidaCongruenceIdeal π := by
    conv_lhs => rw [← heq, hηR_eq]
    rw [Ideal.span_le, Set.singleton_subset_iff]
    rw [show π_R δ = ϖ * π z𝕋 by rw [← hcomm, AlgHom.comp_apply, hφδ, map_smul, smul_eq_mul]]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self ϖ)
      (hidaCongruenceIdeal_eq_map π ▸ Ideal.mem_map_of_mem π.toRingHom hz𝕋_ann)
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hη_ne hϖ
  rw [hm, Ideal.span_singleton_mul_span_singleton, ← pow_succ'] at hη_le
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hη_le (Ideal.mem_span_singleton_self _))
  have hϖq : ϖ * q = 1 := mul_left_cancel₀ (pow_ne_zero m hϖ.ne_zero) <| by
    calc ϖ ^ m * (ϖ * q) = ϖ ^ (m + 1) * q := by rw [pow_succ]; ring
      _ = ϖ ^ m * 1 := by rw [← hq, mul_one]
  exact hϖ.not_isUnit ⟨⟨ϖ, q, hϖq, mul_comm ϖ q ▸ hϖq⟩, rfl⟩

private theorem local_aug_pow_le_uniformizer
    {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {c : ℕ} (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    [Module.Finite 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    (π_R : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] 𝒪)
    (hπX : ∀ j : Fin c,
      π_R (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPowerSeries.X j)) = 0)
    (ϖ : 𝒪) (hϖ : Irreducible ϖ) :
    ∃ N : ℕ, (heckeAugIdeal π_R) ^ N ≤
      Ideal.span {algebraMap 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) ϖ} := by
  let J := Ideal.span (Set.range f); let R := MvPowerSeries (Fin c) 𝒪 ⧸ J
  have _ : Nontrivial R :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := 𝒪) (by simpa using congrArg π_R h)⟩⟩
  have _ : IsLocalRing R := IsLocalRing.of_nonunits_add fun {a b} ha hb hu ↦ by
    obtain ⟨ga, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨gb, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hsum : ¬ IsUnit (MvPowerSeries.constantCoeff (ga + gb)) := by
      rw [map_add]; exact IsLocalRing.nonunits_add
        (fun h ↦ ha ((MvPowerSeries.isUnit_iff_constantCoeff.mpr h).map (Ideal.Quotient.mk J)))
        (fun h ↦ hb ((MvPowerSeries.isUnit_iff_constantCoeff.mpr h).map (Ideal.Quotient.mk J)))
    exact hsum (by
      rw [← π_mk_eq_constantCoeff π_R hπX (ga + gb), map_add]; exact hu.map π_R.toRingHom)
  let Iϖ : Ideal R := Ideal.span {algebraMap 𝒪 R ϖ}; let Rbar := R ⧸ Iϖ
  let k := 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪
  have hnt : Nontrivial Rbar := ⟨⟨0, 1, fun h ↦ by
    have h1 : (1 : R) ∈ Iϖ := by
      have := Ideal.Quotient.eq_zero_iff_mem.mp h.symm; simpa using this
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp h1
    have h1' : π_R q * ϖ = 1 := by
      have := congrArg π_R hq; rwa [map_mul, π_R.commutes, map_one] at this
    exact hϖ.not_isUnit ⟨⟨ϖ, π_R q, mul_comm (π_R q) ϖ ▸ h1', h1'⟩, rfl⟩⟩⟩
  have _ : IsLocalRing Rbar :=
    let _ := hnt; IsLocalRing.of_surjective' (Ideal.Quotient.mk Iϖ) Ideal.Quotient.mk_surjective
  let liftHom : k →+* Rbar := Ideal.Quotient.lift (IsLocalRing.maximalIdeal 𝒪)
    ((Ideal.Quotient.mk Iϖ).comp (algebraMap 𝒪 R)) fun a ha ↦ by
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
        Ideal.mem_span_singleton] at ha
      obtain ⟨b, rfl⟩ := ha
      change Ideal.Quotient.mk Iϖ (algebraMap 𝒪 R (ϖ * b)) = 0
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  let _ : Algebra k Rbar := liftHom.toAlgebra
  have _ : IsScalarTower 𝒪 k Rbar := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change Ideal.Quotient.mk Iϖ (algebraMap 𝒪 R x) =
      liftHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪) x)
    exact (Ideal.Quotient.lift_mk (IsLocalRing.maximalIdeal 𝒪)
      ((Ideal.Quotient.mk Iϖ).comp (algebraMap 𝒪 R)) _).symm
  let _ : Field k := Ideal.Quotient.field (IsLocalRing.maximalIdeal 𝒪)
  have _ : Module.Finite k Rbar := Module.Finite.of_restrictScalars_finite 𝒪 k Rbar
  have _ : IsArtinianRing Rbar := IsArtinianRing.of_finite k Rbar
  obtain ⟨N, hN⟩ : IsNilpotent (IsLocalRing.maximalIdeal Rbar) :=
    IsLocalRing.ringJacobson_eq_maximalIdeal Rbar ▸ IsArtinianRing.isNilpotent_jacobson Rbar
  refine ⟨N, fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  have hmap_le : Ideal.map (Ideal.Quotient.mk Iϖ) (heckeAugIdeal π_R) ≤
      IsLocalRing.maximalIdeal Rbar := by
    rw [Ideal.map_le_iff_le_comap]; intro y hy
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
    obtain ⟨z, hz⟩ := hu.exists_right_inv; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_mul, map_one, hz, sub_self] :
        Ideal.Quotient.mk Iϖ (y * r - 1) = 0))
    have h0 := congrArg π_R hq
    rw [map_mul, π_R.commutes, map_sub, map_mul, show π_R y = 0 from hy, zero_mul, zero_sub,
      map_one] at h0
    have h1' : (-π_R q) * ϖ = 1 := by linear_combination -h0
    exact hϖ.not_isUnit ⟨⟨ϖ, -π_R q, mul_comm (-π_R q) ϖ ▸ h1', h1'⟩, rfl⟩
  have hpow : Ideal.Quotient.mk Iϖ x ∈ IsLocalRing.maximalIdeal Rbar ^ N := by
    have hmem := Ideal.mem_map_of_mem (Ideal.Quotient.mk Iϖ) hx
    rw [Ideal.map_pow] at hmem; exact Ideal.pow_right_mono hmap_le N hmem
  rwa [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at hpow

/-- **Symplectic Wiles Numerical Criterion**: for a finite free Gorenstein balanced presentation
$R = \mathcal{O}\llbracket X_0, \dots, X_{c-1}\rrbracket / (f_0, \dots, f_{c-1})$ surjecting via
$\varphi : R \twoheadrightarrow \mathbb{T}$ onto a reduced finite free $\mathcal{O}$-algebra
$\mathbb{T}$ with $\pi \circ \varphi = \pi_R$:
1. $\mathrm{length}_{\mathcal{O}}(\mathcal{O} / \eta_{\mathbb{T}}) \le
   \mathrm{length}_{\mathcal{O}}(I_R / I_R^2)$;
2. Equality holds **if and only if** $\varphi$ is bijective;
3. Equality yields $R \simeq_{\mathcal{O}} \mathbb{T}$, `IsReduced R`, and
   $\eta_{\mathbb{T}} = (\det(\partial f / \partial X(0))) \neq \bot$. -/
theorem sympWiles_numerical_criterion_iff
    {𝒪 𝕋 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [CommRing 𝕋] [Algebra 𝒪 𝕋] [Module.Finite 𝒪 𝕋] [Module.Free 𝒪 𝕋] [IsReduced 𝕋]
    {c : ℕ} (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    [Module.Finite 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    [Module.Free 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    (hGor : IsGorensteinOverDVR 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)))
    (φ : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] 𝕋)
    (hφ : Function.Surjective φ)
    (π_R : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] 𝒪)
    (π : 𝕋 →ₐ[𝒪] 𝒪) (hcomm : π.comp φ = π_R)
    (hf0 : ∀ i : Fin c, MvPowerSeries.constantCoeff (f i) = 0)
    (hπX : ∀ j : Fin c,
      π_R (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPowerSeries.X j)) = 0) :
    (Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π) ≤
      Module.length 𝒪 (Ideal.Cotangent (heckeAugIdeal π_R))) ∧
    (Module.length 𝒪 (Ideal.Cotangent (heckeAugIdeal π_R)) =
      Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π) ↔ Function.Bijective φ) ∧
    (Module.length 𝒪 (Ideal.Cotangent (heckeAugIdeal π_R)) =
      Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π) →
      IsReduced (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) ∧
        hidaCongruenceIdeal π ≠ ⊥ ∧
        hidaCongruenceIdeal π = Ideal.span {(sympJacMatrix f).det} ∧
        ∃ e : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) ≃ₐ[𝒪] 𝕋,
          e.toAlgHom = φ) := by
  let R := MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)
  have hineq := sympWiles_numerical_inequality f φ hφ π_R π hcomm hf0 hπX
  have hη_ne_fin := hidaCongruenceIdeal_ne_bot_of_isReduced π
  have hη_of_bij : Function.Bijective φ → IsReduced R ∧ hidaCongruenceIdeal π_R =
      hidaCongruenceIdeal π := fun hbij ↦ by
    let e : R ≃ₐ[𝒪] 𝕋 := AlgEquiv.ofBijective φ hbij
    have hback : π_R.comp e.symm.toAlgHom = π := AlgHom.ext fun t ↦ by
      rw [AlgHom.comp_apply, ← hcomm, AlgHom.comp_apply]
      exact congrArg π (e.apply_symm_apply t)
    exact ⟨⟨fun r ⟨n, hn⟩ ↦
        e.injective (by
          rw [map_zero]
          exact eq_zero_of_pow_eq_zero (n := n) (by rw [← map_pow, hn, map_zero]))⟩,
      le_antisymm (hidaCongruenceIdeal_le_of_surjective φ hφ π_R π hcomm)
        (hidaCongruenceIdeal_le_of_surjective e.symm.toAlgHom e.symm.surjective π π_R hback)⟩
  have hiff : Module.length 𝒪 (Ideal.Cotangent (heckeAugIdeal π_R)) =
      Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π) ↔ Function.Bijective φ := by
    refine ⟨fun heq ↦ ⟨?_, hφ⟩, fun hbij ↦ ?_⟩
    · by_contra hninj
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
      have hlt := gorenstein_strict_drop_of_not_injective hGor ϖ hϖ φ hφ π_R π hcomm
        (local_aug_pow_le_uniformizer f π_R hπX ϖ hϖ) hη_ne_fin.1 hninj
      have hlen_lt : Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π) <
          Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π_R) := lt_of_le_of_ne
        (dvr_ideal_le_iff_length_quot_ge.mp hlt.le) fun heq_len ↦
        hlt.ne (le_antisymm hlt.le (dvr_ideal_le_iff_length_quot_ge.mpr heq_len.ge))
      have hlen_R := sympWiles_numerical_inequality f (AlgHom.id 𝒪 R) Function.surjective_id
        π_R π_R (AlgHom.ext fun _ ↦ rfl) hf0 hπX
      exact (lt_of_lt_of_le hlen_lt hlen_R).ne heq.symm
    · obtain ⟨hred, hη_eq⟩ := hη_of_bij hbij
      let _ : IsReduced R := hred
      rw [(completeIntersection_cotangent_length_eq_hidaCongruence f π_R hf0 hπX).2, hη_eq]
  refine ⟨hineq, hiff, fun heq ↦ ?_⟩
  have hbij := hiff.mp heq
  obtain ⟨hred, hη_eq⟩ := hη_of_bij hbij
  let _ : IsReduced R := hred
  exact ⟨hred, hη_ne_fin.1,
    hη_eq.symm.trans (hidaCongruenceIdeal_eq_span_linear_det f π_R hf0 hπX).2,
    ⟨AlgEquiv.ofBijective φ hbij, rfl⟩⟩

/-- **Cotangent--Selmer Length Criterion**: combining `sympWiles_numerical_criterion_iff` with an
`𝒪`-linear identification `eSel : Ideal.Cotangent (heckeAugIdeal π_R) ≃ₗ[𝒪] SelmerDual`. -/
theorem sympWiles_selmer_length_criterion_iff
    {𝒪 𝕋 SelmerDual : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [CommRing 𝕋] [Algebra 𝒪 𝕋] [Module.Finite 𝒪 𝕋] [Module.Free 𝒪 𝕋] [IsReduced 𝕋]
    [AddCommGroup SelmerDual] [Module 𝒪 SelmerDual]
    {c : ℕ} (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    [Module.Finite 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    [Module.Free 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    (hGor : IsGorensteinOverDVR 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)))
    (φ : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] 𝕋)
    (hφ : Function.Surjective φ)
    (π_R : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] 𝒪)
    (π : 𝕋 →ₐ[𝒪] 𝒪) (hcomm : π.comp φ = π_R)
    (hf0 : ∀ i : Fin c, MvPowerSeries.constantCoeff (f i) = 0)
    (hπX : ∀ j : Fin c,
      π_R (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPowerSeries.X j)) = 0)
    (eSel : Ideal.Cotangent (heckeAugIdeal π_R) ≃ₗ[𝒪] SelmerDual) :
    Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π) ≤ Module.length 𝒪 SelmerDual ∧
      (Module.length 𝒪 SelmerDual = Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π) ↔
        Function.Bijective φ) := by
  have hw := sympWiles_numerical_criterion_iff f hGor φ hφ π_R π hcomm hf0 hπX
  rw [← eSel.length_eq]; exact ⟨hw.1, hw.2.1⟩

end SymplecticWilesNumericalCriterion

/-! ### 2. Ground Realizations and Sharpness Counterexamples -/

section GroundAndSharpness

/-- Rank-$2$ congruent-pair Hecke ring `{(a, b) ∈ ℤ_[p] × ℤ_[p] | p ∣ (b - a)}` modeling
`ℤ_[p]⟦X⟧ / (X² - p X)`. -/
def padicCongruentPair (p : ℕ) [Fact p.Prime] : Subalgebra ℤ_[p] (ℤ_[p] × ℤ_[p]) where
  carrier := { q | (p : ℤ_[p]) ∣ (q.2 - q.1) }
  mul_mem' := fun {x y} ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨x.2 * v + u * y.1, by
    change x.2 * y.2 - x.1 * y.1 = (p : ℤ_[p]) * (x.2 * v + u * y.1)
    linear_combination x.2 * hv + y.1 * hu⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun {x y} ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, by
    change (x.2 + y.2) - (x.1 + y.1) = (p : ℤ_[p]) * (u + v); linear_combination hu + hv⟩
  zero_mem' := ⟨0, by simp⟩
  algebraMap_mem' _ := ⟨0, by simp⟩

/-- Membership characterization for `padicCongruentPair p`. -/
@[simp] theorem mem_padicCongruentPair_iff {p : ℕ} [Fact p.Prime] {q : ℤ_[p] × ℤ_[p]} :
    q ∈ padicCongruentPair p ↔ (p : ℤ_[p]) ∣ (q.2 - q.1) := Iff.rfl

private theorem length_hida_id_eq_zero (p : ℕ) [Fact p.Prime] :
    Module.length ℤ_[p] (ℤ_[p] ⧸ hidaCongruenceIdeal (AlgHom.id ℤ_[p] ℤ_[p])) = 0 := by
  have h1 : (1 : ℤ_[p]) ∈ (heckeAugIdeal (AlgHom.id ℤ_[p] ℤ_[p])).annihilator := by
    rw [Submodule.mem_annihilator]; intro y hy; rw [smul_eq_mul, one_mul]; exact hy
  have htop : hidaCongruenceIdeal (AlgHom.id ℤ_[p] ℤ_[p]) = ⊤ := eq_top_iff.mpr fun a _ ↦ by
    rw [hidaCongruenceIdeal_eq_map]
    simpa using Ideal.mul_mem_left _ a (Ideal.mem_map_of_mem (AlgHom.id ℤ_[p] ℤ_[p]).toRingHom h1)
  rw [htop]
  have _ : Subsingleton (ℤ_[p] ⧸ (⊤ : Ideal ℤ_[p])) := ⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact Ideal.Quotient.eq.mpr trivial⟩
  exact Module.length_eq_zero_iff.mpr inferInstance

/-- **Ground Realization 1 (Balanced Symplectic Oddness & Selmer Balance at `ℓ = 11`)**:
`dim H¹_f = 4 = dim (ad⁰)^{c = +1}`, `dim (ad⁰)^{c = -1} = 6`, and exact balance `4 - 4 = 0`. -/
theorem ground_siegelTangentSelmer_odd_balance_l11 :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    ∃ hM : IsSymplecticFontaineLaffaille groundSympFLWeight63,
      IsSymplecticSimilitude4 (sympComplexConj (ZMod 11)) (-1) ∧
      Module.finrank (ZMod 11) (sp4ConjPlus (ZMod 11) (sympComplexConj (ZMod 11))) = 4 ∧
      Module.finrank (ZMod 11) (sp4ConjMinus (ZMod 11) (sympComplexConj (ZMod 11))) = 6 ∧
      Module.finrank (ZMod 11) (sp4FLH1f groundSympFLWeight63 hM) = 4 ∧
      ((Module.finrank (ZMod 11) (sp4FLH1f groundSympFLWeight63 hM) : ℤ) -
        (Module.finrank (ZMod 11) (sp4ConjPlus (ZMod 11) (sympComplexConj (ZMod 11))) : ℤ) =
        0) := by
  intro _
  have h2 : (2 : ZMod 11) ≠ 0 := by decide
  obtain ⟨hM, _, _, _, _, hH0, hH1f, _⟩ := ground_siegelFontaineLaffaille_weight63_l11
  have hodd := sp4_odd_complexConj_eigenspaces (ZMod 11) h2
  have hbal := symp_wiles_greenberg_balanced_euler_char h2 groundSympFLWeight63 hM
    (S := {11}) (by decide) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ rfl) 0 0 0 0 rfl rfl (by
      rw [hH0, hH1f, hodd.2.2.2.1]; simp)
  exact ⟨hM, hodd.2.2.1, hodd.2.2.2.1, hodd.2.2.2.2.1, hH1f, hbal.2.1 hH0⟩

/-- **Ground Realization 2 (`ℤ_[11]` Wiles Numerical Equality & Strict-Drop Sharpness)**:
witnesses `sympWiles_numerical_criterion_iff` equality on `ℤ_[11]⟦X₀⟧/(X₀)`, exact Gorenstein
equality `length(I_{R11}/I_{R11}²) = length(ℤ_[11]/(11)) = 1` on `padicCongruentPair 11`, and
strict drop `0 < 1` under the proper surjection `R11 ↠ ℤ_[11]`. -/
theorem ground_padic11_wiles_numerical_criterion_and_sharpness :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let R11 := padicCongruentPair 11
    let π1 : R11 →ₐ[ℤ_[11]] ℤ_[11] := (AlgHom.fst ℤ_[11] ℤ_[11] ℤ_[11]).comp R11.val
    (∃ (f : Fin 1 → MvPowerSeries (Fin 1) ℤ_[11])
      (π0 : (MvPowerSeries (Fin 1) ℤ_[11] ⧸ Ideal.span (Set.range f)) →ₐ[ℤ_[11]] ℤ_[11]),
      IsGorensteinOverDVR ℤ_[11] (MvPowerSeries (Fin 1) ℤ_[11] ⧸ Ideal.span (Set.range f)) ∧
      Module.length ℤ_[11] (Ideal.Cotangent (heckeAugIdeal π0)) =
        Module.length ℤ_[11] (ℤ_[11] ⧸ hidaCongruenceIdeal π0)) ∧
    IsGorensteinOverDVR ℤ_[11] R11 ∧
    hidaCongruenceIdeal π1 = Ideal.span {(11 : ℤ_[11])} ∧
    Module.length ℤ_[11] (ℤ_[11] ⧸ hidaCongruenceIdeal π1) = 1 ∧
    Module.length ℤ_[11] (Ideal.Cotangent (heckeAugIdeal π1)) = 1 ∧
    (¬ Function.Injective π1) ∧
    Module.length ℤ_[11] (ℤ_[11] ⧸ hidaCongruenceIdeal (AlgHom.id ℤ_[11] ℤ_[11])) <
      Module.length ℤ_[11] (Ideal.Cotangent (heckeAugIdeal π1)) := by
  intro _ R11 π1
  have h11_irr : Irreducible (11 : ℤ_[11]) := PadicInt.irreducible_p
  have h11_ne : (11 : ℤ_[11]) ≠ 0 := h11_irr.ne_zero
  have hpart1 : ∃ (f : Fin 1 → MvPowerSeries (Fin 1) ℤ_[11])
      (π0 : (MvPowerSeries (Fin 1) ℤ_[11] ⧸ Ideal.span (Set.range f)) →ₐ[ℤ_[11]] ℤ_[11]),
      IsGorensteinOverDVR ℤ_[11] (MvPowerSeries (Fin 1) ℤ_[11] ⧸ Ideal.span (Set.range f)) ∧
      Module.length ℤ_[11] (Ideal.Cotangent (heckeAugIdeal π0)) =
        Module.length ℤ_[11] (ℤ_[11] ⧸ hidaCongruenceIdeal π0) := by
    let f : Fin 1 → MvPowerSeries (Fin 1) ℤ_[11] := fun _ ↦ MvPowerSeries.X 0
    let J := Ideal.span (Set.range f)
    let cAlg : MvPowerSeries (Fin 1) ℤ_[11] →ₐ[ℤ_[11]] ℤ_[11] :=
      { MvPowerSeries.constantCoeff with commutes' := fun a ↦ MvPowerSeries.constantCoeff_C a }
    have hker : ∀ g ∈ J, cAlg g = 0 := fun g hg ↦
      Submodule.span_induction (fun _ ⟨_, h⟩ ↦ by subst h; exact MvPowerSeries.constantCoeff_X 0)
        rfl (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun u _ _ ha ↦ by change cAlg (u * _) = 0; rw [map_mul, ha, mul_zero]) hg
    let π0 := Ideal.Quotient.liftₐ J cAlg hker
    have hbij : Function.Bijective π0 := ⟨fun x y hxy ↦ by
      obtain ⟨gx, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨gy, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h0 : MvPowerSeries.constantCoeff (gx - gy) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hxy
      rw [Ideal.Quotient.eq, eq_C_add_sum_divX' (gx - gy), h0, map_zero, zero_add, Fin.sum_univ_one]
      exact Ideal.mul_mem_left J _ (Ideal.subset_span ⟨0, rfl⟩),
      fun a ↦ ⟨algebraMap ℤ_[11] _ a, π0.commutes a⟩⟩
    let e0 := AlgEquiv.ofBijective π0 hbij
    let _ : Module.Finite ℤ_[11] (MvPowerSeries (Fin 1) ℤ_[11] ⧸ J) :=
      Module.Finite.equiv e0.toLinearEquiv.symm
    let _ : Module.Free ℤ_[11] (MvPowerSeries (Fin 1) ℤ_[11] ⧸ J) :=
      Module.Free.of_equiv e0.toLinearEquiv.symm
    have hGor0 : IsGorensteinOverDVR ℤ_[11] (MvPowerSeries (Fin 1) ℤ_[11] ⧸ J) :=
      ⟨π0.toLinearMap, fun _ _ h ↦ hbij.1 (by simpa using LinearMap.congr_fun h 1),
        fun ψ ↦ ⟨e0.symm (ψ 1), LinearMap.ext fun s ↦ by
          have hs : s = π0 s • (1 : MvPowerSeries (Fin 1) ℤ_[11] ⧸ J) := hbij.1 <| by
            rw [map_smul, map_one, smul_eq_mul, mul_one]
          change π0 (e0.symm (ψ 1) * s) = ψ s
          rw [map_mul, show π0 (e0.symm (ψ 1)) = ψ 1 from e0.apply_symm_apply (ψ 1), mul_comm]
          conv_rhs => rw [hs]
          rw [map_smul, smul_eq_mul]⟩⟩
    have hcrit := sympWiles_numerical_criterion_iff f hGor0 π0 hbij.2 π0
      (AlgHom.id ℤ_[11] ℤ_[11]) (by ext; rfl) (fun _ ↦ MvPowerSeries.constantCoeff_X 0)
      (fun j ↦ by fin_cases j; exact MvPowerSeries.constantCoeff_X 0)
    have hη_eq : hidaCongruenceIdeal π0 = hidaCongruenceIdeal (AlgHom.id ℤ_[11] ℤ_[11]) :=
      le_antisymm (hidaCongruenceIdeal_le_of_surjective π0 hbij.2 π0 _ (AlgHom.ext fun _ ↦ rfl))
        (hidaCongruenceIdeal_le_of_surjective e0.symm.toAlgHom e0.symm.surjective _ π0
          (AlgHom.ext fun a ↦ e0.apply_symm_apply a))
    exact ⟨f, π0, hGor0, (hcrit.2.1.mpr hbij).trans (by rw [hη_eq])⟩
  let cCoord : R11 → ℤ_[11] :=
    fun q ↦ Classical.choose (show (11 : ℤ_[11]) ∣ (q.1.2 - q.1.1) from q.2)
  have hcCoord : ∀ q : R11, q.1.2 - q.1.1 = (11 : ℤ_[11]) * cCoord q :=
    fun q ↦ Classical.choose_spec (show (11 : ℤ_[11]) ∣ (q.1.2 - q.1.1) from q.2)
  let e1 : R11 := ⟨(0, 11), ⟨1, by simp⟩⟩
  have hdecomp : ∀ q : R11, q = q.1.1 • (1 : R11) + cCoord q • e1 := fun q ↦
    Subtype.ext <| Prod.ext (by simp [e1]) (by
      change q.1.2 = q.1.1 * 1 + cCoord q * 11; linear_combination hcCoord q)
  have he1_sq : e1 * e1 = (11 : ℤ_[11]) • e1 := Subtype.ext <| Prod.ext (by simp [e1]) rfl
  let τ : R11 →ₗ[ℤ_[11]] ℤ_[11] :=
    { toFun := cCoord
      map_add' := fun x y ↦ mul_left_cancel₀ h11_ne <| by
        rw [mul_add, ← hcCoord x, ← hcCoord y, ← hcCoord (x + y)]
        change (x.1.2 + y.1.2) - (x.1.1 + y.1.1) = (x.1.2 - x.1.1) + (y.1.2 - y.1.1); ring
      map_smul' := fun a x ↦ mul_left_cancel₀ h11_ne <| by
        rw [RingHom.id_apply, smul_eq_mul, mul_left_comm, ← hcCoord x, ← hcCoord (a • x)]
        change a * x.1.2 - a * x.1.1 = a * (x.1.2 - x.1.1); ring }
  have hτ1 : τ 1 = 0 := mul_left_cancel₀ h11_ne <| by
    change (11 : ℤ_[11]) * cCoord 1 = 11 * 0; rw [← hcCoord 1, mul_zero]; exact sub_self 1
  have hτe1 : τ e1 = 1 := mul_left_cancel₀ h11_ne <| by
    change (11 : ℤ_[11]) * cCoord e1 = 11 * 1; rw [← hcCoord e1, mul_one]; simp [e1]
  have hτ_mul_e1 : ∀ q : R11, τ (q * e1) = q.1.1 + 11 * cCoord q := fun q ↦ by
    conv_lhs => rw [hdecomp q]
    rw [add_mul, Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, he1_sq, map_add, map_smul,
      map_smul, map_smul, hτe1, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  have hGor11 : IsGorensteinOverDVR ℤ_[11] R11 := ⟨τ, fun x y hxy ↦ by
    have hc : cCoord x = cCoord y := by
      have h1 := LinearMap.congr_fun hxy 1; change τ (x * 1) = τ (y * 1) at h1
      rwa [mul_one, mul_one] at h1
    have ha : x.1.1 = y.1.1 := by
      have h2 := LinearMap.congr_fun hxy e1; change τ (x * e1) = τ (y * e1) at h2
      rw [hτ_mul_e1, hτ_mul_e1, hc] at h2; linear_combination h2
    rw [hdecomp x, hdecomp y, ha, hc],
    fun ψ ↦ ⟨(ψ e1 - 11 * ψ 1) • (1 : R11) + ψ 1 • e1, LinearMap.ext fun s ↦ by
      let r : R11 := (ψ e1 - 11 * ψ 1) • (1 : R11) + ψ 1 • e1
      change τ (r * s) = ψ s
      conv_lhs => rw [hdecomp s]
      conv_rhs => rw [hdecomp s]
      rw [map_add, map_smul, map_smul, mul_add, mul_smul_comm, mul_smul_comm, mul_one,
        map_add, map_smul, map_smul, show τ r = ψ 1 by simp [r, map_add, map_smul, hτ1, hτe1],
        show τ (r * e1) = ψ e1 by
          dsimp only [r]; rw [add_mul, Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc,
            he1_sq, map_add, map_smul, map_smul, map_smul, hτe1, smul_eq_mul, smul_eq_mul,
            smul_eq_mul]; ring]⟩⟩
  have hI1_eq : ∀ q : R11, q ∈ heckeAugIdeal π1 ↔ ∃ c : ℤ_[11], q = c • e1 := fun q ↦
    ⟨fun hq ↦ ⟨cCoord q, by
      have h0 : q.1.1 = 0 := hq; conv_lhs => rw [hdecomp q]; rw [h0, zero_smul, zero_add]⟩,
     fun ⟨c, hc⟩ ↦ by rw [hc]; change c * 0 = 0; simp⟩
  have hη1 : hidaCongruenceIdeal π1 = Ideal.span {(11 : ℤ_[11])} := le_antisymm (by
    rw [hidaCongruenceIdeal_eq_map, Ideal.map_le_iff_le_comap]; intro z hz
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    have hze1 : z * e1 = 0 := by simpa [smul_eq_mul, mul_comm] using
      Submodule.mem_annihilator.mp hz e1 ((hI1_eq e1).mpr ⟨1, (one_smul _ _).symm⟩)
    have hz2 : z.1.2 = 0 := mul_right_cancel₀ h11_ne <| by
      simpa [e1] using congrArg (fun q : R11 ↦ q.1.2) hze1
    refine ⟨-cCoord z, ?_⟩
    have hcz := hcCoord z; rw [hz2, zero_sub] at hcz; change z.1.1 = 11 * -cCoord z
    linear_combination -hcz)
    (by rw [Ideal.span_le, Set.singleton_subset_iff, hidaCongruenceIdeal_eq_map]
        let δ1 : R11 := ⟨(11, 0), ⟨-1, by simp⟩⟩
        rw [show (11 : ℤ_[11]) = π1.toRingHom δ1 from rfl]
        exact Ideal.mem_map_of_mem π1.toRingHom (by
          rw [Submodule.mem_annihilator]; intro y hy; obtain ⟨c, rfl⟩ := (hI1_eq y).mp hy
          exact Subtype.ext <| Prod.ext (by simp [δ1, e1]) (by simp [δ1, e1])))
  have hmax11 := (IsDiscreteValuationRing.irreducible_iff_uniformizer (11 : ℤ_[11])).mp h11_irr
  have hlen_η1 : Module.length ℤ_[11] (ℤ_[11] ⧸ hidaCongruenceIdeal π1) = 1 := by
    rw [hη1, ← hmax11]; exact dvr_length_quot_maximalIdeal ℤ_[11]
  have hlen_cot1 : Module.length ℤ_[11] (Ideal.Cotangent (heckeAugIdeal π1)) = 1 := by
    let I1 := heckeAugIdeal π1
    let fwd : I1 →ₗ[ℤ_[11]] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11])}) :=
      (Ideal.Quotient.mkₐ ℤ_[11] (Ideal.span {(11 : ℤ_[11])})).toLinearMap.comp
        (τ.comp (I1.restrictScalars ℤ_[11]).subtype)
    have hker_fwd : (I1 • ⊤ : Submodule R11 I1).restrictScalars ℤ_[11] ≤ LinearMap.ker fwd :=
      fun z hz ↦ by
        rw [Submodule.restrictScalars_mem] at hz; rw [LinearMap.mem_ker]
        refine Submodule.smul_induction_on hz (fun t ht y _ ↦ ?_)
          (fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        obtain ⟨cx, hcx⟩ := (hI1_eq t).mp ht; obtain ⟨cy, hcy⟩ := (hI1_eq y.1).mp y.2
        change Ideal.Quotient.mk (Ideal.span {(11 : ℤ_[11])}) (τ (t * y.1)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hcx, hcy,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, he1_sq, map_smul, map_smul,
          map_smul, hτe1, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
        exact ⟨cx * cy, by ring⟩
    let qFwd : I1.Cotangent →ₗ[ℤ_[11]] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11])}) :=
      Submodule.liftQ ((I1 • ⊤ : Submodule R11 I1).restrictScalars ℤ_[11]) fwd hker_fwd
    let bwd0 : ℤ_[11] →ₗ[ℤ_[11]] I1.Cotangent :=
      { toFun := fun c ↦ I1.toCotangent ⟨c • e1, (hI1_eq _).mpr ⟨c, rfl⟩⟩
        map_add' := fun a b ↦ by rw [← map_add]; congr 1; exact Subtype.ext (add_smul a b e1)
        map_smul' := fun a c ↦ by
          rw [RingHom.id_apply, ← LinearMap.map_smul_of_tower]; congr 1
          exact Subtype.ext (mul_smul a c e1) }
    let qBwd := Submodule.liftQ (Ideal.span {(11 : ℤ_[11])}) bwd0 (by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change I1.toCotangent ⟨(11 : ℤ_[11]) • e1, _⟩ = 0
      rw [Ideal.toCotangent_eq_zero]
      change (11 : ℤ_[11]) • e1 ∈ I1 ^ 2
      rw [← he1_sq, sq]
      exact Ideal.mul_mem_mul ((hI1_eq e1).mpr ⟨1, (one_smul _ _).symm⟩)
        ((hI1_eq e1).mpr ⟨1, (one_smul _ _).symm⟩))
    let eCot1 : I1.Cotangent ≃ₗ[ℤ_[11]] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11])}) :=
      LinearEquiv.ofLinearMap qFwd qBwd
        (LinearMap.ext fun x ↦ by
          obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk _ (τ (c • e1)) = Ideal.Quotient.mk _ c
          rw [map_smul, hτe1, smul_eq_mul, mul_one])
        (LinearMap.ext fun q ↦ by
          obtain ⟨⟨z, hz⟩, rfl⟩ := I1.toCotangent_surjective q
          obtain ⟨c, rfl⟩ := (hI1_eq z).mp hz
          change I1.toCotangent ⟨τ (c • e1) • e1, _⟩ = I1.toCotangent ⟨c • e1, hz⟩
          congr 1; apply Subtype.ext
          change τ (c • e1) • e1 = c • e1
          rw [map_smul, hτe1, smul_eq_mul, mul_one])
    rw [eCot1.length_eq, ← hmax11]; exact dvr_length_quot_maximalIdeal ℤ_[11]
  have hninj1 : ¬ Function.Injective π1 := fun hinj ↦
    h11_ne (congrArg (fun q : R11 ↦ q.1.2) (hinj (show π1 e1 = π1 0 from rfl)))
  exact ⟨hpart1, hGor11, hη1, hlen_η1, hlen_cot1, hninj1,
    by rw [length_hida_id_eq_zero 11, hlen_cot1]; decide⟩

/-- **Sharpness Counterexamples**:
1. Even complex conjugation $I_4$ ($\nu = +1 \neq -1$) gives $\dim (\mathrm{ad}^0)^{I_4=+1} = 10$
   and Euler defect $4 - 10 = -6 \neq 0$;
2. Non-reduced $\mathbb{Z}_{11}\llbracket X_0\rrbracket/(X_0^2) \twoheadrightarrow \mathbb{Z}_{11}$
   gives `hidaCongruenceIdeal = ⊥` and infinite cotangent length `⊤ > 0`. -/
theorem siegelTangentSelmer_sharpness_counterexamples :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let fSq : Fin 1 → MvPowerSeries (Fin 1) ℤ_[11] := fun _ ↦ (MvPowerSeries.X 0) ^ 2
    IsSymplecticSimilitude4 (1 : Matrix (Fin 4) (Fin 4) (ZMod 11)) 1 ∧
      ¬ IsSymplecticSimilitude4 (1 : Matrix (Fin 4) (Fin 4) (ZMod 11)) (-1) ∧
      Module.finrank (ZMod 11) (sp4ConjPlus (ZMod 11) 1) = 10 ∧
      ((4 : ℤ) - (Module.finrank (ZMod 11) (sp4ConjPlus (ZMod 11) 1) : ℤ) = -6) ∧
      ∃ πSq : (MvPowerSeries (Fin 1) ℤ_[11] ⧸ Ideal.span (Set.range fSq)) →ₐ[ℤ_[11]] ℤ_[11],
        hidaCongruenceIdeal πSq = ⊥ ∧
        Module.length ℤ_[11] (Ideal.Cotangent (heckeAugIdeal πSq)) = ⊤ ∧
        Module.length ℤ_[11] (ℤ_[11] ⧸ hidaCongruenceIdeal (AlgHom.id ℤ_[11] ℤ_[11])) <
          Module.length ℤ_[11] (Ideal.Cotangent (heckeAugIdeal πSq)) := by
  intro _ fSq
  have h1sim : IsSymplecticSimilitude4 (1 : Matrix (Fin 4) (Fin 4) (ZMod 11)) 1 := by
    change (1 : Matrix (Fin 4) (Fin 4) (ZMod 11)).transpose * symplecticJ4 (ZMod 11) * 1 =
      (1 : ZMod 11) • symplecticJ4 (ZMod 11); simp
  have h1notOdd : ¬ IsSymplecticSimilitude4 (1 : Matrix (Fin 4) (Fin 4) (ZMod 11)) (-1) :=
    fun h ↦ by
      have h03 : (1 : ZMod 11) = -1 := by
        have h' := congrFun (congrFun h 0) 3
        have hJ : symplecticJ4 (ZMod 11) 0 3 = 1 := rfl
        rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
          hJ, mul_one] at h'; exact h'
      exact absurd h03 (by decide)
  have hdim10 : Module.finrank (ZMod 11) (sp4ConjPlus (ZMod 11) 1) = 10 := by
    have htop : sp4ConjPlus (ZMod 11) 1 = ⊤ := eq_top_iff.mpr fun X _ ↦ by
      change (1 : Matrix (Fin 4) (Fin 4) (ZMod 11)) * X.1 * 1 = X.1; simp
    rw [htop, finrank_top, finrank_sp4LieSubmodule]
  let J := Ideal.span (Set.range fSq)
  let cAlg : MvPowerSeries (Fin 1) ℤ_[11] →ₐ[ℤ_[11]] ℤ_[11] :=
    { MvPowerSeries.constantCoeff with commutes' := fun a ↦ MvPowerSeries.constantCoeff_C a }
  have hker : ∀ g ∈ J, cAlg g = 0 := fun g hg ↦
    Submodule.span_induction (fun _ ⟨_, h⟩ ↦ by
      subst h; change MvPowerSeries.constantCoeff ((MvPowerSeries.X 0) ^ 2) = 0
      rw [sq, map_mul, MvPowerSeries.constantCoeff_X, mul_zero])
      rfl (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun u _ _ ha ↦ by change cAlg (u * _) = 0; rw [map_mul, ha, mul_zero]) hg
  let πSq := Ideal.Quotient.liftₐ J cAlg hker
  have hπX : ∀ j : Fin 1, πSq (Ideal.Quotient.mk J (MvPowerSeries.X j)) = 0 := fun j ↦ by
    fin_cases j; exact MvPowerSeries.constantCoeff_X 0
  have hlen_top : Module.length ℤ_[11] (Ideal.Cotangent (heckeAugIdeal πSq)) = ⊤ := by
    rw [(cotangentEquivCokerBalanced fSq πSq
      (fun _ ↦ by dsimp only [fSq]; rw [sq, map_mul, MvPowerSeries.constantCoeff_X, mul_zero])
      hπX).length_eq]
    refine length_coker_eq_top_of_det_eq_zero (sympJacMatrix fSq) ?_
    rw [Matrix.det_fin_one]
    dsimp only [sympJacMatrix, Matrix.of_apply, fSq]
    rw [MvPowerSeries.coeff_X_pow, ite_eq_right]; intro heq
    have h12 := congrFun (congrArg DFunLike.coe heq) 0
    simp only [Finsupp.single_eq_same] at h12; omega
  exact ⟨h1sim, h1notOdd, hdim10, by omega, πSq,
    hidaCongruenceIdeal_eq_bot_of_sq_rel πSq (hπX 0), hlen_top,
    by rw [length_hida_id_eq_zero 11, hlen_top]; decide⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelTangentSelmer
