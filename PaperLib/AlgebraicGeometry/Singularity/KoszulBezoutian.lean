/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import PaperLib.RingTheory.Gorenstein.TracePairing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.RingTheory.KoszulComplex.Regular

/-!
# Koszul Determinant Uniqueness and Polynomial Bezoutians

Provides the commutative-algebraic core of the Scheja–Storch construction of Grothendieck trace
functionals on finite-dimensional complete intersections, proved wholly under standard Lean axioms:

1. **Koszul determinant uniqueness** (`PaperLib.SingularityTheory.koszul_det_sub_det_mem_span`):
   for any weakly regular sequence `x : Fin m → R` in a commutative ring `R`, any two matrix
   presentations `y_i = ∑_j A_{ij} x_j = ∑_j B_{ij} x_j` satisfy
   `det A - det B ∈ Ideal.span (Set.range y)`.
2. **Coordinate-difference regularity** (`PaperLib.SingularityTheory.isWeaklyRegular_C_sub_X`):
   for any commutative ring `A` and tuple `a : Fin m → A`, the sequence `(C (a i) - X i)` is weakly
   regular in `MvPolynomial (Fin m) A`.
3. **Polynomial Bezoutian rows** (`PaperLib.SingularityTheory.exists_bezoutian_row`):
   for any `ℂ`-algebra `A`, tuple `a : Fin m → A`, and `Q : MvPolynomial (Fin m) ℂ`, there exist
   `b : Fin m → MvPolynomial (Fin m) A` with
   `C (aeval a Q) - map (algebraMap ℂ A) Q = ∑ k, b k * (C (a k) - X k)` and
   `eval a (b k) = aeval a (pderiv k Q)`.
4. **Reproducing-polynomial trace criterion**
   (`PaperLib.SingularityTheory.isGorensteinTrace_and_trace_eval_of_reproducing`):
   any linear functional `τ : A →ₗ[ℂ] ℂ` on a finite-dimensional `ℂ`-algebra `A` admitting a
   reproducing polynomial `p : MvPolynomial (Fin m) A` is automatically a Gorenstein trace with
   `τ (eval a p) = finrank ℂ A`.

## Main definitions

- `PaperLib.SingularityTheory.coeffWeightedEval`

## Main results

- `PaperLib.SingularityTheory.koszul_det_sub_det_mem_span`
- `PaperLib.SingularityTheory.isWeaklyRegular_C_sub_X`
- `PaperLib.SingularityTheory.exists_bezoutian_row`
- `PaperLib.SingularityTheory.coeffWeightedEval_C_mul_map`
- `PaperLib.SingularityTheory.coeffWeightedEval_eq_zero_of_mem_ideal_map`
- `PaperLib.SingularityTheory.isGorensteinTrace_and_trace_eval_of_reproducing`

## References

- G. Scheja & U. Storch (1975), *Über Spurfunktionen bei vollständigen Durchschnitten*,
  J. Reine Angew. Math. 278/279, pp. 174–190, doi:10.1515/crll.1975.278-279.174.
-/

public section

open Finset Function Set
open scoped BigOperators

namespace PaperLib.SingularityTheory

/-! ### 1. Koszul Determinant Uniqueness for Weakly Regular Sequences -/

section KoszulDetUniqueness

variable {R : Type*} [CommRing R]

private lemma exists_koszul_homotopy {m : ℕ} (x y : Fin m → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    (Δ : ∀ k : ℕ, ⋀[R]^k (Fin m → R) →ₗ[R] ⋀[R]^k (Fin m → R))
    (hΔ₀ : Δ 0 = 0)
    (hcomm : ∀ k : ℕ,
      TauCeti.koszulDifferential (Fintype.linearCombination R x) k ∘ₗ Δ (k + 1) =
        Δ k ∘ₗ TauCeti.koszulDifferential (Fintype.linearCombination R y) k) :
    ∀ k : ℕ,
      ∃ (s : ⋀[R]^(k + 1) (Fin m → R) →ₗ[R] ⋀[R]^(k + 2) (Fin m → R))
        (sPrev : ⋀[R]^k (Fin m → R) →ₗ[R] ⋀[R]^(k + 1) (Fin m → R)),
        Δ (k + 1) =
          TauCeti.koszulDifferential (Fintype.linearCombination R x) (k + 1) ∘ₗ s +
            sPrev ∘ₗ TauCeti.koszulDifferential (Fintype.linearCombination R y) k := by
  let φx := Fintype.linearCombination R x
  let φy := Fintype.linearCombination R y
  have hex : ∀ j : ℕ, Function.Exact (TauCeti.koszulDifferential φx (j + 1))
      (TauCeti.koszulDifferential φx j) := fun j ↦
    (TauCeti.koszulComplex.exactAt_succ_iff φx j).mp
      (TauCeti.koszulComplex.exactAt_of_isWeaklyRegular x hx j)
  have hliftStep : ∀ (j : ℕ) (h : ⋀[R]^(j + 1) (Fin m → R) →ₗ[R] ⋀[R]^(j + 1) (Fin m → R)),
      TauCeti.koszulDifferential φx j ∘ₗ h = 0 →
      ∃ s : ⋀[R]^(j + 1) (Fin m → R) →ₗ[R] ⋀[R]^(j + 2) (Fin m → R),
        TauCeti.koszulDifferential φx (j + 1) ∘ₗ s = h := by
    intro j h hker
    let B := (Pi.basisFun R (Fin m)).exteriorPower (j + 1)
    have hlift : ∀ t : Set.powersetCard (Fin m) (j + 1),
        ∃ u : ⋀[R]^(j + 2) (Fin m → R), TauCeti.koszulDifferential φx (j + 1) u = h (B t) :=
      fun t ↦ (hex j (h (B t))).mp (by
        have := LinearMap.congr_fun hker (B t)
        simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using this)
    choose u hu using hlift
    refine ⟨B.constr R u, B.ext fun t ↦ ?_⟩
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis, hu t]
  intro k
  induction k with
  | zero =>
    have hker : TauCeti.koszulDifferential φx 0 ∘ₗ Δ 1 = 0 := by
      rw [hcomm 0, hΔ₀, LinearMap.zero_comp]
    obtain ⟨s, hs⟩ := hliftStep 0 (Δ 1) hker
    refine ⟨s, 0, ?_⟩
    rw [hs, LinearMap.zero_comp, add_zero]
  | succ j ih =>
    obtain ⟨sPrev, sPrev2, hPrev⟩ := ih
    let h : ⋀[R]^(j + 2) (Fin m → R) →ₗ[R] ⋀[R]^(j + 2) (Fin m → R) :=
      Δ (j + 2) - sPrev ∘ₗ TauCeti.koszulDifferential φy (j + 1)
    have hker : TauCeti.koszulDifferential φx (j + 1) ∘ₗ h = 0 := by
      have h0 : (sPrev2 ∘ₗ TauCeti.koszulDifferential φy j) ∘ₗ
          TauCeti.koszulDifferential φy (j + 1) = 0 := by
        rw [LinearMap.comp_assoc, TauCeti.koszulDifferential_comp_koszulDifferential,
          LinearMap.comp_zero]
      dsimp only [h]
      rw [LinearMap.comp_sub, hcomm (j + 1), ← LinearMap.comp_assoc, hPrev,
        LinearMap.add_comp, h0, add_zero, sub_self]
    obtain ⟨s, hs⟩ := hliftStep (j + 1) h hker
    refine ⟨s, sPrev, ?_⟩
    rw [hs]
    dsimp only [h]
    exact (sub_add_cancel _ _).symm

/-- **Koszul Determinant Uniqueness**: if `x : Fin m → R` is a weakly regular sequence in a
commutative ring `R`, and `y_i = ∑_j A_{ij} x_j = ∑_j B_{ij} x_j` for
`A, B : Matrix (Fin m) (Fin m) R`, then `det A - det B ∈ Ideal.span (Set.range y)`. -/
theorem koszul_det_sub_det_mem_span {m : ℕ} (x y : Fin m → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    (A B : Matrix (Fin m) (Fin m) R)
    (hA : ∀ i, y i = ∑ j, A i j * x j)
    (hB : ∀ i, y i = ∑ j, B i j * x j) :
    A.det - B.det ∈ Ideal.span (Set.range y) := by
  cases m with
  | zero =>
    rw [Matrix.det_fin_zero, Matrix.det_fin_zero, sub_self]
    exact Ideal.zero_mem _
  | succ m =>
    let φx := Fintype.linearCombination R x
    let φy := Fintype.linearCombination R y
    let gA : (Fin (m + 1) → R) →ₗ[R] (Fin (m + 1) → R) := Matrix.toLin' A.transpose
    let gB : (Fin (m + 1) → R) →ₗ[R] (Fin (m + 1) → R) := Matrix.toLin' B.transpose
    have hgA_basis : ∀ i, gA (Pi.basisFun R (Fin (m + 1)) i) =
        ∑ j, A i j • Pi.basisFun R (Fin (m + 1)) j := fun i ↦ by
      ext k
      simp [gA, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hgB_basis : ∀ i, gB (Pi.basisFun R (Fin (m + 1)) i) =
        ∑ j, B i j • Pi.basisFun R (Fin (m + 1)) j := fun i ↦ by
      ext k
      simp [gB, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hφA : φx ∘ₗ gA = φy := (Pi.basisFun R (Fin (m + 1))).ext fun i ↦ by
      rw [LinearMap.comp_apply, hgA_basis, map_sum]
      simp [φx, φy, hA i]
    have hφB : φx ∘ₗ gB = φy := (Pi.basisFun R (Fin (m + 1))).ext fun i ↦ by
      rw [LinearMap.comp_apply, hgB_basis, map_sum]
      simp [φx, φy, hB i]
    let Δ : ∀ k : ℕ, ⋀[R]^k (Fin (m + 1) → R) →ₗ[R] ⋀[R]^k (Fin (m + 1) → R) :=
      fun k ↦ exteriorPower.map k gA - exteriorPower.map k gB
    have hΔ₀ : Δ 0 = 0 := by
      apply exteriorPower.linearMap_ext
      ext v
      simp [Δ, exteriorPower.map_apply_ιMulti, Subsingleton.elim (gA ∘ v) (gB ∘ v)]
    have hcomm : ∀ k : ℕ,
        TauCeti.koszulDifferential φx k ∘ₗ Δ (k + 1) =
          Δ k ∘ₗ TauCeti.koszulDifferential φy k := fun k ↦ by
      simp only [Δ, LinearMap.comp_sub, LinearMap.sub_comp,
        TauCeti.koszulDifferential_comp_map φy hφA k,
        TauCeti.koszulDifferential_comp_map φy hφB k]
    obtain ⟨sTop, sPrev, hsTop⟩ := exists_koszul_homotopy x y hx Δ hΔ₀ hcomm m
    have hsTop_zero : sTop = 0 := by
      let _ : IsEmpty (Set.powersetCard (Fin (m + 1)) (m + 2)) := ⟨fun t ↦ by
        have hc := Set.powersetCard.card_eq (s := t)
        have hle := Finset.card_le_univ t.val
        simp at hle⟩
      let _ : Subsingleton (⋀[R]^(m + 2) (Fin (m + 1) → R)) :=
        ((Pi.basisFun R (Fin (m + 1))).exteriorPower (m + 2)).repr.toEquiv.subsingleton
      exact Subsingleton.elim _ _
    rw [hsTop_zero, LinearMap.comp_zero, zero_add] at hsTop
    let ω : ⋀[R]^(m + 1) (Fin (m + 1) → R) :=
      exteriorPower.ιMulti R (m + 1) (Pi.basisFun R (Fin (m + 1)))
    have hLHS : Δ (m + 1) ω = (A.det - B.det) • ω := by
      simp only [Δ, LinearMap.sub_apply, ω, exteriorPower.map_apply_ιMulti, Function.comp_def,
        hgA_basis, hgB_basis, exteriorPower.ιMulti_sum_smul, sub_smul]
    have hRHS_mem : sPrev (TauCeti.koszulDifferential φy m ω) ∈
        Ideal.span (Set.range y) • (⊤ : Submodule R (⋀[R]^(m + 1) (Fin (m + 1) → R))) := by
      rw [TauCeti.koszulDifferential_ιMulti, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul, mul_smul]
      have hyi : φy (Pi.basisFun R (Fin (m + 1)) i) ∈ Ideal.span (Set.range y) := by
        simp only [φy, Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]
        exact Ideal.subset_span ⟨i, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.smul_mem_smul hyi Submodule.mem_top)
    have hmem : (A.det - B.det) • ω ∈
        Ideal.span (Set.range y) • (⊤ : Submodule R (⋀[R]^(m + 1) (Fin (m + 1) → R))) := by
      rw [← hLHS, hsTop, LinearMap.comp_apply]
      exact hRHS_mem
    let eTop := (Pi.basisFun R (Fin (m + 1))).exteriorPowerTopEquiv
    have heω : eTop ω = 1 := by
      apply eTop.symm.injective
      rw [LinearEquiv.symm_apply_apply, Module.Basis.exteriorPowerTopEquiv_symm_apply, one_smul]
    have hmap := Submodule.mem_map_of_mem (f := eTop.toLinearMap) hmem
    simp only [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range, LinearEquiv.coe_coe,
      map_smul, heω, smul_eq_mul, mul_one, Ideal.mul_top] at hmap
    exact hmap

end KoszulDetUniqueness

/-! ### 2. Coordinate-Difference Regularity, Polynomial Bezoutians, and Reproducing Trace -/

section PolynomialBezoutian

private lemma isWeaklyRegular_mvPolynomial_X {A : Type*} [CommRing A] :
    ∀ (m : ℕ), RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin m) A)
      (List.ofFn fun i : Fin m ↦ (MvPolynomial.X i : MvPolynomial (Fin m) A))
  | 0 => RingTheory.Sequence.IsWeaklyRegular.nil _ _
  | m + 1 => by
    rw [List.ofFn_succ, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    refine ⟨?_, ?_⟩
    · intro p q hpq
      change MvPolynomial.X 0 * p = MvPolynomial.X 0 * q at hpq
      ext d
      have hc := congrArg (fun f : MvPolynomial (Fin (m + 1)) A ↦
        f.coeff (d + Finsupp.single 0 1)) hpq
      have h0 : (0 : Fin (m + 1)) ∈ (d + Finsupp.single 0 1).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      simpa only [MvPolynomial.coeff_X_mul', h0, ↓reduceIte, add_tsub_cancel_right] using hc
    · let I : Ideal (MvPolynomial (Fin (m + 1)) A) :=
        Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) A)}
      let φ : MvPolynomial (Fin (m + 1)) A →+* MvPolynomial (Fin m) A :=
        MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 0 MvPolynomial.X)
      have hker : I ≤ RingHom.ker φ := Ideal.span_le.mpr (by rintro _ rfl; simp [φ])
      let toH : (MvPolynomial (Fin (m + 1)) A ⧸ I) →+* MvPolynomial (Fin m) A :=
        Ideal.Quotient.lift I φ hker
      let invH : MvPolynomial (Fin m) A →+* (MvPolynomial (Fin (m + 1)) A ⧸ I) :=
        (Ideal.Quotient.mk I).comp (MvPolynomial.rename Fin.succ).toRingHom
      have hleft : invH.comp toH = RingHom.id _ := by
        apply Ideal.Quotient.ringHom_ext
        apply MvPolynomial.ringHom_ext'
        · ext c; simp [toH, invH, φ]
        · intro i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · change invH (φ (MvPolynomial.X 0)) = Ideal.Quotient.mk I (MvPolynomial.X 0)
            simp only [φ, MvPolynomial.eval₂Hom_X', Fin.cases_zero, map_zero]
            exact (Ideal.Quotient.eq_zero_iff_mem.mpr
              (Ideal.subset_span (Set.mem_singleton _))).symm
          · simp [toH, invH, φ]
      have hright : toH.comp invH = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext'
        · ext c; simp [toH, invH, φ]
        · intro j; simp [toH, invH, φ]
      let e : (MvPolynomial (Fin (m + 1)) A ⧸ I) ≃+* MvPolynomial (Fin m) A :=
        { toFun := toH
          invFun := invH
          left_inv := fun x ↦ RingHom.congr_fun hleft x
          right_inv := fun x ↦ RingHom.congr_fun hright x
          map_mul' := map_mul toH
          map_add' := map_add toH }
      let eQ : QuotSMulTop (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) A)
          (MvPolynomial (Fin (m + 1)) A) ≃+ MvPolynomial (Fin m) A :=
        (Submodule.quotEquivOfEq _ I (by
          ext p
          simp only [I, Ideal.mem_span_singleton, Submodule.mem_smul_pointwise_iff_exists,
            Submodule.mem_top, true_and, smul_eq_mul, dvd_iff_exists_eq_mul_left]
          exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, by rw [← hb, mul_comm]⟩,
            fun ⟨c, hc⟩ ↦ ⟨c, by rw [hc, mul_comm]⟩⟩)).toAddEquiv.trans e.toAddEquiv
      have hcomm : List.Forall₂ (fun r s ↦ ∀ y, eQ (r • y) = s • eQ y)
          (List.ofFn fun i : Fin m ↦ (MvPolynomial.X i.succ : MvPolynomial (Fin (m + 1)) A))
          (List.ofFn fun i : Fin m ↦ (MvPolynomial.X i : MvPolynomial (Fin m) A)) := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp, fun idx h1 h2 ↦ ?_⟩
        have hidx : idx < m := by simpa using h2
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        intro y
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change e (Ideal.Quotient.mk I (MvPolynomial.X (Fin.succ ⟨idx, hidx⟩) * b)) =
          MvPolynomial.X ⟨idx, hidx⟩ * e (Ideal.Quotient.mk I b)
        rw [map_mul, map_mul]
        congr 1
        change φ (MvPolynomial.X (Fin.succ ⟨idx, hidx⟩)) = MvPolynomial.X ⟨idx, hidx⟩
        simp [φ]
      exact (eQ.isWeaklyRegular_congr hcomm).mpr (isWeaklyRegular_mvPolynomial_X (A := A) m)

/-- **Weak regularity of coordinate differences**: for any commutative ring `A` and tuple
`a : Fin m → A`, the sequence `(C (a i) - X i)` is weakly regular in `MvPolynomial (Fin m) A`. -/
theorem isWeaklyRegular_C_sub_X {A : Type*} [CommRing A] {m : ℕ} (a : Fin m → A) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin m) A)
      (List.ofFn fun i : Fin m ↦ MvPolynomial.C (a i) - MvPolynomial.X i) := by
  let f : MvPolynomial (Fin m) A →ₐ[A] MvPolynomial (Fin m) A :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.C (a i) - MvPolynomial.X i
  have hf_inv : f.comp f = AlgHom.id A _ := MvPolynomial.algHom_ext fun i ↦ by simp [f]
  let σ : MvPolynomial (Fin m) A ≃+ MvPolynomial (Fin m) A :=
    { toFun := f
      invFun := f
      left_inv := fun x ↦ AlgHom.congr_fun hf_inv x
      right_inv := fun x ↦ AlgHom.congr_fun hf_inv x
      map_add' := map_add f }
  have hσ : ∀ x, σ x = f x := fun _ ↦ rfl
  have hcomm : List.Forall₂ (fun r s ↦ ∀ y, σ (r • y) = s • σ y)
      (List.ofFn fun i : Fin m ↦ (MvPolynomial.X i : MvPolynomial (Fin m) A))
      (List.ofFn fun i : Fin m ↦ MvPolynomial.C (a i) - MvPolynomial.X i) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun idx h1 h2 ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn, smul_eq_mul, hσ]
    intro y
    rw [map_mul]
    congr 1
    exact MvPolynomial.aeval_X (fun i ↦ MvPolynomial.C (a i) - MvPolynomial.X i) _
  exact (σ.isWeaklyRegular_congr hcomm).mp (isWeaklyRegular_mvPolynomial_X m)

/-- **Polynomial Bezoutian row**: for any `ℂ`-algebra `A`, tuple `a : Fin m → A`, and polynomial
`Q : MvPolynomial (Fin m) ℂ`, there exist `b : Fin m → MvPolynomial (Fin m) A` such that
`C (aeval a Q) - map (algebraMap ℂ A) Q = ∑ k, b k * (C (a k) - X k)` and
`eval a (b k) = aeval a (pderiv k Q)`. -/
theorem exists_bezoutian_row {A : Type*} [CommRing A] [Algebra ℂ A] {m : ℕ}
    (a : Fin m → A) (Q : MvPolynomial (Fin m) ℂ) :
    ∃ b : Fin m → MvPolynomial (Fin m) A,
      MvPolynomial.C (MvPolynomial.aeval a Q) - MvPolynomial.map (algebraMap ℂ A) Q =
        ∑ k : Fin m, b k * (MvPolynomial.C (a k) - MvPolynomial.X k) ∧
      ∀ k : Fin m, MvPolynomial.eval a (b k) = MvPolynomial.aeval a (MvPolynomial.pderiv k Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_, fun k ↦ by simp⟩
    simp
  | add P Q ihP ihQ =>
    obtain ⟨bP, hbP1, hbP2⟩ := ihP
    obtain ⟨bQ, hbQ1, hbQ2⟩ := ihQ
    refine ⟨bP + bQ, ?_, fun k ↦ ?_⟩
    · simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hbP1, ← hbQ1]
      ring
    · simp [hbP2 k, hbQ2 k]
  | mul_X P i ihP =>
    classical
    obtain ⟨bP, hbP1, hbP2⟩ := ihP
    refine ⟨fun k ↦ bP k * MvPolynomial.C (a i) +
        if k = i then MvPolynomial.map (algebraMap ℂ A) P else 0, ?_, fun k ↦ ?_⟩
    · calc MvPolynomial.C (MvPolynomial.aeval a (P * MvPolynomial.X i)) -
            MvPolynomial.map (algebraMap ℂ A) (P * MvPolynomial.X i)
          = (MvPolynomial.C (MvPolynomial.aeval a P) - MvPolynomial.map (algebraMap ℂ A) P) *
              MvPolynomial.C (a i) +
            MvPolynomial.map (algebraMap ℂ A) P * (MvPolynomial.C (a i) - MvPolynomial.X i) := by
            simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X]; ring
        _ = (∑ k : Fin m, bP k * (MvPolynomial.C (a k) - MvPolynomial.X k)) * MvPolynomial.C (a i) +
            MvPolynomial.map (algebraMap ℂ A) P * (MvPolynomial.C (a i) - MvPolynomial.X i) := by
            rw [hbP1]
        _ = ∑ k : Fin m, (bP k * MvPolynomial.C (a i) +
              if k = i then MvPolynomial.map (algebraMap ℂ A) P else 0) *
              (MvPolynomial.C (a k) - MvPolynomial.X k) := by
            rw [Finset.sum_mul]
            simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
            congr 1
            exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp only [map_add, map_mul, MvPolynomial.eval_C, hbP2 k, apply_ite (MvPolynomial.eval a),
        map_zero, MvPolynomial.eval_map, ← MvPolynomial.aeval_def, Derivation.leibniz,
        MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, MvPolynomial.aeval_X]
      by_cases hki : k = i
      · subst hki; simp [add_comm, mul_comm]
      · simp [hki, Ne.symm hki, mul_comm]

/-- For a `ℂ`-linear functional `φ : MvPolynomial (Fin m) ℂ →ₗ[ℂ] ℂ` and a `ℂ`-algebra `A`,
the `A`-linear map `MvPolynomial (Fin m) A →ₗ[A] A` applying `φ` to monomials. -/
noncomputable def coeffWeightedEval {A : Type*} [CommRing A] [Algebra ℂ A] {m : ℕ}
    (φ : MvPolynomial (Fin m) ℂ →ₗ[ℂ] ℂ) :
    MvPolynomial (Fin m) A →ₗ[A] A where
  toFun p := ∑ d ∈ p.support, φ (MvPolynomial.monomial d 1) • p.coeff d
  map_add' p q := by
    classical
    let s := p.support ∪ q.support
    have hp : ∑ d ∈ p.support, φ (MvPolynomial.monomial d 1) • p.coeff d =
        ∑ d ∈ s, φ (MvPolynomial.monomial d 1) • p.coeff d :=
      Finset.sum_subset Finset.subset_union_left fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, smul_zero]
    have hq : ∑ d ∈ q.support, φ (MvPolynomial.monomial d 1) • q.coeff d =
        ∑ d ∈ s, φ (MvPolynomial.monomial d 1) • q.coeff d :=
      Finset.sum_subset Finset.subset_union_right fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, smul_zero]
    have hpq : ∑ d ∈ (p + q).support, φ (MvPolynomial.monomial d 1) • (p + q).coeff d =
        ∑ d ∈ s, φ (MvPolynomial.monomial d 1) • (p + q).coeff d :=
      Finset.sum_subset MvPolynomial.support_add fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, smul_zero]
    rw [hp, hq, hpq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, smul_add]
  map_smul' r p := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    have hsub : (r • p).support ⊆ p.support := fun d hd ↦ by
      rw [MvPolynomial.mem_support_iff] at hd ⊢
      intro h0
      apply hd
      rw [MvPolynomial.coeff_smul, h0, smul_zero]
    rw [Finset.sum_subset hsub fun d _ hd ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hd, smul_zero]]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul_comm]

theorem coeffWeightedEval_C_mul_map {A : Type*} [CommRing A] [Algebra ℂ A] {m : ℕ}
    (φ : MvPolynomial (Fin m) ℂ →ₗ[ℂ] ℂ) (c : A) (q : MvPolynomial (Fin m) ℂ) :
    coeffWeightedEval φ (MvPolynomial.C c * MvPolynomial.map (algebraMap ℂ A) q) =
      φ q • c := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial d a =>
    have hmul : MvPolynomial.C c *
        MvPolynomial.map (algebraMap ℂ A) (MvPolynomial.monomial d a) =
        MvPolynomial.monomial d (a • c) := by
      rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial, Algebra.smul_def, mul_comm]
    rw [hmul]
    change ∑ d' ∈ (MvPolynomial.monomial d (a • c)).support,
      φ (MvPolynomial.monomial d' 1) • (MvPolynomial.monomial d (a • c)).coeff d' = _
    by_cases h0 : a • c = 0
    · have hmon : MvPolynomial.monomial d a = a • MvPolynomial.monomial d (1 : ℂ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [h0, map_zero, MvPolynomial.support_zero, Finset.sum_empty, hmon, map_smul,
        smul_eq_mul, mul_smul, smul_comm, h0, smul_zero]
    · simp only [MvPolynomial.support_monomial, h0, ↓reduceIte, Finset.sum_singleton,
        MvPolynomial.coeff_monomial]
      have hmon : MvPolynomial.monomial d a = a • MvPolynomial.monomial d (1 : ℂ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hmon, map_smul, smul_eq_mul, mul_smul, smul_comm]
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, mul_add, map_add, map_add, add_smul, ih₁, ih₂]

theorem coeffWeightedEval_eq_zero_of_mem_ideal_map {A : Type*} [CommRing A] [Algebra ℂ A] {m : ℕ}
    (φ : MvPolynomial (Fin m) ℂ →ₗ[ℂ] ℂ) (I : Ideal (MvPolynomial (Fin m) ℂ))
    (hφ : ∀ q ∈ I, φ q = 0) {p : MvPolynomial (Fin m) A}
    (hp : p ∈ Ideal.map (MvPolynomial.map (algebraMap ℂ A)) I) :
    coeffWeightedEval φ p = 0 := by
  let K : Ideal (MvPolynomial (Fin m) A) :=
    { carrier := {x | ∀ r, coeffWeightedEval φ (r * x) = 0}
      zero_mem' := fun r ↦ by rw [mul_zero, map_zero]
      add_mem' := fun hx hy r ↦ by rw [mul_add, map_add, hx r, hy r, add_zero]
      smul_mem' := fun s x hx r ↦ by
        change coeffWeightedEval φ (r * (s * x)) = 0
        rw [← mul_assoc]; exact hx (r * s) }
  have hle : Ideal.map (MvPolynomial.map (algebraMap ℂ A)) I ≤ K := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq r
    induction r using MvPolynomial.induction_on' with
    | monomial d c =>
      have hC : MvPolynomial.monomial d c =
          MvPolynomial.C c * MvPolynomial.map (algebraMap ℂ A) (MvPolynomial.monomial d 1) := by
        rw [MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one]
      rw [hC, mul_assoc, ← map_mul, coeffWeightedEval_C_mul_map,
        hφ _ (Ideal.mul_mem_left _ _ hq), zero_smul]
    | add r₁ r₂ ih₁ ih₂ =>
      rw [add_mul, map_add, ih₁, ih₂, add_zero]
  have h1 := hle hp 1
  rwa [one_mul] at h1

/-- **Reproducing-polynomial criterion**: if `A` is a finite-dimensional `ℂ`-algebra,
`τ : A →ₗ[ℂ] ℂ`, `a : Fin m → A`, and `p : MvPolynomial (Fin m) A` satisfies
`∀ x : A, ∑ d ∈ p.support, τ (x * aeval a (monomial d 1)) • p.coeff d = x`,
then `τ` is a Gorenstein trace on `A` and `τ (eval a p) = finrank ℂ A`. -/
theorem isGorensteinTrace_and_trace_eval_of_reproducing {A : Type*} [CommRing A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] {m : ℕ} (a : Fin m → A) (τ : A →ₗ[ℂ] ℂ)
    (p : MvPolynomial (Fin m) A)
    (hrep : ∀ x : A,
      ∑ d ∈ p.support, τ (x * MvPolynomial.aeval a (MvPolynomial.monomial d (1 : ℂ))) •
        p.coeff d = x) :
    Algebra.IsGorensteinTrace τ ∧
      τ (MvPolynomial.eval a p) = (Module.finrank ℂ A : ℂ) := by
  constructor
  · rw [Algebra.isGorensteinTrace_iff_bijective_gorensteinPairing]
    have hinj : Function.Injective (Algebra.gorensteinPairing τ) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      rw [← hrep x]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      have h0 : τ (x * MvPolynomial.aeval a (MvPolynomial.monomial d (1 : ℂ))) = 0 := by
        have := LinearMap.congr_fun hx (MvPolynomial.aeval a (MvPolynomial.monomial d (1 : ℂ)))
        simpa only [Algebra.gorensteinPairing_apply, LinearMap.zero_apply] using this
      rw [h0, zero_smul]
    have hdim : Module.finrank ℂ (Module.Dual ℂ A) = Module.finrank ℂ A :=
      Subspace.dual_finrank_eq
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).mp hinj⟩
  · let b := Module.finBasis ℂ A
    have hcoord : ∀ s : Fin (Module.finrank ℂ A),
        (1 : ℂ) = ∑ d ∈ p.support,
          τ (b s * MvPolynomial.aeval a (MvPolynomial.monomial d (1 : ℂ))) *
            b.repr (p.coeff d) s := fun s ↦ by
      have hs := congrArg (Finsupp.lapply (R := ℂ) s ∘ₗ b.repr.toLinearMap) (hrep (b s))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same, map_sum, map_smul, smul_eq_mul] at hs
      exact hs.symm
    have heval : MvPolynomial.eval a p =
        ∑ d ∈ p.support, p.coeff d * MvPolynomial.aeval a (MvPolynomial.monomial d (1 : ℂ)) := by
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      congr 1
      simp only [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
      exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm
    calc τ (MvPolynomial.eval a p)
        = ∑ d ∈ p.support,
            τ (p.coeff d * MvPolynomial.aeval a (MvPolynomial.monomial d (1 : ℂ))) := by
          rw [heval, map_sum]
      _ = ∑ d ∈ p.support,
            τ ((∑ s : Fin (Module.finrank ℂ A), b.repr (p.coeff d) s • b s) *
              MvPolynomial.aeval a (MvPolynomial.monomial d (1 : ℂ))) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [b.sum_repr (p.coeff d)]
      _ = ∑ d ∈ p.support, ∑ s : Fin (Module.finrank ℂ A),
            τ (b s * MvPolynomial.aeval a (MvPolynomial.monomial d (1 : ℂ))) *
              b.repr (p.coeff d) s := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
      _ = ∑ s : Fin (Module.finrank ℂ A), ∑ d ∈ p.support,
            τ (b s * MvPolynomial.aeval a (MvPolynomial.monomial d (1 : ℂ))) *
              b.repr (p.coeff d) s := Finset.sum_comm
      _ = ∑ _s : Fin (Module.finrank ℂ A), (1 : ℂ) :=
          Finset.sum_congr rfl fun s _ ↦ (hcoord s).symm
      _ = (Module.finrank ℂ A : ℂ) := by simp

end PolynomialBezoutian

end PaperLib.SingularityTheory
