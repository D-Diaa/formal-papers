module

public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.SubmoduleGMA
public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.GMAReducibilityIdeal
public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.CayleyHamiltonQuotient
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Concrete GMA Witnesses over `ℤ_p[[T]]`, `ℤ_p[ε]/(ε^3)`, and a Non-Embeddable Counterexample

This file constructs concrete, unconditional witnesses for the theory of generalized matrix
algebras (GMAs), determinant laws, and reducibility ideals using standard Lean axioms:

1. **General bridges**: trace-ideal identification between `StandardGMA` and `GMAStructure`,
   trace-rigidity of determinant laws over rings embedding into rings where `d!` is a unit,
   diagonal compatibility of `SubmoduleGMA.detLaw`, and universal Cayley–Hamiltonness of
   `StandardGMA.detLawTwo`.
2. **Ideal-weighted submodule GMAs**: a reusable constructor `idealWeightedSubmoduleGMA` yielding
   types `(1, 1)`, `(1, 1, 1)`, and `(2, 1)` over any commutative ring `A` with parameter `t : A`,
   instantiated over both `PowerSeries ℤ_[p]` (with `t = T`) and
   `Polynomial ℤ_[p] ⧸ Ideal.span {X ^ 3}` (with `t = ε`) for every prime `p`.
3. **Non-embeddable rank-2 off-diagonal counterexample**: an explicit type-`(1, 1)` standard GMA
   `rankTwoOffDiagGMA p` over `ℤ_[p]` with `A_{0, 1} = ℤ_[p] × ℤ_[p]` and `A_{1, 0} = p ℤ_[p]`
   which is faithfully Cayley–Hamilton of dimension `2` (`chIdeal = ⊥`) yet admits no injective
   `ℤ_[p]`-algebra homomorphism into `M_2(ℤ_[p])` (and hence is not isomorphic to any subalgebra
   of `M_2(ℤ_[p])`).
-/

open scoped TensorProduct Matrix Polynomial
open TensorProduct Polynomial

namespace GeneralizedMatrixAlgebra

public noncomputable section

universe u v w

/-! ### 1. General Bridges for Standard GMAs, Submodule GMAs, and Determinant Laws -/

section GeneralBridges

variable {A : Type u} [CommRing A]

private lemma exists_fin_sum_tmul_witness {M : Type*} [AddCommGroup M] [Module A M]
    {S : Type*} [CommSemiring S] [Algebra A S] (x : S ⊗[A] M) :
    ∃ (k : ℕ) (s : Fin k → S) (m : Fin k → M), x = ∑ i : Fin k, s i ⊗ₜ[A] m i := by
  induction x using TensorProduct.inductionOn with
  | tmul s m => exact ⟨1, fun _ ↦ s, fun _ ↦ m, by simp⟩
  | add x₁ x₂ h₁ h₂ =>
    rcases h₁ with ⟨k₁, s₁, m₁, rfl⟩; rcases h₂ with ⟨k₂, s₂, m₂, rfl⟩
    exact ⟨k₁ + k₂, Fin.append s₁ s₂, Fin.append m₁ m₂, by
      rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩

private lemma standardGMA_rankOneIdem_eq {r : ℕ} {d : Fin r → ℕ}
    (S : StandardGMA A d) (hd : ∀ i, 0 < d i) (i : Fin r) :
    S.toGMAStructure.rankOneIdem hd i =
      StandardGMA.BlockMatrix.blockSingle i i
        (Matrix.single ⟨0, hd i⟩ ⟨0, hd i⟩ ((S.diagEquiv i).symm 1)) := by
  rw [S.toGMAStructure.rankOneIdem_def, S.toGMAStructure.matrixUnit_def]
  set u := (S.toGMAStructure.blockEquiv i).symm (Matrix.single ⟨0, hd i⟩ ⟨0, hd i⟩ (1 : A))
  have h1 := S.toGMAStructure_blockEquiv_apply i u
  have hl : StandardGMA.BlockMatrix.diagIdem S i * u.1 = u.1 := by
    have h := (S.toGMAStructure.completeOrthogonal.idem i).mul_corner_val u
    rw [← S.toGMAStructure_idem]; exact h
  have hr : u.1 * StandardGMA.BlockMatrix.diagIdem S i = u.1 := by
    have h := (S.toGMAStructure.completeOrthogonal.idem i).corner_val_mul u
    rw [← S.toGMAStructure_idem]; exact h
  ext p q a b
  by_cases hp : i = p
  · subst hp
    by_cases hq : i = q
    · subst hq
      rw [StandardGMA.BlockMatrix.blockSingle_entry_same]
      apply (S.diagEquiv i).injective
      have happly := h1 a b
      rw [AlgEquiv.apply_symm_apply] at happly
      rw [← happly]
      simp only [Matrix.single, Matrix.of_apply]
      split_ifs <;> simp
    · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr hq)]
      have hq' := congrArg (fun M : S.BlockMatrix ↦ M.entry i q a b) hr
      rw [StandardGMA.BlockMatrix.mul_diagIdem_entry,
        ite_eq_right_iff.mpr fun h ↦ absurd h hq] at hq'
      exact hq'.symm
  · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hp)]
    have hp' := congrArg (fun M : S.BlockMatrix ↦ M.entry p q a b) hl
    rw [StandardGMA.BlockMatrix.diagIdem_mul_entry,
      ite_eq_right_iff.mpr fun h ↦ absurd h hp] at hp'
    exact hp'.symm

private lemma blockSingle_single_mul_rankOneIdem {r : ℕ} {d : Fin r → ℕ}
    (S : StandardGMA A d) (hd : ∀ i, 0 < d i) (i j : Fin r) (m : S.mod i j) :
    S.toGMAStructure.rankOneIdem hd i *
        StandardGMA.BlockMatrix.blockSingle i j (Matrix.single ⟨0, hd i⟩ ⟨0, hd j⟩ m) *
        S.toGMAStructure.rankOneIdem hd j =
      StandardGMA.BlockMatrix.blockSingle i j (Matrix.single ⟨0, hd i⟩ ⟨0, hd j⟩ m) := by
  rw [standardGMA_rankOneIdem_eq, standardGMA_rankOneIdem_eq]
  ext p q a b
  rw [StandardGMA.BlockMatrix.mul_entry_apply]
  have hL : ∀ k c, (StandardGMA.BlockMatrix.blockSingle i i
      (Matrix.single ⟨0, hd i⟩ ⟨0, hd i⟩ ((S.diagEquiv i).symm 1)) *
      StandardGMA.BlockMatrix.blockSingle i j
        (Matrix.single ⟨0, hd i⟩ ⟨0, hd j⟩ m)).entry p k a c =
      (StandardGMA.BlockMatrix.blockSingle i j
        (Matrix.single ⟨0, hd i⟩ ⟨0, hd j⟩ m)).entry p k a c := fun k c ↦ by
    rw [StandardGMA.BlockMatrix.mul_entry_apply]
    by_cases hp : i = p
    · subst hp
      rw [Finset.sum_eq_single i
        (fun l _ hl ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr (Ne.symm hl)),
            Matrix.zero_apply, S.zero_mul])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      rw [Finset.sum_eq_single ⟨0, hd i⟩
        (fun e _ he ↦ by
          rw [StandardGMA.BlockMatrix.blockSingle_entry_same]
          simp [Ne.symm he, S.zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [StandardGMA.BlockMatrix.blockSingle_entry_same]
      by_cases ha : a = ⟨0, hd i⟩
      · subst ha
        rw [Matrix.single_apply_same, S.diag_symm_mul, one_smul]
      · simp only [Matrix.single_apply, Ne.symm ha, false_and, ↓reduceIte, S.zero_mul]
        by_cases hk : j = k
        · subst hk
          rw [StandardGMA.BlockMatrix.blockSingle_entry_same]
          simp [Ne.symm ha]
        · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr hk), Matrix.zero_apply]
    · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hp), Matrix.zero_apply]
      exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun e _ ↦ by
        rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hp),
          Matrix.zero_apply, S.zero_mul]
  simp_rw [hL]
  by_cases hq : j = q
  · subst hq
    rw [Finset.sum_eq_single j
      (fun l _ hl ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl (Ne.symm hl)),
          Matrix.zero_apply, S.mul_zero])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    rw [Finset.sum_eq_single ⟨0, hd j⟩
      (fun e _ he ↦ by
        rw [StandardGMA.BlockMatrix.blockSingle_entry_same]
        simp [Ne.symm he, S.mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [StandardGMA.BlockMatrix.blockSingle_entry_same]
    by_cases hb : b = ⟨0, hd j⟩
    · subst hb
      rw [Matrix.single_apply_same, S.mul_diag_symm, one_smul]
    · simp only [Matrix.single_apply, Ne.symm hb, and_false, ↓reduceIte, S.mul_zero]
      by_cases hp : i = p
      · subst hp
        rw [StandardGMA.BlockMatrix.blockSingle_entry_same]
        simp [Ne.symm hb]
      · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hp), Matrix.zero_apply]
  · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr hq), Matrix.zero_apply]
    exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun e _ ↦ by
      rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr hq),
        Matrix.zero_apply, S.mul_zero]

private lemma traceLinearMap_mul_blockModule {r : ℕ} {d : Fin r → ℕ}
    (S : StandardGMA A d) (hd : ∀ i, 0 < d i) {i j : Fin r}
    (x : S.toGMAStructure.blockModule hd i j) (y : S.toGMAStructure.blockModule hd j i) :
    S.toGMAStructure.traceLinearMap (x.1 * y.1) =
      S.diagEquiv i (S.mul (x.1.entry i j ⟨0, hd i⟩ ⟨0, hd j⟩)
        (y.1.entry j i ⟨0, hd j⟩ ⟨0, hd i⟩)) := by
  have hx := (S.toGMAStructure.mem_blockModule_iff hd i j x.1).mp x.2
  have hy := (S.toGMAStructure.mem_blockModule_iff hd j i y.1).mp y.2
  set ei := S.toGMAStructure.rankOneIdem hd i
  set ej := S.toGMAStructure.rankOneIdem hd j
  have h1 : x.1 * ej = x.1 := by
    calc x.1 * ej = (ei * x.1 * ej) * ej := by rw [hx]
      _ = ei * x.1 * (ej * ej) := by rw [_root_.mul_assoc]
      _ = ei * x.1 * ej := by rw [(S.toGMAStructure.isIdempotentElem_rankOneIdem hd j).eq]
      _ = x.1 := hx
  have h2 : ej * y.1 = y.1 := by
    calc ej * y.1 = ej * (ej * y.1 * ei) := by rw [hy]
      _ = (ej * ej) * y.1 * ei := by simp only [_root_.mul_assoc]
      _ = ej * y.1 * ei := by rw [(S.toGMAStructure.isIdempotentElem_rankOneIdem hd j).eq]
      _ = y.1 := hy
  have hmul : x.1 * y.1 = ei * (x.1 * y.1) * ei := by
    calc x.1 * y.1 = (ei * x.1 * ej) * (ej * y.1 * ei) := by rw [hx, hy]
      _ = ei * ((x.1 * ej) * (ej * y.1)) * ei := by simp only [_root_.mul_assoc]
      _ = ei * (x.1 * y.1) * ei := by rw [h1, h2]
  have hx_vanish : ∀ (k : Fin r) (b : Fin (d k)),
      (k ≠ j ∨ b ≠ ⟨0, hd k⟩) → x.1.entry i k ⟨0, hd i⟩ b = 0 := fun k b hkb ↦ by
    have h := congrArg (fun M : S.BlockMatrix ↦ M.entry i k ⟨0, hd i⟩ b) hx.symm
    rw [h, show ej = StandardGMA.BlockMatrix.blockSingle j j
        (Matrix.single ⟨0, hd j⟩ ⟨0, hd j⟩ ((S.diagEquiv j).symm 1)) from
        standardGMA_rankOneIdem_eq S hd j,
      StandardGMA.BlockMatrix.mul_entry_apply]
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hkj : j = k
    · subst hkj
      have hb : b ≠ ⟨0, hd j⟩ := hkb.resolve_left (fun hne ↦ hne rfl)
      by_cases hlj : j = l
      · subst hlj; rw [StandardGMA.BlockMatrix.blockSingle_entry_same]; simp [Ne.symm hb,
        S.mul_zero]
      · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hlj), Matrix.zero_apply,
          S.mul_zero]
    · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr hkj), Matrix.zero_apply,
        S.mul_zero]
  have hxy_entry : ∀ (p : Fin r) (c : Fin (d p)),
      (x.1 * y.1).entry p p c c =
        if hp : i = p then
          if hc : c = ⟨0, hd p⟩ then
            hp ▸ S.mul (x.1.entry i j ⟨0, hd i⟩ ⟨0, hd j⟩) (y.1.entry j i ⟨0, hd j⟩ ⟨0, hd i⟩)
          else 0
        else 0 := fun p c ↦ by
    by_cases hp : i = p
    · subst hp
      by_cases hc : c = ⟨0, hd i⟩
      · subst hc
        simp only [↓reduceDIte]
        rw [StandardGMA.BlockMatrix.mul_entry_apply,
          Finset.sum_eq_single j
            (fun l _ hl ↦ Finset.sum_eq_zero fun e _ ↦ by
              rw [hx_vanish l e (Or.inl hl), S.zero_mul])
            (fun h ↦ absurd (Finset.mem_univ j) h),
          Finset.sum_eq_single ⟨0, hd j⟩
            (fun e _ he ↦ by rw [hx_vanish j e (Or.inr he), S.zero_mul])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
      · simp only [↓reduceDIte, hc]
        have h := congrArg (fun M : S.BlockMatrix ↦ M.entry i i c c) hmul
        rw [h, show ei = StandardGMA.BlockMatrix.blockSingle i i
            (Matrix.single ⟨0, hd i⟩ ⟨0, hd i⟩ ((S.diagEquiv i).symm 1)) from
            standardGMA_rankOneIdem_eq S hd i,
          StandardGMA.BlockMatrix.mul_entry_apply]
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
        by_cases hli : i = l
        · subst hli; rw [StandardGMA.BlockMatrix.blockSingle_entry_same]; simp [Ne.symm hc,
            S.mul_zero]
        · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hli), Matrix.zero_apply,
            S.mul_zero]
    · simp only [hp, ↓reduceDIte]
      have h := congrArg (fun M : S.BlockMatrix ↦ M.entry p p c c) hmul
      rw [h, show ei = StandardGMA.BlockMatrix.blockSingle i i
          (Matrix.single ⟨0, hd i⟩ ⟨0, hd i⟩ ((S.diagEquiv i).symm 1)) from
          standardGMA_rankOneIdem_eq S hd i,
        StandardGMA.BlockMatrix.mul_entry_apply]
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
      rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr hp), Matrix.zero_apply,
        S.mul_zero]
  rw [S.toGMAStructure_traceLinearMap,
    Finset.sum_eq_single i
      (fun p _ hp ↦ by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
        exact Finset.sum_eq_zero fun c _ ↦ by rw [hxy_entry p c]; simp [Ne.symm hp])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨0, hd i⟩
    (fun c _ hc ↦ by rw [hxy_entry i c]; simp [hc])
    (fun h ↦ absurd (Finset.mem_univ _) h), hxy_entry i ⟨0, hd i⟩]
  simp

/-- For any standard GMA `S` of positive block ranks, the trace ideal `traceIdeal i j` computed via
`S.toGMAStructure` coincides with `S.traceIdeal i j`. -/
theorem StandardGMA.toGMAStructure_traceIdeal {r : ℕ} {d : Fin r → ℕ}
    (S : StandardGMA A d) (hd : ∀ i, 0 < d i) (i j : Fin r) :
    S.toGMAStructure.traceIdeal hd i j = S.traceIdeal i j := by
  rw [S.toGMAStructure.traceIdeal_eq_span, S.traceIdeal_eq_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro a ⟨x, y, rfl⟩
    rw [S.toGMAStructure.diagBlockEquiv_apply, S.toGMAStructure.val_structMap_tmul,
      traceLinearMap_mul_blockModule S hd x y]
    exact Ideal.subset_span ⟨x.1.entry i j ⟨0, hd i⟩ ⟨0, hd j⟩,
      y.1.entry j i ⟨0, hd j⟩ ⟨0, hd i⟩, rfl⟩
  · rw [Ideal.span_le]
    rintro a ⟨m, n, rfl⟩
    let x : S.toGMAStructure.blockModule hd i j :=
      ⟨StandardGMA.BlockMatrix.blockSingle i j (Matrix.single ⟨0, hd i⟩ ⟨0, hd j⟩ m),
        (S.toGMAStructure.mem_blockModule_iff hd i j _).mpr
          (blockSingle_single_mul_rankOneIdem S hd i j m)⟩
    let y : S.toGMAStructure.blockModule hd j i :=
      ⟨StandardGMA.BlockMatrix.blockSingle j i (Matrix.single ⟨0, hd j⟩ ⟨0, hd i⟩ n),
        (S.toGMAStructure.mem_blockModule_iff hd j i _).mpr
          (blockSingle_single_mul_rankOneIdem S hd j i n)⟩
    refine Ideal.subset_span ⟨x, y, ?_⟩
    rw [S.toGMAStructure.diagBlockEquiv_apply, S.toGMAStructure.val_structMap_tmul,
      traceLinearMap_mul_blockModule S hd x y]
    simp only [x, y, StandardGMA.BlockMatrix.blockSingle_entry_same, Matrix.single_apply_same]

/-- For any standard GMA `S` of positive block ranks and binary partition `P`, the partition trace
ideal of `S.toGMAStructure` equals `⨆_{P i ≠ P j} S.traceIdeal i j`. -/
theorem StandardGMA.toGMAStructure_partitionTraceIdeal {r : ℕ} {d : Fin r → ℕ}
    (S : StandardGMA A d) (hd : ∀ i, 0 < d i) (P : Fin r → Bool) :
    S.toGMAStructure.partitionTraceIdeal hd P =
      ⨆ (i : Fin r) (j : Fin r) (_ : P i ≠ P j), S.traceIdeal i j := by
  rw [S.toGMAStructure.partitionTraceIdeal_def]
  simp_rw [S.toGMAStructure_traceIdeal hd]

/-- Trace rigidity for determinant laws over a commutative ring `A` that embeds into a commutative
ring `B` where `d!` is invertible: two degree-`d` determinant laws with the same trace are equal. -/
theorem determinantLaw_eq_of_trace_eq_of_injective_ringHom
    {R : Type v} [Ring R] [Algebra A R] {d : ℕ}
    {D₁ D₂ : PolynomialLaw.DeterminantLaw A R d}
    {B : Type w} [CommRing B] (φ : A →+* B) (hφ : Function.Injective φ)
    (hfact : IsUnit (d.factorial : B)) (htr : D₁.trace = D₂.trace) :
    D₁ = D₂ := by
  let _ : Algebra A B := φ.toAlgebra
  have htrB : (D₁.baseChange B).trace = (D₂.baseChange B).trace := by
    apply LinearMap.ext; intro z
    induction z using TensorProduct.inductionOn with
    | tmul b r =>
      have h1 : b ⊗ₜ[A] r = b • ((1 : B) ⊗ₜ[A] r) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1, map_smul, map_smul,
        PolynomialLaw.DeterminantLaw.trace_baseChange_one_tmul,
        PolynomialLaw.DeterminantLaw.trace_baseChange_one_tmul, htr]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hB : D₁.baseChange B = D₂.baseChange B :=
    PolynomialLaw.DeterminantLaw.eq_of_trace_eq_of_isUnit_factorial hfact htrB
  have hmv : ∀ (k : ℕ) (x : MvPolynomial (Fin k) A ⊗[A] R),
      D₁.eval (MvPolynomial (Fin k) A) x = D₂.eval (MvPolynomial (Fin k) A) x := fun k x ↦ by
    apply MvPolynomial.map_injective φ hφ
    let ψ : MvPolynomial (Fin k) A →ₐ[A] MvPolynomial (Fin k) B :=
      MvPolynomial.mapAlgHom (Algebra.ofId A B)
    change ψ (D₁.eval _ x) = ψ (D₂.eval _ x)
    rw [D₁.eval_isCompat ψ, D₂.eval_isCompat ψ]
    let z := (TensorProduct.AlgebraTensorModule.cancelBaseChange A B
      (MvPolynomial (Fin k) B) (MvPolynomial (Fin k) B) R).symm (ψ.toLinearMap.rTensor R x)
    have hz : TensorProduct.AlgebraTensorModule.cancelBaseChange A B
        (MvPolynomial (Fin k) B) (MvPolynomial (Fin k) B) R z =
        ψ.toLinearMap.rTensor R x :=
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A B
        (MvPolynomial (Fin k) B) (MvPolynomial (Fin k) B) R).apply_symm_apply _
    rw [← hz, ← PolynomialLaw.DeterminantLaw.eval_baseChange,
      ← PolynomialLaw.DeterminantLaw.eval_baseChange, hB]
  apply PolynomialLaw.DeterminantLaw.ext_eval
  intro S _ _ y
  rcases exists_fin_sum_tmul_witness y with ⟨k, s, r, rfl⟩
  let ev : MvPolynomial (Fin k) A →ₐ[A] S := MvPolynomial.aeval s
  let x : MvPolynomial (Fin k) A ⊗[A] R := ∑ i : Fin k, MvPolynomial.X i ⊗ₜ[A] r i
  have hxy : ev.toLinearMap.rTensor R x = ∑ i : Fin k, s i ⊗ₜ[A] r i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X]
  rw [← hxy, ← D₁.eval_isCompat ev x, ← D₂.eval_isCompat ev x, hmv k x]

private lemma trace_diagDetLaw {r : ℕ} (d : Fin r → ℕ)
    (M : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) A) :
    (diagDetLaw A d).trace M = ∑ i : Fin r, (M i).trace := by
  classical
  let N : Matrix (Σ i : Fin r, Fin (d i)) (Σ i : Fin r, Fin (d i)) A :=
    Matrix.of fun p q ↦ if h : p.1 = q.1 then M p.1 p.2 (h ▸ q.2) else 0
  have hcp : (diagDetLaw A d).charpoly M = N.charpoly := by
    rw [PolynomialLaw.DeterminantLaw.charpoly_def, eval_diagDetLaw_eq_det_sigma, Matrix.charpoly]
    congr 1; apply Matrix.ext; rintro ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.of_apply, Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.sub_apply, N]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceDIte, map_sub, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply,
        Pi.evalAlgHom_apply, Pi.one_apply, matrixEquivTensor_apply_symm, Polynomial.algebraMap_eq]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · simp only [hij, ↓reduceDIte, Sigma.mk.inj_iff, false_and, ↓reduceIte,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_zero, sub_zero]
  have htrN : N.trace = ∑ i : Fin r, (M i).trace := by
    rw [Matrix.trace, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.trace, N]
  rw [← htrN]
  by_cases hpos : 1 ≤ ∑ i : Fin r, d i
  · have hcoeff := congrArg (fun p : Polynomial A ↦ p.coeff ((∑ i : Fin r, d i) - 1)) hcp
    rw [(diagDetLaw A d).coeff_charpoly_sub M hpos, pow_one, neg_one_mul,
      ← (diagDetLaw A d).trace_apply] at hcoeff
    have hcard : Fintype.card (Σ i : Fin r, Fin (d i)) = ∑ i : Fin r, d i := by simp
    have : Nonempty (Σ i : Fin r, Fin (d i)) := Fintype.card_pos_iff.mp (by omega)
    have hm := Matrix.trace_eq_neg_charpoly_coeff N
    rw [hcard] at hm; rw [hm, ← hcoeff, neg_neg]
  · have hzero : ∑ i : Fin r, d i = 0 := by omega
    have hemp : IsEmpty (Σ i : Fin r, Fin (d i)) := Fintype.card_eq_zero_iff.mp (by simp [hzero])
    rw [(diagDetLaw A d).trace_apply, (diagDetLaw A d).extTrace_eq_zero_of_lt M (by omega),
      Matrix.trace, Finset.sum_eq_zero (fun p _ ↦ IsEmpty.elim hemp p)]

/-- Diagonal compatibility of `SubmoduleGMA.detLaw` whenever the base ring `A` embeds into a
commutative ring `B` in which `(∑ d_i)!` is invertible. -/
theorem SubmoduleGMA.isCompatibleDetLaw_of_injective_ringHom
    {K : Type w} [CommRing K] [Algebra A K] {r : ℕ} {d : Fin r → ℕ}
    (S : SubmoduleGMA A K d) {B : Type*} [CommRing B]
    (φ : A →+* B) (hφ : Function.Injective φ)
    (hfact : IsUnit ((∑ i : Fin r, d i).factorial : B)) :
    IsCompatibleDetLaw S.detLaw S.toStandardGMA.toGMAStructure := by
  rw [isCompatibleDetLaw_iff]
  apply determinantLaw_eq_of_trace_eq_of_injective_ringHom φ hφ hfact
  apply LinearMap.ext; intro M
  rw [PolynomialLaw.DeterminantLaw.trace_compAlgHom, S.trace_detLaw,
    GMAStructure.diagEmbedding_apply, map_sum, trace_diagDetLaw]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let E := S.toStandardGMA.toGMAStructure
  set u := (E.blockEquiv i).symm (M i)
  rw [E.traceLinearMap_apply, Finset.sum_eq_single i]
  · have hc : (E.completeOrthogonal.idem i).compress u.1 = u := Subtype.ext <| by
      rw [IsIdempotentElem.val_compress, (E.completeOrthogonal.idem i).mul_corner_val,
        (E.completeOrthogonal.idem i).corner_val_mul]
    rw [hc, AlgEquiv.apply_symm_apply]
  · intro j _ hji
    have hc : (E.completeOrthogonal.idem j).compress u.1 = 0 := Subtype.ext <| by
      rw [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_zero,
        ← (E.completeOrthogonal.idem i).mul_corner_val u, ← _root_.mul_assoc,
        E.completeOrthogonal.ortho hji, zero_mul, zero_mul]
    rw [hc, map_zero, Matrix.trace_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Every type-`(1, 1)` standard GMA determinant law `S.detLawTwo` is Cayley–Hamilton. -/
theorem StandardGMA.detLawTwo_isCayleyHamilton (S : StandardGMA A ![1, 1]) :
    S.detLawTwo.IsCayleyHamilton := by
  rw [PolynomialLaw.DeterminantLaw.isCayleyHamilton_def]
  intro B _ _ z
  rw [PolynomialLaw.DeterminantLaw.charpolyEval_def]
  exact S.detLawTwo_baseChange_charpolyEval_eq_zero B z

/-- The Cayley–Hamilton ideal of `S.detLawTwo` is trivial for every type-`(1, 1)` standard GMA. -/
theorem StandardGMA.detLawTwo_chIdeal_eq_bot (S : StandardGMA A ![1, 1]) :
    S.detLawTwo.chIdeal = ⊥ :=
  (PolynomialLaw.DeterminantLaw.chIdeal_eq_bot_iff S.detLawTwo).mpr S.detLawTwo_isCayleyHamilton

end GeneralBridges

/-! ### 2. Ideal-Weighted Submodule GMAs of Types `(1, 1)`, `(1, 1, 1)`, and `(2, 1)` -/

section IdealWeightedGMA

variable (A : Type u) [CommRing A]

/-- Reusable constructor for an ideal-weighted submodule GMA inside `A`: given a parameter `t : A`,
block ranks `d : Fin r → ℕ`, and weights `w : Fin r → Fin r → ℕ` with `w i i = 0` and
`w i k ≤ w i j + w j k`, sets `A_{i, j} := (t ^ w i j) ⊆ A`. -/
def idealWeightedSubmoduleGMA (t : A) {r : ℕ} (d : Fin r → ℕ)
    (w : Fin r → Fin r → ℕ) (hw_diag : ∀ i, w i i = 0)
    (hw_tri : ∀ i j k, w i k ≤ w i j + w j k) : SubmoduleGMA A A d where
  submod i j := Ideal.span {t ^ w i j}
  diag_eq i := by
    rw [hw_diag i, pow_zero]
    ext a
    exact ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ Ideal.mem_span_singleton.mpr (one_dvd a)⟩
  mul_mem i j k x hx y hy := by
    rw [Ideal.mem_span_singleton] at hx hy ⊢
    rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩
    have hdvd : t ^ w i k ∣ t ^ (w i j + w j k) := pow_dvd_pow t (hw_tri i j k)
    rcases hdvd with ⟨q, hq⟩
    exact ⟨q * u * v, by
      calc t ^ w i j * u * (t ^ w j k * v)
          = t ^ (w i j + w j k) * (u * v) := by rw [pow_add]; ring
        _ = t ^ w i k * (q * u * v) := by rw [hq]; ring⟩
  algebraMap_injective := Function.injective_id

variable {A}

@[simp]
theorem idealWeightedSubmoduleGMA_submod (t : A) {r : ℕ} (d : Fin r → ℕ)
    (w : Fin r → Fin r → ℕ) (hw_diag : ∀ i, w i i = 0)
    (hw_tri : ∀ i j k, w i k ≤ w i j + w j k) (i j : Fin r) :
    (idealWeightedSubmoduleGMA A t d w hw_diag hw_tri).submod i j =
      Ideal.span {t ^ w i j} := by rfl

@[simp]
theorem idealWeightedSubmoduleGMA_diagLinearEquiv (t : A) {r : ℕ} (d : Fin r → ℕ)
    (w : Fin r → Fin r → ℕ) (hw_diag : ∀ i, w i i = 0)
    (hw_tri : ∀ i j k, w i k ≤ w i j + w j k) (i : Fin r)
    (x : (idealWeightedSubmoduleGMA A t d w hw_diag hw_tri).submod i i) :
    (idealWeightedSubmoduleGMA A t d w hw_diag hw_tri).diagLinearEquiv i x = x.1 :=
  (idealWeightedSubmoduleGMA A t d w hw_diag hw_tri).algebraMap_diagLinearEquiv i x

theorem idealWeightedSubmoduleGMA_traceIdeal (t : A) {r : ℕ} (d : Fin r → ℕ)
    (w : Fin r → Fin r → ℕ) (hw_diag : ∀ i, w i i = 0)
    (hw_tri : ∀ i j k, w i k ≤ w i j + w j k) (i j : Fin r) :
    (idealWeightedSubmoduleGMA A t d w hw_diag hw_tri).toStandardGMA.traceIdeal i j =
      Ideal.span {t ^ (w i j + w j i)} := by
  let S := idealWeightedSubmoduleGMA A t d w hw_diag hw_tri
  rw [S.toStandardGMA.traceIdeal_eq_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro a ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    have hval : S.toStandardGMA.diagEquiv i (S.toStandardGMA.mul x y) = x.1 * y.1 := by
      rw [StandardGMA.mul_def]
      exact S.algebraMap_diagLinearEquiv i _
    rw [hval]
    have hx : t ^ w i j ∣ x.1 := Ideal.mem_span_singleton.mp x.2
    have hy : t ^ w j i ∣ y.1 := Ideal.mem_span_singleton.mp y.2
    rw [pow_add]; exact mul_dvd_mul hx hy
  · rw [Ideal.span_le]
    rintro a ha
    rw [Set.mem_singleton_iff] at ha; subst ha
    let x : S.submod i j := ⟨t ^ w i j, Ideal.subset_span rfl⟩
    let y : S.submod j i := ⟨t ^ w j i, Ideal.subset_span rfl⟩
    refine Ideal.subset_span ⟨x, y, ?_⟩
    rw [StandardGMA.mul_def]
    have hval : S.diagLinearEquiv i ⟨t ^ w i j * t ^ w j i, S.mul_mem i j i _ x.2 _ y.2⟩ =
        t ^ w i j * t ^ w j i := S.algebraMap_diagLinearEquiv i _
    exact hval.trans (pow_add t (w i j) (w j i)).symm

theorem idealWeightedSubmoduleGMA_trace (t : A) {r : ℕ} (d : Fin r → ℕ)
    (w : Fin r → Fin r → ℕ) (hw_diag : ∀ i, w i i = 0)
    (hw_tri : ∀ i j k, w i k ≤ w i j + w j k)
    (x : (idealWeightedSubmoduleGMA A t d w hw_diag hw_tri).toStandardGMA.BlockMatrix) :
    (idealWeightedSubmoduleGMA A t d w hw_diag hw_tri).detLaw.trace x =
      ∑ i : Fin r, ∑ a : Fin (d i), (x.entry i i a a).1 := by
  let S := idealWeightedSubmoduleGMA A t d w hw_diag hw_tri
  rw [S.trace_detLaw, S.toStandardGMA.toGMAStructure_traceLinearMap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun a _ ↦ S.algebraMap_diagLinearEquiv i (x.entry i i a a)

/-! #### 2a. Type `(1, 1)` Submodule GMA `[[A, A], [(t), A]]` -/

private def weightTwoBlock : Fin 2 → Fin 2 → ℕ :=
  fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

private lemma weightTwoBlock_diag (i : Fin 2) : weightTwoBlock i i = 0 := by
  fin_cases i <;> decide

private lemma weightTwoBlock_tri (i j k : Fin 2) :
    weightTwoBlock i k ≤ weightTwoBlock i j + weightTwoBlock j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

variable (A) in
/-- The type-`(1, 1)` congruence submodule GMA `[[A, A], [(t), A]]` over a commutative ring `A`. -/
def typeOneOneGMA (t : A) : SubmoduleGMA A A ![1, 1] :=
  idealWeightedSubmoduleGMA A t ![1, 1] weightTwoBlock weightTwoBlock_diag weightTwoBlock_tri

@[simp]
theorem typeOneOneGMA_submod (t : A) (i j : Fin 2) :
    (typeOneOneGMA A t).submod i j =
      if i = 1 ∧ j = 0 then Ideal.span {t} else ⊤ := by
  change Ideal.span {t ^ weightTwoBlock i j} = _
  fin_cases i <;> fin_cases j <;> simp [weightTwoBlock]

theorem typeOneOneGMA_trace (t : A) (x : (typeOneOneGMA A t).toStandardGMA.BlockMatrix) :
    (typeOneOneGMA A t).detLaw.trace x =
      (x.entry 0 0 (0 : Fin 1) (0 : Fin 1)).1 + (x.entry 1 1 (0 : Fin 1) (0 : Fin 1)).1 := by
  have h := idealWeightedSubmoduleGMA_trace t ![1, 1] weightTwoBlock weightTwoBlock_diag
    weightTwoBlock_tri x
  refine h.trans ?_
  rw [Fin.sum_univ_two]
  change (∑ a : Fin 1, (x.entry 0 0 a a).1) + (∑ a : Fin 1, (x.entry 1 1 a a).1) = _
  simp

theorem typeOneOneGMA_ground (t : A) (x : (typeOneOneGMA A t).toStandardGMA.BlockMatrix) :
    (typeOneOneGMA A t).detLaw.ground x =
      (x.entry 0 0 (0 : Fin 1) (0 : Fin 1)).1 * (x.entry 1 1 (0 : Fin 1) (0 : Fin 1)).1 -
        (x.entry 0 1 (0 : Fin 1) (0 : Fin 1)).1 * (x.entry 1 0 (0 : Fin 1) (0 : Fin 1)).1 := by
  have hgr := (typeOneOneGMA A t).algebraMap_ground_detLaw x
  change (typeOneOneGMA A t).detLaw.ground x = ((typeOneOneGMA A t).toMatrixAlgHom x).det at hgr
  rw [hgr]
  let e : (Σ i : Fin 2, Fin (![1, 1] i)) ≃ Fin 2 :=
    { toFun := fun p ↦ p.1
      invFun := fun i ↦ ⟨i, ⟨0, by fin_cases i <;> decide⟩⟩
      left_inv := fun ⟨i, a⟩ ↦ by fin_cases i <;> fin_cases a <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_reindex_self e ((typeOneOneGMA A t).toMatrixAlgHom x), Matrix.det_fin_two]
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, SubmoduleGMA.toMatrixAlgHom_apply]

theorem typeOneOneGMA_traceIdeal (t : A) :
    (typeOneOneGMA A t).toStandardGMA.traceIdeal 0 1 = Ideal.span {t} := by
  dsimp only [typeOneOneGMA]
  rw [idealWeightedSubmoduleGMA_traceIdeal]
  simp [weightTwoBlock]

private lemma weightTwoBlock_isReducibleAlong_iff (t : A) (d : Fin 2 → ℕ)
    (hd : ∀ i, 0 < d i) {B : Type*} [CommRing B] (φ : A →+* B) (hφ : Function.Injective φ)
    (hfact : IsUnit ((∑ i : Fin 2, d i).factorial : B)) (I : Ideal A) :
    let S := idealWeightedSubmoduleGMA A t d weightTwoBlock weightTwoBlock_diag weightTwoBlock_tri
    IsReducibleAlong S.detLaw S.toStandardGMA.toGMAStructure ![true, false] I ↔
      Ideal.span {t} ≤ I := by
  intro S
  have hcompat := S.isCompatibleDetLaw_of_injective_ringHom φ hφ hfact
  have h01 : S.toStandardGMA.traceIdeal 0 1 = Ideal.span {t} := by
    dsimp only [S]; rw [idealWeightedSubmoduleGMA_traceIdeal]; simp [weightTwoBlock]
  rw [isReducibleAlong_iff_partitionTraceIdeal_le _ _ hd hcompat,
    StandardGMA.toGMAStructure_partitionTraceIdeal]
  have hpart : (⨆ (i : Fin 2) (j : Fin 2) (_ : ![true, false] i ≠ ![true, false] j),
      S.toStandardGMA.traceIdeal i j) = Ideal.span {t} := by
    apply le_antisymm
    · refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hij ↦ ?_
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hij ⊢
      · exact absurd rfl hij
      · rw [h01]
      · rw [StandardGMA.traceIdeal_symm, h01]
      · exact absurd rfl hij
    · rw [← h01]
      exact le_iSup_of_le 0 (le_iSup_of_le 1 (le_iSup_of_le (by decide) le_rfl))
  rw [hpart]

theorem typeOneOneGMA_isReducibleAlong_iff (t : A) {B : Type*} [CommRing B]
    (φ : A →+* B) (hφ : Function.Injective φ) (h2 : IsUnit (2 : B)) (I : Ideal A) :
    IsReducibleAlong (typeOneOneGMA A t).detLaw
      (typeOneOneGMA A t).toStandardGMA.toGMAStructure ![true, false] I ↔
      Ideal.span {t} ≤ I :=
  weightTwoBlock_isReducibleAlong_iff t ![1, 1] (fun i ↦ by fin_cases i <;> decide) φ hφ
    (by simpa [Fin.sum_univ_two, Nat.factorial] using h2) I

/-! #### 2b. Type `(1, 1, 1)` Submodule GMA with Strict Product Inclusion and Non-Commutativity -/

private def weightThreeBlock : Fin 3 → Fin 3 → ℕ :=
  fun i j ↦ if i = j then 0 else if i = 2 ∧ j = 0 then 2 else 1

private lemma weightThreeBlock_diag (i : Fin 3) : weightThreeBlock i i = 0 := by
  fin_cases i <;> decide

private lemma weightThreeBlock_tri (i j k : Fin 3) :
    weightThreeBlock i k ≤ weightThreeBlock i j + weightThreeBlock j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

variable (A) in
/-- The type-`(1, 1, 1)` ideal-weighted submodule GMA with weights `w(i,i)=0`, `w(2,0)=2`, and
`w(i,j)=1` otherwise. -/
def typeOneOneOneGMA (t : A) : SubmoduleGMA A A ![1, 1, 1] :=
  idealWeightedSubmoduleGMA A t ![1, 1, 1] weightThreeBlock weightThreeBlock_diag
    weightThreeBlock_tri

@[simp]
theorem typeOneOneOneGMA_submod (t : A) (i j : Fin 3) :
    (typeOneOneOneGMA A t).submod i j =
      if i = j then ⊤ else if i = 2 ∧ j = 0 then Ideal.span {t ^ 2} else Ideal.span {t} := by
  change Ideal.span {t ^ weightThreeBlock i j} = _
  fin_cases i <;> fin_cases j <;> simp [weightThreeBlock]

theorem typeOneOneOneGMA_trace (t : A) (x : (typeOneOneOneGMA A t).toStandardGMA.BlockMatrix) :
    (typeOneOneOneGMA A t).detLaw.trace x =
      (x.entry 0 0 (0 : Fin 1) (0 : Fin 1)).1 + (x.entry 1 1 (0 : Fin 1) (0 : Fin 1)).1 +
        (x.entry 2 2 (0 : Fin 1) (0 : Fin 1)).1 := by
  have h := idealWeightedSubmoduleGMA_trace t ![1, 1, 1] weightThreeBlock weightThreeBlock_diag
    weightThreeBlock_tri x
  refine h.trans ?_
  rw [Fin.sum_univ_three]
  change (∑ a : Fin 1, (x.entry 0 0 a a).1) + (∑ a : Fin 1, (x.entry 1 1 a a).1) +
      (∑ a : Fin 1, (x.entry 2 2 a a).1) = _
  simp

theorem typeOneOneOneGMA_traceIdeal_01 (t : A) :
    (typeOneOneOneGMA A t).toStandardGMA.traceIdeal 0 1 = Ideal.span {t ^ 2} := by
  dsimp only [typeOneOneOneGMA]
  rw [idealWeightedSubmoduleGMA_traceIdeal]
  simp [weightThreeBlock]

theorem typeOneOneOneGMA_traceIdeal_02 (t : A) :
    (typeOneOneOneGMA A t).toStandardGMA.traceIdeal 0 2 = Ideal.span {t ^ 3} := by
  dsimp only [typeOneOneOneGMA]
  rw [idealWeightedSubmoduleGMA_traceIdeal]
  simp [weightThreeBlock]

theorem typeOneOneOneGMA_isReducibleAlong_iff (t : A) {B : Type*} [CommRing B]
    (φ : A →+* B) (hφ : Function.Injective φ) (h6 : IsUnit (6 : B)) (I : Ideal A) :
    IsReducibleAlong (typeOneOneOneGMA A t).detLaw
      (typeOneOneOneGMA A t).toStandardGMA.toGMAStructure ![true, false, false] I ↔
      Ideal.span {t ^ 2} ≤ I := by
  have hd : ∀ i : Fin 3, 0 < ![1, 1, 1] i := fun i ↦ by fin_cases i <;> decide
  have hfact : IsUnit ((∑ i : Fin 3, ![1, 1, 1] i).factorial : B) := by
    simpa [Fin.sum_univ_three, Nat.factorial] using h6
  have hcompat := (typeOneOneOneGMA A t).isCompatibleDetLaw_of_injective_ringHom φ hφ hfact
  rw [isReducibleAlong_iff_partitionTraceIdeal_le _ _ hd hcompat,
    StandardGMA.toGMAStructure_partitionTraceIdeal]
  have h3le2 : Ideal.span {t ^ 3} ≤ Ideal.span {t ^ 2} :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t (by decide))
  have hpart : (⨆ (i : Fin 3) (j : Fin 3) (_ : ![true, false, false] i ≠ ![true, false, false] j),
      (typeOneOneOneGMA A t).toStandardGMA.traceIdeal i j) = Ideal.span {t ^ 2} := by
    apply le_antisymm
    · refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hij ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
      · exact absurd rfl hij
      · rw [typeOneOneOneGMA_traceIdeal_01]
      · rw [typeOneOneOneGMA_traceIdeal_02]; exact h3le2
      · rw [StandardGMA.traceIdeal_symm, typeOneOneOneGMA_traceIdeal_01]
      · exact absurd rfl hij
      · exact absurd rfl hij
      · rw [StandardGMA.traceIdeal_symm, typeOneOneOneGMA_traceIdeal_02]; exact h3le2
      · exact absurd rfl hij
      · exact absurd rfl hij
    · rw [← typeOneOneOneGMA_traceIdeal_01 t]
      exact le_iSup_of_le 0 (le_iSup_of_le 1 (le_iSup_of_le (by decide) le_rfl))
  rw [hpart]

/-- Strict product inclusion `A_{0, 1} · A_{1, 2} < A_{0, 2}` in `typeOneOneOneGMA A t` whenever
`(t^2) < (t)`. -/
theorem typeOneOneOneGMA_mul_submod_lt (t : A) (hlt : Ideal.span {t ^ 2} < Ideal.span {t}) :
    ((typeOneOneOneGMA A t).submod 0 1 : Ideal A) *
        ((typeOneOneOneGMA A t).submod 1 2 : Ideal A) <
      ((typeOneOneOneGMA A t).submod 0 2 : Ideal A) := by
  change Ideal.span {t ^ 1} * Ideal.span {t ^ 1} < Ideal.span {t ^ 1}
  simpa [Ideal.span_singleton_mul_span_singleton, sq] using hlt

/-- Explicit non-commutativity of off-diagonal multiplication `A_{0,1} A_{1,2} ⊆ A_{0,2}` inside
`(typeOneOneOneGMA A t).toStandardGMA.BlockMatrix` whenever `t ^ 2 ≠ 0`. -/
theorem typeOneOneOneGMA_noncomm (t : A) (ht2 : t ^ 2 ≠ 0) :
    let S := typeOneOneOneGMA A t
    let x : S.toStandardGMA.BlockMatrix :=
      StandardGMA.BlockMatrix.blockSingle 0 1
        (Matrix.of fun _ _ ↦ ⟨t, by change t ∈ Ideal.span {t ^ 1}; simp⟩)
    let y : S.toStandardGMA.BlockMatrix :=
      StandardGMA.BlockMatrix.blockSingle 1 2
        (Matrix.of fun _ _ ↦ ⟨t, by change t ∈ Ideal.span {t ^ 1}; simp⟩)
    let z : S.toStandardGMA.BlockMatrix :=
      StandardGMA.BlockMatrix.blockSingle 0 2
        (Matrix.of fun _ _ ↦
          ⟨t ^ 2, by
            change t ^ 2 ∈ Ideal.span {t ^ 1}
            rw [pow_one, Ideal.mem_span_singleton]; exact ⟨t, sq t⟩⟩)
    x * y = z ∧ x * y ≠ 0 ∧ y * x = 0 ∧ x * y ≠ y * x := by
  intro S x y z
  have hxy : x * y = z := by
    apply StandardGMA.BlockMatrix.ext; funext i j; apply Matrix.ext; intro a b
    rw [StandardGMA.BlockMatrix.mul_entry_apply]
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 2
      · subst hj
        rw [Finset.sum_eq_single 1
          (fun k _ hk ↦ Finset.sum_eq_zero fun e _ ↦ by
            have hx0 : x.entry 0 k = 0 :=
              StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr (Ne.symm hk)) _
            rw [hx0, Matrix.zero_apply, S.toStandardGMA.zero_mul])
          (fun h ↦ absurd (Finset.mem_univ 1) h)]
        change ∑ e : Fin 1, S.toStandardGMA.mul (x.entry 0 1 a e) (y.entry 1 2 e b) = _
        rw [Fin.sum_univ_one]
        apply Subtype.ext
        have hx1 : x.entry 0 1 = Matrix.of fun _ _ ↦ ⟨t, by change t ∈ Ideal.span {t ^ 1}; simp⟩ :=
          StandardGMA.BlockMatrix.blockSingle_entry_same 0 1 _
        have hy1 : y.entry 1 2 = Matrix.of fun _ _ ↦ ⟨t, by change t ∈ Ideal.span {t ^ 1}; simp⟩ :=
          StandardGMA.BlockMatrix.blockSingle_entry_same 1 2 _
        have hz1 : z.entry 0 2 =
            Matrix.of fun _ _ ↦
              ⟨t ^ 2, by
                change t ^ 2 ∈ Ideal.span {t ^ 1}
                rw [pow_one, Ideal.mem_span_singleton]; exact ⟨t, sq t⟩⟩ :=
          StandardGMA.BlockMatrix.blockSingle_entry_same 0 2 _
        rw [hx1, hy1, hz1, StandardGMA.mul_def]
        exact (sq t).symm
      · have hz0 : z.entry 0 j = 0 :=
          StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr (Ne.symm hj)) _
        rw [hz0, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun e _ ↦ by
          have hy0 : y.entry k j = 0 :=
            StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr (Ne.symm hj)) _
          rw [hy0, Matrix.zero_apply, S.toStandardGMA.mul_zero]
    · have hz0 : z.entry i j = 0 :=
        StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl (Ne.symm hi)) _
      rw [hz0, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun e _ ↦ by
        have hx0 : x.entry i k = 0 :=
          StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl (Ne.symm hi)) _
        rw [hx0, Matrix.zero_apply, S.toStandardGMA.zero_mul]
  have hyx : y * x = 0 := by
    apply StandardGMA.BlockMatrix.ext; funext i j; apply Matrix.ext; intro a b
    rw [StandardGMA.BlockMatrix.mul_entry_apply, StandardGMA.BlockMatrix.zero_entry,
      Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hk : k = 2
    · subst hk
      have hx0 : x.entry 2 j = 0 :=
        StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl (by decide)) _
      rw [hx0, Matrix.zero_apply, S.toStandardGMA.mul_zero]
    · have hy0 : y.entry i k = 0 :=
        StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr (Ne.symm hk)) _
      rw [hy0, Matrix.zero_apply, S.toStandardGMA.zero_mul]
  have hz0 : z ≠ 0 := fun h ↦ ht2 <| by
    have h0 := congrArg
      (fun M : S.toStandardGMA.BlockMatrix ↦ (M.entry 0 2 (0 : Fin 1) (0 : Fin 1)).1) h
    rw [StandardGMA.BlockMatrix.zero_entry] at h0
    change (z.entry 0 2 (0 : Fin 1) (0 : Fin 1)).1 = 0 at h0
    have hz1 : z.entry 0 2 =
        Matrix.of fun _ _ ↦
          ⟨t ^ 2, by
            change t ^ 2 ∈ Ideal.span {t ^ 1}
            rw [pow_one, Ideal.mem_span_singleton]; exact ⟨t, sq t⟩⟩ :=
      StandardGMA.BlockMatrix.blockSingle_entry_same 0 2 _
    rw [hz1] at h0
    exact h0
  refine ⟨hxy, hxy.symm ▸ hz0, hyx, ?_⟩
  rw [hxy, hyx]; exact hz0

/-! #### 2c. Type `(2, 1)` Submodule GMA with Degree-3 Determinant Law -/

variable (A) in
/-- The type-`(2, 1)` congruence submodule GMA over `A` with `A_{0, 0} = A_{0, 1} = A_{1, 1} = A`
and `A_{1, 0} = (t)`. -/
def typeTwoOneGMA (t : A) : SubmoduleGMA A A ![2, 1] :=
  idealWeightedSubmoduleGMA A t ![2, 1] weightTwoBlock weightTwoBlock_diag weightTwoBlock_tri

@[simp]
theorem typeTwoOneGMA_submod (t : A) (i j : Fin 2) :
    (typeTwoOneGMA A t).submod i j =
      if i = 1 ∧ j = 0 then Ideal.span {t} else ⊤ := by
  change Ideal.span {t ^ weightTwoBlock i j} = _
  fin_cases i <;> fin_cases j <;> simp [weightTwoBlock]

theorem typeTwoOneGMA_trace (t : A) (x : (typeTwoOneGMA A t).toStandardGMA.BlockMatrix) :
    (typeTwoOneGMA A t).detLaw.trace x =
      (x.entry 0 0 (0 : Fin 2) (0 : Fin 2)).1 + (x.entry 0 0 (1 : Fin 2) (1 : Fin 2)).1 +
        (x.entry 1 1 (0 : Fin 1) (0 : Fin 1)).1 := by
  have h := idealWeightedSubmoduleGMA_trace t ![2, 1] weightTwoBlock weightTwoBlock_diag
    weightTwoBlock_tri x
  refine h.trans ?_
  rw [Fin.sum_univ_two]
  change (∑ a : Fin 2, (x.entry 0 0 a a).1) + (∑ a : Fin 1, (x.entry 1 1 a a).1) = _
  simp [Fin.sum_univ_two]

theorem typeTwoOneGMA_traceIdeal (t : A) :
    (typeTwoOneGMA A t).toStandardGMA.traceIdeal 0 1 = Ideal.span {t} := by
  dsimp only [typeTwoOneGMA]
  rw [idealWeightedSubmoduleGMA_traceIdeal]
  simp [weightTwoBlock]

theorem typeTwoOneGMA_isReducibleAlong_iff (t : A) {B : Type*} [CommRing B]
    (φ : A →+* B) (hφ : Function.Injective φ) (h6 : IsUnit (6 : B)) (I : Ideal A) :
    IsReducibleAlong (typeTwoOneGMA A t).detLaw
      (typeTwoOneGMA A t).toStandardGMA.toGMAStructure ![true, false] I ↔
      Ideal.span {t} ≤ I :=
  weightTwoBlock_isReducibleAlong_iff t ![2, 1] (fun i ↦ by fin_cases i <;> decide) φ hφ
    (by simpa [Fin.sum_univ_two, Nat.factorial] using h6) I

end IdealWeightedGMA

/-! ### 3. Concrete Instantiations over `ℤ_p[[T]]` and `ℤ_p[ε]/(ε^3)` -/

section ConcretePadicRings

/-- The truncated polynomial ring `R[ε]/(ε^3) := R[X] ⧸ (X^3)` over a commutative ring `R`. -/
abbrev TruncPolyCube (R : Type u) [CommRing R] : Type u :=
  Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ 3}

/-- The nilpotent generator `ε := X mod (X^3)` in `TruncPolyCube R`. -/
def truncEps (R : Type u) [CommRing R] : TruncPolyCube R :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ 3}) Polynomial.X

theorem truncEps_def (R : Type u) [CommRing R] :
    truncEps R =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ 3}) Polynomial.X := by rfl

@[simp]
theorem truncEps_pow_three (R : Type u) [CommRing R] : (truncEps R) ^ 3 = 0 := by
  rw [truncEps_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

private lemma coeff_eq_of_truncPolyCube_eq {R : Type u} [CommRing R] {k : ℕ} (hk : k < 3)
    {f g : Polynomial R}
    (h : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ 3}) f =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ 3}) g) :
    f.coeff k = g.coeff k := by
  have hdvd : (Polynomial.X : Polynomial R) ^ 3 ∣ f - g :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have hc := (Polynomial.X_pow_dvd_iff.mp hdvd) k hk
  rw [Polynomial.coeff_sub] at hc
  exact sub_eq_zero.mp hc

/-- Parameter properties of `T = PowerSeries.X` in `ℤ_p[[T]]`: `T ≠ 0`, `T^2 ≠ 0`, `T` is not a
unit, and `(T^2) < (T) < ⊤`. -/
theorem powerSeriesX_padicInt_properties (p : ℕ) [Fact p.Prime] :
    let T : PowerSeries ℤ_[p] := PowerSeries.X
    T ≠ 0 ∧ T ^ 2 ≠ 0 ∧ ¬ IsUnit T ∧
      Ideal.span {T ^ 2} < Ideal.span {T} ∧ Ideal.span {T} < ⊤ := by
  intro T
  have hT0 : T ≠ 0 := fun h ↦ by
    have hc := congrArg (PowerSeries.coeff 1) h
    simp [T] at hc
  have hT2 : T ^ 2 ≠ 0 := fun h ↦ by
    have hc := congrArg (PowerSeries.coeff 2) h
    simp [T] at hc
  have hnu : ¬ IsUnit T := fun h ↦ by
    rcases isUnit_iff_exists_inv.mp h with ⟨u, hu⟩
    have hc := congrArg (PowerSeries.coeff 0) hu
    simp [T] at hc
  have hlt1 : Ideal.span {T ^ 2} < Ideal.span {T} := by
    refine lt_of_le_of_ne (Ideal.span_singleton_le_span_singleton.mpr ⟨T, sq T⟩) fun heq ↦ ?_
    have hmem : T ∈ Ideal.span {T ^ 2} := heq.symm ▸ Ideal.subset_span rfl
    have hdvd : T ^ 2 ∣ T := Ideal.mem_span_singleton.mp hmem
    have hc := (PowerSeries.X_pow_dvd_iff.mp hdvd) 1 (by decide)
    simp [T] at hc
  have hlt2 : Ideal.span {T} < ⊤ := by
    refine lt_of_le_of_ne le_top fun heq ↦ hnu ?_
    have h1 : (1 : PowerSeries ℤ_[p]) ∈ Ideal.span {T} := heq.symm ▸ Submodule.mem_top
    exact isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h1)
  exact ⟨hT0, hT2, hnu, hlt1, hlt2⟩

/-- Parameter properties of `ε = X mod (X^3)` in `ℤ_p[ε]/(ε^3)`: `ε ≠ 0`, `ε^2 ≠ 0`, `ε^3 = 0`,
`ε` is not a unit, and `(ε^2) < (ε) < ⊤`. -/
theorem truncEps_padicInt_properties (p : ℕ) [Fact p.Prime] :
    let ε : TruncPolyCube ℤ_[p] := truncEps ℤ_[p]
    ε ≠ 0 ∧ ε ^ 2 ≠ 0 ∧ ε ^ 3 = 0 ∧ ¬ IsUnit ε ∧
      Ideal.span {ε ^ 2} < Ideal.span {ε} ∧ Ideal.span {ε} < ⊤ := by
  intro ε
  have h0 : ε ≠ 0 := fun h ↦ by
    have hc := coeff_eq_of_truncPolyCube_eq (k := 1) (by decide) (h.trans (map_zero _).symm)
    simp at hc
  have h2 : ε ^ 2 ≠ 0 := fun h ↦ by
    have h' : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ_[p]) ^ 3})
        (Polynomial.X ^ 2) =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ_[p]) ^ 3}) 0 := by
      simpa [ε, truncEps_def] using h
    have hc := coeff_eq_of_truncPolyCube_eq (k := 2) (by decide) h'
    simp at hc
  have h3 : ε ^ 3 = 0 := truncEps_pow_three ℤ_[p]
  have hnu : ¬ IsUnit ε := fun h ↦ by
    rcases isUnit_iff_exists_inv.mp h with ⟨u, hu⟩
    rcases Ideal.Quotient.mk_surjective u with ⟨g, rfl⟩
    have h' : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ_[p]) ^ 3})
        (Polynomial.X * g) =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ_[p]) ^ 3}) 1 := by
      simpa [ε, truncEps_def] using hu
    have hc := coeff_eq_of_truncPolyCube_eq (k := 0) (by decide) h'
    simp at hc
  have hlt1 : Ideal.span {ε ^ 2} < Ideal.span {ε} := by
    refine lt_of_le_of_ne (Ideal.span_singleton_le_span_singleton.mpr ⟨ε, sq ε⟩) fun heq ↦ ?_
    have hmem : ε ∈ Ideal.span {ε ^ 2} := heq.symm ▸ Ideal.subset_span rfl
    rcases Ideal.mem_span_singleton.mp hmem with ⟨u, hu⟩
    rcases Ideal.Quotient.mk_surjective u with ⟨g, rfl⟩
    have h' : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ_[p]) ^ 3}) Polynomial.X =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ_[p]) ^ 3})
          (Polynomial.X ^ 2 * g) := by
      simpa [ε, truncEps_def] using hu
    have hc := coeff_eq_of_truncPolyCube_eq (k := 1) (by decide) h'
    rw [Polynomial.coeff_X_one, Polynomial.coeff_X_pow_mul'] at hc
    simp at hc
  have hlt2 : Ideal.span {ε} < ⊤ := by
    refine lt_of_le_of_ne le_top fun heq ↦ hnu ?_
    have h1 : (1 : TruncPolyCube ℤ_[p]) ∈ Ideal.span {ε} := heq.symm ▸ Submodule.mem_top
    exact isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h1)
  exact ⟨h0, h2, h3, hnu, hlt1, hlt2⟩

private lemma powerSeries_padicInt_map_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])) := fun f g h ↦ by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  simpa using hn

private def truncPolyCubePadicMap (p : ℕ) [Fact p.Prime] :
    TruncPolyCube ℤ_[p] →+* TruncPolyCube ℚ_[p] :=
  Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial ℤ_[p]) ^ 3})
    ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ_[p]) ^ 3})).comp
      (Polynomial.mapRingHom (algebraMap ℤ_[p] ℚ_[p])))
    fun f hf ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
      exact ⟨g.map (algebraMap ℤ_[p] ℚ_[p]), by simp⟩

private lemma truncPolyCubePadicMap_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (truncPolyCubePadicMap p) := fun x y h ↦ by
  rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
  rcases Ideal.Quotient.mk_surjective y with ⟨g, rfl⟩
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro k hk
  apply PadicInt.ext
  have hq : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ_[p]) ^ 3})
      (f.map (algebraMap ℤ_[p] ℚ_[p])) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ_[p]) ^ 3})
        (g.map (algebraMap ℤ_[p] ℚ_[p])) := h
  have hc := coeff_eq_of_truncPolyCube_eq hk hq
  rw [Polynomial.coeff_map, Polynomial.coeff_map] at hc
  rw [Polynomial.coeff_sub, PadicInt.coe_sub, PadicInt.coe_zero]
  exact sub_eq_zero.mpr hc

private lemma isUnit_natCast_powerSeries_padic (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    IsUnit (n : PowerSeries ℚ_[p]) := by
  have hu : IsUnit (n : ℚ_[p]) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
  simpa using hu.map (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p])

private lemma isUnit_natCast_truncPolyCube_padic (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    IsUnit (n : TruncPolyCube ℚ_[p]) := by
  have hu : IsUnit (n : ℚ_[p]) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
  simpa using hu.map ((Ideal.Quotient.mk _).comp Polynomial.C : ℚ_[p] →+* TruncPolyCube ℚ_[p])

/-- Instantiation of the type-`(1, 1)` GMA over `ℤ_p[[T]]`: exact trace formula, ground determinant
formula, trace ideal `(T)`, and reducibility characterization along `![true, false]`. -/
theorem typeOneOneGMA_powerSeries_padicInt (p : ℕ) [Fact p.Prime] :
    let S := typeOneOneGMA (PowerSeries ℤ_[p]) PowerSeries.X
    (∀ x : S.toStandardGMA.BlockMatrix,
      S.detLaw.trace x =
        (x.entry 0 0 (0 : Fin 1) (0 : Fin 1)).1 + (x.entry 1 1 (0 : Fin 1) (0 : Fin 1)).1) ∧
    (∀ x : S.toStandardGMA.BlockMatrix,
      S.detLaw.ground x =
        (x.entry 0 0 (0 : Fin 1) (0 : Fin 1)).1 * (x.entry 1 1 (0 : Fin 1) (0 : Fin 1)).1 -
          (x.entry 0 1 (0 : Fin 1) (0 : Fin 1)).1 * (x.entry 1 0 (0 : Fin 1) (0 : Fin 1)).1) ∧
    S.toStandardGMA.traceIdeal 0 1 = Ideal.span {PowerSeries.X} ∧
    (∀ I : Ideal (PowerSeries ℤ_[p]),
      IsReducibleAlong S.detLaw S.toStandardGMA.toGMAStructure ![true, false] I ↔
        Ideal.span {PowerSeries.X} ≤ I) :=
  ⟨typeOneOneGMA_trace PowerSeries.X,
   typeOneOneGMA_ground PowerSeries.X,
   typeOneOneGMA_traceIdeal PowerSeries.X,
   typeOneOneGMA_isReducibleAlong_iff PowerSeries.X
     (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]))
     (powerSeries_padicInt_map_injective p)
     (isUnit_natCast_powerSeries_padic p (by decide))⟩

/-- Instantiation of the type-`(1, 1, 1)` GMA over `ℤ_p[[T]]`: exact trace formula, trace ideal
`(T^2)`, reducibility characterization along `![true, false, false]`, strict product inclusion
`A_{0,1} · A_{1,2} < A_{0,2}`, and explicit non-commutativity of off-diagonal multiplication. -/
theorem typeOneOneOneGMA_powerSeries_padicInt (p : ℕ) [Fact p.Prime] :
    let S := typeOneOneOneGMA (PowerSeries ℤ_[p]) PowerSeries.X
    (∀ x : S.toStandardGMA.BlockMatrix,
      S.detLaw.trace x =
        (x.entry 0 0 (0 : Fin 1) (0 : Fin 1)).1 + (x.entry 1 1 (0 : Fin 1) (0 : Fin 1)).1 +
          (x.entry 2 2 (0 : Fin 1) (0 : Fin 1)).1) ∧
    S.toStandardGMA.traceIdeal 0 1 = Ideal.span {PowerSeries.X ^ 2} ∧
    (∀ I : Ideal (PowerSeries ℤ_[p]),
      IsReducibleAlong S.detLaw S.toStandardGMA.toGMAStructure ![true, false, false] I ↔
        Ideal.span {PowerSeries.X ^ 2} ≤ I) ∧
    ((S.submod 0 1 : Ideal (PowerSeries ℤ_[p])) * (S.submod 1 2 : Ideal (PowerSeries ℤ_[p])) <
      (S.submod 0 2 : Ideal (PowerSeries ℤ_[p]))) ∧
    (∃ x y : S.toStandardGMA.BlockMatrix, x * y ≠ 0 ∧ y * x = 0 ∧ x * y ≠ y * x) := by
  have hp := powerSeriesX_padicInt_properties p
  refine ⟨typeOneOneOneGMA_trace PowerSeries.X,
    typeOneOneOneGMA_traceIdeal_01 PowerSeries.X,
    typeOneOneOneGMA_isReducibleAlong_iff PowerSeries.X
      (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]))
      (powerSeries_padicInt_map_injective p)
      (isUnit_natCast_powerSeries_padic p (by decide)),
    typeOneOneOneGMA_mul_submod_lt PowerSeries.X hp.2.2.2.1, ?_⟩
  have hnc := typeOneOneOneGMA_noncomm PowerSeries.X hp.2.1
  exact ⟨_, _, hnc.2.1, hnc.2.2.1, hnc.2.2.2⟩

/-- Instantiation of the type-`(2, 1)` GMA over `ℤ_p[[T]]`: exact trace formula over all 3
diagonal entries, trace ideal `(T)`, and reducibility characterization along `![true, false]`. -/
theorem typeTwoOneGMA_powerSeries_padicInt (p : ℕ) [Fact p.Prime] :
    let S := typeTwoOneGMA (PowerSeries ℤ_[p]) PowerSeries.X
    (∀ x : S.toStandardGMA.BlockMatrix,
      S.detLaw.trace x =
        (x.entry 0 0 (0 : Fin 2) (0 : Fin 2)).1 + (x.entry 0 0 (1 : Fin 2) (1 : Fin 2)).1 +
          (x.entry 1 1 (0 : Fin 1) (0 : Fin 1)).1) ∧
    S.toStandardGMA.traceIdeal 0 1 = Ideal.span {PowerSeries.X} ∧
    (∀ I : Ideal (PowerSeries ℤ_[p]),
      IsReducibleAlong S.detLaw S.toStandardGMA.toGMAStructure ![true, false] I ↔
        Ideal.span {PowerSeries.X} ≤ I) :=
  ⟨typeTwoOneGMA_trace PowerSeries.X,
   typeTwoOneGMA_traceIdeal PowerSeries.X,
   typeTwoOneGMA_isReducibleAlong_iff PowerSeries.X
     (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]))
     (powerSeries_padicInt_map_injective p)
     (isUnit_natCast_powerSeries_padic p (by decide))⟩

/-- Instantiation of the type-`(1, 1)` GMA over `ℤ_p[ε]/(ε^3)`: exact trace formula, ground
determinant formula, trace ideal `(ε)`, and reducibility characterization along `![true, false]`. -/
theorem typeOneOneGMA_truncPolyCube_padicInt (p : ℕ) [Fact p.Prime] :
    let S := typeOneOneGMA (TruncPolyCube ℤ_[p]) (truncEps ℤ_[p])
    (∀ x : S.toStandardGMA.BlockMatrix,
      S.detLaw.trace x =
        (x.entry 0 0 (0 : Fin 1) (0 : Fin 1)).1 + (x.entry 1 1 (0 : Fin 1) (0 : Fin 1)).1) ∧
    (∀ x : S.toStandardGMA.BlockMatrix,
      S.detLaw.ground x =
        (x.entry 0 0 (0 : Fin 1) (0 : Fin 1)).1 * (x.entry 1 1 (0 : Fin 1) (0 : Fin 1)).1 -
          (x.entry 0 1 (0 : Fin 1) (0 : Fin 1)).1 * (x.entry 1 0 (0 : Fin 1) (0 : Fin 1)).1) ∧
    S.toStandardGMA.traceIdeal 0 1 = Ideal.span {truncEps ℤ_[p]} ∧
    (∀ I : Ideal (TruncPolyCube ℤ_[p]),
      IsReducibleAlong S.detLaw S.toStandardGMA.toGMAStructure ![true, false] I ↔
        Ideal.span {truncEps ℤ_[p]} ≤ I) :=
  ⟨typeOneOneGMA_trace (truncEps ℤ_[p]),
   typeOneOneGMA_ground (truncEps ℤ_[p]),
   typeOneOneGMA_traceIdeal (truncEps ℤ_[p]),
   typeOneOneGMA_isReducibleAlong_iff (truncEps ℤ_[p])
     (truncPolyCubePadicMap p)
     (truncPolyCubePadicMap_injective p)
     (isUnit_natCast_truncPolyCube_padic p (by decide))⟩

/-- Instantiation of the type-`(1, 1, 1)` GMA over `ℤ_p[ε]/(ε^3)`: exact trace formula, trace
ideal `(ε^2)`, reducibility characterization along `![true, false, false]`, strict product
inclusion `A_{0,1} · A_{1,2} < A_{0,2}`, and explicit non-commutativity. -/
theorem typeOneOneOneGMA_truncPolyCube_padicInt (p : ℕ) [Fact p.Prime] :
    let S := typeOneOneOneGMA (TruncPolyCube ℤ_[p]) (truncEps ℤ_[p])
    (∀ x : S.toStandardGMA.BlockMatrix,
      S.detLaw.trace x =
        (x.entry 0 0 (0 : Fin 1) (0 : Fin 1)).1 + (x.entry 1 1 (0 : Fin 1) (0 : Fin 1)).1 +
          (x.entry 2 2 (0 : Fin 1) (0 : Fin 1)).1) ∧
    S.toStandardGMA.traceIdeal 0 1 = Ideal.span {(truncEps ℤ_[p]) ^ 2} ∧
    (∀ I : Ideal (TruncPolyCube ℤ_[p]),
      IsReducibleAlong S.detLaw S.toStandardGMA.toGMAStructure ![true, false, false] I ↔
        Ideal.span {(truncEps ℤ_[p]) ^ 2} ≤ I) ∧
    ((S.submod 0 1 : Ideal (TruncPolyCube ℤ_[p])) *
        (S.submod 1 2 : Ideal (TruncPolyCube ℤ_[p])) <
      (S.submod 0 2 : Ideal (TruncPolyCube ℤ_[p]))) ∧
    (∃ x y : S.toStandardGMA.BlockMatrix, x * y ≠ 0 ∧ y * x = 0 ∧ x * y ≠ y * x) := by
  have hp := truncEps_padicInt_properties p
  refine ⟨typeOneOneOneGMA_trace (truncEps ℤ_[p]),
    typeOneOneOneGMA_traceIdeal_01 (truncEps ℤ_[p]),
    typeOneOneOneGMA_isReducibleAlong_iff (truncEps ℤ_[p])
      (truncPolyCubePadicMap p)
      (truncPolyCubePadicMap_injective p)
      (isUnit_natCast_truncPolyCube_padic p (by decide)),
    typeOneOneOneGMA_mul_submod_lt (truncEps ℤ_[p]) hp.2.2.2.2.1, ?_⟩
  have hnc := typeOneOneOneGMA_noncomm (truncEps ℤ_[p]) hp.2.1
  exact ⟨_, _, hnc.2.1, hnc.2.2.1, hnc.2.2.2⟩

/-- Instantiation of the type-`(2, 1)` GMA over `ℤ_p[ε]/(ε^3)`: exact trace formula over all 3
diagonal entries, trace ideal `(ε)`, and reducibility characterization along `![true, false]`. -/
theorem typeTwoOneGMA_truncPolyCube_padicInt (p : ℕ) [Fact p.Prime] :
    let S := typeTwoOneGMA (TruncPolyCube ℤ_[p]) (truncEps ℤ_[p])
    (∀ x : S.toStandardGMA.BlockMatrix,
      S.detLaw.trace x =
        (x.entry 0 0 (0 : Fin 2) (0 : Fin 2)).1 + (x.entry 0 0 (1 : Fin 2) (1 : Fin 2)).1 +
          (x.entry 1 1 (0 : Fin 1) (0 : Fin 1)).1) ∧
    S.toStandardGMA.traceIdeal 0 1 = Ideal.span {truncEps ℤ_[p]} ∧
    (∀ I : Ideal (TruncPolyCube ℤ_[p]),
      IsReducibleAlong S.detLaw S.toStandardGMA.toGMAStructure ![true, false] I ↔
        Ideal.span {truncEps ℤ_[p]} ≤ I) :=
  ⟨typeTwoOneGMA_trace (truncEps ℤ_[p]),
   typeTwoOneGMA_traceIdeal (truncEps ℤ_[p]),
   typeTwoOneGMA_isReducibleAlong_iff (truncEps ℤ_[p])
     (truncPolyCubePadicMap p)
     (truncPolyCubePadicMap_injective p)
     (isUnit_natCast_truncPolyCube_padic p (by decide))⟩

/-- Concrete zero-hypothesis instantiation at `p = 2` for all three GMA types over `ℤ_2[[T]]`
and `ℤ_2[ε]/(ε^3)`. -/
theorem concrete_gma_witnesses_at_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ((typeOneOneGMA (PowerSeries ℤ_[2]) PowerSeries.X).toStandardGMA.traceIdeal 0 1 =
        Ideal.span {PowerSeries.X}) ∧
    ((typeOneOneOneGMA (PowerSeries ℤ_[2]) PowerSeries.X).toStandardGMA.traceIdeal 0 1 =
        Ideal.span {PowerSeries.X ^ 2}) ∧
    ((typeTwoOneGMA (PowerSeries ℤ_[2]) PowerSeries.X).toStandardGMA.traceIdeal 0 1 =
        Ideal.span {PowerSeries.X}) ∧
    ((typeOneOneGMA (TruncPolyCube ℤ_[2]) (truncEps ℤ_[2])).toStandardGMA.traceIdeal 0 1 =
        Ideal.span {truncEps ℤ_[2]}) ∧
    ((typeOneOneOneGMA (TruncPolyCube ℤ_[2]) (truncEps ℤ_[2])).toStandardGMA.traceIdeal 0 1 =
        Ideal.span {(truncEps ℤ_[2]) ^ 2}) ∧
    ((typeTwoOneGMA (TruncPolyCube ℤ_[2]) (truncEps ℤ_[2])).toStandardGMA.traceIdeal 0 1 =
        Ideal.span {truncEps ℤ_[2]}) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨typeOneOneGMA_traceIdeal _, typeOneOneOneGMA_traceIdeal_01 _, typeTwoOneGMA_traceIdeal _,
    typeOneOneGMA_traceIdeal _, typeOneOneOneGMA_traceIdeal_01 _, typeTwoOneGMA_traceIdeal _⟩

end ConcretePadicRings

/-! ### 4. Rank-2 Off-Diagonal Type `(1, 1)` GMA over `ℤ_p` Not Embeddable in `M_2(ℤ_p)` -/

section RankTwoOffDiagCounterexample

/-- Block modules for the rank-2 off-diagonal type-`(1, 1)` standard GMA over `ℤ_[p]`:
`A_{0,0} = ℤ_[p]`, `A_{1,1} = ℤ_[p]`, `A_{0,1} = ℤ_[p] × ℤ_[p]`, and `A_{1,0} = p ℤ_[p]`. -/
abbrev rankTwoOffDiagMod (p : ℕ) [Fact p.Prime] : Fin 2 → Fin 2 → Type
  | ⟨0, _⟩, ⟨0, _⟩ => ℤ_[p]
  | ⟨0, _⟩, ⟨1, _⟩ => ℤ_[p] × ℤ_[p]
  | ⟨1, _⟩, ⟨0, _⟩ => Ideal.span {(p : ℤ_[p])}
  | ⟨1, _⟩, ⟨1, _⟩ => ℤ_[p]

private local instance instRankTwoOffDiagAddCommGroup (p : ℕ) [Fact p.Prime] :
    (i j : Fin 2) → AddCommGroup (rankTwoOffDiagMod p i j)
  | ⟨0, _⟩, ⟨0, _⟩ => inferInstanceAs (AddCommGroup ℤ_[p])
  | ⟨0, _⟩, ⟨1, _⟩ => inferInstanceAs (AddCommGroup (ℤ_[p] × ℤ_[p]))
  | ⟨1, _⟩, ⟨0, _⟩ => inferInstanceAs (AddCommGroup (Ideal.span {(p : ℤ_[p])}))
  | ⟨1, _⟩, ⟨1, _⟩ => inferInstanceAs (AddCommGroup ℤ_[p])

private local instance instRankTwoOffDiagModule (p : ℕ) [Fact p.Prime] :
    (i j : Fin 2) → Module ℤ_[p] (rankTwoOffDiagMod p i j)
  | ⟨0, _⟩, ⟨0, _⟩ => inferInstanceAs (Module ℤ_[p] ℤ_[p])
  | ⟨0, _⟩, ⟨1, _⟩ => inferInstanceAs (Module ℤ_[p] (ℤ_[p] × ℤ_[p]))
  | ⟨1, _⟩, ⟨0, _⟩ => inferInstanceAs (Module ℤ_[p] (Ideal.span {(p : ℤ_[p])}))
  | ⟨1, _⟩, ⟨1, _⟩ => inferInstanceAs (Module ℤ_[p] ℤ_[p])

private def rankTwoOffDiagDiagEquiv (p : ℕ) [Fact p.Prime] :
    (i : Fin 2) → rankTwoOffDiagMod p i i ≃ₗ[ℤ_[p]] ℤ_[p]
  | ⟨0, _⟩ => LinearEquiv.refl ℤ_[p] ℤ_[p]
  | ⟨1, _⟩ => LinearEquiv.refl ℤ_[p] ℤ_[p]

private def rankTwoOffDiagMulMap (p : ℕ) [Fact p.Prime] :
    (i j k : Fin 2) →
      (rankTwoOffDiagMod p i j ⊗[ℤ_[p]] rankTwoOffDiagMod p j k) →ₗ[ℤ_[p]]
        rankTwoOffDiagMod p i k
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => (TensorProduct.lid ℤ_[p] ℤ_[p]).toLinearMap
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => (TensorProduct.lid ℤ_[p] (ℤ_[p] × ℤ_[p])).toLinearMap
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => (TensorProduct.rid ℤ_[p] (ℤ_[p] × ℤ_[p])).toLinearMap
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => (TensorProduct.rid ℤ_[p] (Ideal.span {(p : ℤ_[p])})).toLinearMap
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => (TensorProduct.lid ℤ_[p] (Ideal.span {(p : ℤ_[p])})).toLinearMap
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => (TensorProduct.lid ℤ_[p] ℤ_[p]).toLinearMap

/-- Explicit type-`(1, 1)` standard GMA over `ℤ_[p]` with `A_{0, 0} = A_{1, 1} = ℤ_[p]`,
rank-2 off-diagonal module `A_{0, 1} = ℤ_[p] × ℤ_[p]`, `A_{1, 0} = p ℤ_[p]`, and square-zero
cross multiplication `m_{0, 1, 0} = 0`, `m_{1, 0, 1} = 0`. -/
def rankTwoOffDiagGMA (p : ℕ) [Fact p.Prime] : StandardGMA ℤ_[p] ![1, 1] where
  mod := rankTwoOffDiagMod p
  addCommGroup := instRankTwoOffDiagAddCommGroup p
  module := instRankTwoOffDiagModule p
  diagEquiv := rankTwoOffDiagDiagEquiv p
  mulMap := rankTwoOffDiagMulMap p
  one_mul := fun {i j} x ↦ by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      simp [rankTwoOffDiagDiagEquiv, rankTwoOffDiagMulMap]
  mul_one := fun {i j} x ↦ by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      simp [rankTwoOffDiagDiagEquiv, rankTwoOffDiagMulMap]
  mul_assoc := fun {i j k l} x y z ↦ by
    match i, j, k, l with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
      simpa only [rankTwoOffDiagMulMap, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
        smul_eq_mul] using _root_.mul_assoc x y z
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
      simpa only [rankTwoOffDiagMulMap, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
        smul_eq_mul] using mul_smul x y z
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
      simpa only [rankTwoOffDiagMulMap, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
        TensorProduct.rid_tmul] using smul_comm z x y
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
      simpa only [rankTwoOffDiagMulMap, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
        TensorProduct.rid_tmul, smul_eq_mul, mul_comm y z] using (mul_smul z y x).symm
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩
    | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
      simp [rankTwoOffDiagMulMap]
  mul_comm_diag := fun {i j} x y ↦ by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      simpa only [rankTwoOffDiagDiagEquiv, rankTwoOffDiagMulMap, LinearEquiv.refl_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, smul_eq_mul] using mul_comm x y
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => rfl

theorem rankTwoOffDiagGMA_mod_def (p : ℕ) [Fact p.Prime] (i j : Fin 2) :
    (rankTwoOffDiagGMA p).mod i j = rankTwoOffDiagMod p i j := by rfl

@[simp]
theorem rankTwoOffDiagGMA_traceIdeal (p : ℕ) [Fact p.Prime] :
    (rankTwoOffDiagGMA p).traceIdeal 0 1 = ⊥ := by
  rw [StandardGMA.traceIdeal_def]
  change LinearMap.range ((LinearEquiv.refl ℤ_[p] ℤ_[p]).toLinearMap.comp 0) = ⊥
  simp

/-- The rank-2 off-diagonal GMA over `ℤ_[p]` is faithfully Cayley–Hamilton of dimension `2`:
its canonical degree-2 determinant law `detLawTwo` satisfies `IsCayleyHamilton`, has trivial
Cayley–Hamilton ideal `chIdeal = ⊥`, and its trace agrees with the canonical GMA trace. -/
theorem rankTwoOffDiagGMA_isCayleyHamilton (p : ℕ) [Fact p.Prime] :
    (rankTwoOffDiagGMA p).detLawTwo.IsCayleyHamilton ∧
      (rankTwoOffDiagGMA p).detLawTwo.chIdeal = ⊥ ∧
      (rankTwoOffDiagGMA p).detLawTwo.trace = (rankTwoOffDiagGMA p).toGMAStructure.traceLinearMap :=
  ⟨(rankTwoOffDiagGMA p).detLawTwo_isCayleyHamilton,
   (rankTwoOffDiagGMA p).detLawTwo_chIdeal_eq_bot,
   (rankTwoOffDiagGMA p).trace_detLawTwo⟩

private def rankTwoBasisElems (p : ℕ) [Fact p.Prime] :
    Fin 5 → (rankTwoOffDiagGMA p).BlockMatrix
  | ⟨0, _⟩ => StandardGMA.BlockMatrix.blockSingle 0 0 (Matrix.of fun _ _ ↦ (1 : ℤ_[p]))
  | ⟨1, _⟩ => StandardGMA.BlockMatrix.blockSingle 1 1 (Matrix.of fun _ _ ↦ (1 : ℤ_[p]))
  | ⟨2, _⟩ => StandardGMA.BlockMatrix.blockSingle 0 1 (Matrix.of fun _ _ ↦ ((1, 0) : ℤ_[p] × ℤ_[p]))
  | ⟨3, _⟩ => StandardGMA.BlockMatrix.blockSingle 0 1 (Matrix.of fun _ _ ↦ ((0, 1) : ℤ_[p] × ℤ_[p]))
  | ⟨4, _⟩ => StandardGMA.BlockMatrix.blockSingle 1 0
      (Matrix.of fun _ _ ↦ (⟨(p : ℤ_[p]), Ideal.subset_span rfl⟩ : Ideal.span {(p : ℤ_[p])}))

private lemma rankTwoBasisElems_linearIndependent (p : ℕ) [Fact p.Prime] :
    LinearIndependent ℤ_[p] (rankTwoBasisElems p) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  have hc0 : c 0 = 0 := by
    have h00 := congrArg (fun M : (rankTwoOffDiagGMA p).BlockMatrix ↦ M.entry 0 0) hc
    rw [StandardGMA.BlockMatrix.sum_entry, Fin.sum_univ_five] at h00
    simp only [rankTwoBasisElems, StandardGMA.BlockMatrix.smul_entry,
      StandardGMA.BlockMatrix.zero_entry] at h00
    rw [StandardGMA.BlockMatrix.blockSingle_entry_same,
      StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hne10),
      StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr hne10),
      StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr hne10),
      StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hne10)] at h00
    simp only [smul_zero, add_zero] at h00
    have h00' := congrFun (congrFun h00 (0 : Fin 1)) (0 : Fin 1)
    change c 0 * (1 : ℤ_[p]) = 0 at h00'
    simpa using h00'
  have hc1 : c 1 = 0 := by
    have h11 := congrArg (fun M : (rankTwoOffDiagGMA p).BlockMatrix ↦ M.entry 1 1) hc
    rw [StandardGMA.BlockMatrix.sum_entry, Fin.sum_univ_five] at h11
    simp only [rankTwoBasisElems, StandardGMA.BlockMatrix.smul_entry,
      StandardGMA.BlockMatrix.zero_entry] at h11
    rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hne01),
      StandardGMA.BlockMatrix.blockSingle_entry_same,
      StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hne01),
      StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hne01),
      StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr hne01)] at h11
    simp only [smul_zero, zero_add, add_zero] at h11
    have h11' := congrFun (congrFun h11 (0 : Fin 1)) (0 : Fin 1)
    change c 1 * (1 : ℤ_[p]) = 0 at h11'
    simpa using h11'
  have hc23 : (c 2, c 3) = (0, 0) := by
    have h01 := congrArg (fun M : (rankTwoOffDiagGMA p).BlockMatrix ↦ M.entry 0 1) hc
    rw [StandardGMA.BlockMatrix.sum_entry, Fin.sum_univ_five] at h01
    simp only [rankTwoBasisElems, StandardGMA.BlockMatrix.smul_entry,
      StandardGMA.BlockMatrix.zero_entry] at h01
    rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr hne01),
      StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hne10),
      StandardGMA.BlockMatrix.blockSingle_entry_same,
      StandardGMA.BlockMatrix.blockSingle_entry_same,
      StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hne10)] at h01
    simp only [smul_zero, zero_add, add_zero] at h01
    have h01' := congrFun (congrFun h01 (0 : Fin 1)) (0 : Fin 1)
    change c 2 • ((1 : ℤ_[p]), (0 : ℤ_[p])) + c 3 • ((0 : ℤ_[p]), (1 : ℤ_[p])) = (0, 0) at h01'
    simpa [Prod.smul_mk] using h01'
  have hc4 : c 4 = 0 := by
    have h10 := congrArg (fun M : (rankTwoOffDiagGMA p).BlockMatrix ↦ M.entry 1 0) hc
    rw [StandardGMA.BlockMatrix.sum_entry, Fin.sum_univ_five] at h10
    simp only [rankTwoBasisElems, StandardGMA.BlockMatrix.smul_entry,
      StandardGMA.BlockMatrix.zero_entry] at h10
    rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hne01),
      StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr hne10),
      StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hne01),
      StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hne01),
      StandardGMA.BlockMatrix.blockSingle_entry_same] at h10
    simp only [smul_zero, zero_add] at h10
    have h10' := congrArg Subtype.val (congrFun (congrFun h10 (0 : Fin 1)) (0 : Fin 1))
    change c 4 * (p : ℤ_[p]) = 0 at h10'
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact (mul_eq_zero.mp h10').resolve_right hp0
  intro k
  fin_cases k
  · exact hc0
  · exact hc1
  · exact congrArg Prod.fst hc23
  · exact congrArg Prod.snd hc23
  · exact hc4

private lemma exists_padicInt_common_denom (p : ℕ) [Fact p.Prime] {ι : Type*} [Finite ι]
    (q : ι → ℚ_[p]) :
    ∃ (d : ℤ_[p]), d ≠ 0 ∧ ∀ i, ∃ c : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] c = (d : ℚ_[p]) * q i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have h1 : ∀ i : ι, ∃ (n : ℕ) (c : ℤ_[p]),
      algebraMap ℤ_[p] ℚ_[p] c = ((p : ℚ_[p]) ^ n) * q i := fun i ↦ by
    by_cases hq : q i = 0
    · exact ⟨0, 0, by simp [hq]⟩
    · let m : ℕ := (-(q i).valuation).toNat
      have hm : (0 : ℤ) ≤ (m : ℤ) + (q i).valuation := by
        dsimp only [m]; omega
      have hnorm : ‖((p : ℚ_[p]) ^ m) * q i‖ ≤ 1 := by
        rw [norm_mul, norm_pow, Padic.norm_p]
        have hqnorm : ‖q i‖ = (p : ℝ) ^ (-(q i).valuation) := Padic.norm_eq_zpow_neg_valuation hq
        rw [hqnorm, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by
          exact_mod_cast (Fact.out : p.Prime).ne_zero)]
        exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega)
      exact ⟨m, ⟨((p : ℚ_[p]) ^ m) * q i, hnorm⟩, rfl⟩
  choose n c hc using h1
  let N : ℕ := Finset.univ.sup n
  refine ⟨(p : ℤ_[p]) ^ N, pow_ne_zero N (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
    fun i ↦ ?_⟩
  have hle : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
  refine ⟨(p : ℤ_[p]) ^ (N - n i) * c i, ?_⟩
  rw [map_mul, hc i, ← _root_.mul_assoc]
  congr 1
  change ((p : ℚ_[p]) ^ (N - n i)) * ((p : ℚ_[p]) ^ n i) = (p : ℚ_[p]) ^ N
  rw [← pow_add, Nat.sub_add_cancel hle]

/-- **Counterexample (non-embeddability in `M_2(ℤ_[p])`)**: the rank-2 off-diagonal type-`(1, 1)`
standard GMA `rankTwoOffDiagGMA p` admits no injective `ℤ_[p]`-algebra homomorphism into
`Matrix (Fin 2) (Fin 2) ℤ_[p]`. -/
theorem rankTwoOffDiagGMA_not_injective_algHom_matrix (p : ℕ) [Fact p.Prime] :
    ¬ ∃ f : (rankTwoOffDiagGMA p).BlockMatrix →ₐ[ℤ_[p]] Matrix (Fin 2) (Fin 2) ℤ_[p],
        Function.Injective f := by
  rintro ⟨f, hf⟩
  let ι : ℤ_[p] →+* ℚ_[p] := algebraMap ℤ_[p] ℚ_[p]
  let g : (rankTwoOffDiagGMA p).BlockMatrix →ₗ[ℤ_[p]] Matrix (Fin 2) (Fin 2) ℚ_[p] :=
    { toFun := fun x ↦ (f x).map ι
      map_add' := fun x y ↦ by rw [map_add]; ext i j; simp
      map_smul' := fun a x ↦ by
        rw [map_smul]; ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, RingHom.id_apply]
        change ι (a * f x i j) = ι a * ι (f x i j)
        exact map_mul ι a (f x i j) }
  have hg_inj : Function.Injective g := fun x y hxy ↦ hf <| by
    ext i j
    exact congrFun (congrFun hxy i) j
  have hliZ : LinearIndependent ℤ_[p] (g ∘ rankTwoBasisElems p) :=
    (rankTwoBasisElems_linearIndependent p).map' g (LinearMap.ker_eq_bot.mpr hg_inj)
  have hliQ : LinearIndependent ℚ_[p] (g ∘ rankTwoBasisElems p) := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    rcases exists_padicInt_common_denom p q with ⟨d, hd0, hdc⟩
    choose c hc using hdc
    have hsumZ : ∑ k : Fin 5, c k • (g ∘ rankTwoBasisElems p) k = 0 := by
      have hscale : (d : ℚ_[p]) • (∑ k : Fin 5, q k • (g ∘ rankTwoBasisElems p) k) = 0 := by
        rw [hq, smul_zero]
      rw [Finset.smul_sum] at hscale
      convert hscale using 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, ← hc k]
      ext i j
      simp [Algebra.smul_def, Matrix.smul_apply]
    have hc0 := Fintype.linearIndependent_iff.mp hliZ c hsumZ
    intro k
    have hdk : (d : ℚ_[p]) * q k = 0 := by
      rw [← hc k, hc0 k, map_zero]
    have hdQ : (d : ℚ_[p]) ≠ 0 := fun h ↦ hd0 (PadicInt.coe_eq_zero.mp h)
    exact (mul_eq_zero.mp hdk).resolve_left hdQ
  have hcard := hliQ.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] at hcard
  omega

/-- Corollary: for every `ℤ_[p]`-subalgebra `S` of `Matrix (Fin 2) (Fin 2) ℤ_[p]`,
`(rankTwoOffDiagGMA p).BlockMatrix` is not isomorphic to `S` as a `ℤ_[p]`-algebra. -/
theorem rankTwoOffDiagGMA_not_algEquiv_subalgebra_matrix (p : ℕ) [Fact p.Prime]
    (S : Subalgebra ℤ_[p] (Matrix (Fin 2) (Fin 2) ℤ_[p])) :
    IsEmpty ((rankTwoOffDiagGMA p).BlockMatrix ≃ₐ[ℤ_[p]] S) :=
  ⟨fun e ↦ rankTwoOffDiagGMA_not_injective_algHom_matrix p
    ⟨S.val.comp e.toAlgHom, Subtype.val_injective.comp e.injective⟩⟩

/-- Concrete zero-hypothesis counterexample instantiation at `p = 2`: `rankTwoOffDiagGMA 2` is
faithfully Cayley–Hamilton of dimension `2` (`chIdeal = ⊥`), admits no injective `ℤ_[2]`-algebra
homomorphism into `M_2(ℤ_[2])`, and is not isomorphic to any `ℤ_[2]`-subalgebra of `M_2(ℤ_[2])`. -/
theorem rankTwoOffDiagGMA_two_counterexample :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (rankTwoOffDiagGMA 2).detLawTwo.IsCayleyHamilton ∧
      (rankTwoOffDiagGMA 2).detLawTwo.chIdeal = ⊥ ∧
      (rankTwoOffDiagGMA 2).detLawTwo.trace = (rankTwoOffDiagGMA 2).toGMAStructure.traceLinearMap ∧
      (¬ ∃ f : (rankTwoOffDiagGMA 2).BlockMatrix →ₐ[ℤ_[2]] Matrix (Fin 2) (Fin 2) ℤ_[2],
          Function.Injective f) ∧
      (∀ S : Subalgebra ℤ_[2] (Matrix (Fin 2) (Fin 2) ℤ_[2]),
          IsEmpty ((rankTwoOffDiagGMA 2).BlockMatrix ≃ₐ[ℤ_[2]] S)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hch := rankTwoOffDiagGMA_isCayleyHamilton 2
  exact ⟨hch.1, hch.2.1, hch.2.2,
    rankTwoOffDiagGMA_not_injective_algHom_matrix 2,
    rankTwoOffDiagGMA_not_algEquiv_subalgebra_matrix 2⟩

end RankTwoOffDiagCounterexample

end

end GeneralizedMatrixAlgebra
