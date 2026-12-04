module

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Conjugation Trace Identities and Complex Symmetry Trace Criteria

This module develops trace identities under antiunitary conjugations and necessary trace
criteria for complex symmetry on finite-dimensional complex Hilbert spaces under standard Lean
axioms:

1. **Trace under conjugation**: for any conjugation `C : H ≃ₗᵢ⋆[ℂ] H` on a finite-dimensional
   complex Hilbert space, $\mathrm{tr}(C M C) = \overline{\mathrm{tr}(M)}$
   (`PaperLib.InnerProductSpace.IsConjugation.trace_conjOp`) and
   $\mathrm{tr}((C M C)^*) = \mathrm{tr}(M)$
   (`PaperLib.InnerProductSpace.IsConjugation.trace_adjoint_conjOp`).
2. **Word-reversal trace invariance**: if `C` is a conjugation and every operator in a list
   $L = [A_1, \dots, A_k]$ is $C$-symmetric, then
   $\mathrm{tr}(A_1 \cdots A_k) = \mathrm{tr}(A_k \cdots A_1)$
   (`PaperLib.ContinuousLinearMap.trace_listProd_eq_reverse`).
3. **Garcia--Poore--Tener (2012) trace obstruction**: if `T` is complex symmetric on a
   finite-dimensional complex Hilbert space, then
   $\mathrm{tr}(T^2 (T (T^*)^2 - (T^*)^2 T) T^2 T^*) = 0$
   (`PaperLib.ContinuousLinearMap.IsComplexSymmetric.trace_sq_mul_commutator_adjoint_sq_eq_zero`),
   as well as the degree-6 $3 \times 3$ obstruction $\mathrm{tr}(T^2 T^* T (T^*)^2) =
   \mathrm{tr}((T^*)^2 T T^* T^2)$.

## Main results

- `PaperLib.InnerProductSpace.IsConjugation.trace_conjOp`
- `PaperLib.InnerProductSpace.IsConjugation.trace_adjoint_conjOp`
- `PaperLib.ContinuousLinearMap.trace_listProd_eq_reverse`
- `PaperLib.ContinuousLinearMap.IsComplexSymmetric.trace_sq_mul_commutator_adjoint_sq_eq_zero`
- `PaperLib.ContinuousLinearMap.IsComplexSymmetric.trace_sq_mul_adjoint_mul_self_mul_adjoint_sq_eq`

## References

- Balayan, Levon; Garcia, Stephan Ramon (2010), "Unitary equivalence to a complex symmetric
  matrix: geometric criteria", *Operators and Matrices*, doi:10.7153/oam-04-02.
- Conway, John B. (1999), *A Course in Operator Theory*, Graduate Studies in Mathematics,
  American Mathematical Society, doi:10.1090/gsm/021.
- Garcia, Stephan Ramon; Poore, Daniel E.; Tener, James E. (2012), "Unitary equivalence to a
  complex symmetric matrix: Low dimensions", *Linear Algebra and its Applications*,
  doi:10.1016/j.laa.2012.01.029.
- Garcia, Stephan Ramon; Poore, Daniel E.; Wyse, Madeline K. (2011), "Unitary equivalence to a
  complex symmetric matrix: a modulus criterion", *Operators and Matrices*, doi:10.7153/oam-05-19.
- Halmos, Paul R. (1982), *A Hilbert Space Problem Book*, Graduate Texts in Mathematics,
  Springer, New York, doi:10.1007/978-1-4684-9330-6.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace

section TraceConjOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

/-- Taking the conjugation transform `conjOp C M = C ∘ M ∘ C` conjugates the finite-dimensional
trace: $\mathrm{tr}(C M C) = \overline{\mathrm{tr}(M)}$. -/
theorem IsConjugation.trace_conjOp {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (M : H →L[ℂ] H) :
    LinearMap.trace ℂ H ((conjOp C M : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      starRingEnd ℂ (LinearMap.trace ℂ H (M : H →ₗ[ℂ] H)) := by
  classical
  obtain ⟨w, b, hfix, -⟩ := exists_hilbertBasis_fixed_of_isConjugation hC
  have hw_fin : Finite w :=
    Cardinal.lt_aleph0_iff_finite.mp
      (b.orthonormal.linearIndependent.cardinal_le_rank.trans_lt (Module.rank_lt_aleph0 ℂ H))
  let _ : Fintype w := Fintype.ofFinite w
  let ob : OrthonormalBasis w ℂ H := b.toOrthonormalBasis
  have hob_fix : ∀ i : w, C (ob i) = ob i := fun i ↦ by
    simpa [ob] using hfix i
  rw [LinearMap.trace_eq_sum_inner _ ob, LinearMap.trace_eq_sum_inner _ ob, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : C (ob i) = ob i := hob_fix i
  change ⟪ob i, C (M (C (ob i)))⟫_ℂ = starRingEnd ℂ ⟪ob i, M (ob i)⟫_ℂ
  rw [hbi, inner_conj_symm]
  calc
    ⟪ob i, C (M (ob i))⟫_ℂ = ⟪C (ob i), C (M (ob i))⟫_ℂ := by rw [hbi]
    _ = ⟪M (ob i), ob i⟫_ℂ := inner_conjLinearIsometryEquiv C (ob i) (M (ob i))

/-- Conjugating by `C` and taking the Hilbert adjoint preserves the finite-dimensional trace:
$\mathrm{tr}((C M C)^*) = \mathrm{tr}(M)$. -/
theorem IsConjugation.trace_adjoint_conjOp {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (M : H →L[ℂ] H) :
    LinearMap.trace ℂ H (((conjOp C M).adjoint : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      LinearMap.trace ℂ H (M : H →ₗ[ℂ] H) := by
  classical
  obtain ⟨w, b, hfix, -⟩ := exists_hilbertBasis_fixed_of_isConjugation hC
  have hw_fin : Finite w :=
    Cardinal.lt_aleph0_iff_finite.mp
      (b.orthonormal.linearIndependent.cardinal_le_rank.trans_lt (Module.rank_lt_aleph0 ℂ H))
  let _ : Fintype w := Fintype.ofFinite w
  let ob : OrthonormalBasis w ℂ H := b.toOrthonormalBasis
  have hob_fix : ∀ i : w, C (ob i) = ob i := fun i ↦ by
    simpa [ob] using hfix i
  rw [LinearMap.trace_eq_sum_inner _ ob, LinearMap.trace_eq_sum_inner _ ob]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : C (ob i) = ob i := hob_fix i
  change ⟪ob i, (conjOp C M).adjoint (ob i)⟫_ℂ = ⟪ob i, M (ob i)⟫_ℂ
  calc
    ⟪ob i, (conjOp C M).adjoint (ob i)⟫_ℂ = ⟪conjOp C M (ob i), ob i⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = ⟪C (M (C (ob i))), C (ob i)⟫_ℂ := by rw [conjOp_apply, hbi]
    _ = ⟪ob i, M (C (ob i))⟫_ℂ := inner_conjLinearIsometryEquiv C _ _
    _ = ⟪ob i, M (ob i)⟫_ℂ := by rw [hbi]

end TraceConjOp

end PaperLib.InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap _root_.InnerProductSpace PaperLib.InnerProductSpace

section TraceCriterion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

private lemma adjoint_conjOp_eq_of_isCSymmetric {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {A : H →L[ℂ] H} (hA : IsCSymmetric C A) : (conjOp C A).adjoint = A := by
  have hsq : conjOp C A = A.adjoint := by
    ext x
    have hx := congrArg C (DFunLike.congr_fun hA (C x))
    rw [conjOp_apply, hC (A.adjoint (C (C x))), hC x] at hx
    exact hx
  rw [hsq, adjoint_adjoint]

private lemma adjoint_conjOp_listProd {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) :
    ∀ l : List (H →L[ℂ] H), (∀ A ∈ l, IsCSymmetric C A) →
      (conjOp C l.prod).adjoint = l.reverse.prod
  | [], _ => by
      simp only [List.prod_nil, hC.conjOp_one, List.reverse_nil]
      exact adjoint_id
  | A :: t, hl => by
      have hA : IsCSymmetric C A := hl A List.mem_cons_self
      have ht : ∀ B ∈ t, IsCSymmetric C B := fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
      rw [List.prod_cons, hC.conjOp_mul, ← star_eq_adjoint, star_mul, star_eq_adjoint,
        star_eq_adjoint, adjoint_conjOp_eq_of_isCSymmetric hC hA,
        adjoint_conjOp_listProd hC t ht, List.reverse_cons, List.prod_append,
        List.prod_singleton]

variable [FiniteDimensional ℂ H]

/-- **Word-reversal trace invariance**: if `C` is a conjugation and every operator in `l` is
$C$-symmetric, then `l.prod` and `l.reverse.prod` have the same trace. -/
theorem trace_listProd_eq_reverse {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (l : List (H →L[ℂ] H)) (hl : ∀ A ∈ l, IsCSymmetric C A) :
    LinearMap.trace ℂ H ((l.prod : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      LinearMap.trace ℂ H ((l.reverse.prod : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
  rw [← adjoint_conjOp_listProd hC l hl]
  exact (PaperLib.InnerProductSpace.IsConjugation.trace_adjoint_conjOp hC l.prod).symm

/-- **Garcia--Poore--Tener (2012, Theorem 1) necessary trace criterion**: for every complex
symmetric operator `T` on a finite-dimensional complex Hilbert space `H`,
$\mathrm{tr}(T^2 (T (T^*)^2 - (T^*)^2 T) T^2 T^*) = 0$. -/
theorem IsComplexSymmetric.trace_sq_mul_commutator_adjoint_sq_eq_zero {T : H →L[ℂ] H}
    (hT : IsComplexSymmetric T) :
    LinearMap.trace ℂ H
        (((T ^ 2 * (T * T.adjoint ^ 2 - T.adjoint ^ 2 * T) * T ^ 2 * T.adjoint : H →L[ℂ] H) :
          H →ₗ[ℂ] H)) = 0 := by
  obtain ⟨C, hC, hCT⟩ := hT
  have hTa : IsCSymmetric C T.adjoint := hCT.adjoint hC
  let l : List (H →L[ℂ] H) := [T, T, T, T.adjoint, T.adjoint, T, T, T.adjoint]
  have hl : ∀ A ∈ l, IsCSymmetric C A := by
    intro A hA
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hrev := trace_listProd_eq_reverse hC l hl
  have hprod1 : l.prod = T ^ 2 * (T * T.adjoint ^ 2) * T ^ 2 * T.adjoint := by
    simp only [l, List.prod_cons, List.prod_nil, mul_one, pow_two, mul_assoc]
  have hprod2_rev : l.reverse.prod = T.adjoint * (T ^ 2 * T.adjoint ^ 2 * T ^ 3) := by
    simp only [l, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.prod_cons, List.prod_nil, mul_one, pow_two, pow_three, mul_assoc]
  have hcyc :
      LinearMap.trace ℂ H ((l.reverse.prod : H →L[ℂ] H) : H →ₗ[ℂ] H) =
        LinearMap.trace ℂ H
          (((T ^ 2 * (T.adjoint ^ 2 * T) * T ^ 2 * T.adjoint : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
    rw [hprod2_rev, toLinearMap_mul, LinearMap.trace_mul_comm]
    simp only [← toLinearMap_mul]
    congr 2
  have hsub :
      T ^ 2 * (T * T.adjoint ^ 2 - T.adjoint ^ 2 * T) * T ^ 2 * T.adjoint =
        T ^ 2 * (T * T.adjoint ^ 2) * T ^ 2 * T.adjoint -
          T ^ 2 * (T.adjoint ^ 2 * T) * T ^ 2 * T.adjoint := by
    noncomm_ring
  rw [hsub, toLinearMap_sub, map_sub, ← hprod1, hrev, hcyc, sub_self]

/-- Garcia--Poore--Tener degree-6 trace identity for complex symmetric operators:
$\mathrm{tr}(T^2 T^* T (T^*)^2) = \mathrm{tr}((T^*)^2 T T^* T^2)$. -/
theorem IsComplexSymmetric.trace_sq_mul_adjoint_mul_self_mul_adjoint_sq_eq {T : H →L[ℂ] H}
    (hT : IsComplexSymmetric T) :
    LinearMap.trace ℂ H (((T ^ 2 * T.adjoint * T * T.adjoint ^ 2 : H →L[ℂ] H) : H →ₗ[ℂ] H)) =
      LinearMap.trace ℂ H
        (((T.adjoint ^ 2 * T * T.adjoint * T ^ 2 : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
  obtain ⟨C, hC, hCT⟩ := hT
  have hTa : IsCSymmetric C T.adjoint := hCT.adjoint hC
  let l : List (H →L[ℂ] H) := [T, T, T.adjoint, T, T.adjoint, T.adjoint]
  have hl : ∀ A ∈ l, IsCSymmetric C A := by
    intro A hA
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hrev := trace_listProd_eq_reverse hC l hl
  have h1 : l.prod = T ^ 2 * T.adjoint * T * T.adjoint ^ 2 := by
    simp only [l, List.prod_cons, List.prod_nil, mul_one, pow_two, mul_assoc]
  have h2 : l.reverse.prod = T.adjoint ^ 2 * T * T.adjoint * T ^ 2 := by
    simp only [l, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.prod_cons, List.prod_nil, mul_one, pow_two, mul_assoc]
  rwa [h1, h2] at hrev

end TraceCriterion

end PaperLib.ContinuousLinearMap
