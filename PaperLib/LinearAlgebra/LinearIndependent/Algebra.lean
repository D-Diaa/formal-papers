/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Basis
import TauCeti.LinearAlgebra.LinearIndependent.Frobenius
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
import TauCeti.LinearAlgebra.LinearIndependent.Polynomial
import TauCeti.RingTheory.AlgebraTower

/-!
# Algebraic, Polynomial, Frobenius, and Character Criteria for Linear Independence

This module extends `TauCeti.LinearAlgebra.LinearIndependent.{Algebra, Polynomial, Frobenius,
MonoidHom}` with two-way characterizations, scalar-tower product equivalences, set-indexed
`LinearIndepOn` counterparts, and sharpness counterexamples. All results are proved
unconditionally under standard Lean axioms.

1. **Coefficient expansion and scalar-tower product equivalences**:
   Extending `TauCeti.linearIndependent_of_linearIndependent_mul_of_mem_span` and
   `LinearIndependent.of_smul_of_span_eq_top`, we establish module-level coefficient expansion both
   along scalar towers (`PaperLib.Algebra.linearIndependent_of_linearIndependent_smul_of_mem_span`)
   and across ambient algebras
   (`PaperLib.Algebra.linearIndependent_of_linearIndependent_smul_of_algebraMap_mem_span`),
   prove the two-way basis product equivalences
   `PaperLib.Algebra.linearIndependent_smul_iff_of_basis` and
   `PaperLib.Algebra.linearIndependent_mul_iff_of_basis` (with transposed and `LinearIndepOn`
   counterparts), and exhibit a quotient-algebra counterexample showing sharpness of
   `[FaithfulSMul S L]`.
2. **Two-way polynomial lifting and monomial-orbit independence**:
   Proving the converses to `LinearIndependent.polynomial` at `Semiring` / `AddCommMonoid`
   generality (`PaperLib.LinearIndependent.restrict_scalars_polynomial`,
   `PaperLib.LinearIndependent.X_smul_eq_zero_of_mem_span_polynomial`,
   `PaperLib.LinearIndependent.X_smul_eq_zero_of_mem_span_polynomial_iff`,
   `PaperLib.LinearIndependent.X_pow_smul_eq_zero_of_mem_span_polynomial_iff`, and
   `PaperLib.LinearIndependent.eq_zero_of_mem_span_of_eq_X_smul_polynomial`), we assemble
   `PaperLib.LinearIndependent.polynomial_iff` and `PaperLib.LinearIndependent.polynomial_iff'`,
   prove the monomial-orbit equivalence `PaperLib.LinearIndependent.X_pow_smul_iff`, and separate
   the hypotheses over `ℚ[X]`.
3. **Frobenius root independence and characteristic-`p` sharpness**:
   Building on `LinearIndependent.of_pow_expChar_pow`, we prove iterated exponent descent
   (`PaperLib.LinearIndependent.of_pow_expChar_pow_add`,
   `PaperLib.LinearIndependent.of_pow_expChar_pow_le`) and `LinearIndepOn` counterparts, establish
   `PaperLib.LinearIndependent.pow_expChar_pow_iff_of_isSeparable` and
   `PaperLib.LinearIndependent.pow_expChar_pow_iff_of_bijective_frobenius`, and give both positive
   (`ZMod 2` in `(ZMod 2)[X]`) and sharp inseparable (`𝔽₂[X²]` in `𝔽₂[X]`) examples.
4. **Dedekind character independence and characteristic-`2` sharpness**:
   Extending `TauCeti.LinearAlgebra.LinearIndependent.MonoidHom`, we prove weighted Dedekind
   coefficient identification (`PaperLib.MonoidHom.sum_smul_apply_eq_iff`,
   `PaperLib.MonoidHom.sum_smul_apply_eq_zero_iff`), two-way set and pair equivalences
   (`PaperLib.MonoidHom.finset_eq_iff_forall_sum_apply_eq`,
   `PaperLib.MonoidHom.add_eq_add_iff_of_two_ne_zero`), constant-card sum rigidity
   (`PaperLib.MonoidHom.subset_singleton_one_of_forall_sum_apply_eq_card`,
   `PaperLib.MonoidHom.forall_sum_apply_eq_card_iff_subset_singleton_one`,
   `PaperLib.MonoidHom.eq_singleton_one_of_forall_sum_apply_eq_card`), and the characteristic-`2`
   counterexample `PaperLib.MonoidHom.one_ne_id_zmodTwo_and_add_self_eq`.

## Main results

* `PaperLib.Algebra.linearIndependent_of_linearIndependent_smul_of_mem_span`,
  `PaperLib.Algebra.linearIndependent_of_linearIndependent_smul_of_algebraMap_mem_span`,
  `PaperLib.Algebra.linearIndependent_smul_iff_of_basis`,
  `PaperLib.Algebra.linearIndependent_mul_iff_of_basis`,
  `PaperLib.Algebra.not_linearIndependent_quotientSpanX`
* `PaperLib.LinearIndependent.restrict_scalars_polynomial`,
  `PaperLib.LinearIndependent.X_smul_eq_zero_of_mem_span_polynomial`,
  `PaperLib.LinearIndependent.X_smul_eq_zero_of_mem_span_polynomial_iff`,
  `PaperLib.LinearIndependent.eq_zero_of_mem_span_of_eq_X_smul_polynomial`,
  `PaperLib.LinearIndependent.polynomial_iff`, `PaperLib.LinearIndependent.polynomial_iff'`,
  `PaperLib.LinearIndependent.X_pow_smul_iff`
* `PaperLib.LinearIndependent.of_pow_expChar_pow_add`,
  `PaperLib.LinearIndepOn.of_pow_expChar_pow`,
  `PaperLib.LinearIndependent.pow_expChar_pow_iff_of_isSeparable`,
  `PaperLib.LinearIndependent.pow_expChar_pow_iff_of_bijective_frobenius`,
  `PaperLib.LinearIndependent.linearIndependent_zmodTwo_one_X_and_sq`,
  `PaperLib.LinearIndependent.linearIndependent_expandTwoRange_one_X_and_not_sq`
* `PaperLib.MonoidHom.sum_smul_apply_eq_iff`,
  `PaperLib.MonoidHom.sum_smul_apply_eq_zero_iff`,
  `PaperLib.MonoidHom.finset_eq_iff_forall_sum_apply_eq`,
  `PaperLib.MonoidHom.add_eq_add_iff_of_two_ne_zero`,
  `PaperLib.MonoidHom.subset_singleton_one_of_forall_sum_apply_eq_card`,
  `PaperLib.MonoidHom.forall_sum_apply_eq_card_iff_subset_singleton_one`,
  `PaperLib.MonoidHom.eq_singleton_one_of_forall_sum_apply_eq_card`,
  `PaperLib.MonoidHom.one_ne_id_zmodTwo_and_add_self_eq`

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Springer,
  doi:10.1007/978-1-4613-0041-0.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  ISBN 3-540-64243-9.
* [N. Bourbaki, *Algebra. II. Chapters 4–7*][bourbaki1981] (1990), Springer-Verlag, Berlin,
  ISBN 3-540-19375-8.

## Tags

linear independence, scalar tower, polynomial ring, Frobenius, Dedekind character independence
-/

public section

namespace PaperLib

private lemma one_ne_zero_quotient_span_X (R : Type*) [CommRing R] [Nontrivial R] :
    (1 : Polynomial R ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial R))) ≠ 0 := by
  intro h10
  have hmem : (1 : Polynomial R) ∈ Ideal.span ({Polynomial.X} : Set (Polynomial R)) := by
    simpa only [map_one] using Ideal.Quotient.eq_zero_iff_mem.mp h10
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hc := congr_arg (fun p ↦ p.coeff 0) hq
  simp at hc

private lemma linearIndependent_one_X (F : Type*) [Ring F] :
    LinearIndependent F (![1, Polynomial.X] : Fin 2 → Polynomial F) := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h0 := congr_arg (fun p ↦ p.coeff 0) h
  have h1 := congr_arg (fun p ↦ p.coeff 1) h
  simp only [Polynomial.smul_eq_C_mul, mul_one, Polynomial.coeff_add, Polynomial.coeff_C_zero,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, add_zero, Polynomial.coeff_zero,
    Polynomial.coeff_C_of_ne_zero one_ne_zero, Polynomial.coeff_X_one, zero_add] at h0 h1
  exact ⟨h0, h1⟩

/-! ### 1. Coefficient expansion and scalar-tower product equivalences -/

namespace Algebra

section ScalarTowerModule

variable {R S M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
  [Module R S] [Module S M] [Module R M] [IsScalarTower R S M]

/-- If a family `γ : κ → S` spans `S` as an `R`-module and the scalar products `γ p.2 • β p.1` in
`M` are `R`-linearly independent, then `β` is `S`-linearly independent. Unlike
`TauCeti.linearIndependent_of_linearIndependent_mul_of_mem_span`, where `γ` lives in the target
algebra and spans only the homomorphic image of `S`, no faithfulness assumption on `M` is needed
when `γ` spans `S` itself. -/
theorem linearIndependent_of_linearIndependent_smul_of_mem_span {κ ι : Type*} {γ : κ → S}
    {β : ι → M} (hγ : ∀ x : S, x ∈ Submodule.span R (Set.range γ))
    (h : LinearIndependent R fun p : ι × κ ↦ γ p.2 • β p.1) :
    LinearIndependent S β := by
  refine LinearIndependent.of_smul_of_span_eq_top ?_ (Submodule.eq_top_iff'.mpr hγ)
  exact (linearIndependent_equiv' (Equiv.prodComm κ ι) rfl).mpr h

/-- For an `R`-basis `γ` of `S` in a scalar tower `R → S → M`, the product family
`p ↦ γ p.2 • β p.1` indexed by `ι × κ` is `R`-linearly independent if and only if `β` is
`S`-linearly independent. -/
theorem linearIndependent_smul_iff_of_basis {κ ι : Type*} (γ : Module.Basis κ R S) {β : ι → M} :
    LinearIndependent R (fun p : ι × κ ↦ γ p.2 • β p.1) ↔ LinearIndependent S β :=
  ⟨linearIndependent_of_linearIndependent_smul_of_mem_span γ.mem_span, fun h ↦
    (linearIndependent_equiv' (Equiv.prodComm κ ι) rfl).mp
      (linearIndependent_smul γ.linearIndependent h)⟩

/-- Transposed-index version of `PaperLib.Algebra.linearIndependent_smul_iff_of_basis` indexed by
`κ × ι`. -/
theorem linearIndependent_smul_iff_of_basis' {κ ι : Type*} (γ : Module.Basis κ R S) {β : ι → M} :
    LinearIndependent R (fun p : κ × ι ↦ γ p.1 • β p.2) ↔ LinearIndependent S β := by
  rw [← linearIndependent_smul_iff_of_basis γ]
  exact linearIndependent_equiv' (Equiv.prodComm κ ι) rfl

/-- Set-indexed counterpart of `PaperLib.Algebra.linearIndependent_smul_iff_of_basis`: for an
`R`-basis `γ` of `S` and `s : Set ι`, `p ↦ γ p.2 • β p.1` is `R`-linearly independent on
`s ×ˢ Set.univ` if and only if `β` is `S`-linearly independent on `s`. -/
theorem linearIndepOn_smul_iff_of_basis {κ ι : Type*} (γ : Module.Basis κ R S) {β : ι → M}
    {s : Set ι} :
    LinearIndepOn R (fun p : ι × κ ↦ γ p.2 • β p.1) (s ×ˢ (Set.univ : Set κ)) ↔
      LinearIndepOn S β s := by
  let e : (s ×ˢ (Set.univ : Set κ)) ≃ s × κ :=
    { toFun := fun p ↦ (⟨p.1.1, p.2.1⟩, p.1.2)
      invFun := fun q ↦ ⟨(q.1.1, q.2), ⟨q.1.2, trivial⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [LinearIndepOn, LinearIndepOn, ← linearIndependent_smul_iff_of_basis γ]
  exact linearIndependent_equiv' e rfl

end ScalarTowerModule

section AmbientAlgebraModule

/-- Module-action generalization of `TauCeti.linearIndependent_of_linearIndependent_mul_of_mem_span`
without requiring an `R`-algebra structure on `S`: if `R` and `S` both map to an ambient semiring
`A` acting compatibly on `M`, `S` acts faithfully on `A`, every `algebraMap S A x` lies in the
`R`-span of `γ : κ → A`, and `p ↦ γ p.2 • β p.1` is `R`-linearly independent in `M`, then `β` is
`S`-linearly independent in `M`. -/
theorem linearIndependent_of_linearIndependent_smul_of_algebraMap_mem_span {R S A M : Type*}
    [CommSemiring R] [CommSemiring S] [Semiring A] [AddCommMonoid M]
    [Algebra R A] [Algebra S A] [FaithfulSMul S A]
    [Module R M] [Module S M] [Module A M] [IsScalarTower R A M] [IsScalarTower S A M]
    {κ ι : Type*} {γ : κ → A} {β : ι → M}
    (hγ : ∀ x : S, algebraMap S A x ∈ Submodule.span R (Set.range γ))
    (h : LinearIndependent R fun p : ι × κ ↦ γ p.2 • β p.1) :
    LinearIndependent S β := by
  classical
  choose c hc using fun x ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (hγ x)
  rw [linearIndependent_iff'ₛ] at h ⊢
  intro s f g hfg i hi
  let T := s.biUnion fun j ↦ (c (f j)).support ∪ (c (g j)).support
  have hexpand (x : S) (hx : (c x).support ⊆ T) :
      algebraMap S A x = ∑ m ∈ T, c x m • γ m := by
    rw [← hc x, Finsupp.sum_of_support_subset _ hx]
    intro m _
    simp
  have hsum (a : ι → S) (ha : ∀ j ∈ s, (c (a j)).support ⊆ T) :
      ∑ j ∈ s, a j • β j = ∑ p ∈ s ×ˢ T, c (a p.1) p.2 • (γ p.2 • β p.1) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← algebraMap_smul A (a j) (β j), hexpand (a j) (ha j hj), Finset.sum_smul]
    exact Finset.sum_congr rfl fun m _ ↦ smul_assoc _ _ _
  have hT (j : ι) (hj : j ∈ s) : (c (f j)).support ∪ (c (g j)).support ⊆ T :=
    Finset.subset_biUnion_of_mem (fun j ↦ (c (f j)).support ∪ (c (g j)).support) hj
  have hf : ∀ j ∈ s, (c (f j)).support ⊆ T := fun j hj ↦
    Finset.subset_union_left.trans (hT j hj)
  have hg : ∀ j ∈ s, (c (g j)).support ⊆ T := fun j hj ↦
    Finset.subset_union_right.trans (hT j hj)
  have hcoeff := h (s ×ˢ T) (fun p ↦ c (f p.1) p.2) (fun p ↦ c (g p.1) p.2)
    ((hsum f hf).symm.trans (hfg.trans (hsum g hg)))
  apply FaithfulSMul.algebraMap_injective S A
  rw [hexpand (f i) (hf i hi), hexpand (g i) (hg i hi)]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [hcoeff (i, m) (Finset.mem_product.mpr ⟨hi, hm⟩)]

end AmbientAlgebraModule

section AlgebraTower

variable {R S L : Type*} [CommSemiring R] [CommSemiring S] [Semiring L]
  [Algebra R S] [Algebra S L] [Algebra R L] [IsScalarTower R S L]

/-- For an `R`-basis `γ` of `S` in an algebra tower `R → S → L`, the product family
`p ↦ algebraMap S L (γ p.2) * β p.1` indexed by `ι × κ` is `R`-linearly independent in `L` if and
only if `β` is `S`-linearly independent in `L`. -/
theorem linearIndependent_mul_iff_of_basis {κ ι : Type*} (γ : Module.Basis κ R S) {β : ι → L} :
    LinearIndependent R (fun p : ι × κ ↦ algebraMap S L (γ p.2) * β p.1) ↔
      LinearIndependent S β := by
  simp_rw [← _root_.Algebra.smul_def]
  exact linearIndependent_smul_iff_of_basis γ

/-- Transposed-index version of `PaperLib.Algebra.linearIndependent_mul_iff_of_basis` indexed by
`κ × ι`. -/
theorem linearIndependent_mul_iff_of_basis' {κ ι : Type*} (γ : Module.Basis κ R S) {β : ι → L} :
    LinearIndependent R (fun p : κ × ι ↦ algebraMap S L (γ p.1) * β p.2) ↔
      LinearIndependent S β := by
  simp_rw [← _root_.Algebra.smul_def]
  exact linearIndependent_smul_iff_of_basis' γ

/-- Set-indexed counterpart of `PaperLib.Algebra.linearIndependent_mul_iff_of_basis`: for an
`R`-basis `γ` of `S` in `R → S → L` and `s : Set ι`, `p ↦ algebraMap S L (γ p.2) * β p.1` is
`R`-linearly independent on `s ×ˢ Set.univ` if and only if `β` is `S`-linearly independent on
`s`. -/
theorem linearIndepOn_mul_iff_of_basis {κ ι : Type*} (γ : Module.Basis κ R S) {β : ι → L}
    {s : Set ι} :
    LinearIndepOn R (fun p : ι × κ ↦ algebraMap S L (γ p.2) * β p.1) (s ×ˢ (Set.univ : Set κ)) ↔
      LinearIndepOn S β s := by
  simp_rw [← _root_.Algebra.smul_def]
  exact linearIndepOn_smul_iff_of_basis γ

end AlgebraTower

/-- Sharpness counterexample for `[FaithfulSMul S L]` in
`TauCeti.linearIndependent_of_linearIndependent_mul_of_mem_span`: in the commutative product algebra
`A = Fin 4 → L₀` over `L₀ = (ZMod 2)[X] ⧸ Ideal.span {X}`, every `algebraMap (ZMod 2)[X] A f` lies
in the `ZMod 2`-span of `γ = ![![1, 1, 0, 0], ![0, 0, 1, 1]]` and `p ↦ γ p.2 * β p.1` is
`ZMod 2`-linearly independent for `β = ![![1, 0, 1, 0], ![0, 1, 0, 1]]`, yet `β` is not
`(ZMod 2)[X]`-linearly independent because `X • β 0 = 0`. -/
theorem not_linearIndependent_quotientSpanX :
    let L₀ := Polynomial (ZMod 2) ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial (ZMod 2)))
    let A := Fin 4 → L₀
    let γ : Fin 2 → A := ![![1, 1, 0, 0], ![0, 0, 1, 1]]
    let β : Fin 2 → A := ![![1, 0, 1, 0], ![0, 1, 0, 1]]
    (∀ f : Polynomial (ZMod 2),
      algebraMap (Polynomial (ZMod 2)) A f ∈ Submodule.span (ZMod 2) (Set.range γ)) ∧
    LinearIndependent (ZMod 2) (fun p : Fin 2 × Fin 2 ↦ γ p.2 * β p.1) ∧
    ¬ LinearIndependent (Polynomial (ZMod 2)) β := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let I : Ideal (Polynomial (ZMod 2)) := Ideal.span ({Polynomial.X} : Set (Polynomial (ZMod 2)))
  let L₀ := Polynomial (ZMod 2) ⧸ I
  let A := Fin 4 → L₀
  let β : Fin 2 → A := ![![1, 0, 1, 0], ![0, 1, 0, 1]]
  have h10 : (1 : L₀) ≠ 0 := one_ne_zero_quotient_span_X (ZMod 2)
  have hX0 : Ideal.Quotient.mk I Polynomial.X = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hmk (f : Polynomial (ZMod 2)) :
      Ideal.Quotient.mk I f = (f.coeff 0) • (1 : L₀) := by
    change Ideal.Quotient.mkₐ (ZMod 2) I f = (f.coeff 0) • (1 : L₀)
    conv_lhs => rw [← Polynomial.X_mul_divX_add f]
    rw [map_add, map_mul]
    have hX0' : Ideal.Quotient.mkₐ (ZMod 2) I Polynomial.X = 0 := hX0
    have hC : Polynomial.C (f.coeff 0) = (f.coeff 0) • (1 : Polynomial (ZMod 2)) := by
      rw [Polynomial.smul_eq_C_mul, mul_one]
    rw [hX0', zero_mul, zero_add, hC, map_smul, map_one]
  refine ⟨fun f ↦ ?_, ?_, ?_⟩
  · rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun _ ↦ f.coeff 0, ?_⟩
    ext k
    have hfk : algebraMap (Polynomial (ZMod 2)) A f k = (f.coeff 0) • (1 : L₀) := hmk f
    rw [hfk]
    fin_cases k <;> simp [Fin.sum_univ_two]
  · rw [Fintype.linearIndependent_iff]
    intro g hsum p
    have hsum' (k : Fin 4) := congr_fun hsum k
    have h0 := hsum' 0
    have h1 := hsum' 1
    have h2 := hsum' 2
    have h3 := hsum' 3
    simp only [Fin.isValue, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Fintype.sum_prod_type, Fin.sum_univ_two,
      one_mul, Matrix.cons_val_one, zero_mul, smul_zero, add_zero, Pi.zero_apply, smul_eq_zero,
      zero_add, Matrix.cons_val] at h0 h1 h2 h3
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · exact h0.resolve_right h10
    · exact h2.resolve_right h10
    · exact h1.resolve_right h10
    · exact h3.resolve_right h10
  · rw [LinearIndependent.pair_iff]
    push Not
    refine ⟨Polynomial.X, 0, ?_, fun hX _ ↦ Polynomial.X_ne_zero hX⟩
    ext k
    simp only [zero_smul, add_zero, Pi.zero_apply]
    change Ideal.Quotient.mk I Polynomial.X * β 0 k = 0
    rw [hX0, zero_mul]

end Algebra

/-! ### 2. Two-way polynomial lifting and monomial-orbit independence -/

namespace LinearIndependent

open Polynomial

section Semiring

variable {k M ι : Type*} [Semiring k] [AddCommMonoid M]

/-- If `b : ι → M` is linearly independent over `k[X]`, then the indeterminate `X` acts with
trivial kernel on `Submodule.span k[X] (Set.range b)`. -/
theorem X_smul_eq_zero_of_mem_span_polynomial [Module k[X] M] {b : ι → M}
    (h : LinearIndependent k[X] b) {x : M} (hx : x ∈ Submodule.span k[X] (Set.range b))
    (hX : (X : k[X]) • x = 0) : x = 0 := by
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have hsum : ∑ i ∈ c.support, (X * c i) • b i = ∑ i ∈ c.support, (0 : k[X]) • b i := by
    rw [Finsupp.sum, Finset.smul_sum] at hX
    simpa only [mul_smul, zero_smul, Finset.sum_const_zero] using hX
  have hc := linearIndependent_iff'ₛ.mp h c.support (fun i ↦ X * c i) (fun _ ↦ 0) hsum
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hci : c i = 0 := by
    ext n
    simpa only [coeff_zero, coeff_X_mul] using congr_arg (fun p ↦ p.coeff (n + 1)) (hc i hi)
  rw [hci, zero_smul]

/-- Two-way form of `PaperLib.LinearIndependent.X_smul_eq_zero_of_mem_span_polynomial`: on the
`k[X]`-span of a `k[X]`-linearly independent family `b`, scalar multiplication by `X` vanishes only
at `0`. -/
theorem X_smul_eq_zero_of_mem_span_polynomial_iff [Module k[X] M] {b : ι → M}
    (h : LinearIndependent k[X] b) {x : M} (hx : x ∈ Submodule.span k[X] (Set.range b)) :
    (X : k[X]) • x = 0 ↔ x = 0 :=
  ⟨X_smul_eq_zero_of_mem_span_polynomial h hx, fun hx0 ↦ by simp [hx0]⟩

/-- Iterated power form of `PaperLib.LinearIndependent.X_smul_eq_zero_of_mem_span_polynomial`: for
every `n : ℕ`, `(X : k[X]) ^ n` acts injectively at `0` on `Submodule.span k[X] (Set.range b)`. -/
theorem X_pow_smul_eq_zero_of_mem_span_polynomial [Module k[X] M] {b : ι → M}
    (h : LinearIndependent k[X] b) (n : ℕ) {x : M} (hx : x ∈ Submodule.span k[X] (Set.range b))
    (hX : ((X : k[X]) ^ n) • x = 0) : x = 0 := by
  induction n generalizing x with
  | zero => simpa using hX
  | succ n ih =>
    rw [pow_succ', mul_smul] at hX
    exact ih hx (X_smul_eq_zero_of_mem_span_polynomial h (Submodule.smul_mem _ _ hx) hX)

/-- Two-way form of `PaperLib.LinearIndependent.X_pow_smul_eq_zero_of_mem_span_polynomial`. -/
theorem X_pow_smul_eq_zero_of_mem_span_polynomial_iff [Module k[X] M] {b : ι → M}
    (h : LinearIndependent k[X] b) (n : ℕ) {x : M} (hx : x ∈ Submodule.span k[X] (Set.range b)) :
    ((X : k[X]) ^ n) • x = 0 ↔ x = 0 :=
  ⟨X_pow_smul_eq_zero_of_mem_span_polynomial h n hx, fun hx0 ↦ by simp [hx0]⟩

variable [Module k M] [Module k[X] M] [IsScalarTower k k[X] M]

/-- Restricting scalars from `k[X]` to `k` along `Polynomial.C` preserves linear independence over
any semiring `k`. -/
theorem restrict_scalars_polynomial {b : ι → M} (h : LinearIndependent k[X] b) :
    LinearIndependent k b :=
  h.restrict_scalars (by simpa [Polynomial.smul_eq_C_mul] using Polynomial.C_injective)

/-- If `b : ι → M` is linearly independent over `k[X]`, then `Submodule.span k (Set.range b)` meets
`(X : k[X]) • Submodule.span k[X] (Set.range b)` only in `0`. -/
theorem eq_zero_of_mem_span_of_eq_X_smul_polynomial {b : ι → M} (h : LinearIndependent k[X] b)
    {z y : M} (hz : z ∈ Submodule.span k (Set.range b))
    (hy : y ∈ Submodule.span k[X] (Set.range b)) (hzy : z = (X : k[X]) • y) : z = 0 := by
  classical
  obtain ⟨cz, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  obtain ⟨cy, hy_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  let s := cz.support ∪ cy.support
  have hcz : cz.sum (fun i r ↦ r • b i) = ∑ i ∈ s, C (cz i) • b i := by
    rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smul_one_smul k[X] (cz i) (b i), smul_eq_C_mul, mul_one]
    · simp
  have hcy : (X : k[X]) • y = ∑ i ∈ s, (X * cy i) • b i := by
    rw [← hy_eq, Finsupp.sum_of_support_subset _ Finset.subset_union_right, Finset.smul_sum]
    · exact Finset.sum_congr rfl fun i _ ↦ (mul_smul X (cy i) (b i)).symm
    · simp
  have hcoeff := linearIndependent_iff'ₛ.mp h s (fun i ↦ C (cz i)) (fun i ↦ X * cy i)
    (hcz.symm.trans (hzy.trans hcy))
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_s : i ∈ s := Finset.mem_union_left _ hi
  have h0 := congr_arg (fun p ↦ p.coeff 0) (hcoeff i hi_s)
  simp only [coeff_C_zero, coeff_X_mul_zero] at h0
  rw [h0, zero_smul]

/-- Monomial-orbit characterization of `k[X]`-linear independence: `b : ι → M` is `k[X]`-linearly
independent if and only if the family `(i, n) ↦ X ^ n • b i` is `k`-linearly independent. -/
theorem X_pow_smul_iff {b : ι → M} :
    LinearIndependent k (fun p : ι × ℕ ↦ (X : k[X]) ^ p.2 • b p.1) ↔
      LinearIndependent k[X] b := by
  have hbasis : ∀ n : ℕ, Polynomial.basisMonomials k n = (X : k[X]) ^ n := fun n ↦
    (congr_fun (Polynomial.coe_basisMonomials k) n).trans (Polynomial.monomial_one_right_eq_X_pow n)
  simpa only [hbasis] using
    Algebra.linearIndependent_smul_iff_of_basis (Polynomial.basisMonomials k)

end Semiring

section Algebra

/-- Algebra-multiplication specialization of `PaperLib.LinearIndependent.X_pow_smul_iff`: in a
`k[X]`-algebra `A` forming a scalar tower over a commutative semiring `k`, `b : ι → A` is
`k[X]`-linearly independent if and only if `(i, n) ↦ algebraMap k[X] A (X ^ n) * b i` is
`k`-linearly independent. -/
theorem X_pow_mul_iff {k A ι : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Algebra k[X] A]
    [IsScalarTower k k[X] A] {b : ι → A} :
    LinearIndependent k (fun p : ι × ℕ ↦ algebraMap k[X] A ((X : k[X]) ^ p.2) * b p.1) ↔
      LinearIndependent k[X] b := by
  simp_rw [← _root_.Algebra.smul_def]
  exact X_pow_smul_iff

end Algebra

section Ring

variable {k M ι : Type*} [Ring k] [AddCommGroup M] [Module k M] [Module k[X] M]
  [IsScalarTower k k[X] M] {b : ι → M}

/-- Two-way polynomial lifting criterion conditioned on `k`-linear independence: a `k`-linearly
independent family `b` in a `k[X]`-module `M` is `k[X]`-linearly independent if and only if `X` acts
with zero kernel on `Submodule.span k[X] (Set.range b)` and `Submodule.span k (Set.range b)` meets
`(X : k[X]) • Submodule.span k[X] (Set.range b)` only in `0`. -/
theorem polynomial_iff (hli : LinearIndependent k b) :
    LinearIndependent k[X] b ↔
      (∀ x ∈ Submodule.span k[X] (Set.range b), (X : k[X]) • x = 0 → x = 0) ∧
        ∀ z ∈ Submodule.span k (Set.range b), ∀ y ∈ Submodule.span k[X] (Set.range b),
          z = (X : k[X]) • y → z = 0 :=
  ⟨fun h ↦ ⟨fun _ hx hX ↦ X_smul_eq_zero_of_mem_span_polynomial h hx hX,
      fun _ hz _ hy hzy ↦ eq_zero_of_mem_span_of_eq_X_smul_polynomial h hz hy hzy⟩,
    fun ⟨hreg, hdisj⟩ ↦ hli.polynomial hreg hdisj⟩

/-- Unconditioned three-conjunct characterization of `k[X]`-linear independence in terms of
`k`-linear independence, `X`-regularity on the `k[X]`-span, and trivial intersection of the `k`-span
with `X` times the `k[X]`-span. -/
theorem polynomial_iff' :
    LinearIndependent k[X] b ↔
      LinearIndependent k b ∧
        (∀ x ∈ Submodule.span k[X] (Set.range b), (X : k[X]) • x = 0 → x = 0) ∧
          ∀ z ∈ Submodule.span k (Set.range b), ∀ y ∈ Submodule.span k[X] (Set.range b),
            z = (X : k[X]) • y → z = 0 :=
  ⟨fun h ↦ ⟨restrict_scalars_polynomial h, (polynomial_iff (restrict_scalars_polynomial h)).mp h⟩,
    fun ⟨hli, hcond⟩ ↦ (polynomial_iff hli).mpr hcond⟩

end Ring

section Examples

/-- Sharpness counterexample for the `X`-regularity condition in
`PaperLib.LinearIndependent.polynomial_iff`: in the product module `M × M` over
`M = ℚ[X] ⧸ Ideal.span {X}`, the pair `b = ![(1, 0), (0, 1)]` is `ℚ`-linearly independent and its
`ℚ`-span meets `X • (M × M) = 0` only in `0`, yet `b` is not `ℚ[X]`-linearly independent because
`X • (1, 0) = 0`. -/
theorem not_linearIndependent_polynomial_quotientSpanX :
    let M := Polynomial ℚ ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))
    let b : Fin 2 → M × M := ![(1, 0), (0, 1)]
    LinearIndependent ℚ b ∧
    (∀ z ∈ Submodule.span ℚ (Set.range b),
      ∀ y ∈ Submodule.span (Polynomial ℚ) (Set.range b),
        z = (Polynomial.X : Polynomial ℚ) • y → z = 0) ∧
    ¬ LinearIndependent (Polynomial ℚ) b := by
  let I : Ideal (Polynomial ℚ) := Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))
  let M := Polynomial ℚ ⧸ I
  have h10 : (1 : M) ≠ 0 := one_ne_zero_quotient_span_X ℚ
  have hX0 : Ideal.Quotient.mk I Polynomial.X = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  refine ⟨?_, ?_, ?_⟩
  · rw [_root_.LinearIndependent.pair_iff]
    intro c d h
    have h1 := congr_arg Prod.fst h
    have h2 := congr_arg Prod.snd h
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add,
      Prod.fst_zero, Prod.snd_zero] at h1 h2
    exact ⟨(smul_eq_zero_iff_left h10).mp h1, (smul_eq_zero_iff_left h10).mp h2⟩
  · intro z _ y _ hzy
    have hy0 : (Polynomial.X : Polynomial ℚ) • y = 0 := by
      ext <;> (change Ideal.Quotient.mk I Polynomial.X * _ = 0; rw [hX0, zero_mul])
    exact hzy.trans hy0
  · rw [_root_.LinearIndependent.pair_iff]
    push Not
    refine ⟨Polynomial.X, 0, ?_, fun hX _ ↦ Polynomial.X_ne_zero hX⟩
    simp only [zero_smul, add_zero]
    ext
    · change Ideal.Quotient.mk I Polynomial.X * 1 = 0; rw [hX0, zero_mul]
    · change Ideal.Quotient.mk I Polynomial.X * 0 = 0; rw [hX0, zero_mul]

/-- Sharpness counterexample for the span-disjointness condition in
`PaperLib.LinearIndependent.polynomial_iff`: in `ℚ[X]`, the pair `![1, X]` is `ℚ`-linearly
independent and `X` acts injectively on all of `ℚ[X]`, yet `![1, X]` is not `ℚ[X]`-linearly
independent because `X ∈ span ℚ {1, X}` equals `X • 1`. -/
theorem not_linearIndependent_polynomial_one_X :
    LinearIndependent ℚ (![1, Polynomial.X] : Fin 2 → Polynomial ℚ) ∧
    (∀ x : Polynomial ℚ, (Polynomial.X : Polynomial ℚ) • x = 0 → x = 0) ∧
    ¬ LinearIndependent (Polynomial ℚ) (![1, Polynomial.X] : Fin 2 → Polynomial ℚ) := by
  refine ⟨linearIndependent_one_X ℚ, fun x hx ↦ ?_, ?_⟩
  · exact (mul_eq_zero.mp hx).resolve_left Polynomial.X_ne_zero
  · rw [_root_.LinearIndependent.pair_iff]
    push Not
    refine ⟨Polynomial.X, -1, ?_, fun hX _ ↦ Polynomial.X_ne_zero hX⟩
    simp [smul_eq_mul]

/-- Positive example for `PaperLib.LinearIndependent.polynomial_iff`: the standard pair
`![(1, 0), (0, 1)]` in `ℚ[X] × ℚ[X]` is linearly independent over `ℚ[X]`. -/
theorem linearIndependent_polynomial_inl_inr :
    LinearIndependent (Polynomial ℚ)
      (![((1 : Polynomial ℚ), (0 : Polynomial ℚ)), (0, 1)] :
        Fin 2 → Polynomial ℚ × Polynomial ℚ) := by
  rw [_root_.LinearIndependent.pair_iff]
  intro p q h
  simpa using h

end Examples

end LinearIndependent

namespace LinearIndepOn

open Polynomial

/-- Restricting scalars from `k[X]` to `k` preserves set-indexed `LinearIndepOn`. -/
theorem restrict_scalars_polynomial {k M ι : Type*} [Semiring k] [AddCommMonoid M] [Module k M]
    [Module k[X] M] [IsScalarTower k k[X] M] {b : ι → M} {s : Set ι}
    (h : LinearIndepOn k[X] b s) : LinearIndepOn k b s :=
  LinearIndependent.restrict_scalars_polynomial h

/-- Set-indexed counterpart of `PaperLib.LinearIndependent.X_pow_smul_iff`. -/
theorem X_pow_smul_iff {k M ι : Type*} [Semiring k] [AddCommMonoid M] [Module k M]
    [Module k[X] M] [IsScalarTower k k[X] M] {b : ι → M} {s : Set ι} :
    LinearIndepOn k (fun p : ι × ℕ ↦ (X : k[X]) ^ p.2 • b p.1) (s ×ˢ (Set.univ : Set ℕ)) ↔
      LinearIndepOn k[X] b s := by
  have hbasis : ∀ n : ℕ, Polynomial.basisMonomials k n = (X : k[X]) ^ n := fun n ↦
    (congr_fun (Polynomial.coe_basisMonomials k) n).trans (Polynomial.monomial_one_right_eq_X_pow n)
  simpa only [hbasis] using
    Algebra.linearIndepOn_smul_iff_of_basis (Polynomial.basisMonomials k) (β := b) (s := s)

/-- Set-indexed counterpart of `LinearIndependent.polynomial`. -/
theorem polynomial {k M ι : Type*} [Ring k] [AddCommGroup M] [Module k M] [Module k[X] M]
    [IsScalarTower k k[X] M] {b : ι → M} {s : Set ι} (hli : LinearIndepOn k b s)
    (hreg : ∀ x ∈ Submodule.span k[X] (b '' s), (X : k[X]) • x = 0 → x = 0)
    (hdisj : ∀ z ∈ Submodule.span k (b '' s), ∀ y ∈ Submodule.span k[X] (b '' s),
      z = (X : k[X]) • y → z = 0) :
    LinearIndepOn k[X] b s := by
  rw [LinearIndepOn] at hli ⊢
  rw [← Set.range_domRestrict] at hreg hdisj
  exact hli.polynomial hreg hdisj

/-- Set-indexed two-way polynomial lifting criterion conditioned on `LinearIndepOn k b s`. -/
theorem polynomial_iff {k M ι : Type*} [Ring k] [AddCommGroup M] [Module k M] [Module k[X] M]
    [IsScalarTower k k[X] M] {b : ι → M} {s : Set ι} (hli : LinearIndepOn k b s) :
    LinearIndepOn k[X] b s ↔
      (∀ x ∈ Submodule.span k[X] (b '' s), (X : k[X]) • x = 0 → x = 0) ∧
        ∀ z ∈ Submodule.span k (b '' s), ∀ y ∈ Submodule.span k[X] (b '' s),
          z = (X : k[X]) • y → z = 0 := by
  rw [LinearIndepOn, ← Set.range_domRestrict]
  exact LinearIndependent.polynomial_iff hli

end LinearIndepOn

/-! ### 3. Frobenius root independence, iterated towers, and characteristic-`p` sharpness -/

section FrobeniusRoots

namespace LinearIndependent

section Reduced

variable {K L ι : Type*} [CommRing K] [IsReduced K] [CommRing L] [Algebra K L]

/-- Iterated Frobenius tower descent: in an algebra `L` of exponential characteristic `p` over a
reduced commutative ring `K`, if the `p ^ (n + m)`-th powers `v i ^ p ^ (n + m)` are `K`-linearly
independent, then so are the intermediate `p ^ n`-th powers `v i ^ p ^ n`. -/
theorem of_pow_expChar_pow_add (p n m : ℕ) [ExpChar L p] {v : ι → L}
    (h : LinearIndependent K fun i ↦ v i ^ p ^ (n + m)) :
    LinearIndependent K fun i ↦ v i ^ p ^ n := by
  refine _root_.LinearIndependent.of_pow_expChar_pow p m ?_
  simpa only [← pow_mul, ← pow_add] using h

/-- Monotone exponent descent for Frobenius powers: if `n ≤ m` and `v i ^ p ^ m` is `K`-linearly
independent over a reduced commutative ring `K`, then `v i ^ p ^ n` is `K`-linearly independent. -/
theorem of_pow_expChar_pow_le (p : ℕ) {n m : ℕ} (hnm : n ≤ m) [ExpChar L p] {v : ι → L}
    (h : LinearIndependent K fun i ↦ v i ^ p ^ m) :
    LinearIndependent K fun i ↦ v i ^ p ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact of_pow_expChar_pow_add p n k h

end Reduced

section Separable

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]

/-- Over a separable field extension `L / K` of exponential characteristic `p`, the `p ^ n`-th
powers `v i ^ p ^ n` are `K`-linearly independent if and only if `v` is `K`-linearly independent. -/
theorem pow_expChar_pow_iff_of_isSeparable (p n : ℕ) [ExpChar L p] [_root_.Algebra.IsSeparable K L]
    {v : ι → L} :
    LinearIndependent K (fun i ↦ v i ^ p ^ n) ↔ LinearIndependent K v := by
  have : ExpChar K p := (algebraMap K L).expChar (algebraMap K L).injective p
  exact ⟨_root_.LinearIndependent.of_pow_expChar_pow p n,
    fun h ↦ h.map_pow_expChar_pow_of_isSeparable p n⟩

/-- Elementwise separable refinement of
`PaperLib.LinearIndependent.pow_expChar_pow_iff_of_isSeparable`: if every `v i` is separable over
`K`, then `v i ^ p ^ n` is `K`-linearly independent if and only if `v` is `K`-linearly
independent. -/
theorem pow_expChar_pow_iff_of_isSeparable' (p n : ℕ) [ExpChar L p] {v : ι → L}
    (hsep : ∀ i : ι, IsSeparable K (v i)) :
    LinearIndependent K (fun i ↦ v i ^ p ^ n) ↔ LinearIndependent K v := by
  have : ExpChar K p := (algebraMap K L).expChar (algebraMap K L).injective p
  exact ⟨_root_.LinearIndependent.of_pow_expChar_pow p n,
    fun h ↦ h.map_pow_expChar_pow_of_isSeparable' p n hsep⟩

end Separable

section BijectiveFrobenius

/-- If `frobenius K p` is surjective and `frobenius L p` is injective in an algebra `L` over `K` of
common exponential characteristic `p`, then `K`-linear independence of `v` implies `K`-linear
independence of `v i ^ p ^ n`. -/
theorem map_pow_expChar_pow_of_surjective_frobenius {K L ι : Type*} [CommSemiring K]
    [CommSemiring L] [Algebra K L] (p n : ℕ) [ExpChar K p] [ExpChar L p]
    (hK : Function.Surjective (frobenius K p)) (hL : Function.Injective (frobenius L p))
    {v : ι → L} (h : LinearIndependent K v) :
    LinearIndependent K fun i ↦ v i ^ p ^ n := by
  classical
  have hKn : Function.Surjective (iterateFrobenius K p n) := by
    rw [coe_iterateFrobenius]
    exact hK.iterate n
  have hLn : Function.Injective (iterateFrobenius L p n) := by
    rw [coe_iterateFrobenius]
    exact hL.iterate n
  rw [linearIndependent_iff'ₛ] at h ⊢
  intro s f g hfg i hi
  choose f' hf' using fun j ↦ hKn (f j)
  choose g' hg' using fun j ↦ hKn (g j)
  have hsum : LinearMap.iterateFrobenius K L p n (∑ j ∈ s, f' j • v j) =
      LinearMap.iterateFrobenius K L p n (∑ j ∈ s, g' j • v j) := by
    simpa only [map_sum, LinearMap.map_smulₛₗ, LinearMap.iterateFrobenius_def, hf', hg'] using hfg
  have hfg' := h s f' g' (hLn hsum) i hi
  rw [← hf' i, ← hg' i, hfg']

/-- Over commutative semirings `K` and `L` of exponential characteristic `p`, if `frobenius K p` is
bijective and `frobenius L p` is injective, then `v i ^ p ^ n` is `K`-linearly independent if and
only if `v` is `K`-linearly independent. -/
theorem pow_expChar_pow_iff_of_bijective_frobenius_of_injective {K L ι : Type*} [CommSemiring K]
    [CommSemiring L] [Algebra K L] (p n : ℕ) [ExpChar K p] [ExpChar L p]
    (hK : Function.Bijective (frobenius K p)) (hL : Function.Injective (frobenius L p))
    {v : ι → L} :
    LinearIndependent K (fun i ↦ v i ^ p ^ n) ↔ LinearIndependent K v := by
  classical
  refine ⟨fun h ↦ ?_, map_pow_expChar_pow_of_surjective_frobenius p n hK.2 hL⟩
  have hKn : Function.Injective (iterateFrobenius K p n) := by
    rw [coe_iterateFrobenius]
    exact hK.1.iterate n
  rw [linearIndependent_iff'ₛ] at h ⊢
  intro s f g hfg i hi
  have h' := congrArg (LinearMap.iterateFrobenius K L p n) hfg
  simp only [map_sum, LinearMap.map_smulₛₗ, LinearMap.iterateFrobenius_def] at h'
  exact hKn (h s _ _ h' i hi)

/-- Over a commutative semiring `K` with bijective Frobenius endomorphism and a reduced commutative
`K`-algebra `L` of the same exponential characteristic `p`, `v i ^ p ^ n` is `K`-linearly
independent if and only if `v` is `K`-linearly independent, even when `L` is not separable over
`K`. -/
theorem pow_expChar_pow_iff_of_bijective_frobenius {K L ι : Type*} [CommSemiring K]
    [CommRing L] [IsReduced L] [Algebra K L] (p n : ℕ) [ExpChar K p] [ExpChar L p]
    (hK : Function.Bijective (frobenius K p)) {v : ι → L} :
    LinearIndependent K (fun i ↦ v i ^ p ^ n) ↔ LinearIndependent K v :=
  pow_expChar_pow_iff_of_bijective_frobenius_of_injective p n hK (frobenius_inj L p)

/-- Specialization of `PaperLib.LinearIndependent.pow_expChar_pow_iff_of_bijective_frobenius` to a
`PerfectRing K p` base. -/
theorem pow_expChar_pow_iff_of_perfectRing {K L ι : Type*} [CommSemiring K] [CommRing L]
    [IsReduced L] [Algebra K L] (p n : ℕ) [ExpChar K p] [ExpChar L p] [PerfectRing K p]
    {v : ι → L} :
    LinearIndependent K (fun i ↦ v i ^ p ^ n) ↔ LinearIndependent K v :=
  pow_expChar_pow_iff_of_bijective_frobenius p n (bijective_frobenius K p)

end BijectiveFrobenius

section CharTwoExamples

/-- Positive characteristic-`2` Frobenius example: over the perfect field `ZMod 2` inside the
reduced transcendental ring `(ZMod 2)[X]`, both `![1, X]` and its squares `![1, X ^ 2]` are linearly
independent over `ZMod 2`. -/
theorem linearIndependent_zmodTwo_one_X_and_sq :
    LinearIndependent (ZMod 2) (![1, Polynomial.X] : Fin 2 → Polynomial (ZMod 2)) ∧
    LinearIndependent (ZMod 2)
      (fun i : Fin 2 ↦ (![1, Polynomial.X] i : Polynomial (ZMod 2)) ^ 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hli := linearIndependent_one_X (ZMod 2)
  refine ⟨hli, ?_⟩
  simpa only [pow_one] using
    (pow_expChar_pow_iff_of_perfectRing (K := ZMod 2) (L := Polynomial (ZMod 2)) 2 1).mpr hli

/-- Sharp inseparable characteristic-`2` counterexample: over the imperfect subalgebra
`K = (Polynomial.expand (ZMod 2) 2).range` (`𝔽₂[X²]`) inside `L = (ZMod 2)[X]` (`𝔽₂[X]`), the pair
`![1, X]` is `K`-linearly independent by degree parity, whereas its squares `![1, X ^ 2]` are
`K`-linearly dependent (`X² • 1 + 1 • X² = 0`). This demonstrates that neither
`[Algebra.IsSeparable K L]` in `PaperLib.LinearIndependent.pow_expChar_pow_iff_of_isSeparable` nor
`Function.Bijective (frobenius K p)` in
`PaperLib.LinearIndependent.pow_expChar_pow_iff_of_bijective_frobenius` can be dropped. -/
theorem linearIndependent_expandTwoRange_one_X_and_not_sq :
    LinearIndependent (Polynomial.expand (ZMod 2) 2).range
      (![1, Polynomial.X] : Fin 2 → Polynomial (ZMod 2)) ∧
    ¬ LinearIndependent (Polynomial.expand (ZMod 2) 2).range
      (fun i : Fin 2 ↦ (![1, Polynomial.X] i : Polynomial (ZMod 2)) ^ 2) := by
  constructor
  · rw [_root_.LinearIndependent.pair_iff]
    rintro ⟨_, p, rfl⟩ ⟨_, q, rfl⟩ h
    change Polynomial.expand (ZMod 2) 2 p * 1 + Polynomial.expand (ZMod 2) 2 q * Polynomial.X = 0
      at h
    rw [mul_one] at h
    have hp : p = 0 := by
      ext n
      have hc := congr_arg (fun f ↦ f.coeff (2 * n)) h
      simp only [Polynomial.coeff_add, Polynomial.coeff_zero,
        Polynomial.coeff_expand_mul' zero_lt_two] at hc
      have hodd : (Polynomial.expand (ZMod 2) 2 q * Polynomial.X).coeff (2 * n) = 0 := by
        rcases n with _ | n
        · simp
        · have hidx : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
          rw [hidx, Polynomial.coeff_mul_X, Polynomial.coeff_expand zero_lt_two, ite_eq_right_iff]
          omega
      rw [hodd, add_zero] at hc
      exact hc
    have hq : q = 0 := by
      ext n
      have hc := congr_arg (fun f ↦ f.coeff (2 * n + 1)) h
      simp only [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_mul_X,
        Polynomial.coeff_expand_mul' zero_lt_two] at hc
      have heven : (Polynomial.expand (ZMod 2) 2 p).coeff (2 * n + 1) = 0 := by
        rw [Polynomial.coeff_expand zero_lt_two, ite_eq_right_iff]
        omega
      rw [heven, zero_add] at hc
      exact hc
    exact ⟨Subtype.ext (by simp [hp]), Subtype.ext (by simp [hq])⟩
  · intro hsq
    have hpair :
        (fun i : Fin 2 ↦ (![1, Polynomial.X] i : Polynomial (ZMod 2)) ^ 2) =
          ![1, Polynomial.X ^ 2] := by
      ext i
      fin_cases i <;> simp
    rw [hpair, _root_.LinearIndependent.pair_iff] at hsq
    have hrel :
        (⟨Polynomial.X ^ 2, Polynomial.X, by simp⟩ : (Polynomial.expand (ZMod 2) 2).range) •
            (1 : Polynomial (ZMod 2)) +
          (1 : (Polynomial.expand (ZMod 2) 2).range) • (Polynomial.X ^ 2 : Polynomial (ZMod 2)) =
            0 := by
      change Polynomial.X ^ 2 * 1 + 1 * Polynomial.X ^ 2 = 0
      simpa using CharTwo.add_self_eq_zero (Polynomial.X ^ 2 : Polynomial (ZMod 2))
    exact one_ne_zero (hsq _ _ hrel).2

end CharTwoExamples

end LinearIndependent

namespace LinearIndepOn

/-- Set-indexed counterpart of `TauCeti`'s `LinearIndependent.of_pow_expChar_pow`. -/
theorem of_pow_expChar_pow {K L ι : Type*} [CommRing K] [IsReduced K] [CommRing L] [Algebra K L]
    (p n : ℕ) [ExpChar L p] {v : ι → L} {s : Set ι}
    (h : LinearIndepOn K (fun i ↦ v i ^ p ^ n) s) : LinearIndepOn K v s :=
  _root_.LinearIndependent.of_pow_expChar_pow p n h

/-- Set-indexed counterpart of `PaperLib.LinearIndependent.of_pow_expChar_pow_add`. -/
theorem of_pow_expChar_pow_add {K L ι : Type*} [CommRing K] [IsReduced K] [CommRing L]
    [Algebra K L] (p n m : ℕ) [ExpChar L p] {v : ι → L} {s : Set ι}
    (h : LinearIndepOn K (fun i ↦ v i ^ p ^ (n + m)) s) :
    LinearIndepOn K (fun i ↦ v i ^ p ^ n) s :=
  LinearIndependent.of_pow_expChar_pow_add p n m h

/-- Set-indexed counterpart of `PaperLib.LinearIndependent.pow_expChar_pow_iff_of_isSeparable`. -/
theorem pow_expChar_pow_iff_of_isSeparable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    (p n : ℕ) [ExpChar L p] [_root_.Algebra.IsSeparable K L] {v : ι → L} {s : Set ι} :
    LinearIndepOn K (fun i ↦ v i ^ p ^ n) s ↔ LinearIndepOn K v s :=
  LinearIndependent.pow_expChar_pow_iff_of_isSeparable p n

end LinearIndepOn

end FrobeniusRoots

/-! ### 4. Dedekind character independence, weighted sums, and characteristic-`2` counterexample -/

namespace MonoidHom

section Domain

variable {G M : Type*} [MulOneClass G] [CommRing M] [IsDomain M]

/-- **Dedekind coefficient identification for finite character sums.** Over a domain `M`, two
`M`-weighted sums over a finite set `s` of monoid homomorphisms `G →* M` agree pointwise on `G` if
and only if their weights agree at every `a ∈ s`. -/
theorem sum_smul_apply_eq_iff {s : Finset (G →* M)} {c d : (G →* M) → M} :
    (∀ g, ∑ a ∈ s, c a * a g = ∑ a ∈ s, d a * a g) ↔ ∀ a ∈ s, c a = d a := by
  refine ⟨fun h ↦ ?_, fun h g ↦ Finset.sum_congr rfl fun a ha ↦ by rw [h a ha]⟩
  refine linearIndependent_iff'ₛ.mp (linearIndependent_monoidHom G M) s c d ?_
  ext g
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h g

/-- A finite `M`-linear combination of monoid homomorphisms `G →* M` into a domain vanishes
pointwise on `G` if and only if every coefficient vanishes on `s`. -/
theorem sum_smul_apply_eq_zero_iff {s : Finset (G →* M)} {c : (G →* M) → M} :
    (∀ g, ∑ a ∈ s, c a * a g = 0) ↔ ∀ a ∈ s, c a = 0 := by
  simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] using
    (sum_smul_apply_eq_iff (G := G) (M := M) (s := s) (c := c) (d := 0))

/-- Two-way upgrade of `MonoidHom.finset_eq_of_forall_sum_apply_eq`: two finite sets of monoid
homomorphisms into a domain have the same pointwise sum if and only if they are equal. -/
theorem finset_eq_iff_forall_sum_apply_eq {s t : Finset (G →* M)} :
    (∀ g, ∑ a ∈ s, a g = ∑ a ∈ t, a g) ↔ s = t :=
  ⟨_root_.MonoidHom.finset_eq_of_forall_sum_apply_eq, fun h _ ↦ h ▸ rfl⟩

/-- Two-way upgrade of `MonoidHom.eq_and_eq_or_eq_and_eq_of_add_eq_add`: when `(2 : M) ≠ 0`, two
pointwise sums of pairs of monoid homomorphisms `G →* M` into a domain coincide if and only if the
unordered pairs `{a, b}` and `{c, d}` match. -/
theorem add_eq_add_iff_of_two_ne_zero {a b c d : G →* M} (h2 : (2 : M) ≠ 0) :
    (∀ g, a g + b g = c g + d g) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨_root_.MonoidHom.eq_and_eq_or_eq_and_eq_of_add_eq_add h2, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) g
  · rfl
  · exact add_comm _ _

/-- Diagonal specialization of `PaperLib.MonoidHom.add_eq_add_iff_of_two_ne_zero`: when
`(2 : M) ≠ 0`, `a g + a g = c g + c g` for all `g` if and only if `a = c`. -/
theorem eq_iff_forall_add_self_apply_eq_of_two_ne_zero {a c : G →* M} (h2 : (2 : M) ≠ 0) :
    (∀ g, a g + a g = c g + c g) ↔ a = c := by
  rw [add_eq_add_iff_of_two_ne_zero h2]
  tauto

/-- **Constant-card sum rigidity for monoid homomorphisms.** If the pointwise sum of a finite set
`s` of monoid homomorphisms `G →* M` into a domain equals `(s.card : M)` at every `g : G`, then `s`
can contain no nontrivial character: `s ⊆ {1}`. -/
theorem subset_singleton_one_of_forall_sum_apply_eq_card {s : Finset (G →* M)}
    (h : ∀ g, ∑ a ∈ s, a g = (s.card : M)) : s ⊆ {1} := by
  classical
  intro a ha
  let t : Finset (G →* M) := insert 1 s
  have ht : ∀ b ∈ t, (if b ∈ s then (1 : M) else 0) = if b = 1 then (s.card : M) else 0 := by
    refine sum_smul_apply_eq_iff.mp fun g ↦ ?_
    have h1 : ∑ b ∈ t, (if b ∈ s then (1 : M) else 0) * b g = ∑ b ∈ s, b g := by
      by_cases h1s : (1 : G →* M) ∈ s
      · have ht_eq : t = s := Finset.insert_eq_of_mem h1s
        rw [ht_eq]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        simp [hb]
      · rw [Finset.sum_insert h1s]
        simp only [h1s, ↓reduceIte, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        simp [hb]
    have h2 : ∑ b ∈ t, (if b = 1 then (s.card : M) else 0) * b g = (s.card : M) := by
      simp [t]
    rw [h1, h2, h g]
  have ha' := ht a (Finset.mem_insert_of_mem ha)
  simp only [ha, ↓reduceIte] at ha'
  rw [Finset.mem_singleton]
  by_contra ha1
  simp only [ha1, ↓reduceIte] at ha'
  exact one_ne_zero ha'

/-- Exact equivalence form of `PaperLib.MonoidHom.subset_singleton_one_of_forall_sum_apply_eq_card`:
the pointwise sum of `s : Finset (G →* M)` equals `(s.card : M)` everywhere on `G` if and only if
`s ⊆ {1}` (i.e. `s = ∅` or `s = {1}`). -/
theorem forall_sum_apply_eq_card_iff_subset_singleton_one {s : Finset (G →* M)} :
    (∀ g, ∑ a ∈ s, a g = (s.card : M)) ↔ s ⊆ {1} := by
  refine ⟨subset_singleton_one_of_forall_sum_apply_eq_card, fun hs g ↦ ?_⟩
  rcases Finset.subset_singleton_iff.mp hs with rfl | rfl <;> simp

/-- If `(s.card : M) ≠ 0` and `∑ a ∈ s, a g = (s.card : M)` for all `g : G`, then `s` cannot be
empty and therefore equals `{1}`. -/
theorem eq_singleton_one_of_forall_sum_apply_eq_card {s : Finset (G →* M)}
    (hc : (s.card : M) ≠ 0) (h : ∀ g, ∑ a ∈ s, a g = (s.card : M)) : s = {1} := by
  rcases Finset.subset_singleton_iff.mp (subset_singleton_one_of_forall_sum_apply_eq_card h) with
    rfl | rfl
  · simp at hc
  · rfl

/-- Nonempty variant of `PaperLib.MonoidHom.eq_singleton_one_of_forall_sum_apply_eq_card`: if
`s.Nonempty` and `∑ a ∈ s, a g = (s.card : M)` for all `g : G`, then `s = {1}` even in positive
characteristic without assuming `(s.card : M) ≠ 0`. -/
theorem eq_singleton_one_of_nonempty_of_forall_sum_apply_eq_card {s : Finset (G →* M)}
    (hs : s.Nonempty) (h : ∀ g, ∑ a ∈ s, a g = (s.card : M)) : s = {1} := by
  rcases Finset.subset_singleton_iff.mp (subset_singleton_one_of_forall_sum_apply_eq_card h) with
    rfl | rfl
  · exact absurd hs Finset.not_nonempty_empty
  · rfl

end Domain

/-- Concrete characteristic-`2` counterexample showing sharpness of `(2 : M) ≠ 0` in
`MonoidHom.eq_and_eq_or_eq_and_eq_of_add_eq_add` and
`PaperLib.MonoidHom.add_eq_add_iff_of_two_ne_zero`: under multiplication on `ZMod 2`, the trivial
homomorphism `1 : ZMod 2 →* ZMod 2` (`0 ↦ 1, 1 ↦ 1`) and the identity homomorphism
`MonoidHom.id (ZMod 2)` (`0 ↦ 0, 1 ↦ 1`) are distinct into the domain `ZMod 2`, yet satisfy
`a g + a g = 0 = c g + c g` for every `g : ZMod 2`. -/
theorem one_ne_id_zmodTwo_and_add_self_eq :
    (1 : ZMod 2 →* ZMod 2) ≠ _root_.MonoidHom.id (ZMod 2) ∧
    ∀ g : ZMod 2,
      (1 : ZMod 2 →* ZMod 2) g + (1 : ZMod 2 →* ZMod 2) g =
        _root_.MonoidHom.id (ZMod 2) g + _root_.MonoidHom.id (ZMod 2) g := by
  refine ⟨fun h ↦ ?_, fun g ↦ by simp [CharTwo.add_self_eq_zero]⟩
  have h0 := DFunLike.congr_fun h 0
  simp at h0

end MonoidHom

end PaperLib
