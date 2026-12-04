module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Discriminant
public import TauCeti.RingTheory.Trace.LeftMulMatrix
public import TauCeti.RingTheory.Trace.Projective
public import TauCeti.RingTheory.TraceFunctional.Radical

import TauCeti.RingTheory.Trace.Quotient
import TauCeti.RingTheory.Trace.QuotientPow

/-!
# Orthogonal Idempotents, Modular Quasi-Idempotents, and Prime-Power Quotients

Building on the projective algebra trace (`TauCeti.RingTheory.Trace.Projective`), the adapted
idempotent basis (`TauCeti.RingTheory.Trace.LeftMulMatrix`), the ideal-quotient trace
(`TauCeti.RingTheory.Trace.Quotient`), the prime-power quotient trace
(`TauCeti.RingTheory.Trace.QuotientPow`), and the trace radical
(`TauCeti.RingTheory.TraceFunctional.Radical`), this module establishes three local-global trace
mechanisms:

1. **Idempotent splittings (`\label{prop:trace_idempotent_decomposition}`)**: for an idempotent
   `e` of a finite projective `R`-algebra `B`, both quotients `B ⧸ Ideal.span {1 - e}` and
   `B ⧸ Ideal.span {e}` are finite projective over `R`, `Algebra.projectiveTrace` splits additively
   across `B ≃ₐ[R] B ⧸ (1 - e) × B ⧸ (e)` and restricts on `e B` and `(1 - e) B` to the respective
   quotient traces, and for finite bases `b₁`, `b₂` of the two quotients, `Algebra.idempotentBasis`
   has block-diagonal `Algebra.traceMatrix` and multiplicative `Algebra.discr`.
2. **Modular quasi-idempotents (`\label{prop:trace_modular_quasi_idempotent}`)**: for a finite free
   `R`-algebra `S` and ideal `I ⊆ R`, `Algebra.traceForm`, `Algebra.traceMatrix`, and
   `Algebra.discr` commute with reduction modulo `I`, congruent elements have congruent traces, and
   any modular quasi-idempotent `w ∈ S` projecting modulo `I S` onto an `(R ⧸ I)`-free summand with
   basis `(b j)` satisfies `Tr_{S/R}(w * x) ≡ ∑ j, a j j (mod I)` and `Tr_{S/R}(w) ≡ |ι| (mod I)`.
3. **Prime-power quotient dichotomy (`\label{thm:trace_quotient_pow_dichotomy}`)**: for a nonzero
   maximal ideal `P` of a Dedekind domain `B` module-finite over `A` and a maximal ideal `p ⊆ A`
   with compatible `(A ⧸ p)`-algebra structures on `B ⧸ P` and `B ⧸ P ^ n`, the trace form scales
   by `n`, `Tr(1) = (n * finrank (A ⧸ p) (B ⧸ P)) • 1`, the trace is nonzero (equivalently
   surjective) iff `(B ⧸ P) / (A ⧸ p)` is separable and `(n : A ⧸ p) ≠ 0`, the trace radical equals
   `P ⧸ P ^ n` in the tame separable case and `⊤` otherwise, and for `n ≠ 0` the trace form is
   nondegenerate iff `(B ⧸ P) / (A ⧸ p)` is separable and `n = 1`, illustrated by `[Nontrivial]`
   tame (`ZMod 3`) and wild (`ZMod 2`) degree-`2` ramified polynomial Dedekind domain witnesses.

## Main declarations

- `IsIdempotentElem.finite_quotient_span`, `IsIdempotentElem.finite_quotient_span_one_sub`,
  `IsIdempotentElem.projective_quotient_span`, `IsIdempotentElem.projective_quotient_span_one_sub`:
  finiteness and projectivity over `R` of `B ⧸ Ideal.span {e}` and `B ⧸ Ideal.span {1 - e}`.
- `Algebra.projectiveTrace_eq_add_of_isIdempotentElem`,
  `Algebra.projectiveTrace_mul_of_isIdempotentElem`,
  `Algebra.projectiveTrace_one_sub_mul_of_isIdempotentElem`,
  `Algebra.projectiveTrace_of_isIdempotentElem`,
  `Algebra.projectiveTrace_one_sub_of_isIdempotentElem`:
  additive splitting and factor projection formulas for `Algebra.projectiveTrace`.
- `Algebra.trace_eq_add_of_isIdempotentElem`, `Algebra.trace_mul_of_isIdempotentElem`,
  `Algebra.trace_one_sub_mul_of_isIdempotentElem`,
  `Algebra.traceMatrix_idempotentBasis`, `Algebra.discr_idempotentBasis`:
  basis-trace splitting, block-diagonal trace Gram matrix, and multiplicative discriminant on
  `Algebra.idempotentBasis`.
- `Algebra.traceForm_quotient_map_mk`, `Algebra.trace_sub_mem_of_sub_mem_map`,
  `Algebra.traceMatrix_quotient_map_mk`, `Algebra.discr_quotient_map_mk`,
  `Algebra.trace_mul_sub_sum_mem_of_forall_mul_sub_sum_mem`,
  `Algebra.trace_sub_natCast_card_mem_of_forall_mul_sub_sum_mem`,
  `Algebra.trace_algebraMap_mul_sub_card_mul_mem_of_forall_mul_sub_sum_mem`:
  reduction of trace pairings, Gram matrices, and discriminants modulo `I`, and trace congruences
  for rank-`d` modular quasi-idempotents.
- `Algebra.traceForm_quotient_pow_mk`, `Algebra.trace_quotient_pow_one`,
  `Algebra.trace_quotient_pow_ne_zero_iff`, `Algebra.trace_quotient_pow_eq_zero_iff`,
  `Algebra.trace_quotient_pow_surjective_iff`,
  `Algebra.mem_traceRadical_quotient_pow_mk_iff`, `Algebra.traceRadical_quotient_pow_eq_map`,
  `Algebra.traceRadical_quotient_pow_eq_top`, `Algebra.traceForm_quotient_pow_nondegenerate_iff`:
  prime-power quotient trace form, nonvanishing dichotomy, and trace radical characterization.
- `Polynomial.expandTwoSubring`, `Polynomial.expandTwoGen`, `Polynomial.expandTwoMaxIdeal`,
  `Algebra.tame_witness_quotient_pow_zmod_three`, `Algebra.wild_witness_quotient_pow_zmod_two`:
  ramified polynomial Dedekind domain witnesses separating tame and wild prime-power quotients.
-/

public section

open scoped Polynomial

/-! ### 1. Orthogonal idempotent splittings of traces, Gram matrices, and discriminants -/

namespace IsIdempotentElem

section QuotientProjective

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {e : B}

/-- For an idempotent element `e` of a module-finite commutative `R`-algebra `B`, the quotient
`B ⧸ Ideal.span {e}` is module-finite over `R`. -/
theorem finite_quotient_span [Module.Finite R B] (he : IsIdempotentElem e) :
    Module.Finite R (B ⧸ Ideal.span {e}) := by
  let Φ := AlgEquiv.prodQuotientOfIsIdempotentElem R he he.one_sub
    (add_sub_cancel e 1) he.mul_one_sub_self
  exact Module.Finite.of_surjective
    (LinearMap.fst R (B ⧸ Ideal.span {e}) (B ⧸ Ideal.span {1 - e}) ∘ₗ Φ.toLinearMap)
    (Prod.fst_surjective.comp Φ.surjective)

/-- For an idempotent element `e` of a module-finite commutative `R`-algebra `B`, the quotient
`B ⧸ Ideal.span {1 - e}` is module-finite over `R`. -/
theorem finite_quotient_span_one_sub [Module.Finite R B] (he : IsIdempotentElem e) :
    Module.Finite R (B ⧸ Ideal.span {1 - e}) :=
  he.one_sub.finite_quotient_span

/-- For an idempotent element `e` of an `R`-projective commutative `R`-algebra `B`, the quotient
`B ⧸ Ideal.span {e}` is projective over `R` as a direct summand of `B`. -/
theorem projective_quotient_span [Module.Projective R B] (he : IsIdempotentElem e) :
    Module.Projective R (B ⧸ Ideal.span {e}) := by
  let Φ := AlgEquiv.prodQuotientOfIsIdempotentElem R he he.one_sub
    (add_sub_cancel e 1) he.mul_one_sub_self
  refine Module.Projective.of_split
    (Φ.symm.toLinearMap ∘ₗ LinearMap.inl R (B ⧸ Ideal.span {e}) (B ⧸ Ideal.span {1 - e}))
    (LinearMap.fst R (B ⧸ Ideal.span {e}) (B ⧸ Ideal.span {1 - e}) ∘ₗ Φ.toLinearMap) ?_
  apply LinearMap.ext
  intro q
  simp only [LinearMap.comp_apply, LinearMap.inl_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.apply_symm_apply, LinearMap.fst_apply, LinearMap.id_apply]

/-- For an idempotent element `e` of an `R`-projective commutative `R`-algebra `B`, the quotient
`B ⧸ Ideal.span {1 - e}` is projective over `R` as a direct summand of `B`. -/
theorem projective_quotient_span_one_sub [Module.Projective R B] (he : IsIdempotentElem e) :
    Module.Projective R (B ⧸ Ideal.span {1 - e}) :=
  he.one_sub.projective_quotient_span

end QuotientProjective

end IsIdempotentElem

namespace Algebra

section IdempotentDecomposition

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {e : B}

/-- Along the Chinese remainder decomposition `B ≃ₐ[R] B ⧸ (1 - e) × B ⧸ (e)` attached to an
idempotent `e ∈ B`, the projective algebra trace splits as the sum of the projective traces on the
two complementary quotients. -/
theorem projectiveTrace_eq_add_of_isIdempotentElem [Module.Finite R B] [Module.Projective R B]
    (he : IsIdempotentElem e) (x : B) :
    have := he.projective_quotient_span_one_sub (R := R)
    have := he.projective_quotient_span (R := R)
    projectiveTrace R B x =
      projectiveTrace R (B ⧸ Ideal.span {1 - e}) (Ideal.Quotient.mk _ x) +
        projectiveTrace R (B ⧸ Ideal.span {e}) (Ideal.Quotient.mk _ x) := by
  have := he.projective_quotient_span_one_sub (R := R)
  have := he.projective_quotient_span (R := R)
  let Φ := AlgEquiv.prodQuotientOfIsIdempotentElem R he.one_sub he
    (sub_add_cancel 1 e) he.one_sub_mul_self
  rw [← projectiveTrace_eq_of_algEquiv Φ, AlgEquiv.prodQuotientOfIsIdempotentElem_apply,
    projectiveTrace_prod_apply]

/-- Multiplying `x ∈ B` by an idempotent `e ∈ B` isolates the projective trace on the factor
`B ⧸ Ideal.span {1 - e}`. -/
theorem projectiveTrace_mul_of_isIdempotentElem [Module.Finite R B] [Module.Projective R B]
    (he : IsIdempotentElem e) (x : B) :
    have := he.projective_quotient_span_one_sub (R := R)
    projectiveTrace R B (e * x) =
      projectiveTrace R (B ⧸ Ideal.span {1 - e}) (Ideal.Quotient.mk _ x) := by
  have := he.projective_quotient_span_one_sub (R := R)
  have := he.projective_quotient_span (R := R)
  rw [projectiveTrace_eq_add_of_isIdempotentElem he (e * x)]
  have h1 : Ideal.Quotient.mk (Ideal.span {1 - e}) (e * x) = Ideal.Quotient.mk _ x :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨-x, by ring⟩)
  have h2 : Ideal.Quotient.mk (Ideal.span {e}) (e * x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨x, rfl⟩)
  rw [h1, h2, map_zero, add_zero]

/-- Multiplying `x ∈ B` by the complementary idempotent `1 - e` isolates the projective trace on
`B ⧸ Ideal.span {e}`. -/
theorem projectiveTrace_one_sub_mul_of_isIdempotentElem [Module.Finite R B] [Module.Projective R B]
    (he : IsIdempotentElem e) (x : B) :
    have := he.projective_quotient_span (R := R)
    projectiveTrace R B ((1 - e) * x) =
      projectiveTrace R (B ⧸ Ideal.span {e}) (Ideal.Quotient.mk _ x) := by
  have := he.projective_quotient_span_one_sub (R := R)
  have := he.projective_quotient_span (R := R)
  rw [projectiveTrace_eq_add_of_isIdempotentElem he ((1 - e) * x)]
  have h1 : Ideal.Quotient.mk (Ideal.span {1 - e}) ((1 - e) * x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨x, rfl⟩)
  have h2 : Ideal.Quotient.mk (Ideal.span {e}) ((1 - e) * x) = Ideal.Quotient.mk _ x :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨-x, by ring⟩)
  rw [h1, h2, map_zero, zero_add]

/-- The projective algebra trace of an idempotent `e ∈ B` equals the projective trace of `1` on
`B ⧸ Ideal.span {1 - e}`. -/
theorem projectiveTrace_of_isIdempotentElem [Module.Finite R B] [Module.Projective R B]
    (he : IsIdempotentElem e) :
    have := he.projective_quotient_span_one_sub (R := R)
    projectiveTrace R B e = projectiveTrace R (B ⧸ Ideal.span {1 - e}) 1 := by
  simpa using projectiveTrace_mul_of_isIdempotentElem (R := R) he 1

/-- The projective algebra trace of the complementary idempotent `1 - e ∈ B` equals the projective
trace of `1` on `B ⧸ Ideal.span {e}`. -/
theorem projectiveTrace_one_sub_of_isIdempotentElem [Module.Finite R B] [Module.Projective R B]
    (he : IsIdempotentElem e) :
    have := he.projective_quotient_span (R := R)
    projectiveTrace R B (1 - e) = projectiveTrace R (B ⧸ Ideal.span {e}) 1 := by
  simpa using projectiveTrace_one_sub_mul_of_isIdempotentElem (R := R) he 1

/-- When both idempotent quotients `B ⧸ Ideal.span {1 - e}` and `B ⧸ Ideal.span {e}` are finite
free over `R`, `B` is finite free over `R` and `Algebra.trace R B` splits as the sum of the traces
on the two quotients. -/
theorem trace_eq_add_of_isIdempotentElem
    [Module.Free R (B ⧸ Ideal.span {1 - e})] [Module.Finite R (B ⧸ Ideal.span {1 - e})]
    [Module.Free R (B ⧸ Ideal.span {e})] [Module.Finite R (B ⧸ Ideal.span {e})]
    (he : IsIdempotentElem e) (x : B) :
    trace R B x =
      trace R (B ⧸ Ideal.span {1 - e}) (Ideal.Quotient.mk _ x) +
        trace R (B ⧸ Ideal.span {e}) (Ideal.Quotient.mk _ x) := by
  let Φ := AlgEquiv.prodQuotientOfIsIdempotentElem R he.one_sub he
    (sub_add_cancel 1 e) he.one_sub_mul_self
  have : Module.Free R B := Module.Free.of_equiv Φ.symm.toLinearEquiv
  have : Module.Finite R B := Module.Finite.equiv Φ.symm.toLinearEquiv
  rw [← projectiveTrace_eq_trace, ← projectiveTrace_eq_trace, ← projectiveTrace_eq_trace]
  exact projectiveTrace_eq_add_of_isIdempotentElem he x

/-- When both idempotent quotients `B ⧸ Ideal.span {1 - e}` and `B ⧸ Ideal.span {e}` are finite
free over `R`, `Algebra.trace R B (e * x)` equals the trace of `x` on `B ⧸ Ideal.span {1 - e}`. -/
theorem trace_mul_of_isIdempotentElem
    [Module.Free R (B ⧸ Ideal.span {1 - e})] [Module.Finite R (B ⧸ Ideal.span {1 - e})]
    [Module.Free R (B ⧸ Ideal.span {e})] [Module.Finite R (B ⧸ Ideal.span {e})]
    (he : IsIdempotentElem e) (x : B) :
    trace R B (e * x) = trace R (B ⧸ Ideal.span {1 - e}) (Ideal.Quotient.mk _ x) := by
  let Φ := AlgEquiv.prodQuotientOfIsIdempotentElem R he.one_sub he
    (sub_add_cancel 1 e) he.one_sub_mul_self
  have : Module.Free R B := Module.Free.of_equiv Φ.symm.toLinearEquiv
  have : Module.Finite R B := Module.Finite.equiv Φ.symm.toLinearEquiv
  rw [← projectiveTrace_eq_trace, ← projectiveTrace_eq_trace]
  exact projectiveTrace_mul_of_isIdempotentElem he x

/-- When both idempotent quotients `B ⧸ Ideal.span {1 - e}` and `B ⧸ Ideal.span {e}` are finite
free over `R`, `Algebra.trace R B ((1 - e) * x)` equals the trace of `x` on `B ⧸ Ideal.span {e}`. -/
theorem trace_one_sub_mul_of_isIdempotentElem
    [Module.Free R (B ⧸ Ideal.span {1 - e})] [Module.Finite R (B ⧸ Ideal.span {1 - e})]
    [Module.Free R (B ⧸ Ideal.span {e})] [Module.Finite R (B ⧸ Ideal.span {e})]
    (he : IsIdempotentElem e) (x : B) :
    trace R B ((1 - e) * x) = trace R (B ⧸ Ideal.span {e}) (Ideal.Quotient.mk _ x) := by
  let Φ := AlgEquiv.prodQuotientOfIsIdempotentElem R he.one_sub he
    (sub_add_cancel 1 e) he.one_sub_mul_self
  have : Module.Free R B := Module.Free.of_equiv Φ.symm.toLinearEquiv
  have : Module.Finite R B := Module.Finite.equiv Φ.symm.toLinearEquiv
  rw [← projectiveTrace_eq_trace, ← projectiveTrace_eq_trace]
  exact projectiveTrace_one_sub_mul_of_isIdempotentElem he x

/-- In the adapted basis `Algebra.idempotentBasis he b₁ b₂` formed from finite `R`-bases `b₁` of
`B ⧸ Ideal.span {1 - e}` and `b₂` of `B ⧸ Ideal.span {e}`, the trace Gram matrix is block-diagonal
with diagonal blocks `traceMatrix R b₁` and `traceMatrix R b₂`. -/
theorem traceMatrix_idempotentBasis (he : IsIdempotentElem e) {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂]
    (b₁ : Module.Basis ι₁ R (B ⧸ Ideal.span {1 - e}))
    (b₂ : Module.Basis ι₂ R (B ⧸ Ideal.span {e})) :
    traceMatrix R (idempotentBasis he b₁ b₂) =
      Matrix.fromBlocks (traceMatrix R b₁) 0 0 (traceMatrix R b₂) := by
  have : Module.Free R (B ⧸ Ideal.span {1 - e}) := Module.Free.of_basis b₁
  have : Module.Finite R (B ⧸ Ideal.span {1 - e}) := Module.Finite.of_basis b₁
  have : Module.Free R (B ⧸ Ideal.span {e}) := Module.Free.of_basis b₂
  have : Module.Finite R (B ⧸ Ideal.span {e}) := Module.Finite.of_basis b₂
  let Φ := AlgEquiv.prodQuotientOfIsIdempotentElem R he.one_sub he
    (sub_add_cancel 1 e) he.one_sub_mul_self
  have hb (k : ι₁ ⊕ ι₂) : Φ (idempotentBasis he b₁ b₂ k) = b₁.prod b₂ k := by
    simp [Φ, idempotentBasis_def]
  ext i j
  have hmul : Φ (idempotentBasis he b₁ b₂ i * idempotentBasis he b₁ b₂ j) =
      b₁.prod b₂ i * b₁.prod b₂ j := by
    rw [map_mul, hb, hb]
  rw [traceMatrix_apply, traceForm_apply, trace_eq_add_of_isIdempotentElem he]
  have hfst : Ideal.Quotient.mk (Ideal.span {1 - e})
      (idempotentBasis he b₁ b₂ i * idempotentBasis he b₁ b₂ j) =
        (b₁.prod b₂ i * b₁.prod b₂ j).1 := by
    simpa [Φ, AlgEquiv.prodQuotientOfIsIdempotentElem_apply] using congrArg Prod.fst hmul
  have hsnd : Ideal.Quotient.mk (Ideal.span {e})
      (idempotentBasis he b₁ b₂ i * idempotentBasis he b₁ b₂ j) =
        (b₁.prod b₂ i * b₁.prod b₂ j).2 := by
    simpa [Φ, AlgEquiv.prodQuotientOfIsIdempotentElem_apply] using congrArg Prod.snd hmul
  rw [hfst, hsnd]
  rcases i with i | i <;> rcases j with j | j <;> simp

/-- The discriminant of the adapted basis `Algebra.idempotentBasis he b₁ b₂` factors as the product
of the discriminants of `b₁` and `b₂`. -/
theorem discr_idempotentBasis (he : IsIdempotentElem e) {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (b₁ : Module.Basis ι₁ R (B ⧸ Ideal.span {1 - e}))
    (b₂ : Module.Basis ι₂ R (B ⧸ Ideal.span {e})) :
    discr R (idempotentBasis he b₁ b₂) = discr R b₁ * discr R b₂ := by
  rw [discr_def, traceMatrix_idempotentBasis, Matrix.det_fromBlocks_zero₂₁, ← discr_def,
    ← discr_def]

end IdempotentDecomposition

/-! ### 2. Modular trace congruences and rank-`d` modular quasi-idempotents -/

section ModularQuasiIdempotent

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Module.Free R S] [Module.Finite R S]

/-- For a finite free `R`-algebra `S` and an ideal `I ⊆ R`, the trace pairing of `S ⧸ I S` over
`R ⧸ I` on residue classes equals the residue modulo `I` of `Algebra.traceForm R S`. -/
@[grind =]
theorem traceForm_quotient_map_mk (I : Ideal R) (x y : S) :
    traceForm (R ⧸ I) (S ⧸ I.map (algebraMap R S))
      (Ideal.Quotient.mk _ x) (Ideal.Quotient.mk _ y) =
      Ideal.Quotient.mk I (traceForm R S x y) := by
  rw [traceForm_apply, ← map_mul, TauCeti.Algebra.trace_quotient_map_mk, traceForm_apply]

/-- Elements of a finite free `R`-algebra `S` congruent modulo the extended ideal `I S` have traces
congruent modulo `I`. -/
theorem trace_sub_mem_of_sub_mem_map {I : Ideal R} {x y : S}
    (hxy : x - y ∈ I.map (algebraMap R S)) :
    trace R S x - trace R S y ∈ I := by
  rw [← map_sub]
  exact TauCeti.Algebra.trace_mem_of_mem_map hxy

/-- Reduction modulo an ideal `I ⊆ R` commutes entrywise with `Algebra.traceMatrix` on any finite
indexed family `b : ι → S`. -/
@[simp, grind =]
theorem traceMatrix_quotient_map_mk (I : Ideal R) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → S) :
    traceMatrix (R ⧸ I) (Ideal.Quotient.mk (I.map (algebraMap R S)) ∘ b) =
      (Ideal.Quotient.mk I).mapMatrix (traceMatrix R b) := by
  ext i j
  rw [traceMatrix_apply, Function.comp_apply, Function.comp_apply, traceForm_quotient_map_mk,
    RingHom.mapMatrix_apply, Matrix.map_apply, traceMatrix_apply]

/-- Reduction modulo an ideal `I ⊆ R` commutes with `Algebra.discr` on any finite indexed family
`b : ι → S`. -/
@[simp, grind =]
theorem discr_quotient_map_mk (I : Ideal R) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → S) :
    discr (R ⧸ I) (Ideal.Quotient.mk (I.map (algebraMap R S)) ∘ b) =
      Ideal.Quotient.mk I (discr R b) := by
  rw [discr_def, traceMatrix_quotient_map_mk, ← RingHom.map_det, ← discr_def]

/-- Let `S` be a finite free `R`-algebra, `I ⊆ R` an ideal, `w ∈ S`, and `b : ι → S` a finite
family whose classes modulo `I S` are `(R ⧸ I)`-linearly independent, span the image of left
multiplication by `w` modulo `I S`, and are fixed by `w` modulo `I S`. If `x ∈ S` acts on `b`
modulo `I S` by the matrix `a : ι → ι → R`, then `Tr_{S/R}(w * x) ≡ ∑ j, a j j (mod I)`. -/
theorem trace_mul_sub_sum_mem_of_forall_mul_sub_sum_mem {ι : Type*} [Fintype ι]
    {I : Ideal R} {w x : S} {b : ι → S} {a : ι → ι → R}
    (hspan : ∀ s : S, ∃ c : ι → R,
      w * s - ∑ j, algebraMap R S (c j) * b j ∈ I.map (algebraMap R S))
    (hindep : ∀ c : ι → R, ∑ j, algebraMap R S (c j) * b j ∈ I.map (algebraMap R S) →
      ∀ j, c j ∈ I)
    (hwb : ∀ j, w * b j - b j ∈ I.map (algebraMap R S))
    (hxb : ∀ j, x * b j - ∑ l, algebraMap R S (a j l) * b l ∈ I.map (algebraMap R S)) :
    trace R S (w * x) - ∑ j, a j j ∈ I := by
  refine TauCeti.Algebra.trace_sub_sum_mem_of_forall_mul_sub_sum_mem
    (fun s ↦ ?_) hindep (fun j ↦ ?_)
  · obtain ⟨c, hc⟩ := hspan (x * s)
    exact ⟨c, by simpa only [mul_assoc] using hc⟩
  · have h1 : w * (x * b j - ∑ l, algebraMap R S (a j l) * b l) ∈ I.map (algebraMap R S) :=
      Ideal.mul_mem_left _ w (hxb j)
    have h2 : ∑ l, algebraMap R S (a j l) * (w * b l - b l) ∈ I.map (algebraMap R S) :=
      Submodule.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ _ (hwb l)
    have h3 := Ideal.add_mem _ h1 h2
    have heq : w * (x * b j - ∑ l, algebraMap R S (a j l) * b l) +
        ∑ l, algebraMap R S (a j l) * (w * b l - b l) =
        w * x * b j - ∑ l, algebraMap R S (a j l) * b l := by
      have hs : w * ∑ l, algebraMap R S (a j l) * b l =
          ∑ l, algebraMap R S (a j l) * (w * b l) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hs2 : ∑ l, algebraMap R S (a j l) * (w * b l - b l) =
          ∑ l, algebraMap R S (a j l) * (w * b l) - ∑ l, algebraMap R S (a j l) * b l := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      rw [mul_sub, hs, hs2]
      ring
    rwa [heq] at h3

/-- Under the hypotheses of `Algebra.trace_mul_sub_sum_mem_of_forall_mul_sub_sum_mem`, a modular
quasi-idempotent `w ∈ S` projecting modulo `I S` onto the free `(R ⧸ I)`-submodule with basis `b`
has trace congruent to `Fintype.card ι` modulo `I`. -/
theorem trace_sub_natCast_card_mem_of_forall_mul_sub_sum_mem {ι : Type*} [Fintype ι]
    {I : Ideal R} {w : S} {b : ι → S}
    (hspan : ∀ s : S, ∃ c : ι → R,
      w * s - ∑ j, algebraMap R S (c j) * b j ∈ I.map (algebraMap R S))
    (hindep : ∀ c : ι → R, ∑ j, algebraMap R S (c j) * b j ∈ I.map (algebraMap R S) →
      ∀ j, c j ∈ I)
    (hwb : ∀ j, w * b j - b j ∈ I.map (algebraMap R S)) :
    trace R S w - (Fintype.card ι : R) ∈ I := by
  classical
  have h := trace_mul_sub_sum_mem_of_forall_mul_sub_sum_mem (x := 1)
    (a := fun j l ↦ if j = l then 1 else 0) hspan hindep hwb (fun j ↦ by simp)
  simpa using h

/-- For every scalar `r ∈ R` and rank-`|ι|` modular quasi-idempotent `w ∈ S` modulo `I S`,
`Tr_{S/R}(algebraMap R S r * w) ≡ |ι| * r (mod I)`. -/
theorem trace_algebraMap_mul_sub_card_mul_mem_of_forall_mul_sub_sum_mem {ι : Type*} [Fintype ι]
    {I : Ideal R} {w : S} {b : ι → S} (r : R)
    (hspan : ∀ s : S, ∃ c : ι → R,
      w * s - ∑ j, algebraMap R S (c j) * b j ∈ I.map (algebraMap R S))
    (hindep : ∀ c : ι → R, ∑ j, algebraMap R S (c j) * b j ∈ I.map (algebraMap R S) →
      ∀ j, c j ∈ I)
    (hwb : ∀ j, w * b j - b j ∈ I.map (algebraMap R S)) :
    trace R S (algebraMap R S r * w) - (Fintype.card ι : R) * r ∈ I := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  convert Ideal.mul_mem_left I r
    (trace_sub_natCast_card_mem_of_forall_mul_sub_sum_mem hspan hindep hwb) using 1
  ring

end ModularQuasiIdempotent

/-! ### 3. Prime-power quotient traces, nonvanishing dichotomy, and trace radical -/

section QuotientPow

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsDedekindDomain B]
  [Module.Finite A B]
variable {p : Ideal A} [p.IsMaximal] {P : Ideal B} [P.IsMaximal]

attribute [local instance] Ideal.Quotient.field

/-- For a nonzero maximal ideal `P` of a Dedekind domain `B` module-finite over `A` and compatible
`(A ⧸ p)`-algebra structures on `B ⧸ P ^ n` and `B ⧸ P`, the trace pairing of `B ⧸ P ^ n` over
`A ⧸ p` equals `n` times the residue-field trace pairing on `B ⧸ P`. -/
theorem traceForm_quotient_pow_mk (hP : P ≠ ⊥) (n : ℕ)
    [Algebra (A ⧸ p) (B ⧸ P ^ n)] [IsScalarTower A (A ⧸ p) (B ⧸ P ^ n)]
    [Algebra (A ⧸ p) (B ⧸ P)] [IsScalarTower A (A ⧸ p) (B ⧸ P)] (x y : B) :
    traceForm (A ⧸ p) (B ⧸ P ^ n) (Ideal.Quotient.mk _ x) (Ideal.Quotient.mk _ y) =
      n • traceForm (A ⧸ p) (B ⧸ P) (Ideal.Quotient.mk _ x) (Ideal.Quotient.mk _ y) := by
  rw [traceForm_apply, ← map_mul, trace_quotient_pow_mk hP n, traceForm_apply, map_mul]

/-- The trace of `1` in `B ⧸ P ^ n` over `A ⧸ p` equals `(n * finrank (A ⧸ p) (B ⧸ P)) • 1`. -/
theorem trace_quotient_pow_one (hP : P ≠ ⊥) (n : ℕ)
    [Algebra (A ⧸ p) (B ⧸ P ^ n)] [IsScalarTower A (A ⧸ p) (B ⧸ P ^ n)]
    [Algebra (A ⧸ p) (B ⧸ P)] [IsScalarTower A (A ⧸ p) (B ⧸ P)] :
    trace (A ⧸ p) (B ⧸ P ^ n) 1 = (n * Module.finrank (A ⧸ p) (B ⧸ P)) • (1 : A ⧸ p) := by
  have h1 : (1 : B ⧸ P ^ n) = Ideal.Quotient.mk (P ^ n) 1 := rfl
  have h2 : Ideal.Quotient.mk P (1 : B) = algebraMap (A ⧸ p) (B ⧸ P) 1 := by simp
  rw [h1, trace_quotient_pow_mk hP n, h2, trace_algebraMap, mul_smul]

/-- The `(A ⧸ p)`-linear trace on `B ⧸ P ^ n` vanishes identically if and only if the residue field
extension `(B ⧸ P) / (A ⧸ p)` is inseparable or `(n : A ⧸ p) = 0`. -/
theorem trace_quotient_pow_eq_zero_iff (hP : P ≠ ⊥) (n : ℕ)
    [Algebra (A ⧸ p) (B ⧸ P ^ n)] [IsScalarTower A (A ⧸ p) (B ⧸ P ^ n)]
    [Algebra (A ⧸ p) (B ⧸ P)] [IsScalarTower A (A ⧸ p) (B ⧸ P)] :
    trace (A ⧸ p) (B ⧸ P ^ n) = 0 ↔
      ¬ Algebra.IsSeparable (A ⧸ p) (B ⧸ P) ∨ (n : A ⧸ p) = 0 := by
  have : Module.Finite (A ⧸ p) (B ⧸ P) := Module.Finite.of_restrictScalars_finite A _ _
  constructor
  · intro h
    by_contra! hc
    obtain ⟨hsep, hn⟩ := hc
    obtain ⟨w, hw⟩ : ∃ w, trace (A ⧸ p) (B ⧸ P) w ≠ 0 := by
      simpa [LinearMap.ext_iff] using Algebra.trace_ne_zero (A ⧸ p) (B ⧸ P)
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hz : trace (A ⧸ p) (B ⧸ P ^ n) (Ideal.Quotient.mk _ z) = 0 := by simp [h]
    rw [trace_quotient_pow_mk hP n z, nsmul_eq_mul] at hz
    exact mul_ne_zero hn hw hz
  · intro h
    ext q
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [trace_quotient_pow_mk hP n z, LinearMap.zero_apply]
    rcases h with hsep | hn
    · rw [Algebra.trace_eq_zero_of_not_isSeparable hsep, LinearMap.zero_apply, smul_zero]
    · rw [nsmul_eq_mul, hn, zero_mul]

/-- The `(A ⧸ p)`-linear trace on `B ⧸ P ^ n` is nonzero if and only if the residue field extension
`(B ⧸ P) / (A ⧸ p)` is separable and `(n : A ⧸ p) ≠ 0`. -/
theorem trace_quotient_pow_ne_zero_iff (hP : P ≠ ⊥) (n : ℕ)
    [Algebra (A ⧸ p) (B ⧸ P ^ n)] [IsScalarTower A (A ⧸ p) (B ⧸ P ^ n)]
    [Algebra (A ⧸ p) (B ⧸ P)] [IsScalarTower A (A ⧸ p) (B ⧸ P)] :
    trace (A ⧸ p) (B ⧸ P ^ n) ≠ 0 ↔
      Algebra.IsSeparable (A ⧸ p) (B ⧸ P) ∧ (n : A ⧸ p) ≠ 0 := by
  rw [ne_eq, trace_quotient_pow_eq_zero_iff hP n]
  push Not
  rfl

/-- Because `A ⧸ p` is a field, the `(A ⧸ p)`-linear trace on `B ⧸ P ^ n` is surjective if and only
if `(B ⧸ P) / (A ⧸ p)` is separable and `(n : A ⧸ p) ≠ 0`. -/
theorem trace_quotient_pow_surjective_iff (hP : P ≠ ⊥) (n : ℕ)
    [Algebra (A ⧸ p) (B ⧸ P ^ n)] [IsScalarTower A (A ⧸ p) (B ⧸ P ^ n)]
    [Algebra (A ⧸ p) (B ⧸ P)] [IsScalarTower A (A ⧸ p) (B ⧸ P)] :
    Function.Surjective (trace (A ⧸ p) (B ⧸ P ^ n)) ↔
      Algebra.IsSeparable (A ⧸ p) (B ⧸ P) ∧ (n : A ⧸ p) ≠ 0 := by
  rw [← LinearMap.range_eq_top, ← trace_quotient_pow_ne_zero_iff hP n]
  constructor
  · intro h hzero
    rw [hzero, LinearMap.range_zero] at h
    exact bot_ne_top h
  · intro h
    refine (IsSimpleOrder.eq_bot_or_eq_top (α := Ideal (A ⧸ p)) _).resolve_left ?_
    rwa [LinearMap.range_eq_bot]

/-- When `(B ⧸ P) / (A ⧸ p)` is separable and `(n : A ⧸ p) ≠ 0`, the residue class of `x ∈ B` in
`B ⧸ P ^ n` belongs to the trace radical of `Algebra.trace (A ⧸ p) (B ⧸ P ^ n)` if and only if
`x ∈ P`. -/
theorem mem_traceRadical_quotient_pow_mk_iff (hP : P ≠ ⊥) {n : ℕ}
    [Algebra (A ⧸ p) (B ⧸ P ^ n)] [IsScalarTower A (A ⧸ p) (B ⧸ P ^ n)]
    [Algebra (A ⧸ p) (B ⧸ P)] [IsScalarTower A (A ⧸ p) (B ⧸ P)]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)] (hn : (n : A ⧸ p) ≠ 0) (x : B) :
    Ideal.Quotient.mk (P ^ n) x ∈
      (trace (A ⧸ p) (B ⧸ P ^ n)).traceRadical (fun u v ↦ by rw [mul_comm]) ↔ x ∈ P := by
  have : Module.Finite (A ⧸ p) (B ⧸ P) := Module.Finite.of_restrictScalars_finite A _ _
  rw [LinearMap.mem_traceRadical]
  constructor
  · intro hx
    have h0 : Ideal.Quotient.mk P x = 0 := by
      refine (traceForm_nondegenerate (A ⧸ p) (B ⧸ P)).1 _ fun q ↦ ?_
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hxy := hx (Ideal.Quotient.mk (P ^ n) y)
      rw [← map_mul, trace_quotient_pow_mk hP n, nsmul_eq_mul, mul_eq_zero] at hxy
      simpa [traceForm_apply, map_mul] using hxy.resolve_left hn
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  · intro hx q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_mul, trace_quotient_pow_mk hP n, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_mul, map_zero, smul_zero]

/-- When `(B ⧸ P) / (A ⧸ p)` is separable and `(n : A ⧸ p) ≠ 0`, the trace radical of `B ⧸ P ^ n`
over `A ⧸ p` is the nilradical image `P.map (Ideal.Quotient.mk (P ^ n))`. -/
theorem traceRadical_quotient_pow_eq_map (hP : P ≠ ⊥) {n : ℕ}
    [Algebra (A ⧸ p) (B ⧸ P ^ n)] [IsScalarTower A (A ⧸ p) (B ⧸ P ^ n)]
    [Algebra (A ⧸ p) (B ⧸ P)] [IsScalarTower A (A ⧸ p) (B ⧸ P)]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)] (hn : (n : A ⧸ p) ≠ 0) :
    (trace (A ⧸ p) (B ⧸ P ^ n)).traceRadical (fun u v ↦ by rw [mul_comm]) =
      P.map (Ideal.Quotient.mk (P ^ n)) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  ext q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [mem_traceRadical_quotient_pow_mk_iff hP hn,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
  rintro ⟨y, hy, hyx⟩
  have hsub : y - x ∈ P := Ideal.pow_le_self hn0 (Ideal.Quotient.eq.mp hyx)
  simpa using P.sub_mem hy hsub

/-- When `(B ⧸ P) / (A ⧸ p)` is inseparable or `(n : A ⧸ p) = 0`, the trace radical of `B ⧸ P ^ n`
over `A ⧸ p` is the improper ideal `⊤`. -/
theorem traceRadical_quotient_pow_eq_top (hP : P ≠ ⊥) {n : ℕ}
    [Algebra (A ⧸ p) (B ⧸ P ^ n)] [IsScalarTower A (A ⧸ p) (B ⧸ P ^ n)]
    [Algebra (A ⧸ p) (B ⧸ P)] [IsScalarTower A (A ⧸ p) (B ⧸ P)]
    (h : ¬ Algebra.IsSeparable (A ⧸ p) (B ⧸ P) ∨ (n : A ⧸ p) = 0) :
    (trace (A ⧸ p) (B ⧸ P ^ n)).traceRadical (fun u v ↦ by rw [mul_comm]) = ⊤ := by
  have htr : trace (A ⧸ p) (B ⧸ P ^ n) = 0 := (trace_quotient_pow_eq_zero_iff hP n).mpr h
  ext q
  simp [htr]

/-- For a nonzero exponent `n ≠ 0` (guarding the degenerate zero-ring case `B ⧸ P ^ 0`), the trace
pairing of `B ⧸ P ^ n` over `A ⧸ p` is nondegenerate if and only if `(B ⧸ P) / (A ⧸ p)` is
separable and `n = 1`. -/
theorem traceForm_quotient_pow_nondegenerate_iff (hP : P ≠ ⊥) {n : ℕ} (hn : n ≠ 0)
    [Algebra (A ⧸ p) (B ⧸ P ^ n)] [IsScalarTower A (A ⧸ p) (B ⧸ P ^ n)]
    [Algebra (A ⧸ p) (B ⧸ P)] [IsScalarTower A (A ⧸ p) (B ⧸ P)] :
    (traceForm (A ⧸ p) (B ⧸ P ^ n)).Nondegenerate ↔
      Algebra.IsSeparable (A ⧸ p) (B ⧸ P) ∧ n = 1 := by
  have : Module.Finite (A ⧸ p) (B ⧸ P) := Module.Finite.of_restrictScalars_finite A _ _
  have hnt : Nontrivial (B ⧸ P ^ n) := Ideal.Quotient.nontrivial_iff.mpr <|
    ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.pow_le_self hn)
  constructor
  · intro hnd
    have htr : trace (A ⧸ p) (B ⧸ P ^ n) ≠ 0 := by
      intro h0
      have h1 : (1 : B ⧸ P ^ n) = 0 := hnd.1 1 fun y ↦ by simp [h0]
      exact one_ne_zero h1
    obtain ⟨hsep, hncast⟩ := (trace_quotient_pow_ne_zero_iff hP n).mp htr
    refine ⟨hsep, ?_⟩
    by_contra hn1
    have hge2 : 2 ≤ n := by omega
    obtain ⟨a, ha1, ha2⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hP Ideal.IsPrime.ne_top' 1
    rw [pow_one] at ha1
    have han : a ∉ P ^ n := fun hmem ↦ ha2 (Ideal.pow_le_pow_right hge2 hmem)
    have hrad : Ideal.Quotient.mk (P ^ n) a ∈
        (trace (A ⧸ p) (B ⧸ P ^ n)).traceRadical (fun u v ↦ by rw [mul_comm]) :=
      (mem_traceRadical_quotient_pow_mk_iff hP hncast a).mpr ha1
    rw [LinearMap.mem_traceRadical] at hrad
    have ha0 : Ideal.Quotient.mk (P ^ n) a = 0 := hnd.1 _ fun y ↦ hrad y
    exact han (Ideal.Quotient.eq_zero_iff_mem.mp ha0)
  · rintro ⟨hsep, rfl⟩
    refine LinearMap.IsRefl.nondegenerate_iff_separatingLeft
      (traceForm_isSymm (A ⧸ p) (S := B ⧸ P ^ 1)).isRefl |>.mpr fun q hq ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hmem : Ideal.Quotient.mk (P ^ 1) x ∈
        (trace (A ⧸ p) (B ⧸ P ^ 1)).traceRadical (fun u v ↦ by rw [mul_comm]) :=
      LinearMap.mem_traceRadical _ _ |>.mpr hq
    have hx : x ∈ P :=
      (mem_traceRadical_quotient_pow_mk_iff hP (by simp) x).mp hmem
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]
    exact hx

end QuotientPow

end Algebra

/-! ### 4. Concrete tame vs. wild witnesses on ramified polynomial Dedekind domains -/

namespace Polynomial

section ExpandTwoSubring

private theorem expand_two_decomp {R : Type*} [CommRing R] (f : R[X]) :
    f = Polynomial.expand R 2 (f.contract 2) +
      Polynomial.expand R 2 ((Polynomial.divX f).contract 2) * Polynomial.X := by
  ext n
  have h2 : (2 : ℕ) ≠ 0 := by decide
  have h2pos : 0 < 2 := by decide
  by_cases hn : 2 ∣ n
  · obtain ⟨k, rfl⟩ := hn
    cases k with
    | zero =>
      simp [Polynomial.coeff_expand h2pos, Polynomial.coeff_contract h2]
    | succ k =>
      have hk : ¬ 2 ∣ 2 * k + 1 := by omega
      have hsucc : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hsucc, Polynomial.coeff_add, Polynomial.coeff_mul_X]
      nth_rw 2 [Polynomial.coeff_expand h2pos]
      rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim, add_zero]
      have hev : (2 * k + 1) + 1 = (k + 1) * 2 := by omega
      rw [hev, Polynomial.coeff_expand_mul h2pos, Polynomial.coeff_contract h2]
  · rcases n with _ | n
    · exact absurd (dvd_zero 2) hn
    · have hn' : 2 ∣ n := by omega
      obtain ⟨k, rfl⟩ := hn'
      rw [Polynomial.coeff_add, Polynomial.coeff_expand h2pos,
        ite_eq_right_iff.mpr fun h ↦ (hn h).elim, zero_add,
        Polynomial.coeff_mul_X, mul_comm 2 k, Polynomial.coeff_expand_mul h2pos,
        Polynomial.coeff_contract h2, Polynomial.coeff_divX]

/-- The subring `k[X²] ⊆ k[X]` given by the range of the degree-`2` substitution
`Polynomial.expand k 2`, canonically isomorphic to `k[X]` via `f(X) ↦ f(X²)` while equipping `k[X]`
with its canonical `Subring.algebra` structure of ramification index `2` at `(X)`. -/
noncomputable def expandTwoSubring (k : Type*) [CommRing k] : Subring k[X] :=
  (Polynomial.expand k 2).toRingHom.range

/-- Definitional unfolding of `Polynomial.expandTwoSubring k`. -/
theorem expandTwoSubring_def (k : Type*) [CommRing k] :
    expandTwoSubring k = (Polynomial.expand k 2).toRingHom.range := (rfl)

/-- A polynomial `f : k[X]` belongs to `Polynomial.expandTwoSubring k` if and only if it lies in
the image of `Polynomial.expand k 2`. -/
@[simp, grind =]
theorem mem_expandTwoSubring_iff {k : Type*} [CommRing k] {f : k[X]} :
    f ∈ expandTwoSubring k ↔ ∃ g : k[X], Polynomial.expand k 2 g = f :=
  Iff.rfl

/-- The uniformizer `X²` of the origin prime inside `Polynomial.expandTwoSubring k`. -/
noncomputable def expandTwoGen (k : Type*) [CommRing k] : expandTwoSubring k :=
  ⟨Polynomial.X ^ 2, mem_expandTwoSubring_iff.mpr ⟨Polynomial.X, Polynomial.expand_X 2⟩⟩

/-- Definitional unfolding of `Polynomial.expandTwoGen k`. -/
theorem expandTwoGen_def (k : Type*) [CommRing k] :
    expandTwoGen k =
      ⟨Polynomial.X ^ 2, mem_expandTwoSubring_iff.mpr ⟨Polynomial.X, Polynomial.expand_X 2⟩⟩ :=
  (rfl)

/-- Coercing `Polynomial.expandTwoGen k` to `k[X]` yields `Polynomial.X ^ 2`. -/
@[simp, grind =]
theorem coe_expandTwoGen (k : Type*) [CommRing k] :
    (expandTwoGen k : k[X]) = Polynomial.X ^ 2 := (rfl)

/-- The principal ideal `(X²)` of `Polynomial.expandTwoSubring k` corresponding to `(X) ⊆ k[X]`
under `f(X) ↦ f(X²)`. -/
noncomputable def expandTwoMaxIdeal (k : Type*) [CommRing k] : Ideal (expandTwoSubring k) :=
  Ideal.span {expandTwoGen k}

/-- Definitional unfolding of `Polynomial.expandTwoMaxIdeal k`. -/
theorem expandTwoMaxIdeal_def (k : Type*) [CommRing k] :
    expandTwoMaxIdeal k = Ideal.span {expandTwoGen k} := (rfl)

/-- An element `x` belongs to `Polynomial.expandTwoMaxIdeal k` if and only if `expandTwoGen k ∣ x`.
-/
@[simp, grind =]
theorem mem_expandTwoMaxIdeal_iff {k : Type*} [CommRing k] {x : expandTwoSubring k} :
    x ∈ expandTwoMaxIdeal k ↔ expandTwoGen k ∣ x :=
  Ideal.mem_span_singleton

/-- Over any commutative ring `k`, `k[X]` is finitely generated as a module over
`Polynomial.expandTwoSubring k` (spanned by `1` and `X`). -/
theorem moduleFinite_expandTwoSubring (k : Type*) [CommRing k] :
    Module.Finite (expandTwoSubring k) k[X] := by
  classical
  let A := expandTwoSubring k
  refine Module.finite_def.mpr ⟨({1, Polynomial.X} : Finset k[X]), eq_top_iff.mpr fun f _ ↦ ?_⟩
  rw [Finset.coe_insert, Finset.coe_singleton, Submodule.mem_span_insert]
  let c₀ : A := ⟨Polynomial.expand k 2 (f.contract 2), f.contract 2, rfl⟩
  let c₁ : A := ⟨Polynomial.expand k 2 ((Polynomial.divX f).contract 2),
    (Polynomial.divX f).contract 2, rfl⟩
  refine ⟨c₀, c₁ • Polynomial.X, Submodule.mem_span_singleton.mpr ⟨c₁, rfl⟩, ?_⟩
  change f = (c₀ : k[X]) * 1 + (c₁ : k[X]) * Polynomial.X
  rw [mul_one]
  exact expand_two_decomp f

/-- Over a field `k`, `Polynomial.expandTwoMaxIdeal k` is a maximal ideal of
`Polynomial.expandTwoSubring k`. -/
theorem isMaximal_expandTwoMaxIdeal (k : Type*) [Field k] :
    (expandTwoMaxIdeal k).IsMaximal := by
  let e : k[X] ≃+* expandTwoSubring k :=
    RingEquiv.ofBijective (Polynomial.expand k 2).toRingHom.rangeRestrict
      ⟨fun _ _ hfg ↦ Polynomial.expand_injective (by decide : 0 < 2) (congrArg Subtype.val hfg),
        (Polynomial.expand k 2).toRingHom.rangeRestrict_surjective⟩
  have hp : (Ideal.span {Polynomial.X} : Ideal k[X]).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  have heX : e.toRingHom Polynomial.X = expandTwoGen k := Subtype.ext (Polynomial.expand_X 2)
  have himg : Ideal.map e.toRingHom (Ideal.span {Polynomial.X}) = expandTwoMaxIdeal k := by
    rw [expandTwoMaxIdeal_def, Ideal.map_span, Set.image_singleton, heX]
  rw [← himg]
  exact Ideal.map_eq_top_or_isMaximal_of_surjective e.toRingHom e.surjective hp |>.resolve_left
    fun htop ↦ hp.ne_top <| by
      rw [Ideal.eq_top_iff_one] at htop ⊢
      obtain ⟨f, hf, hf1⟩ := Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective |>.mp htop
      have hf1' : f = 1 := e.injective (hf1.trans (map_one e).symm)
      exact hf1' ▸ hf

/-- The ideal `Polynomial.expandTwoMaxIdeal k` maps into `(X)² ⊆ k[X]`. -/
theorem expandTwoMaxIdeal_le_comap_span_X_sq (k : Type*) [CommRing k] :
    expandTwoMaxIdeal k ≤
      Ideal.comap (algebraMap (expandTwoSubring k) k[X])
        ((Ideal.span {Polynomial.X} : Ideal k[X]) ^ 2) := by
  rw [expandTwoMaxIdeal_def, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
    Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton_self _

/-- The ideal `Polynomial.expandTwoMaxIdeal k` maps into `(X) ⊆ k[X]`. -/
theorem expandTwoMaxIdeal_le_comap_span_X (k : Type*) [CommRing k] :
    expandTwoMaxIdeal k ≤
      Ideal.comap (algebraMap (expandTwoSubring k) k[X])
        (Ideal.span {Polynomial.X} : Ideal k[X]) :=
  (expandTwoMaxIdeal_le_comap_span_X_sq k).trans
    (Ideal.comap_mono (Ideal.pow_le_self (by decide : 2 ≠ 0)))

end ExpandTwoSubring

end Polynomial

namespace Algebra

section QuotientPowWitnesses

private lemma surjective_algebraMap_quotient_expandTwoSubring (k : Type*) [Field k] :
    let p := Polynomial.expandTwoMaxIdeal k
    let P : Ideal k[X] := Ideal.span {Polynomial.X}
    let _ : Algebra (Polynomial.expandTwoSubring k ⧸ p) (k[X] ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap (Polynomial.expandTwoMaxIdeal_le_comap_span_X k)
    Function.Surjective (algebraMap (Polynomial.expandTwoSubring k ⧸ p) (k[X] ⧸ P)) := by
  intro p P _ q
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  let c : Polynomial.expandTwoSubring k :=
    ⟨Polynomial.C (f.coeff 0), Polynomial.C (f.coeff 0), Polynomial.expand_C 2 _⟩
  refine ⟨Ideal.Quotient.mk p c, ?_⟩
  change Ideal.Quotient.mk P (Polynomial.C (f.coeff 0)) = Ideal.Quotient.mk P f
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
    Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]

private lemma isSeparable_quotient_expandTwoSubring (k : Type*) [Field k] :
    let p := Polynomial.expandTwoMaxIdeal k
    let P : Ideal k[X] := Ideal.span {Polynomial.X}
    have : p.IsMaximal := Polynomial.isMaximal_expandTwoMaxIdeal k
    have : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    let _ : Field (Polynomial.expandTwoSubring k ⧸ p) := Ideal.Quotient.field p
    let _ : Field (k[X] ⧸ P) := Ideal.Quotient.field P
    let _ : Algebra (Polynomial.expandTwoSubring k ⧸ p) (k[X] ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap (Polynomial.expandTwoMaxIdeal_le_comap_span_X k)
    Algebra.IsSeparable (Polynomial.expandTwoSubring k ⧸ p) (k[X] ⧸ P) := by
  intro p P _ _ _ _ _
  let f := Algebra.ofId (Polynomial.expandTwoSubring k ⧸ p) (k[X] ⧸ P)
  have hbij : Function.Bijective f :=
    ⟨f.toRingHom.injective, surjective_algebraMap_quotient_expandTwoSubring k⟩
  exact Algebra.IsSeparable.of_algHom _ _ (AlgEquiv.ofBijective f hbij).symm.toAlgHom

private lemma finrank_quotient_expandTwoSubring (k : Type*) [Field k] :
    let p := Polynomial.expandTwoMaxIdeal k
    let P : Ideal k[X] := Ideal.span {Polynomial.X}
    have : p.IsMaximal := Polynomial.isMaximal_expandTwoMaxIdeal k
    have : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    let _ : Field (Polynomial.expandTwoSubring k ⧸ p) := Ideal.Quotient.field p
    let _ : Field (k[X] ⧸ P) := Ideal.Quotient.field P
    let _ : Algebra (Polynomial.expandTwoSubring k ⧸ p) (k[X] ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap (Polynomial.expandTwoMaxIdeal_le_comap_span_X k)
    Module.finrank (Polynomial.expandTwoSubring k ⧸ p) (k[X] ⧸ P) = 1 := by
  intro p P _ _ _ _ _
  let f := Algebra.ofId (Polynomial.expandTwoSubring k ⧸ p) (k[X] ⧸ P)
  have hbij : Function.Bijective f :=
    ⟨f.toRingHom.injective, surjective_algebraMap_quotient_expandTwoSubring k⟩
  have hfr := (AlgEquiv.ofBijective f hbij).toLinearEquiv.finrank_eq
  rwa [Module.finrank_self, eq_comm] at hfr

/-- Concrete `[Nontrivial]` tame witness over `k = ZMod 3` at `n = 2` for the degree-`2` ramified
polynomial Dedekind domain extension `k[X²] ⊆ k[X]`: the prime-power quotient `(ZMod 3)[X] ⧸ (X)²`
is nontrivial with `Tr(1) = 2 ≠ 0`, while the nonzero nilpotent class `X + (X)²` lies in the trace
radical (making the trace pairing degenerate). -/
theorem tame_witness_quotient_pow_zmod_three :
    let p := Polynomial.expandTwoMaxIdeal (ZMod 3)
    let P : Ideal (ZMod 3)[X] := Ideal.span {Polynomial.X}
    let _ : Algebra (Polynomial.expandTwoSubring (ZMod 3) ⧸ p) ((ZMod 3)[X] ⧸ P ^ 2) :=
      Ideal.Quotient.algebraQuotientOfLEComap
        (Polynomial.expandTwoMaxIdeal_le_comap_span_X_sq (ZMod 3))
    Nontrivial ((ZMod 3)[X] ⧸ P ^ 2) ∧
      trace (Polynomial.expandTwoSubring (ZMod 3) ⧸ p) ((ZMod 3)[X] ⧸ P ^ 2) 1 = 2 ∧
      trace (Polynomial.expandTwoSubring (ZMod 3) ⧸ p) ((ZMod 3)[X] ⧸ P ^ 2) 1 ≠ 0 ∧
      Ideal.Quotient.mk (P ^ 2) Polynomial.X ≠ 0 ∧
      Ideal.Quotient.mk (P ^ 2) Polynomial.X ∈
        (trace (Polynomial.expandTwoSubring (ZMod 3) ⧸ p)
          ((ZMod 3)[X] ⧸ P ^ 2)).traceRadical (fun u v ↦ by rw [mul_comm]) ∧
      ¬ (traceForm (Polynomial.expandTwoSubring (ZMod 3) ⧸ p)
        ((ZMod 3)[X] ⧸ P ^ 2)).Nondegenerate := by
  intro p P _
  have : p.IsMaximal := Polynomial.isMaximal_expandTwoMaxIdeal (ZMod 3)
  have : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  have hP0 : P ≠ ⊥ := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Polynomial.X_ne_zero
  let _ : Field (Polynomial.expandTwoSubring (ZMod 3) ⧸ p) := Ideal.Quotient.field p
  let _ : Field ((ZMod 3)[X] ⧸ P) := Ideal.Quotient.field P
  let _ : Algebra (Polynomial.expandTwoSubring (ZMod 3) ⧸ p) ((ZMod 3)[X] ⧸ P) :=
    Ideal.Quotient.algebraQuotientOfLEComap
      (Polynomial.expandTwoMaxIdeal_le_comap_span_X (ZMod 3))
  have : IsScalarTower (Polynomial.expandTwoSubring (ZMod 3))
      (Polynomial.expandTwoSubring (ZMod 3) ⧸ p) ((ZMod 3)[X] ⧸ P ^ 2) := .of_algebraMap_eq' rfl
  have : IsScalarTower (Polynomial.expandTwoSubring (ZMod 3))
      (Polynomial.expandTwoSubring (ZMod 3) ⧸ p) ((ZMod 3)[X] ⧸ P) := .of_algebraMap_eq' rfl
  have : Module.Finite (Polynomial.expandTwoSubring (ZMod 3)) (ZMod 3)[X] :=
    Polynomial.moduleFinite_expandTwoSubring (ZMod 3)
  have : Algebra.IsSeparable (Polynomial.expandTwoSubring (ZMod 3) ⧸ p) ((ZMod 3)[X] ⧸ P) :=
    isSeparable_quotient_expandTwoSubring (ZMod 3)
  have hnt : Nontrivial ((ZMod 3)[X] ⧸ P ^ 2) := Ideal.Quotient.nontrivial_iff.mpr <|
    ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.pow_le_self (by decide : 2 ≠ 0))
  have htr1 :
      trace (Polynomial.expandTwoSubring (ZMod 3) ⧸ p) ((ZMod 3)[X] ⧸ P ^ 2) 1 = 2 := by
    rw [trace_quotient_pow_one (A := Polynomial.expandTwoSubring (ZMod 3))
      (B := (ZMod 3)[X]) (p := p) (P := P) hP0 2,
      finrank_quotient_expandTwoSubring (ZMod 3), mul_one, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  have h2ne : ((2 : ℕ) : Polynomial.expandTwoSubring (ZMod 3) ⧸ p) ≠ 0 := by
    intro h2
    rw [← map_natCast (Ideal.Quotient.mk p), Ideal.Quotient.eq_zero_iff_mem] at h2
    have hmemB : ((2 : ℕ) : (ZMod 3)[X]) ∈ P :=
      Polynomial.expandTwoMaxIdeal_le_comap_span_X (ZMod 3) h2
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff] at hmemB
    change (Polynomial.C (2 : ZMod 3)).coeff 0 = 0 at hmemB
    rw [Polynomial.coeff_C_zero] at hmemB
    revert hmemB; decide
  have h2ne' : (2 : Polynomial.expandTwoSubring (ZMod 3) ⧸ p) ≠ 0 := by simpa using h2ne
  have hXne : Ideal.Quotient.mk (P ^ 2) Polynomial.X ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    intro h
    have hd := Polynomial.natDegree_le_of_dvd h Polynomial.X_ne_zero
    simp at hd
  have hXrad : Ideal.Quotient.mk (P ^ 2) Polynomial.X ∈
      (trace (Polynomial.expandTwoSubring (ZMod 3) ⧸ p)
        ((ZMod 3)[X] ⧸ P ^ 2)).traceRadical (fun u v ↦ by rw [mul_comm]) :=
    (mem_traceRadical_quotient_pow_mk_iff (A := Polynomial.expandTwoSubring (ZMod 3))
      (B := (ZMod 3)[X]) (p := p) (P := P) hP0 h2ne Polynomial.X).mpr
      (Ideal.mem_span_singleton_self Polynomial.X)
  have hdeg : ¬ (traceForm (Polynomial.expandTwoSubring (ZMod 3) ⧸ p)
      ((ZMod 3)[X] ⧸ P ^ 2)).Nondegenerate := by
    rw [traceForm_quotient_pow_nondegenerate_iff (A := Polynomial.expandTwoSubring (ZMod 3))
      (B := (ZMod 3)[X]) (p := p) (P := P) hP0 (by decide : 2 ≠ 0)]
    rintro ⟨_, h21⟩
    omega
  exact ⟨hnt, htr1, htr1 ▸ h2ne', hXne, hXrad, hdeg⟩

/-- Concrete `[Nontrivial]` wild witness over `k = ZMod 2` at `n = 2` for the degree-`2` ramified
polynomial Dedekind domain extension `k[X²] ⊆ k[X]`: the residue field extension at `(X)` is
separable and `(ZMod 2)[X] ⧸ (X)²` is nontrivial, yet `Algebra.trace` vanishes identically because
`2 = 0` in the residue field. -/
theorem wild_witness_quotient_pow_zmod_two :
    let p := Polynomial.expandTwoMaxIdeal (ZMod 2)
    let P : Ideal (ZMod 2)[X] := Ideal.span {Polynomial.X}
    have : p.IsMaximal := Polynomial.isMaximal_expandTwoMaxIdeal (ZMod 2)
    have : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    let _ : Field (Polynomial.expandTwoSubring (ZMod 2) ⧸ p) := Ideal.Quotient.field p
    let _ : Field ((ZMod 2)[X] ⧸ P) := Ideal.Quotient.field P
    let _ : Algebra (Polynomial.expandTwoSubring (ZMod 2) ⧸ p) ((ZMod 2)[X] ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap
        (Polynomial.expandTwoMaxIdeal_le_comap_span_X (ZMod 2))
    let _ : Algebra (Polynomial.expandTwoSubring (ZMod 2) ⧸ p) ((ZMod 2)[X] ⧸ P ^ 2) :=
      Ideal.Quotient.algebraQuotientOfLEComap
        (Polynomial.expandTwoMaxIdeal_le_comap_span_X_sq (ZMod 2))
    Nontrivial ((ZMod 2)[X] ⧸ P ^ 2) ∧
      Algebra.IsSeparable (Polynomial.expandTwoSubring (ZMod 2) ⧸ p) ((ZMod 2)[X] ⧸ P) ∧
      trace (Polynomial.expandTwoSubring (ZMod 2) ⧸ p) ((ZMod 2)[X] ⧸ P ^ 2) = 0 := by
  intro p P _ _ _ _ _ _
  have hP0 : P ≠ ⊥ := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Polynomial.X_ne_zero
  have : IsScalarTower (Polynomial.expandTwoSubring (ZMod 2))
      (Polynomial.expandTwoSubring (ZMod 2) ⧸ p) ((ZMod 2)[X] ⧸ P ^ 2) := .of_algebraMap_eq' rfl
  have : IsScalarTower (Polynomial.expandTwoSubring (ZMod 2))
      (Polynomial.expandTwoSubring (ZMod 2) ⧸ p) ((ZMod 2)[X] ⧸ P) := .of_algebraMap_eq' rfl
  have : Module.Finite (Polynomial.expandTwoSubring (ZMod 2)) (ZMod 2)[X] :=
    Polynomial.moduleFinite_expandTwoSubring (ZMod 2)
  have hnt : Nontrivial ((ZMod 2)[X] ⧸ P ^ 2) := Ideal.Quotient.nontrivial_iff.mpr <|
    ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.pow_le_self (by decide : 2 ≠ 0))
  have h20 : ((2 : ℕ) : Polynomial.expandTwoSubring (ZMod 2) ⧸ p) = 0 := by
    have hc : ((2 : ℕ) : Polynomial.expandTwoSubring (ZMod 2)) = 0 := Subtype.ext (by
      change (2 : (ZMod 2)[X]) = 0
      rw [← Polynomial.C_ofNat]
      have h0 : (2 : ZMod 2) = 0 := rfl
      rw [h0, map_zero])
    rw [← map_natCast (Ideal.Quotient.mk p), hc, map_zero]
  refine ⟨hnt, isSeparable_quotient_expandTwoSubring (ZMod 2), ?_⟩
  exact (trace_quotient_pow_eq_zero_iff (A := Polynomial.expandTwoSubring (ZMod 2))
    (B := (ZMod 2)[X]) (p := p) (P := P) hP0 2).mpr (Or.inr h20)

end QuotientPowWitnesses

end Algebra
