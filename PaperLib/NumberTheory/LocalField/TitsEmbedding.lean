/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ArithmeticInterpretability.FinitelyGenerated
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import TauCeti.NumberTheory.LocalField.NormalizedValuation

import Mathlib.Algebra.Polynomial.SpecificDegree
import PaperLib.NumberTheory.LocalField.Classification
import TauCeti.NumberTheory.Height.House
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.SInteger.Basic
import TauCeti.RingTheory.Valuation.RootMonic
import TauCeti.Topology.Baire.Perfect

/-!
# Tits's Local-Field Embedding Theorem for Finitely Generated Fields

This module formalizes Tits's (1972) / Breuillard's (2007) local-field embedding theorem for
finitely generated fields (`Field.FG`) under standard Lean axioms: for every finitely generated
field `K` and every nonzero element `α ∈ K` not of finite multiplicative order, there exists an
embedding of `K` into a local field `k` (either `ℂ` or a nonarchimedean local field) sending `α` to
an element of absolute value different from `1`.

More precisely:
1. In prime characteristic `p`, `ℤ`-integrality coincides with `ZMod p`-integrality, and every
   nonzero `ℤ`-integral element has finite multiplicative order.
2. Every nonarchimedean local field is uncountable (as a nonempty perfect complete metrizable
   space via the Baire category theorem). Consequently, any ring homomorphism `σ₀ : E →+* k₀`
   from a countable subfield `E` of a finitely generated extension `K = E(S)` into an uncountable
   field `k₀` extends to a ring homomorphism `σ : K →+* k` into some finite extension `k / k₀` in
   the same universe as `k₀`; when `k₀ = ℂ`, algebraic closure yields an extension directly into
   `ℂ`.
3. **Nonarchimedean branch**: if `α ≠ 0` and `¬ IsIntegral ℤ α⁻¹`, there exist a nonarchimedean
   local field `k` and a field embedding `σ : K →+* k` with `|σ α|_k < 1` (and hence `|σ α|_k ≠ 1`),
   constructed from `ℚ_[2]` (characteristic zero, transcendental), `(ZMod p)⸨X⸩` (prime
   characteristic, transcendental), or a finite adic completion `v.adicCompletion (AdjoinRoot ...)`
   of the number field `ℚ(α)` (characteristic zero, algebraic).
4. **Archimedean branch**: if `α ≠ 0`, `IsIntegral ℤ α`, and `¬ IsOfFinOrder α`, then `CharZero K`
   and Kronecker's house theorem yields a complex embedding `σ : K →+* ℂ` with `1 < ‖σ α‖`.
5. Combining the two branches yields both the explicit archimedean/nonarchimedean local-field
   disjunction and a unified `NormedField` embedding corollary, together with orthogonal concrete
   witnesses (`2 ∈ ℚ`, `1 + √2 ∈ ℚ(√2)`, `X ∈ 𝔽₂(X)`) and a sharpness counterexample (`-1 ∈ ℚ`).

## Main results

- `PaperLib.Field.isIntegral_int_iff_isIntegral_zmod`,
  `PaperLib.Field.isOfFinOrder_of_isIntegral_int_of_charP`: characteristic-uniform integrality
  transfer to `ZMod p` and finite-order criterion in prime characteristic.
- `PaperLib.Field.uncountable_of_isNonarchimedeanLocalField`: uncountability of every
  nonarchimedean local field.
- `PaperLib.Field.exists_finiteExtension_ringHom_of_fg_of_uncountable`,
  `PaperLib.Field.exists_complex_ringHom_of_fg`: transcendence/algebraic finite-extension embedding
  theorem over uncountable fields and its specialization to `ℂ`.
- `PaperLib.Field.exists_nonarchimedeanLocalField_embedding_norm_lt_one`,
  `PaperLib.Field.exists_nonarchimedeanLocalField_embedding_norm_ne_one`: nonarchimedean branch of
  Tits's embedding theorem.
- `PaperLib.Field.exists_archimedeanLocalField_embedding_norm_ne_one`: archimedean branch of Tits's
  embedding theorem.
- `PaperLib.Field.exists_localField_embedding_norm_ne_one`,
  `PaperLib.Field.exists_normedField_embedding_norm_ne_one`: unified local-field and normed-field
  embedding corollaries.
- `PaperLib.Field.tits_witness_rat_two`, `PaperLib.Field.tits_witness_adjoinRoot_one_add_sqrt_two`,
  `PaperLib.Field.tits_witness_ratFunc_zmod_two`, `PaperLib.Field.tits_sharpness_rat_neg_one`:
  concrete nontrivial witnesses separating all branches and sharpness of `¬ IsOfFinOrder α`.

## References

- J. Tits, *Free subgroups in linear groups*, J. Algebra **20** (1972), 250–270,
  `doi:10.1016/0021-8693(72)90058-0`.
- E. Breuillard, *On uniform exponential growth for solvable groups*, Pure Appl. Math. Q. **3**
  (2007), no. 4, 949–967, `doi:10.4310/PAMQ.2007.v3.n4.a4`.
-/

public section

universe u v

open Polynomial ValuativeRel
open scoped LaurentSeries PowerSeries NumberField WithZero NNRat

namespace PaperLib.Field

/-! ### 1. Characteristic-uniform algebraic integrality helpers -/

section IntegralityHelpers

/-- In any `ZMod p`-algebra `K`, integrality over `ℤ` is equivalent to integrality over `ZMod p`. -/
theorem isIntegral_int_iff_isIntegral_zmod {K : Type*} [Ring K] {p : ℕ} [Algebra (ZMod p) K]
    (x : K) : IsIntegral ℤ x ↔ IsIntegral (ZMod p) x := by
  have hcomp : (algebraMap (ZMod p) K).comp (algebraMap ℤ (ZMod p)) = algebraMap ℤ K :=
    Subsingleton.elim _ _
  have htower : IsScalarTower ℤ (ZMod p) K :=
    IsScalarTower.of_algebraMap_eq fun n ↦ (DFunLike.congr_fun hcomp n).symm
  refine ⟨fun h ↦ h.tower_top, fun ⟨q, hq_monic, hq_eval⟩ ↦ ?_⟩
  have hlifts : q ∈ Polynomial.lifts (algebraMap ℤ (ZMod p)) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun n ↦ ZMod.intCast_surjective (q.coeff n)
  obtain ⟨r, hr_map, -, hr_monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlifts hq_monic
  refine ⟨r, hr_monic, ?_⟩
  have heval : r.eval₂ (algebraMap ℤ K) x = q.eval₂ (algebraMap (ZMod p) K) x := by
    rw [← hr_map, Polynomial.eval₂_map, hcomp]
  rw [heval, hq_eval]

/-- In a field `K` of prime characteristic `p`, every nonzero `ℤ`-integral element has finite
multiplicative order. -/
theorem isOfFinOrder_of_isIntegral_int_of_charP {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (hp : p.Prime) {x : K} (hx : x ≠ 0) (hint : IsIntegral ℤ x) : IsOfFinOrder x := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have hzx : IsIntegral (ZMod p) x := (isIntegral_int_iff_isIntegral_zmod x).mp hint
  let L : IntermediateField (ZMod p) K := IntermediateField.adjoin (ZMod p) ({x} : Set K)
  have _ : FiniteDimensional (ZMod p) L := IntermediateField.adjoin.finiteDimensional hzx
  have _ : Finite L := Module.finite_of_finite (ZMod p)
  have hxL : x ∈ L := IntermediateField.subset_adjoin (ZMod p) {x} rfl
  let u : Lˣ := Units.mk0 ⟨x, hxL⟩ fun h ↦ hx (congrArg Subtype.val h)
  obtain ⟨n, hn, hun⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite u)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  have hval : ((u ^ n : Lˣ) : L).1 = (1 : K) := by
    rw [hun]
    rfl
  simpa [u] using hval

end IntegralityHelpers

/-! ### 2. Uncountability of local fields and finite-extension embedding theorem -/

section FiniteExtensionEmbedding

private lemma uncountable_of_complete_nontriviallyNormedField (k₀ : Type*)
    [NontriviallyNormedField k₀] [CompleteSpace k₀] : Uncountable k₀ := by
  rw [← not_countable_iff, ← Set.countable_univ_iff]
  exact TauCeti.not_countable_of_mem_residual (Filter.univ_mem : Set.univ ∈ residual k₀)

/-- Every nonarchimedean local field is uncountable. -/
theorem uncountable_of_isNonarchimedeanLocalField (k₀ : Type*) [Field k₀] [ValuativeRel k₀]
    [TopologicalSpace k₀] [IsNonarchimedeanLocalField k₀] : Uncountable k₀ :=
  @uncountable_of_complete_nontriviallyNormedField k₀
    (TauCeti.normalizedNontriviallyNormedField k₀)
    (TauCeti.normalizedNormedField_completeSpace k₀)

private lemma countable_polynomial {R : Type*} [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  classical
  refine Function.Injective.countable
    (f := fun p : Polynomial R ↦
      Finsupp.onFinset p.support p.coeff fun _ hn ↦ Polynomial.mem_support_iff.mpr hn) ?_
  intro p q hpq
  ext n
  simpa only [Finsupp.onFinset_apply] using DFunLike.congr_fun hpq n

private lemma countable_setOf_isAlgebraic {E : Type u} [Field E] [Countable E]
    {k₀ : Type v} [Field k₀] (σ₀ : E →+* k₀) :
    {t : k₀ | let _ := σ₀.toAlgebra; IsAlgebraic E t}.Countable := by
  let _ : Algebra E k₀ := σ₀.toAlgebra
  have _ : Countable (Polynomial E) := countable_polynomial
  refine (Set.countable_iUnion fun p : {p : Polynomial E // p ≠ 0} ↦
    (Polynomial.finite_setOfPred_isRoot
      ((Polynomial.map_ne_zero_iff σ₀.injective).mpr p.2)).countable).mono ?_
  rintro t ⟨p, hp0, hpt⟩
  refine Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, ?_⟩
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
  exact hpt

private lemma exists_not_isAlgebraic_of_uncountable {E : Type u} [Field E] [Countable E]
    {k₀ : Type v} [Field k₀] [Uncountable k₀] (σ₀ : E →+* k₀) :
    ∃ t : k₀, let _ := σ₀.toAlgebra; ¬ IsAlgebraic E t := by
  let _ : Algebra E k₀ := σ₀.toAlgebra
  have hcnt : {t : k₀ | IsAlgebraic E t}.Countable := countable_setOf_isAlgebraic σ₀
  by_contra hall
  have huniv : ({t : k₀ | IsAlgebraic E t} : Set k₀) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun t ↦ by by_contra ht; exact hall ⟨t, ht⟩
  exact not_countable (α := k₀) (Set.countable_univ_iff.mp (huniv ▸ hcnt))

private lemma subfield_closure_insert_eq_adjoin {K : Type u} [Field K] (E : Subfield K) (s : K) :
    Subfield.closure (insert s (E : Set K)) =
      (IntermediateField.adjoin E ({s} : Set K)).toSubfield := by
  refine le_antisymm (Subfield.closure_le.mpr fun x hx ↦ ?_) ?_
  · rcases Set.mem_insert_iff.mp hx with rfl | hxE
    · exact IntermediateField.subset_adjoin E ({x} : Set K) rfl
    · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin E ({s} : Set K)) ⟨x, hxE⟩
  · let L : IntermediateField E K :=
      { Subfield.closure (insert s (E : Set K)) with
        algebraMap_mem' := fun e ↦ Subfield.subset_closure (Set.mem_insert_of_mem s e.2) }
    have hL : IntermediateField.adjoin E ({s} : Set K) ≤ L :=
      IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]
        exact Subfield.subset_closure (Set.mem_insert s (E : Set K))
    exact hL

private lemma mem_subfield_closure_insert_iff_exists_div {K : Type u} [Field K] (E : Subfield K)
    (s : K) {x : K} (hx : x ∈ Subfield.closure (insert s (E : Set K))) :
    ∃ p q : Polynomial E, q.eval₂ E.subtype s ≠ 0 ∧
      x = p.eval₂ E.subtype s / q.eval₂ E.subtype s := by
  let W : Subfield K :=
    { carrier := {y : K | ∃ p q : Polynomial E, q.eval₂ E.subtype s ≠ 0 ∧
        y = p.eval₂ E.subtype s / q.eval₂ E.subtype s}
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * p₂, q₁ * q₂, by rw [Polynomial.eval₂_mul]; exact mul_ne_zero hq₁ hq₂,
          by rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂,
          by rw [Polynomial.eval₂_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul]
        rw [div_add_div _ _ hq₁ hq₂]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      neg_mem' := by rintro _ ⟨p, q, hq, rfl⟩; exact ⟨-p, q, hq, by simp [neg_div]⟩
      inv_mem' := by
        rintro _ ⟨p, q, _, rfl⟩
        by_cases hp : p.eval₂ E.subtype s = 0
        · exact ⟨0, 1, by simp, by simp [hp]⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have hle : Subfield.closure (insert s (E : Set K)) ≤ W := Subfield.closure_le.mpr fun y hy ↦ by
    rcases Set.mem_insert_iff.mp hy with rfl | hyE
    · exact ⟨Polynomial.X, 1, by simp, by simp⟩
    · exact ⟨Polynomial.C ⟨y, hyE⟩, 1, by simp, by simp⟩
  exact hle hx

private lemma countable_subfield_closure_insert {K : Type u} [Field K] (E : Subfield K)
    [Countable E] (s : K) : Countable (Subfield.closure (insert s (E : Set K))) := by
  have _ : Countable (Polynomial E) := countable_polynomial
  let f : Polynomial E × Polynomial E → K :=
    fun pq ↦ pq.1.eval₂ E.subtype s / pq.2.eval₂ E.subtype s
  refine ((Set.countable_range f).mono fun x hx ↦ ?_).to_subtype
  obtain ⟨p, q, -, hEq⟩ := mem_subfield_closure_insert_iff_exists_div E s hx
  exact ⟨(p, q), hEq.symm⟩

private lemma extend_ringHom_transcendental {K : Type u} [Field K] (E : Subfield K) (s : K)
    (hs : ¬ IsAlgebraic E s) {k₀ : Type v} [Field k₀] (σ₀ : E →+* k₀) (t : k₀)
    (ht : let _ := σ₀.toAlgebra; ¬ IsAlgebraic E t) :
    ∃ σ₁ : Subfield.closure (insert s (E : Set K)) →+* k₀,
      (∀ e : E, σ₁ ⟨e, Subfield.subset_closure (Set.mem_insert_of_mem s e.2)⟩ = σ₀ e) ∧
      σ₁ ⟨s, Subfield.subset_closure (Set.mem_insert s (E : Set K))⟩ = t := by
  let E' : Subfield K := Subfield.closure (insert s (E : Set K))
  let incl : E →+* E' :=
    Subfield.inclusion (show E ≤ E' from fun x hx ↦
      Subfield.subset_closure (Set.mem_insert_of_mem s hx))
  let s' : E' := ⟨s, Subfield.subset_closure (Set.mem_insert s (E : Set K))⟩
  let ψ : Polynomial E →+* E' := Polynomial.eval₂RingHom incl s'
  have hψ_val : ∀ p : Polynomial E, (ψ p : K) = p.eval₂ E.subtype s := fun p ↦ by
    calc
      (ψ p : K) = E'.subtype (p.eval₂ incl s') := rfl
      _ = p.eval₂ (E'.subtype.comp incl) (E'.subtype s') :=
        Polynomial.hom_eval₂ p incl E'.subtype s'
      _ = p.eval₂ E.subtype s := rfl
  have hψ_inj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).mpr fun p hp ↦ ?_
    by_contra hp0
    apply hs
    refine ⟨p, hp0, ?_⟩
    rw [Polynomial.aeval_def]
    change p.eval₂ E.subtype s = 0
    rw [← hψ_val p, hp, ZeroMemClass.coe_zero]
  let _ : Algebra (Polynomial E) E' := ψ.toAlgebra
  have _ : IsFractionRing (Polynomial E) E' :=
    { map_units := fun q ↦ IsUnit.mk0 (ψ q) fun h ↦
        nonZeroDivisors.ne_zero q.2 (hψ_inj (h.trans (map_zero ψ).symm))
      surj := fun x ↦ by
        obtain ⟨p, q, hq, hx⟩ := mem_subfield_closure_insert_iff_exists_div E s x.2
        refine ⟨(p, ⟨q, mem_nonZeroDivisors_of_ne_zero fun h ↦ by simp [h] at hq⟩), Subtype.ext ?_⟩
        change (x : K) * (ψ q : K) = (ψ p : K)
        rw [hx, hψ_val q, hψ_val p, div_mul_cancel₀ _ hq]
      exists_of_eq := fun hab ↦ ⟨1, by rw [hψ_inj hab]⟩ }
  let φ : Polynomial E →+* k₀ := Polynomial.eval₂RingHom σ₀ t
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun p hp ↦ by
    by_contra hp0
    let _ : Algebra E k₀ := σ₀.toAlgebra
    exact ht ⟨p, hp0, hp⟩
  let σ₁ : E' →+* k₀ := IsFractionRing.lift (A := Polynomial E) (K := E') (g := φ) hφ_inj
  refine ⟨σ₁, fun e ↦ ?_, ?_⟩
  · have hC : (⟨e, Subfield.subset_closure (Set.mem_insert_of_mem s e.2)⟩ : E') =
        algebraMap (Polynomial E) E' (Polynomial.C e) := by
      change (⟨e, _⟩ : E') = (Polynomial.C e).eval₂ incl s'
      rw [Polynomial.eval₂_C]
      exact Subtype.ext rfl
    rw [hC, IsFractionRing.lift_algebraMap]; simp [φ]
  · have hX : s' = algebraMap (Polynomial E) E' Polynomial.X := by
      change s' = ψ Polynomial.X; simp [ψ]
    change σ₁ s' = t
    rw [hX, IsFractionRing.lift_algebraMap]; simp [φ]

private lemma extend_ringHom_algebraic {K : Type u} [Field K] (E : Subfield K) (s : K)
    (hs : IsAlgebraic E s) {k₀ : Type v} [Field k₀] (σ₀ : E →+* k₀) :
    ∃ (k₁ : Type v) (_ : Field k₁) (_ : Algebra k₀ k₁) (_ : Module.Finite k₀ k₁)
      (σ₁ : Subfield.closure (insert s (E : Set K)) →+* k₁),
      ∀ e : E, σ₁ ⟨e, Subfield.subset_closure (Set.mem_insert_of_mem s e.2)⟩ =
        algebraMap k₀ k₁ (σ₀ e) := by
  have hs_int : IsIntegral E s := hs.isIntegral
  let p : Polynomial E := minpoly E s
  have hp_monic : p.Monic := minpoly.monic hs_int
  have hp_pos : 0 < p.natDegree := minpoly.natDegree_pos hs_int
  let p' : Polynomial k₀ := p.map σ₀
  have hp'_monic : p'.Monic := hp_monic.map σ₀
  have hp'_not_unit : ¬ IsUnit p' := fun hu ↦ by
    have hdeg0 : p'.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdeg : p'.natDegree = p.natDegree := hp_monic.natDegree_map σ₀
    omega
  obtain ⟨q, hq_irr, ⟨c, hc⟩⟩ :=
    WfDvdMonoid.exists_irreducible_factor hp'_not_unit hp'_monic.ne_zero
  let _ : Fact (Irreducible q) := ⟨hq_irr⟩
  let k₁ : Type v := AdjoinRoot q
  have _ : Module.Finite k₀ k₁ := (AdjoinRoot.powerBasis hq_irr.ne_zero).finite
  let r : k₁ := AdjoinRoot.root q
  have hr_eval : p.eval₂ ((algebraMap k₀ k₁).comp σ₀) r = 0 := by
    rw [← Polynomial.eval₂_map]
    change Polynomial.aeval r p' = 0
    rw [hc, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  let lift_p : AdjoinRoot p →+* k₁ := AdjoinRoot.lift ((algebraMap k₀ k₁).comp σ₀) r hr_eval
  let e_iso : AdjoinRoot p ≃ₐ[E] IntermediateField.adjoin E ({s} : Set K) :=
    IntermediateField.adjoinRootEquivAdjoin E hs_int
  let e_congr : Subfield.closure (insert s (E : Set K)) ≃+*
      (IntermediateField.adjoin E ({s} : Set K)).toSubfield :=
    RingEquiv.subfieldCongr (subfield_closure_insert_eq_adjoin E s)
  refine ⟨k₁, inferInstance, inferInstance, inferInstance,
    lift_p.comp (e_iso.symm.toRingHom.comp e_congr.toRingHom), fun e ↦ ?_⟩
  have h1 : e_congr ⟨e, Subfield.subset_closure (Set.mem_insert_of_mem s e.2)⟩ =
      algebraMap E (IntermediateField.adjoin E ({s} : Set K)) e := Subtype.ext rfl
  have h2 : e_iso.symm (algebraMap E (IntermediateField.adjoin E ({s} : Set K)) e) =
      AdjoinRoot.of p e := by rw [AlgEquiv.commutes]; rfl
  change lift_p (e_iso.symm (e_congr ⟨e, _⟩)) = algebraMap k₀ k₁ (σ₀ e)
  rw [h1, h2]
  exact AdjoinRoot.lift_of (f := p) (i := (algebraMap k₀ k₁).comp σ₀) (a := r) (h := hr_eval)

/-- **Finite-extension embedding theorem over uncountable fields**: if `K` is finitely generated
over a countable subfield `E` (`Subfield.closure (E ∪ S) = ⊤`) and `σ₀ : E →+* k₀` embeds `E`
into an uncountable field `k₀ : Type v`, then `σ₀` extends to a field homomorphism `σ : K →+* k`
into some finite extension `k / k₀` in the same universe `Type v`. -/
theorem exists_finiteExtension_ringHom_of_fg_of_uncountable
    {K : Type u} [Field K] (E : Subfield K) (S : Finset K)
    (hgen : Subfield.closure ((E : Set K) ∪ (S : Set K)) = ⊤) [Countable E]
    {k₀ : Type v} [Field k₀] [Uncountable k₀] (σ₀ : E →+* k₀) :
    ∃ (k : Type v) (_ : Field k) (_ : Algebra k₀ k) (_ : Module.Finite k₀ k)
      (σ : K →+* k), ∀ e : E, σ e = algebraMap k₀ k (σ₀ e) := by
  classical
  induction S using Finset.induction_on generalizing E k₀ with
  | empty =>
    have hE_top : E = ⊤ := by simpa [Subfield.closure_eq E] using hgen
    let e_top : K ≃+* E := Subfield.topEquiv.symm.trans (RingEquiv.subfieldCongr hE_top.symm)
    refine ⟨k₀, inferInstance, Algebra.id k₀, Module.Finite.self k₀, σ₀.comp e_top.toRingHom,
      fun e ↦ by simp [show e_top e = e from Subtype.ext rfl]⟩
  | insert s S' _ ih =>
    let E' : Subfield K := Subfield.closure (insert s (E : Set K))
    have _ : Countable E' := countable_subfield_closure_insert E s
    have hgen' : Subfield.closure ((E' : Set K) ∪ (S' : Set K)) = ⊤ := by
      rw [← hgen]
      refine le_antisymm (Subfield.closure_le.mpr fun x hx ↦ ?_)
        (Subfield.closure_le.mpr fun x hx ↦ ?_)
      · rcases hx with hxE' | hxS'
        · refine Subfield.closure_mono (fun y hy ↦ ?_) hxE'
          rcases Set.mem_insert_iff.mp hy with rfl | hyE
          · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_self y S'))
          · exact Or.inl hyE
        · exact Subfield.subset_closure
            (Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hxS')))
      · rcases hx with hxE | hxins
        · exact Subfield.subset_closure
            (Or.inl (Subfield.subset_closure (Set.mem_insert_of_mem s hxE)))
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hxins) with rfl | hxS'
          · exact Subfield.subset_closure
              (Or.inl (Subfield.subset_closure (Set.mem_insert x (E : Set K))))
          · exact Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr hxS'))
    by_cases halg : IsAlgebraic E s
    · obtain ⟨k₁, _, _, _, σ₁, hσ₁⟩ := extend_ringHom_algebraic E s halg σ₀
      have _ : Uncountable k₁ := not_countable_iff.mp fun _ ↦
        not_countable (α := k₀) (algebraMap k₀ k₁).injective.countable
      obtain ⟨k, _, _, _, σ, hσ⟩ := ih E' hgen' σ₁
      let _ : Algebra k₀ k := ((algebraMap k₁ k).comp (algebraMap k₀ k₁)).toAlgebra
      have _ : IsScalarTower k₀ k₁ k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : Module.Finite k₀ k := Module.Finite.trans k₁ k
      refine ⟨k, inferInstance, inferInstance, inferInstance, σ, fun e ↦ ?_⟩
      have hstep := hσ ⟨e, Subfield.subset_closure (Set.mem_insert_of_mem s e.2)⟩
      rw [hσ₁ e] at hstep
      exact hstep
    · obtain ⟨t, ht⟩ := exists_not_isAlgebraic_of_uncountable σ₀
      obtain ⟨σ₁, hσ₁, -⟩ := extend_ringHom_transcendental E s halg σ₀ t ht
      obtain ⟨k, _, _, _, σ, hσ⟩ := ih E' hgen' σ₁
      refine ⟨k, inferInstance, inferInstance, inferInstance, σ, fun e ↦ ?_⟩
      have hstep := hσ ⟨e, Subfield.subset_closure (Set.mem_insert_of_mem s e.2)⟩
      rw [hσ₁ e] at hstep
      exact hstep

/-- **Complex embedding extension theorem**: if `K` is finitely generated over a countable subfield
`E` (`Subfield.closure (E ∪ S) = ⊤`), then every field embedding `σ₀ : E →+* ℂ` extends to a
field embedding `σ : K →+* ℂ`. -/
theorem exists_complex_ringHom_of_fg
    {K : Type u} [Field K] (E : Subfield K) (S : Finset K)
    (hgen : Subfield.closure ((E : Set K) ∪ (S : Set K)) = ⊤) [Countable E]
    (σ₀ : E →+* ℂ) :
    ∃ σ : K →+* ℂ, ∀ e : E, σ e = σ₀ e := by
  have _ : Uncountable ℂ :=
    not_countable_iff.mp fun _ ↦ not_countable (α := ℝ) Complex.ofReal_injective.countable
  obtain ⟨k, _, _, _, σ, hσ⟩ := exists_finiteExtension_ringHom_of_fg_of_uncountable E S hgen σ₀
  have _ : Algebra.IsIntegral ℂ k := Algebra.IsIntegral.of_finite ℂ k
  let eℂ : ℂ ≃+* k :=
    RingEquiv.ofBijective (algebraMap ℂ k) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨eℂ.symm.toRingHom.comp σ, fun a ↦ ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [hσ a]
  exact eℂ.symm_apply_apply (σ₀ a)

end FiniteExtensionEmbedding

/-! ### 3. Tits's embedding theorem — nonarchimedean part -/

section NonarchimedeanTits

private lemma normalizedAbsoluteValue_algebraMap_lt_one_iff
    {k₀ k : Type*} [Field k₀] [ValuativeRel k₀] [TopologicalSpace k₀]
    [IsNonarchimedeanLocalField k₀] [Field k] [Algebra k₀ k] [Module.Finite k₀ k]
    (x : k₀) :
    let _ : Algebra.IsAlgebraic k₀ k := Algebra.IsAlgebraic.of_finite k₀ k
    let _ : ValuativeRel k := TauCeti.algebraicExtensionValuativeRel k₀ k
    let _ : TopologicalSpace k := TauCeti.algebraicExtensionNormedFieldTopology k₀ k
    let _ : IsNonarchimedeanLocalField k := TauCeti.finiteExtension_isNonarchimedeanLocalField k₀ k
    TauCeti.normalizedAbsoluteValue k (algebraMap k₀ k x) < 1 ↔
      TauCeti.normalizedAbsoluteValue k₀ x < 1 := by
  intro _ _ _ _
  have _ : ValuativeExtension k₀ k := TauCeti.algebraicExtension_valuativeExtension k₀ k
  rw [TauCeti.normalizedAbsoluteValue_lt_one_iff, TauCeti.normalizedAbsoluteValue_lt_one_iff]
  have hlt_k : valuation k (algebraMap k₀ k x) < 1 ↔
      (algebraMap k₀ k x ≤ᵥ (1 : k) ∧ ¬ ((1 : k) ≤ᵥ algebraMap k₀ k x)) := by
    rw [lt_iff_le_not_ge, ← (valuation k).vle_one_iff, ← (valuation k).one_vle_iff]
  have hlt_k₀ : valuation k₀ x < 1 ↔ (x ≤ᵥ (1 : k₀) ∧ ¬ ((1 : k₀) ≤ᵥ x)) := by
    rw [lt_iff_le_not_ge, ← (valuation k₀).vle_one_iff, ← (valuation k₀).one_vle_iff]
  rw [hlt_k, hlt_k₀, ← map_one (algebraMap k₀ k), ValuativeExtension.vle_iff_vle,
    ValuativeExtension.vle_iff_vle]

private lemma exists_nonarchimedean_from_base
    {K : Type u} [Field K] [Field.FG K] {α : K} (E : Subfield K) (hαE : α ∈ E)
    {k₀ : Type} [Field k₀] [ValuativeRel k₀] [TopologicalSpace k₀]
    [IsNonarchimedeanLocalField k₀] (σ₀ : E →+* k₀)
    (hlt : TauCeti.normalizedAbsoluteValue k₀ (σ₀ ⟨α, hαE⟩) < 1) :
    ∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k)
      (_ : IsNonarchimedeanLocalField k) (σ : K →+* k),
      TauCeti.normalizedAbsoluteValue k (σ α) < 1 := by
  have _ : Countable K := Field.FG.countable K
  have _ : Countable E := Subtype.countable
  have _ : Uncountable k₀ := uncountable_of_isNonarchimedeanLocalField k₀
  obtain ⟨S, hS⟩ := (Field.fg_iff K).mp ‹Field.FG K›
  have hgen : Subfield.closure ((E : Set K) ∪ (S : Set K)) = ⊤ :=
    top_unique (hS ▸ Subfield.closure_mono Set.subset_union_right)
  obtain ⟨k, _, _, _, σ, hσ⟩ :=
    exists_finiteExtension_ringHom_of_fg_of_uncountable E S hgen σ₀
  have _ : Algebra.IsAlgebraic k₀ k := Algebra.IsAlgebraic.of_finite k₀ k
  let _ : ValuativeRel k := TauCeti.algebraicExtensionValuativeRel k₀ k
  let _ : TopologicalSpace k := TauCeti.algebraicExtensionNormedFieldTopology k₀ k
  let _ : IsNonarchimedeanLocalField k := TauCeti.finiteExtension_isNonarchimedeanLocalField k₀ k
  refine ⟨k, inferInstance, inferInstance, inferInstance, inferInstance, σ, ?_⟩
  have hσα : σ α = algebraMap k₀ k (σ₀ ⟨α, hαE⟩) := hσ ⟨α, hαE⟩
  rw [hσα]
  exact (normalizedAbsoluteValue_algebraMap_lt_one_iff (σ₀ ⟨α, hαE⟩)).mpr hlt

private lemma exists_nonarchimedean_transcendental_of_bot_iso
    {K : Type u} [Field K] [Field.FG K] {F : Type} [Field F] [Algebra F K]
    (bot_iso : (⊥ : Subfield K) ≃+* F)
    (hcomp_K : (algebraMap F K).comp bot_iso.toRingHom = (⊥ : Subfield K).subtype)
    {k₀ : Type} [Field k₀] [ValuativeRel k₀] [TopologicalSpace k₀]
    [IsNonarchimedeanLocalField k₀] [Algebra F k₀]
    {α : K} (hα : ¬ IsAlgebraic F α)
    {u : k₀} (hu : ¬ IsAlgebraic F u) (hu_lt : TauCeti.normalizedAbsoluteValue k₀ u < 1) :
    ∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k)
      (_ : IsNonarchimedeanLocalField k) (σ : K →+* k),
      TauCeti.normalizedAbsoluteValue k (σ α) < 1 := by
  let σ_bot : (⊥ : Subfield K) →+* k₀ := (algebraMap F k₀).comp bot_iso.toRingHom
  have hα_bot : ¬ IsAlgebraic (⊥ : Subfield K) α := fun ⟨f, hf0, hf_eval⟩ ↦ hα
    ⟨f.map bot_iso.toRingHom, (Polynomial.map_ne_zero_iff bot_iso.injective).mpr hf0,
      by rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_K]; exact hf_eval⟩
  have hu_bot : let _ := σ_bot.toAlgebra; ¬ IsAlgebraic (⊥ : Subfield K) u := by
    intro _; rintro ⟨f, hf0, hf_eval⟩
    exact hu ⟨f.map bot_iso.toRingHom, (Polynomial.map_ne_zero_iff bot_iso.injective).mpr hf0,
      by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hf_eval⟩
  obtain ⟨σ₁, -, hσ₁_α⟩ := extend_ringHom_transcendental (⊥ : Subfield K) α hα_bot σ_bot u hu_bot
  exact exists_nonarchimedean_from_base (Subfield.closure (insert α ((⊥ : Subfield K) : Set K)))
    (Subfield.subset_closure (Set.mem_insert α _)) σ₁ (by rwa [hσ₁_α])

private lemma exists_padic_transcendental_lt_one :
    ∃ u : ℚ_[2], ¬ IsAlgebraic ℚ u ∧ TauCeti.normalizedAbsoluteValue ℚ_[2] u < 1 := by
  have _ : Uncountable ℚ_[2] := uncountable_of_isNonarchimedeanLocalField ℚ_[2]
  obtain ⟨u₀, hu₀⟩ := exists_not_isAlgebraic_of_uncountable (algebraMap ℚ ℚ_[2])
  have hu₀' : ¬ IsAlgebraic ℚ u₀ := by convert hu₀; exact Subsingleton.elim _ _
  rcases lt_trichotomy (TauCeti.normalizedAbsoluteValue ℚ_[2] u₀) 1 with hlt | heq | hgt
  · exact ⟨u₀, hu₀', hlt⟩
  · refine ⟨(2 : ℚ_[2]) * u₀, fun h2u ↦ hu₀' ?_, ?_⟩
    · have hhalf : IsAlgebraic ℚ ((2 : ℚ_[2])⁻¹) := by
        simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℚ_[2]) (2 : ℚ)⁻¹
      have hmul : IsAlgebraic ℚ ((2 : ℚ_[2])⁻¹ * ((2 : ℚ_[2]) * u₀)) :=
        (hhalf.isIntegral.mul h2u.isIntegral).isAlgebraic
      rwa [show (2 : ℚ_[2])⁻¹ * ((2 : ℚ_[2]) * u₀) = u₀ by rw [← mul_assoc]; norm_num] at hmul
    · rw [map_mul, heq, mul_one]
      have hres : TauCeti.residueChar ℚ_[2] = 2 := (TauCeti.mixed_char_realization_padic 2).2.2.1
      simpa [hres] using TauCeti.normalizedAbsoluteValue_residueChar_lt_one ℚ_[2]
  · refine ⟨u₀⁻¹, fun hinv ↦ hu₀' (by simpa [inv_inv] using hinv.inv), ?_⟩
    rw [TauCeti.normalizedAbsoluteValue_lt_one_iff, map_inv₀]
    have hnot_le : ¬ valuation ℚ_[2] u₀ ≤ 1 := by
      rw [← Valuation.mem_integer_iff, TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one]
      exact not_le.mpr hgt
    exact inv_lt_one_of_one_lt₀ (lt_of_not_ge hnot_le)

private lemma not_isAlgebraic_laurentSeries_X (p : ℕ) [Fact p.Prime] :
    ¬ IsAlgebraic (ZMod p) (HahnSeries.single (1 : ℤ) (1 : ZMod p) : (ZMod p)⸨X⸩) := by
  rintro ⟨f, hf0, hf_eval⟩
  let g : Polynomial (ZMod p) →+* (ZMod p)⸨X⸩ :=
    (HahnSeries.ofPowerSeries ℤ (ZMod p)).comp Polynomial.coeToPowerSeries.ringHom
  have hcomp :
      (Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : ZMod p) : (ZMod p)⸨X⸩)).toRingHom = g := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C, g,
        RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
        HahnSeries.ofPowerSeries_C]
      exact DFunLike.congr_fun
        (Subsingleton.elim (algebraMap (ZMod p) ((ZMod p)⸨X⸩)) (HahnSeries.C (Γ := ℤ))) a
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X, g,
        RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
        HahnSeries.ofPowerSeries_X]
  have hgf : g f = 0 := by rw [← hcomp]; exact hf_eval
  apply hf0; ext n
  have hcoeff : (g f).coeff (n : ℤ) = 0 := by rw [hgf, HahnSeries.coeff_zero]
  change ((f : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩).coeff (n : ℤ) = 0 at hcoeff
  rw [PowerSeries.coeff_coe] at hcoeff
  simpa [Int.natAbs_natCast, Polynomial.coeff_coe] using hcoeff

private lemma normalizedAbsoluteValue_laurentSeries_X_lt_one (p : ℕ) [Fact p.Prime] :
    TauCeti.normalizedAbsoluteValue ((ZMod p)⸨X⸩)
      (HahnSeries.single (1 : ℤ) (1 : ZMod p) : (ZMod p)⸨X⸩) < 1 := by
  rw [TauCeti.normalizedAbsoluteValue_lt_one_iff]
  have hequiv := ValuativeRel.isEquiv (valuation ((ZMod p)⸨X⸩))
    (Valued.v : Valuation ((ZMod p)⸨X⸩) ℤᵐ⁰)
  rw [hequiv.lt_one_iff_lt_one, ← PowerSeries.coe_X]
  have hval := _root_.LaurentSeries.valuation_X_pow (ZMod p) 1
  rw [pow_one] at hval; rw [hval]
  exact WithZero.exp_lt_exp.mpr (by norm_num)

private lemma exists_nonarchimedean_charZero_transcendental
    {K : Type u} [Field K] [Field.FG K] [CharZero K] {α : K} (hα : ¬ IsAlgebraic ℚ α) :
    ∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k)
      (_ : IsNonarchimedeanLocalField k) (σ : K →+* k),
      TauCeti.normalizedAbsoluteValue k (σ α) < 1 := by
  obtain ⟨u, hu_trans, hu_lt⟩ := exists_padic_transcendental_lt_one
  have hrange : (Rat.castHom K).fieldRange = (⊥ : Subfield K) :=
    le_antisymm (by rintro _ ⟨q, rfl⟩; exact SubfieldClass.ratCast_mem (⊥ : Subfield K) q) bot_le
  let rat_to_bot : ℚ ≃+* (⊥ : Subfield K) :=
    (RingEquiv.ofBijective (Rat.castHom K).rangeRestrict
      ⟨fun _ _ h ↦ Rat.cast_injective (congrArg Subtype.val h),
        fun ⟨_, q, hq⟩ ↦ ⟨q, Subtype.ext hq⟩⟩).trans (RingEquiv.subfieldCongr hrange)
  have hcomp_K : (algebraMap ℚ K).comp rat_to_bot.symm.toRingHom = (⊥ : Subfield K).subtype := by
    ext x; exact congrArg Subtype.val (rat_to_bot.apply_symm_apply x)
  exact exists_nonarchimedean_transcendental_of_bot_iso rat_to_bot.symm hcomp_K hα hu_trans hu_lt

private lemma exists_nonarchimedean_charP_transcendental
    {K : Type u} [Field K] [Field.FG K] {p : ℕ} [CharP K p] (hp : p.Prime) {α : K}
    (hα : let _ := ZMod.algebra K p; ¬ IsAlgebraic (ZMod p) α) :
    ∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k)
      (_ : IsNonarchimedeanLocalField k) (σ : K →+* k),
      TauCeti.normalizedAbsoluteValue k (σ α) < 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have hrange : (ZMod.castHom dvd_rfl K).fieldRange = (⊥ : Subfield K) :=
    le_antisymm (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
      rw [map_natCast]; exact natCast_mem ⊥ n) bot_le
  let zmod_to_bot : ZMod p ≃+* (⊥ : Subfield K) :=
    (RingEquiv.ofBijective (ZMod.castHom dvd_rfl K).rangeRestrict
      ⟨fun _ _ h ↦ (ZMod.castHom dvd_rfl K).injective (congrArg Subtype.val h),
        fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩).trans (RingEquiv.subfieldCongr hrange)
  have hcomp_K : (algebraMap (ZMod p) K).comp zmod_to_bot.symm.toRingHom =
      (⊥ : Subfield K).subtype := by
    ext x; exact congrArg Subtype.val (zmod_to_bot.apply_symm_apply x)
  exact exists_nonarchimedean_transcendental_of_bot_iso zmod_to_bot.symm hcomp_K hα
    (not_isAlgebraic_laurentSeries_X p) (normalizedAbsoluteValue_laurentSeries_X_lt_one p)

private lemma exists_nonarchimedean_charZero_algebraic
    {K : Type u} [Field K] [Field.FG K] [CharZero K] {α : K} (hα : α ≠ 0)
    (halg : IsAlgebraic ℚ α) (hnot : ¬ IsIntegral ℤ α⁻¹) :
    ∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k)
      (_ : IsNonarchimedeanLocalField k) (σ : K →+* k),
      TauCeti.normalizedAbsoluteValue k (σ α) < 1 := by
  have hα_int : IsIntegral ℚ α := halg.isIntegral
  have _ : Fact (Irreducible (minpoly ℚ α)) := ⟨minpoly.irreducible hα_int⟩
  let E₀ : Type := AdjoinRoot (minpoly ℚ α)
  have _ : FiniteDimensional ℚ E₀ := (AdjoinRoot.powerBasis (minpoly.ne_zero hα_int)).finite
  have _ : NumberField E₀ := ⟨⟩
  let e_iso : E₀ ≃ₐ[ℚ] IntermediateField.adjoin ℚ ({α} : Set K) :=
    IntermediateField.adjoinRootEquivAdjoin ℚ hα_int
  let a : E₀ := AdjoinRoot.root (minpoly ℚ α)
  have ha_map : (e_iso a : K) = α :=
    congrArg Subtype.val (IntermediateField.adjoinRootEquivAdjoin_apply_root ℚ hα_int)
  have ha_ne : a ≠ 0 := fun h ↦ hα (by rw [← ha_map, h, map_zero, ZeroMemClass.coe_zero])
  have ha_not_int : ¬ IsIntegral ℤ a⁻¹ := fun hint ↦ by
    let emb : E₀ →+* K := (IntermediateField.adjoin ℚ ({α} : Set K)).val.toRingHom.comp
      e_iso.toRingHom
    have hmap : IsIntegral ℤ (emb a⁻¹) := hint.map emb.toIntAlgHom
    exact hnot (by simpa [emb, ha_map] using hmap)
  have hex_v : ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 E₀),
      ¬ (v.valuation E₀ a⁻¹ ≤ 1) := by
    by_contra hall; push Not at hall
    have hmem : a⁻¹ ∈ (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 E₀))).integer E₀ :=
      (Set.mem_integer_iff E₀ ∅ (x := a⁻¹)).mpr fun v _ ↦ hall v
    obtain ⟨b, hb⟩ := (Set.mem_integer_empty_iff (K := E₀)).mp hmem
    have hb_int : IsIntegral ℤ (algebraMap (𝓞 E₀) E₀ b) := b.2
    rw [hb] at hb_int
    exact ha_not_int hb_int
  obtain ⟨v, hv⟩ := hex_v
  have hv_lt : v.valuation E₀ a < 1 := by
    have hv_gt : 1 < (v.valuation E₀ a)⁻¹ := by simpa [map_inv₀] using lt_of_not_ge hv
    have hva0 : v.valuation E₀ a ≠ 0 := by simpa using ha_ne
    rwa [one_lt_inv₀ (zero_lt_iff.mpr hva0)] at hv_gt
  have _ : Finite (𝓞 E₀ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let k₀ : Type := v.adicCompletion E₀
  let E : Subfield K := (IntermediateField.adjoin ℚ ({α} : Set K)).toSubfield
  have hαE : α ∈ E := IntermediateField.subset_adjoin ℚ ({α} : Set K) rfl
  let σ₀ : E →+* k₀ := (algebraMap E₀ k₀).comp e_iso.symm.toRingHom
  have hσ₀_α : σ₀ ⟨α, hαE⟩ = algebraMap E₀ k₀ a := by
    change algebraMap E₀ k₀ (e_iso.symm ⟨α, hαE⟩) = algebraMap E₀ k₀ a
    congr 1; apply e_iso.injective
    rw [e_iso.apply_symm_apply]; exact Subtype.ext ha_map.symm
  have hlt : TauCeti.normalizedAbsoluteValue k₀ (σ₀ ⟨α, hαE⟩) < 1 := by
    rw [hσ₀_α, TauCeti.normalizedAbsoluteValue_lt_one_iff]
    have hequiv := ValuativeRel.isEquiv (valuation k₀) (Valued.v : Valuation k₀ ℤᵐ⁰)
    rw [hequiv.lt_one_iff_lt_one, IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion,
      Function.comp_apply, IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      Algebra.algebraMap_self_apply]
    exact hv_lt
  exact exists_nonarchimedean_from_base E hαE σ₀ hlt

/-- **Tits's embedding theorem (nonarchimedean branch, strict contraction form)**: for every
finitely generated field `K` and every nonzero `α ∈ K` such that `α⁻¹` is not integral over `ℤ`,
there exist a nonarchimedean local field `k` and a field embedding `σ : K →+* k` with
`TauCeti.normalizedAbsoluteValue k (σ α) < 1`. -/
theorem exists_nonarchimedeanLocalField_embedding_norm_lt_one
    {K : Type u} [Field K] [Field.FG K] {α : K} (hα : α ≠ 0) (hnot : ¬ IsIntegral ℤ α⁻¹) :
    ∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k)
      (_ : IsNonarchimedeanLocalField k) (σ : K →+* k),
      TauCeti.normalizedAbsoluteValue k (σ α) < 1 := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hprime | rfl
  · let _ : Fact p.Prime := ⟨hprime⟩
    let _ : Algebra (ZMod p) K := ZMod.algebra K p
    by_cases halg : IsAlgebraic (ZMod p) α
    · exfalso
      have hinv : IsIntegral (ZMod p) α⁻¹ := halg.inv.isIntegral
      exact hnot ((isIntegral_int_iff_isIntegral_zmod α⁻¹).mpr hinv)
    · exact exists_nonarchimedean_charP_transcendental hprime halg
  · have _ : CharZero K := CharP.charP_to_charZero K
    by_cases halg : IsAlgebraic ℚ α
    · exact exists_nonarchimedean_charZero_algebraic hα halg hnot
    · exact exists_nonarchimedean_charZero_transcendental halg

/-- **Tits's embedding theorem (nonarchimedean branch)**: for every finitely generated field `K`
and every nonzero `α ∈ K` such that `α⁻¹` is not integral over `ℤ`, there exist a nonarchimedean
local field `k` and a field embedding `σ : K →+* k` with
`TauCeti.normalizedAbsoluteValue k (σ α) ≠ 1`. -/
theorem exists_nonarchimedeanLocalField_embedding_norm_ne_one
    {K : Type u} [Field K] [Field.FG K] {α : K} (hα : α ≠ 0) (hnot : ¬ IsIntegral ℤ α⁻¹) :
    ∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k)
      (_ : IsNonarchimedeanLocalField k) (σ : K →+* k),
      TauCeti.normalizedAbsoluteValue k (σ α) ≠ 1 := by
  obtain ⟨k, _, _, _, _, σ, hlt⟩ := exists_nonarchimedeanLocalField_embedding_norm_lt_one hα hnot
  exact ⟨k, inferInstance, inferInstance, inferInstance, inferInstance, σ, hlt.ne⟩

end NonarchimedeanTits

/-! ### 4. Tits's embedding theorem — archimedean part -/

section ArchimedeanTits

/-- **Tits's embedding theorem (archimedean branch)**: for every finitely generated field `K` and
every nonzero `ℤ`-integral element `α ∈ K` not of finite multiplicative order, there exists a
complex embedding `σ : K →+* ℂ` with `1 < ‖σ α‖`. -/
theorem exists_archimedeanLocalField_embedding_norm_ne_one
    {K : Type u} [Field K] [Field.FG K] {α : K} (hα : α ≠ 0) (hint : IsIntegral ℤ α)
    (hfin : ¬ IsOfFinOrder α) :
    ∃ σ : K →+* ℂ, 1 < ‖σ α‖ := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hprime | rfl
  · exact absurd (isOfFinOrder_of_isIntegral_int_of_charP hprime hα hint) hfin
  · have _ : CharZero K := CharP.charP_to_charZero K
    have hα_int : IsIntegral ℚ α := hint.tower_top (A := ℚ)
    have hα_alg : IsAlgebraic ℚ α := hα_int.isAlgebraic
    have hge : 1 ≤ TauCeti.house α := TauCeti.one_le_house hint hα
    have hne : TauCeti.house α ≠ 1 := fun h1 ↦
      hfin (isOfFinOrder_iff_pow_eq_one.mpr ((TauCeti.house_eq_one_iff hint).mp h1))
    have hgt : 1 < TauCeti.house α := lt_of_le_of_ne hge hne.symm
    obtain ⟨z, hz_mem, hz_norm⟩ := TauCeti.exists_mem_rootSet_norm_eq_house hα_alg
    have hz_root : (minpoly ℚ α).eval₂ (algebraMap ℚ ℂ) z = 0 := by
      have h := (Polynomial.mem_rootSet.mp hz_mem).2
      simpa [Polynomial.aeval_def] using h
    let E : Subfield K := (IntermediateField.adjoin ℚ ({α} : Set K)).toSubfield
    have hαE : α ∈ E := IntermediateField.subset_adjoin ℚ ({α} : Set K) rfl
    let e_iso : AdjoinRoot (minpoly ℚ α) ≃ₐ[ℚ] IntermediateField.adjoin ℚ ({α} : Set K) :=
      IntermediateField.adjoinRootEquivAdjoin ℚ hα_int
    let σ₀ : E →+* ℂ :=
      (AdjoinRoot.lift (algebraMap ℚ ℂ) z hz_root).comp e_iso.symm.toRingHom
    have _ : Countable K := Field.FG.countable K
    have _ : Countable E := Subtype.countable
    obtain ⟨S, hS⟩ := (Field.fg_iff K).mp ‹Field.FG K›
    have hgen : Subfield.closure ((E : Set K) ∪ (S : Set K)) = ⊤ :=
      top_unique (hS ▸ Subfield.closure_mono Set.subset_union_right)
    obtain ⟨σ, hσ⟩ := exists_complex_ringHom_of_fg E S hgen σ₀
    refine ⟨σ, ?_⟩
    have hσα : σ α = z := by
      have h1 : σ α = σ₀ ⟨α, hαE⟩ := hσ ⟨α, hαE⟩
      have h2 : e_iso.symm ⟨α, hαE⟩ = AdjoinRoot.root (minpoly ℚ α) := by
        apply e_iso.injective
        rw [e_iso.apply_symm_apply]
        exact (IntermediateField.adjoinRootEquivAdjoin_apply_root ℚ hα_int).symm
      rw [h1]
      change AdjoinRoot.lift (algebraMap ℚ ℂ) z hz_root (e_iso.symm ⟨α, hαE⟩) = z
      rw [h2, AdjoinRoot.lift_root]
    rw [hσα, hz_norm]
    exact hgt

end ArchimedeanTits

/-! ### 5. Unified local-field and normed-field corollaries and concrete witnesses -/

section UnifiedAndWitnesses

/-- **Tits's local-field embedding theorem**: for every finitely generated field `K` and every
nonzero element `α ∈ K` not of finite multiplicative order, either there is a complex embedding
`σ : K →+* ℂ` with `1 < ‖σ α‖`, or there exist a nonarchimedean local field `k` and a field
embedding `σ : K →+* k` with `TauCeti.normalizedAbsoluteValue k (σ α) ≠ 1`. -/
theorem exists_localField_embedding_norm_ne_one
    {K : Type u} [Field K] [Field.FG K] {α : K} (hα : α ≠ 0) (hfin : ¬ IsOfFinOrder α) :
    (∃ σ : K →+* ℂ, 1 < ‖σ α‖) ∨
      (∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k)
        (_ : IsNonarchimedeanLocalField k) (σ : K →+* k),
        TauCeti.normalizedAbsoluteValue k (σ α) ≠ 1) := by
  by_cases hint : IsIntegral ℤ α
  · exact Or.inl (exists_archimedeanLocalField_embedding_norm_ne_one hα hint hfin)
  · refine Or.inr ?_
    obtain ⟨k, _, _, _, _, σ, hne⟩ :=
      exists_nonarchimedeanLocalField_embedding_norm_ne_one (inv_ne_zero hα) (by rwa [inv_inv])
    refine ⟨k, inferInstance, inferInstance, inferInstance, inferInstance, σ, fun h1 ↦ hne ?_⟩
    rw [map_inv₀, map_inv₀, h1, inv_one]

/-- **Normed-field form of Tits's embedding theorem**: for every finitely generated field `K` and
every nonzero element `α ∈ K` not of finite multiplicative order, there exist a normed field `k`
and a field embedding `σ : K →+* k` with `‖σ α‖ ≠ 1`. -/
theorem exists_normedField_embedding_norm_ne_one
    {K : Type u} [Field K] [Field.FG K] {α : K} (hα : α ≠ 0) (hfin : ¬ IsOfFinOrder α) :
    ∃ (k : Type) (_ : NormedField k) (σ : K →+* k), ‖σ α‖ ≠ 1 := by
  rcases exists_localField_embedding_norm_ne_one hα hfin with
    ⟨σ, hgt⟩ | ⟨k, _, _, _, _, σ, hne⟩
  · exact ⟨ℂ, inferInstance, σ, hgt.ne'⟩
  · let _ : NormedField k := TauCeti.normalizedNormedField k
    refine ⟨k, inferInstance, σ, fun h1 ↦ hne ?_⟩
    rw [TauCeti.normalizedNormedField_norm_def] at h1
    exact_mod_cast h1

/-- Concrete witness on `ℚ` at `α = 2`: `2` admits both an archimedean embedding `ℚ →+* ℂ` with
`1 < ‖σ 2‖` and a nonarchimedean local-field embedding with `|σ 2|_k < 1`. -/
theorem tits_witness_rat_two :
    (∃ σ : ℚ →+* ℂ, 1 < ‖σ 2‖) ∧
      (∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k)
        (_ : IsNonarchimedeanLocalField k) (σ : ℚ →+* k),
        TauCeti.normalizedAbsoluteValue k (σ 2) < 1) := by
  have h2_ne : (2 : ℚ) ≠ 0 := by norm_num
  have h2_not_fin : ¬ IsOfFinOrder (2 : ℚ) := fun h ↦ by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    linarith [one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hn.ne']
  have h2inv_not_int : ¬ IsIntegral ℤ ((2 : ℚ)⁻¹) := fun h ↦ by
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    have h2m : (2 : ℤ) * m = 1 := Int.cast_injective (α := ℚ) (by
      rw [eq_intCast] at hm; push_cast; rw [hm]; norm_num)
    omega
  exact ⟨exists_archimedeanLocalField_embedding_norm_ne_one h2_ne (isIntegral_intCast (n := 2))
    h2_not_fin, exists_nonarchimedeanLocalField_embedding_norm_lt_one h2_ne h2inv_not_int⟩

private lemma monic_quadratic_int (a b : ℤ) :
    (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℤ).Monic := by
  have hdeg_lin : (Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℤ).degree <
      (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le a) (by norm_num))
        (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)))
  rw [add_assoc]
  exact (Polynomial.monic_X_pow 2).add_of_left hdeg_lin

private lemma irreducible_X_sq_sub_two_rat :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) := by
  set p : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2
  have hdeg : p.degree = (2 : ℕ) := by
    have hlt : (Polynomial.C (2 : ℚ)).degree < (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
      rw [Polynomial.degree_X_pow]; exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
  have hnat_deg : p.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hp0 : p ≠ 0 := Polynomial.ne_zero_of_degree_gt (by rw [hdeg]; norm_num :
    (0 : WithBot ℕ) < p.degree)
  refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega)
    (by omega)).mpr (Multiset.eq_zero_iff_forall_notMem.mpr fun q hq ↦ ?_)
  have hroot : p.IsRoot q := (Polynomial.mem_roots hp0).mp hq
  have hsq : q ^ 2 = 2 := by
    simpa only [p, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using hroot
  have hnum : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    rw [← Rat.mul_den_eq_num, mul_pow, hsq]
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have h1 : (q.num.natAbs : ℤ) ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]; exact_mod_cast hnum
    exact_mod_cast h1
  obtain ⟨k, hk⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨q.den ^ 2, hnat⟩
  have h2_den : 2 ∣ q.den := Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, by
    have hpow : 2 * q.den ^ 2 = 2 * (2 * k ^ 2) := by
      calc 2 * q.den ^ 2 = q.num.natAbs ^ 2 := hnat.symm
        _ = (2 * k) ^ 2 := by rw [hk]
        _ = 2 * (2 * k ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hpow⟩
  have h2_dvd_one : 2 ∣ 1 := q.reduced ▸ Nat.dvd_gcd ⟨k, hk⟩ h2_den
  omega

/-- Purely archimedean concrete witness on `ℚ(√2) = AdjoinRoot (X^2 - 2 : ℚ[X])` at
`α = 1 + √2`: `X^2 - 2` is irreducible over `ℚ`, `α` is an algebraic unit (`IsIntegral ℤ α` and
`IsIntegral ℤ α⁻¹`) of infinite order, admits a complex embedding `σ` with `1 < ‖σ α‖`, and has
normalized absolute value `1` under every nonarchimedean local-field embedding. -/
theorem tits_witness_adjoinRoot_one_add_sqrt_two :
    let p : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2
    ∃ (_ : Fact (Irreducible p)),
      let α : AdjoinRoot p := 1 + AdjoinRoot.root p
      IsIntegral ℤ α ∧ IsIntegral ℤ α⁻¹ ∧ ¬ IsOfFinOrder α ∧
        (∃ σ : AdjoinRoot p →+* ℂ, 1 < ‖σ α‖) ∧
        (∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
          [IsNonarchimedeanLocalField k] (τ : AdjoinRoot p →+* k),
          TauCeti.normalizedAbsoluteValue k (τ α) = 1) := by
  intro p
  refine ⟨⟨irreducible_X_sq_sub_two_rat⟩, ?_⟩
  let _ : Fact (Irreducible p) := ⟨irreducible_X_sq_sub_two_rat⟩
  let α : AdjoinRoot p := 1 + AdjoinRoot.root p
  have _ : FiniteDimensional ℚ (AdjoinRoot p) :=
    (AdjoinRoot.powerBasis irreducible_X_sq_sub_two_rat.ne_zero).finite
  have _ : NumberField (AdjoinRoot p) := ⟨⟩
  have _ : Field.FG (AdjoinRoot p) := Field.FG.of_numberField (AdjoinRoot p)
  have hrt_sq : (AdjoinRoot.root p) ^ 2 = 2 := by
    have h := AdjoinRoot.eval₂_root p
    simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, sub_eq_zero] at h
    simpa using h
  have hα_eq : α ^ 2 - 2 * α - 1 = 0 := by dsimp only [α]; linear_combination hrt_sq
  have hα_ne : α ≠ 0 := fun h0 ↦ by rw [h0] at hα_eq; norm_num at hα_eq
  have hα_int : IsIntegral ℤ α := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C (-2) * Polynomial.X + Polynomial.C (-1),
      monic_quadratic_int (-2) (-1), ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C]
    simp only [map_neg, map_ofNat, map_one]; linear_combination hα_eq
  have hα_inv_eq : α⁻¹ = AdjoinRoot.root p - 1 :=
    inv_eq_of_mul_eq_one_right (by dsimp only [α]; linear_combination hrt_sq)
  have hα_inv_int : IsIntegral ℤ α⁻¹ := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C (-1),
      monic_quadratic_int 2 (-1), ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, hα_inv_eq]
    simp only [map_neg, map_ofNat, map_one]; linear_combination hrt_sq
  have hα_not_fin : ¬ IsOfFinOrder α := fun hfin ↦ by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    let φ : AdjoinRoot p →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) (Real.sqrt 2)
      (by simp [p, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
    have hgt1 : (1 : ℝ) < φ α := by
      simp only [α, φ, map_add, map_one, AdjoinRoot.lift_root]
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    have hpow_eq : (φ α) ^ n = 1 := by rw [← map_pow, hpow, map_one]
    linarith [one_lt_pow₀ hgt1 hn.ne']
  refine ⟨hα_int, hα_inv_int, hα_not_fin,
    exists_archimedeanLocalField_embedding_norm_ne_one hα_ne hα_int hα_not_fin, ?_⟩
  intro k _ _ _ _ τ
  rw [TauCeti.normalizedAbsoluteValue_eq_one_iff]
  have hle : ∀ y : k, IsIntegral ℤ y → valuation k y ≤ 1 := fun y ⟨f, hf_monic, hf_eval⟩ ↦ by
    refine (valuation k).le_one_of_root_monic (hf_monic.map (Int.castRingHom k)) (fun i _ ↦ ?_) ?_
    · rw [Polynomial.coeff_map, Int.coe_castRingHom]
      exact (Valuation.mem_integer_iff (valuation k) _).mp (intCast_mem 𝒪[k] (f.coeff i))
    · rwa [Polynomial.eval_map]
  have h1 : valuation k (τ α) ≤ 1 := hle (τ α) (hα_int.map τ.toIntAlgHom)
  have h2 : valuation k (τ α⁻¹) ≤ 1 := hle (τ α⁻¹) (hα_inv_int.map τ.toIntAlgHom)
  rw [map_inv₀, map_inv₀] at h2
  have hτ_ne : valuation k (τ α) ≠ 0 := by simpa using (map_ne_zero τ).mpr hα_ne
  rw [inv_le_one₀ (zero_lt_iff.mpr hτ_ne)] at h2
  exact le_antisymm h1 h2

/-- Purely nonarchimedean equal-characteristic concrete witness on `RatFunc (ZMod 2)` at
`α = RatFunc.X`: `RatFunc (ZMod 2)` is finitely generated, admits a nonarchimedean local-field
embedding `σ` with `|σ X|_k < 1`, and admits no ring homomorphism into `ℂ`. -/
theorem tits_witness_ratFunc_zmod_two :
    Field.FG (RatFunc (ZMod 2)) ∧
      (∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k)
        (_ : IsNonarchimedeanLocalField k) (σ : RatFunc (ZMod 2) →+* k),
        TauCeti.normalizedAbsoluteValue k (σ RatFunc.X) < 1) ∧
      IsEmpty (RatFunc (ZMod 2) →+* ℂ) := by
  have _ : Field.FG (ZMod 2) := Field.FG.of_finite (ZMod 2)
  have _ : Field.FG (RatFunc (ZMod 2)) := field_fg_ratFunc (ZMod 2)
  have hX_ne : (RatFunc.X : RatFunc (ZMod 2)) ≠ 0 := RatFunc.X_ne_zero
  have hnot_zmod : ¬ IsIntegral (ZMod 2) ((RatFunc.X : RatFunc (ZMod 2))⁻¹) := by
    rintro ⟨f, hf_monic, hf_eval⟩
    let _ : Invertible (RatFunc.X : RatFunc (ZMod 2))⁻¹ := invertibleOfNonzero (inv_ne_zero hX_ne)
    have hrev_eval : f.reverse.eval₂ (algebraMap (ZMod 2) (RatFunc (ZMod 2))) RatFunc.X = 0 := by
      have h := (Polynomial.eval₂_reverse_eq_zero_iff _ _ f).mpr hf_eval
      rwa [invOf_eq_inv, inv_inv] at h
    have hcomp : Polynomial.eval₂RingHom (algebraMap (ZMod 2) (RatFunc (ZMod 2)))
        (RatFunc.X : RatFunc (ZMod 2)) = algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rw [← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply (ZMod 2) (Polynomial (ZMod 2)) (RatFunc (ZMod 2))]
      · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        exact RatFunc.algebraMap_X.symm
    have hrev0 : f.reverse = 0 := IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
      (by rw [← hcomp]; exact hrev_eval.trans (map_zero _).symm)
    have hcoeff0 : f.reverse.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_reverse]; exact hf_monic.leadingCoeff
    rw [hrev0, Polynomial.coeff_zero] at hcoeff0
    exact zero_ne_one hcoeff0
  have hnot_int : ¬ @IsIntegral ℤ (RatFunc (ZMod 2)) _ _ (Ring.toIntAlgebra _)
      ((RatFunc.X : RatFunc (ZMod 2))⁻¹) :=
    (isIntegral_int_iff_isIntegral_zmod (K := RatFunc (ZMod 2)) (p := 2) _).not.mpr hnot_zmod
  refine ⟨inferInstance, exists_nonarchimedeanLocalField_embedding_norm_lt_one hX_ne hnot_int,
    ⟨fun φ ↦ ?_⟩⟩
  have hchar : (2 : RatFunc (ZMod 2)) = 0 := by
    have _ : CharP (RatFunc (ZMod 2)) 2 :=
      charP_of_injective_ringHom (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2
    exact CharP.cast_eq_zero (RatFunc (ZMod 2)) 2
  have h2 : (2 : ℂ) = 0 := by simpa only [map_ofNat, map_zero] using congrArg φ hchar
  norm_num at h2

/-- Sharpness of `¬ IsOfFinOrder α`: on `ℚ`, the root of unity `α = -1` is nonzero with
`IsOfFinOrder (-1 : ℚ)`, and every normed-field or nonarchimedean local-field embedding preserves
its unit norm. -/
theorem tits_sharpness_rat_neg_one :
    ((-1 : ℚ) ≠ 0) ∧ IsOfFinOrder (-1 : ℚ) ∧
      (∀ (k : Type*) [NormedField k] (σ : ℚ →+* k), ‖σ (-1)‖ = 1) ∧
      (∀ (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k]
        [IsNonarchimedeanLocalField k] (σ : ℚ →+* k),
        TauCeti.normalizedAbsoluteValue k (σ (-1)) = 1) := by
  refine ⟨by norm_num, isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by norm_num⟩, ?_, ?_⟩
  · intro k _ σ; rw [map_neg, map_one, norm_neg, norm_one]
  · intro k _ _ _ _ σ
    rw [map_neg, map_one, TauCeti.normalizedAbsoluteValue_eq_one_iff, Valuation.map_neg, map_one]

end UnifiedAndWitnesses

end PaperLib.Field
