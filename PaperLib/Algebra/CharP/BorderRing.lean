module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Valuation-Like Border Rings, Characteristic Preservation, and Specialization Semicontinuity

This module develops abstract valuation-like border rings over an arbitrary base field `K`,
together with their canonical instances and specialization-dimension theorems:

1. **Abstract border rings (`PaperLib.BorderRing`)**: a field extension `F / K` equipped with a
   `K`-subalgebra `O ⊆ F` of regular elements and a `K`-algebra specialization homomorphism
   `ev₀ : O →ₐ[K] K` satisfying the valuation dichotomy (`∀ x : F, x ∈ O ∨ x⁻¹ ∈ O`) and the
   unit-lifting property (`ev₀ x ≠ 0 → (x : F)⁻¹ ∈ O`).
2. **Characteristic preservation and subspace specialization**: `CharP K p ↔ CharP B.F p`,
   `ringChar B.F = ringChar K`, coordinatewise specialization `specializeVec`, rescaling of nonzero
   finite tuples into `B.O` with nonzero specialization, lifting of linear independence from `K` to
   `B.F`, and lower semicontinuity / exact preservation of linear-subspace `finrank` under
   specialization (`finrank_span_spec_le`, `finrank_specializeSubmodule_eq`).
3. **Canonical border-ring instances**: the exact border (`exactBorderRing K`, `F = K`), the
   rational-function border (`ratFuncBorderRing K`, `F = RatFunc K`, `O = {f | f.denom(0) ≠ 0}`),
   and the formal Laurent-series border (`laurentSeriesBorderRing K`, `F = LaurentSeries K`,
   `O = K[[ε]]`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.BorderRing`: abstract valuation-like border ring over a base field `K`.
* `PaperLib.BorderRing.specializeVec`: coordinatewise specialization map `(ι → B.O) →ₗ[K] (ι → K)`.
* `PaperLib.BorderRing.specializeSubmodule`: specialization of an `F`-subspace `W ⊆ B.F^ι` to a
  `K`-subspace of `K^ι`.
* `PaperLib.BorderRing.exactBorderRing`: trivial exact border ring on `K`.
* `PaperLib.BorderRing.ratFuncRegularSubalgebra`, `PaperLib.BorderRing.ratFuncEvZero`,
  `PaperLib.BorderRing.ratFuncBorderRing`: rational-function border ring over `K`.
* `PaperLib.BorderRing.laurentRegularSubalgebra`, `PaperLib.BorderRing.laurentEvZero`,
  `PaperLib.BorderRing.laurentSeriesBorderRing`: formal Laurent-series border ring over `K`.

## Main results

* `PaperLib.BorderRing.charP_iff`, `PaperLib.BorderRing.ringChar_eq`: characteristic preservation
  between `K` and `B.F`.
* `PaperLib.BorderRing.exists_rescale_regular_ne_zero`: valuation-like rescaling of nonzero finite
  tuples into `B.O` with nonzero specialization.
* `PaperLib.BorderRing.linearIndependent_lift_of_spec`: lifting `K`-linear independence of
  specialized regular vectors to `B.F`-linear independence.
* `PaperLib.BorderRing.finrank_span_spec_le`, `PaperLib.BorderRing.finrank_specializeSubmodule_le`,
  `PaperLib.BorderRing.finrank_specializeSubmodule_eq`: lower semicontinuity of span dimension and
  exact dimension preservation for subspace specialization.

## References

* David Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics, vol. 150, Springer-Verlag, New York, 1995, DOI `10.1007/978-1-4612-5350-1`,
  ISBN `978-0-387-94268-1`.
* Serge Lang, *Algebra*, Graduate Texts in Mathematics, vol. 211, Springer-Verlag, New York, 2002,
  DOI `10.1007/978-1-4613-0041-0`.
* Peter Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*, Algorithms and
  Computation in Mathematics, vol. 7, Springer-Verlag, Berlin, 2000,
  DOI `10.1007/978-3-662-04179-6`.

## Tags

border ring, valuation ring, specialization, semicontinuity, characteristic p, rational functions,
Laurent series
-/

public section

namespace PaperLib

/-- An abstract valuation-like border ring over a base field `K`:
a field extension `F / K` equipped with a `K`-subalgebra `O ⊆ F` and a `K`-algebra
specialization homomorphism `ev₀ : O →ₐ[K] K` satisfying the valuation dichotomy
(`x ∈ O ∨ x⁻¹ ∈ O`) and the unit-lifting property (`ev₀ x ≠ 0 → x⁻¹ ∈ O`).
This uniformly covers exact (`F = K`), rational-function (`F = K(ε)`), and
Laurent-series (`F = K((ε))`) borders of arbitrary pole order. -/
structure BorderRing (K : Type*) [Field K] where
  /-- The ambient border field extending `K`. -/
  F : Type*
  [fieldF : Field F]
  [algF : Algebra K F]
  /-- The subalgebra of regular (pole-free) elements. -/
  O : Subalgebra K F
  /-- The specialization homomorphism at `0`. -/
  ev₀ : O →ₐ[K] K
  /-- Valuation dichotomy: every element of `F` or its inverse is regular. -/
  mem_or_inv_mem : ∀ x : F, x ∈ O ∨ x⁻¹ ∈ O
  /-- Elements with nonzero specialization are invertible in `O`. -/
  inv_mem_of_ev_ne_zero : ∀ x : O, ev₀ x ≠ 0 → (x : F)⁻¹ ∈ O

attribute [instance] BorderRing.fieldF BorderRing.algF

namespace BorderRing

section Basic

variable {K : Type*} [Field K] (B : BorderRing K)

/-- Characteristic preservation: the ambient border field `B.F` has the same characteristic
as the base field `K`. -/
theorem charP_iff (p : ℕ) : CharP K p ↔ CharP B.F p := by
  have hinj : Function.Injective (algebraMap K B.F) := RingHom.injective _
  constructor <;> intro h
  · exact ⟨fun n ↦ by
      rw [← map_natCast (algebraMap K B.F), ← map_zero (algebraMap K B.F),
        hinj.eq_iff, CharP.cast_eq_zero_iff K p n]⟩
  · exact ⟨fun n ↦ by
      rw [← hinj.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff B.F p n]⟩

/-- The ring characteristic of `B.F` equals that of `K`. -/
theorem ringChar_eq : ringChar B.F = ringChar K := by
  rw [ringChar.eq_iff, ← B.charP_iff]
  infer_instance

/-- Coordinatewise specialization of regular vectors `(ι → B.O) →ₗ[K] (ι → K)`. -/
@[expose]
def specializeVec (ι : Type*) : (ι → B.O) →ₗ[K] (ι → K) where
  toFun v i := B.ev₀ (v i)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

@[simp]
theorem specializeVec_apply {ι : Type*} (v : ι → B.O) (i : ι) :
    B.specializeVec ι v i = B.ev₀ (v i) := rfl

/-- Valuation-like rescaling: any nonzero finite tuple `v : ι → B.F` can be rescaled by a
nonzero scalar `c : B.F` so that every entry lies in `B.O` and at least one entry has
nonzero specialization under `ev₀`. -/
theorem exists_rescale_regular_ne_zero {ι : Type*} [Finite ι] {v : ι → B.F} (hv : v ≠ 0) :
    ∃ c : B.F, c ≠ 0 ∧ (∀ i, c * v i ∈ B.O) ∧
      ∃ i, ∃ hi : c * v i ∈ B.O, B.ev₀ ⟨c * v i, hi⟩ ≠ 0 := by
  have := Fintype.ofFinite ι
  classical
  have hne : ∃ i, v i ≠ 0 := by
    contrapose! hv
    ext i
    exact hv i
  let S : Finset ι := Finset.univ.filter (fun i ↦ v i ≠ 0)
  have hS_ne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hS_nz : ∀ i ∈ S, v i ≠ 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hmax : ∀ (s : Finset ι), s.Nonempty → (∀ i ∈ s, v i ≠ 0) →
      ∃ i₀ ∈ s, ∀ j ∈ s, (v i₀)⁻¹ * v j ∈ B.O := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro h
      exact absurd h Finset.not_nonempty_empty
    | insert a s ha ih =>
      intro _ hnz
      have ha_nz : v a ≠ 0 := hnz a (Finset.mem_insert_self a s)
      by_cases hs : s.Nonempty
      · obtain ⟨i₀, hi₀s, hi₀⟩ := ih hs (fun i hi ↦ hnz i (Finset.mem_insert_of_mem hi))
        have hi₀_nz : v i₀ ≠ 0 := hnz i₀ (Finset.mem_insert_of_mem hi₀s)
        rcases B.mem_or_inv_mem ((v i₀)⁻¹ * v a) with h | h
        · refine ⟨i₀, Finset.mem_insert_of_mem hi₀s, fun j hj ↦ ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact h
          · exact hi₀ j hjs
        · have h' : (v a)⁻¹ * v i₀ ∈ B.O := by
            simpa [mul_inv_rev, inv_inv] using h
          refine ⟨a, Finset.mem_insert_self a s, fun j hj ↦ ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · rw [inv_mul_cancel₀ ha_nz]
            exact B.O.one_mem
          · have heq : (v a)⁻¹ * v j = ((v a)⁻¹ * v i₀) * ((v i₀)⁻¹ * v j) := by
              field_simp [ha_nz, hi₀_nz]
            rw [heq]
            exact B.O.mul_mem h' (hi₀ j hjs)
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        refine ⟨a, Finset.mem_insert_self a ∅, fun j hj ↦ ?_⟩
        rw [Finset.mem_singleton.mp hj, inv_mul_cancel₀ ha_nz]
        exact B.O.one_mem
  obtain ⟨i₀, hi₀S, hi₀⟩ := hmax S hS_ne hS_nz
  have hi₀_nz : v i₀ ≠ 0 := hS_nz i₀ hi₀S
  have hmem : ∀ i, (v i₀)⁻¹ * v i ∈ B.O := by
    intro i
    by_cases hi : v i = 0
    · rw [hi, mul_zero]
      exact B.O.zero_mem
    · exact hi₀ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  refine ⟨(v i₀)⁻¹, inv_ne_zero hi₀_nz, hmem, i₀, hmem i₀, ?_⟩
  have h1 : (⟨(v i₀)⁻¹ * v i₀, hmem i₀⟩ : B.O) = 1 :=
    Subtype.ext (inv_mul_cancel₀ hi₀_nz)
  rw [h1, map_one]
  exact one_ne_zero

/-- Lifting linear independence from the special fiber `K` to the generic border field `B.F`. -/
theorem linearIndependent_lift_of_spec {ι α : Type*} [Finite α]
    (w : α → ι → B.O)
    (h : LinearIndependent K (fun a ↦ B.specializeVec ι (w a))) :
    LinearIndependent B.F (fun a i ↦ (w a i : B.F)) := by
  have := Fintype.ofFinite α
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  have hg0 : g ≠ 0 := by
    intro h0
    apply hne
    intro a
    rw [h0]
    rfl
  obtain ⟨c, _, hmem, a₀, _ha₀, hne₀⟩ := B.exists_rescale_regular_ne_zero hg0
  have hsum : ∑ a, B.ev₀ ⟨c * g a, hmem a⟩ • B.specializeVec ι (w a) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, specializeVec_apply, Pi.zero_apply]
    have hzero : (∑ a, (⟨c * g a, hmem a⟩ : B.O) * w a i) = 0 := by
      apply Subtype.ext
      change B.O.val (∑ a, (⟨c * g a, hmem a⟩ : B.O) * w a i) = 0
      rw [map_sum]
      have hgi : ∑ a, g a * (w a i : B.F) = 0 := by
        simpa [Finset.sum_apply] using congr_fun hg i
      calc
        ∑ a, B.O.val ((⟨c * g a, hmem a⟩ : B.O) * w a i) =
            c * ∑ a, g a * (w a i : B.F) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_mul]
          change c * g a * (w a i : B.F) = c * (g a * (w a i : B.F))
          ring
        _ = 0 := by rw [hgi, mul_zero]
    calc
      ∑ a, B.ev₀ ⟨c * g a, hmem a⟩ * B.ev₀ (w a i) =
          B.ev₀ (∑ a, (⟨c * g a, hmem a⟩ : B.O) * w a i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ (map_mul B.ev₀ _ _).symm
      _ = 0 := by rw [hzero, map_zero]
  exact hne₀ (Fintype.linearIndependent_iff.mp h (fun a ↦ B.ev₀ ⟨c * g a, hmem a⟩) hsum a₀)

/-- The specialization of an `F`-subspace `W ⊆ B.F^ι` to a `K`-subspace of `K^ι`,
consisting of all specializations `ev₀(w)` of regular vectors `w ∈ W ∩ B.O^ι`. -/
@[expose]
def specializeSubmodule {ι : Type*} (W : Submodule B.F (ι → B.F)) :
    Submodule K (ι → K) where
  carrier := {u | ∃ w : ι → B.O, (fun i ↦ (w i : B.F)) ∈ W ∧ B.specializeVec ι w = u}
  add_mem' := by
    rintro u₁ u₂ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
    refine ⟨w₁ + w₂, ?_, by simp⟩
    have hEq : (fun i ↦ ((w₁ + w₂) i : B.F)) =
        (fun i ↦ (w₁ i : B.F)) + (fun i ↦ (w₂ i : B.F)) := rfl
    rw [hEq]
    exact W.add_mem hw₁ hw₂
  zero_mem' := ⟨0, by change (0 : ι → B.F) ∈ W; exact W.zero_mem, by simp⟩
  smul_mem' := by
    rintro c u ⟨w, hw, rfl⟩
    refine ⟨c • w, ?_, by simp⟩
    have hEq : (fun i ↦ ((c • w) i : B.F)) =
        (algebraMap K B.F c) • (fun i ↦ (w i : B.F)) := by
      ext i; simp [Algebra.smul_def]
    rw [hEq]
    exact W.smul_mem _ hw

/-- Membership characterization for `specializeSubmodule`. -/
theorem mem_specializeSubmodule {ι : Type*} {W : Submodule B.F (ι → B.F)} {u : ι → K} :
    u ∈ B.specializeSubmodule W ↔
      ∃ w : ι → B.O, (fun i ↦ (w i : B.F)) ∈ W ∧ B.specializeVec ι w = u :=
  Iff.rfl

/-- Lower semicontinuity of span dimension for any family of regular vectors:
the dimension of the specialized span over `K` is at most the dimension of the generic
span over `B.F`. -/
theorem finrank_span_spec_le {ι α : Type*} [Finite ι] (v : α → ι → B.O) :
    Module.finrank K
        (Submodule.span K (Set.range fun a ↦ B.specializeVec ι (v a))) ≤
      Module.finrank B.F
        (Submodule.span B.F (Set.range fun a i ↦ (v a i : B.F))) := by
  have := Fintype.ofFinite ι
  set U := Submodule.span K (Set.range fun a ↦ B.specializeVec ι (v a))
  set W := Submodule.span B.F (Set.range fun a i ↦ (v a i : B.F))
  have hUW : U ≤ B.specializeSubmodule W := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨v a, Submodule.subset_span ⟨a, rfl⟩, rfl⟩
  let b := Module.finBasis K U
  have hmem : ∀ j, ∃ w : ι → B.O,
      (fun i ↦ (w i : B.F)) ∈ W ∧ B.specializeVec ι w = (b j : ι → K) :=
    fun j ↦ hUW (b j).2
  choose w hw hspec using hmem
  have hli_K : LinearIndependent K (fun j ↦ B.specializeVec ι (w j)) := by
    rw [show (fun j ↦ B.specializeVec ι (w j)) = (U.subtype ∘ b) from funext hspec]
    exact b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hli_F : LinearIndependent B.F (fun j i ↦ (w j i : B.F)) :=
    B.linearIndependent_lift_of_spec w hli_K
  have hli_W : LinearIndependent B.F (fun j ↦ (⟨fun i ↦ (w j i : B.F), hw j⟩ : W)) :=
    hli_F.of_comp W.subtype
  simpa using hli_W.fintype_card_le_finrank

/-- Lower semicontinuity for subspace specialization:
`dim_K(spec(W)) ≤ dim_F(W)`. -/
theorem finrank_specializeSubmodule_le {ι : Type*} [Finite ι]
    (W : Submodule B.F (ι → B.F)) :
    Module.finrank K (B.specializeSubmodule W) ≤ Module.finrank B.F W := by
  have := Fintype.ofFinite ι
  let b := Module.finBasis K (B.specializeSubmodule W)
  have hmem : ∀ a, ∃ w : ι → B.O,
      (fun i ↦ (w i : B.F)) ∈ W ∧ B.specializeVec ι w = (b a : ι → K) :=
    fun a ↦ (b a).2
  choose w hw hspec using hmem
  have hliK : LinearIndependent K (fun a ↦ B.specializeVec ι (w a)) := by
    have h1 : LinearIndependent K (fun a ↦ (b a : ι → K)) :=
      b.linearIndependent.map' (B.specializeSubmodule W).subtype (Submodule.ker_subtype _)
    simpa only [hspec] using h1
  have hliF : LinearIndependent B.F (fun a i ↦ (w a i : B.F)) :=
    B.linearIndependent_lift_of_spec w hliK
  have hliW : LinearIndependent B.F (fun a ↦ (⟨fun i ↦ (w a i : B.F), hw a⟩ : W)) :=
    hliF.of_comp W.subtype
  simpa only [Fintype.card_fin] using hliW.fintype_card_le_finrank

omit B in
private lemma exists_nonsingular_submatrix {r : ℕ} {ι : Type*} [Finite ι]
    (u : Fin r → ι → K) (hu : LinearIndependent K u) :
    ∃ cols : Fin r → ι, (Matrix.of fun a b ↦ u a (cols b)).det ≠ 0 := by
  have := Fintype.ofFinite ι
  let col : ι → (Fin r → K) := fun i a ↦ u a i
  have hspan : Submodule.span K (Set.range col) = ⊤ := by
    by_contra hne
    have hx : ∃ x : Fin r → K, x ∉ Submodule.span K (Set.range col) := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr fun x _ ↦ hall x)
    obtain ⟨x, hx⟩ := hx
    set S := Submodule.span K (Set.range col)
    let bQ := Module.Basis.ofVectorSpace K ((Fin r → K) ⧸ S)
    have hqx : Submodule.mkQ S x ≠ 0 := by
      intro h0
      exact hx ((Submodule.Quotient.mk_eq_zero S).mp h0)
    have hj : ∃ j, bQ.repr (Submodule.mkQ S x) j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hqx
      apply bQ.repr.injective
      ext j
      rw [map_zero, Finsupp.zero_apply]
      exact hall j
    obtain ⟨j, hj⟩ := hj
    let φ : (Fin r → K) →ₗ[K] K := (bQ.coord j).comp (Submodule.mkQ S)
    let c : Fin r → K := fun a ↦ φ (Pi.single a 1)
    have hcu : ∑ a : Fin r, c a • u a = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hcol : φ (col i) = 0 := by
        simp only [φ, LinearMap.comp_apply]
        have hmem : col i ∈ S := Submodule.subset_span ⟨i, rfl⟩
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hmem, map_zero]
      have hdecomp : col i = ∑ a : Fin r, u a i • Pi.single a (1 : K) := by
        ext a
        simp [col, Pi.single_apply]
      rw [hdecomp, map_sum] at hcol
      simpa only [map_smul, smul_eq_mul, mul_comm, c] using hcol
    have hc0 : ∀ a, c a = 0 := Fintype.linearIndependent_iff.mp hu c hcu
    apply hj
    have hφ0 : φ x = 0 := by
      have hdecomp : x = ∑ a : Fin r, x a • Pi.single a (1 : K) := by
        ext a
        simp [Pi.single_apply]
      rw [hdecomp, map_sum]
      simp [map_smul, c, hc0]
    exact hφ0
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range col)
  have hs_fin : s.Finite := (Set.finite_range col).subset hs_sub
  let : Fintype s := hs_fin.fintype
  let b : Module.Basis s K (Fin r → K) :=
    Module.Basis.mk hs_li (by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, hspan])
  have hcard : Fintype.card s = r := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_pi, Fintype.card_fin]
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let cols : Fin r → ι := fun a ↦ Classical.choose (hs_sub (e a).2)
  have hcols : ∀ a, col (cols a) = (e a : Fin r → K) :=
    fun a ↦ Classical.choose_spec (hs_sub (e a).2)
  have hli_cols : LinearIndependent K (fun a ↦ col (cols a)) := by
    have hEq : (fun a ↦ col (cols a)) = ((↑) : s → Fin r → K) ∘ e := by
      ext a c; exact congr_fun (hcols a) c
    rw [hEq]
    exact hs_li.comp e e.injective
  refine ⟨cols, ?_⟩
  let M : Matrix (Fin r) (Fin r) K := Matrix.of fun a b ↦ u a (cols b)
  let L : (Fin r → K) →ₗ[K] (Fin r → K) :=
    { toFun := fun v a ↦ ∑ b : Fin r, M a b * v b
      map_add' := fun v w ↦ by ext a; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by ext a; simp [Finset.mul_sum, mul_left_comm] }
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv' : ∑ b : Fin r, v b • col (cols b) = 0 := by
      ext a
      have hva := congr_fun hv a
      simpa [L, M, col, Finset.sum_apply, mul_comm] using hva
    ext b
    exact Fintype.linearIndependent_iff.mp hli_cols v hv' b
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  let eL : (Fin r → K) ≃ₗ[K] (Fin r → K) := LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
  let N : Matrix (Fin r) (Fin r) K := Matrix.of fun a b ↦ eL.symm (Pi.single b 1) a
  have hMN : M * N = 1 := by
    ext a b
    have h1 : L (eL.symm (Pi.single b 1)) a = (Pi.single b 1 : Fin r → K) a := by
      change eL (eL.symm (Pi.single b 1)) a = (Pi.single b 1 : Fin r → K) a
      rw [eL.apply_symm_apply]
    simpa [Matrix.mul_apply, Matrix.one_apply, L, N, Pi.single_apply] using h1
  have hdet := congr_arg Matrix.det hMN
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact left_ne_zero_of_mul_eq_one hdet

/-- Exact dimension preservation for subspace specialization over any valuation-like
border ring: `dim_K(spec(W)) = dim_F(W)`. -/
theorem finrank_specializeSubmodule_eq {ι : Type*} [Finite ι]
    (W : Submodule B.F (ι → B.F)) :
    Module.finrank K (B.specializeSubmodule W) = Module.finrank B.F W := by
  have := Fintype.ofFinite ι
  refine le_antisymm (B.finrank_specializeSubmodule_le W) ?_
  by_contra hlt
  push Not at hlt
  set r := Module.finrank K (B.specializeSubmodule W)
  let b := Module.finBasis K (B.specializeSubmodule W)
  let u : Fin r → ι → K := fun a ↦ (b a : ι → K)
  have hu : LinearIndependent K u :=
    b.linearIndependent.map' (B.specializeSubmodule W).subtype (Submodule.ker_subtype _)
  obtain ⟨cols, hdetK⟩ := exists_nonsingular_submatrix u hu
  let proj : W →ₗ[B.F] (Fin r → B.F) :=
    { toFun := fun v j ↦ v.1 (cols j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hnotinj : ¬ Function.Injective proj := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun] at hle
    exact not_le_of_gt hlt hle
  have ⟨v, hv_ne, hv_proj⟩ : ∃ v : W, v ≠ 0 ∧ proj v = 0 := by
    by_contra h
    push Not at h
    apply hnotinj
    intro v₁ v₂ heq
    by_contra hne
    have hsub : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
    have hproj_sub : proj (v₁ - v₂) = 0 := by rw [map_sub, heq, sub_self]
    exact h (v₁ - v₂) hsub hproj_sub
  have hv1_ne : (v : ι → B.F) ≠ 0 := by
    intro h0
    exact hv_ne (Subtype.ext h0)
  obtain ⟨c, _, hreg, i₀, _hi₀, hev_ne⟩ := B.exists_rescale_regular_ne_zero hv1_ne
  let w : ι → B.O := fun i ↦ ⟨c * v.1 i, hreg i⟩
  have hw_mem : (fun i ↦ (w i : B.F)) ∈ W := by
    have hEq : (fun i ↦ (w i : B.F)) = c • (v : ι → B.F) := rfl
    rw [hEq]
    exact W.smul_mem c v.2
  let z : B.specializeSubmodule W := ⟨B.specializeVec ι w, ⟨w, hw_mem, rfl⟩⟩
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hi : (z : ι → K) i₀ = 0 := by rw [hz0]; rfl
    exact hev_ne hi
  have hz_cols : ∀ j : Fin r, (z : ι → K) (cols j) = 0 := by
    intro j
    have hvj : v.1 (cols j) = 0 := congr_fun hv_proj j
    change B.ev₀ ⟨c * v.1 (cols j), hreg (cols j)⟩ = 0
    have h0 : (⟨c * v.1 (cols j), hreg (cols j)⟩ : B.O) = 0 := by
      ext
      simp [hvj]
    rw [h0, map_zero]
  let M : Matrix (Fin r) (Fin r) K := Matrix.of fun a j ↦ u a (cols j)
  have hM_unit : IsUnit M.transpose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdetK
  have hmul : M.transpose.mulVec (b.repr z) = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply, Pi.zero_apply]
    have hsum : z = ∑ a : Fin r, b.repr z a • b a := (b.sum_repr z).symm
    have hval := congr_arg (fun x : B.specializeSubmodule W ↦ (x : ι → K) (cols j)) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hval
    rw [← hz_cols j, hval]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_comm]
  have hrepr : (b.repr z : Fin r → K) = 0 :=
    Matrix.mulVec_injective_of_isUnit hM_unit (by rw [hmul, Matrix.mulVec_zero])
  have hz0 : z = 0 := b.repr.injective (by ext a; simp [congr_fun hrepr a])
  exact hz_ne hz0

end Basic

/-! ### Canonical Border-Ring Instances -/

/-- The trivial (exact) border ring `F = K`, `O = K`, `ev₀ = id`. -/
@[expose]
def exactBorderRing (K : Type*) [Field K] : BorderRing K where
  F := K
  O := ⊤
  ev₀ := (Subalgebra.topEquiv (R := K) (A := K)).toAlgHom
  mem_or_inv_mem _ := Or.inl trivial
  inv_mem_of_ev_ne_zero _ _ := trivial

section RatFuncInstance

private lemma ratFunc_denom_eval_zero_mul {K : Type*} [Field K] {f g : RatFunc K}
    (hf : f.denom.eval 0 ≠ 0) (hg : g.denom.eval 0 ≠ 0) :
    (f * g).denom.eval 0 ≠ 0 := by
  have hmul : f * g =
      algebraMap (Polynomial K) (RatFunc K) (f.num * g.num) /
        algebraMap (Polynomial K) (RatFunc K) (f.denom * g.denom) := by
    rw [map_mul, map_mul, ← div_mul_div_comm, RatFunc.num_div_denom, RatFunc.num_div_denom]
  have hne : f.denom * g.denom ≠ 0 := by
    intro h
    exact mul_ne_zero hf hg (by rw [← Polynomial.eval_mul, h, Polynomial.eval_zero])
  have hdvd : (f * g).denom ∣ f.denom * g.denom :=
    (RatFunc.denom_dvd hne).mpr ⟨f.num * g.num, hmul⟩
  rcases hdvd with ⟨q, hq⟩
  intro h0
  have h1 : (f.denom * g.denom).eval 0 = 0 := by
    rw [hq, Polynomial.eval_mul, h0, zero_mul]
  rw [Polynomial.eval_mul] at h1
  exact mul_ne_zero hf hg h1

private lemma ratFunc_denom_eval_zero_add {K : Type*} [Field K] {f g : RatFunc K}
    (hf : f.denom.eval 0 ≠ 0) (hg : g.denom.eval 0 ≠ 0) :
    (f + g).denom.eval 0 ≠ 0 := by
  let φ := algebraMap (Polynomial K) (RatFunc K)
  have hφ : Function.Injective φ := IsFractionRing.injective (Polynomial K) (RatFunc K)
  have hfd : φ f.denom ≠ 0 := (map_ne_zero_iff φ hφ).mpr (RatFunc.denom_ne_zero f)
  have hgd : φ g.denom ≠ 0 := (map_ne_zero_iff φ hφ).mpr (RatFunc.denom_ne_zero g)
  have hfgd : φ (f + g).denom ≠ 0 := (map_ne_zero_iff φ hφ).mpr (RatFunc.denom_ne_zero (f + g))
  have hEq : φ (f + g).num / φ (f + g).denom =
      φ (f.num * g.denom + f.denom * g.num) / φ (f.denom * g.denom) := by
    rw [RatFunc.num_div_denom, map_add, map_mul, map_mul, map_mul,
      ← div_add_div _ _ hfd hgd, RatFunc.num_div_denom, RatFunc.num_div_denom]
  have hmul : (f + g).num * (f.denom * g.denom) =
      (f.num * g.denom + f.denom * g.num) * (f + g).denom := by
    apply hφ
    rw [map_mul φ (f + g).num, map_mul φ _ (f + g).denom]
    exact (div_eq_div_iff hfgd (by rw [map_mul]; exact mul_ne_zero hfd hgd)).mp hEq
  have hdvd : (f + g).denom ∣ f.denom * g.denom :=
    (RatFunc.isCoprime_num_denom (f + g)).symm.dvd_of_dvd_mul_left
      ⟨f.num * g.denom + f.denom * g.num, by rw [hmul, mul_comm]⟩
  rcases hdvd with ⟨q, hq⟩
  intro h0
  have hzero : (f.denom * g.denom).eval 0 = 0 := by
    rw [hq, Polynomial.eval_mul, h0, zero_mul]
  rw [Polynomial.eval_mul] at hzero
  exact mul_ne_zero hf hg hzero

private lemma ratFunc_denom_eval_zero_algebraMap {K : Type*} [Field K] (c : K) :
    (algebraMap K (RatFunc K) c).denom.eval 0 ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) c, RatFunc.denom_algebraMap]
  simp

/-- The subalgebra of rational functions in `RatFunc K` regular at `0`
(i.e. whose reduced denominator does not vanish at `0`). -/
@[expose]
noncomputable def ratFuncRegularSubalgebra (K : Type*) [Field K] :
    Subalgebra K (RatFunc K) where
  carrier := {f : RatFunc K | f.denom.eval 0 ≠ 0}
  mul_mem' hf hg := by exact ratFunc_denom_eval_zero_mul hf hg
  one_mem' := by simp
  add_mem' hf hg := by exact ratFunc_denom_eval_zero_add hf hg
  zero_mem' := by simp
  algebraMap_mem' c := by exact ratFunc_denom_eval_zero_algebraMap c

@[simp]
theorem mem_ratFuncRegularSubalgebra {K : Type*} [Field K] {f : RatFunc K} :
    f ∈ ratFuncRegularSubalgebra K ↔ f.denom.eval 0 ≠ 0 :=
  Iff.rfl

private lemma ratFuncEvZero_map_mul {K : Type*} [Field K] (f g : ratFuncRegularSubalgebra K) :
    (f.1 * g.1).num.eval 0 / (f.1 * g.1).denom.eval 0 =
      (f.1.num.eval 0 / f.1.denom.eval 0) * (g.1.num.eval 0 / g.1.denom.eval 0) := by
  have hf : f.1.denom.eval 0 ≠ 0 := f.2
  have hg : g.1.denom.eval 0 ≠ 0 := g.2
  have hfg : (f.1 * g.1).denom.eval 0 ≠ 0 := ratFunc_denom_eval_zero_mul hf hg
  have hpoly : (f.1 * g.1).num * (f.1.denom * g.1.denom) =
      (f.1.num * g.1.num) * (f.1 * g.1).denom := by
    apply IsFractionRing.injective (Polynomial K) (RatFunc K)
    have h1 : algebraMap (Polynomial K) (RatFunc K) f.1.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (RatFunc.denom_ne_zero f.1)
    have h2 : algebraMap (Polynomial K) (RatFunc K) g.1.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (RatFunc.denom_ne_zero g.1)
    have h3 : algebraMap (Polynomial K) (RatFunc K) (f.1 * g.1).denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (RatFunc.denom_ne_zero (f.1 * g.1))
    have h_eq : algebraMap (Polynomial K) (RatFunc K) (f.1 * g.1).num /
        algebraMap (Polynomial K) (RatFunc K) (f.1 * g.1).denom =
        (algebraMap (Polynomial K) (RatFunc K) f.1.num /
          algebraMap (Polynomial K) (RatFunc K) f.1.denom) *
        (algebraMap (Polynomial K) (RatFunc K) g.1.num /
          algebraMap (Polynomial K) (RatFunc K) g.1.denom) := by
      rw [RatFunc.num_div_denom, RatFunc.num_div_denom, RatFunc.num_div_denom]
    rw [div_mul_div_comm, div_eq_div_iff h3 (mul_ne_zero h1 h2)] at h_eq
    simpa only [map_mul] using h_eq
  have heval := congrArg (Polynomial.eval 0) hpoly
  simp only [Polynomial.eval_mul] at heval
  rw [div_mul_div_comm, div_eq_div_iff hfg (mul_ne_zero hf hg)]
  exact heval

private lemma ratFuncEvZero_map_add {K : Type*} [Field K] (f g : ratFuncRegularSubalgebra K) :
    (f.1 + g.1).num.eval 0 / (f.1 + g.1).denom.eval 0 =
      f.1.num.eval 0 / f.1.denom.eval 0 + g.1.num.eval 0 / g.1.denom.eval 0 := by
  have hf : f.1.denom.eval 0 ≠ 0 := f.2
  have hg : g.1.denom.eval 0 ≠ 0 := g.2
  have hfg : (f.1 + g.1).denom.eval 0 ≠ 0 := ratFunc_denom_eval_zero_add hf hg
  have hinj : Function.Injective (algebraMap (Polynomial K) (RatFunc K)) :=
    IsFractionRing.injective (Polynomial K) (RatFunc K)
  have hfd : algebraMap (Polynomial K) (RatFunc K) f.1.denom ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (RatFunc.denom_ne_zero f.1)
  have hgd : algebraMap (Polynomial K) (RatFunc K) g.1.denom ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (RatFunc.denom_ne_zero g.1)
  have hfgd : algebraMap (Polynomial K) (RatFunc K) (f.1 + g.1).denom ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (RatFunc.denom_ne_zero (f.1 + g.1))
  have hrat :
      algebraMap (Polynomial K) (RatFunc K) (f.1 + g.1).num /
        algebraMap (Polynomial K) (RatFunc K) (f.1 + g.1).denom =
      algebraMap (Polynomial K) (RatFunc K) f.1.num /
        algebraMap (Polynomial K) (RatFunc K) f.1.denom +
      algebraMap (Polynomial K) (RatFunc K) g.1.num /
        algebraMap (Polynomial K) (RatFunc K) g.1.denom := by
    rw [RatFunc.num_div_denom, RatFunc.num_div_denom, RatFunc.num_div_denom]
  have hpoly :
      (f.1 + g.1).num * (f.1.denom * g.1.denom) =
        (f.1.num * g.1.denom + g.1.num * f.1.denom) * (f.1 + g.1).denom := by
    apply hinj
    simp only [map_mul, map_add]
    rw [div_add_div _ _ hfd hgd, div_eq_div_iff hfgd (mul_ne_zero hfd hgd)] at hrat
    linear_combination hrat
  have hev := congrArg (Polynomial.eval 0) hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_add] at hev
  rw [div_add_div _ _ hf hg, div_eq_div_iff hfg (mul_ne_zero hf hg)]
  linear_combination hev

private lemma ratFuncEvZero_commutes {K : Type*} [Field K] (c : K) :
    (algebraMap K (RatFunc K) c).num.eval 0 / (algebraMap K (RatFunc K) c).denom.eval 0 = c := by
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) c,
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  simp

/-- Specialization at `0` on regular rational functions `f ↦ f.num(0) / f.denom(0)`. -/
@[expose]
noncomputable def ratFuncEvZero (K : Type*) [Field K] :
    ratFuncRegularSubalgebra K →ₐ[K] K where
  toFun f := f.1.num.eval 0 / f.1.denom.eval 0
  map_one' := by simp
  map_mul' f g := by exact ratFuncEvZero_map_mul f g
  map_zero' := by simp
  map_add' f g := by exact ratFuncEvZero_map_add f g
  commutes' c := by exact ratFuncEvZero_commutes c

/-- Evaluation formula for `ratFuncEvZero`. -/
@[simp]
theorem ratFuncEvZero_apply {K : Type*} [Field K] (f : ratFuncRegularSubalgebra K) :
    ratFuncEvZero K f = f.1.num.eval 0 / f.1.denom.eval 0 :=
  rfl

/-- Valuation dichotomy for rational functions at `0`: every `f : RatFunc K` satisfies either
`f ∈ ratFuncRegularSubalgebra K` or `f⁻¹ ∈ ratFuncRegularSubalgebra K`. -/
theorem ratFunc_mem_or_inv_mem {K : Type*} [Field K] (f : RatFunc K) :
    f ∈ ratFuncRegularSubalgebra K ∨ f⁻¹ ∈ ratFuncRegularSubalgebra K := by
  by_cases h : f.denom.eval 0 ≠ 0
  · exact Or.inl h
  · right
    push Not at h
    have hnum : f.num.eval 0 ≠ 0 := by
      intro hnum0
      rcases RatFunc.isCoprime_num_denom f with ⟨a, b, hab⟩
      have h1 := congr_arg (Polynomial.eval 0) hab
      simp [h, hnum0] at h1
    have hf : f ≠ 0 := by
      rintro rfl
      simp at h
    have hfd_ne : algebraMap (Polynomial K) (RatFunc K) f.denom ≠ 0 := by
      intro h0
      exact RatFunc.denom_ne_zero f
        (IsFractionRing.injective (Polynomial K) (RatFunc K) (by simpa using h0))
    have hfid_ne : algebraMap (Polynomial K) (RatFunc K) f⁻¹.denom ≠ 0 := by
      intro h0
      exact RatFunc.denom_ne_zero f⁻¹
        (IsFractionRing.injective (Polynomial K) (RatFunc K) (by simpa using h0))
    have hfn : algebraMap (Polynomial K) (RatFunc K) f.num =
        f * algebraMap (Polynomial K) (RatFunc K) f.denom :=
      (div_eq_iff hfd_ne).mp (RatFunc.num_div_denom f)
    have hfin : algebraMap (Polynomial K) (RatFunc K) f⁻¹.num =
        f⁻¹ * algebraMap (Polynomial K) (RatFunc K) f⁻¹.denom :=
      (div_eq_iff hfid_ne).mp (RatFunc.num_div_denom f⁻¹)
    have hmul : algebraMap (Polynomial K) (RatFunc K) (f.num * f⁻¹.num) =
        algebraMap (Polynomial K) (RatFunc K) (f.denom * f⁻¹.denom) := by
      rw [map_mul, map_mul, hfn, hfin]
      calc
        f * algebraMap (Polynomial K) (RatFunc K) f.denom *
            (f⁻¹ * algebraMap (Polynomial K) (RatFunc K) f⁻¹.denom)
          = (f * f⁻¹) * (algebraMap (Polynomial K) (RatFunc K) f.denom *
              algebraMap (Polynomial K) (RatFunc K) f⁻¹.denom) := by ring
        _ = algebraMap (Polynomial K) (RatFunc K) f.denom *
              algebraMap (Polynomial K) (RatFunc K) f⁻¹.denom := by
          rw [mul_inv_cancel₀ hf, one_mul]
    have heq : f.num * f⁻¹.num = f.denom * f⁻¹.denom :=
      IsFractionRing.injective (Polynomial K) (RatFunc K) hmul
    have hdvd : f⁻¹.denom ∣ f.num * f⁻¹.num := ⟨f.denom, by rw [heq, mul_comm]⟩
    have hdvd' : f⁻¹.denom ∣ f.num :=
      (RatFunc.isCoprime_num_denom f⁻¹).symm.dvd_of_dvd_mul_right hdvd
    intro hinv
    rcases hdvd' with ⟨q, hq⟩
    exact hnum (by rw [hq, Polynomial.eval_mul, hinv, zero_mul])

/-- Unit-lifting property for rational functions regular at `0`: if `ratFuncEvZero K f ≠ 0`, then
`f⁻¹` is also regular at `0`. -/
theorem ratFunc_inv_mem_of_ev_ne_zero {K : Type*} [Field K] (f : ratFuncRegularSubalgebra K)
    (hf : ratFuncEvZero K f ≠ 0) :
    (f : RatFunc K)⁻¹ ∈ ratFuncRegularSubalgebra K := by
  have hnum : f.1.num.eval 0 ≠ 0 := by
    intro h
    apply hf
    rw [ratFuncEvZero_apply, h, zero_div]
  have hnum_ne : f.1.num ≠ 0 := fun h ↦ hnum (by simp [h])
  have hdvd : (f.1⁻¹).denom ∣ f.1.num := by
    refine (RatFunc.denom_dvd hnum_ne).mpr ⟨f.1.denom, ?_⟩
    conv_lhs => rw [← RatFunc.num_div_denom f.1]
    rw [inv_div]
  rcases hdvd with ⟨c, hc⟩
  change ((f : RatFunc K)⁻¹).denom.eval 0 ≠ 0
  intro h0
  apply hnum
  rw [hc, Polynomial.eval_mul, h0, zero_mul]

/-- The rational-function border ring `F = K(ε)` with regular subring `{p/q : q(0) ≠ 0}`,
covering rational-function borders of arbitrary pole order. -/
@[expose]
noncomputable def ratFuncBorderRing (K : Type*) [Field K] : BorderRing K where
  F := RatFunc K
  O := ratFuncRegularSubalgebra K
  ev₀ := ratFuncEvZero K
  mem_or_inv_mem := ratFunc_mem_or_inv_mem
  inv_mem_of_ev_ne_zero := ratFunc_inv_mem_of_ev_ne_zero

end RatFuncInstance

section LaurentSeriesInstance

private lemma laurent_regular_mul {K : Type*} [Field K] {f g : LaurentSeries K}
    (hf : ∀ n : ℤ, n < 0 → f.coeff n = 0) (hg : ∀ n : ℤ, n < 0 → g.coeff n = 0) :
    ∀ n : ℤ, n < 0 → (f * g).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq] at hx
  by_cases h1 : x.1 < 0
  · rw [hf x.1 h1, zero_mul]
  · rw [hg x.2 (by omega), mul_zero]

private lemma laurent_regular_algebraMap {K : Type*} [Field K] (c : K) :
    ∀ n : ℤ, n < 0 → (algebraMap K (LaurentSeries K) c).coeff n = 0 := by
  intro n hn
  have h : algebraMap K (LaurentSeries K) c = HahnSeries.C c := by
    change HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c) = HahnSeries.C c
    exact HahnSeries.ofPowerSeries_C c
  rw [h, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn.ne]

/-- The subalgebra of formal Laurent series in `LaurentSeries K` with no negative powers
(the power series ring `K[[ε]] ⊆ K((ε))`). -/
@[expose]
noncomputable def laurentRegularSubalgebra (K : Type*) [Field K] :
    Subalgebra K (LaurentSeries K) where
  carrier := {f : LaurentSeries K | ∀ n : ℤ, n < 0 → f.coeff n = 0}
  mul_mem' hf hg := by exact laurent_regular_mul hf hg
  one_mem' := by simpa using laurent_regular_algebraMap (K := K) 1
  add_mem' hf hg n hn := by simp [hf n hn, hg n hn]
  zero_mem' n _ := by simp
  algebraMap_mem' c := by exact laurent_regular_algebraMap c

/-- Membership characterization for `laurentRegularSubalgebra`. -/
@[simp]
theorem mem_laurentRegularSubalgebra {K : Type*} [Field K] {f : LaurentSeries K} :
    f ∈ laurentRegularSubalgebra K ↔ ∀ n : ℤ, n < 0 → f.coeff n = 0 :=
  Iff.rfl

private lemma laurentEvZero_map_mul {K : Type*} [Field K] (f g : laurentRegularSubalgebra K) :
    (f.1 * g.1).coeff 0 = f.1.coeff 0 * g.1.coeff 0 := by
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single (0, 0)]
  · intro ij hij hne
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq] at hij
    rcases hij with ⟨h1, h2, hsum⟩
    have hi1 : 0 ≤ ij.1 := not_lt.mp fun h ↦ h1 (f.2 ij.1 h)
    have hi2 : 0 ≤ ij.2 := not_lt.mp fun h ↦ h2 (g.2 ij.2 h)
    exact absurd (Prod.ext (by omega) (by omega)) hne
  · intro hnot
    by_cases hf0 : f.1.coeff 0 = 0
    · simp [hf0]
    · by_cases hg0 : g.1.coeff 0 = 0
      · simp [hg0]
      · exfalso
        exact hnot (by simp [hf0, hg0])

private lemma laurentEvZero_commutes {K : Type*} [Field K] (c : K) :
    (algebraMap K (LaurentSeries K) c).coeff 0 = c := by
  rw [HahnSeries.algebraMap_apply']
  simp

/-- Specialization at `0` on regular Laurent series `f ↦ f.coeff 0`. -/
@[expose]
noncomputable def laurentEvZero (K : Type*) [Field K] :
    laurentRegularSubalgebra K →ₐ[K] K where
  toFun f := f.1.coeff 0
  map_one' := by simp
  map_mul' f g := by exact laurentEvZero_map_mul f g
  map_zero' := by simp
  map_add' f g := by simp
  commutes' c := by exact laurentEvZero_commutes c

/-- Evaluation formula for `laurentEvZero`. -/
@[simp]
theorem laurentEvZero_apply {K : Type*} [Field K] (f : laurentRegularSubalgebra K) :
    laurentEvZero K f = f.1.coeff 0 :=
  rfl

/-- Valuation dichotomy for formal Laurent series: every `f : LaurentSeries K` satisfies either
`f ∈ laurentRegularSubalgebra K` or `f⁻¹ ∈ laurentRegularSubalgebra K`. -/
theorem laurent_mem_or_inv_mem {K : Type*} [Field K] (f : LaurentSeries K) :
    f ∈ laurentRegularSubalgebra K ∨ f⁻¹ ∈ laurentRegularSubalgebra K := by
  by_cases hf : f = 0
  · left
    subst hf
    exact (laurentRegularSubalgebra K).zero_mem
  · by_cases hord : 0 ≤ f.order
    · left
      intro n hn
      exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn hord)
    · right
      have hmul : (f * f⁻¹).order = f.order + f⁻¹.order :=
        HahnSeries.order_mul hf (inv_ne_zero hf)
      rw [mul_inv_cancel₀ hf, HahnSeries.order_one] at hmul
      intro n hn
      apply HahnSeries.coeff_eq_zero_of_lt_order
      omega

/-- Unit-lifting property for regular Laurent series: if `laurentEvZero K f ≠ 0`, then `f⁻¹`
has no negative-degree coefficients. -/
theorem laurent_inv_mem_of_ev_ne_zero {K : Type*} [Field K] (f : laurentRegularSubalgebra K)
    (hf : laurentEvZero K f ≠ 0) :
    (f : LaurentSeries K)⁻¹ ∈ laurentRegularSubalgebra K := by
  intro n hn
  have hf0 : (f : LaurentSeries K) ≠ 0 := by
    intro h
    apply hf
    change (f : LaurentSeries K).coeff 0 = 0
    rw [h]
    simp
  have hinv0 : (f : LaurentSeries K)⁻¹ ≠ 0 := inv_ne_zero hf0
  have hfo_le : (f : LaurentSeries K).order ≤ 0 :=
    HahnSeries.order_le_of_coeff_ne_zero hf
  have hfo_ge : 0 ≤ (f : LaurentSeries K).order := by
    by_contra hlt
    push Not at hlt
    have hne : (f : LaurentSeries K).leadingCoeff ≠ 0 :=
      HahnSeries.leadingCoeff_ne_zero.mpr hf0
    rw [HahnSeries.leadingCoeff_eq] at hne
    exact hne (f.2 _ hlt)
  have hfo : (f : LaurentSeries K).order = 0 := le_antisymm hfo_le hfo_ge
  have hmul : ((f : LaurentSeries K) * (f : LaurentSeries K)⁻¹).order =
      (f : LaurentSeries K).order + ((f : LaurentSeries K)⁻¹).order :=
    HahnSeries.order_mul hf0 hinv0
  rw [mul_inv_cancel₀ hf0, HahnSeries.order_one, hfo, zero_add] at hmul
  exact HahnSeries.coeff_eq_zero_of_lt_order (hmul ▸ hn)

/-- The Laurent-series border ring `F = K((ε))` with regular subring `K[[ε]]`,
covering formal Laurent-series borders of arbitrary pole order. -/
@[expose]
noncomputable def laurentSeriesBorderRing (K : Type*) [Field K] : BorderRing K where
  F := LaurentSeries K
  O := laurentRegularSubalgebra K
  ev₀ := laurentEvZero K
  mem_or_inv_mem := laurent_mem_or_inv_mem
  inv_mem_of_ev_ne_zero := laurent_inv_mem_of_ev_ne_zero

end LaurentSeriesInstance

end BorderRing

end PaperLib
