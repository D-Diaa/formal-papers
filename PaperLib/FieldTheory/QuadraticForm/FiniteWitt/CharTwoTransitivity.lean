module

public import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoClassification
public import PaperLib.LinearAlgebra.QuadraticForm.DicksonInvariant

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Orthogonal and Dickson-Kernel Transitivity Across Finite Fields

Building on the characteristic-$2$ Arf classification and Witt extension theory in
`PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoClassification` and the Dickson invariant
in `PaperLib.LinearAlgebra.QuadraticForm.DicksonInvariant`, this module proves Witt transitivity
for finite-dimensional polar-nondegenerate quadratic spaces over finite fields of every
characteristic, together with separation, collapse, and sharpness witnesses over `ZMod 2`:

1. **Transitivity in characteristic $2$ and across finite fields**: two-reflection Dickson-kernel
   transitivity `QuadraticForm.exists_dicksonKer_apply_eq_of_map_eq_charTwo` for `4 ≤ Nat.card K`,
   full orthogonal transitivity `QuadraticForm.exists_isometryEquiv_apply_eq_of_map_eq_charTwo` for
   all finite fields of characteristic $2$ (including `ZMod 2`), and unified finite-field
   transitivity `QuadraticForm.exists_isometryEquiv_apply_eq_of_map_eq_of_finite`.
2. **Non-vacuity and sharpness witnesses over `ZMod 2`**: Arf separation of `hyperbolicPlane` and
   `ellipticPlane`, double-elliptic collapse, and failure of Witt extension when the subspace polar
   bilinear form is degenerate.

## Main declarations

- `QuadraticForm.exists_dicksonKer_apply_eq_of_map_eq_charTwo`,
  `QuadraticForm.exists_isometryEquiv_apply_eq_of_map_eq_charTwo`,
  `QuadraticForm.exists_isometryEquiv_apply_eq_of_map_eq_of_finite`.
- `QuadraticForm.zmod2_hyperbolic_not_equivalent_elliptic`,
  `QuadraticForm.zmod2_elliptic_prod_equivalent_hyperbolic_prod`,
  `QuadraticForm.zmod2_degenerate_subspace_witt_extension_counterexample`.
-/

public section

open Polynomial QuadraticMap TauCeti.QuadraticMap

namespace QuadraticForm

/-! ### 1. Transitivity in characteristic 2 and across finite fields -/

section Transitivity

private lemma polar_self_charTwo {K V : Type*} [CommRing K] [CharP K 2]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) (x : V) :
    QuadraticMap.polar Q x x = 0 := by
  rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul]

private lemma eval_smul_pair_charTwo
    {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {e f : V} (hpol : QuadraticMap.polar Q e f = 1) (x : Fin 2 → K) :
    Q (x 0 • e + x 1 • f) = x 0 ^ 2 * Q e + x 0 * x 1 + x 1 ^ 2 * Q f := by
  rw [QuadraticMap.map_add ⇑Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, hpol]
  simp only [smul_eq_mul, mul_one]
  ring

private lemma reflection_apply_div_charTwo {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) (v : V) [Invertible (Q v)] (x : V) :
    reflection Q v x = x + (Q.polarBilin v x / Q v) • v := by
  rw [reflection_apply_eq_sub_div, sub_eq_add_neg,
    ← neg_one_smul K ((QuadraticMap.polar Q v x / Q v) • v), CharTwo.neg_eq, one_smul,
    QuadraticMap.polarBilin_apply_apply]

private lemma mul_reflectionOrthogonal_mem_dicksonKer
    {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    (u v : V) [Invertible (Q u)] [Invertible (Q v)] :
    reflectionOrthogonal Q u * reflectionOrthogonal Q v ∈ Q.dicksonKer hQ := by
  rw [mem_dicksonKer_iff_dicksonRank, dicksonRank_mul hQ,
    dicksonRank_reflectionOrthogonal hQ, dicksonRank_reflectionOrthogonal hQ]
  decide

private lemma reflection_sum_apply_of_map_eq_charTwo
    {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) {a b : V} (hab : Q a = Q b)
    (hpol : Q.polarBilin a b ≠ 0) [Invertible (Q (a + b))] :
    reflection Q (a + b) a = b := by
  have hQv : Q (a + b) = Q.polarBilin a b := by
    rw [QuadraticMap.map_add ⇑Q, hab, CharTwo.add_self_eq_zero, zero_add,
      QuadraticMap.polarBilin_apply_apply]
  have hpol_va : Q.polarBilin (a + b) a = Q.polarBilin a b := by
    rw [map_add, LinearMap.add_apply, QuadraticMap.polarBilin_apply_apply, polar_self_charTwo,
      zero_add, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
      QuadraticMap.polarBilin_apply_apply]
  rw [reflection_apply_div_charTwo, hpol_va, hQv, div_self hpol, one_smul]
  calc
    a + (a + b) = (a + a) + b := by rw [add_assoc]
    _ = b := by
      have haa : a + a = 0 := by
        rw [← one_smul K a, ← add_smul, one_add_one_eq_two, CharTwo.two_eq_zero, zero_smul]
      rw [haa, zero_add]

/-- **Characteristic-2 Dickson-kernel transitivity (`|K| ≥ 4`)**: over a finite field `K` of
characteristic `2` with at least `4` elements, the Dickson kernel `Q.dicksonKer hQ` acts
transitively on nonzero values of `Q` via products of `0` or `2` orthogonal transvections. -/
theorem exists_dicksonKer_apply_eq_of_map_eq_charTwo
    {K V : Type*} [Field K] [Finite K] [CharP K 2] (hcard : 4 ≤ Nat.card K)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {u w : V} (hQuw : Q u = Q w) (hu : Q u ≠ 0) :
    ∃ g ∈ Q.dicksonKer hQ, (g : V ≃ₗ[K] V) u = w := by
  classical
  by_cases huw : u = w
  · subst huw; exact ⟨1, Subgroup.one_mem _, rfl⟩
  by_cases hpol_uw : Q.polarBilin u w ≠ 0
  · have hQv : Q (u + w) ≠ 0 := by
      rw [QuadraticMap.map_add ⇑Q, hQuw, CharTwo.add_self_eq_zero, zero_add]
      exact hpol_uw
    let _ : Invertible (Q (u + w)) := invertibleOfNonzero hQv
    let _ : Invertible (Q w) := invertibleOfNonzero (hQuw ▸ hu)
    refine ⟨reflectionOrthogonal Q w * reflectionOrthogonal Q (u + w),
      mul_reflectionOrthogonal_mem_dicksonKer hQ w (u + w), ?_⟩
    rw [Subgroup.coe_mul, mul_apply_eq_comp, coe_reflectionOrthogonal,
      coe_reflectionOrthogonal, reflection_sum_apply_of_map_eq_charTwo Q hQuw hpol_uw,
      reflection_apply_self, ← neg_one_smul K w, CharTwo.neg_eq, one_smul]
  · push Not at hpol_uw
    have hli : LinearIndependent K ![u, w] := by
      refine LinearIndependent.pair_iff.mpr fun a b hab ↦ ?_
      have hQ0 : Q (a • u + b • w) = 0 := by rw [hab, map_zero]
      rw [QuadraticMap.map_add ⇑Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, show QuadraticMap.polar Q u w = 0 from hpol_uw,
        smul_zero, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, ← hQuw, ← add_mul,
        ← _root_.sq, ← _root_.sq, ← CharTwo.add_sq] at hQ0
      have hab0 : a + b = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hQ0).resolve_right hu)
      have ha_eq_b : a = b := by
        calc
          a = a + (a + b) := by rw [hab0, add_zero]
          _ = b := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      subst ha_eq_b
      rw [← smul_add] at hab
      have huw0 : u + w ≠ 0 := fun h ↦ huw (by
        calc
          u = u + (u + w) := by rw [h, add_zero]
          _ = w := by
            rw [← add_assoc, ← one_smul K u, ← add_smul, one_add_one_eq_two, CharTwo.two_eq_zero,
              zero_smul, zero_add])
      have ha0 : a = 0 := (smul_eq_zero.mp hab).resolve_right huw0
      exact ⟨ha0, ha0⟩
    have hu0 : u ≠ 0 := fun h ↦ hu (by simp [h])
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, Q.polarBilin u y₀ ≠ 0 := by
      by_contra! h; exact hu0 (hQ.1 u h)
    let y₁ := (Q.polarBilin u y₀)⁻¹ • y₀
    have huy₁ : Q.polarBilin u y₁ = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy₀]
    set b : K := Q.polarBilin w y₁
    have hwb_ne : w - b • u ≠ 0 := fun h ↦ by
      have hsub : (-b) • u + (1 : K) • w = 0 := by
        rw [one_smul, neg_smul, add_comm]; simpa [sub_eq_add_neg] using h
      have h0 := (LinearIndependent.pair_iff.mp hli (-b) (1 : K) hsub).2
      exact one_ne_zero h0
    obtain ⟨z₀, hz₀⟩ : ∃ z₀, Q.polarBilin (w - b • u) z₀ ≠ 0 := by
      by_contra! h; exact hwb_ne (hQ.1 _ h)
    let α := Q.polarBilin u z₀
    let β := Q.polarBilin w z₀
    have hβα : β - b * α ≠ 0 := by
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hz₀
      exact hz₀
    let x₂ := (β - b * α)⁻¹ • (z₀ - α • y₁)
    have hux₂ : Q.polarBilin u x₂ = 0 := by
      dsimp only [x₂]
      rw [map_smul, smul_eq_mul, map_sub, map_smul, smul_eq_mul, huy₁, mul_one,
        show Q.polarBilin u z₀ = α from rfl, sub_self, mul_zero]
    have hwx₂ : Q.polarBilin w x₂ = 1 := by
      dsimp only [x₂]
      rw [map_smul, smul_eq_mul, map_sub, map_smul, smul_eq_mul,
        show Q.polarBilin w z₀ = β from rfl, show Q.polarBilin w y₁ = b from rfl,
        mul_comm α b, inv_mul_cancel₀ hβα]
    let x₁ := y₁ - b • x₂
    have hux₁ : Q.polarBilin u x₁ = 1 := by
      dsimp only [x₁]
      rw [map_sub, huy₁, map_smul, hux₂, smul_zero, sub_zero]
    have hwx₁ : Q.polarBilin w x₁ = 0 := by
      dsimp only [x₁]
      rw [map_sub, show Q.polarBilin w y₁ = b from rfl, map_smul, hwx₂, smul_eq_mul, mul_one,
        sub_self]
    let _ : Fintype K := Fintype.ofFinite K
    have hcard4 : 4 ≤ Fintype.card K := by rwa [← Nat.card_eq_fintype_card]
    let P₁ : K[X] := C (Q u) * X ^ 2 + X + C (Q x₁)
    have hP₁_deg : P₁.natDegree = 2 := by
      have hdeg2 : (C (Q u) * X ^ 2 + X).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt]
        · exact natDegree_C_mul_X_pow 2 (Q u) hu
        · rw [natDegree_C_mul_X_pow 2 (Q u) hu]
          exact natDegree_X_le.trans_lt (by decide)
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact hdeg2
      · rw [hdeg2, natDegree_C]; decide
    have hP₁_ne : P₁ ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hP₁_deg]; decide)
    have hroots₁ : P₁.roots.toFinset.card < Fintype.card K := by
      calc
        P₁.roots.toFinset.card ≤ P₁.roots.card := Multiset.toFinset_card_le _
        _ ≤ P₁.natDegree := Polynomial.card_roots' P₁
        _ = 2 := hP₁_deg
        _ < 4 := by decide
        _ ≤ Fintype.card K := hcard4
    obtain ⟨c, hc⟩ : ∃ c : K, c ∉ P₁.roots.toFinset := by
      by_contra! h
      have hsub : (Finset.univ : Finset K) ⊆ P₁.roots.toFinset := fun k _ ↦ h k
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      omega
    have hc_eval : P₁.eval c ≠ 0 := fun hev ↦ hc (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hP₁_ne).mpr hev))
    let x₁' := x₁ + c • u
    have hQx₁' : Q x₁' ≠ 0 := by
      have heq : Q x₁' = P₁.eval c := by
        simp only [x₁', P₁, QuadraticMap.map_add ⇑Q, Q.map_smul, QuadraticMap.polar_smul_right,
          smul_eq_mul, eval_add, eval_mul, eval_C, eval_pow, eval_X]
        have hpxu : QuadraticMap.polar Q x₁ u = 1 := by
          rw [QuadraticMap.polar_comm]; exact hux₁
        rw [hpxu]; ring
      rwa [heq]
    have hux₁' : Q.polarBilin u x₁' = 1 := by
      dsimp only [x₁']
      rw [map_add, hux₁, map_smul, QuadraticMap.polarBilin_apply_apply, polar_self_charTwo,
        smul_zero, add_zero]
    have hwx₁' : Q.polarBilin w x₁' = 0 := by
      dsimp only [x₁']
      rw [map_add, hwx₁, map_smul, show Q.polarBilin w u = 0 by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hpol_uw,
        smul_zero, add_zero]
    let P₂ : K[X] := C (Q x₂) * X ^ 2 + C (Q.polarBilin x₁' x₂) * X + C (Q x₁')
    have hP₂_ne : P₂ ≠ 0 := fun h0 ↦ by
      have hev0 : Q x₁' = 0 := by simpa [P₂] using congrArg (eval 0) h0
      exact hQx₁' hev0
    have hP₂_deg : P₂.natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)
      · exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans (by decide)
      · rw [natDegree_C]; decide
    have hroots₂ : (insert (0 : K) P₂.roots.toFinset).card < Fintype.card K := by
      calc
        (insert (0 : K) P₂.roots.toFinset).card ≤ P₂.roots.toFinset.card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ P₂.roots.card + 1 := Nat.add_le_add_right (Multiset.toFinset_card_le _) 1
        _ ≤ P₂.natDegree + 1 := Nat.add_le_add_right (Polynomial.card_roots' P₂) 1
        _ ≤ 3 := Nat.add_le_add_right hP₂_deg 1
        _ < 4 := by decide
        _ ≤ Fintype.card K := hcard4
    obtain ⟨t, ht⟩ : ∃ t : K, t ∉ insert (0 : K) P₂.roots.toFinset := by
      by_contra! h
      have hsub : (Finset.univ : Finset K) ⊆ insert (0 : K) P₂.roots.toFinset := fun k _ ↦ h k
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      omega
    have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ Finset.mem_insert_self _ _)
    have ht_eval : P₂.eval t ≠ 0 := fun hev ↦ ht (Finset.mem_insert_of_mem
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP₂_ne).mpr hev)))
    let z := x₁' + t • x₂
    have hQz : Q z ≠ 0 := by
      have heq : Q z = P₂.eval t := by
        simp only [z, P₂, QuadraticMap.map_add ⇑Q, Q.map_smul, QuadraticMap.polar_smul_right,
          QuadraticMap.polarBilin_apply_apply, smul_eq_mul, eval_add, eval_mul, eval_C, eval_pow,
          eval_X]
        ring
      rwa [heq]
    have hzu : Q.polarBilin z u = 1 := by
      dsimp only [z]
      rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        show Q.polarBilin x₁' u = 1 by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hux₁',
        show Q.polarBilin x₂ u = 0 by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hux₂,
        mul_zero, add_zero]
    have hzw : Q.polarBilin z w = t := by
      dsimp only [z]
      rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        show Q.polarBilin x₁' w = 0 by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hwx₁',
        show Q.polarBilin x₂ w = 1 by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hwx₂,
        mul_one, zero_add]
    let _ : Invertible (Q z) := invertibleOfNonzero hQz
    let u' := reflection Q z u
    have hQu'w : Q u' = Q w := by
      have hmap := (orthogonalGroupEquivIsometryEquiv Q (reflectionOrthogonal Q z)).map_app u
      rw [show (orthogonalGroupEquivIsometryEquiv Q (reflectionOrthogonal Q z) : V → V) u =
          reflection Q z u by
        rw [congrFun (coe_orthogonalGroupEquivIsometryEquiv Q _) u,
          coe_reflectionOrthogonal]] at hmap
      exact hmap.trans hQuw
    have hpol_u'w : Q.polarBilin u' w ≠ 0 := by
      have heq : Q.polarBilin u' w = t / Q z := by
        dsimp only [u']
        rw [reflection_apply_div_charTwo, map_add, LinearMap.add_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, hpol_uw, zero_add, hzu, hzw, one_div,
          inv_mul_eq_div]
      rw [heq]
      exact div_ne_zero ht0 hQz
    let _ : Invertible (Q (u' + w)) := invertibleOfNonzero (by
      rw [QuadraticMap.map_add ⇑Q, hQu'w, CharTwo.add_self_eq_zero, zero_add]
      exact hpol_u'w)
    refine ⟨reflectionOrthogonal Q (u' + w) * reflectionOrthogonal Q z,
      mul_reflectionOrthogonal_mem_dicksonKer hQ (u' + w) z, ?_⟩
    rw [Subgroup.coe_mul, mul_apply_eq_comp, coe_reflectionOrthogonal,
      coe_reflectionOrthogonal]
    exact reflection_sum_apply_of_map_eq_charTwo Q hQu'w hpol_u'w

private lemma eq_zero_or_one_of_card_two {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 2) (a : K) : a = 0 ∨ a = 1 := by
  classical
  by_contra! ha
  have h3 : ({0, 1, a} : Finset K).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [ha.2.symm]
    · simp [zero_ne_one, ha.1.symm]
  have hle : ({0, 1, a} : Finset K).card ≤ Fintype.card K := Finset.card_le_univ _
  omega

private noncomputable def spanPairBasis
    {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {u v : V} (hp : Q.polarBilin u v = 1) :
    Module.Basis (Fin 2) K (Submodule.span K ({u, v} : Set V)) :=
  let hli : LinearIndependent K ![u, v] :=
    LinearMap.BilinForm.IsAlt.linearIndependent_pair_of_apply_eq_one (isAlt_polarBilin Q)
      (by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hp)
  (Module.Basis.span hli).map
    (LinearEquiv.ofEq _ _ (congrArg (Submodule.span K) (Matrix.range_cons_cons_empty u v ![])))

private lemma spanPairBasis_zero
    {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {u v : V} (hp : Q.polarBilin u v = 1) :
    (spanPairBasis hp 0 : V) = u := by
  simp [spanPairBasis]

private lemma spanPairBasis_one
    {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {u v : V} (hp : Q.polarBilin u v = 1) :
    (spanPairBasis hp 1 : V) = v := by
  simp [spanPairBasis]

private noncomputable def isometryEquivPairOfMapEq
    {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {u₁ v₁ u₂ v₂ : V}
    (hu : Q u₁ = Q u₂) (hv : Q v₁ = Q v₂)
    (hp₁ : Q.polarBilin u₁ v₁ = 1) (hp₂ : Q.polarBilin u₂ v₂ = 1) :
    (Q.restrict (Submodule.span K {u₁, v₁})).IsometryEquiv
      (Q.restrict (Submodule.span K {u₂, v₂})) := by
  let b₁ := spanPairBasis hp₁
  let b₂ := spanPairBasis hp₂
  let L := b₁.equiv b₂ (Equiv.refl _)
  have hL_val : ∀ x : Submodule.span K ({u₁, v₁} : Set V),
      (L x : V) = b₁.repr x 0 • u₂ + b₁.repr x 1 • v₂ := fun x ↦ by
    have hx : x = b₁.repr x 0 • b₁ 0 + b₁.repr x 1 • b₁ 1 := by
      have hsum := (b₁.sum_repr x).symm
      rwa [Fin.sum_univ_two] at hsum
    calc
      (L x : V) = (L (b₁.repr x 0 • b₁ 0 + b₁.repr x 1 • b₁ 1) : V) := by rw [← hx]
      _ = b₁.repr x 0 • (b₂ 0 : V) + b₁.repr x 1 • (b₂ 1 : V) := by simp [L]
      _ = b₁.repr x 0 • u₂ + b₁.repr x 1 • v₂ := by
        rw [spanPairBasis_zero hp₂, spanPairBasis_one hp₂]
  have hx_val : ∀ x : Submodule.span K ({u₁, v₁} : Set V),
      (x : V) = b₁.repr x 0 • u₁ + b₁.repr x 1 • v₁ := fun x ↦ by
    have hx : x = b₁.repr x 0 • b₁ 0 + b₁.repr x 1 • b₁ 1 := by
      have hsum := (b₁.sum_repr x).symm
      rwa [Fin.sum_univ_two] at hsum
    calc
      (x : V) = ((b₁.repr x 0 • b₁ 0 + b₁.repr x 1 • b₁ 1 :
          Submodule.span K ({u₁, v₁} : Set V)) : V) := by rw [← hx]
      _ = b₁.repr x 0 • (b₁ 0 : V) + b₁.repr x 1 • (b₁ 1 : V) := by simp
      _ = b₁.repr x 0 • u₁ + b₁.repr x 1 • v₁ := by
        rw [spanPairBasis_zero hp₁, spanPairBasis_one hp₁]
  refine { toLinearEquiv := L, map_app' := fun x ↦ ?_ }
  change Q (L x : V) = Q (x : V)
  rw [hL_val x, hx_val x,
    eval_smul_pair_charTwo (QuadraticMap.polarBilin_apply_apply Q u₂ v₂ ▸ hp₂),
    eval_smul_pair_charTwo (QuadraticMap.polarBilin_apply_apply Q u₁ v₁ ▸ hp₁), hu, hv]

private lemma isometryEquivPairOfMapEq_apply_fst
    {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {u₁ v₁ u₂ v₂ : V}
    (hu : Q u₁ = Q u₂) (hv : Q v₁ = Q v₂)
    (hp₁ : Q.polarBilin u₁ v₁ = 1) (hp₂ : Q.polarBilin u₂ v₂ = 1)
    (hu₁ : u₁ ∈ Submodule.span K ({u₁, v₁} : Set V)) :
    (isometryEquivPairOfMapEq hu hv hp₁ hp₂ ⟨u₁, hu₁⟩ : V) = u₂ := by
  have h0 : (⟨u₁, hu₁⟩ : Submodule.span K ({u₁, v₁} : Set V)) = spanPairBasis hp₁ 0 :=
    Subtype.ext (spanPairBasis_zero hp₁).symm
  rw [h0]
  dsimp only [isometryEquivPairOfMapEq]
  change (((spanPairBasis hp₁).equiv (spanPairBasis hp₂) (Equiv.refl (Fin 2))
    (spanPairBasis hp₁ 0)) : V) = u₂
  rw [Module.Basis.equiv_apply, Equiv.refl_apply, spanPairBasis_zero hp₂]

/-- **Characteristic-2 orthogonal transitivity (all finite fields, including `𝔽₂`)**: over any
finite field `K` of characteristic `2`, `Q.IsometryEquiv Q` acts transitively on vectors of a
fixed nonzero value when `Q.polarBilin` is nondegenerate. -/
theorem exists_isometryEquiv_apply_eq_of_map_eq_charTwo
    {K V : Type*} [Field K] [Finite K] [CharP K 2] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {u w : V} (hQuw : Q u = Q w) (hu : Q u ≠ 0) :
    ∃ f : Q.IsometryEquiv Q, f u = w := by
  by_cases h4 : 4 ≤ Nat.card K
  · obtain ⟨g, _, hgu⟩ := exists_dicksonKer_apply_eq_of_map_eq_charTwo h4 hQ hQuw hu
    exact ⟨orthogonalGroupEquivIsometryEquiv Q g,
      (congrArg (fun f : V → V ↦ f u) (coe_orthogonalGroupEquivIsometryEquiv Q g)).trans hgu⟩
  · classical
    let _ : Fintype K := Fintype.ofFinite K
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨n, _, hcard⟩ := FiniteField.card (K := K) 2
    have hn1 : (n : ℕ) = 1 := by
      by_contra! hne
      have hn2 : 2 ≤ (n : ℕ) := by have := n.pos; omega
      have h4' : 4 ≤ Nat.card K := by
        rw [Nat.card_eq_fintype_card, hcard]
        exact (show 4 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) hn2)
      exact h4 h4'
    have hcard2 : Fintype.card K = 2 := by rw [hcard, hn1, pow_one]
    have hQu1 : Q u = 1 := (eq_zero_or_one_of_card_two hcard2 (Q u)).resolve_left hu
    have hQw1 : Q w = 1 := hQuw ▸ hQu1
    have hu0 : u ≠ 0 := fun h ↦ hu (by simp [h])
    have hw0 : w ≠ 0 := fun h ↦ hu (by rw [hQuw, h, map_zero])
    obtain ⟨z₁, hz₁⟩ : ∃ z₁, Q.polarBilin u z₁ ≠ 0 := by
      by_contra! h; exact hu0 (hQ.1 u h)
    obtain ⟨z₂, hz₂⟩ : ∃ z₂, Q.polarBilin w z₂ ≠ 0 := by
      by_contra! h; exact hw0 (hQ.1 w h)
    let y₁ := (Q.polarBilin u z₁)⁻¹ • z₁
    let y₂ := (Q.polarBilin w z₂)⁻¹ • z₂
    have huy₁ : Q.polarBilin u y₁ = 1 := by
      dsimp only [y₁]
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz₁]
    have hwy₂ : Q.polarBilin w y₂ = 1 := by
      dsimp only [y₂]
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz₂]
    have hli₁ : LinearIndependent K ![u, y₁] :=
      LinearMap.BilinForm.IsAlt.linearIndependent_pair_of_apply_eq_one (isAlt_polarBilin Q)
        (by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact huy₁)
    have hli₂ : LinearIndependent K ![w, y₂] :=
      LinearMap.BilinForm.IsAlt.linearIndependent_pair_of_apply_eq_one (isAlt_polarBilin Q)
        (by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hwy₂)
    have hspan_nd : ∀ {a b : V}, Q.polarBilin a b = 1 →
        (Q.restrict (Submodule.span K {a, b})).polarBilin.Nondegenerate := by
      intro a b hab
      have hli : LinearIndependent K ![a, b] :=
        LinearMap.BilinForm.IsAlt.linearIndependent_pair_of_apply_eq_one (isAlt_polarBilin Q)
          (by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hab)
      refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
        (QuadraticMap.isSymm_polarBilin (Q.restrict _)).isRefl).mpr fun x hx ↦ ?_
      have hspan : Submodule.span K (Set.range ![a, b]) = Submodule.span K {a, b} := by
        rw [Matrix.range_cons_cons_empty]
      let bW := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
      have h0 : bW 0 = ⟨a, Submodule.subset_span (by simp)⟩ := by ext; simp [bW]
      have h1 : bW 1 = ⟨b, Submodule.subset_span (by simp)⟩ := by ext; simp [bW]
      have hxa : Q.polarBilin (x : V) a = 0 := by
        have hx0 := hx (bW 0)
        rw [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply, h0] at hx0
        exact hx0
      have hxb : Q.polarBilin (x : V) b = 0 := by
        have hx1 := hx (bW 1)
        rw [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply, h1] at hx1
        exact hx1
      have hrep : (x : V) = bW.repr x 0 • a + bW.repr x 1 • b := by
        have hx' := congrArg Subtype.val (bW.sum_repr x)
        rw [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
          Submodule.coe_smul_of_tower, h0, h1] at hx'
        exact hx'.symm
      have hr0 : bW.repr x 0 = 0 := by
        have h := hxb
        rw [hrep, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
          LinearMap.smul_apply, hab, QuadraticMap.polarBilin_apply_apply, polar_self_charTwo,
          smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero] at h
        exact h
      have hr1 : bW.repr x 1 = 0 := by
        have h := hxa
        rw [hrep, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
          LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply, polar_self_charTwo,
          show Q.polarBilin b a = 1 by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hab,
          smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add] at h
        exact h
      exact Subtype.ext
        (by rw [hrep, hr0, hr1, zero_smul, zero_smul, add_zero, ZeroMemClass.coe_zero])
    let W₁₀ := Submodule.span K {u, y₁}
    let W₂₀ := Submodule.span K {w, y₂}
    have hW₁₀_nd : (Q.restrict W₁₀).polarBilin.Nondegenerate := hspan_nd huy₁
    have hW₂₀_nd : (Q.restrict W₂₀).polarBilin.Nondegenerate := hspan_nd hwy₂
    have hev := even_finrank_of_polarBilin_nondegenerate hQ
    have hpos : 0 < Module.finrank K V := Module.finrank_pos_iff.mpr ⟨⟨u, 0, hu0⟩⟩
    obtain ⟨m, hm⟩ := hev
    rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
    · have hdim2 : Module.finrank K V = 2 := by omega
      let sumEqv : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
        { toFun := fun i ↦ if i = 0 then .inl 0 else .inr 0
          invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl }
      let b₁ : Module.Basis (Fin 1 ⊕ Fin 1) K V :=
        (basisOfLinearIndependentOfCardEqFinrank hli₁ (by simp [hdim2])).reindex sumEqv
      let b₂ : Module.Basis (Fin 1 ⊕ Fin 1) K V :=
        (basisOfLinearIndependentOfCardEqFinrank hli₂ (by simp [hdim2])).reindex sumEqv
      have hb₁_inl : b₁ (.inl 0) = u := by simp [b₁, sumEqv]
      have hb₁_inr : b₁ (.inr 0) = y₁ := by simp [b₁, sumEqv]
      have hb₂_inl : b₂ (.inl 0) = w := by simp [b₂, sumEqv]
      have hb₂_inr : b₂ (.inr 0) = y₂ := by simp [b₂, sumEqv]
      have hfr₁ : Q.IsSymplecticPolarFrame (fun i ↦ b₁ (.inl i)) (fun i ↦ b₁ (.inr i)) := by
        refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
        · fin_cases i; fin_cases j
          simp [hb₁_inl, hb₁_inr, ← QuadraticMap.polarBilin_apply_apply, huy₁]
        · fin_cases i; fin_cases j; exact absurd rfl hij
        · fin_cases i; fin_cases j; exact absurd rfl hij
      have hfr₂ : Q.IsSymplecticPolarFrame (fun i ↦ b₂ (.inl i)) (fun i ↦ b₂ (.inr i)) := by
        refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
        · fin_cases i; fin_cases j
          simp [hb₂_inl, hb₂_inr, ← QuadraticMap.polarBilin_apply_apply, hwy₂]
        · fin_cases i; fin_cases j; exact absurd rfl hij
        · fin_cases i; fin_cases j; exact absurd rfl hij
      have hb_any : Q.HasSymplecticPolarBasis := ⟨1, b₁, hfr₁⟩
      have hmk := (arfInvariant_eq_mk hb_any b₁ hfr₁).symm.trans (arfInvariant_eq_mk hb_any b₂ hfr₂)
      simp only [CliffordAlgebra.arfScalar_one, hb₁_inl, hb₁_inr, hb₂_inl, hb₂_inr, hQu1, hQw1,
        one_mul] at hmk
      have hrange_bot : (ExpChar.artinSchreierHom K 2).range = ⊥ := by
        rw [AddSubgroup.eq_bot_iff_forall]
        rintro x ⟨t, rfl⟩
        rw [ExpChar.artinSchreierHom_charTwo_apply]
        rcases eq_zero_or_one_of_card_two hcard2 t with rfl | rfl
        · simp
        · simp [CharTwo.add_self_eq_zero]
      rw [QuotientAddGroup.mk'_eq_mk'] at hmk
      obtain ⟨r, hr, hrs⟩ := hmk
      rw [hrange_bot, AddSubgroup.mem_bot] at hr
      rw [hr, add_zero] at hrs
      let f := isometryEquivPairOfMapEq hQuw hrs huy₁ hwy₂
      obtain ⟨e, he⟩ := exists_isometryEquiv_extension_of_charTwo hQ hW₁₀_nd f
      refine ⟨e, ?_⟩
      have huW : u ∈ W₁₀ := Submodule.subset_span (by simp)
      exact (he ⟨u, huW⟩).trans (isometryEquivPairOfMapEq_apply_fst hQuw hrs huy₁ hwy₂ huW)
    · let P₁ := LinearMap.BilinForm.orthogonal Q.polarBilin W₁₀
      let P₂ := LinearMap.BilinForm.orthogonal Q.polarBilin W₂₀
      have hcomp₁ := isCompl_orthogonal_of_polarBilin_nondegenerate Q W₁₀ hW₁₀_nd
      have hcomp₂ := isCompl_orthogonal_of_polarBilin_nondegenerate Q W₂₀ hW₂₀_nd
      have hP₁_nd := nondegenerate_polarBilin_restrict_orthogonal hQ W₁₀ hW₁₀_nd
      have hP₂_nd := nondegenerate_polarBilin_restrict_orthogonal hQ W₂₀ hW₂₀_nd
      have hW₁₀_dim : Module.finrank K W₁₀ = 2 := by
        have hspan : Submodule.span K (Set.range ![u, y₁]) = W₁₀ := by
          rw [Matrix.range_cons_cons_empty]
        rw [← hspan, finrank_span_eq_card hli₁, Fintype.card_fin]
      have hW₂₀_dim : Module.finrank K W₂₀ = 2 := by
        have hspan : Submodule.span K (Set.range ![w, y₂]) = W₂₀ := by
          rw [Matrix.range_cons_cons_empty]
        rw [← hspan, finrank_span_eq_card hli₂, Fintype.card_fin]
      have hP₁_pos : 0 < Module.finrank K P₁ := by
        have ha := Submodule.finrank_add_eq_of_isCompl hcomp₁
        change Module.finrank K W₁₀ + Module.finrank K P₁ = Module.finrank K V at ha
        omega
      have hP₂_pos : 0 < Module.finrank K P₂ := by
        have ha := Submodule.finrank_add_eq_of_isCompl hcomp₂
        change Module.finrank K W₂₀ + Module.finrank K P₂ = Module.finrank K V at ha
        omega
      let _ : Nontrivial P₁ := Module.nontrivial_of_finrank_pos hP₁_pos
      let _ : Nontrivial P₂ := Module.nontrivial_of_finrank_pos hP₂_pos
      obtain ⟨v₁, hv₁⟩ := exists_anisotropic_of_polarBilin_nondegenerate hP₁_nd
      obtain ⟨v₂, hv₂⟩ := exists_anisotropic_of_polarBilin_nondegenerate hP₂_nd
      have hQv₁ : Q (v₁ : V) = 1 :=
        (eq_zero_or_one_of_card_two hcard2 (Q (v₁ : V))).resolve_left hv₁
      have hQv₂ : Q (v₂ : V) = 1 :=
        (eq_zero_or_one_of_card_two hcard2 (Q (v₂ : V))).resolve_left hv₂
      let y₁' : V := if Q y₁ = 1 then y₁ else y₁ + (v₁ : V)
      let y₂' : V := if Q y₂ = 1 then y₂ else y₂ + (v₂ : V)
      have hQy₁' : Q y₁' = 1 := by
        dsimp only [y₁']
        split_ifs with hy
        · exact hy
        · have hy0 : Q y₁ = 0 := (eq_zero_or_one_of_card_two hcard2 (Q y₁)).resolve_right hy
          have hpol1 : QuadraticMap.polar Q y₁ (v₁ : V) = 0 := by
            rw [← QuadraticMap.polarBilin_apply_apply]
            exact LinearMap.BilinForm.mem_orthogonal_iff.mp v₁.2 y₁
              (Submodule.subset_span (by simp))
          rw [QuadraticMap.map_add ⇑Q, hy0, hQv₁, hpol1, zero_add, add_zero]
      have hQy₂' : Q y₂' = 1 := by
        dsimp only [y₂']
        split_ifs with hy
        · exact hy
        · have hy0 : Q y₂ = 0 := (eq_zero_or_one_of_card_two hcard2 (Q y₂)).resolve_right hy
          have hpol2 : QuadraticMap.polar Q y₂ (v₂ : V) = 0 := by
            rw [← QuadraticMap.polarBilin_apply_apply]
            exact LinearMap.BilinForm.mem_orthogonal_iff.mp v₂.2 y₂
              (Submodule.subset_span (by simp))
          rw [QuadraticMap.map_add ⇑Q, hy0, hQv₂, hpol2, zero_add, add_zero]
      have huy₁' : Q.polarBilin u y₁' = 1 := by
        dsimp only [y₁']
        split_ifs
        · exact huy₁
        · have hpol1 : Q.polarBilin u (v₁ : V) = 0 :=
            LinearMap.BilinForm.mem_orthogonal_iff.mp v₁.2 u (Submodule.subset_span (by simp))
          rw [map_add, huy₁, hpol1, add_zero]
      have hwy₂' : Q.polarBilin w y₂' = 1 := by
        dsimp only [y₂']
        split_ifs
        · exact hwy₂
        · have hpol2 : Q.polarBilin w (v₂ : V) = 0 :=
            LinearMap.BilinForm.mem_orthogonal_iff.mp v₂.2 w (Submodule.subset_span (by simp))
          rw [map_add, hwy₂, hpol2, add_zero]
      let f := isometryEquivPairOfMapEq hQuw (hQy₁'.trans hQy₂'.symm) huy₁' hwy₂'
      obtain ⟨e, he⟩ := exists_isometryEquiv_extension_of_charTwo hQ (hspan_nd huy₁') f
      refine ⟨e, ?_⟩
      have huW : u ∈ Submodule.span K ({u, y₁'} : Set V) := Submodule.subset_span (by simp)
      exact (he ⟨u, huW⟩).trans
        (isometryEquivPairOfMapEq_apply_fst hQuw (hQy₁'.trans hQy₂'.symm) huy₁' hwy₂' huW)

/-- **Unified finite-field Witt transitivity (all characteristics)**: over any finite field `K`,
`Q.IsometryEquiv Q` acts transitively on vectors of a fixed nonzero value whenever `Q.polarBilin`
is nondegenerate. -/
theorem exists_isometryEquiv_apply_eq_of_map_eq_of_finite
    {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {u w : V} (hQuw : Q u = Q w) (hu : Q u ≠ 0) :
    ∃ f : Q.IsometryEquiv Q, f u = w := by
  by_cases h2 : (2 : K) = 0
  · have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    exact exists_isometryEquiv_apply_eq_of_map_eq_charTwo hQ hQuw hu
  · have : NeZero (2 : K) := ⟨h2⟩
    exact QuadraticMap.exists_isometryEquiv_apply_eq_of_map_eq Q hQuw (hQuw ▸ hu)

end Transitivity

/-! ### 2. Non-vacuity and sharpness witnesses over `ZMod 2` -/

section Witnesses

/-- Non-vacuity and Arf separation witness over `ZMod 2`: `hyperbolicPlane (ZMod 2)` and
`ellipticPlane (ZMod 2) 1` have the same dimension and identical polar bilinear forms, yet are not
isometric. -/
theorem zmod2_hyperbolic_not_equivalent_elliptic :
    ¬ (hyperbolicPlane (ZMod 2)).Equivalent (ellipticPlane (ZMod 2) 1) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro heq
  have harf :=
    ((equivalent_iff_finrank_eq_and_arfInvariant_eq_of_charTwo
      (polarBilin_hyperbolicPlane_nondegenerate (ZMod 2))
      (polarBilin_ellipticPlane_nondegenerate (1 : ZMod 2))).mp heq).2
  rw [arfInvariant_hyperbolicPlane, arfInvariant_ellipticPlane] at harf
  have h1 : (1 : ZMod 2) ∈ (ExpChar.artinSchreierHom (ZMod 2) 2).range := by
    rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.mk'_apply]
    exact harf.symm
  obtain ⟨t, ht⟩ := h1
  rw [ExpChar.artinSchreierHom_charTwo_apply] at ht
  revert ht; revert t; decide

/-- Non-vacuity witness over `ZMod 2`: the orthogonal sum of two anisotropic `ellipticPlane`s is
isometric to the orthogonal sum of two `hyperbolicPlane`s. -/
theorem zmod2_elliptic_prod_equivalent_hyperbolic_prod :
    ((ellipticPlane (ZMod 2) 1).prod (ellipticPlane (ZMod 2) 1)).Equivalent
      ((hyperbolicPlane (ZMod 2)).prod (hyperbolicPlane (ZMod 2))) :=
  equivalent_ellipticPlane_prod (ZMod 2) 1

/-- Sharpness witness for polar nondegeneracy in Witt extension: on `Fin 3 → ZMod 2` with
`Q x = x 0 * x 1 + x 2 ^ 2`, the degenerate lines `W = span {![1, 1, 0]}` and
`W' = span {![0, 0, 1]}` carry isometric restrictions of `Q`, yet no global isometry in `O(Q)`
maps `![1, 1, 0]` to `![0, 0, 1]`. -/
theorem zmod2_degenerate_subspace_witt_extension_counterexample :
    let Q : QuadraticForm (ZMod 2) (Fin 3 → ZMod 2) :=
      QuadraticMap.linMulLin
          (LinearMap.proj (R := ZMod 2) (0 : Fin 3))
          (LinearMap.proj (R := ZMod 2) (1 : Fin 3)) +
        QuadraticMap.sq.comp (LinearMap.proj (R := ZMod 2) (2 : Fin 3))
    let W := Submodule.span (ZMod 2) ({![1, 1, 0]} : Set (Fin 3 → ZMod 2))
    let W' := Submodule.span (ZMod 2) ({![0, 0, 1]} : Set (Fin 3 → ZMod 2))
    ¬ (Q.restrict W).polarBilin.Nondegenerate ∧
      Nonempty ((Q.restrict W).IsometryEquiv (Q.restrict W')) ∧
      ¬ ∃ e : Q.IsometryEquiv Q, e ![1, 1, 0] = ![0, 0, 1] := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro Q W W'
  have hQ_eval : ∀ x : Fin 3 → ZMod 2, Q x = x 0 * x 1 + x 2 ^ 2 := fun x ↦ by
    simp [Q, _root_.sq]
  have hpol_eval : ∀ x y : Fin 3 → ZMod 2,
      Q.polarBilin x y = x 0 * y 1 + x 1 * y 0 := fun x y ↦ by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hQ_eval, hQ_eval, hQ_eval]
    simp only [Pi.add_apply]
    have hsq : ∀ a b : ZMod 2, (a + b) ^ 2 = a ^ 2 + b ^ 2 := CharTwo.add_sq
    rw [hsq]; ring
  have hv1 : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ W := Submodule.subset_span rfl
  have hv2 : (![0, 0, 1] : Fin 3 → ZMod 2) ∈ W' := Submodule.subset_span rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hnd
    have h0 : (⟨![1, 1, 0], hv1⟩ : W) = 0 := hnd.1 ⟨![1, 1, 0], hv1⟩ fun y ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.2
      have hy : (y : Fin 3 → ZMod 2) = c • ![1, 1, 0] := hc.symm
      rw [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply, hy, map_smul,
        smul_eq_mul, hpol_eval]
      simp [CharTwo.add_self_eq_zero]
    have h1 := congrArg (fun x : W ↦ (x : Fin 3 → ZMod 2) 0) h0
    simp at h1
  · let u₁ : Fin 3 → ZMod 2 := ![1, 1, 0]
    let u₂ : Fin 3 → ZMod 2 := ![0, 0, 1]
    have hli1 : LinearIndependent (ZMod 2) (fun _ : Unit ↦ u₁) :=
      linearIndependent_unique_iff.mpr (by intro h; have := congrFun h 0; simp [u₁] at this)
    have hli2 : LinearIndependent (ZMod 2) (fun _ : Unit ↦ u₂) :=
      linearIndependent_unique_iff.mpr (by intro h; have := congrFun h 2; simp [u₂] at this)
    let bw1 : Module.Basis Unit (ZMod 2) W :=
      (Module.Basis.span hli1).map (LinearEquiv.ofEq _ W (by simp [W, u₁]))
    let bw2 : Module.Basis Unit (ZMod 2) W' :=
      (Module.Basis.span hli2).map (LinearEquiv.ofEq _ W' (by simp [W', u₂]))
    let L : W ≃ₗ[ZMod 2] W' := bw1.equiv bw2 (Equiv.refl _)
    refine ⟨⟨L, fun x ↦ ?_⟩⟩
    have hbw1 : (bw1 () : Fin 3 → ZMod 2) = u₁ := by simp [bw1]
    have hbw2 : (bw2 () : Fin 3 → ZMod 2) = u₂ := by simp [bw2]
    have hx : (x : Fin 3 → ZMod 2) = bw1.repr x () • u₁ := by
      have hx0 : x = bw1.repr x () • bw1 () := by simpa using (bw1.sum_repr x).symm
      calc
        (x : Fin 3 → ZMod 2) = ((bw1.repr x () • bw1 () : W) : Fin 3 → ZMod 2) := by
          rw [← hx0]
        _ = bw1.repr x () • (bw1 () : Fin 3 → ZMod 2) := by simp
        _ = bw1.repr x () • u₁ := by rw [hbw1]
    have hLx : (L x : Fin 3 → ZMod 2) = bw1.repr x () • u₂ := by
      have hx0 : x = bw1.repr x () • bw1 () := by simpa using (bw1.sum_repr x).symm
      calc
        (L x : Fin 3 → ZMod 2) = (L (bw1.repr x () • bw1 ()) : Fin 3 → ZMod 2) := by
          rw [← hx0]
        _ = bw1.repr x () • (bw2 () : Fin 3 → ZMod 2) := by simp [L]
        _ = bw1.repr x () • u₂ := by rw [hbw2]
    change Q (L x : Fin 3 → ZMod 2) = Q (x : Fin 3 → ZMod 2)
    rw [hLx, hx, Q.map_smul, Q.map_smul, hQ_eval u₁, hQ_eval u₂]
    rfl
  · rintro ⟨e, he⟩
    have hpol := e.toIsometry.polar_apply ![1, 1, 0] ![1, 0, 0]
    simp only [QuadraticMap.IsometryEquiv.toIsometry_apply] at hpol
    rw [← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply, he,
      hpol_eval, hpol_eval] at hpol
    simp at hpol

end Witnesses

end QuadraticForm
