/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RingTheory.UnimodularRow.TransvectionOrbit
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.Algebraic.Defs

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Subalgebra and Finite-Subfield Descent for Unimodular Rows over Polynomial Quotients

When `A ≃ MvPolynomial σ k ⧸ J` is a quotient of a polynomial ring over a commutative algebra `k`
over a base ring `F`, any unimodular row over `A` together with a finite generating set `G` of `J`
involves only finitely many coefficients and therefore descends to a finitely generated
`F`-subalgebra `R₀` of `k`. When `k / F` is an algebraic extension of fields, `R₀` coincides with a
finite-dimensional intermediate field `L : IntermediateField F k` (which is itself a finite field
whenever `F` is finite), reducing elementary transitivity on unimodular rows over polynomial
quotients to the case of finite base fields.

All declarations below live in the namespace `PaperLib.RingTheory.UnimodularDescent`.

## Main definitions

* `quotientBaseChangeHom`: canonical ring homomorphism
  `(MvPolynomial σ R ⧸ J₀) →+* (MvPolynomial σ S ⧸ J)` induced by `f : R →+* S` whenever
  `J₀.map (MvPolynomial.map f) ≤ J`.

## Main results

* `quotientBaseChangeHom_unique`: uniqueness of `quotientBaseChangeHom` on quotient residues.
* `elementaryRowEquiv_single_of_quotientBaseChange`: functoriality of elementary row equivalence
  with `Pi.single i 1` along `quotientBaseChangeHom`.
* `exists_fg_subalgebra_unimodular_descent`: descent of a finitely generated ideal
  `J = Ideal.span G` and unimodular row `v` over `MvPolynomial σ k ⧸ J` to a finitely generated
  `F`-subalgebra `R₀` of `k`.
* `exists_finiteDimensional_intermediateField_unimodular_descent`: refinement to a
  finite-dimensional intermediate field `L : IntermediateField F k` when `k / F` is an algebraic
  field extension.
* `exists_finite_intermediateField_unimodular_descent`: finite-subfield descent over algebraic
  extensions `k / F` of finite fields for finitely many variables `Fin r`.
* `elementaryRowEquiv_single_of_algebraic_over_finite`: direct-limit reduction to finite subfields
  for elementary transitivity on unimodular rows over `MvPolynomial (Fin r) k ⧸ J`.

## References

* T. Y. Lam, *Serre's Problem on Projective Modules*, Springer, 2006,
  DOI `10.1007/978-3-540-34575-6`, ISBN `978-3-540-23317-6`.
* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, American Mathematical
  Society, 2013, ISBN `978-0-8218-9132-2`.
* S. M. Bhatwadekar and R. Sridharan, *The Euler Class Group of a Noetherian Ring*, Compositio
  Mathematica 122 (2000), 183–222, DOI `10.1023/a:1001872132498`.
* M. K. Das, *The Euler class group of a polynomial algebra*, Journal of Algebra 264 (2003),
  582–612, DOI `10.1016/s0021-8693(03)00240-0`.
-/

public section

namespace PaperLib.RingTheory.UnimodularDescent

section BaseChange

variable {σ R S : Type*} [CommRing R] [CommRing S]

/-- Canonical ring homomorphism `(MvPolynomial σ R ⧸ J₀) →+* (MvPolynomial σ S ⧸ J)` induced by
`f : R →+* S` whenever `J₀.map (MvPolynomial.map f) ≤ J`. -/
noncomputable def quotientBaseChangeHom (f : R →+* S) {J₀ : Ideal (MvPolynomial σ R)}
    {J : Ideal (MvPolynomial σ S)} (hJ : J₀.map (MvPolynomial.map f) ≤ J) :
    (MvPolynomial σ R ⧸ J₀) →+* (MvPolynomial σ S ⧸ J) :=
  Ideal.Quotient.lift J₀ ((Ideal.Quotient.mk J).comp (MvPolynomial.map f)) fun _ hp ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (hJ (Ideal.mem_map_of_mem _ hp))

/-- Unapplied definitional equality for `quotientBaseChangeHom`. -/
theorem quotientBaseChangeHom_def (f : R →+* S) {J₀ : Ideal (MvPolynomial σ R)}
    {J : Ideal (MvPolynomial σ S)} (hJ : J₀.map (MvPolynomial.map f) ≤ J) :
    quotientBaseChangeHom f hJ =
      Ideal.Quotient.lift J₀ ((Ideal.Quotient.mk J).comp (MvPolynomial.map f)) fun _ hp ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr (hJ (Ideal.mem_map_of_mem _ hp)) := by rfl

/-- Evaluation of `quotientBaseChangeHom` on a quotient residue `Ideal.Quotient.mk J₀ p`. -/
@[simp, grind =]
theorem quotientBaseChangeHom_mk (f : R →+* S) {J₀ : Ideal (MvPolynomial σ R)}
    {J : Ideal (MvPolynomial σ S)} (hJ : J₀.map (MvPolynomial.map f) ≤ J)
    (p : MvPolynomial σ R) :
    quotientBaseChangeHom f hJ (Ideal.Quotient.mk J₀ p) =
      Ideal.Quotient.mk J (MvPolynomial.map f p) := by rfl

/-- Uniqueness of `quotientBaseChangeHom`: any ring homomorphism out of `MvPolynomial σ R ⧸ J₀`
that agrees with `Ideal.Quotient.mk J ∘ MvPolynomial.map f` on residues equals
`quotientBaseChangeHom f hJ`. -/
theorem quotientBaseChangeHom_unique (f : R →+* S) {J₀ : Ideal (MvPolynomial σ R)}
    {J : Ideal (MvPolynomial σ S)} (hJ : J₀.map (MvPolynomial.map f) ≤ J)
    (φ : (MvPolynomial σ R ⧸ J₀) →+* (MvPolynomial σ S ⧸ J))
    (hφ : ∀ p : MvPolynomial σ R,
      φ (Ideal.Quotient.mk J₀ p) = Ideal.Quotient.mk J (MvPolynomial.map f p)) :
    φ = quotientBaseChangeHom f hJ := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientBaseChangeHom_mk]
  exact hφ p

/-- Elementary row equivalence with `Pi.single i 1` pushes forward along `quotientBaseChangeHom`. -/
theorem elementaryRowEquiv_single_of_quotientBaseChange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : R →+* S) {J₀ : Ideal (MvPolynomial σ R)} {J : Ideal (MvPolynomial σ S)}
    (hJ : J₀.map (MvPolynomial.map f) ≤ J) (i : ι) {v₀ : ι → (MvPolynomial σ R ⧸ J₀)}
    (hrow : Matrix.ElementaryRowEquiv (MvPolynomial σ R ⧸ J₀) v₀ (Pi.single i 1)) :
    Matrix.ElementaryRowEquiv (MvPolynomial σ S ⧸ J) (quotientBaseChangeHom f hJ ∘ v₀)
      (Pi.single i 1) := by
  have hmap := hrow.map (quotientBaseChangeHom f hJ)
  have hsingle : (quotientBaseChangeHom f hJ) ∘ Pi.single i (1 : MvPolynomial σ R ⧸ J₀) =
      Pi.single i (1 : MvPolynomial σ S ⧸ J) := by ext j; by_cases hj : j = i <;> simp [hj]
  rwa [hsingle] at hmap

end BaseChange

section SubalgebraDescent

private noncomputable def liftPolyToSubtype {σ k : Type*} [CommRing k] {B : Set k}
    (p : MvPolynomial σ k) (hp : ∀ d : σ →₀ ℕ, p.coeff d ∈ B)
    {S : Type*} [CommRing S] (mkB : ∀ x : k, x ∈ B → S) : MvPolynomial σ S :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (mkB (p.coeff d) (hp d))

private lemma map_liftPolyToSubtype {σ k : Type*} [CommRing k] {B : Set k}
    (p : MvPolynomial σ k) (hp : ∀ d : σ →₀ ℕ, p.coeff d ∈ B)
    {S : Type*} [CommRing S] (val : S →+* k) (mkB : ∀ x : k, x ∈ B → S)
    (hval : ∀ (x : k) (hx : x ∈ B), val (mkB x hx) = x) :
    MvPolynomial.map val (liftPolyToSubtype p hp mkB) = p := by
  rw [liftPolyToSubtype, map_sum]; conv_rhs => rw [p.as_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [MvPolynomial.map_monomial, hval]

private lemma coeff_mem_of_support_subset {σ k : Type*} [CommRing k] [DecidableEq k]
    {p : MvPolynomial σ k} {C₀ : Finset k} {B : Set k} (hzero : (0 : k) ∈ B)
    (hC : (C₀ : Set k) ⊆ B) (hp : p.support.image p.coeff ⊆ C₀) (d : σ →₀ ℕ) :
    p.coeff d ∈ B := by
  by_cases hd : d ∈ p.support
  · exact hC (hp (Finset.mem_image_of_mem p.coeff hd))
  · rw [MvPolynomial.notMem_support_iff.mp hd]; exact hzero

/-- **Finitely generated subalgebra descent for unimodular rows over polynomial quotients**: if
`k` is a commutative `F`-algebra, `J = Ideal.span G` (`G` finite), and `v` is unimodular over
`MvPolynomial σ k ⧸ J`, then `(G, J, v)` descends to a finitely generated `F`-subalgebra `R₀`. -/
theorem exists_fg_subalgebra_unimodular_descent (F : Type*) {k σ : Type*} [CommRing F]
    [CommRing k] [Algebra F k] {m : ℕ} (G : Finset (MvPolynomial σ k))
    {J : Ideal (MvPolynomial σ k)} (hJ : J = Ideal.span (G : Set (MvPolynomial σ k)))
    {v : Fin (m + 1) → (MvPolynomial σ k ⧸ J)}
    (hv : Module.IsUnimodular (MvPolynomial σ k ⧸ J) v) :
    ∃ (R₀ : Subalgebra F k) (_ : R₀.FG) (G₀ : Finset (MvPolynomial σ R₀))
      (J₀ : Ideal (MvPolynomial σ R₀)) (hJ₀ : J₀.map (MvPolynomial.map R₀.val.toRingHom) = J)
      (v₀ : Fin (m + 1) → (MvPolynomial σ R₀ ⧸ J₀)),
      (MvPolynomial.map R₀.val.toRingHom) '' (G₀ : Set (MvPolynomial σ R₀)) =
          (G : Set (MvPolynomial σ k)) ∧
        J₀ = Ideal.span (G₀ : Set (MvPolynomial σ R₀)) ∧
        Module.IsUnimodular (MvPolynomial σ R₀ ⧸ J₀) v₀ ∧
        quotientBaseChangeHom R₀.val.toRingHom hJ₀.le ∘ v₀ = v ∧
        (Matrix.ElementaryRowEquiv (MvPolynomial σ R₀ ⧸ J₀) v₀ (Pi.single 0 1) →
          Matrix.ElementaryRowEquiv (MvPolynomial σ k ⧸ J) v (Pi.single 0 1)) := by
  classical
  obtain ⟨w, hw⟩ :=
    Matrix.isRightUnimodularRow_iff.mp (Matrix.isRightUnimodularRow_iff_isUnimodular.mpr hv)
  choose P hP using fun i : Fin (m + 1) ↦ Ideal.Quotient.mk_surjective (I := J) (v i)
  choose Q hQ using fun i : Fin (m + 1) ↦ Ideal.Quotient.mk_surjective (I := J) (w i)
  have hrel_mem :
      ∑ i : Fin (m + 1), P i * Q i - 1 ∈ Ideal.span (G : Set (MvPolynomial σ k)) := by
    rw [← hJ, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_sum]
    simp only [map_mul, hP, hQ]; simpa [dotProduct] using sub_eq_zero.mpr hw
  rw [← Ideal.submodule_span_eq, Submodule.mem_span_finset] at hrel_mem
  obtain ⟨H, _, hH_eq⟩ := hrel_mem
  let coeffs (p : MvPolynomial σ k) : Finset k := p.support.image p.coeff
  let C₀ : Finset k := (G.biUnion coeffs ∪ G.biUnion (fun g ↦ coeffs (H g))) ∪
    (Finset.univ.biUnion (fun i ↦ coeffs (P i)) ∪ Finset.univ.biUnion (fun i ↦ coeffs (Q i)))
  let R₀ : Subalgebra F k := Algebra.adjoin F (C₀ : Set k)
  have hG_coeff : ∀ g ∈ G, ∀ d : σ →₀ ℕ, g.coeff d ∈ (R₀ : Set k) := fun g hg ↦
    coeff_mem_of_support_subset R₀.zero_mem Algebra.subset_adjoin
      ((Finset.subset_biUnion_of_mem coeffs hg).trans
        (Finset.subset_union_left.trans Finset.subset_union_left))
  have hH_coeff : ∀ g ∈ G, ∀ d : σ →₀ ℕ, (H g).coeff d ∈ (R₀ : Set k) := fun g hg ↦
    coeff_mem_of_support_subset R₀.zero_mem Algebra.subset_adjoin
      ((Finset.subset_biUnion_of_mem (fun x ↦ coeffs (H x)) hg).trans
        (Finset.subset_union_right.trans Finset.subset_union_left))
  have hP_coeff : ∀ i : Fin (m + 1), ∀ d : σ →₀ ℕ, (P i).coeff d ∈ (R₀ : Set k) := fun i ↦
    coeff_mem_of_support_subset R₀.zero_mem Algebra.subset_adjoin
      ((Finset.subset_biUnion_of_mem (fun j ↦ coeffs (P j)) (Finset.mem_univ i)).trans
        (Finset.subset_union_left.trans Finset.subset_union_right))
  have hQ_coeff : ∀ i : Fin (m + 1), ∀ d : σ →₀ ℕ, (Q i).coeff d ∈ (R₀ : Set k) := fun i ↦
    coeff_mem_of_support_subset R₀.zero_mem Algebra.subset_adjoin
      ((Finset.subset_biUnion_of_mem (fun j ↦ coeffs (Q j)) (Finset.mem_univ i)).trans
        (Finset.subset_union_right.trans Finset.subset_union_right))
  let g₀ : ∀ g ∈ G, MvPolynomial σ R₀ := fun g hg ↦
    liftPolyToSubtype g (hG_coeff g hg) fun x hx ↦ ⟨x, hx⟩
  let h₀ : ∀ g ∈ G, MvPolynomial σ R₀ := fun g hg ↦
    liftPolyToSubtype (H g) (hH_coeff g hg) fun x hx ↦ ⟨x, hx⟩
  let P₀ : Fin (m + 1) → MvPolynomial σ R₀ := fun i ↦
    liftPolyToSubtype (P i) (hP_coeff i) fun x hx ↦ ⟨x, hx⟩
  let Q₀ : Fin (m + 1) → MvPolynomial σ R₀ := fun i ↦
    liftPolyToSubtype (Q i) (hQ_coeff i) fun x hx ↦ ⟨x, hx⟩
  let G₀ : Finset (MvPolynomial σ R₀) := G.attach.image fun x ↦ g₀ x.1 x.2
  let J₀ : Ideal (MvPolynomial σ R₀) := Ideal.span (G₀ : Set (MvPolynomial σ R₀))
  have hg₀_map : ∀ (g : MvPolynomial σ k) (hg : g ∈ G),
      MvPolynomial.map R₀.val.toRingHom (g₀ g hg) = g :=
    fun g hg ↦ map_liftPolyToSubtype g (hG_coeff g hg) _ _ fun _ _ ↦ rfl
  have hh₀_map : ∀ (g : MvPolynomial σ k) (hg : g ∈ G),
      MvPolynomial.map R₀.val.toRingHom (h₀ g hg) = H g :=
    fun g hg ↦ map_liftPolyToSubtype (H g) (hH_coeff g hg) _ _ fun _ _ ↦ rfl
  have hP₀_map : ∀ i, MvPolynomial.map R₀.val.toRingHom (P₀ i) = P i :=
    fun i ↦ map_liftPolyToSubtype (P i) (hP_coeff i) _ _ fun _ _ ↦ rfl
  have hQ₀_map : ∀ i, MvPolynomial.map R₀.val.toRingHom (Q₀ i) = Q i :=
    fun i ↦ map_liftPolyToSubtype (Q i) (hQ_coeff i) _ _ fun _ _ ↦ rfl
  have hG₀_img : (MvPolynomial.map R₀.val.toRingHom) '' (G₀ : Set (MvPolynomial σ R₀)) =
      (G : Set (MvPolynomial σ k)) := by
    ext p; simp only [G₀, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      true_and, Subtype.exists]
    refine ⟨?_, fun hp ↦ ⟨g₀ p hp, ⟨p, hp, rfl⟩, hg₀_map p hp⟩⟩
    rintro ⟨q, ⟨g, hg, rfl⟩, rfl⟩; rw [hg₀_map g hg]; exact hg
  have hJ₀_map : J₀.map (MvPolynomial.map R₀.val.toRingHom) = J := by
    rw [Ideal.map_span, hG₀_img, hJ]
  have hrel₀ : ∑ i : Fin (m + 1), P₀ i * Q₀ i - 1 =
      ∑ x ∈ G.attach, h₀ x.1 x.2 * g₀ x.1 x.2 := by
    apply MvPolynomial.map_injective R₀.val.toRingHom Subtype.val_injective
    simp only [map_sub, map_one, map_sum, map_mul, hP₀_map, hQ₀_map, hg₀_map, hh₀_map]
    rw [← hH_eq]; simpa [smul_eq_mul] using (Finset.sum_attach G fun g ↦ H g * g).symm
  let v₀ : Fin (m + 1) → (MvPolynomial σ R₀ ⧸ J₀) := fun i ↦ Ideal.Quotient.mk J₀ (P₀ i)
  let φ₀ : (Fin (m + 1) → (MvPolynomial σ R₀ ⧸ J₀)) →ₗ[MvPolynomial σ R₀ ⧸ J₀]
      (MvPolynomial σ R₀ ⧸ J₀) :=
    { toFun := fun u ↦ ∑ i : Fin (m + 1), u i * Ideal.Quotient.mk J₀ (Q₀ i)
      map_add' := fun u w ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hv₀_unimod : Module.IsUnimodular (MvPolynomial σ R₀ ⧸ J₀) v₀ := by
    refine Module.isUnimodular_of_apply_eq_one (f := φ₀) ?_
    have hmemJ₀ : ∑ i : Fin (m + 1), P₀ i * Q₀ i - 1 ∈ J₀ := by
      rw [hrel₀]
      exact Submodule.sum_mem J₀ fun x _ ↦ Ideal.mul_mem_left J₀ _ (Ideal.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach G x))))
    have hq0 : Ideal.Quotient.mk J₀ (∑ i : Fin (m + 1), P₀ i * Q₀ i - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmemJ₀
    rw [map_sub, map_one, map_sum, sub_eq_zero] at hq0
    change ∑ i : Fin (m + 1), Ideal.Quotient.mk J₀ (P₀ i) * Ideal.Quotient.mk J₀ (Q₀ i) = 1
    simpa only [← map_mul] using hq0
  have hv₀_map : quotientBaseChangeHom R₀.val.toRingHom hJ₀_map.le ∘ v₀ = v := by
    ext i; dsimp only [Function.comp_apply, v₀]; rw [quotientBaseChangeHom_mk, hP₀_map, hP]
  refine ⟨R₀, Subalgebra.fg_adjoin_finset C₀, G₀, J₀, hJ₀_map, v₀, hG₀_img, rfl, hv₀_unimod,
    hv₀_map, fun hrow ↦ ?_⟩
  rw [← hv₀_map]
  exact elementaryRowEquiv_single_of_quotientBaseChange R₀.val.toRingHom hJ₀_map.le 0 hrow

/-- **Finite-dimensional intermediate-field descent** over algebraic field extensions `k / F`. -/
theorem exists_finiteDimensional_intermediateField_unimodular_descent (F : Type*) {k σ : Type*}
    [Field F] [Field k] [Algebra F k] [Algebra.IsAlgebraic F k] {m : ℕ}
    (G : Finset (MvPolynomial σ k)) {J : Ideal (MvPolynomial σ k)}
    (hJ : J = Ideal.span (G : Set (MvPolynomial σ k)))
    {v : Fin (m + 1) → (MvPolynomial σ k ⧸ J)}
    (hv : Module.IsUnimodular (MvPolynomial σ k ⧸ J) v) :
    ∃ (L : IntermediateField F k) (_ : FiniteDimensional F L) (G₀ : Finset (MvPolynomial σ L))
      (J₀ : Ideal (MvPolynomial σ L)) (hJ₀ : J₀.map (MvPolynomial.map L.val.toRingHom) = J)
      (v₀ : Fin (m + 1) → (MvPolynomial σ L ⧸ J₀)),
      (MvPolynomial.map L.val.toRingHom) '' (G₀ : Set (MvPolynomial σ L)) =
          (G : Set (MvPolynomial σ k)) ∧
        J₀ = Ideal.span (G₀ : Set (MvPolynomial σ L)) ∧
        Module.IsUnimodular (MvPolynomial σ L ⧸ J₀) v₀ ∧
        quotientBaseChangeHom L.val.toRingHom hJ₀.le ∘ v₀ = v ∧
        (Matrix.ElementaryRowEquiv (MvPolynomial σ L ⧸ J₀) v₀ (Pi.single 0 1) →
          Matrix.ElementaryRowEquiv (MvPolynomial σ k ⧸ J) v (Pi.single 0 1)) := by
  classical
  obtain ⟨R₀, ⟨S₀, hS₀⟩, G₀, J₀, hJ₀, v₀, hG₀_img, hJ₀_eq, hv₀_uni, hv₀_map, _⟩ :=
    exists_fg_subalgebra_unimodular_descent F G hJ hv
  let L : IntermediateField F k := IntermediateField.adjoin F (S₀ : Set k)
  have hS₀_fin : Finite (S₀ : Set k) := S₀.finite_toSet
  have hfin : FiniteDimensional F L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hR₀_eq : L.toSubalgebra = R₀ := by rw [IntermediateField.adjoin_toSubalgebra, hS₀]
  let e : R₀ ≃+* L := Subalgebra.equivOfEq R₀ L.toSubalgebra hR₀_eq.symm
  have hval_comp : L.val.toRingHom.comp (e : R₀ →+* L) = R₀.val.toRingHom := by ext x; rfl
  let mapEL : MvPolynomial σ R₀ →+* MvPolynomial σ L := MvPolynomial.map (e : R₀ →+* L)
  have hmap_apply : ∀ p, MvPolynomial.map L.val.toRingHom (mapEL p) =
      MvPolynomial.map R₀.val.toRingHom p := fun p ↦ by rw [MvPolynomial.map_map, hval_comp]
  let G_L : Finset (MvPolynomial σ L) := G₀.image mapEL
  let J_L : Ideal (MvPolynomial σ L) := Ideal.span (G_L : Set (MvPolynomial σ L))
  have hGL_img : (MvPolynomial.map L.val.toRingHom) '' (G_L : Set (MvPolynomial σ L)) =
      (G : Set (MvPolynomial σ k)) := by
    rw [Finset.coe_image, ← Set.image_comp]
    have hfun : (MvPolynomial.map L.val.toRingHom) ∘ mapEL = MvPolynomial.map R₀.val.toRingHom :=
      funext hmap_apply
    rw [hfun, hG₀_img]
  have hJL_map : J_L.map (MvPolynomial.map L.val.toRingHom) = J := by
    rw [Ideal.map_span, hGL_img, hJ]
  have hJ₀_le_JL : J₀.map mapEL ≤ J_L := by
    rw [hJ₀_eq, Ideal.map_span, Ideal.span_le]; rintro _ ⟨p, hp, rfl⟩
    exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem mapEL hp))
  let qEquiv : (MvPolynomial σ R₀ ⧸ J₀) →+* (MvPolynomial σ L ⧸ J_L) :=
    quotientBaseChangeHom (e : R₀ →+* L) hJ₀_le_JL
  let v_L : Fin (m + 1) → (MvPolynomial σ L ⧸ J_L) := qEquiv ∘ v₀
  have hvL_uni : Module.IsUnimodular (MvPolynomial σ L ⧸ J_L) v_L := by
    obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hv₀_uni
    classical
    rw [LinearMap.pi_apply_eq_sum_univ] at hf
    let wL : Fin (m + 1) → (MvPolynomial σ L ⧸ J_L) :=
      fun j ↦ qEquiv (f fun k ↦ if j = k then 1 else 0)
    let φL : (Fin (m + 1) → (MvPolynomial σ L ⧸ J_L)) →ₗ[MvPolynomial σ L ⧸ J_L]
        (MvPolynomial σ L ⧸ J_L) :=
      { toFun := fun u ↦ ∑ j : Fin (m + 1), u j * wL j
        map_add' := fun u w ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by simp [smul_eq_mul, Finset.mul_sum, mul_assoc] }
    refine Module.isUnimodular_of_apply_eq_one (f := φL) ?_
    change ∑ j : Fin (m + 1), qEquiv (v₀ j) * qEquiv (f fun k ↦ if j = k then 1 else 0) = 1
    have hq : ∑ j : Fin (m + 1), qEquiv (v₀ j) * qEquiv (f fun k ↦ if j = k then 1 else 0) =
        qEquiv (∑ j : Fin (m + 1), v₀ j * f fun k ↦ if j = k then 1 else 0) := by
      rw [show qEquiv (∑ j : Fin (m + 1), v₀ j * f fun k ↦ if j = k then 1 else 0) =
          ∑ j : Fin (m + 1), qEquiv (v₀ j * f fun k ↦ if j = k then 1 else 0) from
        map_sum (qEquiv.toAddMonoidHom) _ _]
      exact Finset.sum_congr rfl fun j _ ↦ (qEquiv.map_mul _ _).symm
    have hf' : (∑ i : Fin (m + 1), v₀ i * f fun k ↦ if i = k then 1 else 0) = 1 := hf
    rw [hq, hf', qEquiv.map_one]
  have hvL_map : quotientBaseChangeHom L.val.toRingHom hJL_map.le ∘ v_L = v := by
    rw [← hv₀_map]; ext i; obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (v₀ i)
    simp only [Function.comp_apply, v_L, ← hp, qEquiv, quotientBaseChangeHom_mk]
    exact congrArg (Ideal.Quotient.mk J) (hmap_apply p)
  refine ⟨L, hfin, G_L, J_L, hJL_map, v_L, hGL_img, rfl, hvL_uni, hvL_map, fun hrow ↦ ?_⟩
  rw [← hvL_map]
  exact elementaryRowEquiv_single_of_quotientBaseChange L.val.toRingHom hJL_map.le 0 hrow

/-- **Finite-subfield descent over algebraic extensions of finite fields**: when `F` is a finite
field and `k / F` is algebraic, every unimodular row over `MvPolynomial (Fin r) k ⧸ J` descends
to a finite intermediate field `L : IntermediateField F k`
(`Finite L` and `FiniteDimensional F L`). -/
theorem exists_finite_intermediateField_unimodular_descent (F : Type*) {k : Type*} [Field F]
    [Finite F] [Field k] [Algebra F k] [Algebra.IsAlgebraic F k] {r m : ℕ}
    (J : Ideal (MvPolynomial (Fin r) k)) {v : Fin (m + 1) → (MvPolynomial (Fin r) k ⧸ J)}
    (hv : Module.IsUnimodular (MvPolynomial (Fin r) k ⧸ J) v) :
    ∃ (L : IntermediateField F k) (_ : Finite L) (_ : FiniteDimensional F L)
      (G₀ : Finset (MvPolynomial (Fin r) L)) (J₀ : Ideal (MvPolynomial (Fin r) L))
      (hJ₀ : J₀.map (MvPolynomial.map L.val.toRingHom) = J)
      (v₀ : Fin (m + 1) → (MvPolynomial (Fin r) L ⧸ J₀)),
      J₀ = Ideal.span (G₀ : Set (MvPolynomial (Fin r) L)) ∧
        Module.IsUnimodular (MvPolynomial (Fin r) L ⧸ J₀) v₀ ∧
        quotientBaseChangeHom L.val.toRingHom hJ₀.le ∘ v₀ = v ∧
        (Matrix.ElementaryRowEquiv (MvPolynomial (Fin r) L ⧸ J₀) v₀ (Pi.single 0 1) →
          Matrix.ElementaryRowEquiv (MvPolynomial (Fin r) k ⧸ J) v (Pi.single 0 1)) := by
  obtain ⟨G, hG⟩ := J.fg_of_isNoetherianRing
  obtain ⟨L, hfin_dim, G₀, J₀, hJ₀, v₀, _, hJ₀_eq, hv₀_uni, hv₀_map, hrow_imp⟩ :=
    exists_finiteDimensional_intermediateField_unimodular_descent F G hG.symm hv
  exact ⟨L, Module.finite_of_finite F, hfin_dim, G₀, J₀, hJ₀, v₀, hJ₀_eq, hv₀_uni, hv₀_map,
    hrow_imp⟩

/-- Direct-limit reduction to finite subfields for elementary transitivity on unimodular rows over
polynomial quotients `MvPolynomial (Fin r) k ⧸ J` (`F` finite, `k / F` algebraic). -/
theorem elementaryRowEquiv_single_of_algebraic_over_finite (F : Type*) {k : Type*} [Field F]
    [Finite F] [Field k] [Algebra F k] [Algebra.IsAlgebraic F k] {r m : ℕ}
    (J : Ideal (MvPolynomial (Fin r) k)) {v : Fin (m + 1) → (MvPolynomial (Fin r) k ⧸ J)}
    (hv : Module.IsUnimodular (MvPolynomial (Fin r) k ⧸ J) v)
    (hfin : ∀ (L : IntermediateField F k), Finite L →
      ∀ (J₀ : Ideal (MvPolynomial (Fin r) L))
        (v₀ : Fin (m + 1) → (MvPolynomial (Fin r) L ⧸ J₀)),
        Module.IsUnimodular (MvPolynomial (Fin r) L ⧸ J₀) v₀ →
        Matrix.ElementaryRowEquiv (MvPolynomial (Fin r) L ⧸ J₀) v₀ (Pi.single 0 1)) :
    Matrix.ElementaryRowEquiv (MvPolynomial (Fin r) k ⧸ J) v (Pi.single 0 1) := by
  obtain ⟨L, hL_fin, _, _, J₀, _, v₀, _, hv₀_uni, _, hrow_imp⟩ :=
    exists_finite_intermediateField_unimodular_descent F J hv
  exact hrow_imp (hfin L hL_fin J₀ v₀ hv₀_uni)

end SubalgebraDescent

end PaperLib.RingTheory.UnimodularDescent
