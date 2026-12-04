/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.ReesAlgebra.IntersectionAlgebra.Monomial
public import PaperLib.RingTheory.SegreSubalgebra.Basic

/-!
# Classical Geometric Overlaps for Monomial Intersection Algebras

For a commutative semiring `k` and univariate polynomial ring `R = MvPolynomial (Fin 1) k`, this
module establishes the two classical toric overlaps of monomial intersection algebras:

1. **Segre product** (Watanabe 2000, §3): `ℬ_{k[x]}((x), (x))` is canonically isomorphic over `k`
   to the Segre coordinate subalgebra `MvPolynomial.segreSubalgebra k (Fin 2) (Fin 2)` of
   `ℙ¹ × ℙ¹ ↪ ℙ³`, matching the four Segre generators `u_i v_j` (`i, j ∈ {0, 1}`) with
   `x U ^ i V ^ j`, preserving constant terms, and identifying
   `PaperLib.Ideal.intersectionAlgebraHomogeneousIdeal` with
   `MvPolynomial.SegreSubalgebra.maxIdeal k (Fin 2) (Fin 2)`.
2. **Rational normal scroll** (Watanabe–Yoshida 2005, Example 3.5): for every integer `a₁ ≥ 1`,
   `ℬ_{k[x]}((x ^ a₁), (x))` is canonically isomorphic over `k` to the rational normal scroll
   subalgebra `k[T, x T, x y T, y T, x⁻¹ y T, ..., x ^ (-(a₁ - 1)) y T]` inside
   `AddMonoidAlgebra k (Fin 3 → ℤ)` via the unimodular lattice automorphism
   `(r, s, z) ↦ (s - (a₁ - 1) r, r, z - (a₁ - 1) r)`.

## Main declarations

* `PaperLib.MvPolynomial.segreIntersectionAlgEquiv`,
  `PaperLib.MvPolynomial.segreIntersectionAlgEquiv_symm_gen`,
  `PaperLib.MvPolynomial.constantCoeff_segreIntersectionAlgEquiv`,
  `PaperLib.MvPolynomial.map_segreIntersectionAlgEquiv_homogeneousIdeal`.
* `PaperLib.MvPolynomial.rationalNormalScrollSubmonoid`,
  `PaperLib.MvPolynomial.rationalNormalScrollSubmonoid_def`,
  `PaperLib.MvPolynomial.mem_rationalNormalScrollSubmonoid_iff`,
  `PaperLib.MvPolynomial.rationalNormalScrollSubmonoidEquiv`,
  `PaperLib.MvPolynomial.rationalNormalScrollSubalgebra`,
  `PaperLib.MvPolynomial.rationalNormalScrollSubalgebra_def`,
  `PaperLib.MvPolynomial.mem_rationalNormalScrollSubalgebra_iff`,
  `PaperLib.MvPolynomial.rationalNormalScrollAlgEquiv`,
  `PaperLib.MvPolynomial.rationalNormalScrollAlgEquiv_single`,
  `PaperLib.MvPolynomial.rationalNormalScrollAlgEquiv_apply_X`,
  `PaperLib.MvPolynomial.rationalNormalScrollAlgEquiv_apply_XV`,
  `PaperLib.MvPolynomial.rationalNormalScrollAlgEquiv_apply_degU_one`.

## References

* Ezra Miller and Bernd Sturmfels, *Combinatorial Commutative Algebra*, Springer (2005),
  DOI: 10.1007/b138602.
* David A. Cox, John B. Little, and Henry K. Schenck, *Toric Varieties*,
  American Mathematical Society (2011), DOI: 10.1090/gsm/124.
* Winfried Bruns and Jürgen Herzog, *Cohen-Macaulay Rings*, Cambridge University Press (1998),
  DOI: 10.1017/cbo9780511608681.
* David Eisenbud, *Commutative Algebra*, Springer (1995),
  DOI: 10.1007/978-1-4612-5350-1.
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

private lemma addMonoidAlgebra_coeff_finsetSum {ι R M : Type*} [Semiring R]
    (s : Finset ι) (f : ι → AddMonoidAlgebra R M) (m : M) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

/-! ### Classical overlap I: Segre product `segreSubalgebra k (Fin 2) (Fin 2)` -/

section SegreOverlap

private noncomputable def segreExpOfSubmonoid
    (w : monomialIntersectionSubmonoid (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)) :
    Fin 2 ⊕ Fin 2 →₀ ℕ :=
  Finsupp.single (Sum.inl 0) (w.1 2 - w.1 0).toNat +
    Finsupp.single (Sum.inl 1) (w.1 0).toNat +
    Finsupp.single (Sum.inr 0) (w.1 2 - w.1 1).toNat +
    Finsupp.single (Sum.inr 1) (w.1 1).toNat

private lemma degLeft_segreExpOfSubmonoid
    (w : monomialIntersectionSubmonoid (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)) :
    degLeft (segreExpOfSubmonoid w) = (w.1 2).toNat := by
  have hw := mem_monomialIntersectionSubmonoid_iff.mp w.2
  have _h0 : 0 ≤ w.1 0 := hw.1
  have hz : w.1 0 ≤ w.1 2 := by simpa [Fin.addNat] using (hw.2.2 0).1
  simp only [segreExpOfSubmonoid, map_add, degLeft_single_inl, degLeft_single_inr, add_zero]
  omega

private lemma degRight_segreExpOfSubmonoid
    (w : monomialIntersectionSubmonoid (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)) :
    degRight (segreExpOfSubmonoid w) = (w.1 2).toNat := by
  have hw := mem_monomialIntersectionSubmonoid_iff.mp w.2
  have _h1 : 0 ≤ w.1 1 := hw.2.1
  have hz : w.1 1 ≤ w.1 2 := by simpa [Fin.addNat] using (hw.2.2 0).2
  simp only [segreExpOfSubmonoid, map_add, degRight_single_inl, degRight_single_inr, zero_add]
  omega

private lemma segreExpOfSubmonoid_zero : segreExpOfSubmonoid 0 = 0 := by
  ext v
  rcases v with i | j
  · fin_cases i <;> simp [segreExpOfSubmonoid]
  · fin_cases j <;> simp [segreExpOfSubmonoid]

private lemma segreExpOfSubmonoid_add
    (u v : monomialIntersectionSubmonoid (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)) :
    segreExpOfSubmonoid (u + v) = segreExpOfSubmonoid u + segreExpOfSubmonoid v := by
  have hu := mem_monomialIntersectionSubmonoid_iff.mp u.2
  have hv := mem_monomialIntersectionSubmonoid_iff.mp v.2
  have _hu0 := hu.1; have _hu1 := hu.2.1; have _hv0 := hv.1; have _hv1 := hv.2.1
  have huz0 : u.1 0 ≤ u.1 2 := by simpa [Fin.addNat] using (hu.2.2 0).1
  have huz1 : u.1 1 ≤ u.1 2 := by simpa [Fin.addNat] using (hu.2.2 0).2
  have hvz0 : v.1 0 ≤ v.1 2 := by simpa [Fin.addNat] using (hv.2.2 0).1
  have hvz1 : v.1 1 ≤ v.1 2 := by simpa [Fin.addNat] using (hv.2.2 0).2
  ext x
  rcases x with i | j
  · fin_cases i <;> simp [segreExpOfSubmonoid] <;> omega
  · fin_cases j <;> simp [segreExpOfSubmonoid] <;> omega

private def submonoidOfSegreExp (m : Fin 2 ⊕ Fin 2 →₀ ℕ) : Fin 3 → ℤ :=
  ![(m (Sum.inl 1) : ℤ), (m (Sum.inr 1) : ℤ), (degLeft m : ℤ)]

private lemma submonoidOfSegreExp_mem {m : Fin 2 ⊕ Fin 2 →₀ ℕ} (hm : degLeft m = degRight m) :
    submonoidOfSegreExp m ∈
      monomialIntersectionSubmonoid (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) := by
  rw [mem_monomialIntersectionSubmonoid_iff]
  refine ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, fun i ↦ ?_⟩
  fin_cases i
  simp only [submonoidOfSegreExp, Fin.addNat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_one, one_mul]
  exact ⟨Nat.cast_le.mpr (le_degLeft 1 m), Nat.cast_le.mpr (hm ▸ le_degRight 1 m)⟩

private lemma submonoidOfSegreExp_segreExpOfSubmonoid
    (w : monomialIntersectionSubmonoid (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)) :
    submonoidOfSegreExp (segreExpOfSubmonoid w) = w.1 := by
  have hw := mem_monomialIntersectionSubmonoid_iff.mp w.2
  have h0 := hw.1; have h1 := hw.2.1
  have hz := coord_nonneg_of_mem_monomialIntersectionSubmonoid w.2 2
  funext j
  fin_cases j
  · simp [submonoidOfSegreExp, segreExpOfSubmonoid, Int.toNat_of_nonneg h0]
  · simp [submonoidOfSegreExp, segreExpOfSubmonoid, Int.toNat_of_nonneg h1]
  · change (degLeft (segreExpOfSubmonoid w) : ℤ) = w.1 2
    rw [degLeft_segreExpOfSubmonoid, Int.toNat_of_nonneg hz]

private lemma segreExpOfSubmonoid_submonoidOfSegreExp {m : Fin 2 ⊕ Fin 2 →₀ ℕ}
    (hm : degLeft m = degRight m) :
    segreExpOfSubmonoid ⟨submonoidOfSegreExp m, submonoidOfSegreExp_mem hm⟩ = m := by
  have hL : degLeft m = m (Sum.inl 0) + m (Sum.inl 1) := by
    rw [degLeft_eq_sum, Fin.sum_univ_two]
  have hR : degRight m = m (Sum.inr 0) + m (Sum.inr 1) := by
    rw [degRight_eq_sum, Fin.sum_univ_two]
  ext x
  rcases x with i | j
  · fin_cases i
    · simp [segreExpOfSubmonoid, submonoidOfSegreExp]; omega
    · simp [segreExpOfSubmonoid, submonoidOfSegreExp]
  · fin_cases j
    · simp [segreExpOfSubmonoid, submonoidOfSegreExp]; omega
    · simp [segreExpOfSubmonoid, submonoidOfSegreExp]

private noncomputable def addMonoidAlgebraToSegre (k : Type*) [CommSemiring k] :
    AddMonoidAlgebra k
        (monomialIntersectionSubmonoid (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)) →ₐ[k]
      segreSubalgebra k (Fin 2) (Fin 2) :=
  AddMonoidAlgebra.lift k _ _
    { toFun := fun w ↦
        ⟨monomial (segreExpOfSubmonoid w.toAdd) (1 : k),
          monomial_mem_segreSubalgebra 1
            ((degLeft_segreExpOfSubmonoid w.toAdd).trans
              (degRight_segreExpOfSubmonoid w.toAdd).symm)⟩
      map_one' := Subtype.ext <| by
        change monomial (segreExpOfSubmonoid 0) (1 : k) = 1
        rw [segreExpOfSubmonoid_zero, monomial_zero', map_one]
      map_mul' := fun u v ↦ Subtype.ext <| by
        change monomial (segreExpOfSubmonoid (u.toAdd + v.toAdd)) (1 : k) =
          monomial (segreExpOfSubmonoid u.toAdd) 1 * monomial (segreExpOfSubmonoid v.toAdd) 1
        rw [segreExpOfSubmonoid_add, monomial_mul_monomial, mul_one] }

private noncomputable def segreToAddMonoidAlgebra (k : Type*) [CommSemiring k]
    (p : segreSubalgebra k (Fin 2) (Fin 2)) :
    AddMonoidAlgebra k
      (monomialIntersectionSubmonoid (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)) := by
  classical
  exact ∑ m ∈ p.1.support,
    if h : degLeft m = degRight m then
      AddMonoidAlgebra.single ⟨submonoidOfSegreExp m, submonoidOfSegreExp_mem h⟩ (p.1.coeff m)
    else 0

private lemma addMonoidAlgebraToSegre_single (k : Type*) [CommSemiring k]
    (w : monomialIntersectionSubmonoid (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)) (c : k) :
    (addMonoidAlgebraToSegre k (AddMonoidAlgebra.single w c) : MvPolynomial (Fin 2 ⊕ Fin 2) k) =
      monomial (segreExpOfSubmonoid w) c := by
  rw [addMonoidAlgebraToSegre, AddMonoidAlgebra.lift_single]
  change c • monomial (segreExpOfSubmonoid w) (1 : k) = _
  rw [smul_monomial, smul_eq_mul, mul_one]

private lemma segreToAddMonoidAlgebra_coeff (k : Type*) [CommSemiring k]
    (q : segreSubalgebra k (Fin 2) (Fin 2))
    (w : monomialIntersectionSubmonoid (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)) :
    (segreToAddMonoidAlgebra k q).coeff w = q.1.coeff (segreExpOfSubmonoid w) := by
  classical
  unfold segreToAddMonoidAlgebra
  rw [addMonoidAlgebra_coeff_finsetSum]
  have hterm : ∀ m,
      (if h : degLeft m = degRight m then
          AddMonoidAlgebra.single ⟨submonoidOfSegreExp m, submonoidOfSegreExp_mem h⟩ (q.1.coeff m)
        else 0).coeff w =
        if m = segreExpOfSubmonoid w then q.1.coeff m else 0 := fun m ↦ by
    by_cases hm : m = segreExpOfSubmonoid w
    · subst hm
      have hdeg : degLeft (segreExpOfSubmonoid w) = degRight (segreExpOfSubmonoid w) :=
        (degLeft_segreExpOfSubmonoid w).trans (degRight_segreExpOfSubmonoid w).symm
      rw [dite_eq_left hdeg, ite_eq_left rfl, AddMonoidAlgebra.coeff_single,
        show (⟨submonoidOfSegreExp (segreExpOfSubmonoid w), submonoidOfSegreExp_mem hdeg⟩ :
          monomialIntersectionSubmonoid (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)) = w from
            Subtype.ext (submonoidOfSegreExp_segreExpOfSubmonoid w),
        Finsupp.single_eq_same]
    · rw [ite_eq_right hm]
      by_cases hdeg : degLeft m = degRight m
      · rw [dite_eq_left hdeg, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
        intro heq; apply hm
        have := congrArg segreExpOfSubmonoid heq
        rw [segreExpOfSubmonoid_submonoidOfSegreExp hdeg] at this
        exact this.symm
      · rw [dite_eq_right hdeg]; simp
  simp_rw [hterm, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · exact (notMem_support_iff.mp hm).symm

private lemma addMonoidAlgebraToSegre_bijective (k : Type*) [CommSemiring k] :
    Function.Bijective (addMonoidAlgebraToSegre k) := by
  classical
  refine Function.bijective_iff_has_inverse.mpr ⟨segreToAddMonoidAlgebra k, ?_, ?_⟩
  · intro g
    induction g using AddMonoidAlgebra.induction with
    | zero => ext w; rw [map_zero, segreToAddMonoidAlgebra_coeff]; simp
    | single_add u c p _ _ ih =>
      ext w
      rw [segreToAddMonoidAlgebra_coeff, map_add, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        addMonoidAlgebraToSegre_single, coeff_monomial]
      have hp : (addMonoidAlgebraToSegre k p).1.coeff (segreExpOfSubmonoid w) = p.coeff w := by
        rw [← segreToAddMonoidAlgebra_coeff, ih]
      rw [hp]
      by_cases huw : u = w
      · subst huw; simp [AddMonoidAlgebra.coeff_single]
      · have hne : segreExpOfSubmonoid u ≠ segreExpOfSubmonoid w := fun h ↦ huw <| Subtype.ext <|
          by rw [← submonoidOfSegreExp_segreExpOfSubmonoid u,
              ← submonoidOfSegreExp_segreExpOfSubmonoid w, h]
        rw [ite_eq_right hne, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne (Ne.symm huw)]
  · intro p
    apply Subtype.ext
    unfold segreToAddMonoidAlgebra
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    conv_rhs => rw [p.1.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hdeg : degLeft m = degRight m := by
      by_contra hne
      exact mem_support_iff.mp hm (mem_segreSubalgebra_iff_coeff.mp p.2 m hne)
    rw [dite_eq_left hdeg, addMonoidAlgebraToSegre_single,
      segreExpOfSubmonoid_submonoidOfSegreExp hdeg]

/-- Canonical `k`-algebra isomorphism identifying the intersection algebra
`ℬ_{k[x]}((x), (x))` with the Segre coordinate subalgebra
`MvPolynomial.segreSubalgebra k (Fin 2) (Fin 2)` of `ℙ¹ × ℙ¹ ↪ ℙ³` (Watanabe 2000, §3). -/
noncomputable def segreIntersectionAlgEquiv (k : Type*) [CommSemiring k] :
    PaperLib.Ideal.intersectionAlgebra (finMonomialIdeal k (fun _ : Fin 1 ↦ 1))
        (finMonomialIdeal k (fun _ : Fin 1 ↦ 1)) ≃ₐ[k]
      segreSubalgebra k (Fin 2) (Fin 2) :=
  (finMonomialIntersectionAlgEquiv k (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)).trans
    (AlgEquiv.ofBijective (addMonoidAlgebraToSegre k) (addMonoidAlgebraToSegre_bijective k))

/-- Under `segreIntersectionAlgEquiv`, the four Segre generators `u_i v_j` correspond to the four
monomial generators `x U ^ i V ^ j` (`i, j ∈ {0, 1}`). -/
@[simp]
theorem segreIntersectionAlgEquiv_symm_gen (k : Type*) [CommSemiring k] (i j : Fin 2) :
    ((segreIntersectionAlgEquiv k).symm (SegreSubalgebra.gen i j) :
        MvPolynomial (Fin 2) (MvPolynomial (Fin 1) k)) =
      monomial (Finsupp.single 0 i.val + Finsupp.single 1 j.val) (X 0) := by
  let w : monomialIntersectionSubmonoid (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) :=
    ⟨![(i.val : ℤ), (j.val : ℤ), 1], mem_monomialIntersectionSubmonoid_iff.mpr <| by
      refine ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, fun r ↦ ?_⟩
      fin_cases r
      change (1 : ℤ) * (i.val : ℤ) ≤ 1 ∧ (1 : ℤ) * (j.val : ℤ) ≤ 1
      have := i.isLt; have := j.isLt
      exact ⟨by omega, by omega⟩⟩
  have hseg : segreExpOfSubmonoid w = segreExponent (i, j) := by
    ext x
    rcases x with a | b
    · fin_cases i <;> fin_cases j <;> fin_cases a <;>
        simp [segreExpOfSubmonoid, segreExponent_def, w]
    · fin_cases i <;> fin_cases j <;> fin_cases b <;>
        simp [segreExpOfSubmonoid, segreExponent_def, w]
  have hgen : addMonoidAlgebraToSegre k (AddMonoidAlgebra.single w 1) =
      SegreSubalgebra.gen i j := by
    apply Subtype.ext
    rw [addMonoidAlgebraToSegre_single, hseg, SegreSubalgebra.coe_gen, segreGen_eq_monomial]
  have hsymm : (segreIntersectionAlgEquiv k).symm (SegreSubalgebra.gen i j) =
      (finMonomialIntersectionAlgEquiv k (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)).symm
        (AddMonoidAlgebra.single w 1) := by
    apply (segreIntersectionAlgEquiv k).injective
    rw [AlgEquiv.apply_symm_apply]
    change _ = addMonoidAlgebraToSegre k
      ((finMonomialIntersectionAlgEquiv k _ _)
        ((finMonomialIntersectionAlgEquiv k _ _).symm (AddMonoidAlgebra.single w 1)))
    rw [AlgEquiv.apply_symm_apply, hgen]
  rw [hsymm, finMonomialIntersectionAlgEquiv_symm_single]
  have h1 : (Finsupp.single (0 : Fin 2) (w.1 0).toNat + Finsupp.single (1 : Fin 2) (w.1 1).toNat) =
      Finsupp.single 0 i.val + Finsupp.single 1 j.val := by simp [w]
  have h2 : (Finsupp.equivFunOnFinite.symm fun r : Fin 1 ↦ (w.1 (Fin.addNat r 2)).toNat) =
      Finsupp.single (0 : Fin 1) 1 := by
    apply Finsupp.ext; intro r; fin_cases r; simp [w, Fin.addNat]
  rw [h1, h2, X]

/-- `segreIntersectionAlgEquiv` preserves constant coefficients. -/
theorem constantCoeff_segreIntersectionAlgEquiv (k : Type*) [CommSemiring k]
    (f : PaperLib.Ideal.intersectionAlgebra (finMonomialIdeal k (fun _ : Fin 1 ↦ 1))
      (finMonomialIdeal k (fun _ : Fin 1 ↦ 1))) :
    constantCoeff (segreIntersectionAlgEquiv k f : MvPolynomial (Fin 2 ⊕ Fin 2) k) =
      constantCoeff ((f : MvPolynomial (Fin 2) (MvPolynomial (Fin 1) k)).coeff 0) := by
  let g := finMonomialIntersectionAlgEquiv k (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) f
  have h0 : constantCoeff (addMonoidAlgebraToSegre k g : MvPolynomial (Fin 2 ⊕ Fin 2) k) =
      g.coeff 0 := by
    induction g using AddMonoidAlgebra.induction with
    | zero => simp
    | single_add u c p _ _ ih =>
      rw [map_add, Subalgebra.coe_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
        addMonoidAlgebraToSegre_single, constantCoeff_eq, coeff_monomial]
      by_cases hu : u = 0
      · subst hu; simp [segreExpOfSubmonoid_zero, AddMonoidAlgebra.coeff_single]
      · have hne : segreExpOfSubmonoid u ≠ 0 := fun h ↦ hu <| Subtype.ext <| by
          have := submonoidOfSegreExp_segreExpOfSubmonoid u
          rw [h] at this
          funext j; fin_cases j <;> simp [← this, submonoidOfSegreExp]
        rw [ite_eq_right hne, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne (Ne.symm hu)]
  rw [← finMonomialIntersectionAlgEquiv_apply_zero k _ _ f]
  exact h0

/-- `segreIntersectionAlgEquiv` maps the homogeneous maximal ideal
`PaperLib.Ideal.intersectionAlgebraHomogeneousIdeal` onto
`MvPolynomial.SegreSubalgebra.maxIdeal`. -/
theorem map_segreIntersectionAlgEquiv_homogeneousIdeal (k : Type*) [CommSemiring k] :
    (PaperLib.Ideal.intersectionAlgebraHomogeneousIdeal
        (finMonomialIdeal k (fun _ : Fin 1 ↦ 1))
        (finMonomialIdeal k (fun _ : Fin 1 ↦ 1))).map
        (segreIntersectionAlgEquiv k).toRingHom =
      SegreSubalgebra.maxIdeal k (Fin 2) (Fin 2) := by
  let e := segreIntersectionAlgEquiv k
  ext p
  rw [SegreSubalgebra.mem_maxIdeal_iff]
  constructor
  · intro hp
    have hmem : e.symm p ∈ PaperLib.Ideal.intersectionAlgebraHomogeneousIdeal
        (finMonomialIdeal k (fun _ : Fin 1 ↦ 1))
        (finMonomialIdeal k (fun _ : Fin 1 ↦ 1)) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨y, hy, rfl⟩; simpa [e] using hy
      · simp
      · intro x₁ x₂ _ _ hx₁ hx₂; rw [map_add]; exact add_mem hx₁ hx₂
      · intro c x₁ _ hx₁; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx₁
    have h0 := PaperLib.Ideal.mem_intersectionAlgebraHomogeneousIdeal_iff.mp hmem
    simpa [e, h0] using constantCoeff_segreIntersectionAlgEquiv k (e.symm p)
  · intro hp0
    have hmem : e.symm p ∈ PaperLib.Ideal.intersectionAlgebraHomogeneousIdeal
        (finMonomialIdeal k (fun _ : Fin 1 ↦ 1))
        (finMonomialIdeal k (fun _ : Fin 1 ↦ 1)) := by
      rw [PaperLib.Ideal.mem_intersectionAlgebraHomogeneousIdeal_iff]
      simpa [e, hp0] using (constantCoeff_segreIntersectionAlgEquiv k (e.symm p)).symm
    rw [show p = e (e.symm p) from (e.apply_symm_apply p).symm]
    exact Ideal.mem_map_of_mem e.toRingHom hmem

end SegreOverlap

/-! ### Classical overlap II: Rational normal scroll `rationalNormalScrollSubalgebra` -/

section RationalNormalScroll

/-- The additive exponent submonoid of `Fin 3 → ℤ` (coordinates `(e_x, e_y, e_T)`) generated by
`T`, `x T`, `x y T`, and `x ^ (-j) y T` for `0 ≤ j < a₁`. -/
def rationalNormalScrollSubmonoid (a₁ : ℕ) : AddSubmonoid (Fin 3 → ℤ) :=
  AddSubmonoid.closure
    ({![(0 : ℤ), 0, 1], ![1, 0, 1], ![1, 1, 1]} ∪
      Set.range (fun j : Fin a₁ ↦ ![-(j : ℤ), 1, 1]))

/-- Definitional closure identity for `PaperLib.MvPolynomial.rationalNormalScrollSubmonoid`. -/
theorem rationalNormalScrollSubmonoid_def (a₁ : ℕ) :
    rationalNormalScrollSubmonoid a₁ =
      AddSubmonoid.closure
        ({![(0 : ℤ), 0, 1], ![1, 0, 1], ![1, 1, 1]} ∪
          Set.range (fun j : Fin a₁ ↦ ![-(j : ℤ), 1, 1])) := (rfl)

/-- Explicit inequality characterization of `rationalNormalScrollSubmonoid a₁` for `1 ≤ a₁`:
`u = (e_x, e_y, e_T)` lies in the submonoid iff `0 ≤ e_y ≤ e_T` and `-(a₁ - 1) e_y ≤ e_x ≤ e_T`. -/
theorem mem_rationalNormalScrollSubmonoid_iff {a₁ : ℕ} (ha₁ : 1 ≤ a₁) {u : Fin 3 → ℤ} :
    u ∈ rationalNormalScrollSubmonoid a₁ ↔
      0 ≤ u 1 ∧ u 1 ≤ u 2 ∧ -(((a₁ : ℤ) - 1) * u 1) ≤ u 0 ∧ u 0 ≤ u 2 := by
  let m : ℤ := (a₁ : ℤ) - 1
  have hm : 0 ≤ m := by omega
  constructor
  · intro hu
    refine AddSubmonoid.closure_induction
      (motive := fun w _ ↦ 0 ≤ w 1 ∧ w 1 ≤ w 2 ∧ -(m * w 1) ≤ w 0 ∧ w 0 ≤ w 2)
      ?_ (by simp) ?_ hu
    · rintro w ((rfl | rfl | rfl) | ⟨j, rfl⟩)
      · simp
      · simp
      · refine ⟨by decide, by decide, ?_, by decide⟩; change -(m * 1) ≤ 1; omega
      · refine ⟨by simp, by simp, ?_, ?_⟩
        · change -(m * 1) ≤ -(j.val : ℤ); have := j.isLt; omega
        · change -(j.val : ℤ) ≤ 1; omega
    · intro x y _ _ hx hy
      refine ⟨add_nonneg hx.1 hy.1, add_le_add hx.2.1 hy.2.1, ?_, add_le_add hx.2.2.2 hy.2.2.2⟩
      simp only [Pi.add_apply]; nlinarith [hx.2.2.1, hy.2.2.1]
  · have haux : ∀ (k : ℕ) (x t : ℤ),
        (k : ℤ) ≤ t → -(m * k) ≤ x → x ≤ t →
          ![x, (k : ℤ), t] ∈ rationalNormalScrollSubmonoid a₁ := by
      intro k
      induction k with
      | zero =>
        intro x t _ht hxlo hxhi
        have h0 : ![(0 : ℤ), 0, 1] ∈ rationalNormalScrollSubmonoid a₁ :=
          AddSubmonoid.subset_closure (Or.inl (Or.inl rfl))
        have h1 : ![(1 : ℤ), 0, 1] ∈ rationalNormalScrollSubmonoid a₁ :=
          AddSubmonoid.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
        have hx0 : 0 ≤ x := by simpa using hxlo
        have heq : ![x, ((0 : ℕ) : ℤ), t] =
            x.toNat • ![(1 : ℤ), 0, 1] + (t - x).toNat • ![(0 : ℤ), 0, 1] := by
          funext j; fin_cases j <;> simp <;> omega
        rw [heq]; exact add_mem (nsmul_mem h1 _) (nsmul_mem h0 _)
      | succ k ih =>
        intro x t ht hxlo hxhi
        let c : ℤ := min 1 (x + m * k)
        have hc_le1 : c ≤ 1 := min_le_left _ _
        have hc_ge : -m ≤ c := le_min (by omega) (by push_cast at hxlo; nlinarith)
        have hstep : ![c, 1, 1] ∈ rationalNormalScrollSubmonoid a₁ := by
          by_cases hc1 : c = 1
          · rw [hc1]; exact AddSubmonoid.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
          · have hlt : (-c).toNat < a₁ := by omega
            let j : Fin a₁ := ⟨(-c).toNat, hlt⟩
            have hmem : ![-(j : ℤ), 1, 1] ∈ rationalNormalScrollSubmonoid a₁ :=
              AddSubmonoid.subset_closure (Or.inr ⟨j, rfl⟩)
            have heq : ![-(j : ℤ), 1, 1] = ![c, 1, 1] := by
              funext idx; fin_cases idx <;> simp [j]; omega
            rwa [heq] at hmem
        have hrem : ![(x - c), (k : ℤ), t - 1] ∈ rationalNormalScrollSubmonoid a₁ :=
          ih (x - c) (t - 1) (by push_cast at ht; omega)
            (by have : c ≤ x + m * k := min_le_right _ _; omega)
            (by
              have hmk : 0 ≤ m * k := mul_nonneg hm (Nat.cast_nonneg k)
              have ht1 : 1 ≤ t := by push_cast at ht; omega
              have : x - (t - 1) ≤ c := le_min (by omega) (by omega)
              omega)
        have hsum : ![x, ((k + 1 : ℕ) : ℤ), t] = ![c, 1, 1] + ![(x - c), (k : ℤ), t - 1] := by
          funext idx; fin_cases idx <;> simp; omega
        rw [hsum]; exact add_mem hstep hrem
    rintro ⟨hy0, hyt, hxlo, hxhi⟩
    have heq : u = ![u 0, ((u 1).toNat : ℤ), u 2] := by
      funext idx; fin_cases idx <;> simp; omega
    rw [heq]
    exact haux (u 1).toNat (u 0) (u 2) (by omega) (by rw [Int.toNat_of_nonneg hy0]; exact hxlo) hxhi

private def scrollLatticeEquiv (a₁ : ℕ) : (Fin 3 → ℤ) ≃+ (Fin 3 → ℤ) where
  toFun w := ![w 1 - ((a₁ : ℤ) - 1) * w 0, w 0, w 2 - ((a₁ : ℤ) - 1) * w 0]
  invFun u := ![u 1, u 0 + ((a₁ : ℤ) - 1) * u 1, u 2 + ((a₁ : ℤ) - 1) * u 1]
  left_inv w := by funext j; fin_cases j <;> simp
  right_inv u := by funext j; fin_cases j <;> simp
  map_add' u v := by funext j; fin_cases j <;> simp <;> ring

/-- Unimodular additive monoid isomorphism between `monomialIntersectionSubmonoid ![a₁] ![1]` and
`rationalNormalScrollSubmonoid a₁` for `1 ≤ a₁`. -/
def rationalNormalScrollSubmonoidEquiv (a₁ : ℕ) (ha₁ : 1 ≤ a₁) :
    monomialIntersectionSubmonoid (fun _ : Fin 1 ↦ a₁) (fun _ : Fin 1 ↦ 1) ≃+
      rationalNormalScrollSubmonoid a₁ where
  toFun w := ⟨scrollLatticeEquiv a₁ w.1, by
    rw [mem_rationalNormalScrollSubmonoid_iff ha₁]
    have hw := mem_monomialIntersectionSubmonoid_iff.mp w.2
    have h0 := hw.1; have _h1 := hw.2.1
    have ha : (a₁ : ℤ) * w.1 0 ≤ w.1 2 := (hw.2.2 0).1
    have hb : w.1 1 ≤ w.1 2 := by simpa using (hw.2.2 0).2
    have hs0 : scrollLatticeEquiv a₁ w.1 0 = w.1 1 - ((a₁ : ℤ) - 1) * w.1 0 := rfl
    have hs1 : scrollLatticeEquiv a₁ w.1 1 = w.1 0 := rfl
    have hs2 : scrollLatticeEquiv a₁ w.1 2 = w.1 2 - ((a₁ : ℤ) - 1) * w.1 0 := rfl
    rw [hs0, hs1, hs2]
    exact ⟨h0, by linarith, by linarith, by linarith⟩⟩
  invFun u := ⟨(scrollLatticeEquiv a₁).symm u.1, mem_monomialIntersectionSubmonoid_iff.mpr <| by
    obtain ⟨hy0, hyt, hxlo, hxhi⟩ := (mem_rationalNormalScrollSubmonoid_iff ha₁).mp u.2
    have h0 : (scrollLatticeEquiv a₁).symm u.1 0 = u.1 1 := rfl
    have h1 : (scrollLatticeEquiv a₁).symm u.1 1 = u.1 0 + ((a₁ : ℤ) - 1) * u.1 1 := rfl
    have h2 : (scrollLatticeEquiv a₁).symm u.1 2 = u.1 2 + ((a₁ : ℤ) - 1) * u.1 1 := rfl
    refine ⟨by linarith, by linarith, fun i ↦ ?_⟩
    fin_cases i
    change (a₁ : ℤ) * (scrollLatticeEquiv a₁).symm u.1 0 ≤ (scrollLatticeEquiv a₁).symm u.1 2 ∧
      (1 : ℤ) * (scrollLatticeEquiv a₁).symm u.1 1 ≤ (scrollLatticeEquiv a₁).symm u.1 2
    rw [h0, h1, h2]
    exact ⟨by linarith, by linarith⟩⟩
  left_inv w := Subtype.ext ((scrollLatticeEquiv a₁).left_inv w.1)
  right_inv u := Subtype.ext ((scrollLatticeEquiv a₁).right_inv u.1)
  map_add' u v := Subtype.ext ((scrollLatticeEquiv a₁).map_add u.1 v.1)

@[simp, grind =]
theorem coe_rationalNormalScrollSubmonoidEquiv_apply (a₁ : ℕ) (ha₁ : 1 ≤ a₁)
    (w : monomialIntersectionSubmonoid (fun _ : Fin 1 ↦ a₁) (fun _ : Fin 1 ↦ 1)) :
    (rationalNormalScrollSubmonoidEquiv a₁ ha₁ w : Fin 3 → ℤ) =
      ![w.1 1 - ((a₁ : ℤ) - 1) * w.1 0, w.1 0, w.1 2 - ((a₁ : ℤ) - 1) * w.1 0] := (rfl)

@[simp, grind =]
theorem coe_rationalNormalScrollSubmonoidEquiv_symm_apply (a₁ : ℕ) (ha₁ : 1 ≤ a₁)
    (u : rationalNormalScrollSubmonoid a₁) :
    ((rationalNormalScrollSubmonoidEquiv a₁ ha₁).symm u : Fin 3 → ℤ) =
      ![u.1 1, u.1 0 + ((a₁ : ℤ) - 1) * u.1 1, u.1 2 + ((a₁ : ℤ) - 1) * u.1 1] := (rfl)

/-- The rational normal scroll coordinate subalgebra
`k[T, x T, x y T, y T, x⁻¹ y T, ..., x ^ (-(a₁ - 1)) y T] ⊆ k[x^{±1}, y^{±1}, T^{±1}]`
(Watanabe–Yoshida 2005). -/
noncomputable def rationalNormalScrollSubalgebra (k : Type*) [CommSemiring k] (a₁ : ℕ) :
    Subalgebra k (AddMonoidAlgebra k (Fin 3 → ℤ)) :=
  Algebra.adjoin k
    ({AddMonoidAlgebra.single ![0, 0, 1] (1 : k),
      AddMonoidAlgebra.single ![1, 0, 1] (1 : k),
      AddMonoidAlgebra.single ![1, 1, 1] (1 : k)} ∪
     Set.range (fun j : Fin a₁ ↦ AddMonoidAlgebra.single ![-(j : ℤ), 1, 1] (1 : k)))

/-- Definitional `Algebra.adjoin` identity for
`PaperLib.MvPolynomial.rationalNormalScrollSubalgebra`. -/
theorem rationalNormalScrollSubalgebra_def (k : Type*) [CommSemiring k] (a₁ : ℕ) :
    rationalNormalScrollSubalgebra k a₁ =
      Algebra.adjoin k
        ({AddMonoidAlgebra.single ![0, 0, 1] (1 : k),
          AddMonoidAlgebra.single ![1, 0, 1] (1 : k),
          AddMonoidAlgebra.single ![1, 1, 1] (1 : k)} ∪
         Set.range (fun j : Fin a₁ ↦ AddMonoidAlgebra.single ![-(j : ℤ), 1, 1] (1 : k))) := (rfl)

private lemma single_mem_scrollSubalgebra {k : Type*} [CommSemiring k] {a₁ : ℕ}
    {u : Fin 3 → ℤ} (hu : u ∈ rationalNormalScrollSubmonoid a₁) (c : k) :
    AddMonoidAlgebra.single u c ∈ rationalNormalScrollSubalgebra k a₁ := by
  have h1 : AddMonoidAlgebra.single u (1 : k) ∈ rationalNormalScrollSubalgebra k a₁ := by
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hu
    · rintro w ((rfl | rfl | rfl) | ⟨j, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl (Or.inl rfl))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr (Or.inl rfl)))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr (Or.inr rfl)))
      · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
    · exact (rationalNormalScrollSubalgebra k a₁).one_mem
    · intro x y _ _ hx hy
      rw [show AddMonoidAlgebra.single (x + y) (1 : k) =
          AddMonoidAlgebra.single x 1 * AddMonoidAlgebra.single y 1 by
        rw [AddMonoidAlgebra.single_mul_single, mul_one]]
      exact (rationalNormalScrollSubalgebra k a₁).mul_mem hx hy
  rw [show AddMonoidAlgebra.single u c = c • AddMonoidAlgebra.single u (1 : k) by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]]
  exact (rationalNormalScrollSubalgebra k a₁).smul_mem h1 c

private lemma eq_of_coeff_single_ne_zero {k M : Type*} [Semiring k] {v u : M} {c : k}
    (h : (AddMonoidAlgebra.single v c).coeff u ≠ 0) : u = v := by
  by_contra hne
  exact h (by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne])

/-- An element of `AddMonoidAlgebra k (Fin 3 → ℤ)` belongs to
`rationalNormalScrollSubalgebra k a₁` iff every exponent in its support lies in
`rationalNormalScrollSubmonoid a₁`. -/
@[grind =]
theorem mem_rationalNormalScrollSubalgebra_iff {k : Type*} [CommSemiring k] {a₁ : ℕ}
    {p : AddMonoidAlgebra k (Fin 3 → ℤ)} :
    p ∈ rationalNormalScrollSubalgebra k a₁ ↔
      ∀ u : Fin 3 → ℤ, p.coeff u ≠ 0 → u ∈ rationalNormalScrollSubmonoid a₁ := by
  classical
  constructor
  · intro hp
    rw [rationalNormalScrollSubalgebra_def] at hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      intro u hu
      rcases hx with (rfl | rfl | rfl) | ⟨j, rfl⟩
      · exact (eq_of_coeff_single_ne_zero hu) ▸ AddSubmonoid.subset_closure (Or.inl (Or.inl rfl))
      · exact (eq_of_coeff_single_ne_zero hu) ▸
          AddSubmonoid.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
      · exact (eq_of_coeff_single_ne_zero hu) ▸
          AddSubmonoid.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
      · exact (eq_of_coeff_single_ne_zero hu) ▸ AddSubmonoid.subset_closure (Or.inr ⟨j, rfl⟩)
    | algebraMap r =>
      intro u hu
      have h0 : u = 0 := eq_of_coeff_single_ne_zero (c := r)
        (by
          rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
            AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one] at hu
          exact hu)
      exact h0 ▸ zero_mem _
    | add x y _ _ hx hy =>
      intro u hu
      by_cases hxu : x.coeff u = 0
      · exact hy u (by simpa [AddMonoidAlgebra.coeff_add, hxu] using hu)
      · exact hx u hxu
    | mul x y _ _ hx hy =>
      intro u hu
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hu
      obtain ⟨v, hv, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      rw [Finsupp.sum] at hsum
      obtain ⟨w, hw, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      have heq : v + w = u := by
        by_contra hne
        simp [hne] at hterm
      exact heq ▸ add_mem (hx v (Finsupp.mem_support_iff.mp hv))
        (hy w (Finsupp.mem_support_iff.mp hw))
  · intro hp
    have hsum : p = ∑ u ∈ p.coeff.support, AddMonoidAlgebra.single u (p.coeff u) := by
      ext u
      rw [addMonoidAlgebra_coeff_finsetSum]
      simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
      split_ifs with hu
      · rfl
      · exact Finsupp.notMem_support_iff.mp hu
    rw [hsum]
    exact (rationalNormalScrollSubalgebra k a₁).sum_mem fun u hu ↦
      single_mem_scrollSubalgebra (hp u (Finsupp.mem_support_iff.mp hu)) (p.coeff u)

private noncomputable def scrollAlgebraToSubalgebra (k : Type*) [CommSemiring k] (a₁ : ℕ) :
    AddMonoidAlgebra k (rationalNormalScrollSubmonoid a₁) →ₐ[k]
      rationalNormalScrollSubalgebra k a₁ :=
  (AddMonoidAlgebra.mapDomainAlgHom k k (rationalNormalScrollSubmonoid a₁).subtype).codRestrict
    (rationalNormalScrollSubalgebra k a₁) fun g ↦ by
      classical
      rw [mem_rationalNormalScrollSubalgebra_iff]
      intro u hu
      induction g using AddMonoidAlgebra.induction with
      | zero => simp at hu
      | single_add v c p _ _ ih =>
        rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hu
        by_cases hp : (AddMonoidAlgebra.mapDomainAlgHom k k
            (rationalNormalScrollSubmonoid a₁).subtype p).coeff u = 0
        · rw [hp, add_zero] at hu
          change (AddMonoidAlgebra.mapDomain (rationalNormalScrollSubmonoid a₁).subtype
            (AddMonoidAlgebra.single v c)).coeff u ≠ 0 at hu
          rw [AddMonoidAlgebra.mapDomain_single] at hu
          exact (eq_of_coeff_single_ne_zero hu) ▸ v.2
        · exact ih hp

private lemma scrollAlgebraToSubalgebra_single (k : Type*) [CommSemiring k] (a₁ : ℕ)
    (v : rationalNormalScrollSubmonoid a₁) (c : k) :
    (scrollAlgebraToSubalgebra k a₁ (AddMonoidAlgebra.single v c) :
        AddMonoidAlgebra k (Fin 3 → ℤ)) =
      AddMonoidAlgebra.single v.1 c := by
  change AddMonoidAlgebra.mapDomain (rationalNormalScrollSubmonoid a₁).subtype
    (AddMonoidAlgebra.single v c) = _
  rw [AddMonoidAlgebra.mapDomain_single]; rfl

private lemma scrollAlgebraToSubalgebra_bijective (k : Type*) [CommSemiring k] (a₁ : ℕ) :
    Function.Bijective (scrollAlgebraToSubalgebra k a₁) := by
  classical
  constructor
  · intro f g hfg
    have hval : AddMonoidAlgebra.mapDomain (rationalNormalScrollSubmonoid a₁).subtype f =
        AddMonoidAlgebra.mapDomain (rationalNormalScrollSubmonoid a₁).subtype g :=
      congrArg Subtype.val hfg
    ext v
    have hfv : (AddMonoidAlgebra.mapDomain (rationalNormalScrollSubmonoid a₁).subtype f).coeff v.1 =
        f.coeff v :=
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective f.coeff v
    have hgv : (AddMonoidAlgebra.mapDomain (rationalNormalScrollSubmonoid a₁).subtype g).coeff v.1 =
        g.coeff v :=
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective g.coeff v
    rw [← hfv, ← hgv, hval]
  · intro p
    let g : AddMonoidAlgebra k (rationalNormalScrollSubmonoid a₁) :=
      ∑ u ∈ p.1.coeff.support,
        if h : u ∈ rationalNormalScrollSubmonoid a₁ then
          AddMonoidAlgebra.single ⟨u, h⟩ (p.1.coeff u)
        else 0
    refine ⟨g, Subtype.ext ?_⟩
    dsimp only [g]
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    ext v
    rw [addMonoidAlgebra_coeff_finsetSum]
    have hterm : ∀ u ∈ p.1.coeff.support,
        (scrollAlgebraToSubalgebra k a₁
          (if h : u ∈ rationalNormalScrollSubmonoid a₁ then
              AddMonoidAlgebra.single ⟨u, h⟩ (p.1.coeff u)
            else 0) : AddMonoidAlgebra k (Fin 3 → ℤ)).coeff v =
          if u = v then p.1.coeff u else 0 := fun u hu ↦ by
      have hmem : u ∈ rationalNormalScrollSubmonoid a₁ :=
        mem_rationalNormalScrollSubalgebra_iff.mp p.2 u (Finsupp.mem_support_iff.mp hu)
      rw [dite_eq_left hmem, scrollAlgebraToSubalgebra_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hv
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hv).symm

/-- Canonical `k`-algebra isomorphism identifying the intersection algebra
`ℬ_{k[x]}((x ^ a₁), (x))` (for `1 ≤ a₁`) with the rational normal scroll coordinate subalgebra
`k[T, x T, x y T, y T, x⁻¹ y T, ..., x ^ (-(a₁ - 1)) y T]` (Watanabe–Yoshida 2005). -/
noncomputable def rationalNormalScrollAlgEquiv (k : Type*) [CommSemiring k] (a₁ : ℕ)
    (ha₁ : 1 ≤ a₁) :
    PaperLib.Ideal.intersectionAlgebra (finMonomialIdeal k (fun _ : Fin 1 ↦ a₁))
        (finMonomialIdeal k (fun _ : Fin 1 ↦ 1)) ≃ₐ[k]
      rationalNormalScrollSubalgebra k a₁ :=
  ((finMonomialIntersectionAlgEquiv k (fun _ : Fin 1 ↦ a₁) (fun _ : Fin 1 ↦ 1)).trans
    (AddMonoidAlgebra.domCongr k k (rationalNormalScrollSubmonoidEquiv a₁ ha₁))).trans
      (AlgEquiv.ofBijective (scrollAlgebraToSubalgebra k a₁)
        (scrollAlgebraToSubalgebra_bijective k a₁))

/-- Evaluation of `rationalNormalScrollAlgEquiv` on a single monomial
`c · x ^ (d 0) U ^ (e 0) V ^ (e 1)` satisfying `a₁ * e 0 ≤ d 0` and `e 1 ≤ d 0`. -/
theorem rationalNormalScrollAlgEquiv_single (k : Type*) [CommSemiring k] (a₁ : ℕ)
    (ha₁ : 1 ≤ a₁) (e : Fin 2 →₀ ℕ) (d : Fin 1 →₀ ℕ) (c : k)
    (h : a₁ * e 0 ≤ d 0 ∧ e 1 ≤ d 0) :
    (rationalNormalScrollAlgEquiv k a₁ ha₁
        ⟨monomial e (monomial d c),
          PaperLib.Ideal.monomial_mem_intersectionAlgebra_iff.mpr
            ⟨monomial_mem_finMonomialIdeal_pow_of_le c (fun i ↦ by fin_cases i; exact h.1),
              monomial_mem_finMonomialIdeal_pow_of_le c
                (fun i ↦ by fin_cases i; simpa using h.2)⟩⟩ :
        AddMonoidAlgebra k (Fin 3 → ℤ)) =
      AddMonoidAlgebra.single
        ![(e 1 : ℤ) - ((a₁ : ℤ) - 1) * (e 0 : ℤ), (e 0 : ℤ),
          (d 0 : ℤ) - ((a₁ : ℤ) - 1) * (e 0 : ℤ)] c := by
  have h1 := finMonomialIntersectionAlgEquiv_single k (fun _ : Fin 1 ↦ a₁) (fun _ : Fin 1 ↦ 1)
    e d c (fun i ↦ by fin_cases i; exact ⟨h.1, by simpa using h.2⟩)
  change (scrollAlgebraToSubalgebra k a₁
    (AddMonoidAlgebra.domCongr k k (rationalNormalScrollSubmonoidEquiv a₁ ha₁)
      (finMonomialIntersectionAlgEquiv k _ _ _)) : AddMonoidAlgebra k (Fin 3 → ℤ)) = _
  rw [h1, AddMonoidAlgebra.domCongr_single, scrollAlgebraToSubalgebra_single]
  congr 1; funext j; fin_cases j
  · simp
  · simp
  · change monomialIntersectionVec e d (Fin.addNat (0 : Fin 1) 2) -
        ((a₁ : ℤ) - 1) * monomialIntersectionVec e d 0 = _
    rw [monomialIntersectionVec_addNat]
    simp

/-- Evaluation of `rationalNormalScrollAlgEquiv` on the generator `x` gives `T`. -/
@[simp]
theorem rationalNormalScrollAlgEquiv_apply_X (k : Type*) [CommSemiring k] (a₁ : ℕ)
    (ha₁ : 1 ≤ a₁) :
    (rationalNormalScrollAlgEquiv k a₁ ha₁
        ⟨C (X 0),
          PaperLib.Ideal.C_mem_intersectionAlgebra _ _ (X 0)⟩ :
        AddMonoidAlgebra k (Fin 3 → ℤ)) =
      AddMonoidAlgebra.single ![0, 0, 1] (1 : k) := by
  simpa [X] using
    rationalNormalScrollAlgEquiv_single k a₁ ha₁ 0 (Finsupp.single 0 1) 1 ⟨by simp, by simp⟩

/-- Evaluation of `rationalNormalScrollAlgEquiv` on `x V` gives `x T`. -/
@[simp]
theorem rationalNormalScrollAlgEquiv_apply_XV (k : Type*) [CommSemiring k] (a₁ : ℕ)
    (ha₁ : 1 ≤ a₁) :
    (rationalNormalScrollAlgEquiv k a₁ ha₁
        ⟨monomial (Finsupp.single 1 1) (X 0),
          PaperLib.Ideal.monomial_mem_intersectionAlgebra_iff.mpr
            ⟨by simp [Ideal.one_eq_top],
              by
                simpa [X] using monomial_mem_finMonomialIdeal_pow_of_le (k := k)
                  (a := fun _ : Fin 1 ↦ 1) (r := 1) (d := Finsupp.single 0 1) (1 : k)
                  (fun i ↦ by fin_cases i; simp)⟩⟩ :
        AddMonoidAlgebra k (Fin 3 → ℤ)) =
      AddMonoidAlgebra.single ![1, 0, 1] (1 : k) := by
  simpa [X] using rationalNormalScrollAlgEquiv_single k a₁ ha₁ (Finsupp.single 1 1)
    (Finsupp.single 0 1) 1 ⟨by simp, by simp⟩

/-- Evaluation of `rationalNormalScrollAlgEquiv` on `x ^ a₁ U V ^ s` (`0 ≤ s ≤ a₁`) gives
`x ^ (s - (a₁ - 1)) y T`. -/
theorem rationalNormalScrollAlgEquiv_apply_degU_one (k : Type*) [CommSemiring k] (a₁ s : ℕ)
    (ha₁ : 1 ≤ a₁) (hs : s ≤ a₁) :
    (rationalNormalScrollAlgEquiv k a₁ ha₁
        ⟨monomial (Finsupp.single 0 1 + Finsupp.single 1 s)
            (monomial (Finsupp.single 0 a₁) (1 : k)),
          PaperLib.Ideal.monomial_mem_intersectionAlgebra_iff.mpr
            ⟨monomial_mem_finMonomialIdeal_pow_of_le 1 (fun i ↦ by fin_cases i; simp),
              monomial_mem_finMonomialIdeal_pow_of_le 1
                (fun i ↦ by fin_cases i; simpa using hs)⟩⟩ :
        AddMonoidAlgebra k (Fin 3 → ℤ)) =
      AddMonoidAlgebra.single ![(s : ℤ) - ((a₁ : ℤ) - 1), 1, 1] (1 : k) := by
  have h := rationalNormalScrollAlgEquiv_single k a₁ ha₁
    (Finsupp.single 0 1 + Finsupp.single 1 s) (Finsupp.single 0 a₁) 1
    ⟨by simp, by simpa using hs⟩
  convert h using 2
  funext j; fin_cases j <;> simp

end RationalNormalScroll

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive and negative membership witnesses for `rationalNormalScrollSubmonoid 2` on
`Fin 3 → ℤ`: `(-1, 1, 1)` belongs to the scroll submonoid while `(-2, 1, 1)` does not. -/
private theorem witness_rationalNormalScrollSubmonoid_two :
    ![(-1 : ℤ), 1, 1] ∈ rationalNormalScrollSubmonoid 2 ∧
      ![(-2 : ℤ), 1, 1] ∉ rationalNormalScrollSubmonoid 2 := by
  rw [mem_rationalNormalScrollSubmonoid_iff (by decide),
    mem_rationalNormalScrollSubmonoid_iff (by decide)]
  decide

end Witnesses

end PaperLib.MvPolynomial
