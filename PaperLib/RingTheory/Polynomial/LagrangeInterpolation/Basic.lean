module

public import PaperLib.RingTheory.AdjoinRoot.Localization
public import Mathlib.LinearAlgebra.Lagrange

/-!
# General Lagrange Interpolation over Commutative Unital Rings

This module develops Lagrange interpolation over arbitrary commutative unital rings `R` at finite
families of nodes with pairwise unit differences `IsUnit (v i - v j)` (`i ≠ j`), together with
the ideal-product expansion and finite-index Chinese Remainder Theorem underlying both coprime
quotient decompositions and the ring-theoretic Lagrange basis.

## Main definitions

* `PaperLib.Ideal.quotientProdRingEquivPiQuotient`: Chinese Remainder ring isomorphism for a
  finite family of pairwise coprime ideals.
* `PaperLib.Lagrange.ringBasisDivisor`, `PaperLib.Lagrange.ringBasis`,
  `PaperLib.Lagrange.ringInterpolate`, `PaperLib.Lagrange.ringFunEquivDegreeLT`: ring-theoretic
  Lagrange basis divisors, basis polynomials, linear interpolant, and evaluation linear equivalence.
* `PaperLib.AdjoinRoot.finsetProdXSubCAlgEquiv`, `PaperLib.AdjoinRoot.degreeLTEquivProdXSubC`,
  `PaperLib.AdjoinRoot.degreeLTEquivProdXSubCUniv`: finite-subset and `Finset.univ` CRT dualities
  on `AdjoinRoot` quotients.

## Main results

* `PaperLib.Ideal.prod_sup_le_sup_prod`, `PaperLib.Ideal.add_prod_eq_top_of_forall_add_eq_top`,
  `PaperLib.Ideal.add_prod_erase_eq_top_of_pairwise`,
  `PaperLib.Ideal.prod_eq_iInf_finset_of_pairwise_add_eq_top`,
  `PaperLib.Ideal.piQuotientMap_surjective`, `PaperLib.Ideal.ker_piQuotientMap_eq_prod`:
  ideal-product bounds and finite-index CRT splitting.
* `PaperLib.Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero_of_isUnit_sub`,
  `PaperLib.Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero_of_isUnit_sub`,
  `PaperLib.Polynomial.eq_of_degree_sub_lt_of_eval_index_eq_of_isUnit_sub`,
  `PaperLib.Polynomial.eq_of_degrees_lt_of_eval_index_eq_of_isUnit_sub`,
  `PaperLib.Polynomial.eq_of_degrees_lt_of_eval_finset_eq_of_isUnit_sub`: polynomial determination.
* `PaperLib.Lagrange.degree_ringBasisDivisor_le_one`,
  `PaperLib.Lagrange.leadingCoeff_ringBasisDivisor`,
  `PaperLib.Lagrange.ringBasisDivisor_eq_zero_iff`, `PaperLib.Lagrange.ringBasis_eq_C_mul_nodal`,
  `PaperLib.Lagrange.degree_ringBasis_lt`, `PaperLib.Lagrange.sum_ringBasis`,
  `PaperLib.Lagrange.existsUnique_degree_lt_eval_eq_of_isUnit_sub`: Lagrange basis properties and
  existence/uniqueness of degree-`< #s` interpolants.
* `PaperLib.AdjoinRoot.prod_span_X_sub_C_eq_span_nodal`,
  `PaperLib.AdjoinRoot.prod_span_X_sub_C_eq_iInf`, `PaperLib.AdjoinRoot.mk_ringBasis_finset`,
  `PaperLib.AdjoinRoot.mk_ringBasis_univ`, `PaperLib.AdjoinRoot.mk_ringInterpolate_univ`,
  `PaperLib.AdjoinRoot.prodXSubCAlgEquiv_symm_eq_mk_ringInterpolate`: CRT duality formulas.
* `PaperLib.Polynomial.modByMonic_nodal_eq_ringInterpolate`,
  `PaperLib.Polynomial.modByMonic_prod_X_sub_C_eq_ringInterpolate`: monic Euclidean remainder.

## References

* N. Bourbaki, *Algebra II: Chapters 4–7*, Springer-Verlag, Berlin, 1990 (ISBN 3-540-19375-8).
* S. Lang, *Algebra*, 3rd ed., GTM 211, Springer-Verlag, New York, 2002
  (DOI `10.1007/978-1-4613-0041-0`).
* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969.
* J.-P. Berrut and L. N. Trefethen, *Barycentric Lagrange Interpolation*, SIAM Rev. 46(3) (2004),
  501–517 (DOI `10.1137/s0036144502417715`).
-/

public section

open scoped Finset

/-! ### 1. Ideal-product expansion, coprimality inheritance, and CRT splitting -/

namespace PaperLib.Ideal

section CommSemiring

variable {R ι : Type*} [CommSemiring R]

/-- **Ideal-product expansion bound**: for any ideal `I`, family `J : ι → Ideal R`, and finite
index set `s : Finset ι`, the product `∏ j ∈ s, (I ⊔ J j)` is contained in `I ⊔ ∏ j ∈ s, J j`. -/
theorem prod_sup_le_sup_prod (I : Ideal R) (J : ι → Ideal R) (s : Finset ι) :
    ∏ j ∈ s, (I ⊔ J j) ≤ I ⊔ ∏ j ∈ s, J j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine (Ideal.mul_mono_right ih).trans ?_
    rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ le_sup_right)
    · exact Ideal.mul_le_left.trans le_sup_left
    · exact Ideal.mul_le_left.trans le_sup_left
    · exact Ideal.mul_le_right.trans le_sup_left

/-- If `I` is coprime to `J j` (`I ⊔ J j = ⊤`) for every `j ∈ s`, then `I` is coprime to the
product `∏ j ∈ s, J j`. -/
theorem sup_prod_eq_top_of_forall_sup_eq_top {I : Ideal R} {J : ι → Ideal R} {s : Finset ι}
    (h : ∀ j ∈ s, I ⊔ J j = ⊤) : I ⊔ ∏ j ∈ s, J j = ⊤ := by
  refine eq_top_iff.mpr (le_trans ?_ (prod_sup_le_sup_prod I J s))
  rw [Finset.prod_congr rfl fun j hj ↦ h j hj,
    Finset.prod_eq_one (fun _ _ ↦ Ideal.one_eq_top.symm), Ideal.one_eq_top]

/-- Additive variant of `PaperLib.Ideal.prod_sup_le_sup_prod`. -/
theorem prod_add_le_add_prod (I : Ideal R) (J : ι → Ideal R) (s : Finset ι) :
    ∏ j ∈ s, (I + J j) ≤ I + ∏ j ∈ s, J j :=
  prod_sup_le_sup_prod I J s

/-- If `I + J j = ⊤` for all `j ∈ s`, then `I + ∏ j ∈ s, J j = ⊤`. -/
theorem add_prod_eq_top_of_forall_add_eq_top {I : Ideal R} {J : ι → Ideal R} {s : Finset ι}
    (h : ∀ j ∈ s, I + J j = ⊤) : I + ∏ j ∈ s, J j = ⊤ :=
  sup_prod_eq_top_of_forall_sup_eq_top h

/-- For a family `J : ι → Ideal R` pairwise coprime on `s`, `J i + ∏ j ∈ s.erase i, J j = ⊤`. -/
theorem add_prod_erase_eq_top_of_pairwise [DecidableEq ι] (s : Finset ι) {J : ι → Ideal R}
    (hJ : (s : Set ι).Pairwise fun i j ↦ J i + J j = ⊤) {i : ι} (hi : i ∈ s) :
    J i + ∏ j ∈ s.erase i, J j = ⊤ :=
  add_prod_eq_top_of_forall_add_eq_top fun _ hj ↦
    hJ hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm

/-- For a family `J : ι → Ideal R` pairwise coprime on `s`, `∏ i ∈ s, J i = ⨅ i : s, J i.1`. -/
theorem prod_eq_iInf_finset_of_pairwise_add_eq_top (s : Finset ι) {J : ι → Ideal R}
    (hJ : (s : Set ι).Pairwise fun i j ↦ J i + J j = ⊤) :
    ∏ i ∈ s, J i = ⨅ i : s, J i.1 := by
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime, iInf_subtype']
  intro i hi j hj hij
  exact Ideal.isCoprime_iff_add.mpr (by rw [Ideal.one_eq_top]; exact hJ hi hj hij)

end CommSemiring

section CommRing

variable {R ι : Type*} [CommRing R]

/-- **Chinese Remainder surjectivity**: for `J : ι → Ideal R` pairwise coprime on `s`,
`RingHom.pi fun i : s ↦ Ideal.Quotient.mk (J i.1)` is surjective. -/
theorem piQuotientMap_surjective (s : Finset ι) {J : ι → Ideal R}
    (hJ : (s : Set ι).Pairwise fun i j ↦ J i + J j = ⊤) :
    Function.Surjective (RingHom.pi fun i : s ↦ Ideal.Quotient.mk (J i.1)) := by
  intro z
  obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective (I := fun i : s ↦ J i.1) (fun i j hij ↦
    Ideal.isCoprime_iff_add.mpr (by
      rw [Ideal.one_eq_top]; exact hJ i.2 j.2 (Subtype.coe_ne_coe.mpr hij))) z
  exact ⟨r, funext hr⟩

/-- For `J : ι → Ideal R` pairwise coprime on `s`, the kernel of
`RingHom.pi fun i : s ↦ Ideal.Quotient.mk (J i.1)` equals `∏ i ∈ s, J i`. -/
theorem ker_piQuotientMap_eq_prod (s : Finset ι) {J : ι → Ideal R}
    (hJ : (s : Set ι).Pairwise fun i j ↦ J i + J j = ⊤) :
    RingHom.ker (RingHom.pi fun i : s ↦ Ideal.Quotient.mk (J i.1)) = ∏ i ∈ s, J i := by
  rw [Ideal.ker_Pi_Quotient_mk, prod_eq_iInf_finset_of_pairwise_add_eq_top s hJ]

/-- **Chinese Remainder isomorphism**: for `J : ι → Ideal R` pairwise coprime on `s`,
`R ⧸ ∏ i ∈ s, J i ≃+* ((i : s) → R ⧸ J i.1)`. -/
noncomputable def quotientProdRingEquivPiQuotient (s : Finset ι) {J : ι → Ideal R}
    (hJ : (s : Set ι).Pairwise fun i j ↦ J i + J j = ⊤) :
    (R ⧸ ∏ i ∈ s, J i) ≃+* ((i : s) → R ⧸ J i.1) :=
  (Ideal.quotEquivOfEq (ker_piQuotientMap_eq_prod s hJ).symm).trans
    (RingHom.quotientKerEquivOfSurjective (piQuotientMap_surjective s hJ))

/-- Definitional expansion of `PaperLib.Ideal.quotientProdRingEquivPiQuotient`. -/
theorem quotientProdRingEquivPiQuotient_def (s : Finset ι) {J : ι → Ideal R}
    (hJ : (s : Set ι).Pairwise fun i j ↦ J i + J j = ⊤) :
    quotientProdRingEquivPiQuotient s hJ =
      (Ideal.quotEquivOfEq (ker_piQuotientMap_eq_prod s hJ).symm).trans
        (RingHom.quotientKerEquivOfSurjective (piQuotientMap_surjective s hJ)) := by rfl

/-- `PaperLib.Ideal.quotientProdRingEquivPiQuotient s hJ` maps `Ideal.Quotient.mk _ x` in
coordinate `i` to `Ideal.Quotient.mk (J i.1) x`. -/
@[simp, grind =]
theorem quotientProdRingEquivPiQuotient_mk (s : Finset ι) {J : ι → Ideal R}
    (hJ : (s : Set ι).Pairwise fun i j ↦ J i + J j = ⊤) (x : R) (i : s) :
    quotientProdRingEquivPiQuotient s hJ (Ideal.Quotient.mk (∏ j ∈ s, J j) x) i =
      Ideal.Quotient.mk (J i.1) x := by rfl

end CommRing

end PaperLib.Ideal

/-! ### 2. Polynomial determination over commutative rings -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section CommRing

variable {R : Type*} [CommRing R] {f g : R[X]}

/-- **Indexed polynomial vanishing over commutative rings**: if `v : ι → R` has pairwise unit
differences on `s : Finset ι`, `f.degree < #s`, and `f.eval (v i) = 0` for all `i ∈ s`, then
`f = 0`. Holds unconditionally for `s = ∅` and trivial rings `Subsingleton R`. -/
theorem eq_zero_of_degree_lt_of_eval_index_eq_zero_of_isUnit_sub {ι : Type*} {v : ι → R}
    (s : Finset ι) (hvs : (s : Set ι).Pairwise fun i j ↦ IsUnit (v i - v j))
    (degree_f_lt : f.degree < #s) (eval_f : ∀ i ∈ s, f.eval (v i) = 0) : f = 0 := by
  nontriviality R
  have hdvd : (∏ i ∈ s, (X - C (v i))) ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ fun i hi ↦ dvd_iff_isRoot.mpr (eval_f i hi)
    intro i hi j hj hij
    exact isCoprime_X_sub_C_of_isUnit_sub (hvs hi hj hij)
  have hmonic : (∏ i ∈ s, (X - C (v i))).Monic :=
    monic_prod_of_monic s (fun i ↦ X - C (v i)) fun i _ ↦ monic_X_sub_C (v i)
  have hdeg : (∏ i ∈ s, (X - C (v i))).degree = (#s : WithBot ℕ) := by
    rw [← Lagrange.nodal_eq, Lagrange.degree_nodal]
  by_contra hf
  exact hmonic.not_dvd_of_degree_lt hf (hdeg ▸ degree_f_lt) hdvd

/-- **Finset polynomial vanishing over commutative rings**: if `s : Finset R` has pairwise unit
differences, `f.degree < #s`, and `f.eval x = 0` for all `x ∈ s`, then `f = 0`. Holds
unconditionally for `s = ∅` and trivial rings `Subsingleton R`. -/
theorem eq_zero_of_degree_lt_of_eval_finset_eq_zero_of_isUnit_sub (s : Finset R)
    (hs : (s : Set R).Pairwise fun x y ↦ IsUnit (x - y))
    (degree_f_lt : f.degree < #s) (eval_f : ∀ x ∈ s, f.eval x = 0) : f = 0 :=
  eq_zero_of_degree_lt_of_eval_index_eq_zero_of_isUnit_sub s hs degree_f_lt eval_f

/-- Two polynomials whose difference has degree `< #s` and that agree on nodes `v i` (`i ∈ s`)
with pairwise unit differences are equal. -/
theorem eq_of_degree_sub_lt_of_eval_index_eq_of_isUnit_sub {ι : Type*} {v : ι → R}
    (s : Finset ι) (hvs : (s : Set ι).Pairwise fun i j ↦ IsUnit (v i - v j))
    (degree_fg_lt : (f - g).degree < #s) (eval_fg : ∀ i ∈ s, f.eval (v i) = g.eval (v i)) :
    f = g := by
  rw [← sub_eq_zero]
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero_of_isUnit_sub s hvs degree_fg_lt ?_
  simp_rw [eval_sub, sub_eq_zero]
  exact eval_fg

/-- Two polynomials of degree `< #s` that agree on nodes `v i` (`i ∈ s`) with pairwise unit
differences are equal. -/
theorem eq_of_degrees_lt_of_eval_index_eq_of_isUnit_sub {ι : Type*} {v : ι → R}
    (s : Finset ι) (hvs : (s : Set ι).Pairwise fun i j ↦ IsUnit (v i - v j))
    (degree_f_lt : f.degree < #s) (degree_g_lt : g.degree < #s)
    (eval_fg : ∀ i ∈ s, f.eval (v i) = g.eval (v i)) : f = g := by
  refine eq_of_degree_sub_lt_of_eval_index_eq_of_isUnit_sub s hvs ?_ eval_fg
  rw [← mem_degreeLT] at degree_f_lt degree_g_lt ⊢
  exact Submodule.sub_mem _ degree_f_lt degree_g_lt

/-- Two polynomials of degree `< #s` that agree on a finite set `s : Finset R` with pairwise unit
differences are equal. -/
theorem eq_of_degrees_lt_of_eval_finset_eq_of_isUnit_sub (s : Finset R)
    (hs : (s : Set R).Pairwise fun x y ↦ IsUnit (x - y))
    (degree_f_lt : f.degree < #s) (degree_g_lt : g.degree < #s)
    (eval_fg : ∀ x ∈ s, f.eval x = g.eval x) : f = g :=
  eq_of_degrees_lt_of_eval_index_eq_of_isUnit_sub s hs degree_f_lt degree_g_lt eval_fg

end CommRing

end PaperLib.Polynomial

/-! ### 3. Ring-theoretic Lagrange basis divisors, basis polynomials, and interpolants -/

noncomputable section

namespace PaperLib.Lagrange

open _root_.Polynomial _root_.Lagrange PaperLib.Polynomial

section BasisDivisor

variable {R : Type*} [CommRing R] {x y : R}

/-- Ring-theoretic Lagrange basis divisor `Ring.inverse (x - y) * (X - C y)` over `R`. -/
def ringBasisDivisor (x y : R) : R[X] :=
  C (Ring.inverse (x - y)) * (X - C y)

/-- Explicit definition of `PaperLib.Lagrange.ringBasisDivisor`. -/
theorem ringBasisDivisor_def (x y : R) :
    ringBasisDivisor x y = C (Ring.inverse (x - y)) * (X - C y) := by rfl

@[simp, grind =]
theorem ringBasisDivisor_self (x : R) : ringBasisDivisor x x = 0 := by
  simp only [ringBasisDivisor_def, sub_self, Ring.inverse_zero, map_zero, zero_mul]

@[simp, grind =]
theorem eval_ringBasisDivisor_right (x y : R) : (ringBasisDivisor x y).eval y = 0 := by
  simp only [ringBasisDivisor_def, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero]

/-- Evaluating `PaperLib.Lagrange.ringBasisDivisor x y` at `x` gives `1` when `x - y` is a unit. -/
theorem eval_ringBasisDivisor_left_of_isUnit (hxy : IsUnit (x - y)) :
    (ringBasisDivisor x y).eval x = 1 := by
  simp only [ringBasisDivisor_def, eval_mul, eval_C, eval_sub, eval_X]
  exact Ring.inverse_mul_cancel (x - y) hxy

/-- Unconditionally over any commutative ring `R`, `(ringBasisDivisor x y).degree ≤ 1`. -/
theorem degree_ringBasisDivisor_le_one (x y : R) : (ringBasisDivisor x y).degree ≤ 1 := by
  rw [ringBasisDivisor_def]
  refine (degree_mul_le _ _).trans ?_
  rw [← zero_add (1 : WithBot ℕ)]
  exact add_le_add degree_C_le
    ((degree_sub_le X (C y)).trans (max_le degree_X_le (degree_C_le.trans zero_le_one)))

/-- Over a nontrivial commutative ring, `(ringBasisDivisor x y).degree = 1` if `IsUnit (x - y)`. -/
theorem degree_ringBasisDivisor_of_isUnit [Nontrivial R] (hxy : IsUnit (x - y)) :
    (ringBasisDivisor x y).degree = 1 := by
  have hinv_ne : Ring.inverse (x - y) ≠ 0 := hxy.ringInverse.ne_zero
  have hmul : (C (Ring.inverse (x - y))).leadingCoeff * (X - C y).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_C, (monic_X_sub_C y).leadingCoeff, mul_one]; exact hinv_ne
  rw [ringBasisDivisor_def, degree_mul' hmul, degree_C hinv_ne, degree_X_sub_C, zero_add]

/-- Over a nontrivial commutative ring, `(ringBasisDivisor x y).natDegree = 1` when
`IsUnit (x - y)`. -/
theorem natDegree_ringBasisDivisor_of_isUnit [Nontrivial R] (hxy : IsUnit (x - y)) :
    (ringBasisDivisor x y).natDegree = 1 :=
  natDegree_eq_of_degree_eq_some (degree_ringBasisDivisor_of_isUnit hxy)

/-- Unconditionally over `R`, `(ringBasisDivisor x y).leadingCoeff = Ring.inverse (x - y)`. -/
theorem leadingCoeff_ringBasisDivisor (x y : R) :
    (ringBasisDivisor x y).leadingCoeff = Ring.inverse (x - y) := by
  cases subsingleton_or_nontrivial R with
  | inl _ => exact Subsingleton.elim _ _
  | inr _ =>
    by_cases hxy : IsUnit (x - y)
    · have hmul : (C (Ring.inverse (x - y))).leadingCoeff * (X - C y).leadingCoeff ≠ 0 := by
        rw [leadingCoeff_C, (monic_X_sub_C y).leadingCoeff, mul_one]; exact hxy.ringInverse.ne_zero
      rw [ringBasisDivisor_def, leadingCoeff_mul' hmul, leadingCoeff_C,
        (monic_X_sub_C y).leadingCoeff, mul_one]
    · rw [ringBasisDivisor_def, Ring.inverse_non_unit _ hxy, map_zero, zero_mul, leadingCoeff_zero]

/-- Whenever `IsUnit (x - y)`, `(ringBasisDivisor x y).leadingCoeff` is a unit in `R`. -/
theorem isUnit_leadingCoeff_ringBasisDivisor_of_isUnit (hxy : IsUnit (x - y)) :
    IsUnit (ringBasisDivisor x y).leadingCoeff := by
  rw [leadingCoeff_ringBasisDivisor]; exact hxy.ringInverse

/-- Over a nontrivial commutative ring, `ringBasisDivisor x y = 0 ↔ ¬ IsUnit (x - y)`. -/
theorem ringBasisDivisor_eq_zero_iff [Nontrivial R] (x y : R) :
    ringBasisDivisor x y = 0 ↔ ¬ IsUnit (x - y) := by
  refine ⟨fun hzero hxy ↦ ?_, fun hxy ↦ by
    rw [ringBasisDivisor_def, Ring.inverse_non_unit _ hxy, map_zero, zero_mul]⟩
  have hunit := isUnit_leadingCoeff_ringBasisDivisor_of_isUnit hxy
  rw [hzero, leadingCoeff_zero] at hunit
  exact not_isUnit_zero hunit

/-- When `x - y` is a unit in `R`, `ringBasisDivisor x y + ringBasisDivisor y x = 1`. -/
theorem ringBasisDivisor_add_symm (hxy : IsUnit (x - y)) :
    ringBasisDivisor x y + ringBasisDivisor y x = 1 := by
  obtain ⟨u, hu⟩ := hxy
  have hu' : y - x = ↑(-u) := by rw [Units.val_neg, hu, neg_sub]
  rw [ringBasisDivisor_def, ringBasisDivisor_def, ← hu, hu', Ring.inverse_unit, Ring.inverse_unit]
  simp only [inv_neg, Units.val_neg, C_neg, neg_mul]
  have hdiff : C (↑u⁻¹ : R) * (X - C y) + -(C (↑u⁻¹ : R) * (X - C x)) =
      C (↑u⁻¹ : R) * C (x - y) := by
    rw [← sub_eq_add_neg, ← mul_sub, sub_sub_sub_cancel_left, C_sub]
  rw [hdiff, ← C_mul, ← hu, Units.inv_mul, map_one]

/-- Over a field `F`, `PaperLib.Lagrange.ringBasisDivisor` agrees with `Lagrange.basisDivisor`. -/
theorem ringBasisDivisor_eq_basisDivisor {F : Type*} [Field F] (x y : F) :
    ringBasisDivisor x y = basisDivisor x y := by
  rw [ringBasisDivisor_def, basisDivisor, Ring.inverse_eq_inv]

end BasisDivisor

section Basis

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {v : ι → R} {i j : ι}

open Finset

/-- Ring-theoretic Lagrange basis polynomial `∏ j ∈ s.erase i, ringBasisDivisor (v i) (v j)`. -/
def ringBasis (s : Finset ι) (v : ι → R) (i : ι) : R[X] :=
  ∏ j ∈ s.erase i, ringBasisDivisor (v i) (v j)

/-- Explicit definition of `PaperLib.Lagrange.ringBasis`. -/
theorem ringBasis_def (s : Finset ι) (v : ι → R) (i : ι) :
    ringBasis s v i = ∏ j ∈ s.erase i, ringBasisDivisor (v i) (v j) := by rfl

@[simp, grind =]
theorem ringBasis_empty : ringBasis (∅ : Finset ι) v i = 1 := by rfl

@[simp, grind =]
theorem ringBasis_singleton (i : ι) : ringBasis {i} v i = 1 := by
  rw [ringBasis_def, erase_singleton, prod_empty]

@[simp, grind =]
theorem eval_ringBasis_self (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b))
    (hi : i ∈ s) : (ringBasis s v i).eval (v i) = 1 := by
  rw [ringBasis_def, eval_prod]
  refine prod_eq_one fun j hj ↦ ?_
  rcases mem_erase.mp hj with ⟨hij, hj_mem⟩
  exact eval_ringBasisDivisor_left_of_isUnit (hvs hi hj_mem hij.symm)

@[simp]
theorem eval_ringBasis_of_ne (hij : i ≠ j) (hj : j ∈ s) :
    (ringBasis s v i).eval (v j) = 0 := by
  rw [ringBasis_def, eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨hij.symm, hj⟩) (eval_ringBasisDivisor_right (v i) (v j))

grind_pattern eval_ringBasis_of_ne => (ringBasis s v i).eval (v j), j ∈ s

/-- Over a nontrivial commutative ring, `ringBasis s v i ≠ 0` when `i ∈ s` under `hvs`. -/
theorem ringBasis_ne_zero [Nontrivial R]
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) (hi : i ∈ s) :
    ringBasis s v i ≠ 0 := by
  intro hzero
  have hev := congrArg (eval (v i)) hzero
  rw [eval_ringBasis_self hvs hi, eval_zero] at hev
  exact one_ne_zero hev

/-- Factorization `ringBasis s v i = C (∏ j ∈ s.erase i, Ring.inverse (v i - v j)) *
nodal (s.erase i) v`. -/
theorem ringBasis_eq_C_mul_nodal (s : Finset ι) (v : ι → R) (i : ι) :
    ringBasis s v i =
      C (∏ j ∈ s.erase i, Ring.inverse (v i - v j)) * nodal (s.erase i) v := by
  simp only [ringBasis_def, ringBasisDivisor_def, nodal, prod_mul_distrib, map_prod]

/-- Under pairwise unit differences on `s` and `i ∈ s`,
`∏ j ∈ s.erase i, Ring.inverse (v i - v j)` is a unit in `R`. -/
theorem isUnit_prod_inverse_sub_of_pairwise
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) (hi : i ∈ s) :
    IsUnit (∏ j ∈ s.erase i, Ring.inverse (v i - v j)) :=
  IsUnit.prod_iff.mpr fun j hj ↦ by
    rcases mem_erase.mp hj with ⟨hij, hj_mem⟩; exact (hvs hi hj_mem hij.symm).ringInverse

/-- Under `hvs` and `hi : i ∈ s`, `ringBasis s v i` is a unit multiple of `nodal (s.erase i) v`. -/
theorem exists_isUnit_mul_nodal_eq_ringBasis
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) (hi : i ∈ s) :
    ∃ u : R, IsUnit u ∧ ringBasis s v i = C u * nodal (s.erase i) v :=
  ⟨_, isUnit_prod_inverse_sub_of_pairwise hvs hi, ringBasis_eq_C_mul_nodal s v i⟩

/-- Over a nontrivial commutative ring, `(ringBasis s v i).natDegree = #s - 1`. -/
@[simp]
theorem natDegree_ringBasis [Nontrivial R]
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) (hi : i ∈ s) :
    (ringBasis s v i).natDegree = #s - 1 := by
  have hmul : (C (∏ j ∈ s.erase i, Ring.inverse (v i - v j))).leadingCoeff *
      (nodal (s.erase i) v).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_C, (nodal_monic (s := s.erase i) (v := v)).leadingCoeff, mul_one]
    exact (isUnit_prod_inverse_sub_of_pairwise hvs hi).ne_zero
  rw [ringBasis_eq_C_mul_nodal, natDegree_mul' hmul, natDegree_C, zero_add, natDegree_nodal,
    card_erase_of_mem hi]

/-- Over a nontrivial commutative ring, `(ringBasis s v i).degree = ↑(#s - 1)`. -/
theorem degree_ringBasis [Nontrivial R]
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) (hi : i ∈ s) :
    (ringBasis s v i).degree = ↑(#s - 1) := by
  rw [degree_eq_natDegree (ringBasis_ne_zero hvs hi), natDegree_ringBasis hvs hi]

/-- Unconditionally (including `0 = 1`), `(ringBasis s v i).degree < #s` when `i ∈ s`. -/
theorem degree_ringBasis_lt
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) (hi : i ∈ s) :
    (ringBasis s v i).degree < #s := by
  nontriviality R
  rw [degree_ringBasis hvs hi]
  exact WithBot.coe_lt_coe.mpr (Nat.pred_lt (card_ne_zero_of_mem hi))

/-- The Lagrange basis polynomials form a partition of unity for nonempty `s` under `hvs`. -/
theorem sum_ringBasis (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b))
    (hs : s.Nonempty) : ∑ j ∈ s, ringBasis s v j = 1 := by
  nontriviality R
  refine eq_of_degrees_lt_of_eval_index_eq_of_isUnit_sub s hvs
    (lt_of_le_of_lt (degree_sum_le _ _) ?_) ?_ ?_
  · rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe #s)]
    intro i hi; exact (Nat.cast_withBot (#s)).symm ▸ degree_ringBasis_lt hvs hi
  · rw [degree_one, ← WithBot.coe_zero, Nat.cast_withBot, WithBot.coe_lt_coe]; exact hs.card_pos
  · intro i hi
    rw [eval_finsetSum, eval_one, ← add_sum_erase _ _ hi, eval_ringBasis_self hvs hi, add_eq_left]
    refine sum_eq_zero fun j hj ↦ ?_
    rw [eval_ringBasis_of_ne (mem_erase.mp hj).1 hi]

/-- Over a field `F`, `PaperLib.Lagrange.ringBasis` agrees with `Lagrange.basis`. -/
theorem ringBasis_eq_basis {F : Type*} [Field F] (s : Finset ι) (v : ι → F) (i : ι) :
    ringBasis s v i = Lagrange.basis s v i := by
  simp only [ringBasis_def, Lagrange.basis, ringBasisDivisor_eq_basisDivisor]

end Basis

section Interpolate

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {i : ι} {v : ι → R}

open Finset

/-- Ring-theoretic Lagrange interpolation `r ↦ ∑ i ∈ s, C (r i) * ringBasis s v i`. -/
def ringInterpolate (s : Finset ι) (v : ι → R) : (ι → R) →ₗ[R] R[X] where
  toFun r := ∑ i ∈ s, C (r i) * ringBasis s v i
  map_add' f g := by simp_rw [← Finset.sum_add_distrib, ← add_mul, ← C_add, Pi.add_apply]
  map_smul' c f := by
    simp_rw [Finset.smul_sum, C_mul', smul_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]

/-- Explicit definition of `PaperLib.Lagrange.ringInterpolate`. -/
theorem ringInterpolate_def (s : Finset ι) (v : ι → R) :
    ⇑(ringInterpolate s v) = fun r ↦ ∑ i ∈ s, C (r i) * ringBasis s v i := by rfl

theorem ringInterpolate_apply (s : Finset ι) (v r : ι → R) :
    ringInterpolate s v r = ∑ i ∈ s, C (r i) * ringBasis s v i := by rfl

variable (r r' : ι → R)

@[simp, grind =]
theorem ringInterpolate_empty : ringInterpolate (∅ : Finset ι) v r = 0 := by
  rw [ringInterpolate_apply, sum_empty]

@[simp, grind =]
theorem ringInterpolate_singleton : ringInterpolate {i} v r = C (r i) := by
  rw [ringInterpolate_apply, sum_singleton, ringBasis_singleton, mul_one]

/-- Interpolating `1` on a nonempty node set with pairwise unit differences gives `1`. -/
theorem ringInterpolate_one (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b))
    (hs : s.Nonempty) : ringInterpolate s v 1 = 1 := by
  simp_rw [ringInterpolate_apply, Pi.one_apply, map_one, one_mul]; exact sum_ringBasis hvs hs

/-- At every node `i ∈ s`, `(ringInterpolate s v r).eval (v i) = r i` under `hvs`. -/
theorem eval_ringInterpolate_at_node (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b))
    (hi : i ∈ s) : (ringInterpolate s v r).eval (v i) = r i := by
  rw [ringInterpolate_apply, eval_finsetSum, ← add_sum_erase _ _ hi]
  simp_rw [eval_mul, eval_C, eval_ringBasis_self hvs hi, mul_one, add_eq_left]
  refine sum_eq_zero fun j hj ↦ ?_
  rw [eval_ringBasis_of_ne (mem_erase.mp hj).1 hi, mul_zero]

/-- `(ringInterpolate s v r).degree ≤ ↑(#s - 1)` under `hvs`. -/
theorem degree_ringInterpolate_le (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) :
    (ringInterpolate s v r).degree ≤ ↑(#s - 1) := by
  nontriviality R
  refine (degree_sum_le _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro i hi
  refine (degree_mul_le _ _).trans ?_
  simpa [degree_ringBasis hvs hi] using add_le_add degree_C_le (le_refl (↑(#s - 1) : WithBot ℕ))

/-- `(ringInterpolate s v r).degree < #s` under `hvs`. -/
theorem degree_ringInterpolate_lt (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) :
    (ringInterpolate s v r).degree < #s := by
  rw [Nat.cast_withBot]
  rcases eq_empty_or_nonempty s with rfl | h
  · rw [ringInterpolate_empty, degree_zero, card_empty]; exact WithBot.bot_lt_coe _
  · refine lt_of_le_of_lt (degree_ringInterpolate_le r hvs) ?_
    rw [Nat.cast_withBot, WithBot.coe_lt_coe]; exact Nat.sub_lt h.card_pos zero_lt_one

/-- Equal interpolants on pairwise unit-difference nodes agree at every node in `s`. -/
theorem values_eq_on_of_ringInterpolate_eq
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b))
    (hrr' : ringInterpolate s v r = ringInterpolate s v r') : ∀ i ∈ s, r i = r' i :=
  fun _ hi ↦ by
    rw [← eval_ringInterpolate_at_node r hvs hi, hrr', eval_ringInterpolate_at_node r' hvs hi]

/-- Interpolants depend only on the values of `r` on `s`. -/
theorem ringInterpolate_eq_of_values_eq_on (hrr' : ∀ i ∈ s, r i = r' i) :
    ringInterpolate s v r = ringInterpolate s v r' :=
  sum_congr rfl fun i hi ↦ by rw [hrr' i hi]

theorem ringInterpolate_eq_iff_values_eq_on
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) :
    ringInterpolate s v r = ringInterpolate s v r' ↔ ∀ i ∈ s, r i = r' i :=
  ⟨values_eq_on_of_ringInterpolate_eq r r' hvs, ringInterpolate_eq_of_values_eq_on r r'⟩

/-- Any polynomial `f` of degree `< #s` equals the Lagrange interpolant of its values on `s`. -/
theorem eq_ringInterpolate {f : R[X]}
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) (degree_f_lt : f.degree < #s) :
    f = ringInterpolate s v fun i ↦ f.eval (v i) :=
  eq_of_degrees_lt_of_eval_index_eq_of_isUnit_sub s hvs degree_f_lt
    (degree_ringInterpolate_lt _ hvs) fun _ hi ↦
      (eval_ringInterpolate_at_node (fun x ↦ f.eval (v x)) hvs hi).symm

/-- A polynomial `f` of degree `< #s` evaluating to `r i` on `s` equals `ringInterpolate s v r`. -/
theorem eq_ringInterpolate_of_eval_eq {f : R[X]}
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) (degree_f_lt : f.degree < #s)
    (eval_f : ∀ i ∈ s, f.eval (v i) = r i) : f = ringInterpolate s v r := by
  rw [eq_ringInterpolate hvs degree_f_lt]; exact ringInterpolate_eq_of_values_eq_on _ _ eval_f

/-- Characteristic equivalence for degree-`< #s` Lagrange interpolation over `R`. -/
theorem eq_ringInterpolate_iff {f : R[X]}
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) :
    (f.degree < #s ∧ ∀ i ∈ s, f.eval (v i) = r i) ↔ f = ringInterpolate s v r :=
  ⟨fun h ↦ eq_ringInterpolate_of_eval_eq r hvs h.1 h.2,
    fun h ↦ h ▸ ⟨degree_ringInterpolate_lt r hvs, fun _ hi ↦ eval_ringInterpolate_at_node r hvs hi⟩⟩

end Interpolate

section ExistsUnique

variable {R : Type*} [CommRing R] {ι : Type*} {s : Finset ι} {v : ι → R}

/-- **Existence and uniqueness of ring-theoretic Lagrange interpolation** in degree `< #s`. -/
theorem existsUnique_degree_lt_eval_eq_of_isUnit_sub (r : ι → R)
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) :
    ∃! f : R[X], f.degree < #s ∧ ∀ i ∈ s, f.eval (v i) = r i := by
  classical
  exact ⟨ringInterpolate s v r,
    ⟨degree_ringInterpolate_lt r hvs, fun _ hi ↦ eval_ringInterpolate_at_node r hvs hi⟩,
    fun _ h ↦ eq_ringInterpolate_of_eval_eq r hvs h.1 h.2⟩

end ExistsUnique

section FunEquiv

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {v : ι → R}

open Finset

/-- Evaluation at pairwise unit-difference nodes `v` on `s` induces an `R`-linear isomorphism
`Polynomial.degreeLT R #s ≃ₗ[R] (s → R)`. -/
def ringFunEquivDegreeLT (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) :
    Polynomial.degreeLT R #s ≃ₗ[R] (s → R) where
  toFun f i := f.1.eval (v i)
  map_add' _ _ := funext fun _ ↦ eval_add
  map_smul' _ _ := funext <| by simp
  invFun r :=
    ⟨ringInterpolate s v fun x ↦ if hx : x ∈ s then r ⟨x, hx⟩ else 0,
      mem_degreeLT.2 <| degree_ringInterpolate_lt _ hvs⟩
  left_inv := by
    rintro ⟨f, hf⟩
    simp only [Subtype.mk_eq_mk, dite_eq_ite]
    rw [mem_degreeLT] at hf; conv_rhs => rw [eq_ringInterpolate hvs hf]
    exact ringInterpolate_eq_of_values_eq_on _ _ fun _ hi ↦ ite_eq_left hi
  right_inv r := by
    ext ⟨i, hi⟩; simp only [eval_ringInterpolate_at_node _ hvs hi]; exact dite_eq_left hi

@[simp, grind =]
theorem ringFunEquivDegreeLT_apply (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b))
    (f : Polynomial.degreeLT R #s) (i : s) :
    ringFunEquivDegreeLT hvs f i = f.1.eval (v i) := by rfl

@[simp, grind =]
theorem ringFunEquivDegreeLT_symm_apply (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b))
    (r : s → R) :
    ((ringFunEquivDegreeLT hvs).symm r : R[X]) =
      ringInterpolate s v fun x ↦ if hx : x ∈ s then r ⟨x, hx⟩ else 0 := by rfl

/-- Over a field `F`, `PaperLib.Lagrange.ringInterpolate` agrees with `Lagrange.interpolate`. -/
theorem ringInterpolate_eq_interpolate {F : Type*} [Field F] (s : Finset ι) (v : ι → F) :
    ringInterpolate s v = interpolate s v := by
  ext r; simp [ringInterpolate_apply, interpolate_apply, ringBasis_eq_basis]

end FunEquiv

end PaperLib.Lagrange

/-! ### 4. Chinese Remainder duality, restricted linear equivalence, and monic remainders -/

section AdjoinRootLagrange

open _root_.Polynomial

namespace PaperLib.AdjoinRoot

open _root_.AdjoinRoot PaperLib

section FinsetQuotient

variable {R : Type*} [CommRing R]

/-- The product of the linear ideals `Ideal.span {X - C (v i)}` over `i ∈ s` equals the principal
ideal generated by `Lagrange.nodal s v`. -/
theorem prod_span_X_sub_C_eq_span_nodal {ι : Type*} (s : Finset ι) (v : ι → R) :
    ∏ i ∈ s, Ideal.span {X - C (v i)} = Ideal.span {Lagrange.nodal s v} := by
  rw [Ideal.prod_span_singleton, Lagrange.nodal_eq]

/-- Under pairwise unit differences on `s : Finset ι`, the product of linear ideals
`∏ i ∈ s, Ideal.span {X - C (v i)}` equals the infimum `⨅ i : s, Ideal.span {X - C (v i.1)}`. -/
theorem prod_span_X_sub_C_eq_iInf {ι : Type*} (s : Finset ι) {v : ι → R}
    (hvs : (s : Set ι).Pairwise fun i j ↦ IsUnit (v i - v j)) :
    ∏ i ∈ s, Ideal.span {X - C (v i)} = ⨅ i : s, Ideal.span {X - C (v i.1)} := by
  refine Ideal.prod_eq_iInf_finset_of_pairwise_add_eq_top s fun i hi j hj hij ↦ ?_
  exact (Ideal.isCoprime_iff_add.mp
    ((Ideal.isCoprime_span_singleton_iff _ _).mpr
      (isCoprime_X_sub_C_of_isUnit_sub (hvs hi hj hij)))).trans Ideal.one_eq_top

/-- **Finite-subset Chinese Remainder evaluation isomorphism**: for any `s : Finset ι` and nodes
`v : ι → R` with pairwise unit differences on `s`, evaluation at `(v i)_{i ∈ s}` induces an
`R`-algebra isomorphism `AdjoinRoot (Lagrange.nodal s v) ≃ₐ[R] (s → R)`. -/
noncomputable def finsetProdXSubCAlgEquiv {ι : Type*} (s : Finset ι) {v : ι → R}
    (hvs : (s : Set ι).Pairwise fun i j ↦ IsUnit (v i - v j)) :
    AdjoinRoot (Lagrange.nodal s v) ≃ₐ[R] (s → R) :=
  (algEquivOfEq R (Lagrange.nodal s v) (∏ i ∈ s, (X - C (v i))) (Lagrange.nodal_eq s v)).trans
    ((finsetProdCoprimeAlgEquiv s (fun i ↦ X - C (v i))
        (fun _ hi _ hj hij ↦ isCoprime_X_sub_C_of_isUnit_sub (hvs hi hj hij))).trans
      (AlgEquiv.piCongrRight fun i ↦ quotXSubCAlgEquiv (v i.1)))

/-- Definitional expansion of `PaperLib.AdjoinRoot.finsetProdXSubCAlgEquiv`. -/
theorem finsetProdXSubCAlgEquiv_def {ι : Type*} (s : Finset ι) {v : ι → R}
    (hvs : (s : Set ι).Pairwise fun i j ↦ IsUnit (v i - v j)) :
    finsetProdXSubCAlgEquiv s hvs =
      (algEquivOfEq R (Lagrange.nodal s v) (∏ i ∈ s, (X - C (v i))) (Lagrange.nodal_eq s v)).trans
        ((finsetProdCoprimeAlgEquiv s (fun i ↦ X - C (v i))
            (fun _ hi _ hj hij ↦ isCoprime_X_sub_C_of_isUnit_sub (hvs hi hj hij))).trans
          (AlgEquiv.piCongrRight fun i ↦ quotXSubCAlgEquiv (v i.1))) := by
  rfl

@[simp, grind =]
theorem finsetProdXSubCAlgEquiv_mk {ι : Type*} (s : Finset ι) {v : ι → R}
    (hvs : (s : Set ι).Pairwise fun i j ↦ IsUnit (v i - v j)) (p : R[X]) (i : s) :
    finsetProdXSubCAlgEquiv s hvs (mk (Lagrange.nodal s v) p) i = p.eval (v i) := by
  change quotXSubCAlgEquiv (v i.1) ((finsetProdCoprimeAlgEquiv s (fun j ↦ X - C (v j))
      fun _ hi _ hj hij ↦ isCoprime_X_sub_C_of_isUnit_sub (hvs hi hj hij))
      ((algEquivOfEq R (Lagrange.nodal s v) (∏ j ∈ s, (X - C (v j))) (Lagrange.nodal_eq s v))
        (mk (Lagrange.nodal s v) p)) i) = p.eval (v i)
  rw [algEquivOfEq_mk]
  exact (congrArg (quotXSubCAlgEquiv (v i.1))
    (finsetProdCoprimeAlgEquiv_mk s (fun j ↦ X - C (v j))
      (fun _ hi _ hj hij ↦ isCoprime_X_sub_C_of_isUnit_sub (hvs hi hj hij)) p i)).trans
    (quotXSubCAlgEquiv_mk (v i.1) p)

@[simp, grind =]
theorem finsetProdXSubCAlgEquiv_root {ι : Type*} (s : Finset ι) {v : ι → R}
    (hvs : (s : Set ι).Pairwise fun i j ↦ IsUnit (v i - v j)) (i : s) :
    finsetProdXSubCAlgEquiv s hvs (root (Lagrange.nodal s v)) i = v i := by
  rw [← mk_X, finsetProdXSubCAlgEquiv_mk, eval_X]

/-- Explicit polynomial representative of `(finsetProdXSubCAlgEquiv s hvs).symm r`. -/
theorem finsetProdXSubCAlgEquiv_symm_eq_mk_ringInterpolate {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {v : ι → R} (hvs : (s : Set ι).Pairwise fun i j ↦ IsUnit (v i - v j))
    (r : s → R) :
    (finsetProdXSubCAlgEquiv s hvs).symm r = mk (Lagrange.nodal s v)
      (Lagrange.ringInterpolate s v fun x ↦ if hx : x ∈ s then r ⟨x, hx⟩ else 0) := by
  rw [AlgEquiv.symm_apply_eq]; ext ⟨i, hi⟩
  rw [finsetProdXSubCAlgEquiv_mk, Lagrange.eval_ringInterpolate_at_node _ hvs hi, dite_eq_left hi]

/-- In `AdjoinRoot (Lagrange.nodal s v)`, `mk (Lagrange.nodal s v) (Lagrange.ringBasis s v i.1)`
equals `(finsetProdXSubCAlgEquiv s hvs).symm (Pi.single i 1)`. -/
theorem mk_ringBasis_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) {v : ι → R}
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) (i : s) :
    mk (Lagrange.nodal s v) (Lagrange.ringBasis s v i.1) =
      (finsetProdXSubCAlgEquiv s hvs).symm (Pi.single i 1) := by
  rw [eq_comm, AlgEquiv.symm_apply_eq]; ext j; rw [finsetProdXSubCAlgEquiv_mk]
  by_cases hji : j = i
  · subst hji; rw [Lagrange.eval_ringBasis_self hvs j.2, Pi.single_eq_same]
  · rw [Lagrange.eval_ringBasis_of_ne (fun h ↦ hji (Subtype.ext h).symm) j.2,
      Pi.single_eq_of_ne hji]

/-- For `i ∈ s`, `mk (Lagrange.nodal s v) (Lagrange.ringBasis s v i)` is idempotent. -/
theorem isIdempotentElem_mk_ringBasis {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → R}
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) {i : ι} (hi : i ∈ s) :
    IsIdempotentElem (mk (Lagrange.nodal s v) (Lagrange.ringBasis s v i)) := by
  apply (finsetProdXSubCAlgEquiv s hvs).injective; ext j
  rw [map_mul, Pi.mul_apply, finsetProdXSubCAlgEquiv_mk]
  by_cases hji : j.1 = i
  · subst hji; simp [Lagrange.eval_ringBasis_self hvs j.2]
  · simp [Lagrange.eval_ringBasis_of_ne (Ne.symm hji) j.2]

/-- For distinct `i, j : ι`, `mk (Lagrange.nodal s v) (Lagrange.ringBasis s v i)` and
`mk (Lagrange.nodal s v) (Lagrange.ringBasis s v j)` are orthogonal. -/
theorem mk_ringBasis_mul_of_ne {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → R}
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) {i j : ι} (hij : i ≠ j) :
    mk (Lagrange.nodal s v) (Lagrange.ringBasis s v i) *
      mk (Lagrange.nodal s v) (Lagrange.ringBasis s v j) = 0 := by
  apply (finsetProdXSubCAlgEquiv s hvs).injective; ext k
  rw [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply, finsetProdXSubCAlgEquiv_mk,
    finsetProdXSubCAlgEquiv_mk]
  by_cases hki : k.1 = i
  · subst hki; rw [Lagrange.eval_ringBasis_of_ne hij.symm k.2, mul_zero]
  · rw [Lagrange.eval_ringBasis_of_ne (Ne.symm hki) k.2, zero_mul]

/-- `∑ i ∈ s, mk (Lagrange.nodal s v) (Lagrange.ringBasis s v i) = 1`. -/
theorem sum_mk_ringBasis_eq_one {ι : Type*} [DecidableEq ι] (s : Finset ι) {v : ι → R}
    (hvs : (s : Set ι).Pairwise fun a b ↦ IsUnit (v a - v b)) :
    ∑ i ∈ s, mk (Lagrange.nodal s v) (Lagrange.ringBasis s v i) = 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.sum_empty, ← map_one (mk _), Lagrange.nodal_empty, mk_self]
  · rw [← map_sum, Lagrange.sum_ringBasis hvs hs, map_one]

/-- **Restricted `R`-linear quotient isomorphism**: `Polynomial.degreeLT R #s ≃ₗ[R]
AdjoinRoot (Lagrange.nodal s v)` via `AdjoinRoot.mk`. -/
noncomputable def degreeLTEquivProdXSubC {ι : Type*} (s : Finset ι) {v : ι → R}
    (hvs : (s : Set ι).Pairwise fun i j ↦ IsUnit (v i - v j)) :
    Polynomial.degreeLT R #s ≃ₗ[R] AdjoinRoot (Lagrange.nodal s v) := by
  classical
  exact (Lagrange.ringFunEquivDegreeLT hvs).trans (finsetProdXSubCAlgEquiv s hvs).symm.toLinearEquiv

@[simp, grind =]
theorem degreeLTEquivProdXSubC_apply {ι : Type*} (s : Finset ι) {v : ι → R}
    (hvs : (s : Set ι).Pairwise fun i j ↦ IsUnit (v i - v j)) (f : Polynomial.degreeLT R #s) :
    degreeLTEquivProdXSubC s hvs f = mk (Lagrange.nodal s v) f.1 := by
  classical
  apply (finsetProdXSubCAlgEquiv s hvs).injective; ext i
  change finsetProdXSubCAlgEquiv s hvs
      ((finsetProdXSubCAlgEquiv s hvs).symm (Lagrange.ringFunEquivDegreeLT hvs f)) i =
    finsetProdXSubCAlgEquiv s hvs (mk (Lagrange.nodal s v) f.1) i
  rw [AlgEquiv.apply_symm_apply, finsetProdXSubCAlgEquiv_mk, Lagrange.ringFunEquivDegreeLT_apply]

@[simp, grind =]
theorem degreeLTEquivProdXSubC_symm_apply {ι : Type*} [DecidableEq ι] (s : Finset ι) {v : ι → R}
    (hvs : (s : Set ι).Pairwise fun i j ↦ IsUnit (v i - v j))
    (x : AdjoinRoot (Lagrange.nodal s v)) :
    ((degreeLTEquivProdXSubC s hvs).symm x : R[X]) = Lagrange.ringInterpolate s v fun i ↦
      if hi : i ∈ s then finsetProdXSubCAlgEquiv s hvs x ⟨i, hi⟩ else 0 := by
  have hx : mk (Lagrange.nodal s v) ((degreeLTEquivProdXSubC s hvs).symm x : R[X]) = x := by
    rw [← degreeLTEquivProdXSubC_apply s hvs, LinearEquiv.apply_symm_apply]
  refine Lagrange.eq_ringInterpolate_of_eval_eq _ hvs
    (mem_degreeLT.mp ((degreeLTEquivProdXSubC s hvs).symm x).2) fun i hi ↦ ?_
  have hev := congrArg (fun y ↦ finsetProdXSubCAlgEquiv s hvs y ⟨i, hi⟩) hx
  rw [finsetProdXSubCAlgEquiv_mk] at hev; simpa [dite_eq_left hi] using hev

/-- Exact compatibility between `finsetProdXSubCAlgEquiv`, `degreeLTEquivProdXSubC`, and
`PaperLib.Lagrange.ringFunEquivDegreeLT`. -/
theorem finsetProdXSubCAlgEquiv_degreeLTEquivProdXSubC {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {v : ι → R} (hvs : (s : Set ι).Pairwise fun i j ↦ IsUnit (v i - v j))
    (f : Polynomial.degreeLT R #s) :
    finsetProdXSubCAlgEquiv s hvs (degreeLTEquivProdXSubC s hvs f) =
      Lagrange.ringFunEquivDegreeLT hvs f := by
  ext i; rw [degreeLTEquivProdXSubC_apply, finsetProdXSubCAlgEquiv_mk,
    Lagrange.ringFunEquivDegreeLT_apply]

end FinsetQuotient

section UnivQuotient

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- In `AdjoinRoot (∏ j, (X - C (v j)))`, `mk _ (Lagrange.ringBasis Finset.univ v i)` equals
`AdjoinRoot.coprimeFactorIdempotent`. -/
theorem mk_ringBasis_univ [DecidableEq ι] {v : ι → R}
    (hv : Pairwise fun i j ↦ IsUnit (v i - v j)) (i : ι) :
    mk (∏ j, (X - C (v j))) (Lagrange.ringBasis Finset.univ v i) =
      coprimeFactorIdempotent (fun _ _ hij ↦ isCoprime_X_sub_C_of_isUnit_sub (hv hij)) i := by
  set hcop : Pairwise (Function.onFun IsCoprime fun j ↦ X - C (v j)) :=
    fun _ _ hij ↦ isCoprime_X_sub_C_of_isUnit_sub (hv hij)
  apply (piCoprimeAlgEquiv hcop).injective; ext j; rw [piCoprimeAlgEquiv_mk]
  apply (quotXSubCAlgEquiv (v j)).injective; rw [quotXSubCAlgEquiv_mk]
  by_cases hji : j = i
  · subst hji; rw [Lagrange.eval_ringBasis_self (hv.set_pairwise _) (Finset.mem_univ j),
      piCoprimeAlgEquiv_coprimeFactorIdempotent_self, map_one]
  · rw [Lagrange.eval_ringBasis_of_ne (Ne.symm hji) (Finset.mem_univ j),
      piCoprimeAlgEquiv_coprimeFactorIdempotent_of_ne hcop hji, map_zero]

/-- In `AdjoinRoot (∏ i, (X - C (v i)))`, the class of
`PaperLib.Lagrange.ringInterpolate Finset.univ v r` equals
`(AdjoinRoot.prodXSubCAlgEquiv hv).symm r`. -/
theorem mk_ringInterpolate_univ [DecidableEq ι] {v : ι → R}
    (hv : Pairwise fun i j ↦ IsUnit (v i - v j)) (r : ι → R) :
    mk (∏ i, (X - C (v i))) (Lagrange.ringInterpolate Finset.univ v r) =
      (prodXSubCAlgEquiv hv).symm r := by
  symm; rw [AlgEquiv.symm_apply_eq, prodXSubCAlgEquiv_mk]; ext i
  exact (Lagrange.eval_ringInterpolate_at_node r (hv.set_pairwise _) (Finset.mem_univ i)).symm

/-- Explicit polynomial representative of `(AdjoinRoot.prodXSubCAlgEquiv hv).symm r`. -/
theorem prodXSubCAlgEquiv_symm_eq_mk_ringInterpolate [DecidableEq ι] {v : ι → R}
    (hv : Pairwise fun i j ↦ IsUnit (v i - v j)) (r : ι → R) :
    (prodXSubCAlgEquiv hv).symm r =
      mk (∏ i, (X - C (v i))) (Lagrange.ringInterpolate Finset.univ v r) :=
  (mk_ringInterpolate_univ hv r).symm

/-- Restricted `R`-linear isomorphism `Polynomial.degreeLT R (Fintype.card ι) ≃ₗ[R]
AdjoinRoot (∏ i, (X - C (v i)))`. -/
noncomputable def degreeLTEquivProdXSubCUniv {v : ι → R}
    (hv : Pairwise fun i j ↦ IsUnit (v i - v j)) :
    Polynomial.degreeLT R (Fintype.card ι) ≃ₗ[R] AdjoinRoot (∏ i, (X - C (v i))) := by
  classical
  let e1 : Polynomial.degreeLT R (Fintype.card ι) ≃ₗ[R] (ι → R) :=
    { toFun := fun f i ↦ f.1.eval (v i)
      map_add' := fun _ _ ↦ funext fun _ ↦ eval_add
      map_smul' := fun _ _ ↦ funext <| by simp
      invFun := fun r ↦
        ⟨Lagrange.ringInterpolate Finset.univ v r, mem_degreeLT.2 <| by
          rw [← Finset.card_univ (α := ι)]
          exact Lagrange.degree_ringInterpolate_lt r (hv.set_pairwise _)⟩
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| by
        refine (Lagrange.eq_ringInterpolate (hv.set_pairwise _) ?_).symm
        rw [Finset.card_univ]; exact mem_degreeLT.1 hf
      right_inv := fun r ↦ funext fun i ↦
        Lagrange.eval_ringInterpolate_at_node r (hv.set_pairwise _) (Finset.mem_univ i) }
  exact e1.trans (prodXSubCAlgEquiv hv).symm.toLinearEquiv

@[simp, grind =]
theorem degreeLTEquivProdXSubCUniv_apply {v : ι → R}
    (hv : Pairwise fun i j ↦ IsUnit (v i - v j))
    (f : Polynomial.degreeLT R (Fintype.card ι)) :
    degreeLTEquivProdXSubCUniv hv f = mk (∏ i, (X - C (v i))) f.1 := by
  classical
  apply (prodXSubCAlgEquiv hv).injective; ext i
  change prodXSubCAlgEquiv hv ((prodXSubCAlgEquiv hv).symm fun j ↦ f.1.eval (v j)) i =
    prodXSubCAlgEquiv hv (mk (∏ j, (X - C (v j))) f.1) i
  rw [AlgEquiv.apply_symm_apply, prodXSubCAlgEquiv_mk]

@[simp, grind =]
theorem degreeLTEquivProdXSubCUniv_symm_apply [DecidableEq ι] {v : ι → R}
    (hv : Pairwise fun i j ↦ IsUnit (v i - v j)) (x : AdjoinRoot (∏ i, (X - C (v i)))) :
    ((degreeLTEquivProdXSubCUniv hv).symm x : R[X]) =
      Lagrange.ringInterpolate Finset.univ v fun i ↦ prodXSubCAlgEquiv hv x i := by
  have hx : mk (∏ i, (X - C (v i))) ((degreeLTEquivProdXSubCUniv hv).symm x : R[X]) = x := by
    rw [← degreeLTEquivProdXSubCUniv_apply hv, LinearEquiv.apply_symm_apply]
  refine Lagrange.eq_ringInterpolate_of_eval_eq _ (hv.set_pairwise _)
    (by simpa [Finset.card_univ] using mem_degreeLT.mp ((degreeLTEquivProdXSubCUniv hv).symm x).2)
    fun i _ ↦ ?_
  have hev := congrArg (fun y ↦ prodXSubCAlgEquiv hv y i) hx
  simpa [prodXSubCAlgEquiv_mk] using hev

/-- Exact compatibility between `prodXSubCAlgEquiv` and `degreeLTEquivProdXSubCUniv`. -/
theorem prodXSubCAlgEquiv_degreeLTEquivProdXSubCUniv {v : ι → R}
    (hv : Pairwise fun i j ↦ IsUnit (v i - v j))
    (f : Polynomial.degreeLT R (Fintype.card ι)) :
    prodXSubCAlgEquiv hv (degreeLTEquivProdXSubCUniv hv f) = fun i ↦ f.1.eval (v i) := by
  rw [degreeLTEquivProdXSubCUniv_apply, prodXSubCAlgEquiv_mk]

end UnivQuotient

end PaperLib.AdjoinRoot

end AdjoinRootLagrange

namespace PaperLib.Polynomial

open _root_.Polynomial PaperLib

section ModByMonicLagrange

variable {R ι : Type*} [CommRing R]

/-- **Monic Euclidean remainder as Lagrange interpolation**: for any `s : Finset ι` and nodes
`v : ι → R` with pairwise unit differences on `s`, the remainder of `p : R[X]` modulo
`Lagrange.nodal s v` equals `PaperLib.Lagrange.ringInterpolate s v fun i ↦ p.eval (v i)`. Holds
unconditionally, including for `s = ∅` and trivial rings `Subsingleton R`. -/
theorem modByMonic_nodal_eq_ringInterpolate [DecidableEq ι] (s : Finset ι) {v : ι → R}
    (hvs : (s : Set ι).Pairwise fun i j ↦ IsUnit (v i - v j)) (p : R[X]) :
    p %ₘ Lagrange.nodal s v = Lagrange.ringInterpolate s v fun i ↦ p.eval (v i) := by
  refine Lagrange.eq_ringInterpolate_of_eval_eq _ hvs ?_ fun i hi ↦ ?_
  · nontriviality R
    rw [← Lagrange.degree_nodal (s := s) (v := v)]
    exact degree_modByMonic_lt p Lagrange.nodal_monic
  · rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, Lagrange.eval_nodal_at_node hi, zero_mul,
      sub_zero]

/-- Specialization of `PaperLib.Polynomial.modByMonic_nodal_eq_ringInterpolate` to `Finset.univ`
over `[Fintype ι]`. -/
theorem modByMonic_prod_X_sub_C_eq_ringInterpolate [Fintype ι] [DecidableEq ι] {v : ι → R}
    (hv : Pairwise fun i j ↦ IsUnit (v i - v j)) (p : R[X]) :
    p %ₘ ∏ i, (X - C (v i)) = Lagrange.ringInterpolate Finset.univ v fun i ↦ p.eval (v i) := by
  rw [← Lagrange.nodal_eq, modByMonic_nodal_eq_ringInterpolate Finset.univ (hv.set_pairwise _) p]

end ModByMonicLagrange

end PaperLib.Polynomial

end
