module

public import PaperLib.KnotTheory.Homfly.Integral

import PaperLib.KnotTheory.JonesPolynomial.SpecialValues

/-!
# Variable-Sign Symmetries, Laurent z-Slices, and Characteristic-Free Parity of HOMFLY-PT
Laurent $z$-slice linear extraction, finite $z$-support reconstruction, and canonical inclusion of
$R[a, a^{-1}]$ into two-variable Laurent polynomials $(R[z, z^{-1}])[a, a^{-1}]$; individual
$a$-sign and $z$-sign algebra automorphisms together with even-$z$ polynomial compression and
$z^2$-evaluation recovery; component-count sign symmetries of the integral, universal
commutative-ring, and field-level reduced and unreduced HOMFLY-PT polynomials; characteristic-free
individual exponent parity over arbitrary commutative rings (including characteristic $2$); and
unconditional component-count parity of extremal HOMFLY-PT $a$-exponents together with evenness of
the HOMFLY-PT $a$-spread over arbitrary fields.

## Main declarations
- `TauCeti.KnotTheory.homflyZSlice`, `TauCeti.KnotTheory.homflyIncludeA`,
  `TauCeti.KnotTheory.homflyZSupport`: $R$-linear extraction of the $z^k$-slice in $R[a, a^{-1}]$,
  canonical ring inclusion $R[a, a^{-1}] \to (R[z, z^{-1}])[a, a^{-1}]$, and finite $z$-exponent
  support with exact slice reconstruction `TauCeti.KnotTheory.sum_homflyZSupport_mul_C_T`.
- `TauCeti.KnotTheory.homflyNegAEquiv`, `TauCeti.KnotTheory.homflyNegZEquiv`,
  `TauCeti.KnotTheory.homflyEvenZCompress`: individual variable-sign $R$-algebra automorphisms
  ($a \mapsto -a$ and $z \mapsto -z$) factoring `TauCeti.KnotTheory.homflyParityEquiv`, and
  even-$z$ polynomial compression into $(R[a, a^{-1}])[X]$ with reconstruction theorem
  `TauCeti.KnotTheory.eval₂_homflyIncludeA_C_T_two_homflyEvenZCompress`.
- `TauCeti.MarkovBraid.homflyNegAEquiv_intReducedHomfly`,
  `TauCeti.MarkovBraid.homflyNegZEquiv_intReducedHomfly`,
  `TauCeti.MarkovBraid.homflyNegAEquiv_ringReducedHomfly`,
  `TauCeti.MarkovBraid.homflyNegZEquiv_ringReducedHomfly`,
  `TauCeti.MarkovBraid.homflyNegAEquiv_ringHomfly`,
  `TauCeti.MarkovBraid.homflyNegZEquiv_ringHomfly`: component-count sign symmetries over
  $\mathbb{Z}$, every commutative ring $R$, and every field $K$.
- `TauCeti.MarkovBraid.coeff_ringReducedHomfly_eq_zero_of_not_even_a`,
  `TauCeti.MarkovBraid.coeff_ringReducedHomfly_eq_zero_of_not_even_z`,
  `TauCeti.MarkovBraid.coeff_ringHomfly_eq_zero_of_not_even_a`,
  `TauCeti.MarkovBraid.coeff_ringHomfly_eq_zero_of_not_even_z`: characteristic-free vanishing of
  coefficients of opposite parity to $c(\beta) - 1$ (reduced) or $c(\beta)$ (unreduced).
- `TauCeti.MarkovBraid.even_homflyMinExp_sub_componentCount_sub_one`,
  `TauCeti.MarkovBraid.even_homflyMaxExp_sub_componentCount_sub_one`,
  `TauCeti.MarkovBraid.even_homflySpread`: unconditional parity of extremal $a$-exponents and
  evenness of `homflySpread` over every field $K$.
-/

public noncomputable section

open scoped LaurentPolynomial Polynomial

namespace TauCeti

/-! ### 1. Laurent $z$-slice extraction, $a$-variable inclusion, and finite $z$-support -/

namespace KnotTheory

open LaurentPolynomial PaperLib.KnotTheory PaperLib.LaurentPolynomial

section ZSlice

private def homflyZSliceFun (R : Type*) [CommSemiring R] (k : ℤ) (Q : R[T;T⁻¹][T;T⁻¹]) : R[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff
    (Q.coeff.mapRange (fun p ↦ p.coeff k)
      (by rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]))

/-- $R$-linear extraction of the $z^k$-slice $[z^k] Q = \sum_{j \in \mathbb{Z}} ([a^j z^k] Q) a^j$
from a two-variable Laurent polynomial $Q \in (R[z, z^{-1}])[a, a^{-1}]$. -/
def homflyZSlice (R : Type*) [CommSemiring R] (k : ℤ) : R[T;T⁻¹][T;T⁻¹] →ₗ[R] R[T;T⁻¹] where
  toFun := homflyZSliceFun R k
  map_add' P Q := by
    ext j; simp only [homflyZSliceFun, AddMonoidAlgebra.coeff_ofCoeff, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.mapRange_apply]
  map_smul' r Q := by
    ext j; simp only [homflyZSliceFun, AddMonoidAlgebra.coeff_ofCoeff, RingHom.id_apply,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.mapRange_apply]

/-- Defining equation for `TauCeti.KnotTheory.homflyZSlice`. -/
theorem homflyZSlice_def (R : Type*) [CommSemiring R] (k : ℤ) (Q : R[T;T⁻¹][T;T⁻¹]) :
    homflyZSlice R k Q = AddMonoidAlgebra.ofCoeff
      (Q.coeff.mapRange (fun p ↦ p.coeff k) (by rw [AddMonoidAlgebra.coeff_zero]; rfl)) := (rfl)

/-- Canonical ring homomorphism embedding the outer Laurent ring $R[a, a^{-1}]$ into
$(R[z, z^{-1}])[a, a^{-1}]$ via $a \mapsto a$ and scalars into $z^0$. -/
def homflyIncludeA (R : Type*) [CommSemiring R] : R[T;T⁻¹] →+* R[T;T⁻¹][T;T⁻¹] :=
  eval₂ (C.comp C) (genericUnit (R[T;T⁻¹]))

/-- Defining equation for `TauCeti.KnotTheory.homflyIncludeA`. -/
theorem homflyIncludeA_def (R : Type*) [CommSemiring R] :
    homflyIncludeA R = eval₂ (C.comp C) (genericUnit (R[T;T⁻¹])) := (rfl)

section ZSliceLemmas

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
/-- The $j$-th coefficient of the $z^k$-slice of `Q` is the $a^j z^k$-coefficient of `Q`. -/
@[simp, grind =] theorem coeff_homflyZSlice (k : ℤ) (Q : R[T;T⁻¹][T;T⁻¹]) (j : ℤ) :
    (homflyZSlice R k Q).coeff j = (Q.coeff j).coeff k := by
  change (homflyZSliceFun R k Q).coeff j = _
  rw [homflyZSliceFun, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply]

/-- Two elements of $(R[z, z^{-1}])[a, a^{-1}]$ are equal if all of their $z$-slices agree. -/
theorem ext_homflyZSlice {P Q : R[T;T⁻¹][T;T⁻¹]}
    (h : ∀ k : ℤ, homflyZSlice R k P = homflyZSlice R k Q) : P = Q := by
  ext j k; simpa only [coeff_homflyZSlice] using congrArg (fun p : R[T;T⁻¹] ↦ p.coeff j) (h k)

/-- The $z^k$-slice of the outer Laurent monomial `T j` is `T j` when `k = 0` and `0` otherwise. -/
@[simp, grind =] theorem homflyZSlice_T (k j : ℤ) :
    homflyZSlice R k (T j) = if k = 0 then T j else 0 := by
  ext m
  rw [coeff_homflyZSlice, T_apply, apply_ite (fun p : R[T;T⁻¹] ↦ p.coeff m), T_apply,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hjm : j = m
  · subst hjm; rw [ite_eq_left rfl, ← T_zero, T_apply, ite_eq_left rfl]
    split_ifs <;> [rfl; omega; omega; rfl]
  · simp [hjm]

/-- The $z^k$-slice of `1` is `1` when `k = 0` and `0` otherwise. -/
@[simp] theorem homflyZSlice_one (k : ℤ) : homflyZSlice R k 1 = if k = 0 then 1 else 0 := by
  simpa only [T_zero] using homflyZSlice_T (R := R) k 0

/-- The $z^k$-slice of an outer constant `C p` is the constant `C (p.coeff k)`. -/
theorem homflyZSlice_C (k : ℤ) (p : R[T;T⁻¹]) : homflyZSlice R k (C p) = C (p.coeff k) := by
  ext j
  rw [coeff_homflyZSlice, ← single_eq_C, ← single_eq_C, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- The $z^k$-slice of the inner Laurent monomial `C (T m)` is `1` when `m = k` and `0`
otherwise. -/
@[simp, grind =] theorem homflyZSlice_C_T (k m : ℤ) :
    homflyZSlice R k (C (T m)) = if m = k then 1 else 0 := by
  rw [homflyZSlice_C, T_apply, apply_ite C, map_one, map_zero]

/-- Multiplying on the left by `T s` commutes with taking the $z^k$-slice. -/
@[grind =] theorem homflyZSlice_T_mul (k s : ℤ) (Q : R[T;T⁻¹][T;T⁻¹]) :
    homflyZSlice R k (T s * Q) = T s * homflyZSlice R k Q := by
  ext j; rw [coeff_homflyZSlice, coeff_T_mul, coeff_T_mul, coeff_homflyZSlice]

/-- Multiplying on the right by `T s` commutes with taking the $z^k$-slice. -/
@[simp, grind =] theorem homflyZSlice_mul_T (k s : ℤ) (Q : R[T;T⁻¹][T;T⁻¹]) :
    homflyZSlice R k (Q * T s) = homflyZSlice R k Q * T s := by
  rw [mul_comm Q, homflyZSlice_T_mul, mul_comm]

/-- Left multiplication by `C (T m)` shifts the $z^k$-slice to `homflyZSlice R (k - m) Q`. -/
@[simp, grind =] theorem homflyZSlice_C_T_mul (k m : ℤ) (Q : R[T;T⁻¹][T;T⁻¹]) :
    homflyZSlice R k (C (T m) * Q) = homflyZSlice R (k - m) Q := by
  ext j; rw [coeff_homflyZSlice, coeff_C_mul, coeff_T_mul, coeff_homflyZSlice]

/-- Right multiplication by `C (T m)` shifts the $z^k$-slice to `homflyZSlice R (k - m) Q`. -/
@[simp, grind =] theorem homflyZSlice_mul_C_T (k m : ℤ) (Q : R[T;T⁻¹][T;T⁻¹]) :
    homflyZSlice R k (Q * C (T m)) = homflyZSlice R (k - m) Q := by
  rw [mul_comm Q, homflyZSlice_C_T_mul]

/-- Scalar functoriality of `homflyZSlice` along any ring homomorphism `f : R →+* S`. -/
@[simp, grind =] theorem mapRingHom_homflyZSlice (f : R →+* S) (k : ℤ) (Q : R[T;T⁻¹][T;T⁻¹]) :
    AddMonoidAlgebra.mapRingHom ℤ f (homflyZSlice R k Q) =
      homflyZSlice S k (homflyMapRingHom f Q) := by ext j; simp [coeff_homflyZSlice]

/-- `homflyIncludeA R` sends `T j` to `T j`. -/
@[simp, grind =] theorem homflyIncludeA_T (j : ℤ) : homflyIncludeA R (T j) = T j := by
  rw [homflyIncludeA_def, eval₂_T, genericUnit_zpow_val]

/-- `homflyIncludeA R` sends scalars `C r` to `C (C r)`. -/
@[simp, grind =] theorem homflyIncludeA_C (r : R) : homflyIncludeA R (C r) = C (C r) := by
  rw [homflyIncludeA_def, eval₂_C, RingHom.comp_apply]

private theorem homflyIncludeA_eq_mapRingHom :
    homflyIncludeA R = AddMonoidAlgebra.mapRingHom ℤ C := by
  refine RingHom.ext fun p ↦ ?_
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a =>
    rw [map_mul, map_mul, homflyIncludeA_C, homflyIncludeA_T]; congr 1
    · symm; rw [← single_eq_C, AddMonoidAlgebra.mapRingHom_single, single_eq_C, single_eq_C]
    · symm; rw [T, AddMonoidAlgebra.mapRingHom_single, map_one, T]

/-- The $j$-th outer coefficient of `homflyIncludeA R p` is `C (p.coeff j)`. -/
@[simp, grind =] theorem coeff_homflyIncludeA (p : R[T;T⁻¹]) (j : ℤ) :
    (homflyIncludeA R p).coeff j = C (p.coeff j) := by rw [homflyIncludeA_eq_mapRingHom]; simp

/-- Iterated Laurent evaluation of `homflyIncludeA R p` depends only on the outer unit `a`. -/
@[simp, grind =] theorem eval₂_homflyIncludeA {A : Type*} [CommSemiring A] (g : R →+* A)
    (u a : Aˣ) (p : R[T;T⁻¹]) :
    eval₂ (eval₂ g u) a (homflyIncludeA R p) = eval₂ g a p := by
  have hinner : (eval₂ g u).comp (C : R →+* R[T;T⁻¹]) = g := RingHom.ext fun r ↦ eval₂_C g u r
  rw [homflyIncludeA_eq_mapRingHom, eval₂_mapRingHom, hinner]

/-- Taking the $z^k$-slice is $R[a, a^{-1}]$-linear with respect to `homflyIncludeA R`. -/
@[simp, grind =] theorem homflyZSlice_homflyIncludeA_mul (k : ℤ) (p : R[T;T⁻¹])
    (Q : R[T;T⁻¹][T;T⁻¹]) :
    homflyZSlice R k (homflyIncludeA R p * Q) = p * homflyZSlice R k Q := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, add_mul]
  | C_mul_T n a =>
    rw [(homflyIncludeA R).map_mul, homflyIncludeA_C, homflyIncludeA_T, mul_assoc]; ext j
    rw [coeff_homflyZSlice, coeff_C_mul, coeff_C_mul, ← coeff_homflyZSlice, homflyZSlice_T_mul,
      mul_assoc, coeff_C_mul]

/-- The finite set of $z$-exponents appearing with nonzero coefficient in $Q$. -/
def homflyZSupport (Q : R[T;T⁻¹][T;T⁻¹]) : Finset ℤ :=
  Q.coeff.support.biUnion fun j ↦ (Q.coeff j).coeff.support

/-- Defining equation for `TauCeti.KnotTheory.homflyZSupport`. -/
theorem homflyZSupport_def (Q : R[T;T⁻¹][T;T⁻¹]) :
    homflyZSupport Q = Q.coeff.support.biUnion fun j ↦ (Q.coeff j).coeff.support := (rfl)

/-- An integer $k$ belongs to `homflyZSupport Q` if and only if the $z^k$-slice of $Q$ is
nonzero. -/
@[simp, grind =] theorem mem_homflyZSupport_iff {Q : R[T;T⁻¹][T;T⁻¹]} {k : ℤ} :
    k ∈ homflyZSupport Q ↔ homflyZSlice R k Q ≠ 0 := by
  rw [homflyZSupport_def, Finset.mem_biUnion]; constructor
  · rintro ⟨j, _, hk⟩ h0
    exact Finsupp.mem_support_iff.mp hk (by simpa using congrArg (fun p : R[T;T⁻¹] ↦ p.coeff j) h0)
  · intro hk
    have hex : ∃ j : ℤ, (Q.coeff j).coeff k ≠ 0 := by
      by_contra! hall; exact hk (by ext j; simp [hall j])
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finsupp.mem_support_iff.mpr fun h0 ↦ by simp [h0] at hj,
      Finsupp.mem_support_iff.mpr hj⟩

/-- The set of integers $k$ for which `homflyZSlice R k Q ≠ 0` is finite. -/
theorem finite_setOf_homflyZSlice_ne_zero (Q : R[T;T⁻¹][T;T⁻¹]) :
    {k : ℤ | homflyZSlice R k Q ≠ 0}.Finite :=
  (homflyZSupport Q).finite_toSet.subset fun _ hk ↦ mem_homflyZSupport_iff.mpr hk

/-- Finite $z$-slice expansion: every $Q \in (R[z, z^{-1}])[a, a^{-1}]$ is reconstructed as the
sum over `homflyZSupport Q` of its embedded $z^k$-slices multiplied by $z^k = C(T(k))$. -/
theorem sum_homflyZSupport_mul_C_T (Q : R[T;T⁻¹][T;T⁻¹]) :
    ∑ k ∈ homflyZSupport Q, homflyIncludeA R (homflyZSlice R k Q) * C (T k) = Q := by
  ext j m
  have hsum1 :
      (∑ k ∈ homflyZSupport Q, homflyIncludeA R (homflyZSlice R k Q) * C (T k)).coeff j =
        ∑ k ∈ homflyZSupport Q, (homflyIncludeA R (homflyZSlice R k Q) * C (T k)).coeff j := by
    simp [AddMonoidAlgebra.coeff_sum]
  have hsum2 :
      (∑ k ∈ homflyZSupport Q,
          (homflyIncludeA R (homflyZSlice R k Q) * C (T k)).coeff j).coeff m =
        ∑ k ∈ homflyZSupport Q,
          ((homflyIncludeA R (homflyZSlice R k Q) * C (T k)).coeff j).coeff m := by
    simp [AddMonoidAlgebra.coeff_sum]
  rw [hsum1, hsum2]
  have hterm : ∀ k : ℤ,
      ((homflyIncludeA R (homflyZSlice R k Q) * C (T k)).coeff j).coeff m =
        if k = m then (Q.coeff j).coeff m else 0 := fun k ↦ by
    rw [mul_comm, coeff_C_mul, coeff_homflyIncludeA, mul_comm, coeff_C_mul, coeff_homflyZSlice,
      T_apply, mul_ite, mul_one, mul_zero]
    split_ifs with hkm <;> [subst hkm; skip] <;> rfl
  simp only [hterm, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · symm; by_contra hne
    exact hm (mem_homflyZSupport_iff.mpr fun h0 ↦
      hne (by simpa using congrArg (fun p : R[T;T⁻¹] ↦ p.coeff j) h0))

end ZSliceLemmas

end ZSlice

/-- Multiplying $Q$ by the universal unknot factor $\delta_{\mathrm{H}}(R) = (a - a^{-1}) z^{-1}$
shifts $z$-slices upward by $1$ and multiplies them by $a - a^{-1}$. -/
@[simp, grind =] theorem homflyZSlice_ringHomflyUnknot_mul {R : Type*} [CommRing R] (k : ℤ)
    (Q : R[T;T⁻¹][T;T⁻¹]) :
    homflyZSlice R k (ringHomflyUnknot R * Q) = (T 1 - T (-1)) * homflyZSlice R (k + 1) Q := by
  have heq : ringHomflyUnknot R * Q = C (T (-1)) * (T 1 * Q - T (-1) * Q) := by
    rw [ringHomflyUnknot_def]; ring
  rw [heq, homflyZSlice_C_T_mul, sub_neg_eq_add, map_sub, homflyZSlice_T_mul, homflyZSlice_T_mul,
    sub_mul]

/-! ### 2. Separate variable-sign automorphisms and even-$z$ polynomial compression -/

section SignAutomorphisms

section CommRing

variable (R : Type*) [CommRing R]

private def homflyNegAAlgHom : R[T;T⁻¹][T;T⁻¹] →ₐ[R] R[T;T⁻¹][T;T⁻¹] :=
  (rescale (R[T;T⁻¹]) (-1 : (R[T;T⁻¹])ˣ)).restrictScalars R

private theorem coeff_homflyNegAAlgHom (P : R[T;T⁻¹][T;T⁻¹]) (j k : ℤ) :
    ((homflyNegAAlgHom R P).coeff j).coeff k = (-1 : R) ^ j.natAbs * (P.coeff j).coeff k := by
  change ((rescale (R[T;T⁻¹]) (-1 : (R[T;T⁻¹])ˣ) P).coeff j).coeff k = _
  rw [coeff_rescale, show (((-1 : (R[T;T⁻¹])ˣ) ^ j : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) =
      C ((-1 : R) ^ j.natAbs) by
    cases j with
    | ofNat _ => simp
    | negSucc _ => simp [zpow_negSucc], coeff_C_mul]

private theorem homflyNegAAlgHom_comp_self :
    (homflyNegAAlgHom R).comp (homflyNegAAlgHom R) = AlgHom.id R _ := by
  refine AlgHom.ext fun P ↦ ?_; ext j k
  rw [AlgHom.comp_apply, AlgHom.id_apply, coeff_homflyNegAAlgHom, coeff_homflyNegAAlgHom,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The **$a$-sign automorphism** $\varepsilon_{a, R}$ on $(R[z, z^{-1}])[a, a^{-1}]$, realized as
an $R$-algebra automorphism sending $a \mapsto -a$ and $z \mapsto z$. -/
def homflyNegAEquiv : R[T;T⁻¹][T;T⁻¹] ≃ₐ[R] R[T;T⁻¹][T;T⁻¹] :=
  AlgEquiv.ofAlgHom (homflyNegAAlgHom R) (homflyNegAAlgHom R)
    (homflyNegAAlgHom_comp_self R) (homflyNegAAlgHom_comp_self R)

/-- Defining formula for `TauCeti.KnotTheory.homflyNegAEquiv`. -/
theorem homflyNegAEquiv_def (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyNegAEquiv R P = rescale (R[T;T⁻¹]) (-1 : (R[T;T⁻¹])ˣ) P := by
  change homflyNegAAlgHom R P = _; rfl

/-- The $a$-sign automorphism `homflyNegAEquiv R` is self-inverse. -/
@[simp] theorem homflyNegAEquiv_symm : (homflyNegAEquiv R).symm = homflyNegAEquiv R :=
  AlgEquiv.ext fun _ ↦ rfl

/-- The $a$-sign automorphism `homflyNegAEquiv R` is an involution. -/
@[simp, grind =] theorem homflyNegAEquiv_apply_apply (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyNegAEquiv R (homflyNegAEquiv R P) = P := (homflyNegAEquiv R).symm_apply_apply P

/-- Action of `homflyNegAEquiv R` on the outer monomial `T j`. -/
@[simp, grind =] theorem homflyNegAEquiv_T (j : ℤ) :
    homflyNegAEquiv R (T j) = (-1) ^ j.natAbs * T j := by
  rw [homflyNegAEquiv_def, rescale_T]
  cases j with
  | ofNat _ => simp
  | negSucc _ => simp [zpow_negSucc]

/-- `homflyNegAEquiv R` fixes outer constants `C p`. -/
@[simp, grind =] theorem homflyNegAEquiv_C (p : R[T;T⁻¹]) : homflyNegAEquiv R (C p) = C p := by
  rw [homflyNegAEquiv_def, rescale_C]

/-- `homflyNegAEquiv R` fixes inner Laurent monomials `C (T k)`. -/
@[grind =] theorem homflyNegAEquiv_C_T (k : ℤ) : homflyNegAEquiv R (C (T k)) = C (T k) :=
  homflyNegAEquiv_C R (T k)

/-- Coefficient formula for `homflyNegAEquiv`: the coefficient of $a^j z^k$ is multiplied by
$(-1)^{\lvert j \rvert}$. -/
@[simp, grind =] theorem coeff_homflyNegAEquiv (P : R[T;T⁻¹][T;T⁻¹]) (j k : ℤ) :
    ((homflyNegAEquiv R P).coeff j).coeff k = (-1 : R) ^ j.natAbs * (P.coeff j).coeff k :=
  coeff_homflyNegAAlgHom R P j k

/-- Interaction of `homflyZSlice` with `homflyNegAEquiv`: each $z^k$-slice is rescaled by
$a \mapsto -a$. -/
@[simp, grind =] theorem homflyZSlice_homflyNegAEquiv (k : ℤ) (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyZSlice R k (homflyNegAEquiv R P) = rescale R (-1 : Rˣ) (homflyZSlice R k P) := by
  ext j
  rw [coeff_homflyZSlice, coeff_homflyNegAEquiv, coeff_rescale, coeff_homflyZSlice]
  cases j with
  | ofNat _ => simp
  | negSucc _ => simp [zpow_negSucc]

private def homflyNegZAlgHom : R[T;T⁻¹][T;T⁻¹] →ₐ[R] R[T;T⁻¹][T;T⁻¹] :=
  AddMonoidAlgebra.mapAlgHom ℤ (rescale R (-1 : Rˣ))

private theorem coeff_homflyNegZAlgHom (P : R[T;T⁻¹][T;T⁻¹]) (j k : ℤ) :
    ((homflyNegZAlgHom R P).coeff j).coeff k = (-1 : R) ^ k.natAbs * (P.coeff j).coeff k := by
  change (rescale R (-1 : Rˣ) (P.coeff j)).coeff k = _
  rw [coeff_rescale]
  cases k with
  | ofNat _ => simp
  | negSucc _ => simp [zpow_negSucc]

private theorem homflyNegZAlgHom_comp_self :
    (homflyNegZAlgHom R).comp (homflyNegZAlgHom R) = AlgHom.id R _ := by
  refine AlgHom.ext fun P ↦ ?_; ext j k
  rw [AlgHom.comp_apply, AlgHom.id_apply, coeff_homflyNegZAlgHom, coeff_homflyNegZAlgHom,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The **$z$-sign automorphism** $\varepsilon_{z, R}$ on $(R[z, z^{-1}])[a, a^{-1}]$, realized as
an $R$-algebra automorphism sending $a \mapsto a$ and $z \mapsto -z$. -/
def homflyNegZEquiv : R[T;T⁻¹][T;T⁻¹] ≃ₐ[R] R[T;T⁻¹][T;T⁻¹] :=
  AlgEquiv.ofAlgHom (homflyNegZAlgHom R) (homflyNegZAlgHom R)
    (homflyNegZAlgHom_comp_self R) (homflyNegZAlgHom_comp_self R)

/-- Defining formula for `TauCeti.KnotTheory.homflyNegZEquiv`. -/
theorem homflyNegZEquiv_def (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyNegZEquiv R P = AddMonoidAlgebra.mapAlgHom ℤ (rescale R (-1 : Rˣ)) P := by
  change homflyNegZAlgHom R P = _; rfl

/-- The $z$-sign automorphism `homflyNegZEquiv R` is self-inverse. -/
@[simp] theorem homflyNegZEquiv_symm : (homflyNegZEquiv R).symm = homflyNegZEquiv R :=
  AlgEquiv.ext fun _ ↦ rfl

/-- The $z$-sign automorphism `homflyNegZEquiv R` is an involution. -/
@[simp, grind =] theorem homflyNegZEquiv_apply_apply (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyNegZEquiv R (homflyNegZEquiv R P) = P := (homflyNegZEquiv R).symm_apply_apply P

/-- `homflyNegZEquiv R` fixes outer Laurent monomials `T j`. -/
@[simp, grind =] theorem homflyNegZEquiv_T (j : ℤ) : homflyNegZEquiv R (T j) = T j := by
  rw [homflyNegZEquiv_def, mapAlgHom_T]

/-- Action of `homflyNegZEquiv R` on outer constants `C p` rescales $z \mapsto -z$. -/
theorem homflyNegZEquiv_C (p : R[T;T⁻¹]) :
    homflyNegZEquiv R (C p) = C (rescale R (-1 : Rˣ) p) := by rw [homflyNegZEquiv_def, mapAlgHom_C]

/-- Action of `homflyNegZEquiv R` on inner Laurent monomials `C (T k)`. -/
@[simp, grind =] theorem homflyNegZEquiv_C_T (k : ℤ) :
    homflyNegZEquiv R (C (T k)) = (-1) ^ k.natAbs * C (T k) := by
  rw [homflyNegZEquiv_C, rescale_T]
  cases k with
  | ofNat _ => simp
  | negSucc _ => simp [zpow_negSucc]

/-- Coefficient formula for `homflyNegZEquiv`: the coefficient of $a^j z^k$ is multiplied by
$(-1)^{\lvert k \rvert}$. -/
@[simp, grind =] theorem coeff_homflyNegZEquiv (P : R[T;T⁻¹][T;T⁻¹]) (j k : ℤ) :
    ((homflyNegZEquiv R P).coeff j).coeff k = (-1 : R) ^ k.natAbs * (P.coeff j).coeff k :=
  coeff_homflyNegZAlgHom R P j k

/-- Interaction of `homflyZSlice` with `homflyNegZEquiv`: the $z^k$-slice is multiplied by
$(-1)^{\lvert k \rvert}$. -/
@[simp, grind =] theorem homflyZSlice_homflyNegZEquiv (k : ℤ) (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyZSlice R k (homflyNegZEquiv R P) = (-1) ^ k.natAbs * homflyZSlice R k P := by
  ext j
  rw [coeff_homflyZSlice, coeff_homflyNegZEquiv, ← map_one (C : R →+* R[T;T⁻¹]), ← map_neg C,
    ← map_pow C, coeff_C_mul, coeff_homflyZSlice]

/-- Composing `homflyNegAEquiv` followed by `homflyNegZEquiv` gives `homflyParityEquiv`. -/
@[simp, grind =] theorem homflyNegAEquiv_trans_homflyNegZEquiv :
    (homflyNegAEquiv R).trans (homflyNegZEquiv R) = homflyParityEquiv R := by
  refine AlgEquiv.ext fun P ↦ ?_; ext j k
  rw [AlgEquiv.trans_apply, coeff_homflyNegZEquiv, coeff_homflyNegAEquiv, coeff_homflyParityEquiv,
    ← mul_assoc, ← Int.coe_negOnePow R k, ← Int.coe_negOnePow R j,
    ← Int.coe_negOnePow R (j + k), ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, add_comm]

/-- Composing `homflyNegZEquiv` followed by `homflyNegAEquiv` gives `homflyParityEquiv`. -/
@[simp, grind =] theorem homflyNegZEquiv_trans_homflyNegAEquiv :
    (homflyNegZEquiv R).trans (homflyNegAEquiv R) = homflyParityEquiv R := by
  refine AlgEquiv.ext fun P ↦ ?_; ext j k
  rw [AlgEquiv.trans_apply, coeff_homflyNegAEquiv, coeff_homflyNegZEquiv, coeff_homflyParityEquiv,
    ← mul_assoc, ← Int.coe_negOnePow R j, ← Int.coe_negOnePow R k,
    ← Int.coe_negOnePow R (j + k), ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]

/-- Pointwise factorization of `homflyParityEquiv` as `homflyNegAEquiv ∘ homflyNegZEquiv`. -/
@[simp, grind =] theorem homflyNegAEquiv_homflyNegZEquiv (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyNegAEquiv R (homflyNegZEquiv R P) = homflyParityEquiv R P := by
  rw [← homflyNegZEquiv_trans_homflyNegAEquiv, AlgEquiv.trans_apply]

/-- Pointwise factorization of `homflyParityEquiv` as `homflyNegZEquiv ∘ homflyNegAEquiv`. -/
@[simp, grind =] theorem homflyNegZEquiv_homflyNegAEquiv (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyNegZEquiv R (homflyNegAEquiv R P) = homflyParityEquiv R P := by
  rw [← homflyNegAEquiv_trans_homflyNegZEquiv, AlgEquiv.trans_apply]

/-- `homflyNegAEquiv R` negates the universal unknot factor `ringHomflyUnknot R`. -/
@[simp, grind =] theorem homflyNegAEquiv_ringHomflyUnknot :
    homflyNegAEquiv R (ringHomflyUnknot R) = -ringHomflyUnknot R := by
  rw [ringHomflyUnknot_def, map_mul, map_sub, homflyNegAEquiv_T, homflyNegAEquiv_T,
    homflyNegAEquiv_C_T]; norm_num; ring

/-- `homflyNegZEquiv R` negates the universal unknot factor `ringHomflyUnknot R`. -/
@[simp, grind =] theorem homflyNegZEquiv_ringHomflyUnknot :
    homflyNegZEquiv R (ringHomflyUnknot R) = -ringHomflyUnknot R := by
  rw [ringHomflyUnknot_def, map_mul, map_sub, homflyNegZEquiv_T, homflyNegZEquiv_T,
    homflyNegZEquiv_C_T]; norm_num

end CommRing

/-- `homflyNegAEquiv ℤ` negates the integral unknot factor `intHomflyUnknot`. -/
@[simp] theorem homflyNegAEquiv_intHomflyUnknot :
    homflyNegAEquiv ℤ intHomflyUnknot = -intHomflyUnknot := by
  rw [intHomflyUnknot_def, homflyNegAEquiv_ringHomflyUnknot]

/-- `homflyNegZEquiv ℤ` negates the integral unknot factor `intHomflyUnknot`. -/
@[simp] theorem homflyNegZEquiv_intHomflyUnknot :
    homflyNegZEquiv ℤ intHomflyUnknot = -intHomflyUnknot := by
  rw [intHomflyUnknot_def, homflyNegZEquiv_ringHomflyUnknot]

/-- `homflyMapRingHom` commutes with the $a$-sign automorphism `homflyNegAEquiv`. -/
@[simp, grind =] theorem homflyMapRingHom_homflyNegAEquiv {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyMapRingHom f (homflyNegAEquiv R P) = homflyNegAEquiv S (homflyMapRingHom f P) := by
  ext j k; rw [coeff_homflyMapRingHom, coeff_homflyNegAEquiv, coeff_homflyNegAEquiv, map_mul,
    map_pow, map_neg, map_one, coeff_homflyMapRingHom]

/-- `homflyMapRingHom` commutes with the $z$-sign automorphism `homflyNegZEquiv`. -/
@[simp, grind =] theorem homflyMapRingHom_homflyNegZEquiv {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyMapRingHom f (homflyNegZEquiv R P) = homflyNegZEquiv S (homflyMapRingHom f P) := by
  ext j k; rw [coeff_homflyMapRingHom, coeff_homflyNegZEquiv, coeff_homflyNegZEquiv, map_mul,
    map_pow, map_neg, map_one, coeff_homflyMapRingHom]

/-- Whenever $(2 : R) \neq 0$, `homflyNegAEquiv R` is distinct from `AlgEquiv.refl`. -/
theorem homflyNegAEquiv_ne_refl {R : Type*} [CommRing R] (hchar : (2 : R) ≠ 0) :
    homflyNegAEquiv R ≠ AlgEquiv.refl := fun h ↦ by
  let f : R[T;T⁻¹][T;T⁻¹] := T 1
  have hT : ((homflyNegAEquiv R f).coeff 1).coeff 0 = (f.coeff 1).coeff 0 :=
    congrArg (fun φ : _ ≃ₐ[R] _ ↦ ((φ f).coeff 1).coeff 0) h
  have h1 : (f.coeff 1).coeff 0 = 1 := by
    change ((T 1 : R[T;T⁻¹][T;T⁻¹]).coeff 1).coeff 0 = 1
    rw [T_apply, ite_eq_left rfl, ← T_zero, T_apply, ite_eq_left rfl]
  rw [coeff_homflyNegAEquiv, h1] at hT; norm_num at hT; exact hchar (by linear_combination -hT)

/-- Whenever $(2 : R) \neq 0$, `homflyNegZEquiv R` is distinct from `AlgEquiv.refl`. -/
theorem homflyNegZEquiv_ne_refl {R : Type*} [CommRing R] (hchar : (2 : R) ≠ 0) :
    homflyNegZEquiv R ≠ AlgEquiv.refl := fun h ↦ by
  let f : R[T;T⁻¹][T;T⁻¹] := C (T 1)
  have hT : ((homflyNegZEquiv R f).coeff 0).coeff 1 = (f.coeff 0).coeff 1 :=
    congrArg (fun φ : _ ≃ₐ[R] _ ↦ ((φ f).coeff 0).coeff 1) h
  have h1 : (f.coeff 0).coeff 1 = 1 := by
    change ((C (T 1) : R[T;T⁻¹][T;T⁻¹]).coeff 0).coeff 1 = 1
    rw [← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, T_apply,
      ite_eq_left rfl]
  rw [coeff_homflyNegZEquiv, h1] at hT; norm_num at hT; exact hchar (by linear_combination -hT)

/-- Negative witness in characteristic $2$: over the nontrivial ring `ZMod 2`, `homflyNegAEquiv`
collapses to `AlgEquiv.refl`. -/
@[simp] theorem homflyNegAEquiv_zmod_two : homflyNegAEquiv (ZMod 2) = AlgEquiv.refl := by
  refine AlgEquiv.ext fun P ↦ ?_; ext j k
  rw [coeff_homflyNegAEquiv, show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul]; rfl

/-- Negative witness in characteristic $2$: over the nontrivial ring `ZMod 2`, `homflyNegZEquiv`
collapses to `AlgEquiv.refl`. -/
@[simp] theorem homflyNegZEquiv_zmod_two : homflyNegZEquiv (ZMod 2) = AlgEquiv.refl := by
  refine AlgEquiv.ext fun P ↦ ?_; ext j k
  rw [coeff_homflyNegZEquiv, show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul]; rfl

end SignAutomorphisms

section EvenZCompress

private theorem homflyZSlice_two_mul_eq_zero_of_not_mem {R : Type*} [CommSemiring R]
    (Q : R[T;T⁻¹][T;T⁻¹]) (m : ℕ)
    (hm : m ∉ (homflyZSupport Q).image fun k ↦ (k / 2).toNat) :
    homflyZSlice R (2 * (m : ℤ)) Q = 0 := by
  rw [Finset.mem_image] at hm; push Not at hm; by_contra hne
  exact hm (2 * (m : ℤ)) (mem_homflyZSupport_iff.mpr hne) (by omega)

private def homflyEvenZCompressFun (R : Type*) [CommSemiring R]
    (Q : R[T;T⁻¹][T;T⁻¹]) : Polynomial (R[T;T⁻¹]) :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset ((homflyZSupport Q).image fun k ↦ (k / 2).toNat)
      (fun m ↦ homflyZSlice R (2 * (m : ℤ)) Q) fun m hm ↦ by
        by_contra hnot; exact hm (homflyZSlice_two_mul_eq_zero_of_not_mem Q m hnot))

/-- The **even-$z$ polynomial compression map** $\mathcal{C}_{\mathrm{even}} :
(R[z, z^{-1}])[a, a^{-1}] \toₗ[R] (R[a, a^{-1}])[X]$, sending $Q$ to the polynomial whose
degree-$m$ coefficient is the $z^{2m}$-slice `homflyZSlice R (2 * m) Q`; it is
$R[a, a^{-1}]$-linear along `homflyIncludeA R` (`homflyEvenZCompress_homflyIncludeA_mul`). -/
def homflyEvenZCompress (R : Type*) [CommSemiring R] :
    R[T;T⁻¹][T;T⁻¹] →ₗ[R] Polynomial (R[T;T⁻¹]) where
  toFun := homflyEvenZCompressFun R
  map_add' P Q := by ext m j; simp [homflyEvenZCompressFun]
  map_smul' r Q := by ext m j; simp [homflyEvenZCompressFun]

/-- The $m$-th polynomial coefficient of `homflyEvenZCompress R Q` is the $z^{2m}$-slice
`homflyZSlice R (2 * m) Q`. -/
@[simp, grind =] theorem coeff_homflyEvenZCompress {R : Type*} [CommSemiring R]
    (Q : R[T;T⁻¹][T;T⁻¹]) (m : ℕ) :
    (homflyEvenZCompress R Q).coeff m = homflyZSlice R (2 * (m : ℤ)) Q := by
  change (homflyEvenZCompressFun R Q).coeff m = _
  simp [homflyEvenZCompressFun]

/-- Defining equation for `TauCeti.KnotTheory.homflyEvenZCompress`: its $m$-th polynomial
coefficient is `homflyZSlice R (2 * m) Q`. -/
theorem homflyEvenZCompress_def (R : Type*) [CommSemiring R] (Q : R[T;T⁻¹][T;T⁻¹]) :
    homflyEvenZCompress R Q =
      ∑ m ∈ (homflyZSupport Q).image (fun k ↦ (k / 2).toNat),
        Polynomial.monomial m (homflyZSlice R (2 * (m : ℤ)) Q) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
  have hsum :
      (∑ n ∈ (homflyZSupport Q).image (fun k ↦ (k / 2).toNat),
          Polynomial.monomial n (homflyZSlice R (2 * (n : ℤ)) Q)).coeff m =
        ∑ n ∈ (homflyZSupport Q).image (fun k ↦ (k / 2).toNat),
          (Polynomial.monomial n (homflyZSlice R (2 * (n : ℤ)) Q)).coeff m :=
    map_sum (Polynomial.lcoeff (R[T;T⁻¹]) m) _ _
  rw [coeff_homflyEvenZCompress, hsum]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · exact homflyZSlice_two_mul_eq_zero_of_not_mem Q m hm

section EvenZCompressLemmas

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
/-- $R[a, a^{-1}]$-linearity of `homflyEvenZCompress`: multiplying by `homflyIncludeA R p` scales
the compressed polynomial by `Polynomial.C p`. -/
@[simp, grind =] theorem homflyEvenZCompress_homflyIncludeA_mul (p : R[T;T⁻¹])
    (Q : R[T;T⁻¹][T;T⁻¹]) :
    homflyEvenZCompress R (homflyIncludeA R p * Q) = Polynomial.C p * homflyEvenZCompress R Q := by
  ext m j
  rw [coeff_homflyEvenZCompress, homflyZSlice_homflyIncludeA_mul, Polynomial.coeff_C_mul,
    coeff_homflyEvenZCompress]

/-- Scalar functoriality of `homflyEvenZCompress` along `f : R →+* S`. -/
@[simp, grind =] theorem map_homflyEvenZCompress (f : R →+* S) (Q : R[T;T⁻¹][T;T⁻¹]) :
    Polynomial.map (AddMonoidAlgebra.mapRingHom ℤ f) (homflyEvenZCompress R Q) =
      homflyEvenZCompress S (homflyMapRingHom f Q) := by ext m j; simp [Polynomial.coeff_map]

/-- **Even-$z$ polynomial reconstruction**: if all negative $z$-slices and all odd $z$-slices of
$Q \in (R[z, z^{-1}])[a, a^{-1}]$ vanish, then evaluating `homflyEvenZCompress R Q` at $X = z^2 =
C(T(2))$ along `homflyIncludeA R` recovers $Q$ identically. -/
theorem eval₂_homflyIncludeA_C_T_two_homflyEvenZCompress {Q : R[T;T⁻¹][T;T⁻¹]}
    (hneg : ∀ k : ℤ, k < 0 → homflyZSlice R k Q = 0)
    (hodd : ∀ k : ℤ, Odd k → homflyZSlice R k Q = 0) :
    Polynomial.eval₂ (homflyIncludeA R) (C (T 2)) (homflyEvenZCompress R Q) = Q := by
  ext j k; rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  let g : ℕ → R[T;T⁻¹][T;T⁻¹] :=
    fun m ↦ homflyIncludeA R ((homflyEvenZCompress R Q).coeff m) * C (T 2) ^ m
  have hsum1 : (∑ m ∈ (homflyEvenZCompress R Q).support, g m).coeff j =
      ∑ m ∈ (homflyEvenZCompress R Q).support, (g m).coeff j := by simp [AddMonoidAlgebra.coeff_sum]
  have hsum2 : (∑ m ∈ (homflyEvenZCompress R Q).support, (g m).coeff j).coeff k =
      ∑ m ∈ (homflyEvenZCompress R Q).support, ((g m).coeff j).coeff k := by
    simp [AddMonoidAlgebra.coeff_sum]
  change ((∑ m ∈ (homflyEvenZCompress R Q).support, g m).coeff j).coeff k = _
  rw [hsum1, hsum2]
  have hpow : ∀ m : ℕ, (C (T 2) : R[T;T⁻¹][T;T⁻¹]) ^ m = C (T (2 * (m : ℤ))) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, ← map_mul, ← T_add]; push_cast; ring_nf
  have hterm : ∀ m : ℕ, ((g m).coeff j).coeff k =
      if 2 * (m : ℤ) = k then (Q.coeff j).coeff k else 0 := fun m ↦ by
    dsimp [g]; rw [hpow m, mul_comm, coeff_C_mul, coeff_homflyIncludeA, coeff_homflyEvenZCompress,
      mul_comm, coeff_C_mul, coeff_homflyZSlice, T_apply, mul_ite, mul_one, mul_zero]
    split_ifs with hmk <;> [subst hmk; skip] <;> rfl
  simp only [hterm]
  rcases lt_or_ge k 0 with hkneg | hk0
  · rw [Finset.sum_eq_zero fun m _ ↦ ite_eq_right (by omega)]
    simpa using (congrArg (fun p : R[T;T⁻¹] ↦ p.coeff j) (hneg k hkneg)).symm
  · obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · lift m to ℕ using (by omega : 0 ≤ m)
      have hite : ∀ n : ℕ,
          (if 2 * (n : ℤ) = 2 * (m : ℤ) then (Q.coeff j).coeff (2 * (m : ℤ)) else 0) =
            if n = m then (Q.coeff j).coeff (2 * (m : ℤ)) else 0 := fun n ↦ by
        split_ifs <;> [rfl; omega; omega; rfl]
      simp only [hite, Finset.sum_ite_eq']
      split_ifs with hm_mem
      · rfl
      · symm; rw [Polynomial.mem_support_iff, coeff_homflyEvenZCompress, not_not] at hm_mem
        simpa using congrArg (fun p : R[T;T⁻¹] ↦ p.coeff j) hm_mem
    · rw [Finset.sum_eq_zero fun n _ ↦ ite_eq_right (by omega)]
      simpa using (congrArg (fun p : R[T;T⁻¹] ↦ p.coeff j) (hodd (2 * m + 1) ⟨m, rfl⟩)).symm

end EvenZCompressLemmas

end EvenZCompress

end KnotTheory

/-! ### 3. Component-count sign symmetries, characteristic-free parity, and even $a$-spread -/

namespace MarkovBraid

open BraidGroup KnotTheory LaurentPolynomial PaperLib.KnotTheory PaperLib.MarkovBraid

/-- **Integral $z$-sign symmetry of `intReducedHomfly`**: negating $z$ multiplies
`β.intReducedHomfly` by $(-1)^{c(\beta) - 1}$. -/
@[simp, grind =] theorem homflyNegZEquiv_intReducedHomfly (β : MarkovBraid) :
    homflyNegZEquiv ℤ β.intReducedHomfly = (-1) ^ (β.componentCount - 1) * β.intReducedHomfly := by
  have h := eq_intReducedHomfly_of_skein
    (F := fun γ ↦ (-1) ^ (γ.componentCount - 1) * homflyNegZEquiv ℤ γ.intReducedHomfly)
    (fun _ _ hmeq ↦ by rw [hmeq.componentCount_eq, hmeq.intReducedHomfly_eq])
    (fun n c i ↦ ?_) (fun n b ↦ ?_) (by simp)
  · have hβ : (-1) ^ (β.componentCount - 1) * homflyNegZEquiv ℤ β.intReducedHomfly =
        β.intReducedHomfly := congrFun h β
    calc
      homflyNegZEquiv ℤ β.intReducedHomfly
        = (-1) ^ (β.componentCount - 1) *
            ((-1) ^ (β.componentCount - 1) * homflyNegZEquiv ℤ β.intReducedHomfly) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ = (-1) ^ (β.componentCount - 1) * β.intReducedHomfly := by rw [hβ]
  · have hsk := congrArg (homflyNegZEquiv ℤ) (intReducedHomfly_skein 1 c i)
    rw [one_mul, one_mul, one_mul, map_sub, map_mul, map_mul, map_mul, homflyNegZEquiv_T,
      homflyNegZEquiv_T, homflyNegZEquiv_C_T] at hsk
    norm_num at hsk; rw [← componentCount_sigma_mul_eq_sigma_inv_mul c i]
    have hflip :
        (-1 : ℤ[T;T⁻¹][T;T⁻¹]) ^ (componentCount ⟨n, sigma (n := n + 1) i * c⟩ - 1) =
          -((-1 : ℤ[T;T⁻¹][T;T⁻¹]) ^ (componentCount ⟨n, c⟩ - 1)) :=
      neg_one_pow_componentCount_sigma_mul_sub_one c i
    rw [hflip]; linear_combination -((-1 : ℤ[T;T⁻¹][T;T⁻¹]) ^ (componentCount ⟨n, c⟩ - 1)) * hsk
  · rw [intReducedHomfly_strandIncl, map_mul, homflyNegZEquiv_intHomflyUnknot,
      neg_one_pow_componentCount_strandIncl_sub_one]; ring

/-- **Integral $a$-sign symmetry of `intReducedHomfly`**: negating $a$ multiplies
`β.intReducedHomfly` by $(-1)^{c(\beta) - 1}$. -/
@[simp, grind =] theorem homflyNegAEquiv_intReducedHomfly (β : MarkovBraid) :
    homflyNegAEquiv ℤ β.intReducedHomfly = (-1) ^ (β.componentCount - 1) * β.intReducedHomfly := by
  calc
    homflyNegAEquiv ℤ β.intReducedHomfly
      = homflyNegAEquiv ℤ (homflyParityEquiv ℤ β.intReducedHomfly) := by
        rw [homflyParityEquiv_intReducedHomfly]
    _ = homflyNegZEquiv ℤ β.intReducedHomfly := by
        rw [← homflyNegAEquiv_homflyNegZEquiv, homflyNegAEquiv_apply_apply]
    _ = (-1) ^ (β.componentCount - 1) * β.intReducedHomfly := homflyNegZEquiv_intReducedHomfly β

/-- **Integral $z$-sign symmetry of `intHomfly`**: negating $z$ multiplies `β.intHomfly` by
$(-1)^{c(\beta)}$. -/
@[simp, grind =] theorem homflyNegZEquiv_intHomfly (β : MarkovBraid) :
    homflyNegZEquiv ℤ β.intHomfly = (-1) ^ β.componentCount * β.intHomfly := by
  have hc : β.componentCount = (β.componentCount - 1) + 1 :=
    (Nat.sub_add_cancel (componentCount_pos β)).symm
  rw [intHomfly_def, map_mul, homflyNegZEquiv_intHomflyUnknot, homflyNegZEquiv_intReducedHomfly]
  conv_rhs => rw [hc, pow_succ]
  ring

/-- **Integral $a$-sign symmetry of `intHomfly`**: negating $a$ multiplies `β.intHomfly` by
$(-1)^{c(\beta)}$. -/
@[simp, grind =] theorem homflyNegAEquiv_intHomfly (β : MarkovBraid) :
    homflyNegAEquiv ℤ β.intHomfly = (-1) ^ β.componentCount * β.intHomfly := by
  have hc : β.componentCount = (β.componentCount - 1) + 1 :=
    (Nat.sub_add_cancel (componentCount_pos β)).symm
  rw [intHomfly_def, map_mul, homflyNegAEquiv_intHomflyUnknot, homflyNegAEquiv_intReducedHomfly]
  conv_rhs => rw [hc, pow_succ]
  ring

/-- **Universal $z$-sign symmetry of `ringReducedHomfly`** over any commutative ring `R`. -/
@[simp, grind =] theorem homflyNegZEquiv_ringReducedHomfly (R : Type*) [CommRing R]
    (β : MarkovBraid) :
    homflyNegZEquiv R (β.ringReducedHomfly R) =
      (-1) ^ (β.componentCount - 1) * β.ringReducedHomfly R := by
  rw [ringReducedHomfly_def, ← homflyMapRingHom_homflyNegZEquiv,
    homflyNegZEquiv_intReducedHomfly, map_mul, map_pow, map_neg, map_one]

/-- **Universal $a$-sign symmetry of `ringReducedHomfly`** over any commutative ring `R`. -/
@[simp, grind =] theorem homflyNegAEquiv_ringReducedHomfly (R : Type*) [CommRing R]
    (β : MarkovBraid) :
    homflyNegAEquiv R (β.ringReducedHomfly R) =
      (-1) ^ (β.componentCount - 1) * β.ringReducedHomfly R := by
  rw [ringReducedHomfly_def, ← homflyMapRingHom_homflyNegAEquiv,
    homflyNegAEquiv_intReducedHomfly, map_mul, map_pow, map_neg, map_one]

/-- **Universal $z$-sign symmetry of `ringHomfly`** over any commutative ring `R`. -/
@[simp, grind =] theorem homflyNegZEquiv_ringHomfly (R : Type*) [CommRing R] (β : MarkovBraid) :
    homflyNegZEquiv R (β.ringHomfly R) = (-1) ^ β.componentCount * β.ringHomfly R := by
  rw [ringHomfly_def, ← homflyMapRingHom_homflyNegZEquiv, homflyNegZEquiv_intHomfly, map_mul,
    map_pow, map_neg, map_one]

/-- **Universal $a$-sign symmetry of `ringHomfly`** over any commutative ring `R`. -/
@[simp, grind =] theorem homflyNegAEquiv_ringHomfly (R : Type*) [CommRing R] (β : MarkovBraid) :
    homflyNegAEquiv R (β.ringHomfly R) = (-1) ^ β.componentCount * β.ringHomfly R := by
  rw [ringHomfly_def, ← homflyMapRingHom_homflyNegAEquiv, homflyNegAEquiv_intHomfly, map_mul,
    map_pow, map_neg, map_one]

/-- **Field-level $z$-sign symmetry of `reducedHomfly`** over any field `K`. -/
@[simp, grind =] theorem homflyNegZEquiv_reducedHomfly (K : Type*) [Field K] (β : MarkovBraid) :
    homflyNegZEquiv K (β.reducedHomfly K) = (-1) ^ (β.componentCount - 1) * β.reducedHomfly K := by
  rw [← ringReducedHomfly_eq_reducedHomfly, homflyNegZEquiv_ringReducedHomfly]

/-- **Field-level $a$-sign symmetry of `reducedHomfly`** over any field `K`. -/
@[simp, grind =] theorem homflyNegAEquiv_reducedHomfly (K : Type*) [Field K] (β : MarkovBraid) :
    homflyNegAEquiv K (β.reducedHomfly K) = (-1) ^ (β.componentCount - 1) * β.reducedHomfly K := by
  rw [← ringReducedHomfly_eq_reducedHomfly, homflyNegAEquiv_ringReducedHomfly]

/-- **Field-level $z$-sign symmetry of `homfly`** over any field `K`. -/
@[simp, grind =] theorem homflyNegZEquiv_homfly (K : Type*) [Field K] (β : MarkovBraid) :
    homflyNegZEquiv K (β.homfly K) = (-1) ^ β.componentCount * β.homfly K := by
  rw [← ringHomfly_eq_homfly, homflyNegZEquiv_ringHomfly]

/-- **Field-level $a$-sign symmetry of `homfly`** over any field `K`. -/
@[simp, grind =] theorem homflyNegAEquiv_homfly (K : Type*) [Field K] (β : MarkovBraid) :
    homflyNegAEquiv K (β.homfly K) = (-1) ^ β.componentCount * β.homfly K := by
  rw [← ringHomfly_eq_homfly, homflyNegAEquiv_ringHomfly]

private theorem coeff_neg_one_pow_mul {A : Type*} [CommRing A] (m : ℕ)
    (P : A[T;T⁻¹][T;T⁻¹]) (j k : ℤ) :
    (((-1 : A[T;T⁻¹][T;T⁻¹]) ^ m * P).coeff j).coeff k = (-1 : A) ^ m * (P.coeff j).coeff k := by
  have hc : (-1 : A[T;T⁻¹][T;T⁻¹]) ^ m = C (C ((-1 : A) ^ m)) := by
    simp only [map_pow, map_neg, map_one]
  rw [hc, coeff_C_mul, coeff_C_mul]

private theorem neg_one_pow_natAbs_eq_neg_of_not_even_sub {d : ℤ} {m : ℕ}
    (hd : ¬ Even (d - (m : ℤ))) : (-1 : ℤ) ^ d.natAbs = -((-1 : ℤ) ^ m) := by
  by_cases hm : Even m
  · obtain ⟨r, hr⟩ := hm
    have hd_not : ¬ Even d := fun ⟨s, hs⟩ ↦ hd ⟨s - r, by omega⟩
    have hd_odd : Odd d.natAbs := Nat.not_even_iff_odd.mp fun ⟨s, hs⟩ ↦ by
      rcases Int.natAbs_eq d with hd' | hd' <;> [exact hd_not ⟨s, by omega⟩;
        exact hd_not ⟨-s, by omega⟩]
    rw [Odd.neg_one_pow hd_odd, Even.neg_one_pow ⟨r, hr⟩]
  · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hm
    have hd_even : Even d := by
      by_contra hd_not; obtain ⟨s, hs⟩ := Int.not_even_iff_odd.mp hd_not; exact hd ⟨s - r, by omega⟩
    have hd_abs : Even d.natAbs := by
      obtain ⟨s, hs⟩ := hd_even
      rcases Int.natAbs_eq d with hd' | hd' <;> exact ⟨s.natAbs, by omega⟩
    rw [Even.neg_one_pow hd_abs, Odd.neg_one_pow ⟨r, hr⟩, neg_neg]

private theorem eq_zero_of_sign_flip {c : ℤ} {d : ℤ} {m : ℕ} (hd : ¬ Even (d - (m : ℤ)))
    (hs : (-1 : ℤ) ^ d.natAbs * c = (-1 : ℤ) ^ m * c) : c = 0 := by
  rw [neg_one_pow_natAbs_eq_neg_of_not_even_sub hd] at hs
  have h2 : (2 : ℤ) * ((-1 : ℤ) ^ m * c) = 0 := by linear_combination -hs
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by decide)) with hpow | hc
  · exact absurd hpow (pow_ne_zero _ (by decide))
  · exact hc

/-- **Integral $a$-exponent parity for `intReducedHomfly`**: if $j \not\equiv c(\beta) - 1 \pmod 2$,
then $[a^j z^k] P_{\mathbb{Z}}(\beta) = 0$ for every $k \in \mathbb{Z}$. -/
theorem coeff_intReducedHomfly_eq_zero_of_not_even_a (β : MarkovBraid) {j : ℤ}
    (hj : ¬ Even (j - ((β.componentCount : ℤ) - 1))) (k : ℤ) :
    (β.intReducedHomfly.coeff j).coeff k = 0 := by
  have hj' : ¬ Even (j - ((β.componentCount - 1 : ℕ) : ℤ)) := by
    rwa [Nat.cast_sub (componentCount_pos β), Nat.cast_one]
  have hs := congrArg (fun P : ℤ[T;T⁻¹][T;T⁻¹] ↦ (P.coeff j).coeff k)
    (homflyNegAEquiv_intReducedHomfly β)
  rw [coeff_homflyNegAEquiv, coeff_neg_one_pow_mul] at hs
  exact eq_zero_of_sign_flip hj' hs

/-- If $j \not\equiv c(\beta) - 1 \pmod 2$, the entire $a^j$-coefficient of `β.intReducedHomfly`
vanishes in $\mathbb{Z}[z, z^{-1}]$. -/
theorem coeff_intReducedHomfly_a_eq_zero_of_not_even (β : MarkovBraid) {j : ℤ}
    (hj : ¬ Even (j - ((β.componentCount : ℤ) - 1))) : β.intReducedHomfly.coeff j = 0 := by
  ext k; simpa using coeff_intReducedHomfly_eq_zero_of_not_even_a β hj k

/-- **Integral $z$-exponent parity for `intReducedHomfly`**: if $k \not\equiv c(\beta) - 1 \pmod 2$,
then $[a^j z^k] P_{\mathbb{Z}}(\beta) = 0$ for every $j \in \mathbb{Z}$. -/
theorem coeff_intReducedHomfly_eq_zero_of_not_even_z (β : MarkovBraid) (j : ℤ) {k : ℤ}
    (hk : ¬ Even (k - ((β.componentCount : ℤ) - 1))) :
    (β.intReducedHomfly.coeff j).coeff k = 0 := by
  have hk' : ¬ Even (k - ((β.componentCount - 1 : ℕ) : ℤ)) := by
    rwa [Nat.cast_sub (componentCount_pos β), Nat.cast_one]
  have hs := congrArg (fun P : ℤ[T;T⁻¹][T;T⁻¹] ↦ (P.coeff j).coeff k)
    (homflyNegZEquiv_intReducedHomfly β)
  rw [coeff_homflyNegZEquiv, coeff_neg_one_pow_mul] at hs
  exact eq_zero_of_sign_flip hk' hs

/-- If $k \not\equiv c(\beta) - 1 \pmod 2$, the $z^k$-slice of `β.intReducedHomfly` vanishes. -/
theorem homflyZSlice_intReducedHomfly_eq_zero_of_not_even (β : MarkovBraid) {k : ℤ}
    (hk : ¬ Even (k - ((β.componentCount : ℤ) - 1))) :
    homflyZSlice ℤ k β.intReducedHomfly = 0 := by
  ext j; simpa using coeff_intReducedHomfly_eq_zero_of_not_even_z β j hk

/-- **Characteristic-free $a$-exponent parity for `ringReducedHomfly`**: over **every** commutative
ring `R` (including rings where `2 = 0`), if $j \not\equiv c(\beta) - 1 \pmod 2$, then the
$a^j$-coefficient of `β.ringReducedHomfly R` vanishes. -/
theorem coeff_ringReducedHomfly_eq_zero_of_not_even_a (R : Type*) [CommRing R] (β : MarkovBraid)
    {j : ℤ} (hj : ¬ Even (j - ((β.componentCount : ℤ) - 1))) :
    (β.ringReducedHomfly R).coeff j = 0 := by
  ext k; rw [ringReducedHomfly_def, coeff_homflyMapRingHom,
    coeff_intReducedHomfly_eq_zero_of_not_even_a β hj k, map_zero, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]

/-- Scalar form of characteristic-free $a$-exponent parity for `ringReducedHomfly R`. -/
theorem coeff_coeff_ringReducedHomfly_eq_zero_of_not_even_a (R : Type*) [CommRing R]
    (β : MarkovBraid) {j : ℤ} (hj : ¬ Even (j - ((β.componentCount : ℤ) - 1))) (k : ℤ) :
    ((β.ringReducedHomfly R).coeff j).coeff k = 0 := by
  rw [coeff_ringReducedHomfly_eq_zero_of_not_even_a R β hj, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]

/-- **Characteristic-free $z$-exponent parity for `ringReducedHomfly`**: over **every** commutative
ring `R` (including rings where `2 = 0`), if $k \not\equiv c(\beta) - 1 \pmod 2$, then the
$z^k$-slice of `β.ringReducedHomfly R` vanishes. -/
theorem coeff_ringReducedHomfly_eq_zero_of_not_even_z (R : Type*) [CommRing R] (β : MarkovBraid)
    {k : ℤ} (hk : ¬ Even (k - ((β.componentCount : ℤ) - 1))) :
    homflyZSlice R k (β.ringReducedHomfly R) = 0 := by
  ext j; rw [coeff_homflyZSlice, ringReducedHomfly_def, coeff_homflyMapRingHom,
    coeff_intReducedHomfly_eq_zero_of_not_even_z β j hk, map_zero, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]

/-- Scalar form of characteristic-free $z$-exponent parity for `ringReducedHomfly R`. -/
theorem coeff_coeff_ringReducedHomfly_eq_zero_of_not_even_z (R : Type*) [CommRing R]
    (β : MarkovBraid) (j : ℤ) {k : ℤ} (hk : ¬ Even (k - ((β.componentCount : ℤ) - 1))) :
    ((β.ringReducedHomfly R).coeff j).coeff k = 0 := by
  simpa only [coeff_homflyZSlice, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
    congrArg (fun p : R[T;T⁻¹] ↦ p.coeff j) (coeff_ringReducedHomfly_eq_zero_of_not_even_z R β hk)

/-- **Characteristic-free $a$-exponent parity for `reducedHomfly`** over every field `K`. -/
theorem coeff_reducedHomfly_eq_zero_of_not_even_a (K : Type*) [Field K] (β : MarkovBraid) {j : ℤ}
    (hj : ¬ Even (j - ((β.componentCount : ℤ) - 1))) : (β.reducedHomfly K).coeff j = 0 := by
  rw [← ringReducedHomfly_eq_reducedHomfly]
  exact coeff_ringReducedHomfly_eq_zero_of_not_even_a K β hj

/-- **Characteristic-free $z$-exponent parity for `reducedHomfly`** over every field `K`. -/
theorem coeff_reducedHomfly_eq_zero_of_not_even_z (K : Type*) [Field K] (β : MarkovBraid) {k : ℤ}
    (hk : ¬ Even (k - ((β.componentCount : ℤ) - 1))) :
    homflyZSlice K k (β.reducedHomfly K) = 0 := by
  rw [← ringReducedHomfly_eq_reducedHomfly]
  exact coeff_ringReducedHomfly_eq_zero_of_not_even_z K β hk

private theorem coeff_intHomfly_eq_zero_of_not_even_a (β : MarkovBraid) {j : ℤ}
    (hj : ¬ Even (j - (β.componentCount : ℤ))) (k : ℤ) : (β.intHomfly.coeff j).coeff k = 0 := by
  have hs := congrArg (fun P : ℤ[T;T⁻¹][T;T⁻¹] ↦ (P.coeff j).coeff k) (homflyNegAEquiv_intHomfly β)
  rw [coeff_homflyNegAEquiv, coeff_neg_one_pow_mul] at hs; exact eq_zero_of_sign_flip hj hs

private theorem coeff_intHomfly_eq_zero_of_not_even_z (β : MarkovBraid) (j : ℤ) {k : ℤ}
    (hk : ¬ Even (k - (β.componentCount : ℤ))) : (β.intHomfly.coeff j).coeff k = 0 := by
  have hs := congrArg (fun P : ℤ[T;T⁻¹][T;T⁻¹] ↦ (P.coeff j).coeff k) (homflyNegZEquiv_intHomfly β)
  rw [coeff_homflyNegZEquiv, coeff_neg_one_pow_mul] at hs; exact eq_zero_of_sign_flip hk hs

/-- **Characteristic-free $a$-exponent parity for unreduced `ringHomfly`**: over every commutative
ring `R`, if $j \not\equiv c(\beta) \pmod 2$, then the $a^j$-coefficient of `β.ringHomfly R`
vanishes. -/
theorem coeff_ringHomfly_eq_zero_of_not_even_a (R : Type*) [CommRing R] (β : MarkovBraid) {j : ℤ}
    (hj : ¬ Even (j - (β.componentCount : ℤ))) : (β.ringHomfly R).coeff j = 0 := by
  ext k; rw [ringHomfly_def, coeff_homflyMapRingHom,
    coeff_intHomfly_eq_zero_of_not_even_a β hj k, map_zero, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]

/-- **Characteristic-free $z$-exponent parity for unreduced `ringHomfly`**: over every commutative
ring `R`, if $k \not\equiv c(\beta) \pmod 2$, then the $z^k$-slice of `β.ringHomfly R` vanishes. -/
theorem coeff_ringHomfly_eq_zero_of_not_even_z (R : Type*) [CommRing R] (β : MarkovBraid) {k : ℤ}
    (hk : ¬ Even (k - (β.componentCount : ℤ))) : homflyZSlice R k (β.ringHomfly R) = 0 := by
  ext j; rw [coeff_homflyZSlice, ringHomfly_def, coeff_homflyMapRingHom,
    coeff_intHomfly_eq_zero_of_not_even_z β j hk, map_zero, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]

/-- For a knot presentation (`β.IsKnot`), every odd $a$-power coefficient of
`β.ringReducedHomfly R` vanishes over any commutative ring `R`. -/
theorem IsKnot.coeff_ringReducedHomfly_odd_a {β : MarkovBraid} (hβ : β.IsKnot) (R : Type*)
    [CommRing R] {j : ℤ} (hj : Odd j) : (β.ringReducedHomfly R).coeff j = 0 := by
  refine coeff_ringReducedHomfly_eq_zero_of_not_even_a R β ?_
  rw [(isKnot_iff β).mp hβ, Nat.cast_one, sub_self, sub_zero]; exact Int.not_even_iff_odd.mpr hj

/-- For a knot presentation (`β.IsKnot`), every odd $z$-slice of `β.ringReducedHomfly R` vanishes
over any commutative ring `R`. -/
theorem IsKnot.homflyZSlice_ringReducedHomfly_odd {β : MarkovBraid} (hβ : β.IsKnot) (R : Type*)
    [CommRing R] {k : ℤ} (hk : Odd k) : homflyZSlice R k (β.ringReducedHomfly R) = 0 := by
  refine coeff_ringReducedHomfly_eq_zero_of_not_even_z R β ?_
  rw [(isKnot_iff β).mp hβ, Nat.cast_one, sub_self, sub_zero]; exact Int.not_even_iff_odd.mpr hk

/-- **Unconditional parity of `homflyMinExp`**: over **every** field `K` (of arbitrary
characteristic), $E_{\min}^K(\beta) \equiv c(\beta) - 1 \pmod 2$. -/
theorem even_homflyMinExp_sub_componentCount_sub_one (K : Type*) [Field K] (β : MarkovBraid) :
    Even (homflyMinExp K β - ((β.componentCount : ℤ) - 1)) := by
  by_contra hnot
  exact coeff_reducedHomfly_homflyMinExp_ne_zero K β
    (coeff_reducedHomfly_eq_zero_of_not_even_a K β hnot)

/-- **Unconditional parity of `homflyMaxExp`**: over **every** field `K` (of arbitrary
characteristic), $E_{\max}^K(\beta) \equiv c(\beta) - 1 \pmod 2$. -/
theorem even_homflyMaxExp_sub_componentCount_sub_one (K : Type*) [Field K] (β : MarkovBraid) :
    Even (homflyMaxExp K β - ((β.componentCount : ℤ) - 1)) := by
  by_contra hnot
  exact coeff_reducedHomfly_homflyMaxExp_ne_zero K β
    (coeff_reducedHomfly_eq_zero_of_not_even_a K β hnot)

/-- **Unconditional evenness of `homflySpread`**: over **every** field `K` (including fields of
characteristic $2$) and every Markov braid `β`, `homflySpread K β` is an even natural number. -/
theorem even_homflySpread (K : Type*) [Field K] (β : MarkovBraid) :
    Even (homflySpread K β) := by
  obtain ⟨r, hr⟩ := β.even_homflyMaxExp_sub_componentCount_sub_one K
  obtain ⟨s, hs⟩ := β.even_homflyMinExp_sub_componentCount_sub_one K
  have hnonneg : 0 ≤ r - s := by have := homflyMinExp_le_homflyMaxExp K β; omega
  refine ⟨(r - s).toNat, ?_⟩; apply Int.natCast_inj.mp
  rw [natCast_homflySpread, Nat.cast_add, Int.toNat_of_nonneg hnonneg]; omega

/-- For any knot presentation (`β.IsKnot`) and any field `K`, `homflyMinExp K β` is even. -/
theorem IsKnot.even_homflyMinExp {β : MarkovBraid} (hβ : β.IsKnot) (K : Type*) [Field K] :
    Even (homflyMinExp K β) := by
  simpa [(isKnot_iff β).mp hβ] using β.even_homflyMinExp_sub_componentCount_sub_one K

/-- For any knot presentation (`β.IsKnot`) and any field `K`, `homflyMaxExp K β` is even. -/
theorem IsKnot.even_homflyMaxExp {β : MarkovBraid} (hβ : β.IsKnot) (K : Type*) [Field K] :
    Even (homflyMaxExp K β) := by
  simpa [(isKnot_iff β).mp hβ] using β.even_homflyMaxExp_sub_componentCount_sub_one K

end MarkovBraid

end TauCeti
