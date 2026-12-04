module

public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.PolynomialDetLaw
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Kernel Ideals and Cayley–Hamilton Quotients for Determinant Laws

Characteristic-free theory of kernel ideals `ker(D)` and Cayley–Hamilton quotients `R ⧸ CH(D)`
for degree-`d` multiplicative polynomial determinant laws `D : R →ₚₗ[A] A`, following Chenevier
(2014) and Bellaïche–Chenevier (2009).

## Main Definitions and Results

* `PolynomialLaw.DeterminantLaw.quotientMkₐ`, `quotientMkₐ_eq_zero_iff`, `quotientLiftₐ`,
  `quotient_algHom_ext`: canonical two-sided quotient algebra map, kernel characterization, and
  extensionality for algebra homomorphisms out of `R ⧸ I`.
* `PolynomialLaw.DeterminantLaw.kerIdeal`, `mem_kerIdeal_iff`, `mem_kerIdeal_iff_charpolyRev_mul`:
  two-sided kernel ideal `ker(D)` and its reverse-characteristic-polynomial characterization.
* `PolynomialLaw.DeterminantLaw.descendQuotient`, `kerIdeal_descendQuotient_kerIdeal`: descent
  of `D` to `R ⧸ I` for `I ≤ D.kerIdeal`, with trivial kernel on `R ⧸ D.kerIdeal`.
* `PolynomialLaw.DeterminantLaw.charpolyEval`, `IsCayleyHamilton`, `chIdeal`,
  `chIdeal_le_kerIdeal`, `chQuotientDetLaw`, `isCayleyHamilton_chQuotientDetLaw`: the
  Cayley–Hamilton ideal `CH(D) ≤ ker(D)` and universal Cayley–Hamilton quotient determinant law.
* `PolynomialLaw.DeterminantLaw.chQuotientLift`, `chQuotientBaseChangeEquiv`,
  `compAlgHom_chQuotientBaseChangeEquiv`: universal property and base-change invariance.
* `PolynomialLaw.DeterminantLaw.isCayleyHamilton_ofAlgHom_id`, `exists_nontrivial_chIdeal_witness`:
  concrete witnesses for trivial and proper nontrivial Cayley–Hamilton ideals.
-/

open scoped TensorProduct Polynomial
open Polynomial TensorProduct TensorProduct.AlgebraTensorModule

namespace PolynomialLaw.DeterminantLaw

public noncomputable section

universe u v w

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {d : ℕ}

/-! ### Helper Utilities for Tensors and Quotient Algebra Maps -/

section
variable (A)

/-- Canonical `A`-algebra quotient map `R →ₐ[A] R ⧸ I` for a two-sided ideal `I`. -/
def quotientMkₐ (I : TwoSidedIdeal R) : R →ₐ[A] R ⧸ I := { TwoSidedIdeal.Quotient.mkRingHom I with
    commutes' := fun a ↦ by
      change TwoSidedIdeal.Quotient.mkRingHom I (algebraMap A R a) =
        Ideal.Quotient.mk I.asIdeal (algebraMap A R a)
      rw [TwoSidedIdeal.Quotient.coe_mkRingHom,
        TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk] }

end

theorem quotientMkₐ_apply (I : TwoSidedIdeal R) (r : R) :
    quotientMkₐ A I r = TwoSidedIdeal.Quotient.mk I r := by
  change TwoSidedIdeal.Quotient.mkRingHom I r = TwoSidedIdeal.Quotient.mk I r
  rw [TwoSidedIdeal.Quotient.coe_mkRingHom]

theorem quotientMkₐ_surjective (I : TwoSidedIdeal R) :
    Function.Surjective (quotientMkₐ A I) := fun y ↦ by
  rcases TwoSidedIdeal.Quotient.mk_surjective I y with ⟨r, rfl⟩
  exact ⟨r, quotientMkₐ_apply I r⟩

theorem quotientMkₐ_eq_zero_iff (I : TwoSidedIdeal R) {r : R} : quotientMkₐ A I r = 0 ↔ r ∈ I := by
  rw [quotientMkₐ_apply]; exact TwoSidedIdeal.Quotient.eq_zero_iff_mem

/-- Lift an `A`-algebra homomorphism `f : R →ₐ[A] R'` vanishing on `I` to `R ⧸ I →ₐ[A] R'`. -/
def quotientLiftₐ {R' : Type*} [Ring R'] [Algebra A R'] (I : TwoSidedIdeal R)
    (f : R →ₐ[A] R') (hf : ∀ r ∈ I, f r = 0) : R ⧸ I →ₐ[A] R' :=
  { TwoSidedIdeal.Quotient.lift I f.toRingHom.toNonUnitalRingHom hf with
    map_one' := by
      change TwoSidedIdeal.Quotient.lift I f.toRingHom.toNonUnitalRingHom hf 1 = 1
      rw [← TwoSidedIdeal.Quotient.mk_one I, TwoSidedIdeal.Quotient.lift_mk]; exact map_one f
    commutes' := fun a ↦ by
      change TwoSidedIdeal.Quotient.lift I f.toRingHom.toNonUnitalRingHom hf
        (Ideal.Quotient.mk I.asIdeal (algebraMap A R a)) = algebraMap A R' a
      rw [TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk, TwoSidedIdeal.Quotient.lift_mk]
      exact f.commutes a }

@[simp]
theorem quotientLiftₐ_mk {R' : Type*} [Ring R'] [Algebra A R'] (I : TwoSidedIdeal R)
    (f : R →ₐ[A] R') (hf : ∀ r ∈ I, f r = 0) (r : R) :
    quotientLiftₐ I f hf (quotientMkₐ A I r) = f r := by
  rw [quotientMkₐ_apply]
  change TwoSidedIdeal.Quotient.lift I f.toRingHom.toNonUnitalRingHom hf
    (TwoSidedIdeal.Quotient.mk I r) = f r
  rw [TwoSidedIdeal.Quotient.lift_mk]; rfl

private lemma quotientLiftₐ_comp_quotientMkₐ {R' : Type*} [Ring R'] [Algebra A R']
    (I : TwoSidedIdeal R) (f : R →ₐ[A] R') (hf : ∀ r ∈ I, f r = 0) :
    (quotientLiftₐ I f hf).comp (quotientMkₐ A I) = f :=
      AlgHom.ext fun r ↦ quotientLiftₐ_mk I f hf r

theorem quotient_algHom_ext {R' : Type*} [Ring R'] [Algebra A R'] {I : TwoSidedIdeal R}
    ⦃f g : R ⧸ I →ₐ[A] R'⦄ (h : f.comp (quotientMkₐ A I) = g.comp (quotientMkₐ A I)) : f = g :=
  AlgHom.ext fun x ↦ by
    rcases quotientMkₐ_surjective (A := A) I x with ⟨r, rfl⟩; exact AlgHom.congr_fun h r

private lemma exists_mvPoly_lift {S : Type*} [CommRing S] [Algebra A S] (x : S ⊗[A] R) :
    ∃ (n : ℕ) (t : Fin n → R) (φ : MvPolynomial (Fin n) A →ₐ[A] S),
      φ.toLinearMap.rTensor R (∑ i : Fin n, MvPolynomial.X i ⊗ₜ[A] t i) = x := by
  have hlist : ∃ L : List (S × R), x = (L.map fun p ↦ p.1 ⊗ₜ[A] p.2).sum := by
    induction x using TensorProduct.inductionOn with
    | tmul s r => exact ⟨[(s, r)], by simp⟩
    | add _ _ h₁ h₂ => rcases h₁ with ⟨L₁, rfl⟩; rcases h₂ with ⟨L₂, rfl⟩; exact ⟨L₁ ++ L₂, by simp⟩
  rcases hlist with ⟨L, rfl⟩
  refine ⟨L.length, fun i ↦ (L.get i).2, MvPolynomial.aeval fun i ↦ (L.get i).1, ?_⟩
  rw [map_sum, ← List.sum_ofFn]; congr 1
  rw [show List.ofFn (fun i : Fin L.length ↦
      ((MvPolynomial.aeval fun i : Fin L.length ↦ (L.get i).1).toLinearMap.rTensor R)
        (MvPolynomial.X i ⊗ₜ[A] (L.get i).2)) =
      List.ofFn (fun i : Fin L.length ↦ (L.get i).1 ⊗ₜ[A] (L.get i).2) by
    congr 1; ext i; rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X]]
  exact List.ext_getElem (by simp) (by simp)
private lemma rTensor_algHom_eq_map {S T : Type*} [CommRing S] [Algebra A S]
    [CommRing T] [Algebra A T] (h : S →ₐ[A] T) (x : S ⊗[A] R) :
    h.toLinearMap.rTensor R x = Algebra.TensorProduct.map h (AlgHom.id A R) x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
private lemma rTensor_algHom_mul {S T : Type*} [CommRing S] [Algebra A S]
    [CommRing T] [Algebra A T] (h : S →ₐ[A] T) (x y : S ⊗[A] R) :
    h.toLinearMap.rTensor R (x * y) = h.toLinearMap.rTensor R x * h.toLinearMap.rTensor R y := by
  simp only [rTensor_algHom_eq_map, map_mul]
private lemma rTensor_algHom_one {S T : Type*} [CommRing S] [Algebra A S]
    [CommRing T] [Algebra A T] (h : S →ₐ[A] T) : h.toLinearMap.rTensor R (1 : S ⊗[A] R) = 1 := by
  rw [rTensor_algHom_eq_map, map_one]
private lemma rTensor_algHom_smul {S T : Type*} [CommRing S] [Algebra A S]
    [CommRing T] [Algebra A T] (h : S →ₐ[A] T) (s : S) (x : S ⊗[A] R) :
    h.toLinearMap.rTensor R (s • x) = h s • h.toLinearMap.rTensor R x := by
  rw [Algebra.smul_def, Algebra.smul_def, rTensor_algHom_mul]
  simp [Algebra.TensorProduct.algebraMap_apply]
private lemma baseChange_algHom_eq_map {R' : Type*} [Ring R'] [Algebra A R'] (f : R →ₐ[A] R')
    {S : Type*} [CommRing S] [Algebra A S] (x : S ⊗[A] R) :
    f.toLinearMap.baseChange S x = Algebra.TensorProduct.map (AlgHom.id A S) f x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
private lemma coeff_eval_add_X_tmul_eq_zero_of_lt (D : DeterminantLaw A R d) (y z : R) {k : ℕ}
    (hk : d < k) :
    (D.eval (Polynomial A) ((1 : Polynomial A) ⊗ₜ[A] y + Polynomial.X ⊗ₜ[A] z)).coeff k = 0 := by
  let P : MvPolynomial (Fin 2) A :=
    D.eval (MvPolynomial (Fin 2) A) (MvPolynomial.X 0 ⊗ₜ[A] y + MvPolynomial.X 1 ⊗ₜ[A] z)
  let ev : MvPolynomial (Fin 2) A →ₐ[A] Polynomial A :=
    MvPolynomial.aeval ![(1 : Polynomial A), Polynomial.X]
  have hev : ev P = D.eval (Polynomial A) ((1 : Polynomial A) ⊗ₜ[A] y + Polynomial.X ⊗ₜ[A] z) := by
    rw [D.eval_isCompat ev]; simp [ev, map_add]
  have hP : P = (PolynomialLaw.coeff A A ![y, z] D.toPolynomialLaw).sum fun m a ↦
      MvPolynomial.monomial m a := by
    dsimp only [P]
    rw [eval_def, show MvPolynomial.X (R := A) (0 : Fin 2) ⊗ₜ[A] y + MvPolynomial.X 1 ⊗ₜ[A] z =
      ∑ j : Fin 2, MvPolynomial.X j ⊗ₜ[A] (![y, z] j) by simp [Fin.sum_univ_two],
      PolynomialLaw.toFun_sum_X_tmul, map_finsuppSum]
    exact Finsupp.sum_congr fun _ _ ↦ by simp [MvPolynomial.monomial_eq, Algebra.smul_def, mul_comm]
  rw [← hev, hP, map_finsuppSum, Finsupp.sum,
    show (∑ m ∈ (PolynomialLaw.coeff A A ![y, z] D.toPolynomialLaw).support,
      ev (MvPolynomial.monomial m _)).coeff k = _ from map_sum (lcoeff A k) _ _]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hdeg : m 0 + m 1 = d := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hm)
      (D.isHomogeneous.coeff_eq_zero ![y, z] (by simpa [Fin.sum_univ_two] using hne))
  simp [ev, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
    show k ≠ m 1 by omega]
private lemma eval_baseChange_C_add_X_smul (D : DeterminantLaw A R d)
    {S : Type*} [CommRing S] [Algebra A S] (x y : S ⊗[A] R) :
    (D.baseChange S).eval (Polynomial S)
        ((1 : Polynomial S) ⊗ₜ[S] x + (Polynomial.X : Polynomial S) ⊗ₜ[S] y) =
      D.eval (Polynomial S)
        (((Algebra.ofId S (Polynomial S)).restrictScalars A).toLinearMap.rTensor R x +
          (Polynomial.X : Polynomial S) •
            (((Algebra.ofId S (Polynomial S)).restrictScalars A).toLinearMap.rTensor R y)) := by
  rw [eval_baseChange]; congr 1; rw [map_add]; congr 1
  · induction x using TensorProduct.inductionOn with
    | tmul _ _ => simp [Algebra.smul_def]
    | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
  · induction y using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars',
        Algebra.ofId_apply, cancelBaseChange_tmul, Algebra.smul_def,
        Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
    | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, smul_add, h₁, h₂]
private lemma geom_inv_general {T : Type*} [Ring T] {t : T} {n : ℕ} (ht : t ^ n = 0) :
    (1 + t) * (∑ m ∈ Finset.range n, (-t) ^ m) = 1 := by
  rw [add_mul, one_mul, show t * (∑ m ∈ Finset.range n, (-t) ^ m) =
      -(∑ m ∈ Finset.range n, (-t) ^ (m + 1)) by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ', neg_mul, neg_neg]]
  rcases n with _ | n
  · simp at ht; have : Subsingleton T := subsingleton_of_zero_eq_one ht.symm
    exact Subsingleton.elim _ _
  · rw [Finset.sum_range_succ', Finset.sum_range_succ, pow_zero, show (-t) ^ (n + 1) = 0 by
      rw [neg_eq_neg_one_mul, (Commute.neg_one_left t).mul_pow, ht, mul_zero], add_zero]; abel
private lemma smul_pow_zero_tensor {Q : Type*} [CommRing Q] [Algebra A Q] {n : ℕ} {t : Q}
    (ht : t ^ n = 0) (z : Q ⊗[A] R) : (t • z) ^ n = 0 := by
  rw [Algebra.smul_def, Commute.mul_pow (Algebra.commutes t z), ← map_pow, ht, map_zero, zero_mul]
private lemma poly_eq_of_mk_quot_X_pow_eq {S : Type*} [CommRing S] {n : ℕ} {f g : Polynomial S}
    (hf : ∀ k, n ≤ k → f.coeff k = 0) (hg : ∀ k, n ≤ k → g.coeff k = 0)
    (heq : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial S) ^ n}) f =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial S) ^ n}) g) : f = g := by
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq) with ⟨q, hq⟩
  ext k; by_cases hk : k < n
  · exact sub_eq_zero.mp (coeff_sub f g k ▸ by rw [hq, coeff_X_pow_mul']; simp [Nat.not_le.mpr hk])
  · rw [hf k (Nat.le_of_not_lt hk), hg k (Nat.le_of_not_lt hk)]
private lemma eval_add_eq_of_quot_X_pow_eq (D : DeterminantLaw A R d)
    {S : Type w} [CommRing S] [Algebra A S] (x y : S ⊗[A] R)
    (hQ : ∀ (Q : Type w) [CommRing Q] [Algebra A Q] (q : S →ₐ[A] Q) (t : Q), t ^ (d + 1) = 0 →
      D.eval Q (q.toLinearMap.rTensor R x + t • q.toLinearMap.rTensor R y) =
        D.eval Q (q.toLinearMap.rTensor R x)) : D.eval S (x + y) = D.eval S x := by
  let iC : S →ₐ[A] Polynomial S := (Algebra.ofId S (Polynomial S)).restrictScalars A
  let f₁ := D.eval (Polynomial S)
    (iC.toLinearMap.rTensor R x + (Polynomial.X : Polynomial S) • iC.toLinearMap.rTensor R y)
  let f₂ := D.eval (Polynomial S) (iC.toLinearMap.rTensor R x)
  let I : Ideal (Polynomial S) := Ideal.span {(Polynomial.X : Polynomial S) ^ (d + 1)}
  let q : Polynomial S →ₐ[A] Polynomial S ⧸ I := (Ideal.Quotient.mkₐ S I).restrictScalars A
  have ht_pow : (q Polynomial.X) ^ (d + 1) = 0 := by
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hQ_eq : Ideal.Quotient.mk I f₁ = Ideal.Quotient.mk I f₂ := by
    change q f₁ = q f₂; rw [D.eval_isCompat q, D.eval_isCompat q, map_add, rTensor_algHom_smul]
    have hcomp : ∀ z, q.toLinearMap.rTensor R (iC.toLinearMap.rTensor R z) =
        (q.comp iC).toLinearMap.rTensor R z := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    rw [hcomp, hcomp]; exact hQ _ (q.comp iC) (q Polynomial.X) ht_pow
  let ev1 : Polynomial S →ₐ[A] S := (aeval (1 : S)).restrictScalars A
  have hev := congrArg ev1 (poly_eq_of_mk_quot_X_pow_eq
    (fun k hk ↦ by
      rw [show f₁ = (D.baseChange S).eval (Polynomial S)
        ((1 : Polynomial S) ⊗ₜ[S] x + (Polynomial.X : Polynomial S) ⊗ₜ[S] y) from
        (eval_baseChange_C_add_X_smul D x y).symm]
      exact coeff_eval_add_X_tmul_eq_zero_of_lt (D.baseChange S) x y hk)
    (fun k hk ↦ by
      rw [show f₂ = (D.baseChange S).eval (Polynomial S)
        ((1 : Polynomial S) ⊗ₜ[S] x + (Polynomial.X : Polynomial S) ⊗ₜ[S] (0 : S ⊗[A] R)) by
        rw [eval_baseChange_C_add_X_smul]; simp [f₂, iC]]
      exact coeff_eval_add_X_tmul_eq_zero_of_lt (D.baseChange S) x 0 hk) hQ_eq)
  rw [D.eval_isCompat ev1, D.eval_isCompat ev1, map_add, rTensor_algHom_smul] at hev
  have hev_iC : ∀ z, ev1.toLinearMap.rTensor R (iC.toLinearMap.rTensor R z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [ev1, iC] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  rwa [hev_iC, hev_iC, show ev1 Polynomial.X = 1 by simp [ev1], _root_.one_smul S] at hev

/-! ### Part 1: Kernel Ideal `kerIdeal` and Quotient Descent -/

private lemma eval_add_one_tmul_of_univ {D : DeterminantLaw A R d} {r : R}
    (hr : ∀ (S : Type u) [CommRing S] [Algebra A S] (x : S ⊗[A] R),
      D.eval S (x + (1 : S) ⊗ₜ[A] r) = D.eval S x)
    (S : Type w) [CommRing S] [Algebra A S] (x : S ⊗[A] R) :
    D.eval S (x + (1 : S) ⊗ₜ[A] r) = D.eval S x := by
  rcases exists_mvPoly_lift x with ⟨n, t, φ, hx₀⟩
  let x₀ : MvPolynomial (Fin n) A ⊗[A] R := ∑ i : Fin n, MvPolynomial.X i ⊗ₜ[A] t i
  have h1 := D.eval_isCompat φ (x₀ + (1 : MvPolynomial (Fin n) A) ⊗ₜ[A] r)
  have h2 := D.eval_isCompat φ x₀
  rw [map_add, hx₀, show φ.toLinearMap.rTensor R ((1 : MvPolynomial (Fin n) A) ⊗ₜ[A] r) =
    (1 : S) ⊗ₜ[A] r by simp] at h1
  rw [hx₀] at h2; rw [← h1, ← h2, hr _ x₀]
private lemma eval_add_mul_one_tmul_aux {D : DeterminantLaw A R d} {r : R}
    (hr : ∀ (S : Type u) [CommRing S] [Algebra A S] (x : S ⊗[A] R),
      D.eval S (x + (1 : S) ⊗ₜ[A] r) = D.eval S x)
    {S : Type w} [CommRing S] [Algebra A S] (x y : S ⊗[A] R) :
    D.eval S (x + y * ((1 : S) ⊗ₜ[A] r)) = D.eval S x := by
  refine eval_add_eq_of_quot_X_pow_eq D x (y * ((1 : S) ⊗ₜ[A] r)) fun Q _ _ q t ht ↦ ?_
  rw [rTensor_algHom_mul, show q.toLinearMap.rTensor R ((1 : S) ⊗ₜ[A] r) = (1 : Q) ⊗ₜ[A] r by simp]
  let xQ := q.toLinearMap.rTensor R x; let yQ := q.toLinearMap.rTensor R y
  let u : Q ⊗[A] R := 1 + t • yQ; let uInv := ∑ m ∈ Finset.range (d + 1), (-(t • yQ)) ^ m
  have hu : u * uInv = 1 := geom_inv_general (smul_pow_zero_tensor ht yQ)
  have hsp : xQ + t • (yQ * ((1 : Q) ⊗ₜ[A] r)) =
      u * (uInv * (xQ - (1 : Q) ⊗ₜ[A] r) + (1 : Q) ⊗ₜ[A] r) := by
    rw [mul_add, ← mul_assoc, hu, one_mul, add_mul, one_mul, smul_mul_assoc]; abel
  have hneg := (eval_add_one_tmul_of_univ hr Q (xQ - (1 : Q) ⊗ₜ[A] r)).symm
  rw [sub_add_cancel] at hneg
  rw [hsp, eval_mul, eval_add_one_tmul_of_univ hr Q, ← eval_mul, ← mul_assoc, hu, one_mul, hneg]
private lemma eval_add_one_tmul_mul_aux {D : DeterminantLaw A R d} {r : R}
    (hr : ∀ (S : Type u) [CommRing S] [Algebra A S] (x : S ⊗[A] R),
      D.eval S (x + (1 : S) ⊗ₜ[A] r) = D.eval S x)
    {S : Type w} [CommRing S] [Algebra A S] (x y : S ⊗[A] R) :
    D.eval S (x + ((1 : S) ⊗ₜ[A] r) * y) = D.eval S x := by
  refine eval_add_eq_of_quot_X_pow_eq D x (((1 : S) ⊗ₜ[A] r) * y) fun Q _ _ q t ht ↦ ?_
  rw [rTensor_algHom_mul, show q.toLinearMap.rTensor R ((1 : S) ⊗ₜ[A] r) = (1 : Q) ⊗ₜ[A] r by simp]
  let xQ := q.toLinearMap.rTensor R x; let yQ := q.toLinearMap.rTensor R y
  let u : Q ⊗[A] R := 1 + t • yQ; let uInv := ∑ m ∈ Finset.range (d + 1), (-(t • yQ)) ^ m
  have hu : uInv * u = 1 := by
    rw [← (Commute.sum_right _ _ _ fun m _ ↦
      (Commute.one_left _).add_left ((Commute.refl (t • yQ)).neg_right.pow_right m)).eq,
      geom_inv_general (smul_pow_zero_tensor ht yQ)]
  have hsp : xQ + t • (((1 : Q) ⊗ₜ[A] r) * yQ) =
      ((xQ - (1 : Q) ⊗ₜ[A] r) * uInv + (1 : Q) ⊗ₜ[A] r) * u := by
    rw [add_mul, mul_assoc, hu, mul_one, mul_add, mul_one, mul_smul_comm]; abel
  have hneg := (eval_add_one_tmul_of_univ hr Q (xQ - (1 : Q) ⊗ₜ[A] r)).symm
  rw [sub_add_cancel] at hneg
  rw [hsp, eval_mul, eval_add_one_tmul_of_univ hr Q, ← eval_mul, mul_assoc, hu, mul_one, hneg]

/-- The two-sided kernel ideal `ker(D)` of a degree-`d` determinant law `D`, consisting of all
`r : R` such that translating by `1 ⊗ r` leaves `D.eval S` invariant for every commutative
`A`-algebra `S`. -/
def kerIdeal (D : DeterminantLaw A R d) : TwoSidedIdeal R := TwoSidedIdeal.mk'
    { r : R | ∀ (S : Type u) [CommRing S] [Algebra A S] (x : S ⊗[A] R),
        D.eval S (x + (1 : S) ⊗ₜ[A] r) = D.eval S x }
    (fun S _ _ x ↦ by simp)
    (fun {r₁ r₂} h₁ h₂ S _ _ x ↦ by rw [TensorProduct.tmul_add, ← add_assoc, h₂, h₁])
    (fun {r} hr S _ _ x ↦ by
      have h := (hr S (x + (1 : S) ⊗ₜ[A] (-r))).symm
      rwa [add_assoc, ← TensorProduct.tmul_add, neg_add_cancel, TensorProduct.tmul_zero,
        add_zero] at h)
    (fun {a r} hr S _ _ x ↦ by
      simpa [Algebra.TensorProduct.tmul_mul_tmul] using
        eval_add_mul_one_tmul_aux hr x ((1 : S) ⊗ₜ[A] a))
    (fun {r a} hr S _ _ x ↦ by
      simpa [Algebra.TensorProduct.tmul_mul_tmul] using
        eval_add_one_tmul_mul_aux hr x ((1 : S) ⊗ₜ[A] a))

theorem mem_kerIdeal_iff (D : DeterminantLaw A R d) {r : R} :
    r ∈ D.kerIdeal ↔ ∀ (S : Type u) [CommRing S] [Algebra A S] (x : S ⊗[A] R),
        D.eval S (x + (1 : S) ⊗ₜ[A] r) = D.eval S x := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ r

/-- Universe-polymorphic translation invariance for elements of `D.kerIdeal`. -/
theorem eval_add_one_tmul_of_mem_kerIdeal (D : DeterminantLaw A R d) {r : R}
    (hr : r ∈ D.kerIdeal) (S : Type w) [CommRing S] [Algebra A S] (x : S ⊗[A] R) :
    D.eval S (x + (1 : S) ⊗ₜ[A] r) = D.eval S x :=
  eval_add_one_tmul_of_univ ((D.mem_kerIdeal_iff).mp hr) S x

theorem eval_add_mul_one_tmul_of_mem_kerIdeal (D : DeterminantLaw A R d) {r : R}
    (hr : r ∈ D.kerIdeal) (S : Type w) [CommRing S] [Algebra A S] (x y : S ⊗[A] R) :
    D.eval S (x + y * ((1 : S) ⊗ₜ[A] r)) = D.eval S x :=
  eval_add_mul_one_tmul_aux ((D.mem_kerIdeal_iff).mp hr) x y

theorem eval_add_one_tmul_mul_of_mem_kerIdeal (D : DeterminantLaw A R d) {r : R}
    (hr : r ∈ D.kerIdeal) (S : Type w) [CommRing S] [Algebra A S] (x y : S ⊗[A] R) :
    D.eval S (x + ((1 : S) ⊗ₜ[A] r) * y) = D.eval S x :=
  eval_add_one_tmul_mul_aux ((D.mem_kerIdeal_iff).mp hr) x y

theorem eval_add_tmul_of_mem_kerIdeal (D : DeterminantLaw A R d) {r : R}
    (hr : r ∈ D.kerIdeal) (S : Type w) [CommRing S] [Algebra A S] (s : S) (x : S ⊗[A] R) :
    D.eval S (x + s ⊗ₜ[A] r) = D.eval S x := by
  simpa [Algebra.TensorProduct.tmul_mul_tmul] using
    D.eval_add_mul_one_tmul_of_mem_kerIdeal hr S x (s ⊗ₜ[A] (1 : R))

private lemma eval_one_add_t_smul_eq_of_charpolyRev {Q : Type u} [CommRing Q] [Algebra A Q]
    {D : DeterminantLaw A R d} {r : R}
    (hchar : ∀ (S : Type u) [CommRing S] [Algebra A S] (z : S ⊗[A] R),
      (D.baseChange S).charpolyRev ((1 : S) ⊗ₜ[A] r * z) = 1)
    {t : Q} (ht : t ^ (d + 1) = 0) (xQ : Q ⊗[A] R) :
    D.eval Q (1 + t • (xQ + (1 : Q) ⊗ₜ[A] r)) = D.eval Q (1 + t • xQ) := by
  let u : Q ⊗[A] R := 1 + t • xQ; let uInv := ∑ m ∈ Finset.range (d + 1), (-(t • xQ)) ^ m
  have hu : u * uInv = 1 := geom_inv_general (smul_pow_zero_tensor ht xQ)
  rw [show 1 + t • (xQ + (1 : Q) ⊗ₜ[A] r) = u * (1 - (-t) • (uInv * ((1 : Q) ⊗ₜ[A] r))) by
    rw [mul_sub, mul_one, mul_smul_comm, ← mul_assoc, hu, one_mul, neg_smul, sub_neg_eq_add,
      smul_add, add_assoc], eval_mul, show D.eval Q (1 - (-t) • (uInv * ((1 : Q) ⊗ₜ[A] r))) = 1 by
    rw [← ground_baseChange Q D, ← eval_charpolyRev, charpolyRev_mul_comm, hchar Q uInv,
      Polynomial.eval_one], mul_one]

/-- Equivalent characterization of `D.kerIdeal` via reverse characteristic polynomials:
`r ∈ D.kerIdeal` iff `(D.baseChange S).charpolyRev ((1 ⊗ₜ r) * z) = 1` for all `S` and `z`. -/
theorem mem_kerIdeal_iff_charpolyRev_mul (D : DeterminantLaw A R d) {r : R} :
    r ∈ D.kerIdeal ↔ ∀ (S : Type u) [CommRing S] [Algebra A S] (z : S ⊗[A] R),
        (D.baseChange S).charpolyRev ((1 : S) ⊗ₜ[A] r * z) = 1 := by
  refine ⟨fun hr S _ _ z ↦ ?_, fun hchar ↦ (mem_kerIdeal_iff D).mpr fun S _ _ x ↦ ?_⟩
  · rw [charpolyRev_def, show (1 : Polynomial S) ⊗ₜ[S] (1 : S ⊗[A] R) -
      (Polynomial.X : Polynomial S) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] r * z) =
      (1 : Polynomial S) ⊗ₜ[S] (1 : S ⊗[A] R) +
        (Polynomial.X : Polynomial S) ⊗ₜ[S] (-((1 : S) ⊗ₜ[A] r * z)) by
      rw [TensorProduct.tmul_neg, sub_eq_add_neg], eval_baseChange_C_add_X_smul]
    let iC : S →ₐ[A] Polynomial S := (Algebra.ofId S (Polynomial S)).restrictScalars A
    rw [rTensor_algHom_one, show (Polynomial.X : Polynomial S) • iC.toLinearMap.rTensor R
        (-((1 : S) ⊗ₜ[A] r * z)) = ((1 : Polynomial S) ⊗ₜ[A] r) *
        (-((Polynomial.X : Polynomial S) • iC.toLinearMap.rTensor R z)) by
      rw [map_neg, rTensor_algHom_mul, show iC.toLinearMap.rTensor R ((1 : S) ⊗ₜ[A] r) =
        (1 : Polynomial S) ⊗ₜ[A] r by simp [iC], smul_neg, ← mul_smul_comm]
      exact (mul_neg _ _).symm, D.eval_add_one_tmul_mul_of_mem_kerIdeal hr (Polynomial S), eval_one]
  · let iC : S →ₐ[A] Polynomial S := (Algebra.ofId S (Polynomial S)).restrictScalars A
    let xP := iC.toLinearMap.rTensor R x
    let f₁ := D.eval (Polynomial S)
      (1 + (Polynomial.X : Polynomial S) • (xP + (1 : Polynomial S) ⊗ₜ[A] r))
    let f₂ := D.eval (Polynomial S) (1 + (Polynomial.X : Polynomial S) • xP)
    let I : Ideal (Polynomial S) := Ideal.span {(Polynomial.X : Polynomial S) ^ (d + 1)}
    let q : Polynomial S →ₐ[A] Polynomial S ⧸ I := (Ideal.Quotient.mkₐ S I).restrictScalars A
    have ht_pow : (q Polynomial.X) ^ (d + 1) = 0 := by
      rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hQ_eq : Ideal.Quotient.mk I f₁ = Ideal.Quotient.mk I f₂ := by
      change q f₁ = q f₂
      rw [D.eval_isCompat q, D.eval_isCompat q, map_add, rTensor_algHom_one, rTensor_algHom_smul,
        map_add, show q.toLinearMap.rTensor R ((1 : Polynomial S) ⊗ₜ[A] r) =
          (1 : Polynomial S ⧸ I) ⊗ₜ[A] r by simp [q], map_add, rTensor_algHom_one,
        rTensor_algHom_smul]
      exact eval_one_add_t_smul_eq_of_charpolyRev hchar ht_pow _
    have hf_eq : ∀ z : S ⊗[A] R,
        D.eval (Polynomial S) (1 + (Polynomial.X : Polynomial S) • iC.toLinearMap.rTensor R z) =
          (D.baseChange S).charpolyRev (-z) := fun z ↦ by
      rw [charpolyRev_def, show (1 : Polynomial S) ⊗ₜ[S] (1 : S ⊗[A] R) -
        (Polynomial.X : Polynomial S) ⊗ₜ[S] (-z) =
        (1 : Polynomial S) ⊗ₜ[S] (1 : S ⊗[A] R) + (Polynomial.X : Polynomial S) ⊗ₜ[S] z by
        rw [TensorProduct.tmul_neg, sub_neg_eq_add],
        eval_baseChange_C_add_X_smul, rTensor_algHom_one]
    have hf₁ : f₁ = (D.baseChange S).charpolyRev (-(x + (1 : S) ⊗ₜ[A] r)) := by
      rw [← hf_eq]; simp [f₁, xP, iC, map_add]
    have hf₂ : f₂ = (D.baseChange S).charpolyRev (-x) := hf_eq x
    have hcoeff := congrArg (fun p : Polynomial S ↦ p.coeff d) (poly_eq_of_mk_quot_X_pow_eq
      (fun k hk ↦ by rw [hf₁]; exact (D.baseChange S).coeff_charpolyRev_eq_zero_of_lt _ hk)
      (fun k hk ↦ by rw [hf₂]; exact (D.baseChange S).coeff_charpolyRev_eq_zero_of_lt _ hk) hQ_eq)
    rw [hf₁, hf₂, coeff_charpolyRev_self, coeff_charpolyRev_self] at hcoeff
    have hng : ∀ z : S ⊗[A] R, (-1 : S) ^ d * (D.baseChange S).ground (-z) = D.eval S z :=
      fun z ↦ by rw [show -z = (-1 : S) • z by simp, ground_smul, ← mul_assoc, ← mul_pow,
        show (-1 : S) * (-1 : S) = 1 by ring, one_pow, one_mul, ground_baseChange]
    rwa [hng, hng] at hcoeff

theorem eval_eq_of_sub_mem_ker_quotient (D : DeterminantLaw A R d) (I : TwoSidedIdeal R)
    (hI : I ≤ D.kerIdeal) (S : Type w) [CommRing S] [Algebra A S] {x₁ x₂ : S ⊗[A] R}
    (h : (quotientMkₐ A I).toLinearMap.baseChange S x₁ =
      (quotientMkₐ A I).toLinearMap.baseChange S x₂) :
    D.eval S x₁ = D.eval S x₂ := by
  have hexact : Function.Exact (I.asIdeal.subtype.restrictScalars A)
      (quotientMkₐ A I).toLinearMap := fun r ↦ by
    change r ∈ LinearMap.ker (quotientMkₐ A I).toLinearMap ↔
      r ∈ LinearMap.range (I.asIdeal.subtype.restrictScalars A)
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, quotientMkₐ_eq_zero_iff]
    exact ⟨fun hr ↦ ⟨⟨r, hr⟩, rfl⟩, fun ⟨⟨_, hr'⟩, h'⟩ ↦ h' ▸ hr'⟩
  rcases (lTensor_exact S hexact (quotientMkₐ_surjective (A := A) I) (x₁ - x₂)).mp
      (by rw [map_sub]; exact sub_eq_zero.mpr h) with ⟨w, hw⟩
  have hinv : ∀ (u : S ⊗[A] I.asIdeal) (z : S ⊗[A] R),
      D.eval S (z + (I.asIdeal.subtype.restrictScalars A).lTensor S u) = D.eval S z := fun u ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul s r => intro z; exact D.eval_add_tmul_of_mem_kerIdeal (hI r.2) S s z
    | add _ _ h₁ h₂ => intro z; rw [map_add, ← add_assoc, h₂, h₁]
  rw [show x₁ = x₂ + (I.asIdeal.subtype.restrictScalars A).lTensor S w by rw [hw]; abel, hinv]

private lemma toFun'_eq_of_baseChange_eq (D : DeterminantLaw A R d) (I : TwoSidedIdeal R)
    (hI : I ≤ D.kerIdeal) (S : Type u) [instS : CommSemiring S] [instAlg : Algebra A S]
    {x₁ x₂ : S ⊗[A] R} (h : (quotientMkₐ A I).toLinearMap.baseChange S x₁ =
      (quotientMkₐ A I).toLinearMap.baseChange S x₂) :
    D.toPolynomialLaw.toFun' S x₁ = D.toPolynomialLaw.toFun' S x₂ := by
  let instNeg : Neg S := ⟨fun s ↦ algebraMap A S (-1) * s⟩
  let _ : CommRing S := { instS with
      neg := instNeg.neg, sub := fun s t ↦ s + instNeg.neg t, sub_eq_add_neg := fun _ _ ↦ rfl,
      zsmul := @zsmulRec S ⟨0⟩ ⟨(· + ·)⟩ instNeg instS.nsmul,
      zsmul_zero' := instS.nsmul_zero, zsmul_succ' := instS.nsmul_succ,
      zsmul_neg' := fun _ _ ↦ rfl,
      neg_add_cancel := fun s ↦ by
        change algebraMap A S (-1) * s + s = 0
        rw [show algebraMap A S (-1) * s + s = (algebraMap A S (-1) + algebraMap A S 1) * s by
          rw [add_mul, map_one, one_mul], ← map_add, neg_add_cancel, map_zero, zero_mul] }
  have hev := @eval_eq_of_sub_mem_ker_quotient A _ R _ _ d D I hI S _ instAlg x₁ x₂ h
  have hrt : ∀ z : S ⊗[A] R,
      D.toPolynomialLaw.toFun' S z = (@eval A _ R _ _ d D S _ instAlg z) ⊗ₜ[A] (1 : A) := fun z ↦ by
    rw [PolynomialLaw.toFun'_eq_toFun, @eval_def A _ R _ _ d D S _ instAlg z,
      ← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]
  rw [hrt x₁, hrt x₂, hev]
private lemma quotientMk_baseChange_surjective (I : TwoSidedIdeal R) (S : Type*) [CommSemiring S]
    [Algebra A S] : Function.Surjective ((quotientMkₐ A I).toLinearMap.baseChange S) :=
  LinearMap.lTensor_surjective S (g := (quotientMkₐ A I).toLinearMap)
    (quotientMkₐ_surjective (A := A) I)

/-- Descent of a determinant law `D` to the quotient algebra `R ⧸ I` for any two-sided ideal
`I ≤ D.kerIdeal`. -/
def descendQuotient (D : DeterminantLaw A R d) (I : TwoSidedIdeal R) (hI : I ≤ D.kerIdeal) :
    DeterminantLaw A (R ⧸ I) d := by
  let q := quotientMkₐ A I
  let spec := fun (S : Type u) [CommSemiring S] [Algebra A S] (y : S ⊗[A] (R ⧸ I)) ↦
    Classical.choose_spec (quotientMk_baseChange_surjective I S y)
  let pl : (R ⧸ I) →ₚₗ[A] A :=
    { toFun' := fun S _ _ y ↦
        D.toPolynomialLaw.toFun' S (Classical.choose (quotientMk_baseChange_surjective I S y))
      isCompat' := fun {S _ _ T _ _} φ ↦ by
        ext y; simp only [Function.comp_apply]
        have hcomm : ∀ z : S ⊗[A] R, q.toLinearMap.baseChange T (φ.toLinearMap.rTensor R z) =
            φ.toLinearMap.rTensor (R ⧸ I) (q.toLinearMap.baseChange S z) := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul _ _ => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
        rw [PolynomialLaw.isCompat_apply' (f := D.toPolynomialLaw) φ]
        exact D.toFun'_eq_of_baseChange_eq I hI T
          ((hcomm _).trans ((congrArg _ (spec S y)).trans (spec T _).symm)) }
  refine
    { toPolynomialLaw := pl
      isHomogeneous := PolynomialLaw.isHomogeneousOfDegree_iff.mpr fun S _ _ s y ↦ by
        rcases quotientMk_baseChange_surjective I S y with ⟨x, rfl⟩
        rw [D.toFun'_eq_of_baseChange_eq I hI S ((spec S _).trans (map_smul _ s x).symm),
          D.toFun'_eq_of_baseChange_eq I hI S (spec S _),
          PolynomialLaw.isHomogeneousOfDegree_iff.mp D.isHomogeneous S s x]
      isMultiplicative :=
        { toFun'_one := fun S _ _ ↦ by
            have h1 : q.toLinearMap.baseChange S (1 : S ⊗[A] R) = 1 := by
              change q.toLinearMap.baseChange S ((1 : S) ⊗ₜ[A] (1 : R)) =
                (1 : S) ⊗ₜ[A] (1 : R ⧸ I)
              simp
            rw [D.toFun'_eq_of_baseChange_eq I hI S ((spec S 1).trans h1.symm),
              D.isMultiplicative.toFun'_one S]
          toFun'_mul := fun {S _ _} y₁ y₂ ↦ by
            rcases quotientMk_baseChange_surjective I S y₁ with ⟨x₁, rfl⟩
            rcases quotientMk_baseChange_surjective I S y₂ with ⟨x₂, rfl⟩
            have hmul : q.toLinearMap.baseChange S (x₁ * x₂) =
                q.toLinearMap.baseChange S x₁ * q.toLinearMap.baseChange S x₂ := by
              induction x₁ using TensorProduct.inductionOn with
              | tmul _ _ => induction x₂ using TensorProduct.inductionOn with
                | tmul _ _ => simp [Algebra.TensorProduct.tmul_mul_tmul, map_mul]
                | add _ _ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
              | add _ _ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
            rw [D.toFun'_eq_of_baseChange_eq I hI S ((spec S _).trans hmul.symm),
              D.toFun'_eq_of_baseChange_eq I hI S (spec S _),
              D.toFun'_eq_of_baseChange_eq I hI S (spec S _),
              D.isMultiplicative.toFun'_mul x₁ x₂] } }

@[simp]
theorem compAlgHom_descendQuotient (D : DeterminantLaw A R d) (I : TwoSidedIdeal R)
    (hI : I ≤ D.kerIdeal) : (D.descendQuotient I hI).compAlgHom (quotientMkₐ A I) = D :=
  ext_eval fun S _ _ x ↦ by
    rw [eval_compAlgHom, eval_def, eval_def, ← PolynomialLaw.toFun'_eq_toFun,
      ← PolynomialLaw.toFun'_eq_toFun]
    exact congrArg _ (D.toFun'_eq_of_baseChange_eq I hI S
      (Classical.choose_spec (quotientMk_baseChange_surjective I S _)))

theorem eval_descendQuotient_baseChange (D : DeterminantLaw A R d) (I : TwoSidedIdeal R)
    (hI : I ≤ D.kerIdeal) (S : Type w) [CommRing S] [Algebra A S] (x : S ⊗[A] R) :
    (D.descendQuotient I hI).eval S ((quotientMkₐ A I).toLinearMap.baseChange S x) =
      D.eval S x := by
  rw [← eval_compAlgHom, compAlgHom_descendQuotient]

theorem descendQuotient_unique (D : DeterminantLaw A R d) (I : TwoSidedIdeal R)
    (hI : I ≤ D.kerIdeal) {D' : DeterminantLaw A (R ⧸ I) d}
    (hD' : D'.compAlgHom (quotientMkₐ A I) = D) : D' = D.descendQuotient I hI :=
  ext_eval fun S _ _ y ↦ by
    rcases quotientMk_baseChange_surjective I S y with ⟨x, rfl⟩
    rw [← eval_compAlgHom, hD', eval_descendQuotient_baseChange]

/-- The descended determinant law on `R ⧸ D.kerIdeal` has trivial kernel ideal. -/
theorem kerIdeal_descendQuotient_kerIdeal (D : DeterminantLaw A R d) :
    (D.descendQuotient D.kerIdeal le_rfl).kerIdeal = ⊥ :=
  TwoSidedIdeal.ext fun y ↦ by
    rw [TwoSidedIdeal.mem_bot]; refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ TwoSidedIdeal.zero_mem _⟩
    rcases quotientMkₐ_surjective (A := A) D.kerIdeal y with ⟨r, rfl⟩
    rw [quotientMkₐ_eq_zero_iff, mem_kerIdeal_iff]; intro S _ _ x
    rw [← D.eval_descendQuotient_baseChange D.kerIdeal le_rfl S (x + (1 : S) ⊗ₜ[A] r),
      ← D.eval_descendQuotient_baseChange D.kerIdeal le_rfl S x, map_add, LinearMap.baseChange_tmul]
    exact ((D.descendQuotient D.kerIdeal le_rfl).mem_kerIdeal_iff).mp hy S _

/-! ### Part 2: Cayley–Hamilton Property, `chIdeal`, `chIdeal ≤ kerIdeal`, and Base Change -/

/-- Evaluation of the characteristic polynomial of `x ∈ S ⊗[A] R` at `x` itself. -/
def charpolyEval (D : DeterminantLaw A R d) (S : Type w) [CommRing S] [Algebra A S]
    (x : S ⊗[A] R) : S ⊗[A] R := aeval x ((D.baseChange S).charpoly x)

theorem charpolyEval_def (D : DeterminantLaw A R d) (S : Type w) [CommRing S] [Algebra A S]
    (x : S ⊗[A] R) : D.charpolyEval S x = aeval x ((D.baseChange S).charpoly x) := by rfl

/-- A determinant law `D` is Cayley–Hamilton if every `x ∈ S ⊗[A] R` is annihilated by its own
characteristic polynomial over every commutative `A`-algebra `S`. -/
def IsCayleyHamilton (D : DeterminantLaw A R d) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra A S] (x : S ⊗[A] R), D.charpolyEval S x = 0

theorem isCayleyHamilton_def (D : DeterminantLaw A R d) : D.IsCayleyHamilton ↔
    ∀ (S : Type u) [CommRing S] [Algebra A S] (x : S ⊗[A] R), D.charpolyEval S x = 0 := by rfl

private lemma map_charpoly_baseChange (D : DeterminantLaw A R d) {S T : Type*}
    [CommRing S] [Algebra A S] [CommRing T] [Algebra A T] (h : S →ₐ[A] T) (x : S ⊗[A] R) :
    ((D.baseChange S).charpoly x).map h.toRingHom =
      (D.baseChange T).charpoly (h.toLinearMap.rTensor R x) := by
  let hP : Polynomial S →ₐ[A] Polynomial T := mapAlgHom h
  change hP ((D.baseChange S).charpoly x) = _
  rw [charpoly_def, charpoly_def, eval_baseChange, eval_baseChange, D.eval_isCompat hP]
  congr 1; rw [map_sub, map_sub, map_sub]; congr 1
  · change hP.toLinearMap.rTensor R (cancelBaseChange A S (Polynomial S) (Polynomial S) R
          ((Polynomial.X : Polynomial S) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] (1 : R)))) =
      cancelBaseChange A T (Polynomial T) (Polynomial T) R
        ((Polynomial.X : Polynomial T) ⊗ₜ[T] ((1 : T) ⊗ₜ[A] (1 : R))); simp [hP]
  · induction x using TensorProduct.inductionOn with
    | tmul s r => simp [hP, Algebra.smul_def]
    | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add]; rw [h₁, h₂]
private lemma rTensor_charpolyEval (D : DeterminantLaw A R d) {S T : Type*}
    [CommRing S] [Algebra A S] [CommRing T] [Algebra A T] (h : S →ₐ[A] T) (x : S ⊗[A] R) :
    h.toLinearMap.rTensor R (D.charpolyEval S x) =
      D.charpolyEval T (h.toLinearMap.rTensor R x) := by
  rw [charpolyEval_def, charpolyEval_def, ← map_charpoly_baseChange D h x]
  induction (D.baseChange S).charpoly x using Polynomial.induction_on' with
  | add _ _ hp hq => simp [map_add, hp, hq]
  | monomial n s =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, ← Algebra.smul_def,
      ← Algebra.smul_def, rTensor_algHom_smul, rTensor_algHom_eq_map, map_pow,
      ← rTensor_algHom_eq_map]; rfl

/-- Universe-polymorphic Cayley–Hamilton identity: `D.charpolyEval S x = 0` for any `S : Type w`. -/
theorem IsCayleyHamilton.charpolyEval_eq_zero {D : DeterminantLaw A R d}
    (hCH : D.IsCayleyHamilton) (S : Type w) [CommRing S] [Algebra A S] (x : S ⊗[A] R) :
    D.charpolyEval S x = 0 := by
  rcases exists_mvPoly_lift x with ⟨n, t, φ, hx₀⟩
  rw [← hx₀, ← rTensor_charpolyEval D φ _, hCH (MvPolynomial (Fin n) A), map_zero]

/-- In a Cayley–Hamilton `A`-algebra, every element is annihilated by its characteristic
polynomial. -/
theorem IsCayleyHamilton.aeval_charpoly_eq_zero {D : DeterminantLaw A R d}
    (hCH : D.IsCayleyHamilton) (r : R) : aeval r (D.charpoly r) = 0 := by
  have h0 := hCH A ((1 : A) ⊗ₜ[A] r)
  have hcp : (D.baseChange A).charpoly ((1 : A) ⊗ₜ[A] r) = D.charpoly r := by
    rw [charpoly_def, charpoly_def, eval_baseChange]; congr 1
    rw [map_sub, show (1 : A ⊗[A] R) = (1 : A) ⊗ₜ[A] (1 : R) from rfl]; simp
  rw [charpolyEval_def, hcp] at h0
  have hev := congrArg (Algebra.TensorProduct.lid A R) h0
  rw [map_zero, ← aeval_algHom_apply] at hev; simpa using hev

/-- Every element of a Cayley–Hamilton `A`-algebra is integral over `A`. -/
theorem IsCayleyHamilton.isIntegral {D : DeterminantLaw A R d} (hCH : D.IsCayleyHamilton)
    (r : R) : IsIntegral A r := ⟨D.charpoly r, D.charpoly_monic r, hCH.aeval_charpoly_eq_zero r⟩

/-- Extract the coefficient of the monomial `X^α` in `MvPolynomial (Fin n) A ⊗[A] R`. -/
def mvCoeff (n : ℕ) (α : Fin n →₀ ℕ) : MvPolynomial (Fin n) A ⊗[A] R →ₗ[A] R :=
  (TensorProduct.lid A R).toLinearMap.comp ((MvPolynomial.lcoeff A α).rTensor R)
@[simp]
theorem mvCoeff_tmul (n : ℕ) (α : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) A) (r : R) :
    mvCoeff (A := A) n α (p ⊗ₜ[A] r) = p.coeff α • r := by simp [mvCoeff]
private lemma exists_finset_sum_monomial_tmul_mvCoeff (n : ℕ) (z : MvPolynomial (Fin n) A ⊗[A] R) :
    ∃ s : Finset (Fin n →₀ ℕ), (∀ α ∉ s, mvCoeff (A := A) n α z = 0) ∧
      z = ∑ α ∈ s, MvPolynomial.monomial α (1 : A) ⊗ₜ[A] mvCoeff (A := A) n α z := by
  classical
  induction z using TensorProduct.inductionOn with
  | tmul p r =>
    refine ⟨p.support, fun α hα ↦ by
      rw [mvCoeff_tmul, MvPolynomial.notMem_support_iff.mp hα, _root_.zero_smul], ?_⟩
    conv_lhs => rw [p.as_sum]
    rw [TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [mvCoeff_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  | add z₁ z₂ h₁ h₂ =>
    rcases h₁ with ⟨s₁, hs₁, hz₁⟩; rcases h₂ with ⟨s₂, hs₂, hz₂⟩
    refine ⟨s₁ ∪ s₂, fun α hα ↦ by
      rw [map_add, hs₁ α (fun h ↦ hα (Finset.mem_union_left _ h)),
        hs₂ α (fun h ↦ hα (Finset.mem_union_right _ h)), add_zero], ?_⟩
    have hsum : ∀ (w : MvPolynomial (Fin n) A ⊗[A] R) (s : Finset (Fin n →₀ ℕ)),
        s ⊆ s₁ ∪ s₂ → (∀ α ∉ s, mvCoeff (A := A) n α w = 0) →
        w = ∑ α ∈ s, MvPolynomial.monomial α (1 : A) ⊗ₜ[A] mvCoeff (A := A) n α w →
        ∑ α ∈ s₁ ∪ s₂, MvPolynomial.monomial α (1 : A) ⊗ₜ[A] mvCoeff (A := A) n α w = w :=
      fun w s hsub hs hw ↦ (Finset.sum_subset hsub fun α _ hα ↦ by
        rw [hs α hα, TensorProduct.tmul_zero]).symm.trans hw.symm
    conv_rhs => arg 2; ext α; rw [map_add, TensorProduct.tmul_add]
    rw [Finset.sum_add_distrib, hsum z₁ s₁ Finset.subset_union_left hs₁ hz₁,
      hsum z₂ s₂ Finset.subset_union_right hs₂ hz₂]
private lemma eq_zero_of_mvCoeff_eq_zero {n : ℕ} {z : MvPolynomial (Fin n) A ⊗[A] R}
    (h : ∀ α, mvCoeff (A := A) n α z = 0) : z = 0 := by
  rcases exists_finset_sum_monomial_tmul_mvCoeff n z with ⟨s, _, hz⟩
  rw [hz]; exact Finset.sum_eq_zero fun α _ ↦ by rw [h α, TensorProduct.tmul_zero]

/-- The Cayley–Hamilton two-sided ideal `CH(D) ≤ R`, generated by all monomial coefficients of
`D.charpolyEval (MvPolynomial (Fin n) A) (∑ i, X_i ⊗ₜ r_i)`. -/
def chIdeal (D : DeterminantLaw A R d) : TwoSidedIdeal R := TwoSidedIdeal.span
    { c : R | ∃ (n : ℕ) (r : Fin n → R) (α : Fin n →₀ ℕ), c = mvCoeff (A := A) n α
          (D.charpolyEval (MvPolynomial (Fin n) A) (∑ i : Fin n, MvPolynomial.X i ⊗ₜ[A] r i)) }

theorem chIdeal_eq_bot_iff (D : DeterminantLaw A R d) : D.chIdeal = ⊥ ↔ D.IsCayleyHamilton := by
  refine ⟨fun hbot S _ _ x ↦ ?_, fun hCH ↦ ?_⟩
  · rcases exists_mvPoly_lift x with ⟨n, t, φ, hx₀⟩
    have hz0 : D.charpolyEval (MvPolynomial (Fin n) A)
        (∑ i : Fin n, MvPolynomial.X i ⊗ₜ[A] t i) = 0 :=
      eq_zero_of_mvCoeff_eq_zero fun α ↦ (TwoSidedIdeal.mem_bot _).mp <|
        hbot ▸ TwoSidedIdeal.subset_span ⟨n, t, α, rfl⟩
    rw [← hx₀, ← rTensor_charpolyEval D φ _, hz0, map_zero]
  · rw [eq_bot_iff, chIdeal, TwoSidedIdeal.span_le]; rintro c ⟨n, r, α, rfl⟩
    change _ ∈ (⊥ : TwoSidedIdeal R)
    rw [TwoSidedIdeal.mem_bot, hCH (MvPolynomial (Fin n) A), map_zero]

/-! #### Characteristic-free Proof of `chIdeal_le_kerIdeal` -/
private lemma poly_sub_aeval_factor (r : R) (p : Polynomial A) :
    ∃ Q : Polynomial A ⊗[A] R, (Polynomial.X ⊗ₜ[A] (1 : R) - (1 : Polynomial A) ⊗ₜ[A] r) * Q =
        p ⊗ₜ[A] (1 : R) - (1 : Polynomial A) ⊗ₜ[A] aeval r p := by
  induction p using Polynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    rcases h₁ with ⟨Q₁, hQ₁⟩; rcases h₂ with ⟨Q₂, hQ₂⟩
    exact ⟨Q₁ + Q₂, by
      rw [mul_add, hQ₁, hQ₂, TensorProduct.add_tmul, map_add, TensorProduct.tmul_add]; abel⟩
  | monomial n a =>
    have hpow : ∀ m : ℕ, ∃ Q : Polynomial A ⊗[A] R,
        (Polynomial.X ⊗ₜ[A] (1 : R) - (1 : Polynomial A) ⊗ₜ[A] r) * Q =
          ((Polynomial.X : Polynomial A) ^ m) ⊗ₜ[A] (1 : R) - (1 : Polynomial A) ⊗ₜ[A] (r ^ m) := by
      intro m; induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        rcases ih with ⟨Q, hQ⟩
        refine ⟨((Polynomial.X : Polynomial A) ^ m) ⊗ₜ[A] (1 : R) +
            Q * ((1 : Polynomial A) ⊗ₜ[A] r), ?_⟩
        rw [mul_add, ← mul_assoc, hQ, sub_mul, sub_mul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, pow_succ', pow_succ]
        simp only [one_mul, mul_one]; abel
    rcases hpow n with ⟨Q, hQ⟩
    refine ⟨a • Q, ?_⟩
    rw [mul_smul_comm, hQ, smul_sub, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul,
      aeval_monomial, ← C_mul_X_pow_eq_monomial, Algebra.smul_def, Algebra.smul_def]; rfl
private lemma eq_zero_of_monic_dvd_of_coeff_eq_zero {S : Type*} [CommRing S] {d : ℕ}
    {P f : Polynomial S} (hPd : P.coeff d = 1) (hPgt : ∀ n, d < n → P.coeff n = 0)
    (hdvd : P ∣ f) (hf : ∀ j, d ≤ j → f.coeff j = 0) : f = 0 := by
  rcases hdvd with ⟨g, rfl⟩
  by_cases hg : g = 0
  · rw [hg, mul_zero]
  · exfalso; let m := g.natDegree
    have hmul : (P * g).coeff (d + m) = g.coeff m := by
      rw [coeff_mul, Finset.sum_eq_single (d, m)]
      · rw [hPd, one_mul]
      · rintro ⟨i, j⟩ hp hne
        have hp_sum : i + j = d + m := Finset.mem_antidiagonal.mp hp
        by_cases h1 : d < i
        · rw [hPgt i h1, zero_mul]
        · have h2 : m < j := by simp only [ne_eq, Prod.mk.injEq] at hne; omega
          rw [coeff_eq_zero_of_natDegree_lt h2, mul_zero]
      · exact fun hnot ↦ absurd ((Finset.mem_antidiagonal (n := d + m) (a := (d, m))).mpr rfl) hnot
    have h0 := hf (d + m) (Nat.le_add_right d m)
    rw [hmul] at h0; exact Polynomial.leadingCoeff_ne_zero.mpr hg h0

/-- For every element `r : R`, evaluating `D.charpoly r` at `r` lands in `D.kerIdeal`. -/
theorem charpoly_aeval_mem_kerIdeal (D : DeterminantLaw A R d) (r : R) :
    aeval r (D.charpoly r) ∈ D.kerIdeal := by
  let u : R := aeval r (D.charpoly r)
  have hneg_inv : ∀ (S : Type u) [CommRing S] [Algebra A S] (y : S ⊗[A] R),
      D.eval S ((1 : S) ⊗ₜ[A] (-u) + y) = D.eval S y := fun S _ _ y ↦ by
    let PX := Polynomial S; let PXY := Polynomial PX
    let P_S : PX := (D.charpoly r).map (algebraMap A S)
    let I : Ideal PX := Ideal.span {P_S}; let B := PX ⧸ I
    let q : PX →ₐ[A] B := (Ideal.Quotient.mkₐ S I).restrictScalars A
    let qY : PXY →ₐ[A] Polynomial B := mapAlgHom q
    let iS : S →ₐ[A] PXY :=
      ((Algebra.ofId PX PXY).restrictScalars A).comp ((Algebra.ofId S PX).restrictScalars A)
    let iX : Polynomial A →ₐ[A] PXY :=
      ((Algebra.ofId PX PXY).restrictScalars A).comp (mapAlgHom (Algebra.ofId A S))
    let Xsubr : PXY ⊗[A] R := (C (Polynomial.X : PX)) ⊗ₜ[A] (1 : R) - (1 : PXY) ⊗ₜ[A] r
    let yP := iS.toLinearMap.rTensor R y
    let F : PXY := D.eval PXY ((1 : PXY) ⊗ₜ[A] (-u) + (Polynomial.X : PXY) • (Xsubr * yP))
    have hFdvd : ∀ k : ℕ, P_S ∣ F.coeff k := by
      rcases poly_sub_aeval_factor r (D.charpoly r) with ⟨Q, hQ⟩
      have hiX_a : ∀ p : Polynomial A, iX p = C (p.map (algebraMap A S)) := fun _ ↦ rfl
      have hiX_X : iX.toLinearMap.rTensor R
          (Polynomial.X ⊗ₜ[A] (1 : R) - (1 : Polynomial A) ⊗ₜ[A] r) = Xsubr := by
        rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
          AlgHom.toLinearMap_apply, map_one, hiX_a, Polynomial.map_X]
      have hprod : Xsubr * (iX.toLinearMap.rTensor R Q + (Polynomial.X : PXY) • yP) =
          (C P_S : PXY) ⊗ₜ[A] (1 : R) +
            ((1 : PXY) ⊗ₜ[A] (-u) + (Polynomial.X : PXY) • (Xsubr * yP)) := by
        rw [mul_add, show Xsubr * iX.toLinearMap.rTensor R Q =
          (C P_S : PXY) ⊗ₜ[A] (1 : R) - (1 : PXY) ⊗ₜ[A] u by
          rw [← hiX_X, ← rTensor_algHom_mul, hQ, map_sub, LinearMap.rTensor_tmul,
            LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one,
            hiX_a], mul_smul_comm, TensorProduct.tmul_neg]; abel
      have hqP : qY (C P_S) = 0 := by
        rw [show qY (C P_S) = C (q P_S) from Polynomial.map_C _,
          show q P_S = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
      have hqF : qY F = 0 := by
        have h1 : qY (D.eval PXY (Xsubr * (iX.toLinearMap.rTensor R Q +
            (Polynomial.X : PXY) • yP))) = 0 := by
          rw [eval_mul, show D.eval PXY Xsubr = C P_S by
            rw [← hiX_X, ← D.eval_isCompat iX, ← charpoly_def, hiX_a], map_mul, hqP, zero_mul]
        have hcompat := D.eval_isCompat (S := PXY) (T := Polynomial B) qY
        rwa [hprod, hcompat, map_add, show qY.toLinearMap.rTensor R ((C P_S : PXY) ⊗ₜ[A] (1 : R)) =
          0 by rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hqP, TensorProduct.zero_tmul],
          zero_add, ← hcompat] at h1
      intro k; have hck := congrArg (fun p : Polynomial B ↦ p.coeff k) hqF
      change (F.map q.toRingHom).coeff k = 0 at hck; rw [coeff_map] at hck
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hck)
    let v : Fin 3 → S ⊗[A] R := ![(1 : S) ⊗ₜ[A] (-u), y, -(((1 : S) ⊗ₜ[A] r) * y)]
    let G : MvPolynomial (Fin 3) S := (D.baseChange S).eval (MvPolynomial (Fin 3) S)
      (∑ j : Fin 3, (MvPolynomial.X j : MvPolynomial (Fin 3) S) ⊗ₜ[S] v j)
    let c := PolynomialLaw.coeff S S v (D.baseChange S).toPolynomialLaw
    have hG : G = c.sum fun m a ↦ MvPolynomial.monomial m a := by
      dsimp only [G, c]; rw [eval_def, PolynomialLaw.toFun_sum_X_tmul, map_finsuppSum]
      exact Finsupp.sum_congr fun _ _ ↦ by
        simp [MvPolynomial.monomial_eq, Algebra.smul_def, mul_comm]
    have hdeg_c : ∀ m ∈ c.support, m 0 + m 1 + m 2 = d := fun m hm ↦ by
      by_contra hne; exact (Finsupp.mem_support_iff.mp hm)
        ((D.baseChange S).isHomogeneous.coeff_eq_zero v
        (by simpa [Fin.sum_univ_three, add_assoc] using hne))
    let evXY : MvPolynomial (Fin 3) S →ₐ[S] PXY :=
      MvPolynomial.aeval ![1, (Polynomial.X : PXY) * C (Polynomial.X : PX), (Polynomial.X : PXY)]
    have hevXY_G : evXY G = F := by
      have htmul_iS : ∀ (p : PXY) (w : S ⊗[A] R),
          cancelBaseChange A S PXY PXY R (p ⊗ₜ[S] w) = p • iS.toLinearMap.rTensor R w :=
        fun p w ↦ by
          induction w using TensorProduct.inductionOn with
          | tmul _ _ =>
            simp only [cancelBaseChange_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
              Algebra.smul_def, IsScalarTower.algebraMap_apply S PX PXY, iS, AlgHom.comp_apply,
              AlgHom.coe_restrictScalars', Algebra.ofId_apply]
            rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
              one_mul, mul_comm]; rfl
          | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, smul_add, h₁, h₂]
      dsimp only [G, F]; rw [(D.baseChange S).eval_isCompat evXY, eval_baseChange]; congr 1
      rw [Fin.sum_univ_three, map_add, map_add, map_add, map_add]
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, evXY, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, v, htmul_iS, _root_.one_smul, map_one]
      rw [show iS.toLinearMap.rTensor R (-(((1 : S) ⊗ₜ[A] r) * y)) = -(((1 : PXY) ⊗ₜ[A] r) * yP)
        by rw [map_neg, rTensor_algHom_mul]; simp [iS, yP], add_assoc]; congr 1
      rw [show Xsubr * yP = (C (Polynomial.X : PX)) • yP + -(((1 : PXY) ⊗ₜ[A] r) * yP) by
        dsimp only [Xsubr]; rw [sub_eq_add_neg, add_mul,
          show (-(1 : PXY) ⊗ₜ[A] r) * yP = -(((1 : PXY) ⊗ₜ[A] r) * yP) from neg_mul _ _]
        congr 1; rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]; rfl,
        smul_add, ← mul_smul]
    have hF_coeff : ∀ k j : ℕ, (F.coeff k).coeff j =
        ∑ m ∈ c.support, if k = m 1 + m 2 then (if j = m 1 then c m else 0) else 0 := fun k j ↦ by
      rw [← hevXY_G, hG, map_finsuppSum, Finsupp.sum,
        show ((∑ m ∈ c.support, evXY (MvPolynomial.monomial m (c m))).coeff k).coeff j =
          ∑ m ∈ c.support, ((evXY (MvPolynomial.monomial m (c m))).coeff k).coeff j from
          (congrArg (fun p : PX ↦ p.coeff j) (map_sum (lcoeff PX k) _ c.support)).trans
            (map_sum (lcoeff S j) _ c.support)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show evXY (MvPolynomial.monomial m (c m)) =
          C (C (c m) * (Polynomial.X : PX) ^ m 1) * (Polynomial.X : PXY) ^ (m 1 + m 2) by
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, one_pow, one_mul, mul_pow, ← map_pow]
        rw [show algebraMap S PXY (c m) = C (C (c m)) from rfl, map_mul, pow_add]; ring,
        coeff_C_mul_X_pow]
      by_cases hkm : k = m 1 + m 2 <;> simp [hkm]
    have hcoeff_c_zero : ∀ k < d, c (Finsupp.equivFunOnFinite.symm ![d - k, k, 0]) = 0 :=
      fun k hk ↦ by
      have hFk0 : F.coeff k = 0 := eq_zero_of_monic_dvd_of_coeff_eq_zero
        (by rw [coeff_map, D.coeff_charpoly_self, map_one])
        (fun n hn ↦ by rw [coeff_map, D.coeff_charpoly_eq_zero_of_lt r hn, map_zero])
        (hFdvd k) (fun j hj ↦ by
          rw [hF_coeff k j]
          exact Finset.sum_eq_zero fun m _ ↦ by
            split_ifs with hkm hjm <;> first | omega | rfl)
      have hkk : (F.coeff k).coeff k = 0 := by rw [hFk0]; simp
      rw [hF_coeff k k] at hkk
      let m₀ : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![d - k, k, 0]
      by_cases hm₀ : m₀ ∈ c.support
      · rw [Finset.sum_eq_single m₀] at hkk
        · simpa [show m₀ 1 = k from rfl, show m₀ 2 = 0 from rfl] using hkk
        · intro m hm hne; split_ifs with hkm hjm
          · exfalso; apply hne; have hd := hdeg_c m hm
            ext i; fin_cases i <;> [ (change m 0 = d - k; omega); exact hjm.symm;
              (change m 2 = 0; omega) ]
          · rfl
          · rfl
        · exact fun hnot ↦ absurd hm₀ hnot
      · exact Finsupp.notMem_support_iff.mp hm₀
    have hev_G : ∀ a : S, (MvPolynomial.aeval ![a, (1 : S), 0] : MvPolynomial (Fin 3) S →ₐ[S] S) G =
        D.eval S (a • ((1 : S) ⊗ₜ[A] (-u)) + y) := fun a ↦ by
      have hcb1 : ∀ w : S ⊗[A] R, cancelBaseChange A S S S R ((1 : S) ⊗ₜ[S] w) = w := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul _ _ => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
      dsimp only [G]; rw [(D.baseChange S).eval_isCompat (MvPolynomial.aeval ![a, 1, 0]),
        eval_baseChange]; congr 1
      rw [Fin.sum_univ_three, map_add, map_add, map_add, map_add]
      simp [v, hcb1, show cancelBaseChange A S S S R (a ⊗ₜ[S] ((1 : S) ⊗ₜ[A] (-u))) =
        a • ((1 : S) ⊗ₜ[A] (-u)) by simp [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul]]
    have h1 := hev_G 1; have h0 := hev_G 0
    rw [_root_.one_smul] at h1; rw [_root_.zero_smul, zero_add] at h0
    rw [← h1, ← h0, hG, map_finsuppSum, map_finsuppSum, Finsupp.sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, one_mul, mul_one, Algebra.algebraMap_self,
      RingHom.id_apply]
    by_cases hm2 : m 2 = 0
    · rw [hm2, pow_zero, mul_one, mul_one]
      by_cases hm0 : m 0 = 0
      · rw [hm0, pow_zero, mul_one]
      · rw [zero_pow hm0, mul_zero]; have hd := hdeg_c m hm
        have hm_eq : m = Finsupp.equivFunOnFinite.symm ![d - m 1, m 1, 0] := by
          ext i; fin_cases i <;> [ (change m 0 = d - m 1; omega); rfl; exact hm2 ]
        rw [hm_eq, hcoeff_c_zero (m 1) (by omega)]
    · rw [zero_pow hm2, mul_zero, mul_zero, mul_zero]
  rw [mem_kerIdeal_iff]; intro S _ _ x; have h := hneg_inv S (x + (1 : S) ⊗ₜ[A] u)
  rw [← add_assoc, add_comm ((1 : S) ⊗ₜ[A] (-u)), add_assoc, ← TensorProduct.tmul_add,
    neg_add_cancel, TensorProduct.tmul_zero, add_zero] at h; exact h.symm
private lemma kerIdeal_baseChange_rTensor (D : DeterminantLaw A R d) {B : Type w} [CommRing B]
    [Algebra A B] {C : Type*} [CommRing C] [Algebra A C] (φ : B →ₐ[A] C) {w : B ⊗[A] R}
    (hw : w ∈ (D.baseChange B).kerIdeal) :
    φ.toLinearMap.rTensor R w ∈ (D.baseChange C).kerIdeal := by
  rw [mem_kerIdeal_iff]; intro S _ _ x
  let _ : Algebra A S := Algebra.compHom S (algebraMap A C)
  let _ : IsScalarTower A C S := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra B S := Algebra.compHom S ((algebraMap C S).comp φ.toRingHom)
  let _ : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq'
    (by ext a; exact (congrArg (algebraMap C S) (φ.commutes a)).symm)
  rw [eval_baseChange, eval_baseChange, map_add]
  have h1 : ∀ z : B ⊗[A] R, cancelBaseChange A C S S R ((1 : S) ⊗ₜ[C] (φ.toLinearMap.rTensor R z)) =
      cancelBaseChange A B S S R ((1 : S) ⊗ₜ[B] z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, cancelBaseChange_tmul,
        Algebra.smul_def, mul_one]; rfl
    | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
  have h2 := (D.baseChange B).eval_add_one_tmul_of_mem_kerIdeal hw S
    ((cancelBaseChange A B S S R).symm (cancelBaseChange A C S S R x))
  rw [eval_baseChange, eval_baseChange, map_add, LinearEquiv.apply_symm_apply] at h2; rwa [h1 w]
private lemma kerIdeal_baseChange_lid_rTensor (D : DeterminantLaw A R d) {B : Type w} [CommRing B]
    [Algebra A B] (φ : B →ₐ[A] A) {w : B ⊗[A] R} (hw : w ∈ (D.baseChange B).kerIdeal) :
    TensorProduct.lid A R (φ.toLinearMap.rTensor R w) ∈ D.kerIdeal := by
  have hA := kerIdeal_baseChange_rTensor D φ hw
  rw [mem_kerIdeal_iff]; intro S _ _ x
  have h1 := (D.baseChange A).eval_add_one_tmul_of_mem_kerIdeal hA S
    ((cancelBaseChange A A S S R).symm x)
  rw [eval_baseChange, eval_baseChange, map_add, LinearEquiv.apply_symm_apply] at h1
  have h2 : ∀ z : A ⊗[A] R, cancelBaseChange A A S S R ((1 : S) ⊗ₜ[A] z) =
      (1 : S) ⊗ₜ[A] (TensorProduct.lid A R z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [cancelBaseChange_tmul, TensorProduct.lid_tmul, Algebra.smul_def, mul_one]
      rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one]
    | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
  rwa [h2] at h1
private lemma kerIdeal_baseChange_poly_cancel (D : DeterminantLaw A R d) {v : Polynomial A ⊗[A] R}
    (hv : (Polynomial.X : Polynomial A) • v ∈ (D.baseChange (Polynomial A)).kerIdeal) :
    v ∈ (D.baseChange (Polynomial A)).kerIdeal := by
  rw [mem_kerIdeal_iff]; intro T _ _ x
  let _ : Algebra A T := Algebra.compHom T (algebraMap A (Polynomial A))
  let _ : IsScalarTower A (Polynomial A) T := IsScalarTower.of_algebraMap_eq' rfl
  let x' := cancelBaseChange A (Polynomial A) T T R x
  let aT : Polynomial A →ₐ[A] T :=
    { algebraMap (Polynomial A) T with
      commutes' := fun a ↦ (IsScalarTower.algebraMap_apply A (Polynomial A) T a).symm }
  have hvT : ∀ z : Polynomial A ⊗[A] R,
      cancelBaseChange A (Polynomial A) T T R ((1 : T) ⊗ₜ[Polynomial A] z) =
        aT.toLinearMap.rTensor R z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [aT, Algebra.smul_def]
    | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
  rw [eval_baseChange, eval_baseChange, map_add, hvT v]
  let ψ : Polynomial A →ₐ[A] Polynomial T := mapAlgHom (Algebra.ofId A T)
  have hmemY : (Polynomial.X : Polynomial T) • (ψ.toLinearMap.rTensor R v) ∈
      (D.baseChange (Polynomial T)).kerIdeal := by
    rw [show (Polynomial.X : Polynomial T) • (ψ.toLinearMap.rTensor R v) =
      ψ.toLinearMap.rTensor R ((Polynomial.X : Polynomial A) • v) by
      rw [rTensor_algHom_smul, show ψ Polynomial.X = Polynomial.X from Polynomial.map_X _]]
    exact kerIdeal_baseChange_rTensor D ψ hv
  let iC : T →ₐ[A] Polynomial T := (Algebra.ofId T (Polynomial T)).restrictScalars A
  let xY := iC.toLinearMap.rTensor R x'
  have hYmul := (D.baseChange (Polynomial T)).eval_add_one_tmul_of_mem_kerIdeal hmemY (Polynomial T)
    ((cancelBaseChange A (Polynomial T) (Polynomial T) (Polynomial T) R).symm
      ((Polynomial.X : Polynomial T) • xY))
  have hcb_id : ∀ z : Polynomial T ⊗[A] R, cancelBaseChange A (Polynomial T) (Polynomial T)
      (Polynomial T) R ((1 : Polynomial T) ⊗ₜ[Polynomial T] z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
  rw [eval_baseChange, eval_baseChange, map_add, LinearEquiv.apply_symm_apply, hcb_id,
    ← smul_add, eval_smul, eval_smul] at hYmul
  have hpoly_eq : D.eval (Polynomial T) (xY + ψ.toLinearMap.rTensor R v) =
      D.eval (Polynomial T) xY := by
    ext k; have hc := congrArg (fun p : Polynomial T ↦ p.coeff (k + d)) hYmul
    rw [coeff_X_pow_mul', coeff_X_pow_mul'] at hc; simpa [Nat.le_add_left] using hc
  let ev : Polynomial T →ₐ[A] T := (aeval (aT Polynomial.X)).restrictScalars A
  have hev := congrArg ev hpoly_eq; rw [D.eval_isCompat ev, D.eval_isCompat ev, map_add] at hev
  have hev_x : ∀ z, ev.toLinearMap.rTensor R (iC.toLinearMap.rTensor R z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [iC, ev] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  have hev_v : ∀ z, ev.toLinearMap.rTensor R (ψ.toLinearMap.rTensor R z) =
      aT.toLinearMap.rTensor R z := by
    have hcomp : ev.comp ψ = aT := Polynomial.algHom_ext <| by
      change ev (ψ Polynomial.X) = aT Polynomial.X
      rw [show ψ Polynomial.X = Polynomial.X from Polynomial.map_X _]; simp [ev]
    intro z; induction z using TensorProduct.inductionOn with
    | tmul p r => simpa using congrArg (· ⊗ₜ[A] r) (AlgHom.congr_fun hcomp p)
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  rwa [hev_x x', hev_v v] at hev
private lemma kerIdeal_baseChange_poly_sum_coeff (D : DeterminantLaw A R d) :
    ∀ (M : ℕ) (f : ℕ → R), (∑ j ∈ Finset.range M, ((Polynomial.X : Polynomial A) ^ j) ⊗ₜ[A] f j) ∈
        (D.baseChange (Polynomial A)).kerIdeal → ∀ j < M, f j ∈ D.kerIdeal
  | 0, _, _, _, hj => by omega
  | M + 1, f, hf, j, hj => by
    have hf0 : f 0 ∈ D.kerIdeal := by
      have h0 := kerIdeal_baseChange_lid_rTensor D (aeval (0 : A)) hf
      rwa [show TensorProduct.lid A R ((aeval (0 : A)).toLinearMap.rTensor R
          (∑ j ∈ Finset.range (M + 1), ((Polynomial.X : Polynomial A) ^ j) ⊗ₜ[A] f j)) = f 0 by
        rw [map_sum, map_sum, Finset.sum_range_succ']
        simp only [pow_zero, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one,
          TensorProduct.lid_tmul, _root_.one_smul, map_pow, aeval_X, zero_pow (Nat.succ_ne_zero _),
          TensorProduct.zero_tmul, map_zero, Finset.sum_const_zero, zero_add]] at h0
    have hsub : (Polynomial.X : Polynomial A) •
        (∑ j ∈ Finset.range M, ((Polynomial.X : Polynomial A) ^ j) ⊗ₜ[A] f (j + 1)) ∈
        (D.baseChange (Polynomial A)).kerIdeal := by
      have hf0' : (1 : Polynomial A) ⊗ₜ[A] f 0 ∈ (D.baseChange (Polynomial A)).kerIdeal := by
        rw [mem_kerIdeal_iff]; intro S _ _ x
        let _ : Algebra A S := Algebra.compHom S (algebraMap A (Polynomial A))
        let _ : IsScalarTower A (Polynomial A) S := IsScalarTower.of_algebraMap_eq' rfl
        rw [eval_baseChange, eval_baseChange, map_add, show cancelBaseChange A (Polynomial A) S S R
            ((1 : S) ⊗ₜ[Polynomial A] ((1 : Polynomial A) ⊗ₜ[A] f 0)) = (1 : S) ⊗ₜ[A] f 0 by simp]
        exact D.eval_add_one_tmul_of_mem_kerIdeal hf0 S _
      have hdiff := (D.baseChange (Polynomial A)).kerIdeal.sub_mem hf hf0'
      rwa [show ∑ j ∈ Finset.range (M + 1), ((Polynomial.X : Polynomial A) ^ j) ⊗ₜ[A] f j =
          (1 : Polynomial A) ⊗ₜ[A] f 0 + (Polynomial.X : Polynomial A) •
            (∑ j ∈ Finset.range M, ((Polynomial.X : Polynomial A) ^ j) ⊗ₜ[A] f (j + 1)) by
        rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.smul_sum]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by rw [TensorProduct.smul_tmul', smul_eq_mul,
          pow_succ'], add_sub_cancel_left] at hdiff
    rcases j with _ | j
    · exact hf0
    · exact kerIdeal_baseChange_poly_sum_coeff D M (fun i ↦ f (i + 1))
        (kerIdeal_baseChange_poly_cancel D hsub) j (Nat.succ_lt_succ_iff.mp hj)
private lemma baseB_injective {B : ℕ} :
    ∀ {n : ℕ} {f g : Fin n → ℕ}, (∀ i, f i < B) → (∀ i, g i < B) →
      (∑ i : Fin n, f i * B ^ i.1) = (∑ i : Fin n, g i * B ^ i.1) → f = g
  | 0, _, _, _, _, _ => Subsingleton.elim _ _
  | n + 1, f, g, hf, hg, hsum => by
    have hpull : ∀ h : Fin n → ℕ, ∑ i : Fin n, h i * B ^ (i.1 + 1) =
        B * ∑ i : Fin n, h i * B ^ i.1 := fun h ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, hpull] at hsum
    have h0 : f 0 = g 0 := by
      have hmod := congrArg (· % B) hsum
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0),
        Nat.mod_eq_of_lt (hg 0)] at hmod
    have htail : (∑ i : Fin n, f i.succ * B ^ i.1) = ∑ i : Fin n, g i.succ * B ^ i.1 := by
      have hdiv := congrArg (· / B) hsum
      have hBpos : 0 < B := Nat.pos_of_ne_zero (by have := hf 0; omega)
      rwa [Nat.add_mul_div_left _ _ hBpos, Nat.add_mul_div_left _ _ hBpos,
        Nat.div_eq_of_lt (hf 0), Nat.div_eq_of_lt (hg 0), zero_add, zero_add] at hdiv
    have hsucc := baseB_injective (fun i ↦ hf i.succ) (fun i ↦ hg i.succ) htail
    ext i; exact Fin.cases h0 (fun j ↦ congrFun hsucc j) i
private lemma kerIdeal_baseChange_mvPoly_coeff (D : DeterminantLaw A R d) (n : ℕ)
    {z : MvPolynomial (Fin n) A ⊗[A] R}
    (hz : z ∈ (D.baseChange (MvPolynomial (Fin n) A)).kerIdeal) (α : Fin n →₀ ℕ) :
    mvCoeff (A := A) n α z ∈ D.kerIdeal := by
  classical
  rcases exists_finset_sum_monomial_tmul_mvCoeff n z with ⟨s, hs, hzeq⟩
  by_cases hα : α ∈ s
  · let B : ℕ := 1 + s.sup fun β ↦ Finset.univ.sup fun i : Fin n ↦ β i
    have hlt : ∀ β ∈ s, ∀ i : Fin n, β i < B := fun β hβ i ↦ by
      have h1 := Finset.le_sup (f := fun j : Fin n ↦ β j) (Finset.mem_univ i)
      have h2 := Finset.le_sup (f := fun γ ↦ Finset.univ.sup fun j : Fin n ↦ γ j) hβ; omega
    let w : (Fin n →₀ ℕ) → ℕ := fun β ↦ ∑ i : Fin n, β i * B ^ i.1
    let φ : MvPolynomial (Fin n) A →ₐ[A] Polynomial A :=
      MvPolynomial.aeval fun i : Fin n ↦ (Polynomial.X : Polynomial A) ^ (B ^ i.1)
    have hφ_mon : ∀ β, φ (MvPolynomial.monomial β (1 : A)) = (Polynomial.X : Polynomial A) ^ w β :=
      fun β ↦ by
        rw [MvPolynomial.aeval_monomial, map_one, one_mul,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        simp only [← pow_mul, mul_comm (B ^ _), Finset.prod_pow_eq_pow_sum, w]
    let M : ℕ := s.sup w + 1
    let f : ℕ → R := fun j ↦ ∑ β ∈ s, if w β = j then mvCoeff (A := A) n β z else 0
    have hφz : φ.toLinearMap.rTensor R z =
        ∑ j ∈ Finset.range M, ((Polynomial.X : Polynomial A) ^ j) ⊗ₜ[A] f j := by
      conv_lhs => rw [hzeq]
      rw [map_sum]
      calc ∑ β ∈ s, φ.toLinearMap.rTensor R
              (MvPolynomial.monomial β (1 : A) ⊗ₜ[A] mvCoeff (A := A) n β z)
          = ∑ β ∈ s, ∑ j ∈ Finset.range M,
              if w β = j then ((Polynomial.X : Polynomial A) ^ j) ⊗ₜ[A] mvCoeff (A := A) n β z
              else 0 := Finset.sum_congr rfl fun β hβ ↦ by
            have hmem : w β ∈ Finset.range M :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := w) hβ))
            rw [Finset.sum_ite_eq]; simp [hmem, hφ_mon β]
        _ = ∑ j ∈ Finset.range M, ((Polynomial.X : Polynomial A) ^ j) ⊗ₜ[A] f j := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
              rw [TensorProduct.tmul_sum]
              exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> simp
    have hmem := kerIdeal_baseChange_poly_sum_coeff D M f (hφz ▸ kerIdeal_baseChange_rTensor D φ hz)
      (w α) (Nat.lt_succ_of_le (Finset.le_sup (f := w) hα))
    rwa [show f (w α) = mvCoeff (A := A) n α z by
      dsimp only [f]; rw [Finset.sum_eq_single α]
      · simp
      · intro β hβ hne
        have hwne : w β ≠ w α := fun hw ↦ hne (by
          ext i; exact congrFun (baseB_injective (hlt β hβ) (hlt α hα) hw) i)
        simp [hwne]
      · exact fun hnot ↦ absurd hα hnot] at hmem
  · rw [hs α hα]; exact D.kerIdeal.zero_mem

/-- Characteristic-free inclusion `CH(D) ≤ ker(D)` for every determinant law `D` of arbitrary
degree `d`. -/
theorem chIdeal_le_kerIdeal (D : DeterminantLaw A R d) : D.chIdeal ≤ D.kerIdeal := by
  rw [chIdeal, TwoSidedIdeal.span_le]; rintro c ⟨n, r, α, rfl⟩
  let P := MvPolynomial (Fin n) A
  exact kerIdeal_baseChange_mvPoly_coeff D n
    (charpoly_aeval_mem_kerIdeal (D.baseChange P) (∑ i : Fin n, (MvPolynomial.X i : P) ⊗ₜ[A] r i)) α

/-! ### Part 3: Universal Cayley–Hamilton Quotient and Base-Change Invariance -/

/-- The canonical Cayley–Hamilton quotient determinant law on `R ⧸ D.chIdeal`. -/
def chQuotientDetLaw (D : DeterminantLaw A R d) : DeterminantLaw A (R ⧸ D.chIdeal) d :=
  D.descendQuotient D.chIdeal D.chIdeal_le_kerIdeal

@[simp]
theorem compAlgHom_chQuotientDetLaw (D : DeterminantLaw A R d) :
    D.chQuotientDetLaw.compAlgHom (quotientMkₐ A D.chIdeal) = D :=
  D.compAlgHom_descendQuotient D.chIdeal D.chIdeal_le_kerIdeal

private lemma baseChange_charpolyEval {R' : Type*} [Ring R'] [Algebra A R']
    (D' : DeterminantLaw A R' d) (f : R →ₐ[A] R') (S : Type*) [CommRing S] [Algebra A S]
    (x : S ⊗[A] R) :
    f.toLinearMap.baseChange S ((D'.compAlgHom f).charpolyEval S x) =
      D'.charpolyEval S (f.toLinearMap.baseChange S x) := by
  rw [charpolyEval_def, charpolyEval_def]
  have hcp : ((D'.compAlgHom f).baseChange S).charpoly x =
      (D'.baseChange S).charpoly (f.toLinearMap.baseChange S x) := by
    rw [charpoly_def, charpoly_def, eval_baseChange, eval_baseChange, eval_compAlgHom]
    congr 1; rw [map_sub, map_sub]
    have hcomm : ∀ z : Polynomial S ⊗[S] (S ⊗[A] R), f.toLinearMap.baseChange (Polynomial S)
          (cancelBaseChange A S (Polynomial S) (Polynomial S) R z) =
        cancelBaseChange A S (Polynomial S) (Polynomial S) R'
          ((f.toLinearMap.baseChange S).lTensor (Polynomial S) z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul _ w =>
        induction w using TensorProduct.inductionOn with
        | tmul _ _ => simp [Algebra.smul_def]
        | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    rw [hcomm, hcomm]; simp [baseChange_algHom_eq_map]
  rw [hcp]
  let φ : S ⊗[A] R →ₐ[S] S ⊗[A] R' := { f.toLinearMap.baseChange S with
      toFun := f.toLinearMap.baseChange S
      map_zero' := map_zero _
      map_one' := by rw [baseChange_algHom_eq_map, map_one]
      map_mul' := fun _ _ ↦ by simp only [baseChange_algHom_eq_map, map_mul]
      commutes' := fun s ↦ by
        change f.toLinearMap.baseChange S (s ⊗ₜ[A] (1 : R)) = s ⊗ₜ[A] (1 : R'); simp }
  change φ (aeval x _) = aeval (φ x) _
  exact (aeval_algHom_apply φ x _).symm

/-- The descended determinant law `D.chQuotientDetLaw` on `R ⧸ D.chIdeal` is Cayley–Hamilton. -/
theorem isCayleyHamilton_chQuotientDetLaw (D : DeterminantLaw A R d) :
    D.chQuotientDetLaw.IsCayleyHamilton := by
  intro S _ _ y
  rcases quotientMk_baseChange_surjective D.chIdeal S y with ⟨x, rfl⟩
  have h0 := baseChange_charpolyEval D.chQuotientDetLaw (quotientMkₐ A D.chIdeal) S x
  rw [compAlgHom_chQuotientDetLaw] at h0; rw [← h0]
  rcases exists_mvPoly_lift x with ⟨n, t, φ, rfl⟩
  let P := MvPolynomial (Fin n) A; let x₀ : P ⊗[A] R := ∑ i : Fin n, MvPolynomial.X i ⊗ₜ[A] t i
  have hcomm : ∀ z : P ⊗[A] R,
      (quotientMkₐ A D.chIdeal).toLinearMap.baseChange S (φ.toLinearMap.rTensor R z) =
        φ.toLinearMap.rTensor (R ⧸ D.chIdeal)
          ((quotientMkₐ A D.chIdeal).toLinearMap.baseChange P z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  rw [← rTensor_charpolyEval D φ x₀, hcomm]
  rcases exists_finset_sum_monomial_tmul_mvCoeff n (D.charpolyEval P x₀) with ⟨s, _, hz⟩
  rw [hz, map_sum, Finset.sum_eq_zero fun α _ ↦ by
    rw [LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply,
      (quotientMkₐ_eq_zero_iff D.chIdeal).mpr (TwoSidedIdeal.subset_span ⟨n, t, α, rfl⟩),
      TensorProduct.tmul_zero], map_zero]

/-- The descended determinant law on `R ⧸ D.kerIdeal` is Cayley–Hamilton. -/
theorem isCayleyHamilton_descendQuotient_kerIdeal (D : DeterminantLaw A R d) :
    (D.descendQuotient D.kerIdeal le_rfl).IsCayleyHamilton := by
  rw [← chIdeal_eq_bot_iff, eq_bot_iff]
  exact le_trans (D.descendQuotient D.kerIdeal le_rfl).chIdeal_le_kerIdeal
    (le_of_eq D.kerIdeal_descendQuotient_kerIdeal)

/-- Universal property of `chIdeal`: any algebra homomorphism pulling back a Cayley–Hamilton
determinant law vanishes on `D.chIdeal`. -/
theorem chIdeal_le_ker_of_isCayleyHamilton {R' : Type*} [Ring R'] [Algebra A R']
    (D : DeterminantLaw A R d) (D' : DeterminantLaw A R' d) (f : R →ₐ[A] R')
    (hf : D'.compAlgHom f = D) (hCH : D'.IsCayleyHamilton) :
    ∀ r ∈ D.chIdeal, f r = 0 := by
  have hle : D.chIdeal ≤ TwoSidedIdeal.ker f.toRingHom := by
    rw [chIdeal, TwoSidedIdeal.span_le]; rintro c ⟨n, r, α, rfl⟩
    change _ ∈ TwoSidedIdeal.ker f.toRingHom; rw [TwoSidedIdeal.mem_ker]
    let P := MvPolynomial (Fin n) A; let x₀ : P ⊗[A] R := ∑ i : Fin n, MvPolynomial.X i ⊗ₜ[A] r i
    have hcomm : ∀ z : P ⊗[A] R,
        f (mvCoeff (A := A) n α z) = mvCoeff (A := A) n α (f.toLinearMap.baseChange P z) :=
      fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul _ _ =>
          rw [LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, mvCoeff_tmul, mvCoeff_tmul,
            map_smul]
        | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    change f (mvCoeff (A := A) n α (D.charpolyEval P x₀)) = 0
    rw [hcomm, ← hf, baseChange_charpolyEval, hCH P, map_zero]
  intro r hr; exact (TwoSidedIdeal.mem_ker f.toRingHom).mp (hle hr)

/-- Universal factorization of a Cayley–Hamilton determinant law homomorphism through
`R ⧸ D.chIdeal`. -/
def chQuotientLift {R' : Type*} [Ring R'] [Algebra A R']
    (D : DeterminantLaw A R d) (D' : DeterminantLaw A R' d) (f : R →ₐ[A] R')
    (hf : D'.compAlgHom f = D) (hCH : D'.IsCayleyHamilton) :
    R ⧸ D.chIdeal →ₐ[A] R' :=
  quotientLiftₐ D.chIdeal f (chIdeal_le_ker_of_isCayleyHamilton D D' f hf hCH)

@[simp]
theorem chQuotientLift_mk {R' : Type*} [Ring R'] [Algebra A R']
    (D : DeterminantLaw A R d) (D' : DeterminantLaw A R' d) (f : R →ₐ[A] R')
    (hf : D'.compAlgHom f = D) (hCH : D'.IsCayleyHamilton) (r : R) :
    chQuotientLift D D' f hf hCH (quotientMkₐ A D.chIdeal r) = f r :=
  quotientLiftₐ_mk D.chIdeal f _ r

theorem compAlgHom_chQuotientLift {R' : Type*} [Ring R'] [Algebra A R']
    (D : DeterminantLaw A R d) (D' : DeterminantLaw A R' d) (f : R →ₐ[A] R')
    (hf : D'.compAlgHom f = D) (hCH : D'.IsCayleyHamilton) :
    D'.compAlgHom (chQuotientLift D D' f hf hCH) = D.chQuotientDetLaw :=
  descendQuotient_unique D D.chIdeal D.chIdeal_le_kerIdeal <| ext_eval fun S _ _ x ↦ by
    rw [eval_compAlgHom, eval_compAlgHom]
    have hcomp : ∀ z, (chQuotientLift D D' f hf hCH).toLinearMap.baseChange S
        ((quotientMkₐ A D.chIdeal).toLinearMap.baseChange S z) = f.toLinearMap.baseChange S z :=
      fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul _ _ => simp [chQuotientLift_mk]
        | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    rw [hcomp, ← eval_compAlgHom, hf]

theorem chQuotientLift_unique {R' : Type*} [Ring R'] [Algebra A R']
    (D : DeterminantLaw A R d) (D' : DeterminantLaw A R' d) (f : R →ₐ[A] R')
    (hf : D'.compAlgHom f = D) (hCH : D'.IsCayleyHamilton)
    {g : R ⧸ D.chIdeal →ₐ[A] R'} (hg : g.comp (quotientMkₐ A D.chIdeal) = f) :
    g = chQuotientLift D D' f hf hCH :=
  quotient_algHom_ext <| by rw [hg, chQuotientLift, quotientLiftₐ_comp_quotientMkₐ]

/-- Base change preserves the Cayley–Hamilton property. -/
theorem IsCayleyHamilton.baseChange {D : DeterminantLaw A R d} (hCH : D.IsCayleyHamilton)
    (B : Type w) [CommRing B] [Algebra A B] :
    (D.baseChange B).IsCayleyHamilton := by
  intro S _ _ z
  let _ : Algebra A S := Algebra.compHom S (algebraMap A B)
  let _ : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq' rfl
  let e := cancelBaseChange A B S S R
  have he_mul : ∀ x y : S ⊗[B] (B ⊗[A] R), e (x * y) = e x * e y := fun x y ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul _ br₁ => induction br₁ using TensorProduct.inductionOn with
      | tmul _ _ => induction y using TensorProduct.inductionOn with
        | tmul _ br₂ => induction br₂ using TensorProduct.inductionOn with
          | tmul _ _ =>
            simp only [e, Algebra.TensorProduct.tmul_mul_tmul,
              cancelBaseChange_tmul, Algebra.smul_def, map_mul]
            congr 1; ring
          | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, mul_add, map_add]; rw [h₁, h₂]
        | add _ _ h₁ h₂ => simp only [mul_add, map_add]; rw [h₁, h₂]
      | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, add_mul, map_add]; rw [h₁, h₂]
    | add _ _ h₁ h₂ => simp only [add_mul, map_add]; rw [h₁, h₂]
  let eAlg : S ⊗[B] (B ⊗[A] R) ≃ₐ[S] S ⊗[A] R := { e with
      map_mul' := he_mul
      commutes' := fun s ↦ by
        change e (s ⊗ₜ[B] ((1 : B) ⊗ₜ[A] (1 : R))) = s ⊗ₜ[A] (1 : R); simp [e] }
  apply eAlg.injective; rw [map_zero, charpolyEval_def, ← aeval_algHom_apply]
  have hcp : ((D.baseChange B).baseChange S).charpoly z = (D.baseChange S).charpoly (eAlg z) := by
    rw [charpoly_def, charpoly_def, eval_baseChange, eval_baseChange, eval_baseChange]
    congr 1; rw [map_sub, map_sub, map_sub]; congr 1
    · change cancelBaseChange A B (Polynomial S) (Polynomial S) R
          (cancelBaseChange B S (Polynomial S) (Polynomial S) (B ⊗[A] R)
            ((Polynomial.X : Polynomial S) ⊗ₜ[S] ((1 : S) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] (1 : R))))) =
        cancelBaseChange A S (Polynomial S) (Polynomial S) R
          ((Polynomial.X : Polynomial S) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] (1 : R)))
      simp
    · induction z using TensorProduct.inductionOn with
      | tmul _ br => induction br using TensorProduct.inductionOn with
        | tmul _ _ =>
          simp [eAlg, e, Algebra.smul_def, IsScalarTower.algebraMap_apply B S (Polynomial S)]
        | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add]; rw [h₁, h₂]
      | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add]; rw [h₁, h₂]
  rw [hcp]; exact hCH.charpolyEval_eq_zero S (eAlg z)

private lemma baseChange_quotientMk_comp_chQuotient (D : DeterminantLaw A R d) (B : Type w)
    [CommRing B] [Algebra A B] :
    (D.chQuotientDetLaw.baseChange B).compAlgHom
        (Algebra.TensorProduct.map (AlgHom.id B B) (quotientMkₐ A D.chIdeal)) = D.baseChange B :=
  ext_eval fun S _ _ z ↦ by
    let _ : Algebra A S := Algebra.compHom S (algebraMap A B)
    let _ : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq' rfl
    rw [eval_compAlgHom, eval_baseChange, eval_baseChange]
    have hcomm : cancelBaseChange A B S S (R ⧸ D.chIdeal) ((Algebra.TensorProduct.map
        (AlgHom.id B B) (quotientMkₐ A D.chIdeal)).toLinearMap.baseChange S z) =
        (quotientMkₐ A D.chIdeal).toLinearMap.baseChange S (cancelBaseChange A B S S R z) := by
      induction z using TensorProduct.inductionOn with
      | tmul _ br => induction br using TensorProduct.inductionOn with
        | tmul _ _ => simp [Algebra.smul_def]
        | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add]; rw [h₁, h₂]
      | add _ _ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
    rw [hcomm, chQuotientDetLaw, eval_descendQuotient_baseChange]
private def chQuotientBaseChangeToFun (D : DeterminantLaw A R d) (B : Type w) [CommRing B]
    [Algebra A B] :
    { e : (B ⊗[A] (R ⧸ D.chIdeal)) ≃ₐ[B] ((B ⊗[A] R) ⧸ (D.baseChange B).chIdeal) //
      ∀ (b : B) (r : R), e (b ⊗ₜ[A] quotientMkₐ A D.chIdeal r) =
        quotientMkₐ B (D.baseChange B).chIdeal (b ⊗ₜ[A] r) } := by
  let Q_B := (B ⊗[A] R) ⧸ (D.baseChange B).chIdeal
  let _ : Algebra A Q_B := Algebra.compHom Q_B (algebraMap A B)
  let _ : IsScalarTower A B Q_B := IsScalarTower.of_algebraMap_eq' rfl
  let qB := quotientMkₐ B (D.baseChange B).chIdeal
  let ιR : R →ₐ[A] Q_B :=
    (qB.restrictScalars A).comp (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := R))
  have hι_vanish : ∀ r ∈ D.chIdeal, ιR r = 0 := by
    have hle : D.chIdeal ≤ TwoSidedIdeal.ker ιR.toRingHom := by
      rw [chIdeal, TwoSidedIdeal.span_le]; rintro c ⟨n, r, α, rfl⟩
      change _ ∈ TwoSidedIdeal.ker ιR.toRingHom; rw [TwoSidedIdeal.mem_ker]
      let PA := MvPolynomial (Fin n) A; let PB := MvPolynomial (Fin n) B
      let x₀ : PA ⊗[A] R := ∑ i : Fin n, (MvPolynomial.X i : PA) ⊗ₜ[A] r i
      let xB : PB ⊗[B] Q_B := ∑ i : Fin n, (MvPolynomial.X i : PB) ⊗ₜ[B] ιR (r i)
      let j : PA →ₐ[A] PB := MvPolynomial.mapAlgHom (Algebra.ofId A B)
      let _ : Algebra A (PB ⊗[B] Q_B) := Algebra.TensorProduct.leftAlgebra
      let incL : PB →ₐ[A] PB ⊗[B] Q_B := Algebra.TensorProduct.includeLeft
      let incR : Q_B →ₐ[A] PB ⊗[B] Q_B :=
        (Algebra.TensorProduct.includeRight (R := B) (A := PB) (B := Q_B)).restrictScalars A
      let φ : PA ⊗[A] R →ₐ[A] PB ⊗[B] Q_B :=
        Algebra.TensorProduct.lift (incL.comp j) (incR.comp ιR) fun p r' ↦ by
          change ((j p) ⊗ₜ[B] (1 : Q_B)) * ((1 : PB) ⊗ₜ[B] ιR r') =
            ((1 : PB) ⊗ₜ[B] ιR r') * ((j p) ⊗ₜ[B] (1 : Q_B))
          simp [Algebra.TensorProduct.tmul_mul_tmul]
      have hφ_tmul : ∀ p r', φ (p ⊗ₜ[A] r') = (j p) ⊗ₜ[B] ιR r' := fun _ _ ↦ by
        simp [φ, incL, incR, Algebra.TensorProduct.tmul_mul_tmul]
      have hφ_x₀ : φ x₀ = xB := by
        simp only [x₀, xB, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [hφ_tmul, show j (MvPolynomial.X i) = MvPolynomial.X i from MvPolynomial.map_X _ _]
      have hcp : ((D.baseChange PA).charpoly x₀).map j.toRingHom =
          (((D.baseChange B).chQuotientDetLaw).baseChange PB).charpoly xB := by
        let jP : Polynomial PA →ₐ[A] Polynomial PB := mapAlgHom j
        change jP ((D.baseChange PA).charpoly x₀) = _
        rw [charpoly_def, charpoly_def, eval_baseChange, eval_baseChange, D.eval_isCompat jP,
          chQuotientDetLaw]
        have hlift_xB : qB.toLinearMap.baseChange (Polynomial PB)
            (cancelBaseChange B PB (Polynomial PB) (Polynomial PB) (B ⊗[A] R)
              ((Polynomial.X : Polynomial PB) ⊗ₜ[PB] (1 : PB ⊗[B] (B ⊗[A] R)) -
                (1 : Polynomial PB) ⊗ₜ[PB]
                  (∑ i : Fin n, (MvPolynomial.X i : PB) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] r i)))) =
            cancelBaseChange B PB (Polynomial PB) (Polynomial PB) Q_B
              ((Polynomial.X : Polynomial PB) ⊗ₜ[PB] (1 : PB ⊗[B] Q_B) -
                (1 : Polynomial PB) ⊗ₜ[PB] xB) := by
          simp only [xB, map_sub, TensorProduct.tmul_sum, map_sum]
          refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun _ _ ↦ by
            simp [ιR, qB, Algebra.smul_def])
          change qB.toLinearMap.baseChange (Polynomial PB)
              (cancelBaseChange B PB (Polynomial PB) (Polynomial PB) (B ⊗[A] R)
                ((Polynomial.X : Polynomial PB) ⊗ₜ[PB] ((1 : PB) ⊗ₜ[B] (1 : B ⊗[A] R)))) =
            cancelBaseChange B PB (Polynomial PB) (Polynomial PB) Q_B
              ((Polynomial.X : Polynomial PB) ⊗ₜ[PB] ((1 : PB) ⊗ₜ[B] (1 : Q_B))); simp
        rw [← hlift_xB, eval_descendQuotient_baseChange, eval_baseChange]; congr 1
        simp only [x₀, map_sub, TensorProduct.tmul_sum, map_sum]
        refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun i _ ↦ ?_)
        · change jP.toLinearMap.rTensor R (cancelBaseChange A PA (Polynomial PA) (Polynomial PA) R
              ((Polynomial.X : Polynomial PA) ⊗ₜ[PA] ((1 : PA) ⊗ₜ[A] (1 : R)))) =
            cancelBaseChange A B (Polynomial PB) (Polynomial PB) R
              (cancelBaseChange B PB (Polynomial PB) (Polynomial PB) (B ⊗[A] R)
                ((Polynomial.X : Polynomial PB) ⊗ₜ[PB]
                  ((1 : PB) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] (1 : R))))); simp [jP]
        · simp only [cancelBaseChange_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
            Algebra.smul_def, mul_one, map_one, one_mul]; congr 1
          rw [show algebraMap PA (Polynomial PA) = C from rfl,
            show algebraMap PB (Polynomial PB) = C from rfl,
            show jP (C (MvPolynomial.X i)) = C (j (MvPolynomial.X i)) from Polynomial.map_C _,
            show j (MvPolynomial.X i) = MvPolynomial.X i from MvPolynomial.map_X _ _]
      have hφ_eval : φ (D.charpolyEval PA x₀) =
          ((D.baseChange B).chQuotientDetLaw).charpolyEval PB xB := by
        rw [charpolyEval_def, charpolyEval_def, ← hcp, ← hφ_x₀]
        induction (D.baseChange PA).charpoly x₀ using Polynomial.induction_on' with
        | add _ _ hp hq => simp [map_add, hp, hq]
        | monomial _ _ =>
          rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial,
            Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
            map_mul, map_pow, hφ_tmul, map_one]; rfl
      have hcoeff_φ : ∀ z : PA ⊗[A] R,
          mvCoeff (A := B) n α (φ z) = ιR (mvCoeff (A := A) n α z) := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul p r' =>
          rw [hφ_tmul, mvCoeff_tmul, mvCoeff_tmul]
          change (MvPolynomial.map (algebraMap A B) p).coeff α • ιR r' = ιR (p.coeff α • r')
          rw [MvPolynomial.coeff_map, map_smul, algebraMap_smul]
        | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      change ιR (mvCoeff (A := A) n α (D.charpolyEval PA x₀)) = 0
      rw [← hcoeff_φ, hφ_eval, isCayleyHamilton_chQuotientDetLaw (D.baseChange B) PB xB, map_zero]
    intro r hr; exact (TwoSidedIdeal.mem_ker ιR.toRingHom).mp (hle hr)
  let toR := quotientLiftₐ D.chIdeal ιR hι_vanish
  let toFun : (B ⊗[A] (R ⧸ D.chIdeal)) →ₐ[B] Q_B :=
    Algebra.TensorProduct.lift (Algebra.ofId B Q_B) toR (fun b y ↦ Algebra.commutes b (toR y))
  have htoFun : ∀ (b : B) (r : R), toFun (b ⊗ₜ[A] quotientMkₐ A D.chIdeal r) = qB (b ⊗ₜ[A] r) :=
    fun b r ↦ by
      have h1 : toFun (b ⊗ₜ[A] quotientMkₐ A D.chIdeal r) =
          algebraMap B Q_B b * qB ((1 : B) ⊗ₜ[A] r) := by
        change Algebra.ofId B Q_B b * toR (quotientMkₐ A D.chIdeal r) = _
        rw [Algebra.ofId_apply, quotientLiftₐ_mk]; rfl
      rw [h1, ← qB.commutes b, ← map_mul, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]; rfl
  let p := Algebra.TensorProduct.map (AlgHom.id B B) (quotientMkₐ A D.chIdeal)
  let invFun : Q_B →ₐ[B] B ⊗[A] (R ⧸ D.chIdeal) :=
    chQuotientLift (D.baseChange B) (D.chQuotientDetLaw.baseChange B) p
      (baseChange_quotientMk_comp_chQuotient D B)
      (isCayleyHamilton_chQuotientDetLaw D |>.baseChange B)
  refine ⟨AlgEquiv.ofAlgHom toFun invFun ?_ ?_, htoFun⟩
  · apply quotient_algHom_ext; apply Algebra.TensorProduct.ext'; intro b r
    simp only [AlgHom.comp_apply, AlgHom.id_apply, invFun, chQuotientLift_mk, p,
      Algebra.TensorProduct.map_tmul]; exact htoFun b r
  · apply Algebra.TensorProduct.ext'; intro b y
    rcases quotientMkₐ_surjective (A := A) D.chIdeal y with ⟨r, rfl⟩
    simp only [AlgHom.comp_apply, AlgHom.id_apply, htoFun b r, invFun, qB, chQuotientLift_mk, p,
      Algebra.TensorProduct.map_tmul]

/-- Base-change invariance of the Cayley–Hamilton quotient:
`B ⊗[A] (R ⧸ D.chIdeal) ≃ₐ[B] (B ⊗[A] R) ⧸ (D.baseChange B).chIdeal`. -/
def chQuotientBaseChangeEquiv (D : DeterminantLaw A R d) (B : Type w) [CommRing B] [Algebra A B] :
    (B ⊗[A] (R ⧸ D.chIdeal)) ≃ₐ[B] ((B ⊗[A] R) ⧸ (D.baseChange B).chIdeal) :=
  (chQuotientBaseChangeToFun D B).1
@[simp]
theorem chQuotientBaseChangeEquiv_tmul (D : DeterminantLaw A R d) (B : Type w) [CommRing B]
    [Algebra A B] (b : B) (r : R) :
    chQuotientBaseChangeEquiv D B (b ⊗ₜ[A] quotientMkₐ A D.chIdeal r) =
      quotientMkₐ B (D.baseChange B).chIdeal (b ⊗ₜ[A] r) := (chQuotientBaseChangeToFun D B).2 b r
@[simp]
theorem chQuotientBaseChangeEquiv_symm_mk_tmul (D : DeterminantLaw A R d) (B : Type w)
    [CommRing B] [Algebra A B] (b : B) (r : R) :
    (chQuotientBaseChangeEquiv D B).symm (quotientMkₐ B (D.baseChange B).chIdeal (b ⊗ₜ[A] r)) =
      b ⊗ₜ[A] quotientMkₐ A D.chIdeal r := by
  rw [← chQuotientBaseChangeEquiv_tmul, AlgEquiv.symm_apply_apply]

/-- The base-change isomorphism `chQuotientBaseChangeEquiv` intertwines the base-changed
Cayley–Hamilton quotient determinant law with that of the base-changed determinant law. -/
theorem compAlgHom_chQuotientBaseChangeEquiv (D : DeterminantLaw A R d) (B : Type w)
    [CommRing B] [Algebra A B] :
    ((D.baseChange B).chQuotientDetLaw).compAlgHom (chQuotientBaseChangeEquiv D B).toAlgHom =
      D.chQuotientDetLaw.baseChange B := by
  let _ : Algebra A ((B ⊗[A] R) ⧸ (D.baseChange B).chIdeal) := Algebra.compHom _ (algebraMap A B)
  let _ : IsScalarTower A B ((B ⊗[A] R) ⧸ (D.baseChange B).chIdeal) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let p := Algebra.TensorProduct.map (AlgHom.id B B) (quotientMkₐ A D.chIdeal)
  have hp_surj : Function.Surjective p := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | tmul b q =>
      rcases quotientMkₐ_surjective (A := A) D.chIdeal q with ⟨r, rfl⟩
      exact ⟨b ⊗ₜ[A] r, by simp [p]⟩
    | add _ _ h₁ h₂ =>
      rcases h₁ with ⟨x₁, rfl⟩; rcases h₂ with ⟨x₂, rfl⟩; exact ⟨x₁ + x₂, map_add _ _ _⟩
  apply ext_eval; intro S _ _ y
  rcases LinearMap.lTensor_surjective S hp_surj y with ⟨x, rfl⟩
  have hcomp : ((chQuotientBaseChangeEquiv D B).toAlgHom).comp p =
      quotientMkₐ B (D.baseChange B).chIdeal :=
    Algebra.TensorProduct.ext' fun b r ↦ chQuotientBaseChangeEquiv_tmul D B b r
  have hbc : ∀ z : S ⊗[B] (B ⊗[A] R),
      (chQuotientBaseChangeEquiv D B).toAlgHom.toLinearMap.baseChange S
        (p.toLinearMap.baseChange S z) =
      (quotientMkₐ B (D.baseChange B).chIdeal).toLinearMap.baseChange S z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul s br => simpa using congrArg (s ⊗ₜ[B] ·) (AlgHom.congr_fun hcomp br)
    | add _ _ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
  rw [eval_compAlgHom]
  change ((D.baseChange B).chQuotientDetLaw).eval S
      ((chQuotientBaseChangeEquiv D B).toAlgHom.toLinearMap.baseChange S
        (p.toLinearMap.baseChange S x)) =
    (D.chQuotientDetLaw.baseChange B).eval S (p.toLinearMap.baseChange S x)
  rw [hbc x, ← eval_compAlgHom, compAlgHom_chQuotientDetLaw, ← eval_compAlgHom,
    baseChange_quotientMk_comp_chQuotient]

/-! ### Part 4: Non-Vacuity Witnesses -/

private lemma charpoly_deg_one (D : DeterminantLaw A R 1) (r : R) :
    D.charpoly r = Polynomial.X - C (D.ground r) := by
  rw [D.charpoly_eq_sum r, Finset.sum_range_succ, Finset.sum_range_one]
  simp [D.extTrace_zero r, sub_eq_add_neg]

/-- The identity degree-`1` determinant law on `A` is Cayley–Hamilton. -/
theorem isCayleyHamilton_ofAlgHom_id : (ofAlgHom (AlgHom.id A A)).IsCayleyHamilton := by
  intro S _ _ x
  have hgr : ((ofAlgHom (AlgHom.id A A)).baseChange S).ground x = TensorProduct.rid A S x := by
    rw [← extTrace_self, ← trace_apply]
    induction x using TensorProduct.inductionOn with
    | tmul s a =>
      rw [TensorProduct.rid_tmul, Algebra.smul_def, mul_comm,
        show s ⊗ₜ[A] a = s • ((1 : S) ⊗ₜ[A] a) by simp [TensorProduct.smul_tmul'], map_smul,
        trace_baseChange_one_tmul, trace_apply, extTrace_self, ground_ofAlgHom,
        AlgHom.id_apply, smul_eq_mul]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  rw [charpolyEval_def, charpoly_deg_one, hgr, map_sub, aeval_X, aeval_C]
  apply (TensorProduct.rid A S).injective; rw [map_sub, map_zero]
  change TensorProduct.rid A S x -
    TensorProduct.rid A S ((TensorProduct.rid A S x) ⊗ₜ[A] (1 : A)) = 0; simp

/-- Concrete non-vacuity witness: `ofAlgHom (AlgHom.id ℤ ℤ)` is Cayley–Hamilton with `chIdeal = ⊥`,
while `ofAlgHom (AlgHom.fst ℤ ℤ ℤ)` on `ℤ × ℤ` has proper nontrivial `chIdeal`
(`⊥ < chIdeal < ⊤`). -/
theorem exists_nontrivial_chIdeal_witness : (ofAlgHom (AlgHom.id ℤ ℤ)).IsCayleyHamilton ∧
    (ofAlgHom (AlgHom.id ℤ ℤ)).chIdeal = ⊥ ∧
    ∃ D : DeterminantLaw ℤ (ℤ × ℤ) 1, ⊥ < D.chIdeal ∧ D.chIdeal < ⊤ := by
  refine ⟨isCayleyHamilton_ofAlgHom_id, (chIdeal_eq_bot_iff _).mpr isCayleyHamilton_ofAlgHom_id,
    ofAlgHom (AlgHom.fst ℤ ℤ ℤ), ?_, ?_⟩
  · rw [bot_lt_iff_ne_bot]; intro hbot
    have h0 := ((chIdeal_eq_bot_iff _).mp hbot).aeval_charpoly_eq_zero ((0 : ℤ), (1 : ℤ))
    rw [charpoly_deg_one, ground_ofAlgHom, AlgHom.fst_apply, map_zero, sub_zero, aeval_X] at h0
    exact one_ne_zero (congrArg Prod.snd h0)
  · rw [lt_top_iff_ne_top]; intro htop
    have hmem : ((1 : ℤ), (0 : ℤ)) ∈ (ofAlgHom (AlgHom.fst ℤ ℤ ℤ)).kerIdeal :=
      (ofAlgHom (AlgHom.fst ℤ ℤ ℤ)).chIdeal_le_kerIdeal (htop.symm ▸ TwoSidedIdeal.mem_top _)
    have hev := (ofAlgHom (AlgHom.fst ℤ ℤ ℤ)).eval_add_one_tmul_of_mem_kerIdeal hmem ℤ 0
    rw [zero_add, eval_one_tmul, eval_zero_of_ne_zero _ one_ne_zero, ground_ofAlgHom] at hev
    simp at hev

end

end PolynomialLaw.DeterminantLaw
