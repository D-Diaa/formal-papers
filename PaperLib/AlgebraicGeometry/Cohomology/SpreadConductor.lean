module

public import PaperLib.AlgebraicGeometry.Cohomology.GradedFrobeniusLift
public import PaperLib.AlgebraicGeometry.Cohomology.GradedPrimitiveConductor
public import PaperLib.AlgebraicGeometry.Cohomology.SubringSpreadOut

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Spreading Out Graded Conductors and Frobenius Retractions

This module proves the spreading-out theorem for graded Frobenius retractions over finite-type
`ℤ`-subrings of a characteristic-`0` field `K`, along with two auxiliary lemmas on Krull dimension
of prime quotients modulo a non-zero-divisor and finite-type joins of subrings.

## Main declarations

* `AlgebraicGeometry.ringKrullDim_quotient_sup_singleton_le`
* `AlgebraicGeometry.finiteType_sup_subring`
* `AlgebraicGeometry.exists_subring_spreadOut_frobenius_retraction`
-/

public section

open DirectSum Polynomial MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

/-! ### 1. Krull Dimension Drop and Finite-Type Subring Joins -/

section KrullAndSubrings

/-- Quotienting a prime homogeneous quotient `K[X]/P` by a single element `g ∉ P` drops the Krull
dimension by at least `1`. -/
theorem ringKrullDim_quotient_sup_singleton_le {K : Type u} [Field K] {N : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    [P.toIdeal.IsPrime] {g : MvPolynomial (Fin (N + 1)) K} (hg : g ∉ P.toIdeal)
    {s : ℕ}
    (hdim : ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ P.toIdeal) ≤
      ((s + 1 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ (P.toIdeal ⊔ Ideal.span {g})) ≤
      ((s : ℕ) : WithBot ℕ∞) := by
  let gS : MvPolynomial (Fin (N + 1)) K ⧸ P.toIdeal := Ideal.Quotient.mk P.toIdeal g
  have hgS : gS ≠ 0 := fun h0 ↦ hg (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hmap_span : (Ideal.span {g}).map (Ideal.Quotient.mkₐ K P.toIdeal) = Ideal.span {gS} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let e := (Ideal.quotientEquivAlgOfEq K hmap_span.symm).trans
    (DoubleQuot.quotQuotEquivQuotSupₐ K P.toIdeal (Ideal.span {g}))
  have hdim_eq :
      ringKrullDim ((MvPolynomial (Fin (N + 1)) K ⧸ P.toIdeal) ⧸ Ideal.span {gS}) =
        ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ (P.toIdeal ⊔ Ideal.span {g})) :=
    ringKrullDim_eq_of_ringEquiv
      { toFun := e
        invFun := e.symm
        left_inv := e.symm_apply_apply
        right_inv := e.apply_symm_apply
        map_mul' := map_mul e
        map_add' := map_add e }
  rw [← hdim_eq]
  have hsucc : ringKrullDim ((MvPolynomial (Fin (N + 1)) K ⧸ P.toIdeal) ⧸ Ideal.span {gS}) + 1 ≤
      ((s + 1 : ℕ) : WithBot ℕ∞) :=
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hgS)).trans
      hdim
  cases hx : ringKrullDim ((MvPolynomial (Fin (N + 1)) K ⧸ P.toIdeal) ⧸ Ideal.span {gS}) with
  | bot => exact bot_le
  | coe a =>
    rw [hx] at hsucc
    cases a with
    | top =>
      exfalso
      have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = (⊤ : WithBot ℕ∞) := rfl
      rw [htop] at hsucc
      exact (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top (s + 1))).not_ge hsucc
    | coe m =>
      have hm : m + 1 ≤ s + 1 := by exact_mod_cast hsucc
      have hms : m ≤ s := by omega
      exact_mod_cast hms

/-- The join `R₁ ⊔ R₂` of two finitely generated `ℤ`-subrings of a field `K` is again of finite
type over `ℤ`. -/
theorem finiteType_sup_subring {K : Type u} [Field K]
    (R₁ R₂ : Subring K) [Algebra.FiniteType ℤ R₁] [Algebra.FiniteType ℤ R₂] :
    Algebra.FiniteType ℤ ↥(R₁ ⊔ R₂) := by
  classical
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := ℤ) (A := R₂)
  let T : Finset K := S.image Subtype.val
  have hR₂ : R₂ = Subring.closure (T : Set K) := by
    refine le_antisymm ?_ (Subring.closure_le.mpr ?_)
    · intro x hx
      let C : Subring K := Subring.closure (T : Set K)
      let A : Subalgebra ℤ R₂ :=
        { carrier := {y : R₂ | (y : K) ∈ C}
          mul_mem' := fun ha hb ↦ C.mul_mem ha hb
          one_mem' := C.one_mem
          add_mem' := fun ha hb ↦ C.add_mem ha hb
          zero_mem' := C.zero_mem
          algebraMap_mem' := fun n ↦ by
            change ((n : R₂) : K) ∈ C
            simp }
      have hle : Algebra.adjoin ℤ (S : Set R₂) ≤ A := Algebra.adjoin_le fun y hy ↦
        Subring.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
      exact hle (hS ▸ Algebra.mem_top : (⟨x, hx⟩ : R₂) ∈ Algebra.adjoin ℤ (S : Set R₂))
    · intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨y, _, rfl⟩
      exact y.2
  rw [hR₂]
  exact finiteType_sup_closure_finset R₁ T

end KrullAndSubrings

/-! ### 2. Homogeneity, Flatness, Lifting, and Bounded Monomial Spanning Helpers -/

section SpreadHelpers

private theorem ideal_map_mvPolynomial_map {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {σ : Type*} (f : A →+* B) (g : B →+* C) (I : Ideal (MvPolynomial σ A)) :
    (I.map (MvPolynomial.map f)).map (MvPolynomial.map g) =
      I.map (MvPolynomial.map (g.comp f)) := by
  rw [Ideal.map_map]
  congr 1
  exact RingHom.ext fun p ↦ MvPolynomial.map_map f g p

/-- Evaluating a homogeneous polynomial of degree `m` at degree-`1` forms yields a homogeneous
polynomial of degree `m`. -/
private theorem aeval_mem_homogeneousSubmodule {A : Type*} [CommRing A] {s N m : ℕ}
    (y : Fin s → MvPolynomial (Fin (N + 1)) A)
    (hy : ∀ t, y t ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A 1)
    {f : MvPolynomial (Fin s) A}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin s) A m) :
    MvPolynomial.aeval y f ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A m := by
  change (MvPolynomial.aeval y f).IsHomogeneous m
  rw [MvPolynomial.as_sum f, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hem : ∑ i ∈ e.support, e i = m := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hf (MvPolynomial.mem_support_iff.mp he)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hprod :
      (MvPolynomial.aeval y (e.prod fun i k ↦ (MvPolynomial.X (R := A) i) ^ k)).IsHomogeneous m :=
    by
      rw [Finsupp.prod, map_prod, ← hem]
      refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
      rw [map_pow, MvPolynomial.aeval_X]
      simpa [one_mul] using (hy i).pow (e i)
  simpa using (MvPolynomial.isHomogeneous_C (σ := Fin (N + 1)) (f.coeff e)).mul hprod

/-- `MvPolynomial.map` intertwines with `MvPolynomial.aeval` on polynomials. -/
private theorem map_aeval_eq_aeval_map {A B : Type*} [CommRing A] [CommRing B] {s N : ℕ}
    (ψ : A →+* B) (y : Fin s → MvPolynomial (Fin (N + 1)) A) (f : MvPolynomial (Fin s) A) :
    MvPolynomial.map ψ (MvPolynomial.aeval y f) =
      MvPolynomial.aeval (fun t ↦ MvPolynomial.map ψ (y t)) (MvPolynomial.map ψ f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.algebraMap_eq]
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | mul_X f₁ t h₁ =>
    rw [map_mul, map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X,
      MvPolynomial.aeval_X, h₁]

/-- If `A[X] ⧸ I` is flat over `A` and `algebraMap A B` is injective, then the base-change map
`A[X] ⧸ I →+* B[X] ⧸ J` is injective. -/
private theorem quotient_map_injective_of_flat {σ A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (hAB : Function.Injective (algebraMap A B))
    (I : Ideal (MvPolynomial σ A)) [Module.Flat A (MvPolynomial σ A ⧸ I)]
    (J : Ideal (MvPolynomial σ B)) (hJ : I.map (MvPolynomial.map (algebraMap A B)) = J) :
    Function.Injective (Ideal.quotientMap J (MvPolynomial.map (algebraMap A B))
      (hJ ▸ Ideal.le_comap_map)) := by
  let M := MvPolynomial σ A ⧸ I
  let eB : (B ⊗[A] M) ≃ₐ[B] (MvPolynomial σ B ⧸ J) :=
    (mvPolynomialQuotientBaseChangeEquiv (A := A) (B := B) I).trans
      (Ideal.quotientEquivAlgOfEq B hJ)
  let eL : (A ⊗[A] M) ≃ₗ[A] M := TensorProduct.lid A M
  let ιT : (A ⊗[A] M) →ₗ[A] (B ⊗[A] M) := (Algebra.linearMap A B).rTensor M
  have hιT : Function.Injective ιT :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := M) (Algebra.linearMap A B) hAB
  have hcomp : ∀ x : M,
      Ideal.quotientMap J (MvPolynomial.map (algebraMap A B)) (hJ ▸ Ideal.le_comap_map) x =
        eB (ιT (eL.symm x)) := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.quotientMap_mk]
    change Ideal.Quotient.mk J (MvPolynomial.map (algebraMap A B) p) =
      Ideal.quotientEquivAlgOfEq B hJ
        (mvPolynomialQuotientBaseChangeEquiv I
          ((Algebra.linearMap A B).rTensor M ((1 : A) ⊗ₜ[A] Ideal.Quotient.mk I p)))
    rw [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one,
      mvPolynomialQuotientBaseChangeEquiv_tmul, map_one, one_mul,
      Ideal.quotientEquivAlgOfEq_mk]
  intro x y hxy
  rw [hcomp x, hcomp y] at hxy
  exact eL.symm.injective (hιT (eB.injective hxy))

/-- Under flat base change along an injective `algebraMap A B`, membership in `I` is detected after
mapping into `J = I.map (MvPolynomial.map (algebraMap A B))`. -/
private theorem mem_ideal_iff_map_mem_of_flat {σ A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (hAB : Function.Injective (algebraMap A B))
    (I : Ideal (MvPolynomial σ A)) [Module.Flat A (MvPolynomial σ A ⧸ I)]
    (J : Ideal (MvPolynomial σ B)) (hJ : I.map (MvPolynomial.map (algebraMap A B)) = J)
    (f : MvPolynomial σ A) :
    f ∈ I ↔ MvPolynomial.map (algebraMap A B) f ∈ J := by
  have hinj := quotient_map_injective_of_flat hAB I J hJ
  constructor
  · intro hf
    rw [← hJ]
    exact Ideal.mem_map_of_mem _ hf
  · intro hf
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply hinj
    rw [Ideal.quotientMap_mk, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hf

/-- Base change of a flat multivariate polynomial quotient remains flat. -/
private theorem flat_mvPolynomial_quotient_baseChange {σ A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (I : Ideal (MvPolynomial σ A)) [Module.Flat A (MvPolynomial σ A ⧸ I)] :
    Module.Flat B (MvPolynomial σ B ⧸ I.map (MvPolynomial.map (algebraMap A B))) := by
  let e : (B ⊗[A] (MvPolynomial σ A ⧸ I)) ≃ₗ[B]
      (MvPolynomial σ B ⧸ I.map (MvPolynomial.map (algebraMap A B))) :=
    (mvPolynomialQuotientBaseChangeEquiv (A := A) (B := B) I).toLinearEquiv
  exact Module.Flat.of_linearEquiv e.symm

/-- Lift a multivariate polynomial over `K` whose coefficients lie in a subring `A ⊆ K`,
preserving homogeneity. -/
private theorem exists_lift_mvPolynomial {K : Type u} [Field K] (A : Subring K) {σ : Type*}
    (p : MvPolynomial σ K) (hp : ∀ s ∈ p.support, p.coeff s ∈ A) :
    ∃ q : MvPolynomial σ A,
      MvPolynomial.map A.subtype q = p ∧
      (∀ m, p ∈ MvPolynomial.homogeneousSubmodule σ K m →
        q ∈ MvPolynomial.homogeneousSubmodule σ A m) := by
  classical
  let q : MvPolynomial σ A :=
    ∑ s ∈ p.support.attach, MvPolynomial.monomial s.1 ⟨p.coeff s.1, hp s.1 s.2⟩
  have hmap : MvPolynomial.map A.subtype q = p := by
    rw [map_sum]
    conv_rhs => rw [MvPolynomial.as_sum p]
    rw [← Finset.sum_attach p.support]
    refine Finset.sum_congr rfl fun s _ ↦ by rw [MvPolynomial.map_monomial]; rfl
  refine ⟨q, hmap, fun m hdeg s hs ↦ ?_⟩
  have hmem : p.coeff s ≠ 0 := by
    intro h0
    apply hs
    have hEq := congrArg (fun f ↦ f.coeff s) hmap
    rw [MvPolynomial.coeff_map, h0] at hEq
    exact Subtype.ext hEq
  exact hdeg hmem

/-- Lift a monic weighted-homogeneous polynomial over `K[Y]` to `A[Y]` whenever all coefficients of
its polynomial coefficients lie in `A`. -/
private theorem exists_lift_monic_weighted_polynomial {K : Type u} [Field K] (A : Subring K)
    {s m : ℕ} (P : Polynomial (MvPolynomial (Fin s) K))
    (hP_mon : P.Monic) (hP_deg : P.natDegree = m)
    (hP_hom : ∀ k ≤ m, P.coeff k ∈ MvPolynomial.homogeneousSubmodule (Fin s) K (m - k))
    (hP_mem : ∀ k ≤ m, ∀ e ∈ (P.coeff k).support, (P.coeff k).coeff e ∈ A) :
    ∃ Q : Polynomial (MvPolynomial (Fin s) A),
      Q.Monic ∧ Q.natDegree = m ∧ Q.map (MvPolynomial.map A.subtype) = P ∧
      (∀ k ≤ m, Q.coeff k ∈ MvPolynomial.homogeneousSubmodule (Fin s) A (m - k)) := by
  classical
  have hlift : ∀ k : Fin (m + 1), ∃ q : MvPolynomial (Fin s) A,
      MvPolynomial.map A.subtype q = P.coeff k.1 ∧
      q ∈ MvPolynomial.homogeneousSubmodule (Fin s) A (m - k.1) := fun k ↦ by
    obtain ⟨q, hqm, hqh⟩ := exists_lift_mvPolynomial A (P.coeff k.1) (hP_mem k.1 (by omega))
    exact ⟨q, hqm, hqh (m - k.1) (hP_hom k.1 (by omega))⟩
  choose qfun hqmap hqhom using hlift
  let Q : Polynomial (MvPolynomial (Fin s) A) :=
    ∑ k : Fin (m + 1), Polynomial.monomial k.1 (qfun k)
  have hQ_coeff : ∀ k : ℕ, Q.coeff k =
      if h : k ≤ m then qfun ⟨k, Nat.lt_succ_of_le h⟩ else 0 := by
    intro k
    change (Polynomial.lcoeff _ k) Q = _
    simp only [Q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hk : k ≤ m
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
      · simp
      · intro j _ hjk
        have hne : j.1 ≠ k := fun h ↦ hjk (Fin.ext h)
        simp [hne]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : j.1 ≠ k := by omega
      simp [hne]
  have hQ_map : Q.map (MvPolynomial.map A.subtype) = P := by
    refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
    rw [Polynomial.coeff_map, hQ_coeff k]
    by_cases hk : k ≤ m
    · simp only [hk, ↓reduceDIte, hqmap]
    · simp only [hk, ↓reduceDIte, map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg.symm ▸ (by omega : m < k))).symm
  have hQ_deg : Q.natDegree = m := by
    have hinj := MvPolynomial.map_injective (σ := Fin s) A.subtype Subtype.val_injective
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, hQ_map, hP_deg]
  have hQ_mon : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg, hQ_coeff m]
    simp only [le_rfl, ↓reduceDIte]
    apply MvPolynomial.map_injective (σ := Fin s) A.subtype Subtype.val_injective
    rw [hqmap, map_one, ← hP_deg]
    exact hP_mon.leadingCoeff
  refine ⟨Q, hQ_mon, hQ_deg, hQ_map, fun k hk ↦ ?_⟩
  rw [hQ_coeff k]
  simp only [hk, ↓reduceDIte]
  exact hqhom ⟨k, Nat.lt_succ_of_le hk⟩

/-- Pull back a vanishing polynomial relation `aeval (ι x) (F.map f) = 0` along an injective ring
homomorphism `ι` intertwining the algebra structures. -/
private theorem aeval_eq_zero_of_injective_map {A B S₁ S₂ : Type*}
    [CommSemiring A] [CommSemiring B] [Semiring S₁] [Semiring S₂] [Algebra A S₁] [Algebra B S₂]
    (f : A →+* B) (ι : S₁ →+* S₂) (hι : Function.Injective ι)
    (hcomm : ∀ a : A, ι (algebraMap A S₁ a) = algebraMap B S₂ (f a))
    (F : Polynomial A) (x : S₁) (h0 : Polynomial.aeval (ι x) (F.map f) = 0) :
    Polynomial.aeval x F = 0 := by
  apply hι
  rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hcomp : ι.comp (algebraMap A S₁) = (algebraMap B S₂).comp f := RingHom.ext hcomm
  rw [hcomp, ← Polynomial.eval₂_map]
  exact h0

/-- If each variable `mk (X i)` in `A[X]/I` satisfies a monic polynomial `F i ∈ A[Y][T]` of
positive degree, then `A[X]/I` is spanned as an `A[Y]`-module by the bounded monomials
`α` with `∀ i, α i < (F i).natDegree`. -/
private theorem span_bounded_monomials_eq_top {A : Type*} [CommRing A] {N d : ℕ}
    (I : Ideal (MvPolynomial (Fin (N + 1)) A))
    (y : Fin (d + 1) → MvPolynomial (Fin (N + 1)) A)
    (F : Fin (N + 1) → Polynomial (MvPolynomial (Fin (d + 1)) A))
    (hF_mon : ∀ i, (F i).Monic)
    (hF_pos : ∀ i, 0 < (F i).natDegree)
    (hF_aeval :
      let φ : MvPolynomial (Fin (d + 1)) A →ₐ[A] (MvPolynomial (Fin (N + 1)) A ⧸ I) :=
        (Ideal.Quotient.mkₐ A I).comp (MvPolynomial.aeval y)
      let _ : Algebra (MvPolynomial (Fin (d + 1)) A) (MvPolynomial (Fin (N + 1)) A ⧸ I) :=
        φ.toRingHom.toAlgebra
      ∀ i : Fin (N + 1), Polynomial.aeval (Ideal.Quotient.mk I (MvPolynomial.X i)) (F i) = 0) :
    let φ : MvPolynomial (Fin (d + 1)) A →ₐ[A] (MvPolynomial (Fin (N + 1)) A ⧸ I) :=
      (Ideal.Quotient.mkₐ A I).comp (MvPolynomial.aeval y)
    ∀ s : MvPolynomial (Fin (N + 1)) A ⧸ I,
      ∃ c : (∀ i : Fin (N + 1), Fin ((F i).natDegree)) → MvPolynomial (Fin (d + 1)) A,
        s = ∑ β, φ (c β) * Ideal.Quotient.mk I
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (β i).1) 1) := by
  classical
  let PR := MvPolynomial (Fin (d + 1)) A
  let S := MvPolynomial (Fin (N + 1)) A ⧸ I
  let φ : PR →ₐ[A] S := (Ideal.Quotient.mkₐ A I).comp (MvPolynomial.aeval y)
  let _ : Algebra PR S := φ.toRingHom.toAlgebra
  let Box := ∀ i : Fin (N + 1), Fin ((F i).natDegree)
  let toExp : Box → (Fin (N + 1) →₀ ℕ) :=
    fun β ↦ Finsupp.equivFunOnFinite.symm fun i ↦ (β i).1
  let M₀ : Submodule PR S :=
    Submodule.span PR
      (Set.range fun β : Box ↦ Ideal.Quotient.mk I (MvPolynomial.monomial (toExp β) 1))
  have hmon : ∀ (m : ℕ) (α : Fin (N + 1) →₀ ℕ), α.degree = m →
      Ideal.Quotient.mk I (MvPolynomial.monomial α 1) ∈ M₀ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro α hα
      by_cases hlt : ∀ i : Fin (N + 1), α i < (F i).natDegree
      · let β : Box := fun i ↦ ⟨α i, hlt i⟩
        have hEq : toExp β = α := by ext i; rfl
        rw [← hEq]
        exact Submodule.subset_span ⟨β, rfl⟩
      · push Not at hlt
        obtain ⟨i, hi⟩ := hlt
        let di : ℕ := (F i).natDegree
        have hdi_pos : 0 < di := hF_pos i
        let xi : S := Ideal.Quotient.mk I (MvPolynomial.X i)
        have hxi_pow : xi ^ di = -∑ k ∈ Finset.range di, ((F i).coeff k) • xi ^ k := by
          have haev := hF_aeval i
          rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ] at haev
          have hlead : (F i).coeff di = 1 := (hF_mon i).leadingCoeff
          change (∑ k ∈ Finset.range di, ((F i).coeff k) • xi ^ k) +
            ((F i).coeff di) • xi ^ di = 0 at haev
          rw [hlead, one_smul] at haev
          exact eq_neg_of_add_eq_zero_right haev
        let α' : Fin (N + 1) →₀ ℕ := α - Finsupp.single i di
        have hα_split : α = α' + Finsupp.single i di := by
          ext j
          simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hji : i = j
          · subst hji; simp only [↓reduceIte]; omega
          · simp [hji]
        have hα'_deg : α'.degree + di = m := by
          rw [← hα, hα_split, map_add, Finsupp.degree_single]
        have hpow_eq : MvPolynomial.monomial α (1 : A) =
            MvPolynomial.monomial α' 1 * (MvPolynomial.X i) ^ di := by
          rw [hα_split, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
            mul_one]
        have hmk : Ideal.Quotient.mk I (MvPolynomial.monomial α 1) =
            -∑ k ∈ Finset.range di,
              ((F i).coeff k) •
                Ideal.Quotient.mk I (MvPolynomial.monomial (α' + Finsupp.single i k) 1) := by
          rw [hpow_eq, map_mul, map_pow]
          let mα' : S := Ideal.Quotient.mk I (MvPolynomial.monomial α' 1)
          have h1 : mα' * xi ^ di = -∑ k ∈ Finset.range di, mα' * (((F i).coeff k) • xi ^ k) := by
            rw [hxi_pow, ← Finset.mul_sum]
            exact mul_neg mα' _
          change mα' * xi ^ di = _
          rw [h1]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_smul_comm]
          congr 1
          change Ideal.Quotient.mk I (MvPolynomial.monomial α' 1) *
              (Ideal.Quotient.mk I (MvPolynomial.X i)) ^ k = _
          rw [← map_pow, ← map_mul, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmk]
        refine M₀.neg_mem (M₀.sum_mem fun k hk ↦ M₀.smul_mem _ ?_)
        have hklt : k < di := Finset.mem_range.mp hk
        have hdeg_lt : (α' + Finsupp.single i k).degree < m := by
          rw [map_add, Finsupp.degree_single]
          omega
        exact ih _ hdeg_lt _ rfl
  have hall : ∀ s : S, s ∈ M₀ := by
    intro s
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
    induction f using MvPolynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ =>
      rw [map_add]
      exact M₀.add_mem h₁ h₂
    | monomial α c =>
      have hsmul : Ideal.Quotient.mk I (MvPolynomial.monomial α c) =
          (MvPolynomial.C c : PR) • Ideal.Quotient.mk I (MvPolynomial.monomial α 1) := by
        rw [Algebra.smul_def]
        change Ideal.Quotient.mk I (MvPolynomial.monomial α c) =
          Ideal.Quotient.mk I (MvPolynomial.aeval y (MvPolynomial.C c)) *
            Ideal.Quotient.mk I (MvPolynomial.monomial α 1)
        rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ← map_mul,
          MvPolynomial.C_mul_monomial, mul_one]
      rw [hsmul]
      exact M₀.smul_mem _ (hmon α.degree α rfl)
  dsimp only
  intro s
  have hs := hall s
  rw [Submodule.mem_span_range_iff_exists_fun] at hs
  obtain ⟨c, hc⟩ := hs
  refine ⟨c, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  exact (Algebra.smul_def (c β) _).symm

end SpreadHelpers

/-! ### 3. Base Change of Spread-Out Conductor Data and Main Theorem -/

section SpreadConductor

/-- Base-change a graded conductor map `v_R'` along a ring homomorphism `φ : R' →+* κ` to a field
`κ`, preserving the three conductor axioms `(I1)`, `(I2)`, `(I3)`. -/
private theorem exists_baseChange_conductor
    {R' κ : Type u} [CommRing R'] [Field κ] {N d n D_H : ℕ}
    (φ : R' →+* κ)
    (P_R' : Ideal (MvPolynomial (Fin (N + 1)) R'))
    (P_κ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ))
    (hP_κ : P_κ.toIdeal = P_R'.map (MvPolynomial.map φ))
    (y_R' : Fin (d + 1) → MvPolynomial (Fin (N + 1)) R')
    (zLift_R' : MvPolynomial (Fin (N + 1)) R')
    (H_R' : MvPolynomial (Fin (d + 1)) R')
    (v_R' : (MvPolynomial (Fin (N + 1)) R' ⧸ P_R') →+
      (Fin n → MvPolynomial (Fin (d + 1)) R'))
    (hv_smul_R' :
      let φ_R' : MvPolynomial (Fin (d + 1)) R' →ₐ[R']
          (MvPolynomial (Fin (N + 1)) R' ⧸ P_R') :=
        (Ideal.Quotient.mkₐ R' P_R').comp (MvPolynomial.aeval y_R')
      ∀ (a : MvPolynomial (Fin (d + 1)) R') (s : MvPolynomial (Fin (N + 1)) R' ⧸ P_R'),
        v_R' (φ_R' a * s) = a • v_R' s)
    (hv1_R' :
      let φ_R' : MvPolynomial (Fin (d + 1)) R' →ₐ[R']
          (MvPolynomial (Fin (N + 1)) R' ⧸ P_R') :=
        (Ideal.Quotient.mkₐ R' P_R').comp (MvPolynomial.aeval y_R')
      ∀ s : MvPolynomial (Fin (N + 1)) R' ⧸ P_R',
        (∑ j : Fin n, φ_R' (v_R' s j) * (Ideal.Quotient.mk P_R' zLift_R') ^ j.1) =
          φ_R' H_R' * s)
    (hv2_R' :
      let φ_R' : MvPolynomial (Fin (d + 1)) R' →ₐ[R']
          (MvPolynomial (Fin (N + 1)) R' ⧸ P_R') :=
        (Ideal.Quotient.mkₐ R' P_R').comp (MvPolynomial.aeval y_R')
      ∀ c : Fin n → MvPolynomial (Fin (d + 1)) R',
        v_R' (∑ j : Fin n, φ_R' (c j) * (Ideal.Quotient.mk P_R' zLift_R') ^ j.1) = H_R' • c)
    (hv3_R' : ∀ (α : Fin (N + 1) →₀ ℕ) (j : Fin n),
      (α.degree + D_H < j.1 →
        v_R' (Ideal.Quotient.mk P_R' (MvPolynomial.monomial α 1)) j = 0) ∧
      (j.1 ≤ α.degree + D_H →
        v_R' (Ideal.Quotient.mk P_R' (MvPolynomial.monomial α 1)) j ∈
          MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R' (α.degree + D_H - j.1))) :
    let y_κ : Fin (d + 1) → MvPolynomial (Fin (N + 1)) κ := fun t ↦ MvPolynomial.map φ (y_R' t)
    let PR_κ := MvPolynomial (Fin (d + 1)) κ
    let S_κ := MvPolynomial (Fin (N + 1)) κ ⧸ P_κ.toIdeal
    let φ_κ : PR_κ →ₐ[κ] S_κ := (Ideal.Quotient.mkₐ κ P_κ.toIdeal).comp (MvPolynomial.aeval y_κ)
    let _ : Algebra PR_κ S_κ := φ_κ.toRingHom.toAlgebra
    let z_κ : S_κ := Ideal.Quotient.mk P_κ.toIdeal (MvPolynomial.map φ zLift_R')
    let H_κ : PR_κ := MvPolynomial.map φ H_R'
    ∃ v_κ : S_κ →ₗ[PR_κ] (Fin n → PR_κ),
      (∀ s : S_κ, (∑ j : Fin n, φ_κ (v_κ s j) * z_κ ^ j.1) = φ_κ H_κ * s) ∧
      (∀ c : Fin n → PR_κ, v_κ (∑ j : Fin n, φ_κ (c j) * z_κ ^ j.1) = H_κ • c) ∧
      (∀ m s, s ∈ P_κ.quotientGrading m → ∀ j : Fin n,
        (m + D_H < j.1 → v_κ s j = 0) ∧
        (j.1 ≤ m + D_H →
          v_κ s j ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ (m + D_H - j.1))) := by
  classical
  let _ : Algebra R' κ := φ.toAlgebra
  let PR_R' := MvPolynomial (Fin (d + 1)) R'
  let S_R' := MvPolynomial (Fin (N + 1)) R' ⧸ P_R'
  let φ_R' : PR_R' →ₐ[R'] S_R' := (Ideal.Quotient.mkₐ R' P_R').comp (MvPolynomial.aeval y_R')
  let _ : Algebra PR_R' S_R' := φ_R'.toRingHom.toAlgebra
  have _ : IsScalarTower R' PR_R' S_R' := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R' S_R' r = φ_R' (algebraMap R' PR_R' r)
    exact (φ_R'.commutes r).symm
  let PR_κ := MvPolynomial (Fin (d + 1)) κ
  let S_κ := MvPolynomial (Fin (N + 1)) κ ⧸ P_κ.toIdeal
  let y_κ : Fin (d + 1) → MvPolynomial (Fin (N + 1)) κ := fun t ↦ MvPolynomial.map φ (y_R' t)
  let φ_κ : PR_κ →ₐ[κ] S_κ := (Ideal.Quotient.mkₐ κ P_κ.toIdeal).comp (MvPolynomial.aeval y_κ)
  let _ : Algebra PR_κ S_κ := φ_κ.toRingHom.toAlgebra
  let z_R' : S_R' := Ideal.Quotient.mk P_R' zLift_R'
  let z_κ : S_κ := Ideal.Quotient.mk P_κ.toIdeal (MvPolynomial.map φ zLift_R')
  let H_κ : PR_κ := MvPolynomial.map φ H_R'
  let ψ_S : S_R' →+* S_κ :=
    Ideal.quotientMap P_κ.toIdeal (MvPolynomial.map φ) (hP_κ ▸ Ideal.le_comap_map)
  have hψ_φ : ∀ f : PR_R', ψ_S (φ_R' f) = φ_κ (MvPolynomial.map φ f) := fun f ↦ by
    change Ideal.quotientMap P_κ.toIdeal (MvPolynomial.map φ) (hP_κ ▸ Ideal.le_comap_map)
        (Ideal.Quotient.mk P_R' (MvPolynomial.aeval y_R' f)) =
      Ideal.Quotient.mk P_κ.toIdeal (MvPolynomial.aeval y_κ (MvPolynomial.map φ f))
    rw [Ideal.quotientMap_mk, map_aeval_eq_aeval_map]
  let eS_κ : (κ ⊗[R'] S_R') ≃ₐ[κ] S_κ :=
    (mvPolynomialQuotientBaseChangeEquiv (A := R') (B := κ) P_R').trans
      (Ideal.quotientEquivAlgOfEq κ hP_κ.symm)
  let bilin : κ →ₗ[κ] S_R' →ₗ[R'] (Fin n → PR_κ) :=
    { toFun := fun c ↦
        { toFun := fun s j ↦ MvPolynomial.C c * MvPolynomial.map φ (v_R' s j)
          map_add' := fun s₁ s₂ ↦ by
            funext j; simp only [map_add, Pi.add_apply, mul_add]
          map_smul' := fun r s ↦ by
            funext j
            have hrs : r • s = φ_R' (MvPolynomial.C r) * s := by
              rw [← IsScalarTower.algebraMap_smul PR_R' r s, Algebra.smul_def]
              rfl
            rw [hrs, hv_smul_R', Pi.smul_apply, smul_eq_mul, map_mul, MvPolynomial.map_C]
            simp only [RingHom.id_apply, Pi.smul_apply]
            rw [← IsScalarTower.algebraMap_smul κ r, MvPolynomial.smul_eq_C_mul]
            change MvPolynomial.C c * (MvPolynomial.C (φ r) * MvPolynomial.map φ (v_R' s j)) =
              MvPolynomial.C (φ r) * (MvPolynomial.C c * MvPolynomial.map φ (v_R' s j))
            ring }
      map_add' := fun c₁ c₂ ↦ by
        refine LinearMap.ext fun s ↦ funext fun j ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, map_add,
          add_mul]
      map_smul' := fun a c ↦ by
        refine LinearMap.ext fun s ↦ funext fun j ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
        change MvPolynomial.C a * _ = a • (_ : MvPolynomial (Fin (d + 1)) κ)
        rw [MvPolynomial.smul_eq_C_mul] }
  let v_κ_lin : S_κ →ₗ[κ] (Fin n → PR_κ) :=
    (TensorProduct.AlgebraTensorModule.lift bilin).comp eS_κ.symm.toLinearMap
  have hv_κ_tmul : ∀ (c : κ) (f : MvPolynomial (Fin (N + 1)) R') (j : Fin n),
      v_κ_lin (Ideal.Quotient.mk P_κ.toIdeal (MvPolynomial.C c * MvPolynomial.map φ f)) j =
        MvPolynomial.C c * MvPolynomial.map φ (v_R' (Ideal.Quotient.mk P_R' f) j) := by
    intro c f j
    have he : eS_κ (c ⊗ₜ[R'] Ideal.Quotient.mk P_R' f) =
        Ideal.Quotient.mk P_κ.toIdeal (MvPolynomial.C c * MvPolynomial.map φ f) := by
      change Ideal.quotientEquivAlgOfEq κ hP_κ.symm
        (mvPolynomialQuotientBaseChangeEquiv P_R' (c ⊗ₜ[R'] Ideal.Quotient.mk P_R' f)) = _
      rw [mvPolynomialQuotientBaseChangeEquiv_tmul]
      exact Ideal.quotientEquivAlgOfEq_mk κ hP_κ.symm _
    rw [← he]
    change (TensorProduct.AlgebraTensorModule.lift bilin)
      (eS_κ.symm (eS_κ (c ⊗ₜ[R'] Ideal.Quotient.mk P_R' f))) j = _
    rw [eS_κ.symm_apply_apply, TensorProduct.AlgebraTensorModule.lift_tmul]
    rfl
  have hv_κ_map : ∀ (f : MvPolynomial (Fin (N + 1)) R') (j : Fin n),
      v_κ_lin (Ideal.Quotient.mk P_κ.toIdeal (MvPolynomial.map φ f)) j =
        MvPolynomial.map φ (v_R' (Ideal.Quotient.mk P_R' f) j) := fun f j ↦ by
    simpa using hv_κ_tmul 1 f j
  have hv_κ_smul : ∀ (a : PR_κ) (s : S_κ), v_κ_lin (a • s) = a • v_κ_lin s := by
    intro a s
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective s
    induction a using MvPolynomial.induction_on' with
    | add a₁ a₂ h₁ h₂ =>
      rw [Algebra.smul_def, map_add, add_mul, map_add, ← Algebra.smul_def, ← Algebra.smul_def,
        h₁, h₂, add_smul]
    | monomial β c =>
      induction p using MvPolynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add, Algebra.smul_def, mul_add, map_add, map_add, ← Algebra.smul_def,
          ← Algebra.smul_def, h₁, h₂, smul_add]
      | monomial α e =>
        have ha : MvPolynomial.monomial β c =
            c • MvPolynomial.map φ (MvPolynomial.monomial β (1 : R')) := by
          rw [MvPolynomial.map_monomial, map_one, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        have hp : MvPolynomial.monomial α e =
            MvPolynomial.C e * MvPolynomial.map φ (MvPolynomial.monomial α (1 : R')) := by
          rw [MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one]
        have hstep :
            (MvPolynomial.map φ (MvPolynomial.monomial β (1 : R'))) •
              Ideal.Quotient.mk P_κ.toIdeal
                (MvPolynomial.C e * MvPolynomial.map φ (MvPolynomial.monomial α (1 : R'))) =
            Ideal.Quotient.mk P_κ.toIdeal
              (MvPolynomial.C e *
                MvPolynomial.map φ (MvPolynomial.aeval y_R' (MvPolynomial.monomial β (1 : R')) *
                  MvPolynomial.monomial α (1 : R'))) := by
          rw [Algebra.smul_def]
          change Ideal.Quotient.mk P_κ.toIdeal
              (MvPolynomial.aeval y_κ (MvPolynomial.map φ (MvPolynomial.monomial β (1 : R')))) *
              Ideal.Quotient.mk P_κ.toIdeal _ = _
          rw [← map_aeval_eq_aeval_map, ← map_mul, map_mul (MvPolynomial.map φ)]
          congr 1
          ring
        have hcs : (c • MvPolynomial.map φ (MvPolynomial.monomial β (1 : R'))) •
            Ideal.Quotient.mk P_κ.toIdeal
              (MvPolynomial.C e * MvPolynomial.map φ (MvPolynomial.monomial α (1 : R'))) =
            c • ((MvPolynomial.map φ (MvPolynomial.monomial β (1 : R'))) •
              Ideal.Quotient.mk P_κ.toIdeal
                (MvPolynomial.C e * MvPolynomial.map φ (MvPolynomial.monomial α (1 : R')))) := by
          change φ_κ (c • _) * _ = c • (φ_κ _ * _)
          rw [map_smul, smul_mul_assoc]
        rw [ha, hp, hcs, v_κ_lin.map_smul, hstep]
        funext j
        simp only [Pi.smul_apply, hv_κ_tmul, smul_eq_mul]
        have hv_smul_R'_mon :
            v_R' (Ideal.Quotient.mk P_R'
              (MvPolynomial.aeval y_R' (MvPolynomial.monomial β (1 : R')) *
                MvPolynomial.monomial α (1 : R'))) =
            (MvPolynomial.monomial β (1 : R')) •
              v_R' (Ideal.Quotient.mk P_R' (MvPolynomial.monomial α (1 : R'))) := by
          rw [map_mul]
          exact hv_smul_R' (MvPolynomial.monomial β 1)
            (Ideal.Quotient.mk P_R' (MvPolynomial.monomial α 1))
        rw [hv_smul_R'_mon, Pi.smul_apply, smul_eq_mul, map_mul]
        change c • (_ : MvPolynomial (Fin (d + 1)) κ) =
          (c • (_ : MvPolynomial (Fin (d + 1)) κ)) * _
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
        ring
  let v_κ : S_κ →ₗ[PR_κ] (Fin n → PR_κ) :=
    { toFun := v_κ_lin
      map_add' := v_κ_lin.map_add
      map_smul' := hv_κ_smul }
  refine ⟨v_κ, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective s
    induction p using MvPolynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      rw [h₁, h₂]
    | monomial α e =>
      have hp : MvPolynomial.monomial α e =
          MvPolynomial.C e * MvPolynomial.map φ (MvPolynomial.monomial α (1 : R')) := by
        rw [MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one]
      rw [hp]
      have hlhs :
          ∑ j : Fin n, φ_κ (v_κ (Ideal.Quotient.mk P_κ.toIdeal
              (MvPolynomial.C e * MvPolynomial.map φ (MvPolynomial.monomial α (1 : R')))) j) *
            z_κ ^ j.1 =
          Ideal.Quotient.mk P_κ.toIdeal (MvPolynomial.C e) *
            ψ_S (∑ j : Fin n, φ_R' (v_R' (Ideal.Quotient.mk P_R'
              (MvPolynomial.monomial α (1 : R'))) j) * z_R' ^ j.1) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change φ_κ (v_κ_lin _ j) * z_κ ^ j.1 = _
        rw [hv_κ_tmul, map_mul, map_mul, map_pow, hψ_φ]
        have hC : φ_κ (MvPolynomial.C e) = Ideal.Quotient.mk P_κ.toIdeal (MvPolynomial.C e) := by
          change Ideal.Quotient.mk P_κ.toIdeal (MvPolynomial.aeval y_κ (MvPolynomial.C e)) = _
          rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        have hzψ : ψ_S z_R' = z_κ := Ideal.quotientMap_mk
        rw [hC, hzψ, mul_assoc]
      rw [hlhs, hv1_R', map_mul, hψ_φ]
      change Ideal.Quotient.mk P_κ.toIdeal (MvPolynomial.C e) *
          (φ_κ H_κ * Ideal.Quotient.mk P_κ.toIdeal (MvPolynomial.map φ _)) =
        φ_κ H_κ * Ideal.Quotient.mk P_κ.toIdeal (MvPolynomial.C e * MvPolynomial.map φ _)
      rw [map_mul]
      ring
  · have hv2_unit : ∀ j₀ : Fin n,
        v_κ (z_κ ^ j₀.1) = H_κ • Pi.single (M := fun _ : Fin n ↦ PR_κ) j₀ 1 := by
      intro j₀
      have hzpow : z_κ ^ j₀.1 =
          Ideal.Quotient.mk P_κ.toIdeal (MvPolynomial.map φ (zLift_R' ^ j₀.1)) := by
        rw [map_pow, map_pow]
      let e₀ : Fin n → PR_R' := Pi.single (M := fun _ : Fin n ↦ PR_R') j₀ 1
      have hsingle_R' : ∑ j : Fin n, φ_R' (e₀ j) * z_R' ^ j.1 =
          Ideal.Quotient.mk P_R' (zLift_R' ^ j₀.1) := by
        rw [Finset.sum_eq_single j₀]
        · simp only [e₀, z_R', Pi.single_eq_same, map_one, one_mul, map_pow]
        · intro j _ hj
          simp only [e₀, Pi.single_eq_of_ne hj, map_zero, zero_mul]
        · intro hmem
          exact (hmem (Finset.mem_univ j₀)).elim
      have hv_R'_pow := hv2_R' e₀
      rw [hsingle_R'] at hv_R'_pow
      funext k
      rw [hzpow]
      change v_κ_lin _ k = _
      rw [hv_κ_map, hv_R'_pow, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, map_mul]
      by_cases hk : k = j₀
      · subst hk
        simp only [e₀, H_κ, Pi.single_eq_same, map_one, mul_one]
      · simp only [e₀, Pi.single_eq_of_ne hk, map_zero, mul_zero]
    intro c
    have hsmul_sum : ∑ j : Fin n, φ_κ (c j) * z_κ ^ j.1 = ∑ j : Fin n, c j • z_κ ^ j.1 :=
      Finset.sum_congr rfl fun j _ ↦ (Algebra.smul_def (c j) (z_κ ^ j.1)).symm
    rw [hsmul_sum, map_sum]
    funext k
    simp only [Finset.sum_apply, v_κ.map_smul, hv2_unit, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp only [Pi.single_eq_same, mul_one]
      exact mul_comm _ _
    · intro j _ hjk
      simp only [Pi.single_eq_of_ne (Ne.symm hjk), mul_zero]
    · intro hmem
      exact (hmem (Finset.mem_univ k)).elim
  · intro m s hs j
    obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hs
    have hsum : v_κ (Ideal.Quotient.mk P_κ.toIdeal f) j =
        ∑ α ∈ f.support,
          MvPolynomial.C (f.coeff α) *
            MvPolynomial.map φ (v_R' (Ideal.Quotient.mk P_R' (MvPolynomial.monomial α 1)) j) := by
      conv_lhs => rw [MvPolynomial.as_sum f, map_sum, map_sum]
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hterm : MvPolynomial.monomial α (f.coeff α) =
          MvPolynomial.C (f.coeff α) * MvPolynomial.map φ (MvPolynomial.monomial α (1 : R')) := by
        rw [MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one]
      rw [hterm]
      exact hv_κ_tmul (f.coeff α) (MvPolynomial.monomial α 1) j
    have hdeg_of_supp : ∀ α ∈ f.support, α.degree = m := fun α hα ↦ by
      rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
      exact hf (MvPolynomial.mem_support_iff.mp hα)
    rw [hsum]
    refine ⟨fun hlt ↦ Finset.sum_eq_zero fun α hα ↦ ?_, fun hle ↦ sum_mem fun α hα ↦ ?_⟩
    · have hαm : α.degree = m := hdeg_of_supp α hα
      rw [(hv3_R' α j).1 (hαm.symm ▸ hlt), map_zero, mul_zero]
    · have hαm : α.degree = m := hdeg_of_supp α hα
      have hmemR' := (hv3_R' α j).2 (hαm.symm ▸ hle)
      rw [hαm] at hmemR'
      have hmemκ : MvPolynomial.map φ
          (v_R' (Ideal.Quotient.mk P_R' (MvPolynomial.monomial α 1)) j) ∈
          MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ (m + D_H - j.1) :=
        MvPolynomial.IsHomogeneous.map hmemR' φ
      simpa using SetLike.mul_mem_graded
        (MvPolynomial.isHomogeneous_C (σ := Fin (d + 1)) (f.coeff α)) hmemκ

/-- Given spread-out integral conductor data over a commutative ring `R'` and a ring homomorphism
`φ : R' →+* κ` to a finite field `κ` of prime characteristic `p`, construct a graded Frobenius
retraction `Λ` on `κ[X]/P_κ`. -/
private theorem exists_frobenius_retraction_of_spread_data
    {R' κ : Type u} [CommRing R'] [Field κ] [Finite κ] {p : ℕ} [Fact p.Prime] [CharP κ p]
    {N d n D_H : ℕ} (hn_pos : 0 < n)
    (φ : R' →+* κ) (h2unit : IsUnit (2 : R'))
    (P_R' : Ideal (MvPolynomial (Fin (N + 1)) R'))
    (P_κ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ))
    (hP_κ : P_κ.toIdeal = P_R'.map (MvPolynomial.map φ))
    (y_R' : Fin (d + 1) → MvPolynomial (Fin (N + 1)) R')
    (hy_R'_deg : ∀ t, y_R' t ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R' 1)
    (zLift_R' : MvPolynomial (Fin (N + 1)) R')
    (hzLift_R'_deg : zLift_R' ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R' 1)
    (Q_R' : Polynomial (MvPolynomial (Fin (d + 1)) R'))
    (hQ_R'_mon : Q_R'.Monic) (hQ_R'_deg : Q_R'.natDegree = n)
    (hQ_R'_hom : ∀ k ≤ n,
      Q_R'.coeff k ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R' (n - k))
    (hQ_R'_aeval :
      let φ_R' : MvPolynomial (Fin (d + 1)) R' →ₐ[R']
          (MvPolynomial (Fin (N + 1)) R' ⧸ P_R') :=
        (Ideal.Quotient.mkₐ R' P_R').comp (MvPolynomial.aeval y_R')
      Polynomial.eval₂ φ_R'.toRingHom (Ideal.Quotient.mk P_R' zLift_R') Q_R' = 0)
    (H_R' : MvPolynomial (Fin (d + 1)) R')
    (hH_R'_deg : H_R' ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R' D_H)
    (eH : Fin (d + 1) →₀ ℕ) (hH_unit : IsUnit (H_R'.coeff eH))
    (eΔ : Fin (d + 1) →₀ ℕ)
    (hΔ_unit : IsUnit ((hankelDiscriminant (n := n) Q_R').coeff eΔ))
    (v_R' : (MvPolynomial (Fin (N + 1)) R' ⧸ P_R') →+
      (Fin n → MvPolynomial (Fin (d + 1)) R'))
    (hv_smul_R' :
      let φ_R' : MvPolynomial (Fin (d + 1)) R' →ₐ[R']
          (MvPolynomial (Fin (N + 1)) R' ⧸ P_R') :=
        (Ideal.Quotient.mkₐ R' P_R').comp (MvPolynomial.aeval y_R')
      ∀ (a : MvPolynomial (Fin (d + 1)) R') (s : MvPolynomial (Fin (N + 1)) R' ⧸ P_R'),
        v_R' (φ_R' a * s) = a • v_R' s)
    (hv1_R' :
      let φ_R' : MvPolynomial (Fin (d + 1)) R' →ₐ[R']
          (MvPolynomial (Fin (N + 1)) R' ⧸ P_R') :=
        (Ideal.Quotient.mkₐ R' P_R').comp (MvPolynomial.aeval y_R')
      ∀ s : MvPolynomial (Fin (N + 1)) R' ⧸ P_R',
        (∑ j : Fin n, φ_R' (v_R' s j) * (Ideal.Quotient.mk P_R' zLift_R') ^ j.1) =
          φ_R' H_R' * s)
    (hv2_R' :
      let φ_R' : MvPolynomial (Fin (d + 1)) R' →ₐ[R']
          (MvPolynomial (Fin (N + 1)) R' ⧸ P_R') :=
        (Ideal.Quotient.mkₐ R' P_R').comp (MvPolynomial.aeval y_R')
      ∀ c : Fin n → MvPolynomial (Fin (d + 1)) R',
        v_R' (∑ j : Fin n, φ_R' (c j) * (Ideal.Quotient.mk P_R' zLift_R') ^ j.1) = H_R' • c)
    (hv3_R' : ∀ (α : Fin (N + 1) →₀ ℕ) (j : Fin n),
      (α.degree + D_H < j.1 →
        v_R' (Ideal.Quotient.mk P_R' (MvPolynomial.monomial α 1)) j = 0) ∧
      (j.1 ≤ α.degree + D_H →
        v_R' (Ideal.Quotient.mk P_R' (MvPolynomial.monomial α 1)) j ∈
          MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R' (α.degree + D_H - j.1)))
    (hcolon : ∀ f : MvPolynomial (Fin (N + 1)) κ,
      f * MvPolynomial.map φ (MvPolynomial.aeval y_R'
          (H_R' * hankelDiscriminant (n := n) Q_R')) ∈ P_κ.toIdeal ↔ f ∈ P_κ.toIdeal) :
    let g_κ := MvPolynomial.map φ (MvPolynomial.aeval y_R'
      (H_R' * hankelDiscriminant (n := n) Q_R'))
    ∃ Λ : (MvPolynomial (Fin (N + 1)) κ ⧸ P_κ.toIdeal) →+
        (MvPolynomial (Fin (N + 1)) κ ⧸ P_κ.toIdeal),
      Λ 1 = Ideal.Quotient.mk P_κ.toIdeal g_κ ∧
      (∀ a b, Λ (a ^ p * b) = a * Λ b) ∧
      (∀ (k : ℕ) (b : MvPolynomial (Fin (N + 1)) κ ⧸ P_κ.toIdeal),
        b ∈ P_κ.quotientGrading (p * k) →
          Λ b ∈ P_κ.quotientGrading (k + (D_H + n * (n - 1)))) := by
  let PR_R' := MvPolynomial (Fin (d + 1)) R'
  let S_R' := MvPolynomial (Fin (N + 1)) R' ⧸ P_R'
  let φ_R' : PR_R' →ₐ[R'] S_R' := (Ideal.Quotient.mkₐ R' P_R').comp (MvPolynomial.aeval y_R')
  let _ : Algebra PR_R' S_R' := φ_R'.toRingHom.toAlgebra
  let PR_κ := MvPolynomial (Fin (d + 1)) κ
  let S_κ := MvPolynomial (Fin (N + 1)) κ ⧸ P_κ.toIdeal
  let y_κ : Fin (d + 1) → MvPolynomial (Fin (N + 1)) κ := fun t ↦ MvPolynomial.map φ (y_R' t)
  have hy_κ_deg : ∀ t, y_κ t ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ 1 :=
    fun t ↦ MvPolynomial.IsHomogeneous.map (hy_R'_deg t) φ
  let φ_κ : PR_κ →ₐ[κ] S_κ := (Ideal.Quotient.mkₐ κ P_κ.toIdeal).comp (MvPolynomial.aeval y_κ)
  let _ : Algebra PR_κ S_κ := φ_κ.toRingHom.toAlgebra
  have hp2 : p ≠ 2 := by
    intro h2
    have hu : IsUnit (2 : κ) := by
      rw [← map_ofNat φ 2]
      exact h2unit.map φ
    have hzero : (2 : κ) = 0 := by
      have hp0 : (p : κ) = 0 := CharP.cast_eq_zero κ p
      rwa [h2, Nat.cast_ofNat] at hp0
    rw [hzero] at hu
    exact not_isUnit_zero hu
  let zLift_κ : MvPolynomial (Fin (N + 1)) κ := MvPolynomial.map φ zLift_R'
  let z_R' : S_R' := Ideal.Quotient.mk P_R' zLift_R'
  let z_κ : S_κ := Ideal.Quotient.mk P_κ.toIdeal zLift_κ
  have hz_κ : z_κ ∈ P_κ.quotientGrading 1 :=
    (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr
      ⟨zLift_κ, MvPolynomial.IsHomogeneous.map hzLift_R'_deg φ, rfl⟩
  let Q_κ : Polynomial PR_κ := Q_R'.map (MvPolynomial.map φ)
  have hQ_κ_mon : Q_κ.Monic := hQ_R'_mon.map _
  have hQ_κ_deg : Q_κ.natDegree = n := by
    have hu : IsUnit Q_R'.leadingCoeff := hQ_R'_mon.leadingCoeff ▸ isUnit_one
    rw [Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ hu, hQ_R'_deg]
  have hQ_κ_grad : ∀ k < n,
      Q_κ.coeff k ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ (n - k) := by
    intro k hk
    rw [Polynomial.coeff_map]
    exact MvPolynomial.IsHomogeneous.map (hQ_R'_hom k (le_of_lt hk)) φ
  let ψ_S : S_R' →+* S_κ :=
    Ideal.quotientMap P_κ.toIdeal (MvPolynomial.map φ) (hP_κ ▸ Ideal.le_comap_map)
  have hψ_φ : ∀ f : PR_R', ψ_S (φ_R' f) = φ_κ (MvPolynomial.map φ f) := fun f ↦ by
    change Ideal.quotientMap P_κ.toIdeal (MvPolynomial.map φ) (hP_κ ▸ Ideal.le_comap_map)
        (Ideal.Quotient.mk P_R' (MvPolynomial.aeval y_R' f)) =
      Ideal.Quotient.mk P_κ.toIdeal (MvPolynomial.aeval y_κ (MvPolynomial.map φ f))
    rw [Ideal.quotientMap_mk, map_aeval_eq_aeval_map]
  have hQ_κ_z : Polynomial.aeval z_κ Q_κ = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : φ_κ.toRingHom.comp (MvPolynomial.map φ) = ψ_S.comp φ_R'.toRingHom :=
      RingHom.ext fun f ↦ (hψ_φ f).symm
    change Polynomial.eval₂ (φ_κ.toRingHom.comp (MvPolynomial.map φ)) (ψ_S z_R') Q_R' = 0
    rw [hcomp, ← Polynomial.hom_eval₂]
    change ψ_S (Polynomial.eval₂ φ_R'.toRingHom z_R' Q_R') = 0
    rw [hQ_R'_aeval, map_zero]
  let H_κ : PR_κ := MvPolynomial.map φ H_R'
  have hH_κ_deg : H_κ ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ D_H :=
    MvPolynomial.IsHomogeneous.map hH_R'_deg φ
  have hH_κ_ne : H_κ ≠ 0 := by
    intro h0
    have hc : H_κ.coeff eH = 0 := by rw [h0]; rfl
    rw [MvPolynomial.coeff_map] at hc
    exact not_isUnit_zero (hc ▸ hH_unit.map φ)
  have hΔ_map : hankelDiscriminant (n := n) Q_κ =
      MvPolynomial.map φ (hankelDiscriminant (n := n) Q_R') :=
    (hankelDiscriminant_map (n := n) hQ_R'_mon (MvPolynomial.map φ)).symm
  have hΔ_κ_ne : hankelDiscriminant (n := n) Q_κ ≠ 0 := by
    intro h0
    rw [hΔ_map] at h0
    have hc : (MvPolynomial.map φ (hankelDiscriminant (n := n) Q_R')).coeff eΔ = 0 := by
      rw [h0]; rfl
    rw [MvPolynomial.coeff_map] at hc
    exact not_isUnit_zero (hc ▸ hΔ_unit.map φ)
  have hg_κ_eq : MvPolynomial.map φ (MvPolynomial.aeval y_R'
      (H_R' * hankelDiscriminant (n := n) Q_R')) =
      MvPolynomial.aeval y_κ (H_κ * hankelDiscriminant (n := n) Q_κ) := by
    rw [map_aeval_eq_aeval_map, map_mul, ← hΔ_map]
  have hH_reg : ∀ s : S_κ, algebraMap PR_κ S_κ H_κ * s = 0 → s = 0 := by
    intro s hs
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [Ideal.Quotient.eq_zero_iff_mem]
    apply (hcolon f).mp
    rw [hg_κ_eq, map_mul]
    have hfH : MvPolynomial.aeval y_κ H_κ * f ∈ P_κ.toIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact hs
    have hmul : f * (MvPolynomial.aeval y_κ H_κ *
        MvPolynomial.aeval y_κ (hankelDiscriminant (n := n) Q_κ)) =
        MvPolynomial.aeval y_κ (hankelDiscriminant (n := n) Q_κ) *
          (MvPolynomial.aeval y_κ H_κ * f) := by ring
    rw [hmul]
    exact P_κ.toIdeal.mul_mem_left _ hfH
  obtain ⟨v_κ, hv1_κ, hv2_κ, hv3_κ⟩ :=
    exists_baseChange_conductor φ P_R' P_κ hP_κ y_R' zLift_R' H_R' v_R' hv_smul_R'
      hv1_R' hv2_R' hv3_R'
  have hgradφ_κ : ∀ m f, f ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ m →
      algebraMap PR_κ S_κ f ∈ P_κ.quotientGrading m := fun m f hf ↦
    (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr
      ⟨MvPolynomial.aeval y_κ f, aeval_mem_homogeneousSubmodule y_κ hy_κ_deg hf, rfl⟩
  obtain ⟨Λ, hΛ1, hΛmul, hΛdeg⟩ :=
    exists_graded_frobenius_retraction hp2 P_κ.quotientGrading hgradφ_κ hz_κ hn_pos
      hQ_κ_mon hQ_κ_deg hQ_κ_grad hQ_κ_z hH_κ_deg hH_κ_ne hΔ_κ_ne hH_reg v_κ hv1_κ hv2_κ hv3_κ
  refine ⟨Λ, ?_, hΛmul, hΛdeg⟩
  rw [hΛ1, hg_κ_eq]
  rfl

/-- Spread out the colon equality `(P_K : g_K) = P_K` for a prime `P_K` and homogeneous `g_K ∉ P_K`
to a finite-type `ℤ`-subring `R₃ ≥ R` over which `R₃[X]/P₃` is flat and `g₃` is a non-zero-divisor
modulo `P₃` after every base change `R₃ →+* B`. -/
private theorem exists_subring_spreadOut_equal_colon
    {K : Type u} [Field K] {N D₀ : ℕ}
    (R : Subring K) [Algebra.FiniteType ℤ R]
    (P_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (P_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    [P_K.toIdeal.IsPrime]
    (hP_map : P_R.toIdeal.map (MvPolynomial.map R.subtype) = P_K.toIdeal)
    (g_K : MvPolynomial (Fin (N + 1)) K)
    (hg_K_deg : g_K ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K D₀)
    (hg_K_not_mem : g_K ∉ P_K.toIdeal) :
    ∃ (R₃ : Subring K) (_ : R ≤ R₃) (_ : Algebra.FiniteType ℤ R₃)
      (g₃ : MvPolynomial (Fin (N + 1)) R₃),
      MvPolynomial.map R₃.subtype g₃ = g_K ∧
      let P₃ : Ideal (MvPolynomial (Fin (N + 1)) R₃) :=
        P_R.toIdeal.map (MvPolynomial.map (Subring.inclusion ‹R ≤ R₃›))
      Module.Flat R₃ (MvPolynomial (Fin (N + 1)) R₃ ⧸ P₃) ∧
      ∀ (B : Type u) [CommRing B] (φ : R₃ →+* B) (f : MvPolynomial (Fin (N + 1)) B),
        f * MvPolynomial.map φ g₃ ∈ P₃.map (MvPolynomial.map φ) ↔
          f ∈ P₃.map (MvPolynomial.map φ) := by
  classical
  have hcol : P_K.toIdeal =
      (P_R.toIdeal.map (MvPolynomial.map R.subtype)).colon (Ideal.span {g_K}) := by
    rw [hP_map]
    ext f
    rw [Ideal.mem_colon_span_singleton]
    exact ⟨fun hf ↦ P_K.toIdeal.mul_mem_right g_K hf,
      fun hfg ↦ (Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance).mp hfg |>.resolve_right
        hg_K_not_mem⟩
  obtain ⟨R₁, hRR₁, _, g₁, _, hg₁_map, C₁, hC₁_map, _, hstep₁⟩ :=
    exists_subring_spreadOut_cyclic_step R P_R g_K hg_K_deg P_K hcol
  let ιR₁ : R →+* R₁ := Subring.inclusion hRR₁
  let P₁ : Ideal (MvPolynomial (Fin (N + 1)) R₁) := P_R.toIdeal.map (MvPolynomial.map ιR₁)
  obtain ⟨a₁, _, hflatP₂⟩ := exists_subring_flat_quotient R₁ P₁
  let R₂ : Subring K := R₁ ⊔ Subring.closure {(a₁ : K)⁻¹}
  have hR₁R₂ : R₁ ≤ R₂ := le_sup_left
  have _ : Algebra.FiniteType ℤ R₂ := by
    rw [show R₂ = R₁ ⊔ Subring.closure (({(a₁ : K)⁻¹} : Finset K) : Set K) by simp [R₂]]
    exact finiteType_sup_closure_finset R₁ {(a₁ : K)⁻¹}
  let ι₁₂ : R₁ →+* R₂ := Subring.inclusion hR₁R₂
  let _ : Algebra R₁ R₂ := ι₁₂.toAlgebra
  let P₂ : Ideal (MvPolynomial (Fin (N + 1)) R₂) := P₁.map (MvPolynomial.map ι₁₂)
  let C₂ : Ideal (MvPolynomial (Fin (N + 1)) R₂) := C₁.toIdeal.map (MvPolynomial.map ι₁₂)
  obtain ⟨a₂, _, hflatC₃⟩ := exists_subring_flat_quotient R₂ C₂
  let R₃ : Subring K := R₂ ⊔ Subring.closure {(a₂ : K)⁻¹}
  have hR₂R₃ : R₂ ≤ R₃ := le_sup_left
  have hRR₃ : R ≤ R₃ := hRR₁.trans (hR₁R₂.trans hR₂R₃)
  have hR₃_ft : Algebra.FiniteType ℤ R₃ := by
    rw [show R₃ = R₂ ⊔ Subring.closure (({(a₂ : K)⁻¹} : Finset K) : Set K) by simp [R₃]]
    exact finiteType_sup_closure_finset R₂ {(a₂ : K)⁻¹}
  let ι₂₃ : R₂ →+* R₃ := Subring.inclusion hR₂R₃
  let _ : Algebra R₂ R₃ := ι₂₃.toAlgebra
  let P₃ : Ideal (MvPolynomial (Fin (N + 1)) R₃) := P₂.map (MvPolynomial.map ι₂₃)
  let C₃ : Ideal (MvPolynomial (Fin (N + 1)) R₃) := C₂.map (MvPolynomial.map ι₂₃)
  have hflatP₃ : Module.Flat R₃ (MvPolynomial (Fin (N + 1)) R₃ ⧸ P₃) :=
    flat_mvPolynomial_quotient_baseChange P₂
  have hP₃_eq : P₃ = P_R.toIdeal.map (MvPolynomial.map (Subring.inclusion hRR₃)) := by
    dsimp only [P₃, P₂, P₁]
    rw [ideal_map_mvPolynomial_map, ideal_map_mvPolynomial_map]
    rfl
  have hP₃_map : P₃.map (MvPolynomial.map R₃.subtype) = P_K.toIdeal := by
    rw [hP₃_eq, ideal_map_mvPolynomial_map]
    exact hP_map
  have hC₃_map : C₃.map (MvPolynomial.map R₃.subtype) = P_K.toIdeal := by
    dsimp only [C₃, C₂]
    rw [ideal_map_mvPolynomial_map, ideal_map_mvPolynomial_map]
    exact hC₁_map
  have hC₃_eq_P₃ : C₃ = P₃ := by
    ext f
    exact (mem_ideal_iff_map_mem_of_flat (A := R₃) (B := K) Subtype.val_injective C₃
      P_K.toIdeal hC₃_map f).trans
      (mem_ideal_iff_map_mem_of_flat (A := R₃) (B := K) Subtype.val_injective P₃
        P_K.toIdeal hP₃_map f).symm
  let ι₁₃ : R₁ →+* R₃ := Subring.inclusion (hR₁R₂.trans hR₂R₃)
  refine ⟨R₃, hRR₃, hR₃_ft, MvPolynomial.map ι₁₃ g₁, ?_, hP₃_eq ▸ hflatP₃, ?_⟩
  · rw [MvPolynomial.map_map]
    exact hg₁_map
  · intro B _ φ f
    have hP_B : P₁.map (MvPolynomial.map (φ.comp ι₁₃)) =
        (P_R.toIdeal.map (MvPolynomial.map (Subring.inclusion hRR₃))).map (MvPolynomial.map φ) := by
      rw [← hP₃_eq]
      dsimp only [P₃, P₂, P₁]
      rw [ideal_map_mvPolynomial_map, ideal_map_mvPolynomial_map, ideal_map_mvPolynomial_map,
        ideal_map_mvPolynomial_map]
      rfl
    have hC_B : C₁.toIdeal.map (MvPolynomial.map (φ.comp ι₁₃)) =
        (P_R.toIdeal.map (MvPolynomial.map (Subring.inclusion hRR₃))).map (MvPolynomial.map φ) := by
      have h1 : C₁.toIdeal.map (MvPolynomial.map (φ.comp ι₁₃)) = C₃.map (MvPolynomial.map φ) := by
        dsimp only [C₃, C₂]
        rw [ideal_map_mvPolynomial_map, ideal_map_mvPolynomial_map]
        rfl
      rw [h1, hC₃_eq_P₃, hP₃_eq]
    rw [MvPolynomial.map_map]
    conv_lhs => rw [← hP_B]
    conv_rhs => rw [← hC_B]
    exact hstep₁ B (φ.comp ι₁₃) f

/-- **Spreading out graded Frobenius retractions**: for a homogeneous prime `P_K` of
`K[X₀, …, X_N]` over a characteristic-`0` field `K` with `dim(K[X]/P_K) = d + 1` defined over a
finite-type `ℤ`-subring `R ⊆ K`, there exist an enlarged finite-type `ℤ`-subring `R' ≥ R`, a
degree `D₀`, and a homogeneous `g_R' ∈ R'[X]_{D₀}` with `g_K ∉ P_K` such that over every finite
field `κ` of characteristic `p` with `φ : R' →+* κ`, multiplication by `g_κ` is injective modulo
`P_κ` and `κ[X]/P_κ` admits a graded `F_*`-linear Frobenius retraction `Λ` sending `1 ↦ mk g_κ`. -/
theorem exists_subring_spreadOut_frobenius_retraction
    {K : Type u} [Field K] [CharZero K] {N d : ℕ}
    (R : Subring K) [Algebra.FiniteType ℤ R]
    (P_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (P_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    [P_K.toIdeal.IsPrime]
    (hP_map : P_R.toIdeal.map (MvPolynomial.map R.subtype) = P_K.toIdeal)
    (hdim : ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ P_K.toIdeal) =
      ((d + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ (R' : Subring K) (_ : R ≤ R') (_ : Algebra.FiniteType ℤ R')
      (D₀ : ℕ) (g_R' : MvPolynomial (Fin (N + 1)) R')
      (_ : g_R' ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R' D₀)
      (_ : MvPolynomial.map R'.subtype g_R' ∉ P_K.toIdeal),
      let ι : R →+* R' := Subring.inclusion ‹R ≤ R'›
      let P_R' : Ideal (MvPolynomial (Fin (N + 1)) R') :=
        P_R.toIdeal.map (MvPolynomial.map ι)
      ∀ (κ : Type u) [Field κ] [Finite κ] {p : ℕ} [Fact p.Prime] [CharP κ p]
        (φ : R' →+* κ)
        (P_κ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ)),
        P_κ.toIdeal = P_R'.map (MvPolynomial.map φ) →
        let g_κ := MvPolynomial.map φ g_R'
        (∀ f : MvPolynomial (Fin (N + 1)) κ, f * g_κ ∈ P_κ.toIdeal ↔ f ∈ P_κ.toIdeal) ∧
        ∃ Λ : (MvPolynomial (Fin (N + 1)) κ ⧸ P_κ.toIdeal) →+
            (MvPolynomial (Fin (N + 1)) κ ⧸ P_κ.toIdeal),
          Λ 1 = Ideal.Quotient.mk P_κ.toIdeal g_κ ∧
          (∀ a b, Λ (a ^ p * b) = a * Λ b) ∧
          (∀ (k : ℕ) (b : MvPolynomial (Fin (N + 1)) κ ⧸ P_κ.toIdeal),
            b ∈ P_κ.quotientGrading (p * k) → Λ b ∈ P_κ.quotientGrading (k + D₀)) := by
  classical
  -- Step 1: Homogeneous Noether normalization over `K`.
  obtain ⟨s, _, y_K, hy_deg, hy_inj, hy_int, hy_grad, hdim_s⟩ :=
    exists_homogeneous_noether_normalization P_K (Ideal.IsPrime.ne_top inferInstance)
  have hs_eq : s = d + 1 := by
    have hEq := hdim_s.symm.trans hdim
    exact_mod_cast hEq
  rcases hs_eq with rfl
  -- Step 2: Homogeneous primitive element, minimal polynomial, and graded conductor over `K`.
  let PR_K := MvPolynomial (Fin (d + 1)) K
  let S_K := MvPolynomial (Fin (N + 1)) K ⧸ P_K.toIdeal
  let φ_K : PR_K →ₐ[K] S_K := (Ideal.Quotient.mkₐ K P_K.toIdeal).comp (MvPolynomial.aeval y_K)
  let _ : Algebra PR_K S_K := φ_K.toRingHom.toAlgebra
  have _ : IsScalarTower K PR_K S_K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap K S_K r = φ_K (algebraMap K PR_K r)
    exact (φ_K.commutes r).symm
  obtain ⟨zLift_K, hzLift_deg, n, hn_pos, Q_K, hQ_mon, hQ_deg, hQ_hom, hQ_aeval, hQ_sep,
      D_H, H_K, hH_deg, hH_ne, v_K, hv1_K, hv2_K, hv3_K⟩ :=
    exists_homogeneous_primitive_conductor P_K y_K hy_deg hy_inj hy_int
  -- Step 3: Hankel discriminant `Δ_K` and nonvanishing homogeneous element `g_K ∉ P_K`.
  let Δ_K : PR_K := hankelDiscriminant (n := n) Q_K
  have hΔ_ne : Δ_K ≠ 0 := by
    intro h0
    let L₀ := FractionRing PR_K
    have hsep_ne := hankelDiscriminant_ne_zero_of_separable (n := n)
      (hQ_mon.map (algebraMap PR_K L₀))
      (by rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective PR_K L₀), hQ_deg])
      hQ_sep
    rw [← hankelDiscriminant_map (n := n) hQ_mon (algebraMap PR_K L₀)] at hsep_ne
    exact hsep_ne (by rw [show hankelDiscriminant (n := n) Q_K = Δ_K from rfl, h0, map_zero])
  have hΔ_deg : Δ_K ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) K (n * (n - 1)) := by
    have h := hankelDiscriminant_mem_graded
      (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) K) hQ_mon hQ_deg 1
      (fun j hj ↦ by simpa [mul_one] using hQ_hom j (le_of_lt hj))
    rw [mul_one] at h
    exact h
  let D₀ : ℕ := D_H + n * (n - 1)
  let g_K : MvPolynomial (Fin (N + 1)) K := MvPolynomial.aeval y_K (H_K * Δ_K)
  have hg_K_deg : g_K ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K D₀ :=
    aeval_mem_homogeneousSubmodule y_K hy_deg (SetLike.mul_mem_graded hH_deg hΔ_deg)
  have hg_K_not_mem : g_K ∉ P_K.toIdeal := by
    intro hmem
    have h0 : φ_K (H_K * Δ_K) = φ_K 0 := by
      rw [map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact mul_ne_zero hH_ne hΔ_ne (hy_inj h0)
  -- Step 4–6: Spread out `(P_K : g_K) = P_K` and flatten `P₃`.
  obtain ⟨R₃, hRR₃, _, g₃, hg₃_map, hflatP₃, hstep₃⟩ :=
    exists_subring_spreadOut_equal_colon R P_R P_K hP_map g_K hg_K_deg hg_K_not_mem
  let P₃ : Ideal (MvPolynomial (Fin (N + 1)) R₃) :=
    P_R.toIdeal.map (MvPolynomial.map (Subring.inclusion hRR₃))
  -- Step 7: Monic weighted-homogeneous polynomials `F_K i` killing `mk P_K (X i)`.
  have _ : Algebra.FiniteType PR_K S_K := by
    have _ : Algebra.FiniteType K S_K :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K P_K.toIdeal)
        Ideal.Quotient.mk_surjective
    exact Algebra.FiniteType.of_restrictScalars_finiteType K PR_K S_K
  have _ : Algebra.IsIntegral PR_K S_K := ⟨hy_int⟩
  have _ : Module.Finite PR_K S_K := Algebra.IsIntegral.finite
  have hF_ex : ∀ i : Fin (N + 1), ∃ F : Polynomial PR_K, F.Monic ∧ 0 < F.natDegree ∧
      (∀ k ≤ F.natDegree,
        F.coeff k ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) K (F.natDegree - k)) ∧
      Polynomial.aeval (Ideal.Quotient.mk P_K.toIdeal (MvPolynomial.X i)) F = 0 := by
    intro i
    have hXi : Ideal.Quotient.mk P_K.toIdeal (MvPolynomial.X i) ∈ P_K.quotientGrading 1 :=
      (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr
        ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X K i, rfl⟩
    obtain ⟨F, hFm, hFh, hFa⟩ := exists_monic_homogeneous_aeval_eq_zero
      (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) K) P_K.quotientGrading hy_grad hXi
    have hFpos : 0 < F.natDegree := by
      by_contra h0
      have hdeg0 : F.natDegree = 0 := by omega
      have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hFm hdeg0
      rw [hF1, map_one] at hFa
      exact one_ne_zero hFa
    exact ⟨F, hFm, hFpos, hFh, hFa⟩
  choose F_K hF_mon hF_pos hF_hom hF_aeval using hF_ex
  -- Step 8: Adjoin finitely many coefficients and inverses to `R₃` to obtain opaque `R'`.
  have heH_ex : ∃ e : Fin (d + 1) →₀ ℕ, H_K.coeff e ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hH_ne (by ext e; simpa using hall e)
  obtain ⟨eH, heH_ne⟩ := heH_ex
  have heΔ_ex : ∃ e : Fin (d + 1) →₀ ℕ, Δ_K.coeff e ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hΔ_ne (by ext e; simpa using hall e)
  obtain ⟨eΔ, heΔ_ne⟩ := heΔ_ex
  let Box := ∀ i : Fin (N + 1), Fin ((F_K i).natDegree)
  let toExp : Box → (Fin (N + 1) →₀ ℕ) :=
    fun β ↦ Finsupp.equivFunOnFinite.symm fun i ↦ (β i).1
  let cX (p : MvPolynomial (Fin (N + 1)) K) : Finset K := p.support.image p.coeff
  let cY (p : MvPolynomial (Fin (d + 1)) K) : Finset K := p.support.image p.coeff
  let T₀ : Finset K := {(2 : K)⁻¹, (H_K.coeff eH)⁻¹, (Δ_K.coeff eΔ)⁻¹}
  let Ty : Finset K := Finset.univ.biUnion fun t : Fin (d + 1) ↦ cX (y_K t)
  let Tz : Finset K := cX zLift_K
  let TQ : Finset K := (Finset.range (n + 1)).biUnion fun k ↦ cY (Q_K.coeff k)
  let TH : Finset K := cY H_K
  let TF : Finset K := Finset.univ.biUnion fun i : Fin (N + 1) ↦
    (Finset.range ((F_K i).natDegree + 1)).biUnion fun k ↦ cY ((F_K i).coeff k)
  let Tv : Finset K := Finset.univ.biUnion fun β : Box ↦
    Finset.univ.biUnion fun j : Fin n ↦
      cY (v_K (Ideal.Quotient.mk P_K.toIdeal (MvPolynomial.monomial (toExp β) 1)) j)
  let T : Finset K := T₀ ∪ (Ty ∪ (Tz ∪ (TQ ∪ (TH ∪ (TF ∪ Tv)))))
  obtain ⟨R', hR₃R', hR'_ft, hT_sub⟩ :
      ∃ (R' : Subring K) (_ : R₃ ≤ R'), Algebra.FiniteType ℤ R' ∧ ∀ x ∈ T, x ∈ R' :=
    ⟨R₃ ⊔ Subring.closure (T : Set K), le_sup_left, finiteType_sup_closure_finset R₃ T,
      fun x hx ↦ (le_sup_right : Subring.closure (T : Set K) ≤ _) (Subring.subset_closure hx)⟩
  have hRR' : R ≤ R' := hRR₃.trans hR₃R'
  -- Step 9: Base-change flatness of `R'[X]/P_R'` and injectivity `ι_M : R'[X]/P_R' ↪ K[X]/P_K`.
  let ι₃' : R₃ →+* R' := Subring.inclusion hR₃R'
  let _ : Algebra R₃ R' := ι₃'.toAlgebra
  let ι : R →+* R' := Subring.inclusion hRR'
  let P_R' : Ideal (MvPolynomial (Fin (N + 1)) R') := P_R.toIdeal.map (MvPolynomial.map ι)
  have hP_R'_eq : P_R' = P₃.map (MvPolynomial.map ι₃') := by
    dsimp only [P_R', P₃]
    rw [ideal_map_mvPolynomial_map]
    rfl
  have _ : Module.Flat R' (MvPolynomial (Fin (N + 1)) R' ⧸ P_R') := by
    rw [hP_R'_eq]
    exact flat_mvPolynomial_quotient_baseChange P₃
  have hP_R'_map : P_R'.map (MvPolynomial.map R'.subtype) = P_K.toIdeal := by
    rw [ideal_map_mvPolynomial_map]
    exact hP_map
  let S_R' := MvPolynomial (Fin (N + 1)) R' ⧸ P_R'
  let PR_R' := MvPolynomial (Fin (d + 1)) R'
  let mapX : MvPolynomial (Fin (N + 1)) R' →+* MvPolynomial (Fin (N + 1)) K :=
    MvPolynomial.map R'.subtype
  let mapY : PR_R' →+* PR_K := MvPolynomial.map R'.subtype
  have hmapX_inj : Function.Injective mapX :=
    MvPolynomial.map_injective R'.subtype Subtype.val_injective
  have hmapY_inj : Function.Injective mapY :=
    MvPolynomial.map_injective R'.subtype Subtype.val_injective
  let ι_M : S_R' →+* S_K :=
    Ideal.quotientMap P_K.toIdeal mapX (hP_R'_map ▸ Ideal.le_comap_map)
  have hιM_inj : Function.Injective ι_M :=
    quotient_map_injective_of_flat (A := R') (B := K) Subtype.val_injective P_R' P_K.toIdeal
      hP_R'_map
  -- Step 10: Lift `y_K`, `zLift_K`, `Q_K`, `H_K`, `F_K` to `R'`.
  have hy_lift : ∀ t : Fin (d + 1), ∃ q : MvPolynomial (Fin (N + 1)) R',
      mapX q = y_K t ∧ q ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R' 1 := fun t ↦ by
    obtain ⟨q, hqm, hqh⟩ := exists_lift_mvPolynomial R' (y_K t) fun e he ↦
      hT_sub _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩)))
    exact ⟨q, hqm, hqh 1 (hy_deg t)⟩
  choose y_R' hy_R'_map hy_R'_deg using hy_lift
  have hy_eq : (fun t ↦ MvPolynomial.map R'.subtype (y_R' t)) = y_K := funext hy_R'_map
  let φ_R' : PR_R' →ₐ[R'] S_R' := (Ideal.Quotient.mkₐ R' P_R').comp (MvPolynomial.aeval y_R')
  let _ : Algebra PR_R' S_R' :=
    { algebraMap := φ_R'.toRingHom
      smul := fun r s ↦ φ_R' r * s
      commutes' := fun r s ↦ by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective s
        change Ideal.Quotient.mk P_R' _ * Ideal.Quotient.mk P_R' p =
          Ideal.Quotient.mk P_R' p * Ideal.Quotient.mk P_R' _
        rw [← map_mul, ← map_mul, mul_comm]
      smul_def' := fun _ _ ↦ rfl }
  have hιM_φ : ∀ f : PR_R', ι_M (φ_R' f) = φ_K (mapY f) := fun f ↦ by
    change Ideal.quotientMap P_K.toIdeal mapX _
        (Ideal.Quotient.mk P_R' (MvPolynomial.aeval y_R' f)) =
      Ideal.Quotient.mk P_K.toIdeal (MvPolynomial.aeval y_K (mapY f))
    rw [Ideal.quotientMap_mk, map_aeval_eq_aeval_map, hy_eq]
  obtain ⟨zLift_R', hzLift_R'_map, hzLift_R'_hom⟩ := exists_lift_mvPolynomial R' zLift_K fun e he ↦
    hT_sub _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨e, he, rfl⟩))))
  have hzLift_R'_deg : zLift_R' ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R' 1 :=
    hzLift_R'_hom 1 hzLift_deg
  obtain ⟨Q_R', hQ_R'_mon, hQ_R'_deg, hQ_R'_map, hQ_R'_hom⟩ :=
    exists_lift_monic_weighted_polynomial R' Q_K hQ_mon hQ_deg hQ_hom fun k hk e he ↦
      hT_sub _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
            Finset.mem_image.mpr ⟨e, he, rfl⟩⟩)))))
  have hQ_R'_aeval : Polynomial.aeval (Ideal.Quotient.mk P_R' zLift_R') Q_R' = 0 := by
    refine aeval_eq_zero_of_injective_map mapY ι_M hιM_inj hιM_φ Q_R' _ ?_
    rw [hQ_R'_map, Ideal.quotientMap_mk, hzLift_R'_map]
    exact hQ_aeval
  obtain ⟨H_R', hH_R'_map, hH_R'_hom⟩ := exists_lift_mvPolynomial R' H_K fun e he ↦
    hT_sub _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))))))
  have hH_R'_deg : H_R' ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R' D_H :=
    hH_R'_hom D_H hH_deg
  let Δ_R' : PR_R' := hankelDiscriminant (n := n) Q_R'
  have hΔ_R'_map : mapY Δ_R' = Δ_K := by
    change mapY (hankelDiscriminant (n := n) Q_R') = hankelDiscriminant (n := n) Q_K
    rw [hankelDiscriminant_map (n := n) hQ_R'_mon mapY, hQ_R'_map]
  have hΔ_R'_deg : Δ_R' ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R' (n * (n - 1)) := by
    have h := hankelDiscriminant_mem_graded
      (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R') hQ_R'_mon hQ_R'_deg 1
      (fun j hj ↦ by simpa [mul_one] using hQ_R'_hom j (le_of_lt hj))
    rw [mul_one] at h
    exact h
  let g_R' : MvPolynomial (Fin (N + 1)) R' := MvPolynomial.aeval y_R' (H_R' * Δ_R')
  have hg_R'_deg : g_R' ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R' D₀ :=
    aeval_mem_homogeneousSubmodule y_R' hy_R'_deg (SetLike.mul_mem_graded hH_R'_deg hΔ_R'_deg)
  have hg_R'_map : mapX g_R' = g_K := by
    dsimp only [g_R', g_K]
    rw [map_aeval_eq_aeval_map, map_mul, hH_R'_map, hΔ_R'_map, hy_eq]
  have hg_R'_not_mem : MvPolynomial.map R'.subtype g_R' ∉ P_K.toIdeal := by
    change mapX g_R' ∉ P_K.toIdeal
    rwa [hg_R'_map]
  have hg_R'_eq_g₃ : g_R' = MvPolynomial.map ι₃' g₃ := by
    apply hmapX_inj
    rw [hg_R'_map, MvPolynomial.map_map]
    exact hg₃_map.symm
  -- Lift `F_K i` to `F_R' i`.
  have hF_lift : ∀ i : Fin (N + 1), ∃ F : Polynomial PR_R', F.Monic ∧
      F.natDegree = (F_K i).natDegree ∧ F.map mapY = F_K i ∧
      Polynomial.aeval (Ideal.Quotient.mk P_R' (MvPolynomial.X i)) F = 0 := by
    intro i
    obtain ⟨F, hFm, hFd, hFmap, _⟩ :=
      exists_lift_monic_weighted_polynomial R' (F_K i) (hF_mon i) rfl (hF_hom i)
        fun k hk e he ↦ hT_sub _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
                Finset.mem_image.mpr ⟨e, he, rfl⟩⟩⟩)))))))
    refine ⟨F, hFm, hFd, hFmap, aeval_eq_zero_of_injective_map mapY ι_M hιM_inj hιM_φ F _ ?_⟩
    rw [hFmap, Ideal.quotientMap_mk, MvPolynomial.map_X]
    exact hF_aeval i
  choose F_R' hF_R'_mon hF_R'_deg hF_R'_map hF_R'_aeval using hF_lift
  -- Step 11: Construct `v_R' : S_R' →ₗ[PR_R'] (Fin n → PR_R')` using bounded monomials.
  have hspan_R' := span_bounded_monomials_eq_top P_R' y_R' F_R' hF_R'_mon
    (fun i ↦ (hF_R'_deg i).symm ▸ hF_pos i) hF_R'_aeval
  have hvBox_lift : ∀ (β : Box) (j : Fin n), ∃ w : PR_R',
      mapY w = v_K (Ideal.Quotient.mk P_K.toIdeal (MvPolynomial.monomial (toExp β) 1)) j := by
    intro β j
    obtain ⟨w, hwm, _⟩ := exists_lift_mvPolynomial R'
      (v_K (Ideal.Quotient.mk P_K.toIdeal (MvPolynomial.monomial (toExp β) 1)) j) fun e he ↦
        hT_sub _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ β,
              Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
                Finset.mem_image.mpr ⟨e, he, rfl⟩⟩⟩)))))))
    exact ⟨w, hwm⟩
  choose vBox hvBox using hvBox_lift
  have hv_ex : ∀ s : S_R', ∃ w : Fin n → PR_R', ∀ j : Fin n, mapY (w j) = v_K (ι_M s) j := by
    intro s
    obtain ⟨c, hc⟩ := hspan_R' s
    let castBox : (∀ i : Fin (N + 1), Fin ((F_R' i).natDegree)) → Box :=
      fun β i ↦ ⟨(β i).1, (hF_R'_deg i) ▸ (β i).2⟩
    refine ⟨fun j ↦ ∑ β, c β * vBox (castBox β) j, fun j ↦ ?_⟩
    rw [hc, map_sum, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hsmul : ι_M (φ_R' (c β) * Ideal.Quotient.mk P_R'
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (β i).1) 1)) =
        (mapY (c β)) •
          Ideal.Quotient.mk P_K.toIdeal (MvPolynomial.monomial (toExp (castBox β)) 1) := by
      rw [Algebra.smul_def, map_mul, hιM_φ, Ideal.quotientMap_mk,
        MvPolynomial.map_monomial, map_one]
      rfl
    rw [hsmul, v_K.map_smul, Pi.smul_apply, smul_eq_mul, map_mul, hvBox]
  choose vFun hvFun using hv_ex
  let v_R' : S_R' →+ (Fin n → PR_R') :=
    { toFun := vFun
      map_zero' := by
        funext j
        apply hmapY_inj
        rw [hvFun, map_zero, map_zero, Pi.zero_apply, Pi.zero_apply, map_zero]
      map_add' := fun s₁ s₂ ↦ by
        funext j
        apply hmapY_inj
        rw [hvFun, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add, hvFun, hvFun] }
  have hv_R'_apply : ∀ (s : S_R') (j : Fin n), mapY (v_R' s j) = v_K (ι_M s) j := hvFun
  have hv_smul_R' : ∀ (a : PR_R') (s : S_R'), v_R' (φ_R' a * s) = a • v_R' s := fun a s ↦ by
    funext j
    apply hmapY_inj
    have hrs : ι_M (φ_R' a * s) = (mapY a) • ι_M s := by
      rw [Algebra.smul_def, map_mul, hιM_φ]
      rfl
    rw [hv_R'_apply, hrs, v_K.map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul, hv_R'_apply]
  have hv1_R' : ∀ s : S_R',
      (∑ j : Fin n, φ_R' (v_R' s j) * (Ideal.Quotient.mk P_R' zLift_R') ^ j.1) =
        φ_R' H_R' * s := by
    intro s
    apply hιM_inj
    rw [map_sum, map_mul, hιM_φ, hH_R'_map]
    have hsum : ∑ j : Fin n, ι_M (φ_R' (v_R' s j) * (Ideal.Quotient.mk P_R' zLift_R') ^ j.1) =
        ∑ j : Fin n, φ_K (v_K (ι_M s) j) * (Ideal.Quotient.mk P_K.toIdeal zLift_K) ^ j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, hιM_φ, hv_R'_apply, Ideal.quotientMap_mk, hzLift_R'_map]
    rw [hsum]
    exact hv1_K (ι_M s)
  have hv2_R' : ∀ c : Fin n → PR_R',
      v_R' (∑ j : Fin n, φ_R' (c j) * (Ideal.Quotient.mk P_R' zLift_R') ^ j.1) = H_R' • c := by
    intro c
    funext k
    apply hmapY_inj
    rw [hv_R'_apply, Pi.smul_apply, smul_eq_mul, map_mul, hH_R'_map, map_sum]
    have hsum : ∑ j : Fin n, ι_M (φ_R' (c j) * (Ideal.Quotient.mk P_R' zLift_R') ^ j.1) =
        ∑ j : Fin n, φ_K (mapY (c j)) * (Ideal.Quotient.mk P_K.toIdeal zLift_K) ^ j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, hιM_φ, Ideal.quotientMap_mk, hzLift_R'_map]
    rw [hsum, hv2_K (fun j ↦ mapY (c j)), Pi.smul_apply, smul_eq_mul]
  have hv3_R' : ∀ (α : Fin (N + 1) →₀ ℕ) (j : Fin n),
      (α.degree + D_H < j.1 →
        v_R' (Ideal.Quotient.mk P_R' (MvPolynomial.monomial α 1)) j = 0) ∧
      (j.1 ≤ α.degree + D_H →
        v_R' (Ideal.Quotient.mk P_R' (MvPolynomial.monomial α 1)) j ∈
          MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R' (α.degree + D_H - j.1)) := by
    intro α j
    have hα_mem : ι_M (Ideal.Quotient.mk P_R' (MvPolynomial.monomial α 1)) ∈
        P_K.quotientGrading α.degree := by
      rw [Ideal.quotientMap_mk, MvPolynomial.map_monomial, map_one]
      exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr
        ⟨MvPolynomial.monomial α 1, MvPolynomial.isHomogeneous_monomial 1 rfl, rfl⟩
    have h3 := hv3_K α.degree _ hα_mem j
    refine ⟨fun hlt ↦ hmapY_inj (by rw [hv_R'_apply, h3.1 hlt, map_zero]), fun hle e he ↦ ?_⟩
    have hne : (v_K (ι_M (Ideal.Quotient.mk P_R' (MvPolynomial.monomial α 1))) j).coeff e ≠ 0 := by
      rw [← hv_R'_apply, MvPolynomial.coeff_map]
      exact fun h0 ↦ he (Subtype.ext h0)
    exact h3.2 hle hne
  -- Units in `R'` for `2`, `H_R'.coeff eH`, and `Δ_R'.coeff eΔ`.
  have h2unit : IsUnit (2 : R') :=
    isUnit_iff_exists_inv.mpr ⟨⟨(2 : K)⁻¹, hT_sub _ (Finset.mem_union_left _ (by simp [T₀]))⟩,
      Subtype.ext (mul_inv_cancel₀ (by norm_num : (2 : K) ≠ 0))⟩
  have hH_unit : IsUnit (H_R'.coeff eH) := by
    have hval : ((H_R'.coeff eH : R') : K) = H_K.coeff eH := by
      rw [← hH_R'_map, MvPolynomial.coeff_map]; rfl
    refine isUnit_iff_exists_inv.mpr
      ⟨⟨(H_K.coeff eH)⁻¹, hT_sub _ (Finset.mem_union_left _ (by simp [T₀]))⟩, Subtype.ext ?_⟩
    change ((H_R'.coeff eH : R') : K) * (H_K.coeff eH)⁻¹ = 1
    rw [hval, mul_inv_cancel₀ heH_ne]
  have hΔ_unit : IsUnit (Δ_R'.coeff eΔ) := by
    have hval : ((Δ_R'.coeff eΔ : R') : K) = Δ_K.coeff eΔ := by
      rw [← hΔ_R'_map, MvPolynomial.coeff_map]; rfl
    refine isUnit_iff_exists_inv.mpr
      ⟨⟨(Δ_K.coeff eΔ)⁻¹, hT_sub _ (Finset.mem_union_left _ (by simp [T₀]))⟩, Subtype.ext ?_⟩
    change ((Δ_R'.coeff eΔ : R') : K) * (Δ_K.coeff eΔ)⁻¹ = 1
    rw [hval, mul_inv_cancel₀ heΔ_ne]
  -- Step 12: Assemble the result for every finite field `κ` and `φ : R' →+* κ`.
  refine ⟨R', hRR', hR'_ft, D₀, g_R', hg_R'_deg, hg_R'_not_mem, ?_⟩
  dsimp only
  intro κ _ _ p _ _ φ P_κ hP_κ
  have hcolon : ∀ f : MvPolynomial (Fin (N + 1)) κ,
      f * MvPolynomial.map φ g_R' ∈ P_κ.toIdeal ↔ f ∈ P_κ.toIdeal := by
    intro f
    have hP_eq : P₃.map (MvPolynomial.map (φ.comp ι₃')) = P_κ.toIdeal := by
      dsimp only [P₃]
      rw [hP_κ, ideal_map_mvPolynomial_map, ideal_map_mvPolynomial_map]
      rfl
    have hg_eq : MvPolynomial.map φ g_R' = MvPolynomial.map (φ.comp ι₃') g₃ := by
      rw [hg_R'_eq_g₃, MvPolynomial.map_map]
    rw [hg_eq, ← hP_eq]
    exact hstep₃ κ (φ.comp ι₃') f
  refine ⟨hcolon, ?_⟩
  exact exists_frobenius_retraction_of_spread_data hn_pos φ h2unit P_R' P_κ hP_κ y_R' hy_R'_deg
    zLift_R' hzLift_R'_deg Q_R' hQ_R'_mon hQ_R'_deg hQ_R'_hom hQ_R'_aeval H_R' hH_R'_deg
    eH hH_unit eΔ hΔ_unit v_R' hv_smul_R' hv1_R' hv2_R' hv3_R' hcolon

end SpreadConductor

end AlgebraicGeometry
