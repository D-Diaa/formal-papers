module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.RingTheory.Jacobson.NonUnital
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import PaperLib.RingTheory.Idempotents.Peirce
import PaperLib.RingTheory.Semisimple.CentralIdempotent
import Mathlib.RingTheory.LittleWedderburn
import TauCeti.RingTheory.Idempotents.Quotient.Basic
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Wedderburn--Malcev Splitting for Finite Prime-Characteristic Rings

This module develops the Hensel/Frobenius lifting machinery and the Wedderburn--Malcev principal
theorem for finite associative rings of prime characteristic `p` (both unital and non-unital):

1. **Hensel/Frobenius lifting of finite fields modulo nil ideals
   (`ZMod.exists_algHom_lift_of_finite_field`)**: over a ring `T` equipped with a `ZMod p`-algebra
   structure (`p` prime) and a nil two-sided ideal `I`, every `ZMod p`-algebra homomorphism
   `φ : F →ₐ[ZMod p] T ⧸ I` from a finite field `F` lifts to `σ : F →ₐ[ZMod p] T`.
   The proof lifts a cyclic generator `α` of `Fˣ` to `a₀ : T`, stabilizes `b := a₀ ^ (q ^ r)` in
   the commutative subalgebra `(ZMod p)[a₀]` so that `b ^ q = b`, and uses separability of
   `X ^ q - X` (`galois_poly_separable`) to cancel the cofactor of `minpoly (ZMod p) (α : F)`.
2. **Matrix-algebra lifting modulo nil ideals
   (`ZMod.exists_algHom_lift_matrix_of_finite_field`)**: every `ZMod p`-algebra homomorphism
   `ψ : Matrix (Fin n) (Fin n) F →ₐ[ZMod p] T ⧸ I` (`n ≠ 0`) lifts to
   `Matrix (Fin n) (Fin n) F →ₐ[ZMod p] T`, via lifting the diagonal matrix units to complete
   orthogonal idempotents `e : Fin n → T`, adjusting off-diagonal corner lifts to a system of
   matrix units `Ring.IsMatrixUnits E`, reconstructing `T` via
   `Ring.IsMatrixUnits.algEquivMatrixCorner`, and lifting `F` into the `(0, 0)`-corner.
3. **Wedderburn--Malcev theorem for finite `ZMod p`-algebras and characteristic-`p` rings
   (`ZMod.exists_algHom_section_jacobson`, `ZMod.exists_subalgebra_isCompl_jacobson`,
   `ZMod.exists_subalgebra_isCompl_jacobson_galoisField`,
   `CharP.exists_subalgebra_isCompl_jacobson`,
   `ZMod.exists_subring_isCompl_jacobson_of_charP`)**: for any finite `ZMod p`-algebra `T`,
   the quotient map `T →ₐ[ZMod p] T ⧸ Ring.jacobson T` admits a `ZMod p`-algebra section `σ`,
   giving a semisimple complementary subalgebra `S` with `S ≃ₐ[ZMod p] T ⧸ Ring.jacobson T`, and
   (when `T` is nontrivial or of characteristic `p`) `S ≃ₐ[ZMod p] Π i, M_{nᵢ}(GaloisField p dᵢ)`.
4. **Non-unital finite prime-characteristic Wedderburn--Malcev
   (`ZMod.exists_nonUnitalSubring_isCompl_jacobson_of_module`,
   `ZMod.exists_nonUnitalSubring_isCompl_jacobson`)**: for a finite non-unital ring `R` killed by
   a prime `p`, embedding `R` into `Unitization (ZMod p) R` via `AddCommGroup.zmodModule`,
   splitting the unitization, and extracting the central idempotent generator
   `TwoSidedIdeal.centralIdempotent` of the augmentation kernel yields a complementary
   `NonUnitalSubring` `S` to `TauCeti.nonUnitalJacobson (ZMod p) R` that is isomorphic to
   `R ⧸ TauCeti.nonUnitalJacobson (ZMod p) R` and is either `⊥` or a nontrivial unital semisimple
   ring.
5. **Concrete `[Nontrivial]` and boundary witnesses**: instantiates Wedderburn--Malcev on
   `Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))` and on the non-unital `2 × 2` first-row matrix
   ring over `ZMod 2`, and shows `GaloisField 2 2` is not ring-isomorphic to `ZMod 2 × ZMod 2`.

## Main declarations

- `ZMod.exists_algHom_lift_of_finite_field`
- `ZMod.exists_algHom_lift_matrix_of_finite_field`
- `ZMod.exists_algHom_section_jacobson`
- `ZMod.exists_subalgebra_isCompl_jacobson`
- `ZMod.exists_subalgebra_isCompl_jacobson_galoisField`
- `CharP.exists_subalgebra_isCompl_jacobson`
- `ZMod.exists_subring_isCompl_jacobson_of_charP`
- `ZMod.isScalarTower_of_nsmul`, `ZMod.smulCommClass_of_nsmul`
- `ZMod.exists_nonUnitalSubring_isCompl_jacobson_of_module`
- `ZMod.exists_nonUnitalSubring_isCompl_jacobson`
- `ZMod.upperRowFinTwo`, `ZMod.not_isSemisimpleRing_matrix_fin_two_dualNumber_zmod_two`,
  `ZMod.exists_subalgebra_isCompl_jacobson_matrix_fin_two_dualNumber_zmod_two`,
  `ZMod.exists_nonUnitalSubring_isCompl_jacobson_upperRowFinTwo`,
  `ZMod.not_nonempty_ringEquiv_galoisField_two_two_prod`
-/

@[expose] public section

open Polynomial

universe u

/-! ### 1. Hensel/Frobenius lifting of finite fields modulo nil ideals -/

namespace ZMod

section FiniteFieldLift

private lemma pow_q_pow_sub_eq {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [CharP A p]
    {d : ℕ} (a : A) :
    ∀ k : ℕ, a ^ (p ^ d) ^ (k + 1) - a ^ (p ^ d) ^ k = (a ^ p ^ d - a) ^ (p ^ d) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := pow_q_pow_sub_eq (p := p) (d := d) a k
      calc
        a ^ (p ^ d) ^ (k + 2) - a ^ (p ^ d) ^ (k + 1)
          = a ^ ((p ^ d) ^ (k + 1) * p ^ d) - a ^ ((p ^ d) ^ k * p ^ d) := by
              rw [pow_succ (p ^ d) (k + 1), pow_succ (p ^ d) k]
        _ = (a ^ (p ^ d) ^ (k + 1)) ^ p ^ d - (a ^ (p ^ d) ^ k) ^ p ^ d := by
              rw [pow_mul, pow_mul]
        _ = (a ^ (p ^ d) ^ (k + 1) - a ^ (p ^ d) ^ k) ^ p ^ d :=
              (sub_pow_char_pow _ _ d).symm
        _ = ((a ^ p ^ d - a) ^ (p ^ d) ^ k) ^ p ^ d := by rw [ih]
        _ = (a ^ p ^ d - a) ^ (p ^ d) ^ (k + 1) := by
              rw [← pow_mul, pow_succ (p ^ d) k]

private lemma aeval_poly_surjective_of_generator {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
    {α : Fˣ} (hα : ∀ u : Fˣ, u ∈ Subgroup.zpowers α) :
    Function.Surjective (Polynomial.aeval (α : F) : (ZMod p)[X] →ₐ[ZMod p] F) := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · obtain ⟨k, hk⟩ := hα (Units.mk0 x hx)
    have hpow : ∃ n : ℕ, α ^ n = Units.mk0 x hx := by
      have hfin := orderOf_pos α
      have hmod : α ^ (k % (orderOf α : ℤ)).toNat = α ^ k := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity)),
          zpow_mod_orderOf]
      exact ⟨(k % (orderOf α : ℤ)).toNat, hmod.trans hk⟩
    obtain ⟨n, hn⟩ := hpow
    refine ⟨X ^ n, ?_⟩
    have hn' : (α : F) ^ n = x := by
      have := congrArg (fun u : Fˣ ↦ (u : F)) hn
      simpa using this
    simpa using hn'

/-- **Hensel/Frobenius lifting of finite fields modulo nil ideals**: given a prime `p`, a ring `T`
with a `ZMod p`-algebra structure, a two-sided nil ideal `I ≤ T`, a finite field `F` over `ZMod p`,
and a `ZMod p`-algebra homomorphism `φ : F →ₐ[ZMod p] T ⧸ I`, there exists a `ZMod p`-algebra
homomorphism `σ : F →ₐ[ZMod p] T` satisfying `(Ideal.Quotient.mkₐ (ZMod p) I).comp σ = φ`. -/
theorem exists_algHom_lift_of_finite_field {p : ℕ} [Fact p.Prime]
    {T : Type*} [Ring T] [Algebra (ZMod p) T]
    {I : Ideal T} [I.IsTwoSided] (hI : ∀ x ∈ I, IsNilpotent x)
    {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
    (φ : F →ₐ[ZMod p] T ⧸ I) :
    ∃ σ : F →ₐ[ZMod p] T, (Ideal.Quotient.mkₐ (ZMod p) I).comp σ = φ := by
  classical
  cases subsingleton_or_nontrivial T with
  | inl hsub =>
      refine ⟨
        { toFun := fun _ ↦ 0
          map_one' := Subsingleton.elim _ _
          map_mul' := fun _ _ ↦ Subsingleton.elim _ _
          map_zero' := rfl
          map_add' := fun _ _ ↦ Subsingleton.elim _ _
          commutes' := fun _ ↦ Subsingleton.elim _ _ },
        AlgHom.ext fun _ ↦ Subsingleton.elim _ _⟩
  | inr hnt =>
      have _ : Fintype F := Fintype.ofFinite F
      have _ : CharP F p := charP_of_injective_algebraMap' (ZMod p) p
      have _ : CharP T p :=
        charP_of_injective_algebraMap (algebraMap (ZMod p) T).injective p
      obtain ⟨d, _, hcard⟩ := FiniteField.card F p
      set q : ℕ := Fintype.card F
      have hd_pos : 0 < (d : ℕ) := d.pos
      have hq_eq : q = p ^ (d : ℕ) := hcard
      have hq_gt_one : 1 < q := Fintype.one_lt_card
      obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Fˣ)
      obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (φ (α : F))
      let A₀ := Algebra.adjoin (ZMod p) ({a₀} : Set T)
      have hnt_A₀ : Nontrivial A₀ := ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩
      have _ : CharP A₀ p :=
        charP_of_injective_algebraMap (algebraMap (ZMod p) A₀).injective p
      let a : A₀ := ⟨a₀, Algebra.subset_adjoin rfl⟩
      have ha_nil_T : IsNilpotent (a₀ ^ q - a₀) := by
        refine hI _ (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
        rw [map_sub, map_pow, ha₀, ← map_pow, ← map_sub, FiniteField.pow_card, sub_self, map_zero]
      have ha_nil : IsNilpotent (a ^ q - a) := by
        obtain ⟨m, hm⟩ := ha_nil_T
        refine ⟨m, Subtype.ext ?_⟩
        simpa [a] using hm
      obtain ⟨m, hm⟩ := ha_nil
      have hm_le : m ≤ q ^ m := by
        have h2m : m < 2 ^ m := Nat.lt_two_pow_self
        have h2q : 2 ^ m ≤ q ^ m := Nat.pow_le_pow_left hq_gt_one m
        omega
      let bA : A₀ := a ^ (q ^ m)
      have hbA_pow : bA ^ q = bA := by
        have hpow0 : (a ^ q - a) ^ (q ^ m) = 0 := by
          rw [← Nat.sub_add_cancel hm_le, pow_add, hm, mul_zero]
        have hdiff := pow_q_pow_sub_eq (p := p) (d := (d : ℕ)) a m
        rw [← hq_eq, hpow0] at hdiff
        have heq := sub_eq_zero.mp hdiff
        calc
          bA ^ q = a ^ (q ^ m * q) := (pow_mul a (q ^ m) q).symm
          _ = a ^ (q ^ (m + 1)) := by rw [pow_succ]
          _ = bA := heq
      let b : T := bA.1
      have hb_quot : Ideal.Quotient.mk I b = φ (α : F) := by
        change Ideal.Quotient.mk I (a₀ ^ (q ^ m)) = φ (α : F)
        rw [map_pow, ha₀, ← map_pow, FiniteField.pow_card_pow]
      let μ : (ZMod p)[X] := minpoly (ZMod p) (α : F)
      have hμ_dvd : μ ∣ X ^ q - X := by
        refine minpoly.dvd (ZMod p) (α : F) ?_
        rw [map_sub, map_pow, aeval_X, FiniteField.pow_card, sub_self]
      obtain ⟨g, hg⟩ := hμ_dvd
      have hsep : Separable (X ^ q - X : (ZMod p)[X]) :=
        galois_poly_separable p q (hq_eq ▸ dvd_pow_self p hd_pos.ne')
      have hcop : IsCoprime μ g := (hg ▸ hsep).isCoprime
      have hμ_nil : IsNilpotent (Polynomial.aeval bA μ) := by
        have hmemI : Polynomial.aeval b μ ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          change (Ideal.Quotient.mkₐ (ZMod p) I) (Polynomial.aeval b μ) = 0
          rw [← Polynomial.aeval_algHom_apply]
          have hmk : Ideal.Quotient.mkₐ (ZMod p) I b = φ (α : F) := hb_quot
          rw [hmk, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
        obtain ⟨k, hk⟩ := hI _ hmemI
        refine ⟨k, Subtype.ext ?_⟩
        have hval : (Polynomial.aeval bA μ : T) = Polynomial.aeval b μ :=
          (Polynomial.aeval_algHom_apply A₀.val bA μ).symm
        rw [SubmonoidClass.coe_pow, hval, hk, ZeroMemClass.coe_zero]
      obtain ⟨u, v, huv⟩ := hcop
      have hunit_add : IsUnit (Polynomial.aeval bA v * Polynomial.aeval bA g) := by
        have hsum :
            Polynomial.aeval bA u * Polynomial.aeval bA μ +
              Polynomial.aeval bA v * Polynomial.aeval bA g = 1 := by
          simpa [map_add, map_mul, map_one] using congrArg (Polynomial.aeval bA) huv
        have h1 :
            Polynomial.aeval bA v * Polynomial.aeval bA g =
              1 - Polynomial.aeval bA u * Polynomial.aeval bA μ :=
          eq_sub_of_add_eq' hsum
        rw [h1]
        exact ((Commute.all _ _).isNilpotent_mul_left hμ_nil).isUnit_one_sub
      have hg_unit : IsUnit (Polynomial.aeval bA g) := isUnit_of_mul_isUnit_right hunit_add
      have hmul_zero : Polynomial.aeval bA μ * Polynomial.aeval bA g = 0 := by
        rw [← map_mul, ← hg, map_sub, map_pow, aeval_X, hbA_pow, sub_self]
      have hμ_bA : Polynomial.aeval bA μ = 0 := hg_unit.mul_left_eq_zero.mp hmul_zero
      have hμ_b : Polynomial.aeval b μ = 0 :=
        (Polynomial.aeval_algHom_apply A₀.val bA μ).trans (congrArg Subtype.val hμ_bA)
      have hsurj := aeval_poly_surjective_of_generator (p := p) hα
      let evα : (ZMod p)[X] →ₐ[ZMod p] F := Polynomial.aeval (α : F)
      have hsurj' : Function.Surjective evα := hsurj
      have hker : ∀ P : (ZMod p)[X], P ∈ RingHom.ker (evα : (ZMod p)[X] →+* F) →
          Polynomial.aeval b P = 0 := by
        intro P hP
        change P ∈ RingHom.ker (Polynomial.aeval (R := ZMod p) (α : F)) at hP
        rw [minpoly.ker_aeval_eq_span_minpoly (A := ZMod p) (x := (α : F)),
          Ideal.mem_span_singleton] at hP
        obtain ⟨Q, rfl⟩ := hP
        rw [map_mul, hμ_b, zero_mul]
      let eQuot : ((ZMod p)[X] ⧸ RingHom.ker (evα : (ZMod p)[X] →+* F)) ≃ₐ[ZMod p] F :=
        Ideal.quotientKerAlgEquivOfSurjective hsurj'
      let σ : F →ₐ[ZMod p] T :=
        (Ideal.Quotient.liftₐ _ (Polynomial.aeval b) hker).comp eQuot.symm.toAlgHom
      refine ⟨σ, AlgHom.ext fun x ↦ ?_⟩
      obtain ⟨P, rfl⟩ := hsurj' x
      have heq_symm : eQuot.symm (evα P) = Ideal.Quotient.mk _ P :=
        Ideal.quotientKerAlgEquivOfSurjective_symm_apply hsurj' P
      change Ideal.Quotient.mk I (σ (evα P)) = φ (evα P)
      have hσP : σ (evα P) = Polynomial.aeval b P := by
        change Ideal.Quotient.liftₐ _ (Polynomial.aeval b) hker
            (eQuot.symm (evα P)) = Polynomial.aeval b P
        rw [heq_symm, Ideal.Quotient.liftₐ_apply]
        exact Ideal.Quotient.lift_mk _ _ _
      rw [hσP]
      change (Ideal.Quotient.mkₐ (ZMod p) I) (Polynomial.aeval b P) =
        φ (Polynomial.aeval (α : F) P)
      rw [← Polynomial.aeval_algHom_apply,
        show Ideal.Quotient.mkₐ (ZMod p) I b = φ (α : F) from hb_quot,
        Polynomial.aeval_algHom_apply]

end FiniteFieldLift

/-! ### 2. Matrix-algebra lifting modulo nil ideals -/

section MatrixLift

private lemma corner_val_pow_succ {T : Type*} [Ring T] {e : T} (he : IsIdempotentElem e)
    (x : he.Corner) : ∀ n : ℕ, (x ^ (n + 1)).1 = x.1 ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
      have ih := corner_val_pow_succ he x n
      calc
        (x ^ (n + 2)).1 = (x ^ (n + 1) * x).1 := by rw [pow_succ]
        _ = (x ^ (n + 1)).1 * x.1 := IsIdempotentElem.Corner.val_mul _ _
        _ = x.1 ^ (n + 1) * x.1 := by rw [ih]
        _ = x.1 ^ (n + 2) := (pow_succ x.1 (n + 1)).symm

private lemma isNilpotent_corner_of_val {T : Type*} [Ring T] {e : T} (he : IsIdempotentElem e)
    {x : he.Corner} (hx : IsNilpotent x.1) : IsNilpotent x := by
  obtain ⟨m, hm⟩ := hx
  cases m with
  | zero =>
      have h10 : (1 : T) = 0 := by simpa using hm
      have : Subsingleton T := subsingleton_of_zero_eq_one h10.symm
      exact ⟨1, Subtype.ext (Subsingleton.elim _ _)⟩
  | succ k =>
      refine ⟨k + 1, Subtype.ext ?_⟩
      rw [corner_val_pow_succ he x k, hm, IsIdempotentElem.Corner.val_zero]

private lemma exists_isMatrixUnits_lift {T S : Type*} [Ring T] [Ring S] (π : T →+* S)
    (hsurj : Function.Surjective π) (hker_nil : ∀ x ∈ RingHom.ker π, IsNilpotent x)
    {n : ℕ} [NeZero n] {F : Type*} [Field F] (ψ : Matrix (Fin n) (Fin n) F →+* S) :
    ∃ E : Fin n → Fin n → T,
      Ring.IsMatrixUnits E ∧ ∀ i j, π (E i j) = ψ (Matrix.single i j 1) := by
  have hdiag_mat : CompleteOrthogonalIdempotents (fun i : Fin n ↦ Matrix.single i i (1 : F)) :=
    (Matrix.isMatrixUnits_single (I := Fin n) (R := F)).completeOrthogonalIdempotents_diag
  obtain ⟨e, he, he_lift⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker π hker_nil
    (hdiag_mat.map ψ) (fun i ↦ ⟨(hsurj _).choose, (hsurj _).choose_spec⟩)
  have heπ (i : Fin n) : π (e i) = ψ (Matrix.single i i 1) := congrFun he_lift i
  have huv_raw : ∀ j : Fin n, ∃ u v : T,
      e 0 * u = u ∧ u * e j = u ∧ e j * v = v ∧ v * e 0 = v ∧
        π u = ψ (Matrix.single 0 j 1) ∧ π v = ψ (Matrix.single j 0 1) := by
    intro j
    obtain ⟨u₀, hu₀⟩ := hsurj (ψ (Matrix.single 0 j (1 : F)))
    obtain ⟨v₀, hv₀⟩ := hsurj (ψ (Matrix.single j 0 (1 : F)))
    refine ⟨e 0 * u₀ * e j, e j * v₀ * e 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, (he.idem 0).eq]
    · rw [mul_assoc, (he.idem j).eq]
    · rw [← mul_assoc, ← mul_assoc, (he.idem j).eq]
    · rw [mul_assoc, (he.idem 0).eq]
    · rw [map_mul, map_mul, heπ 0, heπ j, hu₀, ← map_mul, ← map_mul,
        Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul, mul_one]
    · rw [map_mul, map_mul, heπ j, heπ 0, hv₀, ← map_mul, ← map_mul,
        Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul, mul_one]
  choose u v' huv_raw using huv_raw
  have huv : ∀ j : Fin n, ∃ v : T,
      e j * v = v ∧ v * e 0 = v ∧ u j * v = e 0 ∧ v * u j = e j ∧
        π v = ψ (Matrix.single j 0 1) := by
    intro j
    obtain ⟨h0u, huj, hjv', hv'0, hπu, hπv'⟩ := huv_raw j
    have hc_mem : u j * v' j ∈ Subsemigroup.corner (e 0) :=
      (Subsemigroup.mem_corner_iff (he.idem 0)).mpr
        ⟨by rw [← mul_assoc, h0u], by rw [mul_assoc, hv'0]⟩
    let c : (he.idem 0).Corner := ⟨u j * v' j, hc_mem⟩
    have hc_sub_nil : IsNilpotent (1 - c) := by
      refine isNilpotent_corner_of_val (he.idem 0) (hker_nil _ ?_)
      rw [RingHom.mem_ker]
      change π (e 0 - u j * v' j) = 0
      rw [map_sub, map_mul, heπ 0, hπu, hπv', ← map_mul, Matrix.single_mul_single_same,
        one_mul, sub_self]
    have hc_unit : IsUnit c := by simpa using hc_sub_nil.isUnit_one_sub
    let w : (he.idem 0).Corner := ↑(hc_unit.unit⁻¹)
    have hcw : u j * v' j * w.1 = e 0 :=
      congrArg (fun z : (he.idem 0).Corner ↦ z.1) hc_unit.unit.mul_inv
    have hπc : π (u j * v' j) = π (e 0) := by
      rw [map_mul, hπu, hπv', ← map_mul, Matrix.single_mul_single_same, one_mul, heπ 0]
    have hπw : π w.1 = π (e 0) := by
      calc
        π w.1 = π (e 0 * w.1) := by rw [(he.idem 0).mul_corner_val]
        _ = π (e 0) * π w.1 := map_mul π _ _
        _ = π (u j * v' j) * π w.1 := by rw [← hπc]
        _ = π (u j * v' j * w.1) := (map_mul π _ _).symm
        _ = π (e 0) := by rw [hcw]
    let v : T := v' j * w.1
    have hjv : e j * v = v := by simp [v, ← mul_assoc, hjv']
    have hv0 : v * e 0 = v := by simp [v, mul_assoc, (he.idem 0).corner_val_mul]
    have huv0 : u j * v = e 0 := by simpa [v, mul_assoc] using hcw
    have hπv : π v = ψ (Matrix.single j 0 1) := by
      rw [map_mul, hπv', hπw, heπ 0, ← map_mul, Matrix.single_mul_single_same, mul_one]
    have hvuj_mem : v * u j ∈ Subsemigroup.corner (e j) :=
      (Subsemigroup.mem_corner_iff (he.idem j)).mpr
        ⟨by rw [← mul_assoc, hjv], by rw [mul_assoc, huj]⟩
    let q : (he.idem j).Corner := ⟨v * u j, hvuj_mem⟩
    have hq_idem : IsIdempotentElem q := by
      apply Subtype.ext
      calc
        (q * q).1 = (v * u j) * (v * u j) := rfl
        _ = v * (u j * v) * u j := by simp only [mul_assoc]
        _ = v * e 0 * u j := by rw [huv0]
        _ = q.1 := by rw [mul_assoc, h0u]
    have hq_sub_nil : IsNilpotent (q - 1) := by
      refine isNilpotent_corner_of_val (he.idem j) (hker_nil _ ?_)
      rw [RingHom.mem_ker]
      change π (v * u j - e j) = 0
      rw [map_sub, map_mul, hπv, hπu, heπ j, ← map_mul, Matrix.single_mul_single_same,
        one_mul, sub_self]
    have hq_one : q = 1 :=
      eq_of_isNilpotent_sub_of_isIdempotentElem_of_commute hq_idem IsIdempotentElem.one
        hq_sub_nil (Commute.one_right q)
    exact ⟨v, hjv, hv0, huv0, by simpa [q] using congrArg Subtype.val hq_one, hπv⟩
  choose v hv_spec using huv
  refine ⟨fun i j ↦ v i * u j, Ring.isMatrixUnits_iff.mpr ⟨fun i j l ↦ ?_,
    fun i j m l hjm ↦ ?_, ?_⟩, fun i j ↦ ?_⟩
  · calc
      (v i * u j) * (v j * u l) = v i * (u j * v j) * u l := by simp only [mul_assoc]
      _ = v i * u l := by rw [(hv_spec j).2.2.1, (hv_spec i).2.1]
  · calc
      (v i * u j) * (v m * u l)
        = v i * (u j * (e j * e m) * v m) * u l := by
            conv_lhs => rw [← (huv_raw j).2.1, ← (hv_spec m).1]
            simp only [mul_assoc]
      _ = 0 := by rw [he.ortho hjm, mul_zero, zero_mul, mul_zero, zero_mul]
  · simp_rw [fun i ↦ (hv_spec i).2.2.2.1]; exact he.complete
  · rw [map_mul, (hv_spec i).2.2.2.2, (huv_raw j).2.2.2.2.1, ← map_mul,
      Matrix.single_mul_single_same, one_mul]

/-- **Matrix-algebra lifting modulo nil ideals**: given a prime `p`, a ring `T` with a `ZMod p`-
algebra structure, a two-sided nil ideal `I ≤ T`, a positive dimension `n`, a finite field `F` over
`ZMod p`, and a `ZMod p`-algebra homomorphism `ψ : Matrix (Fin n) (Fin n) F →ₐ[ZMod p] T ⧸ I`,
there exists a lift `σ : Matrix (Fin n) (Fin n) F →ₐ[ZMod p] T` satisfying
`(Ideal.Quotient.mkₐ (ZMod p) I).comp σ = ψ`. -/
theorem exists_algHom_lift_matrix_of_finite_field {p : ℕ} [Fact p.Prime]
    {T : Type*} [Ring T] [Algebra (ZMod p) T]
    {I : Ideal T} [I.IsTwoSided] (hI : ∀ x ∈ I, IsNilpotent x)
    {n : ℕ} [NeZero n] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
    (ψ : Matrix (Fin n) (Fin n) F →ₐ[ZMod p] T ⧸ I) :
    ∃ σ : Matrix (Fin n) (Fin n) F →ₐ[ZMod p] T,
      (Ideal.Quotient.mkₐ (ZMod p) I).comp σ = ψ := by
  let π : T →ₐ[ZMod p] T ⧸ I := Ideal.Quotient.mkₐ (ZMod p) I
  have hker : ∀ x ∈ RingHom.ker (π : T →+* T ⧸ I), IsNilpotent x := fun x hx ↦
    hI x (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hx))
  obtain ⟨E, hE, hEπ⟩ := exists_isMatrixUnits_lift (π : T →+* T ⧸ I)
    Ideal.Quotient.mk_surjective hker (ψ : Matrix (Fin n) (Fin n) F →+* T ⧸ I)
  have hEπ' (i j : Fin n) : π (E i j) = ψ (Matrix.single i j 1) := hEπ i j
  let e₀ : IsIdempotentElem (E 0 0) := hE.isIdempotentElem_diag 0
  let C₀ := e₀.Corner
  let I₀ : Ideal C₀ := e₀.cornerIdeal I
  have hI₀ : ∀ x ∈ I₀, IsNilpotent x := fun x hx ↦
    isNilpotent_corner_of_val e₀ (hI x.1 ((e₀.mem_cornerIdeal I x).mp hx))
  let φ_corner : F →ₐ[ZMod p] (e₀.map (Ideal.Quotient.mk I)).Corner :=
    { toFun := fun x ↦
        ⟨ψ (Matrix.single 0 0 x),
          (Subsemigroup.mem_corner_iff (e₀.map (Ideal.Quotient.mk I))).mpr
            ⟨by
              have h00 : Ideal.Quotient.mk I (E 0 0) = ψ (Matrix.single 0 0 1) := hEπ' 0 0
              rw [h00, ← map_mul, Matrix.single_mul_single_same, one_mul],
             by
              have h00 : Ideal.Quotient.mk I (E 0 0) = ψ (Matrix.single 0 0 1) := hEπ' 0 0
              rw [h00, ← map_mul, Matrix.single_mul_single_same, mul_one]⟩⟩
      map_one' := Subtype.ext (hEπ' 0 0).symm
      map_mul' := fun x y ↦ Subtype.ext <| by
        change ψ (Matrix.single 0 0 (x * y)) = ψ (Matrix.single 0 0 x) * ψ (Matrix.single 0 0 y)
        rw [← map_mul, Matrix.single_mul_single_same]
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext <| by
        change ψ (Matrix.single 0 0 (x + y)) = ψ (Matrix.single 0 0 x) + ψ (Matrix.single 0 0 y)
        rw [Matrix.single_add, map_add]
      commutes' := fun r ↦ Subtype.ext <| by
        change ψ (Matrix.single 0 0 (algebraMap (ZMod p) F r)) =
          (algebraMap (ZMod p) (e₀.map (Ideal.Quotient.mk I)).Corner r).1
        rw [Algebra.algebraMap_eq_smul_one, ← Matrix.smul_single, map_smul,
          IsIdempotentElem.Corner.val_algebraMap]
        congr 1
        exact (hEπ' 0 0).symm }
  let φ₀ : F →ₐ[ZMod p] C₀ ⧸ I₀ :=
    (e₀.cornerQuotientAlgEquiv I (ZMod p)).symm.toAlgHom.comp φ_corner
  obtain ⟨σ₀, hσ₀⟩ := exists_algHom_lift_of_finite_field hI₀ φ₀
  have hσ₀_lift (x : F) : π ((σ₀ x).1) = ψ (Matrix.single 0 0 x) := by
    have h1 := congrArg (e₀.cornerQuotientAlgEquiv I (ZMod p)) (AlgHom.congr_fun hσ₀ x)
    have h2 :
        (e₀.cornerQuotientAlgEquiv I (ZMod p)) ((Ideal.Quotient.mkₐ (ZMod p) I₀) (σ₀ x)) =
          e₀.cornerQuotientHom I (σ₀ x) := by
      rw [Ideal.Quotient.mkₐ_eq_mk, IsIdempotentElem.cornerQuotientAlgEquiv_mk]
    have h3 : (e₀.cornerQuotientAlgEquiv I (ZMod p)) (φ₀ x) = φ_corner x := by simp [φ₀]
    rw [AlgHom.comp_apply, h2, h3] at h1
    have h4 : (e₀.cornerQuotientHom I (σ₀ x)).1 = (φ_corner x).1 := congrArg Subtype.val h1
    rw [IsIdempotentElem.val_cornerQuotientHom] at h4
    exact h4
  let Φ : T ≃ₐ[ZMod p] Matrix (Fin n) (Fin n) C₀ :=
    hE.algEquivMatrixCorner (k := ZMod p) 0
  let σ : Matrix (Fin n) (Fin n) F →ₐ[ZMod p] T :=
    Φ.symm.toAlgHom.comp σ₀.mapMatrix
  refine ⟨σ, AlgHom.ext fun M ↦ ?_⟩
  have hterm (i j : Fin n) :
      π (E i 0 * (σ₀ (M i j)).1 * E 0 j) = ψ (Matrix.single i j (M i j)) := by
    rw [map_mul, map_mul, hEπ', hσ₀_lift, hEπ', ← map_mul, ← map_mul,
      Matrix.single_mul_single_same, one_mul, Matrix.single_mul_single_same, mul_one]
  change π (∑ i : Fin n, ∑ j : Fin n, E i 0 * (σ₀ (M i j)).1 * E 0 j) = ψ M
  rw [map_sum]
  simp_rw [map_sum, hterm, ← map_sum, ← Matrix.matrix_eq_sum_single M]

end MatrixLift

/-! ### 3. Wedderburn--Malcev splitting for finite `ZMod p`-algebras and `CharP` rings -/

section UnitalWedderburnMalcev

private theorem isNilpotent_of_mem_jacobson_of_finite {T : Type*} [Ring T] [Finite T]
    {x : T} (hx : x ∈ Ring.jacobson T) : IsNilpotent x := by
  have : IsArtinianRing T := isArtinianRing_iff.mpr isArtinian_of_finite
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson T
  refine ⟨m, ?_⟩
  have hmem : x ^ m ∈ Ring.jacobson T ^ m := Ideal.pow_mem_pow hx m
  rw [hm] at hmem
  exact (Ideal.mem_bot (R := T)).mp hmem

private lemma finite_of_module_finite_zmod {p : ℕ} (D : Type*) [AddCommMonoid D]
    [Module (ZMod p) D] [Module.Finite (ZMod p) D] [Finite (ZMod p)] : Finite D := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ZMod p) (M := D)
  have hsurj : Function.Surjective (Fintype.linearCombination (ZMod p) (fun x : s ↦ (x : D))) := by
    intro x
    have hx : x ∈ Submodule.span (ZMod p) (s : Set D) := hs ▸ Submodule.mem_top
    rw [← Subtype.range_coe (s := (s : Set D)), Finsupp.mem_span_range_iff_exists_finsupp] at hx
    obtain ⟨c, hc⟩ := hx
    refine ⟨fun i ↦ c i, ?_⟩
    rw [Fintype.linearCombination_apply]
    simpa [Finsupp.sum_fintype] using hc
  exact Finite.of_surjective _ hsurj

private theorem exists_algEquiv_pi_matrix_galoisField {p : ℕ} [Fact p.Prime]
    {Q : Type u} [Ring Q] [Finite Q] [Algebra (ZMod p) Q] [IsSemisimpleRing Q] :
    ∃ (t : ℕ) (n d : Fin t → ℕ),
      (∀ i, NeZero (n i)) ∧ (∀ i, 1 ≤ d i) ∧
        Nonempty (Q ≃ₐ[ZMod p] Π i, Matrix (Fin (n i)) (Fin (n i)) (GaloisField p (d i))) := by
  classical
  have _ : Module.Finite (ZMod p) Q := Module.Finite.of_finite
  obtain ⟨t, D, n, hD, hAlg, hFin, hn, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite (ZMod p) Q
  have hD_fin (i : Fin t) : Finite (D i) := by
    let _ := hD i
    let _ := hAlg i
    let _ := hFin i
    exact finite_of_module_finite_zmod (p := p) (D i)
  have hD_card (i : Fin t) :
      ∃ d : ℕ+, Nat.Prime p ∧ Nat.card (D i) = p ^ (d : ℕ) := by
    let _ : DivisionRing (D i) := hD i
    have _ : Finite (D i) := hD_fin i
    let _ : Field (D i) := littleWedderburn (D i)
    let _ : Algebra (ZMod p) (D i) := hAlg i
    have _ : CharP (D i) p := charP_of_injective_algebraMap' (ZMod p) p
    let _ : Fintype (D i) := Fintype.ofFinite (D i)
    obtain ⟨d, hp, hcard⟩ := FiniteField.card (D i) p
    exact ⟨d, hp, by rw [Nat.card_eq_fintype_card]; exact hcard⟩
  choose d hd using hD_card
  let φ (i : Fin t) : D i ≃ₐ[ZMod p] GaloisField p (d i : ℕ) :=
    let _ : DivisionRing (D i) := hD i
    let _ : Finite (D i) := hD_fin i
    let _ : Field (D i) := littleWedderburn (D i)
    let _ : Algebra (ZMod p) (D i) := hAlg i
    GaloisField.algEquivGaloisField p (d i : ℕ) (hd i).2
  let e_gal :
      (Π i, Matrix (Fin (n i)) (Fin (n i)) (D i)) ≃ₐ[ZMod p]
        (Π i, Matrix (Fin (n i)) (Fin (n i)) (GaloisField p (d i : ℕ))) :=
    AlgEquiv.piCongrRight fun i ↦ by
      let _ := hD i
      let _ := hAlg i
      exact (φ i).mapMatrix
  exact ⟨t, n, fun i ↦ (d i : ℕ), hn, fun i ↦ (d i).pos, ⟨e.trans e_gal⟩⟩

/-- **Wedderburn--Malcev section theorem** for finite `ZMod p`-algebras: for a prime `p` and a
finite `ZMod p`-algebra `T`, the canonical projection `T →ₐ[ZMod p] T ⧸ Ring.jacobson T` admits a
`ZMod p`-algebra section `σ`. -/
theorem exists_algHom_section_jacobson {p : ℕ} [Fact p.Prime]
    {T : Type u} [Ring T] [Finite T] [Algebra (ZMod p) T] :
    ∃ σ : (T ⧸ Ring.jacobson T) →ₐ[ZMod p] T,
      (Ideal.Quotient.mkₐ (ZMod p) (Ring.jacobson T)).comp σ = AlgHom.id _ _ := by
  classical
  let J := Ring.jacobson T
  let Q := T ⧸ J
  let π : T →ₐ[ZMod p] Q := Ideal.Quotient.mkₐ (ZMod p) J
  have hJ_nil : ∀ x ∈ J, IsNilpotent x := fun _ hx ↦ isNilpotent_of_mem_jacobson_of_finite hx
  have hker : ∀ x ∈ RingHom.ker (π : T →+* Q), IsNilpotent x := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    exact hJ_nil x (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have _ : Finite Q := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have _ : IsArtinianRing Q := isArtinianRing_iff.mpr isArtinian_of_finite
  have _ : IsSemisimpleRing Q :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson T)
  obtain ⟨t, n, d, hn, _, ⟨e⟩⟩ := exists_algEquiv_pi_matrix_galoisField (p := p) (Q := Q)
  let A (i : Fin t) := Matrix (Fin (n i)) (Fin (n i)) (GaloisField p (d i))
  have hdiag_prod : CompleteOrthogonalIdempotents (fun i : Fin t ↦ Pi.single i (1 : A i)) :=
    CompleteOrthogonalIdempotents.single A
  have hdiag_quot : CompleteOrthogonalIdempotents
      (fun i : Fin t ↦ e.symm (Pi.single i (1 : A i))) :=
    hdiag_prod.map (e.symm : (Π i, A i) →+* Q)
  obtain ⟨c, hc, hc_lift⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker
    (π : T →+* Q) hker hdiag_quot (fun i ↦ ⟨(Ideal.Quotient.mk_surjective _).choose,
      (Ideal.Quotient.mk_surjective _).choose_spec⟩)
  have hcπ (i : Fin t) : π (c i) = e.symm (Pi.single i (1 : A i)) := congrFun hc_lift i
  have hlift_factor : ∀ i : Fin t, ∃ σᵢ : A i →ₐ[ZMod p] (hc.idem i).Corner,
      ∀ a : A i, π ((σᵢ a).1) = e.symm (Pi.single i a) := by
    intro i
    let eᵢ := hc.idem i
    let Iᵢ : Ideal eᵢ.Corner := eᵢ.cornerIdeal J
    have hIᵢ : ∀ x ∈ Iᵢ, IsNilpotent x := fun x hx ↦
      isNilpotent_corner_of_val eᵢ (hJ_nil x.1 ((eᵢ.mem_cornerIdeal J x).mp hx))
    let ψ_corner : A i →ₐ[ZMod p] (eᵢ.map (Ideal.Quotient.mk J)).Corner :=
      { toFun := fun a ↦
          ⟨e.symm (Pi.single i a),
            (Subsemigroup.mem_corner_iff (eᵢ.map (Ideal.Quotient.mk J))).mpr
              ⟨by
                change π (c i) * e.symm (Pi.single i a) = e.symm (Pi.single i a)
                rw [hcπ i, ← map_mul, ← Pi.single_mul, one_mul],
               by
                change e.symm (Pi.single i a) * π (c i) = e.symm (Pi.single i a)
                rw [hcπ i, ← map_mul, ← Pi.single_mul, mul_one]⟩⟩
        map_one' := Subtype.ext (hcπ i).symm
        map_mul' := fun a b ↦ Subtype.ext <| by
          change e.symm (Pi.single i (a * b)) =
            e.symm (Pi.single i a) * e.symm (Pi.single i b)
          rw [← map_mul, ← Pi.single_mul]
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b ↦ Subtype.ext <| by
          change e.symm (Pi.single i (a + b)) =
            e.symm (Pi.single i a) + e.symm (Pi.single i b)
          rw [Pi.single_add, map_add]
        commutes' := fun r ↦ Subtype.ext <| by
          change e.symm (Pi.single i (algebraMap (ZMod p) (A i) r)) =
            (algebraMap (ZMod p) (eᵢ.map (Ideal.Quotient.mk J)).Corner r).1
          have hsmul : Pi.single i (r • (1 : A i)) = r • Pi.single i (1 : A i) := by
            funext j
            by_cases hj : j = i
            · subst hj; simp
            · simp [hj]
          rw [Algebra.algebraMap_eq_smul_one, hsmul, map_smul,
            IsIdempotentElem.Corner.val_algebraMap]
          congr 1
          exact (hcπ i).symm }
    let ψᵢ : A i →ₐ[ZMod p] eᵢ.Corner ⧸ Iᵢ :=
      (eᵢ.cornerQuotientAlgEquiv J (ZMod p)).symm.toAlgHom.comp ψ_corner
    have _ : NeZero (n i) := hn i
    obtain ⟨σᵢ, hσᵢ⟩ := exists_algHom_lift_matrix_of_finite_field hIᵢ ψᵢ
    refine ⟨σᵢ, fun a ↦ ?_⟩
    have h1 := congrArg (eᵢ.cornerQuotientAlgEquiv J (ZMod p)) (AlgHom.congr_fun hσᵢ a)
    have h2 :
        (eᵢ.cornerQuotientAlgEquiv J (ZMod p)) ((Ideal.Quotient.mkₐ (ZMod p) Iᵢ) (σᵢ a)) =
          eᵢ.cornerQuotientHom J (σᵢ a) := by
      rw [Ideal.Quotient.mkₐ_eq_mk, IsIdempotentElem.cornerQuotientAlgEquiv_mk]
    have h3 : (eᵢ.cornerQuotientAlgEquiv J (ZMod p)) (ψᵢ a) = ψ_corner a := by
      simp [ψᵢ]
    rw [AlgHom.comp_apply, h2, h3] at h1
    have h4 : (eᵢ.cornerQuotientHom J (σᵢ a)).1 = (ψ_corner a).1 := congrArg Subtype.val h1
    rw [IsIdempotentElem.val_cornerQuotientHom] at h4
    exact h4
  choose σᵢ hσᵢ using hlift_factor
  let f : (Π i, A i) →ₐ[ZMod p] T :=
    { toFun := fun x ↦ ∑ i : Fin t, (σᵢ i (x i)).1
      map_one' := by
        simp only [Pi.one_apply, map_one, IsIdempotentElem.Corner.val_one]
        exact hc.complete
      map_mul' := fun x y ↦ by
        simp only [Pi.mul_apply, map_mul, IsIdempotentElem.Corner.val_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        rw [Finset.sum_eq_single i]
        · intro j _ hji
          calc
            (σᵢ i (x i)).1 * (σᵢ j (y j)).1
              = ((σᵢ i (x i)).1 * c i) * (c j * (σᵢ j (y j)).1) := by
                  rw [(hc.idem i).corner_val_mul, (hc.idem j).mul_corner_val]
            _ = (σᵢ i (x i)).1 * (c i * c j) * (σᵢ j (y j)).1 := by simp only [mul_assoc]
            _ = 0 := by rw [hc.ortho hji.symm, mul_zero, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, map_add, IsIdempotentElem.Corner.val_add, Finset.sum_add_distrib]
      commutes' := fun r ↦ by
        calc
          ∑ i : Fin t, (σᵢ i (algebraMap (ZMod p) (Π j, A j) r i)).1
            = ∑ i : Fin t, (algebraMap (ZMod p) (hc.idem i).Corner r).1 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                change (σᵢ i (algebraMap (ZMod p) (A i) r)).1 = _
                rw [AlgHom.commutes]
          _ = ∑ i : Fin t, r • c i := by
                refine Finset.sum_congr rfl fun i _ ↦ IsIdempotentElem.Corner.val_algebraMap r
          _ = r • ∑ i : Fin t, c i := (Finset.smul_sum).symm
          _ = algebraMap (ZMod p) T r := by
                rw [hc.complete, Algebra.algebraMap_eq_smul_one] }
  refine ⟨f.comp e.toAlgHom, AlgHom.ext fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.symm.surjective q
  change π (f (e (e.symm x))) = e.symm x
  rw [e.apply_symm_apply]
  change π (∑ i : Fin t, (σᵢ i (x i)).1) = e.symm x
  rw [map_sum]
  simp_rw [hσᵢ, ← map_sum, Finset.univ_sum_single]

/-- **Wedderburn--Malcev splitting** for finite `ZMod p`-algebras: for a prime `p` and a finite
`ZMod p`-algebra `T`, there exists a semisimple `ZMod p`-subalgebra `S : Subalgebra (ZMod p) T`
complementing `Ring.jacobson T` as a `ZMod p`-submodule and isomorphic to `T ⧸ Ring.jacobson T`. -/
theorem exists_subalgebra_isCompl_jacobson {p : ℕ} [Fact p.Prime]
    {T : Type u} [Ring T] [Finite T] [Algebra (ZMod p) T] :
    ∃ S : Subalgebra (ZMod p) T,
      IsCompl (Subalgebra.toSubmodule S) ((Ring.jacobson T).restrictScalars (ZMod p)) ∧
        Nonempty (S ≃ₐ[ZMod p] T ⧸ Ring.jacobson T) ∧ IsSemisimpleRing S := by
  obtain ⟨σ, hσ⟩ := exists_algHom_section_jacobson (p := p) (T := T)
  let π : T →ₐ[ZMod p] T ⧸ Ring.jacobson T := Ideal.Quotient.mkₐ (ZMod p) (Ring.jacobson T)
  have hσ_inj : Function.Injective σ :=
    Function.LeftInverse.injective (AlgHom.congr_fun hσ)
  let eQS : (T ⧸ Ring.jacobson T) ≃ₐ[ZMod p] σ.range :=
    AlgEquiv.ofBijective σ.rangeRestrict
      ⟨fun x y hxy ↦ hσ_inj (congrArg Subtype.val hxy), σ.rangeRestrict_surjective⟩
  have hQ_fin : Finite (T ⧸ Ring.jacobson T) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hQ_art : IsArtinianRing (T ⧸ Ring.jacobson T) :=
    isArtinianRing_iff.mpr isArtinian_of_finite
  have hQ_ss : IsSemisimpleRing (T ⧸ Ring.jacobson T) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson T)
  have hS_ss : IsSemisimpleRing σ.range := eQS.toRingEquiv.isSemisimpleRing
  refine ⟨σ.range, ⟨Submodule.disjoint_def.mpr fun x hxS hxJ ↦ ?_, codisjoint_iff.mpr ?_⟩,
    ⟨eQS.symm⟩, hS_ss⟩
  · obtain ⟨y, rfl⟩ := hxS
    have hy0 : y = 0 := by
      calc
        y = π (σ y) := (AlgHom.congr_fun hσ y).symm
        _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxJ
    rw [hy0, map_zero]
  · rw [eq_top_iff]
    intro x _
    refine Submodule.mem_sup.mpr ⟨σ (π x), ⟨π x, rfl⟩, x - σ (π x), ?_, add_sub_cancel _ _⟩
    rw [Submodule.restrictScalars_mem, ← Ideal.Quotient.eq_zero_iff_mem]
    have hπσ : π (σ (π x)) = π x := AlgHom.congr_fun hσ (π x)
    change π (x - σ (π x)) = 0
    rw [map_sub, hπσ, sub_self]

/-- **Wedderburn--Malcev splitting with Galois-field Wedderburn decomposition**: when `T` is a
nontrivial finite `ZMod p`-algebra (`p` prime), the complementary semisimple subalgebra `S`
decomposes as a nonempty finite direct product of matrix algebras over finite fields
`GaloisField p (d i)` (`1 ≤ t`, `1 ≤ n i`, `1 ≤ d i`). -/
theorem exists_subalgebra_isCompl_jacobson_galoisField {p : ℕ} [Fact p.Prime]
    {T : Type u} [Ring T] [Finite T] [Nontrivial T] [Algebra (ZMod p) T] :
    ∃ S : Subalgebra (ZMod p) T,
      IsCompl (Subalgebra.toSubmodule S) ((Ring.jacobson T).restrictScalars (ZMod p)) ∧
        Nonempty (S ≃ₐ[ZMod p] T ⧸ Ring.jacobson T) ∧ IsSemisimpleRing S ∧
        ∃ (t : ℕ) (n d : Fin t → ℕ),
          1 ≤ t ∧ (∀ i, 1 ≤ n i) ∧ (∀ i, 1 ≤ d i) ∧
            Nonempty (S ≃ₐ[ZMod p]
              Π i, Matrix (Fin (n i)) (Fin (n i)) (GaloisField p (d i))) := by
  obtain ⟨S, hcompl, ⟨eS⟩, hS_ss⟩ := exists_subalgebra_isCompl_jacobson (p := p) (T := T)
  have _ : IsSemisimpleRing S := hS_ss
  obtain ⟨t, n, d, hn, hd, ⟨eG⟩⟩ := exists_algEquiv_pi_matrix_galoisField (p := p) (Q := S)
  have ht : 1 ≤ t := by
    by_contra ht0
    have ht_zero : t = 0 := Nat.lt_one_iff.mp (not_le.mp ht0)
    subst ht_zero
    have _ : Subsingleton (Π i : Fin 0, Matrix (Fin (n i)) (Fin (n i)) (GaloisField p (d i))) :=
      inferInstance
    have _ : Subsingleton S := eG.toEquiv.subsingleton
    have _ : Subsingleton (T ⧸ Ring.jacobson T) := eS.symm.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton (T ⧸ Ring.jacobson T)
  exact ⟨S, hcompl, ⟨eS⟩, hS_ss, t, n, d, ht,
    fun i ↦ Nat.one_le_iff_ne_zero.mpr (NeZero.ne (n i)), hd, ⟨eG⟩⟩

end UnitalWedderburnMalcev

end ZMod

namespace CharP

/-- **Characteristic-`p` Wedderburn--Malcev splitting** for a finite ring `T` of prime
characteristic `p`, equipping `T` with its canonical `ZMod p`-algebra structure
`ZMod.algebra T p`. -/
theorem exists_subalgebra_isCompl_jacobson {p : ℕ} [Fact p.Prime]
    {T : Type u} [Ring T] [Finite T] [CharP T p] :
    let _ := ZMod.algebra T p
    ∃ S : Subalgebra (ZMod p) T,
      IsCompl (Subalgebra.toSubmodule S) ((Ring.jacobson T).restrictScalars (ZMod p)) ∧
        Nonempty (S ≃ₐ[ZMod p] T ⧸ Ring.jacobson T) ∧ IsSemisimpleRing S ∧
        ∃ (t : ℕ) (n d : Fin t → ℕ),
          1 ≤ t ∧ (∀ i, 1 ≤ n i) ∧ (∀ i, 1 ≤ d i) ∧
            Nonempty (S ≃ₐ[ZMod p]
              Π i, Matrix (Fin (n i)) (Fin (n i)) (GaloisField p (d i))) := by
  let _ := ZMod.algebra T p
  have _ : Nontrivial T := ⟨⟨1, 0, fun h10 ↦ (Fact.out : p.Prime).ne_one <| by
    have hcast : ((1 : ℕ) : T) = 0 := by simpa using h10
    exact Nat.dvd_one.mp ((CharP.cast_eq_zero_iff T p 1).mp hcast)⟩⟩
  exact ZMod.exists_subalgebra_isCompl_jacobson_galoisField

end CharP

namespace ZMod

/-- **Subring form of Wedderburn--Malcev** for a finite ring `T` of prime characteristic `p`:
there exists a semisimple subring `S : Subring T` complementing `Ring.jacobson T` as an additive
subgroup, ring-isomorphic to `T ⧸ Ring.jacobson T` and to a nonempty finite product of matrix
rings over Galois fields `GaloisField p (d i)`. -/
theorem exists_subring_isCompl_jacobson_of_charP {p : ℕ} [Fact p.Prime]
    {T : Type u} [Ring T] [Finite T] [CharP T p] :
    ∃ S : Subring T,
      IsCompl S.toAddSubgroup (Ring.jacobson T).toAddSubgroup ∧
        Nonempty (S ≃+* T ⧸ Ring.jacobson T) ∧ IsSemisimpleRing S ∧
        ∃ (t : ℕ) (n d : Fin t → ℕ),
          1 ≤ t ∧ (∀ i, 1 ≤ n i) ∧ (∀ i, 1 ≤ d i) ∧
            Nonempty (S ≃+*
              Π i, Matrix (Fin (n i)) (Fin (n i)) (GaloisField p (d i))) := by
  let _ := ZMod.algebra T p
  obtain ⟨S, hcompl, ⟨eS⟩, hS_ss, t, n, d, ht, hn, hd, ⟨eG⟩⟩ :=
    CharP.exists_subalgebra_isCompl_jacobson (p := p) (T := T)
  refine ⟨S.toSubring, ⟨AddSubgroup.disjoint_def.mpr fun {x} hxS hxJ ↦ ?_, codisjoint_iff.mpr ?_⟩,
    ⟨eS.toRingEquiv⟩, hS_ss, t, n, d, ht, hn, hd, ⟨eG.toRingEquiv⟩⟩
  · exact Submodule.disjoint_def.mp hcompl.disjoint x hxS hxJ
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ Subalgebra.toSubmodule S ⊔ (Ring.jacobson T).restrictScalars (ZMod p) := by
      rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨s, hs, j, hj, rfl⟩ := Submodule.mem_sup.mp hx
    exact AddSubgroup.add_mem_sup hs hj

/-! ### 4. Non-unital finite prime-characteristic Wedderburn--Malcev -/

section NonUnitalWedderburnMalcev

/-- Any non-unital ring `R` killed by `n ≠ 0` satisfies `IsScalarTower (ZMod n) R R` under
`AddCommGroup.zmodModule`. -/
theorem isScalarTower_of_nsmul {n : ℕ} [NeZero n] {R : Type*} [NonUnitalRing R]
    (hn : ∀ r : R, n • r = 0) :
    let _ := AddCommGroup.zmodModule hn
    IsScalarTower (ZMod n) R R := by
  let _ := AddCommGroup.zmodModule hn
  refine ⟨fun c x y ↦ ?_⟩
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
  change ((k : ZMod n) • x) * y = (k : ZMod n) • (x * y)
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  induction k with
  | zero => simp
  | succ k ih => simp [add_nsmul, add_mul, ih]

/-- Any non-unital ring `R` killed by `n ≠ 0` satisfies `SMulCommClass (ZMod n) R R` under
`AddCommGroup.zmodModule`. -/
theorem smulCommClass_of_nsmul {n : ℕ} [NeZero n] {R : Type*} [NonUnitalRing R]
    (hn : ∀ r : R, n • r = 0) :
    let _ := AddCommGroup.zmodModule hn
    SMulCommClass (ZMod n) R R := by
  let _ := AddCommGroup.zmodModule hn
  refine ⟨fun c x y ↦ ?_⟩
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
  change (k : ZMod n) • (x * y) = x * ((k : ZMod n) • y)
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  induction k with
  | zero => simp
  | succ k ih => simp [add_nsmul, mul_add, ih]

private def unitizationSlice {p : ℕ} {R : Type u} [NonUnitalRing R] [Module (ZMod p) R]
    [IsScalarTower (ZMod p) R R] [SMulCommClass (ZMod p) R R]
    (S_T : Subalgebra (ZMod p) (Unitization (ZMod p) R)) : NonUnitalSubring R where
  carrier := {a : R | (a : Unitization (ZMod p) R) ∈ S_T}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb ↦ by
    change ((a + b : R) : Unitization (ZMod p) R) ∈ S_T
    rw [Unitization.inr_add]
    exact S_T.add_mem ha hb
  neg_mem' := fun {a} ha ↦ by
    change ((-a : R) : Unitization (ZMod p) R) ∈ S_T
    rw [Unitization.inr_neg]
    exact S_T.neg_mem ha
  mul_mem' := fun {a b} ha hb ↦ by
    change ((a * b : R) : Unitization (ZMod p) R) ∈ S_T
    rw [Unitization.inr_mul]
    exact S_T.mul_mem ha hb

private lemma nonUnitalSubring_isCompl_of_unitization {p : ℕ} [Fact p.Prime]
    {R : Type u} [NonUnitalRing R] [Module (ZMod p) R]
    [IsScalarTower (ZMod p) R R] [SMulCommClass (ZMod p) R R]
    (S_T : Subalgebra (ZMod p) (Unitization (ZMod p) R))
    (hcompl_T : IsCompl (Subalgebra.toSubmodule S_T)
      ((Ring.jacobson (Unitization (ZMod p) R)).restrictScalars (ZMod p))) :
    IsCompl (unitizationSlice S_T).toAddSubgroup
        (AddSubgroup.ofClass (TauCeti.nonUnitalJacobson (ZMod p) R)) ∧
      Nonempty (unitizationSlice S_T ≃+* R ⧸ TauCeti.nonUnitalJacobson (ZMod p) R) := by
  let S := unitizationSlice S_T
  let T := Unitization (ZMod p) R
  let J_R := TauCeti.nonUnitalJacobson (ZMod p) R
  let J_T := Ring.jacobson T
  have hJT_fst : ∀ x ∈ J_T, x.fst = 0 := fun x hx ↦ by
    have _ : RingHomSurjective (Unitization.fstHom (ZMod p) R).toRingHom :=
      ⟨fun r ↦ ⟨Unitization.inl r, Unitization.fst_inl R r⟩⟩
    have hmem := Ring.le_comap_jacobson (Unitization.fstHom (ZMod p) R).toRingHom hx
    simpa [IsSemisimpleRing.jacobson_eq_bot] using hmem
  have hcompl_S : IsCompl S.toAddSubgroup (AddSubgroup.ofClass J_R) := by
    refine ⟨AddSubgroup.disjoint_def.mpr fun {a} haS haJ ↦ ?_, codisjoint_iff.mpr ?_⟩
    · exact Unitization.inr_injective (Submodule.disjoint_def.mp hcompl_T.disjoint _
        (haS : (a : T) ∈ Subalgebra.toSubmodule S_T)
        ((TauCeti.mem_nonUnitalJacobson (ZMod p) R).mp haJ))
    · rw [eq_top_iff]
      intro a _
      have ha_top : (a : T) ∈ Subalgebra.toSubmodule S_T ⊔ J_T.restrictScalars (ZMod p) := by
        rw [hcompl_T.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨sT, hsT, jT, hjT, hsj⟩ := Submodule.mem_sup.mp ha_top
      have hj_fst : jT.fst = 0 := hJT_fst jT hjT
      have hs_fst : sT.fst = 0 := by
        have hsum_fst := congrArg (fun z : T ↦ z.fst) hsj
        simp only [Unitization.fst_add, Unitization.fst_inr, hj_fst, add_zero] at hsum_fst
        exact hsum_fst
      have hs_eq : (sT.snd : T) = sT := Unitization.ext hs_fst.symm rfl
      have hj_eq : (jT.snd : T) = jT := Unitization.ext hj_fst.symm rfl
      have hsS : sT.snd ∈ S := by change (sT.snd : T) ∈ S_T; rw [hs_eq]; exact hsT
      have hjR : jT.snd ∈ J_R := (TauCeti.mem_nonUnitalJacobson (ZMod p) R).mpr (hj_eq ▸ hjT)
      have ha_eq : sT.snd + jT.snd = a := by
        simpa using congrArg (fun z : T ↦ z.snd) hsj
      exact ha_eq ▸ AddSubgroup.add_mem_sup hsS hjR
  let qMap : S →ₙ+* R ⧸ J_R :=
    (TwoSidedIdeal.Quotient.mk J_R).comp (NonUnitalSubringClass.subtype S)
  have hqMap_bij : Function.Bijective qMap := by
    refine ⟨(injective_iff_map_eq_zero qMap).mpr fun a ha ↦ ?_, fun q ↦ ?_⟩
    · exact Subtype.ext (AddSubgroup.disjoint_def.mp hcompl_S.disjoint a.2
        ((TwoSidedIdeal.Quotient.eq_zero_iff_mem).mp ha))
    · obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective J_R q
      have ha_top : a ∈ S.toAddSubgroup ⊔ AddSubgroup.ofClass J_R := by
        rw [hcompl_S.sup_eq_top]; exact AddSubgroup.mem_top a
      obtain ⟨s, hs, j, hj, rfl⟩ := AddSubgroup.mem_sup.mp ha_top
      refine ⟨⟨s, hs⟩, ?_⟩
      change TwoSidedIdeal.Quotient.mk J_R s = TwoSidedIdeal.Quotient.mk J_R (s + j)
      rw [TwoSidedIdeal.Quotient.eq, sub_add_cancel_left, neg_mem_iff]
      exact hj
  exact ⟨hcompl_S, ⟨{ toEquiv := Equiv.ofBijective qMap hqMap_bij
                      map_mul' := fun x y ↦ map_mul qMap x y
                      map_add' := fun x y ↦ map_add qMap x y }⟩⟩

private lemma nonUnital_dichotomy_of_semisimple_unitization {p : ℕ}
    {R : Type u} [NonUnitalRing R] [Module (ZMod p) R]
    [IsScalarTower (ZMod p) R R] [SMulCommClass (ZMod p) R R]
    (S_T : Subalgebra (ZMod p) (Unitization (ZMod p) R)) [IsSemisimpleRing S_T] :
    unitizationSlice S_T = ⊥ ∨
      ∃ (e : R) (U : Type u) (instU : Ring U),
        e ∈ unitizationSlice S_T ∧ (∀ x ∈ unitizationSlice S_T, e * x = x ∧ x * e = x) ∧
          @IsSemisimpleRing U instU ∧ Nontrivial U ∧ Nonempty (unitizationSlice S_T ≃+* U) := by
  let S := unitizationSlice S_T
  let T := Unitization (ZMod p) R
  let ε : S_T →+* ZMod p := (Unitization.fstHom (ZMod p) R).toRingHom.comp S_T.val.toRingHom
  let I₂ : TwoSidedIdeal S_T := TwoSidedIdeal.ker ε
  let e_S : S_T := (I₂.centralIdempotent : S_T)
  have he_S_idem : IsIdempotentElem e_S :=
    TauCeti.isIdempotentElem_of_mem_centralIdempotents I₂.centralIdempotent.2
  have he_S_mem : e_S ∈ I₂ := I₂.centralIdempotent_mem
  have he_S_fst : (e_S : T).fst = 0 := (TwoSidedIdeal.mem_ker ε).mp he_S_mem
  let e : R := (e_S : T).snd
  have he_eq : (e : T) = (e_S : T) := Unitization.ext he_S_fst.symm rfl
  have heS : e ∈ S := by change (e : T) ∈ S_T; rw [he_eq]; exact e_S.2
  have hunit_e (x : R) (hx : x ∈ S) : e * x = x ∧ x * e = x := by
    let x_S : S_T := ⟨(x : T), hx⟩
    have hx_mem : x_S ∈ I₂ := (TwoSidedIdeal.mem_ker ε).mpr (Unitization.fst_inr (ZMod p) x)
    constructor
    · apply Unitization.inr_injective (R := ZMod p)
      rw [Unitization.inr_mul, he_eq]
      exact congrArg (fun z : S_T ↦ (z : T))
        (TwoSidedIdeal.mem_iff_centralIdempotent_mul.mp hx_mem)
    · apply Unitization.inr_injective (R := ZMod p)
      rw [Unitization.inr_mul, he_eq]
      exact congrArg (fun z : S_T ↦ (z : T))
        (TwoSidedIdeal.mem_iff_mul_centralIdempotent.mp hx_mem)
  by_cases he0 : e = 0
  · left
    rw [eq_bot_iff]
    intro x hx
    rw [NonUnitalSubring.mem_bot]
    calc
      x = e * x := (hunit_e x hx).1.symm
      _ = 0 := by rw [he0, zero_mul]
  · right
    let U := he_S_idem.Corner
    have hcomm_eS (z : S_T) : e_S * z = z * e_S := by
      change (I₂.centralIdempotent : S_T) * z = z * (I₂.centralIdempotent : S_T)
      exact TauCeti.mul_comm_of_mem_centralIdempotents I₂.centralIdempotent.2 z
    have hπU : Function.Surjective
        ({ toFun := fun x ↦ he_S_idem.compress x
           map_one' := Subtype.ext (by simp [he_S_idem.eq])
           map_mul' := fun x y ↦ Subtype.ext <| by
             rw [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_mul,
               IsIdempotentElem.val_compress, IsIdempotentElem.val_compress]
             calc
               e_S * (x * y) * e_S
                 = (e_S * e_S) * (x * y) * e_S := by rw [he_S_idem.eq]
               _ = e_S * (e_S * x) * (y * e_S) := by simp only [mul_assoc]
               _ = e_S * (x * e_S) * (y * e_S) := by rw [hcomm_eS x]
               _ = (e_S * x) * ((e_S * e_S) * y) * e_S := by
                   rw [he_S_idem.eq]; simp only [mul_assoc]
               _ = (e_S * x * e_S) * (e_S * y * e_S) := by simp only [mul_assoc]
           map_zero' := he_S_idem.compress_zero
           map_add' := he_S_idem.compress_add } : S_T →+* U) :=
      fun u ↦ ⟨u.1, he_S_idem.compress_val u⟩
    have hU_ss : IsSemisimpleRing U := RingHom.isSemisimpleRing_of_surjective _ hπU
    have hU_nt : Nontrivial U := ⟨⟨1, 0, fun h ↦ he0 <| by
      have h10 : (e_S : T) = 0 := congrArg (fun u : U ↦ ((u.1 : S_T) : T)) h
      simpa [e] using congrArg (fun z : T ↦ z.snd) h10⟩⟩
    let equivSU : S ≃+* U :=
      { toFun := fun x ↦
          ⟨⟨(x.1 : T), x.2⟩,
            (Subsemigroup.mem_corner_iff he_S_idem).mpr
              ⟨Subtype.ext <| by
                change (e_S : T) * (x.1 : T) = (x.1 : T)
                rw [← he_eq, ← Unitization.inr_mul, (hunit_e x.1 x.2).1],
               Subtype.ext <| by
                change (x.1 : T) * (e_S : T) = (x.1 : T)
                rw [← he_eq, ← Unitization.inr_mul, (hunit_e x.1 x.2).2]⟩⟩
        invFun := fun u ↦ ⟨(u.1 : T).snd, by
          have huI : u.1 ∈ I₂ := by
            rw [← he_S_idem.mul_corner_val u]
            exact I₂.mul_mem_right _ u.1 he_S_mem
          have hufst : (u.1 : T).fst = 0 := (TwoSidedIdeal.mem_ker ε).mp huI
          have hueq : ((u.1 : T).snd : T) = (u.1 : T) := Unitization.ext hufst.symm rfl
          exact hueq ▸ u.1.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun u ↦ Subtype.ext <| Subtype.ext <| by
          have huI : u.1 ∈ I₂ := by
            rw [← he_S_idem.mul_corner_val u]
            exact I₂.mul_mem_right _ u.1 he_S_mem
          exact Unitization.ext ((TwoSidedIdeal.mem_ker ε).mp huI).symm rfl
        map_mul' := fun x y ↦ Subtype.ext <| Subtype.ext <| by
          change ((x.1 * y.1 : R) : T) = (x.1 : T) * (y.1 : T)
          exact Unitization.inr_mul (ZMod p) x.1 y.1
        map_add' := fun x y ↦ Subtype.ext <| Subtype.ext <| by
          change ((x.1 + y.1 : R) : T) = (x.1 : T) + (y.1 : T)
          exact Unitization.inr_add (ZMod p) x.1 y.1 }
    exact ⟨e, U, inferInstance, heS, hunit_e, hU_ss, hU_nt, ⟨equivSU⟩⟩

/-- **Non-unital Wedderburn--Malcev splitting** for finite non-unital `ZMod p`-algebras:
for a prime `p` and a finite non-unital `ZMod p`-algebra `R`, there exists a non-unital subring `S`
of `R` complementing `TauCeti.nonUnitalJacobson (ZMod p) R` as an additive subgroup, ring-isomorphic
to `R ⧸ TauCeti.nonUnitalJacobson (ZMod p) R`, such that either `S = ⊥` or `S` has a two-sided
multiplicative identity `e ∈ S` and is isomorphic to a nontrivial semisimple unital ring `U`. -/
theorem exists_nonUnitalSubring_isCompl_jacobson_of_module {p : ℕ} [Fact p.Prime]
    {R : Type u} [NonUnitalRing R] [Finite R] [Module (ZMod p) R]
    [IsScalarTower (ZMod p) R R] [SMulCommClass (ZMod p) R R] :
    ∃ S : NonUnitalSubring R,
      IsCompl S.toAddSubgroup (AddSubgroup.ofClass (TauCeti.nonUnitalJacobson (ZMod p) R)) ∧
        Nonempty (S ≃+* R ⧸ TauCeti.nonUnitalJacobson (ZMod p) R) ∧
        (S = ⊥ ∨
          ∃ (e : R) (U : Type u) (instU : Ring U),
            e ∈ S ∧ (∀ x ∈ S, e * x = x ∧ x * e = x) ∧
              @IsSemisimpleRing U instU ∧ Nontrivial U ∧ Nonempty (S ≃+* U)) := by
  classical
  have hT_fin : Finite (Unitization (ZMod p) R) :=
    Finite.of_equiv (ZMod p × R) Unitization.equiv.symm
  obtain ⟨S_T, hcompl_T, _, hS_T_ss⟩ :=
    exists_subalgebra_isCompl_jacobson (p := p) (T := Unitization (ZMod p) R)
  let _ : IsSemisimpleRing S_T := hS_T_ss
  obtain ⟨hcompl_S, hquot⟩ := nonUnitalSubring_isCompl_of_unitization S_T hcompl_T
  exact ⟨_, hcompl_S, hquot, nonUnital_dichotomy_of_semisimple_unitization S_T⟩

/-- **Non-unital Wedderburn--Malcev splitting** for finite non-unital rings killed by a prime `p`,
inducing the `ZMod p`-module structure from `AddCommGroup.zmodModule hp`. -/
theorem exists_nonUnitalSubring_isCompl_jacobson {p : ℕ} [Fact p.Prime]
    {R : Type u} [NonUnitalRing R] [Finite R] (hp : ∀ r : R, p • r = 0) :
    let _ := AddCommGroup.zmodModule hp
    let _ := isScalarTower_of_nsmul hp
    let _ := smulCommClass_of_nsmul hp
    ∃ S : NonUnitalSubring R,
      IsCompl S.toAddSubgroup (AddSubgroup.ofClass (TauCeti.nonUnitalJacobson (ZMod p) R)) ∧
        Nonempty (S ≃+* R ⧸ TauCeti.nonUnitalJacobson (ZMod p) R) ∧
        (S = ⊥ ∨
          ∃ (e : R) (U : Type u) (instU : Ring U),
            e ∈ S ∧ (∀ x ∈ S, e * x = x ∧ x * e = x) ∧
              @IsSemisimpleRing U instU ∧ Nontrivial U ∧ Nonempty (S ≃+* U)) := by
  let _ := AddCommGroup.zmodModule hp
  let _ := isScalarTower_of_nsmul hp
  let _ := smulCommClass_of_nsmul hp
  exact exists_nonUnitalSubring_isCompl_jacobson_of_module (p := p) (R := R)

end NonUnitalWedderburnMalcev

/-! ### 5. Concrete `[Nontrivial]` and boundary witnesses -/

section Witnesses

/-- The finite non-unital `ZMod 2`-algebra of `2 × 2` matrices over `ZMod 2` with zero second row,
forming a non-unital, non-radical, non-semisimple ring of order `4`. -/
def upperRowFinTwo : NonUnitalSubalgebra (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) where
  carrier := {M | M 1 0 = 0 ∧ M 1 1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  mul_mem' := fun ha hb ↦ ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2],
    by simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2]⟩
  smul_mem' := fun c {a} ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩

/-- Definitional unfolding of `ZMod.upperRowFinTwo`. -/
theorem upperRowFinTwo_def :
    (upperRowFinTwo : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) =
      {M | M 1 0 = 0 ∧ M 1 1 = 0} := rfl

@[simp, grind =]
theorem mem_upperRowFinTwo {M : Matrix (Fin 2) (Fin 2) (ZMod 2)} :
    M ∈ upperRowFinTwo ↔ M 1 0 = 0 ∧ M 1 1 = 0 := Iff.rfl

private lemma finite_dualNumber_zmod_two : Finite (DualNumber (ZMod 2)) :=
  Finite.of_equiv (ZMod 2 × ZMod 2)
    { toFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      invFun := fun x ↦ (x.fst, x.snd)
      left_inv := fun _ ↦ Prod.ext (by simp) (by simp)
      right_inv := fun _ ↦ TrivSqZeroExt.ext (by simp) (by simp) }

private lemma charP_matrix_dualNumber_zmod_two :
    CharP (Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))) 2 := by
  have _ : Nontrivial (Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (congrFun (congrFun h 0) 0)⟩⟩
  exact charP_of_injective_algebraMap
    (algebraMap (ZMod 2) (Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2)))).injective 2

/-- Positive non-semisimplicity witness in characteristic `2`:
`Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))` is a finite nontrivial ring of characteristic `2`
that is not semisimple, because the scalar matrix of `DualNumber.eps` is a nonzero nilpotent
element of its Jacobson radical. -/
theorem not_isSemisimpleRing_matrix_fin_two_dualNumber_zmod_two :
    ¬ IsSemisimpleRing (Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))) := by
  intro hss
  let E : Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2)) :=
    Matrix.scalar (Fin 2) (DualNumber.eps : DualNumber (ZMod 2))
  have hE_mem : E ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))) := by
    refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun Y ↦ ⟨2, ?_⟩
    have hYE : (Y * E) ^ 2 = 0 := by
      have hmulE (a b : Fin 2) : (Y * E) a b = Y a b * DualNumber.eps := by
        rw [show E = Matrix.diagonal (fun _ ↦ DualNumber.eps) from rfl, Matrix.mul_diagonal]
      have heps_sq : (DualNumber.eps : DualNumber (ZMod 2)) * DualNumber.eps = 0 := by
        rw [DualNumber.eps, TrivSqZeroExt.inr_mul_inr]
      refine Matrix.ext fun i j ↦ ?_
      rw [pow_two, Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hmulE i k, hmulE k j, mul_assoc, (DualNumber.commute_eps_left (Y k j)).left_comm,
        ← mul_assoc, heps_sq, mul_zero]
    exact hYE
  have hE_ne : E ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2)) ↦ (M 0 0).snd) h
    simp [E] at h00
  have hbot : Ring.jacobson (Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))) = ⊥ :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mp hss
  rw [hbot, Ideal.mem_bot] at hE_mem
  exact hE_ne hE_mem

/-- Concrete `[Nontrivial]` Wedderburn--Malcev witness on
`Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))`: a finite non-semisimple ring of characteristic `2`
possessing a semisimple `ZMod 2`-subalgebra complementing its Jacobson radical and isomorphic to a
nonempty finite product of matrix algebras over `GaloisField 2 dᵢ`. -/
theorem exists_subalgebra_isCompl_jacobson_matrix_fin_two_dualNumber_zmod_two :
    ¬ IsSemisimpleRing (Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))) ∧
      ∃ S : Subalgebra (ZMod 2) (Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))),
        IsCompl (Subalgebra.toSubmodule S)
          ((Ring.jacobson (Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2)))).restrictScalars
            (ZMod 2)) ∧
          Nonempty (S ≃ₐ[ZMod 2]
            Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2)) ⧸
              Ring.jacobson (Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2)))) ∧
          IsSemisimpleRing S ∧
          ∃ (t : ℕ) (n d : Fin t → ℕ),
            1 ≤ t ∧ (∀ i, 1 ≤ n i) ∧ (∀ i, 1 ≤ d i) ∧
              Nonempty (S ≃ₐ[ZMod 2]
                Π i, Matrix (Fin (n i)) (Fin (n i)) (GaloisField 2 (d i))) := by
  have _ : Finite (DualNumber (ZMod 2)) := finite_dualNumber_zmod_two
  have _ : CharP (Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))) 2 :=
    charP_matrix_dualNumber_zmod_two
  have _ : Nontrivial (Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (congrFun (congrFun h 0) 0)⟩⟩
  obtain ⟨S, hcompl, hquot, hss, t, n, d, ht, hn, hd, hgal⟩ :=
    exists_subalgebra_isCompl_jacobson_galoisField (p := 2)
      (T := Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2)))
  exact ⟨not_isSemisimpleRing_matrix_fin_two_dualNumber_zmod_two,
    S, hcompl, hquot, hss, t, n, d, ht, hn, hd, hgal⟩

/-- Concrete non-unital Wedderburn--Malcev witness on `ZMod.upperRowFinTwo`: a finite non-unital
ring of characteristic `2` without a right identity whose Jacobson radical is nonzero yet properly
contained in `upperRowFinTwo`, admitting a nontrivial semisimple complementary subring `S`. -/
theorem exists_nonUnitalSubring_isCompl_jacobson_upperRowFinTwo :
    (¬ ∃ e : upperRowFinTwo, ∀ x : upperRowFinTwo, x * e = x) ∧
      TauCeti.nonUnitalJacobson (ZMod 2) upperRowFinTwo ≠ ⊥ ∧
      ∃ S : NonUnitalSubring upperRowFinTwo,
        IsCompl S.toAddSubgroup
          (AddSubgroup.ofClass (TauCeti.nonUnitalJacobson (ZMod 2) upperRowFinTwo)) ∧
          Nonempty (S ≃+* upperRowFinTwo ⧸ TauCeti.nonUnitalJacobson (ZMod 2) upperRowFinTwo) ∧
          ∃ (e : upperRowFinTwo) (U : Type) (instU : Ring U),
            e ∈ S ∧ (∀ x ∈ S, e * x = x ∧ x * e = x) ∧
              @IsSemisimpleRing U instU ∧ Nontrivial U ∧ Nonempty (S ≃+* U) := by
  have hno_unit : ¬ ∃ e : upperRowFinTwo, ∀ x : upperRowFinTwo, x * e = x := by
    rintro ⟨e, he⟩
    let x₀ : upperRowFinTwo := ⟨Matrix.single 0 1 1, by simp⟩
    have h01 := congrArg (fun M : upperRowFinTwo ↦ M.1 0 1) (he x₀)
    have hmul01 : (x₀ * e).1 0 1 = 0 := by
      change (x₀.1 * e.1) 0 1 = 0
      simp [x₀, Matrix.mul_apply, Fin.sum_univ_two, e.2.2]
    have hx01 : x₀.1 0 1 = (1 : ZMod 2) := by simp [x₀]
    rw [hmul01, hx01] at h01
    exact zero_ne_one h01
  let j₀ : upperRowFinTwo := ⟨Matrix.single 0 1 1, by simp⟩
  have hj₀_mem : j₀ ∈ TauCeti.nonUnitalJacobson (ZMod 2) upperRowFinTwo := by
    rw [TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul]
    intro r b
    have hsq_zero (z : upperRowFinTwo) (hz : z.1 0 0 = 0) : z * z = 0 := by
      apply Subtype.ext
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, z.2.1, z.2.2, hz]
    have hz00 : (r • j₀ + b * j₀).1 0 0 = 0 := by
      change r * (j₀.1 0 0) + (b.1 * j₀.1) 0 0 = 0
      simp [j₀, Matrix.mul_apply]
    have hqr (z : upperRowFinTwo) (hz : z.1 0 0 = 0) : IsQuasiregular z := by
      have hmul_neg : z * (-z) = 0 := Subtype.ext <| by
        change z.1 * (-z.1) = 0
        rw [mul_neg, show z.1 * z.1 = (z * z).1 from rfl, hsq_zero z hz, ZeroMemClass.coe_zero,
          neg_zero]
      have hneg_mul : (-z) * z = 0 := Subtype.ext <| by
        change (-z.1) * z.1 = 0
        rw [neg_mul, show z.1 * z.1 = (z * z).1 from rfl, hsq_zero z hz, ZeroMemClass.coe_zero,
          neg_zero]
      exact isQuasiregular_iff.mpr ⟨-z,
        by rw [hmul_neg, neg_add_cancel, add_zero],
        by rw [hneg_mul, add_neg_cancel, add_zero]⟩
    exact hqr _ hz00
  have hj₀_ne : j₀ ≠ 0 := fun h ↦ by
    have h01 := congrArg (fun M : upperRowFinTwo ↦ M.1 0 1) h
    simp [j₀] at h01
  have hJ_ne_bot : TauCeti.nonUnitalJacobson (ZMod 2) upperRowFinTwo ≠ ⊥ := fun h ↦
    hj₀_ne ((TwoSidedIdeal.mem_bot _).mp (h ▸ hj₀_mem))
  have hnot_rad : (⟨Matrix.single 0 0 1, by simp⟩ : upperRowFinTwo) ∉
      TauCeti.nonUnitalJacobson (ZMod 2) upperRowFinTwo := by
    intro hmem
    rw [TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul] at hmem
    obtain ⟨y, hy1, _⟩ := isQuasiregular_iff.mp (hmem 1 0)
    have hy1' :
        y + (⟨Matrix.single 0 0 1, by simp⟩ : upperRowFinTwo) +
          (⟨Matrix.single 0 0 1, by simp⟩ : upperRowFinTwo) * y = 0 := by
      simpa using hy1
    have hy00 := congrArg (fun M : upperRowFinTwo ↦ M.1 0 0) hy1'
    have hy00' : y.1 0 0 + 1 + y.1 0 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using hy00
    have h2 : y.1 0 0 + y.1 0 0 = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    have h1 : y.1 0 0 + 1 + y.1 0 0 = 1 := by
      calc
        y.1 0 0 + 1 + y.1 0 0 = (y.1 0 0 + y.1 0 0) + 1 := by
            rw [add_assoc, add_comm 1 (y.1 0 0), ← add_assoc]
        _ = 0 + 1 := by rw [h2]
        _ = 1 := zero_add 1
    exact one_ne_zero (h1.symm.trans hy00')
  obtain ⟨S, hcompl, hquot, hcases⟩ :=
    exists_nonUnitalSubring_isCompl_jacobson_of_module (p := 2) (R := upperRowFinTwo)
  rcases hcases with rfl | hrest
  · exfalso
    have htop : (⟨Matrix.single 0 0 1, by simp⟩ : upperRowFinTwo) ∈
        (⊥ : NonUnitalSubring upperRowFinTwo).toAddSubgroup ⊔
          AddSubgroup.ofClass (TauCeti.nonUnitalJacobson (ZMod 2) upperRowFinTwo) := by
      rw [hcompl.sup_eq_top]; exact AddSubgroup.mem_top _
    obtain ⟨s, hs, j, hj, hsj⟩ := AddSubgroup.mem_sup.mp htop
    have hs0 : s = 0 := NonUnitalSubring.mem_bot.mp hs
    rw [hs0, zero_add] at hsj
    exact hnot_rad (hsj ▸ hj)
  · exact ⟨hno_unit, hJ_ne_bot, S, hcompl, hquot, hrest⟩

/-- Negative boundary witness: `GaloisField 2 2` (a field of cardinality `4`) is not ring-
isomorphic to the split semisimple ring `ZMod 2 × ZMod 2` of the same cardinality. -/
theorem not_nonempty_ringEquiv_galoisField_two_two_prod :
    ¬ Nonempty (GaloisField 2 2 ≃+* ZMod 2 × ZMod 2) := by
  rintro ⟨e⟩
  have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ≠ 0 := fun h ↦
    one_ne_zero (congrArg Prod.fst h)
  have h01 : ((0 : ZMod 2), (1 : ZMod 2)) ≠ 0 := fun h ↦
    one_ne_zero (congrArg Prod.snd h)
  have hmul :
      e.symm ((1 : ZMod 2), (0 : ZMod 2)) * e.symm ((0 : ZMod 2), (1 : ZMod 2)) = 0 := by
    rw [← map_mul]
    have hprod : ((1 : ZMod 2), (0 : ZMod 2)) * ((0 : ZMod 2), (1 : ZMod 2)) = 0 := by
      ext <;> simp
    rw [hprod, map_zero]
  rcases mul_eq_zero.mp hmul with h | h
  · exact h10 (e.symm.injective (h.trans (map_zero e.symm).symm))
  · exact h01 (e.symm.injective (h.trans (map_zero e.symm).symm))

end Witnesses

end ZMod
