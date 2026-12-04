module

public import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoPlanes
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Extension

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Arf Classification, Witt Cancellation, and Witt Extension in Characteristic Two

Building on the standard binary planes `QuadraticForm.hyperbolicPlane` and
`QuadraticForm.ellipticPlane` in `PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoPlanes`,
this module establishes the finite-field characteristic-$2$ Arf classification theorem, Witt
cancellation, orthogonal complement splitting, and unified finite-field Witt extension:

1. **Symplectic polar coordinate expansion and existence**: coordinate expansion
   `QuadraticForm.IsSymplecticPolarFrame.charTwo_eq_sum` and existence of a symplectic polar basis
   `QuadraticForm.hasSymplecticPolarBasis_of_charTwo` for any finite-dimensional polar-nondegenerate
   quadratic form in characteristic $2$.
2. **Arf classification and Witt cancellation in characteristic $2$**: canonical decomposition into
   `hyperbolicPi K m` or `(ellipticPlane K c).prod (hyperbolicPi K k)`, the rank–Arf
   classification `QuadraticForm.equivalent_iff_finrank_eq_and_arfInvariant_eq_of_charTwo` (and its
   explicit-basis variant), and right/left Witt cancellation
   `QuadraticForm.equivalent_of_prod_equivalent_of_charTwo` and
   `QuadraticForm.equivalent_of_prod_equivalent_right_of_charTwo`.
3. **Orthogonal complements and unified finite-field Witt extension**: complementary splitting of
   finite-dimensional polar-nondegenerate subspaces, characteristic-$2$ Witt extension
   `QuadraticForm.exists_isometryEquiv_extension_of_charTwo`, and the characteristic-free
   finite-field Witt extension `QuadraticForm.exists_isometryEquiv_extension_of_finite`.

## Main declarations

- `QuadraticForm.IsSymplecticPolarFrame.charTwo_eq_sum`,
  `QuadraticForm.hasSymplecticPolarBasis_of_charTwo`.
- `QuadraticForm.hyperbolicPi`, `QuadraticForm.hyperbolicPi_def`,
  `QuadraticForm.hyperbolicPi_apply`, `QuadraticForm.hasSymplecticPolarBasis_hyperbolicPi`,
  `QuadraticForm.arfInvariant_hyperbolicPi`,
  `QuadraticForm.equivalent_hyperbolicPi_or_ellipticProdHyperbolicPi_of_charTwo`,
  `QuadraticForm.arfInvariant_eq_zero_iff_equivalent_hyperbolicPi`,
  `QuadraticForm.equivalent_iff_finrank_eq_and_arfInvariant_eq_of_hasSymplecticPolarBasis`,
  `QuadraticForm.equivalent_iff_finrank_eq_and_arfInvariant_eq_of_charTwo`,
  `QuadraticForm.equivalent_of_prod_equivalent_of_charTwo`,
  `QuadraticForm.equivalent_of_prod_equivalent_right_of_charTwo`.
- `QuadraticForm.isCompl_orthogonal_of_polarBilin_nondegenerate`,
  `QuadraticForm.nondegenerate_polarBilin_restrict_orthogonal`,
  `QuadraticForm.exists_isometryEquiv_extension_of_charTwo`,
  `QuadraticForm.exists_isometryEquiv_extension_of_finite`.
-/

public section

open QuadraticMap TauCeti.QuadraticMap

namespace QuadraticForm

/-! ### 1. Symplectic polar bases and coordinate expansion in characteristic 2 -/

section SymplecticPolarBasis

private lemma map_sum_ortho_fin {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) {k : ℕ} (v : Fin k → M)
    (ho : ∀ i j, i ≠ j → QuadraticMap.polar Q (v i) (v j) = 0) :
    Q (∑ i, v i) = ∑ i, Q (v i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, QuadraticMap.map_add ⇑Q, Fin.sum_univ_castSucc]
    have hp : QuadraticMap.polar Q (∑ i : Fin k, v i.castSucc) (v (Fin.last k)) = 0 := by
      rw [← QuadraticMap.polarBilin_apply_apply, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ ho i.castSucc (Fin.last k) (Fin.castSucc_ne_last i)
    rw [hp, add_zero, ih (fun i ↦ v i.castSucc) fun i j hij ↦
      ho i.castSucc j.castSucc ((Fin.castSucc_injective k).ne hij)]

/-- Coordinate expansion of a quadratic form in a symplectic polar basis `b` over any commutative
ring `R`: `Q x = ∑ i, x_i y_i + ∑ i, (x_i ^ 2 * Q (e i) + y_i ^ 2 * Q (f i))`. -/
theorem IsSymplecticPolarFrame.charTwo_eq_sum {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {Q : QuadraticForm R M} {m : ℕ} {b : Module.Basis (Fin m ⊕ Fin m) R M}
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) (x : M) :
    Q x = ∑ i : Fin m, (b.repr x (.inl i) * b.repr x (.inr i)) +
      ∑ i : Fin m, (b.repr x (.inl i) ^ 2 * Q (b (.inl i)) +
        b.repr x (.inr i) ^ 2 * Q (b (.inr i))) := by
  let c := b.repr x
  let p : Fin m → M := fun i ↦ c (.inl i) • b (.inl i) + c (.inr i) • b (.inr i)
  have hx : x = ∑ i : Fin m, p i := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hp_ortho : ∀ i j, i ≠ j → QuadraticMap.polar Q (p i) (p j) = 0 := fun i j hij ↦ by
    have hef : QuadraticMap.polar Q (b (.inl i)) (b (.inr j)) = 0 := by
      simpa [hij] using hb.1 i j
    have hfe : QuadraticMap.polar Q (b (.inr i)) (b (.inl j)) = 0 := by
      rw [QuadraticMap.polar_comm]
      simpa [Ne.symm hij] using hb.1 j i
    simp [p, QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      hb.2.1 i j hij, hb.2.2 i j hij, hef, hfe]
  conv_lhs => rw [hx, map_sum_ortho_fin Q p hp_ortho]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [QuadraticMap.map_add ⇑Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, hb.1 i i]
  simp only [↓reduceIte, smul_eq_mul]
  ring

private lemma polarBilin_isAlt_charTwo {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    LinearMap.BilinForm.IsAlt Q.polarBilin := by
  intro v
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat,
    CharTwo.two_eq_zero, zero_mul]

/-- Over a field `K` of characteristic `2`, every quadratic form `Q` on a finite-dimensional
vector space whose polar bilinear form `Q.polarBilin` is nondegenerate admits a symplectic polar
basis. -/
theorem hasSymplecticPolarBasis_of_charTwo {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hnd : Q.polarBilin.Nondegenerate) :
    Q.HasSymplecticPolarBasis := by
  obtain ⟨m, b, hb⟩ :=
    LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J (polarBilin_isAlt_charTwo Q) hnd
  have hmat : ∀ u v, QuadraticMap.polar Q (b u) (b v) = Matrix.J (Fin m) K u v := fun u v ↦ by
    simpa [LinearMap.BilinForm.toMatrix_apply] using congrFun (congrFun hb u) v
  refine ⟨m, b, fun i j ↦ ?_, fun i j _ ↦ ?_, fun i j _ ↦ ?_⟩
  · rw [hmat, Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, CharTwo.neg_eq]
  · rw [hmat, Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
  · rw [hmat, Matrix.J, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

end SymplecticPolarBasis

/-! ### 2. Normal form, Arf classification, and Witt cancellation in characteristic 2 -/

section ClassificationAndCancellation

/-- The orthogonal sum of `m` copies of `hyperbolicPlane K`. -/
def hyperbolicPi (K : Type*) [CommRing K] (m : ℕ) :
    QuadraticForm K (Fin m → (Fin 2 → K)) :=
  QuadraticMap.pi fun _ : Fin m ↦ hyperbolicPlane K

/-- Defining formula for `QuadraticForm.hyperbolicPi`. -/
theorem hyperbolicPi_def (K : Type*) [CommRing K] (m : ℕ) :
    hyperbolicPi K m = QuadraticMap.pi fun _ : Fin m ↦ hyperbolicPlane K :=
  hyperbolicPi.eq_def K m

/-- Evaluation formula for `QuadraticForm.hyperbolicPi`. -/
@[simp, grind =]
theorem hyperbolicPi_apply {K : Type*} [CommRing K] {m : ℕ} (x : Fin m → (Fin 2 → K)) :
    hyperbolicPi K m x = ∑ i : Fin m, x i 0 * x i 1 := by
  rw [hyperbolicPi_def, QuadraticMap.pi_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hyperbolicPlane_apply]

/-- `hyperbolicPi K m` admits a symplectic polar basis over any commutative ring `K`. -/
theorem hasSymplecticPolarBasis_hyperbolicPi (K : Type*) [CommRing K] (m : ℕ) :
    (hyperbolicPi K m).HasSymplecticPolarBasis := by
  induction m with
  | zero =>
    refine ⟨0, Module.Basis.empty _, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    have heqv : ((hyperbolicPlane K).prod (hyperbolicPi K m)).IsometryEquiv
        (hyperbolicPi K (m + 1)) := by
      rw [hyperbolicPi_def, hyperbolicPi_def]
      exact QuadraticMap.IsometryEquiv.consPi fun _ : Fin (m + 1) ↦ hyperbolicPlane K
    obtain ⟨m', b', hb'⟩ := (hasSymplecticPolarBasis_hyperbolicPlane K).prod ih
    refine ⟨m', b'.map heqv.toLinearEquiv, ?_⟩
    simpa [Function.comp_def] using hb'.map heqv.toIsometry

/-- Over a characteristic-`2` integral domain, `hyperbolicPi K m` has Arf invariant `0`. -/
@[simp]
theorem arfInvariant_hyperbolicPi {K : Type*} [CommRing K] [IsDomain K] [CharP K 2] (m : ℕ)
    (h : (hyperbolicPi K m).HasSymplecticPolarBasis) :
    (hyperbolicPi K m).arfInvariant h = 0 := by
  induction m with
  | zero =>
    have h0 : (hyperbolicPi K 0).IsSymplecticPolarFrame
        (fun i : Fin 0 ↦
          (Module.Basis.empty (Fin 0 → (Fin 2 → K)) :
            Module.Basis (Fin 0 ⊕ Fin 0) K (Fin 0 → (Fin 2 → K))) (Sum.inl i))
        (fun i : Fin 0 ↦
          (Module.Basis.empty (Fin 0 → (Fin 2 → K)) :
            Module.Basis (Fin 0 ⊕ Fin 0) K (Fin 0 → (Fin 2 → K))) (Sum.inr i)) :=
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    rw [arfInvariant_eq_mk h (Module.Basis.empty (Fin 0 → (Fin 2 → K)) :
        Module.Basis (Fin 0 ⊕ Fin 0) K (Fin 0 → (Fin 2 → K))) h0,
      CliffordAlgebra.arfScalar_zero, map_zero]
  | succ m ih =>
    have heqv : ((hyperbolicPlane K).prod (hyperbolicPi K m)).IsometryEquiv
        (hyperbolicPi K (m + 1)) := by
      rw [hyperbolicPi_def, hyperbolicPi_def]
      exact QuadraticMap.IsometryEquiv.consPi fun _ : Fin (m + 1) ↦ hyperbolicPlane K
    let hprod := (hasSymplecticPolarBasis_hyperbolicPlane K).prod
      (hasSymplecticPolarBasis_hyperbolicPi K m)
    rw [← arfInvariant_eq_of_isometryEquiv hprod h heqv,
      arfInvariant_prod (hasSymplecticPolarBasis_hyperbolicPlane K)
        (hasSymplecticPolarBasis_hyperbolicPi K m),
      arfInvariant_hyperbolicPlane, ih (hasSymplecticPolarBasis_hyperbolicPi K m), add_zero]

private lemma polarBilin_prod_nondegenerate {K V₁ V₂ : Type*} [CommRing K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h₁ : Q₁.polarBilin.Nondegenerate) (h₂ : Q₂.polarBilin.Nondegenerate) :
    (Q₁.prod Q₂).polarBilin.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (QuadraticMap.isSymm_polarBilin (Q₁.prod Q₂)).isRefl).mpr fun x hx ↦ ?_
  have hx1 : x.1 = 0 := h₁.1 x.1 fun y₁ ↦ by
    simpa [QuadraticMap.polar_prod] using hx (y₁, 0)
  have hx2 : x.2 = 0 := h₂.1 x.2 fun y₂ ↦ by
    simpa [QuadraticMap.polar_prod] using hx (0, y₂)
  exact Prod.ext hx1 hx2

private lemma equivalent_pi_binary_normal_form
    {K : Type*} [Field K] [Finite K] [CharP K 2] :
    ∀ (m : ℕ) (P : Fin m → QuadraticForm K (Fin 2 → K)),
      (∀ i, (P i).Equivalent (hyperbolicPlane K) ∨
        (P i).Equivalent (ellipticPlane K (Aschbacher.anisotropicCoeff K))) →
      (QuadraticMap.pi P).Equivalent (hyperbolicPi K m) ∨
        ∃ k : ℕ, m = k + 1 ∧
          (QuadraticMap.pi P).Equivalent
            ((ellipticPlane K (Aschbacher.anisotropicCoeff K)).prod (hyperbolicPi K k))
  | 0, P, _ => by
    left
    refine ⟨{ toLinearEquiv := LinearEquiv.refl K _, map_app' := fun x ↦ ?_ }⟩
    simp [hyperbolicPi_apply]
  | m + 1, P, hP => by
    let c := Aschbacher.anisotropicCoeff K
    have hsplit : (QuadraticMap.pi P).Equivalent
        ((P 0).prod (QuadraticMap.pi fun i : Fin m ↦ P i.succ)) :=
      ⟨(QuadraticMap.IsometryEquiv.consPi P).symm⟩
    have ih := equivalent_pi_binary_normal_form m (fun i ↦ P i.succ) (fun i ↦ hP i.succ)
    rcases ih with hH | ⟨k, hmk, hE⟩
    · rcases hP 0 with h0H | h0E
      · left
        have hjoin : ((hyperbolicPlane K).prod (hyperbolicPi K m)).Equivalent
            (hyperbolicPi K (m + 1)) := by
          rw [hyperbolicPi_def, hyperbolicPi_def]
          exact ⟨QuadraticMap.IsometryEquiv.consPi fun _ : Fin (m + 1) ↦ hyperbolicPlane K⟩
        exact hsplit.trans ((h0H.prod hH).trans hjoin)
      · right
        exact ⟨m, rfl, hsplit.trans (h0E.prod hH)⟩
    · subst hmk
      rcases hP 0 with h0H | h0E
      · right
        refine ⟨k + 1, rfl, ?_⟩
        obtain ⟨e₀⟩ := h0H
        obtain ⟨e_tail⟩ := hE
        have h1 : (QuadraticMap.pi P).Equivalent
            ((hyperbolicPlane K).prod ((ellipticPlane K c).prod (hyperbolicPi K k))) :=
          hsplit.trans ⟨e₀.prod e_tail⟩
        have h2 :
            ((hyperbolicPlane K).prod ((ellipticPlane K c).prod (hyperbolicPi K k))).Equivalent
              ((ellipticPlane K c).prod ((hyperbolicPlane K).prod (hyperbolicPi K k))) :=
          ⟨QuadraticMap.IsometryEquiv.prodLeftComm _ _ _⟩
        have h3 :
            ((ellipticPlane K c).prod ((hyperbolicPlane K).prod (hyperbolicPi K k))).Equivalent
              ((ellipticPlane K c).prod (hyperbolicPi K (k + 1))) := by
          rw [hyperbolicPi_def K k, hyperbolicPi_def K (k + 1)]
          exact ⟨(QuadraticMap.IsometryEquiv.refl _).prod
            (QuadraticMap.IsometryEquiv.consPi fun _ : Fin (k + 1) ↦ hyperbolicPlane K)⟩
        exact h1.trans (h2.trans h3)
      · left
        obtain ⟨e₀⟩ := h0E
        obtain ⟨e_tail⟩ := hE
        have h1 : (QuadraticMap.pi P).Equivalent
            ((ellipticPlane K c).prod ((ellipticPlane K c).prod (hyperbolicPi K k))) :=
          hsplit.trans ⟨e₀.prod e_tail⟩
        have h2 :
            ((ellipticPlane K c).prod ((ellipticPlane K c).prod (hyperbolicPi K k))).Equivalent
              (((ellipticPlane K c).prod (ellipticPlane K c)).prod (hyperbolicPi K k)) :=
          ⟨(QuadraticMap.IsometryEquiv.prodAssoc _ _ _).symm⟩
        have h3 :
            (((ellipticPlane K c).prod (ellipticPlane K c)).prod (hyperbolicPi K k)).Equivalent
              (((hyperbolicPlane K).prod (hyperbolicPlane K)).prod (hyperbolicPi K k)) :=
          ⟨(ellipticProdEquivHyperbolicProd K c).prod (QuadraticMap.IsometryEquiv.refl _)⟩
        have h4 :
            (((hyperbolicPlane K).prod (hyperbolicPlane K)).prod (hyperbolicPi K k)).Equivalent
              ((hyperbolicPlane K).prod ((hyperbolicPlane K).prod (hyperbolicPi K k))) :=
          ⟨QuadraticMap.IsometryEquiv.prodAssoc _ _ _⟩
        have h5 :
            ((hyperbolicPlane K).prod ((hyperbolicPlane K).prod (hyperbolicPi K k))).Equivalent
              ((hyperbolicPlane K).prod (hyperbolicPi K (k + 1))) := by
          rw [hyperbolicPi_def K k, hyperbolicPi_def K (k + 1)]
          exact ⟨(QuadraticMap.IsometryEquiv.refl _).prod
            (QuadraticMap.IsometryEquiv.consPi fun _ : Fin (k + 1) ↦ hyperbolicPlane K)⟩
        have h6 :
            ((hyperbolicPlane K).prod (hyperbolicPi K (k + 1))).Equivalent
              (hyperbolicPi K (k + 1 + 1)) := by
          rw [hyperbolicPi_def K (k + 1), hyperbolicPi_def K (k + 1 + 1)]
          exact ⟨QuadraticMap.IsometryEquiv.consPi fun _ : Fin (k + 1 + 1) ↦ hyperbolicPlane K⟩
        exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

/-- **Normal form of polar-nondegenerate quadratic forms over finite fields of characteristic `2`**:
every such form is isometric either to `hyperbolicPi K m` (`m` hyperbolic planes) or to
`(ellipticPlane K (Aschbacher.anisotropicCoeff K)).prod (hyperbolicPi K k)`. -/
theorem equivalent_hyperbolicPi_or_ellipticProdHyperbolicPi_of_charTwo
    {K V : Type*} [Field K] [Finite K] [CharP K 2] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) :
    (∃ m : ℕ, 2 * m = Module.finrank K V ∧ Q.Equivalent (hyperbolicPi K m)) ∨
      (∃ k : ℕ, 2 * (k + 1) = Module.finrank K V ∧
        Q.Equivalent ((ellipticPlane K (Aschbacher.anisotropicCoeff K)).prod
          (hyperbolicPi K k))) := by
  obtain ⟨m, b, hb⟩ := hasSymplecticPolarBasis_of_charTwo hQ
  have hdim : 2 * m = Module.finrank K V := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin]; omega
  let P : Fin m → QuadraticForm K (Fin 2 → K) := fun i ↦
    Q (b (.inl i)) • QuadraticMap.sq.comp (LinearMap.proj (R := K) (0 : Fin 2)) +
      QuadraticMap.linMulLin
        (LinearMap.proj (R := K) (0 : Fin 2))
        (LinearMap.proj (R := K) (1 : Fin 2)) +
      Q (b (.inr i)) • QuadraticMap.sq.comp (LinearMap.proj (R := K) (1 : Fin 2))
  have hP_eval : ∀ i (x : Fin 2 → K),
      P i x = x 0 * x 1 + (x 0 ^ 2 * Q (b (.inl i)) + x 1 ^ 2 * Q (b (.inr i))) := fun i x ↦ by
    simp only [P, add_apply, smul_apply, QuadraticMap.comp_apply,
      LinearMap.proj_apply, QuadraticMap.sq_apply, QuadraticMap.linMulLin_apply, smul_eq_mul]
    ring
  have hL : Q.Equivalent (QuadraticMap.pi P) := by
    let equivSum : (Fin m ⊕ Fin m → K) ≃ₗ[K] (Fin m → Fin 2 → K) :=
      { toFun := fun f i ↦ ![f (.inl i), f (.inr i)]
        invFun := fun g ↦ Sum.elim (fun i ↦ g i 0) (fun i ↦ g i 1)
        map_add' := fun f₁ f₂ ↦ by ext i j; fin_cases j <;> rfl
        map_smul' := fun r f ↦ by ext i j; fin_cases j <;> rfl
        left_inv := fun f ↦ by ext x; rcases x with i | i <;> rfl
        right_inv := fun g ↦ by ext i j; fin_cases j <;> rfl }
    let L := b.equivFun.trans equivSum
    refine ⟨{ toLinearEquiv := L, map_app' := fun v ↦ ?_ }⟩
    rw [IsSymplecticPolarFrame.charTwo_eq_sum hb v, QuadraticMap.pi_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hP_eval i]
    simp [L, equivSum]
  have hP_std : ∀ i, (P i).Equivalent (hyperbolicPlane K) ∨
      (P i).Equivalent (ellipticPlane K (Aschbacher.anisotropicCoeff K)) := fun i ↦ by
    have hpol : QuadraticMap.polar (P i) ![1, 0] ![0, 1] = 1 := by
      rw [QuadraticMap.polar, hP_eval, hP_eval, hP_eval]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.add_apply, one_mul, mul_one, mul_zero, zero_mul, one_pow, zero_pow two_ne_zero,
        add_zero, zero_add]
      ring
    have h2 : Module.finrank K (Fin 2 → K) = 2 := by simp
    rcases isometryEquiv_hyperbolicPlane_or_ellipticPlane_of_polar_eq_one h2 hpol with
      ⟨_, heq⟩ | ⟨_, heq⟩
    · exact Or.inl heq
    · exact Or.inr heq
  rcases equivalent_pi_binary_normal_form m P hP_std with hH | ⟨k, rfl, hE⟩
  · exact Or.inl ⟨m, hdim, hL.trans hH⟩
  · exact Or.inr ⟨k, hdim, hL.trans hE⟩

/-- Over a finite field `K` of characteristic `2`, a polar-nondegenerate quadratic form has Arf
invariant `0` if and only if it is isometric to `hyperbolicPi K m`. -/
theorem arfInvariant_eq_zero_iff_equivalent_hyperbolicPi
    {K V : Type*} [Field K] [Finite K] [CharP K 2] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    (hb : Q.HasSymplecticPolarBasis) :
    Q.arfInvariant hb = 0 ↔
      ∃ m : ℕ, 2 * m = Module.finrank K V ∧ Q.Equivalent (hyperbolicPi K m) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rcases equivalent_hyperbolicPi_or_ellipticProdHyperbolicPi_of_charTwo hQ with
      ⟨m, hm, heq⟩ | ⟨k, _, ⟨e⟩⟩
    · exact ⟨m, hm, heq⟩
    · exfalso
      let hprod := (hasSymplecticPolarBasis_ellipticPlane (K := K)
        (Aschbacher.anisotropicCoeff K)).prod (hasSymplecticPolarBasis_hyperbolicPi K k)
      have harf := arfInvariant_eq_of_isometryEquiv hb hprod e
      rw [h0, arfInvariant_prod (hasSymplecticPolarBasis_ellipticPlane _)
          (hasSymplecticPolarBasis_hyperbolicPi K k),
        arfInvariant_ellipticPlane, arfInvariant_hyperbolicPi, add_zero] at harf
      exact Aschbacher.mk_anisotropicCoeff_ne_zero K harf.symm
  · rintro ⟨m, _, ⟨e⟩⟩
    rw [arfInvariant_eq_of_isometryEquiv hb (hasSymplecticPolarBasis_hyperbolicPi K m) e,
      arfInvariant_hyperbolicPi]

/-- **Arf classification theorem (explicit symplectic polar bases)**: over a finite field `K` of
characteristic `2`, two finite-dimensional quadratic spaces with nondegenerate polar bilinear forms
and given symplectic polar bases are isometric if and only if they have the same dimension and the
same Arf invariant. -/
theorem equivalent_iff_finrank_eq_and_arfInvariant_eq_of_hasSymplecticPolarBasis
    {K V W : Type*} [Field K] [Finite K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (h₁ : Q₁.polarBilin.Nondegenerate) (h₂ : Q₂.polarBilin.Nondegenerate)
    (hb₁ : Q₁.HasSymplecticPolarBasis) (hb₂ : Q₂.HasSymplecticPolarBasis) :
    Q₁.Equivalent Q₂ ↔
      Module.finrank K V = Module.finrank K W ∧ Q₁.arfInvariant hb₁ = Q₂.arfInvariant hb₂ := by
  refine ⟨fun ⟨e⟩ ↦ ⟨LinearEquiv.finrank_eq e.toLinearEquiv,
    arfInvariant_eq_of_isometryEquiv hb₁ hb₂ e⟩, ?_⟩
  rintro ⟨hdim, harf⟩
  by_cases h0 : Q₁.arfInvariant hb₁ = 0
  · have h0' : Q₂.arfInvariant hb₂ = 0 := harf.symm.trans h0
    obtain ⟨m₁, hm₁, he₁⟩ := (arfInvariant_eq_zero_iff_equivalent_hyperbolicPi h₁ hb₁).mp h0
    obtain ⟨m₂, hm₂, he₂⟩ := (arfInvariant_eq_zero_iff_equivalent_hyperbolicPi h₂ hb₂).mp h0'
    have hmm : m₁ = m₂ := by omega
    subst hmm
    exact he₁.trans he₂.symm
  · have h0' : Q₂.arfInvariant hb₂ ≠ 0 := fun hz ↦ h0 (harf.trans hz)
    rcases equivalent_hyperbolicPi_or_ellipticProdHyperbolicPi_of_charTwo h₁ with
      ⟨m₁, hm₁, he₁⟩ | ⟨k₁, hk₁, he₁⟩
    · exact absurd ((arfInvariant_eq_zero_iff_equivalent_hyperbolicPi h₁ hb₁).mpr ⟨m₁, hm₁, he₁⟩)
        h0
    · rcases equivalent_hyperbolicPi_or_ellipticProdHyperbolicPi_of_charTwo h₂ with
        ⟨m₂, hm₂, he₂⟩ | ⟨k₂, hk₂, he₂⟩
      · exact absurd ((arfInvariant_eq_zero_iff_equivalent_hyperbolicPi h₂ hb₂).mpr ⟨m₂, hm₂, he₂⟩)
          h0'
      · have hkk : k₁ = k₂ := by omega
        subst hkk
        exact he₁.trans he₂.symm

/-- **Arf classification theorem**: over a finite field `K` of characteristic `2`, two
finite-dimensional quadratic spaces with nondegenerate polar bilinear forms are isometric if and
only if they have the same dimension and the same Arf invariant. -/
theorem equivalent_iff_finrank_eq_and_arfInvariant_eq_of_charTwo
    {K V W : Type*} [Field K] [Finite K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (h₁ : Q₁.polarBilin.Nondegenerate) (h₂ : Q₂.polarBilin.Nondegenerate) :
    Q₁.Equivalent Q₂ ↔
      Module.finrank K V = Module.finrank K W ∧
        Q₁.arfInvariant (hasSymplecticPolarBasis_of_charTwo h₁) =
          Q₂.arfInvariant (hasSymplecticPolarBasis_of_charTwo h₂) :=
  equivalent_iff_finrank_eq_and_arfInvariant_eq_of_hasSymplecticPolarBasis h₁ h₂
    (hasSymplecticPolarBasis_of_charTwo h₁) (hasSymplecticPolarBasis_of_charTwo h₂)

/-- **Witt cancellation in characteristic `2` (right factor)**: over a finite field of
characteristic `2`, if `Q₁ ⊥ Q₃ ≃ Q₂ ⊥ Q₃` with nondegenerate polar forms, then `Q₁ ≃ Q₂`. -/
theorem equivalent_of_prod_equivalent_of_charTwo
    {K V₁ V₂ V₃ : Type*} [Field K] [Finite K] [CharP K 2]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₃]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} {Q₃ : QuadraticForm K V₃}
    (h₁ : Q₁.polarBilin.Nondegenerate) (h₂ : Q₂.polarBilin.Nondegenerate)
    (h₃ : Q₃.polarBilin.Nondegenerate)
    (heq : (Q₁.prod Q₃).Equivalent (Q₂.prod Q₃)) :
    Q₁.Equivalent Q₂ := by
  have h₁₃ : (Q₁.prod Q₃).polarBilin.Nondegenerate := polarBilin_prod_nondegenerate h₁ h₃
  have h₂₃ : (Q₂.prod Q₃).polarBilin.Nondegenerate := polarBilin_prod_nondegenerate h₂ h₃
  let hb₁ := hasSymplecticPolarBasis_of_charTwo h₁
  let hb₂ := hasSymplecticPolarBasis_of_charTwo h₂
  let hb₃ := hasSymplecticPolarBasis_of_charTwo h₃
  obtain ⟨hdim, harf⟩ :=
    (equivalent_iff_finrank_eq_and_arfInvariant_eq_of_hasSymplecticPolarBasis h₁₃ h₂₃
      (hb₁.prod hb₃) (hb₂.prod hb₃)).mp heq
  have hdim12 : Module.finrank K V₁ = Module.finrank K V₂ := by
    rw [Module.finrank_prod, Module.finrank_prod] at hdim
    omega
  rw [arfInvariant_prod hb₁ hb₃, arfInvariant_prod hb₂ hb₃, add_right_cancel_iff] at harf
  exact (equivalent_iff_finrank_eq_and_arfInvariant_eq_of_hasSymplecticPolarBasis h₁ h₂
    hb₁ hb₂).mpr ⟨hdim12, harf⟩

/-- **Witt cancellation in characteristic `2` (left factor)**: over a finite field of
characteristic `2`, if `Q₃ ⊥ Q₁ ≃ Q₃ ⊥ Q₂` with nondegenerate polar forms, then `Q₁ ≃ Q₂`. -/
theorem equivalent_of_prod_equivalent_right_of_charTwo
    {K V₁ V₂ V₃ : Type*} [Field K] [Finite K] [CharP K 2]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₃]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} {Q₃ : QuadraticForm K V₃}
    (h₁ : Q₁.polarBilin.Nondegenerate) (h₂ : Q₂.polarBilin.Nondegenerate)
    (h₃ : Q₃.polarBilin.Nondegenerate)
    (heq : (Q₃.prod Q₁).Equivalent (Q₃.prod Q₂)) :
    Q₁.Equivalent Q₂ := by
  obtain ⟨e⟩ := heq
  exact equivalent_of_prod_equivalent_of_charTwo h₁ h₂ h₃
    ⟨(QuadraticMap.IsometryEquiv.prodComm Q₁ Q₃).trans
      (e.trans (QuadraticMap.IsometryEquiv.prodComm Q₃ Q₂))⟩

end ClassificationAndCancellation

/-! ### 3. Orthogonal complements and Witt extension -/

section WittExtension

/-- Any finite-dimensional subspace on which `Q.polarBilin` restricts nondegenerately is
complementary to its polar orthogonal complement (in every characteristic). -/
theorem isCompl_orthogonal_of_polarBilin_nondegenerate
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (W : Submodule K V) [FiniteDimensional K W]
    (hW : (Q.restrict W).polarBilin.Nondegenerate) :
    IsCompl W (LinearMap.BilinForm.orthogonal Q.polarBilin W) := by
  have hres : (LinearMap.BilinForm.restrict Q.polarBilin W).Nondegenerate := by
    change (LinearMap.domRestrict₁₂ Q.polarBilin W W).Nondegenerate
    rwa [← QuadraticMap.polarBilin_restrict]
  have hinj : Function.Injective (LinearMap.BilinForm.restrict Q.polarBilin W) :=
    LinearMap.ker_eq_bot.mp (LinearMap.BilinForm.Nondegenerate.ker_eq_bot hres)
  have hbij : Function.Bijective (LinearMap.BilinForm.restrict Q.polarBilin W) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := W)).symm).mp hinj⟩
  have hsymm : (LinearMap.BilinForm.restrict Q.polarBilin W).IsSymm :=
    ⟨fun x y ↦ QuadraticMap.polar_comm Q (x : V) (y : V)⟩
  exact LinearMap.BilinForm.isCompl_orthogonal_of_restrict_bijective Q.polarBilin W hsymm hbij

/-- When `Q.polarBilin` is nondegenerate, the restriction of `Q.polarBilin` to the orthogonal
complement of a finite-dimensional polar-nondegenerate subspace is again nondegenerate. -/
theorem nondegenerate_polarBilin_restrict_orthogonal
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    (W : Submodule K V) [FiniteDimensional K W]
    (hW : (Q.restrict W).polarBilin.Nondegenerate) :
    (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin W)).polarBilin.Nondegenerate := by
  rw [QuadraticMap.polarBilin_restrict]
  exact LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_isCompl
    (QuadraticMap.isSymm_polarBilin Q).isRefl hQ
    (isCompl_orthogonal_of_polarBilin_nondegenerate Q W hW)

private lemma polarBilin_nondegenerate_of_isometryEquiv
    {K V₁ V₂ : Type*} [CommRing K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h₁ : Q₁.polarBilin.Nondegenerate) (f : Q₁.IsometryEquiv Q₂) :
    Q₂.polarBilin.Nondegenerate := by
  have hpol : ∀ x y, Q₂.polarBilin x y = Q₁.polarBilin (f.symm x) (f.symm y) := fun x y ↦ by
    simp
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (QuadraticMap.isSymm_polarBilin Q₂).isRefl).mpr fun x hx ↦ ?_
  have hs : f.symm x = 0 := h₁.1 (f.symm x) fun y ↦ by
    have hxy := hx (f y)
    rwa [hpol, f.symm_apply_apply] at hxy
  simpa using congrArg f hs

/-- **Witt's extension theorem in characteristic `2`**: over a finite field of characteristic `2`,
any isometry between polar-nondegenerate subspaces of a finite-dimensional polar-nondegenerate
quadratic space extends to a global isometry. -/
theorem exists_isometryEquiv_extension_of_charTwo
    {K V : Type*} [Field K] [Finite K] [CharP K 2] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {W W' : Submodule K V} (hW : (Q.restrict W).polarBilin.Nondegenerate)
    (f : (Q.restrict W).IsometryEquiv (Q.restrict W')) :
    ∃ e : Q.IsometryEquiv Q, ∀ x : W, e (x : V) = (f x : V) := by
  have hW' : (Q.restrict W').polarBilin.Nondegenerate :=
    polarBilin_nondegenerate_of_isometryEquiv hW f
  let P := LinearMap.BilinForm.orthogonal Q.polarBilin W
  let P' := LinearMap.BilinForm.orthogonal Q.polarBilin W'
  have hcomp : IsCompl W P := isCompl_orthogonal_of_polarBilin_nondegenerate Q W hW
  have hcomp' : IsCompl W' P' := isCompl_orthogonal_of_polarBilin_nondegenerate Q W' hW'
  let d : ((Q.restrict W).prod (Q.restrict P)).IsometryEquiv Q :=
    QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q W hcomp
  let d' : ((Q.restrict W').prod (Q.restrict P')).IsometryEquiv Q :=
    QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q W' hcomp'
  have hprod : ((Q.restrict W').prod (Q.restrict P)).Equivalent
      ((Q.restrict W').prod (Q.restrict P')) :=
    ⟨(f.symm.prod (QuadraticMap.IsometryEquiv.refl _)).trans (d.trans d'.symm)⟩
  have hP : (Q.restrict P).polarBilin.Nondegenerate :=
    nondegenerate_polarBilin_restrict_orthogonal hQ W hW
  have hP' : (Q.restrict P').polarBilin.Nondegenerate :=
    nondegenerate_polarBilin_restrict_orthogonal hQ W' hW'
  obtain ⟨g⟩ : (Q.restrict P).Equivalent (Q.restrict P') :=
    equivalent_of_prod_equivalent_right_of_charTwo hP hP' hW' hprod
  refine ⟨d.symm.trans ((f.prod g).trans d'), fun x ↦ ?_⟩
  rw [QuadraticMap.IsometryEquiv.trans_apply, QuadraticMap.IsometryEquiv.trans_apply]
  have hd : d.symm (x : V) = (x, 0) := by
    rw [QuadraticMap.IsometryEquiv.prodRestrictOrthogonal_symm_apply]
    have hx := Submodule.prodEquivOfIsCompl_symm_apply_left (p := W) (q := P) hcomp x
    rw [Submodule.prodEquivOfIsCompl_symm_apply] at hx
    exact hx
  rw [hd]
  have hfg : (f.prod g) (x, 0) = (f x, 0) := Prod.ext rfl (map_zero g)
  rw [hfg]
  change QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q W' hcomp' (f x, 0) = (f x : V)
  rw [QuadraticMap.IsometryEquiv.prodRestrictOrthogonal_apply]
  simp

/-- **Unified finite-field Witt extension theorem (all characteristics)**: over any finite field
`K`, any isometry between polar-nondegenerate subspaces of a finite-dimensional polar-nondegenerate
quadratic space extends to a global isometry. -/
theorem exists_isometryEquiv_extension_of_finite
    {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {W W' : Submodule K V} (hW : (Q.restrict W).polarBilin.Nondegenerate)
    (f : (Q.restrict W).IsometryEquiv (Q.restrict W')) :
    ∃ e : Q.IsometryEquiv Q, ∀ x : W, e (x : V) = (f x : V) := by
  by_cases h2 : (2 : K) = 0
  · have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    exact exists_isometryEquiv_extension_of_charTwo hQ hW f
  · let _ : Invertible (2 : K) := invertibleOfNonzero h2
    exact f.exists_extension (QuadraticMap.nondegenerate_polar_iff.mp hW)

end WittExtension

end QuadraticForm
