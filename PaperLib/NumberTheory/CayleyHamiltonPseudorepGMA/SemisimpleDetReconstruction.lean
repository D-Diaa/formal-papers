module

public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.ProductDeterminantLaw
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.SimpleModule.Basic

import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.GeneralizedMatrixAlgebra
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

/-!
# Semisimple Determinant-Law Reconstruction over Fields

Building on `ProductDeterminantLaw`, this module proves Jacobson-radical vanishing and
semisimplicity of finite-dimensional quotients `R ⧸ D.kerIdeal`, classifies determinant laws on
matrix algebras `M_n(k)` and finite products `∏ i, M_{d_i}(k)` over an arbitrary field `k` via
transvections, and establishes absolute semisimple reconstruction over algebraically closed fields
(Chenevier 2014, §2; Bellaïche–Chenevier 2009, Proposition 1.3.1), under standard Lean axioms.

## Main Results

* `PolynomialLaw.DeterminantLaw.jacobson_quotientKerIdeal_eq_bot` and
  `isSemisimpleRing_quotientKerIdeal`: Jacobson-radical vanishing and semisimplicity of
  finite-dimensional `R ⧸ D.kerIdeal`.
* `PolynomialLaw.DeterminantLaw.exists_finProd_pow_piMatrix` and `exists_pow_ofMatrixDet`:
  classification of determinant laws on `∏ i, M_{d_i}(k)` and `M_n(k)` over any field `k`.
* `PolynomialLaw.DeterminantLaw.semisimple_detLaw_reconstruction_algClosed`: absolute semisimple
  reconstruction over an algebraically closed field `k`.
* `PolynomialLaw.DeterminantLaw.exists_nontrivial_semisimple_reconstruction_of_field` and
  `exists_nontrivial_semisimple_reconstruction_algClosed`: concrete non-vacuity witnesses.
-/

open scoped TensorProduct Polynomial Matrix
open Polynomial TensorProduct

namespace PolynomialLaw.DeterminantLaw

public noncomputable section

universe u v

/-! ### Part 3: Jacobson Radical Vanishing and Semisimplicity of `R ⧸ D.kerIdeal` -/

section JacobsonSemisimple

variable {k : Type u} [Field k] {R : Type v} [Ring R] [Algebra k R] {d : ℕ}

private lemma exists_mvPoly_lift_det {B : Type u} [CommRing B] {Q : Type v} [Ring Q] [Algebra B Q]
    {S : Type*} [CommRing S] [Algebra B S] (z : S ⊗[B] Q) :
    ∃ (n : ℕ) (t : Fin n → Q) (φ : MvPolynomial (Fin n) B →ₐ[B] S),
      φ.toLinearMap.rTensor Q (∑ i : Fin n, MvPolynomial.X i ⊗ₜ[B] t i) = z := by
  have hlist : ∃ L : List (S × Q), z = (L.map fun p ↦ p.1 ⊗ₜ[B] p.2).sum := by
    induction z using TensorProduct.inductionOn with
    | tmul s q => exact ⟨[(s, q)], by simp⟩
    | add _ _ h₁ h₂ =>
      rcases h₁ with ⟨L₁, rfl⟩; rcases h₂ with ⟨L₂, rfl⟩; exact ⟨L₁ ++ L₂, by simp⟩
  rcases hlist with ⟨L, rfl⟩
  refine ⟨L.length, fun i ↦ (L.get i).2, MvPolynomial.aeval fun i ↦ (L.get i).1, ?_⟩
  rw [map_sum, ← List.sum_ofFn]; congr 1
  rw [show List.ofFn (fun i : Fin L.length ↦
      ((MvPolynomial.aeval fun i : Fin L.length ↦ (L.get i).1).toLinearMap.rTensor Q)
        (MvPolynomial.X i ⊗ₜ[B] (L.get i).2)) =
      List.ofFn (fun i : Fin L.length ↦ (L.get i).1 ⊗ₜ[B] (L.get i).2) by
    congr 1; ext i; rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X]]
  exact List.ext_getElem (by simp) (by simp)

private lemma pow_eq_zero_of_ideal_pow_eq_bot {Q : Type v} [Ring Q] [Algebra k Q]
    {J : Ideal Q} [J.IsTwoSided] {N : ℕ} (hJN : J ^ N = ⊥) {S : Type*} [CommRing S] [Algebra k S]
    {r : Q} (hr : r ∈ J) (z : S ⊗[k] Q) :
    ((1 : S) ⊗ₜ[k] r * z) ^ N = 0 := by
  let T : ℕ → Submodule S (S ⊗[k] Q) :=
    fun n ↦ Submodule.span S {w : S ⊗[k] Q | ∃ q ∈ J ^ n, w = (1 : S) ⊗ₜ[k] q}
  have hT1 : (1 : S) ⊗ₜ[k] r * z ∈ T 1 := by
    induction z using TensorProduct.inductionOn with
    | tmul s q =>
      have hrq : r * q ∈ J ^ 1 := by
        rw [Submodule.pow_one]; exact Ideal.IsTwoSided.mul_mem_of_left q hr
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        show s ⊗ₜ[k] (r * q) = s • ((1 : S) ⊗ₜ[k] (r * q)) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ s (Submodule.subset_span ⟨r * q, hrq, rfl⟩)
    | add _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  have hTmul : ∀ {m : ℕ} {u v : S ⊗[k] Q}, u ∈ T m → v ∈ T 1 → u * v ∈ T (m + 1) := by
    intro m u v hu hv
    induction hu using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨a, ha, rfl⟩
      induction hv using Submodule.span_induction with
      | mem _ hy =>
        rcases hy with ⟨b, hb, rfl⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rw [Submodule.pow_one] at hb
        exact Submodule.subset_span ⟨a * b, Submodule.pow_succ J ▸ Ideal.mul_mem_mul ha hb, rfl⟩
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul s _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ s ih
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul s _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ s ih
  have hpow : ∀ n : ℕ, ((1 : S) ⊗ₜ[k] r * z) ^ n ∈ T n := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero]
      exact Submodule.subset_span
        ⟨1, by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, rfl⟩
    | succ n ih => rw [pow_succ]; exact hTmul ih hT1
  have hTbot : T N = ⊥ := by
    rw [eq_bot_iff, Submodule.span_le]; rintro w ⟨q, hq, rfl⟩
    rw [hJN, Ideal.mem_bot] at hq; subst hq; simp
  exact (Submodule.mem_bot S).mp (hTbot ▸ hpow N)

private lemma isUnit_one_sub_of_pow_eq_zero {T : Type*} [Ring T] {w : T} {N : ℕ}
    (hw : w ^ N = 0) : IsUnit (1 - w) := by
  let inv : T := ∑ j ∈ Finset.range N, w ^ j
  have hmul_right : (1 - w) * inv = 1 := by
    rw [sub_mul, one_mul, Finset.mul_sum,
      show ∑ j ∈ Finset.range N, w * w ^ j = ∑ j ∈ Finset.range N, w ^ (j + 1) from
        Finset.sum_congr rfl fun j _ ↦ (pow_succ' w j).symm]
    rcases N with _ | N
    · simp at hw; have : Subsingleton T := subsingleton_of_zero_eq_one hw.symm
      exact Subsingleton.elim _ _
    · dsimp only [inv]
      rw [Finset.sum_range_succ' (fun j ↦ w ^ j), Finset.sum_range_succ (fun j ↦ w ^ (j + 1)),
        pow_zero, hw, add_zero]; abel
  have hcomm : Commute inv (1 - w) :=
    Commute.sum_left _ _ _ fun j _ ↦ (Commute.one_right _).sub_right ((Commute.refl w).pow_left j)
  exact ⟨⟨1 - w, inv, hmul_right, hcomm.eq.trans hmul_right⟩, rfl⟩

private lemma poly_eq_one_of_isUnit_of_coeff_zero {P : Type*} [CommRing P] [IsDomain P]
    {f : Polynomial P} (hf : IsUnit f) (h0 : f.coeff 0 = 1) : f = 1 := by
  rcases hf with ⟨u, rfl⟩
  have hdeg : (u : Polynomial P).natDegree +
      ((u⁻¹ : (Polynomial P)ˣ) : Polynomial P).natDegree = 0 := by
    rw [← Polynomial.natDegree_mul u.ne_zero u⁻¹.ne_zero, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Polynomial.natDegree_one]
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_add_eq_zero_right hdeg), h0, map_one]

private lemma map_charpolyRev_baseChange {Q : Type v} [Ring Q] [Algebra k Q]
    (DQ : DeterminantLaw k Q d) {P S : Type*} [CommRing P] [Algebra k P] [CommRing S] [Algebra k S]
    (φ : P →ₐ[k] S) (w : P ⊗[k] Q) :
    ((DQ.baseChange P).charpolyRev w).map φ.toRingHom =
      (DQ.baseChange S).charpolyRev (φ.toLinearMap.rTensor Q w) := by
  let φX : Polynomial P →ₐ[k] Polynomial S := Polynomial.mapAlgHom φ
  change φX ((DQ.baseChange P).charpolyRev w) = _
  rw [charpolyRev_def, charpolyRev_def, eval_baseChange, eval_baseChange, DQ.eval_isCompat φX]
  congr 1; rw [map_sub, map_sub, map_sub]; congr 1
  · change φX.toLinearMap.rTensor Q
        (TensorProduct.AlgebraTensorModule.cancelBaseChange k P (Polynomial P) (Polynomial P) Q
          ((1 : Polynomial P) ⊗ₜ[P] ((1 : P) ⊗ₜ[k] (1 : Q)))) =
      TensorProduct.AlgebraTensorModule.cancelBaseChange k S (Polynomial S) (Polynomial S) Q
        ((1 : Polynomial S) ⊗ₜ[S] ((1 : S) ⊗ₜ[k] (1 : Q)))
    simp [φX]
  · induction w using TensorProduct.inductionOn with
    | tmul p q =>
      simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply, Algebra.smul_def, Polynomial.algebraMap_eq]
      change φX (Polynomial.C p * Polynomial.X) ⊗ₜ[k] q =
        (Polynomial.C (φ p) * Polynomial.X) ⊗ₜ[k] q
      simp [φX, map_mul]
    | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add]; rw [h₁, h₂]

/-- Over any field `k`, if `R ⧸ D.kerIdeal` is finite-dimensional over `k`, then its Jacobson
radical vanishes: `Ring.jacobson (R ⧸ D.kerIdeal) = ⊥`. -/
theorem jacobson_quotientKerIdeal_eq_bot (D : DeterminantLaw k R d)
    [FiniteDimensional k (R ⧸ D.kerIdeal)] :
    Ring.jacobson (R ⧸ D.kerIdeal) = ⊥ := by
  let Q := R ⧸ D.kerIdeal
  let DQ : DeterminantLaw k Q d := D.descendQuotient D.kerIdeal le_rfl
  have : IsArtinianRing Q := IsArtinianRing.of_finite k Q
  rcases IsArtinianRing.isNilpotent_jacobson Q with ⟨N, hJN⟩
  change Ring.jacobson Q ^ N = ⊥ at hJN
  rw [eq_bot_iff]; intro r hr
  have hr_ker : r ∈ DQ.kerIdeal := by
    rw [mem_kerIdeal_iff_charpolyRev_mul]; intro S _ _ z
    rcases exists_mvPoly_lift_det z with ⟨m, t, φ, hz⟩
    let P := MvPolynomial (Fin m) k
    let z₀ : P ⊗[k] Q := ∑ i : Fin m, MvPolynomial.X i ⊗ₜ[k] t i
    have hr_mul : φ.toLinearMap.rTensor Q ((1 : P) ⊗ₜ[k] r * z₀) = (1 : S) ⊗ₜ[k] r * z := by
      have hmul : ∀ x y : P ⊗[k] Q,
          φ.toLinearMap.rTensor Q (x * y) =
            φ.toLinearMap.rTensor Q x * φ.toLinearMap.rTensor Q y := fun x y ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul p₁ q₁ =>
          induction y using TensorProduct.inductionOn with
          | tmul p₂ q₂ => simp [Algebra.TensorProduct.tmul_mul_tmul, map_mul]
          | add _ _ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
        | add _ _ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
      rw [hmul, hz]; simp
    rw [← hr_mul, ← map_charpolyRev_baseChange DQ φ]
    have hP_one : (DQ.baseChange P).charpolyRev ((1 : P) ⊗ₜ[k] r * z₀) = 1 := by
      let w : P ⊗[k] Q := (1 : P) ⊗ₜ[k] r * z₀
      have hXwN : ((Polynomial.X : Polynomial P) ⊗ₜ[P] w) ^ N = 0 := by
        have hpow : ∀ n : ℕ, ((Polynomial.X : Polynomial P) ⊗ₜ[P] w) ^ n =
            ((Polynomial.X : Polynomial P) ^ n) ⊗ₜ[P] (w ^ n) := fun n ↦ by
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, pow_succ, pow_succ]
        rw [hpow N, pow_eq_zero_of_ideal_pow_eq_bot hJN hr z₀, TensorProduct.tmul_zero]
      have hunit : IsUnit ((DQ.baseChange P).charpolyRev w) := by
        rw [charpolyRev_def]
        exact (DQ.baseChange P).eval_isUnit (isUnit_one_sub_of_pow_eq_zero hXwN)
      exact poly_eq_one_of_isUnit_of_coeff_zero hunit ((DQ.baseChange P).coeff_charpolyRev_zero w)
    rw [hP_one, Polynomial.map_one]
  rw [kerIdeal_descendQuotient_kerIdeal D, TwoSidedIdeal.mem_bot] at hr_ker
  exact Ideal.mem_bot.mpr hr_ker

/-- Over any field `k`, if `R ⧸ D.kerIdeal` is finite-dimensional over `k`, then `R ⧸ D.kerIdeal`
is a semisimple ring. -/
theorem isSemisimpleRing_quotientKerIdeal (D : DeterminantLaw k R d)
    [FiniteDimensional k (R ⧸ D.kerIdeal)] :
    IsSemisimpleRing (R ⧸ D.kerIdeal) := by
  have : IsArtinianRing (R ⧸ D.kerIdeal) := IsArtinianRing.of_finite k (R ⧸ D.kerIdeal)
  exact (IsArtinianRing.isSemisimpleRing_iff_jacobson).mpr (jacobson_quotientKerIdeal_eq_bot D)

end JacobsonSemisimple

/-! ### Part 4: Classification of Determinant Laws on `M_n(k)` and `∏ i, M_{d_i}(k)` -/

section MatrixDetLawClassification

variable {k : Type u} [Field k] {d : ℕ}

private lemma baseChange_algHom_comp {R₁ R₂ R₃ : Type*} [Ring R₁] [Ring R₂] [Ring R₃]
    [Algebra k R₁] [Algebra k R₂] [Algebra k R₃] (g : R₂ →ₐ[k] R₃) (f : R₁ →ₐ[k] R₂)
    (S : Type*) [CommRing S] [Algebra k S] (x : S ⊗[k] R₁) :
    g.toLinearMap.baseChange S (f.toLinearMap.baseChange S x) =
      (g.comp f).toLinearMap.baseChange S x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

private lemma poly_eq_X_pow_of_mul_compat (f : Polynomial k)
    (hmul : ∀ (S : Type u) [CommRing S] [Algebra k S] (s₁ s₂ : S),
      Polynomial.aeval (s₁ * s₂) f = Polynomial.aeval s₁ f * Polynomial.aeval s₂ f)
    (hone : Polynomial.eval 1 f = 1) : ∃ m : ℕ, f = Polynomial.X ^ m := by
  classical
  have hXY := hmul (MvPolynomial (Fin 2) k) (MvPolynomial.X 0) (MvPolynomial.X 1)
  have haeval_mon : ∀ (u : MvPolynomial (Fin 2) k) (g : ℕ → Fin 2 →₀ ℕ),
      (∀ i, u ^ i = MvPolynomial.monomial (g i) (1 : k)) →
      Polynomial.aeval u f = ∑ i ∈ f.support, MvPolynomial.monomial (g i) (f.coeff i) :=
    fun u g hg ↦ by
      conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hg i]
      change MvPolynomial.C (f.coeff i) * MvPolynomial.monomial (g i) 1 = _
      rw [MvPolynomial.C_mul_monomial, mul_one]
  have h0 := haeval_mon (MvPolynomial.X 0) (fun i ↦ Finsupp.single 0 i)
    (fun i ↦ by simp [MvPolynomial.monomial_eq])
  have h1 := haeval_mon (MvPolynomial.X 1) (fun j ↦ Finsupp.single 1 j)
    (fun j ↦ by simp [MvPolynomial.monomial_eq])
  have h01 := haeval_mon (MvPolynomial.X 0 * MvPolynomial.X 1)
    (fun i ↦ Finsupp.single 0 i + Finsupp.single 1 i)
    (fun i ↦ by rw [mul_pow]; simp [MvPolynomial.monomial_eq])
  have hmul_eq : ∀ a b : ℕ, f.coeff a * f.coeff b = if a = b then f.coeff a else 0 := fun a b ↦ by
    let μ : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) k ↦ p.coeff μ) hXY
    rw [h01, h0, h1, Finset.sum_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at hcoeff
    have hlhs : (∑ i ∈ f.support, (MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 i) (f.coeff i)).coeff μ) =
        if a = b then f.coeff a else 0 := by
      simp only [MvPolynomial.coeff_monomial]; split_ifs with hab
      · subst hab
        have hcond : ∀ i, (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 i = μ) ↔ i = a :=
          fun i ↦ ⟨fun h ↦ by simpa [μ] using congrFun (congrArg DFunLike.coe h) (0 : Fin 2),
            fun h ↦ by subst h; rfl⟩
        simp_rw [hcond]
        by_cases ha : a ∈ f.support
        · rw [Finset.sum_ite_eq' f.support a, ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
        · rw [Finset.sum_ite_eq' f.support a, ite_eq_right_iff.mpr (fun h ↦ absurd h ha),
            Polynomial.notMem_support_iff.mp ha]
      · refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ?_ hab
        have h0' := congrFun (congrArg DFunLike.coe h) (0 : Fin 2)
        have h1' := congrFun (congrArg DFunLike.coe h) (1 : Fin 2)
        simp [μ] at h0' h1'; omega
    have hrhs : (∑ i ∈ f.support,
      (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) i) (f.coeff i) *
        ∑ j ∈ f.support, MvPolynomial.monomial (Finsupp.single (1 : Fin 2) j)
          (f.coeff j)).coeff μ) = f.coeff a * f.coeff b := by
      simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.coeff_monomial]
      have hcond : ∀ i j,
          (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = μ) ↔ i = a ∧ j = b :=
        fun i j ↦ ⟨fun h ↦ ⟨by simpa [μ] using congrFun (congrArg DFunLike.coe h) (0 : Fin 2),
          by simpa [μ] using congrFun (congrArg DFunLike.coe h) (1 : Fin 2)⟩,
          fun ⟨hi, hj⟩ ↦ by subst hi; subst hj; rfl⟩
      simp_rw [hcond]
      by_cases ha : a ∈ f.support
      · rw [Finset.sum_eq_single a]
        · by_cases hb : b ∈ f.support
          · rw [Finset.sum_eq_single b (fun j _ hjb ↦ by simp [hjb]) (fun h ↦ absurd hb h)]; simp
          · rw [Polynomial.notMem_support_iff.mp hb, mul_zero]
            exact Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ b from fun h ↦ hb (h ▸ hj)]
        · intro i _ hia; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
        · intro h; exact absurd ha h
      · rw [Polynomial.notMem_support_iff.mp ha, zero_mul]
        exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
          simp [show i ≠ a from fun h ↦ ha (h ▸ hi)]
    rw [hlhs, hrhs] at hcoeff; exact hcoeff.symm
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hone
  rcases Polynomial.support_nonempty.mpr hf_ne with ⟨m, hm⟩
  have hcm1 : f.coeff m = 1 :=
    mul_left_cancel₀ (Polynomial.mem_support_iff.mp hm) ((hmul_eq m m).trans (by simp))
  refine ⟨m, ?_⟩; ext a; rw [Polynomial.coeff_X_pow]
  by_cases ham : a = m
  · subst ham; simp [hcm1]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ham)]
    have h := hmul_eq a m
    rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' ham), hcm1, mul_one] at h; exact h

/-- Canonical `k`-algebra isomorphism `S ⊗[k] (∀ i, M_{d_i}(k)) ≃ₐ[k] ∀ i, M_{d_i}(S)`. -/
private def piMatrixTensorEquiv {r : ℕ} {d_blk : Fin r → ℕ} (S : Type*) [CommRing S] [Algebra k S] :
    (S ⊗[k] (∀ i : Fin r, Matrix (Fin (d_blk i)) (Fin (d_blk i)) k)) ≃ₐ[k]
      (∀ i : Fin r, Matrix (Fin (d_blk i)) (Fin (d_blk i)) S) := by
  classical
  let ψ : (S ⊗[k] (∀ i : Fin r, Matrix (Fin (d_blk i)) (Fin (d_blk i)) k)) →ₐ[k]
      (∀ i : Fin r, Matrix (Fin (d_blk i)) (Fin (d_blk i)) S) :=
    AlgHom.pi fun i ↦
      ((matrixEquivTensor (Fin (d_blk i)) k S).symm.toAlgHom.restrictScalars k).comp
        (Algebra.TensorProduct.map (AlgHom.id k S)
          (Pi.evalAlgHom k (fun j ↦ Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) i))
  let inv : (∀ i : Fin r, Matrix (Fin (d_blk i)) (Fin (d_blk i)) S) →
      S ⊗[k] (∀ i : Fin r, Matrix (Fin (d_blk i)) (Fin (d_blk i)) k) :=
    fun M ↦ ∑ i : Fin r, ∑ p : Fin (d_blk i) × Fin (d_blk i),
      M i p.1 p.2 ⊗ₜ[k] Pi.single (M := fun j ↦ Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) i
        (Matrix.single p.1 p.2 (1 : k))
  have hψ_tmul : ∀ (s : S) (f : ∀ j : Fin r, Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) (i : Fin r),
      ψ (s ⊗ₜ[k] f) i = s • (f i).map (algebraMap k S) := fun s f i ↦ by
    change (matrixEquivTensor (Fin (d_blk i)) k S).symm (s ⊗ₜ[k] f i) = _
    simp [matrixEquivTensor_apply_symm]
  have hright : ∀ M, ψ (inv M) = M := fun M ↦ by
    ext j a b; simp only [inv, map_sum, Finset.sum_apply, Matrix.sum_apply, hψ_tmul]
    rw [Finset.sum_eq_single j]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hcb
          simp only [Pi.single_eq_same, Matrix.smul_apply, Matrix.map_apply, Matrix.single_apply,
            smul_eq_mul]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hcb), map_zero, mul_zero]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro c _ hca; refine Finset.sum_eq_zero fun e _ ↦ ?_
        simp only [Pi.single_eq_same, Matrix.smul_apply, Matrix.map_apply, Matrix.single_apply,
          smul_eq_mul]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hca), map_zero, mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro i _ hij; refine Finset.sum_eq_zero fun p _ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hleft : ∀ x, inv (ψ x) = x := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul s f =>
      have hf : f = ∑ i : Fin r, ∑ p : Fin (d_blk i) × Fin (d_blk i),
          (f i p.1 p.2) • Pi.single (M := fun j ↦ Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) i
            (Matrix.single p.1 p.2 (1 : k)) := by
        ext j a b
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · simp
            · intro c _ hcb
              rw [Pi.single_eq_same, Matrix.single_apply,
                ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hcb), mul_zero]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          · intro c _ hca; refine Finset.sum_eq_zero fun e _ ↦ ?_
            rw [Pi.single_eq_same, Matrix.single_apply,
              ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hca), mul_zero]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro i _ hij; refine Finset.sum_eq_zero fun p _ ↦ by
            simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      conv_rhs => rw [hf]
      simp only [inv, hψ_tmul, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      congr 1; simp [Algebra.smul_def, mul_comm]
    | add _ _ h₁ h₂ =>
      simp only [inv, map_add, Pi.add_apply, Matrix.add_apply, TensorProduct.add_tmul,
        Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) h₁ h₂
  exact AlgEquiv.ofBijective ψ ⟨Function.LeftInverse.injective hleft,
    Function.RightInverse.surjective hright⟩

private lemma piMatrixTensorEquiv_apply {r : ℕ} {d_blk : Fin r → ℕ} (S : Type*) [CommRing S]
    [Algebra k S] (x : S ⊗[k] (∀ j : Fin r, Matrix (Fin (d_blk j)) (Fin (d_blk j)) k)) (i : Fin r) :
    piMatrixTensorEquiv (k := k) (d_blk := d_blk) S x i =
      (matrixEquivTensor (Fin (d_blk i)) k S).symm
        ((Pi.evalAlgHom k (fun j ↦ Matrix (Fin (d_blk j)) (Fin (d_blk j)) k)
          i).toLinearMap.baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ h₁ h₂ => rw [map_add, Pi.add_apply, map_add, map_add, h₁, h₂]

private def blockSlotTensor {r : ℕ} {d_blk : Fin r → ℕ} (i : Fin r) (S : Type*) [CommRing S]
    [Algebra k S] (M : Matrix (Fin (d_blk i)) (Fin (d_blk i)) S) :
    S ⊗[k] (∀ j : Fin r, Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) :=
  let _ := Classical.decEq (Fin r)
  (piMatrixTensorEquiv (k := k) (d_blk := d_blk) S).symm (Function.update 1 i M)

private lemma blockSlotTensor_one {r : ℕ} {d_blk : Fin r → ℕ} (i : Fin r) (S : Type*)
    [CommRing S] [Algebra k S] : blockSlotTensor (k := k) (d_blk := d_blk) i S 1 = 1 := by
  classical simp [blockSlotTensor]

private lemma blockSlotTensor_mul {r : ℕ} {d_blk : Fin r → ℕ} (i : Fin r) (S : Type*)
    [CommRing S] [Algebra k S] (M N : Matrix (Fin (d_blk i)) (Fin (d_blk i)) S) :
    blockSlotTensor (k := k) (d_blk := d_blk) i S (M * N) =
      blockSlotTensor (k := k) (d_blk := d_blk) i S M *
        blockSlotTensor (k := k) (d_blk := d_blk) i S N := by
  classical
  simp only [blockSlotTensor, ← map_mul]; congr 1; ext j a b
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

private lemma rTensor_blockSlotTensor {r : ℕ} {d_blk : Fin r → ℕ} (i : Fin r)
    {S T : Type*} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (φ : S →ₐ[k] T) (M : Matrix (Fin (d_blk i)) (Fin (d_blk i)) S) :
    φ.toLinearMap.rTensor _ (blockSlotTensor (k := k) (d_blk := d_blk) i S M) =
      blockSlotTensor (k := k) (d_blk := d_blk) i T (M.map φ) := by
  classical
  apply (piMatrixTensorEquiv (k := k) (d_blk := d_blk) T).injective
  conv_rhs => rw [blockSlotTensor, AlgEquiv.apply_symm_apply]
  have hcomm : ∀ z, piMatrixTensorEquiv (k := k) (d_blk := d_blk) T (φ.toLinearMap.rTensor _ z) =
      fun j ↦ (piMatrixTensorEquiv (k := k) (d_blk := d_blk) S z j).map φ := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul s f =>
      ext j a b
      rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, piMatrixTensorEquiv_apply,
        piMatrixTensorEquiv_apply]
      simp [matrixEquivTensor_apply_symm, map_mul, AlgHom.commutes]
    | add _ _ h₁ h₂ => ext j a b; simp [map_add, h₁, h₂]
  rw [hcomm, blockSlotTensor, AlgEquiv.apply_symm_apply]
  ext j a b; by_cases hji : j = i
  · subst hji; simp [Matrix.map_apply]
  · simp [hji, Matrix.map_apply, Matrix.one_apply]

private lemma piMatrix_tensor_decomp {r : ℕ} {d_blk : Fin r → ℕ}
    (S : Type*) [CommRing S] [Algebra k S]
    (x : S ⊗[k] (∀ j : Fin r, Matrix (Fin (d_blk j)) (Fin (d_blk j)) k)) :
    x = ((List.finRange r).map fun i ↦ blockSlotTensor (k := k) (d_blk := d_blk) i S
      (piMatrixTensorEquiv (k := k) (d_blk := d_blk) S x i)).prod := by
  classical
  apply (piMatrixTensorEquiv (k := k) (d_blk := d_blk) S).injective
  let f := piMatrixTensorEquiv (k := k) (d_blk := d_blk) S x
  have hprod : ∀ L : List (Fin r), L.Nodup →
      piMatrixTensorEquiv (k := k) (d_blk := d_blk) S
        (L.map fun i ↦ blockSlotTensor (k := k) (d_blk := d_blk) i S (f i)).prod =
        fun j ↦ if j ∈ L then f j else 1 := fun L hnd ↦ by
    induction L with
    | nil => simp; rfl
    | cons a L ih =>
      rw [List.nodup_cons] at hnd; rw [List.map_cons, List.prod_cons, map_mul, ih hnd.2]
      ext j p q; simp only [blockSlotTensor, AlgEquiv.apply_symm_apply, Pi.mul_apply]
      by_cases hja : j = a
      · subst hja; simp [hnd.1]
      · simp [hja]
  rw [hprod (List.finRange r) (List.nodup_finRange r)]; ext j p q; simp [f]

private lemma eval_blockSlotTensor_eq_det_pow {r : ℕ} {d_blk : Fin r → ℕ}
    (hd : ∀ i, 0 < d_blk i)
    (D : DeterminantLaw k (∀ j : Fin r, Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) d)
    (i : Fin r) :
    ∃ m : ℕ, ∀ (S : Type u) [CommRing S] [Algebra k S]
      (M : Matrix (Fin (d_blk i)) (Fin (d_blk i)) S),
      D.eval S (blockSlotTensor (k := k) (d_blk := d_blk) i S M) = M.det ^ m := by
  classical
  let n := d_blk i
  let z0 : Fin n := ⟨0, hd i⟩
  let diagEntry (a : Fin n) {S : Type u} [CommRing S] (s : S) : Matrix (Fin n) (Fin n) S :=
    Matrix.diagonal (Function.update (fun _ ↦ (1 : S)) a s)
  have hdiag_mul : ∀ (a : Fin n) (S : Type u) [CommRing S] (s₁ s₂ : S),
      diagEntry a (s₁ * s₂) = diagEntry a s₁ * diagEntry a s₂ := fun a S _ s₁ s₂ ↦ by
    ext p q; by_cases hpq : p = q
    · subst hpq; by_cases hpa : p = a <;> simp [diagEntry, hpa]
    · simp [diagEntry, hpq]
  have hdiag_one : ∀ (a : Fin n) (S : Type u) [CommRing S],
      diagEntry a (1 : S) = 1 := fun a S _ ↦ by
    ext p q; by_cases hpq : p = q
    · subst hpq; by_cases hpa : p = a <;> simp [diagEntry, hpa]
    · simp [diagEntry, hpq]
  let f : Polynomial k := D.eval (Polynomial k)
    (blockSlotTensor (k := k) (d_blk := d_blk) i (Polynomial k) (diagEntry z0 Polynomial.X))
  have haeval_f : ∀ (S : Type u) [CommRing S] [Algebra k S] (s : S),
      Polynomial.aeval s f =
        D.eval S (blockSlotTensor (k := k) (d_blk := d_blk) i S (diagEntry z0 s)) := by
    intro S _ _ s
    let ev : Polynomial k →ₐ[k] S := Polynomial.aeval s
    change ev f = _; rw [D.eval_isCompat ev, rTensor_blockSlotTensor]
    congr 2; ext p q; by_cases hpq : p = q
    · subst hpq; by_cases hp0 : p = z0 <;> simp [diagEntry, ev, hp0]
    · simp [diagEntry, hpq]
  rcases poly_eq_X_pow_of_mul_compat f
      (fun S _ _ s₁ s₂ ↦ by
        rw [haeval_f, haeval_f, haeval_f, hdiag_mul, blockSlotTensor_mul, eval_mul])
      (by
        have h := haeval_f k (1 : k)
        rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at h
        rw [h, hdiag_one, blockSlotTensor_one, eval_one]) with ⟨m, hfm⟩
  refine ⟨m, ?_⟩
  have hdiag0 : ∀ (S : Type u) [CommRing S] [Algebra k S] (s : S),
      D.eval S (blockSlotTensor (k := k) (d_blk := d_blk) i S (diagEntry z0 s)) = s ^ m :=
    fun S _ _ s ↦ by rw [← haeval_f S s, hfm, map_pow, Polynomial.aeval_X]
  have hdiaga : ∀ (S : Type u) [CommRing S] [Algebra k S] (a : Fin n) (s : S),
      D.eval S (blockSlotTensor (k := k) (d_blk := d_blk) i S (diagEntry a s)) = s ^ m := by
    intro S _ _ a s
    let σ : Equiv.Perm (Fin n) := Equiv.swap z0 a
    let P : Matrix (Fin n) (Fin n) S := Matrix.of fun p q ↦ if σ p = q then 1 else 0
    have hPP : P * P = 1 := by
      ext p q; simp only [P, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ p)]
      · simp [σ, Matrix.one_apply]
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hconj : P * diagEntry z0 s * P = diagEntry a s := by
      ext p q; simp only [P, Matrix.mul_apply, Matrix.of_apply, diagEntry, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (σ p)]
      · rw [Finset.sum_eq_single (σ p)]
        · simp only [↓reduceIte, one_mul]
          by_cases hpq : p = q
          · subst hpq
            have hσ2 : σ (σ p) = p := Equiv.swap_apply_self z0 a p
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hσ2 h), mul_one,
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            by_cases hpa : p = a
            · subst hpa; simp [σ]
            · have hσp : σ p ≠ z0 := fun h ↦ hpa (by
                have := congrArg σ h; rwa [hσ2, Equiv.swap_apply_left] at this)
              simp [hpa, hσp]
          · have hσ2 : σ (σ p) ≠ q := by rwa [Equiv.swap_apply_self]
            simp [hpq, hσ2]
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        rw [Finset.sum_eq_zero (fun b _ ↦ by
          by_cases hσb : σ p = b
          · subst hσb; simp [Ne.symm hc]
          · simp [hσb]), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    let u : (S ⊗[k] (∀ j : Fin r, Matrix (Fin (d_blk j)) (Fin (d_blk j)) k))ˣ :=
      ⟨blockSlotTensor (k := k) (d_blk := d_blk) i S P,
        blockSlotTensor (k := k) (d_blk := d_blk) i S P,
        by rw [← blockSlotTensor_mul, hPP, blockSlotTensor_one],
        by rw [← blockSlotTensor_mul, hPP, blockSlotTensor_one]⟩
    rw [← hconj, blockSlotTensor_mul, blockSlotTensor_mul, D.eval_conj u, hdiag0]
  have hdiag_all : ∀ (S : Type u) [CommRing S] [Algebra k S] (v : Fin n → S),
      D.eval S (blockSlotTensor (k := k) (d_blk := d_blk) i S (Matrix.diagonal v)) =
        (Matrix.diagonal v).det ^ m := by
    intro S _ _ v
    have hprod_mat : ∀ L : List (Fin n), L.Nodup →
        (L.map fun a ↦ diagEntry a (v a)).prod =
          Matrix.diagonal (fun a ↦ if a ∈ L then v a else 1) := fun L hnd ↦ by
      induction L with
      | nil => ext p q; by_cases hpq : p = q <;> simp [hpq]
      | cons a L ih =>
        rw [List.nodup_cons] at hnd; rw [List.map_cons, List.prod_cons, ih hnd.2]
        ext p q; by_cases hpq : p = q
        · subst hpq; by_cases hpa : p = a
          · subst hpa; simp [diagEntry, hnd.1]
          · simp [diagEntry, hpa]
        · simp [diagEntry, hpq]
    have hv_eq : Matrix.diagonal v = ((List.finRange n).map fun a ↦ diagEntry a (v a)).prod := by
      rw [hprod_mat (List.finRange n) (List.nodup_finRange n)]; ext p q; simp
    have hprod_eval : ∀ L : List (Fin n),
        D.eval S (blockSlotTensor (k := k) (d_blk := d_blk) i S
          (L.map fun a ↦ diagEntry a (v a)).prod) = (L.map fun a ↦ (v a) ^ m).prod := fun L ↦ by
      induction L with
      | nil => simp [blockSlotTensor_one]
      | cons a L ih =>
        rw [List.map_cons, List.prod_cons, blockSlotTensor_mul, eval_mul, hdiaga, ih,
          List.map_cons, List.prod_cons]
    conv_lhs => rw [hv_eq]
    rw [hprod_eval, ← Fin.prod_univ_def, Matrix.det_diagonal, Finset.prod_pow]
  have htransvec : ∀ (S : Type u) [CommRing S] [Algebra k S]
      (t : Matrix.TransvectionStruct (Fin n) S),
      D.eval S (blockSlotTensor (k := k) (d_blk := d_blk) i S t.toMatrix) = 1 := by
    intro S _ _ t; rcases t with ⟨a, b, hab, c⟩; rw [Matrix.TransvectionStruct.toMatrix_mk]
    have hslot : blockSlotTensor (k := k) (d_blk := d_blk) i S (Matrix.transvection a b c) =
        1 + c ⊗ₜ[k] Pi.single (M := fun j ↦ Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) i
          (Matrix.single a b (1 : k)) := by
      apply (piMatrixTensorEquiv (k := k) (d_blk := d_blk) S).injective
      rw [blockSlotTensor, AlgEquiv.apply_symm_apply, map_add, map_one]
      ext j p q; rw [Pi.add_apply, piMatrixTensorEquiv_apply]
      simp only [LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, Pi.evalAlgHom_apply,
        matrixEquivTensor_apply_symm, Pi.one_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, Pi.single_eq_same, Matrix.transvection,
          Matrix.add_apply, Matrix.single_apply]; split_ifs <;> simp
      · simp [hji]
    rw [hslot]
    let e_a : S ⊗[k] (∀ j : Fin r, Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) :=
      (1 : S) ⊗ₜ[k] Pi.single (M := fun j ↦ Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) i
        (Matrix.single a a (1 : k))
    let z_ab : S ⊗[k] (∀ j : Fin r, Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) :=
      c ⊗ₜ[k] Pi.single (M := fun j ↦ Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) i
        (Matrix.single a b (1 : k))
    have hea : e_a * e_a = e_a := by
      simp only [e_a, Algebra.TensorProduct.tmul_mul_tmul, one_mul]; congr 1; ext j p q
      by_cases hji : j = i
      · subst hji; simp [Matrix.single_mul_single_same]
      · simp [Pi.single_eq_of_ne hji]
    have hez : e_a * z_ab = z_ab := by
      simp only [e_a, z_ab, Algebra.TensorProduct.tmul_mul_tmul, one_mul]; congr 1; ext j p q
      by_cases hji : j = i
      · subst hji; simp [Matrix.single_mul_single_same]
      · simp [Pi.single_eq_of_ne hji]
    have hze : z_ab * e_a = 0 := by
      simp only [e_a, z_ab, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have h0 : Pi.single (M := fun j ↦ Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) i
          (Matrix.single a b (1 : k)) *
          Pi.single (M := fun j ↦ Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) i
          (Matrix.single a a (1 : k)) = 0 := by
        ext j p q; by_cases hji : j = i
        · subst hji; simp [Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hab)]
        · simp [Pi.single_eq_of_ne hji]
      rw [h0, TensorProduct.tmul_zero]
    exact GeneralizedMatrixAlgebra.eval_one_add_offDiag_eq_one D S hea hez hze
  have hfield : ∀ (F : Type u) [Field F] [Algebra k F] (M : Matrix (Fin n) (Fin n) F),
      D.eval F (blockSlotTensor (k := k) (d_blk := d_blk) i F M) = M.det ^ m := fun F _ _ M ↦
    Matrix.diagonal_transvection_induction
      (fun A : Matrix (Fin n) (Fin n) F ↦
        D.eval F (blockSlotTensor (k := k) (d_blk := d_blk) i F A) = A.det ^ m)
      M (fun v _ ↦ hdiag_all F v) (fun t ↦ by rw [htransvec F t, t.det, one_pow])
      (fun A B hA hB ↦ by rw [blockSlotTensor_mul, eval_mul, hA, hB, Matrix.det_mul, mul_pow])
  let P := MvPolynomial (Fin n × Fin n) k
  let F := FractionRing P
  let Xmat : Matrix (Fin n) (Fin n) P := Matrix.of fun a b ↦ MvPolynomial.X (a, b)
  have hgeneric : D.eval P (blockSlotTensor (k := k) (d_blk := d_blk) i P Xmat) = Xmat.det ^ m := by
    apply IsFractionRing.injective P F
    let ι : P →ₐ[k] F := IsScalarTower.toAlgHom k P F
    change ι _ = ι _
    rw [D.eval_isCompat ι, rTensor_blockSlotTensor, hfield F (Xmat.map ι), map_pow]
    congr 1; exact (RingHom.map_det ι.toRingHom Xmat).symm
  intro S _ _ M
  let φ : P →ₐ[k] S := MvPolynomial.aeval (fun p : Fin n × Fin n ↦ M p.1 p.2)
  have hmap : Xmat.map φ = M := by
    ext a b
    exact MvPolynomial.aeval_X (fun p : Fin n × Fin n ↦ M p.1 p.2) (a, b)
  have hmap' : Xmat.map φ.toRingHom = M := hmap
  have h := congrArg φ hgeneric
  rw [D.eval_isCompat φ, rTensor_blockSlotTensor, hmap, map_pow] at h
  rw [h]; change φ.toRingHom Xmat.det ^ m = M.det ^ m
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap']

/-- Classification of determinant laws on a finite product of matrix algebras over any field `k`:
every degree-`d` determinant law on `∀ i : Fin r, M_{d_i}(k)` (`0 < d_i`) equals
`∏ i, (ofMatrixRep π_i)^{m_i}` with `∑ i, m_i * d_i = d`; if `D.kerIdeal = ⊥`, then `m_i > 0`. -/
theorem exists_finProd_pow_piMatrix {r : ℕ} {d_blk : Fin r → ℕ} (hd : ∀ i, 0 < d_blk i)
    (D : DeterminantLaw k (∀ i : Fin r, Matrix (Fin (d_blk i)) (Fin (d_blk i)) k) d) :
    ∃ (m : Fin r → ℕ) (hdeg : ∑ i : Fin r, m i * d_blk i = d),
      D = (finProd (fun i : Fin r ↦
        (ofMatrixRep (Pi.evalAlgHom k (fun j ↦ Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) i)).pow
          (m i))).castDegree hdeg ∧
      (D.kerIdeal = ⊥ → ∀ i : Fin r, 0 < m i) := by
  classical
  have hex := fun i ↦ eval_blockSlotTensor_eq_det_pow hd D i
  let m : Fin r → ℕ := fun i ↦ Classical.choose (hex i)
  have hm_spec : ∀ i (S : Type u) [CommRing S] [Algebra k S]
      (M : Matrix (Fin (d_blk i)) (Fin (d_blk i)) S),
      D.eval S (blockSlotTensor (k := k) (d_blk := d_blk) i S M) = M.det ^ (m i) :=
    fun i ↦ Classical.choose_spec (hex i)
  let D' := finProd (fun i : Fin r ↦
    (ofMatrixRep (Pi.evalAlgHom k (fun j ↦ Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) i)).pow
      (m i))
  have heval : ∀ (S : Type u) [CommRing S] [Algebra k S]
      (x : S ⊗[k] (∀ i : Fin r, Matrix (Fin (d_blk i)) (Fin (d_blk i)) k)),
      D.eval S x = D'.eval S x := fun S _ _ x ↦ by
    conv_lhs => rw [piMatrix_tensor_decomp S x]
    have hprod : ∀ (L : List (Fin r))
        (g : Fin r → S ⊗[k] (∀ i : Fin r, Matrix (Fin (d_blk i)) (Fin (d_blk i)) k)),
        D.eval S (L.map g).prod = (L.map fun i ↦ D.eval S (g i)).prod := fun L g ↦ by
      induction L with
      | nil => simp
      | cons a L ih =>
        rw [List.map_cons, List.prod_cons, eval_mul, ih, List.map_cons, List.prod_cons]
    rw [hprod, ← Fin.prod_univ_def]
    simp only [D', eval_finProd, eval_powLaw, eval_ofMatrixRep]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hm_spec i S, piMatrixTensorEquiv_apply]
  have hdeg : ∑ i : Fin r, m i * d_blk i = d := by
    have hX := heval (Polynomial k) (Polynomial.X ⊗ₜ[k] 1)
    rw [eval_algebraMap, eval_algebraMap] at hX
    have hnd := congrArg Polynomial.natDegree hX
    simp only [Polynomial.natDegree_X_pow] at hnd; exact hnd.symm
  refine ⟨m, hdeg, ext_eval fun S _ _ x ↦ by rw [eval_castDegree, heval S x], fun hbot i ↦ ?_⟩
  by_contra hle
  have hm0 : m i = 0 := Nat.eq_zero_of_not_pos hle
  let e_i : ∀ j : Fin r, Matrix (Fin (d_blk j)) (Fin (d_blk j)) k :=
    Pi.single (M := fun j ↦ Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) i 1
  have hei_ker : e_i ∈ D.kerIdeal := by
    rw [mem_kerIdeal_iff]; intro S _ _ x
    rw [heval S (x + (1 : S) ⊗ₜ[k] e_i), heval S x]
    simp only [D', eval_finProd, eval_powLaw, eval_ofMatrixRep]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [hm0]
    · have h0 : Pi.evalAlgHom k (fun l ↦ Matrix (Fin (d_blk l)) (Fin (d_blk l)) k) j e_i = 0 := by
        simp [e_i, Pi.single_eq_of_ne hji]
      rw [map_add, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, h0,
        TensorProduct.tmul_zero, add_zero]
  rw [hbot, TwoSidedIdeal.mem_bot] at hei_ker
  have : Nonempty (Fin (d_blk i)) := Fin.pos_iff_nonempty.mp (hd i)
  exact one_ne_zero (show (1 : Matrix (Fin (d_blk i)) (Fin (d_blk i)) k) = 0 by
    simpa [e_i] using congrFun hei_ker i)

/-- Classification of determinant laws on `Matrix (Fin n) (Fin n) k` over any field `k`:
every degree-`d` determinant law on `M_n(k)` (`0 < n`) is a power
`(ofMatrixDet k (Fin n)).pow m`. -/
theorem exists_pow_ofMatrixDet {n : ℕ} (hn : 0 < n)
    (D : DeterminantLaw k (Matrix (Fin n) (Fin n) k) d) :
    ∃ (m : ℕ) (hdeg : m * Fintype.card (Fin n) = d),
      D = ((ofMatrixDet k (Fin n)).pow m).castDegree hdeg := by
  let e : Matrix (Fin n) (Fin n) k ≃ₐ[k] (∀ _ : Fin 1, Matrix (Fin n) (Fin n) k) :=
    { toFun := fun M _ ↦ M, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl,
      right_inv := fun f ↦ by ext i a b; fin_cases i; rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  let D1 := D.compAlgHom e.symm.toAlgHom
  rcases exists_finProd_pow_piMatrix (d_blk := fun _ : Fin 1 ↦ n) (fun _ ↦ hn) D1 with
    ⟨m, hdeg, hD1, _⟩
  refine ⟨m 0, by simpa [Fintype.card_fin] using hdeg, ext_eval fun S _ _ x ↦ ?_⟩
  have h1 : D.eval S x = D1.eval S (e.toAlgHom.toLinearMap.baseChange S x) := by
    rw [show D1 = D.compAlgHom e.symm.toAlgHom from rfl, eval_compAlgHom, baseChange_algHom_comp,
      show e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id k _ from AlgHom.ext fun _ ↦ rfl]; simp
  rw [h1, hD1]
  simp only [eval_castDegree, eval_finProd, Fin.prod_univ_one, eval_powLaw, eval_ofMatrixRep,
    eval_ofMatrixDet]
  rw [baseChange_algHom_comp,
    show (Pi.evalAlgHom k (fun _ : Fin 1 ↦ Matrix (Fin n) (Fin n) k) 0).comp e.toAlgHom =
      AlgHom.id k _ from AlgHom.ext fun _ ↦ rfl]
  simp

end MatrixDetLawClassification

/-! ### Part 5: Absolute Semisimple Field Reconstruction over `[IsAlgClosed k]` -/

section AlgClosedReconstruction

variable {k : Type u} [Field k] [IsAlgClosed k] {R : Type v} [Ring R] [Algebra k R] {d : ℕ}

/-- **Absolute semisimple reconstruction (Chenevier §2; Bellaïche–Chenevier Prop. 1.3.1)**:
for any degree-`d` determinant law `D` on a `k`-algebra `R` over an algebraically closed field `k`
such that `R ⧸ D.kerIdeal` is finite-dimensional over `k`, there exist positive block dimensions
`d_blk : Fin r → ℕ`, positive multiplicities `m : Fin r → ℕ` with `∑ i, m i * d_blk i = d`, and
surjective matrix representations `ρ i : R →ₐ[k] M_{d_blk i}(k)` with pairwise distinct kernels
such that `(R ⧸ D.kerIdeal) ≃ₐ[k] ∀ i, M_{d_blk i}(k)` and `D = ∏ i, (ofMatrixRep (ρ i))^{m_i}`. -/
theorem semisimple_detLaw_reconstruction_algClosed (D : DeterminantLaw k R d)
    [FiniteDimensional k (R ⧸ D.kerIdeal)] :
    ∃ (r : ℕ) (d_blk m : Fin r → ℕ) (_ : ∀ i, 0 < d_blk i) (_ : ∀ i, 0 < m i)
      (hdeg : ∑ i : Fin r, m i * d_blk i = d)
      (ρ : ∀ i : Fin r, R →ₐ[k] Matrix (Fin (d_blk i)) (Fin (d_blk i)) k),
      (∀ i, Function.Surjective (ρ i)) ∧
      Pairwise (fun i j ↦
        TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom) ∧
      Nonempty ((R ⧸ D.kerIdeal) ≃ₐ[k] ∀ i : Fin r, Matrix (Fin (d_blk i)) (Fin (d_blk i)) k) ∧
      D = (finProd (fun i : Fin r ↦ (ofMatrixRep (ρ i)).pow (m i))).castDegree hdeg := by
  have : IsSemisimpleRing (R ⧸ D.kerIdeal) := isSemisimpleRing_quotientKerIdeal D
  let P := IsSemisimpleRing.splitWedderburnAlgebraPresentation k (R ⧸ D.kerIdeal)
  let r := P.blockCount
  let d_blk : Fin r → ℕ := P.degree
  have hd : ∀ i : Fin r, 0 < d_blk i := fun i ↦ Nat.pos_of_ne_zero (P.instNeZeroDegree i).out
  let e : (R ⧸ D.kerIdeal) ≃ₐ[k] ∀ i : Fin r, Matrix (Fin (d_blk i)) (Fin (d_blk i)) k := P.equiv
  let π : ∀ i : Fin r,
      (∀ j : Fin r, Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) →ₐ[k]
        Matrix (Fin (d_blk i)) (Fin (d_blk i)) k :=
    fun i ↦ Pi.evalAlgHom k (fun j ↦ Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) i
  let ρ : ∀ i : Fin r, R →ₐ[k] Matrix (Fin (d_blk i)) (Fin (d_blk i)) k :=
    fun i ↦ (π i).comp (e.toAlgHom.comp (quotientMkₐ k D.kerIdeal))
  have hsurj : ∀ i, Function.Surjective (ρ i) := fun i ↦
    (Function.surjective_eval i).comp (e.surjective.comp (quotientMkₐ_surjective (A :=
      k) D.kerIdeal))
  have hdist : Pairwise fun i j ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom := fun i j hij hker ↦ by
    classical
    let target : ∀ l : Fin r, Matrix (Fin (d_blk l)) (Fin (d_blk l)) k :=
      Pi.single (M := fun l ↦ Matrix (Fin (d_blk l)) (Fin (d_blk l)) k) j 1
    rcases (e.surjective.comp (quotientMkₐ_surjective (A := k) D.kerIdeal)) target with ⟨a, ha⟩
    have ha' : e (quotientMkₐ k D.kerIdeal a) = target := ha
    have ha_i : a ∈ TwoSidedIdeal.ker (ρ i).toRingHom := by
      rw [TwoSidedIdeal.mem_ker]; change (e (quotientMkₐ k D.kerIdeal a)) i = 0
      rw [ha']; simp [target, Pi.single_eq_of_ne hij]
    rw [hker, TwoSidedIdeal.mem_ker] at ha_i
    change (e (quotientMkₐ k D.kerIdeal a)) j = 0 at ha_i; rw [ha'] at ha_i
    have : Nonempty (Fin (d_blk j)) := Fin.pos_iff_nonempty.mp (hd j)
    exact one_ne_zero (by simp [target] at ha_i : (1 : Matrix (Fin (d_blk j)) (Fin (d_blk j)) k) =
      0)
  let DQ := D.descendQuotient D.kerIdeal le_rfl
  let DPi := DQ.compAlgHom e.symm.toAlgHom
  have hDPi_bot : DPi.kerIdeal = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    have hey : e.symm y ∈ DQ.kerIdeal := by
      rw [mem_kerIdeal_iff]; intro S _ _ x
      have hx : e.symm.toAlgHom.toLinearMap.baseChange S (e.toAlgHom.toLinearMap.baseChange S x) =
          x := by
        rw [baseChange_algHom_comp, show e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id k _ from
          AlgHom.ext fun z ↦ e.symm_apply_apply z]; simp
      have hy_eval := (DPi.mem_kerIdeal_iff.mp hy) S (e.toAlgHom.toLinearMap.baseChange S x)
      rw [show DPi = DQ.compAlgHom e.symm.toAlgHom from rfl, eval_compAlgHom, eval_compAlgHom,
        map_add, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, hx] at hy_eval
      exact hy_eval
    rw [kerIdeal_descendQuotient_kerIdeal D, TwoSidedIdeal.mem_bot] at hey
    rw [TwoSidedIdeal.mem_bot]; exact e.symm.injective (hey.trans (map_zero e.symm).symm)
  rcases exists_finProd_pow_piMatrix hd DPi with ⟨m, hdeg, hDPi, hm_pos⟩
  have hD_eq : D = (finProd (fun i : Fin r ↦ (ofMatrixRep (ρ i)).pow (m i))).castDegree hdeg := by
    apply ext_eval; intro S _ _ x
    have h1 : D.eval S x =
        DPi.eval S ((e.toAlgHom.comp (quotientMkₐ k D.kerIdeal)).toLinearMap.baseChange S x) := by
      rw [show DPi = DQ.compAlgHom e.symm.toAlgHom from rfl, eval_compAlgHom,
        baseChange_algHom_comp,
        show e.symm.toAlgHom.comp (e.toAlgHom.comp (quotientMkₐ k D.kerIdeal)) =
          quotientMkₐ k D.kerIdeal from AlgHom.ext fun a ↦ e.symm_apply_apply _,
        eval_descendQuotient_baseChange]
    rw [h1, hDPi]
    simp only [eval_castDegree, eval_finProd, eval_powLaw, eval_ofMatrixRep]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [baseChange_algHom_comp]
  exact ⟨r, d_blk, m, hd, hm_pos hDPi_bot, hdeg, ρ, hsurj, hdist, ⟨e⟩, hD_eq⟩

end AlgClosedReconstruction

/-! ### Part 6: Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness over any field `k`: on `R = M_1(k) × M_2(k)`, the product
determinant law `D = det₁ · det₂` of degree `3` is multiplicity-free with `D.kerIdeal = ⊥`,
recovers the canonical `k`-algebra isomorphism `(R ⧸ D.kerIdeal) ≃ₐ[k] M_1(k) × M_2(k)`,
is semisimple, and has trace `D.trace 1 = 3`. -/
theorem exists_nontrivial_semisimple_reconstruction_of_field (k : Type u) [Field k] :
    ∃ (R : Type u) (_ : Ring R) (_ : Algebra k R) (d : Fin 2 → ℕ)
      (ρ : ∀ i : Fin 2, R →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k)
      (D : DeterminantLaw k R (∑ i : Fin 2, d i)),
      d = ![1, 2] ∧ (∀ i, Function.Surjective (ρ i)) ∧
      Pairwise (fun i j ↦
        TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom) ∧
      D.kerIdeal = ⊥ ∧ IsSemisimpleRing (R ⧸ D.kerIdeal) ∧
      Nonempty ((R ⧸ D.kerIdeal) ≃ₐ[k] ∀ i : Fin 2, Matrix (Fin (d i)) (Fin (d i)) k) ∧
      D.trace 1 = (3 : k) := by
  let R := Matrix (Fin 1) (Fin 1) k × Matrix (Fin 2) (Fin 2) k
  let d : Fin 2 → ℕ := ![1, 2]
  have hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> decide
  let ρ : ∀ i : Fin 2, R →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k
    | ⟨0, _⟩ => AlgHom.fst k (Matrix (Fin 1) (Fin 1) k) (Matrix (Fin 2) (Fin 2) k)
    | ⟨1, _⟩ => AlgHom.snd k (Matrix (Fin 1) (Fin 1) k) (Matrix (Fin 2) (Fin 2) k)
  have hsurj : ∀ i : Fin 2, Function.Surjective (ρ i) := fun i ↦ by
    fin_cases i
    · intro M; exact ⟨(M, 0), rfl⟩
    · intro M; exact ⟨(0, M), rfl⟩
  have hdist : Pairwise fun i j : Fin 2 ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom := fun i j hij hEq ↦ by
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · have hmem : ((1 : Matrix (Fin 1) (Fin 1) k), (0 : Matrix (Fin 2) (Fin 2) k)) ∈
          TwoSidedIdeal.ker (ρ 1).toRingHom := by rw [TwoSidedIdeal.mem_ker]; rfl
      rw [← hEq, TwoSidedIdeal.mem_ker] at hmem
      have h10 : (1 : Matrix (Fin 1) (Fin 1) k) = 0 := hmem
      exact one_ne_zero (congrFun (congrFun h10 ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩)
    · have hmem : ((1 : Matrix (Fin 1) (Fin 1) k), (0 : Matrix (Fin 2) (Fin 2) k)) ∈
          TwoSidedIdeal.ker (ρ 1).toRingHom := by rw [TwoSidedIdeal.mem_ker]; rfl
      rw [hEq, TwoSidedIdeal.mem_ker] at hmem
      have h10 : (1 : Matrix (Fin 1) (Fin 1) k) = 0 := hmem
      exact one_ne_zero (congrFun (congrFun h10 ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩)
    · exact hij rfl
  let D := finProd (fun i : Fin 2 ↦ ofMatrixRep (ρ i))
  have hker : D.kerIdeal = ⊥ := by
    rw [kerIdeal_finProd_ofMatrixRep hd ρ hsurj hdist, eq_bot_iff]
    intro x hx; rw [TwoSidedIdeal.mem_iInf] at hx; rw [TwoSidedIdeal.mem_bot]
    exact Prod.ext ((TwoSidedIdeal.mem_ker (f := (ρ 0).toRingHom)).mp (hx 0))
      ((TwoSidedIdeal.mem_ker (f := (ρ 1).toRingHom)).mp (hx 1))
  let e := quotientKerIdealEquivPiMatrix hd ρ hsurj hdist
  have : FiniteDimensional k (R ⧸ D.kerIdeal) :=
    LinearEquiv.finiteDimensional e.symm.toLinearEquiv
  exact ⟨R, inferInstance, inferInstance, d, ρ, D, rfl, hsurj, hdist, hker,
    isSemisimpleRing_quotientKerIdeal D, ⟨e⟩, by rw [trace_one]; simp [d, Fin.sum_univ_two]⟩

/-- Concrete algebraically closed non-vacuity witness instantiated over `AlgebraicClosure ℚ`. -/
theorem exists_nontrivial_semisimple_reconstruction_algClosed :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra (AlgebraicClosure ℚ) R)
      (D : DeterminantLaw (AlgebraicClosure ℚ) R 3),
      D.kerIdeal = ⊥ ∧ Ring.jacobson (R ⧸ D.kerIdeal) = ⊥ ∧
      IsSemisimpleRing (R ⧸ D.kerIdeal) ∧ D.trace 1 = (3 : AlgebraicClosure ℚ) := by
  rcases exists_nontrivial_semisimple_reconstruction_of_field (AlgebraicClosure ℚ) with
    ⟨R, instR, instA, d, ρ, D, hd, _, _, hker, _, ⟨e⟩, htr⟩
  have hsum : ∑ i : Fin 2, d i = 3 := by rw [hd]; simp [Fin.sum_univ_two]
  let D3 : DeterminantLaw (AlgebraicClosure ℚ) R 3 := D.castDegree hsum
  have hker3 : D3.kerIdeal = ⊥ := by rw [kerIdeal_castDegree, hker]
  have : FiniteDimensional (AlgebraicClosure ℚ) (R ⧸ D3.kerIdeal) := by
    have hEq : D3.kerIdeal = D.kerIdeal := kerIdeal_castDegree _ _
    rw [hEq]; exact LinearEquiv.finiteDimensional e.symm.toLinearEquiv
  exact ⟨R, instR, instA, D3, hker3, jacobson_quotientKerIdeal_eq_bot D3,
    isSemisimpleRing_quotientKerIdeal D3, by simp [D3]⟩

end Witnesses

end

end PolynomialLaw.DeterminantLaw
