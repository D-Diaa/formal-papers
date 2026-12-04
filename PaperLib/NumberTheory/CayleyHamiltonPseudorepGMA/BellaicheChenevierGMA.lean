module

public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.HenselianIdempotentGMA
public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.GMADetCompatibility
public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.ProductDeterminantLaw
public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.SubmoduleGMA

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.RingTheory.Henselian.Basic

/-!
# Bellaïche–Chenevier Theorem 1.4.4: Henselian GMA Realization and Faithful Matrix Adaptation

This file proves Bellaïche–Chenevier (2009, Chapter 1, Theorem 1.4.4(i)–(ii)) unconditionally
from standard Lean axioms, building on characteristic-free diagonal determinant compatibility
(`GMADetCompatibility`) and Henselian idempotent lifting (`HenselianIdempotentGMA`).

## Main Definitions

* `GeneralizedMatrixAlgebra.sigmaFinEquiv`: canonical bijection
  `(Σ i : Fin r, Fin (d i)) ≃ Fin (∑ i : Fin r, d i)`.
* `GeneralizedMatrixAlgebra.extendMatrixRep`: canonical `K`-algebra extension
  `(K ⊗[A] R) →ₐ[K] Matrix (Fin n) (Fin n) K` of an `A`-algebra representation
  `R →ₐ[A] Matrix (Fin n) (Fin n) K`.

## Main Results

* `GeneralizedMatrixAlgebra.exists_gmaStructure_of_henselian_multiplicityFree`:
  Bellaïche–Chenevier Theorem 1.4.4(i) — Henselian GMA realization for multiplicity-free residual
  determinants.
* `GeneralizedMatrixAlgebra.exists_gmaStructure_chQuotient_of_henselian_multiplicityFree`:
  universal Cayley–Hamilton quotient corollary dropping the Cayley–Hamilton assumption on `R`.
* `GeneralizedMatrixAlgebra.exists_adapted_matrix_rep_of_product_of_fields`,
  `exists_faithful_submoduleGMA_of_gma`, and
  `exists_faithful_matrix_realization_of_product_of_fields`:
  Bellaïche–Chenevier Theorem 1.4.4(ii) — adaptation into `M_d(∏ F_s)` and faithful realization
  as a `SubmoduleGMA` with identical trace ideals.
* `GeneralizedMatrixAlgebra.exists_henselian_bellaicheChenevier_gma_padic`: concrete non-vacuity
  witness on the non-split congruence GMA `[[ℤ_[2], ℤ_[2]], [2ℤ_[2], ℤ_[2]]]`.
-/

open scoped TensorProduct Matrix Polynomial
open TensorProduct Polynomial

namespace GeneralizedMatrixAlgebra

public noncomputable section

universe u v w

/-! ### 0. Canonical Indexing and Scalar Extension of Matrix Representations -/

section IndexAndExtension

/-- Canonical bijection `(Σ i : Fin r, Fin (d i)) ≃ Fin (∑ i : Fin r, d i)`. -/
def sigmaFinEquiv {r : ℕ} (d : Fin r → ℕ) :
    (Σ i : Fin r, Fin (d i)) ≃ Fin (∑ i : Fin r, d i) :=
  (Fintype.equivFin (Σ i : Fin r, Fin (d i))).trans
    (finCongr (by rw [Fintype.card_sigma]; simp))

/-- Canonical `K`-algebra extension `(K ⊗[A] R) →ₐ[K] Matrix (Fin n) (Fin n) K` of an `A`-algebra
representation `ρ : R →ₐ[A] Matrix (Fin n) (Fin n) K`. -/
def extendMatrixRep {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R]
    {K : Type w} [CommRing K] [Algebra A K] {n : ℕ}
    (ρ : R →ₐ[A] Matrix (Fin n) (Fin n) K) :
    (K ⊗[A] R) →ₐ[K] Matrix (Fin n) (Fin n) K :=
  Algebra.TensorProduct.lift (Algebra.ofId K (Matrix (Fin n) (Fin n) K)) ρ
    (fun c x ↦ Algebra.commutes c (ρ x))

@[simp]
theorem extendMatrixRep_tmul {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R]
    {K : Type w} [CommRing K] [Algebra A K] {n : ℕ}
    (ρ : R →ₐ[A] Matrix (Fin n) (Fin n) K) (c : K) (x : R) :
    extendMatrixRep ρ (c ⊗ₜ[A] x) = c • ρ x := by
  change algebraMap K (Matrix (Fin n) (Fin n) K) c * ρ x = c • ρ x; rw [Algebra.smul_def]

end IndexAndExtension

/-! ### 1. Bellaïche–Chenevier Theorem 1.4.4(i): Henselian GMA Realization -/

section HenselianRealization

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {r : ℕ} {d : Fin r → ℕ}

private lemma includeRight_surjective_of_residue [IsLocalRing A] :
    Function.Surjective
      (Algebra.TensorProduct.includeRight (R := A) (A := IsLocalRing.ResidueField A) (B := R)) := by
  intro z; induction z using TensorProduct.inductionOn with
  | tmul c x =>
    rcases IsLocalRing.residue_surjective c with ⟨a, rfl⟩
    refine ⟨a • x, ?_⟩
    change (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (a • x) = (IsLocalRing.residue A a) ⊗ₜ[A] x
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]; rfl
  | add _ _ h₁ h₂ =>
    rcases h₁ with ⟨x₁, rfl⟩; rcases h₂ with ⟨x₂, rfl⟩; exact ⟨x₁ + x₂, map_add _ _ _⟩

/-- **Bellaïche–Chenevier Theorem 1.4.4(i)**: over a Henselian local ring `A`, every
Cayley–Hamilton `A`-algebra `(R, D)` whose base-changed determinant law over the residue field `k`
is a multiplicity-free product of surjective matrix representations `ρ_i` with pairwise distinct
kernels admits a compatible GMA structure `E` whose trace equals `D.trace`, whose off-diagonal
trace ideals lie in `IsLocalRing.maximalIdeal A`, and whose matrix units lift the standard matrix
units of `∏ i, M_{d_i}(k)`. -/
theorem exists_gmaStructure_of_henselian_multiplicityFree
    [HenselianLocalRing A] (hd : ∀ i : Fin r, 0 < d i)
    (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (hCH : D.IsCayleyHamilton)
    (ρ : ∀ i : Fin r,
      (IsLocalRing.ResidueField A ⊗[A] R) →ₐ[IsLocalRing.ResidueField A]
        Matrix (Fin (d i)) (Fin (d i)) (IsLocalRing.ResidueField A))
    (hsurj : ∀ i : Fin r, Function.Surjective (ρ i))
    (hdist : Pairwise fun i j ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom)
    (hres : D.baseChange (IsLocalRing.ResidueField A) =
      PolynomialLaw.DeterminantLaw.finProd
        (fun i : Fin r ↦ PolynomialLaw.DeterminantLaw.ofMatrixRep (ρ i))) :
    ∃ E : GMAStructure A R d,
      IsCompatibleDetLaw D E ∧
      E.traceLinearMap = D.trace ∧
      (∀ i j : Fin r, i ≠ j → E.traceIdeal hd i j ≤ IsLocalRing.maximalIdeal A) ∧
      (∀ (i : Fin r) (a b : Fin (d i)),
        ρ i ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] E.matrixUnit i a b) = Matrix.single a b 1) ∧
      (∀ (i j : Fin r), j ≠ i → ∀ (a b : Fin (d i)),
        ρ j ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] E.matrixUnit i a b) = 0) := by
  let k := IsLocalRing.ResidueField A
  let B := ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k
  let π : R →ₐ[A] B := ((AlgHom.pi ρ).restrictScalars A).comp
    (Algebra.TensorProduct.includeRight (R := A) (A := k) (B := R))
  have hπ_apply : ∀ (x : R) (i : Fin r), π x i = ρ i ((1 : k) ⊗ₜ[A] x) := fun _ _ ↦ rfl
  have hB : ∀ a ∈ IsLocalRing.maximalIdeal A, algebraMap A B a = 0 := by
    intro a ha; ext i p q
    change algebraMap k (Matrix (Fin (d i)) (Fin (d i)) k) (IsLocalRing.residue A a) p q = 0
    rw [(IsLocalRing.residue_eq_zero_iff a).mpr ha, map_zero]; rfl
  have hπ_surj : Function.Surjective π :=
    (PolynomialLaw.DeterminantLaw.surjective_piAlgHom_matrixRep hd ρ hsurj hdist).comp
      (includeRight_surjective_of_residue (A := A) (R := R))
  have hunit : ∀ x : R, π x = 1 → IsUnit x := fun x hx ↦ by
    refine isUnit_of_isUnit_residue_ground hCH ?_
    have hdet : IsLocalRing.residue A (D.ground x) = ∏ i : Fin r, (π x i).det := by
      have h1 : IsLocalRing.residue A (D.ground x) = D.eval k ((1 : k) ⊗ₜ[A] x) :=
        (D.eval_one_tmul k x).symm
      rw [h1, ← PolynomialLaw.DeterminantLaw.ground_baseChange k D, hres,
        PolynomialLaw.DeterminantLaw.ground_finProd]
      exact Finset.prod_congr rfl fun i _ ↦
        PolynomialLaw.DeterminantLaw.ground_ofMatrixRep (ρ i) ((1 : k) ⊗ₜ[A] x)
    rw [hdet, hx]; change IsUnit (∏ i : Fin r, (1 : Matrix (Fin (d i)) (Fin (d i)) k).det); simp
  let eBar : (Σ i : Fin r, Fin (d i)) → B := fun p ↦ Pi.single p.1 (Matrix.single p.2 p.2 (1 : k))
  have heBar : CompleteOrthogonalIdempotents eBar := by
    refine ⟨⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩, ?_⟩
    · funext i; change eBar p i * eBar p i = eBar p i; by_cases hi : i = p.1
      · subst hi; simp [eBar, Matrix.single_mul_single_same]
      · simp [eBar, Pi.single_eq_of_ne hi]
    · funext i; change eBar p i * eBar q i = 0; by_cases hi : i = p.1
      · subst hi; by_cases hj : p.1 = q.1
        · rcases p with ⟨i, a₁⟩; rcases q with ⟨j, a₂⟩; dsimp only at hj; subst hj
          have ha : a₁ ≠ a₂ := fun h ↦ hpq (by subst h; rfl)
          simp [eBar, Matrix.single_mul_single_of_ne _ _ _ _ ha]
        · simp [eBar, Pi.single_eq_of_ne hj]
      · simp [eBar, Pi.single_eq_of_ne hi]
    · funext i; apply Matrix.ext; intro a b
      rw [Finset.sum_apply, Fintype.sum_sigma,
        Finset.sum_eq_single i (fun j _ hj ↦ Finset.sum_eq_zero fun c _ ↦ by
          simp [eBar, Pi.single_eq_of_ne (Ne.symm hj)])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [eBar, Pi.single_eq_same, Matrix.sum_apply, Matrix.single_apply]
      change _ = (1 : Matrix (Fin (d i)) (Fin (d i)) k) a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab,
          show ∀ c : Fin (d i), ¬ (c = a ∧ c = b) from fun c h ↦ hab (h.1.symm.trans h.2)]
  obtain ⟨f, hf, hπf⟩ := lift_completeOrthogonalIdempotents_fintype hB
    (fun x ↦ hCH.isIntegral x) π hπ_surj hunit eBar heBar
  obtain ⟨u, hu_mul, hu_diag, hu_π⟩ := lift_matrixUnits_block π hπ_surj hunit f hf
    (fun i a ↦ hπf ⟨i, a⟩)
  have hrank : ∀ (i : Fin r) (a : Fin (d i)),
      D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] f ⟨i, a⟩ +
        (1 : Polynomial A) ⊗ₜ[A] (1 - f ⟨i, a⟩)) = Polynomial.X := by
    intro i a
    obtain ⟨m, ⟨_, hm⟩, _⟩ := eval_idem_X_add_one_sub_eq_pow D (hf.idem ⟨i, a⟩)
    let jP : Polynomial A →ₐ[A] Polynomial k := Polynomial.mapAlgHom (Algebra.ofId A k)
    have hmap := congrArg jP hm
    rw [D.eval_isCompat jP, map_pow, show jP Polynomial.X = Polynomial.X from Polynomial.map_X _]
      at hmap
    have hbase : D.eval (Polynomial k) (jP.toLinearMap.rTensor R
          (Polynomial.X ⊗ₜ[A] f ⟨i, a⟩ + (1 : Polynomial A) ⊗ₜ[A] (1 - f ⟨i, a⟩))) =
        (D.baseChange k).eval (Polynomial k) (Polynomial.X ⊗ₜ[k] ((1 : k) ⊗ₜ[A] f ⟨i, a⟩) +
          (1 : Polynomial k) ⊗ₜ[k] ((1 : k) ⊗ₜ[A] (1 - f ⟨i, a⟩))) := by
      rw [PolynomialLaw.DeterminantLaw.eval_baseChange]; congr 1
      simp only [map_add, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul, map_one]
      congr 1; simp [jP]
    rw [hbase, hres, PolynomialLaw.DeterminantLaw.eval_finProd] at hmap
    have hprod : ∏ j : Fin r, (PolynomialLaw.DeterminantLaw.ofMatrixRep (ρ j)).eval (Polynomial k)
        (Polynomial.X ⊗ₜ[k] ((1 : k) ⊗ₜ[A] f ⟨i, a⟩) +
          (1 : Polynomial k) ⊗ₜ[k] ((1 : k) ⊗ₜ[A] (1 - f ⟨i, a⟩))) = Polynomial.X := by
      rw [Finset.prod_eq_single i]
      · rw [PolynomialLaw.DeterminantLaw.eval_ofMatrixRep, map_add, LinearMap.baseChange_tmul,
          LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
          map_add, matrixEquivTensor_apply_symm, matrixEquivTensor_apply_symm, one_smul]
        have h1 : ρ i ((1 : k) ⊗ₜ[A] f ⟨i, a⟩) = Matrix.single a a (1 : k) := by
          rw [← hπ_apply, hπf]; simp [eBar]
        have h2 : ρ i ((1 : k) ⊗ₜ[A] (1 - f ⟨i, a⟩)) = 1 - Matrix.single a a (1 : k) := by
          rw [TensorProduct.tmul_sub, map_sub, h1]; exact congrArg (· - _) (map_one (ρ i))
        rw [h1, h2]
        have hdiag : (Polynomial.X : Polynomial k) •
              (Matrix.single a a (1 : k)).map (algebraMap k (Polynomial k)) +
            (1 - Matrix.single a a (1 : k)).map (algebraMap k (Polynomial k)) =
            Matrix.diagonal (Function.update (1 : Fin (d i) → Polynomial k) a Polynomial.X) := by
          ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
            Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply,
            smul_eq_mul]
          by_cases hpq : p = q
          · subst hpq; by_cases hpa : p = a <;> simp [hpa, Ne.symm]
          · simp [hpq, show ¬ (a = p ∧ a = q) from fun h ↦ hpq (h.1.symm.trans h.2)]
        rw [hdiag, Matrix.det_diagonal, Finset.prod_eq_single a
          (fun b _ hba ↦ by simp [Function.update_of_ne hba])
          (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp
      · intro j _ hji
        rw [PolynomialLaw.DeterminantLaw.eval_ofMatrixRep, map_add, LinearMap.baseChange_tmul,
          LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
          map_add, matrixEquivTensor_apply_symm, matrixEquivTensor_apply_symm, one_smul]
        have h1 : ρ j ((1 : k) ⊗ₜ[A] f ⟨i, a⟩) = 0 := by
          rw [← hπ_apply, hπf]; simp [eBar, Pi.single_eq_of_ne hji]
        have h2 : ρ j ((1 : k) ⊗ₜ[A] (1 - f ⟨i, a⟩)) = 1 := by
          rw [TensorProduct.tmul_sub, map_sub, h1, sub_zero]; exact map_one (ρ j)
        rw [h1, h2, Matrix.map_zero _ (map_zero _), smul_zero, zero_add,
          Matrix.map_one (algebraMap k (Polynomial k)) (map_zero _) (map_one _), Matrix.det_one]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hprod] at hmap
    have hm1 : m = 1 := by simpa [Polynomial.natDegree_X_pow] using
      (congrArg Polynomial.natDegree hmap).symm
    rw [hm1, pow_one] at hm; exact hm
  let e : Fin r → R := fun i ↦ ∑ a : Fin (d i), f ⟨i, a⟩
  have he : CompleteOrthogonalIdempotents e := by
    refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
    · change (∑ a : Fin (d i), f ⟨i, a⟩) * (∑ b : Fin (d i), f ⟨i, b⟩) = ∑ a : Fin (d i), f ⟨i, a⟩
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single a
        (fun b _ hba ↦ hf.ortho (fun h ↦ hba (eq_of_heq (Sigma.mk.inj h).2).symm))
        (fun ha ↦ absurd (Finset.mem_univ a) ha)]; exact (hf.idem ⟨i, a⟩).eq
    · change (∑ a : Fin (d i), f ⟨i, a⟩) * (∑ b : Fin (d j), f ⟨j, b⟩) = 0
      rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun a _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun b _ ↦ hf.ortho (fun h ↦ hij (congrArg Sigma.fst h))
    · change ∑ i : Fin r, ∑ a : Fin (d i), f ⟨i, a⟩ = 1
      rw [← Fintype.sum_sigma]; exact hf.complete
  have he_mul_u : ∀ (i : Fin r) (a b : Fin (d i)), e i * u i a b = u i a b := fun i a b ↦ by
    change (∑ c : Fin (d i), f ⟨i, c⟩) * u i a b = u i a b
    rw [Finset.sum_mul,
      Finset.sum_eq_single a (fun c _ hca ↦ by rw [← hu_diag i c, hu_mul]; simp [hca])
        (fun ha ↦ absurd (Finset.mem_univ a) ha),
      ← hu_diag i a, hu_mul]; simp
  have hu_mul_e : ∀ (i : Fin r) (a b : Fin (d i)), u i a b * e i = u i a b := fun i a b ↦ by
    change u i a b * (∑ c : Fin (d i), f ⟨i, c⟩) = u i a b
    rw [Finset.mul_sum, Finset.sum_eq_single b
      (fun c _ hcb ↦ by rw [← hu_diag i c, hu_mul]; simp [hcb.symm])
      (fun hb ↦ absurd (Finset.mem_univ b) hb), ← hu_diag i b, hu_mul]; simp
  have htr_u : ∀ (i : Fin r) (a b : Fin (d i)), D.trace (u i a b) = if a = b then 1 else 0 := by
    intro i a b; split_ifs with hab
    · subst hab; rw [hu_diag]; exact trace_eq_one_of_eval_idem_eq_X D (hrank i a)
    · have h1 : u i a b = u i a a * u i a b := by rw [hu_mul]; simp
      rw [h1, D.trace_mul_comm, hu_mul]; simp [Ne.symm hab]
  let φ_hom : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) A →ₐ[A] (he.idem i).Corner := fun i ↦
    { toFun := fun M ↦ ⟨∑ a : Fin (d i), ∑ b : Fin (d i), M a b • u i a b,
        (Subsemigroup.mem_corner_iff (he.idem i)).mpr ⟨by
          simp only [Finset.mul_sum, mul_smul_comm, he_mul_u], by
          simp only [Finset.sum_mul, smul_mul_assoc, hu_mul_e]⟩⟩
      map_one' := Subtype.ext <| by
        change (∑ a : Fin (d i), ∑ b : Fin (d i),
          (1 : Matrix (Fin (d i)) (Fin (d i)) A) a b • u i a b) = e i
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [Matrix.one_apply_ne hba.symm])
          (fun h ↦ absurd (Finset.mem_univ a) h), Matrix.one_apply_eq, one_smul, hu_diag]
      map_mul' := fun M N ↦ Subtype.ext <| by
        change (∑ a : Fin (d i), ∑ c : Fin (d i), (M * N) a c • u i a c) =
          (∑ a : Fin (d i), ∑ b : Fin (d i), M a b • u i a b) *
            (∑ b' : Fin (d i), ∑ c : Fin (d i), N b' c • u i b' c)
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_mul]
        have hinner : ∀ b : Fin (d i),
            (M a b • u i a b) * (∑ b' : Fin (d i), ∑ c : Fin (d i), N b' c • u i b' c) =
              ∑ c : Fin (d i), (M a b * N b c) • u i a c := fun b ↦ by
          rw [Finset.mul_sum, Finset.sum_eq_single b
            (fun (b' : Fin (d i)) _ hb' ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_eq_zero fun c _ ↦ by
                rw [smul_mul_smul_comm, hu_mul]; simp [hb'.symm])
            (fun hb ↦ absurd (Finset.mem_univ b) hb), Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ ↦ by rw [smul_mul_smul_comm, hu_mul]; simp
        rw [Finset.sum_congr rfl fun b _ ↦ hinner b, Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ by simp only [Matrix.mul_apply, Finset.sum_smul]
      map_zero' := Subtype.ext <| by simp [IsIdempotentElem.Corner.val_zero]
      map_add' := fun M N ↦ Subtype.ext <| by
        change (∑ a : Fin (d i), ∑ b : Fin (d i), (M a b + N a b) • u i a b) =
          (∑ a : Fin (d i), ∑ b : Fin (d i), M a b • u i a b) +
            (∑ a : Fin (d i), ∑ b : Fin (d i), N a b • u i a b)
        simp only [add_smul, Finset.sum_add_distrib]
      commutes' := fun a ↦ Subtype.ext <| by
        rw [IsIdempotentElem.Corner.val_algebraMap]
        change (∑ p, ∑ q, (algebraMap A (Matrix (Fin (d i)) (Fin (d i)) A) a) p q • u i p q) =
          a • e i
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_eq_single p
          (fun q _ hqp ↦ by simp [Matrix.algebraMap_matrix_apply, hqp.symm])
          (fun h ↦ absurd (Finset.mem_univ p) h)]
        simp [Matrix.algebraMap_matrix_apply, hu_diag] }
  have hφ_bij : ∀ i : Fin r, Function.Bijective (φ_hom i) := fun i ↦ by
    let ψ : (he.idem i).Corner → Matrix (Fin (d i)) (Fin (d i)) A := fun x ↦
      Matrix.of fun a b ↦ D.trace (u i b a * x.1)
    refine ⟨Function.LeftInverse.injective (g := ψ) fun M ↦ ?_, fun x ↦ ⟨ψ x, Subtype.ext ?_⟩⟩
    · ext a b
      change D.trace (u i b a * ∑ p : Fin (d i), ∑ q : Fin (d i), M p q • u i p q) = M a b
      simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single a
        (fun p _ hpa ↦ Finset.sum_eq_zero fun q _ ↦ by rw [hu_mul]; simp [hpa.symm])
        (fun ha ↦ absurd (Finset.mem_univ a) ha),
        Finset.sum_eq_single b (fun q _ hqb ↦ by rw [hu_mul]; simp [htr_u i b q, hqb.symm])
        (fun hb ↦ absurd (Finset.mem_univ b) hb), hu_mul]; simp [htr_u i b b]
    · change (∑ a, ∑ b, D.trace (u i b a * x.1) • u i a b) = x.1
      have hx : x.1 = ∑ a : Fin (d i), ∑ b : Fin (d i), u i a a * x.1 * u i b b := by
        have h1 : e i * x.1 * e i = x.1 := by
          rw [(he.idem i).mul_corner_val x, (he.idem i).corner_val_mul x]
        conv_lhs => rw [← h1]
        simp only [e, Finset.sum_mul, Finset.mul_sum, ← hu_diag]; exact Finset.sum_comm
      conv_rhs => rw [hx]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      let w : R := u i b a * x.1 * u i b b
      have hw1 : f ⟨i, b⟩ * w = w := by simp only [w, ← hu_diag i b, ← mul_assoc, hu_mul]; simp
      have hw2 : w * f ⟨i, b⟩ = w := by simp only [w, ← hu_diag i b, mul_assoc, hu_mul]; simp
      have hwrank := rankOne_corner_eq_smul hCH (hf.idem ⟨i, b⟩) (hrank i b) hw1 hw2
      have htrw : D.trace w = D.trace (u i b a * x.1) := by
        dsimp only [w]; rw [D.trace_mul_comm, ← mul_assoc, hu_mul]; simp
      have hmul := congrArg (u i a b * ·) hwrank
      rw [htrw, mul_smul_comm, ← hu_diag i b] at hmul
      have hlhs : u i a b * w = u i a a * x.1 * u i b b := by
        simp only [w, ← mul_assoc, hu_mul]; simp
      have hrhs : u i a b * u i b b = u i a b := by rw [hu_mul]; simp
      rw [hlhs, hrhs] at hmul; exact hmul.symm
  let blockEquivInv : ∀ i : Fin r,
      Matrix (Fin (d i)) (Fin (d i)) A ≃ₐ[A] (he.idem i).Corner :=
    fun i ↦ AlgEquiv.ofBijective (φ_hom i) (hφ_bij i)
  have htr_block : ∀ (x : R),
      (∑ i : Fin r, ((blockEquivInv i).symm ((he.idem i).compress x)).trace) = D.trace x := by
    intro x
    have hdiag_entry : ∀ (i : Fin r) (a : Fin (d i)),
        ((blockEquivInv i).symm ((he.idem i).compress x)) a a = D.trace (u i a a * x) := by
      intro i a
      let M := (blockEquivInv i).symm ((he.idem i).compress x)
      have hval : (∑ p : Fin (d i), ∑ q : Fin (d i), M p q • u i p q) = e i * x * e i :=
        (congrArg Subtype.val ((blockEquivInv i).apply_symm_apply _)).trans
          (IsIdempotentElem.val_compress (he.idem i) x)
      have hmul := congrArg (fun y ↦ D.trace (u i a a * y)) hval
      simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul] at hmul
      rw [Finset.sum_eq_single a
        (fun p _ hpa ↦ Finset.sum_eq_zero fun q _ ↦ by rw [hu_mul]; simp [hpa.symm])
        (fun ha ↦ absurd (Finset.mem_univ a) ha),
        Finset.sum_eq_single a (fun q _ hqa ↦ by rw [hu_mul]; simp [htr_u i a q, hqa.symm])
        (fun ha ↦ absurd (Finset.mem_univ a) ha), hu_mul] at hmul
      simp only [↓reduceDIte, ↓reduceIte, htr_u i a a, mul_one] at hmul
      change M a a = _
      rw [hmul, ← mul_assoc, ← mul_assoc, hu_mul_e i a a, D.trace_mul_comm, ← mul_assoc,
        he_mul_u i a a]
    have hsum : (∑ i : Fin r, ((blockEquivInv i).symm ((he.idem i).compress x)).trace) =
        ∑ i : Fin r, ∑ a : Fin (d i), D.trace (u i a a * x) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ hdiag_entry i a
    rw [hsum]
    simp_rw [← map_sum, ← Finset.sum_mul, hu_diag, ← Fintype.sum_sigma, hf.complete, one_mul]
  let E : GMAStructure A R d :=
    { idem := e, completeOrthogonal := he, blockEquiv := fun i ↦ (blockEquivInv i).symm
      trace_mul_comm := fun x y ↦ by rw [htr_block (x * y), htr_block (y * x), D.trace_mul_comm] }
  have hE_unit : ∀ (i : Fin r) (a b : Fin (d i)), E.matrixUnit i a b = u i a b := fun i a b ↦ by
    rw [E.matrixUnit_def]
    change (∑ p : Fin (d i), ∑ q : Fin (d i), (Matrix.single a b (1 : A)) p q • u i p q) = u i a b
    rw [Finset.sum_eq_single a (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hp.symm])
      (fun h ↦ absurd (Finset.mem_univ a) h),
      Finset.sum_eq_single b (fun q _ hq ↦ by simp [hq.symm])
      (fun h ↦ absurd (Finset.mem_univ b) h), Matrix.single_apply_same, one_smul]
  have hcompat : IsCompatibleDetLaw D E :=
    isCompatibleDetLaw_of_rankOne_idems E D fun i a ↦ by rw [hE_unit, hu_diag]; exact hrank i a
  have htr : E.traceLinearMap = D.trace := LinearMap.ext fun x ↦ by
    rw [E.traceLinearMap_apply]; exact htr_block x
  have hideal : ∀ i j : Fin r, i ≠ j → E.traceIdeal hd i j ≤ IsLocalRing.maximalIdeal A := by
    intro i j hij; rw [E.traceIdeal_eq_span hd i j, Ideal.span_le]
    rintro a ⟨x, y, rfl⟩
    let val : A := E.diagBlockEquiv hd i (E.structMap hd i j i (x ⊗ₜ[A] y))
    change val ∈ IsLocalRing.maximalIdeal A
    rw [← IsLocalRing.residue_eq_zero_iff]
    have hxy : val • E.rankOneIdem hd i = x.1 * y.1 := by
      rw [← E.val_diagBlockEquiv_symm hd i val, ← E.val_structMap_tmul hd i j i x y]
      exact congrArg Subtype.val
        ((E.diagBlockEquiv hd i).symm_apply_apply (E.structMap hd i j i (x ⊗ₜ[A] y)))
    have hπx : π x.1 i = 0 := by
      have hxmem := (E.mem_blockModule_iff hd i j x.1).mp x.2
      have hπj : π (E.rankOneIdem hd j) i = 0 := by
        rw [E.rankOneIdem_def, hE_unit, hu_π, Pi.single_eq_of_ne hij]
      have h := congrFun (congrArg π hxmem) i; rw [map_mul, map_mul] at h
      change π (E.rankOneIdem hd i) i * π x.1 i * π (E.rankOneIdem hd j) i = π x.1 i at h
      rw [hπj, mul_zero] at h; exact h.symm
    have hπxy := congrFun (congrArg π hxy) i; rw [map_smul, map_mul] at hπxy
    change algebraMap A k val • π (E.rankOneIdem hd i) i = π x.1 i * π y.1 i at hπxy
    rw [hπx, zero_mul, E.rankOneIdem_def, hE_unit, hu_π, Pi.single_eq_same] at hπxy
    have hentry := congrFun (congrFun hπxy ⟨0, hd i⟩) ⟨0, hd i⟩
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply_same, mul_one, Matrix.zero_apply]
      at hentry
    exact hentry
  refine ⟨E, hcompat, htr, hideal, fun i a b ↦ ?_, fun i j hji a b ↦ ?_⟩
  · rw [← hπ_apply, hE_unit, hu_π, Pi.single_eq_same]
  · rw [← hπ_apply, hE_unit, hu_π, Pi.single_eq_of_ne hji]

private lemma compAlgHom_ofMatrixRep {K : Type u} [CommRing K]
    {Q₁ : Type*} [Ring Q₁] [Algebra K Q₁] {Q₂ : Type*} [Ring Q₂] [Algebra K Q₂] {n : ℕ}
    (f : Q₂ →ₐ[K] Matrix (Fin n) (Fin n) K) (g : Q₁ →ₐ[K] Q₂) :
    (PolynomialLaw.DeterminantLaw.ofMatrixRep f).compAlgHom g =
      PolynomialLaw.DeterminantLaw.ofMatrixRep (f.comp g) :=
  PolynomialLaw.DeterminantLaw.ext_eval fun S _ _ x ↦ by
    rw [PolynomialLaw.DeterminantLaw.eval_compAlgHom,
      PolynomialLaw.DeterminantLaw.eval_ofMatrixRep,
      PolynomialLaw.DeterminantLaw.eval_ofMatrixRep]; congr 2
    induction x using TensorProduct.inductionOn with
    | tmul s y => simp
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma baseChange_surjective_of_surjective {K : Type u} [CommRing K]
    {Q₁ : Type*} [Ring Q₁] [Algebra K Q₁] {Q₂ : Type*} [Ring Q₂] [Algebra K Q₂]
    (S : Type*) [CommRing S] [Algebra K S] {f : Q₁ →ₐ[K] Q₂} (hf : Function.Surjective f) :
    Function.Surjective (f.toLinearMap.baseChange S) := fun y ↦ by
  induction y using TensorProduct.inductionOn with
  | tmul s q => rcases hf q with ⟨x, rfl⟩; exact ⟨s ⊗ₜ[K] x, by simp⟩
  | add _ _ h₁ h₂ =>
    rcases h₁ with ⟨x₁, rfl⟩; rcases h₂ with ⟨x₂, rfl⟩; exact ⟨x₁ + x₂, map_add _ _ _⟩

/-- **Universal Cayley–Hamilton Quotient Corollary**: over a Henselian local ring `A`, for ANY
`A`-algebra `R` and determinant law `D` whose base change over the residue field is a
multiplicity-free product of surjective matrix representations with pairwise distinct kernels, the
universal Cayley–Hamilton quotient `(R ⧸ D.chIdeal, D.chQuotientDetLaw)` carries a compatible GMA
structure with matching trace and off-diagonal trace ideals inside `IsLocalRing.maximalIdeal A`. -/
theorem exists_gmaStructure_chQuotient_of_henselian_multiplicityFree
    [HenselianLocalRing A] (hd : ∀ i : Fin r, 0 < d i)
    (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (ρ : ∀ i : Fin r,
      (IsLocalRing.ResidueField A ⊗[A] R) →ₐ[IsLocalRing.ResidueField A]
        Matrix (Fin (d i)) (Fin (d i)) (IsLocalRing.ResidueField A))
    (hsurj : ∀ i : Fin r, Function.Surjective (ρ i))
    (hdist : Pairwise fun i j ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom)
    (hres : D.baseChange (IsLocalRing.ResidueField A) =
      PolynomialLaw.DeterminantLaw.finProd
        (fun i : Fin r ↦ PolynomialLaw.DeterminantLaw.ofMatrixRep (ρ i))) :
    ∃ E : GMAStructure A (R ⧸ D.chIdeal) d,
      IsCompatibleDetLaw D.chQuotientDetLaw E ∧
      E.traceLinearMap = D.chQuotientDetLaw.trace ∧
      (∀ i j : Fin r, i ≠ j → E.traceIdeal hd i j ≤ IsLocalRing.maximalIdeal A) := by
  let k := IsLocalRing.ResidueField A
  have hvanish : ∀ (i : Fin r) (z : k ⊗[A] R), z ∈ (D.baseChange k).chIdeal → ρ i z = 0 := by
    intro i z hz
    have hker : z ∈ (D.baseChange k).kerIdeal := (D.baseChange k).chIdeal_le_kerIdeal hz
    rw [hres, PolynomialLaw.DeterminantLaw.kerIdeal_finProd_ofMatrixRep hd ρ hsurj hdist,
      TwoSidedIdeal.mem_iInf] at hker
    exact (TwoSidedIdeal.mem_ker (f := (ρ i).toRingHom)).mp (hker i)
  let ρq : ∀ i : Fin r,
      ((k ⊗[A] R) ⧸ (D.baseChange k).chIdeal) →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k :=
    fun i ↦ PolynomialLaw.DeterminantLaw.quotientLiftₐ (D.baseChange k).chIdeal (ρ i) (hvanish i)
  let ρbar : ∀ i : Fin r,
      (k ⊗[A] (R ⧸ D.chIdeal)) →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k :=
    fun i ↦ (ρq i).comp (D.chQuotientBaseChangeEquiv k).toAlgHom
  let p : (k ⊗[A] R) →ₐ[k] (k ⊗[A] (R ⧸ D.chIdeal)) :=
    Algebra.TensorProduct.map (AlgHom.id k k) (PolynomialLaw.DeterminantLaw.quotientMkₐ A D.chIdeal)
  have hρbar_p : ∀ (i : Fin r) (z : k ⊗[A] R), ρbar i (p z) = ρ i z := fun i z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul c x =>
      change ρq i ((D.chQuotientBaseChangeEquiv k)
        (c ⊗ₜ[A] PolynomialLaw.DeterminantLaw.quotientMkₐ A D.chIdeal x)) = ρ i (c ⊗ₜ[A] x)
      rw [PolynomialLaw.DeterminantLaw.chQuotientBaseChangeEquiv_tmul,
        PolynomialLaw.DeterminantLaw.quotientLiftₐ_mk]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  have hsurj' : ∀ i : Fin r, Function.Surjective (ρbar i) := fun i M ↦ by
    obtain ⟨z, hz⟩ := hsurj i M; exact ⟨p z, by rw [hρbar_p, hz]⟩
  have hdist' : Pairwise fun i j ↦
      TwoSidedIdeal.ker (ρbar i).toRingHom ≠ TwoSidedIdeal.ker (ρbar j).toRingHom := by
    intro i j hij heq; apply hdist hij; ext z
    have hz := SetLike.ext_iff.mp heq (p z); simpa [TwoSidedIdeal.mem_ker, hρbar_p] using hz
  have hdesc : (D.baseChange k).chQuotientDetLaw =
      PolynomialLaw.DeterminantLaw.finProd
        (fun i : Fin r ↦ PolynomialLaw.DeterminantLaw.ofMatrixRep (ρq i)) := by
    apply PolynomialLaw.DeterminantLaw.ext_eval; intro S _ _ y
    have hsurj_q : Function.Surjective
        (PolynomialLaw.DeterminantLaw.quotientMkₐ k (D.baseChange k).chIdeal) :=
      PolynomialLaw.DeterminantLaw.quotientMkₐ_surjective (A := k) (D.baseChange k).chIdeal
    rcases baseChange_surjective_of_surjective S hsurj_q y with ⟨x, rfl⟩
    have h1 := congrArg (fun E ↦ E.eval S x) (D.baseChange k).compAlgHom_chQuotientDetLaw
    rw [PolynomialLaw.DeterminantLaw.eval_compAlgHom] at h1
    rw [h1]; conv_lhs => rw [hres]
    rw [PolynomialLaw.DeterminantLaw.eval_finProd, PolynomialLaw.DeterminantLaw.eval_finProd]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← PolynomialLaw.DeterminantLaw.eval_compAlgHom, compAlgHom_ofMatrixRep]
    have hcomp : (ρq i).comp (PolynomialLaw.DeterminantLaw.quotientMkₐ k (D.baseChange k).chIdeal) =
        ρ i := AlgHom.ext fun z ↦ PolynomialLaw.DeterminantLaw.quotientLiftₐ_mk _ _ _ z
    rw [hcomp]
  have hres' : D.chQuotientDetLaw.baseChange k =
      PolynomialLaw.DeterminantLaw.finProd
        (fun i : Fin r ↦ PolynomialLaw.DeterminantLaw.ofMatrixRep (ρbar i)) := by
    rw [← D.compAlgHom_chQuotientBaseChangeEquiv k, hdesc,
      PolynomialLaw.DeterminantLaw.compAlgHom_finProd]
    congr 1; funext i; exact compAlgHom_ofMatrixRep (ρq i) (D.chQuotientBaseChangeEquiv k).toAlgHom
  obtain ⟨E, hcompat, htr, hideal, _, _⟩ := exists_gmaStructure_of_henselian_multiplicityFree
    hd D.chQuotientDetLaw D.isCayleyHamilton_chQuotientDetLaw ρbar hsurj' hdist' hres'
  exact ⟨E, hcompat, htr, hideal⟩

end HenselianRealization

/-! ### 3. Bellaïche–Chenevier Theorem 1.4.4(ii): Faithful Adaptation into `M_d(K)` -/

section FaithfulAdaptation

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {r : ℕ} {d : Fin r → ℕ}

private lemma exists_adapted_matrix_rep_of_field
    (E : GMAStructure A R d) (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (hD : IsCompatibleDetLaw D E)
    (K : Type w) [Field K] [Algebra A K]
    (ρ : R →ₐ[A] Matrix (Fin (∑ i : Fin r, d i)) (Fin (∑ i : Fin r, d i)) K)
    (hdet : PolynomialLaw.DeterminantLaw.ofMatrixRep (extendMatrixRep ρ) = D.baseChange K) :
    ∃ P : (Matrix (Fin (∑ i : Fin r, d i)) (Fin (∑ i : Fin r, d i)) K)ˣ,
      ∀ (i : Fin r) (a b : Fin (d i)),
        P.inv * ρ (E.matrixUnit i a b) * P.val =
          Matrix.single (sigmaFinEquiv d ⟨i, a⟩) (sigmaFinEquiv d ⟨i, b⟩) 1 := by
  let N := ∑ i : Fin r, d i
  let M : ∀ i : Fin r, Fin (d i) → Fin (d i) → Matrix (Fin N) (Fin N) K :=
    fun i a b ↦ ρ (E.matrixUnit i a b)
  have hM_mul : ∀ (i j : Fin r) (a b : Fin (d i)) (c g : Fin (d j)),
      M i a b * M j c g =
        if h : i = j then if b = h ▸ c then M i a (h ▸ g) else 0 else 0 := by
    intro i j a b c g; rw [← map_mul, E.matrixUnit_mul_matrixUnit]; split_ifs <;> simp [M]
  have hM_ne_zero : ∀ (i : Fin r) (a : Fin (d i)), M i a a ≠ 0 := by
    intro i a hzero
    have hpoly : ((Polynomial.X : Polynomial K) • (M i a a).map Polynomial.C +
        ((1 : Matrix (Fin N) (Fin N) K) - M i a a).map Polynomial.C).det = Polynomial.X := by
      have h1 : (D.baseChange K).eval (Polynomial K)
          (Polynomial.X ⊗ₜ[K] ((1 : K) ⊗ₜ[A] E.matrixUnit i a a) +
            (1 : Polynomial K) ⊗ₜ[K] ((1 : K) ⊗ₜ[A] (1 - E.matrixUnit i a a))) =
          ((Polynomial.X : Polynomial K) • (M i a a).map Polynomial.C +
            ((1 : Matrix (Fin N) (Fin N) K) - M i a a).map Polynomial.C).det := by
        rw [← hdet, PolynomialLaw.DeterminantLaw.eval_ofMatrixRep, map_add,
          LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply,
          AlgHom.toLinearMap_apply, map_add, matrixEquivTensor_apply_symm,
          matrixEquivTensor_apply_symm, one_smul, extendMatrixRep_tmul, extendMatrixRep_tmul,
          one_smul, one_smul, map_sub, map_one]; rfl
      rw [← h1, PolynomialLaw.DeterminantLaw.eval_baseChange]
      let eA : ∀ j : Fin r, Matrix (Fin (d j)) (Fin (d j)) A :=
        Pi.single i (Matrix.single a a (1 : A))
      have harg : TensorProduct.AlgebraTensorModule.cancelBaseChange A K (Polynomial K)
          (Polynomial K) R (Polynomial.X ⊗ₜ[K] ((1 : K) ⊗ₜ[A] E.matrixUnit i a a) +
            (1 : Polynomial K) ⊗ₜ[K] ((1 : K) ⊗ₜ[A] (1 - E.matrixUnit i a a))) =
          E.diagEmbedding.toLinearMap.baseChange (Polynomial K)
            (Polynomial.X ⊗ₜ[A] eA + (1 : Polynomial K) ⊗ₜ[A] (1 - eA)) := by
        simp only [map_add, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
          LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, map_sub, map_one, eA,
          E.diagEmbedding_single_matrixSingle]
      rw [harg, ← PolynomialLaw.DeterminantLaw.eval_compAlgHom,
        (isCompatibleDetLaw_iff D E).mp hD, eval_diagDetLaw_eq_det_sigma]
      let B : ∀ j : Fin r, Matrix (Fin (d j)) (Fin (d j)) (Polynomial K) := fun j ↦
        if h : j = i then Matrix.diagonal
          (Function.update (1 : Fin (d j) → Polynomial K) (h ▸ a) Polynomial.X) else 1
      have hblk : Matrix.of (fun (p q : Σ j : Fin r, Fin (d j)) ↦
          if h : p.1 = q.1 then
            ((matrixEquivTensor (Fin (d p.1)) A (Polynomial K)).symm
              ((Pi.evalAlgHom A
                (fun j ↦ Matrix (Fin (d j)) (Fin (d j)) A) p.1).toLinearMap.baseChange
                (Polynomial K)
                (Polynomial.X ⊗ₜ[A] eA + (1 : Polynomial K) ⊗ₜ[A] (1 - eA)))) p.2 (h ▸ q.2)
          else 0) = Matrix.blockDiagonal' B := by
        apply Matrix.ext; rintro ⟨j, p⟩ ⟨l, q⟩
        simp only [Matrix.of_apply, Matrix.blockDiagonal'_apply]
        split_ifs with hjl
        · subst hjl
          simp only [map_add, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply,
            Pi.evalAlgHom_apply, map_sub, Pi.one_apply, matrixEquivTensor_apply_symm, one_smul, B]
          by_cases hji : j = i
          · subst hji
            simp only [eA, Pi.single_eq_same, ↓reduceDIte, Matrix.add_apply, Matrix.smul_apply,
              Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply,
              Matrix.diagonal_apply, smul_eq_mul]
            by_cases hpq : p = q
            · subst hpq; by_cases hpa : p = a <;> simp [hpa, Ne.symm]
            · simp [hpq, show ¬ (a = p ∧ a = q) from fun h ↦ hpq (h.1.symm.trans h.2)]
          · simp only [eA, Pi.single_eq_of_ne hji, hji, ↓reduceDIte, sub_zero,
              Matrix.map_zero _ (map_zero _), smul_zero, zero_add,
              Matrix.map_one (algebraMap A (Polynomial K)) (map_zero _) (map_one _)]
            rfl
        · rfl
      rw [hblk, Matrix.det_blockDiagonal', Finset.prod_eq_single i
        (fun j _ hji ↦ by simp [B, hji]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp only [B, ↓reduceDIte, Matrix.det_diagonal]
      rw [Finset.prod_eq_single a (fun b _ hba ↦ by simp [Function.update_of_ne hba])
        (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp
    rw [hzero, Matrix.map_zero _ (map_zero _), smul_zero, zero_add, sub_zero,
      Matrix.map_one Polynomial.C (map_zero _) (map_one _), Matrix.det_one] at hpoly
    simpa using congrArg (Polynomial.eval (0 : K)) hpoly
  have hex_vec : ∀ (i : Fin r) (hi : 0 < d i),
      ∃ v₀ : Fin N → K, v₀ ≠ 0 ∧ M i ⟨0, hi⟩ ⟨0, hi⟩ *ᵥ v₀ = v₀ := by
    intro i hi
    have hex : ∃ w : Fin N → K, M i ⟨0, hi⟩ ⟨0, hi⟩ *ᵥ w ≠ 0 := by
      by_contra hall; push Not at hall
      apply hM_ne_zero i ⟨0, hi⟩; ext p q
      simpa [Matrix.mulVec_single] using congrFun (hall (Pi.single q 1)) p
    rcases hex with ⟨w, hw⟩
    exact ⟨M i ⟨0, hi⟩ ⟨0, hi⟩ *ᵥ w, hw, by rw [Matrix.mulVec_mulVec, hM_mul]; simp⟩
  choose v₀ hv₀_ne hv₀_fix using hex_vec
  let v : (Σ i : Fin r, Fin (d i)) → (Fin N → K) := fun p ↦
    M p.1 p.2 ⟨0, Nat.zero_lt_of_lt p.2.isLt⟩ *ᵥ v₀ p.1 (Nat.zero_lt_of_lt p.2.isLt)
  have hMv : ∀ (i : Fin r) (a b : Fin (d i)) (q : Σ j : Fin r, Fin (d j)),
      M i a b *ᵥ v q = if q = ⟨i, b⟩ then v ⟨i, a⟩ else 0 := by
    intro i a b ⟨j, c⟩; dsimp only [v]; rw [Matrix.mulVec_mulVec, hM_mul]
    by_cases hij : i = j
    · subst hij; by_cases hbc : b = c
      · subst hbc; simp
      · simp [hbc, Ne.symm hbc]
    · simp [hij, Ne.symm hij]
  have hv_ne : ∀ p : Σ i : Fin r, Fin (d i), v p ≠ 0 := by
    rintro ⟨i, a⟩ h0
    let a₀ : Fin (d i) := ⟨0, Nat.zero_lt_of_lt a.isLt⟩
    have h := congrArg (M i a₀ a *ᵥ ·) h0
    rw [Matrix.mulVec_zero, hMv i a₀ a ⟨i, a⟩] at h
    simp only [↓reduceIte, v, a₀, hv₀_fix i (Nat.zero_lt_of_lt a.isLt)] at h
    exact hv₀_ne i (Nat.zero_lt_of_lt a.isLt) h
  let e := sigmaFinEquiv d
  let Q : Matrix (Fin N) (Fin N) K := Matrix.of fun p k ↦ v (e.symm k) p
  have hQ_col : ∀ k : Fin N, Q.col k = v (e.symm k) := fun k ↦ by ext p; rfl
  have hli : LinearIndependent K Q.col := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    let p := e.symm k
    have hmul := congrArg (M p.1 p.2 p.2 *ᵥ ·) hc
    rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at hmul
    have hterm : ∀ l : Fin N,
        M p.1 p.2 p.2 *ᵥ (c l • Q.col l) = if l = k then c k • v p else 0 := fun l ↦ by
      rw [Matrix.mulVec_smul, hQ_col, hMv p.1 p.2 p.2 (e.symm l)]
      by_cases hlk : l = k
      · subst hlk; simp [p]
      · simp [hlk, show e.symm l ≠ p from fun h ↦ hlk (e.symm.injective h)]
    simp_rw [hterm] at hmul; rw [Finset.sum_ite_eq' Finset.univ k] at hmul
    simp only [Finset.mem_univ, ↓reduceIte] at hmul
    exact (smul_eq_zero.mp hmul).resolve_right (hv_ne p)
  have hQ_inj : Function.Injective (Matrix.toLin' Q) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx
    have hsum : ∑ k : Fin N, x k • Q.col k = 0 := by
      ext p; simpa [Matrix.mulVec, dotProduct, mul_comm, Q] using congrFun hx p
    ext k; exact Fintype.linearIndependent_iff.mp hli x hsum k
  let fQ : (Fin N → K) ≃ₗ[K] (Fin N → K) :=
    LinearEquiv.ofBijective (Matrix.toLin' Q) ⟨hQ_inj, LinearMap.injective_iff_surjective.mp hQ_inj⟩
  let Qinv : Matrix (Fin N) (Fin N) K := Matrix.toLin'.symm fQ.symm.toLinearMap
  let P : (Matrix (Fin N) (Fin N) K)ˣ :=
    { val := Q, inv := Qinv
      val_inv := Matrix.toLin'.injective <| by
        rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearEquiv.apply_symm_apply]
        apply LinearMap.ext; intro x; exact fQ.apply_symm_apply x
      inv_val := Matrix.toLin'.injective <| by
        rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearEquiv.apply_symm_apply]
        apply LinearMap.ext; intro x; exact fQ.symm_apply_apply x }
  refine ⟨P, fun i a b ↦ ?_⟩
  have hMQ : M i a b * Q = Q * Matrix.single (e ⟨i, a⟩) (e ⟨i, b⟩) (1 : K) := by
    ext p k
    have hlhs : (M i a b * Q) p k = (M i a b *ᵥ v (e.symm k)) p := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
    rw [hlhs, hMv i a b (e.symm k), Matrix.mul_apply, Finset.sum_eq_single (e ⟨i, a⟩)
      (fun l _ hl ↦ by simp [hl.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hk : e.symm k = ⟨i, b⟩
    · have hke : k = e ⟨i, b⟩ := by rw [← hk, Equiv.apply_symm_apply]
      subst hke; simp [Q]
    · have hke : k ≠ e ⟨i, b⟩ := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
      simp [hk, Ne.symm hke]
  calc P.inv * M i a b * P.val = P.inv * (M i a b * Q) := by rw [mul_assoc]
    _ = P.inv * (Q * Matrix.single (e ⟨i, a⟩) (e ⟨i, b⟩) 1) := by rw [hMQ]
    _ = (P.inv * P.val) * Matrix.single (e ⟨i, a⟩) (e ⟨i, b⟩) 1 := by rw [← mul_assoc]
    _ = Matrix.single (e ⟨i, a⟩) (e ⟨i, b⟩) 1 := by rw [P.inv_val, one_mul]

/-- **Bellaïche–Chenevier Theorem 1.4.4(ii) (Adaptation into a Product of Fields)**: given a GMA
structure `E` compatible with `D` and an `A`-algebra representation `ρ` into `M_d(∏ F_s)` whose
factor representations over each field `F s` have determinant law `D.baseChange (F s)`, there
exists an invertible matrix `P` over `∏ F_s` conjugating `ρ (E.matrixUnit i a b)` to the standard
matrix units. -/
theorem exists_adapted_matrix_rep_of_product_of_fields
    (E : GMAStructure A R d) (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (hD : IsCompatibleDetLaw D E)
    {ι : Type*} (F : ι → Type w) [∀ s, Field (F s)] [∀ s, Algebra A (F s)]
    (ρ : R →ₐ[A] Matrix (Fin (∑ i : Fin r, d i)) (Fin (∑ i : Fin r, d i)) (∀ s : ι, F s))
    (hdet : ∀ s : ι,
      PolynomialLaw.DeterminantLaw.ofMatrixRep
        (extendMatrixRep (((Pi.evalAlgHom A F s).mapMatrix).comp ρ)) = D.baseChange (F s)) :
    ∃ P : (Matrix (Fin (∑ i : Fin r, d i)) (Fin (∑ i : Fin r, d i)) (∀ s : ι, F s))ˣ,
      ∀ (i : Fin r) (a b : Fin (d i)),
        P.inv * ρ (E.matrixUnit i a b) * P.val =
          Matrix.single (sigmaFinEquiv d ⟨i, a⟩) (sigmaFinEquiv d ⟨i, b⟩) 1 := by
  choose Ps hPs using fun s : ι ↦ exists_adapted_matrix_rep_of_field E D hD (F s)
    (((Pi.evalAlgHom A F s).mapMatrix).comp ρ) (hdet s)
  let P : (Matrix (Fin (∑ i : Fin r, d i)) (Fin (∑ i : Fin r, d i)) (∀ s : ι, F s))ˣ :=
    { val := Matrix.of fun p q s ↦ (Ps s).val p q
      inv := Matrix.of fun p q s ↦ (Ps s).inv p q
      val_inv := by
        ext p q s; have h := congrFun (congrFun (Ps s).val_inv p) q
        simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Finset.sum_apply,
          Pi.mul_apply] at h ⊢
        split_ifs at h ⊢ <;> simpa using h
      inv_val := by
        ext p q s; have h := congrFun (congrFun (Ps s).inv_val p) q
        simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Finset.sum_apply,
          Pi.mul_apply] at h ⊢
        split_ifs at h ⊢ <;> simpa using h }
  refine ⟨P, fun i a b ↦ ?_⟩; ext p q s
  have h := congrFun (congrFun (hPs s i a b) p) q
  simp only [P, Matrix.mul_apply, Matrix.single_apply, Matrix.of_apply, Finset.sum_apply,
    Pi.mul_apply] at h ⊢
  split_ifs at h ⊢ <;> simpa using h

/-- **Faithful Realization as a `SubmoduleGMA`**: given a GMA structure `E` (`hd : ∀ i, 0 < d i`),
a commutative `A`-algebra `K` with injective `algebraMap A K`, and an injective `A`-algebra
representation `ρ : R →ₐ[A] M_d(K)` adapted to `E`, there exist a `SubmoduleGMA A K d` `S` and an
explicit `A`-algebra isomorphism `Φ : R ≃ₐ[A] S.toStandardGMA.BlockMatrix` realizing `ρ` with the
exact same trace ideals `S.toStandardGMA.traceIdeal i j = E.traceIdeal hd i j`. -/
theorem exists_faithful_submoduleGMA_of_gma
    (E : GMAStructure A R d) (hd : ∀ i : Fin r, 0 < d i)
    {K : Type w} [CommRing K] [Algebra A K]
    (hAK : Function.Injective (algebraMap A K))
    (ρ : R →ₐ[A] Matrix (Fin (∑ i : Fin r, d i)) (Fin (∑ i : Fin r, d i)) K)
    (hρ_inj : Function.Injective ρ)
    (hadapt : ∀ (i : Fin r) (a b : Fin (d i)),
      ρ (E.matrixUnit i a b) =
        Matrix.single (sigmaFinEquiv d ⟨i, a⟩) (sigmaFinEquiv d ⟨i, b⟩) 1) :
    ∃ (S : SubmoduleGMA A K d) (Φ : R ≃ₐ[A] S.toStandardGMA.BlockMatrix),
      ((Matrix.reindexAlgEquiv A K (sigmaFinEquiv d)).toAlgHom.comp S.toMatrixAlgHom).comp
          Φ.toAlgHom = ρ ∧
      ∀ i j : Fin r, S.toStandardGMA.traceIdeal i j = E.traceIdeal hd i j := by
  let e := sigmaFinEquiv d; let i₀ : ∀ i : Fin r, Fin (d i) := fun i ↦ ⟨0, hd i⟩
  have hsingle_sandwich : ∀ {p q t s : Fin (∑ i : Fin r, d i)}
      (M : Matrix (Fin (∑ i : Fin r, d i)) (Fin (∑ i : Fin r, d i)) K),
      Matrix.single p q (1 : K) * M * Matrix.single t s (1 : K) = Matrix.single p s (M q t) := by
    intro p q t s M; ext u v; simp only [Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single t (fun w _ hwt ↦ by simp [Ne.symm hwt])
      (fun h ↦ absurd (Finset.mem_univ t) h),
      Finset.sum_eq_single q (fun w _ hwq ↦ by simp [Ne.symm hwq])
      (fun h ↦ absurd (Finset.mem_univ q) h)]
    by_cases hup : u = p
    · subst hup; by_cases hvs : v = s <;> simp [hvs, Ne.symm]
    · simp [Ne.symm hup]
  let ψ : ∀ i j : Fin r, E.blockModule hd i j →ₗ[A] K := fun i j ↦
    { toFun := fun x ↦ (ρ x.1) (e ⟨i, i₀ i⟩) (e ⟨j, i₀ j⟩)
      map_add' := fun x y ↦ by simp
      map_smul' := fun a x ↦ by
        simp only [SetLike.val_smul, map_smul, Matrix.smul_apply, RingHom.id_apply] }
  have hρ_block : ∀ (i j : Fin r) (x : E.blockModule hd i j),
      ρ x.1 = Matrix.single (e ⟨i, i₀ i⟩) (e ⟨j, i₀ j⟩) (ψ i j x) := fun i j x ↦ by
    have hx := (E.mem_blockModule_iff hd i j x.1).mp x.2; conv_lhs => rw [← hx]
    rw [map_mul, map_mul, E.rankOneIdem_def, E.rankOneIdem_def, hadapt, hadapt, hsingle_sandwich]
    rfl
  have hψ_inj : ∀ i j : Fin r, Function.Injective (ψ i j) := fun i j x y hxy ↦
    Subtype.ext (hρ_inj (by rw [hρ_block i j x, hρ_block i j y, hxy]))
  have hψ_diag : ∀ (i : Fin r) (x : E.blockModule hd i i),
      ψ i i x = algebraMap A K (E.diagBlockEquiv hd i x) := fun i x ↦ by
    have hx := congrArg Subtype.val ((E.diagBlockEquiv hd i).symm_apply_apply x)
    rw [E.val_diagBlockEquiv_symm] at hx
    have hρx := congrArg ρ hx; rw [map_smul, E.rankOneIdem_def, hadapt] at hρx
    have h := congrFun (congrFun hρx (e ⟨i, i₀ i⟩)) (e ⟨i, i₀ i⟩)
    rw [Matrix.smul_apply, Algebra.smul_def, Matrix.single_apply_same, mul_one] at h
    exact h.symm
  have hψ_mul : ∀ (i j k : Fin r) (x : E.blockModule hd i j) (y : E.blockModule hd j k),
      ψ i k ⟨x.1 * y.1, E.mul_mem_blockModule hd x.2 y.2⟩ = ψ i j x * ψ j k y := fun i j k x y ↦ by
    have h : ρ (x.1 * y.1) = Matrix.single (e ⟨i, i₀ i⟩) (e ⟨k, i₀ k⟩) (ψ i j x * ψ j k y) := by
      rw [map_mul, hρ_block i j x, hρ_block j k y, Matrix.single_mul_single_same]
    simpa [ψ, Matrix.single_apply] using congrFun (congrFun h (e ⟨i, i₀ i⟩)) (e ⟨k, i₀ k⟩)
  let S : SubmoduleGMA A K d :=
    { submod := fun i j ↦ LinearMap.range (ψ i j)
      diag_eq := fun i ↦ by
        ext c; simp only [LinearMap.mem_range, Algebra.linearMap_apply]; constructor
        · rintro ⟨x, rfl⟩; exact ⟨E.diagBlockEquiv hd i x, (hψ_diag i x).symm⟩
        · rintro ⟨a, rfl⟩; exact ⟨(E.diagBlockEquiv hd i).symm a, by
            rw [hψ_diag, LinearEquiv.apply_symm_apply]⟩
      mul_mem := fun i j k u hu v hv ↦ by
        rcases hu with ⟨x, rfl⟩; rcases hv with ⟨y, rfl⟩
        exact ⟨⟨x.1 * y.1, E.mul_mem_blockModule hd x.2 y.2⟩, hψ_mul i j k x y⟩
      algebraMap_injective := hAK }
  let eMod : ∀ i j : Fin r, E.blockModule hd i j ≃ₗ[A] S.submod i j :=
    fun i j ↦ LinearEquiv.ofInjective (ψ i j) (hψ_inj i j)
  have heMod_val : ∀ (i j : Fin r) (x : E.blockModule hd i j), (eMod i j x : K) = ψ i j x :=
    fun _ _ _ ↦ rfl
  have heMod_diag : ∀ (i : Fin r) (a : A),
      eMod i i ((E.diagBlockEquiv hd i).symm a) = (S.diagLinearEquiv i).symm a := fun i a ↦
    Subtype.ext <| by
      rw [heMod_val, hψ_diag, LinearEquiv.apply_symm_apply, S.val_diagLinearEquiv_symm]
  have hS_mul_val : ∀ (i j k : Fin r) (u : S.submod i j) (v : S.submod j k),
      (S.toStandardGMA.mul u v : K) = u.1 * v.1 := fun _ _ _ u v ↦ by
    rw [StandardGMA.mul_def]; rfl
  have heMod_mul : ∀ (i j k : Fin r) (x : E.blockModule hd i j) (y : E.blockModule hd j k),
      eMod i k ((E.toStandardGMA hd).mul x y) = S.toStandardGMA.mul (eMod i j x) (eMod j k y) :=
    fun i j k x y ↦ Subtype.ext <| by
      rw [hS_mul_val, heMod_val, heMod_val, heMod_val, StandardGMA.mul_def]
      change ψ i k (E.structMap hd i j k (x ⊗ₜ[A] y)) = ψ i j x * ψ j k y
      rw [E.structMap_def]; exact hψ_mul i j k x y
  let Ψ : (E.toStandardGMA hd).BlockMatrix ≃ₐ[A] S.toStandardGMA.BlockMatrix :=
    { toFun := fun M ↦ ⟨fun i j ↦ (M.entry i j).map (eMod i j)⟩
      invFun := fun N ↦ ⟨fun i j ↦ (N.entry i j).map (eMod i j).symm⟩
      left_inv := fun M ↦ StandardGMA.BlockMatrix.ext (funext fun i ↦ funext fun j ↦
        Matrix.ext fun a b ↦ (eMod i j).symm_apply_apply _)
      right_inv := fun N ↦ StandardGMA.BlockMatrix.ext (funext fun i ↦ funext fun j ↦
        Matrix.ext fun a b ↦ (eMod i j).apply_symm_apply _)
      map_mul' := fun M N ↦ StandardGMA.BlockMatrix.ext (funext fun i ↦ funext fun k ↦
        Matrix.ext fun a c ↦ by
          simp only [Matrix.map_apply, StandardGMA.BlockMatrix.mul_entry_apply, map_sum, heMod_mul])
      map_add' := fun M N ↦ StandardGMA.BlockMatrix.ext (funext fun i ↦ funext fun j ↦
        Matrix.ext fun a b ↦ by
          simp only [Matrix.map_apply, StandardGMA.BlockMatrix.add_entry, Matrix.add_apply,
            map_add])
      commutes' := fun a ↦ StandardGMA.BlockMatrix.ext (funext fun i ↦ funext fun j ↦
        Matrix.ext fun p q ↦ by
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.map_apply, StandardGMA.BlockMatrix.algebraMap_entry_same,
              Matrix.diagonal_apply]
            split_ifs
            · exact heMod_diag i a
            · exact map_zero (eMod i i)
          · simp only [Matrix.map_apply, StandardGMA.BlockMatrix.algebraMap_entry_of_ne a hij,
              Matrix.zero_apply, map_zero]) }
  let Φ : R ≃ₐ[A] S.toStandardGMA.BlockMatrix := (E.blockMatrixAlgEquiv hd).trans Ψ
  refine ⟨S, Φ, ?_, ?_⟩
  · apply AlgHom.ext; intro x; ext p q
    let p' := e.symm p; let q' := e.symm q
    have hp : e p' = p := e.apply_symm_apply p; have hq : e q' = q := e.apply_symm_apply q
    change (S.toMatrixAlgHom (Φ x)) p' q' = ρ x p q; rw [S.toMatrixAlgHom_apply]
    change (eMod p'.1 q'.1 ((E.blockMatrixAlgEquiv hd x).entry p'.1 q'.1 p'.2 q'.2) : K) = ρ x p q
    rw [heMod_val]
    change (ρ ((E.blockMatrixAlgEquiv hd x).entry p'.1 q'.1 p'.2 q'.2).1)
        (e ⟨p'.1, i₀ p'.1⟩) (e ⟨q'.1, i₀ q'.1⟩) = ρ x p q
    rw [E.blockMatrixAlgEquiv_entry, map_mul, map_mul, hadapt, hadapt, hsingle_sandwich,
      Matrix.single_apply_same, hp, hq]
  · intro i j; rw [S.toStandardGMA.traceIdeal_eq_span i j, E.traceIdeal_eq_span hd i j]
    congr 1; ext a; constructor
    · rintro ⟨u, v, rfl⟩
      refine ⟨(eMod i j).symm u, (eMod j i).symm v, hAK ?_⟩
      have h1 : algebraMap A K (S.diagLinearEquiv i (S.toStandardGMA.mul u v)) = u.1 * v.1 := by
        rw [S.algebraMap_diagLinearEquiv, hS_mul_val]
      have h2 : algebraMap A K (E.diagBlockEquiv hd i
          (E.structMap hd i j i ((eMod i j).symm u ⊗ₜ[A] (eMod j i).symm v))) = u.1 * v.1 := by
        rw [← hψ_diag, E.structMap_def, hψ_mul]
        have hu : ψ i j ((eMod i j).symm u) = u.1 :=
          congrArg Subtype.val ((eMod i j).apply_symm_apply u)
        have hv : ψ j i ((eMod j i).symm v) = v.1 :=
          congrArg Subtype.val ((eMod j i).apply_symm_apply v)
        rw [hu, hv]
      exact h2.trans h1.symm
    · rintro ⟨x, y, rfl⟩
      refine ⟨eMod i j x, eMod j i y, hAK ?_⟩
      rw [S.algebraMap_diagLinearEquiv, hS_mul_val, heMod_val, heMod_val, ← hψ_diag,
        E.structMap_def, hψ_mul]

/-- **Bellaïche–Chenevier Theorem 1.4.4(ii) (Combined Faithful Realization)**: given a GMA
structure `E` (`hd : ∀ i, 0 < d i`) compatible with `D` and an injective representation `ρ` into
`M_d(∏ F_s)` whose factor representations over each field `F s` have determinant law
`D.baseChange (F s)` (with `A ↪ ∏ F_s`), there exist an invertible matrix `P` over `∏ F_s`, a
`SubmoduleGMA A (∏ F_s) d` `S`, and an `A`-algebra isomorphism
`Φ : R ≃ₐ[A] S.toStandardGMA.BlockMatrix` intertwining `P⁻¹ ρ(·) P` with `S.toMatrixAlgHom` and
preserving all trace ideals. -/
theorem exists_faithful_matrix_realization_of_product_of_fields
    (E : GMAStructure A R d) (hd : ∀ i : Fin r, 0 < d i)
    (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (hD : IsCompatibleDetLaw D E)
    {ι : Type*} (F : ι → Type w) [∀ s, Field (F s)] [∀ s, Algebra A (F s)]
    (hAF : Function.Injective (algebraMap A (∀ s : ι, F s)))
    (ρ : R →ₐ[A] Matrix (Fin (∑ i : Fin r, d i)) (Fin (∑ i : Fin r, d i)) (∀ s : ι, F s))
    (hρ_inj : Function.Injective ρ)
    (hdet : ∀ s : ι,
      PolynomialLaw.DeterminantLaw.ofMatrixRep
        (extendMatrixRep (((Pi.evalAlgHom A F s).mapMatrix).comp ρ)) = D.baseChange (F s)) :
    ∃ (P : (Matrix (Fin (∑ i : Fin r, d i)) (Fin (∑ i : Fin r, d i)) (∀ s : ι, F s))ˣ)
      (S : SubmoduleGMA A (∀ s : ι, F s) d)
      (Φ : R ≃ₐ[A] S.toStandardGMA.BlockMatrix),
      (∀ x : R,
        Matrix.reindex (sigmaFinEquiv d) (sigmaFinEquiv d) (S.toMatrixAlgHom (Φ x)) =
          P.inv * ρ x * P.val) ∧
      ∀ i j : Fin r, S.toStandardGMA.traceIdeal i j = E.traceIdeal hd i j := by
  obtain ⟨P, hP⟩ := exists_adapted_matrix_rep_of_product_of_fields E D hD F ρ hdet
  let ρ' : R →ₐ[A] Matrix (Fin (∑ i : Fin r, d i)) (Fin (∑ i : Fin r, d i)) (∀ s : ι, F s) :=
    { toFun := fun x ↦ P.inv * ρ x * P.val
      map_one' := by rw [map_one, mul_one, P.inv_val]
      map_mul' := fun x y ↦ by
        rw [map_mul]
        calc P.inv * (ρ x * ρ y) * P.val
            = P.inv * ρ x * (P.val * P.inv) * ρ y * P.val := by
              rw [P.val_inv, mul_one]; simp only [mul_assoc]
          _ = (P.inv * ρ x * P.val) * (P.inv * ρ y * P.val) := by simp only [mul_assoc]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [mul_add, add_mul]
      commutes' := fun a ↦ by
        rw [ρ.commutes, ← Algebra.commutes a P.inv, mul_assoc, P.inv_val, mul_one] }
  have hρ'_inj : Function.Injective ρ' := fun x y hxy ↦ hρ_inj <| by
    have h1 := congrArg (fun M ↦ P.val * M * P.inv) hxy
    simpa [ρ', mul_assoc, P.val_inv] using h1
  obtain ⟨S, Φ, hΦ, htr⟩ := exists_faithful_submoduleGMA_of_gma E hd hAF ρ' hρ'_inj hP
  exact ⟨P, S, Φ, fun x ↦ by simpa [ρ'] using AlgHom.congr_fun hΦ x, htr⟩

end FaithfulAdaptation

/-! ### 4. Concrete Non-Vacuity Witness over `ℤ_[2]` -/

section ConcreteWitness

private lemma detLaw_eq_of_baseChange_padic {R : Type v} [Ring R] [Algebra ℤ_[2] R] {n : ℕ}
    {D₁ D₂ : PolynomialLaw.DeterminantLaw ℤ_[2] R n}
    (h : D₁.baseChange ℚ_[2] = D₂.baseChange ℚ_[2]) : D₁ = D₂ := by
  apply PolynomialLaw.DeterminantLaw.ext_eval; intro S _ _ x
  have hlist : ∃ (k : ℕ) (s : Fin k → S) (r : Fin k → R), x = ∑ i : Fin k, s i ⊗ₜ[ℤ_[2]] r i := by
    induction x using TensorProduct.inductionOn with
    | tmul s r => exact ⟨1, fun _ ↦ s, fun _ ↦ r, by simp⟩
    | add _ _ h₁ h₂ =>
      rcases h₁ with ⟨k₁, s₁, r₁, rfl⟩; rcases h₂ with ⟨k₂, s₂, r₂, rfl⟩
      exact ⟨k₁ + k₂, Fin.append s₁ s₂, Fin.append r₁ r₂, by
        rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩
  rcases hlist with ⟨k, s, r, rfl⟩
  let P := MvPolynomial (Fin k) ℤ_[2]; let PQ := MvPolynomial (Fin k) ℚ_[2]
  let x₀ : P ⊗[ℤ_[2]] R := ∑ i : Fin k, MvPolynomial.X i ⊗ₜ[ℤ_[2]] r i
  let φ : P →ₐ[ℤ_[2]] S := MvPolynomial.aeval s
  have hφ_x₀ : φ.toLinearMap.rTensor R x₀ = ∑ i : Fin k, s i ⊗ₜ[ℤ_[2]] r i := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X]
  rw [← hφ_x₀, ← D₁.eval_isCompat φ, ← D₂.eval_isCompat φ]; congr 1
  let j : P →ₐ[ℤ_[2]] PQ := MvPolynomial.mapAlgHom (Algebra.ofId ℤ_[2] ℚ_[2])
  apply MvPolynomial.map_injective (algebraMap ℤ_[2] ℚ_[2]) Subtype.val_injective
  change j (D₁.eval P x₀) = j (D₂.eval P x₀); rw [D₁.eval_isCompat j, D₂.eval_isCompat j]
  let xQ : PQ ⊗[ℚ_[2]] (ℚ_[2] ⊗[ℤ_[2]] R) :=
    ∑ i : Fin k, (MvPolynomial.X i : PQ) ⊗ₜ[ℚ_[2]] ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] r i)
  have hcancel : TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[2] ℚ_[2] PQ PQ R xQ =
      j.toLinearMap.rTensor R x₀ := by
    simp only [xQ, x₀, map_sum, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
      LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ⊗ₜ[ℤ_[2]] r i) (MvPolynomial.map_X _ _).symm
  rw [← hcancel, ← PolynomialLaw.DeterminantLaw.eval_baseChange ℚ_[2] D₁,
    ← PolynomialLaw.DeterminantLaw.eval_baseChange ℚ_[2] D₂, h]

/-- Concrete non-vacuity witness for Bellaïche–Chenevier Theorem 1.4.4 over `ℤ_[2]`: on the
non-split `2 × 2` congruence GMA `R = [[ℤ_[2], ℤ_[2]], [2ℤ_[2], ℤ_[2]]]` with its canonical
Cayley–Hamilton degree-2 determinant law `D`, `exists_gmaStructure_of_henselian_multiplicityFree`
produces a compatible GMA structure `E` matching `D.trace` with nonzero proper off-diagonal trace
ideal `0 ≠ E.traceIdeal hd 0 1 ≤ IsLocalRing.maximalIdeal ℤ_[2]`. -/
theorem exists_henselian_bellaicheChenevier_gma_padic :
    ∃ (S₀ : SubmoduleGMA ℤ_[2] ℤ_[2] ![1, 1]) (hd : ∀ i : Fin 2, 0 < ![1, 1] i),
      S₀.submod 0 1 = ⊤ ∧
      S₀.submod 1 0 = IsLocalRing.maximalIdeal ℤ_[2] ∧
      S₀.toStandardGMA.detLawTwo.IsCayleyHamilton ∧
      ∃ E : GMAStructure ℤ_[2] S₀.toStandardGMA.BlockMatrix ![1, 1],
        IsCompatibleDetLaw S₀.toStandardGMA.detLawTwo E ∧
        E.traceLinearMap = S₀.toStandardGMA.detLawTwo.trace ∧
        E.traceIdeal hd 0 1 ≤ IsLocalRing.maximalIdeal ℤ_[2] ∧
        E.traceIdeal hd 0 1 ≠ ⊥ := by
  let S₀ : SubmoduleGMA ℤ_[2] ℤ_[2] ![1, 1] :=
    { submod := fun i j ↦ match i, j with | 1, 0 => IsLocalRing.maximalIdeal ℤ_[2] | _, _ => ⊤
      diag_eq := fun i ↦ by fin_cases i <;> ext x <;> simp
      mul_mem := fun i j k x hx y hy ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          first | exact trivial | exact Ideal.mul_mem_right y _ hx | exact Ideal.mul_mem_left _ x hy
      algebraMap_injective := Function.injective_id }
  let R := S₀.toStandardGMA.BlockMatrix
  let D₂ : PolynomialLaw.DeterminantLaw ℤ_[2] R 2 := S₀.toStandardGMA.detLawTwo
  have hd : ∀ i : Fin 2, 0 < ![1, 1] i := fun i ↦ by fin_cases i <;> decide
  let z0 : Fin (![1, 1] 0) := ⟨0, hd 0⟩; let z1 : Fin (![1, 1] 1) := ⟨0, hd 1⟩
  have hCH : D₂.IsCayleyHamilton := (PolynomialLaw.DeterminantLaw.isCayleyHamilton_def D₂).mpr
    fun S _ _ z ↦ by
      rw [PolynomialLaw.DeterminantLaw.charpolyEval_def]
      exact S₀.toStandardGMA.detLawTwo_baseChange_charpolyEval_eq_zero S z
  let e : (Σ i : Fin 2, Fin (![1, 1] i)) ≃ Fin 2 :=
    { toFun := fun p ↦ p.1, invFun := fun i ↦ ⟨i, ⟨0, hd i⟩⟩
      left_inv := fun ⟨i, a⟩ ↦ by fin_cases i <;> fin_cases a <;> rfl
      right_inv := fun _ ↦ rfl }
  let ι : R →ₐ[ℤ_[2]] Matrix (Fin 2) (Fin 2) ℤ_[2] :=
    (Matrix.reindexAlgEquiv ℤ_[2] ℤ_[2] e).toAlgHom.comp S₀.toMatrixAlgHom
  have hι_apply : ∀ (x : R) (i j : Fin 2),
      ι x i j = (x.entry i j ⟨0, hd i⟩ ⟨0, hd j⟩).1 := fun x i j ↦ by
    change (S₀.toMatrixAlgHom x) (e.symm i) (e.symm j) = _; rw [S₀.toMatrixAlgHom_apply]; rfl
  have hD_eq : D₂ = PolynomialLaw.DeterminantLaw.ofMatrixRep ι := by
    refine detLaw_eq_of_baseChange_padic
      (PolynomialLaw.DeterminantLaw.eq_of_trace_eq_of_isUnit_factorial
        (isUnit_iff_ne_zero.mpr (by norm_num : ((2 : ℕ).factorial : ℚ_[2]) ≠ 0)) ?_)
    apply LinearMap.ext; intro z
    induction z using TensorProduct.inductionOn with
    | tmul q x =>
      have hsmul : q ⊗ₜ[ℤ_[2]] x = q • ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsmul, map_smul, map_smul, PolynomialLaw.DeterminantLaw.trace_baseChange_one_tmul,
        PolynomialLaw.DeterminantLaw.trace_baseChange_one_tmul]; congr 2
      rw [S₀.toStandardGMA.trace_detLawTwo, S₀.toStandardGMA.toGMAStructure_traceLinearMap,
        PolynomialLaw.DeterminantLaw.trace_ofMatrixRep, Fin.sum_univ_two, Matrix.trace_fin_two,
        hι_apply, hι_apply]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single z0 (fun b _ hb ↦ absurd (by fin_cases b; rfl) hb)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single z1 (fun b _ hb ↦ absurd (by fin_cases b; rfl) hb)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      have h0 : S₀.diagLinearEquiv 0 (x.entry 0 0 z0 z0) = (x.entry 0 0 z0 z0).1 :=
        S₀.algebraMap_diagLinearEquiv 0 _
      have h1 : S₀.diagLinearEquiv 1 (x.entry 1 1 z1 z1) = (x.entry 1 1 z1 z1).1 :=
        S₀.algebraMap_diagLinearEquiv 1 _
      rw [h0, h1]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  let k := IsLocalRing.ResidueField ℤ_[2]
  have hχ : ∀ i : Fin 2, ∃ χ : R →ₐ[ℤ_[2]] k,
      ∀ x : R, χ x = IsLocalRing.residue ℤ_[2] (x.entry i i ⟨0, hd i⟩ ⟨0, hd i⟩).1 := fun i ↦
    ⟨{ toFun := fun x ↦ IsLocalRing.residue ℤ_[2] (x.entry i i ⟨0, hd i⟩ ⟨0, hd i⟩).1
       map_one' := by
         rw [StandardGMA.BlockMatrix.one_entry_same, Matrix.diagonal_apply_eq,
           S₀.val_diagLinearEquiv_symm]; simp
       map_mul' := fun x y ↦ by
         rw [StandardGMA.BlockMatrix.mul_entry_apply, Fin.sum_univ_two]
         fin_cases i
         · have h0 : IsLocalRing.residue ℤ_[2] (y.entry 1 0 z1 z0).1 = 0 :=
             (IsLocalRing.residue_eq_zero_iff _).mpr (y.entry 1 0 z1 z0).2
           have hsum : (∑ b : Fin (![1, 1] 0),
                 S₀.toStandardGMA.mul (x.entry 0 0 z0 b) (y.entry 0 0 b z0) +
               ∑ b : Fin (![1, 1] 1),
                 S₀.toStandardGMA.mul (x.entry 0 1 z0 b) (y.entry 1 0 b z0)).1 =
               (x.entry 0 0 z0 z0).1 * (y.entry 0 0 z0 z0).1 +
                 (x.entry 0 1 z0 z1).1 * (y.entry 1 0 z1 z0).1 := by
             rw [Submodule.coe_add,
               Finset.sum_eq_single z0 (fun b _ hb ↦ absurd (by fin_cases b; rfl) hb)
                 (fun h ↦ absurd (Finset.mem_univ _) h),
               Finset.sum_eq_single z1 (fun b _ hb ↦ absurd (by fin_cases b; rfl) hb)
                 (fun h ↦ absurd (Finset.mem_univ _) h),
               StandardGMA.mul_def, StandardGMA.mul_def]; rfl
           dsimp only [Fin.zero_eta]
           rw [hsum, map_add, map_mul, map_mul, h0, mul_zero, add_zero]
         · have h0 : IsLocalRing.residue ℤ_[2] (x.entry 1 0 z1 z0).1 = 0 :=
             (IsLocalRing.residue_eq_zero_iff _).mpr (x.entry 1 0 z1 z0).2
           have hsum : (∑ b : Fin (![1, 1] 0),
                 S₀.toStandardGMA.mul (x.entry 1 0 z1 b) (y.entry 0 1 b z1) +
               ∑ b : Fin (![1, 1] 1),
                 S₀.toStandardGMA.mul (x.entry 1 1 z1 b) (y.entry 1 1 b z1)).1 =
               (x.entry 1 0 z1 z0).1 * (y.entry 0 1 z0 z1).1 +
                 (x.entry 1 1 z1 z1).1 * (y.entry 1 1 z1 z1).1 := by
             rw [Submodule.coe_add,
               Finset.sum_eq_single z0 (fun b _ hb ↦ absurd (by fin_cases b; rfl) hb)
                 (fun h ↦ absurd (Finset.mem_univ _) h),
               Finset.sum_eq_single z1 (fun b _ hb ↦ absurd (by fin_cases b; rfl) hb)
                 (fun h ↦ absurd (Finset.mem_univ _) h),
               StandardGMA.mul_def, StandardGMA.mul_def]; rfl
           dsimp only [Fin.mk_one]
           rw [hsum, map_add, map_mul, map_mul, h0, zero_mul, zero_add]
       map_zero' := by simp
       map_add' := fun x y ↦ by
         rw [StandardGMA.BlockMatrix.add_entry, Matrix.add_apply, Submodule.coe_add, map_add]
       commutes' := fun a ↦ by
         rw [StandardGMA.BlockMatrix.algebraMap_entry_same, Matrix.diagonal_apply_eq,
           S₀.val_diagLinearEquiv_symm]; rfl }, fun _ ↦ rfl⟩
  choose χ hχ_apply using hχ
  let ρ : ∀ i : Fin 2, (k ⊗[ℤ_[2]] R) →ₐ[k] Matrix (Fin (![1, 1] i)) (Fin (![1, 1] i)) k :=
    fun i ↦ extendMatrixRep ((Matrix.scalarAlgHom (Fin (![1, 1] i)) k).restrictScalars ℤ_[2] |>.comp
      (χ i))
  have hρ_tmul : ∀ (i : Fin 2) (c : k) (x : R) (a b : Fin (![1, 1] i)),
      ρ i (c ⊗ₜ[ℤ_[2]] x) a b =
        if a = b then c * IsLocalRing.residue ℤ_[2] (x.entry i i ⟨0, hd i⟩ ⟨0, hd i⟩).1 else 0 :=
    fun i c x a b ↦ by
      simp only [ρ, extendMatrixRep_tmul, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
        Matrix.scalarAlgHom_apply, hχ_apply, Matrix.smul_apply, Matrix.scalar_apply, smul_eq_mul,
        Matrix.diagonal_apply]; split_ifs <;> simp
  have hsurj : ∀ i : Fin 2, Function.Surjective (ρ i) := fun i M ↦
    ⟨M ⟨0, hd i⟩ ⟨0, hd i⟩ ⊗ₜ[ℤ_[2]] (1 : R), by
      ext a b
      have ha : a = ⟨0, hd i⟩ := by fin_cases i <;> fin_cases a <;> rfl
      have hb : b = ⟨0, hd i⟩ := by fin_cases i <;> fin_cases b <;> rfl
      subst ha; subst hb; rw [hρ_tmul]
      simp [StandardGMA.BlockMatrix.one_entry_same, S₀.val_diagLinearEquiv_symm]⟩
  have hdist : Pairwise fun i j : Fin 2 ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom := by
    intro i j hij heq
    let e0 : R := StandardGMA.BlockMatrix.diagIdem S₀.toStandardGMA i
    have h0 : ρ i ((1 : k) ⊗ₜ[ℤ_[2]] e0) ≠ 0 := fun h ↦ by
      have h00 := congrFun (congrFun h ⟨0, hd i⟩) ⟨0, hd i⟩
      rw [hρ_tmul] at h00
      simp only [↓reduceIte, one_mul, Matrix.zero_apply, e0,
        StandardGMA.BlockMatrix.diagIdem_def, StandardGMA.BlockMatrix.blockSingle_entry_same,
        Matrix.diagonal_apply_eq, S₀.val_diagLinearEquiv_symm, map_one, one_ne_zero] at h00
    have h1 : ρ j ((1 : k) ⊗ₜ[ℤ_[2]] e0) = 0 := by
      ext a b; rw [hρ_tmul]; split_ifs
      · simp [e0, StandardGMA.BlockMatrix.diagIdem_def,
          StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hij)]
      · rfl
    have hmem : (1 : k) ⊗ₜ[ℤ_[2]] e0 ∈ TwoSidedIdeal.ker (ρ j).toRingHom :=
      (TwoSidedIdeal.mem_ker _).mpr h1
    rw [← heq] at hmem; exact h0 ((TwoSidedIdeal.mem_ker _).mp hmem)
  have hres : D₂.baseChange k = PolynomialLaw.DeterminantLaw.finProd
      (fun i : Fin 2 ↦ PolynomialLaw.DeterminantLaw.ofMatrixRep (ρ i)) := by
    apply PolynomialLaw.DeterminantLaw.ext_eval; intro S _ _ z
    let _ : Algebra ℤ_[2] S := Algebra.compHom S (algebraMap ℤ_[2] k)
    let _ : IsScalarTower ℤ_[2] k S := IsScalarTower.of_algebraMap_eq' rfl
    have hD_eval : D₂.eval S (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[2] k S S R z) =
        (PolynomialLaw.DeterminantLaw.ofMatrixRep ι).eval S
          (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[2] k S S R z) :=
      congrArg (fun E : PolynomialLaw.DeterminantLaw ℤ_[2] R 2 ↦
        E.eval S (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[2] k S S R z)) hD_eq
    have hfin : (PolynomialLaw.DeterminantLaw.finProd
          (fun i : Fin 2 ↦ PolynomialLaw.DeterminantLaw.ofMatrixRep (ρ i))).eval S z =
        ∏ i : Fin 2, (PolynomialLaw.DeterminantLaw.ofMatrixRep (ρ i)).eval S z :=
      PolynomialLaw.DeterminantLaw.eval_finProd
        (fun i : Fin 2 ↦ PolynomialLaw.DeterminantLaw.ofMatrixRep (ρ i)) S z
    rw [PolynomialLaw.DeterminantLaw.eval_baseChange, hD_eval,
      PolynomialLaw.DeterminantLaw.eval_ofMatrixRep]
    refine Eq.trans ?_ hfin.symm
    rw [Fin.prod_univ_two, PolynomialLaw.DeterminantLaw.eval_ofMatrixRep,
      PolynomialLaw.DeterminantLaw.eval_ofMatrixRep]
    clear hD_eval hfin
    let M : Matrix (Fin 2) (Fin 2) S := (matrixEquivTensor (Fin 2) ℤ_[2] S).symm
      (ι.toLinearMap.baseChange S
        (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[2] k S S R z))
    let M0 : Matrix (Fin (![1, 1] 0)) (Fin (![1, 1] 0)) S :=
      (matrixEquivTensor (Fin (![1, 1] 0)) k S).symm ((ρ 0).toLinearMap.baseChange S z)
    let M1 : Matrix (Fin (![1, 1] 1)) (Fin (![1, 1] 1)) S :=
      (matrixEquivTensor (Fin (![1, 1] 1)) k S).symm ((ρ 1).toLinearMap.baseChange S z)
    change M.det = M0.det * M1.det
    have hentries : M 0 0 = M0 z0 z0 ∧ M 1 1 = M1 z1 z1 ∧ M 1 0 = 0 := by
      induction z using TensorProduct.inductionOn with
      | tmul s kr =>
        induction kr using TensorProduct.inductionOn with
        | tmul c x =>
          refine ⟨?_, ?_, ?_⟩
          · simp only [M, M0, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
              LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, matrixEquivTensor_apply_symm,
              Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hι_apply, hρ_tmul, ↓reduceIte]
            rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply ℤ_[2] k S]
            change algebraMap k S c * s *
                algebraMap k S (IsLocalRing.residue ℤ_[2] (x.entry 0 0 z0 z0).1) =
              s * (algebraMap k S c *
                algebraMap k S (IsLocalRing.residue ℤ_[2] (x.entry 0 0 z0 z0).1))
            ring
          · simp only [M, M1, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
              LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, matrixEquivTensor_apply_symm,
              Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hι_apply, hρ_tmul, ↓reduceIte]
            rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply ℤ_[2] k S]
            change algebraMap k S c * s *
                algebraMap k S (IsLocalRing.residue ℤ_[2] (x.entry 1 1 z1 z1).1) =
              s * (algebraMap k S c *
                algebraMap k S (IsLocalRing.residue ℤ_[2] (x.entry 1 1 z1 z1).1))
            ring
          · simp only [M, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
              LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, matrixEquivTensor_apply_symm,
              Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hι_apply,
              IsScalarTower.algebraMap_apply ℤ_[2] k S]
            rw [show algebraMap ℤ_[2] k (x.entry 1 0 z1 z0).1 = 0 from
              (IsLocalRing.residue_eq_zero_iff _).mpr (x.entry 1 0 z1 z0).2, map_zero, mul_zero]
        | add _ _ h₁ h₂ =>
          simp only [M, M0, M1, TensorProduct.tmul_add, map_add, Matrix.add_apply] at h₁ h₂ ⊢
          exact ⟨by rw [h₁.1, h₂.1], by rw [h₁.2.1, h₂.2.1], by rw [h₁.2.2, h₂.2.2, add_zero]⟩
      | add _ _ h₁ h₂ =>
        simp only [M, M0, M1, map_add, Matrix.add_apply] at h₁ h₂ ⊢
        exact ⟨by rw [h₁.1, h₂.1], by rw [h₁.2.1, h₂.2.1], by rw [h₁.2.2, h₂.2.2, add_zero]⟩
    let _ : Unique (Fin (![1, 1] 0)) := ⟨⟨z0⟩, fun b ↦ by fin_cases b; rfl⟩
    let _ : Unique (Fin (![1, 1] 1)) := ⟨⟨z1⟩, fun b ↦ by fin_cases b; rfl⟩
    rw [Matrix.det_fin_two, hentries.1, hentries.2.1, hentries.2.2, mul_zero, sub_zero,
      Matrix.det_unique, Matrix.det_unique]; rfl
  have _ : HenselianLocalRing ℤ_[2] := TauCeti.HenselianRing.henselianLocalRing ℤ_[2]
  obtain ⟨E, hcompat, htr, hideal, hlift_same, _⟩ :=
    exists_gmaStructure_of_henselian_multiplicityFree hd D₂ hCH ρ hsurj hdist hres
  refine ⟨S₀, hd, rfl, rfl, hCH, E, hcompat, htr, hideal 0 1 (by decide), fun hbot ↦ ?_⟩
  let x : R := StandardGMA.BlockMatrix.blockSingle 0 1
    (Matrix.of fun _ _ ↦ (⟨1, trivial⟩ : S₀.submod 0 1))
  let y : R := StandardGMA.BlockMatrix.blockSingle 1 0
    (Matrix.of fun _ _ ↦ (⟨(2 : ℤ_[2]), (IsLocalRing.mem_maximalIdeal _).mpr (by
      rw [mem_nonunits_iff, PadicInt.isUnit_iff]
      have h : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 2)
      rw [h]; norm_num)⟩ : S₀.submod 1 0))
  let e0 : R := E.rankOneIdem hd 0; let e1 : R := E.rankOneIdem hd 1
  let bx : E.blockModule hd 0 1 := ⟨e0 * x * e1, (E.mem_blockModule_iff hd 0 1 _).mpr <| by
    simp only [e0, e1, ← mul_assoc, (E.isIdempotentElem_rankOneIdem hd 0).eq]
    simp only [mul_assoc, (E.isIdempotentElem_rankOneIdem hd 1).eq]⟩
  let by_ : E.blockModule hd 1 0 := ⟨e1 * y * e0, (E.mem_blockModule_iff hd 1 0 _).mpr <| by
    simp only [e0, e1, ← mul_assoc, (E.isIdempotentElem_rankOneIdem hd 1).eq]
    simp only [mul_assoc, (E.isIdempotentElem_rankOneIdem hd 0).eq]⟩
  have hmem : E.diagBlockEquiv hd 0 (E.structMap hd 0 1 0 (bx ⊗ₜ[ℤ_[2]] by_)) ∈
      E.traceIdeal hd 0 1 := by rw [E.traceIdeal_def]; exact ⟨bx ⊗ₜ[ℤ_[2]] by_, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hval : E.diagBlockEquiv hd 0 (E.structMap hd 0 1 0 (bx ⊗ₜ[ℤ_[2]] by_)) =
      (2 : ℤ_[2]) * (ι e0 0 0) * (ι e1 1 1) := by
    have hD_tr : D₂.trace (bx.1 * by_.1) = (ι (bx.1 * by_.1)).trace :=
      (congrArg (fun E ↦ E.trace (bx.1 * by_.1)) hD_eq).trans
        (PolynomialLaw.DeterminantLaw.trace_ofMatrixRep ι _)
    have hE_tr : E.traceLinearMap (bx.1 * by_.1) = D₂.trace (bx.1 * by_.1) :=
      congrArg (fun f : R →ₗ[ℤ_[2]] ℤ_[2] ↦ f (bx.1 * by_.1)) htr
    rw [E.diagBlockEquiv_apply, E.val_structMap_tmul, hE_tr, hD_tr]
    have hmul : bx.1 * by_.1 = e0 * x * e1 * y * e0 := by
      calc bx.1 * by_.1 = e0 * x * (e1 * e1) * y * e0 := by simp only [bx, by_, mul_assoc]
        _ = e0 * x * e1 * y * e0 := by rw [(E.isIdempotentElem_rankOneIdem hd 1).eq]
    have hcyc : (ι (e0 * x * e1 * y * e0)).trace = (ι (e0 * x * e1 * y)).trace := by
      rw [map_mul, Matrix.trace_mul_comm, ← map_mul]
      have hassoc : e0 * (e0 * x * e1 * y) = e0 * x * e1 * y := by
        calc e0 * (e0 * x * e1 * y) = (e0 * e0) * x * e1 * y := by simp only [mul_assoc]
          _ = e0 * x * e1 * y := by rw [(E.isIdempotentElem_rankOneIdem hd 0).eq]
      rw [hassoc]
    rw [hmul, hcyc]
    have hιx : ι x = Matrix.single 0 1 (1 : ℤ_[2]) := by
      ext a b; rw [hι_apply]; fin_cases a <;> fin_cases b <;>
        dsimp only [x, Fin.zero_eta, Fin.mk_one]
      · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr (by decide))]; rfl
      · rw [StandardGMA.BlockMatrix.blockSingle_entry_same]; rfl
      · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl (by decide))]; rfl
      · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl (by decide))]; rfl
    have hιy : ι y = Matrix.single 1 0 (2 : ℤ_[2]) := by
      ext a b; rw [hι_apply]; fin_cases a <;> fin_cases b <;>
        dsimp only [y, Fin.zero_eta, Fin.mk_one]
      · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl (by decide))]; rfl
      · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl (by decide))]; rfl
      · rw [StandardGMA.BlockMatrix.blockSingle_entry_same]; rfl
      · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr (by decide))]; rfl
    simp [map_mul, hιx, hιy, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single_apply]; ring
  rw [hval] at hmem
  have h0_unit : IsLocalRing.residue ℤ_[2] (ι e0 0 0) = 1 := by
    have h := congrFun (congrFun (hlift_same 0 z0 z0) z0) z0
    rw [hρ_tmul, Matrix.single_apply_same] at h
    simpa [e0, E.rankOneIdem_def, hι_apply, z0] using h
  have h1_unit : IsLocalRing.residue ℤ_[2] (ι e1 1 1) = 1 := by
    have h := congrFun (congrFun (hlift_same 1 z1 z1) z1) z1
    rw [hρ_tmul, Matrix.single_apply_same] at h
    simpa [e1, E.rankOneIdem_def, hι_apply, z1] using h
  have hne0 : ι e0 0 0 ≠ 0 := fun h ↦ by rw [h, map_zero] at h0_unit; exact zero_ne_one h0_unit
  have hne1 : ι e1 1 1 ≠ 0 := fun h ↦ by rw [h, map_zero] at h1_unit; exact zero_ne_one h1_unit
  exact mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℤ_[2]) ≠ 0) hne0) hne1 hmem

end ConcreteWitness

end

end GeneralizedMatrixAlgebra
