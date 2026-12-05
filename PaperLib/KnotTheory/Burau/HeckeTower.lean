module

public import TauCeti.Algebra.TypeAHeckeAlgebra.TemperleyLieb
public import TauCeti.KnotTheory.Burau.Reduced.Basic

/-!
# Iwahori–Hecke Factorizations, Block Embeddings, and Eigenprojectors of the Burau Representation

This module develops functorial scalar base-change laws, quadratic Iwahori–Hecke algebra
factorizations, three-strand Temperley–Lieb quotient factorization and its four-strand obstruction,
bottom-block and top-block strand-embedding identities, trace comparison, and semisimple
eigenprojector splitting for the unreduced and reduced Burau representations of Artin's braid
groups over commutative rings.

## Main declarations

- **Scalar base change**: `map_burauMatrix`, `map_reducedBurauColMatrix`, `map_burau`,
  `map_coe_burau`, `map_reducedBurauCol`, `map_coe_reducedBurauCol`.
- **Iwahori–Hecke and Temperley–Lieb**: `burauMatrix_mul_self`, `burauMatrix_sq`,
  `heckeBurauMatrix`, `heckeReducedBurauMatrix`, `burauHeckeAlgHom`, `reducedBurauHeckeAlgHom`,
  `burauHeckeAlgHom_mul_burauColMatrix`, `burauHeckeAlgHom_braidHom`,
  `reducedBurauHeckeAlgHom_braidHom`, `reducedBurauHeckeAlgHom_jonesRelator_three`,
  `reducedBurauThreeTemperleyLiebHom`, `comp_toTemperleyLieb_eq_reducedBurauHeckeAlgHom_iff`,
  `reducedBurauHeckeAlgHom_four_jonesRelator_ne_zero`.
- **Block embeddings, trace, and eigenprojectors**: `submatrix_burau_castAdd_castLE`,
  `submatrix_burau_natAdd_natAdd`, `burau_castAdd_strandIncl_mul_natAdd_blocks`,
  `submatrix_reducedBurauCol_castAdd_castAdd`, `submatrix_reducedBurauCol_natAdd_natAdd`,
  `trace_burau_succ`, `burauGeomSum`, `burauTrivProj`, `burauRedProj`, `burauSplitEquiv`.
-/

public section

open TauCeti
open scoped Matrix

namespace TauCeti.KnotTheory

/-! ### Scalar base change along ring homomorphisms -/

section BaseChangeRing
variable {R S : Type*} [Ring R] [Ring S] {n : ℕ}
/-- Scalar base change for `burauCol` along a ring homomorphism $\varphi : R \to S$. -/
@[simp, grind =] theorem map_burauCol (φ : R →+* S) (t : R) (i : Fin (n - 1)) (k : Fin n) :
    φ (burauCol t i k) = burauCol (φ t) i k := by
  rw [burauCol_apply, burauCol_apply, map_sub]; split_ifs <;> simp

/-- Scalar base change for `burauRow` along a ring homomorphism $\varphi : R \to S$. -/
@[simp, grind =] theorem map_burauRow (φ : R →+* S) (i : Fin (n - 1)) (k : Fin n) :
    φ (burauRow R i k) = burauRow S i k := by
  rw [burauRow_apply, burauRow_apply, map_sub]; split_ifs <;> simp

/-- Scalar base change for an elementary unreduced Burau matrix along $\varphi : R \to S$. -/
@[simp, grind =] theorem map_burauMatrix (φ : R →+* S) (t : R) (i : Fin (n - 1)) :
    (burauMatrix t i).map φ = burauMatrix (φ t) i := by
  ext a b; rw [Matrix.map_apply, burauMatrix_apply, burauMatrix_apply, map_sub, map_mul,
    map_burauCol, map_burauRow]; split_ifs <;> simp

/-- Scalar base change for `burauColMatrix` along $\varphi : R \to S$. -/
@[simp, grind =] theorem map_burauColMatrix (φ : R →+* S) (n : ℕ) (t : R) :
    (burauColMatrix n t).map φ = burauColMatrix n (φ t) := by
  ext a i; rw [Matrix.map_apply, burauColMatrix_apply, burauColMatrix_apply, map_burauCol]

/-- Scalar base change for `burauCoordMatrix` along $\varphi : R \to S$. -/
@[simp, grind =] theorem map_burauCoordMatrix (φ : R →+* S) (n : ℕ) (t : R) :
    (burauCoordMatrix n t).map φ = burauCoordMatrix n (φ t) := by
  ext i a; rw [Matrix.map_apply, burauCoordMatrix_apply, burauCoordMatrix_apply]; split_ifs <;> simp

/-- Scalar base change for `reducedBurauColRow` along $\varphi : R \to S$. -/
@[simp, grind =] theorem map_reducedBurauColRow (φ : R →+* S) (t : R) (i j : Fin (n - 1)) :
    φ (reducedBurauColRow t i j) = reducedBurauColRow (φ t) i j := by
  rw [← burauRow_vecMul_burauColMatrix, ← burauRow_vecMul_burauColMatrix,
    vecMul_burauColMatrix_apply, vecMul_burauColMatrix_apply, dotProduct_burauCol,
    dotProduct_burauCol, map_sub, map_mul, map_burauRow, map_burauRow]

/-- Scalar base change for an elementary reduced Burau matrix along $\varphi : R \to S$. -/
@[simp, grind =] theorem map_reducedBurauColMatrix (φ : R →+* S) (t : R) (i : Fin (n - 1)) :
    (reducedBurauColMatrix t i).map φ = reducedBurauColMatrix (φ t) i := by
  ext a b; rw [Matrix.map_apply, reducedBurauColMatrix_apply, reducedBurauColMatrix_apply, map_sub,
    map_mul, map_reducedBurauColRow]; split_ifs <;> simp
end BaseChangeRing

section BaseChangeCommRing
variable {R S : Type*} [CommRing R] [CommRing S]
/-- Functoriality of the unreduced Burau representation in $\mathrm{GL}_n$ along $\varphi$. -/
@[simp] theorem map_burau (φ : R →+* S) (n : ℕ) (t : Rˣ) (b : BraidGroup n) :
    Matrix.GeneralLinearGroup.map φ (burau n t b) = burau n (Units.map φ.toMonoidHom t) b := by
  have h : (Matrix.GeneralLinearGroup.map φ).comp (burau n t) =
      burau n (Units.map φ.toMonoidHom t) :=
    BraidGroup.hom_ext fun i ↦ Units.ext <| by simp [map_burauMatrix]
  exact DFunLike.congr_fun h b

/-- Entrywise application of $\varphi : R \to S$ to the unreduced Burau matrix of a braid $b$. -/
@[simp, grind =] theorem map_coe_burau (φ : R →+* S) (n : ℕ) (t : Rˣ) (b : BraidGroup n) :
    (burau n t b : Matrix (Fin n) (Fin n) R).map φ =
      (burau n (Units.map φ.toMonoidHom t) b : Matrix (Fin n) (Fin n) S) :=
  congrArg Units.val (map_burau φ n t b)

/-- Entrywise scalar base change for `burau` when $\varphi(t) = t'$. -/
theorem map_coe_burau_of_eq (φ : R →+* S) (n : ℕ) {t : Rˣ} {t' : Sˣ} (ht : φ (t : R) = (t' : S))
    (b : BraidGroup n) : (burau n t b : Matrix (Fin n) (Fin n) R).map φ =
      (burau n t' b : Matrix (Fin n) (Fin n) S) := by
  have hu : Units.map φ.toMonoidHom t = t' := Units.ext ht; rw [map_coe_burau, hu]

/-- Functoriality of `reducedBurauCol` in $\mathrm{GL}_{n - 1}$ along $\varphi : R \to S$. -/
@[simp] theorem map_reducedBurauCol (φ : R →+* S) (n : ℕ) (t : Rˣ) (b : BraidGroup n) :
    Matrix.GeneralLinearGroup.map φ (reducedBurauCol n t b) =
      reducedBurauCol n (Units.map φ.toMonoidHom t) b := by
  have h : (Matrix.GeneralLinearGroup.map φ).comp (reducedBurauCol n t) =
      reducedBurauCol n (Units.map φ.toMonoidHom t) :=
    BraidGroup.hom_ext fun i ↦ Units.ext <| by simp [map_reducedBurauColMatrix]
  exact DFunLike.congr_fun h b

/-- Entrywise application of $\varphi : R \to S$ to the reduced Burau-column matrix of $b$. -/
theorem map_coe_reducedBurauCol (φ : R →+* S) (n : ℕ) (t : Rˣ) (b : BraidGroup n) :
    (reducedBurauCol n t b : Matrix (Fin (n - 1)) (Fin (n - 1)) R).map φ =
      (reducedBurauCol n (Units.map φ.toMonoidHom t) b : Matrix (Fin (n - 1)) (Fin (n - 1)) S) :=
  congrArg Units.val (map_reducedBurauCol φ n t b)

/-- Entrywise scalar base change for `reducedBurauCol` when $\varphi(t) = t'$. -/
theorem map_coe_reducedBurauCol_of_eq (φ : R →+* S) (n : ℕ) {t : Rˣ} {t' : Sˣ}
    (ht : φ (t : R) = (t' : S)) (b : BraidGroup n) :
    (reducedBurauCol n t b : Matrix (Fin (n - 1)) (Fin (n - 1)) R).map φ =
      (reducedBurauCol n t' b : Matrix (Fin (n - 1)) (Fin (n - 1)) S) := by
  have hu : Units.map φ.toMonoidHom t = t' := Units.ext ht; rw [map_coe_reducedBurauCol, hu]
end BaseChangeCommRing

/-! ### Quadratic relations and Iwahori–Hecke algebra factorizations -/

section HeckeAlgebra
variable {R : Type*} [CommRing R] {n : ℕ}
/-- Every elementary unreduced Burau matrix satisfies $B_i(t) B_i(t) = (1 - t) B_i(t) + t I_n$. -/
theorem burauMatrix_mul_self (t : R) (i : Fin (n - 1)) :
    burauMatrix t i * burauMatrix t i = (1 - t) • burauMatrix t i + t • 1 := by
  rw [burauMatrix_def]; exact one_sub_vecMulVec_mul_self t (burauRow_dotProduct_burauCol_self t i)

/-- Squared form of the quadratic relation $B_i(t)^2 = (1 - t) B_i(t) + t I_n$. -/
theorem burauMatrix_sq (t : R) (i : Fin (n - 1)) :
    burauMatrix t i ^ 2 = (1 - t) • burauMatrix t i + t • 1 := by rw [sq, burauMatrix_mul_self]

/-- Factored quadratic Cayley–Hamilton identity $(B_i(t) - I_n)(B_i(t) + t I_n) = 0$. -/
theorem burauMatrix_sub_one_mul_burauMatrix_add_smul_one (t : R) (i : Fin (n - 1)) :
    (burauMatrix t i - 1) * (burauMatrix t i + t • 1) = 0 := by
  simp only [sub_mul, mul_add, one_mul, mul_one, mul_smul_comm, burauMatrix_mul_self]
  ext a b; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring

/-- The Hecke-rescaled elementary unreduced Burau matrix $\widehat{B}_i(q) = q B_i(q^{-2})$. -/
def heckeBurauMatrix (q : Rˣ) (i : Fin (n - 1)) : Matrix (Fin n) (Fin n) R :=
  (q : R) • burauMatrix (((q⁻¹ ^ 2 : Rˣ) : R)) i

/-- Definitional formula for `heckeBurauMatrix`. -/
theorem heckeBurauMatrix_def (q : Rˣ) (i : Fin (n - 1)) :
    heckeBurauMatrix q i = (q : R) • burauMatrix (((q⁻¹ ^ 2 : Rˣ) : R)) i := (rfl)

/-- Entrywise formula for `heckeBurauMatrix q i`. -/
@[simp, grind =] theorem heckeBurauMatrix_apply (q : Rˣ) (i : Fin (n - 1)) (a b : Fin n) :
    heckeBurauMatrix q i a b = (q : R) * burauMatrix (((q⁻¹ ^ 2 : Rˣ) : R)) i a b := by
  rw [heckeBurauMatrix_def, Matrix.smul_apply, smul_eq_mul]

/-- The Hecke-rescaled elementary reduced Burau matrix $\widehat{\overline{B}}_i(q)$. -/
def heckeReducedBurauMatrix (q : Rˣ) (i : Fin (n - 1)) : Matrix (Fin (n - 1)) (Fin (n - 1)) R :=
  (q : R) • reducedBurauColMatrix (((q⁻¹ ^ 2 : Rˣ) : R)) i

/-- Definitional formula for `heckeReducedBurauMatrix`. -/
theorem heckeReducedBurauMatrix_def (q : Rˣ) (i : Fin (n - 1)) :
    heckeReducedBurauMatrix q i = (q : R) • reducedBurauColMatrix (((q⁻¹ ^ 2 : Rˣ) : R)) i := (rfl)

/-- Entrywise formula for `heckeReducedBurauMatrix q i`. -/
@[simp, grind =] theorem heckeReducedBurauMatrix_apply (q : Rˣ) (i a b : Fin (n - 1)) :
    heckeReducedBurauMatrix q i a b =
      (q : R) * reducedBurauColMatrix (((q⁻¹ ^ 2 : Rˣ) : R)) i a b := by
  rw [heckeReducedBurauMatrix_def, Matrix.smul_apply, smul_eq_mul]

/-- Quadratic Hecke relation $\widehat{B}_i(q)^2 = (q - q^{-1}) \widehat{B}_i(q) + I_n$. -/
theorem heckeBurauMatrix_mul_self (q : Rˣ) (i : Fin (n - 1)) :
    heckeBurauMatrix q i * heckeBurauMatrix q i = ((q : R) - ↑q⁻¹) • heckeBurauMatrix q i + 1 := by
  have hq : (q : R) * ↑q⁻¹ = 1 := q.mul_inv
  rw [heckeBurauMatrix_def, smul_mul_smul_comm, burauMatrix_mul_self, smul_add,
    smul_smul, smul_smul, smul_smul, Units.val_pow_eq_pow_val]; match_scalars <;> grind

/-- Adjacent braid relation for `heckeBurauMatrix`. -/
theorem heckeBurauMatrix_braid (q : Rˣ) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    heckeBurauMatrix q i * heckeBurauMatrix q j * heckeBurauMatrix q i =
      heckeBurauMatrix q j * heckeBurauMatrix q i * heckeBurauMatrix q j := by
  simp only [heckeBurauMatrix_def, smul_mul_assoc, mul_smul_comm, smul_smul, burauMatrix_braid _ h]

/-- Distant commutation relation for `heckeBurauMatrix`. -/
theorem heckeBurauMatrix_mul_comm (q : Rˣ) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    heckeBurauMatrix q i * heckeBurauMatrix q j = heckeBurauMatrix q j * heckeBurauMatrix q i := by
  simp only [heckeBurauMatrix_def, smul_mul_smul_comm, mul_comm (q : R), burauMatrix_mul_comm _ h]

/-- Quadratic Hecke relation for `heckeReducedBurauMatrix`. -/
theorem heckeReducedBurauMatrix_mul_self (q : Rˣ) (i : Fin (n - 1)) :
    heckeReducedBurauMatrix q i * heckeReducedBurauMatrix q i =
      ((q : R) - ↑q⁻¹) • heckeReducedBurauMatrix q i + 1 := by
  have hq : (q : R) * ↑q⁻¹ = 1 := q.mul_inv
  rw [heckeReducedBurauMatrix_def, smul_mul_smul_comm, reducedBurauColMatrix_mul_self,
    smul_add, smul_smul, smul_smul, smul_smul, Units.val_pow_eq_pow_val]; match_scalars <;> grind

/-- Adjacent braid relation for `heckeReducedBurauMatrix`. -/
theorem heckeReducedBurauMatrix_braid (q : Rˣ) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    heckeReducedBurauMatrix q i * heckeReducedBurauMatrix q j * heckeReducedBurauMatrix q i =
      heckeReducedBurauMatrix q j * heckeReducedBurauMatrix q i * heckeReducedBurauMatrix q j := by
  simp only [heckeReducedBurauMatrix_def, smul_mul_assoc, mul_smul_comm, smul_smul,
    reducedBurauColMatrix_braid _ h]

/-- Distant commutation relation for `heckeReducedBurauMatrix`. -/
theorem heckeReducedBurauMatrix_mul_comm (q : Rˣ) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    heckeReducedBurauMatrix q i * heckeReducedBurauMatrix q j =
      heckeReducedBurauMatrix q j * heckeReducedBurauMatrix q i := by
  simp only [heckeReducedBurauMatrix_def, smul_mul_smul_comm, mul_comm (q : R),
    reducedBurauColMatrix_mul_comm _ h]

/-- Unreduced Burau Iwahori–Hecke $R$-algebra representation $H_n(R, q) \to M_n(R)$. -/
def burauHeckeAlgHom (n : ℕ) (q : Rˣ) : TypeAHeckeAlgebra R q n →ₐ[R] Matrix (Fin n) (Fin n) R :=
  TypeAHeckeAlgebra.lift (heckeBurauMatrix q) (heckeBurauMatrix_mul_self q)
    (fun h ↦ heckeBurauMatrix_braid q (Or.inl h)) (fun h ↦ heckeBurauMatrix_mul_comm q (Or.inl h))

/-- Definitional unfolding of `burauHeckeAlgHom` via `TypeAHeckeAlgebra.lift`. -/
theorem burauHeckeAlgHom_def (n : ℕ) (q : Rˣ) :
    burauHeckeAlgHom n q = TypeAHeckeAlgebra.lift (heckeBurauMatrix q) (heckeBurauMatrix_mul_self q)
      (fun h ↦ heckeBurauMatrix_braid q (Or.inl h))
      (fun h ↦ heckeBurauMatrix_mul_comm q (Or.inl h)) := (rfl)

/-- Evaluation of `burauHeckeAlgHom n q` on the Hecke generator `T q i`. -/
@[simp, grind =] theorem burauHeckeAlgHom_T (n : ℕ) (q : Rˣ) (i : Fin (n - 1)) :
    burauHeckeAlgHom n q (TypeAHeckeAlgebra.T q i) = heckeBurauMatrix q i := by
  rw [burauHeckeAlgHom_def, TypeAHeckeAlgebra.lift_T]

/-- Reduced Burau Iwahori–Hecke $R$-algebra representation $H_n(R, q) \to M_{n - 1}(R)$. -/
def reducedBurauHeckeAlgHom (n : ℕ) (q : Rˣ) :
    TypeAHeckeAlgebra R q n →ₐ[R] Matrix (Fin (n - 1)) (Fin (n - 1)) R :=
  TypeAHeckeAlgebra.lift (heckeReducedBurauMatrix q) (heckeReducedBurauMatrix_mul_self q)
    (fun h ↦ heckeReducedBurauMatrix_braid q (Or.inl h))
    (fun h ↦ heckeReducedBurauMatrix_mul_comm q (Or.inl h))

/-- Definitional unfolding of `reducedBurauHeckeAlgHom` via `TypeAHeckeAlgebra.lift`. -/
theorem reducedBurauHeckeAlgHom_def (n : ℕ) (q : Rˣ) :
    reducedBurauHeckeAlgHom n q =
      TypeAHeckeAlgebra.lift (heckeReducedBurauMatrix q) (heckeReducedBurauMatrix_mul_self q)
        (fun h ↦ heckeReducedBurauMatrix_braid q (Or.inl h))
        (fun h ↦ heckeReducedBurauMatrix_mul_comm q (Or.inl h)) := (rfl)

/-- Evaluation of `reducedBurauHeckeAlgHom n q` on the Hecke generator `T q i`. -/
@[simp, grind =] theorem reducedBurauHeckeAlgHom_T (n : ℕ) (q : Rˣ) (i : Fin (n - 1)) :
    reducedBurauHeckeAlgHom n q (TypeAHeckeAlgebra.T q i) = heckeReducedBurauMatrix q i := by
  rw [reducedBurauHeckeAlgHom_def, TypeAHeckeAlgebra.lift_T]

/-- `burauColMatrix` intertwines `burauHeckeAlgHom` and `reducedBurauHeckeAlgHom` on $H_n(R, q)$. -/
theorem burauHeckeAlgHom_mul_burauColMatrix (n : ℕ) (q : Rˣ) (x : TypeAHeckeAlgebra R q n) :
    burauHeckeAlgHom n q x * burauColMatrix n (((q⁻¹ ^ 2 : Rˣ) : R)) =
      burauColMatrix n (((q⁻¹ ^ 2 : Rˣ) : R)) * reducedBurauHeckeAlgHom n q x := by
  have hmem : x ∈ Algebra.adjoin R (Set.range (TypeAHeckeAlgebra.T (n := n) q)) :=
    by rw [TypeAHeckeAlgebra.adjoin_range_T]; trivial
  induction hmem using Algebra.adjoin_induction with
  | mem _ hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [burauHeckeAlgHom_T, reducedBurauHeckeAlgHom_T, heckeBurauMatrix_def,
      heckeReducedBurauMatrix_def, Matrix.smul_mul, Matrix.mul_smul, burauMatrix_mul_burauColMatrix]
  | algebraMap _ => simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul]
  | add _ _ _ _ hy hz => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hy, hz]
  | mul _ _ _ _ hy hz =>
    rw [map_mul, map_mul, Matrix.mul_assoc, hz, ← Matrix.mul_assoc, hy, Matrix.mul_assoc]

private theorem algHom_braidHom_eq_smul {α : Type*} [Fintype α] [DecidableEq α] {q : Rˣ}
    (Φ : TypeAHeckeAlgebra R q n →ₐ[R] Matrix α α R) (ρ : BraidGroup n →* GL α R)
    (hgen : ∀ i : Fin (n - 1),
      Φ (TypeAHeckeAlgebra.T q i) = (q : R) • (ρ (BraidGroup.sigma i) : Matrix α α R))
    (b : BraidGroup n) :
    Φ (TypeAHeckeAlgebra.braidHom R q n b : TypeAHeckeAlgebra R q n) =
      ((q ^ Multiplicative.toAdd (ArtinGroup.exponentSum _ b) : Rˣ) : R) •
        (ρ b : Matrix α α R) := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i => simpa using hgen i
  | one => simp
  | mul b c hb hc =>
    simp only [map_mul, Units.val_mul, hb, hc, toAdd_mul, zpow_add, smul_mul_smul_comm]
  | inv b hb =>
    rw [map_inv, map_inv, toAdd_inv, zpow_neg, ← MonoidHom.coe_ofClass Φ, ← Units.coe_map_inv]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [Units.coe_map, MonoidHom.coe_ofClass, hb, smul_mul_smul_comm, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel,
      map_one, Units.val_one]

/-- Specialization of `burauHeckeAlgHom` along `braidHom` at $t = q^{-2}$. -/
theorem burauHeckeAlgHom_braidHom (n : ℕ) (q : Rˣ) (b : BraidGroup n) :
    burauHeckeAlgHom n q (TypeAHeckeAlgebra.braidHom R q n b : TypeAHeckeAlgebra R q n) =
      ((q ^ Multiplicative.toAdd (ArtinGroup.exponentSum _ b) : Rˣ) : R) •
        (burau n (q⁻¹ ^ 2) b : Matrix (Fin n) (Fin n) R) :=
  algHom_braidHom_eq_smul (burauHeckeAlgHom n q) (burau n (q⁻¹ ^ 2))
    (fun i ↦ by rw [burauHeckeAlgHom_T, burau_sigma, coe_burauGL, heckeBurauMatrix_def]) b

/-- Specialization of `reducedBurauHeckeAlgHom` along `braidHom` at $t = q^{-2}$. -/
theorem reducedBurauHeckeAlgHom_braidHom (n : ℕ) (q : Rˣ) (b : BraidGroup n) :
    reducedBurauHeckeAlgHom n q (TypeAHeckeAlgebra.braidHom R q n b : TypeAHeckeAlgebra R q n) =
      ((q ^ Multiplicative.toAdd (ArtinGroup.exponentSum _ b) : Rˣ) : R) •
        (reducedBurauCol n (q⁻¹ ^ 2) b : Matrix (Fin (n - 1)) (Fin (n - 1)) R) :=
  algHom_braidHom_eq_smul (reducedBurauHeckeAlgHom n q) (reducedBurauCol n (q⁻¹ ^ 2))
    (fun i ↦ by rw [reducedBurauHeckeAlgHom_T, coe_reducedBurauCol_sigma,
      heckeReducedBurauMatrix_def]) b
end HeckeAlgebra

/-! ### Three-strand Temperley–Lieb factorization and four-strand obstruction -/

section TemperleyLieb
variable {R : Type*} [CommRing R]
private theorem heckeReducedBurau_three_add_inv_eq_vecMulVec (q : Rˣ) {i j : Fin (3 - 1)}
    (hij : i ≠ j) :
    heckeReducedBurauMatrix (n := 3) q i + (↑q⁻¹ : R) • 1 = Matrix.vecMulVec
      (fun a ↦ if a = i then -(q : R) * reducedBurauColRow (((q⁻¹ ^ 2 : Rˣ) : R)) i j
        else (q : R) + ↑q⁻¹) (Pi.single j 1) := by
  have hq : (q : R) * ↑q⁻¹ = 1 := q.mul_inv
  have hfin (x : Fin (3 - 1)) : x = i ∨ x = j := by omega
  ext a b; rw [Matrix.add_apply, Matrix.smul_apply, heckeReducedBurauMatrix_def, Matrix.smul_apply,
    reducedBurauColMatrix_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Pi.single_apply]
  simp only [smul_eq_mul]; rcases hfin a with rfl | rfl <;> rcases hfin b with rfl | rfl
  · simp only [↓reduceIte, hij, reducedBurauColRow_self, Units.val_pow_eq_pow_val]; grind
  · simp [hij]
  · simp [hij, hij.symm]
  · simp [hij.symm]

/-- Quadratic Temperley–Lieb law $U_i^2 = (q + q^{-1}) U_i$ for shifted reduced generators. -/
theorem heckeReducedBurauMatrix_add_inv_mul_self {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) :
    (heckeReducedBurauMatrix q i + (↑q⁻¹ : R) • 1) *
      (heckeReducedBurauMatrix q i + (↑q⁻¹ : R) • 1) =
      ((q : R) + ↑q⁻¹) • (heckeReducedBurauMatrix q i + (↑q⁻¹ : R) • 1) := by
  have h := map_mul (reducedBurauHeckeAlgHom n q)
    (TypeAHeckeAlgebra.T q i + algebraMap R _ (↑q⁻¹ : R))
    (TypeAHeckeAlgebra.T q i + algebraMap R _ (↑q⁻¹ : R))
  rw [TypeAHeckeAlgebra.T_add_algebraMap_mul_self, map_smul, map_add,
    reducedBurauHeckeAlgHom_T, AlgHom.commutes, Algebra.algebraMap_eq_smul_one] at h; exact h.symm

/-- Three-strand adjacent cubic law $U_i U_j U_i = U_i$ for `heckeReducedBurauMatrix`. -/
theorem heckeReducedBurauMatrix_three_add_inv_adjacent (q : Rˣ) {i j : Fin (3 - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (heckeReducedBurauMatrix (n := 3) q i + (↑q⁻¹ : R) • 1) *
      (heckeReducedBurauMatrix (n := 3) q j + (↑q⁻¹ : R) • 1) *
      (heckeReducedBurauMatrix (n := 3) q i + (↑q⁻¹ : R) • 1) =
      heckeReducedBurauMatrix (n := 3) q i + (↑q⁻¹ : R) • 1 := by
  have hq : (q : R) * ↑q⁻¹ = 1 := q.mul_inv
  have hij : i ≠ j := by rcases h with h | h <;> omega
  have hprod : (-(q : R) * reducedBurauColRow (((q⁻¹ ^ 2 : Rˣ) : R)) j i) *
      (-(q : R) * reducedBurauColRow (((q⁻¹ ^ 2 : Rˣ) : R)) i j) = 1 := by
    rcases h with h | h
    · rw [reducedBurauColRow_of_succ _ h, reducedBurauColRow_of_succ_rev _ h,
        Units.val_pow_eq_pow_val]; grind
    · rw [reducedBurauColRow_of_succ_rev _ h, reducedBurauColRow_of_succ _ h,
        Units.val_pow_eq_pow_val]; grind
  rw [heckeReducedBurau_three_add_inv_eq_vecMulVec q hij,
    heckeReducedBurau_three_add_inv_eq_vecMulVec q hij.symm,
    Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, smul_mul_assoc,
    Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, smul_smul]
  simp only [single_dotProduct, one_mul, ↓reduceIte, hprod, one_smul]

/-- On three strands, `reducedBurauHeckeAlgHom 3 q` annihilates Jones's cubic relator. -/
theorem reducedBurauHeckeAlgHom_jonesRelator_three (q : Rˣ) {i j : Fin (3 - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    reducedBurauHeckeAlgHom 3 q (TypeAHeckeAlgebra.jonesRelator q i j) = 0 := by
  rw [TypeAHeckeAlgebra.jonesRelator_eq_smul, map_smul, map_sub, map_mul, map_mul]
  have hgen (k : Fin (3 - 1)) :
      reducedBurauHeckeAlgHom 3 q (TypeAHeckeAlgebra.T q k + algebraMap R _ (↑q⁻¹ : R)) =
        heckeReducedBurauMatrix q k + (↑q⁻¹ : R) • 1 := by
    rw [map_add, reducedBurauHeckeAlgHom_T, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  rw [hgen i, hgen j, heckeReducedBurauMatrix_three_add_inv_adjacent q h, sub_self, smul_zero]

/-- Three-strand Temperley–Lieb representation $\mathrm{TL}_3(R, q + q^{-1}) \to M_2(R)$. -/
def reducedBurauThreeTemperleyLiebHom (q : Rˣ) :
    TemperleyLieb R ((q : R) + ↑q⁻¹) 3 →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  TemperleyLieb.lift (fun i ↦ heckeReducedBurauMatrix (n := 3) q i + (↑q⁻¹ : R) • 1)
    (heckeReducedBurauMatrix_add_inv_mul_self q)
    (fun h ↦ heckeReducedBurauMatrix_three_add_inv_adjacent q h) (fun h ↦ by omega)

/-- Definitional unfolding of `reducedBurauThreeTemperleyLiebHom` via `TemperleyLieb.lift`. -/
theorem reducedBurauThreeTemperleyLiebHom_def (q : Rˣ) :
    reducedBurauThreeTemperleyLiebHom q =
      TemperleyLieb.lift (fun i ↦ heckeReducedBurauMatrix (n := 3) q i + (↑q⁻¹ : R) • 1)
        (heckeReducedBurauMatrix_add_inv_mul_self q)
        (fun h ↦ heckeReducedBurauMatrix_three_add_inv_adjacent q h) (fun h ↦ by omega) := (rfl)

/-- Evaluation of `reducedBurauThreeTemperleyLiebHom q` on the Temperley–Lieb generator
`TemperleyLieb.e (q + q⁻¹) i`. -/
@[simp, grind =] theorem reducedBurauThreeTemperleyLiebHom_e (q : Rˣ) (i : Fin (3 - 1)) :
    reducedBurauThreeTemperleyLiebHom q (TemperleyLieb.e ((q : R) + ↑q⁻¹) i) =
      heckeReducedBurauMatrix (n := 3) q i + (↑q⁻¹ : R) • 1 := by
  rw [reducedBurauThreeTemperleyLiebHom_def, TemperleyLieb.lift_e]

/-- Factorization of `reducedBurauHeckeAlgHom 3 q` through `toTemperleyLieb 3 rfl`. -/
theorem reducedBurauThreeTemperleyLiebHom_comp_toTemperleyLieb (q : Rˣ) :
    (reducedBurauThreeTemperleyLiebHom q).comp (TypeAHeckeAlgebra.toTemperleyLieb 3 rfl) =
      reducedBurauHeckeAlgHom 3 q := by
  refine TypeAHeckeAlgebra.hom_ext fun i ↦ ?_
  rw [AlgHom.comp_apply, TypeAHeckeAlgebra.toTemperleyLieb_T, map_sub,
    reducedBurauThreeTemperleyLiebHom_e, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    add_sub_cancel_right, reducedBurauHeckeAlgHom_T]

/-- Applied form of the three-strand Temperley–Lieb factorization on any Hecke algebra element. -/
@[simp] theorem reducedBurauThreeTemperleyLiebHom_toTemperleyLieb
    (q : Rˣ) (x : TypeAHeckeAlgebra R q 3) :
    reducedBurauThreeTemperleyLiebHom q (TypeAHeckeAlgebra.toTemperleyLieb 3 rfl x) =
      reducedBurauHeckeAlgHom 3 q x :=
  DFunLike.congr_fun (reducedBurauThreeTemperleyLiebHom_comp_toTemperleyLieb q) x

/-- Uniqueness of `reducedBurauThreeTemperleyLiebHom` along `toTemperleyLieb 3 rfl`. -/
theorem comp_toTemperleyLieb_eq_reducedBurauHeckeAlgHom_iff (q : Rˣ)
    (F : TemperleyLieb R ((q : R) + ↑q⁻¹) 3 →ₐ[R] Matrix (Fin 2) (Fin 2) R) :
    F.comp (TypeAHeckeAlgebra.toTemperleyLieb 3 rfl) = reducedBurauHeckeAlgHom 3 q ↔
      F = reducedBurauThreeTemperleyLiebHom q := by
  refine ⟨fun hF ↦ TemperleyLieb.hom_ext fun i ↦ ?_,
    fun hF ↦ hF ▸ reducedBurauThreeTemperleyLiebHom_comp_toTemperleyLieb q⟩
  calc F (TemperleyLieb.e ((q : R) + ↑q⁻¹) i)
      = F (TypeAHeckeAlgebra.toTemperleyLieb 3 rfl
          (TypeAHeckeAlgebra.T q i + algebraMap R _ (↑q⁻¹ : R))) := by
        rw [TypeAHeckeAlgebra.toTemperleyLieb_T_add_algebraMap]
    _ = reducedBurauHeckeAlgHom 3 q (TypeAHeckeAlgebra.T q i + algebraMap R _ (↑q⁻¹ : R)) :=
        DFunLike.congr_fun hF _
    _ = reducedBurauThreeTemperleyLiebHom q (TemperleyLieb.e ((q : R) + ↑q⁻¹) i) := by
        rw [map_add, reducedBurauHeckeAlgHom_T, AlgHom.commutes,
          Algebra.algebraMap_eq_smul_one, reducedBurauThreeTemperleyLiebHom_e]

/-- Four-strand Temperley–Lieb obstruction over $\mathbb{Z}$ at $q = 1$. -/
theorem reducedBurauHeckeAlgHom_four_jonesRelator_ne_zero :
    reducedBurauHeckeAlgHom 4 (1 : ℤˣ)
      (TypeAHeckeAlgebra.jonesRelator (1 : ℤˣ) (0 : Fin (4 - 1)) (1 : Fin (4 - 1))) ≠ 0 := by
  intro h; have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M 0 2) h
  rw [TypeAHeckeAlgebra.jonesRelator_eq_smul, map_smul, map_sub, map_mul, map_mul] at hentry
  have hgen (k : Fin (4 - 1)) : reducedBurauHeckeAlgHom 4 (1 : ℤˣ)
      (TypeAHeckeAlgebra.T (1 : ℤˣ) k + algebraMap ℤ _ ((↑(1 : ℤˣ)⁻¹ : ℤ))) =
      reducedBurauColMatrix (n := 4) (1 : ℤ) k + 1 := by
    rw [map_add, reducedBurauHeckeAlgHom_T, heckeReducedBurauMatrix_def, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one]; simp
  have hsum (M N : Matrix (Fin (4 - 1)) (Fin (4 - 1)) ℤ) (a b : Fin (4 - 1)) :
      (M * N) a b = M a 0 * N 0 b + M a 1 * N 1 b + M a 2 * N 2 b := by
    rw [Matrix.mul_apply]; exact Fin.sum_univ_three fun k ↦ M a k * N k b
  rw [hgen 0, hgen 1] at hentry
  simp only [Units.val_one, one_pow, one_smul, Matrix.zero_apply] at hentry
  rw [Matrix.sub_apply, hsum, hsum, hsum, hsum] at hentry
  have r01 : reducedBurauColRow (n := 4) (1 : ℤ) 0 1 = -1 := reducedBurauColRow_of_succ 1 rfl
  have r02 : reducedBurauColRow (n := 4) (1 : ℤ) 0 2 = 0 :=
    reducedBurauColRow_of_not_adjacent 1 (Or.inl (by decide))
  have r10 : reducedBurauColRow (n := 4) (1 : ℤ) 1 0 = -1 := reducedBurauColRow_of_succ_rev 1 rfl
  have r12 : reducedBurauColRow (n := 4) (1 : ℤ) 1 2 = -1 := reducedBurauColRow_of_succ 1 rfl
  simp only [Matrix.add_apply, Matrix.one_apply, reducedBurauColMatrix_apply, Fin.isValue,
    reducedBurauColRow_self, r01, r02, r10, r12] at hentry
  revert hentry; decide
end TemperleyLieb

/-! ### Block strand embeddings in unreduced and reduced coordinates -/

section BlockEmbeddings
variable {R : Type*} [CommRing R] {n m : ℕ}
private theorem fin_split_props {a b c : ℕ} (hc : a + b = c) :
    let e₁ : Fin a → Fin c := Fin.castLE (by omega)
    let e₂ : Fin b → Fin c := Fin.cast hc ∘ Fin.natAdd a
    Function.Injective e₁ ∧ Function.Injective e₂ ∧ (∀ x y, e₁ x ≠ e₂ y) ∧
      ∀ z : Fin c, (∃ x, z = e₁ x) ∨ (∃ y, z = e₂ y) :=
  ⟨Fin.castLE_injective _, (Fin.castOrderIso hc).injective.comp (Fin.natAdd_injective b a),
    fun x y h ↦ by have hv := congrArg Fin.val h; have := x.isLt; simp at hv; omega,
    fun z ↦ if hz : (z : ℕ) < a then Or.inl ⟨⟨z, hz⟩, Fin.ext rfl⟩
      else Or.inr ⟨⟨(z : ℕ) - a, by omega⟩, Fin.ext (by simp; omega)⟩⟩

private theorem mul_submatrix_of_split {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e₁ : β → α) (e₂ : γ → α) (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    (hdisj : ∀ b c, e₁ b ≠ e₂ c) (hsurj : ∀ x : α, (∃ b, x = e₁ b) ∨ (∃ c, x = e₂ c))
    (M N : Matrix α α R) :
    (M * N).submatrix e₁ e₁ = M.submatrix e₁ e₁ * N.submatrix e₁ e₁ +
        M.submatrix e₁ e₂ * N.submatrix e₂ e₁ ∧
      (M * N).submatrix e₂ e₁ = M.submatrix e₂ e₁ * N.submatrix e₁ e₁ +
        M.submatrix e₂ e₂ * N.submatrix e₂ e₁ ∧
      (M * N).submatrix e₂ e₂ = M.submatrix e₂ e₁ * N.submatrix e₁ e₂ +
        M.submatrix e₂ e₂ * N.submatrix e₂ e₂ := by
  have hsum (f : α → R) : ∑ x : α, f x = (∑ b : β, f (e₁ b)) + ∑ c : γ, f (e₂ c) := by
    let equiv : β ⊕ γ ≃ α := Equiv.ofBijective (Sum.elim e₁ e₂)
      ⟨fun | Sum.inl b₁, Sum.inl b₂, h => congrArg Sum.inl (he₁ h)
           | Sum.inl b₁, Sum.inr c₂, h => absurd h (hdisj b₁ c₂)
           | Sum.inr c₁, Sum.inl b₂, h => absurd h.symm (hdisj b₂ c₁)
           | Sum.inr c₁, Sum.inr c₂, h => congrArg Sum.inr (he₂ h),
       fun x ↦ (hsurj x).elim (fun ⟨b, hb⟩ ↦ ⟨Sum.inl b, hb.symm⟩)
         (fun ⟨c, hc⟩ ↦ ⟨Sum.inr c, hc.symm⟩)⟩
    rw [← equiv.sum_comp, Fintype.sum_sum_type]; rfl
  refine ⟨?_, ?_, ?_⟩ <;> {
    ext i j; simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply]; exact hsum _ }

private theorem right_cancel_gl {β γ : Type*} [Fintype β] [DecidableEq β] {k : ℕ}
    (π : BraidGroup k →* GL β R) (b : BraidGroup k) {X Y : Matrix γ β R}
    (h : X * (π b : Matrix β β R) = Y) : X = Y * (π b⁻¹ : Matrix β β R) := by
  calc X = (X * (π b : Matrix β β R)) * (π b⁻¹ : Matrix β β R) := by
        rw [Matrix.mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
          Units.val_one, Matrix.mul_one]
    _ = Y * (π b⁻¹ : Matrix β β R) := by rw [h]

private theorem braid_blockTriangular_of_split {k : ℕ} {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (e₁ : β → α) (e₂ : γ → α) (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    (hdisj : ∀ b c, e₁ b ≠ e₂ c) (hsurj : ∀ x : α, (∃ b, x = e₁ b) ∨ (∃ c, x = e₂ c))
    (ρ : BraidGroup k →* GL α R) (π₁ : BraidGroup k →* GL β R) (π₂ : BraidGroup k →* GL γ R)
    (hgen₁₁ : ∀ i, (ρ (BraidGroup.sigma i) : Matrix α α R).submatrix e₁ e₁ =
      (π₁ (BraidGroup.sigma i) : Matrix β β R))
    (hgen₂₁ : ∀ i, (ρ (BraidGroup.sigma i) : Matrix α α R).submatrix e₂ e₁ = 0)
    (hgen₂₂ : ∀ i, (ρ (BraidGroup.sigma i) : Matrix α α R).submatrix e₂ e₂ =
      (π₂ (BraidGroup.sigma i) : Matrix γ γ R)) (b : BraidGroup k) :
    (ρ b : Matrix α α R).submatrix e₁ e₁ = (π₁ b : Matrix β β R) ∧
      (ρ b : Matrix α α R).submatrix e₂ e₁ = 0 ∧
      (ρ b : Matrix α α R).submatrix e₂ e₂ = (π₂ b : Matrix γ γ R) := by
  have ho₂₁ : (1 : Matrix α α R).submatrix e₂ e₁ = 0 := by
    ext x y; exact Matrix.one_apply_ne (fun h ↦ hdisj y x h.symm)
  induction b using BraidGroup.sigma_induction_on with
  | sigma i => exact ⟨hgen₁₁ i, hgen₂₁ i, hgen₂₂ i⟩
  | one =>
    simpa only [map_one, Units.val_one] using
      ⟨Matrix.submatrix_one _ he₁, ho₂₁, Matrix.submatrix_one _ he₂⟩
  | mul b c hb hc =>
    rcases hb with ⟨hb₁₁, hb₂₁, hb₂₂⟩; rcases hc with ⟨hc₁₁, hc₂₁, hc₂₂⟩
    obtain ⟨hm₁₁, hm₂₁, hm₂₂⟩ :=
      mul_submatrix_of_split e₁ e₂ he₁ he₂ hdisj hsurj (ρ b : Matrix α α R) (ρ c : Matrix α α R)
    simp only [map_mul, Units.val_mul]
    rw [hm₁₁, hm₂₁, hm₂₂, hb₁₁, hb₂₁, hb₂₂, hc₁₁, hc₂₁, hc₂₂]; simp
  | inv b hb =>
    rcases hb with ⟨hb₁₁, hb₂₁, hb₂₂⟩
    have hprod : (ρ b⁻¹ : Matrix α α R) * (ρ b : Matrix α α R) = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    obtain ⟨hm₁₁, hm₂₁, hm₂₂⟩ :=
      mul_submatrix_of_split e₁ e₂ he₁ he₂ hdisj hsurj (ρ b⁻¹ : Matrix α α R) (ρ b : Matrix α α R)
    rw [hprod, hb₁₁, hb₂₁, Matrix.mul_zero, add_zero, Matrix.submatrix_one _ he₁] at hm₁₁
    rw [hprod, hb₁₁, hb₂₁, Matrix.mul_zero, add_zero, ho₂₁] at hm₂₁
    have hinv₂₁ : (ρ b⁻¹ : Matrix α α R).submatrix e₂ e₁ = 0 := by
      simpa using right_cancel_gl π₁ b hm₂₁.symm
    rw [hprod, hinv₂₁, hb₂₂, Matrix.zero_mul, zero_add, Matrix.submatrix_one _ he₂] at hm₂₂
    exact ⟨by simpa using right_cancel_gl π₁ b hm₁₁.symm, hinv₂₁,
      by simpa using right_cancel_gl π₂ b hm₂₂.symm⟩

private theorem burau_blockDiag_of_shift {k l d : ℕ}
    (t : Rˣ) (φ : BraidGroup (k + 1) →* BraidGroup l) (g : Fin k → Fin (l - 1))
    (e₁ : Fin (k + 1) → Fin l) (e₂ : Fin d → Fin l) (he₁ : Function.Injective e₁)
    (he₂ : Function.Injective e₂) (hdisj : ∀ x y, e₁ x ≠ e₂ y)
    (hsurj : ∀ z : Fin l, (∃ x, z = e₁ x) ∨ (∃ y, z = e₂ y))
    (hφ : ∀ i : Fin k, φ (BraidGroup.sigma i) = BraidGroup.sigma (g i))
    (hs : ∀ i u, e₁ u = BraidGroup.strand (g i) ↔ u = BraidGroup.strand (n := k + 1) i)
    (hss : ∀ i u, e₁ u = BraidGroup.strandSucc (g i) ↔ u = BraidGroup.strandSucc (n := k + 1) i)
    (he₂_ne : ∀ i y, e₂ y ≠ BraidGroup.strand (g i) ∧ e₂ y ≠ BraidGroup.strandSucc (g i))
    (b : BraidGroup (k + 1)) :
    (burau l t (φ b) : Matrix (Fin l) (Fin l) R).submatrix e₁ e₁ =
        (burau (k + 1) t b : Matrix (Fin (k + 1)) (Fin (k + 1)) R) ∧
      (burau l t (φ b) : Matrix (Fin l) (Fin l) R).submatrix e₁ e₂ = 0 ∧
      (burau l t (φ b) : Matrix (Fin l) (Fin l) R).submatrix e₂ e₁ = 0 ∧
      (burau l t (φ b) : Matrix (Fin l) (Fin l) R).submatrix e₂ e₂ = 1 := by
  have hgen₁₁ (i : Fin (k + 1 - 1)) :
      ((burau l t).comp φ (BraidGroup.sigma i) : Matrix (Fin l) (Fin l) R).submatrix e₁ e₁ =
        (burau (k + 1) t (BraidGroup.sigma i) : Matrix _ _ R) := by
    ext x y; simp [hφ i, burauMatrix_apply, burauCol_apply, burauRow_apply, he₁.eq_iff, hs i, hss i]
  have hgen₁₂ (i : Fin (k + 1 - 1)) :
      ((burau l t).comp φ (BraidGroup.sigma i) : Matrix (Fin l) (Fin l) R).submatrix e₁ e₂ = 0 := by
    ext x y; obtain ⟨hy1, hy2⟩ := he₂_ne i y
    simp [hφ i, burauMatrix_apply, burauRow_apply, hdisj x y, hy1, hy2]
  have hgen₂₁ (i : Fin (k + 1 - 1)) :
      ((burau l t).comp φ (BraidGroup.sigma i) : Matrix (Fin l) (Fin l) R).submatrix e₂ e₁ = 0 := by
    ext x y; obtain ⟨hx1, hx2⟩ := he₂_ne i x
    simp only [MonoidHom.comp_apply, hφ i, burau_sigma, coe_burauGL, Matrix.submatrix_apply,
      Matrix.zero_apply, burauMatrix_apply_of_ne _ _ hx1 hx2,
      ite_eq_right (fun h : e₂ x = e₁ y ↦ hdisj y x h.symm)]
  have hgen₂₂ (i : Fin (k + 1 - 1)) :
      ((burau l t).comp φ (BraidGroup.sigma i) : Matrix (Fin l) (Fin l) R).submatrix e₂ e₂ = 1 := by
    ext x y; obtain ⟨hx1, hx2⟩ := he₂_ne i x
    simp [hφ i, burauMatrix_apply_of_ne _ _ hx1 hx2, Matrix.one_apply, he₂.eq_iff]
  obtain ⟨h₁₁, h₂₁, h₂₂⟩ := braid_blockTriangular_of_split e₁ e₂ he₁ he₂ hdisj hsurj
    ((burau l t).comp φ) (burau (k + 1) t) 1 hgen₁₁ hgen₂₁ (fun i ↦ by simpa using hgen₂₂ i) b
  obtain ⟨_, h₁₂, _⟩ := braid_blockTriangular_of_split e₂ e₁ he₂ he₁ (fun y x h ↦ hdisj x y h.symm)
    (fun z ↦ (hsurj z).symm) ((burau l t).comp φ) 1 (burau (k + 1) t)
    (fun i ↦ by simpa using hgen₂₂ i) hgen₁₂ hgen₁₁ b
  exact ⟨h₁₁, h₁₂, h₂₁, by simpa using h₂₂⟩

private theorem burau_castAdd_blocks (t : Rˣ) (m : ℕ) (b : BraidGroup (n + 1)) :
    let M : Matrix _ _ R := burau (n + m + 1) t (BraidGroup.castAdd m b)
    let e₁ : Fin (n + 1) → Fin (n + m + 1) := Fin.castLE (by omega)
    let e₂ : Fin m → Fin (n + m + 1) := Fin.cast (Nat.add_right_comm n 1 m) ∘ Fin.natAdd (n + 1)
    M.submatrix e₁ e₁ = burau (n + 1) t b ∧ M.submatrix e₁ e₂ = 0 ∧
      M.submatrix e₂ e₁ = 0 ∧ M.submatrix e₂ e₂ = 1 := by
  obtain ⟨he₁, he₂, hdisj, hsurj⟩ := fin_split_props (Nat.add_right_comm n 1 m)
  exact burau_blockDiag_of_shift t (BraidGroup.castAdd m) (Fin.castAdd m) _ _ he₁ he₂ hdisj hsurj
    (BraidGroup.castAdd_sigma m) (fun i u ↦ by simp [Fin.ext_iff, BraidGroup.val_strand])
    (fun i u ↦ by simp [Fin.ext_iff, BraidGroup.val_strandSucc])
    (fun i y ↦ by have := i.isLt; simp [Fin.ext_iff, BraidGroup.val_strand,
      BraidGroup.val_strandSucc]; omega) b

/-- Top-left $(n + 1) \times (n + 1)$ block of `burau` on `BraidGroup.castAdd m b`. -/
@[simp] theorem submatrix_burau_castAdd_castLE (t : Rˣ) (m : ℕ) (b : BraidGroup (n + 1)) :
    (burau (n + m + 1) t (BraidGroup.castAdd m b) : Matrix _ _ R).submatrix
      (Fin.castLE (by omega) : Fin (n + 1) → Fin (n + m + 1))
      (Fin.castLE (by omega) : Fin (n + 1) → Fin (n + m + 1)) =
      (burau (n + 1) t b : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := (burau_castAdd_blocks t m b).1

/-- Top-right $(n + 1) \times m$ zero block of `burau` on `BraidGroup.castAdd m b`. -/
@[simp] theorem submatrix_burau_castAdd_castLE_natAdd (t : Rˣ) (m : ℕ) (b : BraidGroup (n + 1)) :
    (burau (n + m + 1) t (BraidGroup.castAdd m b) : Matrix _ _ R).submatrix
      (Fin.castLE (by omega) : Fin (n + 1) → Fin (n + m + 1))
      (Fin.cast (Nat.add_right_comm n 1 m) ∘ Fin.natAdd (n + 1) : Fin m → Fin (n + m + 1)) = 0 :=
  (burau_castAdd_blocks t m b).2.1

/-- Bottom-left $m \times (n + 1)$ zero block of `burau` on `BraidGroup.castAdd m b`. -/
@[simp] theorem submatrix_burau_castAdd_natAdd_castLE (t : Rˣ) (m : ℕ) (b : BraidGroup (n + 1)) :
    (burau (n + m + 1) t (BraidGroup.castAdd m b) : Matrix _ _ R).submatrix
      (Fin.cast (Nat.add_right_comm n 1 m) ∘ Fin.natAdd (n + 1) : Fin m → Fin (n + m + 1))
      (Fin.castLE (by omega) : Fin (n + 1) → Fin (n + m + 1)) = 0 :=
  (burau_castAdd_blocks t m b).2.2.1

/-- Bottom-right $m \times m$ identity block of `burau` on `BraidGroup.castAdd m b`. -/
@[simp] theorem submatrix_burau_castAdd_natAdd (t : Rˣ) (m : ℕ) (b : BraidGroup (n + 1)) :
    (burau (n + m + 1) t (BraidGroup.castAdd m b) : Matrix _ _ R).submatrix
      (Fin.cast (Nat.add_right_comm n 1 m) ∘ Fin.natAdd (n + 1) : Fin m → Fin (n + m + 1))
      (Fin.cast (Nat.add_right_comm n 1 m) ∘ Fin.natAdd (n + 1)) = 1 :=
  (burau_castAdd_blocks t m b).2.2.2

private theorem burau_natAdd_blocks (t : Rˣ) (n : ℕ) (c : BraidGroup (m + 1)) :
    let M : Matrix _ _ R := burau (n + m + 1) t (BraidGroup.natAdd n c)
    let e₁ : Fin (m + 1) → Fin (n + m + 1) := Fin.natAdd n
    let e₂ : Fin n → Fin (n + m + 1) := Fin.castLE (by omega)
    M.submatrix e₁ e₁ = burau (m + 1) t c ∧ M.submatrix e₁ e₂ = 0 ∧
      M.submatrix e₂ e₁ = 0 ∧ M.submatrix e₂ e₂ = 1 := by
  obtain ⟨he₂, he₁, hdisj, hsurj⟩ := fin_split_props (rfl : n + (m + 1) = n + m + 1)
  exact burau_blockDiag_of_shift t (BraidGroup.natAdd n) (Fin.natAdd n)
    (Fin.natAdd n) (Fin.castLE (by omega)) he₁ he₂
    (fun x y h ↦ hdisj y x h.symm) (fun z ↦ (hsurj z).symm) (BraidGroup.natAdd_sigma n)
    (fun j u ↦ by simp only [Fin.ext_iff, Fin.val_natAdd, BraidGroup.val_strand]; omega)
    (fun j u ↦ by simp only [Fin.ext_iff, Fin.val_natAdd, BraidGroup.val_strandSucc]; omega)
    (fun j y ↦ by have := y.isLt; simp only [ne_eq, Fin.ext_iff, Fin.val_castLE,
      BraidGroup.val_strand, BraidGroup.val_strandSucc, Fin.val_natAdd]; omega) c

/-- Top-left $n \times n$ identity block of `burau` on `BraidGroup.natAdd n c`. -/
@[simp] theorem submatrix_burau_natAdd_castLE (t : Rˣ) (n : ℕ) (c : BraidGroup (m + 1)) :
    (burau (n + m + 1) t (BraidGroup.natAdd n c) : Matrix _ _ R).submatrix
      (Fin.castLE (by omega) : Fin n → Fin (n + m + 1))
      (Fin.castLE (by omega) : Fin n → Fin (n + m + 1)) = 1 := (burau_natAdd_blocks t n c).2.2.2

/-- Top-right $n \times (m + 1)$ zero block of `burau` on `BraidGroup.natAdd n c`. -/
@[simp] theorem submatrix_burau_natAdd_castLE_natAdd (t : Rˣ) (n : ℕ) (c : BraidGroup (m + 1)) :
    (burau (n + m + 1) t (BraidGroup.natAdd n c) : Matrix _ _ R).submatrix
      (Fin.castLE (by omega) : Fin n → Fin (n + m + 1))
      (Fin.natAdd n : Fin (m + 1) → Fin (n + m + 1)) = 0 := (burau_natAdd_blocks t n c).2.2.1

/-- Bottom-left $(m + 1) \times n$ zero block of `burau` on `BraidGroup.natAdd n c`. -/
@[simp] theorem submatrix_burau_natAdd_natAdd_castLE (t : Rˣ) (n : ℕ) (c : BraidGroup (m + 1)) :
    (burau (n + m + 1) t (BraidGroup.natAdd n c) : Matrix _ _ R).submatrix
      (Fin.natAdd n : Fin (m + 1) → Fin (n + m + 1))
      (Fin.castLE (by omega) : Fin n → Fin (n + m + 1)) = 0 := (burau_natAdd_blocks t n c).2.1

/-- Bottom-right $(m + 1) \times (m + 1)$ block of `burau` on `BraidGroup.natAdd n c`. -/
@[simp] theorem submatrix_burau_natAdd_natAdd (t : Rˣ) (n : ℕ) (c : BraidGroup (m + 1)) :
    (burau (n + m + 1) t (BraidGroup.natAdd n c) : Matrix _ _ R).submatrix
      (Fin.natAdd n : Fin (m + 1) → Fin (n + m + 1)) (Fin.natAdd n) =
      (burau (m + 1) t c : Matrix (Fin (m + 1)) (Fin (m + 1)) R) := (burau_natAdd_blocks t n c).1

/-- Disjoint-strand product block decomposition matching `MarkovBraid.disjointUnion`. -/
theorem burau_castAdd_strandIncl_mul_natAdd_blocks (t : Rˣ)
    (b₁ : BraidGroup (n + 1)) (b₂ : BraidGroup (m + 1)) :
    let M : Matrix (Fin ((n + 1) + m + 1)) (Fin ((n + 1) + m + 1)) R := burau ((n + 1) + m + 1) t
        (BraidGroup.castAdd m (BraidGroup.strandIncl b₁) * BraidGroup.natAdd (n + 1) b₂)
    M.submatrix (Fin.castLE (by omega) : Fin (n + 1) → _) (Fin.castLE (by omega)) =
        (burau (n + 1) t b₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) ∧
      M.submatrix (Fin.castLE (by omega) : Fin (n + 1) → _) (Fin.natAdd (n + 1) : Fin (m + 1) → _) =
        0 ∧
      M.submatrix (Fin.natAdd (n + 1) : Fin (m + 1) → _) (Fin.castLE (by omega) : Fin (n + 1) → _) =
        0 ∧
      M.submatrix (Fin.natAdd (n + 1) : Fin (m + 1) → _) (Fin.natAdd (n + 1)) =
        (burau (m + 1) t b₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) := by
  dsimp only; let e₁ : Fin (n + 1) → Fin ((n + 1) + m + 1) := Fin.castLE (by omega)
  let e₂ : Fin (m + 1) → Fin ((n + 1) + m + 1) := Fin.natAdd (n + 1)
  obtain ⟨he₁, he₂, hdisj, hsurj⟩ := fin_split_props (rfl : (n + 1) + (m + 1) = (n + 1) + m + 1)
  obtain ⟨hA₁₁, hA₁₂, hA₂₁, hA₂₂⟩ :=
    burau_blockDiag_of_shift t ((BraidGroup.castAdd m).comp BraidGroup.strandIncl)
      (fun i ↦ Fin.castAdd m i.castSucc) e₁ e₂ he₁ he₂ hdisj hsurj (fun i ↦ by simp)
      (fun i u ↦ by simp [e₁, Fin.ext_iff, BraidGroup.val_strand])
      (fun i u ↦ by simp [e₁, Fin.ext_iff, BraidGroup.val_strandSucc])
      (fun i y ↦ by have := i.isLt; simp only [e₂, ne_eq, Fin.ext_iff, Fin.val_natAdd,
        BraidGroup.val_strand, BraidGroup.val_strandSucc, Fin.val_castAdd, Fin.val_castSucc]; omega)
      b₁
  simp only [MonoidHom.comp_apply] at hA₁₁ hA₁₂ hA₂₁ hA₂₂; rw [map_mul, Units.val_mul]
  let A : Matrix (Fin ((n + 1) + m + 1)) (Fin ((n + 1) + m + 1)) R :=
    burau ((n + 1) + m + 1) t (BraidGroup.castAdd m (BraidGroup.strandIncl b₁))
  let B : Matrix (Fin ((n + 1) + m + 1)) (Fin ((n + 1) + m + 1)) R :=
    burau ((n + 1) + m + 1) t (BraidGroup.natAdd (n + 1) b₂)
  obtain ⟨hm₁₁, hm₂₁, hm₂₂⟩ := mul_submatrix_of_split e₁ e₂ he₁ he₂ hdisj hsurj A B
  obtain ⟨_, hm₁₂, _⟩ := mul_submatrix_of_split e₂ e₁ he₂ he₁
    (fun y x h ↦ hdisj x y h.symm) (fun z ↦ (hsurj z).symm) A B
  rw [hm₁₁, hm₁₂, hm₂₁, hm₂₂, hA₁₁, hA₁₂, hA₂₁, hA₂₂,
    submatrix_burau_natAdd_castLE t (n + 1) b₂, submatrix_burau_natAdd_castLE_natAdd t (n + 1) b₂,
    submatrix_burau_natAdd_natAdd_castLE t (n + 1) b₂, submatrix_burau_natAdd_natAdd t (n + 1) b₂]
  simp

private theorem reducedBurauColRow_of_shift {k l : ℕ} (t : R) (f : Fin k → Fin l)
    (hsucc : ∀ i j : Fin k, (i : ℕ) + 1 = (j : ℕ) → (f i : ℕ) + 1 = (f j : ℕ))
    (hdist : ∀ i j : Fin k, (i : ℕ) + 2 ≤ (j : ℕ) → (f i : ℕ) + 2 ≤ (f j : ℕ)) (i j : Fin k) :
    reducedBurauColRow (n := l + 1) t (f i) (f j) = reducedBurauColRow (n := k + 1) t i j := by
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with h1 | h2
    · rw [reducedBurauColRow_of_succ t (hsucc i j h1), reducedBurauColRow_of_succ t h1]
    · have h2' : (i : ℕ) + 2 ≤ (j : ℕ) := by omega
      rw [reducedBurauColRow_of_not_adjacent t (Or.inl (hdist i j h2')),
        reducedBurauColRow_of_not_adjacent t (Or.inl h2')]
  · obtain rfl : i = j := Fin.ext hij; rw [reducedBurauColRow_self, reducedBurauColRow_self]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with h1 | h2
    · rw [reducedBurauColRow_of_succ_rev t (hsucc j i h1), reducedBurauColRow_of_succ_rev t h1]
    · have h2' : (j : ℕ) + 2 ≤ (i : ℕ) := by omega
      rw [reducedBurauColRow_of_not_adjacent t (Or.inr (hdist j i h2')),
        reducedBurauColRow_of_not_adjacent t (Or.inr h2')]

private theorem reducedBurauCol_blockTriangular_of_shift {k p q : ℕ} (t : Rˣ)
    (φ : BraidGroup (k + 1) →* BraidGroup (p + 1))
    (e₁ : Fin (k + 1 - 1) → Fin (p + 1 - 1)) (e₂ : Fin q → Fin (p + 1 - 1))
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂) (hdisj : ∀ x y, e₁ x ≠ e₂ y)
    (hsurj : ∀ z : Fin (p + 1 - 1), (∃ x, z = e₁ x) ∨ (∃ y, z = e₂ y))
    (hφ : ∀ i : Fin k, φ (BraidGroup.sigma i) = BraidGroup.sigma (e₁ i))
    (hsucc : ∀ i j : Fin k, (i : ℕ) + 1 = (j : ℕ) → (e₁ i : ℕ) + 1 = (e₁ j : ℕ))
    (hdist : ∀ i j : Fin k, (i : ℕ) + 2 ≤ (j : ℕ) → (e₁ i : ℕ) + 2 ≤ (e₁ j : ℕ))
    (b : BraidGroup (k + 1)) :
    (reducedBurauCol (p + 1) t (φ b) : Matrix _ _ R).submatrix e₁ e₁ =
        (reducedBurauCol (k + 1) t b : Matrix _ _ R) ∧
      (reducedBurauCol (p + 1) t (φ b) : Matrix _ _ R).submatrix e₂ e₁ = 0 ∧
      (reducedBurauCol (p + 1) t (φ b) : Matrix _ _ R).submatrix e₂ e₂ = 1 := by
  have hgen₁₁ (i : Fin (k + 1 - 1)) :
      ((reducedBurauCol (p + 1) t).comp φ (BraidGroup.sigma i) : Matrix _ _ R).submatrix e₁ e₁ =
        (reducedBurauCol (k + 1) t (BraidGroup.sigma i) : Matrix _ _ R) := by
    ext x y; simp only [MonoidHom.comp_apply, hφ i, coe_reducedBurauCol_sigma,
      Matrix.submatrix_apply, reducedBurauColMatrix_apply, he₁.eq_iff,
      reducedBurauColRow_of_shift (t : R) e₁ hsucc hdist]
  have hgen₂₁ (i : Fin (k + 1 - 1)) :
      ((reducedBurauCol (p + 1) t).comp φ (BraidGroup.sigma i) : Matrix _ _ R).submatrix e₂ e₁ =
        0 := by
    ext x y; simp only [MonoidHom.comp_apply, hφ i, coe_reducedBurauCol_sigma,
      Matrix.submatrix_apply, Matrix.zero_apply]
    rw [reducedBurauColMatrix_apply_of_ne _ (fun h ↦ hdisj i x h.symm),
      ite_eq_right (fun h ↦ hdisj y x h.symm)]
  have hgen₂₂ (i : Fin (k + 1 - 1)) :
      ((reducedBurauCol (p + 1) t).comp φ (BraidGroup.sigma i) : Matrix _ _ R).submatrix e₂ e₂ =
        (1 : GL (Fin q) R) := by
    ext x y; simp only [MonoidHom.comp_apply, hφ i, coe_reducedBurauCol_sigma,
      Matrix.submatrix_apply, Units.val_one]
    change reducedBurauColMatrix (n := p + 1) (t : R) (e₁ i) (e₂ x) (e₂ y) =
      (1 : Matrix (Fin q) (Fin q) R) x y
    simp only [reducedBurauColMatrix_apply_of_ne _ (fun h ↦ hdisj i x h.symm), Matrix.one_apply,
      he₂.eq_iff]
  obtain ⟨h₁₁, h₂₁, h₂₂⟩ := braid_blockTriangular_of_split e₁ e₂ he₁ he₂ hdisj hsurj
    ((reducedBurauCol (p + 1) t).comp φ) (reducedBurauCol (k + 1) t) 1 hgen₁₁ hgen₂₁ hgen₂₂ b
  exact ⟨h₁₁, h₂₁, by simpa using h₂₂⟩

private theorem reducedBurauCol_castAdd_blocks (t : Rˣ) (m : ℕ) (b : BraidGroup (n + 1)) :
    let M : Matrix (Fin (n + m + 1 - 1)) (Fin (n + m + 1 - 1)) R :=
      reducedBurauCol (n + m + 1) t (BraidGroup.castAdd m b)
    let e₁ : Fin (n + 1 - 1) → Fin (n + m + 1 - 1) := Fin.castAdd m
    let e₂ : Fin (m + 1 - 1) → Fin (n + m + 1 - 1) := Fin.natAdd n
    M.submatrix e₁ e₁ = (reducedBurauCol (n + 1) t b : Matrix _ _ R) ∧
      M.submatrix e₂ e₁ = 0 ∧ M.submatrix e₂ e₂ = 1 := by
  obtain ⟨he₁, he₂, hdisj, hsurj⟩ := fin_split_props (rfl : n + m = n + m)
  exact reducedBurauCol_blockTriangular_of_shift (k := n) (p := n + m) (q := m + 1 - 1) t
    (BraidGroup.castAdd m) (Fin.castAdd m) (Fin.natAdd n) he₁ he₂ hdisj hsurj
    (BraidGroup.castAdd_sigma m) (fun _ _ h ↦ by simpa using h) (fun _ _ h ↦ by simpa using h) b

/-- Top-left $n \times n$ block of `reducedBurauCol` on `BraidGroup.castAdd m b`. -/
theorem submatrix_reducedBurauCol_castAdd_castAdd (t : Rˣ) (m : ℕ) (b : BraidGroup (n + 1)) :
    (reducedBurauCol (n + m + 1) t (BraidGroup.castAdd m b) :
        Matrix (Fin (n + m + 1 - 1)) (Fin (n + m + 1 - 1)) R).submatrix
      (Fin.castAdd m : Fin (n + 1 - 1) → _) (Fin.castAdd m : Fin (n + 1 - 1) → _) =
      (reducedBurauCol (n + 1) t b : Matrix (Fin (n + 1 - 1)) (Fin (n + 1 - 1)) R) :=
  (reducedBurauCol_castAdd_blocks t m b).1

/-- Bottom-left $m \times n$ zero block of `reducedBurauCol` on `BraidGroup.castAdd m b`. -/
theorem submatrix_reducedBurauCol_castAdd_natAdd_castAdd (t : Rˣ) (m : ℕ) (b : BraidGroup (n + 1)) :
    (reducedBurauCol (n + m + 1) t (BraidGroup.castAdd m b) :
        Matrix (Fin (n + m + 1 - 1)) (Fin (n + m + 1 - 1)) R).submatrix
      (Fin.natAdd n : Fin (m + 1 - 1) → _) (Fin.castAdd m : Fin (n + 1 - 1) → _) = 0 :=
  (reducedBurauCol_castAdd_blocks t m b).2.1

/-- Bottom-right $m \times m$ identity block of `reducedBurauCol` on `BraidGroup.castAdd m b`. -/
theorem submatrix_reducedBurauCol_castAdd_natAdd (t : Rˣ) (m : ℕ) (b : BraidGroup (n + 1)) :
    (reducedBurauCol (n + m + 1) t (BraidGroup.castAdd m b) :
        Matrix (Fin (n + m + 1 - 1)) (Fin (n + m + 1 - 1)) R).submatrix
      (Fin.natAdd n : Fin (m + 1 - 1) → _) (Fin.natAdd n : Fin (m + 1 - 1) → _) = 1 :=
  (reducedBurauCol_castAdd_blocks t m b).2.2

/-- Top-left block of `reducedBurauCol` along `BraidGroup.strandIncl`. -/
theorem submatrix_reducedBurauCol_strandIncl (t : Rˣ) (b : BraidGroup (n + 1)) :
    (reducedBurauCol (n + 2) t (BraidGroup.strandIncl b) :
        Matrix (Fin (n + 2 - 1)) (Fin (n + 2 - 1)) R).submatrix Fin.castSucc Fin.castSucc =
      (reducedBurauCol (n + 1) t b : Matrix (Fin (n + 1 - 1)) (Fin (n + 1 - 1)) R) := by
  rw [← BraidGroup.castAdd_one]; exact submatrix_reducedBurauCol_castAdd_castAdd t 1 b

private theorem reducedBurauCol_natAdd_blocks (t : Rˣ) (n : ℕ) (c : BraidGroup (m + 1)) :
    let M : Matrix (Fin (n + m + 1 - 1)) (Fin (n + m + 1 - 1)) R :=
      reducedBurauCol (n + m + 1) t (BraidGroup.natAdd n c)
    let e₁ : Fin (m + 1 - 1) → Fin (n + m + 1 - 1) := Fin.natAdd n
    let e₂ : Fin (n + 1 - 1) → Fin (n + m + 1 - 1) := Fin.castAdd m
    M.submatrix e₁ e₁ = (reducedBurauCol (m + 1) t c : Matrix _ _ R) ∧
      M.submatrix e₂ e₁ = 0 ∧ M.submatrix e₂ e₂ = 1 := by
  obtain ⟨he₂, he₁, hdisj, hsurj⟩ := fin_split_props (rfl : n + m = n + m)
  exact reducedBurauCol_blockTriangular_of_shift (k := m) (p := n + m) (q := n + 1 - 1) t
    (BraidGroup.natAdd n) (Fin.natAdd n) (Fin.castAdd m) he₁ he₂
    (fun x y h ↦ hdisj y x h.symm) (fun z ↦ (hsurj z).symm)
    (BraidGroup.natAdd_sigma n) (fun _ _ h ↦ by simp; omega) (fun _ _ h ↦ by simp; omega) c

/-- Top-left $n \times n$ identity block of `reducedBurauCol` on `BraidGroup.natAdd n c`. -/
theorem submatrix_reducedBurauCol_natAdd_castAdd (t : Rˣ) (n : ℕ) (c : BraidGroup (m + 1)) :
    (reducedBurauCol (n + m + 1) t (BraidGroup.natAdd n c) :
        Matrix (Fin (n + m + 1 - 1)) (Fin (n + m + 1 - 1)) R).submatrix
      (Fin.castAdd m : Fin (n + 1 - 1) → _) (Fin.castAdd m : Fin (n + 1 - 1) → _) = 1 :=
  (reducedBurauCol_natAdd_blocks t n c).2.2

/-- Top-right $n \times m$ zero block of `reducedBurauCol` on `BraidGroup.natAdd n c`. -/
theorem submatrix_reducedBurauCol_natAdd_castAdd_natAdd (t : Rˣ) (n : ℕ) (c : BraidGroup (m + 1)) :
    (reducedBurauCol (n + m + 1) t (BraidGroup.natAdd n c) :
        Matrix (Fin (n + m + 1 - 1)) (Fin (n + m + 1 - 1)) R).submatrix
      (Fin.castAdd m : Fin (n + 1 - 1) → _) (Fin.natAdd n : Fin (m + 1 - 1) → _) = 0 :=
  (reducedBurauCol_natAdd_blocks t n c).2.1

/-- Bottom-right $m \times m$ block of `reducedBurauCol` on `BraidGroup.natAdd n c`. -/
theorem submatrix_reducedBurauCol_natAdd_natAdd (t : Rˣ) (n : ℕ) (c : BraidGroup (m + 1)) :
    (reducedBurauCol (n + m + 1) t (BraidGroup.natAdd n c) :
        Matrix (Fin (n + m + 1 - 1)) (Fin (n + m + 1 - 1)) R).submatrix
      (Fin.natAdd n : Fin (m + 1 - 1) → _) (Fin.natAdd n : Fin (m + 1 - 1) → _) =
      (reducedBurauCol (m + 1) t c : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R) :=
  (reducedBurauCol_natAdd_blocks t n c).1

private theorem submatrix_heckeAlgHom_strandIncl_aux {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {q : Rˣ}
    (Φ₂ : TypeAHeckeAlgebra R q (n + 2) →ₐ[R] Matrix α α R)
    (Φ₁ : TypeAHeckeAlgebra R q (n + 1) →ₐ[R] Matrix β β R)
    (ρ₂ : BraidGroup (n + 2) →* GL α R) (ρ₁ : BraidGroup (n + 1) →* GL β R) (e : β → α)
    (hΦ₂ : ∀ b, Φ₂ (TypeAHeckeAlgebra.braidHom R q (n + 2) b) =
      ((q ^ Multiplicative.toAdd (ArtinGroup.exponentSum _ b) : Rˣ) : R) • (ρ₂ b : Matrix α α R))
    (hΦ₁ : ∀ b, Φ₁ (TypeAHeckeAlgebra.braidHom R q (n + 1) b) =
      ((q ^ Multiplicative.toAdd (ArtinGroup.exponentSum _ b) : Rˣ) : R) • (ρ₁ b : Matrix β β R))
    (hsub : ∀ b, (ρ₂ (BraidGroup.strandIncl b) : Matrix α α R).submatrix e e = ρ₁ b)
    (x : TypeAHeckeAlgebra R q (n + 1)) :
    (Φ₂ (TypeAHeckeAlgebra.strandIncl R q (n + 1) x)).submatrix e e = Φ₁ x := by
  have hx : x ∈ Submodule.span R (Set.range fun b ↦
      (TypeAHeckeAlgebra.braidHom R q (n + 1) b : TypeAHeckeAlgebra R q (n + 1))) :=
    by rw [TypeAHeckeAlgebra.span_range_braidHom]; trivial
  induction hx using Submodule.span_induction with
  | mem _ hb =>
    obtain ⟨b, rfl⟩ := hb; ext u v
    simp only [← TypeAHeckeAlgebra.braidHom_strandIncl, hΦ₂, hΦ₁, BraidGroup.exponentSum_strandIncl,
      Matrix.submatrix_apply, Matrix.smul_apply, ← hsub b]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => ext u v; simp [← ih₁, ← ih₂]
  | smul c _ _ ih => ext u v; simp [← ih]

/-- Tower compatibility of `burauHeckeAlgHom` along `TypeAHeckeAlgebra.strandIncl`. -/
@[simp] theorem submatrix_burauHeckeAlgHom_strandIncl (q : Rˣ) (x : TypeAHeckeAlgebra R q (n + 1)) :
    (burauHeckeAlgHom (n + 2) q (TypeAHeckeAlgebra.strandIncl R q (n + 1) x)).submatrix
      Fin.castSucc Fin.castSucc = burauHeckeAlgHom (n + 1) q x :=
  submatrix_heckeAlgHom_strandIncl_aux (burauHeckeAlgHom (n + 2) q) (burauHeckeAlgHom (n + 1) q)
    (burau (n + 2) (q⁻¹ ^ 2)) (burau (n + 1) (q⁻¹ ^ 2)) Fin.castSucc
    (burauHeckeAlgHom_braidHom (n + 2) q) (burauHeckeAlgHom_braidHom (n + 1) q)
    (submatrix_burau_strandIncl (q⁻¹ ^ 2)) x

/-- Tower compatibility of `reducedBurauHeckeAlgHom` along `TypeAHeckeAlgebra.strandIncl`. -/
theorem submatrix_reducedBurauHeckeAlgHom_strandIncl (q : Rˣ) (x : TypeAHeckeAlgebra R q (n + 1)) :
    (reducedBurauHeckeAlgHom (n + 2) q (TypeAHeckeAlgebra.strandIncl R q (n + 1) x)).submatrix
      Fin.castSucc Fin.castSucc = reducedBurauHeckeAlgHom (n + 1) q x :=
  submatrix_heckeAlgHom_strandIncl_aux (reducedBurauHeckeAlgHom (n + 2) q)
    (reducedBurauHeckeAlgHom (n + 1) q) (reducedBurauCol (n + 2) (q⁻¹ ^ 2))
    (reducedBurauCol (n + 1) (q⁻¹ ^ 2)) Fin.castSucc
    (reducedBurauHeckeAlgHom_braidHom (n + 2) q) (reducedBurauHeckeAlgHom_braidHom (n + 1) q)
    (submatrix_reducedBurauCol_strandIncl (q⁻¹ ^ 2)) x
end BlockEmbeddings

/-! ### Unconditional trace relation and semisimple eigenprojector splitting -/

section TraceAndProjectors
variable {R : Type*} [CommRing R]
/-- Unconditional trace relation between `burau (m + 1)` and `reducedBurauCol (m + 1)`. -/
theorem trace_burau_succ {m : ℕ} (t : Rˣ) (b : BraidGroup (m + 1)) :
    (burau (m + 1) t b : Matrix (Fin (m + 1)) (Fin (m + 1)) R).trace =
      (reducedBurauCol (m + 1) t b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R).trace + 1 := by
  have htr : (reducedBurauCol (m + 1) t b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R).trace =
      ((burau (m + 1) t b : Matrix (Fin (m + 1)) (Fin (m + 1)) R) *
        (burauColMatrix (m + 1) (t : R) * burauCoordMatrix (m + 1) (t : R))).trace := by
    rw [reducedBurauCol_eq (n := m + 1) t b, Matrix.mul_assoc,
      Matrix.trace_mul_comm (burauCoordMatrix (m + 1) (t : R)), Matrix.mul_assoc]
  rw [htr, burauColMatrix_mul_burauCoordMatrix, Matrix.mul_sub, Matrix.mul_one,
    Matrix.trace_sub, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  have hdot : ((burau (m + 1) t b : Matrix (Fin (m + 1)) (Fin (m + 1)) R) *ᵥ Pi.single 0 1) ⬝ᵥ
      (fun a : Fin (m + 1) ↦ (t : R) ^ (a : ℕ)) = 1 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, vecMul_burau_geom, dotProduct_single_one,
      Fin.val_zero, pow_zero]
  rw [hdot]; ring

/-- The $n$-strand Burau geometric sum $\Sigma_n(t) = \sum_{k = 0}^{n - 1} t^k \in R$. -/
def burauGeomSum (n : ℕ) (t : R) : R := ∑ k : Fin n, t ^ (k : ℕ)

/-- Definitional equation for `burauGeomSum`. -/
theorem burauGeomSum_def (n : ℕ) (t : R) : burauGeomSum n t = ∑ k : Fin n, t ^ (k : ℕ) := (rfl)

/-- Trivial-line Burau projector $E_n^{\mathrm{triv}}(t, u) = u^{-1} \mathbf{1}_n \gamma_n(t)$. -/
def burauTrivProj (n : ℕ) (t : R) (u : Rˣ) : Matrix (Fin n) (Fin n) R :=
  (↑u⁻¹ : R) • Matrix.vecMulVec (1 : Fin n → R) (fun k : Fin n ↦ t ^ (k : ℕ))

/-- Definitional equation for `burauTrivProj`. -/
theorem burauTrivProj_def (n : ℕ) (t : R) (u : Rˣ) :
    burauTrivProj n t u =
      (↑u⁻¹ : R) • Matrix.vecMulVec (1 : Fin n → R) (fun k : Fin n ↦ t ^ (k : ℕ)) := (rfl)

/-- Entrywise formula for `burauTrivProj n t u`. -/
@[simp, grind =] theorem burauTrivProj_apply (n : ℕ) (t : R) (u : Rˣ) (a b : Fin n) :
    burauTrivProj n t u a b = (↑u⁻¹ : R) * t ^ (b : ℕ) := by
  rw [burauTrivProj_def, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.one_apply, one_mul,
    smul_eq_mul]

/-- Reduced-kernel Burau projector $I_n - E_n^{\mathrm{triv}}(t, u)$. -/
def burauRedProj (n : ℕ) (t : R) (u : Rˣ) : Matrix (Fin n) (Fin n) R := 1 - burauTrivProj n t u

/-- Definitional equation for `burauRedProj`. -/
theorem burauRedProj_def (n : ℕ) (t : R) (u : Rˣ) :
    burauRedProj n t u = 1 - burauTrivProj n t u := (rfl)

/-- Entrywise formula for `burauRedProj n t u`. -/
@[simp, grind =] theorem burauRedProj_apply (n : ℕ) (t : R) (u : Rˣ) (a b : Fin n) :
    burauRedProj n t u a b = (if a = b then 1 else 0) - (↑u⁻¹ : R) * t ^ (b : ℕ) := by
  rw [burauRedProj_def, Matrix.sub_apply, Matrix.one_apply, burauTrivProj_apply]

/-- Completeness $E_n^{\mathrm{triv}}(t, u) + E_n^{\mathrm{red}}(t, u) = I_n$. -/
@[simp] theorem burauTrivProj_add_burauRedProj (n : ℕ) (t : R) (u : Rˣ) :
    burauTrivProj n t u + burauRedProj n t u = 1 := by rw [burauRedProj_def, add_sub_cancel]

private theorem geom_dotProduct_one (n : ℕ) (t : R) :
    (fun k : Fin n ↦ t ^ (k : ℕ)) ⬝ᵥ (1 : Fin n → R) = burauGeomSum n t := by
  simp [dotProduct, burauGeomSum_def]

/-- Idempotence of `burauTrivProj` when $u = \sum_{k = 0}^{n - 1} t^k$. -/
theorem burauTrivProj_mul_self {n : ℕ} {t : R} {u : Rˣ} (hu : (u : R) = ∑ k : Fin n, t ^ (k : ℕ)) :
    burauTrivProj n t u * burauTrivProj n t u = burauTrivProj n t u := by
  rw [burauTrivProj_def, smul_mul_smul_comm, Matrix.vecMulVec_mul_vecMulVec, geom_dotProduct_one,
    burauGeomSum_def, ← hu, Matrix.vecMulVec_smul, smul_smul, mul_assoc, Units.inv_mul, mul_one]

/-- Idempotence of `burauRedProj` when $u = \sum_{k = 0}^{n - 1} t^k$. -/
theorem burauRedProj_mul_self {n : ℕ} {t : R} {u : Rˣ} (hu : (u : R) = ∑ k : Fin n, t ^ (k : ℕ)) :
    burauRedProj n t u * burauRedProj n t u = burauRedProj n t u := by
  simp only [burauRedProj_def, sub_mul, mul_sub, one_mul, mul_one, burauTrivProj_mul_self hu]; abel

/-- Orthogonality `burauTrivProj * burauRedProj = 0` when $u = \sum_{k = 0}^{n - 1} t^k$. -/
theorem burauTrivProj_mul_burauRedProj {n : ℕ} {t : R} {u : Rˣ}
    (hu : (u : R) = ∑ k : Fin n, t ^ (k : ℕ)) :
    burauTrivProj n t u * burauRedProj n t u = 0 := by
  rw [burauRedProj_def, mul_sub, mul_one, burauTrivProj_mul_self hu, sub_self]

/-- Orthogonality `burauRedProj * burauTrivProj = 0` when $u = \sum_{k = 0}^{n - 1} t^k$. -/
theorem burauRedProj_mul_burauTrivProj {n : ℕ} {t : R} {u : Rˣ}
    (hu : (u : R) = ∑ k : Fin n, t ^ (k : ℕ)) :
    burauRedProj n t u * burauTrivProj n t u = 0 := by
  rw [burauRedProj_def, sub_mul, one_mul, burauTrivProj_mul_self hu, sub_self]

/-- Left absorption $\beta_{n, t}(b) E_n^{\mathrm{triv}}(t, u) = E_n^{\mathrm{triv}}(t, u)$. -/
@[simp] theorem burau_mul_burauTrivProj (n : ℕ) (t : Rˣ) (u : Rˣ) (b : BraidGroup n) :
    (burau n t b : Matrix (Fin n) (Fin n) R) * burauTrivProj n (t : R) u =
      burauTrivProj n (t : R) u := by
  rw [burauTrivProj_def, Matrix.mul_smul, Matrix.mul_vecMulVec, burau_mulVec_one]

/-- Right absorption $E_n^{\mathrm{triv}}(t, u) \beta_{n, t}(b) = E_n^{\mathrm{triv}}(t, u)$. -/
@[simp] theorem burauTrivProj_mul_burau (n : ℕ) (t : Rˣ) (u : Rˣ) (b : BraidGroup n) :
    burauTrivProj n (t : R) u * (burau n t b : Matrix (Fin n) (Fin n) R) =
      burauTrivProj n (t : R) u := by
  rw [burauTrivProj_def, Matrix.smul_mul, Matrix.vecMulVec_mul, vecMul_burau_geom]

/-- Every unreduced Burau matrix commutes with `burauTrivProj`. -/
theorem commute_burau_burauTrivProj (n : ℕ) (t : Rˣ) (u : Rˣ) (b : BraidGroup n) :
    Commute (burau n t b : Matrix (Fin n) (Fin n) R) (burauTrivProj n (t : R) u) := by
  rw [commute_iff_eq, burau_mul_burauTrivProj, burauTrivProj_mul_burau]

/-- Every unreduced Burau matrix commutes with `burauRedProj`. -/
theorem commute_burau_burauRedProj (n : ℕ) (t : Rˣ) (u : Rˣ) (b : BraidGroup n) :
    Commute (burau n t b : Matrix (Fin n) (Fin n) R) (burauRedProj n (t : R) u) := by
  rw [burauRedProj_def]; exact (Commute.one_right _).sub_right (commute_burau_burauTrivProj n t u b)

/-- $R$-linear splitting $R^{n - 1} \oplus R \xrightarrow{\sim} R^n$ when $u = \Sigma_n(t)$. -/
def burauSplitEquiv (n : ℕ) (t : R) (u : Rˣ) (hu : (u : R) = ∑ k : Fin n, t ^ (k : ℕ)) :
    ((Fin (n - 1) → R) × R) ≃ₗ[R] (Fin n → R) where
  toFun p := burauColMatrix n t *ᵥ p.1 + p.2 • (1 : Fin n → R)
  invFun x := (burauCoordMatrix n t *ᵥ (burauRedProj n t u *ᵥ x),
    (↑u⁻¹ : R) * ((fun k : Fin n ↦ t ^ (k : ℕ)) ⬝ᵥ x))
  left_inv p := by
    rcases p with ⟨c, r⟩
    have htriv_col : burauTrivProj n t u *ᵥ (burauColMatrix n t *ᵥ c) = 0 := by
      rw [burauTrivProj_def, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
        Matrix.dotProduct_mulVec, geom_vecMul_burauColMatrix_eq_zero, zero_dotProduct,
        zero_smul, smul_zero]
    have htriv_one : burauTrivProj n t u *ᵥ (1 : Fin n → R) = 1 := by
      rw [burauTrivProj_def, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, geom_dotProduct_one,
        burauGeomSum_def, ← hu, op_smul_eq_smul, smul_smul, Units.inv_mul, one_smul]
    have hred : burauRedProj n t u *ᵥ (burauColMatrix n t *ᵥ c + r • (1 : Fin n → R)) =
        burauColMatrix n t *ᵥ c := by
      rw [burauRedProj_def, Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec, htriv_col,
        sub_zero, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, htriv_one, sub_self,
        smul_zero, add_zero]
    have hgeom : (fun k : Fin n ↦ t ^ (k : ℕ)) ⬝ᵥ
        (burauColMatrix n t *ᵥ c + r • (1 : Fin n → R)) = r * (u : R) := by
      rw [dotProduct_add, Matrix.dotProduct_mulVec, geom_vecMul_burauColMatrix_eq_zero,
        zero_dotProduct, zero_add, dotProduct_smul, geom_dotProduct_one, burauGeomSum_def,
        ← hu, smul_eq_mul]
    exact Prod.ext (by dsimp only; rw [hred, Matrix.mulVec_mulVec,
      burauCoordMatrix_mul_burauColMatrix, Matrix.one_mulVec])
      (by dsimp only; rw [hgeom, mul_comm r, ← mul_assoc, Units.inv_mul, one_mul])
  right_inv x := by
    dsimp only
    have hker : (fun k : Fin n ↦ t ^ (k : ℕ)) ⬝ᵥ (burauRedProj n t u *ᵥ x) = 0 := by
      rw [burauRedProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, burauTrivProj_def,
        Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, geom_dotProduct_one, burauGeomSum_def, ← hu]
      simp only [smul_eq_mul]; rw [← mul_assoc, mul_right_comm (↑u⁻¹ : R), Units.inv_mul, one_mul,
        sub_self]
    rw [burauColMatrix_mulVec_burauCoordMatrix_mulVec n t _ hker, burauRedProj_def,
      Matrix.sub_mulVec, Matrix.one_mulVec, burauTrivProj_def, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul, sub_add_cancel]
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, add_smul]; abel
  map_smul' a p := by simp [Matrix.mulVec_smul, mul_smul, smul_add]

/-- Forward evaluation of `burauSplitEquiv` embeds `(c, r)` as `burauColMatrix n t *ᵥ c + r • 1`. -/
@[simp, grind =] theorem burauSplitEquiv_apply (n : ℕ) (t : R) (u : Rˣ)
    (hu : (u : R) = ∑ k : Fin n, t ^ (k : ℕ)) (p : (Fin (n - 1) → R) × R) :
    burauSplitEquiv n t u hu p = burauColMatrix n t *ᵥ p.1 + p.2 • (1 : Fin n → R) := (rfl)

/-- Inverse evaluation of `burauSplitEquiv` projects onto the reduced coordinate and trivial
geometric functional. -/
@[simp, grind =] theorem burauSplitEquiv_symm_apply (n : ℕ) (t : R) (u : Rˣ)
    (hu : (u : R) = ∑ k : Fin n, t ^ (k : ℕ)) (x : Fin n → R) :
    (burauSplitEquiv n t u hu).symm x =
      (burauCoordMatrix n t *ᵥ (burauRedProj n t u *ᵥ x),
        (↑u⁻¹ : R) * ((fun k : Fin n ↦ t ^ (k : ℕ)) ⬝ᵥ x)) := (rfl)

/-- Braid-group equivariance of `burauSplitEquiv`. -/
theorem burau_mulVec_burauSplitEquiv (n : ℕ) (t : Rˣ) (u : Rˣ)
    (hu : (u : R) = ∑ k : Fin n, (t : R) ^ (k : ℕ)) (b : BraidGroup n)
    (p : (Fin (n - 1) → R) × R) :
    (burau n t b : Matrix (Fin n) (Fin n) R) *ᵥ burauSplitEquiv n (t : R) u hu p =
      burauSplitEquiv n (t : R) u hu
        ((reducedBurauCol n t b : Matrix (Fin (n - 1)) (Fin (n - 1)) R) *ᵥ p.1, p.2) := by
  rw [burauSplitEquiv_apply, burauSplitEquiv_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    burau_mul_burauColMatrix, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, burau_mulVec_one]

/-- Non-vacuity witness over $\mathbb{Q}$ at $n = 3$, $t = 2$, and $u = \Sigma_3(2) = 7$. -/
theorem exists_nontrivial_burauSplit_rat :
    ∃ (t u : ℚˣ) (hu : (u : ℚ) = ∑ k : Fin 3, (t : ℚ) ^ (k : ℕ)),
      burauTrivProj 3 (t : ℚ) u ≠ 0 ∧ burauRedProj 3 (t : ℚ) u ≠ 0 ∧
        Function.Bijective (burauSplitEquiv 3 (t : ℚ) u hu) := by
  refine ⟨Units.mk0 2 (by decide), Units.mk0 7 (by decide), ?_, ?_, ?_,
    (burauSplitEquiv 3 _ _ _).bijective⟩
  · simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Units.val_mk0]; norm_num
  · intro h; have h00 := congr_fun₂ h 0 0
    simp only [burauTrivProj_apply, Fin.val_zero, pow_zero, mul_one, Matrix.zero_apply] at h00
    exact (Units.ne_zero _) h00
  · intro h; have h10 := congr_fun₂ h 1 0; simp only [burauRedProj_apply, Fin.isValue, one_ne_zero,
      ↓reduceIte, Fin.val_zero, pow_zero, mul_one, zero_sub, neg_eq_zero, Matrix.zero_apply] at h10
    exact (Units.ne_zero _) h10

/-- Non-vacuity and non-tautology witness over $\mathbb{Z}$ at $t = -1$. -/
theorem isUnit_burauGeomSum_three_neg_one_and_not_two_int :
    IsUnit (burauGeomSum 3 (-1 : ℤ)) ∧ ¬ IsUnit (burauGeomSum 2 (-1 : ℤ)) := by
  have h3 : burauGeomSum 3 (-1 : ℤ) = 1 := by decide
  have h2 : burauGeomSum 2 (-1 : ℤ) = 0 := by decide
  exact ⟨h3 ▸ isUnit_one, h2 ▸ not_isUnit_zero⟩
end TraceAndProjectors

end TauCeti.KnotTheory
