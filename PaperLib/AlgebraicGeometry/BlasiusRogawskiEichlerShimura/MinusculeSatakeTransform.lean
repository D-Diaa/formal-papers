module

public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.SphericalMinusculeHecke
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose

/-!
# Minuscule Satake Transform Formula, Hecke Commutativity, and Contragredient Evaluation

Building on `SphericalMinusculeHecke` and `CartanDecomposition`, this module defines the
square-root Borel modular character `Matrix.GeneralLinearGroup.glBorelModulusSqrt`, the
normalized spherical Satake transform `Matrix.GeneralLinearGroup.glSphericalSatakeTransform`,
and the monomial elementary symmetric sums `elemSymmMonoid` / `elemSymmInvMonoid`, proves:

1. **Commutativity of the spherical Hecke algebra** over every commutative semiring $R$
   (`Matrix.GeneralLinearGroup.glSphericalHecke_mul_comm`) via Cartan decomposition and
   transposition, making `(sphericalAntiInvolution F n).onHeckeRing R` a ring automorphism
   `Matrix.GeneralLinearGroup.glSphericalInvRingEquiv`.
2. **Minuscule Satake transform formula**:
   $S(T_\varpi^{(j)}) = (\sqrt{q_F})^{j(n - j)} e_j(X_0, \dots, X_{n-1})$ for all $j \in \mathbb{N}$
   (`Matrix.GeneralLinearGroup.satakeTransform_minusculeHeckeElem`).
3. **Contragredient Satake transform formula**:
   $S\bigl((T_\varpi^{(n)})^{-1} T_\varpi^{(n - j)}\bigr) = S(\iota_0(T_\varpi^{(j)})) =
   (\sqrt{q_F})^{j(n - j)} e_j(X_0^{-1}, \dots, X_{n-1}^{-1})$ for all $j \le n$
   (`Matrix.GeneralLinearGroup.satakeTransform_contragredient_minusculeHeckeElem`).

All declarations are proved unconditionally from standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Finset ValuativeRel IsNonarchimedeanLocalField Matrix
open scoped HeckeCosetModule Pointwise

namespace Matrix.GeneralLinearGroup

section SatakeDefinitions

/-- The square root of the Borel modular character `δ_B^{1/2}` on the coweight lattice
`Multiplicative (Fin n → ℤ)` attached to a unit `sqrtQ : Rˣ` (`sqrtQ^2 = q_F`). -/
@[expose] noncomputable def glBorelModulusSqrt {R : Type*} [CommRing R] (n : ℕ) (sqrtQ : Rˣ) :
    Multiplicative (Fin n → ℤ) →* Rˣ where
  toFun lam := sqrtQ ^ (∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
    (Multiplicative.toAdd lam k - Multiplicative.toAdd lam i))
  map_one' := by
    simp only [toAdd_one, Pi.zero_apply, sub_self, Finset.sum_const_zero, zpow_zero]
  map_mul' lam₁ lam₂ := by
    simp only [toAdd_mul, Pi.add_apply, ← _root_.zpow_add]
    congr 1
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring

@[simp, grind =]
theorem glBorelModulusSqrt_apply {R : Type*} [CommRing R] (n : ℕ) (sqrtQ : Rˣ)
    (lam : Multiplicative (Fin n → ℤ)) :
    glBorelModulusSqrt n sqrtQ lam =
      sqrtQ ^ (∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
        (Multiplicative.toAdd lam k - Multiplicative.toAdd lam i)) :=
  rfl

/-- Over `ℝ`, `(glBorelModulusSqrt n sqrtQ (coweightHom F n b))^2` equals the Borel modular
character `∏_{i < k} |b_{ii} / b_{kk}|_F` whenever `sqrtQ^2 = Nat.card 𝓀[F]`. -/
theorem sq_glBorelModulusSqrt_eq_borelModularChar {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (b : TauCeti.upperTriangularGroup (Fin n) F) (sqrtQ : ℝˣ)
    (hsqrt : (sqrtQ : ℝ) ^ 2 = (Nat.card 𝓀[F] : ℝ)) :
    (glBorelModulusSqrt n sqrtQ (coweightHom F n b) : ℝ) ^ 2 =
      ∏ i : Fin n, ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
        ((TauCeti.normalizedAbsoluteValue F
          ((TauCeti.UpperTriangularGroup.diag b i : F) /
            (TauCeti.UpperTriangularGroup.diag b k : F)) : ℚ≥0) : ℝ) := by
  have hqpos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hsq : ((sqrtQ : ℝ) ^ (∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
      (Multiplicative.toAdd (coweightHom F n b) k -
        Multiplicative.toAdd (coweightHom F n b) i))) ^ 2 =
      (Nat.card 𝓀[F] : ℝ) ^ (∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
        (Multiplicative.toAdd (coweightHom F n b) k -
          Multiplicative.toAdd (coweightHom F n b) i)) := by
    rw [← zpow_natCast (n := 2), ← _root_.zpow_mul, mul_comm _ ((2 : ℕ) : ℤ), _root_.zpow_mul,
      zpow_natCast, hsqrt]
  rw [glBorelModulusSqrt_apply, Units.val_zpow_eq_zpow_val, hsq]
  have hzpow_sum : ∀ (a : ℝ) (_ : a ≠ 0) {ι : Type} (s : Finset ι) (e : ι → ℤ),
      a ^ (∑ x ∈ s, e x) = ∏ x ∈ s, a ^ (e x) := by
    intro a ha ι s e
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add₀ ha, ih]
  trans ∏ i : Fin n, (Nat.card 𝓀[F] : ℝ) ^
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
        (Multiplicative.toAdd (coweightHom F n b) k -
          Multiplicative.toAdd (coweightHom F n b) i))
  · exact hzpow_sum _ hqpos.ne' (Finset.univ : Finset (Fin n)) _
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  trans ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
      (Nat.card 𝓀[F] : ℝ) ^ (Multiplicative.toAdd (coweightHom F n b) k -
        Multiplicative.toAdd (coweightHom F n b) i)
  · exact hzpow_sum _ hqpos.ne' (Finset.univ.filter fun k : Fin n ↦ i < k) _
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let u := (TauCeti.UpperTriangularGroup.diag b i) / (TauCeti.UpperTriangularGroup.diag b k)
  have hu : (u : F) = (TauCeti.UpperTriangularGroup.diag b i : F) /
      (TauCeti.UpperTriangularGroup.diag b k : F) := by simp [u]
  rw [← hu, TauCeti.normalizedAbsoluteValue_coe]
  push_cast
  congr 1
  simp only [u, map_div, toAdd_div, coweightHom_apply]
  ring

/-- The normalized spherical Satake transform on `𝕋(⊤, integralSubgroup (Fin n) 𝒪[F], R)` into
`MonoidAlgebra R (Multiplicative (Fin n → ℤ))`. -/
noncomputable def glSphericalSatakeTransform (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R : Type*) [CommRing R] (n : ℕ)
    (sqrtQ : Rˣ) [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R →ₐ[R]
      MonoidAlgebra R (Multiplicative (Fin n → ℤ)) :=
  HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
    (integralSubgroup_le_ker_coweightHom (F := F) n) (glBorelModulusSqrt n sqrtQ)

theorem glSphericalSatakeTransform_def (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R : Type*) [CommRing R] (n : ℕ)
    (sqrtQ : Rˣ) [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    glSphericalSatakeTransform F R n sqrtQ =
      HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (glBorelModulusSqrt n sqrtQ) := by
  unfold glSphericalSatakeTransform; rfl

theorem glSphericalSatakeTransform_single_smulOrbit (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R : Type*) [CommRing R] (n : ℕ)
    (sqrtQ : Rˣ) [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))]
    (g : (⊤ : Submonoid (GL (Fin n) F))) (r : R) :
    glSphericalSatakeTransform F R n sqrtQ
        (HeckeCosetModule.single R (HeckeCoset.mk
          (integralSubgroup (Fin n) (𝒪[F] : Subring F))
          (integralSubgroup (Fin n) (𝒪[F] : Subring F)) g) r) =
      r • ∑ z ∈ HeckeCoset.smulOrbit (integralSubgroup (Fin n) (𝒪[F] : Subring F)) g 1,
        MonoidAlgebra.single
          (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z)
          (glBorelModulusSqrt n sqrtQ
            (HeckeCosetModule.iwasawaWeight
              (exists_iwasawa_upper F n) (coweightHom F n) z) : R) := by
  rw [glSphericalSatakeTransform_def, HeckeCosetModule.satakeTransform_single_smulOrbit]

theorem glSphericalSatakeTransform_single (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R : Type*) [CommRing R] (n : ℕ)
    (sqrtQ : Rˣ) [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))]
    (g : (⊤ : Submonoid (GL (Fin n) F))) (r : R) :
    glSphericalSatakeTransform F R n sqrtQ
        (HeckeCosetModule.single R (HeckeCoset.mk
          (integralSubgroup (Fin n) (𝒪[F] : Subring F))
          (integralSubgroup (Fin n) (𝒪[F] : Subring F)) g) r) =
      r • ∑ i : DoubleCoset.DecompQuotient
          (integralSubgroup (Fin n) (𝒪[F] : Subring F))
          (integralSubgroup (Fin n) (𝒪[F] : Subring F)) (g : GL (Fin n) F),
        MonoidAlgebra.single
          (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
            (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) (𝒪[F] : Subring F))
              ⟨(i.out : GL (Fin n) F) * (g : GL (Fin n) F), Submonoid.mem_top _⟩))
          (glBorelModulusSqrt n sqrtQ
            (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
              (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) (𝒪[F] : Subring F))
                ⟨(i.out : GL (Fin n) F) * (g : GL (Fin n) F), Submonoid.mem_top _⟩)) : R) := by
  rw [glSphericalSatakeTransform_def, HeckeCosetModule.satakeTransform_single]

theorem glSphericalSatakeTransform_single_one (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R : Type*) [CommRing R] (n : ℕ)
    (sqrtQ : Rˣ) [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] (r : R) :
    glSphericalSatakeTransform F R n sqrtQ
        (HeckeCosetModule.single R
          (1 : HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
            (integralSubgroup (Fin n) (𝒪[F] : Subring F))
            (integralSubgroup (Fin n) (𝒪[F] : Subring F))) r) =
      MonoidAlgebra.single 1 r := by
  rw [← HeckeCosetModule.algebraMap_heckeRing_apply, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single', mul_one]

/-- The `j`-th elementary symmetric polynomial in the monomial generators
`X_i = [Multiplicative.ofAdd (Pi.single i 1)]` inside
`MonoidAlgebra R (Multiplicative (Fin n → ℤ))`. -/
@[expose] noncomputable def elemSymmMonoid (R : Type*) [CommSemiring R] (n j : ℕ) :
    MonoidAlgebra R (Multiplicative (Fin n → ℤ)) :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
    MonoidAlgebra.single (Multiplicative.ofAdd fun i : Fin n ↦ if i ∈ S then (1 : ℤ) else 0) (1 : R)

/-- The `j`-th elementary symmetric polynomial in the inverse monomial generators
`X_i⁻¹ = [Multiplicative.ofAdd (Pi.single i (-1))]` inside
`MonoidAlgebra R (Multiplicative (Fin n → ℤ))`. -/
@[expose] noncomputable def elemSymmInvMonoid (R : Type*) [CommSemiring R] (n j : ℕ) :
    MonoidAlgebra R (Multiplicative (Fin n → ℤ)) :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
    MonoidAlgebra.single
      (Multiplicative.ofAdd fun i : Fin n ↦ if i ∈ S then (-1 : ℤ) else 0) (1 : R)

@[simp]
theorem elemSymmMonoid_zero (R : Type*) [CommSemiring R] (n : ℕ) :
    elemSymmMonoid R n 0 = 1 := by
  simp only [elemSymmMonoid, Finset.powersetCard_zero, Finset.sum_singleton, Finset.notMem_empty,
    ↓reduceIte, MonoidAlgebra.one_def]
  rfl

@[simp]
theorem elemSymmInvMonoid_zero (R : Type*) [CommSemiring R] (n : ℕ) :
    elemSymmInvMonoid R n 0 = 1 := by
  simp only [elemSymmInvMonoid, Finset.powersetCard_zero, Finset.sum_singleton,
    Finset.notMem_empty, ↓reduceIte, MonoidAlgebra.one_def]
  rfl

@[simp]
theorem elemSymmMonoid_of_gt (R : Type*) [CommSemiring R] {n j : ℕ} (hj : n < j) :
    elemSymmMonoid R n j = 0 := by
  rw [elemSymmMonoid]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  exfalso
  have hle := Finset.card_le_card (Finset.mem_powersetCard.mp hS).1
  rw [(Finset.mem_powersetCard.mp hS).2, Finset.card_univ, Fintype.card_fin] at hle
  omega

@[simp]
theorem elemSymmInvMonoid_of_gt (R : Type*) [CommSemiring R] {n j : ℕ} (hj : n < j) :
    elemSymmInvMonoid R n j = 0 := by
  rw [elemSymmInvMonoid]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  exfalso
  have hle := Finset.card_le_card (Finset.mem_powersetCard.mp hS).1
  rw [(Finset.mem_powersetCard.mp hS).2, Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma prod_single_ofAdd_eq (R : Type*) [CommSemiring R] {n : ℕ} (a : ℤ)
    (T : Finset (Fin n)) :
    T.prod (fun i : Fin n ↦
      MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i a)) (1 : R)) =
      MonoidAlgebra.single
        (Multiplicative.ofAdd fun i : Fin n ↦ if i ∈ T then a else 0) (1 : R) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [MonoidAlgebra.one_def]; rfl
  | insert x T hx ih =>
    rw [Finset.prod_insert hx, ih, MonoidAlgebra.single_mul_single, one_mul]
    congr 1; ext k
    by_cases hkx : k = x
    · subst hkx; simp [hx]
    · simp [hkx]

theorem elemSymmMonoid_eq_esymm (R : Type*) [CommSemiring R] (n j : ℕ) :
    elemSymmMonoid R n j =
      (Finset.univ.val.map fun i : Fin n ↦
        MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) (1 : R)).esymm j := by
  rw [Finset.esymm_map_val]
  exact Finset.sum_congr rfl fun S _ ↦ (prod_single_ofAdd_eq R 1 S).symm

theorem elemSymmInvMonoid_eq_esymm (R : Type*) [CommSemiring R] (n j : ℕ) :
    elemSymmInvMonoid R n j =
      (Finset.univ.val.map fun i : Fin n ↦
        MonoidAlgebra.single
          (Multiplicative.ofAdd (Pi.single i (-1 : ℤ))) (1 : R)).esymm j := by
  rw [Finset.esymm_map_val]
  exact Finset.sum_congr rfl fun S _ ↦ (prod_single_ofAdd_eq R (-1) S).symm

/-- Multiplying `[(-1, ..., -1)]` by `e_{n - j}(X)` produces `e_j(X⁻¹)` for `j ≤ n`. -/
theorem single_neg_ones_mul_elemSymmMonoid (R : Type*) [CommSemiring R] {n j : ℕ} (hj : j ≤ n) :
    MonoidAlgebra.single (Multiplicative.ofAdd fun _ : Fin n ↦ (-1 : ℤ)) (1 : R) *
        elemSymmMonoid R n (n - j) =
      elemSymmInvMonoid R n j := by
  rw [elemSymmMonoid, Finset.mul_sum, elemSymmInvMonoid]
  refine Finset.sum_bij (fun T _ ↦ Tᶜ) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powersetCard] at hT ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hT.2]; omega⟩
  · intro T₁ _ T₂ _ h
    exact compl_inj_iff.mp h
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    refine ⟨Sᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_compl, Fintype.card_fin, hS.2]⟩, compl_compl S⟩
  · intro T _
    rw [MonoidAlgebra.single_mul_single, one_mul]
    congr 1; ext k
    by_cases hk : k ∈ T <;> simp [hk]

end SatakeDefinitions

section CommutativityAndAntiInvolutionRing

private noncomputable def transposeSphericalAntiInvolution (F : Type*) [Field F] [ValuativeRel F]
    (n : ℕ) :
    HeckeAntiInvolution (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)) :=
  HeckeAntiInvolution.ofAmbient
    (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n)).toMonoidHom
    Matrix.GeneralLinearGroup.transposeMulEquiv_transposeMulEquiv
    (fun g hg ↦ by
      rw [mem_integralSubgroup_iff] at hg ⊢
      constructor <;> intro i j
      · simpa [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv] using hg.1 j i
      · have hinv : ((transposeMulEquiv (Fin n)).toMonoidHom g).unop⁻¹ =
            ((transposeMulEquiv (Fin n)).toMonoidHom g⁻¹).unop := by
          apply inv_eq_of_mul_eq_one_right
          rw [← MulOpposite.unop_mul]
          change ((transposeMulEquiv (Fin n) g⁻¹ * transposeMulEquiv (Fin n) g).unop) = 1
          rw [← map_mul, inv_mul_cancel, map_one, MulOpposite.unop_one]
        rw [hinv]
        change (((transposeMulEquiv (Fin n) g⁻¹).unop : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F) i j ∈ (𝒪[F] : Subring F)
        rw [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv, Matrix.transpose_apply]
        exact hg.2 j i)
    (fun _ _ ↦ Submonoid.mem_top _)

private lemma transposeSphericalAntiInvolution_fixes_coset (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
    (D : HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))) :
    (transposeSphericalAntiInvolution F n).onHeckeCoset D = D := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
  obtain ⟨lam, hlam⟩ := exists_cartan_decomp hπ (D.rep : GL (Fin n) F)
  let K := integralSubgroup (Fin n) (𝒪[F] : Subring F)
  let ιT := transposeSphericalAntiInvolution F n
  rw [← HeckeCoset.mk_rep D, HeckeAntiInvolution.onHeckeCoset_mk, HeckeCoset.eq_iff]
  refine DoubleCoset.doubleCoset_eq_of_mem ?_
  have heq_dc : DoubleCoset.doubleCoset (cartanDiag π lam.val : GL (Fin n) F) (K : Set _) K =
      DoubleCoset.doubleCoset (D.rep : GL (Fin n) F) (K : Set _) K :=
    (DoubleCoset.doubleCoset_eq_of_mem hlam).symm
  have hmem_x : (cartanDiag π lam.val : GL (Fin n) F) ∈
      DoubleCoset.doubleCoset (D.rep : GL (Fin n) F) (K : Set _) K := by
    rw [← heq_dc]; exact DoubleCoset.mem_doubleCoset_self _ _ _
  have hself : ιT.bar (cartanDiag π lam.val : GL (Fin n) F) (Submonoid.mem_top _) =
      cartanDiag π lam.val := by
    dsimp only [ιT, transposeSphericalAntiInvolution]
    erw [HeckeAntiInvolution.ofAmbient_bar (G := GL (Fin n) F)]
    apply Units.ext
    change (((transposeMulEquiv (Fin n) (cartanDiag π lam.val)).unop : GL (Fin n) F) :
      Matrix (Fin n) (Fin n) F) = (cartanDiag π lam.val : Matrix (Fin n) (Fin n) F)
    rw [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv, coe_cartanDiag]
    ext i j; simp [Matrix.diagonal_apply, eq_comm]
    by_cases hij : i = j <;> simp [hij]
  have hfix_diag : ιT.bar (cartanDiag π lam.val : GL (Fin n) F) (Submonoid.mem_top _) ∈
      DoubleCoset.doubleCoset (D.rep : GL (Fin n) F) (K : Set _) K := by
    rw [hself]; exact hmem_x
  exact HeckeAntiInvolution.bar_mem_doubleCoset_self_of_mem ιT D.rep.2 hmem_x hfix_diag

/-- **Shimura commutativity of the spherical Hecke algebra**:
`𝕋(⊤, integralSubgroup (Fin n) 𝒪[F], R)` is commutative over any commutative semiring `R`. -/
theorem glSphericalHecke_mul_comm (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (R : Type*) [CommSemiring R] {n : ℕ}
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))]
    (f g : 𝕋 (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R) :
    f * g = g * f :=
  HeckeCosetModule.mul_comm_of_antiInvolution R (transposeSphericalAntiInvolution F n)
    (transposeSphericalAntiInvolution_fixes_coset F n) f g

/-- The canonical inversion anti-involution bundled as a ring automorphism on the commutative
spherical Hecke ring `𝕋(⊤, integralSubgroup (Fin n) 𝒪[F], R)`. -/
noncomputable def glSphericalInvRingEquiv (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R : Type*) [CommRing R] (n : ℕ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R ≃+*
      𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R where
  toFun := (sphericalAntiInvolution F n).onHeckeRing R
  invFun := (sphericalAntiInvolution F n).onHeckeRing R
  left_inv f := (sphericalAntiInvolution F n).onHeckeRing_onHeckeRing f
  right_inv f := (sphericalAntiInvolution F n).onHeckeRing_onHeckeRing f
  map_mul' f g := by
    rw [(sphericalAntiInvolution F n).onHeckeRing_mul, glSphericalHecke_mul_comm F R]
  map_add' := ((sphericalAntiInvolution F n).onHeckeRing R).map_add

@[simp, grind =]
theorem glSphericalInvRingEquiv_apply (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (R : Type*) [CommRing R] (n : ℕ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))]
    (f : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R) :
    glSphericalInvRingEquiv F R n f = (sphericalAntiInvolution F n).onHeckeRing R f := by
  unfold glSphericalInvRingEquiv; rfl

end CommutativityAndAntiInvolutionRing

section MinusculeSatakeProof

private def permGL' (F : Type*) [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n)) : GL (Fin n) F where
  val := σ.permMatrix F
  inv := σ⁻¹.permMatrix F
  val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

private lemma permGL'_val_apply (F : Type*) [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    (permGL' F σ).val i j = if σ i = j then 1 else 0 := by
  change (Equiv.Perm.permMatrix F σ i j) = _
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

private def diagS (F : Type*) [Field F] {n : ℕ} (ϖ : Fˣ) (S : Finset (Fin n)) :
    GL (Fin n) F :=
  cartanDiag ϖ (Multiplicative.ofAdd fun i : Fin n ↦ if i ∈ S then (1 : ℤ) else 0)

private lemma coe_diagS (F : Type*) [Field F] {n : ℕ} (ϖ : Fˣ) (S : Finset (Fin n)) :
    (diagS F ϖ S : Matrix (Fin n) (Fin n) F) =
      Matrix.diagonal fun i : Fin n ↦ if i ∈ S then (ϖ : F) else 1 := by
  ext i k
  rw [diagS, coe_cartanDiag]
  simp only [Matrix.diagonal_apply, toAdd_ofAdd]
  split_ifs <;> simp

private lemma diagS_inv (F : Type*) [Field F] {n : ℕ} (ϖ : Fˣ) (S : Finset (Fin n)) :
    (diagS F ϖ S)⁻¹ =
      cartanDiag ϖ (Multiplicative.ofAdd fun x : Fin n ↦ if x ∈ S then (-1 : ℤ) else 0) := by
  apply inv_eq_of_mul_eq_one_right
  ext u v
  simp only [Units.val_mul, coe_diagS, coe_cartanDiag, Matrix.mul_diagonal,
    Matrix.diagonal_apply, Units.val_one, Matrix.one_apply, toAdd_ofAdd]
  by_cases huv : u = v
  · subst huv; by_cases hu : u ∈ S <;> simp [hu]
  · simp [huv]

private lemma coe_diagS_inv_apply (F : Type*) [Field F] {n : ℕ} (ϖ : Fˣ) (S : Finset (Fin n))
    (i a : Fin n) :
    ((diagS F ϖ S)⁻¹).val i a = if i = a then (if i ∈ S then (ϖ : F)⁻¹ else 1) else 0 := by
  rw [diagS_inv, coe_cartanDiag, Matrix.diagonal_apply]
  by_cases hia : i = a
  · subst hia; by_cases hi : i ∈ S <;> simp [hi]
  · simp [hia]

private lemma coe_diagS_apply (F : Type*) [Field F] {n : ℕ} (ϖ : Fˣ) (S : Finset (Fin n))
    (a k : Fin n) :
    (diagS F ϖ S).val a k = if a = k then (if k ∈ S then (ϖ : F) else 1) else 0 := by
  rw [coe_diagS, Matrix.diagonal_apply]
  by_cases hak : a = k
  · subst hak; split_ifs <;> simp
  · simp [hak]

private lemma diagS_mem_upperTriangular (F : Type*) [Field F] {n : ℕ} (ϖ : Fˣ)
    (S : Finset (Fin n)) :
    diagS F ϖ S ∈ TauCeti.upperTriangularGroup (Fin n) F := by
  rw [TauCeti.UpperTriangularGroup.mem_iff]
  intro i k hik
  simp [coe_diagS, ne_of_gt (show k < i from hik)]

variable (F : Type*) [Field F] [ValuativeRel F]

private lemma permGL'_mem_integralSubgroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permGL' F σ ∈ integralSubgroup (Fin n) (𝒪[F] : Subring F) := by
  rw [mem_integralSubgroup_iff]
  constructor <;> intro i j <;> change (Equiv.Perm.permMatrix F _ i j) ∈ (𝒪[F] : Subring F) <;>
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply] <;> split_ifs <;>
    simp

private lemma mem_integralSubgroup_of_entries_of_det_inv {n : ℕ} (A : GL (Fin n) F)
    (hA : ∀ i k, A.val i k ∈ (𝒪[F] : Subring F))
    (hdet : (A.det : F)⁻¹ ∈ (𝒪[F] : Subring F)) :
    A ∈ integralSubgroup (Fin n) (𝒪[F] : Subring F) := by
  rw [mem_integralSubgroup_iff]
  refine ⟨hA, fun i k ↦ ?_⟩
  let A_O : Matrix (Fin n) (Fin n) 𝒪[F] := Matrix.of fun a b ↦ ⟨A.val a b, hA a b⟩
  have hmap : (𝒪[F]).subtype.mapMatrix A_O = A.val := by ext a b; rfl
  have hadj : A.val.adjugate = (𝒪[F]).subtype.mapMatrix A_O.adjugate := by
    rw [← hmap, ← RingHom.map_adjugate]
  have hinv_coe : (A⁻¹).val = A.val⁻¹ := (Matrix.inv_eq_left_inv A.inv_val).symm
  have hinv_eq : (A⁻¹).val = (A.det : F)⁻¹ • A.val.adjugate := by
    rw [hinv_coe, Matrix.inv_def]
    congr 1
    change Ring.inverse (A.det : F) = (A.det : F)⁻¹
    rw [Ring.inverse_unit, Units.val_inv_eq_inv_val]
  change (A⁻¹).val i k ∈ (𝒪[F] : Subring F)
  rw [hinv_eq, Matrix.smul_apply, smul_eq_mul, hadj]
  exact mul_mem hdet (A_O.adjugate i k).2

private noncomputable def repRes (x : 𝓀[F]) : 𝒪[F] :=
  Function.surjInv IsLocalRing.residue_surjective x

private lemma residue_repRes (x : 𝓀[F]) : IsLocalRing.residue 𝒪[F] (repRes F x) = x :=
  Function.surjInv_eq IsLocalRing.residue_surjective x

private def pairSet (n : ℕ) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S

private noncomputable def unitriangMat {n : ℕ} (S : Finset (Fin n))
    (c : pairSet n S → 𝓀[F]) : Matrix (Fin n) (Fin n) F :=
  fun i k ↦ if h : (i, k) ∈ pairSet n S then (repRes F (c ⟨(i, k), h⟩) : F) else 0

private lemma unitriangMat_mul_eq_zero {n : ℕ} (S : Finset (Fin n))
    (c₁ c₂ : pairSet n S → 𝓀[F]) :
    unitriangMat F S c₁ * unitriangMat F S c₂ = 0 := by
  ext i k; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  dsimp only [unitriangMat]
  split_ifs with h1 h2
  · exact absurd ((Finset.mem_filter.mp h2).2).2.1 ((Finset.mem_filter.mp h1).2).2.2
  · simp
  · simp
  · simp

private noncomputable def upperUnitriangS {n : ℕ} (S : Finset (Fin n))
    (c : pairSet n S → 𝓀[F]) : GL (Fin n) F where
  val := 1 + unitriangMat F S c
  inv := 1 - unitriangMat F S c
  val_inv := by
    have h0 := unitriangMat_mul_eq_zero F S c c
    calc (1 + unitriangMat F S c) * (1 - unitriangMat F S c)
        = 1 - unitriangMat F S c * unitriangMat F S c := by noncomm_ring
      _ = 1 := by rw [h0, sub_zero]
  inv_val := by
    have h0 := unitriangMat_mul_eq_zero F S c c
    calc (1 - unitriangMat F S c) * (1 + unitriangMat F S c)
        = 1 - unitriangMat F S c * unitriangMat F S c := by noncomm_ring
      _ = 1 := by rw [h0, sub_zero]

private lemma upperUnitriangS_mem_integralSubgroup {n : ℕ} (S : Finset (Fin n))
    (c : pairSet n S → 𝓀[F]) :
    upperUnitriangS F S c ∈ integralSubgroup (Fin n) (𝒪[F] : Subring F) := by
  rw [mem_integralSubgroup_iff]
  constructor <;> intro i k
  · change (1 + unitriangMat F S c) i k ∈ (𝒪[F] : Subring F)
    rw [Matrix.add_apply, Matrix.one_apply]
    refine add_mem (by split_ifs <;> simp) ?_
    dsimp only [unitriangMat]
    split_ifs with h
    · exact (repRes F (c ⟨(i, k), h⟩)).2
    · simp
  · change (1 - unitriangMat F S c) i k ∈ (𝒪[F] : Subring F)
    rw [Matrix.sub_apply, Matrix.one_apply]
    refine sub_mem (by split_ifs <;> simp) ?_
    dsimp only [unitriangMat]
    split_ifs with h
    · exact (repRes F (c ⟨(i, k), h⟩)).2
    · simp

private lemma upperUnitriangS_mem_upperTriangular {n : ℕ} (S : Finset (Fin n))
    (c : pairSet n S → 𝓀[F]) :
    upperUnitriangS F S c ∈ TauCeti.upperTriangularGroup (Fin n) F := by
  rw [TauCeti.UpperTriangularGroup.mem_iff]
  intro i k hik
  simp only [upperUnitriangS, Matrix.add_apply, Matrix.one_apply, unitriangMat, pairSet,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have hne : i ≠ k := ne_of_gt (show k < i from hik)
  have hnotlt : ¬ (i < k ∧ i ∈ S ∧ k ∉ S) := fun h ↦ lt_asymm hik h.1
  simp [hne, hnotlt]

private noncomputable def cosetRep {n : ℕ} (ϖ : Fˣ) (S : Finset (Fin n))
    (c : pairSet n S → 𝓀[F]) : GL (Fin n) F :=
  upperUnitriangS F S c * diagS F ϖ S

private lemma cosetRep_mem_upperTriangular {n : ℕ} (ϖ : Fˣ) (S : Finset (Fin n))
    (c : pairSet n S → 𝓀[F]) :
    cosetRep F ϖ S c ∈ TauCeti.upperTriangularGroup (Fin n) F :=
  (TauCeti.upperTriangularGroup (Fin n) F).mul_mem
    (upperUnitriangS_mem_upperTriangular F S c) (diagS_mem_upperTriangular F ϖ S)

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private lemma toAdd_normalizedValuation_det_eq_zero_of_mem_integral {n : ℕ} {k : GL (Fin n) F}
    (hk : k ∈ integralSubgroup (Fin n) (𝒪[F] : Subring F)) :
    (TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det k)).toAdd = 0 := by
  rw [mem_integralSubgroup_iff] at hk
  let k_O : Matrix (Fin n) (Fin n) 𝒪[F] := Matrix.of fun a b ↦ ⟨k.val a b, hk.1 a b⟩
  let k_O' : Matrix (Fin n) (Fin n) 𝒪[F] := Matrix.of fun a b ↦ ⟨k.inv a b, hk.2 a b⟩
  have hmap1 : (𝒪[F]).subtype.mapMatrix k_O = k.val := by ext a b; rfl
  have hmap2 : (𝒪[F]).subtype.mapMatrix k_O' = k.inv := by ext a b; rfl
  have hmem1 : ((Matrix.GeneralLinearGroup.det k : Fˣ) : F) ∈ (𝒪[F] : Subring F) := by
    change k.val.det ∈ (𝒪[F] : Subring F)
    rw [← hmap1, ← RingHom.map_det]
    exact k_O.det.2
  have hmem2 : (((Matrix.GeneralLinearGroup.det k)⁻¹ : Fˣ) : F) ∈ (𝒪[F] : Subring F) := by
    have hinv_det : ((k.det⁻¹ : Fˣ) : F) = k.inv.det := by
      have h := (map_inv Matrix.GeneralLinearGroup.det k).symm
      rw [h]; rfl
    rw [hinv_det, ← hmap2, ← RingHom.map_det]
    exact k_O'.det.2
  have hpos : 0 ≤ (TauCeti.normalizedValuation F
      (Matrix.GeneralLinearGroup.det k)).toAdd :=
    (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mp hmem1
  have hneg : 0 ≤ -(TauCeti.normalizedValuation F
      (Matrix.GeneralLinearGroup.det k)).toAdd := by
    rw [← toAdd_inv, ← map_inv]
    exact (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mp hmem2
  omega

private lemma mem_maximalIdeal_iff_inv_uniformizer_mul_mem {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer F ϖ) (x : 𝒪[F]) :
    x ∈ IsLocalRing.maximalIdeal 𝒪[F] ↔ (ϖ : F)⁻¹ * (x : F) ∈ (𝒪[F] : Subring F) := by
  obtain ⟨ϖ₀, hϖ₀, hϖ₀_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  rw [hϖ₀.maximalIdeal_eq, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    change (ϖ : F)⁻¹ * ((ϖ₀ : F) * (y : F)) ∈ (𝒪[F] : Subring F)
    rw [hϖ₀_eq, inv_mul_cancel_left₀ ϖ.ne_zero]
    exact y.2
  · intro hmul
    refine ⟨⟨(ϖ : F)⁻¹ * (x : F), hmul⟩, ?_⟩
    ext1
    change (x : F) = (ϖ₀ : F) * ((ϖ : F)⁻¹ * (x : F))
    rw [hϖ₀_eq, mul_inv_cancel_left₀ ϖ.ne_zero]

private lemma coweightHom_cosetRep {n : ℕ} {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (S : Finset (Fin n)) (c : pairSet n S → 𝓀[F]) :
    coweightHom F n ⟨cosetRep F ϖ S c, cosetRep_mem_upperTriangular F ϖ S c⟩ =
      Multiplicative.ofAdd (fun i : Fin n ↦ if i ∈ S then (1 : ℤ) else 0) := by
  ext1; ext i
  rw [coweightHom_apply, toAdd_ofAdd]
  have hd : TauCeti.UpperTriangularGroup.diag
      ⟨cosetRep F ϖ S c, cosetRep_mem_upperTriangular F ϖ S c⟩ i =
      if i ∈ S then ϖ else 1 := by
    apply Units.ext
    rw [TauCeti.UpperTriangularGroup.diag_apply_val]
    change ((upperUnitriangS F S c).val * (diagS F ϖ S).val) i i = _
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · have hii : (i, i) ∉ pairSet n S := by simp [pairSet]
      have hu : (upperUnitriangS F S c).val i i = 1 := by simp [upperUnitriangS, unitriangMat, hii]
      simp [hu, coe_diagS]
      split_ifs <;> simp
    · intro m _ hm
      simp [coe_diagS, hm]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hd]
  split_ifs with hi
  · rw [(TauCeti.isUniformizer_def ϖ).mp hϖ]; rfl
  · simp

private lemma cosetRep_mem_doubleCoset {n j : ℕ} (hj : j ≤ n) (ϖ : Fˣ)
    {S : Finset (Fin n)} (hS : S.card = j) (c : pairSet n S → 𝓀[F]) :
    cosetRep F ϖ S c ∈ DoubleCoset.doubleCoset (minusculeDiag ϖ j : GL (Fin n) F)
      (integralSubgroup (Fin n) (𝒪[F] : Subring F) : Set (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)) := by
  let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < j
  have hT_card : T.card = j := by
    have heq : T = (Finset.range j).attachFin
        (fun m hm ↦ lt_of_lt_of_le (Finset.mem_range.mp hm) hj) := by ext i; simp [T]
    rw [heq, Finset.card_attachFin, Finset.card_range]
  have hSc_card : Sᶜ.card = n - j := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have hTc_card : Tᶜ.card = n - j := by rw [Finset.card_compl, Fintype.card_fin, hT_card]
  let e1 : {i : Fin n // i ∈ S} ≃ {i : Fin n // i ∈ T} :=
    (S.equivFin.trans (Equiv.cast (congrArg Fin hS))).trans
      ((T.equivFin.trans (Equiv.cast (congrArg Fin hT_card))).symm)
  let e2' : {i : Fin n // i ∈ Sᶜ} ≃ {i : Fin n // i ∈ Tᶜ} :=
    (Sᶜ.equivFin.trans (Equiv.cast (congrArg Fin hSc_card))).trans
      ((Tᶜ.equivFin.trans (Equiv.cast (congrArg Fin hTc_card))).symm)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.Set.sumCompl (S : Set (Fin n))).symm.trans
      ((Equiv.sumCongr e1 (Equiv.subtypeEquivRight (by simp) |>.trans e2' |>.trans
        (Equiv.subtypeEquivRight (by simp)))).trans (Equiv.Set.sumCompl (T : Set (Fin n))))
  have hσ_iff : ∀ i : Fin n, ((σ i : ℕ) < j ↔ i ∈ S) := fun i ↦ by
    by_cases hi : i ∈ S
    · have hmem : σ i ∈ (T : Set (Fin n)) := by
        have h1 : (Equiv.Set.sumCompl (S : Set (Fin n))).symm i = Sum.inl ⟨i, hi⟩ :=
          Equiv.Set.sumCompl_symm_apply_of_mem hi
        change ((Equiv.Set.sumCompl (T : Set (Fin n)))
          ((Equiv.sumCongr e1 _) ((Equiv.Set.sumCompl (S : Set (Fin n))).symm i))) ∈
          (T : Set (Fin n))
        rw [h1]; exact (e1 ⟨i, hi⟩).2
      exact ⟨fun _ ↦ hi, fun _ ↦ (Finset.mem_filter.mp hmem).2⟩
    · have hmem : σ i ∉ (T : Set (Fin n)) := by
        have h1 : (Equiv.Set.sumCompl (S : Set (Fin n))).symm i = Sum.inr ⟨i, hi⟩ :=
          Equiv.Set.sumCompl_symm_apply_of_notMem hi
        change ((Equiv.Set.sumCompl (T : Set (Fin n)))
          ((Equiv.sumCongr e1 _) ((Equiv.Set.sumCompl (S : Set (Fin n))).symm i))) ∉
          (T : Set (Fin n))
        rw [h1]; exact ((e2' ⟨i, Finset.mem_compl.mpr hi⟩).2 |> Finset.mem_compl.mp)
      exact ⟨fun hlt ↦
          absurd (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ (σ i), hlt⟩)) hmem,
        fun h ↦ absurd h hi⟩
  have hconj : permGL' F σ * minusculeDiag ϖ j * (permGL' F σ)⁻¹ = diagS F ϖ S := by
    apply Units.ext; ext a b
    have hPinv : ((permGL' F (n := n) σ)⁻¹).val = (permGL' F (n := n) σ⁻¹).val := rfl
    change ((permGL' F (n := n) σ).val * (minusculeDiag (n := n) ϖ j).val *
        ((permGL' F (n := n) σ)⁻¹).val) a b = (diagS F (n := n) ϖ S).val a b
    rw [hPinv, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (σ a)]
    · have hright : ((minusculeDiag (n := n) ϖ j).val *
          (permGL' F (n := n) σ⁻¹).val) (σ a) b =
          (if (σ a : ℕ) < j then (ϖ : F) else 1) * (if a = b then 1 else 0) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (σ a)]
        · rw [permGL'_val_apply, show σ⁻¹ (σ a) = a by simp]
          simp only [coe_minusculeDiag, Matrix.diagonal_apply]
          split_ifs <;> simp
        · intro m _ hm; simp [coe_minusculeDiag, hm.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [permGL'_val_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, hright]
      by_cases hab : a = b
      · subst hab; simp only [coe_diagS, Matrix.diagonal_apply, ↓reduceIte, hσ_iff a]
        split_ifs <;> simp
      · simp [hab, coe_diagS]
    · intro m _ hm; rw [permGL'_val_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hm),
      zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [DoubleCoset.mem_doubleCoset]
  refine ⟨upperUnitriangS F S c * permGL' F σ,
    (integralSubgroup (Fin n) (𝒪[F] : Subring F)).mul_mem
      (upperUnitriangS_mem_integralSubgroup F S c) (permGL'_mem_integralSubgroup F σ),
    (permGL' F σ)⁻¹,
    (integralSubgroup (Fin n) (𝒪[F] : Subring F)).inv_mem (permGL'_mem_integralSubgroup F σ), ?_⟩
  exact (calc upperUnitriangS F S c * permGL' F σ * minusculeDiag ϖ j * (permGL' F σ)⁻¹
      = upperUnitriangS F S c * (permGL' F σ * minusculeDiag ϖ j * (permGL' F σ)⁻¹) := by group
    _ = upperUnitriangS F S c * diagS F ϖ S := by rw [hconj]
    _ = cosetRep F ϖ S c := rfl).symm

private lemma cosetRep_injective {n j : ℕ} {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {S₁ S₂ : {S : Finset (Fin n) // S.card = j}}
    (c₁ : pairSet n S₁.1 → 𝓀[F]) (c₂ : pairSet n S₂.1 → 𝓀[F])
    (heq : HeckeCoset.mk ⊥ (integralSubgroup (Fin n) (𝒪[F] : Subring F))
        ⟨cosetRep F ϖ S₁.1 c₁, Submonoid.mem_top _⟩ =
      HeckeCoset.mk ⊥ (integralSubgroup (Fin n) (𝒪[F] : Subring F))
        ⟨cosetRep F ϖ S₂.1 c₂, Submonoid.mem_top _⟩) :
    (⟨S₁, c₁⟩ : Σ S : {S : Finset (Fin n) // S.card = j}, (pairSet n S.1 → 𝓀[F])) =
      ⟨S₂, c₂⟩ := by
  rw [HeckeCoset.mk_bot_eq_mk_bot] at heq
  let M : GL (Fin n) F := (cosetRep F ϖ S₁.1 c₁)⁻¹ * cosetRep F ϖ S₂.1 c₂
  have hMK : M ∈ integralSubgroup (Fin n) (𝒪[F] : Subring F) := heq
  have hMB : M ∈ TauCeti.upperTriangularGroup (Fin n) F :=
    (TauCeti.upperTriangularGroup (Fin n) F).mul_mem
      ((TauCeti.upperTriangularGroup (Fin n) F).inv_mem (cosetRep_mem_upperTriangular F ϖ S₁.1 c₁))
      (cosetRep_mem_upperTriangular F ϖ S₂.1 c₂)
  have hker : coweightHom F n ⟨M, hMB⟩ = 1 :=
    integralSubgroup_le_ker_coweightHom (F := F) n (Subgroup.mem_subgroupOf.mpr hMK)
  have hcw : coweightHom F n ⟨cosetRep F ϖ S₁.1 c₁, cosetRep_mem_upperTriangular F ϖ S₁.1 c₁⟩ =
      coweightHom F n ⟨cosetRep F ϖ S₂.1 c₂, cosetRep_mem_upperTriangular F ϖ S₂.1 c₂⟩ := by
    have hmul : (⟨M, hMB⟩ : TauCeti.upperTriangularGroup (Fin n) F) =
        (⟨cosetRep F ϖ S₁.1 c₁, cosetRep_mem_upperTriangular F ϖ S₁.1 c₁⟩)⁻¹ *
          ⟨cosetRep F ϖ S₂.1 c₂, cosetRep_mem_upperTriangular F ϖ S₂.1 c₂⟩ := rfl
    rw [hmul, map_mul, map_inv, inv_mul_eq_one] at hker; exact hker
  rw [coweightHom_cosetRep F hϖ S₁.1 c₁, coweightHom_cosetRep F hϖ S₂.1 c₂] at hcw
  have hS : S₁ = S₂ := by
    ext1; ext i
    have hi := congrFun (congrArg Multiplicative.toAdd hcw) i
    simp only [toAdd_ofAdd] at hi
    by_cases h1 : i ∈ S₁.1 <;> by_cases h2 : i ∈ S₂.1 <;> simp [h1, h2] at hi ⊢
  subst hS
  congr 1; funext p
  rcases p with ⟨⟨i, k⟩, hp⟩
  have hp_spec := (Finset.mem_filter.mp hp).2
  have hMK_entry : M.val i k ∈ (𝒪[F] : Subring F) := (mem_integralSubgroup_iff.mp hMK).1 i k
  have hM_entry : M.val i k =
      (ϖ : F)⁻¹ * ((repRes F (c₂ ⟨(i, k), hp⟩) : F) - (repRes F (c₁ ⟨(i, k), hp⟩) : F)) := by
    have hU : ((upperUnitriangS F S₁.1 c₁)⁻¹ * upperUnitriangS F S₁.1 c₂).val i k =
        (repRes F (c₂ ⟨(i, k), hp⟩) : F) - (repRes F (c₁ ⟨(i, k), hp⟩) : F) := by
      have hm : (1 - unitriangMat F S₁.1 c₁) * (1 + unitriangMat F S₁.1 c₂) =
          1 + unitriangMat F S₁.1 c₂ - unitriangMat F S₁.1 c₁ := by
        calc (1 - unitriangMat F S₁.1 c₁) * (1 + unitriangMat F S₁.1 c₂)
            = 1 + unitriangMat F S₁.1 c₂ - unitriangMat F S₁.1 c₁ -
                unitriangMat F S₁.1 c₁ * unitriangMat F S₁.1 c₂ := by noncomm_ring
          _ = 1 + unitriangMat F S₁.1 c₂ - unitriangMat F S₁.1 c₁ := by
                rw [unitriangMat_mul_eq_zero, sub_zero]
      change ((1 - unitriangMat F S₁.1 c₁) * (1 + unitriangMat F S₁.1 c₂)) i k = _
      rw [hm]
      simp [unitriangMat, hp_spec.1.ne, hp]
    have hD : M = (diagS F ϖ S₁.1)⁻¹ *
        ((upperUnitriangS F S₁.1 c₁)⁻¹ * upperUnitriangS F S₁.1 c₂) * diagS F ϖ S₁.1 := by
      dsimp only [M, cosetRep]; group
    rw [hD]
    change (((diagS F ϖ S₁.1)⁻¹).val *
        ((upperUnitriangS F S₁.1 c₁)⁻¹ * upperUnitriangS F S₁.1 c₂).val *
        (diagS F ϖ S₁.1).val) i k = _
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [coe_diagS_inv_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp_spec.2.1 h)]
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · rw [coe_diagS_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hp_spec.2.2), mul_one, hU]
      · intro a _ ha; simp [coe_diagS_apply, ha]
      · intro h; exact absurd (Finset.mem_univ k) h
    · intro a _ ha; simp [coe_diagS_inv_apply, ha.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hM_entry] at hMK_entry
  have hmemI := (mem_maximalIdeal_iff_inv_uniformizer_mul_mem F hϖ
    (repRes F (c₂ ⟨(i, k), hp⟩) - repRes F (c₁ ⟨(i, k), hp⟩))).mpr hMK_entry
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, residue_repRes, residue_repRes,
    sub_eq_zero] at hmemI
  exact hmemI.symm

private lemma cosetRep_surjective {n j : ℕ} (hj : j ≤ n) {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer F ϖ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))]
    (z : {z : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥
        (integralSubgroup (Fin n) (𝒪[F] : Subring F)) //
      z ∈ HeckeCoset.smulOrbit (integralSubgroup (Fin n) (𝒪[F] : Subring F))
        ⟨minusculeDiag ϖ j, Submonoid.mem_top _⟩ 1}) :
    ∃ (S : {S : Finset (Fin n) // S.card = j}) (c : pairSet n S.1 → 𝓀[F]),
      HeckeCoset.mk ⊥ (integralSubgroup (Fin n) (𝒪[F] : Subring F))
        ⟨cosetRep F ϖ S.1 c, Submonoid.mem_top _⟩ = z.1 := by
  have hzmem : (z.1.rep : GL (Fin n) F) ∈
      DoubleCoset.doubleCoset (minusculeDiag ϖ j : GL (Fin n) F)
        (integralSubgroup (Fin n) (𝒪[F] : Subring F) : Set (GL (Fin n) F))
        (integralSubgroup (Fin n) (𝒪[F] : Subring F)) := by
    have hsm := z.2
    rw [← HeckeCoset.mk_rep z.1, HeckeCoset.mk_bot_mem_smulOrbit_iff] at hsm
    simpa using hsm
  obtain ⟨b, hb, k, hk, hzk⟩ := exists_iwasawa_upper F n (z.1.rep : GL (Fin n) F)
  have hzb : HeckeCoset.mk ⊥ (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      ⟨b, Submonoid.mem_top _⟩ = z.1 := by
    rw [← HeckeCoset.mk_rep z.1, HeckeCoset.mk_bot_eq_mk_bot, hzk]
    change b⁻¹ * (b * k) ∈ integralSubgroup (Fin n) (𝒪[F] : Subring F)
    simpa using hk
  have hbDC : b ∈ DoubleCoset.doubleCoset (minusculeDiag ϖ j : GL (Fin n) F)
      (integralSubgroup (Fin n) (𝒪[F] : Subring F) : Set (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)) := by
    obtain ⟨k₁, hk₁, k₂, hk₂, hmul⟩ := DoubleCoset.mem_doubleCoset.mp hzmem
    rw [DoubleCoset.mem_doubleCoset]
    refine ⟨k₁, hk₁, k₂ * k⁻¹, (integralSubgroup (Fin n) (𝒪[F] : Subring F)).mul_mem hk₂
      ((integralSubgroup (Fin n) (𝒪[F] : Subring F)).inv_mem hk), ?_⟩
    rw [← mul_assoc, ← hmul, hzk]
    group
  obtain ⟨k₁, hk₁, k₂, hk₂, hbmul⟩ := DoubleCoset.mem_doubleCoset.mp hbDC
  have hϖO : (ϖ : F) ∈ (𝒪[F] : Subring F) := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      (TauCeti.isUniformizer_def ϖ).mp hϖ]
    simp
  have hbO : ∀ a c : Fin n, b.val a c ∈ (𝒪[F] : Subring F) := by
    intro a c
    have h1 : ∀ u v : Fin n, (k₁ * minusculeDiag ϖ j * k₂).val u v ∈ (𝒪[F] : Subring F) := by
      have hgO : ∀ p q : Fin n,
          (minusculeDiag ϖ j : GL (Fin n) F).val p q ∈ (𝒪[F] : Subring F) := by
        intro p q; simp only [coe_minusculeDiag, Matrix.diagonal_apply]
        split_ifs <;> simp [hϖO]
      have hkg : ∀ u q : Fin n,
          (k₁.val * (minusculeDiag ϖ j : GL (Fin n) F).val) u q ∈ (𝒪[F] : Subring F) := by
        intro u q; rw [Matrix.mul_apply]
        exact sum_mem fun m _ ↦ mul_mem ((mem_integralSubgroup_iff.mp hk₁).1 u m) (hgO m q)
      intro u v
      change ((k₁.val * (minusculeDiag ϖ j : GL (Fin n) F).val) * k₂.val) u v ∈
        (𝒪[F] : Subring F)
      rw [Matrix.mul_apply]
      exact sum_mem fun m _ ↦ mul_mem (hkg u m) ((mem_integralSubgroup_iff.mp hk₂).1 m v)
    exact hbmul ▸ h1 a c
  have hbInvO : ∀ a c : Fin n, (ϖ : F) * b.inv a c ∈ (𝒪[F] : Subring F) := by
    intro a c
    have hbinv_eq : b⁻¹ = k₂⁻¹ * (minusculeDiag ϖ j)⁻¹ * k₁⁻¹ := by rw [hbmul]; group
    have hϖginv : ∀ p q : Fin n,
        (ϖ : F) * (minusculeDiag ϖ j : GL (Fin n) F).inv p q ∈ (𝒪[F] : Subring F) := by
      intro p q
      have hginv : (minusculeDiag ϖ j : GL (Fin n) F).inv =
          (cartanDiag ϖ (Multiplicative.ofAdd fun x : Fin n ↦
            if (x : ℕ) < j then (-1 : ℤ) else 0)).val := by
        change ((minusculeDiag ϖ j)⁻¹ : GL (Fin n) F).val = _
        rw [minusculeDiag_def, cartanDiag_inv]
        congr 2; ext x
        simp only [toAdd_inv, Pi.neg_apply, toAdd_minusculeCoweight_apply, toAdd_ofAdd]
        split_ifs <;> simp
      rw [hginv, coe_cartanDiag, Matrix.diagonal_apply]
      simp only [toAdd_ofAdd]
      split_ifs with hpq hx
      · simp
      · simp [hϖO]
      · simp
    have hk2i := (mem_integralSubgroup_iff.mp
      ((integralSubgroup (Fin n) (𝒪[F] : Subring F)).inv_mem hk₂)).1
    have hk1i := (mem_integralSubgroup_iff.mp
      ((integralSubgroup (Fin n) (𝒪[F] : Subring F)).inv_mem hk₁)).1
    have hmid : ∀ u q : Fin n,
        (ϖ : F) * ((k₂⁻¹).val * ((minusculeDiag ϖ j)⁻¹ : GL (Fin n) F).val) u q ∈
          (𝒪[F] : Subring F) := by
      intro u q; rw [Matrix.mul_apply, Finset.mul_sum]
      refine sum_mem fun m _ ↦ ?_
      rw [mul_left_comm]
      exact mul_mem (hk2i u m) (hϖginv m q)
    have hfull : (ϖ : F) * (k₂⁻¹ * (minusculeDiag ϖ j)⁻¹ * k₁⁻¹).val a c ∈
        (𝒪[F] : Subring F) := by
      change (ϖ : F) * (((k₂⁻¹).val * ((minusculeDiag ϖ j)⁻¹ : GL (Fin n) F).val) *
        (k₁⁻¹).val) a c ∈ (𝒪[F] : Subring F)
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine sum_mem fun m _ ↦ ?_
      rw [← mul_assoc]
      exact mul_mem (hmid a m) (hk1i m c)
    change (ϖ : F) * (b⁻¹).val a c ∈ (𝒪[F] : Subring F)
    rw [hbinv_eq]
    exact hfull
  let b_sub : TauCeti.upperTriangularGroup (Fin n) F := ⟨b, hb⟩
  let d : Fin n → Fˣ := TauCeti.UpperTriangularGroup.diag b_sub
  have hd_val : ∀ i : Fin n, (d i : F) = b.val i i := fun i ↦
    TauCeti.UpperTriangularGroup.diag_apply_val b_sub i
  have hd_bound : ∀ i : Fin n,
      (TauCeti.normalizedValuation F (d i)).toAdd = 0 ∨
      (TauCeti.normalizedValuation F (d i)).toAdd = 1 := by
    intro i
    have hpos : 0 ≤ (TauCeti.normalizedValuation F (d i)).toAdd := by
      rw [← TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, hd_val i]
      exact hbO i i
    have hle1 : (TauCeti.normalizedValuation F (d i)).toAdd ≤ 1 := by
      have hbinv_diag : b.inv i i = ((d i)⁻¹ : Fˣ) := by
        change ((b_sub⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F).val i i =
          (((d i)⁻¹ : Fˣ) : F)
        rw [← TauCeti.UpperTriangularGroup.diag_apply_val b_sub⁻¹ i]
        simp [d, map_inv]
      have hm := hbInvO i i
      rw [hbinv_diag] at hm
      have hm' : 0 ≤ (TauCeti.normalizedValuation F (ϖ * (d i)⁻¹)).toAdd :=
        (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mp hm
      rw [map_mul, toAdd_mul, map_inv, toAdd_inv, (TauCeti.isUniformizer_def ϖ).mp hϖ] at hm'
      simp only [toAdd_ofAdd] at hm'
      omega
    omega
  have hdet_tri : Matrix.GeneralLinearGroup.det b = ∏ i : Fin n, d i := by
    apply Units.ext
    change b.val.det = (Units.coeHom F) (∏ i : Fin n, d i)
    rw [map_prod,
      Matrix.det_of_isUpperTriangular (TauCeti.UpperTriangularGroup.isUpperTriangular b_sub)]
    exact Finset.prod_congr rfl fun i _ ↦ (hd_val i).symm
  have hsum_val : ∑ i : Fin n, (TauCeti.normalizedValuation F (d i)).toAdd = (j : ℤ) := by
    have hdet_b : (TauCeti.normalizedValuation F
        (Matrix.GeneralLinearGroup.det b)).toAdd = (j : ℤ) := by
      simp only [hbmul, map_mul, toAdd_mul,
        toAdd_normalizedValuation_det_eq_zero_of_mem_integral F hk₁,
        toAdd_normalizedValuation_det_eq_zero_of_mem_integral F hk₂, zero_add, add_zero]
      have hdg : Matrix.GeneralLinearGroup.det (minusculeDiag (n := n) ϖ j) =
          ∏ i : Fin n, (if (i : ℕ) < j then ϖ else 1) := by
        apply Units.ext
        change (minusculeDiag (n := n) ϖ j).val.det = (Units.coeHom F) (∏ i : Fin n, _)
        rw [map_prod, coe_minusculeDiag, Matrix.det_diagonal]
        exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
      rw [hdg, map_prod, toAdd_prod]
      have hsum_ind : ∑ i : Fin n, (TauCeti.normalizedValuation F
          (if (i : ℕ) < j then ϖ else 1)).toAdd =
          ∑ i : Fin n, if (i : ℕ) < j then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          split_ifs
          · rw [(TauCeti.isUniformizer_def ϖ).mp hϖ]; rfl
          · simp
      rw [hsum_ind]
      have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < j).card = j := by
        have heq : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < j) =
            (Finset.range j).attachFin
              (fun m hm ↦ lt_of_lt_of_le (Finset.mem_range.mp hm) hj) := by ext i; simp
        rw [heq, Finset.card_attachFin, Finset.card_range]
      simp [Finset.sum_boole, hcard_lt]
    rw [← hdet_b, hdet_tri, map_prod, toAdd_prod]
  let S : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ (TauCeti.normalizedValuation F (d i)).toAdd = 1
  have hS_card : S.card = j := by
    have hsplit : ∑ i : Fin n, (TauCeti.normalizedValuation F (d i)).toAdd = (S.card : ℤ) := by
      have hzero : ∀ i : Fin n, (TauCeti.normalizedValuation F (d i)).toAdd =
          if i ∈ S then (1 : ℤ) else 0 := fun i ↦ by
        rcases hd_bound i with h0 | h1
        · simp [S, h0]
        · simp [S, h1]
      simp_rw [hzero, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp
    omega
  have hu_unit : ∀ k : Fin n, k ∉ S → ∃ u : 𝒪[F]ˣ, (u : 𝒪[F]) = ⟨b.val k k, hbO k k⟩ := by
    intro k hkS
    have h0 : (TauCeti.normalizedValuation F (d k)).toAdd = 0 := by
      rcases hd_bound k with h | h
      · exact h
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩) hkS
    have hinv_mem : ((d k)⁻¹ : F) ∈ (𝒪[F] : Subring F) := by
      rw [← Units.val_inv_eq_inv_val, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
        map_inv, toAdd_inv, h0, neg_zero]
    refine ⟨⟨⟨b.val k k, hbO k k⟩, ⟨((d k)⁻¹ : F), hinv_mem⟩, ?_, ?_⟩, rfl⟩
    · ext1; change b.val k k * ((d k : F)⁻¹) = 1; rw [← hd_val k, mul_inv_cancel₀ (d k).ne_zero]
    · ext1; change ((d k : F)⁻¹) * b.val k k = 1; rw [← hd_val k, inv_mul_cancel₀ (d k).ne_zero]
  let uInv : ∀ k : Fin n, k ∉ S → 𝒪[F] := fun k hkS ↦ ((hu_unit k hkS).choose⁻¹ : 𝒪[F]ˣ)
  have huInv_spec : ∀ (k : Fin n) (hkS : k ∉ S),
      ⟨b.val k k, hbO k k⟩ * uInv k hkS = 1 := fun k hkS ↦ by
    dsimp only [uInv]
    calc ⟨b.val k k, hbO k k⟩ * ((hu_unit k hkS).choose⁻¹ : 𝒪[F]ˣ)
        = ((hu_unit k hkS).choose : 𝒪[F]) * ((hu_unit k hkS).choose⁻¹ : 𝒪[F]ˣ) :=
          congrArg (· * _) (hu_unit k hkS).choose_spec.symm
      _ = ((hu_unit k hkS).choose * (hu_unit k hkS).choose⁻¹ : 𝒪[F]ˣ) := rfl
      _ = 1 := by rw [mul_inv_cancel, Units.val_one]
  let cRow : Fin n → ℕ → 𝓀[F] := fun i ↦
    Nat.lt_wfRel.wf.fix fun k rec ↦
      if hk : k < n then
        let k' : Fin n := ⟨k, hk⟩
        if hi : i < k' ∧ i ∈ S ∧ k' ∉ S then
          let sumTerm : 𝒪[F] := ∑ ℓ ∈ (Finset.univ.filter
              (fun ℓ : Fin n ↦ i < ℓ ∧ ℓ < k' ∧ ℓ ∉ S)).attach,
            repRes F (rec ℓ.1.1 (Finset.mem_filter.mp ℓ.2).2.2.1) * ⟨b.val ℓ.1 k', hbO ℓ.1 k'⟩
          let diff : 𝒪[F] := ⟨b.val i k', hbO i k'⟩ - sumTerm
          IsLocalRing.residue 𝒪[F] (diff * uInv k' hi.2.2)
        else 0
      else 0
  let c : pairSet n S → 𝓀[F] := fun p ↦ cRow p.1.1 p.1.2.1
  let M : GL (Fin n) F := (upperUnitriangS F S c)⁻¹ * b
  have hM_B : M ∈ TauCeti.upperTriangularGroup (Fin n) F :=
    (TauCeti.upperTriangularGroup (Fin n) F).mul_mem
      ((TauCeti.upperTriangularGroup (Fin n) F).inv_mem (upperUnitriangS_mem_upperTriangular F S c))
      hb
  have hMO : ∀ a c' : Fin n, M.val a c' ∈ (𝒪[F] : Subring F) := by
    intro a c'
    change ((upperUnitriangS F S c).inv * b.val) a c' ∈ (𝒪[F] : Subring F)
    rw [Matrix.mul_apply]
    exact sum_mem fun m _ ↦
      mul_mem ((mem_integralSubgroup_iff.mp
        (upperUnitriangS_mem_integralSubgroup F S c)).2 a m) (hbO m c')
  have hMInvO : ∀ a c' : Fin n, (ϖ : F) * M.inv a c' ∈ (𝒪[F] : Subring F) := by
    intro a c'
    have hMinv_eq : M⁻¹ = b⁻¹ * upperUnitriangS F S c := by dsimp only [M]; group
    change (ϖ : F) * (M⁻¹).val a c' ∈ (𝒪[F] : Subring F)
    rw [hMinv_eq]
    change (ϖ : F) * (b.inv * (upperUnitriangS F S c).val) a c' ∈ (𝒪[F] : Subring F)
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact sum_mem fun m _ ↦ by
      rw [← mul_assoc]
      exact mul_mem (hbInvO a m)
        ((mem_integralSubgroup_iff.mp (upperUnitriangS_mem_integralSubgroup F S c)).1 m c')
  have hUdiag : TauCeti.UpperTriangularGroup.diag
      ⟨upperUnitriangS F S c, upperUnitriangS_mem_upperTriangular F S c⟩ = 1 := by
    ext1 x; apply Units.ext
    rw [TauCeti.UpperTriangularGroup.diag_apply_val]
    have hxx : (x, x) ∉ pairSet n S := by simp [pairSet]
    simp [upperUnitriangS, unitriangMat, hxx]
  have hM_div : ∀ (k : ℕ) (hk : k < n) (i : Fin n), i ∈ S →
      (ϖ : F)⁻¹ * M.val i ⟨k, hk⟩ ∈ (𝒪[F] : Subring F) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk i hiS
      let k' : Fin n := ⟨k, hk⟩
      change (ϖ : F)⁻¹ * M.val i k' ∈ (𝒪[F] : Subring F)
      rcases lt_trichotomy k' i with hlt | heq | hgt
      · have h0 : M.val i k' = 0 := (TauCeti.UpperTriangularGroup.mem_iff.mp hM_B) hlt
        simp [h0]
      · subst heq
        have hMii : M.val k' k' = (d k' : F) := by
          have hdiag := TauCeti.UpperTriangularGroup.diag_apply_val ⟨M, hM_B⟩ k'
          have hMdiag : TauCeti.UpperTriangularGroup.diag ⟨M, hM_B⟩ k' = d k' := by
            have heqM : (⟨M, hM_B⟩ : TauCeti.upperTriangularGroup (Fin n) F) =
                ⟨upperUnitriangS F S c,
                  upperUnitriangS_mem_upperTriangular F S c⟩⁻¹ * b_sub := rfl
            rw [heqM, map_mul, map_inv, hUdiag]; simp [d]
          rw [← hdiag, hMdiag]
        rw [hMii, ← Units.val_inv_eq_inv_val, ← Units.val_mul,
          TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
          map_mul, toAdd_mul, map_inv, toAdd_inv, (TauCeti.isUniformizer_def ϖ).mp hϖ]
        have hi1 : (TauCeti.normalizedValuation F (d k')).toAdd = 1 := (Finset.mem_filter.mp hiS).2
        simp [hi1]
      · by_cases hkS : k' ∈ S
        · have hM_prod : ∑ m : Fin n, M.val i m * ((ϖ : F) * M.inv m k') = 0 := by
            have h1 : (M.val * M.inv) i k' = 0 := by
              have hmi : M.val * M.inv = 1 := M.val_inv
              rw [hmi, Matrix.one_apply_ne hgt.ne]
            calc ∑ m : Fin n, M.val i m * ((ϖ : F) * M.inv m k')
                = (ϖ : F) * ∑ m : Fin n, M.val i m * M.inv m k' := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
              _ = (ϖ : F) * (M.val * M.inv) i k' := by rw [Matrix.mul_apply]
              _ = 0 := by rw [h1, mul_zero]
          have hMinv_B : (M⁻¹) ∈ TauCeti.upperTriangularGroup (Fin n) F :=
            (TauCeti.upperTriangularGroup (Fin n) F).inv_mem hM_B
          have hgt_zero : ∀ m : Fin n, k' < m → M.inv m k' = 0 := fun m hm ↦
            (TauCeti.UpperTriangularGroup.mem_iff.mp hMinv_B) hm
          have hsum_split : ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m < k'),
              M.val i m * ((ϖ : F) * M.inv m k') +
              M.val i k' * ((ϖ : F) * M.inv k' k') = 0 := by
            rw [← hM_prod]
            have hfilt : Finset.univ.filter (fun m : Fin n ↦ m ≤ k') =
                insert k' (Finset.univ.filter fun m : Fin n ↦ m < k') := by
              ext m; simp [le_iff_lt_or_eq, or_comm]
            have hle_sum : ∑ m : Fin n, M.val i m * ((ϖ : F) * M.inv m k') =
                ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m ≤ k'),
                  M.val i m * ((ϖ : F) * M.inv m k') := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin n ↦ m ≤ k')]
              have hrest : ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ ¬ m ≤ k'),
                  M.val i m * ((ϖ : F) * M.inv m k') = 0 := Finset.sum_eq_zero fun m hm ↦ by
                simp [hgt_zero m (Nat.lt_of_not_le (Finset.mem_filter.mp hm).2)]
              rw [hrest, add_zero]
            rw [hle_sum, hfilt, Finset.sum_insert (by simp), add_comm]
          have hdiv_lhs : ((ϖ : F)⁻¹ * M.val i k') * ((ϖ : F) * M.inv k' k') =
              - ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m < k'),
                ((ϖ : F)⁻¹ * M.val i m) * ((ϖ : F) * M.inv m k') := by
            have h0 := congrArg ((ϖ : F)⁻¹ * ·) hsum_split
            rw [mul_zero, mul_add, Finset.mul_sum] at h0
            have hadd := eq_neg_of_add_eq_zero_right h0
            rw [← mul_assoc] at hadd; rw [hadd]
            congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
          have hrhs_O : - ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m < k'),
              ((ϖ : F)⁻¹ * M.val i m) * ((ϖ : F) * M.inv m k') ∈ (𝒪[F] : Subring F) :=
            neg_mem (sum_mem fun m hm ↦
              mul_mem (ih m.1 (Finset.mem_filter.mp hm).2 m.2 i hiS) (hMInvO m k'))
          have hdiag_unit_inv : ((ϖ : F) * M.inv k' k')⁻¹ ∈ (𝒪[F] : Subring F) := by
            have hMkk : M.inv k' k' = ((d k' : F)⁻¹) := by
              have heqM : (⟨M, hM_B⟩ : TauCeti.upperTriangularGroup (Fin n) F) =
                  ⟨upperUnitriangS F S c,
                    upperUnitriangS_mem_upperTriangular F S c⟩⁻¹ * b_sub := rfl
              have hMdiag : TauCeti.UpperTriangularGroup.diag ⟨M, hM_B⟩⁻¹ k' = (d k')⁻¹ := by
                rw [map_inv, heqM, map_mul, map_inv, hUdiag]; simp [d]
              have hv := TauCeti.UpperTriangularGroup.diag_apply_val ⟨M, hM_B⟩⁻¹ k'
              rw [hMdiag] at hv
              change ((⟨M, hM_B⟩⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) :
                GL (Fin n) F).val k' k' = ((d k' : F)⁻¹)
              rw [← Units.val_inv_eq_inv_val]; exact hv.symm
            rw [hMkk, mul_inv, inv_inv, mul_comm, ← Units.val_inv_eq_inv_val, ← Units.val_mul,
              TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
              map_mul, toAdd_mul, map_inv, toAdd_inv, (TauCeti.isUniformizer_def ϖ).mp hϖ]
            have hk1 : (TauCeti.normalizedValuation F (d k')).toAdd = 1 :=
              (Finset.mem_filter.mp hkS).2
            simp [hk1]
          have hfin : (ϖ : F)⁻¹ * M.val i k' =
              (- ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m < k'),
                ((ϖ : F)⁻¹ * M.val i m) * ((ϖ : F) * M.inv m k')) *
                ((ϖ : F) * M.inv k' k')⁻¹ := by
            rw [← hdiv_lhs, mul_assoc, mul_inv_cancel₀, mul_one]
            have hMkk_ne : M.inv k' k' ≠ 0 := fun h0 ↦ (M⁻¹).det.ne_zero <| by
              change ((⟨M⁻¹, hMinv_B⟩ : TauCeti.upperTriangularGroup (Fin n) F) :
                GL (Fin n) F).val.det = 0
              rw [Matrix.det_of_isUpperTriangular
                (TauCeti.UpperTriangularGroup.isUpperTriangular ⟨M⁻¹, hMinv_B⟩)]
              exact Finset.prod_eq_zero (Finset.mem_univ k') h0
            exact mul_ne_zero ϖ.ne_zero hMkk_ne
          rw [hfin]; exact mul_mem hrhs_O hdiag_unit_inv
        · have hM_expand : M.val i k' = b.val i k' -
              ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ i < ℓ ∧ ℓ ≤ k' ∧ ℓ ∉ S),
                (repRes F (cRow i ℓ.1) : F) * b.val ℓ k' := by
            have hm : (1 - unitriangMat F S c) * b.val = b.val - unitriangMat F S c * b.val := by
              noncomm_ring
            change ((1 - unitriangMat F S c) * b.val) i k' = _
            rw [hm, Matrix.sub_apply, Matrix.mul_apply]
            congr 1
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun ℓ : Fin n ↦ i < ℓ ∧ ℓ ≤ k' ∧ ℓ ∉ S)]
            have h1 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ i < ℓ ∧ ℓ ≤ k' ∧ ℓ ∉ S),
                unitriangMat F S c i ℓ * b.val ℓ k' =
                ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ i < ℓ ∧ ℓ ≤ k' ∧ ℓ ∉ S),
                  (repRes F (cRow i ℓ.1) : F) * b.val ℓ k' :=
              Finset.sum_congr rfl fun ℓ hℓ ↦ by
                have h := (Finset.mem_filter.mp hℓ).2
                have hℓp : (i, ℓ) ∈ pairSet n S :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, hiS, h.2.2⟩
                simp [unitriangMat, hℓp, c]
            have h2 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ ¬ (i < ℓ ∧ ℓ ≤ k' ∧ ℓ ∉ S)),
                unitriangMat F S c i ℓ * b.val ℓ k' = 0 :=
              Finset.sum_eq_zero fun ℓ hℓ ↦ by
                have hnot := (Finset.mem_filter.mp hℓ).2
                by_cases hℓp : (i, ℓ) ∈ pairSet n S
                · have hp := (Finset.mem_filter.mp hℓp).2
                  have hgt_k : k' < ℓ := lt_of_not_ge fun hle ↦ hnot ⟨hp.1, hle, hp.2.2⟩
                  have hb0 : b.val ℓ k' = 0 := (TauCeti.UpperTriangularGroup.mem_iff.mp hb) hgt_k
                  simp [unitriangMat, hℓp, hb0]
                · simp [unitriangMat, hℓp]
            rw [h1, h2, add_zero]
          have hcRow_unfold : cRow i k =
              IsLocalRing.residue 𝒪[F]
                ((⟨b.val i k', hbO i k'⟩ -
                  ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ i < ℓ ∧ ℓ < k' ∧ ℓ ∉ S),
                    repRes F (cRow i ℓ.1) * ⟨b.val ℓ k', hbO ℓ k'⟩) * uInv k' hkS) := by
            conv_lhs => dsimp only [cRow]; rw [WellFounded.fix_eq]
            split_ifs
            · change IsLocalRing.residue 𝒪[F]
                ((⟨b.val i k', hbO i k'⟩ -
                  ∑ ℓ ∈ (Finset.univ.filter
                    (fun ℓ : Fin n ↦ i < ℓ ∧ ℓ < k' ∧ ℓ ∉ S)).attach,
                    repRes F (cRow i ℓ.1.1) * ⟨b.val ℓ.1 k', hbO ℓ.1 k'⟩) * uInv k' hkS) = _
              rw [Finset.sum_attach (Finset.univ.filter (fun ℓ : Fin n ↦ i < ℓ ∧ ℓ < k' ∧ ℓ ∉ S))
                (fun ℓ : Fin n ↦ repRes F (cRow i ℓ.1) * ⟨b.val ℓ k', hbO ℓ k'⟩)]
            · exact absurd (⟨hgt, hiS, hkS⟩ : i < k' ∧ i ∈ S ∧ k' ∉ S) ‹_›
          have hfilt_split :
              Finset.univ.filter (fun ℓ : Fin n ↦ i < ℓ ∧ ℓ ≤ k' ∧ ℓ ∉ S) =
                insert k' (Finset.univ.filter (fun ℓ : Fin n ↦ i < ℓ ∧ ℓ < k' ∧ ℓ ∉ S)) := by
            ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨h1, h2, h3⟩; rcases lt_or_eq_of_le h2 with h2' | rfl
              · exact Or.inr ⟨h1, h2', h3⟩
              · exact Or.inl rfl
            · rintro (rfl | ⟨h1, h2, h3⟩)
              · exact ⟨hgt, le_refl _, hkS⟩
              · exact ⟨h1, h2.le, h3⟩
          have hM_O : (⟨M.val i k', hMO i k'⟩ : 𝒪[F]) ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
            rw [← IsLocalRing.residue_eq_zero_iff]
            have hM_sub : (⟨M.val i k', hMO i k'⟩ : 𝒪[F]) =
                (⟨b.val i k', hbO i k'⟩ -
                  ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ i < ℓ ∧ ℓ < k' ∧ ℓ ∉ S),
                    repRes F (cRow i ℓ.1) * ⟨b.val ℓ k', hbO ℓ k'⟩) -
                  repRes F (cRow i k) * ⟨b.val k' k', hbO k' k'⟩ := by
              ext1; push_cast
              rw [hM_expand, hfilt_split, Finset.sum_insert (by simp), add_comm]; ring
            rw [hM_sub, map_sub, map_mul, residue_repRes, hcRow_unfold, map_mul, mul_assoc,
              ← map_mul (IsLocalRing.residue 𝒪[F]) (uInv k' hkS),
              mul_comm (uInv k' hkS), huInv_spec k' hkS, map_one, mul_one, sub_self]
          exact (mem_maximalIdeal_iff_inv_uniformizer_mul_mem F hϖ
            ⟨M.val i k', hMO i k'⟩).mp hM_O
  have hcoset_eq : (cosetRep F ϖ S c)⁻¹ * b ∈ integralSubgroup (Fin n) (𝒪[F] : Subring F) := by
    have hprod : (cosetRep F ϖ S c)⁻¹ * b = (diagS F ϖ S)⁻¹ * M := by
      dsimp only [cosetRep, M]; group
    rw [hprod]
    refine mem_integralSubgroup_of_entries_of_det_inv F ((diagS F ϖ S)⁻¹ * M) ?_ ?_
    · intro i m
      change (((diagS F ϖ S)⁻¹).val * M.val) i m ∈ (𝒪[F] : Subring F)
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [coe_diagS_inv_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        split_ifs with hiS
        · exact hM_div m.1 m.2 i hiS
        · simpa using hMO i m
      · intro a _ ha; simp [coe_diagS_inv_apply, ha.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    · have hdet_val : (TauCeti.normalizedValuation F
          (Matrix.GeneralLinearGroup.det ((diagS F ϖ S)⁻¹ * M))).toAdd = 0 := by
        have hdiag_det : (TauCeti.normalizedValuation F
            (Matrix.GeneralLinearGroup.det (diagS F ϖ S))).toAdd = (j : ℤ) := by
          have hd : Matrix.GeneralLinearGroup.det (diagS F ϖ S) =
              ∏ i : Fin n, (if i ∈ S then ϖ else 1) := by
            apply Units.ext
            change (diagS F ϖ S).val.det = (Units.coeHom F) (∏ i : Fin n, _)
            rw [map_prod, coe_diagS, Matrix.det_diagonal]
            exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
          rw [hd, map_prod, toAdd_prod]
          have hterm : ∀ i : Fin n, (TauCeti.normalizedValuation F
              (if i ∈ S then ϖ else 1)).toAdd = if i ∈ S then (1 : ℤ) else 0 := fun i ↦ by
            split_ifs
            · rw [(TauCeti.isUniformizer_def ϖ).mp hϖ]; rfl
            · simp
          simp_rw [hterm, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
          simp [hS_card]
        have hM_det : (TauCeti.normalizedValuation F
            (Matrix.GeneralLinearGroup.det M)).toAdd = (j : ℤ) := by
          have hMeq : M = (upperUnitriangS F S c)⁻¹ * b := rfl
          simp only [hMeq, map_mul, map_inv, toAdd_mul, toAdd_inv,
            toAdd_normalizedValuation_det_eq_zero_of_mem_integral F
              (upperUnitriangS_mem_integralSubgroup F S c),
            neg_zero, zero_add, hdet_tri, map_prod, toAdd_prod, hsum_val]
        simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, hdiag_det, hM_det, neg_add_cancel]
      rw [← Units.val_inv_eq_inv_val, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
        map_inv, toAdd_inv]
      change 0 ≤ -(TauCeti.normalizedValuation F
        (Matrix.GeneralLinearGroup.det ((diagS F ϖ S)⁻¹ * M))).toAdd
      rw [hdet_val, neg_zero]
  refine ⟨⟨S, hS_card⟩, c, ?_⟩
  rw [← hzb, HeckeCoset.mk_bot_eq_mk_bot]
  exact hcoset_eq

/-- **Minuscule Satake transform formula for `GL_n`**:
`S(T_ϖ^{(j)}) = q_F^{j(n - j)/2} e_j(X_0, ..., X_{n-1})`. -/
theorem satakeTransform_minusculeHeckeElem (R : Type*) [CommRing R] {n : ℕ} {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer F ϖ) (sqrtQ : Rˣ)
    (hsqrt : (sqrtQ : R) ^ 2 = (Nat.card 𝓀[F] : R))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] (j : ℕ) :
    glSphericalSatakeTransform F R n sqrtQ (minusculeHeckeElem F R (n := n) ϖ j) =
      ((sqrtQ : R) ^ (j * (n - j))) • elemSymmMonoid R n j := by
  classical
  by_cases hj : j ≤ n
  · rw [minusculeHeckeElem_of_le F R ϖ hj, glSphericalSatakeTransform,
      HeckeCosetModule.satakeTransform_single_smulOrbit, one_smul]
    let e : {z : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥
          (integralSubgroup (Fin n) (𝒪[F] : Subring F)) //
        z ∈ HeckeCoset.smulOrbit (integralSubgroup (Fin n) (𝒪[F] : Subring F))
          ⟨minusculeDiag ϖ j, Submonoid.mem_top _⟩ 1} ≃
        Σ S : {S : Finset (Fin n) // S.card = j}, (pairSet n S.1 → 𝓀[F]) :=
      Equiv.symm <| Equiv.ofBijective
        (fun x ↦ ⟨HeckeCoset.mk ⊥ (integralSubgroup (Fin n) (𝒪[F] : Subring F))
          ⟨cosetRep F ϖ x.1.1 x.2, Submonoid.mem_top _⟩, by
            rw [HeckeCoset.mk_bot_mem_smulOrbit_iff]
            simpa using cosetRep_mem_doubleCoset F hj ϖ x.1.2 x.2⟩)
        ⟨fun x y hxy ↦ cosetRep_injective F hϖ x.2 y.2 (congrArg Subtype.val hxy),
         fun z ↦ by
           obtain ⟨S, c, hc⟩ := cosetRep_surjective F hj hϖ z
           exact ⟨⟨S, c⟩, Subtype.ext hc⟩⟩
    rw [← Finset.sum_coe_sort (HeckeCoset.smulOrbit
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      ⟨minusculeDiag ϖ j, Submonoid.mem_top _⟩ 1)]
    let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
    rw [Fintype.sum_equiv e _ (fun x ↦ MonoidAlgebra.single
      (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
        (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) (𝒪[F] : Subring F))
          ⟨cosetRep F ϖ x.1.1 x.2, Submonoid.mem_top _⟩))
      (glBorelModulusSqrt n sqrtQ
        (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
          (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) (𝒪[F] : Subring F))
            ⟨cosetRep F ϖ x.1.1 x.2, Submonoid.mem_top _⟩)) : R)) (fun z ↦ by
      have hz : (e.symm (e z)).1 = z.1 := congrArg Subtype.val (e.symm_apply_apply z)
      have he_eq : (e.symm (e z)).1 = HeckeCoset.mk ⊥
          (integralSubgroup (Fin n) (𝒪[F] : Subring F))
          ⟨cosetRep F ϖ (e z).1.1 (e z).2, Submonoid.mem_top _⟩ := rfl
      rw [← he_eq, hz])]
    have hwt : ∀ (S : {S : Finset (Fin n) // S.card = j}) (c : pairSet n S.1 → 𝓀[F]),
        HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
          (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) (𝒪[F] : Subring F))
            ⟨cosetRep F ϖ S.1 c, Submonoid.mem_top _⟩) =
          Multiplicative.ofAdd (fun i : Fin n ↦ if i ∈ S.1 then (1 : ℤ) else 0) := by
      intro S c
      rw [HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n)
        (cosetRep_mem_upperTriangular F ϖ S.1 c)
        (integralSubgroup (Fin n) (𝒪[F] : Subring F)).one_mem (mul_one _).symm]
      exact coweightHom_cosetRep F hϖ S.1 c
    simp_rw [hwt]
    rw [Fintype.sum_sigma]
    have hsum_inner : ∀ S : {S : Finset (Fin n) // S.card = j},
        ∑ _c : pairSet n S.1 → 𝓀[F],
          MonoidAlgebra.single
            (Multiplicative.ofAdd (fun i : Fin n ↦ if i ∈ S.1 then (1 : ℤ) else 0))
            (glBorelModulusSqrt n sqrtQ
              (Multiplicative.ofAdd (fun i : Fin n ↦ if i ∈ S.1 then (1 : ℤ) else 0)) : R) =
          MonoidAlgebra.single
            (Multiplicative.ofAdd (fun i : Fin n ↦ if i ∈ S.1 then (1 : ℤ) else 0))
            ((sqrtQ : R) ^ (j * (n - j))) := by
      intro S
      let lam : Multiplicative (Fin n → ℤ) :=
        Multiplicative.ofAdd fun i : Fin n ↦ if i ∈ S.1 then (1 : ℤ) else 0
      let pairSet' : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun p ↦ p.1 < p.2 ∧ p.1 ∉ S.1 ∧ p.2 ∈ S.1
      have hexp_split : ∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
          (Multiplicative.toAdd lam k - Multiplicative.toAdd lam i) =
          (pairSet'.card : ℤ) - ((pairSet n S.1).card : ℤ) := by
        have hprod_eq :
            ∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
              (Multiplicative.toAdd lam k - Multiplicative.toAdd lam i) =
            ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
              (Multiplicative.toAdd lam p.2 - Multiplicative.toAdd lam p.1) := by
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_filter _ _
        rw [hprod_eq]
        have hpt : ∀ p : Fin n × Fin n,
            (Multiplicative.toAdd lam p.2 - Multiplicative.toAdd lam p.1) =
            (if p.1 ∉ S.1 ∧ p.2 ∈ S.1 then (1 : ℤ) else 0) -
              (if p.1 ∈ S.1 ∧ p.2 ∉ S.1 then (1 : ℤ) else 0) := fun p ↦ by
          by_cases h1 : p.1 ∈ S.1 <;> by_cases h2 : p.2 ∈ S.1 <;> simp [lam, h1, h2]
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_filter]
        congr 2
      have hcard_sum : (pairSet n S.1).card + pairSet'.card = j * (n - j) := by
        have hprod_card : (S.1 ×ˢ S.1ᶜ).card = j * (n - j) := by
          rw [Finset.card_product, S.2, Finset.card_compl, Fintype.card_fin, S.2]
        have hunion : S.1 ×ˢ S.1ᶜ = pairSet n S.1 ∪ pairSet'.image Prod.swap := by
          ext ⟨a, b⟩
          simp only [Finset.mem_product, Finset.mem_compl, Finset.mem_union,
            Finset.mem_image, pairSet, pairSet', Finset.mem_filter, Finset.mem_univ,
            true_and, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
          constructor
          · rintro ⟨ha, hb⟩
            rcases lt_trichotomy a b with hlt | rfl | hgt
            · exact Or.inl ⟨hlt, ha, hb⟩
            · exact absurd ha hb
            · exact Or.inr ⟨b, a, ⟨hgt, hb, ha⟩, rfl, rfl⟩
          · rintro (⟨_, ha, hb⟩ | ⟨x, y, ⟨_, hx, hy⟩, rfl, rfl⟩)
            · exact ⟨ha, hb⟩
            · exact ⟨hy, hx⟩
        have hdisj : Disjoint (pairSet n S.1) (pairSet'.image Prod.swap) := by
          rw [Finset.disjoint_left]
          rintro ⟨a, b⟩ h1 h2
          simp only [pairSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1
          simp only [Finset.mem_image, pairSet', Finset.mem_filter, Finset.mem_univ,
            true_and, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at h2
          obtain ⟨x, y, ⟨hxy, _, _⟩, rfl, rfl⟩ := h2
          exact lt_asymm h1.1 hxy
        rw [← hprod_card, hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Prod.swap_injective]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ← Nat.card_eq_fintype_card,
        Fintype.card_coe, ← Nat.cast_smul_eq_nsmul R, MonoidAlgebra.smul_single']
      congr 1
      have hunit : (sqrtQ ^ (2 * (pairSet n S.1).card)) *
          glBorelModulusSqrt n sqrtQ lam = sqrtQ ^ (j * (n - j)) := by
        rw [glBorelModulusSqrt_apply, hexp_split,
          ← zpow_natCast (n := 2 * (pairSet n S.1).card),
          ← zpow_natCast (n := j * (n - j)), ← _root_.zpow_add]
        congr 1; omega
      have hval : ((Nat.card 𝓀[F] : R) ^ (pairSet n S.1).card) *
          (glBorelModulusSqrt n sqrtQ lam : R) = (sqrtQ : R) ^ (j * (n - j)) := by
        have h1 := congrArg (Units.val : Rˣ → R) hunit
        rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h1
        conv_lhs at h1 => rw [pow_mul, hsqrt]
        exact h1
      rw [Nat.cast_pow]; exact hval
    trans ∑ S : {S : Finset (Fin n) // S.card = j},
        MonoidAlgebra.single
          (Multiplicative.ofAdd (fun i : Fin n ↦ if i ∈ S.1 then (1 : ℤ) else 0))
          ((sqrtQ : R) ^ (j * (n - j)))
    · exact Finset.sum_congr rfl fun S _ ↦ hsum_inner S
    trans ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        MonoidAlgebra.single
          (Multiplicative.ofAdd (fun i : Fin n ↦ if i ∈ S then (1 : ℤ) else 0))
          ((sqrtQ : R) ^ (j * (n - j)))
    · exact Finset.sum_bij (fun S _ ↦ S.1)
        (fun S _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun S hS ↦ ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [elemSymmMonoid, Finset.smul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [MonoidAlgebra.smul_single', mul_one]
  · rw [minusculeHeckeElem_of_gt F R ϖ (Nat.not_le.mp hj), map_zero,
      elemSymmMonoid_of_gt R (Nat.not_le.mp hj), smul_zero]

/-- On the determinant operator `T_ϖ^{(n)}`, the Satake transform evaluates to the unit
monomial `X_0 ⋯ X_{n-1}`. -/
theorem satakeTransform_minusculeHeckeElem_top (R : Type*) [CommRing R] {n : ℕ} {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer F ϖ) (sqrtQ : Rˣ)
    (hsqrt : (sqrtQ : R) ^ 2 = (Nat.card 𝓀[F] : R))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    glSphericalSatakeTransform F R n sqrtQ (minusculeHeckeElem F R (n := n) ϖ n) =
      MonoidAlgebra.single (Multiplicative.ofAdd fun _ : Fin n ↦ (1 : ℤ)) (1 : R) := by
  have h := satakeTransform_minusculeHeckeElem F R hϖ sqrtQ hsqrt (n := n) n
  simp only [Nat.sub_self, mul_zero, pow_zero, one_smul] at h
  have hpc : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    have hps : (Finset.univ : Finset (Fin n)).powersetCard
        (Finset.univ : Finset (Fin n)).card = {Finset.univ} := Finset.powersetCard_self _
    rwa [Finset.card_univ, Fintype.card_fin] at hps
  rw [h, elemSymmMonoid, hpc, Finset.sum_singleton]
  simp

/-- On `(T_ϖ^{(n)})⁻¹ = [K_F ϖ_n⁻¹ K_F]`, the Satake transform evaluates to `(X_0 ⋯ X_{n-1})⁻¹`. -/
theorem satakeTransform_minusculeHeckeElem_top_inv (R : Type*) [CommRing R] {n : ℕ} {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer F ϖ) (sqrtQ : Rˣ)
    (hsqrt : (sqrtQ : R) ^ 2 = (Nat.card 𝓀[F] : R))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    glSphericalSatakeTransform F R n sqrtQ (minusculeHeckeElemTopInv F R (n := n) ϖ) =
      MonoidAlgebra.single (Multiplicative.ofAdd fun _ : Fin n ↦ (-1 : ℤ)) (1 : R) := by
  let S := glSphericalSatakeTransform F R n sqrtQ
  have hmul : S (minusculeHeckeElem F R (n := n) ϖ n) *
      S (minusculeHeckeElemTopInv F R (n := n) ϖ) = 1 := by
    rw [← map_mul, minusculeHeckeElem_top_mul_inv F R ϖ, map_one]
  have htop := satakeTransform_minusculeHeckeElem_top F R hϖ sqrtQ hsqrt (n := n)
  have hinv_unit :
      MonoidAlgebra.single (Multiplicative.ofAdd fun _ : Fin n ↦ (1 : ℤ)) (1 : R) *
        MonoidAlgebra.single (Multiplicative.ofAdd fun _ : Fin n ↦ (-1 : ℤ)) (1 : R) = 1 := by
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.one_def]
    congr 1
  have hcalc := congrArg
    (MonoidAlgebra.single (Multiplicative.ofAdd fun _ : Fin n ↦ (-1 : ℤ)) (1 : R) * ·) hmul
  rw [htop, ← mul_assoc, mul_comm
    (MonoidAlgebra.single (Multiplicative.ofAdd fun _ : Fin n ↦ (-1 : ℤ)) (1 : R))
    (MonoidAlgebra.single (Multiplicative.ofAdd fun _ : Fin n ↦ (1 : ℤ)) (1 : R)),
    hinv_unit, one_mul, mul_one] at hcalc
  exact hcalc

/-- **Contragredient minuscule Satake formula**: for all `j ≤ n`,
`S(ι₀(T_ϖ^{(j)})) = S((T_ϖ^{(n)})⁻¹ * T_ϖ^{(n - j)}) =
  q_F^{j(n - j)/2} e_j(X_0⁻¹, ..., X_{n-1}⁻¹)`. -/
theorem satakeTransform_contragredient_minusculeHeckeElem (R : Type*) [CommRing R] {n j : ℕ}
    (hj : j ≤ n) {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (sqrtQ : Rˣ)
    (hsqrt : (sqrtQ : R) ^ 2 = (Nat.card 𝓀[F] : R))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    glSphericalSatakeTransform F R n sqrtQ
        (glSphericalInvRingEquiv F R n (minusculeHeckeElem F R (n := n) ϖ j)) =
      ((sqrtQ : R) ^ (j * (n - j))) • elemSymmInvMonoid R n j ∧
    glSphericalSatakeTransform F R n sqrtQ
        (minusculeHeckeElemTopInv F R (n := n) ϖ *
          minusculeHeckeElem F R (n := n) ϖ (n - j)) =
      ((sqrtQ : R) ^ (j * (n - j))) • elemSymmInvMonoid R n j := by
  have hmain : glSphericalSatakeTransform F R n sqrtQ
      (minusculeHeckeElemTopInv F R (n := n) ϖ *
        minusculeHeckeElem F R (n := n) ϖ (n - j)) =
      ((sqrtQ : R) ^ (j * (n - j))) • elemSymmInvMonoid R n j := by
    rw [map_mul, satakeTransform_minusculeHeckeElem_top_inv F R hϖ sqrtQ hsqrt,
      satakeTransform_minusculeHeckeElem F R hϖ sqrtQ hsqrt (n - j),
      Algebra.mul_smul_comm, single_neg_ones_mul_elemSymmMonoid R hj,
      show (n - j) * (n - (n - j)) = j * (n - j) by
        rw [Nat.sub_sub_self hj, mul_comm]]
  refine ⟨?_, hmain⟩
  rw [glSphericalInvRingEquiv_apply, sphericalInv_minusculeHeckeElem F R hj ϖ]
  exact hmain

end MinusculeSatakeProof

end Matrix.GeneralLinearGroup
