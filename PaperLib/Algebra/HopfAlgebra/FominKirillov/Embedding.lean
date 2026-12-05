module

public import PaperLib.Algebra.HopfAlgebra.FominKirillov.Nichols
public import PaperLib.Algebra.HopfAlgebra.FominKirillov.FominProcesi

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Flat.Basic

/-!
# Fomin–Kirillov Algebras: Base Change, Braided-Hopf Embeddings, and Support Grading

Under standard Lean axioms, development of base-change functoriality `mapRingHom`/`mapAlgHom` (and
`cMapRingHom`/
`cMapAlgHom` on `CAlg`), braided-Hopf compatibility of vertex embeddings `embedOfInjective`
(preserving weights, degree projections, coproduct `comul`, antipode `antipode`, differentials,
and primitives), and index-support compatibility with `comul` and braided primitives.

## Main declarations

- **Base-change functoriality**: `PaperLib.FominKirillov.mapRingHom`,
  `PaperLib.FominKirillov.mapRingHom_def`,
  `PaperLib.FominKirillov.mapRingHom_gen`, `PaperLib.FominKirillov.mapRingHom_algebraMap`,
  `PaperLib.FominKirillov.mapRingHom_wordEval`, `PaperLib.FominKirillov.mapRingHom_degProj`,
  `PaperLib.FominKirillov.mapRingHom_mem_degSpace`,
  `PaperLib.FominKirillov.mapRingHom_mem_weightSpace`,
  `PaperLib.FominKirillov.mapRingHom_single_one_smul`, `PaperLib.FominKirillov.mapAlgHom`,
  `PaperLib.FominKirillov.mapAlgHom_def`, `PaperLib.FominKirillov.cMapRingHom`,
  `PaperLib.FominKirillov.cMapRingHom_def`,
  `PaperLib.FominKirillov.cMapAlgHom`, `PaperLib.FominKirillov.cMapAlgHom_def`.
- **Vertex embeddings and braided-Hopf compatibility**:
  `PaperLib.FominKirillov.embedOfInjective_mem_weightSpace`,
  `PaperLib.FominKirillov.embedOfInjective_degProj`,
  `PaperLib.FominKirillov.comul_embedOfInjective`,
  `PaperLib.FominKirillov.antipode_embedOfInjective`,
  `PaperLib.FominKirillov.comulDegComp_embedOfInjective`,
  `PaperLib.FominKirillov.fkLeftDiff_embedOfInjective`,
  `PaperLib.FominKirillov.fkRightDiff_embedOfInjective`,
  `PaperLib.FominKirillov.IsBraidedPrimitive.embedOfInjective`,
  `PaperLib.FominKirillov.tensorMap_injective_of_injective`,
  `PaperLib.FominKirillov.isBraidedPrimitive_embedOfInjective_iff`,
  `PaperLib.FominKirillov.ker_comulDegComp_one_embedOfInjective`,
  `PaperLib.FominKirillov.not_finite_of_le`.
- **Index-support compatibility with coproduct and primitives**:
  `PaperLib.FominKirillov.single_one_smul_mem_supportSpace`,
  `PaperLib.FominKirillov.comul_mem_supportSpace_span`,
  `PaperLib.FominKirillov.comulDegComp_mem_supportSpace_span`,
  `PaperLib.FominKirillov.supportProj_comul_eq_zero_of_ne`,
  `PaperLib.FominKirillov.isBraidedPrimitive_iff_forall_supportProj`,
  `PaperLib.FominKirillov.supportSpace_subset_range_embedOfInjective`.
-/

public section

open scoped TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace mem_weightSpace)
open NicholsAlgebra (BraidedTensor)

namespace PaperLib

namespace FominKirillov

private lemma weightProj_comm_of_preserves {K G₁ G₂ M N : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [TauCeti.Comodule K (MonoidAlgebra K G₁) M]
    [AddCommGroup N] [Module K N] [TauCeti.Comodule K (MonoidAlgebra K G₂) N]
    (f : M →ₗ[K] N) {φ : G₁ → G₂} (hφ : Function.Injective φ)
    (hf : ∀ g u, u ∈ weightSpace K G₁ M g → f u ∈ weightSpace K G₂ N (φ g))
    (g : G₁) (u : M) :
    weightProj K G₂ N (φ g) (f u) = f (weightProj K G₁ M g u) := by
  conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G₁) u, Finsupp.sum, map_sum, map_sum]
  by_cases hg : g ∈ (weightDecomposition K G₁ M u).support
  · rw [Finset.sum_eq_single g]
    · rw [weightDecomposition_apply,
        TauCeti.Comodule.weightProj_of_mem (hf g _ (weightProj_mem_weightSpace g u))]
    · intro h _ hne
      rw [weightDecomposition_apply,
        TauCeti.Comodule.weightProj_of_mem_of_ne (fun heq ↦ hne (hφ heq.symm))
          (hf h _ (weightProj_mem_weightSpace h u))]
    · intro habs; exact absurd hg habs
  · have hg0 : weightProj K G₁ M g u = 0 := by
      rw [← weightDecomposition_apply]; exact Finsupp.notMem_support_iff.mp hg
    rw [hg0, map_zero]
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    have hne : h ≠ g := fun heq ↦ hg (heq ▸ hh)
    rw [weightDecomposition_apply,
      TauCeti.Comodule.weightProj_of_mem_of_ne (fun heq ↦ hne (hφ heq.symm))
        (hf h _ (weightProj_mem_weightSpace h u))]

/-! ### 1. Base-Change Functoriality -/

section BaseChange

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Ring homomorphism `FominKirillovAlgebra R n →+* FominKirillovAlgebra S n` induced by base
change along `φ : R →+* S`, sending `gen i j ↦ gen i j`. -/
noncomputable def mapRingHom (φ : R →+* S) (n : ℕ) :
    FominKirillovAlgebra R n →+* FominKirillovAlgebra S n :=
  let _ : Algebra R (FominKirillovAlgebra S n) :=
    ((algebraMap S (FominKirillovAlgebra S n)).comp φ).toAlgebra' fun r a ↦
      Algebra.commutes (φ r) a
  (lift (K := R) (A := FominKirillovAlgebra S n) (fun i j ↦ gen (K := S) i j)
    (fun i ↦ gen_self i) (fun i j ↦ gen_swap i j) (fun _ ↦ gen_mul_self _ _)
    (fun _ _ hik hil hjk hjl ↦ gen_comm_of_disjoint hik hil hjk hjl)
    (fun _ _ _ ↦ gen_three_term _ _ _)).toRingHom

lemma mapRingHom_def (φ : R →+* S) (n : ℕ) :
    mapRingHom φ n =
      (let _ : Algebra R (FominKirillovAlgebra S n) :=
        ((algebraMap S (FominKirillovAlgebra S n)).comp φ).toAlgebra' fun r a ↦
          Algebra.commutes (φ r) a
      (lift (K := R) (A := FominKirillovAlgebra S n) (fun i j ↦ gen (K := S) i j)
        (fun i ↦ gen_self i) (fun i j ↦ gen_swap i j) (fun _ ↦ gen_mul_self _ _)
        (fun _ _ hik hil hjk hjl ↦ gen_comm_of_disjoint hik hil hjk hjl)
        (fun _ _ _ ↦ gen_three_term _ _ _)).toRingHom) := by
  rw [mapRingHom]

@[simp, grind =] lemma mapRingHom_gen (φ : R →+* S) {n : ℕ} (i j : Fin n) :
    mapRingHom φ n (gen i j) = gen i j := by
  let _ : Algebra R (FominKirillovAlgebra S n) :=
    ((algebraMap S (FominKirillovAlgebra S n)).comp φ).toAlgebra' fun r a ↦
      Algebra.commutes (φ r) a
  exact lift_gen (K := R) (A := FominKirillovAlgebra S n) _ _ _ _ _ _ i j

@[simp] lemma mapRingHom_algebraMap (φ : R →+* S) {n : ℕ} (r : R) :
    mapRingHom φ n (algebraMap R (FominKirillovAlgebra R n) r) =
      algebraMap S (FominKirillovAlgebra S n) (φ r) := by
  let _ : Algebra R (FominKirillovAlgebra S n) :=
    ((algebraMap S (FominKirillovAlgebra S n)).comp φ).toAlgebra' fun r a ↦
      Algebra.commutes (φ r) a
  exact AlgHom.commutes (R := R) _ r

lemma mapRingHom_id (n : ℕ) : mapRingHom (RingHom.id R) n = RingHom.id _ := by
  refine RingHom.ext fun a ↦ ?_
  induction a using FominKirillovAlgebra.inductionOn with
  | algebraMap _ => simp
  | gen _ => simp
  | mul _ _ ihx ihy => simp only [map_mul, RingHom.id_apply, ihx, ihy]
  | add _ _ ihx ihy => simp only [map_add, RingHom.id_apply, ihx, ihy]

lemma mapRingHom_comp (ψ : S →+* T) (φ : R →+* S) (n : ℕ) :
    mapRingHom (ψ.comp φ) n = (mapRingHom ψ n).comp (mapRingHom φ n) := by
  refine RingHom.ext fun a ↦ ?_
  induction a using FominKirillovAlgebra.inductionOn with
  | algebraMap _ => simp
  | gen _ => simp
  | mul _ _ ihx ihy => simp only [map_mul, RingHom.comp_apply, ihx, ihy]
  | add _ _ ihx ihy => simp only [map_add, RingHom.comp_apply, ihx, ihy]

@[simp, grind =] lemma mapRingHom_starGen (φ : R →+* S) {m : ℕ} (i : Fin m) :
    mapRingHom φ (m + 1) (starGen R i) = starGen S i := by
  rw [starGen_def, starGen_def, mapRingHom_gen]

@[simp, grind =] lemma mapRingHom_wordEval (φ : R →+* S) {m : ℕ} (w : List (Fin m)) :
    mapRingHom φ (m + 1) (wordEval R w) = wordEval S w := by
  induction w with
  | nil => simp
  | cons _ _ ih => simp [map_mul, ih]

/-- Base change `mapRingHom φ n` commutes with the symmetric-group action. -/
theorem mapRingHom_single_one_smul (φ : R →+* S) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : FominKirillovAlgebra R n) :
    mapRingHom φ n (MonoidAlgebra.single σ (1 : R) • a) =
      MonoidAlgebra.single σ (1 : S) • mapRingHom φ n a := by
  simp only [single_one_smul_apply]
  induction a using FominKirillovAlgebra.inductionOn with
  | algebraMap _ => simp
  | gen _ => simp
  | mul _ _ ihx ihy => simp only [map_mul, ihx, ihy]
  | add _ _ ihx ihy => simp only [map_add, ihx, ihy]

/-- Base change `mapRingHom φ n` commutes with homogeneous degree projections `degProj`. -/
theorem mapRingHom_degProj (φ : R →+* S) {n : ℕ} (d : ℕ) (a : FominKirillovAlgebra R n) :
    mapRingHom φ n (degProj R n d a) = degProj S n d (mapRingHom φ n a) := by
  induction a using FominKirillovAlgebra.inductionOn generalizing d with
  | algebraMap r =>
    by_cases hd : d = 0
    · subst hd
      rw [degProj_of_mem (algebraMap_mem_degSpace_zero r), mapRingHom_algebraMap,
        degProj_of_mem (algebraMap_mem_degSpace_zero (φ r))]
    · rw [degProj_of_mem_of_ne hd (algebraMap_mem_degSpace_zero r), map_zero,
        mapRingHom_algebraMap, degProj_of_mem_of_ne hd (algebraMap_mem_degSpace_zero (φ r))]
  | gen _ =>
    by_cases hd : d = 1
    · subst hd
      rw [degProj_of_mem (gen_mem_degSpace _ _), mapRingHom_gen,
        degProj_of_mem (gen_mem_degSpace _ _)]
    · rw [degProj_of_mem_of_ne hd (gen_mem_degSpace _ _), map_zero, mapRingHom_gen,
        degProj_of_mem_of_ne hd (gen_mem_degSpace _ _)]
  | add _ _ ihx ihy => simp only [map_add, ihx, ihy]
  | mul x y ihx ihy =>
    obtain ⟨Nx, hx⟩ := exists_finset_sum_degProj x
    obtain ⟨Ny, hy⟩ := exists_finset_sum_degProj y
    have hxS : mapRingHom φ n x =
        ∑ d₁ ∈ Finset.range (Nx + 1), degProj S n d₁ (mapRingHom φ n x) := by
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun d₁ _ ↦ ihx d₁
    have hyS : mapRingHom φ n y =
        ∑ d₂ ∈ Finset.range (Ny + 1), degProj S n d₂ (mapRingHom φ n y) := by
      conv_lhs => rw [hy, map_sum]
      exact Finset.sum_congr rfl fun d₂ _ ↦ ihy d₂
    conv_lhs => rw [hx, hy]
    conv_rhs => rw [map_mul, hxS, hyS]
    simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
    have hmemR := mul_mem_degSpace (degProj_mem_degSpace d₁ x) (degProj_mem_degSpace d₂ y)
    have hmemS := mul_mem_degSpace
      (degProj_mem_degSpace d₁ (mapRingHom φ n x)) (degProj_mem_degSpace d₂ (mapRingHom φ n y))
    by_cases h : d = d₁ + d₂
    · subst h; rw [degProj_of_mem hmemR, map_mul, ihx, ihy, degProj_of_mem hmemS]
    · rw [degProj_of_mem_of_ne h hmemR, map_zero, degProj_of_mem_of_ne h hmemS]

/-- Base change `mapRingHom φ n` preserves homogeneous degree subspaces `degSpace`. -/
theorem mapRingHom_mem_degSpace (φ : R →+* S) {n d : ℕ} {a : FominKirillovAlgebra R n}
    (ha : a ∈ degSpace R n d) : mapRingHom φ n a ∈ degSpace S n d := by
  rw [← degProj_of_mem ha, mapRingHom_degProj]; exact degProj_mem_degSpace d _

/-- Base change `mapRingHom φ n` commutes with `Perm (Fin n)`-weight projections `weightProj`. -/
theorem mapRingHom_weightProj (φ : R →+* S) {n : ℕ} (g : Equiv.Perm (Fin n))
    (a : FominKirillovAlgebra R n) :
    mapRingHom φ n (weightProj R (Equiv.Perm (Fin n)) (FominKirillovAlgebra R n) g a) =
      weightProj S (Equiv.Perm (Fin n)) (FominKirillovAlgebra S n) g (mapRingHom φ n a) := by
  let G := Equiv.Perm (Fin n)
  induction a using FominKirillovAlgebra.inductionOn generalizing g with
  | algebraMap r =>
    have hrR : algebraMap R (FominKirillovAlgebra R n) r ∈ weightSpace R G _ 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace
    have hrS : algebraMap S (FominKirillovAlgebra S n) (φ r) ∈ weightSpace S G _ 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ (φ r) NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace
    by_cases hg : g = 1
    · subst hg
      rw [TauCeti.Comodule.weightProj_of_mem hrR, mapRingHom_algebraMap,
        TauCeti.Comodule.weightProj_of_mem hrS]
    · rw [TauCeti.Comodule.weightProj_of_mem_of_ne hg hrR, map_zero, mapRingHom_algebraMap,
        TauCeti.Comodule.weightProj_of_mem_of_ne hg hrS]
  | @gen i j hlt =>
    have hij : i ≠ j := ne_of_lt hlt
    by_cases hg : g = Equiv.swap i j
    · subst hg
      rw [TauCeti.Comodule.weightProj_of_mem (gen_mem_weightSpace hij), mapRingHom_gen,
        TauCeti.Comodule.weightProj_of_mem (gen_mem_weightSpace hij)]
    · rw [TauCeti.Comodule.weightProj_of_mem_of_ne hg (gen_mem_weightSpace hij), map_zero,
        mapRingHom_gen, TauCeti.Comodule.weightProj_of_mem_of_ne hg (gen_mem_weightSpace hij)]
  | add _ _ ihx ihy => simp only [map_add, ihx, ihy]
  | mul x y ihx ihy =>
    have hx : x = ∑ g₁ ∈ (weightDecomposition R G (FominKirillovAlgebra R n) x).support,
        weightProj R G (FominKirillovAlgebra R n) g₁ x := by
      conv_lhs => rw [← weightDecomposition_sum (R := R) (G := G) x, Finsupp.sum]
      exact Finset.sum_congr rfl fun g₁ _ ↦ weightDecomposition_apply x g₁
    have hy : y = ∑ g₂ ∈ (weightDecomposition R G (FominKirillovAlgebra R n) y).support,
        weightProj R G (FominKirillovAlgebra R n) g₂ y := by
      conv_lhs => rw [← weightDecomposition_sum (R := R) (G := G) y, Finsupp.sum]
      exact Finset.sum_congr rfl fun g₂ _ ↦ weightDecomposition_apply y g₂
    have hxS : mapRingHom φ n x =
        ∑ g₁ ∈ (weightDecomposition R G (FominKirillovAlgebra R n) x).support,
          weightProj S G (FominKirillovAlgebra S n) g₁ (mapRingHom φ n x) := by
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun g₁ _ ↦ ihx g₁
    have hyS : mapRingHom φ n y =
        ∑ g₂ ∈ (weightDecomposition R G (FominKirillovAlgebra R n) y).support,
          weightProj S G (FominKirillovAlgebra S n) g₂ (mapRingHom φ n y) := by
      conv_lhs => rw [hy, map_sum]
      exact Finset.sum_congr rfl fun g₂ _ ↦ ihy g₂
    conv_lhs => rw [hx, hy]
    conv_rhs => rw [map_mul, hxS, hyS]
    simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
    have hmemR := NicholsAlgebra.IsYDAlgebra.mul_mem_weightSpace
      (weightProj_mem_weightSpace (R := R) (G := G) g₁ x)
      (weightProj_mem_weightSpace (R := R) (G := G) g₂ y)
    have hmemS := NicholsAlgebra.IsYDAlgebra.mul_mem_weightSpace
      (weightProj_mem_weightSpace (R := S) (G := G) g₁ (mapRingHom φ n x))
      (weightProj_mem_weightSpace (R := S) (G := G) g₂ (mapRingHom φ n y))
    by_cases hgg : g = g₁ * g₂
    · subst hgg
      rw [TauCeti.Comodule.weightProj_of_mem hmemR, map_mul, ihx, ihy,
        TauCeti.Comodule.weightProj_of_mem hmemS]
    · rw [TauCeti.Comodule.weightProj_of_mem_of_ne hgg hmemR, map_zero,
        TauCeti.Comodule.weightProj_of_mem_of_ne hgg hmemS]

/-- Base change `mapRingHom φ n` preserves `Perm (Fin n)`-weight spaces. -/
theorem mapRingHom_mem_weightSpace (φ : R →+* S) {n : ℕ} {g : Equiv.Perm (Fin n)}
    {a : FominKirillovAlgebra R n}
    (ha : a ∈ weightSpace R (Equiv.Perm (Fin n)) (FominKirillovAlgebra R n) g) :
    mapRingHom φ n a ∈ weightSpace S (Equiv.Perm (Fin n)) (FominKirillovAlgebra S n) g := by
  rw [← TauCeti.Comodule.weightProj_of_mem ha, mapRingHom_weightProj]
  exact weightProj_mem_weightSpace g _

namespace GenSpace

section BaseScalar

variable [Algebra R S] {n : ℕ}

/-- Scalar multiplication by `R` on `GenSpace S n` for any `R`-algebra `S`. -/
noncomputable instance instSMulOfAlgebra : SMul R (GenSpace S n) :=
  ⟨fun r x ↦ ⟨r • x.toFinsupp⟩⟩

@[simp] lemma toFinsupp_smul_of_algebra (r : R) (x : GenSpace S n) :
    (r • x).toFinsupp = r • x.toFinsupp := rfl

/-- `R`-module structure on `GenSpace S n` induced by `[Algebra R S]`. -/
noncomputable instance instModuleOfAlgebra : Module R (GenSpace S n) :=
  Function.Injective.module R
    { toFun := GenSpace.toFinsupp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ GenSpace.ext h) (fun _ _ ↦ rfl)

/-- Scalar tower `IsScalarTower R S (GenSpace S n)` for any `R`-algebra `S`. -/
instance instIsScalarTowerOfAlgebra : IsScalarTower R S (GenSpace S n) :=
  ⟨fun r s x ↦ GenSpace.ext (smul_assoc r s x.toFinsupp)⟩

end BaseScalar

end GenSpace

section DiamondChecks
variable (U : Type*) [CommRing U] (n : ℕ)
example : (inferInstance : Module U (GenSpace U n)) = GenSpace.instModule := rfl

example : (inferInstance : Algebra U (FominKirillovAlgebra U n)) =
    RingQuot.instAlgebra (Rel U n) := rfl
end DiamondChecks

/-- Base-change `R`-algebra homomorphism `FominKirillovAlgebra R n →ₐ[R] FominKirillovAlgebra S n`
for any `R`-algebra `S`, sending `gen i j ↦ gen i j`. -/
noncomputable def mapAlgHom [Algebra R S] (n : ℕ) :
    FominKirillovAlgebra R n →ₐ[R] FominKirillovAlgebra S n :=
  { mapRingHom (algebraMap R S) n with
    commutes' := fun r ↦ by
      change mapRingHom (algebraMap R S) n (algebraMap R (FominKirillovAlgebra R n) r) = _
      rw [mapRingHom_algebraMap, ← IsScalarTower.algebraMap_apply] }

lemma mapAlgHom_def [Algebra R S] (n : ℕ) :
    (mapAlgHom (R := R) (S := S) n).toRingHom = mapRingHom (algebraMap R S) n := by
  rw [mapAlgHom]

lemma mapAlgHom_apply [Algebra R S] {n : ℕ} (a : FominKirillovAlgebra R n) :
    mapAlgHom (R := R) (S := S) n a = mapRingHom (algebraMap R S) n a := by
  simp [mapAlgHom]

@[simp, grind =] lemma mapAlgHom_gen [Algebra R S] {n : ℕ} (i j : Fin n) :
    mapAlgHom (R := R) (S := S) n (gen i j) = gen i j := by
  rw [mapAlgHom_apply, mapRingHom_gen]

lemma mapAlgHom_mem_degSpace [Algebra R S] {n d : ℕ} {a : FominKirillovAlgebra R n}
    (ha : a ∈ degSpace R n d) : mapAlgHom (R := R) (S := S) n a ∈ degSpace S n d := by
  rw [mapAlgHom_apply]; exact mapRingHom_mem_degSpace _ ha

lemma mapAlgHom_mem_weightSpace [Algebra R S] {n : ℕ} {g : Equiv.Perm (Fin n)}
    {a : FominKirillovAlgebra R n}
    (ha : a ∈ weightSpace R (Equiv.Perm (Fin n)) (FominKirillovAlgebra R n) g) :
    mapAlgHom (R := R) (S := S) n a ∈
      weightSpace S (Equiv.Perm (Fin n)) (FominKirillovAlgebra S n) g := by
  rw [mapAlgHom_apply]; exact mapRingHom_mem_weightSpace _ ha

lemma mapAlgHom_single_one_smul [Algebra R S] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : FominKirillovAlgebra R n) :
    mapAlgHom (R := R) (S := S) n (MonoidAlgebra.single σ (1 : R) • a) =
      MonoidAlgebra.single σ (1 : S) • mapAlgHom (R := R) (S := S) n a := by
  simp only [mapAlgHom_apply, mapRingHom_single_one_smul]

@[simp, grind =] lemma mapAlgHom_starGen [Algebra R S] {m : ℕ} (i : Fin m) :
    mapAlgHom (R := R) (S := S) (m + 1) (starGen R i) = starGen S i := by
  rw [mapAlgHom_apply, mapRingHom_starGen]

@[simp, grind =] lemma mapAlgHom_wordEval [Algebra R S] {m : ℕ} (w : List (Fin m)) :
    mapAlgHom (R := R) (S := S) (m + 1) (wordEval R w) = wordEval S w := by
  rw [mapAlgHom_apply, mapRingHom_wordEval]

private noncomputable def freeMapRingHom (φ : R →+* S) (m : ℕ) :
    FreeAlgebra R (Fin m) →+* FreeAlgebra S (Fin m) :=
  let _ : Algebra R (FreeAlgebra S (Fin m)) :=
    ((algebraMap S (FreeAlgebra S (Fin m))).comp φ).toAlgebra' fun r a ↦
      Algebra.commutes (φ r) a
  (FreeAlgebra.lift R (fun k : Fin m ↦ FreeAlgebra.ι S k)).toRingHom

private lemma freeMapRingHom_ι (φ : R →+* S) {m : ℕ} (k : Fin m) :
    freeMapRingHom φ m (FreeAlgebra.ι R k) = FreeAlgebra.ι S k := by
  let _ : Algebra R (FreeAlgebra S (Fin m)) :=
    ((algebraMap S (FreeAlgebra S (Fin m))).comp φ).toAlgebra' fun r a ↦
      Algebra.commutes (φ r) a
  exact FreeAlgebra.lift_ι_apply _ k

private lemma freeMapRingHom_algebraMap (φ : R →+* S) {m : ℕ} (r : R) :
    freeMapRingHom φ m (algebraMap R (FreeAlgebra R (Fin m)) r) =
      algebraMap S (FreeAlgebra S (Fin m)) (φ r) := by
  let _ : Algebra R (FreeAlgebra S (Fin m)) :=
    ((algebraMap S (FreeAlgebra S (Fin m))).comp φ).toAlgebra' fun r a ↦
      Algebra.commutes (φ r) a
  exact AlgHom.commutes (R := R) _ r

private lemma freeMapRingHom_perm (φ : R →+* S) {m : ℕ} (σ : Equiv.Perm (Fin m))
    (u : FreeAlgebra R (Fin m)) :
    freeMapRingHom φ m (freePermEquiv R σ u) = freePermEquiv S σ (freeMapRingHom φ m u) := by
  induction u using FreeAlgebra.induction with
  | grade0 _ => rw [AlgEquiv.commutes, freeMapRingHom_algebraMap, AlgEquiv.commutes]
  | grade1 _ => rw [freePermEquiv_ι, freeMapRingHom_ι, freeMapRingHom_ι, freePermEquiv_ι]
  | add _ _ ihx ihy => simp only [map_add, ihx, ihy]
  | mul _ _ ihx ihy => simp only [map_mul, ihx, ihy]

private lemma freeMapRingHom_skewDeriv (φ : R →+* S) {m : ℕ} (i j : Fin m)
    (u : FreeAlgebra R (Fin m)) :
    freeMapRingHom φ m (skewDeriv R i j u) = skewDeriv S i j (freeMapRingHom φ m u) := by
  induction u using FreeAlgebra.induction with
  | grade0 _ =>
    rw [skewDeriv_algebraMap, map_zero, freeMapRingHom_algebraMap, skewDeriv_algebraMap]
  | grade1 _ =>
    rw [freeMapRingHom_ι, skewDeriv_ι, skewDeriv_ι]
    split_ifs <;> simp [freeMapRingHom_ι]
  | add _ _ ihx ihy => simp only [map_add, ihx, ihy]
  | mul _ _ ihx ihy =>
    rw [skewDeriv_mul, map_add, map_mul, map_mul, ihx, ihy, freeMapRingHom_perm, map_mul,
      skewDeriv_mul]

private lemma freeMapRingHom_mem_fpIdeal (φ : R →+* S) {m : ℕ} {u : FreeAlgebra R (Fin m)}
    (hu : u ∈ fpIdeal R m) : freeMapRingHom φ m u ∈ fpIdeal S m := by
  replace hu := mem_fpIdeal_iff.mp hu
  induction hu with
  | sq k => rw [map_mul, freeMapRingHom_ι]; exact sq_mem_fpIdeal k
  | zero => rw [map_zero]; exact zero_mem_fpIdeal
  | add _ _ ih1 ih2 => rw [map_add]; exact add_mem_fpIdeal ih1 ih2
  | neg _ ih => rw [map_neg]; exact neg_mem_fpIdeal ih
  | mul_left _ _ ih => rw [map_mul]; exact mul_left_mem_fpIdeal _ ih
  | mul_right _ _ ih => rw [map_mul]; exact mul_right_mem_fpIdeal _ ih
  | skewDeriv i j _ ih => rw [freeMapRingHom_skewDeriv]; exact skewDeriv_mem_fpIdeal i j ih
  | perm σ _ ih => rw [freeMapRingHom_perm]; exact freePermEquiv_mem_fpIdeal σ ih

/-- Base-change ring homomorphism `CAlg R m →+* CAlg S m` induced by `φ : R →+* S`. -/
noncomputable def cMapRingHom (φ : R →+* S) (m : ℕ) : CAlg R m →+* CAlg S m :=
  (fpIdeal R m).ringCon.lift ((cMk S m).toRingHom.comp (freeMapRingHom φ m)) fun u v h ↦ by
    change cMk S m (freeMapRingHom φ m u) = cMk S m (freeMapRingHom φ m v)
    rw [cMk_eq_iff, ← map_sub]
    exact freeMapRingHom_mem_fpIdeal φ (((fpIdeal R m).rel_iff u v).mp h)

lemma cMapRingHom_def (φ : R →+* S) {m : ℕ} (u : FreeAlgebra R (Fin m)) :
    cMapRingHom φ m (cMk R m u) =
      (let _ : Algebra R (FreeAlgebra S (Fin m)) :=
        ((algebraMap S (FreeAlgebra S (Fin m))).comp φ).toAlgebra' fun r a ↦
          Algebra.commutes (φ r) a
      cMk S m (FreeAlgebra.lift R (fun k : Fin m ↦ FreeAlgebra.ι S k) u)) := by
  conv_lhs => rw [cMk_def]
  rfl

private lemma cMapRingHom_cMk (φ : R →+* S) {m : ℕ} (u : FreeAlgebra R (Fin m)) :
    cMapRingHom φ m (cMk R m u) = cMk S m (freeMapRingHom φ m u) := by
  conv_lhs => rw [cMk_def]
  rfl

@[simp, grind =] lemma cMapRingHom_cGen (φ : R →+* S) {m : ℕ} (k : Fin m) :
    cMapRingHom φ m (cGen R k) = cGen S k := by
  rw [cGen_def, cGen_def, cMapRingHom_cMk, freeMapRingHom_ι]

@[simp] lemma cMapRingHom_algebraMap (φ : R →+* S) {m : ℕ} (r : R) :
    cMapRingHom φ m (algebraMap R (CAlg R m) r) = algebraMap S (CAlg S m) (φ r) := by
  rw [← AlgHom.commutes (cMk R m) r, cMapRingHom_cMk, freeMapRingHom_algebraMap,
    AlgHom.commutes (cMk S m)]

lemma cToFK_cMapRingHom (φ : R →+* S) {m : ℕ} (x : CAlg R m) :
    cToFK S m (cMapRingHom φ m x) = mapRingHom φ (m + 1) (cToFK R m x) := by
  obtain ⟨u, rfl⟩ := cMk_surjective x
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes (cMk R m), cMapRingHom_algebraMap, AlgHom.commutes, AlgHom.commutes,
      mapRingHom_algebraMap]
  | grade1 k =>
    rw [← cGen_def, cMapRingHom_cGen, cToFK_cGen, cToFK_cGen, mapRingHom_starGen]
  | add _ _ ihx ihy => simp only [map_add, ihx, ihy]
  | mul _ _ ihx ihy => simp only [map_mul, ihx, ihy]

/-- Base-change `R`-algebra homomorphism `CAlg R m →ₐ[R] CAlg S m` for an `R`-algebra `S`. -/
noncomputable def cMapAlgHom [Algebra R S] (m : ℕ) : CAlg R m →ₐ[R] CAlg S m :=
  { cMapRingHom (algebraMap R S) m with
    commutes' := fun r ↦ by
      change cMapRingHom (algebraMap R S) m (algebraMap R (CAlg R m) r) = _
      rw [cMapRingHom_algebraMap, ← IsScalarTower.algebraMap_apply] }

lemma cMapAlgHom_def [Algebra R S] (m : ℕ) :
    (cMapAlgHom (R := R) (S := S) m).toRingHom = cMapRingHom (algebraMap R S) m := by
  rw [cMapAlgHom]

lemma cMapAlgHom_apply [Algebra R S] {m : ℕ} (x : CAlg R m) :
    cMapAlgHom (R := R) (S := S) m x = cMapRingHom (algebraMap R S) m x := by
  simp [cMapAlgHom]

@[simp, grind =] lemma cMapAlgHom_cGen [Algebra R S] {m : ℕ} (k : Fin m) :
    cMapAlgHom (R := R) (S := S) m (cGen R k) = cGen S k := by
  rw [cMapAlgHom_apply, cMapRingHom_cGen]

lemma cToFK_cMapAlgHom [Algebra R S] {m : ℕ} (x : CAlg R m) :
    cToFK S m (cMapAlgHom (R := R) (S := S) m x) =
      mapAlgHom (R := R) (S := S) (m + 1) (cToFK R m x) := by
  rw [cMapAlgHom_apply, mapAlgHom_apply, cToFK_cMapRingHom]

end BaseChange

/-! ### 2. Vertex Embeddings and Braided-Hopf Compatibility -/

section VertexEmbeddings

variable {K : Type*} [CommRing K]

private lemma viaEmbedding_swap {m n : ℕ} (f : Fin m ↪ Fin n) (i j : Fin m) :
    Equiv.Perm.viaEmbedding (Equiv.swap i j) f = Equiv.swap (f i) (f j) := by
  ext x
  by_cases hx : x ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hx
    rw [Equiv.Perm.viaEmbedding_apply]
    rcases eq_or_ne k i with rfl | hki
    · simp
    · rcases eq_or_ne k j with rfl | hkj
      · simp
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj,
          Equiv.swap_apply_of_ne_of_ne (f.injective.ne hki) (f.injective.ne hkj)]
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx,
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx ⟨i, h.symm⟩) (fun h ↦ hx ⟨j, h.symm⟩)]

/-- Vertex embeddings intertwine `Perm`-weight spaces via `Equiv.Perm.viaEmbedding`. -/
theorem embedOfInjective_mem_weightSpace {m n : ℕ} (f : Fin m ↪ Fin n)
    {g : Equiv.Perm (Fin m)} {a : FominKirillovAlgebra K m}
    (ha : a ∈ weightSpace K (Equiv.Perm (Fin m)) (FominKirillovAlgebra K m) g) :
    embedOfInjective K f a ∈
      weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (Equiv.Perm.viaEmbedding g f) := by
  let mapG := MonoidAlgebra.mapDomainAlgHom K K (Equiv.Perm.viaEmbeddingHom f)
  have heq : (ydCoact K n).comp (embedOfInjective K f) =
      (Algebra.TensorProduct.map (embedOfInjective K f) mapG).comp (ydCoact K m) :=
    algHom_ext fun i j ↦ by
      simp only [AlgHom.comp_apply, embedOfInjective_gen, ydCoact_gen,
        Algebra.TensorProduct.map_tmul]
      congr 1
      simp [mapG, MonoidAlgebra.mapDomainAlgHom_apply, Equiv.Perm.viaEmbeddingHom_apply,
        viaEmbedding_swap]
  rw [mem_weightSpace] at ha ⊢
  change ydCoact K n (embedOfInjective K f a) = _
  change ydCoact K m a = _ at ha
  rw [show ydCoact K n (embedOfInjective K f a) = _ from AlgHom.congr_fun heq a,
    AlgHom.comp_apply, ha, Algebra.TensorProduct.map_tmul]
  congr 1
  simp [mapG, MonoidAlgebra.mapDomainAlgHom_apply, Equiv.Perm.viaEmbeddingHom_apply]

/-- Vertex embeddings commute with homogeneous degree projections `degProj`. -/
theorem embedOfInjective_degProj {m n : ℕ} (f : Fin m ↪ Fin n) (d : ℕ)
    (a : FominKirillovAlgebra K m) :
    embedOfInjective K f (degProj K m d a) = degProj K n d (embedOfInjective K f a) := by
  obtain ⟨N, ha⟩ := exists_finset_sum_degProj a
  conv_rhs => rw [ha, map_sum, map_sum]
  by_cases hle : d ≤ N
  · rw [Finset.sum_eq_single d
      (fun k _ hkd ↦ degProj_of_mem_of_ne (Ne.symm hkd)
        (embedOfInjective_mem_degSpace f (degProj_mem_degSpace k a)))
      (fun hd ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hd),
      degProj_of_mem (embedOfInjective_mem_degSpace f (degProj_mem_degSpace d a))]
  · have h0 : degProj K m d a = 0 := by
      conv_lhs => rw [ha, map_sum]
      exact Finset.sum_eq_zero fun k hk ↦
        degProj_of_mem_of_ne (by have := Finset.mem_range.mp hk; omega) (degProj_mem_degSpace k a)
    rw [h0, map_zero]
    exact (Finset.sum_eq_zero fun k hk ↦
      degProj_of_mem_of_ne (by have := Finset.mem_range.mp hk; omega)
        (embedOfInjective_mem_degSpace f (degProj_mem_degSpace k a))).symm

/-- Vertex embeddings intertwine the braided coproduct:
`Δ_n ∘ ι_f = (ι_f ⊗ ι_f) ∘ Δ_m`. -/
theorem comul_embedOfInjective {m n : ℕ} (f : Fin m ↪ Fin n) (a : FominKirillovAlgebra K m) :
    BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n) (comul K n (embedOfInjective K f a)) =
      TensorProduct.map (embedOfInjective K f).toLinearMap (embedOfInjective K f).toLinearMap
        (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin m)) (FominKirillovAlgebra K m)
          (FominKirillovAlgebra K m) (comul K m a)) := by
  let Gm := Equiv.Perm (Fin m)
  let Gn := Equiv.Perm (Fin n)
  let Am := FominKirillovAlgebra K m
  let An := FominKirillovAlgebra K n
  let ιf := embedOfInjective K f
  let Φlin : BraidedTensor K Gm Am Am →ₗ[K] BraidedTensor K Gn An An :=
    (BraidedTensor.toTensorEquiv K Gn An An).symm.toLinearMap ∘ₗ
      TensorProduct.map ιf.toLinearMap ιf.toLinearMap ∘ₗ
      (BraidedTensor.toTensorEquiv K Gm Am Am).toLinearMap
  have hΦ_btmul : ∀ u v : Am,
      Φlin (BraidedTensor.btmul u v) = BraidedTensor.btmul (ιf u) (ιf v) :=
    fun u v ↦ by simp [Φlin]
  let Φalg : BraidedTensor K Gm Am Am →ₐ[K] BraidedTensor K Gn An An :=
    { toFun := Φlin
      map_one' := by rw [BraidedTensor.one_def, hΦ_btmul, map_one, BraidedTensor.one_def]
      map_zero' := map_zero Φlin
      map_add' := map_add Φlin
      commutes' := fun r ↦ by
        rw [BraidedTensor.algebraMap_apply, hΦ_btmul, AlgHom.commutes, map_one,
          BraidedTensor.algebraMap_apply]
      map_mul' := fun x y ↦ by
        induction x using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
        | btmul_case u₁ v₁ =>
          induction y using BraidedTensor.inductionOn with
          | add_case _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
          | btmul_case u₂ v₂ =>
            rw [← weightDecomposition_sum (R := K) (G := Gm) v₁, Finsupp.sum,
              BraidedTensor.btmul_sum, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [weightDecomposition_apply]
            have hvg := weightProj_mem_weightSpace (R := K) (G := Gm) g v₁
            rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hvg, hΦ_btmul, hΦ_btmul,
              hΦ_btmul,
              BraidedTensor.btmul_mul_btmul_of_mem_weightSpace
                (embedOfInjective_mem_weightSpace f hvg),
              map_mul, map_mul, embedOfInjective_single_one_smul f g u₂] }
  have heq : (comul K n).comp ιf = Φalg.comp (comul K m) := algHom_ext fun i j ↦ by
    change comul K n (ιf (gen i j)) = Φlin (comul K m (gen i j))
    simp only [ιf, embedOfInjective_gen, comul_gen, map_add, hΦ_btmul, map_one]
  have hval := congrArg (BraidedTensor.toTensorEquiv K Gn An An) (AlgHom.congr_fun heq a)
  simpa [Φalg, Φlin] using hval

/-- Vertex embeddings intertwine the braided antipode: `S_n ∘ ι_f = ι_f ∘ S_m`. -/
theorem antipode_embedOfInjective {m n : ℕ} (f : Fin m ↪ Fin n) (a : FominKirillovAlgebra K m) :
    antipode K n (embedOfInjective K f a) = embedOfInjective K f (antipode K m a) := by
  let Gm := Equiv.Perm (Fin m)
  let Gn := Equiv.Perm (Fin n)
  have hwt_emb : ∀ (g : Gm) (u : FominKirillovAlgebra K m),
      weightProj K Gn _ (Equiv.Perm.viaEmbedding g f) (embedOfInjective K f u) =
        embedOfInjective K f (weightProj K Gm _ g u) := fun g u ↦
    weightProj_comm_of_preserves (embedOfInjective K f).toLinearMap
      (φ := fun h ↦ Equiv.Perm.viaEmbedding h f)
      (fun _ _ h ↦ Equiv.Perm.viaEmbeddingHom_injective f h)
      (fun _ _ h ↦ embedOfInjective_mem_weightSpace f h) g u
  have hwt_Sn : ∀ (h : Gn) (w : FominKirillovAlgebra K n),
      weightProj K Gn _ h (antipode K n w) = antipode K n (weightProj K Gn _ h w) := fun h w ↦
    weightProj_comm_of_preserves (antipode K n) Function.injective_id
      (fun _ _ hw ↦ antipode_mem_weightSpace hw) h w
  have hwt_Sm : ∀ (g : Gm) (u : FominKirillovAlgebra K m),
      weightProj K Gm _ g (antipode K m u) = antipode K m (weightProj K Gm _ g u) := fun g u ↦
    weightProj_comm_of_preserves (antipode K m) Function.injective_id
      (fun _ _ hu ↦ antipode_mem_weightSpace hu) g u
  induction a using FominKirillovAlgebra.inductionOn with
  | algebraMap _ => simp
  | gen _ => simp
  | add _ _ ihx ihy => simp only [map_add, ihx, ihy]
  | mul x y ihx ihy =>
    conv_lhs => rw [← weightDecomposition_sum (R := K) (G := Gm) x, Finsupp.sum]
    conv_rhs => rw [← weightDecomposition_sum (R := K) (G := Gm) x, Finsupp.sum]
    simp only [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [weightDecomposition_apply]
    have hxg := weightProj_mem_weightSpace (R := K) (G := Gm) g x
    rw [map_mul, antipode_mul_of_mem_weightSpace (embedOfInjective_mem_weightSpace f hxg),
      antipode_mul_of_mem_weightSpace hxg, map_mul, ← embedOfInjective_single_one_smul f g y]
    have ihx' : antipode K n (embedOfInjective K f (weightProj K Gm _ g x)) =
        embedOfInjective K f (antipode K m (weightProj K Gm _ g x)) := by
      rw [← hwt_emb, ← hwt_Sn, ihx, hwt_emb, hwt_Sm]
    have ihy' : antipode K n (embedOfInjective K f (MonoidAlgebra.single g (1 : K) • y)) =
        embedOfInjective K f (antipode K m (MonoidAlgebra.single g (1 : K) • y)) := by
      rw [embedOfInjective_single_one_smul, antipode_single_one_smul, antipode_single_one_smul,
        ihy, embedOfInjective_single_one_smul]
    rw [ihx', ihy']

/-- Vertex embeddings intertwine the homogeneous bidegree components `comulDegComp`. -/
theorem comulDegComp_embedOfInjective {m n : ℕ} (f : Fin m ↪ Fin n) (p q : ℕ)
    (a : FominKirillovAlgebra K m) :
    comulDegComp K n p q (embedOfInjective K f a) =
      TensorProduct.map (embedOfInjective K f).toLinearMap (embedOfInjective K f).toLinearMap
        (comulDegComp K m p q a) := by
  rw [comulDegComp_def, comulDegComp_def, comul_embedOfInjective, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  congr 2 <;> exact LinearMap.ext fun u ↦ (embedOfInjective_degProj f _ u).symm

/-- Vertex embeddings intertwine the left braided differential `fkLeftDiff`. -/
theorem fkLeftDiff_embedOfInjective {m n : ℕ} (f : Fin m ↪ Fin n) (a : FominKirillovAlgebra K m) :
    fkLeftDiff K n (embedOfInjective K f a) =
      TensorProduct.map (embedOfInjective K f).toLinearMap (embedOfInjective K f).toLinearMap
        (fkLeftDiff K m a) := by
  rw [fkLeftDiff_def, fkLeftDiff_def, comul_embedOfInjective, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    LinearMap.id_comp, LinearMap.comp_id]
  congr 2
  exact LinearMap.ext fun u ↦ (embedOfInjective_degProj f 1 u).symm

/-- Vertex embeddings intertwine the right braided differential `fkRightDiff`. -/
theorem fkRightDiff_embedOfInjective {m n : ℕ} (f : Fin m ↪ Fin n) (a : FominKirillovAlgebra K m) :
    fkRightDiff K n (embedOfInjective K f a) =
      TensorProduct.map (embedOfInjective K f).toLinearMap (embedOfInjective K f).toLinearMap
        (fkRightDiff K m a) := by
  rw [fkRightDiff_def, fkRightDiff_def, comul_embedOfInjective, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    LinearMap.id_comp, LinearMap.comp_id]
  congr 2
  exact LinearMap.ext fun u ↦ (embedOfInjective_degProj f 1 u).symm

/-- Vertex embeddings preserve braided primitive elements over any commutative ring `K`. -/
theorem IsBraidedPrimitive.embedOfInjective {m n : ℕ} (f : Fin m ↪ Fin n)
    {a : FominKirillovAlgebra K m} (ha : IsBraidedPrimitive a) :
    IsBraidedPrimitive (embedOfInjective K f a) := by
  rw [isBraidedPrimitive_def] at ha ⊢
  apply (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
    (FominKirillovAlgebra K n)).injective
  rw [comul_embedOfInjective, ha]
  simp

end VertexEmbeddings

section VertexEmbeddingsField

variable {K : Type*} [Field K]

/-- Over a field `K`, the tensor product of two injective `K`-linear maps is injective. -/
lemma tensorMap_injective_of_injective {M₁ M₂ N₁ N₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup N₁] [Module K N₁] [AddCommGroup N₂] [Module K N₂]
    {f : M₁ →ₗ[K] M₂} {g : N₁ →ₗ[K] N₂}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  have hfac : TensorProduct.map f g = (g.lTensor M₂).comp (f.rTensor N₁) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  rw [hfac]
  exact (Module.Flat.lTensor_preserves_injective_linearMap g hg).comp
    (Module.Flat.rTensor_preserves_injective_linearMap f hf)

/-- Over a field `K`, an element `a ∈ E_m` is braided primitive iff its image under any vertex
embedding `embedOfInjective K f` is braided primitive in `E_n`. -/
theorem isBraidedPrimitive_embedOfInjective_iff {m n : ℕ} (f : Fin m ↪ Fin n)
    {a : FominKirillovAlgebra K m} :
    IsBraidedPrimitive (embedOfInjective K f a) ↔ IsBraidedPrimitive a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.embedOfInjective f⟩
  rw [isBraidedPrimitive_def] at h ⊢
  apply (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin m)) (FominKirillovAlgebra K m)
    (FominKirillovAlgebra K m)).injective
  have hinj : Function.Injective (embedOfInjective K f).toLinearMap :=
    embedOfInjective_injective f
  apply tensorMap_injective_of_injective hinj hinj
  rw [← comul_embedOfInjective, h]
  simp

/-- Over a field `K`, injectivity of `Δ_{1, d - 1}` on `degSpace K n d` descends along any vertex
embedding `f : Fin m ↪ Fin n` to `degSpace K m d`. -/
theorem ker_comulDegComp_one_embedOfInjective {m n d : ℕ} (f : Fin m ↪ Fin n)
    (hn : ∀ b ∈ degSpace K n d, comulDegComp K n 1 (d - 1) b = 0 → b = 0)
    {a : FominKirillovAlgebra K m} (ha : a ∈ degSpace K m d)
    (h0 : comulDegComp K m 1 (d - 1) a = 0) : a = 0 :=
  embedOfInjective_injective f <| by
    rw [map_zero]
    exact hn _ (embedOfInjective_mem_degSpace f ha)
      (by rw [comulDegComp_embedOfInjective, h0, map_zero])

/-- Over a field `K`, infinite-dimensionality of `E_m` propagates to `E_n` for all `m ≤ n`. -/
theorem not_finite_of_le {m n : ℕ} (hmn : m ≤ n)
    (hm : ¬ Module.Finite K (FominKirillovAlgebra K m)) :
    ¬ Module.Finite K (FominKirillovAlgebra K n) := fun _ ↦
  hm (Module.Finite.of_injective (embedOfInjective K (Fin.castLEEmb hmn)).toLinearMap
    (embedOfInjective_injective _))

end VertexEmbeddingsField

/-! ### 3. Index-Support Compatibility with the Braided Coproduct and Primitives -/

section SupportCoproduct

variable {K : Type*} [CommRing K]

/-- Every permutation `σ : Perm (Fin n)` maps `supportSpace K n T` into
`supportSpace K n (T.map σ.toEmbedding)`. -/
theorem single_one_smul_mem_supportSpace {n : ℕ} (σ : Equiv.Perm (Fin n))
    {T : Finset (Fin n)} {a : FominKirillovAlgebra K n} (ha : a ∈ supportSpace K n T) :
    MonoidAlgebra.single σ (1 : K) • a ∈ supportSpace K n (T.map σ.toEmbedding) := by
  let mapU : MonoidAlgebra K (FinsetUnion n) →ₐ[K] MonoidAlgebra K (FinsetUnion n) :=
    MonoidAlgebra.mapDomainAlgHom K K
      { toFun := fun s ↦ ⟨s.val.map σ.toEmbedding⟩
        map_one' := by ext x; simp
        map_mul' := fun s t ↦ by ext x; simp }
  have heq : (supportCoact K n).comp (permEquiv K n σ).toAlgHom =
      (Algebra.TensorProduct.map (permEquiv K n σ).toAlgHom mapU).comp (supportCoact K n) :=
    algHom_ext fun i j ↦ by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, permEquiv_gen, supportCoact_gen,
        Algebra.TensorProduct.map_tmul]
      congr 1
      have hpair : ({i, j} : Finset (Fin n)).map σ.toEmbedding = {σ i, σ j} := by ext x; simp
      simp [mapU, MonoidAlgebra.mapDomainAlgHom_apply, hpair]
  rw [single_one_smul_apply]
  rw [mem_supportSpace_iff] at ha ⊢
  have hval := AlgHom.congr_fun heq a
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ha, Algebra.TensorProduct.map_tmul] at hval
  refine hval.trans ?_
  congr 1
  simp [mapU, MonoidAlgebra.mapDomainAlgHom_apply]

private lemma supportCoact_comm_ydCoact {n : ℕ} :
    ∀ a : FominKirillovAlgebra K n,
      ∀ g : Equiv.Perm (Fin n), ∀ S : Finset (Fin n),
        supportProj K n S (weightProj K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g a) =
          weightProj K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g (supportProj K n S a) := by
  intro a g S
  let G := Equiv.Perm (Fin n)
  induction a using FominKirillovAlgebra.inductionOn generalizing g S with
  | algebraMap r =>
    have hrG : algebraMap K (FominKirillovAlgebra K n) r ∈ weightSpace K G _ 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace
    have hrS : algebraMap K (FominKirillovAlgebra K n) r ∈ supportSpace K n ∅ := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r one_mem_supportSpace
    by_cases hg : g = 1 <;> by_cases hS : S = ∅
    · subst hg hS
      rw [TauCeti.Comodule.weightProj_of_mem hrG, supportProj_of_mem hrS,
        TauCeti.Comodule.weightProj_of_mem hrG]
    · subst hg
      rw [TauCeti.Comodule.weightProj_of_mem hrG, supportProj_of_mem_of_ne hS hrS, map_zero]
    · subst hS
      rw [TauCeti.Comodule.weightProj_of_mem_of_ne hg hrG, map_zero,
        supportProj_of_mem hrS, TauCeti.Comodule.weightProj_of_mem_of_ne hg hrG]
    · rw [TauCeti.Comodule.weightProj_of_mem_of_ne hg hrG, map_zero,
        supportProj_of_mem_of_ne hS hrS, map_zero]
  | @gen i j hlt =>
    have hij : i ≠ j := ne_of_lt hlt
    by_cases hg : g = Equiv.swap i j <;> by_cases hS : S = {i, j}
    · subst hg hS
      rw [TauCeti.Comodule.weightProj_of_mem (gen_mem_weightSpace hij),
        supportProj_of_mem (gen_mem_supportSpace i j),
        TauCeti.Comodule.weightProj_of_mem (gen_mem_weightSpace hij)]
    · subst hg
      rw [TauCeti.Comodule.weightProj_of_mem (gen_mem_weightSpace hij),
        supportProj_of_mem_of_ne hS (gen_mem_supportSpace i j), map_zero]
    · subst hS
      rw [TauCeti.Comodule.weightProj_of_mem_of_ne hg (gen_mem_weightSpace hij), map_zero,
        supportProj_of_mem (gen_mem_supportSpace i j),
        TauCeti.Comodule.weightProj_of_mem_of_ne hg (gen_mem_weightSpace hij)]
    · rw [TauCeti.Comodule.weightProj_of_mem_of_ne hg (gen_mem_weightSpace hij), map_zero,
        supportProj_of_mem_of_ne hS (gen_mem_supportSpace i j), map_zero]
  | add _ _ ihx ihy => simp only [map_add, ihx, ihy]
  | mul x y ihx ihy =>
    have hxG : x = ∑ g₁ ∈ (Finset.univ : Finset G), ∑ S₁ : Finset (Fin n),
        supportProj K n S₁ (weightProj K G _ g₁ x) := by
      conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) x,
        Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
      rw [weightDecomposition_apply, sum_supportProj_eq_self]
    have hyG : y = ∑ g₂ ∈ (Finset.univ : Finset G), ∑ S₂ : Finset (Fin n),
        supportProj K n S₂ (weightProj K G _ g₂ y) := by
      conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) y,
        Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
      rw [weightDecomposition_apply, sum_supportProj_eq_self]
    conv_lhs => rw [hxG, hyG]
    conv_rhs => rw [hxG, hyG]
    simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun S₁ _ ↦
      Finset.sum_congr rfl fun g₂ _ ↦ Finset.sum_congr rfl fun S₂ _ ↦ ?_
    have hu₁G : supportProj K n S₁ (weightProj K G _ g₁ x) ∈ weightSpace K G _ g₁ := by
      rw [ihx]; exact weightProj_mem_weightSpace g₁ _
    have hu₂G : supportProj K n S₂ (weightProj K G _ g₂ y) ∈ weightSpace K G _ g₂ := by
      rw [ihy]; exact weightProj_mem_weightSpace g₂ _
    have hmG := NicholsAlgebra.IsYDAlgebra.mul_mem_weightSpace hu₁G hu₂G
    have hmS := mul_mem_supportSpace
      (supportProj_mem_supportSpace S₁ (weightProj K G _ g₁ x))
      (supportProj_mem_supportSpace S₂ (weightProj K G _ g₂ y))
    by_cases hg : g = g₁ * g₂ <;> by_cases hS : S = S₁ ∪ S₂
    · subst hg hS
      rw [TauCeti.Comodule.weightProj_of_mem hmG, supportProj_of_mem hmS,
        TauCeti.Comodule.weightProj_of_mem hmG]
    · subst hg
      rw [TauCeti.Comodule.weightProj_of_mem hmG, supportProj_of_mem_of_ne hS hmS, map_zero]
    · subst hS
      rw [TauCeti.Comodule.weightProj_of_mem_of_ne hg hmG, map_zero, supportProj_of_mem hmS,
        TauCeti.Comodule.weightProj_of_mem_of_ne hg hmG]
    · rw [TauCeti.Comodule.weightProj_of_mem_of_ne hg hmG, map_zero,
        supportProj_of_mem_of_ne hS hmS, map_zero]

private lemma weightProj_mem_supportSpace {n : ℕ} (g : Equiv.Perm (Fin n))
    {T : Finset (Fin n)} {a : FominKirillovAlgebra K n} (ha : a ∈ supportSpace K n T) :
    weightProj K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g a ∈ supportSpace K n T := by
  rw [← supportProj_of_mem ha, ← supportCoact_comm_ydCoact]
  exact supportProj_mem_supportSpace T _

private lemma weightProj_eq_zero_of_mem_supportSpace_of_not_fix {n : ℕ}
    {g : Equiv.Perm (Fin n)} {V : Finset (Fin n)} {v : FominKirillovAlgebra K n}
    (hv : v ∈ supportSpace K n V) (hnot : ∃ x : Fin n, x ∉ V ∧ g x ≠ x) :
    weightProj K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g v = 0 := by
  let G := Equiv.Perm (Fin n)
  let H : Subgroup G :=
    { carrier := {σ : G | ∀ x, x ∉ V → σ x = x}
      one_mem' := fun _ _ ↦ rfl
      mul_mem' := fun {σ τ} hσ hτ x hx ↦ by rw [Equiv.Perm.mul_apply, hτ x hx, hσ x hx]
      inv_mem' := fun {σ} hσ x hx ↦ by
        rw [Equiv.Perm.inv_eq_iff_eq]
        exact (hσ x hx).symm }
  have hgH : g ∉ H := by rintro hg; obtain ⟨x, hxV, hgx⟩ := hnot; exact hgx (hg x hxV)
  have hall : ∀ a : FominKirillovAlgebra K n, ∀ T : Finset (Fin n), T ⊆ V →
      ∀ σ : G, σ ∉ H → weightProj K G _ σ (supportProj K n T a) = 0 := by
    intro a
    induction a using FominKirillovAlgebra.inductionOn with
    | algebraMap r =>
      intro T _ σ hσ
      have hrS : algebraMap K (FominKirillovAlgebra K n) r ∈ supportSpace K n ∅ := by
        rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r one_mem_supportSpace
      have hrG : algebraMap K (FominKirillovAlgebra K n) r ∈ weightSpace K G _ 1 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace
      by_cases hT : T = ∅
      · subst hT
        rw [supportProj_of_mem hrS]
        exact TauCeti.Comodule.weightProj_of_mem_of_ne (by rintro rfl; exact hσ H.one_mem) hrG
      · rw [supportProj_of_mem_of_ne hT hrS, map_zero]
    | @gen i j hlt =>
      intro T hTV σ hσ
      have hij : i ≠ j := ne_of_lt hlt
      by_cases hT : T = {i, j}
      · subst hT
        rw [supportProj_of_mem (gen_mem_supportSpace i j)]
        have hswapH : Equiv.swap i j ∈ H := fun x hxV ↦
          Equiv.swap_apply_of_ne_of_ne
            (fun hxi ↦ hxV (hTV (by simp [hxi])))
            (fun hxj ↦ hxV (hTV (by simp [hxj])))
        exact TauCeti.Comodule.weightProj_of_mem_of_ne (by rintro rfl; exact hσ hswapH)
          (gen_mem_weightSpace hij)
      · rw [supportProj_of_mem_of_ne hT (gen_mem_supportSpace i j), map_zero]
    | add _ _ ih₁ ih₂ =>
      intro T hTV σ hσ; simp only [map_add, ih₁ T hTV σ hσ, ih₂ T hTV σ hσ, add_zero]
    | mul x y ihx ihy =>
      intro T hTV σ hσ
      conv_lhs => rw [← sum_supportProj_eq_self x, ← sum_supportProj_eq_self y]
      simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun T₁ _ ↦ Finset.sum_eq_zero fun T₂ _ ↦ ?_
      have hmS := mul_mem_supportSpace (supportProj_mem_supportSpace T₁ x)
        (supportProj_mem_supportSpace T₂ y)
      by_cases hT : T = T₁ ∪ T₂
      · subst hT
        rw [supportProj_of_mem hmS]
        have hxW : supportProj K n T₁ x = ∑ g₁ ∈ (Finset.univ : Finset G),
            weightProj K G _ g₁ (supportProj K n T₁ x) := by
          conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) (supportProj K n T₁ x),
            Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          exact Finset.sum_congr rfl fun g₁ _ ↦ weightDecomposition_apply _ g₁
        have hyW : supportProj K n T₂ y = ∑ g₂ ∈ (Finset.univ : Finset G),
            weightProj K G _ g₂ (supportProj K n T₂ y) := by
          conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) (supportProj K n T₂ y),
            Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          exact Finset.sum_congr rfl fun g₂ _ ↦ weightDecomposition_apply _ g₂
        conv_lhs => rw [hxW, hyW]
        simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun g₁ _ ↦ Finset.sum_eq_zero fun g₂ _ ↦ ?_
        by_cases hg₁ : g₁ ∈ H
        · by_cases hg₂ : g₂ ∈ H
          · exact TauCeti.Comodule.weightProj_of_mem_of_ne
              (by rintro rfl; exact hσ (H.mul_mem hg₁ hg₂))
              (NicholsAlgebra.IsYDAlgebra.mul_mem_weightSpace
                (weightProj_mem_weightSpace g₁ _) (weightProj_mem_weightSpace g₂ _))
          · rw [ihy T₂ (Finset.union_subset_right hTV) g₂ hg₂, mul_zero, map_zero]
        · rw [ihx T₁ (Finset.union_subset_left hTV) g₁ hg₁, zero_mul, map_zero]
      · rw [supportProj_of_mem_of_ne hT hmS, map_zero]
  rw [← supportProj_of_mem hv]
  exact hall v V Finset.Subset.rfl g hgH

/-- **Index-support compatibility with the braided coproduct**:
`Δ(FK_n(K; T)) ⊆ ∑_{U ∪ V = T} FK_n(K; U) ⊗ FK_n(K; V)`. -/
theorem comul_mem_supportSpace_span {n : ℕ} {T : Finset (Fin n)} {a : FominKirillovAlgebra K n}
    (ha : a ∈ supportSpace K n T) :
    BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n) (comul K n a) ∈
      Submodule.span K {z : FominKirillovAlgebra K n ⊗[K] FominKirillovAlgebra K n |
        ∃ U V : Finset (Fin n), U ∪ V = T ∧
          ∃ u ∈ supportSpace K n U, ∃ v ∈ supportSpace K n V, z = u ⊗ₜ[K] v} := by
  let A := FominKirillovAlgebra K n
  let G := Equiv.Perm (Fin n)
  let W (S : Finset (Fin n)) : Submodule K (A ⊗[K] A) :=
    Submodule.span K {z : A ⊗[K] A |
      ∃ U V : Finset (Fin n), U ∪ V = S ∧
        ∃ u ∈ supportSpace K n U, ∃ v ∈ supportSpace K n V, z = u ⊗ₜ[K] v}
  have hall : ∀ (x : A) (S : Finset (Fin n)),
      BraidedTensor.toTensorEquiv K G A A (comul K n (supportProj K n S x)) ∈ W S := by
    intro x
    induction x using FominKirillovAlgebra.inductionOn with
    | algebraMap r =>
      intro S
      have hrS : algebraMap K A r ∈ supportSpace K n ∅ := by
        rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r one_mem_supportSpace
      by_cases hS : S = ∅
      · subst hS
        rw [supportProj_of_mem hrS, Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul,
          BraidedTensor.one_def, BraidedTensor.toTensorEquiv_apply, BraidedTensor.toTensor_btmul]
        exact Submodule.smul_mem _ r (Submodule.subset_span
          ⟨∅, ∅, Finset.empty_union ∅, 1, one_mem_supportSpace, 1, one_mem_supportSpace, rfl⟩)
      · rw [supportProj_of_mem_of_ne hS hrS, map_zero, map_zero]; exact Submodule.zero_mem _
    | @gen i j _ =>
      intro S
      by_cases hS : S = {i, j}
      · subst hS
        rw [supportProj_of_mem (gen_mem_supportSpace i j), comul_gen, map_add,
          BraidedTensor.toTensorEquiv_apply, BraidedTensor.toTensor_btmul,
          BraidedTensor.toTensorEquiv_apply, BraidedTensor.toTensor_btmul]
        exact Submodule.add_mem _
          (Submodule.subset_span ⟨{i, j}, ∅, Finset.union_empty _, _, gen_mem_supportSpace i j,
            1, one_mem_supportSpace, rfl⟩)
          (Submodule.subset_span ⟨∅, {i, j}, Finset.empty_union _, 1, one_mem_supportSpace,
            _, gen_mem_supportSpace i j, rfl⟩)
      · rw [supportProj_of_mem_of_ne hS (gen_mem_supportSpace i j), map_zero, map_zero]
        exact Submodule.zero_mem _
    | add _ _ ih₁ ih₂ =>
      intro S; rw [map_add, map_add, map_add]; exact Submodule.add_mem _ (ih₁ S) (ih₂ S)
    | mul x y ihx ihy =>
      intro S
      rw [show x * y = (∑ S₁, supportProj K n S₁ x) * (∑ S₂, supportProj K n S₂ y) by
        rw [sum_supportProj_eq_self, sum_supportProj_eq_self]]
      simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
      refine Submodule.sum_mem _ fun S₁ _ ↦ Submodule.sum_mem _ fun S₂ _ ↦ ?_
      have hmS := mul_mem_supportSpace (supportProj_mem_supportSpace S₁ x)
        (supportProj_mem_supportSpace S₂ y)
      by_cases hS : S = S₁ ∪ S₂
      · subst hS
        rw [supportProj_of_mem hmS, map_mul]
        have hmul_W : ∀ z₁ ∈ W S₁, ∀ z₂ ∈ W S₂,
            BraidedTensor.toTensorEquiv K G A A
              ((BraidedTensor.toTensorEquiv K G A A).symm z₁ *
                (BraidedTensor.toTensorEquiv K G A A).symm z₂) ∈ W (S₁ ∪ S₂) := by
          intro z₁ hz₁ z₂ hz₂
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, add_mul]; exact Submodule.add_mem _ h₁ h₂)
            (fun r _ _ h₁ ↦ by
              simp only [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ r h₁)
            hz₁
          rintro _ ⟨U₁, V₁, rfl, u₁, hu₁, v₁, hv₁, rfl⟩
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, mul_add]; exact Submodule.add_mem _ h₁ h₂)
            (fun r _ _ h₁ ↦ by
              simp only [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ r h₁)
            hz₂
          rintro _ ⟨U₂, V₂, rfl, u₂, hu₂, v₂, hv₂, rfl⟩
          rw [BraidedTensor.toTensorEquiv_symm_tmul, BraidedTensor.toTensorEquiv_symm_tmul,
            ← weightDecomposition_sum (R := K) (G := G) v₁,
            Finsupp.sum_fintype _ _ (fun _ ↦ rfl), BraidedTensor.btmul_sum, Finset.sum_mul, map_sum]
          refine Submodule.sum_mem _ fun g _ ↦ ?_
          rw [weightDecomposition_apply]
          by_cases hfix : ∀ p : Fin n, p ∉ V₁ → g p = p
          · have hv₁g := weightProj_mem_weightSpace (R := K) (G := G) g v₁
            have hv₁gS := weightProj_mem_supportSpace g hv₁
            rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hv₁g,
              BraidedTensor.toTensorEquiv_apply, BraidedTensor.toTensor_btmul]
            have hu₂gS := single_one_smul_mem_supportSpace g hu₂
            have hunion : (U₁ ∪ U₂.map g.toEmbedding) ∪ (V₁ ∪ V₂) = (U₁ ∪ V₁) ∪ (U₂ ∪ V₂) := by
              have hgV₁ : ∀ p : Fin n, p ∈ V₁ ↔ g p ∈ V₁ := fun p ↦ ⟨fun hp ↦ by
                by_contra hgp
                exact hgp (by rwa [g.injective (hfix (g p) hgp)]),
                fun hgp ↦ by by_contra hp; exact hp (by rwa [hfix p hp] at hgp)⟩
              ext q
              simp only [Finset.mem_union, Finset.mem_map, Equiv.toEmbedding_apply]
              constructor
              · rintro ((hq | ⟨p, hp, rfl⟩) | hq | hq)
                · exact Or.inl (Or.inl hq)
                · by_cases hpV₁ : p ∈ V₁
                  · exact Or.inl (Or.inr ((hgV₁ p).mp hpV₁))
                  · rw [hfix p hpV₁]; exact Or.inr (Or.inl hp)
                · exact Or.inl (Or.inr hq)
                · exact Or.inr (Or.inr hq)
              · rintro ((hq | hq) | hq | hq)
                · exact Or.inl (Or.inl hq)
                · exact Or.inr (Or.inl hq)
                · by_cases hqV₁ : q ∈ V₁
                  · exact Or.inr (Or.inl hqV₁)
                  · exact Or.inl (Or.inr ⟨q, hq, hfix q hqV₁⟩)
                · exact Or.inr (Or.inr hq)
            exact Submodule.subset_span ⟨U₁ ∪ U₂.map g.toEmbedding, V₁ ∪ V₂, hunion,
              _, mul_mem_supportSpace hu₁ hu₂gS, _, mul_mem_supportSpace hv₁gS hv₂, rfl⟩
          · push Not at hfix
            rw [weightProj_eq_zero_of_mem_supportSpace_of_not_fix hv₁ hfix,
              BraidedTensor.btmul_zero, zero_mul, map_zero]
            exact Submodule.zero_mem _
        have h := hmul_W _ (ihx S₁) _ (ihy S₂)
        rwa [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
      · rw [supportProj_of_mem_of_ne hS hmS, map_zero, map_zero]
        exact Submodule.zero_mem _
  rw [← supportProj_of_mem ha]
  exact hall a T

private lemma degProj_mem_supportSpace {n : ℕ} (d : ℕ) {T : Finset (Fin n)}
    {a : FominKirillovAlgebra K n} (ha : a ∈ supportSpace K n T) :
    degProj K n d a ∈ supportSpace K n T := by
  have hpres : ∀ (S : Finset (Fin n)) (m : ℕ) {x : FominKirillovAlgebra K n},
      x ∈ degSpace K n m → supportProj K n S x ∈ degSpace K n m := by
    intro S m x hx
    rw [← degProj_of_mem hx]
    clear hx
    induction x using FominKirillovAlgebra.inductionOn generalizing S m with
    | algebraMap r =>
      have hrS : algebraMap K (FominKirillovAlgebra K n) r ∈ supportSpace K n ∅ := by
        rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r one_mem_supportSpace
      by_cases hm : m = 0
      · subst hm
        rw [degProj_of_mem (algebraMap_mem_degSpace_zero r)]
        by_cases hS : S = ∅
        · subst hS; rw [supportProj_of_mem hrS]; exact algebraMap_mem_degSpace_zero r
        · rw [supportProj_of_mem_of_ne hS hrS]; exact Submodule.zero_mem _
      · rw [degProj_of_mem_of_ne hm (algebraMap_mem_degSpace_zero r), map_zero]
        exact Submodule.zero_mem _
    | @gen i j _ =>
      by_cases hm : m = 1
      · subst hm
        rw [degProj_of_mem (gen_mem_degSpace i j)]
        by_cases hS : S = {i, j}
        · subst hS; rw [supportProj_of_mem (gen_mem_supportSpace i j)]; exact gen_mem_degSpace i j
        · rw [supportProj_of_mem_of_ne hS (gen_mem_supportSpace i j)]; exact Submodule.zero_mem _
      · rw [degProj_of_mem_of_ne hm (gen_mem_degSpace i j), map_zero]; exact Submodule.zero_mem _
    | add _ _ ih₁ ih₂ => rw [map_add, map_add]; exact Submodule.add_mem _ (ih₁ S m) (ih₂ S m)
    | mul u v ihu ihv =>
      obtain ⟨N₁, hu⟩ := exists_finset_sum_degProj u
      obtain ⟨N₂, hv⟩ := exists_finset_sum_degProj v
      rw [show u * v = (∑ d₁ ∈ Finset.range (N₁ + 1), degProj K n d₁ u) *
          (∑ d₂ ∈ Finset.range (N₂ + 1), degProj K n d₂ v) by rw [← hu, ← hv]]
      simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
      refine Submodule.sum_mem _ fun m₁ _ ↦ Submodule.sum_mem _ fun m₂ _ ↦ ?_
      by_cases hm : m = m₁ + m₂
      · subst hm
        rw [degProj_of_mem
            (mul_mem_degSpace (degProj_mem_degSpace m₁ u) (degProj_mem_degSpace m₂ v)),
          ← sum_supportProj_eq_self (degProj K n m₁ u),
          ← sum_supportProj_eq_self (degProj K n m₂ v)]
        simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
        refine Submodule.sum_mem _ fun S₁ _ ↦ Submodule.sum_mem _ fun S₂ _ ↦ ?_
        have hmS := mul_mem_supportSpace
          (supportProj_mem_supportSpace (K := K) S₁ (degProj K n m₁ u))
          (supportProj_mem_supportSpace (K := K) S₂ (degProj K n m₂ v))
        by_cases hS : S = S₁ ∪ S₂
        · subst hS
          rw [supportProj_of_mem hmS]
          exact mul_mem_degSpace (ihu S₁ m₁) (ihv S₂ m₂)
        · rw [supportProj_of_mem_of_ne hS hmS]; exact Submodule.zero_mem _
      · rw [degProj_of_mem_of_ne hm
          (mul_mem_degSpace (degProj_mem_degSpace m₁ u) (degProj_mem_degSpace m₂ v)), map_zero]
        exact Submodule.zero_mem _
  rw [← supportProj_of_mem ha, degProj_comm_of_preserves (supportProj K n T)
    (fun m x hx ↦ hpres T m hx) d a]
  exact supportProj_mem_supportSpace T _

/-- Homogeneous bidegree components `comulDegComp K n p q` respect the index-support grading. -/
theorem comulDegComp_mem_supportSpace_span {n : ℕ} (p q : ℕ) {T : Finset (Fin n)}
    {a : FominKirillovAlgebra K n} (ha : a ∈ supportSpace K n T) :
    comulDegComp K n p q a ∈
      Submodule.span K {z : FominKirillovAlgebra K n ⊗[K] FominKirillovAlgebra K n |
        ∃ U V : Finset (Fin n), U ∪ V = T ∧
          ∃ u ∈ supportSpace K n U, ∃ v ∈ supportSpace K n V, z = u ⊗ₜ[K] v} := by
  rw [comulDegComp_def]
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁)
    (comul_mem_supportSpace_span ha)
  rintro _ ⟨U, V, hUV, u, hu, v, hv, rfl⟩
  exact Submodule.subset_span
    ⟨U, V, hUV, _, degProj_mem_supportSpace p hu, _, degProj_mem_supportSpace q hv, rfl⟩

/-- Applying `supportProj U ⊗ supportProj V` to `Δ(a)` for `a ∈ supportSpace K n T` vanishes
whenever `U ∪ V ≠ T`. -/
theorem supportProj_comul_eq_zero_of_ne {n : ℕ} {U V T : Finset (Fin n)} (hUV : U ∪ V ≠ T)
    {a : FominKirillovAlgebra K n} (ha : a ∈ supportSpace K n T) :
    TensorProduct.map (supportProj K n U) (supportProj K n V)
      (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n) (comul K n a)) = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂, add_zero])
    (fun r _ _ h₁ ↦ by simp only [map_smul, h₁, smul_zero])
    (comul_mem_supportSpace_span ha)
  rintro _ ⟨U', V', rfl, u, hu, v, hv, rfl⟩
  simp only [TensorProduct.map_tmul]
  by_cases hU : U = U'
  · subst hU
    have hV : V ≠ V' := fun h ↦ hUV (h ▸ rfl)
    rw [supportProj_of_mem_of_ne hV hv, TensorProduct.tmul_zero]
  · rw [supportProj_of_mem_of_ne hU hu, TensorProduct.zero_tmul]

/-- **Index-support criterion for braided primitivity**:
an element `a ∈ FK_n(K)` is braided primitive if and only if every index-support component
`supportProj K n T a` (`T ⊆ Fin n`) is braided primitive. -/
theorem isBraidedPrimitive_iff_forall_supportProj {n : ℕ} (a : FominKirillovAlgebra K n) :
    IsBraidedPrimitive a ↔ ∀ T : Finset (Fin n), IsBraidedPrimitive (supportProj K n T a) := by
  let A := FominKirillovAlgebra K n
  let G := Equiv.Perm (Fin n)
  let ev := BraidedTensor.toTensorEquiv K G A A
  refine ⟨fun ha T ↦ ?_, fun h ↦ ?_⟩
  · have hcounit : counit K n a = 0 := ha.counit_eq_zero
    rw [isBraidedPrimitive_def] at ha ⊢
    apply ev.injective
    have ha_eq : ev (comul K n a) = a ⊗ₜ[K] 1 + 1 ⊗ₜ[K] a := by
      rw [ha, map_add]
      simp [ev]
    have hsum_id : ∀ z : A ⊗[K] A,
        ∑ UV : Finset (Fin n) × Finset (Fin n),
          TensorProduct.map (supportProj K n UV.1) (supportProj K n UV.2) z = z := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add _ _ j₁ j₂ => simp only [map_add, Finset.sum_add_distrib, j₁, j₂]
      | tmul u v =>
        rw [Fintype.sum_prod_type]
        simp_rw [TensorProduct.map_tmul, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul,
          sum_supportProj_eq_self]
    have hproj_sum : ∀ S : Finset (Fin n),
        ∑ UV ∈ (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
            (fun p ↦ p.1 ∪ p.2 = S),
          TensorProduct.map (supportProj K n UV.1) (supportProj K n UV.2)
            (ev (comul K n (supportProj K n S a))) =
          ev (comul K n (supportProj K n S a)) := fun S ↦ by
      conv_rhs => rw [← hsum_id (ev (comul K n (supportProj K n S a)))]
      exact Finset.sum_subset (Finset.subset_univ _) fun UV _ hnot ↦
        supportProj_comul_eq_zero_of_ne
          (by simpa [Finset.mem_filter] using hnot)
          (supportProj_mem_supportSpace S a)
    have hrhs : ev (BraidedTensor.btmul (supportProj K n T a) 1 +
        BraidedTensor.btmul 1 (supportProj K n T a)) =
        supportProj K n T a ⊗ₜ[K] 1 + 1 ⊗ₜ[K] supportProj K n T a := by
      rw [map_add]; simp [ev]
    rw [← hproj_sum T, hrhs]
    have hfilter_eq : ∑ UV ∈ (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
          (fun p ↦ p.1 ∪ p.2 = T),
        TensorProduct.map (supportProj K n UV.1) (supportProj K n UV.2)
          (ev (comul K n (supportProj K n T a))) =
        ∑ UV ∈ (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
          (fun p ↦ p.1 ∪ p.2 = T),
        TensorProduct.map (supportProj K n UV.1) (supportProj K n UV.2)
          (ev (comul K n a)) := by
      refine Finset.sum_congr rfl fun UV hUV ↦ ?_
      have hUVT : UV.1 ∪ UV.2 = T := (Finset.mem_filter.mp hUV).2
      conv_rhs => rw [← sum_supportProj_eq_self a, map_sum, map_sum, map_sum]
      exact (Finset.sum_eq_single T
        (fun S _ hST ↦ supportProj_comul_eq_zero_of_ne (hUVT.trans_ne hST.symm)
          (supportProj_mem_supportSpace S a))
        (fun habs ↦ absurd (Finset.mem_univ T) habs)).symm
    rw [hfilter_eq, ha_eq]
    by_cases hT : T = ∅
    · subst hT
      have h0_emp : supportProj K n ∅ a = 0 := by
        have hemp_deg0 : ∀ x : A, supportProj K n ∅ x = algebraMap K A (counit K n x) := by
          intro x
          induction x using FominKirillovAlgebra.inductionOn with
          | algebraMap r =>
            have hrS : algebraMap K A r ∈ supportSpace K n ∅ := by
              rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r one_mem_supportSpace
            rw [supportProj_of_mem hrS, AlgHom.commutes]; rfl
          | @gen i j _ =>
            have hne : (∅ : Finset (Fin n)) ≠ {i, j} := by
              intro h; exact Finset.notMem_empty i (h ▸ Finset.mem_insert_self i {j})
            rw [supportProj_of_mem_of_ne hne (gen_mem_supportSpace i j), counit_gen, map_zero]
          | add _ _ j₁ j₂ => simp only [map_add, j₁, j₂]
          | mul u v ju jv =>
            have hu00 : supportProj K n ∅ u * supportProj K n ∅ v ∈ supportSpace K n ∅ := by
              simpa using mul_mem_supportSpace
                (supportProj_mem_supportSpace ∅ u) (supportProj_mem_supportSpace ∅ v)
            conv_lhs => rw [← sum_supportProj_eq_self u, ← sum_supportProj_eq_self v]
            simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
            rw [Finset.sum_eq_single ∅
              (fun S₁ _ hS₁ ↦ Finset.sum_eq_zero fun S₂ _ ↦ supportProj_of_mem_of_ne
                (fun h ↦ hS₁ (Finset.union_eq_empty.mp h.symm).1)
                (mul_mem_supportSpace (supportProj_mem_supportSpace S₁ u)
                  (supportProj_mem_supportSpace S₂ v)))
              (fun habs ↦ absurd (Finset.mem_univ _) habs),
              Finset.sum_eq_single ∅
              (fun S₂ _ hS₂ ↦ supportProj_of_mem_of_ne
                (fun h ↦ hS₂ (Finset.union_eq_empty.mp h.symm).2)
                (mul_mem_supportSpace (supportProj_mem_supportSpace ∅ u)
                  (supportProj_mem_supportSpace S₂ v)))
              (fun habs ↦ absurd (Finset.mem_univ _) habs),
              supportProj_of_mem hu00, ju, jv, ← map_mul, ← map_mul]
        rw [hemp_deg0 a, hcounit, map_zero]
      rw [h0_emp, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
      refine Finset.sum_eq_zero ?_
      rintro ⟨U, V⟩ hUV
      obtain ⟨rfl, rfl⟩ := Finset.union_eq_empty.mp (Finset.mem_filter.mp hUV).2
      rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, h0_emp,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    · simp_rw [map_add, TensorProduct.map_tmul]
      rw [Finset.sum_add_distrib]
      have hL : ∑ UV ∈ (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
            (fun p ↦ p.1 ∪ p.2 = T),
          supportProj K n UV.1 a ⊗ₜ[K] supportProj K n UV.2 1 =
          supportProj K n T a ⊗ₜ[K] 1 := by
        rw [Finset.sum_eq_single (T, ∅)]
        · rw [supportProj_of_mem one_mem_supportSpace]
        · rintro ⟨U, V⟩ hUV hne
          have hUVT : U ∪ V = T := (Finset.mem_filter.mp hUV).2
          have hVne : V ≠ ∅ := by
            intro hV0; subst hV0; rw [Finset.union_empty] at hUVT; exact hne (Prod.ext hUVT rfl)
          rw [supportProj_of_mem_of_ne hVne one_mem_supportSpace, TensorProduct.tmul_zero]
        · intro habs; simp at habs
      have hR : ∑ UV ∈ (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
            (fun p ↦ p.1 ∪ p.2 = T),
          supportProj K n UV.1 1 ⊗ₜ[K] supportProj K n UV.2 a =
          1 ⊗ₜ[K] supportProj K n T a := by
        rw [Finset.sum_eq_single (∅, T)]
        · rw [supportProj_of_mem one_mem_supportSpace]
        · rintro ⟨U, V⟩ hUV hne
          have hUVT : U ∪ V = T := (Finset.mem_filter.mp hUV).2
          have hUne : U ≠ ∅ := by
            intro hU0; subst hU0; rw [Finset.empty_union] at hUVT; exact hne (Prod.ext rfl hUVT)
          rw [supportProj_of_mem_of_ne hUne one_mem_supportSpace, TensorProduct.zero_tmul]
        · intro habs; simp at habs
      rw [hL, hR]
  · rw [← sum_supportProj_eq_self a]
    have hfin : ∀ s : Finset (Finset (Fin n)),
        IsBraidedPrimitive (∑ T ∈ s, supportProj K n T a) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp [isBraidedPrimitive_zero]
      | insert T s hTs ih => rw [Finset.sum_insert hTs]; exact (h T).add ih
    exact hfin Finset.univ

/-- Every element supported in `T ⊆ Set.range f` lies in the range of `embedOfInjective K f`. -/
theorem supportSpace_subset_range_embedOfInjective {m n : ℕ} (f : Fin m ↪ Fin n)
    {T : Finset (Fin n)} (hT : (T : Set (Fin n)) ⊆ Set.range f)
    {a : FominKirillovAlgebra K n} (ha : a ∈ supportSpace K n T) :
    a ∈ Set.range (embedOfInjective K f) := by
  have hall : ∀ (x : FominKirillovAlgebra K n) (S : Finset (Fin n)),
      (S : Set (Fin n)) ⊆ Set.range f →
      supportProj K n S x ∈ (embedOfInjective K f).range := by
    intro x
    induction x using FominKirillovAlgebra.inductionOn with
    | algebraMap r =>
      intro S _
      have hrS : algebraMap K (FominKirillovAlgebra K n) r ∈ supportSpace K n ∅ := by
        rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r one_mem_supportSpace
      by_cases hS : S = ∅
      · subst hS
        rw [supportProj_of_mem hrS]
        exact ⟨algebraMap K _ r, AlgHom.commutes _ r⟩
      · rw [supportProj_of_mem_of_ne hS hrS]; exact zero_mem _
    | @gen i j _ =>
      intro S hSf
      by_cases hS : S = {i, j}
      · subst hS
        rw [supportProj_of_mem (gen_mem_supportSpace i j)]
        have hi : i ∈ Set.range f := hSf (by simp)
        have hj : j ∈ Set.range f := hSf (by simp)
        obtain ⟨i₀, rfl⟩ := hi
        obtain ⟨j₀, rfl⟩ := hj
        exact ⟨gen i₀ j₀, embedOfInjective_gen f i₀ j₀⟩
      · rw [supportProj_of_mem_of_ne hS (gen_mem_supportSpace i j)]; exact zero_mem _
    | add _ _ ih₁ ih₂ =>
      intro S hSf; rw [map_add]; exact add_mem (ih₁ S hSf) (ih₂ S hSf)
    | mul u v ihu ihv =>
      intro S hSf
      rw [show u * v = (∑ S₁, supportProj K n S₁ u) * (∑ S₂, supportProj K n S₂ v) by
        rw [sum_supportProj_eq_self, sum_supportProj_eq_self]]
      simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
      refine sum_mem fun S₁ _ ↦ sum_mem fun S₂ _ ↦ ?_
      have hmS := mul_mem_supportSpace (supportProj_mem_supportSpace S₁ u)
        (supportProj_mem_supportSpace S₂ v)
      by_cases hS : S = S₁ ∪ S₂
      · subst hS
        rw [supportProj_of_mem hmS]
        exact mul_mem
          (ihu S₁ (Set.Subset.trans (by simp) hSf))
          (ihv S₂ (Set.Subset.trans (by simp) hSf))
      · rw [supportProj_of_mem_of_ne hS hmS]; exact zero_mem _
  rw [← supportProj_of_mem ha]
  exact hall a T hT

end SupportCoproduct

end FominKirillov

end PaperLib
