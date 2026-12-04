module

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.LCD
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic

import PaperLib.NumberTheory.Cyclotomic.Coset
import Mathlib.Algebra.Field.ZMod

/-!
# Defining Sets of Cyclic Codes, Euclidean/Hermitian Hulls, and Frobenius Duals

Algebraic theory of cyclic linear codes via defining sets, Euclidean and Hermitian hulls,
Frobenius automorphisms, and the Galois-dual bridge:

1. **Euclidean/Hermitian hulls, Frobenius automorphisms, and Galois-dual bridge**:
   `CyclicCode.euclideanHull`, `CyclicCode.isEuclideanLCD_iff`, `CyclicCode.wordPow`,
   `CyclicCode.codePow`, `CyclicCode.mapCode`, `CyclicCode.finrank_mapCode`,
   `CyclicCode.hammingMinDist_mapCode`, `CyclicCode.mapCode_euclideanDual`,
   `CyclicCode.hermitianDual`, `CyclicCode.hermitianDual_eq_euclideanDual_mapCode`,
   `CyclicCode.hermitianDual_eq_galoisDual` (bridging to `RingEquiv.galoisDual`),
   `CyclicCode.hermitianHull`, `CyclicCode.IsHermitianLCD`,
   `CyclicCode.hermitianFrobeniusEquiv`, and `CyclicCode.hermitianFrobeniusEnd`.
2. **Defining sets of cyclic codes**: `CyclicCode.definingSet`, `CyclicCode.polyRootSet`,
   `CyclicCode.X_pow_sub_one_eq_prod_roots`, existence of a monic generator divisor
   `CyclicCode.exists_genPoly_dvd_of_isCyclicCode` for every `TauCeti.IsCyclicCode`, Frobenius
   invariance `CyclicCode.mul_card_mem_definingSet`, Euclidean and Hermitian dual defining sets
   `CyclicCode.definingSet_euclideanDual`, `CyclicCode.definingSet_hermitianDual`, and
   `CyclicCode.definingSet_hermitianDual_of_card_eq_sq`, code intersection defining sets
   `CyclicCode.definingSet_inf`, and defining-set LCD criteria
   `CyclicCode.isEuclideanLCD_iff_disjoint_definingSet` and
   `CyclicCode.isHermitianLCD_iff_disjoint_definingSet`.

## Main declarations

* `CyclicCode.euclideanHull`, `CyclicCode.isEuclideanLCD_iff`, `CyclicCode.wordPow`,
  `CyclicCode.codePow`, `CyclicCode.mapCode`, `CyclicCode.finrank_mapCode`,
  `CyclicCode.hammingMinDist_mapCode`, `CyclicCode.mapCode_euclideanDual`,
  `CyclicCode.hermitianDual`, `CyclicCode.hermitianDual_eq_euclideanDual_mapCode`,
  `CyclicCode.hermitianDual_eq_galoisDual`, `CyclicCode.hermitianHull`,
  `CyclicCode.IsHermitianLCD`, `CyclicCode.hermitianFrobeniusEquiv`,
  `CyclicCode.hermitianFrobeniusEnd`, `CyclicCode.finrank_hermitianDual_of_card_eq_sq`.
* `CyclicCode.definingSet`, `CyclicCode.polyRootSet`, `CyclicCode.X_pow_sub_one_eq_prod_roots`,
  `CyclicCode.natDegree_eq_card_polyRootSet`, `CyclicCode.definingSet_cyclicCodeOfGenPoly`,
  `CyclicCode.mem_cyclicCodeOfGenPoly_iff_forall_mem_definingSet`,
  `CyclicCode.natDegree_eq_card_definingSet`,
  `CyclicCode.finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet`,
  `CyclicCode.cyclicCodeOfGenPoly_eq_iff_definingSet_eq`,
  `CyclicCode.exists_genPoly_dvd_of_isCyclicCode`, `CyclicCode.mul_card_mem_definingSet`,
  `CyclicCode.definingSet_euclideanDual`, `CyclicCode.definingSet_hermitianDual`,
  `CyclicCode.definingSet_hermitianDual_of_card_eq_sq`,
  `CyclicCode.definingSet_hermitianDual_of_card_eq_sq_eq_filter`, `CyclicCode.definingSet_inf`,
  `CyclicCode.finrank_inf_cyclicCodeOfGenPoly`,
  `CyclicCode.isEuclideanLCD_iff_disjoint_definingSet`,
  `CyclicCode.isHermitianLCD_iff_disjoint_definingSet`,
  `CyclicCode.isHermitianLCD_iff_disjoint_definingSet_of_card_eq_sq`.
-/

public section

noncomputable section

open Finset Polynomial

namespace CyclicCode

/-! ### Part 1: Euclidean/Hermitian hulls, Frobenius automorphism, and Galois-dual bridge -/

section WordPow

variable {R ι : Type*} [Semiring R]

/-- Coordinatewise `q`-th power of a word `v : ι → R`, sending `i ↦ (v i) ^ q`. -/
def wordPow (q : ℕ) (v : ι → R) : ι → R :=
  fun i ↦ (v i) ^ q

/-- Defining equation for `wordPow`. -/
theorem wordPow_def (q : ℕ) (v : ι → R) :
    wordPow q v = fun i ↦ (v i) ^ q := by rfl

/-- Coordinate evaluation of `wordPow q v`. -/
@[simp, grind =]
theorem wordPow_apply (q : ℕ) (v : ι → R) (i : ι) :
    wordPow q v i = (v i) ^ q := by rfl

/-- At positive exponent `q ≠ 0`, `wordPow q` fixes the zero word. -/
@[simp]
theorem wordPow_zero {q : ℕ} (hq : q ≠ 0) :
    wordPow q (0 : ι → R) = 0 := by
  ext i; simp [zero_pow hq]

/-- Coordinatewise first power is the identity on words. -/
@[simp]
theorem wordPow_one (v : ι → R) :
    wordPow 1 v = v := by
  ext i; simp

/-- Composing `wordPow q₁` and `wordPow q₂` multiplies the exponents. -/
theorem wordPow_comp_wordPow (q₁ q₂ : ℕ) (v : ι → R) :
    wordPow q₂ (wordPow q₁ v) = wordPow (q₁ * q₂) v := by
  ext i; simp [pow_mul]

/-- The set of coordinatewise `q`-th powers of words in `C ⊆ ι → R`. -/
def codePow (q : ℕ) (C : Set (ι → R)) : Set (ι → R) :=
  wordPow q '' C

/-- Defining equation for `codePow`. -/
theorem codePow_def (q : ℕ) (C : Set (ι → R)) :
    codePow q C = wordPow q '' C := by rfl

/-- Membership characterization for `codePow`. -/
@[simp, grind =]
theorem mem_codePow {q : ℕ} {C : Set (ι → R)} {x : ι → R} :
    x ∈ codePow q C ↔ ∃ c ∈ C, wordPow q c = x := by rfl

end WordPow

section MapCode

variable {R ι : Type*} [Semiring R]

/-- Image of a linear code `C : TauCeti.LinearCode R ι` under a ring automorphism
`σ : R ≃+* R` applied coordinatewise. -/
def mapCode (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) : TauCeti.LinearCode R ι where
  carrier := (fun v i ↦ σ (v i)) '' (C : Set (ι → R))
  zero_mem' := ⟨0, C.zero_mem, funext fun _ ↦ map_zero σ⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, C.add_mem hu hv, funext fun i ↦ map_add σ (u i) (v i)⟩
  smul_mem' := by
    rintro a _ ⟨v, hv, rfl⟩
    refine ⟨σ.symm a • v, C.smul_mem (σ.symm a) hv, funext fun i ↦ ?_⟩
    simp

/-- Defining carrier equation for `mapCode`. -/
theorem mapCode_def (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    (mapCode σ C).carrier = (fun v i ↦ σ (v i)) '' (C : Set (ι → R)) := by rfl

/-- Underlying set of `mapCode σ C`. -/
theorem coe_mapCode (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    (mapCode σ C : Set (ι → R)) = (fun v i ↦ σ (v i)) '' (C : Set (ι → R)) := by rfl

/-- Existential membership characterization for `mapCode σ C`. -/
theorem mem_mapCode_iff_exists {σ : R ≃+* R} {C : TauCeti.LinearCode R ι} {x : ι → R} :
    x ∈ mapCode σ C ↔ ∃ c ∈ C, (fun i ↦ σ (c i)) = x := by rfl

/-- A word `x` belongs to `mapCode σ C` if and only if its coordinatewise `σ.symm`-image
belongs to `C`. -/
@[simp, grind =]
theorem mem_mapCode {σ : R ≃+* R} {C : TauCeti.LinearCode R ι} {x : ι → R} :
    x ∈ mapCode σ C ↔ (fun i ↦ σ.symm (x i)) ∈ C := by
  rw [mem_mapCode_iff_exists]
  refine ⟨fun ⟨c, hc, hcx⟩ ↦ ?_,
    fun hx ↦ ⟨fun i ↦ σ.symm (x i), hx, funext fun i ↦ σ.apply_symm_apply (x i)⟩⟩
  have hfun : (fun i ↦ σ.symm (x i)) = c := funext fun i ↦ by
    rw [← congrFun hcx i, σ.symm_apply_apply]
  rwa [hfun]

/-- When `∀ x : R, σ x = x ^ q`, the underlying carrier of `mapCode σ C` equals `codePow q C`. -/
theorem coe_mapCode_eq_codePow {σ : R ≃+* R} {q : ℕ} (hσ : ∀ x : R, σ x = x ^ q)
    (C : TauCeti.LinearCode R ι) :
    (mapCode σ C : Set (ι → R)) = codePow q (C : Set (ι → R)) := by
  have hfun : (fun (v : ι → R) (i : ι) ↦ σ (v i)) = wordPow q := by
    ext v i; exact hσ (v i)
  rw [coe_mapCode, codePow_def, hfun]

/-- Applying `mapCode σ.symm` after `mapCode σ` recovers `C`. -/
@[simp]
theorem mapCode_symm_mapCode (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    mapCode σ.symm (mapCode σ C) = C := by ext x; simp

/-- Applying `mapCode σ` after `mapCode σ.symm` recovers `C`. -/
@[simp]
theorem mapCode_mapCode_symm (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    mapCode σ (mapCode σ.symm C) = C := by ext x; simp

/-- For an involutive ring automorphism `σ`, `mapCode σ` is an involution on linear codes. -/
theorem mapCode_mapCode_of_involutive {σ : R ≃+* R} (hinv : Function.Involutive σ)
    (C : TauCeti.LinearCode R ι) :
    mapCode σ (mapCode σ C) = C := by
  have hsymm : σ.symm = σ := DFunLike.coe_injective (hinv.leftInverse_iff.mp σ.left_inv)
  simpa only [hsymm] using mapCode_symm_mapCode σ C

/-- `mapCode σ` distributes over submodule intersection `⊓`. -/
@[simp]
theorem mapCode_inf (σ : R ≃+* R) (C₁ C₂ : TauCeti.LinearCode R ι) :
    mapCode σ (C₁ ⊓ C₂) = mapCode σ C₁ ⊓ mapCode σ C₂ := by ext x; simp

end MapCode

section MapCodeDualAndDist

/-- `mapCode σ` commutes with `Submodule.euclideanDual`. -/
theorem mapCode_euclideanDual {R ι : Type*} [CommSemiring R] [Fintype ι] (σ : R ≃+* R)
    (C : TauCeti.LinearCode R ι) :
    mapCode σ (Submodule.euclideanDual C) = Submodule.euclideanDual (mapCode σ C) := by
  ext y
  rw [mem_mapCode, Submodule.mem_euclideanDual, Submodule.mem_euclideanDual]
  refine ⟨fun hy x hx ↦ ?_, fun hy c hc ↦ ?_⟩
  · have h0 := hy _ (mem_mapCode.mp hx)
    have hmap : σ ((fun i ↦ σ.symm (x i)) ⬝ᵥ (fun i ↦ σ.symm (y i))) = x ⬝ᵥ y := by
      simp [dotProduct]
    rw [← hmap, h0, map_zero]
  · have h0 := hy _ (mem_mapCode_iff_exists.mpr ⟨c, hc, rfl⟩)
    have hmap : σ.symm ((fun i ↦ σ (c i)) ⬝ᵥ y) = c ⬝ᵥ (fun i ↦ σ.symm (y i)) := by
      simp [dotProduct]
    rw [← hmap, h0, map_zero]

/-- `mapCode σ` preserves the dimension (`Module.finrank`) of any linear code over a field. -/
theorem finrank_mapCode {F ι : Type*} [Field F] (σ : F ≃+* F) (C : TauCeti.LinearCode F ι) :
    Module.finrank F (mapCode σ C) = Module.finrank F C := by
  let e : C ≃+ mapCode σ C :=
    { toFun := fun x ↦ ⟨fun i ↦ σ (x.1 i), mem_mapCode_iff_exists.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨fun i ↦ σ.symm (y.1 i), mem_mapCode.mp y.2⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ σ.symm_apply_apply (x.1 i))
      right_inv := fun y ↦ Subtype.ext (funext fun i ↦ σ.apply_symm_apply (y.1 i))
      map_add' := fun x y ↦ Subtype.ext (funext fun i ↦ map_add σ (x.1 i) (y.1 i)) }
  exact (congrArg Cardinal.toNat
    (rank_eq_of_equiv_equiv σ e σ.bijective fun r x ↦
      Subtype.ext (funext fun i ↦ map_mul σ r (x.1 i)))).symm

/-- `mapCode σ` preserves the minimum Hamming distance of a linear code. -/
theorem hammingMinDist_mapCode {R ι : Type*} [Semiring R] [DecidableEq R] [Fintype ι]
    (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    Set.hammingMinDist (mapCode σ C : Set (ι → R)) = Set.hammingMinDist (C : Set (ι → R)) := by
  rw [coe_mapCode]
  exact Set.hammingMinDist_image (fun v i ↦ σ (v i)) fun x _ y _ _ ↦ by
    simp [hammingDist, σ.injective.eq_iff]

end MapCodeDualAndDist

section DualsAndHulls

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- The **Euclidean hull** of a linear code `C ≤ ι → R`, defined as
`Submodule.euclideanDual C ⊓ C`. -/
def euclideanHull (C : TauCeti.LinearCode R ι) : TauCeti.LinearCode R ι :=
  Submodule.euclideanDual C ⊓ C

/-- Defining equation for `euclideanHull`. -/
theorem euclideanHull_def (C : TauCeti.LinearCode R ι) :
    euclideanHull C = Submodule.euclideanDual C ⊓ C := by rfl

/-- Membership in `euclideanHull C` means belonging both to `Submodule.euclideanDual C` and `C`. -/
@[simp, grind =]
theorem mem_euclideanHull {C : TauCeti.LinearCode R ι} {x : ι → R} :
    x ∈ euclideanHull C ↔ x ∈ Submodule.euclideanDual C ∧ x ∈ C :=
  Submodule.mem_inf

/-- A linear code `C` has trivial Euclidean hull (`euclideanHull C = ⊥`) if and only if `C` is
linear complementary dual (`C.IsLCD`). -/
theorem isEuclideanLCD_iff (C : TauCeti.LinearCode R ι) :
    euclideanHull C = ⊥ ↔ C.IsLCD := by
  rw [euclideanHull_def, inf_comm, Submodule.isLCD_iff_inf_eq_bot]

/-- The **Hermitian dual** of a linear code `C ≤ ι → R` with respect to exponent `q`, consisting
of all vectors `x` such that `x ⬝ᵥ wordPow q c = 0` for all `c ∈ C`. -/
def hermitianDual (q : ℕ) (C : TauCeti.LinearCode R ι) : TauCeti.LinearCode R ι where
  carrier := {x : ι → R | ∀ c ∈ C, x ⬝ᵥ wordPow q c = 0}
  zero_mem' := fun c _ ↦ zero_dotProduct (wordPow q c)
  add_mem' := fun hx hy c hc ↦ by rw [add_dotProduct, hx c hc, hy c hc, add_zero]
  smul_mem' := fun a x hx c hc ↦ by rw [smul_dotProduct, hx c hc, smul_zero]

/-- Defining carrier equation for `hermitianDual`. -/
theorem hermitianDual_def (q : ℕ) (C : TauCeti.LinearCode R ι) :
    (hermitianDual q C).carrier = {x : ι → R | ∀ c ∈ C, x ⬝ᵥ wordPow q c = 0} := by rfl

/-- Membership characterization for `hermitianDual q C`. -/
@[simp, grind =]
theorem mem_hermitianDual {q : ℕ} {C : TauCeti.LinearCode R ι} {x : ι → R} :
    x ∈ hermitianDual q C ↔ ∀ c ∈ C, x ⬝ᵥ wordPow q c = 0 := by rfl

/-- When `σ : R ≃+* R` satisfies `∀ x : R, σ x = x ^ q`, the Hermitian dual `hermitianDual q C`
equals the Euclidean dual of `mapCode σ C`. -/
theorem hermitianDual_eq_euclideanDual_mapCode {σ : R ≃+* R} {q : ℕ}
    (hσ : ∀ x : R, σ x = x ^ q) (C : TauCeti.LinearCode R ι) :
    hermitianDual q C = Submodule.euclideanDual (mapCode σ C) := by
  ext x
  rw [mem_hermitianDual, Submodule.mem_euclideanDual]
  refine ⟨fun hx y hy ↦ ?_, fun hx c hc ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := mem_mapCode_iff_exists.mp hy
    rw [dotProduct_comm]
    convert hx c hc using 2
    ext i; exact hσ (c i)
  · rw [dotProduct_comm]
    exact hx (wordPow q c) (mem_mapCode_iff_exists.mpr ⟨c, hc, funext fun i ↦ hσ (c i)⟩)

/-- When `σ : R ≃+* R` is involutive and satisfies `∀ x : R, σ x = x ^ q`, `hermitianDual q C`
coincides with `RingEquiv.galoisDual σ C`. -/
theorem hermitianDual_eq_galoisDual {σ : R ≃+* R} {q : ℕ}
    (hσ : ∀ x : R, σ x = x ^ q) (hinv : Function.Involutive σ)
    (C : TauCeti.LinearCode R ι) :
    hermitianDual q C = RingEquiv.galoisDual σ C := by
  ext x
  rw [mem_hermitianDual, RingEquiv.mem_galoisDual]
  refine forall₂_congr fun c _ ↦ ?_
  rw [dotProduct, ← map_eq_zero_iff σ σ.injective, map_sum]
  refine Eq.to_iff (congrArg (· = 0) (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [wordPow_apply, ← hσ (c i), map_mul, hinv (c i), mul_comm]

/-- The **Hermitian hull** `hermitianDual q C ⊓ C` of a linear code. -/
def hermitianHull (q : ℕ) (C : TauCeti.LinearCode R ι) : TauCeti.LinearCode R ι :=
  hermitianDual q C ⊓ C

/-- Defining equation for `hermitianHull`. -/
theorem hermitianHull_def (q : ℕ) (C : TauCeti.LinearCode R ι) :
    hermitianHull q C = hermitianDual q C ⊓ C := by rfl

/-- Membership characterization for `hermitianHull q C`. -/
@[simp, grind =]
theorem mem_hermitianHull {q : ℕ} {C : TauCeti.LinearCode R ι} {x : ι → R} :
    x ∈ hermitianHull q C ↔ x ∈ hermitianDual q C ∧ x ∈ C :=
  Submodule.mem_inf

/-- A linear code `C` is **Hermitian LCD** with respect to `q` if it is disjoint from its
Hermitian dual `hermitianDual q C`. -/
def IsHermitianLCD (q : ℕ) (C : TauCeti.LinearCode R ι) : Prop :=
  Disjoint C (hermitianDual q C)

/-- Defining equation for `IsHermitianLCD`. -/
theorem isHermitianLCD_def (q : ℕ) (C : TauCeti.LinearCode R ι) :
    IsHermitianLCD q C ↔ Disjoint C (hermitianDual q C) := by rfl

/-- A linear code is Hermitian LCD if and only if `C ⊓ hermitianDual q C = ⊥`. -/
theorem isHermitianLCD_iff_inf_eq_bot {q : ℕ} {C : TauCeti.LinearCode R ι} :
    IsHermitianLCD q C ↔ C ⊓ hermitianDual q C = ⊥ :=
  disjoint_iff

/-- `hermitianHull q C = ⊥` if and only if `IsHermitianLCD q C`. -/
theorem isHermitianLCD_iff {q : ℕ} {C : TauCeti.LinearCode R ι} :
    hermitianHull q C = ⊥ ↔ IsHermitianLCD q C := by
  rw [hermitianHull_def, inf_comm, isHermitianLCD_iff_inf_eq_bot]

end DualsAndHulls

section FieldGaloisBridge

variable {F ι : Type*} [Field F] [Fintype ι]

/-- When `σ : F ≃+* F` is involutive and satisfies `∀ x : F, σ x = x ^ q`, the dimension of
`hermitianDual q C` is `Fintype.card ι - Module.finrank F C`. -/
theorem finrank_hermitianDual {σ : F ≃+* F} {q : ℕ} (hσ : ∀ x : F, σ x = x ^ q)
    (hinv : Function.Involutive σ) (C : TauCeti.LinearCode F ι) :
    Module.finrank F (hermitianDual q C) = Fintype.card ι - Module.finrank F C := by
  rw [hermitianDual_eq_galoisDual hσ hinv C]
  have hsum := RingEquiv.finrank_add_finrank_galoisDual σ C
  omega

/-- Taking the Hermitian dual twice recovers `C` when `σ : F ≃+* F` is an involutive `q`-th
power automorphism. -/
theorem hermitianDual_hermitianDual {σ : F ≃+* F} {q : ℕ}
    (hσ : ∀ x : F, σ x = x ^ q) (hinv : Function.Involutive σ)
    (C : TauCeti.LinearCode F ι) :
    hermitianDual q (hermitianDual q C) = C := by
  rw [hermitianDual_eq_galoisDual hσ hinv, hermitianDual_eq_galoisDual hσ hinv,
    RingEquiv.galoisDual_galoisDual σ hinv C]

/-- Over a field with an involutive `q`-th power automorphism, a code is Hermitian LCD if and
only if it and its Hermitian dual span the ambient space. -/
theorem isHermitianLCD_iff_sup_eq_top {σ : F ≃+* F} {q : ℕ}
    (hσ : ∀ x : F, σ x = x ^ q) (hinv : Function.Involutive σ)
    {C : TauCeti.LinearCode F ι} :
    IsHermitianLCD q C ↔ C ⊔ hermitianDual q C = ⊤ := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq C (hermitianDual q C)
  have hdual : Module.finrank F C + Module.finrank F (hermitianDual q C) = Fintype.card ι := by
    rw [hermitianDual_eq_galoisDual hσ hinv C]
    exact RingEquiv.finrank_add_finrank_galoisDual σ C
  rw [isHermitianLCD_iff_inf_eq_bot]
  refine ⟨fun hinf ↦ ?_, fun hsup ↦ ?_⟩
  · rw [hinf, finrank_bot, add_zero] at hsum
    exact Submodule.eq_top_of_finrank_eq
      ((hsum.trans hdual).trans (Module.finrank_fintype_fun_eq_card F).symm)
  · rw [hsup, finrank_top, Module.finrank_fintype_fun_eq_card] at hsum
    exact Submodule.finrank_eq_zero.mp (by omega)

/-- Over a field with an involutive `q`-th power automorphism, a code is Hermitian LCD if and
only if it and its Hermitian dual are lattice complements in the submodule lattice. -/
theorem isHermitianLCD_iff_isCompl {σ : F ≃+* F} {q : ℕ}
    (hσ : ∀ x : F, σ x = x ^ q) (hinv : Function.Involutive σ)
    {C : TauCeti.LinearCode F ι} :
    IsHermitianLCD q C ↔ IsCompl C (hermitianDual q C) := by
  rw [isCompl_iff, codisjoint_iff, ← isHermitianLCD_def,
    ← isHermitianLCD_iff_sup_eq_top hσ hinv, and_self]

/-- Over a field with an involutive `q`-th power automorphism, `hermitianDual q C` is Hermitian
LCD if and only if `C` is Hermitian LCD. -/
theorem isHermitianLCD_hermitianDual_iff {σ : F ≃+* F} {q : ℕ}
    (hσ : ∀ x : F, σ x = x ^ q) (hinv : Function.Involutive σ)
    {C : TauCeti.LinearCode F ι} :
    IsHermitianLCD q (hermitianDual q C) ↔ IsHermitianLCD q C := by
  rw [isHermitianLCD_def, isHermitianLCD_def, hermitianDual_hermitianDual hσ hinv, disjoint_comm]

end FieldGaloisBridge

section FiniteFieldFrobenius

private lemma add_pow_of_dvd_card {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {q : ℕ} (hq : q ∣ Fintype.card F) (x y : E) :
    (x + y) ^ q = x ^ q + y ^ q := by
  set p := ringChar F
  have hp : Nat.Prime p := CharP.char_is_prime F p
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : CharP E p := (RingHom.charP_iff_charP (algebraMap F E) p).mp (ringChar.of_eq rfl)
  obtain ⟨m, _, hm⟩ := FiniteField.card F p
  rw [hm] at hq
  obtain ⟨r, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hq
  exact add_pow_char_pow x y p r

/-- For a finite field `F` of cardinality `q ^ 2`, `x ↦ x ^ q` is an involutive ring automorphism
of `F`. -/
def hermitianFrobeniusEquiv {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) : F ≃+* F :=
  have hdvd : q ∣ Fintype.card F := ⟨q, by rw [hF, sq]⟩
  have hinv : ∀ x : F, (x ^ q) ^ q = x := fun x ↦ by
    rw [← pow_mul, ← sq, ← hF, FiniteField.pow_card]
  { toFun := fun x ↦ x ^ q
    invFun := fun x ↦ x ^ q
    left_inv := hinv
    right_inv := hinv
    map_mul' := fun x y ↦ mul_pow x y q
    map_add' := fun x y ↦ add_pow_of_dvd_card (F := F) hdvd x y }

/-- Applying `hermitianFrobeniusEquiv hF` raises an element of `F` to the `q`-th power. -/
@[simp, grind =]
theorem hermitianFrobeniusEquiv_apply {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (x : F) :
    hermitianFrobeniusEquiv hF x = x ^ q := by rfl

/-- `hermitianFrobeniusEquiv hF` is involutive on `F`. -/
theorem involutive_hermitianFrobeniusEquiv {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) :
    Function.Involutive (hermitianFrobeniusEquiv hF) :=
  (hermitianFrobeniusEquiv hF).left_inv

/-- For a finite field `F` of cardinality `q ^ 2` and any field extension `E` over `F`,
`x ↦ x ^ q` is a ring endomorphism of `E` extending `hermitianFrobeniusEquiv hF`. -/
def hermitianFrobeniusEnd {F : Type*} [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
    {q : ℕ} (hF : Fintype.card F = q ^ 2) : E →+* E :=
  have hq0 : q ≠ 0 := fun h0 ↦ Fintype.card_ne_zero (by rw [hF, h0, zero_pow two_ne_zero])
  have hdvd : q ∣ Fintype.card F := ⟨q, by rw [hF, sq]⟩
  { toFun := fun x ↦ x ^ q
    map_one' := one_pow q
    map_mul' := fun x y ↦ mul_pow x y q
    map_zero' := zero_pow hq0
    map_add' := fun x y ↦ add_pow_of_dvd_card (F := F) hdvd x y }

/-- Applying `hermitianFrobeniusEnd E hF` raises an element of `E` to the `q`-th power. -/
@[simp, grind =]
theorem hermitianFrobeniusEnd_apply {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {q : ℕ} (hF : Fintype.card F = q ^ 2) (x : E) :
    hermitianFrobeniusEnd E hF x = x ^ q := by rfl

/-- `hermitianFrobeniusEnd E hF` commutes with `algebraMap F E` and
`hermitianFrobeniusEquiv hF`. -/
theorem hermitianFrobeniusEnd_algebraMap {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {q : ℕ} (hF : Fintype.card F = q ^ 2) (a : F) :
    hermitianFrobeniusEnd E hF (algebraMap F E a) =
      algebraMap F E (hermitianFrobeniusEquiv hF a) :=
  (map_pow (algebraMap F E) a q).symm

/-- Over a finite field `F` of cardinality `q ^ 2`, the dimension of `hermitianDual q C` is
`Fintype.card ι - Module.finrank F C`. -/
theorem finrank_hermitianDual_of_card_eq_sq {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    {q : ℕ} (hF : Fintype.card F = q ^ 2) (C : TauCeti.LinearCode F ι) :
    Module.finrank F (hermitianDual q C) = Fintype.card ι - Module.finrank F C :=
  finrank_hermitianDual (hermitianFrobeniusEquiv_apply hF)
    (involutive_hermitianFrobeniusEquiv hF) C

end FiniteFieldFrobenius

/-! ### Part 2: Defining sets of cyclic codes, duals, intersections, and LCD criteria -/

section DefiningSets

variable {F E : Type*}

/-- The **defining set** of `C : TauCeti.LinearCode F (Fin n)` with respect to `β : E`,
consisting of all `i : ZMod n` such that `β ^ i.val` is a root of `TauCeti.codewordToPoly c`
for every `c ∈ C`. -/
def definingSet [CommSemiring F] [Semiring E] [Algebra F E] {n : ℕ} [NeZero n]
    (β : E) (C : TauCeti.LinearCode F (Fin n)) : Finset (ZMod n) :=
  let _ := Classical.decPred fun i : ZMod n ↦
    ∀ c ∈ C, Polynomial.aeval (β ^ i.val) (TauCeti.codewordToPoly c) = 0
  Finset.univ.filter fun i : ZMod n ↦
    ∀ c ∈ C, Polynomial.aeval (β ^ i.val) (TauCeti.codewordToPoly c) = 0

/-- Defining equation for `definingSet`. -/
theorem definingSet_def [CommSemiring F] [Semiring E] [Algebra F E] {n : ℕ} [NeZero n]
    (β : E) (C : TauCeti.LinearCode F (Fin n)) :
    definingSet β C =
      let _ := Classical.decPred fun i : ZMod n ↦
        ∀ c ∈ C, Polynomial.aeval (β ^ i.val) (TauCeti.codewordToPoly c) = 0
      Finset.univ.filter fun i : ZMod n ↦
        ∀ c ∈ C, Polynomial.aeval (β ^ i.val) (TauCeti.codewordToPoly c) = 0 := by rfl

/-- Membership characterization for `definingSet β C`. -/
@[simp, grind =]
theorem mem_definingSet [CommSemiring F] [Semiring E] [Algebra F E] {n : ℕ} [NeZero n]
    {β : E} {C : TauCeti.LinearCode F (Fin n)} {i : ZMod n} :
    i ∈ definingSet β C ↔
      ∀ c ∈ C, Polynomial.aeval (β ^ i.val) (TauCeti.codewordToPoly c) = 0 := by
  simp [definingSet_def]

/-- The set of exponents `i : ZMod n` such that `β ^ i.val` is a root of `g : F[X]`. -/
def polyRootSet [CommSemiring F] [Semiring E] [Algebra F E]
    (β : E) (n : ℕ) [NeZero n] (g : F[X]) : Finset (ZMod n) :=
  let _ := Classical.decPred fun i : ZMod n ↦ Polynomial.aeval (β ^ i.val) g = 0
  Finset.univ.filter fun i : ZMod n ↦ Polynomial.aeval (β ^ i.val) g = 0

/-- Defining equation for `polyRootSet`. -/
theorem polyRootSet_def [CommSemiring F] [Semiring E] [Algebra F E]
    (β : E) (n : ℕ) [NeZero n] (g : F[X]) :
    polyRootSet β n g =
      let _ := Classical.decPred fun i : ZMod n ↦ Polynomial.aeval (β ^ i.val) g = 0
      Finset.univ.filter fun i : ZMod n ↦ Polynomial.aeval (β ^ i.val) g = 0 := by rfl

/-- Membership characterization for `polyRootSet β n g`. -/
@[simp, grind =]
theorem mem_polyRootSet [CommSemiring F] [Semiring E] [Algebra F E] {n : ℕ} [NeZero n]
    {β : E} {g : F[X]} {i : ZMod n} :
    i ∈ polyRootSet β n g ↔ Polynomial.aeval (β ^ i.val) g = 0 := by
  simp [polyRootSet_def]

private lemma pow_natCast_val {E : Type*} [CommMonoid E] {n : ℕ} {β : E} (hβ : β ^ n = 1)
    (k : ℕ) : β ^ ((k : ZMod n).val) = β ^ k := by
  cases n with
  | zero => simp
  | succ m =>
    rw [ZMod.val_natCast]
    conv_rhs => rw [← Nat.div_add_mod k (m + 1)]
    rw [pow_add, pow_mul, hβ, one_pow, one_mul]

private lemma pow_add_val {E : Type*} [CommMonoid E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) (i j : ZMod n) :
    β ^ (i + j).val = β ^ i.val * β ^ j.val := by
  have hcast : ((i.val + j.val : ℕ) : ZMod n) = i + j := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hcast, pow_natCast_val hβ.pow_eq_one, pow_add]

private lemma pow_neg_val {E : Type*} [Field E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) (i : ZMod n) :
    β ^ (-i).val = (β ^ i.val)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_add_val hβ, neg_add_cancel, ZMod.val_zero, pow_zero]

private lemma eval_pow_val_X_pow_sub_one {E : Type*} [CommRing E] {n : ℕ} {β : E}
    (hβ : IsPrimitiveRoot β n) (i : ZMod n) :
    (X ^ n - 1 : E[X]).eval (β ^ i.val) = 0 := by
  rw [eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm, pow_mul, hβ.pow_eq_one,
    one_pow, sub_self]

private lemma eval_prod_X_sub_C_pow_val {E : Type*} [CommRing E] {n : ℕ} (β : E)
    (S : Finset (ZMod n)) (x : E) :
    (∏ i ∈ S, (X - C (β ^ i.val) : E[X])).eval x = ∏ i ∈ S, (x - β ^ i.val) := by
  rw [eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

private lemma prod_X_sub_C_pow_val_dvd_iff {E : Type*} [Field E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) (S : Finset (ZMod n)) (Q : E[X]) :
    (∏ i ∈ S, (X - C (β ^ i.val) : E[X])) ∣ Q ↔ ∀ i ∈ S, Q.eval (β ^ i.val) = 0 := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨R, rfl⟩ i hi
    rw [eval_mul, eval_prod_X_sub_C_pow_val,
      Finset.prod_eq_zero hi (sub_self (β ^ i.val)), zero_mul]
  · induction S using Finset.induction_on generalizing Q with
    | empty => intro _; rw [Finset.prod_empty]; exact one_dvd Q
    | insert a s ha ih =>
      intro hroots
      obtain ⟨R, hR⟩ := ih Q fun i hi ↦ hroots i (Finset.mem_insert_of_mem hi)
      have ha_root : Q.eval (β ^ a.val) = 0 := hroots a (Finset.mem_insert_self a s)
      rw [hR, eval_mul, eval_prod_X_sub_C_pow_val] at ha_root
      have hprod_ne : (∏ i ∈ s, (β ^ a.val - β ^ i.val)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i hi ↦
          sub_ne_zero.mpr fun heq ↦ ha (ZMod.pow_val_injective hβ heq ▸ hi)
      obtain ⟨T, hT⟩ := Polynomial.dvd_iff_isRoot.mpr
        ((mul_eq_zero.mp ha_root).resolve_left hprod_ne)
      exact ⟨T, by rw [Finset.prod_insert ha, hR, hT]; ring⟩

/-- Over a field `E` containing a primitive `n`-th root of unity `β` (`n ≠ 0`), `X ^ n - 1`
factors into linear factors as `∏ i : ZMod n, (X - C (β ^ i.val))`. -/
theorem X_pow_sub_one_eq_prod_roots {E : Type*} [Field E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) :
    (X ^ n - 1 : E[X]) = ∏ i : ZMod n, (X - C (β ^ i.val)) := by
  set P : E[X] := ∏ i : ZMod n, (X - C (β ^ i.val))
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (β ^ i.val)
  have hP_deg : P.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (β ^ i.val)];
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, ZMod.card,
        smul_eq_mul, mul_one]
  have hXn_monic : (X ^ n - 1 : E[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : E) (NeZero.ne n)
  have hXn_deg : (X ^ n - 1 : E[X]).natDegree = n := by rw [← C_1, natDegree_X_pow_sub_C]
  obtain ⟨R, hR⟩ := (prod_X_sub_C_pow_val_dvd_iff hβ Finset.univ (X ^ n - 1)).mpr
    fun i _ ↦ eval_pow_val_X_pow_sub_one hβ i
  have hR0 : R ≠ 0 := fun h ↦ hXn_monic.ne_zero (by simp [hR, h])
  have hR_deg : R.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hR
    rw [hXn_deg, natDegree_mul hP_monic.ne_zero hR0, hP_deg] at hdeg
    omega
  have hR_monic : R.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hR
    rw [hXn_monic.leadingCoeff, leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  rw [hR, Polynomial.eq_one_of_monic_natDegree_zero hR_monic hR_deg, mul_one]

private lemma natDegree_eq_card_polyRootSet_and_dvd [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]} (hg : g ∣ X ^ n - 1) :
    g.natDegree = (polyRootSet β n g).card ∧
      (g.map (algebraMap F E)) ∣ ∏ i ∈ polyRootSet β n g, (X - C (β ^ i.val)) := by
  classical
  obtain ⟨h, hh⟩ := hg
  have hg_dvd : g ∣ X ^ n - 1 := ⟨h, hh⟩
  have hh_dvd : h ∣ X ^ n - 1 := ⟨g, by rw [hh, mul_comm]⟩
  have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg_dvd
  have hh0 : h ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hh_dvd
  have hsum_deg : g.natDegree + h.natDegree = n := by
    have h1 := congrArg Polynomial.natDegree hh
    rw [← C_1, natDegree_X_pow_sub_C, natDegree_mul hg0 hh0] at h1
    exact h1.symm
  set Z := polyRootSet β n g
  set P₁ : E[X] := ∏ i ∈ Z, (X - C (β ^ i.val))
  set P₂ : E[X] := ∏ i ∈ Finset.univ \ Z, (X - C (β ^ i.val))
  have hP₁_monic : P₁.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
  have hP₁_deg : P₁.natDegree = Z.card := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _];
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hP₂_deg : P₂.natDegree = (Finset.univ \ Z).card := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _];
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hP₁_dvd : P₁ ∣ g.map (algebraMap F E) := by
    rw [prod_X_sub_C_pow_val_dvd_iff hβ]
    intro i hi
    rw [eval_map, ← aeval_def]
    exact mem_polyRootSet.mp hi
  have hP₂_dvd : P₂ ∣ h.map (algebraMap F E) := by
    rw [prod_X_sub_C_pow_val_dvd_iff hβ]
    intro i hi
    rw [Finset.mem_sdiff, mem_polyRootSet] at hi
    rw [eval_map, ← aeval_def]
    have hprod_eval : aeval (β ^ i.val) g * aeval (β ^ i.val) h = 0 := by
      rw [← map_mul, ← hh]
      simpa only [aeval_def, ← eval_map, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one] using eval_pow_val_X_pow_sub_one hβ i
    exact (mul_eq_zero.mp hprod_eval).resolve_left hi.2
  have hgE0 : g.map (algebraMap F E) ≠ 0 := Polynomial.map_ne_zero hg0
  have hhE0 : h.map (algebraMap F E) ≠ 0 := Polynomial.map_ne_zero hh0
  have hle₁ : Z.card ≤ g.natDegree := by
    rw [← hP₁_deg, ← natDegree_map (algebraMap F E)]
    exact Polynomial.natDegree_le_of_dvd hP₁_dvd hgE0
  have hle₂ : (Finset.univ \ Z).card ≤ h.natDegree := by
    rw [← hP₂_deg, ← natDegree_map (algebraMap F E)]
    exact Polynomial.natDegree_le_of_dvd hP₂_dvd hhE0
  have hcard_sum : Z.card + (Finset.univ \ Z).card = n := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z),
      Finset.card_univ, ZMod.card n]
  have hdeg_eq : g.natDegree = Z.card := by omega
  refine ⟨hdeg_eq, ?_⟩
  obtain ⟨R, hR⟩ := hP₁_dvd
  have hR0 : R ≠ 0 := fun h ↦ hgE0 (by simp [hR, h])
  have hR_deg : R.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hR
    rw [natDegree_map, natDegree_mul hP₁_monic.ne_zero hR0, hP₁_deg, hdeg_eq] at hdeg
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg] at hR hR0
  have hc0 : R.coeff 0 ≠ 0 := fun h ↦ hR0 (by rw [h, map_zero])
  exact ⟨C (R.coeff 0)⁻¹, by rw [hR, mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, mul_one]⟩

/-- For `g : F[X]` dividing `X ^ n - 1` and `hβ : IsPrimitiveRoot β n`, `g.natDegree` equals
the cardinality of `polyRootSet β n g`. -/
theorem natDegree_eq_card_polyRootSet [Field F] [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]} (hg : g ∣ X ^ n - 1) :
    g.natDegree = (polyRootSet β n g).card :=
  (natDegree_eq_card_polyRootSet_and_dvd hβ hg).1

private lemma dvd_iff_forall_mem_polyRootSet_aeval_eq_zero [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]} (hg : g ∣ X ^ n - 1)
    (f : F[X]) :
    g ∣ f ↔ ∀ i ∈ polyRootSet β n g, aeval (β ^ i.val) f = 0 := by
  refine ⟨fun ⟨q, hq⟩ i hi ↦ by rw [hq, map_mul, mem_polyRootSet.mp hi, zero_mul], fun hroots ↦ ?_⟩
  rw [← Polynomial.map_dvd_map' (algebraMap F E)]
  have hP_dvd : (∏ i ∈ polyRootSet β n g, (X - C (β ^ i.val) : E[X])) ∣
      f.map (algebraMap F E) := by
    rw [prod_X_sub_C_pow_val_dvd_iff hβ]
    intro i hi
    rw [eval_map, ← aeval_def]
    exact hroots i hi
  exact dvd_trans (natDegree_eq_card_polyRootSet_and_dvd hβ hg).2 hP_dvd

/-- For `g : F[X]` dividing `X ^ n - 1` and `hβ : IsPrimitiveRoot β n`, the defining set of
`TauCeti.cyclicCodeOfGenPoly n g` equals `polyRootSet β n g`. -/
theorem definingSet_cyclicCodeOfGenPoly [Field F] [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]} (hg : g ∣ X ^ n - 1) :
    definingSet β (TauCeti.cyclicCodeOfGenPoly n g) = polyRootSet β n g := by
  ext i
  rw [mem_definingSet, mem_polyRootSet]
  refine ⟨fun hi ↦ ?_, fun hi c hc ↦ ?_⟩
  · rcases lt_or_eq_of_le (TauCeti.natDegree_le_of_dvd_X_pow_sub_one hg) with hlt | heq
    · have hmem : TauCeti.polyToCodeword n g ∈ TauCeti.cyclicCodeOfGenPoly n g := by
        rw [TauCeti.mem_cyclicCodeOfGenPoly,
          TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hlt]
      simpa only [TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hlt] using hi _ hmem
    · obtain ⟨q, hq⟩ := hg
      have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨q, hq⟩
      have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := by
        simpa only [C_1] using (monic_X_pow_sub_C (1 : F) (NeZero.ne n)).ne_zero
      have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hXn0)
      have hq_deg : q.natDegree = 0 := by
        have hdeg := congrArg Polynomial.natDegree hq
        rw [← C_1, natDegree_X_pow_sub_C, natDegree_mul hg0 hq0, heq] at hdeg
        omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg] at hq hq0
      have hc0 : q.coeff 0 ≠ 0 := fun h ↦ hq0 (by rw [h, map_zero])
      have hval : aeval (β ^ i.val) g * algebraMap F E (q.coeff 0) = 0 := by
        rw [← aeval_C, ← map_mul, ← hq]
        simpa only [aeval_def, ← eval_map, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one] using eval_pow_val_X_pow_sub_one hβ i
      exact (mul_eq_zero.mp hval).resolve_right ((map_ne_zero (algebraMap F E)).mpr hc0)
  · obtain ⟨q, hq⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hc
    rw [hq, map_mul, hi, zero_mul]

/-- A codeword `c : Fin n → F` belongs to `TauCeti.cyclicCodeOfGenPoly n g` (`g ∣ X ^ n - 1`)
if and only if `β ^ i.val` is a root of `TauCeti.codewordToPoly c` for every `i` in its
defining set. -/
theorem mem_cyclicCodeOfGenPoly_iff_forall_mem_definingSet [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]} (hg : g ∣ X ^ n - 1)
    {c : Fin n → F} :
    c ∈ TauCeti.cyclicCodeOfGenPoly n g ↔
      ∀ i ∈ definingSet β (TauCeti.cyclicCodeOfGenPoly n g),
        aeval (β ^ i.val) (TauCeti.codewordToPoly c) = 0 := by
  rw [TauCeti.mem_cyclicCodeOfGenPoly, definingSet_cyclicCodeOfGenPoly hβ hg,
    dvd_iff_forall_mem_polyRootSet_aeval_eq_zero hβ hg]

/-- For `g : F[X]` dividing `X ^ n - 1` and `hβ : IsPrimitiveRoot β n`, `g.natDegree` equals
the cardinality of `definingSet β (TauCeti.cyclicCodeOfGenPoly n g)`. -/
theorem natDegree_eq_card_definingSet [Field F] [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]} (hg : g ∣ X ^ n - 1) :
    g.natDegree = (definingSet β (TauCeti.cyclicCodeOfGenPoly n g)).card := by
  rw [definingSet_cyclicCodeOfGenPoly hβ hg, natDegree_eq_card_polyRootSet hβ hg]

/-- For `g : F[X]` dividing `X ^ n - 1` and `hβ : IsPrimitiveRoot β n`, the dimension of
`TauCeti.cyclicCodeOfGenPoly n g` is `n - (definingSet β (TauCeti.cyclicCodeOfGenPoly n g)).card`.
-/
theorem finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]} (hg : g ∣ X ^ n - 1) :
    Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g) =
      n - (definingSet β (TauCeti.cyclicCodeOfGenPoly n g)).card := by
  rw [TauCeti.finrank_cyclicCodeOfGenPoly hg, natDegree_eq_card_definingSet hβ hg]

/-- Two divisors `g₁, g₂` of `X ^ n - 1` generate the same cyclic code if and only if their
cyclic codes have the same defining set. -/
theorem cyclicCodeOfGenPoly_eq_iff_definingSet_eq [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    TauCeti.cyclicCodeOfGenPoly n g₁ = TauCeti.cyclicCodeOfGenPoly n g₂ ↔
      definingSet β (TauCeti.cyclicCodeOfGenPoly n g₁) =
        definingSet β (TauCeti.cyclicCodeOfGenPoly n g₂) := by
  refine ⟨fun h ↦ congrArg (definingSet β) h, fun hdef ↦ ?_⟩
  ext c
  rw [mem_cyclicCodeOfGenPoly_iff_forall_mem_definingSet hβ hg₁,
    mem_cyclicCodeOfGenPoly_iff_forall_mem_definingSet hβ hg₂, hdef]

/-- Every cyclic linear code `C : TauCeti.LinearCode F (Fin n)` over a field (`n ≠ 0`) is
generated by a monic polynomial `g ∣ X ^ n - 1`. -/
theorem exists_genPoly_dvd_of_isCyclicCode [Field F] {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    ∃ g : F[X], g.Monic ∧ g ∣ X ^ n - 1 ∧ C = TauCeti.cyclicCodeOfGenPoly n g := by
  have hXn_monic : (X ^ n - 1 : F[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n)
  have hXn_deg : (X ^ n - 1 : F[X]).degree = (n : WithBot ℕ) := by
    simpa only [C_1] using degree_X_pow_sub_C (NeZero.pos n) (1 : F)
  have hmem_X_mul : ∀ f : F[X],
      TauCeti.polyToCodeword n (f %ₘ (X ^ n - 1)) ∈ C →
        TauCeti.polyToCodeword n ((X * f) %ₘ (X ^ n - 1)) ∈ C := by
    intro f hf
    set r := f %ₘ (X ^ n - 1)
    set v := TauCeti.polyToCodeword n r
    have hvr : TauCeti.codewordToPoly v = r :=
      TauCeti.codewordToPoly_polyToCodeword_of_degree_lt
        (by simpa only [hXn_deg] using Polynomial.degree_modByMonic_lt f hXn_monic)
    have hshift : TauCeti.codewordToPoly (TauCeti.cyclicShift F n v) =
        X * r - Polynomial.C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) *
          (X ^ n - 1) := by
      simpa only [hvr] using TauCeti.codewordToPoly_cyclicShift v
    have hdvd_sub : (X ^ n - 1 : F[X]) ∣
        X * f - TauCeti.codewordToPoly (TauCeti.cyclicShift F n v) := by
      have hdvd_fr : (X ^ n - 1 : F[X]) ∣ f - r :=
        dvd_sub_comm.mp (Polynomial.dvd_modByMonic_sub f (X ^ n - 1))
      have hdiff : X * f - TauCeti.codewordToPoly (TauCeti.cyclicShift F n v) =
          X * (f - r) + Polynomial.C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) *
            (X ^ n - 1) := by
        rw [hshift]; ring
      rw [hdiff]
      exact dvd_add (dvd_mul_of_dvd_right hdvd_fr X) (dvd_mul_left _ _)
    have hmod_eq : (X * f) %ₘ (X ^ n - 1) =
        TauCeti.codewordToPoly (TauCeti.cyclicShift F n v) := by
      have hsub_mod := (Polynomial.modByMonic_eq_zero_iff_dvd hXn_monic).mpr hdvd_sub
      rw [Polynomial.sub_modByMonic, sub_eq_zero] at hsub_mod
      have hself : TauCeti.codewordToPoly (TauCeti.cyclicShift F n v) %ₘ (X ^ n - 1) =
          TauCeti.codewordToPoly (TauCeti.cyclicShift F n v) :=
        (Polynomial.modByMonic_eq_self_iff hXn_monic).mpr
          (by rw [hXn_deg]; exact TauCeti.degree_codewordToPoly_lt _)
      exact hsub_mod.trans hself
    rw [hmod_eq, TauCeti.polyToCodeword_codewordToPoly]
    exact hC v hf
  let I : Ideal F[X] :=
    { carrier := {f : F[X] | TauCeti.polyToCodeword n (f %ₘ (X ^ n - 1)) ∈ C}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change TauCeti.polyToCodeword n ((a + b) %ₘ (X ^ n - 1)) ∈ C
        rw [Polynomial.add_modByMonic, map_add]
        exact C.add_mem ha hb
      smul_mem' := fun p {f} hf ↦ by
        change TauCeti.polyToCodeword n ((p * f) %ₘ (X ^ n - 1)) ∈ C
        induction p using Polynomial.induction_on with
        | C a =>
          rw [← smul_eq_C_mul, Polynomial.smul_modByMonic, map_smul]
          exact C.smul_mem a hf
        | add p q hp hq =>
          rw [add_mul, Polynomial.add_modByMonic, map_add]
          exact C.add_mem hp hq
        | monomial k a hk =>
          have hmul : Polynomial.C a * X ^ (k + 1) * f = X * (Polynomial.C a * X ^ k * f) := by
            ring
          rw [hmul]
          exact hmem_X_mul _ hk }
  let g₀ : F[X] := Submodule.IsPrincipal.generator I
  have hg₀ : I = Ideal.span {g₀} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hXn_mem : (X ^ n - 1 : F[X]) ∈ I := by
    change TauCeti.polyToCodeword n ((X ^ n - 1) %ₘ (X ^ n - 1)) ∈ C
    rw [Polynomial.modByMonic_self hXn_monic, map_zero]
    exact C.zero_mem
  have hg₀_dvd : g₀ ∣ (X ^ n - 1 : F[X]) := by
    rw [← Ideal.mem_span_singleton, ← hg₀]
    exact hXn_mem
  have hg₀0 : g₀ ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg₀_dvd
  have hlc0 : g₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg₀0
  let g : F[X] := Polynomial.C g₀.leadingCoeff⁻¹ * g₀
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc0]
  have hg_dvd : g ∣ (X ^ n - 1 : F[X]) :=
    dvd_trans ⟨Polynomial.C g₀.leadingCoeff, by
      dsimp only [g]
      rw [mul_comm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc0, C_1, one_mul]⟩ hg₀_dvd
  have hspan_g : Ideal.span ({g} : Set F[X]) = I := by
    rw [hg₀]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ rfl
      exact Ideal.mem_span_singleton.mpr ⟨Polynomial.C g₀.leadingCoeff⁻¹, mul_comm _ _⟩
    · rintro _ rfl
      exact Ideal.mem_span_singleton.mpr ⟨Polynomial.C g₀.leadingCoeff, by
        dsimp only [g]
        rw [mul_comm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc0, C_1, one_mul]⟩
  refine ⟨g, hg_monic, hg_dvd, ?_⟩
  ext v
  rw [TauCeti.mem_cyclicCodeOfGenPoly]
  have hv_mod : (TauCeti.codewordToPoly v) %ₘ (X ^ n - 1) = TauCeti.codewordToPoly v :=
    (Polynomial.modByMonic_eq_self_iff hXn_monic).mpr
      (by rw [hXn_deg]; exact TauCeti.degree_codewordToPoly_lt v)
  have hmemI : TauCeti.codewordToPoly v ∈ I ↔ v ∈ C := by
    change TauCeti.polyToCodeword n ((TauCeti.codewordToPoly v) %ₘ (X ^ n - 1)) ∈ C ↔ v ∈ C
    rw [hv_mod, TauCeti.polyToCodeword_codewordToPoly]
  rw [← hmemI, ← hspan_g, Ideal.mem_span_singleton]

/-- In a finite field `F` with `β ^ n = 1` (`n ≠ 0`), the defining set of any linear code
`C : TauCeti.LinearCode F (Fin n)` is closed under multiplication by `(Fintype.card F : ZMod n)`. -/
theorem mul_card_mem_definingSet [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : β ^ n = 1) {C : TauCeti.LinearCode F (Fin n)}
    {i : ZMod n} (hi : i ∈ definingSet β C) :
    (Fintype.card F : ZMod n) * i ∈ definingSet β C := by
  rw [mem_definingSet] at hi ⊢
  intro c hc
  have hcast : ((Fintype.card F * i.val : ℕ) : ZMod n) = (Fintype.card F : ZMod n) * i := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [← hcast, pow_natCast_val hβ, pow_mul',
    ← FiniteField.frobeniusAlgHom_apply F E (β ^ i.val),
    Polynomial.aeval_algHom_apply (FiniteField.frobeniusAlgHom F E) (β ^ i.val),
    hi c hc, map_zero]

private lemma polyRootSet_of_mul_eq_X_pow_sub_one [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {f g : F[X]} (hfg : f * g = X ^ n - 1) :
    polyRootSet β n f = Finset.univ \ polyRootSet β n g := by
  classical
  have hf_dvd : f ∣ X ^ n - 1 := ⟨g, hfg.symm⟩
  have hg_dvd : g ∣ X ^ n - 1 := ⟨f, by rw [← hfg, mul_comm]⟩
  have hsub : Finset.univ \ polyRootSet β n g ⊆ polyRootSet β n f := by
    intro i hi
    rw [Finset.mem_sdiff, mem_polyRootSet] at hi
    rw [mem_polyRootSet]
    have hmul : aeval (β ^ i.val) f * aeval (β ^ i.val) g = 0 := by
      rw [← map_mul, hfg]
      simpa only [aeval_def, ← eval_map, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one] using eval_pow_val_X_pow_sub_one hβ i
    exact (mul_eq_zero.mp hmul).resolve_right hi.2
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  have hsum_deg : f.natDegree + g.natDegree = n := by
    rw [← natDegree_mul (TauCeti.ne_zero_of_dvd_X_pow_sub_one hf_dvd)
      (TauCeti.ne_zero_of_dvd_X_pow_sub_one hg_dvd), hfg, ← C_1, natDegree_X_pow_sub_C]
  rw [← natDegree_eq_card_polyRootSet hβ hf_dvd]
  have hcard_sum :
      (polyRootSet β n g).card + (Finset.univ \ polyRootSet β n g).card = n := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
      Finset.card_univ, ZMod.card n]
  rw [← natDegree_eq_card_polyRootSet hβ hg_dvd] at hcard_sum
  omega

/-- Defining set of the Euclidean dual of `TauCeti.cyclicCodeOfGenPoly n g` (`g ∣ X ^ n - 1`). -/
theorem definingSet_euclideanDual_cyclicCodeOfGenPoly [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]} (hg : g ∣ X ^ n - 1) :
    definingSet β (Submodule.euclideanDual (TauCeti.cyclicCodeOfGenPoly n g)) =
      Finset.univ \ (definingSet β (TauCeti.cyclicCodeOfGenPoly n g)).image (-·) := by
  classical
  set f := (X ^ n - 1) / g
  have hfg : f * g = X ^ n - 1 := by
    rw [mul_comm]
    exact EuclideanDomain.mul_div_cancel' (TauCeti.ne_zero_of_dvd_X_pow_sub_one hg) hg
  have hfrev_dvd : f.reverse ∣ X ^ n - 1 := TauCeti.reverse_dvd_X_pow_sub_one hfg
  rw [TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_dvd hg,
    definingSet_cyclicCodeOfGenPoly hβ hfrev_dvd,
    definingSet_cyclicCodeOfGenPoly hβ hg]
  have hf_roots : polyRootSet β n f = Finset.univ \ polyRootSet β n g :=
    polyRootSet_of_mul_eq_X_pow_sub_one hβ hfg
  have hβ0 : β ≠ 0 := hβ.ne_zero (NeZero.ne n)
  ext i
  rw [mem_polyRootSet, TauCeti.aeval_reverse_eq_pow_mul f (pow_ne_zero i.val hβ0),
    mul_eq_zero, or_iff_right (pow_ne_zero _ (pow_ne_zero i.val hβ0)),
    ← pow_neg_val hβ i, ← mem_polyRootSet, hf_roots, Finset.mem_sdiff, Finset.mem_sdiff,
    Finset.mem_image]
  simp only [Finset.mem_univ, true_and]
  refine ⟨fun hi ⟨j, hj, hji⟩ ↦ hi ?_, fun hi hneg ↦ hi ⟨-i, hneg, neg_neg i⟩⟩
  have hji' : -i = j := neg_eq_iff_eq_neg.mpr hji.symm
  rwa [hji']

/-- Defining set of the Euclidean dual of any cyclic linear code `C`. -/
theorem definingSet_euclideanDual [Field F] [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    {β : E} (hβ : IsPrimitiveRoot β n) {C : TauCeti.LinearCode F (Fin n)}
    (hC : TauCeti.IsCyclicCode C) :
    definingSet β (Submodule.euclideanDual C) =
      Finset.univ \ (definingSet β C).image (-·) := by
  obtain ⟨g, _, hg, rfl⟩ := exists_genPoly_dvd_of_isCyclicCode hC
  exact definingSet_euclideanDual_cyclicCodeOfGenPoly hβ hg

private lemma codewordToPoly_comp_ringEquiv {R : Type*} [Semiring R] {n : ℕ} (σ : R ≃+* R)
    (c : Fin n → R) :
    TauCeti.codewordToPoly (fun i ↦ σ (c i)) =
      (TauCeti.codewordToPoly c).map (σ : R →+* R) := by
  ext k
  rw [Polynomial.coeff_map]
  by_cases hk : k < n
  · have h1 := TauCeti.coeff_codewordToPoly (fun i ↦ σ (c i)) ⟨k, hk⟩
    have h2 := TauCeti.coeff_codewordToPoly c ⟨k, hk⟩
    dsimp at h1 h2
    rw [h1, h2]
    rfl
  · rw [TauCeti.coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hk),
      TauCeti.coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hk), map_zero]

private lemma mapCode_cyclicCodeOfGenPoly [Field F] {n : ℕ} (σ : F ≃+* F) (g : F[X]) :
    mapCode σ (TauCeti.cyclicCodeOfGenPoly n g) =
      TauCeti.cyclicCodeOfGenPoly n (g.map (σ : F →+* F)) := by
  ext x
  rw [mem_mapCode, TauCeti.mem_cyclicCodeOfGenPoly, TauCeti.mem_cyclicCodeOfGenPoly,
    codewordToPoly_comp_ringEquiv]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨q.map (σ : F →+* F), ?_⟩,
    fun ⟨q, hq⟩ ↦ ⟨q.map (σ.symm : F →+* F), ?_⟩⟩
  · have hmap := congrArg (Polynomial.map (σ : F →+* F)) hq
    rw [Polynomial.map_map, Polynomial.map_mul] at hmap
    have hid : (σ : F →+* F).comp (σ.symm : F →+* F) = RingHom.id F :=
      RingHom.ext fun a ↦ σ.apply_symm_apply a
    rwa [hid, Polynomial.map_id] at hmap
  · have hmap := congrArg (Polynomial.map (σ.symm : F →+* F)) hq
    rw [Polynomial.map_mul, Polynomial.map_map] at hmap
    have hid : (σ.symm : F →+* F).comp (σ : F →+* F) = RingHom.id F :=
      RingHom.ext fun a ↦ σ.symm_apply_apply a
    rwa [hid, Polynomial.map_id] at hmap

private lemma map_dvd_X_pow_sub_one [Field F] {n : ℕ} (σ : F ≃+* F) {g : F[X]}
    (hg : g ∣ X ^ n - 1) : g.map (σ : F →+* F) ∣ X ^ n - 1 := by
  have hmap : (X ^ n - 1 : F[X]).map (σ : F →+* F) = X ^ n - 1 := by simp
  rw [← hmap]
  exact Polynomial.map_dvd (σ : F →+* F) hg

private lemma apply_aeval_pow_eq_aeval_map [Field F] [Field E] [Algebra F E] (σ : F ≃+* F)
    {τ : E →+* E} {q : ℕ} {β : E}
    (hτ_alg : ∀ a : F, τ (algebraMap F E a) = algebraMap F E (σ a))
    (hτ_β : τ β = β ^ q) (f : F[X]) (k : ℕ) :
    τ (aeval (β ^ k) f) = aeval (β ^ (q * k)) (f.map (σ : F →+* F)) := by
  rw [aeval_def, aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂ f (algebraMap F E) τ]
  have hcomp : τ.comp (algebraMap F E) = (algebraMap F E).comp (σ : F →+* F) :=
    RingHom.ext hτ_alg
  rw [hcomp, map_pow, hτ_β, ← pow_mul]

private lemma apply_aeval_map_eq_aeval_pow [Field F] [Field E] [Algebra F E]
    {σ : F ≃+* F} (hinv : Function.Involutive σ) {τ : E →+* E} {q : ℕ} {β : E}
    (hτ_alg : ∀ a : F, τ (algebraMap F E a) = algebraMap F E (σ a))
    (hτ_β : τ β = β ^ q) (f : F[X]) (k : ℕ) :
    τ (aeval (β ^ k) (f.map (σ : F →+* F))) = aeval (β ^ (q * k)) f := by
  rw [apply_aeval_pow_eq_aeval_map σ hτ_alg hτ_β (f.map (σ : F →+* F)) k, Polynomial.map_map]
  have hid : (σ : F →+* F).comp (σ : F →+* F) = RingHom.id F := RingHom.ext hinv
  rw [hid, Polynomial.map_id]

private lemma mul_q_injective_of_extend [Field E] {n : ℕ} [NeZero n]
    {τ : E →+* E} {q : ℕ} {β : E} (hβ : IsPrimitiveRoot β n) (hτ_β : τ β = β ^ q) :
    Function.Injective (fun i : ZMod n ↦ (q : ZMod n) * i) := by
  intro i j hij
  dsimp only at hij
  have hpow : β ^ (((q : ZMod n) * i).val) = β ^ (((q : ZMod n) * j).val) := by rw [hij]
  have hcast_i : ((q * i.val : ℕ) : ZMod n) = (q : ZMod n) * i := by
    push_cast; rw [ZMod.natCast_zmod_val]
  have hcast_j : ((q * j.val : ℕ) : ZMod n) = (q : ZMod n) * j := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [← hcast_i, ← hcast_j, pow_natCast_val hβ.pow_eq_one, pow_natCast_val hβ.pow_eq_one,
    pow_mul, pow_mul, ← hτ_β, ← map_pow, ← map_pow] at hpow
  exact ZMod.pow_val_injective hβ (τ.injective hpow)

private lemma polyRootSet_map [Field F] [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    {σ : F ≃+* F} (hinv : Function.Involutive σ) {τ : E →+* E} {q : ℕ} {β : E}
    (hβ : IsPrimitiveRoot β n) (hτ_alg : ∀ a : F, τ (algebraMap F E a) = algebraMap F E (σ a))
    (hτ_β : τ β = β ^ q) (g : F[X]) :
    polyRootSet β n (g.map (σ : F →+* F)) =
      (polyRootSet β n g).image (fun i : ZMod n ↦ (q : ZMod n) * i) := by
  have hiff : ∀ i : ZMod n,
      i ∈ polyRootSet β n (g.map (σ : F →+* F)) ↔ (q : ZMod n) * i ∈ polyRootSet β n g := by
    intro i
    rw [mem_polyRootSet, mem_polyRootSet]
    have hcast : ((q * i.val : ℕ) : ZMod n) = (q : ZMod n) * i := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [← hcast, pow_natCast_val hβ.pow_eq_one,
      ← apply_aeval_map_eq_aeval_pow hinv hτ_alg hτ_β g i.val,
      map_eq_zero_iff τ τ.injective]
  have hsq : ∀ i : ZMod n, (q : ZMod n) ^ 2 * i ∈ polyRootSet β n g ↔ i ∈ polyRootSet β n g := by
    intro i
    rw [mem_polyRootSet, mem_polyRootSet]
    have hcast : ((q * (q * i.val) : ℕ) : ZMod n) = (q : ZMod n) ^ 2 * i := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [← hcast, pow_natCast_val hβ.pow_eq_one,
      ← apply_aeval_map_eq_aeval_pow hinv hτ_alg hτ_β g (q * i.val),
      ← apply_aeval_pow_eq_aeval_map σ hτ_alg hτ_β g i.val,
      map_eq_zero_iff τ τ.injective, map_eq_zero_iff τ τ.injective]
  have hf_inj := mul_q_injective_of_extend hβ hτ_β
  set S := polyRootSet β n g
  set T := polyRootSet β n (g.map (σ : F →+* F))
  have hST : S.image (fun i : ZMod n ↦ (q : ZMod n) * i) ⊆ T := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [hiff, ← mul_assoc, ← sq, hsq]
    exact hj
  have hTS : T.image (fun i : ZMod n ↦ (q : ZMod n) * i) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (hiff i).mp hi
  refine (Finset.eq_of_subset_of_card_le hST ?_).symm
  rw [Finset.card_image_of_injective S hf_inj, ← Finset.card_image_of_injective T hf_inj]
  exact Finset.card_le_card hTS

/-- Defining set of the Hermitian dual of a cyclic code `C`, with respect to an involutive
`q`-th power automorphism `σ : F ≃+* F` extended by `τ : E →+* E` satisfying `τ β = β ^ q`. -/
theorem definingSet_hermitianDual [Field F] [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    {σ : F ≃+* F} {q : ℕ} (hσ : ∀ x : F, σ x = x ^ q) (hinv : Function.Involutive σ)
    {τ : E →+* E} {β : E} (hβ : IsPrimitiveRoot β n)
    (hτ_alg : ∀ a : F, τ (algebraMap F E a) = algebraMap F E (σ a))
    (hτ_β : τ β = β ^ q) {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    definingSet β (hermitianDual q C) =
      Finset.univ \ (definingSet β C).image (fun i : ZMod n ↦ -(q : ZMod n) * i) := by
  obtain ⟨g, _, hg, rfl⟩ := exists_genPoly_dvd_of_isCyclicCode hC
  rw [hermitianDual_eq_euclideanDual_mapCode hσ, mapCode_cyclicCodeOfGenPoly,
    definingSet_euclideanDual_cyclicCodeOfGenPoly hβ (map_dvd_X_pow_sub_one σ hg),
    definingSet_cyclicCodeOfGenPoly hβ (map_dvd_X_pow_sub_one σ hg),
    definingSet_cyclicCodeOfGenPoly hβ hg, polyRootSet_map hinv hβ hτ_alg hτ_β g,
    Finset.image_image]
  congr 1
  refine Finset.image_congr fun i _ ↦ ?_
  dsimp only [Function.comp_apply]
  ring

/-- Over a finite field `F` of cardinality `q ^ 2`, the defining set of `hermitianDual q C` for
any cyclic code `C` equals `Finset.univ \ (definingSet β C).image (fun i ↦ -(q : ZMod n) * i)`.
-/
theorem definingSet_hermitianDual_of_card_eq_sq [Field F] [Fintype F] [Field E] [Algebra F E]
    {n q : ℕ} [NeZero n] (hF : Fintype.card F = q ^ 2) {β : E} (hβ : IsPrimitiveRoot β n)
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    definingSet β (hermitianDual q C) =
      Finset.univ \ (definingSet β C).image (fun i : ZMod n ↦ -(q : ZMod n) * i) :=
  definingSet_hermitianDual (hermitianFrobeniusEquiv_apply hF)
    (involutive_hermitianFrobeniusEquiv hF) (τ := hermitianFrobeniusEnd E hF) hβ
    (hermitianFrobeniusEnd_algebraMap hF) (hermitianFrobeniusEnd_apply hF β) hC

/-- Filter characterization of `definingSet β (hermitianDual q C)` over a finite field `F` of
cardinality `q ^ 2`, deduced via `mul_card_mem_definingSet`. -/
theorem definingSet_hermitianDual_of_card_eq_sq_eq_filter [Field F] [Fintype F] [Field E]
    [Algebra F E] {n q : ℕ} [NeZero n] (hF : Fintype.card F = q ^ 2) {β : E}
    (hβ : IsPrimitiveRoot β n) {C : TauCeti.LinearCode F (Fin n)}
    (hC : TauCeti.IsCyclicCode C) :
    definingSet β (hermitianDual q C) =
      Finset.univ.filter (fun i : ZMod n ↦ -(q : ZMod n) * i ∉ definingSet β C) := by
  classical
  rw [definingSet_hermitianDual_of_card_eq_sq hF hβ hC]
  set Z := definingSet β C
  let f : ZMod n → ZMod n := fun i ↦ -(q : ZMod n) * i
  have hmul_q : Function.Injective (fun i : ZMod n ↦ (q : ZMod n) * i) :=
    mul_q_injective_of_extend (τ := hermitianFrobeniusEnd E hF) hβ
      (hermitianFrobeniusEnd_apply hF β)
  have hf_inj : Function.Injective f := fun i j hij ↦
    hmul_q (neg_inj.mp (by simpa only [f, neg_mul] using hij))
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  have hff_eq : ∀ z : ZMod n, f (f z) = (Fintype.card F : ZMod n) * z := fun z ↦ by
    simp only [f, hF]; push_cast; ring
  have hZ_ff : Z.image (f ∘ f) = Z := by
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_)
      (Finset.card_image_of_injective Z (hf_inj.comp hf_inj)).ge
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    change f (f z) ∈ Z
    rw [hff_eq]
    exact mul_card_mem_definingSet hβ.pow_eq_one hz
  have hiff : ∀ x : ZMod n, x ∈ Z.image (fun i : ZMod n ↦ -(q : ZMod n) * i) ↔ f x ∈ Z := by
    intro x
    refine ⟨fun hx ↦ ?_, fun hfx ↦ ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hmem : (f ∘ f) y ∈ Z.image (f ∘ f) := Finset.mem_image_of_mem _ hy
      rwa [hZ_ff] at hmem
    · obtain ⟨y, rfl⟩ := hf_surj x
      have hy_ff : (f ∘ f) y ∈ Z.image (f ∘ f) := by rw [hZ_ff]; exact hfx
      obtain ⟨y', hy', hy'eq⟩ := Finset.mem_image.mp hy_ff
      exact Finset.mem_image_of_mem f (((hf_inj.comp hf_inj) hy'eq) ▸ hy')
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
  exact not_congr (hiff x)

private lemma aeval_lcm_eq_zero_iff [Field F] [Field E] [Algebra F E] [DecidableEq F]
    (g₁ g₂ : F[X]) (x : E) :
    aeval x (GCDMonoid.lcm g₁ g₂) = 0 ↔ aeval x g₁ = 0 ∨ aeval x g₂ = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨q, hq⟩ := lcm_dvd (dvd_mul_right g₁ g₂) (dvd_mul_left g₂ g₁)
    have hmul : aeval x g₁ * aeval x g₂ = 0 := by
      rw [← map_mul, hq, map_mul, h, zero_mul]
    exact mul_eq_zero.mp hmul
  · rintro (h₁ | h₂)
    · obtain ⟨q, hq⟩ := dvd_lcm_left g₁ g₂; rw [hq, map_mul, h₁, zero_mul]
    · obtain ⟨q, hq⟩ := dvd_lcm_right g₁ g₂; rw [hq, map_mul, h₂, zero_mul]

/-- The root set `polyRootSet β n (GCDMonoid.lcm g₁ g₂)` is the union of
`polyRootSet β n g₁` and `polyRootSet β n g₂`. -/
theorem polyRootSet_lcm [Field F] [Field E] [Algebra F E] {n : ℕ} [NeZero n] [DecidableEq F]
    (β : E) (g₁ g₂ : F[X]) :
    polyRootSet β n (GCDMonoid.lcm g₁ g₂) = polyRootSet β n g₁ ∪ polyRootSet β n g₂ := by
  ext i
  rw [Finset.mem_union, mem_polyRootSet, mem_polyRootSet, mem_polyRootSet,
    aeval_lcm_eq_zero_iff]

/-- The intersection of two cyclic codes is cyclic. -/
theorem isCyclicCode_inf {R : Type*} [Semiring R] {n : ℕ} {C₁ C₂ : TauCeti.LinearCode R (Fin n)}
    (hC₁ : TauCeti.IsCyclicCode C₁) (hC₂ : TauCeti.IsCyclicCode C₂) :
    TauCeti.IsCyclicCode (C₁ ⊓ C₂) :=
  fun v hv ↦ ⟨hC₁ v hv.1, hC₂ v hv.2⟩

/-- The intersection of `TauCeti.cyclicCodeOfGenPoly n g₁` and `TauCeti.cyclicCodeOfGenPoly n g₂`
is generated by `GCDMonoid.lcm g₁ g₂`. -/
theorem cyclicCodeOfGenPoly_inf [Field F] [DecidableEq F] {n : ℕ} (g₁ g₂ : F[X]) :
    TauCeti.cyclicCodeOfGenPoly n g₁ ⊓ TauCeti.cyclicCodeOfGenPoly n g₂ =
      TauCeti.cyclicCodeOfGenPoly n (GCDMonoid.lcm g₁ g₂) := by
  ext c
  rw [Submodule.mem_inf, TauCeti.mem_cyclicCodeOfGenPoly, TauCeti.mem_cyclicCodeOfGenPoly,
    TauCeti.mem_cyclicCodeOfGenPoly, _root_.lcm_dvd_iff]

/-- The defining set of the intersection of two cyclic codes is the union of their defining
sets. -/
theorem definingSet_inf [Field F] [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    {β : E} (hβ : IsPrimitiveRoot β n) {C₁ C₂ : TauCeti.LinearCode F (Fin n)}
    (hC₁ : TauCeti.IsCyclicCode C₁) (hC₂ : TauCeti.IsCyclicCode C₂) :
    definingSet β (C₁ ⊓ C₂) = definingSet β C₁ ∪ definingSet β C₂ := by
  classical
  obtain ⟨g₁, _, hg₁, rfl⟩ := exists_genPoly_dvd_of_isCyclicCode hC₁
  obtain ⟨g₂, _, hg₂, rfl⟩ := exists_genPoly_dvd_of_isCyclicCode hC₂
  rw [cyclicCodeOfGenPoly_inf,
    definingSet_cyclicCodeOfGenPoly hβ (_root_.lcm_dvd hg₁ hg₂),
    definingSet_cyclicCodeOfGenPoly hβ hg₁,
    definingSet_cyclicCodeOfGenPoly hβ hg₂,
    polyRootSet_lcm]

/-- Dimension formula for the intersection of two generator-polynomial cyclic codes in terms of
their defining sets. -/
theorem finrank_inf_cyclicCodeOfGenPoly [Field F] [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    {β : E} (hβ : IsPrimitiveRoot β n) {g₁ g₂ : F[X]}
    (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    Module.finrank F
      ↥(TauCeti.cyclicCodeOfGenPoly n g₁ ⊓ TauCeti.cyclicCodeOfGenPoly n g₂) =
        n - (definingSet β (TauCeti.cyclicCodeOfGenPoly n g₁) ∪
          definingSet β (TauCeti.cyclicCodeOfGenPoly n g₂)).card := by
  classical
  rw [← definingSet_inf hβ (TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg₁)
    (TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg₂),
    cyclicCodeOfGenPoly_inf,
    finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet hβ (_root_.lcm_dvd hg₁ hg₂)]

private lemma isCyclicCode_eq_bot_iff_definingSet_eq_univ [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {D : TauCeti.LinearCode F (Fin n)} (hD : TauCeti.IsCyclicCode D) :
    D = ⊥ ↔ definingSet β D = Finset.univ := by
  obtain ⟨g, _, hg, rfl⟩ := exists_genPoly_dvd_of_isCyclicCode hD
  have hle : (definingSet β (TauCeti.cyclicCodeOfGenPoly n g)).card ≤ n := by
    simpa only [Finset.card_univ, ZMod.card] using
      Finset.card_le_univ (definingSet β (TauCeti.cyclicCodeOfGenPoly n g))
  rw [← Submodule.finrank_eq_zero (R := F),
    finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet hβ hg]
  refine ⟨fun h0 ↦ Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega),
    fun huniv ↦ by rw [huniv, Finset.card_univ, ZMod.card, Nat.sub_self]⟩

private lemma union_sdiff_eq_univ_iff_disjoint_sdiff {n : ℕ} [NeZero n] (Z : Finset (ZMod n))
    {f : ZMod n → ZMod n} (hf : Function.Injective f) :
    Z ∪ (Finset.univ \ Z.image f) = Finset.univ ↔ Disjoint Z (Finset.univ \ Z.image f) := by
  have hcard : (Z.image f).card = Z.card := Finset.card_image_of_injective Z hf
  have h1 : Z ∪ (Finset.univ \ Z.image f) = Finset.univ ↔ Z.image f ⊆ Z := by
    rw [Finset.eq_univ_iff_forall]
    refine forall_congr' fun x ↦ ?_
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have h2 : Disjoint Z (Finset.univ \ Z.image f) ↔ Z ⊆ Z.image f := by
    rw [Finset.disjoint_left]
    refine forall_congr' fun x ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  rw [h1, h2]
  exact ⟨fun h ↦ (Finset.eq_of_subset_of_card_le h hcard.ge).symm.subset,
    fun h ↦ (Finset.eq_of_subset_of_card_le h hcard.le).symm.subset⟩

/-- A cyclic code `C` is Euclidean LCD if and only if its defining set and the defining set of
its Euclidean dual are disjoint. -/
theorem isEuclideanLCD_iff_disjoint_definingSet [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    C.IsLCD ↔ Disjoint (definingSet β C) (definingSet β (Submodule.euclideanDual C)) := by
  classical
  rw [Submodule.isLCD_iff_inf_eq_bot,
    isCyclicCode_eq_bot_iff_definingSet_eq_univ hβ (isCyclicCode_inf hC hC.euclideanDual),
    definingSet_inf hβ hC hC.euclideanDual, definingSet_euclideanDual hβ hC]
  exact union_sdiff_eq_univ_iff_disjoint_sdiff (definingSet β C) neg_injective

private lemma isCyclicCode_hermitianDual [Field F] {n q : ℕ} {σ : F ≃+* F}
    (hσ : ∀ x : F, σ x = x ^ q) {C : TauCeti.LinearCode F (Fin n)}
    (hC : TauCeti.IsCyclicCode C) :
    TauCeti.IsCyclicCode (hermitianDual q C) := by
  rw [hermitianDual_eq_euclideanDual_mapCode hσ]
  refine TauCeti.IsCyclicCode.euclideanDual fun v hv ↦ ?_
  rw [mem_mapCode] at hv ⊢
  have hcomm : (fun i ↦ σ.symm (TauCeti.cyclicShift F n v i)) =
      TauCeti.cyclicShift F n (fun i ↦ σ.symm (v i)) := by
    ext i; simp [TauCeti.cyclicShift_apply]
  rw [hcomm]
  exact hC _ hv

/-- A cyclic code `C` is Hermitian LCD with respect to `q` (under an involutive `q`-th power
automorphism `σ : F ≃+* F` extended by `τ : E →+* E` with `τ β = β ^ q`) if and only if its
defining set and the defining set of `hermitianDual q C` are disjoint. -/
theorem isHermitianLCD_iff_disjoint_definingSet [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {σ : F ≃+* F} {q : ℕ} (hσ : ∀ x : F, σ x = x ^ q)
    (hinv : Function.Involutive σ) {τ : E →+* E} {β : E} (hβ : IsPrimitiveRoot β n)
    (hτ_alg : ∀ a : F, τ (algebraMap F E a) = algebraMap F E (σ a))
    (hτ_β : τ β = β ^ q) {C : TauCeti.LinearCode F (Fin n)}
    (hC : TauCeti.IsCyclicCode C) :
    IsHermitianLCD q C ↔
      Disjoint (definingSet β C) (definingSet β (hermitianDual q C)) := by
  classical
  have hhd := isCyclicCode_hermitianDual hσ hC
  rw [isHermitianLCD_iff_inf_eq_bot,
    isCyclicCode_eq_bot_iff_definingSet_eq_univ hβ (isCyclicCode_inf hC hhd),
    definingSet_inf hβ hC hhd, definingSet_hermitianDual hσ hinv hβ hτ_alg hτ_β hC]
  refine union_sdiff_eq_univ_iff_disjoint_sdiff (definingSet β C) fun i j hij ↦ ?_
  exact mul_q_injective_of_extend hβ hτ_β
    (neg_inj.mp (by simpa only [neg_mul] using hij))

/-- Over a finite field `F` of cardinality `q ^ 2`, a cyclic code `C` is Hermitian LCD with
respect to `q` if and only if its defining set is disjoint from that of `hermitianDual q C`. -/
theorem isHermitianLCD_iff_disjoint_definingSet_of_card_eq_sq [Field F] [Fintype F]
    [Field E] [Algebra F E] {n q : ℕ} [NeZero n] (hF : Fintype.card F = q ^ 2)
    {β : E} (hβ : IsPrimitiveRoot β n) {C : TauCeti.LinearCode F (Fin n)}
    (hC : TauCeti.IsCyclicCode C) :
    IsHermitianLCD q C ↔
      Disjoint (definingSet β C) (definingSet β (hermitianDual q C)) :=
  isHermitianLCD_iff_disjoint_definingSet (hermitianFrobeniusEquiv_apply hF)
    (involutive_hermitianFrobeniusEquiv hF) (τ := hermitianFrobeniusEnd E hF) hβ
    (hermitianFrobeniusEnd_algebraMap hF) (hermitianFrobeniusEnd_apply hF β) hC

end DefiningSets

end CyclicCode
