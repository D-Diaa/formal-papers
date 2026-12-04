module

public import PaperLib.RepresentationTheory.GeometricSatake.ParityComplex.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Basic

import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Cochain Parity Concentration over Abelian Categories and Division Rings

This module specializes cohomological parity concentration to cochain complexes over abelian
categories (`CochainComplex.IsParityConcentrated`, `CochainComplex.IsEvenConcentrated`,
`CochainComplex.IsOddConcentrated`), establishes its equivalence with
`CategoryTheory.IsCohomologyParity` for the degree-`0` homology functor, proves the `Module.finrank`
criterion over division rings, and constructs the explicit two-term non-vacuity witness
`CochainComplex.twoTermProjComplex`.

## Main declarations

- `CochainComplex.IsParityConcentrated`, `CochainComplex.IsEvenConcentrated`,
  `CochainComplex.IsOddConcentrated`, `CochainComplex.isCohomologyParity_homologyFunctor_iff`:
  cochain-level parity concentration via exactness outside parity `p` and equivalence with
  `CategoryTheory.IsCohomologyParity` for degree-`0` homology.
- `CochainComplex.isParityConcentrated_shift_iff`, `CochainComplex.isParityConcentrated_biprod_iff`,
  `CochainComplex.IsParityConcentrated.homologyFunctor_map_eq_zero`: shift laws,
  zero/isomorphism/retract/biproduct closure, and homology vanishing between opposite parities.
- `CochainComplex.isParityConcentrated_moduleCat_iff_finrank`,
  `CochainComplex.twoTermProjComplex`, `CochainComplex.twoTermProjComplexHomologyZeroEquiv`:
  `Module.finrank` criterion for cochain complexes with finite-dimensional cohomology over a
  division ring, together with the concrete two-term witness
  $0 \to K \times K \xrightarrow{\mathrm{fst}} K \to 0$ in degrees `0` and `1`.
-/

@[expose] public section

open scoped ZeroObject

private lemma zmod2_add_self_cancel (x y : ZMod 2) : x + y + y = x :=
  match x, y with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl

private lemma zmod2_ne_add_one (p : ZMod 2) : p ≠ p + 1 :=
  match p with | 0 => by decide | 1 => by decide

private lemma zmod2_intCast_two_mul (k : ℤ) : ((2 * k : ℤ) : ZMod 2) = 0 := by
  push_cast; exact zero_mul _

private lemma zmod2_intCast_two_mul_add_one (k : ℤ) : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
  rw [Int.cast_add, zmod2_intCast_two_mul, zero_add, Int.cast_one]

private lemma zmod2_intCast_neg_one : ((-1 : ℤ) : ZMod 2) = 1 := by
  rw [Int.cast_neg, Int.cast_one]; rfl

namespace CochainComplex

open CategoryTheory

section Abelian

variable {A : Type*} [Category* A] [Abelian A]

/-- A cochain complex `K : CochainComplex A ℤ` over an abelian category `A` is cohomologically
concentrated in parity `p : ZMod 2` if `K.ExactAt n` holds whenever `(n : ZMod 2) ≠ p`. -/
def IsParityConcentrated (p : ZMod 2) (K : CochainComplex A ℤ) : Prop :=
  ∀ (n : ℤ), (n : ZMod 2) ≠ p → K.ExactAt n

/-- Definitional unfolding of `IsParityConcentrated`. -/
lemma isParityConcentrated_def (p : ZMod 2) (K : CochainComplex A ℤ) :
    K.IsParityConcentrated p = (∀ (n : ℤ), (n : ZMod 2) ≠ p → K.ExactAt n) := rfl

/-- Characterization of `K.IsParityConcentrated p` as exactness of `K` in every degree `n` with
`(n : ZMod 2) ≠ p`. -/
@[simp, grind =]
lemma isParityConcentrated_iff (p : ZMod 2) (K : CochainComplex A ℤ) :
    K.IsParityConcentrated p ↔ ∀ (n : ℤ), (n : ZMod 2) ≠ p → K.ExactAt n := Iff.rfl

/-- A cochain complex `K` is concentrated in even degrees if `K.IsParityConcentrated 0` holds. -/
def IsEvenConcentrated (K : CochainComplex A ℤ) : Prop := K.IsParityConcentrated 0

/-- Definitional unfolding of `IsEvenConcentrated`. -/
lemma isEvenConcentrated_def (K : CochainComplex A ℤ) :
    K.IsEvenConcentrated = K.IsParityConcentrated 0 := rfl

/-- Characterization of `K.IsEvenConcentrated` as `K.IsParityConcentrated 0`. -/
@[simp, grind =]
lemma isEvenConcentrated_iff (K : CochainComplex A ℤ) :
    K.IsEvenConcentrated ↔ K.IsParityConcentrated 0 := Iff.rfl

/-- A cochain complex `K` is concentrated in odd degrees if `K.IsParityConcentrated 1` holds. -/
def IsOddConcentrated (K : CochainComplex A ℤ) : Prop := K.IsParityConcentrated 1

/-- Definitional unfolding of `IsOddConcentrated`. -/
lemma isOddConcentrated_def (K : CochainComplex A ℤ) :
    K.IsOddConcentrated = K.IsParityConcentrated 1 := rfl

/-- Characterization of `K.IsOddConcentrated` as `K.IsParityConcentrated 1`. -/
@[simp, grind =]
lemma isOddConcentrated_iff (K : CochainComplex A ℤ) :
    K.IsOddConcentrated ↔ K.IsParityConcentrated 1 := Iff.rfl

/-- Parity-`p` concentration of `K : CochainComplex A ℤ` with respect to degree-`0` homology is
equivalent to exactness of `K` in every degree `n : ℤ` with `(n : ZMod 2) ≠ p`. -/
theorem isCohomologyParity_homologyFunctor_iff (p : ZMod 2) (K : CochainComplex A ℤ) :
    CategoryTheory.IsCohomologyParity
      (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0) p K ↔
        K.IsParityConcentrated p := by
  simp only [CategoryTheory.isCohomologyParity_iff, isParityConcentrated_iff]
  refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact ((CochainComplex.ShiftSequence.shiftIso A n 0 n (add_zero n)).app K).isZero_iff

/-- Even concentration of `K` relative to degree-`0` homology is equivalent to
`K.IsEvenConcentrated`. -/
lemma isCohomologyEven_homologyFunctor_iff (K : CochainComplex A ℤ) :
    CategoryTheory.IsCohomologyEven
      (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0) K ↔
        K.IsEvenConcentrated :=
  isCohomologyParity_homologyFunctor_iff 0 K

/-- Odd concentration of `K` relative to degree-`0` homology is equivalent to
`K.IsOddConcentrated`. -/
lemma isCohomologyOdd_homologyFunctor_iff (K : CochainComplex A ℤ) :
    CategoryTheory.IsCohomologyOdd
      (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0) K ↔
        K.IsOddConcentrated :=
  isCohomologyParity_homologyFunctor_iff 1 K

/-- Shifting `K` by `d : ℤ` has parity `p` iff `K` has parity `p + (d : ZMod 2)`. -/
theorem isParityConcentrated_shift_iff (p : ZMod 2) (K : CochainComplex A ℤ) (d : ℤ) :
    (K⟦d⟧).IsParityConcentrated p ↔ K.IsParityConcentrated (p + (d : ZMod 2)) := by
  rw [← isCohomologyParity_homologyFunctor_iff, ← isCohomologyParity_homologyFunctor_iff,
    CategoryTheory.isCohomologyParity_shift_iff]

/-- Even shifts `K⟦2 * k⟧` preserve cochain parity-`p` concentration. -/
theorem isParityConcentrated_shift_two_mul_iff (p : ZMod 2) (K : CochainComplex A ℤ) (k : ℤ) :
    (K⟦2 * k⟧).IsParityConcentrated p ↔ K.IsParityConcentrated p := by
  rw [isParityConcentrated_shift_iff, zmod2_intCast_two_mul, add_zero]

/-- Shifting a parity-`p` concentrated cochain complex by `2 * k` preserves parity `p`. -/
lemma IsParityConcentrated.shift_two_mul {p : ZMod 2} {K : CochainComplex A ℤ}
    (hK : K.IsParityConcentrated p) (k : ℤ) : (K⟦2 * k⟧).IsParityConcentrated p :=
  (isParityConcentrated_shift_two_mul_iff p K k).mpr hK

/-- Odd shifts `K⟦2 * k + 1⟧` shift cochain parity concentration by `1 : ZMod 2`. -/
theorem isParityConcentrated_shift_two_mul_add_one_iff (p : ZMod 2) (K : CochainComplex A ℤ)
    (k : ℤ) : (K⟦2 * k + 1⟧).IsParityConcentrated p ↔ K.IsParityConcentrated (p + 1) := by
  rw [isParityConcentrated_shift_iff, zmod2_intCast_two_mul_add_one]

/-- Shifting a cochain complex by `1 : ℤ` shifts parity concentration by `1 : ZMod 2`. -/
theorem isParityConcentrated_shift_one_iff (p : ZMod 2) (K : CochainComplex A ℤ) :
    (K⟦(1 : ℤ)⟧).IsParityConcentrated p ↔ K.IsParityConcentrated (p + 1) := by
  rw [isParityConcentrated_shift_iff, Int.cast_one]

/-- Shifting a parity-`p` concentrated cochain complex by `1 : ℤ` yields parity `p + 1`. -/
lemma IsParityConcentrated.shift_one {p : ZMod 2} {K : CochainComplex A ℤ}
    (hK : K.IsParityConcentrated p) : (K⟦(1 : ℤ)⟧).IsParityConcentrated (p + 1) := by
  rw [isParityConcentrated_shift_one_iff, zmod2_add_self_cancel]; exact hK

/-- `K⟦1⟧` is even-concentrated if and only if `K` is odd-concentrated. -/
theorem isEvenConcentrated_shift_one_iff (K : CochainComplex A ℤ) :
    (K⟦(1 : ℤ)⟧).IsEvenConcentrated ↔ K.IsOddConcentrated := by
  rw [isEvenConcentrated_iff, isParityConcentrated_shift_one_iff, zero_add, isOddConcentrated_iff]

/-- `K⟦1⟧` is odd-concentrated if and only if `K` is even-concentrated. -/
theorem isOddConcentrated_shift_one_iff (K : CochainComplex A ℤ) :
    (K⟦(1 : ℤ)⟧).IsOddConcentrated ↔ K.IsEvenConcentrated := by
  rw [isOddConcentrated_iff, isParityConcentrated_shift_one_iff, isEvenConcentrated_iff]; rfl

/-- Shifting an even-concentrated cochain complex by `1 : ℤ` yields an odd-concentrated complex. -/
lemma IsEvenConcentrated.shift_one {K : CochainComplex A ℤ} (hK : K.IsEvenConcentrated) :
    (K⟦(1 : ℤ)⟧).IsOddConcentrated := (isOddConcentrated_shift_one_iff K).mpr hK

/-- Shifting an odd-concentrated cochain complex by `1 : ℤ` yields an even-concentrated complex. -/
lemma IsOddConcentrated.shift_one {K : CochainComplex A ℤ} (hK : K.IsOddConcentrated) :
    (K⟦(1 : ℤ)⟧).IsEvenConcentrated := (isEvenConcentrated_shift_one_iff K).mpr hK

/-- Shifting a cochain complex by `-1 : ℤ` shifts parity concentration by `1 : ZMod 2`. -/
theorem isParityConcentrated_shift_neg_one_iff (p : ZMod 2) (K : CochainComplex A ℤ) :
    (K⟦(-1 : ℤ)⟧).IsParityConcentrated p ↔ K.IsParityConcentrated (p + 1) := by
  rw [isParityConcentrated_shift_iff, zmod2_intCast_neg_one]

/-- Shifting a parity-`p` concentrated cochain complex by `-1 : ℤ` yields parity `p + 1`. -/
lemma IsParityConcentrated.shift_neg_one {p : ZMod 2} {K : CochainComplex A ℤ}
    (hK : K.IsParityConcentrated p) : (K⟦(-1 : ℤ)⟧).IsParityConcentrated (p + 1) := by
  rw [isParityConcentrated_shift_neg_one_iff, zmod2_add_self_cancel]; exact hK

/-- `K⟦-1⟧` is even-concentrated if and only if `K` is odd-concentrated. -/
lemma isEvenConcentrated_shift_neg_one_iff (K : CochainComplex A ℤ) :
    (K⟦(-1 : ℤ)⟧).IsEvenConcentrated ↔ K.IsOddConcentrated := by
  rw [isEvenConcentrated_iff, isParityConcentrated_shift_neg_one_iff, zero_add,
    isOddConcentrated_iff]

/-- `K⟦-1⟧` is odd-concentrated if and only if `K` is even-concentrated. -/
lemma isOddConcentrated_shift_neg_one_iff (K : CochainComplex A ℤ) :
    (K⟦(-1 : ℤ)⟧).IsOddConcentrated ↔ K.IsEvenConcentrated := by
  rw [isOddConcentrated_iff, isParityConcentrated_shift_neg_one_iff, isEvenConcentrated_iff]; rfl

/-- Zero cochain complexes are concentrated in every parity `p`. -/
lemma IsParityConcentrated.of_isZero (p : ZMod 2) {K : CochainComplex A ℤ} (hK : Limits.IsZero K) :
    K.IsParityConcentrated p :=
  (isCohomologyParity_homologyFunctor_iff p K).mp
    (CategoryTheory.IsCohomologyParity.of_isZero _ p hK)

/-- The zero cochain complex `0 : CochainComplex A ℤ` is concentrated in every parity `p`. -/
lemma isParityConcentrated_zero (p : ZMod 2) :
    (0 : CochainComplex A ℤ).IsParityConcentrated p :=
  IsParityConcentrated.of_isZero p (Limits.isZero_zero _)

/-- Cochain parity-`p` concentration transports along an isomorphism `K ≅ L`. -/
lemma IsParityConcentrated.of_iso {p : ZMod 2} {K L : CochainComplex A ℤ}
    (hK : K.IsParityConcentrated p) (e : K ≅ L) : L.IsParityConcentrated p :=
  (isCohomologyParity_homologyFunctor_iff p L).mp
    (((isCohomologyParity_homologyFunctor_iff p K).mpr hK).of_iso e)

/-- Isomorphic cochain complexes have the same parity concentration. -/
lemma isParityConcentrated_congr (p : ZMod 2) {K L : CochainComplex A ℤ} (e : K ≅ L) :
    K.IsParityConcentrated p ↔ L.IsParityConcentrated p :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Cochain parity-`p` concentration is closed under categorical retracts. -/
lemma IsParityConcentrated.of_retract {p : ZMod 2} {K L : CochainComplex A ℤ}
    (hL : L.IsParityConcentrated p) (r : Retract K L) : K.IsParityConcentrated p :=
  (isCohomologyParity_homologyFunctor_iff p K).mp
    (((isCohomologyParity_homologyFunctor_iff p L).mpr hL).of_retract r)

/-- A binary biproduct `K ⊞ L` of cochain complexes is concentrated in parity `p` if and only if
both `K` and `L` are concentrated in parity `p`. -/
theorem isParityConcentrated_biprod_iff (p : ZMod 2) (K L : CochainComplex A ℤ) :
    (K ⊞ L).IsParityConcentrated p ↔ K.IsParityConcentrated p ∧ L.IsParityConcentrated p := by
  rw [← isCohomologyParity_homologyFunctor_iff, ← isCohomologyParity_homologyFunctor_iff,
    ← isCohomologyParity_homologyFunctor_iff, CategoryTheory.isCohomologyParity_biprod_iff]

/-- Any chain map `f : K ⟶ L` from a parity-`p` concentrated cochain complex `K` to an
opposite-parity `p + 1` concentrated cochain complex `L` induces `0` on `n`-th cohomology for every
`n : ℤ`. -/
theorem IsParityConcentrated.homologyFunctor_map_eq_zero {p : ZMod 2} {K L : CochainComplex A ℤ}
    (hK : K.IsParityConcentrated p) (hL : L.IsParityConcentrated (p + 1))
    (f : K ⟶ L) (n : ℤ) :
    (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n).map f = 0 := by
  by_cases hn : (n : ZMod 2) = p
  · exact (hL n (hn ▸ zmod2_ne_add_one p)).isZero_homology.eq_of_tgt _ 0
  · exact (hK n hn).isZero_homology.eq_of_src _ 0

end Abelian

section DivisionRing

universe u v

/-- Over a division ring `K`, a cochain complex `C` of `K`-modules with finite-dimensional
cohomology in every degree is concentrated in parity `p` if and only if
`Module.finrank K (C.homology n) = 0` whenever `(n : ZMod 2) ≠ p`. -/
theorem isParityConcentrated_moduleCat_iff_finrank {K : Type u} [DivisionRing K] (p : ZMod 2)
    (C : CochainComplex (ModuleCat.{v} K) ℤ) [∀ n : ℤ, Module.Finite K (C.homology n)] :
    C.IsParityConcentrated p ↔
      ∀ n : ℤ, (n : ZMod 2) ≠ p → Module.finrank K (C.homology n) = 0 := by
  simp only [isParityConcentrated_iff]
  refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun _ ↦ by rw [Module.finrank, rank_subsingleton', map_zero], fun hFinrank ↦ ?_⟩
  have hlt : Module.rank K (C.homology n) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0_iff.mpr inferInstance
  rcases Cardinal.toNat_eq_zero.mp hFinrank with hZero | hInf
  · exact Module.subsingleton_of_rank_zero hZero
  · exact absurd hlt (not_lt.mpr hInf)

/-- The two-term cochain complex $0 \to K \times K \xrightarrow{\mathrm{fst}} K \to 0$ concentrated
in degrees `0` and `1` over a division ring `K`. -/
def twoTermProjComplex (K : Type u) [DivisionRing K] : CochainComplex (ModuleCat.{u} K) ℤ where
  X n :=
    if n = 0 then ModuleCat.of K (K × K)
    else if n = 1 then ModuleCat.of K K
    else ModuleCat.of K PUnit.{u + 1}
  d i j :=
    if hi : i = 0 then
      if hj : j = 1 then
        eqToHom (by simp [hi]) ≫ ModuleCat.ofHom (LinearMap.fst K K K) ≫ eqToHom (by simp [hj])
      else 0
    else 0
  shape i j hij := by
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 1
      · subst hj; rw [ComplexShape.up_Rel] at hij; exact absurd (zero_add (1 : ℤ)) hij
      · simp [hj]
    · simp [hi]
  d_comp_d' i j k _ _ := by
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 1
      · subst hj; simp
      · simp [hj]
    · simp [hi]

/-- Evaluation of the `(0, 1)` differential of `twoTermProjComplex K`. -/
lemma twoTermProjComplex_d_zero_one_def (K : Type u) [DivisionRing K] :
    (twoTermProjComplex K).d 0 1 = ModuleCat.ofHom (LinearMap.fst K K K) := by
  simp [twoTermProjComplex]

/-- The differential `d 0 1 : K × K ⟶ K` of `twoTermProjComplex K` is non-zero. -/
theorem twoTermProjComplex_d_zero_one_ne_zero (K : Type u) [DivisionRing K] :
    (twoTermProjComplex K).d 0 1 ≠ 0 := by
  rw [twoTermProjComplex_d_zero_one_def]
  intro h
  have h1 : (ModuleCat.ofHom (LinearMap.fst K K K)).hom ((1 : K), (0 : K)) = 0 := by rw [h]; rfl
  exact one_ne_zero h1

private lemma isZero_twoTermProjComplex_X_of_ne (K : Type u) [DivisionRing K] {n : ℤ}
    (h0 : n ≠ 0) (h1 : n ≠ 1) : Limits.IsZero ((twoTermProjComplex K).X n) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  dsimp [twoTermProjComplex]
  rw [ite_eq_right h0, ite_eq_right h1]
  infer_instance

/-- `twoTermProjComplex K` is exact in every degree `n ≠ 0`. -/
theorem twoTermProjComplex_exactAt_of_ne_zero (K : Type u) [DivisionRing K] {n : ℤ} (hn : n ≠ 0) :
    (twoTermProjComplex K).ExactAt n := by
  by_cases h1 : n = 1
  · subst h1
    rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x _
    refine ⟨((x : K), (0 : K)), ?_⟩
    change ((twoTermProjComplex K).d 0 1).hom ((x : K), (0 : K)) = x
    rw [twoTermProjComplex_d_zero_one_def]
    rfl
  · exact HomologicalComplex.ExactAt.of_isZero (isZero_twoTermProjComplex_X_of_ne K hn h1)

/-- Explicit `K`-linear equivalence identifying the degree-`0` cohomology of
`twoTermProjComplex K` with `K` via the second coordinate of `ker(fst) = {0} × K`. -/
noncomputable def twoTermProjComplexHomologyZeroEquiv (K : Type u) [DivisionRing K] :
    ↑((twoTermProjComplex K).homology 0) ≃ₗ[K] K := by
  let S : ShortComplex (ModuleCat.{u} K) := (twoTermProjComplex K).sc' (-1) 0 1
  let eIso : (twoTermProjComplex K).homology 0 ≅ S.moduleCatLeftHomologyData.H :=
    (ShortComplex.homologyFunctor (ModuleCat.{u} K)).mapIso
      ((twoTermProjComplex K).isoSc' (-1) 0 1 (by simp) (by simp)) ≪≫ S.moduleCatHomologyIso
  have hSub : Subsingleton S.X₁ := by
    change Subsingleton ((twoTermProjComplex K).X (-1))
    dsimp [twoTermProjComplex]
    infer_instance
  have hRangeBot : LinearMap.range S.moduleCatToCycles = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
  let eKer : LinearMap.ker (LinearMap.fst K K K) ≃ₗ[K] K :=
    { toFun := fun y ↦ y.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨(0, c), rfl⟩
      left_inv := fun ⟨⟨a, b⟩, ha⟩ ↦ Subtype.ext (Prod.ext (Eq.symm ha) rfl)
      right_inv := fun _ ↦ rfl }
  exact eIso.toLinearEquiv.trans ((Submodule.quotEquivOfEqBot _ hRangeBot).trans eKer)

/-- Every cohomology module of `twoTermProjComplex K` is finite-dimensional over `K`. -/
instance instModuleFiniteTwoTermProjComplexHomology (K : Type u) [DivisionRing K] (n : ℤ) :
    Module.Finite K ((twoTermProjComplex K).homology n) := by
  by_cases hn : n = 0
  · subst hn; exact Module.Finite.equiv (twoTermProjComplexHomologyZeroEquiv K).symm
  · have : Subsingleton ((twoTermProjComplex K).homology n) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (twoTermProjComplex_exactAt_of_ne_zero K hn).isZero_homology
    infer_instance

/-- The degree-`0` cohomology of `twoTermProjComplex K` has `K`-dimension `1`. -/
theorem finrank_twoTermProjComplex_homology_zero (K : Type u) [DivisionRing K] :
    Module.finrank K ((twoTermProjComplex K).homology 0) = 1 :=
  Module.nonempty_linearEquiv_iff_finrank_eq_one.mp
    ⟨(twoTermProjComplexHomologyZeroEquiv K).symm⟩

/-- `twoTermProjComplex K` is cohomologically concentrated in even degrees. -/
theorem isEvenConcentrated_twoTermProjComplex (K : Type u) [DivisionRing K] :
    (twoTermProjComplex K).IsEvenConcentrated := by
  rw [isEvenConcentrated_iff, isParityConcentrated_iff]
  exact fun n hn ↦ twoTermProjComplex_exactAt_of_ne_zero K (fun h0 ↦ hn (h0 ▸ Int.cast_zero))

/-- Shifting `twoTermProjComplex K` by `1 : ℤ` yields an odd-concentrated cochain complex. -/
theorem isOddConcentrated_twoTermProjComplex_shift_one (K : Type u) [DivisionRing K] :
    ((twoTermProjComplex K)⟦(1 : ℤ)⟧).IsOddConcentrated :=
  (isEvenConcentrated_twoTermProjComplex K).shift_one

/-- The shifted complex `(twoTermProjComplex K)⟦1⟧` is not even-concentrated. -/
theorem not_isEvenConcentrated_twoTermProjComplex_shift_one (K : Type u) [DivisionRing K] :
    ¬ ((twoTermProjComplex K)⟦(1 : ℤ)⟧).IsEvenConcentrated := by
  rw [isEvenConcentrated_shift_one_iff, isOddConcentrated_iff,
    isParityConcentrated_moduleCat_iff_finrank]
  intro h
  have h0 := h 0 (by rw [Int.cast_zero]; decide)
  rw [finrank_twoTermProjComplex_homology_zero] at h0
  exact one_ne_zero h0

/-- `twoTermProjComplex K` is not odd-concentrated. -/
theorem not_isOddConcentrated_twoTermProjComplex (K : Type u) [DivisionRing K] :
    ¬ (twoTermProjComplex K).IsOddConcentrated := by
  rw [← isEvenConcentrated_shift_one_iff]
  exact not_isEvenConcentrated_twoTermProjComplex_shift_one K

/-- Positive witness: `twoTermProjComplex K` is cohomologically even relative to degree-`0`
homology. -/
theorem isCohomologyEven_twoTermProjComplex (K : Type u) [DivisionRing K] :
    CategoryTheory.IsCohomologyEven
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) 0)
      (twoTermProjComplex K) :=
  (isCohomologyEven_homologyFunctor_iff (twoTermProjComplex K)).mpr
    (isEvenConcentrated_twoTermProjComplex K)

/-- Negative witness: `twoTermProjComplex K` is not cohomologically odd relative to degree-`0`
homology. -/
theorem not_isCohomologyOdd_twoTermProjComplex (K : Type u) [DivisionRing K] :
    ¬ CategoryTheory.IsCohomologyOdd
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) 0)
      (twoTermProjComplex K) := by
  rw [isCohomologyOdd_homologyFunctor_iff]
  exact not_isOddConcentrated_twoTermProjComplex K

/-- Positive witness: `(twoTermProjComplex K)⟦1⟧` is cohomologically odd relative to degree-`0`
homology. -/
theorem isCohomologyOdd_twoTermProjComplex_shift_one (K : Type u) [DivisionRing K] :
    CategoryTheory.IsCohomologyOdd
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) 0)
      ((twoTermProjComplex K)⟦(1 : ℤ)⟧) :=
  (isCohomologyOdd_homologyFunctor_iff ((twoTermProjComplex K)⟦(1 : ℤ)⟧)).mpr
    (isOddConcentrated_twoTermProjComplex_shift_one K)

/-- Negative witness: `(twoTermProjComplex K)⟦1⟧` is not cohomologically even relative to
degree-`0` homology. -/
theorem not_isCohomologyEven_twoTermProjComplex_shift_one (K : Type u) [DivisionRing K] :
    ¬ CategoryTheory.IsCohomologyEven
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) 0)
      ((twoTermProjComplex K)⟦(1 : ℤ)⟧) := by
  rw [isCohomologyEven_homologyFunctor_iff]
  exact not_isEvenConcentrated_twoTermProjComplex_shift_one K

end DivisionRing

end CochainComplex
