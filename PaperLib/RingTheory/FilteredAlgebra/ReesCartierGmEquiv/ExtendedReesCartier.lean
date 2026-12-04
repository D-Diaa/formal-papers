module

public import PaperLib.RingTheory.ReesAlgebra.Extended
public import PaperLib.AlgebraicGeometry.Prismatization.Prism
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality

import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Module.NatInt
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.Algebra.Polynomial.Laurent.Symmetric

/-!
# Extended Rees Algebras, Graded Torsion-Free Rees Modules, and `p`-Adic Completion Stability

Simpson--Rees correspondence for `ℤ`-filtered algebras and modules over `R`, generic `[t⁻¹]` and
special `t = 0` fiber identifications, and `p`-adic completion stability under bounded `p`-torsion,
all under standard Lean axioms (`extendedReesAlgebra_laurentPoly_subring`,
`filteredModule_extendedRees_tfFree_equiv`, `specialFiberRees_eq_associatedGraded_iso`).
-/

public section
open Polynomial DirectSum
open scoped DirectSum LaurentPolynomial TensorProduct Pointwise
namespace RingTheory.PrismNygaardReesSen
universe u v w

/-! ### Section 1: Multiplicative `ℤ`-Filtrations and Extended Rees Algebras -/
/-- A decreasing multiplicative `ℤ`-filtration on an `R`-algebra `A`. -/
@[ext] structure RingZFiltration (R : Type u) (A : Type v)
    [CommRing R] [CommRing A] [Algebra R A] where
  /-- Filtration pieces `F^i A`. -/ fil : ℤ → Submodule R A
  /-- Decreasing property `i ≤ j → F^j A ≤ F^i A`. -/ antitone : Antitone fil
  /-- Unit membership `1 ∈ F^0 A`. -/ one_mem_zero : (1 : A) ∈ fil 0
  /-- Multiplicativity `F^i A · F^j A ⊆ F^{i + j} A`. -/
  mul_mem : ∀ {i j : ℤ} {x y : A}, x ∈ fil i → y ∈ fil j → x * y ∈ fil (i + j)
namespace RingZFiltration
section
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
/-- Exhaustive `ℤ`-filtration condition `⨆ i, F^i A = ⊤`. -/
def IsExhaustive (F : RingZFiltration R A) : Prop := ⨆ i : ℤ, F.fil i = ⊤
@[simp] theorem isExhaustive_iff (F : RingZFiltration R A) : F.IsExhaustive ↔ ⨆ i, F.fil i = ⊤ :=
  Iff.rfl
theorem IsExhaustive.exists_mem {F : RingZFiltration R A} (hF : F.IsExhaustive) (x : A) :
    ∃ i : ℤ, x ∈ F.fil i :=
  (Submodule.mem_iSup_of_directed F.fil fun i j ↦
    ⟨min i j, F.antitone (min_le_left i j), F.antitone (min_le_right i j)⟩).mp
    (hF ▸ Submodule.mem_top)
/-- The `I`-adic multiplicative `ℤ`-filtration on `R`. -/
@[expose] def ofIdealAdic (I : Ideal R) : RingZFiltration R R where
  fil := I.extendedReesPiece; antitone := I.extendedReesPiece_antitone
  one_mem_zero := I.one_mem_extendedReesPiece_zero
  mul_mem hx hy := I.extendedReesPiece_mul_le _ _ (Ideal.mul_mem_mul hx hy)
@[simp] theorem ofIdealAdic_fil (I : Ideal R) (i : ℤ) :
    (ofIdealAdic I).fil i = I.extendedReesPiece i := rfl
theorem ofIdealAdic_isExhaustive (I : Ideal R) : (ofIdealAdic I).IsExhaustive :=
  eq_top_iff.mpr fun _ _ ↦ Submodule.mem_iSup_of_mem 0 (by simp)
end
/-- The trivial `ℤ`-filtration on `R`: `⊤` for `i ≤ 0` and `⊥` for `i > 0`. -/
def trivialZFiltration (R : Type u) [CommRing R] : RingZFiltration R R where
  fil i := if i ≤ 0 then ⊤ else ⊥
  antitone i j hij := by by_cases hj : j ≤ 0 <;> simp [hj, hij.trans]
  one_mem_zero := by simp
  mul_mem {i j _ _} hx hy := by
    by_cases hi : i ≤ 0 <;> [by_cases hj : j ≤ 0 <;> [simp [show i + j ≤ 0 by omega]; simp_all];
      simp_all]
@[simp] theorem trivialZFiltration_fil_of_pos (R : Type u) [CommRing R] {i : ℤ} (hi : 0 < i) :
    (trivialZFiltration R).fil i = ⊥ := ite_eq_right_iff.mpr fun h ↦ absurd hi (not_lt.mpr h)
end RingZFiltration

section ExtendedReesSubalgebra
open LaurentPolynomial (T T_apply T_add T_pow T_zero T_mul mul_T_assoc single_eq_C_mul_T isUnit_T)
open AddMonoidAlgebra (coeff_single coeff_mul_apply_left coeff_mul_single_apply
  single_mul_single sum_coeff_single)
section
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
/-- Extended Rees `R`-subalgebra `⨁_{i ∈ ℤ} F^i A · t^{-i} ⊆ A[t, t⁻¹]` with `t = T 1`. -/
@[expose] noncomputable def extendedReesSubalgebra (F : RingZFiltration R A) :
    Subalgebra R (LaurentPolynomial A) where
  carrier := { f | ∀ i : ℤ, f.coeff (-i) ∈ F.fil i }
  mul_mem' {f g} hf hg i := by
    rw [coeff_mul_apply_left]; refine Submodule.sum_mem _ fun k _ ↦ ?_
    simpa [show -k + (k + i) = i by omega] using F.mul_mem
      (by simpa using hf (-k) : f.coeff k ∈ F.fil (-k))
      (by simpa [add_comm] using hg (k + i) : g.coeff (-k + -i) ∈ F.fil (k + i))
  one_mem' i := by rw [← T_zero, T_apply]; split_ifs <;>
    [exact (show i = 0 by omega) ▸ F.one_mem_zero; exact zero_mem _]
  add_mem' hf hg i := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hf i) (hg i)
  zero_mem' _ := zero_mem _
  algebraMap_mem' r i := by
    change (LaurentPolynomial.C (algebraMap R A r)).coeff (-i) ∈ F.fil i
    rw [LaurentPolynomial.C_apply]; split_ifs <;>
      [exact (show i = 0 by omega) ▸ (Algebra.algebraMap_eq_smul_one (A := A) r).symm ▸
        (F.fil 0).smul_mem r F.one_mem_zero; exact zero_mem _]
@[simp] theorem mem_extendedReesAlgebra_iff {F : RingZFiltration R A} {f : LaurentPolynomial A} :
    f ∈ extendedReesSubalgebra F ↔ ∀ i : ℤ, f.coeff (-i) ∈ F.fil i := Iff.rfl
/-- The deformation parameter `t = T 1` in `extendedReesSubalgebra F`. -/
@[expose] noncomputable def extendedReesParam (F : RingZFiltration R A) :
    extendedReesSubalgebra F := ⟨T 1, fun i ↦ by
  rw [T_apply]; split_ifs <;>
    [exact (show i = -1 by omega) ▸ F.antitone (by omega) F.one_mem_zero; exact zero_mem _]⟩
@[simp] theorem coe_extendedReesParam (F : RingZFiltration R A) :
    (extendedReesParam F : LaurentPolynomial A) = T 1 := rfl
theorem isRegular_extendedReesParam (F : RingZFiltration R A) : IsRegular (extendedReesParam F) :=
  ⟨fun _ _ h ↦ Subtype.ext ((isUnit_T 1).mul_right_inj.mp (congrArg Subtype.val h)),
   fun _ _ h ↦ Subtype.ext ((isUnit_T 1).mul_left_inj.mp (congrArg Subtype.val h))⟩
/-- Homogeneous monomial `a · t^{-i}` in `extendedReesSubalgebra F`. -/
@[expose] noncomputable def extendedReesSingle (F : RingZFiltration R A) {i : ℤ} {a : A}
    (ha : a ∈ F.fil i) : extendedReesSubalgebra F := ⟨LaurentPolynomial.C a * T (-i), fun j ↦ by
  rw [← single_eq_C_mul_T, coeff_single, Finsupp.single_apply]
  split_ifs <;> [exact (show i = j by omega) ▸ ha; exact zero_mem _]⟩
@[simp] theorem coe_extendedReesSingle (F : RingZFiltration R A) {i : ℤ} {a : A}
    (ha : a ∈ F.fil i) :
    (extendedReesSingle F ha : LaurentPolynomial A) = LaurentPolynomial.C a * T (-i) := rfl
theorem extendedReesSingle_mul_single (F : RingZFiltration R A) {i j : ℤ} {a b : A}
    (ha : a ∈ F.fil i) (hb : b ∈ F.fil j) : extendedReesSingle F ha * extendedReesSingle F hb =
    extendedReesSingle F (show a * b ∈ F.fil (i + j) from F.mul_mem ha hb) := by
  apply Subtype.ext; simp only [Subalgebra.coe_mul, coe_extendedReesSingle, ← single_eq_C_mul_T,
    single_mul_single]; congr 1; omega
private lemma as_sum_support_extendedRees (F : RingZFiltration R A) (p : extendedReesSubalgebra F) :
    p = ∑ n ∈ (p : LaurentPolynomial A).coeff.support, extendedReesSingle F
      (by simpa using p.2 (-n)) := Subtype.ext <| by
  rw [AddSubmonoidClass.coe_finsetSum]; simp_rw [coe_extendedReesSingle, neg_neg,
    ← single_eq_C_mul_T]; exact (sum_coeff_single (p : LaurentPolynomial A)).symm
/-- Bridge isomorphism `extendedReesSubalgebra (ofIdealAdic I) ≃ₐ[R] extendedReesAlgebra I`. -/
noncomputable def ofIdealPowReesEquiv (I : Ideal R) :
    extendedReesSubalgebra (RingZFiltration.ofIdealAdic I) ≃ₐ[R] extendedReesAlgebra I :=
  let φ : extendedReesSubalgebra (RingZFiltration.ofIdealAdic I) →ₐ[R] extendedReesAlgebra I :=
    AlgHom.codRestrict (LaurentPolynomial.invert.toAlgHom.comp (extendedReesSubalgebra _).val) _
      fun p ↦ _root_.mem_extendedReesAlgebra_iff.mpr fun n ↦ by
        simpa [LaurentPolynomial.invert_apply] using p.2 n
  AlgEquiv.ofBijective φ ⟨fun _ _ h ↦ Subtype.ext (LaurentPolynomial.invert.injective
      (congrArg Subtype.val h)), fun p ↦ ⟨⟨LaurentPolynomial.invert (p : LaurentPolynomial R),
    fun i ↦ by simpa [LaurentPolynomial.invert_apply] using extendedReesAlgebra.coeff_mem p i⟩,
    Subtype.ext (LaurentPolynomial.involutive_invert _)⟩⟩
/-- Homogeneous degree-`n` `R`-submodule `{ C a * T n | a ∈ F.fil (-n) }`. -/
noncomputable def extendedReesGrade (F : RingZFiltration R A) (n : ℤ) :
    Submodule R (extendedReesSubalgebra F) :=
  Submodule.comap (extendedReesSubalgebra F).val.toLinearMap
    (Submodule.map (AddMonoidAlgebra.lsingle (R := R) n) (F.fil (-n)))
theorem mem_extendedReesGrade_iff {F : RingZFiltration R A} {n : ℤ} {p : extendedReesSubalgebra F} :
    p ∈ extendedReesGrade F n ↔
      ∃ a ∈ F.fil (-n), LaurentPolynomial.C a * T n = (p : LaurentPolynomial A) := by
  simp [extendedReesGrade, single_eq_C_mul_T]
scoped instance instGradedMonoidExtendedReesGrade (F : RingZFiltration R A) :
    SetLike.GradedMonoid (extendedReesGrade F) where
  one_mem := mem_extendedReesGrade_iff.mpr ⟨1, by simpa using F.one_mem_zero, by simp⟩
  mul_mem m n _ _ hf hg := by
    obtain ⟨a, ha, hfa⟩ := mem_extendedReesGrade_iff.mp hf
    obtain ⟨b, hb, hgb⟩ := mem_extendedReesGrade_iff.mp hg
    exact mem_extendedReesGrade_iff.mpr ⟨a * b, (by omega : -m + -n = -(m + n)) ▸ F.mul_mem ha hb,
      by rw [Subalgebra.coe_mul, ← hfa, ← hgb, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
        ← single_eq_C_mul_T, single_mul_single]⟩
/-- Internal `ℤ`-graded direct-sum decomposition of `extendedReesSubalgebra F`. -/
theorem isInternal_extendedReesGrade (F : RingZFiltration R A) :
    DirectSum.IsInternal (extendedReesGrade F) := by
  classical
  let dec (p : extendedReesSubalgebra F) : ⨁ n : ℤ, extendedReesGrade F n :=
    ∑ n ∈ (p : LaurentPolynomial A).coeff.support, DirectSum.of _ n
      ⟨extendedReesSingle F (by simpa using p.2 (-n)),
        mem_extendedReesGrade_iff.mpr ⟨_, by simpa using p.2 (-n), by simp⟩⟩
  have hdec (p : extendedReesSubalgebra F) (n : ℤ) : ((dec p n : extendedReesSubalgebra F) :
      LaurentPolynomial A) = LaurentPolynomial.C ((p : LaurentPolynomial A).coeff n) * T n := by
    rw [show dec p = _ from rfl, DFinsupp.finsetSum_apply]; simp_rw [DirectSum.of_apply]
    rw [Finset.sum_dite_eq']; split_ifs with h <;> simp [*, Finsupp.notMem_support_iff.mp]
  refine Function.bijective_iff_has_inverse.mpr ⟨dec, fun x ↦ ?_, fun p ↦ ?_⟩
  · ext n : 1; apply Subtype.ext; apply Subtype.ext; rw [hdec]
    induction x using DirectSum.induction_on with
    | zero => simp
    | of m y =>
      obtain ⟨w, _, hya⟩ := mem_extendedReesGrade_iff.mp y.2
      rw [DirectSum.coeAddMonoidHom_of, DirectSum.of_apply]; split_ifs with h
      · subst h; rw [← hya]; simp [← single_eq_C_mul_T]
      · have h0 : (LaurentPolynomial.C w * T m).coeff n = 0 := by
          rw [← single_eq_C_mul_T, coeff_single, Finsupp.single_apply,
            ite_eq_right_iff.mpr fun hmn ↦ absurd hmn h]
        rw [← hya, h0, map_zero, zero_mul]; rfl
    | add _ _ hx hy => simp [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, add_mul, hx, hy]
  · rw [show dec p = _ from rfl, map_sum]; simp_rw [DirectSum.coeAddMonoidHom_of]
    exact (as_sum_support_extendedRees F p).symm
end
/-- Extended Rees algebra of the trivial `ℤ`-filtration on `R` is isomorphic to `R[X]`. -/
noncomputable def trivialZFiltrationReesEquivPoly (R : Type u) [CommRing R] :
    extendedReesSubalgebra (RingZFiltration.trivialZFiltration R) ≃ₐ[R] Polynomial R :=
  let φ := Polynomial.aeval (extendedReesParam (RingZFiltration.trivialZFiltration R))
  have hcomp : (extendedReesSubalgebra (RingZFiltration.trivialZFiltration R)).val.comp φ =
      Polynomial.toLaurentAlg := Polynomial.algHom_ext <| by
    simp [φ, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X]
  (AlgEquiv.ofBijective φ ⟨fun p q h ↦ Polynomial.toLaurent_injective <| by
      have hv := congrArg Subtype.val h
      change (extendedReesSubalgebra _).val (φ p) = (extendedReesSubalgebra _).val (φ q) at hv
      simpa [← AlgHom.comp_apply, hcomp, Polynomial.toLaurentAlg_apply] using hv,
    fun p ↦ by
      obtain ⟨p₀, hp₀⟩ := TauCeti.exists_toLaurent_eq_iff.mpr fun n hn ↦ by
        have h := p.2 (-n); rw [neg_neg, RingZFiltration.trivialZFiltration_fil_of_pos R (by omega)]
          at h; simpa using h
      exact ⟨p₀, Subtype.ext ((AlgHom.congr_fun hcomp p₀).trans hp₀)⟩⟩).symm
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
/-- When `F` is exhaustive, inverting `t` recovers `LaurentPolynomial A`. -/
theorem isLocalization_away_extendedReesParam_of_exhaustive (F : RingZFiltration R A)
    (hF : F.IsExhaustive) : IsLocalization.Away (extendedReesParam F) (LaurentPolynomial A) := by
  classical
  refine IsLocalization.Away.mk (extendedReesParam F)
    (by rw [Subalgebra.algebraMap_apply, coe_extendedReesParam]; exact isUnit_T 1) (fun s ↦ ?_)
    (fun _ _ hab ↦ ⟨0, by rw [Subtype.ext hab]⟩)
  choose idx hidx using fun n : ℤ ↦ hF.exists_mem (s.coeff n)
  let k : ℕ := s.coeff.support.sup fun n ↦ (-n - idx n).toNat
  refine ⟨k, ⟨s * T (k : ℤ), fun i ↦ ?_⟩, by simp [Subalgebra.algebraMap_apply, T_pow]⟩
  rw [T, coeff_mul_single_apply, mul_one, show -i + -(k : ℤ) = -i - k by omega]
  by_cases hsupp : -i - (k : ℤ) ∈ s.coeff.support
  · exact F.antitone (by have := Finset.le_sup (f := fun n ↦ (-n - idx n).toNat) hsupp; omega)
      (hidx _)
  · rw [Finsupp.notMem_support_iff.mp hsupp]; exact zero_mem _
namespace RingZFiltration
/-- The `i`-th graded piece `F^i A / F^{i+1} A`. -/
abbrev GradedPiece (F : RingZFiltration R A) (i : ℤ) : Type v :=
  F.fil i ⧸ Submodule.comap (F.fil i).subtype (F.fil (i + 1))
/-- Canonical projection `F^i A →ₗ[R] F.GradedPiece i`. -/
@[expose] def gradedMk (F : RingZFiltration R A) (i : ℤ) : F.fil i →ₗ[R] F.GradedPiece i :=
  Submodule.mkQ (Submodule.comap (F.fil i).subtype (F.fil (i + 1)))
@[simp] theorem gradedMk_eq_zero_iff (F : RingZFiltration R A) (i : ℤ) (x : F.fil i) :
    F.gradedMk i x = 0 ↔ (x : A) ∈ F.fil (i + 1) := Submodule.Quotient.mk_eq_zero _
/-- Graded bilinear multiplication on `F.GradedPiece`. -/
@[expose] def gradedPieceMul (F : RingZFiltration R A) {i j : ℤ} :
    F.GradedPiece i →ₗ[R] F.GradedPiece j →ₗ[R] F.GradedPiece (i + j) :=
  let b : F.fil i →ₗ[R] F.fil j →ₗ[R] F.GradedPiece (i + j) :=
    LinearMap.mk₂ R (fun x y ↦ F.gradedMk (i + j) ⟨x.1 * y.1, F.mul_mem x.2 y.2⟩)
      (fun _ _ _ ↦ by rw [← map_add]; exact congrArg _ (Subtype.ext (add_mul ..)))
      (fun r _ _ ↦ by rw [← map_smul]; exact congrArg _ (Subtype.ext (smul_mul_assoc r ..)))
      (fun _ _ _ ↦ by rw [← map_add]; exact congrArg _ (Subtype.ext (mul_add ..)))
      (fun r _ _ ↦ by rw [← map_smul]; exact congrArg _ (Subtype.ext (mul_smul_comm r ..)))
  Submodule.liftQ _ ((Submodule.liftQ _ b.flip fun y hy ↦ by
    rw [LinearMap.mem_ker]; ext x
    simpa [b] using (by omega : i + (j + 1) = i + j + 1) ▸ F.mul_mem x.2 hy).flip) fun x hx ↦ by
    rw [LinearMap.mem_ker]; refine LinearMap.ext fun y ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (F.gradedMk_eq_zero_iff ..).mpr
      ((show i + 1 + j = i + j + 1 by omega) ▸ F.mul_mem hx y.2)
@[simp] theorem gradedPieceMul_mk (F : RingZFiltration R A) {i j : ℤ} (x : F.fil i) (y : F.fil j) :
    F.gradedPieceMul (F.gradedMk i x) (F.gradedMk j y) =
      F.gradedMk (i + j) ⟨x.1 * y.1, F.mul_mem x.2 y.2⟩ := rfl
private lemma gradedMk_heq (F : RingZFiltration R A) {m n : ℤ} (h : m = n) {a b : A} (hab : a = b)
    (ha : a ∈ F.fil m) (hb : b ∈ F.fil n) :
    HEq (F.gradedMk m ⟨a, ha⟩) (F.gradedMk n ⟨b, hb⟩) := by subst h; subst hab; rfl
private lemma gradedPiece_sig (F : RingZFiltration R A) {m n : ℤ} (h : m = n) {a b : A}
    (hab : a = b) (ha : a ∈ F.fil m) (hb : b ∈ F.fil n) :
    (⟨m, F.gradedMk m ⟨a, ha⟩⟩ : Σ i, F.GradedPiece i) = ⟨n, F.gradedMk n ⟨b, hb⟩⟩ :=
  Sigma.ext h (gradedMk_heq F h hab ha hb)
/-- Scoped graded `One` on `F.GradedPiece`. -/
scoped instance instGOneGradedPiece (F : RingZFiltration R A) :
    GradedMonoid.GOne F.GradedPiece where one := F.gradedMk 0 ⟨1, F.one_mem_zero⟩
/-- Scoped graded `Mul` on `F.GradedPiece`. -/
scoped instance instGMulGradedPiece (F : RingZFiltration R A) :
    GradedMonoid.GMul F.GradedPiece where mul a b := F.gradedPieceMul a b
/-- Scoped graded `CommRing` structure on `F.GradedPiece`. -/
scoped instance instGCommRingGradedPiece (F : RingZFiltration R A) :
    DirectSum.GCommRing F.GradedPiece where
  one_mul := fun ⟨_, x⟩ ↦ Submodule.Quotient.induction_on _ x fun x ↦ by
    exact gradedPiece_sig F (zero_add _) (one_mul x.1) _ x.2
  mul_one := fun ⟨_, x⟩ ↦ Submodule.Quotient.induction_on _ x fun x ↦ by
    exact gradedPiece_sig F (add_zero _) (mul_one x.1) _ x.2
  mul_assoc := fun ⟨_, x⟩ ⟨_, y⟩ ⟨_, z⟩ ↦ Submodule.Quotient.induction_on _ x fun x ↦
    Submodule.Quotient.induction_on _ y fun y ↦ Submodule.Quotient.induction_on _ z fun z ↦ by
      exact gradedPiece_sig F (add_assoc ..) (mul_assoc x.1 y.1 z.1) _ _
  mul_comm := fun ⟨_, x⟩ ⟨_, y⟩ ↦ Submodule.Quotient.induction_on _ x fun x ↦
    Submodule.Quotient.induction_on _ y fun y ↦ by
      exact gradedPiece_sig F (add_comm ..) (mul_comm x.1 y.1) _ _
  mul_zero a := map_zero (F.gradedPieceMul a)
  zero_mul _ := by change F.gradedPieceMul 0 _ = 0; simp
  mul_add a := map_add (F.gradedPieceMul a)
  add_mul a b c := by
    change F.gradedPieceMul (a + b) c = F.gradedPieceMul a c + F.gradedPieceMul b c; simp
  natCast n := n • F.gradedMk 0 ⟨1, F.one_mem_zero⟩; natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n; intCast z := z • F.gradedMk 0 ⟨1, F.one_mem_zero⟩
  intCast_ofNat n := natCast_zsmul _ n; intCast_negSucc_ofNat n := negSucc_zsmul _ n
/-- Scoped graded `Semiring` structure on `F.GradedPiece`. -/
scoped instance instGSemiringGradedPiece (F : RingZFiltration R A) :
    DirectSum.GSemiring F.GradedPiece := (instGCommRingGradedPiece F).toGSemiring
/-- Scoped graded `R`-algebra structure on `F.GradedPiece`. -/
scoped instance instGAlgebraGradedPiece (F : RingZFiltration R A) :
    DirectSum.GAlgebra R F.GradedPiece where
  toFun := ⟨⟨fun r ↦ r • F.gradedMk 0 ⟨1, F.one_mem_zero⟩, zero_smul R _⟩, fun r s ↦ add_smul r s _⟩
  map_one := one_smul R _
  map_mul r s := by
    change (⟨0, (r * s) • F.gradedMk 0 ⟨1, F.one_mem_zero⟩⟩ : Σ i, F.GradedPiece i) =
      ⟨0 + 0, F.gradedPieceMul (r • F.gradedMk 0 ⟨1, F.one_mem_zero⟩)
        (s • F.gradedMk 0 ⟨1, F.one_mem_zero⟩)⟩
    rw [map_smul, map_smul, LinearMap.smul_apply, gradedPieceMul_mk, smul_smul, mul_comm s r,
      ← map_smul, ← map_smul]; exact gradedPiece_sig F (add_zero 0).symm (by simp) _ _
  commutes r := fun ⟨i, y⟩ ↦ Submodule.Quotient.induction_on _ y fun y ↦ by
    change (⟨0 + i, F.gradedPieceMul (r • F.gradedMk 0 ⟨1, F.one_mem_zero⟩) (F.gradedMk i y)⟩ :
      Σ j, F.GradedPiece j) = ⟨i + 0, F.gradedPieceMul (F.gradedMk i y)
        (r • F.gradedMk 0 ⟨1, F.one_mem_zero⟩)⟩
    rw [map_smul, LinearMap.smul_apply, map_smul, gradedPieceMul_mk, gradedPieceMul_mk,
      ← map_smul, ← map_smul]; exact gradedPiece_sig F (add_comm 0 i) (by simp) _ _
  smul_def r := fun ⟨i, y⟩ ↦ Submodule.Quotient.induction_on _ y fun y ↦ by
    change (⟨i, r • F.gradedMk i y⟩ : Σ j, F.GradedPiece j) =
      ⟨0 + i, F.gradedPieceMul (r • F.gradedMk 0 ⟨1, F.one_mem_zero⟩) (F.gradedMk i y)⟩
    rw [map_smul, LinearMap.smul_apply, gradedPieceMul_mk, ← map_smul, ← map_smul]
    exact gradedPiece_sig F (zero_add i).symm (by simp) _ _
end RingZFiltration
open RingZFiltration (instGCommRingGradedPiece instGAlgebraGradedPiece gradedMk_heq)
/-- The `ℤ`-graded associated graded `R`-algebra `⨁_{i ∈ ℤ} F^i A / F^{i+1} A`. -/
abbrev AssociatedGradedZ (F : RingZFiltration R A) : Type v := ⨁ i : ℤ, F.GradedPiece i
/-- Homogeneous element in `AssociatedGradedZ F` represented by `a ∈ F.fil i`. -/
@[expose] noncomputable def AssociatedGradedZ.mk (F : RingZFiltration R A) (i : ℤ) (a : A)
    (ha : a ∈ F.fil i) : AssociatedGradedZ F := DirectSum.of F.GradedPiece i (F.gradedMk i ⟨a, ha⟩)
theorem AssociatedGradedZ.mk_mul_mk (F : RingZFiltration R A) {i j : ℤ} {a b : A}
    (ha : a ∈ F.fil i) (hb : b ∈ F.fil j) : let _ := instGCommRingGradedPiece F
    AssociatedGradedZ.mk F i a ha * AssociatedGradedZ.mk F j b hb =
      AssociatedGradedZ.mk F (i + j) (a * b) (F.mul_mem ha hb) := by
  let _ := instGCommRingGradedPiece F; dsimp only
  rw [AssociatedGradedZ.mk, AssociatedGradedZ.mk, DirectSum.of_mul_of]
  exact congrArg (DirectSum.of F.GradedPiece (i + j)) (F.gradedPieceMul_mk ⟨a, ha⟩ ⟨b, hb⟩)
private noncomputable def toAssociatedGradedZFun (F : RingZFiltration R A)
    (p : extendedReesSubalgebra F) : AssociatedGradedZ F :=
  ∑ n ∈ (p : LaurentPolynomial A).coeff.support,
    AssociatedGradedZ.mk F (-n) ((p : LaurentPolynomial A).coeff n) (by simpa using p.2 (-n))
private lemma toAssociatedGradedZFun_apply (F : RingZFiltration R A)
    (p : extendedReesSubalgebra F) (i : ℤ) : toAssociatedGradedZFun F p i =
      F.gradedMk i ⟨(p : LaurentPolynomial A).coeff (-i), p.2 i⟩ := by
  classical
  rw [toAssociatedGradedZFun, DFinsupp.finsetSum_apply]
  simp_rw [AssociatedGradedZ.mk, DirectSum.of_apply]
  by_cases hmem : -i ∈ (p : LaurentPolynomial A).coeff.support
  · rw [Finset.sum_eq_single (-i)
      (fun n _ hne ↦ by split_ifs <;> [exact absurd (by omega : n = -i) hne; rfl])
      (fun hnot ↦ absurd hmem hnot), dite_eq_left (neg_neg i)]
    exact eq_of_heq ((eqRec_heq _ _).trans (gradedMk_heq F (neg_neg i) rfl _ _))
  · refine (Finset.sum_eq_zero fun n hn ↦ by
      split_ifs <;> [exact absurd (by omega : n = -i) (fun h' ↦ hmem (h' ▸ hn)); rfl]).trans
      ((congrArg (F.gradedMk i) (Subtype.ext (Finsupp.notMem_support_iff.mp hmem))).trans
        (map_zero _)).symm
private lemma toAssociatedGradedZFun_single (F : RingZFiltration R A) {i : ℤ} {a : A}
    (ha : a ∈ F.fil i) :
    toAssociatedGradedZFun F (extendedReesSingle F ha) = AssociatedGradedZ.mk F i a ha :=
  DirectSum.ext fun j ↦ by
    rw [toAssociatedGradedZFun_apply, AssociatedGradedZ.mk, DirectSum.of_apply]; split_ifs with hij
    · subst hij; exact eq_of_heq (gradedMk_heq F rfl
        (by simp [coe_extendedReesSingle, ← single_eq_C_mul_T]) _ _)
    · have hcoe : ((extendedReesSingle F ha : LaurentPolynomial A)).coeff (-j) = 0 := by
        rw [coe_extendedReesSingle, ← single_eq_C_mul_T, coeff_single, Finsupp.single_apply,
          ite_eq_right_iff.mpr fun _ ↦ absurd (by omega) hij]
      exact (congrArg (F.gradedMk j) (Subtype.ext hcoe)).trans (map_zero _)
/-- The special-fiber `R`-algebra homomorphism setting `t = 0`. -/
noncomputable def toAssociatedGradedZ (F : RingZFiltration R A) :
    let _ := instGCommRingGradedPiece F; let _ := instGAlgebraGradedPiece F
    extendedReesSubalgebra F →ₐ[R] AssociatedGradedZ F :=
  let _ := instGCommRingGradedPiece F; let _ := instGAlgebraGradedPiece F
  have hadd : ∀ p q, toAssociatedGradedZFun F (p + q) =
      toAssociatedGradedZFun F p + toAssociatedGradedZFun F q := fun p q ↦ DirectSum.ext fun i ↦ by
    simp [toAssociatedGradedZFun_apply, ← map_add]
  { toFun := toAssociatedGradedZFun F, map_zero' := by ext i; simp [toAssociatedGradedZFun_apply]
    map_add' := hadd
    map_one' := by
      rw [show (1 : extendedReesSubalgebra F) = extendedReesSingle F F.one_mem_zero from
        Subtype.ext (by simp), toAssociatedGradedZFun_single, AssociatedGradedZ.mk,
        DirectSum.one_def]; rfl
    map_mul' := fun p q ↦ by
      let φ : extendedReesSubalgebra F →+ AssociatedGradedZ F :=
        ⟨⟨toAssociatedGradedZFun F, by ext i; simp [toAssociatedGradedZFun_apply]⟩, hadd⟩
      change φ (p * q) = φ p * φ q
      rw [as_sum_support_extendedRees F p, as_sum_support_extendedRees F q, Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change toAssociatedGradedZFun F (extendedReesSingle F _ * extendedReesSingle F _) =
        toAssociatedGradedZFun F (extendedReesSingle F _) *
        toAssociatedGradedZFun F (extendedReesSingle F _)
      rw [extendedReesSingle_mul_single, toAssociatedGradedZFun_single,
        toAssociatedGradedZFun_single, toAssociatedGradedZFun_single, AssociatedGradedZ.mk_mul_mk]
    commutes' := fun r ↦ by
      rw [show algebraMap R (extendedReesSubalgebra F) r = extendedReesSingle F (show
            algebraMap R A r ∈ F.fil 0 from (Algebra.algebraMap_eq_smul_one (A := A) r).symm ▸
              (F.fil 0).smul_mem r F.one_mem_zero) from Subtype.ext (by simp),
        toAssociatedGradedZFun_single, DirectSum.algebraMap_apply]
      refine congrArg (DirectSum.of F.GradedPiece 0) ?_
      change F.gradedMk 0 _ = r • F.gradedMk 0 ⟨1, F.one_mem_zero⟩
      rw [← map_smul]; exact congrArg (F.gradedMk 0)
        (Subtype.ext (Algebra.algebraMap_eq_smul_one r)) }
theorem mem_span_extendedReesParam_iff (F : RingZFiltration R A) (p : extendedReesSubalgebra F) :
    p ∈ Ideal.span {extendedReesParam F} ↔
      ∀ i : ℤ, (p : LaurentPolynomial A).coeff (-i) ∈ F.fil (i + 1) := by
  rw [Ideal.mem_span_singleton]; refine ⟨fun ⟨q, hq⟩ i ↦ ?_, fun hp ↦ ?_⟩
  · subst hq; convert q.2 (i + 1) using 1
    rw [Subalgebra.coe_mul, coe_extendedReesParam, T_mul, T, coeff_mul_single_apply, mul_one]
    congr 1; omega
  · refine ⟨⟨(p : LaurentPolynomial A) * T (-1), fun j ↦ ?_⟩, Subtype.ext ?_⟩
    · rw [T, coeff_mul_single_apply, mul_one, show -j + -(-1 : ℤ) = -(j - 1) by omega]
      simpa using hp (j - 1)
    · rw [Subalgebra.coe_mul, coe_extendedReesParam, T_mul, mul_T_assoc,
        show (-1 : ℤ) + 1 = 0 by omega, T_zero, mul_one]
/-- Special fiber `t = 0` of `extendedReesSubalgebra F` is isomorphic to `AssociatedGradedZ F`. -/
noncomputable def specialFiberReesAlgebraIso (F : RingZFiltration R A) :
    let _ := instGCommRingGradedPiece F; let _ := instGAlgebraGradedPiece F
    (extendedReesSubalgebra F ⧸ Ideal.span {extendedReesParam F}) ≃ₐ[R] AssociatedGradedZ F :=
  let _ := instGCommRingGradedPiece F; let _ := instGAlgebraGradedPiece F
  have hker : RingHom.ker (toAssociatedGradedZ F) = Ideal.span {extendedReesParam F} := by
    ext p; rw [RingHom.mem_ker, mem_span_extendedReesParam_iff]
    change toAssociatedGradedZFun F p = 0 ↔ _
    simp [DirectSum.ext_iff, toAssociatedGradedZFun_apply, F.gradedMk_eq_zero_iff]
  have hsurj : Function.Surjective (toAssociatedGradedZ F) := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of _ x => obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
                exact ⟨extendedReesSingle F ha, toAssociatedGradedZFun_single F ha⟩
    | add _ _ hx hy => obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, map_add _ p q⟩
  (Ideal.quotientEquivAlgOfEq R hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
/-- Summary theorem for multiplicative `ℤ`-filtrations and extended Rees `R[t]`-algebras. -/
theorem extendedReesAlgebra_laurentPoly_subring (F : RingZFiltration R A) :
    let _ := instGCommRingGradedPiece F; let _ := instGAlgebraGradedPiece F
    (∀ f : LaurentPolynomial A, f ∈ extendedReesSubalgebra F ↔ ∀ i : ℤ, f.coeff (-i) ∈ F.fil i) ∧
      IsRegular (extendedReesParam F) ∧ DirectSum.IsInternal (extendedReesGrade F) ∧
      Nonempty (extendedReesSubalgebra (RingZFiltration.trivialZFiltration R) ≃ₐ[R] Polynomial R) ∧
      (F.IsExhaustive → IsLocalization.Away (extendedReesParam F) (LaurentPolynomial A)) ∧
      Nonempty ((extendedReesSubalgebra F ⧸ Ideal.span {extendedReesParam F}) ≃ₐ[R]
        AssociatedGradedZ F) :=
  ⟨fun _ ↦ mem_extendedReesAlgebra_iff, isRegular_extendedReesParam F,
    isInternal_extendedReesGrade F, ⟨trivialZFiltrationReesEquivPoly R⟩,
    fun hF ↦ isLocalization_away_extendedReesParam_of_exhaustive F hF,
    ⟨specialFiberReesAlgebraIso F⟩⟩
end ExtendedReesSubalgebra

/-! ### Section 2: Simpson--Rees Symmetric Monoidal Equivalence -/

section SimpsonRees
/-- An exhaustive decreasing `ℤ`-filtered `R`-module `(M, F^• M)`. -/
structure ExhaustiveFilteredModule (R : Type u) [CommRing R] where
  /-- Underlying carrier type of the filtered module. -/
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  /-- Decreasing `ℤ`-filtration `F^i M ≤ M`. -/ fil : ℤ → Submodule R carrier
  /-- Decreasing property `i ≤ j → F^j M ≤ F^i M`. -/ antitone : Antitone fil
  /-- Exhaustiveness `⨆ i : ℤ, F^i M = ⊤`. -/ exhaustive : ⨆ i : ℤ, fil i = ⊤
attribute [instance] ExhaustiveFilteredModule.addCommGroup ExhaustiveFilteredModule.module
namespace ExhaustiveFilteredModule
section
variable {R : Type u} [CommRing R]
/-- Separated filtered module condition `⨅ i, F^i M = ⊥`. -/
def IsSeparated (M : ExhaustiveFilteredModule R) : Prop := ⨅ i : ℤ, M.fil i = ⊥
@[simp] theorem isSeparated_iff (M : ExhaustiveFilteredModule R) :
    M.IsSeparated ↔ ⨅ i : ℤ, M.fil i = ⊥ := Iff.rfl
theorem exists_mem (M : ExhaustiveFilteredModule R) (x : M.carrier) : ∃ i : ℤ, x ∈ M.fil i :=
  (Submodule.mem_iSup_of_directed M.fil fun i j ↦
    ⟨min i j, M.antitone (min_le_left i j), M.antitone (min_le_right i j)⟩).mp
    (M.exhaustive ▸ Submodule.mem_top)
/-- Associated graded piece `F^i M / F^{i+1} M`. -/
abbrev GradedPiece (M : ExhaustiveFilteredModule R) (i : ℤ) : Type v :=
  M.fil i ⧸ Submodule.comap (M.fil i).subtype (M.fil (i + 1))
/-- Associated graded `R`-module `⨁_{i ∈ ℤ} M.GradedPiece i`. -/
abbrev AssociatedGraded (M : ExhaustiveFilteredModule R) : Type v := ⨁ i : ℤ, M.GradedPiece i
end
/-- The monoidal unit `(R, F^•_triv R)`. -/
@[expose, reducible] def unit (R : Type u) [CommRing R] : ExhaustiveFilteredModule R where
  carrier := R; fil i := if i ≤ 0 then ⊤ else ⊥
  antitone i j hij := by by_cases hj : j ≤ 0 <;> simp [hj, hij.trans]
  exhaustive := by rw [eq_top_iff]; exact fun _ _ ↦ Submodule.mem_iSup_of_mem 0 (by simp)
theorem unit_fil_of_nonpos (R : Type u) [CommRing R] {i : ℤ} (hi : i ≤ 0) :
    (unit R).fil i = ⊤ := ite_eq_left_iff.mpr fun h ↦ absurd hi h
@[simp] theorem unit_fil_of_pos (R : Type u) [CommRing R] {i : ℤ} (hi : 0 < i) :
    (unit R).fil i = ⊥ := ite_eq_right_iff.mpr fun h ↦ absurd hi (not_lt.mpr h)
end ExhaustiveFilteredModule
/-- A `ℤ`-graded `t`-torsion-free `R[t]`-module `(N_i, tMap i : N_{i+1} → N_i)`. -/
structure GradedTorsionFreeReesModule (R : Type u) [CommRing R] where
  /-- Degree-`i` graded piece `N_i`. -/ piece : ℤ → Type v
  [addCommGroup : ∀ i : ℤ, AddCommGroup (piece i)]
  [module : ∀ i : ℤ, Module R (piece i)]
  /-- Degree-`(-1)` shift map `N_{i+1} →ₗ[R] N_i`. -/ tMap (i : ℤ) : piece (i + 1) →ₗ[R] piece i
  /-- `t`-torsion-freeness. -/ tMap_injective : ∀ i : ℤ, Function.Injective (tMap i)
attribute [instance] GradedTorsionFreeReesModule.addCommGroup GradedTorsionFreeReesModule.module
variable {R : Type u} [CommRing R]
/-- Filtration-preserving `R`-linear morphism `M₁ → M₂`. -/
@[ext] structure FilteredModHom (M₁ M₂ : ExhaustiveFilteredModule R) where
  /-- Underlying `R`-linear map. -/ toLinearMap : M₁.carrier →ₗ[R] M₂.carrier
  /-- Preservation `F^i M₁ ⊆ F^i M₂`. -/
  map_fil' : ∀ (i : ℤ) {x : M₁.carrier}, x ∈ M₁.fil i → toLinearMap x ∈ M₂.fil i
/-- Bundled filtered `R`-linear isomorphism `M₁ ≃ M₂`. -/
structure FilteredModEquiv (M₁ M₂ : ExhaustiveFilteredModule R) where
  /-- Underlying `R`-linear equivalence. -/ toLinearEquiv : M₁.carrier ≃ₗ[R] M₂.carrier
  /-- Exact preservation `toLinearEquiv x ∈ F^i M₂ ↔ x ∈ F^i M₁`. -/
  map_fil_iff' : ∀ (i : ℤ) (x : M₁.carrier), toLinearEquiv x ∈ M₂.fil i ↔ x ∈ M₁.fil i
/-- Restriction of a filtered morphism `f` to degree `i`. -/
@[expose] def FilteredModHom.restrictPiece {M₁ M₂ : ExhaustiveFilteredModule R}
    (f : FilteredModHom M₁ M₂) (i : ℤ) : M₁.fil i →ₗ[R] M₂.fil i where
  toFun x := ⟨f.toLinearMap x.1, f.map_fil' i x.2⟩
  map_add' _ _ := Subtype.ext (f.toLinearMap.map_add _ _)
  map_smul' _ _ := Subtype.ext (f.toLinearMap.map_smul _ _)
namespace FilteredModEquiv
/-- Reflexive filtered equivalence. -/
@[expose] def refl (M : ExhaustiveFilteredModule R) : FilteredModEquiv M M :=
  ⟨LinearEquiv.refl R M.carrier, fun _ _ ↦ Iff.rfl⟩
/-- Inverse filtered equivalence. -/
@[expose] def symm {M₁ M₂ : ExhaustiveFilteredModule R} (e : FilteredModEquiv M₁ M₂) :
    FilteredModEquiv M₂ M₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_fil_iff' i y := by
    have h := (e.map_fil_iff' i (e.toLinearEquiv.symm y)).symm
    rwa [LinearEquiv.apply_symm_apply] at h
/-- Composition of filtered equivalences. -/
@[expose] def trans {M₁ M₂ M₃ : ExhaustiveFilteredModule R} (e₁ : FilteredModEquiv M₁ M₂)
    (e₂ : FilteredModEquiv M₂ M₃) : FilteredModEquiv M₁ M₃ :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv,
    fun i x ↦ (e₂.map_fil_iff' i (e₁.toLinearEquiv x)).trans (e₁.map_fil_iff' i x)⟩
/-- Underlying forward morphism of a `FilteredModEquiv`. -/
@[expose] def toHom {M₁ M₂ : ExhaustiveFilteredModule R} (e : FilteredModEquiv M₁ M₂) :
    FilteredModHom M₁ M₂ := ⟨e.toLinearEquiv.toLinearMap, fun i _ hx ↦ (e.map_fil_iff' i _).mpr hx⟩
end FilteredModEquiv
namespace GradedTorsionFreeReesModule
/-- Total graded `R`-module `⨁_{i ∈ ℤ} N_i`. -/
abbrev total (N : GradedTorsionFreeReesModule R) : Type v := ⨁ i : ℤ, N.piece i
/-- Transport equivalence `N.piece i ≃ₗ[R] N.piece j` along `i = j`. -/
@[expose] def castPiece (N : GradedTorsionFreeReesModule R) {i j : ℤ} (h : i = j) :
    N.piece i ≃ₗ[R] N.piece j := by subst h; exact LinearEquiv.refl R (N.piece i)
@[simp] theorem castPiece_refl (N : GradedTorsionFreeReesModule R) (i : ℤ) (x : N.piece i) :
    N.castPiece rfl x = x := rfl
@[simp] theorem castPiece_castPiece (N : GradedTorsionFreeReesModule R) {i j k : ℤ} (h₁ : i = j)
    (h₂ : j = k) (x : N.piece i) :
    N.castPiece h₂ (N.castPiece h₁ x) = N.castPiece (h₁.trans h₂) x := by subst h₁; subst h₂; rfl
private lemma castPiece_tMap (N : GradedTorsionFreeReesModule R) {a b : ℤ} (h : a = b)
    (x : N.piece (a + 1)) : N.castPiece h (N.tMap a x) =
      N.tMap b (N.castPiece (by omega : a + 1 = b + 1) x) := by subst h; rfl
/-- Degree-`(-1)` shift endomorphism on `N.total` representing `t`. -/
noncomputable def tEnd (N : GradedTorsionFreeReesModule R) : N.total →ₗ[R] N.total :=
  DirectSum.toModule R ℤ N.total fun i ↦
    (DirectSum.lof R ℤ N.piece (i - 1)).comp
      ((N.tMap (i - 1)).comp (N.castPiece (by omega)).toLinearMap)
theorem tEnd_lof (N : GradedTorsionFreeReesModule R) (i : ℤ) (x : N.piece i) :
    N.tEnd (DirectSum.lof R ℤ N.piece i x) =
      DirectSum.lof R ℤ N.piece (i - 1) (N.tMap (i - 1) (N.castPiece (by omega) x)) :=
  DirectSum.toModule_lof R i x
@[simp] theorem tEnd_lof_add_one (N : GradedTorsionFreeReesModule R) (i : ℤ)
    (x : N.piece (i + 1)) :
    N.tEnd (DirectSum.lof R ℤ N.piece (i + 1) x) = DirectSum.lof R ℤ N.piece i (N.tMap i x) := by
  rw [tEnd_lof]
  exact (fun a (ha : a = i) (h : i + 1 = a + 1) ↦ by subst ha; rfl :
    ∀ a (ha : a = i) (h : i + 1 = a + 1), DirectSum.lof R ℤ N.piece a (N.tMap a (N.castPiece h x)) =
      DirectSum.lof R ℤ N.piece i (N.tMap i x)) (i + 1 - 1) (by omega) (by omega)
/-- Scoped `R[X]`-module structure on `N.total` via the shift endomorphism `N.tEnd`. -/
noncomputable scoped instance instModulePolynomialTotal (N : GradedTorsionFreeReesModule R) :
    Module (Polynomial R) N.total := Module.compHom N.total (Polynomial.aeval N.tEnd).toRingHom
theorem X_smul_total (N : GradedTorsionFreeReesModule R) (z : N.total) :
    let _ := instModulePolynomialTotal N; (Polynomial.X : Polynomial R) • z = N.tEnd z := by
  let _ := instModulePolynomialTotal N
  change ((Polynomial.aeval N.tEnd : Polynomial R →ₐ[R] Module.End R N.total) Polynomial.X) z = _
  rw [Polynomial.aeval_X]
scoped instance instIsScalarTowerPolynomialTotal (N : GradedTorsionFreeReesModule R) :
    let _ := instModulePolynomialTotal N; IsScalarTower R (Polynomial R) N.total := by
  let _ := instModulePolynomialTotal N; refine ⟨fun r p z ↦ ?_⟩
  change (Polynomial.aeval N.tEnd (r • p)) z = r • (Polynomial.aeval N.tEnd p) z; rw [map_smul]; rfl
/-- Iterated `t`-action map `t^n : N.piece (i + n) →ₗ[R] N.piece i`. -/
@[expose] def tIter (N : GradedTorsionFreeReesModule R) :
    (n : ℕ) → (i : ℤ) → N.piece (i + n) →ₗ[R] N.piece i
  | 0, i => (N.castPiece (by omega)).toLinearMap
  | n + 1, i => (N.tIter n i).comp ((N.tMap (i + n)).comp (N.castPiece (by omega)).toLinearMap)
theorem tIter_injective (N : GradedTorsionFreeReesModule R) (n : ℕ) (i : ℤ) :
    Function.Injective (N.tIter n i) := by
  induction n generalizing i with
  | zero => exact (N.castPiece (by omega)).injective
  | succ _ ih => exact (ih i).comp ((N.tMap_injective _).comp (N.castPiece _).injective)
/-- Transition map `t^{b - a} : N.piece b →ₗ[R] N.piece a` for `a ≤ b`. -/
@[expose] def stepDown (N : GradedTorsionFreeReesModule R) {a b : ℤ} (h : a ≤ b) :
    N.piece b →ₗ[R] N.piece a := (N.tIter (b - a).toNat a).comp (N.castPiece (by omega)).toLinearMap
private lemma tIter_eq_of_eq (N : GradedTorsionFreeReesModule R) {m n : ℕ} (hmn : m = n) (i : ℤ)
    {k : ℤ} (hk : i + (n : ℤ) = k) (x : N.piece k) : N.tIter m i (N.castPiece (by omega) x) =
    N.tIter n i (N.castPiece hk.symm x) := by subst hmn; rfl
theorem stepDown_refl (N : GradedTorsionFreeReesModule R) (a : ℤ) (x : N.piece a) :
    N.stepDown (le_refl a) x = x := by
  change N.tIter (a - a).toNat a (N.castPiece _ x) = x
  rw [tIter_eq_of_eq N (by omega : (a - a).toNat = 0) a (by omega) x]
  change N.castPiece _ (N.castPiece _ x) = x; rw [castPiece_castPiece, castPiece_refl]
theorem stepDown_add_one (N : GradedTorsionFreeReesModule R) (i : ℤ) (x : N.piece (i + 1)) :
    N.stepDown (by omega : i ≤ i + 1) x = N.tMap i x := by
  change N.tIter (i + 1 - i).toNat i (N.castPiece _ x) = N.tMap i x
  rw [tIter_eq_of_eq N (by omega : (i + 1 - i).toNat = 1) i (by omega) x]
  change N.castPiece _ (N.tMap (i + (0 : ℕ)) (N.castPiece _ (N.castPiece _ x))) = N.tMap i x
  rw [castPiece_tMap N (by omega : i + (0 : ℕ) = i), castPiece_castPiece, castPiece_castPiece,
    castPiece_refl]
theorem tIter_add (N : GradedTorsionFreeReesModule R) (m n : ℕ) (i j : ℤ) (hj : i + (m : ℤ) = j)
    (x : N.piece (j + n)) : N.tIter m i (N.castPiece hj.symm (N.tIter n j x)) =
    N.tIter (m + n) i (N.castPiece (by omega) x) := by
  induction n with
  | zero => subst hj; simp [tIter]
  | succ n ih =>
    change N.tIter m i (N.castPiece _ (N.tIter n j (N.tMap (j + n) (N.castPiece _ x)))) = _
    rw [ih (N.tMap (j + n) (N.castPiece (by omega) x))]
    change _ = N.tIter (m + n) i (N.tMap (i + ((m + n : ℕ) : ℤ)) (N.castPiece _ (N.castPiece _ x)))
    rw [castPiece_tMap N (by omega : j + (n : ℤ) = i + ((m + n : ℕ) : ℤ)), castPiece_castPiece,
      castPiece_castPiece]
theorem stepDown_comp_stepDown (N : GradedTorsionFreeReesModule R) {a b c : ℤ} (hab : a ≤ b)
    (hbc : b ≤ c) (x : N.piece c) :
    N.stepDown hab (N.stepDown hbc x) = N.stepDown (hab.trans hbc) x := by
  change N.tIter (b - a).toNat a (N.castPiece _ (N.tIter (c - b).toNat b (N.castPiece _ x))) = _
  rw [tIter_add N (b - a).toNat (c - b).toNat a b (by omega) _, castPiece_castPiece]
  exact tIter_eq_of_eq N (by omega) a (by omega) x
/-- `t`-separatedness condition `⋂_{k ≥ 0} t^k N_i = 0`. -/
def IsTSeparated (N : GradedTorsionFreeReesModule R) : Prop :=
  ∀ (i : ℤ) (x : N.piece i), (∀ k : ℕ, ∃ y : N.piece (i + k), N.tIter k i y = x) → x = 0
/-- Direct-sum special fiber `N / tN := ⨁_{i ∈ ℤ} (N_i / t N_{i+1})`. -/
abbrev specialFiber (N : GradedTorsionFreeReesModule R) : Type v :=
  ⨁ i : ℤ, (N.piece i ⧸ LinearMap.range (N.tMap i))
/-- Graded `R[t]`-linear morphism `N₁ → N₂`. -/
@[ext] structure GradedReesHom (N₁ N₂ : GradedTorsionFreeReesModule R) where
  /-- Degree-`i` `R`-linear map. -/ map (i : ℤ) : N₁.piece i →ₗ[R] N₂.piece i
  /-- Commutation with `tMap`. -/
  map_tMap : ∀ (i : ℤ) (x : N₁.piece (i + 1)), map i (N₁.tMap i x) = N₂.tMap i (map (i + 1) x)
/-- Bundled graded `R[t]`-linear isomorphism `N₁ ≃ N₂`. -/
structure GradedReesEquiv (N₁ N₂ : GradedTorsionFreeReesModule R) where
  /-- Degree-`i` `R`-linear equivalence. -/ equiv (i : ℤ) : N₁.piece i ≃ₗ[R] N₂.piece i
  /-- Commutation with `tMap`. -/
  map_tMap : ∀ (i : ℤ) (x : N₁.piece (i + 1)), equiv i (N₁.tMap i x) = N₂.tMap i (equiv (i + 1) x)
namespace GradedReesHom
theorem map_castPiece {N₁ N₂ : GradedTorsionFreeReesModule R} (f : GradedReesHom N₁ N₂) {i j : ℤ}
    (h : i = j) (x : N₁.piece i) : f.map j (N₁.castPiece h x) = N₂.castPiece h (f.map i x) := by
  subst h; rfl
theorem map_tIter {N₁ N₂ : GradedTorsionFreeReesModule R} (f : GradedReesHom N₁ N₂) (n : ℕ) (i : ℤ)
    (x : N₁.piece (i + n)) : f.map i (N₁.tIter n i x) = N₂.tIter n i (f.map (i + n) x) := by
  induction n generalizing i with
  | zero => exact f.map_castPiece _ x
  | succ n ih =>
    change f.map i (N₁.tIter n i (N₁.tMap (i + n) (N₁.castPiece _ x))) =
      N₂.tIter n i (N₂.tMap (i + n) (N₂.castPiece _ (f.map (i + (n + 1 : ℕ)) x)))
    rw [ih i _, f.map_tMap, f.map_castPiece]
theorem map_stepDown {N₁ N₂ : GradedTorsionFreeReesModule R} (f : GradedReesHom N₁ N₂) {a b : ℤ}
    (h : a ≤ b) (x : N₁.piece b) : f.map a (N₁.stepDown h x) = N₂.stepDown h (f.map b x) := by
  simp [GradedTorsionFreeReesModule.stepDown, f.map_tIter, f.map_castPiece]
end GradedReesHom
end GradedTorsionFreeReesModule

open GradedTorsionFreeReesModule (GradedReesHom GradedReesEquiv)
/-- Extended Rees module functor `M ↦ (F^i M)_{i ∈ ℤ}`. -/
@[expose, reducible] def extendedReesModFunctor (M : ExhaustiveFilteredModule R) :
    GradedTorsionFreeReesModule R where
  piece i := M.fil i
  tMap i := Submodule.inclusion (M.antitone (by omega : i ≤ i + 1))
  tMap_injective i := Submodule.inclusion_injective (M.antitone (by omega : i ≤ i + 1))
@[simp] theorem extendedReesModFunctor_tMap_coe (M : ExhaustiveFilteredModule R) (i : ℤ)
    (x : M.fil (i + 1)) :
    Subtype.val (((extendedReesModFunctor M).tMap i x : M.fil i)) = (x : M.carrier) := rfl
private lemma castPiece_extendedReesModFunctor_coe (M : ExhaustiveFilteredModule R) {a b : ℤ}
    (h : a = b) (y : M.fil a) : Subtype.val (((extendedReesModFunctor M).castPiece h y : M.fil b)) =
      (y : M.carrier) := by subst h; rfl
theorem extendedReesModFunctor_tIter_coe (M : ExhaustiveFilteredModule R) (n : ℕ) (i : ℤ)
    (x : M.fil (i + n)) :
    Subtype.val (((extendedReesModFunctor M).tIter n i x : M.fil i)) = (x : M.carrier) := by
  induction n generalizing i with
  | zero => exact castPiece_extendedReesModFunctor_coe M _ x
  | succ _ ih =>
    exact (ih i _).trans ((extendedReesModFunctor_tMap_coe M _ _).trans
      (castPiece_extendedReesModFunctor_coe M _ x))
theorem extendedReesModFunctor_stepDown_coe (M : ExhaustiveFilteredModule R) {a b : ℤ} (h : a ≤ b)
    (x : M.fil b) : Subtype.val (((extendedReesModFunctor M).stepDown h x : M.fil a)) =
      (x : M.carrier) :=
  (extendedReesModFunctor_tIter_coe M (b - a).toNat a _).trans
    (castPiece_extendedReesModFunctor_coe M _ x)
/-- Functorial action of `extendedReesModFunctor` on morphisms. -/
@[expose] def extendedReesModFunctorMap {M₁ M₂ : ExhaustiveFilteredModule R}
    (f : FilteredModHom M₁ M₂) : GradedReesHom (extendedReesModFunctor M₁)
      (extendedReesModFunctor M₂) := ⟨fun i ↦ f.restrictPiece i, fun _ _ ↦ rfl⟩
/-- Directed system `(N.piece (-i), stepDown)` indexed by `i : ℤ`. -/
@[expose] def underlyingSystem (N : GradedTorsionFreeReesModule R) :
    ∀ (i j : ℤ), i ≤ j → N.piece (-i) →ₗ[R] N.piece (-j) :=
  fun _ _ hij ↦ N.stepDown (Int.neg_le_neg hij)
/-- Underlying `R`-module `colimit_{i → ∞} N_{-i}`. -/
abbrev underlyingColimit (N : GradedTorsionFreeReesModule R) : Type v :=
  Module.DirectLimit (fun i : ℤ ↦ N.piece (-i)) (underlyingSystem N)
/-- Canonical `R`-linear injection `N_{-i} →ₗ[R] underlyingColimit N`. -/
@[expose] noncomputable def ofUnderlying (N : GradedTorsionFreeReesModule R) (i : ℤ) :
    N.piece (-i) →ₗ[R] underlyingColimit N :=
  Module.DirectLimit.of R ℤ (fun k ↦ N.piece (-k)) (underlyingSystem N) i
@[simp] theorem ofUnderlying_system (N : GradedTorsionFreeReesModule R) {i j : ℤ} (hij : i ≤ j)
    (x : N.piece (-i)) : ofUnderlying N j (underlyingSystem N i j hij x) = ofUnderlying N i x :=
  Module.DirectLimit.of_f (hij := hij)
theorem ofUnderlying_injective (N : GradedTorsionFreeReesModule R) (i : ℤ) :
    Function.Injective (ofUnderlying N i) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro x hx
  let _ : DirectedSystem (fun k ↦ N.piece (-k)) (fun a b hab ↦ underlyingSystem N a b hab) :=
    ⟨fun k y ↦ N.stepDown_refl (-k) y,
     fun {_ _ _} hij hjk y ↦ N.stepDown_comp_stepDown (Int.neg_le_neg hjk) (Int.neg_le_neg hij) y⟩
  obtain ⟨j, hij, hj⟩ := Module.DirectLimit.exists_eq_of_of_eq
    (by simpa [ofUnderlying] using hx : Module.DirectLimit.of R ℤ _ (underlyingSystem N) i x =
      Module.DirectLimit.of R ℤ _ (underlyingSystem N) i 0)
  rw [map_zero] at hj
  exact (N.castPiece _).injective ((N.tIter_injective _ _) (hj.trans (map_zero _).symm)
    |>.trans (map_zero _).symm)
/-- Inverse functor `N ↦ (colimit N_{-i}, i ↦ range(ofUnderlying N (-i)))`. -/
@[expose, reducible] noncomputable def underlyingFilteredFunctor
    (N : GradedTorsionFreeReesModule R) : ExhaustiveFilteredModule R where
  carrier := underlyingColimit N; fil i := LinearMap.range (ofUnderlying N (-i))
  antitone _ _ hij := by rintro _ ⟨x, rfl⟩; exact ⟨_, ofUnderlying_system N (Int.neg_le_neg hij) x⟩
  exhaustive := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨k, x, rfl⟩ := Module.DirectLimit.exists_of z
    exact Submodule.mem_iSup_of_mem (-k) ⟨N.castPiece (by omega) x,
      (fun {a b : ℤ} (h : a = b) (y : N.piece (-a)) ↦ by subst h; rfl :
        ∀ {a b : ℤ} (h : a = b) (y : N.piece (-a)),
          ofUnderlying N b (N.castPiece (by omega : -a = -b) y) = ofUnderlying N a y)
        (neg_neg k).symm x⟩
private lemma underlyingFilteredFunctorMap_comm {N₁ N₂ : GradedTorsionFreeReesModule R}
    (g : GradedReesHom N₁ N₂) (i j : ℤ) (h : i ≤ j) :
    g.map (-j) ∘ₗ underlyingSystem N₁ i j h = underlyingSystem N₂ i j h ∘ₗ g.map (-i) :=
  LinearMap.ext fun x ↦ g.map_stepDown (Int.neg_le_neg h) x
/-- Functorial action of `underlyingFilteredFunctor` on morphisms. -/
noncomputable def underlyingFilteredFunctorMap {N₁ N₂ : GradedTorsionFreeReesModule R}
    (g : GradedReesHom N₁ N₂) :
    FilteredModHom (underlyingFilteredFunctor N₁) (underlyingFilteredFunctor N₂) where
  toLinearMap := Module.DirectLimit.map (fun i ↦ g.map (-i)) (underlyingFilteredFunctorMap_comm g)
  map_fil' _ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨g.map _ x, (Module.DirectLimit.map_apply_of (fun k ↦ g.map (-k))
      (underlyingFilteredFunctorMap_comm g) x).symm⟩
@[simp] theorem underlyingFilteredFunctorMap_of {N₁ N₂ : GradedTorsionFreeReesModule R}
    (g : GradedReesHom N₁ N₂) (i : ℤ) (x : N₁.piece (-i)) :
    (underlyingFilteredFunctorMap g).toLinearMap (ofUnderlying N₁ i x) =
      ofUnderlying N₂ i (g.map (-i) x) :=
  Module.DirectLimit.map_apply_of (fun k ↦ g.map (-k)) (underlyingFilteredFunctorMap_comm g) x
/-- Generic-fiber identification `underlyingFilteredFunctor (extendedReesModFunctor M) ≃ M`. -/
@[expose] noncomputable def underlyingFilteredExtendedReesEquiv (M : ExhaustiveFilteredModule R) :
    FilteredModEquiv (underlyingFilteredFunctor (extendedReesModFunctor M)) M :=
  let φ : underlyingColimit (extendedReesModFunctor M) →ₗ[R] M.carrier :=
    Module.DirectLimit.lift R ℤ (fun k ↦ (extendedReesModFunctor M).piece (-k))
      (underlyingSystem (extendedReesModFunctor M)) (fun i ↦ (M.fil (-i)).subtype)
      (fun _ _ hij x ↦ extendedReesModFunctor_stepDown_coe M (Int.neg_le_neg hij) x)
  have hφ (i : ℤ) (x : M.fil (-i)) : φ (ofUnderlying (extendedReesModFunctor M) i x) = x.1 :=
    Module.DirectLimit.lift_of (fun k ↦ (M.fil (-k)).subtype)
      (fun _ _ hab y ↦ extendedReesModFunctor_stepDown_coe M (Int.neg_le_neg hab) y) x
  have hbij : Function.Bijective φ := ⟨by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro z hz
      obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of z
      rw [show x = 0 from Subtype.ext ((hφ i x).symm.trans hz), map_zero],
    fun m ↦ by obtain ⟨i, hi⟩ := M.exists_mem m; exact ⟨ofUnderlying (extendedReesModFunctor M)
      (-i) ((extendedReesModFunctor M).castPiece (neg_neg i).symm ⟨m, hi⟩),
      (hφ (-i) _).trans (castPiece_extendedReesModFunctor_coe M _ _)⟩⟩
  { toLinearEquiv := LinearEquiv.ofBijective φ hbij
    map_fil_iff' := fun i z ↦ ⟨fun hm ↦ ⟨⟨φ z, by simpa using hm⟩, hbij.1 (hφ (-i) _)⟩,
      fun ⟨x, hx⟩ ↦ by rw [← hx]; change φ (ofUnderlying _ (-i) x) ∈ M.fil i
                       rw [hφ (-i) x]; simpa using (x : M.fil (- -i)).2⟩ }
@[simp] theorem underlyingFilteredExtendedReesEquiv_of (M : ExhaustiveFilteredModule R) (i : ℤ)
    (x : M.fil (-i)) : (underlyingFilteredExtendedReesEquiv M).toLinearEquiv
      (ofUnderlying (extendedReesModFunctor M) i x) = Subtype.val x :=
  Module.DirectLimit.lift_of (fun k ↦ (M.fil (-k)).subtype)
    (fun _ _ hab y ↦ extendedReesModFunctor_stepDown_coe M (Int.neg_le_neg hab) y) x
private lemma symm_underlyingFilteredExtendedReesEquiv (M : ExhaustiveFilteredModule R) (i : ℤ)
    (x : M.fil i) : (underlyingFilteredExtendedReesEquiv M).toLinearEquiv.symm (x : M.carrier) =
      ofUnderlying (extendedReesModFunctor M) (-i)
        ((extendedReesModFunctor M).castPiece (neg_neg i).symm x) :=
  (underlyingFilteredExtendedReesEquiv M).toLinearEquiv.injective (by
    rw [LinearEquiv.apply_symm_apply, underlyingFilteredExtendedReesEquiv_of,
      castPiece_extendedReesModFunctor_coe])
private noncomputable def underlyingRangeEquiv (N : GradedTorsionFreeReesModule R) (i : ℤ) :
    N.piece i ≃ₗ[R] LinearMap.range (ofUnderlying N (-i)) :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦ ⟨ofUnderlying N (-i) (N.castPiece (neg_neg i).symm x),
        LinearMap.mem_range_self _ _⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp), map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
    ⟨fun _ _ h ↦ (N.castPiece _).injective (ofUnderlying_injective N (-i) (congrArg Subtype.val h)),
     fun ⟨_, x, hx⟩ ↦ ⟨N.castPiece (neg_neg i) x, Subtype.ext (by simp [LinearMap.coe_mk, hx])⟩⟩
/-- Round-trip identification `extendedReesModFunctor (underlyingFilteredFunctor N) ≃ N`. -/
noncomputable def extendedReesUnderlyingEquiv (N : GradedTorsionFreeReesModule R) :
    GradedReesEquiv (extendedReesModFunctor (underlyingFilteredFunctor N)) N where
  equiv i := (underlyingRangeEquiv N i).symm
  map_tMap i y := by
    obtain ⟨x, rfl⟩ := (underlyingRangeEquiv N (i + 1)).surjective y
    rw [LinearEquiv.symm_apply_apply]; apply (underlyingRangeEquiv N i).injective
    rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext; rw [extendedReesModFunctor_tMap_coe]
    change ofUnderlying N (-(i + 1)) (N.castPiece (neg_neg (i + 1)).symm x) =
      ofUnderlying N (-i) (N.castPiece (neg_neg i).symm (N.tMap i x))
    rw [← ofUnderlying_system N (by omega : -(i + 1) ≤ -i)]; congr 1
    have hstep : ∀ {a b : ℤ} (h : a ≤ b) (hab : a + 1 = b) (z : N.piece b),
        N.stepDown h z = N.tMap a (N.castPiece hab.symm z) := fun _ hab z ↦ by
      subst hab; exact N.stepDown_add_one _ z
    rw [underlyingSystem, hstep _ (by omega), GradedTorsionFreeReesModule.castPiece_castPiece,
      GradedTorsionFreeReesModule.castPiece_tMap N (neg_neg i).symm x]
/-- `M` is separated if and only if `extendedReesModFunctor M` is `t`-separated. -/
theorem isSeparated_iff_isTSeparated (M : ExhaustiveFilteredModule R) :
    M.IsSeparated ↔ (extendedReesModFunctor M).IsTSeparated := by
  rw [ExhaustiveFilteredModule.isSeparated_iff, GradedTorsionFreeReesModule.IsTSeparated]
  refine ⟨fun hsep i x hx ↦ Subtype.ext ?_, fun htsep ↦ eq_bot_iff.mpr fun m hm ↦ ?_⟩
  · refine (Submodule.mem_bot R).mp (hsep ▸ (Submodule.mem_iInf _).mpr fun j ↦ ?_)
    by_cases hij : j ≤ i
    · exact M.antitone hij x.2
    · obtain ⟨y, hy⟩ := hx (j - i).toNat
      have hcoe := congrArg Subtype.val hy; rw [extendedReesModFunctor_tIter_coe] at hcoe
      exact hcoe ▸ M.antitone (by omega : j ≤ i + ((j - i).toNat : ℤ)) y.2
  · rw [Submodule.mem_iInf] at hm
    exact congrArg Subtype.val (htsep 0 ⟨m, hm 0⟩ fun k ↦
      ⟨⟨m, hm (0 + k)⟩, Subtype.ext (extendedReesModFunctor_tIter_coe M k 0 _)⟩)
/-- Full faithfulness on morphisms: `FilteredModHom M₁ M₂ ≃ GradedReesHom (Rees M₁) (Rees M₂)`. -/
noncomputable def filteredModHomEquivGradedReesHom (M₁ M₂ : ExhaustiveFilteredModule R) :
    FilteredModHom M₁ M₂ ≃
      GradedReesHom (extendedReesModFunctor M₁) (extendedReesModFunctor M₂) :=
  let e₁ := underlyingFilteredExtendedReesEquiv M₁; let e₂ := underlyingFilteredExtendedReesEquiv M₂
  { toFun := extendedReesModFunctorMap
    invFun := fun g ↦
      { toLinearMap := e₂.toLinearEquiv.toLinearMap.comp
          ((underlyingFilteredFunctorMap g).toLinearMap.comp e₁.toLinearEquiv.symm.toLinearMap)
        map_fil' := fun i x hx ↦ (e₂.map_fil_iff' i _).mpr
          ((underlyingFilteredFunctorMap g).map_fil' i ((e₁.symm.map_fil_iff' i x).mpr hx)) }
    left_inv := fun f ↦ FilteredModHom.ext (LinearMap.ext fun x ↦ by
      obtain ⟨i, hi⟩ := M₁.exists_mem x
      dsimp only [e₁, e₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [symm_underlyingFilteredExtendedReesEquiv M₁ i ⟨x, hi⟩, underlyingFilteredFunctorMap_of,
        underlyingFilteredExtendedReesEquiv_of]
      exact congrArg f.toLinearMap (castPiece_extendedReesModFunctor_coe M₁ _ _))
    right_inv := fun g ↦ GradedReesHom.ext (funext fun i ↦ LinearMap.ext fun x ↦ Subtype.ext (by
      dsimp only [e₁, e₂, extendedReesModFunctorMap, FilteredModHom.restrictPiece, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [symm_underlyingFilteredExtendedReesEquiv M₁ i x, underlyingFilteredFunctorMap_of,
        underlyingFilteredExtendedReesEquiv_of, g.map_castPiece (neg_neg i).symm x,
        castPiece_extendedReesModFunctor_coe])) }

/-- The `k`-th tensor filtration piece `∑_{i + j = k} im(F^i M₁ ⊗ F^j M₂)`. -/
@[expose] def filteredTensorSubmodule (M₁ M₂ : ExhaustiveFilteredModule R) (k : ℤ) :
    Submodule R (M₁.carrier ⊗[R] M₂.carrier) :=
  ⨆ p : { ij : ℤ × ℤ // ij.1 + ij.2 = k },
    LinearMap.range (TensorProduct.map (M₁.fil p.1.1).subtype (M₂.fil p.1.2).subtype)
private lemma mem_filteredTensor_of_mem {M₁ M₂ : ExhaustiveFilteredModule R} {i j k : ℤ}
    (h : i + j = k) {x : M₁.carrier} {y : M₂.carrier} (hx : x ∈ M₁.fil i) (hy : y ∈ M₂.fil j) :
    x ⊗ₜ[R] y ∈ filteredTensorSubmodule M₁ M₂ k :=
  Submodule.mem_iSup_of_mem ⟨(i, j), h⟩ ⟨⟨x, hx⟩ ⊗ₜ[R] ⟨y, hy⟩, rfl⟩
private lemma filteredTensor_eq_span (M₁ M₂ : ExhaustiveFilteredModule R) (k : ℤ) :
    filteredTensorSubmodule M₁ M₂ k = Submodule.span R
      { z | ∃ i j : ℤ, i + j = k ∧ ∃ x ∈ M₁.fil i, ∃ y ∈ M₂.fil j, z = x ⊗ₜ[R] y } := by
  refine le_antisymm (iSup_le fun ⟨⟨i, j⟩, hij⟩ ↦ ?_) (Submodule.span_le.mpr
    fun _ ⟨_, _, hij, _, hx, _, hy, hz⟩ ↦ hz ▸ mem_filteredTensor_of_mem hij hx hy)
  rintro _ ⟨t, rfl⟩; induction t using TensorProduct.inductionOn with
  | tmul x y => exact Submodule.subset_span ⟨i, j, hij, x.1, x.2, y.1, y.2, rfl⟩
  | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
private lemma map_filteredTensor_le {M₁ M₂ : ExhaustiveFilteredModule R} {N : Type*}
    [AddCommGroup N] [Module R N] (f : M₁.carrier ⊗[R] M₂.carrier →ₗ[R] N) (S : Submodule R N)
    (k : ℤ) (h : ∀ {i j : ℤ}, i + j = k → ∀ x ∈ M₁.fil i, ∀ y ∈ M₂.fil j, f (x ⊗ₜ[R] y) ∈ S) :
    Submodule.map f (filteredTensorSubmodule M₁ M₂ k) ≤ S := by
  rw [filteredTensor_eq_span, Submodule.map_le_iff_le_comap]
  exact Submodule.span_le.mpr fun _ ⟨_, _, hij, _, hx, _, hy, hz⟩ ↦ hz ▸ h hij _ hx _ hy
/-- Tensor product of exhaustive `ℤ`-filtered modules. -/
@[expose, reducible] def ExhaustiveFilteredModule.tensor (M₁ M₂ : ExhaustiveFilteredModule R) :
    ExhaustiveFilteredModule R where
  carrier := M₁.carrier ⊗[R] M₂.carrier; fil := filteredTensorSubmodule M₁ M₂
  antitone a b hab := by
    rw [filteredTensor_eq_span, filteredTensor_eq_span]
    exact Submodule.span_mono fun _ ⟨i, j, _, x, hx, y, hy, hz⟩ ↦
      ⟨i, j - (b - a), by omega, x, hx, y, M₂.antitone (by omega) hy, hz⟩
  exhaustive := by
    rw [eq_top_iff]; intro t _; induction t using TensorProduct.inductionOn with
    | tmul x y => obtain ⟨i, hx⟩ := M₁.exists_mem x; obtain ⟨j, hy⟩ := M₂.exists_mem y
                  exact Submodule.mem_iSup_of_mem (i + j) (mem_filteredTensor_of_mem rfl hx hy)
    | add _ _ ha hb => exact add_mem (ha trivial) (hb trivial)
lemma filteredTensor_map_filteredModHom {M₁ M₁' M₂ M₂' : ExhaustiveFilteredModule R}
    (f₁ : FilteredModHom M₁ M₁') (f₂ : FilteredModHom M₂ M₂') (k : ℤ) :
    Submodule.map (TensorProduct.map f₁.toLinearMap f₂.toLinearMap)
        (filteredTensorSubmodule M₁ M₂ k) ≤ filteredTensorSubmodule M₁' M₂' k :=
  map_filteredTensor_le _ _ k fun hij _ hx _ hy ↦
    mem_filteredTensor_of_mem hij (f₁.map_fil' _ hx) (f₂.map_fil' _ hy)
/-- Functorial tensor product on `FilteredModEquiv`. -/
def FilteredModEquiv.tensorEquiv {M₁ M₁' M₂ M₂' : ExhaustiveFilteredModule R}
    (e₁ : FilteredModEquiv M₁ M₁') (e₂ : FilteredModEquiv M₂ M₂') :
    FilteredModEquiv (M₁.tensor M₂) (M₁'.tensor M₂') where
  toLinearEquiv := TensorProduct.congr e₁.toLinearEquiv e₂.toLinearEquiv
  map_fil_iff' k z := ⟨fun hz ↦ by
      have hid : TensorProduct.map e₁.symm.toHom.toLinearMap e₂.symm.toHom.toLinearMap
          (TensorProduct.congr e₁.toLinearEquiv e₂.toLinearEquiv z) = z := by
        change (TensorProduct.map e₁.toLinearEquiv.symm.toLinearMap
            e₂.toLinearEquiv.symm.toLinearMap ∘ₗ
            TensorProduct.map e₁.toLinearEquiv.toLinearMap e₂.toLinearEquiv.toLinearMap) z = z
        rw [← TensorProduct.map_comp]; simp
      exact hid ▸ filteredTensor_map_filteredModHom e₁.symm.toHom e₂.symm.toHom k
        (Submodule.mem_map_of_mem hz),
    fun hz ↦ filteredTensor_map_filteredModHom e₁.toHom e₂.toHom k (Submodule.mem_map_of_mem hz)⟩
/-- Monoidal associator on `ExhaustiveFilteredModule R`. -/
def ExhaustiveFilteredModule.tensorAssoc (M₁ M₂ M₃ : ExhaustiveFilteredModule R) :
    FilteredModEquiv ((M₁.tensor M₂).tensor M₃) (M₁.tensor (M₂.tensor M₃)) :=
  let a := TensorProduct.assoc R M₁.carrier M₂.carrier M₃.carrier
  { toLinearEquiv := a
    map_fil_iff' := fun k _ ↦ ⟨fun hz ↦ by
        simpa using map_filteredTensor_le (M₁ := M₁) (M₂ := M₂.tensor M₃) a.symm.toLinearMap
          (filteredTensorSubmodule (M₁.tensor M₂) M₃ k) k (fun {p bc} _ u hu w hw ↦
            map_filteredTensor_le (a.symm.toLinearMap.comp (TensorProduct.mk R _ _ u)) _ bc
              (fun {j c} _ y hy t ht ↦
                mem_filteredTensor_of_mem (by omega) (mem_filteredTensor_of_mem rfl hu hy) ht)
              (Submodule.mem_map_of_mem hw)) (Submodule.mem_map_of_mem hz),
      fun hz ↦ map_filteredTensor_le (M₁ := M₁.tensor M₂) (M₂ := M₃) a.toLinearMap
        (filteredTensorSubmodule M₁ (M₂.tensor M₃) k) k (fun {ab c} _ u hu w hw ↦
          map_filteredTensor_le (a.toLinearMap.comp ((TensorProduct.mk R _ _).flip w)) _ ab
            (fun {i j} _ x hx y hy ↦
              mem_filteredTensor_of_mem (by omega) hx (mem_filteredTensor_of_mem rfl hy hw))
            (Submodule.mem_map_of_mem hu)) (Submodule.mem_map_of_mem hz)⟩ }
/-- Monoidal braiding on `ExhaustiveFilteredModule R`. -/
def ExhaustiveFilteredModule.tensorComm (M₁ M₂ : ExhaustiveFilteredModule R) :
    FilteredModEquiv (M₁.tensor M₂) (M₂.tensor M₁) :=
  let c := TensorProduct.comm R M₁.carrier M₂.carrier
  { toLinearEquiv := c
    map_fil_iff' := fun k _ ↦ ⟨fun hz ↦ by
        simpa using map_filteredTensor_le (M₁ := M₂) (M₂ := M₁) c.symm.toLinearMap
          (filteredTensorSubmodule M₁ M₂ k) k (fun _ _ hy _ hx ↦
            mem_filteredTensor_of_mem (by omega) hx hy) (Submodule.mem_map_of_mem hz),
      fun hz ↦ map_filteredTensor_le (M₁ := M₁) (M₂ := M₂) c.toLinearMap
        (filteredTensorSubmodule M₂ M₁ k) k (fun _ _ hx _ hy ↦
          mem_filteredTensor_of_mem (by omega) hy hx) (Submodule.mem_map_of_mem hz)⟩ }
/-- Left unitor `(unit R).tensor M ≃ M`. -/
def ExhaustiveFilteredModule.tensorLeftUnitor (M : ExhaustiveFilteredModule R) :
    FilteredModEquiv ((ExhaustiveFilteredModule.unit R).tensor M) M where
  toLinearEquiv := TensorProduct.lid R M.carrier
  map_fil_iff' k z := ⟨fun hz ↦ by
      rw [← (TensorProduct.lid R M.carrier).symm_apply_apply z]
      exact mem_filteredTensor_of_mem (zero_add k)
        ((ExhaustiveFilteredModule.unit_fil_of_nonpos R (le_refl 0)).symm ▸ Submodule.mem_top) hz,
    fun hz ↦ map_filteredTensor_le (M₁ := ExhaustiveFilteredModule.unit R) (M₂ := M)
      (TensorProduct.lid R M.carrier).toLinearMap (M.fil k) k (fun {i j} _ r hr x hx ↦ by
        by_cases hi : i ≤ 0
        · exact (M.fil k).smul_mem r (M.antitone (by omega : k ≤ j) hx)
        · have hbot : r ∈ (ExhaustiveFilteredModule.unit R).fil i := hr
          rw [ExhaustiveFilteredModule.unit_fil_of_pos R (by omega), Submodule.mem_bot] at hbot
          simp [hbot]) (Submodule.mem_map_of_mem hz)⟩
/-- Graded `R[t]`-tensor product of two graded torsion-free Rees modules. -/
@[expose] noncomputable def GradedTorsionFreeReesModule.tensor
    (N₁ N₂ : GradedTorsionFreeReesModule R) : GradedTorsionFreeReesModule R :=
  extendedReesModFunctor ((underlyingFilteredFunctor N₁).tensor (underlyingFilteredFunctor N₂))
private def reesEquivOfFilteredEquiv {M₁ M₂ : ExhaustiveFilteredModule R}
    (full : FilteredModEquiv M₁ M₂) : GradedReesEquiv (extendedReesModFunctor M₁)
      (extendedReesModFunctor M₂) where
  equiv i :=
    { toLinearMap := (extendedReesModFunctorMap full.toHom).map i
      invFun := (extendedReesModFunctorMap full.symm.toHom).map i
      left_inv := fun x ↦ Subtype.ext (full.toLinearEquiv.symm_apply_apply (x : M₁.fil i).1)
      right_inv := fun y ↦ Subtype.ext (full.toLinearEquiv.apply_symm_apply (y : M₂.fil i).1) }
  map_tMap i x := (extendedReesModFunctorMap full.toHom).map_tMap i x
/-- Monoidal associator on `GradedTorsionFreeReesModule R`. -/
noncomputable def GradedTorsionFreeReesModule.tensorAssoc
    (N₁ N₂ N₃ : GradedTorsionFreeReesModule R) :
    GradedReesEquiv ((N₁.tensor N₂).tensor N₃) (N₁.tensor (N₂.tensor N₃)) :=
  reesEquivOfFilteredEquiv ((((underlyingFilteredExtendedReesEquiv
    ((underlyingFilteredFunctor N₁).tensor (underlyingFilteredFunctor N₂))).tensorEquiv
      (FilteredModEquiv.refl _)).trans (ExhaustiveFilteredModule.tensorAssoc _ _ _)).trans
    ((FilteredModEquiv.refl _).tensorEquiv (underlyingFilteredExtendedReesEquiv
      ((underlyingFilteredFunctor N₂).tensor (underlyingFilteredFunctor N₃)))).symm)
/-- Monoidal braiding on `GradedTorsionFreeReesModule R`. -/
noncomputable def GradedTorsionFreeReesModule.tensorComm
    (N₁ N₂ : GradedTorsionFreeReesModule R) : GradedReesEquiv (N₁.tensor N₂) (N₂.tensor N₁) :=
  reesEquivOfFilteredEquiv (ExhaustiveFilteredModule.tensorComm _ _)
/-- Symmetric monoidal tensor compatibility for `extendedReesModFunctor`. -/
noncomputable def extendedReesModTensorEquiv (M₁ M₂ : ExhaustiveFilteredModule R) :
    GradedReesEquiv (extendedReesModFunctor (M₁.tensor M₂))
      ((extendedReesModFunctor M₁).tensor (extendedReesModFunctor M₂)) :=
  reesEquivOfFilteredEquiv (FilteredModEquiv.tensorEquiv
    (underlyingFilteredExtendedReesEquiv M₁).symm (underlyingFilteredExtendedReesEquiv M₂).symm)
/-- Summary theorem for the Simpson--Rees symmetric monoidal equivalence. -/
theorem filteredModule_extendedRees_tfFree_equiv :
    (∀ M : ExhaustiveFilteredModule R,
        Nonempty (FilteredModEquiv (underlyingFilteredFunctor (extendedReesModFunctor M)) M)) ∧
      (∀ N : GradedTorsionFreeReesModule R, Nonempty (GradedReesEquiv
        (extendedReesModFunctor (underlyingFilteredFunctor N)) N)) ∧
      (∀ M₁ M₂ : ExhaustiveFilteredModule R, Nonempty (FilteredModHom M₁ M₂ ≃
        GradedReesHom (extendedReesModFunctor M₁) (extendedReesModFunctor M₂))) ∧
      (∀ M : ExhaustiveFilteredModule R, M.IsSeparated ↔ (extendedReesModFunctor M).IsTSeparated) ∧
      (∀ M₁ M₂ : ExhaustiveFilteredModule R, Nonempty (GradedReesEquiv
        (extendedReesModFunctor (M₁.tensor M₂))
        ((extendedReesModFunctor M₁).tensor (extendedReesModFunctor M₂)))) :=
  ⟨fun M ↦ ⟨underlyingFilteredExtendedReesEquiv M⟩, fun N ↦ ⟨extendedReesUnderlyingEquiv N⟩,
    fun M₁ M₂ ↦ ⟨filteredModHomEquivGradedReesHom M₁ M₂⟩, isSeparated_iff_isTSeparated,
    fun M₁ M₂ ↦ ⟨extendedReesModTensorEquiv M₁ M₂⟩⟩
end SimpsonRees

/-! ### Section 3: Generic Fiber `[t⁻¹]` and Special Fiber `t = 0` -/

section GenericAndSpecialFibers
open GradedTorsionFreeReesModule (tEnd tEnd_lof tEnd_lof_add_one X_smul_total
  instModulePolynomialTotal instIsScalarTowerPolynomialTotal)
open LaurentPolynomial (T T_apply T_add T_pow single_eq_C_mul_T)
variable {R : Type u} [CommRing R]
private noncomputable def laurentCoeffLin (M : Type v) [AddCommGroup M] [Module R M] (j : ℤ) :
    LaurentPolynomial R ⊗[R] M →ₗ[R] M := TensorProduct.lift (LinearMap.mk₂ R (fun p m ↦
  p.coeff j • m) (fun _ _ _ ↦ by simp [add_smul]) (fun _ _ _ ↦ by simp [smul_smul])
  (fun _ _ _ ↦ smul_add ..) (fun _ _ _ ↦ smul_comm ..))
private noncomputable def extendedReesModToLaurentR (M : ExhaustiveFilteredModule R) :
    (extendedReesModFunctor M).total →ₗ[R] LaurentPolynomial R ⊗[R] M.carrier :=
  DirectSum.toModule R ℤ _ fun i ↦
    (TensorProduct.mk R (LaurentPolynomial R) M.carrier (T (-i))).comp (M.fil i).subtype
private lemma extendedReesModToLaurentR_lof (M : ExhaustiveFilteredModule R) (i : ℤ)
    (x : M.fil i) : extendedReesModToLaurentR M
      (DirectSum.lof R ℤ (extendedReesModFunctor M).piece i x) = T (-i) ⊗ₜ[R] (x : M.carrier) := by
  rw [extendedReesModToLaurentR, DirectSum.toModule_lof]; rfl
/-- The `R[t]`-linear localization map `(extendedReesModFunctor M).total → R[t, t⁻¹] ⊗[R] M`. -/
noncomputable def extendedReesModToLaurent (M : ExhaustiveFilteredModule R) :
    let _ := instModulePolynomialTotal (extendedReesModFunctor M)
    (extendedReesModFunctor M).total →ₗ[Polynomial R] LaurentPolynomial R ⊗[R] M.carrier :=
  let _ := instModulePolynomialTotal (extendedReesModFunctor M)
  let _ := instIsScalarTowerPolynomialTotal (extendedReesModFunctor M)
  have htEnd : ∀ z, extendedReesModToLaurentR M ((extendedReesModFunctor M).tEnd z) =
      (Polynomial.X : Polynomial R) • extendedReesModToLaurentR M z := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      rw [← DirectSum.lof_eq_of R, tEnd_lof, extendedReesModToLaurentR_lof,
        extendedReesModToLaurentR_lof, extendedReesModFunctor_tMap_coe,
        castPiece_extendedReesModFunctor_coe, TensorProduct.smul_tmul', Algebra.smul_def]
      change _ = (Polynomial.toLaurent Polynomial.X * T (-i)) ⊗ₜ[R] (x : M.carrier)
      rw [Polynomial.toLaurent_X, ← T_add, show 1 + -i = -(i - 1) by omega]
    | add _ _ ha hb => simp [map_add, smul_add, ha, hb]
  { toFun := extendedReesModToLaurentR M, map_add' := map_add _
    map_smul' := fun p z ↦ by
      suffices ∀ q : Polynomial R, ∀ w,
          extendedReesModToLaurentR M (q • w) = q • extendedReesModToLaurentR M w from this p z
      intro q; induction q using Polynomial.induction_on with
      | C _ => intro _; rw [← Polynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul, map_smul]
      | add _ _ ha hb => intro _; simp [add_smul, ha, hb]
      | monomial _ _ ih =>
        intro _; rw [pow_succ, ← mul_assoc, mul_smul, ih _, X_smul_total, htEnd, ← mul_smul] }
/-- Inverting `t = Polynomial.X` on `(extendedReesModFunctor M).total` yields `R[t, t⁻¹] ⊗[R] M`. -/
theorem isLocalizedModule_extendedReesModToLaurent (M : ExhaustiveFilteredModule R) :
    let _ := instModulePolynomialTotal (extendedReesModFunctor M)
    IsLocalizedModule (Submonoid.powers (Polynomial.X : Polynomial R))
      (extendedReesModToLaurent M) := by
  classical
  let _ := instModulePolynomialTotal (extendedReesModFunctor M)
  let _ := instIsScalarTowerPolynomialTotal (extendedReesModFunctor M)
  have hinj : Function.Injective (extendedReesModToLaurent M) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro z hz; ext j
    have hc : ∀ w : (extendedReesModFunctor M).total, laurentCoeffLin M.carrier (-j)
        (extendedReesModToLaurentR M w) = (w j : M.carrier) := fun w ↦ by
      induction w using DirectSum.induction_on with
      | zero => simp
      | of i x =>
        rw [← DirectSum.lof_eq_of R, extendedReesModToLaurentR_lof, DirectSum.lof_eq_of,
          show laurentCoeffLin M.carrier (-j) (T (-i) ⊗ₜ[R] (x : M.carrier)) =
            (T (-i) : LaurentPolynomial R).coeff (-j) • (x : M.carrier) from rfl,
          DirectSum.of_apply]
        split_ifs with h <;> [(subst h; simp [T_apply]);
          simp [T_apply, show (-i = -j) ↔ False from ⟨fun h' ↦ h (by omega), False.elim⟩]]
      | add _ _ ha hb => simp [map_add, ha, hb]
    have h := congrArg (laurentCoeffLin M.carrier (-j)) hz
    rwa [map_zero, show laurentCoeffLin M.carrier (-j) (extendedReesModToLaurent M z) =
      laurentCoeffLin M.carrier (-j) (extendedReesModToLaurentR M z) from rfl, hc z] at h
  refine IsLocalizedModule.mk (fun s ↦ ?_) (fun y ↦ ?_) fun {_ _} h ↦
    ⟨1, by rw [one_smul, one_smul]; exact hinj h⟩
  · let u := (IsLocalization.map_units (LaurentPolynomial R) s).unit
    have hs : algebraMap (Polynomial R) (LaurentPolynomial R) s.1 = (u : (LaurentPolynomial R)ˣ) :=
      (IsLocalization.map_units (LaurentPolynomial R) s).unit_spec.symm
    refine ⟨⟨algebraMap (Polynomial R) (Module.End (Polynomial R) _) s.1,
      { toFun := fun y ↦ (u⁻¹ : (LaurentPolynomial R)ˣ) • y, map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun p y ↦ smul_comm (u⁻¹ : (LaurentPolynomial R)ˣ) p y },
      LinearMap.ext fun y ↦ ?_, LinearMap.ext fun y ↦ ?_⟩, rfl⟩ <;>
    · simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, Module.algebraMap_end_apply,
        one_apply_eq_self]
      rw [← algebraMap_smul (LaurentPolynomial R) s.1, hs, Units.smul_def, ← mul_smul,
        ← Units.val_mul]; simp
  · induction y using TensorProduct.inductionOn with
    | tmul p m =>
      obtain ⟨i, hm⟩ := M.exists_mem m; let k : ℕ := p.coeff.support.sup fun n ↦ (-n - i).toNat
      have hmem : ∀ n : ℤ, p.coeff n • m ∈ M.fil (-(n + k)) := fun n ↦ by
        by_cases hn : n ∈ p.coeff.support
        · exact (M.fil _).smul_mem _
            (M.antitone (by have := Finset.le_sup (f := fun t ↦ (-t - i).toNat) hn; omega) hm)
        · rw [Finsupp.notMem_support_iff.mp hn, zero_smul]; exact zero_mem _
      refine ⟨(∑ n ∈ p.coeff.support, DirectSum.lof R ℤ (extendedReesModFunctor M).piece (-(n + k))
        ⟨p.coeff n • m, hmem n⟩, ⟨Polynomial.X ^ k, k, rfl⟩), ?_⟩
      change (Polynomial.X ^ k : Polynomial R) • (p ⊗ₜ[R] m) = extendedReesModToLaurentR M _
      rw [map_sum, TensorProduct.smul_tmul', Algebra.smul_def, map_pow]
      have hp : p = ∑ n ∈ p.coeff.support, LaurentPolynomial.C (p.coeff n) * T n := by
        conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
        exact Finset.sum_congr rfl fun n _ ↦ single_eq_C_mul_T _ _
      change (Polynomial.toLaurent Polynomial.X ^ k * p) ⊗ₜ[R] m = _
      rw [Polynomial.toLaurent_X, T_pow, mul_one]; conv_lhs => rw [hp]
      rw [Finset.mul_sum, TensorProduct.sum_tmul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def, mul_smul_comm, ← T_add, add_comm,
        extendedReesModToLaurentR_lof, neg_neg, ← TensorProduct.smul_tmul]
    | add x y hx hy =>
      obtain ⟨⟨x₁, s₁⟩, h₁⟩ := hx; obtain ⟨⟨x₂, s₂⟩, h₂⟩ := hy
      change s₁.1 • x = _ at h₁; change s₂.1 • y = _ at h₂
      refine ⟨(s₂.1 • x₁ + s₁.1 • x₂, s₁ * s₂), ?_⟩
      change (s₁ * s₂).1 • (x + y) = extendedReesModToLaurent M _
      rw [Submonoid.coe_mul, smul_add, mul_smul, smul_comm s₁.1 s₂.1 x, h₁, mul_smul, h₂,
        map_add, map_smul, map_smul, add_comm]
private noncomputable def toSpecialFiber (N : GradedTorsionFreeReesModule R) :
    N.total →ₗ[R] N.specialFiber := DirectSum.toModule R ℤ N.specialFiber fun i ↦
  (DirectSum.lof R ℤ (fun k ↦ N.piece k ⧸ LinearMap.range (N.tMap k)) i).comp
    (LinearMap.range (N.tMap i)).mkQ
private lemma ker_toSpecialFiber_eq_range_tEnd (N : GradedTorsionFreeReesModule R) :
    LinearMap.ker (toSpecialFiber N) = LinearMap.range N.tEnd := by
  classical
  have happly (z : N.total) (j : ℤ) : toSpecialFiber N z j = (LinearMap.range (N.tMap j)).mkQ
      (z j) := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      rw [← DirectSum.lof_eq_of R, toSpecialFiber, DirectSum.toModule_lof, LinearMap.comp_apply,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_apply, DirectSum.of_apply]
      split_ifs with h <;> [(subst h; rfl); simp]
    | add _ _ ha hb => simp [map_add, ha, hb]
  refine le_antisymm (fun z hz ↦ ?_) (LinearMap.range_le_iff_comap.mpr (le_antisymm le_top ?_))
  · have hmem : ∀ j : ℤ, z j ∈ LinearMap.range (N.tMap j) := fun j ↦ by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← happly z j,
        LinearMap.mem_ker.mp hz, DirectSum.zero_apply]
    choose y hy using hmem; refine ⟨∑ j ∈ z.support, DirectSum.lof R ℤ N.piece (j + 1) (y j), ?_⟩
    rw [map_sum]; simp_rw [tEnd_lof_add_one, hy, DirectSum.lof_eq_of]
    exact DirectSum.sum_support_of z
  · intro z _; rw [Submodule.mem_comap, LinearMap.mem_ker]
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      rw [← DirectSum.lof_eq_of R, tEnd_lof, toSpecialFiber, DirectSum.toModule_lof,
        LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _), map_zero]
    | add _ _ ha hb => simp [map_add, ha, hb]
/-- Special fiber isomorphism `N.total / X • N.total ≃ₗ[R] N.specialFiber`. -/
noncomputable def specialFiberTotalEquiv (N : GradedTorsionFreeReesModule R) :
    let _ := instModulePolynomialTotal N; let _ := instIsScalarTowerPolynomialTotal N
    (N.total ⧸ ((Polynomial.X : Polynomial R) •
      (⊤ : Submodule (Polynomial R) N.total)).restrictScalars R) ≃ₗ[R] N.specialFiber :=
  let _ := instModulePolynomialTotal N; let _ := instIsScalarTowerPolynomialTotal N
  have hrange : LinearMap.range N.tEnd =
      ((Polynomial.X : Polynomial R) • (⊤ : Submodule (Polynomial R) N.total)).restrictScalars R :=
    SetLike.ext fun z ↦ by
      rw [LinearMap.mem_range, Submodule.restrictScalars_mem,
        Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, Submodule.mem_top, by rwa [X_smul_total]⟩,
        fun ⟨y, _, hy⟩ ↦ ⟨y, by rwa [← X_smul_total]⟩⟩
  have hsurj : Function.Surjective (toSpecialFiber N) := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of i q =>
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨DirectSum.lof R ℤ N.piece i x, by rw [toSpecialFiber, DirectSum.toModule_lof]; rfl⟩
    | add _ _ hx hy => obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ a b⟩
  (Submodule.quotEquivOfEq _ _ hrange.symm).trans
    ((Submodule.quotEquivOfEq _ _ (ker_toSpecialFiber_eq_range_tEnd N).symm).trans
      (LinearMap.quotKerEquivOfSurjective (toSpecialFiber N) hsurj))
/-- Special fiber equivalence `(extendedReesModFunctor M).specialFiber ≃ₗ[R] M.AssociatedGraded`. -/
noncomputable def specialFiberReesEquivAssociatedGraded (M : ExhaustiveFilteredModule R) :
    (extendedReesModFunctor M).specialFiber ≃ₗ[R] M.AssociatedGraded :=
  DFinsupp.mapRange.linearEquiv fun i ↦ Submodule.quotEquivOfEq _ _ <| by
    ext ⟨x, _⟩
    exact ⟨fun ⟨y, hy⟩ ↦ by
        have hc : (y : M.carrier) = x := congrArg Subtype.val hy; exact hc ▸ y.2,
      fun hy ↦ ⟨⟨x, hy⟩, rfl⟩⟩
/-- Combined `t = 0` special fiber identification `N.total / t N.total ≃ₗ[R] M.AssociatedGraded`. -/
noncomputable def specialFiberTotalEquivAssociatedGraded (M : ExhaustiveFilteredModule R) :
    let _ := instModulePolynomialTotal (extendedReesModFunctor M)
    let _ := instIsScalarTowerPolynomialTotal (extendedReesModFunctor M)
    ((extendedReesModFunctor M).total ⧸ ((Polynomial.X : Polynomial R) •
      (⊤ : Submodule (Polynomial R) (extendedReesModFunctor M).total)).restrictScalars R) ≃ₗ[R]
      M.AssociatedGraded :=
  (specialFiberTotalEquiv (extendedReesModFunctor M)).trans
    (specialFiberReesEquivAssociatedGraded M)
/-- Summary theorem for generic `[t⁻¹]` and special `t = 0` fiber identifications. -/
theorem specialFiberRees_eq_associatedGraded_iso (M : ExhaustiveFilteredModule.{u, v} R)
    {A : Type w} [CommRing A] [Algebra R A] (F : RingZFiltration R A) :
    let _ := instModulePolynomialTotal (extendedReesModFunctor M)
    let _ := instIsScalarTowerPolynomialTotal (extendedReesModFunctor M)
    let _ := RingZFiltration.instGCommRingGradedPiece F
    let _ := RingZFiltration.instGAlgebraGradedPiece F
    IsLocalizedModule (Submonoid.powers (Polynomial.X : Polynomial R))
      (extendedReesModToLaurent M) ∧
      Nonempty (underlyingColimit (extendedReesModFunctor M) ≃ₗ[R] M.carrier) ∧
      Nonempty (((extendedReesModFunctor M).total ⧸ ((Polynomial.X : Polynomial R) •
        (⊤ : Submodule (Polynomial R) (extendedReesModFunctor M).total)).restrictScalars R) ≃ₗ[R]
        M.AssociatedGraded) ∧
      Nonempty ((extendedReesModFunctor M).specialFiber ≃ₗ[R] M.AssociatedGraded) ∧
      Nonempty ((extendedReesSubalgebra F ⧸ Ideal.span {extendedReesParam F}) ≃ₐ[R]
        AssociatedGradedZ F) :=
  ⟨isLocalizedModule_extendedReesModToLaurent M,
    ⟨(underlyingFilteredExtendedReesEquiv M).toLinearEquiv⟩,
    ⟨specialFiberTotalEquivAssociatedGraded M⟩, ⟨specialFiberReesEquivAssociatedGraded M⟩,
    ⟨specialFiberReesAlgebraIso F⟩⟩
end GenericAndSpecialFibers

/-! ### Section 4: `p`-Adic Artin--Rees, Completion Stability, and Sharp Witnesses -/

section PadicCompletionStability
open AdicCompletion (mk mk_surjective mk_apply_coe mk_zero_of map_val_apply
  AdicCauchySequence eval eval_of)
variable {R : Type u} [CommRing R]
/-- Bounded-torsion `p`-adic Artin--Rees lemma without Noetherian hypotheses. -/
theorem padicArtinRees_preimage_le (p : ℕ) {A : Type v} {B : Type w} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (ι : A →ₗ[R] B) (hι : Function.Injective ι)
    (hbd : Module.HasBoundedPTorsion p (B ⧸ LinearMap.range ι)) :
    ∃ k : ℕ, ∀ n : ℕ, (Ideal.span {(p : R)} ^ (n + k) • (⊤ : Submodule R B)).comap ι ≤
      Ideal.span {(p : R)} ^ n • (⊤ : Submodule R A) := by
  obtain ⟨k, hk⟩ := hbd.exists_bound; refine ⟨k, fun n a ha ↦ ?_⟩
  rw [Submodule.mem_comap, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at ha; obtain ⟨b, -, hb⟩ := ha
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hb
  have hqk : (p ^ k) • Submodule.Quotient.mk (p := LinearMap.range ι) b = 0 := hk _ ⟨n + k, by
    rw [← Submodule.Quotient.mk_smul, hb]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hqk; obtain ⟨a₀, ha₀⟩ := hqk
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨a₀, Submodule.mem_top, by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact hι (by rw [map_nsmul, ha₀, ← mul_nsmul, ← pow_add, add_comm k n, hb])⟩
/-- `p`-adic completion preserves injectivity when `B / im(ι)` has bounded `p`-torsion. -/
theorem padicCompletion_map_injective_of_hasBoundedPTorsion (p : ℕ) {A : Type v} {B : Type w}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (ι : A →ₗ[R] B)
    (hι : Function.Injective ι) (hbd : Module.HasBoundedPTorsion p (B ⧸ LinearMap.range ι)) :
    Function.Injective (AdicCompletion.map (Ideal.span {(p : R)}) ι) := by
  let I : Ideal R := Ideal.span {(p : R)}; obtain ⟨k, hk⟩ := padicArtinRees_preimage_le p ι hι hbd
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro x hx
  obtain ⟨a, rfl⟩ := mk_surjective I A x
  refine mk_zero_of I A a ⟨0, fun n _ ↦ ⟨n + k, by omega, n, by omega, hk n ?_⟩⟩
  simpa [map_val_apply, mk_apply_coe, Submodule.mkQ_apply, LinearMap.reduceModIdeal_apply,
    Submodule.Quotient.mk_eq_zero] using congrArg (fun z : AdicCompletion I B ↦ z.val (n + k)) hx
/-- `p`-adic completion preserves short exact sequences under bounded `p`-torsion. -/
theorem padicCompletion_exact_of_hasBoundedPTorsion (p : ℕ) {A : Type v} {B : Type w} {C : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (hbd : Module.HasBoundedPTorsion p C) :
    Function.Exact (AdicCompletion.map (Ideal.span {(p : R)}) f)
      (AdicCompletion.map (Ideal.span {(p : R)}) g) := by
  let I : Ideal R := Ideal.span {(p : R)}; let S (m : ℕ) : Submodule R B := I ^ m • ⊤
  have hbdQ : Module.HasBoundedPTorsion p (B ⧸ LinearMap.range f) := let _ := hbd
    Module.HasBoundedPTorsion.of_linearEquiv ((Submodule.quotEquivOfEq _ _
      hfg.linearMap_ker_eq.symm).trans (LinearMap.quotKerEquivOfSurjective g hg)).symm
  obtain ⟨k, hk⟩ := padicArtinRees_preimage_le p f hf hbdQ
  refine LinearMap.exact_of_comp_eq_zero_of_ker_le_range
    (by rw [AdicCompletion.map_comp, hfg.linearMap_comp_eq_zero, AdicCompletion.map_zero])
    fun y hy ↦ ?_
  obtain ⟨b, rfl⟩ := mk_surjective I B y
  choose a ha using fun n : ℕ ↦ (by
    have hm : g (b (k + n)) ∈ Submodule.map g (S (k + n)) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hg]
      simpa [map_val_apply, LinearMap.reduceModIdeal_apply] using
        congrArg (fun z : AdicCompletion I C ↦ z.val (k + n)) (LinearMap.mem_ker.mp hy)
    obtain ⟨d, hd, hgd⟩ := hm; obtain ⟨a, ha⟩ := (hfg (b (k + n) - d)).mp (by simp [hgd])
    exact ⟨a, by rw [ha]; simpa [sub_sub_cancel_left] using (S (k + n)).neg_mem hd⟩ :
      ∃ a : A, f a - b (k + n) ∈ S (k + n))
  have hsub : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → S m₂ ≤ S m₁ := fun hm ↦
    Submodule.smul_mono_left (Ideal.pow_le_pow_right hm)
  have hcauchy : ∀ n : ℕ, a n ≡ a (n + 1) [SMOD (I ^ n • ⊤ : Submodule R A)] := fun n ↦ by
    rw [SModEq.sub_mem, ← Submodule.neg_mem_iff, neg_sub]; apply hk n
    have h2 : b (k + (n + 1)) - b (k + n) ∈ S (n + k) := by
      rw [show n + k = k + n by omega, ← Submodule.Quotient.eq]
      exact AdicCauchySequence.mk_eq_mk (by omega) b
    rw [Submodule.mem_comap, map_sub]
    convert (S (n + k)).sub_mem ((S (n + k)).add_mem (hsub (by omega) (ha (n + 1))) h2)
      (hsub (by omega) (ha n)) using 1; abel
  refine ⟨mk I A (AdicCauchySequence.mk I A a hcauchy), AdicCompletion.ext fun n ↦ ?_⟩
  simp only [map_val_apply, mk_apply_coe, Submodule.mkQ_apply, LinearMap.reduceModIdeal_apply]
  change Submodule.Quotient.mk (p := S n) (f (a n)) = Submodule.Quotient.mk (p := S n) (b n)
  exact ((Submodule.Quotient.eq _).mpr (hsub (by omega) (ha n))).trans
    (AdicCauchySequence.mk_eq_mk (by omega) b)
/-- Termwise `p`-adic completion of a graded torsion-free Rees module. -/
@[expose, reducible] noncomputable def GradedTorsionFreeReesModule.padicCompletion
    (N : GradedTorsionFreeReesModule R) (p : ℕ)
    (hbd : ∀ i : ℤ, Module.HasBoundedPTorsion p (N.piece i ⧸ LinearMap.range (N.tMap i))) :
    GradedTorsionFreeReesModule R where
  piece i := AdicCompletion (Ideal.span {(p : R)}) (N.piece i)
  tMap i := (AdicCompletion.map (Ideal.span {(p : R)}) (N.tMap i)).restrictScalars R
  tMap_injective i :=
    padicCompletion_map_injective_of_hasBoundedPTorsion p (N.tMap i) (N.tMap_injective i) (hbd i)
/-- Special-fiber commutation with `p`-adic completion under bounded `p`-torsion. -/
theorem padicCompletion_specialFiber_exact (N : GradedTorsionFreeReesModule R) (p : ℕ)
    (hbd : ∀ i : ℤ, Module.HasBoundedPTorsion p (N.piece i ⧸ LinearMap.range (N.tMap i)))
    (i : ℤ) : Function.Exact ((N.padicCompletion p hbd).tMap i) ((AdicCompletion.map
      (Ideal.span {(p : R)}) (LinearMap.range (N.tMap i)).mkQ).restrictScalars R) ∧
      Nonempty (((N.padicCompletion p hbd).piece i ⧸
        LinearMap.range ((N.padicCompletion p hbd).tMap i)) ≃ₗ[R]
        AdicCompletion (Ideal.span {(p : R)}) (N.piece i ⧸ LinearMap.range (N.tMap i))) := by
  have hex := padicCompletion_exact_of_hasBoundedPTorsion p (N.tMap_injective i)
    (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)) (Submodule.mkQ_surjective _) (hbd i)
  have hker : LinearMap.ker ((AdicCompletion.map (Ideal.span {(p : R)})
      (LinearMap.range (N.tMap i)).mkQ).restrictScalars R) =
      LinearMap.range ((N.padicCompletion p hbd).tMap i) :=
    SetLike.ext fun z ↦ SetLike.ext_iff.mp (LinearMap.exact_iff.mp hex) z
  exact ⟨LinearMap.exact_iff.mpr hker, ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (AdicCompletion.map_surjective _
      (Submodule.mkQ_surjective _)))⟩⟩
/-- The `p`-adic `ℤ`-filtration on `ℤ`. -/
@[expose, reducible] def padicIntZFiltration (p : ℕ) : RingZFiltration ℤ ℤ :=
  RingZFiltration.ofIdealAdic (Ideal.span {(p : ℤ)})
/-- The `p`-adic exhaustive `ℤ`-filtered `ℤ`-module `(ℤ, (p)^•)`. -/
@[expose, reducible] def padicIntFilteredMod (p : ℕ) : ExhaustiveFilteredModule ℤ where
  carrier := ℤ; fil := (padicIntZFiltration p).fil; antitone := (padicIntZFiltration p).antitone
  exhaustive := (RingZFiltration.isExhaustive_iff _).mp (RingZFiltration.ofIdealAdic_isExhaustive _)
private lemma not_one_mem_span_prime {p : ℕ} (hp : p.Prime) : (1 : ℤ) ∉ Ideal.span {(p : ℤ)} :=
  fun h ↦ by
    have h1 := isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h)
    rw [Int.isUnit_iff] at h1; have := hp.two_le; omega
/-- Non-degenerate positive witness: `ℤ` with the `p`-adic filtration for prime `p`. -/
theorem padicInt_positive_witness (p : ℕ) [hp : Fact p.Prime] :
    Nontrivial (extendedReesSubalgebra (padicIntZFiltration p)) ∧
      Nontrivial ((extendedReesModFunctor (padicIntFilteredMod p)).specialFiber) ∧
      (∀ i : ℤ, Module.HasBoundedPTorsion p
        ((extendedReesModFunctor (padicIntFilteredMod p)).piece i ⧸
          LinearMap.range ((extendedReesModFunctor (padicIntFilteredMod p)).tMap i))) ∧
      (∀ hbd, Nontrivial
        (((extendedReesModFunctor (padicIntFilteredMod p)).padicCompletion p hbd).piece 0)) := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  refine ⟨inferInstance, ⟨⟨DirectSum.of _ 0 ((LinearMap.range _).mkQ ⟨(1 : ℤ), by simp⟩), 0,
    fun h ↦ not_one_mem_span_prime hp.1 ?_⟩⟩, fun i ↦ Module.HasBoundedPTorsion.of_nsmul_eq_zero
    fun q ↦ ?_, fun hbd ↦ ⟨⟨AdicCompletion.of I _ (⟨(1 : ℤ), by simp⟩ :
      (padicIntFilteredMod p).fil 0), 0, fun h ↦ not_one_mem_span_prime hp.1 ?_⟩⟩⟩
  · have hq := congrArg (fun z : (extendedReesModFunctor _).specialFiber ↦ z 0) h
    rw [DirectSum.of_eq_same, DirectSum.zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨y, hy⟩ := hq; have hc : (y : ℤ) = 1 := congrArg Subtype.val hy; simpa [hc] using y.2
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨⟨p • x.1, ?_⟩, Subtype.ext rfl⟩; change (p • x.1) ∈ I.extendedReesPiece (i + 1)
    by_cases hi : i < 0
    · rw [if h0 : i + 1 = 0 then h0 ▸ I.extendedReesPiece_zero else I.extendedReesPiece_of_neg
        (by omega)]; trivial
    · have hx : x.1 ∈ I.extendedReesPiece i := x.2
      rw [I.extendedReesPiece_of_nonneg (by omega : 0 ≤ i)] at hx
      rw [I.extendedReesPiece_of_nonneg (by omega : 0 ≤ i + 1),
        show (i + 1).toNat = i.toNat + 1 by omega, pow_succ']
      simpa [zsmul_eq_mul] using Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hx
  · have hv := congrArg (fun z ↦ eval I _ 1 z) h
    rw [eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, pow_one,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hv
    obtain ⟨⟨b, _⟩, -, hb⟩ := hv; have hb' : (p : ℤ) * b = 1 := congrArg Subtype.val hb
    exact Ideal.mem_span_singleton.mpr ⟨b, by rw [← hb', mul_comm]⟩
/-- Sharp negative witness: `ℤ ↪ ℤ[1/p]` loses injectivity upon `p`-adic completion. -/
theorem padicInt_negative_witness (p : ℕ) [hp : Fact p.Prime] :
    let ι : ℤ →ₗ[ℤ] Localization.Away (p : ℤ) := Algebra.linearMap ℤ (Localization.Away (p : ℤ))
    Function.Injective ι ∧
      ¬ Module.HasBoundedPTorsion p (Localization.Away (p : ℤ) ⧸ LinearMap.range ι) ∧
      Subsingleton (AdicCompletion (Ideal.span {(p : ℤ)}) (Localization.Away (p : ℤ))) ∧
      ¬ Function.Injective (AdicCompletion.map (Ideal.span {(p : ℤ)}) ι) := by
  intro ι; let L := Localization.Away (p : ℤ); let f := algebraMap ℤ L
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}; let q : L := IsLocalization.Away.invSelf (p : ℤ)
  have hinj : Function.Injective ι := IsLocalization.injective L (M := Submonoid.powers (p : ℤ))
    fun _ ⟨k, hk⟩ ↦ mem_nonZeroDivisors_iff_ne_zero.mpr <|
      hk ▸ pow_ne_zero k (Int.natCast_ne_zero.mpr hp.1.ne_zero)
  have hsub : Subsingleton (AdicCompletion I L) := ⟨fun _ _ ↦ AdicCompletion.ext fun n ↦
    (Submodule.Quotient.subsingleton_iff.mpr <| eq_top_iff.mpr fun y _ ↦ by
      have hy : ((p : ℤ) ^ n) • (q ^ n * y) = y := by
        rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, ← map_natCast f p, ← mul_assoc,
          ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul]
      exact hy ▸ Submodule.smul_mem_smul
        (Ideal.span_singleton_pow (p : ℤ) n ▸ Ideal.subset_span (Set.mem_singleton _))
        Submodule.mem_top).elim _ _⟩
  refine ⟨hinj, fun hbd ↦ ?_, hsub, fun hinjMap ↦ ?_⟩
  · obtain ⟨B, hB⟩ := hbd.exists_bound
    have h0 : (p ^ (B + 1)) • Submodule.Quotient.mk (p := LinearMap.range ι) (q ^ (B + 1)) = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; refine ⟨1, ?_⟩
      change f 1 = p ^ (B + 1) • q ^ (B + 1)
      rw [map_one, nsmul_eq_mul, Nat.cast_pow, ← map_natCast f p, ← mul_pow,
        IsLocalization.Away.mul_invSelf, one_pow]
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp <|
      (Submodule.Quotient.mk_smul (LinearMap.range ι) (p ^ B) (q ^ (B + 1))).trans
        (hB _ ⟨B + 1, h0⟩)
    change f z = p ^ B • q ^ (B + 1) at hz
    have hz1 : ι ((p : ℤ) * z) = 1 := by
      change f ((p : ℤ) * z) = 1
      rw [map_mul, hz, nsmul_eq_mul, Nat.cast_pow, ← map_natCast f p,
        show f (p : ℤ) * (f (p : ℤ) ^ B * q ^ (B + 1)) = (f (p : ℤ) * q) ^ (B + 1) by ring,
        IsLocalization.Away.mul_invSelf, one_pow]
    exact not_one_mem_span_prime hp.1 (Ideal.mem_span_singleton.mpr
      ⟨z, (hinj (hz1.trans (map_one f).symm)).symm⟩)
  · have h1 : AdicCompletion.of I ℤ 1 ≠ 0 := fun h ↦ by
      have hv := congrArg (fun z ↦ eval I ℤ 1 z) h
      rw [eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, pow_one,
        Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at hv
      change (1 : ℤ) ∈ Ideal.map (RingHom.id ℤ) I at hv; rw [Ideal.map_id] at hv
      exact not_one_mem_span_prime hp.1 hv
    exact h1 (hinjMap (hsub.elim _ _))
end PadicCompletionStability
end RingTheory.PrismNygaardReesSen
