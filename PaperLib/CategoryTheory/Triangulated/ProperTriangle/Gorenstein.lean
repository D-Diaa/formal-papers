module

public import PaperLib.CategoryTheory.Triangulated.ProperTriangle.ExactSequence
import Mathlib.Data.ENat.Lattice

/-!
# Relative Gorenstein Projective and Injective Objects in Triangulated Categories

Develops Asadollahi–Salarian's relative Gorenstein homological algebra for a proper class of
triangles `ξ` in a pretriangulated or triangulated category `C`:
* Gorenstein closures `ProperClass.gorensteinClosure` (both covariant and contravariant
  `Hom`-exactness) and `ProperClass.contravariantGorensteinClosure` (contravariant `Hom`-exactness),
  together with their iterated hierarchies `iterGorensteinClosure`,
  `iterContravariantGorensteinClosure`, `iterGP`, and `iterContraGP`.
* Relative `ξ`-Gorenstein projective (`ProperClass.gorensteinProjective`) and `ξ`-Gorenstein
  injective (`ProperClass.gorensteinInjective`) objects, together with shift, isomorphism,
  zero-object, and binary biproduct closures.
* Orthogonal vanishing `ext_zero_of_gorensteinProjective`: every `ξ`-triangle `P ⟶ E ⟶ G ⟶ P⟦1⟧`
  with `P ∈ ξ.projective` and `G ∈ ξ.gorensteinProjective` splits.
* Coinduction constructors for `Resolution` and `Coresolution`, the horseshoe extension theorem
  ([AS04, Thm. 3.11]) showing `ξ.gorensteinProjective` is closed under `ξ`-extensions, and retract
  (direct summand) closure ([AS04, Prop. 3.12]).
* Finite `ξ`-Gorenstein projective dimension `ProperClass.HasGorensteinProjDimLe` and
  `ProperClass.gpd : C → ℕ∞`.

## Main declarations

* `PaperLib.CategoryTheory.Triangulated.ProperClass.gorensteinClosure`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.contravariantGorensteinClosure`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.iterGorensteinClosure`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.iterContravariantGorensteinClosure`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.iterGP`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.iterContraGP`.
* `PaperLib.CategoryTheory.Triangulated.ProperClass.gorensteinProjective`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.gorensteinInjective`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.ext_zero_of_gorensteinProjective`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.gorensteinProjective_extension`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.gorensteinProjective_of_retract`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.biprod_gorensteinProjective_iff`
  (`instIsStableUnderRetractsGorensteinProjective`).
* `PaperLib.CategoryTheory.Triangulated.ProperClass.HasGorensteinProjDimLe`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.gpd`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.gpd_le_iff`.

## References

* J. Asadollahi and Sh. Salarian, *Gorenstein objects in triangulated categories*, J. Algebra 281
  (2004), no. 1, 264–286, doi:10.1016/j.jalgebra.2004.07.027.
* S. Sather-Wagstaff, T. Sharif, and D. White, *Stability of Gorenstein categories*, J. London
  Math. Soc. 77 (2008), no. 2, 481–502, doi:10.1112/jlms/jdm124.
* A. Beligiannis, *Relative Homological Algebra and Purity in Triangulated Categories*, J. Algebra
  227 (2000), no. 1, 268–361, doi:10.1006/jabr.1999.8237.
* A. Neeman, *Triangulated Categories*, Annals of Mathematics Studies 148, Princeton University
  Press, 2001, doi:10.1515/9781400837212.
* D. Happel, *Triangulated Categories in the Representation of Finite Dimensional Algebras*,
  LMS Lecture Note Series 119, Cambridge University Press, 1988, doi:10.1017/cbo9780511629228.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, doi:10.1017/cbo9781139644136.
-/

public section

universe v u

namespace PaperLib.CategoryTheory.Triangulated

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
  _root_.CategoryTheory.Triangulated Preadditive ZeroObject

namespace ProperClass

section ExactSeqTransport

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

private def exactSeqTriangleIso {ξ : ProperClass C} (S : ExactSeq ξ) (n : ℤ) :
    S.triangle n ≅ Triangle.mk (S.mor₁ n) (S.mor₂ n) (S.mor₃ n) :=
  Iso.refl (S.triangle n)

private abbrev shiftIndexKer {ξ : ProperClass C} (S : ExactSeq ξ) (k n : ℤ) : C :=
  S.ker (n + k)

private lemma shiftIndexKer_eq {ξ : ProperClass C} (S : ExactSeq ξ) (k n : ℤ) :
    shiftIndexKer S k (n + 1) = S.ker ((n + k) + 1) :=
  congrArg S.ker (add_right_comm n 1 k)

private def shiftIndex {ξ : ProperClass C} (S : ExactSeq ξ) (k : ℤ) : ExactSeq ξ where
  obj n := S.obj (n + k)
  ker := shiftIndexKer S k
  mor₁ n := eqToHom (shiftIndexKer_eq S k n) ≫ S.mor₁ (n + k)
  mor₂ n := S.mor₂ (n + k)
  mor₃ n := S.mor₃ (n + k) ≫ (eqToHom (shiftIndexKer_eq S k n).symm)⟦(1 : ℤ)⟧'
  mem n := by
    refine ξ.mem_of_iso (S.mem (n + k)) ?_
    refine Triangle.isoMk _ _ (eqToIso (shiftIndexKer_eq S k n).symm)
      (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
    · dsimp only [Triangle.mk]
      rw [Iso.refl_hom, Category.comp_id, eqToIso.hom, ← Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.id_comp]
    · dsimp only [Triangle.mk]
      rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    · dsimp only [Triangle.mk]
      rw [Iso.refl_hom, Category.id_comp, eqToIso.hom]

private lemma shiftIndex_ker {ξ : ProperClass C} (S : ExactSeq ξ) (k n : ℤ) :
    (shiftIndex S k).ker n = S.ker (n + k) := rfl

private lemma shiftIndex_isContravariantHomExact {ξ : ProperClass C} (S : ExactSeq ξ) (k : ℤ)
    {𝒳 : ObjectProperty C} (h : S.IsContravariantHomExact 𝒳) :
    (shiftIndex S k).IsContravariantHomExact 𝒳 := by
  rw [ExactSeq.isContravariantHomExact_iff]
  intro n
  refine ((ExactSeq.isContravariantHomExact_iff S 𝒳).mp h (n + k)).of_iso ?_
  refine (exactSeqTriangleIso S (n + k)).trans ((Triangle.isoMk
    (Triangle.mk (S.mor₁ (n + k)) (S.mor₂ (n + k)) (S.mor₃ (n + k)))
    (Triangle.mk ((shiftIndex S k).mor₁ n) ((shiftIndex S k).mor₂ n)
      ((shiftIndex S k).mor₃ n))
    (eqToIso (shiftIndexKer_eq S k n).symm) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_).trans
      (exactSeqTriangleIso (shiftIndex S k) n).symm)
  · dsimp only [Triangle.mk, shiftIndex]
    rw [Iso.refl_hom, Category.comp_id, eqToIso.hom, ← Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp]
  · dsimp only [Triangle.mk, shiftIndex]
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  · dsimp only [Triangle.mk, shiftIndex]
    rw [Iso.refl_hom, Category.id_comp, eqToIso.hom]

private def replaceKerZeroKer {ξ : ProperClass C} (S : ExactSeq ξ) (A : C) (n : ℤ) : C :=
  if n = 0 then A else S.ker n

private noncomputable def replaceKerZeroIso {ξ : ProperClass C} {S : ExactSeq ξ} {A : C}
    (e : S.ker 0 ≅ A) (n : ℤ) : replaceKerZeroKer S A n ≅ S.ker n :=
  if h : n = 0 then
    (eqToIso (ite_eq_left h)).trans (e.symm.trans (eqToIso (congrArg S.ker h.symm)))
  else
    eqToIso (ite_eq_right h)

private noncomputable def replaceKerZero {ξ : ProperClass C} (S : ExactSeq ξ) {A : C}
    (e : S.ker 0 ≅ A) : ExactSeq ξ where
  obj := S.obj
  ker := replaceKerZeroKer S A
  mor₁ n := (replaceKerZeroIso e (n + 1)).hom ≫ S.mor₁ n
  mor₂ n := S.mor₂ n ≫ (replaceKerZeroIso e n).inv
  mor₃ n := (replaceKerZeroIso e n).hom ≫ S.mor₃ n ≫
    (replaceKerZeroIso e (n + 1)).inv⟦(1 : ℤ)⟧'
  mem n := by
    refine ξ.mem_of_iso (S.mem n) ?_
    refine Triangle.isoMk _ _ (replaceKerZeroIso e (n + 1)).symm (Iso.refl _)
      (replaceKerZeroIso e n).symm ?_ ?_ ?_
    · dsimp only [Triangle.mk]
      rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.inv_hom_id_assoc]
    · dsimp only [Triangle.mk]
      rw [Iso.refl_hom, Iso.symm_hom, Category.id_comp]
    · dsimp only [Triangle.mk]
      simp only [Iso.symm_hom, Iso.inv_hom_id_assoc]

private lemma replaceKerZero_ker_zero {ξ : ProperClass C} (S : ExactSeq ξ) {A : C}
    (e : S.ker 0 ≅ A) : (replaceKerZero S e).ker 0 = A := by
  dsimp [replaceKerZero, replaceKerZeroKer]

private lemma replaceKerZero_obj {ξ : ProperClass C} (S : ExactSeq ξ) {A : C}
    (e : S.ker 0 ≅ A) (n : ℤ) : (replaceKerZero S e).obj n = S.obj n := rfl

private noncomputable def replaceKerZeroTriangleIso {ξ : ProperClass C} (S : ExactSeq ξ)
    {A : C} (e : S.ker 0 ≅ A) (n : ℤ) :
    S.triangle n ≅ (replaceKerZero S e).triangle n := by
  refine (exactSeqTriangleIso S n).trans
    ((Triangle.isoMk (Triangle.mk (S.mor₁ n) (S.mor₂ n) (S.mor₃ n))
      (Triangle.mk ((replaceKerZero S e).mor₁ n)
        ((replaceKerZero S e).mor₂ n) ((replaceKerZero S e).mor₃ n))
        (replaceKerZeroIso e (n + 1)).symm (Iso.refl _)
        (replaceKerZeroIso e n).symm ?_ ?_ ?_).trans
      (exactSeqTriangleIso (replaceKerZero S e) n).symm)
  · dsimp only [Triangle.mk, replaceKerZero]
    rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.inv_hom_id_assoc]
  · dsimp only [Triangle.mk, replaceKerZero]
    rw [Iso.refl_hom, Iso.symm_hom, Category.id_comp]
  · dsimp only [Triangle.mk, replaceKerZero]
    simp only [Iso.symm_hom, Iso.inv_hom_id_assoc]

private lemma replaceKerZero_isContravariantHomExact {ξ : ProperClass C} (S : ExactSeq ξ)
    {A : C} (e : S.ker 0 ≅ A) {𝒳 : ObjectProperty C} (h : S.IsContravariantHomExact 𝒳) :
    (replaceKerZero S e).IsContravariantHomExact 𝒳 := by
  rw [ExactSeq.isContravariantHomExact_iff]
  intro n
  exact ((ExactSeq.isContravariantHomExact_iff S 𝒳).mp h n).of_iso
    (replaceKerZeroTriangleIso S e n)

private lemma replaceKerZero_isCovariantHomExact {ξ : ProperClass C} (S : ExactSeq ξ)
    {A : C} (e : S.ker 0 ≅ A) {𝒳 : ObjectProperty C} (h : S.IsCovariantHomExact 𝒳) :
    (replaceKerZero S e).IsCovariantHomExact 𝒳 := by
  rw [ExactSeq.isCovariantHomExact_iff]
  intro n
  exact ((ExactSeq.isCovariantHomExact_iff S 𝒳).mp h n).of_iso
    (replaceKerZeroTriangleIso S e n)

end ExactSeqTransport

section GorensteinClosureDefs

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The **Gorenstein closure** `ξ.gorensteinClosure 𝒳` (denoted `𝒢(𝒳)` in Sather-Wagstaff–
Sharif–White) consists of objects `A` appearing as degree-`0` kernels of two-sided `ξ`-exact
sequences with terms in `𝒳` that are both contravariantly and covariantly `𝒳`-`Hom`-exact. -/
def gorensteinClosure (ξ : ProperClass C) (𝒳 : ObjectProperty C) : ObjectProperty C :=
  fun A ↦ ∃ S : ExactSeq ξ, (∀ n : ℤ, 𝒳 (S.obj n)) ∧
    S.IsContravariantHomExact 𝒳 ∧ S.IsCovariantHomExact 𝒳 ∧ S.ker 0 = A

/-- Definitional unfolding of `ProperClass.gorensteinClosure`. -/
theorem gorensteinClosure_def (ξ : ProperClass C) (𝒳 : ObjectProperty C) (A : C) :
    ξ.gorensteinClosure 𝒳 A ↔ ∃ S : ExactSeq ξ, (∀ n : ℤ, 𝒳 (S.obj n)) ∧
      S.IsContravariantHomExact 𝒳 ∧ S.IsCovariantHomExact 𝒳 ∧ S.ker 0 = A := Iff.rfl

/-- The **contravariant Gorenstein closure** `ξ.contravariantGorensteinClosure 𝒳` consists of
objects `A` appearing as degree-`0` kernels of contravariantly `𝒳`-`Hom`-exact two-sided `ξ`-exact
sequences with terms in `𝒳`. -/
def contravariantGorensteinClosure (ξ : ProperClass C) (𝒳 : ObjectProperty C) :
    ObjectProperty C :=
  fun A ↦ ∃ S : ExactSeq ξ, (∀ n : ℤ, 𝒳 (S.obj n)) ∧
    S.IsContravariantHomExact 𝒳 ∧ S.ker 0 = A

/-- Definitional unfolding of `ProperClass.contravariantGorensteinClosure`. -/
theorem contravariantGorensteinClosure_def (ξ : ProperClass C) (𝒳 : ObjectProperty C)
    (A : C) :
    ξ.contravariantGorensteinClosure 𝒳 A ↔ ∃ S : ExactSeq ξ, (∀ n : ℤ, 𝒳 (S.obj n)) ∧
      S.IsContravariantHomExact 𝒳 ∧ S.ker 0 = A := Iff.rfl

lemma gorensteinClosure_le_contravariant (ξ : ProperClass C) (𝒳 : ObjectProperty C) :
    ξ.gorensteinClosure 𝒳 ≤ ξ.contravariantGorensteinClosure 𝒳 :=
  fun _ ⟨S, hobj, hcontra, _, hker⟩ ↦ ⟨S, hobj, hcontra, hker⟩

lemma le_gorensteinClosure (ξ : ProperClass C) (𝒳 : ObjectProperty C) [𝒳.ContainsZero]
    [𝒳.IsClosedUnderIsomorphisms] :
    𝒳 ≤ ξ.gorensteinClosure 𝒳 := by
  intro A hA
  refine ⟨ExactSeq.splitAtZero ξ A, ?_, ExactSeq.splitAtZero_isContravariantHomExact ξ 𝒳 A,
    ExactSeq.splitAtZero_isCovariantHomExact ξ 𝒳 A, ExactSeq.splitAtZero_ker_zero ξ A⟩
  exact ExactSeq.splitAtZero_obj_mem ξ (𝒳.prop_zero) hA

lemma le_contravariantGorensteinClosure (ξ : ProperClass C) (𝒳 : ObjectProperty C)
    [𝒳.ContainsZero] [𝒳.IsClosedUnderIsomorphisms] : 𝒳 ≤ ξ.contravariantGorensteinClosure 𝒳 :=
  (ξ.le_gorensteinClosure 𝒳).trans (ξ.gorensteinClosure_le_contravariant 𝒳)

/-- `ξ.gorensteinClosure 𝒳` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsGorensteinClosure (ξ : ProperClass C)
    (𝒳 : ObjectProperty C) : (ξ.gorensteinClosure 𝒳).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    obtain ⟨S, hobj, hcontra, hcov, hker⟩ := hX
    have he : S.ker 0 ≅ Y := (eqToIso hker).trans e
    refine ⟨replaceKerZero S he, fun n ↦ ?_, replaceKerZero_isContravariantHomExact S he hcontra,
      replaceKerZero_isCovariantHomExact S he hcov, replaceKerZero_ker_zero S he⟩
    rw [replaceKerZero_obj]
    exact hobj n

/-- `ξ.contravariantGorensteinClosure 𝒳` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsContravariantGorensteinClosure (ξ : ProperClass C)
    (𝒳 : ObjectProperty C) :
    (ξ.contravariantGorensteinClosure 𝒳).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    obtain ⟨S, hobj, hcontra, hker⟩ := hX
    have he : S.ker 0 ≅ Y := (eqToIso hker).trans e
    refine ⟨replaceKerZero S he, fun n ↦ ?_, replaceKerZero_isContravariantHomExact S he hcontra,
      replaceKerZero_ker_zero S he⟩
    rw [replaceKerZero_obj]
    exact hobj n

/-- `ξ.gorensteinClosure 𝒳` contains the zero object when `𝒳` does. -/
instance instContainsZeroGorensteinClosure (ξ : ProperClass C) (𝒳 : ObjectProperty C)
    [𝒳.ContainsZero] : (ξ.gorensteinClosure 𝒳).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ, hXZ⟩ := 𝒳.exists_prop_of_containsZero
    have hT : Triangle.mk (0 : Z ⟶ Z) 0 0 ∈ ξ :=
      ξ.mem_of_iso (ξ.contractible_mem Z) ((contractibleTriangle Z).isoMk
        (Triangle.mk (0 : Z ⟶ Z) 0 0) (Iso.refl Z) (Iso.refl Z) ((isZero_zero C).iso hZ)
        (hZ.eq_of_src _ _) (hZ.eq_of_src _ _) ((isZero_zero C).eq_of_src _ _))
    refine ⟨Z, hZ, ExactSeq.ofPeriodic 0 0 0 hT, fun _ ↦ hXZ, ?_, ?_, rfl⟩
    · rw [ExactSeq.isContravariantHomExact_iff]
      exact fun _ ↦ IsSplitTriangle.isContravariantHomExact ⟨ξ.distinguished hT, rfl⟩ 𝒳
    · rw [ExactSeq.isCovariantHomExact_iff]
      exact fun _ ↦ IsSplitTriangle.isCovariantHomExact ⟨ξ.distinguished hT, rfl⟩ 𝒳

/-- `ξ.contravariantGorensteinClosure 𝒳` contains the zero object when `𝒳` does. -/
instance instContainsZeroContravariantGorensteinClosure (ξ : ProperClass C)
    (𝒳 : ObjectProperty C) [𝒳.ContainsZero] :
    (ξ.contravariantGorensteinClosure 𝒳).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ, hmem⟩ := (ξ.instContainsZeroGorensteinClosure 𝒳).exists_zero
    exact ⟨Z, hZ, ξ.gorensteinClosure_le_contravariant 𝒳 Z hmem⟩

/-- `ξ.gorensteinClosure 𝒳` is stable under integral shifts whenever `𝒳` is shift-stable. -/
instance instIsStableUnderShiftGorensteinClosure (ξ : ProperClass C) (𝒳 : ObjectProperty C)
    [𝒳.IsStableUnderShift ℤ] : (ξ.gorensteinClosure 𝒳).IsStableUnderShift ℤ where
  isStableUnderShiftBy k :=
    { le_shift A hA := by
        obtain ⟨S, hobj, hcontra, hcov, hker⟩ := hA
        have he : (S.shiftObj k).ker 0 ≅ A⟦k⟧ := by
          rw [ExactSeq.shiftObj_ker, hker]
        refine ⟨replaceKerZero (S.shiftObj k) he, fun n ↦ ?_,
          replaceKerZero_isContravariantHomExact _ he
            ((ExactSeq.isContravariantHomExact_iff _ _).mpr fun n ↦ ?_),
          replaceKerZero_isCovariantHomExact _ he
            ((ExactSeq.isCovariantHomExact_iff _ _).mpr fun n ↦ ?_),
          replaceKerZero_ker_zero _ he⟩
        · rw [replaceKerZero_obj, ExactSeq.shiftObj_obj]
          exact 𝒳.le_shift k (S.obj n) (hobj n)
        · rw [ExactSeq.shiftObj_triangle]
          exact (isContravariantHomExact_shift_iff (ξ.distinguished (S.mem n)) k).mpr
            ((ExactSeq.isContravariantHomExact_iff _ _).mp hcontra n)
        · rw [ExactSeq.shiftObj_triangle]
          exact (isCovariantHomExact_shift_iff (ξ.distinguished (S.mem n)) k).mpr
            ((ExactSeq.isCovariantHomExact_iff _ _).mp hcov n) }

/-- `ξ.contravariantGorensteinClosure 𝒳` is stable under integral shifts whenever `𝒳` is
shift-stable. -/
instance instIsStableUnderShiftContravariantGorensteinClosure (ξ : ProperClass C)
    (𝒳 : ObjectProperty C) [𝒳.IsStableUnderShift ℤ] :
    (ξ.contravariantGorensteinClosure 𝒳).IsStableUnderShift ℤ where
  isStableUnderShiftBy k :=
    { le_shift A hA := by
        obtain ⟨S, hobj, hcontra, hker⟩ := hA
        have he : (S.shiftObj k).ker 0 ≅ A⟦k⟧ := by
          rw [ExactSeq.shiftObj_ker, hker]
        refine ⟨replaceKerZero (S.shiftObj k) he, fun n ↦ ?_,
          replaceKerZero_isContravariantHomExact _ he
            ((ExactSeq.isContravariantHomExact_iff _ _).mpr fun n ↦ ?_),
          replaceKerZero_ker_zero _ he⟩
        · rw [replaceKerZero_obj, ExactSeq.shiftObj_obj]
          exact 𝒳.le_shift k (S.obj n) (hobj n)
        · rw [ExactSeq.shiftObj_triangle]
          exact (isContravariantHomExact_shift_iff (ξ.distinguished (S.mem n)) k).mpr
            ((ExactSeq.isContravariantHomExact_iff _ _).mp hcontra n) }

lemma biprod_mem_gorensteinClosure (ξ : ProperClass C) {𝒳 : ObjectProperty C}
    (h𝒳 : ∀ ⦃X Y : C⦄, 𝒳 X → 𝒳 Y → 𝒳 (X ⊞ Y)) {A B : C}
    (hA : ξ.gorensteinClosure 𝒳 A) (hB : ξ.gorensteinClosure 𝒳 B) :
    ξ.gorensteinClosure 𝒳 (A ⊞ B) := by
  obtain ⟨S₁, hobj₁, hcontra₁, hcov₁, hker₁⟩ := hA
  obtain ⟨S₂, hobj₂, hcontra₂, hcov₂, hker₂⟩ := hB
  refine ⟨S₁.biprod S₂, fun n ↦ h𝒳 (hobj₁ n) (hobj₂ n), ?_, ?_, ?_⟩
  · rw [ExactSeq.isContravariantHomExact_iff]
    intro n
    rw [ExactSeq.biprod_triangle, isContravariantHomExact_biproduct_iff]
    exact ⟨(ExactSeq.isContravariantHomExact_iff _ _).mp hcontra₁ n,
      (ExactSeq.isContravariantHomExact_iff _ _).mp hcontra₂ n⟩
  · rw [ExactSeq.isCovariantHomExact_iff]
    intro n
    rw [ExactSeq.biprod_triangle, isCovariantHomExact_biproduct_iff]
    exact ⟨(ExactSeq.isCovariantHomExact_iff _ _).mp hcov₁ n,
      (ExactSeq.isCovariantHomExact_iff _ _).mp hcov₂ n⟩
  · rw [ExactSeq.biprod_ker, hker₁, hker₂]

lemma biprod_mem_contravariantGorensteinClosure (ξ : ProperClass C) {𝒳 : ObjectProperty C}
    (h𝒳 : ∀ ⦃X Y : C⦄, 𝒳 X → 𝒳 Y → 𝒳 (X ⊞ Y)) {A B : C}
    (hA : ξ.contravariantGorensteinClosure 𝒳 A)
    (hB : ξ.contravariantGorensteinClosure 𝒳 B) :
    ξ.contravariantGorensteinClosure 𝒳 (A ⊞ B) := by
  obtain ⟨S₁, hobj₁, hcontra₁, hker₁⟩ := hA
  obtain ⟨S₂, hobj₂, hcontra₂, hker₂⟩ := hB
  refine ⟨S₁.biprod S₂, fun n ↦ h𝒳 (hobj₁ n) (hobj₂ n), ?_, ?_⟩
  · rw [ExactSeq.isContravariantHomExact_iff]
    intro n
    rw [ExactSeq.biprod_triangle, isContravariantHomExact_biproduct_iff]
    exact ⟨(ExactSeq.isContravariantHomExact_iff _ _).mp hcontra₁ n,
      (ExactSeq.isContravariantHomExact_iff _ _).mp hcontra₂ n⟩
  · rw [ExactSeq.biprod_ker, hker₁, hker₂]

/-- The **iterated Gorenstein closure** `ξ.iterGorensteinClosure 𝒳 n` (`𝒢^n(𝒳)`). -/
@[expose] def iterGorensteinClosure (ξ : ProperClass C) (𝒳 : ObjectProperty C) (n : ℕ) :
    ObjectProperty C :=
  (ξ.gorensteinClosure)^[n] 𝒳

@[simp] lemma iterGorensteinClosure_zero (ξ : ProperClass C) (𝒳 : ObjectProperty C) :
    ξ.iterGorensteinClosure 𝒳 0 = 𝒳 := by
  unfold iterGorensteinClosure; rfl

lemma iterGorensteinClosure_succ (ξ : ProperClass C) (𝒳 : ObjectProperty C) (n : ℕ) :
    ξ.iterGorensteinClosure 𝒳 (n + 1) =
      ξ.gorensteinClosure (ξ.iterGorensteinClosure 𝒳 n) :=
  Function.iterate_succ_apply' _ n 𝒳

lemma iterGorensteinClosure_succ_left (ξ : ProperClass C) (𝒳 : ObjectProperty C) (n : ℕ) :
    ξ.iterGorensteinClosure 𝒳 (n + 1) =
      ξ.iterGorensteinClosure (ξ.gorensteinClosure 𝒳) n :=
  Function.iterate_succ_apply _ n 𝒳

/-- The **iterated contravariant Gorenstein closure**
`ξ.iterContravariantGorensteinClosure 𝒳 n`. -/
@[expose] def iterContravariantGorensteinClosure (ξ : ProperClass C) (𝒳 : ObjectProperty C)
    (n : ℕ) : ObjectProperty C :=
  (ξ.contravariantGorensteinClosure)^[n] 𝒳

@[simp] lemma iterContravariantGorensteinClosure_zero (ξ : ProperClass C)
    (𝒳 : ObjectProperty C) : ξ.iterContravariantGorensteinClosure 𝒳 0 = 𝒳 := by
  unfold iterContravariantGorensteinClosure; rfl

lemma iterContravariantGorensteinClosure_succ (ξ : ProperClass C) (𝒳 : ObjectProperty C)
    (n : ℕ) :
    ξ.iterContravariantGorensteinClosure 𝒳 (n + 1) =
      ξ.contravariantGorensteinClosure (ξ.iterContravariantGorensteinClosure 𝒳 n) :=
  Function.iterate_succ_apply' _ n 𝒳

lemma iterContravariantGorensteinClosure_succ_left (ξ : ProperClass C) (𝒳 : ObjectProperty C)
    (n : ℕ) :
    ξ.iterContravariantGorensteinClosure 𝒳 (n + 1) =
      ξ.iterContravariantGorensteinClosure (ξ.contravariantGorensteinClosure 𝒳) n :=
  Function.iterate_succ_apply _ n 𝒳

/-- The property of **`ξ`-Gorenstein projective objects** (`𝒢𝒫(ξ)` in [AS04]): objects
appearing as degree-`0` kernels of complete `ξ`-projective resolutions. -/
def gorensteinProjective (ξ : ProperClass C) : ObjectProperty C :=
  ξ.contravariantGorensteinClosure ξ.projective

/-- Definitional unfolding of `ProperClass.gorensteinProjective`. -/
theorem gorensteinProjective_def (ξ : ProperClass C) (A : C) :
    ξ.gorensteinProjective A ↔ ∃ S : ExactSeq ξ, (∀ n : ℤ, ξ.projective (S.obj n)) ∧
      S.IsContravariantHomExact ξ.projective ∧ S.ker 0 = A := Iff.rfl

/-- `ξ.gorensteinProjective` coincides with `ξ.gorensteinClosure ξ.projective` because every
triangle in `ξ` is automatically covariantly `ξ.projective`-`Hom`-exact. -/
theorem gorensteinProjective_eq_gorensteinClosure (ξ : ProperClass C) :
    ξ.gorensteinProjective = ξ.gorensteinClosure ξ.projective := by
  ext A
  refine ⟨fun ⟨S, hobj, hcontra, hker⟩ ↦ ⟨S, hobj, hcontra, ?_, hker⟩,
    fun h ↦ ξ.gorensteinClosure_le_contravariant ξ.projective A h⟩
  rw [ExactSeq.isCovariantHomExact_iff]
  exact fun n _ hP ↦ hP (S.mem n)

/-- The property of **`ξ`-Gorenstein injective objects** (`𝒢ℐ(ξ)` in [AS04]): objects appearing
as degree-`0` kernels of complete `ξ`-injective resolutions. -/
def gorensteinInjective (ξ : ProperClass C) : ObjectProperty C :=
  fun A ↦ ∃ S : ExactSeq ξ, (∀ n : ℤ, ξ.injective (S.obj n)) ∧
    S.IsCovariantHomExact ξ.injective ∧ S.ker 0 = A

/-- Definitional unfolding of `ProperClass.gorensteinInjective`. -/
theorem gorensteinInjective_def (ξ : ProperClass C) (A : C) :
    ξ.gorensteinInjective A ↔ ∃ S : ExactSeq ξ, (∀ n : ℤ, ξ.injective (S.obj n)) ∧
      S.IsCovariantHomExact ξ.injective ∧ S.ker 0 = A := Iff.rfl

/-- The iterated hierarchy `𝒢^n𝒫(ξ)` defined using `gorensteinClosure`. -/
@[expose] def iterGP (ξ : ProperClass C) (n : ℕ) : ObjectProperty C :=
  ξ.iterGorensteinClosure ξ.projective n

@[simp] lemma iterGP_zero (ξ : ProperClass C) : ξ.iterGP 0 = ξ.projective := by
  unfold iterGP; simp

@[simp] lemma iterGP_one (ξ : ProperClass C) : ξ.iterGP 1 = ξ.gorensteinProjective := by
  rw [iterGP, iterGorensteinClosure_succ, iterGorensteinClosure_zero,
    ← gorensteinProjective_eq_gorensteinClosure]

lemma iterGP_succ_eq_gorensteinClosure (ξ : ProperClass C) (n : ℕ) :
    ξ.iterGP (n + 1) = ξ.iterGorensteinClosure ξ.gorensteinProjective n := by
  rw [iterGP, iterGorensteinClosure_succ_left, ← gorensteinProjective_eq_gorensteinClosure]

/-- The iterated hierarchy `𝒢^n𝒫(ξ)` defined using `contravariantGorensteinClosure`. -/
@[expose] def iterContraGP (ξ : ProperClass C) (n : ℕ) : ObjectProperty C :=
  ξ.iterContravariantGorensteinClosure ξ.projective n

@[simp] lemma iterContraGP_zero (ξ : ProperClass C) : ξ.iterContraGP 0 = ξ.projective := by
  unfold iterContraGP; simp

@[simp] lemma iterContraGP_one (ξ : ProperClass C) :
    ξ.iterContraGP 1 = ξ.gorensteinProjective := by
  unfold iterContraGP gorensteinProjective
  rw [iterContravariantGorensteinClosure_succ, iterContravariantGorensteinClosure_zero]

lemma iterContraGP_succ_eq_contravariant (ξ : ProperClass C) (n : ℕ) :
    ξ.iterContraGP (n + 1) = ξ.iterContravariantGorensteinClosure ξ.gorensteinProjective n := by
  rw [iterContraGP, iterContravariantGorensteinClosure_succ_left]
  rfl

lemma projective_le_gorensteinProjective (ξ : ProperClass C) :
    ξ.projective ≤ ξ.gorensteinProjective :=
  ξ.le_contravariantGorensteinClosure ξ.projective

lemma injective_le_gorensteinInjective (ξ : ProperClass C) :
    ξ.injective ≤ ξ.gorensteinInjective := by
  intro A hA
  refine ⟨ExactSeq.splitAtZero ξ A, ?_, ExactSeq.splitAtZero_isCovariantHomExact ξ ξ.injective A,
    ExactSeq.splitAtZero_ker_zero ξ A⟩
  exact ExactSeq.splitAtZero_obj_mem ξ ξ.zero_mem_injective hA

/-- `ξ.gorensteinProjective` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsGorensteinProjective (ξ : ProperClass C) :
    ξ.gorensteinProjective.IsClosedUnderIsomorphisms := by
  rw [gorensteinProjective]
  infer_instance

/-- `ξ.gorensteinInjective` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsGorensteinInjective (ξ : ProperClass C) :
    ξ.gorensteinInjective.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    obtain ⟨S, hobj, hcov, hker⟩ := hX
    have he : S.ker 0 ≅ Y := (eqToIso hker).trans e
    refine ⟨replaceKerZero S he, fun n ↦ ?_, replaceKerZero_isCovariantHomExact S he hcov,
      replaceKerZero_ker_zero S he⟩
    rw [replaceKerZero_obj]
    exact hobj n

/-- `ξ.gorensteinProjective` is stable under integral shifts. -/
instance instIsStableUnderShiftGorensteinProjective (ξ : ProperClass C) :
    ξ.gorensteinProjective.IsStableUnderShift ℤ := by
  rw [gorensteinProjective]
  infer_instance

/-- `ξ.gorensteinInjective` is stable under integral shifts. -/
instance instIsStableUnderShiftGorensteinInjective (ξ : ProperClass C) :
    ξ.gorensteinInjective.IsStableUnderShift ℤ where
  isStableUnderShiftBy k :=
    { le_shift A hA := by
        obtain ⟨S, hobj, hcov, hker⟩ := hA
        have he : (S.shiftObj k).ker 0 ≅ A⟦k⟧ := by
          rw [ExactSeq.shiftObj_ker, hker]
        refine ⟨replaceKerZero (S.shiftObj k) he, fun n ↦ ?_,
          replaceKerZero_isCovariantHomExact _ he
            ((ExactSeq.isCovariantHomExact_iff _ _).mpr fun n ↦ ?_),
          replaceKerZero_ker_zero _ he⟩
        · rw [replaceKerZero_obj, ExactSeq.shiftObj_obj]
          exact ξ.injective.le_shift k (S.obj n) (hobj n)
        · rw [ExactSeq.shiftObj_triangle]
          exact (isCovariantHomExact_shift_iff (ξ.distinguished (S.mem n)) k).mpr
            ((ExactSeq.isCovariantHomExact_iff _ _).mp hcov n) }

/-- `ξ.gorensteinProjective` contains the zero object of `C`. -/
instance instContainsZeroGorensteinProjective (ξ : ProperClass C) :
    ξ.gorensteinProjective.ContainsZero := by
  rw [gorensteinProjective]
  infer_instance

lemma zero_mem_gorensteinProjective (ξ : ProperClass C) : ξ.gorensteinProjective (0 : C) :=
  ξ.projective_le_gorensteinProjective _ ξ.zero_mem_projective

/-- `ξ.gorensteinInjective` contains the zero object of `C`. -/
instance instContainsZeroGorensteinInjective (ξ : ProperClass C) :
    ξ.gorensteinInjective.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, ξ.injective_le_gorensteinInjective _ ξ.zero_mem_injective⟩

lemma biprod_mem_gorensteinProjective (ξ : ProperClass C) {A B : C}
    (hA : ξ.gorensteinProjective A) (hB : ξ.gorensteinProjective B) :
    ξ.gorensteinProjective (A ⊞ B) :=
  ξ.biprod_mem_contravariantGorensteinClosure (fun _ _ h₁ h₂ ↦ ξ.biprod_mem_projective h₁ h₂)
    hA hB

lemma biprod_mem_gorensteinInjective (ξ : ProperClass C) {A B : C}
    (hA : ξ.gorensteinInjective A) (hB : ξ.gorensteinInjective B) :
    ξ.gorensteinInjective (A ⊞ B) := by
  obtain ⟨S₁, hobj₁, hcov₁, hker₁⟩ := hA
  obtain ⟨S₂, hobj₂, hcov₂, hker₂⟩ := hB
  refine ⟨S₁.biprod S₂, fun n ↦ ξ.biprod_mem_injective (hobj₁ n) (hobj₂ n), ?_, ?_⟩
  · rw [ExactSeq.isCovariantHomExact_iff]
    intro n
    rw [ExactSeq.biprod_triangle, isCovariantHomExact_biproduct_iff]
    exact ⟨(ExactSeq.isCovariantHomExact_iff _ _).mp hcov₁ n,
      (ExactSeq.isCovariantHomExact_iff _ _).mp hcov₂ n⟩
  · rw [ExactSeq.biprod_ker, hker₁, hker₂]

lemma gorensteinProjective_ker {ξ : ProperClass C} {S : ExactSeq ξ}
    (hobj : ∀ n : ℤ, ξ.projective (S.obj n)) (hhex : S.IsContravariantHomExact ξ.projective)
    (k : ℤ) : ξ.gorensteinProjective (S.ker k) :=
  ⟨shiftIndex S k, fun n ↦ hobj (n + k), shiftIndex_isContravariantHomExact S k hhex,
    (shiftIndex_ker S k 0).trans (congrArg S.ker (zero_add k))⟩

lemma gorensteinProjective.exists_left_triangle {ξ : ProperClass C} {A : C}
    (hA : ξ.gorensteinProjective A) :
    ∃ (K P : C) (f : K ⟶ P) (g : P ⟶ A) (h : A ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ ξ ∧ ξ.projective P ∧ ξ.gorensteinProjective K ∧
      IsContravariantHomExact ξ.projective (Triangle.mk f g h) := by
  obtain ⟨S, hobj, hhex, hker⟩ := hA
  refine ⟨S.ker 1, S.obj 0, S.mor₁ 0, S.mor₂ 0 ≫ eqToHom hker,
    eqToHom hker.symm ≫ S.mor₃ 0, ξ.mem_of_iso (S.mem 0) ?_, hobj 0,
    gorensteinProjective_ker hobj hhex 1,
    ((ExactSeq.isContravariantHomExact_iff _ _).mp hhex 0).of_iso ?_⟩
  · exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (eqToIso hker)
      (by simp) (by simp) (by simp)
  · exact (exactSeqTriangleIso S 0).trans <|
      Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (eqToIso hker)
        (by simp) (by simp) (by simp)

lemma gorensteinProjective.exists_right_triangle {ξ : ProperClass C} {A : C}
    (hA : ξ.gorensteinProjective A) :
    ∃ (P K : C) (f : A ⟶ P) (g : P ⟶ K) (h : K ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ ξ ∧ ξ.projective P ∧ ξ.gorensteinProjective K ∧
      IsContravariantHomExact ξ.projective (Triangle.mk f g h) := by
  obtain ⟨S, hobj, hhex, hker⟩ := hA
  have hneg : S.ker (-1 + 1) = A := by rw [neg_add_cancel]; exact hker
  refine ⟨S.obj (-1), S.ker (-1), eqToHom hneg.symm ≫ S.mor₁ (-1), S.mor₂ (-1),
    S.mor₃ (-1) ≫ (eqToHom hneg)⟦(1 : ℤ)⟧', ξ.mem_of_iso (S.mem (-1)) ?_, hobj (-1),
    gorensteinProjective_ker hobj hhex (-1),
    ((ExactSeq.isContravariantHomExact_iff _ _).mp hhex (-1)).of_iso ?_⟩
  · exact Triangle.isoMk _ _ (eqToIso hneg) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp)
  · exact (exactSeqTriangleIso S (-1)).trans <|
      Triangle.isoMk _ _ (eqToIso hneg) (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) (by simp)

/-- Orthogonal vanishing `Ext_ξ^1(𝒢𝒫(ξ), 𝒫(ξ)) = 0`: every triangle `P ⟶ E ⟶ G ⟶ P⟦1⟧` in
`ξ` with `P` `ξ`-projective and `G` `ξ`-Gorenstein projective splits. -/
theorem ext_zero_of_gorensteinProjective (ξ : ProperClass C) {P E G : C}
    {f : P ⟶ E} {g : E ⟶ G} {h : G ⟶ P⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ ξ)
    (hP : ξ.projective P) (hG : ξ.gorensteinProjective G) :
    IsSplitTriangle (Triangle.mk f g h) := by
  refine ⟨ξ.distinguished hT, ?_⟩
  obtain ⟨K, P₀, f₀, g₀, h₀, hT₀, hP₀, -, hex₀⟩ := hG.exists_left_triangle
  have hcomp : g₀ ≫ h = 0 := (ξ.projective_iff_mor₃_comp_zero P₀).mp hP₀ hT g₀
  obtain ⟨α, rfl⟩ := (Triangle.mk f₀ g₀ h₀).yoneda_exact₃ (ξ.distinguished hT₀) h hcomp
  exact ((isContravariantHomExact_iff_zero (ξ.distinguished hT₀)).mp hex₀)
    (ξ.projective.le_shift (1 : ℤ) P hP) α

/-- For the split proper class, every object is `split`-Gorenstein projective. -/
lemma gorensteinProjective_split : (split C).gorensteinProjective = ⊤ := by
  ext A; exact iff_true_intro <| (split C).projective_le_gorensteinProjective A (by
    rw [projective_split]; trivial)

/-- For the maximal proper class `all C`, every object is `all`-Gorenstein projective. -/
lemma gorensteinProjective_all : (all C).gorensteinProjective = ⊤ := by
  ext A
  refine iff_true_intro ?_
  let S : ExactSeq (all C) :=
    { obj := fun _ ↦ 0
      ker := fun n ↦ A⟦(-n : ℤ)⟧
      mor₁ := fun _ ↦ 0
      mor₂ := fun _ ↦ 0
      mor₃ := fun n ↦
        (shiftFunctorAdd' C (-(n + 1)) 1 (-n) (by omega)).hom.app A
      mem := fun n ↦ by
        refine isomorphic_distinguished _ (contractible_distinguished₂ (A⟦(-(n + 1) : ℤ)⟧)) _ ?_
        exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
          ((shiftFunctorAdd' C (-(n + 1)) 1 (-n) (by omega)).app A)
          (by simp) (by simp) (by simp) }
  have hex : S.IsContravariantHomExact (all C).projective := by
    rw [ExactSeq.isContravariantHomExact_iff]
    intro n P hP
    rw [projective_all] at hP
    exact (isContravariantHomExactAt_iff_zero_of_distTriang ((all C).distinguished (S.mem n))
      P).mpr ⟨fun _ ↦ hP.eq_of_tgt _ _,
        fun _ ↦ ((shiftFunctor C (1 : ℤ)).map_isZero hP).eq_of_tgt _ _⟩
  have h0 : (-0 : ℤ) = 0 := by omega
  let e : S.ker 0 ≅ A :=
    (eqToIso (congrArg (fun k : ℤ ↦ A⟦k⟧) h0)).trans ((shiftFunctorZero C ℤ).app A)
  exact ⟨replaceKerZero S e, fun _ ↦ (all C).zero_mem_projective,
    replaceKerZero_isContravariantHomExact S e hex, replaceKerZero_ker_zero S e⟩

end GorensteinClosureDefs

section CoinductionHelpers

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

private structure ResStep (ξ : ProperClass C) (𝒳 𝒴 P : ObjectProperty C) (X : C) where
  K : C
  Q : C
  f : K ⟶ Q
  g : Q ⟶ X
  h : X ⟶ K⟦(1 : ℤ)⟧
  mem : Triangle.mk f g h ∈ ξ
  obj_mem : 𝒳 Q
  hom_exact : IsContravariantHomExact 𝒴 (Triangle.mk f g h)
  next : P K

private noncomputable def chooseResStep {ξ : ProperClass C} {𝒳 𝒴 P : ObjectProperty C}
    (hstep : ∀ ⦃X : C⦄, P X →
      ∃ (K Q : C) (f : K ⟶ Q) (g : Q ⟶ X) (h : X ⟶ K⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ ξ ∧ 𝒳 Q ∧ IsContravariantHomExact 𝒴 (Triangle.mk f g h) ∧ P K)
    {X : C} (hX : P X) : ResStep ξ 𝒳 𝒴 P X := by
  classical
  let w := hstep hX
  let K := w.choose
  let w₁ := w.choose_spec
  let Q := w₁.choose
  let w₂ := w₁.choose_spec
  let f := w₂.choose
  let w₃ := w₂.choose_spec
  let g := w₃.choose
  let w₄ := w₃.choose_spec
  let h := w₄.choose
  have hw := w₄.choose_spec
  exact ⟨K, Q, f, g, h, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩

private noncomputable def resTower {ξ : ProperClass C} {𝒳 𝒴 P : ObjectProperty C}
    (hstep : ∀ ⦃X : C⦄, P X →
      ∃ (K Q : C) (f : K ⟶ Q) (g : Q ⟶ X) (h : X ⟶ K⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ ξ ∧ 𝒳 Q ∧ IsContravariantHomExact 𝒴 (Triangle.mk f g h) ∧ P K)
    (A : C) (hA : P A) : ℕ → Σ K : C, PLift (P K)
  | 0 => ⟨A, ⟨hA⟩⟩
  | n + 1 =>
    let cur := resTower hstep A hA n
    let s := chooseResStep hstep cur.2.down
    ⟨s.K, ⟨s.next⟩⟩

/-- Coinductive construction of a contravariantly `𝒴`-`Hom`-exact `ξ`-resolution with terms in
`𝒳` from a one-step decomposition lemma on an invariant property `P`. -/
theorem hasResolution_of_step {ξ : ProperClass C} {𝒳 𝒴 P : ObjectProperty C}
    (hstep : ∀ ⦃X : C⦄, P X →
      ∃ (K Q : C) (f : K ⟶ Q) (g : Q ⟶ X) (h : X ⟶ K⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ ξ ∧ 𝒳 Q ∧ IsContravariantHomExact 𝒴 (Triangle.mk f g h) ∧ P K)
    {A : C} (hA : P A) : HasResolution ξ 𝒳 𝒴 A := by
  let S : ℕ → Σ K : C, PLift (P K) := resTower hstep A hA
  rw [hasResolution_def]
  refine ⟨{
    obj := fun n ↦ (chooseResStep hstep (S n).2.down).Q
    ker := fun n ↦ (S n).1
    ker_zero := rfl
    mor₁ := fun n ↦ (chooseResStep hstep (S n).2.down).f
    mor₂ := fun n ↦ (chooseResStep hstep (S n).2.down).g
    mor₃ := fun n ↦ (chooseResStep hstep (S n).2.down).h
    mem := fun n ↦ (chooseResStep hstep (S n).2.down).mem },
    fun n ↦ (chooseResStep hstep (S n).2.down).obj_mem,
    (Resolution.isContravariantHomExact_iff _ _).mpr fun n ↦
      (chooseResStep hstep (S n).2.down).hom_exact⟩

private structure CoresStep (ξ : ProperClass C) (𝒳 𝒴 P : ObjectProperty C) (X : C) where
  Q : C
  K : C
  f : X ⟶ Q
  g : Q ⟶ K
  h : K ⟶ X⟦(1 : ℤ)⟧
  mem : Triangle.mk f g h ∈ ξ
  obj_mem : 𝒳 Q
  hom_exact : IsContravariantHomExact 𝒴 (Triangle.mk f g h)
  next : P K

private noncomputable def chooseCoresStep {ξ : ProperClass C} {𝒳 𝒴 P : ObjectProperty C}
    (hstep : ∀ ⦃X : C⦄, P X →
      ∃ (Q K : C) (f : X ⟶ Q) (g : Q ⟶ K) (h : K ⟶ X⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ ξ ∧ 𝒳 Q ∧ IsContravariantHomExact 𝒴 (Triangle.mk f g h) ∧ P K)
    {X : C} (hX : P X) : CoresStep ξ 𝒳 𝒴 P X := by
  classical
  let w := hstep hX
  let Q := w.choose
  let w₁ := w.choose_spec
  let K := w₁.choose
  let w₂ := w₁.choose_spec
  let f := w₂.choose
  let w₃ := w₂.choose_spec
  let g := w₃.choose
  let w₄ := w₃.choose_spec
  let h := w₄.choose
  have hw := w₄.choose_spec
  exact ⟨Q, K, f, g, h, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩

private noncomputable def coresTower {ξ : ProperClass C} {𝒳 𝒴 P : ObjectProperty C}
    (hstep : ∀ ⦃X : C⦄, P X →
      ∃ (Q K : C) (f : X ⟶ Q) (g : Q ⟶ K) (h : K ⟶ X⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ ξ ∧ 𝒳 Q ∧ IsContravariantHomExact 𝒴 (Triangle.mk f g h) ∧ P K)
    (A : C) (hA : P A) : ℕ → Σ K : C, PLift (P K)
  | 0 => ⟨A, ⟨hA⟩⟩
  | n + 1 =>
    let cur := coresTower hstep A hA n
    let s := chooseCoresStep hstep cur.2.down
    ⟨s.K, ⟨s.next⟩⟩

/-- Coinductive construction of a contravariantly `𝒴`-`Hom`-exact `ξ`-coresolution with terms in
`𝒳` from a one-step decomposition lemma on an invariant property `P`. -/
theorem hasCoresolution_of_step {ξ : ProperClass C} {𝒳 𝒴 P : ObjectProperty C}
    (hstep : ∀ ⦃X : C⦄, P X →
      ∃ (Q K : C) (f : X ⟶ Q) (g : Q ⟶ K) (h : K ⟶ X⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ ξ ∧ 𝒳 Q ∧ IsContravariantHomExact 𝒴 (Triangle.mk f g h) ∧ P K)
    {A : C} (hA : P A) : HasCoresolution ξ 𝒳 𝒴 A := by
  let S : ℕ → Σ K : C, PLift (P K) := coresTower hstep A hA
  rw [hasCoresolution_def]
  refine ⟨{
    obj := fun n ↦ (chooseCoresStep hstep (S n).2.down).Q
    coker := fun n ↦ (S n).1
    coker_zero := rfl
    mor₁ := fun n ↦ (chooseCoresStep hstep (S n).2.down).f
    mor₂ := fun n ↦ (chooseCoresStep hstep (S n).2.down).g
    mor₃ := fun n ↦ (chooseCoresStep hstep (S n).2.down).h
    mem := fun n ↦ (chooseCoresStep hstep (S n).2.down).mem },
    fun n ↦ (chooseCoresStep hstep (S n).2.down).obj_mem,
    (Coresolution.isContravariantHomExact_iff _ _).mpr fun n ↦
      (chooseCoresStep hstep (S n).2.down).hom_exact⟩

end CoinductionHelpers

section ExtensionAndRetract

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

private noncomputable def biproductTriangleMkIso {A₁ B₁ Z₁ A₂ B₂ Z₂ : C}
    (f₁ : A₁ ⟶ B₁) (g₁ : B₁ ⟶ Z₁) (h₁ : Z₁ ⟶ A₁⟦(1 : ℤ)⟧)
    (f₂ : A₂ ⟶ B₂) (g₂ : B₂ ⟶ Z₂) (h₂ : Z₂ ⟶ A₂⟦(1 : ℤ)⟧) :
    biproductTriangle (Triangle.mk f₁ g₁ h₁) (Triangle.mk f₂ g₂ h₂) ≅
      Triangle.mk (biprod.map f₁ f₂) (biprod.map g₁ g₂)
        (biprod.map h₁ h₂ ≫
          biprod.desc (biprod.inl⟦(1 : ℤ)⟧') (biprod.inr⟦(1 : ℤ)⟧')) :=
  Iso.refl _

private noncomputable def biprodZeroIso (X : C) : X ⊞ (0 : C) ≅ X where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by
    apply biprod.hom_ext
    · simp
    · exact (isZero_zero C).eq_of_tgt _ _
  inv_hom_id := by simp

private noncomputable def zeroBiprodIso (X : C) : (0 : C) ⊞ X ≅ X where
  hom := biprod.snd
  inv := biprod.inr
  hom_inv_id := by
    apply biprod.hom_ext
    · exact (isZero_zero C).eq_of_tgt _ _
    · simp
  inv_hom_id := by simp

private noncomputable def biprodSwapIso (X Y : C) : X ⊞ Y ≅ Y ⊞ X where
  hom := biprod.desc biprod.inr biprod.inl
  inv := biprod.desc biprod.inr biprod.inl
  hom_inv_id := by apply biprod.hom_ext' <;> simp
  inv_hom_id := by apply biprod.hom_ext' <;> simp

omit [IsTriangulated C] in
private lemma isContravariantHomExact_of_octahedron'_comp {𝒳 : ObjectProperty C}
    [𝒳.IsStableUnderShift ℤ] {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C}
    {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃} {comm : u₁₂ ≫ u₂₃ = u₁₃}
    {v₁₂ : Z₁₂ ⟶ X₁} {w₁₂ : X₂ ⟶ Z₁₂⟦(1 : ℤ)⟧} {h₁₂ : Triangle.mk v₁₂ u₁₂ w₁₂ ∈ distTriang C}
    {v₂₃ : Z₂₃ ⟶ X₂} {w₂₃ : X₃ ⟶ Z₂₃⟦(1 : ℤ)⟧} {h₂₃ : Triangle.mk v₂₃ u₂₃ w₂₃ ∈ distTriang C}
    {v₁₃ : Z₁₃ ⟶ X₁} {w₁₃ : X₃ ⟶ Z₁₃⟦(1 : ℤ)⟧} {h₁₃ : Triangle.mk v₁₃ u₁₃ w₁₃ ∈ distTriang C}
    (o : Octahedron' comm h₁₂ h₂₃ h₁₃)
    (hex₁ : IsContravariantHomExact 𝒳 (Triangle.mk v₁₂ u₁₂ w₁₂))
    (hex₂ : IsContravariantHomExact 𝒳 (Triangle.mk v₂₃ u₂₃ w₂₃)) :
    IsContravariantHomExact 𝒳 (Triangle.mk v₁₃ u₁₃ w₁₃) := by
  rw [isContravariantHomExact_iff_surj h₁₃]
  dsimp only [Triangle.mk]
  intro Q hQ φ
  have h1 := (isContravariantHomExact_iff_surj h₁₂).mp hex₁ hQ (o.m₁ ≫ φ)
  dsimp only [Triangle.mk] at h1
  obtain ⟨ψ₁, hψ₁⟩ := h1
  have hzero : o.m₁ ≫ (φ - v₁₃ ≫ ψ₁) = 0 := by
    rw [comp_sub, ← Category.assoc, o.comm₁, hψ₁, sub_self]
  obtain ⟨φbar, hφbar⟩ := (Triangle.mk o.m₁ o.m₃ (v₂₃ ≫ w₁₂)).yoneda_exact₂ o.mem
    (φ - v₁₃ ≫ ψ₁) hzero
  dsimp only [Triangle.mk] at hφbar
  have h2 := (isContravariantHomExact_iff_surj h₂₃).mp hex₂ hQ φbar
  dsimp only [Triangle.mk] at h2
  obtain ⟨ψ₂, hψ₂⟩ := h2
  refine ⟨ψ₁ + u₁₂ ≫ ψ₂, ?_⟩
  calc v₁₃ ≫ (ψ₁ + u₁₂ ≫ ψ₂)
      = v₁₃ ≫ ψ₁ + (v₁₃ ≫ u₁₂) ≫ ψ₂ := by rw [comp_add, Category.assoc]
    _ = v₁₃ ≫ ψ₁ + o.m₃ ≫ (v₂₃ ≫ ψ₂) := by rw [← o.comm₄, Category.assoc]
    _ = v₁₃ ≫ ψ₁ + (φ - v₁₃ ≫ ψ₁) := by rw [hψ₂, ← hφbar]
    _ = φ := add_sub_cancel _ _

omit [IsTriangulated C] in
private lemma isContravariantHomExact_of_comp_inflation {𝒳 : ObjectProperty C}
    [𝒳.IsStableUnderShift ℤ] {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C}
    {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃} (comm : u₁₂ ≫ u₂₃ = u₁₃)
    {v₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ X₁⟦(1 : ℤ)⟧} {h₁₂ : Triangle.mk u₁₂ v₁₂ w₁₂ ∈ distTriang C}
    {v₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ X₂⟦(1 : ℤ)⟧} {h₂₃ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ distTriang C}
    {v₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ X₁⟦(1 : ℤ)⟧} (h₁₃ : Triangle.mk u₁₃ v₁₃ w₁₃ ∈ distTriang C)
    (hex₁ : IsContravariantHomExact 𝒳 (Triangle.mk u₁₂ v₁₂ w₁₂))
    (hex₂ : IsContravariantHomExact 𝒳 (Triangle.mk u₂₃ v₂₃ w₂₃)) :
    IsContravariantHomExact 𝒳 (Triangle.mk u₁₃ v₁₃ w₁₃) := by
  rw [isContravariantHomExact_iff_surj h₁₃]
  dsimp only [Triangle.mk]
  intro Q hQ φ
  have h1 := (isContravariantHomExact_iff_surj h₁₂).mp hex₁ hQ φ
  dsimp only [Triangle.mk] at h1
  obtain ⟨ψ₁, hψ₁⟩ := h1
  have h2 := (isContravariantHomExact_iff_surj h₂₃).mp hex₂ hQ ψ₁
  dsimp only [Triangle.mk] at h2
  obtain ⟨ψ₂, hψ₂⟩ := h2
  exact ⟨ψ₂, by rw [← comm, Category.assoc, hψ₂, hψ₁]⟩

private noncomputable def isoTriangleOfMor₁ {ξ : ProperClass C}
    {A B₁ B₂ Z₁ Z₂ : C} {f : A ⟶ B₁} {g₁ : B₁ ⟶ Z₁} {h₁ : Z₁ ⟶ A⟦(1 : ℤ)⟧}
    {g₂ : B₂ ⟶ Z₂} {h₂ : Z₂ ⟶ A⟦(1 : ℤ)⟧} {e₂ : B₁ ≅ B₂} {f₂ : A ⟶ B₂}
    (hf : f ≫ e₂.hom = f₂)
    (hT₁ : Triangle.mk f g₁ h₁ ∈ ξ) (hT₂ : Triangle.mk f₂ g₂ h₂ ∈ distTriang C) :
    Triangle.mk f g₁ h₁ ≅ Triangle.mk f₂ g₂ h₂ :=
  isoTriangleOfIso₁₂ _ _ (ξ.distinguished hT₁) hT₂ (Iso.refl A) e₂ (by simpa using hf)

private noncomputable def isoTriangleOfMor₂ {ξ : ProperClass C}
    {A₁ A₂ B Z : C} {f₁ : A₁ ⟶ B} {g : B ⟶ Z} {h₁ : Z ⟶ A₁⟦(1 : ℤ)⟧}
    {f₂ : A₂ ⟶ B} {h₂ : Z ⟶ A₂⟦(1 : ℤ)⟧}
    (hT₁ : Triangle.mk f₁ g h₁ ∈ ξ) (hT₂ : Triangle.mk f₂ g h₂ ∈ distTriang C) :
    Triangle.mk f₁ g h₁ ≅ Triangle.mk f₂ g h₂ := by
  classical
  have h₁' := ξ.distinguished hT₁
  let w := complete_distinguished_triangle_morphism₁ _ _ h₁' hT₂ (𝟙 B) (𝟙 Z) (by simp)
  let a := w.choose
  have ha₁ : (Triangle.mk f₁ g h₁).mor₁ ≫ 𝟙 B = a ≫ (Triangle.mk f₂ g h₂).mor₁ := w.choose_spec.1
  have ha₃ : (Triangle.mk f₁ g h₁).mor₃ ≫ a⟦(1 : ℤ)⟧' =
      𝟙 Z ≫ (Triangle.mk f₂ g h₂).mor₃ := w.choose_spec.2
  let φ : Triangle.mk f₁ g h₁ ⟶ Triangle.mk f₂ g h₂ := ⟨a, 𝟙 B, 𝟙 Z, ha₁, by simp, ha₃⟩
  have : IsIso φ.hom₂ := inferInstanceAs (IsIso (𝟙 B))
  have : IsIso φ.hom₃ := inferInstanceAs (IsIso (𝟙 Z))
  have ha : IsIso a := isIso₁_of_isIso₂₃ φ h₁' hT₂ inferInstance inferInstance
  exact Triangle.isoMk _ _ (asIso a) (Iso.refl B) (Iso.refl Z)
    (by simpa using ha₁) (by simp) (by simpa using ha₃)

private noncomputable def isoTriangleOfMor₃ {ξ : ProperClass C}
    {A B₁ B₂ Z : C} {f₁ : A ⟶ B₁} {g₁ : B₁ ⟶ Z} {h₁ h₂ : Z ⟶ A⟦(1 : ℤ)⟧}
    {f₂ : A ⟶ B₂} {g₂ : B₂ ⟶ Z} (hmor : h₁ = h₂)
    (hT₁ : Triangle.mk f₁ g₁ h₁ ∈ ξ) (hT₂ : Triangle.mk f₂ g₂ h₂ ∈ distTriang C) :
    Triangle.mk f₁ g₁ h₁ ≅ Triangle.mk f₂ g₂ h₂ :=
  isoTriangleOfIso₁₃ _ _ (ξ.distinguished hT₁) hT₂ (Iso.refl A) (Iso.refl Z) (by simp [hmor])

private def HasGPExtension (ξ : ProperClass C) (B : C) : Prop :=
  ∃ (A C' : C) (f : A ⟶ B) (g : B ⟶ C') (h : C' ⟶ A⟦(1 : ℤ)⟧),
    Triangle.mk f g h ∈ ξ ∧ ξ.gorensteinProjective A ∧ ξ.gorensteinProjective C'

private lemma hasGPExtension_resStep (ξ : ProperClass C) {B : C} (hB : HasGPExtension ξ B) :
    ∃ (K P : C) (f' : K ⟶ P) (g' : P ⟶ B) (h' : B ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk f' g' h' ∈ ξ ∧ ξ.projective P ∧
      IsContravariantHomExact ξ.projective (Triangle.mk f' g' h') ∧ HasGPExtension ξ K := by
  obtain ⟨A, C', f, g, h, hT, hA, hC⟩ := hB
  obtain ⟨K_A, P_A, f_A, g_A, h_A, hTA, hPA, hKA, hexA⟩ := hA.exists_left_triangle
  obtain ⟨K_C, P_C, f_C, g_C, h_C, hTC, hPC, hKC, hexC⟩ := hC.exists_left_triangle
  obtain ⟨d⟩ := exists_baseChange (ξ.distinguished hT) g_C
  let eRight := isoTriangleOfMor₂ hTC d.vert_right
  have hd_right : Triangle.mk d.δ g_C d.ζ ∈ ξ := ξ.mem_of_iso hTC eRight
  have hex_right : IsContravariantHomExact ξ.projective (Triangle.mk d.δ g_C d.ζ) :=
    hexC.of_iso eRight
  have hdM : ξ.gorensteinProjective d.M :=
    ξ.gorensteinProjective.prop_of_iso (Triangle.π₁.mapIso eRight) hKC
  have hz : g_C ≫ h = 0 := (ξ.projective_iff_mor₃_comp_zero P_C).mp hPC hT g_C
  obtain ⟨eG, heG₁, heG₂⟩ := exists_iso_binaryBiproduct_of_distTriang _ d.horiz_top hz
  obtain ⟨d2⟩ := exists_baseChange (ξ.distinguished hd_right) g
  have hd_left : Triangle.mk d.α d.β d.γ ∈ ξ :=
    ξ.mem_of_mor₃_eq (ξ.baseChange_mem g hd_right d2) d.vert_left d.comm_γ.symm
  have hex_left : IsContravariantHomExact ξ.projective (Triangle.mk d.α d.β d.γ) :=
    (isContravariantHomExact_iff_zero d.vert_left).mpr fun Q hQ ψ ↦ by
      have hzero : d.ζ ≫ ψ = 0 :=
        ((isContravariantHomExact_iff_zero d.vert_right).mp hex_right) hQ ψ
      dsimp only [Triangle.mk]
      rw [d.comm_γ, Category.assoc, hzero, comp_zero]
  let T_bp := biproductTriangle (Triangle.mk f_A g_A h_A) (Triangle.mk (0 : 0 ⟶ P_C) (𝟙 P_C) 0)
  have hT_bp : T_bp ∈ ξ := ξ.biproduct_mem hTA (ξ.contractible₁_mem P_C)
  have hex_bp : IsContravariantHomExact ξ.projective T_bp :=
    (isContravariantHomExact_biproduct_iff _ _ _).mpr
      ⟨hexA, (IsSplitTriangle.isContravariantHomExact ⟨contractible_distinguished₁ P_C, rfl⟩ _)⟩
  let v₁₂ : K_A ⟶ P_A ⊞ P_C := biprod.lift f_A 0
  let u₁₂ : P_A ⊞ P_C ⟶ d.G := biprod.map g_A (𝟙 P_C) ≫ eG.inv
  let w₁₂ : d.G ⟶ K_A⟦(1 : ℤ)⟧ := eG.hom ≫ biprod.fst ≫ h_A
  let e₁₂ : T_bp ≅ Triangle.mk v₁₂ u₁₂ w₁₂ :=
    (biproductTriangleMkIso _ _ _ _ _ _).trans <| by
      refine Triangle.isoMk _ _ (biprodZeroIso K_A) (Iso.refl _) eG.symm ?_ ?_ ?_
      · dsimp [biprodZeroIso, v₁₂]
        apply biprod.hom_ext <;> simp
      · dsimp [u₁₂]
        simp
      · dsimp [biprodZeroIso, w₁₂]
        rw [Category.assoc, Iso.inv_hom_id_assoc]
        apply biprod.hom_ext'
        · simp only [biprod.inl_map_assoc, biprod.inl_desc_assoc, biprod.inl_fst_assoc]
          rw [← Functor.map_comp, biprod.inl_fst, _root_.CategoryTheory.Functor.map_id,
            Category.comp_id]
        · simp only [biprod.inr_map_assoc, biprod.inr_desc_assoc, zero_comp,
            biprod.inr_fst_assoc]
  have hT₁ : Triangle.mk v₁₂ u₁₂ w₁₂ ∈ ξ := ξ.mem_of_iso hT_bp e₁₂
  have hex₁ : IsContravariantHomExact ξ.projective (Triangle.mk v₁₂ u₁₂ w₁₂) :=
    hex_bp.of_iso e₁₂
  obtain ⟨K_B, v₁₃, w₁₃, h₁₃⟩ := distinguished_cocone_triangle₁ (u₁₂ ≫ d.β)
  have hT₁₃ : Triangle.mk v₁₃ (u₁₂ ≫ d.β) w₁₃ ∈ ξ :=
    ξ.comp_deflation_mem rfl hT₁ hd_left h₁₃
  let o := _root_.CategoryTheory.Triangulated.someOctahedron' (rfl : u₁₂ ≫ d.β = u₁₂ ≫ d.β)
    (ξ.distinguished hT₁) (ξ.distinguished hd_left) h₁₃
  have hTK : Triangle.mk o.m₁ o.m₃ (d.α ≫ w₁₂) ∈ ξ :=
    ξ.octahedron'_triangle_mem hT₁ hd_left o
  have hex₁₃ : IsContravariantHomExact ξ.projective (Triangle.mk v₁₃ (u₁₂ ≫ d.β) w₁₃) :=
    isContravariantHomExact_of_octahedron'_comp o hex₁ hex_left
  exact ⟨K_B, P_A ⊞ P_C, v₁₃, u₁₂ ≫ d.β, w₁₃, hT₁₃, ξ.biprod_mem_projective hPA hPC, hex₁₃,
    ⟨K_A, d.M, o.m₁, o.m₃, d.α ≫ w₁₂, hTK, hKA, hdM⟩⟩

private lemma hasGPExtension_coresStep (ξ : ProperClass C) {B : C} (hB : HasGPExtension ξ B) :
    ∃ (P K : C) (f' : B ⟶ P) (g' : P ⟶ K) (h' : K ⟶ B⟦(1 : ℤ)⟧),
      Triangle.mk f' g' h' ∈ ξ ∧ ξ.projective P ∧
      IsContravariantHomExact ξ.projective (Triangle.mk f' g' h') ∧ HasGPExtension ξ K := by
  obtain ⟨A, C', f, g, h, hT, hA, hC⟩ := hB
  obtain ⟨P_A, K_A, i_A, p_A, e_A, hTA, hPA, hKA, hexA⟩ := hA.exists_right_triangle
  obtain ⟨P_C, K_C, i_C, p_C, e_C, hTC, hPC, hKC, hexC⟩ := hC.exists_right_triangle
  obtain ⟨d⟩ := exists_cobaseChange (ξ.distinguished hT) i_A
  let eLeft := isoTriangleOfMor₁ (e₂ := Iso.refl P_A) (by simp) hTA d.vert_left
  have hd_left : Triangle.mk i_A d.η d.θ ∈ ξ := ξ.mem_of_iso hTA eLeft
  have hex_left : IsContravariantHomExact ξ.projective (Triangle.mk i_A d.η d.θ) :=
    hexA.of_iso eLeft
  have hdQ : ξ.gorensteinProjective d.Q :=
    ξ.gorensteinProjective.prop_of_iso (Triangle.π₃.mapIso eLeft) hKA
  have hsplit_bot := ξ.ext_zero_of_gorensteinProjective
    (ξ.cobaseChange_mem i_A hT d) hPA hC
  obtain ⟨eF, heF₁, heF₂⟩ := exists_iso_binaryBiproduct_of_distTriang _ d.horiz_bot hsplit_bot.2
  obtain ⟨d2⟩ := exists_cobaseChange (ξ.distinguished hd_left) f
  have hd_right : Triangle.mk d.β d.υ d.ω ∈ ξ :=
    ξ.mem_of_mor₃_eq (ξ.cobaseChange_mem f hd_left d2) d.vert_right d.comm_ω.symm
  have hex_right : IsContravariantHomExact ξ.projective (Triangle.mk d.β d.υ d.ω) :=
    (isContravariantHomExact_iff_zero d.vert_right).mpr fun Q hQ ψ ↦ by
      dsimp only [Triangle.mk]
      rw [d.comm_ω, Category.assoc]
      exact ((isContravariantHomExact_iff_zero d.vert_left).mp hex_left) hQ (f⟦(1 : ℤ)⟧' ≫ ψ)
  let T_bp := biproductTriangle (Triangle.mk (𝟙 P_A) (0 : P_A ⟶ 0) 0) (Triangle.mk i_C p_C e_C)
  have hT_bp : T_bp ∈ ξ := ξ.biproduct_mem (ξ.contractible_mem P_A) hTC
  have hex_bp : IsContravariantHomExact ξ.projective T_bp :=
    (isContravariantHomExact_biproduct_iff _ _ _).mpr
      ⟨(IsSplitTriangle.isContravariantHomExact ⟨contractible_distinguished P_A, rfl⟩ _), hexC⟩
  let u₂₃ : d.F ⟶ P_A ⊞ P_C := eF.hom ≫ biprod.map (𝟙 P_A) i_C
  let v₂₃ : P_A ⊞ P_C ⟶ K_C := biprod.snd ≫ p_C
  let w₂₃ : K_C ⟶ d.F⟦(1 : ℤ)⟧ := e_C ≫ biprod.inr⟦(1 : ℤ)⟧' ≫ eF.inv⟦(1 : ℤ)⟧'
  let e₂₃ : T_bp ≅ Triangle.mk u₂₃ v₂₃ w₂₃ :=
    (biproductTriangleMkIso _ _ _ _ _ _).trans <|
      Triangle.isoMk _ _ eF.symm (Iso.refl _) (zeroBiprodIso K_C)
        (by dsimp [u₂₃]; simp)
        (by dsimp [zeroBiprodIso, v₂₃]; simp [biprod.map_snd])
        (by
          dsimp [zeroBiprodIso, w₂₃]
          apply biprod.hom_ext' <;>
            simp [biprod.inl_map_assoc, biprod.inr_map_assoc, biprod.inr_desc_assoc])
  have hT₂ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ ξ := ξ.mem_of_iso hT_bp e₂₃
  have hex₂ : IsContravariantHomExact ξ.projective (Triangle.mk u₂₃ v₂₃ w₂₃) :=
    hex_bp.of_iso e₂₃
  obtain ⟨K_B, v₁₃, w₁₃, h₁₃⟩ := distinguished_cocone_triangle (d.β ≫ u₂₃)
  have hT₁₃ : Triangle.mk (d.β ≫ u₂₃) v₁₃ w₁₃ ∈ ξ :=
    ξ.comp_inflation_mem rfl hd_right hT₂ h₁₃
  let o := _root_.CategoryTheory.Triangulated.someOctahedron (rfl : d.β ≫ u₂₃ = d.β ≫ u₂₃)
    (ξ.distinguished hd_right) (ξ.distinguished hT₂) h₁₃
  have hTK : Triangle.mk o.m₁ o.m₃ (w₂₃ ≫ d.υ⟦(1 : ℤ)⟧') ∈ ξ :=
    ξ.octahedron_triangle_mem hd_right hT₂ o
  have hex₁₃ : IsContravariantHomExact ξ.projective (Triangle.mk (d.β ≫ u₂₃) v₁₃ w₁₃) :=
    isContravariantHomExact_of_comp_inflation rfl (h₁₂ := ξ.distinguished hd_right)
      (h₂₃ := ξ.distinguished hT₂) h₁₃ hex_right hex₂
  exact ⟨P_A ⊞ P_C, K_B, d.β ≫ u₂₃, v₁₃, w₁₃, hT₁₃, ξ.biprod_mem_projective hPA hPC, hex₁₃,
    ⟨d.Q, K_C, o.m₁, o.m₃, w₂₃ ≫ d.υ⟦(1 : ℤ)⟧', hTK, hdQ, hKC⟩⟩

/-- Extension closure of `ξ`-Gorenstein projective objects ([AS04, Theorem 3.11]): in a
triangulated category, if `A ⟶ B ⟶ C ⟶ A⟦1⟧` lies in `ξ` with `A` and `C` `ξ`-Gorenstein
projective, then `B` is also `ξ`-Gorenstein projective. -/
theorem gorensteinProjective_extension (ξ : ProperClass C) {A B C' : C}
    {f : A ⟶ B} {g : B ⟶ C'} {h : C' ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ ξ)
    (hA : ξ.gorensteinProjective A) (hC : ξ.gorensteinProjective C') :
    ξ.gorensteinProjective B := by
  have hB : HasGPExtension ξ B := ⟨A, C', f, g, h, hT, hA, hC⟩
  obtain ⟨R, hRobj, hRhex⟩ := (hasResolution_def _ _ _ _).mp
    (hasResolution_of_step (𝒳 := ξ.projective) (𝒴 := ξ.projective)
      (P := HasGPExtension ξ) (fun _ h ↦ hasGPExtension_resStep ξ h) hB)
  obtain ⟨L, hLobj, hLhex⟩ := (hasCoresolution_def _ _ _ _).mp
    (hasCoresolution_of_step (𝒳 := ξ.projective) (𝒴 := ξ.projective)
      (P := HasGPExtension ξ) (fun _ h ↦ hasGPExtension_coresStep ξ h) hB)
  exact ⟨ExactSeq.splice R L, ExactSeq.splice_obj_mem R L hRobj hLobj,
    ExactSeq.splice_isContravariantHomExact R L hRhex hLhex, ExactSeq.splice_ker_zero R L⟩

private def IsGPSummand (ξ : ProperClass C) (A : C) : Prop :=
  ∃ B : C, ξ.gorensteinProjective (A ⊞ B)

private lemma isGPSummand_resStep (ξ : ProperClass C) {A : C} (hA : IsGPSummand ξ A) :
    ∃ (K P : C) (f' : K ⟶ P) (g' : P ⟶ A) (h' : A ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk f' g' h' ∈ ξ ∧ ξ.projective P ∧
      IsContravariantHomExact ξ.projective (Triangle.mk f' g' h') ∧ IsGPSummand ξ K := by
  obtain ⟨B, hAB⟩ := hA
  obtain ⟨K, P, f, g, h, hT, hP, hK, hex⟩ := hAB.exists_left_triangle
  let Tsplit : Triangle C := Triangle.mk (biprod.inr : B ⟶ A ⊞ B) (biprod.fst : A ⊞ B ⟶ A) 0
  have hTsplit : Tsplit ∈ ξ :=
    ξ.mem_of_iso (ξ.binaryBiproduct_mem B A) (Triangle.isoMk _ _ (Iso.refl _)
      (biprodSwapIso B A) (Iso.refl _)
      (by dsimp [Tsplit, binaryBiproductTriangle, biprodSwapIso]; simp)
      (by dsimp [Tsplit, binaryBiproductTriangle, biprodSwapIso]; apply biprod.hom_ext' <;> simp)
      (by dsimp [Tsplit, binaryBiproductTriangle]; simp))
  obtain ⟨L, v₁₃, w₁₃, h₁₃⟩ := distinguished_cocone_triangle₁ (g ≫ biprod.fst)
  have hT₁₃ : Triangle.mk v₁₃ (g ≫ biprod.fst) w₁₃ ∈ ξ :=
    ξ.comp_deflation_mem rfl hT hTsplit h₁₃
  let o := _root_.CategoryTheory.Triangulated.someOctahedron'
    (rfl : g ≫ biprod.fst = g ≫ biprod.fst)
    (ξ.distinguished hT) (ξ.distinguished hTsplit) h₁₃
  have hTK : Triangle.mk o.m₁ o.m₃ (biprod.inr ≫ h) ∈ ξ :=
    ξ.octahedron'_triangle_mem hT hTsplit o
  have hex₁₃ : IsContravariantHomExact ξ.projective (Triangle.mk v₁₃ (g ≫ biprod.fst) w₁₃) :=
    (isContravariantHomExact_iff_zero h₁₃).mpr fun Q hQ ψ ↦ by
      have hw : w₁₃ = biprod.inl ≫ h ≫ o.m₁⟦(1 : ℤ)⟧' := by
        calc w₁₃ = (biprod.inl ≫ biprod.fst (X := A) (Y := B)) ≫ w₁₃ := by
              rw [biprod.inl_fst, Category.id_comp]
          _ = biprod.inl ≫ (biprod.fst ≫ w₁₃) := Category.assoc _ _ _
          _ = biprod.inl ≫ h ≫ o.m₁⟦(1 : ℤ)⟧' := by rw [o.comm₂]
      have hzero : h ≫ (o.m₁⟦(1 : ℤ)⟧' ≫ ψ) = 0 :=
        ((isContravariantHomExact_iff_zero (ξ.distinguished hT)).mp hex) hQ _
      dsimp only [Triangle.mk]
      rw [hw, Category.assoc, Category.assoc, hzero, comp_zero]
  let Tbp := biproductTriangle (Triangle.mk o.m₁ o.m₃ (biprod.inr ≫ h))
    (Triangle.mk (0 : 0 ⟶ A) (𝟙 A) 0)
  have hTbp : Tbp ∈ ξ := ξ.biproduct_mem hTK (ξ.contractible₁_mem A)
  have hTgp : Triangle.mk (biprod.lift o.m₁ 0 : K ⟶ L ⊞ A) (biprod.map o.m₃ (𝟙 A))
      (biprod.fst ≫ biprod.inr ≫ h : B ⊞ A ⟶ K⟦(1 : ℤ)⟧) ∈ ξ :=
    ξ.mem_of_iso hTbp ((biproductTriangleMkIso _ _ _ _ _ _).trans <|
      Triangle.isoMk _ _ (biprodZeroIso K) (Iso.refl _) (Iso.refl _)
        (by dsimp [biprodZeroIso]; apply biprod.hom_ext <;> simp)
        (by simp)
        (by
          dsimp only [Triangle.mk, biprodZeroIso]
          rw [Category.assoc]
          apply biprod.hom_ext'
          · simp only [biprod.inl_map_assoc, biprod.inl_desc_assoc, Iso.refl_hom,
              Category.id_comp, biprod.inl_fst_assoc]
            rw [← Functor.map_comp, biprod.inl_fst, _root_.CategoryTheory.Functor.map_id,
              Category.comp_id]
          · simp [biprod.inr_map_assoc]))
  have hBA : ξ.gorensteinProjective (B ⊞ A) :=
    ξ.gorensteinProjective.prop_of_iso (biprodSwapIso A B) hAB
  have hLA : ξ.gorensteinProjective (L ⊞ A) := ξ.gorensteinProjective_extension hTgp hK hBA
  exact ⟨L, P, v₁₃, g ≫ biprod.fst, w₁₃, hT₁₃, hP, hex₁₃, ⟨A, hLA⟩⟩

private lemma isGPSummand_coresStep (ξ : ProperClass C) {A : C} (hA : IsGPSummand ξ A) :
    ∃ (P K : C) (f' : A ⟶ P) (g' : P ⟶ K) (h' : K ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f' g' h' ∈ ξ ∧ ξ.projective P ∧
      IsContravariantHomExact ξ.projective (Triangle.mk f' g' h') ∧ IsGPSummand ξ K := by
  obtain ⟨B, hAB⟩ := hA
  obtain ⟨P, K, i, p, e, hT, hP, hK, hex⟩ := hAB.exists_right_triangle
  let Tsplit : Triangle C := Triangle.mk (biprod.inl : A ⟶ A ⊞ B) (biprod.snd : A ⊞ B ⟶ B) 0
  have hTsplit : Tsplit ∈ ξ := ξ.binaryBiproduct_mem A B
  have hex_split : IsContravariantHomExact ξ.projective Tsplit :=
    IsSplitTriangle.isContravariantHomExact ⟨ξ.distinguished hTsplit, rfl⟩ _
  obtain ⟨L, v₁₃, w₁₃, h₁₃⟩ := distinguished_cocone_triangle (biprod.inl ≫ i)
  have hT₁₃ : Triangle.mk (biprod.inl ≫ i) v₁₃ w₁₃ ∈ ξ :=
    ξ.comp_inflation_mem rfl hTsplit hT h₁₃
  let o := _root_.CategoryTheory.Triangulated.someOctahedron
    (rfl : biprod.inl ≫ i = biprod.inl ≫ i)
    (ξ.distinguished hTsplit) (ξ.distinguished hT) h₁₃
  have hTK : Triangle.mk o.m₁ o.m₃ (e ≫ biprod.snd⟦(1 : ℤ)⟧') ∈ ξ :=
    ξ.octahedron_triangle_mem hTsplit hT o
  have hex₁₃ : IsContravariantHomExact ξ.projective (Triangle.mk (biprod.inl ≫ i) v₁₃ w₁₃) :=
    isContravariantHomExact_of_comp_inflation rfl (h₁₂ := ξ.distinguished hTsplit)
      (h₂₃ := ξ.distinguished hT) h₁₃ hex_split hex
  let Tbp := biproductTriangle (Triangle.mk o.m₁ o.m₃ (e ≫ biprod.snd⟦(1 : ℤ)⟧'))
    (Triangle.mk (𝟙 A) (0 : A ⟶ 0) 0)
  have hTbp : Tbp ∈ ξ := ξ.biproduct_mem hTK (ξ.contractible_mem A)
  have hTgp : Triangle.mk (biprod.map o.m₁ (𝟙 A) : B ⊞ A ⟶ L ⊞ A) (biprod.fst ≫ o.m₃)
      (e ≫ biprod.snd⟦(1 : ℤ)⟧' ≫ biprod.inl⟦(1 : ℤ)⟧' : K ⟶ (B ⊞ A)⟦(1 : ℤ)⟧) ∈ ξ :=
    ξ.mem_of_iso hTbp ((biproductTriangleMkIso _ _ _ _ _ _).trans <|
      Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (biprodZeroIso K)
        (by simp)
        (by dsimp [biprodZeroIso]; simp [biprod.map_fst])
        (by
          dsimp only [Triangle.mk, biprodZeroIso]
          apply biprod.hom_ext' <;>
            simp [biprod.inl_map_assoc, biprod.inr_map_assoc]))
  have hBA : ξ.gorensteinProjective (B ⊞ A) :=
    ξ.gorensteinProjective.prop_of_iso (biprodSwapIso A B) hAB
  have hLA : ξ.gorensteinProjective (L ⊞ A) := ξ.gorensteinProjective_extension hTgp hBA hK
  exact ⟨P, L, biprod.inl ≫ i, v₁₃, w₁₃, hT₁₃, hP, hex₁₃, ⟨A, hLA⟩⟩

/-- Direct summand (retract) closure of `ξ`-Gorenstein projective objects ([AS04, Proposition 3.12])
in a triangulated category. -/
instance instIsStableUnderRetractsGorensteinProjective (ξ : ProperClass C) :
    ξ.gorensteinProjective.IsStableUnderRetracts where
  of_retract {A G} r hG := by
    obtain ⟨B, g, h, hT⟩ := distinguished_cocone_triangle r.i
    have hsplit : IsSplitMono (Triangle.mk r.i g h).mor₁ := IsSplitMono.mk ⟨r.r, r.retract⟩
    have hz : h = 0 := (isSplitMono_mor₁_iff_mor₃_eq_zero hT).mp hsplit
    obtain ⟨e, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT hz
    have hAB : IsGPSummand ξ A := ⟨B, ξ.gorensteinProjective.prop_of_iso e hG⟩
    obtain ⟨R, hRobj, hRhex⟩ := (hasResolution_def _ _ _ _).mp
      (hasResolution_of_step (𝒳 := ξ.projective) (𝒴 := ξ.projective)
        (P := IsGPSummand ξ) (fun _ h ↦ isGPSummand_resStep ξ h) hAB)
    obtain ⟨L, hLobj, hLhex⟩ := (hasCoresolution_def _ _ _ _).mp
      (hasCoresolution_of_step (𝒳 := ξ.projective) (𝒴 := ξ.projective)
        (P := IsGPSummand ξ) (fun _ h ↦ isGPSummand_coresStep ξ h) hAB)
    exact ⟨ExactSeq.splice R L, ExactSeq.splice_obj_mem R L hRobj hLobj,
      ExactSeq.splice_isContravariantHomExact R L hRhex hLhex, ExactSeq.splice_ker_zero R L⟩

lemma gorensteinProjective_of_retract (ξ : ProperClass C) {A G : C} (r : Retract A G)
    (hG : ξ.gorensteinProjective G) : ξ.gorensteinProjective A :=
  ξ.gorensteinProjective.prop_of_retract r hG

lemma biprod_gorensteinProjective_iff (ξ : ProperClass C) (A B : C) :
    ξ.gorensteinProjective (A ⊞ B) ↔
      ξ.gorensteinProjective A ∧ ξ.gorensteinProjective B :=
  ⟨fun h ↦ ⟨ξ.gorensteinProjective_of_retract (BinaryBiproduct.bicone A B).retract_left h,
    ξ.gorensteinProjective_of_retract (BinaryBiproduct.bicone A B).retract_right h⟩,
   fun ⟨hA, hB⟩ ↦ ξ.biprod_mem_gorensteinProjective hA hB⟩

end ExtensionAndRetract

section GorensteinProjDim

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `ξ.HasGorensteinProjDimLe A n` asserts that `A` admits a finite `ξ`-exact sequence
`0 ⟶ G_n ⟶ ... ⟶ G_0 ⟶ A ⟶ 0` of length `n + 1` whose terms `G_k` are all `ξ`-Gorenstein
projective. -/
def HasGorensteinProjDimLe (ξ : ProperClass C) (A : C) (n : ℕ) : Prop :=
  ∃ S : FiniteExactSeq ξ 0 A (n + 1), ∀ k : Fin (n + 1), ξ.gorensteinProjective (S.obj k)

/-- Definitional unfolding of `ProperClass.HasGorensteinProjDimLe`. -/
theorem hasGorensteinProjDimLe_def (ξ : ProperClass C) (A : C) (n : ℕ) :
    ξ.HasGorensteinProjDimLe A n ↔
      ∃ S : FiniteExactSeq ξ 0 A (n + 1),
        ∀ k : Fin (n + 1), ξ.gorensteinProjective (S.obj k) := Iff.rfl

/-- `ξ`-Gorenstein projective dimension `0` characterizes `ξ`-Gorenstein projective objects. -/
@[simp] theorem hasGorensteinProjDimLe_zero_iff (ξ : ProperClass C) (A : C) :
    ξ.HasGorensteinProjDimLe A 0 ↔ ξ.gorensteinProjective A := by
  refine ⟨fun ⟨S, hobj⟩ ↦ ?_, fun hA ↦ ⟨FiniteExactSeq.ofIso ξ (Iso.refl A), fun _ ↦ hA⟩⟩
  exact ξ.gorensteinProjective.prop_of_iso S.isoOfZeroOne (hobj 0)

private lemma extendZeroLeft_obj_mem {ξ : ProperClass C} {A : C} {n : ℕ}
    {𝒳 : ObjectProperty C} [𝒳.ContainsZero] [𝒳.IsClosedUnderIsomorphisms]
    (S : FiniteExactSeq ξ 0 A n) (hobj : ∀ k : Fin n, 𝒳 (S.obj k)) :
    ∀ m (k : Fin (n + m)), 𝒳 ((S.extendZeroLeft m).obj k)
  | 0, k => hobj k
  | m + 1, k => by
    induction k using Fin.lastCases with
    | last =>
      simpa [FiniteExactSeq.extendZeroLeft, FiniteExactSeq.extendZeroOne] using 𝒳.prop_zero
    | cast j =>
      simpa [FiniteExactSeq.extendZeroLeft, FiniteExactSeq.extendZeroOne] using
        extendZeroLeft_obj_mem S hobj m j

lemma hasGorensteinProjDimLe_mono {ξ : ProperClass C} {A : C} {n m : ℕ} (hnm : n ≤ m)
    (hn : ξ.HasGorensteinProjDimLe A n) : ξ.HasGorensteinProjDimLe A m := by
  obtain ⟨S, hobj⟩ := hn
  have hlen : n + 1 + (m - n) = m + 1 := by omega
  refine ⟨(S.extendZeroLeft (m - n)).cast hlen, fun k ↦ ?_⟩
  rw [FiniteExactSeq.cast_obj]
  exact extendZeroLeft_obj_mem S hobj (m - n) (k.cast hlen.symm)

/-- The **`ξ`-Gorenstein projective dimension** `ξ.gpd A : ℕ∞` of an object `A` in `C`, valued
in `ℕ∞` (with `⊤` representing infinite dimension). -/
noncomputable def gpd (ξ : ProperClass C) (A : C) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ξ.HasGorensteinProjDimLe A n), (n : ℕ∞)

/-- The `ξ`-Gorenstein projective dimension of `A` is at most `n` if and only if
`ξ.HasGorensteinProjDimLe A n`. -/
theorem gpd_le_iff (ξ : ProperClass C) (A : C) (n : ℕ) :
    ξ.gpd A ≤ n ↔ ξ.HasGorensteinProjDimLe A n := by
  refine ⟨fun h ↦ ?_, fun hn ↦ iInf₂_le n hn⟩
  by_contra hnot
  have hge : ((n + 1 : ℕ) : ℕ∞) ≤ ξ.gpd A := by
    refine le_iInf₂ fun k hk ↦ ?_
    exact Nat.cast_le.mpr (Nat.lt_of_not_ge fun hkn ↦ hnot (hasGorensteinProjDimLe_mono hkn hk))
  have hlt : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := hge.trans h
  rw [Nat.cast_le] at hlt
  omega

lemma gpd_eq_zero_iff (ξ : ProperClass C) (A : C) :
    ξ.gpd A = 0 ↔ ξ.gorensteinProjective A := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, ξ.gpd_le_iff A 0, hasGorensteinProjDimLe_zero_iff]

end GorensteinProjDim

end ProperClass

end PaperLib.CategoryTheory.Triangulated
