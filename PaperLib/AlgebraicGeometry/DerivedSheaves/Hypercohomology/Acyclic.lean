module

public import PaperLib.AlgebraicGeometry.DerivedSheaves.Hypercohomology.Comparison
public import PaperLib.AlgebraicGeometry.DerivedSheaves.WeakSerre
public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage

import TauCeti.CategoryTheory.Abelian.Injective.Ext
import TauCeti.CategoryTheory.Abelian.RightDerived

/-!
# Complex-Level Acyclic Collapse, `D⁺_Q` Preservation, and Site Cohomology Recovery

Complex-level acyclic collapse and weak-Serre `D⁺_Q` preservation for total right derived functors
`RF : D⁺(C) ⥤ D⁺(D)`, together with site-level recovery of classical sheaf cohomology and higher
direct images on degree-zero single sheaves:

* **Complex-level acyclic collapse and weak-Serre preservation**: truncation-homology helpers,
  complex-level collapse `rightDerivedPlusCohomologyIsoOfAcyclic` (`ℝⁿF(K) ≅ F(Hⁿ(K))`), and
  weak-Serre `D⁺_Q` preservation `cohomologicalPlus_rightDerivedFunctorPlus`.
* **Site hypercohomology and hyper-direct-image recovery**: natural recovery of classical sheaf
  cohomology `Sheaf.H` / `Sheaf.functorH` (`rightDerivedGlobalSectionsAddEquivH`,
  `rightDerivedGlobalSectionsIsoFunctorH`, `hypercohomologySingleZeroAddEquivH`,
  `singleZeroCompHypercohomologyIsoFunctorH`) and site higher direct images
  `sheafHigherDirectImage` (`singleZeroCompSheafHyperDirectImageIso`,
  `isZero_sheafHyperDirectImage_singleZero_of_neg`), plus a concrete separation witness on
  `AddCommGrpCat.{0}`.

## Main declarations

* `CategoryTheory.Functor.rightDerivedPlusCohomologyIsoOfAcyclic`,
  `CategoryTheory.Functor.cohomologicalPlus_rightDerivedFunctorPlus`.
* `CategoryTheory.Sheaf.rightDerivedGlobalSectionsAddEquivH`,
  `CategoryTheory.Sheaf.rightDerivedGlobalSectionsIsoFunctorH`,
  `CategoryTheory.Sheaf.hypercohomologySingleZeroAddEquivH`,
  `CategoryTheory.Sheaf.singleZeroCompHypercohomologyIsoFunctorH`,
  `CategoryTheory.Functor.singleZeroCompSheafHyperDirectImageIso`,
  `CategoryTheory.Functor.isZero_sheafHyperDirectImage_singleZero_of_neg`,
  `AddCommGrpCat.nontrivial_rightDerivedPlusCohomology_zero_int`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated Opposite

/-! ### 1. Complex-level acyclic collapse and weak-Serre `D⁺_Q` preservation -/

namespace CategoryTheory.Functor

section AcyclicCollapse

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- Canonical isomorphism `X ≅ (Hⁿ(X))[-n]⁺` in `DerivedCategory.Plus C` when `X` has both `IsGE
n` and `IsLE n`. -/
private noncomputable def plusIsoSingleOfIsGEOfIsLE [HasDerivedCategory C]
    (X : DerivedCategory.Plus C) (n : ℤ) [X.IsGE n] [X.IsLE n] :
    X ≅ (DerivedCategory.Plus.singleFunctor C n).obj
      ((DerivedCategory.Plus.homologyFunctor C n).obj X) :=
  let Y₀ := (DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (DerivedCategory.Plus.ι.obj X) n).choose
  let e₀ : DerivedCategory.Plus.ι.obj X ≅ (DerivedCategory.singleFunctor C n).obj Y₀ :=
    (DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
      (DerivedCategory.Plus.ι.obj X) n).choose_spec.some
  let eY : Y₀ ≅ (DerivedCategory.Plus.homologyFunctor C n).obj X :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso C n).app Y₀).symm ≪≫
      (DerivedCategory.homologyFunctor C n).mapIso e₀.symm
  DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso
    (e₀ ≪≫ (DerivedCategory.singleFunctor C n).mapIso eY ≪≫
      ((DerivedCategory.Plus.singleFunctorιIso C n).app _).symm)

/-- For `i < b`, `truncLTι b` induces an isomorphism on degree-`i` cohomology in `D⁺(C)`. -/
private lemma homology_truncLT_iso_of_lt [HasDerivedCategory C]
    (K : DerivedCategory.Plus C) (b i : ℤ) (hi : i < b) :
    IsIso ((DerivedCategory.Plus.homologyFunctor C i).map
      ((DerivedCategory.Plus.TStructure.t.truncLTι b).app K)) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  have hT := DerivedCategory.Plus.ι.map_distinguished _ (t.triangleLTGE_distinguished b K)
  let G := DerivedCategory.Plus.ι.obj ((t.truncGE b).obj K)
  let φ := (DerivedCategory.homologyFunctor C i).map
    (DerivedCategory.Plus.ι.map ((t.truncLTι b).app K))
  have : Mono φ := (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT (i - 1) i
    (by lia)).2 ((DerivedCategory.isZero_of_isGE G b (i - 1) (by lia)).eq_of_src _ _)
  have : Epi φ := (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT i).2
    ((DerivedCategory.isZero_of_isGE G b i (by lia)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi φ

/-- For `a ≤ i`, `truncGEπ a` induces an isomorphism on degree-`i` cohomology in `D⁺(C)`. -/
private lemma homology_truncGE_iso_of_le [HasDerivedCategory C]
    (K : DerivedCategory.Plus C) (a i : ℤ) (ha : a ≤ i) :
    IsIso ((DerivedCategory.Plus.homologyFunctor C i).map
      ((DerivedCategory.Plus.TStructure.t.truncGEπ a).app K)) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  have hT := DerivedCategory.Plus.ι.map_distinguished _ (t.triangleLTGE_distinguished a K)
  let L := DerivedCategory.Plus.ι.obj ((t.truncLT a).obj K)
  let ψ := (DerivedCategory.homologyFunctor C i).map
    (DerivedCategory.Plus.ι.map ((t.truncGEπ a).app K))
  have : Mono ψ := (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ hT i).2
    ((DerivedCategory.isZero_of_isLE L (a - 1) i (by lia)).eq_of_src _ _)
  have : Epi ψ := (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT i (i + 1)
    (by lia)).2 ((DerivedCategory.isZero_of_isLE L (a - 1) (i + 1) (by lia)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ψ

/-- Canonical degree-`m` cohomology isomorphism for the two-sided truncation `(truncGELT m (m +
1)).obj K`. -/
private noncomputable def homologyTruncGELTIso [HasDerivedCategory C]
    (K : DerivedCategory.Plus C) (m : ℤ) :
    (DerivedCategory.Plus.homologyFunctor C m).obj
      ((DerivedCategory.Plus.TStructure.t.truncGELT m (m + 1)).obj K) ≅
    (DerivedCategory.Plus.homologyFunctor C m).obj K := by
  have := homology_truncGE_iso_of_le ((DerivedCategory.Plus.TStructure.t.truncLT (m + 1)).obj K)
    m m le_rfl
  have := homology_truncLT_iso_of_lt K (m + 1) m (by lia)
  exact (asIso ((DerivedCategory.Plus.homologyFunctor C m).map
    ((DerivedCategory.Plus.TStructure.t.truncGEπ m).app _))).symm ≪≫
    asIso ((DerivedCategory.Plus.homologyFunctor C m).map
      ((DerivedCategory.Plus.TStructure.t.truncLTι (m + 1)).app K))

section ComplexCollapse

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive]

/-- Vanishing of `ℝʳF(τ_{< b} K)` for `b ≤ r` when `K : D⁺(C)` has `F`-acyclic cohomology. -/
private theorem isZero_rightDerivedPlusCohomology_truncLT_of_acyclic
    (P : ObjectProperty C)
    (hAcyc : ∀ E : C, P E → ∀ i : ℕ, IsZero ((F.rightDerived (i + 1)).obj E))
    (K : DerivedCategory.Plus C)
    (hPK : DerivedCategory.cohomological P (DerivedCategory.Plus.ι.obj K)) :
    ∀ b r : ℤ, b ≤ r →
      IsZero ((F.rightDerivedPlusCohomology r).obj
        ((DerivedCategory.Plus.TStructure.t.truncLT b).obj K)) := by
  obtain ⟨a, ha⟩ := K.property
  have : K.IsGE a := (DerivedCategory.Plus.isGE_ι_obj_iff K a).mp ha
  have hStep : ∀ k : ℕ, ∀ r : ℤ, a + k ≤ r →
      IsZero ((F.rightDerivedPlusCohomology r).obj
        ((DerivedCategory.Plus.TStructure.t.truncLT (a + k)).obj K)) := by
    intro k
    induction k with
    | zero =>
      intro r _
      have hZ : IsZero ((DerivedCategory.Plus.TStructure.t.truncLT (a + (0 : ℕ))).obj K) := by
        rw [← DerivedCategory.Plus.TStructure.t.isGE_iff_isZero_truncLT_obj]
        simpa using (inferInstance : K.IsGE a)
      exact (F.rightDerivedPlusCohomology r).map_isZero hZ
    | succ k ih =>
      intro r hr
      let m : ℤ := a + k
      let t := DerivedCategory.Plus.TStructure.t (C := C)
      let T := (t.triangleLTLTGELT m (m + 1) (by lia)).obj K
      have hT : T ∈ distTriang (DerivedCategory.Plus C) :=
        t.triangleLTLTGELT_distinguished m (m + 1) (by lia) K
      have hm_eq : m + 1 = a + ↑(k + 1) := by push_cast; ring
      have h1 : IsZero ((F.rightDerivedPlusCohomology r).obj T.obj₁) := ih r (by lia)
      have : T.obj₃.IsGE m := inferInstanceAs (((t.truncGELT m (m + 1)).obj K).IsGE m)
      have : T.obj₃.IsLE m := by
        have hle' : ((t.truncGELT m (m + 1)).obj K).IsLE (m + 1 - 1) := inferInstance
        change ((t.truncGELT m (m + 1)).obj K).IsLE m; simpa using hle'
      let eSingle := plusIsoSingleOfIsGEOfIsLE T.obj₃ m ≪≫
        (DerivedCategory.Plus.singleFunctor C m).mapIso (homologyTruncGELTIso K m)
      obtain ⟨j, hj⟩ : ∃ j : ℕ, m + ((j + 1 : ℕ) : ℤ) = r := ⟨(r - m - 1).toNat, by lia⟩
      have h3 : IsZero ((F.rightDerivedPlusCohomology r).obj T.obj₃) :=
        (hAcyc _ (hPK m) j).of_iso (((F.rightDerivedPlusCohomology r).mapIso eSingle) ≪≫
          (F.singleCompRightDerivedPlusCohomologyIso m r (j + 1) hj).app _)
      have hEx := F.rightDerivedPlusCohomology_exact₂ T hT r
      have hZ2 : IsZero ((F.rightDerivedPlusCohomology r).obj T.obj₂) := by
        rw [IsZero.iff_id_eq_zero]
        have hf0 : (F.rightDerivedPlusCohomology r).map T.mor₁ = 0 := h1.eq_of_src _ _
        have hg0 : (F.rightDerivedPlusCohomology r).map T.mor₂ = 0 := h3.eq_of_tgt _ _
        have : Mono ((F.rightDerivedPlusCohomology r).map T.mor₂) := hEx.mono_g hf0
        exact zero_of_comp_mono ((F.rightDerivedPlusCohomology r).map T.mor₂)
          (by rw [Category.id_comp, hg0])
      change IsZero ((F.rightDerivedPlusCohomology r).obj ((t.truncLT (a + ↑(k + 1))).obj K))
      rw [← hm_eq]
      exact hZ2
  intro b r hbr
  by_cases hba : b ≤ a
  · have hKge : K.IsGE b := DerivedCategory.Plus.TStructure.t.isGE_of_ge K b a hba
    have hZ : IsZero ((DerivedCategory.Plus.TStructure.t.truncLT b).obj K) := by
      rw [← DerivedCategory.Plus.TStructure.t.isGE_iff_isZero_truncLT_obj b K]
      exact hKge
    exact (F.rightDerivedPlusCohomology r).map_isZero hZ
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by lia⟩
    exact hStep k r hbr

/-- **Complex-level acyclic collapse**: if `F : C ⥤ D` preserves finite limits, `P` is an object
property on `C` whose objects are `F`-acyclic, and `K : D⁺(C)` has cohomology in `P` in every
degree, then `ℝⁿF(K) ≅ F(Hⁿ(K))` for every `n : ℤ`. -/
noncomputable def rightDerivedPlusCohomologyIsoOfAcyclic [PreservesFiniteLimits F]
    (P : ObjectProperty C)
    (hAcyc : ∀ E : C, P E → ∀ i : ℕ, IsZero ((F.rightDerived (i + 1)).obj E))
    (K : DerivedCategory.Plus C)
    (hPK : DerivedCategory.cohomological P (DerivedCategory.Plus.ι.obj K)) (n : ℤ) :
    (F.rightDerivedPlusCohomology n).obj K ≅
      F.obj ((DerivedCategory.Plus.homologyFunctor C n).obj K) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let T := (t.triangleLTLTGELT n (n + 1) (by lia)).obj K
  have hT : T ∈ distTriang (DerivedCategory.Plus C) :=
    t.triangleLTLTGELT_distinguished n (n + 1) (by lia) K
  have hz₁ := isZero_rightDerivedPlusCohomology_truncLT_of_acyclic F P hAcyc K hPK n n le_rfl
  have hz₂ := isZero_rightDerivedPlusCohomology_truncLT_of_acyclic F P hAcyc K hPK n (n + 1)
    (by lia)
  have : Mono ((F.rightDerivedPlusCohomology n).map T.mor₂) :=
    (F.rightDerivedPlusCohomology_exact₂ T hT n).mono_g (hz₁.eq_of_src _ _)
  have : Epi ((F.rightDerivedPlusCohomology n).map T.mor₂) :=
    (F.rightDerivedPlusCohomology_exact₃ T hT n (n + 1) (by lia)).epi_f (hz₂.eq_of_tgt _ _)
  have hIsoMor2 : IsIso ((F.rightDerivedPlusCohomology n).map T.mor₂) := isIso_of_mono_of_epi _
  have : T.obj₃.IsGE n := inferInstanceAs (((t.truncGELT n (n + 1)).obj K).IsGE n)
  have : T.obj₃.IsLE n := by
    have hle' : ((t.truncGELT n (n + 1)).obj K).IsLE (n + 1 - 1) := inferInstance
    change ((t.truncGELT n (n + 1)).obj K).IsLE n; simpa using hle'
  let eSingle := plusIsoSingleOfIsGEOfIsLE T.obj₃ n ≪≫
    (DerivedCategory.Plus.singleFunctor C n).mapIso (homologyTruncGELTIso K n)
  have hIsoTrunc := F.isIso_rightDerivedPlusCohomology_truncLEι K (m := n) (n := n) le_rfl
  exact (@asIso _ _ _ _ _ hIsoTrunc).symm ≪≫
    @asIso _ _ _ _ _ hIsoMor2 ≪≫
    (F.rightDerivedPlusCohomology n).mapIso eSingle ≪≫
    (F.singleCompRightDerivedPlusCohomologyIso n n 0 (by lia)).app _ ≪≫
    F.rightDerivedZeroIsoSelf.app _

/-- **Weak-Serre `D⁺` preservation for total right derived functors**: if `Q` is a weak Serre class
in `D` and every right derived functor `R^q F` (`q : ℕ`) maps `P` into `Q`, then `RF` maps any
`K : D⁺(C)` with cohomology in `P` to an object in `cohomologicalPlus Q`. -/
theorem cohomologicalPlus_rightDerivedFunctorPlus
    {P : ObjectProperty C} {Q : ObjectProperty D} [Q.IsWeakSerreClass]
    (hFQ : ∀ E : C, P E → ∀ q : ℕ, Q ((F.rightDerived q).obj E))
    (K : DerivedCategory.Plus C)
    (hPK : DerivedCategory.cohomological P (DerivedCategory.Plus.ι.obj K)) :
    DerivedCategory.cohomologicalPlus Q
      (DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj K)) := by
  refine ⟨fun n ↦ ?_, (F.rightDerivedFunctorPlus.obj K).property⟩
  obtain ⟨a, ha⟩ := K.property
  have : K.IsGE a := (DerivedCategory.Plus.isGE_ι_obj_iff K a).mp ha
  have hStep : ∀ k : ℕ, DerivedCategory.cohomological Q
      (DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.TStructure.t.truncLT (a + k)).obj K))) := by
    intro k
    induction k with
    | zero =>
      have hZ : IsZero ((DerivedCategory.Plus.TStructure.t.truncLT (a + (0 : ℕ))).obj K) := by
        rw [← DerivedCategory.Plus.TStructure.t.isGE_iff_isZero_truncLT_obj]
        simpa using (inferInstance : K.IsGE a)
      exact fun r ↦ Q.prop_of_isZero ((F.rightDerivedPlusCohomology r).map_isZero hZ)
    | succ k ih =>
      let m : ℤ := a + k
      let t := DerivedCategory.Plus.TStructure.t (C := C)
      let T := (t.triangleLTLTGELT m (m + 1) (by lia)).obj K
      have hT : T ∈ distTriang (DerivedCategory.Plus C) :=
        t.triangleLTLTGELT_distinguished m (m + 1) (by lia) K
      have hTF : (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).mapTriangle.obj T ∈
          distTriang (DerivedCategory D) :=
        (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map_distinguished T hT
      have : T.obj₃.IsGE m := inferInstanceAs (((t.truncGELT m (m + 1)).obj K).IsGE m)
      have : T.obj₃.IsLE m := by
        have hle' : ((t.truncGELT m (m + 1)).obj K).IsLE (m + 1 - 1) := inferInstance
        change ((t.truncGELT m (m + 1)).obj K).IsLE m; simpa using hle'
      let eSingle := plusIsoSingleOfIsGEOfIsLE T.obj₃ m ≪≫
        (DerivedCategory.Plus.singleFunctor C m).mapIso (homologyTruncGELTIso K m)
      have hQ3 : DerivedCategory.cohomological Q
          (DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj T.obj₃)) := fun r ↦ by
        by_cases hrm : r < m
        · exact Q.prop_of_isZero
            ((F.isZero_rightDerivedPlusCohomology_single_of_lt
              ((DerivedCategory.Plus.homologyFunctor C m).obj K) hrm).of_iso
              ((F.rightDerivedPlusCohomology r).mapIso eSingle))
        · obtain ⟨q, hq⟩ : ∃ q : ℕ, m + (q : ℤ) = r := ⟨(r - m).toNat, by lia⟩
          exact Q.prop_of_iso
            (((F.rightDerivedPlusCohomology r).mapIso eSingle ≪≫
              (F.singleCompRightDerivedPlusCohomologyIso m r q hq).app _).symm)
            (hFQ _ (hPK m) q)
      have hQ2 := DerivedCategory.cohomological_ext₂ Q hTF ih hQ3
      have hm_eq : m + 1 = a + ↑(k + 1) := by push_cast; ring
      change DerivedCategory.cohomological Q
        (DerivedCategory.Plus.ι.obj
          (F.rightDerivedFunctorPlus.obj ((t.truncLT (a + ↑(k + 1))).obj K)))
      rw [← hm_eq]
      exact hQ2
  let k₀ : ℕ := (max n a + 1 - a).toNat
  have hk₀ : n ≤ a + k₀ - 1 := by lia
  have hEq : (DerivedCategory.Plus.TStructure.t.truncLE (a + k₀ - 1)).obj K =
      (DerivedCategory.Plus.TStructure.t.truncLT (a + k₀)).obj K := by
    change (DerivedCategory.Plus.TStructure.t.truncLT (a + k₀ - 1 + 1)).obj K = _
    congr 2; lia
  have hIso := F.isIso_rightDerivedPlusCohomology_truncLEι K (m := n) (n := a + k₀ - 1) hk₀
  have hQn_trunc : Q ((F.rightDerivedPlusCohomology n).obj
      ((DerivedCategory.Plus.TStructure.t.truncLE (a + k₀ - 1)).obj K)) := by
    rw [F.rightDerivedPlusCohomology_obj, hEq]
    exact hStep k₀ n
  exact Q.prop_of_iso (@asIso _ _ _ _ _ hIso) hQn_trunc

end ComplexCollapse

end AcyclicCollapse

end CategoryTheory.Functor

/-! ### 2. Site hypercohomology recovery, site hyper-direct-image comparison, and witnesses -/

namespace CategoryTheory

namespace Sheaf

section SiteHypercohomologyRecovery

universe w' v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{max u v}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v})]

/-- Constant abelian sheaf `ℤ` (universe-lifted to `max u v`) on the site `(C, J)`. -/
private noncomputable def constZSheaf : Sheaf J AddCommGrpCat.{max u v} :=
  (constantSheaf J AddCommGrpCat.{max u v}).obj (AddCommGrpCat.of (ULift.{max u v} ℤ))

/-- `ℤ`-linear Coyoneda functor corepresented by the constant sheaf `constZSheaf J`. -/
private noncomputable def linearCoyonedaConstZ :
    Sheaf J AddCommGrpCat.{max u v} ⥤ ModuleCat.{max u v} ℤ :=
  (linearCoyoneda ℤ (Sheaf J AddCommGrpCat.{max u v})).obj (op (constZSheaf J))

/-- Additivity of `linearCoyonedaConstZ`. -/
private instance instAdditiveLinearCoyonedaConstZ : (linearCoyonedaConstZ J).Additive := by
  dsimp only [linearCoyonedaConstZ]; infer_instance

/-- Abelian-group-valued Coyoneda functor corepresented by `constZSheaf J`. -/
private noncomputable def coyonedaConstZFunctor :
    Sheaf J AddCommGrpCat.{max u v} ⥤ AddCommGrpCat.{max u v} :=
  linearCoyonedaConstZ J ⋙ forget₂ (ModuleCat.{max u v} ℤ) AddCommGrpCat.{max u v}

/-- Additivity of `coyonedaConstZFunctor`. -/
private instance instAdditiveCoyonedaConstZFunctor : (coyonedaConstZFunctor J).Additive := by
  dsimp only [coyonedaConstZFunctor]; infer_instance

/-- Natural isomorphism identifying `Sheaf.Γ J AddCommGrpCat` with `Hom(constZSheaf J, -)`. -/
private noncomputable def globalSectionsIsoCoyonedaConstZ :
    Sheaf.Γ J AddCommGrpCat.{max u v} ≅ coyonedaConstZFunctor J :=
  have : (constantSheaf J AddCommGrpCat.{max u v}).Additive :=
    (constantSheafΓAdj J AddCommGrpCat.{max u v}).left_adjoint_additive
  NatIso.ofComponents
    (fun F ↦ AddEquiv.toAddCommGrpIso
      (((AddCommGrpCat.uliftZMultiplesAddEquiv
          ((Sheaf.Γ J AddCommGrpCat.{max u v}).obj F)).symm).trans
        ((constantSheafΓAdj J AddCommGrpCat.{max u v}).homAddEquiv _ F).symm))
    (fun {F G} f ↦ by
      ext x; apply ((constantSheafΓAdj J AddCommGrpCat.{max u v}).homEquiv _ G).injective
      change (constantSheafΓAdj J AddCommGrpCat.{max u v}).homEquiv _ G
          (((constantSheafΓAdj J AddCommGrpCat.{max u v}).homEquiv _ G).symm _) =
        (constantSheafΓAdj J AddCommGrpCat.{max u v}).homEquiv _ G
          (((constantSheafΓAdj J AddCommGrpCat.{max u v}).homEquiv _ F).symm _ ≫ f)
      rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
      ext ⟨n⟩
      exact (map_zsmul ((Sheaf.Γ J AddCommGrpCat.{max u v}).map f).hom n x).symm)

/-- Natural isomorphism commuting right derived functors of `linearCoyonedaConstZ J` with the
forgetful functor to `AddCommGrpCat`. -/
private noncomputable def rightDerivedCoyonedaCompForgetIso (i : ℕ) :
    (coyonedaConstZFunctor J).rightDerived i ≅
      (linearCoyonedaConstZ J).rightDerived i ⋙
        forget₂ (ModuleCat.{max u v} ℤ) AddCommGrpCat.{max u v} :=
  (Functor.rightDerivedCompIso (linearCoyonedaConstZ J)
    (forget₂ (ModuleCat.{max u v} ℤ) AddCommGrpCat.{max u v})
    (𝟭 _) (coyonedaConstZFunctor J)
    (Functor.leftUnitor (coyonedaConstZFunctor J)).symm i).symm

/-- Canonical additive equivalence between the `i`-th right derived global sections of an abelian
sheaf `F` on `(C, J)` and `Sheaf.H F i`. -/
noncomputable def rightDerivedGlobalSectionsAddEquivH
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v})]
    (F : Sheaf J AddCommGrpCat.{max u v}) (i : ℕ) :
    ((Sheaf.Γ J AddCommGrpCat.{max u v}).rightDerived i).obj F ≃+ Sheaf.H F i :=
  let e1 := (NatIso.rightDerived (globalSectionsIsoCoyonedaConstZ J) i).app F ≪≫
    (rightDerivedCoyonedaCompForgetIso J i).app F ≪≫
    (forget₂ (ModuleCat.{max u v} ℤ) AddCommGrpCat.{max u v}).mapIso
      ((injectiveResolution F).isoRightDerivedObj (linearCoyonedaConstZ J) i)
  let hLin := (injectiveResolution F).homologyLinearCoyonedaEquiv (k := ℤ) (X := constZSheaf J) i
  e1.addCommGroupIsoToAddEquiv.trans (AddEquiv.mk' hLin.toEquiv (fun x y ↦ hLin.map_add x y))

/-- Natural isomorphism between `(Sheaf.Γ J _).rightDerived i` and `Sheaf.functorH J i`. -/
noncomputable def rightDerivedGlobalSectionsIsoFunctorH
    [HasExt.{max u v} (Sheaf J AddCommGrpCat.{max u v})] (i : ℕ) :
    (Sheaf.Γ J AddCommGrpCat.{max u v}).rightDerived i ≅ Sheaf.functorH J i :=
  NatIso.rightDerived (globalSectionsIsoCoyonedaConstZ J) i ≪≫
    rightDerivedCoyonedaCompForgetIso J i ≪≫
    Functor.isoWhiskerRight (rightDerivedLinearCoyonedaIsoExt ℤ (constZSheaf J) i)
      (forget₂ (ModuleCat.{max u v} ℤ) AddCommGrpCat.{max u v}) ≪≫
    NatIso.ofComponents
      (fun _ ↦ AddEquiv.toAddCommGrpIso
        { toFun := id, invFun := id, left_inv := fun _ ↦ rfl,
          right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl })
      (fun _ ↦ by ext; rfl)

/-- **Site hypercohomology recovery.** On `(C, J)`, the `i`-th hypercohomology of a degree-zero
single abelian sheaf `F[0]⁺` is canonically additively equivalent to `Sheaf.H F i`. -/
noncomputable def hypercohomologySingleZeroAddEquivH
    [HasDerivedCategory (Sheaf J AddCommGrpCat.{max u v})]
    [HasDerivedCategory AddCommGrpCat.{max u v}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v})]
    (F : Sheaf J AddCommGrpCat.{max u v}) (i : ℕ) :
    (hypercohomologyFunctor J AddCommGrpCat.{max u v} i).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≃+ Sheaf.H F i :=
  (((Sheaf.Γ J AddCommGrpCat.{max u v}).singleZeroCompRightDerivedPlusCohomologyIso i).app
    F).addCommGroupIsoToAddEquiv.trans (rightDerivedGlobalSectionsAddEquivH J F i)

/-- Unfolding identity for `CategoryTheory.Sheaf.hypercohomologySingleZeroAddEquivH`. -/
lemma hypercohomologySingleZeroAddEquivH_def
    [HasDerivedCategory (Sheaf J AddCommGrpCat.{max u v})]
    [HasDerivedCategory AddCommGrpCat.{max u v}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v})]
    (F : Sheaf J AddCommGrpCat.{max u v}) (i : ℕ) :
    hypercohomologySingleZeroAddEquivH J F i =
      (((Sheaf.Γ J AddCommGrpCat.{max u v}).singleZeroCompRightDerivedPlusCohomologyIso i).app
        F).addCommGroupIsoToAddEquiv.trans (rightDerivedGlobalSectionsAddEquivH J F i) := (rfl)

/-- Evaluation of `hypercohomologySingleZeroAddEquivH J F i` on an element of degree-`i`
hypercohomology of the degree-zero single sheaf `F[0]⁺`. -/
@[simp, grind =]
lemma hypercohomologySingleZeroAddEquivH_apply
    [HasDerivedCategory (Sheaf J AddCommGrpCat.{max u v})]
    [HasDerivedCategory AddCommGrpCat.{max u v}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v})]
    (F : Sheaf J AddCommGrpCat.{max u v}) (i : ℕ)
    (x : (hypercohomologyFunctor J AddCommGrpCat.{max u v} i).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) :
    hypercohomologySingleZeroAddEquivH J F i x =
      rightDerivedGlobalSectionsAddEquivH J F i
        ((((Sheaf.Γ J AddCommGrpCat.{max u v}).singleZeroCompRightDerivedPlusCohomologyIso i).app
          F).hom x) := (rfl)

/-- Functorial site hypercohomology recovery: precomposing `hypercohomologyFunctor J _ i` with
`singleFunctor _ 0` is naturally isomorphic to `Sheaf.functorH J i`. -/
noncomputable def singleZeroCompHypercohomologyIsoFunctorH
    [HasDerivedCategory (Sheaf J AddCommGrpCat.{max u v})]
    [HasDerivedCategory AddCommGrpCat.{max u v}]
    [HasExt.{max u v} (Sheaf J AddCommGrpCat.{max u v})] (i : ℕ) :
    DerivedCategory.Plus.singleFunctor _ 0 ⋙
      hypercohomologyFunctor J AddCommGrpCat.{max u v} i ≅ Sheaf.functorH J i :=
  (Sheaf.Γ J AddCommGrpCat.{max u v}).singleZeroCompRightDerivedPlusCohomologyIso i ≪≫
    rightDerivedGlobalSectionsIsoFunctorH J i

end SiteHypercohomologyRecovery

end Sheaf

namespace Functor

section SiteHyperDirectImageRecovery

variable {C D : Type*} [Category* C] [Category* D] (u : C ⥤ D)
  (A : Type*) [Category* A] [Abelian A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K]
  [HasSheafify J A] [HasSheafify K A] [EnoughInjectives (Sheaf K A)]
  [HasDerivedCategory (Sheaf J A)] [HasDerivedCategory (Sheaf K A)]

/-- **Site hyper-direct-image recovery.** Along a continuous functor `u : C ⥤ D`, evaluating
`ℝⁱf_*` (`i : ℕ`) on degree-zero single sheaves recovers `u.sheafHigherDirectImage A J K i`. -/
noncomputable def singleZeroCompSheafHyperDirectImageIso (i : ℕ) :
    DerivedCategory.Plus.singleFunctor (Sheaf K A) 0 ⋙
      u.sheafHyperDirectImage A J K i ≅ u.sheafHigherDirectImage A J K i :=
  (u.sheafPushforwardContinuous A J K).singleZeroCompRightDerivedPlusCohomologyIso i

/-- Negative-degree site hyper-direct-images vanish on degree-zero single sheaves. -/
theorem isZero_sheafHyperDirectImage_singleZero_of_neg (F : Sheaf K A) {n : ℤ} (hn : n < 0) :
    IsZero ((u.sheafHyperDirectImage A J K n).obj
      ((DerivedCategory.Plus.singleFunctor (Sheaf K A) 0).obj F)) :=
  (u.sheafPushforwardContinuous A J K).isZero_rightDerivedPlusCohomology_single_of_lt F hn

end SiteHyperDirectImageRecovery

end Functor

end CategoryTheory

namespace AddCommGrpCat

/-- Concrete abelian witness: in `AddCommGrpCat.{0}` equipped with its standard derived category,
the degree-zero hyper-derived cohomology of `𝟭 _` on `ℤ[0]⁺` is nontrivial, whereas its degree-`-1`
hyper-derived cohomology is not nontrivial. -/
theorem nontrivial_rightDerivedPlusCohomology_zero_int :
    let _ := HasDerivedCategory.standard AddCommGrpCat.{0}
    Nontrivial (((𝟭 AddCommGrpCat.{0}).rightDerivedPlusCohomology 0).obj
        ((DerivedCategory.Plus.singleFunctor AddCommGrpCat.{0} 0).obj (AddCommGrpCat.of ℤ))) ∧
      ¬ Nontrivial (((𝟭 AddCommGrpCat.{0}).rightDerivedPlusCohomology (-1)).obj
        ((DerivedCategory.Plus.singleFunctor AddCommGrpCat.{0} 0).obj (AddCommGrpCat.of ℤ))) := by
  let _ := HasDerivedCategory.standard AddCommGrpCat.{0}
  refine ⟨?_, ?_⟩
  · let e1 := ((𝟭 AddCommGrpCat.{0}).singleZeroCompRightDerivedPlusCohomologyIso 0).app
      (AddCommGrpCat.of ℤ)
    let e2 := (𝟭 AddCommGrpCat.{0}).rightDerivedZeroIsoSelf.app (AddCommGrpCat.of ℤ)
    exact @Equiv.nontrivial _ ℤ (e1 ≪≫ e2).addCommGroupIsoToAddEquiv.toEquiv inferInstance
  · have hz := (𝟭 AddCommGrpCat.{0}).isZero_rightDerivedPlusCohomology_single_of_lt
      (AddCommGrpCat.of ℤ) (p := 0) (n := -1) (by lia)
    let A₀ := ((𝟭 AddCommGrpCat.{0}).rightDerivedPlusCohomology (-1)).obj
      ((DerivedCategory.Plus.singleFunctor AddCommGrpCat.{0} 0).obj (AddCommGrpCat.of ℤ))
    have : Subsingleton A₀ :=
      ⟨fun (x y : A₀) ↦ by
        have h0 (z : A₀) : z = 0 := by
          have hid : (𝟙 A₀ : A₀ ⟶ A₀) = 0 := hz.eq_of_src _ _
          exact ConcreteCategory.congr_hom hid z
        exact (h0 x).trans (h0 y).symm⟩
    exact not_nontrivial A₀

end AddCommGrpCat
