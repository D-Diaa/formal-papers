module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.BalmerSupport
public import PaperLib.Order.UpperLower.Filtering
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.RingTheory.Int.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Homological Support, Thomason Classification, and Bökstedt's Bijection

Layer 3 support theory for schemes and tensor-triangulated categories: homological support
$\mathrm{supp}_h(P^\bullet)$ on `X : Scheme.{u}`, specialization-closed subsets
`IsSpecializationClosed`, `BalmerSpectrum.comapHomeomorph`, Thomason classification
`IsThomasonSupport` / `thomasonOrderIsoOfIsThomason`, the Balmer agreement homeomorphism
`balmerAgreementHomeomorphOfIsThomason`, topological reconstruction
`homeomorphOfTensorTriangulatedEquiv`, Bökstedt's affine bijection (`IsAffineSupport`,
`bokstedtClosedsEquivFiltering`, `bokstedtClosedsOrderIsoFilteringDual`,
`bokstedtClosedsOrderIsoPFilterDual`), and unconditional `PeriodicVectorCat ℚ` /
`PrimeSpectrum ℤ` / `Spec (.of ℤ)` witnesses.

## Main declarations

* `AlgebraicGeometry.homologicalSupport`, `AlgebraicGeometry.IsSpecializationClosed`,
  `AlgebraicGeometry.homologicalSupport_single_unit_ne_zero_specInt`,
  `AlgebraicGeometry.exists_primeSpectrumInt_spanTwo_isSpecializationClosed`,
  `AlgebraicGeometry.not_isSpecializationClosed_singleton_bot_primeSpectrumInt`.
* `CategoryTheory.BalmerSpectrum.comapHomeomorph`, `AlgebraicGeometry.IsThomasonSupport`,
  `AlgebraicGeometry.thomasonOrderIsoOfIsThomason`,
  `AlgebraicGeometry.balmerAgreementHomeomorphOfIsThomason`,
  `AlgebraicGeometry.homeomorphOfTensorTriangulatedEquiv`.
* `AlgebraicGeometry.periodicVectorSupportRat`,
  `AlgebraicGeometry.isThomasonSupport_periodicVectorCat_rat`,
  `AlgebraicGeometry.not_isThomasonSupport_const_univ_rat`.
* `AlgebraicGeometry.IsAffineSupport`, `AlgebraicGeometry.bokstedtClosedsEquivFiltering`,
  `AlgebraicGeometry.bokstedtClosedsOrderIsoFilteringDual`,
  `AlgebraicGeometry.bokstedtClosedsOrderIsoPFilterDual`,
  `AlgebraicGeometry.isAffineSupport_periodicVectorCat_rat`,
  `AlgebraicGeometry.not_isAffineSupport_const_empty_rat`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.Pretriangulated Opposite TopologicalSpace ZeroObject
open scoped AlgebraicGeometry

universe u v u₁ v₁ u₂ v₂ w

/-! ### 1. Homological Support on Schemes and Specialization-Closed Subsets -/
namespace AlgebraicGeometry
section HomologicalSupport
variable {X : Scheme.{u}}

/-- The **homological support** $\mathrm{supp}_h(P) \subseteq X$: points where some homology sheaf
of `P : CochainComplex X.Modules ℤ` has nonzero stalk. -/
def homologicalSupport (X : Scheme.{u}) (P : CochainComplex X.Modules.{u} ℤ) : Set X :=
  {x : X | ∃ n : ℤ, ¬ IsZero ((P.homology n).presheaf.stalk x)}

/-- Definitional unfolding of `AlgebraicGeometry.homologicalSupport`. -/
lemma homologicalSupport_def (X : Scheme.{u}) (P : CochainComplex X.Modules.{u} ℤ) :
    homologicalSupport X P =
      {x : X | ∃ n : ℤ, ¬ IsZero ((P.homology n).presheaf.stalk x)} := rfl

/-- Membership criterion for the homological support `homologicalSupport X P`. -/
@[simp, grind =] lemma mem_homologicalSupport_iff
    (P : CochainComplex X.Modules.{u} ℤ) (x : X) :
    x ∈ homologicalSupport X P ↔ ∃ n : ℤ, ¬ IsZero ((P.homology n).presheaf.stalk x) := Iff.rfl

private noncomputable def stalkOfModules (X : Scheme.{u}) (x : X) :
    X.Modules.{u} ⥤ AddCommGrpCat.{u} :=
  TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X ⋙
    TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x

private lemma isZero_stalk_of_isZero {M : X.Modules.{u}} (hM : IsZero M) (x : X) :
    IsZero (M.presheaf.stalk x) := AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun s₁ s₂ ↦ by
  have hz : ∀ s : M.presheaf.stalk x, s = 0 := fun s ↦ by
    obtain ⟨U, _, m, rfl⟩ := M.presheaf.exists_germ_eq s
    rw [show m = 0 from congrArg (fun φ : M ⟶ M ↦ φ.app U m) (hM.eq_of_src (𝟙 M) 0), map_zero]
  exact (hz s₁).trans (hz s₂).symm⟩

private lemma isZero_stalk_iff_of_iso {M N : X.Modules.{u}} (e : M ≅ N) (x : X) :
    IsZero (M.presheaf.stalk x) ↔ IsZero (N.presheaf.stalk x) :=
  ((stalkOfModules X x).mapIso e).isZero_iff

private lemma isZero_stalk_biprod_iff (M N : X.Modules.{u}) (x : X) :
    IsZero ((M ⊞ N).presheaf.stalk x) ↔
      IsZero (M.presheaf.stalk x) ∧ IsZero (N.presheaf.stalk x) := by
  let F := stalkOfModules X x
  refine ⟨fun h ↦ ⟨(IsZero.iff_id_eq_zero _).mpr ?_, (IsZero.iff_id_eq_zero _).mpr ?_⟩,
    fun ⟨hM, hN⟩ ↦ AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun s₁ s₂ ↦ ?_⟩⟩
  · have h' : IsZero (F.obj (M ⊞ N)) := h; change 𝟙 (F.obj M) = 0
    rw [← F.map_id, ← biprod.inl_fst (X := M) (Y := N), F.map_comp,
      h'.eq_of_src (F.map biprod.fst) 0, comp_zero]
  · have h' : IsZero (F.obj (M ⊞ N)) := h; change 𝟙 (F.obj N) = 0
    rw [← F.map_id, ← biprod.inr_snd (X := M) (Y := N), F.map_comp,
      h'.eq_of_src (F.map biprod.snd) 0, comp_zero]
  · have hs : ∀ s : (M ⊞ N).presheaf.stalk x, s = 0 := fun s ↦ by
      obtain ⟨U, hx, m, rfl⟩ := (M ⊞ N).presheaf.exists_germ_eq s
      let inlM : M ⟶ M ⊞ N := biprod.inl; let inrN : N ⟶ M ⊞ N := biprod.inr
      let fstM : M ⊞ N ⟶ M := biprod.fst; let sndN : M ⊞ N ⟶ N := biprod.snd
      have hm := congrArg (fun φ : M ⊞ N ⟶ M ⊞ N ↦ φ.app U m) (biprod.total (X := M) (Y := N))
      simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hm
      have hg : ∀ {K : X.Modules.{u}} (ι : K ⟶ M ⊞ N), IsZero (K.presheaf.stalk x) →
          ∀ t : Γ(K, U), (M ⊞ N).presheaf.germ U x hx (ι.app U t) = 0 := fun ι hK t ↦
        (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
          ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).map ι).hom t).symm.trans
          ((congrArg _ ((AddCommGrpCat.isZero_iff_subsingleton.mp hK).elim _ 0)).trans
            (map_zero _))
      rw [← hm]; change (M ⊞ N).presheaf.germ U x hx (inlM.app U (fstM.app U m) +
        inrN.app U (sndN.app U m)) = 0
      rw [map_add, hg inlM hM _, hg inrN hN _, add_zero]
    exact (hs s₁).trans (hs s₂).symm

/-- Every zero cochain complex of `𝒪_X`-modules has empty homological support. -/
theorem homologicalSupport_of_isZero {P : CochainComplex X.Modules.{u} ℤ} (hP : IsZero P) :
    homologicalSupport X P = ∅ := by
  ext x; simp only [mem_homologicalSupport_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_not]
  exact fun n ↦ isZero_stalk_of_isZero
    ((HomologicalComplex.homologyFunctor X.Modules.{u} (.up ℤ) n).map_isZero hP) x

/-- The zero complex has empty homological support. -/
@[simp, grind =] theorem homologicalSupport_zero (X : Scheme.{u}) :
    homologicalSupport X (0 : CochainComplex X.Modules.{u} ℤ) = ∅ :=
  homologicalSupport_of_isZero (isZero_zero _)

/-- Isomorphic cochain complexes have identical homological support. -/
theorem homologicalSupport_iso {P Q : CochainComplex X.Modules.{u} ℤ} (e : P ≅ Q) :
    homologicalSupport X P = homologicalSupport X Q := by
  ext x; exact exists_congr fun n ↦ not_congr <| isZero_stalk_iff_of_iso
    ((HomologicalComplex.homologyFunctor X.Modules.{u} (.up ℤ) n).mapIso e) x

/-- Shifting a cochain complex by `k : ℤ` preserves its homological support. -/
@[simp, grind =] theorem homologicalSupport_shift (P : CochainComplex X.Modules.{u} ℤ) (k : ℤ) :
    homologicalSupport X (P⟦k⟧) = homologicalSupport X P := by
  ext x; let H0 := HomologicalComplex.homologyFunctor X.Modules.{u} (.up ℤ) 0
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n + k, fun h0 ↦ hn ((isZero_stalk_iff_of_iso
      ((H0.shiftIso k n (n + k) (by lia)).app P) x).mpr h0)⟩,
    fun ⟨m, hm⟩ ↦ ⟨m - k, fun h0 ↦ hm ((isZero_stalk_iff_of_iso
      ((H0.shiftIso k (m - k) m (by lia)).app P) x).mp h0)⟩⟩

/-- The homological support of a binary biproduct of complexes is the union of their supports. -/
@[simp, grind =] theorem homologicalSupport_biprod (P Q : CochainComplex X.Modules.{u} ℤ) :
    homologicalSupport X (P ⊞ Q) = homologicalSupport X P ∪ homologicalSupport X Q := by
  ext x; simp only [mem_homologicalSupport_iff, Set.mem_union]
  have hb : ∀ n : ℤ, IsZero (((P ⊞ Q).homology n).presheaf.stalk x) ↔
      IsZero ((P.homology n).presheaf.stalk x) ∧ IsZero ((Q.homology n).presheaf.stalk x) := by
    intro n; let H := HomologicalComplex.homologyFunctor X.Modules.{u} (.up ℤ) n
    exact (isZero_stalk_iff_of_iso (⟨biprod.lift (H.map biprod.fst) (H.map biprod.snd),
      biprod.desc (H.map biprod.inl) (H.map biprod.inr),
      by rw [biprod.lift_desc, ← H.map_comp, ← H.map_comp, ← H.map_add, biprod.total, H.map_id],
      by apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [← H.map_comp, H.map_zero]⟩ :
      H.obj (P ⊞ Q) ≅ H.obj P ⊞ H.obj Q) x).trans (isZero_stalk_biprod_iff _ _ x)
  exact ⟨fun ⟨n, hn⟩ ↦ (not_and_or.mp ((hb n).not.mp hn)).imp (⟨n, ·⟩) (⟨n, ·⟩),
    fun h ↦ h.elim (fun ⟨n, hn⟩ ↦ ⟨n, fun h0 ↦ hn ((hb n).mp h0).1⟩)
      (fun ⟨n, hn⟩ ↦ ⟨n, fun h0 ↦ hn ((hb n).mp h0).2⟩)⟩

/-- On any scheme `X`, `𝒪_X[k]` has full homological support `Set.univ`. -/
@[simp, grind =] theorem homologicalSupport_single_unit (X : Scheme.{u}) (k : ℤ) :
    homologicalSupport X ((CochainComplex.singleFunctor X.Modules.{u} k).obj
      (SheafOfModules.unit X.ringCatSheaf)) = Set.univ := by
  ext x; simp only [mem_homologicalSupport_iff, Set.mem_univ, iff_true]; refine ⟨k, fun h0 ↦ ?_⟩
  let O : X.Modules.{u} := SheafOfModules.unit X.ringCatSheaf
  have hu0 := (isZero_stalk_iff_of_iso (HomologicalComplex.singleObjHomologySelfIso
    (.up ℤ) k O) x).mp h0
  obtain ⟨W, hxW, i₁, i₂, hW⟩ := TopCat.Presheaf.germ_eq O.presheaf x trivial trivial
    (1 : Γ(X, ⊤)) (0 : Γ(X, ⊤)) ((AddCommGrpCat.isZero_iff_subsingleton.mp hu0).elim _ _)
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  have h10 : (1 : Γ(X, W)) = (0 : Γ(X, W)) := by
    change (X.presheaf.map i₁.op).hom 1 = (X.presheaf.map i₁.op).hom 0 at hW
    simpa only [map_one, map_zero] using hW
  exact one_ne_zero (by
    simpa only [map_one, map_zero] using congrArg (X.presheaf.germ W x hxW).hom h10)

/-- On `Spec (.of ℤ)`, `𝒪[0]` has support `Set.univ` while `0` has support `∅`. -/
theorem homologicalSupport_single_unit_ne_zero_specInt :
    homologicalSupport (Spec (.of ℤ)) ((CochainComplex.singleFunctor (Spec (.of ℤ)).Modules 0).obj
      (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf)) ≠ homologicalSupport (Spec (.of ℤ)) 0 := by
  rw [homologicalSupport_single_unit, homologicalSupport_zero]
  exact fun h ↦ Set.notMem_empty (⊥ : PrimeSpectrum ℤ) (h ▸ Set.mem_univ _)
end HomologicalSupport

section SpecializationClosed
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- A subset `S` of `X` is **specialization-closed** if `y ∈ S` implies `closure {y} ⊆ S`. -/
def IsSpecializationClosed (S : Set X) : Prop := ∀ ⦃y : X⦄, y ∈ S → closure ({y} : Set X) ⊆ S

/-- Definitional unfolding of `AlgebraicGeometry.IsSpecializationClosed`. -/
lemma isSpecializationClosed_def (S : Set X) :
    IsSpecializationClosed S = (∀ ⦃y : X⦄, y ∈ S → closure ({y} : Set X) ⊆ S) := rfl

/-- Characterization of `IsSpecializationClosed S` via point closures. -/
@[grind =] lemma isSpecializationClosed_iff {S : Set X} :
    IsSpecializationClosed S ↔ ∀ ⦃y : X⦄, y ∈ S → closure ({y} : Set X) ⊆ S := Iff.rfl

/-- Specialization-closedness via the specialization preorder `y ⤳ z`. -/
theorem isSpecializationClosed_iff_specializes {S : Set X} :
    IsSpecializationClosed S ↔ ∀ ⦃y z : X⦄, y ∈ S → y ⤳ z → z ∈ S :=
  ⟨fun h _ _ hy hyz ↦ h hy (specializes_iff_mem_closure.mp hyz),
    fun h _ hy _ hz ↦ h hy (specializes_iff_mem_closure.mpr hz)⟩

/-- Every closed subset is specialization-closed. -/
theorem IsClosed.isSpecializationClosed {S : Set X} (hS : IsClosed S) : IsSpecializationClosed S :=
  fun _ hy ↦ hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hy)

/-- The empty subset is specialization-closed. -/
theorem isSpecializationClosed_empty : IsSpecializationClosed (∅ : Set X) :=
  IsClosed.isSpecializationClosed isClosed_empty

/-- The whole space is specialization-closed. -/
theorem isSpecializationClosed_univ : IsSpecializationClosed (Set.univ : Set X) :=
  IsClosed.isSpecializationClosed isClosed_univ

/-- Binary union of specialization-closed subsets is specialization-closed. -/
theorem IsSpecializationClosed.union {S T : Set X} (hS : IsSpecializationClosed S)
    (hT : IsSpecializationClosed T) : IsSpecializationClosed (S ∪ T) :=
  fun _ hy ↦ hy.elim (fun h ↦ (hS h).trans Set.subset_union_left)
    (fun h ↦ (hT h).trans Set.subset_union_right)

/-- Arbitrary union `⋃₀ 𝒮` of specialization-closed subsets is specialization-closed. -/
theorem IsSpecializationClosed.sUnion {𝒮 : Set (Set X)}
    (h𝒮 : ∀ S ∈ 𝒮, IsSpecializationClosed S) : IsSpecializationClosed (⋃₀ 𝒮) :=
  fun _ ⟨S, hS, hyS⟩ ↦ (h𝒮 S hS hyS).trans (Set.subset_sUnion_of_mem hS)

/-- Indexed union `⋃ i, S i` of specialization-closed subsets is specialization-closed. -/
theorem IsSpecializationClosed.iUnion {ι : Sort*} {S : ι → Set X}
    (hS : ∀ i, IsSpecializationClosed (S i)) : IsSpecializationClosed (⋃ i, S i) :=
  fun _ hy ↦ let ⟨i, hyi⟩ := Set.mem_iUnion.mp hy; (hS i hyi).trans (Set.subset_iUnion S i)

/-- Binary intersection of specialization-closed subsets is specialization-closed. -/
theorem IsSpecializationClosed.inter {S T : Set X} (hS : IsSpecializationClosed S)
    (hT : IsSpecializationClosed T) : IsSpecializationClosed (S ∩ T) :=
  fun _ ⟨hyS, hyT⟩ ↦ Set.subset_inter (hS hyS) (hT hyT)

/-- Arbitrary intersection `⋂₀ 𝒮` of specialization-closed subsets is specialization-closed. -/
theorem IsSpecializationClosed.sInter {𝒮 : Set (Set X)}
    (h𝒮 : ∀ S ∈ 𝒮, IsSpecializationClosed S) : IsSpecializationClosed (⋂₀ 𝒮) :=
  fun _ hy _ hz S hS ↦ h𝒮 S hS (hy S hS) hz

/-- Indexed intersection `⋂ i, S i` of specialization-closed subsets is specialization-closed. -/
theorem IsSpecializationClosed.iInter {ι : Sort*} {S : ι → Set X}
    (hS : ∀ i, IsSpecializationClosed (S i)) : IsSpecializationClosed (⋂ i, S i) :=
  fun _ hy _ hz ↦ Set.mem_iInter.mpr fun i ↦ hS i (Set.mem_iInter.mp hy i) hz

/-- Preimage of a specialization-closed subset along a continuous map is specialization-closed. -/
theorem IsSpecializationClosed.preimage {f : X → Y} (hf : Continuous f) {S : Set Y}
    (hS : IsSpecializationClosed S) : IsSpecializationClosed (f ⁻¹' S) :=
  isSpecializationClosed_iff_specializes.mpr fun _ _ hy hyz ↦
    isSpecializationClosed_iff_specializes.mp hS hy (hyz.map hf)

/-- Positive witness on `PrimeSpectrum ℤ`: the closed point `(2)` is specialization-closed. -/
theorem exists_primeSpectrumInt_spanTwo_isSpecializationClosed :
    ∃ p : PrimeSpectrum ℤ, p.asIdeal = Ideal.span {(2 : ℤ)} ∧
      IsSpecializationClosed ({p} : Set (PrimeSpectrum ℤ)) := by
  have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
  exact ⟨⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime (by norm_num)).mpr hp2⟩, rfl,
    IsClosed.isSpecializationClosed <| (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
      (PrincipalIdealRing.isMaximal_of_irreducible hp2.irreducible)⟩

/-- Negative witness on `PrimeSpectrum ℤ`: `{(0)}` fails specialization-closedness via `(0) ⤳ (2)`.
-/
theorem not_isSpecializationClosed_singleton_bot_primeSpectrumInt :
    ¬ IsSpecializationClosed ({(⊥ : PrimeSpectrum ℤ)} : Set (PrimeSpectrum ℤ)) := fun h ↦ by
  obtain ⟨p₂, hp₂, _⟩ := exists_primeSpectrumInt_spanTwo_isSpecializationClosed
  have heq : p₂ = ⊥ := Set.mem_singleton_iff.mp (isSpecializationClosed_iff_specializes.mp h rfl
    ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le))
  have h2 : (2 : ℤ) ∈ (⊥ : PrimeSpectrum ℤ).asIdeal := by
    rw [← heq, hp₂]; exact Ideal.subset_span rfl
  exact (by norm_num : (2 : ℤ) ≠ 0) (Ideal.mem_bot.mp h2)
end SpecializationClosed
end AlgebraicGeometry

/-! ### 2. Balmer Spectrum Homeomorphism, Thomason Classification, and Balmer Agreement -/
namespace CategoryTheory.BalmerSpectrum
section ComapHomeomorph
variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  (e : C ≌ D) [e.functor.Monoidal] [Functor.CommShift e.functor ℤ] [e.functor.IsTriangulated]
  [e.inverse.Monoidal] [Functor.CommShift e.inverse ℤ] [e.inverse.IsTriangulated]

/-- A monoidal triangulated equivalence `e : C ≌ D` induces `BalmerSpectrum D ≃ₜ BalmerSpectrum C`.
-/
def comapHomeomorph : BalmerSpectrum D ≃ₜ BalmerSpectrum C where
  toFun := comap e.functor; invFun := comap e.inverse
  left_inv Q := by ext Y; exact Q.carrier.prop_iff_of_iso (e.counitIso.app Y)
  right_inv P := by ext X; exact P.carrier.prop_iff_of_iso (e.unitIso.app X).symm
  continuous_toFun := (comap e.functor).continuous
  continuous_invFun := (comap e.inverse).continuous

/-- Definitional unfolding of `BalmerSpectrum.comapHomeomorph`. -/
lemma comapHomeomorph_def :
    (comapHomeomorph e : BalmerSpectrum D → BalmerSpectrum C) = comap e.functor := rfl

/-- Forward action of `comapHomeomorph e` on `BalmerSpectrum D`. -/
@[simp, grind =] lemma comapHomeomorph_apply (Q : BalmerSpectrum D) :
    comapHomeomorph e Q = comap e.functor Q := rfl

/-- Inverse action of `comapHomeomorph e` on `BalmerSpectrum C`. -/
@[simp, grind =] lemma comapHomeomorph_symm_apply (P : BalmerSpectrum C) :
    (comapHomeomorph e).symm P = comap e.inverse P := rfl
end ComapHomeomorph
end CategoryTheory.BalmerSpectrum

namespace AlgebraicGeometry
section ThomasonAndBalmerAgreement
variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {X : Type w} [TopologicalSpace X]

/-- A **Thomason support** `σ : C → Set X` is a Balmer support realizing every closed subset of `X`
as `σ P` and classifying radical thick tensor-ideals by their union of supports. -/
class IsThomasonSupport (σ : C → Set X) : Prop extends IsBalmerSupport σ where
  /-- Every closed subset `Z ⊆ X` is realized as `σ P` for some `P : C`. -/
  exists_support_eq_of_isClosed (Z : Set X) : IsClosed Z → ∃ P : C, σ P = Z
  /-- Every radical thick tensor-ideal `I` is determined by the union of supports of its objects. -/
  mem_of_support_subset_iUnion (I : ObjectProperty C) [I.IsRadicalTensorIdeal] (P : C) :
    σ P ⊆ (⋃ Q ∈ {Q : C | I Q}, σ Q) → I P

/-- Field-by-field characterization of `IsThomasonSupport σ`. -/
@[grind =] lemma isThomasonSupport_iff (σ : C → Set X) :
    IsThomasonSupport σ ↔ IsBalmerSupport σ ∧ (∀ Z : Set X, IsClosed Z → ∃ P : C, σ P = Z) ∧
      (∀ (I : ObjectProperty C), I.IsRadicalTensorIdeal →
        ∀ P : C, σ P ⊆ (⋃ Q ∈ {Q : C | I Q}, σ Q) → I P) :=
  ⟨fun h ↦ ⟨h.toIsBalmerSupport, h.exists_support_eq_of_isClosed,
      fun I _ P hP ↦ h.mem_of_support_subset_iUnion I P hP⟩,
    fun ⟨_, hcl, hrad⟩ ↦ ⟨hcl, fun I hI P hP ↦ hrad I hI P hP⟩⟩

namespace IsThomasonSupport
variable {σ : C → Set X}
/-- Under `IsBalmerSupport σ`, `{P : C | σ P ⊆ Y}` is a radical thick tensor-ideal. -/
theorem isRadicalTensorIdeal_support_subset (hσ : IsBalmerSupport σ) (Y : Set X) :
    ObjectProperty.IsRadicalTensorIdeal (fun P : C ↦ σ P ⊆ Y) := by
  have : IsBalmerSupport σ := hσ
  have heq : (fun P : C ↦ σ P ⊆ Y) = ⨅ x : {x : X // x ∉ Y}, IsBalmerSupport.idealAt σ x.1 := by
    ext P; rw [iInf_apply, iInf_Prop_eq]
    exact ⟨fun h ⟨x, hxY⟩ hxP ↦ hxY (h hxP), fun h x hxP ↦ by_contra fun hxY ↦ h ⟨x, hxY⟩ hxP⟩
  rw [heq]; infer_instance

/-- Under `IsBalmerSupport σ`, `⋃ Q ∈ {Q | I Q}, σ Q` is specialization-closed. -/
theorem isSpecializationClosed_biUnion_support (hσ : IsBalmerSupport σ) (I : ObjectProperty C) :
    IsSpecializationClosed (⋃ Q ∈ {Q : C | I Q}, σ Q) :=
  IsSpecializationClosed.iUnion fun Q ↦
    IsSpecializationClosed.iUnion fun _ ↦ IsClosed.isSpecializationClosed (hσ.isClosed Q)

/-- Under `IsThomasonSupport σ`, `I P ↔ σ P ⊆ ⋃ Q ∈ {Q | I Q}, σ Q` for radical thick ideals. -/
theorem mem_iff_support_subset_biUnion (hσ : IsThomasonSupport σ)
    (I : ObjectProperty C) [I.IsRadicalTensorIdeal] (P : C) :
    I P ↔ σ P ⊆ ⋃ Q ∈ {Q : C | I Q}, σ Q :=
  ⟨fun hP ↦ Set.subset_biUnion_of_mem hP, hσ.mem_of_support_subset_iUnion I P⟩

/-- Under `IsThomasonSupport σ` on a `T₀` space `X`, `toBalmerSpectrum` is injective. -/
theorem injective_toBalmerSpectrum [T0Space X] (hσ : IsThomasonSupport σ) :
    Function.Injective hσ.toIsBalmerSupport.toBalmerSpectrum := fun x y hxy ↦ by
  have hcl : ∀ Z : Set X, IsClosed Z → (x ∈ Z ↔ y ∈ Z) := fun Z hZ ↦ by
    obtain ⟨P, rfl⟩ := hσ.exists_support_eq_of_isClosed Z hZ
    have hP := congrArg (fun Q : BalmerSpectrum C ↦ Q.carrier P) hxy
    simp only [IsBalmerSupport.toBalmerSpectrum_carrier_apply] at hP
    exact not_iff_not.mp (eq_iff_iff.mp hP)
  exact Inseparable.eq (le_antisymm
    (specializes_iff_mem_closure.mpr ((hcl _ isClosed_closure).mp (subset_closure rfl)))
    (specializes_iff_mem_closure.mpr ((hcl _ isClosed_closure).mpr (subset_closure rfl))))

/-- Under `IsThomasonSupport σ` on a Noetherian sober space `X`, `toBalmerSpectrum` is surjective.
-/
theorem surjective_toBalmerSpectrum [QuasiSober X] [NoetherianSpace X]
    (hσ : IsThomasonSupport σ) : Function.Surjective hσ.toIsBalmerSupport.toBalmerSpectrum :=
  fun P ↦ by
    let Y : Set X := ⋃ Q ∈ {Q : C | P.carrier Q}, σ Q
    let 𝒮 : Set (Closeds X) := {W | ¬ ((W : Set X) ⊆ Y)}
    have h𝒮_ne : 𝒮.Nonempty := ⟨⊤, fun hsub ↦ ObjectProperty.IsPrimeThickIdeal.not_mem_unit
      P.carrier <| hσ.mem_of_support_subset_iUnion P.carrier (𝟙_ C) (hσ.unit.symm ▸ hsub)⟩
    obtain ⟨Z, hZ𝒮, hZmin⟩ := WellFounded.has_min wellFounded_lt 𝒮 h𝒮_ne
    have hZ_le : ∀ W : Closeds X, W ∈ 𝒮 → Z ≤ W := fun W hW𝒮 ↦ by
      obtain ⟨RZ, hRZ⟩ := hσ.exists_support_eq_of_isClosed (Z : Set X) Z.isClosed
      obtain ⟨RW, hRW⟩ := hσ.exists_support_eq_of_isClosed (W : Set X) W.isClosed
      have hZW : Z ⊓ W ∈ 𝒮 := fun hsub ↦
        (ObjectProperty.IsPrimeThickIdeal.mem_or_mem_of_tensor (P := P.carrier) <|
          hσ.mem_of_support_subset_iUnion P.carrier (RZ ⊗ RW)
            (by rw [hσ.tensor, hRZ, hRW]; exact hsub)).elim
          (fun h ↦ hZ𝒮 (hRZ ▸ (hσ.mem_iff_support_subset_biUnion P.carrier RZ).mp h))
          (fun h ↦ hW𝒮 (hRW ▸ (hσ.mem_iff_support_subset_biUnion P.carrier RW).mp h))
      exact (le_antisymm inf_le_left <| by_contra fun hnot ↦
        hZmin (Z ⊓ W) hZW (lt_of_le_of_ne inf_le_left fun heq ↦ hnot (by rw [heq]))) ▸ inf_le_right
    have hZ_irr : IsIrreducible (Z : Set X) :=
      ⟨by_contra fun hne ↦ hZ𝒮 ((Set.not_nonempty_iff_eq_empty.mp hne) ▸ Set.empty_subset Y),
       isPreirreducible_iff_isClosed_union_isClosed.mpr fun F₁ F₂ hF₁ hF₂ hsub ↦ by
        by_contra hnot; rw [not_or] at hnot
        have hsub' : ∀ F : Set X, IsClosed F → ¬ (Z : Set X) ⊆ F → (Z : Set X) ∩ F ⊆ Y :=
          fun F hF hZF ↦ by_contra fun h ↦ hZmin ⟨(Z : Set X) ∩ F, Z.isClosed.inter hF⟩ h <|
            lt_of_le_of_ne Set.inter_subset_left fun heq ↦
              hZF ((congrArg (fun W : Closeds X ↦ (W : Set X)) heq) ▸ Set.inter_subset_right)
        exact hZ𝒮 fun x hxZ ↦ (hsub hxZ).elim
          (fun h1 ↦ hsub' F₁ hF₁ hnot.1 ⟨hxZ, h1⟩) (fun h2 ↦ hsub' F₂ hF₂ hnot.2 ⟨hxZ, h2⟩)⟩
    obtain ⟨x, hxgen⟩ := QuasiSober.sober hZ_irr Z.isClosed
    refine ⟨x, BalmerSpectrum.ext ?_⟩; ext Q
    simp only [IsBalmerSupport.toBalmerSpectrum_carrier_apply]
    exact ⟨fun hxQ ↦ by_contra fun hPQ ↦ hxQ (hZ_le ⟨σ Q, hσ.isClosed Q⟩
        (fun hsub ↦ hPQ (hσ.mem_of_support_subset_iUnion P.carrier Q hsub)) hxgen.mem),
      fun hPQ hxQ ↦ hZ𝒮 <| (hxgen.def ▸ (hσ.isClosed Q).closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hxQ)).trans (Set.subset_biUnion_of_mem hPQ)⟩

/-- Under `IsThomasonSupport σ` on a Noetherian sober space `X`, `toBalmerSpectrum` is closed.
-/
theorem isClosedMap_toBalmerSpectrum [QuasiSober X] [NoetherianSpace X]
    (hσ : IsThomasonSupport σ) : IsClosedMap hσ.toIsBalmerSupport.toBalmerSpectrum := fun Z hZ ↦ by
  obtain ⟨P, rfl⟩ := hσ.exists_support_eq_of_isClosed Z hZ
  rw [← hσ.toIsBalmerSupport.preimage_balmerSupport P,
    Set.image_preimage_eq _ hσ.surjective_toBalmerSpectrum]; exact isClosed_balmerSupport P
end IsThomasonSupport

/-- **Thomason classification**: order isomorphism between specialization-closed subsets of `X` and
radical thick tensor-ideals of `C` under `IsThomasonSupport σ`. -/
def thomasonOrderIsoOfIsThomason {σ : C → Set X} (hσ : IsThomasonSupport σ) :
    {Y : Set X // IsSpecializationClosed Y} ≃o {I : ObjectProperty C // I.IsRadicalTensorIdeal}
    where
  toFun Y := ⟨fun P ↦ σ P ⊆ Y.1,
    IsThomasonSupport.isRadicalTensorIdeal_support_subset hσ.toIsBalmerSupport Y.1⟩
  invFun I := ⟨⋃ Q ∈ {Q : C | I.1 Q}, σ Q,
    IsThomasonSupport.isSpecializationClosed_biUnion_support hσ.toIsBalmerSupport I.1⟩
  left_inv Y := Subtype.ext <| Set.Subset.antisymm (Set.iUnion₂_subset fun _ hQ ↦ hQ) fun y hy ↦ by
    obtain ⟨P, hP⟩ := hσ.exists_support_eq_of_isClosed (closure ({y} : Set X)) isClosed_closure
    exact Set.mem_biUnion (show σ P ⊆ Y.1 from hP.symm ▸ Y.2 hy) (hP.symm ▸ subset_closure rfl)
  right_inv I := Subtype.ext <| by
    ext P; have := I.2; exact (hσ.mem_iff_support_subset_biUnion I.1 P).symm
  map_rel_iff' {Y₁ Y₂} := ⟨fun h y hy ↦ by
      obtain ⟨P, hP⟩ := hσ.exists_support_eq_of_isClosed (closure ({y} : Set X)) isClosed_closure
      exact h P (show σ P ⊆ Y₁.1 from hP.symm ▸ Y₁.2 hy) (hP.symm ▸ subset_closure rfl),
    fun h P hP ↦ hP.trans h⟩

/-- Forward action of `thomasonOrderIsoOfIsThomason hσ` on specialization-closed subsets. -/
@[simp, grind =] lemma thomasonOrderIsoOfIsThomason_apply {σ : C → Set X}
    (hσ : IsThomasonSupport σ) (Y : {Y : Set X // IsSpecializationClosed Y}) (P : C) :
    (thomasonOrderIsoOfIsThomason hσ Y).1 P ↔ σ P ⊆ Y.1 := Iff.rfl

/-- Inverse action of `thomasonOrderIsoOfIsThomason hσ` on radical thick tensor-ideals. -/
@[simp, grind =] lemma thomasonOrderIsoOfIsThomason_symm_apply {σ : C → Set X}
    (hσ : IsThomasonSupport σ) (I : {I : ObjectProperty C // I.IsRadicalTensorIdeal}) :
    ((thomasonOrderIsoOfIsThomason hσ).symm I).1 = ⋃ Q ∈ {Q : C | I.1 Q}, σ Q := rfl

/-- **Balmer Agreement Theorem**: under `IsThomasonSupport σ` on a Noetherian sober `T₀` space `X`,
`hσ.toIsBalmerSupport.toBalmerSpectrum : X → BalmerSpectrum C` is a homeomorphism. -/
noncomputable def balmerAgreementHomeomorphOfIsThomason [T0Space X] [QuasiSober X]
    [NoetherianSpace X] {σ : C → Set X} (hσ : IsThomasonSupport σ) : X ≃ₜ BalmerSpectrum C :=
  (Equiv.ofBijective hσ.toIsBalmerSupport.toBalmerSpectrum
    ⟨hσ.injective_toBalmerSpectrum, hσ.surjective_toBalmerSpectrum⟩).toHomeomorphOfIsInducing
    (Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
      ⟨hσ.toIsBalmerSupport.toBalmerSpectrum.continuous, hσ.injective_toBalmerSpectrum,
        hσ.isClosedMap_toBalmerSpectrum⟩).isInducing

/-- Evaluation of `balmerAgreementHomeomorphOfIsThomason hσ` at a point `x : X`. -/
@[simp, grind =] lemma balmerAgreementHomeomorphOfIsThomason_apply [T0Space X] [QuasiSober X]
    [NoetherianSpace X] {σ : C → Set X} (hσ : IsThomasonSupport σ) (x : X) :
    balmerAgreementHomeomorphOfIsThomason hσ x = hσ.toIsBalmerSupport.toBalmerSpectrum x := rfl

section TopologicalReconstruction
variable {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  {Y : Type*} [TopologicalSpace Y] [T0Space X] [QuasiSober X] [NoetherianSpace X]
  [T0Space Y] [QuasiSober Y] [NoetherianSpace Y] {σX : C → Set X} {σY : D → Set Y}
/-- **Balmer topological reconstruction**: a monoidal triangulated equivalence `e : C ≌ D` between
categories with Thomason supports on Noetherian sober `T₀` spaces induces `X ≃ₜ Y`. -/
noncomputable def homeomorphOfTensorTriangulatedEquiv (hσX : IsThomasonSupport σX)
    (hσY : IsThomasonSupport σY) (e : C ≌ D) [e.functor.Monoidal] [Functor.CommShift e.functor ℤ]
    [e.functor.IsTriangulated] [e.inverse.Monoidal] [Functor.CommShift e.inverse ℤ]
    [e.inverse.IsTriangulated] : X ≃ₜ Y :=
  (balmerAgreementHomeomorphOfIsThomason hσX).trans
    ((BalmerSpectrum.comapHomeomorph e).symm.trans (balmerAgreementHomeomorphOfIsThomason hσY).symm)

/-- Evaluation of `homeomorphOfTensorTriangulatedEquiv` at a point `x : X`. -/
@[simp, grind =] lemma homeomorphOfTensorTriangulatedEquiv_apply (hσX : IsThomasonSupport σX)
    (hσY : IsThomasonSupport σY) (e : C ≌ D) [e.functor.Monoidal] [Functor.CommShift e.functor ℤ]
    [e.functor.IsTriangulated] [e.inverse.Monoidal] [Functor.CommShift e.inverse ℤ]
    [e.inverse.IsTriangulated] (x : X) :
    homeomorphOfTensorTriangulatedEquiv hσX hσY e x =
      (balmerAgreementHomeomorphOfIsThomason hσY).symm
        (BalmerSpectrum.comap e.inverse (hσX.toIsBalmerSupport.toBalmerSpectrum x)) := rfl
end TopologicalReconstruction
end ThomasonAndBalmerAgreement

/-! ### 3. Concrete Thomason Support Witnesses on `PeriodicVectorCat ℚ` -/
section SupportWitnesses
/-- The canonical support on `PeriodicVectorCat ℚ` in `PrimeSpectrum ℚ`: `∅` if `IsZero P`,
`Set.univ` otherwise. -/
def periodicVectorSupportRat (P : PeriodicVectorCat ℚ) : Set (PrimeSpectrum ℚ) :=
  Set.ofPred fun _ ↦ ¬ IsZero P

/-- Definitional unfolding of `AlgebraicGeometry.periodicVectorSupportRat`. -/
lemma periodicVectorSupportRat_def (P : PeriodicVectorCat ℚ) :
    periodicVectorSupportRat P = Set.ofPred (fun _ ↦ ¬ IsZero P) := rfl

/-- `periodicVectorSupportRat` sends every zero object of `PeriodicVectorCat ℚ` to `∅`. -/
@[simp, grind =] lemma periodicVectorSupportRat_of_isZero {P : PeriodicVectorCat ℚ}
    (hP : IsZero P) : periodicVectorSupportRat P = ∅ := by
  ext _; simp [periodicVectorSupportRat, hP]

/-- `periodicVectorSupportRat` sends every nonzero object of `PeriodicVectorCat ℚ` to `Set.univ`.
-/
@[simp, grind =] lemma periodicVectorSupportRat_of_not_isZero {P : PeriodicVectorCat ℚ}
    (hP : ¬ IsZero P) : periodicVectorSupportRat P = Set.univ := by
  ext _; simp [periodicVectorSupportRat, hP]

private lemma isBalmerSupport_periodicVectorSupportRat :
    IsBalmerSupport periodicVectorSupportRat where
  isClosed P := by
    by_cases hP : IsZero P
    · exact (periodicVectorSupportRat_of_isZero hP).symm ▸ isClosed_empty
    · exact (periodicVectorSupportRat_of_not_isZero hP).symm ▸ isClosed_univ
  zero := periodicVectorSupportRat_of_isZero (isZero_zero _)
  unit := periodicVectorSupportRat_of_not_isZero (PeriodicVectorCat.not_isZero_unit ℚ)
  biprod P Q := by
    ext _; simp only [periodicVectorSupportRat, Set.mem_ofPred_eq, Set.mem_union,
      biprod_isZero_iff, not_and_or]
  shift P := by
    ext _; simp only [periodicVectorSupportRat, Set.mem_ofPred_eq]
    exact not_congr ⟨fun h ↦ ((shiftFunctor (PeriodicVectorCat ℚ) (-1 : ℤ)).map_isZero h).of_iso
        ((shiftEquiv (PeriodicVectorCat ℚ) (1 : ℤ)).unitIso.app P),
      fun h ↦ (shiftFunctor (PeriodicVectorCat ℚ) (1 : ℤ)).map_isZero h⟩
  distTriang_subset T hT p hp := by
    by_contra hnot; rw [Set.mem_union, not_or] at hnot
    exact hp (Triangle.isZero₂_of_isZero₁₃ T hT (not_not.mp hnot.1) (not_not.mp hnot.2))
  tensor P Q := by
    ext _; simp only [periodicVectorSupportRat, Set.mem_ofPred_eq, Set.mem_inter_iff,
      ObjectProperty.prop_tensor_iff_of_isPrimeThickIdeal (IsZero (C := PeriodicVectorCat ℚ)),
      not_or]

/-- Unconditional instantiation of `IsThomasonSupport` on `PeriodicVectorCat ℚ`. -/
theorem isThomasonSupport_periodicVectorCat_rat :
    IsThomasonSupport periodicVectorSupportRat where
  toIsBalmerSupport := isBalmerSupport_periodicVectorSupportRat
  exists_support_eq_of_isClosed Z _ := by
    rcases Z.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨0, periodicVectorSupportRat_of_isZero (isZero_zero _)⟩
    · exact ⟨𝟙_ (PeriodicVectorCat ℚ), by
        rw [periodicVectorSupportRat_of_not_isZero (PeriodicVectorCat.not_isZero_unit ℚ)]
        exact (Set.eq_univ_of_forall fun q ↦ Subsingleton.elim p q ▸ hp).symm⟩
  mem_of_support_subset_iUnion I _ P hsub := by
    have : I.IsThick := {}
    rcases PeriodicVectorCat.isThick_eq_isZero_or_top ℚ I with rfl | rfl
    · by_contra hnz; rw [periodicVectorSupportRat_of_not_isZero hnz] at hsub
      obtain ⟨Q, hQ0, hqQ⟩ := Set.mem_iUnion₂.mp (hsub (Set.mem_univ (⊥ : PrimeSpectrum ℚ)))
      rw [periodicVectorSupportRat_of_isZero hQ0] at hqQ; exact hqQ
    · trivial

/-- Negative witness: constant `Set.univ` on `PeriodicVectorCat ℚ` fails `IsThomasonSupport`. -/
theorem not_isThomasonSupport_const_univ_rat :
    ¬ IsThomasonSupport (fun _ : PeriodicVectorCat ℚ ↦ (Set.univ : Set (PrimeSpectrum ℚ))) :=
  fun h ↦ Set.notMem_empty (⊥ : PrimeSpectrum ℚ) (h.zero ▸ Set.mem_univ _)
end SupportWitnesses

/-! ### 4. Bökstedt's Bijection for Affine Schemes -/
section BokstedtBijection
open Triangulated (PrincipalThickSubcategory)
open Triangulated.PrincipalThickSubcategory (ofObj)
variable {R : Type*} [CommRing R]
  {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- An **affine support** `σ : C → Set (PrimeSpectrum R)` axiomatizes the homological support on
`D^{\mathrm{perf}}(\mathrm{Spec}\,R)` for an arbitrary commutative ring `R`. -/
class IsAffineSupport (σ : C → Set (PrimeSpectrum R)) : Prop where
  /-- Every support `σ P` is closed in `PrimeSpectrum R`. -/
  isClosed (P : C) : IsClosed (σ P)
  /-- Every support complement `(σ P)ᶜ` is quasi-compact in `PrimeSpectrum R`. -/
  isCompact_compl (P : C) : IsCompact (σ P)ᶜ
  /-- The monoidal unit has full support `Set.univ`. -/
  unit : σ (𝟙_ C) = Set.univ
  /-- Inclusion of principal thick subcategories matches inclusion of supports. -/
  principalThick_le_iff_subset (P Q : C) :
    ObjectProperty.principalThick Q ≤ ObjectProperty.principalThick P ↔ σ Q ⊆ σ P
  /-- Every closed subset of `PrimeSpectrum R` is an intersection of supports. -/
  closed_eq_biInter (Y : Closeds (PrimeSpectrum R)) :
    ∃ S : Set C, (Y : Set (PrimeSpectrum R)) = ⋂ P ∈ S, σ P
  /-- Support converts tensor products into intersections. -/
  tensor (P Q : C) : σ (P ⊗ Q) = σ P ∩ σ Q

/-- Field-by-field characterization of `IsAffineSupport σ`. -/
@[grind =] lemma isAffineSupport_iff (σ : C → Set (PrimeSpectrum R)) :
    IsAffineSupport σ ↔
      (∀ P : C, IsClosed (σ P)) ∧ (∀ P : C, IsCompact (σ P)ᶜ) ∧ σ (𝟙_ C) = Set.univ ∧
      (∀ P Q : C, ObjectProperty.principalThick Q ≤ ObjectProperty.principalThick P ↔ σ Q ⊆ σ P) ∧
      (∀ Y : Closeds (PrimeSpectrum R), ∃ S : Set C, (Y : Set (PrimeSpectrum R)) = ⋂ P ∈ S, σ P) ∧
      (∀ P Q : C, σ (P ⊗ Q) = σ P ∩ σ Q) :=
  ⟨fun h ↦ ⟨h.isClosed, h.isCompact_compl, h.unit, h.principalThick_le_iff_subset,
      h.closed_eq_biInter, h.tensor⟩, fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

omit [MonoidalCategory C] in
private lemma exists_eq_ofObj (A : PrincipalThickSubcategory C) : ∃ P : C, A = ofObj P :=
  let ⟨P, h⟩ := A.exists_gen; ⟨P, PrincipalThickSubcategory.ext fun _ ↦ by rw [h]; rfl⟩

namespace IsAffineSupport
variable {σ : C → Set (PrimeSpectrum R)}
/-- Two objects generating the same principal thick subcategory have equal support. -/
theorem support_eq_of_ofObj_eq (hσ : IsAffineSupport σ) {P Q : C} (h : ofObj P = ofObj Q) :
    σ P = σ Q :=
  Set.Subset.antisymm
    ((hσ.principalThick_le_iff_subset Q P).mp
      (PrincipalThickSubcategory.carrier_le_carrier_iff.mpr h.le))
    ((hσ.principalThick_le_iff_subset P Q).mp
      (PrincipalThickSubcategory.carrier_le_carrier_iff.mpr h.ge))

/-- Principal thick inclusion `ofObj Q ≤ ofObj P` holds iff `σ Q ⊆ σ P`. -/
theorem ofObj_le_ofObj_iff (hσ : IsAffineSupport σ) (P Q : C) :
    ofObj Q ≤ ofObj P ↔ σ Q ⊆ σ P := by
  rw [← PrincipalThickSubcategory.carrier_le_carrier_iff]; exact hσ.principalThick_le_iff_subset P Q

/-- The nonempty filtering subset of `PrincipalThickSubcategory C` attached to a closed set `Y`. -/
def filteringOfClosed (hσ : IsAffineSupport σ) (Y : Closeds (PrimeSpectrum R)) :
    {F : Set (PrincipalThickSubcategory C) // IsFilteringSubset F ∧ F.Nonempty} :=
  ⟨{A | ∀ P : C, A = ofObj P → (Y : Set (PrimeSpectrum R)) ⊆ σ P},
    ⟨⟨fun A B hAB hA P hBP ↦ by
        obtain ⟨Q, hAQ⟩ := exists_eq_ofObj A
        exact (hA Q hAQ).trans ((hσ.ofObj_le_ofObj_iff P Q).mp (hAQ ▸ hBP ▸ hAB)),
      fun A hA B hB ↦ by
        obtain ⟨P, hAP⟩ := exists_eq_ofObj A; obtain ⟨Q, hBQ⟩ := exists_eq_ofObj B
        refine ⟨ofObj (P ⊗ Q), fun W hW ↦ ?_, ?_, ?_⟩
        · rw [← hσ.support_eq_of_ofObj_eq hW, hσ.tensor]
          exact Set.subset_inter (hA P hAP) (hB Q hBQ)
        · change ofObj (P ⊗ Q) ≤ A; rw [hAP, hσ.ofObj_le_ofObj_iff, hσ.tensor]
          exact Set.inter_subset_left
        · change ofObj (P ⊗ Q) ≤ B; rw [hBQ, hσ.ofObj_le_ofObj_iff, hσ.tensor]
          exact Set.inter_subset_right⟩,
     ⟨ofObj (𝟙_ C), fun P hP ↦ by
        rw [← hσ.support_eq_of_ofObj_eq hP, hσ.unit]; exact Set.subset_univ _⟩⟩⟩

/-- The closed subset of `PrimeSpectrum R` attached to a filtering subset `F`. -/
def closedOfFiltering (hσ : IsAffineSupport σ)
    (F : {F : Set (PrincipalThickSubcategory C) // IsFilteringSubset F ∧ F.Nonempty}) :
    Closeds (PrimeSpectrum R) :=
  ⟨⋂ (P : C) (_ : ofObj P ∈ F.1), σ P,
    isClosed_iInter fun P ↦ isClosed_iInter fun _ ↦ hσ.isClosed P⟩

/-- Membership criterion for `ofObj P` in `hσ.filteringOfClosed Y`. -/
@[simp, grind =] lemma mem_filteringOfClosed_ofObj_iff (hσ : IsAffineSupport σ)
    (Y : Closeds (PrimeSpectrum R)) (P : C) :
    ofObj P ∈ (hσ.filteringOfClosed Y).1 ↔ (Y : Set (PrimeSpectrum R)) ⊆ σ P :=
  ⟨fun h ↦ h P rfl, fun h Q hQ ↦ by rw [← hσ.support_eq_of_ofObj_eq hQ]; exact h⟩

/-- Underlying set of `hσ.closedOfFiltering F` as an intersection of supports. -/
@[simp, grind =] lemma coe_closedOfFiltering (hσ : IsAffineSupport σ)
    (F : {F : Set (PrincipalThickSubcategory C) // IsFilteringSubset F ∧ F.Nonempty}) :
    (hσ.closedOfFiltering F : Set (PrimeSpectrum R)) = ⋂ (P : C) (_ : ofObj P ∈ F.1), σ P := rfl
end IsAffineSupport

variable {σ : C → Set (PrimeSpectrum R)}
/-- **Bökstedt's bijection**: under `IsAffineSupport σ`, closed subsets of `PrimeSpectrum R` are in
bijection with nonempty filtering subsets of `Triangulated.PrincipalThickSubcategory C`. -/
def bokstedtClosedsEquivFiltering (hσ : IsAffineSupport σ) :
    Closeds (PrimeSpectrum R) ≃
      {F : Set (PrincipalThickSubcategory C) // IsFilteringSubset F ∧ F.Nonempty} where
  toFun := hσ.filteringOfClosed; invFun := hσ.closedOfFiltering
  left_inv Y := Closeds.ext <| Set.Subset.antisymm (by
      obtain ⟨S, hS⟩ := hσ.closed_eq_biInter Y; rw [hS]
      exact Set.subset_iInter₂ fun P hPS ↦ (Set.iInter_subset _ P).trans <| Set.iInter_subset _
        ((hσ.mem_filteringOfClosed_ofObj_iff Y P).mpr (hS ▸ Set.biInter_subset_of_mem hPS)))
    (Set.subset_iInter fun P ↦ Set.subset_iInter fun hP ↦
      (hσ.mem_filteringOfClosed_ofObj_iff Y P).mp hP)
  right_inv F := Subtype.ext <| Set.ext fun A ↦ by
    obtain ⟨P, rfl⟩ := exists_eq_ofObj A
    rw [hσ.mem_filteringOfClosed_ofObj_iff, hσ.coe_closedOfFiltering]
    refine ⟨fun hsub ↦ ?_, fun hPF ↦ (Set.iInter_subset _ P).trans (Set.iInter_subset _ hPF)⟩
    classical
    have hcov : (σ P)ᶜ ⊆ ⋃ Q : {Q : C // ofObj Q ∈ F.1}, (σ Q.1)ᶜ := fun x hx ↦ by_contra fun hn ↦
      by rw [Set.mem_iUnion] at hn; push Not at hn
         exact hx (hsub (Set.mem_iInter.mpr fun Q ↦ Set.mem_iInter.mpr fun hQ ↦
           by_contra fun hxQ ↦ hn ⟨Q, hQ⟩ hxQ))
    obtain ⟨t, ht⟩ := (hσ.isCompact_compl P).elim_finite_subcover
      (fun Q : {Q : C // ofObj Q ∈ F.1} ↦ (σ Q.1)ᶜ) (fun Q ↦ (hσ.isClosed Q.1).isOpen_compl) hcov
    by_cases htn : t.Nonempty
    · obtain ⟨B, hBF, hBle⟩ := F.2.1.exists_le_finset (htn.image _) fun B hB ↦ by
        obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hB; exact Q.2
      obtain ⟨W, rfl⟩ := exists_eq_ofObj B
      exact F.2.1.mem_of_le ((hσ.ofObj_le_ofObj_iff P W).mpr fun x hxW ↦ by_contra fun hxP ↦ by
        obtain ⟨Q, hQt, hxQ⟩ := Set.mem_iUnion₂.mp (ht hxP)
        exact hxQ ((hσ.ofObj_le_ofObj_iff Q.1 W).mp
          (hBle _ (Finset.mem_image_of_mem _ hQt)) hxW)) hBF
    · rw [Finset.not_nonempty_iff_eq_empty.mp htn] at ht
      have hPu : σ P = Set.univ := Set.eq_univ_of_forall fun x ↦
        by_contra fun hx ↦ by simpa using ht hx
      obtain ⟨B, hBF⟩ := F.2.2; obtain ⟨W, rfl⟩ := exists_eq_ofObj B
      exact F.2.1.mem_of_le ((hσ.ofObj_le_ofObj_iff P W).mpr (hPu ▸ Set.subset_univ _)) hBF

/-- Forward action of `bokstedtClosedsEquivFiltering hσ` on closed subsets. -/
@[simp, grind =] lemma bokstedtClosedsEquivFiltering_apply (hσ : IsAffineSupport σ)
    (Y : Closeds (PrimeSpectrum R)) : bokstedtClosedsEquivFiltering hσ Y = hσ.filteringOfClosed Y :=
  rfl

/-- Inverse action of `bokstedtClosedsEquivFiltering hσ` on nonempty filtering subsets. -/
@[simp, grind =] lemma bokstedtClosedsEquivFiltering_symm_apply (hσ : IsAffineSupport σ)
    (F : {F : Set (PrincipalThickSubcategory C) // IsFilteringSubset F ∧ F.Nonempty}) :
    (bokstedtClosedsEquivFiltering hσ).symm F = hσ.closedOfFiltering F := rfl

/-- **Bökstedt's dual order isomorphism**: `Closeds (PrimeSpectrum R)` is order-isomorphic to the
order dual of nonempty filtering subsets of `PrincipalThickSubcategory C`. -/
def bokstedtClosedsOrderIsoFilteringDual (hσ : IsAffineSupport σ) :
    Closeds (PrimeSpectrum R) ≃o
      OrderDual {F : Set (PrincipalThickSubcategory C) // IsFilteringSubset F ∧ F.Nonempty} where
  toEquiv := (bokstedtClosedsEquivFiltering hσ).trans OrderDual.toDual
  map_rel_iff' {Y₁ Y₂} := by
    change (hσ.filteringOfClosed Y₂).1 ⊆ (hσ.filteringOfClosed Y₁).1 ↔ Y₁ ≤ Y₂
    refine ⟨fun h ↦ ?_, fun h A hA P hAP ↦ Set.Subset.trans h (hA P hAP)⟩
    have h1 := congrArg (fun Z : Closeds (PrimeSpectrum R) ↦ (Z : Set (PrimeSpectrum R)))
      ((bokstedtClosedsEquivFiltering hσ).left_inv Y₁)
    have h2 := congrArg (fun Z : Closeds (PrimeSpectrum R) ↦ (Z : Set (PrimeSpectrum R)))
      ((bokstedtClosedsEquivFiltering hσ).left_inv Y₂)
    change (Y₁ : Set (PrimeSpectrum R)) ⊆ (Y₂ : Set (PrimeSpectrum R)); rw [← h1, ← h2]
    exact Set.subset_iInter fun P ↦ Set.subset_iInter fun hP ↦
      (Set.iInter_subset _ P).trans (Set.iInter_subset _ (h hP))

/-- Forward action of `bokstedtClosedsOrderIsoFilteringDual hσ` on closed subsets. -/
@[simp, grind =] lemma bokstedtClosedsOrderIsoFilteringDual_apply (hσ : IsAffineSupport σ)
    (Y : Closeds (PrimeSpectrum R)) :
    bokstedtClosedsOrderIsoFilteringDual hσ Y = OrderDual.toDual (hσ.filteringOfClosed Y) := rfl

/-- Inverse action of `bokstedtClosedsOrderIsoFilteringDual hσ` on dual filtering subsets. -/
@[simp, grind =] lemma bokstedtClosedsOrderIsoFilteringDual_symm_apply (hσ : IsAffineSupport σ)
    (F : OrderDual {F : Set (PrincipalThickSubcategory C) // IsFilteringSubset F ∧ F.Nonempty}) :
    (bokstedtClosedsOrderIsoFilteringDual hσ).symm F =
      hσ.closedOfFiltering (OrderDual.ofDual F) := rfl

/-- **Bökstedt's `Order.PFilter` bridge**: `Closeds (PrimeSpectrum R)` is order-isomorphic to the
order dual of `Order.PFilter (Triangulated.PrincipalThickSubcategory C)`. -/
def bokstedtClosedsOrderIsoPFilterDual (hσ : IsAffineSupport σ) :
    Closeds (PrimeSpectrum R) ≃o OrderDual (Order.PFilter (PrincipalThickSubcategory C)) :=
  (bokstedtClosedsOrderIsoFilteringDual hσ).trans <| OrderIso.dual
    { toFun := fun F ↦ F.2.1.toPFilter F.2.2
      invFun := fun F ↦ ⟨(F : Set _), F.isFilteringSubset, F.nonempty⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ SetLike.coe_injective rfl
      map_rel_iff' := Iff.rfl }

/-- Unconditional instantiation of `IsAffineSupport` on `PeriodicVectorCat ℚ`. -/
theorem isAffineSupport_periodicVectorCat_rat : IsAffineSupport periodicVectorSupportRat where
  isClosed := isThomasonSupport_periodicVectorCat_rat.isClosed
  isCompact_compl P := by
    by_cases hP : IsZero P
    · rw [periodicVectorSupportRat_of_isZero hP, Set.compl_empty]; exact isCompact_univ
    · rw [periodicVectorSupportRat_of_not_isZero hP, Set.compl_univ]; exact isCompact_empty
  unit := isThomasonSupport_periodicVectorCat_rat.unit
  principalThick_le_iff_subset P Q := by
    by_cases hP : IsZero P <;> by_cases hQ : IsZero Q
    · simp [hP, hQ, ObjectProperty.principalThick_of_isZero]
    · rw [ObjectProperty.principalThick_of_isZero hP,
        periodicVectorSupportRat_of_isZero hP, periodicVectorSupportRat_of_not_isZero hQ]
      exact ⟨fun hle ↦ (hQ (hle Q (ObjectProperty.prop_principalThick_self Q))).elim,
        fun hsub ↦ (Set.notMem_empty (⊥ : PrimeSpectrum ℚ) (hsub (Set.mem_univ _))).elim⟩
    · simp [hP, hQ, ObjectProperty.principalThick_of_isZero, ObjectProperty.isZero_le_of_isThick]
    · rw [periodicVectorSupportRat_of_not_isZero hP, periodicVectorSupportRat_of_not_isZero hQ,
        (PeriodicVectorCat.isThick_eq_isZero_or_top ℚ _).resolve_left fun h ↦
          hP (h ▸ ObjectProperty.prop_principalThick_self P)]
      exact iff_of_true le_top subset_rfl
  closed_eq_biInter Y :=
    let ⟨P, hP⟩ := isThomasonSupport_periodicVectorCat_rat.exists_support_eq_of_isClosed
      (Y : Set (PrimeSpectrum ℚ)) Y.isClosed
    ⟨{P}, by rw [Set.biInter_singleton, hP]⟩
  tensor := isThomasonSupport_periodicVectorCat_rat.tensor

/-- Negative witness: constant `∅` on `PeriodicVectorCat ℚ` fails `IsAffineSupport`. -/
theorem not_isAffineSupport_const_empty_rat :
    ¬ IsAffineSupport (fun _ : PeriodicVectorCat ℚ ↦ (∅ : Set (PrimeSpectrum ℚ))) :=
  fun h ↦ Set.notMem_empty (⊥ : PrimeSpectrum ℚ) (h.unit.symm ▸ Set.mem_univ _)
end BokstedtBijection
end AlgebraicGeometry
