module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic

import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Topology.NoetherianSpace
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Compactification.ProjectiveClosure
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import PaperLib.AlgebraicGeometry.Compactification.Existence
import PaperLib.AlgebraicGeometry.ProjectiveSpace.Segre
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BlowupComposition
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.FlasqueLeray
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProjectiveCoherence

/-!
# Chow's Lemma, Thickening Dévissage, and Grothendieck's Proper Coherence Theorem

This module proves Grothendieck's coherence theorem for higher direct images along proper morphisms
completely under standard Lean axioms (without relying on `ProperFiniteness`), along with the
reusable dévissage
infrastructure needed for Snapper–Kleiman intersection theory:

1. **Chow's Lemma over an affine base** (`exists_projective_birational_of_isProper_isIntegral`):
   every integral proper scheme `X` over `Spec R` is dominated by an integral projective `R`-scheme
   `Y` via a proper `R`-morphism `g : Y ⟶ X` that is an isomorphism over a nonempty open `U₀ ⊆ X`.
2. **Support and thickening filtration** (`IsSupportedOn`, `iterUnitKer`,
   `exists_iterUnitKer_isZero_of_isSupportedOn`, `isSupportedOn_kernel_unit_of_union`):
   every coherent module supported on a closed subset `Z` of a Noetherian scheme admits a finite
   filtration whose graded pieces are pushforwards from the reduced induced subscheme `Z_red`, and
   on a reduced scheme covered by `Z₁ ⊔ Z₂ = ⊤`, the kernel of `M ⟶ (i₁)_* (i₁)^* M` is supported
   on `Z₂`.
3. **Grothendieck's Proper Coherence Theorem** (`moduleFinite_cohomology_of_isProper`,
   `isCoherent_higherDirectImage_of_isProper`, `finiteDimensional_cohomology_of_isProper`):
   for every proper morphism `f : X ⟶ Y` into a locally Noetherian scheme `Y` and every coherent
   `𝒪_X`-module `M`, all higher direct images `R^q f_* M` are coherent on `Y`.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite
open PaperLib.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

universe u

/-! ### Section 1 — Chow's Lemma over an Affine Base -/

section ChowsLemma

/-- `Proj (R[X₀, …, Xₙ] ⧸ I)` is projective over `R` via the degree-one generators `Xⱼ mod I`. -/
private lemma isProjectiveOver_proj_quotientGrading {R : Type u} [CommRing R] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    (Proj I.quotientGrading).IsProjectiveOver R := by
  let M := Fin (n + 1) → R
  let mkI : MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal :=
    Ideal.Quotient.mkₐ R I.toIdeal
  let gen : Fin (n + 1) → I.quotientGrading 1 := fun j ↦
    ⟨Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j), I.mk_X_mem_quotientGrading j⟩
  let f : M →ₗ[R] I.quotientGrading 1 :=
    { toFun := fun v ↦ ∑ j : Fin (n + 1), v j • gen j
      map_add' := fun v w ↦
        (Finset.sum_congr rfl fun j _ ↦ add_smul (v j) (w j) (gen j)).trans Finset.sum_add_distrib
      map_smul' := fun r v ↦ by
        change ∑ j : Fin (n + 1), (r * v j) • gen j = r • ∑ j : Fin (n + 1), v j • gen j
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_smul r (v j) (gen j) }
  have hgen_sub :
      Algebra.adjoin R (Set.range fun m : M ↦ (f m : MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal)) =
        ⊤ := by
    suffices h : ∀ p : MvPolynomial (Fin (n + 1)) R,
        Ideal.Quotient.mk I.toIdeal p ∈
          Algebra.adjoin R
            (Set.range fun m : M ↦ (f m : MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal)) by
      refine eq_top_iff.mpr fun q _ ↦ ?_
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact h p
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      exact Subalgebra.algebraMap_mem _ r
    | add p₁ p₂ h₁ h₂ =>
      simpa only [map_add] using add_mem h₁ h₂
    | mul_X p j hp =>
      have hXj : Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j) ∈
          Algebra.adjoin R
            (Set.range fun m : M ↦ (f m : MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal)) := by
        let v : M := Pi.single j (1 : R)
        refine Algebra.subset_adjoin ⟨v, ?_⟩
        have hsum : f v = gen j := by
          change ∑ k : Fin (n + 1), v k • gen k = gen j
          rw [Finset.sum_eq_single j]
          · simp [v]
          · intro k _ hkj; simp [v, Pi.single_eq_of_ne hkj]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        exact congrArg Subtype.val hsum
      simpa only [map_mul] using mul_mem hp hXj
  let φ := SymmetricAlgebra.gradedLift R I.quotientGrading f
  have hf_sub : ∀ i, 0 < i →
      (I.quotientGrading i : Set (MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal)) ⊆
        Algebra.adjoin R
          (Set.range fun m : M ↦ (f m : MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal)) := by
    intro _ _ x _; rw [hgen_sub]; trivial
  have hφ_irrel := HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range φ fun i hi ↦
    (hf_sub i hi).trans (SymmetricAlgebra.adjoin_range_subset_range_gradedLift R _ f)
  let emb : Proj I.quotientGrading ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) :=
    Proj.map φ hφ_irrel
  have _ : IsClosedImmersion emb := Proj.isClosedImmersion_map_gradedLift _ hf_sub
  have hemb_over : emb.IsOver (Spec (.of R)) := ⟨by
    rw [HomogeneousIdeal.over_proj_quotientGrading, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def]
    exact Proj.map_toSpecCoeff _ φ hφ_irrel fun r ↦ Subtype.ext (by
      change SymmetricAlgebra.gradedLift R I.quotientGrading f (algebraMap R _ r) = algebraMap R _ r
      rw [SymmetricAlgebra.gradedLift_apply, AlgHom.commutes])⟩
  exact ⟨⟨M, inferInstance, inferInstance, inferInstance, emb, inferInstance, hemb_over⟩⟩

/-- An affine open `U` of a scheme `X` locally of finite type over `Spec R` embeds as an open
subscheme of a projective `R`-scheme. -/
private lemma exists_projective_openImmersion_of_isAffineOpen {R : Type u} [CommRing R]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))]
    (U : X.affineOpens) :
    ∃ (P : Scheme.{u}) (_ : P.Over (Spec (.of R))),
      P.IsProjectiveOver R ∧
      ∃ (j : U.1.toScheme ⟶ P), IsOpenImmersion j ∧ j.IsOver (Spec (.of R)) := by
  let _ : U.1.toScheme.Over (Spec (.of R)) := ⟨U.1.ι ≫ (X ↘ Spec (.of R))⟩
  have hft_morph : LocallyOfFiniteType (U.2.isoSpec.inv ≫ U.1.ι ≫ (X ↘ Spec (.of R))) :=
    inferInstance
  let rHom : CommRingCat.of R ⟶ CommRingCat.of Γ(X, U.1) :=
    Spec.preimage (U.2.isoSpec.inv ≫ U.1.ι ≫ (X ↘ Spec (.of R)))
  have hrHom_spec : Spec.map rHom = U.2.isoSpec.inv ≫ U.1.ι ≫ (X ↘ Spec (.of R)) :=
    Spec.map_preimage _
  have hrHom_ft : rHom.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hrHom_spec]
    exact hft_morph
  let _ : Algebra R Γ(X, U.1) := rHom.hom.toAlgebra
  have hAlgFT : Algebra.FiniteType R Γ(X, U.1) := RingHom.finiteType_algebraMap.mp hrHom_ft
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hAlgFT
  let J := RingHom.ker π
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  let C := TauCeti.DenseCompactification.projectiveClosure J
  let P := Proj (J.homogenization 0).quotientGrading
  let j : U.1.toScheme ⟶ P :=
    U.2.isoSpec.hom ≫ Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫ C.obj.j
  have _ : IsOpenImmersion j := inferInstance
  have hj_over : j.IsOver (Spec (.of R)) := ⟨by
    change (U.2.isoSpec.hom ≫ Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫ C.obj.j) ≫
        (P ↘ Spec (.of R)) = U.1.ι ≫ (X ↘ Spec (.of R))
    have hC : C.obj.j ≫ C.obj.p =
        Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R ⧸ J))) := C.obj.obj.ι_π
    have he : CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R ⧸ J)) ≫
        e.toRingEquiv.toCommRingCatIso.hom = rHom := by
      ext1; exact e.toAlgHom.comp_algebraMap
    rw [← TauCeti.DenseCompactification.projectiveClosure_p J, Category.assoc, Category.assoc, hC,
      ← Spec.map_comp, he, hrHom_spec, Iso.hom_inv_id_assoc]⟩
  exact ⟨P, inferInstance, isProjectiveOver_proj_quotientGrading (J.homogenization 0),
    j, inferInstance, hj_over⟩

/-- Finite fiber product over `Spec R` of a nonempty finite family of projective `R`-schemes is
projective over `Spec R`, with universal property for `Spec R`-morphisms. -/
private lemma exists_projective_product_over (R : Type u) [CommRing R] :
    ∀ {m : ℕ} (P : Fin (m + 1) → Scheme.{u}) [∀ i, (P i).Over (Spec (.of R))],
      (∀ i, (P i).IsProjectiveOver R) →
      ∃ (Q : Scheme.{u}) (_ : Q.Over (Spec (.of R))),
        Q.IsProjectiveOver R ∧
        ∃ (π : ∀ i, Q ⟶ P i),
          (∀ i, (π i).IsOver (Spec (.of R))) ∧
          ∀ {T : Scheme.{u}} [T.Over (Spec (.of R))]
            (g : ∀ i, T ⟶ P i), (∀ i, (g i).IsOver (Spec (.of R))) →
            ∃ (h : T ⟶ Q), h.IsOver (Spec (.of R)) ∧ ∀ i, h ≫ π i = g i
  | 0, P, _, hP =>
    ⟨P 0, inferInstance, hP 0, fun i ↦ eqToHom (by rw [Fin.eq_zero i]),
      fun i ↦ ⟨by cases Fin.eq_zero i; simp⟩,
      fun g hg ↦ ⟨g 0, hg 0, fun i ↦ by cases Fin.eq_zero i; simp⟩⟩
  | m + 1, P, _, hP => by
    obtain ⟨Q', _, hQ', π', hπ', huniv'⟩ :=
      exists_projective_product_over R (fun i : Fin (m + 1) ↦ P i.succ) (fun i ↦ hP i.succ)
    let Q := pullback (P 0 ↘ Spec (.of R)) (Q' ↘ Spec (.of R))
    have hQ : Q.IsProjectiveOver R := Scheme.isProjectiveOver_pullback R (hP 0) hQ'
    let π : ∀ i : Fin (m + 2), Q ⟶ P i :=
      Fin.cases (pullback.fst (P 0 ↘ Spec (.of R)) (Q' ↘ Spec (.of R)))
        (fun i ↦ pullback.snd (P 0 ↘ Spec (.of R)) (Q' ↘ Spec (.of R)) ≫ π' i)
    have hπ : ∀ i, (π i).IsOver (Spec (.of R)) := by
      intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨by
          change pullback.fst _ _ ≫ (P 0 ↘ Spec (.of R)) =
            pullback.snd _ _ ≫ (Q' ↘ Spec (.of R))
          exact pullback.condition⟩
      · intro j
        exact ⟨by
          change (pullback.snd _ _ ≫ π' j) ≫ (P j.succ ↘ Spec (.of R)) =
            pullback.snd _ _ ≫ (Q' ↘ Spec (.of R))
          rw [Category.assoc, (hπ' j).comp_over]⟩
    refine ⟨Q, inferInstance, hQ, π, hπ, fun g hg ↦ ?_⟩
    obtain ⟨h', hh', hh'_fac⟩ := huniv' (fun i ↦ g i.succ) (fun i ↦ hg i.succ)
    have hcond : g 0 ≫ (P 0 ↘ Spec (.of R)) = h' ≫ (Q' ↘ Spec (.of R)) := by
      rw [(hg 0).comp_over, hh'.comp_over]
    refine ⟨pullback.lift (g 0) h' hcond, ⟨by
      change pullback.lift (g 0) h' hcond ≫ pullback.snd _ _ ≫ (Q' ↘ Spec (.of R)) = _
      rw [pullback.lift_snd_assoc, hh'.comp_over]⟩, fun i ↦ ?_⟩
    refine Fin.cases ?_ ?_ i
    · exact pullback.lift_fst _ _ _
    · intro j
      change pullback.lift (g 0) h' hcond ≫ pullback.snd _ _ ≫ π' j = g j.succ
      rw [pullback.lift_snd_assoc, hh'_fac j]

/-- Lift a morphism into an open subscheme `U ⊆ X` whenever its topological range lies in `U`. -/
private noncomputable def liftToOpens {X W : Scheme.{u}} (U : X.Opens) (α : W ⟶ X)
    (hα : Set.range α ⊆ (U : Set X)) : W ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι α (by rwa [Scheme.Opens.range_ι])

private lemma liftToOpens_ι {X W : Scheme.{u}} (U : X.Opens) (α : W ⟶ X)
    (hα : Set.range α ⊆ (U : Set X)) : liftToOpens U α hα ≫ U.ι = α :=
  IsOpenImmersion.lift_fac U.ι α (by rwa [Scheme.Opens.range_ι])

/-- **Chow's Lemma over an affine base**: every integral proper scheme `X` over `Spec R` is
dominated by an integral projective `R`-scheme `Y` via a proper `R`-morphism `g : Y ⟶ X` that is
an isomorphism over a nonempty open subset `U₀ ⊆ X`. -/
theorem exists_projective_birational_of_isProper_isIntegral (R : Type u) [CommRing R]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [IsIntegral X] [IsProper (X ↘ Spec (.of R))] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of R))),
      IsIntegral Y ∧ Y.IsProjectiveOver R ∧
      ∃ (g : Y ⟶ X), IsProper g ∧ g.IsOver (Spec (.of R)) ∧
        ∃ (U₀ : X.Opens), (U₀ : Set X).Nonempty ∧ IsIso (g ∣_ U₀) := by
  classical
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  -- Step 1: finite cover of `X` by nonempty affine opens `U : Fin (m + 1) → X.affineOpens`.
  have hcov_all : (Set.univ : Set X) ⊆ ⋃ U : X.affineOpens, (U.1 : Set X) := by
    intro x _
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hxV⟩
  obtain ⟨S₀, hS₀⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens ↦ (U.1 : Set X)) (fun U ↦ U.1.isOpen) hcov_all
  let S : Finset X.affineOpens := S₀.filter fun U ↦ (U.1 : Set X).Nonempty
  have hS_cov : ∀ x : X, ∃ U ∈ S, x ∈ U.1 := fun x ↦ by
    obtain ⟨U, hUS, hxU⟩ := Set.mem_iUnion₂.mp (hS₀ (Set.mem_univ x))
    exact ⟨U, Finset.mem_filter.mpr ⟨hUS, ⟨x, hxU⟩⟩, hxU⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨U, hU, _⟩ := hS_cov (genericPoint X)
    exact ⟨U, hU⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hS_ne)
  let eS : Fin (m + 1) ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hm])).symm
  let U : Fin (m + 1) → X.affineOpens := fun i ↦ (eS i).1
  have hU_ne : ∀ i, ((U i).1 : Set X).Nonempty := fun i ↦ (Finset.mem_filter.mp (eS i).2).2
  have hU_cov : ⨆ i, (U i).1 = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨V, hVS, hxV⟩ := hS_cov x
    refine Opens.mem_iSup.mpr ⟨eS.symm ⟨V, hVS⟩, ?_⟩
    simpa [U] using hxV
  -- Step 2: embed each `U i` openly into a projective `R`-scheme `P i`, and take `P = ∏ P i`.
  have hPi_ex (i : Fin (m + 1)) := exists_projective_openImmersion_of_isAffineOpen (R := R) (U i)
  choose P hPover hPproj j hjOpen hjOver using hPi_ex
  obtain ⟨Q, hQover, hQproj, π, hπOver, huniv⟩ := exists_projective_product_over R P hPproj
  -- Step 3: pick a nonempty affine open `U₀ ⊆ ⋂ i, U i` containing `genericPoint X`.
  let W₀ : X.Opens := ⟨⋂ i, ((U i).1 : Set X), isOpen_iInter_of_finite fun i ↦ (U i).1.isOpen⟩
  have hηW₀ : genericPoint X ∈ W₀ := by
    refine Set.mem_iInter.mpr fun i ↦ ?_
    have hdense : Dense ({genericPoint X} : Set X) :=
      dense_iff_closure_eq.mpr (genericPoint_spec X)
    obtain ⟨x, hxU, hxeq⟩ := (dense_iff_inter_open.mp hdense) (U i).1 (U i).1.isOpen (hU_ne i)
    rwa [show x = genericPoint X from Set.mem_singleton_iff.mp hxeq] at hxU
  obtain ⟨_, ⟨U₀', hU₀_aff, rfl⟩, hηU₀, hU₀_sub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hηW₀ W₀.isOpen
  let U₀ : X.Opens := U₀'
  have hU₀_ne : (U₀ : Set X).Nonempty := ⟨genericPoint X, hηU₀⟩
  have hU₀_le : ∀ i, U₀ ≤ (U i).1 := fun i x hx ↦ Set.mem_iInter.mp (hU₀_sub hx) i
  have _ : IsAffine U₀.toScheme := hU₀_aff
  have _ : IsIntegral U₀.toScheme := by
    have _ : Nonempty U₀.toScheme := ⟨⟨genericPoint X, hηU₀⟩⟩
    exact isIntegral_of_isOpenImmersion U₀.ι
  let _ : U₀.toScheme.Over (Spec (.of R)) := ⟨U₀.ι ≫ (X ↘ Spec (.of R))⟩
  let gComp : ∀ i, U₀.toScheme ⟶ P i := fun i ↦ X.homOfLE (hU₀_le i) ≫ j i
  have hgCompOver : ∀ i, (gComp i).IsOver (Spec (.of R)) := fun i ↦ ⟨by
    change (X.homOfLE (hU₀_le i) ≫ j i) ≫ (P i ↘ Spec (.of R)) = U₀.ι ≫ (X ↘ Spec (.of R))
    rw [Category.assoc, (hjOver i).comp_over]
    change X.homOfLE (hU₀_le i) ≫ (U i).1.ι ≫ (X ↘ Spec (.of R)) = _
    rw [Scheme.homOfLE_ι_assoc]⟩
  obtain ⟨g₀, hg₀Over, hg₀Fac⟩ := huniv gComp hgCompOver
  -- Step 4: take scheme-theoretic image `Y` of `h = (U₀.ι, g₀) : U₀ ⟶ X ×_{Spec R} Q`.
  let XQ := pullback (X ↘ Spec (.of R)) (Q ↘ Spec (.of R))
  let _ : XQ.Over (Spec (.of R)) := ⟨pullback.fst _ _ ≫ (X ↘ Spec (.of R))⟩
  let h : U₀.toScheme ⟶ XQ := pullback.lift U₀.ι g₀ hg₀Over.comp_over.symm
  have _ : IsProper (Q ↘ Spec (.of R)) := inferInstance
  have _ : IsSeparated (Q ↘ Spec (.of R)) := inferInstance
  have _ : IsSeparated (X ↘ Spec (.of R)) := inferInstance
  have _ : IsSeparated (pullback.fst (X ↘ Spec (.of R)) (Q ↘ Spec (.of R))) := inferInstance
  have _ : IsSeparated (XQ ↘ Spec (.of R)) :=
    inferInstanceAs (IsSeparated (pullback.fst (X ↘ Spec (.of R)) (Q ↘ Spec (.of R)) ≫
      (X ↘ Spec (.of R))))
  have _ : QuasiSeparatedSpace XQ := quasiSeparatedSpace_of_quasiSeparated (XQ ↘ Spec (.of R))
  have _ : QuasiCompact h := inferInstance
  let Y := h.image
  let ι : Y ⟶ XQ := h.imageι
  let γ : U₀.toScheme ⟶ Y := h.toImage
  have _ : IsIntegral Y := isIntegral_of_isSchemeTheoreticallyDominant γ
  let g : Y ⟶ X := ι ≫ pullback.fst (X ↘ Spec (.of R)) (Q ↘ Spec (.of R))
  let q : Y ⟶ Q := ι ≫ pullback.snd (X ↘ Spec (.of R)) (Q ↘ Spec (.of R))
  let _ : Y.Over (Spec (.of R)) := ⟨q ≫ (Q ↘ Spec (.of R))⟩
  have hgOver : g.IsOver (Spec (.of R)) := ⟨by
    change (ι ≫ pullback.fst _ _) ≫ (X ↘ Spec (.of R)) = (ι ≫ pullback.snd _ _) ≫ (Q ↘ Spec (.of R))
    rw [Category.assoc, Category.assoc, pullback.condition]⟩
  have hqOver : q.IsOver (Spec (.of R)) := ⟨rfl⟩
  have _ : IsProper g := inferInstance
  have _ : IsProper (Y ↘ Spec (.of R)) := by
    have heq : (Y ↘ Spec (.of R)) = g ≫ (X ↘ Spec (.of R)) := hgOver.comp_over.symm
    rw [heq]; infer_instance
  have _ : IsProper q :=
    MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated) q (Q ↘ Spec (.of R)) ‹_› ‹_›
  have hγg : γ ≫ g = U₀.ι := by
    dsimp only [γ, g, ι]
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    exact pullback.lift_fst _ _ _
  have hγq : γ ≫ q = g₀ := by
    dsimp only [γ, q, ι]
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    exact pullback.lift_snd _ _ _
  have hdom_lift : ∀ (W : Y.Opens) (hW : Set.range γ ⊆ (W : Set Y)),
      IsDominant (liftToOpens W γ hW) := by
    intro W hW
    have _ : IsDominant γ := inferInstance
    refine ⟨dense_iff_inter_open.mpr fun O hO hOne ↦ ?_⟩
    have hO_im : IsOpen (W.ι '' O) := W.ι.isOpenEmbedding.isOpenMap O hO
    have hdense : Dense (Set.range γ) := IsDominant.denseRange (f := γ)
    obtain ⟨y, hyO, x, hxy⟩ := (dense_iff_inter_open.mp hdense)
      (W.ι '' O) hO_im (hOne.image _)
    obtain ⟨w, hwO, rfl⟩ := hyO
    have hfac : liftToOpens W γ hW ≫ W.ι = γ := liftToOpens_ι W γ hW
    have heq : W.ι (liftToOpens W γ hW x) = W.ι w := by
      rw [← Scheme.Hom.comp_apply, hfac, hxy]
    exact ⟨w, hwO, ⟨x, W.ι.isOpenEmbedding.injective heq⟩⟩
  -- Step 5: `g ∣_ U₀` is an isomorphism (with inverse `γ' : U₀ ⟶ g ⁻¹ᵁ U₀`).
  have hγ_range : Set.range γ ⊆ (g ⁻¹ᵁ U₀ : Set Y) := by
    rintro _ ⟨x, rfl⟩
    change g (γ x) ∈ U₀
    rw [← Scheme.Hom.comp_apply, hγg]
    exact x.2
  let γ' : U₀.toScheme ⟶ (g ⁻¹ᵁ U₀).toScheme := liftToOpens (g ⁻¹ᵁ U₀) γ hγ_range
  have hγ'_fac : γ' ≫ (g ∣_ U₀) = 𝟙 U₀.toScheme := by
    rw [← cancel_mono U₀.ι, Category.id_comp, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, liftToOpens_ι, hγg]
  have hγ'_closed : IsClosedImmersion γ' := by
    have _ : IsSeparated (g ∣_ U₀) := inferInstance
    have _ : IsProper γ' := by
      have _ : IsProper (γ' ≫ (g ∣_ U₀)) := by rw [hγ'_fac]; infer_instance
      exact MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated) γ' (g ∣_ U₀) ‹_› ‹_›
    have _ : Mono γ' := mono_of_mono_fac hγ'_fac
    rw [IsClosedImmersion.iff_isProper_and_mono]
    exact ⟨‹_›, ‹_›⟩
  have _ : IsDominant γ' := hdom_lift (g ⁻¹ᵁ U₀) hγ_range
  have _ : Surjective γ' :=
    surjective_of_isDominant_of_isClosed_range γ' γ'.isClosedEmbedding.isClosed_range
  have _ : IsReduced (g ⁻¹ᵁ U₀).toScheme := isReduced_of_isOpenImmersion (g ⁻¹ᵁ U₀).ι
  have _ : IsIso γ' := isIso_of_isClosedImmersion_of_surjective γ'
  have hgU₀_iso : IsIso (g ∣_ U₀) := by
    have hinv : (g ∣_ U₀) = inv γ' := by rw [← cancel_epi γ', hγ'_fac, IsIso.hom_inv_id]
    rw [hinv]; infer_instance
  -- Step 6: `q : Y ⟶ Q` is a monomorphism, hence a closed immersion, so `Y` is projective!
  let V : Fin (m + 1) → Q.Opens := fun i ↦ π i ⁻¹ᵁ (j i).opensRange
  have h_on_Ui (i : Fin (m + 1)) :
      (g ⁻¹ᵁ (U i).1).ι ≫ q ≫ π i = (g ∣_ (U i).1) ≫ j i := by
    have hγi_range : Set.range γ ⊆ (g ⁻¹ᵁ (U i).1 : Set Y) :=
      hγ_range.trans fun y hy ↦ hU₀_le i hy
    let γi : U₀.toScheme ⟶ (g ⁻¹ᵁ (U i).1).toScheme := liftToOpens (g ⁻¹ᵁ (U i).1) γ hγi_range
    have _ : IsReduced (g ⁻¹ᵁ (U i).1).toScheme :=
      isReduced_of_isOpenImmersion (g ⁻¹ᵁ (U i).1).ι
    have _ : IsDominant γi := hdom_lift (g ⁻¹ᵁ (U i).1) hγi_range
    have _ : IsProper (P i ↘ Spec (.of R)) := inferInstance
    have _ : IsSeparated (P i ↘ Spec (.of R)) := inferInstance
    refine ext_of_isDominant_of_isSeparated (P i ↘ Spec (.of R)) ?_ γi ?_
    · rw [Category.assoc, Category.assoc, (hπOver i).comp_over, hqOver.comp_over,
        Category.assoc, (hjOver i).comp_over]
      change (g ⁻¹ᵁ (U i).1).ι ≫ (Y ↘ Spec (.of R)) =
        (g ∣_ (U i).1) ≫ (U i).1.ι ≫ (X ↘ Spec (.of R))
      rw [morphismRestrict_ι_assoc, hgOver.comp_over]
    · rw [← Category.assoc, liftToOpens_ι, ← Category.assoc, hγq, hg₀Fac i]
      dsimp only [gComp]
      rw [← Category.assoc]
      congr 1
      rw [← cancel_mono (U i).1.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        liftToOpens_ι, hγg, Scheme.homOfLE_ι]
  have hq_cov : ⨆ i, q ⁻¹ᵁ V i = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    have hgy : g y ∈ ⨆ i, (U i).1 := by rw [hU_cov]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hgy
    refine Opens.mem_iSup.mpr ⟨i, ?_⟩
    change π i (q y) ∈ (j i).opensRange
    have h1 := congrArg (fun φ : (g ⁻¹ᵁ (U i).1).toScheme ⟶ P i ↦ φ ⟨y, hi⟩) (h_on_Ui i)
    exact ⟨(g ∣_ (U i).1) ⟨y, hi⟩, h1.symm⟩
  have h_on_Vi (i : Fin (m + 1)) :
      ∃ ψ : (V i).toScheme ⟶ X, (q ⁻¹ᵁ V i).ι ≫ g = (q ∣_ V i) ≫ ψ := by
    have hrange : Set.range ((V i).ι ≫ π i) ⊆ Set.range (j i) := by
      rintro _ ⟨z, rfl⟩; exact z.2
    let ψ : (V i).toScheme ⟶ X := IsOpenImmersion.lift (j i) ((V i).ι ≫ π i) hrange ≫ (U i).1.ι
    refine ⟨ψ, ?_⟩
    have hγVi_range : Set.range γ ⊆ (q ⁻¹ᵁ V i : Set Y) := by
      rintro _ ⟨x, rfl⟩
      change π i (q (γ x)) ∈ (j i).opensRange
      have hcomp : π i (q (γ x)) = j i (X.homOfLE (hU₀_le i) x) := by
        rw [← Scheme.Hom.comp_apply (f := γ) (g := q), hγq,
          ← Scheme.Hom.comp_apply (f := g₀) (g := π i), hg₀Fac i]
        rfl
      exact ⟨X.homOfLE (hU₀_le i) x, hcomp.symm⟩
    let γVi : U₀.toScheme ⟶ (q ⁻¹ᵁ V i).toScheme := liftToOpens (q ⁻¹ᵁ V i) γ hγVi_range
    have _ : IsReduced (q ⁻¹ᵁ V i).toScheme := isReduced_of_isOpenImmersion (q ⁻¹ᵁ V i).ι
    have _ : IsDominant γVi := hdom_lift (q ⁻¹ᵁ V i) hγVi_range
    refine ext_of_isDominant_of_isSeparated (X ↘ Spec (.of R)) ?_ γVi ?_
    · rw [Category.assoc, hgOver.comp_over]
      have hψOver : ψ ≫ (X ↘ Spec (.of R)) = (V i).ι ≫ (Q ↘ Spec (.of R)) := by
        dsimp only [ψ]
        calc (IsOpenImmersion.lift (j i) ((V i).ι ≫ π i) hrange ≫ (U i).1.ι) ≫
              (X ↘ Spec (.of R))
            = IsOpenImmersion.lift (j i) ((V i).ι ≫ π i) hrange ≫
              ((U i).1.toScheme ↘ Spec (.of R)) := by rw [Category.assoc]; rfl
          _ = IsOpenImmersion.lift (j i) ((V i).ι ≫ π i) hrange ≫
              (j i ≫ (P i ↘ Spec (.of R))) := by rw [(hjOver i).comp_over]
          _ = ((V i).ι ≫ π i) ≫ (P i ↘ Spec (.of R)) := by
              rw [← Category.assoc, IsOpenImmersion.lift_fac]
          _ = (V i).ι ≫ (Q ↘ Spec (.of R)) := by rw [Category.assoc, (hπOver i).comp_over]
      rw [Category.assoc, hψOver, morphismRestrict_ι_assoc, hqOver.comp_over]
    · rw [← Category.assoc, liftToOpens_ι, hγg]
      have hlift_eq : γVi ≫ (q ∣_ V i) ≫ IsOpenImmersion.lift (j i) ((V i).ι ≫ π i) hrange =
          X.homOfLE (hU₀_le i) := by
        rw [← cancel_mono (j i)]
        calc (γVi ≫ (q ∣_ V i) ≫ IsOpenImmersion.lift (j i) ((V i).ι ≫ π i) hrange) ≫ j i
            = (γVi ≫ (q ∣_ V i)) ≫
              (IsOpenImmersion.lift (j i) ((V i).ι ≫ π i) hrange ≫ j i) := by
                simp only [Category.assoc]
          _ = (γVi ≫ (q ∣_ V i)) ≫ ((V i).ι ≫ π i) := by rw [IsOpenImmersion.lift_fac]
          _ = (γVi ≫ ((q ∣_ V i) ≫ (V i).ι)) ≫ π i := by simp only [Category.assoc]
          _ = (γVi ≫ (q ⁻¹ᵁ V i).ι) ≫ (q ≫ π i) := by
                rw [morphismRestrict_ι]; simp only [Category.assoc]
          _ = (γ ≫ q) ≫ π i := by rw [liftToOpens_ι]; simp only [Category.assoc]
          _ = g₀ ≫ π i := by rw [hγq]
          _ = X.homOfLE (hU₀_le i) ≫ j i := hg₀Fac i
      dsimp only [ψ]
      calc U₀.ι
          = X.homOfLE (hU₀_le i) ≫ (U i).1.ι := by rw [Scheme.homOfLE_ι]
        _ = (γVi ≫ (q ∣_ V i) ≫ IsOpenImmersion.lift (j i) ((V i).ι ≫ π i) hrange) ≫
              (U i).1.ι := by rw [hlift_eq]
        _ = _ := by simp only [Category.assoc]
  have hq_mono : Mono q := by
    refine ⟨fun {T} a b hab ↦ ?_⟩
    rw [← cancel_mono ι]
    refine pullback.hom_ext ?_ hab
    refine Scheme.hom_ext_of_forall _ _ fun t ↦ ?_
    have ht : a t ∈ ⨆ i, q ⁻¹ᵁ V i := by rw [hq_cov]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ht
    let W : T.Opens := (a ≫ q) ⁻¹ᵁ V i
    have htW : t ∈ W := hi
    obtain ⟨ψ, hψ⟩ := h_on_Vi i
    refine ⟨W, htW, ?_⟩
    have ha_range : Set.range (W.ι ≫ a) ⊆ (q ⁻¹ᵁ V i : Set Y) := by
      rintro _ ⟨z, rfl⟩; exact z.2
    have hb_range : Set.range (W.ι ≫ b) ⊆ (q ⁻¹ᵁ V i : Set Y) := by
      rintro _ ⟨z, rfl⟩
      change q (b z.1) ∈ V i
      rw [← Scheme.Hom.comp_apply, ← hab]
      exact z.2
    let a' : W.toScheme ⟶ (q ⁻¹ᵁ V i).toScheme := liftToOpens (q ⁻¹ᵁ V i) (W.ι ≫ a) ha_range
    let b' : W.toScheme ⟶ (q ⁻¹ᵁ V i).toScheme := liftToOpens (q ⁻¹ᵁ V i) (W.ι ≫ b) hb_range
    have ha'_fac : a' ≫ (q ⁻¹ᵁ V i).ι = W.ι ≫ a := liftToOpens_ι _ _ _
    have hb'_fac : b' ≫ (q ⁻¹ᵁ V i).ι = W.ι ≫ b := liftToOpens_ι _ _ _
    have ha'q : a' ≫ (q ∣_ V i) = b' ≫ (q ∣_ V i) := by
      rw [← cancel_mono (V i).ι]
      calc (a' ≫ (q ∣_ V i)) ≫ (V i).ι
          = (a' ≫ (q ⁻¹ᵁ V i).ι) ≫ q := by
              rw [Category.assoc, morphismRestrict_ι, ← Category.assoc]
        _ = W.ι ≫ (a ≫ q) := by rw [ha'_fac, Category.assoc]
        _ = W.ι ≫ (b ≫ q) := by rw [hab]
        _ = (b' ≫ (q ⁻¹ᵁ V i).ι) ≫ q := by rw [← Category.assoc, ← hb'_fac]
        _ = (b' ≫ (q ∣_ V i)) ≫ (V i).ι := by
              rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc]
    have ha_eq : W.ι ≫ (a ≫ g) = a' ≫ ((q ∣_ V i) ≫ ψ) := by
      rw [← Category.assoc, ← ha'_fac, Category.assoc, hψ]
    have hb_eq : W.ι ≫ (b ≫ g) = b' ≫ ((q ∣_ V i) ≫ ψ) := by
      rw [← Category.assoc, ← hb'_fac, Category.assoc, hψ]
    change W.ι ≫ (a ≫ ι) ≫ pullback.fst _ _ = W.ι ≫ (b ≫ ι) ≫ pullback.fst _ _
    rw [Category.assoc (f := a), Category.assoc (f := b)]
    change W.ι ≫ (a ≫ g) = W.ι ≫ (b ≫ g)
    rw [ha_eq, hb_eq, ← Category.assoc, ha'q, Category.assoc]
  have hq_closed : IsClosedImmersion q := by
    rw [IsClosedImmersion.iff_isProper_and_mono]
    exact ⟨‹_›, hq_mono⟩
  have hYproj : Y.IsProjectiveOver R := Scheme.IsProjectiveOver.of_isClosedImmersion R q
  exact ⟨Y, inferInstance, inferInstance, hYproj, g, inferInstance, hgOver, U₀, hU₀_ne, hgU₀_iso⟩

end ChowsLemma

/-! ### Section 2 — Support, Thickening Filtration, and Reducible Splitting -/

section ThickeningDevissage

/-- An `𝒪_X`-module `M` is supported on a closed subset `Z ⊆ X` if all its stalks outside `Z`
are subsingleton. -/
def IsSupportedOn {X : Scheme.{u}} (M : X.Modules) (Z : Closeds X) : Prop :=
  ∀ x : X, x ∉ Z → Subsingleton (M.presheaf.stalk x)

theorem isSupportedOn_iff {X : Scheme.{u}} (M : X.Modules) (Z : Closeds X) :
    IsSupportedOn M Z ↔ ∀ x : X, x ∉ Z → Subsingleton (M.presheaf.stalk x) :=
  Iff.rfl

@[simp]
theorem isSupportedOn_top {X : Scheme.{u}} (M : X.Modules) : IsSupportedOn M ⊤ :=
  fun _ hx ↦ (hx trivial).elim

theorem isSupportedOn_of_le {X : Scheme.{u}} {M : X.Modules} {Z₁ Z₂ : Closeds X}
    (hM : IsSupportedOn M Z₁) (hle : Z₁ ≤ Z₂) : IsSupportedOn M Z₂ :=
  fun x hx ↦ hM x fun hx₁ ↦ hx (hle hx₁)

private lemma subsingleton_bot {Z : Scheme.{u}} (F : Z.Modules) : Subsingleton Γ(F, ⊥) := by
  have _ : Subsingleton Γ(Z, ⊥) := CommRingCat.subsingleton_of_isTerminal Z.sheaf.isTerminalOfEmpty
  have h10 : (1 : Γ(Z, ⊥)) = 0 := Subsingleton.elim 1 0
  refine Subsingleton.intro fun a b ↦ ?_
  rw [← one_smul Γ(Z, ⊥) a, ← one_smul Γ(Z, ⊥) b, h10, zero_smul, zero_smul]

theorem isSupportedOn_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) {Z : Closeds X}
    (hM : IsSupportedOn M Z) : IsSupportedOn N Z := by
  intro x hx
  have hsub : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).obj M.presheaf) :=
    hM x hx
  let ep : M.presheaf ≅ N.presheaf :=
    (TopCat.Sheaf.forget AddCommGrpCat X).mapIso
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).mapIso e)
  let eqStalk :=
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).mapIso ep).addCommGroupIsoToAddEquiv
  exact @Equiv.subsingleton _ _ eqStalk.symm.toEquiv hsub

theorem isSupportedOn_pushforward_of_isClosedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (F : Z.Modules) (W : Closeds X) (hW : Set.range i ⊆ (W : Set X)) :
    IsSupportedOn ((Scheme.Modules.pushforward i).obj F) W := by
  intro x hx
  have hx_not_range : x ∉ Set.range i := fun hr ↦ hx (hW hr)
  let U : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hxU : x ∈ U := hx_not_range
  refine Subsingleton.intro fun a b ↦ ?_
  obtain ⟨V₁, hxV₁, s₁, rfl⟩ := ((Scheme.Modules.pushforward i).obj F).presheaf.exists_germ_eq a
  obtain ⟨V₂, hxV₂, s₂, rfl⟩ := ((Scheme.Modules.pushforward i).obj F).presheaf.exists_germ_eq b
  let W₀ : X.Opens := V₁ ⊓ V₂ ⊓ U
  have hxW₀ : x ∈ W₀ := ⟨⟨hxV₁, hxV₂⟩, hxU⟩
  have hsubW₀ : Subsingleton Γ((Scheme.Modules.pushforward i).obj F, W₀) := by
    have hpreW₀ : i ⁻¹ᵁ W₀ = ⊥ := by
      ext z
      exact ⟨fun hz ↦ (hz.2 ⟨z, rfl⟩).elim, False.elim⟩
    change Subsingleton Γ(F, i ⁻¹ᵁ W₀)
    rw [hpreW₀]
    exact subsingleton_bot F
  rw [← ((Scheme.Modules.pushforward i).obj F).presheaf.germ_res_apply
      (homOfLE (inf_le_left.trans inf_le_left : W₀ ≤ V₁)) x hxW₀ s₁,
    ← ((Scheme.Modules.pushforward i).obj F).presheaf.germ_res_apply
      (homOfLE (inf_le_left.trans inf_le_right : W₀ ≤ V₂)) x hxW₀ s₂]
  congr 1
  exact Subsingleton.elim _ _

theorem isSupportedOn_pushforward_of_isSupportedOn {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] {F : Z.Modules} {W : Closeds Z} (hF : IsSupportedOn F W)
    {C : Closeds X} (hWC : i '' (W : Set Z) ⊆ (C : Set X)) :
    IsSupportedOn ((Scheme.Modules.pushforward i).obj F) C := by
  intro x hx
  by_cases hxr : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hxr
    have hzW : z ∉ W := fun hz ↦ hx (hWC ⟨z, hz, rfl⟩)
    have hsubz : Subsingleton (F.presheaf.stalk z) := hF z hzW
    refine Subsingleton.intro fun a b ↦ ?_
    obtain ⟨V₁, hxV₁, s₁, rfl⟩ := ((Scheme.Modules.pushforward i).obj F).presheaf.exists_germ_eq a
    obtain ⟨V₂, hxV₂, s₂, rfl⟩ := ((Scheme.Modules.pushforward i).obj F).presheaf.exists_germ_eq b
    have hgerm : F.presheaf.germ (i ⁻¹ᵁ V₁) z hxV₁ s₁ = F.presheaf.germ (i ⁻¹ᵁ V₂) z hxV₂ s₂ :=
      Subsingleton.elim _ _
    obtain ⟨U₀, hzU₀, hU₀1, hU₀2, heq⟩ := F.presheaf.germ_eq z hxV₁ hxV₂ s₁ s₂ hgerm
    obtain ⟨U', hU'open, hU'eq⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp U₀.isOpen
    let U : X.Opens := ⟨U', hU'open⟩ ⊓ V₁ ⊓ V₂
    have hxU : i z ∈ U := ⟨⟨by
      change z ∈ i ⁻¹' U'; rw [hU'eq]; exact hzU₀, hxV₁⟩, hxV₂⟩
    have hpre_le : i ⁻¹ᵁ U ≤ U₀ := fun w hw ↦ by
      have : w ∈ i ⁻¹' U' := hw.1.1
      rwa [hU'eq] at this
    rw [← ((Scheme.Modules.pushforward i).obj F).presheaf.germ_res_apply
        (homOfLE (inf_le_left.trans inf_le_right : U ≤ V₁)) (i z) hxU s₁,
      ← ((Scheme.Modules.pushforward i).obj F).presheaf.germ_res_apply
        (homOfLE (inf_le_right : U ≤ V₂)) (i z) hxU s₂]
    congr 1
    change F.presheaf.map (homOfLE _).op s₁ = F.presheaf.map (homOfLE _).op s₂
    have h1 := congrArg (F.presheaf.map (homOfLE hpre_le).op) heq
    change (F.presheaf.map hU₀1.op ≫ F.presheaf.map (homOfLE hpre_le).op) s₁ =
      (F.presheaf.map hU₀2.op ≫ F.presheaf.map (homOfLE hpre_le).op) s₂ at h1
    rw [← Functor.map_comp, ← Functor.map_comp] at h1
    exact h1
  · exact isSupportedOn_pushforward_of_isClosedImmersion i F
      ⟨Set.range i, i.isClosedEmbedding.isClosed_range⟩ subset_rfl x hxr

private lemma injective_app_of_mono {X : Scheme.{u}} {M N : X.Modules}
    (φ : M ⟶ N) [Mono φ] (U : X.Opens) : Function.Injective (φ.app U) := by
  have _ : Mono φ.mapPresheaf := (Scheme.Modules.toPresheaf X).map_mono φ
  have h : Mono (φ.mapPresheaf.app (op U)) :=
    (NatTrans.mono_iff_mono_app (f := φ.mapPresheaf)).mp inferInstance (op U)
  rw [Scheme.Modules.mapPresheaf_app] at h
  exact (AddCommGrpCat.mono_iff_injective (φ.app U)).mp h

private lemma isZero_of_forall_isAffineOpen_subsingleton {X : Scheme.{u}} (M : X.Modules)
    (h : ∀ U : X.Opens, IsAffineOpen U → Subsingleton Γ(M, U)) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext s
  simp only [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app, AddCommGrpCat.hom_id,
    AddCommGrpCat.hom_zero, AddMonoidHom.id_apply, AddMonoidHom.zero_apply]
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun U : { U : X.affineOpens // U.1 ≤ V } ↦ U.1.1) V (fun U ↦ homOfLE U.2) ?_ s 0 fun U ↦ ?_
  · intro x hx
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
    exact Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, hWV⟩, hxW⟩
  · rw [map_zero]
    have _ : Subsingleton Γ(M, U.1.1) := h U.1.1 U.1.2
    exact Subsingleton.elim _ _

/-- Kernel of `x ↦ 1 ⊗ x : M → S ⊗[R] M` for a surjection `R → S` lies in `(ker(R → S)) • ⊤`. -/
private lemma mem_ker_smul_top_of_one_tmul_eq_zero {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M]
    (hS : Function.Surjective (algebraMap R S)) {x : M}
    (hx : TensorProduct.mk R S M 1 x = 0) :
    x ∈ RingHom.ker (algebraMap R S) • (⊤ : Submodule R M) := by
  let I := RingHom.ker (algebraMap R S)
  let e₀ := (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hS).symm
  let ψ : S ⊗[R] M →ₗ[R] M ⧸ (I • (⊤ : Submodule R M)) :=
    (TensorProduct.quotTensorEquivQuotSMul M I).toLinearMap ∘ₗ
      e₀.toLinearEquiv.toLinearMap.rTensor M
  have hψ : ψ (TensorProduct.mk R S M 1 x) = Submodule.Quotient.mk x := by
    change (TensorProduct.quotTensorEquivQuotSMul M I) ((e₀ 1) ⊗ₜ[R] x) = _
    rw [map_one e₀]
    exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x
  have hmk : (Submodule.Quotient.mk x : M ⧸ (I • (⊤ : Submodule R M))) = 0 := by
    rw [← hψ, hx, map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mp hmk

/-- For a closed immersion `i : Z ⟶ X` and a quasi-coherent `𝒪_X`-module `M`, the adjunction unit
`M ⟶ i_* (i^* M)` is an epimorphism. -/
theorem epi_unit_app_of_isClosedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (M : X.Modules) [M.IsQuasicoherent] :
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) := by
  refine Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun U hU ↦ ?_
  have hV : IsAffineOpen (i ⁻¹ᵁ U) := hU.preimage i
  let _ : Algebra Γ(X, U) Γ(Z, i ⁻¹ᵁ U) := (i.app U).hom.toAlgebra
  have hsurj : Function.Surjective (TensorProduct.mk Γ(X, U) Γ(Z, i ⁻¹ᵁ U) Γ(M, U) 1) :=
    TensorProduct.mk_surjective Γ(X, U) Γ(M, U) Γ(Z, i ⁻¹ᵁ U) (i.app_surjective U hU)
  let e := i.pullbackSectionsEquiv M hU hV
  have hp : Function.Surjective (i.pullbackSections M U) := by
    intro y
    obtain ⟨x, hx⟩ := hsurj (e.symm y)
    refine ⟨x, e.symm.injective ?_⟩
    exact (i.pullbackSectionsEquiv_symm_pullbackSections M hU hV x).trans hx
  rwa [show ⇑(i.pullbackSections M U) = _ from funext (i.pullbackSections_apply M U)] at hp

/-- On an affine open `U`, sections in the kernel of `(unit.app M).app U` lie in `i.ker(U) • ⊤`. -/
private lemma mem_ker_ideal_smul_top_of_unit_app_eq_zero {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (M : X.Modules) [M.IsQuasicoherent] (U : X.affineOpens)
    {s : Γ(M, U.1)}
    (hs : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app U.1 s = 0) :
    s ∈ i.ker.ideal U • (⊤ : Submodule Γ(X, U.1) Γ(M, U.1)) := by
  have hV : IsAffineOpen (i ⁻¹ᵁ U.1) := U.2.preimage i
  let _ : Algebra Γ(X, U.1) Γ(Z, i ⁻¹ᵁ U.1) := (i.app U.1).hom.toAlgebra
  have htmul : TensorProduct.mk Γ(X, U.1) Γ(Z, i ⁻¹ᵁ U.1) Γ(M, U.1) 1 s = 0 := by
    change (1 : Γ(Z, i ⁻¹ᵁ U.1)) ⊗ₜ[Γ(X, U.1)] s = 0
    rw [← i.pullbackSectionsEquiv_symm_pullbackSections M U.2 hV s]
    have hps : i.pullbackSections M U.1 s = 0 := by
      rw [i.pullbackSections_apply M U.1 s]; exact hs
    exact (congrArg _ hps).trans (map_zero _)
  have hmem := mem_ker_smul_top_of_one_tmul_eq_zero (i.app_surjective U.1 U.2) htmul
  have hker : RingHom.ker (algebraMap Γ(X, U.1) Γ(Z, i ⁻¹ᵁ U.1)) = i.ker.ideal U :=
    (i.ker_apply U).symm
  rwa [hker] at hmem

/-- Iterated kernel filtration of `M` with respect to a closed immersion `i : Z ⟶ X`:
`M_0 = M`, `M_{k+1} = ker(M_k ⟶ i_* (i^* M_k))`. -/
@[expose]
noncomputable def iterUnitKer {Z X : Scheme.{u}} (i : Z ⟶ X) : X.Modules → ℕ → X.Modules
  | M, 0 => M
  | M, k + 1 =>
      kernel ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (iterUnitKer i M k))

@[simp]
theorem iterUnitKer_zero {Z X : Scheme.{u}} (i : Z ⟶ X) (M : X.Modules) :
    iterUnitKer i M 0 = M := by rfl

@[simp]
theorem iterUnitKer_succ {Z X : Scheme.{u}} (i : Z ⟶ X) (M : X.Modules) (k : ℕ) :
    iterUnitKer i M (k + 1) =
      kernel ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (iterUnitKer i M k)) := by
  rfl

/-- Canonical monomorphism `iterUnitKer i M k ⟶ M`. -/
@[expose]
noncomputable def iterUnitKerIncl {Z X : Scheme.{u}} (i : Z ⟶ X) (M : X.Modules) :
    ∀ k : ℕ, iterUnitKer i M k ⟶ M
  | 0 => 𝟙 M
  | k + 1 => kernel.ι _ ≫ iterUnitKerIncl i M k

@[simp]
theorem iterUnitKerIncl_zero {Z X : Scheme.{u}} (i : Z ⟶ X) (M : X.Modules) :
    iterUnitKerIncl i M 0 = 𝟙 M := by rfl

@[simp]
theorem iterUnitKerIncl_succ {Z X : Scheme.{u}} (i : Z ⟶ X) (M : X.Modules) (k : ℕ) :
    iterUnitKerIncl i M (k + 1) = kernel.ι _ ≫ iterUnitKerIncl i M k := by rfl

theorem mono_iterUnitKerIncl {Z X : Scheme.{u}} (i : Z ⟶ X) (M : X.Modules) :
    ∀ k : ℕ, Mono (iterUnitKerIncl i M k)
  | 0 => by dsimp only [iterUnitKer, iterUnitKerIncl]; infer_instance
  | k + 1 => by
    have _ := mono_iterUnitKerIncl i M k
    dsimp only [iterUnitKer, iterUnitKerIncl]
    exact mono_comp _ _

theorem isCoherent_iterUnitKer {Z X : Scheme.{u}} [IsLocallyNoetherian X] (i : Z ⟶ X)
    [IsClosedImmersion i] (M : X.Modules) [M.IsCoherent] :
    ∀ k : ℕ, (iterUnitKer i M k).IsCoherent
  | 0 => by dsimp only [iterUnitKer]; infer_instance
  | k + 1 => by
    have _ := isCoherent_iterUnitKer i M k
    have _ : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
    have _ : ((Scheme.Modules.pullback i).obj (iterUnitKer i M k)).IsCoherent :=
      Scheme.Modules.instIsCoherentPullbackObj i _
    have _ : ((Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pullback i).obj (iterUnitKer i M k))).IsCoherent :=
      Scheme.Modules.isCoherent_pushforward_of_isFinite i _
    have _ : ((𝟭 X.Modules).obj (iterUnitKer i M k)).IsCoherent := ‹_›
    have _ : ((Scheme.Modules.pullback i ⋙ Scheme.Modules.pushforward i).obj
        (iterUnitKer i M k)).IsCoherent := ‹_›
    exact Scheme.Modules.instIsCoherentKernel _

/-- Short exact sequence `0 ⟶ M_{k+1} ⟶ M_k ⟶ i_* (i^* M_k) ⟶ 0` for the thickening
filtration. -/
theorem shortExact_iterUnitKer {Z X : Scheme.{u}} [IsLocallyNoetherian X] (i : Z ⟶ X)
    [IsClosedImmersion i] (M : X.Modules) [M.IsCoherent] (k : ℕ) :
    (ShortComplex.mk
      (kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (iterUnitKer i M k)))
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (iterUnitKer i M k))
      (kernel.condition _)).ShortExact := by
  have _ := isCoherent_iterUnitKer i M k
  have _ : Epi ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (iterUnitKer i M k)) :=
    epi_unit_app_of_isClosedImmersion i (iterUnitKer i M k)
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance

private lemma iterUnitKerIncl_app_mem_pow_smul_top {Z X : Scheme.{u}} [IsLocallyNoetherian X]
    (i : Z ⟶ X) [IsClosedImmersion i] (M : X.Modules) [M.IsCoherent] (U : X.affineOpens) :
    ∀ (k : ℕ) (s : Γ(iterUnitKer i M k, U.1)),
      (iterUnitKerIncl i M k).app U.1 s ∈
        (i.ker.ideal U) ^ k • (⊤ : Submodule Γ(X, U.1) Γ(M, U.1))
  | 0, s => by simp
  | k + 1, s => by
    have _ := isCoherent_iterUnitKer i M k
    let η := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (iterUnitKer i M k)
    let t : Γ(iterUnitKer i M k, U.1) := (kernel.ι η).app U.1 s
    have ht0 : η.app U.1 t = 0 := by
      have hcond := congrArg (fun φ : iterUnitKer i M (k + 1) ⟶ _ ↦ φ.app U.1 s)
        (kernel.condition η)
      exact hcond
    have ht_mem : t ∈ i.ker.ideal U • (⊤ : Submodule Γ(X, U.1) Γ(iterUnitKer i M k, U.1)) :=
      mem_ker_ideal_smul_top_of_unit_app_eq_zero i (iterUnitKer i M k) U ht0
    let φ : Γ(iterUnitKer i M k, U.1) →ₗ[Γ(X, U.1)] Γ(M, U.1) :=
      { toFun := (iterUnitKerIncl i M k).app U.1
        map_add' := map_add _
        map_smul' := Scheme.Modules.Hom.app_smul (iterUnitKerIncl i M k) }
    have hmap_le : Submodule.map φ ⊤ ≤
        (i.ker.ideal U) ^ k • (⊤ : Submodule Γ(X, U.1) Γ(M, U.1)) := by
      rintro _ ⟨u, -, rfl⟩
      exact iterUnitKerIncl_app_mem_pow_smul_top i M U k u
    have hstep : φ t ∈ Submodule.map φ (i.ker.ideal U • ⊤) := Submodule.mem_map_of_mem ht_mem
    rw [Submodule.map_smul''] at hstep
    have hpow : i.ker.ideal U • Submodule.map φ ⊤ ≤ (i.ker.ideal U) ^ (k + 1) • ⊤ := by
      calc i.ker.ideal U • Submodule.map φ ⊤
          ≤ i.ker.ideal U • ((i.ker.ideal U) ^ k • ⊤) := Submodule.smul_mono le_rfl hmap_le
        _ = (i.ker.ideal U * (i.ker.ideal U) ^ k) • ⊤ := (mul_smul _ _ _).symm
        _ = (i.ker.ideal U) ^ (k + 1) • ⊤ := by rw [pow_succ']
    have hval : (iterUnitKerIncl i M (k + 1)).app U.1 s = φ t := rfl
    rw [hval]
    exact hpow hstep

/-- **Finite termination of the thickening filtration**: on a Noetherian scheme `X`, if a coherent
`𝒪_X`-module `M` is supported on a closed subset `Z : Closeds X`, then `iterUnitKer iZ M N` is zero
for some `N : ℕ`, where `iZ := (vanishingIdeal Z).subschemeι`. -/
theorem exists_iterUnitKer_isZero_of_isSupportedOn {X : Scheme.{u}} [IsLocallyNoetherian X]
    [CompactSpace X] (M : X.Modules) [M.IsCoherent] (Z : Closeds X) (hM : IsSupportedOn M Z) :
    ∃ N : ℕ, IsZero (iterUnitKer (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι M N) := by
  let iZ := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
  have hM_fin : ∀ U : X.affineOpens, Module.Finite Γ(X, U.1) Γ(M, U.1) := fun U ↦
    (Scheme.Modules.isFiniteType_iff_finite_sections M).mp inferInstance U.1 U.2
  -- For every affine open `U`, `(iZ.ker.ideal U) ^ n_U ≤ Ann(Γ(M, U))` for some `n_U`.
  have hex_pow (U : X.affineOpens) :
      ∃ n : ℕ, (iZ.ker.ideal U) ^ n ≤ Module.annihilator Γ(X, U.1) Γ(M, U.1) := by
    have _ : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
    have hU : IsAffineOpen U.1 := U.2
    have hle_rad : iZ.ker.ideal U ≤ (Module.annihilator Γ(X, U.1) Γ(M, U.1)).radical := by
      rw [Ideal.radical_eq_sInf, le_sInf_iff]
      rintro P ⟨hAnnP, hPprime⟩
      let p : PrimeSpectrum Γ(X, U.1) := ⟨P, hPprime⟩
      let x : X := hU.fromSpec p
      have hxU : x ∈ U.1 := (IsAffineOpen.range_fromSpec hU).subset ⟨p, rfl⟩
      have hxSupp : x ∈ (M.annihilator hM_fin).support := by
        rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hxU,
          Scheme.Modules.annihilator_ideal, Scheme.mem_zeroLocus_iff]
        intro f hf hmem
        have hmem' : p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen f := hmem
        rw [IsAffineOpen.fromSpec_preimage_basicOpen] at hmem'
        exact hmem' (hAnnP hf)
      have hxZ : x ∈ Z := by
        by_contra hxnot
        exact (not_nontrivial_iff_subsingleton.mpr (hM x hxnot))
          ((M.mem_support_annihilator_iff_nontrivial_stalk hM_fin).mp hxSupp)
      have hker : iZ.ker.ideal U = (Scheme.IdealSheafData.vanishingIdeal Z).ideal U := by
        rw [Scheme.IdealSheafData.ker_subschemeι]
      rw [hker, Scheme.IdealSheafData.vanishingIdeal_ideal]
      intro r hr
      exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hr p hxZ
    exact Ideal.exists_pow_le_of_le_radical_of_fg hle_rad (IsNoetherian.noetherian _)
  choose nU hnU using hex_pow
  -- Take a finite affine open cover of `X` and `N = sup nU`.
  have hcov_all : (Set.univ : Set X) ⊆ ⋃ U : X.affineOpens, (U.1 : Set X) := by
    intro x _
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hxV⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens ↦ (U.1 : Set X)) (fun U ↦ U.1.isOpen) hcov_all
  let N : ℕ := S.sup nU
  refine ⟨N, ?_⟩
  have hcovS : ⨆ U : S, U.1.1 = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨U, hUS, hxU⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨U, hUS⟩, hxU⟩
  refine (Scheme.Modules.isZero_iff_of_iSup_eq_top (fun U : S ↦ U.1.1) hcovS
    (iterUnitKer iZ M N)).mpr fun U ↦ ?_
  have hpow_le : (iZ.ker.ideal U.1) ^ N ≤ Module.annihilator Γ(X, U.1.1) Γ(M, U.1.1) :=
    (Ideal.pow_le_pow_right (Finset.le_sup U.2)).trans (hnU U.1)
  have hsmul_bot : (iZ.ker.ideal U.1) ^ N • (⊤ : Submodule Γ(X, U.1.1) Γ(M, U.1.1)) = ⊥ :=
    eq_bot_iff.mpr <| (Submodule.smul_mono_left hpow_le).trans_eq <| by
      rw [← Submodule.annihilator_top, Submodule.annihilator_smul]
  have hsub_sec : Subsingleton Γ(iterUnitKer iZ M N, U.1.1) := by
    have _ : Mono (iterUnitKerIncl iZ M N) := mono_iterUnitKerIncl iZ M N
    have hinj : Function.Injective ((iterUnitKerIncl iZ M N).app U.1.1) :=
      injective_app_of_mono (iterUnitKerIncl iZ M N) U.1.1
    refine Subsingleton.intro fun a b ↦ hinj ?_
    have ha : (iterUnitKerIncl iZ M N).app U.1.1 a = 0 := by
      have h := iterUnitKerIncl_app_mem_pow_smul_top iZ M U.1 N a
      rwa [hsmul_bot, Submodule.mem_bot] at h
    have hb : (iterUnitKerIncl iZ M N).app U.1.1 b = 0 := by
      have h := iterUnitKerIncl_app_mem_pow_smul_top iZ M U.1 N b
      rwa [hsmul_bot, Submodule.mem_bot] at h
    exact ha.trans hb.symm
  -- Quasi-coherent sheaf on an affine open `U.1` with subsingleton global sections is zero.
  have _ : (iterUnitKer iZ M N).IsCoherent := isCoherent_iterUnitKer iZ M N
  refine isZero_of_forall_isAffineOpen_subsingleton _ fun V _ ↦ ?_
  have hle : U.1.1.ι ''ᵁ V ≤ U.1.1 := by
    rintro _ ⟨y, -, rfl⟩; exact y.2
  have hsub_V : Subsingleton Γ(iterUnitKer iZ M N, U.1.1.ι ''ᵁ V) := by
    refine Subsingleton.intro fun a b ↦ ?_
    refine TopCat.Sheaf.eq_of_locally_eq'
      (⟨(iterUnitKer iZ M N).presheaf, (iterUnitKer iZ M N).isSheaf⟩ :
        TopCat.Sheaf AddCommGrpCat X)
      (fun f : { f : Γ(X, U.1.1) // X.basicOpen f ≤ U.1.1.ι ''ᵁ V } ↦ X.basicOpen f.1)
      (U.1.1.ι ''ᵁ V) (fun f ↦ homOfLE f.2) ?_ a b fun f ↦ ?_
    · intro y hy
      obtain ⟨g, hgV, hyg⟩ := IsAffineOpen.exists_basicOpen_le U.1.2 ⟨y, hy⟩ (hle hy)
      exact Opens.mem_iSup.mpr ⟨⟨g, hgV⟩, hyg⟩
    · have _ := (iterUnitKer iZ M N).isLocalizedModule_basicOpenRestrict U.1.2 f.1
      have hsub_bf : Subsingleton Γ(iterUnitKer iZ M N, X.basicOpen f.1) := by
        refine Subsingleton.intro fun u v ↦ ?_
        have h0 (w : Γ(iterUnitKer iZ M N, X.basicOpen f.1)) : w = 0 := by
          obtain ⟨⟨w₀, s⟩, hw⟩ := IsLocalizedModule.surj (.powers f.1)
            ((iterUnitKer iZ M N).basicOpenRestrict f.1) w
          have hw0 : w₀ = 0 := Subsingleton.elim _ _
          rw [hw0, map_zero] at hw
          have hinj := ((Module.End.isUnit_iff _).mp
            (IsLocalizedModule.map_units ((iterUnitKer iZ M N).basicOpenRestrict f.1) s)).1
          exact hinj (by simpa [Submonoid.smul_def] using hw)
        exact (h0 u).trans (h0 v).symm
      exact Subsingleton.elim _ _
  exact ((iterUnitKer iZ M N).restrictAppIso U.1.1.ι V).addCommGroupIsoToAddEquiv
    |>.toEquiv.subsingleton

/-- **Reducible splitting**: on a reduced scheme `Y` covered by closed subsets `Z₁ ⊔ Z₂ = ⊤`,
for any quasi-coherent `M : Y.Modules`, the kernel of the adjunction unit
`M ⟶ (i₁)_* (i₁)^* M` (where `i₁ := (vanishingIdeal Z₁).subschemeι`) is supported on `Z₂`. -/
theorem isSupportedOn_kernel_unit_of_union {Y : Scheme.{u}} [IsReduced Y]
    {Z₁ Z₂ : Closeds Y} (hZ : Z₁ ⊔ Z₂ = ⊤) (M : Y.Modules) [M.IsQuasicoherent] :
    IsSupportedOn
      (kernel ((Scheme.Modules.pullbackPushforwardAdjunction
        (Scheme.IdealSheafData.vanishingIdeal Z₁).subschemeι).unit.app M)) Z₂ := by
  let i₁ := (Scheme.IdealSheafData.vanishingIdeal Z₁).subschemeι
  let η := (Scheme.Modules.pullbackPushforwardAdjunction i₁).unit.app M
  intro x hxZ₂
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUZ₂⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hxZ₂ Z₂.isClosed.isOpen_compl
  have hUZ₁ : (U : Set Y) ⊆ (Z₁ : Set Y) := fun y hyU ↦ by
    have hmem : y ∈ (Z₁ ⊔ Z₂ : Closeds Y) := by rw [hZ]; trivial
    exact hmem.resolve_right (hUZ₂ hyU)
  refine Subsingleton.intro fun a b ↦ ?_
  obtain ⟨V₁, hxV₁, s₁, rfl⟩ := (kernel η).presheaf.exists_germ_eq a
  obtain ⟨V₂, hxV₂, s₂, rfl⟩ := (kernel η).presheaf.exists_germ_eq b
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWle⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (V₁ ⊓ V₂ ⊓ U : Y.Opens) from ⟨⟨hxV₁, hxV₂⟩, hxU⟩) (V₁ ⊓ V₂ ⊓ U).isOpen
  have hWZ₁ : (W : Set Y) ⊆ (Z₁ : Set Y) :=
    fun y hyW ↦ hUZ₁ ((hWle hyW).2)
  have hW_aff : IsAffineOpen W := hW
  have hkerW : i₁.ker.ideal ⟨W, hW⟩ = ⊥ := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.vanishingIdeal_ideal]
    refine eq_bot_iff.mpr fun r hr ↦ ?_
    change r ∈ (⊥ : Ideal Γ(Y, W))
    rw [← Ideal.zero_eq_bot, ← nilradical_eq_zero Γ(Y, W), ← PrimeSpectrum.vanishingIdeal_univ]
    refine (PrimeSpectrum.mem_vanishingIdeal _ _).mpr fun p _ ↦ ?_
    have hpZ₁ : (hW_aff.fromSpec p : Y) ∈ (Z₁ : Set Y) :=
      hWZ₁ ((IsAffineOpen.range_fromSpec hW_aff).subset ⟨p, rfl⟩)
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hr p hpZ₁
  have hsubW : Subsingleton Γ(kernel η, W) := by
    have hinj : Function.Injective ((kernel.ι η).app W) :=
      injective_app_of_mono (kernel.ι η) W
    refine Subsingleton.intro fun c d ↦ hinj ?_
    have hzero (e : Γ(kernel η, W)) : (kernel.ι η).app W e = 0 := by
      have hcond : η.app W ((kernel.ι η).app W e) = 0 := by
        have h1 := congrArg (fun φ : kernel η ⟶ _ ↦ φ.app W e) (kernel.condition η)
        change ((kernel.ι η).app W ≫ η.app W) e = (0 : Γ(kernel η, W) ⟶ _) e at h1
        simpa only [AddCommGrpCat.comp_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
          using h1
      have hmem := mem_ker_ideal_smul_top_of_unit_app_eq_zero i₁ M ⟨W, hW⟩ hcond
      rw [hkerW, Submodule.bot_smul, Submodule.mem_bot] at hmem
      exact hmem
    exact (hzero c).trans (hzero d).symm
  have hWV₁ : W ≤ V₁ := fun y hy ↦ (hWle hy).1.1
  have hWV₂ : W ≤ V₂ := fun y hy ↦ (hWle hy).1.2
  rw [← (kernel η).presheaf.germ_res_apply (homOfLE hWV₁) x hxW s₁,
    ← (kernel η).presheaf.germ_res_apply (homOfLE hWV₂) x hxW s₂]
  congr 1
  exact Subsingleton.elim _ _

end ThickeningDevissage

/-! ### Section 3 — Grothendieck's Proper Coherence Theorem -/

section ProperCoherence

/-- If a sheaf of modules `N` restricts to zero on an open `U₀`, then `N` is supported on `U₀ᶜ`. -/
theorem isSupportedOn_of_isZero_restrict {Z : Scheme.{u}} (U₀ : Z.Opens) (N : Z.Modules)
    (hN : IsZero (N.restrict U₀.ι)) :
    IsSupportedOn N ⟨(U₀ : Set Z)ᶜ, U₀.isOpen.isClosed_compl⟩ := by
  intro x hx
  have hxU₀ : x ∈ U₀ := Classical.not_not.mp hx
  refine Subsingleton.intro fun a b ↦ ?_
  obtain ⟨V₁, hxV₁, s₁, rfl⟩ := N.presheaf.exists_germ_eq a
  obtain ⟨V₂, hxV₂, s₂, rfl⟩ := N.presheaf.exists_germ_eq b
  let W : Z.Opens := V₁ ⊓ V₂ ⊓ U₀
  have hxW : x ∈ W := ⟨⟨hxV₁, hxV₂⟩, hxU₀⟩
  let W' : U₀.toScheme.Opens := U₀.ι ⁻¹ᵁ W
  have hW'eq : U₀.ι ''ᵁ W' = W := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy; exact ⟨⟨y, hy.2⟩, hy, rfl⟩
  have hsubW' : Subsingleton Γ(N.restrict U₀.ι, W') := by
    refine Subsingleton.intro fun u v ↦ ?_
    have h0 : ∀ s : Γ(N.restrict U₀.ι, W'), s = 0 := fun s ↦ by
      have hid := ConcreteCategory.congr_hom
        congr(Scheme.Modules.Hom.app $(hN.eq_of_src (𝟙 _) 0) W') s
      simpa using hid
    exact (h0 u).trans (h0 v).symm
  have hsubW : Subsingleton Γ(N, W) := by
    have hsubIm : Subsingleton Γ(N, U₀.ι ''ᵁ W') :=
      ((N.restrictAppIso U₀.ι W').addCommGroupIsoToAddEquiv).symm.toEquiv.subsingleton
    exact hW'eq ▸ hsubIm
  rw [← N.presheaf.germ_res_apply (homOfLE (inf_le_left.trans inf_le_left : W ≤ V₁)) x hxW s₁,
    ← N.presheaf.germ_res_apply (homOfLE (inf_le_left.trans inf_le_right : W ≤ V₂)) x hxW s₂]
  congr 1
  exact Subsingleton.elim _ _

/-- If `g : Y ⟶ Z` is an isomorphism over an open `U₀ ⊆ Z`, then for every quasi-coherent
`F : Z.Modules`, both `kernel η` and `cokernel η` of the adjunction unit
`η : F ⟶ g_* (g^* F)` are supported on `U₀ᶜ`. -/
theorem isSupportedOn_kernel_cokernel_unit_of_isIso_restrict {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    (U₀ : Z.Opens) [IsIso (g ∣_ U₀)] (F : Z.Modules) [F.IsQuasicoherent] :
    let η := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F
    let C : Closeds Z := ⟨(U₀ : Set Z)ᶜ, U₀.isOpen.isClosed_compl⟩
    IsSupportedOn (kernel η) C ∧ IsSupportedOn (cokernel η) C := by
  intro η C
  -- Show `η.app V` is bijective for every affine open `V ≤ U₀`.
  have hbij (V : Z.Opens) (hV : IsAffineOpen V) (hVU₀ : V ≤ U₀) :
      Function.Bijective (η.app V) := by
    let V' : U₀.toScheme.Opens := U₀.ι ⁻¹ᵁ V
    have hV'eq : U₀.ι ''ᵁ V' = V := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hy; exact ⟨⟨y, hVU₀ hy⟩, hy, rfl⟩
    have hV'aff : IsAffineOpen V' := by
      rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion U₀.ι, hV'eq]; exact hV
    have hpre_eq : (g ⁻¹ᵁ U₀).ι ''ᵁ ((g ∣_ U₀) ⁻¹ᵁ V') = g ⁻¹ᵁ V := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz' : U₀.ι ((g ∣_ U₀) z) ∈ V := hz
        have hcomp : ((g ∣_ U₀) ≫ U₀.ι) z = ((g ⁻¹ᵁ U₀).ι ≫ g) z :=
          congrArg (fun φ : (g ⁻¹ᵁ U₀).toScheme ⟶ Z ↦ φ z) (morphismRestrict_ι g U₀)
        change g ((g ⁻¹ᵁ U₀).ι z) ∈ V
        exact hcomp ▸ hz'
      · intro hy
        have hgy : g y ∈ V := hy
        have hgyU₀ : g y ∈ U₀ := hVU₀ hgy
        refine ⟨⟨y, hgyU₀⟩, ?_, rfl⟩
        change U₀.ι ((g ∣_ U₀) ⟨y, hgyU₀⟩) ∈ V
        have hcomp : ((g ∣_ U₀) ≫ U₀.ι) ⟨y, hgyU₀⟩ = ((g ⁻¹ᵁ U₀).ι ≫ g) ⟨y, hgyU₀⟩ :=
          congrArg (fun φ : (g ⁻¹ᵁ U₀).toScheme ⟶ Z ↦ φ ⟨y, hgyU₀⟩) (morphismRestrict_ι g U₀)
        exact hcomp.symm ▸ hgy
    have hpreV : IsAffineOpen (g ⁻¹ᵁ V) := by
      rw [← hpre_eq]
      exact (hV'aff.preimage (g ∣_ U₀)).image_of_isOpenImmersion (g ⁻¹ᵁ U₀).ι
    have hgapp_iso : IsIso (g.app V) := by
      have h1 := Scheme.Hom.congr_app (morphismRestrict_ι g U₀) V
      rw [Scheme.Hom.comp_app, Scheme.Hom.comp_app] at h1
      have _ : IsIso (U₀.ι.app V) :=
        U₀.ι.isIso_app V (by simpa [Scheme.Opens.opensRange_ι] using hVU₀)
      have hpre_le : g ⁻¹ᵁ V ≤ (g ⁻¹ᵁ U₀).ι.opensRange := by
        rw [Scheme.Opens.opensRange_ι]; intro y hy; exact hVU₀ hy
      have _ : IsIso ((g ⁻¹ᵁ U₀).ι.app (g ⁻¹ᵁ V)) :=
        (g ⁻¹ᵁ U₀).ι.isIso_app (g ⁻¹ᵁ V) hpre_le
      have _ : IsIso ((g ∣_ U₀).app (U₀.ι ⁻¹ᵁ V)) := inferInstance
      have heq_pre : (g ∣_ U₀) ⁻¹ᵁ U₀.ι ⁻¹ᵁ V = (g ⁻¹ᵁ U₀).ι ⁻¹ᵁ g ⁻¹ᵁ V := by
        rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, morphismRestrict_ι]
      have h1' : g.app V ≫ ((g ⁻¹ᵁ U₀).ι.app (g ⁻¹ᵁ V) ≫
          (g ⁻¹ᵁ U₀).toScheme.presheaf.map (eqToHom heq_pre).op) =
          U₀.ι.app V ≫ (g ∣_ U₀).app (U₀.ι ⁻¹ᵁ V) := by
        rw [← Category.assoc]; exact h1.symm
      have _ : IsIso (g.app V ≫ ((g ⁻¹ᵁ U₀).ι.app (g ⁻¹ᵁ V) ≫
          (g ⁻¹ᵁ U₀).toScheme.presheaf.map (eqToHom heq_pre).op)) := by
        rw [h1']; infer_instance
      exact IsIso.of_isIso_comp_right (g.app V)
        ((g ⁻¹ᵁ U₀).ι.app (g ⁻¹ᵁ V) ≫ (g ⁻¹ᵁ U₀).toScheme.presheaf.map (eqToHom heq_pre).op)
    let _ : Algebra Γ(Z, V) Γ(Y, g ⁻¹ᵁ V) := (g.app V).hom.toAlgebra
    have hbij_alg := ConcreteCategory.bijective_of_isIso (g.app V)
    have hker : RingHom.ker (algebraMap Γ(Z, V) Γ(Y, g ⁻¹ᵁ V)) = ⊥ :=
      eq_bot_iff.mpr fun r hr ↦ hbij_alg.1 (hr.trans (map_zero (g.app V).hom).symm)
    have hb := TensorProduct.mk_one_bijective_of_ker_le_annihilator (R := Γ(Z, V))
      (S := Γ(Y, g ⁻¹ᵁ V)) (M := Γ(F, V)) hbij_alg.2 (hker ▸ bot_le)
    let e := g.pullbackSectionsEquiv F hV hpreV
    have hkey : e.symm ∘ g.pullbackSections F V =
        TensorProduct.mk Γ(Z, V) Γ(Y, g ⁻¹ᵁ V) Γ(F, V) 1 :=
      funext fun s ↦ g.pullbackSectionsEquiv_symm_pullbackSections F hV hpreV s
    have hp : Function.Bijective (g.pullbackSections F V) :=
      (e.symm.bijective.of_comp_iff' _).mp (hkey ▸ hb)
    rwa [show ⇑(g.pullbackSections F V) = _ from funext (g.pullbackSections_apply F V)] at hp
  -- Hence `(restrictFunctor U₀.ι).map η` is an isomorphism on the basis of affine opens of `U₀`.
  let R := Scheme.Modules.restrictFunctor U₀.ι
  have hη_iso : IsIso (R.map η) := by
    have hbasis : Opens.IsBasis (Set.range fun W : U₀.toScheme.affineOpens ↦ W.1) := by
      convert U₀.toScheme.isBasis_affineOpens
      ext W; simp [Scheme.affineOpens]
    refine Scheme.Modules.Hom.isIso_of_isBasis (R.map η) hbasis fun W ↦ ?_
    have hV : IsAffineOpen (U₀.ι ''ᵁ W.1) := W.2.image_of_isOpenImmersion U₀.ι
    have hVU₀ : U₀.ι ''ᵁ W.1 ≤ U₀ := U₀.ι_image_le W.1
    exact (ConcreteCategory.isIso_iff_bijective ((R.map η).app W.1)).mpr (hbij _ hV hVU₀)
  have hker_zero : IsZero ((kernel η).restrict U₀.ι) := by
    have eK : (kernel η).restrict U₀.ι ≅ kernel (R.map η) :=
      PreservesKernel.iso R η
    have hz : IsZero (kernel (R.map η)) :=
      KernelFork.IsLimit.isZero_of_mono (limit.isLimit _)
    exact IsZero.of_iso hz eK
  have hcok_zero : IsZero ((cokernel η).restrict U₀.ι) := by
    have eQ : (cokernel η).restrict U₀.ι ≅ cokernel (R.map η) :=
      PreservesCokernel.iso R η
    have hz : IsZero (cokernel (R.map η)) :=
      CokernelCofork.IsColimit.isZero_of_epi (colimit.isColimit _)
    exact IsZero.of_iso hz eQ
  exact ⟨isSupportedOn_of_isZero_restrict U₀ (kernel η) hker_zero,
    isSupportedOn_of_isZero_restrict U₀ (cokernel η) hcok_zero⟩

/-- In an abelian category, any morphism `φ : A ⟶ B` fits into two short exact sequences
`0 ⟶ kernel φ ⟶ A ⟶ image φ ⟶ 0` and `0 ⟶ image φ ⟶ B ⟶ cokernel φ ⟶ 0`. -/
private lemma shortExact_kernel_factorThruImage {C : Type*} [Category C] [Abelian C]
    {A B : C} (φ : A ⟶ B) :
    (ShortComplex.mk (kernel.ι φ) (Abelian.factorThruImage φ) (by
      rw [← cancel_mono (Abelian.image.ι φ), Category.assoc, Abelian.image.fac,
        kernel.condition, Limits.zero_comp])).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
    (fun {T} k hk ↦ kernel.lift φ k (by rw [← Abelian.image.fac φ, ← Category.assoc, hk,
      Limits.zero_comp]))
    (fun k hk ↦ kernel.lift_ι _ _ _)
    (fun k hk m hm ↦ by rw [← cancel_mono (kernel.ι φ), hm, kernel.lift_ι]))

private lemma shortExact_image_cokernel {C : Type*} [Category C] [Abelian C]
    {A B : C} (φ : A ⟶ B) :
    (ShortComplex.mk (Abelian.image.ι φ) (cokernel.π φ) (by
      rw [← cancel_epi (Abelian.factorThruImage φ), ← Category.assoc, Abelian.image.fac,
        cokernel.condition, Limits.comp_zero])).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  refine ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ _ _
    (fun {T} k hk ↦ cokernel.desc φ k (by rw [← Abelian.image.fac φ, Category.assoc, hk,
      Limits.comp_zero]))
    (fun k hk ↦ cokernel.π_desc _ _ _)
    (fun k hk m hm ↦ by rw [← cancel_epi (cokernel.π φ), hm, cokernel.π_desc]))

/-- Core Noetherian induction step: on a proper scheme `X` over a Noetherian ring `R`, every
coherent `𝒪_X`-module `M` supported on a closed subset `Z : Closeds X` has finitely generated
cohomology `H^q(X, M)` over `R` for every `q : ℕ`. -/
private lemma moduleFinite_cohomology_of_isSupportedOn {R : Type u} [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    [IsProper (X ↘ Spec (.of R))] :
    ∀ (Z : Closeds X) (M : X.Modules) [M.IsCoherent],
      IsSupportedOn M Z → ∀ q : ℕ, Module.Finite R (Cohomology M q) := by
  have _ : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr inferInstance
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have _ : IsNoetherian X := ⟨⟩
  have _ : NoetherianSpace X := inferInstance
  intro Z
  refine WellFoundedLT.induction
    (motive := fun Z : Closeds X ↦ ∀ (M : X.Modules) [M.IsCoherent],
      IsSupportedOn M Z → ∀ q : ℕ, Module.Finite R (Cohomology M q))
    Z fun Z ih M _ hM ↦ ?_
  -- Step A: reduce from `M` (supported on `Z`) to coherent sheaves on `Z_red`.
  let iZ := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
  let Z_red := (Scheme.IdealSheafData.vanishingIdeal Z).subscheme
  let _ : Z_red.Over (Spec (.of R)) := ⟨iZ ≫ (X ↘ Spec (.of R))⟩
  have hiZ_over : iZ.IsOver (Spec (.of R)) := ⟨rfl⟩
  have _ : IsLocallyNoetherian Z_red := LocallyOfFiniteType.isLocallyNoetherian iZ
  suffices hred : ∀ (F : Z_red.Modules) [F.IsCoherent] (q : ℕ),
      Module.Finite R (Cohomology F q) by
    obtain ⟨N, hN⟩ := exists_iterUnitKer_isZero_of_isSupportedOn M Z hM
    have hback : ∀ d : ℕ, d ≤ N → ∀ q : ℕ,
        Module.Finite R (Cohomology (iterUnitKer iZ M (N - d)) q) := by
      intro d
      induction d with
      | zero =>
        intro _ q
        rw [Nat.sub_zero]
        have _ : Subsingleton (Cohomology (iterUnitKer iZ M N) q) :=
          AddCommGrpCat.subsingleton_of_isZero
            ((cohomologyFunctor X q).map_isZero hN)
        exact Module.Finite.of_finite
      | succ d ihd =>
        intro hd q
        have hstep : N - (d + 1) + 1 = N - d := by omega
        have _ : (iterUnitKer iZ M (N - (d + 1))).IsCoherent :=
          isCoherent_iterUnitKer iZ M (N - (d + 1))
        have _ : ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ M (N - (d + 1)))).IsCoherent :=
          Scheme.Modules.instIsCoherentPullbackObj iZ _
        have hS := shortExact_iterUnitKer iZ M (N - (d + 1))
        have hX₁ : Module.Finite R
            (Cohomology (iterUnitKer iZ M (N - (d + 1) + 1)) q) := by
          rw [hstep]; exact ihd (by omega) q
        have _ : Module.Finite R (Cohomology (kernel
            ((Scheme.Modules.pullbackPushforwardAdjunction iZ).unit.app
              (iterUnitKer iZ M (N - (d + 1))))) q) := hX₁
        have hX₃ : Module.Finite R (Cohomology
            ((Scheme.Modules.pushforward iZ).obj
              ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ M (N - (d + 1))))) q) := by
          have _ := hred ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ M (N - (d + 1)))) q
          exact Module.Finite.equiv
            (iZ.cohomologyPushforwardBaseLinearEquiv R _ q).symm
        have _ : Module.Finite R (Cohomology
            ((Scheme.Modules.pullback iZ ⋙ Scheme.Modules.pushforward iZ).obj
              (iterUnitKer iZ M (N - (d + 1)))) q) := hX₃
        exact moduleFinite_cohomology_X₂_noetherian (R := R) hS q
    intro q
    have h0 := hback N le_rfl q
    rw [Nat.sub_self, iterUnitKer_zero] at h0
    exact h0
  -- Now prove `∀ (F : Z_red.Modules) [F.IsCoherent] q, Module.Finite R (H^q(Z_red, F))`.
  intro F _
  -- Step B1: `Z` empty.
  by_cases hZne : (Z : Set X).Nonempty
  · -- Step B2: `Z` nonempty and reducible vs irreducible.
    by_cases hZirr : IsIrreducible (Z : Set X)
    · -- Step B3: `Z` is irreducible, so `Z_red` is integral and proper over `Spec R`.
      have _ : IsIntegral Z_red :=
        Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hZirr
      have _ : IsProper (Z_red ↘ Spec (.of R)) :=
        inferInstanceAs (IsProper (iZ ≫ (X ↘ Spec (.of R))))
      obtain ⟨Y, _, _, _, g, _, hgOver, U₀, hU₀ne, _⟩ :=
        exists_projective_birational_of_isProper_isIntegral R (X := Z_red)
      let G : Y.Modules := (Scheme.Modules.pullback g).obj F
      have _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of R))
      have _ : G.IsCoherent := Scheme.Modules.instIsCoherentPullbackObj g F
      have hGfin : ∀ n, Module.Finite R (Cohomology G n) := fun n ↦
        moduleFinite_cohomology_of_isProjectiveOver G n
      have hRcoh : ∀ q, ((g.higherDirectImage q).obj G).IsCoherent := fun q ↦
        isCoherent_higherDirectImage_of_isProjectiveOver (R := R) g G q
      -- Strict closed subset `Z' = iZ '' (U₀ᶜ) < Z` in `X`.
      let C : Closeds Z_red := ⟨(U₀ : Set Z_red)ᶜ, U₀.isOpen.isClosed_compl⟩
      let Z' : Closeds X := ⟨iZ '' (C : Set Z_red), iZ.isClosedEmbedding.isClosedMap _ C.isClosed⟩
      have hiZ_mem (z : Z_red) : iZ z ∈ (Z : Set X) := by
        rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal,
          ← Scheme.IdealSheafData.range_subschemeι]
        exact ⟨z, rfl⟩
      have hZ'_le : Z' ≤ Z := by rintro _ ⟨z, -, rfl⟩; exact hiZ_mem z
      have hZ'_lt : Z' < Z := by
        refine lt_of_le_of_ne hZ'_le fun heq ↦ ?_
        obtain ⟨z₀, hz₀⟩ := hU₀ne
        have hz₀_in_Z : iZ z₀ ∈ (Z : Set X) := hiZ_mem z₀
        have hz₀_in_Z' : iZ z₀ ∈ (Z' : Set X) :=
          (Set.ext_iff.mp (congrArg SetLike.coe heq) (iZ z₀)).mpr hz₀_in_Z
        obtain ⟨z₁, hz₁C, hiz⟩ := hz₀_in_Z'
        exact hz₁C (iZ.isClosedEmbedding.injective hiz ▸ hz₀)
      -- Helper: any coherent `H : Z_red.Modules` supported on `C` has `Module.Finite R` cohomology.
      have hC_fin : ∀ (H : Z_red.Modules) [H.IsCoherent], IsSupportedOn H C →
          ∀ p, Module.Finite R (Cohomology H p) := by
        intro H _ hHC p
        have _ : ((Scheme.Modules.pushforward iZ).obj H).IsCoherent :=
          Scheme.Modules.isCoherent_pushforward_of_isFinite iZ H
        have hsupp : IsSupportedOn ((Scheme.Modules.pushforward iZ).obj H) Z' :=
          isSupportedOn_pushforward_of_isSupportedOn iZ hHC subset_rfl
        have _ := ih Z' hZ'_lt ((Scheme.Modules.pushforward iZ).obj H) hsupp p
        exact Module.Finite.equiv (iZ.cohomologyPushforwardBaseLinearEquiv R H p)
      -- Higher direct images `R^q g_* G` for `q ≥ 1` vanish over `U₀`, hence are supported on `C`.
      have hRfin : ∀ q, 1 ≤ q → ∀ p,
          Module.Finite R (Cohomology ((g.higherDirectImage q).obj G) p) := by
        intro q hq p
        obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
        have _ : ((g.higherDirectImage (q' + 1)).obj G).IsCoherent := hRcoh (q' + 1)
        have hz_res : IsZero (((g.higherDirectImage (q' + 1)).obj G).restrict U₀.ι) := by
          have _ : IsAffineHom (g ∣_ U₀) := inferInstance
          have hz := (g ∣_ U₀).isZero_higherDirectImage_succ_of_isAffineHom
            (G.restrict (g ⁻¹ᵁ U₀).ι) q'
          exact IsZero.of_iso hz ((g.higherDirectImageRestrictIso U₀ (q' + 1)).app G)
        exact hC_fin _ (isSupportedOn_of_isZero_restrict U₀ _ hz_res) p
      -- By Flasque-Leray finiteness transfer, `g_* G` has `Module.Finite R` cohomology.
      have hgG_fin : ∀ r, Module.Finite R
          (Cohomology ((Scheme.Modules.pushforward g).obj G) r) :=
        moduleFinite_cohomology_pushforward_of_higherDirectImage R g G hGfin hRfin
      -- Compare `F` with `g_* G` via the adjunction unit `η : F ⟶ g_* G`.
      let η := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F
      have _ : ((Scheme.Modules.pushforward g).obj G).IsCoherent :=
        Scheme.Modules.IsCoherent.of_iso ((g.higherDirectImageZeroIso).app G) (hM := hRcoh 0)
      have _ : ((𝟭 Z_red.Modules).obj F).IsCoherent := ‹_›
      have _ : ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pushforward g).obj F).IsCoherent := ‹_›
      have _ : (kernel η).IsCoherent := Scheme.Modules.instIsCoherentKernel η
      have _ : (cokernel η).IsCoherent := Scheme.Modules.instIsCoherentCokernel η
      obtain ⟨hK_supp, hQ_supp⟩ := isSupportedOn_kernel_cokernel_unit_of_isIso_restrict g U₀ F
      have hK_fin : ∀ p, Module.Finite R (Cohomology (kernel η) p) :=
        hC_fin (kernel η) hK_supp
      have hQ_fin : ∀ p, Module.Finite R (Cohomology (cokernel η) p) :=
        hC_fin (cokernel η) hQ_supp
      have hIm_fin : ∀ p, Module.Finite R (Cohomology (Abelian.image η) p) := by
        intro p
        cases p with
        | zero =>
          let f₀ := Scheme.Modules.cohomologyMapBaseLinear R Z_red (Abelian.image.ι η) 0
          have hinj : Function.Injective f₀ := by
            dsimp only [f₀]
            rw [TauCeti.AlgebraicGeometry.Scheme.Modules.coe_cohomologyMapBaseLinear]
            exact TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyMap_injective
              (Abelian.image.ι η)
          have _ : Module.Finite R (Cohomology
              ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pushforward g).obj F) 0) := hgG_fin 0
          have _ : _root_.IsNoetherian R (Cohomology
              ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pushforward g).obj F) 0) :=
            isNoetherian_of_isNoetherianRing_of_finite R _
          have _ : Module.Finite R (LinearMap.range f₀) :=
            Module.Finite.iff_fg.mpr (_root_.IsNoetherian.noetherian (LinearMap.range f₀))
          exact Module.Finite.equiv (LinearEquiv.ofInjective f₀ hinj).symm
        | succ p' =>
          have _ : Module.Finite R (Cohomology
              ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pushforward g).obj F) (p' + 1)) :=
            hgG_fin (p' + 1)
          have _ : Module.Finite R (Cohomology (cokernel η) p') := hQ_fin p'
          exact moduleFinite_cohomology_X₁_noetherian (R := R) (shortExact_image_cokernel η) p'
      intro q
      have _ := hK_fin q
      have _ := hIm_fin q
      exact moduleFinite_cohomology_X₂_noetherian (R := R)
        (shortExact_kernel_factorThruImage η) q
    · -- Step B2: `Z` is nonempty and reducible, so `Z = Z₁ ⊔ Z₂` with `Z₁ < Z, Z₂ < Z`.
      have hnotpre : ¬ IsPreirreducible (Z : Set X) := fun hp ↦ hZirr ⟨hZne, hp⟩
      unfold IsPreirreducible at hnotpre
      push Not at hnotpre
      obtain ⟨u, v, hu, hv, hZu, hZv, huv⟩ := hnotpre
      let Z₁ : Closeds X := ⟨(Z : Set X) \ u, Z.isClosed.sdiff hu⟩
      let Z₂ : Closeds X := ⟨(Z : Set X) \ v, Z.isClosed.sdiff hv⟩
      have hZ₁_lt : Z₁ < Z := by
        refine lt_of_le_of_ne Set.sdiff_subset fun heq ↦ ?_
        obtain ⟨x, hxZ, hxu⟩ := hZu
        have hx1 : x ∈ (Z₁ : Set X) := by rw [heq]; exact hxZ
        exact hx1.2 hxu
      have hZ₂_lt : Z₂ < Z := by
        refine lt_of_le_of_ne Set.sdiff_subset fun heq ↦ ?_
        obtain ⟨x, hxZ, hxv⟩ := hZv
        have hx2 : x ∈ (Z₂ : Set X) := by rw [heq]; exact hxZ
        exact hx2.2 hxv
      let W₁ : Closeds Z_red := ⟨iZ ⁻¹' (Z₁ : Set X), Z₁.isClosed.preimage iZ.continuous⟩
      let W₂ : Closeds Z_red := ⟨iZ ⁻¹' (Z₂ : Set X), Z₂.isClosed.preimage iZ.continuous⟩
      have hW_union : W₁ ⊔ W₂ = ⊤ := eq_top_iff.mpr fun z _ ↦ by
        have hzZ : iZ z ∈ (Z : Set X) := by
          rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal,
            ← Scheme.IdealSheafData.range_subschemeι]
          exact ⟨z, rfl⟩
        by_cases hzu : iZ z ∈ u
        · right
          refine ⟨hzZ, fun hzv ↦ ?_⟩
          exact Set.notMem_empty (iZ z) (huv ▸ ⟨hzZ, hzu, hzv⟩)
        · left; exact ⟨hzZ, hzu⟩
      let i₁ := (Scheme.IdealSheafData.vanishingIdeal W₁).subschemeι
      let η₁ := (Scheme.Modules.pullbackPushforwardAdjunction i₁).unit.app F
      have _ : Epi η₁ := epi_unit_app_of_isClosedImmersion i₁ F
      have hS₁ : (ShortComplex.mk (kernel.ι η₁) η₁ (kernel.condition η₁)).ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel η₁) inferInstance inferInstance
      have _ : IsLocallyNoetherian (Scheme.IdealSheafData.vanishingIdeal W₁).subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian i₁
      have _ : ((Scheme.Modules.pullback i₁).obj F).IsCoherent :=
        Scheme.Modules.instIsCoherentPullbackObj i₁ F
      have _ : ((Scheme.Modules.pushforward i₁).obj
          ((Scheme.Modules.pullback i₁).obj F)).IsCoherent :=
        Scheme.Modules.isCoherent_pushforward_of_isFinite i₁ _
      have _ : ((𝟭 Z_red.Modules).obj F).IsCoherent := ‹_›
      have _ : ((Scheme.Modules.pullback i₁ ⋙ Scheme.Modules.pushforward i₁).obj F).IsCoherent :=
        ‹_›
      have _ : (kernel η₁).IsCoherent := Scheme.Modules.instIsCoherentKernel η₁
      have hK_fin (q : ℕ) : Module.Finite R (Cohomology (kernel η₁) q) := by
        have hK_W₂ : IsSupportedOn (kernel η₁) W₂ := isSupportedOn_kernel_unit_of_union hW_union F
        have hK_Z₂ : IsSupportedOn ((Scheme.Modules.pushforward iZ).obj (kernel η₁)) Z₂ :=
          isSupportedOn_pushforward_of_isSupportedOn iZ hK_W₂ (Set.image_preimage_subset _ _)
        have _ : ((Scheme.Modules.pushforward iZ).obj (kernel η₁)).IsCoherent :=
          Scheme.Modules.isCoherent_pushforward_of_isFinite iZ _
        have _ := ih Z₂ hZ₂_lt ((Scheme.Modules.pushforward iZ).obj (kernel η₁)) hK_Z₂ q
        exact Module.Finite.equiv (iZ.cohomologyPushforwardBaseLinearEquiv R (kernel η₁) q)
      have hQ_fin (q : ℕ) : Module.Finite R (Cohomology
          ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj F)) q) := by
        have hQ_W₁ : IsSupportedOn
            ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj F)) W₁ :=
          isSupportedOn_pushforward_of_isClosedImmersion i₁ _ W₁ (by
            rw [Scheme.IdealSheafData.range_subschemeι,
              Scheme.IdealSheafData.coe_support_vanishingIdeal])
        have hQ_Z₁ : IsSupportedOn ((Scheme.Modules.pushforward iZ).obj
            ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj F))) Z₁ :=
          isSupportedOn_pushforward_of_isSupportedOn iZ hQ_W₁ (Set.image_preimage_subset _ _)
        have _ : ((Scheme.Modules.pushforward iZ).obj
            ((Scheme.Modules.pushforward i₁).obj
              ((Scheme.Modules.pullback i₁).obj F))).IsCoherent :=
          Scheme.Modules.isCoherent_pushforward_of_isFinite iZ _
        have _ := ih Z₁ hZ₁_lt _ hQ_Z₁ q
        exact Module.Finite.equiv (iZ.cohomologyPushforwardBaseLinearEquiv R _ q)
      intro q
      have _ := hK_fin q
      have _ : Module.Finite R (Cohomology
          ((Scheme.Modules.pullback i₁ ⋙ Scheme.Modules.pushforward i₁).obj F) q) := hQ_fin q
      exact moduleFinite_cohomology_X₂_noetherian (R := R) hS₁ q
  · -- Step B1: `Z` is empty, so `Z_red` is empty, `F` is zero, and `H^q(Z_red, F)` is subsingleton.
    intro q
    have hemp : IsEmpty Z_red := ⟨fun z ↦ by
      have hzZ : iZ z ∈ (Z : Set X) := by
        rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal,
          ← Scheme.IdealSheafData.range_subschemeι]
        exact ⟨z, rfl⟩
      exact hZne ⟨iZ z, hzZ⟩⟩
    have hFzero : IsZero F := isZero_of_forall_isAffineOpen_subsingleton F fun U _ ↦ by
      have hbot : U = ⊥ := eq_bot_iff.mpr fun z _ ↦ hemp.false z
      change Subsingleton Γ(F, U)
      rw [hbot]
      exact subsingleton_bot F
    have _ : Subsingleton (Cohomology F q) :=
      AddCommGrpCat.subsingleton_of_isZero
        ((cohomologyFunctor Z_red q).map_isZero hFzero)
    exact Module.Finite.of_finite

/-- **Grothendieck's Proper Cohomology Finiteness Theorem (under standard Lean axioms)**: for any
proper scheme `X`
over a Noetherian commutative ring `R`, any coherent `𝒪_X`-module `M`, and every `q : ℕ`, the sheaf
cohomology `H^q(X, M)` is a finitely generated `R`-module. -/
theorem moduleFinite_cohomology_of_isProper {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology M q) :=
  moduleFinite_cohomology_of_isSupportedOn ⊤ M (isSupportedOn_top M) q

/-- **Grothendieck's Proper Direct Image Coherence Theorem (under standard Lean axioms)**: for any
proper morphism
`f : X ⟶ Y` into a locally Noetherian scheme `Y`, any coherent `𝒪_X`-module `M`, and every `q : ℕ`,
the higher direct image `R^q f_* M` is coherent on `Y`. -/
theorem isCoherent_higherDirectImage_of_isProper {X Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsProper f] (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    ((f.higherDirectImage q).obj M).IsCoherent := by
  refine isCoherent_higherDirectImage_of_forall_isAffineOpen_moduleFinite f M q fun U ↦ ?_
  intro oU
  let _ : (f ⁻¹ᵁ U.1).toScheme.Over (Spec (.of (Γ(Y, U.1) : Type u))) := oU
  have _ : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  have _ : IsProper ((f ⁻¹ᵁ U.1).toScheme ↘ Spec (.of (Γ(Y, U.1) : Type u))) :=
    inferInstanceAs (IsProper ((f ∣_ U.1) ≫ U.2.isoSpec.hom))
  exact moduleFinite_cohomology_of_isProper (R := Γ(Y, U.1)) (X := (f ⁻¹ᵁ U.1).toScheme)
    (M.restrict (f ⁻¹ᵁ U.1).ι) q

/-- Over a field `k`, the cohomology groups `H^q(X, M)` of any coherent sheaf `M` on a proper
`k`-scheme `X` are finite-dimensional `k`-vector spaces (under standard Lean axioms). -/
theorem finiteDimensional_cohomology_of_isProper (k : Type u) [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    FiniteDimensional k (Cohomology M q) :=
  moduleFinite_cohomology_of_isProper M q

end ProperCoherence

end AlgebraicGeometry
