module

public import PaperLib.RingTheory.GradedResolution.GradedCanonical
public import PaperLib.RingTheory.GradedResolution.NonzerodivisorBetti
public import PaperLib.RingTheory.GradedResolution.RegularSequencePowers
public import TauCeti.Algebra.Category.ModuleCat.Ext.Basic

import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.GradedResolution.BettiSplitting
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Complete-Intersection Colon Duality and Graded Doublings

Over a field `k` and finite variable type `V`, this module develops homogeneous subquotient ideal
modules (`K ⧸ I` for `I ≤ K`), shift and Rees-lemma isomorphisms for `TauCeti.gradedExtObj`, the
complete-intersection colon representation of `gradedCanonicalObj`, graded doublings, and
mapping-cone graded Betti formulas, with `[Nontrivial]` and sharpness witnesses over `ℚ`.

## Main declarations

* `TauCeti.quotientFactorHom`, `TauCeti.subquotientIdealObj`, `TauCeti.subquotientIdealι`,
  `TauCeti.subquotientIdealShortComplex`, `TauCeti.subquotientIdealShortComplex_shortExact`,
  `TauCeti.subquotientIdealTopIsoQuotient`: canonical graded subquotient `K ⧸ I` and short exact
  sequence `0 → K ⧸ I → R ⧸ I → R ⧸ K → 0`.
* `TauCeti.gradedExtObjRightShiftIso`, `TauCeti.gradedExtObjZeroQuotientIsoSubquotient`,
  `TauCeti.gradedExtObjSuccOfSMulRegularIso`: shift compatibility, zero-degree colon
  identification, and the graded Rees shift lemma for `TauCeti.gradedExtObj`.
* `TauCeti.gradedCanonicalIsoColonOfRegular`,
  `TauCeti.gradedCanonicalIsoQuotientShiftOfRegular`: complete-intersection colon representation of
  the graded canonical module (`\label{thm:graded-res-canonical-ci-colon}`).
* `TauCeti.IsGradedDoubling`, `TauCeti.isGradedDoubling_def`, `TauCeti.isGradedDoubling_iff`,
  `TauCeti.IsGradedDoubling.isPerfect`, `TauCeti.IsGradedDoubling.polyPd_eq`,
  `TauCeti.IsGradedDoubling.exists_shortExact`, `TauCeti.IsGradedDoubling.of_iso`,
  `TauCeti.IsGradedDoubling.of_subquotientIso`: graded doublings and invariance under isomorphism.
* `TauCeti.polyBetti_doubling_le`, `TauCeti.polyBetti_doubling_eq_zero_of_gt`,
  `TauCeti.polyBetti_doubling_of_precomp_eq_zero`, `TauCeti.polyBetti_doubling_symm`,
  `TauCeti.polyPd_doubling_eq`, `TauCeti.polyBetti_doubling_of_disjoint_betti`,
  `TauCeti.polyBetti_doubling_of_le_sup_span_singleton`: mapping-cone graded Betti bounds, exact
  formulas under vanishing `Ext` pullback, Gorenstein Betti symmetry, and projective dimension.
* `TauCeti.witness_gradedDoubling_finThree_rat`,
  `TauCeti.witness_gradedDoubling_precomp_nonzero_sharp_rat`: concrete `[Nontrivial]` and
  hypothesis-sharpness witnesses over `ℚ`.
-/

@[expose] public section

open scoped BigOperators DirectSum

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits RingTheory.Sequence

/-! ### 1. Homogeneous subquotient ideal graded modules -/

section SubquotientIdeal

universe u

variable (V k : Type u) [CommRing k]

attribute [local instance] mvPolynomialGradedAlgebra

/-- Canonical degree-zero graded quotient morphism `R ⧸ I ⟶ R ⧸ K` for homogeneous ideals
`I ≤ K`. -/
noncomputable def quotientFactorHom {I K : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (hK : K.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K) :
    quotientIdealObj V k I hI ⟶ quotientIdealObj V k K hK :=
  GradedModuleCat.ofHom (Submodule.factor hIK)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hy ↦ by
      rw [add_zero]
      obtain ⟨a, ha, rfl⟩ := (mem_quotientIdealGrading_piece_iff V k hI).mp hy
      exact (mem_quotientIdealGrading_piece_iff V k hK).mpr ⟨a, ha, rfl⟩)

/-- Definitional formula for `TauCeti.quotientFactorHom`. -/
theorem quotientFactorHom_def {I K : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (hK : K.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K) :
    quotientFactorHom V k hI hK hIK = GradedModuleCat.ofHom (Submodule.factor hIK)
      (LinearMap.isHomogeneous_def.mpr fun _ _ hy ↦ by
        rw [add_zero]
        obtain ⟨a, ha, rfl⟩ := (mem_quotientIdealGrading_piece_iff V k hI).mp hy
        exact (mem_quotientIdealGrading_piece_iff V k hK).mpr ⟨a, ha, rfl⟩) := rfl

@[simp, grind =]
theorem hom_quotientFactorHom_apply {I K : Ideal (MvPolynomial V k)}
    {hI : I.IsHomogeneous (mvPolynomialGrade V k)}
    {hK : K.IsHomogeneous (mvPolynomialGrade V k)} (hIK : I ≤ K) (a : MvPolynomial V k) :
    (quotientFactorHom V k hI hK hIK).hom (Ideal.Quotient.mk I a) = Ideal.Quotient.mk K a := rfl

/-- Surjectivity of `quotientFactorHom`. -/
theorem quotientFactorHom_surjective {I K : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (hK : K.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K) :
    Function.Surjective (quotientFactorHom V k hI hK hIK).hom :=
  Submodule.factor_surjective hIK

/-- Canonical graded subquotient module `K ⧸ I` for homogeneous ideals `I ≤ K`, realized as the
graded kernel of `quotientFactorHom : R ⧸ I ⟶ R ⧸ K`. -/
noncomputable def subquotientIdealObj (K I : Ideal (MvPolynomial V k))
    (hK : K.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K) :
    GradedModuleCat.{u} (mvPolynomialGrade V k) :=
  GradedModuleCat.kernelObj (quotientFactorHom V k hI hK hIK)

/-- Definitional formula for `TauCeti.subquotientIdealObj`. -/
theorem subquotientIdealObj_def (K I : Ideal (MvPolynomial V k))
    (hK : K.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K) :
    subquotientIdealObj V k K I hK hI hIK =
      GradedModuleCat.kernelObj (quotientFactorHom V k hI hK hIK) := rfl

/-- Canonical degree-zero inclusion `K ⧸ I ⟶ R ⧸ I`. -/
noncomputable def subquotientIdealι (K I : Ideal (MvPolynomial V k))
    (hK : K.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K) :
    subquotientIdealObj V k K I hK hI hIK ⟶ quotientIdealObj V k I hI :=
  GradedModuleCat.kernelι (quotientFactorHom V k hI hK hIK)

/-- Definitional formula for `TauCeti.subquotientIdealι`. -/
theorem subquotientIdealι_def (K I : Ideal (MvPolynomial V k))
    (hK : K.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K) :
    subquotientIdealι V k K I hK hI hIK =
      GradedModuleCat.kernelι (quotientFactorHom V k hI hK hIK) := rfl

/-- Membership of `Ideal.Quotient.mk I a` in `LinearMap.ker (quotientFactorHom ...)`. -/
@[grind =]
theorem mem_ker_quotientFactorHom_iff {K I : Ideal (MvPolynomial V k)}
    {hK : K.IsHomogeneous (mvPolynomialGrade V k)}
    {hI : I.IsHomogeneous (mvPolynomialGrade V k)} {hIK : I ≤ K} (a : MvPolynomial V k) :
    Ideal.Quotient.mk I a ∈ LinearMap.ker (quotientFactorHom V k hI hK hIK).hom ↔ a ∈ K := by
  rw [LinearMap.mem_ker, hom_quotientFactorHom_apply, Ideal.Quotient.eq_zero_iff_mem]

/-- Canonical element of `subquotientIdealObj V k K I hK hI hIK` attached to `a ∈ K`. -/
noncomputable def subquotientIdealMk {K I : Ideal (MvPolynomial V k)}
    (hK : K.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K)
    (a : MvPolynomial V k) (ha : a ∈ K) : subquotientIdealObj V k K I hK hI hIK :=
  ⟨Ideal.Quotient.mk I a, (mem_ker_quotientFactorHom_iff V k a).mpr ha⟩

@[simp, grind =]
theorem hom_subquotientIdealι_subquotientIdealMk {K I : Ideal (MvPolynomial V k)}
    (hK : K.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K)
    (a : MvPolynomial V k) (ha : a ∈ K) :
    (subquotientIdealι V k K I hK hI hIK).hom (subquotientIdealMk V k hK hI hIK a ha) =
      Ideal.Quotient.mk I a := rfl

/-- Every element of `subquotientIdealObj V k K I hK hI hIK` lifts to an element `a ∈ K`. -/
theorem exists_subquotientIdealMk {K I : Ideal (MvPolynomial V k)}
    (hK : K.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K)
    (x : subquotientIdealObj V k K I hK hI hIK) :
    ∃ (a : MvPolynomial V k) (ha : a ∈ K), subquotientIdealMk V k hK hI hIK a ha = x := by
  rcases x with ⟨y, hy⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) y
  exact ⟨a, (mem_ker_quotientFactorHom_iff V k a).mp hy, rfl⟩

/-- Injectivity of `subquotientIdealι`. -/
theorem subquotientIdealι_injective {K I : Ideal (MvPolynomial V k)}
    (hK : K.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K) :
    Function.Injective (subquotientIdealι V k K I hK hI hIK).hom := Subtype.val_injective

/-- Identification of the underlying submodule of `subquotientIdealObj` with
`LinearMap.range (I.mkQ.comp K.subtype)`. -/
theorem ker_quotientFactorHom_eq_range {K I : Ideal (MvPolynomial V k)}
    (hK : K.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K) :
    LinearMap.ker (quotientFactorHom V k hI hK hIK).hom =
      LinearMap.range (I.mkQ.comp K.subtype) := by
  ext y; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) y
  rw [mem_ker_quotientFactorHom_iff]
  exact ⟨fun ha ↦ ⟨⟨a, ha⟩, rfl⟩, fun ⟨⟨b, hb⟩, hba⟩ ↦ by
    have hsub : a - b ∈ I := Ideal.Quotient.eq.mp (Eq.symm hba)
    simpa using K.add_mem (hIK hsub) hb⟩

/-- Degree-`p` piece membership in `subquotientIdealObj`. -/
@[simp, grind =]
theorem mem_subquotientIdealObj_piece_iff {K I : Ideal (MvPolynomial V k)}
    {hK : K.IsHomogeneous (mvPolynomialGrade V k)}
    {hI : I.IsHomogeneous (mvPolynomialGrade V k)} {hIK : I ≤ K} {p : ℤ}
    (x : subquotientIdealObj V k K I hK hI hIK) :
    x ∈ (subquotientIdealObj V k K I hK hI hIK).grading.piece p ↔
      (subquotientIdealι V k K I hK hI hIK).hom x ∈
        (quotientIdealObj V k I hI).grading.piece p :=
  GradedModuleCat.mem_kernelCone_pt_piece_iff (quotientFactorHom V k hI hK hIK)

@[simp]
theorem subquotientIdealι_comp_quotientFactorHom {K I : Ideal (MvPolynomial V k)}
    (hK : K.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K) :
    subquotientIdealι V k K I hK hI hIK ≫ quotientFactorHom V k hI hK hIK = 0 :=
  GradedModuleCat.kernelι_comp _

/-- Graded short complex `0 → K ⧸ I → R ⧸ I → R ⧸ K → 0` for homogeneous ideals
`I ≤ K`. -/
noncomputable def subquotientIdealShortComplex {K I : Ideal (MvPolynomial V k)}
    (hK : K.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K) :
    ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k)) :=
  ShortComplex.mk (subquotientIdealι V k K I hK hI hIK)
    (quotientFactorHom V k hI hK hIK) (subquotientIdealι_comp_quotientFactorHom V k hK hI hIK)

/-- Definitional formula for `TauCeti.subquotientIdealShortComplex`. -/
theorem subquotientIdealShortComplex_def {K I : Ideal (MvPolynomial V k)}
    (hK : K.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K) :
    subquotientIdealShortComplex V k hK hI hIK = ShortComplex.mk
      (subquotientIdealι V k K I hK hI hIK) (quotientFactorHom V k hI hK hIK)
      (subquotientIdealι_comp_quotientFactorHom V k hK hI hIK) := rfl

@[simp] theorem subquotientIdealShortComplex_X₁ {K I : Ideal (MvPolynomial V k)}
    (hK : K.IsHomogeneous _) (hI : I.IsHomogeneous _) (hIK : I ≤ K) :
    (subquotientIdealShortComplex V k hK hI hIK).X₁ = subquotientIdealObj V k K I hK hI hIK := rfl

@[simp] theorem subquotientIdealShortComplex_X₂ {K I : Ideal (MvPolynomial V k)}
    (hK : K.IsHomogeneous _) (hI : I.IsHomogeneous _) (hIK : I ≤ K) :
    (subquotientIdealShortComplex V k hK hI hIK).X₂ = quotientIdealObj V k I hI := rfl

@[simp] theorem subquotientIdealShortComplex_X₃ {K I : Ideal (MvPolynomial V k)}
    (hK : K.IsHomogeneous _) (hI : I.IsHomogeneous _) (hIK : I ≤ K) :
    (subquotientIdealShortComplex V k hK hI hIK).X₃ = quotientIdealObj V k K hK := rfl

@[simp] theorem subquotientIdealShortComplex_f {K I : Ideal (MvPolynomial V k)}
    (hK : K.IsHomogeneous _) (hI : I.IsHomogeneous _) (hIK : I ≤ K) :
    (subquotientIdealShortComplex V k hK hI hIK).f = subquotientIdealι V k K I hK hI hIK := rfl

@[simp] theorem subquotientIdealShortComplex_g {K I : Ideal (MvPolynomial V k)}
    (hK : K.IsHomogeneous _) (hI : I.IsHomogeneous _) (hIK : I ≤ K) :
    (subquotientIdealShortComplex V k hK hI hIK).g = quotientFactorHom V k hI hK hIK := rfl

/-- For homogeneous ideals `I ≤ K`, `0 → K ⧸ I → R ⧸ I → R ⧸ K → 0` is short exact
in `GradedModuleCat (mvPolynomialGrade V k)`. -/
theorem subquotientIdealShortComplex_shortExact {K I : Ideal (MvPolynomial V k)}
    (hK : K.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K) :
    (subquotientIdealShortComplex V k hK hI hIK).ShortExact where
  exact := GradedModuleCat.exact_iff.mpr fun y ↦
    ⟨fun hy ↦ ⟨⟨y, LinearMap.mem_ker.mpr hy⟩, rfl⟩,
     fun ⟨x, hx⟩ ↦ hx ▸ LinearMap.mem_ker.mp x.2⟩
  mono_f := (GradedModuleCat.mono_iff_injective _).mpr (subquotientIdealι_injective V k hK hI hIK)
  epi_g := (GradedModuleCat.epi_iff_surjective _).mpr (quotientFactorHom_surjective V k hI hK hIK)

/-- When `V` is finite and `k` is Noetherian, `subquotientIdealObj V k K I hK hI hIK` is finitely
generated over `MvPolynomial V k`. -/
instance instModuleFiniteSubquotientIdealObj [Finite V] [IsNoetherianRing k]
    {K I : Ideal (MvPolynomial V k)} (hK : K.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIK : I ≤ K) :
    Module.Finite (MvPolynomial V k) (subquotientIdealObj V k K I hK hI hIK) :=
  have : IsNoetherian (MvPolynomial V k) (quotientIdealObj V k I hI) :=
    isNoetherian_of_isNoetherianRing_of_finite (MvPolynomial V k) _
  Module.Finite.iff_fg.mpr
    (IsNoetherian.noetherian (LinearMap.ker (quotientFactorHom V k hI hK hIK).hom))

/-- Canonical graded isomorphism `⊤ ⧸ I ≅ R ⧸ I`. -/
noncomputable def subquotientIdealTopIsoQuotient {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    subquotientIdealObj V k ⊤ I (Ideal.IsHomogeneous.top _) hI le_top ≅
      quotientIdealObj V k I hI :=
  @asIso _ _ _ _ (subquotientIdealι V k ⊤ I _ hI le_top)
    ((GradedModuleCat.isIso_iff_bijective _).mpr ⟨subquotientIdealι_injective V k _ hI le_top,
      fun y ↦ let ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) y
        ⟨subquotientIdealMk V k _ hI le_top a Submodule.mem_top, ha⟩⟩)

@[simp]
theorem subquotientIdealTopIsoQuotient_hom_apply {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (x : subquotientIdealObj V k ⊤ I (Ideal.IsHomogeneous.top _) hI le_top) :
    (subquotientIdealTopIsoQuotient V k hI).hom.hom x =
      (subquotientIdealι V k ⊤ I (Ideal.IsHomogeneous.top _) hI le_top).hom x := rfl

end SubquotientIdeal

/-! ### 2. Shift compatibility, colon `Hom`, and the graded Rees shift lemma -/

section GradedExtShiftAndRees

universe u

variable {V k : Type u} [Field k] [Finite V]

attribute [local instance] mvPolynomialGradedAlgebra

/-- Shifting the second argument of `gradedExtObj` by `s` shifts the internal grading by `s`:
`gradedExtObj V k M (N.shiftObj s) q ≅ (gradedExtObj V k M N q).shiftObj s`. -/
noncomputable def gradedExtObjRightShiftIso
    (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (s : ℤ) (q : ℕ) :
    gradedExtObj V k M (N.shiftObj s) q ≅ (gradedExtObj V k M N q).shiftObj s := by
  let 𝒜 := mvPolynomialGrade V k
  let eMod := (GradedModuleCat.shiftFunctorCompToModuleCatIso (𝒜 := 𝒜) s).app N
  let eExt : Ext.{u} (GradedModuleCat.toModuleCat.obj M)
        (GradedModuleCat.toModuleCat.obj (N.shiftObj s)) q ≃ₗ[MvPolynomial V k]
      Ext.{u} (GradedModuleCat.toModuleCat.obj M) (GradedModuleCat.toModuleCat.obj N) q :=
    { toLinearMap := (Ext.mk₀ eMod.hom).postcompOfLinear (MvPolynomial V k) _ (add_zero q)
      invFun y := y.comp (Ext.mk₀ eMod.inv) (add_zero q)
      left_inv x := by
        change (x.comp (Ext.mk₀ eMod.hom) (add_zero q)).comp (Ext.mk₀ eMod.inv) (add_zero q) = x
        rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, eMod.hom_inv_id]
        exact Ext.comp_mk₀_id x
      right_inv y := by
        change (y.comp (Ext.mk₀ eMod.inv) (add_zero q)).comp (Ext.mk₀ eMod.hom) (add_zero q) = y
        rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, eMod.inv_hom_id]
        exact Ext.comp_mk₀_id y }
  refine GradedModuleCat.isoMk (M := gradedExtObj V k M (N.shiftObj s) q)
    (N := (gradedExtObj V k M N q).shiftObj s) eExt fun p x ↦ ?_
  rw [GradedModuleCat.mem_shiftObj_piece_iff, mem_gradedExtObj_piece_iff,
    mem_gradedExtObj_piece_iff]
  let iso1 := (GradedModuleCat.shiftPowIso 𝒜 (-p)).app (N.shiftObj s)
  let iso2 := (GradedModuleCat.shiftPowIso 𝒜 (-(p - s))).app N
  let eqIso := eqToIso (congrArg (fun t : ℤ ↦ N.shiftObj t) (by omega : s + -p = -(p - s)))
  let φ : ((GradedModuleCat.shift 𝒜) ^ (-p)).functor.obj (N.shiftObj s) ≅
      ((GradedModuleCat.shift 𝒜) ^ (-(p - s))).functor.obj N :=
    iso1 ≪≫ (GradedModuleCat.shiftFunctorAddIso 𝒜 s (-p)).app N ≪≫ eqIso ≪≫ iso2.symm
  have hφ : GradedModuleCat.toModuleCat.map φ.hom ≫
        (GradedModuleCat.shiftPowCompToModuleCatIso 𝒜 (-(p - s))).hom.app N =
      (GradedModuleCat.shiftPowCompToModuleCatIso 𝒜 (-p)).hom.app (N.shiftObj s) ≫
        eMod.hom := by
    apply ModuleCat.hom_ext; ext z
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      GradedModuleCat.shiftPowCompToModuleCatIso_hom_app_hom,
      GradedModuleCat.shiftPowCompToModuleCatIso_hom_app_hom]
    have hR : eMod.hom.hom (iso1.hom.hom z) = iso1.hom.hom z := by
      change ((GradedModuleCat.shiftFunctorCompToModuleCatIso (𝒜 := 𝒜) s).hom.app N).hom _ = _
      rw [GradedModuleCat.shiftFunctorCompToModuleCatIso_hom_app_hom]; rfl
    have hL : iso2.hom.hom (φ.hom.hom z) = eqIso.hom.hom
        (((GradedModuleCat.shiftFunctorAddIso 𝒜 s (-p)).hom.app N).hom (iso1.hom.hom z)) := by
      simp only [φ, Iso.trans_hom, Iso.symm_hom, GradedModuleCat.hom_comp]
      exact LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom iso2.inv_hom_id) _
    have heqTo {a b : ℤ} (hab : a = b) (y : N.shiftObj a) :
        ((eqToIso (congrArg (fun t : ℤ ↦ N.shiftObj t) hab)).hom).hom y = y := by subst hab; rfl
    change iso2.hom.hom (φ.hom.hom z) = eMod.hom.hom (iso1.hom.hom z)
    rw [hL, hR, heqTo (by omega), GradedModuleCat.hom_shiftFunctorAddIso_hom_app]; rfl
  let x' : Ext.{u} (GradedModuleCat.toModuleCat.obj M)
      (GradedModuleCat.toModuleCat.obj (N.shiftObj s)) q := x
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z.comp (Ext.mk₀ φ.hom) (add_zero q), ?_⟩,
      fun ⟨w, hw⟩ ↦ ⟨w.comp (Ext.mk₀ φ.inv) (add_zero q), ?_⟩⟩
  · have hz' : (GradedModuleCat.gradedExtForgetComponent 𝒜 M (N.shiftObj s) q (-p) z).comp
        (Ext.mk₀ eMod.hom) (add_zero q) = eExt x' := by rw [hz]; rfl
    change (GradedModuleCat.gradedExtForgetComponent 𝒜 M N q (-(p - s)))
        (z.comp (Ext.mk₀ φ.hom) (add_zero q)) = eExt x'
    rw [← hz', GradedModuleCat.gradedExtForgetComponent_apply,
      GradedModuleCat.gradedExtForgetComponent_apply, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, ← hφ, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
      ← Ext.mapExactFunctor_mk₀, ← Ext.mapExactFunctor_comp]
  · have hw' : (GradedModuleCat.gradedExtForgetComponent 𝒜 M N q (-(p - s)) w).comp
        (Ext.mk₀ eMod.inv) (add_zero q) = x' := by rw [hw]; exact eExt.symm_apply_apply x'
    have hcomp : (GradedModuleCat.shiftPowCompToModuleCatIso 𝒜 (-(p - s))).hom.app N ≫
          eMod.inv = GradedModuleCat.toModuleCat.map φ.inv ≫
          (GradedModuleCat.shiftPowCompToModuleCatIso 𝒜 (-p)).hom.app (N.shiftObj s) := by
      have h := congrArg (fun u ↦ GradedModuleCat.toModuleCat.map φ.inv ≫ u ≫ eMod.inv) hφ
      rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
        φ.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
        eMod.hom_inv_id] at h
      exact h.trans (by
        change _ ≫ _ ≫ 𝟙 (GradedModuleCat.toModuleCat.obj (N.shiftObj s)) = _
        rw [Category.comp_id])
    change (GradedModuleCat.gradedExtForgetComponent 𝒜 M (N.shiftObj s) q (-p))
        (w.comp (Ext.mk₀ φ.inv) (add_zero q)) = x'
    rw [← hw', GradedModuleCat.gradedExtForgetComponent_apply,
      GradedModuleCat.gradedExtForgetComponent_apply, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, hcomp, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
      ← Ext.mapExactFunctor_mk₀, ← Ext.mapExactFunctor_comp]

/-- Canonical graded isomorphism identifying `gradedExtObj V k (R ⧸ J) (R ⧸ I) 0` with the
subquotient ideal graded module `(I.colon J) ⧸ I`. -/
noncomputable def gradedExtObjZeroQuotientIsoSubquotient
    {I J : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (mvPolynomialGrade V k)) :
    gradedExtObj V k (quotientIdealObj V k J hJ) (quotientIdealObj V k I hI) 0 ≅
      subquotientIdealObj V k (I.colon (J : Set (MvPolynomial V k))) I (hI.colon hJ) hI
        (fun _ ha ↦ Submodule.mem_colon.mpr fun p _ ↦ by
          rw [smul_eq_mul]; exact I.mul_mem_right p ha) := by
  let QJ := quotientIdealObj V k J hJ; let QI := quotientIdealObj V k I hI
  let K := I.colon (J : Set (MvPolynomial V k)); let hK := hI.colon hJ
  let hIK : I ≤ K := fun _ ha ↦ Submodule.mem_colon.mpr fun p _ ↦ by
    rw [smul_eq_mul]; exact I.mul_mem_right p ha
  let S := subquotientIdealObj V k K I hK hI hIK
  let e0 : Ext.{u} (GradedModuleCat.toModuleCat.obj QJ) (GradedModuleCat.toModuleCat.obj QI) 0
        ≃ₗ[MvPolynomial V k] (QJ →ₗ[MvPolynomial V k] QI) :=
    (Ext.linearEquiv₀ (R := MvPolynomial V k)).trans
      (ModuleCat.homLinearEquiv (S := MvPolynomial V k))
  have hmemK (f : QJ →ₗ[MvPolynomial V k] QI) :
      f (Ideal.Quotient.mk J 1) ∈ LinearMap.ker (quotientFactorHom V k hI hK hIK).hom := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) (f (Ideal.Quotient.mk J 1))
    rw [← ha, mem_ker_quotientFactorHom_iff]
    refine Submodule.mem_colon.mpr fun b hb ↦ ?_; rw [smul_eq_mul]
    have h0 : b • f (Ideal.Quotient.mk J 1) = 0 := by
      rw [← f.map_smul]; change f (Ideal.Quotient.mk J (b * 1)) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
    rw [← ha] at h0; change Ideal.Quotient.mk I (b * a) = 0 at h0
    rwa [mul_comm, Ideal.Quotient.eq_zero_iff_mem] at h0
  let eSub : (QJ →ₗ[MvPolynomial V k] QI) ≃ₗ[MvPolynomial V k] S :=
    { toFun := fun f ↦ ⟨f (Ideal.Quotient.mk J 1), hmemK f⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl
      invFun := fun y ↦ Submodule.liftQ J (LinearMap.toSpanSingleton (MvPolynomial V k) QI y.1)
        fun b hb ↦ by
          obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) y.1
          have haK := (mem_ker_quotientFactorHom_iff V k a).mp (ha.symm ▸ y.2)
          rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← ha]
          change Ideal.Quotient.mk I (b * a) = 0
          rw [mul_comm, Ideal.Quotient.eq_zero_iff_mem]; exact Submodule.mem_colon.mp haK b hb
      left_inv := fun f ↦ LinearMap.ext fun z ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) z
        change r • f (Ideal.Quotient.mk J 1) = f (Ideal.Quotient.mk J r)
        rw [← f.map_smul]; congr 1; change Ideal.Quotient.mk J (r * 1) = _; rw [mul_one]
      right_inv := fun y ↦ Subtype.ext (one_smul (MvPolynomial V k) y.1) }
  refine GradedModuleCat.isoMk (M := gradedExtObj V k QJ QI 0) (N := S) (e0.trans eSub)
    fun p x ↦ ?_
  obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective (GradedModuleCat.toModuleCat.obj QJ)
    (GradedModuleCat.toModuleCat.obj QI)).2 x
  have hval : (subquotientIdealι V k K I hK hI hIK).hom ((e0.trans eSub) (Ext.mk₀ u)) =
      u.hom (Ideal.Quotient.mk J 1) := by
    change (subquotientIdealι V k K I hK hI hIK).hom (eSub (ModuleCat.homLinearEquiv
      (S := MvPolynomial V k) (Ext.linearEquiv₀ (R := MvPolynomial V k) (Ext.mk₀ u)))) = _
    rw [← Ext.linearEquiv₀_symm_apply (R := MvPolynomial V k) u,
      (Ext.linearEquiv₀ (R := MvPolynomial V k)).apply_symm_apply u]; rfl
  change (Ext.mk₀ u : gradedExtObj V k QJ QI 0) ∈ (gradedExtObj V k QJ QI 0).grading.piece p ↔
    (e0.trans eSub) (Ext.mk₀ u) ∈ S.grading.piece p
  rw [mem_subquotientIdealObj_piece_iff, mk₀_mem_gradedExtObj_zero_piece_iff QJ QI p u, hval]
  refine ⟨fun hhom ↦ ?_, fun h1 ↦ LinearMap.isHomogeneous_def.mpr fun q z hz ↦ ?_⟩
  · have hmem := hhom.map_mem ((mem_quotientIdealGrading_piece_iff V k hJ (q := 0)).mpr ⟨1, by
      rw [← Nat.cast_zero, mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_C V 1, rfl⟩)
    rwa [zero_add] at hmem
  · obtain ⟨a, ha, rfl⟩ := (mem_quotientIdealGrading_piece_iff V k hJ).mp hz
    have ha1 : (Ideal.Quotient.mk J a : GradedModuleCat.toModuleCat.obj QJ) =
        a • (Ideal.Quotient.mk J 1 : GradedModuleCat.toModuleCat.obj QJ) := by
      change Ideal.Quotient.mk J a = Ideal.Quotient.mk J (a * 1); rw [mul_one]
    change u.hom (Ideal.Quotient.mk J a) ∈ QI.grading.piece (q + p)
    rw [(congrArg u.hom ha1).trans (u.hom.map_smul a (Ideal.Quotient.mk J 1))]
    exact SetLike.GradedSMul.smul_mem ha h1

/-- **Graded Rees shift lemma**: if `u ∈ mvPolynomialGrade V k q` is `N`-regular, annihilates
`M`, and `gradedExtObj V k M N n` is subsingleton, then
`gradedExtObj V k M (quotSMulObj N hu) n ≅ gradedExtObj V k M (N.shiftObj q) (n + 1)`. -/
noncomputable def gradedExtObjSuccOfSMulRegularIso
    (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    {q : ℤ} {u : MvPolynomial V k} (hu : u ∈ mvPolynomialGrade V k q)
    (hreg : IsSMulRegular N u) (hann : ∀ m : M, u • m = 0) {n : ℕ}
    (hsub : Subsingleton (gradedExtObj V k M N n)) :
    gradedExtObj V k M (quotSMulObj N hu) n ≅ gradedExtObj V k M (N.shiftObj q) (n + 1) := by
  let hS := smulShortComplex_shortExact hu hreg; let δ := gradedExtPostcompExtClass M hS n
  let SU := hS.map_of_exact GradedModuleCat.toModuleCat
  let SC := (smulShortComplex N hu).map GradedModuleCat.toModuleCat
  let MU := GradedModuleCat.toModuleCat.obj M
  have hbij : Function.Bijective δ.hom := by
    refine ⟨fun x₁ x₂ h ↦ sub_eq_zero.mp ?_, fun y ↦ ?_⟩
    · let x₁' : Ext.{u} MU SC.X₃ n := x₁; let x₂' : Ext.{u} MU SC.X₃ n := x₂
      have h0 : (x₁' - x₂').comp SU.extClass rfl = 0 := by
        change δ.hom (x₁ - x₂) = 0; rw [map_sub, h, sub_self]
      obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ MU SU (x₁' - x₂') rfl h0
      have hz0 : z = (0 : Ext.{u} MU SC.X₂ n) := hsub.elim (z : gradedExtObj V k M N n) 0
      change x₁' - x₂' = 0; rw [← hz, hz0, Ext.zero_comp]
    · let idShift : SC.X₁ ⟶ SC.X₂ :=
        (GradedModuleCat.shiftFunctorCompToModuleCatIso (𝒜 := mvPolynomialGrade V k) q).hom.app N
      have hf : SC.f = u • idShift := ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
        rw [ModuleCat.hom_smul, LinearMap.smul_apply]
        change u • z = u • ((GradedModuleCat.shiftFunctorCompToModuleCatIso
          (𝒜 := mvPolynomialGrade V k) q).hom.app N).hom z
        rw [GradedModuleCat.shiftFunctorCompToModuleCatIso_hom_app_hom]; rfl
      let y' : Ext.{u} MU SC.X₁ (n + 1) := y
      refine Ext.covariant_sequence_exact₁ MU SU y' ?_ rfl
      rw [hf, Ext.mk₀_smul, Ext.comp_smul]
      exact Ext.smul_eq_zero_of_mem_annihilator_left (Module.mem_annihilator.mpr hann) _
  exact @asIso _ _ _ _ δ ((GradedModuleCat.isIso_iff_bijective δ).mpr hbij)

end GradedExtShiftAndRees

/-! ### 3. Complete-intersection colon representation of the graded canonical module -/

section CompleteIntersectionColon

universe u

variable {V k : Type u} [Field k]

attribute [local instance] mvPolynomialGradedAlgebra

private theorem ideal_ofList_ofFn {c : ℕ} (f : Fin c → MvPolynomial V k) :
    Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) := by
  rw [Ideal.ofList]; congr 1; ext x; simp

/-- Homogeneity of the ideal generated by a family of homogeneous polynomials. -/
theorem isHomogeneous_ofList_ofFn {c : ℕ} {f : Fin c → MvPolynomial V k}
    {d : Fin c → ℕ} (hf : ∀ i, f i ∈ mvPolynomialGrade V k (d i)) :
    (Ideal.ofList (List.ofFn f)).IsHomogeneous (mvPolynomialGrade V k) := by
  rw [ideal_ofList_ofFn]; exact isHomogeneous_span_range_of_mem_mvPolynomialGrade hf

/-- Homogeneity of prefix ideals `Ideal.ofList ((List.ofFn f).take r)`. -/
theorem isHomogeneous_ofList_take {c : ℕ} {f : Fin c → MvPolynomial V k}
    {d : Fin c → ℕ} (hf : ∀ i, f i ∈ mvPolynomialGrade V k (d i)) (r : ℕ) :
    (Ideal.ofList ((List.ofFn f).take r)).IsHomogeneous (mvPolynomialGrade V k) := by
  refine Ideal.homogeneous_span _ _ fun x hx ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hx); exact ⟨d i, hf i⟩

/-- Depth vanishing of `gradedExtObj V k (R ⧸ J) (R ⧸ I_r) q` for `q < c - r` along a weakly
regular sequence `f` in `J`. -/
theorem subsingleton_gradedExtObj_of_prefix_regular [Finite V] {c : ℕ}
    {f : Fin c → MvPolynomial V k} {d : Fin c → ℕ}
    (hf : ∀ i, f i ∈ mvPolynomialGrade V k (d i))
    (hreg : IsWeaklyRegular (MvPolynomial V k) (List.ofFn f))
    {J : Ideal (MvPolynomial V k)} (hJ : J.IsHomogeneous (mvPolynomialGrade V k))
    (hIJ : Ideal.ofList (List.ofFn f) ≤ J) (r : ℕ) {q : ℕ} (hq : q < c - r) :
    Subsingleton (gradedExtObj V k (quotientIdealObj V k J hJ)
      (quotientIdealObj V k (Ideal.ofList ((List.ofFn f).take r))
        (isHomogeneous_ofList_take hf r)) q) := by
  let R := MvPolynomial V k; let Ir := Ideal.ofList ((List.ofFn f).take r)
  have hreg' := hreg
  rw [← List.take_append_drop r (List.ofFn f), isWeaklyRegular_append_iff] at hreg'
  have hdrop_reg : IsWeaklyRegular (R ⧸ Ir) ((List.ofFn f).drop r) := by
    have h := hreg'.2; rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h
  have hdepth : ((c - r : ℕ) : ℕ∞) ≤ J.depth (ModuleCat.of R (R ⧸ Ir)) := by
    rw [← show ((List.ofFn f).drop r).length = c - r by rw [List.length_drop, List.length_ofFn]]
    exact J.length_le_depth_of_isWeaklyRegular (ModuleCat.of R (R ⧸ Ir)) _ hdrop_reg
      fun x hx ↦ hIJ (Ideal.subset_span (List.mem_of_mem_drop hx))
  have : Subsingleton (Ext.{u} (ModuleCat.of R (Shrink.{u} (R ⧸ J)))
      (GradedModuleCat.toModuleCat.obj (quotientIdealObj V k Ir
        (isHomogeneous_ofList_take hf r))) q) :=
    ModuleCat.subsingleton_ext_of_lt_depth ((Nat.cast_lt.mpr hq).trans_le hdepth)
  exact (extLinearEquivOfIso R ((Shrink.linearEquiv R (R ⧸ J)).toModuleIso).symm
    (Iso.refl _) q).toEquiv.subsingleton

variable [Fintype V]

/-- **Complete-intersection colon representation of the graded canonical module**
(`\label{thm:graded-res-canonical-ci-colon}`(b)): for a homogeneous weakly regular sequence
`f : Fin c → MvPolynomial V k` of degrees `d : Fin c → ℕ` generating
`Ici := Ideal.ofList (List.ofFn f)` and any homogeneous ideal `J` containing `Ici`,
`gradedCanonicalObj V k (quotientIdealObj V k J hJ) c` is canonically isomorphic to
`(subquotientIdealObj V k (Ici.colon J) Ici ...).shiftObj (|V| - ∑ i, d i)`. -/
noncomputable def gradedCanonicalIsoColonOfRegular {c : ℕ}
    {f : Fin c → MvPolynomial V k} {d : Fin c → ℕ}
    (hf : ∀ i, f i ∈ mvPolynomialGrade V k (d i))
    (hreg : IsWeaklyRegular (MvPolynomial V k) (List.ofFn f))
    {J : Ideal (MvPolynomial V k)} (hJ : J.IsHomogeneous (mvPolynomialGrade V k))
    (hIJ : Ideal.ofList (List.ofFn f) ≤ J) :
    gradedCanonicalObj V k (quotientIdealObj V k J hJ) c ≅
      (subquotientIdealObj V k
        ((Ideal.ofList (List.ofFn f)).colon (J : Set (MvPolynomial V k)))
        (Ideal.ofList (List.ofFn f)) ((isHomogeneous_ofList_ofFn hf).colon hJ)
        (isHomogeneous_ofList_ofFn hf) (fun _ ha ↦ Submodule.mem_colon.mpr fun p _ ↦ by
          rw [smul_eq_mul]; exact (Ideal.ofList (List.ofFn f)).mul_mem_right p ha)).shiftObj
        ((Fintype.card V : ℤ) - ∑ i : Fin c, (d i : ℤ)) := by
  let R := MvPolynomial V k; let QJ := quotientIdealObj V k J hJ
  let Ir (r : ℕ) : Ideal R := Ideal.ofList ((List.ofFn f).take r)
  let hIr (r : ℕ) : (Ir r).IsHomogeneous (mvPolynomialGrade V k) := isHomogeneous_ofList_take hf r
  let Qr (r : ℕ) := quotientIdealObj V k (Ir r) (hIr r)
  let sumDeg (r : ℕ) : ℤ := ∑ i : Fin c, if (i : ℕ) < r then (d i : ℤ) else 0
  have qIso {I₁ I₂ : Ideal R} (h₁ : I₁.IsHomogeneous (mvPolynomialGrade V k))
      (h₂ : I₂.IsHomogeneous (mvPolynomialGrade V k)) (h : I₁ = I₂) :
      quotientIdealObj V k I₁ h₁ ≅ quotientIdealObj V k I₂ h₂ := by
    subst h; exact Iso.refl _
  let sh (t : ℤ) := GradedModuleCat.shiftFunctor (𝒜 := mvPolynomialGrade V k) t
  have hstep : ∀ r : ℕ, r ≤ c → Nonempty (gradedExtObj V k QJ (Qr r) (c - r) ≅
      (gradedExtObj V k QJ (Qr 0) c).shiftObj (sumDeg r)) := by
    intro r; induction r with
    | zero =>
        intro _; rw [show sumDeg 0 = 0 from by simp [sumDeg], Nat.sub_zero]
        exact ⟨((GradedModuleCat.shiftFunctorZeroIso (mvPolynomialGrade V k)).app _).symm⟩
    | succ r ih =>
        intro hr; obtain ⟨ePrev⟩ := ih (Nat.le_of_succ_le hr)
        have hrlt : r < c := Nat.lt_of_succ_le hr; let idx : Fin c := ⟨r, hrlt⟩
        have hIr_succ : Ir (r + 1) = Ir r ⊔ Ideal.span {f idx} := by
          change Ideal.ofList ((List.ofFn f).take (r + 1)) = _
          rw [List.take_succ_eq_append_getElem (by simpa using hrlt), List.getElem_ofFn,
            Ideal.ofList_append, Ideal.ofList_singleton]
        have hreg_r : IsSMulRegular (Qr r) (f idx) := by
          have hreg' := hreg
          rw [← List.take_append_drop r (List.ofFn f), isWeaklyRegular_append_iff] at hreg'
          have hdrop_reg := hreg'.2
          rw [List.drop_eq_getElem_cons (by simpa using hrlt), List.getElem_ofFn,
            isWeaklyRegular_cons_iff'] at hdrop_reg
          have h := hdrop_reg.1; rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h
        have hann_r : ∀ m : QJ, f idx • m = 0 := fun m ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) m
          change Ideal.Quotient.mk J (f idx * a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem]
          exact J.mul_mem_right a (hIJ (Ideal.subset_span (List.mem_ofFn.mpr ⟨idx, rfl⟩)))
        let eQuot : Qr (r + 1) ≅ quotSMulObj (Qr r) (hf idx) :=
          (qIso (hIr (r + 1)) ((hIr r).sup (Ideal.isHomogeneous_span_singleton _
            ⟨(d idx : ℤ), hf idx⟩)) hIr_succ).trans
            (quotSMulQuotientIdealIso (hf idx) (hIr r)).symm
        let e3 : gradedExtObj V k QJ ((Qr r).shiftObj (d idx)) (c - (r + 1) + 1) ≅
            (gradedExtObj V k QJ (Qr r) (c - r)).shiftObj (d idx) :=
          (by rw [show c - (r + 1) + 1 = c - r from by omega]) ≪≫
            gradedExtObjRightShiftIso QJ (Qr r) (d idx) (c - r)
        have hsumSucc : sumDeg (r + 1) = sumDeg r + (d idx : ℤ) := by
          have h1 : (d idx : ℤ) = ∑ j : Fin c, if j = idx then (d j : ℤ) else 0 := by simp
          simp only [sumDeg, h1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : (j : ℕ) = r
          · obtain rfl : j = idx := Fin.ext hj; simp [idx]
          · simp [show j ≠ idx from fun h ↦ hj (congrArg Fin.val h),
              show (j : ℕ) < r + 1 ↔ (j : ℕ) < r from by omega]
        exact ⟨gradedExtIsoOfIsoRight QJ eQuot (c - (r + 1)) ≪≫
          gradedExtObjSuccOfSMulRegularIso QJ (Qr r) (hf idx) hreg_r hann_r (n := c - (r + 1))
            (subsingleton_gradedExtObj_of_prefix_regular hf hreg hJ hIJ r (by omega)) ≪≫
          e3 ≪≫ ((sh (d idx)).mapIso ePrev) ≪≫
          ((GradedModuleCat.shiftFunctorAddIso (mvPolynomialGrade V k) (sumDeg r) (d idx)).app
            _).trans (by rw [hsumSucc]; exact Iso.refl _)⟩
  have htake_c : Ir c = Ideal.ofList (List.ofFn f) := by
    dsimp only [Ir]; rw [List.take_of_length_le (by simp)]
  have hsumC : sumDeg c = ∑ i : Fin c, (d i : ℤ) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  let eBot : Qr 0 ≅ GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k) := by
    have hI0 : Ir 0 = ⊥ := by simp [Ir]
    refine GradedModuleCat.isoMk
      { toFun := Ideal.Quotient.lift (Ir 0) (RingHom.id R)
          (fun a ha ↦ by rw [hI0, Submodule.mem_bot] at ha; exact ha)
        invFun := Ideal.Quotient.mk (Ir 0), right_inv := fun _ ↦ rfl
        left_inv := fun x ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
        map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := fun r x ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl }
      fun p x ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ir 0) x
    change Ideal.Quotient.mk (Ir 0) a ∈ (Qr 0).grading.piece p ↔
      a ∈ (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)).grading.piece p
    rw [mem_quotientIdealGrading_piece_iff, InternalGrading.ofDecomposition_piece]
    exact ⟨fun ⟨b, hb, hmk⟩ ↦ by
      have hsub := Ideal.Quotient.eq.mp hmk; rw [hI0, Submodule.mem_bot, sub_eq_zero] at hsub
      rwa [← hsub], fun ha ↦ ⟨a, ha, rfl⟩⟩
  let dDiff : ℤ := (Fintype.card V : ℤ) - ∑ i : Fin c, (d i : ℤ)
  let eTop' : gradedExtObj V k QJ (Qr c) 0 ≅
      (gradedExtObj V k QJ (Qr 0) c).shiftObj (sumDeg c) := by
    simpa only [Nat.sub_self] using (hstep c le_rfl).some
  exact (gradedExtObjRightShiftIso QJ (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k))
      (Fintype.card V : ℤ) c).trans ((sh _).mapIso (gradedExtIsoOfIsoRight QJ eBot.symm c)) ≪≫
    eqToIso (congrArg (gradedExtObj V k QJ (Qr 0) c).shiftObj
      (by dsimp [dDiff]; rw [hsumC]; ring)) ≪≫
    ((GradedModuleCat.shiftFunctorAddIso (mvPolynomialGrade V k)
      (sumDeg c) dDiff).app _).symm ≪≫ ((sh dDiff).mapIso eTop'.symm) ≪≫
    ((sh _).mapIso ((gradedExtIsoOfIsoRight QJ
      (qIso (hIr c) (isHomogeneous_ofList_ofFn hf) htake_c) 0).trans
      (gradedExtObjZeroQuotientIsoSubquotient (isHomogeneous_ofList_ofFn hf) hJ)))

/-- **Complete-intersection graded canonical module**
(`\label{thm:graded-res-canonical-ci-colon}`(a)): for a homogeneous weakly regular sequence
`f : Fin c → MvPolynomial V k` of degrees `d : Fin c → ℕ` generating
`Ici := Ideal.ofList (List.ofFn f)`, `gradedCanonicalObj V k (quotientIdealObj V k Ici hIci) c`
is canonically isomorphic to `(quotientIdealObj V k Ici hIci).shiftObj (|V| - ∑ i, d i)`. -/
noncomputable def gradedCanonicalIsoQuotientShiftOfRegular {c : ℕ}
    {f : Fin c → MvPolynomial V k} {d : Fin c → ℕ}
    (hf : ∀ i, f i ∈ mvPolynomialGrade V k (d i))
    (hreg : IsWeaklyRegular (MvPolynomial V k) (List.ofFn f)) :
    gradedCanonicalObj V k (quotientIdealObj V k (Ideal.ofList (List.ofFn f))
        (isHomogeneous_ofList_ofFn hf)) c ≅
      (quotientIdealObj V k (Ideal.ofList (List.ofFn f))
        (isHomogeneous_ofList_ofFn hf)).shiftObj
        ((Fintype.card V : ℤ) - ∑ i : Fin c, (d i : ℤ)) := by
  let Ici := Ideal.ofList (List.ofFn f); let hIci := isHomogeneous_ofList_ofFn hf
  have hsub {K₁ K₂ : Ideal (MvPolynomial V k)} (hK₁ : K₁.IsHomogeneous _)
      (hK₂ : K₂.IsHomogeneous _) (h₁ : Ici ≤ K₁) (h₂ : Ici ≤ K₂) (h : K₁ = K₂) :
      subquotientIdealObj V k K₁ Ici hK₁ hIci h₁ ≅
        subquotientIdealObj V k K₂ Ici hK₂ hIci h₂ := by subst h; exact Iso.refl _
  let e2 := hsub (hIci.colon hIci) (Ideal.IsHomogeneous.top _)
    (fun _ ha ↦ Submodule.mem_colon.mpr fun p _ ↦ by
      rw [smul_eq_mul]; exact Ici.mul_mem_right p ha) le_top (Ideal.colon_set_self Ici)
  exact gradedCanonicalIsoColonOfRegular hf hreg hIci le_rfl ≪≫
    (GradedModuleCat.shiftFunctor (𝒜 := mvPolynomialGrade V k)
      ((Fintype.card V : ℤ) - ∑ i : Fin c, (d i : ℤ))).mapIso
      (e2 ≪≫ subquotientIdealTopIsoQuotient V k hIci)

end CompleteIntersectionColon

section
universe u
private theorem exists_polyBetti_zero_ne_zero_of_isPerfect {V k : Type u} [Field k] [Finite V]
    (B : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) B]
    {c : ℕ} (hperf : Module.IsPerfect (MvPolynomial V k) B)
    (hpd : polyPd B = (c : WithBot ℕ)) :
    ∃ j₀ : ℤ, polyBetti B 0 j₀ ≠ 0 := by
  have : Fintype V := Fintype.ofFinite V; let _ := mvPolynomialGradedAlgebra V k
  by_contra hall; push Not at hall
  have hω_pd := (isPerfect_gradedCanonicalObj B hperf hpd).2
  have hω_zero (i : ℕ) (j : ℤ) (hi : i ≥ c) :
      polyBetti (gradedCanonicalObj V k B c) i j = 0 := by
    rw [polyBetti_gradedCanonicalObj_of_isPerfect B hperf hpd i j]
    split_ifs with hle
    · obtain rfl : i = c := by omega
      rw [Nat.sub_self]; exact hall _
    · rfl
  cases c with
  | zero =>
      have hreg : polyReg (gradedCanonicalObj V k B 0) = ⊥ := le_bot_iff.mp <|
        (polyReg_le_withBot_iff _ ⊥).mpr fun i j _ ↦ hω_zero i j (Nat.zero_le i)
      rw [(polyPd_eq_bot_iff _).mpr ((polyReg_eq_bot_iff _).mp hreg)] at hω_pd
      exact WithBot.bot_ne_coe hω_pd
  | succ m =>
      have hle : polyPd (gradedCanonicalObj V k B (m + 1)) ≤ (m : WithBot ℕ) :=
        (polyPd_le_iff _ m).mpr fun i hi j ↦ hω_zero i j hi
      rw [hω_pd] at hle; exact absurd (WithBot.coe_le_coe.mp hle) (Nat.not_succ_le_self m)
end

/-! ### 4. Graded doublings and mapping-cone Betti formulas -/

section GradedDoublings

universe u

variable (V k : Type u) [Field k] [Fintype V]

attribute [local instance] mvPolynomialGradedAlgebra

/-- A finitely generated graded `MvPolynomial V k`-module `A` is a **graded doubling** of `B` of
codimension `c` and shift `d` (`\label{def:graded-res-graded-ext-canonical}`(b)) if `B` is perfect
of `polyPd B = c` and `A` fits into a short exact sequence
`0 → (gradedCanonicalObj V k B c).shiftObj d → B → A → 0` in
`GradedModuleCat (mvPolynomialGrade V k)`. -/
def IsGradedDoubling (B A : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) B] (c : ℕ) (d : ℤ) : Prop :=
  Module.IsPerfect (MvPolynomial V k) B ∧
    polyPd B = (c : WithBot ℕ) ∧
    ∃ (ψ : (gradedCanonicalObj V k B c).shiftObj d ⟶ B) (π : B ⟶ A) (hcomp : ψ ≫ π = 0),
      (ShortComplex.mk ψ π hcomp).ShortExact

/-- Definitional expansion of `TauCeti.IsGradedDoubling`. -/
theorem isGradedDoubling_def (B A : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) B] (c : ℕ) (d : ℤ) :
    IsGradedDoubling V k B A c d = (Module.IsPerfect (MvPolynomial V k) B ∧
      polyPd B = (c : WithBot ℕ) ∧
      ∃ (ψ : (gradedCanonicalObj V k B c).shiftObj d ⟶ B) (π : B ⟶ A)
        (hcomp : ψ ≫ π = 0), (ShortComplex.mk ψ π hcomp).ShortExact) := rfl

variable {V k}

/-- Characterization of `TauCeti.IsGradedDoubling`. -/
@[simp, grind =]
theorem isGradedDoubling_iff (B A : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) B] (c : ℕ) (d : ℤ) :
    IsGradedDoubling V k B A c d ↔ Module.IsPerfect (MvPolynomial V k) B ∧
      polyPd B = (c : WithBot ℕ) ∧
      ∃ (ψ : (gradedCanonicalObj V k B c).shiftObj d ⟶ B) (π : B ⟶ A)
        (hcomp : ψ ≫ π = 0), (ShortComplex.mk ψ π hcomp).ShortExact := Iff.rfl

/-- In a graded doubling `IsGradedDoubling V k B A c d`, `B` is perfect over `MvPolynomial V k`. -/
theorem IsGradedDoubling.isPerfect {B A : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) B] {c : ℕ} {d : ℤ} (h : IsGradedDoubling V k B A c d) :
    Module.IsPerfect (MvPolynomial V k) B := h.1

/-- In a graded doubling `IsGradedDoubling V k B A c d`, `polyPd B = c`. -/
theorem IsGradedDoubling.polyPd_eq {B A : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) B] {c : ℕ} {d : ℤ} (h : IsGradedDoubling V k B A c d) :
    polyPd B = (c : WithBot ℕ) := h.2.1

/-- Every graded doubling `IsGradedDoubling V k B A c d` yields a short exact sequence
`0 → (gradedCanonicalObj V k B c).shiftObj d → B → A → 0`. -/
theorem IsGradedDoubling.exists_shortExact {B A : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) B] {c : ℕ} {d : ℤ} (h : IsGradedDoubling V k B A c d) :
    ∃ (ψ : (gradedCanonicalObj V k B c).shiftObj d ⟶ B) (π : B ⟶ A) (hcomp : ψ ≫ π = 0),
      (ShortComplex.mk ψ π hcomp).ShortExact := h.2.2

omit [Fintype V] in
private theorem shortExact_conj_iso
    {X₁' X₂' X₃' : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    {S : ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k))} (hS : S.ShortExact)
    (e₁ : X₁' ≅ S.X₁) (e₂ : X₂' ≅ S.X₂) (e₃ : X₃' ≅ S.X₃) :
    (ShortComplex.mk (e₁.hom ≫ S.f ≫ e₂.inv) (e₂.hom ≫ S.g ≫ e₃.inv) (by
      rw [Category.assoc, Category.assoc, ← Category.assoc e₂.inv, e₂.inv_hom_id,
        Category.id_comp, ← Category.assoc S.f, S.zero, zero_comp, comp_zero])).ShortExact := by
  have : Mono (e₁.hom ≫ S.f ≫ e₂.inv) := have := hS.mono_f; mono_comp _ _
  have : Epi (e₂.hom ≫ S.g ≫ e₃.inv) := have := hS.epi_g; epi_comp _ _
  refine { exact := GradedModuleCat.exact_iff.mpr fun y ↦ ?_ }
  rw [show ((e₂.hom ≫ S.g ≫ e₃.inv).hom y = 0 ↔ S.g.hom (e₂.hom.hom y) = 0) from
    ⟨fun h0 ↦ ((GradedModuleCat.isIso_iff_bijective e₃.inv).mp inferInstance).1
      (h0.trans (map_zero _).symm), fun h0 ↦ by
      change e₃.inv.hom (S.g.hom (e₂.hom.hom y)) = 0; rw [h0, map_zero]⟩,
    GradedModuleCat.exact_iff.mp hS.exact (e₂.hom.hom y)]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨e₁.inv.hom x, ?_⟩,
      fun ⟨x, hx⟩ ↦ ⟨e₁.hom.hom x, ?_⟩⟩
  · have h1 : e₁.hom.hom (e₁.inv.hom x) = x :=
      LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom e₁.inv_hom_id) x
    change e₂.inv.hom (S.f.hom (e₁.hom.hom (e₁.inv.hom x))) = y; rw [h1, hx]
    exact LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom e₂.hom_inv_id) y
  · rw [← hx]
    exact (LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom e₂.inv_hom_id) _).symm

/-- `IsGradedDoubling` is invariant under graded isomorphisms in both `B` and `A`. -/
theorem IsGradedDoubling.of_iso {B B' A A' : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) B] [Module.Finite (MvPolynomial V k) B']
    {c : ℕ} {d : ℤ} (h : IsGradedDoubling V k B A c d) (eB : B ≅ B') (eA : A ≅ A') :
    IsGradedDoubling V k B' A' c d := by
  obtain ⟨ψ, π, hcomp, hS⟩ := h.exists_shortExact
  exact ⟨((LinearEquiv.ofLinearMap eB.hom.hom eB.inv.hom
      (congrArg GradedModuleCat.Hom.hom eB.inv_hom_id)
      (congrArg GradedModuleCat.Hom.hom eB.hom_inv_id)).isPerfect_iff
      (R := MvPolynomial V k)).mp h.isPerfect,
    (polyPd_of_iso eB.symm).trans h.polyPd_eq, _, _, _, shortExact_conj_iso hS
      ((GradedModuleCat.shiftFunctor (𝒜 := mvPolynomialGrade V k) d).mapIso
        (gradedExtIsoOfIsoLeft eB (polyCanonicalRingObj V k) c)) eB.symm eA.symm⟩

/-- Homogeneous subquotient criterion for `IsGradedDoubling`
(`\label{def:graded-res-graded-ext-canonical}`(b)): for homogeneous ideals `J ≤ I`, if `R ⧸ J`
is perfect of `polyPd = c` and `I ⧸ J ≅ (gradedCanonicalObj V k (R ⧸ J) c).shiftObj d`, then
`IsGradedDoubling V k (R ⧸ J) (R ⧸ I) c d`. -/
theorem IsGradedDoubling.of_subquotientIso {J I : Ideal (MvPolynomial V k)}
    (hJ : J.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hJI : J ≤ I) {c : ℕ} {d : ℤ}
    (hperf : Module.IsPerfect (MvPolynomial V k) (quotientIdealObj V k J hJ))
    (hpd : polyPd (quotientIdealObj V k J hJ) = (c : WithBot ℕ))
    (e : subquotientIdealObj V k I J hI hJ hJI ≅
      (gradedCanonicalObj V k (quotientIdealObj V k J hJ) c).shiftObj d) :
    IsGradedDoubling V k (quotientIdealObj V k J hJ) (quotientIdealObj V k I hI) c d :=
  ⟨hperf, hpd, _, _, _,
    shortExact_conj_iso (subquotientIdealShortComplex_shortExact V k hI hJ hJI)
      e.symm (Iso.refl _) (Iso.refl _)⟩

/-- **Universal mapping-cone Betti upper bound for graded doublings**
(`\label{cor:graded-res-doubling-mapping-cone}`(a)): for every graded doubling
`IsGradedDoubling V k B A c d`, `i : ℕ`, and `j : ℤ`,
`polyBetti A i j ≤ polyBetti B i j +
  if i = 0 ∨ c + 1 < i then 0 else polyBetti B (c + 1 - i) (|V| + d - j)`. -/
theorem polyBetti_doubling_le {B A : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) B] [Module.Finite (MvPolynomial V k) A]
    {c : ℕ} {d : ℤ} (h : IsGradedDoubling V k B A c d) (i : ℕ) (j : ℤ) :
    polyBetti A i j ≤ polyBetti B i j +
      if i = 0 ∨ c + 1 < i then 0
      else polyBetti B (c + 1 - i) ((Fintype.card V : ℤ) + d - j) := by
  obtain ⟨hperf, hpd, ψ, π, hcomp, hS⟩ := h; let S := ShortComplex.mk ψ π hcomp
  let Y := ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ j).functor.obj
    (mvPolynomialResidueObj V k)
  have hfin (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
      [Module.Finite (MvPolynomial V k) M] (n : ℕ) : Module.Finite k (Ext.{u} M Y n) :=
    ((GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u} M
      (mvPolynomialResidueObj V k)).finiteLaurentSupport n).finiteDimensional j
  have := hfin A i; have := hfin B i
  let πMap : Ext.{u} A Y i →ₗ[k] Ext.{u} B Y i :=
    Ext.precompOfLinear (Ext.mk₀ π) k Y (zero_add i)
  cases i with
  | zero =>
      simp only [↓reduceIte, true_or, add_zero]; have : Epi S.g := hS.epi_g
      exact LinearMap.finrank_le_finrank_of_injective (f := πMap)
        (Ext.precomp_mk₀_injective_of_epi Y π)
  | succ m =>
      have := hfin ((gradedCanonicalObj V k B c).shiftObj d) m
      let δMap : Ext.{u} ((gradedCanonicalObj V k B c).shiftObj d) Y m →ₗ[k]
          Ext.{u} A Y (m + 1) := Ext.precompOfLinear hS.extClass k Y (Nat.one_add m)
      have hker_le : LinearMap.ker πMap ≤ LinearMap.range δMap := fun x hx ↦
        Ext.contravariant_sequence_exact₃ hS Y x hx (Nat.one_add m)
      have := LinearMap.finrank_range_add_finrank_ker πMap
      have := Submodule.finrank_le (LinearMap.range πMap)
      have := (Submodule.finrank_mono hker_le).trans (LinearMap.finrank_range_le δMap)
      have hcan : Module.finrank k (Ext.{u} ((gradedCanonicalObj V k B c).shiftObj d) Y m) =
          if m + 1 = 0 ∨ c + 1 < m + 1 then 0
          else polyBetti B (c + 1 - (m + 1)) ((Fintype.card V : ℤ) + d - j) := by
        change polyBetti ((gradedCanonicalObj V k B c).shiftObj d) m j = _
        rw [polyBetti_gradedCanonicalObj_shiftObj_of_isPerfect B hperf hpd d m j]
        by_cases hm : m ≤ c <;> simp [hm, show c + 1 < m + 1 ↔ ¬ m ≤ c from by omega]
      change Module.finrank k (Ext.{u} A Y (m + 1)) ≤
        Module.finrank k (Ext.{u} B Y (m + 1)) + _; omega

/-- In a graded doubling `IsGradedDoubling V k B A c d`, `polyBetti A i j = 0` for all `i > c + 1`.
-/
theorem polyBetti_doubling_eq_zero_of_gt {B A : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) B] [Module.Finite (MvPolynomial V k) A]
    {c : ℕ} {d : ℤ} (h : IsGradedDoubling V k B A c d) {i : ℕ} (hi : c + 1 < i) (j : ℤ) :
    polyBetti A i j = 0 := by
  have hle := polyBetti_doubling_le h i j
  rw [(polyPd_le_iff B c).mp h.polyPd_eq.le i (by omega) j,
    ite_eq_left_iff.mpr fun hnot ↦ (hnot (Or.inr hi)).elim, zero_add] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- **Exact mapping-cone Betti formula under vanishing `Ext` pullback**
(`\label{cor:graded-res-doubling-mapping-cone}`(b)): if the pullback along `ψ` on graded `Ext`
into `k` vanishes in all bidegrees, then
`polyBetti A i j = polyBetti B i j +
  if i = 0 ∨ c + 1 < i then 0 else polyBetti B (c + 1 - i) (|V| + d - j)`. -/
theorem polyBetti_doubling_of_precomp_eq_zero {B A : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) B] [Module.Finite (MvPolynomial V k) A]
    {c : ℕ} {d : ℤ} (hperf : Module.IsPerfect (MvPolynomial V k) B)
    (hpd : polyPd B = (c : WithBot ℕ))
    {ψ : (gradedCanonicalObj V k B c).shiftObj d ⟶ B} {π : B ⟶ A} {hcomp : ψ ≫ π = 0}
    (hS : (ShortComplex.mk ψ π hcomp).ShortExact)
    (hψ : ∀ (i : ℕ) (j : ℤ)
      (α : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) B
        (mvPolynomialResidueObj V k) i j), (Ext.mk₀ ψ).comp α (zero_add i) = 0)
    (i : ℕ) (j : ℤ) :
    polyBetti A i j = polyBetti B i j +
      if i = 0 ∨ c + 1 < i then 0
      else polyBetti B (c + 1 - i) ((Fintype.card V : ℤ) + d - j) := by
  have hform := polyBetti_eq_of_shortExact_precomp_eq_zero hS hψ i j
  rw [show polyBetti A i j = polyBetti B i j +
      if i = 0 then 0 else polyBetti ((gradedCanonicalObj V k B c).shiftObj d) (i - 1) j
      from hform]; congr 1
  cases i with
  | zero => simp
  | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, ↓reduceIte,
        Nat.add_sub_cancel, polyBetti_gradedCanonicalObj_shiftObj_of_isPerfect B hperf hpd d m j]
      by_cases hm : m ≤ c <;> simp [hm, show c + 1 < m + 1 ↔ ¬ m ≤ c from by omega]

/-- **Gorenstein Betti symmetry for exact graded doublings**
(`\label{cor:graded-res-doubling-mapping-cone}`(b)): under the hypotheses of
`polyBetti_doubling_of_precomp_eq_zero`, for all `i ≤ c + 1` and `j : ℤ`,
`polyBetti A i j = polyBetti A (c + 1 - i) (|V| + d - j)`. -/
theorem polyBetti_doubling_symm {B A : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) B] [Module.Finite (MvPolynomial V k) A]
    {c : ℕ} {d : ℤ} (hperf : Module.IsPerfect (MvPolynomial V k) B)
    (hpd : polyPd B = (c : WithBot ℕ))
    {ψ : (gradedCanonicalObj V k B c).shiftObj d ⟶ B} {π : B ⟶ A} {hcomp : ψ ≫ π = 0}
    (hS : (ShortComplex.mk ψ π hcomp).ShortExact)
    (hψ : ∀ (i : ℕ) (j : ℤ)
      (α : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) B
        (mvPolynomialResidueObj V k) i j), (Ext.mk₀ ψ).comp α (zero_add i) = 0)
    {i : ℕ} (hi : i ≤ c + 1) (j : ℤ) :
    polyBetti A i j = polyBetti A (c + 1 - i) ((Fintype.card V : ℤ) + d - j) := by
  rw [polyBetti_doubling_of_precomp_eq_zero hperf hpd hS hψ i j,
    polyBetti_doubling_of_precomp_eq_zero hperf hpd hS hψ (c + 1 - i)
      ((Fintype.card V : ℤ) + d - j)]
  by_cases hi0 : i = 0
  · subst hi0; simp [(polyPd_le_iff B c).mp hpd.le (c + 1) (Nat.lt_succ_self c)]
  · by_cases hic : i = c + 1
    · subst hic; simp [(polyPd_le_iff B c).mp hpd.le (c + 1) (Nat.lt_succ_self c)]
    · simp only [show ¬ (i = 0 ∨ c + 1 < i) from by omega,
        show ¬ (c + 1 - i = 0 ∨ c + 1 < c + 1 - i) from by omega, ↓reduceIte]
      rw [show c + 1 - (c + 1 - i) = i from by omega,
        show (Fintype.card V : ℤ) + d - ((Fintype.card V : ℤ) + d - j) = j from by omega,
        add_comm]

/-- **Projective dimension of an exact graded doubling**
(`\label{cor:graded-res-doubling-mapping-cone}`(b)): under the hypotheses of
`polyBetti_doubling_of_precomp_eq_zero`, `polyPd A = c + 1`. -/
theorem polyPd_doubling_eq {B A : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) B] [Module.Finite (MvPolynomial V k) A]
    {c : ℕ} {d : ℤ} (hperf : Module.IsPerfect (MvPolynomial V k) B)
    (hpd : polyPd B = (c : WithBot ℕ))
    {ψ : (gradedCanonicalObj V k B c).shiftObj d ⟶ B} {π : B ⟶ A} {hcomp : ψ ≫ π = 0}
    (hS : (ShortComplex.mk ψ π hcomp).ShortExact)
    (hψ : ∀ (i : ℕ) (j : ℤ)
      (α : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) B
        (mvPolynomialResidueObj V k) i j), (Ext.mk₀ ψ).comp α (zero_add i) = 0) :
    polyPd A = ((c + 1 : ℕ) : WithBot ℕ) := by
  refine le_antisymm ((polyPd_le_iff A (c + 1)).mpr fun i hi j ↦
      polyBetti_doubling_eq_zero_of_gt ⟨hperf, hpd, ψ, π, hcomp, hS⟩ hi j) ?_
  obtain ⟨j₀, hj₀⟩ := exists_polyBetti_zero_ne_zero_of_isPerfect B hperf hpd
  refine le_polyPd_of_polyBetti_ne_zero (i := c + 1) (j := (Fintype.card V : ℤ) + d - j₀) ?_
  rw [polyBetti_doubling_of_precomp_eq_zero hperf hpd hS hψ]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, lt_self_iff_false, or_self, ↓reduceIte,
    Nat.sub_self, sub_sub_cancel]; intro h0; exact hj₀ (by omega)

/-- **Bidegree-disjointness criterion for exact graded doublings**
(`\label{cor:graded-res-doubling-mapping-cone}`(c)(i)): if for every `i ≤ c` and `j : ℤ` either
`polyBetti B i j = 0` or `polyBetti B (c - i) (|V| + d - j) = 0`, then `A` satisfies the exact
mapping-cone Betti formula, Gorenstein Betti symmetry, and `polyPd A = c + 1`. -/
theorem polyBetti_doubling_of_disjoint_betti {B A : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) B] [Module.Finite (MvPolynomial V k) A]
    {c : ℕ} {d : ℤ} (h : IsGradedDoubling V k B A c d)
    (hdisj : ∀ (i : ℕ) (j : ℤ), i ≤ c →
      polyBetti B i j = 0 ∨ polyBetti B (c - i) ((Fintype.card V : ℤ) + d - j) = 0) :
    (∀ (i : ℕ) (j : ℤ), polyBetti A i j = polyBetti B i j +
      if i = 0 ∨ c + 1 < i then 0
      else polyBetti B (c + 1 - i) ((Fintype.card V : ℤ) + d - j)) ∧
    (∀ (i : ℕ), i ≤ c + 1 → ∀ (j : ℤ),
      polyBetti A i j = polyBetti A (c + 1 - i) ((Fintype.card V : ℤ) + d - j)) ∧
    polyPd A = ((c + 1 : ℕ) : WithBot ℕ) := by
  obtain ⟨hperf, hpd, ψ, π, hcomp, hS⟩ := h
  have hψ : ∀ (i : ℕ) (j : ℤ)
      (α : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) B
        (mvPolynomialResidueObj V k) i j), (Ext.mk₀ ψ).comp α (zero_add i) = 0 := by
    intro i j α
    have hω_zero (hω0 : polyBetti ((gradedCanonicalObj V k B c).shiftObj d) i j = 0) :
        (Ext.mk₀ ψ).comp α (zero_add i) = 0 :=
      @Subsingleton.elim _ ((polyBetti_eq_zero_iff _ i j).mp hω0) _ 0
    by_cases hi : i ≤ c
    · rcases hdisj i j hi with hB0 | hC0
      · have := (polyBetti_eq_zero_iff B i j).mp hB0
        rw [Subsingleton.elim α 0, Ext.comp_zero]
      · exact hω_zero (by
          rw [polyBetti_gradedCanonicalObj_shiftObj_of_isPerfect B hperf hpd d i j]; simp [hi, hC0])
    · exact hω_zero (by
        rw [polyBetti_gradedCanonicalObj_shiftObj_of_isPerfect B hperf hpd d i j]; simp [hi])
  exact ⟨polyBetti_doubling_of_precomp_eq_zero hperf hpd hS hψ,
    fun _ hi j ↦ polyBetti_doubling_symm hperf hpd hS hψ hi j,
    polyPd_doubling_eq hperf hpd hS hψ⟩

/-- **Linear-form containment criterion for graded doublings**
(`\label{cor:graded-res-doubling-mapping-cone}`(c)(ii)): for homogeneous ideals `J ≤ I`, if
`R ⧸ J` is perfect of `polyPd = c`, `I ⧸ J ≅ (gradedCanonicalObj V k (R ⧸ J) c).shiftObj d`,
and there exists positive-degree `u ∈ mvPolynomialGrade V k q` (`0 < q`) with `J.colon {u} = J`
and `I ≤ J ⊔ Ideal.span {u}`, then `IsGradedDoubling V k (R ⧸ J) (R ⧸ I) c d` holds with the
exact mapping-cone Betti formula, Gorenstein Betti symmetry, and `polyPd (R ⧸ I) = c + 1`. -/
theorem polyBetti_doubling_of_le_sup_span_singleton {J I : Ideal (MvPolynomial V k)}
    (hJ : J.IsHomogeneous (mvPolynomialGrade V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hJI : J ≤ I) {c : ℕ} {d : ℤ}
    (hperf : Module.IsPerfect (MvPolynomial V k) (quotientIdealObj V k J hJ))
    (hpd : polyPd (quotientIdealObj V k J hJ) = (c : WithBot ℕ))
    (e : subquotientIdealObj V k I J hI hJ hJI ≅
      (gradedCanonicalObj V k (quotientIdealObj V k J hJ) c).shiftObj d)
    {q : ℤ} (hq : 0 < q) {u : MvPolynomial V k} (hu : u ∈ mvPolynomialGrade V k q)
    (hcol : J.colon ({u} : Set (MvPolynomial V k)) = J)
    (hI_le : I ≤ J ⊔ Ideal.span {u}) :
    IsGradedDoubling V k (quotientIdealObj V k J hJ) (quotientIdealObj V k I hI) c d ∧
    (∀ (i : ℕ) (j : ℤ),
      polyBetti (quotientIdealObj V k I hI) i j =
        polyBetti (quotientIdealObj V k J hJ) i j +
          if i = 0 ∨ c + 1 < i then 0
          else polyBetti (quotientIdealObj V k J hJ) (c + 1 - i)
            ((Fintype.card V : ℤ) + d - j)) ∧
    (∀ (i : ℕ), i ≤ c + 1 → ∀ (j : ℤ),
      polyBetti (quotientIdealObj V k I hI) i j =
        polyBetti (quotientIdealObj V k I hI) (c + 1 - i) ((Fintype.card V : ℤ) + d - j)) ∧
    polyPd (quotientIdealObj V k I hI) = ((c + 1 : ℕ) : WithBot ℕ) := by
  let QJ := quotientIdealObj V k J hJ; let QI := quotientIdealObj V k I hI
  let Sub := subquotientIdealObj V k I J hI hJ hJI
  let ψ : (gradedCanonicalObj V k QJ c).shiftObj d ⟶ QJ :=
    e.inv ≫ subquotientIdealι V k I J hI hJ hJI
  let π : QJ ⟶ QI := quotientFactorHom V k hJ hI hJI
  have hcomp : ψ ≫ π = 0 := by
    rw [Category.assoc, subquotientIdealι_comp_quotientFactorHom, comp_zero]
  have hS : (ShortComplex.mk ψ π hcomp).ShortExact :=
    shortExact_conj_iso (subquotientIdealShortComplex_shortExact V k hI hJ hJI)
      e.symm (Iso.refl QJ) (Iso.refl QI)
  have hreg : IsSMulRegular QJ u := (isSMulRegular_quotientIdealObj_iff hJ).mpr hcol
  have hdiv (x : Sub) : ∃ y : QJ, u • y = (subquotientIdealι V k I J hI hJ hJI).hom x := by
    obtain ⟨a, ha, rfl⟩ := exists_subquotientIdealMk V k hI hJ hJI x
    obtain ⟨b, hbJ, c', hc', hab⟩ := Submodule.mem_sup.mp (hI_le ha)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hc'; refine ⟨Ideal.Quotient.mk J r, ?_⟩
    rw [hom_subquotientIdealι_subquotientIdealMk, ← hab]
    change Ideal.Quotient.mk J (u * r) = Ideal.Quotient.mk J (b + u * r)
    exact (Ideal.Quotient.eq.mpr (by simpa [sub_eq_add_neg] using J.neg_mem hbJ)).symm
  let σ := smulHom QJ hu
  let τLin : Sub →ₗ[MvPolynomial V k] QJ.shiftObj q :=
    (LinearEquiv.ofInjective σ.hom hreg).symm.toLinearMap.comp
      ((subquotientIdealι V k I J hI hJ hJI).hom.codRestrict (LinearMap.range σ.hom)
        fun x ↦ (hdiv x).elim fun y hy ↦ ⟨y, hy⟩)
  have hστ (x : Sub) : σ.hom (τLin x) = (subquotientIdealι V k I J hI hJ hJI).hom x :=
    congrArg Subtype.val (LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective σ.hom hreg) _)
  have hτ_hom :
      LinearMap.IsHomogeneous τLin Sub.grading.piece (QJ.shiftObj q).grading.piece 0 := by
    classical
    refine LinearMap.isHomogeneous_def.mpr fun p x hx ↦ ?_
    rw [add_zero, GradedModuleCat.mem_shiftObj_piece_iff]
    have hxι := (mem_subquotientIdealObj_piece_iff V k x).mp hx
    let y : QJ := τLin x; let dEquiv := DirectSum.decomposeAddEquiv QJ.grading.piece
    let dec := dEquiv y
    have hsum : y = ∑ r ∈ dec.support, (dec r : QJ) :=
      (DirectSum.sum_support_decompose QJ.grading.piece y).symm
    have hcomp_zero (r : ℤ) (hsup : r ∈ dec.support) (hr : r ≠ p - q) : (dec r : QJ) = 0 := by
      have hu_sum : (subquotientIdealι V k I J hI hJ hJI).hom x =
          ∑ r' ∈ dec.support, σ.hom (dec r' : QJ) := by
        rw [← hστ x]; change σ.hom y = _; conv_lhs => rw [hsum]; exact map_sum σ.hom _ _
      have hmem (r' : ℤ) : σ.hom (dec r' : QJ) ∈ QJ.grading.piece (q + r') :=
        SetLike.GradedSMul.smul_mem hu (dec r').2
      have hzero_val :
          (∑ r' ∈ dec.support, (dEquiv (σ.hom (dec r' : QJ)) (q + r) : QJ)) = 0 := by
        rw [← Submodule.coe_sum, ← DirectSum.sum_apply,
          ← map_sum dEquiv _ dec.support, ← hu_sum]
        exact DirectSum.decompose_of_mem_ne QJ.grading.piece hxι (by omega)
      have hsingle : (∑ r' ∈ dec.support, (dEquiv (σ.hom (dec r' : QJ)) (q + r) : QJ)) =
          σ.hom (dec r : QJ) :=
        (Finset.sum_eq_single r (fun r' _ hr' ↦
          DirectSum.decompose_of_mem_ne QJ.grading.piece (hmem r') (by omega))
          (fun habs ↦ absurd hsup habs)).trans
          (DirectSum.decompose_of_mem_same QJ.grading.piece (hmem r))
      rw [hsingle] at hzero_val; exact hreg (hzero_val.trans (smul_zero u).symm)
    have hy_eq : y = (dec (p - q) : QJ) := by
      by_cases hpq : p - q ∈ dec.support
      · exact hsum.trans (Finset.sum_eq_single (p - q) hcomp_zero (fun habs ↦ absurd hpq habs))
      · rw [DFinsupp.notMem_support_iff.mp hpq, ZeroMemClass.coe_zero, hsum]
        exact Finset.sum_eq_zero fun r hr ↦ hcomp_zero r hr fun heq ↦ hpq (heq ▸ hr)
    change y ∈ QJ.grading.piece (p - q); rw [hy_eq]; exact (dec (p - q)).2
  let τ : Sub ⟶ QJ.shiftObj q := GradedModuleCat.ofHom τLin hτ_hom
  have hfac : e.inv ≫ τ ≫ σ = ψ :=
    congrArg (e.inv ≫ ·) (GradedModuleCat.hom_ext <| LinearMap.ext hστ)
  have hψ (i : ℕ) (j : ℤ)
      (α : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) QJ
        (mvPolynomialResidueObj V k) i j) : (Ext.mk₀ ψ).comp α (zero_add i) = 0 := by
    have h0 : (Ext.mk₀ σ).comp α (zero_add i) = 0 := precomp_smul_eq_zero_on_ext hq hu i j α
    rw [← hfac, ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc _ _ _ (zero_add 0) (zero_add i) (zero_add i),
      Ext.comp_assoc _ _ _ (zero_add 0) (zero_add i) (zero_add i), h0, Ext.comp_zero, Ext.comp_zero]
  exact ⟨⟨hperf, hpd, ψ, π, hcomp, hS⟩,
    polyBetti_doubling_of_precomp_eq_zero hperf hpd hS hψ,
    fun _ hi j ↦ polyBetti_doubling_symm hperf hpd hS hψ hi j,
    polyPd_doubling_eq hperf hpd hS hψ⟩

end GradedDoublings

/-! ### 5. Concrete `[Nontrivial]` and hypothesis-sharpness witnesses over `ℚ` -/

section Witnesses

attribute [local instance] mvPolynomialGradedAlgebra

private noncomputable def quotientIdealIsoOfEq {V k : Type} [CommRing k]
    {I₁ I₂ : Ideal (MvPolynomial V k)} (h₁ : I₁.IsHomogeneous (mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (mvPolynomialGrade V k)) (h : I₁ = I₂) :
    quotientIdealObj V k I₁ h₁ ≅ quotientIdealObj V k I₂ h₂ := by
  subst h; exact Iso.refl _

private theorem biprod_total_apply {V k : Type} [CommRing k]
    (M₁ M₂ : GradedModuleCat (mvPolynomialGrade V k)) (z : (M₁ ⊞ M₂).carrier) :
    (biprod.inl : M₁ ⟶ M₁ ⊞ M₂).hom ((biprod.fst : M₁ ⊞ M₂ ⟶ M₁).hom z) +
      (biprod.inr : M₂ ⟶ M₁ ⊞ M₂).hom
        ((biprod.snd : M₁ ⊞ M₂ ⟶ M₂).hom z) = z := by
  simpa only [GradedModuleCat.hom_add, GradedModuleCat.hom_comp, GradedModuleCat.hom_id,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] using
    LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom (biprod.total :
      (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 _)) z

private noncomputable def gradedExtObjBiprodIso {V k : Type} [Field k] [Finite V]
    (M₁ M₂ W : GradedModuleCat (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M₁] [Module.Finite (MvPolynomial V k) M₂] (c : ℕ) :
    gradedExtObj V k (M₁ ⊞ M₂) W c ≅
      gradedExtObj V k M₁ W c ⊞ gradedExtObj V k M₂ W c := by
  let p₁ := gradedExtPrecomp (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) W c
  let p₂ := gradedExtPrecomp (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) W c
  let i₁ := gradedExtPrecomp (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) W c
  let i₂ := gradedExtPrecomp (biprod.snd : M₁ ⊞ M₂ ⟶ M₂) W c
  have hcomp {A B C : GradedModuleCat (mvPolynomialGrade V k)}
      [Module.Finite (MvPolynomial V k) A] [Module.Finite (MvPolynomial V k) B]
      [Module.Finite (MvPolynomial V k) C] (f : A ⟶ B) (g : B ⟶ C) :
      gradedExtPrecomp (f ≫ g) W c = gradedExtPrecomp g W c ≫ gradedExtPrecomp f W c :=
    GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      let x' : Ext (GradedModuleCat.toModuleCat.obj C) (GradedModuleCat.toModuleCat.obj W) c := x
      change (Ext.mk₀ (GradedModuleCat.toModuleCat.map (f ≫ g))).comp x' (zero_add c) = _
      rw [CategoryTheory.Functor.map_comp, ← Ext.mk₀_comp_mk₀,
        Ext.comp_assoc _ _ _ (zero_add 0) (zero_add c) (zero_add c)]; rfl
  have hid {A : GradedModuleCat (mvPolynomialGrade V k)}
      [Module.Finite (MvPolynomial V k) A] : gradedExtPrecomp (𝟙 A) W c = 𝟙 _ :=
    GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      let x' : Ext (GradedModuleCat.toModuleCat.obj A) (GradedModuleCat.toModuleCat.obj W) c := x
      change (Ext.mk₀ (GradedModuleCat.toModuleCat.map (𝟙 A))).comp x' (zero_add c) = x'
      rw [CategoryTheory.Functor.map_id, Ext.mk₀_id_comp]
  have hzero {A B : GradedModuleCat (mvPolynomialGrade V k)}
      [Module.Finite (MvPolynomial V k) A] [Module.Finite (MvPolynomial V k) B] :
      gradedExtPrecomp (0 : A ⟶ B) W c = 0 :=
    GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      let x' : Ext (GradedModuleCat.toModuleCat.obj B) (GradedModuleCat.toModuleCat.obj W) c := x
      change (Ext.mk₀ (GradedModuleCat.toModuleCat.map (0 : A ⟶ B))).comp x' (zero_add c) = 0
      rw [CategoryTheory.Functor.map_zero, Ext.mk₀_zero, Ext.zero_comp]
  refine { hom := biprod.lift p₁ p₂, inv := biprod.desc i₁ i₂
           hom_inv_id := ?_, inv_hom_id := ?_ }
  · rw [biprod.lift_desc]; apply GradedModuleCat.hom_ext; ext x
    let x' : Ext (GradedModuleCat.toModuleCat.obj (M₁ ⊞ M₂))
      (GradedModuleCat.toModuleCat.obj W) c := x
    have hL : (p₁ ≫ i₁).hom x = (Ext.mk₀ (GradedModuleCat.toModuleCat.map
        (biprod.fst ≫ biprod.inl))).comp x' (zero_add c) := by rw [← hcomp]; rfl
    have hR : (p₂ ≫ i₂).hom x = (Ext.mk₀ (GradedModuleCat.toModuleCat.map
        (biprod.snd ≫ biprod.inr))).comp x' (zero_add c) := by rw [← hcomp]; rfl
    have hsum : (Ext.mk₀ (GradedModuleCat.toModuleCat.map (biprod.fst ≫ biprod.inl))).comp x'
          (zero_add c) + (Ext.mk₀ (GradedModuleCat.toModuleCat.map
            (biprod.snd ≫ biprod.inr))).comp x' (zero_add c) = x' := by
      rw [← Ext.add_comp, ← Ext.mk₀_add, ← CategoryTheory.Functor.map_add, biprod.total,
        CategoryTheory.Functor.map_id, Ext.mk₀_id_comp]
    exact (congrArg₂ (· + ·) hL hR).trans hsum
  · apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
      simp [i₁, i₂, p₁, p₂, ← hcomp, hid, hzero]

private theorem weaklyRegular_pow_last {R : Type} [CommRing R] {rs : List R} {a : R}
    (h : IsWeaklyRegular R (rs ++ [a])) (t : ℕ) : IsWeaklyRegular R (rs ++ [a ^ t]) := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at h ⊢
  exact ⟨h.1, h.2.pow t⟩

private theorem regular_ci_data {V : Type} [Finite V] {c : ℕ}
    {f : Fin c → MvPolynomial V ℚ} {d : Fin c → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hf : ∀ i, f i ∈ mvPolynomialGrade V ℚ (d i))
    (hreg : IsWeaklyRegular (MvPolynomial V ℚ) (List.ofFn f))
    {J : Ideal (MvPolynomial V ℚ)} (hJ : J.IsHomogeneous (mvPolynomialGrade V ℚ))
    (hJ_eq : Ideal.ofList (List.ofFn f) = J) :
    Module.IsPerfect (MvPolynomial V ℚ) (quotientIdealObj V ℚ J hJ) ∧
    polyPd (quotientIdealObj V ℚ J hJ) = (c : WithBot ℕ) ∧
    polyBetti (quotientIdealObj V ℚ J hJ) 0 0 = 1 := by
  have : Fintype V := Fintype.ofFinite V
  have hsp : Ideal.span (Set.range f) = J := by rw [← ideal_ofList_ofFn, hJ_eq]
  have e := quotientIdealIsoOfEq hJ (by rw [hsp]; exact hJ) hsp.symm
  have h00 : polyBetti (quotientIdealObj V ℚ (Ideal.span (Set.range f))
      (by rw [hsp]; exact hJ)) 0 0 = 1 := by
    rw [polyBetti_quotientIdealObj_of_isWeaklyRegular hd hf hreg _ 0 0, Finset.card_eq_one]
    exact ⟨⟨∅, by simp⟩, Finset.ext fun s ↦ by
      simp [Subtype.ext_iff, Finset.card_eq_zero.mp (Set.powersetCard.card_eq s)]⟩
  exact ⟨Ideal.isPerfect_iff_isPerfect_quotient.mp (hJ_eq ▸ Ideal.isPerfect_ofList_of_isRegular
      ((isRegular_iff_isWeaklyRegular_mvPolynomialGrade fun g hg ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg; exact ⟨d i, hd i, hf i⟩).mpr hreg)),
    (polyPd_of_iso e).trans (polyPd_quotientIdealObj_of_isWeaklyRegular hd hf hreg _),
    (polyBetti_of_iso e 0 0).trans h00⟩

private noncomputable def regular_ci_canonicalIso {V : Type} [Fintype V] {c : ℕ}
    {f : Fin c → MvPolynomial V ℚ} {d : Fin c → ℕ}
    (hf : ∀ i, f i ∈ mvPolynomialGrade V ℚ (d i))
    (hreg : IsWeaklyRegular (MvPolynomial V ℚ) (List.ofFn f))
    {J : Ideal (MvPolynomial V ℚ)} (hJ : J.IsHomogeneous (mvPolynomialGrade V ℚ))
    (hJ_eq : Ideal.ofList (List.ofFn f) = J) :
    gradedCanonicalObj V ℚ (quotientIdealObj V ℚ J hJ) c ≅
      (quotientIdealObj V ℚ J hJ).shiftObj
        ((Fintype.card V : ℤ) - ∑ i : Fin c, (d i : ℤ)) :=
  let hIso := quotientIdealIsoOfEq (isHomogeneous_ofList_ofFn hf) hJ hJ_eq
  gradedExtIsoOfIsoLeft hIso (polyCanonicalRingObj V ℚ) c ≪≫
    gradedCanonicalIsoQuotientShiftOfRegular hf hreg ≪≫
    ((GradedModuleCat.shiftFunctor (𝒜 := mvPolynomialGrade V ℚ)
      ((Fintype.card V : ℤ) - ∑ i : Fin c, (d i : ℤ))).mapIso hIso)

/-- **Concrete `[Nontrivial]` graded doubling witness over `ℚ`**: in `MvPolynomial (Fin 3) ℚ`,
`J = Ideal.span {X 1 ^ 2, X 2 ^ 3}` is a codimension-`2` complete intersection with
`ω_{R/J} ≅ (R/J)(-2)`, and `I = Ideal.span {X 0 - X 1, X 1 ^ 2, X 2 ^ 3}` is a graded doubling of
`J` of shift `3` via `X 0 - X 1`, giving `Nontrivial (R/I)`, `polyPd (R/I) = 3`,
`polyBetti (R/I) 3 6 = 1`, and the exact mapping-cone Betti formula. -/
theorem witness_gradedDoubling_finThree_rat :
    ∃ (J I : Ideal (MvPolynomial (Fin 3) ℚ))
      (hJ : J.IsHomogeneous (mvPolynomialGrade (Fin 3) ℚ))
      (hI : I.IsHomogeneous (mvPolynomialGrade (Fin 3) ℚ)),
      J = Ideal.span {MvPolynomial.X 1 ^ 2, MvPolynomial.X 2 ^ 3} ∧
      I = Ideal.span
        {MvPolynomial.X 0 - MvPolynomial.X 1, MvPolynomial.X 1 ^ 2, MvPolynomial.X 2 ^ 3} ∧
      Nontrivial (quotientIdealObj (Fin 3) ℚ I hI) ∧
      IsGradedDoubling (Fin 3) ℚ
        (quotientIdealObj (Fin 3) ℚ J hJ) (quotientIdealObj (Fin 3) ℚ I hI) 2 3 ∧
      polyPd (quotientIdealObj (Fin 3) ℚ I hI) = 3 ∧
      polyBetti (quotientIdealObj (Fin 3) ℚ I hI) 3 6 = 1 := by
  let R := MvPolynomial (Fin 3) ℚ
  let x : R := MvPolynomial.X 0; let y : R := MvPolynomial.X 1; let z : R := MvPolynomial.X 2
  have hy2 : y ^ 2 ∈ mvPolynomialGrade (Fin 3) ℚ (2 : ℕ) := by
    simpa [nsmul_eq_mul] using SetLike.pow_mem_graded 2 (X_mem_mvPolynomialGrade_one (Fin 3) ℚ 1)
  have hz3 : z ^ 3 ∈ mvPolynomialGrade (Fin 3) ℚ (3 : ℕ) := by
    simpa [nsmul_eq_mul] using SetLike.pow_mem_graded 3 (X_mem_mvPolynomialGrade_one (Fin 3) ℚ 2)
  have hxy1 : x - y ∈ mvPolynomialGrade (Fin 3) ℚ 1 :=
    sub_mem (X_mem_mvPolynomialGrade_one (Fin 3) ℚ 0) (X_mem_mvPolynomialGrade_one (Fin 3) ℚ 1)
  have hxyz : IsWeaklyRegular R [z, x, y] := by
    simpa using MvPolynomial.isWeaklyRegular_map_X (R := ℚ) [(2 : Fin 3), 0, 1] (by decide)
  have hrot {a b c : R} {da db dc : ℕ} (ha : a ∈ mvPolynomialGrade (Fin 3) ℚ da)
      (hda : 1 ≤ da) (hb : b ∈ mvPolynomialGrade (Fin 3) ℚ db) (hdb : 1 ≤ db)
      (hc : c ∈ mvPolynomialGrade (Fin 3) ℚ dc) (hdc : 1 ≤ dc)
      (h : IsWeaklyRegular R [a, b, c]) : IsWeaklyRegular R [b, c, a] :=
    isWeaklyRegular_of_perm_mvPolynomialGrade h
      (List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _)))
      fun g hg ↦ by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨da, hda, ha⟩
        · rcases List.mem_cons.mp hg with rfl | hg <;>
            [exact ⟨db, hdb, hb⟩; exact ⟨dc, hdc, List.mem_singleton.mp hg ▸ hc⟩]
  have h2 := hrot (X_mem_mvPolynomialGrade_one (Fin 3) ℚ 2) le_rfl
    (X_mem_mvPolynomialGrade_one (Fin 3) ℚ 0) le_rfl hy2 (by decide)
    (weaklyRegular_pow_last (rs := [z, x]) hxyz 2)
  have hreg_all := hrot (X_mem_mvPolynomialGrade_one (Fin 3) ℚ 0) le_rfl hy2 (by decide) hz3
    (by decide) (weaklyRegular_pow_last (rs := [x, y ^ 2]) h2 3)
  have hreg_app := (isWeaklyRegular_append_iff R [y ^ 2, z ^ 3] [x]).mp hreg_all
  let f : Fin 2 → R := ![y ^ 2, z ^ 3]; let d : Fin 2 → ℕ := ![2, 3]
  have hf : ∀ i, f i ∈ mvPolynomialGrade (Fin 3) ℚ (d i) := fun i ↦ by
    fin_cases i <;> [exact hy2; exact hz3]
  have hofList_f : List.ofFn f = [y ^ 2, z ^ 3] := by simp [f]
  let J : Ideal R := Ideal.span {y ^ 2, z ^ 3}; let I : Ideal R := Ideal.span {x - y, y ^ 2, z ^ 3}
  have hJ_eq : Ideal.ofList (List.ofFn f) = J := by
    rw [ideal_ofList_ofFn]; congr 1; ext p; simp [f, or_comm]
  have hJ := hJ_eq ▸ isHomogeneous_ofList_ofFn hf
  have hI : I.IsHomogeneous (mvPolynomialGrade (Fin 3) ℚ) := Ideal.homogeneous_span _ _
    fun p hp ↦ by
      rcases hp with rfl | rfl | rfl; exacts [⟨1, hxy1⟩, ⟨2, hy2⟩, ⟨3, hz3⟩]
  have hJI : J ≤ I := Ideal.span_le.mpr fun p hp ↦ by
    rcases hp with rfl | rfl <;> exact Ideal.subset_span (by simp)
  have hI_eq : I = J ⊔ Ideal.span {x - y} := by
    rw [← Ideal.span_union]; exact congrArg Ideal.span (by ext p; simp [Set.union_singleton])
  obtain ⟨hperfJ, hpdJ, hB00⟩ := regular_ci_data (fun i ↦ by fin_cases i <;> decide) hf
    (hofList_f ▸ hreg_app.1) hJ hJ_eq
  have hcol_x : J.colon ({x} : Set R) = J := (isSMulRegular_quotientIdealObj_iff hJ).mp <| by
    have h2' := hreg_app.2; rw [Ideal.smul_eq_mul, Ideal.mul_top] at h2'
    have hs := (isWeaklyRegular_singleton_iff _ x).mp h2'; rwa [← hofList_f, hJ_eq] at hs
  let sh (sgn : R) : Fin 3 → R | 0 => x + sgn | 1 => y | 2 => z
  let ev (sgn : R) := MvPolynomial.aeval (R := ℚ) (sh sgn)
  have hev_X (sgn : R) (i : Fin 3) : ev sgn (MvPolynomial.X i) = sh sgn i :=
    MvPolynomial.aeval_X _ i
  let τ : R ≃ₐ[ℚ] R := AlgEquiv.ofAlgHom (ev y) (ev (-y))
    (MvPolynomial.algHom_ext fun i ↦ by
      change ev y (ev (-y) (MvPolynomial.X i)) = MvPolynomial.X i
      rw [hev_X]; fin_cases i <;> simp [map_add, hev_X, sh, x, y, z])
    (MvPolynomial.algHom_ext fun i ↦ by
      change ev (-y) (ev y (MvPolynomial.X i)) = MvPolynomial.X i
      rw [hev_X]; fin_cases i <;> simp [map_add, hev_X, sh, x, y, z])
  have hmapJ : Ideal.map τ.toRingHom J = J := by
    change Ideal.map τ.toRingHom (Ideal.span {y ^ 2, z ^ 3}) = _
    rw [Ideal.map_span, Set.image_pair, map_pow, map_pow]
    change Ideal.span {ev y y ^ 2, ev y z ^ 3} = J; rw [hev_X y 1, hev_X y 2]
  have hcol_xy : J.colon ({x - y} : Set R) = J := by
    refine le_antisymm (fun g hg ↦ ?_) fun g hg ↦
      Submodule.mem_colon_singleton.mpr (by rw [smul_eq_mul]; exact J.mul_mem_right _ hg)
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hg
    have h1 : τ (g * (x - y)) ∈ J := hmapJ ▸ Ideal.mem_map_of_mem τ.toRingHom hg
    have hτxy : τ (x - y) = x := by
      change ev y (MvPolynomial.X 0 - MvPolynomial.X 1) = MvPolynomial.X 0
      rw [map_sub, hev_X, hev_X]; simp [sh, x, y]
    rw [map_mul, hτxy] at h1
    have hg' := Ideal.mem_map_of_mem τ.symm.toRingHom
      (hcol_x ▸ Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul] using h1))
    rw [← hmapJ, Ideal.map_map, show τ.symm.toRingHom.comp τ.toRingHom = RingHom.id _ from
      RingHom.ext τ.symm_apply_apply, Ideal.map_id] at hg'
    change τ.symm (τ g) ∈ J at hg'; rwa [τ.symm_apply_apply] at hg'
  let QJ := quotientIdealObj (Fin 3) ℚ J hJ
  let Sub := subquotientIdealObj (Fin 3) ℚ I J hI hJ hJI
  have hsub_iso : QJ.shiftObj 1 ≅ Sub := by
    let φ : QJ.shiftObj 1 ⟶ Sub := GradedModuleCat.ofHom
      { toFun := fun q ↦ ⟨(x - y) • q, by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) q
          exact (mem_ker_quotientFactorHom_iff (Fin 3) ℚ _).mpr
            (I.mul_mem_right a (Ideal.subset_span (Set.mem_insert _ _)))⟩
        map_add' _ _ := Subtype.ext (smul_add _ _ _)
        map_smul' _ _ := Subtype.ext (smul_comm _ _ _) }
      (LinearMap.isHomogeneous_def.mpr fun p q hq ↦ by
        rw [GradedModuleCat.mem_shiftObj_piece_iff] at hq
        rw [add_zero, mem_subquotientIdealObj_piece_iff]
        exact (by simpa [sub_add_cancel] using SetLike.GradedSMul.smul_mem hxy1 hq :
          (x - y) • q ∈ QJ.grading.piece p))
    refine @asIso _ _ _ _ φ ((GradedModuleCat.isIso_iff_bijective φ).mpr
      ⟨fun _ _ h ↦ ((isSMulRegular_quotientIdealObj_iff hJ).mpr hcol_xy)
          (congrArg Subtype.val h), fun s ↦ ?_⟩)
    obtain ⟨a, ha, rfl⟩ := exists_subquotientIdealMk (Fin 3) ℚ hI hJ hJI s
    obtain ⟨b, hbJ, c', hc', hab⟩ := Submodule.mem_sup.mp (hI_eq ▸ ha)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hc'
    refine ⟨Ideal.Quotient.mk J r, Subtype.ext ?_⟩
    change Ideal.Quotient.mk J ((x - y) * r) = Ideal.Quotient.mk J a; rw [← hab]
    exact Ideal.Quotient.eq.mpr (by simpa [sub_eq_add_neg] using J.neg_mem hbJ)
  have hcan_J : gradedCanonicalObj (Fin 3) ℚ QJ 2 ≅ QJ.shiftObj (-2) :=
    (regular_ci_canonicalIso hf (hofList_f ▸ hreg_app.1) hJ hJ_eq).trans (by
      rw [show (Fintype.card (Fin 3) : ℤ) - ∑ i : Fin 2, (d i : ℤ) = -2 from by decide])
  let eSub : Sub ≅ (gradedCanonicalObj (Fin 3) ℚ QJ 2).shiftObj 3 := hsub_iso.symm ≪≫
    (by rw [show (1 : ℤ) = (-2 : ℤ) + 3 from by decide]; exact Iso.refl _) ≪≫
    ((GradedModuleCat.shiftFunctorAddIso (mvPolynomialGrade (Fin 3) ℚ) (-2) 3).app QJ).symm ≪≫
    ((GradedModuleCat.shiftFunctor (𝒜 := mvPolynomialGrade (Fin 3) ℚ) 3).mapIso hcan_J.symm)
  obtain ⟨hdoub, hform, _, hpdI⟩ := polyBetti_doubling_of_le_sup_span_singleton hJ hI hJI
    hperfJ hpdJ eSub zero_lt_one hxy1 hcol_xy hI_eq.le
  exact ⟨J, I, hJ, hI, rfl, rfl, not_subsingleton_iff_nontrivial.mp fun hsub ↦
      WithBot.coe_ne_bot (hpdI.symm.trans ((polyPd_eq_bot_iff _).mpr hsub)), hdoub, hpdI, by
    rw [hform 3 6, (polyPd_le_iff QJ 2).mp hpdJ.le 3 (by decide) 6]; simp [hB00]⟩

/-- **Hypothesis-sharpness witness over `ℚ`** (`\label{cor:graded-res-doubling-mapping-cone}`):
without `ψ^* = 0` (or bidegree disjointness / ideal containment `I ≤ J ⊔ (u)`), a graded
doubling `0 → ω_B → B → A → 0` can satisfy strict inequality in `polyBetti_doubling_le`.
Over `MvPolynomial (Fin 2) ℚ`, `B = R/(x^2) ⊞ R/(x)` is perfect of `polyPd = 1` and
`A = R/(x, y)` is a nontrivial graded doubling of `B` of codimension `1` and shift `0` with
`polyBetti A 0 0 = 1 < 2 = polyBetti B 0 0 + 0`. -/
theorem witness_gradedDoubling_precomp_nonzero_sharp_rat :
    ∃ (I₁ I₂ M : Ideal (MvPolynomial (Fin 2) ℚ))
      (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade (Fin 2) ℚ))
      (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade (Fin 2) ℚ))
      (hM : M.IsHomogeneous (mvPolynomialGrade (Fin 2) ℚ)),
      let B := quotientIdealObj (Fin 2) ℚ I₁ hI₁ ⊞ quotientIdealObj (Fin 2) ℚ I₂ hI₂
      let A := quotientIdealObj (Fin 2) ℚ M hM
      I₁ = Ideal.span {MvPolynomial.X 0 ^ 2} ∧ I₂ = Ideal.span {MvPolynomial.X 0} ∧
      M = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} ∧ Nontrivial A ∧
      IsGradedDoubling (Fin 2) ℚ B A 1 0 ∧ polyBetti A 0 0 = 1 ∧ polyBetti B 0 0 = 2 ∧
      polyBetti A 0 0 < polyBetti B 0 0 +
        if (0 : ℕ) = 0 ∨ 1 + 1 < (0 : ℕ) then 0
        else polyBetti B (1 + 1 - 0) ((Fintype.card (Fin 2) : ℤ) + 0 - 0) := by
  let R := MvPolynomial (Fin 2) ℚ; let x : R := MvPolynomial.X 0; let y : R := MvPolynomial.X 1
  have hx1 := X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0
  have hy1 := X_mem_mvPolynomialGrade_one (Fin 2) ℚ 1
  have hx2 : x ^ 2 ∈ mvPolynomialGrade (Fin 2) ℚ (2 : ℕ) := by
    simpa [nsmul_eq_mul] using SetLike.pow_mem_graded 2 hx1
  have hxy : IsWeaklyRegular R [x, y] := by
    simpa using MvPolynomial.isWeaklyRegular_map_X (R := ℚ) [(0 : Fin 2), 1] (by decide)
  have hx_reg : IsWeaklyRegular R (List.ofFn ![x]) := by
    simpa using ((isWeaklyRegular_cons_iff R x [y]).mp hxy).1
  have hx2_reg : IsWeaklyRegular R (List.ofFn ![x ^ 2]) := by
    simpa [isWeaklyRegular_singleton_iff] using
      ((isWeaklyRegular_singleton_iff R x).mp hx_reg).pow 2
  let fM : Fin 2 → R := ![x, y]; let dM : Fin 2 → ℕ := ![1, 1]
  have hfM (i : Fin 2) : fM i ∈ mvPolynomialGrade (Fin 2) ℚ (dM i) := by
    fin_cases i <;> [exact hx1; exact hy1]
  let I₁ : Ideal R := Ideal.span {x ^ 2}; let I₂ : Ideal R := Ideal.span {x}
  let M : Ideal R := Ideal.span {x, y}
  have hM_eq : Ideal.ofList (List.ofFn fM) = M := by
    rw [ideal_ofList_ofFn]; congr 1; ext p; simp [fM, or_comm]
  have hI₁ : I₁.IsHomogeneous (mvPolynomialGrade (Fin 2) ℚ) :=
    Ideal.isHomogeneous_span_singleton _ ⟨2, hx2⟩
  have hI₂ : I₂.IsHomogeneous (mvPolynomialGrade (Fin 2) ℚ) :=
    Ideal.isHomogeneous_span_singleton _ ⟨1, hx1⟩
  have hM := hM_eq ▸ isHomogeneous_ofList_ofFn hfM
  let Q₁ := quotientIdealObj (Fin 2) ℚ I₁ hI₁
  let Q₂ := quotientIdealObj (Fin 2) ℚ I₂ hI₂
  let A := quotientIdealObj (Fin 2) ℚ M hM; let B := Q₁ ⊞ Q₂
  have hI₁_eq : Ideal.ofList (List.ofFn ![x ^ 2]) = I₁ := by simp [Ideal.ofList, I₁]
  have hI₂_eq : Ideal.ofList (List.ofFn ![x]) = I₂ := by simp [Ideal.ofList, I₂]
  obtain ⟨hperf₁, hpd₁, hQ₁00⟩ := regular_ci_data (d := ![2])
    (fun i ↦ by fin_cases i; decide) (fun i ↦ by fin_cases i; exact hx2) hx2_reg hI₁ hI₁_eq
  obtain ⟨hperf₂, hpd₂, hQ₂00⟩ := regular_ci_data (d := ![1])
    (fun i ↦ by fin_cases i; decide) (fun i ↦ by fin_cases i; exact hx1) hx_reg hI₂ hI₂_eq
  obtain ⟨_, hpdA, hA00⟩ := regular_ci_data (fun i ↦ by fin_cases i <;> decide)
    hfM (by simpa [fM] using hxy) hM hM_eq
  have hpdB : polyPd B = 1 := by rw [polyPd_biprod, hpd₁, hpd₂, max_self]; rfl
  have hperfB : Module.IsPerfect R B := by
    have : Nontrivial Q₁ := hperf₁.nontrivial
    have hann_eq : Module.annihilator R B = Module.annihilator R Q₁ := by
      refine le_antisymm (fun a ha ↦ Module.mem_annihilator.mpr fun q ↦ ?_)
        fun a ha ↦ Module.mem_annihilator.mpr fun z ↦ ?_
      · have h1 := congrArg (biprod.fst : B ⟶ Q₁).hom
          (Module.mem_annihilator.mp ha ((biprod.inl : Q₁ ⟶ B).hom q))
        rw [map_zero, (biprod.fst : B ⟶ Q₁).hom.map_smul] at h1
        change a • ((biprod.inl : Q₁ ⟶ B) ≫ biprod.fst).hom q = 0 at h1
        simpa [biprod.inl_fst] using h1
      · have ha1 : a ∈ I₁ := by
          have h0 := Module.mem_annihilator.mp ha (Ideal.Quotient.mk I₁ 1)
          change Ideal.Quotient.mk I₁ (a * 1) = 0 at h0
          rwa [mul_one, Ideal.Quotient.eq_zero_iff_mem] at h0
        have h2 (q₂ : Q₂) : a • q₂ = 0 := by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := I₂) q₂
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (I₂.mul_mem_right r
            ((Ideal.span_singleton_le_span_singleton.mpr ⟨x, by ring⟩) ha1))
        rw [← biprod_total_apply Q₁ Q₂ z, smul_add,
          ← (biprod.inl : Q₁ ⟶ B).hom.map_smul, ← (biprod.inr : Q₂ ⟶ B).hom.map_smul,
          Module.mem_annihilator.mp ha _, h2, map_zero, map_zero, add_zero]
    refine Module.isPerfect_iff_same_univ.mpr ⟨inferInstance,
      Function.Injective.nontrivial (f := (biprod.inl : Q₁ ⟶ B).hom) fun a b h ↦ by
        have h' := congrArg (biprod.fst : B ⟶ Q₁).hom h
        change ((biprod.inl : Q₁ ⟶ B) ≫ biprod.fst).hom a =
          ((biprod.inl : Q₁ ⟶ B) ≫ biprod.fst).hom b at h'; simpa [biprod.inl_fst] using h',
      by change projectiveDimension (GradedModuleCat.toModuleCat.obj B) ≠ ⊤
         rw [← polyPd_eq_projectiveDimension B, hpdB]; decide, ?_⟩
    rw [hann_eq, (Module.isPerfect_iff_same_univ.mp hperf₁).2.2.2]
    exact (polyPd_eq_projectiveDimension Q₁).symm.trans
      ((congrArg (WithBot.map (Nat.cast : ℕ → ℕ∞)) (hpd₁.trans hpdB.symm)).trans
        (polyPd_eq_projectiveDimension B))
  have hreg_y : IsSMulRegular Q₂ y := by
    have h2' := ((isWeaklyRegular_append_iff R [x] [y]).mp hxy).2
    rw [Ideal.smul_eq_mul, Ideal.mul_top,
      show Ideal.ofList [x] = I₂ from by simp [I₂, Ideal.ofList]] at h2'
    exact (isWeaklyRegular_singleton_iff _ y).mp h2'
  let eQ₂M : quotSMulObj Q₂ hy1 ≅ A := (quotSMulQuotientIdealIso hy1 hI₂).trans
    (quotientIdealIsoOfEq _ hM (by dsimp [I₂, M]; rw [← Ideal.span_union]; rfl))
  let ψB : Q₁ ⊞ Q₂.shiftObj 1 ⟶ B := biprod.map (𝟙 Q₁) (smulHom Q₂ hy1)
  let πB : B ⟶ A := biprod.snd ≫ (quotSMulπ Q₂ hy1 ≫ eQ₂M.hom)
  have hcompB : ψB ≫ πB = 0 := by
    rw [← Category.assoc, biprod.map_snd, Category.assoc, ← Category.assoc (smulHom Q₂ hy1),
      smulHom_comp_quotSMulπ, zero_comp, comp_zero]
  have hSB : (ShortComplex.mk ψB πB hcompB).ShortExact := by
    have : Mono ψB := (GradedModuleCat.mono_iff_injective _).mpr
      ((injective_iff_map_eq_zero _).mpr fun z hz ↦ by
        have hf1 : (biprod.fst : Q₁ ⊞ Q₂.shiftObj 1 ⟶ Q₁).hom z = 0 := by
          have h := congrArg (biprod.fst : B ⟶ Q₁).hom hz
          change (ψB ≫ biprod.fst).hom z = (biprod.fst : B ⟶ Q₁).hom 0 at h
          rwa [biprod.map_fst, Category.comp_id, map_zero] at h
        have hs1 : (biprod.snd : Q₁ ⊞ Q₂.shiftObj 1 ⟶ Q₂.shiftObj 1).hom z = 0 :=
          hreg_y (by
            have h := congrArg (biprod.snd : B ⟶ Q₂).hom hz
            change (ψB ≫ biprod.snd).hom z = (biprod.snd : B ⟶ Q₂).hom 0 at h
            rw [biprod.map_snd, map_zero] at h; exact h.trans (smul_zero y).symm)
        have htot := biprod_total_apply Q₁ (Q₂.shiftObj 1) z
        rw [hf1, hs1, map_zero, map_zero, add_zero] at htot; exact htot.symm)
    have : Epi πB := (GradedModuleCat.epi_iff_surjective _).mpr <|
      ((GradedModuleCat.isIso_iff_bijective eQ₂M.hom).mp inferInstance).2.comp
        ((quotSMulπ_surjective Q₂ hy1).comp
          ((GradedModuleCat.epi_iff_surjective (biprod.snd : B ⟶ Q₂)).mp inferInstance))
    refine { exact := GradedModuleCat.exact_iff.mpr fun z ↦
      ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩ }
    · have hker2 : (smulShortComplex Q₂ hy1).g.hom ((biprod.snd : B ⟶ Q₂).hom z) = 0 :=
        ((GradedModuleCat.isIso_iff_bijective eQ₂M.hom).mp inferInstance).1
          (by change πB.hom z = eQ₂M.hom.hom 0; rw [hz, map_zero])
      obtain ⟨w, hw⟩ := (GradedModuleCat.exact_iff.mp
        (smulShortComplex_shortExact hy1 hreg_y).exact ((biprod.snd : B ⟶ Q₂).hom z)).mp hker2
      refine ⟨(biprod.inl : Q₁ ⟶ _).hom ((biprod.fst : B ⟶ Q₁).hom z) +
        (biprod.inr : Q₂.shiftObj 1 ⟶ _).hom (w : (Q₂.shiftObj 1).carrier), ?_⟩
      change ψB.hom _ = z
      rw [map_add]; refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (biprod_total_apply Q₁ Q₂ z)
      · change ((biprod.inl : Q₁ ⟶ _) ≫ ψB).hom _ = _; rw [biprod.inl_map, Category.id_comp]
      · change ((biprod.inr : Q₂.shiftObj 1 ⟶ _) ≫ ψB).hom _ = _
        rw [biprod.inr_map]; exact congrArg (biprod.inr : Q₂ ⟶ B).hom hw
    · rw [← hw]; change (ψB ≫ πB).hom w = 0; rw [hcompB]; rfl
  let eCan : (gradedCanonicalObj (Fin 2) ℚ B 1).shiftObj 0 ≅ Q₁ ⊞ Q₂.shiftObj 1 :=
    ((GradedModuleCat.shiftFunctorZeroIso (mvPolynomialGrade (Fin 2) ℚ)).app _) ≪≫
      gradedExtObjBiprodIso Q₁ Q₂ (polyCanonicalRingObj (Fin 2) ℚ) 1 ≪≫
      biprod.mapIso
        ((regular_ci_canonicalIso (f := ![x ^ 2]) (d := ![2]) (fun i ↦ by fin_cases i; exact hx2)
          hx2_reg hI₁ hI₁_eq).trans (eqToIso (congrArg Q₁.shiftObj (by decide)) ≪≫
            (GradedModuleCat.shiftFunctorZeroIso (mvPolynomialGrade (Fin 2) ℚ)).app Q₁))
        ((regular_ci_canonicalIso (f := ![x]) (d := ![1]) (fun i ↦ by fin_cases i; exact hx1)
          hx_reg hI₂ hI₂_eq).trans (eqToIso (congrArg Q₂.shiftObj (by decide))))
  exact ⟨I₁, I₂, M, hI₁, hI₂, hM, rfl, rfl, rfl,
    not_subsingleton_iff_nontrivial.mp fun hsub ↦
      WithBot.coe_ne_bot (hpdA.symm.trans ((polyPd_eq_bot_iff A).mpr hsub)),
    ⟨hperfB, hpdB, _, _, _, shortExact_conj_iso hSB eCan (Iso.refl B) (Iso.refl A)⟩,
    hA00, by rw [polyBetti_biprod, hQ₁00, hQ₂00], by
      rw [hA00, polyBetti_biprod, hQ₁00, hQ₂00]; simp⟩

end Witnesses

end TauCeti
