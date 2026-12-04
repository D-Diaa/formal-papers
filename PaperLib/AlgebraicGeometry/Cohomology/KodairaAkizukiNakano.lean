module

public import PaperLib.AlgebraicGeometry.Cohomology.Acyclicity
public import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.Meta.Megatheorem

import PaperLib.AlgebraicGeometry.Cohomology.KodairaSpreading
import PaperLib.AlgebraicGeometry.Cohomology.SerreDualityProjective
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-!
# Kodaira–Akizuki–Nakano Vanishing and Exterior Differential Forms

For a scheme `X` over a commutative ring `R`, the sheaf of relative exterior `p`-forms
`Ω^p_{X/R} := ⋀^p Ω^1_{X/R}` is defined as the `p`-th exterior power
`Scheme.exteriorDifferentials R X p` of the sheaf of relative Kähler differentials
`X.relativeDifferentials R`. When `X` is smooth of relative dimension `d` over `Spec R`,
`Ω^d_{X/R}` is canonically isomorphic to the canonical sheaf `ω_{X/R} = det(Ω^1_{X/R})` and
`Ω^p_{X/R} = 0` for all `p > d`.

This module develops:

1. **Under standard Lean axioms, exterior differential forms (`Ω^p_{X/R}`)**: canonical
   identifications
   `Ω^0_{X/R} ≅ 𝒪_X`, `Ω^1_{X/R} ≅ Ω^1_{X/R}`, `ω_{X/R} ≅ Ω^d_{X/R}` in relative dimension `d`,
   and vanishing `IsZero (Ω^p_{X/R})` for `p > d`.
2. **Base cases (under standard Lean axioms)**: complete proofs of Kodaira–Akizuki–Nakano vanishing
   for `Spec k`
   (`d = 0`), for the projective line `ℙ¹_k` over an arbitrary field `k` with any ample twisting
   sheaf `𝒪(m)` (`m > 0`), and for both positive and dual Kodaira vanishing on `ℙ^{n+1}_k` for
   all `n : ℕ` and `m > 0`.
3. **Under standard Lean axioms, hypothesis-sharpness counterexamples**: sharp failures when
   ampleness fails
   (`L = 𝒪` on smooth projective `ℙ¹_ℚ`), when projectivity/properness fails (`L = 𝒪` ample on
   smooth affine `𝔸¹_ℚ`), and the characteristic-`p` Kähler differential obstruction
   `d(X^p) = 0` in `Ω^1_{k[X]/k}` (contrasted with `[CharZero k]`) underlying Raynaud's (1978)
   characteristic-`p` counterexamples to Kodaira vanishing.
4. **standard Lean axioms Kodaira–Akizuki–Nakano vanishing theorem
   (`kodaira_akizuki_nakano_vanishing`)**:
   proved under standard Lean axioms via Deligne–Illusie Frobenius descent and spreading out
   (`KodairaSpreading.kodaira_akizuki_nakano_charZero`) for smooth projective schemes of relative
   dimension `d` over a field `k` of characteristic zero and an ample invertible sheaf `L`.
5. **Standard consequences under standard Lean axioms**: positive and dual Akizuki–Nakano and
   Kodaira vanishing,
   cohomological acyclicity of `ω_X ⊗ L`, vanishing for positive and negative integer tensor
   powers `L^{⊗ m}`, twists by globally generated or ample bundles, stabilization of the
   truncated Euler characteristic `χ_{≤ m}(X, ω_X ⊗ L) = dim_k H^0(X, ω_X ⊗ L)`, Fano
   structure-sheaf acyclicity `H^q(X, 𝒪_X) = 0` (`q > 0`) when `ω_X^∨` is ample, and
   Castelnuovo–Mumford regularity vanishing `H^i(X, ω_X ⊗ L^{⊗ (d + 1)} ⊗ L^{⊗ (-i)}) = 0` for
   `1 ≤ i ≤ d`.

## Main declarations

* `AlgebraicGeometry.Scheme.exteriorDifferentials`,
  `AlgebraicGeometry.Scheme.exteriorDifferentialsZeroIso`,
  `AlgebraicGeometry.Scheme.exteriorDifferentialsOneIso`,
  `AlgebraicGeometry.Scheme.canonicalSheafObjIsoExteriorDifferentials`,
  `AlgebraicGeometry.Scheme.isZero_exteriorDifferentials_of_lt`.
* `AlgebraicGeometry.isProjectiveOver_spec_field`,
  `AlgebraicGeometry.isAmple_trivial_spec`,
  `AlgebraicGeometry.subsingleton_cohomology_exteriorDifferentials_spec`,
  `AlgebraicGeometry.akizuki_nakano_vanishing_projectiveLine_ample`,
  `AlgebraicGeometry.akizuki_nakano_vanishing_projectiveLine_dual`,
  `AlgebraicGeometry.kodaira_vanishing_dual_projectiveSpace`,
  `AlgebraicGeometry.kodaira_vanishing_projectiveSpace`.
* `AlgebraicGeometry.not_isAmple_trivial_projectiveLine_rat`,
  `AlgebraicGeometry.nontrivial_cohomology_zero_dual_trivial_projectiveLine_rat`,
  `AlgebraicGeometry.nontrivial_cohomology_one_differentials_trivial_projectiveLine_rat`,
  `AlgebraicGeometry.nontrivial_cohomology_one_canonicalSheaf_trivial_projectiveLine_rat`,
  `AlgebraicGeometry.isAmple_trivial_affineLine_rat`,
  `AlgebraicGeometry.not_isProjectiveOver_affineLine_rat`,
  `AlgebraicGeometry.nontrivial_cohomology_zero_dual_trivial_affineLine_rat`,
  `AlgebraicGeometry.kaehlerDifferential_X_pow_eq_zero_of_charP`,
  `AlgebraicGeometry.kaehlerDifferential_X_sq_eq_zero_zmod_two`,
  `AlgebraicGeometry.kaehlerDifferential_D_polynomial_eq_zero_iff_of_charZero`.
* `AlgebraicGeometry.kodaira_akizuki_nakano_vanishing`.
* `AlgebraicGeometry.akizuki_nakano_vanishing_ample`,
  `AlgebraicGeometry.akizuki_nakano_vanishing_dual`,
  `AlgebraicGeometry.kodaira_vanishing_ample`,
  `AlgebraicGeometry.isCohomologicallyAcyclic_canonicalSheaf_tensor_of_isAmple`,
  `AlgebraicGeometry.kodaira_vanishing_dual`,
  `AlgebraicGeometry.subsingleton_cohomology_zero_dual_of_isAmple`,
  `AlgebraicGeometry.kodaira_vanishing_zpow_pos`,
  `AlgebraicGeometry.kodaira_vanishing_zpow_neg`,
  `AlgebraicGeometry.akizuki_nakano_vanishing_tensor_of_isGloballyGenerated`,
  `AlgebraicGeometry.kodaira_vanishing_tensor_of_isGloballyGenerated`,
  `AlgebraicGeometry.akizuki_nakano_vanishing_tensor_ample`,
  `AlgebraicGeometry.kodaira_vanishing_tensor_ample`,
  `AlgebraicGeometry.eulerCharBelow_canonicalSheaf_tensor_eq_finrank_zero`,
  `AlgebraicGeometry.isCohomologicallyAcyclic_unit_of_isAmple_anticanonicalClass`,
  `AlgebraicGeometry.subsingleton_cohomology_canonicalSheaf_tensor_zpow_regularity`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)

universe u

namespace AlgebraicGeometry

/-! ### 1. standard Lean axioms Exterior Differential Forms `Ω^p_{X/R}` -/

section ExteriorDifferentials

private lemma subsingleton_cohomology_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (q : ℕ) :
    Subsingleton (Cohomology M q) ↔ Subsingleton (Cohomology N q) :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

private lemma nontrivial_cohomology_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (q : ℕ) :
    Nontrivial (Cohomology M q) ↔ Nontrivial (Cohomology N q) :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.nontrivial_congr

private lemma isZero_tensor_of_isZero_left {X : Scheme.{u}} {M N : X.Modules} (hM : IsZero M) :
    IsZero (M ⊗ N) := by
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, hM.eq_of_src (𝟙 M) 0,
    MonoidalPreadditive.zero_whiskerRight]

private lemma subsingleton_cohomology_of_isZero {X : Scheme.{u}} {M : X.Modules} (hM : IsZero M)
    (q : ℕ) : Subsingleton (Cohomology M q) :=
  AddCommGrpCat.subsingleton_of_isZero ((cohomologyFunctor X q).map_isZero hM)

private lemma isZero_of_forall_rank_eq_zero {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    (hE : ∀ x : X, E.rank x = 0) : IsZero E.obj := by
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ?_
  ext s
  simp only [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app, AddCommGrpCat.hom_id,
    AddCommGrpCat.hom_zero, AddMonoidHom.id_apply, AddMonoidHom.zero_apply]
  have hloc : ∀ x : W, ∃ (U : X.Opens), x.1 ∈ U ∧
      ∀ (V : X.Opens) (hV : V ≤ U), Subsingleton Γ(E.obj, V) := by
    intro x
    obtain ⟨U, hxU, σ, hσ, hfin⟩ := E.exists_generatingSections x.1
    have hcard : Nat.card σ.I = 0 := by
      rw [← E.rank_apply_eq_natCard hxU σ, hE x.1]
    have hempty : IsEmpty σ.I :=
      (Nat.card_eq_zero.mp hcard).resolve_right (not_infinite_iff_finite.mpr hfin)
    have hfree : IsZero (SheafOfModules.free (R := X.ringCatSheaf.over U) σ.I) :=
      TauCeti.SheafOfModules.isZero_free σ.I
    have hover : IsZero (E.obj.over U) := hfree.of_iso (asIso σ.π).symm
    refine ⟨U, hxU, fun V hV ↦ ?_⟩
    have hzV : IsZero ((E.obj.over U).val.obj (op (Over.mk (homOfLE hV)))) :=
      (SheafOfModules.forget _ ⋙
        PresheafOfModules.evaluation _ (op (Over.mk (homOfLE hV)))).map_isZero hover
    exact ModuleCat.subsingleton_of_isZero hzV
  choose U hxU hsub using hloc
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨E.obj.presheaf, E.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun x : W ↦ W ⊓ U x) W (fun _ ↦ homOfLE inf_le_left) ?_ s 0 fun x ↦ ?_
  · intro y hy
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hy, hxU ⟨y, hy⟩⟩
  · exact (hsub x (W ⊓ U x) inf_le_right).elim _ _

/-- The sheaf of relative exterior `p`-forms `Ω^p_{X/R} := ⋀^p Ω^1_{X/R}` of a scheme `X` over
`Spec R`. -/
@[expose]
noncomputable def Scheme.exteriorDifferentials (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (p : ℕ) : X.Modules :=
  (SheafOfModules.exteriorPower X.sheaf p).obj (X.relativeDifferentials R)

/-- Unfolding identity for `Scheme.exteriorDifferentials`. -/
theorem Scheme.exteriorDifferentials_def (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (p : ℕ) :
    X.exteriorDifferentials R p =
      (SheafOfModules.exteriorPower X.sheaf p).obj (X.relativeDifferentials R) := by
  rfl

/-- Canonical isomorphism `Ω^0_{X/R} ≅ 𝒪_X` between relative `0`-forms and the structure sheaf. -/
noncomputable def Scheme.exteriorDifferentialsZeroIso (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] : X.exteriorDifferentials R 0 ≅ 𝟙_ X.Modules :=
  (SheafOfModules.exteriorPowerZeroIso X.sheaf).app (X.relativeDifferentials R)

/-- The forward morphism of `Scheme.exteriorDifferentialsZeroIso` is the component of
`SheafOfModules.exteriorPowerZeroIso` at `X.relativeDifferentials R`. -/
@[simp]
theorem Scheme.exteriorDifferentialsZeroIso_hom (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] :
    (X.exteriorDifferentialsZeroIso R).hom =
      (SheafOfModules.exteriorPowerZeroIso X.sheaf).hom.app (X.relativeDifferentials R) := by
  rfl

/-- The inverse morphism of `Scheme.exteriorDifferentialsZeroIso` is the inverse component of
`SheafOfModules.exteriorPowerZeroIso` at `X.relativeDifferentials R`. -/
@[simp]
theorem Scheme.exteriorDifferentialsZeroIso_inv (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] :
    (X.exteriorDifferentialsZeroIso R).inv =
      (SheafOfModules.exteriorPowerZeroIso X.sheaf).inv.app (X.relativeDifferentials R) := by
  rfl

/-- Canonical isomorphism `Ω^1_{X/R} ≅ Ω^1_{X/R}` identifying the first exterior power with the
sheaf of relative Kähler differentials. -/
noncomputable def Scheme.exteriorDifferentialsOneIso (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] : X.exteriorDifferentials R 1 ≅ X.relativeDifferentials R :=
  (SheafOfModules.exteriorPowerOneIso X.sheaf).app (X.relativeDifferentials R)

/-- The forward morphism of `Scheme.exteriorDifferentialsOneIso` is the component of
`SheafOfModules.exteriorPowerOneIso` at `X.relativeDifferentials R`. -/
@[simp]
theorem Scheme.exteriorDifferentialsOneIso_hom (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] :
    (X.exteriorDifferentialsOneIso R).hom =
      (SheafOfModules.exteriorPowerOneIso X.sheaf).hom.app (X.relativeDifferentials R) := by
  rfl

/-- The inverse morphism of `Scheme.exteriorDifferentialsOneIso` is the inverse component of
`SheafOfModules.exteriorPowerOneIso` at `X.relativeDifferentials R`. -/
@[simp]
theorem Scheme.exteriorDifferentialsOneIso_inv (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] :
    (X.exteriorDifferentialsOneIso R).inv =
      (SheafOfModules.exteriorPowerOneIso X.sheaf).inv.app (X.relativeDifferentials R) := by
  rfl

/-- For a scheme `X` smooth of relative dimension `d` over `Spec R`, the canonical sheaf `ω_{X/R}`
is canonically isomorphic as an `𝒪_X`-module to the sheaf of top exterior forms `Ω^d_{X/R}`. -/
noncomputable def Scheme.canonicalSheafObjIsoExteriorDifferentials (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of R))] :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of R))
    (canonicalSheaf R X).obj ≅ X.exteriorDifferentials R d :=
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of R))
  ((SheafOfModules.isInvertible X).ι.mapIso (canonicalSheafIsoDeterminant R X d)) ≪≫
    eqToIso (by
      change ((FiniteLocallyFreeSheaf.determinant X d).obj
        (fixedRankRelativeDifferentials R X d)).obj = X.exteriorDifferentials R d
      rw [FiniteLocallyFreeSheaf.determinant_obj_obj, fixedRankRelativeDifferentials_obj,
        FiniteLocallyFreeSheaf.relativeDifferentials_obj, Scheme.exteriorDifferentials_def])

/-- For a scheme `X` smooth of relative dimension `d` over `Spec R`, the sheaf of relative
exterior `p`-forms `Ω^p_{X/R}` vanishes (`IsZero`) whenever `d < p`. -/
theorem Scheme.isZero_exteriorDifferentials_of_lt (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {d p : ℕ} [SmoothOfRelativeDimension d (X ↘ Spec (.of R))]
    (hdp : d < p) : IsZero (X.exteriorDifferentials R p) := by
  have _ : Smooth (X ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of R))
  let E : FiniteLocallyFreeSheaf X :=
    (FiniteLocallyFreeSheaf.exteriorPower X p).obj
      (FiniteLocallyFreeSheaf.relativeDifferentials R X)
  have hobj : E.obj = X.exteriorDifferentials R p := by
    rw [FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
      FiniteLocallyFreeSheaf.relativeDifferentials_obj, Scheme.exteriorDifferentials_def]
  rw [← hobj]
  refine isZero_of_forall_rank_eq_zero E fun x ↦ ?_
  rw [FiniteLocallyFreeSheaf.rank_exteriorPower_apply,
    FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R d x, Nat.choose_eq_zero_of_lt hdp]

end ExteriorDifferentials

/-! ### 2. Base Cases (under standard Lean axioms) (`Spec k`, `ℙ¹_k`, and `ℙ^{n+1}_k`) -/

section BaseCases

/-! #### Base Case 1: Dimension `0` (`Spec k`) -/

private lemma spec_over_spec_self (k : Type u) [CommRing k] :
    (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
  rw [specOverSpec_over]
  exact Spec.map_id (.of k)

/-- Over any field `k`, the affine point `Spec k` is projective over `k`, via the closed immersion
`infinitySection k : Spec k ⟶ ℙ¹_k`. -/
instance isProjectiveOver_spec_field (k : Type u) [Field k] :
    (Spec (.of k)).IsProjectiveOver k := by
  have _ : (projectiveLine.infinitySection k).IsOver (Spec (.of k)) :=
    ⟨by rw [projectiveLine.infinitySection_over, spec_over_spec_self]⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k (projectiveLine.infinitySection k)

/-- On `Spec k` over any field `k`, the trivial invertible sheaf `𝒪_{Spec k}` is ample. -/
theorem isAmple_trivial_spec (k : Type u) [Field k] :
    (InvertibleSheaf.trivial (Spec (.of k))).IsAmple := by
  rw [InvertibleSheaf.isAmple_iff, LineBundleClass.mk_trivial]
  exact LineBundleClass.isAmple_one

/-- **Base Case 1 (`d = 0`, under standard Lean axioms)**: on `Spec k` (smooth of relative
dimension `0` and
projective over any field `k`), for every invertible sheaf `L` on `Spec k` and all `p, q : ℕ` with
`0 < p + q`, `H^q(Spec k, Ω^p_{Spec k / k} ⊗ L) = 0`. -/
theorem subsingleton_cohomology_exteriorDifferentials_spec (k : Type u) [Field k]
    (L : InvertibleSheaf (Spec (.of k))) {p q : ℕ} (hpq : 0 < p + q) :
    Subsingleton (Cohomology ((Spec (.of k)).exteriorDifferentials k p ⊗ L.obj) q) := by
  rcases p with _ | p
  · have hq : 0 < q := by omega
    have hIso : (Spec (.of k)).exteriorDifferentials k 0 ⊗ L.obj ≅ L.obj :=
      whiskerRightIso (Scheme.exteriorDifferentialsZeroIso k (Spec (.of k))) L.obj ≪≫
        λ_ L.obj
    have _ : L.obj.IsQuasicoherent :=
      let _ : TauCeti.SheafOfModules.IsInvertible (R := (Spec (.of k)).ringCatSheaf) L.obj :=
        L.property
      inferInstance
    exact (subsingleton_cohomology_congr hIso q).mpr
      ((Scheme.Modules.isCohomologicallyAcyclic_of_isAffine L.obj).subsingleton_cohomology_of_pos
        hq)
  · have _ : SmoothOfRelativeDimension 0 (Spec (.of k) ↘ Spec (.of k)) := by
      rw [spec_over_spec_self]
      infer_instance
    have hzero : IsZero ((Spec (.of k)).exteriorDifferentials k (p + 1)) :=
      Scheme.isZero_exteriorDifferentials_of_lt k (Spec (.of k)) (Nat.succ_pos p)
    exact subsingleton_cohomology_of_isZero (isZero_tensor_of_isZero_left hzero) q

/-! #### Base Case 2: Dimension `1` (complete Akizuki–Nakano vanishing on `ℙ¹_k`) -/

section ProjectiveLineBaseCase

variable (k : Type u) [Field k]

local notation "𝒜₁" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)

private lemma nonempty_twistingSheaf_tensor_iso_p1 (a b : ℤ) :
    Nonempty (Proj.twistingSheaf 𝒜₁ a ⊗ Proj.twistingSheaf 𝒜₁ b ≅
      Proj.twistingSheaf 𝒜₁ (a + b)) := by
  let L₁ : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ a, inferInstance⟩
  let L₂ : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ b, inferInstance⟩
  let L₃ : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ (a + b), inferInstance⟩
  have hmk : LineBundleClass.mk (InvertibleSheaf.tensorProduct L₁ L₂) = LineBundleClass.mk L₃ := by
    apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
    simp only [Function.comp_apply, LineBundleClass.mk_tensorProduct, ofMul_mul, map_add,
      projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, LineBundleClass.eulerDegree_mk,
      L₁, L₂, L₃, projectiveLine.eulerDegree_twistingSheaf]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨(InvertibleSheaf.tensorProductObjIso L₁ L₂).symm ≪≫ e⟩

private lemma nonempty_twistingSheaf_dual_iso_p1 (m : ℤ) :
    Nonempty ((InvertibleSheaf.dual
      (⟨Proj.twistingSheaf 𝒜₁ m, inferInstance⟩ : InvertibleSheaf (projectiveLine k))).obj ≅
        Proj.twistingSheaf 𝒜₁ (-m)) := by
  let L : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ m, inferInstance⟩
  let L' : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ (-m), inferInstance⟩
  have hmk : LineBundleClass.mk L.dual = LineBundleClass.mk L' := by
    apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
    simp only [Function.comp_apply, ← LineBundleClass.inv_mk, ofMul_inv, map_neg,
      projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, LineBundleClass.eulerDegree_mk,
      L, L', projectiveLine.eulerDegree_twistingSheaf]
  exact LineBundleClass.mk_eq_mk_iff.mp hmk

/-- On `ℙ¹_k` over any field `k`, the twisting sheaf `𝒪(m)` is ample for every `m > 0`. -/
theorem isAmple_twistingSheaf_projectiveLine_of_pos {m : ℤ} (hm : 0 < m) :
    InvertibleSheaf.IsAmple
      (⟨Proj.twistingSheaf 𝒜₁ m, inferInstance⟩ : InvertibleSheaf (projectiveLine k)) := by
  rw [InvertibleSheaf.isAmple_iff]
  exact projectiveLine.isAmple_twistingSheaf_of_pos k hm

/-- **Base Case 2a (`d = 1`, positive Akizuki–Nakano vanishing on `ℙ¹_k`, in Lean with standard
axioms)**: over an
arbitrary field `k` (of any characteristic) and for every `m > 0`, letting `L = 𝒪(m)` on `ℙ¹_k`,
`H^q(ℙ¹_k, Ω^p_{ℙ¹_k / k} ⊗ L) = 0` for all `p, q : ℕ` with `1 < p + q`. -/
theorem akizuki_nakano_vanishing_projectiveLine_ample {m : ℤ} (hm : 0 < m) {p q : ℕ}
    (hpq : 1 < p + q) :
    Subsingleton (Cohomology ((projectiveLine k).exteriorDifferentials k p ⊗
      (⟨Proj.twistingSheaf 𝒜₁ m, inferInstance⟩ : InvertibleSheaf (projectiveLine k)).obj) q) := by
  match p with
  | 0 =>
    have hq : 2 ≤ q := by omega
    have hIso : (projectiveLine k).exteriorDifferentials k 0 ⊗ Proj.twistingSheaf 𝒜₁ m ≅
        Proj.twistingSheaf 𝒜₁ m :=
      whiskerRightIso (Scheme.exteriorDifferentialsZeroIso k (projectiveLine k)) _ ≪≫ λ_ _
    exact (subsingleton_cohomology_congr hIso q).mpr
      ((Pi.basisFun k (Fin 2)).subsingleton_cohomology_proj_of_card_le
        (Proj.twistingSheaf 𝒜₁ m) q (by simpa using hq))
  | 1 =>
    have hq : 0 < q := by omega
    obtain ⟨eCan⟩ := LineBundleClass.mk_eq_mk_iff.mp (canonicalClass_projectiveLine k)
    obtain ⟨eMul⟩ := nonempty_twistingSheaf_tensor_iso_p1 k (-2) m
    have hΩ1 : (projectiveLine k).exteriorDifferentials k 1 ≅ Proj.twistingSheaf 𝒜₁ (-2) :=
      (Scheme.canonicalSheafObjIsoExteriorDifferentials k (projectiveLine k) 1).symm ≪≫ eCan
    have hIso : (projectiveLine k).exteriorDifferentials k 1 ⊗ Proj.twistingSheaf 𝒜₁ m ≅
        Proj.twistingSheaf 𝒜₁ (-2 + m) :=
      whiskerRightIso hΩ1 _ ≪≫ eMul
    exact (subsingleton_cohomology_congr hIso q).mpr
      ((Pi.basisFun k (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
        (by simp; omega) hq)
  | p + 2 =>
    have hzero : IsZero ((projectiveLine k).exteriorDifferentials k (p + 2)) :=
      Scheme.isZero_exteriorDifferentials_of_lt k (projectiveLine k) (d := 1) (by omega)
    exact subsingleton_cohomology_of_isZero (isZero_tensor_of_isZero_left hzero) q

/-- **Base Case 2b (`d = 1`, dual Akizuki–Nakano vanishing on `ℙ¹_k`, in Lean with standard
axioms)**: over an
arbitrary field `k` and for every `m > 0`, letting `L = 𝒪(m)` on `ℙ¹_k`,
`H^q(ℙ¹_k, Ω^p_{ℙ¹_k / k} ⊗ L^∨) = 0` for all `p, q : ℕ` with `p + q < 1`. -/
theorem akizuki_nakano_vanishing_projectiveLine_dual {m : ℤ} (hm : 0 < m) {p q : ℕ}
    (hpq : p + q < 1) :
    Subsingleton (Cohomology ((projectiveLine k).exteriorDifferentials k p ⊗
      (InvertibleSheaf.dual
        (⟨Proj.twistingSheaf 𝒜₁ m, inferInstance⟩ : InvertibleSheaf (projectiveLine k))).obj)
      q) := by
  have hp : p = 0 := by omega
  have hq : q = 0 := by omega
  subst hp; subst hq
  obtain ⟨eDual⟩ := nonempty_twistingSheaf_dual_iso_p1 k m
  have hIso : (projectiveLine k).exteriorDifferentials k 0 ⊗
      (InvertibleSheaf.dual
        (⟨Proj.twistingSheaf 𝒜₁ m, inferInstance⟩ : InvertibleSheaf (projectiveLine k))).obj ≅
      Proj.twistingSheaf 𝒜₁ (-m) :=
    whiskerRightIso (Scheme.exteriorDifferentialsZeroIso k (projectiveLine k)) _ ≪≫
      λ_ _ ≪≫ eDual
  exact (subsingleton_cohomology_congr hIso 0).mpr
    (TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg (by omega)
      (Pi.basisFun k (Fin 2)))

/-- **Base Case 2 (combined Kodaira–Akizuki–Nakano vanishing on `ℙ¹_k`, in Lean with standard
axioms)**: over any
field `k` and for any ample twisting sheaf `L = 𝒪(m)` (`m > 0`), both halves of
Kodaira–Akizuki–Nakano vanishing hold unconditionally. -/
theorem kodaira_akizuki_nakano_vanishing_projectiveLine {m : ℤ} (hm : 0 < m) :
    let L : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ m, inferInstance⟩
    (∀ p q : ℕ, 1 < p + q →
      Subsingleton (Cohomology ((projectiveLine k).exteriorDifferentials k p ⊗ L.obj) q)) ∧
    (∀ p q : ℕ, p + q < 1 →
      Subsingleton (Cohomology ((projectiveLine k).exteriorDifferentials k p ⊗ L.dual.obj) q)) := by
  dsimp only
  exact ⟨fun _ _ hpq ↦ akizuki_nakano_vanishing_projectiveLine_ample k hm hpq,
    fun _ _ hpq ↦ akizuki_nakano_vanishing_projectiveLine_dual k hm hpq⟩

end ProjectiveLineBaseCase

/-! #### Base Case 3: Higher projective space `ℙ^{n+1}_k` (all `n : ℕ`, `m > 0`) -/

section ProjectiveSpaceBaseCase

variable (k : Type u) [Field k] (n : ℕ)

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)

/-- **Base Case 3a (dual Kodaira vanishing on `ℙ^{n+1}_k`, under standard Lean axioms)**: for
every `n : ℕ`, every
`m > 0`, and every degree `q < n + 1`, `H^q(ℙ^{n+1}_k, 𝒪(-m)) = 0`. -/
theorem kodaira_vanishing_dual_projectiveSpace {m : ℤ} (hm : 0 < m) {q : ℕ} (hq : q < n + 1) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (-m)) q) := by
  rcases q with _ | q
  · exact TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg (by omega)
      (Pi.basisFun k (Fin (n + 2)))
  · exact (Pi.basisFun k (Fin (n + 2))).subsingleton_cohomology_twistingSheaf_of_lt_card
      (-m) (Nat.succ_pos q) (by simp; omega)

/-- **Base Case 3b (positive Kodaira vanishing on `ℙ^{n+1}_k`, under standard Lean axioms)**: for
every `n : ℕ`,
every `m > 0`, and every strictly positive degree `q > 0`,
`H^q(ℙ^{n+1}_k, 𝒪(-(n + 2) + m)) = 0` (corresponding to `ω_{ℙ^{n+1}_k} ⊗ 𝒪(m)`). -/
theorem kodaira_vanishing_projectiveSpace {m : ℤ} (hm : 0 < m) {q : ℕ} (hq : 0 < q) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (-(n + 2 : ℤ) + m)) q) := by
  by_cases hqle : q ≤ n + 1
  · obtain ⟨φ⟩ := (Pi.basisFun k (Fin (n + 2))).nonempty_cohomology_twistingSheaf_linearEquiv_dual
      (-(n + 2 : ℤ) + m) (Fintype.card_fin (n + 2)) hqle
    have hdeg : -(-(n + 2 : ℤ) + m) - (n + 2 : ℤ) = -m := by ring
    rw [hdeg] at φ
    have _ : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (-m)) (n + 1 - q)) :=
      kodaira_vanishing_dual_projectiveSpace k n hm (by omega)
    have _ : Subsingleton (Module.Dual k (Cohomology (Proj.twistingSheaf 𝒜 (-m)) (n + 1 - q))) :=
      ⟨fun f g ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    exact φ.toEquiv.subsingleton
  · exact (Pi.basisFun k (Fin (n + 2))).subsingleton_cohomology_proj_of_card_le
      (Proj.twistingSheaf 𝒜 (-(n + 2 : ℤ) + m)) q (by simp; omega)

end ProjectiveSpaceBaseCase

end BaseCases

/-! ### 3. Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-! #### Counterexample 1: Non-ample line bundle `L = 𝒪` on smooth projective `ℙ¹_ℚ` -/

section NonAmpleCounterexample

local notation "𝒜ℚ" => TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)

/-- **Sharpness Counterexample 1a**: on smooth projective `ℙ¹_ℚ` over `ℚ` (characteristic zero),
the trivial line bundle `L = 𝒪_{ℙ¹_ℚ}` is **not** ample. -/
theorem not_isAmple_trivial_projectiveLine_rat :
    ¬ (InvertibleSheaf.trivial (projectiveLine ℚ)).IsAmple := by
  rw [InvertibleSheaf.isAmple_iff, LineBundleClass.mk_trivial]
  exact projectiveLine.not_isAmple_one ℚ

/-- **Sharpness Counterexample 1b**: on smooth projective `ℙ¹_ℚ` with the non-ample bundle
`L = 𝒪_{ℙ¹_ℚ}`, dual Akizuki–Nakano vanishing fails at `p = 0, q = 0` (`p + q = 0 < 1 = d`):
`H^0(ℙ¹_ℚ, Ω^0_{ℙ¹_ℚ / ℚ} ⊗ L^∨)` is nontrivial. -/
theorem nontrivial_cohomology_zero_dual_trivial_projectiveLine_rat :
    Nontrivial (Cohomology ((projectiveLine ℚ).exteriorDifferentials ℚ 0 ⊗
      (InvertibleSheaf.trivial (projectiveLine ℚ)).dual.obj) 0) := by
  let L := InvertibleSheaf.trivial (projectiveLine ℚ)
  let O0 : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜ℚ 0, inferInstance⟩
  have hmk : LineBundleClass.mk L.dual = LineBundleClass.mk O0 := by
    rw [← LineBundleClass.inv_mk, show LineBundleClass.mk L = 1 from LineBundleClass.mk_trivial,
      inv_one]
    apply (projectiveLine.picardDegreeEquiv ℚ).injective.comp Additive.ofMul.injective
    simp only [Function.comp_apply, ofMul_one, map_zero, projectiveLine.picardDegreeEquiv_apply,
      toMul_ofMul, LineBundleClass.eulerDegree_mk, O0, projectiveLine.eulerDegree_twistingSheaf]
  obtain ⟨eDual⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  have hIso : (projectiveLine ℚ).exteriorDifferentials ℚ 0 ⊗ L.dual.obj ≅
      Proj.twistingSheaf 𝒜ℚ 0 :=
    whiskerRightIso (Scheme.exteriorDifferentialsZeroIso ℚ (projectiveLine ℚ)) _ ≪≫
      λ_ _ ≪≫ eDual
  refine (nontrivial_cohomology_congr hIso 0).mpr ?_
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hzero : Module.finrank ℚ (Cohomology (Proj.twistingSheaf 𝒜ℚ 0) 0) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [projectiveLine.finrank_cohomology_zero_twistingSheaf ℚ 0] at hzero
  norm_num at hzero

/-- **Sharpness Counterexample 1c**: on smooth projective `ℙ¹_ℚ` with the non-ample bundle
`L = 𝒪_{ℙ¹_ℚ}`, positive Akizuki–Nakano vanishing fails at `p = 1, q = 1` (`p + q = 2 > 1 = d`):
`H^1(ℙ¹_ℚ, Ω^1_{ℙ¹_ℚ / ℚ} ⊗ L)` is nontrivial. -/
theorem nontrivial_cohomology_one_differentials_trivial_projectiveLine_rat :
    Nontrivial (Cohomology ((projectiveLine ℚ).exteriorDifferentials ℚ 1 ⊗
      (InvertibleSheaf.trivial (projectiveLine ℚ)).obj) 1) := by
  obtain ⟨eCan⟩ := LineBundleClass.mk_eq_mk_iff.mp (canonicalClass_projectiveLine ℚ)
  have hIso : (projectiveLine ℚ).exteriorDifferentials ℚ 1 ⊗
      (InvertibleSheaf.trivial (projectiveLine ℚ)).obj ≅ Proj.twistingSheaf 𝒜ℚ (-2) :=
    whiskerLeftIso _ (InvertibleSheaf.trivialObjIsoUnit (projectiveLine ℚ)) ≪≫ ρ_ _ ≪≫
      (Scheme.canonicalSheafObjIsoExteriorDifferentials ℚ (projectiveLine ℚ) 1).symm ≪≫ eCan
  refine (nontrivial_cohomology_congr hIso 1).mpr ?_
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hzero : Module.finrank ℚ (Cohomology (Proj.twistingSheaf 𝒜ℚ (-2)) 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hone : Module.finrank ℚ (Cohomology (Proj.twistingSheaf 𝒜ℚ (-2)) 1) = 1 :=
    (Pi.basisFun ℚ (Fin 2)).finrank_cohomology_top_twistingSheaf_canonical (n := 0)
      (Fintype.card_fin 2)
  omega

/-- **Sharpness Counterexample 1d**: on smooth projective `ℙ¹_ℚ` with the non-ample bundle
`L = 𝒪_{ℙ¹_ℚ}`, Kodaira vanishing fails at `q = 1`: `H^1(ℙ¹_ℚ, ω_{ℙ¹_ℚ / ℚ} ⊗ L)` is
nontrivial. -/
theorem nontrivial_cohomology_one_canonicalSheaf_trivial_projectiveLine_rat :
    Nontrivial (Cohomology ((canonicalSheaf ℚ (projectiveLine ℚ)).obj ⊗
      (InvertibleSheaf.trivial (projectiveLine ℚ)).obj) 1) :=
  (nontrivial_cohomology_congr
    (whiskerRightIso (Scheme.canonicalSheafObjIsoExteriorDifferentials ℚ (projectiveLine ℚ) 1) _)
    1).mpr nontrivial_cohomology_one_differentials_trivial_projectiveLine_rat

end NonAmpleCounterexample

/-! #### Counterexample 2: Non-projective / affine sharpness on `𝔸¹_ℚ = Spec ℚ[X₀]` -/

section NonProjectiveCounterexample

/-- **Sharpness Counterexample 2a**: on the smooth affine line `𝔸¹_ℚ = Spec ℚ[X₀]` (which has
`CharZero ℚ` and `SmoothOfRelativeDimension 1`), the trivial line bundle `𝒪_{𝔸¹_ℚ}` **is**
ample. -/
theorem isAmple_trivial_affineLine_rat :
    (InvertibleSheaf.trivial (Spec (.of (MvPolynomial (Fin 1) ℚ)))).IsAmple := by
  rw [InvertibleSheaf.isAmple_iff, LineBundleClass.mk_trivial]
  exact LineBundleClass.isAmple_one

/-- **Sharpness Counterexample 2b**: `𝔸¹_ℚ = Spec ℚ[X₀]` is **not** proper over `Spec ℚ`. -/
theorem not_isProper_affineLine_rat :
    ¬ IsProper (Spec (.of (MvPolynomial (Fin 1) ℚ)) ↘ Spec (.of ℚ)) :=
  not_isProper_mvPolynomial_of_one_le ℚ le_rfl

/-- **Sharpness Counterexample 2c**: `𝔸¹_ℚ = Spec ℚ[X₀]` is **not** projective over `ℚ`. -/
theorem not_isProjectiveOver_affineLine_rat :
    ¬ (Spec (.of (MvPolynomial (Fin 1) ℚ))).IsProjectiveOver ℚ := fun hproj ↦
  not_isProper_affineLine_rat (@Scheme.IsProjectiveOver.isProper ℚ _ _ _ hproj)

/-- **Sharpness Counterexample 2d**: on the smooth affine line `𝔸¹_ℚ = Spec ℚ[X₀]` over `ℚ` with
the ample line bundle `L = 𝒪_{𝔸¹_ℚ}`, dual Akizuki–Nakano vanishing fails at `p = 0, q = 0`
(`p + q = 0 < 1 = d`): `H^0(𝔸¹_ℚ, Ω^0_{𝔸¹_ℚ / ℚ} ⊗ L^∨)` is nontrivial (isomorphic to `ℚ[X₀]`). -/
theorem nontrivial_cohomology_zero_dual_trivial_affineLine_rat :
    Nontrivial (Cohomology ((Spec (.of (MvPolynomial (Fin 1) ℚ))).exteriorDifferentials ℚ 0 ⊗
      (InvertibleSheaf.trivial (Spec (.of (MvPolynomial (Fin 1) ℚ)))).dual.obj) 0) := by
  let X := Spec (.of (MvPolynomial (Fin 1) ℚ))
  let L := InvertibleSheaf.trivial X
  have hmk : LineBundleClass.mk L.dual = LineBundleClass.mk L := by
    rw [← LineBundleClass.inv_mk, LineBundleClass.mk_trivial, inv_one]
  obtain ⟨eDual⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  have hIso : X.exteriorDifferentials ℚ 0 ⊗ L.dual.obj ≅ 𝟙_ X.Modules :=
    whiskerRightIso (Scheme.exteriorDifferentialsZeroIso ℚ X) _ ≪≫ λ_ _ ≪≫ eDual ≪≫
      InvertibleSheaf.trivialObjIsoUnit X
  refine (nontrivial_cohomology_congr hIso 0).mpr ?_
  have e0 : Cohomology (𝟙_ X.Modules) 0 ≃+ Γ(X, ⊤) :=
    TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyZeroEquiv (𝟙_ X.Modules)
  have eΓ : Γ(X, ⊤) ≃+* MvPolynomial (Fin 1) ℚ :=
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) ℚ))).commRingCatIsoToRingEquiv
  exact (e0.toEquiv.trans eΓ.toEquiv).nontrivial

end NonProjectiveCounterexample

/-! #### Counterexample 3: Characteristic-`p` Kähler differential obstruction (Raynaud 1978) -/

section CharPObstruction

/-- **Sharpness Counterexample 3a (characteristic-`p` Kähler differential obstruction)**: over any
field `k` of prime characteristic `p` (`[CharP k p] [Fact p.Prime]`), the universal Kähler
derivation `d : k[X] → Ω^1_{k[X]/k}` annihilates the nonconstant polynomial `X^p`
(`d(X^p) = 0` with `X^p ∉ k`).

This failure of closed `1`-forms / Frobenius-exact differentials in characteristic `p` is the
basic algebraic obstruction behind Raynaud's (1978) counterexamples to Kodaira vanishing on smooth
projective surfaces in positive characteristic (*Contre-exemple au "vanishing theorem" en
caractéristique `p > 0`*, in *C. P. Ramanujam — a tribute*, Tata Inst. Fund. Res. Stud. Math. 8,
Springer, 1978, 273–278). -/
theorem kaehlerDifferential_X_pow_eq_zero_of_charP (k : Type u) [Field k] (p : ℕ) [CharP k p]
    [Fact p.Prime] :
    KaehlerDifferential.D k (Polynomial k) (Polynomial.X ^ p) = 0 ∧
      Polynomial.X ^ p ∉ Set.range (Polynomial.C (R := k)) := by
  refine ⟨?_, ?_⟩
  · rw [KaehlerDifferential.polynomial_D_apply, Polynomial.derivative_X_pow,
      CharP.cast_eq_zero k p, map_zero, zero_mul, zero_smul]
  · rintro ⟨c, hc⟩
    have hdeg := congrArg Polynomial.natDegree hc
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow] at hdeg
    exact (Fact.out : p.Prime).ne_zero hdeg.symm

/-- **Sharpness Counterexample 3b (concrete characteristic-`2` witness)**: over `ZMod 2`, the
nonconstant polynomial `X^2` satisfies `d(X^2) = 0` in `Ω^1_{(ZMod 2)[X] / ZMod 2}`. -/
theorem kaehlerDifferential_X_sq_eq_zero_zmod_two :
    KaehlerDifferential.D (ZMod 2) (Polynomial (ZMod 2)) (Polynomial.X ^ 2) = 0 ∧
      Polynomial.X ^ 2 ∉ Set.range (Polynomial.C (R := ZMod 2)) :=
  kaehlerDifferential_X_pow_eq_zero_of_charP (ZMod 2) 2

/-- **Characteristic-zero contrast**: over any field `k` of characteristic zero (`[CharZero k]`),
a polynomial `f ∈ k[X]` has vanishing Kähler differential `d f = 0` in `Ω^1_{k[X]/k}` if and only
if `f` is constant (`f ∈ Set.range Polynomial.C`). -/
theorem kaehlerDifferential_D_polynomial_eq_zero_iff_of_charZero (k : Type u) [Field k]
    [CharZero k] (f : Polynomial k) :
    KaehlerDifferential.D k (Polynomial k) f = 0 ↔ f ∈ Set.range (Polynomial.C (R := k)) := by
  rw [← (KaehlerDifferential.polynomialEquiv k).map_eq_zero_iff,
    KaehlerDifferential.polynomialEquiv_D, Polynomial.derivative_eq_zero]
  constructor
  · intro hdeg
    exact ⟨f.coeff 0, (Polynomial.eq_C_of_natDegree_eq_zero hdeg).symm⟩
  · rintro ⟨c, rfl⟩
    exact Polynomial.natDegree_C c

end CharPObstruction

end SharpnessCounterexamples

/-! ### 4. Theorem (under standard Lean axioms): Kodaira–Akizuki–Nakano Vanishing -/

section KodairaAkizukiNakanoTheorem

/-- **Kodaira–Akizuki–Nakano Vanishing Theorem** (Kodaira 1953; Akizuki–Nakano 1954;
Deligne–Illusie 1987): let `k` be a field of characteristic zero, `X` a smooth projective
`k`-scheme of relative dimension `d`, and `L` an ample invertible sheaf on `X`. Then:
1. `H^q(X, Ω^p_{X/k} ⊗ L) = 0` for all `p, q : ℕ` with `p + q > d`;
2. `H^q(X, Ω^p_{X/k} ⊗ L^∨) = 0` for all `p, q : ℕ` with `p + q < d`.

Proved here under standard Lean axioms via Deligne–Illusie Frobenius descent and spreading out
(`KodairaSpreading.kodaira_akizuki_nakano_charZero`, following Deligne–Illusie, *Invent. Math.* 89
(1987), 247–270, Cor. 2.8; originally proved analytically over `ℂ` by Kodaira, *Proc. Nat. Acad.
Sci. USA* 39 (1953), 1268–1273, and Akizuki–Nakano, *Proc. Japan Acad.* 30 (1954), 266–268). -/
theorem kodaira_akizuki_nakano_vanishing (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (L : InvertibleSheaf X) (hL : L.IsAmple) :
    (∀ p q : ℕ, d < p + q → Subsingleton (Cohomology (X.exteriorDifferentials k p ⊗ L.obj) q)) ∧
    (∀ p q : ℕ, p + q < d →
      Subsingleton (Cohomology (X.exteriorDifferentials k p ⊗ L.dual.obj) q)) :=
  kodaira_akizuki_nakano_charZero k X d L hL

end KodairaAkizukiNakanoTheorem

/-! ### 5. Standard Consequences (under standard Lean axioms) -/

section KodairaVanishingCorollaries

variable (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
  [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]

/-- **Positive Akizuki–Nakano vanishing**: for a smooth projective `k`-scheme `X` of relative
dimension `d` in characteristic zero and an ample invertible sheaf `L`,
`H^q(X, Ω^p_{X/k} ⊗ L) = 0` whenever `p + q > d`. -/
theorem akizuki_nakano_vanishing_ample (L : InvertibleSheaf X) (hL : L.IsAmple)
    {p q : ℕ} (hpq : d < p + q) :
    Subsingleton (Cohomology (X.exteriorDifferentials k p ⊗ L.obj) q) :=
  (kodaira_akizuki_nakano_vanishing k X d L hL).1 p q hpq

/-- **Dual Akizuki–Nakano vanishing**: for a smooth projective `k`-scheme `X` of relative
dimension `d` in characteristic zero and an ample invertible sheaf `L`,
`H^q(X, Ω^p_{X/k} ⊗ L^∨) = 0` whenever `p + q < d`. -/
theorem akizuki_nakano_vanishing_dual (L : InvertibleSheaf X) (hL : L.IsAmple)
    {p q : ℕ} (hpq : p + q < d) :
    Subsingleton (Cohomology (X.exteriorDifferentials k p ⊗ L.dual.obj) q) :=
  (kodaira_akizuki_nakano_vanishing k X d L hL).2 p q hpq

/-- **Kodaira vanishing theorem**: for a smooth projective `k`-scheme `X` of relative dimension `d`
in characteristic zero and an ample invertible sheaf `L`, `H^q(X, ω_{X/k} ⊗ L) = 0` for all
`q > 0`. -/
theorem kodaira_vanishing_ample (L : InvertibleSheaf X) (hL : L.IsAmple) {q : ℕ} (hq : 0 < q) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Subsingleton (Cohomology ((canonicalSheaf k X).obj ⊗ L.obj) q) :=
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  (subsingleton_cohomology_congr
    (whiskerRightIso (Scheme.canonicalSheafObjIsoExteriorDifferentials k X d) L.obj) q).mpr
    (akizuki_nakano_vanishing_ample k X d L hL (p := d) (by omega))

/-- **Cohomological acyclicity of `ω_{X/k} ⊗ L`**: for a smooth projective `k`-scheme `X` of
relative dimension `d` in characteristic zero and an ample invertible sheaf `L`, `ω_{X/k} ⊗ L` is
cohomologically acyclic. -/
theorem isCohomologicallyAcyclic_canonicalSheaf_tensor_of_isAmple (L : InvertibleSheaf X)
    (hL : L.IsAmple) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Scheme.Modules.IsCohomologicallyAcyclic ((canonicalSheaf k X).obj ⊗ L.obj) :=
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  Scheme.Modules.isCohomologicallyAcyclic_iff_forall_pos.mpr fun _ hq ↦
    kodaira_vanishing_ample k X d L hL hq

end KodairaVanishingCorollaries

section DualKodairaVanishingCorollaries

/-- **Dual Kodaira vanishing theorem**: for a smooth projective `k`-scheme `X` of relative
dimension `d` in characteristic zero and an ample invertible sheaf `L`, `H^q(X, L^∨) = 0` for all
`q < d`. -/
theorem kodaira_vanishing_dual (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    [X.IsProjectiveOver k] (L : InvertibleSheaf X) (hL : L.IsAmple) {q : ℕ} (hq : q < d) :
    Subsingleton (Cohomology L.dual.obj q) :=
  (subsingleton_cohomology_congr
    (whiskerRightIso (Scheme.exteriorDifferentialsZeroIso k X) L.dual.obj ≪≫ λ_ L.dual.obj) q).mp
    (akizuki_nakano_vanishing_dual k X d L hL (p := 0) (by omega))

/-- **Vanishing of global sections of `L^∨`**: on a smooth projective `k`-scheme `X` of relative
dimension `d ≥ 1` in characteristic zero, the dual of any ample invertible sheaf `L` has no
nonzero global sections (`H^0(X, L^∨) = 0`). -/
theorem subsingleton_cohomology_zero_dual_of_isAmple (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (L : InvertibleSheaf X) (hL : L.IsAmple) (hd : 1 ≤ d) :
    Subsingleton (Cohomology L.dual.obj 0) :=
  kodaira_vanishing_dual k X d L hL (by omega)

/-- **Negative-power dual Kodaira vanishing**: for an ample invertible sheaf `L`, every negative
integer exponent `m < 0`, and every `q < d`, `H^q(X, L^{⊗ m}) = 0`. -/
theorem kodaira_vanishing_zpow_neg (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    [X.IsProjectiveOver k] (L : InvertibleSheaf X) (hL : L.IsAmple) {m : ℤ} (hm : m < 0)
    {q : ℕ} (hq : q < d) : Subsingleton (Cohomology (L.zpow m).obj q) := by
  set n : ℕ := (-m).toNat
  have hn : 0 < n := by omega
  have hmn : m = -(n : ℤ) := by omega
  have hLn : (L.npow n).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, InvertibleSheaf.mk_npow]
    exact (InvertibleSheaf.isAmple_iff.mp hL).pow hn
  have hmk : LineBundleClass.mk (L.zpow m) = LineBundleClass.mk (L.npow n).dual := by
    rw [InvertibleSheaf.mk_zpow, hmn, zpow_neg, zpow_natCast, ← LineBundleClass.inv_mk,
      InvertibleSheaf.mk_npow]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact (subsingleton_cohomology_congr e q).mpr (kodaira_vanishing_dual k X d (L.npow n) hLn hq)

end DualKodairaVanishingCorollaries

section KodairaVanishingCorollariesCont

variable (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
  [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]

/-- **Positive-power Kodaira vanishing**: for an ample invertible sheaf `L`, every positive integer
exponent `m > 0`, and every `q > 0`, `H^q(X, ω_{X/k} ⊗ L^{⊗ m}) = 0`. -/
theorem kodaira_vanishing_zpow_pos (L : InvertibleSheaf X) (hL : L.IsAmple) {m : ℤ} (hm : 0 < m)
    {q : ℕ} (hq : 0 < q) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Subsingleton (Cohomology ((canonicalSheaf k X).obj ⊗ (L.zpow m).obj) q) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  lift m to ℕ using hm.le
  have hLm : (L.zpow (m : ℤ)).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, InvertibleSheaf.mk_zpow, zpow_natCast]
    exact (InvertibleSheaf.isAmple_iff.mp hL).pow (by omega)
  exact kodaira_vanishing_ample k X d (L.zpow (m : ℤ)) hLm hq

/-- **Akizuki–Nakano vanishing twisted by a globally generated invertible sheaf**: if `L` is ample
and `M` is globally generated, then `H^q(X, Ω^p_{X/k} ⊗ (L ⊗ M)) = 0` for all `p + q > d`. -/
theorem akizuki_nakano_vanishing_tensor_of_isGloballyGenerated (L : InvertibleSheaf X)
    (hL : L.IsAmple) {M : InvertibleSheaf X} (hM : M.IsGloballyGenerated)
    {p q : ℕ} (hpq : d < p + q) :
    Subsingleton (Cohomology (X.exteriorDifferentials k p ⊗ (L.obj ⊗ M.obj)) q) := by
  have hLM : (InvertibleSheaf.tensorProduct L M).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, LineBundleClass.mk_tensorProduct]
    exact (InvertibleSheaf.isAmple_iff.mp hL).mul_of_isGloballyGenerated hM
  exact (subsingleton_cohomology_congr
    (whiskerLeftIso _ (InvertibleSheaf.tensorProductObjIso L M)) q).mp
    (akizuki_nakano_vanishing_ample k X d (InvertibleSheaf.tensorProduct L M) hLM hpq)

/-- **Kodaira vanishing twisted by a globally generated invertible sheaf**: if `L` is ample and
`M` is globally generated, then `H^q(X, ω_{X/k} ⊗ (L ⊗ M)) = 0` for all `q > 0`. -/
theorem kodaira_vanishing_tensor_of_isGloballyGenerated (L : InvertibleSheaf X) (hL : L.IsAmple)
    {M : InvertibleSheaf X} (hM : M.IsGloballyGenerated) {q : ℕ} (hq : 0 < q) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Subsingleton (Cohomology ((canonicalSheaf k X).obj ⊗ (L.obj ⊗ M.obj)) q) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  have hLM : (InvertibleSheaf.tensorProduct L M).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, LineBundleClass.mk_tensorProduct]
    exact (InvertibleSheaf.isAmple_iff.mp hL).mul_of_isGloballyGenerated hM
  exact (subsingleton_cohomology_congr
    (whiskerLeftIso _ (InvertibleSheaf.tensorProductObjIso L M)) q).mp
    (kodaira_vanishing_ample k X d (InvertibleSheaf.tensorProduct L M) hLM hq)

/-- **Akizuki–Nakano vanishing for a tensor product of two ample invertible sheaves**: if `L` and
`M` are both ample, then `H^q(X, Ω^p_{X/k} ⊗ (L ⊗ M)) = 0` for all `p + q > d`. -/
theorem akizuki_nakano_vanishing_tensor_ample {L M : InvertibleSheaf X} (hL : L.IsAmple)
    (hM : M.IsAmple) {p q : ℕ} (hpq : d < p + q) :
    Subsingleton (Cohomology (X.exteriorDifferentials k p ⊗ (L.obj ⊗ M.obj)) q) := by
  have hLM : (InvertibleSheaf.tensorProduct L M).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, LineBundleClass.mk_tensorProduct]
    exact (InvertibleSheaf.isAmple_iff.mp hL).mul (InvertibleSheaf.isAmple_iff.mp hM)
  exact (subsingleton_cohomology_congr
    (whiskerLeftIso _ (InvertibleSheaf.tensorProductObjIso L M)) q).mp
    (akizuki_nakano_vanishing_ample k X d (InvertibleSheaf.tensorProduct L M) hLM hpq)

/-- **Kodaira vanishing for a tensor product of two ample invertible sheaves**: if `L` and `M` are
both ample, then `H^q(X, ω_{X/k} ⊗ (L ⊗ M)) = 0` for all `q > 0`. -/
theorem kodaira_vanishing_tensor_ample {L M : InvertibleSheaf X} (hL : L.IsAmple)
    (hM : M.IsAmple) {q : ℕ} (hq : 0 < q) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Subsingleton (Cohomology ((canonicalSheaf k X).obj ⊗ (L.obj ⊗ M.obj)) q) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  have hLM : (InvertibleSheaf.tensorProduct L M).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, LineBundleClass.mk_tensorProduct]
    exact (InvertibleSheaf.isAmple_iff.mp hL).mul (InvertibleSheaf.isAmple_iff.mp hM)
  exact (subsingleton_cohomology_congr
    (whiskerLeftIso _ (InvertibleSheaf.tensorProductObjIso L M)) q).mp
    (kodaira_vanishing_ample k X d (InvertibleSheaf.tensorProduct L M) hLM hq)

/-- **Euler-characteristic stabilization for `ω_{X/k} ⊗ L`**: for an ample invertible sheaf `L`
and every `m ≥ 1`, `χ_{≤ m}(X, ω_{X/k} ⊗ L) = dim_k H^0(X, ω_{X/k} ⊗ L)`. -/
theorem eulerCharBelow_canonicalSheaf_tensor_eq_finrank_zero (L : InvertibleSheaf X)
    (hL : L.IsAmple) {m : ℕ} (hm : 1 ≤ m) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Scheme.Modules.eulerCharBelow k X ((canonicalSheaf k X).obj ⊗ L.obj) m =
      (Module.finrank k (Cohomology ((canonicalSheaf k X).obj ⊗ L.obj) 0) : ℤ) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  have hamp : Scheme.Modules.HasCohomologicalAmplitude ((canonicalSheaf k X).obj ⊗ L.obj) 0 :=
    Scheme.Modules.hasCohomologicalAmplitude_zero_iff.mpr
      (isCohomologicallyAcyclic_canonicalSheaf_tensor_of_isAmple k X d L hL)
  rw [hamp.eulerCharBelow_eq k hm, Scheme.Modules.eulerCharBelow_succ,
    Scheme.Modules.eulerCharBelow_zero]
  ring

/-- **Fano structure-sheaf acyclicity**: if `X` is smooth projective of relative dimension `d` over
a characteristic-zero field `k` and its anticanonical class `α_{X/k} = [ω_{X/k}^∨]` is ample, then
the structure sheaf `𝒪_X` is cohomologically acyclic (`H^q(X, 𝒪_X) = 0` for all `q > 0`). -/
theorem isCohomologicallyAcyclic_unit_of_isAmple_anticanonicalClass
    (hFano :
      let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      (anticanonicalClass k X).IsAmple) :
    Scheme.Modules.IsCohomologicallyAcyclic (𝟙_ X.Modules) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  have hAnti : (anticanonicalSheaf k X).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, mk_anticanonicalSheaf]
    exact hFano
  have hAcyc := isCohomologicallyAcyclic_canonicalSheaf_tensor_of_isAmple k X d
    (anticanonicalSheaf k X) hAnti
  have hIso : (canonicalSheaf k X).obj ⊗ (anticanonicalSheaf k X).obj ≅ 𝟙_ X.Modules :=
    (InvertibleSheaf.tensorProductObjIso (canonicalSheaf k X) (anticanonicalSheaf k X)).symm ≪≫
      (SheafOfModules.isInvertible X).ι.mapIso (canonicalTensorAnticanonicalIsoTrivial k X) ≪≫
      InvertibleSheaf.trivialObjIsoUnit X
  exact (Scheme.Modules.isCohomologicallyAcyclic_congr hIso).mp hAcyc

/-- **Castelnuovo–Mumford regularity vanishing for `ω_{X/k} ⊗ L^{⊗ (d + 1)}`**: for an ample
invertible sheaf `L` and every degree `1 ≤ i ≤ d`,
`H^i(X, (ω_{X/k} ⊗ L^{⊗ (d + 1)}) ⊗ L^{⊗ (-i)}) = 0`. -/
theorem subsingleton_cohomology_canonicalSheaf_tensor_zpow_regularity (L : InvertibleSheaf X)
    (hL : L.IsAmple) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ d) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Subsingleton (Cohomology (((canonicalSheaf k X).obj ⊗ (L.zpow ((d : ℤ) + 1)).obj) ⊗
      (L.zpow (-(i : ℤ))).obj) i) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  obtain ⟨eZ⟩ := L.nonempty_tensor_zpow_iso ((d : ℤ) + 1) (-(i : ℤ))
  have hIso : ((canonicalSheaf k X).obj ⊗ (L.zpow ((d : ℤ) + 1)).obj) ⊗
        (L.zpow (-(i : ℤ))).obj ≅
      (canonicalSheaf k X).obj ⊗ (L.zpow ((d : ℤ) + 1 + -(i : ℤ))).obj :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ eZ
  exact (subsingleton_cohomology_congr hIso i).mpr
    (kodaira_vanishing_zpow_pos k X d L hL (by omega) (by omega))

end KodairaVanishingCorollariesCont

end AlgebraicGeometry
