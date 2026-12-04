/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MultiplierIdeal
public import PaperLib.RingTheory.Frobenius.TestIdealScheme

import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import PaperLib.AlgebraicGeometry.Cohomology.AlgebraSpreading
import PaperLib.AlgebraicGeometry.Cohomology.ClosedPointReduction
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ChartDivisorOrder
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.FiberRegularitySpreading
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

/-!
# Skoda's Theorem for Test Ideals and Valuative Multiplier Ideals

This module establishes Skoda's theorem for generalized test ideals (`ideal_testIdeal_skoda`,
`scheme_testIdeal_skoda`), generic separation of a pair of ideal sheaves on closed fibers over a
fraction-field base (`exists_basicOpen_genericReduction_not_le_of_not_le`), Skoda's theorem for
valuative multiplier ideals over `FractionRing A` deduced from large-characteristic agreement with
test ideals (`multiplierIdeal_skoda_of_isFractionRing`), and the resulting finite-basis
factorization of all multiplier ideals `𝒥(X, I^α) = I^n · J`
(`exists_finset_multiplierIdeal_eq_pow_mul`).

## Main results

* `ideal_pow_eq_bracketPow_mul_of_le`
* `ideal_testIdeal_skoda`
* `scheme_testIdeal_skoda`
* `exists_closedPoint_mem_basicOpen_ringChar_gt`
* `exists_basicOpen_genericReduction_not_le_of_not_le`
* `mul_multiplierIdeal_sub_one_le`
* `multiplierIdeal_skoda_of_isFractionRing`
* `exists_finset_multiplierIdeal_eq_pow_mul`

## References

* M. Blickle, M. Mustață, and K. E. Smith, *Discreteness and rationality of F-thresholds*,
  Michigan Math. J. **57** (2008), 43–61, DOI `10.1307/mmj/1220879396`, Proposition 2.25.
* N. Hara and K.-I. Yoshida, *A generalization of tight closure and multiplier ideals*,
  Trans. Amer. Math. Soc. **355** (2003), no. 8, 3143–3174, DOI `10.1090/S0002-9947-03-03285-9`.
* R. Lazarsfeld, *Positivity in Algebraic Geometry. II*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), vol. 49, Springer-Verlag, Berlin, 2004, ISBN `978-3-540-22534-8`, §9.6.
-/

public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities

/-! ### 1. Affine Chart Pullback and Model Helpers -/

section ModelChartHelpers

/-- For a pullback square `P = Y ×_{Spec A} Spec B` and an affine open `U ⊆ Y`, the sections on
`fst ⁻¹ᵁ U` are canonically isomorphic to `B ⊗[A] Γ(Y, U)` compatibly with `fst.app U`. -/
noncomputable def pullbackAffineOpenTensorEquiv {P Y : Scheme.{u}} {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] {fst : P ⟶ Y} {snd : P ⟶ Spec (.of B)}
    {g : Y ⟶ Spec (.of A)}
    (hpb : IsPullback fst snd g (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (U : Y.affineOpens) :
    let _ : Algebra A Γ(Y, U.1) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫ g.appLE ⊤ U.1 (g.preimage_top ▸ le_top)).hom.toAlgebra
    { e : (B ⊗[A] Γ(Y, U.1)) ≃+* Γ(P, fst ⁻¹ᵁ U.1) //
      ∀ d : Γ(Y, U.1), e (1 ⊗ₜ[A] d) = (fst.app U.1).hom d } := by
  intro _
  let D := Γ(Y, U.1)
  have hpb_res : IsPullback (fst ∣_ U.1) ((fst ⁻¹ᵁ U.1).ι ≫ snd) (U.1.ι ≫ g)
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    (isPullback_morphismRestrict fst U.1).paste_vert hpb
  have hφD : Spec.map (CommRingCat.ofHom (algebraMap A D)) = U.2.isoSpec.inv ≫ U.1.ι ≫ g := by
    have h1 := U.2.fromSpec_comp_eq_SpecMap g
    have h2 : U.2.fromSpec = U.2.isoSpec.inv ≫ U.1.ι := U.2.isoSpec_inv_ι
    exact h1.symm.trans (by rw [h2, Category.assoc])
  have hU_pb : IsPullback ((fst ∣_ U.1) ≫ U.2.isoSpec.hom) ((fst ⁻¹ᵁ U.1).ι ≫ snd)
      (Spec.map (CommRingCat.ofHom (algebraMap A D)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
    refine hpb_res.of_iso (Iso.refl _) U.2.isoSpec (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) ?_ (by simp)
    rw [Iso.refl_hom, Category.comp_id, hφD, Iso.hom_inv_id_assoc]
  let eU : (fst ⁻¹ᵁ U.1).toScheme ≅ Spec (.of (D ⊗[A] B)) :=
    hU_pb.isoPullback ≪≫ pullbackSpecIso A D B
  let eΓ : Γ(P, fst ⁻¹ᵁ U.1) ≃+* (D ⊗[A] B) :=
    (fst ⁻¹ᵁ U.1).topIso.symm.commRingCatIsoToRingEquiv.trans
      ((Scheme.Γ.mapIso eU.op).symm.commRingCatIsoToRingEquiv.trans
        (Scheme.ΓSpecIso (.of (D ⊗[A] B))).commRingCatIsoToRingEquiv)
  let incL : CommRingCat.of D ⟶ CommRingCat.of (D ⊗[A] B) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  have hcompL : eU.hom ≫ Spec.map incL = (fst ∣_ U.1) ≫ U.2.isoSpec.hom := by
    dsimp only [eU, incL]
    rw [Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_fst]
    exact hU_pb.isoPullback_hom_fst
  have hmor := congrArg
    (fun h : (fst ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of D) ↦
      (Scheme.ΓSpecIso (.of D)).inv ≫ h.appTop ≫ (fst ⁻¹ᵁ U.1).topIso.hom)
    hcompL
  have hLHS_hom : (Scheme.ΓSpecIso (.of D)).inv ≫ (eU.hom ≫ Spec.map incL).appTop ≫
      (fst ⁻¹ᵁ U.1).topIso.hom =
      incL ≫ (Scheme.ΓSpecIso (.of (D ⊗[A] B))).inv ≫
        eU.hom.appTop ≫ (fst ⁻¹ᵁ U.1).topIso.hom := by
    rw [Scheme.Hom.comp_appTop]
    simp only [← Category.assoc]
    rw [← Scheme.ΓSpecIso_inv_naturality]
  have hres_eq : U.1.topIso.inv ≫ (fst ∣_ U.1).appTop =
      fst.appLE U.1 (fst ⁻¹ᵁ U.1) le_rfl ≫ (fst ⁻¹ᵁ U.1).topIso.inv := by
    have h1 : (fst.resLE U.1 (fst ⁻¹ᵁ U.1) le_rfl).appTop =
        U.1.topIso.hom ≫ fst.appLE U.1 (fst ⁻¹ᵁ U.1) le_rfl ≫
          (fst ⁻¹ᵁ U.1).topIso.inv :=
      fst.resLE_app_top (U := U.1) (V := fst ⁻¹ᵁ U.1) le_rfl
    have heq := fst.resLE_eq_morphismRestrict (U := U.1)
    have hcongr : ∀ {g₁ g₂ : (fst ⁻¹ᵁ U.1).toScheme ⟶ U.1.toScheme},
        g₁ = g₂ → g₁.appTop = g₂.appTop := by rintro g _ rfl; rfl
    rw [← hcongr heq, h1]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hRHS_hom : (Scheme.ΓSpecIso (.of D)).inv ≫
      ((fst ∣_ U.1) ≫ U.2.isoSpec.hom).appTop ≫ (fst ⁻¹ᵁ U.1).topIso.hom =
      fst.app U.1 := by
    rw [Scheme.Hom.comp_appTop, U.2.isoSpec_hom_appTop]
    simp only [← Category.assoc]
    rw [show (Scheme.ΓSpecIso (.of D)).inv ≫ (Scheme.ΓSpecIso Γ(Y, U.1)).hom = 𝟙 _ from
      Iso.inv_hom_id _, Category.id_comp, hres_eq, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Scheme.Hom.appLE_eq_app]
  let eRing : (B ⊗[A] D) ≃+* Γ(P, fst ⁻¹ᵁ U.1) :=
    (Algebra.TensorProduct.comm A B D).toRingEquiv.trans eΓ.symm
  refine ⟨eRing, fun d ↦ ?_⟩
  apply eΓ.injective
  have h1 : eΓ (eRing ((1 : B) ⊗ₜ[A] d)) = d ⊗ₜ[A] (1 : B) := eΓ.apply_symm_apply _
  have heΓ_D : eΓ ((fst.app U.1).hom d) = d ⊗ₜ[A] (1 : B) := by
    apply eΓ.symm.injective
    rw [eΓ.symm_apply_apply]
    exact (ConcreteCategory.congr_hom (hLHS_hom.symm.trans (hmor.trans hRHS_hom)) d).symm
  exact h1.trans heΓ_D.symm

/-- Any model `M : X.ModelOver K A` admits a finite affine open cover of `M.model`. -/
theorem model_affineOpen_finite_cover {K : Type u} [Field K] {A : Subalgebra ℤ K}
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.ModelOver K A) :
    ∃ 𝒰 : Finset M.model.affineOpens, ⨆ U ∈ 𝒰, U.1 = ⊤ := by
  have hcov : (Set.univ : Set M.model) ⊆ ⋃ U : M.model.affineOpens, (U.1 : Set M.model) := by
    intro x _
    have hx : x ∈ (⨆ U : M.model.affineOpens, U.1 : M.model.Opens) := by
      rw [iSup_affineOpens_eq_top]
      trivial
    simpa [TopologicalSpace.Opens.mem_iSup] using hx
  obtain ⟨𝒰, h𝒰⟩ := isCompact_univ.elim_finite_subcover
    (fun U : M.model.affineOpens ↦ (U.1 : Set M.model)) (fun U ↦ U.1.isOpen) hcov
  refine ⟨𝒰, le_antisymm le_top fun x _ ↦ ?_⟩
  obtain ⟨U, hU_mem, hxU⟩ := Set.mem_iUnion₂.mp (h𝒰 (Set.mem_univ x))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨U, TopologicalSpace.Opens.mem_iSup.mpr ⟨hU_mem, hxU⟩⟩

/-- The generic-fiber morphism `M.toModel : X ⟶ M.model` is affine. -/
theorem isAffineHom_toModel {K : Type u} [Field K] {A : Subalgebra ℤ K}
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.ModelOver K A) :
    IsAffineHom M.toModel := by
  have _ : IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap A K))) :=
    isAffineHom_of_isAffine _
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback M.isPullback_toModel.flip
    inferInstance

/-- The closed-fiber inclusion `M.proj.fiberι t : M.fiber t ⟶ M.model` is affine. -/
theorem isAffineHom_fiberι {K : Type u} [Field K] {A : Subalgebra ℤ K}
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.ModelOver K A) (t : Spec (.of A)) :
    IsAffineHom (M.proj.fiberι t) := by
  have _ : IsAffineHom ((Spec (.of A)).fromSpecResidueField t) :=
    isAffineHom_of_isAffine _
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback M.proj ((Spec (.of A)).fromSpecResidueField t)).flip
    inferInstance

/-- Pullback square identifying `M.fiber t` with `M.model ×_{Spec A} Spec κ(t)`. -/
theorem isPullback_fiber_residueField {K : Type u} [Field K] {A : Subalgebra ℤ K}
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.ModelOver K A) (t : Spec (.of A)) :
    let _ : t.asIdeal.IsPrime := t.isPrime
    let eRes := Scheme.Spec.residueFieldIso (.of A) t
    IsPullback (M.proj.fiberι t)
      (M.proj.fiberToSpecResidueField t ≫ Spec.map eRes.inv)
      M.proj (Spec.map (CommRingCat.ofHom (algebraMap A t.asIdeal.ResidueField))) := by
  intro _ eRes
  have hpb : IsPullback (M.proj.fiberι t) (M.proj.fiberToSpecResidueField t)
      M.proj ((Spec (.of A)).fromSpecResidueField t) :=
    IsPullback.of_hasPullback M.proj ((Spec (.of A)).fromSpecResidueField t)
  refine hpb.of_iso (Iso.refl (M.proj.fiber t)) (Iso.refl M.model)
    (Scheme.Spec.mapIso eRes.symm.op) (Iso.refl (Spec (.of A)))
    (by simp) (by rw [Iso.refl_hom, Category.id_comp]; rfl) (by simp) ?_
  simp only [Iso.refl_hom, Category.comp_id]
  exact (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of A) t).symm

end ModelChartHelpers

/-! ### 2. Skoda's Theorem for Generalized Test Ideals -/

section TestIdealSkoda

private lemma sup_pow_le_iSup {R : Type*} [CommRing R] (I J : Ideal R) :
    ∀ n : ℕ, (I ⊔ J) ^ n ≤ ⨆ k ∈ Finset.range (n + 1), I ^ k * J ^ (n - k)
  | 0 => by
    rw [pow_zero]
    refine le_trans ?_ (le_iSup₂ (f := fun k (_ : k ∈ Finset.range 1) ↦ I ^ k * J ^ (0 - k))
      0 (Finset.mem_range.mpr Nat.zero_lt_one))
    simp
  | n + 1 => by
    rw [pow_succ]
    refine (Ideal.mul_mono_left (sup_pow_le_iSup I J n)).trans ?_
    rw [Submodule.iSup_mul]
    refine iSup_le fun k ↦ ?_
    rw [Submodule.iSup_mul]
    refine iSup_le fun hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Submodule.mul_sup]
    refine sup_le ?_ ?_
    · refine le_trans ?_ (le_iSup₂
        (f := fun j (_ : j ∈ Finset.range (n + 2)) ↦ I ^ j * J ^ (n + 1 - j))
        (k + 1) (Finset.mem_range.mpr (by omega)))
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub, pow_succ]
      calc I ^ k * J ^ (n - k) * I = (I ^ k * I) * J ^ (n - k) := by ac_rfl
        _ ≤ I ^ k * I * J ^ (n - k) := le_rfl
    · refine le_trans ?_ (le_iSup₂
        (f := fun j (_ : j ∈ Finset.range (n + 2)) ↦ I ^ j * J ^ (n + 1 - j))
        k (Finset.mem_range.mpr (by omega)))
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, pow_succ, mul_assoc]

private lemma bracketPow_le_pow {R : Type*} [CommRing R] (I : Ideal R) (q : ℕ) :
    I.bracketPow q ≤ I ^ q := by
  rw [Ideal.bracketPow_def, Ideal.span_le]
  rintro _ ⟨r, hr, rfl⟩
  exact Ideal.pow_mem_pow hr q

/-- **Pigeonhole factorization for powers of finitely generated ideals**: if `I = Ideal.span G`
with `G : Finset R`, `1 ≤ q`, and `G.card * q ≤ m + q`, then
`I ^ (m + q) = I.bracketPow q * I ^ m`. -/
theorem ideal_pow_eq_bracketPow_mul_of_le {R : Type*} [CommRing R] (G : Finset R) {q m : ℕ}
    (hq : 1 ≤ q) (hm : G.card * q ≤ m + q) :
    (Ideal.span (G : Set R)) ^ (m + q) =
      (Ideal.span (G : Set R)).bracketPow q * (Ideal.span (G : Set R)) ^ m := by
  classical
  refine le_antisymm ?_ ?_
  · induction G using Finset.induction generalizing m with
    | empty =>
      simp only [Finset.coe_empty, Ideal.span_empty]
      have hmq : m + q ≠ 0 := by omega
      rw [← Ideal.zero_eq_bot, zero_pow hmq, Ideal.zero_eq_bot]
      exact bot_le
    | @insert g G' hg ih =>
      have hcard : (insert g G').card = G'.card + 1 := Finset.card_insert_of_notMem hg
      rw [hcard] at hm
      let I : Ideal R := Ideal.span ((insert g G' : Finset R) : Set R)
      let J : Ideal R := Ideal.span (G' : Set R)
      have hIJ : I = Ideal.span {g} ⊔ J := by
        simp only [I, J, Finset.coe_insert, Ideal.span_insert]
      change I ^ (m + q) ≤ I.bracketPow q * I ^ m
      conv_lhs => rw [hIJ]
      refine (sup_pow_le_iSup (Ideal.span {g}) J (m + q)).trans
        (iSup_le fun k ↦ iSup_le fun hk ↦ ?_)
      have hk_le : k ≤ m + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hg_mem : g ∈ I := Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self g G'))
      have hJ_le : J ≤ I := Ideal.span_mono (Finset.coe_subset.mpr (Finset.subset_insert g G'))
      have hg_le : Ideal.span {g} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg_mem)
      by_cases hqk : q ≤ k
      · have hsplit : k = q + (k - q) := by omega
        have hrem : (k - q) + (m + q - k) = m := by omega
        have hgq : (Ideal.span {g}) ^ q ≤ I.bracketPow q := by
          rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff,
            Ideal.bracketPow_def]
          exact Ideal.subset_span ⟨g, hg_mem, rfl⟩
        calc (Ideal.span {g}) ^ k * J ^ (m + q - k)
            = (Ideal.span {g}) ^ q * ((Ideal.span {g}) ^ (k - q) * J ^ (m + q - k)) := by
              conv_lhs => arg 1; rw [hsplit]
              rw [pow_add, mul_assoc]
          _ ≤ I.bracketPow q * (I ^ (k - q) * I ^ (m + q - k)) :=
              Ideal.mul_mono hgq (Ideal.mul_mono (Ideal.pow_right_mono hg_le _)
                (Ideal.pow_right_mono hJ_le _))
          _ = I.bracketPow q * I ^ m := by rw [← pow_add, hrem]
      · have hk_lt : k < q := not_le.mp hqk
        rcases eq_or_ne G' ∅ with rfl | hG'_ne
        · have hJ_bot : J = ⊥ := by simp [J]
          have hpos : m + q - k ≠ 0 := by omega
          rw [hJ_bot, ← Ideal.zero_eq_bot, zero_pow hpos, mul_zero, Ideal.zero_eq_bot]
          exact bot_le
        · have hG'_pos : 1 ≤ G'.card :=
            Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hG'_ne)
          have hGq_le_m : G'.card * q ≤ m := by
            have h1 : G'.card * q + q ≤ m + q := by simpa [add_mul, one_mul] using hm
            omega
          have hq_le_m : q ≤ m := (Nat.le_mul_of_pos_left q hG'_pos).trans hGq_le_m
          have hm_ge : k ≤ m := hk_lt.le.trans hq_le_m
          have hsub : m + q - k = (m - k) + q := by omega
          have hih_cond : G'.card * q ≤ (m - k) + q := by omega
          have hJ_pow : J ^ ((m - k) + q) ≤ J.bracketPow q * J ^ (m - k) := ih hih_cond
          have hJb_le : J.bracketPow q ≤ I.bracketPow q := by
            rw [Ideal.bracketPow_def, Ideal.bracketPow_def, Ideal.span_le]
            rintro _ ⟨r, hr, rfl⟩
            exact Ideal.subset_span ⟨r, hJ_le hr, rfl⟩
          have hrem : k + (m - k) = m := by omega
          calc (Ideal.span {g}) ^ k * J ^ (m + q - k)
              = (Ideal.span {g}) ^ k * J ^ ((m - k) + q) := by rw [hsub]
            _ ≤ (Ideal.span {g}) ^ k * (J.bracketPow q * J ^ (m - k)) :=
                Ideal.mul_mono_right hJ_pow
            _ = J.bracketPow q * ((Ideal.span {g}) ^ k * J ^ (m - k)) := by ac_rfl
            _ ≤ I.bracketPow q * (I ^ k * I ^ (m - k)) :=
                Ideal.mul_mono hJb_le (Ideal.mul_mono (Ideal.pow_right_mono hg_le _)
                  (Ideal.pow_right_mono hJ_le _))
            _ = I.bracketPow q * I ^ m := by rw [← pow_add, hrem]
  · calc (Ideal.span (G : Set R)).bracketPow q * (Ideal.span (G : Set R)) ^ m
        ≤ (Ideal.span (G : Set R)) ^ q * (Ideal.span (G : Set R)) ^ m :=
          Ideal.mul_mono_left (bracketPow_le_pow _ q)
      _ = (Ideal.span (G : Set R)) ^ (m + q) := by rw [← pow_add, add_comm]

/-- **Skoda's theorem for generalized test ideals** (Blickle–Mustață–Smith 2008, Prop. 2.25):
if `I = Ideal.span G` in a Noetherian ring `R` of prime characteristic `p` with flat and finite
Frobenius, then `I.testIdeal p α = I * I.testIdeal p (α - 1)` for all `α ≥ max G.card 1`. -/
theorem ideal_testIdeal_skoda {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) (G : Finset R)
    {α : ℝ} (hα : (max G.card 1 : ℝ) ≤ α) :
    (Ideal.span (G : Set R)).testIdeal p α =
      Ideal.span (G : Set R) * (Ideal.span (G : Set R)).testIdeal p (α - 1) := by
  have h1_le : (1 : ℝ) ≤ α := (le_max_right (G.card : ℝ) 1).trans (by exact_mod_cast hα)
  have hs_le : (G.card : ℝ) ≤ α := (le_max_left (G.card : ℝ) 1).trans (by exact_mod_cast hα)
  have hα0 : 0 ≤ α - 1 := sub_nonneg.mpr h1_le
  let I : Ideal R := Ideal.span (G : Set R)
  rw [Ideal.testIdeal_def, Ideal.testIdeal_def, Submodule.mul_iSup]
  refine iSup_congr fun e ↦ ?_
  let q : ℕ := p ^ (e : ℕ)
  have hq : 1 ≤ q := Nat.one_le_pow _ p (Fact.out : p.Prime).pos
  have hceil : ⌈α * (p : ℝ) ^ (e : ℕ)⌉₊ = ⌈(α - 1) * (p : ℝ) ^ (e : ℕ)⌉₊ + q := by
    have heq : α * (p : ℝ) ^ (e : ℕ) = (α - 1) * (p : ℝ) ^ (e : ℕ) + (q : ℝ) := by
      dsimp only [q]; push_cast; ring
    rw [heq]
    exact Nat.ceil_add_natCast (mul_nonneg hα0 (by positivity)) q
  have hcard_le : G.card * q ≤ ⌈(α - 1) * (p : ℝ) ^ (e : ℕ)⌉₊ + q := by
    rw [← hceil]
    have hreal : ((G.card * q : ℕ) : ℝ) ≤ α * (p : ℝ) ^ (e : ℕ) := by
      dsimp only [q]; push_cast
      exact mul_le_mul_of_nonneg_right hs_le (by positivity)
    exact_mod_cast hreal.trans (Nat.le_ceil _)
  rw [hceil, ideal_pow_eq_bracketPow_mul_of_le G hq hcard_le,
    Ideal.frobeniusRoot_bracketPow_mul p hflat hfin (e : ℕ)]

/-- **Scheme-level Skoda theorem for test ideals**: if `Y` is $F$-finite regular of prime
characteristic `p` and covered by `𝒰 : Finset Y.affineOpens` on each of which `J.ideal U` is
generated by at most `s` elements (`1 ≤ s`), then `Y.testIdeal p J α = J * Y.testIdeal p J (α - 1)`
for all `α ≥ s`. -/
theorem scheme_testIdeal_skoda {p : ℕ} {Y : Scheme.{u}} (hY : Y.IsFFiniteRegularOfChar p)
    (J : Y.IdealSheafData) (𝒰 : Finset Y.affineOpens) (h𝒰 : ⨆ U ∈ 𝒰, U.1 = ⊤) (s : ℕ)
    (hs : 1 ≤ s) (hgen : ∀ U ∈ 𝒰, ∃ G : Finset Γ(Y, U.1), G.card ≤ s ∧ J.ideal U = Ideal.span G)
    {α : ℝ} (hα : (s : ℝ) ≤ α) :
    Y.testIdeal p J α = J * Y.testIdeal p J (α - 1) := by
  have _ : Fact p.Prime := hY.1
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun U : {U // U ∈ 𝒰} ↦ U.1) ?_ fun U ↦ ?_
  · rw [← h𝒰]
    exact le_antisymm
      (iSup_le fun U ↦ le_iSup₂ (f := fun (V : Y.affineOpens) (_ : V ∈ 𝒰) ↦ V.1) U.1 U.2)
      (iSup₂_le fun U hU ↦ le_iSup (fun V : {V // V ∈ 𝒰} ↦ V.1.1) ⟨U, hU⟩)
  · rw [Scheme.ideal_testIdeal_eq hY J α U.1, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
      Scheme.ideal_testIdeal_eq hY J (α - 1) U.1]
    rcases Set.eq_empty_or_nonempty (U.1.1 : Set Y) with hemp | hne
    · have hbot : U.1.1 = ⊥ := TopologicalSpace.Opens.ext hemp
      have hsub : Subsingleton Γ(Y, U.1.1) :=
        hbot ▸ CommRingCat.subsingleton_of_isTerminal Y.sheaf.isTerminalOfEmpty
      exact Ideal.ext fun x ↦ ⟨fun _ ↦ @Subsingleton.elim _ hsub x 0 ▸ Ideal.zero_mem _,
        fun _ ↦ @Subsingleton.elim _ hsub x 0 ▸ Ideal.zero_mem _⟩
    · obtain ⟨_, _, hflat, hfin⟩ := hY.2 U.1 hne
      obtain ⟨G, hG_card, hG_eq⟩ := hgen U.1 U.2
      have hα_G : (max G.card 1 : ℝ) ≤ α := by
        have hG_r : (G.card : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hG_card
        have h1_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        exact (max_le hG_r h1_r).trans hα
      rw [hG_eq]
      exact ideal_testIdeal_skoda p hflat hfin G hα_G

end TestIdealSkoda

/-! ### 3. Closed Points of Large Residue Characteristic in Basic Opens -/

section ClosedPointHelpers

/-- Every nonempty basic open `PrimeSpectrum.basicOpen a ⊆ Spec A` of a finitely generated
`ℤ`-subalgebra `A ⊆ K` (`CharZero K`) contains closed points of arbitrarily large residue
characteristic. -/
theorem exists_closedPoint_mem_basicOpen_ringChar_gt {K : Type u} [Field K] [CharZero K]
    {A : Subalgebra ℤ K} (hA : A.FG) {a : A} (ha : a ≠ 0) (N : ℕ) :
    ∃ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) ∧
      t ∈ PrimeSpectrum.basicOpen a ∧ N < Scheme.specResidueChar t := by
  obtain ⟨B, _, _, _, hB_fg, hB_loc⟩ := AlgebraicGeometry.exists_adjoinInv A hA ha
  have _ : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
  have _ : Algebra.FiniteType ℤ B := (Subalgebra.fg_iff_finiteType B).mp hB_fg
  obtain ⟨N₀, hN₀⟩ := AlgebraicGeometry.exists_closedPoint_ringChar_eq_for_cofinite_primes B hB_fg
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (max N N₀ + 1)
  have hp_N₀ : N₀ < p := by omega
  have hp_N : N < p := by omega
  obtain ⟨t', ht'_cl, ht'_char⟩ := hN₀ p hp_prime hp_N₀
  let t : PrimeSpectrum A := PrimeSpectrum.comap (algebraMap A B) t'
  have ht_bo : t ∈ PrimeSpectrum.basicOpen a := by
    rw [PrimeSpectrum.mem_basicOpen]
    intro ha_mem
    have hunit : IsUnit (algebraMap A B a) :=
      IsLocalization.map_units B (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)
    exact t'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha_mem hunit)
  have _ : t'.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal t').mp ht'_cl
  have _ : Finite (B ⧸ t'.asIdeal) :=
    AlgebraicGeometry.finite_quotient_of_isMaximal t'.asIdeal
  let ψ : A ⧸ t.asIdeal →+* B ⧸ t'.asIdeal :=
    Ideal.Quotient.lift t.asIdeal ((Ideal.Quotient.mk t'.asIdeal).comp (algebraMap A B))
      fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hxy' : Ideal.Quotient.mk t'.asIdeal (algebraMap A B r) =
        Ideal.Quotient.mk t'.asIdeal (algebraMap A B s) := hxy
    have h0 : Ideal.Quotient.mk t'.asIdeal (algebraMap A B (r - s)) = 0 := by
      rw [map_sub, map_sub, hxy', sub_self]
    have hmem : r - s ∈ t.asIdeal := Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    exact Ideal.Quotient.eq.mpr hmem
  have _ : Finite (A ⧸ t.asIdeal) := Finite.of_injective ψ hψ_inj
  have _ : IsDomain (A ⧸ t.asIdeal) := Ideal.Quotient.isDomain t.asIdeal
  have ht_max : t.asIdeal.IsMaximal :=
    Ideal.Quotient.maximal_of_isField t.asIdeal (Finite.isField_of_domain (A ⧸ t.asIdeal))
  have ht_cl : IsClosed ({t} : Set (Spec (.of A))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mpr ht_max
  have hchar_eq : ringChar (A ⧸ t.asIdeal) = p := by
    have hcpB : CharP (B ⧸ t'.asIdeal) p := ht'_char ▸ ringChar.charP (B ⧸ t'.asIdeal)
    have hcp : CharP (A ⧸ t.asIdeal) p :=
      ⟨fun n ↦ by
        rw [← (CharP.cast_eq_zero_iff (B ⧸ t'.asIdeal) p n)]
        constructor
        · intro h; rw [← map_natCast ψ n, h, map_zero]
        · intro h; apply hψ_inj; rw [map_natCast, map_zero, h]⟩
    exact CharP.eq (A ⧸ t.asIdeal) (ringChar.charP _) hcp
  have hres_char : Scheme.specResidueChar (t : Spec (.of A)) = p := by
    have hq : CharP (A ⧸ t.asIdeal) p := hchar_eq ▸ ringChar.charP (A ⧸ t.asIdeal)
    let _ : t.asIdeal.IsPrime := t.isPrime
    let φ : A ⧸ t.asIdeal →+* t.asIdeal.ResidueField :=
      Ideal.Quotient.lift t.asIdeal (algebraMap A t.asIdeal.ResidueField) fun x hx ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr (by
          change algebraMap A (Localization.AtPrime t.asIdeal) x ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime t.asIdeal)
          exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
            (Localization.AtPrime t.asIdeal) t.asIdeal x).mpr hx)
    have hφ_inj : Function.Injective φ := by
      let _ : Field (A ⧸ t.asIdeal) := Ideal.Quotient.field t.asIdeal
      exact φ.injective
    have hres_cp : CharP t.asIdeal.ResidueField p :=
      ⟨fun n ↦ by
        rw [← (CharP.cast_eq_zero_iff (A ⧸ t.asIdeal) p n)]
        constructor
        · intro h; apply hφ_inj; rw [map_natCast, map_zero, h]
        · intro h; rw [← map_natCast φ n, h, map_zero]⟩
    let tSpec : Spec (.of A) := t
    let eRes : ((Spec (.of A)).residueField tSpec) ≃+* t.asIdeal.ResidueField :=
      (Scheme.Spec.residueFieldIso (.of A) tSpec).commRingCatIsoToRingEquiv
    have hspec_cp : CharP ((Spec (.of A)).residueField tSpec) p :=
      ⟨fun n ↦ by
        rw [← (CharP.cast_eq_zero_iff t.asIdeal.ResidueField p n)]
        constructor
        · intro h; rw [← map_natCast eRes.toRingHom n, h, map_zero]
        · intro h; apply eRes.injective; rw [map_natCast, map_zero, h]⟩
    change ringChar ((Spec (.of A)).residueField tSpec) = p
    exact CharP.eq ((Spec (.of A)).residueField tSpec) (ringChar.charP _) hspec_cp
  exact ⟨t, ht_cl, ht_bo, hres_char ▸ hp_N⟩

end ClosedPointHelpers

/-! ### 4. Generic Separation of a Single Pair of Ideal Sheaves over `FractionRing A` -/

section SinglePairSeparation

/-- When `K = FractionRing A`, every element of `K ⊗[A] R` can be cleared to `1 ⊗ₜ r` by a
nonzero scalar from `A`. -/
theorem exists_nz_smul_eq_one_tmul {A K R : Type u} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [CommRing R] [Algebra A R] (x : K ⊗[A] R) :
    ∃ (d : A) (r : R), d ≠ 0 ∧ (algebraMap A K d ⊗ₜ[A] (1 : R)) * x = 1 ⊗ₜ[A] r := by
  induction x using TensorProduct.inductionOn with
  | tmul k r =>
    obtain ⟨⟨a, s⟩, hks⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) k
    have hs_ne : (s : A) ≠ 0 := nonZeroDivisors.ne_zero s.2
    have hsk : algebraMap A K (s : A) * k = algebraMap A K a := by
      rw [← hks]
      exact IsLocalization.mk'_spec' K a s
    refine ⟨(s : A), a • r, hs_ne, ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, hsk, one_mul, ← mul_one (algebraMap A K a),
      ← Algebra.smul_def, TensorProduct.smul_tmul]
  | add x y ihx ihy =>
    obtain ⟨d₁, r₁, hd₁, hx⟩ := ihx
    obtain ⟨d₂, r₂, hd₂, hy⟩ := ihy
    refine ⟨d₁ * d₂, d₂ • r₁ + d₁ • r₂, mul_ne_zero hd₁ hd₂, ?_⟩
    have hm1 : (algebraMap A K (d₁ * d₂) ⊗ₜ[A] (1 : R)) * x = (1 : K) ⊗ₜ[A] (d₂ • r₁) := by
      have h1 : (algebraMap A K (d₁ * d₂) ⊗ₜ[A] (1 : R)) =
          (algebraMap A K d₂ ⊗ₜ[A] (1 : R)) * (algebraMap A K d₁ ⊗ₜ[A] (1 : R)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, map_mul, mul_comm, one_mul]
      rw [h1, mul_assoc, hx, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        ← mul_one (algebraMap A K d₂), ← Algebra.smul_def, TensorProduct.smul_tmul]
    have hm2 : (algebraMap A K (d₁ * d₂) ⊗ₜ[A] (1 : R)) * y = (1 : K) ⊗ₜ[A] (d₁ • r₂) := by
      have h2 : (algebraMap A K (d₁ * d₂) ⊗ₜ[A] (1 : R)) =
          (algebraMap A K d₁ ⊗ₜ[A] (1 : R)) * (algebraMap A K d₂ ⊗ₜ[A] (1 : R)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, map_mul, one_mul]
      rw [h2, mul_assoc, hy, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        ← mul_one (algebraMap A K d₁), ← Algebra.smul_def, TensorProduct.smul_tmul]
    rw [mul_add, hm1, hm2, TensorProduct.tmul_add]

/-- When `IsFractionRing A K`, every ideal `J` of `K ⊗[A] R` is extended from its contraction
along `R → K ⊗[A] R`. -/
theorem ideal_map_comap_eq_self_of_isFractionRing {A K R : Type u} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [CommRing R] [Algebra A R]
    (J : Ideal (K ⊗[A] R)) :
    (J.comap (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := R)).toRingHom).map
      (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := R)).toRingHom = J := by
  refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
  obtain ⟨d, r, hd, hdx⟩ := exists_nz_smul_eq_one_tmul (A := A) (K := K) x
  have hr_mem :
      r ∈ J.comap (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := R)).toRingHom := by
    rw [Ideal.mem_comap]
    change (1 : K) ⊗ₜ[A] r ∈ J
    rw [← hdx]
    exact J.mul_mem_left _ hx
  have hdK : algebraMap A K d ≠ 0 := by
    intro h0
    exact hd ((IsFractionRing.injective A K) (h0.trans (map_zero _).symm))
  have hx_eq : x = ((algebraMap A K d)⁻¹ ⊗ₜ[A] (1 : R)) * ((1 : K) ⊗ₜ[A] r) := by
    rw [← hdx, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hdK, one_mul]
    change x = 1 * x
    rw [one_mul]
  rw [hx_eq]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hr_mem)

private lemma tensor_ne_zero_of_free_of_baseChange_ne_zero {A K A_t κ M : Type u}
    [CommRing A] [Field K] [CommRing A_t] [Field κ] [AddCommGroup M]
    [Module A M] [Algebra A K] [Algebra A A_t] [Algebra A κ]
    [Algebra A_t K] [IsScalarTower A A_t K] [Algebra A_t κ] [IsScalarTower A A_t κ]
    (hKM : Nontrivial (K ⊗[A] M)) (hfree : Module.Free A_t (A_t ⊗[A] M)) :
    Nontrivial (κ ⊗[A] M) := by
  let eK := TensorProduct.AlgebraTensorModule.cancelBaseChange A A_t K K M
  have hAtM_nontriv : Nontrivial (A_t ⊗[A] M) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hK_sub : Subsingleton (K ⊗[A_t] (A_t ⊗[A] M)) := inferInstance
    exact not_subsingleton (K ⊗[A] M) (eK.symm.toEquiv.subsingleton)
  let b := Module.Free.chooseBasis A_t (A_t ⊗[A] M)
  obtain ⟨i₀⟩ := b.index_nonempty
  let bκ := b.baseChange κ
  have hκ_nontriv : Nontrivial (κ ⊗[A_t] (A_t ⊗[A] M)) := by
    refine ⟨⟨bκ i₀, 0, fun h0 ↦ ?_⟩⟩
    have h1 : bκ.repr (bκ i₀) i₀ = (1 : κ) := by simp
    rw [h0, LinearEquiv.map_zero, Finsupp.zero_apply] at h1
    exact one_ne_zero h1.symm
  let eκ := TensorProduct.AlgebraTensorModule.cancelBaseChange A A_t κ κ M
  exact eκ.injective.nontrivial

/-- If `A_t` is flat over `A`, `A_t ⊗[A] (R ⧸ L₁)` is flat over `A_t`, and `κ ⊗[A] (L₁ / L₂)` is
nontrivial (with `L₂ ≤ L₁`), then `Ideal.map (1 ⊗ ·) L₁` is not contained in `Ideal.map (1 ⊗ ·) L₂`
in `κ ⊗[A] R`. -/
theorem not_map_le_map_tensor_of_flat_quotient {A A_t κ R : Type u}
    [CommRing A] [CommRing A_t] [Field κ] [CommRing R]
    [Algebra A A_t] [Module.Flat A A_t] [Algebra A κ] [Algebra A R]
    [Algebra A_t κ] [IsScalarTower A A_t κ]
    {L₁ L₂ : Ideal R} (hL : L₂ ≤ L₁)
    (hflat : Module.Flat A_t (A_t ⊗[A] (R ⧸ L₁)))
    (hnt : Nontrivial (κ ⊗[A] (Submodule.map L₂.mkQ L₁))) :
    ¬ Ideal.map (Algebra.TensorProduct.includeRight (R := A) (A := κ) (B := R)).toRingHom L₁ ≤
      Ideal.map (Algebra.TensorProduct.includeRight (R := A) (A := κ) (B := R)).toRingHom L₂ := by
  let Q₂ := R ⧸ L₂
  let Q₁ := R ⧸ L₁
  let N : Submodule R Q₂ := Submodule.map L₂.mkQ L₁
  let ι : N →ₗ[A] Q₂ := N.subtype.restrictScalars A
  let π : Q₂ →ₗ[A] Q₁ := (Submodule.factor hL).restrictScalars A
  have hex : Function.Exact ι π := by
    intro x
    change Submodule.factor hL x = 0 ↔ x ∈ Set.range ι
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk L₁ r = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hr
      exact ⟨⟨L₂.mkQ r, Submodule.mem_map_of_mem hr⟩, rfl⟩
    · rintro ⟨⟨_, hr⟩, heq⟩
      rw [Submodule.mem_map] at hr
      obtain ⟨r', hr', hr'eq⟩ := hr
      have hdiff : r - r' ∈ L₂ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        have h1 : Ideal.Quotient.mk L₂ r' = Ideal.Quotient.mk L₂ r := hr'eq.trans heq
        rw [h1, sub_self]
      have : r = (r - r') + r' := by abel
      rw [this]
      exact L₁.add_mem (hL hdiff) hr'
  have hπ_surj : Function.Surjective π := Submodule.factor_surjective hL
  have hι_inj : Function.Injective ι := Subtype.val_injective
  have hιAt_inj : Function.Injective (ι.baseChange A_t) :=
    Module.Flat.lTensor_preserves_injective_linearMap ι hι_inj
  have hπAt_surj : Function.Surjective (π.baseChange A_t) :=
    LinearMap.lTensor_surjective A_t hπ_surj
  have hexAt : Function.Exact (ι.baseChange A_t) (π.baseChange A_t) :=
    Module.Flat.lTensor_exact A_t hex
  have hκ_inj_At : Function.Injective ((ι.baseChange A_t).lTensor κ) :=
    LinearMap.lTensor_injective_of_exact_of_flat (π.baseChange A_t) hπAt_surj
      (ι.baseChange A_t) hιAt_inj hexAt κ
  let eN := TensorProduct.AlgebraTensorModule.cancelBaseChange A A_t κ κ N
  let eQ₂ := TensorProduct.AlgebraTensorModule.cancelBaseChange A A_t κ κ Q₂
  have hcomm : ∀ z : κ ⊗[A_t] (A_t ⊗[A] N),
      eQ₂ (((ι.baseChange A_t).lTensor κ) z) = (ι.lTensor κ) (eN z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c y =>
      induction y using TensorProduct.inductionOn with
      | tmul a n =>
        simp only [LinearMap.lTensor_tmul, LinearMap.baseChange_tmul, eQ₂, eN,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hy₁, hy₂]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
  have hι_κ_inj : Function.Injective (ι.lTensor κ) := by
    intro x y hxy
    apply eN.symm.injective
    apply hκ_inj_At
    apply eQ₂.injective
    rw [hcomm, hcomm, eN.apply_symm_apply, eN.apply_symm_apply, hxy]
  intro hle
  let inc : R →+* κ ⊗[A] R :=
    (Algebra.TensorProduct.includeRight (R := A) (A := κ) (B := R)).toRingHom
  let ψ_R : (κ ⊗[A] R) →+* (κ ⊗[A] Q₂) :=
    (Algebra.TensorProduct.map (AlgHom.id A κ) (Ideal.Quotient.mkₐ A L₂)).toRingHom
  have hker_le : L₂.map inc ≤ RingHom.ker ψ_R := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change (Algebra.TensorProduct.map (AlgHom.id A κ) (Ideal.Quotient.mkₐ A L₂))
      ((1 : κ) ⊗ₜ[A] r) = 0
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hr, TensorProduct.tmul_zero]
  have hcomp_zero : ∀ z : κ ⊗[A] N, (ι.lTensor κ) z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c n =>
      rcases n with ⟨q, hq⟩
      rw [Submodule.mem_map] at hq
      obtain ⟨r, hr, rfl⟩ := hq
      have h1 : (ι.lTensor κ) (c ⊗ₜ[A] ⟨L₂.mkQ r, Submodule.mem_map_of_mem hr⟩) =
          c ⊗ₜ[A] Ideal.Quotient.mk L₂ r := rfl
      rw [h1]
      have h2 : c ⊗ₜ[A] Ideal.Quotient.mk L₂ r = ψ_R (c ⊗ₜ[A] r) := by
        change c ⊗ₜ[A] Ideal.Quotient.mk L₂ r =
          (Algebra.TensorProduct.map (AlgHom.id A κ) (Ideal.Quotient.mkₐ A L₂)) (c ⊗ₜ[A] r)
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [h2]
      have hmem : c ⊗ₜ[A] r ∈ L₂.map inc := by
        have hc : c ⊗ₜ[A] r = (c ⊗ₜ[A] (1 : R)) * inc r := by
          change c ⊗ₜ[A] r = (c ⊗ₜ[A] (1 : R)) * ((1 : κ) ⊗ₜ[A] r)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hc]
        exact Ideal.mul_mem_left _ _ (hle (Ideal.mem_map_of_mem inc hr))
      exact RingHom.mem_ker.mp (hker_le hmem)
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, hz₁, hz₂, add_zero]
  obtain ⟨x, y, hxy⟩ := hnt
  exact hxy (hι_κ_inj ((hcomp_zero x).trans (hcomp_zero y).symm))

private lemma exists_basicOpen_not_map_le_of_not_map_le_fractionRing {A K R_A : Type u}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    [CommRing R_A] [Algebra A R_A] [Algebra.FiniteType A R_A]
    {L₁ L₂ : Ideal R_A}
    (hnot_L :
      ¬ L₁.map (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := R_A)).toRingHom ≤
        L₂.map (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := R_A)).toRingHom) :
    ∃ a : A, a ≠ 0 ∧ ∀ t : PrimeSpectrum A, t ∈ PrimeSpectrum.basicOpen a →
      let _ : t.asIdeal.IsPrime := t.isPrime
      ¬ L₁.map (Algebra.TensorProduct.includeRight (R := A)
          (A := t.asIdeal.ResidueField) (B := R_A)).toRingHom ≤
        L₂.map (Algebra.TensorProduct.includeRight (R := A)
          (A := t.asIdeal.ResidueField) (B := R_A)).toRingHom := by
  classical
  have _ : IsNoetherianRing R_A := Algebra.FiniteType.isNoetherianRing A R_A
  let incK : R_A →+* K ⊗[A] R_A :=
    (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := R_A)).toRingHom
  let L₁' : Ideal R_A := L₁ ⊔ L₂
  have hL₂_le : L₂ ≤ L₁' := le_sup_right
  let Q₁ := R_A ⧸ L₁'
  let N : Submodule R_A (R_A ⧸ L₂) := Submodule.map L₂.mkQ L₁'
  have _ : Module.Finite R_A Q₁ :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R_A L₁').toLinearMap
      Ideal.Quotient.mk_surjective
  have _ : Module.Finite R_A N :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
  have hKN_nontriv : Nontrivial (K ⊗[A] N) := by
    have hex_r : ∃ r ∈ L₁, incK r ∉ L₂.map incK := by
      by_contra h
      push Not at h
      exact hnot_L (Ideal.map_le_iff_le_comap.mpr fun r hr ↦ h r hr)
    obtain ⟨r, hr₁, hr₂⟩ := hex_r
    let n₀ : N :=
      ⟨L₂.mkQ r, Submodule.mem_map_of_mem ((le_sup_left : L₁ ≤ L₁') hr₁)⟩
    refine ⟨⟨(1 : K) ⊗ₜ[A] n₀, 0, fun h0 ↦ ?_⟩⟩
    have hloc : LocalizedModule.mk n₀ (1 : nonZeroDivisors A) = 0 := by
      let eL := LocalizedModule.equivTensorProduct (nonZeroDivisors A) N
      let eK := IsLocalization.algEquiv (nonZeroDivisors A) (Localization (nonZeroDivisors A)) K
      let eT : Localization (nonZeroDivisors A) ⊗[A] N ≃ₗ[A] K ⊗[A] N :=
        TensorProduct.congr (eK.toLinearEquiv.restrictScalars A) (LinearEquiv.refl A N)
      apply eL.injective
      apply eT.injective
      rw [LinearEquiv.map_zero, LinearEquiv.map_zero]
      have h1 : eL (LocalizedModule.mk n₀ (1 : nonZeroDivisors A)) =
          (1 : Localization (nonZeroDivisors A)) ⊗ₜ[A] n₀ := by
        rw [LocalizedModule.equivTensorProduct_apply_mk]
        congr 1
        exact (Localization.mk_one_eq_algebraMap 1).trans (map_one _)
      rw [h1]
      change eK 1 ⊗ₜ[A] n₀ = 0
      rw [map_one]
      exact h0
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hloc
    obtain ⟨u, hu⟩ := hloc
    have hs_ne : u.1 ≠ 0 := nonZeroDivisors.ne_zero u.2
    have hs_kill : u.1 • n₀ = 0 := by
      change u.1 • (1 : nonZeroDivisors A).1 • n₀ = u.1 • (1 : nonZeroDivisors A).1 • 0 at hu
      rw [Submonoid.coe_one, one_smul, one_smul, smul_zero] at hu
      exact hu
    let s : A := u.1
    have hsr_mem : s • r ∈ L₂ := by
      have hmk : Ideal.Quotient.mk L₂ (s • r) = 0 := by
        have hval := congrArg Subtype.val hs_kill
        change s • Ideal.Quotient.mk L₂ r = 0 at hval
        change (Ideal.Quotient.mkₐ A L₂) (s • r) = 0
        rw [map_smul]
        exact hval
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
    have hsK : algebraMap A K s ≠ 0 := fun hz ↦
      hs_ne ((IsFractionRing.injective A K) (hz.trans (map_zero _).symm))
    have hinc_sr : incK (s • r) = (algebraMap A K s ⊗ₜ[A] (1 : R_A)) * incK r := by
      change (1 : K) ⊗ₜ[A] (s • r) = (algebraMap A K s ⊗ₜ[A] (1 : R_A)) * ((1 : K) ⊗ₜ[A] r)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
    have hmem_sr : incK (s • r) ∈ L₂.map incK := Ideal.mem_map_of_mem incK hsr_mem
    rw [hinc_sr] at hmem_sr
    have hmem_r : incK r ∈ L₂.map incK := by
      have heq : incK r = ((algebraMap A K s)⁻¹ ⊗ₜ[A] (1 : R_A)) *
          ((algebraMap A K s ⊗ₜ[A] (1 : R_A)) * incK r) := by
        rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hsK, one_mul]
        change incK r = 1 * incK r
        rw [one_mul]
      rw [heq]
      exact Ideal.mul_mem_left _ _ hmem_sr
    exact hr₂ hmem_r
  have hbot : (⊥ : Ideal A) ∈ minimalPrimes A :=
    ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ ↦ bot_le⟩
  have hnhds₁ := Module.freeLocus_mem_nhds_of_mem_minimalPrimes (A := A) (B := R_A) Q₁ hbot
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff] at hnhds₁
  obtain ⟨_, ⟨a₁, rfl⟩, ha₁_bot, ha₁_sub⟩ := hnhds₁
  have ha₁_ne : a₁ ≠ 0 := by
    have h1 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen a₁ := ha₁_bot
    rw [PrimeSpectrum.mem_basicOpen] at h1
    exact fun h0 ↦ h1 (h0 ▸ Submodule.zero_mem _)
  have hnhds₂ := Module.freeLocus_mem_nhds_of_mem_minimalPrimes (A := A) (B := R_A) N hbot
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff] at hnhds₂
  obtain ⟨_, ⟨a₂, rfl⟩, ha₂_bot, ha₂_sub⟩ := hnhds₂
  have ha₂_ne : a₂ ≠ 0 := by
    have h2 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen a₂ := ha₂_bot
    rw [PrimeSpectrum.mem_basicOpen] at h2
    exact fun h0 ↦ h2 (h0 ▸ Submodule.zero_mem _)
  refine ⟨a₁ * a₂, mul_ne_zero ha₁_ne ha₂_ne, fun t hta ↦ ?_⟩
  intro _ hle_L₁
  rw [PrimeSpectrum.basicOpen_mul] at hta
  let κ : Type u := t.asIdeal.ResidueField
  let A_t := Localization.AtPrime t.asIdeal
  have _ : Module.Flat A A_t := IsLocalization.flat A_t t.asIdeal.primeCompl
  have hAt_free₁ : Module.Free A_t (A_t ⊗[A] Q₁) :=
    (Module.mem_freeLocus_iff_tensor t A_t).mp (ha₁_sub hta.1)
  have hAt_flat₁ : Module.Flat A_t (A_t ⊗[A] Q₁) := Module.Flat.of_free
  have hAt_free₂ : Module.Free A_t (A_t ⊗[A] N) :=
    (Module.mem_freeLocus_iff_tensor t A_t).mp (ha₂_sub hta.2)
  have hAtK_unit : ∀ y : t.asIdeal.primeCompl, IsUnit (algebraMap A K y) := fun y ↦ by
    refine IsUnit.mk0 _ fun h0 ↦ y.2 ?_
    have hy0 : (y : A) = 0 := (IsFractionRing.injective A K) (h0.trans (map_zero _).symm)
    exact hy0 ▸ t.asIdeal.zero_mem
  let φ_At_K : A_t →+* K := IsLocalization.lift (M := t.asIdeal.primeCompl) hAtK_unit
  let _ : Algebra A_t K := φ_At_K.toAlgebra
  have _ : IsScalarTower A A_t K :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq hAtK_unit x).symm
  have hκN_nt : Nontrivial (κ ⊗[A] N) :=
    tensor_ne_zero_of_free_of_baseChange_ne_zero (A := A) (K := K) (A_t := A_t) (κ := κ) (M := N)
      hKN_nontriv hAt_free₂
  have hnot_map := not_map_le_map_tensor_of_flat_quotient (A := A) (A_t := A_t) (κ := κ) (R := R_A)
    hL₂_le hAt_flat₁ hκN_nt
  apply hnot_map
  change Ideal.map _ (L₁ ⊔ L₂) ≤ _
  rw [Ideal.map_sup]
  exact sup_le hle_L₁ le_rfl

/-- Under `[IsFractionRing A K]`, if `¬ J₁ ≤ J₂` for quasi-coherent ideal sheaves `J₁, J₂` on `X`,
then on a nonempty basic open `PrimeSpectrum.basicOpen a ⊆ Spec A`, `M.genericReduction J₁ t` is
not contained in `M.genericReduction J₂ t`. -/
theorem exists_basicOpen_genericReduction_not_le_of_not_le (K : Type u) [Field K]
    {A : Subalgebra ℤ K} (hA : A.FG) [IsFractionRing A K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (M : X.ModelOver K A) {J₁ J₂ : X.IdealSheafData}
    (hnot : ¬ J₁ ≤ J₂) :
    ∃ a : A, a ≠ 0 ∧ ∀ t : Spec (.of A), t ∈ PrimeSpectrum.basicOpen a →
      ¬ M.genericReduction J₁ t ≤ M.genericReduction J₂ t := by
  classical
  have _ : IsAffineHom M.toModel := isAffineHom_toModel M
  have hex_U : ∃ U : M.model.affineOpens,
      ¬ J₁.ideal ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩ ≤
        J₂.ideal ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩ := by
    by_contra h_all
    push Not at h_all
    apply hnot
    refine Scheme.IdealSheafData.le_of_iSup_eq_top
      (fun U : M.model.affineOpens ↦
        ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩) ?_ fun U ↦ h_all U
    change (⨆ U : M.model.affineOpens, M.toModel ⁻¹ᵁ U.1) = ⊤
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  obtain ⟨U, hJU_not⟩ := hex_U
  let W_U : X.Opens := M.toModel ⁻¹ᵁ U.1
  have hW_aff : IsAffineOpen W_U := IsAffineHom.isAffine_preimage U.1 U.2
  let W : X.affineOpens := ⟨W_U, hW_aff⟩
  let _ : Algebra A Γ(M.model, U.1) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫
      M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
  have _ : Algebra.FiniteType A Γ(M.model, U.1) :=
    Scheme.Hom.finiteType_ΓSpecIso_inv_comp_appLE M.proj U.2
  have _ : IsNoetherianRing A := AlgebraicGeometry.isNoetherianRing_of_fg hA
  let R_A := Γ(M.model, U.1)
  let L₁ : Ideal R_A := (J₁.map M.toModel).ideal U
  let L₂ : Ideal R_A := (J₂.map M.toModel).ideal U
  have hL₁_eq : L₁ = Ideal.comap (M.toModel.app U.1).hom (J₁.ideal W) := by
    have _ : QuasiCompact M.toModel := inferInstance
    exact J₁.ideal_map M.toModel U hW_aff
  have hL₂_eq : L₂ = Ideal.comap (M.toModel.app U.1).hom (J₂.ideal W) := by
    have _ : QuasiCompact M.toModel := inferInstance
    exact J₂.ideal_map M.toModel U hW_aff
  obtain ⟨eK, heK⟩ := pullbackAffineOpenTensorEquiv M.isPullback_toModel U
  let incK : R_A →+* K ⊗[A] R_A :=
    (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := R_A)).toRingHom
  have hhomK : (M.toModel.app U.1).hom = eK.toRingHom.comp incK := by
    ext d; exact (heK d).symm
  have hL₁_map : L₁.map incK = (J₁.ideal W).comap eK.toRingHom := by
    rw [hL₁_eq, hhomK, ← Ideal.comap_comap]
    exact ideal_map_comap_eq_self_of_isFractionRing (A := A) (K := K)
      ((J₁.ideal W).comap eK.toRingHom)
  have hL₂_map : L₂.map incK = (J₂.ideal W).comap eK.toRingHom := by
    rw [hL₂_eq, hhomK, ← Ideal.comap_comap]
    exact ideal_map_comap_eq_self_of_isFractionRing (A := A) (K := K)
      ((J₂.ideal W).comap eK.toRingHom)
  have hnot_L : ¬ L₁.map incK ≤ L₂.map incK := by
    rw [hL₁_map, hL₂_map]
    intro hle
    apply hJU_not
    intro x hx
    have h1 : eK.symm x ∈ (J₁.ideal W).comap eK.toRingHom := by
      rw [Ideal.mem_comap]; simpa using hx
    have h2 := hle h1
    rw [Ideal.mem_comap] at h2
    simpa using h2
  obtain ⟨a, ha_ne, ha_sep⟩ :=
    exists_basicOpen_not_map_le_of_not_map_le_fractionRing (A := A) (K := K) (R_A := R_A) hnot_L
  refine ⟨a, ha_ne, fun t hta hle_fib ↦ ?_⟩
  let _ : t.asIdeal.IsPrime := t.isPrime
  let κ : Type u := t.asIdeal.ResidueField
  have _ : IsAffineHom (M.proj.fiberι t) := isAffineHom_fiberι M t
  have hUt_aff : IsAffineOpen (M.proj.fiberι t ⁻¹ᵁ U.1) :=
    IsAffineHom.isAffine_preimage U.1 U.2
  let U_t : (M.fiber t).affineOpens := ⟨M.proj.fiberι t ⁻¹ᵁ U.1, hUt_aff⟩
  obtain ⟨et, het⟩ := pullbackAffineOpenTensorEquiv (B := κ) (isPullback_fiber_residueField M t) U
  have hhomt : ((M.proj.fiberι t).app U.1).hom =
      et.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := A) (A := κ) (B := R_A)).toRingHom := by
    ext d; exact (het d).symm
  have hle_U : (M.genericReduction J₁ t).ideal U_t ≤ (M.genericReduction J₂ t).ideal U_t :=
    hle_fib U_t
  rw [Scheme.ModelOver.genericReduction_def, Scheme.ModelOver.genericReduction_def,
    Scheme.IdealSheafData.ideal_comap_of_le (J₁.map M.toModel) (M.proj.fiberι t) U U_t le_rfl,
    Scheme.IdealSheafData.ideal_comap_of_le (J₂.map M.toModel) (M.proj.fiberι t) U U_t le_rfl,
    Scheme.Hom.appLE_eq_app, hhomt, ← Ideal.map_map, ← Ideal.map_map] at hle_U
  apply ha_sep t hta
  intro x hx
  have hx' : et x ∈ (L₂.map
      (Algebra.TensorProduct.includeRight (R := A) (A := κ) (B := R_A)).toRingHom).map
      et.toRingHom :=
    hle_U (Ideal.mem_map_of_mem et.toRingHom hx)
  have hmem := Ideal.mem_map_of_mem et.symm.toRingHom hx'
  rw [Ideal.map_map, et.symm_toRingHom_comp_toRingHom, Ideal.map_id] at hmem
  simpa using hmem

end SinglePairSeparation

/-! ### 5. Skoda's Theorem and Finite-Basis Factorization for Valuative Multiplier Ideals -/

section MultiplierSkoda

/-- **Unconditional Skoda inclusion for valuative multiplier ideals**: for any `α : ℝ`,
`I * X.multiplierIdeal K I (α - 1) ≤ X.multiplierIdeal K I α`. -/
theorem mul_multiplierIdeal_sub_one_le (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (I : X.IdealSheafData) (α : ℝ) :
    I * X.multiplierIdeal K I (α - 1) ≤ X.multiplierIdeal K I α := by
  refine le_iInf fun Y ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
    le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun f ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
    le_iInf fun K_X ↦ le_iInf fun hRC ↦ le_iInf fun K_Y ↦ le_iInf fun hcomp ↦ le_iInf fun y ↦
    le_iInf fun hA ↦ le_iInf fun r ↦ le_iInf fun hr ↦ ?_
  rw [Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.comap_mul]
  let A : ℝ := SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC K_Y y
  let m₁ : ℕ := (⌊(α - 1) * (r : ℝ) + 1 - A⌋).toNat
  let m₂ : ℕ := (⌊α * (r : ℝ) + 1 - A⌋).toNat
  have hJ_le : (X.multiplierIdeal K I (α - 1)).comap f ≤ Y.primeDivisorIdeal y ^ m₁ := by
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
    exact ChartDivisorOrder.multiplierIdeal_le_primeDivisorIdeal_pow_map f hRC hcomp y hA I
      (α - 1) r hr
  have hexp : m₂ ≤ r + m₁ := by
    have hfl : ⌊α * (r : ℝ) + 1 - A⌋ = ⌊(α - 1) * (r : ℝ) + 1 - A⌋ + (r : ℤ) := by
      have heq : α * (r : ℝ) + 1 - A = ((α - 1) * (r : ℝ) + 1 - A) + ((r : ℤ) : ℝ) := by
        push_cast; ring
      rw [heq, Int.floor_add_intCast]
    dsimp only [m₁, m₂]
    omega
  calc I.comap f * (X.multiplierIdeal K I (α - 1)).comap f
      ≤ Y.primeDivisorIdeal y ^ r * Y.primeDivisorIdeal y ^ m₁ := fun U ↦ by
        rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul,
          Pi.mul_apply, Pi.mul_apply]
        exact Ideal.mul_mono (hr U) (hJ_le U)
    _ = Y.primeDivisorIdeal y ^ (r + m₁) := (pow_add _ _ _).symm
    _ ≤ Y.primeDivisorIdeal y ^ m₂ := fun U ↦ by
        rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow]
        exact Ideal.pow_le_pow_right hexp

private lemma model_ideal_finset_gen {K : Type u} [Field K] {A : Subalgebra ℤ K} (hA : A.FG)
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.ModelOver K A)
    (I_A : M.model.IdealSheafData) (U : M.model.affineOpens) :
    ∃ G : Finset Γ(M.model, U.1), I_A.ideal U = Ideal.span G := by
  have _ : IsNoetherianRing A := AlgebraicGeometry.isNoetherianRing_of_fg hA
  let _ : Algebra A Γ(M.model, U.1) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫
      M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
  have _ : Algebra.FiniteType A Γ(M.model, U.1) :=
    Scheme.Hom.finiteType_ΓSpecIso_inv_comp_appLE M.proj U.2
  have _ : IsNoetherianRing Γ(M.model, U.1) :=
    Algebra.FiniteType.isNoetherianRing A Γ(M.model, U.1)
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (I_A.ideal U)
  exact ⟨G, hG.symm⟩

private lemma genericReduction_mul_le {K : Type u} [Field K] {A : Subalgebra ℤ K}
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.ModelOver K A)
    {I J : X.IdealSheafData} {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A)
    (t : Spec (.of A)) :
    M.fiberIdeal I_A t * M.genericReduction J t ≤ M.genericReduction (I * J) t := by
  have _ : IsAffineHom M.toModel := isAffineHom_toModel M
  have hmul_le : I_A * J.map M.toModel ≤ (I * J).map M.toModel := by
    rw [Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.comap_mul, hmod]
    exact fun U ↦ by
      rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul,
        Pi.mul_apply, Pi.mul_apply]
      exact Ideal.mul_mono_right ((Scheme.IdealSheafData.comap_map_le _ _) U)
  calc M.fiberIdeal I_A t * M.genericReduction J t
      = (I_A * J.map M.toModel).comap (M.proj.fiberι t) := by
        rw [Scheme.ModelOver.fiberIdeal_def, Scheme.ModelOver.genericReduction_def,
          Scheme.IdealSheafData.comap_mul]
    _ ≤ ((I * J).map M.toModel).comap (M.proj.fiberι t) :=
        Scheme.IdealSheafData.comap_mono (M.proj.fiberι t) hmul_le
    _ = M.genericReduction (I * J) t := rfl

/-- **Skoda's theorem for valuative multiplier ideals over `FractionRing A`**: deduced from
large-characteristic equality of test ideals and reduced multiplier ideals, Skoda's theorem for
test ideals, and single-pair generic separation. -/
theorem multiplierIdeal_skoda_of_isFractionRing (K : Type u) [Field K] [CharZero K]
    {A : Subalgebra ℤ K} (hA : A.FG) [IsFractionRing A K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] (M : X.ModelOver K A) {I : X.IdealSheafData}
    {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A)
    (heq : ∃ a : A, a ≠ 0 ∧ ∀ α : ℝ, 0 ≤ α →
      ∃ N : ℕ, ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
        t ∈ PrimeSpectrum.basicOpen a → N < Scheme.specResidueChar t →
          (M.fiber t).testIdeal (Scheme.specResidueChar t) (M.fiberIdeal I_A t) α =
            M.genericReduction (X.multiplierIdeal K I α) t) :
    ∃ s : ℕ, 1 ≤ s ∧ ∀ α : ℝ, (s : ℝ) ≤ α →
      X.multiplierIdeal K I α = I * X.multiplierIdeal K I (α - 1) := by
  classical
  obtain ⟨𝒰, h𝒰⟩ := model_affineOpen_finite_cover M
  choose G_U hG_U using model_ideal_finset_gen hA M I_A
  let s : ℕ := max 1 (𝒰.sup fun U ↦ (G_U U).card)
  have hs : 1 ≤ s := le_max_left 1 _
  have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  obtain ⟨a_eq, ha_eq_ne, ha_eq⟩ := heq
  obtain ⟨a_reg, ha_reg_ne, ha_reg⟩ := exists_basicOpen_isFFiniteRegular_fiber K hA M
  refine ⟨s, hs, fun α hα ↦ le_antisymm ?_ (mul_multiplierIdeal_sub_one_le K X I α)⟩
  by_contra hnot
  obtain ⟨a_sep, ha_sep_ne, ha_sep⟩ :=
    exists_basicOpen_genericReduction_not_le_of_not_le K hA M hnot
  have hα0 : 0 ≤ α := (Nat.cast_nonneg s).trans hα
  have hα1 : 0 ≤ α - 1 := sub_nonneg.mpr (hs_r.trans hα)
  obtain ⟨N₁, hN₁⟩ := ha_eq α hα0
  obtain ⟨N₂, hN₂⟩ := ha_eq (α - 1) hα1
  let a : A := a_eq * a_reg * a_sep
  have ha_ne : a ≠ 0 := mul_ne_zero (mul_ne_zero ha_eq_ne ha_reg_ne) ha_sep_ne
  obtain ⟨t, ht_cl, hta, hNt⟩ :=
    exists_closedPoint_mem_basicOpen_ringChar_gt hA ha_ne (max N₁ N₂)
  rw [PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul] at hta
  have hreg_t := ha_reg t ht_cl hta.1.2
  have heq₁ := hN₁ t ht_cl hta.1.1 (lt_of_le_of_lt (le_max_left N₁ N₂) hNt)
  have heq₂ := hN₂ t ht_cl hta.1.1 (lt_of_le_of_lt (le_max_right N₁ N₂) hNt)
  have hnot_t := ha_sep t hta.2
  have _ : IsAffineHom (M.proj.fiberι t) := isAffineHom_fiberι M t
  let mapU : M.model.affineOpens → (M.fiber t).affineOpens :=
    fun U ↦ ⟨M.proj.fiberι t ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩
  let 𝒰_t : Finset (M.fiber t).affineOpens := 𝒰.image mapU
  have h𝒰_t : ⨆ V ∈ 𝒰_t, V.1 = ⊤ := by
    refine le_antisymm le_top fun x _ ↦ ?_
    have hmem : (M.proj.fiberι t) x ∈ (⨆ U ∈ 𝒰, U.1 : M.model.Opens) := h𝒰.symm ▸ trivial
    rw [Opens.mem_iSup] at hmem
    obtain ⟨U, hU⟩ := hmem
    rw [Opens.mem_iSup] at hU
    obtain ⟨hU_mem, hxU⟩ := hU
    exact Opens.mem_iSup.mpr ⟨mapU U, Opens.mem_iSup.mpr ⟨Finset.mem_image_of_mem mapU hU_mem, hxU⟩⟩
  have hgen_t : ∀ V ∈ 𝒰_t, ∃ G : Finset Γ(M.fiber t, V.1),
      G.card ≤ s ∧ (M.fiberIdeal I_A t).ideal V = Ideal.span G := by
    intro V hV
    obtain ⟨U, hU_mem, rfl⟩ := Finset.mem_image.mp hV
    refine ⟨(G_U U).image ((M.proj.fiberι t).app U.1).hom, ?_, ?_⟩
    · exact Finset.card_image_le.trans
        ((Finset.le_sup (f := fun W ↦ (G_U W).card) hU_mem).trans (le_max_right 1 _))
    · rw [Scheme.ModelOver.fiberIdeal_def,
        Scheme.IdealSheafData.ideal_comap_of_le I_A (M.proj.fiberι t) U (mapU U) le_rfl,
        Scheme.Hom.appLE_eq_app, hG_U U, Ideal.map_span, Finset.coe_image]
  have hskoda_t :
      (M.fiber t).testIdeal (Scheme.specResidueChar t) (M.fiberIdeal I_A t) α =
        M.fiberIdeal I_A t *
          (M.fiber t).testIdeal (Scheme.specResidueChar t) (M.fiberIdeal I_A t) (α - 1) :=
    scheme_testIdeal_skoda hreg_t (M.fiberIdeal I_A t) 𝒰_t h𝒰_t s hs hgen_t hα
  apply hnot_t
  rw [← heq₁, hskoda_t, heq₂]
  exact genericReduction_mul_le M hmod t

/-- From Skoda's theorem (`α ≥ s → 𝒥(X, I^α) = I · 𝒥(X, I^{α-1})`) and a finite log-resolution
formula for `X.multiplierIdeal K I`, every `X.multiplierIdeal K I α` (`α ≥ 0`) factors as
`I ^ n * J` with `J` belonging to a single finite set `𝒥 : Finset X.IdealSheafData`. -/
theorem exists_finset_multiplierIdeal_eq_pow_mul {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {I : X.IdealSheafData}
    {Y : Scheme.{u}} {f : Y ⟶ X} {m : ℕ} {y : Fin m → CodimensionOnePoint Y}
    {r A : Fin m → ℕ}
    (hform : ∀ c : ℝ, 0 ≤ c →
      X.multiplierIdeal K I c =
        ⨅ i : Fin m, (Y.primeDivisorIdeal (y i) ^ (⌊c * (r i : ℝ) + 1 - (A i : ℝ)⌋).toNat).map f)
    {s : ℕ} (hs : 1 ≤ s)
    (hskoda : ∀ α : ℝ, (s : ℝ) ≤ α →
      X.multiplierIdeal K I α = I * X.multiplierIdeal K I (α - 1)) :
    ∃ 𝒥 : Finset X.IdealSheafData, ∀ α : ℝ, 0 ≤ α →
      ∃ (n : ℕ) (J : X.IdealSheafData), J ∈ 𝒥 ∧ X.multiplierIdeal K I α = I ^ n * J := by
  classical
  -- On `[0, s]`, each exponent `⌊γ * r i + 1 - A i⌋.toNat` is bounded by `s * r i + 1`.
  let B : ℕ := (Finset.univ.sup fun i : Fin m ↦ s * r i) + 2
  let evalTuple : (Fin m → Fin B) → X.IdealSheafData :=
    fun v ↦ ⨅ i : Fin m, (Y.primeDivisorIdeal (y i) ^ (v i : ℕ)).map f
  let 𝒥 : Finset X.IdealSheafData := Finset.univ.image evalTuple
  refine ⟨𝒥, fun α hα ↦ ?_⟩
  -- Shift `α` down by `n : ℕ` so that `γ = α - n ∈ [0, s)`.
  let n : ℕ := if α < (s : ℝ) then 0 else ⌊α - (s : ℝ)⌋.toNat + 1
  have hshift : ∀ k : ℕ, ∀ β : ℝ, (s : ℝ) ≤ β - (k : ℝ) + 1 →
      X.multiplierIdeal K I β = I ^ k * X.multiplierIdeal K I (β - (k : ℝ)) := by
    intro k
    induction k with
    | zero => intro β _; simp
    | succ k ih =>
      intro β hβ
      have hβ_ge : (s : ℝ) ≤ β := by push_cast at hβ; linarith
      have hβ1 : (s : ℝ) ≤ (β - 1) - (k : ℝ) + 1 := by push_cast at hβ ⊢; linarith
      rw [hskoda β hβ_ge, ih (β - 1) hβ1, ← mul_assoc, ← pow_succ']
      congr 2; push_cast; ring
  have hγ_range : 0 ≤ α - (n : ℝ) ∧ α - (n : ℝ) < (s : ℝ) := by
    dsimp only [n]
    split_ifs with hlt
    · simp [hα, hlt]
    · push Not at hlt
      have hnn : 0 ≤ α - (s : ℝ) := sub_nonneg.mpr hlt
      have hfl_nn : 0 ≤ ⌊α - (s : ℝ)⌋ := Int.floor_nonneg.mpr hnn
      have hcast : ((⌊α - (s : ℝ)⌋.toNat : ℕ) : ℝ) = (⌊α - (s : ℝ)⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_nn
      have hfl_le : (⌊α - (s : ℝ)⌋ : ℝ) ≤ α - (s : ℝ) := Int.floor_le _
      have hlt_fl : α - (s : ℝ) < (⌊α - (s : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      push_cast
      rw [hcast]
      constructor <;> linarith
  have hα_eq : X.multiplierIdeal K I α = I ^ n * X.multiplierIdeal K I (α - (n : ℝ)) := by
    dsimp only [n]
    split_ifs with hlt
    · simp
    · push Not at hlt
      apply hshift
      have hnn : 0 ≤ α - (s : ℝ) := sub_nonneg.mpr hlt
      have hfl_nn : 0 ≤ ⌊α - (s : ℝ)⌋ := Int.floor_nonneg.mpr hnn
      have hcast : ((⌊α - (s : ℝ)⌋.toNat : ℕ) : ℝ) = (⌊α - (s : ℝ)⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_nn
      have hfl_le : (⌊α - (s : ℝ)⌋ : ℝ) ≤ α - (s : ℝ) := Int.floor_le _
      push_cast; rw [hcast]; linarith
  let γ : ℝ := α - (n : ℝ)
  let v : Fin m → Fin B := fun i ↦
    ⟨(⌊γ * (r i : ℝ) + 1 - (A i : ℝ)⌋).toNat, by
      have hri : γ * (r i : ℝ) ≤ (s : ℝ) * (r i : ℝ) :=
        mul_le_mul_of_nonneg_right hγ_range.2.le (Nat.cast_nonneg _)
      have hle_sup : s * r i ≤ Finset.univ.sup fun j : Fin m ↦ s * r j :=
        Finset.le_sup (f := fun j : Fin m ↦ s * r j) (Finset.mem_univ i)
      have hlt_B : γ * (r i : ℝ) + 1 - (A i : ℝ) < (B : ℝ) := by
        dsimp only [B]
        have hAi : (0 : ℝ) ≤ (A i : ℝ) := Nat.cast_nonneg _
        have hsup : ((s * r i : ℕ) : ℝ) ≤ ((Finset.univ.sup fun j : Fin m ↦ s * r j : ℕ) : ℝ) :=
          Nat.cast_le.mpr hle_sup
        push_cast at hsup ⊢
        linarith
      have hfl_lt : ⌊γ * (r i : ℝ) + 1 - (A i : ℝ)⌋ < (B : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hlt_B)
      omega⟩
  refine ⟨n, evalTuple v, Finset.mem_image_of_mem evalTuple (Finset.mem_univ v), ?_⟩
  rw [hα_eq, hform γ hγ_range.1]

end MultiplierSkoda

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities

