module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Scheme.IntegrallyClosed

/-!
# Relative Gluing for Finite Birational Covers on Integral Curves

Constructs the glued scheme `𝒳' ⟶ 𝒳` adjoining local integral sections on an affine cover
via `Scheme.AffineZariskiSite.relativeGluingData`, proving integrality, finiteness,
isomorphism over the regular generic open `X ↪ 𝒳`, and stalk integrality over `U 0`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.CurveBranchCover

section RelativeGluing

private lemma isIntegral_of_le {𝒳 : Scheme.{u}} [IsIntegral 𝒳] {U V : 𝒳.Opens}
    [Nonempty U] [Nonempty V] (hle : V ≤ U) {h : 𝒳.functionField}
    (hh : _root_.IsIntegral Γ(𝒳, U) h) :
    _root_.IsIntegral Γ(𝒳, V) h := by
  let _ : Algebra Γ(𝒳, U) Γ(𝒳, V) := (𝒳.presheaf.map (homOfLE hle).op).hom.toAlgebra
  have : IsScalarTower Γ(𝒳, U) Γ(𝒳, V) 𝒳.functionField := .of_algebraMap_eq' <| by
    ext r
    simp [RingHom.algebraMap_toAlgebra, ← ConcreteCategory.comp_apply]
  exact hh.tower_top


private lemma stalk_isIntegrallyClosed_of_isRegular {X 𝒳 : Scheme.{u}} [IsRegular X]
    (j : X ⟶ 𝒳) [IsOpenImmersion j] (x : X) :
    IsIntegrallyClosed (𝒳.presheaf.stalk (j x)) := by
  have : IsIntegrallyClosed (X.presheaf.stalk x) :=
    TauCeti.IsRegularRing.isIntegrallyClosed (X.presheaf.stalk x)
  have e : X.presheaf.stalk x ≃+* 𝒳.presheaf.stalk (j x) :=
    (asIso (j.stalkMap x)).symm.commRingCatIsoToRingEquiv
  exact .of_equiv e

private lemma stalk_isFractionRing {𝒳 : Scheme.{u}} [IsIntegral 𝒳] (y : 𝒳) :
    IsFractionRing (𝒳.presheaf.stalk y) 𝒳.functionField := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    𝒳.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  have hfrac : IsFractionRing Γ(𝒳, V) 𝒳.functionField :=
    functionField_isFractionRing_of_isAffineOpen 𝒳 V hV
  let _ := 𝒳.presheaf.algebra_section_stalk ⟨y, hyV⟩
  have : IsScalarTower Γ(𝒳, V) (𝒳.presheaf.stalk y) 𝒳.functionField :=
    functionField_isScalarTower (X := 𝒳) V ⟨y, hyV⟩
  have : IsLocalization.AtPrime (𝒳.presheaf.stalk y) (hV.primeIdealOf ⟨y, hyV⟩).asIdeal :=
    hV.isLocalization_stalk ⟨y, hyV⟩
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl (𝒳.presheaf.stalk y) 𝒳.functionField

private lemma stalk_isIntegrallyClosedIn {X 𝒳 : Scheme.{u}} [IsRegular X]
    [IsIntegral 𝒳] (j : X ⟶ 𝒳) [IsOpenImmersion j] (x : X)
    {z : 𝒳.functionField} (hz : _root_.IsIntegral (𝒳.presheaf.stalk (j x)) z) :
    z ∈ Set.range (algebraMap (𝒳.presheaf.stalk (j x)) 𝒳.functionField) := by
  have : IsIntegrallyClosed (𝒳.presheaf.stalk (j x)) :=
    stalk_isIntegrallyClosed_of_isRegular j x
  have : IsFractionRing (𝒳.presheaf.stalk (j x)) 𝒳.functionField :=
    stalk_isFractionRing (j x)
  exact IsIntegrallyClosed.isIntegral_iff.mp hz


private lemma fgen_preimage_eq_top {𝒳 : Scheme.{u}} [IsIntegral 𝒳] (U : 𝒳.Opens)
    [Nonempty U] :
    𝒳.fromSpecStalk (genericPoint 𝒳) ⁻¹ᵁ U = ⊤ := by
  apply eq_top_iff.mpr
  intro z _
  change (𝒳.fromSpecStalk (genericPoint 𝒳)) z ∈ U
  have hz_eq : z = IsLocalRing.closedPoint 𝒳.functionField := by
    apply PrimeSpectrum.ext
    have hbot : ∀ p : PrimeSpectrum 𝒳.functionField, p.asIdeal = ⊥ := fun p ↦
      eq_bot_iff.mpr fun x hx ↦ by
        by_contra hx0
        exact p.isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem _ hx (IsUnit.mk0 (x : 𝒳.functionField) hx0))
    exact (hbot z).trans (hbot _).symm
  rw [hz_eq, Scheme.fromSpecStalk_closedPoint]
  obtain ⟨y, hy⟩ := ‹Nonempty U›
  exact (genericPoint_specializes y).mem_open U.isOpen hy

private lemma exists_denom_notMem_of_mem_closure {R M L : Type*} [CommRing R] [CommRing M]
    [Field L] [Algebra R M] [Algebra M L] [Algebra R L] [IsScalarTower R M L]
    (P : Ideal R) [hP : P.IsPrime] [IsLocalization.AtPrime M P]
    (S : Subring L) (hRS : ∀ r : R, algebraMap R L r ∈ S) {h : L} (hh : h ∈ S)
    {z : L} (hz : z ∈ Subring.closure (Set.range (algebraMap M L) ∪ {h})) :
    ∃ s : R, s ∉ P ∧ algebraMap R L s * z ∈ S := by
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨m, rfl⟩ | rfl
    · obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj P.primeCompl m
      refine ⟨s.1, s.2, ?_⟩
      have hmul : algebraMap R L s.1 * algebraMap M L m = algebraMap R L a := by
        calc algebraMap R L s.1 * algebraMap M L m
            = algebraMap M L (algebraMap R M s.1) * algebraMap M L m := by
              rw [IsScalarTower.algebraMap_apply R M L]
          _ = algebraMap M L (m * algebraMap R M s.1) := by rw [← map_mul, mul_comm]
          _ = algebraMap M L (algebraMap R M a) := congrArg (algebraMap M L) hs
          _ = algebraMap R L a := (IsScalarTower.algebraMap_apply R M L a).symm
      rw [hmul]
      exact hRS a
    · exact ⟨1, hP.one_notMem, by simpa only [map_one, one_mul] using hh⟩
  | zero => exact ⟨1, hP.one_notMem, by simpa only [mul_zero] using S.zero_mem⟩
  | one => exact ⟨1, hP.one_notMem, by simpa only [map_one, mul_one] using S.one_mem⟩
  | neg _ _ ih =>
    obtain ⟨s, hs, hmem⟩ := ih
    exact ⟨s, hs, by simpa only [mul_neg] using S.neg_mem hmem⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨s₁, hs₁, h₁⟩ := ih₁
    obtain ⟨s₂, hs₂, h₂⟩ := ih₂
    refine ⟨s₁ * s₂, hP.mul_notMem hs₁ hs₂, ?_⟩
    rw [map_mul, mul_add]
    exact S.add_mem
      (by rw [mul_comm (algebraMap R L s₁), mul_assoc]; exact S.mul_mem (hRS s₂) h₁)
      (by rw [mul_assoc]; exact S.mul_mem (hRS s₁) h₂)
  | mul x₀ y₀ _ _ ih₁ ih₂ =>
    obtain ⟨s₁, hs₁, h₁⟩ := ih₁
    obtain ⟨s₂, hs₂, h₂⟩ := ih₂
    refine ⟨s₁ * s₂, hP.mul_notMem hs₁ hs₂, ?_⟩
    rw [map_mul, show algebraMap R L s₁ * algebraMap R L s₂ * (x₀ * y₀) =
      (algebraMap R L s₁ * x₀) * (algebraMap R L s₂ * y₀) by ring]
    exact S.mul_mem h₁ h₂

private lemma exists_pow_mul_mem_of_mem_closure_away {R M L : Type*} [CommRing R] [CommRing M]
    [Field L] [Algebra R M] [Algebra M L] [Algebra R L] [IsScalarTower R M L]
    {r : R} [IsLocalization.Away r M]
    (S : Subring L) (hRS : ∀ a : R, algebraMap R L a ∈ S) {h : L} (hh : h ∈ S)
    {z : L} (hz : z ∈ Subring.closure (Set.range (algebraMap M L) ∪ {h})) :
    ∃ N : ℕ, algebraMap R L (r ^ N) * z ∈ S := by
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨m, rfl⟩ | rfl
    · obtain ⟨n, a, hn⟩ := IsLocalization.Away.surj r m
      refine ⟨n, ?_⟩
      have hmul : algebraMap R L (r ^ n) * algebraMap M L m = algebraMap R L a := by
        calc algebraMap R L (r ^ n) * algebraMap M L m
            = algebraMap M L (algebraMap R M (r ^ n)) * algebraMap M L m := by
              rw [IsScalarTower.algebraMap_apply R M L]
          _ = algebraMap M L (m * (algebraMap R M r) ^ n) := by
              rw [← map_mul, mul_comm, map_pow]
          _ = algebraMap M L (algebraMap R M a) := congrArg (algebraMap M L) hn
          _ = algebraMap R L a := (IsScalarTower.algebraMap_apply R M L a).symm
      rw [hmul]
      exact hRS a
    · exact ⟨0, by simpa only [pow_zero, map_one, one_mul] using hh⟩
  | zero => exact ⟨0, by simpa only [mul_zero] using S.zero_mem⟩
  | one => exact ⟨0, by simpa only [pow_zero, map_one, mul_one] using S.one_mem⟩
  | neg _ _ ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨N, by simpa only [mul_neg] using S.neg_mem hN⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨N₁, h₁⟩ := ih₁
    obtain ⟨N₂, h₂⟩ := ih₂
    refine ⟨N₁ + N₂, ?_⟩
    rw [pow_add, map_mul, mul_add]
    exact S.add_mem
      (by rw [mul_comm (algebraMap R L (r ^ N₁)), mul_assoc]; exact S.mul_mem (hRS _) h₁)
      (by rw [mul_assoc]; exact S.mul_mem (hRS _) h₂)
  | mul x₀ y₀ _ _ ih₁ ih₂ =>
    obtain ⟨N₁, h₁⟩ := ih₁
    obtain ⟨N₂, h₂⟩ := ih₂
    refine ⟨N₁ + N₂, ?_⟩
    rw [pow_add, map_mul, show algebraMap R L (r ^ N₁) * algebraMap R L (r ^ N₂) * (x₀ * y₀) =
      (algebraMap R L (r ^ N₁) * x₀) * (algebraMap R L (r ^ N₂) * y₀) by ring]
    exact S.mul_mem h₁ h₂

private lemma mem_closure_of_forall_prime {R L : Type*} [CommRing R] [Field L]
    [Algebra R L] (S : Subring L) (hRS : ∀ r : R, algebraMap R L r ∈ S) {z : L}
    (hz_local : ∀ P : Ideal R, P.IsPrime →
      ∃ s : R, s ∉ P ∧ algebraMap R L s * z ∈ S) :
    z ∈ S := by
  let I : Ideal R :=
    { carrier := { c : R | algebraMap R L c * z ∈ S }
      zero_mem' := by simp [S.zero_mem]
      add_mem' := fun ha hb ↦ by
        change algebraMap R L (_ + _) * z ∈ S
        rw [map_add, add_mul]
        exact S.add_mem ha hb
      smul_mem' := fun c x hx ↦ by
        change algebraMap R L (c * x) * z ∈ S
        rw [map_mul, mul_assoc]
        exact S.mul_mem (hRS c) hx }
  have htop : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, him⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨s, hs, hms⟩ := hz_local m hm.isPrime
    exact hs (him hms)
  have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
  simpa [I] using h1

private def punitRingHom (R : Type*) [CommRing R] : R →+* PUnit.{u + 1} where
  toFun _ := PUnit.unit
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma isLocalization_away_of_subsingleton {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Subsingleton S] {r : R} (hr : IsNilpotent r) :
    IsLocalization.Away r S where
  map_units _ := isUnit_of_subsingleton _
  surj _ := ⟨⟨0, 1⟩, Subsingleton.elim _ _⟩
  exists_of_eq _ := by
    obtain ⟨n, hn⟩ := hr
    exact ⟨⟨r ^ n, ⟨n, rfl⟩⟩, by simp [hn]⟩

private structure AdjoinSetup (𝒳 : Scheme.{u}) [IsIntegral 𝒳] where
  r : ℕ
  U : Fin (r + 1) → 𝒳.Opens
  hU_aff : ∀ i, IsAffineOpen (U i)
  hU_ne : ∀ i, Nonempty (U i)
  hU_cov : ⨆ i, U i = ⊤
  h_loc : Fin (r + 1) → 𝒳.functionField
  hh_int : ∀ i, let _ := (hU_ne i); _root_.IsIntegral Γ(𝒳, U i) (h_loc i)
  h_compat : ∀ (i k : Fin (r + 1)) (y : 𝒳), y ∈ U i → y ∈ U k →
    ∃ u : (𝒳.presheaf.stalk y)ˣ,
      h_loc i = algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField u.1 * h_loc k

namespace AdjoinSetup

variable {𝒳 : Scheme.{u}} [IsIntegral 𝒳] (D : AdjoinSetup 𝒳)

private lemma exists_coverIdx (y : 𝒳) : ∃ i : Fin (D.r + 1), y ∈ D.U i := by
  have hy : y ∈ (⨆ i, D.U i : 𝒳.Opens) := by rw [D.hU_cov]; trivial
  exact Opens.mem_iSup.mp hy

private def coverIdx (y : 𝒳) : Fin (D.r + 1) :=
  Classical.choose (D.exists_coverIdx y)

private lemma mem_coverIdx (y : 𝒳) : y ∈ D.U (D.coverIdx y) :=
  Classical.choose_spec (D.exists_coverIdx y)

private def stalkSubring (y : 𝒳) : Subring 𝒳.functionField :=
  Subring.closure
    (Set.range (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField) ∪ {D.h_loc (D.coverIdx y)})

private lemma stalkSubring_eq_of_mem (y : 𝒳) {i : Fin (D.r + 1)} (hy : y ∈ D.U i) :
    D.stalkSubring y =
      Subring.closure
        (Set.range (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField) ∪ {D.h_loc i}) := by
  have hmem_sub : ∀ (a b : Fin (D.r + 1)), y ∈ D.U a → y ∈ D.U b →
      D.h_loc a ∈ Subring.closure
        (Set.range (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField) ∪ {D.h_loc b}) := by
    intro a b hya hyb
    obtain ⟨u, hu⟩ := D.h_compat a b y hya hyb
    rw [hu]
    exact Subring.mul_mem _
      (Subring.subset_closure (Or.inl ⟨u.1, rfl⟩))
      (Subring.subset_closure (Or.inr rfl))
  refine le_antisymm ?_ ?_
  · refine Subring.closure_le.mpr ?_
    rintro z (⟨m, rfl⟩ | rfl)
    · exact Subring.subset_closure (Or.inl ⟨m, rfl⟩)
    · exact hmem_sub (D.coverIdx y) i (D.mem_coverIdx y) hy
  · refine Subring.closure_le.mpr ?_
    rintro z (⟨m, rfl⟩ | rfl)
    · exact Subring.subset_closure (Or.inl ⟨m, rfl⟩)
    · exact hmem_sub i (D.coverIdx y) hy (D.mem_coverIdx y)

private def adjoinSubring (V : 𝒳.Opens) : Subring 𝒳.functionField where
  carrier := { z : 𝒳.functionField | ∀ y ∈ V, z ∈ D.stalkSubring y }
  zero_mem' y _ := (D.stalkSubring y).zero_mem
  one_mem' y _ := (D.stalkSubring y).one_mem
  add_mem' ha hb y hy := (D.stalkSubring y).add_mem (ha y hy) (hb y hy)
  neg_mem' ha y hy := (D.stalkSubring y).neg_mem (ha y hy)
  mul_mem' ha hb y hy := (D.stalkSubring y).mul_mem (ha y hy) (hb y hy)

private def presheafObj (V : 𝒳.Opens) : CommRingCat.{u} :=
  let _ := Classical.propDecidable
  if _ : Nonempty V then CommRingCat.of (D.adjoinSubring V) else CommRingCat.of PUnit

private lemma presheafObj_eq_of_nonempty {V : 𝒳.Opens} (hV : Nonempty V) :
    D.presheafObj V = CommRingCat.of (D.adjoinSubring V) := by
  classical
  dsimp only [presheafObj]
  split_ifs
  rfl

private lemma presheafObj_eq_punit {V : 𝒳.Opens} (hV : ¬ Nonempty V) :
    D.presheafObj V = CommRingCat.of PUnit := by
  classical
  dsimp only [presheafObj]
  split_ifs
  rfl

private def presheafMap {V W : 𝒳.Opens} (hle : W ≤ V) :
    D.presheafObj V ⟶ D.presheafObj W :=
  let _ := Classical.propDecidable
  if hW : Nonempty W then
    have hV : Nonempty V := by obtain ⟨w, hw⟩ := hW; exact ⟨⟨w, hle hw⟩⟩
    eqToHom (D.presheafObj_eq_of_nonempty hV) ≫
      CommRingCat.ofHom
        (Subring.inclusion fun (z : 𝒳.functionField) (hz : z ∈ D.adjoinSubring V) y hy ↦
          hz y (hle hy)) ≫
      eqToHom (D.presheafObj_eq_of_nonempty hW).symm
  else
    CommRingCat.ofHom (punitRingHom _) ≫ eqToHom (D.presheafObj_eq_punit hW).symm

private lemma presheafMap_conj {V W : 𝒳.Opens} (hle : W ≤ V) (hV : Nonempty V)
    (hW : Nonempty W) :
    eqToHom (D.presheafObj_eq_of_nonempty hV).symm ≫ D.presheafMap hle ≫
        eqToHom (D.presheafObj_eq_of_nonempty hW) =
      CommRingCat.ofHom (Subring.inclusion fun (z : 𝒳.functionField)
        (hz : z ∈ D.adjoinSubring V) y hy ↦ hz y (hle hy)) := by
  classical
  dsimp only [presheafMap]
  split_ifs
  simp [Category.assoc]

private def adjoinPresheaf : 𝒳.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u} where
  obj U := D.presheafObj U.unop.1
  map {U V} i := D.presheafMap (Scheme.AffineZariskiSite.toOpens_mono i.unop.le)
  map_id U := by
    classical
    by_cases hU : Nonempty U.unop.1
    · change D.presheafMap (Scheme.AffineZariskiSite.toOpens_mono (𝟙 U.unop).le) =
        𝟙 (D.presheafObj U.unop.1)
      rw [← cancel_epi (eqToHom (D.presheafObj_eq_of_nonempty hU).symm),
        ← cancel_mono (eqToHom (D.presheafObj_eq_of_nonempty hU))]
      rw [Category.assoc, D.presheafMap_conj le_rfl hU hU,
        Category.comp_id, eqToHom_trans, eqToHom_refl]
      ext x
      rfl
    · have : Subsingleton (D.presheafObj U.unop.1) := by
        rw [D.presheafObj_eq_punit hU]
        exact inferInstance
      apply CommRingCat.hom_ext
      ext x
      exact Subsingleton.elim _ _
  map_comp {U V W} f g := by
    classical
    by_cases hW : Nonempty W.unop.1
    · have hV : Nonempty V.unop.1 := by
        obtain ⟨w, hw⟩ := hW
        exact ⟨⟨w, Scheme.AffineZariskiSite.toOpens_mono g.unop.le hw⟩⟩
      have hU : Nonempty U.unop.1 := by
        obtain ⟨v, hv⟩ := hV
        exact ⟨⟨v, Scheme.AffineZariskiSite.toOpens_mono f.unop.le hv⟩⟩
      change D.presheafMap (Scheme.AffineZariskiSite.toOpens_mono (f ≫ g).unop.le) =
        D.presheafMap (Scheme.AffineZariskiSite.toOpens_mono f.unop.le) ≫
          D.presheafMap (Scheme.AffineZariskiSite.toOpens_mono g.unop.le)
      rw [← cancel_epi (eqToHom (D.presheafObj_eq_of_nonempty hU).symm),
        ← cancel_mono (eqToHom (D.presheafObj_eq_of_nonempty hW))]
      rw [Category.assoc, D.presheafMap_conj _ hU hW]
      have hrhs : (eqToHom (D.presheafObj_eq_of_nonempty hU).symm ≫
            D.presheafMap (Scheme.AffineZariskiSite.toOpens_mono f.unop.le) ≫
            D.presheafMap (Scheme.AffineZariskiSite.toOpens_mono g.unop.le)) ≫
            eqToHom (D.presheafObj_eq_of_nonempty hW) =
          (eqToHom (D.presheafObj_eq_of_nonempty hU).symm ≫
            D.presheafMap (Scheme.AffineZariskiSite.toOpens_mono f.unop.le) ≫
            eqToHom (D.presheafObj_eq_of_nonempty hV)) ≫
          (eqToHom (D.presheafObj_eq_of_nonempty hV).symm ≫
            D.presheafMap (Scheme.AffineZariskiSite.toOpens_mono g.unop.le) ≫
            eqToHom (D.presheafObj_eq_of_nonempty hW)) := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [hrhs, D.presheafMap_conj _ hU hV, D.presheafMap_conj _ hV hW]
      ext x
      rfl
    · have : Subsingleton (D.presheafObj W.unop.1) := by
        rw [D.presheafObj_eq_punit hW]
        exact inferInstance
      apply CommRingCat.hom_ext
      ext x
      exact Subsingleton.elim _ _

private def adjoinMapApp (V : 𝒳.Opens) :
    Γ(𝒳, V) ⟶ D.presheafObj V :=
  let _ := Classical.propDecidable
  if hV : Nonempty V then
    CommRingCat.ofHom
      { toFun := fun r ↦
          ⟨𝒳.germToFunctionField V r, fun y hy ↦ by
            rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := 𝒳) hy r]
            exact Subring.subset_closure (Or.inl ⟨𝒳.presheaf.germ V y hy r, rfl⟩)⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' _ _ := Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' _ _ := Subtype.ext (map_add _ _ _) } ≫
    eqToHom (D.presheafObj_eq_of_nonempty hV).symm
  else
    CommRingCat.ofHom (punitRingHom _) ≫ eqToHom (D.presheafObj_eq_punit hV).symm

private lemma adjoinMapApp_comp (V : 𝒳.Opens) (hV : Nonempty V) :
    D.adjoinMapApp V ≫ eqToHom (D.presheafObj_eq_of_nonempty hV) =
      CommRingCat.ofHom
        { toFun := fun r ↦
            ⟨𝒳.germToFunctionField V r, fun y hy ↦ by
              rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := 𝒳) hy r]
              exact Subring.subset_closure (Or.inl ⟨𝒳.presheaf.germ V y hy r, rfl⟩)⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' _ _ := Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' _ _ := Subtype.ext (map_add _ _ _) } := by
  classical
  dsimp only [adjoinMapApp]
  split_ifs
  simp

private def adjoinMap :
    (Scheme.AffineZariskiSite.toOpensFunctor 𝒳).op ⋙ 𝒳.presheaf ⟶ D.adjoinPresheaf where
  app U := D.adjoinMapApp U.unop.1
  naturality {U V} i := by
    classical
    by_cases hV : Nonempty V.unop.1
    · have hU : Nonempty U.unop.1 := by
        obtain ⟨v, hv⟩ := hV
        exact ⟨⟨v, Scheme.AffineZariskiSite.toOpens_mono i.unop.le hv⟩⟩
      change 𝒳.presheaf.map (homOfLE (Scheme.AffineZariskiSite.toOpens_mono i.unop.le)).op ≫
          D.adjoinMapApp V.unop.1 =
        D.adjoinMapApp U.unop.1 ≫
          D.presheafMap (Scheme.AffineZariskiSite.toOpens_mono i.unop.le)
      rw [← cancel_mono (eqToHom (D.presheafObj_eq_of_nonempty hV))]
      have hrhs : (D.adjoinMapApp U.unop.1 ≫
            D.presheafMap (Scheme.AffineZariskiSite.toOpens_mono i.unop.le)) ≫
            eqToHom (D.presheafObj_eq_of_nonempty hV) =
          (D.adjoinMapApp U.unop.1 ≫ eqToHom (D.presheafObj_eq_of_nonempty hU)) ≫
          (eqToHom (D.presheafObj_eq_of_nonempty hU).symm ≫
            D.presheafMap (Scheme.AffineZariskiSite.toOpens_mono i.unop.le) ≫
            eqToHom (D.presheafObj_eq_of_nonempty hV)) := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [Category.assoc, D.adjoinMapApp_comp V.unop.1 hV, hrhs,
        D.adjoinMapApp_comp U.unop.1 hU, D.presheafMap_conj _ hU hV]
      ext x
      change 𝒳.presheaf.germ V.unop.1 (genericPoint 𝒳) _
          (𝒳.presheaf.map (homOfLE (Scheme.AffineZariskiSite.toOpens_mono i.unop.le)).op x) =
        𝒳.presheaf.germ U.unop.1 (genericPoint 𝒳) _ x
      rw [← ConcreteCategory.comp_apply, 𝒳.presheaf.germ_res]
    · have : Subsingleton (D.adjoinPresheaf.obj V) := by
        change Subsingleton (D.presheafObj V.unop.1)
        rw [D.presheafObj_eq_punit hV]
        exact inferInstance
      apply CommRingCat.hom_ext
      ext x
      exact Subsingleton.elim _ _

private lemma adjoinSubring_eq_closure_of_le {V : 𝒳.Opens} (hV_aff : IsAffineOpen V)
    [Nonempty V] {i : Fin (D.r + 1)} (hle : V ≤ D.U i) :
    D.adjoinSubring V =
      Subring.closure (Set.range (𝒳.germToFunctionField V) ∪ {D.h_loc i}) := by
  let R_V : Subring 𝒳.functionField :=
    Subring.closure (Set.range (𝒳.germToFunctionField V) ∪ {D.h_loc i})
  refine le_antisymm ?_ ?_
  · intro z hz
    refine mem_closure_of_forall_prime (R := Γ(𝒳, V)) (L := 𝒳.functionField) R_V
      (fun r ↦ Subring.subset_closure (Or.inl ⟨r, rfl⟩)) fun P hP ↦ ?_
    let p : PrimeSpectrum Γ(𝒳, V) := ⟨P, hP⟩
    let y : 𝒳 := hV_aff.fromSpec p
    have hy : y ∈ V := hV_aff.range_fromSpec.subset (Set.mem_range_self p)
    have hzy : z ∈ D.stalkSubring y := hz y hy
    rw [D.stalkSubring_eq_of_mem y (hle hy)] at hzy
    let _ := 𝒳.presheaf.algebra_section_stalk ⟨y, hy⟩
    have : IsScalarTower Γ(𝒳, V) (𝒳.presheaf.stalk y) 𝒳.functionField :=
      functionField_isScalarTower (X := 𝒳) V ⟨y, hy⟩
    have : IsLocalization.AtPrime (𝒳.presheaf.stalk y) P :=
      hV_aff.isLocalization_stalk' p hy
    exact exists_denom_notMem_of_mem_closure (M := 𝒳.presheaf.stalk y) P R_V
      (fun r ↦ Subring.subset_closure (Or.inl ⟨r, rfl⟩))
      (Subring.subset_closure (Or.inr rfl)) hzy
  · intro z hz y hy
    rw [D.stalkSubring_eq_of_mem y (hle hy)]
    refine Subring.closure_mono ?_ hz
    rintro w (⟨r, rfl⟩ | rfl)
    · exact Or.inl ⟨𝒳.presheaf.germ V y hy r,
        Scheme.algebraMap_germ_eq_germToFunctionField (X := 𝒳) hy r⟩
    · exact Or.inr rfl

private lemma adjoinSubring_eq_range_of_le_opensRange {X : Scheme.{u}}
    [IsRegular X] (j : X ⟶ 𝒳) [IsOpenImmersion j] {V : 𝒳.Opens} (hV_aff : IsAffineOpen V)
    [Nonempty V] (hjV : V ≤ j.opensRange) :
    D.adjoinSubring V = (𝒳.germToFunctionField V).hom.range := by
  let R_V : Subring 𝒳.functionField := (𝒳.germToFunctionField V).hom.range
  refine le_antisymm ?_ ?_
  · intro z hz
    refine mem_closure_of_forall_prime (R := Γ(𝒳, V)) (L := 𝒳.functionField) R_V
      (fun r ↦ ⟨r, rfl⟩) fun P hP ↦ ?_
    let p : PrimeSpectrum Γ(𝒳, V) := ⟨P, hP⟩
    let y : 𝒳 := hV_aff.fromSpec p
    have hy : y ∈ V := hV_aff.range_fromSpec.subset (Set.mem_range_self p)
    obtain ⟨x, hxj⟩ := hjV hy
    have hzy : z ∈ D.stalkSubring y := hz y hy
    let i := D.coverIdx y
    have hyi : y ∈ D.U i := D.mem_coverIdx y
    have : Nonempty (D.U i) := D.hU_ne i
    let _ : Algebra Γ(𝒳, D.U i) (𝒳.presheaf.stalk y) :=
      (𝒳.presheaf.germ (D.U i) y hyi).hom.toAlgebra
    have : IsScalarTower Γ(𝒳, D.U i) (𝒳.presheaf.stalk y) 𝒳.functionField :=
      functionField_isScalarTower (X := 𝒳) (D.U i) ⟨y, hyi⟩
    have hh_stalk : _root_.IsIntegral (𝒳.presheaf.stalk y) (D.h_loc i) :=
      (D.hh_int i).tower_top
    have hh_mem : D.h_loc i ∈ Set.range (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField) :=
      hxj ▸ stalk_isIntegrallyClosedIn j x (hxj.symm ▸ hh_stalk)
    have hzy_range : z ∈ Subring.closure
        (Set.range (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField) ∪ {0}) := by
      have hsub : D.stalkSubring y ≤ Subring.closure
          (Set.range (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField) ∪ {0}) := by
        refine Subring.closure_le.mpr ?_
        rintro w (⟨m, rfl⟩ | rfl)
        · exact Subring.subset_closure (Or.inl ⟨m, rfl⟩)
        · obtain ⟨m, hm⟩ := hh_mem
          exact Subring.subset_closure (Or.inl ⟨m, hm⟩)
      exact hsub hzy
    let _ := 𝒳.presheaf.algebra_section_stalk ⟨y, hy⟩
    have : IsScalarTower Γ(𝒳, V) (𝒳.presheaf.stalk y) 𝒳.functionField :=
      functionField_isScalarTower (X := 𝒳) V ⟨y, hy⟩
    have : IsLocalization.AtPrime (𝒳.presheaf.stalk y) P :=
      hV_aff.isLocalization_stalk' p hy
    exact exists_denom_notMem_of_mem_closure (M := 𝒳.presheaf.stalk y) P R_V
      (fun r ↦ ⟨r, rfl⟩) R_V.zero_mem hzy_range
  · rintro _ ⟨r, rfl⟩ y hy
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := 𝒳) hy r]
    exact Subring.subset_closure (Or.inl ⟨𝒳.presheaf.germ V y hy r, rfl⟩)

private lemma exists_finite_basicOpen_cover_le {U : 𝒳.Opens} (hU : IsAffineOpen U) :
    ∃ (n : ℕ) (g : Fin n → Γ(𝒳, U)) (idx : Fin n → Fin (D.r + 1)),
      (∀ k, 𝒳.basicOpen (g k) ≤ D.U (idx k)) ∧
      U = ⨆ k, 𝒳.basicOpen (g k) := by
  classical
  have hpt : ∀ y ∈ U, ∃ (g : Γ(𝒳, U)) (i : Fin (D.r + 1)),
      y ∈ 𝒳.basicOpen g ∧ 𝒳.basicOpen g ≤ D.U i := by
    intro y hyU
    let i := D.coverIdx y
    have hyi : y ∈ D.U i := D.mem_coverIdx y
    obtain ⟨g, hg_le, hy_g⟩ := hU.exists_basicOpen_le (V := U ⊓ D.U i) ⟨y, ⟨hyU, hyi⟩⟩ hyU
    exact ⟨g, i, hy_g, hg_le.trans inf_le_right⟩
  let g_pt : (y : U) → Γ(𝒳, U) := fun y ↦ Classical.choose (hpt y.1 y.2)
  let i_pt : (y : U) → Fin (D.r + 1) :=
    fun y ↦ Classical.choose (Classical.choose_spec (hpt y.1 y.2))
  have hg_mem : ∀ y : U, y.1 ∈ 𝒳.basicOpen (g_pt y) := fun y ↦
    (Classical.choose_spec (Classical.choose_spec (hpt y.1 y.2))).1
  have hg_le : ∀ y : U, 𝒳.basicOpen (g_pt y) ≤ D.U (i_pt y) := fun y ↦
    (Classical.choose_spec (Classical.choose_spec (hpt y.1 y.2))).2
  obtain ⟨S, hS⟩ := hU.isCompact.elim_finite_subcover
    (fun y : U ↦ (𝒳.basicOpen (g_pt y) : Set 𝒳))
    (fun y ↦ (𝒳.basicOpen (g_pt y)).isOpen)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hg_mem ⟨x, hx⟩⟩)
  let L := S.toList
  refine ⟨L.length, fun k ↦ g_pt (L[k.1]'k.2), fun k ↦ i_pt (L[k.1]'k.2),
    fun k ↦ hg_le _, ?_⟩
  refine le_antisymm ?_ (iSup_le fun k ↦ 𝒳.basicOpen_le _)
  intro x hxU
  obtain ⟨y, hyS, hxy⟩ := Set.mem_iUnion₂.mp (hS hxU)
  obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hyS)
  refine Opens.mem_iSup.mpr ⟨⟨k, hk⟩, ?_⟩
  have hky' : L[k] = y := hky
  simpa [hky'] using hxy

private lemma coequifibered_adjoinMap :
    D.adjoinMap.Coequifibered := by
  classical
  have pow_eq_zero_aux : ∀ {R : Type u} [CommRing R] [IsDomain R] {a : R} {k : ℕ},
      a ^ k = 0 → a = 0 := fun {R} _ _ {a} {k} hk ↦ by
    induction k with
    | zero => rw [pow_zero] at hk; exact absurd hk one_ne_zero
    | succ m ih => rw [pow_succ, mul_eq_zero] at hk; exact hk.elim ih id
  refine Scheme.AffineZariskiSite.coequifibered_iff_forall_isLocalizationAway.mpr fun U r ↦ ?_
  let := (D.adjoinPresheaf.map (homOfLE (U.basicOpen_le r)).op).hom.toAlgebra
  by_cases hUr_ne : Nonempty (U.basicOpen r).1
  · have hU_ne : Nonempty U.1 := by
      obtain ⟨y, hy⟩ := hUr_ne
      exact ⟨⟨y, (𝒳.basicOpen_le r) hy⟩⟩
    have hr_ne0 : r ≠ 0 := by
      intro hr0
      obtain ⟨y, hy⟩ := hUr_ne
      change y ∈ 𝒳.basicOpen r at hy
      rw [hr0, Scheme.basicOpen_zero] at hy
      exact hy
    have _ : IsFractionRing Γ(𝒳, U.1) 𝒳.functionField :=
      functionField_isFractionRing_of_isAffineOpen 𝒳 U.1 U.2
    have hU_dom : IsDomain Γ(𝒳, U.1) :=
      (IsFractionRing.injective Γ(𝒳, U.1) 𝒳.functionField).isDomain _
    obtain ⟨n, g, idx, hg_le, hg_cov⟩ := D.exists_finite_basicOpen_cover_le U.2
    have hpow_z : ∀ z ∈ D.adjoinSubring (U.basicOpen r).1, ∃ N : ℕ,
        𝒳.germToFunctionField U.1 (r ^ N) * z ∈ D.adjoinSubring U.1 := by
      intro z hz
      have h_k : ∀ k : Fin n, ∃ N_k : ℕ,
          ∀ y ∈ 𝒳.basicOpen (g k),
            𝒳.germToFunctionField U.1 (r ^ N_k) * z ∈ D.stalkSubring y := by
        intro k
        by_cases hgk_ne : Nonempty (𝒳.basicOpen (g k))
        · have hgk_ne0 : g k ≠ 0 := by
            intro h0
            obtain ⟨y, hy⟩ := hgk_ne
            change y ∈ 𝒳.basicOpen (g k) at hy
            rw [h0, Scheme.basicOpen_zero] at hy
            exact hy
          have hgr_ne0 : g k * r ≠ 0 := mul_ne_zero hgk_ne0 hr_ne0
          have hDgr_eq : 𝒳.basicOpen (g k * r) =
              𝒳.basicOpen (g k) ⊓ 𝒳.basicOpen r := Scheme.basicOpen_mul (X := 𝒳) (g k) r
          have hDgr_aff : IsAffineOpen (𝒳.basicOpen (g k * r)) := U.2.basicOpen _
          have hDgk_aff : IsAffineOpen (𝒳.basicOpen (g k)) := U.2.basicOpen _
          have hDgr_ne : Nonempty (𝒳.basicOpen (g k * r)) := by
            by_contra h_emp
            have h_bot : 𝒳.basicOpen (g k * r) = ⊥ :=
              Opens.ext (Set.not_nonempty_iff_eq_empty.mp (Set.nonempty_coe_sort.not.mp h_emp))
            let := (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (g k * r))).op).hom.toAlgebra
            have h_loc_away := U.2.isLocalization_basicOpen (g k * r)
            have h_sub : Subsingleton Γ(𝒳, 𝒳.basicOpen (g k * r)) := by
              rw [h_bot]
              exact inferInstance
            obtain ⟨m, hm⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (g k * r))
              (S := Γ(𝒳, 𝒳.basicOpen (g k * r))) (x := 1) (y := 0) (Subsingleton.elim _ _)
            obtain ⟨k_pow, hk_pow⟩ := m.2
            have hpow0 : (g k * r) ^ k_pow = 0 := by
              simpa [← hk_pow] using hm
            exact hgr_ne0 (pow_eq_zero_aux hpow0)
          let r_gk : Γ(𝒳, 𝒳.basicOpen (g k)) :=
            𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (g k))).op r
          have hDgr_basic : 𝒳.basicOpen (g k * r) = 𝒳.basicOpen r_gk := by
            rw [hDgr_eq, Scheme.basicOpen_res, inf_comm]
          let : Algebra Γ(𝒳, 𝒳.basicOpen (g k)) Γ(𝒳, 𝒳.basicOpen (g k * r)) :=
            (𝒳.presheaf.map (homOfLE (hDgr_eq ▸ inf_le_left)).op).hom.toAlgebra
          have h_away : IsLocalization.Away r_gk Γ(𝒳, 𝒳.basicOpen (g k * r)) := by
            have h_base := hDgk_aff.isLocalization_basicOpen r_gk
            have h_alg_eq : 𝒳.presheaf.map (homOfLE (hDgr_eq ▸ inf_le_left)).op =
                𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le r_gk)).op ≫
                  𝒳.presheaf.map (eqToHom hDgr_basic).op := by
              rw [← Functor.map_comp, ← op_comp]; rfl
            let e : Γ(𝒳, 𝒳.basicOpen r_gk) ≃ₐ[Γ(𝒳, 𝒳.basicOpen (g k))]
                Γ(𝒳, 𝒳.basicOpen (g k * r)) :=
              { (𝒳.presheaf.mapIso (eqToIso hDgr_basic).op).commRingCatIsoToRingEquiv with
                commutes' := fun x ↦ by
                  change (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le r_gk)).op ≫
                    𝒳.presheaf.map (eqToHom hDgr_basic).op) x =
                    algebraMap Γ(𝒳, 𝒳.basicOpen (g k)) Γ(𝒳, 𝒳.basicOpen (g k * r)) x
                  rw [← h_alg_eq]
                  rfl }
            exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers r_gk) e
          have h_le_i : 𝒳.basicOpen (g k * r) ≤ D.U (idx k) :=
            hDgr_eq ▸ inf_le_left.trans (hg_le k)
          have hz_gr : z ∈ D.adjoinSubring (𝒳.basicOpen (g k * r)) := by
            intro y hy
            exact hz y (hDgr_eq ▸ hy).2
          rw [D.adjoinSubring_eq_closure_of_le hDgr_aff h_le_i] at hz_gr
          let R_gk := Subring.closure (Set.range (𝒳.germToFunctionField (𝒳.basicOpen (g k))) ∪
            {D.h_loc (idx k)})
          have : IsScalarTower Γ(𝒳, 𝒳.basicOpen (g k)) Γ(𝒳, 𝒳.basicOpen (g k * r))
              𝒳.functionField := .of_algebraMap_eq' <| by
            ext x
            simp [RingHom.algebraMap_toAlgebra, ← ConcreteCategory.comp_apply]
          obtain ⟨Nk, hNk⟩ := exists_pow_mul_mem_of_mem_closure_away (r := r_gk) R_gk
            (fun a ↦ Subring.subset_closure (Or.inl ⟨a, rfl⟩))
            (Subring.subset_closure (Or.inr rfl)) hz_gr
          refine ⟨Nk, fun y hy ↦ ?_⟩
          have heq_r : algebraMap Γ(𝒳, 𝒳.basicOpen (g k)) 𝒳.functionField (r_gk ^ Nk) =
              𝒳.germToFunctionField U.1 (r ^ Nk) := by
            rw [map_pow, map_pow]
            congr 1
            change 𝒳.presheaf.germ (𝒳.basicOpen (g k)) (genericPoint 𝒳) _
                (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (g k))).op r) =
              𝒳.presheaf.germ U.1 (genericPoint 𝒳) _ r
            rw [← ConcreteCategory.comp_apply, 𝒳.presheaf.germ_res]
          rw [← heq_r]
          have hmem_adj : algebraMap Γ(𝒳, 𝒳.basicOpen (g k)) 𝒳.functionField (r_gk ^ Nk) * z ∈
              D.adjoinSubring (𝒳.basicOpen (g k)) := by
            rw [D.adjoinSubring_eq_closure_of_le hDgk_aff (hg_le k)]
            exact hNk
          exact hmem_adj y hy
        · refine ⟨0, fun y hy ↦ False.elim (hgk_ne ⟨⟨y, hy⟩⟩)⟩
      choose Nk hNk using h_k
      let N := Finset.univ.sup Nk
      refine ⟨N, fun y hyU ↦ ?_⟩
      have hy_cov : y ∈ ⨆ k, 𝒳.basicOpen (g k) := hg_cov ▸ hyU
      obtain ⟨k, hyk⟩ := Opens.mem_iSup.mp hy_cov
      have hle : Nk k ≤ N := Finset.le_sup (Finset.mem_univ k)
      have heq : 𝒳.germToFunctionField U.1 (r ^ N) * z =
          𝒳.germToFunctionField U.1 (r ^ (N - Nk k)) *
            (𝒳.germToFunctionField U.1 (r ^ Nk k) * z) := by
        rw [← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
      rw [heq]
      refine (D.stalkSubring y).mul_mem ?_ (hNk k y hyk)
      rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := 𝒳) hyU (r ^ (N - Nk k))]
      exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)
    let := (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le r)).op).hom.toAlgebra
    have hloc_base := U.2.isLocalization_basicOpen r
    have hunit_r : IsUnit (algebraMap (D.adjoinPresheaf.obj (.op U))
        (D.adjoinPresheaf.obj (.op (U.basicOpen r))) (D.adjoinMap.app (.op U) r)) := by
      have hu : IsUnit (algebraMap Γ(𝒳, U.1) Γ(𝒳, 𝒳.basicOpen r) r) :=
        IsLocalization.map_units Γ(𝒳, 𝒳.basicOpen r) (⟨r, 1, pow_one r⟩ : Submonoid.powers r)
      have hcomm := hu.map (D.adjoinMapApp (U.basicOpen r).1).hom
      have heq_map : (D.adjoinMapApp (U.basicOpen r).1)
            (algebraMap Γ(𝒳, U.1) Γ(𝒳, 𝒳.basicOpen r) r) =
          algebraMap (D.adjoinPresheaf.obj (.op U))
            (D.adjoinPresheaf.obj (.op (U.basicOpen r))) (D.adjoinMap.app (.op U) r) := by
        change (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le r)).op ≫
            D.adjoinMap.app (.op (U.basicOpen r))) r =
          (D.adjoinMap.app (.op U) ≫ D.adjoinPresheaf.map (homOfLE (U.basicOpen_le r)).op) r
        exact congrArg
          (fun φ : Γ(𝒳, U.1) ⟶ D.adjoinPresheaf.obj (.op (U.basicOpen r)) ↦ φ r)
          (D.adjoinMap.naturality (homOfLE (U.basicOpen_le r)).op)
      exact heq_map ▸ hcomm
    refine
      { map_units := ?_
        surj := ?_
        exists_of_eq := ?_ }
    · rintro ⟨_, m, rfl⟩
      rw [map_pow]
      exact hunit_r.pow m
    · intro z
      let eUr : D.adjoinPresheaf.obj (.op (U.basicOpen r)) ≅
          CommRingCat.of (D.adjoinSubring (U.basicOpen r).1) :=
        eqToIso (D.presheafObj_eq_of_nonempty hUr_ne)
      let eU : D.adjoinPresheaf.obj (.op U) ≅ CommRingCat.of (D.adjoinSubring U.1) :=
        eqToIso (D.presheafObj_eq_of_nonempty hU_ne)
      let z_val : 𝒳.functionField := (eUr.hom z : D.adjoinSubring (U.basicOpen r).1).1
      have hz_mem : z_val ∈ D.adjoinSubring (U.basicOpen r).1 :=
        (eUr.hom z : D.adjoinSubring (U.basicOpen r).1).2
      obtain ⟨N, hN⟩ := hpow_z z_val hz_mem
      let a_sub : D.adjoinSubring U.1 := ⟨𝒳.germToFunctionField U.1 (r ^ N) * z_val, hN⟩
      let a : D.adjoinPresheaf.obj (.op U) := eU.inv a_sub
      refine ⟨⟨a, ⟨(D.adjoinMap.app (.op U) r) ^ N, ⟨N, rfl⟩⟩⟩, ?_⟩
      apply eUr.commRingCatIsoToRingEquiv.injective
      apply Subtype.ext
      change (eUr.hom (z * algebraMap (D.adjoinPresheaf.obj (.op U))
          (D.adjoinPresheaf.obj (.op (U.basicOpen r))) ((D.adjoinMap.app (.op U) r) ^ N))).1 =
        (eUr.hom (algebraMap (D.adjoinPresheaf.obj (.op U))
          (D.adjoinPresheaf.obj (.op (U.basicOpen r))) (eU.inv a_sub))).1
      rw [map_mul, map_pow, map_pow, Subring.coe_mul, SubmonoidClass.coe_pow]
      have h_res_map : ∀ w : D.adjoinPresheaf.obj (.op U),
          (eUr.hom (algebraMap (D.adjoinPresheaf.obj (.op U))
            (D.adjoinPresheaf.obj (.op (U.basicOpen r))) w)).1 = (eU.hom w).1 := fun w ↦ by
        have hmor : D.adjoinPresheaf.map (homOfLE (U.basicOpen_le r)).op ≫ eUr.hom =
            eU.hom ≫ CommRingCat.ofHom
              (Subring.inclusion fun (z : 𝒳.functionField) (hz : z ∈ D.adjoinSubring U.1)
                y hy ↦ hz y ((𝒳.basicOpen_le r) hy)) := by
          rw [← D.presheafMap_conj (Scheme.AffineZariskiSite.toOpens_mono (U.basicOpen_le r))
            hU_ne hUr_ne]
          change _ = eU.hom ≫ (eU.inv ≫ D.adjoinPresheaf.map (homOfLE (U.basicOpen_le r)).op ≫
            eUr.hom)
          simp only [Iso.hom_inv_id_assoc]
        exact congrArg
          (fun φ : D.adjoinPresheaf.obj (.op U) ⟶
            CommRingCat.of (D.adjoinSubring (U.basicOpen r).1) ↦ (φ w).1) hmor
      have h_eU_r : (eU.hom (D.adjoinMap.app (.op U) r)).1 = 𝒳.germToFunctionField U.1 r := by
        have hmor := D.adjoinMapApp_comp U.1 hU_ne
        exact congrArg (fun φ : Γ(𝒳, U.1) ⟶ CommRingCat.of (D.adjoinSubring U.1) ↦ (φ r).1) hmor
      rw [h_res_map, h_res_map, h_eU_r]
      have h_eU_a : (eU.hom (eU.inv a_sub)).1 = a_sub.1 := by
        change ((eU.inv ≫ eU.hom) a_sub).1 = a_sub.1
        rw [eU.inv_hom_id]
        rfl
      rw [h_eU_a]
      change z_val * (𝒳.germToFunctionField U.1 r) ^ N =
        𝒳.germToFunctionField U.1 (r ^ N) * z_val
      rw [← map_pow, mul_comm]
    · intro x y hxy
      refine ⟨1, ?_⟩
      let eU : D.adjoinPresheaf.obj (.op U) ≅ CommRingCat.of (D.adjoinSubring U.1) :=
        eqToIso (D.presheafObj_eq_of_nonempty hU_ne)
      let eUr : D.adjoinPresheaf.obj (.op (U.basicOpen r)) ≅
          CommRingCat.of (D.adjoinSubring (U.basicOpen r).1) :=
        eqToIso (D.presheafObj_eq_of_nonempty hUr_ne)
      have hinj : Function.Injective (algebraMap (D.adjoinPresheaf.obj (.op U))
          (D.adjoinPresheaf.obj (.op (U.basicOpen r)))) := by
        intro u v huv
        apply eU.commRingCatIsoToRingEquiv.injective
        apply Subtype.ext
        change (eU.hom u).1 = (eU.hom v).1
        have h_res_map : ∀ w : D.adjoinPresheaf.obj (.op U),
            (eUr.hom (algebraMap (D.adjoinPresheaf.obj (.op U))
              (D.adjoinPresheaf.obj (.op (U.basicOpen r))) w)).1 = (eU.hom w).1 := fun w ↦ by
          have hmor : D.adjoinPresheaf.map (homOfLE (U.basicOpen_le r)).op ≫ eUr.hom =
              eU.hom ≫ CommRingCat.ofHom
                (Subring.inclusion fun (z : 𝒳.functionField) (hz : z ∈ D.adjoinSubring U.1)
                  y hy ↦ hz y ((𝒳.basicOpen_le r) hy)) := by
            rw [← D.presheafMap_conj (Scheme.AffineZariskiSite.toOpens_mono (U.basicOpen_le r))
              hU_ne hUr_ne]
            change _ = eU.hom ≫ (eU.inv ≫ D.adjoinPresheaf.map (homOfLE (U.basicOpen_le r)).op ≫
              eUr.hom)
            simp only [Iso.hom_inv_id_assoc]
          exact congrArg
            (fun φ : D.adjoinPresheaf.obj (.op U) ⟶
              CommRingCat.of (D.adjoinSubring (U.basicOpen r).1) ↦ (φ w).1) hmor
        rw [← h_res_map u, ← h_res_map v, huv]
      rw [hinj hxy]
  · have h_sub : Subsingleton (D.adjoinPresheaf.obj (.op (U.basicOpen r))) := by
      change Subsingleton (D.presheafObj (U.basicOpen r).1)
      dsimp only [presheafObj]
      split_ifs
      exact inferInstance
    have hr_nilp : IsNilpotent (D.adjoinMap.app (.op U) r) := by
      by_cases hU_ne : Nonempty U.1
      · have _ : IsFractionRing Γ(𝒳, U.1) 𝒳.functionField :=
          functionField_isFractionRing_of_isAffineOpen 𝒳 U.1 U.2
        have hU_dom : IsDomain Γ(𝒳, U.1) :=
          (IsFractionRing.injective Γ(𝒳, U.1) 𝒳.functionField).isDomain _
        have hr0 : r = 0 := by
          by_contra hr_ne0
          have h_bot : 𝒳.basicOpen r = ⊥ :=
            Opens.ext (Set.not_nonempty_iff_eq_empty.mp (Set.nonempty_coe_sort.not.mp hUr_ne))
          let := (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le r)).op).hom.toAlgebra
          have h_loc_away := U.2.isLocalization_basicOpen r
          have h_sub_ring : Subsingleton Γ(𝒳, 𝒳.basicOpen r) := by
            rw [h_bot]
            exact inferInstance
          obtain ⟨m, hm⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers r)
            (S := Γ(𝒳, 𝒳.basicOpen r)) (x := 1) (y := 0) (Subsingleton.elim _ _)
          obtain ⟨k_pow, hk_pow⟩ := m.2
          have hpow0 : r ^ k_pow = 0 := by
            simpa [← hk_pow] using hm
          exact hr_ne0 (pow_eq_zero_aux hpow0)
        rw [hr0]
        change IsNilpotent ((D.adjoinMap.app (.op U)).hom 0)
        rw [map_zero]
        exact IsNilpotent.zero
      · have h_subU : Subsingleton (D.adjoinPresheaf.obj (.op U)) := by
          change Subsingleton (D.presheafObj U.1)
          dsimp only [presheafObj]
          split_ifs
          exact inferInstance
        exact ⟨1, Subsingleton.elim _ _⟩
    exact isLocalization_away_of_subsingleton hr_nilp

end AdjoinSetup

private lemma isReduced_presheafObj {𝒳 : Scheme.{u}} [IsIntegral 𝒳] (D : AdjoinSetup 𝒳)
    (U : 𝒳.Opens) : _root_.IsReduced (D.presheafObj U) := by
  classical
  by_cases hU : Nonempty U
  · let e := (eqToIso (D.presheafObj_eq_of_nonempty hU)).commRingCatIsoToRingEquiv
    refine ⟨fun x hx ↦ e.injective ?_⟩
    rw [map_zero]
    exact IsReduced.eq_zero _ (hx.map e.toRingHom)
  · let e := (eqToIso (D.presheafObj_eq_punit hU)).commRingCatIsoToRingEquiv
    refine ⟨fun x _ ↦ e.injective (Subsingleton.elim _ _)⟩

private lemma isIntegral_adjoinGlued {𝒳 : Scheme.{u}} [IsIntegral 𝒳] (D : AdjoinSetup 𝒳) :
    IsIntegral (Scheme.AffineZariskiSite.relativeGluingData D.coequifibered_adjoinMap).glued := by
  classical
  let G := Scheme.AffineZariskiSite.relativeGluingData D.coequifibered_adjoinMap
  have hRed_cover : ∀ U : G.cover.I₀, IsReduced (G.cover.X U) := fun U ↦ by
    let _ : _root_.IsReduced (D.adjoinPresheaf.obj (.op U)) := isReduced_presheafObj D U.1
    change IsReduced (Spec (D.adjoinPresheaf.obj (.op U)))
    infer_instance
  have hRed : IsReduced G.glued := @IsReduced.of_openCover G.glued G.cover hRed_cover
  have hDom_of_ne : ∀ U : 𝒳.AffineZariskiSite, Nonempty U.1 →
      IsDomain (D.adjoinPresheaf.obj (.op U)) := fun U hU ↦ by
    let e := (eqToIso (D.presheafObj_eq_of_nonempty hU)).commRingCatIsoToRingEquiv
    have hnt : Nontrivial (D.adjoinPresheaf.obj (.op U)) :=
      ⟨⟨e.symm 0, e.symm 1, fun h ↦ zero_ne_one (e.symm.injective h)⟩⟩
    have hnzd : NoZeroDivisors (D.adjoinPresheaf.obj (.op U)) :=
      ⟨fun {a b} hab ↦ by
        have hmul : e a * e b = 0 :=
          (e.map_mul a b).symm.trans (e.map_eq_zero_iff.mpr hab)
        exact (mul_eq_zero.mp hmul).imp
          (fun ha ↦ e.injective (ha.trans e.map_zero.symm))
          (fun hb ↦ e.injective (hb.trans e.map_zero.symm))⟩
    exact IsDomain.mk
  have hIrr : IrreducibleSpace G.glued := by
    have hNE : Nonempty G.glued := by
      let U₀ : 𝒳.AffineZariskiSite := ⟨D.U 0, D.hU_aff 0⟩
      have _ : IsDomain (D.adjoinPresheaf.obj (.op U₀)) := hDom_of_ne U₀ (D.hU_ne 0)
      have _ : Nonempty (Spec (D.adjoinPresheaf.obj (.op U₀))) := inferInstance
      have x₀ : G.cover.X U₀ := by
        change Spec (D.adjoinPresheaf.obj (.op U₀))
        exact Classical.arbitrary _
      exact ⟨(G.cover.f U₀) x₀⟩
    have hPre : PreirreducibleSpace G.glued := ⟨fun O₁ O₂ hO₁ hO₂ hO₁ne hO₂ne ↦ by
      obtain ⟨x₁, hx₁⟩ := hO₁ne
      obtain ⟨x₂, hx₂⟩ := hO₂ne
      obtain ⟨U₁, y₁, hy₁⟩ := G.cover.exists_eq x₁
      obtain ⟨U₂, y₂, hy₂⟩ := G.cover.exists_eq x₂
      have hU₁ : Nonempty U₁.1 := by
        by_contra h_empty
        have e := (eqToIso (D.presheafObj_eq_punit h_empty)).commRingCatIsoToRingEquiv
        change Spec (D.adjoinPresheaf.obj (.op U₁)) at y₁
        let p : PrimeSpectrum PUnit.{u + 1} := PrimeSpectrum.comap e.symm.toRingHom y₁
        exact p.isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem _
            (Subsingleton.elim (0 : PUnit.{u + 1}) 1 ▸ p.asIdeal.zero_mem) isUnit_one)
      have hU₂ : Nonempty U₂.1 := by
        by_contra h_empty
        have e := (eqToIso (D.presheafObj_eq_punit h_empty)).commRingCatIsoToRingEquiv
        change Spec (D.adjoinPresheaf.obj (.op U₂)) at y₂
        let p : PrimeSpectrum PUnit.{u + 1} := PrimeSpectrum.comap e.symm.toRingHom y₂
        exact p.isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem _
            (Subsingleton.elim (0 : PUnit.{u + 1}) 1 ▸ p.asIdeal.zero_mem) isUnit_one)
      have hU₁₂_ne : ((U₁.1 ⊓ U₂.1 : 𝒳.Opens) : Set 𝒳).Nonempty := by
        obtain ⟨z, -, hz⟩ := PreirreducibleSpace.isPreirreducible_univ (U₁.1 : Set 𝒳) (U₂.1 : Set 𝒳)
          U₁.1.isOpen U₂.1.isOpen
          ⟨hU₁.some.1, trivial, hU₁.some.2⟩ ⟨hU₂.some.1, trivial, hU₂.some.2⟩
        exact ⟨z, hz⟩
      obtain ⟨z, hz⟩ := hU₁₂_ne
      obtain ⟨f, g, e, hzW⟩ := exists_basicOpen_le_affine_inter U₁.2 U₂.2 z hz
      let W : 𝒳.AffineZariskiSite := U₁.basicOpen f
      have hW_ne : Nonempty W.1 := ⟨⟨z, hzW⟩⟩
      let f₁ : W ⟶ U₁ := homOfLE (U₁.basicOpen_le f)
      let f₂ : W ⟶ U₂ := eqToHom (Subtype.ext (by exact e)) ≫ homOfLE (U₂.basicOpen_le g)
      have h_inj : ∀ {U : 𝒳.AffineZariskiSite} (hU : Nonempty U.1) (f : W ⟶ U),
          Function.Injective (D.adjoinPresheaf.map f.op) := by
        intro U hU f
        have h_sub : D.adjoinSubring U.1 ≤ D.adjoinSubring W.1 :=
          fun w hw y hy ↦ hw y (Scheme.AffineZariskiSite.toOpens_mono f.le hy)
        have hinj_sub : Function.Injective (Subring.inclusion h_sub) :=
          Subring.inclusion_injective h_sub
        have h_eq : D.adjoinPresheaf.map f.op =
            eqToHom (D.presheafObj_eq_of_nonempty hU) ≫
            CommRingCat.ofHom (Subring.inclusion h_sub) ≫
            eqToHom (D.presheafObj_eq_of_nonempty hW_ne).symm := by
          change D.presheafMap (Scheme.AffineZariskiSite.toOpens_mono f.le) = _
          rw [← D.presheafMap_conj (Scheme.AffineZariskiSite.toOpens_mono f.le) hU hW_ne]
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
            eqToHom_trans_assoc, Category.id_comp]
        rw [h_eq]
        change Function.Injective ((eqToIso (D.presheafObj_eq_of_nonempty hW_ne).symm).hom.hom.comp
          ((Subring.inclusion h_sub).comp
            (eqToIso (D.presheafObj_eq_of_nonempty hU)).hom.hom))
        let eW := (eqToIso (D.presheafObj_eq_of_nonempty hW_ne).symm).commRingCatIsoToRingEquiv
        let eU := (eqToIso (D.presheafObj_eq_of_nonempty hU)).commRingCatIsoToRingEquiv
        exact eW.injective.comp (hinj_sub.comp eU.injective)
      have h_dense : ∀ {U : 𝒳.AffineZariskiSite} (hU : Nonempty U.1) (f : W ⟶ U),
          DenseRange (G.functor.map f) := by
        intro U hU f
        change DenseRange (PrimeSpectrum.comap (D.adjoinPresheaf.map f.op).hom)
        rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
        intro x hx
        rw [RingHom.mem_ker] at hx
        exact ⟨1, by rw [pow_one]; exact (h_inj hU f) (hx.trans (map_zero _).symm)⟩
      have _ : (G.functor ⋙ Scheme.forget).IsLocallyDirected :=
        Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
      have h_meet : ∀ {U : 𝒳.AffineZariskiSite} (hU : Nonempty U.1) (f : W ⟶ U)
          {O : Set G.glued} (hO : IsOpen O) (y : G.cover.X U)
          (hy : (G.cover.f U) y ∈ O),
          ((G.cover.f W) ⁻¹' O).Nonempty := by
        intro U hU f O hO y hy
        have h_open : IsOpen ((G.cover.f U) ⁻¹' O) :=
          hO.preimage (G.cover.f U).continuous
        obtain ⟨w₀, hw⟩ := (h_dense hU f).exists_mem_open h_open ⟨y, hy⟩
        refine ⟨w₀, ?_⟩
        change (colimit.ι G.functor W) w₀ ∈ O
        rw [← colimit.w G.functor f]
        exact hw
      have _ : IsDomain (D.adjoinPresheaf.obj (.op W)) := hDom_of_ne W hW_ne
      have _ : IrreducibleSpace (G.cover.X W) := by
        change IrreducibleSpace (Spec (D.adjoinPresheaf.obj (.op W)))
        infer_instance
      have h1 := h_meet hU₁ f₁ hO₁ y₁ (by simpa [hy₁] using hx₁)
      have h2 := h_meet hU₂ f₂ hO₂ y₂ (by simpa [hy₂] using hx₂)
      obtain ⟨w, hw₁, hw₂⟩ := PreirreducibleSpace.isPreirreducible_univ _ _
        (hO₁.preimage (G.cover.f W).continuous)
        (hO₂.preimage (G.cover.f W).continuous)
        ⟨h1.some, trivial, h1.some_mem⟩ ⟨h2.some, trivial, h2.some_mem⟩
      exact ⟨(G.cover.f W) w, hw₁, hw₂⟩⟩
    exact { toPreirreducibleSpace := hPre, toNonempty := hNE }
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private lemma isFinite_adjoinToBase {𝒳 : Scheme.{u}} [IsIntegral 𝒳] (D : AdjoinSetup 𝒳) :
    IsFinite (Scheme.AffineZariskiSite.relativeGluingData D.coequifibered_adjoinMap).toBase := by
  classical
  let G := Scheme.AffineZariskiSite.relativeGluingData D.coequifibered_adjoinMap
  let ι := { V : 𝒳.AffineZariskiSite // ∃ i : Fin (D.r + 1), V.1 ≤ D.U i }
  let Ucov : ι → 𝒳.affineOpens := fun v ↦ ⟨v.1.1, v.1.2⟩
  have hcov : ⨆ v : ι, (Ucov v : 𝒳.Opens) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let i := D.coverIdx x
    have hxi : x ∈ D.U i := D.mem_coverIdx x
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVle⟩ :=
      𝒳.isBasis_affineOpens.exists_subset_of_mem_open hxi (D.U i).isOpen
    exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, i, hVle⟩, hxV⟩
  let P : MorphismProperty Scheme := fun {_ _} g ↦ IsFinite g
  have hHas : HasAffineProperty P (AlgebraicGeometry.affineAnd RingHom.Finite) := by
    rw [HasAffineProperty.affineAnd_iff P RingHom.finite_respectsIso
      RingHom.finite_localizationPreserves.away RingHom.finite_ofLocalizationSpan]
    intro _ _ g; exact isFinite_iff g
  refine @HasAffineProperty.of_iSup_eq_top P (AlgebraicGeometry.affineAnd
      RingHom.Finite) hHas _ _ G.toBase ι Ucov hcov fun v ↦ ?_
  suffices hv : IsFinite (G.toBase ∣_ Ucov v) from
    ⟨@isAffine_of_isAffineHom _ _ (G.toBase ∣_ Ucov v) hv.toIsAffineHom v.1.2,
      hv.finite_app ⊤ (@isAffineOpen_top (Ucov v : Scheme) v.1.2)⟩
  let e_res : Arrow.mk (G.toBase ∣_ Ucov v) ≅ Arrow.mk (pullback.snd G.toBase v.1.1.ι) :=
    morphismRestrictEq G.toBase (Scheme.Opens.opensRange_ι v.1.1).symm ≪≫
      morphismRestrictOpensRange G.toBase v.1.1.ι
  have h_fac : G.toBase ∣_ Ucov v =
      e_res.hom.left ≫ pullback.snd G.toBase v.1.1.ι ≫ e_res.inv.right := by
    have hw : (G.toBase ∣_ Ucov v) ≫ e_res.hom.right =
        e_res.hom.left ≫ pullback.snd G.toBase v.1.1.ι := e_res.hom.w.symm
    have hr : e_res.hom.right ≫ e_res.inv.right = 𝟙 _ :=
      (Arrow.rightFunc.mapIso e_res).hom_inv_id
    dsimp only [Arrow.mk_right] at hr
    rw [← Category.assoc, ← hw, Category.assoc, hr, Category.comp_id]
  suffices hsnd : IsFinite (pullback.snd G.toBase v.1.1.ι) by
    have _ : IsIso e_res.hom.left := (Arrow.leftFunc.mapIso e_res).isIso_hom
    have _ : IsIso e_res.inv.right := (Arrow.rightFunc.mapIso e_res).isIso_inv
    rw [h_fac]
    infer_instance
  have hpb := (G.isPullback_natTrans_ι_toBase v.1).flip
  have hnat : G.natTrans.app v.1 = Spec.map (D.adjoinMap.app (.op v.1)) ≫
      (Scheme.AffineZariskiSite.restrictIsoSpec 𝒳).inv.app v.1 :=
    rfl
  have heq : pullback.snd G.toBase v.1.1.ι =
      (hpb.isoPullback).inv ≫ (Spec.map (D.adjoinMap.app (.op v.1)) ≫
        (Scheme.AffineZariskiSite.restrictIsoSpec 𝒳).inv.app v.1) :=
    (IsPullback.isoPullback_inv_snd hpb).symm.trans (congrArg ((hpb.isoPullback).inv ≫ ·) hnat)
  rw [heq]
  have _ : IsIso ((Scheme.AffineZariskiSite.restrictIsoSpec 𝒳).inv.app v.1) := inferInstance
  have _ : IsIso hpb.isoPullback.inv := inferInstance
  suffices hspec : IsFinite (Spec.map (D.adjoinMap.app (.op v.1))) from
    MorphismProperty.IsStableUnderComposition.comp_mem (P := @IsFinite)
      hpb.isoPullback.inv (Spec.map (D.adjoinMap.app (.op v.1)) ≫
        (Scheme.AffineZariskiSite.restrictIsoSpec 𝒳).inv.app v.1)
      inferInstance (MorphismProperty.IsStableUnderComposition.comp_mem (P := @IsFinite)
        _ _ hspec inferInstance)
  rw [IsFinite.SpecMap_iff]
  by_cases hV : Nonempty v.1.1
  · obtain ⟨i, hle⟩ := v.2
    have _ : Nonempty (D.U i) := D.hU_ne i
    have hclosure : D.adjoinSubring v.1.1 =
        Subring.closure (Set.range (𝒳.germToFunctionField v.1.1) ∪ {D.h_loc i}) :=
      D.adjoinSubring_eq_closure_of_le v.1.2 hle
    have hh_intV : _root_.IsIntegral Γ(𝒳, v.1.1) (D.h_loc i) := isIntegral_of_le hle (D.hh_int i)
    let _ : Algebra Γ(𝒳, v.1.1) 𝒳.functionField := (𝒳.germToFunctionField v.1.1).hom.toAlgebra
    let A_alg : Subalgebra Γ(𝒳, v.1.1) 𝒳.functionField := Algebra.adjoin Γ(𝒳, v.1.1) {D.h_loc i}
    have hA_fin : Module.Finite Γ(𝒳, v.1.1) A_alg := .of_fg hh_intV.fg_adjoin_singleton
    have hA_eq : A_alg.toSubring = D.adjoinSubring v.1.1 := by
      rw [hclosure]
      apply le_antisymm
      · intro w hw
        change w ∈ A_alg at hw
        refine Algebra.adjoin_induction
          (fun x hx ↦ Subring.subset_closure (Or.inr hx))
          (fun r ↦ Subring.subset_closure (Or.inl ⟨r, rfl⟩))
          (fun _ _ _ _ hx hy ↦ Subring.add_mem _ hx hy)
          (fun _ _ _ _ hx hy ↦ Subring.mul_mem _ hx hy) hw
      · refine Subring.closure_le.mpr ?_
        rintro w (⟨r, rfl⟩ | rfl)
        · exact A_alg.algebraMap_mem r
        · exact Algebra.subset_adjoin rfl
    let _ : Algebra Γ(𝒳, v.1.1) (D.adjoinPresheaf.obj (.op v.1)) :=
      (D.adjoinMap.app (.op v.1)).hom.toAlgebra
    let e_ring : A_alg ≃+* D.adjoinPresheaf.obj (.op v.1) :=
      (RingEquiv.subringCongr hA_eq).trans
        (eqToIso (D.presheafObj_eq_of_nonempty hV)).symm.commRingCatIsoToRingEquiv
    let e_alg : A_alg ≃ₐ[Γ(𝒳, v.1.1)] D.adjoinPresheaf.obj (.op v.1) :=
      AlgEquiv.ofRingEquiv (f := e_ring) fun r ↦ by
        apply (eqToIso (D.presheafObj_eq_of_nonempty hV)).commRingCatIsoToRingEquiv.injective
        change (eqToIso (D.presheafObj_eq_of_nonempty hV)).hom.hom (e_ring (algebraMap _ _ r)) =
          (eqToIso (D.presheafObj_eq_of_nonempty hV)).hom.hom ((D.adjoinMap.app (.op v.1)).hom r)
        have h_lhs : ((eqToIso (D.presheafObj_eq_of_nonempty hV)).hom.hom
              (e_ring (algebraMap Γ(𝒳, v.1.1) A_alg r)) : 𝒳.functionField) =
            𝒳.germToFunctionField v.1.1 r := by
          change ((eqToIso (D.presheafObj_eq_of_nonempty hV)).hom.hom
            ((eqToIso (D.presheafObj_eq_of_nonempty hV)).inv.hom
              ((RingEquiv.subringCongr hA_eq) ⟨𝒳.germToFunctionField v.1.1 r,
                (A_alg.algebraMap_mem r)⟩)) : 𝒳.functionField) = _
          rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
          rfl
        have h_rhs : ((eqToIso (D.presheafObj_eq_of_nonempty hV)).hom.hom
              ((D.adjoinMap.app (.op v.1)).hom r) : 𝒳.functionField) =
            𝒳.germToFunctionField v.1.1 r := by
          change (((D.adjoinMapApp v.1.1 ≫ eqToHom (D.presheafObj_eq_of_nonempty hV)).hom r :
            D.adjoinSubring v.1.1) : 𝒳.functionField) = _
          rw [D.adjoinMapApp_comp v.1.1 hV]
          rfl
        exact Subtype.ext (h_lhs.trans h_rhs.symm)
    change Module.Finite Γ(𝒳, v.1.1) (D.adjoinPresheaf.obj (.op v.1))
    exact Module.Finite.equiv e_alg.toLinearEquiv
  · let _ : Algebra Γ(𝒳, v.1.1) (D.adjoinPresheaf.obj (.op v.1)) :=
      (D.adjoinMap.app (.op v.1)).hom.toAlgebra
    have _ : Subsingleton (D.adjoinPresheaf.obj (.op v.1)) := by
      change Subsingleton (D.presheafObj v.1.1)
      rw [D.presheafObj_eq_punit hV]
      exact inferInstance
    change Module.Finite Γ(𝒳, v.1.1) (D.adjoinPresheaf.obj (.op v.1))
    exact ⟨⟨{0}, Submodule.eq_top_iff'.mpr fun x ↦ by
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _⟩⟩

private lemma isIso_pullbackSnd_adjoinToBase {X 𝒳 : Scheme.{u}} [IsRegular X]
    [IsIntegral 𝒳] (D : AdjoinSetup 𝒳) (j : X ⟶ 𝒳) [IsOpenImmersion j] :
    IsIso (pullback.snd
      (Scheme.AffineZariskiSite.relativeGluingData D.coequifibered_adjoinMap).toBase j) := by
  classical
  let G := Scheme.AffineZariskiSite.relativeGluingData D.coequifibered_adjoinMap
  let ι := { V : 𝒳.AffineZariskiSite // V.1 ≤ j.opensRange }
  let Ucov : ι → X.Opens := fun v ↦ j ⁻¹ᵁ v.1.1
  have hcov : ⨆ v : ι, Ucov v = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : j x ∈ j.opensRange := ⟨x, rfl⟩
    obtain ⟨_, ⟨V, hV, rfl⟩, hxjV, hVle⟩ :=
      𝒳.isBasis_affineOpens.exists_subset_of_mem_open hx j.opensRange.isOpen
    exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hVle⟩, hxjV⟩
  let 𝒰 := X.openCoverOfIsOpenCover Ucov hcov
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms _) 𝒰).mpr fun v ↦ ?_
  have h_range_sub : Set.range v.1.1.ι ⊆ Set.range j := fun z hz ↦ by
    obtain ⟨w, rfl⟩ := hz
    exact v.2 w.2
  let lift_v : (v.1.1 : Scheme.{u}) ⟶ X :=
    IsOpenImmersion.lift j v.1.1.ι h_range_sub
  have hlift_v : lift_v ≫ j = v.1.1.ι := IsOpenImmersion.lift_fac _ _ _
  have _ : IsOpenImmersion lift_v := by dsimp [lift_v]; infer_instance
  have h_eq_range : lift_v.opensRange = Ucov v := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      change j (lift_v w) ∈ v.1.1
      rw [← Scheme.Hom.comp_apply, hlift_v]
      exact w.2
    · intro hx
      refine ⟨⟨j x, hx⟩, ?_⟩
      apply j.injective
      change (lift_v ≫ j) ⟨j x, hx⟩ = j x
      rw [hlift_v]
      rfl
  let e_U : (v.1.1 : Scheme.{u}) ≅ 𝒰.X v :=
    IsOpenImmersion.isoOfRangeEq lift_v (𝒰.f v) (by
      change (lift_v.opensRange : Set X) = ((Ucov v).ι.opensRange : Set X)
      rw [h_eq_range, Scheme.Opens.opensRange_ι])
  have he_U : e_U.hom ≫ 𝒰.f v = lift_v := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hpb_j : IsPullback (pullback.fst G.toBase j) (pullback.snd G.toBase j) G.toBase j :=
    IsPullback.of_hasPullback G.toBase j
  have hpb_lift : IsPullback (pullback.fst (pullback.snd G.toBase j) lift_v)
      (pullback.snd (pullback.snd G.toBase j) lift_v) (pullback.snd G.toBase j) lift_v :=
    IsPullback.of_hasPullback _ _
  have hpb_comp : IsPullback
      (pullback.fst (pullback.snd G.toBase j) lift_v ≫ pullback.fst G.toBase j)
      (pullback.snd (pullback.snd G.toBase j) lift_v) G.toBase v.1.1.ι := by
    rw [← hlift_v]
    exact hpb_lift.paste_horiz hpb_j
  have hpb_G := (G.isPullback_natTrans_ι_toBase v.1).flip
  let e_pb := IsPullback.isoIsPullback _ _ hpb_comp hpb_G
  have heq : pullback.snd (pullback.snd G.toBase j) lift_v =
      e_pb.hom ≫ G.natTrans.app v.1 := (IsPullback.isoIsPullback_hom_snd _ _ hpb_comp hpb_G).symm
  have hIso_app : IsIso (D.adjoinMap.app (.op v.1)) := by
    by_cases hV : Nonempty v.1.1
    · have hrange : D.adjoinSubring v.1.1 = (𝒳.germToFunctionField v.1.1).hom.range :=
        D.adjoinSubring_eq_range_of_le_opensRange j v.1.2 v.2
      have hfrac : IsFractionRing Γ(𝒳, v.1.1) 𝒳.functionField :=
        functionField_isFractionRing_of_isAffineOpen 𝒳 v.1.1 v.1.2
      have hinj : Function.Injective (𝒳.germToFunctionField v.1.1).hom :=
        IsFractionRing.injective Γ(𝒳, v.1.1) 𝒳.functionField
      have hsurj : Function.Surjective (𝒳.germToFunctionField v.1.1).hom.rangeRestrict := by
        rintro ⟨y, r, hr⟩
        exact ⟨r, Subtype.ext hr⟩
      let φ_core : Γ(𝒳, v.1.1) ≃+* D.adjoinSubring v.1.1 :=
        (RingEquiv.ofBijective (𝒳.germToFunctionField v.1.1).hom.rangeRestrict
          ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), hsurj⟩).trans
          (RingEquiv.subringCongr hrange.symm)
      have hφ_eq : D.adjoinMap.app (.op v.1) ≫ eqToHom (D.presheafObj_eq_of_nonempty hV) =
          φ_core.toCommRingCatIso.hom := by
        change D.adjoinMapApp v.1.1 ≫ eqToHom (D.presheafObj_eq_of_nonempty hV) = _
        rw [D.adjoinMapApp_comp v.1.1 hV]
        ext r
        rfl
      have hIso_comp : IsIso
          (D.adjoinMap.app (.op v.1) ≫ eqToHom (D.presheafObj_eq_of_nonempty hV)) := by
        rw [hφ_eq]
        exact φ_core.toCommRingCatIso.isIso_hom
      have hIso_eqToHom : IsIso (eqToHom (D.presheafObj_eq_of_nonempty hV)) := inferInstance
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ (D.adjoinMap.app (.op v.1))
        (eqToHom (D.presheafObj_eq_of_nonempty hV)) hIso_eqToHom hIso_comp
    · have _ : Subsingleton Γ(𝒳, v.1.1) := by
        have hbot : v.1.1 = ⊥ :=
          Opens.ext (Set.not_nonempty_iff_eq_empty.mp (Set.nonempty_coe_sort.not.mp hV))
        rw [hbot]
        exact inferInstance
      have _ : Subsingleton (D.adjoinPresheaf.obj (.op v.1)) := by
        change Subsingleton (D.presheafObj v.1.1)
        rw [D.presheafObj_eq_punit hV]
        exact inferInstance
      let φ_punit : Γ(𝒳, v.1.1) ≃+* D.adjoinPresheaf.obj (.op v.1) :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _
          map_mul' := fun _ _ ↦ Subsingleton.elim _ _
          map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
      have hφ_eq : D.adjoinMap.app (.op v.1) = φ_punit.toCommRingCatIso.hom := by
        ext r; exact Subsingleton.elim _ _
      rw [hφ_eq]
      exact φ_punit.toCommRingCatIso.isIso_hom
  have hIso_nat : IsIso (G.natTrans.app v.1) := by
    have _ : IsIso ((Functor.whiskerRight D.adjoinMap.rightOp Scheme.Spec).app v.1) := by
      change IsIso (Spec.map (D.adjoinMap.app (.op v.1))); infer_instance
    have _ : IsIso ((Scheme.AffineZariskiSite.restrictIsoSpec 𝒳).inv.app v.1) :=
      ((Scheme.AffineZariskiSite.restrictIsoSpec 𝒳).app v.1).isIso_inv
    change IsIso ((Functor.whiskerRight D.adjoinMap.rightOp Scheme.Spec).app v.1 ≫
      (Scheme.AffineZariskiSite.restrictIsoSpec 𝒳).inv.app v.1)
    exact IsIso.comp_isIso
  have hIso_lift : IsIso (pullback.snd (pullback.snd G.toBase j) lift_v) := by
    rw [heq]
    exact @IsIso.comp_isIso _ _ _ _ _ e_pb.hom (G.natTrans.app v.1) e_pb.isIso_hom hIso_nat
  have hpb_iso : IsIso (pullback.snd (pullback.snd G.toBase j) (𝒰.f v)) := by
    let e_pb2 := pullback.map (pullback.snd G.toBase j) lift_v (pullback.snd G.toBase j) (𝒰.f v)
      (𝟙 _) e_U.hom (𝟙 _) (by simp) (by simp [he_U])
    have _ : IsIso e_pb2 := by dsimp [e_pb2]; infer_instance
    have hcomp : e_pb2 ≫ pullback.snd (pullback.snd G.toBase j) (𝒰.f v) =
        pullback.snd (pullback.snd G.toBase j) lift_v ≫ e_U.hom := pullback.lift_snd _ _ _
    rw [← IsIso.eq_inv_comp] at hcomp
    rw [hcomp]
    exact IsIso.comp_isIso
  change IsIso (pullback.snd (pullback.snd G.toBase j) (𝒰.f v))
  exact hpb_iso


private lemma isDominant_of_openImm {X Y : Scheme.{u}} [IrreducibleSpace Y]
    [Nonempty X] (f : X ⟶ Y) [IsOpenImmersion f] : IsDominant f :=
  ⟨f.isOpenEmbedding.isOpen_range.dense ⟨f (Classical.arbitrary X), ⟨_, rfl⟩⟩⟩

private lemma adjoinGlued_stalk_mem_of_mem_U0 {𝒳 : Scheme.{u}} [IsIntegral 𝒳]
    (D : AdjoinSetup 𝒳) {h : 𝒳.functionField} (hh0 : D.h_loc 0 = h)
    {η : 𝒳} (hη0 : η ∈ D.U 0)
    (π : (Scheme.AffineZariskiSite.relativeGluingData D.coequifibered_adjoinMap).glued ⟶ 𝒳)
    (hπ : π = (Scheme.AffineZariskiSite.relativeGluingData D.coequifibered_adjoinMap).toBase)
    [IsIntegral (Scheme.AffineZariskiSite.relativeGluingData D.coequifibered_adjoinMap).glued]
    [IsDominant π]
    {η' : (Scheme.AffineZariskiSite.relativeGluingData D.coequifibered_adjoinMap).glued}
    (hη' : π η' = η) :
    (π.functionFieldMap.hom h) ∈
      Set.range (algebraMap
        ((Scheme.AffineZariskiSite.relativeGluingData
          D.coequifibered_adjoinMap).glued.presheaf.stalk η')
        (Scheme.AffineZariskiSite.relativeGluingData
          D.coequifibered_adjoinMap).glued.functionField) := by
  subst hπ
  let G := Scheme.AffineZariskiSite.relativeGluingData D.coequifibered_adjoinMap
  let 𝒳' := G.glued
  let π := G.toBase
  let U₀ : 𝒳.Opens := D.U 0
  have hU₀ : IsAffineOpen U₀ := D.hU_aff 0
  let V₀ : 𝒳.AffineZariskiSite := ⟨U₀, hU₀⟩
  let V₀_cov : G.cover.I₀ := V₀
  have hη'V₀ : η' ∈ Set.range (G.cover.f V₀_cov) := by
    have hpre := G.preimage_toBase_eq_range_ι V₀_cov
    change π ⁻¹' Set.range U₀.ι = Set.range (G.cover.f V₀_cov) at hpre
    rw [← hpre, Set.mem_preimage, hη']
    exact ⟨⟨η, hη0⟩, rfl⟩
  obtain ⟨w_cov, hw_cov⟩ := hη'V₀
  let W₀ : Scheme.{u} := Spec (D.adjoinPresheaf.obj (.op V₀))
  let eW : W₀ ≅ G.cover.X V₀_cov := eqToIso rfl
  let ι₀ : W₀ ⟶ 𝒳' := eW.hom ≫ G.cover.f V₀_cov
  let w : W₀ := eW.inv w_cov
  have hw : ι₀ w = η' := by
    dsimp only [ι₀, w]
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply eW.inv eW.hom, Iso.inv_hom_id]
    exact hw_cov
  have _ : IsOpenImmersion (G.cover.f V₀_cov) := G.cover.map_prop V₀_cov
  have _ : IsOpenImmersion ι₀ := inferInstance
  have _ : Nonempty W₀ := ⟨w⟩
  have _ : Nonempty (⊤ : W₀.Opens) := ⟨⟨w, trivial⟩⟩
  have _ : Nonempty U₀ := D.hU_ne 0
  have _ : IsIntegral W₀ := isIntegral_of_isOpenImmersion ι₀
  have _ : IsDominant ι₀ := isDominant_of_openImm ι₀
  have _ : IsDominant (ι₀ ≫ π) := inferInstance
  have _ : IsFractionRing Γ(𝒳, U₀) 𝒳.functionField :=
    functionField_isFractionRing_of_isAffineOpen 𝒳 U₀ hU₀
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(𝒳, U₀)) h
  have hb0 : (b : Γ(𝒳, U₀)) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hs_mem : h ∈ D.adjoinSubring U₀ := fun y hy ↦ by
    rw [D.stalkSubring_eq_of_mem y hy, ← hh0]
    exact Subring.subset_closure (Or.inr rfl)
  let eV₀ : D.adjoinPresheaf.obj (.op V₀) ≅ CommRingCat.of (D.adjoinSubring U₀) :=
    eqToIso (D.presheafObj_eq_of_nonempty (D.hU_ne 0))
  let s₀ : D.adjoinPresheaf.obj (.op V₀) := eV₀.inv ⟨h, hs_mem⟩
  have hs₀_eq : D.adjoinMap.app (.op V₀) b.1 * s₀ = D.adjoinMap.app (.op V₀) a := by
    apply eV₀.commRingCatIsoToRingEquiv.injective
    apply Subtype.ext
    rw [map_mul]
    have he_map : ∀ r : Γ(𝒳, U₀),
        (eV₀.hom (D.adjoinMap.app (.op V₀) r)).1 = 𝒳.germToFunctionField U₀ r := fun r ↦ by
      have hmor := D.adjoinMapApp_comp U₀ (D.hU_ne 0)
      exact congrArg (fun φ : Γ(𝒳, U₀) ⟶ CommRingCat.of (D.adjoinSubring U₀) ↦ (φ r).1) hmor
    have he_s : (eV₀.hom s₀).1 = h := by
      change ((eV₀.inv ≫ eV₀.hom) ⟨h, hs_mem⟩).1 = h
      rw [eV₀.inv_hom_id]; rfl
    change (eV₀.hom (D.adjoinMap.app (.op V₀) b.1)).1 * (eV₀.hom s₀).1 =
      (eV₀.hom (D.adjoinMap.app (.op V₀) a)).1
    rw [he_map b.1, he_map a, he_s, mul_comm]
    exact hab
  let t₀ : Γ(W₀, ⊤) := (Scheme.ΓSpecIso (D.adjoinPresheaf.obj (.op V₀))).inv s₀
  have hcomp_w : ι₀ ≫ π = Spec.map (D.adjoinMap.app (.op V₀)) ≫ hU₀.fromSpec := by
    have hpb : G.cover.f V₀_cov ≫ G.toBase =
        Spec.map (D.adjoinMap.app (.op V₀)) ≫ hU₀.fromSpec := by
      have h1 : G.cover.f V₀_cov ≫ G.toBase = G.natTrans.app V₀_cov ≫ V₀_cov.1.ι :=
        (G.isPullback_natTrans_ι_toBase V₀_cov).w.symm
      exact h1.trans rfl
    change (eW.hom ≫ G.cover.f V₀_cov) ≫ G.toBase = _
    rw [Category.assoc, hpb]
    change eqToHom (rfl : W₀ = G.cover.X V₀_cov) ≫ _ = _
    exact Category.id_comp _
  have hpre_top : (ι₀ ≫ π) ⁻¹ᵁ U₀ = ⊤ := by
    have h1 : (Spec.map (D.adjoinMap.app (.op V₀)) ≫ hU₀.fromSpec) ⁻¹ᵁ U₀ = ⊤ := by
      erw [Scheme.Hom.comp_preimage, hU₀.fromSpec_preimage_self]
      exact Scheme.Hom.preimage_top _
    exact (congrArg (fun f : W₀ ⟶ 𝒳 ↦ f ⁻¹ᵁ U₀) hcomp_w).trans h1
  have happ_eq : ∀ r : Γ(𝒳, U₀),
      (Scheme.ΓSpecIso (D.adjoinPresheaf.obj (.op V₀))).inv (D.adjoinMap.app (.op V₀) r) =
        (ι₀ ≫ π).appLE U₀ ⊤ hpre_top.ge r := by
    intro r
    have h1 : (D.adjoinMap.app (.op V₀) ≫
          (Scheme.ΓSpecIso (D.adjoinPresheaf.obj (.op V₀))).inv) r =
        ((Scheme.ΓSpecIso (((Scheme.AffineZariskiSite.toOpensFunctor 𝒳).op ⋙
          𝒳.presheaf).obj (.op V₀))).inv ≫
          (Spec.map (D.adjoinMap.app (.op V₀))).appTop) r :=
      ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (D.adjoinMap.app (.op V₀))) r
    have h1' : (Scheme.ΓSpecIso (D.adjoinPresheaf.obj (.op V₀))).inv
          (D.adjoinMap.app (.op V₀) r) =
        (Spec.map (D.adjoinMap.app (.op V₀))).appTop ((Scheme.ΓSpecIso Γ(𝒳, U₀)).inv r) :=
      h1
    rw [h1']
    have hfac : Spec.map (D.adjoinMap.app (.op V₀)) ≫ hU₀.fromSpec = ι₀ ≫ π := hcomp_w.symm
    have hle_cong : ∀ {f g : W₀ ⟶ 𝒳} (hfg : f = g) (hf : ⊤ ≤ f ⁻¹ᵁ U₀),
        f.appLE U₀ ⊤ hf = g.appLE U₀ ⊤ (hfg ▸ hf) := by
      rintro f _ rfl _; rfl
    have hle_app : (Spec.map (D.adjoinMap.app (.op V₀)) ≫ hU₀.fromSpec).appLE U₀ ⊤
          (by rw [hfac]; exact hpre_top.ge) =
        (ι₀ ≫ π).appLE U₀ ⊤ hpre_top.ge := hle_cong hfac _
    rw [← hle_app]
    have h_le' : ⊤ ≤ Spec.map (D.adjoinMap.app (.op V₀)) ⁻¹ᵁ (hU₀.fromSpec ⁻¹ᵁ U₀) := by
      change ⊤ ≤ (Spec.map (D.adjoinMap.app (.op V₀)) ≫ hU₀.fromSpec) ⁻¹ᵁ U₀
      rw [hfac]
      exact hpre_top.ge
    have hsplit : (Spec.map (D.adjoinMap.app (.op V₀)) ≫ hU₀.fromSpec).appLE U₀ ⊤
          (by rw [hfac]; exact hpre_top.ge) =
        hU₀.fromSpec.app U₀ ≫
          (Spec.map (D.adjoinMap.app (.op V₀))).app (hU₀.fromSpec ⁻¹ᵁ U₀) ≫
          W₀.presheaf.map (homOfLE h_le').op := by
      dsimp only [W₀]
      simp [Scheme.Hom.appLE]; rfl
    rw [hsplit]
    erw [hU₀.fromSpec_app_self]
    have hnat := (Spec.map (D.adjoinMap.app (.op V₀))).naturality
      (eqToHom hU₀.fromSpec_preimage_self).op
    have htop_res : W₀.presheaf.map ((Opens.map (Spec.map (D.adjoinMap.app (.op V₀))).base).map
        (eqToHom hU₀.fromSpec_preimage_self)).op ≫
        W₀.presheaf.map (homOfLE h_le').op = 𝟙 _ := by
      erw [← Functor.map_comp]
      have h_op_id : ((Opens.map (Spec.map (D.adjoinMap.app (.op V₀))).base).map
          (eqToHom hU₀.fromSpec_preimage_self)).op ≫ (homOfLE h_le').op =
          𝟙 (op ⊤) := Subsingleton.elim _ _
      erw [h_op_id]
      exact W₀.presheaf.map_id _
    change ((Scheme.ΓSpecIso Γ(𝒳, U₀)).inv ≫
        (Spec.map (D.adjoinMap.app (.op V₀))).appTop) r =
      ((Scheme.ΓSpecIso Γ(𝒳, U₀)).inv ≫
        (Spec Γ(𝒳, U₀)).presheaf.map (eqToHom hU₀.fromSpec_preimage_self).op ≫
        (Spec.map (D.adjoinMap.app (.op V₀))).app (hU₀.fromSpec ⁻¹ᵁ U₀) ≫
        W₀.presheaf.map (homOfLE h_le').op) r
    congr 1
  have ht₀_eq : (ι₀ ≫ π).appLE U₀ ⊤ hpre_top.ge b.1 * t₀ =
      (ι₀ ≫ π).appLE U₀ ⊤ hpre_top.ge a := by
    rw [← happ_eq b.1, ← happ_eq a]
    dsimp only [t₀]
    rw [← map_mul, hs₀_eq]
  have hgerm_t₀ := congrArg (W₀.germToFunctionField ⊤) ht₀_eq
  rw [map_mul] at hgerm_t₀
  have hff_r : ∀ r : Γ(𝒳, U₀),
      W₀.germToFunctionField ⊤ ((ι₀ ≫ π).appLE U₀ ⊤ hpre_top.ge r) =
        (ι₀ ≫ π).functionFieldMap (𝒳.germToFunctionField U₀ r) := fun r ↦ by
    have hg := ConcreteCategory.congr_hom
      ((ι₀ ≫ π).germToFunctionField_functionFieldMap U₀) r
    have hcomp_app : W₀.presheaf.map (homOfLE hpre_top.ge).op ≫ W₀.germToFunctionField ⊤ =
        W₀.germToFunctionField ((ι₀ ≫ π) ⁻¹ᵁ U₀) := by
      ext z
      exact TopCat.Presheaf.germ_res_apply W₀.presheaf _ _ _ z
    change (W₀.presheaf.map (homOfLE hpre_top.ge).op ≫ W₀.germToFunctionField ⊤)
        ((ι₀ ≫ π).app U₀ r) = _
    rw [hcomp_app]
    exact hg.symm
  rw [hff_r b.1, hff_r a] at hgerm_t₀
  have hb_ff_ne : (ι₀ ≫ π).functionFieldMap (𝒳.germToFunctionField U₀ b.1) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective Γ(𝒳, U₀) 𝒳.functionField)).mpr hb0)
  have ht₀_ff : W₀.germToFunctionField ⊤ t₀ =
      ι₀.functionFieldMap (π.functionFieldMap h) := by
    change h * 𝒳.germToFunctionField U₀ b.1 = 𝒳.germToFunctionField U₀ a at hab
    have hhab : (ι₀ ≫ π).functionFieldMap (𝒳.germToFunctionField U₀ b.1) *
          (ι₀ ≫ π).functionFieldMap h =
        (ι₀ ≫ π).functionFieldMap (𝒳.germToFunctionField U₀ a) := by
      rw [← map_mul, mul_comm, hab]
    have hmul_eq : (ι₀ ≫ π).functionFieldMap (𝒳.germToFunctionField U₀ b.1) *
          W₀.germToFunctionField ⊤ t₀ =
        (ι₀ ≫ π).functionFieldMap (𝒳.germToFunctionField U₀ b.1) *
          (ι₀ ≫ π).functionFieldMap h := hgerm_t₀.trans hhab.symm
    rw [mul_left_cancel₀ hb_ff_ne hmul_eq, Scheme.Hom.functionFieldMap_comp]
    rfl
  let _ : IsIso (ι₀.stalkMap w) := inferInstance
  let t' : 𝒳'.presheaf.stalk η' :=
    (𝒳'.presheaf.stalkCongr (Inseparable.of_eq hw)).hom
      ((asIso (ι₀.stalkMap w)).inv (W₀.presheaf.germ ⊤ w trivial t₀))
  refine ⟨t', ?_⟩
  apply ι₀.functionFieldMap.hom.injective
  rw [← ht₀_ff]
  have hstalk_compat : ι₀.functionFieldMap
        (algebraMap (𝒳'.presheaf.stalk η') 𝒳'.functionField t') =
      algebraMap (W₀.presheaf.stalk w) W₀.functionField (W₀.presheaf.germ ⊤ w trivial t₀) := by
    have hc : ∀ (a b : 𝒳') (h1 : a = b) (z : 𝒳'.presheaf.stalk a),
        (𝒳'.presheaf.stalkCongr (Inseparable.of_eq h1.symm)).hom
          ((𝒳'.presheaf.stalkCongr (Inseparable.of_eq h1)).hom z) = z := by
      rintro a _ rfl z; simp
    have hstk_w : ι₀.stalkMap w
          ((𝒳'.presheaf.stalkCongr (Inseparable.of_eq hw.symm)).hom t') =
        W₀.presheaf.germ ⊤ w trivial t₀ := by
      dsimp only [t']
      rw [hc _ _ hw _]
      change (asIso (ι₀.stalkMap w)).hom ((asIso (ι₀.stalkMap w)).inv _) = _
      rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
    have hgen : ι₀ (genericPoint W₀) = genericPoint 𝒳' := ι₀.genericPoint_eq_of_isDominant
    have hff : 𝒳'.presheaf.stalkSpecializes (specializes_of_eq hgen) ≫
          ι₀.stalkMap (genericPoint W₀) = ι₀.functionFieldMap := by
      rw [Scheme.Hom.eq_functionFieldMap_iff, Spec.map_comp_assoc,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
    have hnat_spec : 𝒳'.presheaf.stalkSpecializes (genericPoint_specializes (ι₀ w)) ≫
          ι₀.functionFieldMap =
        ι₀.stalkMap w ≫ W₀.presheaf.stalkSpecializes (genericPoint_specializes w) := by
      rw [← hff, ← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp]
      exact ι₀.stalkSpecializes_stalkMap _ _ (genericPoint_specializes w)
    have heq_t : 𝒳'.presheaf.stalkSpecializes (genericPoint_specializes (ι₀ w))
          ((𝒳'.presheaf.stalkCongr (Inseparable.of_eq hw.symm)).hom t') =
        algebraMap (𝒳'.presheaf.stalk η') 𝒳'.functionField t' := by
      have h0 : ∀ {a b : 𝒳'} (hab : b = a) (x : 𝒳'.presheaf.stalk a),
          𝒳'.presheaf.stalkSpecializes (genericPoint_specializes b)
            ((𝒳'.presheaf.stalkCongr (Inseparable.of_eq hab.symm)).hom x) =
          algebraMap (𝒳'.presheaf.stalk a) 𝒳'.functionField x := by
        rintro a _ rfl x; simp; rfl
      exact h0 hw t'
    calc ι₀.functionFieldMap (algebraMap (𝒳'.presheaf.stalk η') 𝒳'.functionField t')
        = (𝒳'.presheaf.stalkSpecializes (genericPoint_specializes (ι₀ w)) ≫
            ι₀.functionFieldMap)
            ((𝒳'.presheaf.stalkCongr (Inseparable.of_eq hw.symm)).hom t') := by
          rw [ConcreteCategory.comp_apply, heq_t]
      _ = (ι₀.stalkMap w ≫ W₀.presheaf.stalkSpecializes (genericPoint_specializes w))
            ((𝒳'.presheaf.stalkCongr (Inseparable.of_eq hw.symm)).hom t') := by
          rw [hnat_spec]
      _ = algebraMap (W₀.presheaf.stalk w) W₀.functionField (W₀.presheaf.germ ⊤ w trivial t₀) := by
          rw [ConcreteCategory.comp_apply, hstk_w]; rfl
  rw [hstalk_compat, Scheme.algebraMap_germ_eq_germToFunctionField (X := W₀) trivial t₀]


/-- Glues local integral adjoins on an affine open cover of `𝒳` into a finite cover
`π : 𝒳' ⟶ 𝒳` isomorphic over `j : X ↪ 𝒳` and containing `h` in stalks over `U 0`. -/
public theorem exists_adjoin_glued_cover {X 𝒳 : Scheme.{u}} [IsRegular X]
    [IsIntegral 𝒳] (j : X ⟶ 𝒳) [IsOpenImmersion j]
    {r : ℕ} (U : Fin (r + 1) → 𝒳.Opens)
    (hU_aff : ∀ i, IsAffineOpen (U i))
    (hU_ne : ∀ i, Nonempty (U i))
    (hU_cov : ⨆ i, U i = ⊤)
    (h_loc : Fin (r + 1) → 𝒳.functionField)
    (hh_int : ∀ i, let _ := hU_ne i; _root_.IsIntegral Γ(𝒳, U i) (h_loc i))
    (h_compat : ∀ (i k : Fin (r + 1)) (y : 𝒳), y ∈ U i → y ∈ U k →
      ∃ u : (𝒳.presheaf.stalk y)ˣ,
        h_loc i = algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField u.1 * h_loc k)
    {h : 𝒳.functionField} (hh0 : h_loc 0 = h) {η : 𝒳} (hη0 : η ∈ U 0) :
    ∃ (𝒳' : Scheme.{u}) (_ : IsIntegral 𝒳') (π : 𝒳' ⟶ 𝒳),
      IsFinite π ∧ IsIso (pullback.snd π j) ∧
      ∀ [IsDominant π] {η' : 𝒳'}, π η' = η →
        (π.functionFieldMap.hom h) ∈
          Set.range (algebraMap (𝒳'.presheaf.stalk η') 𝒳'.functionField) := by
  let D : AdjoinSetup 𝒳 :=
    { r := r
      U := U
      hU_aff := hU_aff
      hU_ne := hU_ne
      hU_cov := hU_cov
      h_loc := h_loc
      hh_int := hh_int
      h_compat := h_compat }
  let G := Scheme.AffineZariskiSite.relativeGluingData D.coequifibered_adjoinMap
  have _ : IsIntegral G.glued := isIntegral_adjoinGlued D
  refine ⟨G.glued, ‹_›, G.toBase, isFinite_adjoinToBase D,
    isIso_pullbackSnd_adjoinToBase D j, fun {hdom} {η'} hη' ↦ ?_⟩
  exact adjoinGlued_stalk_mem_of_mem_U0 D hh0 hη0 G.toBase rfl hη'

end RelativeGluing

end AlgebraicGeometry.CurveBranchCover
