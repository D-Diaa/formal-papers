module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.CoherentMumford
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.FlatEuler
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValLength
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperInvariant
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Linear
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ProjOkaCoherence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.FlasqueLeray
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Flat
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Class
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.RingTheory.Flat.Pi

/-!
# Valuation Euler Characteristics

Over a nonarchimedean normed ultrametric field `K` with valuation ring `R = K°` and a projective
flat scheme `𝒳` over `Spec R`, defines `valChi K 𝒳 𝒢`, the torsion-coherent valuation Euler
characteristic of any `R`-torsion coherent `𝒪_𝒳`-module `𝒢`, proving short-exact additivity
(`valChi_add_of_shortExact`) and the multiplicative twist formula
`valChi(ℒ / r ℒ) = (-Real.log ‖(r : K)‖) · χ_K(j^* ℒ)` (`valChi_quotient_smul`). -/

public section

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex Opposite TopologicalSpace
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open scoped BigOperators ZeroObject

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

namespace AlgebraicGeometry.ValEuler

/-! ### Section 1 — Base Torsion and Čech Valuation Euler Characteristic -/

section BaseTorsion

/-- A sheaf of modules `𝒢` on an `R`-scheme `𝒳` is uniformly `R`-torsion if some nonzero
element `r : R` annihilates `𝒢` via `globalSectionsSmul`. -/
@[expose]
def IsBaseTorsion (R : Type u) [CommRing R] (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of R))]
    (𝒢 : 𝒳.Modules) : Prop :=
  ∃ r : R, r ≠ 0 ∧
    𝒢.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r) = 0

lemma isBaseTorsion_of_isZero {R : Type u} [CommRing R] [Nontrivial R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {𝒢 : 𝒳.Modules} (h𝒢 : IsZero 𝒢) :
    IsBaseTorsion R 𝒳 𝒢 :=
  ⟨1, one_ne_zero, h𝒢.eq_of_src _ _⟩

lemma isBaseTorsion_of_iso {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {𝒢₁ 𝒢₂ : 𝒳.Modules} (e : 𝒢₁ ≅ 𝒢₂)
    (h : IsBaseTorsion R 𝒳 𝒢₁) : IsBaseTorsion R 𝒳 𝒢₂ := by
  obtain ⟨r, hr0, hr⟩ := h
  refine ⟨r, hr0, ?_⟩
  rw [← Iso.inv_hom_id_assoc e
    (𝒢₂.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r))]
  rw [← Scheme.Modules.globalSectionsSmul_naturality e.hom, hr]
  simp

lemma isBaseTorsion_of_mono {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {𝒢₁ 𝒢₂ : 𝒳.Modules} (f : 𝒢₁ ⟶ 𝒢₂) [Mono f]
    (h : IsBaseTorsion R 𝒳 𝒢₂) : IsBaseTorsion R 𝒳 𝒢₁ := by
  obtain ⟨r, hr0, hr⟩ := h
  refine ⟨r, hr0, (cancel_mono f).mp ?_⟩
  rw [Scheme.Modules.globalSectionsSmul_naturality f, hr, Limits.comp_zero, Limits.zero_comp]

lemma isBaseTorsion_of_epi {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {𝒢₁ 𝒢₂ : 𝒳.Modules} (g : 𝒢₁ ⟶ 𝒢₂) [Epi g]
    (h : IsBaseTorsion R 𝒳 𝒢₁) : IsBaseTorsion R 𝒳 𝒢₂ := by
  obtain ⟨r, hr0, hr⟩ := h
  refine ⟨r, hr0, (cancel_epi g).mp ?_⟩
  rw [← Scheme.Modules.globalSectionsSmul_naturality g, hr, Limits.zero_comp, Limits.comp_zero]

lemma globalSectionsSmul_tensor_eq_whiskerLeft {𝒳 : Scheme.{u}} (ℳ 𝒢 : 𝒳.Modules)
    (s : Γ(𝒳, ⊤)) :
    (ℳ ⊗ 𝒢).globalSectionsSmul s = ℳ ◁ 𝒢.globalSectionsSmul s := by
  let F := _root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf 𝒳.sheaf)
  refine TauCeti.SheafOfModules.tensor_hom_ext (R := 𝒳.sheaf) ?_
  erw [← Functor.LaxMonoidal.μ_natural_right F]
  ext1 U
  refine ModuleCat.MonoidalCategory.tensor_ext fun m g ↦ ?_
  let sU : ↑((TauCeti.SheafOfModules.ringCatSheaf 𝒳.sheaf).obj.obj U) :=
    𝒳.presheaf.map U.unop.leTop.op s
  let sU' : ↑(𝒳.sheaf.obj.obj U) := sU
  let μU := (Functor.LaxMonoidal.μ F ℳ 𝒢).app U
  let tmg : ↑((F.obj ℳ ⊗ F.obj 𝒢).obj U) := m ⊗ₜ g
  have hl : ((((ℳ ⊗ 𝒢).globalSectionsSmul s).app U.unop).hom (μU.hom (m ⊗ₜ g))) =
      μU.hom (m ⊗ₜ (sU • g)) := by
    rw [Scheme.Modules.globalSectionsSmul_app]
    change sU • μU.hom tmg = μU.hom (m ⊗ₜ (sU • g))
    have h1 : sU • μU.hom tmg = μU.hom (sU • tmg) :=
      (μU.hom.map_smul sU tmg).symm
    have h2 : sU • tmg = m ⊗ₜ (sU • g) := by
      change sU' • (m ⊗ₜ[↑(𝒳.sheaf.obj.obj U)] g) =
        m ⊗ₜ[↑(𝒳.sheaf.obj.obj U)] (sU' • g)
      exact TensorProduct.smul_tmul sU' m g
    exact h1.trans (congrArg μU.hom h2)
  have hr : μU.hom (((F.obj ℳ ◁ F.map (𝒢.globalSectionsSmul s)).app U).hom (m ⊗ₜ g)) =
      μU.hom (m ⊗ₜ (sU • g)) := by
    have hact : ((𝒢.globalSectionsSmul s).app U.unop).hom g = sU • g := by
      rw [Scheme.Modules.globalSectionsSmul_app]
      rfl
    exact congrArg μU.hom (congrArg (m ⊗ₜ ·) hact)
  exact hl.trans hr.symm

lemma isBaseTorsion_tensor {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] (ℳ : 𝒳.Modules) {𝒢 : 𝒳.Modules}
    (h : IsBaseTorsion R 𝒳 𝒢) : IsBaseTorsion R 𝒳 (ℳ ⊗ 𝒢) := by
  let _ : MonoidalPreadditive 𝒳.Modules := TauCeti.SheafOfModules.monoidalPreadditive 𝒳.sheaf
  obtain ⟨r, hr0, hr⟩ := h
  refine ⟨r, hr0, ?_⟩
  rw [globalSectionsSmul_tensor_eq_whiskerLeft, hr]
  simp

lemma isBaseTorsion_tensor_invertible {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] (L : InvertibleSheaf 𝒳) {𝒢 : 𝒳.Modules}
    (h : IsBaseTorsion R 𝒳 𝒢) : IsBaseTorsion R 𝒳 (L.obj ⊗ 𝒢) :=
  isBaseTorsion_tensor L.obj h

lemma isBaseTorsion_cohomology {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {𝒢 : 𝒳.Modules} (h : IsBaseTorsion R 𝒳 𝒢) (q : ℕ) :
    ValLength.IsTorsion R (Cohomology 𝒢 q) := by
  obtain ⟨r, hr0, hr⟩ := h
  rw [ValLength.isTorsion_iff]
  refine ⟨r, hr0, fun x ↦ ?_⟩
  have hbase : r • x =
      ((Scheme.Modules.cohomologyFunctor 𝒳 q).map
        (𝒢.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r))) x := by
    rw [Scheme.Modules.cohomologyFunctor_map]
    exact (Scheme.Modules.base_smul_cohomology R 𝒳 𝒢 q r x).trans
      (Scheme.Modules.cohomologyMap_globalSectionsSmul_apply 𝒢 q _ x).symm
  rw [hbase, hr, Functor.map_zero]
  rfl

private instance instAdditiveSectionsBasePresheaf {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] :
    (Scheme.Modules.sectionsBasePresheafFunctor (X := 𝒳) R).Additive where
  map_add := by
    intro M N f g
    ext W x
    rfl

lemma isBaseTorsion_sections {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {𝒢 : 𝒳.Modules} (h : IsBaseTorsion R 𝒳 𝒢)
    (W : 𝒳.Opens) :
    ValLength.IsTorsion R
      (((Scheme.Modules.sectionsBasePresheafFunctor R).obj 𝒢).obj (op W)) := by
  obtain ⟨r, hr0, hr⟩ := h
  rw [ValLength.isTorsion_iff]
  refine ⟨r, hr0, fun m ↦ ?_⟩
  have h1 : r • m = (((Scheme.Modules.sectionsBasePresheafFunctor R).map
      (𝒢.globalSectionsSmul
        (Scheme.Modules.baseRingToGlobalSections R 𝒳 r))).app (op W)).hom m := by
    rw [Scheme.Modules.sectionsBasePresheafFunctor_map_globalSectionsSmul]
    rfl
  rw [h1, hr, Functor.map_zero]
  rfl

lemma isBaseTorsion_of_shortExact {R : Type u} [CommRing R] [IsDomain R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {S : ShortComplex 𝒳.Modules} (hS : S.ShortExact)
    (h₁ : IsBaseTorsion R 𝒳 S.X₁) (h₃ : IsBaseTorsion R 𝒳 S.X₃) :
    IsBaseTorsion R 𝒳 S.X₂ := by
  have _ := hS.mono_f
  obtain ⟨r₁, hr₁0, hr₁⟩ := h₁
  obtain ⟨r₃, hr₃0, hr₃⟩ := h₃
  refine ⟨r₁ * r₃, mul_ne_zero hr₁0 hr₃0, ?_⟩
  let μ (M : 𝒳.Modules) (r : R) : M ⟶ M :=
    M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r)
  have hmul : μ S.X₂ (r₁ * r₃) = μ S.X₂ r₃ ≫ μ S.X₂ r₁ := by
    dsimp [μ]
    rw [map_mul, Scheme.Modules.globalSectionsSmul_mul]
  have hcomp_g : μ S.X₂ r₃ ≫ S.g = 0 := by
    rw [Scheme.Modules.globalSectionsSmul_naturality S.g, hr₃, Limits.comp_zero]
  obtain ⟨h, hh⟩ := hS.exact.lift' (μ S.X₂ r₃) hcomp_g
  change μ S.X₂ (r₁ * r₃) = 0
  rw [hmul, ← hh, Category.assoc, ← Scheme.Modules.globalSectionsSmul_naturality S.f, hr₁,
    Limits.zero_comp, Limits.comp_zero]

end BaseTorsion

section ValChi

/-- Number of open charts in the chosen finite affine cover of a compact scheme `𝒳`. -/
noncomputable def cechCoverCount (𝒳 : Scheme.{u}) [CompactSpace 𝒳] : ℕ :=
  have _ : Fintype 𝒳.affineCover.finiteSubcover.I₀ :=
    Fintype.ofFinite 𝒳.affineCover.finiteSubcover.I₀
  Fintype.card 𝒳.affineCover.finiteSubcover.I₀

private noncomputable def cechComplex (R : Type u) [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {ι : Type u} [LinearOrder ι] (U : ι → 𝒳.Opens)
    (𝒢 : 𝒳.Modules) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  ((strictMonoCechComplexFunctor U).obj
    ((Scheme.Modules.sectionsBasePresheafFunctor R).obj 𝒢)).extend ComplexShape.embeddingUpNat

private lemma isStrictlyGE_cechComplex (R : Type u) [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {ι : Type u} [LinearOrder ι] (U : ι → 𝒳.Opens)
    (𝒢 : 𝒳.Modules) :
    (cechComplex R U 𝒢).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat i fun n hn ↦ by
    have : (n : ℤ) = i := hn.symm ▸ rfl
    omega

private lemma isStrictlyLE_cechComplex (R : Type u) [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → 𝒳.Opens)
    {m : ℕ} (hm : Nat.card ι ≤ m) (𝒢 : 𝒳.Modules) :
    (cechComplex R U 𝒢).IsStrictlyLE (m : ℤ) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  by_cases hex : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := hex
    have hn' : Nat.card ι ≤ n := by
      have : (n : ℤ) = i := hn.symm ▸ rfl
      omega
    have hz := isZero_strictMonoCechComplexFunctor_obj_X U hn'
      ((Scheme.Modules.sectionsBasePresheafFunctor R).obj 𝒢)
    exact hz.of_iso (HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat hn)
  · exact HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat i (by simpa using hex)

private noncomputable def cohomologyCechComplexEquiv (R : Type u) [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → 𝒳.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (𝒢 : 𝒳.Modules) [𝒢.IsQuasicoherent] (q : ℕ) :
    Cohomology 𝒢 q ≃ₗ[R] (cechComplex R U 𝒢).homology (q : ℤ) :=
  let P := (Scheme.Modules.sectionsBasePresheafFunctor R).obj 𝒢
  let C_sm := (strictMonoCechComplexFunctor U).obj P
  let e1 := Scheme.Modules.homologyCechComplexLinearEquiv (S := CommRingCat.of R)
    U hU hcover 𝒢 q
  let e2 := ((strictMonoCechComplexHomotopyEquiv U P).toHomologyIso q).toLinearEquiv
  let e3 := (C_sm.extendHomologyIso ComplexShape.embeddingUpNat
    (rfl : ComplexShape.embeddingUpNat.f q = (q : ℤ))).symm.toLinearEquiv
  e1.symm ≪≫ₗ e2 ≪≫ₗ e3

private lemma cechComplex_homology_isCoherent {K : Type u} [NormedField K] [IsUltrametricDist K]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → 𝒳.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (𝒢 : 𝒳.Modules) [𝒢.IsQuasicoherent]
    (hcoh : ∀ q : ℕ, Module.IsCoherent (NormedField.valuationSubring K) (Cohomology 𝒢 q))
    (i : ℤ) :
    Module.IsCoherent (NormedField.valuationSubring K)
      ((cechComplex (NormedField.valuationSubring K) U 𝒢).homology i) := by
  let R := NormedField.valuationSubring K
  have _ : TauCeti.IsCoherentRing R := isCoherentRing_of_valuationRing R
  by_cases hex : ∃ q : ℕ, ComplexShape.embeddingUpNat.f q = i
  · obtain ⟨q, hq⟩ := hex
    have hq' : (q : ℤ) = i := hq
    subst hq'
    have _ := hcoh q
    exact Module.IsCoherent.of_equiv
      (cohomologyCechComplexEquiv (NormedField.valuationSubring K) U hU hcover 𝒢 q)
  · have hz : IsZero ((cechComplex R U 𝒢).homology i) :=
      (HomologicalComplex.extend_exactAt _ ComplexShape.embeddingUpNat i
        (by simpa using hex)).isZero_homology
    have _ := ModuleCat.subsingleton_of_isZero hz
    exact Module.IsCoherent.of_subsingleton _ _

private lemma cechComplex_homology_isTorsion (R : Type u) [CommRing R] [Nontrivial R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] {ι : Type u} [Finite ι] [LinearOrder ι]
    (U : ι → 𝒳.Opens) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) (𝒢 : 𝒳.Modules) [𝒢.IsQuasicoherent]
    (ht : IsBaseTorsion R 𝒳 𝒢) (i : ℤ) :
    ValLength.IsTorsion R ((cechComplex R U 𝒢).homology i) := by
  by_cases hex : ∃ q : ℕ, ComplexShape.embeddingUpNat.f q = i
  · obtain ⟨q, hq⟩ := hex
    have hq' : (q : ℤ) = i := hq
    subst hq'
    exact ValLength.isTorsion_of_linearEquiv (cohomologyCechComplexEquiv R U hU hcover 𝒢 q)
      (isBaseTorsion_cohomology ht q)
  · have hz : IsZero ((cechComplex R U 𝒢).homology i) :=
      (HomologicalComplex.extend_exactAt _ ComplexShape.embeddingUpNat i
        (by simpa using hex)).isZero_homology
    have _ := ModuleCat.subsingleton_of_isZero hz
    exact ValLength.isTorsion_subsingleton

/-- The **torsion-coherent valuation Euler characteristic** of an `R`-torsion coherent
`𝒪_𝒳`-module `𝒢` on a proper separated scheme `𝒳` over `Spec K°`:
`valChi K 𝒳 𝒢 = ∑ q = 0}^{n₀} (-1)^q · valLength K (H^q(𝒳, 𝒢))`. -/
noncomputable def valChi (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [CompactSpace 𝒳]
    (𝒢 : 𝒳.Modules)
    (hcoh : ∀ q : ℕ, Module.IsCoherent (NormedField.valuationSubring K) (Cohomology 𝒢 q))
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢) : ℝ :=
  let R := NormedField.valuationSubring K
  let _ : TauCeti.IsCoherentRing R := isCoherentRing_of_valuationRing R
  ∑ q ∈ Finset.range (cechCoverCount 𝒳 + 1),
    (-1 : ℝ) ^ q *
      ValLength.valLength K (Cohomology 𝒢 q) (hcoh q).toFinitePresentation
        (isBaseTorsion_cohomology ht q)

private lemma valChi_eq_valEulerChar_cechComplex (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [CompactSpace 𝒳] [IsSeparated (terminal.from 𝒳)]
    {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → 𝒳.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    {m : ℕ} (hm : Nat.card ι ≤ m) (hm₀ : cechCoverCount 𝒳 ≤ m)
    (𝒢 : 𝒳.Modules) [𝒢.IsQuasicoherent]
    (hcoh : ∀ q : ℕ, Module.IsCoherent (NormedField.valuationSubring K) (Cohomology 𝒢 q))
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢) :
    let R := NormedField.valuationSubring K
    let _ : TauCeti.IsCoherentRing R := isCoherentRing_of_valuationRing R
    valChi K 𝒳 𝒢 hcoh ht =
      ValLength.valEulerChar K 0 (m : ℤ) (cechComplex R U 𝒢)
        (fun i ↦ (cechComplex_homology_isCoherent U hU hcover 𝒢 hcoh i).toFinitePresentation)
        (cechComplex_homology_isTorsion R U hU hcover 𝒢 ht) := by
  let R := NormedField.valuationSubring K
  let _ : TauCeti.IsCoherentRing R := isCoherentRing_of_valuationRing R
  let hfp := fun i ↦
    (cechComplex_homology_isCoherent U hU hcover 𝒢 hcoh i).toFinitePresentation
  let htC := cechComplex_homology_isTorsion R U hU hcover 𝒢 ht
  have hIcc : Finset.Icc (0 : ℤ) (m : ℤ) = (Finset.range (m + 1)).map Nat.castEmbedding := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨hi0, him⟩; exact ⟨i.toNat, by omega, by omega⟩
    · rintro ⟨q, hq, rfl⟩; omega
  have hval_sum : ∀ a b : ℕ, (∀ q, a < q → Subsingleton (Cohomology 𝒢 q)) → a ≤ b →
      (∑ q ∈ Finset.range (a + 1), (-1 : ℝ) ^ q *
        ValLength.valLength K (Cohomology 𝒢 q) (hcoh q).toFinitePresentation
          (isBaseTorsion_cohomology ht q)) =
      ∑ q ∈ Finset.range (b + 1), (-1 : ℝ) ^ q *
        ValLength.valLength K (Cohomology 𝒢 q) (hcoh q).toFinitePresentation
          (isBaseTorsion_cohomology ht q) := by
    intro a b ha hab
    induction hab with
    | refl => rfl
    | @step b hle ih =>
      rw [Nat.succ_eq_add_one]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [← ih]
      have _ := ha (b + 1) (Nat.lt_succ_of_le hle)
      have hlen0 : ValLength.valLength K (Cohomology 𝒢 (b + 1))
          (hcoh (b + 1)).toFinitePresentation (isBaseTorsion_cohomology ht (b + 1)) = 0 := by
        rw [ValLength.valLength_eq_of_linearEquiv K (LinearEquiv.refl R _)
          (hcoh (b + 1)).toFinitePresentation (Module.FinitePresentation.of_subsingleton _)
          (isBaseTorsion_cohomology ht (b + 1)) ValLength.isTorsion_subsingleton,
          ValLength.valLength_subsingleton]
      rw [hlen0, mul_zero, add_zero]
  have hvan_0 : ∀ q : ℕ, cechCoverCount 𝒳 < q → Subsingleton (Cohomology 𝒢 q) := by
    let 𝒰₀ := 𝒳.affineCover.finiteSubcover
    let _ : Fintype 𝒰₀.I₀ := Fintype.ofFinite 𝒰₀.I₀
    let ι₀ := ULift.{u} (Fin (cechCoverCount 𝒳))
    let _ : LinearOrder ι₀ := LinearOrder.lift' ULift.down ULift.down_injective
    let eIdx₀ : ι₀ ≃ 𝒰₀.I₀ := Equiv.ulift.trans (Fintype.equivFin 𝒰₀.I₀).symm
    let U₀ : ι₀ → 𝒳.Opens := fun i ↦ (𝒰₀.f (eIdx₀ i)).opensRange
    have hU₀ : ∀ s : Finset ι₀, s.Nonempty → IsAffineOpen (s.inf U₀) := fun s hs ↦
      IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰₀.f (eIdx₀ i))
    have hcov₀ : ⨆ i, U₀ i = ⊤ := by
      rw [← 𝒰₀.iSup_opensRange]
      exact eIdx₀.surjective.iSup_comp fun j ↦ (𝒰₀.f j).opensRange
    have hcard₀ : Nat.card ι₀ ≤ cechCoverCount 𝒳 := by simp [ι₀]
    intro q hq
    have _ : (cechComplex R U₀ 𝒢).IsStrictlyLE (cechCoverCount 𝒳 : ℤ) :=
      isStrictlyLE_cechComplex R U₀ hcard₀ 𝒢
    have hzX : IsZero ((cechComplex R U₀ 𝒢).X (q : ℤ)) :=
      (cechComplex R U₀ 𝒢).isZero_of_isStrictlyLE
        (cechCoverCount 𝒳 : ℤ) (q : ℤ) (by omega)
    have hzH : IsZero ((cechComplex R U₀ 𝒢).homology (q : ℤ)) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _ hzX
    have _ := ModuleCat.subsingleton_of_isZero hzH
    exact (cohomologyCechComplexEquiv R U₀ hU₀ hcov₀ 𝒢 q).toEquiv.subsingleton_congr.mpr
      inferInstance
  have hsum_eq := hval_sum (cechCoverCount 𝒳) m hvan_0 hm₀
  dsimp only [R]
  rw [ValLength.valEulerChar_def, hIcc, Finset.sum_map, valChi, hsum_eq]
  have hsign : ∀ q' : ℕ, (((q' : ℤ).negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ q' := fun q' ↦ by
    induction q' with
    | zero => simp
    | succ q' ih =>
      rw [Nat.cast_succ, Int.negOnePow_add, Units.val_mul, Int.cast_mul, ih]
      simp [pow_succ, mul_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Nat.castEmbedding_apply, hsign q,
    ValLength.valLength_eq_of_linearEquiv K (cohomologyCechComplexEquiv R U hU hcover 𝒢 q)
      (hcoh q).toFinitePresentation (hfp (q : ℤ)) (isBaseTorsion_cohomology ht q) (htC (q : ℤ))]

lemma valChi_congr_iso (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [CompactSpace 𝒳]
    {𝒢₁ 𝒢₂ : 𝒳.Modules} (e : 𝒢₁ ≅ 𝒢₂)
    (hcoh₁ : ∀ q : ℕ,
      Module.IsCoherent (NormedField.valuationSubring K) (Cohomology 𝒢₁ q))
    (ht₁ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢₁)
    (hcoh₂ : ∀ q : ℕ,
      Module.IsCoherent (NormedField.valuationSubring K) (Cohomology 𝒢₂ q))
    (ht₂ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢₂) :
    valChi K 𝒳 𝒢₁ hcoh₁ ht₁ = valChi K 𝒳 𝒢₂ hcoh₂ ht₂ := by
  let R := NormedField.valuationSubring K
  let _ : TauCeti.IsCoherentRing R := isCoherentRing_of_valuationRing R
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  exact ValLength.valLength_eq_of_linearEquiv K
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso R e q)
    (hcoh₁ q).toFinitePresentation (hcoh₂ q).toFinitePresentation
    (isBaseTorsion_cohomology ht₁ q) (isBaseTorsion_cohomology ht₂ q)

@[simp]
lemma valChi_isZero (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [CompactSpace 𝒳]
    {𝒢 : 𝒳.Modules} (hz : IsZero 𝒢)
    (hcoh : ∀ q : ℕ, Module.IsCoherent (NormedField.valuationSubring K) (Cohomology 𝒢 q))
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢) :
    valChi K 𝒳 𝒢 hcoh ht = 0 := by
  let R := NormedField.valuationSubring K
  let _ : TauCeti.IsCoherentRing R := isCoherentRing_of_valuationRing R
  rw [valChi, Finset.sum_eq_zero]
  intro q _
  have hzH : IsZero ((cohomologyFunctor 𝒳 q).obj 𝒢) :=
    (cohomologyFunctor 𝒳 q).map_isZero hz
  have _ : Subsingleton (Cohomology 𝒢 q) := AddCommGrpCat.subsingleton_of_isZero hzH
  rw [ValLength.valLength_eq_of_linearEquiv K (LinearEquiv.refl R _)
      (hcoh q).toFinitePresentation (Module.FinitePresentation.of_subsingleton _)
      (isBaseTorsion_cohomology ht q) ValLength.isTorsion_subsingleton,
    ValLength.valLength_subsingleton, mul_zero]

private lemma shortExact_sections_of_isAffineOpen (R : Type u) [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {W : 𝒳.Opens} (hW : IsAffineOpen W)
    {S : ShortComplex 𝒳.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] :
    (S.map ((Scheme.Modules.sectionsBasePresheafFunctor R) ⋙
      (evaluation 𝒳.Opensᵒᵖ (ModuleCat.{u} R)).obj (op W))).ShortExact := by
  have _ : Epi S.g := hS.epi_g
  let E := Scheme.Modules.toSheaf 𝒳 ⋙ sheafToPresheaf (Opens.grothendieckTopology 𝒳)
      AddCommGrpCat.{u} ⋙ (evaluation 𝒳.Opensᵒᵖ AddCommGrpCat.{u}).obj (op W)
  have _ : PreservesFiniteLimits E := inferInstance
  have hEx := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp inferInstance S hS
  have hMonoF : Function.Injective (S.f.app W) :=
    (AddCommGrpCat.mono_iff_injective (E.map S.f)).mp hEx.2
  have hEpiG : Function.Surjective (S.g.app W) :=
    Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen S.g W hW
  have hExact : ∀ x : Γ(S.X₂, W),
      S.g.app W x = 0 → ∃ y : Γ(S.X₁, W), S.f.app W y = x := by
    intro x hx
    exact ((ShortComplex.ab_exact_iff _).mp hEx.1) x hx
  let T := S.map ((Scheme.Modules.sectionsBasePresheafFunctor R) ⋙
    (evaluation 𝒳.Opensᵒᵖ (ModuleCat.{u} R)).obj (op W))
  have _ : Mono T.f := (ModuleCat.mono_iff_injective T.f).mpr fun x₁ x₂ h ↦ by
    change S.f.app W x₁ = S.f.app W x₂ at h
    exact hMonoF h
  have _ : Epi T.g := (ModuleCat.epi_iff_surjective T.g).mpr fun y ↦ by
    obtain ⟨x, hx⟩ := hEpiG y
    exact ⟨x, hx⟩
  exact {
    exact := T.moduleCat_exact_iff.mpr fun x hx ↦ hExact x hx
  }

private noncomputable def valCechComplexFunctor (R : Type u) [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {ι : Type u} [LinearOrder ι] (U : ι → 𝒳.Opens) :
    𝒳.Modules ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  Scheme.Modules.sectionsBasePresheafFunctor R ⋙ strictMonoCechComplexFunctor U ⋙
    ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R)

private local instance instAdditiveStrictMonoCechComplexFunctor {R : Type u} [CommRing R]
    {𝒳 : Scheme.{u}} {ι : Type u} [LinearOrder ι] {U : ι → 𝒳.Opens} :
    (strictMonoCechComplexFunctor (C := 𝒳.Opens) (A := ModuleCat.{u} R) U).Additive where
  map_add {P Q α β} := by
    apply HomologicalComplex.hom_ext
    intro n
    apply strictMonoCechComplexFunctor_obj_X_hom_ext
    intro a
    simp [Preadditive.add_comp, Preadditive.comp_add, strictMonoCechComplexFunctor_map_f_π]

private local instance instAdditiveCechComplexFunctor {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {ι : Type u} [LinearOrder ι] {U : ι → 𝒳.Opens} :
    (valCechComplexFunctor R U).Additive where
  map_add {M N f g} := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = i
    · obtain ⟨n, hn⟩ := hi
      change (HomologicalComplex.extendMap ((strictMonoCechComplexFunctor U).map
          ((Scheme.Modules.sectionsBasePresheafFunctor R).map (f + g)))
          ComplexShape.embeddingUpNat).f i =
        (HomologicalComplex.extendMap ((strictMonoCechComplexFunctor U).map
          ((Scheme.Modules.sectionsBasePresheafFunctor R).map f))
          ComplexShape.embeddingUpNat).f i +
        (HomologicalComplex.extendMap ((strictMonoCechComplexFunctor U).map
          ((Scheme.Modules.sectionsBasePresheafFunctor R).map g))
          ComplexShape.embeddingUpNat).f i
      rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat hn,
        HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat hn,
        HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat hn,
        Functor.map_add, Functor.map_add, HomologicalComplex.add_f_apply,
        Preadditive.add_comp, Preadditive.comp_add]
    · change (HomologicalComplex.extendMap ((strictMonoCechComplexFunctor U).map
          ((Scheme.Modules.sectionsBasePresheafFunctor R).map (f + g)))
          ComplexShape.embeddingUpNat).f i =
        (HomologicalComplex.extendMap ((strictMonoCechComplexFunctor U).map
          ((Scheme.Modules.sectionsBasePresheafFunctor R).map f))
          ComplexShape.embeddingUpNat).f i +
        (HomologicalComplex.extendMap ((strictMonoCechComplexFunctor U).map
          ((Scheme.Modules.sectionsBasePresheafFunctor R).map g))
          ComplexShape.embeddingUpNat).f i
      rw [HomologicalComplex.extendMap_f_eq_zero _ ComplexShape.embeddingUpNat i
          (fun n hn ↦ hi ⟨n, hn⟩),
        HomologicalComplex.extendMap_f_eq_zero _ ComplexShape.embeddingUpNat i
          (fun n hn ↦ hi ⟨n, hn⟩),
        HomologicalComplex.extendMap_f_eq_zero _ ComplexShape.embeddingUpNat i
          (fun n hn ↦ hi ⟨n, hn⟩),
        add_zero]

private lemma shortExact_cechComplex (R : Type u) [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → 𝒳.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    {S : ShortComplex 𝒳.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] :
    (S.map (valCechComplexFunctor R U)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  by_cases hex : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := hex
    let F_sm := Scheme.Modules.sectionsBasePresheafFunctor R ⋙ strictMonoCechComplexFunctor U
    have _ : F_sm.Additive := inferInstance
    let eExt : (valCechComplexFunctor R U ⋙ HomologicalComplex.eval _ _ i) ≅
        (F_sm ⋙ HomologicalComplex.eval _ _ n) :=
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft F_sm (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso _ hn)
    have hsm : ((S.map F_sm).map (HomologicalComplex.eval _ _ n)).ShortExact := by
      let J := Discrete {a : Fin (n + 1) → ι // StrictMono a}
      let G : 𝒳.Modules ⥤ (J ⥤ ModuleCat.{u} R) :=
        Scheme.Modules.sectionsBasePresheafFunctor R ⋙
          (Functor.whiskeringLeft J 𝒳.Opensᵒᵖ (ModuleCat.{u} R)).obj
            (Discrete.functor fun a ↦ op (∏ᶜ fun j ↦ U (a.1 j)))
      have _ : G.Additive := inferInstance
      have hG : (S.map G).ShortExact := by
        refine ShortComplex.shortExact_of_forall_evaluation _ fun a ↦ ?_
        have hW : IsAffineOpen (∏ᶜ fun j ↦ U (a.as.1 j)) :=
          CompleteLattice.finite_product_of_forall_finset_inf
            (p := fun W ↦ IsAffineOpen W) U hU a.as.1
        exact shortExact_sections_of_isAffineOpen R hW hS
      have _ : Finite {a : Fin (n + 1) → ι // StrictMono a} := inferInstance
      have _ : HasExactLimitsOfShape J (ModuleCat.{u} R) := inferInstance
      have hlim := hG.map_of_exact (lim (J := J) (C := ModuleCat.{u} R))
      let eFun (M : 𝒳.Modules) :
          Discrete.functor
            (fun a : {a : Fin (n + 1) → ι // StrictMono a} ↦
              ((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj
                (op (∏ᶜ fun j ↦ U (a.1 j)))) ≅ G.obj M :=
        NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {a b} φ ↦ by
          cases a with
          | mk a₀ =>
            cases b with
            | mk b₀ =>
              have h : a₀ = b₀ := Discrete.eq_of_hom φ
              subst h
              simp [G]
      let cFan (M : 𝒳.Modules) : Cone (G.obj M) :=
        (Cone.postcompose (eFun M).hom).obj
          (Fan.mk (((strictMonoCechComplexFunctor U).obj
              ((Scheme.Modules.sectionsBasePresheafFunctor R).obj M)).X n)
            (strictMonoCechComplexπ U
              ((Scheme.Modules.sectionsBasePresheafFunctor R).obj M) (n := n)))
      let hcFan (M : 𝒳.Modules) : IsLimit (cFan M) :=
        (IsLimit.postcomposeHomEquiv (eFun M) _).symm
          (isLimitStrictMonoCechComplexFan U
            ((Scheme.Modules.sectionsBasePresheafFunctor R).obj M) n)
      let eLim : (F_sm ⋙ HomologicalComplex.eval _ _ n) ≅ (G ⋙ lim) := by
        refine NatIso.ofComponents (fun M ↦ ?_) (fun {M N} f ↦ ?_)
        · exact IsLimit.conePointUniqueUpToIso (hcFan M) (limit.isLimit (G.obj M))
        · apply limit.hom_ext
          intro a
          simp only [Category.assoc]
          erw [IsLimit.conePointUniqueUpToIso_hom_comp, limMap_π,
            IsLimit.conePointUniqueUpToIso_hom_comp_assoc]
          dsimp [cFan, eFun, F_sm, G]
          rw [Category.comp_id, Category.comp_id]
          exact strictMonoCechComplexFunctor_map_f_π U
            ((Scheme.Modules.sectionsBasePresheafFunctor R).map f) n a.as
      exact ShortComplex.shortExact_of_iso (S.mapNatIso eLim.symm) hlim
    exact ShortComplex.shortExact_of_iso (S.mapNatIso eExt.symm) hsm
  · have hz (M : 𝒳.Modules) : IsZero ((cechComplex R U M).X i) :=
      HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat i (by simpa using hex)
    let T := (S.map (valCechComplexFunctor R U)).map (HomologicalComplex.eval _ _ i)
    have _ : Subsingleton T.X₁ := ModuleCat.subsingleton_of_isZero (hz S.X₁)
    have _ : Subsingleton T.X₃ := ModuleCat.subsingleton_of_isZero (hz S.X₃)
    have _ : Mono T.f :=
      (ModuleCat.mono_iff_injective T.f).mpr (Function.injective_of_subsingleton _)
    have _ : Epi T.g :=
      (ModuleCat.epi_iff_surjective T.g).mpr (Function.surjective_to_subsingleton _)
    exact { exact := ShortComplex.exact_of_isZero_X₂ T (hz S.X₂) }

theorem valChi_add_of_shortExact (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [CompactSpace 𝒳] [IsSeparated (terminal.from 𝒳)]
    {S : ShortComplex 𝒳.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (hcoh₁ : ∀ q : ℕ,
      Module.IsCoherent (NormedField.valuationSubring K) (Cohomology S.X₁ q))
    (hcoh₂ : ∀ q : ℕ,
      Module.IsCoherent (NormedField.valuationSubring K) (Cohomology S.X₂ q))
    (hcoh₃ : ∀ q : ℕ,
      Module.IsCoherent (NormedField.valuationSubring K) (Cohomology S.X₃ q))
    (ht₁ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 S.X₁)
    (ht₃ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 S.X₃) :
    let ht₂ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 S.X₂ :=
      isBaseTorsion_of_shortExact hS ht₁ ht₃
    valChi K 𝒳 S.X₂ hcoh₂ ht₂ =
      valChi K 𝒳 S.X₁ hcoh₁ ht₁ + valChi K 𝒳 S.X₃ hcoh₃ ht₃ := by
  dsimp only
  let R := NormedField.valuationSubring K
  let _ : TauCeti.IsCoherentRing R := isCoherentRing_of_valuationRing R
  let ht₂ : IsBaseTorsion R 𝒳 S.X₂ := isBaseTorsion_of_shortExact hS ht₁ ht₃
  let 𝒰 := 𝒳.affineCover.finiteSubcover
  let _ : Fintype 𝒰.I₀ := Fintype.ofFinite 𝒰.I₀
  let n₀ := Fintype.card 𝒰.I₀
  let ι := ULift.{u} (Fin n₀)
  let _ : LinearOrder ι := LinearOrder.lift' ULift.down ULift.down_injective
  let eIdx : ι ≃ 𝒰.I₀ := Equiv.ulift.trans (Fintype.equivFin 𝒰.I₀).symm
  let U : ι → 𝒳.Opens := fun i ↦ (𝒰.f (eIdx i)).opensRange
  have hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U) := fun s hs ↦
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f (eIdx i))
  have hcover : ⨆ i, U i = ⊤ := by
    rw [← 𝒰.iSup_opensRange]
    exact eIdx.surjective.iSup_comp fun j ↦ (𝒰.f j).opensRange
  have hcard : Nat.card ι ≤ n₀ := by simp [ι, n₀]
  have hm₀ : cechCoverCount 𝒳 ≤ n₀ := le_rfl
  rw [valChi_eq_valEulerChar_cechComplex K 𝒳 U hU hcover hcard hm₀ S.X₂ hcoh₂ ht₂,
    valChi_eq_valEulerChar_cechComplex K 𝒳 U hU hcover hcard hm₀ S.X₁ hcoh₁ ht₁,
    valChi_eq_valEulerChar_cechComplex K 𝒳 U hU hcover hcard hm₀ S.X₃ hcoh₃ ht₃]
  exact ValLength.valEulerChar_add_of_shortExact K 0 (n₀ : ℤ)
    (S.map (valCechComplexFunctor R U)) (shortExact_cechComplex R U hU hS)
    (isStrictlyGE_cechComplex R U S.X₁) (isStrictlyLE_cechComplex R U hcard S.X₁)
    (isStrictlyGE_cechComplex R U S.X₂) (isStrictlyLE_cechComplex R U hcard S.X₂)
    (isStrictlyGE_cechComplex R U S.X₃) (isStrictlyLE_cechComplex R U hcard S.X₃)
    _ _ _ _ _ _

lemma mono_globalSectionsSmul_of_invertible {R : Type u} [CommRing R] [IsDomain R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] [Flat (𝒳 ↘ Spec (.of R))]
    (ℒ : InvertibleSheaf 𝒳) {r : R} (hr0 : r ≠ 0) :
    Mono (ℒ.obj.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r)) := by
  suffices hinj : ∀ V : 𝒳.Opens,
      Function.Injective ((ℒ.obj.globalSectionsSmul
        (Scheme.Modules.baseRingToGlobalSections R 𝒳 r)).app V).hom by
    refine ⟨fun {Z} g₁ g₂ h ↦ ?_⟩
    apply _root_.SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact hinj V.unop (congrArg (fun φ : Z ⟶ ℒ.obj ↦ (φ.val.app V).hom x) h)
  intro V s₁ s₂ hs
  let fV := (ℒ.obj.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r)).app V
  let s₁' : Γ(ℒ.obj, V) := s₁
  let s₂' : Γ(ℒ.obj, V) := s₂
  let s : Γ(ℒ.obj, V) := s₁' - s₂'
  have hdiff : fV.hom s = 0 := by
    have hs' : fV.hom s₁' = fV.hom s₂' := hs
    exact (map_sub fV.hom s₁' s₂').trans (sub_eq_zero.mpr hs')
  suffices h0 : s = 0 from sub_eq_zero.mp h0
  refine TopCat.Presheaf.section_ext
    (⟨ℒ.obj.presheaf, ℒ.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat 𝒳) V s 0
    fun x hx ↦ ?_
  obtain ⟨V₀, t, hxV₀⟩ := Scheme.Modules.exists_mem_trivialization ℒ.obj x
  obtain ⟨W, hW, hxW, hWV⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ V ⊓ V₀ from ⟨hx, hxV₀⟩)
  let _ : Algebra R Γ(𝒳, W) :=
    ((𝒳.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  have hFl : ((𝒳.baseRingToStructurePresheaf R).app (op W)).hom.Flat := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    exact flat_of_isAffineOpen (R := R) W hW
  have _ : Module.Flat R Γ(𝒳, W) := RingHom.flat_algebraMap_iff.mp hFl
  have _ : IsScalarTower R Γ(𝒳, W) Γ(ℒ.obj, W) := IsScalarTower.of_compHom _ _ _
  let e := (Scheme.Modules.trivializationCoordinate ℒ.obj t
    (homOfLE (hWV.trans inf_le_right))).restrictScalars R
  have _ : Module.Flat R Γ(ℒ.obj, W) := Module.Flat.of_linearEquiv e
  have htor : IsSMulRegular Γ(ℒ.obj, W) r :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr hr0)
  let jWV : W ⟶ V := homOfLE (hWV.trans inf_le_left)
  have hres0 : r • ℒ.obj.presheaf.map jWV.op s = 0 := by
    change ((𝒳.baseRingToStructurePresheaf R).app (op W)).hom r •
      ℒ.obj.presheaf.map jWV.op s = 0
    rw [← Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul R ℒ.obj jWV r s]
    have hsm : ((𝒳.baseRingToStructurePresheaf R).app (op V)).hom r • s = 0 := by
      have h1 : r • s = (((Scheme.Modules.sectionsBasePresheafFunctor R).map
          (ℒ.obj.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r))).app
            (op V)).hom s := by
        rw [Scheme.Modules.sectionsBasePresheafFunctor_map_globalSectionsSmul]
        rfl
      exact h1.trans hdiff
    rw [hsm, map_zero]
  have hmem : ℒ.obj.presheaf.map jWV.op s = 0 := htor (hres0.trans (smul_zero r).symm)
  rw [← TopCat.Presheaf.germ_res_apply ℒ.obj.presheaf jWV x hxW s, hmem, map_zero, map_zero]

private lemma flat_strictMonoCechComplex_X {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] [Flat (𝒳 ↘ Spec (.of R))] {ι : Type u} [Finite ι]
    [LinearOrder ι] (U : ι → 𝒳.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (ℒ : InvertibleSheaf 𝒳) (n : ℕ) :
    Module.Flat R
      (((strictMonoCechComplexFunctor U).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj)).X n) := by
  let P := (Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj
  have hP (s : Finset ι) (hs : s.Nonempty) : Module.Flat R (P.obj (op (s.inf U))) :=
    Scheme.Modules.flat_sections_of_flat_stalk R ℒ.obj (hU s hs) fun x ↦
      FlatEuler.moduleFlat_stalk_of_invertibleSheaf (R := R) ℒ x.1
  have hfac (a : {a : Fin (n + 1) → ι // StrictMono a}) :
      Module.Flat R (P.obj (op (∏ᶜ fun j ↦ U (a.1 j)))) :=
    CompleteLattice.finite_product_of_forall_finset_inf
      (p := fun W ↦ Module.Flat R (P.obj (op W))) U hP a.1
  let e : ((strictMonoCechComplexFunctor U).obj P).X n ≅
      ∏ᶜ fun a : {a : Fin (n + 1) → ι // StrictMono a} ↦
        P.obj (op (∏ᶜ fun j ↦ U (a.1 j))) :=
    IsLimit.conePointUniqueUpToIso (isLimitStrictMonoCechComplexFan U P n) (productIsProduct _)
  exact Module.Flat.of_linearEquiv (e ≪≫ ModuleCat.piIsoPi _).toLinearEquiv

private lemma valEulerChar_eq_eulerCharBelow {K : Type u} [NormedField K] [IsUltrametricDist K]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {j : X ⟶ 𝒳}
    (H : IsPullback j (X ↘ Spec (.of K)) (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (NormedField.valuationSubring K) K))))
    (ℒ : InvertibleSheaf 𝒳) {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → 𝒳.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    {n₀ : ℕ} (hm : Nat.card ι ≤ n₀)
    (P : CochainComplex (ModuleCat.{u} (NormedField.valuationSubring K)) ℤ)
    [P.IsStrictlyGE 0] [P.IsStrictlyLE (n₀ : ℤ)]
    (ψ : P ⟶ cechComplex (NormedField.valuationSubring K) U ℒ.obj)
    (hψ_bc : ∀ (k : Type u) [Field k] (f : NormedField.valuationSubring K →+* k),
      QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map ψ))
    [NoetherianSpace X] {d : ℕ} (hd : topologicalKrullDim X ≤ d) :
    (((ModuleCat.extendScalars (NormedField.valuationSubring K).subtype).mapHomologicalComplex
        (.up ℤ)).obj P).homologyEulerChar =
      Scheme.Modules.eulerCharBelow K X ((Scheme.Modules.pullback j).obj ℒ.obj) (d + 1) := by
  let R := NormedField.valuationSubring K
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R K)
  let P_k := (F.mapHomologicalComplex (.up ℤ)).obj P
  let Psh := (Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj
  let C_sm := (strictMonoCechComplexFunctor U).obj Psh
  let eNat := ComplexShape.embeddingUpNat
  have _ : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map ψ) := hψ_bc K (algebraMap R K)
  have heq (q : ℕ) :
      Nonempty (Cohomology ((Scheme.Modules.pullback j).obj ℒ.obj) q ≃ₗ[K]
        P_k.homology (q : ℤ)) := by
    obtain ⟨eC⟩ :=
      nonempty_linearEquiv_homology_extendScalars_cechComplex_cohomology_pullback_of_iSup_eq_top
        H ℒ.obj U hU hcover q
    let eH : (((F.mapHomologicalComplex (.up ℕ)).obj
        ((CategoryTheory.cechComplexFunctor U).obj Psh)).homology q) ≅
        ((F.mapHomologicalComplex (.up ℕ)).obj C_sm).homology q :=
      (F.mapHomotopyEquiv (strictMonoCechComplexHomotopyEquiv U Psh)).toHomologyIso q
    let eExt' : (F.mapHomologicalComplex (.up ℤ)).obj (C_sm.extend eNat) ≅
        ((F.mapHomologicalComplex (.up ℕ)).obj C_sm).extend eNat := by
      refine HomologicalComplex.Hom.isoOfComponents (fun i ↦ ?_) (fun i k _ ↦ ?_)
      · by_cases hi : ∃ n, eNat.f n = i
        · exact F.mapIso (C_sm.extendXIso eNat hi.choose_spec) ≪≫
            (((F.mapHomologicalComplex (.up ℕ)).obj C_sm).extendXIso eNat hi.choose_spec).symm
        · exact (F.map_isZero (C_sm.isZero_extend_X eNat i (by simpa using hi))).iso
            (((F.mapHomologicalComplex (.up ℕ)).obj C_sm).isZero_extend_X eNat i
              (by simpa using hi))
      · by_cases hi : ∃ n, eNat.f n = i
        · by_cases hk : ∃ m, eNat.f m = k
          · simp only [Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_obj_d,
              hi, hk, ↓reduceDIte, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
            rw [C_sm.extend_d_eq eNat hi.choose_spec hk.choose_spec,
              ((F.mapHomologicalComplex (.up ℕ)).obj C_sm).extend_d_eq eNat hi.choose_spec
                hk.choose_spec]
            simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
            simp only [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp,
              Functor.mapHomologicalComplex_obj_d]
          · simp only [Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_obj_d,
              hk, ↓reduceDIte]
            exact (((F.mapHomologicalComplex (.up ℕ)).obj C_sm).isZero_extend_X eNat k
              (by simpa using hk)).eq_of_tgt _ _
        · simp only [Functor.mapHomologicalComplex_obj_X, hi, ↓reduceDIte]
          exact (F.map_isZero (C_sm.isZero_extend_X eNat i (by simpa using hi))).eq_of_src _ _
    let eExt := eExt'.symm
    let e1 := eH.toLinearEquiv
    let e2 := (((F.mapHomologicalComplex (.up ℕ)).obj C_sm).extendHomologyIso
      eNat (rfl : eNat.f q = (q : ℤ))).symm.toLinearEquiv
    let e3 := (HomologicalComplex.homologyMapIso eExt (q : ℤ)).toLinearEquiv
    let e4 := (asIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (.up ℤ)).map ψ) (q : ℤ))).symm.toLinearEquiv
    exact ⟨eC.symm ≪≫ₗ e1 ≪≫ₗ e2 ≪≫ₗ e3 ≪≫ₗ e4⟩
  have hvan : ∀ q, n₀ < q →
      Subsingleton (Cohomology ((Scheme.Modules.pullback j).obj ℒ.obj) q) := by
    intro q hq
    obtain ⟨e⟩ := heq q
    have hzX : IsZero (P_k.X (q : ℤ)) :=
      F.map_isZero (P.isZero_of_isStrictlyLE (n₀ : ℤ) (q : ℤ) (by omega))
    have hz : IsZero (P_k.homology (q : ℤ)) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _ hzX
    have _ := ModuleCat.subsingleton_of_isZero hz
    exact e.toEquiv.subsingleton_congr.mpr inferInstance
  have ha (M : X.Modules) : ∀ a b : ℕ,
      (∀ q, a < q → Subsingleton (Cohomology M q)) → a ≤ b →
      Scheme.Modules.eulerCharBelow K X M (a + 1) =
        Scheme.Modules.eulerCharBelow K X M (b + 1) := by
    intro a b ha_van hab
    induction hab with
    | refl => rfl
    | @step b hle ih =>
      rw [Nat.succ_eq_add_one, Scheme.Modules.eulerCharBelow_succ K M (b + 1), ih]
      have _ := ha_van (b + 1) (Nat.lt_succ_of_le hle)
      simp [Module.finrank_zero_of_subsingleton]
  have hcut :
      Scheme.Modules.eulerCharBelow K X ((Scheme.Modules.pullback j).obj ℒ.obj) (d + 1) =
        Scheme.Modules.eulerCharBelow K X ((Scheme.Modules.pullback j).obj ℒ.obj) (n₀ + 1) :=
    (ha _ d (max d n₀) (fun q hq ↦
        subsingleton_cohomology_of_topologicalKrullDim_le hd _ hq) (le_max_left _ _)).trans
      (ha _ n₀ (max d n₀) hvan (le_max_right _ _)).symm
  rw [hcut]
  have hsub_P : (GradedObject.finrankSupport fun i : ℤ ↦ P_k.homology i) ⊆
      Finset.Icc 0 (n₀ : ℤ) := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro i hi
    exact ModuleCat.finrank_eq_zero_of_isZero
      (ShortComplex.isZero_homology_of_isZero_X₂ _
        (F.map_isZero (P.isZero_X_of_notMem_Icc 0 (n₀ : ℤ) fun h ↦ hi (Finset.mem_coe.2 h))))
  change P_k.homologyEulerChar = _
  rw [HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset
    P_k (Finset.Icc 0 (n₀ : ℤ)) hsub_P]
  have hIcc :
      Finset.Icc (0 : ℤ) (n₀ : ℤ) = (Finset.range (n₀ + 1)).map Nat.castEmbedding := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨hi0, him⟩; exact ⟨i.toNat, by omega, by omega⟩
    · rintro ⟨q, hq, rfl⟩; omega
  have heuler (M : X.Modules) (n : ℕ) :
      Scheme.Modules.eulerCharBelow K X M n =
        ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * (Module.finrank K (Cohomology M q) : ℤ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Scheme.Modules.eulerCharBelow_succ, ih, Finset.sum_range_succ]
  rw [hIcc, Finset.sum_map, heuler]
  simp only [Nat.castEmbedding_apply, ComplexShape.eulerCharSignsUpInt_χ]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨e⟩ := heq q
  have hsign : ∀ q' : ℕ, ((q' : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ q' := fun q' ↦ by
    induction q' with
    | zero => simp
    | succ q' ih => rw [Nat.cast_succ, Int.negOnePow_add, Units.val_mul, ih, pow_succ]; simp
  rw [e.finrank_eq, hsign q]
  rfl

theorem valChi_quotient_smul (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (j : X ⟶ 𝒳)
    (H : IsPullback j (X ↘ Spec (.of K)) (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (NormedField.valuationSubring K) K))))
    [NoetherianSpace X] {d : ℕ} (hd : topologicalKrullDim X ≤ d)
    (ℒ : InvertibleSheaf 𝒳) {r : NormedField.valuationSubring K} (hr0 : r ≠ 0) :
    let R := NormedField.valuationSubring K
    let f_r := ℒ.obj.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r)
    let 𝒬 := cokernel f_r
    have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
    have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
    have _ : IsSeparated (terminal.from 𝒳) := by
      rw [← Limits.terminal.comp_from (𝒳 ↘ Spec (.of R))]
      exact inferInstanceAs (IsSeparated ((𝒳 ↘ Spec (.of R)) ≫ terminal.from (Spec (.of R))))
    have _ : Mono f_r := mono_globalSectionsSmul_of_invertible ℒ hr0
    have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    have _ : ℒ.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := ℒ.obj)
    have _ : ℒ.obj.IsCoherent := inferInstance
    have _ : 𝒬.IsCoherent := inferInstance
    have hcoh : ∀ q : ℕ, Module.IsCoherent R (Cohomology 𝒬 q) := fun q ↦
      moduleIsCoherent_cohomology_of_isProjective_flat 𝒬 q
    have ht : IsBaseTorsion R 𝒳 𝒬 := by
      refine ⟨r, hr0, (cancel_epi (cokernel.π f_r)).mp ?_⟩
      rw [← Scheme.Modules.globalSectionsSmul_naturality (cokernel.π f_r)]
      exact (cokernel.condition f_r).trans (Limits.comp_zero.symm)
    valChi K 𝒳 𝒬 hcoh ht =
      (-Real.log ‖(r : K)‖) *
        (Scheme.Modules.eulerCharBelow K X
          ((Scheme.Modules.pullback j).obj ℒ.obj) (d + 1) : ℝ) := by
  dsimp only
  let R := NormedField.valuationSubring K
  have _ : TauCeti.IsCoherentRing R := isCoherentRing_of_valuationRing R
  let f_r := ℒ.obj.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r)
  let 𝒬 := cokernel f_r
  have _ : Mono f_r := mono_globalSectionsSmul_of_invertible ℒ hr0
  have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
  have _ : ℒ.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := ℒ.obj)
  have _ : ℒ.obj.IsCoherent := inferInstance
  have _ : 𝒬.IsCoherent := inferInstance
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  have _ : IsSeparated (terminal.from 𝒳) := by
    rw [← Limits.terminal.comp_from (𝒳 ↘ Spec (.of R))]
    exact inferInstanceAs (IsSeparated ((𝒳 ↘ Spec (.of R)) ≫ terminal.from (Spec (.of R))))
  let 𝒰 := 𝒳.affineCover.finiteSubcover
  let _ : Fintype 𝒰.I₀ := Fintype.ofFinite 𝒰.I₀
  let n₀ := Fintype.card 𝒰.I₀
  let ι := ULift.{u} (Fin n₀)
  let _ : LinearOrder ι := LinearOrder.lift' ULift.down ULift.down_injective
  let eIdx : ι ≃ 𝒰.I₀ := Equiv.ulift.trans (Fintype.equivFin 𝒰.I₀).symm
  let U : ι → 𝒳.Opens := fun i ↦ (𝒰.f (eIdx i)).opensRange
  have hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U) := fun s hs ↦
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f (eIdx i))
  have hcover : ⨆ i, U i = ⊤ := by
    rw [← 𝒰.iSup_opensRange]
    exact eIdx.surjective.iSup_comp fun j ↦ (𝒰.f j).opensRange
  have hcard : Nat.card ι ≤ n₀ := by simp [ι, n₀]
  have hm₀ : cechCoverCount 𝒳 ≤ n₀ := le_rfl
  let K_C := cechComplex R U ℒ.obj
  have _ : K_C.IsStrictlyGE 0 := isStrictlyGE_cechComplex R U ℒ.obj
  have _ : K_C.IsStrictlyLE (n₀ : ℤ) := isStrictlyLE_cechComplex R U hcard ℒ.obj
  have hK_flat : ∀ i : ℤ, Module.Flat R (K_C.X i) := fun i ↦ by
    let Psh := (Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj
    let C_sm := (strictMonoCechComplexFunctor U).obj Psh
    by_cases hex : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = i
    · obtain ⟨n, hn⟩ := hex
      have _ := flat_strictMonoCechComplex_X (R := R) U hU ℒ n
      exact Module.Flat.of_linearEquiv
        (C_sm.extendXIso ComplexShape.embeddingUpNat hn).toLinearEquiv
    · have _ : Subsingleton (K_C.X i) := ModuleCat.subsingleton_of_isZero
        (C_sm.isZero_extend_X ComplexShape.embeddingUpNat i (by simpa using hex))
      infer_instance
  have hK_coh : ∀ i : ℤ, Module.IsCoherent R (K_C.homology i) := fun i ↦
    cechComplex_homology_isCoherent U hU hcover ℒ.obj
      (fun q ↦ moduleIsCoherent_cohomology_of_isProjective_flat ℒ.obj q) i
  obtain ⟨P, ψ, _, _, hPfinproj, hψ, hψ_bc⟩ :=
    CoherentMumford.exists_quasiIso_finite_projective.{u, u} K_C 0 (n₀ : ℤ) hK_flat hK_coh
  have hPfin : ∀ i, Module.Finite R (P.X i) := fun i ↦ (hPfinproj i).1
  have hPfree : ∀ i, Module.Free R (P.X i) := fun i ↦
    have _ := (hPfinproj i).1; have _ := (hPfinproj i).2
    ValuationRing.free_of_finite_of_isTorsionFree
  let P_q := ValLength.quotSmulComplex P r
  let g_P : P ⟶ P_q :=
    { f := fun i ↦ ModuleCat.ofHom
        (Submodule.mkQ (LinearMap.range (r • LinearMap.id : P.X i →ₗ[R] P.X i)))
      comm' := fun i j hij ↦ by
        rcases hij with rfl
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change (P_q.d i (i + 1)).hom (Submodule.mkQ _ x) =
          Submodule.mkQ _ ((P.d i (i + 1)).hom x)
        exact ValLength.quotSmulComplex_d_mkQ P r i x }
  have hg_P_zero : (r • 𝟙 P) ≫ g_P = 0 := by
    ext i x
    change Submodule.mkQ _ (r • x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, rfl⟩
  have hS_P : (ShortComplex.mk (r • 𝟙 P) g_P hg_P_zero).ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ ?_
    let T := (ShortComplex.mk (r • 𝟙 P) g_P hg_P_zero).map (HomologicalComplex.eval _ _ i)
    have _ : Module.Flat R T.X₁ := show Module.Flat R (P.X i) from inferInstance
    have _ : Mono T.f := (ModuleCat.mono_iff_injective T.f).mpr <| by
      have _ := hPfree i
      exact Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr hr0)
    have _ : Epi T.g := (ModuleCat.epi_iff_surjective T.g).mpr (Submodule.mkQ_surjective _)
    exact {
      exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx ↦ by
        change Submodule.mkQ _ x = 0 at hx
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
        exact hx
    }
  have _ : (valCechComplexFunctor R U).Additive := inferInstance
  let S_cech := (ShortComplex.cokernelSequence f_r).map (valCechComplexFunctor R U)
  have _ : (ShortComplex.cokernelSequence f_r).X₁.IsQuasicoherent :=
    show ℒ.obj.IsQuasicoherent from inferInstance
  have _ : (ShortComplex.cokernelSequence f_r).X₂.IsQuasicoherent :=
    show ℒ.obj.IsQuasicoherent from inferInstance
  have _ : (ShortComplex.cokernelSequence f_r).X₃.IsQuasicoherent :=
    show 𝒬.IsQuasicoherent from inferInstance
  have hS_cech : S_cech.ShortExact :=
    shortExact_cechComplex R U hU (TauCeti.cokernelSequence_shortExact f_r)
  have hf_cech : (valCechComplexFunctor R U).map f_r = r • 𝟙 K_C := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = i
    · obtain ⟨n, hn⟩ := hi
      change (HomologicalComplex.extendMap ((strictMonoCechComplexFunctor U).map
          ((Scheme.Modules.sectionsBasePresheafFunctor R).map f_r))
          ComplexShape.embeddingUpNat).f i = (r • 𝟙 K_C).f i
      rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat hn]
      have hsm : ((strictMonoCechComplexFunctor U).map
            ((Scheme.Modules.sectionsBasePresheafFunctor R).map f_r)).f n = r • 𝟙 _ := by
        apply strictMonoCechComplexFunctor_obj_X_hom_ext
        intro a
        let Psh := (Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj
        rw [strictMonoCechComplexFunctor_map_f_π,
          Scheme.Modules.sectionsBasePresheafFunctor_map_globalSectionsSmul]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change r • ModuleCat.Hom.hom (strictMonoCechComplexπ U Psh a) x =
          ModuleCat.Hom.hom (strictMonoCechComplexπ U Psh a) (r • x)
        exact (map_smul _ r x).symm
      rw [hsm]
      simp [HomologicalComplex.smul_f_apply]
      rfl
    · change (HomologicalComplex.extendMap ((strictMonoCechComplexFunctor U).map
          ((Scheme.Modules.sectionsBasePresheafFunctor R).map f_r))
          ComplexShape.embeddingUpNat).f i = (r • 𝟙 K_C).f i
      rw [HomologicalComplex.extendMap_f_eq_zero _ ComplexShape.embeddingUpNat i
        (fun n hn ↦ hi ⟨n, hn⟩)]
      exact (HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat i
        (by simpa using hi)).eq_of_src _ _
  let g_cech : K_C ⟶ cechComplex R U 𝒬 := S_cech.g
  have hτ_wd (k : ℤ) :
      LinearMap.range (r • LinearMap.id : P.X k →ₗ[R] P.X k) ≤
        LinearMap.ker (ψ.f k ≫ g_cech.f k).hom := by
    intro x ⟨y, hy⟩
    have hcomm : (r • 𝟙 P).f k ≫ ψ.f k = ψ.f k ≫ (r • 𝟙 K_C).f k := by simp
    have h0 : (r • 𝟙 K_C).f k ≫ g_cech.f k = 0 :=
      congrArg (fun φ : K_C ⟶ cechComplex R U 𝒬 ↦ φ.f k)
        (by rw [← hf_cech]; exact S_cech.zero : (r • 𝟙 K_C) ≫ g_cech = 0)
    change (g_cech.f k).hom ((ψ.f k).hom x) = 0
    rw [← hy]
    have h1 : (g_cech.f k).hom ((ψ.f k).hom
        ((r • LinearMap.id : P.X k →ₗ[R] P.X k) y)) =
        ((r • 𝟙 P).f k ≫ ψ.f k ≫ g_cech.f k).hom y := rfl
    rw [h1, ← Category.assoc, hcomm, Category.assoc, h0, Limits.comp_zero]
    rfl
  let τ₃ : P_q ⟶ cechComplex R U 𝒬 :=
    { f := fun i ↦ ModuleCat.ofHom
        (Submodule.liftQ (LinearMap.range (r • LinearMap.id : P.X i →ₗ[R] P.X i))
          (ψ.f i ≫ g_cech.f i).hom (hτ_wd i))
      comm' := fun i j hij ↦ by
        rcases hij with rfl
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
        have h1 : (K_C.d i (i + 1)).hom ((ψ.f i).hom y) =
            (ψ.f (i + 1)).hom ((P.d i (i + 1)).hom y) :=
          congrArg (fun φ : P.X i ⟶ K_C.X (i + 1) ↦ φ.hom y) (ψ.comm i (i + 1))
        have h2 : ((cechComplex R U 𝒬).d i (i + 1)).hom ((g_cech.f i).hom ((ψ.f i).hom y)) =
            (g_cech.f (i + 1)).hom ((K_C.d i (i + 1)).hom ((ψ.f i).hom y)) :=
          congrArg (fun φ : K_C.X i ⟶ (cechComplex R U 𝒬).X (i + 1) ↦
            φ.hom ((ψ.f i).hom y)) (g_cech.comm i (i + 1))
        have h3 := ValLength.quotSmulComplex_d_mkQ P r i y
        have hL : (ModuleCat.ofHom (Submodule.liftQ
            (LinearMap.range (r • LinearMap.id : P.X i →ₗ[R] P.X i))
            (ψ.f i ≫ g_cech.f i).hom (hτ_wd i)) ≫
              (cechComplex R U 𝒬).d i (i + 1)).hom (Submodule.mkQ _ y) =
            ((cechComplex R U 𝒬).d i (i + 1)).hom ((g_cech.f i).hom ((ψ.f i).hom y)) := rfl
        have hR : (P_q.d i (i + 1) ≫ ModuleCat.ofHom (Submodule.liftQ
            (LinearMap.range (r • LinearMap.id : P.X (i + 1) →ₗ[R] P.X (i + 1)))
            (ψ.f (i + 1) ≫ g_cech.f (i + 1)).hom (hτ_wd (i + 1)))).hom
              (Submodule.mkQ _ y) =
            (g_cech.f (i + 1)).hom ((ψ.f (i + 1)).hom ((P.d i (i + 1)).hom y)) := by
          change (Submodule.liftQ _ _ (hτ_wd (i + 1)))
            ((P_q.d i (i + 1)).hom (Submodule.mkQ _ y)) = _
          rw [h3]
          rfl
        exact (hL.trans (h2.trans (congrArg (g_cech.f (i + 1)).hom h1))).trans hR.symm }
  let φ_seq : ShortComplex.mk (r • 𝟙 P) g_P hg_P_zero ⟶ S_cech :=
    { τ₁ := ψ
      τ₂ := ψ
      τ₃ := τ₃
      comm₁₂ := by
        change ψ ≫ (valCechComplexFunctor R U).map f_r = (r • 𝟙 P) ≫ ψ
        rw [hf_cech]
        ext i x
        change r • ((ψ.f i).hom x) = (ψ.f i).hom (r • x)
        exact (map_smul (ψ.f i).hom r x).symm
      comm₂₃ := by
        ext i x
        rfl }
  have _ : QuasiIso τ₃ :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ φ_seq hS_P hS_cech hψ hψ
  have hQ_ge : (cechComplex R U 𝒬).IsStrictlyGE 0 := isStrictlyGE_cechComplex R U 𝒬
  have hQ_le : (cechComplex R U 𝒬).IsStrictlyLE (n₀ : ℤ) :=
    isStrictlyLE_cechComplex R U hcard 𝒬
  have hPq_ge : P_q.IsStrictlyGE 0 := ValLength.quotSmulComplex_isStrictlyGE P r 0
  have hPq_le : P_q.IsStrictlyLE (n₀ : ℤ) :=
    ValLength.quotSmulComplex_isStrictlyLE P r (n₀ : ℤ)
  have hcohQ : ∀ q : ℕ, Module.IsCoherent R (Cohomology 𝒬 q) := fun q ↦
    moduleIsCoherent_cohomology_of_isProjective_flat 𝒬 q
  have htQ : IsBaseTorsion R 𝒳 𝒬 := by
    refine ⟨r, hr0, (cancel_epi (cokernel.π f_r)).mp ?_⟩
    rw [← Scheme.Modules.globalSectionsSmul_naturality (cokernel.π f_r)]
    exact (cokernel.condition f_r).trans (Limits.comp_zero.symm)
  have h_quot := ValLength.valEulerChar_quotient_smul K 0 (n₀ : ℤ) P hPfin hPfree hr0
  dsimp only at h_quot
  refine (valChi_eq_valEulerChar_cechComplex K 𝒳 U hU hcover hcard hm₀ 𝒬 hcohQ htQ).trans ?_
  refine (ValLength.valEulerChar_eq_of_quasiIso K 0 (n₀ : ℤ) τ₃ _ _ _ _).symm.trans
    (h_quot.trans ?_)
  congr 1
  exact_mod_cast valEulerChar_eq_eulerCharBelow H ℒ U hU hcover hcard P ψ
    (fun k _ f ↦ hψ_bc k f) hd

theorem valChi_def (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [CompactSpace 𝒳]
    (𝒢 : 𝒳.Modules)
    (hcoh : ∀ q : ℕ, Module.IsCoherent (NormedField.valuationSubring K) (Cohomology 𝒢 q))
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢) :
    valChi K 𝒳 𝒢 hcoh ht =
      ∑ q ∈ Finset.range (cechCoverCount 𝒳 + 1),
        (-1 : ℝ) ^ q *
          ValLength.valLength K (Cohomology 𝒢 q) (hcoh q).toFinitePresentation
            (isBaseTorsion_cohomology ht q) := by rfl

end ValChi

end AlgebraicGeometry.ValEuler
