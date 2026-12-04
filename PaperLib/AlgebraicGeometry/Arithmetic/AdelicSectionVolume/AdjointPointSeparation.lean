/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.NefRiemannRoch
public import PaperLib.AlgebraicGeometry.Cohomology.KollarProjectiveGaga
public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.Product
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import PaperLib.AlgebraicGeometry.Cohomology.KollarEnoki
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Monoidal
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
/-!
# Serre GAGA Global-Section Comparison and Effective Adjoint Point Separation
Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module proves
Serre GAGA for invertible sheaves, Angehrn–Siu and Fujita effective thresholds, ideal-sheaf
adjoint point and `1`-jet separation (`adjoint_point_separation_pair`, `adjoint_oneJet_separation`),
projective-space realizations, and drop-one sharpness counterexamples.
## References
- J.-P. Serre, *GAGA*, Ann. Inst. Fourier **6** (1956), 1–42, DOI `10.5802/aif.59`, MR0082175.
- U. Angehrn and Y.-T. Siu, Invent. Math. **122** (1995), 291–308, DOI `10.1007/BF01231446`.
- T. Fujita, Adv. Stud. Pure Math. **10** (1987), 167–178, MR0946238.
- R. Lazarsfeld, *Positivity in Algebraic Geometry II*, Springer, 2004, Ch. 10 (§10.4),
  ISBN 978-3-540-22534-8, DOI `10.1007/978-3-642-18810-7`, MR2095472, Zbl 1093.14500.
-/
public section
open AlgebraicGeometry AlgebraicGeometry.Kollar CategoryTheory Limits Opposite
open TopologicalSpace Topology TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules PaperLib.AlgebraicGeometry.AdelicSectionVolume
open scoped BigOperators ContDiff Manifold MonoidalCategory TauCeti.ComplexManifold
namespace PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume
/-! ### Section 1: Serre GAGA Comparison for Algebraic and Holomorphic Global Sections -/
section SerreGAGASections
noncomputable section BundleFormSectionEquiv
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
/-- Canonical `ℂ`-linear equivalence `HolomorphicBundleForm H ⊤ 0 ≃ₗ[ℂ] HolomorphicSection H`. -/
def holomorphicBundleFormTopZeroEquivSection (H : HolomorphicLineBundle E M) :
    HolomorphicBundleForm H ⊤ 0 ≃ₗ[ℂ] HolomorphicSection H where
  toFun α := ⟨fun i x ↦ ((α.1.localForm i).1.1 ⟨x.1, trivial, x.2⟩) 0,
    fun i ↦ (ContMDiff.comp (holomorphicBundleFormZeroCoord H ⊤ α i).2
        (contMDiff_inclusion (V := (⊤ : Opens M) ⊓ H.cover i) fun _ hx ↦ ⟨trivial, hx⟩)).congr
      fun x ↦ (holomorphicBundleFormZeroCoord_apply H ⊤ α i ⟨x.1, trivial, x.2⟩).symm,
    fun i j x hi hj ↦ α.1.compat i j x trivial hi hj 0⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun σ := holomorphicBundleFormZeroOfLocal H ⊤
    (fun i ↦ ⟨fun x ↦ σ.sec i ⟨x.1, x.2.2⟩,
      (σ.holomorphic i).comp (contMDiff_inclusion inf_le_right)⟩)
    (fun i j x _ hi hj ↦ σ.compat i j x hi hj)
  left_inv α := Subtype.ext <| BundleDolbeaultForm.ext fun i x v ↦ by
    obtain rfl : v = 0 := funext fun k ↦ Fin.elim0 k
    exact holomorphicBundleFormZeroOfLocal_apply H ⊤ _ _ i x 0
  right_inv σ := Subtype.ext <| funext fun i ↦ funext fun x ↦
    holomorphicBundleFormZeroOfLocal_apply H ⊤ _ _ i ⟨x.1, trivial, x.2⟩ 0
/-- Pointwise evaluation formula for `holomorphicBundleFormTopZeroEquivSection`. -/
@[simp] theorem holomorphicBundleFormTopZeroEquivSection_apply_sec (H : HolomorphicLineBundle E M)
    (α : HolomorphicBundleForm H ⊤ 0) (i : H.ι) (x : H.cover i) :
    (holomorphicBundleFormTopZeroEquivSection H α).sec i x =
      ((α.1.localForm i).1.1 ⟨x.1, trivial, x.2⟩) 0 := by rfl
/-- Pointwise evaluation formula for the inverse of `holomorphicBundleFormTopZeroEquivSection`. -/
@[simp] theorem holomorphicBundleFormTopZeroEquivSection_symm_apply (H : HolomorphicLineBundle E M)
    (σ : HolomorphicSection H) (i : H.ι) (x : ((⊤ : Opens M) ⊓ H.cover i : Opens M))
    (v : Fin (0 + 0) → E) :
    (((holomorphicBundleFormTopZeroEquivSection H).symm σ).1.localForm i).1.1 x v =
      σ.sec i ⟨x.1, x.2.2⟩ := holomorphicBundleFormZeroOfLocal_apply H ⊤ _ _ i x v
end BundleFormSectionEquiv
noncomputable section SmoothProjectiveGAGA
private lemma sheaf_H_map_bijective_of_iso {C : Type*} [SmallCategory C]
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{0}]
    [HasExt.{0} (CategoryTheory.Sheaf J AddCommGrpCat.{0})]
    {M N : CategoryTheory.Sheaf J AddCommGrpCat.{0}} (φ : M ⟶ N) [IsIso φ] (q : ℕ) :
    Function.Bijective (Sheaf.H.map φ q) :=
  ⟨fun _ _ hab ↦ by simpa only [← Sheaf.H.map_comp_apply, IsIso.hom_inv_id,
      Sheaf.H.map_id_apply] using congrArg (Sheaf.H.map (inv φ) q) hab,
   fun y ↦ ⟨Sheaf.H.map (inv φ) q y, by
    simp only [← Sheaf.H.map_comp_apply, IsIso.inv_hom_id, Sheaf.H.map_id_apply]⟩⟩
private lemma pullbackIso_app_top_pullbackSections {X : Scheme.{0}} {E M : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    (ι : holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace)
    {ℱ : X.Modules} {H : HolomorphicLineBundle E M} (T : CompatibleTrivialization ι ℱ H)
    (s : Γ(ℱ, ⊤)) : (T.pullbackIso.hom.val.app (op ⊤)) (ι.pullbackSections ℱ ⊤ s) =
      T.toPushforwardHom.val.app (op ⊤) s := by
  have h := T.homEquiv_pullbackHom; rw [Adjunction.homEquiv_unit] at h
  rw [T.pullbackIso_hom, LocallyRingedSpace.Hom.pullbackSections_apply]
  exact congrArg (fun φ : ℱ ⟶ (modulePushforward ι).obj
    (holomorphicBundleFormSheafZeroModule H) ↦ φ.val.app (op ⊤) s) h
private lemma equivSection_toPushforwardHom_top {X : Scheme.{0}} {E M : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    (ι : holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace)
    {ℱ : X.Modules} {H : HolomorphicLineBundle E M} (T : CompatibleTrivialization ι ℱ H)
    (s : Γ(ℱ, ⊤)) : holomorphicBundleFormTopZeroEquivSection H
      (T.toPushforwardHom.val.app (op ⊤) s) = T.globalSection s := by
  refine Subtype.ext <| funext fun i ↦ funext fun x ↦
    (holomorphicBundleFormTopZeroEquivSection_apply_sec H _ i x).trans
      ((T.toPushforwardHom_apply ⊤ s i ⟨x.1, trivial, x.2⟩ 0).trans
        (Eq.trans ?_ (T.globalSection_sec s i x).symm))
  have h1 := T.c_app_coord_map i (inf_le_right : (⊤ : X.Opens) ⊓ T.openX i ≤ T.openX i) le_rfl
    (ℱ.presheaf.map (T.openX i).leTop.op s) ⟨x.1, trivial, T.mem_openX i x.2⟩
  rw [← ConcreteCategory.comp_apply, ← ℱ.presheaf.map_comp] at h1; exact h1.symm
variable (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
  [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
/-- **Serre GAGA for Global Sections of Line Bundles** (Serre 1956, Thm. 1, `q = 0` for invertible
sheaves): global-section analytification `Γ(L.obj, ⊤) → HolomorphicSection L^an` is bijective. -/
theorem serre_gaga_holomorphic_sections (L : InvertibleSheaf X) :
    Function.Bijective
      (compatibleTrivialization (smoothAnalytificationComparison X d) L).globalSection := by
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj := L.property
  let Z := holomorphicLocallyRingedSpace (Fin d → ℂ) (X.Analytification ℂ)
  let ι := smoothAnalytificationComparison X d; let T := compatibleTrivialization ι L
  let H := analytifyLineBundle ι L; let eAlg := cohomologyZeroEquiv L.obj
  let toShZ := SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf
  have hGaga := bijective_gagaComparison_of_isProjectiveOver_isInvertible X d
    subsingleton_H_holomorphicStructureSheaf_complexProjectiveSpace L.obj 0
  let eH0 := Sheaf.H.equiv₀ (toShZ.obj (holomorphicBundleFormSheafZeroModule H))
    (isTerminalTop : IsTerminal (⊤ : Opens Z.toSheafedSpace))
  let eSec := holomorphicBundleFormTopZeroEquivSection H
  have hcomp : (⇑eSec ∘ ⇑eH0 ∘ ⇑(Sheaf.H.map (toShZ.map T.pullbackIso.hom) 0) ∘
      ⇑(gagaComparison ι L.obj 0)) = ⇑T.globalSection ∘ ⇑eAlg := funext fun x ↦ by
    have hnat := (Sheaf.H.equiv₀_naturality
      (isTerminalTop : IsTerminal (⊤ : Opens Z.toSheafedSpace))
      (toShZ.map T.pullbackIso.hom) (gagaComparison ι L.obj 0 x)).symm
    have hg := congrArg ((toShZ.map T.pullbackIso.hom).hom.app (op ⊤))
      (cohomologyZeroEquiv_gagaComparison ι L.obj x)
    exact (congrArg eSec (hnat.trans (hg.trans (pullbackIso_app_top_pullbackSections ι T _)))).trans
      (equivSection_toPushforwardHom_top ι T (eAlg x))
  exact (eAlg.bijective.of_comp_iff _).mp (hcomp ▸ eSec.bijective.comp (eH0.bijective.comp
    ((sheaf_H_map_bijective_of_iso (toShZ.map T.pullbackIso.hom) 0).comp hGaga)))
/-- Bundled additive equivalence `Γ(L.obj, ⊤) ≃+ HolomorphicSection L^an` realizing Serre GAGA. -/
def serreGagaHolomorphicSectionsEquiv (L : InvertibleSheaf X) :
    Γ(L.obj, ⊤) ≃+ HolomorphicSection
      (analytifyLineBundle (smoothAnalytificationComparison X d) L) := AddEquiv.ofBijective
  (compatibleTrivialization (smoothAnalytificationComparison X d) L).globalSection
  (serre_gaga_holomorphic_sections X d L)
/-- Forward application of `serreGagaHolomorphicSectionsEquiv` is `globalSection`. -/
@[simp] theorem serreGagaHolomorphicSectionsEquiv_apply (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    serreGagaHolomorphicSectionsEquiv X d L s =
      (compatibleTrivialization (smoothAnalytificationComparison X d) L).globalSection s := by rfl
/-- Applying `globalSection` to the GAGA inverse recovers the original holomorphic section. -/
@[simp] theorem globalSection_serreGaga_symm (L : InvertibleSheaf X)
    (σ : HolomorphicSection (analytifyLineBundle (smoothAnalytificationComparison X d) L)) :
    (compatibleTrivialization (smoothAnalytificationComparison X d) L).globalSection
      ((serreGagaHolomorphicSectionsEquiv X d L).symm σ) = σ :=
  (serreGagaHolomorphicSectionsEquiv X d L).apply_symm_apply σ
/-- Serre GAGA specialization to ample line bundles and positive tensor powers `L^{⊗ m}`. -/
theorem serre_gaga_holomorphic_sections_ample (L : InvertibleSheaf X)
    (hL : (LineBundleClass.mk L).IsAmple) {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (compatibleTrivialization
      (smoothAnalytificationComparison X d) (L.npow m)).globalSection ∧
      (LineBundleClass.mk (L.npow m)).IsAmple := ⟨serre_gaga_holomorphic_sections X d (L.npow m),
  by rw [InvertibleSheaf.mk_npow]; exact hL.pow (by omega)⟩
/-- Equivalence of holomorphic and algebraic nonvanishing under Serre GAGA. -/
theorem serre_gaga_nonvanishing_iff (L : InvertibleSheaf X)
    (σ : HolomorphicSection (analytifyLineBundle (smoothAnalytificationComparison X d) L))
    (i : (analytifyLineBundle (smoothAnalytificationComparison X d) L).ι)
    (x : (analytifyLineBundle (smoothAnalytificationComparison X d) L).cover i) :
    σ.sec i x ≠ 0 ↔ (smoothAnalytificationComparison X d).base x.1 ∈
      L.obj.nonvanishingLocus ((serreGagaHolomorphicSectionsEquiv X d L).symm σ) := by
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj := L.property
  simpa only [globalSection_serreGaga_symm] using (compatibleTrivialization
    (smoothAnalytificationComparison X d) L).globalSection_sec_ne_zero_iff
      ((serreGagaHolomorphicSectionsEquiv X d L).symm σ) i x
/-- Equivalence of algebraic and holomorphic point separation under Serre GAGA. -/
theorem serre_gaga_separates_points_iff (L : InvertibleSheaf X) (p q : X.Analytification ℂ) :
    (∃ s : Γ(L.obj, ⊤),
      (smoothAnalytificationComparison X d).base p ∈ L.obj.nonvanishingLocus s ∧
      (smoothAnalytificationComparison X d).base q ∉ L.obj.nonvanishingLocus s) ↔
    (∃ σ : HolomorphicSection (analytifyLineBundle (smoothAnalytificationComparison X d) L),
      (∀ (i : (analytifyLineBundle (smoothAnalytificationComparison X d) L).ι)
        (hp : p ∈ (analytifyLineBundle (smoothAnalytificationComparison X d) L).cover i),
        σ.sec i ⟨p, hp⟩ ≠ 0) ∧
      (∀ (j : (analytifyLineBundle (smoothAnalytificationComparison X d) L).ι)
        (hq : q ∈ (analytifyLineBundle (smoothAnalytificationComparison X d) L).cover j),
        σ.sec j ⟨q, hq⟩ = 0)) := by
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj := L.property
  let T := compatibleTrivialization (smoothAnalytificationComparison X d) L
  let H := analytifyLineBundle (smoothAnalytificationComparison X d) L
  refine ⟨fun ⟨s, hp, hq⟩ ↦ ⟨T.globalSection s,
    fun i hpi ↦ (T.globalSection_sec_ne_zero_iff s i ⟨p, hpi⟩).mpr hp,
    fun j hqj ↦ by by_contra h; exact hq ((T.globalSection_sec_ne_zero_iff s j ⟨q, hqj⟩).mp h)⟩,
    fun ⟨σ, hp, hq⟩ ↦ ?_⟩
  obtain ⟨i, hpi⟩ := H.exists_mem_cover p; obtain ⟨j, hqj⟩ := H.exists_mem_cover q
  exact ⟨(serreGagaHolomorphicSectionsEquiv X d L).symm σ,
    (serre_gaga_nonvanishing_iff X d L σ i ⟨p, hpi⟩).mp (hp i hpi),
    fun hmem ↦ (serre_gaga_nonvanishing_iff X d L σ j ⟨q, hqj⟩).mpr hmem (hq j hqj)⟩
end SmoothProjectiveGAGA
end SerreGAGASections
/-! ### Section 2: Effective Angehrn–Siu and Fujita Dimension-Dependent Thresholds -/
section EffectiveThresholds
/-- Fujita's conjectured basepoint-freeness threshold `d + 1`. -/
def fujitaBasepointThreshold (d : ℕ) : ℕ := d + 1
/-- Definitional unfolding of `fujitaBasepointThreshold`. -/
theorem fujitaBasepointThreshold_def (d : ℕ) : fujitaBasepointThreshold d = d + 1 := by rfl
/-- Fujita's conjectured separation threshold `d + 2`. -/
def fujitaSeparationThreshold (d : ℕ) : ℕ := d + 2
/-- Definitional unfolding of `fujitaSeparationThreshold`. -/
theorem fujitaSeparationThreshold_def (d : ℕ) : fujitaSeparationThreshold d = d + 2 := by rfl
/-- Angehrn–Siu cutting-down budget sum `∑_{k = 1}^d (k + s)`. -/
def angehrnSiuStepSum (d s : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 d, (k + s)
/-- Definitional unfolding of `angehrnSiuStepSum`. -/
theorem angehrnSiuStepSum_def (d s : ℕ) :
    angehrnSiuStepSum d s = ∑ k ∈ Finset.Icc 1 d, (k + s) := by rfl
/-- Base case `d = 0` of `angehrnSiuStepSum`. -/
@[simp] theorem angehrnSiuStepSum_zero (s : ℕ) :
    angehrnSiuStepSum 0 s = 0 := by simp [angehrnSiuStepSum_def]
/-- Inductive step of `angehrnSiuStepSum`. -/
theorem angehrnSiuStepSum_succ (d s : ℕ) :
    angehrnSiuStepSum (d + 1) s = angehrnSiuStepSum d s + (d + 1 + s) := by
  rw [angehrnSiuStepSum_def, angehrnSiuStepSum_def, show Finset.Icc 1 (d + 1) =
    insert (d + 1) (Finset.Icc 1 d) by ext k; simp; omega, Finset.sum_insert (by simp)]; omega
/-- Closed form `∑_{k = 1}^d (k + s) = d * (d + 1) / 2 + d * s`. -/
theorem angehrnSiuStepSum_eq (d s : ℕ) : angehrnSiuStepSum d s = d * (d + 1) / 2 + d * s := by
  induction d with
  | zero => simp
  | succ d ih => rw [angehrnSiuStepSum_succ, ih]; have := (Nat.even_mul_succ_self d).two_dvd
                 have := (Nat.even_mul_succ_self (d + 1)).two_dvd
                 have : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by ring
                 have : (d + 1) * s = d * s + s := (by ring); omega
/-- Angehrn–Siu basepoint-freeness threshold `d * (d + 1) / 2 + 1`. -/
def angehrnSiuBasepointThreshold (d : ℕ) : ℕ := d * (d + 1) / 2 + 1
/-- Definitional unfolding of `angehrnSiuBasepointThreshold`. -/
theorem angehrnSiuBasepointThreshold_def (d : ℕ) :
    angehrnSiuBasepointThreshold d = d * (d + 1) / 2 + 1 := by rfl
/-- Angehrn–Siu two-point separation threshold `d * (d + 1) + 1`. -/
def angehrnSiuPairThreshold (d : ℕ) : ℕ := d * (d + 1) + 1
/-- Definitional unfolding of `angehrnSiuPairThreshold`. -/
theorem angehrnSiuPairThreshold_def (d : ℕ) : angehrnSiuPairThreshold d = d * (d + 1) + 1 := by rfl
/-- Angehrn–Siu `s`-jet separation threshold `d * (d + 1) / 2 + d * s + 1`. -/
def angehrnSiuJetThreshold (d s : ℕ) : ℕ := d * (d + 1) / 2 + d * s + 1
/-- Definitional unfolding of `angehrnSiuJetThreshold`. -/
theorem angehrnSiuJetThreshold_def (d s : ℕ) :
    angehrnSiuJetThreshold d s = d * (d + 1) / 2 + d * s + 1 := by rfl
/-- Angehrn–Siu `1`-jet separation threshold `d * (d + 1) / 2 + d + 1`. -/
def angehrnSiuOneJetThreshold (d : ℕ) : ℕ := angehrnSiuJetThreshold d 1
/-- Definitional unfolding of `angehrnSiuOneJetThreshold`. -/
theorem angehrnSiuOneJetThreshold_def (d : ℕ) :
    angehrnSiuOneJetThreshold d = angehrnSiuJetThreshold d 1 := by rfl
/-- At `s = 0`, `angehrnSiuJetThreshold` reduces to `angehrnSiuBasepointThreshold`. -/
@[simp] theorem angehrnSiuJetThreshold_zero (d : ℕ) : angehrnSiuJetThreshold d 0 =
    angehrnSiuBasepointThreshold d := by simp [angehrnSiuJetThreshold_def,
  angehrnSiuBasepointThreshold_def]
/-- Characterization of `angehrnSiuBasepointThreshold` via `angehrnSiuStepSum`. -/
theorem angehrnSiuBasepointThreshold_eq_stepSum (d : ℕ) :
    angehrnSiuBasepointThreshold d = angehrnSiuStepSum d 0 + 1 := by
  rw [angehrnSiuBasepointThreshold_def, angehrnSiuStepSum_eq]; simp
/-- Characterization of `angehrnSiuPairThreshold` via `angehrnSiuStepSum`. -/
theorem angehrnSiuPairThreshold_eq_two_mul_stepSum (d : ℕ) :
    angehrnSiuPairThreshold d = 2 * angehrnSiuStepSum d 0 + 1 := by
  rw [angehrnSiuPairThreshold_def, angehrnSiuStepSum_eq, mul_zero, add_zero]
  have := (Nat.even_mul_succ_self d).two_dvd; omega
/-- Characterization of `angehrnSiuOneJetThreshold` via `angehrnSiuStepSum d 1`. -/
theorem angehrnSiuOneJetThreshold_eq_stepSum (d : ℕ) : angehrnSiuOneJetThreshold d =
    angehrnSiuStepSum d 1 + 1 := by
  rw [angehrnSiuOneJetThreshold_def, angehrnSiuJetThreshold_def, angehrnSiuStepSum_eq]
/-- For `d ≥ 1`, Fujita's basepoint threshold is dominated by Angehrn–Siu's. -/
theorem fujitaBasepointThreshold_le_angehrnSiuBasepointThreshold {d : ℕ} (hd : 1 ≤ d) :
    fujitaBasepointThreshold d ≤ angehrnSiuBasepointThreshold d := by
  rw [fujitaBasepointThreshold_def, angehrnSiuBasepointThreshold_def]
  have : 2 * d ≤ d * (d + 1) := (by nlinarith); omega
/-- For `d ≥ 1`, Fujita's separation threshold is dominated by Angehrn–Siu's `1`-jet threshold. -/
theorem fujitaSeparationThreshold_le_angehrnSiuOneJetThreshold {d : ℕ} (hd : 1 ≤ d) :
    fujitaSeparationThreshold d ≤ angehrnSiuOneJetThreshold d := by
  rw [fujitaSeparationThreshold_def, angehrnSiuOneJetThreshold_def, angehrnSiuJetThreshold_def]
  have : 2 ≤ d * (d + 1) := (by nlinarith); omega
/-- For `d ≥ 1`, Angehrn–Siu's `1`-jet threshold is dominated by the pair threshold. -/
theorem angehrnSiuOneJetThreshold_le_angehrnSiuPairThreshold {d : ℕ} (hd : 1 ≤ d) :
    angehrnSiuOneJetThreshold d ≤ angehrnSiuPairThreshold d := by
  rw [angehrnSiuOneJetThreshold_def, angehrnSiuJetThreshold_def, angehrnSiuPairThreshold_def]
  have := (Nat.even_mul_succ_self d).two_dvd; have : 2 * d ≤ d * (d + 1) := (by nlinarith); omega
/-- For `d ≥ 1`, Fujita's separation threshold is dominated by Angehrn–Siu's pair threshold. -/
theorem fujitaSeparationThreshold_le_angehrnSiuPairThreshold {d : ℕ} (hd : 1 ≤ d) :
    fujitaSeparationThreshold d ≤ angehrnSiuPairThreshold d := le_trans
  (fujitaSeparationThreshold_le_angehrnSiuOneJetThreshold hd)
  (angehrnSiuOneJetThreshold_le_angehrnSiuPairThreshold hd)
/-- Positive residual margin `≥ 1` for two-point cutting-down sequences `c₁ k, c₂ k ≤ k`. -/
theorem pos_residual_margin_of_ge_angehrnSiuPairThreshold {d m : ℕ}
    (hm : angehrnSiuPairThreshold d ≤ m) {c₁ c₂ : ℕ → ℚ}
    (hc₁ : ∀ k ∈ Finset.Icc 1 d, c₁ k ≤ (k : ℚ)) (hc₂ : ∀ k ∈ Finset.Icc 1 d, c₂ k ≤ (k : ℚ)) :
    (1 : ℚ) ≤ (m : ℚ) - (∑ k ∈ Finset.Icc 1 d, c₁ k + ∑ k ∈ Finset.Icc 1 d, c₂ k) := by
  have hs : ∀ c : ℕ → ℚ, (∀ k ∈ Finset.Icc 1 d, c k ≤ (k : ℚ)) →
      ∑ k ∈ Finset.Icc 1 d, c k ≤ (angehrnSiuStepSum d 0 : ℚ) := fun c hc ↦ by
    rw [angehrnSiuStepSum_def]; push_cast; exact Finset.sum_le_sum fun k hk ↦ by simpa using hc k hk
  have hmQ : ((2 * angehrnSiuStepSum d 0 + 1 : ℕ) : ℚ) ≤ (m : ℚ) := by
    rw [← angehrnSiuPairThreshold_eq_two_mul_stepSum d]; exact_mod_cast hm
  have := hs c₁ hc₁; have := hs c₂ hc₂; push_cast at hmQ; linarith
/-- Positive residual margin `≥ 1` for `1`-jet cutting-down sequences `c k ≤ k + 1`. -/
theorem pos_residual_margin_of_ge_angehrnSiuOneJetThreshold {d m : ℕ}
    (hm : angehrnSiuOneJetThreshold d ≤ m) {c : ℕ → ℚ}
    (hc : ∀ k ∈ Finset.Icc 1 d, c k ≤ (k : ℚ) + 1) :
    (1 : ℚ) ≤ (m : ℚ) - ∑ k ∈ Finset.Icc 1 d, c k := by
  have hs : ∑ k ∈ Finset.Icc 1 d, c k ≤ (angehrnSiuStepSum d 1 : ℚ) := by
    rw [angehrnSiuStepSum_def]; push_cast; exact Finset.sum_le_sum fun k hk ↦ hc k hk
  have hmQ : ((angehrnSiuStepSum d 1 + 1 : ℕ) : ℚ) ≤ (m : ℚ) := by
    rw [← angehrnSiuOneJetThreshold_eq_stepSum d]; exact_mod_cast hm
  push_cast at hmQ; linarith
end EffectiveThresholds
/-! ### Section 3: Point Separation, 1-Jet Separation, and Adjoint Linear Systems -/
section PointAndJetSeparation
/-- Pure-data two-point evaluation morphism `ev1, ev2 : V →ₗ[k] k` (zero `Prop` fields). -/
structure PairEvaluationMap (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V] where
  /-- Fiber evaluation at the first point. -/
  ev1 : V →ₗ[k] k
  /-- Fiber evaluation at the second point. -/
  ev2 : V →ₗ[k] k
/-- Pure-data `1`-jet evaluation morphism `val : V →ₗ[k] k`, `diff : V →ₗ[k] (Fin d → k)`. -/
structure OneJetEvaluationMap (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]
    (d : ℕ) where
  /-- Value evaluation at the point. -/
  val : V →ₗ[k] k
  /-- First-order differential evaluation at the point. -/
  diff : V →ₗ[k] (Fin d → k)
section EvalAlgebra
variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
/-- Combined product evaluation `V →ₗ[k] k × k` of a `PairEvaluationMap`. -/
def PairEvaluationMap.toProdMap (E : PairEvaluationMap k V) : V →ₗ[k] k × k := E.ev1.prod E.ev2
/-- Definitional unfolding of `PairEvaluationMap.toProdMap`. -/
theorem PairEvaluationMap.toProdMap_def (E : PairEvaluationMap k V) :
    E.toProdMap = E.ev1.prod E.ev2 := by rfl
/-- Evaluation formula for `PairEvaluationMap.toProdMap`. -/
@[simp] theorem PairEvaluationMap.toProdMap_apply (E : PairEvaluationMap k V) (v : V) :
    E.toProdMap v = (E.ev1 v, E.ev2 v) := by rfl
/-- Predicate that `E : PairEvaluationMap k V` separates the two points. -/
def SeparatesPair (E : PairEvaluationMap k V) : Prop := Function.Surjective E.toProdMap
/-- Definitional unfolding of `SeparatesPair`. -/
theorem separatesPair_def (E : PairEvaluationMap k V) :
    SeparatesPair E = Function.Surjective E.toProdMap := by rfl
/-- Pair separation holds iff sections separating in both directions exist. -/
theorem separatesPair_iff_exists_sections (E : PairEvaluationMap k V) :
    SeparatesPair E ↔ (∃ s : V, E.ev1 s ≠ 0 ∧ E.ev2 s = 0) ∧ (∃ t : V, E.ev1 t = 0 ∧ E.ev2 t ≠ 0) :=
  ⟨fun hsurj ↦ by
    obtain ⟨s, hs⟩ := hsurj (1, 0); obtain ⟨t, ht⟩ := hsurj (0, 1)
    rw [PairEvaluationMap.toProdMap_apply, Prod.mk.injEq] at hs ht
    exact ⟨⟨s, hs.1 ▸ one_ne_zero, hs.2⟩, ⟨t, ht.1, ht.2 ▸ one_ne_zero⟩⟩,
   fun ⟨⟨s, hs1, hs2⟩, ⟨t, ht1, ht2⟩⟩ ⟨a, b⟩ ↦
    ⟨(a * (E.ev1 s)⁻¹) • s + (b * (E.ev2 t)⁻¹) • t, by
      simp [hs2, ht1, mul_assoc, inv_mul_cancel₀ hs1, inv_mul_cancel₀ ht2]⟩⟩
/-- Combined `1`-jet evaluation `V →ₗ[k] k × (Fin d → k)`. -/
def OneJetEvaluationMap.toJetMap {d : ℕ} (J : OneJetEvaluationMap k V d) :
    V →ₗ[k] k × (Fin d → k) := J.val.prod J.diff
/-- Definitional unfolding of `OneJetEvaluationMap.toJetMap`. -/
theorem OneJetEvaluationMap.toJetMap_def {d : ℕ} (J : OneJetEvaluationMap k V d) :
    J.toJetMap = J.val.prod J.diff := by rfl
/-- Evaluation formula for `OneJetEvaluationMap.toJetMap`. -/
@[simp] theorem OneJetEvaluationMap.toJetMap_apply {d : ℕ} (J : OneJetEvaluationMap k V d) (v : V) :
    J.toJetMap v = (J.val v, J.diff v) := by rfl
/-- Predicate that `J : OneJetEvaluationMap k V d` separates `1`-jets. -/
def SeparatesOneJets {d : ℕ} (J : OneJetEvaluationMap k V d) : Prop :=
  Function.Surjective J.toJetMap
/-- Definitional unfolding of `SeparatesOneJets`. -/
theorem separatesOneJets_def {d : ℕ} (J : OneJetEvaluationMap k V d) :
    SeparatesOneJets J = Function.Surjective J.toJetMap := by rfl
/-- `1`-jet separation iff basepoint-free and cotangent-generating via vanishing sections. -/
theorem separatesOneJets_iff_basepointFree_and_cotangent {d : ℕ} (J : OneJetEvaluationMap k V d) :
    SeparatesOneJets J ↔ (∃ s₀ : V, J.val s₀ ≠ 0) ∧
      ∀ i : Fin d, ∃ s : V, J.val s = 0 ∧ J.diff s = Pi.single i 1 := by
  classical
  refine ⟨fun hsurj ↦ ?_, fun ⟨⟨s₀, hs₀⟩, hcot⟩ ⟨a, w⟩ ↦ ?_⟩
  · obtain ⟨s₀, hs₀⟩ := hsurj (1, 0); rw [OneJetEvaluationMap.toJetMap_apply, Prod.mk.injEq] at hs₀
    exact ⟨⟨s₀, hs₀.1 ▸ one_ne_zero⟩, fun i ↦ by
      obtain ⟨si, hsi⟩ := hsurj (0, Pi.single i 1)
      rw [OneJetEvaluationMap.toJetMap_apply, Prod.mk.injEq] at hsi; exact ⟨si, hsi.1, hsi.2⟩⟩
  · choose s hs_val hs_diff using hcot; let c₀ : k := a * (J.val s₀)⁻¹
    refine ⟨c₀ • s₀ + ∑ i : Fin d, (w i - c₀ * J.diff s₀ i) • s i, ?_⟩
    rw [OneJetEvaluationMap.toJetMap_apply, Prod.mk.injEq]
    refine ⟨by simp [hs_val, c₀, mul_assoc, inv_mul_cancel₀ hs₀], funext fun j ↦ ?_⟩
    simp only [map_add, map_smul, map_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, hs_diff,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]; ring
end EvalAlgebra
noncomputable section AdjointSheafSeparation
universe u
section AdjointDef
variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [Smooth (X ↘ Spec (.of k))] (L : InvertibleSheaf X) (m : ℕ)
/-- The adjoint invertible sheaf `ω_{X/k} ⊗ L^{⊗ m}` of a smooth `k`-scheme `X`. -/
def adjointSheaf : InvertibleSheaf X := (canonicalSheaf k X).tensorProduct (L.npow m)
/-- Definitional unfolding of `adjointSheaf`. -/
theorem adjointSheaf_def :
    adjointSheaf k X L m = (canonicalSheaf k X).tensorProduct (L.npow m) := by rfl
/-- Picard class identity `[adjointSheaf k X L m] = κ_{X/k} · [L]^m`. -/
@[simp] theorem mk_adjointSheaf :
    LineBundleClass.mk (adjointSheaf k X L m) =
      canonicalClass k X * (LineBundleClass.mk L) ^ m := by
  rw [adjointSheaf_def, LineBundleClass.mk_tensorProduct, mk_canonicalSheaf,
    InvertibleSheaf.mk_npow]
end AdjointDef
/-- Serre GAGA for adjoint invertible sheaves `ω_{X/ℂ} ⊗ L^{⊗ m}`. -/
theorem serre_gaga_holomorphic_sections_adjoint (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    (L : InvertibleSheaf X) (m : ℕ) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
    Function.Bijective (compatibleTrivialization
      (smoothAnalytificationComparison X d) (adjointSheaf ℂ X L m)).globalSection := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
  exact serre_gaga_holomorphic_sections X d (adjointSheaf ℂ X L m)
private lemma evalSection_baseRing_res {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (p : X.Analytification ℂ) (U : X.Opens) (hpU : ⊤ ≤ p.hom ⁻¹ᵁ U) (c : ℂ) :
    p.evalSection U hpU
      (X.presheaf.map U.leTop.op (Scheme.Modules.baseRingToGlobalSections ℂ X c)) = c := by
  have htop : (⊤ : (Spec (.of ℂ)).Opens) ≤ p.hom ⁻¹ᵁ ⊤ := le_top
  refine (Scheme.Analytification.evalSection_res le_top p hpU htop _).trans ?_
  rw [Scheme.Analytification.evalSection_top p htop, Scheme.Modules.baseRingToGlobalSections_apply,
    Scheme.Analytification.evalTop_appTop_over, Iso.inv_hom_id_apply]
section IdealSheavesAndEval
variable (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
/-- Reduced vanishing ideal sheaf `I_p` of a closed `ℂ`-point `p : X.Analytification ℂ`. -/
def pointIdealSheaf [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] (p : X.Analytification ℂ) :
    X.IdealSheafData := .vanishingIdeal ⟨{p.toScheme}, p.toScheme_mem_closedPoints⟩
/-- Definitional unfolding of `pointIdealSheaf`. -/
theorem pointIdealSheaf_def [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] (p : X.Analytification ℂ) :
    pointIdealSheaf X p = .vanishingIdeal ⟨{p.toScheme}, p.toScheme_mem_closedPoints⟩ := by rfl
/-- Ideal sheaf `I_{p,q} = I_p * I_q` cutting out `{p, q}` (`p ≠ q`) or `V(I_p²)` (`p = q`). -/
def pairIdealSheaf [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] (p q : X.Analytification ℂ) :
    X.IdealSheafData := pointIdealSheaf X p * pointIdealSheaf X q
/-- Definitional unfolding of `pairIdealSheaf`. -/
theorem pairIdealSheaf_def [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] (p q : X.Analytification ℂ) :
    pairIdealSheaf X p q = pointIdealSheaf X p * pointIdealSheaf X q := by rfl
variable (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
private lemma globalSection_sec_base_smul (M : InvertibleSheaf X) (c : ℂ) (s : Γ(M.obj, ⊤))
    (i : (analytifyLineBundle (smoothAnalytificationComparison X d) M).ι)
    (x : (analytifyLineBundle (smoothAnalytificationComparison X d) M).cover i) :
    ((compatibleTrivialization (smoothAnalytificationComparison X d) M).globalSection
        (c • s)).sec i x = c * ((compatibleTrivialization
        (smoothAnalytificationComparison X d) M).globalSection s).sec i x := by
  let T := compatibleTrivialization (smoothAnalytificationComparison X d) M
  rw [T.globalSection_sec, T.globalSection_sec, Scheme.Modules.base_smul_globalSections,
    M.obj.map_smul, (T.coord i le_rfl).map_smul, smul_eq_mul, map_mul]
  exact congrArg (· * _) (evalSection_baseRing_res x.1 (T.openX i)
    (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr (T.mem_openX i x.2)) c)
/-- Concrete `ℂ`-linear fiber evaluation `Γ(M, ⊤) →ₗ[ℂ] ℂ` at `p : X.Analytification ℂ`. -/
def analyticPointEval (M : InvertibleSheaf X) (p : X.Analytification ℂ) (i)
    (hp : p ∈ (analytifyLineBundle (smoothAnalytificationComparison X d) M).cover i) :
    Γ(M.obj, ⊤) →ₗ[ℂ] ℂ where
  toFun s := ((compatibleTrivialization (smoothAnalytificationComparison X d) M).globalSection
    s).sec i ⟨p, hp⟩
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' c s := by simpa [smul_eq_mul] using globalSection_sec_base_smul X d M c s i ⟨p, hp⟩
/-- Evaluation formula for `analyticPointEval`. -/
@[simp] theorem analyticPointEval_apply (M : InvertibleSheaf X) (p : X.Analytification ℂ) (i)
    (hp : p ∈ (analytifyLineBundle (smoothAnalytificationComparison X d) M).cover i)
    (s : Γ(M.obj, ⊤)) : analyticPointEval X d M p i hp s =
      ((compatibleTrivialization (smoothAnalytificationComparison X d) M).globalSection s).sec
        i ⟨p, hp⟩ := by rfl
/-- Concrete two-point evaluation map `Γ(M, ⊤) → ℂ × ℂ` tied to complex points `p, q`. -/
@[expose] def analyticPairEvaluationMap (M : InvertibleSheaf X) (p q : X.Analytification ℂ) (ip)
    (hp : p ∈ (analytifyLineBundle (smoothAnalytificationComparison X d) M).cover ip) (iq)
    (hq : q ∈ (analytifyLineBundle (smoothAnalytificationComparison X d) M).cover iq) :
    PairEvaluationMap ℂ Γ(M.obj, ⊤) :=
  ⟨analyticPointEval X d M p ip hp, analyticPointEval X d M q iq hq⟩
/-- First-point evaluation formula for `analyticPairEvaluationMap`. -/
@[simp] theorem analyticPairEvaluationMap_ev1 (M : InvertibleSheaf X) (p q : X.Analytification ℂ)
    (ip) (hp : p ∈ (analytifyLineBundle (smoothAnalytificationComparison X d) M).cover ip) (iq)
    (hq : q ∈ (analytifyLineBundle (smoothAnalytificationComparison X d) M).cover iq) :
    (analyticPairEvaluationMap X d M p q ip hp iq hq).ev1 =
      analyticPointEval X d M p ip hp := by rfl
/-- Second-point evaluation formula for `analyticPairEvaluationMap`. -/
@[simp] theorem analyticPairEvaluationMap_ev2 (M : InvertibleSheaf X) (p q : X.Analytification ℂ)
    (ip) (hp : p ∈ (analytifyLineBundle (smoothAnalytificationComparison X d) M).cover ip) (iq)
    (hq : q ∈ (analytifyLineBundle (smoothAnalytificationComparison X d) M).cover iq) :
    (analyticPairEvaluationMap X d M p q ip hp iq hq).ev2 =
      analyticPointEval X d M q iq hq := by rfl
/-- Concrete `1`-jet evaluation `Γ(M, ⊤) → ℂ × (Fin d → ℂ)` pairing fiber value with `mfderiv`. -/
def analyticOneJetEvaluationMap (M : InvertibleSheaf X) (p : X.Analytification ℂ) (ip)
    (hp : p ∈ (analytifyLineBundle (smoothAnalytificationComparison X d) M).cover ip) :
    OneJetEvaluationMap ℂ Γ(M.obj, ⊤) d where
  val := analyticPointEval X d M p ip hp
  diff := LinearMap.pi fun r : Fin d ↦
    { toFun := fun s ↦ mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ)
        (((compatibleTrivialization (smoothAnalytificationComparison X d) M).globalSection
          s).sec ip) ⟨p, hp⟩ (Pi.single r 1)
      map_add' := fun s t ↦ by
        let T := compatibleTrivialization (smoothAnalytificationComparison X d) M
        have hmd : ∀ u : Γ(M.obj, ⊤), MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ)
            ((T.globalSection u).sec ip) ⟨p, hp⟩ := fun u ↦ (((T.globalSection u).holomorphic
          ip).contMDiffAt (x := ⟨p, hp⟩)).mdifferentiableAt (by simp)
        rw [(((hmd s).hasMFDerivAt.add (hmd t).hasMFDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by rw [map_add]; rfl)).mfderiv]; rfl
      map_smul' := fun c s ↦ by
        let T := compatibleTrivialization (smoothAnalytificationComparison X d) M
        rw [(((((T.globalSection s).holomorphic ip).contMDiffAt (x := ⟨p, hp⟩)).mdifferentiableAt
          (by simp)).hasMFDerivAt.const_smul c |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by
            simpa [smul_eq_mul] using globalSection_sec_base_smul X d M c s ip y)).mfderiv]; rfl }
/-- Value evaluation formula for `analyticOneJetEvaluationMap`. -/
@[simp] theorem analyticOneJetEvaluationMap_val (M : InvertibleSheaf X) (p : X.Analytification ℂ)
    (ip) (hp : p ∈ (analytifyLineBundle (smoothAnalytificationComparison X d) M).cover ip) :
    (analyticOneJetEvaluationMap X d M p ip hp).val = analyticPointEval X d M p ip hp := by rfl
/-- Differential evaluation formula for `analyticOneJetEvaluationMap`. -/
@[simp] theorem analyticOneJetEvaluationMap_diff (M : InvertibleSheaf X) (p : X.Analytification ℂ)
    (ip) (hp : p ∈ (analytifyLineBundle (smoothAnalytificationComparison X d) M).cover ip)
    (s : Γ(M.obj, ⊤)) (r : Fin d) :
    (analyticOneJetEvaluationMap X d M p ip hp).diff s r = mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ)
      (((compatibleTrivialization (smoothAnalytificationComparison X d) M).globalSection s).sec ip)
      ⟨p, hp⟩ (Pi.single r 1) := by rfl
end IdealSheavesAndEval
section IdealSheafHelpers
private lemma subsingleton_tensor_pushforward_of_preimage_eq_bot {X : Scheme.{0}}
    (M : InvertibleSheaf X) (I : X.IdealSheafData) (W : X.Opens) (hW : I.subschemeι ⁻¹ᵁ W = ⊥) :
    Subsingleton Γ(M.obj ⊗ (Scheme.Modules.pushforward I.subschemeι).obj
      (SheafOfModules.unit I.subscheme.ringCatSheaf), W) := by
  let R := TauCeti.SheafOfModules.ringCatSheaf X.sheaf
  let RW := TauCeti.SheafOfModules.ringCatSheaf (X.sheaf.over W)
  let Msh : _root_.SheafOfModules.{0} R := M.obj; let Qsh : _root_.SheafOfModules.{0} R :=
    (Scheme.Modules.pushforward I.subschemeι).obj (SheafOfModules.unit I.subscheme.ringCatSheaf)
  let MW : _root_.SheafOfModules.{0} RW := Msh.over W; let QW : _root_.SheafOfModules.{0} RW :=
    Qsh.over W
  let MQW : _root_.SheafOfModules.{0} RW := (Msh ⊗ Qsh).over W
  have hQ0 : 𝟙 QW = 0 := by
    ext U s; have hsub : Subsingleton Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.unop.left) := by
      rw [le_bot_iff.mp (le_trans (I.subschemeι.preimage_mono U.unop.hom.le) hW.le)]; infer_instance
    exact @Subsingleton.elim _ hsub _ _
  let eIso : MQW ≅ MW ⊗ QW := _root_.SheafOfModules.overTensorIso Msh Qsh W
  have hid : 𝟙 MQW = 0 := by rw [← eIso.hom_inv_id, ← Category.id_comp eIso.inv,
    show 𝟙 (MW ⊗ QW) = 0 by rw [← MonoidalCategory.whiskerLeft_id, hQ0,
      MonoidalPreadditive.whiskerLeft_zero], Limits.zero_comp, Limits.comp_zero]
  exact ⟨fun a b ↦ (congrArg (fun φ : MQW ⟶ MQW ↦ φ.val.app (op (Over.mk (𝟙 W))) a) hid).trans
    (congrArg (fun φ : MQW ⟶ MQW ↦ φ.val.app (op (Over.mk (𝟙 W))) b) hid).symm⟩
private lemma over_tensorRestriction_monoidal_eq {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    (M Q : C) (u : 𝟙_ C ⟶ Q) (e : 𝟙_ D ≅ F.obj M) :
    e.hom ≫ F.map ((ρ_ M).inv ≫ M ◁ u) ≫ Functor.OplaxMonoidal.δ F M Q ≫
        (e.inv ▷ F.obj Q) ≫ (λ_ (F.obj Q)).hom = Functor.LaxMonoidal.ε F ≫ F.map u := by
  have hru : F.map (ρ_ M).inv ≫ Functor.OplaxMonoidal.δ F M (𝟙_ C) =
      (ρ_ (F.obj M)).inv ≫ (F.obj M ◁ Functor.LaxMonoidal.ε F) := by
    rw [Functor.OplaxMonoidal.right_unitality, Category.assoc, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.η_ε,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [F.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural_right_assoc,
    ← Category.assoc (F.map (ρ_ M).inv), hru, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc e.hom (ρ_ (F.obj M)).inv,
    MonoidalCategory.rightUnitor_inv_naturality, Category.assoc,
    ← Category.assoc (e.hom ▷ 𝟙_ D), ← MonoidalCategory.whisker_exchange, Category.assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp, ← MonoidalCategory.unitors_inv_equal, MonoidalCategory.leftUnitor_naturality,
    Iso.inv_hom_id_assoc]
variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
private lemma evalSection_eq_zero_of_mem_sections {I : X.IdealSheafData} {p : X.Analytification ℂ}
    (hpI : p.toScheme ∈ (I.support : Set X)) {W : X.Opens} (hpW : ⊤ ≤ p.hom ⁻¹ᵁ W) {f : Γ(X, W)}
    (hf : f ∈ I.sections W) : p.evalSection W hpW f = 0 := by
  by_contra hne; have hmem := (Scheme.Analytification.toScheme_mem_basicOpen_iff p hpW f).mpr hne
  obtain ⟨z, hz⟩ : p.toScheme ∈ Set.range I.subschemeι := by rwa [I.range_subschemeι]
  have hz_b : z ∈ I.subscheme.basicOpen (I.subschemeι.app W f) := by
    rw [← Scheme.preimage_basicOpen]; change I.subschemeι z ∈ X.basicOpen f; rwa [hz]
  rw [I.mem_sections_iff.mp hf, Scheme.basicOpen_zero] at hz_b; exact hz_b
variable {d : ℕ} [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
private lemma coord_mem_sections_of_tensorRestriction_eq_zero (M : InvertibleSheaf X)
    (I : X.IdealSheafData) (i : (analytifyLineBundle (smoothAnalytificationComparison X d) M).ι)
    {W : X.Opens} (hW : W ≤ (compatibleTrivialization (smoothAnalytificationComparison X d)
      M).openX i) (s : Γ(M.obj, W))
    (hs : Scheme.Modules.Hom.app ((ρ_ M.obj).inv ≫ M.obj ◁
      SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom) W s = 0) :
    (compatibleTrivialization (smoothAnalytificationComparison X d) M).coord i hW s ∈
      I.sections W := by
  let T := compatibleTrivialization (smoothAnalytificationComparison X d) M
  let R := TauCeti.SheafOfModules.ringCatSheaf X.sheaf
  let Msh : _root_.SheafOfModules.{0} R := M.obj; let Qsh : _root_.SheafOfModules.{0} R :=
    (Scheme.Modules.pushforward I.subschemeι).obj (SheafOfModules.unit I.subscheme.ringCatSheaf)
  let u : 𝟙_ (_root_.SheafOfModules.{0} R) ⟶ Qsh :=
    SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom
  let _ : MonoidalCategory (_root_.SheafOfModules.{0} (R.over W)) :=
    TauCeti.SheafOfModules.monoidalCategory (X.sheaf.over W)
  let F := _root_.SheafOfModules.overFunctor R W
  let _ : F.Monoidal := _root_.SheafOfModules.overFunctorMonoidal (R := X.sheaf) W
  let e : 𝟙_ (_root_.SheafOfModules.{0} (R.over W)) ≅ F.obj Msh :=
    { hom := ⟨PresheafOfModules.homMk
        { app V := let gV := M.obj.presheaf.map (homOfLE (V.unop.hom.le.trans hW)).op (T.gen i)
            AddCommGrpCat.ofHom <| AddMonoidHom.mk' (fun (r : Γ(X, V.unop.left)) ↦ r • gV)
              (fun (r₁ r₂ : Γ(X, V.unop.left)) ↦ add_smul r₁ r₂ gV)
          naturality {U V} g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun
              (r : Γ(X, U.unop.left)) ↦ by
            change X.presheaf.map g.unop.left.op r • M.obj.presheaf.map (homOfLE
              (V.unop.hom.le.trans hW)).op (T.gen i) = M.obj.presheaf.map g.unop.left.op (r •
              M.obj.presheaf.map (homOfLE (U.unop.hom.le.trans hW)).op (T.gen i))
            rw [M.obj.map_smul, ← ConcreteCategory.comp_apply, ← M.obj.presheaf.map_comp]; rfl }
        (fun V (r a : Γ(X, V.unop.left)) ↦
          mul_smul r a (M.obj.presheaf.map (homOfLE (V.unop.hom.le.trans hW)).op (T.gen i)))⟩
      inv := ⟨PresheafOfModules.homMk
        { app V := AddCommGrpCat.ofHom (T.coord i (V.unop.hom.le.trans hW)).toAddMonoidHom
          naturality {U V} g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun m ↦
            T.coord_map i g.unop.left.le (U.unop.hom.le.trans hW) m }
        (fun V (r : Γ(X, V.unop.left)) (m : Γ(M.obj, V.unop.left)) ↦
          (T.coord i (V.unop.hom.le.trans hW)).map_smul r m)⟩
      hom_inv_id := SheafOfModules.Hom.ext <| PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext <|
        LinearMap.ext fun (r : Γ(X, V.unop.left)) ↦
          T.coord_smul_map_gen i (V.unop.hom.le.trans hW) r
      inv_hom_id := SheafOfModules.Hom.ext <| PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext <|
        LinearMap.ext fun m ↦ (T.eq_coord_smul i (V.unop.hom.le.trans hW) m).symm }
  let W0 := op (Over.mk (𝟙 W)); set f : Γ(X, W) := T.coord i hW s
  have hRHS0 : ((Functor.LaxMonoidal.ε F ≫ F.map u).val.app W0) f = 0 :=
    (congrArg (fun φ ↦ φ.val.app W0 f)
      (over_tensorRestriction_monoidal_eq F Msh Qsh u e)).symm.trans (by
        change (((λ_ (F.obj Qsh)).hom.val.app _) (((e.inv ▷ F.obj Qsh).val.app _)
          (((Functor.OplaxMonoidal.δ F Msh Qsh).val.app _)
            ((F.map ((ρ_ Msh).inv ≫ Msh ◁ u)).val.app W0 (e.hom.val.app W0 f))))) = 0
        rw [show e.hom.val.app W0 f = s from (T.eq_coord_smul i hW s).symm,
          show (F.map ((ρ_ Msh).inv ≫ Msh ◁ u)).val.app W0 s = 0 from hs,
          map_zero, map_zero, map_zero])
  let εF := (Functor.LaxMonoidal.ε F).val.app W0; let εInv := (Functor.OplaxMonoidal.η F).val.app W0
  let o : Γ(X, W) := 1; let oneW : (𝟙_ (_root_.SheafOfModules.{0} (R.over W))).val.obj W0 := o
  let u1 : Γ(X, W) := εF oneW; let u2 : Γ(X, W) := εInv o
  have hunit : IsUnit u1 := isUnit_iff_exists_inv.mpr ⟨u2, by
    have hlin : (εInv (u1 • o) : Γ(X, W)) = u1 * u2 := εInv.hom.map_smul u1 o
    rw [smul_eq_mul, mul_one] at hlin
    exact hlin.symm.trans (congrArg (fun φ : 𝟙_ (_root_.SheafOfModules.{0} (R.over W)) ⟶ _ ↦
      φ.val.app W0 oneW) (Functor.Monoidal.ε_η F))⟩
  have hεf : (εF f : Γ(X, W)) = f * u1 := by
    have h : (εF (f • o) : Γ(X, W)) = f * u1 := εF.hom.map_smul f o
    rwa [smul_eq_mul, mul_one] at h
  exact I.mem_sections_iff.mpr ((hunit.map (I.subschemeι.app W).hom).mul_left_eq_zero.mp (by
    rw [← map_mul, ← hεf]; exact hRHS0))
private lemma exists_globalSection_congr_mod_ideal (M : InvertibleSheaf X) (I : X.IdealSheafData)
    (hvan : Subsingleton (Scheme.Modules.Cohomology (M.obj ⊗ I.sheaf) 1)) (U₁ U₂ : X.Opens)
    (hcov : U₁ ⊔ U₂ = ⊤) (hdisj : I.subschemeι ⁻¹ᵁ (U₁ ⊓ U₂) = ⊥)
    (i : (analytifyLineBundle (smoothAnalytificationComparison X d) M).ι)
    (hU₁ : U₁ ≤ (compatibleTrivialization (smoothAnalytificationComparison X d) M).openX i)
    (g : Γ(X, U₁)) : ∃ s : Γ(M.obj, ⊤),
      (compatibleTrivialization (smoothAnalytificationComparison X d) M).coord i hU₁
          (M.obj.presheaf.map U₁.leTop.op s) - g ∈ I.sections U₁ ∧
      ∀ (j : (analytifyLineBundle (smoothAnalytificationComparison X d) M).ι) (V : X.Opens)
        (_ : V ≤ U₂) (hVj : V ≤ (compatibleTrivialization
          (smoothAnalytificationComparison X d) M).openX j),
        (compatibleTrivialization (smoothAnalytificationComparison X d) M).coord j hVj
          (M.obj.presheaf.map V.leTop.op s) ∈ I.sections V := by
  let T := compatibleTrivialization (smoothAnalytificationComparison X d) M
  let Q : X.Modules := (Scheme.Modules.pushforward I.subschemeι).obj
    (SheafOfModules.unit I.subscheme.ringCatSheaf)
  let ρ_res : M.obj ⟶ M.obj ⊗ Q :=
    (ρ_ M.obj).inv ≫ M.obj ◁ SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M.obj := M.property
  let Msh : _root_.SheafOfModules X.ringCatSheaf := M.obj
  have _ : M.obj.IsLocallyFree := inferInstanceAs Msh.IsLocallyFree
  have _ : M.obj.IsFiniteType := inferInstanceAs Msh.IsFiniteType
  let U : Bool → X.Opens := fun b ↦ if b then U₁ else U₂
  let loc : ∀ b : Bool, Γ(M.obj ⊗ Q, U b) := fun b ↦ match b with
    | true => Scheme.Modules.Hom.app ρ_res U₁ (g • M.obj.presheaf.map (homOfLE hU₁).op (T.gen i))
    | false => 0
  have hcompat : TopCat.Presheaf.IsCompatible (M.obj ⊗ Q).presheaf U loc := fun
    | false, false | true, true => rfl
    | false, true => @Subsingleton.elim _ (subsingleton_tensor_pushforward_of_preimage_eq_bot M I _
        (by rw [inf_comm]; exact hdisj)) _ _
    | true, false => @Subsingleton.elim _
        (subsingleton_tensor_pushforward_of_preimage_eq_bot M I _ hdisj) _ _
  let Sh : TopCat.Sheaf AddCommGrpCat.{0} X := ⟨(M.obj ⊗ Q).presheaf, (M.obj ⊗ Q).isSheaf⟩
  obtain ⟨t, ht, -⟩ := Sh.existsUnique_gluing' U ⊤ (fun b ↦ (U b).leTop)
    (by rw [iSup_bool_eq, ← hcov]; rfl) loc hcompat
  obtain ⟨s, hs⟩ := I.surjective_tensorRestriction_of_subsingleton_cohomology_one M.obj hvan t
  change Scheme.Modules.Hom.app ρ_res ⊤ s = t at hs
  have hnat : ∀ {A B : X.Opens} (f : A ⟶ B) (x : Γ(M.obj, B)),
      Scheme.Modules.Hom.app ρ_res A (M.obj.presheaf.map f.op x) =
        (M.obj ⊗ Q).presheaf.map f.op (Scheme.Modules.Hom.app ρ_res B x) := fun f x ↦
    ConcreteCategory.congr_hom (((Scheme.Modules.toPresheaf X).map ρ_res).naturality f.op) x
  refine ⟨s, ?_, fun j V hV₂ hVj ↦ ?_⟩
  · have h0 : Scheme.Modules.Hom.app ρ_res U₁ (M.obj.presheaf.map U₁.leTop.op s -
        g • M.obj.presheaf.map (homOfLE hU₁).op (T.gen i)) = 0 := by
      rw [map_sub, hnat U₁.leTop s, hs, show (M.obj ⊗ Q).presheaf.map U₁.leTop.op t = loc true from
        ht true, sub_self]
    have hmem := coord_mem_sections_of_tensorRestriction_eq_zero M I i hU₁ _ h0
    rwa [map_sub, T.coord_smul_map_gen i hU₁ g] at hmem
  · have h2 : Scheme.Modules.Hom.app ρ_res U₂ (M.obj.presheaf.map U₂.leTop.op s) = 0 :=
      (hnat U₂.leTop s).trans (by rw [hs]; exact ht false)
    have hV : Scheme.Modules.Hom.app ρ_res V (M.obj.presheaf.map V.leTop.op s) = 0 := by
      rw [show M.obj.presheaf.map V.leTop.op s = M.obj.presheaf.map (homOfLE hV₂).op
        (M.obj.presheaf.map U₂.leTop.op s) by
        rw [← ConcreteCategory.comp_apply, ← M.obj.presheaf.map_comp]; rfl,
        hnat (homOfLE hV₂), h2, map_zero]
    exact coord_mem_sections_of_tensorRestriction_eq_zero M I j hVj _ hV
private lemma c_app_coord_res_top (M : InvertibleSheaf X)
    (i : (analytifyLineBundle (smoothAnalytificationComparison X d) M).ι) {W : X.Opens}
    (hW : W ≤ (compatibleTrivialization (smoothAnalytificationComparison X d) M).openX i)
    (s : Γ(M.obj, ⊤)) (y : (Opens.map (smoothAnalytificationComparison X d).base).obj W)
    (hy : y.1 ∈ (analytifyLineBundle (smoothAnalytificationComparison X d) M).cover i) :
    ((compatibleTrivialization (smoothAnalytificationComparison X d) M).globalSection s).sec
        i ⟨y.1, hy⟩ = ((smoothAnalytificationComparison X d).c.app (op W)
        ((compatibleTrivialization (smoothAnalytificationComparison X d) M).coord i hW
          (M.obj.presheaf.map W.leTop.op s))).1 y := by
  let T := compatibleTrivialization (smoothAnalytificationComparison X d) M
  rw [T.globalSection_sec]
  have hres := T.c_app_coord_map i hW le_rfl (M.obj.presheaf.map (T.openX i).leTop.op s) y
  rw [← ConcreteCategory.comp_apply, ← M.obj.presheaf.map_comp] at hres; exact hres
private lemma mfderiv_eq_zero_of_mem_pointIdealSheaf_sq (p : X.Analytification ℂ) {W : X.Opens}
    (hpW : p ∈ (Opens.map (smoothAnalytificationComparison X d).base).obj W) {h : Γ(X, W)}
    (hh : let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
      h ∈ (pointIdealSheaf X p ^ 2).sections W) :
    ((smoothAnalytificationComparison X d).c.app (op W) h).1 ⟨p, hpW⟩ = 0 ∧
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ)
        ((smoothAnalytificationComparison X d).c.app (op W) h).1 ⟨p, hpW⟩ = 0 := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
  let ι := smoothAnalytificationComparison X d
  have hpI : p.toScheme ∈ ((pointIdealSheaf X p).support : Set X) := by
    rw [pointIdealSheaf_def, Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl
  refine ⟨evalSection_eq_zero_of_mem_sections (by
      rw [pow_two, Scheme.IdealSheafData.support_mul, sup_idem]; exact hpI)
    (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hpW) hh, ?_⟩
  obtain ⟨_, ⟨W', hW'_aff, rfl⟩, hpW', hW'W'⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hpW W.isOpen
  have hW'W : W' ≤ W := hW'W'; let U : Opens (X.Analytification ℂ) := (Opens.map ι.base).obj W
  let U' : Opens (X.Analytification ℂ) := (Opens.map ι.base).obj W'
  have hpU : p ∈ U := hpW; have hpU' : p ∈ U' := hpW'; have hU'U : U' ≤ U := fun _ hy ↦ hW'W hy
  let evW : Γ(X, W) → U → ℂ := fun f ↦ (ι.c.app (op W) f).1
  let evW' : Γ(X, W') → U' → ℂ := fun f ↦ (ι.c.app (op W') f).1
  have hh' : X.presheaf.map (homOfLE hW'W).op h ∈
      (pointIdealSheaf X p).ideal ⟨W', hW'_aff⟩ * (pointIdealSheaf X p).ideal ⟨W', hW'_aff⟩ := by
    have hsec := (pointIdealSheaf X p ^ 2).map_mem_sections (homOfLE hW'W) hh
    rwa [Scheme.IdealSheafData.sections_eq_ideal _ ⟨W', hW'_aff⟩,
      Scheme.IdealSheafData.ideal_pow, pow_two] at hsec
  have hmdW : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (evW h) ⟨p, hpU⟩ :=
    (ContMDiff.contMDiffAt (x := ⟨p, hpU⟩) (ι.c.app (op W) h).2).mdifferentiableAt (by simp)
  have hmd' : ∀ f : Γ(X, W'), MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (evW' f) ⟨p, hpU'⟩ := fun f ↦
    (ContMDiff.contMDiffAt (x := ⟨p, hpU'⟩) (ι.c.app (op W') f).2).mdifferentiableAt (by simp)
  have hind : ∀ u ∈ (pointIdealSheaf X p).ideal ⟨W', hW'_aff⟩ *
        (pointIdealSheaf X p).ideal ⟨W', hW'_aff⟩,
      evW' u ⟨p, hpU'⟩ = 0 ∧ mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (evW' u) ⟨p, hpU'⟩ = 0 :=
    fun u hu ↦ Submodule.mul_induction_on hu (fun a ha b hb ↦ by
      have h0 : ∀ x ∈ (pointIdealSheaf X p).ideal ⟨W', hW'_aff⟩, evW' x ⟨p, hpU'⟩ = 0 := fun x hx ↦
        evalSection_eq_zero_of_mem_sections hpI
          (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hpU')
          (by rw [Scheme.IdealSheafData.sections_eq_ideal _ ⟨W', hW'_aff⟩]; exact hx)
      have ha0 := h0 a ha; have hb0 := h0 b hb
      have hmul : evW' (a * b) = evW' a * evW' b := funext fun _ ↦ by
        change (ι.c.app (op W') (a * b)).1 _ = _; rw [map_mul]; rfl
      let da : (Fin d → ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (evW' a) ⟨p, hpU'⟩
      let db : (Fin d → ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (evW' b) ⟨p, hpU'⟩
      have hdm : ∀ v : Fin d → ℂ, (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (evW' (a * b)) ⟨p, hpU'⟩) v =
          (evW' a ⟨p, hpU'⟩ • db + evW' b ⟨p, hpU'⟩ • da) v := fun v ↦
        congrArg (fun f : (Fin d → ℂ) →L[ℂ] ℂ ↦ f v) (by
          rw [hmul]; exact ((hmd' a).hasMFDerivAt.mul (hmd' b).hasMFDerivAt).mfderiv)
      exact ⟨by rw [hmul, Pi.mul_apply, ha0, zero_mul], ContinuousLinearMap.ext fun v ↦
        let v' : Fin d → ℂ := v; (hdm v').trans (show _ = (0 : ℂ) by simp [ha0, hb0])⟩)
    (fun u₁ u₂ h₁ h₂ ↦ by
      have hadd : evW' (u₁ + u₂) = evW' u₁ + evW' u₂ := funext fun _ ↦ by
        change (ι.c.app (op W') (u₁ + u₂)).1 _ = _; rw [map_add]; rfl
      let d1 : (Fin d → ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (evW' u₁) ⟨p, hpU'⟩
      let d2 : (Fin d → ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (evW' u₂) ⟨p, hpU'⟩
      have hda : ∀ v : Fin d → ℂ, (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (evW' (u₁ + u₂)) ⟨p, hpU'⟩) v =
          (d1 + d2) v := fun v ↦ congrArg (fun f : (Fin d → ℂ) →L[ℂ] ℂ ↦ f v) (by
        rw [hadd]; exact ((hmd' u₁).hasMFDerivAt.add (hmd' u₂).hasMFDerivAt).mfderiv)
      exact ⟨by rw [hadd, Pi.add_apply, h₁.1, h₂.1, add_zero], ContinuousLinearMap.ext fun v ↦
        let v' : Fin d → ℂ := v
        (hda v').trans (show _ = (0 : ℂ) by simp [show d1 = 0 from h₁.2, show d2 = 0 from h₂.2])⟩)
  have hzero' := (hind _ hh').2
  rw [show evW' (X.presheaf.map (homOfLE hW'W).op h) = evW h ∘ Opens.inclusion hU'U from
      funext fun y ↦ c_app_map_apply (ι := ι) hW'W h y,
    mfderiv_comp (I := 𝓘(ℂ, Fin d → ℂ)) (I' := 𝓘(ℂ, Fin d → ℂ)) (I'' := 𝓘(ℂ))
    (⟨p, hpU'⟩ : U') hmdW ((contMDiff_inclusion (n := ∞) hU'U).contMDiffAt
      (x := ⟨p, hpU'⟩) |>.mdifferentiableAt (by simp))] at hzero'
  exact ContinuousLinearMap.ext fun v ↦ by
    let v' : TangentSpace 𝓘(ℂ, Fin d → ℂ) (⟨p, hpU'⟩ : U') := v
    have hv : (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (evW h) ⟨p, hpU⟩)
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (Opens.inclusion hU'U) ⟨p, hpU'⟩ v') = 0 :=
      congrArg (fun f : TangentSpace 𝓘(ℂ, Fin d → ℂ) (⟨p, hpU'⟩ : U') →L[ℂ] ℂ ↦ f v') hzero'
    rwa [TauCeti.Manifold.mfderiv_inclusion_apply] at hv
private lemma exists_localSmoothChart_at_pt (p : X.Analytification ℂ) :
    ∃ Lc : LocalSmoothChart X d, p ∈ Lc.chart.source := by
  obtain ⟨_, _, V, hV, hpV, e, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := d) (f := X ↘ Spec (.of ℂ)) p.toScheme
  obtain ⟨_, _, _, _, P, hdim⟩ :=
    (isStandardSmoothOfRelativeDimension_globalSections_open hpV e hstd).out
  obtain ⟨q₀, hq₀⟩ : p ∈ Set.range (V.ι.analytificationMap (K := ℂ)) := by
    rw [V.ι.range_analytificationMap_of_isOpenImmersion, Scheme.Opens.opensRange_ι]; exact hpV
  obtain ⟨Lc, -, hp₀⟩ := exists_localSmoothChart_of_submersivePresentation V hV P hdim q₀
  exact ⟨Lc, hq₀ ▸ hp₀⟩
end IdealSheafHelpers
private lemma sup_compl_singleton_eq_top {X : Scheme.{0}} (U : X.Opens) {x : X}
    (hxU : x ∈ U) (hxCl : IsClosed ({x} : Set X)) :
    U ⊔ (⟨({x} : Set X)ᶜ, hxCl.isOpen_compl⟩ : X.Opens) = ⊤ :=
  le_antisymm le_top fun y _ ↦ (em (y = x)).elim (fun h ↦ Or.inl (h ▸ hxU)) Or.inr
/-- Cohomological separation of distinct points `p ≠ q` by `|K_X + m L|` via
`H¹(X, (ω_{X/ℂ} ⊗ L^{⊗ m}) ⊗ I_{p,q}) = 0`, together with Serre GAGA comparison. -/
theorem adjoint_point_separation_pair (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    (L : InvertibleSheaf X) (m : ℕ) {p q : X.Analytification ℂ} (hpq : p ≠ q) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
    let A := adjointSheaf ℂ X L m
    let H := analytifyLineBundle (smoothAnalytificationComparison X d) A
    Subsingleton (Scheme.Modules.Cohomology (A.obj ⊗ (pairIdealSheaf X p q).sheaf) 1) →
      Function.Bijective
        (compatibleTrivialization (smoothAnalytificationComparison X d) A).globalSection ∧
      (∃ s₁ : Γ(A.obj, ⊤),
        p.toScheme ∈ A.obj.nonvanishingLocus s₁ ∧ q.toScheme ∉ A.obj.nonvanishingLocus s₁) ∧
      (∃ s₂ : Γ(A.obj, ⊤),
        q.toScheme ∈ A.obj.nonvanishingLocus s₂ ∧ p.toScheme ∉ A.obj.nonvanishingLocus s₂) ∧
      (∃ σ₁ : HolomorphicSection H, (∀ i (hp : p ∈ H.cover i), σ₁.sec i ⟨p, hp⟩ ≠ 0) ∧
        (∀ j (hq : q ∈ H.cover j), σ₁.sec j ⟨q, hq⟩ = 0)) ∧
      (∀ (ip : H.ι) (hp : p ∈ H.cover ip) (iq : H.ι) (hq : q ∈ H.cover iq),
        let E := analyticPairEvaluationMap X d A p q ip hp iq hq
        SeparatesPair E ∧ ∃ s₁ s₂ : Γ(A.obj, ⊤),
          E.ev1 s₁ = 1 ∧ E.ev2 s₁ = 0 ∧ E.ev1 s₂ = 0 ∧ E.ev2 s₂ = 1 ∧
          (compatibleTrivialization (smoothAnalytificationComparison X d) A).globalSection s₁ ≠
            (compatibleTrivialization (smoothAnalytificationComparison X d) A).globalSection
              s₂) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ)); intro A H hvan
  let T := compatibleTrivialization (smoothAnalytificationComparison X d) A
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X A.obj := A.property
  have hGaga := serre_gaga_holomorphic_sections X d A
  have hsupp_eq : ∀ a b : X.Analytification ℂ, ((pairIdealSheaf X a b).support : Set X) =
      {a.toScheme} ∪ {b.toScheme} := fun a b ↦ by
    rw [pairIdealSheaf_def, Scheme.IdealSheafData.support_mul, Closeds.coe_sup, pointIdealSheaf_def,
      pointIdealSheaf_def, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl
  have hsep_dir : ∀ (a b : X.Analytification ℂ), a ≠ b →
      Subsingleton (Scheme.Modules.Cohomology (A.obj ⊗ (pairIdealSheaf X a b).sheaf) 1) →
      ∀ (ia : H.ι) (ha : a ∈ H.cover ia) (ib : H.ι) (hb : b ∈ H.cover ib), ∃ s : Γ(A.obj, ⊤),
        analyticPointEval X d A a ia ha s = 1 ∧ analyticPointEval X d A b ib hb s = 0 := by
    intro a b hab hvan' ia ha ib hb
    have habS : a.toScheme ≠ b.toScheme := fun h ↦ hab (Scheme.Analytification.toScheme_injective h)
    let U₁ : X.Opens := T.openX ia ⊓ ⟨({b.toScheme} : Set X)ᶜ,
      b.toScheme_mem_closedPoints.isOpen_compl⟩
    let U₂ : X.Opens := ⟨({a.toScheme} : Set X)ᶜ, a.toScheme_mem_closedPoints.isOpen_compl⟩
    have haU₁ : a.toScheme ∈ U₁ := ⟨T.mem_openX ia ha, habS⟩
    have hdisj : (pairIdealSheaf X a b).subschemeι ⁻¹ᵁ (U₁ ⊓ U₂) = ⊥ := by
      ext z; refine ⟨fun hz ↦ ?_, False.elim⟩
      have hsupp : (pairIdealSheaf X a b).subschemeι z ∈ ((pairIdealSheaf X a b).support : Set X) :=
        (pairIdealSheaf X a b).range_subschemeι ▸ ⟨z, rfl⟩
      rw [hsupp_eq a b] at hsupp; exact hsupp.elim hz.2 hz.1.2
    obtain ⟨s, hs1, hs2⟩ := exists_globalSection_congr_mod_ideal A (pairIdealSheaf X a b) hvan'
      U₁ U₂ (sup_compl_singleton_eq_top U₁ haU₁ a.toScheme_mem_closedPoints) hdisj ia inf_le_left 1
    let V : X.Opens := U₂ ⊓ T.openX ib; have hbV : b.toScheme ∈ V := ⟨habS.symm, T.mem_openX ib hb⟩
    refine ⟨s, ?_, (c_app_coord_res_top A ib inf_le_right s ⟨b, hbV⟩ hb).trans
      (evalSection_eq_zero_of_mem_sections (by rw [hsupp_eq]; exact Or.inr rfl)
        (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hbV)
        (hs2 ib V inf_le_left inf_le_right))⟩
    have h0 := evalSection_eq_zero_of_mem_sections (by rw [hsupp_eq]; exact Or.inl rfl)
      (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr haU₁) hs1
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact (c_app_coord_res_top A ia inf_le_left s ⟨a, haU₁⟩ ha).trans h0
  have hvan_qp : Subsingleton (Scheme.Modules.Cohomology (A.obj ⊗ (pairIdealSheaf X q p).sheaf)
      1) := by rwa [show pairIdealSheaf X q p = pairIdealSheaf X p q by
        rw [pairIdealSheaf_def, pairIdealSheaf_def, mul_comm]]
  have hpair : ∀ (ip : H.ι) (hp : p ∈ H.cover ip) (iq : H.ι) (hq : q ∈ H.cover iq),
      let E := analyticPairEvaluationMap X d A p q ip hp iq hq
      SeparatesPair E ∧ ∃ s₁ s₂ : Γ(A.obj, ⊤), E.ev1 s₁ = 1 ∧ E.ev2 s₁ = 0 ∧ E.ev1 s₂ = 0 ∧
        E.ev2 s₂ = 1 ∧ T.globalSection s₁ ≠ T.globalSection s₂ := fun ip hp iq hq ↦ by
    obtain ⟨s₁, hs₁p, hs₁q⟩ := hsep_dir p q hpq hvan ip hp iq hq
    obtain ⟨s₂, hs₂q, hs₂p⟩ := hsep_dir q p hpq.symm hvan_qp iq hq ip hp
    exact ⟨(separatesPair_iff_exists_sections _).mpr ⟨⟨s₁, hs₁p ▸ one_ne_zero, hs₁q⟩,
      ⟨s₂, hs₂p, hs₂q ▸ one_ne_zero⟩⟩, s₁, s₂, hs₁p, hs₁q, hs₂p, hs₂q, fun h ↦ one_ne_zero <|
        hs₁p.symm.trans ((congrArg (analyticPointEval X d A p ip hp) (hGaga.1 h)).trans hs₂p)⟩
  obtain ⟨ip, hp⟩ := H.exists_mem_cover p; obtain ⟨iq, hq⟩ := H.exists_mem_cover q
  obtain ⟨_, s₁, s₂, hs₁p, hs₁q, hs₂p, hs₂q, _⟩ := hpair ip hp iq hq
  simp only [analyticPairEvaluationMap, analyticPointEval_apply] at hs₁p hs₁q hs₂p hs₂q
  have hs₁_alg :
      p.toScheme ∈ A.obj.nonvanishingLocus s₁ ∧ q.toScheme ∉ A.obj.nonvanishingLocus s₁ :=
    ⟨(T.globalSection_sec_ne_zero_iff s₁ ip ⟨p, hp⟩).mp (hs₁p ▸ one_ne_zero),
      fun h ↦ ((T.globalSection_sec_ne_zero_iff s₁ iq ⟨q, hq⟩).mpr h) hs₁q⟩
  exact ⟨hGaga, ⟨s₁, hs₁_alg⟩, ⟨s₂,
    (T.globalSection_sec_ne_zero_iff s₂ iq ⟨q, hq⟩).mp (hs₂q ▸ one_ne_zero),
    fun h ↦ ((T.globalSection_sec_ne_zero_iff s₂ ip ⟨p, hp⟩).mpr h) hs₂p⟩,
    (serre_gaga_separates_points_iff X d A p q).mp ⟨s₁, hs₁_alg.1, hs₁_alg.2⟩, hpair⟩
/-- Cohomological `1`-jet separation at `p` by `|K_X + m L|` via
`H¹(X, (ω_{X/ℂ} ⊗ L^{⊗ m}) ⊗ I_p²) = 0`, together with Serre GAGA comparison. -/
theorem adjoint_oneJet_separation (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    (L : InvertibleSheaf X) (m : ℕ) (p : X.Analytification ℂ) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
    let A := adjointSheaf ℂ X L m
    let H := analytifyLineBundle (smoothAnalytificationComparison X d) A
    let I₂ := pointIdealSheaf X p ^ 2
    Subsingleton (Scheme.Modules.Cohomology (A.obj ⊗ I₂.sheaf) 1) →
      Function.Bijective
        (compatibleTrivialization (smoothAnalytificationComparison X d) A).globalSection ∧
      Function.Surjective (Scheme.Modules.Hom.app
        ((ρ_ A.obj).inv ≫ A.obj ◁
          SheafOfModules.unitToPushforwardObjUnit I₂.subschemeι.toRingCatSheafHom) ⊤) ∧
      (∃ s₀ : Γ(A.obj, ⊤), p.toScheme ∈ A.obj.nonvanishingLocus s₀) ∧
      (∀ (ip : H.ι) (hp : p ∈ H.cover ip),
        let J := analyticOneJetEvaluationMap X d A p ip hp
        SeparatesOneJets J ∧ ∃ s₀ : Γ(A.obj, ⊤), J.val s₀ = 1 ∧ J.diff s₀ = 0 ∧
          ∀ r : Fin d, ∃ sr : Γ(A.obj, ⊤), J.val sr = 0 ∧ J.diff sr = Pi.single r 1 ∧
            (compatibleTrivialization (smoothAnalytificationComparison X d) A).globalSection sr ≠
              (compatibleTrivialization (smoothAnalytificationComparison X d) A).globalSection
                s₀) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ)); intro A H I₂ hvan
  let ι := smoothAnalytificationComparison X d; let T := compatibleTrivialization ι A
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X A.obj := A.property
  let Ash : _root_.SheafOfModules X.ringCatSheaf := A.obj
  have _ : A.obj.IsLocallyFree := inferInstanceAs Ash.IsLocallyFree
  have _ : A.obj.IsFiniteType := inferInstanceAs Ash.IsFiniteType
  have hGaga := serre_gaga_holomorphic_sections X d A
  obtain ⟨Lc, hp_src⟩ := exists_localSmoothChart_at_pt (X := X) (d := d) p
  have hpV : p.toScheme ∈ Lc.V := by
    obtain ⟨q₀, hq₀⟩ := Lc.source_subset_range hp_src
    rw [← hq₀, Scheme.Analytification.toScheme_analytificationMap]; exact q₀.toScheme.2
  have hchart_md := ((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_localSmoothChart
    Lc)).contMDiffAt (Lc.chart.open_source.mem_nhds hp_src)).mdifferentiableAt (by simp)
  have hsymm_md := ((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_localSmoothChart
    Lc)).contMDiffAt (Lc.chart.open_target.mem_nhds (Lc.chart.map_source hp_src))).mdifferentiableAt
    (by simp)
  let D : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Lc.chart p
  let Dinv : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Lc.chart.symm (Lc.chart p)
  have hDinvD : Dinv.comp D = ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
    have hcomp := mfderiv_comp p hsymm_md hchart_md
    have hev : (Lc.chart.symm ∘ Lc.chart) =ᶠ[𝓝 p] id :=
      Filter.eventually_of_mem (Lc.chart.open_source.mem_nhds hp_src) fun _ hz ↦
        Lc.chart.left_inv hz
    rw [hev.mfderiv_eq, mfderiv_id] at hcomp; exact hcomp.symm
  have hjet : ∀ (ip : H.ι) (hp : p ∈ H.cover ip),
      let J := analyticOneJetEvaluationMap X d A p ip hp
      SeparatesOneJets J ∧ ∃ s₀ : Γ(A.obj, ⊤), J.val s₀ = 1 ∧ J.diff s₀ = 0 ∧
        ∀ r : Fin d, ∃ sr : Γ(A.obj, ⊤), J.val sr = 0 ∧ J.diff sr = Pi.single r 1 ∧
          T.globalSection sr ≠ T.globalSection s₀ := by
    intro ip hp; let U₁ : X.Opens := Lc.V ⊓ T.openX ip
    let U₂ : X.Opens := ⟨({p.toScheme} : Set X)ᶜ, p.toScheme_mem_closedPoints.isOpen_compl⟩
    have hpU₁ : p.toScheme ∈ U₁ := ⟨hpV, T.mem_openX ip hp⟩
    have hdisj : I₂.subschemeι ⁻¹ᵁ (U₁ ⊓ U₂) = ⊥ := by
      ext z; refine ⟨fun hz ↦ ?_, False.elim⟩
      have hsupp : I₂.subschemeι z ∈ (I₂.support : Set X) := I₂.range_subschemeι ▸ ⟨z, rfl⟩
      change I₂.subschemeι z ∈ ((pointIdealSheaf X p ^ 2).support : Set X) at hsupp
      rw [pow_two, Scheme.IdealSheafData.support_mul, sup_idem, pointIdealSheaf_def,
        Scheme.IdealSheafData.coe_support_vanishingIdeal] at hsupp; exact hz.2 hsupp
    let W_an : Opens (X.Analytification ℂ) := (Opens.map ι.base).obj U₁
    have hW_le : W_an ≤ H.cover ip := fun _ hy ↦ (T.mem_cover_iff ip).mpr hy.2
    have hlift_jet : ∀ g : Γ(X, U₁), ∃ s : Γ(A.obj, ⊤),
        analyticPointEval X d A p ip hp s = (ι.c.app (op U₁) g).1 ⟨p, hpU₁⟩ ∧
        ∀ k : Fin d, (analyticOneJetEvaluationMap X d A p ip hp).diff s k =
          mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (ι.c.app (op U₁) g).1 ⟨p, hpU₁⟩ (Pi.single k 1) := by
      intro g; obtain ⟨s, hs1, -⟩ := exists_globalSection_congr_mod_ideal A I₂ hvan U₁ U₂
        (sup_compl_singleton_eq_top U₁ hpU₁ p.toScheme_mem_closedPoints) hdisj ip inf_le_right g
      have ⟨hval0, hder0⟩ := mfderiv_eq_zero_of_mem_pointIdealSheaf_sq (d := d) p (W := U₁) hpU₁ hs1
      refine ⟨s, ?_, fun k ↦ ?_⟩
      · rw [analyticPointEval_apply, c_app_coord_res_top A ip inf_le_right s ⟨p, hpU₁⟩ hp]
        rw [map_sub] at hval0; exact sub_eq_zero.mp hval0
      · have hmf_s : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ)
            ((T.globalSection s).sec ip ∘ Opens.inclusion hW_le) ⟨p, hpU₁⟩ =
            mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ((T.globalSection s).sec ip) ⟨p, hp⟩ := by
          rw [mfderiv_comp (⟨p, hpU₁⟩ : W_an)
            (((T.globalSection s).holomorphic ip).contMDiffAt.mdifferentiableAt (by simp))
            ((contMDiff_inclusion (n := ∞) hW_le).contMDiffAt.mdifferentiableAt (by simp))]
          exact ContinuousLinearMap.ext fun v ↦ by
            simp [TauCeti.Manifold.mfderiv_inclusion_apply]; rfl
        let f1 : W_an → ℂ := (T.globalSection s).sec ip ∘ Opens.inclusion hW_le
        let f2 : W_an → ℂ := (ι.c.app (op U₁) g).1; let f12 : W_an → ℂ := (ι.c.app (op U₁)
          (T.coord ip inf_le_right (A.obj.presheaf.map U₁.leTop.op s) - g)).1
        have hd1 : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) f1 ⟨p, hpU₁⟩ :=
          ((((T.globalSection s).holomorphic ip).comp (contMDiff_inclusion hW_le)).contMDiffAt
            (x := (⟨p, hpU₁⟩ : W_an))).mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) f2 ⟨p, hpU₁⟩ :=
          (ContMDiff.contMDiffAt (x := (⟨p, hpU₁⟩ : W_an))
            (ι.c.app (op U₁) g).2).mdifferentiableAt (by simp)
        have heq_sub : f12 =ᶠ[𝓝 (⟨p, hpU₁⟩ : W_an)] (f1 - f2) := Filter.Eventually.of_forall
          fun y ↦ by
            dsimp only [f12, f1, f2, Pi.sub_apply, Function.comp_apply]; rw [map_sub]
            change (ι.c.app (op U₁) _).1 y - (ι.c.app (op U₁) g).1 y = _
            rw [c_app_coord_res_top A ip inf_le_right s y (hW_le y.2)]
        change mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) f12 ⟨p, hpU₁⟩ = 0 at hder0
        rw [((hd1.hasMFDerivAt.sub hd2.hasMFDerivAt).congr_of_eventuallyEq_abuse heq_sub).mfderiv]
          at hder0
        rw [analyticOneJetEvaluationMap_diff, ← hmf_s]
        exact congrArg (fun f : (Fin d → ℂ) →L[ℂ] ℂ ↦ f (Pi.single k 1)) (sub_eq_zero.mp hder0)
    obtain ⟨s₀, hs₀_val, hs₀_diff⟩ := hlift_jet 1
    have hs₀_v : analyticPointEval X d A p ip hp s₀ = 1 := by rw [hs₀_val, map_one]; rfl
    have hs₀_d : (analyticOneJetEvaluationMap X d A p ip hp).diff s₀ = 0 := funext fun k ↦ by
      rw [hs₀_diff k, show (ι.c.app (op U₁) 1).1 = fun _ : W_an ↦ (1 : ℂ) from funext fun _ ↦ by
        rw [map_one]; rfl]; change (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (fun _ : W_an ↦ (1 : ℂ))
        ⟨p, hpU₁⟩) (Pi.single k 1) = 0; rw [mfderiv_const]; rfl
    have hx_coord : ∀ r : Fin d, ∃ s : Γ(A.obj, ⊤), analyticPointEval X d A p ip hp s = 0 ∧
        ∀ k : Fin d, (analyticOneJetEvaluationMap X d A p ip hp).diff s k =
          D (Pi.single k 1) r := fun r ↦ by
      let _ := Scheme.Analytification.globalSectionsAlgebra (K := ℂ) (X := (Lc.V : Scheme.{0}))
      let xV : Γ(X, Lc.V) := Lc.V.topIso.hom (Lc.P.val (Lc.coordEquiv (Sum.inl r)))
      let xU₁ : Γ(X, U₁) := X.presheaf.map (homOfLE inf_le_left).op xV
      let c_r : ℂ := (ι.c.app (op U₁) xU₁).1 ⟨p, hpU₁⟩; let y_r : Γ(X, U₁) := xU₁ -
        X.presheaf.map U₁.leTop.op (Scheme.Modules.baseRingToGlobalSections ℂ X c_r)
      obtain ⟨s, hs_val, hs_diff⟩ := hlift_jet y_r
      have hcr_val : ∀ z : W_an, (ι.c.app (op U₁) (X.presheaf.map U₁.leTop.op
          (Scheme.Modules.baseRingToGlobalSections ℂ X c_r))).1 z = c_r := fun z ↦
        evalSection_baseRing_res z.1 U₁
          (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr z.2) c_r
      have hev_chart : (ι.c.app (op U₁) y_r).1 =ᶠ[𝓝 ⟨p, hpU₁⟩]
          (fun y : W_an ↦ Lc.chart y.1 r - c_r) := by
        filter_upwards [(Lc.chart.open_source.preimage continuous_subtype_val).mem_nhds hp_src]
          with y hy
        rw [map_sub]; refine congrArg₂ (· - ·) ?_ (hcr_val y)
        obtain ⟨q, hq⟩ := Lc.source_subset_range hy
        have hchart_q := Lc.chart_toFun_eq q (hq.symm ▸ hy) r; rw [hq] at hchart_q; rw [hchart_q]
        change (ι.c.app (op U₁) (X.presheaf.map (homOfLE inf_le_left).op xV)).1 y = _
        rw [c_app_map_apply (ι := ι) (inf_le_left : U₁ ≤ Lc.V) xV y]
        change y.1.evalSection Lc.V _ xV = _
        have hqV : (⊤ : (Spec (.of ℂ)).Opens) ≤ q.hom ⁻¹ᵁ (Lc.V.ι ⁻¹ᵁ Lc.V) := by
          rw [Scheme.Opens.ι_preimage_self]; exact le_top
        rw [evalSection_eq_of_eq hq.symm Lc.V _
            (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr (hq.symm ▸ y.2.1)),
          evalSection_analytificationMap Lc.V.ι q Lc.V _ hqV xV]
        have h1 : Lc.V.topIso.hom ≫ Lc.V.ι.app Lc.V =
            (Lc.V : Scheme.{0}).presheaf.map (eqToHom (Scheme.Opens.ι_preimage_self Lc.V)).op := by
          change X.presheaf.map (eqToHom Lc.V.ι_image_top.symm).op ≫
              X.presheaf.map (eqToHom (show Lc.V.ι ''ᵁ (Lc.V.ι ⁻¹ᵁ Lc.V) = Lc.V by simp)).op =
            X.presheaf.map (eqToHom (congrArg (Lc.V.ι ''ᵁ ·)
              (Scheme.Opens.ι_preimage_self Lc.V))).op
          rw [← X.presheaf.map_comp, ← op_comp, eqToHom_trans]
        rw [show Lc.V.ι.app Lc.V xV = _ from
          ConcreteCategory.congr_hom h1 (Lc.P.val (Lc.coordEquiv (Sum.inl r)))]
        exact (Scheme.Analytification.evalSection_res (le_of_eq (Scheme.Opens.ι_preimage_self Lc.V))
          q hqV le_top _).trans (congrArg (fun φ : Γ((Lc.V : Scheme.{0}), ⊤) →+* ℂ ↦
            φ (Lc.P.val (Lc.coordEquiv (Sum.inl r))))
            (Scheme.Analytification.evalSection_top q le_top))
      refine ⟨s, by
          rw [hs_val, map_sub]
          exact (congrArg (c_r - ·) (hcr_val ⟨p, hpU₁⟩)).trans (sub_self c_r),
        fun k ↦ ?_⟩
      have hproj_hf : HasFDerivAt (fun w : Fin d → ℂ ↦ w r - c_r)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) r) (Lc.chart p) := by
        have h := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) r).hasFDerivAt.sub
          (hasFDerivAt_const c_r (Lc.chart p))
        rw [sub_zero] at h; exact h
      have hmf2 : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
          (Lc.chart ∘ (Subtype.val : W_an → X.Analytification ℂ)) ⟨p, hpU₁⟩ = D :=
        ContinuousLinearMap.ext fun v ↦ TauCeti.Manifold.mfderiv_comp_subtype_val_apply
          (I := 𝓘(ℂ, Fin d → ℂ)) (J := 𝓘(ℂ, Fin d → ℂ)) (f := Lc.chart) (x := (⟨p, hpU₁⟩ : W_an)) v
      have hcv_mf : HasMFDerivAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
          (Lc.chart ∘ (Subtype.val : W_an → X.Analytification ℂ)) ⟨p, hpU₁⟩ D := by
        rw [← hmf2]; exact (hchart_md.comp (⟨p, hpU₁⟩ : W_an) (((contMDiff_subtype_val
          (I := 𝓘(ℂ, Fin d → ℂ)) (U := W_an) (n := ∞)).contMDiffAt
          (x := ⟨p, hpU₁⟩)).mdifferentiableAt (by simp))).hasMFDerivAt
      rw [hs_diff k, ((hproj_hf.hasMFDerivAt.comp (⟨p, hpU₁⟩ : W_an)
        hcv_mf).congr_of_eventuallyEq_abuse hev_chart).mfderiv]; rfl
    choose sx hsx_val hsx_diff using hx_coord
    have hcot : ∀ j : Fin d, ∃ sj : Γ(A.obj, ⊤),
        (analyticOneJetEvaluationMap X d A p ip hp).val sj = 0 ∧
        (analyticOneJetEvaluationMap X d A p ip hp).diff sj = Pi.single j 1 ∧
        T.globalSection sj ≠ T.globalSection s₀ := fun j ↦ by
      let sj : Γ(A.obj, ⊤) := ∑ r : Fin d, (Dinv (Pi.single r 1) j) • sx r
      have hval_j : (analyticOneJetEvaluationMap X d A p ip hp).val sj = 0 := by
        change analyticPointEval X d A p ip hp sj = 0; rw [map_sum]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [map_smul, hsx_val r, smul_zero]
      have hdiff_j : (analyticOneJetEvaluationMap X d A p ip hp).diff sj = Pi.single j 1 := by
        ext k; simp only [sj, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          hsx_diff]
        have heval := congrFun (show ∑ r : Fin d, (D (Pi.single k 1) r) • Dinv (Pi.single r 1) =
            Dinv (D (Pi.single k 1)) by
          rw [Finset.sum_congr rfl fun r _ ↦ (map_smul Dinv _ _).symm, ← map_sum]
          congr 1; ext i; simp [Pi.single_apply]) j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
        rw [show Dinv (D (Pi.single k 1)) = Pi.single k 1 from
          congrArg (fun f : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) ↦ f (Pi.single k 1)) hDinvD] at heval
        refine (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans (heval.trans ?_)
        simp only [Pi.single_apply, eq_comm]
      exact ⟨sj, hval_j, hdiff_j, fun h ↦ zero_ne_one <|
        hval_j.symm.trans ((congrArg (analyticPointEval X d A p ip hp) (hGaga.1 h)).trans hs₀_v)⟩
    exact ⟨(separatesOneJets_iff_basepointFree_and_cotangent _).mpr
      ⟨⟨s₀, hs₀_v ▸ one_ne_zero⟩, fun j ↦ by obtain ⟨sj, hv, hd, _⟩ := hcot j; exact ⟨sj, hv, hd⟩⟩,
      s₀, hs₀_v, hs₀_d, hcot⟩
  obtain ⟨ip, hp⟩ := H.exists_mem_cover p; obtain ⟨_, s₀, hs₀_v, _, _⟩ := hjet ip hp
  exact ⟨hGaga, I₂.surjective_tensorRestriction_of_subsingleton_cohomology_one A.obj hvan,
    ⟨s₀, (T.globalSection_sec_ne_zero_iff s₀ ip ⟨p, hp⟩).mp
      ((show (T.globalSection s₀).sec ip ⟨p, hp⟩ = 1 from hs₀_v) ▸ one_ne_zero)⟩, hjet⟩
end AdjointSheafSeparation
end PointAndJetSeparation
/-! ### Section 4: Concrete Projective Space Realizations -/
section ProjectiveSpaceRealizations
noncomputable section ProjectiveLineEffective
private lemma exists_linearForm_separating_projectiveLine
    {p q : (projectiveLine ℂ).Analytification ℂ} (hpq : p ≠ q) :
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)
    ∃ f ∈ 𝒜 1, p.toScheme ∈ Proj.basicOpen 𝒜 f ∧ q.toScheme ∉ Proj.basicOpen 𝒜 f := by
  intro 𝒜
  have hmem : p.toScheme ∈ ⨆ i : Fin 2, Proj.basicOpen 𝒜 (projectiveLine.coord ℂ i) := by
    rw [projectiveLine.iSup_basicOpen_coord_eq_top ℂ]; trivial
  obtain ⟨i, hpi⟩ := Opens.mem_iSup.mp hmem
  by_cases hqi : q.toScheme ∈ Proj.basicOpen 𝒜 (projectiveLine.coord ℂ i)
  · have _ : (projectiveLine.polynomialChartι ℂ i).IsOver (Spec (.of ℂ)) :=
      ⟨by rw [projectiveLine.polynomialChartι_over, specOverSpec_over]⟩
    have hrg := (projectiveLine.polynomialChartι ℂ i).range_analytificationMap_of_isOpenImmersion
      (K := ℂ)
    obtain ⟨p₀, hp₀⟩ : p ∈ Set.range ((projectiveLine.polynomialChartι ℂ i).analytificationMap
        (K := ℂ)) := by rw [hrg, projectiveLine.opensRange_polynomialChartι ℂ i]; exact hpi
    obtain ⟨q₀, hq₀⟩ : q ∈ Set.range ((projectiveLine.polynomialChartι ℂ i).analytificationMap
        (K := ℂ)) := by rw [hrg, projectiveLine.opensRange_polynomialChartι ℂ i]; exact hqi
    let c_q : ℂ := Spec.analytificationEquivAlgHom q₀ Polynomial.X
    let f : _root_.SymmetricAlgebra ℂ (Fin 2 → ℂ) :=
      projectiveLine.coord ℂ i.rev - c_q • projectiveLine.coord ℂ i
    have hf_mem : f ∈ 𝒜 1 := sub_mem (projectiveLine.coord_mem ℂ i.rev)
      (Submodule.smul_mem _ c_q (projectiveLine.coord_mem ℂ i))
    have hpre : projectiveLine.polynomialChartι ℂ i ⁻¹ᵁ Proj.basicOpen 𝒜 f =
        PrimeSpectrum.basicOpen (Polynomial.X - Polynomial.C c_q) := by
      rw [projectiveLine.polynomialChartι_def]
      change Spec.map (projectiveLine.awayEquivPolynomial ℂ i).toRingEquiv.toCommRingCatIso.hom ⁻¹ᵁ
        (projectiveLine.awayι ℂ i ⁻¹ᵁ Proj.basicOpen 𝒜 f) = _
      rw [Proj.awayι_preimage_basicOpen 𝒜 (projectiveLine.coord_mem ℂ i) one_pos hf_mem one_pos,
        SpecMap_preimage_basicOpen]; congr 1
      simp only [RingEquiv.toCommRingCatIso_hom, CommRingCat.hom_ofHom, RingEquiv.coe_toRingHom,
        AlgEquiv.coe_toRingEquiv, HomogeneousLocalization.Away.isLocalizationElem, pow_one]
      rw [projectiveLine.awayEquivPolynomial_mk ℂ i, show f = projectiveLine.coord ℂ i.rev -
          c_q • projectiveLine.coord ℂ i from rfl, map_sub, map_smul,
        projectiveLine.dehomogenize_coord_rev, projectiveLine.dehomogenize_coord_self,
        Algebra.smul_def, Polynomial.algebraMap_eq, mul_one]
    have hmem_iff : ∀ u : (Spec (.of (Polynomial ℂ))).Analytification ℂ,
        ((projectiveLine.polynomialChartι ℂ i).analytificationMap u).toScheme ∈
          Proj.basicOpen 𝒜 f ↔ Spec.analytificationEquivAlgHom u Polynomial.X ≠ c_q := fun u ↦ by
      rw [Scheme.Analytification.toScheme_analytificationMap, ← Scheme.Hom.mem_preimage, hpre]
      obtain ⟨ψ, rfl⟩ :=
        (Spec.analytificationEquivAlgHom (K := ℂ) (A := Polynomial ℂ)).symm.surjective u
      rw [Equiv.apply_symm_apply]; change PrimeSpectrum.comap ψ.toRingHom
        (IsLocalRing.closedPoint ℂ) ∈ PrimeSpectrum.basicOpen (Polynomial.X - Polynomial.C c_q) ↔ _
      rw [PrimeSpectrum.mem_basicOpen]; change ψ (Polynomial.X - Polynomial.C c_q) ∉
        (IsLocalRing.closedPoint ℂ).asIdeal ↔ _
      rw [(Ideal.eq_bot_or_top _).resolve_right (IsLocalRing.closedPoint ℂ).isPrime.ne_top,
        Ideal.mem_bot, map_sub, ← Polynomial.algebraMap_eq, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
    exact ⟨f, hf_mem, hp₀ ▸ (hmem_iff p₀).mpr fun heq ↦ hpq (hp₀.symm.trans <| hq₀ ▸
        congrArg _ (Spec.analytificationEquivAlgHom.injective (Polynomial.algHom_ext heq))),
      hq₀ ▸ fun h ↦ (hmem_iff q₀).mp h rfl⟩
  · exact ⟨projectiveLine.coord ℂ i, projectiveLine.coord_mem ℂ i, hpi, hqi⟩
/-- Unconditional effective adjoint point separation on `ℙ¹_ℂ` for ample `L`,
`m ≥ angehrnSiuPairThreshold 1` (`= 3`), and distinct `p ≠ q`. -/
theorem projectiveLine_adjoint_effective_separation (L : InvertibleSheaf (projectiveLine ℂ))
    (hL : (LineBundleClass.mk L).IsAmple) {m : ℕ} (hm : angehrnSiuPairThreshold 1 ≤ m)
    {p q : (projectiveLine ℂ).Analytification ℂ} (hpq : p ≠ q) :
    let A := adjointSheaf ℂ (projectiveLine ℂ) L m
    let H := analytifyLineBundle (smoothAnalytificationComparison (projectiveLine ℂ) 1) A
    Function.Bijective (compatibleTrivialization
      (smoothAnalytificationComparison (projectiveLine ℂ) 1) A).globalSection ∧
    (∃ s₁ : Γ(A.obj, ⊤),
      p.toScheme ∈ A.obj.nonvanishingLocus s₁ ∧ q.toScheme ∉ A.obj.nonvanishingLocus s₁) ∧
    (∃ s₂ : Γ(A.obj, ⊤),
      q.toScheme ∈ A.obj.nonvanishingLocus s₂ ∧ p.toScheme ∉ A.obj.nonvanishingLocus s₂) ∧
    (∃ σ₁ : HolomorphicSection H, (∀ i (hp : p ∈ H.cover i), σ₁.sec i ⟨p, hp⟩ ≠ 0) ∧
      (∀ j (hq : q ∈ H.cover j), σ₁.sec j ⟨q, hq⟩ = 0)) ∧
    (∀ (ip : H.ι) (hp : p ∈ H.cover ip) (iq : H.ι) (hq : q ∈ H.cover iq),
      SeparatesPair (analyticPairEvaluationMap (projectiveLine ℂ) 1 A p q ip hp iq hq)) := by
  intro A H; let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)
  let _ : SheafOfModules.isInvertible (projectiveLine ℂ) A.obj := A.property
  have hco := Scheme.IsCurveOver.coheight_le_one (X := projectiveLine ℂ) (k := ℂ)
  have _ : Fact (∀ y : projectiveLine ℂ, Order.coheight y ≤ 1) := ⟨hco⟩
  have hdegL : 0 < L.eulerDegree ℂ :=
    LineBundleClass.eulerDegree_mk ℂ L ▸ eulerDegree_pos_of_isAmple_curve ℂ _ hL
  have hdegA : A.eulerDegree ℂ = (m : ℤ) * L.eulerDegree ℂ - 2 := by
    rw [← LineBundleClass.eulerDegree_mk, mk_adjointSheaf, LineBundleClass.eulerDegree_mul ℂ hco,
      canonicalClass_projectiveLine ℂ, LineBundleClass.eulerDegree_mk,
      projectiveLine.eulerDegree_twistingSheaf, ← zpow_natCast, LineBundleClass.eulerDegree_zpow,
      LineBundleClass.eulerDegree_mk]; ring
  have hm3 : 3 ≤ m := by simpa [angehrnSiuPairThreshold_def] using hm
  have hposA : 1 ≤ A.eulerDegree ℂ := by nlinarith
  set n : ℕ := (A.eulerDegree ℂ).toNat; have hn_pos : 0 < n := by omega
  obtain ⟨e⟩ := (projectiveLine.nonempty_iso_twistingSheaf_iff ℂ A (n : ℤ)).mpr
    (Int.toNat_of_nonneg (by omega)).symm
  have hsep_one : ∀ a b : (projectiveLine ℂ).Analytification ℂ, a ≠ b → ∃ s : Γ(A.obj, ⊤),
      a.toScheme ∈ A.obj.nonvanishingLocus s ∧ b.toScheme ∉ A.obj.nonvanishingLocus s := by
    intro a b hab; obtain ⟨f, hf, ha, hb⟩ := exists_linearForm_separating_projectiveLine hab
    let r : 𝒜 n := ⟨f ^ n, by simpa using SetLike.pow_mem_graded n hf⟩
    let t : Γ(Proj.twistingSheaf 𝒜 (n : ℤ), ⊤) := Proj.toTwistingSheaf 𝒜 rfl ⊤ r
    have hloc : (Proj.twistingSheaf 𝒜 (n : ℤ)).nonvanishingLocus t = Proj.basicOpen 𝒜 f :=
      (Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (projectiveLine.coord ℂ)
        (projectiveLine.coord_mem ℂ) (projectiveLine.iSup_basicOpen_coord_eq_top ℂ) n r).trans
        (Proj.basicOpen_pow 𝒜 f n hn_pos)
    exact ⟨e.symm.hom.app ⊤ t, by rwa [Scheme.Modules.nonvanishingLocus_hom_app e.symm t, hloc],
      by rwa [Scheme.Modules.nonvanishingLocus_hom_app e.symm t, hloc]⟩
  obtain ⟨s₁, hs₁p, hs₁q⟩ := hsep_one p q hpq; obtain ⟨s₂, hs₂q, hs₂p⟩ := hsep_one q p hpq.symm
  let T := compatibleTrivialization (smoothAnalytificationComparison (projectiveLine ℂ) 1) A
  refine ⟨serre_gaga_holomorphic_sections (projectiveLine ℂ) 1 A, ⟨s₁, hs₁p, hs₁q⟩,
    ⟨s₂, hs₂q, hs₂p⟩,
    (serre_gaga_separates_points_iff (projectiveLine ℂ) 1 A p q).mp ⟨s₁, hs₁p, hs₁q⟩,
    fun ip hp iq hq ↦ (separatesPair_iff_exists_sections _).mpr ⟨⟨s₁,
      (T.globalSection_sec_ne_zero_iff s₁ ip ⟨p, hp⟩).mpr hs₁p,
      by by_contra h; exact hs₁q ((T.globalSection_sec_ne_zero_iff s₁ iq ⟨q, hq⟩).mp h)⟩,
      ⟨s₂, by by_contra h; exact hs₂p ((T.globalSection_sec_ne_zero_iff s₂ ip ⟨p, hp⟩).mp h),
      (T.globalSection_sec_ne_zero_iff s₂ iq ⟨q, hq⟩).mpr hs₂q⟩⟩⟩
end ProjectiveLineEffective
/-- Degree-`n` homogeneous polynomials in `d + 1` complex variables modeling `H⁰(ℙ^d_ℂ, O(n))`. -/
def homogeneousPolySpace (d n : ℕ) : Submodule ℂ (MvPolynomial (Fin (d + 1)) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ n
/-- Definitional unfolding of `homogeneousPolySpace`. -/
theorem homogeneousPolySpace_def (d n : ℕ) :
    homogeneousPolySpace d n = MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ n := by rfl
/-- Membership in `homogeneousPolySpace d n` is homogeneity of degree `n`. -/
@[simp] theorem mem_homogeneousPolySpace_iff (d n : ℕ) (p : MvPolynomial (Fin (d + 1)) ℂ) :
    p ∈ homogeneousPolySpace d n ↔ p.IsHomogeneous n := MvPolynomial.mem_homogeneousSubmodule n p
/-- Two-point evaluation map on `homogeneousPolySpace d n` at `u, v : Fin (d + 1) → ℂ`. -/
noncomputable def projPairEvaluationMap (d n : ℕ) (u v : Fin (d + 1) → ℂ) :
    PairEvaluationMap ℂ (homogeneousPolySpace d n) where
  ev1 := (MvPolynomial.aeval u).toLinearMap.comp (homogeneousPolySpace d n).subtype
  ev2 := (MvPolynomial.aeval v).toLinearMap.comp (homogeneousPolySpace d n).subtype
/-- Evaluation of `projPairEvaluationMap` at the first point. -/
@[simp] theorem projPairEvaluationMap_ev1 (d n : ℕ) (u v : Fin (d + 1) → ℂ)
    (p : homogeneousPolySpace d n) : (projPairEvaluationMap d n u v).ev1 p =
      MvPolynomial.aeval u p.1 := by rfl
/-- Evaluation of `projPairEvaluationMap` at the second point. -/
@[simp] theorem projPairEvaluationMap_ev2 (d n : ℕ) (u v : Fin (d + 1) → ℂ)
    (p : homogeneousPolySpace d n) : (projPairEvaluationMap d n u v).ev2 p =
      MvPolynomial.aeval v p.1 := by rfl
private lemma exists_cross_ne_zero_of_not_collinear {d : ℕ} {u v : Fin (d + 1) → ℂ}
    (hv : v ≠ 0) (hnc : ∀ c : ℂ, u ≠ c • v) : ∃ i j : Fin (d + 1), u i * v j - u j * v i ≠ 0 := by
  by_contra hall; push Not at hall
  obtain ⟨j, hj⟩ : ∃ j : Fin (d + 1), v j ≠ 0 := by
    by_contra h0; push Not at h0; exact hv (funext h0)
  refine hnc (u j * (v j)⁻¹) (funext fun i ↦ ?_)
  have heq : u i * v j = u j * v i := sub_eq_zero.mp (hall i j)
  simp only [Pi.smul_apply, smul_eq_mul]
  calc u i = (u i * v j) * (v j)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hj, mul_one]
    _ = u j * (v j)⁻¹ * v i := by rw [heq]; ring
/-- **Unconditional Projective-Space Adjoint Point Separation**: for `d ≥ 1` and
`m ≥ angehrnSiuPairThreshold d`, `|K_{ℙ^d} + m H| = |O(m - d - 1)|` separates `u, v`. -/
theorem projSpace_adjoint_separates_pair {d m : ℕ} (hd : 1 ≤ d) (hm : angehrnSiuPairThreshold d ≤ m)
    {u v : Fin (d + 1) → ℂ} (hv : v ≠ 0) (hnc : ∀ c : ℂ, u ≠ c • v) :
    SeparatesPair (projPairEvaluationMap d (m - (d + 1)) u v) := by
  have hm_fuj : d + 2 ≤ m := fujitaSeparationThreshold_def d ▸
    le_trans (fujitaSeparationThreshold_le_angehrnSiuPairThreshold hd) hm
  set n : ℕ := m - (d + 1); obtain ⟨i, j, hdet⟩ := exists_cross_ne_zero_of_not_collinear hv hnc
  rw [separatesPair_iff_exists_sections]
  have hlin : ∀ (a b : ℂ) (k l : Fin (d + 1)),
      (MvPolynomial.C a * MvPolynomial.X k - MvPolynomial.C b * MvPolynomial.X l).IsHomogeneous 1 :=
    fun a b k l ↦ by simpa only [zero_add] using ((MvPolynomial.isHomogeneous_C (Fin (d + 1))
      a).mul (MvPolynomial.isHomogeneous_X ℂ k)).sub ((MvPolynomial.isHomogeneous_C (Fin (d + 1))
      b).mul (MvPolynomial.isHomogeneous_X ℂ l))
  have hev : ∀ (w : Fin (d + 1) → ℂ) (a b : ℂ) (k l : Fin (d + 1)), MvPolynomial.aeval w
      ((MvPolynomial.C a * MvPolynomial.X k - MvPolynomial.C b * MvPolynomial.X l) ^ n) =
      (a * w k - b * w l) ^ n := fun _ _ _ _ _ ↦ by
    simp [map_pow, map_sub, map_mul, MvPolynomial.aeval_X]
  let p₁ : homogeneousPolySpace d n :=
    ⟨(MvPolynomial.C (v j) * MvPolynomial.X i - MvPolynomial.C (v i) * MvPolynomial.X j) ^ n,
      (mem_homogeneousPolySpace_iff d n _).mpr (by simpa using (hlin (v j) (v i) i j).pow n)⟩
  let p₂ : homogeneousPolySpace d n :=
    ⟨(MvPolynomial.C (u i) * MvPolynomial.X j - MvPolynomial.C (u j) * MvPolynomial.X i) ^ n,
      (mem_homogeneousPolySpace_iff d n _).mpr (by simpa using (hlin (u i) (u j) j i).pow n)⟩
  refine ⟨⟨p₁, ?_, ?_⟩, ⟨p₂, ?_, ?_⟩⟩
  · rw [projPairEvaluationMap_ev1, hev]; exact pow_ne_zero n fun h ↦ hdet (by linear_combination h)
  · rw [projPairEvaluationMap_ev2, hev, mul_comm (v j), sub_self]; exact zero_pow (by omega)
  · rw [projPairEvaluationMap_ev1, hev, mul_comm (u i), sub_self]; exact zero_pow (by omega)
  · rw [projPairEvaluationMap_ev2, hev]; exact pow_ne_zero n fun h ↦ hdet (by linear_combination h)
/-- Affine-chart `1`-jet evaluation map on `homogeneousPolySpace d n` at `[1 : a]`. -/
noncomputable def projOneJetEvaluationMap (d n : ℕ) (a : Fin d → ℂ) :
    OneJetEvaluationMap ℂ (homogeneousPolySpace d n) d where
  val := (MvPolynomial.aeval (Fin.cons 1 a)).toLinearMap.comp (homogeneousPolySpace d n).subtype
  diff := LinearMap.pi fun i : Fin d ↦ ((MvPolynomial.aeval (Fin.cons 1 a)).toLinearMap.comp
    (MvPolynomial.pderiv i.succ).toLinearMap).comp (homogeneousPolySpace d n).subtype
/-- Value evaluation formula for `projOneJetEvaluationMap`. -/
@[simp] theorem projOneJetEvaluationMap_val (d n : ℕ) (a : Fin d → ℂ)
    (p : homogeneousPolySpace d n) : (projOneJetEvaluationMap d n a).val p =
      MvPolynomial.aeval (Fin.cons 1 a) p.1 := by rfl
/-- Differential evaluation formula for `projOneJetEvaluationMap`. -/
@[simp] theorem projOneJetEvaluationMap_diff (d n : ℕ) (a : Fin d → ℂ)
    (p : homogeneousPolySpace d n) (i : Fin d) : (projOneJetEvaluationMap d n a).diff p i =
      MvPolynomial.aeval (Fin.cons 1 a) (MvPolynomial.pderiv i.succ p.1) := by rfl
/-- Unconditional projective-space adjoint `1`-jet separation for `d ≥ 1` and
`m ≥ angehrnSiuOneJetThreshold d`. -/
theorem projSpace_adjoint_separates_oneJets {d m : ℕ} (hd : 1 ≤ d)
    (hm : angehrnSiuOneJetThreshold d ≤ m) (a : Fin d → ℂ) :
    SeparatesOneJets (projOneJetEvaluationMap d (m - (d + 1)) a) := by
  have hm_fuj : d + 2 ≤ m := fujitaSeparationThreshold_def d ▸
    le_trans (fujitaSeparationThreshold_le_angehrnSiuOneJetThreshold hd) hm
  set n : ℕ := m - (d + 1); rw [separatesOneJets_iff_basepointFree_and_cotangent]
  let s₀ : homogeneousPolySpace d n := ⟨MvPolynomial.X 0 ^ n,
    (mem_homogeneousPolySpace_iff d n _).mpr
      (by simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (d + 1))).pow n)⟩
  refine ⟨⟨s₀, by simp [s₀]⟩, fun i ↦ ?_⟩
  have hlin_hom :
      (MvPolynomial.X i.succ - MvPolynomial.C (a i) * MvPolynomial.X 0).IsHomogeneous 1 := by
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_X ℂ (i.succ : Fin (d + 1))).sub
      ((MvPolynomial.isHomogeneous_C (Fin (d + 1)) (a i)).mul
        (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (d + 1))))
  let si : homogeneousPolySpace d n :=
    ⟨MvPolynomial.X 0 ^ (n - 1) * (MvPolynomial.X i.succ - MvPolynomial.C (a i) * MvPolynomial.X 0),
      (mem_homogeneousPolySpace_iff d n _).mpr <| by simpa [show n - 1 + 1 = n by omega] using
        ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin (d + 1))).pow (n - 1)).mul hlin_hom⟩
  refine ⟨si, by simp [si], funext fun j ↦ ?_⟩; rw [projOneJetEvaluationMap_diff]
  have hp0 : MvPolynomial.pderiv j.succ (MvPolynomial.X (0 : Fin (d + 1)) ^ (n - 1) :
      MvPolynomial (Fin (d + 1)) ℂ) = 0 := by rw [Derivation.leibniz_pow,
    MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j).symm, smul_zero, nsmul_zero]
  have hplin : MvPolynomial.pderiv j.succ (MvPolynomial.X i.succ -
      MvPolynomial.C (a i) * MvPolynomial.X 0) = if i = j then 1 else 0 := by
    rw [map_sub, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j).symm,
      mul_zero, sub_zero]
    by_cases hij : i = j
    · subst hij; simp
    · rw [MvPolynomial.pderiv_X_of_ne (fun h ↦ hij (Fin.succ_injective _ h))]; simp [hij]
  rw [show MvPolynomial.pderiv j.succ si.1 = MvPolynomial.X 0 ^ (n - 1) * (if i = j then 1 else 0)
      from by change MvPolynomial.pderiv j.succ (_ * _) = _; rw [Derivation.leibniz, hp0, hplin,
        smul_zero, add_zero, smul_eq_mul, mul_comm],
    map_mul, map_pow, MvPolynomial.aeval_X, Fin.cons_zero, one_pow, one_mul]
  by_cases hij : i = j <;> simp [hij]
/-- Concrete evaluation table of the Angehrn–Siu and Fujita effective thresholds (`d = 1, 2, 3`). -/
theorem angehrnSiu_threshold_table :
    (angehrnSiuBasepointThreshold 1 = 2 ∧ angehrnSiuOneJetThreshold 1 = 3 ∧
      angehrnSiuPairThreshold 1 = 3 ∧ fujitaBasepointThreshold 1 = 2 ∧
      fujitaSeparationThreshold 1 = 3) ∧ (angehrnSiuBasepointThreshold 2 = 4 ∧
      angehrnSiuOneJetThreshold 2 = 6 ∧ angehrnSiuPairThreshold 2 = 7) ∧
    (angehrnSiuBasepointThreshold 3 = 7 ∧ angehrnSiuOneJetThreshold 3 = 10 ∧
      angehrnSiuPairThreshold 3 = 13) := by repeat' constructor
end ProjectiveSpaceRealizations
/-! ### Section 5: Drop-One Sharpness Counterexamples -/
section SharpnessCounterexamples
/-- On `𝔸¹_ℂ`, `Complex.exp` is entire holomorphic yet not equal to any `p ∈ ℂ[z]`. -/
theorem affineLine_exp_not_polynomial :
    Differentiable ℂ Complex.exp ∧
      ∀ p : Polynomial ℂ, ∃ z : ℂ, Complex.exp z ≠ Polynomial.aeval z p := by
  refine ⟨Complex.differentiable_exp, fun p ↦ ?_⟩; by_contra hall; push Not at hall
  set C : ℝ := ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖
  have hbound : ∀ x : ℝ, 1 ≤ x → Real.exp x ≤ C * x ^ p.natDegree := fun x hx ↦ by
    rw [show Real.exp x = ‖Complex.exp (x : ℂ)‖ by rw [Complex.norm_exp, Complex.ofReal_re],
      hall (x : ℂ), Polynomial.aeval_eq_sum_range]
    calc ‖∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • (x : ℂ) ^ i‖
        ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i • (x : ℂ) ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ * x ^ i := Finset.sum_congr rfl fun _ _
          ↦ by rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ * x ^ p.natDegree := Finset.sum_le_sum
          fun i hi ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)
      _ = C * x ^ p.natDegree := (Finset.sum_mul ..).symm
  have hgt : ∀ᶠ x : ℝ in Filter.atTop, C < Real.exp x / x ^ p.natDegree :=
    (Filter.tendsto_atTop.mp (Real.tendsto_exp_div_pow_atTop p.natDegree) (C + 1)).mono
      fun _ h ↦ by linarith
  obtain ⟨x, hx_gt, hx1⟩ := (hgt.and (Filter.eventually_ge_atTop (1 : ℝ))).exists
  have := (div_le_iff₀ (pow_pos (by linarith) _)).mpr (hbound x hx1); linarith
/-- On `ℙ^d_ℂ`, degree-`0` forms fail pair and `1`-jet separation, and `h⁰(O(-1)) = 0`. -/
theorem projSpace_adjoint_not_separates_at_fujita_basepoint {d : ℕ} (hd : 1 ≤ d)
    (u v : Fin (d + 1) → ℂ) (a : Fin d → ℂ) :
    ¬ SeparatesPair (projPairEvaluationMap d 0 u v) ∧
      ¬ SeparatesOneJets (projOneJetEvaluationMap d 0 a) ∧ LineBundleClass.cohomologyFinrank ℂ 0
        (LineBundleClass.projTwistingClass ℂ (Fin (d + 1) → ℂ) (-1)) = 0 := by
  have hconst : ∀ p : homogeneousPolySpace d 0, ∃ c : ℂ, p.1 = MvPolynomial.C c := fun p ↦ by
    refine ⟨p.1.coeff 0, MvPolynomial.ext p.1 _ fun s ↦ ?_⟩; rw [MvPolynomial.coeff_C]
    by_cases hs : s = 0
    · subst hs; simp
    · simp only [Ne.symm hs, ↓reduceIte]; by_contra hne
      have hdeg : ∑ i ∈ s.support, s i = 0 := by simpa [Finsupp.weight_apply, Finsupp.sum] using
        ((mem_homogeneousPolySpace_iff d 0 p.1).mp p.2) hne
      exact hs (Finsupp.ext fun i ↦ if hi : i ∈ s.support then
        Finset.sum_eq_zero_iff.mp hdeg i hi else Finsupp.notMem_support_iff.mp hi)
  refine ⟨fun hsep ↦ by
      obtain ⟨p, hp⟩ := hsep (1, 0); obtain ⟨c, hc⟩ := hconst p
      rw [PairEvaluationMap.toProdMap_apply, projPairEvaluationMap_ev1, projPairEvaluationMap_ev2,
        hc, MvPolynomial.aeval_C, MvPolynomial.aeval_C, Prod.mk.injEq] at hp
      exact one_ne_zero (hp.1.symm.trans hp.2),
    fun hjet ↦ by
      obtain ⟨p, hp⟩ := hjet (0, Pi.single ⟨0, hd⟩ 1); obtain ⟨c, hc⟩ := hconst p
      rw [OneJetEvaluationMap.toJetMap_apply, Prod.mk.injEq] at hp; have h0 := congrFun hp.2 ⟨0, hd⟩
      rw [projOneJetEvaluationMap_diff, hc, MvPolynomial.pderiv_C, map_zero,
        Pi.single_eq_same] at h0; exact zero_ne_one h0,
    by have : Nontrivial (Fin (d + 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
       have _ := TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg
         (by norm_num : (-1 : ℤ) < 0) (Pi.basisFun ℂ (Fin (d + 1)))
       rw [LineBundleClass.projTwistingClass_def, LineBundleClass.cohomologyFinrank_mk]
       exact Module.finrank_zero_of_subsingleton⟩
end SharpnessCounterexamples
end PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume
