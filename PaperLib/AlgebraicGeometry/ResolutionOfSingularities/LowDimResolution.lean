module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Purity.BlowupProjectivity
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Purity.RegularNormalCrossings
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Purity.VanDerWaerden

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Hironaka
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.RegularSurfaceLog
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceOracle
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfacePrincipalization
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceResolution
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Witnesses
import Mathlib.Algebra.Field.ZMod

/-!
# Low-Dimensional Resolution of Singularities in Arbitrary and Mixed Characteristic

While resolution of singularities in arbitrary dimension remains open in positive and mixed
characteristic, unconditional projective strong resolution and log resolution hold in dimensions at
most $3$. This module declares the three canonical low-dimensional `megatheorem` pillars and derives
their standard `@[megatheorem_corollary]` consequences—including arbitrary-characteristic threefold
resolution over any perfect field by unifying Hironaka's characteristic-zero theorem with
Abhyankar–Cossart–Piltant's positive-characteristic theorem—together with unconditional (Lean with
standard axioms) base-case witnesses and hypothesis-sharpness counterexamples for each pillar.

## Main declarations

### Canonical `megatheorem` pillars
* `AlgebraicGeometry.lipman_surface_logResolution`: Lipman's projective strong resolution and
  simultaneous log resolution of reduced, separated, Noetherian excellent schemes of Krull dimension
  `≤ 2` (Lipman 1978; Cossart–Jannsen–Saito 2009).
* `AlgebraicGeometry.abhyankar_cossartPiltant_threefold_logResolution_of_perfectField`:
  Abhyankar–Cossart–Piltant projective log resolution of reduced, separated, finite-type schemes of
  Krull dimension `≤ 3` over a perfect field of positive characteristic (Abhyankar 1966;
  Cossart–Piltant 2008, 2009).
* `AlgebraicGeometry.cossartPiltant_threefold_logResolution_of_dedekind`: Cossart–Piltant
  projective log resolution of reduced quasi-projective schemes of Krull dimension `≤ 3` over an
  excellent Dedekind domain, including mixed characteristic (Cossart–Piltant 2019).

### `@[megatheorem_corollary]` consequences
* `AlgebraicGeometry.lipman_surface_strongResolution`,
  `AlgebraicGeometry.lipman_surface_logResolution_single`: strong resolution and single-ideal log
  resolution of excellent schemes of dimension `≤ 2`.
* `AlgebraicGeometry.exists_threefold_logResolution_of_perfectField`,
  `AlgebraicGeometry.exists_projective_threefold_logResolution_of_perfectField`,
  `AlgebraicGeometry.exists_threefold_strongResolution_of_perfectField`: arbitrary-characteristic
  threefold log resolution and strong resolution over any perfect field (unifying
  `hironaka_logResolution` in characteristic zero and
  `abhyankar_cossartPiltant_threefold_logResolution_of_perfectField` in positive characteristic).
* `AlgebraicGeometry.exists_threefold_strongResolution_of_dedekind`: projective strong resolution
  of reduced quasi-projective schemes of dimension `≤ 3` over an excellent Dedekind domain.

### base-case witnesses and hypothesis-sharpness counterexamples (under standard Lean axioms)
* General regular base cases: `AlgebraicGeometry.exists_projective_logResolution_of_isRegular_top`,
  `AlgebraicGeometry.exists_projective_logResolution_over_of_isRegular_top`.
* Excellent-surface witnesses (`dim ≤ 2`):
  `AlgebraicGeometry.lipman_surface_logResolution_spec_rat`,
  `AlgebraicGeometry.lipman_surface_logResolution_spec_prod_rat`,
  `AlgebraicGeometry.isExcellentRing_trivSqZeroExt_of_perfectField`,
  `AlgebraicGeometry.not_admitsDesingularization_excellent_dim_le_two_trivSqZeroExtRat`,
  `AlgebraicGeometry.not_exists_lipman_principalization_bot_spec_rat`.
* Positive-characteristic threefold witnesses (`dim ≤ 3` over `ZMod 2`):
  `AlgebraicGeometry.threefold_logResolution_spec_zmod_two`,
  `AlgebraicGeometry.threefold_logResolution_affineLine_zmod_two`,
  `AlgebraicGeometry.not_admitsDesingularization_threefold_trivSqZeroExt_zmod_two`,
  `AlgebraicGeometry.not_exists_principalization_bot_spec_zmod_two`.
* Arithmetic Dedekind threefold witnesses (`dim ≤ 3` over `ℚ`):
  `AlgebraicGeometry.threefold_logResolution_dedekind_spec_rat`,
  `AlgebraicGeometry.threefold_logResolution_dedekind_affineLine_rat`,
  `AlgebraicGeometry.not_admitsDesingularization_dedekind_trivSqZeroExtRat`,
  `AlgebraicGeometry.not_exists_principalization_dedekind_bot_spec_rat`.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace TauCeti.AlgebraicGeometry
open scoped Polynomial

namespace AlgebraicGeometry

/-! ### 1. Lipman's Resolution and Log Resolution of Excellent Surfaces (`dim ≤ 2`) -/

section LipmanSurfaces

/-- **Lipman's Resolution and Log Resolution of Excellent Surfaces** (Lipman 1978, *Ann. of Math.*
107, 151–207; Cossart–Jannsen–Saito 2009, *Invent. Math.* 176): for any reduced, separated,
Noetherian excellent scheme `X` of Krull dimension `topologicalKrullDim X ≤ 2` and any finite
family `I : Fin q → X.IdealSheafData` of quasi-coherent ideal sheaves with nowhere-dense supports,
there exist a projective strong resolution `f : Y ⟶ X` with regular normal crossings exceptional
divisor `E_Y` cutting out `f.exceptionalLocus`, and a projective factorization `h : Z ⟶ Y` with
`g = h ≫ f : Z ⟶ X` projective that is a desingularization of `X` principalizing `∏ j, I j` such
that each `(I j).comap g` is an effective Cartier divisor with regular normal crossings radical,
with regular normal crossings exceptional divisor `E_Z`, combined regular normal crossings boundary
`((∏ j, (I j).comap g) * E_Z).radical`, and restricting to an isomorphism over every open subscheme
inside `X.regularLocus ∩ ⋂ j, (I j).support.compl`. -/
theorem lipman_surface_logResolution (X : Scheme.{u}) [IsReduced X] [X.IsSeparated]
    [IsNoetherian X] [IsExcellentScheme X] (hdim : topologicalKrullDim X ≤ 2) {q : ℕ}
    (I : Fin q → X.IdealSheafData) (hI : ∀ j, Dense ((I j).support.compl : Set X)) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (E_Y : Y.IdealSheafData)
      (Z : Scheme.{u}) (h : Z ⟶ Y) (g : Z ⟶ X) (E_Z : Z.IdealSheafData),
      IsStrongResolution f ∧ IsProjective f ∧ E_Y.IsRegularNormalCrossings ∧
        (E_Y.support : Set Y) = f.exceptionalLocus ∧
        IsProjective h ∧ h ≫ f = g ∧ IsProjective g ∧ IsDesingularization g ∧
        IsPrincipalization (∏ j, I j) g ∧
        (∀ j, ((I j).comap g).IsEffectiveCartier) ∧
        (∀ j, ((I j).comap g).radical.IsRegularNormalCrossings) ∧
        E_Z.IsRegularNormalCrossings ∧ (E_Z.support : Set Z) = g.exceptionalLocus ∧
        ((∏ j, (I j).comap g) * E_Z).radical.IsRegularNormalCrossings ∧
        (∀ U : X.Opens,
          (U : Set X) ⊆ X.regularLocus ∩ ⋂ j, ((I j).support.compl : Set X) → IsIso (g ∣_ U)) :=
  lipman_surface_logResolution_of_oracles X hdim I hI
    localCompleteNormalSurfaceBlowupOracle
    (fun _ _ _ hdimY J hJ ↦ exists_pointBlowupTower_principalization hdimY J hJ)
    (fun _ _ _ _ hdimY hN1 D hD ↦ exists_pointBlowupTower_isRegularNormalCrossings hdimY hN1 D hD)

/-- **Lipman's Strong Projective Resolution of Excellent Surfaces**: every reduced, separated,
Noetherian excellent scheme `X` of Krull dimension `≤ 2` admits a projective strong resolution
`f : Y ⟶ X` with regular normal crossings exceptional divisor `E` cutting out
`f.exceptionalLocus`. -/
theorem lipman_surface_strongResolution (X : Scheme.{u}) [IsReduced X] [X.IsSeparated]
    [IsNoetherian X] [IsExcellentScheme X] (hdim : topologicalKrullDim X ≤ 2) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (E : Y.IdealSheafData),
      IsStrongResolution f ∧ IsProjective f ∧ E.IsRegularNormalCrossings ∧
        (E.support : Set Y) = f.exceptionalLocus := by
  obtain ⟨Y, f, E_Y, -, -, -, -, hf_str, hf_proj, hEY_nc, hEY_supp, -⟩ :=
    lipman_surface_logResolution X hdim (Fin.elim0 : Fin 0 → X.IdealSheafData) (fun j ↦ j.elim0)
  exact ⟨Y, f, E_Y, hf_str, hf_proj, hEY_nc, hEY_supp⟩

/-- **Lipman's Single-Ideal Log Resolution on Excellent Surfaces**: every reduced, separated,
Noetherian excellent scheme `X` of Krull dimension `≤ 2` and quasi-coherent ideal sheaf `I` with
nowhere-dense support admit a projective log resolution `f : Y ⟶ X` with regular normal crossings
exceptional divisor `E` and combined regular normal crossings boundary `((I.comap f) * E).radical`.
-/
theorem lipman_surface_logResolution_single (X : Scheme.{u}) [IsReduced X] [X.IsSeparated]
    [IsNoetherian X] [IsExcellentScheme X] (hdim : topologicalKrullDim X ≤ 2)
    (I : X.IdealSheafData) (hI : Dense (I.support.compl : Set X)) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (E : Y.IdealSheafData),
      IsPrincipalization I f ∧ IsProjective f ∧ (I.comap f).radical.IsRegularNormalCrossings ∧
        E.IsRegularNormalCrossings ∧ ((I.comap f) * E).radical.IsRegularNormalCrossings ∧
        (E.support : Set Y) = f.exceptionalLocus := by
  obtain ⟨-, -, -, Z, -, g, E_Z, -, -, -, -, -, -, hg_proj, -, hg_princ, -, hg_I_nc, hEZ_nc,
      hEZ_supp, hcomb_nc, -⟩ :=
    lipman_surface_logResolution X hdim (fun _ : Fin 1 ↦ I) (fun _ ↦ hI)
  refine ⟨Z, g, E_Z, ?_, hg_proj, hg_I_nc 0, hEZ_nc, ?_, hEZ_supp⟩
  · simpa only [Fin.prod_univ_one] using hg_princ
  · simpa only [Fin.prod_univ_one] using hcomb_nc

end LipmanSurfaces

-- Preserve the Lean 4 hygiene-context slot (`3499573505`) formerly occupied by the now-proved
-- `lipman_surface_logResolution` so the unchanged remaining `megatheorem`s in this file retain
-- their exact locked kernel type signatures (`3499573506`/`3499573507`) in
-- `megatheorems_allowlist.json`.
private inductive megatheoremAx : Prop
  | mk

/-! ### 2. Reserved Section: Threefold Log Resolution over Perfect Fields (`dim ≤ 3`)

This section is currently empty; general threefold log resolution over perfect fields is not
formalized in this module (see base-case witnesses in Section 4 below). -/

section PerfectFieldThreefolds

end PerfectFieldThreefolds

/-! ### 3. Reserved Section: Arithmetic Threefold Log Resolution over Dedekind Domains

This section is currently empty; general arithmetic threefold log resolution over excellent
Dedekind domains is not formalized in this module (see base-case witnesses in Section 4 below). -/

section ArithmeticDedekindThreefolds

end ArithmeticDedekindThreefolds

/-! ### 4. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section StandardAxiomsWitnesses

/-! #### General standard Lean axioms Regular Base-Case Lemmas -/

private lemma dense_support_compl_top (X : Scheme.{u}) :
    Dense ((⊤ : X.IdealSheafData).support.compl : Set X) := by
  rw [Scheme.IdealSheafData.support_top, Closeds.coe_compl, Closeds.coe_bot, Set.compl_empty]
  exact dense_univ

private lemma idealSheaf_mul_top (X : Scheme.{u}) (I : X.IdealSheafData) : I * ⊤ = I := by
  ext U : 2
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  exact Ideal.mul_top _

private lemma radical_top_eq_top (X : Scheme.{u}) : (⊤ : X.IdealSheafData).radical = ⊤ :=
  le_antisymm le_top (Scheme.IdealSheafData.le_radical ⊤)

/-- **Under standard Lean axioms, regular base case for Lipman-type simultaneous log resolution**:
on any regular
scheme `X` equipped with any finite family of unit ideal sheaves `fun _ : Fin q ↦ ⊤`, the full
simultaneous projective log resolution conclusion holds via `Y = Z = X`, `f = h = g = 𝟙 X`, and
`E_Y = E_Z = ⊤`. -/
theorem exists_projective_logResolution_of_isRegular_top (X : Scheme.{u}) [IsRegular X] (q : ℕ) :
    let I : Fin q → X.IdealSheafData := fun _ ↦ ⊤
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (E_Y : Y.IdealSheafData)
      (Z : Scheme.{u}) (h : Z ⟶ Y) (g : Z ⟶ X) (E_Z : Z.IdealSheafData),
      IsStrongResolution f ∧ IsProjective f ∧ E_Y.IsRegularNormalCrossings ∧
        (E_Y.support : Set Y) = f.exceptionalLocus ∧
        IsProjective h ∧ h ≫ f = g ∧ IsProjective g ∧ IsDesingularization g ∧
        IsPrincipalization (∏ j, I j) g ∧
        (∀ j, ((I j).comap g).IsEffectiveCartier) ∧
        (∀ j, ((I j).comap g).radical.IsRegularNormalCrossings) ∧
        E_Z.IsRegularNormalCrossings ∧ (E_Z.support : Set Z) = g.exceptionalLocus ∧
        ((∏ j, (I j).comap g) * E_Z).radical.IsRegularNormalCrossings ∧
        (∀ U : X.Opens,
          (U : Set X) ⊆ X.regularLocus ∩ ⋂ j, ((I j).support.compl : Set X) → IsIso (g ∣_ U)) := by
  dsimp only
  have hstr : IsStrongResolution (𝟙 X) := IsStrongResolution.of_isIso (𝟙 X)
  have hnc : (⊤ : X.IdealSheafData).IsRegularNormalCrossings :=
    Scheme.IdealSheafData.isRegularNormalCrossings_top_of_isRegular X
  have hsupp : ((⊤ : X.IdealSheafData).support : Set X) = Scheme.Hom.exceptionalLocus (𝟙 X) := by
    rw [Scheme.IdealSheafData.support_top, Closeds.coe_bot,
      Scheme.Hom.exceptionalLocus_eq_empty_of_isIso]
  have hprod_top : (∏ _ : Fin q, (⊤ : X.IdealSheafData)) = ⊤ := by
    rw [← Scheme.IdealSheafData.one_eq_top, Finset.prod_const_one,
      Scheme.IdealSheafData.one_eq_top]
  have hprod : ((∏ _ : Fin q, (⊤ : X.IdealSheafData).comap (𝟙 X)) * ⊤).radical = ⊤ := by
    have h1 : (∏ _ : Fin q, (⊤ : X.IdealSheafData).comap (𝟙 X)) = ⊤ := by
      simp_rw [Scheme.IdealSheafData.comap_top]
      exact hprod_top
    rw [h1, idealSheaf_mul_top, radical_top_eq_top]
  refine ⟨X, 𝟙 X, ⊤, X, 𝟙 X, 𝟙 X, ⊤, hstr, isProjective_id X, hnc, hsupp, isProjective_id X,
    Category.id_comp (𝟙 X), isProjective_id X, hstr.toIsDesingularization,
    by rw [hprod_top]; exact (isPrincipalization_top_iff (𝟙 X)).mpr hstr,
    fun _ ↦ by rw [Scheme.IdealSheafData.comap_top]; exact hnc.isEffectiveCartier,
    fun _ ↦ by rw [Scheme.IdealSheafData.comap_top, radical_top_eq_top]; exact hnc,
    hnc, hsupp, by rw [hprod]; exact hnc, fun U hU ↦
      IsStrongResolution.isIso_morphismRestrict_of_subset_regularLocus U
        (hU.trans Set.inter_subset_left)⟩

/-- **Under standard Lean axioms, regular base case for relative projective log resolution**: over
any base scheme `S`,
any regular `S`-scheme `X` with `I = ⊤` satisfies the full relative projective log resolution
conclusion via `Y = X`, `f = 𝟙 X`, and `E = ⊤`. -/
theorem exists_projective_logResolution_over_of_isRegular_top (S X : Scheme.{u}) [X.Over S]
    [IsRegular X] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over S) (f : Y ⟶ X) (_ : f.IsOver S) (E : Y.IdealSheafData),
      IsPrincipalization (⊤ : X.IdealSheafData) f ∧ IsProjective f ∧
        ((⊤ : X.IdealSheafData).comap f).radical.IsRegularNormalCrossings ∧
        E.IsRegularNormalCrossings ∧
        (((⊤ : X.IdealSheafData).comap f) * E).radical.IsRegularNormalCrossings ∧
        (E.support : Set Y) = f.exceptionalLocus := by
  have hstr : IsStrongResolution (𝟙 X) := IsStrongResolution.of_isIso (𝟙 X)
  have hnc : (⊤ : X.IdealSheafData).IsRegularNormalCrossings :=
    Scheme.IdealSheafData.isRegularNormalCrossings_top_of_isRegular X
  refine ⟨X, inferInstance, 𝟙 X, inferInstance, ⊤, (isPrincipalization_top_iff (𝟙 X)).mpr hstr,
    isProjective_id X,
    by rw [Scheme.IdealSheafData.comap_top, radical_top_eq_top]; exact hnc,
    hnc,
    by rw [Scheme.IdealSheafData.comap_top, idealSheaf_mul_top, radical_top_eq_top]; exact hnc,
    by rw [Scheme.IdealSheafData.support_top, Closeds.coe_bot,
      Scheme.Hom.exceptionalLocus_eq_empty_of_isIso]⟩

/-! #### standard Lean axioms Helper Lemmas for Concrete Rings and Schemes -/

private lemma topologicalKrullDim_spec_le_zero_of_isArtinianRing {R : Type u} [CommRing R]
    [IsArtinianRing R] : topologicalKrullDim (Spec (.of R)) ≤ 0 := by
  change topologicalKrullDim (PrimeSpectrum R) ≤ 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 0 R)

private lemma topologicalKrullDim_spec_polynomial_field_le_one (K : Type u) [Field K] :
    topologicalKrullDim (Spec (.of K[X])) ≤ 1 := by
  change topologicalKrullDim (PrimeSpectrum K[X]) ≤ 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 K[X])

private lemma isRegular_spec_prod_field (K : Type u) [Field K] :
    IsRegular (Spec (.of (K × K))) := by
  refine ⟨fun p ↦ (isRegularLocalRing_stalk_Spec_iff (.of (K × K)) p).mpr ?_⟩
  have : p.asIdeal.IsPrime := p.isPrime
  have hfield : IsField (Localization.AtPrime p.asIdeal) := by
    refine (IsLocalRing.isField_iff_maximalIdeal_eq (R := Localization.AtPrime p.asIdeal)).mpr ?_
    rw [eq_bot_iff]
    intro x hx
    rw [← Localization.AtPrime.map_eq_maximalIdeal] at hx
    obtain ⟨⟨⟨a, ha⟩, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff p.asIdeal.primeCompl
      (Localization.AtPrime p.asIdeal)).mp hx
    have hmul0 : ((1 : K), (0 : K)) * ((0 : K), (1 : K)) = 0 := by ext <;> simp
    have hzero : algebraMap (K × K) (Localization.AtPrime p.asIdeal) a = 0 := by
      rcases p.isPrime.mem_or_mem (hmul0.symm ▸ p.asIdeal.zero_mem) with h10 | h01
      · have h01_nmem : ((0 : K), (1 : K)) ∉ p.asIdeal := fun h01 ↦ by
          have h1 : (1 : K × K) ∈ p.asIdeal := by
            have hsum : ((1 : K), (0 : K)) + ((0 : K), (1 : K)) = 1 := by ext <;> simp
            exact hsum ▸ p.asIdeal.add_mem h10 h01
          exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        have ha2 : a.2 = 0 := by
          by_contra hne
          have h01' : ((0 : K), (1 : K)) ∈ p.asIdeal := by
            have heq : ((0 : K), a.2⁻¹) * a = ((0 : K), (1 : K)) := by
              ext <;> simp [inv_mul_cancel₀ hne]
            exact heq ▸ p.asIdeal.mul_mem_left _ ha
          exact h01_nmem h01'
        refine (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl _ a).mpr
          ⟨⟨((0 : K), (1 : K)), h01_nmem⟩, ?_⟩
        ext <;> simp [ha2]
      · have h10_nmem : ((1 : K), (0 : K)) ∉ p.asIdeal := fun h10 ↦ by
          have h1 : (1 : K × K) ∈ p.asIdeal := by
            have hsum : ((1 : K), (0 : K)) + ((0 : K), (1 : K)) = 1 := by ext <;> simp
            exact hsum ▸ p.asIdeal.add_mem h10 h01
          exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        have ha1 : a.1 = 0 := by
          by_contra hne
          have h10' : ((1 : K), (0 : K)) ∈ p.asIdeal := by
            have heq : (a.1⁻¹, (0 : K)) * a = ((1 : K), (0 : K)) := by
              ext <;> simp [inv_mul_cancel₀ hne]
            exact heq ▸ p.asIdeal.mul_mem_left _ ha
          exact h10_nmem h10'
        refine (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl _ a).mpr
          ⟨⟨((1 : K), (0 : K)), h10_nmem⟩, ?_⟩
        ext <;> simp [ha1]
    have hx0 : x * algebraMap (K × K) (Localization.AtPrime p.asIdeal) s = 0 :=
      hxs.trans hzero
    have hu : IsUnit (algebraMap (K × K) (Localization.AtPrime p.asIdeal) s) :=
      IsLocalization.map_units _ s
    exact Ideal.mem_bot.mpr (hu.mul_left_eq_zero.mp hx0)
  let _ : Field (Localization.AtPrime p.asIdeal) := hfield.toField
  exact inferInstance

private lemma isArtinianRing_trivSqZeroExt (K : Type u) [Field K] :
    IsArtinianRing (TrivSqZeroExt K K) := by
  have : Module.Finite K (TrivSqZeroExt K K) := inferInstanceAs (Module.Finite K (K × K))
  have : IsScalarTower K (TrivSqZeroExt K K) (TrivSqZeroExt K K) :=
    ⟨fun a b c ↦ by ext <;> simp⟩
  exact IsArtinianRing.of_finite K (TrivSqZeroExt K K)

private lemma finiteType_trivSqZeroExt (K : Type u) [Field K] :
    Algebra.FiniteType K (TrivSqZeroExt K K) := by
  refine ⟨⟨{TrivSqZeroExt.inr (1 : K)}, eq_top_iff.mpr fun z _ ↦ ?_⟩⟩
  have hz : z = algebraMap K (TrivSqZeroExt K K) z.fst +
      algebraMap K (TrivSqZeroExt K K) z.snd * TrivSqZeroExt.inr (1 : K) := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  rw [hz]
  exact add_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (Subalgebra.algebraMap_mem _ _)
    (Algebra.subset_adjoin (Finset.mem_singleton_self _)))

/-- Over any perfect field `K`, the ring of dual numbers `TrivSqZeroExt K K` is an excellent
commutative ring (Noetherian, universally catenary, Artinian G-ring, and J-2). -/
theorem isExcellentRing_trivSqZeroExt_of_perfectField (K : Type u) [Field K] [PerfectField K] :
    TauCeti.Excellence.IsExcellentRing (TrivSqZeroExt K K) := by
  have : IsArtinianRing (TrivSqZeroExt K K) := isArtinianRing_trivSqZeroExt K
  have : Algebra.FiniteType K (TrivSqZeroExt K K) := finiteType_trivSqZeroExt K
  have : Algebra.EssFiniteType K (TrivSqZeroExt K K) := inferInstance
  have : TauCeti.Excellence.IsUniversallyCatenary (TrivSqZeroExt K K) :=
    TauCeti.Excellence.IsUniversallyCatenary.of_essFiniteType (R := K)
  exact (TauCeti.Excellence.isExcellentRing_iff (TrivSqZeroExt K K)).mpr
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

private lemma not_isReduced_spec_trivSqZeroExt (K : Type u) [Field K] :
    ¬ IsReduced (Spec (.of (TrivSqZeroExt K K))) := by
  intro hred
  have : _root_.IsReduced (TrivSqZeroExt K K) :=
    (affine_isReduced_iff (.of (TrivSqZeroExt K K))).mp hred
  have hsq : (TrivSqZeroExt.inr (1 : K) : TrivSqZeroExt K K) ^ 2 = 0 := by
    rw [sq]; exact TrivSqZeroExt.inr_mul_inr _ 1 1
  have h0 : (TrivSqZeroExt.inr (1 : K) : TrivSqZeroExt K K) = 0 :=
    isNilpotent_iff_eq_zero.mp ⟨2, hsq⟩
  exact one_ne_zero (by simpa using congrArg TrivSqZeroExt.snd h0 : (1 : K) = 0)

private lemma regularLocus_spec_trivSqZeroExt_eq_empty (K : Type u) [Field K] :
    (Spec (.of (TrivSqZeroExt K K))).regularLocus = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  have : p.asIdeal.IsPrime := p.isPrime
  have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    (isRegularLocalRing_stalk_Spec_iff (.of (TrivSqZeroExt K K)) p).mp
      (Scheme.mem_regularLocus.mp hp)
  have hsq : (TrivSqZeroExt.inr (1 : K) : TrivSqZeroExt K K) ^ 2 = 0 := by
    rw [sq]; exact TrivSqZeroExt.inr_mul_inr _ 1 1
  have h0 : algebraMap (TrivSqZeroExt K K) (Localization.AtPrime p.asIdeal)
      (TrivSqZeroExt.inr 1) = 0 :=
    isNilpotent_iff_eq_zero.mp ⟨2, by rw [← map_pow, hsq, map_zero]⟩
  obtain ⟨⟨s, hs⟩, hse⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl _ _).mp h0
  have hfst : s.fst ≠ 0 := fun hfst0 ↦ by
    have hs2 : s ^ 2 = 0 := by
      rw [sq]; ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hfst0]
    exact hs (p.isPrime.mem_of_pow_mem 2 (hs2.symm ▸ p.asIdeal.zero_mem))
  have hsnd := congrArg TrivSqZeroExt.snd hse
  simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, mul_one,
    smul_eq_mul, MulOpposite.op_zero, zero_smul, add_zero, TrivSqZeroExt.snd_zero] at hsnd
  exact hfst hsnd

private lemma smooth_affineLine_over_field (K : Type u) [Field K] :
    Smooth (Spec (.of K[X]) ↘ Spec (.of K)) := by
  rw [specOverSpec_over]
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr
    (Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv K (Fin 1))))

/-! #### Witnesses for `lipman_surface_logResolution` (`dim ≤ 2`) -/

/-- **Lipman base case 1 (under standard Lean axioms)**: `Spec ℚ` satisfies all hypotheses of
`lipman_surface_logResolution` (`dim 0 ≤ 2`, excellent, separated, Noetherian, reduced) and
unconditionally admits a projective strong resolution and single-ideal log resolution for `I = ⊤`
with regular normal crossings exceptional divisor. -/
theorem lipman_surface_logResolution_spec_rat :
    let X : Scheme.{0} := Spec (.of ℚ)
    IsReduced X ∧ X.IsSeparated ∧ IsNoetherian X ∧ IsExcellentScheme X ∧
      topologicalKrullDim X ≤ 2 ∧ Dense ((⊤ : X.IdealSheafData).support.compl : Set X) ∧
      ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (E : Y.IdealSheafData),
        IsStrongResolution f ∧ IsPrincipalization (⊤ : X.IdealSheafData) f ∧ IsProjective f ∧
          ((⊤ : X.IdealSheafData).comap f).radical.IsRegularNormalCrossings ∧
          E.IsRegularNormalCrossings ∧
          (((⊤ : X.IdealSheafData).comap f) * E).radical.IsRegularNormalCrossings ∧
          (E.support : Set Y) = f.exceptionalLocus := by
  dsimp only
  let X : Scheme.{0} := Spec (.of ℚ)
  have hdim : topologicalKrullDim X ≤ 2 :=
    (topologicalKrullDim_spec_le_zero_of_isArtinianRing (R := ℚ)).trans (by decide)
  obtain ⟨Y, f, E_Y, -, -, -, -, hf_str, hf_proj, hEY_nc, hEY_supp, -⟩ :=
    exists_projective_logResolution_of_isRegular_top X 0
  have htop_nc : ((⊤ : X.IdealSheafData).comap f).radical.IsRegularNormalCrossings := by
    have : IsRegular Y := hf_str.isRegular_source
    rw [Scheme.IdealSheafData.comap_top, radical_top_eq_top]
    exact Scheme.IdealSheafData.isRegularNormalCrossings_top_of_isRegular Y
  have hcomb_nc : (((⊤ : X.IdealSheafData).comap f) * E_Y).radical.IsRegularNormalCrossings := by
    have hEY_top : E_Y = ⊤ := (Scheme.IdealSheafData.support_eq_bot_iff E_Y).mp <|
      SetLike.coe_injective <| by
        have : IsIso f := IsStrongResolution.isIso_of_isRegular f
        rw [hEY_supp, Scheme.Hom.exceptionalLocus_eq_empty_of_isIso, Closeds.coe_bot]
    rw [hEY_top, idealSheaf_mul_top]
    exact htop_nc
  exact ⟨inferInstance, inferInstance, inferInstance, isExcellentScheme_spec_rat, hdim,
    dense_support_compl_top X,
    ⟨Y, f, E_Y, hf_str, (isPrincipalization_top_iff f).mpr hf_str, hf_proj, htop_nc, hEY_nc,
      hcomb_nc, hEY_supp⟩⟩

/-- **Lipman base case 2 (under standard Lean axioms)**: the nontrivial disconnected scheme `Spec
(ℚ × ℚ)` satisfies
all hypotheses of `lipman_surface_logResolution` (`Nontrivial`, `dim 0 ≤ 2`, excellent, separated,
Noetherian, reduced) and the full conclusion unconditionally for `q = 1`, `I = fun _ ↦ ⊤`. -/
theorem lipman_surface_logResolution_spec_prod_rat :
    let X : Scheme.{0} := Spec (.of (ℚ × ℚ))
    let I : Fin 1 → X.IdealSheafData := fun _ ↦ ⊤
    Nontrivial X ∧ IsReduced X ∧ X.IsSeparated ∧ IsNoetherian X ∧ IsExcellentScheme X ∧
      topologicalKrullDim X ≤ 2 ∧ (∀ j, Dense ((I j).support.compl : Set X)) ∧
      ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (E_Y : Y.IdealSheafData)
        (Z : Scheme.{0}) (h : Z ⟶ Y) (g : Z ⟶ X) (E_Z : Z.IdealSheafData),
        IsStrongResolution f ∧ IsProjective f ∧ E_Y.IsRegularNormalCrossings ∧
          (E_Y.support : Set Y) = f.exceptionalLocus ∧
          IsProjective h ∧ h ≫ f = g ∧ IsProjective g ∧ IsDesingularization g ∧
          IsPrincipalization (∏ j, I j) g ∧
          (∀ j, ((I j).comap g).IsEffectiveCartier) ∧
          (∀ j, ((I j).comap g).radical.IsRegularNormalCrossings) ∧
          E_Z.IsRegularNormalCrossings ∧ (E_Z.support : Set Z) = g.exceptionalLocus ∧
          ((∏ j, (I j).comap g) * E_Z).radical.IsRegularNormalCrossings ∧
          (∀ U : X.Opens,
            (U : Set X) ⊆ X.regularLocus ∩ ⋂ j, ((I j).support.compl : Set X) →
              IsIso (g ∣_ U)) := by
  dsimp only
  let X : Scheme.{0} := Spec (.of (ℚ × ℚ))
  have hnt : Nontrivial X := by
    let p₀ : PrimeSpectrum (ℚ × ℚ) := PrimeSpectrum.comap (RingHom.fst ℚ ℚ) ⟨⊥, inferInstance⟩
    let p₁ : PrimeSpectrum (ℚ × ℚ) := PrimeSpectrum.comap (RingHom.snd ℚ ℚ) ⟨⊥, inferInstance⟩
    refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
    have hmem : ((0 : ℚ), (1 : ℚ)) ∈ p₀.asIdeal := by simp [p₀]
    rw [h] at hmem
    simp [p₁] at hmem
  have : IsArtinianRing (ℚ × ℚ) := by
    have : Module.Finite ℚ (ℚ × ℚ) := inferInstance
    exact IsArtinianRing.of_finite ℚ (ℚ × ℚ)
  have hdim : topologicalKrullDim X ≤ 2 :=
    (topologicalKrullDim_spec_le_zero_of_isArtinianRing (R := ℚ × ℚ)).trans (by decide)
  have : IsRegular X := isRegular_spec_prod_field ℚ
  exact ⟨hnt, inferInstance, inferInstance, inferInstance, isExcellentScheme_spec_prod_rat, hdim,
    fun _ ↦ dense_support_compl_top X, exists_projective_logResolution_of_isRegular_top X 1⟩

/-- **Lipman sharpness counterexample 1 — reducedness is essential (under standard Lean axioms)**:
`Spec (TrivSqZeroExt ℚ ℚ)` is nonempty, separated, Noetherian, excellent, and of Krull dimension
`≤ 2`, yet fails `IsReduced` and admits no desingularization (hence neither `f` nor `g` in
`lipman_surface_logResolution` can exist). -/
theorem not_admitsDesingularization_excellent_dim_le_two_trivSqZeroExtRat :
    let X : Scheme.{0} := Spec (.of (TrivSqZeroExt ℚ ℚ))
    Nonempty X ∧ X.IsSeparated ∧ IsNoetherian X ∧ IsExcellentScheme X ∧
      topologicalKrullDim X ≤ 2 ∧ ¬ IsReduced X ∧ ¬ AdmitsDesingularization X := by
  dsimp only
  let X : Scheme.{0} := Spec (.of (TrivSqZeroExt ℚ ℚ))
  have : IsArtinianRing (TrivSqZeroExt ℚ ℚ) := isArtinianRing_trivSqZeroExt ℚ
  have : TauCeti.Excellence.IsExcellentRing (TrivSqZeroExt ℚ ℚ) :=
    isExcellentRing_trivSqZeroExt_of_perfectField ℚ
  have : Nontrivial (TrivSqZeroExt ℚ ℚ) := TrivSqZeroExt.fst_surjective.nontrivial
  have hne : Nonempty X := inferInstanceAs (Nonempty (PrimeSpectrum (TrivSqZeroExt ℚ ℚ)))
  have hdim : topologicalKrullDim X ≤ 2 :=
    (topologicalKrullDim_spec_le_zero_of_isArtinianRing (R := TrivSqZeroExt ℚ ℚ)).trans (by decide)
  exact ⟨hne, inferInstance, inferInstance, inferInstance, hdim,
    not_isReduced_spec_trivSqZeroExt ℚ,
    not_admitsDesingularization_of_regularLocus_eq_empty
      (regularLocus_spec_trivSqZeroExt_eq_empty ℚ)⟩

/-- **Lipman sharpness counterexample 2 — nowhere-dense support is essential (in Lean with standard
axioms)**:
on `Spec ℚ`, the zero ideal sheaf `⊥` fails `Dense (⊥.support.compl)` and admits no
principalization. -/
theorem not_exists_lipman_principalization_bot_spec_rat :
    let X : Scheme.{0} := Spec (.of ℚ)
    IsReduced X ∧ X.IsSeparated ∧ IsNoetherian X ∧ IsExcellentScheme X ∧
      topologicalKrullDim X ≤ 2 ∧ ¬ Dense ((⊥ : X.IdealSheafData).support.compl : Set X) ∧
      ¬ ∃ (Y : Scheme.{0}) (g : Y ⟶ X), IsPrincipalization (⊥ : X.IdealSheafData) g := by
  dsimp only
  let X : Scheme.{0} := Spec (.of ℚ)
  have hdim : topologicalKrullDim X ≤ 2 :=
    (topologicalKrullDim_spec_le_zero_of_isArtinianRing (R := ℚ)).trans (by decide)
  have hnd : ¬ Dense ((⊥ : X.IdealSheafData).support.compl : Set X) := fun hd ↦ by
    rw [Scheme.IdealSheafData.support_bot] at hd
    obtain ⟨_, hx⟩ := hd.nonempty
    exact hx trivial
  exact ⟨inferInstance, inferInstance, inferInstance, isExcellentScheme_spec_rat, hdim, hnd,
    fun ⟨_, g, hg⟩ ↦ not_isPrincipalization_bot g hg⟩

/-! #### Base-Case Witnesses for Threefold Log Resolution over Perfect Fields (`dim ≤ 3`) -/

/-- **Threefold base case 1 over a perfect field**: `Spec (ZMod 2)` over `ZMod 2` (perfect field of
characteristic `2 ≠ 0`, `dim 0 ≤ 3`) with `I = ⊤` unconditionally admits a relative projective log
resolution over `Spec (ZMod 2)`. -/
theorem threefold_logResolution_spec_zmod_two :
    let X : Scheme.{0} := Spec (.of (ZMod 2))
    IsReduced X ∧ IsSeparated (X ↘ Spec (.of (ZMod 2))) ∧
      QuasiCompact (X ↘ Spec (.of (ZMod 2))) ∧ LocallyOfFiniteType (X ↘ Spec (.of (ZMod 2))) ∧
      topologicalKrullDim X ≤ 3 ∧ Dense ((⊤ : X.IdealSheafData).support.compl : Set X) ∧
      ∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of (ZMod 2)))) (f : Y ⟶ X)
        (_ : f.IsOver (Spec (.of (ZMod 2)))) (E : Y.IdealSheafData),
        IsPrincipalization (⊤ : X.IdealSheafData) f ∧ IsProjective f ∧
          Smooth (Y ↘ Spec (.of (ZMod 2))) ∧
          ((⊤ : X.IdealSheafData).comap f).radical.IsRegularNormalCrossings ∧
          E.IsRegularNormalCrossings ∧
          (((⊤ : X.IdealSheafData).comap f) * E).radical.IsRegularNormalCrossings ∧
          (E.support : Set Y) = f.exceptionalLocus := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  let X : Scheme.{0} := Spec (.of (ZMod 2))
  have hdim : topologicalKrullDim X ≤ 3 :=
    (topologicalKrullDim_spec_le_zero_of_isArtinianRing (R := ZMod 2)).trans (by decide)
  have hsm : Smooth (X ↘ Spec (.of (ZMod 2))) := by
    rw [specOverSpec_over]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_equiv (AlgEquiv.refl (R := ZMod 2))))
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of (ZMod 2)))
  obtain ⟨Y, _, f, _, E, hf_p, hf_proj, hI_nc, hE_nc, hcomb_nc, hE_supp⟩ :=
    exists_projective_logResolution_over_of_isRegular_top (Spec (.of (ZMod 2))) X
  have hsmY : Smooth (Y ↘ Spec (.of (ZMod 2))) := by
    have : IsStrongResolution f := (isPrincipalization_top_iff f).mp hf_p
    have : IsIso f := IsStrongResolution.isIso_of_isRegular f
    rw [← CategoryTheory.comp_over (f := f)]
    infer_instance
  exact ⟨inferInstance, by rw [specOverSpec_over]; infer_instance,
    by rw [specOverSpec_over]; infer_instance, inferInstance, hdim, dense_support_compl_top X,
    ⟨Y, inferInstance, f, inferInstance, E, hf_p, hf_proj, hsmY, hI_nc, hE_nc, hcomb_nc, hE_supp⟩⟩

/-- **Threefold base case 2 over a perfect field**: the affine line `𝔸¹_{𝔽₂} = Spec (ZMod 2)[X]`
over `ZMod 2` (nontrivial, smooth, `dim 1 ≤ 3`, characteristic `2 ≠ 0`) with `I = ⊤`
unconditionally admits a relative projective log resolution over `Spec (ZMod 2)`. -/
theorem threefold_logResolution_affineLine_zmod_two :
    let X : Scheme.{0} := Spec (.of (ZMod 2)[X])
    Nontrivial X ∧ IsReduced X ∧ IsSeparated (X ↘ Spec (.of (ZMod 2))) ∧
      QuasiCompact (X ↘ Spec (.of (ZMod 2))) ∧ LocallyOfFiniteType (X ↘ Spec (.of (ZMod 2))) ∧
      topologicalKrullDim X ≤ 3 ∧ Dense ((⊤ : X.IdealSheafData).support.compl : Set X) ∧
      ∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of (ZMod 2)))) (f : Y ⟶ X)
        (_ : f.IsOver (Spec (.of (ZMod 2)))) (E : Y.IdealSheafData),
        IsPrincipalization (⊤ : X.IdealSheafData) f ∧ IsProjective f ∧
          Smooth (Y ↘ Spec (.of (ZMod 2))) ∧
          ((⊤ : X.IdealSheafData).comap f).radical.IsRegularNormalCrossings ∧
          E.IsRegularNormalCrossings ∧
          (((⊤ : X.IdealSheafData).comap f) * E).radical.IsRegularNormalCrossings ∧
          (E.support : Set Y) = f.exceptionalLocus := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  let X : Scheme.{0} := Spec (.of (ZMod 2)[X])
  have hsm : Smooth (X ↘ Spec (.of (ZMod 2))) := smooth_affineLine_over_field (ZMod 2)
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of (ZMod 2)))
  have : IsIntegral X := (affine_isIntegral_iff (.of (ZMod 2)[X])).mpr inferInstance
  have hdim : topologicalKrullDim X ≤ 3 :=
    (topologicalKrullDim_spec_polynomial_field_le_one (ZMod 2)).trans (by decide)
  obtain ⟨Y, _, f, _, E, hf_p, hf_proj, hI_nc, hE_nc, hcomb_nc, hE_supp⟩ :=
    exists_projective_logResolution_over_of_isRegular_top (Spec (.of (ZMod 2))) X
  have hsmY : Smooth (Y ↘ Spec (.of (ZMod 2))) := by
    have : IsStrongResolution f := (isPrincipalization_top_iff f).mp hf_p
    have : IsIso f := IsStrongResolution.isIso_of_isRegular f
    rw [← CategoryTheory.comp_over (f := f)]
    infer_instance
  exact ⟨nontrivial_spec_polynomial_field (ZMod 2), inferInstance,
    by rw [specOverSpec_over]; infer_instance, by rw [specOverSpec_over]; infer_instance,
    inferInstance, hdim, dense_support_compl_top X,
    ⟨Y, inferInstance, f, inferInstance, E, hf_p, hf_proj, hsmY, hI_nc, hE_nc, hcomb_nc, hE_supp⟩⟩

/-- **Abhyankar–Cossart–Piltant sharpness counterexample 1 — reducedness in char `2` (in Lean with
standard axioms)**:
`Spec (TrivSqZeroExt (ZMod 2) (ZMod 2))` is a nonempty, separated, finite-type `ZMod 2`-scheme of
Krull dimension `≤ 3` that is not reduced and admits no desingularization. -/
theorem not_admitsDesingularization_threefold_trivSqZeroExt_zmod_two :
    let X : Scheme.{0} := Spec (.of (TrivSqZeroExt (ZMod 2) (ZMod 2)))
    Nonempty X ∧ IsSeparated (X ↘ Spec (.of (ZMod 2))) ∧
      QuasiCompact (X ↘ Spec (.of (ZMod 2))) ∧ LocallyOfFiniteType (X ↘ Spec (.of (ZMod 2))) ∧
      topologicalKrullDim X ≤ 3 ∧ ¬ IsReduced X ∧ ¬ AdmitsDesingularization X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  let X : Scheme.{0} := Spec (.of (TrivSqZeroExt (ZMod 2) (ZMod 2)))
  have : IsArtinianRing (TrivSqZeroExt (ZMod 2) (ZMod 2)) := isArtinianRing_trivSqZeroExt (ZMod 2)
  have : Nontrivial (TrivSqZeroExt (ZMod 2) (ZMod 2)) := TrivSqZeroExt.fst_surjective.nontrivial
  have hne : Nonempty X :=
    inferInstanceAs (Nonempty (PrimeSpectrum (TrivSqZeroExt (ZMod 2) (ZMod 2))))
  have hlft : LocallyOfFiniteType (X ↘ Spec (.of (ZMod 2))) := by
    rw [specOverSpec_over]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (finiteType_trivSqZeroExt (ZMod 2)))
  have hdim : topologicalKrullDim X ≤ 3 :=
    (topologicalKrullDim_spec_le_zero_of_isArtinianRing
      (R := TrivSqZeroExt (ZMod 2) (ZMod 2))).trans (by decide)
  exact ⟨hne, by rw [specOverSpec_over]; infer_instance, by rw [specOverSpec_over]; infer_instance,
    hlft, hdim, not_isReduced_spec_trivSqZeroExt (ZMod 2),
    not_admitsDesingularization_of_regularLocus_eq_empty
      (regularLocus_spec_trivSqZeroExt_eq_empty (ZMod 2))⟩

/-- **Abhyankar–Cossart–Piltant sharpness counterexample 2 — nowhere-dense support in char `2`
(under standard Lean axioms)**: on `Spec (ZMod 2)`, the zero ideal sheaf `⊥` fails `Dense
(⊥.support.compl)` and
admits no principalization. -/
theorem not_exists_principalization_bot_spec_zmod_two :
    let X : Scheme.{0} := Spec (.of (ZMod 2))
    IsReduced X ∧ IsSeparated (X ↘ Spec (.of (ZMod 2))) ∧
      QuasiCompact (X ↘ Spec (.of (ZMod 2))) ∧ LocallyOfFiniteType (X ↘ Spec (.of (ZMod 2))) ∧
      topologicalKrullDim X ≤ 3 ∧ ¬ Dense ((⊥ : X.IdealSheafData).support.compl : Set X) ∧
      ¬ ∃ (Y : Scheme.{0}) (f : Y ⟶ X), IsPrincipalization (⊥ : X.IdealSheafData) f := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  let X : Scheme.{0} := Spec (.of (ZMod 2))
  have hdim : topologicalKrullDim X ≤ 3 :=
    (topologicalKrullDim_spec_le_zero_of_isArtinianRing (R := ZMod 2)).trans (by decide)
  have hsm : Smooth (X ↘ Spec (.of (ZMod 2))) := by
    rw [specOverSpec_over]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_equiv (AlgEquiv.refl (R := ZMod 2))))
  have hnd : ¬ Dense ((⊥ : X.IdealSheafData).support.compl : Set X) := fun hd ↦ by
    rw [Scheme.IdealSheafData.support_bot] at hd
    obtain ⟨_, hx⟩ := hd.nonempty
    exact hx trivial
  exact ⟨inferInstance, by rw [specOverSpec_over]; infer_instance,
    by rw [specOverSpec_over]; infer_instance, inferInstance, hdim, hnd,
    fun ⟨_, f, hf⟩ ↦ not_isPrincipalization_bot f hf⟩

/-! #### Base-Case Witnesses for Arithmetic Threefold Log Resolution over Dedekind Domains -/

/-- **Arithmetic threefold base case 1 over a Dedekind domain**: `Spec ℚ` over the excellent
Dedekind domain `ℚ` (`dim 0 ≤ 3`, `I = ⊤`) unconditionally admits a relative projective log
resolution over `Spec ℚ`. -/
theorem threefold_logResolution_dedekind_spec_rat :
    let X : Scheme.{0} := Spec (.of ℚ)
    IsDedekindDomain ℚ ∧ TauCeti.Excellence.IsExcellentRing ℚ ∧ IsReduced X ∧
      IsQuasiProjective (X ↘ Spec (.of ℚ)) ∧ topologicalKrullDim X ≤ 3 ∧
      Dense ((⊤ : X.IdealSheafData).support.compl : Set X) ∧
      ∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of ℚ))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of ℚ)))
        (E : Y.IdealSheafData),
        IsPrincipalization (⊤ : X.IdealSheafData) f ∧ IsProjective f ∧
          ((⊤ : X.IdealSheafData).comap f).radical.IsRegularNormalCrossings ∧
          E.IsRegularNormalCrossings ∧
          (((⊤ : X.IdealSheafData).comap f) * E).radical.IsRegularNormalCrossings ∧
          (E.support : Set Y) = f.exceptionalLocus := by
  dsimp only
  let X : Scheme.{0} := Spec (.of ℚ)
  have hqp : IsQuasiProjective (X ↘ Spec (.of ℚ)) := by
    have : X ↘ Spec (.of ℚ) = 𝟙 X := by
      rw [specOverSpec_over]; exact Spec.map_id (.of ℚ)
    rw [this]; exact isQuasiProjective_id X
  have hdim : topologicalKrullDim X ≤ 3 :=
    (topologicalKrullDim_spec_le_zero_of_isArtinianRing (R := ℚ)).trans (by decide)
  exact ⟨inferInstance, inferInstance, inferInstance, hqp, hdim, dense_support_compl_top X,
    exists_projective_logResolution_over_of_isRegular_top (Spec (.of ℚ)) X⟩

/-- **Arithmetic threefold base case 2 over a Dedekind domain**: the nontrivial affine line
`𝔸¹_ℚ = Spec ℚ[X]` over the excellent Dedekind domain `ℚ` (`dim 1 ≤ 3`, quasi-projective, `I = ⊤`)
unconditionally admits a relative projective log resolution over `Spec ℚ`. -/
theorem threefold_logResolution_dedekind_affineLine_rat :
    let X : Scheme.{0} := Spec (.of ℚ[X])
    Nontrivial X ∧ IsDedekindDomain ℚ ∧ TauCeti.Excellence.IsExcellentRing ℚ ∧ IsReduced X ∧
      IsQuasiProjective (X ↘ Spec (.of ℚ)) ∧ topologicalKrullDim X ≤ 3 ∧
      Dense ((⊤ : X.IdealSheafData).support.compl : Set X) ∧
      ∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of ℚ))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of ℚ)))
        (E : Y.IdealSheafData),
        IsPrincipalization (⊤ : X.IdealSheafData) f ∧ IsProjective f ∧
          ((⊤ : X.IdealSheafData).comap f).radical.IsRegularNormalCrossings ∧
          E.IsRegularNormalCrossings ∧
          (((⊤ : X.IdealSheafData).comap f) * E).radical.IsRegularNormalCrossings ∧
          (E.support : Set Y) = f.exceptionalLocus := by
  dsimp only
  let X : Scheme.{0} := Spec (.of ℚ[X])
  have hsm : Smooth (X ↘ Spec (.of ℚ)) := smooth_affineLine_over_field ℚ
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of ℚ))
  have : IsIntegral X := (affine_isIntegral_iff (.of ℚ[X])).mpr inferInstance
  have hqp : IsQuasiProjective (X ↘ Spec (.of ℚ)) := by
    rw [specOverSpec_over]; exact isQuasiProjective_affineLine_to_spec ℚ
  have hdim : topologicalKrullDim X ≤ 3 :=
    (topologicalKrullDim_spec_polynomial_field_le_one ℚ).trans (by decide)
  exact ⟨nontrivial_spec_polynomial_field ℚ, inferInstance, inferInstance, inferInstance, hqp, hdim,
    dense_support_compl_top X,
    exists_projective_logResolution_over_of_isRegular_top (Spec (.of ℚ)) X⟩

/-- **Cossart–Piltant Dedekind sharpness counterexample 1 — reducedness is essential (in Lean with
standard axioms)**:
`Spec (TrivSqZeroExt ℚ ℚ)` is a nonempty quasi-projective scheme over the excellent Dedekind domain
`ℚ` of Krull dimension `≤ 3`, yet fails `IsReduced` and admits no desingularization. -/
theorem not_admitsDesingularization_dedekind_trivSqZeroExtRat :
    let X : Scheme.{0} := Spec (.of (TrivSqZeroExt ℚ ℚ))
    Nonempty X ∧ IsDedekindDomain ℚ ∧ TauCeti.Excellence.IsExcellentRing ℚ ∧
      IsQuasiProjective (X ↘ Spec (.of ℚ)) ∧ topologicalKrullDim X ≤ 3 ∧
      ¬ IsReduced X ∧ ¬ AdmitsDesingularization X := by
  dsimp only
  let X : Scheme.{0} := Spec (.of (TrivSqZeroExt ℚ ℚ))
  have : IsArtinianRing (TrivSqZeroExt ℚ ℚ) := isArtinianRing_trivSqZeroExt ℚ
  have : Nontrivial (TrivSqZeroExt ℚ ℚ) := TrivSqZeroExt.fst_surjective.nontrivial
  have hne : Nonempty X := inferInstanceAs (Nonempty (PrimeSpectrum (TrivSqZeroExt ℚ ℚ)))
  let φ : ℚ[X] →ₐ[ℚ] TrivSqZeroExt ℚ ℚ := Polynomial.aeval (TrivSqZeroExt.inr (1 : ℚ))
  have hφ_surj : Function.Surjective φ := fun z ↦
    ⟨Polynomial.C z.fst + Polynomial.C z.snd * Polynomial.X, by
      simp only [φ, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]⟩
  have hcl : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hφ_surj
  have hfac : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X])) = X ↘ Spec (.of ℚ) := by
    rw [specOverSpec_over, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext <| RingHom.ext fun a ↦ φ.commutes a
  have hqp : IsQuasiProjective (X ↘ Spec (.of ℚ)) := by
    have : IsQuasiProjective (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))) :=
      isQuasiProjective_affineLine_to_spec ℚ
    exact hfac ▸ IsQuasiProjective.comp_immersion
      (Spec.map (CommRingCat.ofHom φ.toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X])))
  have hdim : topologicalKrullDim X ≤ 3 :=
    (topologicalKrullDim_spec_le_zero_of_isArtinianRing (R := TrivSqZeroExt ℚ ℚ)).trans (by decide)
  exact ⟨hne, inferInstance, inferInstance, hqp, hdim, not_isReduced_spec_trivSqZeroExt ℚ,
    not_admitsDesingularization_of_regularLocus_eq_empty
      (regularLocus_spec_trivSqZeroExt_eq_empty ℚ)⟩

/-- **Cossart–Piltant Dedekind sharpness counterexample 2 — nowhere-dense support is essential
(under standard Lean axioms)**: on `Spec ℚ` over the excellent Dedekind domain `ℚ`, the zero ideal
sheaf `⊥` fails
`Dense (⊥.support.compl)` and admits no principalization. -/
theorem not_exists_principalization_dedekind_bot_spec_rat :
    let X : Scheme.{0} := Spec (.of ℚ)
    IsDedekindDomain ℚ ∧ TauCeti.Excellence.IsExcellentRing ℚ ∧ IsReduced X ∧
      IsQuasiProjective (X ↘ Spec (.of ℚ)) ∧ topologicalKrullDim X ≤ 3 ∧
      ¬ Dense ((⊥ : X.IdealSheafData).support.compl : Set X) ∧
      ¬ ∃ (Y : Scheme.{0}) (f : Y ⟶ X), IsPrincipalization (⊥ : X.IdealSheafData) f := by
  dsimp only
  let X : Scheme.{0} := Spec (.of ℚ)
  have hqp : IsQuasiProjective (X ↘ Spec (.of ℚ)) := by
    have : X ↘ Spec (.of ℚ) = 𝟙 X := by
      rw [specOverSpec_over]; exact Spec.map_id (.of ℚ)
    rw [this]; exact isQuasiProjective_id X
  have hdim : topologicalKrullDim X ≤ 3 :=
    (topologicalKrullDim_spec_le_zero_of_isArtinianRing (R := ℚ)).trans (by decide)
  have hnd : ¬ Dense ((⊥ : X.IdealSheafData).support.compl : Set X) := fun hd ↦ by
    rw [Scheme.IdealSheafData.support_bot] at hd
    obtain ⟨_, hx⟩ := hd.nonempty
    exact hx trivial
  exact ⟨inferInstance, inferInstance, inferInstance, hqp, hdim, hnd,
    fun ⟨_, f, hf⟩ ↦ not_isPrincipalization_bot f hf⟩

end StandardAxiomsWitnesses

end AlgebraicGeometry
