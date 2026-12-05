module

public import PaperLib.AlgebraicGeometry.IdealSheaf.Colon
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent

import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Subscheme Structures on Irreducible Components and Embedded-Prime Obstructions

For a Noetherian scheme `X` and `Z ∈ irreducibleComponents X`, Mathlib defines
`X.irreducibleComponentOpen Z` and `X.irreducibleComponentIdeal Z hZ =
(X.irreducibleComponentOpen Z).ι.ker`. This module establishes:

1. **Complementary-components ideal sheaf & disjoint-component locus**: `X.otherComponentsClosed Z`,
   `X.otherComponentsIdeal Z`, and `X.disjointComponentsOpen`.
2. **Global saturation, radical & reduced/non-reduced infima**: `X.irreducibleComponentIdeal Z hZ`
   equals `(⊥ : X.IdealSheafData).saturation (X.otherComponentsIdeal Z)` with support `Z` and
   radical `IdealSheafData.vanishingIdeal ⟨Z, _⟩`, coincides with the reduced vanishing ideal sheaf
   (giving integral components and `⨅ Z, _ = ⊥`) when `X` is reduced, and satisfies
   `⨅ Z, _ = X.disjointComponentsOpen.ι.ker` (`= ⊥` when components are pairwise disjoint).
3. **Affine minimal-prime saturation & generic-stalk filtration**: for `p ∈ minimalPrimes R` in a
   Noetherian ring `R`, `otherComponentsIdeal` and `irreducibleComponentIdeal` on `Spec (.of R)`
   correspond to `Ideal.otherMinimalPrimesIdeal R p` and `Ideal.minimalPrimeComponentIdeal R p`, and
   `Ideal.minimalPrimeComponentIdeal R p ≤ RingHom.ker (algebraMap R Rp) ≤ p` all have radical `p`
   (and coincide when `R` is reduced).
4. **Embedded-prime obstructions over `ℚ`**: on `CrossRing = ℚ[X, Y] / (X²Y, XY²)`,
   `(x) ⊓ (y) = (xy) ≠ ⊥` gives `⨅ Z, _ ≠ ⊥`; on irreducible
   `IrredEmbeddedRing = ℚ[X, Y] / (X³, X²Y)` with minimal prime `p = (u)`, `⊥ < (u²) < (u)`.

## Main declarations

* `AlgebraicGeometry.Scheme.otherComponentsClosed`, `AlgebraicGeometry.Scheme.otherComponentsIdeal`,
  `AlgebraicGeometry.Scheme.disjointComponentsOpen`,
  `AlgebraicGeometry.Scheme.irreducibleComponentIdeal_eq_bot_saturation`,
  `AlgebraicGeometry.Scheme.iInf_irreducibleComponentIdeal_eq_ker_disjointComponentsOpen`.
* `Ideal.otherMinimalPrimesIdeal`, `Ideal.minimalPrimeComponentIdeal`,
  `AlgebraicGeometry.Scheme.otherComponentsIdeal_Spec_eq_ofIdealTop`,
  `AlgebraicGeometry.Scheme.irreducibleComponentIdeal_Spec_eq_ofIdealTop`,
  `Ideal.minimalPrimeComponentIdeal_le_ker_localization`, `Ideal.ker_localization_le_self`,
  `Ideal.radical_minimalPrimeComponentIdeal`, `Ideal.radical_ker_localization`.
* `AlgebraicGeometry.Scheme.EmbeddedObstructions.CrossRing`,
  `AlgebraicGeometry.Scheme.EmbeddedObstructions.IrredEmbeddedRing`,
  `AlgebraicGeometry.Scheme.EmbeddedObstructions.iInf_irreducibleComponentIdeal_cross_ne_bot`,
  `AlgebraicGeometry.Scheme.EmbeddedObstructions.minimalPrimeComponentIdeal_lt_ker_localization`,
  `AlgebraicGeometry.Scheme.EmbeddedObstructions.ker_localization_lt_irredEmbeddedPrime`.
-/

public section

open CategoryTheory Opposite TopologicalSpace
open scoped Polynomial

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsNoetherian X]

/-! ### 1. Complementary-components ideal sheaf and disjoint-component open locus -/

/-- Closed subset `⋃₀ (irreducibleComponents X \ {Z})` of components distinct from `Z`. -/
def otherComponentsClosed (Z : Set X) : Closeds X :=
  ⟨⋃₀ (irreducibleComponents X \ {Z}), Set.sUnion_eq_biUnion ▸
    NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1⟩

/-- Explicit constructor characterization of `Scheme.otherComponentsClosed`. -/
theorem otherComponentsClosed_def (Z : Set X) :
    X.otherComponentsClosed Z = ⟨⋃₀ (irreducibleComponents X \ {Z}), Set.sUnion_eq_biUnion ▸
      NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
        fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1⟩ := by rw [otherComponentsClosed]

/-- Underlying carrier set of `X.otherComponentsClosed Z`. -/
@[simp, grind =]
theorem coe_otherComponentsClosed (Z : Set X) :
    ((X.otherComponentsClosed Z : Closeds X) : Set X) = ⋃₀ (irreducibleComponents X \ {Z}) := by
  rw [otherComponentsClosed, Closeds.coe_mk]

/-- The open complement of `X.otherComponentsClosed Z` is `X.irreducibleComponentOpen Z`. -/
@[simp, grind =]
theorem otherComponentsClosed_compl (Z : Set X) :
    (X.otherComponentsClosed Z).compl = X.irreducibleComponentOpen Z := by
  ext1; rw [Closeds.coe_compl, coe_otherComponentsClosed]; rfl

/-- The reduced vanishing ideal sheaf cutting out `X.otherComponentsClosed Z` on `X`. -/
noncomputable def otherComponentsIdeal (Z : Set X) : X.IdealSheafData :=
  IdealSheafData.vanishingIdeal (X.otherComponentsClosed Z)

/-- Definitional characterization of `Scheme.otherComponentsIdeal`. -/
theorem otherComponentsIdeal_def (Z : Set X) :
    X.otherComponentsIdeal Z = IdealSheafData.vanishingIdeal (X.otherComponentsClosed Z) := by
  rw [otherComponentsIdeal]

/-- The support of `X.otherComponentsIdeal Z` is `X.otherComponentsClosed Z`. -/
@[simp, grind =]
theorem support_otherComponentsIdeal (Z : Set X) :
    (X.otherComponentsIdeal Z).support = X.otherComponentsClosed Z := by
  rw [otherComponentsIdeal_def]
  ext1; exact IdealSheafData.coe_support_vanishingIdeal (X.otherComponentsClosed Z)

/-- `(X.otherComponentsIdeal Z).support.compl = X.irreducibleComponentOpen Z`. -/
theorem support_compl_otherComponentsIdeal (Z : Set X) :
    (X.otherComponentsIdeal Z).support.compl = X.irreducibleComponentOpen Z := by
  rw [support_otherComponentsIdeal, otherComponentsClosed_compl]

/-- Open locus `⨆ Z, X.irreducibleComponentOpen Z.1` of points in a unique component. -/
def disjointComponentsOpen : X.Opens :=
  ⨆ Z : irreducibleComponents X, X.irreducibleComponentOpen Z.1

/-- Definitional characterization of `Scheme.disjointComponentsOpen`. -/
theorem disjointComponentsOpen_def :
    X.disjointComponentsOpen = ⨆ Z : irreducibleComponents X, X.irreducibleComponentOpen Z.1 := by
  rw [disjointComponentsOpen]

/-- Underlying carrier set of `X.disjointComponentsOpen`. -/
@[simp, grind =]
theorem coe_disjointComponentsOpen :
    (X.disjointComponentsOpen : Set X) =
      ⋃ Z ∈ irreducibleComponents X, (X.irreducibleComponentOpen Z : Set X) := by
  rw [disjointComponentsOpen_def, Opens.coe_iSup, Set.iUnion_coe_set]

/-- Membership characterization for `Scheme.disjointComponentsOpen`. -/
theorem mem_disjointComponentsOpen_iff {x : X} :
    x ∈ X.disjointComponentsOpen ↔
      ∃ Z ∈ irreducibleComponents X, x ∈ X.irreducibleComponentOpen Z := by
  rw [← SetLike.mem_coe, coe_disjointComponentsOpen, Set.mem_iUnion₂]
  simp only [SetLike.mem_coe, exists_prop]

/-! ### 2. Global saturation formula, radical identification, and reduced decomposition -/

/-- Global saturation formula: `irreducibleComponentIdeal` equals `(⊥).saturation _`. -/
theorem irreducibleComponentIdeal_eq_bot_saturation (Z : Set X)
    (hZ : Z ∈ irreducibleComponents X) :
    X.irreducibleComponentIdeal Z hZ =
      (⊥ : X.IdealSheafData).saturation (X.otherComponentsIdeal Z) :=
  (X.irreducibleComponentIdeal_def Z hZ).trans <|
    IdealSheafData.ker_opens_ι_eq_bot_saturation_of_eq_compl (X.otherComponentsIdeal Z)
      (X.support_compl_otherComponentsIdeal Z).symm

/-- The underlying support set of `X.irreducibleComponentIdeal Z hZ` is `Z`. -/
@[simp, grind =]
theorem coe_support_irreducibleComponentIdeal (Z : Set X) (hZ : Z ∈ irreducibleComponents X) :
    ((X.irreducibleComponentIdeal Z hZ).support : Set X) = Z := rfl

/-- The closed support of `X.irreducibleComponentIdeal Z hZ` is `Z` as a closed subset of `X`. -/
@[simp, grind =]
theorem support_irreducibleComponentIdeal (Z : Set X) (hZ : Z ∈ irreducibleComponents X) :
    (X.irreducibleComponentIdeal Z hZ).support =
      ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩ := by
  ext1; exact X.coe_support_irreducibleComponentIdeal Z hZ

/-- `X.irreducibleComponentIdeal Z hZ` lies in the reduced vanishing ideal sheaf of `Z`. -/
theorem irreducibleComponentIdeal_le_vanishingIdeal (Z : Set X)
    (hZ : Z ∈ irreducibleComponents X) :
    X.irreducibleComponentIdeal Z hZ ≤
      IdealSheafData.vanishingIdeal ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩ :=
  IdealSheafData.le_support_iff_le_vanishingIdeal.mp (X.support_irreducibleComponentIdeal Z hZ).ge

/-- `(X.irreducibleComponentIdeal Z hZ).radical` equals the reduced vanishing ideal sheaf of `Z`. -/
@[simp, grind =]
theorem radical_irreducibleComponentIdeal (Z : Set X) (hZ : Z ∈ irreducibleComponents X) :
    (X.irreducibleComponentIdeal Z hZ).radical =
      IdealSheafData.vanishingIdeal ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩ := by
  rw [← IdealSheafData.vanishingIdeal_support, X.support_irreducibleComponentIdeal Z hZ]

/-- On reduced Noetherian `X`, `X.irreducibleComponentIdeal Z hZ = vanishingIdeal Z`. -/
theorem irreducibleComponentIdeal_eq_vanishingIdeal_of_isReduced [IsReduced X] (Z : Set X)
    (hZ : Z ∈ irreducibleComponents X) :
    X.irreducibleComponentIdeal Z hZ =
      IdealSheafData.vanishingIdeal ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩ :=
  le_antisymm (X.irreducibleComponentIdeal_le_vanishingIdeal Z hZ) <|
    (X.irreducibleComponentIdeal_def Z hZ).symm ▸
      IdealSheafData.vanishingIdeal_le_ker_of_range_subset (X.irreducibleComponentOpen Z).ι
        ((Opens.range_ι _).trans_subset (subset_closure.trans
          (closure_sUnion_irreducibleComponents_sdiff_singleton
            NoetherianSpace.finite_irreducibleComponents Z hZ).le))

/-- On a reduced Noetherian scheme `X`, `X.irreducibleComponent Z hZ` is reduced. -/
instance isReduced_irreducibleComponent_of_isReduced [IsReduced X] (Z : Set X)
    (hZ : Z ∈ irreducibleComponents X) : IsReduced (X.irreducibleComponent Z hZ) := by
  change IsReduced (X.irreducibleComponentIdeal Z hZ).subscheme
  rw [X.irreducibleComponentIdeal_eq_vanishingIdeal_of_isReduced Z hZ]; infer_instance

/-- On a reduced Noetherian scheme `X`, `X.irreducibleComponent Z hZ` is an integral scheme. -/
instance isIntegral_irreducibleComponent_of_isReduced [IsReduced X] (Z : Set X)
    (hZ : Z ∈ irreducibleComponents X) : IsIntegral (X.irreducibleComponent Z hZ) :=
  isIntegral_of_irreducibleSpace_of_isReduced (X.irreducibleComponent Z hZ)

/-- On a reduced Noetherian scheme `X`, the infimum of component ideal sheaves is `⊥`. -/
@[simp, grind =]
theorem iInf_irreducibleComponentIdeal_of_isReduced [IsReduced X] :
    (⨅ Z : irreducibleComponents X, X.irreducibleComponentIdeal Z.1 Z.2) = ⊥ := by
  simp_rw [X.irreducibleComponentIdeal_eq_vanishingIdeal_of_isReduced]
  rw [← IdealSheafData.vanishingIdeal_iSup]
  have htop : (⨆ Z : irreducibleComponents X,
      (⟨Z.1, isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩ : Closeds X)) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ IsConcreteLE.le_iff.mp
      (le_iSup (fun Z : irreducibleComponents X ↦
        (⟨Z.1, isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩ : Closeds X))
        ⟨_root_.irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩)
      mem_irreducibleComponent
  rw [htop, IdealSheafData.vanishingIdeal_top, X.nilradical_eq_bot]

/-- `⨅ Z, X.irreducibleComponentIdeal Z.1 Z.2 = X.disjointComponentsOpen.ι.ker`. -/
theorem iInf_irreducibleComponentIdeal_eq_ker_disjointComponentsOpen :
    (⨅ Z : irreducibleComponents X, X.irreducibleComponentIdeal Z.1 Z.2) =
      X.disjointComponentsOpen.ι.ker := by
  rw [X.disjointComponentsOpen_def]
  let f : irreducibleComponents X → X.Opens := fun Z ↦ X.irreducibleComponentOpen Z.1
  change (⨅ Z : irreducibleComponents X, X.irreducibleComponentIdeal Z.1 Z.2) = (⨆ Z, f Z).ι.ker
  rw [← ((⨆ Z, f Z).ι).iInf_ker_openCover_map_comp (Opens.iSupOpenCover f)]
  refine iInf_congr fun Z ↦ (X.irreducibleComponentIdeal_def Z.1 Z.2).trans ?_
  change (f Z).ι.ker = (X.homOfLE (le_iSup f Z) ≫ (⨆ Z, f Z).ι).ker; rw [X.homOfLE_ι]

/-- Pairwise disjoint irreducible components imply `X.disjointComponentsOpen = ⊤`. -/
theorem disjointComponentsOpen_eq_top_of_pairwise_disjoint
    (hdisj : (irreducibleComponents X).Pairwise Disjoint) :
    X.disjointComponentsOpen = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ X.mem_disjointComponentsOpen_iff.mpr
    ⟨_root_.irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x, ?_⟩
  change x ∈ (⋃₀ (irreducibleComponents X \ {_root_.irreducibleComponent x}))ᶜ
  rw [Set.mem_compl_iff, Set.mem_sUnion]; rintro ⟨W, ⟨hW, hWne⟩, hxW⟩
  exact Set.disjoint_left.mp
    (hdisj (irreducibleComponent_mem_irreducibleComponents x) hW (Ne.symm hWne))
    mem_irreducibleComponent hxW

/-- Pairwise disjoint components imply `⨅ Z, X.irreducibleComponentIdeal Z.1 Z.2 = ⊥`. -/
theorem iInf_irreducibleComponentIdeal_eq_bot_of_pairwise_disjoint
    (hdisj : (irreducibleComponents X).Pairwise Disjoint) :
    (⨅ Z : irreducibleComponents X, X.irreducibleComponentIdeal Z.1 Z.2) = ⊥ := by
  rw [X.iInf_irreducibleComponentIdeal_eq_ker_disjointComponentsOpen,
    X.disjointComponentsOpen_eq_top_of_pairwise_disjoint hdisj]
  have : IsIso (⊤ : X.Opens).ι := X.topIso.isIso_hom
  exact (⊤ : X.Opens).ι.ker_eq_bot_of_isIso

end AlgebraicGeometry.Scheme

/-! ### 3. Affine minimal-prime saturation formula and generic-stalk filtration -/

namespace Ideal

section Semiring

variable (R : Type*) [CommSemiring R]

/-- Intersection `sInf (minimalPrimes R \ {p})` of minimal primes distinct from `p`. -/
def otherMinimalPrimesIdeal (p : Ideal R) : Ideal R := sInf (minimalPrimes R \ {p})

/-- Definitional characterization of `Ideal.otherMinimalPrimesIdeal`. -/
theorem otherMinimalPrimesIdeal_def (p : Ideal R) :
    otherMinimalPrimesIdeal R p = sInf (minimalPrimes R \ {p}) := by rw [otherMinimalPrimesIdeal]

/-- The minimal-prime component ideal `(0 : (otherMinimalPrimesIdeal R p)^∞)` in `R`. -/
def minimalPrimeComponentIdeal (p : Ideal R) : Ideal R :=
  ⨆ n : ℕ, (⊥ : Ideal R).colon ((otherMinimalPrimesIdeal R p ^ n : Ideal R) : Set R)

/-- Definitional characterization of `Ideal.minimalPrimeComponentIdeal`. -/
theorem minimalPrimeComponentIdeal_def (p : Ideal R) :
    minimalPrimeComponentIdeal R p =
      ⨆ n : ℕ, (⊥ : Ideal R).colon ((otherMinimalPrimesIdeal R p ^ n : Ideal R) : Set R) := by
  rw [minimalPrimeComponentIdeal]

/-- Characterization of `Ideal.minimalPrimeComponentIdeal R p` via annihilators. -/
theorem minimalPrimeComponentIdeal_eq_iSup_annihilator (p : Ideal R) :
    minimalPrimeComponentIdeal R p = ⨆ n : ℕ, (otherMinimalPrimesIdeal R p ^ n).annihilator := by
  rw [minimalPrimeComponentIdeal_def]; simp_rw [Submodule.bot_colon]

/-- Carrier-set union formula for `Ideal.minimalPrimeComponentIdeal R p`. -/
theorem coe_minimalPrimeComponentIdeal (p : Ideal R) :
    ((minimalPrimeComponentIdeal R p : Ideal R) : Set R) =
      ⋃ n : ℕ, (((⊥ : Ideal R).colon
        ((otherMinimalPrimesIdeal R p ^ n : Ideal R) : Set R) : Ideal R) : Set R) := by
  rw [minimalPrimeComponentIdeal_def]
  exact Submodule.coe_iSup_of_directed _
    (Monotone.directed_le fun _ _ hmn ↦ Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right hmn))

variable {R}

/-- `Ideal.otherMinimalPrimesIdeal R p` is a radical ideal. -/
theorem isRadical_otherMinimalPrimesIdeal (p : Ideal R) :
    (otherMinimalPrimesIdeal R p).IsRadical := by
  rw [otherMinimalPrimesIdeal_def, sInf_eq_iInf']
  exact Ideal.isRadical_iInf _ fun q ↦ q.2.1.isPrime.isRadical

/-- When `minimalPrimes R = {p}`, `Ideal.otherMinimalPrimesIdeal R p = ⊤`. -/
theorem otherMinimalPrimesIdeal_eq_top_of_minimalPrimes_eq_singleton {p : Ideal R}
    (h : minimalPrimes R = {p}) : otherMinimalPrimesIdeal R p = ⊤ := by
  rw [otherMinimalPrimesIdeal_def, h, Set.sdiff_self, sInf_empty]

/-- Membership characterization for `Ideal.minimalPrimeComponentIdeal R p`. -/
theorem mem_minimalPrimeComponentIdeal_iff {p : Ideal R} {r : R} :
    r ∈ minimalPrimeComponentIdeal R p ↔
      ∃ n : ℕ, ∀ x ∈ otherMinimalPrimesIdeal R p ^ n, r * x = 0 := by
  rw [← SetLike.mem_coe, coe_minimalPrimeComponentIdeal, Set.mem_iUnion]
  exact exists_congr fun _ ↦ by
    simp only [SetLike.mem_coe, Submodule.mem_colon, smul_eq_mul, Ideal.mem_bot]

end Semiring

end Ideal

namespace AlgebraicGeometry.Scheme
private lemma bijective_ΓSpecIso_inv (R : Type u) [CommRing R] :
    Function.Bijective (Scheme.ΓSpecIso (.of R)).inv.hom :=
  ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv

private lemma ideal_top_ofIdealTop_Spec {R : Type u} [CommRing R]
    (K : Ideal Γ(Spec (.of R), ⊤)) :
    (IdealSheafData.ofIdealTop K).ideal ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ = K :=
  IdealSheafData.equivOfIsAffine.apply_symm_apply K

private lemma vanishingIdeal_zeroLocus_Spec {R : Type u} [CommRing R] (J : Ideal R) :
    IdealSheafData.vanishingIdeal
        (⟨PrimeSpectrum.zeroLocus (J : Set R), PrimeSpectrum.isClosed_zeroLocus _⟩ :
          Closeds (Spec (.of R))) =
      IdealSheafData.ofIdealTop (J.radical.map (Scheme.ΓSpecIso (.of R)).inv.hom) := by
  let I : (Spec (.of R)).IdealSheafData :=
    IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso (.of R)).inv.hom)
  have hsupp : I.support =
      ⟨PrimeSpectrum.zeroLocus (J : Set R), PrimeSpectrum.isClosed_zeroLocus _⟩ := by
    ext1; change (Spec (.of R)).zeroLocus _ = PrimeSpectrum.zeroLocus (J : Set R)
    rw [Spec_zeroLocus]
    exact congrArg PrimeSpectrum.zeroLocus (congrArg SetLike.coe
      (Ideal.comap_map_of_bijective _ (bijective_ΓSpecIso_inv R)))
  rw [← hsupp, IdealSheafData.vanishingIdeal_support]; apply IdealSheafData.ext_of_isAffine
  rw [IdealSheafData.radical_ideal, ideal_top_ofIdealTop_Spec, ideal_top_ofIdealTop_Spec]
  let e : R ≃+* Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  have he : (Scheme.ΓSpecIso (.of R)).inv.hom = e.toRingHom := rfl
  have hmem (K : Ideal R) (x : R) : e x ∈ K.map e.toRingHom ↔ x ∈ K :=
    (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).trans
      ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx.symm ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [he]; ext s; obtain ⟨r, rfl⟩ := e.surjective s; rw [Ideal.mem_radical_iff, hmem]
  change (∃ n, e r ^ n ∈ _) ↔ _; simp_rw [← map_pow, hmem]; rfl

/-- For `p ∈ minimalPrimes R`, `zeroLocus p` is an irreducible component of `Spec (.of R)`. -/
theorem zeroLocus_mem_irreducibleComponents_of_mem_minimalPrimes {R : Type u} [CommRing R]
    {p : Ideal R} (hp : p ∈ minimalPrimes R) :
    (PrimeSpectrum.zeroLocus (p : Set R) : Set (Spec (.of R))) ∈
      irreducibleComponents (Spec (.of R)) :=
  PrimeSpectrum.zeroLocus_ideal_mem_irreducibleComponents.mpr
    (hp.isPrime.isRadical.radical.symm ▸ hp)

/-- On `Spec (.of R)`, `otherComponentsIdeal` corresponds to `Ideal.otherMinimalPrimesIdeal R p`. -/
theorem otherComponentsIdeal_Spec_eq_ofIdealTop {R : Type u} [CommRing R] [IsNoetherianRing R]
    {p : Ideal R} (hp : p ∈ minimalPrimes R) :
    (Spec (.of R)).otherComponentsIdeal
        (PrimeSpectrum.zeroLocus (p : Set R) : Set (Spec (.of R))) =
      IdealSheafData.ofIdealTop
        ((Ideal.otherMinimalPrimesIdeal R p).map (Scheme.ΓSpecIso (.of R)).inv.hom) := by
  let Zp : Set (Spec (.of R)) := PrimeSpectrum.zeroLocus (p : Set R)
  change (Spec (.of R)).otherComponentsIdeal Zp = _
  have hfin : (minimalPrimes R \ {p}).Finite :=
    (minimalPrimes.finite_of_isNoetherianRing R).sdiff
  have hloc : PrimeSpectrum.zeroLocus ((Ideal.otherMinimalPrimesIdeal R p : Ideal R) : Set R) =
      ⋃₀ (irreducibleComponents (PrimeSpectrum R) \ {PrimeSpectrum.zeroLocus (p : Set R)}) := by
    rw [Ideal.otherMinimalPrimesIdeal_def]
    have hloc1 : PrimeSpectrum.zeroLocus ((sInf (minimalPrimes R \ {p}) : Ideal R) : Set R) =
        ⋃ q ∈ minimalPrimes R \ {p}, PrimeSpectrum.zeroLocus (q : Set R) := by
      classical
      refine hfin.induction_on (minimalPrimes R \ {p}) (by simp) fun {_ _} _ _ ih ↦ ?_
      rw [sInf_insert, PrimeSpectrum.zeroLocus_inf, ih, Set.biUnion_insert]
    rw [hloc1, ← PrimeSpectrum.zeroLocus_minimalPrimes R]; ext x
    simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_sUnion, Set.mem_image,
      Function.comp_apply]
    refine ⟨?_, fun ⟨_, ⟨⟨q, hq, rfl⟩, hZne⟩, hxZ⟩ ↦
      ⟨q, ⟨hq, fun hqp ↦ hZne (congrArg (PrimeSpectrum.zeroLocus ∘ SetLike.coe) hqp)⟩, hxZ⟩⟩
    rintro ⟨q, ⟨hq, hqp⟩, hxq⟩
    refine ⟨PrimeSpectrum.zeroLocus (q : Set R), ⟨⟨q, hq, rfl⟩, fun heq ↦ hqp ?_⟩, hxq⟩
    have h1 := congrArg PrimeSpectrum.vanishingIdeal heq
    rwa [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hq.isPrime.isRadical.radical,
      PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hp.isPrime.isRadical.radical] at h1
  have hcl : (Spec (.of R)).otherComponentsClosed Zp =
      ⟨PrimeSpectrum.zeroLocus ((Ideal.otherMinimalPrimesIdeal R p : Ideal R) : Set R),
        PrimeSpectrum.isClosed_zeroLocus _⟩ := by ext1; exact hloc.symm
  rw [otherComponentsIdeal_def (Spec (.of R)) Zp, hcl, vanishingIdeal_zeroLocus_Spec,
    (Ideal.isRadical_otherMinimalPrimesIdeal p).radical]

/-- On `Spec (.of R)`, `irreducibleComponentIdeal` corresponds to `minimalPrimeComponentIdeal`. -/
theorem irreducibleComponentIdeal_Spec_eq_ofIdealTop {R : Type u} [CommRing R] [IsNoetherianRing R]
    {p : Ideal R} (hp : p ∈ minimalPrimes R) :
    (Spec (.of R)).irreducibleComponentIdeal
        (PrimeSpectrum.zeroLocus (p : Set R) : Set (Spec (.of R)))
        (zeroLocus_mem_irreducibleComponents_of_mem_minimalPrimes hp) =
      IdealSheafData.ofIdealTop
        ((Ideal.minimalPrimeComponentIdeal R p).map (Scheme.ΓSpecIso (.of R)).inv.hom) := by
  let Zp : Set (Spec (.of R)) := PrimeSpectrum.zeroLocus (p : Set R)
  have hZp := zeroLocus_mem_irreducibleComponents_of_mem_minimalPrimes hp
  change (Spec (.of R)).irreducibleComponentIdeal Zp hZp = _
  rw [irreducibleComponentIdeal_eq_bot_saturation (Spec (.of R)) Zp hZp,
    otherComponentsIdeal_Spec_eq_ofIdealTop hp,
    IdealSheafData.bot_saturation_ofIdealTop_map_ΓSpecIso_inv,
    ← Ideal.minimalPrimeComponentIdeal_eq_iSup_annihilator]

end AlgebraicGeometry.Scheme

namespace Ideal

variable {R : Type*} [CommRing R]

/-- For `p ∈ minimalPrimes R` in a Noetherian ring `R`, `¬ otherMinimalPrimesIdeal R p ≤ p`. -/
theorem not_otherMinimalPrimesIdeal_le [IsNoetherianRing R] {p : Ideal R}
    (hp : p ∈ minimalPrimes R) : ¬ otherMinimalPrimesIdeal R p ≤ p := by
  intro hle
  obtain ⟨g, hgP, hforall⟩ := Ideal.exists_notMem_forall_le_of_mem_minimalPrimes (⊥ : Ideal R)
    (minimalPrimes.finite_of_isNoetherianRing R) hp
  refine hgP (hle (Ideal.mem_sInf.mpr fun q ⟨hq, hqp⟩ ↦ ?_))
  by_contra hgq
  exact hqp (le_antisymm (hq.2 hp.1 (hforall q hq.isPrime bot_le hgq))
    (hforall q hq.isPrime bot_le hgq))

/-- `minimalPrimeComponentIdeal R p ≤ RingHom.ker (algebraMap R Rp)` for `p ∈ minimalPrimes R`. -/
theorem minimalPrimeComponentIdeal_le_ker_localization [IsNoetherianRing R] {p : Ideal R}
    [p.IsPrime] (hp : p ∈ minimalPrimes R) (Rp : Type*) [CommRing Rp] [Algebra R Rp]
    [IsLocalization.AtPrime Rp p] :
    minimalPrimeComponentIdeal R p ≤ RingHom.ker (algebraMap R Rp) := by
  obtain ⟨s, hsJ, hsp⟩ : ∃ s ∈ otherMinimalPrimesIdeal R p, s ∉ p := by
    by_contra! hall; exact not_otherMinimalPrimesIdeal_le hp hall
  intro r hr; obtain ⟨n, hn⟩ := mem_minimalPrimeComponentIdeal_iff.mp hr
  rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.primeCompl Rp]
  exact ⟨⟨s ^ n, p.primeCompl.pow_mem hsp n⟩,
    (mul_comm (s ^ n) r).trans (hn (s ^ n) (Ideal.pow_mem_pow hsJ n))⟩

/-- Second inclusion in the generic-stalk filtration: `RingHom.ker (algebraMap R Rp) ≤ p`. -/
theorem ker_localization_le_self {p : Ideal R} [hprime : p.IsPrime] (Rp : Type*) [CommRing Rp]
    [Algebra R Rp] [IsLocalization.AtPrime Rp p] :
    RingHom.ker (algebraMap R Rp) ≤ p := fun r hr ↦ by
  obtain ⟨⟨s, hsp⟩, hsr⟩ :=
    (IsLocalization.map_eq_zero_iff p.primeCompl Rp r).mp (RingHom.mem_ker.mp hr)
  exact (hprime.mem_or_mem ((hsr : s * r = 0) ▸ p.zero_mem)).resolve_left hsp

/-- `(minimalPrimeComponentIdeal R p).radical = p` for `p ∈ minimalPrimes R` in Noetherian `R`. -/
@[simp, grind =]
theorem radical_minimalPrimeComponentIdeal [IsNoetherianRing R] {p : Ideal R}
    (hp : p ∈ minimalPrimes R) : (minimalPrimeComponentIdeal R p).radical = p := by
  have := hp.isPrime
  refine le_antisymm ((Ideal.radical_mono (minimalPrimeComponentIdeal_le_ker_localization hp
      (Localization.AtPrime p))).trans
      ((Ideal.radical_mono (ker_localization_le_self (Localization.AtPrime p))).trans_eq
        hp.isPrime.isRadical.radical)) ?_
  have hmul : p * otherMinimalPrimesIdeal R p ≤ nilradical R := Ideal.mul_le.mpr fun r hr s hs ↦ by
    rw [nilradical, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    exact fun q hq ↦ (eq_or_ne q p).elim (fun h ↦ h.symm ▸ p.mul_mem_right s hr)
      (fun hqp ↦ q.mul_mem_left r (Ideal.mem_sInf.mp hs ⟨hq, hqp⟩))
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hmul
    (IsNoetherian.noetherian (p * otherMinimalPrimesIdeal R p))
  exact fun r hr ↦ ⟨n, mem_minimalPrimeComponentIdeal_iff.mpr ⟨n, fun x hx ↦
    hn (mul_pow p (otherMinimalPrimesIdeal R p) n ▸
      Ideal.mul_mem_mul (Ideal.pow_mem_pow hr n) hx)⟩⟩

/-- `(RingHom.ker (algebraMap R Rp)).radical = p` for `p ∈ minimalPrimes R` in Noetherian `R`. -/
theorem radical_ker_localization [IsNoetherianRing R] {p : Ideal R} [p.IsPrime]
    (hp : p ∈ minimalPrimes R) (Rp : Type*) [CommRing Rp] [Algebra R Rp]
    [IsLocalization.AtPrime Rp p] : (RingHom.ker (algebraMap R Rp)).radical = p :=
  le_antisymm
    ((Ideal.radical_mono (ker_localization_le_self Rp)).trans_eq hp.isPrime.isRadical.radical)
    ((radical_minimalPrimeComponentIdeal hp).symm.trans_le
      (Ideal.radical_mono (minimalPrimeComponentIdeal_le_ker_localization hp Rp)))

/-- Over reduced Noetherian `R`, `minimalPrimeComponentIdeal R p = p` for `p ∈ minimalPrimes R`. -/
theorem minimalPrimeComponentIdeal_eq_self_of_isReduced [IsNoetherianRing R] [IsReduced R]
    {p : Ideal R} (hp : p ∈ minimalPrimes R) : minimalPrimeComponentIdeal R p = p := by
  have := hp.isPrime
  refine le_antisymm ((minimalPrimeComponentIdeal_le_ker_localization hp
    (Localization.AtPrime p)).trans (ker_localization_le_self (Localization.AtPrime p)))
    fun r hr ↦ ?_
  obtain ⟨k, hkr⟩ : r ∈ (minimalPrimeComponentIdeal R p).radical := by
    rwa [radical_minimalPrimeComponentIdeal hp]
  obtain ⟨n, hn⟩ := mem_minimalPrimeComponentIdeal_iff.mp hkr
  refine mem_minimalPrimeComponentIdeal_iff.mpr ⟨1, fun x hx ↦ ?_⟩
  rw [pow_one] at hx
  let m : ℕ := max k n + 1
  obtain ⟨c, hc⟩ := pow_dvd_pow r (show k ≤ m by omega)
  obtain ⟨d, hd⟩ := pow_dvd_pow x (show n ≤ m by omega)
  have h0 : r ^ k * x ^ n = 0 := hn (x ^ n) (Ideal.pow_mem_pow hx n)
  exact IsNilpotent.eq_zero ⟨m, by
    rw [mul_pow, hc, hd, show r ^ k * c * (x ^ n * d) = (r ^ k * x ^ n) * (c * d) by ring,
      h0, zero_mul]⟩

/-- Over reduced Noetherian `R`, `RingHom.ker (algebraMap R Rp) = p` for `p ∈ minimalPrimes R`. -/
theorem ker_localization_eq_self_of_isReduced [IsNoetherianRing R] [IsReduced R] {p : Ideal R}
    [p.IsPrime] (hp : p ∈ minimalPrimes R) (Rp : Type*) [CommRing Rp] [Algebra R Rp]
    [IsLocalization.AtPrime Rp p] : RingHom.ker (algebraMap R Rp) = p :=
  le_antisymm (ker_localization_le_self Rp)
    ((minimalPrimeComponentIdeal_eq_self_of_isReduced hp).symm.trans_le
      (minimalPrimeComponentIdeal_le_ker_localization hp Rp))

end Ideal

/-! ### 4. Embedded-prime obstructions over `ℚ` -/

namespace AlgebraicGeometry.Scheme.EmbeddedObstructions

private noncomputable abbrev polySplit : MvPolynomial (Fin 2) ℚ ≃+* (MvPolynomial (Fin 1) ℚ)[X] :=
  (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv

private lemma mem_span_X0_pow_iff (n : ℕ) (F : MvPolynomial (Fin 2) ℚ) :
    F ∈ (Ideal.span {MvPolynomial.X 0 ^ n} : Ideal (MvPolynomial (Fin 2) ℚ)) ↔
      ∀ d < n, (polySplit F).coeff d = 0 := by
  rw [Ideal.mem_span_singleton, ← map_dvd_iff polySplit, map_pow, AlgEquiv.coe_toRingEquiv,
    MvPolynomial.finSuccEquiv_X_zero,
    Polynomial.X_pow_dvd_iff]

private lemma mem_span_X0_iff (F : MvPolynomial (Fin 2) ℚ) :
    F ∈ (Ideal.span {MvPolynomial.X 0} : Ideal (MvPolynomial (Fin 2) ℚ)) ↔
      (polySplit F).coeff 0 = 0 := by simpa using mem_span_X0_pow_iff 1 F

private lemma mem_span_X0_sq_iff (F : MvPolynomial (Fin 2) ℚ) :
    F ∈ (Ideal.span {MvPolynomial.X 0 ^ 2} : Ideal (MvPolynomial (Fin 2) ℚ)) ↔
      (polySplit F).coeff 0 = 0 ∧ (polySplit F).coeff 1 = 0 :=
  (mem_span_X0_pow_iff 2 F).trans ⟨fun h ↦ ⟨h 0 (by omega), h 1 (by omega)⟩,
    fun ⟨h0, h1⟩ d hd ↦ by interval_cases d <;> assumption⟩

private noncomputable def swapVars : MvPolynomial (Fin 2) ℚ ≃+* MvPolynomial (Fin 2) ℚ :=
  (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv

private lemma isPrime_span_X (j : Fin 2) :
    (Ideal.span {MvPolynomial.X j} : Ideal (MvPolynomial (Fin 2) ℚ)).IsPrime := by
  have h0 : (Ideal.span {MvPolynomial.X 0} : Ideal (MvPolynomial (Fin 2) ℚ)).IsPrime := by
    let φ : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 1) ℚ :=
      Polynomial.constantCoeff.comp polySplit.toRingHom
    have hker : RingHom.ker φ = Ideal.span {MvPolynomial.X 0} := by
      ext F
      simpa [φ, RingHom.mem_ker, Polynomial.constantCoeff_apply] using (mem_span_X0_iff F).symm
    exact hker ▸ RingHom.ker_isPrime φ
  fin_cases j
  · exact h0
  · have hmap : (Ideal.span {MvPolynomial.X 0}).map swapVars.toRingHom =
        Ideal.span {MvPolynomial.X 1} := by simp [Ideal.map_span, swapVars]
    exact hmap ▸ Ideal.map_isPrime_of_equiv swapVars

private lemma X_notMem_span_other :
    MvPolynomial.X 1 ∉ (Ideal.span {MvPolynomial.X 0} : Ideal (MvPolynomial (Fin 2) ℚ)) ∧
      MvPolynomial.X 0 ∉ (Ideal.span {MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 2) ℚ)) := by
  have h10 : MvPolynomial.X 1 ∉
      (Ideal.span {MvPolynomial.X 0} : Ideal (MvPolynomial (Fin 2) ℚ)) := by
    have hX1 : polySplit (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) :=
      MvPolynomial.finSuccEquiv_X_succ (j := 0)
    rw [mem_span_X0_iff, hX1, Polynomial.coeff_C_zero]; exact MvPolynomial.X_ne_zero 0
  refine ⟨h10, fun hx ↦ h10 ?_⟩
  rw [Ideal.mem_span_singleton, ← map_dvd_iff swapVars] at hx
  simpa [swapVars, Ideal.mem_span_singleton] using hx

private lemma map_quotientMk_span_X_isPrime {I : Ideal (MvPolynomial (Fin 2) ℚ)} (j : Fin 2)
    (hI : I ≤ Ideal.span {MvPolynomial.X j}) :
    (Ideal.span {Ideal.Quotient.mk I (MvPolynomial.X j)}).IsPrime := by
  have := isPrime_span_X j; rw [← Set.image_singleton, ← Ideal.map_span]
  exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])

private lemma comap_quotientMk_span_X {I : Ideal (MvPolynomial (Fin 2) ℚ)} (j : Fin 2)
    (hI : I ≤ Ideal.span {MvPolynomial.X j}) :
    (Ideal.span {Ideal.Quotient.mk I (MvPolynomial.X j)}).comap (Ideal.Quotient.mk I) =
      Ideal.span {MvPolynomial.X j} := by
  rw [← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hI]

private lemma span_X0_inf_span_X1 :
    (Ideal.span {MvPolynomial.X 0} : Ideal (MvPolynomial (Fin 2) ℚ)) ⊓
      Ideal.span {MvPolynomial.X 1} = Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1} := by
  refine le_antisymm (fun F hF ↦ ?_) (le_inf
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨MvPolynomial.X 1, rfl⟩))
    ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton.mpr ⟨MvPolynomial.X 0, mul_comm _ _⟩)))
  obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton.mp
    (hF.1 : F ∈ (Ideal.span {MvPolynomial.X 0} : Ideal (MvPolynomial (Fin 2) ℚ)))
  obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton.mp
    (((isPrime_span_X 1).mem_or_mem hF.2).resolve_left X_notMem_span_other.2)
  exact Ideal.mem_span_singleton.mpr ⟨H, by ring⟩

private lemma not_mem_of_eval_eq_X_sq {I : Ideal (MvPolynomial (Fin 2) ℚ)}
    {p : MvPolynomial (Fin 2) ℚ} (b : ℚ[X])
    (hI : I.map (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, b]) ≤
      Ideal.span {Polynomial.X ^ 3})
    (hp : (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, b]) p = Polynomial.X ^ 2) :
    p ∉ I := fun hmem ↦ by
  have hdvd : (Polynomial.X : ℚ[X]) ^ 3 ∣ Polynomial.X ^ 2 :=
    Ideal.mem_span_singleton.mp (hp ▸ hI (Ideal.mem_map_of_mem _ hmem))
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero 2 Polynomial.X_ne_zero)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hdeg; omega

/-! #### 4(a). Two components meeting at an embedded prime: `ℚ[X, Y] / (X²Y, XY²)` -/

/-- The defining ideal `(X²Y, XY²) ⊆ ℚ[X, Y]` of the planar cross with an embedded fat point. -/
noncomputable abbrev crossRelIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2}

/-- The Noetherian coordinate ring `R₁ = ℚ[X, Y] / (X²Y, XY²)`. -/
abbrev CrossRing : Type := MvPolynomial (Fin 2) ℚ ⧸ crossRelIdeal

/-- Residue class `x ∈ CrossRing` of `X₀`. -/
noncomputable abbrev crossX : CrossRing := Ideal.Quotient.mk crossRelIdeal (MvPolynomial.X 0)

/-- Residue class `y ∈ CrossRing` of `X₁`. -/
noncomputable abbrev crossY : CrossRing := Ideal.Quotient.mk crossRelIdeal (MvPolynomial.X 1)

/-- The minimal prime `(x) ⊆ CrossRing`. -/
noncomputable abbrev crossPrimeX : Ideal CrossRing := Ideal.span {crossX}

/-- The minimal prime `(y) ⊆ CrossRing`. -/
noncomputable abbrev crossPrimeY : Ideal CrossRing := Ideal.span {crossY}

private lemma crossRelIdeal_le_span_X (j : Fin 2) :
    crossRelIdeal ≤ Ideal.span {MvPolynomial.X j} := by
  fin_cases j
  · rw [Fin.zero_eta, Ideal.span_le]; rintro p (rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr ⟨MvPolynomial.X 0 * MvPolynomial.X 1, by ring⟩
    · exact Ideal.mem_span_singleton.mpr ⟨MvPolynomial.X 1 ^ 2, by ring⟩
  · rw [Fin.mk_one, Ideal.span_le]; rintro p (rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr ⟨MvPolynomial.X 0 ^ 2, by ring⟩
    · exact Ideal.mem_span_singleton.mpr ⟨MvPolynomial.X 0 * MvPolynomial.X 1, by ring⟩

/-- The ideal `crossPrimeX = (x)` is prime in `CrossRing`. -/
theorem isPrime_crossPrimeX : crossPrimeX.IsPrime :=
  map_quotientMk_span_X_isPrime 0 (crossRelIdeal_le_span_X 0)

/-- The ideal `crossPrimeY = (y)` is prime in `CrossRing`. -/
theorem isPrime_crossPrimeY : crossPrimeY.IsPrime :=
  map_quotientMk_span_X_isPrime 1 (crossRelIdeal_le_span_X 1)

/-- The coordinate ring `CrossRing` is Noetherian. -/
theorem isNoetherianRing_crossRing : IsNoetherianRing CrossRing := inferInstance

/-- The coordinate ring `CrossRing` is nontrivial. -/
instance nontrivial_crossRing : Nontrivial CrossRing :=
  Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (isPrime_span_X 0).ne_top (top_le_iff.mp (htop ▸ crossRelIdeal_le_span_X 0))

private lemma cross_notMem_other : crossX ∉ crossPrimeY ∧ crossY ∉ crossPrimeX :=
  ⟨fun hx ↦ X_notMem_span_other.2
      (comap_quotientMk_span_X 1 (crossRelIdeal_le_span_X 1) ▸ Ideal.mem_comap.mpr hx),
    fun hy ↦ X_notMem_span_other.1
      (comap_quotientMk_span_X 0 (crossRelIdeal_le_span_X 0) ▸ Ideal.mem_comap.mpr hy)⟩

/-- The minimal primes `(x)` and `(y)` of `CrossRing` are distinct. -/
theorem crossPrimeX_ne_crossPrimeY : crossPrimeX ≠ crossPrimeY := fun heq ↦
  cross_notMem_other.1 (heq ▸ Ideal.subset_span rfl)

/-- The affine scheme `Spec (.of CrossRing)` has nontrivial underlying point space. -/
instance nontrivial_Spec_crossRing : Nontrivial (Spec (.of CrossRing)) :=
  ⟨⟨crossPrimeX, isPrime_crossPrimeX⟩, ⟨crossPrimeY, isPrime_crossPrimeY⟩, fun h ↦
    crossPrimeX_ne_crossPrimeY (congrArg PrimeSpectrum.asIdeal h)⟩

private lemma prime_ge_crossPrimeX_or_crossPrimeY (q : Ideal CrossRing) [hq : q.IsPrime] :
    crossPrimeX ≤ q ∨ crossPrimeY ≤ q := by
  have hxy2 : crossX ^ 2 * crossY = 0 := by
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  exact (hq.mem_or_mem (hxy2 ▸ q.zero_mem)).imp
    (fun hx2 ↦ (Ideal.span_singleton_le_iff_mem q).mpr (hq.mem_of_pow_mem 2 hx2))
    ((Ideal.span_singleton_le_iff_mem q).mpr ·)

/-- The minimal primes of `CrossRing = ℚ[X, Y] / (X²Y, XY²)` are precisely `{(x), (y)}`. -/
theorem minimalPrimes_crossRing : minimalPrimes CrossRing = {crossPrimeX, crossPrimeY} := by
  ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hq ↦ ?_, ?_⟩
  · have := hq.isPrime
    exact (prime_ge_crossPrimeX_or_crossPrimeY q).imp
      (fun hxq ↦ le_antisymm (hq.2 ⟨isPrime_crossPrimeX, bot_le⟩ hxq) hxq)
      (fun hyq ↦ le_antisymm (hq.2 ⟨isPrime_crossPrimeY, bot_le⟩ hyq) hyq)
  · rintro (rfl | rfl)
    · exact ⟨⟨isPrime_crossPrimeX, bot_le⟩, fun r ⟨_, _⟩ hrle ↦
        (prime_ge_crossPrimeX_or_crossPrimeY r).resolve_right fun hyr ↦
          cross_notMem_other.2 (hrle (hyr (Ideal.subset_span rfl)))⟩
    · exact ⟨⟨isPrime_crossPrimeY, bot_le⟩, fun r ⟨_, _⟩ hrle ↦
        (prime_ge_crossPrimeX_or_crossPrimeY r).resolve_left fun hxr ↦
          cross_notMem_other.1 (hrle (hxr (Ideal.subset_span rfl)))⟩

private lemma componentIdeal_eq_self_of_pair {R : Type*} [CommRing R] [IsNoetherianRing R]
    {x y : R} [(Ideal.span {x}).IsPrime]
    (hmin : minimalPrimes R = {Ideal.span {x}, Ideal.span {y}})
    (hne : Ideal.span {x} ≠ Ideal.span {y}) (hxy2 : x * y ^ 2 = 0) :
    Ideal.minimalPrimeComponentIdeal R (Ideal.span {x}) = Ideal.span {x} := by
  have hp_mem : Ideal.span {x} ∈ minimalPrimes R := hmin ▸ Set.mem_insert _ _
  refine le_antisymm ((Ideal.minimalPrimeComponentIdeal_le_ker_localization hp_mem
    (Localization.AtPrime (Ideal.span {x}))).trans
      (Ideal.ker_localization_le_self (Localization.AtPrime (Ideal.span {x})))) ?_
  have hother : Ideal.otherMinimalPrimesIdeal R (Ideal.span {x}) = Ideal.span {y} := by
    rw [Ideal.otherMinimalPrimesIdeal_def, hmin]
    have hdiff : ({Ideal.span {x}, Ideal.span {y}} : Set (Ideal R)) \ {Ideal.span {x}} =
        {Ideal.span {y}} := by
      ext r; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hr, hne'⟩ ↦ hr.resolve_left hne', fun hr ↦ ⟨Or.inr hr, hr ▸ hne.symm⟩⟩
    rw [hdiff, sInf_singleton]
  refine (Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_minimalPrimeComponentIdeal_iff.mpr ⟨2, fun z hz ↦ ?_⟩)
  rw [hother, Ideal.span_singleton_pow] at hz
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hz; rw [← mul_assoc, hxy2, zero_mul]

/-- In `CrossRing`, `Ideal.minimalPrimeComponentIdeal CrossRing crossPrimeX = crossPrimeX`. -/
theorem minimalPrimeComponentIdeal_crossPrimeX :
    Ideal.minimalPrimeComponentIdeal CrossRing crossPrimeX = crossPrimeX := by
  have := isPrime_crossPrimeX
  refine componentIdeal_eq_self_of_pair minimalPrimes_crossRing crossPrimeX_ne_crossPrimeY ?_
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- In `CrossRing`, `Ideal.minimalPrimeComponentIdeal CrossRing crossPrimeY = crossPrimeY`. -/
theorem minimalPrimeComponentIdeal_crossPrimeY :
    Ideal.minimalPrimeComponentIdeal CrossRing crossPrimeY = crossPrimeY := by
  have := isPrime_crossPrimeY
  refine componentIdeal_eq_self_of_pair (minimalPrimes_crossRing.trans (Set.pair_comm _ _))
    crossPrimeX_ne_crossPrimeY.symm ?_
  rw [mul_comm, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

/-- In `CrossRing`, the intersection `(x) ⊓ (y)` equals `(xy)`. -/
theorem crossPrimeX_inf_crossPrimeY :
    crossPrimeX ⊓ crossPrimeY = Ideal.span {crossX * crossY} := by
  refine le_antisymm (fun r hr ↦ ?_) (le_inf
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨crossY, rfl⟩))
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨crossX, mul_comm _ _⟩)))
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hF0 : F ∈ Ideal.span {MvPolynomial.X 0} :=
    comap_quotientMk_span_X 0 (crossRelIdeal_le_span_X 0) ▸ Ideal.mem_comap.mpr hr.1
  have hF1 : F ∈ Ideal.span {MvPolynomial.X 1} :=
    comap_quotientMk_span_X 1 (crossRelIdeal_le_span_X 1) ▸ Ideal.mem_comap.mpr hr.2
  have hF01 : F ∈ Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1} :=
    span_X0_inf_span_X1 ▸ ⟨hF0, hF1⟩
  obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton.mp hF01
  exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk crossRelIdeal H, by simp⟩

/-- In `CrossRing`, the intersection ideal `(xy)` is nonzero. -/
theorem span_crossX_mul_crossY_ne_bot : Ideal.span {crossX * crossY} ≠ ⊥ := fun hbot ↦ by
  refine not_mem_of_eval_eq_X_sq (I := crossRelIdeal) Polynomial.X ?_ (by simp [sq])
    (Ideal.Quotient.eq_zero_iff_mem.mp ((map_mul _ _ _).trans
      (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton _)))))
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, rfl | rfl, rfl⟩ <;> exact Ideal.mem_span_singleton.mpr ⟨1, by simp; ring⟩

private lemma iInf_subtype_pair {α β : Type*} [CompleteLattice β] {s : Set α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hs : s = {a, b}) (f : ∀ x ∈ s, β) :
    (⨅ x : s, f x.1 x.2) = f a ha ⊓ f b hb := by
  refine le_antisymm (le_inf (iInf_le (fun x : s ↦ f x.1 x.2) ⟨a, ha⟩)
    (iInf_le (fun x : s ↦ f x.1 x.2) ⟨b, hb⟩)) (le_iInf fun ⟨x, hx⟩ ↦ ?_)
  have hxab : x = a ∨ x = b := by have hmem : x ∈ ({a, b} : Set α) := hs ▸ hx; exact hmem
  rcases hxab with rfl | rfl
  · exact inf_le_left
  · exact inf_le_right

/-- On `Spec (.of CrossRing)`, `⨅ Z, irreducibleComponentIdeal` is generated by `(xy)`. -/
theorem iInf_irreducibleComponentIdeal_cross_eq :
    (⨅ Z : irreducibleComponents (Spec (.of CrossRing)),
      (Spec (.of CrossRing)).irreducibleComponentIdeal Z.1 Z.2) =
      IdealSheafData.ofIdealTop
        ((Ideal.span {crossX * crossY}).map (Scheme.ΓSpecIso (.of CrossRing)).inv.hom) := by
  have hpX : crossPrimeX ∈ minimalPrimes CrossRing := minimalPrimes_crossRing ▸ Set.mem_insert _ _
  have hpY : crossPrimeY ∈ minimalPrimes CrossRing :=
    minimalPrimes_crossRing ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
  let ZX : Set (Spec (.of CrossRing)) := PrimeSpectrum.zeroLocus (crossPrimeX : Set CrossRing)
  let ZY : Set (Spec (.of CrossRing)) := PrimeSpectrum.zeroLocus (crossPrimeY : Set CrossRing)
  have hZX : ZX ∈ irreducibleComponents (Spec (.of CrossRing)) :=
    zeroLocus_mem_irreducibleComponents_of_mem_minimalPrimes hpX
  have hZY : ZY ∈ irreducibleComponents (Spec (.of CrossRing)) :=
    zeroLocus_mem_irreducibleComponents_of_mem_minimalPrimes hpY
  have hirr : irreducibleComponents (Spec (.of CrossRing)) = {ZX, ZY} := by
    change irreducibleComponents (PrimeSpectrum CrossRing) = {ZX, ZY}
    rw [← PrimeSpectrum.zeroLocus_minimalPrimes CrossRing, minimalPrimes_crossRing, Set.image_pair]
    rfl
  rw [iInf_subtype_pair hZX hZY hirr
    (fun Z hZ ↦ (Spec (.of CrossRing)).irreducibleComponentIdeal Z hZ)]
  have hIX := irreducibleComponentIdeal_Spec_eq_ofIdealTop hpX
  have hIY := irreducibleComponentIdeal_Spec_eq_ofIdealTop hpY
  rw [minimalPrimeComponentIdeal_crossPrimeX] at hIX
  rw [minimalPrimeComponentIdeal_crossPrimeY] at hIY
  change (Spec (.of CrossRing)).irreducibleComponentIdeal ZX hZX = _ at hIX
  change (Spec (.of CrossRing)).irreducibleComponentIdeal ZY hZY = _ at hIY
  rw [hIX, hIY, ← crossPrimeX_inf_crossPrimeY]; apply IdealSheafData.ext_of_isAffine
  rw [IdealSheafData.ideal_inf, Pi.inf_apply, ideal_top_ofIdealTop_Spec, ideal_top_ofIdealTop_Spec,
    ideal_top_ofIdealTop_Spec]
  let e := (Scheme.ΓSpecIso (.of CrossRing)).symm.commRingCatIsoToRingEquiv
  change crossPrimeX.map e.toRingHom ⊓ crossPrimeY.map e.toRingHom = _
  refine le_antisymm (fun s hs ↦ ?_) (le_inf (Ideal.map_mono inf_le_left)
    (Ideal.map_mono inf_le_right))
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hs.1
  obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hs.2
  exact Ideal.mem_map_of_mem _ ⟨ha, e.injective hba ▸ hb⟩

/-- On `Spec (.of CrossRing)`, the infimum of irreducible-component ideal sheaves is nonzero. -/
theorem iInf_irreducibleComponentIdeal_cross_ne_bot :
    (⨅ Z : irreducibleComponents (Spec (.of CrossRing)),
      (Spec (.of CrossRing)).irreducibleComponentIdeal Z.1 Z.2) ≠ ⊥ := by
  rw [iInf_irreducibleComponentIdeal_cross_eq, ne_eq, IdealSheafData.ofIdealTop_eq_bot_iff]
  intro hmap; apply span_crossX_mul_crossY_ne_bot
  have hcomap := congrArg (Ideal.comap (Scheme.ΓSpecIso (.of CrossRing)).inv.hom) hmap
  rw [Ideal.comap_map_of_bijective _ (bijective_ΓSpecIso_inv CrossRing)] at hcomap
  exact hcomap.trans
    (RingHom.ker_coe_equiv (Scheme.ΓSpecIso (.of CrossRing)).symm.commRingCatIsoToRingEquiv)

/-! #### 4(b). Irreducible scheme with an embedded prime: `ℚ[X, Y] / (X³, X²Y)` -/

/-- Defining ideal `(X³, X²Y) ⊆ ℚ[X, Y]` of an irreducible line with an embedded prime. -/
noncomputable abbrev irredEmbeddedRelIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1}

/-- The Noetherian coordinate ring `R₂ = ℚ[X, Y] / (X³, X²Y)`. -/
abbrev IrredEmbeddedRing : Type := MvPolynomial (Fin 2) ℚ ⧸ irredEmbeddedRelIdeal

/-- Residue class `u ∈ IrredEmbeddedRing` of `X₀`. -/
noncomputable abbrev irredU : IrredEmbeddedRing :=
  Ideal.Quotient.mk irredEmbeddedRelIdeal (MvPolynomial.X 0)

/-- Residue class `v ∈ IrredEmbeddedRing` of `X₁`. -/
noncomputable abbrev irredV : IrredEmbeddedRing :=
  Ideal.Quotient.mk irredEmbeddedRelIdeal (MvPolynomial.X 1)

/-- The unique minimal prime `p = (u) ⊆ IrredEmbeddedRing`. -/
noncomputable abbrev irredEmbeddedPrime : Ideal IrredEmbeddedRing := Ideal.span {irredU}

private lemma irredEmbeddedRelIdeal_le_span_X0_sq :
    irredEmbeddedRelIdeal ≤ Ideal.span {MvPolynomial.X 0 ^ 2} := by
  rw [Ideal.span_le]; rintro p (rfl | rfl)
  · exact Ideal.mem_span_singleton.mpr ⟨MvPolynomial.X 0, by ring⟩
  · exact Ideal.mem_span_singleton.mpr ⟨MvPolynomial.X 1, by ring⟩

private lemma irredEmbeddedRelIdeal_le_span_X0 :
    irredEmbeddedRelIdeal ≤ Ideal.span {MvPolynomial.X 0} :=
  irredEmbeddedRelIdeal_le_span_X0_sq.trans
    ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton.mpr ⟨MvPolynomial.X 0, sq _⟩))

/-- The ideal `irredEmbeddedPrime = (u)` is prime in `IrredEmbeddedRing`. -/
instance isPrime_irredEmbeddedPrime : irredEmbeddedPrime.IsPrime :=
  map_quotientMk_span_X_isPrime 0 irredEmbeddedRelIdeal_le_span_X0

/-- The coordinate ring `IrredEmbeddedRing` is Noetherian. -/
theorem isNoetherianRing_irredEmbeddedRing : IsNoetherianRing IrredEmbeddedRing := inferInstance

/-- The coordinate ring `IrredEmbeddedRing` is nontrivial. -/
instance nontrivial_irredEmbeddedRing : Nontrivial IrredEmbeddedRing :=
  Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (isPrime_span_X 0).ne_top (top_le_iff.mp (htop ▸ irredEmbeddedRelIdeal_le_span_X0))

private lemma le_irredEmbeddedPrime_of_isPrime (q : Ideal IrredEmbeddedRing) [hq : q.IsPrime] :
    irredEmbeddedPrime ≤ q := by
  rw [Ideal.span_singleton_le_iff_mem]
  have hu3 : irredU ^ 3 = 0 :=
    (map_pow (Ideal.Quotient.mk irredEmbeddedRelIdeal) (MvPolynomial.X 0) 3).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _)))
  exact hq.mem_of_pow_mem 3 (hu3 ▸ q.zero_mem)

/-- The nilradical of `IrredEmbeddedRing` equals `irredEmbeddedPrime = (u)`. -/
theorem nilradical_irredEmbeddedRing :
    _root_.nilradical IrredEmbeddedRing = irredEmbeddedPrime := by
  rw [_root_.nilradical, Ideal.radical_eq_sInf]
  exact le_antisymm (sInf_le ⟨bot_le, isPrime_irredEmbeddedPrime⟩)
    (le_sInf fun q ⟨_, hq⟩ ↦ @le_irredEmbeddedPrime_of_isPrime q hq)

/-- The affine scheme `Spec (.of IrredEmbeddedRing)` is an irreducible topological space. -/
instance irreducibleSpace_Spec_irredEmbeddedRing :
    IrreducibleSpace (Spec (.of IrredEmbeddedRing)) := by
  change IrreducibleSpace (PrimeSpectrum IrredEmbeddedRing)
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical, nilradical_irredEmbeddedRing]
  exact isPrime_irredEmbeddedPrime

/-- The unique minimal prime of `IrredEmbeddedRing` is `irredEmbeddedPrime = (u)`. -/
theorem minimalPrimes_irredEmbeddedRing :
    minimalPrimes IrredEmbeddedRing = {irredEmbeddedPrime} := by
  ext q; rw [Set.mem_singleton_iff]
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ ⟨⟨isPrime_irredEmbeddedPrime, bot_le⟩,
    fun r ⟨hr, _⟩ _ ↦ @le_irredEmbeddedPrime_of_isPrime r hr⟩⟩
  have := hq.isPrime; have hle := le_irredEmbeddedPrime_of_isPrime q
  exact le_antisymm (hq.2 ⟨isPrime_irredEmbeddedPrime, bot_le⟩ hle) hle

/-- Because `IrredEmbeddedRing` is irreducible, its minimal-prime component ideal equals `⊥`. -/
theorem minimalPrimeComponentIdeal_irredEmbeddedPrime :
    Ideal.minimalPrimeComponentIdeal IrredEmbeddedRing irredEmbeddedPrime = ⊥ := by
  rw [Ideal.minimalPrimeComponentIdeal_eq_iSup_annihilator,
    Ideal.otherMinimalPrimesIdeal_eq_top_of_minimalPrimes_eq_singleton
      minimalPrimes_irredEmbeddedRing]
  refine le_antisymm (iSup_le fun _ _ hr ↦ ?_) bot_le
  rw [← Ideal.one_eq_top, one_pow, Ideal.one_eq_top, Submodule.mem_annihilator] at hr
  simpa using hr 1 trivial

/-- In `IrredEmbeddedRing`, `RingHom.ker (algebraMap _ (Localization.AtPrime p)) = (u²)`. -/
theorem ker_localization_irredEmbeddedPrime :
    RingHom.ker (algebraMap IrredEmbeddedRing (Localization.AtPrime irredEmbeddedPrime)) =
      Ideal.span {irredU ^ 2} := by
  have hcomap := comap_quotientMk_span_X 0 irredEmbeddedRelIdeal_le_span_X0
  refine le_antisymm (fun r hr ↦ ?_) ?_
  · have hrp : r ∈ irredEmbeddedPrime :=
      Ideal.ker_localization_le_self (Localization.AtPrime irredEmbeddedPrime) hr
    obtain ⟨⟨s, hsp⟩, hsr⟩ := (IsLocalization.map_eq_zero_iff irredEmbeddedPrime.primeCompl
      (Localization.AtPrime irredEmbeddedPrime) r).mp (RingHom.mem_ker.mp hr)
    obtain ⟨S, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hSF : S * F ∈ Ideal.span {MvPolynomial.X 0 ^ 2} := irredEmbeddedRelIdeal_le_span_X0_sq
      (Ideal.Quotient.eq_zero_iff_mem.mp ((map_mul _ S F).trans hsr))
    have hF0 : (polySplit F).coeff 0 = 0 :=
      (mem_span_X0_iff F).mp (hcomap ▸ Ideal.mem_comap.mpr hrp)
    have hS0 : (polySplit S).coeff 0 ≠ 0 := mt (mem_span_X0_iff S).mpr (hcomap ▸ hsp)
    have hSF1 : (polySplit (S * F)).coeff 1 = 0 := ((mem_span_X0_sq_iff _).mp hSF).2
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one, hF0, mul_zero, add_zero] at hSF1
    obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton.mp
      ((mem_span_X0_sq_iff F).mpr ⟨hF0, (mul_eq_zero.mp hSF1).resolve_left hS0⟩)
    exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk irredEmbeddedRelIdeal G, by simp⟩
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      IsLocalization.map_eq_zero_iff irredEmbeddedPrime.primeCompl
        (Localization.AtPrime irredEmbeddedPrime)]
    refine ⟨⟨irredV, fun hv ↦ X_notMem_span_other.1 (hcomap ▸ Ideal.mem_comap.mpr hv)⟩, ?_⟩
    change irredV * irredU ^ 2 = 0
    rw [mul_comm, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- `minimalPrimeComponentIdeal < RingHom.ker (algebraMap _ _)` on `IrredEmbeddedRing`. -/
theorem minimalPrimeComponentIdeal_lt_ker_localization :
    Ideal.minimalPrimeComponentIdeal IrredEmbeddedRing irredEmbeddedPrime <
      RingHom.ker (algebraMap IrredEmbeddedRing (Localization.AtPrime irredEmbeddedPrime)) := by
  rw [minimalPrimeComponentIdeal_irredEmbeddedPrime, ker_localization_irredEmbeddedPrime,
    bot_lt_iff_ne_bot]
  refine fun hbot ↦ not_mem_of_eval_eq_X_sq (I := irredEmbeddedRelIdeal) 0 ?_ (by simp)
    (Ideal.Quotient.eq_zero_iff_mem.mp ((map_pow _ _ 2).trans
      (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton _)))))
  rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, rfl | rfl, rfl⟩ <;> simp

/-- `RingHom.ker (algebraMap _ _) < irredEmbeddedPrime` on `IrredEmbeddedRing`. -/
theorem ker_localization_lt_irredEmbeddedPrime :
    RingHom.ker (algebraMap IrredEmbeddedRing (Localization.AtPrime irredEmbeddedPrime)) <
      irredEmbeddedPrime := by
  refine lt_of_le_of_ne (Ideal.ker_localization_le_self (Localization.AtPrime irredEmbeddedPrime))
    fun heq ↦ ?_
  rw [ker_localization_irredEmbeddedPrime] at heq
  have hu : irredU ∈ Ideal.span {irredU ^ 2} :=
    heq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hmem : MvPolynomial.X 0 - MvPolynomial.X 0 ^ 2 * Q ∈ Ideal.span {MvPolynomial.X 0 ^ 2} :=
    irredEmbeddedRelIdeal_le_span_X0_sq (Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_sub, map_mul, map_pow]; exact sub_eq_zero.mpr hq))
  have hX0 : MvPolynomial.X 0 ∈
      (Ideal.span {MvPolynomial.X 0 ^ 2} : Ideal (MvPolynomial (Fin 2) ℚ)) := by
    have hsum := add_mem hmem
      (Ideal.mul_mem_right Q _ (Ideal.subset_span (Set.mem_singleton _)))
    rwa [sub_add_cancel] at hsum
  have hc1 := ((mem_span_X0_sq_iff _).mp hX0).2
  rw [AlgEquiv.coe_toRingEquiv, MvPolynomial.finSuccEquiv_X_zero,
    Polynomial.coeff_X_one] at hc1; exact one_ne_zero hc1

end AlgebraicGeometry.Scheme.EmbeddedObstructions
