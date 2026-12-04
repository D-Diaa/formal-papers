module

public import PaperLib.AlgebraicGeometry.Deformation.CotangentDeformation
public import PaperLib.AlgebraicGeometry.GIT.MumfordGIT
public import PaperLib.AlgebraicGeometry.GIT.TorusBialynickiBirula
public import PaperLib.AlgebraicGeometry.Grassmannian.Functoriality
public import PaperLib.AlgebraicGeometry.HilbertScheme.TangentSpace
public import PaperLib.AlgebraicGeometry.Moduli.HilbertQuot
public import PaperLib.AlgebraicGeometry.Toric.ToricTropical
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.Combinatorics.Young.HookLength.Basic

/-!
# Equivariant Hilbert/Quot Localization, Tangent-Obstruction Bridges, and Toric/VGIT Duality

Unifies five developments in `PaperLib.AlgebraicGeometry` — Quot/Hilbert and punctual moduli
(`Moduli.HilbertQuot`), cotangent `T^1` deformation theory (`Deformation.CotangentDeformation`),
Mumford GIT (`GIT.MumfordGIT`), split torus actions and Białynicki-Birula decompositions
(`GIT.TorusBialynickiBirula`), and toric subdivisions (`Toric.ToricTropical`) — strictly under
standard Lean axioms:

1. **Equivariant automorphism transport**: `mapLinearEquiv` invariance of `quotSubmoduleLocus` and
   `hilbIdealLocus`, `Over (Spec R)`-isomorphisms `quotSchemeCongr`, `hilbSchemeCongr`, and
   `punctualHilbSchemeCongr`, and faithful Yoneda lifting `representedOverAut`.
2. **Equivariant Zariski tangent-obstruction bridge**: `homEquivNormalModule`,
   `homQuotientEquivIntrinsicNormal`, `hilbTangentToCotangentT1` with Jacobi–Zariski exactness,
   formally smooth surjectivity, and Zariski tangent transport `hilbTangentCongr`.
3. **Split torus actions and Ellingsrud–Strømme cell dimensions**: `gradedTorusAut 𝒜 χ`,
   homogeneity of `torusFixedIdeal` and `bbPlusIdeal`/`bbMinusIdeal`, fixed-point invariance, and
   Young-diagram tangent weights `hilbPlaneWeightLeft`/`Right` with cell dimensions
   `|μ| ± rowLen 0`.
4. **VGIT–Białynicki-Birula wall-crossing and toric Cox faithfulness**: Kirwan-wall
   characterizations for `w k` and `w k ± 1 / 2`, plus `IsSubdivision.coxRingRetractAlgHom`
   splitting `IsSubdivision.coxRingAlgHom`.

## Main definitions

* `PaperLib.Module.Grassmannian.{quotSchemeCongrHom, quotSchemeCongr, quotSchemeOverCongr}`
* `PaperLib.Module.Grassmannian.{hilbSchemeCongrHom, hilbSchemeCongr, hilbSchemeOverCongr}`
* `PaperLib.AlgebraicGeometry.{infinitesimalQuotAlgCongr, punctualHilbSchemeCongr}`
* `PaperLib.AlgebraicGeometry.{representedOverAut, hilbPointsOverAut}`
* `PaperLib.Ideal.{homEquivNormalModule, homQuotientEquivIntrinsicNormal}`
* `PaperLib.Module.Grassmannian.{hilbDualNumberFiberEquivIntrinsicNormal, hilbTangentToCotangentT1}`
* `PaperLib.Module.Grassmannian.{hilbIdealCongrEquiv, hilbQuotCongrAlgEquiv, hilbTangentCongr}`
* `PaperLib.AlgebraicGeometry.{gradedTorusAut, hilbTorusOverAut, punctualHilbTorusOverAut}`
* `PaperLib.YoungDiagram.{hilbPlaneWeightLeft, hilbPlaneWeightRight}`
* `PaperLib.YoungDiagram.{hilbPlanePlusCellDim, hilbPlaneMinusCellDim}`
* `PaperLib.Toric.Fan.IsSubdivision.coxRingRetractAlgHom`

## Main results

* `PaperLib.Module.Grassmannian.{quotSubmoduleLocus_mapLinearEquiv, hilbIdealLocus_mapLinearEquiv}`
* `PaperLib.Module.Grassmannian.comap_schemeCongrHom_quotSubmoduleLocus`,
  `PaperLib.Module.Grassmannian.comap_schemeCongrHom_hilbIdealLocus`,
  `PaperLib.Module.Grassmannian.schemeHilbIdealLocusHomEquiv_comp_hilbSchemeCongrHom`,
  `PaperLib.AlgebraicGeometry.representedOverAut_injective`,
  `PaperLib.Module.Grassmannian.exact_hilbTangentToCotangentT1`,
  `PaperLib.Module.Grassmannian.surjective_hilbTangentToCotangentT1_of_formallySmooth`,
  `PaperLib.Module.Grassmannian.hilbDualNumberFiberEquiv_hilbTangentCongr`
* `PaperLib.AlgebraicGeometry.{map_gradedTorusAut_of_isHomogeneous, isHomogeneous_torusFixedIdeal}`,
  `PaperLib.AlgebraicGeometry.hilbSchemeIdealEquiv_fixed_of_isHomogeneous`
* `PaperLib.YoungDiagram.{hilbPlaneWeightLeft_add_right, hilbPlaneWeightLeft_transpose}`,
  `PaperLib.YoungDiagram.hilbPlanePlusCellDim_eq_card_add_rowLen_zero`,
  `PaperLib.YoungDiagram.hilbPlaneMinusCellDim_eq_card_sub_rowLen_zero`,
  `PaperLib.YoungDiagram.hilbPlanePlusCellDim_add_minusCellDim`,
  `PaperLib.YoungDiagram.hilbPlaneMinusCellDim_le_pred_card`
* `PaperLib.AlgebraicGeometry.{isKirwanWall_cocharacterWeight, not_isKirwanWall_int_add_half}`,
  `PaperLib.AlgebraicGeometry.isVGITStable_add_half_iff_bbPlusIndexSet_nonempty`,
  `PaperLib.AlgebraicGeometry.isVGITStable_sub_half_iff_bbMinusIndexSet_nonempty`
* `PaperLib.Toric.Fan.IsSubdivision.coxRingRetractAlgHom_comp_coxRingAlgHom`,
  `PaperLib.Toric.Fan.IsSubdivision.{comap_map_coxRingAlgHom, map_coxRingAlgHom_injective}`

## References

* A. Grothendieck, *Les schémas de Hilbert*, Sém. Bourbaki, exp. 221, 1961.
* S. Lichtenbaum & M. Schlessinger, *Cotangent Complex*, DOI `10.1090/s0002-9947-1967-0209339-1`.
* L. Illusie, *Complexe Cotangent et Déformations I*, LNM 239, 1971, DOI `10.1007/bfb0059052`.
* A. Białynicki-Birula, *Actions of algebraic groups*, 1973, DOI `10.2307/1970915`.
* G. Ellingsrud & S. A. Strømme, *Hilbert scheme of points*, 1987, DOI `10.1007/bf01389419`.
* D. A. Cox, *Homogeneous coordinate ring of a toric variety*, J. Alg. Geom. **4** (1995), 17–50.
* M. Thaddeus, *GIT and flips*, J. AMS **9** (1996), 691–723, DOI `10.1090/s0894-0347-96-00204-4`.
* H. Nakajima, *Heisenberg Algebra and Hilbert Schemes*, 1997, DOI `10.2307/2951818`.
* I. V. Dolgachev & Y. Hu, *Variation of GIT*, IHÉS **87** (1998), DOI `10.1007/bf02698859`.
* H. Nakajima, *Lectures on Hilbert Schemes of Points on Surfaces*, 1999, DOI `10.1090/ulect/018`.
* M. D. Haiman, *Hilbert schemes and Macdonald*, 2001, DOI `10.1090/s0894-0347-01-00373-3`.
* E. Sernesi, *Deformations of Algebraic Schemes*, 2006, DOI `10.1007/978-3-540-30615-3`.
* D. A. Cox, J. B. Little, & H. K. Schenck, *Toric Varieties*, 2011, DOI `10.1090/gsm/124`.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct AlgebraicGeometry
open Scheme.IdealSheafData
open TauCeti TauCeti.Toric
open scoped PaperLib.Exal

namespace PaperLib

/-! ### 1. Equivariant Automorphism Transport on Quot, Hilbert, and Punctual Hilbert Schemes -/

namespace Module.Grassmannian

open _root_.Module.Grassmannian

attribute [scoped instance low] TauCeti.CentralBaseChange.module
attribute [scoped instance low] TauCeti.CoefficientBaseChange.module

section LocusEquivariance

universe u v₁ v₂ w₁ w₂ w₃

variable {R : Type u} [CommRing R] {S : Type v₁} [CommRing S] [Algebra R S]
  {S' : Type v₂} [CommRing S'] [Algebra R S']
  {E : Type w₁} [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E]
  {E' : Type w₂} [AddCommGroup E'] [Module R E'] [Module S' E'] [IsScalarTower R S' E']
  {A : Type w₃} [CommRing A] [Algebra R A] {k : ℕ}

private lemma baseChange_lTensor_smul_eq (σ : S ≃ₐ[R] S') (τ : E ≃ₗ[R] E')
    (hστ : ∀ (s : S) (x : E), τ (s • x) = σ s • τ x)
    {B : Type*} [CommRing B] [Algebra R B] (s : S) (z : B ⊗[R] E) :
    (τ.baseChange R B E E') (LinearMap.lTensor B (DistribSMul.toLinearMap R E s) z) =
      LinearMap.lTensor B (DistribSMul.toLinearMap R E' (σ s)) ((τ.baseChange R B E E') z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b x => simp [hστ s x]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma quotSubmoduleLocus_mapLinearEquiv_le (σ : S ≃ₐ[R] S') (τ : E ≃ₗ[R] E')
    (hστ : ∀ (s : S) (x : E), τ (s • x) = σ s • τ x) (N : G(k, A ⊗[R] E; A)) :
    (mapLinearEquiv τ N).quotSubmoduleLocus S' ≤ N.quotSubmoduleLocus S := by
  let q := Ideal.Quotient.mkₐ R (N.quotSubmoduleLocus S)
  have hqker : RingHom.ker q = N.quotSubmoduleLocus S := Ideal.Quotient.mkₐ_ker R _
  rw [← hqker, quotSubmoduleLocus_le_ker_iff (S := S'), map_mapLinearEquiv]
  obtain ⟨K, hK⟩ := (quotSubmoduleLocus_le_ker_iff (S := S) q N).1 hqker.ge
  let M' := (mapLinearEquiv τ (map q N)).toSubmodule
  refine ⟨{ M'.toAddSubmonoid with smul_mem' := fun c z hz ↦ ?_ }, rfl⟩
  change c • z ∈ M'
  induction c using TensorProduct.inductionOn with
  | tmul b s' =>
    have hz' : z ∈ (map q N).toSubmodule.map (τ.baseChange R _ E E').toLinearMap := by
      rwa [← toSubmodule_mapLinearEquiv]
    rcases hz' with ⟨w, hw, rfl⟩
    have hws : LinearMap.lTensor _ (DistribSMul.toLinearMap R E (σ.symm s')) w ∈
        (map q N).toSubmodule := by
      rw [← hK] at hw ⊢
      have hsm : LinearMap.lTensor (A ⧸ N.quotSubmoduleLocus S)
          (DistribSMul.toLinearMap R E (σ.symm s')) w =
          ((1 : A ⧸ N.quotSubmoduleLocus S) ⊗ₜ[R] σ.symm s') • w :=
        w.inductionOn (fun _ _ ↦ by simp) (fun _ _ hu hv ↦ by rw [map_add, smul_add, hu, hv])
      rw [hsm]; exact K.smul_mem _ hw
    have himg : (τ.baseChange R _ E E').toLinearMap
        (LinearMap.lTensor _ (DistribSMul.toLinearMap R E (σ.symm s')) w) =
        ((1 : A ⧸ N.quotSubmoduleLocus S) ⊗ₜ[R] s') •
          (τ.baseChange R _ E E').toLinearMap w := by
      change (τ.baseChange R _ E E') _ = _
      rw [baseChange_lTensor_smul_eq σ τ hστ, σ.apply_symm_apply]
      exact ((τ.baseChange R _ E E') w).inductionOn (fun _ _ ↦ by simp)
        (fun _ _ hu hv ↦ by rw [map_add, smul_add, hu, hv])
    rw [tmul_eq_smul_one_tmul b s', smul_assoc, ← himg]; refine M'.smul_mem b ?_
    change _ ∈ (mapLinearEquiv τ (map q N)).toSubmodule
    rw [toSubmodule_mapLinearEquiv]; exact ⟨_, hws, rfl⟩
  | add _ _ hc₁ hc₂ => rw [add_smul]; exact M'.add_mem hc₁ hc₂

/-- **Equivariant invariance of `quotSubmoduleLocus`**: for any `R`-algebra equivalence
`σ : S ≃ₐ[R] S'` and `σ`-semilinear `R`-linear equivalence `τ : E ≃ₗ[R] E'`, transporting
`N : G(k, A ⊗[R] E; A)` along `τ` preserves the Quot submodule content locus. -/
theorem quotSubmoduleLocus_mapLinearEquiv (σ : S ≃ₐ[R] S') (τ : E ≃ₗ[R] E')
    (hστ : ∀ (s : S) (x : E), τ (s • x) = σ s • τ x) (N : G(k, A ⊗[R] E; A)) :
    (mapLinearEquiv τ N).quotSubmoduleLocus S' = N.quotSubmoduleLocus S := by
  have hsymm : ∀ (s' : S') (y : E'), τ.symm (s' • y) = σ.symm s' • τ.symm y := fun s' y ↦
    τ.injective (by rw [τ.apply_symm_apply, hστ, σ.apply_symm_apply, τ.apply_symm_apply])
  refine le_antisymm (quotSubmoduleLocus_mapLinearEquiv_le σ τ hστ N) ?_
  have hback := quotSubmoduleLocus_mapLinearEquiv_le σ.symm τ.symm hsymm (mapLinearEquiv τ N)
  rwa [← mapLinearEquiv_trans, LinearEquiv.self_trans_symm, mapLinearEquiv_refl] at hback

/-- **Algebra-automorphism invariance of `hilbIdealLocus`**: for any `R`-algebra equivalence
`σ : S ≃ₐ[R] S'` and `N : G(k, A ⊗[R] S; A)`, transporting `N` along `σ.toLinearEquiv` preserves
`hilbIdealLocus`. -/
@[simp] theorem hilbIdealLocus_mapLinearEquiv (σ : S ≃ₐ[R] S') (N : G(k, A ⊗[R] S; A)) :
    (mapLinearEquiv σ.toLinearEquiv N).hilbIdealLocus = N.hilbIdealLocus := by
  rw [← quotSubmoduleLocus_algebra_eq_hilbIdealLocus,
    ← quotSubmoduleLocus_algebra_eq_hilbIdealLocus N]
  exact quotSubmoduleLocus_mapLinearEquiv σ σ.toLinearEquiv (fun s x ↦ map_mul σ s x) N

end LocusEquivariance

section SchemeEquivariance

universe u

variable {R S S' S'' E E' E'' : Type u} [CommRing R]
  [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S'] [CommRing S''] [Algebra R S'']
  [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E]
  [AddCommGroup E'] [Module R E'] [Module S' E'] [IsScalarTower R S' E']
  [AddCommGroup E''] [Module R E''] [Module S'' E''] [IsScalarTower R S'' E'']

/-- Pulling back `schemeQuotSubmoduleLocus R S' E' k` along `schemeCongrHom k τ` recovers
`schemeQuotSubmoduleLocus R S E k`. -/
theorem comap_schemeCongrHom_quotSubmoduleLocus (σ : S ≃ₐ[R] S') (τ : E ≃ₗ[R] E')
    (hστ : ∀ (s : S) (x : E), τ (s • x) = σ s • τ x) (k : ℕ) :
    (schemeQuotSubmoduleLocus R S' E' k).comap (schemeCongrHom k τ) =
      schemeQuotSubmoduleLocus R S E k := by
  refine ext_of_comap_openCover
    (Scheme.Cover.mkOfCovers (Fin k → E) _ (chartι R) chartι_jointly_surjective) fun x ↦ ?_
  let N₀ := (chartHomEquiv R x (ChartAlgebra R x) (AlgHom.id R (ChartAlgebra R x))).1
  have hchart : chartι R x = toSchemeHom N₀ := (toSchemeHom_chartHomEquiv_id x).symm
  change ((schemeQuotSubmoduleLocus R S' E' k).comap (schemeCongrHom k τ)).comap (chartι R x) =
    (schemeQuotSubmoduleLocus R S E k).comap (chartι R x)
  rw [← comap_comp, hchart, toSchemeHom_schemeCongrHom, schemeQuotSubmoduleLocus_def,
    schemeQuotSubmoduleLocus_def, comap_toSchemeHom_schemeIdealLocus,
    comap_toSchemeHom_schemeIdealLocus, quotSubmoduleLocus_mapLinearEquiv σ τ hστ N₀]

/-- Pulling back `schemeHilbIdealLocus R S' k` along `schemeCongrHom k σ.toLinearEquiv` recovers
`schemeHilbIdealLocus R S k`. -/
theorem comap_schemeCongrHom_hilbIdealLocus (σ : S ≃ₐ[R] S') (k : ℕ) :
    (schemeHilbIdealLocus R S' k).comap (schemeCongrHom k σ.toLinearEquiv) =
      schemeHilbIdealLocus R S k := by
  rw [← schemeQuotSubmoduleLocus_eq_schemeHilbIdealLocus,
    ← schemeQuotSubmoduleLocus_eq_schemeHilbIdealLocus R S k]
  exact comap_schemeCongrHom_quotSubmoduleLocus σ σ.toLinearEquiv (fun s x ↦ map_mul σ s x) k

/-- Covariant scheme morphism `quotScheme R S E k ⟶ quotScheme R S' E' k` induced by an
equivariant pair `(σ : S ≃ₐ[R] S', τ : E ≃ₗ[R] E')`. -/
@[expose] def quotSchemeCongrHom (σ : S ≃ₐ[R] S') (τ : E ≃ₗ[R] E')
    (hστ : ∀ (s : S) (x : E), τ (s • x) = σ s • τ x) (k : ℕ) :
    quotScheme R S E k ⟶ quotScheme R S' E' k :=
  subschemeMap (schemeQuotSubmoduleLocus R S E k) (schemeQuotSubmoduleLocus R S' E' k)
    (schemeCongrHom k τ) <| by
      rw [← comap_schemeCongrHom_quotSubmoduleLocus σ τ hστ k]
      exact (schemeQuotSubmoduleLocus R S' E' k).le_map_comap (schemeCongrHom k τ)

/-- Definitional expansion of `PaperLib.Module.Grassmannian.quotSchemeCongrHom`. -/
theorem quotSchemeCongrHom_def (σ : S ≃ₐ[R] S') (τ : E ≃ₗ[R] E')
    (hστ : ∀ (s : S) (x : E), τ (s • x) = σ s • τ x) (k : ℕ) :
    quotSchemeCongrHom σ τ hστ k = subschemeMap (schemeQuotSubmoduleLocus R S E k)
      (schemeQuotSubmoduleLocus R S' E' k) (schemeCongrHom k τ) (by
        rw [← comap_schemeCongrHom_quotSubmoduleLocus σ τ hστ k]
        exact (schemeQuotSubmoduleLocus R S' E' k).le_map_comap (schemeCongrHom k τ)) := rfl

/-- `quotSchemeCongrHom` intertwines `quotToGrassmannian` with `schemeCongrHom k τ`. -/
@[reassoc (attr := simp)]
theorem quotSchemeCongrHom_quotToGrassmannian (σ : S ≃ₐ[R] S') (τ : E ≃ₗ[R] E')
    (hστ : ∀ (s : S) (x : E), τ (s • x) = σ s • τ x) (k : ℕ) :
    quotSchemeCongrHom σ τ hστ k ≫ quotToGrassmannian R S' E' k =
      quotToGrassmannian R S E k ≫ schemeCongrHom k τ := subschemeMap_subschemeι _ _ _ _

/-- `quotSchemeCongrHom` commutes with structure projections `quotToSpec` to `Spec R`. -/
@[reassoc (attr := simp)]
theorem quotSchemeCongrHom_quotToSpec (σ : S ≃ₐ[R] S') (τ : E ≃ₗ[R] E')
    (hστ : ∀ (s : S) (x : E), τ (s • x) = σ s • τ x) (k : ℕ) :
    quotSchemeCongrHom σ τ hστ k ≫ quotToSpec R S' E' k = quotToSpec R S E k := by
  rw [← quotToGrassmannian_toSpec, ← Category.assoc, quotSchemeCongrHom_quotToGrassmannian,
    Category.assoc, schemeCongrHom_toSpec, quotToGrassmannian_toSpec]

/-- Identity functoriality of `quotSchemeCongrHom`. -/
@[simp] theorem quotSchemeCongrHom_refl (k : ℕ) :
    quotSchemeCongrHom (AlgEquiv.refl : S ≃ₐ[R] S) (LinearEquiv.refl R E)
        (fun s x ↦ by rfl) k = 𝟙 (quotScheme R S E k) := by
  apply (cancel_mono (quotToGrassmannian R S E k)).1
  rw [quotSchemeCongrHom_quotToGrassmannian (AlgEquiv.refl : S ≃ₐ[R] S) (LinearEquiv.refl R E)
    (fun s x ↦ by rfl) k, schemeCongrHom_refl, Category.comp_id, Category.id_comp]

/-- Composition functoriality of `quotSchemeCongrHom`. -/
theorem quotSchemeCongrHom_trans (σ₁ : S ≃ₐ[R] S') (τ₁ : E ≃ₗ[R] E')
    (h₁ : ∀ (s : S) (x : E), τ₁ (s • x) = σ₁ s • τ₁ x)
    (σ₂ : S' ≃ₐ[R] S'') (τ₂ : E' ≃ₗ[R] E'')
    (h₂ : ∀ (s' : S') (x' : E'), τ₂ (s' • x') = σ₂ s' • τ₂ x') (k : ℕ) :
    quotSchemeCongrHom (σ₁.trans σ₂) (τ₁.trans τ₂)
        (fun s x ↦ by simp [h₁ s x, h₂ (σ₁ s) (τ₁ x)]) k =
      quotSchemeCongrHom σ₁ τ₁ h₁ k ≫ quotSchemeCongrHom σ₂ τ₂ h₂ k := by
  apply (cancel_mono (quotToGrassmannian R S'' E'' k)).1
  rw [quotSchemeCongrHom_quotToGrassmannian, Category.assoc, quotSchemeCongrHom_quotToGrassmannian,
    quotSchemeCongrHom_quotToGrassmannian_assoc, schemeCongrHom_trans]

/-- **Equivariant Quot scheme isomorphism** `quotScheme R S E k ≅ quotScheme R S' E' k`. -/
def quotSchemeCongr (σ : S ≃ₐ[R] S') (τ : E ≃ₗ[R] E')
    (hστ : ∀ (s : S) (x : E), τ (s • x) = σ s • τ x) (k : ℕ) :
    quotScheme R S E k ≅ quotScheme R S' E' k where
  hom := quotSchemeCongrHom σ τ hστ k
  inv := quotSchemeCongrHom σ.symm τ.symm (fun s' y ↦
    τ.injective (by rw [τ.apply_symm_apply, hστ, σ.apply_symm_apply, τ.apply_symm_apply])) k
  hom_inv_id := by
    apply (cancel_mono (quotToGrassmannian R S E k)).1
    rw [Category.assoc, quotSchemeCongrHom_quotToGrassmannian,
      quotSchemeCongrHom_quotToGrassmannian_assoc, ← schemeCongrHom_trans,
      LinearEquiv.self_trans_symm, schemeCongrHom_refl, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (quotToGrassmannian R S' E' k)).1
    rw [Category.assoc, quotSchemeCongrHom_quotToGrassmannian,
      quotSchemeCongrHom_quotToGrassmannian_assoc, ← schemeCongrHom_trans,
      LinearEquiv.symm_trans_self, schemeCongrHom_refl, Category.comp_id, Category.id_comp]

/-- Forward morphism of `quotSchemeCongr`. -/
@[simp] theorem quotSchemeCongr_hom (σ : S ≃ₐ[R] S') (τ : E ≃ₗ[R] E')
    (hστ : ∀ (s : S) (x : E), τ (s • x) = σ s • τ x) (k : ℕ) :
    (quotSchemeCongr σ τ hστ k).hom = quotSchemeCongrHom σ τ hστ k := by
  unfold quotSchemeCongr; rfl

/-- Inverse morphism of `quotSchemeCongr`. -/
@[simp] theorem quotSchemeCongr_inv (σ : S ≃ₐ[R] S') (τ : E ≃ₗ[R] E')
    (hστ : ∀ (s : S) (x : E), τ (s • x) = σ s • τ x) (k : ℕ) :
    (quotSchemeCongr σ τ hστ k).inv = quotSchemeCongrHom σ.symm τ.symm (fun s' y ↦
      τ.injective (by rw [τ.apply_symm_apply, hστ, σ.apply_symm_apply, τ.apply_symm_apply])) k := by
  unfold quotSchemeCongr; rfl

/-- Slice isomorphism `Over.mk (quotToSpec R S E k) ≅ Over.mk (quotToSpec R S' E' k)`. -/
def quotSchemeOverCongr (σ : S ≃ₐ[R] S') (τ : E ≃ₗ[R] E')
    (hστ : ∀ (s : S) (x : E), τ (s • x) = σ s • τ x) (k : ℕ) :
    Over.mk (quotToSpec R S E k) ≅ Over.mk (quotToSpec R S' E' k) :=
  Over.isoMk (quotSchemeCongr σ τ hστ k)
    (by rw [quotSchemeCongr_hom]; exact quotSchemeCongrHom_quotToSpec σ τ hστ k)

/-- Definitional unfolding of `PaperLib.Module.Grassmannian.quotSchemeOverCongr`. -/
theorem quotSchemeOverCongr_def (σ : S ≃ₐ[R] S') (τ : E ≃ₗ[R] E')
    (hστ : ∀ (s : S) (x : E), τ (s • x) = σ s • τ x) (k : ℕ) :
    quotSchemeOverCongr σ τ hστ k = Over.isoMk (quotSchemeCongr σ τ hστ k)
      (by rw [quotSchemeCongr_hom]; exact quotSchemeCongrHom_quotToSpec σ τ hστ k) := by
  unfold quotSchemeOverCongr; rfl

/-- Covariant scheme morphism `hilbScheme R S k ⟶ hilbScheme R S' k` induced by `σ : S ≃ₐ[R] S'`. -/
@[expose] def hilbSchemeCongrHom (σ : S ≃ₐ[R] S') (k : ℕ) :
    hilbScheme R S k ⟶ hilbScheme R S' k :=
  subschemeMap (schemeHilbIdealLocus R S k) (schemeHilbIdealLocus R S' k)
    (schemeCongrHom k σ.toLinearEquiv) <| by
      rw [← comap_schemeCongrHom_hilbIdealLocus σ k]
      exact (schemeHilbIdealLocus R S' k).le_map_comap (schemeCongrHom k σ.toLinearEquiv)

/-- Definitional expansion of `PaperLib.Module.Grassmannian.hilbSchemeCongrHom`. -/
theorem hilbSchemeCongrHom_def (σ : S ≃ₐ[R] S') (k : ℕ) :
    hilbSchemeCongrHom σ k = subschemeMap (schemeHilbIdealLocus R S k)
      (schemeHilbIdealLocus R S' k) (schemeCongrHom k σ.toLinearEquiv) (by
        rw [← comap_schemeCongrHom_hilbIdealLocus σ k]
        exact (schemeHilbIdealLocus R S' k).le_map_comap (schemeCongrHom k σ.toLinearEquiv)) := rfl

/-- `hilbSchemeCongrHom σ k` intertwines `hilbToGrassmannian` with
`schemeCongrHom k σ.toLinearEquiv`. -/
@[reassoc (attr := simp)]
theorem hilbSchemeCongrHom_hilbToGrassmannian (σ : S ≃ₐ[R] S') (k : ℕ) :
    hilbSchemeCongrHom σ k ≫ hilbToGrassmannian R S' k =
      hilbToGrassmannian R S k ≫ schemeCongrHom k σ.toLinearEquiv := subschemeMap_subschemeι _ _ _ _

/-- `hilbSchemeCongrHom σ k` commutes with `hilbToSpec` over `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem hilbSchemeCongrHom_hilbToSpec (σ : S ≃ₐ[R] S') (k : ℕ) :
    hilbSchemeCongrHom σ k ≫ hilbToSpec R S' k = hilbToSpec R S k := by
  rw [← hilbToGrassmannian_toSpec, ← Category.assoc, hilbSchemeCongrHom_hilbToGrassmannian,
    Category.assoc, schemeCongrHom_toSpec, hilbToGrassmannian_toSpec]

/-- Identity functoriality of `hilbSchemeCongrHom`. -/
@[simp] theorem hilbSchemeCongrHom_refl (k : ℕ) :
    hilbSchemeCongrHom (AlgEquiv.refl : S ≃ₐ[R] S) k = 𝟙 (hilbScheme R S k) := by
  apply (cancel_mono (hilbToGrassmannian R S k)).1
  have hlin : (AlgEquiv.refl : S ≃ₐ[R] S).toLinearEquiv = LinearEquiv.refl R S := by ext; rfl
  rw [hilbSchemeCongrHom_hilbToGrassmannian, hlin, schemeCongrHom_refl,
    Category.comp_id, Category.id_comp]

/-- Composition functoriality of `hilbSchemeCongrHom`. -/
theorem hilbSchemeCongrHom_trans (σ₁ : S ≃ₐ[R] S') (σ₂ : S' ≃ₐ[R] S'') (k : ℕ) :
    hilbSchemeCongrHom (σ₁.trans σ₂) k = hilbSchemeCongrHom σ₁ k ≫ hilbSchemeCongrHom σ₂ k := by
  apply (cancel_mono (hilbToGrassmannian R S'' k)).1
  have hlin : (σ₁.trans σ₂).toLinearEquiv = σ₁.toLinearEquiv.trans σ₂.toLinearEquiv := by ext; rfl
  rw [hilbSchemeCongrHom_hilbToGrassmannian, hlin, schemeCongrHom_trans, Category.assoc,
    hilbSchemeCongrHom_hilbToGrassmannian, hilbSchemeCongrHom_hilbToGrassmannian_assoc]

/-- Action of `hilbSchemeCongrHom σ k` on affine `A`-points classified by
`schemeHilbIdealLocusHomEquiv`. -/
theorem schemeHilbIdealLocusHomEquiv_comp_hilbSchemeCongrHom {A : Type u} [CommRing A] [Algebra R A]
    (σ : S ≃ₐ[R] S') (k : ℕ) (N : {N : G(k, A ⊗[R] S; A) // N.hilbIdealLocus = ⊥}) :
    (schemeHilbIdealLocusHomEquiv R S k A N).1 ≫ hilbSchemeCongrHom σ k =
      (schemeHilbIdealLocusHomEquiv R S' k A
        ⟨mapLinearEquiv σ.toLinearEquiv N.1,
          (hilbIdealLocus_mapLinearEquiv σ N.1).trans N.2⟩).1 := by
  apply (cancel_mono (hilbToGrassmannian R S' k)).1
  rw [Category.assoc, hilbSchemeCongrHom_hilbToGrassmannian,
    schemeHilbIdealLocusHomEquiv_apply_comp_hilbToGrassmannian_assoc, toSchemeHom_schemeCongrHom,
    schemeHilbIdealLocusHomEquiv_apply_comp_hilbToGrassmannian]

/-- **Equivariant affine Hilbert scheme isomorphism** `hilbScheme R S k ≅ hilbScheme R S' k`. -/
def hilbSchemeCongr (σ : S ≃ₐ[R] S') (k : ℕ) : hilbScheme R S k ≅ hilbScheme R S' k where
  hom := hilbSchemeCongrHom σ k
  inv := hilbSchemeCongrHom σ.symm k
  hom_inv_id := by rw [← hilbSchemeCongrHom_trans, AlgEquiv.self_trans_symm,
    hilbSchemeCongrHom_refl]
  inv_hom_id := by rw [← hilbSchemeCongrHom_trans, AlgEquiv.symm_trans_self,
    hilbSchemeCongrHom_refl]

/-- Forward morphism of `hilbSchemeCongr`. -/
@[simp] theorem hilbSchemeCongr_hom (σ : S ≃ₐ[R] S') (k : ℕ) :
    (hilbSchemeCongr σ k).hom = hilbSchemeCongrHom σ k := by unfold hilbSchemeCongr; rfl

/-- Inverse morphism of `hilbSchemeCongr`. -/
@[simp] theorem hilbSchemeCongr_inv (σ : S ≃ₐ[R] S') (k : ℕ) :
    (hilbSchemeCongr σ k).inv = hilbSchemeCongrHom σ.symm k := by unfold hilbSchemeCongr; rfl

/-- Slice isomorphism `Over.mk (hilbToSpec R S k) ≅ Over.mk (hilbToSpec R S' k)`. -/
def hilbSchemeOverCongr (σ : S ≃ₐ[R] S') (k : ℕ) :
    Over.mk (hilbToSpec R S k) ≅ Over.mk (hilbToSpec R S' k) :=
  Over.isoMk (hilbSchemeCongr σ k)
    (by rw [hilbSchemeCongr_hom]; exact hilbSchemeCongrHom_hilbToSpec σ k)

/-- Definitional unfolding of `PaperLib.Module.Grassmannian.hilbSchemeOverCongr`. -/
theorem hilbSchemeOverCongr_def (σ : S ≃ₐ[R] S') (k : ℕ) :
    hilbSchemeOverCongr σ k = Over.isoMk (hilbSchemeCongr σ k)
      (by rw [hilbSchemeCongr_hom]; exact hilbSchemeCongrHom_hilbToSpec σ k) := by
  unfold hilbSchemeOverCongr; rfl

end SchemeEquivariance

end Module.Grassmannian

namespace AlgebraicGeometry

section PunctualAndRepresentedAut

universe u

/-- Canonical `R`-algebra isomorphism `(S ⧸ 𝔪 ^ n) ≃ₐ[R] (S' ⧸ 𝔪' ^ n)` induced by `σ : S ≃ₐ[R] S'`
sending `𝔪` onto `𝔪'`. -/
def infinitesimalQuotAlgCongr {R S S' : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing S'] [Algebra R S'] (σ : S ≃ₐ[R] S') {𝔪 : _root_.Ideal S} {𝔪' : _root_.Ideal S'}
    (h𝔪 : 𝔪.map σ.toRingHom = 𝔪') (n : ℕ) : (S ⧸ 𝔪 ^ n) ≃ₐ[R] (S' ⧸ 𝔪' ^ n) :=
  have hpow : (𝔪 ^ n).map (σ.toRingEquiv : S →+* S') = 𝔪' ^ n := by
    change (𝔪 ^ n).map σ.toRingHom = 𝔪' ^ n; rw [_root_.Ideal.map_pow, h𝔪]
  AlgEquiv.ofRingEquiv (f := _root_.Ideal.quotientEquiv (𝔪 ^ n) (𝔪' ^ n) σ.toRingEquiv hpow.symm)
    fun r ↦ by
      change _root_.Ideal.Quotient.mk (𝔪' ^ n) (σ (algebraMap R S r)) =
        _root_.Ideal.Quotient.mk (𝔪' ^ n) (algebraMap R S' r)
      rw [σ.commutes r]

/-- Action of `infinitesimalQuotAlgCongr` on quotient residue classes. -/
@[simp, grind =] theorem infinitesimalQuotAlgCongr_mk {R S S' : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing S'] [Algebra R S'] (σ : S ≃ₐ[R] S') {𝔪 : _root_.Ideal S}
    {𝔪' : _root_.Ideal S'} (h𝔪 : 𝔪.map σ.toRingHom = 𝔪') (n : ℕ) (s : S) :
    infinitesimalQuotAlgCongr σ h𝔪 n (_root_.Ideal.Quotient.mk (𝔪 ^ n) s) =
      _root_.Ideal.Quotient.mk (𝔪' ^ n) (σ s) := by unfold infinitesimalQuotAlgCongr; rfl

/-- **Equivariant punctual Hilbert scheme isomorphism** in `Over (Spec (.of R))` induced by an
`R`-algebra equivalence `σ : S ≃ₐ[R] S'` mapping `𝔪` onto `𝔪'`. -/
def punctualHilbSchemeCongr {R S S' : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing S'] [Algebra R S'] (σ : S ≃ₐ[R] S') {𝔪 : _root_.Ideal S} {𝔪' : _root_.Ideal S'}
    (h𝔪 : 𝔪.map σ.toRingHom = 𝔪') (n : ℕ) :
    Over.mk (punctualHilbToSpec R S 𝔪 n) ≅ Over.mk (punctualHilbToSpec R S' 𝔪' n) :=
  Module.Grassmannian.hilbSchemeOverCongr (infinitesimalQuotAlgCongr σ h𝔪 n) n

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.punctualHilbSchemeCongr`. -/
theorem punctualHilbSchemeCongr_def {R S S' : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing S'] [Algebra R S'] (σ : S ≃ₐ[R] S') {𝔪 : _root_.Ideal S} {𝔪' : _root_.Ideal S'}
    (h𝔪 : 𝔪.map σ.toRingHom = 𝔪') (n : ℕ) :
    punctualHilbSchemeCongr σ h𝔪 n =
      Module.Grassmannian.hilbSchemeOverCongr (infinitesimalQuotAlgCongr σ h𝔪 n) n := by
  unfold punctualHilbSchemeCongr; rfl

private def uliftDownNatIso {C : Type*} [Category* C] {F G : C ⥤ Type u}
    (e : F ⋙ uliftFunctor.{u + 1, u} ≅ G ⋙ uliftFunctor.{u + 1, u}) : F ≅ G :=
  NatIso.ofComponents
    (fun T ↦ {
      hom := ↾fun φ ↦ (e.hom.app T ⟨φ⟩).down
      inv := ↾fun ψ ↦ (e.inv.app T ⟨ψ⟩).down
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun φ ↦
        congrArg ULift.down (ConcreteCategory.congr_hom (e.hom_inv_id_app T) ⟨φ⟩)
      inv_hom_id := ConcreteCategory.hom_ext _ _ fun ψ ↦
        congrArg ULift.down (ConcreteCategory.congr_hom (e.inv_hom_id_app T) ⟨ψ⟩) })
    (fun {_ _} g ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
      congrArg ULift.down (ConcreteCategory.congr_hom (e.hom.naturality g) ⟨φ⟩))

/-- **Yoneda Equivariant Automorphism Lifting** for any representing natural isomorphism
`e : yoneda.obj (Over.mk π) ⋙ uliftFunctor ≅ F`: every natural automorphism `α : F ≅ F` descends
canonically to an `Over B`-automorphism of `(P, π)`. -/
def representedOverAut {B : Scheme.{u}} {F : (Over B)ᵒᵖ ⥤ Type (u + 1)}
    {P : Scheme.{u}} {π : P ⟶ B}
    (e : yoneda.obj (Over.mk π) ⋙ uliftFunctor.{u + 1, u} ≅ F) (α : F ≅ F) :
    Over.mk π ≅ Over.mk π where
  hom := yoneda.preimage (uliftDownNatIso (e ≪≫ α ≪≫ e.symm)).hom
  inv := yoneda.preimage (uliftDownNatIso (e ≪≫ α ≪≫ e.symm)).inv
  hom_inv_id := yoneda.map_injective (by simp)
  inv_hom_id := yoneda.map_injective (by simp)

/-- Yoneda image of `(representedOverAut e α).hom` on `T`-points. -/
theorem representedOverAut_hom_app {B : Scheme.{u}} {F : (Over B)ᵒᵖ ⥤ Type (u + 1)}
    {P : Scheme.{u}} {π : P ⟶ B} (e : yoneda.obj (Over.mk π) ⋙ uliftFunctor.{u + 1, u} ≅ F)
    (α : F ≅ F) (T : (Over B)ᵒᵖ) (φ : T.unop ⟶ Over.mk π) :
    (yoneda.map (representedOverAut e α).hom).app T φ =
      ((e ≪≫ α ≪≫ e.symm).hom.app T ⟨φ⟩).down := by
  change (yoneda.map (yoneda.preimage (uliftDownNatIso (e ≪≫ α ≪≫ e.symm)).hom)).app T φ = _
  rw [yoneda.map_preimage]; rfl

/-- `representedOverAut e (Iso.refl F)` is the identity `Over B`-automorphism. -/
@[simp] theorem representedOverAut_refl {B : Scheme.{u}} {F : (Over B)ᵒᵖ ⥤ Type (u + 1)}
    {P : Scheme.{u}} {π : P ⟶ B}
    (e : yoneda.obj (Over.mk π) ⋙ uliftFunctor.{u + 1, u} ≅ F) :
    representedOverAut e (Iso.refl F) = Iso.refl (Over.mk π) := by
  ext1; apply yoneda.map_injective
  rw [representedOverAut, yoneda.map_preimage, Iso.refl_hom, CategoryTheory.Functor.map_id]
  ext T φ
  have hid : e ≪≫ Iso.refl F ≪≫ e.symm =
      Iso.refl (yoneda.obj (Over.mk π) ⋙ uliftFunctor.{u + 1, u}) := by simp
  change ((e ≪≫ Iso.refl F ≪≫ e.symm).hom.app T ⟨φ⟩).down = φ; rw [hid]; rfl

/-- `representedOverAut e` respects composition of natural automorphisms `α₁ ≪≫ α₂`. -/
theorem representedOverAut_trans {B : Scheme.{u}} {F : (Over B)ᵒᵖ ⥤ Type (u + 1)}
    {P : Scheme.{u}} {π : P ⟶ B}
    (e : yoneda.obj (Over.mk π) ⋙ uliftFunctor.{u + 1, u} ≅ F) (α₁ α₂ : F ≅ F) :
    representedOverAut e (α₁ ≪≫ α₂) = representedOverAut e α₁ ≪≫ representedOverAut e α₂ := by
  ext1; apply yoneda.map_injective
  rw [representedOverAut, Iso.trans_hom, Functor.map_comp, yoneda.map_preimage,
    representedOverAut, representedOverAut, yoneda.map_preimage, yoneda.map_preimage]
  ext T φ
  have hcomp : e ≪≫ (α₁ ≪≫ α₂) ≪≫ e.symm =
      (e ≪≫ α₁ ≪≫ e.symm) ≪≫ (e ≪≫ α₂ ≪≫ e.symm) := by simp [Iso.trans_assoc]
  change ((e ≪≫ (α₁ ≪≫ α₂) ≪≫ e.symm).hom.app T ⟨φ⟩).down =
    ((e ≪≫ α₂ ≪≫ e.symm).hom.app T ⟨((e ≪≫ α₁ ≪≫ e.symm).hom.app T ⟨φ⟩).down⟩).down
  rw [hcomp]; rfl

/-- **Faithfulness of `representedOverAut`**: distinct natural automorphisms of `F` induce
distinct `Over B`-automorphisms of `(P, π)`. -/
theorem representedOverAut_injective {B : Scheme.{u}} {F : (Over B)ᵒᵖ ⥤ Type (u + 1)}
    {P : Scheme.{u}} {π : P ⟶ B}
    (e : yoneda.obj (Over.mk π) ⋙ uliftFunctor.{u + 1, u} ≅ F) :
    Function.Injective (representedOverAut e) := by
  intro α₁ α₂ heq
  have hmap : yoneda.map (representedOverAut e α₁).hom =
      yoneda.map (representedOverAut e α₂).hom := congrArg (fun g ↦ yoneda.map g.hom) heq
  rw [representedOverAut, representedOverAut, yoneda.map_preimage, yoneda.map_preimage] at hmap
  have hconj : e ≪≫ α₁ ≪≫ e.symm = e ≪≫ α₂ ≪≫ e.symm := by
    ext1; ext T x; rcases x with ⟨φ⟩; apply ULift.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hmap T) φ
  have h1 : e.symm ≪≫ (e ≪≫ α₁ ≪≫ e.symm) ≪≫ e = α₁ := by simp [Iso.trans_assoc]
  have h2 : e.symm ≪≫ (e ≪≫ α₂ ≪≫ e.symm) ≪≫ e = α₂ := by simp [Iso.trans_assoc]
  rw [← h1, hconj, h2]

/-- Induced `Over B`-automorphism on any Hilbert scheme of points `R : HilbPointsRep f n` from a
natural automorphism of `hilbPointsFunctor f n`. -/
def hilbPointsOverAut {X B : Scheme.{u}} {f : X ⟶ B} {n : ℕ}
    (R : TauCeti.AlgebraicGeometry.HilbPointsRep f n)
    (α : PaperLib.AlgebraicGeometry.Stack.PicardQuot.hilbPointsFunctor f n ≅
      PaperLib.AlgebraicGeometry.Stack.PicardQuot.hilbPointsFunctor f n) :
    Over.mk R.toBase ≅ Over.mk R.toBase := representedOverAut (hilbPointsRepNatIso R) α

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.hilbPointsOverAut`. -/
theorem hilbPointsOverAut_def {X B : Scheme.{u}} {f : X ⟶ B} {n : ℕ}
    (R : TauCeti.AlgebraicGeometry.HilbPointsRep f n)
    (α : PaperLib.AlgebraicGeometry.Stack.PicardQuot.hilbPointsFunctor f n ≅
      PaperLib.AlgebraicGeometry.Stack.PicardQuot.hilbPointsFunctor f n) :
    hilbPointsOverAut R α = representedOverAut (hilbPointsRepNatIso R) α := by
  unfold hilbPointsOverAut; rfl

end PunctualAndRepresentedAut

end AlgebraicGeometry

/-! ### 2. Equivariant Zariski Tangent-Obstruction Identification `T_{[Z]} Hilb ≃ Hom(I_Z, O_Z)` -/

namespace Ideal

section HomEquivNormal

variable {P : Type*} [CommRing P]

/-- **Universal Conormal-to-Normal Hom Identification**: for any ideal `I : Ideal P` and any
`(P ⧸ I)`-module `Q`, `P`-linear homomorphisms `I →ₗ[P] Q` automatically vanish on `I²` and are
canonically `(P ⧸ I)`-linearly isomorphic to `I.NormalModule Q`. -/
@[expose] def homEquivNormalModule (I : _root_.Ideal P) (Q : Type*) [AddCommGroup Q] [Module P Q]
    [Module (P ⧸ I) Q] [IsScalarTower P (P ⧸ I) Q] : (I →ₗ[P] Q) ≃ₗ[P ⧸ I] I.NormalModule Q where
  toFun φ :=
    { toFun := Submodule.liftQ (I • ⊤ : Submodule P I) φ <| by
        rw [Submodule.smul_le]; intro r hr x _
        rw [LinearMap.mem_ker, map_smul, ← IsScalarTower.algebraMap_smul (P ⧸ I) r (φ x),
          _root_.Ideal.Quotient.algebraMap_eq, _root_.Ideal.Quotient.eq_zero_iff_mem.mpr hr,
          zero_smul]
      map_add' := map_add _
      map_smul' := fun q c ↦ by
        obtain ⟨r, rfl⟩ := _root_.Ideal.Quotient.mk_surjective q
        obtain ⟨x, rfl⟩ := I.toCotangent_surjective c
        have hcot : _root_.Ideal.Quotient.mk I r • I.toCotangent x = I.toCotangent (r • x) := rfl
        rw [RingHom.id_apply, hcot]; change φ (r • x) = _root_.Ideal.Quotient.mk I r • φ x
        rw [map_smul, ← IsScalarTower.algebraMap_smul (P ⧸ I) r (φ x),
          _root_.Ideal.Quotient.algebraMap_eq] }
  invFun ψ :=
    { toFun := fun x ↦ ψ (I.toCotangent x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun r x ↦ by
        have hcot : I.toCotangent (r • x) = _root_.Ideal.Quotient.mk I r • I.toCotangent x := rfl
        rw [RingHom.id_apply, hcot, map_smul,
          ← IsScalarTower.algebraMap_smul (P ⧸ I) r (ψ (I.toCotangent x)),
          _root_.Ideal.Quotient.algebraMap_eq] }
  left_inv _ := by ext; rfl
  right_inv _ := _root_.Ideal.NormalModule.ext_toCotangent fun _ ↦ rfl
  map_add' _ _ := _root_.Ideal.NormalModule.ext_toCotangent fun _ ↦ rfl
  map_smul' _ _ := _root_.Ideal.NormalModule.ext_toCotangent fun _ ↦ rfl

/-- Evaluating `homEquivNormalModule I Q φ` on `I.toCotangent x` recovers `φ x`. -/
@[simp, grind =] theorem homEquivNormalModule_apply_toCotangent (I : _root_.Ideal P) {Q : Type*}
    [AddCommGroup Q] [Module P Q] [Module (P ⧸ I) Q] [IsScalarTower P (P ⧸ I) Q]
    (φ : I →ₗ[P] Q) (x : I) : homEquivNormalModule I Q φ (I.toCotangent x) = φ x := rfl

/-- Evaluating `(homEquivNormalModule I Q).symm ψ` on `x : I` applies `ψ` to `I.toCotangent x`. -/
@[simp, grind =] theorem homEquivNormalModule_symm_apply (I : _root_.Ideal P) {Q : Type*}
    [AddCommGroup Q] [Module P Q] [Module (P ⧸ I) Q] [IsScalarTower P (P ⧸ I) Q]
    (ψ : I.NormalModule Q) (x : I) :
    (homEquivNormalModule I Q).symm ψ x = ψ (I.toCotangent x) := rfl

/-- **Intrinsic Normal Identification**: canonical `(P ⧸ I)`-linear isomorphism
`(I →ₗ[P] (P ⧸ I)) ≃ₗ[P ⧸ I] I.IntrinsicNormalModule`. -/
@[expose] def homQuotientEquivIntrinsicNormal (I : _root_.Ideal P) :
    (I →ₗ[P] (P ⧸ I)) ≃ₗ[P ⧸ I] I.IntrinsicNormalModule := homEquivNormalModule I (P ⧸ I)

/-- Evaluation of `homQuotientEquivIntrinsicNormal I` on `I.toCotangent x`. -/
@[simp, grind =] theorem homQuotientEquivIntrinsicNormal_apply_toCotangent (I : _root_.Ideal P)
    (φ : I →ₗ[P] (P ⧸ I)) (x : I) :
    homQuotientEquivIntrinsicNormal I φ (I.toCotangent x) = φ x := rfl

/-- Evaluation of `(homQuotientEquivIntrinsicNormal I).symm`. -/
@[simp, grind =] theorem homQuotientEquivIntrinsicNormal_symm_apply (I : _root_.Ideal P)
    (ψ : I.IntrinsicNormalModule) (x : I) :
    (homQuotientEquivIntrinsicNormal I).symm ψ x = ψ (I.toCotangent x) := rfl

end HomEquivNormal

end Ideal

namespace Module.Grassmannian

open _root_.Module.Grassmannian

section ZariskiTangentObstructionBridge

universe u v w

variable {R : Type u} [CommRing R] {S S' : Type v} [CommRing S] [Algebra R S]
  [CommRing S'] [Algebra R S'] {A : Type w} [CommRing A] [Algebra R A] {k : ℕ}

/-- **Zariski Tangent Intrinsic-Normal Equivalence**: for any ideal-locus point
`(N, hN : N.hilbIdealLocus = ⊥)` in `G(k, A ⊗[R] S; A)`, the dual-number Hilbert fiber over `N` is
canonically in bijection with `(N.hilbIdeal hN).IntrinsicNormalModule`. -/
def hilbDualNumberFiberEquivIntrinsicNormal (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    (N.hilbIdeal hN).IntrinsicNormalModule ≃
      {N' : G(k, DualNumber A ⊗[R] S; DualNumber A) //
        map (TrivSqZeroExt.fstHom R A A) N' = N ∧ N'.hilbIdealLocus = ⊥} :=
  (PaperLib.Ideal.homQuotientEquivIntrinsicNormal (N.hilbIdeal hN)).symm.toEquiv.trans
    (hilbDualNumberFiberEquiv N hN)

/-- Pointwise evaluation of `hilbDualNumberFiberEquivIntrinsicNormal`. -/
@[simp] theorem hilbDualNumberFiberEquivIntrinsicNormal_apply (N : G(k, A ⊗[R] S; A))
    (hN : N.hilbIdealLocus = ⊥) (ψ : (N.hilbIdeal hN).IntrinsicNormalModule) :
    hilbDualNumberFiberEquivIntrinsicNormal N hN ψ = hilbDualNumberFiberEquiv N hN
      ((PaperLib.Ideal.homQuotientEquivIntrinsicNormal (N.hilbIdeal hN)).symm ψ) := by
  unfold hilbDualNumberFiberEquivIntrinsicNormal; rfl

/-- **Hilbert-to-Cotangent-`T^1` Connecting Homomorphism**: sends a Zariski tangent vector
`φ : N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)` of `hilbScheme R S k` at `[Z]` to
its underlying abstract first-order deformation class in
`_root_.Algebra.CotangentT1 A ((A ⊗[R] S) ⧸ N.hilbIdeal hN) ((A ⊗[R] S) ⧸ N.hilbIdeal hN)`. -/
@[expose] def hilbTangentToCotangentT1 (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    (N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) →ₗ[(A ⊗[R] S) ⧸ N.hilbIdeal hN]
      _root_.Algebra.CotangentT1 A ((A ⊗[R] S) ⧸ N.hilbIdeal hN)
        ((A ⊗[R] S) ⧸ N.hilbIdeal hN) :=
  PaperLib.Algebra.normalToCotangentT1 A (N.hilbIdeal hN) ((A ⊗[R] S) ⧸ N.hilbIdeal hN) ∘ₗ
    (PaperLib.Ideal.homQuotientEquivIntrinsicNormal (N.hilbIdeal hN)).toLinearMap

/-- Definitional expansion of `PaperLib.Module.Grassmannian.hilbTangentToCotangentT1`. -/
theorem hilbTangentToCotangentT1_def (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    hilbTangentToCotangentT1 N hN =
      PaperLib.Algebra.normalToCotangentT1 A (N.hilbIdeal hN) ((A ⊗[R] S) ⧸ N.hilbIdeal hN) ∘ₗ
        (PaperLib.Ideal.homQuotientEquivIntrinsicNormal (N.hilbIdeal hN)).toLinearMap := rfl

/-- **Jacobi–Zariski Exactness for Hilbert Zariski Tangent Vectors**: the image of
`hilbTangentToCotangentT1 N hN` inside `T^1(B₀ / A, B₀)` (`B₀ = (A ⊗[R] S) ⧸ N.hilbIdeal hN`) is
precisely the kernel of the ambient obstruction/pullback map into `T^1((A ⊗[R] S) / A, B₀)`. -/
theorem exact_hilbTangentToCotangentT1 (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    Function.Exact (hilbTangentToCotangentT1 N hN)
      (PaperLib.Exal.pullbackLinearMap (A ⊗[R] S) ((A ⊗[R] S) ⧸ N.hilbIdeal hN)
        (A := A) (M := (A ⊗[R] S) ⧸ N.hilbIdeal hN)) := by
  intro x
  rw [(PaperLib.Algebra.exact_normalToCotangentT1_pullback A (N.hilbIdeal hN)
    ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) x]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨(PaperLib.Ideal.homQuotientEquivIntrinsicNormal (N.hilbIdeal hN)).symm y,
      by rw [hilbTangentToCotangentT1_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, hy]⟩,
    fun ⟨z, hz⟩ ↦ ⟨PaperLib.Ideal.homQuotientEquivIntrinsicNormal (N.hilbIdeal hN) z, hz⟩⟩

/-- **Formally Smooth Surjectivity**: whenever `A ⊗[R] S` is formally smooth over `A`, every
first-order abstract deformation in `T^1(Z / Spec A)` lifts to an embedded Zariski tangent vector in
`T_{[Z]} Hilb^k(Spec S / Spec R)`. -/
theorem surjective_hilbTangentToCotangentT1_of_formallySmooth
    [_root_.Algebra.FormallySmooth A (A ⊗[R] S)] (N : G(k, A ⊗[R] S; A))
    (hN : N.hilbIdealLocus = ⊥) : Function.Surjective (hilbTangentToCotangentT1 N hN) :=
  (PaperLib.Algebra.surjective_normalToCotangentT1_of_formallySmooth A (N.hilbIdeal hN)
    ((A ⊗[R] S) ⧸ N.hilbIdeal hN)).comp
    (PaperLib.Ideal.homQuotientEquivIntrinsicNormal (N.hilbIdeal hN)).surjective

/-- Ideal pushforward `(N.hilbIdeal hN).map (_root_.Algebra.TensorProduct.congr 1 σ)` equals
`(mapLinearEquiv σ.toLinearEquiv N).hilbIdeal _`. -/
theorem map_hilbIdeal_eq_hilbIdeal_mapLinearEquiv (σ : S ≃ₐ[R] S')
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    (N.hilbIdeal hN).map
        (_root_.Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) σ).toRingHom =
      (mapLinearEquiv σ.toLinearEquiv N).hilbIdeal ((hilbIdealLocus_mapLinearEquiv σ N).trans hN)
        := by
  let e := _root_.Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) σ
  have hlin : ∀ w : A ⊗[R] S, e w = σ.toLinearEquiv.baseChange R A S S' w := fun w ↦
    w.inductionOn (fun _ _ ↦ rfl) (fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv])
  ext z; rw [_root_.Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective, mem_hilbIdeal,
    toSubmodule_mapLinearEquiv]
  refine exists_congr fun x ↦ ?_; rw [mem_hilbIdeal]
  exact and_congr_right fun _ ↦ by
    change e x = z ↔ σ.toLinearEquiv.baseChange R A S S' x = z; rw [hlin x]

private lemma baseChange_symm_apply {B : Type*} [CommRing B] [Algebra R B]
    (e : S ≃ₗ[R] S') (w : B ⊗[R] S) : e.symm.baseChange R B S' S (e.baseChange R B S S' w) = w :=
  w.inductionOn (fun _ _ ↦ by simp) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])

private lemma baseChange_apply_symm {B : Type*} [CommRing B] [Algebra R B]
    (e : S ≃ₗ[R] S') (w' : B ⊗[R] S') :
    e.baseChange R B S S' (e.symm.baseChange R B S' S w') = w' := baseChange_symm_apply e.symm w'

/-- `A`-linear isomorphism `N.hilbIdeal hN ≃ₗ[A] (mapLinearEquiv σ N).hilbIdeal _` induced by
`σ : S ≃ₐ[R] S'`. -/
def hilbIdealCongrEquiv (σ : S ≃ₐ[R] S') (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    N.hilbIdeal hN ≃ₗ[A]
      (mapLinearEquiv σ.toLinearEquiv N).hilbIdeal
        ((hilbIdealLocus_mapLinearEquiv σ N).trans hN) where
  toFun x := ⟨σ.toLinearEquiv.baseChange R A S S' x.1, (mem_hilbIdeal _ _).2
    (by rw [toSubmodule_mapLinearEquiv]; exact ⟨x.1, (mem_hilbIdeal N hN).1 x.2, rfl⟩)⟩
  invFun y := ⟨σ.toLinearEquiv.symm.baseChange R A S' S y.1, by
    have hy : y.1 ∈ (mapLinearEquiv σ.toLinearEquiv N).toSubmodule := (mem_hilbIdeal _ _).1 y.2
    rw [toSubmodule_mapLinearEquiv] at hy; rcases hy with ⟨x, hx, hx_eq⟩
    rw [← hx_eq, mem_hilbIdeal]
    change σ.toLinearEquiv.symm.baseChange R A S' S (σ.toLinearEquiv.baseChange R A S S' x) ∈ _
    rwa [baseChange_symm_apply]⟩
  left_inv x := Subtype.ext (baseChange_symm_apply σ.toLinearEquiv x.1)
  right_inv y := Subtype.ext (baseChange_apply_symm σ.toLinearEquiv y.1)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Underlying coordinate of `hilbIdealCongrEquiv σ N hN x`. -/
@[simp] theorem hilbIdealCongrEquiv_apply_coe (σ : S ≃ₐ[R] S') (N : G(k, A ⊗[R] S; A))
    (hN : N.hilbIdealLocus = ⊥) (x : N.hilbIdeal hN) :
    (hilbIdealCongrEquiv σ N hN x).1 = σ.toLinearEquiv.baseChange R A S S' x.1 := by
  unfold hilbIdealCongrEquiv; rfl

/-- Underlying coordinate of `(hilbIdealCongrEquiv σ N hN).symm y`. -/
@[simp] theorem hilbIdealCongrEquiv_symm_apply_coe (σ : S ≃ₐ[R] S') (N : G(k, A ⊗[R] S; A))
    (hN : N.hilbIdealLocus = ⊥)
    (y : (mapLinearEquiv σ.toLinearEquiv N).hilbIdeal
      ((hilbIdealLocus_mapLinearEquiv σ N).trans hN)) :
    ((hilbIdealCongrEquiv σ N hN).symm y).1 = σ.toLinearEquiv.symm.baseChange R A S' S y.1 := by
  unfold hilbIdealCongrEquiv; rfl

/-- Induced `A`-algebra isomorphism on quotient coordinate rings
`((A ⊗[R] S) ⧸ N.hilbIdeal hN) ≃ₐ[A] ((A ⊗[R] S') ⧸ (mapLinearEquiv σ N).hilbIdeal _)`. -/
def hilbQuotCongrAlgEquiv (σ : S ≃ₐ[R] S') (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    ((A ⊗[R] S) ⧸ N.hilbIdeal hN) ≃ₐ[A]
      ((A ⊗[R] S') ⧸
        (mapLinearEquiv σ.toLinearEquiv N).hilbIdeal
          ((hilbIdealLocus_mapLinearEquiv σ N).trans hN)) := by
  let e := _root_.Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) σ
  have hmap : (N.hilbIdeal hN).map (e.toRingEquiv : A ⊗[R] S →+* A ⊗[R] S') =
      (mapLinearEquiv σ.toLinearEquiv N).hilbIdeal ((hilbIdealLocus_mapLinearEquiv σ N).trans hN) :=
    map_hilbIdeal_eq_hilbIdeal_mapLinearEquiv σ N hN
  exact AlgEquiv.ofRingEquiv (f := _root_.Ideal.quotientEquiv _ _ e.toRingEquiv hmap.symm)
    fun a ↦ by
      change _root_.Ideal.Quotient.mk _ (e (algebraMap A (A ⊗[R] S) a)) =
        _root_.Ideal.Quotient.mk _ (algebraMap A (A ⊗[R] S') a)
      rw [e.commutes a]

/-- **Equivariant Zariski Tangent Space Transport**: an `R`-algebra equivalence `σ : S ≃ₐ[R] S'`
induces a canonical `A`-linear equivalence between the Zariski tangent module `Hom(I_Z, O_Z)` at
`N` and the Zariski tangent module at `mapLinearEquiv σ.toLinearEquiv N`. -/
def hilbTangentCongr (σ : S ≃ₐ[R] S') (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    (N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) ≃ₗ[A]
      ((mapLinearEquiv σ.toLinearEquiv N).hilbIdeal
          ((hilbIdealLocus_mapLinearEquiv σ N).trans hN) →ₗ[A ⊗[R] S']
        ((A ⊗[R] S') ⧸
          (mapLinearEquiv σ.toLinearEquiv N).hilbIdeal
            ((hilbIdealLocus_mapLinearEquiv σ N).trans hN))) where
  toFun φ :=
    { toFun := fun y ↦ hilbQuotCongrAlgEquiv σ N hN (φ ((hilbIdealCongrEquiv σ N hN).symm y))
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun c' y ↦ by
        let e := _root_.Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) σ
        have he : ∀ w : A ⊗[R] S', σ.toLinearEquiv.symm.baseChange R A S' S w = e.symm w :=
          fun w ↦ w.inductionOn (fun _ _ ↦ rfl) (fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv])
        have hsymm_smul : (hilbIdealCongrEquiv σ N hN).symm (c' • y) =
            e.symm c' • (hilbIdealCongrEquiv σ N hN).symm y := Subtype.ext <| by
          simp only [hilbIdealCongrEquiv_symm_apply_coe, SetLike.val_smul, smul_eq_mul, he, map_mul]
        rw [RingHom.id_apply, hsymm_smul, φ.map_smul]
        obtain ⟨q, hq⟩ := _root_.Ideal.Quotient.mk_surjective
          (φ ((hilbIdealCongrEquiv σ N hN).symm y))
        rw [← hq]; change _root_.Ideal.Quotient.mk _ (e (e.symm c' * q)) =
          c' • _root_.Ideal.Quotient.mk _ (e q); rw [map_mul, e.apply_symm_apply]; rfl }
  invFun ψ :=
    { toFun := fun x ↦ (hilbQuotCongrAlgEquiv σ N hN).symm (ψ (hilbIdealCongrEquiv σ N hN x))
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun c x ↦ by
        let e := _root_.Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) σ
        have he : ∀ w : A ⊗[R] S, σ.toLinearEquiv.baseChange R A S S' w = e w :=
          fun w ↦ w.inductionOn (fun _ _ ↦ rfl) (fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv])
        have hsmul : hilbIdealCongrEquiv σ N hN (c • x) = e c • hilbIdealCongrEquiv σ N hN x :=
          Subtype.ext <| by
            simp only [hilbIdealCongrEquiv_apply_coe, SetLike.val_smul, smul_eq_mul, he, map_mul]
        rw [RingHom.id_apply, hsmul, ψ.map_smul]
        obtain ⟨q', hq'⟩ := _root_.Ideal.Quotient.mk_surjective (ψ (hilbIdealCongrEquiv σ N hN x))
        rw [← hq']; change _root_.Ideal.Quotient.mk _ (e.symm (e c * q')) =
          c • _root_.Ideal.Quotient.mk _ (e.symm q'); rw [map_mul, e.symm_apply_apply]; rfl }
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_add' _ _ := by ext; simp [map_add]
  map_smul' _ _ := by ext; simp [map_smul]

/-- Pointwise evaluation of `hilbTangentCongr`. -/
@[simp] theorem hilbTangentCongr_apply (σ : S ≃ₐ[R] S') (N : G(k, A ⊗[R] S; A))
    (hN : N.hilbIdealLocus = ⊥) (φ : N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN))
    (y : (mapLinearEquiv σ.toLinearEquiv N).hilbIdeal
      ((hilbIdealLocus_mapLinearEquiv σ N).trans hN)) :
    hilbTangentCongr σ N hN φ y =
      hilbQuotCongrAlgEquiv σ N hN (φ ((hilbIdealCongrEquiv σ N hN).symm y)) := by
  unfold hilbTangentCongr; rfl

/-- Evaluation of `hilbQuotCongrAlgEquiv` on quotient residue classes. -/
@[simp] theorem hilbQuotCongrAlgEquiv_mk (σ : S ≃ₐ[R] S') (N : G(k, A ⊗[R] S; A))
    (hN : N.hilbIdealLocus = ⊥) (q : A ⊗[R] S) :
    hilbQuotCongrAlgEquiv σ N hN (_root_.Ideal.Quotient.mk (N.hilbIdeal hN) q) =
      _root_.Ideal.Quotient.mk _ (σ.toLinearEquiv.baseChange R A S S' q) := by
  have he : _root_.Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) σ q =
      σ.toLinearEquiv.baseChange R A S S' q :=
    q.inductionOn (fun _ _ ↦ rfl) (fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv])
  exact congrArg (_root_.Ideal.Quotient.mk _) he

/-- **Equivariance of `hilbDualNumberFiberEquiv`**: transporting a Zariski tangent homomorphism
`φ` along `hilbTangentCongr σ N hN` and taking its dual-number Hilbert point equals transporting
`(hilbDualNumberFiberEquiv N hN φ).1` along `mapLinearEquiv σ.toLinearEquiv` over `DualNumber A`. -/
theorem hilbDualNumberFiberEquiv_hilbTangentCongr (σ : S ≃ₐ[R] S')
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (φ : N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) :
    (hilbDualNumberFiberEquiv (mapLinearEquiv σ.toLinearEquiv N)
        ((hilbIdealLocus_mapLinearEquiv σ N).trans hN) (hilbTangentCongr σ N hN φ)).1 =
      mapLinearEquiv σ.toLinearEquiv (hilbDualNumberFiberEquiv N hN φ).1 := by
  ext z'; conv_rhs => rw [toSubmodule_mapLinearEquiv]
  rw [hilbDualNumberFiberEquiv_apply, hilbDualNumberFiberEquiv_apply, dualNumberFiberEquiv_apply,
    dualNumberFiberEquiv_apply, toSubmodule_squareZeroLift, toSubmodule_squareZeroLift]
  have htsze : ∀ w : DualNumber A ⊗[R] S,
      trivSqZeroExtTensorEquiv R S' A A (σ.toLinearEquiv.baseChange R (DualNumber A) S S' w) =
        (σ.toLinearEquiv.baseChange R A S S' (trivSqZeroExtTensorEquiv R S A A w).1,
          (σ.toLinearEquiv.baseChange R A S S').toLinearMap.lTensor A
            (trivSqZeroExtTensorEquiv R S A A w).2) := fun w ↦ w.inductionOn
    (fun d s ↦ by
      rw [← d.inl_fst_add_inr_snd_eq, add_tmul, map_add, LinearEquiv.baseChange_tmul,
        LinearEquiv.baseChange_tmul, map_add, map_add, trivSqZeroExtTensorEquiv_inl_tmul,
        trivSqZeroExtTensorEquiv_inr_tmul, trivSqZeroExtTensorEquiv_inl_tmul,
        trivSqZeroExtTensorEquiv_inr_tmul]; ext <;> simp)
    (fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv, map_add]; ext <;> simp [map_add])
  have hmkQ : ∀ u : A ⊗[A] (A ⊗[R] S),
      Submodule.Quotient.equiv N.toSubmodule (mapLinearEquiv σ.toLinearEquiv N).toSubmodule
        (σ.toLinearEquiv.baseChange R A S S') (toSubmodule_mapLinearEquiv _ _).symm
        (TensorProduct.lid A _ (N.toSubmodule.mkQ.lTensor A u)) =
      TensorProduct.lid A _ ((mapLinearEquiv σ.toLinearEquiv N).toSubmodule.mkQ.lTensor A
        ((σ.toLinearEquiv.baseChange R A S S').toLinearMap.lTensor A u)) := fun u ↦
    u.inductionOn (fun _ _ ↦ by simp) (fun _ _ hu₁ hu₂ ↦ by simp [map_add, hu₁, hu₂])
  constructor
  · intro hz'; rw [mem_squareZeroLiftSubmodule_iff] at hz'; rcases hz' with ⟨hz1', hz2'⟩
    refine ⟨(σ.toLinearEquiv.symm.baseChange R (DualNumber A) S' S) z', ?_,
      baseChange_apply_symm σ.toLinearEquiv z'⟩
    change (σ.toLinearEquiv.symm.baseChange R (DualNumber A) S' S) z' ∈ squareZeroLiftSubmodule _ _
    rw [mem_squareZeroLiftSubmodule_iff]
    have hinv := htsze ((σ.toLinearEquiv.symm.baseChange R (DualNumber A) S' S) z')
    rw [baseChange_apply_symm] at hinv
    have h1 : (trivSqZeroExtTensorEquiv R S A A
        ((σ.toLinearEquiv.symm.baseChange R (DualNumber A) S' S) z')).1 =
        (σ.toLinearEquiv.symm.baseChange R A S' S) (trivSqZeroExtTensorEquiv R S' A A z').1 := by
      rw [congrArg Prod.fst hinv, baseChange_symm_apply]
    have hmem1 : (trivSqZeroExtTensorEquiv R S A A
        ((σ.toLinearEquiv.symm.baseChange R (DualNumber A) S' S) z')).1 ∈ N.toSubmodule := by
      rw [h1]
      have hz1_map : (trivSqZeroExtTensorEquiv R S' A A z').1 ∈
          N.toSubmodule.map (σ.toLinearEquiv.baseChange R A S S').toLinearMap := by
        rwa [← toSubmodule_mapLinearEquiv]
      rcases hz1_map with ⟨x₀, hx₀, hx₀eq⟩; rw [← hx₀eq]
      change σ.toLinearEquiv.symm.baseChange R A S' S
        (σ.toLinearEquiv.baseChange R A S S' x₀) ∈ N.toSubmodule; rwa [baseChange_symm_apply]
    refine ⟨hmem1, ?_⟩; apply (TensorProduct.lid A _).injective
    apply (Submodule.Quotient.equiv N.toSubmodule (mapLinearEquiv σ.toLinearEquiv N).toSubmodule
      (σ.toLinearEquiv.baseChange R A S S') (toSubmodule_mapLinearEquiv _ _).symm).injective
    have h2 : (σ.toLinearEquiv.baseChange R A S S').toLinearMap.lTensor A
        (trivSqZeroExtTensorEquiv R S A A
          ((σ.toLinearEquiv.symm.baseChange R (DualNumber A) S' S) z')).2 =
        (trivSqZeroExtTensorEquiv R S' A A z').2 := (congrArg Prod.snd hinv).symm
    rw [hmkQ, h2, hz2']; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, hilbDualDeformationLinearEquiv_apply,
      LinearMap.restrictScalars_apply, hilbTangentCongr_apply]
    have harg : (hilbIdealCongrEquiv σ N hN).symm ⟨(trivSqZeroExtTensorEquiv R S' A A z').1,
        (mem_hilbIdeal _ _).2 hz1'⟩ = ⟨_, (mem_hilbIdeal N hN).2 hmem1⟩ := Subtype.ext h1.symm
    rw [harg]
    obtain ⟨q₀, hq₀⟩ := _root_.Ideal.Quotient.mk_surjective (φ ⟨_, (mem_hilbIdeal N hN).2 hmem1⟩)
    rw [← hq₀, hilbQuotCongrAlgEquiv_mk]; rfl
  · rintro ⟨w, hw, rfl⟩; change w ∈ squareZeroLiftSubmodule _ _ at hw
    change (σ.toLinearEquiv.baseChange R (DualNumber A) S S') w ∈ squareZeroLiftSubmodule _ _
    rw [mem_squareZeroLiftSubmodule_iff] at hw ⊢; rcases hw with ⟨hw1, hw2⟩
    have hw_tsze := htsze w
    have hmem1' : (trivSqZeroExtTensorEquiv R S' A A
        (σ.toLinearEquiv.baseChange R (DualNumber A) S S' w)).1 ∈
        (mapLinearEquiv σ.toLinearEquiv N).toSubmodule := by
      rw [congrArg Prod.fst hw_tsze, toSubmodule_mapLinearEquiv]; exact ⟨_, hw1, rfl⟩
    refine ⟨hmem1', ?_⟩; rw [congrArg Prod.snd hw_tsze]
    apply (TensorProduct.lid A _).injective; rw [← hmkQ, hw2]; simp only [LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hilbDualDeformationLinearEquiv_apply,
      LinearMap.restrictScalars_apply, hilbTangentCongr_apply]
    have harg : (hilbIdealCongrEquiv σ N hN).symm ⟨(trivSqZeroExtTensorEquiv R S' A A
        (σ.toLinearEquiv.baseChange R (DualNumber A) S S' w)).1, (mem_hilbIdeal _ _).2 hmem1'⟩ =
        ⟨(trivSqZeroExtTensorEquiv R S A A w).1, (mem_hilbIdeal N hN).2 hw1⟩ := by
      apply Subtype.ext; change (σ.toLinearEquiv.symm.baseChange R A S' S)
        (trivSqZeroExtTensorEquiv R S' A A
          (σ.toLinearEquiv.baseChange R (DualNumber A) S S' w)).1 = _
      rw [congrArg Prod.fst hw_tsze, baseChange_symm_apply]
    rw [harg]
    obtain ⟨q₀, hq₀⟩ := _root_.Ideal.Quotient.mk_surjective (φ ⟨_, (mem_hilbIdeal N hN).2 hw1⟩)
    rw [← hq₀, hilbQuotCongrAlgEquiv_mk]; rfl

end ZariskiTangentObstructionBridge

end Module.Grassmannian

/-! ### 3. Induced Split Torus Actions, Homogeneous Fixed Ideals, and Ellingsrud–Strømme Cells -/

namespace AlgebraicGeometry

section GradedTorusHilbertAction

universe u

private def gradedTorusLinearMap {R M : Type*} {S : Type u} [CommRing R] [AddCommGroup M]
    [DecidableEq M] [CommRing S] [Algebra R S] (𝒜 : M → Submodule R S) [GradedAlgebra 𝒜]
    (χ : Multiplicative M →* Rˣ) : S →ₗ[R] S :=
  DirectSum.toModule R M S (fun m ↦ (χ (Multiplicative.ofAdd m) : R) • (𝒜 m).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

private lemma gradedTorusLinearMap_of_mem {R M : Type*} {S : Type u} [CommRing R] [AddCommGroup M]
    [DecidableEq M] [CommRing S] [Algebra R S] (𝒜 : M → Submodule R S) [GradedAlgebra 𝒜]
    (χ : Multiplicative M →* Rˣ) {m : M} {x : S} (hx : x ∈ 𝒜 m) :
    gradedTorusLinearMap 𝒜 χ x = (χ (Multiplicative.ofAdd m) : R) • x := by
  change DirectSum.toModule R M S _ (DirectSum.decomposeLinearEquiv 𝒜 (⟨x, hx⟩ : 𝒜 m).1) = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]; rfl

private def gradedTorusAlgHom {R M : Type*} {S : Type u} [CommRing R] [AddCommGroup M]
    [DecidableEq M] [CommRing S] [Algebra R S] (𝒜 : M → Submodule R S) [GradedAlgebra 𝒜]
    (χ : Multiplicative M →* Rˣ) : S →ₐ[R] S where
  toFun := gradedTorusLinearMap 𝒜 χ
  map_one' := by
    rw [gradedTorusLinearMap_of_mem 𝒜 χ SetLike.GradedOne.one_mem, ofAdd_zero, map_one,
      Units.val_one, one_smul]
  map_mul' x y := by
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous m₁ x₁ =>
      induction y using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | @homogeneous m₂ y₂ =>
        rw [gradedTorusLinearMap_of_mem 𝒜 χ (SetLike.GradedMul.mul_mem x₁.2 y₂.2),
          gradedTorusLinearMap_of_mem 𝒜 χ x₁.2, gradedTorusLinearMap_of_mem 𝒜 χ y₂.2,
          ofAdd_add, map_mul, Units.val_mul]; simp only [_root_.Algebra.smul_def, map_mul]; ring
      | add _ _ ih₁ ih₂ => rw [mul_add, map_add, map_add, ih₁, ih₂, mul_add]
    | add _ _ ih₁ ih₂ => rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul]
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by
    rw [gradedTorusLinearMap_of_mem 𝒜 χ
      ((mem_gradedZeroSubalgebra_iff 𝒜).mp ((gradedZeroSubalgebra 𝒜).algebraMap_mem r)),
      ofAdd_zero, map_one, Units.val_one, one_smul]

private lemma gradedTorusLinearMap_comp_inv {R M : Type*} {S : Type u} [CommRing R] [AddCommGroup M]
    [DecidableEq M] [CommRing S] [Algebra R S] (𝒜 : M → Submodule R S) [GradedAlgebra 𝒜]
    (χ : Multiplicative M →* Rˣ) (x : S) :
    gradedTorusLinearMap 𝒜 χ (gradedTorusLinearMap 𝒜 χ⁻¹ x) = x := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous m x =>
    rw [gradedTorusLinearMap_of_mem 𝒜 χ⁻¹ x.2, map_smul, gradedTorusLinearMap_of_mem 𝒜 χ x.2,
      smul_smul, ← Units.val_mul, ← MonoidHom.mul_apply, inv_mul_cancel]; simp
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- **Split Torus Character Automorphism** `S ≃ₐ[R] S` induced by an `M`-grading `𝒜` and an
`R`-point character `χ : Multiplicative M →* Rˣ`, scaling each homogeneous piece `𝒜 m` by `χ(m)`. -/
def gradedTorusAut {R M : Type*} {S : Type u} [CommRing R] [AddCommGroup M] [DecidableEq M]
    [CommRing S] [Algebra R S] (𝒜 : M → Submodule R S) [GradedAlgebra 𝒜]
    (χ : Multiplicative M →* Rˣ) : S ≃ₐ[R] S :=
  AlgEquiv.ofAlgHom (gradedTorusAlgHom 𝒜 χ) (gradedTorusAlgHom 𝒜 χ⁻¹)
    (AlgHom.ext (gradedTorusLinearMap_comp_inv 𝒜 χ))
    (AlgHom.ext fun x ↦ by
      change gradedTorusLinearMap 𝒜 χ⁻¹ (gradedTorusLinearMap 𝒜 χ x) = x
      have hinv : χ⁻¹⁻¹ = χ := by ext a; simp
      rw [← hinv]; exact gradedTorusLinearMap_comp_inv 𝒜 χ⁻¹ x)

/-- On a homogeneous element `x ∈ 𝒜 m`, `gradedTorusAut 𝒜 χ` acts by `(χ (ofAdd m) : R) • x`. -/
theorem gradedTorusAut_apply_of_mem {R M : Type*} {S : Type u} [CommRing R] [AddCommGroup M]
    [DecidableEq M] [CommRing S] [Algebra R S] (𝒜 : M → Submodule R S) [GradedAlgebra 𝒜]
    (χ : Multiplicative M →* Rˣ) {m : M} {x : S} (hx : x ∈ 𝒜 m) :
    gradedTorusAut 𝒜 χ x = (χ (Multiplicative.ofAdd m) : R) • x :=
  gradedTorusLinearMap_of_mem 𝒜 χ hx

/-- `gradedTorusAut 𝒜 1` is `AlgEquiv.refl`. -/
@[simp] theorem gradedTorusAut_one {R M : Type*} {S : Type u} [CommRing R] [AddCommGroup M]
    [DecidableEq M] [CommRing S] [Algebra R S] (𝒜 : M → Submodule R S) [GradedAlgebra 𝒜] :
    gradedTorusAut 𝒜 1 = AlgEquiv.refl := by
  ext x; induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous y => simp [gradedTorusAut_apply_of_mem 𝒜 1 y.2]
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- Group law for `gradedTorusAut 𝒜`: `χ₁ * χ₂` acts as `(gradedTorusAut 𝒜 χ₁).trans ...`. -/
theorem gradedTorusAut_mul {R M : Type*} {S : Type u} [CommRing R] [AddCommGroup M]
    [DecidableEq M] [CommRing S] [Algebra R S] (𝒜 : M → Submodule R S) [GradedAlgebra 𝒜]
    (χ₁ χ₂ : Multiplicative M →* Rˣ) :
    gradedTorusAut 𝒜 (χ₁ * χ₂) = (gradedTorusAut 𝒜 χ₁).trans (gradedTorusAut 𝒜 χ₂) := by
  ext x; induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous y => simp only [AlgEquiv.trans_apply, gradedTorusAut_apply_of_mem 𝒜 _ y.2,
      map_smul, MonoidHom.mul_apply, Units.val_mul, smul_smul]
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- Every `𝒜`-homogeneous ideal `I : Ideal S` is invariant under `gradedTorusAut 𝒜 χ`. -/
theorem map_gradedTorusAut_of_isHomogeneous {R M : Type*} {S : Type u} [CommRing R]
    [AddCommGroup M] [DecidableEq M] [CommRing S] [Algebra R S] (𝒜 : M → Submodule R S)
    [GradedAlgebra 𝒜] {I : _root_.Ideal S} (hI : I.IsHomogeneous 𝒜)
    (χ : Multiplicative M →* Rˣ) : I.map (gradedTorusAut 𝒜 χ).toRingHom = I := by
  classical
  have hle : ∀ ψ : Multiplicative M →* Rˣ, I.map (gradedTorusAut 𝒜 ψ).toRingHom ≤ I := by
    intro ψ; rw [_root_.Ideal.map_le_iff_le_comap]; intro x hx
    rw [_root_.Ideal.mem_comap, ← DirectSum.sum_support_decompose 𝒜 x, map_sum]
    refine _root_.Ideal.sum_mem I fun m _ ↦ ?_
    change gradedTorusAut 𝒜 ψ (DirectSum.decompose 𝒜 x m : S) ∈ I
    rw [gradedTorusAut_apply_of_mem 𝒜 ψ (DirectSum.decompose 𝒜 x m).2, _root_.Algebra.smul_def]
    exact I.mul_mem_left _ (hI m hx)
  refine le_antisymm (hle χ) fun x hx ↦ ?_
  have hx' := _root_.Ideal.mem_comap.mp (_root_.Ideal.map_le_iff_le_comap.mp (hle χ⁻¹) hx)
  have hinv : gradedTorusAut 𝒜 χ (gradedTorusAut 𝒜 χ⁻¹ x) = x := by
    change ((gradedTorusAut 𝒜 χ⁻¹).trans (gradedTorusAut 𝒜 χ)) x = x
    rw [← gradedTorusAut_mul, show χ⁻¹ * χ = 1 from by ext a; simp, gradedTorusAut_one]; rfl
  exact hinv ▸ _root_.Ideal.mem_map_of_mem (gradedTorusAut 𝒜 χ).toRingHom hx'

/-- `torusFixedIdeal 𝒜` (`TorusBialynickiBirula`) is `𝒜`-homogeneous. -/
theorem isHomogeneous_torusFixedIdeal {R M : Type*} {S : Type u} [CommRing R] [AddCommGroup M]
    [DecidableEq M] [CommRing S] [Algebra R S] (𝒜 : M → Submodule R S) [GradedAlgebra 𝒜] :
    (torusFixedIdeal 𝒜).IsHomogeneous 𝒜 := by
  rw [torusFixedIdeal_def]; refine _root_.Ideal.homogeneous_span 𝒜 _ fun x hx ↦ ?_
  rcases Set.mem_iUnion₂.mp hx with ⟨m, _, hxm⟩; exact ⟨m, hxm⟩

/-- `bbPlusIdeal 𝒜` (`TorusBialynickiBirula`) is `𝒜`-homogeneous. -/
theorem isHomogeneous_bbPlusIdeal {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (𝒜 : ℤ → Submodule R S) [GradedAlgebra 𝒜] : (bbPlusIdeal 𝒜).IsHomogeneous 𝒜 := by
  rw [bbPlusIdeal_def]; refine _root_.Ideal.homogeneous_span 𝒜 _ fun x hx ↦ ?_
  rcases Set.mem_iUnion₂.mp hx with ⟨m, _, hxm⟩; exact ⟨m, hxm⟩

/-- `bbMinusIdeal 𝒜` (`TorusBialynickiBirula`) is `𝒜`-homogeneous. -/
theorem isHomogeneous_bbMinusIdeal {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (𝒜 : ℤ → Submodule R S) [GradedAlgebra 𝒜] : (bbMinusIdeal 𝒜).IsHomogeneous 𝒜 := by
  rw [bbMinusIdeal_def]; refine _root_.Ideal.homogeneous_span 𝒜 _ fun x hx ↦ ?_
  rcases Set.mem_iUnion₂.mp hx with ⟨m, _, hxm⟩; exact ⟨m, hxm⟩

end GradedTorusHilbertAction

section TorusSchemeAction

universe u

/-- **Induced Split Torus Action on `hilbScheme R S k`** in `Over (Spec (.of R))`. -/
def hilbTorusOverAut {R S : Type u} {M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [DecidableEq M] (𝒜 : M → Submodule R S) [GradedAlgebra 𝒜]
    (k : ℕ) (χ : Multiplicative M →* Rˣ) :
    Over.mk (_root_.Module.Grassmannian.hilbToSpec R S k) ≅
      Over.mk (_root_.Module.Grassmannian.hilbToSpec R S k) :=
  Module.Grassmannian.hilbSchemeOverCongr (gradedTorusAut 𝒜 χ) k

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.hilbTorusOverAut`. -/
theorem hilbTorusOverAut_def {R S : Type u} {M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [DecidableEq M] (𝒜 : M → Submodule R S) [GradedAlgebra 𝒜]
    (k : ℕ) (χ : Multiplicative M →* Rˣ) :
    hilbTorusOverAut 𝒜 k χ = Module.Grassmannian.hilbSchemeOverCongr (gradedTorusAut 𝒜 χ) k := by
  unfold hilbTorusOverAut; rfl

/-- **Induced Split Torus Action on `punctualHilbScheme R S (torusFixedIdeal 𝒜) n`** in
`Over (Spec (.of R))`. -/
def punctualHilbTorusOverAut {R S : Type u} {M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [DecidableEq M] (𝒜 : M → Submodule R S) [GradedAlgebra 𝒜]
    (n : ℕ) (χ : Multiplicative M →* Rˣ) :
    Over.mk (punctualHilbToSpec R S (torusFixedIdeal 𝒜) n) ≅
      Over.mk (punctualHilbToSpec R S (torusFixedIdeal 𝒜) n) :=
  punctualHilbSchemeCongr (gradedTorusAut 𝒜 χ)
    (map_gradedTorusAut_of_isHomogeneous 𝒜 (isHomogeneous_torusFixedIdeal 𝒜) χ) n

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.punctualHilbTorusOverAut`. -/
theorem punctualHilbTorusOverAut_def {R S : Type u} {M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [DecidableEq M] (𝒜 : M → Submodule R S) [GradedAlgebra 𝒜]
    (n : ℕ) (χ : Multiplicative M →* Rˣ) :
    punctualHilbTorusOverAut 𝒜 n χ = punctualHilbSchemeCongr (gradedTorusAut 𝒜 χ)
      (map_gradedTorusAut_of_isHomogeneous 𝒜 (isHomogeneous_torusFixedIdeal 𝒜) χ) n := by
  unfold punctualHilbTorusOverAut; rfl

/-- **Homogeneous Ideals Are Torus-Fixed Points of `hilbScheme R S k`**: if an `R`-point `I` of
`hilbScheme R S k` corresponds to an `𝒜`-homogeneous ideal under
`_root_.Algebra.TensorProduct.lid R S`, then `(hilbSchemeIdealEquiv R S k R I).1` is fixed by
`hilbSchemeCongrHom (gradedTorusAut 𝒜 χ) k` for every character `χ`. -/
theorem hilbSchemeIdealEquiv_fixed_of_isHomogeneous {R S : Type u} {M : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [DecidableEq M] (𝒜 : M → Submodule R S)
    [GradedAlgebra 𝒜] {k : ℕ}
    (I : {I : _root_.Ideal (R ⊗[R] S) //
      Module.Finite R ((R ⊗[R] S) ⧸ I) ∧ Module.Projective R ((R ⊗[R] S) ⧸ I) ∧
        ∀ p : PrimeSpectrum R, Module.rankAtStalk ((R ⊗[R] S) ⧸ I) p = k})
    (hI : (I.1.map (_root_.Algebra.TensorProduct.lid R S).toRingHom).IsHomogeneous 𝒜)
    (χ : Multiplicative M →* Rˣ) :
    (_root_.Module.Grassmannian.hilbSchemeIdealEquiv R S k R I).1 ≫
        Module.Grassmannian.hilbSchemeCongrHom (gradedTorusAut 𝒜 χ) k =
      (_root_.Module.Grassmannian.hilbSchemeIdealEquiv R S k R I).1 := by
  rw [_root_.Module.Grassmannian.hilbSchemeIdealEquiv_apply,
    Module.Grassmannian.schemeHilbIdealLocusHomEquiv_comp_hilbSchemeCongrHom]
  congr 2; apply Subtype.ext; apply _root_.Module.Grassmannian.ext
  rw [_root_.Module.Grassmannian.toSubmodule_mapLinearEquiv,
    _root_.Module.Grassmannian.toSubmodule_hilbIdealLocusEquiv_symm_apply]
  let e : R ⊗[R] S ≃ₐ[R] S := _root_.Algebra.TensorProduct.lid R S
  let J : _root_.Ideal S := I.1.map e.toRingHom; have hJ : J.IsHomogeneous 𝒜 := hI
  have hmemJ : ∀ z : R ⊗[R] S, e z ∈ J ↔ z ∈ I.1 := fun z ↦ by
    rw [_root_.Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ e.injective hwz ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
  have hcomm : ∀ (ψ : Multiplicative M →* Rˣ) (z : R ⊗[R] S),
      e ((gradedTorusAut 𝒜 ψ).toLinearEquiv.baseChange R R S S z) = gradedTorusAut 𝒜 ψ (e z) :=
    fun ψ z ↦ z.inductionOn (fun _ _ ↦ by simp [e]) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
  ext z; rw [Submodule.mem_map]; constructor
  · rintro ⟨w, hw, rfl⟩; rw [Submodule.restrictScalars_mem] at hw ⊢
    change (gradedTorusAut 𝒜 χ).toLinearEquiv.baseChange R R S S w ∈ I.1
    rw [← hmemJ, hcomm χ w, ← map_gradedTorusAut_of_isHomogeneous 𝒜 hJ χ]
    exact _root_.Ideal.mem_map_of_mem (gradedTorusAut 𝒜 χ).toRingHom ((hmemJ w).mpr hw)
  · intro hz; rw [Submodule.restrictScalars_mem] at hz
    have hsymm_eq : (gradedTorusAut 𝒜 χ).toLinearEquiv.symm =
        (gradedTorusAut 𝒜 χ⁻¹).toLinearEquiv := by
      ext s; apply (gradedTorusAut 𝒜 χ).injective
      change gradedTorusAut 𝒜 χ ((gradedTorusAut 𝒜 χ).symm s) =
        ((gradedTorusAut 𝒜 χ⁻¹).trans (gradedTorusAut 𝒜 χ)) s
      rw [AlgEquiv.apply_symm_apply, ← gradedTorusAut_mul, show χ⁻¹ * χ = 1 from by ext a; simp,
        gradedTorusAut_one]; rfl
    refine ⟨(gradedTorusAut 𝒜 χ).toLinearEquiv.symm.baseChange R R S S z, ?_,
      z.inductionOn (fun _ _ ↦ by simp) (fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv])⟩
    rw [Submodule.restrictScalars_mem, hsymm_eq, ← hmemJ, hcomm χ⁻¹ z,
      ← map_gradedTorusAut_of_isHomogeneous 𝒜 hJ χ⁻¹]
    exact _root_.Ideal.mem_map_of_mem (gradedTorusAut 𝒜 χ⁻¹).toRingHom ((hmemJ z).mpr hz)

end TorusSchemeAction

end AlgebraicGeometry

namespace YoungDiagram

open _root_.YoungDiagram

section EllingsrudStrommeWeights

/-- Left Nakajima–Ellingsrud–Strømme tangent weight `-legLength(c) * w₁ + (armLength(c) + 1) * w₂`
at a cell `c` of a planar Young diagram `μ` for torus weights `(w₁, w₂) : ℤ × ℤ` on `𝔸²`. -/
def hilbPlaneWeightLeft (μ : _root_.YoungDiagram) (w₁ w₂ : ℤ) (c : ℕ × ℕ) : ℤ :=
  -(μ.legLength c : ℤ) * w₁ + ((μ.armLength c : ℤ) + 1) * w₂

/-- Definitional unfolding of `PaperLib.YoungDiagram.hilbPlaneWeightLeft`. -/
theorem hilbPlaneWeightLeft_def (μ : _root_.YoungDiagram) (w₁ w₂ : ℤ) (c : ℕ × ℕ) :
    hilbPlaneWeightLeft μ w₁ w₂ c = -(μ.legLength c : ℤ) * w₁ + ((μ.armLength c : ℤ) + 1) * w₂ := by
  unfold hilbPlaneWeightLeft; rfl

/-- Right Nakajima–Ellingsrud–Strømme tangent weight `(legLength(c) + 1) * w₁ - armLength(c) * w₂`
at a cell `c` of a planar Young diagram `μ` for torus weights `(w₁, w₂) : ℤ × ℤ` on `𝔸²`. -/
def hilbPlaneWeightRight (μ : _root_.YoungDiagram) (w₁ w₂ : ℤ) (c : ℕ × ℕ) : ℤ :=
  ((μ.legLength c : ℤ) + 1) * w₁ - (μ.armLength c : ℤ) * w₂

/-- Definitional unfolding of `PaperLib.YoungDiagram.hilbPlaneWeightRight`. -/
theorem hilbPlaneWeightRight_def (μ : _root_.YoungDiagram) (w₁ w₂ : ℤ) (c : ℕ × ℕ) :
    hilbPlaneWeightRight μ w₁ w₂ c = ((μ.legLength c : ℤ) + 1) * w₁ - (μ.armLength c : ℤ) * w₂ := by
  unfold hilbPlaneWeightRight; rfl

/-- Number of positive Nakajima–Ellingsrud–Strømme tangent weights (attracting Białynicki-Birula
`+`-cell dimension on `Hilb^{|μ|}(𝔸²)`) at `μ` for cocharacter weights `(w₁, w₂)`. -/
def hilbPlanePlusCellDim (μ : _root_.YoungDiagram) (w₁ w₂ : ℤ) : ℕ :=
  (μ.cells.filter fun c ↦ 0 < hilbPlaneWeightLeft μ w₁ w₂ c).card +
    (μ.cells.filter fun c ↦ 0 < hilbPlaneWeightRight μ w₁ w₂ c).card

/-- Number of negative Nakajima–Ellingsrud–Strømme tangent weights (repelling / punctual attracting
Białynicki-Birula cell dimension inside `Hilb^{|μ|}(𝔸², 0)`) at `μ` for `(w₁, w₂)`. -/
def hilbPlaneMinusCellDim (μ : _root_.YoungDiagram) (w₁ w₂ : ℤ) : ℕ :=
  (μ.cells.filter fun c ↦ hilbPlaneWeightLeft μ w₁ w₂ c < 0).card +
    (μ.cells.filter fun c ↦ hilbPlaneWeightRight μ w₁ w₂ c < 0).card

/-- **Symplectic Pairing Sum Identity**: at every cell `c`, the paired tangent weights sum to the
symplectic weight `w₁ + w₂`. -/
@[simp, grind =] theorem hilbPlaneWeightLeft_add_right (μ : _root_.YoungDiagram) (w₁ w₂ : ℤ)
    (c : ℕ × ℕ) : hilbPlaneWeightLeft μ w₁ w₂ c + hilbPlaneWeightRight μ w₁ w₂ c = w₁ + w₂ := by
  simp only [hilbPlaneWeightLeft, hilbPlaneWeightRight]; ring

/-- **Transpose Weight Duality**: transposing `μ` and swapping `(w₁, w₂)` and cell coordinates
exchanges `hilbPlaneWeightLeft` and `hilbPlaneWeightRight`. -/
theorem hilbPlaneWeightLeft_transpose (μ : _root_.YoungDiagram) (w₁ w₂ : ℤ) (c : ℕ × ℕ) :
    hilbPlaneWeightLeft μ.transpose w₂ w₁ c.swap = hilbPlaneWeightRight μ w₁ w₂ c := by
  simp only [hilbPlaneWeightLeft, hilbPlaneWeightRight, legLength_def, armLength_def,
    Prod.fst_swap, Prod.snd_swap, rowLen_transpose, colLen_transpose]; ring

private lemma armLength_add_one_le_card (μ : _root_.YoungDiagram) {c : ℕ × ℕ} (hc : c ∈ μ) :
    μ.armLength c + 1 ≤ μ.card := by
  have hhook : μ.hookLength c ≤ μ.card := by
    rw [← card_hook, _root_.YoungDiagram.card]; exact Finset.card_le_card (hook_subset_cells hc)
  rw [hookLength_def] at hhook; omega

/-- For an asymptotic cocharacter `0 < w₂` and `|μ| * w₂ < w₁`, every cell `c ∈ μ` has strictly
positive right tangent weight `0 < hilbPlaneWeightRight μ w₁ w₂ c`. -/
theorem hilbPlaneWeightRight_pos_of_asymptotic (μ : _root_.YoungDiagram) {w₁ w₂ : ℤ}
    (hw₂ : 0 < w₂) (hw₁ : (μ.card : ℤ) * w₂ < w₁) {c : ℕ × ℕ} (hc : c ∈ μ) :
    0 < hilbPlaneWeightRight μ w₁ w₂ c := by
  have harm : (μ.armLength c : ℤ) < μ.card := by have := armLength_add_one_le_card μ hc; omega
  have h1 := mul_lt_mul_of_pos_right harm hw₂
  have h2 : w₁ ≤ ((μ.legLength c : ℤ) + 1) * w₁ := by
    have _hleg : (1 : ℤ) ≤ (μ.legLength c : ℤ) + 1 := by omega
    have hw₁_pos : 0 < w₁ := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hw₂.le) hw₁
    nlinarith
  rw [hilbPlaneWeightRight]; linarith

private lemma hilbPlaneWeightLeft_neg_of_asymptotic (μ : _root_.YoungDiagram) {w₁ w₂ : ℤ}
    (hw₂ : 0 < w₂) (hw₁ : (μ.card : ℤ) * w₂ < w₁) {c : ℕ × ℕ} (hc : c ∈ μ)
    (hleg0 : μ.legLength c ≠ 0) : hilbPlaneWeightLeft μ w₁ w₂ c < 0 := by
  have hleg : (1 : ℤ) ≤ μ.legLength c := by omega
  have harm : (μ.armLength c : ℤ) + 1 ≤ μ.card := by exact_mod_cast armLength_add_one_le_card μ hc
  have hmul1 := mul_le_mul_of_nonneg_right harm hw₂.le
  have hmul2 : w₁ ≤ (μ.legLength c : ℤ) * w₁ :=
    le_mul_of_one_le_left (lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hw₂.le) hw₁).le hleg
  rw [hilbPlaneWeightLeft]; linarith

/-- For `0 < w₂` and `|μ| * w₂ < w₁`, a cell `c ∈ μ` has `0 < hilbPlaneWeightLeft μ w₁ w₂ c` if
and only if `legLength μ c = 0` (i.e., `c` is the bottom cell of its column). -/
theorem hilbPlaneWeightLeft_pos_iff_legLength_eq_zero (μ : _root_.YoungDiagram) {w₁ w₂ : ℤ}
    (hw₂ : 0 < w₂) (hw₁ : (μ.card : ℤ) * w₂ < w₁) {c : ℕ × ℕ} (hc : c ∈ μ) :
    0 < hilbPlaneWeightLeft μ w₁ w₂ c ↔ μ.legLength c = 0 :=
  ⟨fun hpos ↦ by_contra fun hne ↦ absurd hpos
    (not_lt_of_gt (hilbPlaneWeightLeft_neg_of_asymptotic μ hw₂ hw₁ hc hne)),
   fun h0 ↦ by rw [hilbPlaneWeightLeft, h0]; simp only [Nat.cast_zero, neg_zero, zero_mul,
     zero_add]; exact mul_pos (by omega) hw₂⟩

/-- For `0 < w₂` and `|μ| * w₂ < w₁`, `hilbPlaneWeightLeft μ w₁ w₂ c ≠ 0` at every cell `c ∈ μ`,
confirming isolated torus fixed points. -/
theorem hilbPlaneWeightLeft_ne_zero_of_asymptotic (μ : _root_.YoungDiagram) {w₁ w₂ : ℤ}
    (hw₂ : 0 < w₂) (hw₁ : (μ.card : ℤ) * w₂ < w₁) {c : ℕ × ℕ} (hc : c ∈ μ) :
    hilbPlaneWeightLeft μ w₁ w₂ c ≠ 0 := by
  by_cases hleg0 : μ.legLength c = 0
  · exact ((hilbPlaneWeightLeft_pos_iff_legLength_eq_zero μ hw₂ hw₁ hc).mpr hleg0).ne'
  · exact (hilbPlaneWeightLeft_neg_of_asymptotic μ hw₂ hw₁ hc hleg0).ne

private lemma card_cells_legLength_eq_zero (μ : _root_.YoungDiagram) :
    (μ.cells.filter fun c ↦ μ.legLength c = 0).card = μ.rowLen 0 := by
  let f : ℕ → ℕ × ℕ := fun j ↦ (μ.colLen j - 1, j)
  have hbij : μ.cells.filter (fun c ↦ μ.legLength c = 0) =
      (Finset.range (μ.rowLen 0)).image f := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, mem_cells, Finset.mem_image, Finset.mem_range, f,
      Prod.mk.injEq, legLength_def]
    constructor
    · rintro ⟨hij, hleg⟩; have hcol : i < μ.colLen j := mem_iff_lt_colLen.mp hij
      exact ⟨j, mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i) le_rfl hij), by omega, rfl⟩
    · rintro ⟨j', hj', rfl, rfl⟩
      have hpos : 0 < μ.colLen j' := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hj')
      exact ⟨mem_iff_lt_colLen.mpr (by omega), by omega⟩
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_range]

/-- **Ellingsrud–Strømme Ambient Attracting Cell Dimension**: for `0 < w₂` and `|μ| * w₂ < w₁`,
`hilbPlanePlusCellDim μ w₁ w₂ = μ.card + μ.rowLen 0`. -/
theorem hilbPlanePlusCellDim_eq_card_add_rowLen_zero (μ : _root_.YoungDiagram) {w₁ w₂ : ℤ}
    (hw₂ : 0 < w₂) (hw₁ : (μ.card : ℤ) * w₂ < w₁) :
    hilbPlanePlusCellDim μ w₁ w₂ = μ.card + μ.rowLen 0 := by
  rw [hilbPlanePlusCellDim]
  have hright : (μ.cells.filter fun c ↦ 0 < hilbPlaneWeightRight μ w₁ w₂ c) = μ.cells :=
    Finset.filter_true_of_mem fun c hc ↦
      hilbPlaneWeightRight_pos_of_asymptotic μ hw₂ hw₁ ((mem_cells c).mp hc)
  have hleft : (μ.cells.filter fun c ↦ 0 < hilbPlaneWeightLeft μ w₁ w₂ c) =
      μ.cells.filter fun c ↦ μ.legLength c = 0 := Finset.filter_congr fun c hc ↦
    hilbPlaneWeightLeft_pos_iff_legLength_eq_zero μ hw₂ hw₁ ((mem_cells c).mp hc)
  rw [hright, hleft, card_cells_legLength_eq_zero, ← _root_.YoungDiagram.card, add_comm]

/-- **Ellingsrud–Strømme Punctual / Repelling Cell Dimension**: for `0 < w₂` and `|μ| * w₂ < w₁`,
`hilbPlaneMinusCellDim μ w₁ w₂ = μ.card - μ.rowLen 0`. -/
theorem hilbPlaneMinusCellDim_eq_card_sub_rowLen_zero (μ : _root_.YoungDiagram) {w₁ w₂ : ℤ}
    (hw₂ : 0 < w₂) (hw₁ : (μ.card : ℤ) * w₂ < w₁) :
    hilbPlaneMinusCellDim μ w₁ w₂ = μ.card - μ.rowLen 0 := by
  rw [hilbPlaneMinusCellDim]
  have hright : (μ.cells.filter fun c ↦ hilbPlaneWeightRight μ w₁ w₂ c < 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro c hc
    exact not_lt_of_gt (hilbPlaneWeightRight_pos_of_asymptotic μ hw₂ hw₁ ((mem_cells c).mp hc))
  let S := μ.cells.filter fun c ↦ μ.legLength c = 0
  have hleft : (μ.cells.filter fun c ↦ hilbPlaneWeightLeft μ w₁ w₂ c < 0) = μ.cells \ S := by
    ext c; simp only [Finset.mem_filter, Finset.mem_sdiff, S, not_and]
    refine and_congr_right fun hc ↦ ?_
    have hne := hilbPlaneWeightLeft_ne_zero_of_asymptotic μ hw₂ hw₁ ((mem_cells c).mp hc)
    have hpos := hilbPlaneWeightLeft_pos_iff_legLength_eq_zero μ hw₂ hw₁ ((mem_cells c).mp hc)
    exact ⟨fun hlt _ h0 ↦ by linarith [hpos.mpr h0], fun hn0 ↦
      (lt_or_gt_of_ne hne).resolve_right fun hgt ↦ hn0 hc (hpos.mp hgt)⟩
  have hpart := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ μ.cells : S ⊆ μ.cells)
  rw [hright, Finset.card_empty, add_zero, hleft, ← show μ.cells.card = μ.card from rfl,
    ← hpart, card_cells_legLength_eq_zero, Nat.add_sub_cancel]

/-- **Smooth Dimension Duality**: for `0 < w₂` and `|μ| * w₂ < w₁`, the `+`- and `-`-cell
dimensions sum to Fogarty's smooth relative dimension `2 * μ.card`. -/
theorem hilbPlanePlusCellDim_add_minusCellDim (μ : _root_.YoungDiagram) {w₁ w₂ : ℤ}
    (hw₂ : 0 < w₂) (hw₁ : (μ.card : ℤ) * w₂ < w₁) :
    hilbPlanePlusCellDim μ w₁ w₂ + hilbPlaneMinusCellDim μ w₁ w₂ = 2 * μ.card := by
  have hrow_le : μ.rowLen 0 ≤ μ.card := by
    have hsub : (Finset.range (μ.rowLen 0)).map
        ⟨fun j ↦ (0, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ ⊆ μ.cells := by
      intro x hx; rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
      exact (mem_cells (0, j)).mpr (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj))
    simpa [_root_.YoungDiagram.card] using Finset.card_le_card hsub
  rw [hilbPlanePlusCellDim_eq_card_add_rowLen_zero μ hw₂ hw₁,
    hilbPlaneMinusCellDim_eq_card_sub_rowLen_zero μ hw₂ hw₁]; omega

/-- **Briançon Punctual Dimension Bound**: for any nonempty Young diagram (`1 ≤ μ.card`) and
`0 < w₂`, `|μ| * w₂ < w₁`, the punctual cell dimension satisfies
`hilbPlaneMinusCellDim μ w₁ w₂ ≤ μ.card - 1`. -/
theorem hilbPlaneMinusCellDim_le_pred_card (μ : _root_.YoungDiagram) {w₁ w₂ : ℤ}
    (hw₂ : 0 < w₂) (hw₁ : (μ.card : ℤ) * w₂ < w₁) (hμ : 1 ≤ μ.card) :
    hilbPlaneMinusCellDim μ w₁ w₂ ≤ μ.card - 1 := by
  rcases Finset.card_pos.mp (by simpa [_root_.YoungDiagram.card] using hμ) with ⟨⟨i, j⟩, hij⟩
  have hrow_pos : 1 ≤ μ.rowLen 0 := mem_iff_lt_rowLen.mp
    (μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) ((mem_cells _).mp hij))
  rw [hilbPlaneMinusCellDim_eq_card_sub_rowLen_zero μ hw₂ hw₁]; omega

end EllingsrudStrommeWeights
end YoungDiagram

/-! ### 4. Birational VGIT–Białynicki-Birula Wall-Crossing & Toric Subdivision Cox Faithfulness -/

namespace AlgebraicGeometry

section VGITBialynickiBirulaBridge

/-- Every cocharacter weight `(w k : ℚ)` of a projective torus action `w : Fin (n + 1) → ℤ` lies on
a **Kirwan VGIT wall** (`MumfordGIT.IsKirwanWall`) of the ambient weight set. -/
theorem isKirwanWall_cocharacterWeight {n : ℕ} (w : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    IsKirwanWall (LinearMap.mul ℚ ℚ) (Finset.univ.image fun i : Fin (n + 1) ↦ (w i : ℚ))
      (w k : ℚ) := by
  rw [isKirwanWall_def]; refine ⟨{(w k : ℚ)},
    Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k)), ?_⟩
  rw [isVGITStrictlySemistable_def]; refine ⟨?_, ?_⟩
  · rw [isVGITSemistable_iff]
    exact ⟨Finset.singleton_nonempty _, fun l ↦ ⟨(w k : ℚ), Finset.mem_singleton_self _, le_rfl⟩⟩
  · rw [isVGITStable_iff]; rintro ⟨_, h⟩
    obtain ⟨m, hm, hlt⟩ :=
      h 1 one_ne_zero; rw [Finset.mem_singleton.mp hm] at hlt; exact lt_irrefl _ hlt

/-- Half-integer polarizations `(m : ℚ) + 1 / 2` never lie on any Kirwan wall of integer weights
`Ω ⊆ ℤ`. -/
theorem not_isKirwanWall_int_add_half {Ω : Finset ℤ} (m : ℤ) :
    ¬ IsKirwanWall (LinearMap.mul ℚ ℚ) (Ω.image fun z : ℤ ↦ (z : ℚ)) ((m : ℚ) + 1 / 2) := by
  rw [isKirwanWall_def]; rintro ⟨S, hSΩ, hss_ns⟩; rw [isVGITStrictlySemistable_def] at hss_ns
  rcases hss_ns with ⟨hss, hns⟩; apply hns; rw [isVGITSemistable_iff] at hss; rw [isVGITStable_iff]
  refine ⟨hss.1, fun l hl ↦ ?_⟩; rcases lt_trichotomy l 0 with hlt | rfl | hgt
  · obtain ⟨q, hqS, hql⟩ := hss.2 (-1); rcases Finset.mem_image.mp (hSΩ hqS) with ⟨z, _, rfl⟩
    simp only [LinearMap.mul_apply'] at hql
    have hgt_q : (m : ℚ) + 1 / 2 < (z : ℚ) :=
      (lt_or_eq_of_le (by linarith)).resolve_right fun h ↦ by
      have : 2 * m + 1 = 2 * z := by exact_mod_cast (by linarith : (2 * m + 1 : ℚ) = 2 * z)
      omega
    exact ⟨(z : ℚ), hqS, by change (z : ℚ) * l < ((m : ℚ) + 1 / 2) * l; nlinarith⟩
  · exact absurd rfl hl
  · obtain ⟨q, hqS, hql⟩ := hss.2 1; rcases Finset.mem_image.mp (hSΩ hqS) with ⟨z, _, rfl⟩
    simp only [LinearMap.mul_apply'] at hql
    have hlt_q : (z : ℚ) < (m : ℚ) + 1 / 2 :=
      (lt_or_eq_of_le (by linarith)).resolve_right fun h ↦ by
      have : 2 * z = 2 * m + 1 := by exact_mod_cast (by linarith : (2 * z : ℚ) = 2 * m + 1)
      omega
    exact ⟨(z : ℚ), hqS, by change (z : ℚ) * l < ((m : ℚ) + 1 / 2) * l; nlinarith⟩

/-- **Birational VGIT–Białynicki-Birula `+`-Cell Theorem**: for cocharacter weights
`w : Fin (n + 1) → ℤ` and a coordinate support `I ⊆ Fin (n + 1)` containing `k`, `I` is VGIT-stable
at `(w k : ℚ) + 1 / 2` if and only if `I` meets the `k`-th Białynicki-Birula `+`-cell index set
`bbPlusIndexSet w k` (`TorusBialynickiBirula`). -/
theorem isVGITStable_add_half_iff_bbPlusIndexSet_nonempty {n : ℕ} (w : Fin (n + 1) → ℤ)
    {k : Fin (n + 1)} {I : Finset (Fin (n + 1))} (hk : k ∈ I) :
    IsVGITStable (LinearMap.mul ℚ ℚ) ((w k : ℚ) + 1 / 2) (I.image fun i ↦ (w i : ℚ)) ↔
      (I ∩ bbPlusIndexSet w k).Nonempty := by
  rw [isVGITStable_iff]; constructor
  · rintro ⟨_, h⟩; obtain ⟨q, hq, hlt⟩ := h (-1) (by norm_num)
    rcases Finset.mem_image.mp hq with ⟨j, hjI, rfl⟩; simp only [LinearMap.mul_apply'] at hlt
    exact ⟨j, Finset.mem_inter.mpr ⟨hjI, (mem_bbPlusIndexSet_iff w k j).mpr
      (by exact_mod_cast (by linarith : (w k : ℚ) < (w j : ℚ)))⟩⟩
  · rintro ⟨j, hj⟩; rcases Finset.mem_inter.mp hj with ⟨hjI, hjBB⟩
    have hwj : (w k : ℚ) + 1 ≤ (w j : ℚ) := by
      have := (mem_bbPlusIndexSet_iff w k j).mp hjBB; exact_mod_cast (by omega : w k + 1 ≤ w j)
    refine ⟨⟨(w k : ℚ), Finset.mem_image_of_mem _ hk⟩, fun l hl ↦ ?_⟩
    rcases lt_trichotomy l 0 with hlt | rfl | hgt
    · exact ⟨(w j : ℚ), Finset.mem_image_of_mem _ hjI,
        by change (w j : ℚ) * l < ((w k : ℚ) + 1 / 2) * l; nlinarith⟩
    · exact absurd rfl hl
    · exact ⟨(w k : ℚ), Finset.mem_image_of_mem _ hk,
        by change (w k : ℚ) * l < ((w k : ℚ) + 1 / 2) * l; nlinarith⟩

/-- **Birational VGIT–Białynicki-Birula `-`-Cell Theorem**: for cocharacter weights
`w : Fin (n + 1) → ℤ` and a coordinate support `I ⊆ Fin (n + 1)` containing `k`, `I` is VGIT-stable
at `(w k : ℚ) - 1 / 2` if and only if `I` meets the `k`-th Białynicki-Birula `-`-cell index set
`bbMinusIndexSet w k`. -/
theorem isVGITStable_sub_half_iff_bbMinusIndexSet_nonempty {n : ℕ} (w : Fin (n + 1) → ℤ)
    {k : Fin (n + 1)} {I : Finset (Fin (n + 1))} (hk : k ∈ I) :
    IsVGITStable (LinearMap.mul ℚ ℚ) ((w k : ℚ) - 1 / 2) (I.image fun i ↦ (w i : ℚ)) ↔
      (I ∩ bbMinusIndexSet w k).Nonempty := by
  rw [isVGITStable_iff]; constructor
  · rintro ⟨_, h⟩; obtain ⟨q, hq, hlt⟩ := h 1 one_ne_zero
    rcases Finset.mem_image.mp hq with ⟨j, hjI, rfl⟩; simp only [LinearMap.mul_apply'] at hlt
    exact ⟨j, Finset.mem_inter.mpr ⟨hjI, (mem_bbMinusIndexSet_iff w k j).mpr
      (by exact_mod_cast (by linarith : (w j : ℚ) < (w k : ℚ)))⟩⟩
  · rintro ⟨j, hj⟩; rcases Finset.mem_inter.mp hj with ⟨hjI, hjBB⟩
    have hwj : (w j : ℚ) ≤ (w k : ℚ) - 1 := by
      have := (mem_bbMinusIndexSet_iff w k j).mp hjBB; exact_mod_cast (by omega : w j ≤ w k - 1)
    refine ⟨⟨(w k : ℚ), Finset.mem_image_of_mem _ hk⟩, fun l hl ↦ ?_⟩
    rcases lt_trichotomy l 0 with hlt | rfl | hgt
    · exact ⟨(w k : ℚ), Finset.mem_image_of_mem _ hk,
        by change (w k : ℚ) * l < ((w k : ℚ) - 1 / 2) * l; nlinarith⟩
    · exact absurd rfl hl
    · exact ⟨(w j : ℚ), Finset.mem_image_of_mem _ hjI,
        by change (w j : ℚ) * l < ((w k : ℚ) - 1 / 2) * l; nlinarith⟩

end VGITBialynickiBirulaBridge

end AlgebraicGeometry

namespace Toric.Fan

section SubdivisionCoxIdealFaithfulness

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Ψ Φ : Fan i}

/-- **Exceptional-Ray Specialization Retraction on Toric Cox Rings**: for any fan subdivision
`h : Ψ.IsSubdivision Φ` (`ToricTropical`), evaluating each old ray variable
`X (IsSubdivision.rayEmbedding h ρ)` to `X ρ` and each newly introduced exceptional ray variable
`τ ∉ Set.range (IsSubdivision.rayEmbedding h)` to `1` defines a canonical `R`-algebra retraction
`Ψ.CoxRing R →ₐ[R] Φ.CoxRing R` of `IsSubdivision.coxRingAlgHom R h`. -/
def IsSubdivision.coxRingRetractAlgHom (R : Type*) [CommSemiring R] (h : Ψ.IsSubdivision Φ) :
    Ψ.CoxRing R →ₐ[R] Φ.CoxRing R := by
  classical
  exact MvPolynomial.aeval fun τ : Ψ.Ray ↦
    if hmem : τ ∈ Set.range (IsSubdivision.rayEmbedding h) then MvPolynomial.X hmem.choose else 1

/-- `IsSubdivision.coxRingRetractAlgHom R h` sends `X (IsSubdivision.rayEmbedding h ρ)` to
`X ρ`. -/
@[simp, grind =] theorem IsSubdivision.coxRingRetractAlgHom_X_rayEmbedding (R : Type*)
    [CommSemiring R] (h : Ψ.IsSubdivision Φ) (ρ : Φ.Ray) :
    IsSubdivision.coxRingRetractAlgHom R h (MvPolynomial.X (IsSubdivision.rayEmbedding h ρ)) =
      MvPolynomial.X ρ := by
  classical
  change MvPolynomial.aeval _ (MvPolynomial.X (IsSubdivision.rayEmbedding h ρ)) = MvPolynomial.X ρ
  rw [MvPolynomial.aeval_X]
  have hmem : IsSubdivision.rayEmbedding h ρ ∈ Set.range (IsSubdivision.rayEmbedding h) := ⟨ρ, rfl⟩
  simp only [hmem, ↓reduceDIte, (IsSubdivision.rayEmbedding h).injective hmem.choose_spec]

/-- `IsSubdivision.coxRingRetractAlgHom R h` specializes every exceptional ray variable
`τ ∉ Set.range (IsSubdivision.rayEmbedding h)` to `1`. -/
@[simp] theorem IsSubdivision.coxRingRetractAlgHom_X_of_notMem (R : Type*) [CommSemiring R]
    (h : Ψ.IsSubdivision Φ) {τ : Ψ.Ray} (hτ : τ ∉ Set.range (IsSubdivision.rayEmbedding h)) :
    IsSubdivision.coxRingRetractAlgHom R h (MvPolynomial.X τ) = 1 := by
  classical
  change MvPolynomial.aeval _ (MvPolynomial.X τ) = 1
  rw [MvPolynomial.aeval_X, dite_eq_right_iff.mpr fun hmem ↦ absurd hmem hτ]

/-- `IsSubdivision.coxRingRetractAlgHom R h` is a left inverse to
`IsSubdivision.coxRingAlgHom R h`. -/
@[simp, grind =] theorem IsSubdivision.coxRingRetractAlgHom_comp_coxRingAlgHom (R : Type*)
    [CommSemiring R] (h : Ψ.IsSubdivision Φ) :
    (IsSubdivision.coxRingRetractAlgHom R h).comp (IsSubdivision.coxRingAlgHom R h) =
      AlgHom.id R (Φ.CoxRing R) := MvPolynomial.algHom_ext fun ρ ↦ by
  rw [AlgHom.comp_apply, IsSubdivision.coxRingAlgHom_X R h ρ, AlgHom.id_apply,
    IsSubdivision.coxRingRetractAlgHom_X_rayEmbedding]

/-- **Extension-Contraction Ideal Faithfulness along Toric Subdivisions**: for every commutative
ring `R`, fan subdivision `h : Ψ.IsSubdivision Φ`, and ideal `I : Ideal (Φ.CoxRing R)`, extending
`I` to `Ψ.CoxRing R` along `IsSubdivision.coxRingAlgHom R h` and contracting back recovers `I`. -/
@[simp, grind =] theorem IsSubdivision.comap_map_coxRingAlgHom {R : Type*} [CommRing R]
    (h : Ψ.IsSubdivision Φ) (I : _root_.Ideal (Φ.CoxRing R)) :
    (I.map (IsSubdivision.coxRingAlgHom R h)).comap (IsSubdivision.coxRingAlgHom R h) = I := by
  refine le_antisymm ?_ _root_.Ideal.le_comap_map
  intro f hf; rw [_root_.Ideal.mem_comap] at hf
  have himg := _root_.Ideal.mem_map_of_mem (IsSubdivision.coxRingRetractAlgHom R h) hf
  have hcomp : (I.map (IsSubdivision.coxRingAlgHom R h)).map
      (IsSubdivision.coxRingRetractAlgHom R h) = I := by
    rw [_root_.Ideal.map_mapₐ, IsSubdivision.coxRingRetractAlgHom_comp_coxRingAlgHom R h,
      _root_.Ideal.map_idₐ]
  have hval : IsSubdivision.coxRingRetractAlgHom R h (IsSubdivision.coxRingAlgHom R h f) = f :=
    AlgHom.congr_fun (IsSubdivision.coxRingRetractAlgHom_comp_coxRingAlgHom R h) f
  rwa [hcomp, hval] at himg

/-- Extending ideals along `IsSubdivision.coxRingAlgHom R h` is injective from
`Ideal (Φ.CoxRing R)` to `Ideal (Ψ.CoxRing R)` (in particular for every
`IsToricResolution Ψ Φ`). -/
theorem IsSubdivision.map_coxRingAlgHom_injective {R : Type*} [CommRing R]
    (h : Ψ.IsSubdivision Φ) : Function.Injective
      (fun I : _root_.Ideal (Φ.CoxRing R) ↦ I.map (IsSubdivision.coxRingAlgHom R h)) :=
  fun I₁ I₂ heq ↦ by
    dsimp only at heq; rw [← IsSubdivision.comap_map_coxRingAlgHom h I₁, heq,
      IsSubdivision.comap_map_coxRingAlgHom h I₂]

end SubdivisionCoxIdealFaithfulness
end Toric.Fan
end PaperLib
