module

public import PaperLib.AlgebraicTopology.Cohomology.Reduced
public import PaperLib.AlgebraicTopology.Sphere.CollapsedBundle
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Disk

/-!
# Singular Cohomology of Collapsed Sphere Bundles and Degree-Shift Theorem

Computes singular cohomology with arbitrary module coefficients `M : ModuleCat.{w} k` over any
commutative ring `k` for fiber-collapsed products `(B × S^{m+1}) / ~_K` over contractible bases
`B` and for Euclidean collapsed sphere bundles `CollapsedSphereBundle d (m + 1) K`.

## Main declarations

- **Cohomology of `S^{m+1} × Y`**: `PaperLib.isIso_singularCohomologyMap_snd_sphere_of_lt`,
  `PaperLib.singularCohomologySphereProdLowEquiv`,
  `PaperLib.singularCohomologySphereProdLowEquiv_apply`,
  `PaperLib.singularCohomologySphereProdLowEquiv_naturality`,
  `PaperLib.singularCohomologySphereProdSlantEquiv_naturality`,
  `PaperLib.singularCohomologySphereProdSlantEquiv_symm_naturality`,
  `PaperLib.singularCohomologySphereProdEquiv`,
  `PaperLib.singularCohomologySphereProdEquiv_symm_naturality`,
  `PaperLib.singularCohomologySphereProdEquiv_naturality`,
  `PaperLib.isZero_singularCohomology_sphere_prod_of_contractible`,
  `PaperLib.singularCohomologySphereProdContractibleZeroEquiv`,
  `PaperLib.singularCohomologySphereProdContractibleTopEquiv`.
- **Disk complement & radial collar**: `PaperLib.contractibleSpace_closedDisk`,
  `PaperLib.contractibleSpace_closedDisk_sdiff`,
  `PaperLib.contractibleSpace_closedDisk_compl_preimage`,
  `PaperLib.closedDisk_sdiff_nonempty_of_isOpen_nbhd`,
  `PaperLib.fullBoundaryStrongDeformationRetract`,
  `PaperLib.fullBoundaryStrongDeformationRetract_zero`,
  `PaperLib.fullBoundaryStrongDeformationRetract_one`,
  `PaperLib.fullBoundaryStrongDeformationRetract_fixed`.
- **Base Mayer–Vietoris & lifted retraction**:
  `PaperLib.isIso_singularCohomologyMap_inter_right_of_contractible`,
  `PaperLib.isIso_reducedSingularCohomologyMap_inter_right_of_contractible`,
  `PaperLib.strongDeformationRetractHomotopyEquiv`, `PaperLib.projRestrictHomotopyEquiv`,
  `PaperLib.isIso_singularCohomologyMap_proj_restrict`,
  `PaperLib.isIso_reducedSingularCohomologyMap_proj_restrict`,
  `PaperLib.collapsedProd_pathConnectedSpace`.
- **Abstract collapsed bundle vanishing & degree shift**:
  `PaperLib.isZero_reducedSingularCohomology_collapsedProd_zero`,
  `PaperLib.isZero_singularCohomology_collapsedProd_of_lt`,
  `PaperLib.isZero_singularCohomology_collapsedProd_topFiber`,
  `PaperLib.isZero_reducedSingularCohomology_collapsedProd_of_le`,
  `PaperLib.collapsedProdCohomologyShiftIso`, `PaperLib.collapsedProdCohomologyShiftEquiv`.
- **Euclidean `CollapsedSphereBundle`**:
  `PaperLib.collapsedSphereBundleHomeoTopCatSphere`,
  `PaperLib.isZero_reducedSingularCohomology_collapsedSphereBundle_of_le`,
  `PaperLib.collapsedSphereBundleCohomologyShiftIso`,
  `PaperLib.collapsedSphereBundleCohomologyShiftEquiv`.
- **Component formula, full-boundary collapse & sharpness**:
  `PaperLib.reducedSingularCohomologyZeroFinEquiv`,
  `PaperLib.collapsedSphereBundleCohomologyShiftFinEquiv`,
  `PaperLib.collapsedSphereBundleFullCohomologyShiftEquiv`,
  `PaperLib.collapsedSphereBundleEmptyTopCohomologyEquiv`,
  `PaperLib.not_isZero_singularCohomology_collapsedSphereBundle_empty_top`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicTopology
open Metric Set Topology unitInterval TauCeti

attribute [local instance high] ModuleCat.instLinear

universe w v u

namespace PaperLib

/-! ### Helper algebraic lemmas -/

private lemma isIso_of_isIso_neg {C : Type*} [Category C] [Preadditive C] {X Y : C}
    {f : X ⟶ Y} [IsIso (-f)] : IsIso f :=
  ⟨-inv (-f), by rw [Preadditive.comp_neg, ← Preadditive.neg_comp, IsIso.hom_inv_id],
    by rw [Preadditive.neg_comp, ← Preadditive.comp_neg, IsIso.inv_hom_id]⟩

private lemma isIso_neg_of_isIso {C : Type*} [Category C] [Preadditive C] {X Y : C}
    {f : X ⟶ Y} [IsIso f] : IsIso (-f) :=
  ⟨-inv f, by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, IsIso.hom_inv_id],
    by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, IsIso.inv_hom_id]⟩

private def cohomologyDegIso {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    {R : C} {k : Type*} [Ring k] [Linear k C] {M : C} {X : TopCat.{w}} {a b : ℕ} (h : a = b) :
    X.singularCohomology R k M a ≅ X.singularCohomology R k M b :=
  eqToIso (congrArg (X.singularCohomology R k M) h)

private def isoOfSameKer {k : Type*} [Ring k] {A B C : ModuleCat.{v} k}
    (f : A ⟶ B) (g : A ⟶ C) [Epi f] [Epi g] (hker : ∀ x : A, f x = 0 ↔ g x = 0) : B ≅ C :=
  let hf := (ModuleCat.epi_iff_surjective f).1 inferInstance
  let hg := (ModuleCat.epi_iff_surjective g).1 inferInstance
  ((LinearMap.quotKerEquivOfSurjective f.hom hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ (by ext x; exact hker x)).trans
      (LinearMap.quotKerEquivOfSurjective g.hom hg))).toModuleIso

private def sphereBasepoint (m : ℕ) : TopCat.sphere.{w} (m + 1) :=
  ULift.up (TauCeti.unitSphereBasepoint (m + 1))

private lemma isZero_of_mv_epi_mono {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) {X : TopCat.{w}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (hepi : Epi (TopCat.singularCohomologyMayerVietorisFromBiprod (X := X) R k M U V n))
    (hmono : Mono (TopCat.singularCohomologyMayerVietorisFromBiprod (X := X) R k M U V (n + 1))) :
    IsZero (X.singularCohomology R k M (n + 1)) := by
  have hδ : TopCat.singularCohomologyMayerVietorisδ R k M hU hV hUV n (n + 1) rfl = 0 := by
    rw [← cancel_epi (TopCat.singularCohomologyMayerVietorisFromBiprod (X := X) R k M U V n),
      TopCat.singularCohomologyMayerVietorisFromBiprod_δ R k M hU hV hUV n (n + 1) rfl, comp_zero]
  have : Mono (TopCat.singularCohomologyMayerVietorisToBiprod (X := X) R k M U V (n + 1)) :=
    (TopCat.singularCohomologyMayerVietoris_exact₁ R k M hU hV hUV n (n + 1) rfl).mono_g hδ
  have h0 : TopCat.singularCohomologyMayerVietorisToBiprod (X := X) R k M U V (n + 1) = 0 := by
    rw [← cancel_mono (TopCat.singularCohomologyMayerVietorisFromBiprod (X := X) R k M U V (n + 1)),
      TopCat.singularCohomologyMayerVietorisToBiprod_fromBiprod, zero_comp]
  exact (IsZero.iff_id_eq_zero _).2 <|
    (cancel_mono (TopCat.singularCohomologyMayerVietorisToBiprod (X := X) R k M U V (n + 1))).1
      (by rw [Category.id_comp, h0, zero_comp])

/-! ### 1. Cohomology of `S^{m+1} × Y`: low-degree isomorphism and natural Künneth splitting -/

section SphereProdCohomology

variable {k : Type w} [CommRing k] (M : ModuleCat.{w} k)

/-- In degrees `n < m + 1`, pullback along `pr₂ : S^{m+1} × Y ⟶ Y` is an isomorphism on singular
cohomology with arbitrary `k`-module coefficients `M`. -/
public theorem isIso_singularCohomologyMap_snd_sphere_of_lt (Y : TopCat.{w}) {m n : ℕ}
    (hn : n < m + 1) :
    IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
      (CartesianMonoidalCategory.snd (TopCat.sphere.{w} (m + 1)) Y) n) := by
  have : PathConnectedSpace (TopCat.sphere.{w} (m + 1)) :=
    TauCeti.TopCat.pathConnectedSpace_diskBoundary (by omega)
  let x₀ : TopCat.sphere.{w} (m + 1) := sphereBasepoint m
  refine ⟨ModuleCat.ofHom (TopCat.singularSlant k M (TopCat.sphere.{w} (m + 1)) Y
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom 0 n n (zero_add n)
      (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x₀ (1 : k))),
    ModuleCat.hom_ext (LinearMap.ext fun b ↦
      TopCat.singularSlant_singularHomology₀Section_singularCohomologyMap_snd M _ Y x₀ n b),
    ModuleCat.hom_ext (LinearMap.ext fun φ ↦
      TopCat.singularCohomologyMap_snd_singularSlant_of_forall_ne_zero _ Y x₀ φ
        fun p q h x hp ↦ ?_)⟩
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have hsub := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne
      (𝟙_ (ModuleCat.{w} k)) (n := m + 1) (q := p') (by omega))
  rw [hsub.elim x 0, map_zero, LinearMap.zero_apply]

/-- **Low-degree cohomology of `S^{m+1} × Y`**: for `n < m + 1`, pullback along `pr₂` gives a
`k`-linear equivalence `Hⁿ(Y; M) ≃ₗ[k] Hⁿ(S^{m+1} × Y; M)`. -/
public def singularCohomologySphereProdLowEquiv (Y : TopCat.{w}) {m n : ℕ} (hn : n < m + 1) :
    Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n ≃ₗ[k]
      (TopCat.sphere.{w} (m + 1) ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n :=
  (@asIso _ _ _ _ _ (isIso_singularCohomologyMap_snd_sphere_of_lt M Y hn)).toLinearEquiv

/-- Explicit evaluation of `singularCohomologySphereProdLowEquiv` as pullback along `pr₂`. -/
@[simp]
public lemma singularCohomologySphereProdLowEquiv_apply (Y : TopCat.{w}) {m n : ℕ}
    (hn : n < m + 1) (b : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    singularCohomologySphereProdLowEquiv M Y hn b =
      TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.sphere.{w} (m + 1)) Y)
        n b := by
  simp [singularCohomologySphereProdLowEquiv]

/-- **Naturality of `singularCohomologySphereProdLowEquiv`** under continuous maps `g : Y₁ ⟶ Y₂`. -/
public lemma singularCohomologySphereProdLowEquiv_naturality {Y₁ Y₂ : TopCat.{w}} (g : Y₁ ⟶ Y₂)
    {m n : ℕ} (hn : n < m + 1) (b : Y₂.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    TopCat.singularCohomologyMap (𝟙 (TopCat.sphere.{w} (m + 1)) ⊗ₘ g) n
        (singularCohomologySphereProdLowEquiv M Y₂ hn b) =
      singularCohomologySphereProdLowEquiv M Y₁ hn (TopCat.singularCohomologyMap g n b) := by
  simp only [singularCohomologySphereProdLowEquiv_apply]
  have hcomm : (𝟙 (TopCat.sphere.{w} (m + 1)) ⊗ₘ g) ≫
      CartesianMonoidalCategory.snd (TopCat.sphere.{w} (m + 1)) Y₂ =
      CartesianMonoidalCategory.snd (TopCat.sphere.{w} (m + 1)) Y₁ ≫ g := by ext ⟨_, _⟩; rfl
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hcomm,
    TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]

/-- **Naturality of `TopCat.singularCohomologySphereProdSlantEquiv`** in `Y`. -/
public lemma singularCohomologySphereProdSlantEquiv_naturality {Y₁ Y₂ : TopCat.{w}} (g : Y₁ ⟶ Y₂)
    {d : ℕ} (x₀ : TopCat.sphere.{w} (d + 1)) (n : ℕ)
    (φ : (TopCat.sphere.{w} (d + 1) ⊗ Y₂).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M
      (n + (d + 1))) :
    TopCat.singularCohomologySphereProdSlantEquiv M Y₁ x₀ n
        (TopCat.singularCohomologyMap (𝟙 (TopCat.sphere.{w} (d + 1)) ⊗ₘ g) (n + (d + 1)) φ) =
      (TopCat.singularCohomologyMap g (n + (d + 1))
          (TopCat.singularCohomologySphereProdSlantEquiv M Y₂ x₀ n φ).1,
        TopCat.singularCohomologyMap g n
          (TopCat.singularCohomologySphereProdSlantEquiv M Y₂ x₀ n φ).2) := by
  refine Prod.ext ?_ ?_ <;>
    simp only [TopCat.singularCohomologySphereProdSlantEquiv_apply, TopCat.singularSlant_naturality,
      CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_coe, id_eq]

/-- **Naturality of `(TopCat.singularCohomologySphereProdSlantEquiv).symm`** in `Y`. -/
public lemma singularCohomologySphereProdSlantEquiv_symm_naturality {Y₁ Y₂ : TopCat.{w}}
    (g : Y₁ ⟶ Y₂) {d : ℕ} (x₀ : TopCat.sphere.{w} (d + 1)) (n : ℕ)
    (b : Y₂.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (n + (d + 1)))
    (c : Y₂.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    TopCat.singularCohomologyMap (𝟙 (TopCat.sphere.{w} (d + 1)) ⊗ₘ g) (n + (d + 1))
        ((TopCat.singularCohomologySphereProdSlantEquiv M Y₂ x₀ n).symm (b, c)) =
      (TopCat.singularCohomologySphereProdSlantEquiv M Y₁ x₀ n).symm
        (TopCat.singularCohomologyMap g (n + (d + 1)) b,
          TopCat.singularCohomologyMap g n c) := by
  apply (TopCat.singularCohomologySphereProdSlantEquiv M Y₁ x₀ n).injective
  rw [singularCohomologySphereProdSlantEquiv_naturality, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- **High-degree cohomology splitting of `S^{m+1} × Y`** with arbitrary `k`-module coefficients
`M`: for `m + 1 + q = n`, `Hⁿ(Y; M) × H^q(Y; M) ≃ₗ[k] Hⁿ(S^{m+1} × Y; M)`. -/
public def singularCohomologySphereProdEquiv (Y : TopCat.{w}) (m q n : ℕ) (h : m + 1 + q = n) :
    (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n ×
        Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M q) ≃ₗ[k]
      (TopCat.sphere.{w} (m + 1) ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n :=
  have h' : q + (m + 1) = n := by omega
  ((cohomologyDegIso h'.symm).toLinearEquiv.prodCongr (LinearEquiv.refl k _)).trans
    ((TopCat.singularCohomologySphereProdSlantEquiv M Y (sphereBasepoint m) q).symm.trans
      (cohomologyDegIso h').toLinearEquiv)

/-- **Naturality of `(singularCohomologySphereProdEquiv).symm`** in `Y` with arbitrary `k`-module
coefficients `M`. -/
public lemma singularCohomologySphereProdEquiv_symm_naturality {Y₁ Y₂ : TopCat.{w}} (g : Y₁ ⟶ Y₂)
    {m q n : ℕ} (h : m + 1 + q = n)
    (φ : (TopCat.sphere.{w} (m + 1) ⊗ Y₂).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    (singularCohomologySphereProdEquiv M Y₁ m q n h).symm
        (TopCat.singularCohomologyMap (𝟙 (TopCat.sphere.{w} (m + 1)) ⊗ₘ g) n φ) =
      (TopCat.singularCohomologyMap g n
          ((singularCohomologySphereProdEquiv M Y₂ m q n h).symm φ).1,
        TopCat.singularCohomologyMap g q
          ((singularCohomologySphereProdEquiv M Y₂ m q n h).symm φ).2) := by
  obtain rfl : n = q + (m + 1) := by omega
  simpa [singularCohomologySphereProdEquiv, cohomologyDegIso] using
    singularCohomologySphereProdSlantEquiv_naturality M g (sphereBasepoint m) q φ

/-- **Naturality of `singularCohomologySphereProdEquiv`** in `Y` with arbitrary `k`-module
coefficients `M`. -/
public lemma singularCohomologySphereProdEquiv_naturality {Y₁ Y₂ : TopCat.{w}} (g : Y₁ ⟶ Y₂)
    {m q n : ℕ} (h : m + 1 + q = n)
    (b : Y₂.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n)
    (c : Y₂.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M q) :
    TopCat.singularCohomologyMap (𝟙 (TopCat.sphere.{w} (m + 1)) ⊗ₘ g) n
        (singularCohomologySphereProdEquiv M Y₂ m q n h (b, c)) =
      singularCohomologySphereProdEquiv M Y₁ m q n h
        (TopCat.singularCohomologyMap g n b, TopCat.singularCohomologyMap g q c) := by
  apply (singularCohomologySphereProdEquiv M Y₁ m q n h).symm.injective
  rw [singularCohomologySphereProdEquiv_symm_naturality, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- For contractible `Y`, `Hⁿ(S^{m+1} × Y; M) = 0` for all `n ≠ 0` and `n ≠ m + 1`. -/
public theorem isZero_singularCohomology_sphere_prod_of_contractible (Y : TopCat.{w})
    [ContractibleSpace Y] {m n : ℕ} (hn0 : n ≠ 0) (hnm : n ≠ m + 1) :
    IsZero ((TopCat.sphere.{w} (m + 1) ⊗ Y).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k M n) := by
  by_cases hlt : n < m + 1
  · exact (TauCeti.isZero_singularCohomology_of_contractibleSpace _ k M Y hn0).of_iso
      (singularCohomologySphereProdLowEquiv M Y hlt).toModuleIso.symm
  · obtain ⟨q, rfl⟩ : ∃ q, n = (q + 1) + (m + 1) := ⟨n - (m + 2), by omega⟩
    have := ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_of_contractibleSpace (𝟙_ (ModuleCat.{w} k)) k M Y
        (n := (q + 1) + (m + 1)) (by omega))
    have := ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_of_contractibleSpace (𝟙_ (ModuleCat.{w} k)) k M Y
        (Nat.succ_ne_zero q))
    have := (TopCat.singularCohomologySphereProdSlantEquiv M Y (d := m)
      (sphereBasepoint m) (q + 1)).toEquiv.subsingleton_congr.mpr inferInstance
    exact ModuleCat.isZero_of_subsingleton _

/-- For contractible `Y`, `H⁰(S^{m+1} × Y; M) ≃ₗ[k] M`. -/
public def singularCohomologySphereProdContractibleZeroEquiv (Y : TopCat.{w})
    [ContractibleSpace Y] (m : ℕ) :
    (TopCat.sphere.{w} (m + 1) ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M 0 ≃ₗ[k] M :=
  (singularCohomologySphereProdLowEquiv M Y (m := m) (n := 0) (by omega)).symm.trans
    ((asIso (Y.singularCohomology₀η (𝟙_ (ModuleCat.{w} k)) k M)).symm.toLinearEquiv.trans
      (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k M)))

/-- For contractible `Y`, `H^{m+1}(S^{m+1} × Y; M) ≃ₗ[k] M`. -/
public def singularCohomologySphereProdContractibleTopEquiv (Y : TopCat.{w})
    [ContractibleSpace Y] (m : ℕ) :
    (TopCat.sphere.{w} (m + 1) ⊗ Y).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k M (m + 1) ≃ₗ[k] M :=
  have hsub := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularCohomology_of_contractibleSpace (𝟙_ (ModuleCat.{w} k)) k M Y
      (n := 0 + (m + 1)) (by omega))
  let eProd : (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (0 + (m + 1)) ×
      Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M 0) ≃ₗ[k]
        Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M 0 :=
    { toFun := Prod.snd, map_add' _ _ := rfl, map_smul' _ _ := rfl, invFun y := (0, y),
      left_inv p := Prod.ext (hsub.elim 0 p.1) rfl, right_inv _ := rfl }
  (cohomologyDegIso (X := TopCat.sphere.{w} (m + 1) ⊗ Y)
    (zero_add (m + 1)).symm).toLinearEquiv.trans
    ((TopCat.singularCohomologySphereProdSlantEquiv M Y (d := m) (sphereBasepoint m) 0).trans
      (eProd.trans ((asIso (Y.singularCohomology₀η (𝟙_ (ModuleCat.{w} k)) k M)).symm.toLinearEquiv
        |>.trans (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k M)))))

end SphereProdCohomology

/-! ### 2. Star-shaped contractibility of `closedDisk d \ K` and radial collar retraction -/

section DiskContractibility

/-- The closed Euclidean unit disk `D^d` is contractible for every `d : ℕ`. -/
public theorem contractibleSpace_closedDisk (d : ℕ) : ContractibleSpace ↥(closedDisk d) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩

/-- For any subset `K ⊆ unitSphere d` of the boundary `∂D^d`, `closedDisk d \ K` is star-shaped
at `0`, hence contractible. -/
public theorem contractibleSpace_closedDisk_sdiff {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : K ⊆ unitSphere d) : ContractibleSpace ↥(closedDisk d \ K) := by
  refine (contractible_iff_id_nullhomotopic _).2 ?_
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ closedDisk d \ K :=
    ⟨mem_closedBall_self zero_le_one, fun h ↦ by
      have hn := mem_sphere_zero_iff_norm.1 (hK h); simp at hn⟩
  have hmem : ∀ p : I × ↥(closedDisk d \ K),
      (1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin d)) ∈ closedDisk d \ K := by
    rintro ⟨t, ⟨x, hxD, hxK⟩⟩
    have hxnorm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hxD
    have ht0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    have ht1 : 1 - (t : ℝ) ≤ 1 := sub_le_self 1 t.2.1
    refine ⟨mem_closedBall_zero_iff.2 (by
        rw [norm_smul, Real.norm_of_nonneg ht0]; nlinarith [norm_nonneg x]),
      fun hIn ↦ ?_⟩
    have hn1 : (1 - (t : ℝ)) * ‖x‖ = 1 := by
      have := mem_sphere_zero_iff_norm.1 (hK hIn); rwa [norm_smul, Real.norm_of_nonneg ht0] at this
    exact hxK (by simpa [show (t : ℝ) = 0 by nlinarith [norm_nonneg x]] using hIn)
  exact ⟨⟨0, h0⟩, ⟨{
    toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin d)), hmem p⟩
    continuous_toFun := ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk hmem
    map_zero_left := fun _ ↦ Subtype.ext (by simp)
    map_one_left := fun _ ↦ Subtype.ext (by simp) }⟩⟩

/-- Subspace form inside `closedDisk d`: `(Subtype.val ⁻¹' K)ᶜ` is contractible whenever
`K ⊆ unitSphere d`. -/
public theorem contractibleSpace_closedDisk_compl_preimage {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ⊆ unitSphere d) :
    ContractibleSpace ↥((Subtype.val ⁻¹' K : Set (closedDisk d))ᶜ) := by
  let _ := contractibleSpace_closedDisk_sdiff hK
  let e : ↥(closedDisk d \ K) ≃ₜ ↥((Subtype.val ⁻¹' K : Set (closedDisk d))ᶜ) :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact e.symm.contractibleSpace

/-- For any nonempty `K ⊆ unitSphere d`, every open neighborhood `V ⊆ closedDisk d` of `K` meets
`closedDisk d \ K` along a radial segment `t ↦ t • x`. -/
public theorem closedDisk_sdiff_nonempty_of_isOpen_nbhd {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ⊆ unitSphere d) (hKne : K.Nonempty)
    {V : Set (closedDisk d)} (hV : IsOpen V)
    (hKV : (Subtype.val ⁻¹' K : Set (closedDisk d)) ⊆ V) :
    ((Subtype.val ⁻¹' K : Set (closedDisk d))ᶜ ∩ V).Nonempty := by
  obtain ⟨x, hxK⟩ := hKne
  have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 (hK hxK)
  let γ : ℝ → closedDisk d := fun t ↦
    ⟨(min 1 (max 0 t)) • x, mem_closedBall_zero_iff.2 <| by
      rw [norm_smul, Real.norm_of_nonneg (le_min zero_le_one (le_max_left 0 t)), hxnorm, mul_one]
      exact min_le_left _ _⟩
  have hγ : Continuous γ :=
    ((continuous_const.min (continuous_const.max continuous_id)).smul continuous_const).subtype_mk _
  have h1mem : (1 : ℝ) ∈ γ ⁻¹' V := by
    change γ 1 ∈ V
    rw [show γ 1 = ⟨x, mem_closedBall_zero_iff.2 hxnorm.le⟩ from Subtype.ext (by simp [γ])]
    exact hKV hxK
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.1 (hV.preimage hγ) 1 h1mem
  let t : ℝ := max 0 (1 - ε / 2)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t < 1 := max_lt zero_lt_one (by linarith)
  refine ⟨γ t, fun hmem ↦ ?_, hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith [le_max_right (0 : ℝ) (1 - ε / 2)])⟩
  have hnt : ‖(γ t : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.1 (hK hmem)
  have : ‖(γ t : EuclideanSpace ℝ (Fin d))‖ = t := by
    change ‖(min 1 (max 0 t)) • x‖ = t
    rw [max_eq_right ht0, min_eq_right ht1.le, norm_smul, Real.norm_of_nonneg ht0, hxnorm, mul_one]
  linarith

/-- Explicit radial strong deformation retraction of `D^d \ {0}` onto `S^{d-1} ⊆ D^d`. -/
public def fullBoundaryStrongDeformationRetract (d : ℕ) :
    C(I × ↥({x : closedDisk d | (x : EuclideanSpace ℝ (Fin d)) ≠ 0}),
      ↥({x : closedDisk d | (x : EuclideanSpace ℝ (Fin d)) ≠ 0})) :=
  let V : Set (closedDisk d) := {x : closedDisk d | (x : EuclideanSpace ℝ (Fin d)) ≠ 0}
  have hmem : ∀ p : I × ↥V,
      ((1 - (p.1 : ℝ)) + (p.1 : ℝ) / ‖(p.2.1 : EuclideanSpace ℝ (Fin d))‖) •
        (p.2.1 : EuclideanSpace ℝ (Fin d)) ∈ closedDisk d := by
    rintro ⟨t, ⟨⟨x, hxD⟩, hx0⟩⟩
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hxle : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hxD
    have hc : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) / ‖x‖ :=
      add_nonneg (sub_nonneg.2 t.2.2) (div_nonneg t.2.1 hxpos.le)
    refine mem_closedBall_zero_iff.2 ?_
    rw [norm_smul, Real.norm_of_nonneg hc, show ((1 - (t : ℝ)) + (t : ℝ) / ‖x‖) * ‖x‖ =
      (1 - (t : ℝ)) * ‖x‖ + (t : ℝ) by field_simp [hxpos.ne']]
    nlinarith [t.2.1, t.2.2]
  have hne : ∀ p : I × ↥V,
      ((1 - (p.1 : ℝ)) + (p.1 : ℝ) / ‖(p.2.1 : EuclideanSpace ℝ (Fin d))‖) •
        (p.2.1 : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    rintro ⟨t, ⟨⟨x, _⟩, hx0⟩⟩
    refine smul_ne_zero (ne_of_gt ?_) hx0
    by_cases ht : (t : ℝ) = 0
    · simp [ht]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 t.2.2)
        (div_pos (lt_of_le_of_ne t.2.1 (Ne.symm ht)) (norm_pos_iff.2 hx0))
  { toFun := fun p ↦ ⟨⟨((1 - (p.1 : ℝ)) + (p.1 : ℝ) / ‖(p.2.1 : EuclideanSpace ℝ (Fin d))‖) •
      (p.2.1 : EuclideanSpace ℝ (Fin d)), hmem p⟩, hne p⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ hmem) hne
      have hx : Continuous (fun p : I × ↥V ↦ (p.2.1 : EuclideanSpace ℝ (Fin d))) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      have ht : Continuous (fun p : I × ↥V ↦ (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub ht).add
        (ht.div hx.norm fun p ↦ norm_ne_zero_iff.2 p.2.2)).smul hx }

/-- At `t = 0`, `fullBoundaryStrongDeformationRetract d` is the identity on `D^d \ {0}`. -/
public lemma fullBoundaryStrongDeformationRetract_zero (d : ℕ)
    (x : ↥({x : closedDisk d | (x : EuclideanSpace ℝ (Fin d)) ≠ 0})) :
    fullBoundaryStrongDeformationRetract d (0, x) = x := by
  apply Subtype.ext; apply Subtype.ext; simp [fullBoundaryStrongDeformationRetract]

/-- At `t = 1`, `fullBoundaryStrongDeformationRetract d` maps `D^d \ {0}` into `S^{d-1} ⊆ D^d`. -/
public lemma fullBoundaryStrongDeformationRetract_one (d : ℕ)
    (x : ↥({x : closedDisk d | (x : EuclideanSpace ℝ (Fin d)) ≠ 0})) :
    (fullBoundaryStrongDeformationRetract d (1, x) : closedDisk d) ∈
      (Subtype.val ⁻¹' unitSphere d : Set (closedDisk d)) := by
  rw [mem_preimage, mem_sphere_zero_iff_norm]
  have hpos : 0 < ‖(x.1 : EuclideanSpace ℝ (Fin d))‖ := norm_pos_iff.2 x.2
  simp only [fullBoundaryStrongDeformationRetract, ContinuousMap.coe_mk, Icc.coe_one, sub_self,
    zero_add, one_div, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- For every `t ∈ I`, `fullBoundaryStrongDeformationRetract d` fixes `S^{d-1} ⊆ D^d` pointwise. -/
public lemma fullBoundaryStrongDeformationRetract_fixed (d : ℕ) (t : I)
    (x : ↥({x : closedDisk d | (x : EuclideanSpace ℝ (Fin d)) ≠ 0}))
    (hx : (x : closedDisk d) ∈ (Subtype.val ⁻¹' unitSphere d : Set (closedDisk d))) :
    fullBoundaryStrongDeformationRetract d (t, x) = x := by
  apply Subtype.ext; apply Subtype.ext
  have hn : ‖(x.1 : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  simp only [fullBoundaryStrongDeformationRetract, ContinuousMap.coe_mk, hn, div_one,
    sub_add_cancel, one_smul]

end DiskContractibility

/-! ### 3. Base Mayer–Vietoris excision and lifted strong deformation retraction -/

section BaseMayerVietoris

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- **Base Mayer–Vietoris isomorphism**: if `B` and `Kᶜ` are contractible, `K` is closed, and `V`
is an open neighborhood of `K`, then restriction `Hⁿ(V; R, M) ⟶ Hⁿ(Kᶜ ∩ V; R, M)` is an
isomorphism for every `n : ℕ` (including `n = 0`). -/
public theorem isIso_singularCohomologyMap_inter_right_of_contractible
    {B : Type w} [TopologicalSpace B] [ContractibleSpace B]
    {K V : Set B} (hK : IsClosed K) (hV : IsOpen V) (hKV : K ⊆ V)
    [ContractibleSpace ↥(Kᶜ)] (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : Kᶜ ∩ V ⊆ V))) n) := by
  have hcov : Kᶜ ∪ V = Set.univ := by
    ext x; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hx : x ∈ K; exacts [.inr (hKV hx), .inl hx]
  have hU : IsOpen (Kᶜ : Set B) := hK.isOpen_compl
  let iA : TopCat.of ↥(Kᶜ ∩ V) ⟶ TopCat.of ↥(Kᶜ) :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)
  let iV : TopCat.of ↥(Kᶜ ∩ V) ⟶ TopCat.of ↥V :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)
  let jA : TopCat.of ↥(Kᶜ) ⟶ TopCat.of B := TopCat.ofHom (ContinuousMap.subtypeVal Kᶜ)
  let jV : TopCat.of ↥V ⟶ TopCat.of B := TopCat.ofHom (ContinuousMap.subtypeVal V)
  cases n with
  | zero =>
    let X₀ := (TopCat.of ↥(Kᶜ)).singularCohomology R k M 0
    let Y₀ := (TopCat.of ↥V).singularCohomology R k M 0
    let fromB := TopCat.singularCohomologyMayerVietorisFromBiprod (X := TopCat.of B) R k M Kᶜ V 0
    have hB1 := isZero_singularCohomology_of_contractibleSpace R k M (TopCat.of B) one_ne_zero
    have hepi : Epi fromB :=
      (TopCat.singularCohomologyMayerVietoris_exact₃ (X := TopCat.of B) R k M hU hV hcov 0 1 rfl)
        |>.epi_f (hB1.eq_of_tgt _ _)
    have hjA_iso : IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) jA 0) := by
      have : IsIso ((TopCat.of B).singularCohomology₀η R k M ≫
          TopCat.singularCohomologyMap jA 0) := by
        rw [TopCat.singularCohomology₀η_naturality (R := R) (k := k) (M := M) jA]; infer_instance
      exact IsIso.of_isIso_comp_left ((TopCat.of B).singularCohomology₀η R k M) _
    have hinl : ∀ a : X₀, fromB ((biprod.inl : X₀ ⟶ X₀ ⊞ Y₀) a) =
        TopCat.singularCohomologyMap iA 0 a := fun a ↦
      ConcreteCategory.congr_hom
        (TopCat.inl_singularCohomologyMayerVietorisFromBiprod (X := TopCat.of B) R k M Kᶜ V 0) a
    have hinr : ∀ v : Y₀, fromB ((biprod.inr : Y₀ ⟶ X₀ ⊞ Y₀) v) =
        -(TopCat.singularCohomologyMap iV 0 v) := fun v ↦
      ConcreteCategory.congr_hom
        (TopCat.inr_singularCohomologyMayerVietorisFromBiprod (X := TopCat.of B) R k M Kᶜ V 0) v
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun v₁ v₂ hv ↦ ?_, fun w ↦ ?_⟩
    · have hv0 : TopCat.singularCohomologyMap (R := R) (k := k) (M := M) iV 0 (v₁ - v₂) = 0 := by
        rw [map_sub, sub_eq_zero]; exact hv
      obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1
        (TopCat.singularCohomologyMayerVietoris_exact₂ (X := TopCat.of B) R k M hU hV hcov 0)
        ((biprod.inr : Y₀ ⟶ X₀ ⊞ Y₀) (v₁ - v₂)) (by rw [hinr, hv0, neg_zero])
      have hbA : TopCat.singularCohomologyMap (R := R) (k := k) (M := M) jA 0 b = 0 := by
        have hf := congrArg (biprod.fst : X₀ ⊞ Y₀ ⟶ X₀) hb
        rwa [← ConcreteCategory.comp_apply, TopCat.singularCohomologyMayerVietorisToBiprod_fst,
          ← ConcreteCategory.comp_apply, biprod.inr_fst] at hf
      have hb0 : b = 0 :=
        ((ModuleCat.mono_iff_injective (TopCat.singularCohomologyMap jA 0)).1 inferInstance)
          (hbA.trans (map_zero _).symm)
      have hs := congrArg (biprod.snd : X₀ ⊞ Y₀ ⟶ Y₀) hb
      rw [← ConcreteCategory.comp_apply, TopCat.singularCohomologyMayerVietorisToBiprod_snd,
        ← ConcreteCategory.comp_apply, biprod.inr_snd, hb0, map_zero] at hs
      exact sub_eq_zero.1 hs.symm
    · obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective fromB).1 hepi w
      let a : X₀ := (biprod.fst : X₀ ⊞ Y₀ ⟶ X₀) z
      let v : Y₀ := (biprod.snd : X₀ ⊞ Y₀ ⟶ Y₀) z
      have htot : z = (biprod.inl : X₀ ⟶ X₀ ⊞ Y₀) a + (biprod.inr : Y₀ ⟶ X₀ ⊞ Y₀) v :=
        (ConcreteCategory.congr_hom (biprod.total (X := X₀) (Y := Y₀)) z).symm
      have hz_eq : TopCat.singularCohomologyMap (R := R) (k := k) (M := M) iA 0 a -
          TopCat.singularCohomologyMap (R := R) (k := k) (M := M) iV 0 v = w := by
        rw [htot, map_add, hinl, hinr, ← sub_eq_add_neg] at hz; exact hz
      obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective
        (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) jA 0)).1 inferInstance a
      have hcomm : iA ≫ jA = iV ≫ jV := by ext ⟨_, _⟩; rfl
      refine ⟨TopCat.singularCohomologyMap (R := R) (k := k) (M := M) jV 0 b - v, ?_⟩
      rw [map_sub, ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, ← hcomm,
        TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hb, hz_eq]
  | succ q =>
    have hB1 := isZero_singularCohomology_of_contractibleSpace R k M (TopCat.of B)
      (Nat.succ_ne_zero q)
    have hB2 := isZero_singularCohomology_of_contractibleSpace R k M (TopCat.of B)
      (Nat.succ_ne_zero (q + 1))
    have hA := isZero_singularCohomology_of_contractibleSpace R k M (TopCat.of ↥(Kᶜ))
      (Nat.succ_ne_zero q)
    have : Mono (TopCat.singularCohomologyMayerVietorisFromBiprod (X := TopCat.of B)
        R k M Kᶜ V (q + 1)) :=
      (TopCat.singularCohomologyMayerVietoris_exact₂ (X := TopCat.of B) R k M hU hV hcov (q + 1))
        |>.mono_g (hB1.eq_of_src _ _)
    have : Epi (TopCat.singularCohomologyMayerVietorisFromBiprod (X := TopCat.of B)
        R k M Kᶜ V (q + 1)) :=
      (TopCat.singularCohomologyMayerVietoris_exact₃ (X := TopCat.of B) R k M hU hV hcov
        (q + 1) (q + 2) rfl).epi_f (hB2.eq_of_tgt _ _)
    have : IsIso (TopCat.singularCohomologyMayerVietorisFromBiprod (X := TopCat.of B)
        R k M Kᶜ V (q + 1)) := isIso_of_mono_of_epi _
    have : IsIso (biprod.inr (X := (TopCat.of ↥(Kᶜ)).singularCohomology R k M (q + 1))
        (Y := (TopCat.of ↥V).singularCohomology R k M (q + 1))) :=
      ⟨biprod.snd, biprod.inr_snd, by apply biprod.hom_ext' <;> [exact hA.eq_of_src _ _; simp]⟩
    have : IsIso (-TopCat.singularCohomologyMap (R := R) (k := k) (M := M) iV (q + 1)) := by
      rw [← TopCat.inr_singularCohomologyMayerVietorisFromBiprod (X := TopCat.of B) R k M Kᶜ V]
      infer_instance
    exact isIso_of_isIso_neg

/-- Reduced cohomology version of `isIso_singularCohomologyMap_inter_right_of_contractible`. -/
public theorem isIso_reducedSingularCohomologyMap_inter_right_of_contractible
    {B : Type w} [TopologicalSpace B] [ContractibleSpace B]
    {K V : Set B} (hK : IsClosed K) (hV : IsOpen V) (hKV : K ⊆ V)
    [ContractibleSpace ↥(Kᶜ)] (n : ℕ) :
    IsIso (TopCat.reducedSingularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : Kᶜ ∩ V ⊆ V))) n) := by
  let iV : TopCat.of ↥(Kᶜ ∩ V) ⟶ TopCat.of ↥V :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)
  have hiso := isIso_singularCohomologyMap_inter_right_of_contractible R k M hK hV hKV n
  cases n with
  | zero =>
    let eIso := cokernel.mapIso ((TopCat.of ↥V).singularCohomology₀η R k M)
      ((TopCat.of ↥(Kᶜ ∩ V)).singularCohomology₀η R k M) (Iso.refl _)
      (@asIso _ _ _ _ _ hiso) (by simp)
    exact (inferInstance : IsIso eIso.hom)
  | succ _ => exact hiso

/-- A strong deformation retraction of `V ⊇ K` onto `K` gives a homotopy equivalence `V ≃ K`
whose inverse is the inclusion `K ↪ V`. -/
public def strongDeformationRetractHomotopyEquiv {B : Type w} [TopologicalSpace B]
    {K V : Set B} (hKV : K ⊆ V) (H : C(I × ↥V, ↥V)) (h0 : ∀ x : ↥V, H (0, x) = x)
    (h1 : ∀ x : ↥V, (H (1, x) : B) ∈ K)
    (hfix : ∀ (t : I) (x : ↥V), (x : B) ∈ K → H (t, x) = x) :
    ContinuousMap.HomotopyEquiv ↥V ↥K where
  toFun := ⟨fun x ↦ ⟨(H (1, x) : B), h1 x⟩,
    (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id)))
      |>.subtype_mk _⟩
  invFun := ContinuousMap.inclusion hKV
  left_inv := ⟨{
    toFun := fun p ↦ H (unitInterval.symm p.1, p.2)
    continuous_toFun := H.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
    map_zero_left := fun _ ↦ Subtype.ext (by simp [unitInterval.symm_zero])
    map_one_left := fun _ ↦ by simp [unitInterval.symm_one, h0] }⟩
  right_inv := ⟨{
    toFun := fun p ↦ p.2
    continuous_toFun := continuous_snd
    map_zero_left := fun x ↦ Subtype.ext (congrArg Subtype.val (hfix 1 ⟨x.1, hKV x.2⟩ x.2)).symm
    map_one_left := fun _ ↦ rfl }⟩

/-- Direct homotopy equivalence `proj ⁻¹' V ≃ V` induced by `proj|_V` whenever `V` strongly
deformation retracts onto `K`. -/
public def projRestrictHomotopyEquiv {B F : Type w} [TopologicalSpace B] [TopologicalSpace F]
    [Nonempty F] {K V : Set B} (hV : IsOpen V) (H : C(I × ↥V, ↥V))
    (h0 : ∀ x : ↥V, H (0, x) = x) (h1 : ∀ x : ↥V, (H (1, x) : B) ∈ K)
    (hfix : ∀ (t : I) (x : ↥V), (x : B) ∈ K → H (t, x) = x) :
    ContinuousMap.HomotopyEquiv ↥((CollapsedProd.proj : CollapsedProd B F K → B) ⁻¹' V) ↥V := by
  let s₀ : F := Classical.arbitrary F
  have hKp : ∀ (t : I) (x : ↥V), (x : B) ∈ K → (H (t, x) : B) ∈ K :=
    fun t x hx ↦ (hfix t x hx).symm ▸ hx
  let Ht := CollapsedProd.liftHomotopy (F := F) hV H hKp
  let toFun : C(↥((CollapsedProd.proj : CollapsedProd B F K → B) ⁻¹' V), ↥V) :=
    ⟨fun z ↦ ⟨CollapsedProd.proj z.1, z.2⟩,
      (CollapsedProd.continuous_proj.comp continuous_subtype_val).subtype_mk fun z ↦ z.2⟩
  let invFun : C(↥V, ↥((CollapsedProd.proj : CollapsedProd B F K → B) ⁻¹' V)) :=
    ⟨fun x ↦ ⟨CollapsedProd.mk ((H (1, x) : B), s₀), by simp [(H (1, x)).2]⟩,
      (CollapsedProd.continuous_mk.comp ((continuous_subtype_val.comp (H.continuous.comp
        (continuous_const.prodMk continuous_id))).prodMk continuous_const)).subtype_mk
        fun x ↦ by simp [(H (1, x)).2]⟩
  exact
    { toFun, invFun
      left_inv := ⟨{
        toFun := fun p ↦ Ht (unitInterval.symm p.1, p.2)
        continuous_toFun := Ht.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
        map_zero_left := fun ⟨z, hz⟩ ↦ by
          induction z using CollapsedProd.inductionOn with | h p =>
          rcases p with ⟨x, s⟩; have hxv : x ∈ V := by simpa using hz
          have h := congrArg Subtype.val
            (CollapsedProd.liftHomotopy_mk (F := F) hV H hKp 1 ⟨x, hxv⟩ s)
          apply Subtype.ext
          change (Ht (unitInterval.symm 0, ⟨CollapsedProd.mk (x, s), hz⟩)).1 =
            CollapsedProd.mk ((H (1, ⟨CollapsedProd.proj (CollapsedProd.mk (x, s)), hz⟩) : B), s₀)
          rw [unitInterval.symm_zero]; dsimp only [Ht]
          rw [show (⟨CollapsedProd.mk (x, s), hz⟩ :
              ↥((CollapsedProd.proj : CollapsedProd B F K → B) ⁻¹' V)) =
              ⟨CollapsedProd.mk ((⟨x, hxv⟩ : ↥V).1, s), by simp [hxv]⟩ from rfl, h]
          simp only [CollapsedProd.proj_mk]
          exact CollapsedProd.mk_eq_of_mem (h1 ⟨x, hxv⟩) s s₀
        map_one_left := fun z ↦ by
          change Ht (unitInterval.symm 1, z) = z; rw [unitInterval.symm_one]
          exact CollapsedProd.liftHomotopy_zero hV H hKp h0 z }⟩
      right_inv := ⟨{
        toFun := fun p ↦ H (unitInterval.symm p.1, p.2)
        continuous_toFun := H.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
        map_zero_left := fun x ↦ Subtype.ext <| by
          change (H (unitInterval.symm 0, x) : B) = CollapsedProd.proj (CollapsedProd.mk _)
          rw [unitInterval.symm_zero, CollapsedProd.proj_mk]
        map_one_left := fun x ↦ by
          change H (unitInterval.symm 1, x) = x; rw [unitInterval.symm_one]; exact h0 x }⟩ }

/-- Projection `proj|_V : proj ⁻¹' V ⟶ V` induces an isomorphism on singular cohomology. -/
public theorem isIso_singularCohomologyMap_proj_restrict
    {B F : Type w} [TopologicalSpace B] [TopologicalSpace F] [Nonempty F]
    {K V : Set B} (hV : IsOpen V) (H : C(I × ↥V, ↥V))
    (h0 : ∀ x : ↥V, H (0, x) = x) (h1 : ∀ x : ↥V, (H (1, x) : B) ∈ K)
    (hfix : ∀ (t : I) (x : ↥V), (x : B) ∈ K → H (t, x) = x) (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom (⟨fun z ↦ ⟨CollapsedProd.proj z.1, z.2⟩,
        (CollapsedProd.continuous_proj.comp continuous_subtype_val).subtype_mk fun z ↦ z.2⟩ :
        C(↥((CollapsedProd.proj : CollapsedProd B F K → B) ⁻¹' V), ↥V))) n) :=
  (projRestrictHomotopyEquiv hV H h0 h1 hfix).isIso_singularCohomologyMap R k M n

/-- Reduced cohomology version of `isIso_singularCohomologyMap_proj_restrict`. -/
public theorem isIso_reducedSingularCohomologyMap_proj_restrict
    {B F : Type w} [TopologicalSpace B] [TopologicalSpace F] [Nonempty F]
    {K V : Set B} (hV : IsOpen V) (H : C(I × ↥V, ↥V))
    (h0 : ∀ x : ↥V, H (0, x) = x) (h1 : ∀ x : ↥V, (H (1, x) : B) ∈ K)
    (hfix : ∀ (t : I) (x : ↥V), (x : B) ∈ K → H (t, x) = x) (n : ℕ) :
    IsIso (TopCat.reducedSingularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom (⟨fun z ↦ ⟨CollapsedProd.proj z.1, z.2⟩,
        (CollapsedProd.continuous_proj.comp continuous_subtype_val).subtype_mk fun z ↦ z.2⟩ :
        C(↥((CollapsedProd.proj : CollapsedProd B F K → B) ⁻¹' V), ↥V))) n) := by
  change IsIso (TopCat.reducedSingularCohomologyMap (R := R) (k := k) (M := M)
    (TopCat.ofHom (projRestrictHomotopyEquiv hV H h0 h1 hfix).toFun) n)
  rw [← (projRestrictHomotopyEquiv hV H h0 h1 hfix).reducedSingularCohomologyIso_hom R k M n]
  infer_instance

/-- The collapsed product `(B × F) / ~_K` is path-connected whenever `B` and `F` are. -/
public theorem collapsedProd_pathConnectedSpace {B : Type u} {F : Type v}
    [TopologicalSpace B] [TopologicalSpace F] [PathConnectedSpace B] [PathConnectedSpace F]
    {K : Set B} : PathConnectedSpace (CollapsedProd B F K) :=
  CollapsedProd.mk_surjective.pathConnectedSpace CollapsedProd.continuous_mk

end BaseMayerVietoris

/-! ### 4. Main Theorem: Cohomology vanishing and degree shift for `CollapsedProd B S^{m+1} K` -/

section AbstractCollapsedBundleCohomology

variable {k : Type w} [CommRing k] (M : ModuleCat.{w} k)
  {B : Type w} [TopologicalSpace B] [ContractibleSpace B] {K V : Set B}

private def openUHomeo (m : ℕ) (hK : IsClosed K) :
    (TopCat.sphere.{w} (m + 1) × ↥(Kᶜ)) ≃ₜ
      ↥((CollapsedProd.proj :
        CollapsedProd B (TopCat.sphere.{w} (m + 1)) K → B) ⁻¹' Kᶜ) :=
  (Homeomorph.prodComm _ _).trans (CollapsedProd.preimageComplHomeomorph hK)

private def openInterHomeo (m : ℕ) (hK : IsClosed K) (hV : IsOpen V) :
    (TopCat.sphere.{w} (m + 1) × ↥(Kᶜ ∩ V)) ≃ₜ
      ↥(((CollapsedProd.proj :
          CollapsedProd B (TopCat.sphere.{w} (m + 1)) K → B) ⁻¹' Kᶜ) ∩
        ((CollapsedProd.proj :
          CollapsedProd B (TopCat.sphere.{w} (m + 1)) K → B) ⁻¹' V)) :=
  ((Homeomorph.prodComm _ _).trans
    (CollapsedProd.preimageOpenHomeomorph (hK.isOpen_compl.inter hV)
      (Set.disjoint_left.2 fun _ hx ↦ hx.1))).trans (Homeomorph.setCongr Set.preimage_inter)

private def openInterHom (m : ℕ) (hK : IsClosed K) (hV : IsOpen V) :
    TopCat.sphere.{w} (m + 1) ⊗ TopCat.of ↥(Kᶜ ∩ V) ⟶
      TopCat.of ↥(((CollapsedProd.proj :
          CollapsedProd B (TopCat.sphere.{w} (m + 1)) K → B) ⁻¹' Kᶜ) ∩
        ((CollapsedProd.proj :
          CollapsedProd B (TopCat.sphere.{w} (m + 1)) K → B) ⁻¹' V)) :=
  TopCat.ofHom (openInterHomeo (B := B) (K := K) (V := V) m hK hV : C(_, _))

private def openUHom (m : ℕ) (hK : IsClosed K) :
    TopCat.sphere.{w} (m + 1) ⊗ TopCat.of ↥(Kᶜ) ⟶
      TopCat.of ↥((CollapsedProd.proj :
        CollapsedProd B (TopCat.sphere.{w} (m + 1)) K → B) ⁻¹' Kᶜ) :=
  TopCat.ofHom (openUHomeo (B := B) (K := K) m hK : C(_, _))

private def projRestrictHom (m : ℕ) :
    TopCat.of ↥((CollapsedProd.proj :
      CollapsedProd B (TopCat.sphere.{w} (m + 1)) K → B) ⁻¹' V) ⟶ TopCat.of ↥V :=
  TopCat.ofHom ⟨fun z ↦ ⟨CollapsedProd.proj z.1, z.2⟩,
    (CollapsedProd.continuous_proj.comp continuous_subtype_val).subtype_mk fun z ↦ z.2⟩

omit [ContractibleSpace B] in
private lemma openInterHom_comp_inclLeft (m : ℕ) (hK : IsClosed K) (hV : IsOpen V) :
    openInterHom (B := B) (K := K) (V := V) m hK hV ≫
      TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left) =
    (𝟙 (TopCat.sphere.{w} (m + 1)) ⊗ₘ
      TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left : Kᶜ ∩ V ⊆ Kᶜ))) ≫
      openUHom (B := B) (K := K) m hK := by
  ext ⟨s, ⟨x, hx⟩⟩
  change (openInterHomeo (B := B) (K := K) (V := V) m hK hV (s, ⟨x, hx⟩)).1 =
    (openUHomeo (B := B) (K := K) m hK (s, ⟨x, hx.1⟩)).1
  have h1 : (openInterHomeo (B := B) (K := K) (V := V) m hK hV (s, ⟨x, hx⟩)).1 =
      CollapsedProd.mk (x, s) :=
    CollapsedProd.preimageOpenHomeomorph_apply (hK.isOpen_compl.inter hV)
      (Set.disjoint_left.2 fun _ hy ↦ hy.1) (⟨x, hx⟩, s)
  have h2 : (openUHomeo (B := B) (K := K) m hK (s, ⟨x, hx.1⟩)).1 =
      CollapsedProd.mk (x, s) :=
    CollapsedProd.preimageComplHomeomorph_apply hK (⟨x, hx.1⟩, s)
  exact h1.trans h2.symm

omit [ContractibleSpace B] in
private lemma openInterHom_comp_inclRight_proj (m : ℕ) (hK : IsClosed K) (hV : IsOpen V) :
    openInterHom (B := B) (K := K) (V := V) m hK hV ≫
      TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right) ≫
      projRestrictHom (B := B) (K := K) (V := V) m =
    CartesianMonoidalCategory.snd (TopCat.sphere.{w} (m + 1)) (TopCat.of ↥(Kᶜ ∩ V)) ≫
      TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : Kᶜ ∩ V ⊆ V)) := by
  ext ⟨s, ⟨x, hx⟩⟩
  change CollapsedProd.proj
    ((openInterHomeo (B := B) (K := K) (V := V) m hK hV (s, ⟨x, hx⟩)).1) = x
  have h1 : (openInterHomeo (B := B) (K := K) (V := V) m hK hV (s, ⟨x, hx⟩)).1 =
      CollapsedProd.mk (x, s) :=
    CollapsedProd.preimageOpenHomeomorph_apply (hK.isOpen_compl.inter hV)
      (Set.disjoint_left.2 fun _ hy ↦ hy.1) (⟨x, hx⟩, s)
  rw [h1, CollapsedProd.proj_mk]

omit [ContractibleSpace B] in
private lemma proj_inter_coh_sq (m n : ℕ) (hK : IsClosed K) (hV : IsOpen V) :
    TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
        (projRestrictHom (B := B) (K := K) (V := V) m) n ≫
      TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)) n ≫
      TopCat.singularCohomologyMap (openInterHom (B := B) (K := K) (V := V) m hK hV) n =
      TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : Kᶜ ∩ V ⊆ V))) n ≫
      TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.sphere.{w} (m + 1)) (TopCat.of ↥(Kᶜ ∩ V))) n := by
  rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp,
    ← TopCat.singularCohomologyMap_comp]
  congr 1; exact openInterHom_comp_inclRight_proj m hK hV

/-- Reduced zeroth cohomology of `CollapsedProd B (TopCat.sphere (m + 1)) K` vanishes. -/
public theorem isZero_reducedSingularCohomology_collapsedProd_zero (m : ℕ) :
    IsZero ((TopCat.of (CollapsedProd B (TopCat.sphere.{w} (m + 1)) K)).reducedSingularCohomology
      (𝟙_ (ModuleCat.{w} k)) k M 0) := by
  have : PathConnectedSpace (TopCat.sphere.{w} (m + 1)) :=
    TauCeti.TopCat.pathConnectedSpace_diskBoundary (by omega)
  have : PathConnectedSpace (CollapsedProd B (TopCat.sphere.{w} (m + 1)) K) :=
    collapsedProd_pathConnectedSpace
  exact isZero_reducedSingularCohomology_zero (𝟙_ (ModuleCat.{w} k)) k M _

section AbstractSDR

variable (m : ℕ) (hK : IsClosed K) (hV : IsOpen V) (hKV : K ⊆ V) [hKc : ContractibleSpace ↥(Kᶜ)]
  (H : C(I × ↥V, ↥V)) (h0 : ∀ x : ↥V, H (0, x) = x) (h1 : ∀ x : ↥V, (H (1, x) : B) ∈ K)
  (hfix : ∀ (t : I) (x : ↥V), (x : B) ∈ K → H (t, x) = x)
include m hK hV hKV hKc H h0 h1 hfix

private lemma isIso_inclRight_of_lt {n : ℕ} (hn : n < m + 1) (hVKne : (Kᶜ ∩ V).Nonempty) :
    IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right :
        ((CollapsedProd.proj : CollapsedProd B (TopCat.sphere.{w} (m + 1)) K → B) ⁻¹' Kᶜ) ∩
          (CollapsedProd.proj ⁻¹' V) ⊆ CollapsedProd.proj ⁻¹' V))) n) := by
  have : Nonempty (TopCat.sphere.{w} (m + 1)) := ⟨sphereBasepoint m⟩
  have : Nonempty ↥(Kᶜ ∩ V) := hVKne.to_subtype
  have : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
      (openInterHom (B := B) (K := K) (V := V) m hK hV) n) :=
    (openInterHomeo (B := B) (K := K) (V := V) m hK hV).toHomotopyEquiv
      |>.isIso_singularCohomologyMap (𝟙_ (ModuleCat.{w} k)) k M n
  have : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
      (projRestrictHom (B := B) (K := K) (V := V) m) n) :=
    isIso_singularCohomologyMap_proj_restrict (F := TopCat.sphere.{w} (m + 1))
      (𝟙_ (ModuleCat.{w} k)) k M hV H h0 h1 hfix n
  have := isIso_singularCohomologyMap_inter_right_of_contractible (𝟙_ (ModuleCat.{w} k)) k M
    hK hV hKV n
  have := isIso_singularCohomologyMap_snd_sphere_of_lt M (TopCat.of ↥(Kᶜ ∩ V)) hn
  have : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
      (projRestrictHom (B := B) (K := K) (V := V) m) n ≫
      (TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)) n ≫
      TopCat.singularCohomologyMap (openInterHom (B := B) (K := K) (V := V) m hK hV) n)) := by
    rw [proj_inter_coh_sq (B := B) (K := K) (V := V) M m n hK hV]; infer_instance
  have : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
      (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)) n ≫
      TopCat.singularCohomologyMap (openInterHom (B := B) (K := K) (V := V) m hK hV) n) :=
    IsIso.of_isIso_comp_left
      (TopCat.singularCohomologyMap (projRestrictHom (B := B) (K := K) (V := V) m) n) _
  exact IsIso.of_isIso_comp_right _
    (TopCat.singularCohomologyMap (openInterHom (B := B) (K := K) (V := V) m hK hV) n)

private lemma epi_mvFromBiprod_of_lt {n : ℕ} (hn : n < m + 1) (hVKne : (Kᶜ ∩ V).Nonempty) :
    Epi (TopCat.singularCohomologyMayerVietorisFromBiprod
      (X := TopCat.of (CollapsedProd B (TopCat.sphere.{w} (m + 1)) K))
      (𝟙_ (ModuleCat.{w} k)) k M
      ((CollapsedProd.proj : CollapsedProd B (TopCat.sphere.{w} (m + 1)) K → B) ⁻¹' Kᶜ)
      ((CollapsedProd.proj : CollapsedProd B (TopCat.sphere.{w} (m + 1)) K → B) ⁻¹' V) n) := by
  have := isIso_inclRight_of_lt M m hK hV hKV H h0 h1 hfix hn hVKne
  have : IsIso (biprod.inr ≫ TopCat.singularCohomologyMayerVietorisFromBiprod
      (X := TopCat.of (CollapsedProd B (TopCat.sphere.{w} (m + 1)) K))
      (𝟙_ (ModuleCat.{w} k)) k M
      ((CollapsedProd.proj : CollapsedProd B (TopCat.sphere.{w} (m + 1)) K → B) ⁻¹' Kᶜ)
      ((CollapsedProd.proj : CollapsedProd B (TopCat.sphere.{w} (m + 1)) K → B) ⁻¹' V) n) := by
    rw [TopCat.inr_singularCohomologyMayerVietorisFromBiprod]; exact isIso_neg_of_isIso
  exact epi_of_epi biprod.inr _

private lemma mono_mvFromBiprod_of_pos_lt {n : ℕ} (hn0 : 0 < n) (hn : n < m + 1)
    (hVKne : (Kᶜ ∩ V).Nonempty) :
    Mono (TopCat.singularCohomologyMayerVietorisFromBiprod
      (X := TopCat.of (CollapsedProd B (TopCat.sphere.{w} (m + 1)) K))
      (𝟙_ (ModuleCat.{w} k)) k M
      ((CollapsedProd.proj : CollapsedProd B (TopCat.sphere.{w} (m + 1)) K → B) ⁻¹' Kᶜ)
      ((CollapsedProd.proj : CollapsedProd B (TopCat.sphere.{w} (m + 1)) K → B) ⁻¹' V) n) := by
  let Q := CollapsedProd B (TopCat.sphere.{w} (m + 1)) K
  let U : Set Q := CollapsedProd.proj ⁻¹' Kᶜ; let Vt : Set Q := CollapsedProd.proj ⁻¹' V
  have heU := (openUHomeo (B := B) (K := K) m hK).toHomotopyEquiv.isIso_singularCohomologyMap
    (𝟙_ (ModuleCat.{w} k)) k M n
  have hU0 : IsZero ((TopCat.of ↥U).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :=
    (isZero_singularCohomology_sphere_prod_of_contractible M (TopCat.of ↥(Kᶜ))
      (m := m) (n := n) (by omega) (by omega)).of_iso (@asIso _ _ _ _ _ heU)
  have := isIso_inclRight_of_lt M m hK hV hKV H h0 h1 hfix hn hVKne
  have : IsIso (biprod.inr (X := (TopCat.of ↥U).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n)
      (Y := (TopCat.of ↥Vt).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n)) :=
    ⟨biprod.snd, biprod.inr_snd, by apply biprod.hom_ext' <;> [exact hU0.eq_of_src _ _; simp]⟩
  have : IsIso (biprod.inr (X := (TopCat.of ↥U).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n)
      (Y := (TopCat.of ↥Vt).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) ≫
      TopCat.singularCohomologyMayerVietorisFromBiprod (X := TopCat.of Q)
        (𝟙_ (ModuleCat.{w} k)) k M U Vt n) := by
    rw [TopCat.inr_singularCohomologyMayerVietorisFromBiprod (X := TopCat.of Q)
      (𝟙_ (ModuleCat.{w} k)) k M U Vt n]
    exact isIso_neg_of_isIso
  have : IsIso (TopCat.singularCohomologyMayerVietorisFromBiprod (X := TopCat.of Q)
      (𝟙_ (ModuleCat.{w} k)) k M U Vt n) :=
    IsIso.of_isIso_comp_left
      (biprod.inr (X := (TopCat.of ↥U).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n)
        (Y := (TopCat.of ↥Vt).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n)) _
  exact inferInstance

private lemma mvFromBiprod_high_mono_and_ker (q : ℕ) (hVKne : (Kᶜ ∩ V).Nonempty) :
    let Q := CollapsedProd B (TopCat.sphere.{w} (m + 1)) K
    let U : Set Q := CollapsedProd.proj ⁻¹' Kᶜ
    let Vt : Set Q := CollapsedProd.proj ⁻¹' V
    let π : (TopCat.of ↥(U ∩ Vt)).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (q + (m + 1)) ⟶
        (TopCat.of ↥(Kᶜ ∩ V)).reducedSingularCohomology (𝟙_ (ModuleCat.{w} k)) k M q :=
      TopCat.singularCohomologyMap (openInterHom (B := B) (K := K) (V := V) m hK hV) (q + (m + 1)) ≫
        ModuleCat.ofHom ((LinearMap.snd k _ _).comp
          (TopCat.singularCohomologySphereProdSlantEquiv M (TopCat.of ↥(Kᶜ ∩ V))
            (sphereBasepoint m) q).toLinearMap) ≫
        (TopCat.of ↥(Kᶜ ∩ V)).reducedSingularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k M q
    Mono (TopCat.singularCohomologyMayerVietorisFromBiprod (X := TopCat.of Q)
        (𝟙_ (ModuleCat.{w} k)) k M U Vt (q + (m + 1))) ∧
    Epi π ∧
    (∀ y, π y = 0 ↔ ∃ z, TopCat.singularCohomologyMayerVietorisFromBiprod (X := TopCat.of Q)
        (𝟙_ (ModuleCat.{w} k)) k M U Vt (q + (m + 1)) z = y) := by
  intro Q U Vt π
  have : Nonempty (TopCat.sphere.{w} (m + 1)) := ⟨sphereBasepoint m⟩
  have : Nonempty ↥(Kᶜ ∩ V) := hVKne.to_subtype
  let eInter := openInterHom (B := B) (K := K) (V := V) m hK hV
  let eU := openUHom (B := B) (K := K) m hK
  let pV := projRestrictHom (B := B) (K := K) (V := V) m
  let iA_B : TopCat.of ↥(Kᶜ ∩ V) ⟶ TopCat.of ↥(Kᶜ) :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)
  let iV_B : TopCat.of ↥(Kᶜ ∩ V) ⟶ TopCat.of ↥V :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)
  let iU_Q : TopCat.of ↥(U ∩ Vt) ⟶ TopCat.of ↥U :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)
  let iV_Q : TopCat.of ↥(U ∩ Vt) ⟶ TopCat.of ↥Vt :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)
  let HU := (TopCat.of ↥U).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (q + (m + 1))
  let HVt := (TopCat.of ↥Vt).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (q + (m + 1))
  let slA := TopCat.singularCohomologySphereProdSlantEquiv M (TopCat.of ↥(Kᶜ)) (sphereBasepoint m) q
  let slW := TopCat.singularCohomologySphereProdSlantEquiv M (TopCat.of ↥(Kᶜ ∩ V))
    (sphereBasepoint m) q
  have : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
      eInter (q + (m + 1))) :=
    (openInterHomeo (B := B) (K := K) (V := V) m hK hV).toHomotopyEquiv
      |>.isIso_singularCohomologyMap _ k M (q + (m + 1))
  have : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
      eU (q + (m + 1))) :=
    (openUHomeo (B := B) (K := K) m hK).toHomotopyEquiv.isIso_singularCohomologyMap _ k M _
  have : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
      pV (q + (m + 1))) :=
    isIso_singularCohomologyMap_proj_restrict (𝟙_ (ModuleCat.{w} k)) k M hV H h0 h1 hfix _
  have : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
      iV_B (q + (m + 1))) :=
    isIso_singularCohomologyMap_inter_right_of_contractible _ k M hK hV hKV _
  have hsubAn : Subsingleton ((TopCat.of ↥(Kᶜ)).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k M (q + (m + 1))) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_of_contractibleSpace _ k M _ (by omega))
  have hactU : ∀ u : HU,
      slW (TopCat.singularCohomologyMap eInter (q + (m + 1))
        (TopCat.singularCohomologyMap iU_Q (q + (m + 1)) u)) =
      (0, TopCat.singularCohomologyMap iA_B q
        (slA (TopCat.singularCohomologyMap eU (q + (m + 1)) u)).2) := fun u ↦ by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
      openInterHom_comp_inclLeft m hK hV, TopCat.singularCohomologyMap_comp,
      ConcreteCategory.comp_apply, singularCohomologySphereProdSlantEquiv_naturality]
    exact Prod.ext (by
      rw [hsubAn.elim (slA (TopCat.singularCohomologyMap eU (q + (m + 1)) u)).1 0, map_zero]) rfl
  let α : HVt ⟶ (TopCat.of ↥(Kᶜ ∩ V)).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M
      (q + (m + 1)) :=
    inv (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
      pV (q + (m + 1))) ≫ TopCat.singularCohomologyMap iV_B (q + (m + 1))
  have hactV : ∀ v : HVt,
      slW (TopCat.singularCohomologyMap eInter (q + (m + 1))
        (TopCat.singularCohomologyMap iV_Q (q + (m + 1)) v)) = (α v, 0) := fun v ↦ by
    have h1 : TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
        iV_Q (q + (m + 1)) ≫ TopCat.singularCohomologyMap eInter (q + (m + 1)) =
        α ≫ TopCat.singularCohomologyMap
          (CartesianMonoidalCategory.snd (TopCat.sphere.{w} (m + 1)) (TopCat.of ↥(Kᶜ ∩ V)))
          (q + (m + 1)) := by
      rw [show α = inv (TopCat.singularCohomologyMap pV (q + (m + 1))) ≫
          TopCat.singularCohomologyMap iV_B (q + (m + 1)) from rfl, Category.assoc,
        IsIso.eq_inv_comp]
      exact proj_inter_coh_sq (B := B) (K := K) (V := V) M m (q + (m + 1)) hK hV
    have hv_eq := ConcreteCategory.congr_hom h1 v
    change TopCat.singularCohomologyMap eInter (q + (m + 1))
        (TopCat.singularCohomologyMap iV_Q (q + (m + 1)) v) =
      TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.sphere.{w} (m + 1)) (TopCat.of ↥(Kᶜ ∩ V)))
        (q + (m + 1)) (α v) at hv_eq
    have hsymm : slW.symm (α v, 0) = TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.sphere.{w} (m + 1)) (TopCat.of ↥(Kᶜ ∩ V)))
        (q + (m + 1)) (α v) := by
      dsimp only [slW]
      rw [TopCat.singularCohomologySphereProdSlantEquiv_symm_apply]; simp only [map_zero, add_zero]
    rw [hv_eq, ← hsymm, LinearEquiv.apply_symm_apply]
  have hactφ : ∀ z : ↑(HU ⊞ HVt),
      slW (TopCat.singularCohomologyMap eInter (q + (m + 1))
        (TopCat.singularCohomologyMayerVietorisFromBiprod (X := TopCat.of Q)
          (𝟙_ (ModuleCat.{w} k)) k M U Vt (q + (m + 1)) z)) =
        (-(α ((biprod.snd : HU ⊞ HVt ⟶ HVt) z)),
          TopCat.singularCohomologyMap iA_B q
            (slA (TopCat.singularCohomologyMap eU (q + (m + 1))
              ((biprod.fst : HU ⊞ HVt ⟶ HU) z))).2) := fun z ↦ by
    have htot := (ConcreteCategory.congr_hom (biprod.total (X := HU) (Y := HVt)) z).symm
    have htot' : z = (biprod.inl : HU ⟶ HU ⊞ HVt) ((biprod.fst : HU ⊞ HVt ⟶ HU) z) +
        (biprod.inr : HVt ⟶ HU ⊞ HVt) ((biprod.snd : HU ⊞ HVt ⟶ HVt) z) := htot
    have h1 := ConcreteCategory.congr_hom
      (TopCat.inl_singularCohomologyMayerVietorisFromBiprod (X := TopCat.of Q)
        (𝟙_ (ModuleCat.{w} k)) k M U Vt (q + (m + 1))) ((biprod.fst : HU ⊞ HVt ⟶ HU) z)
    have h2 := ConcreteCategory.congr_hom
      (TopCat.inr_singularCohomologyMayerVietorisFromBiprod (X := TopCat.of Q)
        (𝟙_ (ModuleCat.{w} k)) k M U Vt (q + (m + 1))) ((biprod.snd : HU ⊞ HVt ⟶ HVt) z)
    have hmv : TopCat.singularCohomologyMayerVietorisFromBiprod (X := TopCat.of Q)
          (𝟙_ (ModuleCat.{w} k)) k M U Vt (q + (m + 1)) z =
        TopCat.singularCohomologyMap iU_Q (q + (m + 1)) ((biprod.fst : HU ⊞ HVt ⟶ HU) z) -
        TopCat.singularCohomologyMap iV_Q (q + (m + 1)) ((biprod.snd : HU ⊞ HVt ⟶ HVt) z) := by
      conv_lhs => rw [htot']
      rw [map_add, sub_eq_add_neg]
      exact congrArg₂ (· + ·) h1 h2
    rw [hmv, map_sub, map_sub, hactU, hactV]
    ext <;> simp
  have hiA_mono : Function.Injective
      (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M) iA_B q) := by
    cases q with
    | zero =>
      have : Mono (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
          iA_B 0) := by
        rw [← Category.id_comp (TopCat.singularCohomologyMap iA_B 0),
          ← IsIso.inv_hom_id ((TopCat.of ↥(Kᶜ)).singularCohomology₀η (𝟙_ (ModuleCat.{w} k)) k M),
          Category.assoc, TopCat.singularCohomology₀η_naturality]
        exact mono_comp _ _
      exact (ModuleCat.mono_iff_injective _).1 this
    | succ q' =>
      have hsub := ModuleCat.subsingleton_of_isZero
        (isZero_singularCohomology_of_contractibleSpace (𝟙_ (ModuleCat.{w} k)) k M
          (TopCat.of ↥(Kᶜ)) (Nat.succ_ne_zero q'))
      exact fun a b _ ↦ hsub.elim a b
  refine ⟨?_, ?_, fun y ↦ ⟨?_, ?_⟩⟩
  · rw [ModuleCat.mono_iff_injective]; intro z₁ z₂ h
    have hpair := hactφ (z₁ - z₂)
    rw [map_sub, h, sub_self, map_zero, map_zero] at hpair
    have hv0 : (biprod.snd : HU ⊞ HVt ⟶ HVt) (z₁ - z₂) = 0 :=
      ((ModuleCat.mono_iff_injective α).1 inferInstance)
        ((neg_eq_zero.1 (congrArg Prod.fst hpair).symm).trans (map_zero _).symm)
    have hu2 : (slA (TopCat.singularCohomologyMap eU (q + (m + 1))
        ((biprod.fst : HU ⊞ HVt ⟶ HU) (z₁ - z₂)))).2 = 0 :=
      hiA_mono ((congrArg Prod.snd hpair).symm.trans (map_zero _).symm)
    have hu0 : (biprod.fst : HU ⊞ HVt ⟶ HU) (z₁ - z₂) = 0 :=
      ((ModuleCat.mono_iff_injective (TopCat.singularCohomologyMap eU (q + (m + 1)))).1
        inferInstance) ((slA.injective (Prod.ext (hsubAn.elim _ _) hu2 |>.trans
          (map_zero _).symm)).trans (map_zero _).symm)
    have htot := (ConcreteCategory.congr_hom (biprod.total (X := HU) (Y := HVt)) (z₁ - z₂)).symm
    change z₁ - z₂ = (biprod.inl : HU ⟶ HU ⊞ HVt) ((biprod.fst : HU ⊞ HVt ⟶ HU) (z₁ - z₂)) +
      (biprod.inr : HVt ⟶ HU ⊞ HVt) ((biprod.snd : HU ⊞ HVt ⟶ HVt) (z₁ - z₂)) at htot
    rw [hu0, hv0, map_zero, map_zero, add_zero] at htot; exact sub_eq_zero.1 htot
  · rw [ModuleCat.epi_iff_surjective]; intro r
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((TopCat.of ↥(Kᶜ ∩ V)).reducedSingularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k M q)).1
      inferInstance r
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective
      (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
        eInter (q + (m + 1)))).1 inferInstance (slW.symm (0, c))
    refine ⟨y, ?_⟩
    change (TopCat.of ↥(Kᶜ ∩ V)).reducedSingularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k M q
      (slW (TopCat.singularCohomologyMap eInter (q + (m + 1)) y)).2 = _
    rw [hy, slW.apply_symm_apply]
  · intro hπy
    set p := slW (TopCat.singularCohomologyMap eInter (q + (m + 1)) y)
    have ⟨a, ha⟩ : ∃ a : (TopCat.of ↥(Kᶜ)).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M q,
        TopCat.singularCohomologyMap iA_B q a = p.2 := by
      cases q with
      | zero =>
        obtain ⟨e, he⟩ := (ShortComplex.moduleCat_exact_iff _).1
          ((TopCat.of ↥(Kᶜ ∩ V)).exact_singularCohomology₀ShortComplex _ k M) p.2 hπy
        refine ⟨(TopCat.of ↥(Kᶜ)).singularCohomology₀η _ k M e, ?_⟩
        rw [← ConcreteCategory.comp_apply, TopCat.singularCohomology₀η_naturality]; exact he
      | succ _ => exact ⟨0, by rw [map_zero]; exact hπy.symm⟩
    obtain ⟨u, hu⟩ := (ModuleCat.epi_iff_surjective
      (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
        eU (q + (m + 1)))).1 inferInstance (slA.symm (0, a))
    obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective α).1 inferInstance (-p.1)
    refine ⟨(biprod.inl : HU ⟶ HU ⊞ HVt) u + (biprod.inr : HVt ⟶ HU ⊞ HVt) v, ?_⟩
    apply (ModuleCat.mono_iff_injective
      (TopCat.singularCohomologyMap eInter (q + (m + 1)))).1 inferInstance
    apply slW.injective
    rw [hactφ]
    have hf : (biprod.fst : HU ⊞ HVt ⟶ HU)
        ((biprod.inl : HU ⟶ HU ⊞ HVt) u + (biprod.inr : HVt ⟶ HU ⊞ HVt) v) = u := by
      rw [map_add, ← ConcreteCategory.comp_apply, biprod.inl_fst,
        ← ConcreteCategory.comp_apply, biprod.inr_fst]; simp
    have hs : (biprod.snd : HU ⊞ HVt ⟶ HVt)
        ((biprod.inl : HU ⟶ HU ⊞ HVt) u + (biprod.inr : HVt ⟶ HU ⊞ HVt) v) = v := by
      rw [map_add, ← ConcreteCategory.comp_apply, biprod.inl_snd,
        ← ConcreteCategory.comp_apply, biprod.inr_snd]; simp
    rw [hf, hs, hv, neg_neg, hu, LinearEquiv.apply_symm_apply, ha]
  · rintro ⟨z, rfl⟩
    change (TopCat.of ↥(Kᶜ ∩ V)).reducedSingularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k M q
      (slW (TopCat.singularCohomologyMap eInter (q + (m + 1))
        (TopCat.singularCohomologyMayerVietorisFromBiprod (X := TopCat.of Q)
          (𝟙_ (ModuleCat.{w} k)) k M U Vt (q + (m + 1)) z))).2 = 0
    rw [hactφ]
    cases q with
    | zero =>
      obtain ⟨e, he⟩ := (ModuleCat.epi_iff_surjective
        ((TopCat.of ↥(Kᶜ)).singularCohomology₀η (𝟙_ (ModuleCat.{w} k)) k M)).1 inferInstance
        (slA (TopCat.singularCohomologyMap eU (0 + (m + 1)) ((biprod.fst : HU ⊞ HVt ⟶ HU) z))).2
      have hnat := ConcreteCategory.congr_hom
        (TopCat.singularCohomology₀η_naturality
          (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M) iA_B) e
      have hkill := ConcreteCategory.congr_hom
        ((TopCat.of ↥(Kᶜ ∩ V)).singularCohomology₀η_comp_reducedSingularCohomologyπ
          (𝟙_ (ModuleCat.{w} k)) k M) e
      rw [← he]
      change (TopCat.of ↥(Kᶜ ∩ V)).reducedSingularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k M 0
        (((TopCat.of ↥(Kᶜ)).singularCohomology₀η (𝟙_ (ModuleCat.{w} k)) k M ≫
          TopCat.singularCohomologyMap iA_B 0) e) = 0
      rw [hnat]; exact hkill
    | succ q' =>
      have hsub := ModuleCat.subsingleton_of_isZero
        (isZero_singularCohomology_of_contractibleSpace (𝟙_ (ModuleCat.{w} k)) k M
          (TopCat.of ↥(Kᶜ)) (Nat.succ_ne_zero q'))
      rw [hsub.elim ((slA _).2) 0, map_zero, map_zero]

/-- **Low-degree vanishing** (`0 < n < m + 1`) for `CollapsedProd B (TopCat.sphere (m + 1)) K`. -/
public theorem isZero_singularCohomology_collapsedProd_of_lt (hVKne : (Kᶜ ∩ V).Nonempty)
    {n : ℕ} (hn0 : 0 < n) (hn : n < m + 1) :
    IsZero ((TopCat.of (CollapsedProd B (TopCat.sphere.{w} (m + 1)) K)).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k M n) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  exact isZero_of_mv_epi_mono (𝟙_ (ModuleCat.{w} k)) k M
    (hK.isOpen_compl.preimage CollapsedProd.continuous_proj)
    (hV.preimage CollapsedProd.continuous_proj) (CollapsedProd.openCover_eq_univ hKV) r
    (epi_mvFromBiprod_of_lt M m hK hV hKV H h0 h1 hfix (by omega) hVKne)
    (mono_mvFromBiprod_of_pos_lt M m hK hV hKV H h0 h1 hfix (by omega) hn hVKne)

/-- **Fiber-degree vanishing** (`n = m + 1`): assuming `(Kᶜ ∩ V).Nonempty`,
`H^{m+1}((B × S^{m+1}) / ~_K; M) = 0`. -/
public theorem isZero_singularCohomology_collapsedProd_topFiber (hVKne : (Kᶜ ∩ V).Nonempty) :
    IsZero ((TopCat.of (CollapsedProd B (TopCat.sphere.{w} (m + 1)) K)).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k M (m + 1)) := by
  have hmono := (mvFromBiprod_high_mono_and_ker M m hK hV hKV H h0 h1 hfix 0 hVKne).1
  rw [zero_add] at hmono
  exact isZero_of_mv_epi_mono (𝟙_ (ModuleCat.{w} k)) k M
    (hK.isOpen_compl.preimage CollapsedProd.continuous_proj)
    (hV.preimage CollapsedProd.continuous_proj) (CollapsedProd.openCover_eq_univ hKV) m
    (epi_mvFromBiprod_of_lt M m hK hV hKV H h0 h1 hfix (by omega) hVKne) hmono

/-- **Combined low-degree vanishing**: for all `n ≤ m + 1`,
`H̃ⁿ((B × S^{m+1}) / ~_K; M) = 0`. -/
public theorem isZero_reducedSingularCohomology_collapsedProd_of_le (hVKne : (Kᶜ ∩ V).Nonempty)
    {n : ℕ} (hn : n ≤ m + 1) :
    IsZero ((TopCat.of (CollapsedProd B (TopCat.sphere.{w} (m + 1)) K)).reducedSingularCohomology
      (𝟙_ (ModuleCat.{w} k)) k M n) := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn0
  · exact isZero_reducedSingularCohomology_collapsedProd_zero M m
  · obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
    rw [TopCat.reducedSingularCohomology_succ]
    rcases lt_or_eq_of_le hn with hlt | heq
    · exact isZero_singularCohomology_collapsedProd_of_lt M m hK hV hKV H h0 h1 hfix
        hVKne (by omega) hlt
    · rw [heq]
      exact isZero_singularCohomology_collapsedProd_topFiber M m hK hV hKV H h0 h1 hfix hVKne

/-- **Degree-shift theorem for abstract fiber-collapsed sphere bundles**: for every `q : ℕ`
(uniformly including `q = 0`), `H^{q + (m + 2)}((B × S^{m+1}) / ~_K; M) ≅ H̃^q(K; M)`. -/
public def collapsedProdCohomologyShiftIso (q : ℕ) (hVKne : (Kᶜ ∩ V).Nonempty) :
    (TopCat.of (CollapsedProd B (TopCat.sphere.{w} (m + 1)) K)).singularCohomology
        (𝟙_ (ModuleCat.{w} k)) k M (q + (m + 2)) ≅
      (TopCat.of ↥K).reducedSingularCohomology (𝟙_ (ModuleCat.{w} k)) k M q := by
  let Q := CollapsedProd B (TopCat.sphere.{w} (m + 1)) K
  let U : Set Q := CollapsedProd.proj ⁻¹' Kᶜ; let Vt : Set Q := CollapsedProd.proj ⁻¹' V
  have hU : IsOpen U := hK.isOpen_compl.preimage CollapsedProd.continuous_proj
  have hVt : IsOpen Vt := hV.preimage CollapsedProd.continuous_proj
  have hcov : U ∪ Vt = Set.univ := CollapsedProd.openCover_eq_univ hKV
  have hstep := mvFromBiprod_high_mono_and_ker M m hK hV hKV H h0 h1 hfix q hVKne
  have hmono_next := (mvFromBiprod_high_mono_and_ker M m hK hV hKV H h0 h1 hfix (q + 1) hVKne).1
  rw [show q + 1 + (m + 1) = q + (m + 2) by omega] at hmono_next
  have hto0 : TopCat.singularCohomologyMayerVietorisToBiprod (X := TopCat.of Q)
      (𝟙_ (ModuleCat.{w} k)) k M U Vt (q + (m + 2)) = 0 := by
    rw [← cancel_mono (TopCat.singularCohomologyMayerVietorisFromBiprod (X := TopCat.of Q)
        (𝟙_ (ModuleCat.{w} k)) k M U Vt (q + (m + 2))),
      TopCat.singularCohomologyMayerVietorisToBiprod_fromBiprod, zero_comp]
  let δ := TopCat.singularCohomologyMayerVietorisδ (X := TopCat.of Q)
    (𝟙_ (ModuleCat.{w} k)) k M hU hVt hcov (q + (m + 1)) (q + (m + 2)) (by omega)
  have : Epi δ := (TopCat.singularCohomologyMayerVietoris_exact₁ (X := TopCat.of Q)
    (𝟙_ (ModuleCat.{w} k)) k M hU hVt hcov (q + (m + 1)) (q + (m + 2)) (by omega)).epi_f hto0
  let π : (TopCat.of ↥(U ∩ Vt)).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (q + (m + 1)) ⟶
      (TopCat.of ↥(Kᶜ ∩ V)).reducedSingularCohomology (𝟙_ (ModuleCat.{w} k)) k M q :=
    TopCat.singularCohomologyMap (openInterHom (B := B) (K := K) (V := V) m hK hV) (q + (m + 1)) ≫
      ModuleCat.ofHom ((LinearMap.snd k _ _).comp
        (TopCat.singularCohomologySphereProdSlantEquiv M (TopCat.of ↥(Kᶜ ∩ V))
          (sphereBasepoint m) q).toLinearMap) ≫
      (TopCat.of ↥(Kᶜ ∩ V)).reducedSingularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k M q
  have : Epi π := hstep.2.1
  have hker : ∀ y, δ y = 0 ↔ π y = 0 := fun y ↦ by
    rw [hstep.2.2 y]
    exact ⟨fun h ↦ (ShortComplex.moduleCat_exact_iff _).1
        (TopCat.singularCohomologyMayerVietoris_exact₃ (X := TopCat.of Q)
          (𝟙_ (ModuleCat.{w} k)) k M hU hVt hcov (q + (m + 1)) (q + (m + 2)) (by omega)) y h,
      fun ⟨z, hz⟩ ↦ by
        rw [← hz, ← ConcreteCategory.comp_apply]
        exact ConcreteCategory.congr_hom
          (TopCat.singularCohomologyMayerVietorisFromBiprod_δ (X := TopCat.of Q)
            (𝟙_ (ModuleCat.{w} k)) k M hU hVt hcov (q + (m + 1)) (q + (m + 2)) (by omega)) z⟩
  have hiV := isIso_reducedSingularCohomologyMap_inter_right_of_contractible
    (𝟙_ (ModuleCat.{w} k)) k M hK hV hKV q
  exact isoOfSameKer δ π hker ≪≫
    (@asIso _ _ _ _ (TopCat.reducedSingularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
      (M := M) (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : Kᶜ ∩ V ⊆ V))) q)
      hiV).symm ≪≫
    ((strongDeformationRetractHomotopyEquiv hKV H h0 h1 hfix).reducedSingularCohomologyIso
      (𝟙_ (ModuleCat.{w} k)) k M q).symm

/-- `k`-linear equivalence form of `collapsedProdCohomologyShiftIso`. -/
public def collapsedProdCohomologyShiftEquiv (q : ℕ) (hVKne : (Kᶜ ∩ V).Nonempty) :
    (TopCat.of (CollapsedProd B (TopCat.sphere.{w} (m + 1)) K)).singularCohomology
        (𝟙_ (ModuleCat.{w} k)) k M (q + (m + 2)) ≃ₗ[k]
      (TopCat.of ↥K).reducedSingularCohomology (𝟙_ (ModuleCat.{w} k)) k M q :=
  (collapsedProdCohomologyShiftIso M m hK hV hKV H h0 h1 hfix q hVKne).toLinearEquiv

end AbstractSDR

end AbstractCollapsedBundleCohomology

/-! ### 5. Euclidean `CollapsedSphereBundle d (m + 1) K` -/

section EuclideanCollapsedBundleCohomology

variable {k : Type} [CommRing k] (M : ModuleCat.{0} k)

/-- Canonical homeomorphism transferring `CollapsedSphereBundle d (m + 1) K` (fiber `unitSphere`)
to `CollapsedProd (closedDisk d) (TopCat.sphere.{0} (m + 1)) (Subtype.val ⁻¹' K)`. -/
public def collapsedSphereBundleHomeoTopCatSphere (d m : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) :
    CollapsedSphereBundle d (m + 1) K ≃ₜ
      CollapsedProd (closedDisk d) (TopCat.sphere.{0} (m + 1)) (Subtype.val ⁻¹' K) :=
  CollapsedProd.congr (Homeomorph.refl _) Homeomorph.ulift.symm (fun _ ↦ Iff.rfl)

private def preimageDiskHomeo {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKsub : K ⊆ unitSphere d) :
    ↥(Subtype.val ⁻¹' K : Set (closedDisk d)) ≃ₜ ↥K where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, mem_closedBall_zero_iff.2 (mem_sphere_zero_iff_norm.1 (hKsub y.2)).le⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

section EuclideanSDR

variable (d : ℕ) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K)
  (hKsub : K ⊆ unitSphere d) (hKne : K.Nonempty) {V : Set (closedDisk d)} (hV : IsOpen V)
  (hKV : (Subtype.val ⁻¹' K : Set (closedDisk d)) ⊆ V) (H : C(I × ↥V, ↥V))
  (h0 : ∀ x : ↥V, H (0, x) = x)
  (h1 : ∀ x : ↥V, (H (1, x) : closedDisk d) ∈ (Subtype.val ⁻¹' K : Set (closedDisk d)))
  (hfix : ∀ (t : I) (x : ↥V),
    (x : closedDisk d) ∈ (Subtype.val ⁻¹' K : Set (closedDisk d)) → H (t, x) = x)
include hK hKsub hKne hV hKV H h0 h1 hfix

/-- **Low-degree vanishing for `CollapsedSphereBundle d (m + 1) K`**: if `K ⊆ unitSphere d` is
nonempty and closed and admits an open neighborhood `V ⊆ closedDisk d` strongly deformation
retracting onto `K`, then `H̃ⁿ((D^d × S^{m+1}) / ~_K; M) = 0` for all `n ≤ m + 1`. -/
public theorem isZero_reducedSingularCohomology_collapsedSphereBundle_of_le (m : ℕ)
    {n : ℕ} (hn : n ≤ m + 1) :
    IsZero ((TopCat.of (CollapsedSphereBundle d (m + 1) K)).reducedSingularCohomology
      (𝟙_ (ModuleCat.{0} k)) k M n) := by
  let _ := contractibleSpace_closedDisk d
  let _ := contractibleSpace_closedDisk_compl_preimage hKsub
  exact (isZero_reducedSingularCohomology_collapsedProd_of_le (B := closedDisk d) M m
    (hK.preimage continuous_subtype_val) hV hKV H h0 h1 hfix
    (closedDisk_sdiff_nonempty_of_isOpen_nbhd hKsub hKne hV hKV) hn).of_iso
    ((collapsedSphereBundleHomeoTopCatSphere d m K).toHomotopyEquiv.reducedSingularCohomologyIso
      (𝟙_ (ModuleCat.{0} k)) k M n).symm

/-- **Degree-shift theorem for `CollapsedSphereBundle d (m + 1) K`**: for every `q : ℕ`,
`H^{q + (m + 2)}((D^d × S^{m+1}) / ~_K; M) ≅ H̃^q(K; M)`. -/
public def collapsedSphereBundleCohomologyShiftIso (m q : ℕ) :
    (TopCat.of (CollapsedSphereBundle d (m + 1) K)).singularCohomology
        (𝟙_ (ModuleCat.{0} k)) k M (q + (m + 2)) ≅
      (TopCat.of ↥K).reducedSingularCohomology (𝟙_ (ModuleCat.{0} k)) k M q :=
  let _ := contractibleSpace_closedDisk d
  let _ := contractibleSpace_closedDisk_compl_preimage hKsub
  ((collapsedSphereBundleHomeoTopCatSphere d m K).symm.toHomotopyEquiv
    |>.reducedSingularCohomologyIso (𝟙_ (ModuleCat.{0} k)) k M (q + (m + 2))) ≪≫
  collapsedProdCohomologyShiftIso (B := closedDisk d) M m (hK.preimage continuous_subtype_val)
    hV hKV H h0 h1 hfix q (closedDisk_sdiff_nonempty_of_isOpen_nbhd hKsub hKne hV hKV) ≪≫
  ((preimageDiskHomeo hKsub).toHomotopyEquiv.reducedSingularCohomologyIso
    (𝟙_ (ModuleCat.{0} k)) k M q).symm

/-- `k`-linear equivalence form of `collapsedSphereBundleCohomologyShiftIso`. -/
public def collapsedSphereBundleCohomologyShiftEquiv (m q : ℕ) :
    (TopCat.of (CollapsedSphereBundle d (m + 1) K)).singularCohomology
        (𝟙_ (ModuleCat.{0} k)) k M (q + (m + 2)) ≃ₗ[k]
      (TopCat.of ↥K).reducedSingularCohomology (𝟙_ (ModuleCat.{0} k)) k M q :=
  (collapsedSphereBundleCohomologyShiftIso M d hK hKsub hKne hV hKV H h0 h1 hfix m q).toLinearEquiv

end EuclideanSDR

end EuclideanCollapsedBundleCohomology

/-! ### 6. Finite path-component `H̃⁰` formula, full-boundary collapse, and `K = ∅` sharpness -/

section Witnesses

private lemma fullBoundaryOpen (d : ℕ) :
    IsOpen ({x : closedDisk (d + 1) | (x : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0}) :=
  isOpen_ne.preimage continuous_subtype_val

private lemma fullBoundarySubset (d : ℕ) :
    (Subtype.val ⁻¹' unitSphere (d + 1) : Set (closedDisk (d + 1))) ⊆
      {x : closedDisk (d + 1) | (x : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0} :=
  fun x hx h0 ↦ by
    have hn : ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    rw [h0, norm_zero] at hn; norm_num at hn

/-- If `X` has `c + 1` path-connected components (`ZerothHomotopy X ≃ Fin (c + 1)`), then
`H̃⁰(X; M) ≃ₗ[k] (Fin c → M)`. -/
public def reducedSingularCohomologyZeroFinEquiv {k : Type w} [CommRing k] (M : ModuleCat.{w} k)
    {X : TopCat.{w}} {c : ℕ} (e : ZerothHomotopy X ≃ Fin (c + 1)) :
    X.reducedSingularCohomology (𝟙_ (ModuleCat.{w} k)) k M 0 ≃ₗ[k] (Fin c → M) := by
  classical
  have : Nonempty X := (e.symm 0).inductionOn (fun x ↦ ⟨x⟩)
  let x₀ : X := Classical.arbitrary X
  let i₀ : Fin (c + 1) := e (ZerothHomotopy.mk x₀)
  have hcard : Fintype.card {j : Fin (c + 1) // j ≠ i₀} = c := by
    change Fintype.card {j : Fin (c + 1) // ¬ j = i₀} = c
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
  let eSub : {a : ZerothHomotopy X // a ≠ ZerothHomotopy.mk x₀} ≃ Fin c :=
    (e.subtypeEquiv (fun _ ↦ by simp [i₀])).trans (Fintype.equivFinOfCardEq hcard)
  let eHom : (𝟙_ (ModuleCat.{w} k) ⟶ M) ≃ₗ[k] M :=
    ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k M)
  exact (reducedSingularCohomology₀Equiv (𝟙_ (ModuleCat.{w} k)) k M x₀).trans
    ((LinearEquiv.funCongrLeft k (𝟙_ (ModuleCat.{w} k) ⟶ M) eSub.symm).trans
      (LinearEquiv.piCongrRight fun _ ↦ eHom))

/-- Degree `m + 2` cohomology of a collapsed sphere bundle whose collapsed locus `K` has `c + 1`
path-connected components: `H^{m+2}((D^d × S^{m+1}) / ~_K; M) ≃ₗ[k] (Fin c → M)`. -/
public def collapsedSphereBundleCohomologyShiftFinEquiv {k : Type} [CommRing k]
    (M : ModuleCat.{0} k) (d m c : ℕ) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K)
    (hKsub : K ⊆ unitSphere d) (hKne : K.Nonempty) {V : Set (closedDisk d)} (hV : IsOpen V)
    (hKV : (Subtype.val ⁻¹' K : Set (closedDisk d)) ⊆ V) (H : C(I × ↥V, ↥V))
    (h0 : ∀ x : ↥V, H (0, x) = x)
    (h1 : ∀ x : ↥V, (H (1, x) : closedDisk d) ∈ (Subtype.val ⁻¹' K : Set (closedDisk d)))
    (hfix : ∀ (t : I) (x : ↥V),
      (x : closedDisk d) ∈ (Subtype.val ⁻¹' K : Set (closedDisk d)) → H (t, x) = x)
    (eπ : ZerothHomotopy (TopCat.of ↥K) ≃ Fin (c + 1)) :
    (TopCat.of (CollapsedSphereBundle d (m + 1) K)).singularCohomology
        (𝟙_ (ModuleCat.{0} k)) k M (m + 2) ≃ₗ[k] (Fin c → M) :=
  (cohomologyDegIso (X := TopCat.of (CollapsedSphereBundle d (m + 1) K))
    (zero_add (m + 2)).symm).toLinearEquiv.trans
    ((collapsedSphereBundleCohomologyShiftEquiv M d hK hKsub hKne hV hKV H h0 h1 hfix m 0).trans
      (reducedSingularCohomologyZeroFinEquiv M eπ))

/-- **Full boundary collapse (`K = S^d`, `d + 1 ≥ 1`)**: for every `q : ℕ`,
`H^{q + m + 2}((D^{d+1} × S^{m+1}) / ~_{S^d}; M) ≃ₗ[k] H̃^q(S^d; M)`. -/
public def collapsedSphereBundleFullCohomologyShiftEquiv {k : Type} [CommRing k]
    (M : ModuleCat.{0} k) (d m q : ℕ) :
    (TopCat.of (CollapsedSphereBundle (d + 1) (m + 1) (unitSphere (d + 1)))).singularCohomology
        (𝟙_ (ModuleCat.{0} k)) k M (q + (m + 2)) ≃ₗ[k]
      (TopCat.of ↥(unitSphere (d + 1))).reducedSingularCohomology (𝟙_ (ModuleCat.{0} k)) k M q :=
  collapsedSphereBundleCohomologyShiftEquiv M (d + 1) isClosed_sphere subset_rfl
    ⟨(unitSphereBasepoint d).1, (unitSphereBasepoint d).2⟩ (fullBoundaryOpen d)
    (fullBoundarySubset d) (fullBoundaryStrongDeformationRetract (d + 1))
    (fullBoundaryStrongDeformationRetract_zero (d + 1))
    (fullBoundaryStrongDeformationRetract_one (d + 1))
    (fullBoundaryStrongDeformationRetract_fixed (d + 1)) m q

/-- **Empty collapse (`K = ∅`)**: without collapsing,
`CollapsedSphereBundle d (m + 1) ∅ ≃ₜ D^d × S^{m+1}`, so its `(m + 1)`-st cohomology is `M`. -/
public def collapsedSphereBundleEmptyTopCohomologyEquiv {k : Type} [CommRing k]
    (M : ModuleCat.{0} k) (d m : ℕ) :
    (TopCat.of (CollapsedSphereBundle d (m + 1) ∅)).singularCohomology
        (𝟙_ (ModuleCat.{0} k)) k M (m + 1) ≃ₗ[k] M :=
  let _ := contractibleSpace_closedDisk d
  let eEmpty : CollapsedSphereBundle d (m + 1) ∅ ≃ₜ
      TopCat.sphere.{0} (m + 1) × ↥(closedDisk d) :=
    CollapsedProd.homeomorphProdOfEmpty.trans
      ((Homeomorph.prodComm _ _).trans
        (Homeomorph.ulift.symm.prodCongr (Homeomorph.refl _)))
  (eEmpty.symm.toHomotopyEquiv.reducedSingularCohomologyIso
    (𝟙_ (ModuleCat.{0} k)) k M (m + 1)).toLinearEquiv.trans
    (singularCohomologySphereProdContractibleTopEquiv M (TopCat.of ↥(closedDisk d)) m)

/-- **Sharpness of `K.Nonempty`**: at `K = ∅`, `H^{m+1}(CollapsedSphereBundle d (m + 1) ∅; M) ≅ M`
does not vanish whenever `M` is nontrivial. -/
public theorem not_isZero_singularCohomology_collapsedSphereBundle_empty_top
    {k : Type} [CommRing k] (M : ModuleCat.{0} k) [Nontrivial M] (d m : ℕ) :
    ¬ IsZero ((TopCat.of (CollapsedSphereBundle d (m + 1) ∅)).singularCohomology
      (𝟙_ (ModuleCat.{0} k)) k M (m + 1)) := fun hz ↦ by
  have hsub := ModuleCat.subsingleton_of_isZero hz
  let e := collapsedSphereBundleEmptyTopCohomologyEquiv M d m
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact hxy (e.symm.injective (hsub.elim (e.symm x) (e.symm y)))

/-! #### Non-vacuity sanity checks (private) -/

example :
    Nontrivial ((TopCat.of (CollapsedSphereBundle 2 2 (unitSphere 2))).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 4) := by
  let eS1 : ↥(unitSphere 2) ≃ₜ TopCat.sphere.{0} 1 := Homeomorph.ulift.symm
  let e : (TopCat.of (CollapsedSphereBundle 2 2 (unitSphere 2))).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 4 ≃ₗ[ℤ] ℤ :=
    (cohomologyDegIso (X := TopCat.of (CollapsedSphereBundle 2 2 (unitSphere 2)))
      (show (4 : ℕ) = 1 + (1 + 2) by omega)).toLinearEquiv.trans
      ((collapsedSphereBundleFullCohomologyShiftEquiv (𝟙_ (ModuleCat.{0} ℤ)) 1 1 1).trans
        ((eS1.symm.toHomotopyEquiv.reducedSingularCohomologyIso
          (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1).toLinearEquiv.trans
          (singularCohomologyTopCatSphereEquiv ℤ _ 0)))
  exact ⟨e.symm 0, e.symm 1, fun h ↦ zero_ne_one (α := ℤ) (e.symm.injective h)⟩

end Witnesses

end PaperLib
end
