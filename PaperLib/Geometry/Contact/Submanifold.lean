module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Contact.Contactomorphism
public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Contact.Symplectization.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic

/-!
# Symplectization of Submanifolds, Contact Submanifolds, and Transverse Curves

This module develops the linear and manifold theory connecting isotropic, Legendrian, and contact
submanifolds of a cooriented contact manifold `(M, α)` with conic submanifolds of its
symplectization `(ℝ × M, d(eᵗ α))` and with positively transverse curves:

- **Linear symplectization of subspaces and linear contact subspaces** (`namespace Module.Dual`):
  characterization of conic subspaces `K × W ⊆ K × V` on which `a.symplectizationForm B` vanishes,
  bundling of `IsContact.symplectizationSymplecticForm` as a `TauCeti.SymplecticForm (ℝ × V)`,
  isotropic and Lagrangian criteria for `ℝ × W`, the algebraic contact criterion
  `isContact_comp_compl₁₂_iff` for injective linear maps `L : U →ₗ[K] V`, and the Reeb tangency
  criterion `IsContact.map_reebVector_comp_compl₁₂_eq_iff`.
- **Symplectization cone lifts of isotropic and Legendrian maps** (`namespace TauCeti` and
  `namespace TauCeti.SmoothForm`): the cone lift `symplectizationConeMap f = Prod.map id f`,
  naturality `mpullback_symplectizationConeMap_symplectization`, equivalence between horizontal
  maps for `ker α` and conic isotropic maps into `(ℝ × M, d(eᵗ α))`, and equivalences between
  Legendrian immersions/embeddings into `(M, ker α)` and conic Lagrangian (and exact Lagrangian)
  immersions/embeddings into `(ℝ × M, d(eᵗ α))`.
- **Contact submanifolds and positively transverse curves** (`namespace TauCeti.SmoothForm` and
  `namespace Diffeomorph`): the pullback contact-form criterion
  `isContactForm_mpullback_iff_of_injective_mfderiv` and Reeb pushforward equivalence
  `IsContactForm.mfderiv_reebVectorField_mpullback_eq_iff`, the predicate `IsPosTransverseCurve`,
  Reeb integral curve transversality and action `pathIntegral α.1 γ a b = b - a`, and invariance
  under positive-derivative reparametrizations, positive rescalings, and coorientation-preserving
  contactomorphisms.
- **Standard contact `ℝ³` witnesses** (`namespace TauCeti`): explicit `[Nontrivial]` Legendrian /
  conic-Lagrangian / non-transverse witnesses along the `x`-axis `t ↦ (t, 0, 0)` and Reeb /
  positively-transverse / contact-submanifold / non-horizontal witnesses along the `z`-axis
  `t ↦ (0, 0, t)` for `standardContactForm` (`dz - x dy`).

## Main declarations

- `Module.Dual.symplectizationForm_eq_zero_on_prod_iff`,
  `Module.Dual.IsContact.symplectizationSymplecticForm`,
  `Module.Dual.IsContact.isIsotropic_symplectizationSymplecticForm_prod_iff`,
  `Module.Dual.IsContact.isLagrangian_symplectizationSymplecticForm_prod_iff`.
- `Module.Dual.isContact_comp_compl₁₂_iff`,
  `Module.Dual.IsContact.injective_of_comp_compl₁₂`,
  `Module.Dual.IsContact.map_reebVector_comp_compl₁₂_eq_iff`.
- `TauCeti.symplectizationConeMap`,
  `TauCeti.SmoothForm.mpullback_symplectizationConeMap_symplectization`,
  `TauCeti.SmoothForm.IsContactForm.isIsotropicMap_symplectizationConeMap_iff`,
  `TauCeti.SmoothForm.IsContactForm.isLegendrianImmersion_iff_isLagrangianImmersion_cone`,
  `TauCeti.SmoothForm.IsContactForm.isExactLagrangianMap_symplectizationConeMap`,
  `TauCeti.SmoothForm.IsContactForm.isLegendrianEmbedding_iff_isLagrangianEmbedding_cone`.
- `TauCeti.SmoothForm.isContactForm_mpullback_iff_of_injective_mfderiv`,
  `TauCeti.SmoothForm.IsContactForm.mfderiv_reebVectorField_mpullback_eq_iff`,
  `TauCeti.SmoothForm.IsPosTransverseCurve`,
  `TauCeti.SmoothForm.IsContactForm.isPosTransverseCurve_of_isMIntegralCurve`,
  `TauCeti.SmoothForm.IsContactForm.pathIntegral_of_isMIntegralCurve`.
-/

public section

noncomputable section

open Module Manifold Set
open scoped ContDiff Manifold Topology

/-! ### 1. Linear symplectization of subspaces and linear contact subspaces -/

namespace Module.Dual

section SymplectizationSubspaces

section CommRing

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- The symplectization bilinear form `((s, v), (t, w)) ↦ s * a w - t * a v + B v w` vanishes
identically on the conic product `(⊤ : Submodule K K).prod W` if and only if `W ≤ ker a` and `B`
vanishes identically on `W × W`. -/
theorem symplectizationForm_eq_zero_on_prod_iff {a : Module.Dual K V}
    {B : LinearMap.BilinForm K V} {W : Submodule K V} :
    (∀ p ∈ (⊤ : Submodule K K).prod W, ∀ q ∈ (⊤ : Submodule K K).prod W,
      a.symplectizationForm B p q = 0) ↔
      W ≤ LinearMap.ker a ∧ ∀ v ∈ W, ∀ w ∈ W, B v w = 0 := by
  refine ⟨fun h ↦ ⟨fun w hw ↦ ?_, fun v hv w hw ↦ ?_⟩, fun ⟨hker, hB⟩ p hp q hq ↦ ?_⟩
  · have h1 := h (1, 0) ⟨Submodule.mem_top, W.zero_mem⟩ (0, w) ⟨Submodule.mem_top, hw⟩
    simpa [LinearMap.mem_ker] using h1
  · have h2 := h (0, v) ⟨Submodule.mem_top, hv⟩ (0, w) ⟨Submodule.mem_top, hw⟩
    simpa using h2
  · have hpW : a p.2 = 0 := LinearMap.mem_ker.mp (hker hp.2)
    have hqW : a q.2 = 0 := LinearMap.mem_ker.mp (hker hq.2)
    simp [hpW, hqW, hB p.2 hp.2 q.2 hq.2]

end CommRing

section RealSymplectic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {a : Module.Dual ℝ V} {B : LinearMap.BilinForm ℝ V}

/-- The bundled linear symplectic form on `ℝ × V` associated to a real contact covector `a` and an
alternating bilinear form `B`. -/
def IsContact.symplectizationSymplecticForm (ha : a.IsContact B) (hB : B.IsAlt) :
    TauCeti.SymplecticForm (ℝ × V) where
  toBilinForm := a.symplectizationForm B
  isAlt := isAlt_symplectizationForm hB
  nondegenerate := isContact_iff_nondegenerate_symplectizationForm.mp ha

/-- Definitional unfolding of `Module.Dual.IsContact.symplectizationSymplecticForm`. -/
theorem IsContact.symplectizationSymplecticForm_def (ha : a.IsContact B) (hB : B.IsAlt) :
    ha.symplectizationSymplecticForm hB =
      ⟨a.symplectizationForm B, isAlt_symplectizationForm hB,
        isContact_iff_nondegenerate_symplectizationForm.mp ha⟩ :=
  (rfl)

/-- The underlying bilinear form of `ha.symplectizationSymplecticForm hB` is
`a.symplectizationForm B`. -/
theorem IsContact.symplectizationSymplecticForm_toBilinForm (ha : a.IsContact B) (hB : B.IsAlt) :
    (ha.symplectizationSymplecticForm hB).toBilinForm = a.symplectizationForm B :=
  (rfl)

/-- Evaluation formula for `ha.symplectizationSymplecticForm hB` on pairs in `ℝ × V`. -/
@[simp, grind =]
theorem IsContact.symplectizationSymplecticForm_apply (ha : a.IsContact B) (hB : B.IsAlt)
    (p q : ℝ × V) :
    ha.symplectizationSymplecticForm hB p q = p.1 * a q.2 - q.1 * a p.2 + B p.2 q.2 := by
  change a.symplectizationForm B p q = _
  exact symplectizationForm_apply p q

/-- For a contact covector `a` and alternating bilinear form `B` on a real module `V`, the conic
subspace `ℝ × W` is isotropic for `ha.symplectizationSymplecticForm hB` if and only if `W ≤ ker a`
and `B` vanishes on `W × W`. -/
theorem IsContact.isIsotropic_symplectizationSymplecticForm_prod_iff (ha : a.IsContact B)
    (hB : B.IsAlt) {W : Submodule ℝ V} :
    (ha.symplectizationSymplecticForm hB).IsIsotropic ((⊤ : Submodule ℝ ℝ).prod W) ↔
      W ≤ LinearMap.ker a ∧ ∀ v ∈ W, ∀ w ∈ W, B v w = 0 := by
  rw [TauCeti.SymplecticForm.isIsotropic_iff]
  exact symplectizationForm_eq_zero_on_prod_iff

/-- On a finite-dimensional real vector space `V`, the conic subspace `ℝ × W` is Lagrangian for
`ha.symplectizationSymplecticForm hB` if and only if `W ≤ ker a`, `B` vanishes on `W × W`, and
`2 * finrank ℝ W + 1 = finrank ℝ V`. -/
theorem IsContact.isLagrangian_symplectizationSymplecticForm_prod_iff [FiniteDimensional ℝ V]
    (ha : a.IsContact B) (hB : B.IsAlt) {W : Submodule ℝ V} :
    (ha.symplectizationSymplecticForm hB).IsLagrangian ((⊤ : Submodule ℝ ℝ).prod W) ↔
      W ≤ LinearMap.ker a ∧ (∀ v ∈ W, ∀ w ∈ W, B v w = 0) ∧
        2 * finrank ℝ W + 1 = finrank ℝ V := by
  have hprod_dim : finrank ℝ ↥((⊤ : Submodule ℝ ℝ).prod W) = 1 + finrank ℝ W := by
    rw [LinearEquiv.finrank_eq (Submodule.prodEquiv (⊤ : Submodule ℝ ℝ) W),
      Module.finrank_prod, finrank_top, Module.finrank_self]
  have hamb_dim : finrank ℝ (ℝ × V) = 1 + finrank ℝ V := by
    rw [Module.finrank_prod, Module.finrank_self]
  refine ⟨fun hL ↦ ?_, fun ⟨hWa, hWB, hdim⟩ ↦ ?_⟩
  · obtain ⟨hWa, hWB⟩ :=
      (ha.isIsotropic_symplectizationSymplecticForm_prod_iff hB).mp hL.isIsotropic
    have h2 := hL.two_mul_finrank
    rw [hprod_dim, hamb_dim] at h2
    exact ⟨hWa, hWB, by omega⟩
  · refine ((ha.isIsotropic_symplectizationSymplecticForm_prod_iff hB).mpr
      ⟨hWa, hWB⟩).isLagrangian_of_finrank ?_
    rw [hprod_dim, hamb_dim]
    omega

end RealSymplectic

end SymplectizationSubspaces

section LinearContactSubspaces

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  {L : U →ₗ[K] V} {a : Module.Dual K V} {B : LinearMap.BilinForm K V}

/-- If a pulled-back covector `a ∘ₗ L` is contact for the pulled-back bilinear form
`B.compl₁₂ L L`, then `L` is injective: any vector of `ker L` lies in `ker (a ∘ₗ L)` and is
radical for `B.compl₁₂ L L`. -/
theorem IsContact.injective_of_comp_compl₁₂ (haL : IsContact (a ∘ₗ L) (B.compl₁₂ L L)) :
    Function.Injective L := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have hu_ker : u ∈ LinearMap.ker (a ∘ₗ L) := by simp [LinearMap.mem_ker, hu]
  exact congrArg Subtype.val <| haL.nondegenerate_restrict.1 ⟨u, hu_ker⟩ fun w ↦ by
    simp [LinearMap.BilinForm.restrict_apply, hu]

/-- For an injective linear map `L : U →ₗ[K] V`, the pulled-back covector `a ∘ₗ L` is contact for
the pulled-back bilinear form `B.compl₁₂ L L` if and only if `range L` is not contained in `ker a`
and `B` restricts nondegenerately to `range L ⊓ ker a`. -/
theorem isContact_comp_compl₁₂_iff (hL : Function.Injective L) :
    IsContact (a ∘ₗ L) (B.compl₁₂ L L) ↔
      ¬ LinearMap.range L ≤ LinearMap.ker a ∧
        (B.restrict (LinearMap.range L ⊓ LinearMap.ker a)).Nondegenerate := by
  have hne : a ∘ₗ L ≠ 0 ↔ ¬ LinearMap.range L ≤ LinearMap.ker a := by
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rintro _ ⟨u, rfl⟩
      simpa [LinearMap.mem_ker] using LinearMap.congr_fun h u
    · ext u
      exact LinearMap.mem_ker.mp (h ⟨u, rfl⟩)
  have hmap : (LinearMap.ker (a ∘ₗ L)).map L = LinearMap.range L ⊓ LinearMap.ker a := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mem_inf,
      LinearMap.mem_range]
    exact ⟨fun ⟨u, hu, huv⟩ ↦ ⟨⟨u, huv⟩, huv ▸ hu⟩,
      fun ⟨⟨u, huv⟩, hv⟩ ↦ ⟨u, huv.symm ▸ hv, huv⟩⟩
  let e : LinearMap.ker (a ∘ₗ L) ≃ₗ[K] ↥(LinearMap.range L ⊓ LinearMap.ker a) :=
    (Submodule.equivMapOfInjective L hL (LinearMap.ker (a ∘ₗ L))).trans
      (LinearEquiv.ofEq _ _ hmap)
  have hrestrict : LinearMap.BilinForm.restrict (B.compl₁₂ L L) (LinearMap.ker (a ∘ₗ L)) =
      LinearMap.BilinForm.congr e.symm (B.restrict (LinearMap.range L ⊓ LinearMap.ker a)) := by
    ext u w
    simp [e, LinearMap.BilinForm.congr_apply, LinearMap.BilinForm.restrict_apply]
  rw [isContact_def, hne, hrestrict, LinearMap.BilinForm.nondegenerate_congr_iff]

/-- When `V` is finite-dimensional, `a` is contact for `B`, and `a ∘ₗ L` is contact for
`B.compl₁₂ L L`, the Reeb vector of `(a ∘ₗ L, B.compl₁₂ L L)` maps under `L` to the Reeb vector of
`(a, B)` if and only if the ambient Reeb vector lies in `range L`. -/
theorem IsContact.map_reebVector_comp_compl₁₂_eq_iff [FiniteDimensional K V]
    (ha : a.IsContact B) (haL : IsContact (a ∘ₗ L) (B.compl₁₂ L L)) :
    L (reebVector (a ∘ₗ L) (B.compl₁₂ L L)) = a.reebVector B ↔
      a.reebVector B ∈ LinearMap.range L := by
  have : FiniteDimensional K U := .of_injective L haL.injective_of_comp_compl₁₂
  refine ⟨fun h ↦ ⟨_, h⟩, ?_⟩
  rintro ⟨u₀, hu₀⟩
  have hu₀_eq : u₀ = reebVector (a ∘ₗ L) (B.compl₁₂ L L) := by
    refine haL.eq_reebVector_iff.mpr ⟨?_, fun w hw ↦ ?_⟩
    · simp [hu₀, ha.apply_reebVector]
    · simp only [LinearMap.comp_apply] at hw
      simp [LinearMap.compl₁₂_apply, hu₀, ha.apply_reebVector_of_apply_eq_zero hw]
  rw [← hu₀_eq, hu₀]

end LinearContactSubspaces

end Module.Dual

/-! ### 2. Symplectization cone lift and isotropic / Legendrian correspondence -/

namespace TauCeti

section ConeMapBasic

variable {M N P : Type*}

/-- The **symplectization cone lift** `(t, y) ↦ (t, f y)` of a map `f : N → M` to a map
`ℝ × N → ℝ × M`. -/
def symplectizationConeMap (f : N → M) : ℝ × N → ℝ × M :=
  Prod.map id f

/-- Definitional unfolding of `TauCeti.symplectizationConeMap`. -/
theorem symplectizationConeMap_def (f : N → M) :
    symplectizationConeMap f = Prod.map id f :=
  (rfl)

/-- Evaluation of the symplectization cone lift: `symplectizationConeMap f (t, y) = (t, f y)`. -/
@[simp, grind =]
theorem symplectizationConeMap_apply (f : N → M) (p : ℝ × N) :
    symplectizationConeMap f p = (p.1, f p.2) :=
  (rfl)

/-- The symplectization cone lift of the identity map is the identity map. -/
@[simp]
theorem symplectizationConeMap_id :
    symplectizationConeMap (@id M) = id :=
  Prod.map_id

/-- The symplectization cone lift is functorial with respect to map composition. -/
theorem symplectizationConeMap_comp (g : M → P) (f : N → M) :
    symplectizationConeMap (g ∘ f) = symplectizationConeMap g ∘ symplectizationConeMap f :=
  (rfl)

end ConeMapBasic

section ConeMapManifold

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- The symplectization cone lift of a `C^n` map is `C^n`. -/
theorem _root_.ContMDiff.symplectizationConeMap {n : WithTop ℕ∞} {f : N → M}
    (hf : ContMDiff J I n f) :
    ContMDiff (𝓘(ℝ).prod J) (𝓘(ℝ).prod I) n (symplectizationConeMap f) :=
  contMDiff_id.prodMap hf

/-- The symplectization cone lift `symplectizationConeMap f` is `C^n` if and only if `f` is
`C^n`. -/
@[simp]
theorem contMDiff_symplectizationConeMap_iff {n : WithTop ℕ∞} {f : N → M} :
    ContMDiff (𝓘(ℝ).prod J) (𝓘(ℝ).prod I) n (symplectizationConeMap f) ↔ ContMDiff J I n f :=
  ⟨fun h ↦ contMDiff_snd.comp (h.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)),
    ContMDiff.symplectizationConeMap⟩

/-- The symplectization cone lift `symplectizationConeMap f` is a topological embedding if and only
if `f` is a topological embedding. -/
@[simp]
theorem isEmbedding_symplectizationConeMap_iff {f : N → M} :
    Topology.IsEmbedding (symplectizationConeMap f) ↔ Topology.IsEmbedding f := by
  refine ⟨fun h ↦ ?_, fun hf ↦ Topology.IsEmbedding.id.prodMap hf⟩
  exact (Topology.IsEmbedding.of_comp_iff (isEmbedding_prodMkRight (0 : ℝ))).mp
    (h.comp (isEmbedding_prodMkRight (0 : ℝ)))

/-- Between boundaryless smooth manifolds with finite-dimensional target model, the symplectization
cone lift `symplectizationConeMap f` is a smooth immersion if and only if `f` is a smooth
immersion. -/
theorem isImmersion_symplectizationConeMap_iff [FiniteDimensional ℝ E]
    [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N] {f : N → M} :
    Manifold.IsImmersion (𝓘(ℝ).prod J) (𝓘(ℝ).prod I) ∞ (symplectizationConeMap f) ↔
      Manifold.IsImmersion J I ∞ f := by
  refine ⟨fun h ↦ ?_, fun hf ↦ Manifold.IsImmersion.id.prodMap hf⟩
  have hf : ContMDiff J I ∞ f := contMDiff_symplectizationConeMap_iff.mp h.contMDiff
  refine hf.isImmersion_of_injective_mfderiv (by simp) fun y u v huv ↦ ?_
  have hinj := h.mfderiv_injective (by simp) ((0 : ℝ), y)
  have hd : mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod I) (Prod.map id f) ((0 : ℝ), y) =
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) id (0 : ℝ)).prodMap (mfderiv J I f y) :=
    mfderiv_prodMap mdifferentiableAt_id (hf.mdifferentiableAt (by simp))
  have heq : mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod I) (symplectizationConeMap f) ((0 : ℝ), y)
      ((0 : TangentSpace 𝓘(ℝ) (0 : ℝ)), u) =
      mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod I) (symplectizationConeMap f) ((0 : ℝ), y)
        ((0 : TangentSpace 𝓘(ℝ) (0 : ℝ)), v) := by
    rw [symplectizationConeMap_def, hd]
    exact Prod.ext rfl huv
  exact congrArg Prod.snd (hinj heq)

end ConeMapManifold

namespace SmoothForm

section SymplectizationPullback

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- The symplectization one-form of the zero one-form is zero. -/
@[simp]
theorem symplectization_zero : (0 : SmoothForm I M ℝ 1).symplectization = 0 := by
  apply Subtype.ext
  funext p
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  rw [hv, symplectization_apply]
  simp

/-- The symplectization one-form `eᵗ α` vanishes identically on `ℝ × M` if and only if `α = 0`. -/
@[simp]
theorem symplectization_eq_zero_iff {α : SmoothForm I M ℝ 1} :
    α.symplectization = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, symplectization_zero]⟩
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  let p : ℝ × M := (0, x)
  let u : TangentSpace (𝓘(ℝ).prod I) p := (Manifold.tangentSpaceProdEquiv p).symm (0, v 0)
  have hp := congrArg (fun θ : SmoothForm (𝓘(ℝ).prod I) (ℝ × M) ℝ 1 ↦ θ.1 p ![u]) h
  rw [symplectization_apply] at hp
  simp only [p, u, ContinuousLinearEquiv.apply_symm_apply, Real.exp_zero, one_mul,
    ZeroMemClass.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero] at hp
  rw [hv]
  simpa using hp

/-- The exterior derivative `d(eᵗ α)` vanishes identically on `ℝ × M` if and only if `α = 0`,
since contracting `d(eᵗ α)` with the Liouville field `∂_t` recovers `eᵗ α`. -/
@[simp]
theorem mextDerivₗ_symplectization_eq_zero_iff {α : SmoothForm I M ℝ 1} :
    mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ symplectization_eq_zero_iff.mp ?_, fun h ↦ by simp [h]⟩
  apply Subtype.ext
  rw [← interior_mextDeriv_symplectization α]
  have hd : mextDeriv α.symplectization.1 = 0 := by
    simpa only [mextDerivₗ_apply, ZeroMemClass.coe_zero] using congrArg Subtype.val h
  rw [hd]
  funext p
  ext v
  simp

/-- Pulling back the symplectization one-form `eᵗ α` along the cone lift `symplectizationConeMap f`
commutes with symplectization: `(id × f)^*(eᵗ α) = eᵗ (f^* α)`. -/
theorem mpullback_symplectizationConeMap_symplectization {f : N → M} (hf : ContMDiff J I ∞ f)
    (α : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback (symplectizationConeMap f) hf.symplectizationConeMap α.symplectization =
      (SmoothForm.mpullback f hf α).symplectization := by
  apply Subtype.ext
  funext p
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  rw [hv, mpullback_symplectization_apply_of_snd_eq hf (f := fun _ ↦ (1 : ℝ))
    (α := SmoothForm.mpullback f hf α) (fun y ↦ (one_smul ℝ _).symm) hf.symplectizationConeMap
    (fun _ ↦ rfl), symplectization_apply, symplectizationConeMap_apply, mul_one]

/-- The cone lift `symplectizationConeMap f` pulls `eᵗ α` back to zero if and only if `f` pulls
`α` back to zero. -/
theorem mpullback_symplectizationConeMap_symplectization_eq_zero_iff {f : N → M}
    (hf : ContMDiff J I ∞ f) (α : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback (symplectizationConeMap f) hf.symplectizationConeMap α.symplectization =
      0 ↔ SmoothForm.mpullback f hf α = 0 := by
  rw [mpullback_symplectizationConeMap_symplectization, symplectization_eq_zero_iff]

/-- The cone lift `symplectizationConeMap f` pulls `eᵗ α` back to zero if and only if `f` is
horizontal for the kernel distribution `ker α`. -/
theorem mpullback_symplectizationConeMap_eq_zero_iff_isHorizontalMap {f : N → M}
    (hf : ContMDiff J I ∞ f) (α : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback (symplectizationConeMap f) hf.symplectizationConeMap α.symplectization =
      0 ↔ IsHorizontalMap J α.kerDistribution f := by
  rw [mpullback_symplectizationConeMap_symplectization_eq_zero_iff hf α,
    isHorizontalMap_kerDistribution_iff_mpullback_eq_zero α hf]

/-- For a contact form `α` on `M` and a smooth map `f : N → M`, the cone lift
`symplectizationConeMap f : ℝ × N → ℝ × M` is isotropic for the symplectization two-form
`d(eᵗ α)` if and only if `f` is horizontal for `ker α`. -/
theorem IsContactForm.isIsotropicMap_symplectizationConeMap_iff {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) {f : N → M} (hf : ContMDiff J I ∞ f) :
    (isNondegenerate_mextDerivₗ_symplectization_iff.2 hα).IsIsotropicMap (𝓘(ℝ).prod J)
      (symplectizationConeMap f) ↔ IsHorizontalMap J α.kerDistribution f := by
  rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero hf.symplectizationConeMap,
    ← mextDerivₗ_mpullback, mpullback_symplectizationConeMap_symplectization,
    mextDerivₗ_symplectization_eq_zero_iff,
    isHorizontalMap_kerDistribution_iff_mpullback_eq_zero α hf]

end SymplectizationPullback

section SymplectizationLegendrian

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Between finite-dimensional boundaryless smooth manifolds, a map `f : N → M` is a Legendrian
immersion for `ker α` of a contact form `α` if and only if its symplectization cone lift
`symplectizationConeMap f : ℝ × N → ℝ × M` is a Lagrangian immersion for `d(eᵗ α)`. -/
theorem IsContactForm.isLegendrianImmersion_iff_isLagrangianImmersion_cone
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) {f : N → M} :
    IsLegendrianImmersion J α.kerDistribution f ↔
      (isNondegenerate_mextDerivₗ_symplectization_iff.2 hα).IsLagrangianImmersion (𝓘(ℝ).prod J)
        (symplectizationConeMap f) := by
  have hdim_iff : 2 * finrank ℝ E' + 1 = finrank ℝ E ↔
      2 * finrank ℝ (ℝ × E') = finrank ℝ (ℝ × E) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
    omega
  refine ⟨fun h ↦ ⟨isImmersion_symplectizationConeMap_iff.mpr h.isImmersion,
      (hα.isIsotropicMap_symplectizationConeMap_iff h.isImmersion.contMDiff).mpr h.isHorizontalMap,
      hdim_iff.mp h.two_mul_finrank_add_one⟩,
    fun h ↦ ?_⟩
  have hf_imm : Manifold.IsImmersion J I ∞ f :=
    isImmersion_symplectizationConeMap_iff.mp h.isImmersion
  have : IsManifold I (1 + 1) M := .of_le (n := ∞) (by simp)
  exact ⟨hα.isContactDistribution_kerDistribution, hf_imm,
    (hα.isIsotropicMap_symplectizationConeMap_iff hf_imm.contMDiff).mp h.isIsotropicMap,
    hdim_iff.mpr h.two_mul_finrank⟩

/-- The symplectization cone lift of any Legendrian immersion `f : N → M` into a cooriented contact
manifold `(M, α)` is an exact Lagrangian map for `(d(eᵗ α), -eᵗ α)` with identically zero
primitive. -/
theorem IsContactForm.isExactLagrangianMap_symplectizationConeMap
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) {f : N → M}
    (hf : IsLegendrianImmersion J α.kerDistribution f) :
    (isNondegenerate_mextDerivₗ_symplectization_iff.2 hα).IsExactLagrangianMap (𝓘(ℝ).prod J)
      (-α.symplectization) (symplectizationConeMap f) (fun _ ↦ 0) := by
  have hL := (hα.isLegendrianImmersion_iff_isLagrangianImmersion_cone).mp hf
  have hcs : ContMDiff J I ∞ f := hf.isImmersion.contMDiff
  have hp : SmoothForm.mpullback (symplectizationConeMap f) hcs.symplectizationConeMap
      (-α.symplectization) = 0 := by
    rw [map_neg, neg_eq_zero,
      mpullback_symplectizationConeMap_eq_zero_iff_isHorizontalMap hcs α]
    exact hf.isHorizontalMap
  refine ⟨hL.isLagrangianMap, contMDiff_const, ?_⟩
  rw [← coe_mpullback _ hcs.symplectizationConeMap, hp, ZeroMemClass.coe_zero]
  exact mextDeriv_ofFunction_zero.symm

/-- On a nonempty finite-dimensional boundaryless source `N`, a map `f : N → M` is a Legendrian
immersion for `ker α` if and only if `f` is a smooth immersion and `symplectizationConeMap f` is an
exact Lagrangian map for `(d(eᵗ α), -eᵗ α)` with zero primitive. -/
theorem IsContactForm.isLegendrianImmersion_iff_isExactLagrangianMap_cone [Nonempty N]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) {f : N → M} :
    IsLegendrianImmersion J α.kerDistribution f ↔
      Manifold.IsImmersion J I ∞ f ∧
        (isNondegenerate_mextDerivₗ_symplectization_iff.2 hα).IsExactLagrangianMap (𝓘(ℝ).prod J)
          (-α.symplectization) (symplectizationConeMap f) (fun _ ↦ 0) := by
  refine ⟨fun h ↦ ⟨h.isImmersion, hα.isExactLagrangianMap_symplectizationConeMap h⟩,
    fun ⟨hf_imm, hexact⟩ ↦ ?_⟩
  rw [hα.isLegendrianImmersion_iff_isLagrangianImmersion_cone,
    SmoothTwoForm.IsNondegenerate.isLagrangianImmersion_iff]
  exact ⟨isImmersion_symplectizationConeMap_iff.mpr hf_imm, hexact.isLagrangianMap⟩

/-- The symplectization cone lift of a Legendrian embedding is a Lagrangian embedding for
`d(eᵗ α)`. -/
theorem IsContactForm.isLagrangianEmbedding_symplectizationConeMap
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) {f : N → M}
    (hf : IsLegendrianEmbedding J α.kerDistribution f) :
    (isNondegenerate_mextDerivₗ_symplectization_iff.2 hα).IsLagrangianEmbedding (𝓘(ℝ).prod J)
      (symplectizationConeMap f) := by
  have hL := (hα.isLegendrianImmersion_iff_isLagrangianImmersion_cone).mp hf.toIsLegendrianImmersion
  exact ⟨hL.isImmersion, isEmbedding_symplectizationConeMap_iff.mpr hf.isEmbedding,
    hL.isLagrangianMap⟩

/-- On a nonempty finite-dimensional boundaryless source `N`, a map `f : N → M` is a Legendrian
embedding for `ker α` of a contact form `α` if and only if `symplectizationConeMap f` is a
Lagrangian embedding for `d(eᵗ α)`. -/
theorem IsContactForm.isLegendrianEmbedding_iff_isLagrangianEmbedding_cone [Nonempty N]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) {f : N → M} :
    IsLegendrianEmbedding J α.kerDistribution f ↔
      (isNondegenerate_mextDerivₗ_symplectization_iff.2 hα).IsLagrangianEmbedding (𝓘(ℝ).prod J)
        (symplectizationConeMap f) := by
  refine ⟨hα.isLagrangianEmbedding_symplectizationConeMap, fun h ↦ ?_⟩
  have hL : IsLegendrianImmersion J α.kerDistribution f :=
    (hα.isLegendrianImmersion_iff_isLagrangianImmersion_cone).mpr h.isLagrangianImmersion
  exact ⟨hL, isEmbedding_symplectizationConeMap_iff.mp h.isEmbedding⟩

end SymplectizationLegendrian

/-! ### 3. Contact submanifolds and positively transverse curves -/

section ContactSubmanifold

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]

private theorem degreeOneEquiv_mpullback_eq_comp {i : N → M} (hi : ContMDiff J I ∞ i)
    (α : SmoothForm I M ℝ 1) (y : N) :
    (degreeOneEquiv (SmoothForm.mpullback i hi α) y : TangentSpace J y →ₗ[ℝ] ℝ) =
      (degreeOneEquiv α (i y) : TangentSpace I (i y) →ₗ[ℝ] ℝ) ∘ₗ (mfderiv J I i y).toLinearMap := by
  refine LinearMap.ext fun u ↦ ?_
  change (degreeOneEquiv (SmoothForm.mpullback i hi α) y : TangentSpace J y →ₗ[ℝ] ℝ) u =
    (degreeOneEquiv α (i y) : TangentSpace I (i y) →ₗ[ℝ] ℝ) (mfderiv J I i y u)
  rw [degreeOneEquiv_coe_apply, degreeOneEquiv_coe_apply, SmoothForm.mpullback_apply]
  congr 1
  ext k
  fin_cases k
  rfl

private theorem bilinFormAt_mextDerivₗ_mpullback_eq_compl₁₂ {i : N → M} (hi : ContMDiff J I ∞ i)
    (α : SmoothForm I M ℝ 1) (y : N) :
    (mextDerivₗ J 1 (SmoothForm.mpullback i hi α)).bilinFormAt y =
      ((mextDerivₗ I 1 α).bilinFormAt (i y)).compl₁₂
        (mfderiv J I i y).toLinearMap (mfderiv J I i y).toLinearMap := by
  refine LinearMap.ext₂ fun u w ↦ ?_
  rw [mextDerivₗ_mpullback, bilinFormAt_apply, eval₂_mpullback, LinearMap.compl₁₂_apply,
    bilinFormAt_apply, ContinuousLinearMap.coe_coe]

/-- For a smooth map `i : N → M` with injective differential at every point, the pulled-back
one-form `i^* α` is a contact form on `N` if and only if at every `y : N` the tangent image
`di_y(T_y N)` is not contained in `ker α_(i y)` and `dα_(i y)` restricts nondegenerately to
`di_y(T_y N) ⊓ ker α_(i y)`. -/
theorem isContactForm_mpullback_iff_of_injective_mfderiv {i : N → M} (hi : ContMDiff J I ∞ i)
    (hinj : ∀ y, Function.Injective (mfderiv J I i y)) (α : SmoothForm I M ℝ 1) :
    (SmoothForm.mpullback i hi α).IsContactForm ↔
      ∀ y, ¬ LinearMap.range (mfderiv J I i y).toLinearMap ≤ α.kerDistribution (i y) ∧
        (((mextDerivₗ I 1 α).bilinFormAt (i y)).restrict
          (LinearMap.range (mfderiv J I i y).toLinearMap ⊓
            α.kerDistribution (i y))).Nondegenerate := by
  rw [isContactForm_def]
  refine forall_congr' fun y ↦ ?_
  rw [degreeOneEquiv_mpullback_eq_comp, bilinFormAt_mextDerivₗ_mpullback_eq_compl₁₂,
    Module.Dual.isContact_comp_compl₁₂_iff (hinj y), ← kerDistribution_def]

private theorem reebVectorField_eq_reebVector {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    [IsManifold I₀ 2 M₀] {β : SmoothForm I₀ M₀ ℝ 1} (hβ : β.IsContactForm) (x : M₀) :
    β.reebVectorField x =
      Module.Dual.reebVector (degreeOneEquiv β x : TangentSpace I₀ x →ₗ[ℝ] ℝ)
        ((mextDerivₗ I₀ 1 β).bilinFormAt x) := by
  have : FiniteDimensional ℝ (TangentSpace I₀ x) := inferInstanceAs (FiniteDimensional ℝ E₀)
  exact (isContactForm_def.mp hβ x).eq_reebVector_iff.mpr
    ⟨by rw [degreeOneEquiv_coe_apply, hβ.apply_reebVectorField],
      fun _ _ ↦ by rw [← mextDeriv_eq_bilinFormAt, hβ.mextDeriv_reebVectorField_left]⟩

/-- When `M` has a finite-dimensional model space and both `α` and `i^* α` are contact forms along
a smooth map `i : N → M`, the differential `di_y` carries the Reeb vector of `i^* α` at `y` to the
Reeb vector of `α` at `i y` if and only if `R_α(i y)` belongs to `di_y(T_y N)`. -/
theorem IsContactForm.mfderiv_reebVectorField_mpullback_eq_iff [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) {i : N → M} (hi : ContMDiff J I ∞ i)
    (hiα : (SmoothForm.mpullback i hi α).IsContactForm) (y : N) :
    mfderiv J I i y ((SmoothForm.mpullback i hi α).reebVectorField y) = α.reebVectorField (i y) ↔
      α.reebVectorField (i y) ∈ LinearMap.range (mfderiv J I i y).toLinearMap := by
  have haL := isContactForm_def.mp hiα y
  rw [degreeOneEquiv_mpullback_eq_comp, bilinFormAt_mextDerivₗ_mpullback_eq_compl₁₂] at haL
  have : FiniteDimensional ℝ (TangentSpace I (i y)) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ E' :=
    .of_injective (mfderiv J I i y).toLinearMap haL.injective_of_comp_compl₁₂
  rw [reebVectorField_eq_reebVector hα (i y), reebVectorField_eq_reebVector hiα y,
    degreeOneEquiv_mpullback_eq_comp, bilinFormAt_mextDerivₗ_mpullback_eq_compl₁₂]
  exact (isContactForm_def.mp hα (i y)).map_reebVector_comp_compl₁₂_eq_iff haL

end ContactSubmanifold

section PosTransverseCurve

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A curve `γ : ℝ → M` is **positively transverse** to `ker α` (with respect to the coorientation
defined by a smooth one-form `α`) if `α(γ'(t)) > 0` at every parameter `t : ℝ`. -/
def IsPosTransverseCurve (α : SmoothForm I M ℝ 1) (γ : ℝ → M) : Prop :=
  ∀ t, 0 < α.1 (γ t) ![Manifold.curveVelocity I γ t]

/-- Pointwise characterization of `IsPosTransverseCurve`. -/
@[simp, grind =]
theorem isPosTransverseCurve_iff {α : SmoothForm I M ℝ 1} {γ : ℝ → M} :
    α.IsPosTransverseCurve γ ↔ ∀ t, 0 < α.1 (γ t) ![Manifold.curveVelocity I γ t] :=
  Iff.rfl

/-- A curve positively transverse to `ker α` has nowhere-vanishing velocity. -/
theorem IsPosTransverseCurve.curveVelocity_ne_zero {α : SmoothForm I M ℝ 1} {γ : ℝ → M}
    (hγ : α.IsPosTransverseCurve γ) (t : ℝ) :
    Manifold.curveVelocity I γ t ≠ 0 := by
  intro h0
  have ht := hγ t
  rw [h0, (α.1 (γ t)).map_coord_zero 0 rfl] at ht
  exact lt_irrefl 0 ht

/-- A curve positively transverse to `ker α` is differentiable everywhere on `ℝ`, since
`curveVelocity` takes Mathlib's junk value `0` wherever `γ` is not differentiable. -/
theorem IsPosTransverseCurve.mdifferentiable {α : SmoothForm I M ℝ 1} {γ : ℝ → M}
    (hγ : α.IsPosTransverseCurve γ) :
    MDifferentiable 𝓘(ℝ, ℝ) I γ := by
  intro t
  by_contra hnd
  refine hγ.curveVelocity_ne_zero t ?_
  rw [Manifold.curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hnd]
  rfl

/-- Positive transversality of `γ : ℝ → M` is preserved by any reparametrization `τ : ℝ → ℝ` whose
derivative `deriv τ` is strictly positive everywhere. Positivity of `deriv τ` automatically forces
`τ` to be differentiable at every parameter. -/
theorem IsPosTransverseCurve.comp_of_deriv_pos {α : SmoothForm I M ℝ 1} {γ : ℝ → M}
    (hγ : α.IsPosTransverseCurve γ) {τ : ℝ → ℝ} (hτ : ∀ s, 0 < deriv τ s) :
    α.IsPosTransverseCurve (γ ∘ τ) := by
  intro s
  have hτ_diff : DifferentiableAt ℝ τ s := by
    by_contra hnd
    exact (hτ s).ne' (deriv_zero_of_not_differentiableAt hnd)
  have hvel : Manifold.curveVelocity I (γ ∘ τ) s =
      deriv τ s • Manifold.curveVelocity I γ (τ s) :=
    Manifold.curveVelocity_comp hτ_diff.hasDerivAt (hγ.mdifferentiable (τ s))
  have hsmul : α.1 (γ (τ s)) ![deriv τ s • Manifold.curveVelocity I γ (τ s)] =
      deriv τ s * α.1 (γ (τ s)) ![Manifold.curveVelocity I γ (τ s)] := by
    have hvec : (![deriv τ s • Manifold.curveVelocity I γ (τ s)] :
        Fin 1 → TangentSpace I (γ (τ s))) =
        fun _ : Fin 1 ↦ deriv τ s • Manifold.curveVelocity I γ (τ s) :=
      Matrix.vec_single_eq_const _
    rw [hvec]
    simpa using (α.1 (γ (τ s))).map_smul_univ (fun _ : Fin 1 ↦ deriv τ s)
      ![Manifold.curveVelocity I γ (τ s)]
  simp only [Function.comp_apply, hvel, hsmul]
  exact mul_pos (hτ s) (hγ (τ s))

/-- Multiplying a smooth one-form `α` by a pointwise strictly positive scalar function `f`
preserves and reflects positive transversality of curves. -/
theorem isPosTransverseCurve_iff_of_eq_smul {α β : SmoothForm I M ℝ 1} {f : M → ℝ}
    (hf : ∀ x, 0 < f x) (hβ : ∀ x, β.1 x = f x • α.1 x) {γ : ℝ → M} :
    β.IsPosTransverseCurve γ ↔ α.IsPosTransverseCurve γ := by
  refine forall_congr' fun t ↦ ?_
  rw [hβ (γ t), ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left (hf _)]

/-- Multiplying a smooth one-form by a positive smooth function preserves and reflects positive
transversality. -/
theorem isPosTransverseCurve_funSMulₗ_iff (g : C^∞⟮I, M; ℝ⟯)
    (hg : ∀ x, 0 < g x) (α : SmoothForm I M ℝ 1) {γ : ℝ → M} :
    (funSMulₗ g α).IsPosTransverseCurve γ ↔ α.IsPosTransverseCurve γ :=
  isPosTransverseCurve_iff_of_eq_smul hg fun x ↦ congrFun (coe_funSMulₗ g α) x

/-- Multiplying a smooth one-form by a positive constant preserves and reflects positive
transversality. -/
theorem isPosTransverseCurve_smul_iff {c : ℝ} (hc : 0 < c) (α : SmoothForm I M ℝ 1) {γ : ℝ → M} :
    (c • α).IsPosTransverseCurve γ ↔ α.IsPosTransverseCurve γ :=
  isPosTransverseCurve_iff_of_eq_smul (fun _ ↦ hc) fun x ↦ by
    rw [smul_toRoughForm, Pi.smul_apply]

end PosTransverseCurve

section PosTransverseCurveTwo

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- At every parameter `t`, the velocity of a positively transverse curve lies outside `ker α`. -/
theorem IsPosTransverseCurve.notMem_kerDistribution {α : SmoothForm I M ℝ 1}
    {γ : ℝ → M} (hγ : α.IsPosTransverseCurve γ) (t : ℝ) :
    Manifold.curveVelocity I γ t ∉ α.kerDistribution (γ t) := by
  rw [mem_kerDistribution]
  exact (hγ t).ne'

section ReebCurve

variable [FiniteDimensional ℝ E]

/-- Along any global integral curve `γ` of the Reeb vector field `R_α` of a contact form `α`, the
one-form `α` evaluates to `1` on the velocity of `γ` at every parameter. -/
theorem IsContactForm.apply_curveVelocity_of_isMIntegralCurve {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) {γ : ℝ → M} (hγ : IsMIntegralCurve γ α.reebVectorField) (t : ℝ) :
    α.1 (γ t) ![Manifold.curveVelocity I γ t] = 1 := by
  have hvel : Manifold.curveVelocity I γ t = α.reebVectorField (γ t) := by
    rw [← Manifold.curveVelocityWithin_univ]
    exact Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (hγ t).hasMFDerivWithinAt uniqueDiffWithinAt_univ
  rw [hvel, hα.apply_reebVectorField]

/-- Every global integral curve `γ` of the Reeb vector field `R_α` of a contact form `α` is
positively transverse to `ker α`. -/
theorem IsContactForm.isPosTransverseCurve_of_isMIntegralCurve {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) {γ : ℝ → M} (hγ : IsMIntegralCurve γ α.reebVectorField) :
    α.IsPosTransverseCurve γ := fun t ↦ by
  rw [hα.apply_curveVelocity_of_isMIntegralCurve hγ t]
  exact one_pos

/-- Along any global integral curve `γ` of the Reeb vector field `R_α` of a contact form `α`, the
path integral of `α` over `a..b` equals `b - a`. -/
theorem IsContactForm.pathIntegral_of_isMIntegralCurve {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) {γ : ℝ → M} (hγ : IsMIntegralCurve γ α.reebVectorField) (a b : ℝ) :
    pathIntegral α.1 γ a b = b - a := by
  rw [pathIntegral_def]
  have hconst : (fun t ↦ α.1 (γ t) fun _ ↦ Manifold.curveVelocity I γ t) = fun _ ↦ (1 : ℝ) := by
    funext t
    have hv : (fun _ : Fin 1 ↦ Manifold.curveVelocity I γ t) = ![Manifold.curveVelocity I γ t] :=
      (Matrix.vec_single_eq_const _).symm
    rw [hv, hα.apply_curveVelocity_of_isMIntegralCurve hγ t]
  rw [hconst, intervalIntegral.integral_const, smul_eq_mul, mul_one]

end ReebCurve

end PosTransverseCurveTwo

end SmoothForm

end TauCeti

namespace Diffeomorph

open TauCeti

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A coorientation-preserving contactomorphism `e : M ≃ₘ⟮I, J⟯ N` from `α` to `β` carries
positively transverse curves for `α` to positively transverse curves for `β`. -/
theorem PreservesCoorientation.isPosTransverseCurve_comp {e : M ≃ₘ⟮I, J⟯ N}
    {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1} (he : e.PreservesCoorientation α β)
    {γ : ℝ → M} (hγ : α.IsPosTransverseCurve γ) :
    β.IsPosTransverseCurve (e ∘ γ) := by
  intro t
  obtain ⟨c, hc, hx⟩ := preservesCoorientation_def.mp he (γ t)
  have hvel : Manifold.curveVelocity J (e ∘ γ) t =
      mfderiv I J e (γ t) (Manifold.curveVelocity I γ t) := by
    simpa only [Manifold.curveVelocityWithin_univ] using
      Manifold.curveVelocityWithin_map (s := univ) (e.mdifferentiable (by simp) (γ t))
        uniqueDiffWithinAt_univ (hγ.mdifferentiable t).mdifferentiableWithinAt
  have hval := congrArg (fun A ↦ A ![Manifold.curveVelocity I γ t]) hx
  simp only [SmoothForm.mpullback_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hval
  have hv : (fun i : Fin 1 ↦ mfderiv I J e (γ t) (![Manifold.curveVelocity I γ t] i)) =
      ![mfderiv I J e (γ t) (Manifold.curveVelocity I γ t)] := by
    ext i
    fin_cases i
    rfl
  rw [hv] at hval
  simp only [Function.comp_apply, hvel, hval]
  exact mul_pos hc (hγ t)

/-- A coorientation-preserving contactomorphism `e` preserves and reflects positively transverse
curves: `e ∘ γ` is positively transverse for `β` if and only if `γ` is positively transverse for
`α`. -/
theorem PreservesCoorientation.isPosTransverseCurve_comp_iff {e : M ≃ₘ⟮I, J⟯ N}
    {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1} (he : e.PreservesCoorientation α β)
    {γ : ℝ → M} :
    β.IsPosTransverseCurve (e ∘ γ) ↔ α.IsPosTransverseCurve γ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using he.symm.isPosTransverseCurve_comp h,
    he.isPosTransverseCurve_comp⟩

end Diffeomorph

/-! ### 4. Standard contact `ℝ³` witnesses -/

namespace TauCeti

/-- No horizontal curve `γ : ℝ → M` for `ker α` can be positively transverse to `ker α`: at
`t = 0`, horizontality places `γ'(0)` inside `ker α_(γ 0)`, whereas positive transversality forces
`α(γ'(0)) > 0`. -/
theorem IsHorizontalMap.not_isPosTransverseCurve {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {α : SmoothForm I M ℝ 1} {γ : ℝ → M}
    (hγ : IsHorizontalMap 𝓘(ℝ, ℝ) α.kerDistribution γ) :
    ¬ α.IsPosTransverseCurve γ := fun hpos ↦
  hpos.notMem_kerDistribution 0 <| by
    rw [Manifold.curveVelocity_apply]
    exact hγ.mfderiv_mem 0 (1 : ℝ)

/-- On `(ℝ × ℝ × ℝ, standardContactForm)` (`α = dz - x dy`), the `x`-axis `t ↦ (t, 0, 0)` is a
Legendrian embedding into `(ℝ³, ker α)`. -/
theorem isLegendrianEmbedding_standardContactForm_fstAxis :
    IsLegendrianEmbedding 𝓘(ℝ) standardContactForm.kerDistribution
      (fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) := by
  let L : ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × ℝ)
  have hL_eq : (fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) = ⇑L := rfl
  have hsmooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) :=
    L.contDiff.contMDiff
  have himm : Manifold.IsImmersion 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) := by
    refine hsmooth.isImmersion_of_injective_mfderiv (by simp) fun t u v huv ↦ ?_
    rw [hL_eq, L.mfderiv_eq] at huv
    exact congrArg Prod.fst huv
  have hemb : Topology.IsEmbedding (fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) :=
    isEmbedding_prodMkLeft ((0 : ℝ), (0 : ℝ))
  have hhoriz : IsHorizontalMap 𝓘(ℝ) standardContactForm.kerDistribution
      (fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) := by
    rw [SmoothForm.isHorizontalMap_kerDistribution_iff_mpullback_eq_zero _ hsmooth]
    apply Subtype.ext
    funext t
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv : v = ![v 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    rw [hv, SmoothForm.mpullback_apply]
    let w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (t, (0 : ℝ), (0 : ℝ)) :=
      L (NormedSpace.fromTangentSpace t (v 0))
    have hm : (fun i : Fin 1 ↦
        mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s : ℝ ↦ (s, (0 : ℝ), (0 : ℝ))) t (![v 0] i)) =
        ![w] := by
      ext i
      fin_cases i
      change mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) L t (v 0) = L (NormedSpace.fromTangentSpace t (v 0))
      rw [L.mfderiv_eq]
      rfl
    rw [hm, standardContactForm_apply]
    simp [w, L]
  have hdim : 2 * finrank ℝ ℝ + 1 = finrank ℝ (ℝ × ℝ × ℝ) := by
    simp [Module.finrank_prod]
  exact ⟨⟨isContactForm_standardContactForm.isContactDistribution_kerDistribution,
    himm, hhoriz, hdim⟩, hemb⟩

/-- The symplectization cone lift `(s, t) ↦ (s, t, 0, 0)` of the `x`-axis in
`(ℝ × ℝ × ℝ, standardContactForm)` is a Lagrangian embedding into the symplectization
`ℝ × (ℝ × ℝ × ℝ)`. -/
theorem isLagrangianEmbedding_cone_standardContactForm_fstAxis :
    (SmoothForm.isNondegenerate_mextDerivₗ_symplectization_iff.2
      isContactForm_standardContactForm).IsLagrangianEmbedding (𝓘(ℝ).prod 𝓘(ℝ))
      (symplectizationConeMap fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) :=
  isContactForm_standardContactForm.isLagrangianEmbedding_symplectizationConeMap
    isLegendrianEmbedding_standardContactForm_fstAxis

/-- The `x`-axis `t ↦ (t, 0, 0)` in `(ℝ × ℝ × ℝ, standardContactForm)` is horizontal and therefore
not positively transverse to `ker standardContactForm`. -/
theorem not_isPosTransverseCurve_standardContactForm_fstAxis :
    ¬ standardContactForm.IsPosTransverseCurve (fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) :=
  isLegendrianEmbedding_standardContactForm_fstAxis.isHorizontalMap.not_isPosTransverseCurve

/-- On `(ℝ × ℝ × ℝ, standardContactForm)`, the `z`-axis `t ↦ (0, 0, t)` is a global integral curve
of the Reeb vector field `∂_z`. -/
theorem isMIntegralCurve_standardContactForm_trdAxis :
    IsMIntegralCurve (fun t : ℝ ↦ ((0 : ℝ), (0 : ℝ), t))
      standardContactForm.reebVectorField := by
  intro t
  have hderiv : HasFDerivAt (fun s : ℝ ↦ ((0 : ℝ), (0 : ℝ), s))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (standardContactForm.reebVectorField ((0 : ℝ), (0 : ℝ), t)))
      t := by
    refine ((hasFDerivAt_const (0 : ℝ) t).prodMk
      ((hasFDerivAt_const (0 : ℝ) t).prodMk (hasFDerivAt_id t))).congr_fderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    rw [reebVectorField_standardContactForm, standardReebField_apply]
    change ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = (1 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))
    simp
  exact hderiv.hasMFDerivAt

/-- On `(ℝ × ℝ × ℝ, standardContactForm)`, the `z`-axis `t ↦ (0, 0, t)` is positively transverse
to `ker standardContactForm`. -/
theorem isPosTransverseCurve_standardContactForm_trdAxis :
    standardContactForm.IsPosTransverseCurve (fun t : ℝ ↦ ((0 : ℝ), (0 : ℝ), t)) :=
  isContactForm_standardContactForm.isPosTransverseCurve_of_isMIntegralCurve
    isMIntegralCurve_standardContactForm_trdAxis

/-- Along the `z`-axis Reeb trajectory `t ↦ (0, 0, t)`, the path integral of `standardContactForm`
over `a..b` equals `b - a`. -/
theorem pathIntegral_standardContactForm_trdAxis (a b : ℝ) :
    pathIntegral standardContactForm.1 (fun t : ℝ ↦ ((0 : ℝ), (0 : ℝ), t)) a b = b - a :=
  isContactForm_standardContactForm.pathIntegral_of_isMIntegralCurve
    isMIntegralCurve_standardContactForm_trdAxis a b

/-- On `(ℝ × ℝ × ℝ, standardContactForm)`, the `z`-axis `t ↦ (0, 0, t)` is not horizontal for
`ker standardContactForm`. -/
theorem not_isHorizontalMap_standardContactForm_trdAxis :
    ¬ IsHorizontalMap 𝓘(ℝ) standardContactForm.kerDistribution
        (fun t : ℝ ↦ ((0 : ℝ), (0 : ℝ), t)) := fun h ↦
  h.not_isPosTransverseCurve isPosTransverseCurve_standardContactForm_trdAxis

/-- Smoothness of the `z`-axis inclusion `t ↦ (0, 0, t)` into `ℝ × ℝ × ℝ`. -/
theorem contMDiff_trdAxis :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun t : ℝ ↦ ((0 : ℝ), (0 : ℝ), t)) :=
  ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))).contDiff.contMDiff

/-- Pulling `standardContactForm` (`dz - x dy`) back along the `z`-axis inclusion
`t ↦ (0, 0, t)` yields a contact form on `ℝ`. -/
theorem isContactForm_mpullback_standardContactForm_trdAxis :
    (SmoothForm.mpullback (fun t : ℝ ↦ ((0 : ℝ), (0 : ℝ), t)) contMDiff_trdAxis
      standardContactForm).IsContactForm := by
  let L : ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
  have hL_eq : (fun t : ℝ ↦ ((0 : ℝ), (0 : ℝ), t)) = ⇑L := rfl
  have hinj : ∀ t : ℝ, Function.Injective
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s : ℝ ↦ ((0 : ℝ), (0 : ℝ), s)) t) := by
    intro t u v huv
    rw [hL_eq, L.mfderiv_eq] at huv
    exact congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) huv
  rw [SmoothForm.isContactForm_mpullback_iff_of_injective_mfderiv _ hinj]
  intro t
  set dγ := mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s : ℝ ↦ ((0 : ℝ), (0 : ℝ), s)) t
  have hM (c : TangentSpace 𝓘(ℝ) t) :
      (dγ c : ℝ × ℝ × ℝ) = ((0 : ℝ), (0 : ℝ), NormedSpace.fromTangentSpace t c) := by
    change (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) L t c : ℝ × ℝ × ℝ) = _
    rw [L.mfderiv_eq]
    rfl
  have h21 (c : TangentSpace 𝓘(ℝ) t) : (dγ c).2.1 = 0 :=
    congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (hM c)
  have h22 (c : TangentSpace 𝓘(ℝ) t) : (dγ c).2.2 = NormedSpace.fromTangentSpace t c :=
    congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (hM c)
  have htriv : ∀ v : ↥(LinearMap.range dγ.toLinearMap ⊓
      standardContactForm.kerDistribution ((0 : ℝ), (0 : ℝ), t)), v = 0 := by
    intro v
    obtain ⟨⟨c, hc⟩, hker⟩ := v.2
    rw [SetLike.mem_coe, SmoothForm.mem_kerDistribution, ← hc, ContinuousLinearMap.coe_coe,
      standardContactForm_apply, h21, h22, mul_zero, sub_zero] at hker
    have hc0 : c = 0 := (NormedSpace.fromTangentSpace t).injective (by simp [hker])
    apply Subtype.ext
    rw [← hc, hc0, map_zero]
    rfl
  refine ⟨fun hle ↦ ?_, ⟨fun v _ ↦ htriv v, fun v _ ↦ htriv v⟩⟩
  let u₁ : TangentSpace 𝓘(ℝ) t := (NormedSpace.fromTangentSpace t).symm 1
  have hmem := hle ⟨u₁, rfl⟩
  rw [SmoothForm.mem_kerDistribution, ContinuousLinearMap.coe_coe,
    standardContactForm_apply, h21, h22] at hmem
  simp [u₁] at hmem

end TauCeti

end
