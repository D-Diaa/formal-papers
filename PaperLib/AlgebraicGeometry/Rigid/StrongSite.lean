module

public import PaperLib.AlgebraicGeometry.Rigid.CanonicalTopology
public import PaperLib.AlgebraicGeometry.Rigid.RationalSite
public import PaperLib.AlgebraicGeometry.Rigid.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Limits

import Mathlib.Algebra.Category.Ring.FilteredColimits

/-!
# Strong Affinoid G-Topologies, Strong Structure and Module Sheaves, and Rational Stalks

Develops the Bosch–Güntzer–Remmert §9.1.4 strong rational-affinoid $G$-topology
$\mathcal{T}_{\mathrm{Sp}(A)}^{\mathrm{str}}$, its saturation and slightly finer comparison with
`RationalSubdomain.rationalGTopology`, dense-subsite extensions of the coordinate and associated
module sheaves (`strongStructureSheaf`, `strongModuleSheaf`), and rational-site stalks with
locality and residue-field identification.

## Main declarations
- `TauCeti.IsStrongAdmissibleOpen`, `TauCeti.not_isStrongAdmissibleOpen_singleton_tateOrigin`,
  `TauCeti.exists_not_isStrongAdmissibleOpen`, `TauCeti.StrongAdmissibleOpen`,
  `TauCeti.StrongAdmissibleOpen.toStrong`, `TauCeti.StrongAdmissibleOpen.comap`.
- `TauCeti.RationalSubdomain.strongGTopology`,
  `TauCeti.RationalSubdomain.saturated_strongGTopology`,
  `TauCeti.RationalSubdomain.strongToRationalId`,
  `TauCeti.RationalSubdomain.slightlyFiner_strongGTopology`,
  `TauCeti.RationalSubdomain.generateFrom_range_setEmbedding_eq`,
  `TauCeti.RationalSubdomain.generateFrom_range_strongSetEmbedding_eq`.
- `TauCeti.RationalSubdomain.strongAlgSheafEquiv`, `TauCeti.RationalSubdomain.strongStructureSheaf`,
  `TauCeti.RationalSubdomain.strongRingPresheaf`,
  `TauCeti.RationalSubdomain.strongStructureSheafRestrictIso`,
  `TauCeti.RationalSubdomain.strongStructureSheafToStrongAlgEquiv`,
  `TauCeti.RationalSubdomain.strongGlobalSectionsAlgEquiv`,
  `TauCeti.RationalSubdomain.strongStructureSheaf_hom_ext`.
- `TauCeti.RationalSubdomain.strongModSheafEquiv`, `TauCeti.RationalSubdomain.strongModuleSheaf`,
  `TauCeti.RationalSubdomain.strongModuleSheafMap`,
  `TauCeti.RationalSubdomain.strongModuleSheafRestrictIso`,
  `TauCeti.RationalSubdomain.strongModuleSheafToStrongLinearEquiv`,
  `TauCeti.RationalSubdomain.strongGlobalModuleSectionsLinearEquiv`.
- `TauCeti.RationalSubdomain.stalk`, `TauCeti.RationalSubdomain.germ`,
  `TauCeti.RationalSubdomain.toStalk`, `TauCeti.RationalSubdomain.stalkToAffinoidStalk`,
  `TauCeti.RationalSubdomain.stalkResidue`, `TauCeti.RationalSubdomain.laurentLeRational`,
  `TauCeti.RationalSubdomain.laurentGeRational`, `TauCeti.RationalSubdomain.laurentEqRational`,
  `TauCeti.RationalSubdomain.instIsLocalRingStalk`,
  `TauCeti.RationalSubdomain.stalkResidueFieldAlgEquiv`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace TauCeti
universe u

/-! ### Strong rational-affinoid admissible opens and BGR §9.1.4 G-topology -/
section StrongGTopology
variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A]

local instance instFactIsAffinoidAlgebraTateStrongSite {σ : Type*} [Finite σ] :
    Fact (IsAffinoidAlgebra K
      (MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ)))) :=
  PaperLib.AffinoidSubdomain.instFactIsAffinoidAlgebraTate

/-- A subset $V \subseteq \mathrm{Sp}(A)$ is strongly admissible [BGR, §9.1.4/1] if it admits a
rational cover whose pullback along every affinoid $\psi : A \to B$ into $V$ has a finite rational
refinement. -/
def IsStrongAdmissibleOpen (V : Set (MaximalSpectrum A)) : Prop :=
  ∃ R : Set (RationalSubdomain K A), (⋃ U ∈ R, (U : Set (MaximalSpectrum A))) = V ∧
    ∀ (B : Type u) [CommRing B] [Algebra K B] [hB : Fact (IsAffinoidAlgebra K B)]
      (ψ : A →ₐ[K] B), (∀ y, hB.out.maximalSpectrumComap ψ y ∈ V) →
      ∃ F : Set (RationalSubdomain K B), F.Finite ∧
        (⋃ Y ∈ F, (Y : Set (MaximalSpectrum B))) = Set.univ ∧ ∀ Y ∈ F, ∃ U ∈ R, Y ≤ U.comap ψ

variable {K} in
/-- Definitional unfolding of `IsStrongAdmissibleOpen K V`. -/
theorem isStrongAdmissibleOpen_def (V : Set (MaximalSpectrum A)) :
    IsStrongAdmissibleOpen K V ↔
      ∃ R : Set (RationalSubdomain K A), (⋃ U ∈ R, (U : Set (MaximalSpectrum A))) = V ∧
        ∀ (B : Type u) [CommRing B] [Algebra K B] [hB : Fact (IsAffinoidAlgebra K B)]
          (ψ : A →ₐ[K] B), (∀ y, hB.out.maximalSpectrumComap ψ y ∈ V) →
          ∃ F : Set (RationalSubdomain K B), F.Finite ∧
            (⋃ Y ∈ F, (Y : Set (MaximalSpectrum B))) = Set.univ ∧
            ∀ Y ∈ F, ∃ U ∈ R, Y ≤ U.comap ψ := Iff.rfl

/-- Every rational subdomain of $\mathrm{Sp}(A)$ is strongly admissible. -/
theorem isStrongAdmissibleOpen_of_rational (U : RationalSubdomain K A) :
    IsStrongAdmissibleOpen K (U : Set (MaximalSpectrum A)) :=
  ⟨{U}, by simp, fun _ _ _ _ ψ hψ ↦ ⟨{⊤}, Set.finite_singleton ⊤, by simp, fun Y hY ↦ by
    rw [Set.mem_singleton_iff] at hY; subst hY
    exact ⟨U, Set.mem_singleton U, fun y _ ↦ (RationalSubdomain.mem_comap U ψ y).mpr (hψ y)⟩⟩⟩

/-- The empty subset of $\mathrm{Sp}(A)$ is strongly admissible. -/
theorem isStrongAdmissibleOpen_empty : IsStrongAdmissibleOpen K (∅ : Set (MaximalSpectrum A)) := by
  simpa using isStrongAdmissibleOpen_of_rational K (⊥ : RationalSubdomain K A)

/-- The whole spectrum $\mathrm{Sp}(A)$ is strongly admissible. -/
theorem isStrongAdmissibleOpen_univ :
    IsStrongAdmissibleOpen K (Set.univ : Set (MaximalSpectrum A)) := by
  simpa using isStrongAdmissibleOpen_of_rational K (⊤ : RationalSubdomain K A)

variable {K} in
/-- Finite intersections of strongly admissible opens are strongly admissible. -/
theorem IsStrongAdmissibleOpen.inter [Fact (IsAffinoidAlgebra K A)]
    {V₁ V₂ : Set (MaximalSpectrum A)}
    (h₁ : IsStrongAdmissibleOpen K V₁) (h₂ : IsStrongAdmissibleOpen K V₂) :
    IsStrongAdmissibleOpen K (V₁ ∩ V₂) := by
  obtain ⟨R₁, hR₁, href₁⟩ := h₁; obtain ⟨R₂, hR₂, href₂⟩ := h₂
  refine ⟨{W | ∃ U₁ ∈ R₁, ∃ U₂ ∈ R₂, W = U₁ ⊓ U₂}, ?_, fun B _ _ hB ψ hψ ↦ ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Set.mem_inter_iff]
    exact ⟨fun ⟨_, ⟨U₁, hU₁, U₂, hU₂, rfl⟩, hx₁, hx₂⟩ ↦
      ⟨hR₁ ▸ Set.mem_biUnion hU₁ hx₁, hR₂ ▸ Set.mem_biUnion hU₂ hx₂⟩, fun ⟨hx₁, hx₂⟩ ↦
      let ⟨U₁, hU₁, hxU₁⟩ := Set.mem_iUnion₂.mp (hR₁.symm ▸ hx₁)
      let ⟨U₂, hU₂, hxU₂⟩ := Set.mem_iUnion₂.mp (hR₂.symm ▸ hx₂)
      ⟨U₁ ⊓ U₂, ⟨U₁, hU₁, U₂, hU₂, rfl⟩, hxU₁, hxU₂⟩⟩
  · obtain ⟨F₁, hF₁fin, hF₁u, hF₁r⟩ := href₁ B ψ fun y ↦ (hψ y).1
    obtain ⟨F₂, hF₂fin, hF₂u, hF₂r⟩ := href₂ B ψ fun y ↦ (hψ y).2
    refine ⟨(fun p : RationalSubdomain K B × RationalSubdomain K B ↦ p.1 ⊓ p.2) '' (F₁ ×ˢ F₂),
      (hF₁fin.prod hF₂fin).image _, ?_, ?_⟩
    · ext y; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_prod, Prod.exists,
        exists_prop, Set.mem_univ, iff_true]
      obtain ⟨Y₁, hY₁, hy₁⟩ := Set.mem_iUnion₂.mp (hF₁u.symm ▸ Set.mem_univ y)
      obtain ⟨Y₂, hY₂, hy₂⟩ := Set.mem_iUnion₂.mp (hF₂u.symm ▸ Set.mem_univ y)
      exact ⟨Y₁ ⊓ Y₂, ⟨Y₁, Y₂, ⟨hY₁, hY₂⟩, rfl⟩, hy₁, hy₂⟩
    · rintro _ ⟨⟨Y₁, Y₂⟩, ⟨hY₁, hY₂⟩, rfl⟩
      obtain ⟨U₁, hU₁, hYU₁⟩ := hF₁r Y₁ hY₁; obtain ⟨U₂, hU₂, hYU₂⟩ := hF₂r Y₂ hY₂
      exact ⟨U₁ ⊓ U₂, ⟨U₁, hU₁, U₂, hU₂, rfl⟩, fun y ⟨hy₁, hy₂⟩ ↦
        (RationalSubdomain.mem_comap (U₁ ⊓ U₂) ψ y).mpr
          ⟨(RationalSubdomain.mem_comap U₁ ψ y).mp (hYU₁ hy₁),
            (RationalSubdomain.mem_comap U₂ ψ y).mp (hYU₂ hy₂)⟩⟩

variable {K} in
/-- Preimages of strongly admissible opens along affinoid morphisms are strongly admissible. -/
theorem IsStrongAdmissibleOpen.preimage {B : Type u} [CommRing B] [Algebra K B]
    [hB : Fact (IsAffinoidAlgebra K B)] {V : Set (MaximalSpectrum A)}
    (hV : IsStrongAdmissibleOpen K V) (φ : A →ₐ[K] B) :
    IsStrongAdmissibleOpen K (hB.out.maximalSpectrumComap φ ⁻¹' V) := by
  obtain ⟨R, hR, href⟩ := hV
  refine ⟨(fun U : RationalSubdomain K A ↦ U.comap φ) '' R, ?_, fun C _ _ hC ψ hψ ↦ ?_⟩
  · ext y; simp only [Set.mem_iUnion, Set.mem_image, exists_prop, Set.mem_preimage]
    exact ⟨fun ⟨_, ⟨U, hUR, rfl⟩, hy⟩ ↦
      hR ▸ Set.mem_biUnion hUR ((RationalSubdomain.mem_comap U φ y).mp hy), fun hy ↦
      let ⟨U, hUR, hyU⟩ := Set.mem_iUnion₂.mp (hR.symm ▸ hy)
      ⟨U.comap φ, ⟨U, hUR, rfl⟩, (RationalSubdomain.mem_comap U φ y).mpr hyU⟩⟩
  · obtain ⟨F, hFfin, hFu, hFr⟩ := href C (ψ.comp φ) fun z ↦ by
      rw [IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out]; exact hψ z
    exact ⟨F, hFfin, hFu, fun Y hY ↦ let ⟨U, hUR, hYU⟩ := hFr Y hY
      ⟨U.comap φ, ⟨U, hUR, rfl⟩, by rwa [← RationalSubdomain.comap_comp]⟩⟩

/-- The singleton of the origin `{tateOrigin K}` in $\mathrm{Sp}(K\langle X_0\rangle)$ is not
strongly admissible: any rational subdomain containing the origin and contained in `{tateOrigin K}`
would force $X_0$ to become nilpotent on its coordinate algebra, contradicting injectivity of
`AffinoidSubdomain.toStalk` on the domain $K\langle X_0\rangle$. -/
theorem not_isStrongAdmissibleOpen_singleton_tateOrigin :
    ¬ IsStrongAdmissibleOpen K ({AffinoidSubdomain.tateOrigin K} : Set (MaximalSpectrum
      (MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))))) := by
  rintro ⟨R, hR, -⟩
  obtain ⟨U, hUR, hxU⟩ := Set.mem_iUnion₂.mp (hR.symm ▸ Set.mem_singleton _)
  let W := U.toAffinoidSubdomain
  have hxW : AffinoidSubdomain.tateOrigin K ∈ W :=
    (RationalSubdomain.mem_toAffinoidSubdomain U _).mpr hxU
  let X₀ : MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)) :=
    ⟨MvPowerSeries.X 0, MvPowerSeries.isRestricted_X _ 0⟩
  have hnil : IsNilpotent (W.toSections X₀) := by
    rw [← W.isAffinoidAlgebra.supSeminorm_eq_zero_iff,
      W.isAffinoidAlgebra.supSeminorm_eq_zero_iff_forall_mem]
    intro y
    have hy : W.isAffinoidAlgebra.maximalSpectrumComap W.toSections y =
        AffinoidSubdomain.tateOrigin K := by
      have hyU : W.isAffinoidAlgebra.maximalSpectrumComap W.toSections y ∈ U :=
        (RationalSubdomain.mem_toAffinoidSubdomain U _).mp
          (W.isAffinoidSubdomainMap.range_maximalSpectrumComap_subset ⟨y, rfl⟩)
      exact Set.mem_singleton_iff.mp (hR ▸ Set.mem_biUnion hUR hyU)
    have hX0 : X₀ ∈ (AffinoidSubdomain.tateOrigin K).asIdeal := by
      rw [AffinoidSubdomain.mem_tateOrigin_asIdeal_iff]; simp [X₀]
    rw [← hy, IsAffinoidAlgebra.maximalSpectrumComap_asIdeal, Ideal.mem_comap] at hX0
    exact hX0
  obtain ⟨n, hn⟩ := hnil
  have hgerm :
      AffinoidSubdomain.toStalk (K := K) (AffinoidSubdomain.tateOrigin K) (X₀ ^ n) = 0 := by
    rw [← AffinoidSubdomain.germ_toSections _ W hxW, map_pow, hn, map_zero]
  have hpow0 : X₀ ^ n = 0 :=
    AffinoidSubdomain.toStalk_injective (K := K) (AffinoidSubdomain.tateOrigin K)
      (hgerm.trans (map_zero _).symm)
  exact AffinoidSubdomain.toStalk_tateOrigin_X_ne_zero (K := K) <| by
    change AffinoidSubdomain.toStalk (K := K) (AffinoidSubdomain.tateOrigin K) X₀ = 0
    rw [eq_zero_of_pow_eq_zero hpow0, map_zero]

/-- There exists a subset of $\mathrm{Sp}(K\langle X_0\rangle)$ that is not strongly admissible. -/
theorem exists_not_isStrongAdmissibleOpen :
    ∃ V : Set (MaximalSpectrum
      (MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)))),
      ¬ IsStrongAdmissibleOpen K V :=
  ⟨{AffinoidSubdomain.tateOrigin K}, not_isStrongAdmissibleOpen_singleton_tateOrigin K⟩

variable (A) in
/-- Bundled poset of strongly admissible opens of $\mathrm{Sp}(A)$ [BGR, §9.1.4/1]. -/
structure StrongAdmissibleOpen where
  /-- Underlying set of classical points in $\mathrm{Sp}(A)$. -/
  carrier : Set (MaximalSpectrum A)
  /-- Witness that `carrier` is strongly admissible. -/
  isStrongAdmissibleOpen : IsStrongAdmissibleOpen K carrier
namespace StrongAdmissibleOpen
variable {K}
/-- `SetLike` instance viewing a strongly admissible open as a subset of $\mathrm{Sp}(A)$. -/
instance : SetLike (StrongAdmissibleOpen K A) (MaximalSpectrum A) where
  coe := carrier; coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

/-- Extensionality for `StrongAdmissibleOpen K A` by classical point membership. -/
@[ext] theorem ext {U V : StrongAdmissibleOpen K A} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V :=
  SetLike.ext h

/-- Inclusion partial order on strongly admissible opens of $\mathrm{Sp}(A)$. -/
instance : PartialOrder (StrongAdmissibleOpen K A) := .ofSetLike _

/-- Order embedding of `StrongAdmissibleOpen K A` into `Set (MaximalSpectrum A)`. -/
def setEmbedding : StrongAdmissibleOpen K A ↪o Set (MaximalSpectrum A) :=
  .ofMapLEIff (↑) (fun _ _ ↦ SetLike.coe_subset_coe)

/-- Definitional unfolding of `StrongAdmissibleOpen.setEmbedding`. -/
theorem setEmbedding_def : StrongAdmissibleOpen.setEmbedding (K := K) (A := A) =
    .ofMapLEIff (↑) (fun _ _ ↦ SetLike.coe_subset_coe) := (rfl)

/-- Underlying set of `StrongAdmissibleOpen.setEmbedding V`. -/
@[simp, grind =] theorem setEmbedding_apply (V : StrongAdmissibleOpen K A) :
    setEmbedding V = (V : Set (MaximalSpectrum A)) := (rfl)

/-- Bounded-order structure on `StrongAdmissibleOpen K A` (`⊤ = Set.univ`, `⊥ = ∅`). -/
instance : BoundedOrder (StrongAdmissibleOpen K A) where
  top := ⟨Set.univ, isStrongAdmissibleOpen_univ K⟩; le_top _ := Set.subset_univ _
  bot := ⟨∅, isStrongAdmissibleOpen_empty K⟩; bot_le _ := Set.empty_subset _

/-- Set coercion of the top strongly admissible open `⊤` is `Set.univ`. -/
@[simp] theorem coe_top : ((⊤ : StrongAdmissibleOpen K A) : Set (MaximalSpectrum A)) = Set.univ :=
  rfl

/-- Set coercion of the bottom strongly admissible open `⊥` is `∅`. -/
@[simp] theorem coe_bot : ((⊥ : StrongAdmissibleOpen K A) : Set (MaximalSpectrum A)) = ∅ := rfl

/-- Every classical point of $\mathrm{Sp}(A)$ belongs to `⊤`. -/
@[simp] theorem mem_top (x : MaximalSpectrum A) : x ∈ (⊤ : StrongAdmissibleOpen K A) :=
  Set.mem_univ x

/-- No classical point of $\mathrm{Sp}(A)$ belongs to `⊥`. -/
@[simp] theorem not_mem_bot (x : MaximalSpectrum A) : x ∉ (⊥ : StrongAdmissibleOpen K A) :=
  Set.notMem_empty x

/-- Binary intersection semilattice structure on `StrongAdmissibleOpen K A`. -/
instance [Fact (IsAffinoidAlgebra K A)] : SemilatticeInf (StrongAdmissibleOpen K A) where
  inf U V := ⟨(U : Set _) ∩ V, U.isStrongAdmissibleOpen.inter V.isStrongAdmissibleOpen⟩
  inf_le_left _ _ := Set.inter_subset_left; inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂

/-- Set coercion of the binary intersection `U ⊓ V` of strongly admissible opens. -/
@[simp] theorem coe_inf [Fact (IsAffinoidAlgebra K A)] (U V : StrongAdmissibleOpen K A) :
    (↑(U ⊓ V) : Set (MaximalSpectrum A)) = (U : Set _) ∩ V := (rfl)

/-- Pointwise membership characterization of `U ⊓ V`. -/
@[simp] theorem mem_inf [Fact (IsAffinoidAlgebra K A)] (U V : StrongAdmissibleOpen K A)
    (x : MaximalSpectrum A) : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

/-- Canonical inclusion of a rational subdomain as a strongly admissible open. -/
def toStrong (U : RationalSubdomain K A) : StrongAdmissibleOpen K A :=
  ⟨U, isStrongAdmissibleOpen_of_rational K U⟩

/-- Definitional carrier formula for `StrongAdmissibleOpen.toStrong U`. -/
theorem toStrong_def (U : RationalSubdomain K A) : (toStrong U).carrier = U := (rfl)

/-- Set coercion of `toStrong U` equals `(U : Set (MaximalSpectrum A))`. -/
@[simp, grind =] theorem coe_toStrong (U : RationalSubdomain K A) :
    ((toStrong U : StrongAdmissibleOpen K A) : Set (MaximalSpectrum A)) = U := (rfl)

/-- Pointwise membership in `toStrong U` agrees with membership in `U`. -/
@[simp, grind =] theorem mem_toStrong (U : RationalSubdomain K A) (x : MaximalSpectrum A) :
    x ∈ toStrong U ↔ x ∈ U := Iff.rfl

/-- `toStrong` preserves `⊤`. -/
@[simp] theorem toStrong_top : toStrong (⊤ : RationalSubdomain K A) = ⊤ := by ext x; simp

/-- `toStrong` preserves `⊥`. -/
@[simp] theorem toStrong_bot : toStrong (⊥ : RationalSubdomain K A) = ⊥ := by ext x; simp

/-- `toStrong` preserves binary intersections. -/
@[simp] theorem toStrong_inf [Fact (IsAffinoidAlgebra K A)] (U V : RationalSubdomain K A) :
    toStrong (U ⊓ V) = toStrong U ⊓ toStrong V := by ext x; simp

/-- The inclusion `toStrong` of rational subdomains into strongly admissible opens is injective. -/
theorem toStrong_injective : Function.Injective (toStrong (K := K) (A := A)) := fun _ _ h ↦
  SetLike.coe_injective (congrArg carrier h)

/-- Order reflection for `toStrong`: `toStrong U ≤ toStrong V ↔ U ≤ V`. -/
theorem toStrong_le_iff {U V : RationalSubdomain K A} : toStrong U ≤ toStrong V ↔ U ≤ V := Iff.rfl

/-- Contravariant preimage of a strongly admissible open along $\varphi : A \to B$. -/
noncomputable def comap {B : Type u} [CommRing B] [Algebra K B]
    [hB : Fact (IsAffinoidAlgebra K B)] (V : StrongAdmissibleOpen K A) (φ : A →ₐ[K] B) :
    StrongAdmissibleOpen K B :=
  ⟨hB.out.maximalSpectrumComap φ ⁻¹' V, V.isStrongAdmissibleOpen.preimage φ⟩

/-- Definitional carrier formula for `V.comap φ`. -/
theorem comap_def {B : Type u} [CommRing B] [Algebra K B] [hB : Fact (IsAffinoidAlgebra K B)]
    (V : StrongAdmissibleOpen K A) (φ : A →ₐ[K] B) :
    (V.comap φ).carrier = hB.out.maximalSpectrumComap φ ⁻¹' V := (rfl)

/-- Set coercion of `V.comap φ` as the preimage under `maximalSpectrumComap φ`. -/
@[simp, grind =] theorem coe_comap {B : Type u} [CommRing B] [Algebra K B]
    [hB : Fact (IsAffinoidAlgebra K B)] (V : StrongAdmissibleOpen K A) (φ : A →ₐ[K] B) :
    (V.comap φ : Set (MaximalSpectrum B)) = hB.out.maximalSpectrumComap φ ⁻¹' V := (rfl)

/-- Pointwise membership characterization of `V.comap φ`. -/
@[simp, grind =] theorem mem_comap {B : Type u} [CommRing B] [Algebra K B]
    [hB : Fact (IsAffinoidAlgebra K B)] (V : StrongAdmissibleOpen K A) (φ : A →ₐ[K] B)
    (y : MaximalSpectrum B) : y ∈ V.comap φ ↔ hB.out.maximalSpectrumComap φ y ∈ V := Iff.rfl

/-- `comap · φ` commutes with `toStrong`. -/
@[simp] theorem comap_toStrong {B : Type u} [CommRing B] [Algebra K B]
    [Fact (IsAffinoidAlgebra K B)] (U : RationalSubdomain K A) (φ : A →ₐ[K] B) :
    (toStrong U).comap φ = toStrong (U.comap φ) := by ext y; simp

/-- Pulling back a strongly admissible open along `AlgHom.id K A` is the identity. -/
@[simp] theorem comap_id [Fact (IsAffinoidAlgebra K A)] (V : StrongAdmissibleOpen K A) :
    V.comap (AlgHom.id K A) = V := by ext x; simp

/-- Contravariant functoriality of `StrongAdmissibleOpen.comap` under composition. -/
@[simp] theorem comap_comp {B C : Type u} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [hB : Fact (IsAffinoidAlgebra K B)] [hC : Fact (IsAffinoidAlgebra K C)]
    (V : StrongAdmissibleOpen K A) (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    V.comap (ψ.comp φ) = (V.comap φ).comap ψ := by
  ext z; simp [IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out]
end StrongAdmissibleOpen
end StrongGTopology

namespace RationalSubdomain

section StrongGTopologyDef
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]
private theorem exists_preimage_of_mem {B : Type u} [CommRing B] [Algebra K B]
    [hB : Fact (IsAffinoidAlgebra K B)] {Y : RationalSubdomain K B} {y : MaximalSpectrum B}
    (hy : y ∈ (Y : Set (MaximalSpectrum B))) :
    ∃ z : MaximalSpectrum Y.toAffinoidSubdomain.sections,
      Y.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap
        Y.toAffinoidSubdomain.toSections z = y :=
  Set.mem_range.mp ((Y.toAffinoidSubdomain.isAffinoidSubdomainMap.range_maximalSpectrumComap
    hB.out).symm ▸ ((coe_toAffinoidSubdomain Y).symm ▸ hy))

/-- The induced map $\mathrm{Sp}(\mathcal{O}(Y)) \to \mathrm{Sp}(B)$ lands in $Y$. -/
theorem range_toSections_subset {B : Type u} [CommRing B] [Algebra K B]
    [Fact (IsAffinoidAlgebra K B)] (Y : RationalSubdomain K B)
    (z : MaximalSpectrum Y.toAffinoidSubdomain.sections) :
    Y.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap
      Y.toAffinoidSubdomain.toSections z ∈ (Y : Set (MaximalSpectrum B)) :=
  (coe_toAffinoidSubdomain Y) ▸
    Y.toAffinoidSubdomain.isAffinoidSubdomainMap.range_maximalSpectrumComap_subset ⟨z, rfl⟩

private theorem biUnion_mapSubdomain_refinement {B : Type u} [CommRing B] [Algebra K B]
    [hB : Fact (IsAffinoidAlgebra K B)] {P : RationalSubdomain K B → Prop}
    {F : Set (RationalSubdomain K B)} (hFfin : F.Finite)
    (hFu : (⋃ Y ∈ F, (Y : Set (MaximalSpectrum B))) = Set.univ)
    (hG : ∀ Y ∈ F, ∃ G : Set (RationalSubdomain K Y.toAffinoidSubdomain.sections), G.Finite ∧
      (⋃ Z ∈ G, (Z : Set (MaximalSpectrum Y.toAffinoidSubdomain.sections))) = Set.univ ∧
      ∀ Z ∈ G, P (Y.mapSubdomain Z)) :
    ∃ F' : Set (RationalSubdomain K B), F'.Finite ∧
      (⋃ X ∈ F', (X : Set (MaximalSpectrum B))) = Set.univ ∧ ∀ X ∈ F', P X := by
  choose! G hGfin hGu hGP using hG
  refine ⟨⋃ Y ∈ F, Y.mapSubdomain '' G Y, hFfin.biUnion fun Y hY ↦ (hGfin Y hY).image _, ?_, ?_⟩
  · ext y; simp only [Set.mem_iUnion, Set.mem_image, exists_prop, Set.mem_univ, iff_true]
    obtain ⟨Y, hYF, hyY⟩ := Set.mem_iUnion₂.mp (hFu.symm ▸ Set.mem_univ y)
    obtain ⟨z, rfl⟩ := exists_preimage_of_mem hyY
    obtain ⟨Z, hZG, hzZ⟩ := Set.mem_iUnion₂.mp ((hGu Y hYF).symm ▸ Set.mem_univ z)
    exact ⟨Y.mapSubdomain Z, ⟨Y, hYF, Z, hZG, rfl⟩, (coe_mapSubdomain Y Z).symm ▸ ⟨z, hzZ, rfl⟩⟩
  · intro X hX; obtain ⟨Y, hYF, Z, hZG, rfl⟩ := by
      simpa only [Set.mem_iUnion, Set.mem_image, exists_prop] using hX
    exact hGP Y hYF Z hZG

/-- **The strong rational-affinoid $G$-topology** $\mathcal{T}_{\mathrm{Sp}(A)}^{\mathrm{str}}$
[BGR, §9.1.4/1]. -/
noncomputable def strongGTopology :
    GTopology (StrongAdmissibleOpen.setEmbedding (K := K) (A := A)) where
  map_top := by simp
  map_inf _ _ := by simp
  Covers V S := (∀ W ∈ S, W ≤ V) ∧ (⋃ W ∈ S, (W : Set (MaximalSpectrum A))) = (V : Set _) ∧
    ∀ (B : Type u) [CommRing B] [Algebra K B] [hB : Fact (IsAffinoidAlgebra K B)]
      (ψ : A →ₐ[K] B), (∀ y, hB.out.maximalSpectrumComap ψ y ∈ V) →
      ∃ F : Set (RationalSubdomain K B), F.Finite ∧
        (⋃ Y ∈ F, (Y : Set (MaximalSpectrum B))) = Set.univ ∧
        ∀ Y ∈ F, ∃ W ∈ S, (Y : Set (MaximalSpectrum B)) ⊆ hB.out.maximalSpectrumComap ψ ⁻¹' W
  subset h W hW := h.1 W hW
  union_eq h := by
    simpa only [Set.sUnion_image, StrongAdmissibleOpen.setEmbedding_apply] using h.2.1
  identity V := ⟨fun _ hW ↦ (Set.mem_singleton_iff.mp hW).le, by simp, fun _ _ _ _ _ hψ ↦
    ⟨{⊤}, Set.finite_singleton ⊤, by simp, fun Y hY ↦ by
      rw [Set.mem_singleton_iff] at hY; subst hY; exact ⟨V, Set.mem_singleton V, fun y _ ↦ hψ y⟩⟩⟩
  restriction := by
    rintro V S ⟨_, hSu, hSref⟩ V' hV'
    refine ⟨by rintro _ ⟨W, -, rfl⟩; exact inf_le_right, ?_, fun B _ _ hB ψ hψ ↦ ?_⟩
    · ext x; simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
      exact ⟨fun ⟨_, ⟨_, _, rfl⟩, _, hx⟩ ↦ hx, fun hx ↦
        let ⟨W, hWS, hxW⟩ := Set.mem_iUnion₂.mp (hSu.symm ▸ SetLike.mem_coe.mpr (hV' hx))
        ⟨W ⊓ V', ⟨W, hWS, rfl⟩, hxW, hx⟩⟩
    · obtain ⟨F, hFfin, hFu, hFr⟩ := hSref B ψ fun y ↦ hV' (hψ y)
      exact ⟨F, hFfin, hFu, fun Y hY ↦ let ⟨W, hWS, hYW⟩ := hFr Y hY
        ⟨W ⊓ V', ⟨W, hWS, rfl⟩, fun y hy ↦ ⟨hYW hy, hψ y⟩⟩⟩
  transitive := by
    rintro V S T ⟨hSV, hSu, hSref⟩ hT
    refine ⟨fun Z hZ ↦ let ⟨W, hWS, hZW⟩ := Set.mem_iUnion₂.mp hZ
        ((hT W hWS).1 Z hZW).trans (hSV W hWS), ?_, fun B _ _ hB ψ hψ ↦ ?_⟩
    · ext x; simp only [Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨Z, ⟨W, hWS, hZW⟩, hxZ⟩ ↦ hSV W hWS ((hT W hWS).1 Z hZW hxZ), fun hxV ↦
        let ⟨W, hWS, hxW⟩ := Set.mem_iUnion₂.mp (hSu.symm ▸ hxV)
        let ⟨Z, hZW, hxZ⟩ := Set.mem_iUnion₂.mp ((hT W hWS).2.1.symm ▸ hxW)
        ⟨Z, ⟨W, hWS, hZW⟩, hxZ⟩⟩
    · obtain ⟨F, hFfin, hFu, hFr⟩ := hSref B ψ hψ
      refine biUnion_mapSubdomain_refinement hFfin hFu fun Y hY ↦ ?_
      obtain ⟨W, hWS, hYW⟩ := hFr Y hY
      obtain ⟨G, hGfin, hGu, hGr⟩ := (hT W hWS).2.2 Y.toAffinoidSubdomain.sections
        (Y.toAffinoidSubdomain.toSections.comp ψ) fun z ↦ by
          rw [IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out
            Y.toAffinoidSubdomain.isAffinoidAlgebra]; exact hYW (range_toSections_subset Y z)
      refine ⟨G, hGfin, hGu, fun U hUG ↦ let ⟨Z, hZT, hUZ⟩ := hGr U hUG
        ⟨Z, Set.mem_biUnion hWS hZT, fun y hy ↦ ?_⟩⟩
      rw [coe_mapSubdomain] at hy; obtain ⟨z, hzU, rfl⟩ := hy
      simpa only [Set.mem_preimage, IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out
        Y.toAffinoidSubdomain.isAffinoidAlgebra, Function.comp_apply] using hUZ hzU

/-- Explicit cover characterization for `strongGTopology` [BGR, §9.1.4/1]. -/
@[grind =] theorem strongGTopology_covers_iff {V : StrongAdmissibleOpen K A}
    {S : Set (StrongAdmissibleOpen K A)} :
    strongGTopology.Covers V S ↔ (∀ W ∈ S, W ≤ V) ∧
      (⋃ W ∈ S, (W : Set (MaximalSpectrum A))) = (V : Set _) ∧
      ∀ (B : Type u) [CommRing B] [Algebra K B] [hB : Fact (IsAffinoidAlgebra K B)]
        (ψ : A →ₐ[K] B), (∀ y, hB.out.maximalSpectrumComap ψ y ∈ V) →
        ∃ F : Set (RationalSubdomain K B), F.Finite ∧
          (⋃ Y ∈ F, (Y : Set (MaximalSpectrum B))) = Set.univ ∧
          ∀ Y ∈ F, ∃ W ∈ S, (Y : Set (MaximalSpectrum B)) ⊆ hB.out.maximalSpectrumComap ψ ⁻¹' W :=
  Iff.rfl

/-- **Saturation of `strongGTopology`** [BGR, §9.1.4/2]: `strongGTopology` satisfies (G0)–(G2). -/
theorem saturated_strongGTopology : (strongGTopology (K := K) (A := A)).Saturated where
  empty_mem_range := ⟨⊥, by simp⟩
  mem_range_of_covers := by
    intro V S hS V' hV'V hV'S; choose U hU using hV'S
    have hUcoe (W) (hW : W ∈ S) : (U W hW).carrier = V' ∩ (W : Set _) := hU W hW
    choose! R hRu hRref using fun W (hW : W ∈ S) ↦ (U W hW).isStrongAdmissibleOpen
    refine ⟨⟨V', ⋃ W ∈ S, R W, ?_, fun B _ _ hB ψ hψ ↦ ?_⟩, rfl⟩
    · ext x; simp only [Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨Z, ⟨W, hWS, hZR⟩, hxZ⟩ ↦
        (hUcoe W hWS ▸ (hRu W hWS ▸ Set.mem_biUnion hZR hxZ)).1, fun hxV' ↦
        let ⟨W, hWS, hxW⟩ := Set.mem_iUnion₂.mp (hS.2.1.symm ▸ hV'V hxV')
        let ⟨Z, hZR, hxZ⟩ := Set.mem_iUnion₂.mp
          ((hRu W hWS).symm ▸ (hUcoe W hWS).symm ▸ ⟨hxV', hxW⟩)
        ⟨Z, ⟨W, hWS, hZR⟩, hxZ⟩⟩
    · obtain ⟨F, hFfin, hFu, hFr⟩ := hS.2.2 B ψ fun y ↦ hV'V (hψ y)
      refine biUnion_mapSubdomain_refinement hFfin hFu fun Y hY ↦ ?_
      obtain ⟨W, hWS, hYW⟩ := hFr Y hY
      obtain ⟨G, hGfin, hGu, hGr⟩ := hRref W hWS Y.toAffinoidSubdomain.sections
        (Y.toAffinoidSubdomain.toSections.comp ψ) fun z ↦ by
          rw [hUcoe, IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out
            Y.toAffinoidSubdomain.isAffinoidAlgebra]
          exact ⟨hψ _, hYW (range_toSections_subset Y z)⟩
      refine ⟨G, hGfin, hGu, fun Z hZG ↦ let ⟨P, hPR, hZP⟩ := hGr Z hZG
        ⟨P, Set.mem_biUnion hWS hPR, fun y hy ↦ ?_⟩⟩
      rw [← SetLike.mem_coe, coe_mapSubdomain] at hy; obtain ⟨z, hzZ, rfl⟩ := hy
      simpa only [mem_comap, IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out
        Y.toAffinoidSubdomain.isAffinoidAlgebra, Function.comp_apply] using hZP hzZ
  covers_of_refinement := by
    intro V S R hSu hR hRS
    refine ⟨fun W hWS x hx ↦ SetLike.mem_coe.mp (by
      have hx' : x ∈ ⋃₀ (StrongAdmissibleOpen.setEmbedding '' S) :=
        Set.mem_sUnion.mpr ⟨(W : Set _), ⟨W, hWS, rfl⟩, hx⟩
      rwa [hSu, StrongAdmissibleOpen.setEmbedding_apply] at hx'),
      by simpa [Set.sUnion_image] using hSu, fun B _ _ hB ψ hψ ↦
      let ⟨F, hFfin, hFu, hFr⟩ := hR.2.2 B ψ hψ
      ⟨F, hFfin, hFu, fun Y hY ↦ let ⟨W, hWR, hYW⟩ := hFr Y hY
        let ⟨W', hW'S, hWW'⟩ := hRS W hWR; ⟨W', hW'S, hYW.trans (Set.preimage_mono hWW')⟩⟩⟩

/-- Identity of $\mathrm{Sp}(A)$ as a continuous map `strongGTopology → rationalGTopology`. -/
@[expose] noncomputable def strongToRationalId :
    (strongGTopology (K := K) (A := A)).ContinuousMap (rationalGTopology (K := K) (A := A)) where
  toFun := id; comap := StrongAdmissibleOpen.toStrong; coe_comap' _ := by simp
  covers_comap {U S} hS := by
    obtain ⟨hSU, R, hRS, hRfin, hRu⟩ := rationalGTopology_covers_iff.mp hS
    refine ⟨by rintro _ ⟨W, hW, rfl⟩; exact hSU W hW,
      by simpa only [Set.sUnion_image, setEmbedding_apply, Set.biUnion_image,
        StrongAdmissibleOpen.coe_toStrong] using (rationalGTopology (K := K) (A := A)).union_eq hS,
      fun B _ _ hB ψ hψ ↦ ⟨(fun W : RationalSubdomain K A ↦ W.comap ψ) '' R, hRfin.image _, ?_,
        by rintro _ ⟨W, hWR, rfl⟩
           exact ⟨StrongAdmissibleOpen.toStrong W, ⟨W, hRS hWR, rfl⟩, by simp⟩⟩⟩
    ext y; simp only [Set.mem_iUnion, Set.mem_image, exists_prop, Set.mem_univ, iff_true]
    have hyU : hB.out.maximalSpectrumComap ψ y ∈ (U : Set (MaximalSpectrum A)) :=
      SetLike.mem_coe.mpr ((StrongAdmissibleOpen.mem_toStrong U _).mp (hψ y))
    rw [← hRu, Set.sUnion_image] at hyU
    obtain ⟨W, hWR, hyW⟩ := Set.mem_iUnion₂.mp hyU
    exact ⟨W.comap ψ, ⟨W, hWR, rfl⟩, (mem_comap W ψ y).mpr hyW⟩

/-- Underlying function of `strongToRationalId` is the identity on $\mathrm{Sp}(A)$. -/
@[simp] theorem coe_strongToRationalId : ⇑(strongToRationalId (K := K) (A := A)) = id := rfl

/-- Pointwise evaluation of `strongToRationalId` is the identity on $\mathrm{Sp}(A)$. -/
@[simp] theorem strongToRationalId_apply (x : MaximalSpectrum A) :
    strongToRationalId (K := K) (A := A) x = x := rfl

/-- Preimage action of `strongToRationalId` embeds rational subdomains via `toStrong`. -/
@[simp] theorem strongToRationalId_comap (U : RationalSubdomain K A) :
    (strongToRationalId (K := K) (A := A)).comap U = StrongAdmissibleOpen.toStrong U := rfl

/-- Action of `strongToRationalId.comapFunctor` on objects. -/
theorem comapFunctor_strongToRationalId_obj (U : RationalSubdomain K A) :
    (strongToRationalId (K := K) (A := A)).comapFunctor.obj U =
      StrongAdmissibleOpen.toStrong U := by
  rw [GTopology.ContinuousMap.comapFunctor_obj, strongToRationalId_comap]

/-- **`strongGTopology` is slightly finer than `rationalGTopology`** [BGR, §9.1.4/2]. -/
theorem slightlyFiner_strongGTopology :
    (strongGTopology (K := K) (A := A)).SlightlyFiner (rationalGTopology (K := K) (A := A)) where
  exists_continuousMap := ⟨strongToRationalId, fun _ ↦ rfl⟩
  exists_covers V := by
    obtain ⟨R, hRu, hRref⟩ := V.isStrongAdmissibleOpen
    have hRu' : (⋃ U ∈ R, (U : Set (MaximalSpectrum A))) = (V : Set (MaximalSpectrum A)) := hRu
    refine ⟨StrongAdmissibleOpen.toStrong '' R,
      ⟨by rintro _ ⟨U, hUR, rfl⟩ x hx; exact SetLike.mem_coe.mp (hRu' ▸ Set.mem_biUnion hUR hx),
       by simpa only [Set.biUnion_image, StrongAdmissibleOpen.coe_toStrong] using hRu',
       fun B _ _ hB ψ hψ ↦ let ⟨F, hFfin, hFu, hFr⟩ := hRref B ψ hψ
        ⟨F, hFfin, hFu, fun Y hY ↦ let ⟨U, hUR, hYU⟩ := hFr Y hY
          ⟨StrongAdmissibleOpen.toStrong U, ⟨U, hUR, rfl⟩, by
            simpa only [StrongAdmissibleOpen.coe_toStrong, coe_comap] using
              SetLike.coe_subset_coe.mpr hYU⟩⟩⟩, by rintro _ ⟨U, -, rfl⟩; exact ⟨U, by simp⟩⟩
  exists_refinement {U V S} hVU hS := by
    have hVU' : (V : Set (MaximalSpectrum A)) = U := by
      simpa only [StrongAdmissibleOpen.setEmbedding_apply, setEmbedding_apply] using hVU
    obtain ⟨F, hFfin, hFu, hFr⟩ := hS.2.2 U.toAffinoidSubdomain.sections
      U.toAffinoidSubdomain.toSections fun y ↦
        SetLike.mem_coe.mp (hVU'.symm ▸ range_toSections_subset U y)
    refine ⟨U.mapSubdomain '' F, ?_, by
      rintro _ ⟨Y, hYF, rfl⟩; obtain ⟨W, hWS, hYW⟩ := hFr Y hYF
      exact ⟨W, hWS, fun x hx ↦ by
        rw [setEmbedding_apply, coe_mapSubdomain] at hx; obtain ⟨y, hyY, rfl⟩ := hx
        rw [StrongAdmissibleOpen.setEmbedding_apply]; exact hYW hyY⟩⟩
    rw [rationalGTopology_covers_iff_of_finite (hFfin.image _)]
    ext x; simp only [Set.sUnion_image, Set.mem_iUnion, Set.mem_image, exists_prop]
    exact ⟨fun ⟨_, ⟨Y, _, rfl⟩, hx⟩ ↦ let ⟨y, _, hy⟩ := (coe_mapSubdomain U Y) ▸ hx
      hy ▸ range_toSections_subset U y, fun hxU ↦
      let ⟨y, hy⟩ := exists_preimage_of_mem hxU
      let ⟨Y, hYF, hyY⟩ := Set.mem_iUnion₂.mp (hFu.symm ▸ Set.mem_univ y)
      ⟨U.mapSubdomain Y, ⟨Y, hYF, rfl⟩, (coe_mapSubdomain U Y).symm ▸ ⟨y, hyY, hy⟩⟩⟩

omit [IsUltrametricDist K] [CompleteSpace K] hA in
/-- The topology generated by `RationalSubdomain.setEmbedding` is `rationalCanonicalTopology`. -/
theorem generateFrom_range_setEmbedding_eq :
    generateFrom (Set.range (setEmbedding (K := K) (A := A))) =
      AffinoidSubdomain.rationalCanonicalTopology K A := by
  rw [AffinoidSubdomain.rationalCanonicalTopology_def]
  congr 1; ext S
  exact ⟨fun ⟨U, h⟩ ↦ (setEmbedding_apply U ▸ h) ▸ U.isRationalDomain,
    fun hS ↦ ⟨⟨S, hS⟩, setEmbedding_apply _⟩⟩

/-- The topology generated by `StrongAdmissibleOpen.setEmbedding` is `rationalCanonicalTopology`. -/
theorem generateFrom_range_strongSetEmbedding_eq :
    generateFrom (Set.range (StrongAdmissibleOpen.setEmbedding (K := K) (A := A))) =
      AffinoidSubdomain.rationalCanonicalTopology K A :=
  (PaperLib.GTopology.SlightlyFiner.generateFrom_eq
    (slightlyFiner_strongGTopology (K := K) (A := A))).trans
    generateFrom_range_setEmbedding_eq
end StrongGTopologyDef

/-! ### Strong structure sheaf and strong module sheaves -/
section StrongStructureSheaf
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]
/-- Dense-subsite equivalence of `CommAlgCat K`-sheaves [BGR, §9.2.3/1]. -/
@[expose] noncomputable def strongAlgSheafEquiv :
    Sheaf (rationalGTopology (K := K) (A := A)).grothendieckTopology (CommAlgCat.{u} K) ≌
      Sheaf (strongGTopology (K := K) (A := A)).grothendieckTopology (CommAlgCat.{u} K) :=
  have := (slightlyFiner_strongGTopology (K := K) (A := A)).isDenseSubsite strongToRationalId_apply
  Functor.IsDenseSubsite.sheafEquiv _ _ (strongToRationalId (K := K) (A := A)).comapFunctor _

/-- The rational coordinate sheaf $\mathcal{O}_{\mathrm{rat}}$ bundled on `rationalGTopology`. -/
@[expose] noncomputable def rationalStructureSheaf :
    Sheaf (rationalGTopology (K := K) (A := A)).grothendieckTopology (CommAlgCat.{u} K) :=
  ⟨presheaf, isSheaf_presheaf⟩

/-- **The strong structure sheaf** $\mathcal{O}_{\mathrm{Sp}(A)}^{\mathrm{str}}$ on
`strongGTopology`, uniquely extending `RationalSubdomain.presheaf`. -/
@[expose] noncomputable def strongStructureSheaf :
    Sheaf (strongGTopology (K := K) (A := A)).grothendieckTopology (CommAlgCat.{u} K) :=
  (strongAlgSheafEquiv (K := K) (A := A)).functor.obj rationalStructureSheaf

/-- Definitional unfolding of `strongStructureSheaf` via `strongAlgSheafEquiv`. -/
theorem strongStructureSheaf_def :
    strongStructureSheaf (K := K) (A := A) =
      (strongAlgSheafEquiv (K := K) (A := A)).functor.obj rationalStructureSheaf := (rfl)

/-- Underlying commutative-ring presheaf of `strongStructureSheaf`. -/
@[expose] noncomputable def strongRingPresheaf : (StrongAdmissibleOpen K A)ᵒᵖ ⥤ CommRingCat.{u} :=
  (strongStructureSheaf (K := K) (A := A)).obj ⋙ forget₂ (CommAlgCat.{u} K) CommRingCat.{u}

/-- Definitional unfolding of `strongRingPresheaf`. -/
theorem strongRingPresheaf_def : strongRingPresheaf (K := K) (A := A) =
    (strongStructureSheaf (K := K) (A := A)).obj ⋙
      forget₂ (CommAlgCat.{u} K) CommRingCat.{u} := (rfl)

/-- Natural isomorphism restricting `strongStructureSheaf` to `RationalSubdomain.presheaf`. -/
@[expose] noncomputable def strongStructureSheafRestrictIso :
    (strongToRationalId (K := K) (A := A)).comapFunctor.op ⋙
        (strongStructureSheaf (K := K) (A := A)).obj ≅
      presheaf (K := K) (A := A) :=
  (sheafToPresheaf _ _).mapIso
    ((strongAlgSheafEquiv (K := K) (A := A)).unitIso.app rationalStructureSheaf).symm

/-- Definitional unfolding of `strongStructureSheafRestrictIso`. -/
theorem strongStructureSheafRestrictIso_def :
    strongStructureSheafRestrictIso (K := K) (A := A) =
      (sheafToPresheaf _ _).mapIso
        ((strongAlgSheafEquiv (K := K) (A := A)).unitIso.app rationalStructureSheaf).symm := (rfl)

/-- Canonical $K$-algebra isomorphism $\mathcal{O}^{\mathrm{str}}(U) \simeq_K \mathcal{O}(U)$
for every $U \in \mathrm{Rat}(\mathrm{Sp}(A))$. -/
@[expose] noncomputable def strongStructureSheafToStrongAlgEquiv (U : RationalSubdomain K A) :
    ((strongStructureSheaf (K := K) (A := A)).obj.obj (op (StrongAdmissibleOpen.toStrong U)) :
      Type u) ≃ₐ[K] U.toAffinoidSubdomain.sections :=
  CommAlgCat.algEquivOfIso (((strongStructureSheaf (K := K) (A := A)).obj.mapIso
      (eqToIso (congrArg op (comapFunctor_strongToRationalId_obj U).symm))) ≪≫
    (strongStructureSheafRestrictIso (K := K) (A := A)).app (op U))

/-- Pointwise evaluation formula for `strongStructureSheafToStrongAlgEquiv U`. -/
theorem strongStructureSheafToStrongAlgEquiv_apply (U : RationalSubdomain K A)
    (s : (strongStructureSheaf (K := K) (A := A)).obj.obj (op (StrongAdmissibleOpen.toStrong U))) :
    strongStructureSheafToStrongAlgEquiv U s =
      (strongStructureSheafRestrictIso (K := K) (A := A)).hom.app (op U)
        ((strongStructureSheaf (K := K) (A := A)).obj.map
          (eqToHom (congrArg op (comapFunctor_strongToRationalId_obj U).symm)) s) := (rfl)

/-- Naturality of `strongStructureSheafToStrongAlgEquiv` under rational inclusions $U \le V$. -/
theorem strongStructureSheafToStrongAlgEquiv_map {U V : RationalSubdomain K A} (h : U ≤ V)
    (s : (strongStructureSheaf (K := K) (A := A)).obj.obj (op (StrongAdmissibleOpen.toStrong V))) :
    strongStructureSheafToStrongAlgEquiv U
        ((strongStructureSheaf (K := K) (A := A)).obj.map
          (homOfLE (StrongAdmissibleOpen.toStrong_le_iff.mpr h)).op s) =
      AffinoidSubdomain.restrict (toAffinoidSubdomain.monotone h)
        (strongStructureSheafToStrongAlgEquiv V s) := by
  let F := (strongStructureSheaf (K := K) (A := A)).obj
  let r := (strongStructureSheafRestrictIso (K := K) (A := A)).hom
  have hmap : F.map (eqToHom (congrArg op (comapFunctor_strongToRationalId_obj V).symm)) ≫
      ((strongToRationalId (K := K) (A := A)).comapFunctor.op ⋙ F).map (homOfLE h).op =
      F.map (homOfLE (StrongAdmissibleOpen.toStrong_le_iff.mpr h)).op ≫
        F.map (eqToHom (congrArg op (comapFunctor_strongToRationalId_obj U).symm)) := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp]; exact congrArg F.map (Subsingleton.elim _ _)
  exact congrArg (fun k ↦ k s) (show F.map (homOfLE _).op ≫ (F.map (eqToHom _) ≫ r.app (op U)) =
      (F.map (eqToHom _) ≫ r.app (op V)) ≫ presheaf.map (homOfLE h).op by
    rw [← Category.assoc, ← hmap, Category.assoc, r.naturality (homOfLE h).op, Category.assoc])

/-- Canonical $K$-algebra isomorphism on global sections
$\Gamma(\mathbf{Sp}(A), \mathcal{O}^{\mathrm{str}}) \simeq_K A$. -/
@[expose] noncomputable def strongGlobalSectionsAlgEquiv :
    ((strongStructureSheaf (K := K) (A := A)).obj.obj (op ⊤) : Type u) ≃ₐ[K] A :=
  (CommAlgCat.algEquivOfIso ((strongStructureSheaf (K := K) (A := A)).obj.mapIso
      (eqToIso StrongAdmissibleOpen.toStrong_top).op)).trans
    ((strongStructureSheafToStrongAlgEquiv (⊤ : RationalSubdomain K A)).trans
      globalSectionsAlgEquiv)

/-- Pointwise evaluation formula for `strongGlobalSectionsAlgEquiv`. -/
theorem strongGlobalSectionsAlgEquiv_apply
    (s : (strongStructureSheaf (K := K) (A := A)).obj.obj (op ⊤)) :
    strongGlobalSectionsAlgEquiv s =
      globalSectionsAlgEquiv
        (strongStructureSheafToStrongAlgEquiv (⊤ : RationalSubdomain K A)
          ((strongStructureSheaf (K := K) (A := A)).obj.map
            (eqToHom StrongAdmissibleOpen.toStrong_top).op s)) := (rfl)

/-- **Dense-subsite uniqueness for sheaf morphisms out of `strongStructureSheaf`**. -/
theorem strongStructureSheaf_hom_ext
    {F : Sheaf (strongGTopology (K := K) (A := A)).grothendieckTopology (CommAlgCat.{u} K)}
    {α₁ α₂ : (strongStructureSheaf (K := K) (A := A)).obj ⟶ F.obj}
    (h : ∀ U : RationalSubdomain K A,
      α₁.app (op (StrongAdmissibleOpen.toStrong U)) =
        α₂.app (op (StrongAdmissibleOpen.toStrong U))) : α₁ = α₂ :=
  congrArg InducedCategory.Hom.hom <|
    (strongAlgSheafEquiv (K := K) (A := A)).inverse.map_injective <| Sheaf.hom_ext <|
      NatTrans.ext <| funext fun ⟨U⟩ ↦ by
        change α₁.app (op ((strongToRationalId (K := K) (A := A)).comapFunctor.obj U)) =
          α₂.app (op ((strongToRationalId (K := K) (A := A)).comapFunctor.obj U))
        rw [comapFunctor_strongToRationalId_obj]; exact h U
end StrongStructureSheaf

section StrongModuleSheaf
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]
/-- Dense-subsite equivalence of `ModuleCat K`-sheaves [BGR, §9.2.3/1]. -/
@[expose] noncomputable def strongModSheafEquiv :
    Sheaf (rationalGTopology (K := K) (A := A)).grothendieckTopology (ModuleCat.{u} K) ≌
      Sheaf (strongGTopology (K := K) (A := A)).grothendieckTopology (ModuleCat.{u} K) :=
  have := (slightlyFiner_strongGTopology (K := K) (A := A)).isDenseSubsite strongToRationalId_apply
  Functor.IsDenseSubsite.sheafEquiv _ _ (strongToRationalId (K := K) (A := A)).comapFunctor _

/-- The associated module sheaf $\widetilde{M}|_{\mathrm{Rat}(\mathrm{Sp}(A))}$ on
`rationalGTopology`. -/
@[expose] noncomputable def rationalModuleSheaf (M : Type u) [AddCommGroup M] [Module A M] :
    Sheaf (rationalGTopology (K := K) (A := A)).grothendieckTopology (ModuleCat.{u} K) :=
  ⟨modulePresheaf M, isSheaf_modulePresheaf M⟩

private noncomputable def rationalModuleSheafMap {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (ψ : M →ₗ[A] N) :
    rationalModuleSheaf (K := K) (A := A) M ⟶ rationalModuleSheaf (K := K) (A := A) N :=
  ObjectProperty.homMk (Functor.whiskerLeft toAffinoidSubdomain.monotone.functor.op
    (AffinoidSubdomain.modulePresheafMap ψ))

private theorem rationalModuleSheafMap_app_apply {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (ψ : M →ₗ[A] N) (U : RationalSubdomain K A)
    (y : U.toAffinoidSubdomain.moduleSections M) :
    (rationalModuleSheafMap (K := K) (A := A) ψ).hom.app (op U) y =
      U.toAffinoidSubdomain.mapModuleSections ψ y :=
  (congrArg (fun f : U.toAffinoidSubdomain.moduleSections M →ₗ[K]
      U.toAffinoidSubdomain.moduleSections N ↦ f y)
    (AffinoidSubdomain.modulePresheafMap_def ψ U.toAffinoidSubdomain)).trans
    (AffinoidSubdomain.mapModuleSectionsK_apply U.toAffinoidSubdomain ψ y)

/-- **The strong associated module sheaf** $\widetilde{M}^{\mathrm{str}}$ on `strongGTopology`. -/
@[expose] noncomputable def strongModuleSheaf (M : Type u) [AddCommGroup M] [Module A M] :
    Sheaf (strongGTopology (K := K) (A := A)).grothendieckTopology (ModuleCat.{u} K) :=
  (strongModSheafEquiv (K := K) (A := A)).functor.obj (rationalModuleSheaf M)

/-- Definitional unfolding of `strongModuleSheaf M` via `strongModSheafEquiv`. -/
theorem strongModuleSheaf_def (M : Type u) [AddCommGroup M] [Module A M] :
    strongModuleSheaf (K := K) (A := A) M =
      (strongModSheafEquiv (K := K) (A := A)).functor.obj (rationalModuleSheaf M) := (rfl)

/-- Functorial action of an $A$-linear map on `strongModuleSheaf`. -/
noncomputable def strongModuleSheafMap {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (ψ : M →ₗ[A] N) :
    strongModuleSheaf (K := K) (A := A) M ⟶ strongModuleSheaf (K := K) (A := A) N :=
  (strongModSheafEquiv (K := K) (A := A)).functor.map (rationalModuleSheafMap ψ)

private theorem strongModuleSheafMap_add {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (ψ₁ ψ₂ : M →ₗ[A] N) (V : StrongAdmissibleOpen K A)
    (z : (strongModuleSheaf (K := K) (A := A) M).obj.obj (op V)) :
    (strongModuleSheafMap (K := K) (A := A) (ψ₁ + ψ₂)).hom.app (op V) z =
      (strongModuleSheafMap (K := K) (A := A) ψ₁).hom.app (op V) z +
        (strongModuleSheafMap (K := K) (A := A) ψ₂).hom.app (op V) z := by
  let e := strongModSheafEquiv (K := K) (A := A)
  have hsum : strongModuleSheafMap (K := K) (A := A) (ψ₁ + ψ₂) =
      ObjectProperty.homMk ((strongModuleSheafMap ψ₁).hom + (strongModuleSheafMap ψ₂).hom) := by
    apply e.inverse.map_injective; apply Sheaf.hom_ext
    change (e.inverse.map (e.functor.map (rationalModuleSheafMap (ψ₁ + ψ₂)))).hom =
      (e.inverse.map (e.functor.map (rationalModuleSheafMap ψ₁))).hom +
        (e.inverse.map (e.functor.map (rationalModuleSheafMap ψ₂))).hom
    rw [e.inv_fun_map, e.inv_fun_map, e.inv_fun_map]; ext ⟨U⟩ x
    let y : U.toAffinoidSubdomain.moduleSections M :=
      (e.unitIso.inv.app (rationalModuleSheaf M)).hom.app (op U) x
    change (e.unitIso.hom.app (rationalModuleSheaf N)).hom.app (op U)
        ((rationalModuleSheafMap (K := K) (A := A) (ψ₁ + ψ₂)).hom.app (op U) y) =
      (e.unitIso.hom.app (rationalModuleSheaf N)).hom.app (op U)
        ((rationalModuleSheafMap (K := K) (A := A) ψ₁).hom.app (op U) y) +
      (e.unitIso.hom.app (rationalModuleSheaf N)).hom.app (op U)
        ((rationalModuleSheafMap (K := K) (A := A) ψ₂).hom.app (op U) y)
    rw [← map_add]; congr 1
    rw [rationalModuleSheafMap_app_apply, rationalModuleSheafMap_app_apply,
      rationalModuleSheafMap_app_apply]
    induction y using TensorProduct.inductionOn with
    | tmul s m =>
      simp only [AffinoidSubdomain.mapModuleSections_tmul, LinearMap.add_apply,
        TensorProduct.tmul_add]; rfl
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; abel
  exact congrArg (fun k ↦ k.hom.app (op V) z) hsum

/-- Canonical $A$-module structure on sections of `strongModuleSheaf M`. -/
noncomputable instance (priority := 900) instModuleStrongModuleSheafSections
    (M : Type u) [AddCommGroup M] [Module A M] (V : StrongAdmissibleOpen K A) :
    Module A ((strongModuleSheaf (K := K) (A := A) M).obj.obj (op V)) where
  smul a z := (strongModuleSheafMap (K := K) (A := A) (LinearMap.lsmul A M a)).hom.app (op V) z
  one_smul z := by
    have h1 : rationalModuleSheafMap (K := K) (A := A) (LinearMap.lsmul A M 1) = 𝟙 _ := by
      rw [show LinearMap.lsmul A M (1 : A) = LinearMap.id by ext m; simp]
      exact Sheaf.hom_ext <| NatTrans.ext <| funext fun ⟨U⟩ ↦ congrArg (fun f ↦
        f.app (op U.toAffinoidSubdomain)) (AffinoidSubdomain.modulePresheafMap_id (K := K) (M := M))
    exact (congrArg (fun k ↦ ((strongModSheafEquiv (K := K) (A := A)).functor.map k).hom.app
      (op V) z) h1).trans (by rw [CategoryTheory.Functor.map_id]; rfl)
  mul_smul a b z := by
    have hmul : rationalModuleSheafMap (K := K) (A := A) (LinearMap.lsmul A M (a * b)) =
        rationalModuleSheafMap (LinearMap.lsmul A M b) ≫
          rationalModuleSheafMap (LinearMap.lsmul A M a) := by
      rw [show LinearMap.lsmul A M (a * b) = (LinearMap.lsmul A M a).comp (LinearMap.lsmul A M b)
        by ext m; exact mul_smul a b m]
      exact Sheaf.hom_ext <| NatTrans.ext <| funext fun ⟨U⟩ ↦ congrArg (fun f ↦
        f.app (op U.toAffinoidSubdomain))
        (AffinoidSubdomain.modulePresheafMap_comp (K := K)
          (LinearMap.lsmul A M b) (LinearMap.lsmul A M a))
    exact (congrArg (fun k ↦ ((strongModSheafEquiv (K := K) (A := A)).functor.map k).hom.app
      (op V) z) hmul).trans (by rw [CategoryTheory.Functor.map_comp]; rfl)
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  add_smul a b z := by
    change (strongModuleSheafMap (K := K) (A := A) (LinearMap.lsmul A M (a + b))).hom.app
      (op V) z = _
    rw [show LinearMap.lsmul A M (a + b) = LinearMap.lsmul A M a + LinearMap.lsmul A M b
      by ext m; exact add_smul a b m, strongModuleSheafMap_add]; rfl
  zero_smul z := by
    have h0 := strongModuleSheafMap_add (K := K) (A := A) (LinearMap.lsmul A M (0 : A))
      (LinearMap.lsmul A M 0) V z
    rw [show LinearMap.lsmul A M (0 : A) + LinearMap.lsmul A M 0 = LinearMap.lsmul A M 0
      by ext m; simp] at h0
    exact add_right_cancel (h0.symm.trans (zero_add _).symm)

/-- Natural isomorphism restricting `strongModuleSheaf M` to `modulePresheaf M`. -/
@[expose] noncomputable def strongModuleSheafRestrictIso (M : Type u) [AddCommGroup M]
    [Module A M] :
    (strongToRationalId (K := K) (A := A)).comapFunctor.op ⋙
        (strongModuleSheaf (K := K) (A := A) M).obj ≅
      modulePresheaf (K := K) (A := A) M :=
  (sheafToPresheaf _ _).mapIso
    ((strongModSheafEquiv (K := K) (A := A)).unitIso.app (rationalModuleSheaf M)).symm

/-- Definitional unfolding of `strongModuleSheafRestrictIso M`. -/
theorem strongModuleSheafRestrictIso_def (M : Type u) [AddCommGroup M] [Module A M] :
    strongModuleSheafRestrictIso (K := K) (A := A) M =
      (sheafToPresheaf _ _).mapIso
        ((strongModSheafEquiv (K := K) (A := A)).unitIso.app (rationalModuleSheaf M)).symm := (rfl)

/-- Canonical $A$-linear isomorphism $\widetilde{M}^{\mathrm{str}}(U) \simeq_A \widetilde{M}(U)$
for every $U \in \mathrm{Rat}(\mathrm{Sp}(A))$. -/
noncomputable def strongModuleSheafToStrongLinearEquiv
    (M : Type u) [AddCommGroup M] [Module A M] (U : RationalSubdomain K A) :
    ((strongModuleSheaf (K := K) (A := A) M).obj.obj (op (StrongAdmissibleOpen.toStrong U)) :
      Type u) ≃ₗ[A] U.toAffinoidSubdomain.moduleSections M :=
  let hU : op (StrongAdmissibleOpen.toStrong U) =
      op ((strongToRationalId (K := K) (A := A)).comapFunctor.obj U) :=
    congrArg op (comapFunctor_strongToRationalId_obj U).symm
  let isoU := (((strongModuleSheaf (K := K) (A := A) M).obj.mapIso (eqToIso hU)) ≪≫
    (strongModuleSheafRestrictIso (K := K) (A := A) M).app (op U)).toLinearEquiv
  { toFun := isoU, invFun := isoU.symm, left_inv := isoU.left_inv, right_inv := isoU.right_inv,
    map_add' := isoU.map_add'
    map_smul' := fun a z ↦ by
      have happ := congrArg (fun k ↦ k.hom.app (op U)
        ((strongModuleSheaf (K := K) (A := A) M).obj.map (eqToHom hU) z))
        ((strongModSheafEquiv (K := K) (A := A)).unitIso.inv.naturality
          (rationalModuleSheafMap (K := K) (A := A) (LinearMap.lsmul A M a)))
      have hlhs := congrArg (fun k ↦ k z) ((strongModuleSheafMap (K := K) (A := A)
        (LinearMap.lsmul A M a)).hom.naturality (eqToHom hU))
      have hlsmul (y : U.toAffinoidSubdomain.moduleSections M) :
          (rationalModuleSheafMap (K := K) (A := A) (LinearMap.lsmul A M a)).hom.app (op U) y =
            a • y := by
        rw [rationalModuleSheafMap_app_apply]
        induction y using TensorProduct.inductionOn with
        | tmul s m =>
          rw [AffinoidSubdomain.mapModuleSections_tmul, LinearMap.lsmul_apply,
            TensorProduct.smul_tmul', TensorProduct.smul_tmul]
        | add y₁ y₂ h₁ h₂ => rw [map_add, smul_add, h₁, h₂]
      exact ((congrArg (fun x ↦ ((strongModSheafEquiv (K := K) (A := A)).unitIso.inv.app
        (rationalModuleSheaf M)).hom.app (op U) x) hlhs).symm.trans happ).trans (hlsmul (isoU z)) }

/-- Canonical $A$-linear isomorphism on global sections
$\Gamma(\mathbf{Sp}(A), \widetilde{M}^{\mathrm{str}}) \simeq_A M$. -/
noncomputable def strongGlobalModuleSectionsLinearEquiv
    (M : Type u) [AddCommGroup M] [Module A M] :
    ((strongModuleSheaf (K := K) (A := A) M).obj.obj (op ⊤) : Type u) ≃ₗ[A] M :=
  let eqIso := ((strongModuleSheaf (K := K) (A := A) M).obj.mapIso
    (eqToIso StrongAdmissibleOpen.toStrong_top).op).toLinearEquiv
  ({ toFun := eqIso, invFun := eqIso.symm, left_inv := eqIso.left_inv,
     right_inv := eqIso.right_inv, map_add' := eqIso.map_add'
     map_smul' := fun a z ↦ (congrArg (fun k ↦ k z)
       ((strongModuleSheafMap (K := K) (A := A) (LinearMap.lsmul A M a)).hom.naturality
         (eqToHom StrongAdmissibleOpen.toStrong_top).op)).symm } : _ ≃ₗ[A] _).trans
    ((strongModuleSheafToStrongLinearEquiv M ⊤).trans (globalModuleSectionsLinearEquiv M))
end StrongModuleSheaf

/-! ### Rational-site stalks, locality, and residue fields -/
section RationalStalk
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]
/-- Rational-site stalk $\varinjlim_{x \in U \in \mathrm{Rat}(\mathrm{Sp}(A))} \mathcal{O}(U)$. -/
@[expose] noncomputable def stalk (x : MaximalSpectrum A) : CommRingCat.{u} :=
  ((rationalGTopology (K := K) (A := A)).point x).presheafFiber.obj ringPresheaf

/-- Site-fiber formula for `RationalSubdomain.stalk x`. -/
theorem stalk_def (x : MaximalSpectrum A) : stalk (K := K) x =
    ((rationalGTopology (K := K) (A := A)).point x).presheafFiber.obj ringPresheaf := rfl

/-- Canonical $K$-algebra structure on `RationalSubdomain.stalk x`. -/
noncomputable instance instAlgebraStalk (x : MaximalSpectrum A) : Algebra K (stalk (K := K) x) :=
  RingHom.toAlgebra ((((rationalGTopology (K := K) (A := A)).point x).toPresheafFiber ⊤
    ((rationalGTopology (K := K) (A := A)).pointElement x
      (by rw [setEmbedding_apply]; exact mem_top x))
    ringPresheaf).hom.comp (algebraMap K (⊤ : RationalSubdomain K A).toAffinoidSubdomain.sections))

/-- Canonical $K$-algebra germ map $\mathcal{O}(U) \toₐ[K] \mathcal{O}_{\mathrm{rat}, x}$. -/
noncomputable def germ (x : MaximalSpectrum A) (U : RationalSubdomain K A) (hx : x ∈ U) :
    U.toAffinoidSubdomain.sections →ₐ[K] stalk (K := K) x where
  toRingHom := (((rationalGTopology (K := K) (A := A)).point x).toPresheafFiber U
    ((rationalGTopology (K := K) (A := A)).pointElement x (by rw [setEmbedding_apply]; exact hx))
    ringPresheaf).hom
  commutes' c := by
    have hw := ((rationalGTopology (K := K) (A := A)).point x).toPresheafFiber_w_apply
      (homOfLE (le_top : U ≤ ⊤))
      ((rationalGTopology (K := K) (A := A)).pointElement x (by rw [setEmbedding_apply]; exact hx))
      ringPresheaf (algebraMap K (⊤ : RationalSubdomain K A).toAffinoidSubdomain.sections c)
    rw [Subsingleton.elim (((rationalGTopology (K := K) (A := A)).point x).fiber.map
      (homOfLE (le_top : U ≤ ⊤)) _) ((rationalGTopology (K := K) (A := A)).pointElement x
      (by rw [setEmbedding_apply]; exact mem_top x))] at hw
    exact (congrArg _ (AlgHom.commutes
      (AffinoidSubdomain.restrict (toAffinoidSubdomain.monotone le_top)) c)).symm.trans hw

/-- Underlying ring homomorphism formula for `RationalSubdomain.germ x U hx`. -/
theorem germ_def (x : MaximalSpectrum A) (U : RationalSubdomain K A) (hx : x ∈ U) :
    (germ x U hx).toRingHom = (((rationalGTopology (K := K) (A := A)).point x).toPresheafFiber U
      ((rationalGTopology (K := K) (A := A)).pointElement x (by rw [setEmbedding_apply]; exact hx))
      ringPresheaf).hom := by rfl

/-- Global germ homomorphism $A \toₐ[K] \mathcal{O}_{\mathrm{rat}, x}$. -/
@[expose] noncomputable def toStalk (x : MaximalSpectrum A) : A →ₐ[K] stalk (K := K) x :=
  (germ x ⊤ (mem_top x)).comp (⊤ : RationalSubdomain K A).toAffinoidSubdomain.toSections

/-- Definitional unfolding of `RationalSubdomain.toStalk x` via the top rational subdomain. -/
theorem toStalk_def (x : MaximalSpectrum A) : toStalk (K := K) x =
    (germ x ⊤ (mem_top x)).comp (⊤ : RationalSubdomain K A).toAffinoidSubdomain.toSections := rfl

/-- Taking the rational germ at $x$ commutes with restriction of sections along $U \le V$. -/
@[simp] theorem germ_restrict (x : MaximalSpectrum A) {U V : RationalSubdomain K A} (h : U ≤ V)
    (hx : x ∈ U) (s : V.toAffinoidSubdomain.sections) :
    germ x U hx (AffinoidSubdomain.restrict (toAffinoidSubdomain.monotone h) s) =
      germ x V (h hx) s := by
  have hw := ((rationalGTopology (K := K) (A := A)).point x).toPresheafFiber_w_apply (homOfLE h)
    ((rationalGTopology (K := K) (A := A)).pointElement x (by rw [setEmbedding_apply]; exact hx))
    ringPresheaf s
  rwa [Subsingleton.elim (((rationalGTopology (K := K) (A := A)).point x).fiber.map (homOfLE h) _)
    ((rationalGTopology (K := K) (A := A)).pointElement x
      (by rw [setEmbedding_apply]; exact h hx))] at hw

/-- The rational germ at $x$ of a global element $a \in A$ restricted to $U \ni x$ equals
`toStalk x a`. -/
@[simp] theorem germ_toSections (x : MaximalSpectrum A) (U : RationalSubdomain K A) (hx : x ∈ U)
    (a : A) : germ x U hx (U.toAffinoidSubdomain.toSections a) = toStalk x a := by
  rw [toStalk_def, AlgHom.comp_apply, ← germ_restrict x (le_top : U ≤ ⊤) hx,
    AffinoidSubdomain.restrict_toSections]

/-- Every element of `RationalSubdomain.stalk x` is the germ of a section on a rational domain. -/
theorem exists_germ_eq (x : MaximalSpectrum A) (z : stalk (K := K) x) :
    ∃ (U : RationalSubdomain K A) (hx : x ∈ U) (s : U.toAffinoidSubdomain.sections),
      germ x U hx s = z :=
  let ⟨U, hx, s, hs⟩ :=
    (rationalGTopology (K := K) (A := A)).exists_toPresheafFiber_pointElement_eq
      (P := ringPresheaf) z
  ⟨U, SetLike.mem_coe.mp (by rwa [← setEmbedding_apply]), s, (congrArg (fun p ↦
    (((rationalGTopology (K := K) (A := A)).point x).toPresheafFiber U p ringPresheaf) s)
    (Subsingleton.elim _ _)).trans hs⟩

/-- Germs over rational subdomains agree iff they restrict equally to a smaller rational domain. -/
theorem germ_eq_germ_iff {x : MaximalSpectrum A} {U V : RationalSubdomain K A} (hU : x ∈ U)
    (hV : x ∈ V) (s : U.toAffinoidSubdomain.sections) (t : V.toAffinoidSubdomain.sections) :
    germ x U hU s = germ x V hV t ↔
      ∃ (W : RationalSubdomain K A) (hWU : W ≤ U) (hWV : W ≤ V),
        x ∈ W ∧ AffinoidSubdomain.restrict (toAffinoidSubdomain.monotone hWU) s =
          AffinoidSubdomain.restrict (toAffinoidSubdomain.monotone hWV) t :=
  ((rationalGTopology (K := K) (A := A)).toPresheafFiber_pointElement_eq_iff (P := ringPresheaf)
    (by rw [setEmbedding_apply]; exact hU) (by rw [setEmbedding_apply]; exact hV) s t).trans
    ⟨fun ⟨W, h₁, h₂, hxW, hst⟩ ↦
      ⟨W, h₁, h₂, SetLike.mem_coe.mp (by rwa [← setEmbedding_apply]), hst⟩,
     fun ⟨W, h₁, h₂, hxW, hst⟩ ↦ ⟨W, h₁, h₂, by rw [setEmbedding_apply]; exact hxW, hst⟩⟩

private noncomputable def stalkToAffinoidCocone (x : MaximalSpectrum A) (U : RationalSubdomain K A)
    (h : ((rationalGTopology (K := K) (A := A)).point x).fiber.obj U) :
    (ringPresheaf (K := K) (A := A)).obj (op U) ⟶
      CommRingCat.of (AffinoidSubdomain.stalk (K := K) x) :=
  CommRingCat.ofHom (AffinoidSubdomain.germ x U.toAffinoidSubdomain
    ((mem_toAffinoidSubdomain U x).mpr (SetLike.mem_coe.mp (by
      simpa only [setEmbedding_apply] using h.down.down)))).toRingHom

private theorem stalkToAffinoidCocone_w (x : MaximalSpectrum A) ⦃U V : RationalSubdomain K A⦄
    (f : U ⟶ V) (h : ((rationalGTopology (K := K) (A := A)).point x).fiber.obj U) :
    (ringPresheaf (K := K) (A := A)).map f.op ≫ stalkToAffinoidCocone x U h =
      stalkToAffinoidCocone x V
        (((rationalGTopology (K := K) (A := A)).point x).fiber.map f h) :=
  CommRingCat.hom_ext <| RingHom.ext fun (s : V.toAffinoidSubdomain.sections) ↦
    AffinoidSubdomain.germ_restrict x (toAffinoidSubdomain.monotone (leOfHom f)) _ s

/-- Canonical comparison homomorphism from the rational-site stalk to the weak affinoid stalk. -/
noncomputable def stalkToAffinoidStalk (x : MaximalSpectrum A) :
    stalk (K := K) x →ₐ[K] AffinoidSubdomain.stalk (K := K) x where
  toRingHom := (((rationalGTopology (K := K) (A := A)).point x).presheafFiberDesc
    (stalkToAffinoidCocone x) (stalkToAffinoidCocone_w x)).hom
  commutes' c := (congrArg (fun k ↦
      k (algebraMap K (⊤ : RationalSubdomain K A).toAffinoidSubdomain.sections c))
    (((rationalGTopology (K := K) (A := A)).point x).toPresheafFiber_presheafFiberDesc
      (stalkToAffinoidCocone x) (stalkToAffinoidCocone_w x) ⊤
      ((rationalGTopology (K := K) (A := A)).pointElement x
        (by rw [setEmbedding_apply]; exact mem_top x)))).trans
    ((AffinoidSubdomain.germ x (⊤ : RationalSubdomain K A).toAffinoidSubdomain _).commutes c)

/-- `stalkToAffinoidStalk x` sends a rational germ over $U$ to the weak affinoid germ over $U$. -/
@[simp] theorem stalkToAffinoidStalk_germ (x : MaximalSpectrum A) (U : RationalSubdomain K A)
    (hx : x ∈ U) (s : U.toAffinoidSubdomain.sections) :
    stalkToAffinoidStalk (K := K) x (germ x U hx s) =
      AffinoidSubdomain.germ x U.toAffinoidSubdomain ((mem_toAffinoidSubdomain U x).mpr hx) s :=
  congrArg (fun k ↦ k s)
    (((rationalGTopology (K := K) (A := A)).point x).toPresheafFiber_presheafFiberDesc
      (stalkToAffinoidCocone x) (stalkToAffinoidCocone_w x) U
      ((rationalGTopology (K := K) (A := A)).pointElement x (by rw [setEmbedding_apply]; exact hx)))

/-- `stalkToAffinoidStalk x` intertwines `RationalSubdomain.toStalk` and
`AffinoidSubdomain.toStalk`. -/
@[simp] theorem stalkToAffinoidStalk_toStalk (x : MaximalSpectrum A) (a : A) :
    stalkToAffinoidStalk (K := K) x (toStalk x a) = AffinoidSubdomain.toStalk x a := by
  rw [toStalk_def, AlgHom.comp_apply, stalkToAffinoidStalk_germ, AffinoidSubdomain.germ_toSections]

/-- Residue evaluation homomorphism $\mathcal{O}_{\mathrm{rat}, x} \toₐ[K] A / \mathfrak{m}_x$. -/
noncomputable def stalkResidue (x : MaximalSpectrum A) : stalk (K := K) x →ₐ[K] (A ⧸ x.asIdeal) :=
  (AffinoidSubdomain.stalkResidue x).comp (stalkToAffinoidStalk x)

/-- Definitional unfolding of `RationalSubdomain.stalkResidue x`. -/
theorem stalkResidue_def (x : MaximalSpectrum A) : stalkResidue (K := K) x =
    (AffinoidSubdomain.stalkResidue x).comp (stalkToAffinoidStalk x) := by rfl

/-- Evaluation of `RationalSubdomain.stalkResidue x` on a rational germ agrees with
`AffinoidSubdomain.stalkResidue x`. -/
@[simp] theorem stalkResidue_germ (x : MaximalSpectrum A) (U : RationalSubdomain K A) (hx : x ∈ U)
    (s : U.toAffinoidSubdomain.sections) :
    stalkResidue (K := K) x (germ x U hx s) = AffinoidSubdomain.stalkResidue x
      (AffinoidSubdomain.germ x U.toAffinoidSubdomain
        ((mem_toAffinoidSubdomain U x).mpr hx) s) := by
  rw [stalkResidue_def, AlgHom.comp_apply, stalkToAffinoidStalk_germ]

/-- Evaluating `RationalSubdomain.stalkResidue x` on `toStalk x a` yields the quotient class of
$a$ in $A / \mathfrak{m}_x$. -/
@[simp] theorem stalkResidue_toStalk (x : MaximalSpectrum A) (a : A) :
    RationalSubdomain.stalkResidue (K := K) x (RationalSubdomain.toStalk x a) =
      Ideal.Quotient.mk x.asIdeal a := by
  rw [stalkResidue_def, AlgHom.comp_apply, stalkToAffinoidStalk_toStalk,
    AffinoidSubdomain.stalkResidue_toStalk]

/-- The rational-site stalk residue evaluation `stalkResidue x` is surjective. -/
theorem stalkResidue_surjective (x : MaximalSpectrum A) :
    Function.Surjective (RationalSubdomain.stalkResidue (K := K) x) :=
  surjective_of_residue_comp (stalkResidue_toStalk x)

/-- Lower classical Laurent subdomain $U_{\le}(f)$ bundled as a `RationalSubdomain K A`. -/
@[expose] noncomputable def laurentLeRational (f : A) : RationalSubdomain K A :=
  ⟨(PaperLib.AffinoidSubdomain.laurentLe (K := K) f : Set _), by
    convert IsRationalDomain.of_laurentDomain (K := K) hA.out (fun _ : Fin 1 ↦ f)
      (Fin.elim0 : Fin 0 → A) using 1
    ext z; simp only [SetLike.mem_coe, PaperLib.AffinoidSubdomain.mem_laurentLe, mem_laurentDomain,
      Fin.forall_fin_one]; exact ⟨fun h ↦ ⟨h, fun i ↦ Fin.elim0 i⟩, fun h ↦ h.1⟩⟩

/-- Set coercion of `laurentLeRational f` equals `PaperLib.AffinoidSubdomain.laurentLe f`. -/
@[simp] theorem coe_laurentLeRational (f : A) :
    ((laurentLeRational (K := K) f : RationalSubdomain K A) : Set (MaximalSpectrum A)) =
      PaperLib.AffinoidSubdomain.laurentLe (K := K) f := (rfl)

/-- `toAffinoidSubdomain` sends `laurentLeRational f` to
`PaperLib.AffinoidSubdomain.laurentLe f`. -/
@[simp] theorem toAffinoidSubdomain_laurentLeRational (f : A) :
    (laurentLeRational (K := K) f).toAffinoidSubdomain =
      PaperLib.AffinoidSubdomain.laurentLe f :=
  SetLike.coe_injective (coe_toAffinoidSubdomain _)

/-- Upper classical Laurent subdomain $U_{\ge}(f)$ bundled as a `RationalSubdomain K A`. -/
@[expose] noncomputable def laurentGeRational (f : A) : RationalSubdomain K A :=
  ⟨(PaperLib.AffinoidSubdomain.laurentGe (K := K) f : Set _), by
    convert IsRationalDomain.of_laurentDomain (K := K) hA.out (Fin.elim0 : Fin 0 → A)
      (fun _ : Fin 1 ↦ f) using 1
    ext z; simp only [SetLike.mem_coe, PaperLib.AffinoidSubdomain.mem_laurentGe, mem_laurentDomain,
      Fin.forall_fin_one]; exact ⟨fun h ↦ ⟨fun i ↦ Fin.elim0 i, h⟩, fun h ↦ h.2⟩⟩

/-- Set coercion of `laurentGeRational f` equals `PaperLib.AffinoidSubdomain.laurentGe f`. -/
@[simp] theorem coe_laurentGeRational (f : A) :
    ((laurentGeRational (K := K) f : RationalSubdomain K A) : Set (MaximalSpectrum A)) =
      PaperLib.AffinoidSubdomain.laurentGe (K := K) f := (rfl)

/-- `toAffinoidSubdomain` sends `laurentGeRational f` to
`PaperLib.AffinoidSubdomain.laurentGe f`. -/
@[simp] theorem toAffinoidSubdomain_laurentGeRational (f : A) :
    (laurentGeRational (K := K) f).toAffinoidSubdomain =
      PaperLib.AffinoidSubdomain.laurentGe f :=
  SetLike.coe_injective (coe_toAffinoidSubdomain _)

/-- Overlap classical Laurent subdomain $U_{=}(f)$ bundled as a `RationalSubdomain K A`. -/
@[expose] noncomputable def laurentEqRational (f : A) : RationalSubdomain K A :=
  ⟨(PaperLib.AffinoidSubdomain.laurentEq (K := K) f : Set _), by
    convert IsRationalDomain.of_laurentDomain (K := K) hA.out (fun _ : Fin 1 ↦ f)
      (fun _ : Fin 1 ↦ f) using 1
    ext z; simp only [SetLike.mem_coe, PaperLib.AffinoidSubdomain.mem_laurentEq, mem_laurentDomain,
      Fin.forall_fin_one, le_antisymm_iff]⟩

/-- Set coercion of `laurentEqRational f` equals `PaperLib.AffinoidSubdomain.laurentEq f`. -/
@[simp] theorem coe_laurentEqRational (f : A) :
    ((laurentEqRational (K := K) f : RationalSubdomain K A) : Set (MaximalSpectrum A)) =
      PaperLib.AffinoidSubdomain.laurentEq (K := K) f := (rfl)

/-- `toAffinoidSubdomain` sends `laurentEqRational f` to
`PaperLib.AffinoidSubdomain.laurentEq f`. -/
@[simp] theorem toAffinoidSubdomain_laurentEqRational (f : A) :
    (laurentEqRational (K := K) f).toAffinoidSubdomain =
      PaperLib.AffinoidSubdomain.laurentEq f :=
  SetLike.coe_injective (coe_toAffinoidSubdomain _)

/-- A rational germ $\mathrm{germ}_{U, x}(f)$ is a unit iff its residue at $x$ is nonzero. -/
theorem isUnit_germ_iff {x : MaximalSpectrum A} {U : RationalSubdomain K A} (hx : x ∈ U)
    (f : U.toAffinoidSubdomain.sections) :
    IsUnit (germ x U hx f) ↔ stalkResidue x (germ x U hx f) ≠ 0 := by
  let _ := Ideal.Quotient.field x.asIdeal
  refine ⟨fun hu hzero ↦ (hu.map (stalkResidue x)).ne_zero hzero, fun hne ↦ ?_⟩
  rw [stalkResidue_germ, AffinoidSubdomain.stalkResidue_germ,
    map_ne_zero_iff _ (AlgEquiv.injective _), ne_eq, Ideal.Quotient.eq_zero_iff_mem] at hne
  have hx' : x ∈ U.toAffinoidSubdomain := (mem_toAffinoidSubdomain U x).mpr hx
  let y : MaximalSpectrum U.toAffinoidSubdomain.sections :=
    ⟨_, U.toAffinoidSubdomain.isAffinoidSubdomainMap.isMaximal_map hA.out hx'⟩
  obtain ⟨c, hc0, hcf⟩ := NormedField.exists_norm_lt K (lt_of_le_of_ne (pointNorm_nonneg (x := y) f)
    (Ne.symm (by rwa [ne_eq, U.toAffinoidSubdomain.isAffinoidAlgebra.pointNorm_eq_zero_iff])))
  let W : RationalSubdomain K A := U.mapSubdomain (laurentGeRational (c⁻¹ • f))
  have hxW : x ∈ W := by
    rw [← SetLike.mem_coe, coe_mapSubdomain]
    refine ⟨y, ?_, MaximalSpectrum.ext ((IsAffinoidAlgebra.maximalSpectrumComap_asIdeal _ _ _).trans
      (U.toAffinoidSubdomain.isAffinoidSubdomainMap.comap_map_of_mem hA.out hx'))⟩
    change y ∈ (PaperLib.AffinoidSubdomain.laurentGe (K := K) (c⁻¹ • f) : Set _)
    rw [SetLike.mem_coe, PaperLib.AffinoidSubdomain.mem_laurentGe,
      MaximalSpectrum.pointNorm_smul, norm_inv]
    exact (one_le_inv_mul₀ hc0).mpr hcf.le
  have hWU : W ≤ U := fun _ hz ↦ by
    rw [← SetLike.mem_coe, coe_mapSubdomain] at hz; obtain ⟨w, -, hw⟩ := hz
    exact hw ▸ range_toSections_subset U w
  rw [← germ_restrict x hWU hxW f]; refine IsUnit.map (germ x W hxW) ?_
  rw [W.toAffinoidSubdomain.isAffinoidAlgebra.isUnit_iff_forall_pointNorm_ne_zero]; intro w
  obtain ⟨y', hy'W, hy'eq⟩ := (coe_mapSubdomain U _) ▸ range_toSections_subset W w
  have hcomp : U.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap
      U.toAffinoidSubdomain.toSections
      (W.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap
        (AffinoidSubdomain.restrict (toAffinoidSubdomain.monotone hWU)) w) =
      W.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap
        W.toAffinoidSubdomain.toSections w := by
    simpa [AffinoidSubdomain.restrict_comp_toSections] using (congr_fun
      (IsAffinoidAlgebra.maximalSpectrumComap_comp U.toAffinoidSubdomain.isAffinoidAlgebra
        W.toAffinoidSubdomain.isAffinoidAlgebra U.toAffinoidSubdomain.toSections
        (AffinoidSubdomain.restrict (toAffinoidSubdomain.monotone hWU))) w).symm
  rw [← W.toAffinoidSubdomain.isAffinoidAlgebra.pointNorm_maximalSpectrumComap
    (AffinoidSubdomain.restrict (toAffinoidSubdomain.monotone hWU)) w f,
    U.toAffinoidSubdomain.isAffinoidSubdomainMap.maximalSpectrumComap_injective hA.out
      (hcomp.trans hy'eq.symm)]
  have hy'1 : 1 ≤ pointNorm K y' (c⁻¹ • f) := by
    change y' ∈ (PaperLib.AffinoidSubdomain.laurentGe (K := K) (c⁻¹ • f) : Set _) at hy'W
    rwa [SetLike.mem_coe, PaperLib.AffinoidSubdomain.mem_laurentGe] at hy'W
  intro hf0; rw [y'.pointNorm_smul, hf0, mul_zero] at hy'1; linarith

/-- An element of `RationalSubdomain.stalk x` is a unit iff its residue at $x$ is nonzero. -/
theorem isUnit_iff_stalkResidue_ne_zero {x : MaximalSpectrum A}
    (z : RationalSubdomain.stalk (K := K) x) :
    IsUnit z ↔ RationalSubdomain.stalkResidue x z ≠ 0 :=
  let ⟨_, hx, f, h⟩ := exists_germ_eq x z; h ▸ isUnit_germ_iff hx f

/-- Every rational-site stalk $\mathcal{O}_{\mathrm{rat}, x}$ is a local ring. -/
instance instIsLocalRingStalk (x : MaximalSpectrum A) : IsLocalRing (stalk (K := K) x) :=
  isLocalRing_of_residue_isUnit_iff (isUnit_iff_stalkResidue_ne_zero (K := K) (x := x))

/-- The maximal ideal of `RationalSubdomain.stalk x` is the kernel of `stalkResidue x`. -/
theorem maximalIdeal_stalk_eq_ker (x : MaximalSpectrum A) :
    IsLocalRing.maximalIdeal (RationalSubdomain.stalk (K := K) x) =
      RingHom.ker (RationalSubdomain.stalkResidue x).toRingHom :=
  maximalIdeal_eq_ker_of_residue_isUnit_iff isUnit_iff_stalkResidue_ne_zero

/-- Pulling back the maximal ideal of `RationalSubdomain.stalk x` along `toStalk x` recovers
`x.asIdeal`. -/
@[simp] theorem comap_maximalIdeal_toStalk (x : MaximalSpectrum A) :
    (IsLocalRing.maximalIdeal (RationalSubdomain.stalk (K := K) x)).comap
        (RationalSubdomain.toStalk x) = x.asIdeal :=
  comap_maximalIdeal_eq_of_residue_comp (stalkResidue_toStalk x) isUnit_iff_stalkResidue_ne_zero

/-- Canonical $K$-algebra isomorphism
`ResidueField (RationalSubdomain.stalk x) ≃ₐ[K] A ⧸ x.asIdeal`. -/
noncomputable def stalkResidueFieldAlgEquiv (x : MaximalSpectrum A) :
    IsLocalRing.ResidueField (stalk (K := K) x) ≃ₐ[K] (A ⧸ x.asIdeal) :=
  residueFieldAlgEquivOfResidue (toStalk x) (stalkResidue x)
    (stalkResidue_toStalk x) isUnit_iff_stalkResidue_ne_zero

/-- `stalkResidueFieldAlgEquiv x` sends the stalk residue class of $z$ to `stalkResidue x z`. -/
@[simp] theorem stalkResidueFieldAlgEquiv_residue (x : MaximalSpectrum A)
    (z : RationalSubdomain.stalk (K := K) x) :
    RationalSubdomain.stalkResidueFieldAlgEquiv x
        (IsLocalRing.residue (RationalSubdomain.stalk (K := K) x) z) =
      RationalSubdomain.stalkResidue x z :=
  residueFieldAlgEquivOfResidue_residue (toStalk x) (stalkResidue x)
    (stalkResidue_toStalk x) isUnit_iff_stalkResidue_ne_zero z

/-- `(stalkResidueFieldAlgEquiv x).symm` sends $a \bmod \mathfrak{m}_x$ to the residue of
`toStalk x a`. -/
@[simp] theorem stalkResidueFieldAlgEquiv_symm_mk (x : MaximalSpectrum A) (a : A) :
    (RationalSubdomain.stalkResidueFieldAlgEquiv (K := K) x).symm
        (Ideal.Quotient.mk x.asIdeal a) =
      IsLocalRing.residue (RationalSubdomain.stalk (K := K) x)
        (RationalSubdomain.toStalk x a) :=
  residueFieldAlgEquivOfResidue_symm_mk (toStalk x) (stalkResidue x)
    (stalkResidue_toStalk x) isUnit_iff_stalkResidue_ne_zero a
end RationalStalk
end RationalSubdomain
end TauCeti
