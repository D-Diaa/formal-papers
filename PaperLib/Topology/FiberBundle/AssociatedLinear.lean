module

public import TauCeti.Topology.VectorBundle.Associated.Metric
public import PaperLib.Topology.FiberBundle.AssociatedSection
public import PaperLib.Topology.FiberBundle.PrincipalEquiv.Basic
public import PaperLib.Topology.FiberBundle.PrincipalEquiv.GaugeGroup
public import PaperLib.Topology.VectorBundle.SectionModule

/-!
# Adjoint Bundles and Linear Section Equivalences for Associated Vector Bundles

Continuing `PaperLib.Topology.FiberBundle.AssociatedSection`, this module develops the algebraic
and linear structures on global sections of associated bundles:
1. The adjoint bundle $\mathrm{Ad}(P) = P \times_{\mathrm{Ad}} G$ associated with the left
   conjugation action of a topological group $G$ on itself, together with the canonical group
   isomorphisms identifying its continuous global sections with conjugation-equivariant maps and
   with the gauge group $\mathcal{G}(P)$.
2. The $\mathbb{K}$-vector space and $C(B, \mathbb{K})$-module structures on continuous global
   sections `Bundle.ContSection 𝕜 F (AssociatedBundle G P F)` of an associated normed vector bundle
   (in arbitrary dimension), and their $\mathbb{K}$-linear and $C(B, \mathbb{K})$-linear
   isomorphisms with `frameEquivariantSubmodule 𝕜 G P F`, accompanied by nontrivial positive and
   negative witnesses over $B = \mathbb{R}$, $G = \mathbb{Z}^\times$, $F = \mathbb{R}$.

## Main declarations

- `Bundle.AssociatedBundle.AdjointFiber`, `Bundle.AssociatedBundle.AdjointBundle`,
  `Bundle.AssociatedBundle.adjointContSectionEquiv`,
  `Bundle.AssociatedBundle.adjointContSectionMulEquiv`,
  `Bundle.AssociatedBundle.adjointContSectionMulEquivGaugeGroup`
- `Bundle.AssociatedBundle.frameEquivariantSubmodule`,
  `Bundle.AssociatedBundle.contSectionLinearEquiv`,
  `Bundle.AssociatedBundle.contSectionContinuousMapLinearEquiv`
- `Bundle.AssociatedBundle.realUnitsEquivariantWitness`,
  `Bundle.AssociatedBundle.realUnitsConstOneMap`
-/

public section

noncomputable section

open Bundle Filter MulOpposite Set Topology

namespace Bundle.AssociatedBundle

open TauCeti (AssociatedBundle PrincipalBundle)
open TauCeti.AssociatedBundle
  (mk mk_def mk_zero mk_add mk_smul_scalar trivializationAt_eq_localTriv)

/-! ### Adjoint bundle and conjugation-equivariant maps -/

/-- Type synonym of a group `G` equipped with the left conjugation action `g • h = g * h * g⁻¹`,
serving as the model fiber of the adjoint bundle `AdjointBundle G P`. -/
def AdjointFiber (G : Type*) : Type _ := G

namespace AdjointFiber

/-- Group structure on `AdjointFiber G` inherited from `G`. -/
instance instGroup {G : Type*} [Group G] : Group (AdjointFiber G) := inferInstanceAs (Group G)

/-- Topological space structure on `AdjointFiber G` inherited from `G`. -/
instance instTopologicalSpace {G : Type*} [TopologicalSpace G] :
    TopologicalSpace (AdjointFiber G) := inferInstanceAs (TopologicalSpace G)

/-- Topological group structure on `AdjointFiber G` inherited from `G`. -/
instance instIsTopologicalGroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : IsTopologicalGroup (AdjointFiber G) :=
  inferInstanceAs (IsTopologicalGroup G)

/-- Multiplicative isomorphism unwrapping `AdjointFiber G` to `G`. -/
def ofAdjointFiber {G : Type*} [Group G] : AdjointFiber G ≃* G where
  toFun := id
  invFun := id
  map_mul' _ _ := rfl

/-- Multiplicative isomorphism wrapping `G` into `AdjointFiber G`. -/
def toAdjointFiber {G : Type*} [Group G] : G ≃* AdjointFiber G := ofAdjointFiber.symm

/-- Topological homeomorphism unwrapping `AdjointFiber G` to `G`. -/
def homeomorph {G : Type*} [TopologicalSpace G] : AdjointFiber G ≃ₜ G where
  toFun := id
  invFun := id
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- Round-trip identity `toAdjointFiber (ofAdjointFiber h) = h`. -/
@[simp, grind =] theorem toAdjointFiber_ofAdjointFiber {G : Type*} [Group G] (h : AdjointFiber G) :
    toAdjointFiber (ofAdjointFiber h) = h := (rfl)

/-- Round-trip identity `ofAdjointFiber (toAdjointFiber g) = g`. -/
@[simp, grind =] theorem ofAdjointFiber_toAdjointFiber {G : Type*} [Group G] (g : G) :
    ofAdjointFiber (toAdjointFiber g) = g := (rfl)

/-- Left conjugation action `g • h = g * h * g⁻¹` of `G` by group automorphisms on
`AdjointFiber G`. -/
instance instMulDistribMulAction {G : Type*} [Group G] :
    MulDistribMulAction G (AdjointFiber G) where
  smul g h := toAdjointFiber (g * ofAdjointFiber h * g⁻¹)
  one_smul h := by
    change toAdjointFiber (1 * ofAdjointFiber h * 1⁻¹) = h; simp
  mul_smul g₁ g₂ h := by
    change toAdjointFiber ((g₁ * g₂) * ofAdjointFiber h * (g₁ * g₂)⁻¹) =
      toAdjointFiber (g₁ * (g₂ * ofAdjointFiber h * g₂⁻¹) * g₁⁻¹)
    rw [mul_inv_rev, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  smul_mul g h₁ h₂ := by
    change toAdjointFiber (g * (ofAdjointFiber h₁ * ofAdjointFiber h₂) * g⁻¹) =
      toAdjointFiber (g * ofAdjointFiber h₁ * g⁻¹ * (g * ofAdjointFiber h₂ * g⁻¹))
    simp only [mul_assoc, inv_mul_cancel_left]
  smul_one g := by change toAdjointFiber (g * 1 * g⁻¹) = toAdjointFiber 1; simp

/-- Unwrapping the left conjugation action of `G` on `AdjointFiber G`. -/
@[simp, grind =] theorem ofAdjointFiber_smul {G : Type*} [Group G] (g : G) (h : AdjointFiber G) :
    ofAdjointFiber (g • h) = g * ofAdjointFiber h * g⁻¹ := (rfl)

/-- Left conjugation action on wrapped elements `toAdjointFiber h`. -/
@[simp, grind =] theorem smul_toAdjointFiber {G : Type*} [Group G] (g h : G) :
    g • toAdjointFiber h = toAdjointFiber (g * h * g⁻¹) := (rfl)

/-- Bridge between the left action of `G` on `AdjointFiber G` and `ConjAct G` acting on `G`. -/
theorem ofAdjointFiber_smul_eq_conjAct {G : Type*} [Group G] (g : G) (h : AdjointFiber G) :
    ofAdjointFiber (g • h) = ConjAct.toConjAct g • ofAdjointFiber h := (rfl)

/-- Bridge between the left action of `G` on `AdjointFiber G` and `MulAut.conj`. -/
theorem ofAdjointFiber_smul_eq_mulAut_conj {G : Type*} [Group G] (g : G) (h : AdjointFiber G) :
    ofAdjointFiber (g • h) = MulAut.conj g (ofAdjointFiber h) := (rfl)

/-- When `G` is a topological group, the left conjugation action of `G` on `AdjointFiber G` is
jointly continuous. -/
instance instContinuousSMul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : ContinuousSMul G (AdjointFiber G) where
  continuous_smul :=
    homeomorph.symm.continuous.comp
      ((continuous_fst.mul (homeomorph.continuous.comp continuous_snd)).mul continuous_fst.inv)

end AdjointFiber

section AdjointBundle

/-- Frame-equivariance into `AdjointFiber G` is precisely conjugation-equivariance
`φ(p • g) = g⁻¹ * φ(p) * g`. -/
theorem isFrameEquivariant_adjointFiber_iff {G B : Type*} [Group G]
    {P : B → Type*} [∀ b, MulAction Gᵐᵒᵖ (P b)] {φ : TotalSpace G P → AdjointFiber G} :
    IsFrameEquivariant G φ ↔ ∀ (b : B) (p : P b) (g : G),
        AdjointFiber.ofAdjointFiber (φ ⟨b, op g • p⟩) =
          g⁻¹ * AdjointFiber.ofAdjointFiber (φ ⟨b, p⟩) * g := by
  rw [isFrameEquivariant_iff]
  refine forall₃_congr fun b p g ↦ ?_
  rw [← AdjointFiber.ofAdjointFiber.injective.eq_iff, AdjointFiber.ofAdjointFiber_smul, inv_inv]

/-- Wrapping a map `τ : TotalSpace G P → G` into `AdjointFiber G` is frame-equivariant if and only
if `τ ⟨b, op g • p⟩ = g⁻¹ * τ ⟨b, p⟩ * g` for all `b`, `p`, and `g`. -/
@[simp] theorem isFrameEquivariant_toAdjointFiber_iff {G B : Type*} [Group G]
    {P : B → Type*} [∀ b, MulAction Gᵐᵒᵖ (P b)] {τ : TotalSpace G P → G} :
    IsFrameEquivariant G (fun x ↦ AdjointFiber.toAdjointFiber (τ x)) ↔
      ∀ (b : B) (p : P b) (g : G), τ ⟨b, op g • p⟩ = g⁻¹ * τ ⟨b, p⟩ * g :=
  isFrameEquivariant_adjointFiber_iff

variable {G B : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

variable (G P) in
/-- The *adjoint bundle* `Ad(P) = P ×_{Ad} G` associated with a principal `G`-bundle `P` via the
left conjugation action of `G` on `AdjointFiber G`. -/
abbrev AdjointBundle : B → Type _ := AssociatedBundle G P (AdjointFiber G)

/-- Fiberwise group structure on `AdjointBundle G P b`, inherited from the group structure of
`AdjointFiber G` because conjugation acts by group automorphisms. -/
instance instGroupAdjointBundle (b : B) : Group (AdjointBundle G P b) :=
  inferInstanceAs (Group (AdjointFiber G))

/-- The associated-bundle quotient map `mk G p` is multiplicative on `AdjointFiber G`. -/
@[simp, grind =] theorem mk_adjoint_mul {b : B} (p : P b) (h₁ h₂ : AdjointFiber G) :
    mk G p (h₁ * h₂) = mk G p h₁ * mk G p h₂ := by
  simp only [mk_def, smul_mul']
  rfl

/-- The associated-bundle quotient map `mk G p` sends `1 : AdjointFiber G` to `1`. -/
@[simp, grind =] theorem mk_adjoint_one {b : B} (p : P b) :
    mk G (P := P) p (1 : AdjointFiber G) = (1 : AdjointBundle G P b) := by
  simp only [mk_def, smul_one]
  rfl

/-- The associated-bundle quotient map `mk G p` preserves inverses on `AdjointFiber G`. -/
@[simp, grind =] theorem mk_adjoint_inv {b : B} (p : P b) (h : AdjointFiber G) :
    mk G p h⁻¹ = (mk G p h)⁻¹ := by
  simp only [mk_def, smul_inv']
  rfl

variable (G P) in
/-- Equivalence between continuous global sections of the adjoint bundle `AdjointBundle G P` and
the subgroup `Bundle.PrincipalBundle.conjEquivariantSubgroup G P` of conjugation-equivariant maps.
-/
def adjointContSectionEquiv : {s : ∀ b, AdjointBundle G P b //
        Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (AdjointFiber G) (AdjointBundle G P))} ≃
      Bundle.PrincipalBundle.conjEquivariantSubgroup G P :=
  (contSectionEquivFrameEquivariant G P (AdjointFiber G)).trans
    { toFun := fun φ ↦ ⟨(⟨AdjointFiber.ofAdjointFiber, AdjointFiber.homeomorph.continuous⟩ :
            C(AdjointFiber G, G)).comp φ.1,
          Bundle.PrincipalBundle.mem_conjEquivariantSubgroup_iff.mpr
            (isFrameEquivariant_adjointFiber_iff.mp φ.2)⟩
      invFun := fun τ ↦ ⟨(⟨AdjointFiber.toAdjointFiber, AdjointFiber.homeomorph.symm.continuous⟩ :
            C(G, AdjointFiber G)).comp τ.1,
          isFrameEquivariant_toAdjointFiber_iff.mpr
            (Bundle.PrincipalBundle.mem_conjEquivariantSubgroup_iff.mp τ.2)⟩
      left_inv := fun _ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦ rfl) }

/-- Forward evaluation formula for `adjointContSectionEquiv`. -/
@[simp, grind =] theorem adjointContSectionEquiv_apply (s : {s : ∀ b, AdjointBundle G P b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (AdjointFiber G) (AdjointBundle G P))})
    (x : TotalSpace G P) :
    ((adjointContSectionEquiv G P s : Bundle.PrincipalBundle.conjEquivariantSubgroup G P) :
      C(TotalSpace G P, G)) x = AdjointFiber.ofAdjointFiber (toEquivariant G s.1 x) := by
  change AdjointFiber.ofAdjointFiber ((contSectionEquivFrameEquivariant G P (AdjointFiber G) s).1 x)
    = AdjointFiber.ofAdjointFiber (toEquivariant G s.1 x)
  rw [contSectionEquivFrameEquivariant_apply]

/-- Pointwise group structure on continuous global sections of `AdjointBundle G P`. -/
instance instGroupAdjointContSection : Group {s : ∀ b, AdjointBundle G P b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (AdjointFiber G) (AdjointBundle G P))} :=
  (adjointContSectionEquiv G P).group

/-- Inverse evaluation formula for `adjointContSectionEquiv`. -/
@[simp, grind =] theorem adjointContSectionEquiv_symm_apply
    (τ : Bundle.PrincipalBundle.conjEquivariantSubgroup G P) (b : B) :
    ((adjointContSectionEquiv G P).symm τ).1 b =
      ofEquivariant (fun x ↦ AdjointFiber.toAdjointFiber ((τ : C(TotalSpace G P, G)) x))
        (isFrameEquivariant_toAdjointFiber_iff.mpr
          (Bundle.PrincipalBundle.mem_conjEquivariantSubgroup_iff.mp τ.2)) b := by
  change ((contSectionEquivFrameEquivariant G P (AdjointFiber G)).symm _).1 b = _
  rw [contSectionEquivFrameEquivariant_symm_apply]
  rfl

/-- Multiplication of continuous global sections of `AdjointBundle G P` is computed fiberwise. -/
@[simp] theorem adjointContSection_mul_apply (s₁ s₂ : {s : ∀ b, AdjointBundle G P b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (AdjointFiber G) (AdjointBundle G P))})
    (b : B) : (s₁ * s₂).1 b = s₁.1 b * s₂.1 b := by
  let p := (FiberBundle.homeomorphAt G P b).symm 1
  change ((adjointContSectionEquiv G P).symm
    (adjointContSectionEquiv G P s₁ * adjointContSectionEquiv G P s₂)).1 b = s₁.1 b * s₂.1 b
  rw [adjointContSectionEquiv_symm_apply, ofEquivariant_eq_mk _ _ p]
  change mk G p (AdjointFiber.toAdjointFiber
      (((adjointContSectionEquiv G P s₁ :
          Bundle.PrincipalBundle.conjEquivariantSubgroup G P) : C(TotalSpace G P, G)) ⟨b, p⟩ *
        ((adjointContSectionEquiv G P s₂ :
          Bundle.PrincipalBundle.conjEquivariantSubgroup G P) :
          C(TotalSpace G P, G)) ⟨b, p⟩)) = s₁.1 b * s₂.1 b
  rw [adjointContSectionEquiv_apply, adjointContSectionEquiv_apply, map_mul,
    AdjointFiber.toAdjointFiber_ofAdjointFiber, AdjointFiber.toAdjointFiber_ofAdjointFiber,
    mk_adjoint_mul, mk_toEquivariant, mk_toEquivariant]

/-- The identity continuous global section of `AdjointBundle G P` evaluates fiberwise to `1`. -/
@[simp] theorem adjointContSection_one_apply (b : B) : (1 : {s : ∀ b, AdjointBundle G P b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (AdjointFiber G) (AdjointBundle G P))}).1 b =
      1 := by
  let p := (FiberBundle.homeomorphAt G P b).symm 1
  change ((adjointContSectionEquiv G P).symm 1).1 b = 1
  rw [adjointContSectionEquiv_symm_apply, ofEquivariant_eq_mk _ _ p]
  change mk G p (AdjointFiber.toAdjointFiber 1) = 1
  rw [map_one]
  exact mk_adjoint_one p

variable (G P) in
/-- Group isomorphism between continuous global sections of `AdjointBundle G P` and
`Bundle.PrincipalBundle.conjEquivariantSubgroup G P`. -/
def adjointContSectionMulEquiv : {s : ∀ b, AdjointBundle G P b //
        Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (AdjointFiber G) (AdjointBundle G P))} ≃*
      Bundle.PrincipalBundle.conjEquivariantSubgroup G P where
  toEquiv := adjointContSectionEquiv G P
  map_mul' s₁ s₂ := by
    ext x
    rcases x with ⟨b, p⟩
    change ((adjointContSectionEquiv G P (s₁ * s₂) :
        Bundle.PrincipalBundle.conjEquivariantSubgroup G P) : C(TotalSpace G P, G)) ⟨b, p⟩ =
      ((adjointContSectionEquiv G P s₁ :
          Bundle.PrincipalBundle.conjEquivariantSubgroup G P) : C(TotalSpace G P, G)) ⟨b, p⟩ *
        ((adjointContSectionEquiv G P s₂ :
          Bundle.PrincipalBundle.conjEquivariantSubgroup G P) : C(TotalSpace G P, G)) ⟨b, p⟩
    rw [adjointContSectionEquiv_apply, adjointContSectionEquiv_apply,
      adjointContSectionEquiv_apply, ← map_mul]
    refine congrArg AdjointFiber.ofAdjointFiber ?_
    rw [toEquivariant_eq_iff, mk_adjoint_mul, mk_toEquivariant, mk_toEquivariant]
    exact (adjointContSection_mul_apply s₁ s₂ b).symm

/-- Forward evaluation formula for `adjointContSectionMulEquiv`. -/
@[simp, grind =] theorem adjointContSectionMulEquiv_apply (s : {s : ∀ b, AdjointBundle G P b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (AdjointFiber G) (AdjointBundle G P))})
    (x : TotalSpace G P) :
    ((adjointContSectionMulEquiv G P s : Bundle.PrincipalBundle.conjEquivariantSubgroup G P) :
      C(TotalSpace G P, G)) x = AdjointFiber.ofAdjointFiber (toEquivariant G s.1 x) :=
  adjointContSectionEquiv_apply s x

/-- Inverse evaluation formula for `adjointContSectionMulEquiv`. -/
@[simp, grind =] theorem adjointContSectionMulEquiv_symm_apply
    (τ : Bundle.PrincipalBundle.conjEquivariantSubgroup G P) (b : B) :
    ((adjointContSectionMulEquiv G P).symm τ).1 b =
      ofEquivariant (fun x ↦ AdjointFiber.toAdjointFiber ((τ : C(TotalSpace G P, G)) x))
        (isFrameEquivariant_toAdjointFiber_iff.mpr
          (Bundle.PrincipalBundle.mem_conjEquivariantSubgroup_iff.mp τ.2)) b :=
  adjointContSectionEquiv_symm_apply τ b

variable (G P) in
/-- Canonical group isomorphism between continuous global sections of the adjoint bundle
`AdjointBundle G P` and the gauge group `Bundle.PrincipalBundle.GaugeGroup G P`. -/
def adjointContSectionMulEquivGaugeGroup : {s : ∀ b, AdjointBundle G P b //
        Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (AdjointFiber G) (AdjointBundle G P))} ≃*
      Bundle.PrincipalBundle.GaugeGroup G P :=
  (adjointContSectionMulEquiv G P).trans
    Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant.symm

/-- Fiberwise action of the gauge automorphism associated to a continuous adjoint section. -/
@[simp, grind =] theorem adjointContSectionMulEquivGaugeGroup_equivAt
    (s : {s : ∀ b, AdjointBundle G P b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (AdjointFiber G) (AdjointBundle G P))})
    (b : B) (p : P b) :
    (adjointContSectionMulEquivGaugeGroup G P s).equivAt b p =
      op (AdjointFiber.ofAdjointFiber (toEquivariant G s.1 ⟨b, p⟩)) • p := by
  change (Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant.symm
    (adjointContSectionMulEquiv G P s)).equivAt b p = _
  rw [Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant_symm_apply,
    adjointContSectionMulEquiv_apply]

/-- Evaluation of the inverse of `adjointContSectionMulEquivGaugeGroup`. -/
@[simp, grind =] theorem adjointContSectionMulEquivGaugeGroup_symm_apply
    (Φ : Bundle.PrincipalBundle.GaugeGroup G P) (b : B) :
    ((adjointContSectionMulEquivGaugeGroup G P).symm Φ).1 b =
      ((adjointContSectionMulEquiv G P).symm
        (Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant Φ)).1 b := (rfl)

end AdjointBundle

/-! ### Linear vector-bundle structure on sections of associated vector bundles -/

section FrameEquivariantSubmodule

section Core

variable {𝕜 B G : Type*} [NontriviallyNormedField 𝕜] [Group G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [DistribMulAction G F] [SMulCommClass G 𝕜 F]

variable (𝕜 G P F) in
/-- The `𝕜`-submodule of continuous frame-equivariant maps inside `C(TotalSpace G P, F)`. -/
def frameEquivariantSubmodule : Submodule 𝕜 C(TotalSpace G P, F) where
  carrier := {φ : C(TotalSpace G P, F) | IsFrameEquivariant G ⇑φ}
  zero_mem' := isFrameEquivariant_iff.mpr fun _ _ g ↦ (smul_zero g⁻¹).symm
  add_mem' {φ₁ φ₂} h₁ h₂ := isFrameEquivariant_iff.mpr fun b p g ↦ by
    simp only [ContinuousMap.add_apply, h₁.apply_smul, h₂.apply_smul, smul_add]
  smul_mem' c {φ} hφ := isFrameEquivariant_iff.mpr fun b p g ↦ by
    simp only [ContinuousMap.smul_apply, hφ.apply_smul, smul_comm g⁻¹ c]

/-- Membership characterization of `frameEquivariantSubmodule 𝕜 G P F`. -/
@[simp, grind =] theorem mem_frameEquivariantSubmodule_iff {φ : C(TotalSpace G P, F)} :
    φ ∈ frameEquivariantSubmodule 𝕜 G P F ↔
      IsFrameEquivariant G (⇑φ : TotalSpace G P → F) := by
  let _ : SMulCommClass G 𝕜 F := inferInstance
  exact Iff.rfl

end Core

variable {𝕜 B G : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [DistribMulAction G F] [SMulCommClass G 𝕜 F]

/-- Pointwise `C(B, 𝕜)`-scalar action `(f • φ) x = f x.proj • φ x` on
`frameEquivariantSubmodule 𝕜 G P F`. -/
instance instSMulContinuousMapFrameEquivariantSubmodule [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] : SMul C(B, 𝕜) (frameEquivariantSubmodule 𝕜 G P F) where
  smul f φ :=
    ⟨⟨fun x ↦ f x.proj • φ.1 x,
        (f.continuous.comp (FiberBundle.continuous_proj G P)).smul φ.1.continuous⟩,
      by
        rw [mem_frameEquivariantSubmodule_iff, isFrameEquivariant_iff]; intro b p g
        change f b • φ.1 ⟨b, op g • p⟩ = g⁻¹ • (f b • φ.1 ⟨b, p⟩)
        have hφ : IsFrameEquivariant G ⇑φ.1 := mem_frameEquivariantSubmodule_iff.mp φ.2
        rw [hφ.apply_smul, smul_comm g⁻¹ (f b)]⟩

/-- Evaluation of the `C(B, 𝕜)`-scalar action on `frameEquivariantSubmodule 𝕜 G P F`. -/
@[simp, grind =] theorem continuousMap_smul_frameEquivariantSubmodule_apply
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] (f : C(B, 𝕜))
    (φ : frameEquivariantSubmodule 𝕜 G P F) (x : TotalSpace G P) :
    ((f • φ : frameEquivariantSubmodule 𝕜 G P F) : C(TotalSpace G P, F)) x =
      f x.proj • (φ : C(TotalSpace G P, F)) x := (rfl)

/-- `C(B, 𝕜)`-module structure on `frameEquivariantSubmodule 𝕜 G P F`. -/
instance instModuleContinuousMapFrameEquivariantSubmodule [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] : Module C(B, 𝕜) (frameEquivariantSubmodule 𝕜 G P F) where
  smul_add f φ ψ := by
    ext x; change f x.proj • (φ.1 x + ψ.1 x) = f x.proj • φ.1 x + f x.proj • ψ.1 x
    exact smul_add (f x.proj) (φ.1 x) (ψ.1 x)
  add_smul f g φ := by
    ext x; change (f x.proj + g x.proj) • φ.1 x = f x.proj • φ.1 x + g x.proj • φ.1 x
    exact add_smul (f x.proj) (g x.proj) (φ.1 x)
  mul_smul f g φ := by
    ext x; change (f x.proj * g x.proj) • φ.1 x = f x.proj • (g x.proj • φ.1 x)
    exact mul_smul (f x.proj) (g x.proj) (φ.1 x)
  one_smul φ := by ext x; change (1 : 𝕜) • φ.1 x = φ.1 x; exact one_smul 𝕜 (φ.1 x)
  zero_smul φ := by ext x; change (0 : 𝕜) • φ.1 x = 0; exact zero_smul 𝕜 (φ.1 x)
  smul_zero f := by ext x; change f x.proj • (0 : F) = 0; exact smul_zero (f x.proj)

end FrameEquivariantSubmodule

section LinearSectionEquiv

variable {𝕜 B G : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [DistribMulAction G F] [SMulCommClass G 𝕜 F] [ContinuousSMul G F]

/-- Continuity of the zero section of `AssociatedBundle G P F`, requiring no finite-dimensionality
assumption on `F`. -/
theorem continuous_zero_associatedSection :
    Continuous fun b : B ↦ TotalSpace.mk' F b (0 : AssociatedBundle G P F b) := by
  have hzero : IsFrameEquivariant G (fun _ : TotalSpace G P ↦ (0 : F)) :=
    isFrameEquivariant_iff.mpr fun _ _ g ↦ (smul_zero g⁻¹).symm
  refine (continuous_totalSpaceMk_ofEquivariant _ hzero continuous_const).congr fun b ↦ ?_
  let p := (FiberBundle.homeomorphAt G P b).symm 1
  exact congrArg (TotalSpace.mk b) ((ofEquivariant_eq_mk _ hzero p).trans (mk_zero p))

include 𝕜 in
/-- Continuity of pointwise sums of sections of `AssociatedBundle G P F`. -/
theorem continuous_add_associatedSection {s t : ∀ b, AssociatedBundle G P F b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b))
    (ht : Continuous fun b ↦ TotalSpace.mk' F b (t b)) :
    Continuous fun b ↦ TotalSpace.mk' F b (s b + t b) := by
  refine continuous_iff_continuousAt.mpr fun b₀ ↦ ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  have hlin : (trivializationAt F (AssociatedBundle G P F) b₀).IsLinear 𝕜 := by
    rw [trivializationAt_eq_localTriv]; infer_instance
  have hb₀ := mem_baseSet_trivializationAt F (AssociatedBundle G P F) b₀
  have hs' := ((FiberBundle.continuousAt_totalSpace F _).mp (hs.continuousAt (x := b₀))).2
  have ht' := ((FiberBundle.continuousAt_totalSpace F _).mp (ht.continuousAt (x := b₀))).2
  refine (hs'.add ht').congr ?_
  filter_upwards [(trivializationAt F (AssociatedBundle G P F) b₀).open_baseSet.mem_nhds hb₀]
    with b hb
  exact (((trivializationAt F (AssociatedBundle G P F) b₀).linear 𝕜 hb).map_add (s b) (t b)).symm

/-- Continuity of pointwise scalar multiples of sections of `AssociatedBundle G P F`. -/
theorem continuous_smul_associatedSection {f : B → 𝕜}
    {s : ∀ b, AssociatedBundle G P F b} (hf : Continuous f)
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) :
    Continuous fun b ↦ TotalSpace.mk' F b (f b • s b) := by
  refine continuous_iff_continuousAt.mpr fun b₀ ↦ ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  have hlin : (trivializationAt F (AssociatedBundle G P F) b₀).IsLinear 𝕜 := by
    rw [trivializationAt_eq_localTriv]; infer_instance
  have hb₀ := mem_baseSet_trivializationAt F (AssociatedBundle G P F) b₀
  have hs' := ((FiberBundle.continuousAt_totalSpace F _).mp (hs.continuousAt (x := b₀))).2
  refine (hf.continuousAt.smul hs').congr ?_
  filter_upwards [(trivializationAt F (AssociatedBundle G P F) b₀).open_baseSet.mem_nhds hb₀]
    with b hb
  exact (((trivializationAt F (AssociatedBundle G P F) b₀).linear 𝕜 hb).map_smul (f b) (s b)).symm

/-- Zero section of `Bundle.ContSection 𝕜 F (AssociatedBundle G P F)`. -/
instance instZeroContSection : Zero (Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) :=
  ⟨⟨0, continuous_zero_associatedSection⟩⟩

/-- Pointwise addition on `Bundle.ContSection 𝕜 F (AssociatedBundle G P F)`. -/
instance instAddContSection : Add (Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) :=
  ⟨fun s t ↦ ⟨⇑s + ⇑t,
    continuous_add_associatedSection (𝕜 := 𝕜) s.continuous_totalSpaceMk t.continuous_totalSpaceMk⟩⟩

/-- Pointwise negation on `Bundle.ContSection 𝕜 F (AssociatedBundle G P F)`. -/
instance instNegContSection : Neg (Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) :=
  ⟨fun s ↦ ⟨-⇑s, (continuous_smul_associatedSection (continuous_const (y := (-1 : 𝕜)))
    s.continuous_totalSpaceMk).congr fun b ↦ congrArg (TotalSpace.mk' F b) (neg_one_smul 𝕜 (s b))⟩⟩

/-- Pointwise subtraction on `Bundle.ContSection 𝕜 F (AssociatedBundle G P F)`. -/
instance instSubContSection : Sub (Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) :=
  ⟨fun s t ↦ ⟨⇑s - ⇑t, (continuous_add_associatedSection (𝕜 := 𝕜) s.continuous_totalSpaceMk
    (-t).continuous_totalSpaceMk).congr fun b ↦
      congrArg (TotalSpace.mk' F b) (sub_eq_add_neg (s b) (t b)).symm⟩⟩

/-- Pointwise `ℕ`-scalar multiplication on `Bundle.ContSection 𝕜 F (AssociatedBundle G P F)`. -/
instance instSMulNatContSection : SMul ℕ (Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) :=
  ⟨fun n s ↦ ⟨n • ⇑s, (continuous_smul_associatedSection (continuous_const (y := (n : 𝕜)))
    s.continuous_totalSpaceMk).congr fun b ↦
      congrArg (TotalSpace.mk' F b) (Nat.cast_smul_eq_nsmul 𝕜 n (s b))⟩⟩

/-- Pointwise `ℤ`-scalar multiplication on `Bundle.ContSection 𝕜 F (AssociatedBundle G P F)`. -/
instance instSMulIntContSection : SMul ℤ (Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) :=
  ⟨fun z s ↦ ⟨z • ⇑s, (continuous_smul_associatedSection (continuous_const (y := (z : 𝕜)))
    s.continuous_totalSpaceMk).congr fun b ↦
      congrArg (TotalSpace.mk' F b) (Int.cast_smul_eq_zsmul 𝕜 z (s b))⟩⟩

/-- Abelian group structure on `Bundle.ContSection 𝕜 F (AssociatedBundle G P F)`. -/
instance instAddCommGroupContSection :
    AddCommGroup (Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) :=
  Bundle.ContSection.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Constant `𝕜`-scalar multiplication on `Bundle.ContSection 𝕜 F (AssociatedBundle G P F)`. -/
instance instSMulContSection : SMul 𝕜 (Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) :=
  ⟨fun c s ↦ ⟨c • ⇑s, continuous_smul_associatedSection continuous_const s.continuous_totalSpaceMk⟩⟩

/-- `𝕜`-module structure on `Bundle.ContSection 𝕜 F (AssociatedBundle G P F)` in arbitrary
dimension, definitionally equal to `Bundle.ContSection.instModule` when `F` is finite-dimensional
over a complete field. -/
instance instModuleContSection : Module 𝕜 (Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) :=
  Bundle.ContSection.coe_injective.module 𝕜
    (AddMonoidHom.mk' (fun s : Bundle.ContSection 𝕜 F (AssociatedBundle G P F) ↦
        (s : ∀ b, AssociatedBundle G P F b)) fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Pointwise `C(B, 𝕜)`-scalar multiplication on
`Bundle.ContSection 𝕜 F (AssociatedBundle G P F)`. -/
instance instSMulContinuousMapContSection :
    SMul C(B, 𝕜) (Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) :=
  ⟨fun f s ↦ ⟨fun b ↦ f b • s b,
    continuous_smul_associatedSection f.continuous s.continuous_totalSpaceMk⟩⟩

/-- `C(B, 𝕜)`-module structure on `Bundle.ContSection 𝕜 F (AssociatedBundle G P F)`. -/
instance instModuleContinuousMapContSection :
    Module C(B, 𝕜) (Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) where
  smul_add f s t := by ext b; exact smul_add (f b) (s b) (t b)
  add_smul f g s := by ext b; exact add_smul (f b) (g b) (s b)
  mul_smul f g s := by ext b; exact mul_smul (f b) (g b) (s b)
  one_smul s := by ext b; exact one_smul 𝕜 (s b)
  zero_smul s := by ext b; exact zero_smul 𝕜 (s b)
  smul_zero f := by ext b; exact smul_zero (f b)

/-- Scalar tower `IsScalarTower 𝕜 C(B, 𝕜) (Bundle.ContSection 𝕜 F (AssociatedBundle G P F))`. -/
instance instIsScalarTowerContSection :
    IsScalarTower 𝕜 C(B, 𝕜) (Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) where
  smul_assoc c f s := by ext b; exact smul_assoc c (f b) (s b)

end LinearSectionEquiv

section AdditiveToEquivariant

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F : Type*} [NormedAddCommGroup F] [DistribMulAction G F] [ContinuousSMul G F]

/-- The zero global section corresponds to the zero frame-equivariant map. -/
@[simp] theorem toEquivariant_zero (x : TotalSpace G P) :
    toEquivariant G (fun b ↦ (0 : AssociatedBundle G P F b)) x = 0 := by
  rcases x with ⟨b, p⟩
  rw [toEquivariant_eq_iff, mk_zero]

/-- `toEquivariant` preserves pointwise addition of global sections. -/
@[simp] theorem toEquivariant_add (s t : ∀ b, AssociatedBundle G P F b) (x : TotalSpace G P) :
    toEquivariant G (s + t) x = toEquivariant G s x + toEquivariant G t x := by
  rcases x with ⟨b, p⟩
  rw [toEquivariant_eq_iff, mk_add, mk_toEquivariant, mk_toEquivariant]; rfl

/-- `toEquivariant` preserves pointwise negation of global sections. -/
@[simp] theorem toEquivariant_neg (s : ∀ b, AssociatedBundle G P F b) (x : TotalSpace G P) :
    toEquivariant G (-s) x = -toEquivariant G s x := by
  apply add_left_cancel (a := toEquivariant G s x)
  rw [← toEquivariant_add, add_neg_cancel, add_neg_cancel]
  exact toEquivariant_zero x

/-- `toEquivariant` preserves pointwise subtraction of global sections. -/
@[simp] theorem toEquivariant_sub (s t : ∀ b, AssociatedBundle G P F b) (x : TotalSpace G P) :
    toEquivariant G (s - t) x = toEquivariant G s x - toEquivariant G t x := by
  rw [sub_eq_add_neg, toEquivariant_add, toEquivariant_neg, ← sub_eq_add_neg]

end AdditiveToEquivariant

section LinearSectionEquivCont

variable {𝕜 B G : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [DistribMulAction G F] [SMulCommClass G 𝕜 F] [ContinuousSMul G F]

/-- `toEquivariant` intertwines fiberwise scalar multiplication by `f : B → 𝕜` with scaling by
`f x.proj`. -/
@[simp] theorem toEquivariant_fun_smul (f : B → 𝕜) (s : ∀ b, AssociatedBundle G P F b)
    (x : TotalSpace G P) :
    toEquivariant G (fun b ↦ f b • s b) x = f x.proj • toEquivariant G s x := by
  rcases x with ⟨b, p⟩
  rw [toEquivariant_eq_iff, mk_smul_scalar, mk_toEquivariant]

/-- `toEquivariant` preserves constant `𝕜`-scalar multiplication on global sections. -/
@[simp] theorem toEquivariant_const_smul (c : 𝕜) (s : ∀ b, AssociatedBundle G P F b)
    (x : TotalSpace G P) :
    toEquivariant G (c • s) x = c • toEquivariant G s x := toEquivariant_fun_smul (fun _ ↦ c) s x

/-- Compatibility of `toEquivariant` with `C(B, 𝕜)`-scalar multiplication on
`Bundle.ContSection 𝕜 F (AssociatedBundle G P F)`. -/
@[simp] theorem toEquivariant_continuousMap_smul (f : C(B, 𝕜))
    (s : Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) (x : TotalSpace G P) :
    toEquivariant G ⇑(f • s) x = f x.proj • toEquivariant G ⇑s x := toEquivariant_fun_smul f s x

variable (𝕜 G P F) in
/-- Canonical `𝕜`-linear equivalence between continuous global sections
`Bundle.ContSection 𝕜 F (AssociatedBundle G P F)` and the `𝕜`-submodule
`frameEquivariantSubmodule 𝕜 G P F` of continuous frame-equivariant maps. -/
def contSectionLinearEquiv [ContinuousInv G] :
    Bundle.ContSection 𝕜 F (AssociatedBundle G P F) ≃ₗ[𝕜] frameEquivariantSubmodule 𝕜 G P F where
  toFun s := ⟨⟨toEquivariant G ⇑s, continuous_toEquivariant s.continuous_totalSpaceMk⟩,
    mem_frameEquivariantSubmodule_iff.mpr (isFrameEquivariant_toEquivariant ⇑s)⟩
  invFun φ := ⟨ofEquivariant φ.1 (mem_frameEquivariantSubmodule_iff.mp φ.2),
    continuous_totalSpaceMk_ofEquivariant φ.1
      (mem_frameEquivariantSubmodule_iff.mp φ.2) φ.1.continuous⟩
  left_inv s := Bundle.ContSection.ext (ofEquivariant_toEquivariant ⇑s)
  right_inv φ := Subtype.ext (ContinuousMap.ext
    (toEquivariant_ofEquivariant φ.1 (mem_frameEquivariantSubmodule_iff.mp φ.2)))
  map_add' s t := Subtype.ext (ContinuousMap.ext (toEquivariant_add ⇑s ⇑t))
  map_smul' c s := Subtype.ext (ContinuousMap.ext (toEquivariant_const_smul c ⇑s))

/-- Definitional forward formula for `contSectionLinearEquiv`. -/
theorem contSectionLinearEquiv_def [ContinuousInv G]
    (s : Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) :
    ⇑((contSectionLinearEquiv 𝕜 G P F s : frameEquivariantSubmodule 𝕜 G P F) :
      C(TotalSpace G P, F)) = toEquivariant G ⇑s := (rfl)

/-- Forward evaluation formula for `contSectionLinearEquiv`. -/
@[simp, grind =] theorem contSectionLinearEquiv_apply [ContinuousInv G]
    (s : Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) (x : TotalSpace G P) :
    ((contSectionLinearEquiv 𝕜 G P F s : frameEquivariantSubmodule 𝕜 G P F) :
      C(TotalSpace G P, F)) x = toEquivariant G ⇑s x := (rfl)

/-- Inverse evaluation formula for `contSectionLinearEquiv`. -/
@[simp, grind =] theorem contSectionLinearEquiv_symm_apply [ContinuousInv G]
    (φ : frameEquivariantSubmodule 𝕜 G P F) (b : B) :
    (contSectionLinearEquiv 𝕜 G P F).symm φ b =
      ofEquivariant φ.1 (mem_frameEquivariantSubmodule_iff.mp φ.2) b := (rfl)

variable (𝕜 G P F) in
/-- Upgrade of `contSectionLinearEquiv` to a `C(B, 𝕜)`-linear equivalence between
`Bundle.ContSection 𝕜 F (AssociatedBundle G P F)` and `frameEquivariantSubmodule 𝕜 G P F`. -/
def contSectionContinuousMapLinearEquiv [ContinuousInv G] :
    Bundle.ContSection 𝕜 F (AssociatedBundle G P F) ≃ₗ[C(B, 𝕜)]
      frameEquivariantSubmodule 𝕜 G P F where
  toFun := contSectionLinearEquiv 𝕜 G P F
  invFun := (contSectionLinearEquiv 𝕜 G P F).symm
  left_inv := (contSectionLinearEquiv 𝕜 G P F).left_inv
  right_inv := (contSectionLinearEquiv 𝕜 G P F).right_inv
  map_add' := (contSectionLinearEquiv 𝕜 G P F).map_add
  map_smul' f s := Subtype.ext <| ContinuousMap.ext fun x ↦ by
    rw [RingHom.id_apply, contSectionLinearEquiv_apply,
      continuousMap_smul_frameEquivariantSubmodule_apply, contSectionLinearEquiv_apply]
    exact toEquivariant_continuousMap_smul f s x

/-- Forward evaluation formula for `contSectionContinuousMapLinearEquiv`. -/
@[simp, grind =] theorem contSectionContinuousMapLinearEquiv_apply [ContinuousInv G]
    (s : Bundle.ContSection 𝕜 F (AssociatedBundle G P F)) (x : TotalSpace G P) :
    ((contSectionContinuousMapLinearEquiv 𝕜 G P F s : frameEquivariantSubmodule 𝕜 G P F) :
      C(TotalSpace G P, F)) x = toEquivariant G ⇑s x := (rfl)

/-- Inverse evaluation formula for `contSectionContinuousMapLinearEquiv`. -/
@[simp, grind =] theorem contSectionContinuousMapLinearEquiv_symm_apply [ContinuousInv G]
    (φ : frameEquivariantSubmodule 𝕜 G P F) (b : B) :
    (contSectionContinuousMapLinearEquiv 𝕜 G P F).symm φ b =
      ofEquivariant φ.1 (mem_frameEquivariantSubmodule_iff.mp φ.2) b := (rfl)

end LinearSectionEquivCont

/-! ### Non-vacuity and separation witnesses over `B = ℝ`, `G = ℤˣ`, `F = ℝ` -/

section Witnesses

/-- Nonzero continuous map `(b, u) ↦ (u : ℤ) • b` on `TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ)`, serving
as a positive witness for `IsFrameEquivariant` and `frameEquivariantSubmodule`. -/
def realUnitsEquivariantWitness : C(TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ), ℝ) :=
  ⟨fun x ↦ (x.2 : ℤ) • x.proj, by
    have h := (Bundle.Trivial.homeomorphProd ℝ ℤˣ).continuous
    have hsmul : Continuous fun p : ℝ × ℤˣ ↦ (p.2 : ℤˣ) • p.1 := continuous_snd.smul continuous_fst
    exact (hsmul.comp h).congr fun x ↦ Units.smul_def x.2 x.proj⟩

/-- Evaluation formula for `realUnitsEquivariantWitness`. -/
@[simp, grind =]
theorem realUnitsEquivariantWitness_apply (x : TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ)) :
    realUnitsEquivariantWitness x = (x.2 : ℤ) • x.proj := (rfl)

/-- `realUnitsEquivariantWitness` is non-zero in `C(TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ), ℝ)`. -/
theorem realUnitsEquivariantWitness_ne_zero : realUnitsEquivariantWitness ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h ⟨(1 : ℝ), (1 : ℤˣ)⟩
  simp at h1

/-- `realUnitsEquivariantWitness` is frame-equivariant for the right action of `ℤˣ` on
`Bundle.Trivial ℝ ℤˣ` and the left sign action `(u : ℤ) • x` of `ℤˣ` on `ℝ`. -/
theorem isFrameEquivariant_realUnitsEquivariantWitness :
    IsFrameEquivariant ℤˣ ⇑realUnitsEquivariantWitness := by
  rw [isFrameEquivariant_iff]
  intro b p g
  change ((op g • p : ℤˣ) : ℤ) • b = g⁻¹ • ((p : ℤ) • b)
  rw [op_smul_eq_mul, Units.val_mul, Int.units_inv_eq_self, Units.smul_def, smul_smul, mul_comm]

/-- Non-vacuity witness: there exists a non-zero continuous frame-equivariant map on
`TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ)` valued in `ℝ`. -/
theorem exists_ne_zero_isFrameEquivariant_real_units :
    ∃ φ : C(TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ), ℝ), φ ≠ 0 ∧ IsFrameEquivariant ℤˣ ⇑φ :=
  ⟨realUnitsEquivariantWitness, realUnitsEquivariantWitness_ne_zero,
    isFrameEquivariant_realUnitsEquivariantWitness⟩

/-- Nontriviality of `frameEquivariantSubmodule ℝ ℤˣ (Bundle.Trivial ℝ ℤˣ) ℝ`. -/
instance instNontrivialFrameEquivariantSubmoduleRealUnits :
    Nontrivial (frameEquivariantSubmodule ℝ ℤˣ (Bundle.Trivial ℝ ℤˣ) ℝ) :=
  ⟨⟨⟨realUnitsEquivariantWitness, isFrameEquivariant_realUnitsEquivariantWitness⟩, 0,
    fun h ↦ realUnitsEquivariantWitness_ne_zero (congrArg Subtype.val h)⟩⟩

/-- Nontriviality of `Bundle.ContSection ℝ ℝ (AssociatedBundle ℤˣ (Bundle.Trivial ℝ ℤˣ) ℝ)`. -/
instance instNontrivialContSectionRealUnits :
    Nontrivial (Bundle.ContSection ℝ ℝ (AssociatedBundle ℤˣ (Bundle.Trivial ℝ ℤˣ) ℝ)) :=
  (contSectionLinearEquiv ℝ ℤˣ (Bundle.Trivial ℝ ℤˣ) ℝ).toEquiv.nontrivial

/-- Constant continuous map `(b, u) ↦ (1 : ℝ)` on `TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ)`, serving
as a negative witness for `IsFrameEquivariant`. -/
def realUnitsConstOneMap : C(TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ), ℝ) :=
  ContinuousMap.const _ (1 : ℝ)

/-- Evaluation formula for `realUnitsConstOneMap`. -/
@[simp, grind =] theorem realUnitsConstOneMap_apply (x : TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ)) :
    realUnitsConstOneMap x = 1 := (rfl)

/-- The constant map `(b, u) ↦ (1 : ℝ)` is not frame-equivariant under `ℤˣ`, since `-1 ∈ ℤˣ` acts
by negation on `ℝ`. -/
theorem not_isFrameEquivariant_realUnitsConstOneMap :
    ¬ IsFrameEquivariant ℤˣ ⇑realUnitsConstOneMap := by
  intro h
  have h1 := h.apply_smul 0 1 (-1)
  rw [realUnitsConstOneMap_apply, realUnitsConstOneMap_apply,
    Int.units_inv_eq_self, Units.smul_def] at h1
  norm_num at h1

/-- Negative witness: there exists a continuous map on `TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ)` valued
in `ℝ` that fails `IsFrameEquivariant`. -/
theorem exists_not_isFrameEquivariant_real_units :
    ∃ φ : C(TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ), ℝ), ¬ IsFrameEquivariant ℤˣ ⇑φ :=
  ⟨realUnitsConstOneMap, not_isFrameEquivariant_realUnitsConstOneMap⟩

end Witnesses

end Bundle.AssociatedBundle

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.AssociatedBundle

@[reducible] alias AdjointFiber :=
  Bundle.AssociatedBundle.AdjointFiber

@[reducible] alias AdjointFiber.instGroup :=
  Bundle.AssociatedBundle.AdjointFiber.instGroup

@[reducible] alias AdjointFiber.instTopologicalSpace :=
  Bundle.AssociatedBundle.AdjointFiber.instTopologicalSpace

alias AdjointFiber.instIsTopologicalGroup :=
  Bundle.AssociatedBundle.AdjointFiber.instIsTopologicalGroup

@[reducible] alias AdjointFiber.ofAdjointFiber :=
  Bundle.AssociatedBundle.AdjointFiber.ofAdjointFiber

@[reducible] alias AdjointFiber.toAdjointFiber :=
  Bundle.AssociatedBundle.AdjointFiber.toAdjointFiber

@[reducible] alias AdjointFiber.homeomorph :=
  Bundle.AssociatedBundle.AdjointFiber.homeomorph

alias AdjointFiber.toAdjointFiber_ofAdjointFiber :=
  Bundle.AssociatedBundle.AdjointFiber.toAdjointFiber_ofAdjointFiber

alias AdjointFiber.ofAdjointFiber_toAdjointFiber :=
  Bundle.AssociatedBundle.AdjointFiber.ofAdjointFiber_toAdjointFiber

@[reducible] alias AdjointFiber.instMulDistribMulAction :=
  Bundle.AssociatedBundle.AdjointFiber.instMulDistribMulAction

alias AdjointFiber.ofAdjointFiber_smul :=
  Bundle.AssociatedBundle.AdjointFiber.ofAdjointFiber_smul

alias AdjointFiber.smul_toAdjointFiber :=
  Bundle.AssociatedBundle.AdjointFiber.smul_toAdjointFiber

alias AdjointFiber.ofAdjointFiber_smul_eq_conjAct :=
  Bundle.AssociatedBundle.AdjointFiber.ofAdjointFiber_smul_eq_conjAct

alias AdjointFiber.ofAdjointFiber_smul_eq_mulAut_conj :=
  Bundle.AssociatedBundle.AdjointFiber.ofAdjointFiber_smul_eq_mulAut_conj

alias AdjointFiber.instContinuousSMul :=
  Bundle.AssociatedBundle.AdjointFiber.instContinuousSMul

alias isFrameEquivariant_adjointFiber_iff :=
  Bundle.AssociatedBundle.isFrameEquivariant_adjointFiber_iff

alias isFrameEquivariant_toAdjointFiber_iff :=
  Bundle.AssociatedBundle.isFrameEquivariant_toAdjointFiber_iff

@[reducible] alias AdjointBundle :=
  Bundle.AssociatedBundle.AdjointBundle

@[reducible] alias instGroupAdjointBundle :=
  Bundle.AssociatedBundle.instGroupAdjointBundle

alias mk_adjoint_mul :=
  Bundle.AssociatedBundle.mk_adjoint_mul

alias mk_adjoint_one :=
  Bundle.AssociatedBundle.mk_adjoint_one

alias mk_adjoint_inv :=
  Bundle.AssociatedBundle.mk_adjoint_inv

@[reducible] alias adjointContSectionEquiv :=
  Bundle.AssociatedBundle.adjointContSectionEquiv

alias adjointContSectionEquiv_apply :=
  Bundle.AssociatedBundle.adjointContSectionEquiv_apply

@[reducible] alias instGroupAdjointContSection :=
  Bundle.AssociatedBundle.instGroupAdjointContSection

alias adjointContSectionEquiv_symm_apply :=
  Bundle.AssociatedBundle.adjointContSectionEquiv_symm_apply

alias adjointContSection_mul_apply :=
  Bundle.AssociatedBundle.adjointContSection_mul_apply

alias adjointContSection_one_apply :=
  Bundle.AssociatedBundle.adjointContSection_one_apply

@[reducible] alias adjointContSectionMulEquiv :=
  Bundle.AssociatedBundle.adjointContSectionMulEquiv

alias adjointContSectionMulEquiv_apply :=
  Bundle.AssociatedBundle.adjointContSectionMulEquiv_apply

alias adjointContSectionMulEquiv_symm_apply :=
  Bundle.AssociatedBundle.adjointContSectionMulEquiv_symm_apply

@[reducible] alias adjointContSectionMulEquivGaugeGroup :=
  Bundle.AssociatedBundle.adjointContSectionMulEquivGaugeGroup

alias adjointContSectionMulEquivGaugeGroup_equivAt :=
  Bundle.AssociatedBundle.adjointContSectionMulEquivGaugeGroup_equivAt

alias adjointContSectionMulEquivGaugeGroup_symm_apply :=
  Bundle.AssociatedBundle.adjointContSectionMulEquivGaugeGroup_symm_apply

@[reducible] alias frameEquivariantSubmodule :=
  Bundle.AssociatedBundle.frameEquivariantSubmodule

alias mem_frameEquivariantSubmodule_iff :=
  Bundle.AssociatedBundle.mem_frameEquivariantSubmodule_iff

@[reducible] alias instSMulContinuousMapFrameEquivariantSubmodule :=
  Bundle.AssociatedBundle.instSMulContinuousMapFrameEquivariantSubmodule

alias continuousMap_smul_frameEquivariantSubmodule_apply :=
  Bundle.AssociatedBundle.continuousMap_smul_frameEquivariantSubmodule_apply

@[reducible] alias instModuleContinuousMapFrameEquivariantSubmodule :=
  Bundle.AssociatedBundle.instModuleContinuousMapFrameEquivariantSubmodule

alias continuous_zero_associatedSection :=
  Bundle.AssociatedBundle.continuous_zero_associatedSection

alias continuous_add_associatedSection :=
  Bundle.AssociatedBundle.continuous_add_associatedSection

alias continuous_smul_associatedSection :=
  Bundle.AssociatedBundle.continuous_smul_associatedSection

@[reducible] alias instZeroContSection :=
  Bundle.AssociatedBundle.instZeroContSection

@[reducible] alias instAddContSection :=
  Bundle.AssociatedBundle.instAddContSection

@[reducible] alias instNegContSection :=
  Bundle.AssociatedBundle.instNegContSection

@[reducible] alias instSubContSection :=
  Bundle.AssociatedBundle.instSubContSection

@[reducible] alias instSMulNatContSection :=
  Bundle.AssociatedBundle.instSMulNatContSection

@[reducible] alias instSMulIntContSection :=
  Bundle.AssociatedBundle.instSMulIntContSection

@[reducible] alias instAddCommGroupContSection :=
  Bundle.AssociatedBundle.instAddCommGroupContSection

@[reducible] alias instSMulContSection :=
  Bundle.AssociatedBundle.instSMulContSection

@[reducible] alias instModuleContSection :=
  Bundle.AssociatedBundle.instModuleContSection

@[reducible] alias instSMulContinuousMapContSection :=
  Bundle.AssociatedBundle.instSMulContinuousMapContSection

@[reducible] alias instModuleContinuousMapContSection :=
  Bundle.AssociatedBundle.instModuleContinuousMapContSection

alias instIsScalarTowerContSection :=
  Bundle.AssociatedBundle.instIsScalarTowerContSection

alias toEquivariant_zero :=
  Bundle.AssociatedBundle.toEquivariant_zero

alias toEquivariant_add :=
  Bundle.AssociatedBundle.toEquivariant_add

alias toEquivariant_neg :=
  Bundle.AssociatedBundle.toEquivariant_neg

alias toEquivariant_sub :=
  Bundle.AssociatedBundle.toEquivariant_sub

alias toEquivariant_fun_smul :=
  Bundle.AssociatedBundle.toEquivariant_fun_smul

alias toEquivariant_const_smul :=
  Bundle.AssociatedBundle.toEquivariant_const_smul

alias toEquivariant_continuousMap_smul :=
  Bundle.AssociatedBundle.toEquivariant_continuousMap_smul

@[reducible] alias contSectionLinearEquiv :=
  Bundle.AssociatedBundle.contSectionLinearEquiv

alias contSectionLinearEquiv_def :=
  Bundle.AssociatedBundle.contSectionLinearEquiv_def

alias contSectionLinearEquiv_apply :=
  Bundle.AssociatedBundle.contSectionLinearEquiv_apply

alias contSectionLinearEquiv_symm_apply :=
  Bundle.AssociatedBundle.contSectionLinearEquiv_symm_apply

@[reducible] alias contSectionContinuousMapLinearEquiv :=
  Bundle.AssociatedBundle.contSectionContinuousMapLinearEquiv

alias contSectionContinuousMapLinearEquiv_apply :=
  Bundle.AssociatedBundle.contSectionContinuousMapLinearEquiv_apply

alias contSectionContinuousMapLinearEquiv_symm_apply :=
  Bundle.AssociatedBundle.contSectionContinuousMapLinearEquiv_symm_apply

@[reducible] alias realUnitsEquivariantWitness :=
  Bundle.AssociatedBundle.realUnitsEquivariantWitness

alias realUnitsEquivariantWitness_apply :=
  Bundle.AssociatedBundle.realUnitsEquivariantWitness_apply

alias realUnitsEquivariantWitness_ne_zero :=
  Bundle.AssociatedBundle.realUnitsEquivariantWitness_ne_zero

alias isFrameEquivariant_realUnitsEquivariantWitness :=
  Bundle.AssociatedBundle.isFrameEquivariant_realUnitsEquivariantWitness

alias exists_ne_zero_isFrameEquivariant_real_units :=
  Bundle.AssociatedBundle.exists_ne_zero_isFrameEquivariant_real_units

alias instNontrivialFrameEquivariantSubmoduleRealUnits :=
  Bundle.AssociatedBundle.instNontrivialFrameEquivariantSubmoduleRealUnits

alias instNontrivialContSectionRealUnits :=
  Bundle.AssociatedBundle.instNontrivialContSectionRealUnits

@[reducible] alias realUnitsConstOneMap :=
  Bundle.AssociatedBundle.realUnitsConstOneMap

alias realUnitsConstOneMap_apply :=
  Bundle.AssociatedBundle.realUnitsConstOneMap_apply

alias not_isFrameEquivariant_realUnitsConstOneMap :=
  Bundle.AssociatedBundle.not_isFrameEquivariant_realUnitsConstOneMap

alias exists_not_isFrameEquivariant_real_units :=
  Bundle.AssociatedBundle.exists_not_isFrameEquivariant_real_units

end TauCeti.AssociatedBundle
