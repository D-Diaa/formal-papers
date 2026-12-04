module

public import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle
public import TauCeti.Topology.FiberBundle.Principal.Trivialization.Homotopy

/-!
# Principal Bundle Morphisms, Automatic Invertibility, and Triviality Criteria

Every morphism of topological principal `G`-bundles over a common base `B`—requiring neither
manifold smoothness, Lie-group structure, nor separation hypotheses on `B` or `G`—is
unconditionally bijective on fibers and, when `G` is a topological group, automatically has a
continuous inverse on total spaces. Building on `TauCeti.PrincipalBundle` and
`TauCeti.PrincipalBundle.GlobalTrivialization`, this module establishes unconditional fiberwise
bijectivity, automatic inverse continuity, bundled principal-bundle isomorphisms `Equiv G P Q`
with pullbacks, the identification with `GlobalTrivialization G P`, and the four-way equivalence
characterizing global triviality of principal bundles.

## Main declarations

* `TauCeti.PrincipalBundle.division_map_eq`,
  `TauCeti.PrincipalBundle.injective_of_equivariant`,
  `TauCeti.PrincipalBundle.surjective_of_equivariant`,
  `TauCeti.PrincipalBundle.bijective_of_equivariant`,
  `TauCeti.PrincipalBundle.equivOfEquivariant`: unconditional division preservation, fiberwise
  bijectivity, and explicit choice-free fiberwise equivalence `P b ≃ Q b` of any right
  `G`-equivariant fiber family `ϕ : ∀ b, P b → Q b`, together with the universal inverse formula
  `(equivOfEquivariant G ϕ hϕ b).symm q = op (division G (ϕ b p) q) • p` for every reference point
  `p : P b`.
* `TauCeti.PrincipalBundle.continuous_symm_of_equivariant`,
  `TauCeti.PrincipalBundle.continuous_symm_of_equivAt`: automatic continuity on total spaces of the
  fiberwise inverse of any continuous right `G`-equivariant map of principal `G`-bundles when `G`
  is a topological group.
* `TauCeti.PrincipalBundle.Equiv`: bundled right `G`-equivariant homeomorphisms of principal
  bundles over `B`, equipped with `equivAt`, `toHomeomorph`, `refl`, `symm`, `trans`,
  `ofEquivariant`, `pullback`, and `globalTrivializationEquiv`.
* `TauCeti.PrincipalBundle.principal_triviality_tfae`: four-way equivalence between existence of a
  continuous global section, existence of a `GlobalTrivialization G P`, existence of a principal
  bundle isomorphism `Equiv G P (Bundle.Trivial B G)`, and topological triviality
  `IsHomeomorphicTrivialFiberBundle G (π G P)`.
-/

public section

open Bundle MulOpposite Set Topology

namespace TauCeti.PrincipalBundle

/-! ### Unconditional fiberwise bijectivity of equivariant maps -/

section SurjectiveOfEquivariant

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

/-- Every fiberwise right `G`-equivariant map `ϕ : ∀ b, P b → Q b` from a `G`-fiber bundle `P`
carrying fiberwise right `G`-actions into a principal `G`-bundle `Q` is unconditionally surjective
on every fiber, requiring no continuity on `ϕ` or on the group operations of `G`. -/
theorem surjective_of_equivariant {ϕ : ∀ b, P b → Q b}
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p) (b : B) :
    Function.Surjective (ϕ b) := by
  intro q
  let p₀ : P b := (FiberBundle.homeomorphAt G P b).symm 1
  exact ⟨op (division G (ϕ b p₀) q) • p₀, by rw [hϕ, smul_division]⟩

end SurjectiveOfEquivariant

section EquivariantBijectivity

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

/-- Any fiberwise right `G`-equivariant map between principal `G`-bundles preserves the principal
division map on every fiber, without continuity assumptions on the map or on `G`. -/
theorem division_map_eq {ϕ : ∀ b, P b → Q b}
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (b : B) (p₁ p₂ : P b) :
    division G (ϕ b p₁) (ϕ b p₂) = division G p₁ p₂ := by
  rw [division_eq_iff, ← hϕ, smul_division]

/-- Every fiberwise right `G`-equivariant map between principal `G`-bundles is unconditionally
injective on every fiber. -/
theorem injective_of_equivariant {ϕ : ∀ b, P b → Q b}
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p) (b : B) :
    Function.Injective (ϕ b) := by
  intro p₁ p₂ hp
  rw [← smul_division (G := G) p₁ p₂, ← division_map_eq hϕ b p₁ p₂, hp, division_self, op_one,
    one_smul]

/-- Every fiberwise right `G`-equivariant map between principal `G`-bundles is unconditionally
bijective on every fiber, requiring neither continuity of `ϕ` nor continuity of multiplication or
inversion in `G`. -/
theorem bijective_of_equivariant {ϕ : ∀ b, P b → Q b}
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p) (b : B) :
    Function.Bijective (ϕ b) :=
  ⟨injective_of_equivariant hϕ b, surjective_of_equivariant hϕ b⟩

variable (G) in
/-- Explicit fiberwise equivalence `P b ≃ Q b` induced by a right `G`-equivariant fiber family
`ϕ : ∀ b, P b → Q b` between principal `G`-bundles, with inverse defined without choice from the
preferred reference point `p₀ = (FiberBundle.homeomorphAt G P b).symm 1` via
`q ↦ op (division G (ϕ b p₀) q) • p₀`. -/
noncomputable def equivOfEquivariant (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p) (b : B) :
    P b ≃ Q b where
  toFun := ϕ b
  invFun q :=
    let p₀ := (FiberBundle.homeomorphAt G P b).symm 1
    op (division G (ϕ b p₀) q) • p₀
  left_inv p := by
    dsimp only
    rw [division_map_eq hϕ, smul_division]
  right_inv q := by
    dsimp only
    rw [hϕ, smul_division]

/-- Definitional unfolding of `equivOfEquivariant`. -/
theorem equivOfEquivariant_def (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p) (b : B) :
    equivOfEquivariant G ϕ hϕ b =
      { toFun := ϕ b
        invFun := fun q ↦
          let p₀ := (FiberBundle.homeomorphAt G P b).symm 1
          op (division G (ϕ b p₀) q) • p₀
        left_inv := fun p ↦ by dsimp only; rw [division_map_eq hϕ, smul_division]
        right_inv := fun q ↦ by dsimp only; rw [hϕ, smul_division] } :=
  (rfl)

/-- Forward evaluation formula for `equivOfEquivariant`. -/
@[simp, grind =]
theorem equivOfEquivariant_apply (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p) (b : B) (p : P b) :
    equivOfEquivariant G ϕ hϕ b p = ϕ b p :=
  (rfl)

/-- Universal explicit formula for the inverse of `equivOfEquivariant`: for every reference point
`p : P b` and every target point `q : Q b`, `(equivOfEquivariant G ϕ hϕ b).symm q` equals
`op (division G (ϕ b p) q) • p`. -/
theorem equivOfEquivariant_symm_apply (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (b : B) (p : P b) (q : Q b) :
    (equivOfEquivariant G ϕ hϕ b).symm q = op (division G (ϕ b p) q) • p := by
  apply (equivOfEquivariant G ϕ hϕ b).injective
  rw [Equiv.apply_symm_apply, equivOfEquivariant_apply, hϕ, smul_division]

/-- The fiberwise inverse `(equivOfEquivariant G ϕ hϕ b).symm` is right `G`-equivariant. -/
@[simp, grind =]
theorem equivOfEquivariant_symm_op_smul (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (b : B) (q : Q b) (g : G) :
    (equivOfEquivariant G ϕ hϕ b).symm (op g • q) =
      op g • (equivOfEquivariant G ϕ hϕ b).symm q := by
  apply (equivOfEquivariant G ϕ hϕ b).injective
  rw [Equiv.apply_symm_apply, equivOfEquivariant_apply, hϕ,
    ← equivOfEquivariant_apply (G := G) ϕ hϕ, Equiv.apply_symm_apply]

/-- The fiberwise inverse `(equivOfEquivariant G ϕ hϕ b).symm` preserves principal division. -/
@[simp, grind =]
theorem division_equivOfEquivariant_symm (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (b : B) (q₁ q₂ : Q b) :
    division G ((equivOfEquivariant G ϕ hϕ b).symm q₁)
      ((equivOfEquivariant G ϕ hϕ b).symm q₂) = division G q₁ q₂ := by
  rw [← division_map_eq hϕ b]
  simp only [← equivOfEquivariant_apply (G := G) ϕ hϕ, Equiv.apply_symm_apply]

end EquivariantBijectivity

/-! ### Automatic continuity of the inverse on total spaces -/

section AutomaticContinuity

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

/-- Automatic inverse continuity for topological principal `G`-bundles: if `ϕ : ∀ b, P b → Q b` is
fiberwise right `G`-equivariant and its induced total-space map `⟨b, p⟩ ↦ ⟨b, ϕ b p⟩` is
continuous, then the inverse total-space map `⟨b, q⟩ ↦ ⟨b, (equivOfEquivariant G ϕ hϕ b).symm q⟩`
is automatically continuous. -/
theorem continuous_symm_of_equivariant (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (hcont : Continuous fun x : TotalSpace G P ↦ (⟨x.proj, ϕ x.proj x.2⟩ : TotalSpace G Q)) :
    Continuous fun y : TotalSpace G Q ↦
      (⟨y.proj, (equivOfEquivariant G ϕ hϕ y.proj).symm y.2⟩ : TotalSpace G P) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  let _ : ∀ b, Nonempty (P b) := fun b ↦ ⟨(FiberBundle.homeomorphAt G P b).symm 1⟩
  let e := trivializationAt G P y₀.proj
  have hb₀ : y₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt G P y₀.proj
  let σ : ∀ b, P b := fun b ↦ e.symm b 1
  have hproj : ContinuousAt (π G Q) y₀ := (FiberBundle.continuous_proj G Q).continuousAt
  have hσ_ev :
      (fun y : TotalSpace G Q ↦ TotalSpace.mk' G y.proj (σ y.proj)) =ᶠ[𝓝 y₀]
        fun y : TotalSpace G Q ↦ e.toOpenPartialHomeomorph.symm (y.proj, 1) := by
    filter_upwards [hproj.preimage_mem_nhds (e.open_baseSet.mem_nhds hb₀)] with y hy
    exact e.mk_symm hy 1
  have hσ : ContinuousAt (fun y : TotalSpace G Q ↦ TotalSpace.mk' G y.proj (σ y.proj)) y₀ := by
    refine ((e.continuousAt_symm (e.mem_target.2 hb₀)).comp
      (hproj.prodMk continuousAt_const)).congr_of_eventuallyEq hσ_ev
  have hϕσ :
      ContinuousAt (fun y : TotalSpace G Q ↦ TotalSpace.mk' G y.proj (ϕ y.proj (σ y.proj))) y₀ :=
    hcont.continuousAt.comp hσ
  have hq : ContinuousAt (fun y : TotalSpace G Q ↦ TotalSpace.mk' G y.proj y.2) y₀ :=
    continuousAt_id
  have hdiv :
      ContinuousAt (fun y : TotalSpace G Q ↦ division G (ϕ y.proj (σ y.proj)) y.2) y₀ :=
    hϕσ.division hq
  have hsmul :
      ContinuousAt (fun y : TotalSpace G Q ↦
        TotalSpace.mk' G y.proj (op (division G (ϕ y.proj (σ y.proj)) y.2) • σ y.proj)) y₀ :=
    hσ.totalSpaceMk_smul hdiv
  refine hsmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  exact congrArg (TotalSpace.mk' G y.proj)
    (equivOfEquivariant_symm_apply ϕ hϕ y.proj (σ y.proj) y.2)

/-- Automatic inverse continuity for an already-bundled family of right `G`-equivariant fiber
equivalences `e : ∀ b, P b ≃ Q b`: continuity of `⟨b, p⟩ ↦ ⟨b, e b p⟩` implies continuity of
`⟨b, q⟩ ↦ ⟨b, (e b).symm q⟩`. -/
theorem continuous_symm_of_equivAt (e : ∀ b, P b ≃ Q b)
    (he : ∀ b (p : P b) (g : G), e b (op g • p) = op g • e b p)
    (hcont : Continuous fun x : TotalSpace G P ↦ (⟨x.proj, e x.proj x.2⟩ : TotalSpace G Q)) :
    Continuous fun y : TotalSpace G Q ↦
      (⟨y.proj, (e y.proj).symm y.2⟩ : TotalSpace G P) := by
  have hsymm : ∀ (b : B) (q : Q b),
      (equivOfEquivariant G (fun b ↦ e b) he b).symm q = (e b).symm q := by
    intro b q
    apply (e b).injective
    rw [Equiv.apply_symm_apply]
    exact (equivOfEquivariant G (fun b ↦ e b) he b).apply_symm_apply q
  simpa only [hsymm] using continuous_symm_of_equivariant (fun b ↦ e b) he hcont

end AutomaticContinuity

/-! ### Bundled principal bundle isomorphisms -/

section BundledEquiv

/-- An isomorphism of principal `G`-bundles over a common base `B`: a family of fiber equivalences
`equivAt : ∀ b, P b ≃ Q b` that is fiberwise right `G`-equivariant and induces mutually inverse
continuous maps on total spaces covering the identity on `B`. -/
structure Equiv (G : Type*) [Group G] [TopologicalSpace G]
    {B : Type*}
    (P Q : B → Type*) [TopologicalSpace (TotalSpace G P)] [TopologicalSpace (TotalSpace G Q)]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Gᵐᵒᵖ (Q b)] where
  /-- The right `G`-equivariant equivalence on the fiber over `b`. -/
  equivAt : ∀ b, P b ≃ Q b
  /-- Continuity of the induced forward map on total spaces. -/
  continuous_toFun :
    Continuous fun x : TotalSpace G P ↦ (⟨x.proj, equivAt x.proj x.2⟩ : TotalSpace G Q)
  /-- Continuity of the induced inverse map on total spaces. -/
  continuous_invFun :
    Continuous fun y : TotalSpace G Q ↦ (⟨y.proj, (equivAt y.proj).symm y.2⟩ : TotalSpace G P)
  /-- Fiberwise right `G`-equivariance of `equivAt`. -/
  equivAt_op_smul' : ∀ (b : B) (p : P b) (g : G), equivAt b (op g • p) = op g • equivAt b p

namespace Equiv

section Core

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*}
  {P Q R S : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [TopologicalSpace (TotalSpace G Q)]
  [TopologicalSpace (TotalSpace G R)] [TopologicalSpace (TotalSpace G S)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
  [∀ b, MulAction Gᵐᵒᵖ (R b)] [∀ b, MulAction Gᵐᵒᵖ (S b)]

/-- Principal bundle isomorphisms are uniquely determined by their fiberwise action. -/
@[ext]
theorem ext {Φ Ψ : Equiv G P Q} (h : ∀ b p, Φ.equivAt b p = Ψ.equivAt b p) : Φ = Ψ := by
  cases Φ
  cases Ψ
  congr
  funext b
  exact _root_.Equiv.ext (h b)

/-- Fiberwise right `G`-equivariance of a principal bundle isomorphism. -/
@[simp, grind =]
theorem equivAt_op_smul (Φ : Equiv G P Q) (b : B) (p : P b) (g : G) :
    Φ.equivAt b (op g • p) = op g • Φ.equivAt b p :=
  Φ.equivAt_op_smul' b p g

/-- Fiberwise right `G`-equivariance of the inverse of a principal bundle isomorphism. -/
@[simp, grind =]
theorem equivAt_symm_op_smul (Φ : Equiv G P Q) (b : B) (q : Q b) (g : G) :
    (Φ.equivAt b).symm (op g • q) = op g • (Φ.equivAt b).symm q := by
  apply (Φ.equivAt b).injective
  rw [_root_.Equiv.apply_symm_apply, Φ.equivAt_op_smul, _root_.Equiv.apply_symm_apply]

/-- The total-space homeomorphism `TotalSpace G P ≃ₜ TotalSpace G Q` covering `id_B` induced by a
principal bundle isomorphism `Φ : Equiv G P Q`. -/
def toHomeomorph (Φ : Equiv G P Q) : TotalSpace G P ≃ₜ TotalSpace G Q where
  toFun x := ⟨x.proj, Φ.equivAt x.proj x.2⟩
  invFun y := ⟨y.proj, (Φ.equivAt y.proj).symm y.2⟩
  left_inv x := by simp
  right_inv y := by simp
  continuous_toFun := Φ.continuous_toFun
  continuous_invFun := Φ.continuous_invFun

/-- Definitional unfolding of `Equiv.toHomeomorph`. -/
theorem toHomeomorph_def (Φ : Equiv G P Q) :
    Φ.toHomeomorph =
      { toFun := fun x ↦ ⟨x.proj, Φ.equivAt x.proj x.2⟩
        invFun := fun y ↦ ⟨y.proj, (Φ.equivAt y.proj).symm y.2⟩
        left_inv := fun x ↦ by simp
        right_inv := fun y ↦ by simp
        continuous_toFun := Φ.continuous_toFun
        continuous_invFun := Φ.continuous_invFun } :=
  (rfl)

/-- Forward evaluation formula for `Equiv.toHomeomorph`. -/
@[simp, grind =]
theorem toHomeomorph_apply (Φ : Equiv G P Q) (x : TotalSpace G P) :
    Φ.toHomeomorph x = ⟨x.proj, Φ.equivAt x.proj x.2⟩ :=
  (rfl)

/-- Inverse evaluation formula for `Equiv.toHomeomorph`. -/
@[simp, grind =]
theorem toHomeomorph_symm_apply (Φ : Equiv G P Q) (y : TotalSpace G Q) :
    Φ.toHomeomorph.symm y = ⟨y.proj, (Φ.equivAt y.proj).symm y.2⟩ :=
  (rfl)

/-- `Equiv.toHomeomorph` preserves the base projection. -/
@[grind =]
theorem proj_toHomeomorph (Φ : Equiv G P Q) (x : TotalSpace G P) :
    (Φ.toHomeomorph x).proj = x.proj :=
  (rfl)

/-- The inverse of `Equiv.toHomeomorph` preserves the base projection. -/
@[grind =]
theorem proj_toHomeomorph_symm (Φ : Equiv G P Q) (y : TotalSpace G Q) :
    (Φ.toHomeomorph.symm y).proj = y.proj :=
  (rfl)

/-- `Equiv.toHomeomorph` is right `G`-equivariant on total spaces. -/
@[grind =]
theorem toHomeomorph_op_smul (Φ : Equiv G P Q) (x : TotalSpace G P) (g : G) :
    Φ.toHomeomorph (op g • x) = op g • Φ.toHomeomorph x :=
  TotalSpace.mk_inj.mpr (Φ.equivAt_op_smul x.proj x.2 g)

/-- `EquivLike` instance viewing a principal bundle isomorphism as its total-space bijection. -/
instance instEquivLike : EquivLike (Equiv G P Q) (TotalSpace G P) (TotalSpace G Q) where
  coe Φ := Φ.toHomeomorph
  inv Φ := Φ.toHomeomorph.symm
  left_inv Φ := Φ.toHomeomorph.left_inv
  right_inv Φ := Φ.toHomeomorph.right_inv
  coe_injective' Φ Ψ h _ := by
    ext b p
    exact TotalSpace.mk_inj.mp (congrFun h ⟨b, p⟩)

/-- `HomeomorphClass` instance witnessing that every principal bundle isomorphism acts on total
spaces as a homeomorphism. -/
instance instHomeomorphClass : HomeomorphClass (Equiv G P Q) (TotalSpace G P) (TotalSpace G Q) where
  map_continuous := continuous_toFun
  inv_continuous := continuous_invFun

/-- Function-coercion evaluation formula for `Equiv G P Q` on total-space points. -/
@[simp, grind =]
theorem apply_eq (Φ : Equiv G P Q) (x : TotalSpace G P) :
    Φ x = ⟨x.proj, Φ.equivAt x.proj x.2⟩ :=
  (rfl)

/-- A principal bundle isomorphism is uniquely determined by its total-space homeomorphism. -/
theorem toHomeomorph_injective :
    Function.Injective (toHomeomorph : Equiv G P Q → TotalSpace G P ≃ₜ TotalSpace G Q) :=
  fun _ _ h ↦ DFunLike.ext _ _ fun x ↦ congrArg (· x) h

variable (G P) in
/-- The identity isomorphism of a principal `G`-bundle `P`. -/
def refl : Equiv G P P where
  equivAt _ := _root_.Equiv.refl _
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id
  equivAt_op_smul' _ _ _ := rfl

variable (G P) in
/-- Definitional unfolding of `Equiv.refl`. -/
theorem refl_def :
    refl G P =
      { equivAt := fun _ ↦ _root_.Equiv.refl _
        continuous_toFun := continuous_id
        continuous_invFun := continuous_id
        equivAt_op_smul' := fun _ _ _ ↦ rfl } :=
  (rfl)

/-- Fiberwise evaluation of the identity isomorphism `Equiv.refl`. -/
@[simp, grind =]
theorem equivAt_refl (b : B) (p : P b) : (refl G P).equivAt b p = p :=
  (rfl)

/-- The total-space homeomorphism of `Equiv.refl` is `Homeomorph.refl`. -/
@[simp]
theorem toHomeomorph_refl :
    (refl G P).toHomeomorph = Homeomorph.refl (TotalSpace G P) :=
  (rfl)

variable (G P) in
/-- The identity isomorphism witnesses that `Equiv G P P` is inhabited. -/
instance instInhabited : Inhabited (Equiv G P P) :=
  ⟨refl G P⟩

/-- The inverse principal bundle isomorphism `Equiv G Q P` of `Φ : Equiv G P Q`. -/
def symm (Φ : Equiv G P Q) : Equiv G Q P where
  equivAt b := (Φ.equivAt b).symm
  continuous_toFun := Φ.continuous_invFun
  continuous_invFun := Φ.continuous_toFun
  equivAt_op_smul' := Φ.equivAt_symm_op_smul

/-- Definitional unfolding of `Equiv.symm`. -/
theorem symm_def (Φ : Equiv G P Q) :
    Φ.symm =
      { equivAt := fun b ↦ (Φ.equivAt b).symm
        continuous_toFun := Φ.continuous_invFun
        continuous_invFun := Φ.continuous_toFun
        equivAt_op_smul' := Φ.equivAt_symm_op_smul } :=
  (rfl)

/-- Fiberwise equivalence of the inverse isomorphism `Φ.symm`. -/
@[simp, grind =]
theorem equivAt_symm (Φ : Equiv G P Q) (b : B) :
    Φ.symm.equivAt b = (Φ.equivAt b).symm :=
  (rfl)

/-- Double inversion `Φ.symm.symm = Φ`. -/
@[simp]
theorem symm_symm (Φ : Equiv G P Q) : Φ.symm.symm = Φ :=
  (rfl)

/-- Inversion `Equiv.symm` is a bijection between `Equiv G P Q` and `Equiv G Q P`. -/
theorem symm_bijective : Function.Bijective (symm : Equiv G P Q → Equiv G Q P) :=
  Function.bijective_iff_has_inverse.mpr ⟨symm, symm_symm, symm_symm⟩

/-- The inverse of `Equiv.refl` is `Equiv.refl`. -/
@[simp]
theorem symm_refl : (refl G P).symm = refl G P :=
  (rfl)

/-- The total-space homeomorphism of `Φ.symm` is `Φ.toHomeomorph.symm`. -/
@[simp]
theorem toHomeomorph_symm (Φ : Equiv G P Q) :
    Φ.symm.toHomeomorph = Φ.toHomeomorph.symm :=
  (rfl)

/-- Diagrammatic composition of principal bundle isomorphisms: `Φ.trans Ψ` applies `Φ` followed by
`Ψ`, matching `Equiv.trans` and `Homeomorph.trans`. -/
def trans (Φ : Equiv G P Q) (Ψ : Equiv G Q R) : Equiv G P R where
  equivAt b := (Φ.equivAt b).trans (Ψ.equivAt b)
  continuous_toFun := Ψ.continuous_toFun.comp Φ.continuous_toFun
  continuous_invFun := Φ.continuous_invFun.comp Ψ.continuous_invFun
  equivAt_op_smul' b p g := by simp

/-- Definitional unfolding of `Equiv.trans`. -/
theorem trans_def (Φ : Equiv G P Q) (Ψ : Equiv G Q R) :
    Φ.trans Ψ =
      { equivAt := fun b ↦ (Φ.equivAt b).trans (Ψ.equivAt b)
        continuous_toFun := Ψ.continuous_toFun.comp Φ.continuous_toFun
        continuous_invFun := Φ.continuous_invFun.comp Ψ.continuous_invFun
        equivAt_op_smul' := fun b p g ↦ by simp } :=
  (rfl)

/-- Fiberwise evaluation of the composite isomorphism `Φ.trans Ψ`. -/
@[simp, grind =]
theorem equivAt_trans (Φ : Equiv G P Q) (Ψ : Equiv G Q R) (b : B) (p : P b) :
    (Φ.trans Ψ).equivAt b p = Ψ.equivAt b (Φ.equivAt b p) :=
  (rfl)

/-- The total-space homeomorphism of `Φ.trans Ψ` is `Φ.toHomeomorph.trans Ψ.toHomeomorph`. -/
@[simp]
theorem toHomeomorph_trans (Φ : Equiv G P Q) (Ψ : Equiv G Q R) :
    (Φ.trans Ψ).toHomeomorph = Φ.toHomeomorph.trans Ψ.toHomeomorph :=
  (rfl)

/-- Left identity law for `Equiv.trans`. -/
@[simp]
theorem refl_trans (Φ : Equiv G P Q) : (refl G P).trans Φ = Φ := by
  ext b p
  rfl

/-- Right identity law for `Equiv.trans`. -/
@[simp]
theorem trans_refl (Φ : Equiv G P Q) : Φ.trans (refl G Q) = Φ := by
  ext b p
  rfl

/-- Associativity of composition `Equiv.trans`. -/
theorem trans_assoc (Φ : Equiv G P Q) (Ψ : Equiv G Q R) (Θ : Equiv G R S) :
    (Φ.trans Ψ).trans Θ = Φ.trans (Ψ.trans Θ) := by
  ext b p
  rfl

/-- Right inverse law `Φ.trans Φ.symm = refl G P`. -/
@[simp]
theorem trans_symm (Φ : Equiv G P Q) : Φ.trans Φ.symm = refl G P := by
  ext b p
  simp

/-- Left inverse law `Φ.symm.trans Φ = refl G Q`. -/
@[simp]
theorem symm_trans (Φ : Equiv G P Q) : Φ.symm.trans Φ = refl G Q := by
  ext b q
  simp

/-- Anti-distributivity of `Equiv.symm` over `Equiv.trans`. -/
theorem symm_trans_rev (Φ : Equiv G P Q) (Ψ : Equiv G Q R) :
    (Φ.trans Ψ).symm = Ψ.symm.trans Φ.symm := by
  ext b r
  rfl

end Core

section PrincipalAPI

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

/-- Every principal bundle isomorphism preserves the principal division map on fibers. -/
@[simp, grind =]
theorem division_equivAt (Φ : Equiv G P Q) (b : B) (p₁ p₂ : P b) :
    division G (Φ.equivAt b p₁) (Φ.equivAt b p₂) = division G p₁ p₂ :=
  division_map_eq Φ.equivAt_op_smul b p₁ p₂

variable (G) in
/-- Construct a bundled principal `G`-bundle isomorphism `Equiv G P Q` from any continuous
fiberwise right `G`-equivariant map `ϕ : ∀ b, P b → Q b`, upgrading bijectivity and inverse
continuity automatically via `equivOfEquivariant` and `continuous_symm_of_equivariant`. -/
noncomputable def ofEquivariant [IsTopologicalGroup G] (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (hcont : Continuous fun x : TotalSpace G P ↦ (⟨x.proj, ϕ x.proj x.2⟩ : TotalSpace G Q)) :
    Equiv G P Q where
  equivAt := equivOfEquivariant G ϕ hϕ
  continuous_toFun := hcont
  continuous_invFun := continuous_symm_of_equivariant ϕ hϕ hcont
  equivAt_op_smul' := hϕ

/-- Definitional unfolding of `Equiv.ofEquivariant`. -/
theorem ofEquivariant_def [IsTopologicalGroup G] (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (hcont : Continuous fun x : TotalSpace G P ↦ (⟨x.proj, ϕ x.proj x.2⟩ : TotalSpace G Q)) :
    (ofEquivariant G ϕ hϕ hcont).equivAt = equivOfEquivariant G ϕ hϕ :=
  (rfl)

/-- Forward fiberwise evaluation of `Equiv.ofEquivariant`. -/
@[simp, grind =]
theorem equivAt_ofEquivariant [IsTopologicalGroup G] (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (hcont : Continuous fun x : TotalSpace G P ↦ (⟨x.proj, ϕ x.proj x.2⟩ : TotalSpace G Q))
    (b : B) (p : P b) :
    (ofEquivariant G ϕ hϕ hcont).equivAt b p = ϕ b p :=
  (rfl)

/-- Explicit inverse evaluation of `Equiv.ofEquivariant` at any reference point `p : P b`. -/
theorem equivAt_ofEquivariant_symm [IsTopologicalGroup G] (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (hcont : Continuous fun x : TotalSpace G P ↦ (⟨x.proj, ϕ x.proj x.2⟩ : TotalSpace G Q))
    (b : B) (p : P b) (q : Q b) :
    ((ofEquivariant G ϕ hϕ hcont).equivAt b).symm q = op (division G (ϕ b p) q) • p :=
  equivOfEquivariant_symm_apply ϕ hϕ b p q

end PrincipalAPI

section Pullback

variable {B B' G : Type*} [TopologicalSpace B] [TopologicalSpace B']
  [Group G] [TopologicalSpace G]
  {P Q R : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [TopologicalSpace (TotalSpace G Q)]
  [TopologicalSpace (TotalSpace G R)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [∀ b, MulAction Gᵐᵒᵖ (R b)]

/-- Pull back a principal `G`-bundle isomorphism `Φ : Equiv G P Q` along a continuous base map
`f : C(B', B)` to obtain `Equiv G ((⇑f) *ᵖ P) ((⇑f) *ᵖ Q)`. -/
def pullback (Φ : Equiv G P Q) (f : C(B', B)) : Equiv G ((⇑f) *ᵖ P) ((⇑f) *ᵖ Q) where
  equivAt b' := Φ.equivAt (f b')
  continuous_toFun :=
    Bundle.Pullback.continuous_iff.mpr
      ⟨_root_.Pullback.continuous_proj G P f,
        Φ.continuous_toFun.comp (_root_.Pullback.continuous_lift G P f)⟩
  continuous_invFun :=
    Bundle.Pullback.continuous_iff.mpr
      ⟨_root_.Pullback.continuous_proj G Q f,
        Φ.continuous_invFun.comp (_root_.Pullback.continuous_lift G Q f)⟩
  equivAt_op_smul' b' p g := Φ.equivAt_op_smul (f b') p g

/-- Definitional unfolding of `Equiv.pullback`. -/
theorem pullback_def (Φ : Equiv G P Q) (f : C(B', B)) :
    Φ.pullback f =
      { equivAt := fun b' ↦ Φ.equivAt (f b')
        continuous_toFun := Bundle.Pullback.continuous_iff.mpr
          ⟨_root_.Pullback.continuous_proj G P f,
            Φ.continuous_toFun.comp (_root_.Pullback.continuous_lift G P f)⟩
        continuous_invFun := Bundle.Pullback.continuous_iff.mpr
          ⟨_root_.Pullback.continuous_proj G Q f,
            Φ.continuous_invFun.comp (_root_.Pullback.continuous_lift G Q f)⟩
        equivAt_op_smul' := fun b' p g ↦ Φ.equivAt_op_smul (f b') p g } :=
  (rfl)

/-- Fiberwise evaluation of `Equiv.pullback`. -/
@[simp, grind =]
theorem equivAt_pullback (Φ : Equiv G P Q) (f : C(B', B)) (b' : B') (p : ((⇑f) *ᵖ P) b') :
    (Φ.pullback f).equivAt b' p = Φ.equivAt (f b') p :=
  (rfl)

/-- Pulling back the identity isomorphism yields the identity isomorphism. -/
@[simp]
theorem pullback_refl (f : C(B', B)) :
    (refl G P).pullback f = refl G ((⇑f) *ᵖ P) := by
  ext b' p
  rfl

/-- Pullback commutes with inversion `Equiv.symm`. -/
@[simp]
theorem pullback_symm (Φ : Equiv G P Q) (f : C(B', B)) :
    (Φ.pullback f).symm = Φ.symm.pullback f := by
  ext b' q
  rfl

/-- Pullback preserves composition `Equiv.trans`. -/
@[simp]
theorem pullback_trans (Φ : Equiv G P Q) (Ψ : Equiv G Q R) (f : C(B', B)) :
    (Φ.trans Ψ).pullback f = (Φ.pullback f).trans (Ψ.pullback f) := by
  ext b' p
  rfl

end Pullback

end Equiv

end BundledEquiv

/-! ### Global trivializations and four-way triviality characterization -/

section GlobalTrivializationEquiv

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]

/-- Canonical equivalence between global equivariant trivializations `GlobalTrivialization G P` and
principal `G`-bundle isomorphisms `Equiv G P (Bundle.Trivial B G)` onto the product bundle. -/
noncomputable def globalTrivializationEquiv :
    GlobalTrivialization G P ≃ Equiv G P (Bundle.Trivial B G) where
  toFun τ :=
    { equivAt := τ.equivAt
      continuous_toFun :=
        (Bundle.Trivial.homeomorphProd B G).symm.continuous.comp τ.continuous_toFun
      continuous_invFun :=
        τ.continuous_invFun.comp (Bundle.Trivial.homeomorphProd B G).continuous
      equivAt_op_smul' := fun b p g ↦ by
        rw [τ.equivAt_op_smul, op_smul_eq_mul] }
  invFun Φ :=
    GlobalTrivialization.ofEquiv Φ.equivAt
      ((Bundle.Trivial.homeomorphProd B G).continuous.comp Φ.continuous_toFun)
      (Φ.continuous_invFun.comp (Bundle.Trivial.homeomorphProd B G).symm.continuous)
      fun b p g ↦ by simpa only [op_smul_eq_mul] using Φ.equivAt_op_smul b p g
  left_inv τ := by
    ext b p
    exact GlobalTrivialization.equivAt_ofEquiv _ _ _ _ b p
  right_inv Φ := by
    ext b p
    exact GlobalTrivialization.equivAt_ofEquiv _ _ _ _ b p

/-- Definitional unfolding of `globalTrivializationEquiv`. -/
theorem globalTrivializationEquiv_def :
    (globalTrivializationEquiv (B := B) (G := G) (P := P)) =
      { toFun := fun τ ↦
          { equivAt := τ.equivAt
            continuous_toFun :=
              (Bundle.Trivial.homeomorphProd B G).symm.continuous.comp τ.continuous_toFun
            continuous_invFun :=
              τ.continuous_invFun.comp (Bundle.Trivial.homeomorphProd B G).continuous
            equivAt_op_smul' := fun b p g ↦ by rw [τ.equivAt_op_smul, op_smul_eq_mul] }
        invFun := fun Φ ↦
          GlobalTrivialization.ofEquiv Φ.equivAt
            ((Bundle.Trivial.homeomorphProd B G).continuous.comp Φ.continuous_toFun)
            (Φ.continuous_invFun.comp (Bundle.Trivial.homeomorphProd B G).symm.continuous)
            fun b p g ↦ by simpa only [op_smul_eq_mul] using Φ.equivAt_op_smul b p g
        left_inv := fun τ ↦ by ext b p; exact GlobalTrivialization.equivAt_ofEquiv _ _ _ _ b p
        right_inv := fun Φ ↦ by ext b p; exact GlobalTrivialization.equivAt_ofEquiv _ _ _ _ b p } :=
  (rfl)

/-- Forward fiberwise evaluation of `globalTrivializationEquiv`. -/
@[simp, grind =]
theorem equivAt_globalTrivializationEquiv (τ : GlobalTrivialization G P) (b : B) (p : P b) :
    (globalTrivializationEquiv τ).equivAt b p = τ.equivAt b p :=
  (rfl)

/-- Inverse fiberwise evaluation of `globalTrivializationEquiv`. -/
@[simp, grind =]
theorem equivAt_globalTrivializationEquiv_symm
    (Φ : Equiv G P (Bundle.Trivial B G)) (b : B) (p : P b) :
    (globalTrivializationEquiv.symm Φ).equivAt b p = Φ.equivAt b p :=
  GlobalTrivialization.equivAt_ofEquiv _ _ _ _ b p

/-- A bundle `P` admits a `GlobalTrivialization G P` if and only if it is isomorphic via
`Equiv G P (Bundle.Trivial B G)` to the trivial principal bundle. -/
theorem nonempty_globalTrivialization_iff_nonempty_equiv_trivial :
    Nonempty (GlobalTrivialization G P) ↔ Nonempty (Equiv G P (Bundle.Trivial B G)) :=
  globalTrivializationEquiv.nonempty_congr

end GlobalTrivializationEquiv

/-- Helper converting a point `z : TotalSpace G P` satisfying `z.proj = b` into `⟨b, p⟩`. -/
private theorem totalSpace_mk_cast_snd {B G : Type*} {P : B → Type*} {b : B}
    (z : TotalSpace G P) (hz : z.proj = b) :
    (⟨b, hz ▸ z.2⟩ : TotalSpace G P) = z := by
  rcases z with ⟨b', p'⟩
  dsimp only at hz ⊢
  cases hz
  rfl

section TrivialityTFAE

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-- A principal `G`-bundle over `B` (with `G` a topological group) admits a continuous global
section if and only if it admits a global `G`-equivariant bundle trivialization. -/
theorem exists_continuous_section_iff_nonempty_globalTrivialization :
    (∃ σ : ∀ b, P b, Continuous fun b ↦ (⟨b, σ b⟩ : TotalSpace G P)) ↔
      Nonempty (GlobalTrivialization G P) :=
  ⟨fun ⟨σ, hσ⟩ ↦ ⟨GlobalTrivialization.ofSection σ hσ⟩,
    fun ⟨τ⟩ ↦ ⟨τ.sectionValue, τ.continuous_sectionValue⟩⟩

/-- A principal `G`-bundle over `B` (with `G` a topological group) admits a continuous global
section if and only if it is isomorphic as a principal `G`-bundle to `Bundle.Trivial B G`. -/
theorem exists_continuous_section_iff_nonempty_equiv_trivial :
    (∃ σ : ∀ b, P b, Continuous fun b ↦ (⟨b, σ b⟩ : TotalSpace G P)) ↔
      Nonempty (Equiv G P (Bundle.Trivial B G)) :=
  exists_continuous_section_iff_nonempty_globalTrivialization.trans
    nonempty_globalTrivialization_iff_nonempty_equiv_trivial

/-- A principal `G`-bundle `P` (with `G` a topological group) is isomorphic as a principal
`G`-bundle to `Bundle.Trivial B G` if and only if its projection `π G P` is topologically
homeomorphic over `B` to `B × G → B` (even without assuming `G`-equivariance on the homeomorphism).
-/
theorem nonempty_equiv_trivial_iff_isHomeomorphicTrivialFiberBundle :
    Nonempty (Equiv G P (Bundle.Trivial B G)) ↔ IsHomeomorphicTrivialFiberBundle G (π G P) := by
  refine ⟨fun ⟨Φ⟩ ↦ ?_, fun ⟨h, hh⟩ ↦ ?_⟩
  · refine ⟨Φ.toHomeomorph.trans (Bundle.Trivial.homeomorphProd B G), fun x ↦ ?_⟩
    simp
  · refine exists_continuous_section_iff_nonempty_equiv_trivial.mp ?_
    have hproj : ∀ b : B, (h.symm (b, 1)).proj = b := fun b ↦ by
      have hb := hh (h.symm (b, 1))
      rw [Homeomorph.apply_symm_apply] at hb
      exact hb.symm
    refine ⟨fun b ↦ hproj b ▸ (h.symm (b, 1)).2, ?_⟩
    have heq : (fun b : B ↦ (⟨b, hproj b ▸ (h.symm (b, 1)).2⟩ : TotalSpace G P)) =
        fun b : B ↦ h.symm (b, 1) :=
      funext fun b ↦ totalSpace_mk_cast_snd (h.symm (b, 1)) (hproj b)
    rw [heq]
    exact h.symm.continuous.comp (continuous_id.prodMk continuous_const)

/-- A principal `G`-bundle `P` (with `G` a topological group) admits a continuous global section if
and only if `π G P` is homeomorphic over `B` to the trivial product projection `B × G → B`. -/
theorem exists_continuous_section_iff_isHomeomorphicTrivialFiberBundle :
    (∃ σ : ∀ b, P b, Continuous fun b ↦ (⟨b, σ b⟩ : TotalSpace G P)) ↔
      IsHomeomorphicTrivialFiberBundle G (π G P) :=
  exists_continuous_section_iff_nonempty_equiv_trivial.trans
    nonempty_equiv_trivial_iff_isHomeomorphicTrivialFiberBundle

/-- A principal `G`-bundle `P` (with `G` a topological group) admits a global `G`-equivariant
trivialization if and only if `π G P` is homeomorphic over `B` to `B × G → B`. -/
theorem nonempty_globalTrivialization_iff_isHomeomorphicTrivialFiberBundle :
    Nonempty (GlobalTrivialization G P) ↔ IsHomeomorphicTrivialFiberBundle G (π G P) :=
  nonempty_globalTrivialization_iff_nonempty_equiv_trivial.trans
    nonempty_equiv_trivial_iff_isHomeomorphicTrivialFiberBundle

/-- Four-way equivalence for global triviality of a principal `G`-bundle `P` when `G` is a
topological group:
1. `P` admits a continuous global section `σ : ∀ b, P b`;
2. `P` admits a global `G`-equivariant trivialization `GlobalTrivialization G P`;
3. `P` is isomorphic as a principal `G`-bundle over `B` to `Bundle.Trivial B G`;
4. `π G P : TotalSpace G P → B` is homeomorphic over `B` to `Prod.fst : B × G → B` without assuming
   `G`-equivariance. -/
theorem principal_triviality_tfae :
    List.TFAE
      [∃ σ : ∀ b, P b, Continuous fun b ↦ (⟨b, σ b⟩ : TotalSpace G P),
       Nonempty (GlobalTrivialization G P),
       Nonempty (Equiv G P (Bundle.Trivial B G)),
       IsHomeomorphicTrivialFiberBundle G (π G P)] := by
  tfae_have 1 ↔ 2 := exists_continuous_section_iff_nonempty_globalTrivialization (G := G) (P := P)
  tfae_have 2 ↔ 3 := nonempty_globalTrivialization_iff_nonempty_equiv_trivial (G := G) (P := P)
  tfae_have 3 ↔ 4 := nonempty_equiv_trivial_iff_isHomeomorphicTrivialFiberBundle (G := G) (P := P)
  tfae_finish

end TrivialityTFAE

end TauCeti.PrincipalBundle
