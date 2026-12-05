module

public import PaperLib.AlgebraicTopology.ClassifyingSpace.HomotopyQuotient
public import PaperLib.AlgebraicTopology.ClassifyingSpace.InnerConjugation
public import PaperLib.Topology.Circle.Bruschlinsky

import TauCeti.Topology.PathComponent

/-!
# Equivariant Fixed-Point Bisets, Borel Realization, and Orbit-Invariant Separation

For groups $V$ and $G$ and a topological $G$-space $X$, the **Borel fixed-point pair set**
$\mathcal{Y}(V, G, X) := \coprod_{\alpha : V \to^* G} \pi_0(X^{\mathrm{im}(\alpha)})$ carries a
left $G$-action by conjugation $g \cdot (\alpha, [x]) = (\mathrm{conj}_g \circ \alpha, [g \cdot x])$
commuting with contravariant precomposition along homomorphisms $\varphi : W \to^* V$ (in
particular, the right $\mathrm{Aut}(V)$-action). Each pair $(\alpha, [x])$ realizes geometrically
as the free homotopy class of $f_{\alpha, x} : BV \to X_{hG}$, $[e]_V \mapsto [E\alpha(e), x]_G$,
which is invariant under $G$-conjugation and descends to
$G \backslash \mathcal{Y}(V, G, X) \to [BV, X_{hG}]$.

## Main declarations

- `TauCeti.fixedPointsRangeConjHomeomorph`, `TauCeti.fixedPointsRangePrecompMap`,
  `TauCeti.BorelFixedPair`, `TauCeti.BorelFixedPair.ofPoint`, `TauCeti.BorelFixedPair.precomp`,
  `TauCeti.BorelFixedPair.precompHom`, `TauCeti.BorelFixedPair.precompEquiv`,
  `TauCeti.BorelFixedPairOrbit`, `TauCeti.BorelFixedPairOrbit.precomp`
- `TauCeti.borelFixedPointMap`, `TauCeti.borelFixedPointMapPathHomotopy`,
  `TauCeti.borelFixedPointMap_homotopic_of_joined`, `TauCeti.borelRealization`,
  `TauCeti.compRight_homotopyQuotientProj_borelRealization`,
  `TauCeti.borelRealization_precomp`, `TauCeti.borelFixedPointMapConjEvenShiftHomotopy`,
  `TauCeti.borelFixedPointMap_conj_homotopic`, `TauCeti.borelRealization_smul`,
  `TauCeti.borelRealizationOrbit`, `TauCeti.compRight_homotopyQuotientProj_borelRealizationOrbit`,
  `TauCeti.borelRealizationOrbit_precomp`
- `TauCeti.hkrFixSpace`, `TauCeti.hkrFixSpaceProj`, `TauCeti.isQuotientMap_hkrFixSpaceProj`,
  `TauCeti.hkrFixSpaceProj_surjective`, `TauCeti.hkrFixSpaceProj_smul`,
  `TauCeti.hkrFixSpaceZerothHomotopyEquiv`
- `MulAction.invariantFunSubalgebra`, `MulAction.orbitFunAlgEquivInvariantFun`,
  `MulAction.orbitEvalLinearMap`, `MulAction.orbitEvalLinearMap_injective`,
  `MulAction.invariantFunEvalLinearMap`, `MulAction.invariantFunEvalLinearMap_injective`
- `TauCeti.instContractibleSpaceClassifyingSpaceOfSubsingleton`,
  `MonoidHom.one_classifyingSpaceMap_homotopic_const`, `TauCeti.zmod2SwapAction`,
  `TauCeti.zmod2TrivialAction`, `TauCeti.borelFixedPair_zmod2Swap_witness`,
  `TauCeti.borelRealizationOrbit_zmod2Trivial_witness`,
  `MulAction.not_injective_orbitEvalLinearMap_empty`
-/

@[expose] public section

open Topology
open scoped ContinuousMap unitInterval

namespace TauCeti

/-! ### Fixed-point subspaces, Borel fixed-point pairs, and orbit quotients -/
section FixedPointsHelpers
variable {U W V G X : Type*} [Group U] [Group W] [Group V] [Group G] [MulAction G X]
/-- A point `x : X` is fixed by `α.range` iff `α v • x = x` for every `v : V`. -/
theorem mem_fixedPoints_range_iff {α : V →* G} {x : X} :
    x ∈ MulAction.fixedPoints α.range X ↔ ∀ v : V, α v • x = x :=
  ⟨fun hx v ↦ hx ⟨α v, ⟨v, rfl⟩⟩, fun hx ⟨_, ⟨v, rfl⟩⟩ ↦ hx v⟩

/-- Conjugating `α : V →* G` by `g : G` carries any `α.range`-fixed point `x` to a
`((MulAut.conj g).toMonoidHom.comp α).range`-fixed point `g • x`. -/
theorem smul_mem_fixedPoints_range_conj (g : G) {α : V →* G} {x : X}
    (hx : x ∈ MulAction.fixedPoints α.range X) :
    g • x ∈ MulAction.fixedPoints ((MulAut.conj g).toMonoidHom.comp α).range X := by
  rw [mem_fixedPoints_range_iff] at hx ⊢
  intro v; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [mul_smul, mul_smul, inv_smul_smul, hx v]

/-- Translating back by `g⁻¹` maps `((MulAut.conj g).toMonoidHom.comp α).range`-fixed points into
`α.range`-fixed points. -/
theorem inv_smul_mem_fixedPoints_range_of_conj (g : G) {α : V →* G} {y : X}
    (hy : y ∈ MulAction.fixedPoints ((MulAut.conj g).toMonoidHom.comp α).range X) :
    g⁻¹ • y ∈ MulAction.fixedPoints α.range X := by
  rw [mem_fixedPoints_range_iff] at hy ⊢
  intro v; have hv := hy v
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hv
  calc α v • (g⁻¹ • y) = g⁻¹ • ((g * α v * g⁻¹) • y) := by simp [mul_smul]
    _ = g⁻¹ • y := congrArg (g⁻¹ • ·) hv

/-- Precomposing `α : V →* G` with `φ : W →* V` preserves fixed points:
`X^{\mathrm{im}(\alpha)} ⊆ X^{\mathrm{im}(\alpha \circ \varphi)}`. -/
theorem mem_fixedPoints_range_comp {α : V →* G} (φ : W →* V) {x : X}
    (hx : x ∈ MulAction.fixedPoints α.range X) :
    x ∈ MulAction.fixedPoints (α.comp φ).range X :=
  mem_fixedPoints_range_iff.mpr fun w ↦ mem_fixedPoints_range_iff.mp hx (φ w)

private theorem fixedPoints_heq {α β : V →* G} (hαβ : α = β)
    {x : MulAction.fixedPoints α.range X} {y : MulAction.fixedPoints β.range X}
    (hxy : (x : X) = y) : HEq x y := by subst hαβ; exact heq_of_eq (Subtype.ext hxy)

private theorem coe_eqRec_fixedPoints {α β : V →* G} (h : α = β)
    (x : MulAction.fixedPoints α.range X) :
    ((h ▸ x : MulAction.fixedPoints β.range X) : X) = x.1 := by subst h; rfl
variable [TopologicalSpace X]
/-- For `[ContinuousConstSMul G X]`, left translation by `g : G` restricts to a homeomorphism
`X^{\mathrm{im}(\alpha)} ≃ₜ X^{\mathrm{im}(\mathrm{conj}_g \circ \alpha)}`. -/
def fixedPointsRangeConjHomeomorph [ContinuousConstSMul G X] (g : G) (α : V →* G) :
    MulAction.fixedPoints α.range X ≃ₜ
      MulAction.fixedPoints ((MulAut.conj g).toMonoidHom.comp α).range X where
  toFun x := ⟨g • x.1, smul_mem_fixedPoints_range_conj g x.2⟩
  invFun y := ⟨g⁻¹ • y.1, inv_smul_mem_fixedPoints_range_of_conj g y.2⟩
  left_inv x := Subtype.ext (inv_smul_smul g x.1)
  right_inv y := Subtype.ext (smul_inv_smul g y.1)
  continuous_toFun := ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_const_smul g⁻¹).comp continuous_subtype_val).subtype_mk _

theorem fixedPointsRangeConjHomeomorph_def [ContinuousConstSMul G X] (g : G) (α : V →* G)
    (x : MulAction.fixedPoints α.range X) :
    (fixedPointsRangeConjHomeomorph g α x : X) = g • x.1 := rfl

@[grind =] theorem fixedPointsRangeConjHomeomorph_apply_coe [ContinuousConstSMul G X]
    (g : G) (α : V →* G) (x : MulAction.fixedPoints α.range X) :
    (fixedPointsRangeConjHomeomorph g α x : X) = g • x.1 := rfl

@[grind =] theorem fixedPointsRangeConjHomeomorph_symm_apply_coe [ContinuousConstSMul G X]
    (g : G) (α : V →* G) (y : MulAction.fixedPoints ((MulAut.conj g).toMonoidHom.comp α).range X) :
    ((fixedPointsRangeConjHomeomorph g α).symm y : X) = g⁻¹ • y.1 := rfl

/-- Continuous inclusion `X^{\mathrm{im}(\alpha)} → X^{\mathrm{im}(\alpha \circ \varphi)}`
induced by precomposition with `φ : W →* V`. -/
def fixedPointsRangePrecompMap (α : V →* G) (φ : W →* V) :
    C(MulAction.fixedPoints α.range X, MulAction.fixedPoints (α.comp φ).range X) :=
  ⟨fun x ↦ ⟨x.1, mem_fixedPoints_range_comp φ x.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem fixedPointsRangePrecompMap_def (α : V →* G) (φ : W →* V)
    (x : MulAction.fixedPoints α.range X) : (fixedPointsRangePrecompMap α φ x : X) = x.1 := rfl

@[simp, grind =] theorem fixedPointsRangePrecompMap_apply_coe (α : V →* G) (φ : W →* V)
    (x : MulAction.fixedPoints α.range X) : (fixedPointsRangePrecompMap α φ x : X) = x.1 := rfl
end FixedPointsHelpers

/-- A **Borel fixed-point pair** for groups `V` and `G` acting on a topological space `X` consists
of a group homomorphism `α : V →* G` together with a path component of `X^{\mathrm{im}(\alpha)}`. -/
structure BorelFixedPair (V G X : Type*) [Group V] [Group G] [TopologicalSpace X]
    [MulAction G X] where
  /-- The group homomorphism `α : V →* G`. -/
  hom : V →* G
  /-- The chosen path component in `MulAction.fixedPoints hom.range X`. -/
  comp : ZerothHomotopy (MulAction.fixedPoints hom.range X)

namespace BorelFixedPair
section Basic
variable {U W V G X : Type*} [Group U] [Group W] [Group V] [Group G] [TopologicalSpace X]
  [MulAction G X]
/-- Extensionality for `TauCeti.BorelFixedPair` by equality of homomorphisms and heterogeneous
equality of path components. -/
@[ext] theorem ext {p q : BorelFixedPair V G X} (hhom : p.hom = q.hom) (hcomp : HEq p.comp q.comp) :
    p = q := by cases p; cases q; cases hhom; cases hcomp; rfl

/-- Constructor building a `BorelFixedPair V G X` from `α : V →* G` and
`x : MulAction.fixedPoints α.range X`. -/
def ofPoint (α : V →* G) (x : MulAction.fixedPoints α.range X) : BorelFixedPair V G X :=
  ⟨α, ZerothHomotopy.mk x⟩

theorem ofPoint_def (α : V →* G) (x : MulAction.fixedPoints α.range X) :
    ofPoint α x = ⟨α, ZerothHomotopy.mk x⟩ := rfl

@[simp, grind =] theorem ofPoint_hom (α : V →* G) (x : MulAction.fixedPoints α.range X) :
    (ofPoint α x).hom = α := rfl

@[simp, grind =] theorem ofPoint_comp (α : V →* G) (x : MulAction.fixedPoints α.range X) :
    (ofPoint α x).comp = ZerothHomotopy.mk x := rfl

/-- Two pairs `ofPoint α x` and `ofPoint α y` agree iff `x` and `y` are joined by a path in
`MulAction.fixedPoints α.range X`. -/
@[simp, grind =] theorem ofPoint_eq_iff {α : V →* G} {x y : MulAction.fixedPoints α.range X} :
    ofPoint α x = ofPoint α y ↔ Joined x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (BorelFixedPair.mk α) (ZerothHomotopy.sound h.somePath)⟩
  have hcomp : HEq (ofPoint α x).comp (ofPoint α y).comp := by rw [h]
  exact Quotient.exact (eq_of_heq hcomp)

/-- Induction principle reducing any `p : BorelFixedPair V G X` to `ofPoint α x`. -/
@[elab_as_elim, induction_eliminator]
protected theorem ind {motive : BorelFixedPair V G X → Prop}
    (h : ∀ (α : V →* G) (x : MulAction.fixedPoints α.range X), motive (ofPoint α x))
    (p : BorelFixedPair V G X) : motive p := by
  rcases p with ⟨α, c⟩; induction c with | mk x => exact h α x

variable (V G X) in
/-- Equivalence identifying `BorelFixedPair V G X` with
`Σ α : V →* G, ZerothHomotopy (MulAction.fixedPoints α.range X)`. -/
def toSigmaEquiv :
    BorelFixedPair V G X ≃ Σ α : V →* G, ZerothHomotopy (MulAction.fixedPoints α.range X) where
  toFun p := ⟨p.hom, p.comp⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coproduct topology on `TauCeti.BorelFixedPair V G X` induced from `ZerothHomotopy`. -/
instance instTopologicalSpace : TopologicalSpace (BorelFixedPair V G X) :=
  TopologicalSpace.induced (toSigmaEquiv V G X) inferInstance

private theorem zerothHomotopy_mk_heq {α β : V →* G} (hαβ : α = β)
    {x : MulAction.fixedPoints α.range X} {y : MulAction.fixedPoints β.range X}
    (hxy : (x : X) = y) : HEq (ZerothHomotopy.mk x) (ZerothHomotopy.mk y) := by
  subst hαβ; have : x = y := Subtype.ext hxy; subst this; exact HEq.rfl

/-- Left `G`-conjugation action on `TauCeti.BorelFixedPair V G X` sending `⟨α, [x]⟩` to
`⟨conj g ∘ α, [g • x]⟩`. -/
instance instMulAction [ContinuousConstSMul G X] : MulAction G (BorelFixedPair V G X) where
  smul g p :=
    ⟨(MulAut.conj g).toMonoidHom.comp p.hom,
      ZerothHomotopy.lift
        (fun x ↦ ZerothHomotopy.mk (fixedPointsRangeConjHomeomorph g p.hom x))
        (fun _ _ γ ↦ ZerothHomotopy.sound
          (γ.map (fixedPointsRangeConjHomeomorph g p.hom).continuous))
        p.comp⟩
  one_smul p := by
    induction p with | h α x =>
      have hhom : (MulAut.conj (1 : G)).toMonoidHom.comp α = α := by ext v; simp
      exact BorelFixedPair.ext hhom (zerothHomotopy_mk_heq hhom (one_smul G x.1))
  mul_smul g₁ g₂ p := by
    induction p with | h α x =>
      have hhom : (MulAut.conj (g₁ * g₂)).toMonoidHom.comp α =
          (MulAut.conj g₁).toMonoidHom.comp ((MulAut.conj g₂).toMonoidHom.comp α) := by
        ext v; simp [MulAut.conj_apply, mul_assoc]
      exact BorelFixedPair.ext hhom (zerothHomotopy_mk_heq hhom (mul_smul g₁ g₂ x.1))

@[simp, grind =] theorem smul_hom [ContinuousConstSMul G X] (g : G) (p : BorelFixedPair V G X) :
    (g • p).hom = (MulAut.conj g).toMonoidHom.comp p.hom := rfl

@[simp, grind =] theorem smul_ofPoint [ContinuousConstSMul G X] (g : G) (α : V →* G)
    (x : MulAction.fixedPoints α.range X) :
    g • ofPoint α x =
      ofPoint ((MulAut.conj g).toMonoidHom.comp α) (fixedPointsRangeConjHomeomorph g α x) := rfl

/-- Contravariant precomposition `BorelFixedPair V G X → BorelFixedPair W G X` along `φ : W →* V`,
sending `⟨α, [x]⟩` to `⟨α ∘ φ, [x]⟩`. -/
def precomp (φ : W →* V) (p : BorelFixedPair V G X) : BorelFixedPair W G X :=
  ⟨p.hom.comp φ,
    ZerothHomotopy.lift
      (fun x ↦ ZerothHomotopy.mk (fixedPointsRangePrecompMap p.hom φ x))
      (fun _ _ γ ↦ ZerothHomotopy.sound (γ.map (fixedPointsRangePrecompMap p.hom φ).continuous))
      p.comp⟩

theorem precomp_def (φ : W →* V) (α : V →* G) (x : MulAction.fixedPoints α.range X) :
    (ofPoint α x).precomp φ = ofPoint (α.comp φ) (fixedPointsRangePrecompMap α φ x) := rfl

@[simp, grind =] theorem precomp_hom (φ : W →* V) (p : BorelFixedPair V G X) :
    (p.precomp φ).hom = p.hom.comp φ := rfl

@[simp, grind =] theorem precomp_ofPoint (φ : W →* V) (α : V →* G)
    (x : MulAction.fixedPoints α.range X) :
    (ofPoint α x).precomp φ = ofPoint (α.comp φ) (fixedPointsRangePrecompMap α φ x) := rfl

@[simp, grind =] theorem precomp_id (p : BorelFixedPair V G X) :
    p.precomp (MonoidHom.id V) = p := by
  induction p with | h α x =>
    have hhom : α.comp (MonoidHom.id V) = α := MonoidHom.comp_id α
    exact BorelFixedPair.ext hhom (zerothHomotopy_mk_heq hhom rfl)

@[simp, grind =] theorem precomp_comp (φ : W →* V) (ψ : U →* W) (p : BorelFixedPair V G X) :
    p.precomp (φ.comp ψ) = (p.precomp φ).precomp ψ := by
  induction p with | h α x =>
    have hhom : α.comp (φ.comp ψ) = (α.comp φ).comp ψ := by ext u; rfl
    exact BorelFixedPair.ext hhom (zerothHomotopy_mk_heq hhom rfl)

/-- Contravariant precomposition along `φ : W →* V` commutes with the left `G`-action. -/
@[simp, grind =] theorem precomp_smul [ContinuousConstSMul G X] (φ : W →* V) (g : G)
    (p : BorelFixedPair V G X) : (g • p).precomp φ = g • (p.precomp φ) := by
  induction p with | h α x =>
    have hhom : ((MulAut.conj g).toMonoidHom.comp α).comp φ =
        (MulAut.conj g).toMonoidHom.comp (α.comp φ) := by ext w; rfl
    exact BorelFixedPair.ext hhom (zerothHomotopy_mk_heq hhom rfl)

/-- `G`-equivariant map `BorelFixedPair V G X →[G] BorelFixedPair W G X` induced by `φ : W →* V`. -/
def precompHom [ContinuousConstSMul G X] (φ : W →* V) :
    BorelFixedPair V G X →[G] BorelFixedPair W G X where
  toFun p := p.precomp φ
  map_smul' g p := precomp_smul φ g p

theorem precompHom_def [ContinuousConstSMul G X] (φ : W →* V) (p : BorelFixedPair V G X) :
    precompHom φ p = p.precomp φ := rfl

@[simp, grind =] theorem precompHom_apply [ContinuousConstSMul G X] (φ : W →* V)
    (p : BorelFixedPair V G X) : precompHom φ p = p.precomp φ := rfl

/-- A group isomorphism `e : W ≃* V` induces a bijection
`BorelFixedPair V G X ≃ BorelFixedPair W G X`. -/
def precompEquiv (e : W ≃* V) : BorelFixedPair V G X ≃ BorelFixedPair W G X where
  toFun p := p.precomp e.toMonoidHom
  invFun q := q.precomp e.symm.toMonoidHom
  left_inv p := by
    dsimp only; rw [← precomp_comp]
    have h : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id V := by ext v; simp
    rw [h, precomp_id]
  right_inv q := by
    dsimp only; rw [← precomp_comp]
    have h : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id W := by ext w; simp
    rw [h, precomp_id]

@[simp, grind =] theorem precompEquiv_apply (e : W ≃* V) (p : BorelFixedPair V G X) :
    precompEquiv e p = p.precomp e.toMonoidHom := rfl

@[simp, grind =] theorem precompEquiv_symm_apply (e : W ≃* V) (q : BorelFixedPair W G X) :
    (precompEquiv e).symm q = q.precomp e.symm.toMonoidHom := rfl
end Basic
end BorelFixedPair

/-- The orbit set `G \ \mathcal{Y}(V, G, X)` of Borel fixed-point pairs modulo the left
`G`-conjugation action. -/
abbrev BorelFixedPairOrbit (V G X : Type*) [Group V] [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] : Type _ :=
  MulAction.orbitRel.Quotient G (BorelFixedPair V G X)

namespace BorelFixedPairOrbit
section Basic
variable {U W V G X : Type*} [Group U] [Group W] [Group V] [Group G] [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X]
/-- Contravariant precomposition on orbit quotients induced by `φ : W →* V`. -/
def precomp (φ : W →* V) (q : BorelFixedPairOrbit V G X) : BorelFixedPairOrbit W G X :=
  Quotient.liftOn' q (fun p ↦ (Quotient.mk'' (p.precomp φ) : BorelFixedPairOrbit W G X))
    fun _ _ ⟨g, hg⟩ ↦ Quotient.sound' (s₁ := MulAction.orbitRel G _)
      ⟨g, by change g • _ = _; rw [← BorelFixedPair.precomp_smul]; exact congrArg _ hg⟩

theorem precomp_def (φ : W →* V) (p : BorelFixedPair V G X) :
    precomp φ (Quotient.mk'' p) = Quotient.mk'' (p.precomp φ) := rfl

@[simp, grind =] theorem precomp_mk (φ : W →* V) (p : BorelFixedPair V G X) :
    precomp φ (Quotient.mk'' p) = Quotient.mk'' (p.precomp φ) := rfl

@[simp, grind =] theorem precomp_id (q : BorelFixedPairOrbit V G X) :
    precomp (MonoidHom.id V) q = q :=
  Quotient.inductionOn' q fun p ↦ congrArg Quotient.mk'' (BorelFixedPair.precomp_id p)

@[simp, grind =] theorem precomp_comp (φ : W →* V) (ψ : U →* W) (q : BorelFixedPairOrbit V G X) :
    precomp (φ.comp ψ) q = precomp ψ (precomp φ q) :=
  Quotient.inductionOn' q fun p ↦ congrArg Quotient.mk'' (BorelFixedPair.precomp_comp φ ψ p)
end Basic
end BorelFixedPairOrbit

/-! ### Geometric realization into free homotopy classes `[BV, EG ×_G X]` -/
noncomputable section Realization
variable {W V G X : Type*} [Group W] [Group V] [Group G] [TopologicalSpace X] [MulAction G X]
/-- For `α : V →* G` and `x : MulAction.fixedPoints α.range X`, the continuous map
`BV → EG ×_G X` sending `[e]_V` to `[Eα(e), x]_G`. -/
def borelFixedPointMap (α : V →* G) (x : MulAction.fixedPoints α.range X) :
    C(classifyingSpace V, homotopyQuotient G X) :=
  classifyingSpaceLift
    ⟨fun e ↦ homotopyQuotientMk G (α.universalGSpaceMap e) x.1,
      continuous_homotopyQuotientMk α.universalGSpaceMap.continuous continuous_const⟩
    fun v e ↦ by
      change homotopyQuotientMk G (α.universalGSpaceMap (v • e)) x.1 =
        homotopyQuotientMk G (α.universalGSpaceMap e) x.1
      rw [α.universalGSpaceMap_smul, homotopyQuotientMk_smul_left, ← map_inv,
        mem_fixedPoints_range_iff.mp x.2 v⁻¹]

theorem borelFixedPointMap_def (α : V →* G) (x : MulAction.fixedPoints α.range X)
    (e : universalGSpace V) :
    borelFixedPointMap α x (classifyingSpaceProj V e) =
      homotopyQuotientMk G (α.universalGSpaceMap e) x.1 := classifyingSpaceLift_apply _ _ e

@[simp, grind =] theorem borelFixedPointMap_proj (α : V →* G)
    (x : MulAction.fixedPoints α.range X) (e : universalGSpace V) :
    borelFixedPointMap α x (classifyingSpaceProj V e) =
      homotopyQuotientMk G (α.universalGSpaceMap e) x.1 := classifyingSpaceLift_apply _ _ e

@[simp, grind =] theorem borelFixedPointMap_basepoint (α : V →* G)
    (x : MulAction.fixedPoints α.range X) :
    borelFixedPointMap α x (classifyingSpaceBasepoint V) = homotopyQuotientFiberIncl G X x.1 := by
  rw [← classifyingSpaceProj_universalGSpaceBasepoint, borelFixedPointMap_proj,
    MonoidHom.universalGSpaceMap_basepoint, homotopyQuotientFiberIncl_def]

@[simp, grind =] theorem homotopyQuotientProj_borelFixedPointMap (α : V →* G)
    (x : MulAction.fixedPoints α.range X) (b : classifyingSpace V) :
    homotopyQuotientProj G X (borelFixedPointMap α x b) = α.classifyingSpaceMap b := by
  obtain ⟨e, rfl⟩ := classifyingSpaceProj_surjective V b
  rw [borelFixedPointMap_proj, homotopyQuotientProj_mk, MonoidHom.classifyingSpaceMap_proj]

@[simp] theorem homotopyQuotientProj_comp_borelFixedPointMap (α : V →* G)
    (x : MulAction.fixedPoints α.range X) :
    (homotopyQuotientProj G X).comp (borelFixedPointMap α x) = α.classifyingSpaceMap :=
  ContinuousMap.ext (homotopyQuotientProj_borelFixedPointMap α x)

@[simp] theorem borelFixedPointMap_comp_classifyingSpaceMap (α : V →* G) (φ : W →* V)
    (x : MulAction.fixedPoints α.range X) :
    (borelFixedPointMap α x).comp φ.classifyingSpaceMap =
      borelFixedPointMap (α.comp φ) (fixedPointsRangePrecompMap α φ x) :=
  classifyingSpace_continuousMap_ext fun e ↦ by
    rw [ContinuousMap.comp_apply, MonoidHom.classifyingSpaceMap_proj, borelFixedPointMap_proj,
      borelFixedPointMap_proj, MonoidHom.universalGSpaceMap_comp, ContinuousMap.comp_apply,
      fixedPointsRangePrecompMap_apply_coe]

/-- A path `γ` between fixed points `x, y : MulAction.fixedPoints α.range X` induces a homotopy
from `borelFixedPointMap α x` to `borelFixedPointMap α y`. -/
def borelFixedPointMapPathHomotopy (α : V →* G) {x y : MulAction.fixedPoints α.range X}
    (γ : Path x y) : (borelFixedPointMap α x).Homotopy (borelFixedPointMap α y) :=
  let up (z : MulAction.fixedPoints α.range X) : C(universalGSpace V, homotopyQuotient G X) :=
    ⟨fun e ↦ homotopyQuotientMk G (α.universalGSpaceMap e) z.1,
      continuous_homotopyQuotientMk α.universalGSpaceMap.continuous continuous_const⟩
  let F : (up x).Homotopy (up y) :=
    { toFun := fun p ↦ homotopyQuotientMk G (α.universalGSpaceMap p.2) (γ p.1).1
      continuous_toFun := continuous_homotopyQuotientMk
        (α.universalGSpaceMap.continuous.comp continuous_snd)
        (continuous_subtype_val.comp (γ.continuous.comp continuous_fst))
      map_zero_left := fun _ ↦ by simp [up]
      map_one_left := fun _ ↦ by simp [up] }
  (isQuotientMap_classifyingSpaceProj V).liftHomotopy F
    (fun t _ e₂ hq ↦ by
      obtain ⟨v, rfl⟩ := MulAction.mem_orbit_iff.mp (classifyingSpaceProj_eq_iff.mp hq)
      change homotopyQuotientMk G (α.universalGSpaceMap (v • e₂)) (γ t).1 =
        homotopyQuotientMk G (α.universalGSpaceMap e₂) (γ t).1
      rw [α.universalGSpaceMap_smul, homotopyQuotientMk_smul_left, ← map_inv,
        mem_fixedPoints_range_iff.mp (γ t).2 v⁻¹])
    (fun e ↦ borelFixedPointMap_proj α x e) (fun e ↦ borelFixedPointMap_proj α y e)

@[simp, grind =] theorem borelFixedPointMapPathHomotopy_proj (α : V →* G)
    {x y : MulAction.fixedPoints α.range X} (γ : Path x y) (t : I) (e : universalGSpace V) :
    borelFixedPointMapPathHomotopy α γ (t, classifyingSpaceProj V e) =
      homotopyQuotientMk G (α.universalGSpaceMap e) (γ t).1 :=
  (isQuotientMap_classifyingSpaceProj V).liftHomotopy_apply _ _ _ _ t e

/-- Points in the same path component of `MulAction.fixedPoints α.range X` induce freely homotopic
Borel fixed-point maps `BV → EG ×_G X`. -/
theorem borelFixedPointMap_homotopic_of_joined (α : V →* G)
    {x y : MulAction.fixedPoints α.range X} (h : Joined x y) :
    (borelFixedPointMap α x).Homotopic (borelFixedPointMap α y) :=
  ⟨borelFixedPointMapPathHomotopy α h.somePath⟩

/-- The **Borel geometric realization map** sending `⟨α, [x]⟩` to the free homotopy class
`[borelFixedPointMap α x] ∈ [BV, EG ×_G X]`. -/
def borelRealization (p : BorelFixedPair V G X) :
    ContinuousMap.Homotopic.Quotient (classifyingSpace V) (homotopyQuotient G X) :=
  ZerothHomotopy.lift
    (fun x ↦ ContinuousMap.Homotopic.Quotient.mk (borelFixedPointMap p.hom x))
    (fun _ _ γ ↦ ContinuousMap.Homotopic.Quotient.sound
      (borelFixedPointMap_homotopic_of_joined p.hom ⟨γ⟩)) p.comp

theorem borelRealization_def (α : V →* G) (x : MulAction.fixedPoints α.range X) :
    borelRealization (BorelFixedPair.ofPoint α x) =
      ContinuousMap.Homotopic.Quotient.mk (borelFixedPointMap α x) := rfl

@[simp, grind =] theorem borelRealization_ofPoint (α : V →* G)
    (x : MulAction.fixedPoints α.range X) :
    borelRealization (BorelFixedPair.ofPoint α x) =
      ContinuousMap.Homotopic.Quotient.mk (borelFixedPointMap α x) := rfl

/-- **Projection compatibility**: composing `borelRealization p` with `homotopyQuotientProj G X`
recovers `[B(p.hom)] ∈ [BV, BG]`. -/
@[simp, grind =] theorem compRight_homotopyQuotientProj_borelRealization
    (p : BorelFixedPair V G X) :
    ContinuousMap.Homotopic.Quotient.compRight (homotopyQuotientProj G X) (borelRealization p) =
      ContinuousMap.Homotopic.Quotient.mk p.hom.classifyingSpaceMap := by
  induction p with | h α x =>
    rw [borelRealization_ofPoint, ContinuousMap.Homotopic.Quotient.compRight_mk,
      homotopyQuotientProj_comp_borelFixedPointMap, BorelFixedPair.ofPoint_hom]

/-- **Contravariant naturality in `V`**: `borelRealization (p.precomp φ)` equals the pullback of
`borelRealization p` along `φ.classifyingSpaceMap`. -/
@[simp, grind =] theorem borelRealization_precomp (φ : W →* V) (p : BorelFixedPair V G X) :
    borelRealization (p.precomp φ) =
      ContinuousMap.Homotopic.Quotient.compLeft φ.classifyingSpaceMap (borelRealization p) := by
  induction p with | h α x =>
    rw [BorelFixedPair.precomp_ofPoint, borelRealization_ofPoint, borelRealization_ofPoint,
      ContinuousMap.Homotopic.Quotient.compLeft_mk, borelFixedPointMap_comp_classifyingSpaceMap]

/-! ### Conjugation invariance via Milnor join parity shifts and descent to orbits -/
private theorem universalGSpaceEvenShift_universalGSpaceMap (α : V →* G) (e : universalGSpace V) :
    universalGSpaceEvenShift G (α.universalGSpaceMap e) =
      α.universalGSpaceMap (universalGSpaceEvenShift V e) := Subtype.ext <| by
  rw [universalGSpaceEvenShift_val, MonoidHom.universalGSpaceMap_val,
    MonoidHom.universalGSpaceMap_val, universalGSpaceEvenShift_val,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl

private theorem universalGSpaceOddShift_universalGSpaceMap (α : V →* G) (e : universalGSpace V) :
    universalGSpaceOddShift G (α.universalGSpaceMap e) =
      α.universalGSpaceMap (universalGSpaceOddShift V e) := Subtype.ext <| by
  rw [universalGSpaceOddShift_val, MonoidHom.universalGSpaceMap_val,
    MonoidHom.universalGSpaceMap_val, universalGSpaceOddShift_val,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl

private theorem universalGSpaceEvenShift_universalGSpaceRightMul (g : G) (e : universalGSpace G) :
    universalGSpaceEvenShift G (universalGSpaceRightMul g e) =
      universalGSpaceRightMul g (universalGSpaceEvenShift G e) := Subtype.ext <| by
  rw [universalGSpaceEvenShift_val, universalGSpaceRightMul_val,
    universalGSpaceRightMul_val, universalGSpaceEvenShift_val,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl

/-- Evaluating the conjugated fixed-point map on `[e]_V` replaces `Eα(e)` by
`universalGSpaceRightMul g (Eα(e))` paired with `x`. -/
theorem borelFixedPointMap_conj_proj (g : G) (α : V →* G) (x : MulAction.fixedPoints α.range X)
    (e : universalGSpace V) :
    borelFixedPointMap ((MulAut.conj g).toMonoidHom.comp α)
        ⟨g • x.1, smul_mem_fixedPoints_range_conj g x.2⟩ (classifyingSpaceProj V e) =
      homotopyQuotientMk G (universalGSpaceRightMul g (α.universalGSpaceMap e)) x.1 := by
  rw [borelFixedPointMap_proj, MonoidHom.universalGSpaceMap_comp, ContinuousMap.comp_apply,
    conj_universalGSpaceMap_apply, homotopyQuotientMk_smul_left, inv_smul_smul]

/-- Explicit homotopy from `(borelFixedPointMap (conj g ∘ α) (g • x)) ∘ bar_σ_even` to
`(borelFixedPointMap α x) ∘ bar_σ_odd` descending `universalGSpaceEvenShiftRightMulHomotopy g`. -/
def borelFixedPointMapConjEvenShiftHomotopy (g : G) (α : V →* G)
    (x : MulAction.fixedPoints α.range X) :
    ((borelFixedPointMap ((MulAut.conj g).toMonoidHom.comp α)
        ⟨g • x.1, smul_mem_fixedPoints_range_conj g x.2⟩).comp
      (classifyingSpaceEvenShift V)).Homotopy
      ((borelFixedPointMap α x).comp (classifyingSpaceOddShift V)) :=
  let up₀ : C(universalGSpace V, homotopyQuotient G X) :=
    ⟨fun e ↦ homotopyQuotientMk G
        (universalGSpaceEvenShift G (universalGSpaceRightMul g (α.universalGSpaceMap e))) x.1,
      continuous_homotopyQuotientMk ((universalGSpaceEvenShift G).continuous.comp
        ((universalGSpaceRightMul g).continuous.comp α.universalGSpaceMap.continuous))
        continuous_const⟩
  let up₁ : C(universalGSpace V, homotopyQuotient G X) :=
    ⟨fun e ↦ homotopyQuotientMk G (universalGSpaceOddShift G (α.universalGSpaceMap e)) x.1,
      continuous_homotopyQuotientMk
        ((universalGSpaceOddShift G).continuous.comp α.universalGSpaceMap.continuous)
        continuous_const⟩
  let F : up₀.Homotopy up₁ :=
    { toFun := fun p ↦ homotopyQuotientMk G
        (universalGSpaceEvenShiftRightMulHomotopy g (p.1, α.universalGSpaceMap p.2)) x.1
      continuous_toFun := continuous_homotopyQuotientMk
        ((universalGSpaceEvenShiftRightMulHomotopy g).continuous.comp
          (continuous_fst.prodMk (α.universalGSpaceMap.continuous.comp continuous_snd)))
        continuous_const
      map_zero_left := fun e ↦ congrArg (homotopyQuotientMk G · x.1)
        ((universalGSpaceEvenShiftRightMulHomotopy g).apply_zero (α.universalGSpaceMap e))
      map_one_left := fun e ↦ congrArg (homotopyQuotientMk G · x.1)
        ((universalGSpaceEvenShiftRightMulHomotopy g).apply_one (α.universalGSpaceMap e)) }
  (isQuotientMap_classifyingSpaceProj V).liftHomotopy F
    (fun t _ e₂ hq ↦ by
      obtain ⟨v, rfl⟩ := MulAction.mem_orbit_iff.mp (classifyingSpaceProj_eq_iff.mp hq)
      change homotopyQuotientMk G
          (universalGSpaceEvenShiftRightMulHomotopy g (t, α.universalGSpaceMap (v • e₂))) x.1 =
        homotopyQuotientMk G
          (universalGSpaceEvenShiftRightMulHomotopy g (t, α.universalGSpaceMap e₂)) x.1
      rw [α.universalGSpaceMap_smul, universalGSpaceEvenShiftRightMulHomotopy_smul,
        homotopyQuotientMk_smul_left, ← map_inv, mem_fixedPoints_range_iff.mp x.2 v⁻¹])
    (fun e ↦ by
      change (borelFixedPointMap _ _).comp (classifyingSpaceEvenShift V)
          (classifyingSpaceProj V e) = _
      rw [ContinuousMap.comp_apply, classifyingSpaceEvenShift_proj, borelFixedPointMap_conj_proj,
        ← universalGSpaceEvenShift_universalGSpaceMap,
        ← universalGSpaceEvenShift_universalGSpaceRightMul]; rfl)
    (fun e ↦ by
      change (borelFixedPointMap α x).comp (classifyingSpaceOddShift V)
          (classifyingSpaceProj V e) = _
      rw [ContinuousMap.comp_apply, classifyingSpaceOddShift_proj, borelFixedPointMap_proj,
        ← universalGSpaceOddShift_universalGSpaceMap]; rfl)

/-- **`G`-conjugation homotopy invariance**: for every `g : G`, `α : V →* G`, and
`x ∈ X^{\mathrm{im}(\alpha)}`, `borelFixedPointMap (conj g ∘ α) (g • x)` is freely homotopic to
`borelFixedPointMap α x`. -/
theorem borelFixedPointMap_conj_homotopic (g : G) (α : V →* G)
    (x : MulAction.fixedPoints α.range X) :
    (borelFixedPointMap ((MulAut.conj g).toMonoidHom.comp α)
      ⟨g • x.1, smul_mem_fixedPoints_range_conj g x.2⟩).Homotopic
      (borelFixedPointMap α x) := by
  let f₀ := borelFixedPointMap ((MulAut.conj g).toMonoidHom.comp α)
    ⟨g • x.1, smul_mem_fixedPoints_range_conj g x.2⟩
  let f₁ := borelFixedPointMap α x
  have hshift : (f₀.comp (classifyingSpaceEvenShift V)).Homotopic
      (f₁.comp (classifyingSpaceEvenShift V)) := by
    have hodd : (classifyingSpaceEvenShift V).Homotopic (classifyingSpaceOddShift V) := by
      simpa only [ContinuousMap.comp_id] using
        homotopic_classifyingSpaceEvenShift_comp_id_oddShift V
    exact ContinuousMap.Homotopic.trans ⟨borelFixedPointMapConjEvenShiftHomotopy g α x⟩
      ((ContinuousMap.Homotopic.refl f₁).comp hodd.symm)
  let e := classifyingSpaceEvenShiftHomotopyEquiv V
  have hright : ((classifyingSpaceEvenShift V).comp e.invFun).Homotopic
      (ContinuousMap.id (classifyingSpace V)) := by
    rw [← classifyingSpaceEvenShiftHomotopyEquiv_toFun V]; exact e.right_inv
  have h₀ : f₀.Homotopic ((f₀.comp (classifyingSpaceEvenShift V)).comp e.invFun) := by
    simpa only [ContinuousMap.comp_id, ContinuousMap.comp_assoc] using
      (ContinuousMap.Homotopic.refl f₀).comp hright.symm
  have h₁ : ((f₁.comp (classifyingSpaceEvenShift V)).comp e.invFun).Homotopic f₁ := by
    simpa only [ContinuousMap.comp_id, ContinuousMap.comp_assoc] using
      (ContinuousMap.Homotopic.refl f₁).comp hright
  exact h₀.trans ((hshift.comp (ContinuousMap.Homotopic.refl e.invFun)).trans h₁)

/-- `TauCeti.borelRealization` is invariant under the left `G`-conjugation action. -/
@[simp, grind =] theorem borelRealization_smul [ContinuousConstSMul G X] (g : G)
    (p : BorelFixedPair V G X) : borelRealization (g • p) = borelRealization p := by
  induction p with | h α x =>
    rw [BorelFixedPair.smul_ofPoint, borelRealization_ofPoint, borelRealization_ofPoint]
    exact ContinuousMap.Homotopic.Quotient.sound (borelFixedPointMap_conj_homotopic g α x)

/-- Descent of `TauCeti.borelRealization` to `BorelFixedPairOrbit V G X → [BV, EG ×_G X]`. -/
def borelRealizationOrbit [ContinuousConstSMul G X] (q : BorelFixedPairOrbit V G X) :
    ContinuousMap.Homotopic.Quotient (classifyingSpace V) (homotopyQuotient G X) :=
  Quotient.liftOn' q borelRealization fun _ _ ⟨g, hg⟩ ↦ by
    change g • _ = _ at hg; rw [← hg, borelRealization_smul]

theorem borelRealizationOrbit_def [ContinuousConstSMul G X] (p : BorelFixedPair V G X) :
    borelRealizationOrbit (Quotient.mk'' p) = borelRealization p := rfl

@[simp, grind =] theorem borelRealizationOrbit_mk [ContinuousConstSMul G X]
    (p : BorelFixedPair V G X) : borelRealizationOrbit (Quotient.mk'' p) = borelRealization p := rfl

/-- Projection compatibility of `TauCeti.borelRealizationOrbit` over `[BV, BG]`. -/
@[grind =] theorem compRight_homotopyQuotientProj_borelRealizationOrbit
    [ContinuousConstSMul G X] (p : BorelFixedPair V G X) :
    ContinuousMap.Homotopic.Quotient.compRight (homotopyQuotientProj G X)
        (borelRealizationOrbit (Quotient.mk'' p)) =
      ContinuousMap.Homotopic.Quotient.mk p.hom.classifyingSpaceMap :=
  compRight_homotopyQuotientProj_borelRealization p

/-- Contravariant naturality of `TauCeti.borelRealizationOrbit` in `V`. -/
@[simp, grind =] theorem borelRealizationOrbit_precomp [ContinuousConstSMul G X] (φ : W →* V)
    (q : BorelFixedPairOrbit V G X) :
    borelRealizationOrbit (BorelFixedPairOrbit.precomp φ q) =
      ContinuousMap.Homotopic.Quotient.compLeft φ.classifyingSpaceMap
        (borelRealizationOrbit q) :=
  Quotient.inductionOn' q fun p ↦ borelRealization_precomp φ p
end Realization

/-! ### HKR fixed-point space `Fix(V, G, X)` and its component projection -/
section HKRFixSpace
variable {V G X : Type*} [Group V] [Group G] [MulAction G X]
variable (V G X) in
/-- The **HKR fixed-point space**
`\mathrm{Fix}(V, G, X) := \coprod_{\alpha : V \to^* G} X^{\mathrm{im}(\alpha)}`. -/
def hkrFixSpace : Type _ :=
  Σ α : V →* G, MulAction.fixedPoints α.range X

variable (V G X) in
theorem hkrFixSpace_def :
    hkrFixSpace V G X = Σ α : V →* G, MulAction.fixedPoints α.range X := rfl

/-- Disjoint-union (sigma) topology on `TauCeti.hkrFixSpace V G X`. -/
instance instTopologicalSpaceHkrFixSpace [TopologicalSpace X] :
    TopologicalSpace (hkrFixSpace V G X) :=
  inferInstanceAs (TopologicalSpace (Σ α : V →* G, MulAction.fixedPoints α.range X))

/-- Left `G`-conjugation action on `TauCeti.hkrFixSpace V G X`. -/
instance instMulActionHkrFixSpace : MulAction G (hkrFixSpace V G X) where
  smul g p :=
    ⟨(MulAut.conj g).toMonoidHom.comp p.1, ⟨g • p.2.1, smul_mem_fixedPoints_range_conj g p.2.2⟩⟩
  one_smul := fun ⟨α, x⟩ ↦ by
    have hhom : (MulAut.conj (1 : G)).toMonoidHom.comp α = α := by ext v; simp
    exact Sigma.ext hhom (fixedPoints_heq hhom (one_smul G x.1))
  mul_smul g₁ g₂ := fun ⟨α, x⟩ ↦ by
    have hhom : (MulAut.conj (g₁ * g₂)).toMonoidHom.comp α =
        (MulAut.conj g₁).toMonoidHom.comp ((MulAut.conj g₂).toMonoidHom.comp α) := by
      ext v; simp [MulAut.conj_apply, mul_assoc]
    exact Sigma.ext hhom (fixedPoints_heq hhom (mul_smul g₁ g₂ x.1))

@[simp, grind =] theorem hkrFixSpace_smul_fst (g : G) (p : hkrFixSpace V G X) :
    (g • p).1 = (MulAut.conj g).toMonoidHom.comp p.1 := rfl

@[simp, grind =] theorem hkrFixSpace_smul_snd_val (g : G) (p : hkrFixSpace V G X) :
    ((g • p).2 : X) = g • p.2.1 := rfl

/-- When `[ContinuousConstSMul G X]`, left translation by `g : G` on `hkrFixSpace V G X` is
continuous. -/
instance instContinuousConstSMulHkrFixSpace [TopologicalSpace X] [ContinuousConstSMul G X] :
    ContinuousConstSMul G (hkrFixSpace V G X) where
  continuous_const_smul g :=
    continuous_sigma_iff.mpr fun α ↦ by
      have hc : Continuous (fun a : MulAction.fixedPoints α.range X ↦
          (⟨(MulAut.conj g).toMonoidHom.comp α, fixedPointsRangeConjHomeomorph g α a⟩ :
            Σ β : V →* G, MulAction.fixedPoints β.range X)) :=
        continuous_sigmaMk.comp (fixedPointsRangeConjHomeomorph g α).continuous
      exact hc
variable [TopologicalSpace X]
/-- Canonical continuous projection `hkrFixSpace V G X → BorelFixedPair V G X`. -/
def hkrFixSpaceProj : C(hkrFixSpace V G X, BorelFixedPair V G X) where
  toFun p := BorelFixedPair.ofPoint p.1 p.2
  continuous_toFun :=
    continuous_induced_rng.mpr <|
      continuous_sigma fun _ ↦ continuous_sigmaMk.comp ZerothHomotopy.isQuotientMap_mk.continuous

theorem hkrFixSpaceProj_def (p : hkrFixSpace V G X) :
    hkrFixSpaceProj p = BorelFixedPair.ofPoint p.1 p.2 := rfl

@[simp, grind =] theorem hkrFixSpaceProj_apply (α : V →* G) (x : MulAction.fixedPoints α.range X) :
    hkrFixSpaceProj (⟨α, x⟩ : hkrFixSpace V G X) = BorelFixedPair.ofPoint α x := rfl

/-- `TauCeti.hkrFixSpaceProj` is surjective. -/
theorem hkrFixSpaceProj_surjective :
    Function.Surjective (hkrFixSpaceProj (V := V) (G := G) (X := X)) := fun p ↦ by
  induction p with | h α x => exact ⟨⟨α, x⟩, rfl⟩

/-- `TauCeti.hkrFixSpaceProj` is a topological quotient map. -/
theorem isQuotientMap_hkrFixSpaceProj :
    IsQuotientMap (hkrFixSpaceProj (V := V) (G := G) (X := X)) := by
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen fun s ↦ ?_, hkrFixSpaceProj_surjective⟩
  refine ⟨fun hpre ↦ ?_, fun hs ↦ hs.preimage hkrFixSpaceProj.continuous⟩
  rw [isOpen_induced_iff]
  refine ⟨BorelFixedPair.toSigmaEquiv V G X '' s, isOpen_sigma_iff.mpr fun α ↦ ?_, by ext p; simp⟩
  rw [← ZerothHomotopy.isQuotientMap_mk.isOpen_preimage]
  convert isOpen_sigma_iff.mp hpre α using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_image, BorelFixedPair.toSigmaEquiv, Equiv.coe_fn_mk,
    Sigma.mk.inj_iff]
  refine ⟨fun ⟨p, hp, hhom, hcomp⟩ ↦ ?_, fun hx ↦ ⟨BorelFixedPair.ofPoint α x, hx, rfl, HEq.rfl⟩⟩
  rcases p with ⟨β, c⟩; dsimp only at hhom hcomp; subst hhom
  cases eq_of_heq hcomp; exact hp

/-- `TauCeti.hkrFixSpaceProj` is `G`-equivariant. -/
@[simp, grind =] theorem hkrFixSpaceProj_smul [ContinuousConstSMul G X] (g : G)
    (p : hkrFixSpace V G X) : hkrFixSpaceProj (g • p) = g • hkrFixSpaceProj p := rfl

private theorem hkrFixSpace_path_fst_eq {p q : hkrFixSpace V G X} (γ : Path p q) (t : I) :
    (γ t).1 = p.1 := by
  let U : Set (hkrFixSpace V G X) := {z | z.1 = p.1}
  have hU_open : IsOpen U := isOpen_sigma_iff.mpr fun α ↦ by
    by_cases h : α = p.1
    · convert isOpen_univ; ext x; exact iff_true_intro h
    · convert isOpen_empty; ext x; exact iff_false_intro h
  have hU_closed : IsClosed U := isClosed_sigma_iff.mpr fun α ↦ by
    by_cases h : α = p.1
    · convert isClosed_univ; ext x; exact iff_true_intro h
    · convert isClosed_empty; ext x; exact iff_false_intro h
  have hclopen : IsClopen (γ ⁻¹' U) :=
    ⟨hU_closed.preimage γ.continuous, hU_open.preimage γ.continuous⟩
  have huniv : γ ⁻¹' U = Set.univ := hclopen.eq_univ ⟨0, by simp [U]⟩
  have ht : t ∈ γ ⁻¹' U := by rw [huniv]; trivial
  exact ht

/-- Canonical bijection `ZerothHomotopy (hkrFixSpace V G X) ≃ BorelFixedPair V G X`. -/
def hkrFixSpaceZerothHomotopyEquiv :
    ZerothHomotopy (hkrFixSpace V G X) ≃ BorelFixedPair V G X where
  toFun := ZerothHomotopy.lift hkrFixSpaceProj fun p q γ ↦ by
    have hpq : q.1 = p.1 := by simpa using hkrFixSpace_path_fst_eq γ 1
    have hproj : Continuous (fun z : hkrFixSpace V G X ↦ (z.2 : X)) :=
      continuous_sigma_iff.mpr fun _ ↦ continuous_subtype_val
    let γ' : Path p.2 (hpq ▸ q.2) :=
      { toFun := fun t ↦ (hkrFixSpace_path_fst_eq γ t) ▸ (γ t).2
        continuous_toFun := ((hproj.comp γ.continuous).subtype_mk fun t ↦ by
          dsimp only [Function.comp_apply]
          rw [← coe_eqRec_fixedPoints (hkrFixSpace_path_fst_eq γ t) (γ t).2]
          exact ((hkrFixSpace_path_fst_eq γ t) ▸ (γ t).2).2).congr fun t ↦
            Subtype.ext (coe_eqRec_fixedPoints (hkrFixSpace_path_fst_eq γ t) (γ t).2).symm
        source' := Subtype.ext <| by
          rw [coe_eqRec_fixedPoints (hkrFixSpace_path_fst_eq γ 0) (γ 0).2, γ.source]
        target' := Subtype.ext <| by
          rw [coe_eqRec_fixedPoints (hkrFixSpace_path_fst_eq γ 1) (γ 1).2,
            coe_eqRec_fixedPoints hpq q.2, γ.target] }
    rcases p with ⟨α, x⟩; rcases q with ⟨β, y⟩; dsimp only at hpq γ'; subst hpq
    exact BorelFixedPair.ofPoint_eq_iff.mpr ⟨γ'⟩
  invFun p :=
    ZerothHomotopy.lift
      (fun x ↦ ZerothHomotopy.mk (⟨p.hom, x⟩ : hkrFixSpace V G X))
      (fun _ _ γ ↦ ZerothHomotopy.sound (γ.map continuous_sigmaMk)) p.comp
  left_inv c := by induction c with | mk p => rfl
  right_inv p := by induction p with | h α x => rfl

@[simp, grind =] theorem hkrFixSpaceZerothHomotopyEquiv_mk (p : hkrFixSpace V G X) :
    hkrFixSpaceZerothHomotopyEquiv (ZerothHomotopy.mk p) = hkrFixSpaceProj p := rfl

@[simp, grind =] theorem hkrFixSpaceZerothHomotopyEquiv_symm_ofPoint (α : V →* G)
    (x : MulAction.fixedPoints α.range X) :
    hkrFixSpaceZerothHomotopyEquiv.symm (BorelFixedPair.ofPoint α x) =
      ZerothHomotopy.mk (⟨α, x⟩ : hkrFixSpace V G X) := rfl
end HKRFixSpace
end TauCeti

/-! ### Permutation-module `G`-invariants and orbit indicator separation -/

namespace MulAction
section InvariantFunctions
variable (G Y L : Type*) [Monoid G] [MulAction G Y] [CommSemiring L]
/-- The `L`-subalgebra `(Y → L)^G` of `G`-invariant functions `f : Y → L`. -/
def invariantFunSubalgebra : Subalgebra L (Y → L) where
  carrier := {f : Y → L | ∀ (g : G) (y : Y), f (g • y) = f y}
  mul_mem' hf₁ hf₂ g y := by simp [hf₁ g y, hf₂ g y]
  one_mem' _ _ := rfl; zero_mem' _ _ := rfl; algebraMap_mem' _ _ _ := rfl
  add_mem' hf₁ hf₂ g y := by simp [hf₁ g y, hf₂ g y]

variable {G Y L} in
@[simp, grind =] theorem mem_invariantFunSubalgebra_iff {f : Y → L} :
    f ∈ invariantFunSubalgebra G Y L ↔ ∀ (g : G) (y : Y), f (g • y) = f y := Iff.rfl
end InvariantFunctions

section OrbitAlgebraIso
variable (G Y L : Type*) [Group G] [MulAction G Y] [CommSemiring L]
variable {G Y L} in
/-- For a group action, `f ∈ invariantFunSubalgebra G Y L` iff `∀ g y, f (g⁻¹ • y) = f y`. -/
theorem mem_invariantFunSubalgebra_iff_forall_inv_smul {f : Y → L} :
    f ∈ invariantFunSubalgebra G Y L ↔ ∀ (g : G) (y : Y), f (g⁻¹ • y) = f y :=
  ⟨fun hf g y ↦ hf g⁻¹ y, fun hf g y ↦ by simpa using hf g⁻¹ y⟩

/-- **Permutation-module invariants isomorphism**: for any group `G`, `G`-set `Y`, and commutative
semiring `L`, pullback along `Y → MulAction.orbitRel.Quotient G Y` is an `L`-algebra isomorphism
(hence both an `L`-linear and a ring isomorphism). -/
def orbitFunAlgEquivInvariantFun :
    (MulAction.orbitRel.Quotient G Y → L) ≃ₐ[L] invariantFunSubalgebra G Y L where
  toFun φ := ⟨fun y ↦ φ (Quotient.mk'' y), fun g y ↦ congrArg φ (Quotient.sound' ⟨g, rfl⟩)⟩
  invFun f q := Quotient.liftOn' q f.1 fun _ _ ⟨g, hg⟩ ↦ by change g • _ = _ at hg; rw [← hg, f.2]
  left_inv φ := funext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  map_mul' _ _ := rfl; map_add' _ _ := rfl; commutes' _ := rfl

theorem orbitFunAlgEquivInvariantFun_def (φ : MulAction.orbitRel.Quotient G Y → L) (y : Y) :
    (orbitFunAlgEquivInvariantFun G Y L φ : Y → L) y = φ (Quotient.mk'' y) := rfl

@[simp, grind =] theorem orbitFunAlgEquivInvariantFun_apply_coe
    (φ : MulAction.orbitRel.Quotient G Y → L) (y : Y) :
    (orbitFunAlgEquivInvariantFun G Y L φ : Y → L) y = φ (Quotient.mk'' y) := rfl

@[simp, grind =] theorem orbitFunAlgEquivInvariantFun_symm_apply_mk
    (f : invariantFunSubalgebra G Y L) (y : Y) :
    (orbitFunAlgEquivInvariantFun G Y L).symm f (Quotient.mk'' y) = f.1 y := rfl
end OrbitAlgebraIso

section OrbitIndicatorSeparation
variable (G Y ι L : Type*) [Group G] [MulAction G Y]
/-- The **orbit evaluation linear map** sending each `G`-orbit `q` to `φ ↦ (fun _ : ι ↦ φ q)`. -/
def orbitEvalLinearMap [Semiring L] (q : MulAction.orbitRel.Quotient G Y) :
    (MulAction.orbitRel.Quotient G Y → L) →ₗ[L] (ι → L) where
  toFun φ _ := φ q; map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem orbitEvalLinearMap_def [Semiring L] (q : MulAction.orbitRel.Quotient G Y)
    (φ : MulAction.orbitRel.Quotient G Y → L) (i : ι) :
    orbitEvalLinearMap G Y ι L q φ i = φ q := rfl

@[simp, grind =] theorem orbitEvalLinearMap_apply [Semiring L]
    (q : MulAction.orbitRel.Quotient G Y) (φ : MulAction.orbitRel.Quotient G Y → L) (i : ι) :
    orbitEvalLinearMap G Y ι L q φ i = φ q := rfl

/-- **Orbit indicator separation**: whenever `[Nontrivial L]` and `[Nonempty ι]`, the orbit
evaluation map from `MulAction.orbitRel.Quotient G Y` into
`((MulAction.orbitRel.Quotient G Y → L) →ₗ[L] (ι → L))` is injective. -/
theorem orbitEvalLinearMap_injective [Semiring L] [Nontrivial L] [Nonempty ι] :
    Function.Injective (orbitEvalLinearMap G Y ι L) := by
  classical
  intro q₁ q₂ h; obtain ⟨i₀⟩ := ‹Nonempty ι›
  let δ : MulAction.orbitRel.Quotient G Y → L := fun q ↦ if q = q₁ then 1 else 0
  have heval : δ q₁ = δ q₂ := congrFun (LinearMap.congr_fun h δ) i₀
  by_contra hne; simp [δ, Ne.symm hne] at heval

/-- The induced orbit evaluation linear map on `invariantFunSubalgebra G Y L →ₗ[L] (ι → L)`. -/
def invariantFunEvalLinearMap [CommSemiring L] (q : MulAction.orbitRel.Quotient G Y) :
    invariantFunSubalgebra G Y L →ₗ[L] (ι → L) :=
  (orbitEvalLinearMap G Y ι L q).comp (orbitFunAlgEquivInvariantFun G Y L).symm.toLinearMap

theorem invariantFunEvalLinearMap_def [CommSemiring L] (q : MulAction.orbitRel.Quotient G Y)
    (f : invariantFunSubalgebra G Y L) (i : ι) :
    invariantFunEvalLinearMap G Y ι L q f i = (orbitFunAlgEquivInvariantFun G Y L).symm f q := rfl

@[simp, grind =] theorem invariantFunEvalLinearMap_apply_mk [CommSemiring L] (y : Y)
    (f : invariantFunSubalgebra G Y L) (i : ι) :
    invariantFunEvalLinearMap G Y ι L (Quotient.mk'' y) f i = f.1 y := rfl

/-- Whenever `[Nontrivial L]` and `[Nonempty ι]`, `invariantFunEvalLinearMap` is injective. -/
theorem invariantFunEvalLinearMap_injective [CommSemiring L] [Nontrivial L] [Nonempty ι] :
    Function.Injective (invariantFunEvalLinearMap G Y ι L) := fun _ _ h ↦
  orbitEvalLinearMap_injective G Y ι L (LinearMap.ext fun φ ↦ by
    simpa [invariantFunEvalLinearMap] using
      LinearMap.congr_fun h (orbitFunAlgEquivInvariantFun G Y L φ))
end OrbitIndicatorSeparation

/-- **Sharpness of `[Nonempty ι]`**: when `ι = Empty`, `orbitEvalLinearMap` fails to be injective
on the nontrivial orbit quotient of the trivial action of `Multiplicative (ZMod 2)` on `Bool`. -/
theorem not_injective_orbitEvalLinearMap_empty :
    let _ : MulAction (Multiplicative (ZMod 2)) Bool :=
      { smul := fun _ b ↦ b, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    ¬ Function.Injective (orbitEvalLinearMap (Multiplicative (ZMod 2)) Bool Empty ℤ) := by
  dsimp only
  let _ : MulAction (Multiplicative (ZMod 2)) Bool :=
    { smul := fun _ b ↦ b, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  intro hinj
  have hsub : (Quotient.mk'' false : MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) Bool) =
      Quotient.mk'' true := hinj (LinearMap.ext fun _ ↦ funext fun e ↦ Empty.elim e)
  obtain ⟨_, hg⟩ := Quotient.exact' hsub; exact Bool.false_ne_true.symm hg
end MulAction

/-! ### Contractibility of trivial classifying spaces and `Multiplicative (ZMod 2)` witnesses -/

namespace TauCeti
/-- For any trivial (subsingleton) group `G`, `classifyingSpaceProj G` is a homeomorphism from
`universalGSpace G`, so `classifyingSpace G` is contractible. -/
noncomputable instance instContractibleSpaceClassifyingSpaceOfSubsingleton (G : Type*) [Group G]
    [Subsingleton G] : ContractibleSpace (classifyingSpace G) := by
  have hinj : Function.Injective (classifyingSpaceProj G) := fun _ _ h ↦ by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (classifyingSpaceProj_eq_iff.mp h)
    rw [Subsingleton.elim g 1, one_smul] at hg; exact hg.symm
  let eqv := Equiv.ofBijective (classifyingSpaceProj G) ⟨hinj, classifyingSpaceProj_surjective G⟩
  let e : universalGSpace G ≃ₜ classifyingSpace G :=
    { toEquiv := eqv
      continuous_toFun := continuous_classifyingSpaceProj G
      continuous_invFun := (isQuotientMap_classifyingSpaceProj G).continuous_iff.mpr <|
        continuous_id.congr fun x ↦ (eqv.symm_apply_apply x).symm }
  exact e.symm.contractibleSpace
end TauCeti

namespace MonoidHom
open TauCeti
/-- The trivial homomorphism `1 : G →* H` induces a map `BG → BH` freely homotopic to the constant
map at `classifyingSpaceBasepoint H`. -/
theorem one_classifyingSpaceMap_homotopic_const {G H : Type*} [Group G] [Group H] :
    (1 : G →* H).classifyingSpaceMap.Homotopic
      (ContinuousMap.const (classifyingSpace G) (classifyingSpaceBasepoint H)) := by
  have hfac : (1 : G →* H) = (1 : Unit →* H).comp (1 : G →* Unit) := by ext; rfl
  rw [hfac, classifyingSpaceMap_comp]
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (X := classifyingSpace Unit)
  have hbase : (ContinuousMap.id (classifyingSpace Unit)).Homotopic
      (ContinuousMap.const (classifyingSpace Unit) (classifyingSpaceBasepoint Unit)) :=
    e.left_inv.symm.trans ⟨{
      toFun := fun p ↦ (PathConnectedSpace.somePath (e.invFun ())
        (classifyingSpaceBasepoint Unit)) p.1
      continuous_toFun := (PathConnectedSpace.somePath _ _).continuous.comp continuous_fst
      map_zero_left := fun _ ↦ (PathConnectedSpace.somePath _ _).source
      map_one_left := fun _ ↦ (PathConnectedSpace.somePath _ _).target }⟩
  have hunit : (1 : G →* Unit).classifyingSpaceMap.Homotopic
      (ContinuousMap.const (classifyingSpace G) (classifyingSpaceBasepoint Unit)) := by
    simpa only [ContinuousMap.id_comp, ContinuousMap.const_comp] using
      hbase.comp (ContinuousMap.Homotopic.refl (1 : G →* Unit).classifyingSpaceMap)
  have hcomp := (ContinuousMap.Homotopic.refl (1 : Unit →* H).classifyingSpaceMap).comp hunit
  have hconst : (1 : Unit →* H).classifyingSpaceMap.comp
      (ContinuousMap.const (classifyingSpace G) (classifyingSpaceBasepoint Unit)) =
      ContinuousMap.const (classifyingSpace G) (classifyingSpaceBasepoint H) := by
    ext _; exact (1 : Unit →* H).classifyingSpaceMap_basepoint
  rwa [hconst] at hcomp
end MonoidHom

namespace TauCeti
section ZMod2BoolWitnesses
private theorem zmod2_eq_one_or_gen (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hlt : (Multiplicative.toAdd g).val < 2 := ZMod.val_lt (Multiplicative.toAdd g)
  have hval : (Multiplicative.toAdd g).val = 0 ∨ (Multiplicative.toAdd g).val = 1 := by omega
  rcases hval with h0 | h1
  · left; exact Multiplicative.toAdd.injective (ZMod.val_injective 2 (by simpa using h0))
  · right; exact Multiplicative.toAdd.injective
      (ZMod.val_injective 2 (by simpa [ZMod.val_one] using h1))

/-- The swap action of `Multiplicative (ZMod 2)` on `Bool`. -/
@[instance_reducible] def zmod2SwapAction : MulAction (Multiplicative (ZMod 2)) Bool where
  smul g b := if g = 1 then b else !b
  one_smul _ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  mul_smul g₁ g₂ b := by
    rcases zmod2_eq_one_or_gen g₁ with rfl | rfl <;>
      rcases zmod2_eq_one_or_gen g₂ with rfl | rfl <;> cases b <;> decide

/-- The trivial action of `Multiplicative (ZMod 2)` on `Bool`. -/
@[instance_reducible] def zmod2TrivialAction : MulAction (Multiplicative (ZMod 2)) Bool where
  smul _ b := b; one_smul _ := rfl; mul_smul _ _ _ := rfl

@[simp, grind =] theorem zmod2SwapAction_smul (g : Multiplicative (ZMod 2)) (b : Bool) :
    zmod2SwapAction.smul g b = if g = 1 then b else !b := rfl

@[simp, grind =] theorem zmod2TrivialAction_smul (g : Multiplicative (ZMod 2)) (b : Bool) :
    zmod2TrivialAction.smul g b = b := rfl

private theorem zmod2_hom_eq_one_or_id (α : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)) :
    α = 1 ∨ α = MonoidHom.id (Multiplicative (ZMod 2)) := by
  rcases zmod2_eq_one_or_gen (α (Multiplicative.ofAdd (1 : ZMod 2))) with h0 | h1
  · left; ext g; rcases zmod2_eq_one_or_gen g with rfl | rfl
    · exact congrArg Multiplicative.toAdd (map_one α)
    · exact congrArg Multiplicative.toAdd h0
  · right; ext g; rcases zmod2_eq_one_or_gen g with rfl | rfl
    · exact congrArg Multiplicative.toAdd (map_one α)
    · exact congrArg Multiplicative.toAdd h1

/-- **Swap-action witness on `Multiplicative (ZMod 2) ↷ Bool`**: `BorelFixedPair` is nontrivial,
the identity homomorphism has empty fixed-point set, conjugation identifies the two pairs over
`α = 1`, `borelRealization` equates them, and `BorelFixedPairOrbit` is a nonempty singleton. -/
theorem borelFixedPair_zmod2Swap_witness :
    let C₂ := Multiplicative (ZMod 2)
    let _ : TopologicalSpace Bool := ⊥; let _ : MulAction C₂ Bool := zmod2SwapAction
    let _ : ContinuousConstSMul C₂ Bool := ⟨fun _ ↦ continuous_of_discreteTopology⟩
    let pF : BorelFixedPair C₂ C₂ Bool :=
      BorelFixedPair.ofPoint 1 ⟨false, mem_fixedPoints_range_iff.mpr fun _ ↦ one_smul _ _⟩
    let pT : BorelFixedPair C₂ C₂ Bool :=
      BorelFixedPair.ofPoint 1 ⟨true, mem_fixedPoints_range_iff.mpr fun _ ↦ one_smul _ _⟩
    pF ≠ pT ∧ MulAction.fixedPoints (MonoidHom.id C₂).range Bool = ∅ ∧
      (Quotient.mk'' pF : BorelFixedPairOrbit C₂ C₂ Bool) = Quotient.mk'' pT ∧
      borelRealization pF = borelRealization pT ∧
      (∀ q : BorelFixedPairOrbit C₂ C₂ Bool, q = Quotient.mk'' pF) := by
  dsimp only; let C₂ := Multiplicative (ZMod 2)
  let _ : TopologicalSpace Bool := ⊥; let _ : DiscreteTopology Bool := ⟨rfl⟩
  let _ : MulAction C₂ Bool := zmod2SwapAction
  let _ : ContinuousConstSMul C₂ Bool := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  let pF : BorelFixedPair C₂ C₂ Bool :=
    BorelFixedPair.ofPoint 1 ⟨false, mem_fixedPoints_range_iff.mpr fun _ ↦ one_smul _ _⟩
  let pT : BorelFixedPair C₂ C₂ Bool :=
    BorelFixedPair.ofPoint 1 ⟨true, mem_fixedPoints_range_iff.mpr fun _ ↦ one_smul _ _⟩
  have hne : pF ≠ pT := fun h ↦ Bool.false_ne_true (congrArg Subtype.val
    (Joined.eq_of_totallyDisconnectedSpace (BorelFixedPair.ofPoint_eq_iff.mp h)))
  have hempty : MulAction.fixedPoints (MonoidHom.id C₂).range Bool = ∅ := by
    ext b; simp only [Set.mem_empty_iff_false, iff_false, mem_fixedPoints_range_iff]
    intro h; have h1 := h (Multiplicative.ofAdd (1 : ZMod 2))
    cases b <;> exact absurd h1 (by decide)
  have hswap : Multiplicative.ofAdd (1 : ZMod 2) • pF = pT := by
    have hhom : (MulAut.conj (Multiplicative.ofAdd (1 : ZMod 2))).toMonoidHom.comp
        (1 : C₂ →* C₂) = 1 := by ext _; simp
    exact BorelFixedPair.ext hhom (BorelFixedPair.zerothHomotopy_mk_heq hhom (by decide))
  have horb : (Quotient.mk'' pF : BorelFixedPairOrbit C₂ C₂ Bool) = Quotient.mk'' pT := by
    rw [← hswap]
    exact (Quotient.sound' (s₁ := MulAction.orbitRel _ _)
      ⟨Multiplicative.ofAdd (1 : ZMod 2), rfl⟩).symm
  have hreal : borelRealization pF = borelRealization pT := by rw [← hswap, borelRealization_smul]
  refine ⟨hne, hempty, horb, hreal, fun q ↦ Quotient.inductionOn' q fun p ↦ ?_⟩
  induction p with | h α x =>
    rcases zmod2_hom_eq_one_or_id α with rfl | rfl
    · rcases x with ⟨b, _⟩; cases b
      · rfl
      · exact horb.symm
    · have hmem : x.1 ∈ (∅ : Set Bool) := hempty ▸ x.2; exact False.elim hmem

/-- **Trivial-action witness on `Multiplicative (ZMod 2) ↷ Bool`**: `BorelFixedPairOrbit` has four
pairwise distinct orbits whose images under `borelRealizationOrbit` are four pairwise distinct free
homotopy classes in `[B(Multiplicative (ZMod 2)), (Multiplicative (ZMod 2))_h Bool]`. -/
theorem borelRealizationOrbit_zmod2Trivial_witness :
    let C₂ := Multiplicative (ZMod 2)
    let _ : TopologicalSpace Bool := ⊥; let _ : MulAction C₂ Bool := zmod2TrivialAction
    let _ : ContinuousConstSMul C₂ Bool := ⟨fun _ ↦ continuous_of_discreteTopology⟩
    let q₀₀ : BorelFixedPairOrbit C₂ C₂ Bool :=
      Quotient.mk'' (BorelFixedPair.ofPoint 1 ⟨false, mem_fixedPoints_range_iff.mpr fun _ ↦ rfl⟩)
    let q₀₁ : BorelFixedPairOrbit C₂ C₂ Bool :=
      Quotient.mk'' (BorelFixedPair.ofPoint 1 ⟨true, mem_fixedPoints_range_iff.mpr fun _ ↦ rfl⟩)
    let q₁₀ : BorelFixedPairOrbit C₂ C₂ Bool := Quotient.mk''
      (BorelFixedPair.ofPoint (MonoidHom.id _) ⟨false, mem_fixedPoints_range_iff.mpr fun _ ↦ rfl⟩)
    let q₁₁ : BorelFixedPairOrbit C₂ C₂ Bool := Quotient.mk''
      (BorelFixedPair.ofPoint (MonoidHom.id _) ⟨true, mem_fixedPoints_range_iff.mpr fun _ ↦ rfl⟩)
    borelRealizationOrbit q₀₀ ≠ borelRealizationOrbit q₀₁ ∧
      borelRealizationOrbit q₀₀ ≠ borelRealizationOrbit q₁₀ ∧
      borelRealizationOrbit q₀₀ ≠ borelRealizationOrbit q₁₁ ∧
      borelRealizationOrbit q₀₁ ≠ borelRealizationOrbit q₁₀ ∧
      borelRealizationOrbit q₀₁ ≠ borelRealizationOrbit q₁₁ ∧
      borelRealizationOrbit q₁₀ ≠ borelRealizationOrbit q₁₁ := by
  dsimp only; let C₂ := Multiplicative (ZMod 2)
  let _ : TopologicalSpace Bool := ⊥; let _ : DiscreteTopology Bool := ⟨rfl⟩
  let _ : MulAction C₂ Bool := zmod2TrivialAction
  let _ : ContinuousConstSMul C₂ Bool := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  let τ : homotopyQuotient C₂ Bool ≃ₜ classifyingSpace C₂ × Bool :=
    homotopyQuotientOfTrivialActionHomeomorph (fun (_ : C₂) (_ : Bool) ↦ rfl)
  have hsep_bool : ∀ (α β : C₂ →* C₂) (x : MulAction.fixedPoints α.range Bool)
      (y : MulAction.fixedPoints β.range Bool), x.1 ≠ y.1 →
        borelRealizationOrbit (Quotient.mk'' (BorelFixedPair.ofPoint α x)) ≠
          borelRealizationOrbit (Quotient.mk'' (BorelFixedPair.ofPoint β y)) := by
    intro α β x y hxy h
    rw [borelRealizationOrbit_mk, borelRealizationOrbit_mk, borelRealization_ofPoint,
      borelRealization_ofPoint, ContinuousMap.Homotopic.Quotient.eq] at h
    obtain ⟨H⟩ := h
    let γ : Path x.1 y.1 :=
      { toFun := fun t ↦ (τ (H (t, classifyingSpaceBasepoint C₂))).2
        continuous_toFun := continuous_snd.comp (τ.continuous.comp
          (H.continuous.comp (continuous_id.prodMk continuous_const)))
        source' := by rw [H.apply_zero, borelFixedPointMap_basepoint, homotopyQuotientFiberIncl_def,
          homotopyQuotientOfTrivialActionHomeomorph_mk]
        target' := by rw [H.apply_one, borelFixedPointMap_basepoint, homotopyQuotientFiberIncl_def,
          homotopyQuotientOfTrivialActionHomeomorph_mk] }
    exact hxy (Joined.eq_of_totallyDisconnectedSpace ⟨γ⟩)
  have hsep_hom : ∀ (x : MulAction.fixedPoints (1 : C₂ →* C₂).range Bool)
      (y : MulAction.fixedPoints (MonoidHom.id C₂).range Bool),
      borelRealizationOrbit (Quotient.mk'' (BorelFixedPair.ofPoint 1 x)) ≠
        borelRealizationOrbit (Quotient.mk'' (BorelFixedPair.ofPoint (MonoidHom.id C₂) y)) := by
    intro x y h
    have hproj := congrArg
      (ContinuousMap.Homotopic.Quotient.compRight (homotopyQuotientProj C₂ Bool)) h
    rw [compRight_homotopyQuotientProj_borelRealizationOrbit,
      compRight_homotopyQuotientProj_borelRealizationOrbit,
      BorelFixedPair.ofPoint_hom, BorelFixedPair.ofPoint_hom,
      ContinuousMap.Homotopic.Quotient.eq, MonoidHom.classifyingSpaceMap_id] at hproj
    have hnull := hproj.symm.trans MonoidHom.one_classifyingSpaceMap_homotopic_const
    exact not_contractibleSpace_classifyingSpace C₂
      ⟨⟨ContinuousMap.const _ (), ContinuousMap.const _ (classifyingSpaceBasepoint C₂),
        hnull.symm, ContinuousMap.Homotopic.refl _⟩⟩
  exact ⟨hsep_bool 1 1 _ _ Bool.false_ne_true, hsep_hom _ _,
    hsep_bool 1 (MonoidHom.id C₂) _ _ Bool.false_ne_true,
    hsep_bool 1 (MonoidHom.id C₂) _ _ Bool.false_ne_true.symm, hsep_hom _ _,
    hsep_bool (MonoidHom.id C₂) (MonoidHom.id C₂) _ _ Bool.false_ne_true⟩
end ZMod2BoolWitnesses
end TauCeti
