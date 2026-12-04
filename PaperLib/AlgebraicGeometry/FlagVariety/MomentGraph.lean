module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality

import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import TauCeti.LinearAlgebra.SymmetricAlgebra.DividedDifference

/-!
# Moment Graphs and Goresky–Kottwitz–MacPherson Equivariant Localization

This module develops labeled moment graphs over commutative rings and modules, edge-congruence
equivariant Goresky–Kottwitz–MacPherson (GKM) subalgebras of vertex-indexed symmetric-algebra
products, single-edge free rank-two basis decompositions, and canonical Bruhat reflection moment
graphs on Weyl groups and coset spaces of root pairings:

1. **Labeled moment graphs, morphisms, and GKM subalgebras** (`AlgebraicGeometry.MomentGraph`,
   `AlgebraicGeometry.MomentGraph.Hom`, `AlgebraicGeometry.MomentGraph.IsGKMCompatible`,
   `AlgebraicGeometry.MomentGraph.gkmSubalgebra`): vertex/edge-indexed moment graphs valued in an
   `R`-module `M`, morphisms scaling edge labels over `R`, the `Sym_R(M)`-subalgebra
   `gkmSubalgebra G ≤ (V → SymmetricAlgebra R M)` cut out by `f (G.src e) - f (G.tgt e) ∈
   Ideal.span {ι_M (G.label e)}`, injective localization `localizationHom`, faithful diagonal
   embedding on nonempty vertex sets, and contravariant `Sym_R(M)`-algebra pullback `comapAlgHom`.
2. **Single-edge rank-two free module decomposition** (`AlgebraicGeometry.MomentGraph.singleEdge`,
   `AlgebraicGeometry.MomentGraph.singleEdgeSpanMap`,
   `AlgebraicGeometry.MomentGraph.singleEdgeBasis`):
   for `singleEdge R ℓ` on `Fin 2`, `(p, q) ↦ (p, p + ι_M(ℓ) * q)` is a surjective
   `Sym_R(M)`-linear map onto `gkmSubalgebra`, injective (hence a `Sym_R(M)`-linear equivalence
   inducing a rank-two `Fin 2`-basis `{(1, 1), (0, ι_M(ℓ))}`) if and only if `ι_M(ℓ)` is left
   regular in `Sym_R(M)`, while `(1, 0) ∉ gkmSubalgebra` over every nontrivial ring `R`.
3. **Bruhat reflection and coset moment graphs on root pairings**
   (`RootPairing.bruhatMomentGraph`, `RootPairing.cosetMomentGraph`): commuting right-translation
   (`bruhatRightActAlgEquiv`) and left Weyl-twisted (`bruhatLeftTwistedRingEquiv`) automorphism
   actions on `gkmSubalgebra`, the injective Weyl-equivariant twisted global-section embedding
   `bruhatGlobalSectionAlgHom : Sym_R(M) →ₐ[R] gkmSubalgebra`, quotient moment-graph morphisms
   `cosetProjHom H`, and the `Sym_R(M)`-algebra isomorphism `cosetGKMAlgEquivFixed` onto the
   right-`H`-fixed subalgebra, together with concrete `[Nontrivial]` rank-one `A₁` (`sl₂`)
   witnesses over `ℤ`.

## Main declarations

- `AlgebraicGeometry.MomentGraph`, `AlgebraicGeometry.MomentGraph.Hom`,
  `AlgebraicGeometry.MomentGraph.IsGKMCompatible`, `AlgebraicGeometry.MomentGraph.gkmSubalgebra`,
  `AlgebraicGeometry.MomentGraph.localizationHom`, `AlgebraicGeometry.MomentGraph.diagAlgHom`,
  `AlgebraicGeometry.MomentGraph.comapAlgHom`.
- `AlgebraicGeometry.MomentGraph.singleEdge`, `AlgebraicGeometry.MomentGraph.singleEdgeSpanMap`,
  `AlgebraicGeometry.MomentGraph.singleEdgeSpanMap_injective_iff`,
  `AlgebraicGeometry.MomentGraph.singleEdgeLinearEquiv`,
  `AlgebraicGeometry.MomentGraph.singleEdgeBasis`,
  `AlgebraicGeometry.MomentGraph.not_isGKMCompatible_singleEdge_indicator`.
- `RootPairing.bruhatMomentGraph`, `RootPairing.cosetMomentGraph`,
  `RootPairing.bruhatRightActAlgEquiv`, `RootPairing.bruhatLeftTwistedRingEquiv`,
  `RootPairing.bruhatGlobalSectionAlgHom`, `RootPairing.cosetProjHom`,
  `RootPairing.cosetGKMAlgEquivFixed`, `RootPairing.typeAOne_bruhatMomentGraph_witness`.
-/

@[expose] public section

namespace AlgebraicGeometry

section GeneralMomentGraph

/-- A labeled **moment graph** on vertex type `V` and edge type `E` over a commutative ring `R` and
an `R`-module `M`, consisting of source and target incidences and an axial weight labeling
`label : E → M`. -/
@[ext]
structure MomentGraph (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
    (V E : Type*) where
  /-- The source vertex of an edge. -/
  src : E → V
  /-- The target vertex of an edge. -/
  tgt : E → V
  /-- The axial weight label of an edge in `M`. -/
  label : E → M

namespace MomentGraph

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {V E V' E' : Type*}

/-- A morphism of moment graphs over `(R, M)`, intertwining sources and targets and scaling axial
edge labels by scalars in `R`. -/
structure Hom (G' : MomentGraph R M V' E') (G : MomentGraph R M V E) where
  /-- Map on vertices. -/
  vertexMap : V' → V
  /-- Map on edges. -/
  edgeMap : E' → E
  /-- Source compatibility `G.src ∘ edgeMap = vertexMap ∘ G'.src`. -/
  map_src : ∀ e' : E', G.src (edgeMap e') = vertexMap (G'.src e')
  /-- Target compatibility `G.tgt ∘ edgeMap = vertexMap ∘ G'.tgt`. -/
  map_tgt : ∀ e' : E', G.tgt (edgeMap e') = vertexMap (G'.tgt e')
  /-- Axial label divisibility `G.label (edgeMap e') ∈ R ∙ G'.label e'`. -/
  label_mem_span : ∀ e' : E', G.label (edgeMap e') ∈ R ∙ G'.label e'

namespace Hom

/-- Identity morphism on a moment graph `G`. -/
def id (G : MomentGraph R M V E) : Hom G G where
  vertexMap := _root_.id
  edgeMap := _root_.id
  map_src _ := rfl
  map_tgt _ := rfl
  label_mem_span e := Submodule.mem_span_singleton_self (G.label e)

/-- `Hom.id` acts as the identity on vertices. -/
@[simp, grind =]
theorem id_vertexMap (G : MomentGraph R M V E) : (Hom.id G).vertexMap = _root_.id := rfl

/-- `Hom.id` acts as the identity on edges. -/
@[simp, grind =]
theorem id_edgeMap (G : MomentGraph R M V E) : (Hom.id G).edgeMap = _root_.id := rfl

/-- Composition of morphisms of moment graphs. -/
def comp {V₁ E₁ V₂ E₂ V₃ E₃ : Type*} {G₁ : MomentGraph R M V₁ E₁} {G₂ : MomentGraph R M V₂ E₂}
    {G₃ : MomentGraph R M V₃ E₃} (ψ : Hom G₂ G₃) (φ : Hom G₁ G₂) : Hom G₁ G₃ where
  vertexMap := ψ.vertexMap ∘ φ.vertexMap
  edgeMap := ψ.edgeMap ∘ φ.edgeMap
  map_src e := (ψ.map_src (φ.edgeMap e)).trans (congrArg ψ.vertexMap (φ.map_src e))
  map_tgt e := (ψ.map_tgt (φ.edgeMap e)).trans (congrArg ψ.vertexMap (φ.map_tgt e))
  label_mem_span e := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (ψ.label_mem_span (φ.edgeMap e))
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (φ.label_mem_span e)
    exact Submodule.mem_span_singleton.mpr ⟨c * d, by
      change (c * d) • G₁.label e = G₃.label (ψ.edgeMap (φ.edgeMap e))
      rw [mul_smul, hd, hc]⟩

/-- Vertex map of a composite morphism of moment graphs. -/
@[simp, grind =]
theorem comp_vertexMap {V₁ E₁ V₂ E₂ V₃ E₃ : Type*} {G₁ : MomentGraph R M V₁ E₁}
    {G₂ : MomentGraph R M V₂ E₂} {G₃ : MomentGraph R M V₃ E₃} (ψ : Hom G₂ G₃) (φ : Hom G₁ G₂) :
    (ψ.comp φ).vertexMap = ψ.vertexMap ∘ φ.vertexMap := rfl

/-- Edge map of a composite morphism of moment graphs. -/
@[simp, grind =]
theorem comp_edgeMap {V₁ E₁ V₂ E₂ V₃ E₃ : Type*} {G₁ : MomentGraph R M V₁ E₁}
    {G₂ : MomentGraph R M V₂ E₂} {G₃ : MomentGraph R M V₃ E₃} (ψ : Hom G₂ G₃) (φ : Hom G₁ G₂) :
    (ψ.comp φ).edgeMap = ψ.edgeMap ∘ φ.edgeMap := rfl

end Hom

/-- Goresky–Kottwitz–MacPherson (GKM) edge-congruence predicate for a tuple
`f : V → SymmetricAlgebra R M`: along every edge `e`, the vertex difference
`f (G.src e) - f (G.tgt e)` is divisible by `SymmetricAlgebra.ι R M (G.label e)`. -/
def IsGKMCompatible (G : MomentGraph R M V E) (f : V → SymmetricAlgebra R M) : Prop :=
  ∀ e : E, SymmetricAlgebra.ι R M (G.label e) ∣ f (G.src e) - f (G.tgt e)

/-- Definitional unfolding of `MomentGraph.IsGKMCompatible`. -/
theorem isGKMCompatible_def (G : MomentGraph R M V E) (f : V → SymmetricAlgebra R M) :
    G.IsGKMCompatible f =
      ∀ e : E, SymmetricAlgebra.ι R M (G.label e) ∣ f (G.src e) - f (G.tgt e) :=
  rfl

/-- Edgewise characterization of `MomentGraph.IsGKMCompatible`. -/
@[grind =]
theorem isGKMCompatible_iff (G : MomentGraph R M V E) (f : V → SymmetricAlgebra R M) :
    G.IsGKMCompatible f ↔
      ∀ e : E, SymmetricAlgebra.ι R M (G.label e) ∣ f (G.src e) - f (G.tgt e) :=
  Iff.rfl

/-- Principal-ideal characterization of `MomentGraph.IsGKMCompatible`. -/
theorem isGKMCompatible_iff_mem_span (G : MomentGraph R M V E)
    (f : V → SymmetricAlgebra R M) :
    G.IsGKMCompatible f ↔
      ∀ e : E, f (G.src e) - f (G.tgt e) ∈ Ideal.span {SymmetricAlgebra.ι R M (G.label e)} := by
  refine forall_congr' fun e ↦ ?_
  rw [Ideal.mem_span_singleton]

/-- Constant vertex tuples satisfy the GKM congruence on every moment graph. -/
theorem isGKMCompatible_const (G : MomentGraph R M V E) (p : SymmetricAlgebra R M) :
    G.IsGKMCompatible (fun _ ↦ p) := fun _ ↦ by
  rw [sub_self]
  exact dvd_zero _

/-- Pointwise sums preserve `MomentGraph.IsGKMCompatible`. -/
theorem IsGKMCompatible.add {G : MomentGraph R M V E} {f g : V → SymmetricAlgebra R M}
    (hf : G.IsGKMCompatible f) (hg : G.IsGKMCompatible g) :
    G.IsGKMCompatible (f + g) := fun e ↦ by
  change SymmetricAlgebra.ι R M (G.label e) ∣
    (f (G.src e) + g (G.src e)) - (f (G.tgt e) + g (G.tgt e))
  rw [add_sub_add_comm]
  exact dvd_add (hf e) (hg e)

/-- Pointwise negation preserves `MomentGraph.IsGKMCompatible`. -/
theorem IsGKMCompatible.neg {G : MomentGraph R M V E} {f : V → SymmetricAlgebra R M}
    (hf : G.IsGKMCompatible f) : G.IsGKMCompatible (-f) := fun e ↦ by
  have hneg : (-f) (G.src e) - (-f) (G.tgt e) = -(f (G.src e) - f (G.tgt e)) := by
    simp only [Pi.neg_apply]
    abel
  rw [isGKMCompatible_iff] at hf
  exact hneg ▸ (hf e).neg_right

/-- Pointwise differences preserve `MomentGraph.IsGKMCompatible`. -/
theorem IsGKMCompatible.sub {G : MomentGraph R M V E} {f g : V → SymmetricAlgebra R M}
    (hf : G.IsGKMCompatible f) (hg : G.IsGKMCompatible g) :
    G.IsGKMCompatible (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Pointwise products preserve `MomentGraph.IsGKMCompatible`. -/
theorem IsGKMCompatible.mul {G : MomentGraph R M V E} {f g : V → SymmetricAlgebra R M}
    (hf : G.IsGKMCompatible f) (hg : G.IsGKMCompatible g) :
    G.IsGKMCompatible (f * g) := fun e ↦ by
  change SymmetricAlgebra.ι R M (G.label e) ∣
    f (G.src e) * g (G.src e) - f (G.tgt e) * g (G.tgt e)
  have hsplit : f (G.src e) * g (G.src e) - f (G.tgt e) * g (G.tgt e) =
      (f (G.src e) - f (G.tgt e)) * g (G.src e) +
        f (G.tgt e) * (g (G.src e) - g (G.tgt e)) := by ring
  rw [hsplit]
  exact dvd_add (dvd_mul_of_dvd_left (hf e) _) (dvd_mul_of_dvd_right (hg e) _)

/-- The **equivariant GKM subalgebra** `𝒜_R(G) ≤ Π_{v : V} Sym_R(M)` of tuples satisfying all edge
congruences on `G`, viewed as a `Sym_R(M)`-subalgebra via diagonal scalar action. -/
noncomputable def gkmSubalgebra (G : MomentGraph R M V E) :
    Subalgebra (SymmetricAlgebra R M) (V → SymmetricAlgebra R M) where
  carrier := {f | G.IsGKMCompatible f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := G.isGKMCompatible_const 1
  add_mem' hf hg := hf.add hg
  zero_mem' := G.isGKMCompatible_const 0
  algebraMap_mem' p := G.isGKMCompatible_const p

/-- Carrier unfolding of `MomentGraph.gkmSubalgebra`. -/
theorem gkmSubalgebra_def (G : MomentGraph R M V E) :
    (G.gkmSubalgebra : Set (V → SymmetricAlgebra R M)) = {f | G.IsGKMCompatible f} :=
  rfl

/-- Membership in `MomentGraph.gkmSubalgebra` is `MomentGraph.IsGKMCompatible`. -/
@[simp, grind =]
theorem mem_gkmSubalgebra_iff {G : MomentGraph R M V E} {f : V → SymmetricAlgebra R M} :
    f ∈ G.gkmSubalgebra ↔ G.IsGKMCompatible f :=
  Iff.rfl

/-- The injective **equivariant localization homomorphism**
`loc_G : 𝒜_R(G) →ₐ[Sym_R(M)] (V → Sym_R(M))`. -/
noncomputable def localizationHom (G : MomentGraph R M V E) :
    G.gkmSubalgebra →ₐ[SymmetricAlgebra R M] (V → SymmetricAlgebra R M) :=
  G.gkmSubalgebra.val

/-- Definitional unfolding of `MomentGraph.localizationHom`. -/
theorem localizationHom_def (G : MomentGraph R M V E) :
    G.localizationHom = G.gkmSubalgebra.val :=
  rfl

/-- Vertex evaluation of `MomentGraph.localizationHom`. -/
@[simp, grind =]
theorem localizationHom_apply (G : MomentGraph R M V E) (f : G.gkmSubalgebra) (v : V) :
    G.localizationHom f v = f.1 v :=
  rfl

/-- Vertex localization `G.localizationHom` is injective. -/
theorem localizationHom_injective (G : MomentGraph R M V E) :
    Function.Injective G.localizationHom :=
  Subtype.val_injective

/-- The diagonal constant-tuple `Sym_R(M)`-algebra homomorphism
`ι_diag : Sym_R(M) →ₐ[Sym_R(M)] 𝒜_R(G)`. -/
noncomputable def diagAlgHom (G : MomentGraph R M V E) :
    SymmetricAlgebra R M →ₐ[SymmetricAlgebra R M] G.gkmSubalgebra :=
  Algebra.ofId (SymmetricAlgebra R M) G.gkmSubalgebra

/-- Definitional unfolding of `MomentGraph.diagAlgHom`. -/
theorem diagAlgHom_def (G : MomentGraph R M V E) :
    G.diagAlgHom = Algebra.ofId (SymmetricAlgebra R M) G.gkmSubalgebra :=
  rfl

/-- Vertex evaluation of `MomentGraph.diagAlgHom`. -/
@[simp, grind =]
theorem coe_diagAlgHom_apply (G : MomentGraph R M V E) (p : SymmetricAlgebra R M) (v : V) :
    (G.diagAlgHom p).1 v = p :=
  rfl

/-- When `V` is nonempty, the diagonal embedding `G.diagAlgHom` is injective. -/
theorem diagAlgHom_injective (G : MomentGraph R M V E) [Nonempty V] :
    Function.Injective G.diagAlgHom := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro p q hpq
  simpa using congrFun (congrArg Subtype.val hpq) v₀

/-- Pullback along a moment-graph morphism preserves `MomentGraph.IsGKMCompatible`. -/
theorem IsGKMCompatible.comap {G' : MomentGraph R M V' E'} {G : MomentGraph R M V E}
    (φ : Hom G' G) {f : V → SymmetricAlgebra R M} (hf : G.IsGKMCompatible f) :
    G'.IsGKMCompatible (f ∘ φ.vertexMap) := fun e' ↦ by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (φ.label_mem_span e')
  obtain ⟨q, hq⟩ := hf (φ.edgeMap e')
  rw [φ.map_src, φ.map_tgt] at hq
  refine ⟨algebraMap R (SymmetricAlgebra R M) r * q, ?_⟩
  calc
    f (φ.vertexMap (G'.src e')) - f (φ.vertexMap (G'.tgt e'))
      = SymmetricAlgebra.ι R M (G.label (φ.edgeMap e')) * q := hq
    _ = SymmetricAlgebra.ι R M (r • G'.label e') * q := by rw [← hr]
    _ = SymmetricAlgebra.ι R M (G'.label e') *
          (algebraMap R (SymmetricAlgebra R M) r * q) := by
        rw [map_smul, Algebra.smul_def]
        ring

/-- Contravariant `Sym_R(M)`-algebra pullback `𝒜_R(G) →ₐ[Sym_R(M)] 𝒜_R(G')` along a morphism of
moment graphs `φ : Hom G' G`. -/
noncomputable def comapAlgHom {G' : MomentGraph R M V' E'} {G : MomentGraph R M V E}
    (φ : Hom G' G) :
    G.gkmSubalgebra →ₐ[SymmetricAlgebra R M] G'.gkmSubalgebra where
  toFun f := ⟨f.1 ∘ φ.vertexMap, f.2.comap φ⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Vertex evaluation of `MomentGraph.comapAlgHom`. -/
@[simp, grind =]
theorem coe_comapAlgHom_apply {G' : MomentGraph R M V' E'} {G : MomentGraph R M V E}
    (φ : Hom G' G) (f : G.gkmSubalgebra) (v' : V') :
    (comapAlgHom φ f).1 v' = f.1 (φ.vertexMap v') :=
  rfl

/-- `MomentGraph.comapAlgHom` maps `Hom.id` to `AlgHom.id`. -/
@[simp]
theorem comapAlgHom_id (G : MomentGraph R M V E) :
    comapAlgHom (Hom.id G) = AlgHom.id (SymmetricAlgebra R M) G.gkmSubalgebra := by
  ext f v
  rfl

/-- Contravariant functoriality of `MomentGraph.comapAlgHom`. -/
@[simp]
theorem comapAlgHom_comp {V₁ E₁ V₂ E₂ V₃ E₃ : Type*} {G₁ : MomentGraph R M V₁ E₁}
    {G₂ : MomentGraph R M V₂ E₂} {G₃ : MomentGraph R M V₃ E₃} (ψ : Hom G₂ G₃) (φ : Hom G₁ G₂) :
    comapAlgHom (ψ.comp φ) = (comapAlgHom φ).comp (comapAlgHom ψ) := by
  ext f v
  rfl

/-- Surjectivity on vertices implies injectivity of `MomentGraph.comapAlgHom`. -/
theorem comapAlgHom_injective_of_surjective {G' : MomentGraph R M V' E'}
    {G : MomentGraph R M V E} (φ : Hom G' G) (hsurj : Function.Surjective φ.vertexMap) :
    Function.Injective (comapAlgHom φ) := by
  intro f g hfg
  ext v
  obtain ⟨v', rfl⟩ := hsurj v
  exact congrFun (congrArg Subtype.val hfg) v'

/-! ### Rank-one single-edge free module decomposition -/

variable (R) in
/-- The canonical two-vertex single-edge moment graph on `Fin 2` with a single edge `()` from `0`
to `1` labeled by `ℓ ∈ M`. -/
def singleEdge (ℓ : M) :
    MomentGraph R M (Fin 2) Unit where
  src _ := 0
  tgt _ := 1
  label _ := ℓ

/-- Source vertex of the single edge in `MomentGraph.singleEdge`. -/
@[simp, grind =]
theorem singleEdge_src (ℓ : M) (e : Unit) : (singleEdge R ℓ).src e = 0 := rfl

/-- Target vertex of the single edge in `MomentGraph.singleEdge`. -/
@[simp, grind =]
theorem singleEdge_tgt (ℓ : M) (e : Unit) : (singleEdge R ℓ).tgt e = 1 := rfl

/-- Axial weight label of the single edge in `MomentGraph.singleEdge`. -/
@[simp, grind =]
theorem singleEdge_label (ℓ : M) (e : Unit) : (singleEdge R ℓ).label e = ℓ := rfl

/-- GKM compatibility on `MomentGraph.singleEdge` reduces to a single divisibility relation. -/
theorem isGKMCompatible_singleEdge_iff (ℓ : M) (f : Fin 2 → SymmetricAlgebra R M) :
    (singleEdge R ℓ).IsGKMCompatible f ↔ SymmetricAlgebra.ι R M ℓ ∣ f 0 - f 1 :=
  Unique.forall_iff

/-- The `Sym_R(M)`-linear spanning parametrization
`Φ_ℓ : Sym_R(M) × Sym_R(M) →ₗ[Sym_R(M)] 𝒜_R(singleEdge R ℓ)` sending
`(p, q) ↦ (p, p + ι_M(ℓ) * q)`. -/
noncomputable def singleEdgeSpanMap (ℓ : M) :
    (SymmetricAlgebra R M × SymmetricAlgebra R M) →ₗ[SymmetricAlgebra R M]
      (singleEdge R ℓ).gkmSubalgebra where
  toFun pq :=
    ⟨![pq.1, pq.1 + SymmetricAlgebra.ι R M ℓ * pq.2],
      (isGKMCompatible_singleEdge_iff ℓ _).mpr ⟨-pq.2, by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring⟩⟩
  map_add' pq₁ pq₂ := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · change (pq₁.1 + pq₂.1) + SymmetricAlgebra.ι R M ℓ * (pq₁.2 + pq₂.2) =
        (pq₁.1 + SymmetricAlgebra.ι R M ℓ * pq₁.2) +
          (pq₂.1 + SymmetricAlgebra.ι R M ℓ * pq₂.2)
      ring
  map_smul' c pq := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · change c * pq.1 + SymmetricAlgebra.ι R M ℓ * (c * pq.2) =
        c * (pq.1 + SymmetricAlgebra.ι R M ℓ * pq.2)
      ring

/-- Evaluation of `MomentGraph.singleEdgeSpanMap` at vertex `0`. -/
@[simp, grind =]
theorem coe_singleEdgeSpanMap_zero (ℓ : M) (pq : SymmetricAlgebra R M × SymmetricAlgebra R M) :
    (singleEdgeSpanMap ℓ pq).1 0 = pq.1 :=
  rfl

/-- Evaluation of `MomentGraph.singleEdgeSpanMap` at vertex `1`. -/
@[simp, grind =]
theorem coe_singleEdgeSpanMap_one (ℓ : M) (pq : SymmetricAlgebra R M × SymmetricAlgebra R M) :
    (singleEdgeSpanMap ℓ pq).1 1 = pq.1 + SymmetricAlgebra.ι R M ℓ * pq.2 :=
  rfl

/-- `singleEdgeSpanMap ℓ` is unconditionally surjective over every commutative ring `R`. -/
theorem singleEdgeSpanMap_surjective (ℓ : M) :
    Function.Surjective (singleEdgeSpanMap (R := R) ℓ) := by
  intro f
  obtain ⟨q, hq⟩ := (isGKMCompatible_singleEdge_iff ℓ f.1).mp f.2
  refine ⟨(f.1 0, -q), Subtype.ext (funext fun i ↦ ?_)⟩
  fin_cases i
  · rfl
  · change f.1 0 + SymmetricAlgebra.ι R M ℓ * (-q) = f.1 1
    rw [mul_neg, ← hq]
    abel

/-- `singleEdgeSpanMap ℓ` is injective if and only if `SymmetricAlgebra.ι R M ℓ` is left-regular in
`SymmetricAlgebra R M`. -/
theorem singleEdgeSpanMap_injective_iff (ℓ : M) :
    Function.Injective (singleEdgeSpanMap (R := R) ℓ) ↔
      IsLeftRegular (SymmetricAlgebra.ι R M ℓ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro hker p q hpq
    have hpq' : SymmetricAlgebra.ι R M ℓ * p = SymmetricAlgebra.ι R M ℓ * q := hpq
    have h1 := hker (0, p - q) (Subtype.ext (funext fun i ↦ by
      fin_cases i
      · rfl
      · change 0 + SymmetricAlgebra.ι R M ℓ * (p - q) = 0
        rw [zero_add, mul_sub, hpq', sub_self]))
    exact sub_eq_zero.mp (Prod.mk.inj h1).2
  · rintro hreg ⟨p, q⟩ hpq
    have h0 : p = 0 := congrFun (congrArg Subtype.val hpq) 0
    have h1 : p + SymmetricAlgebra.ι R M ℓ * q = 0 := congrFun (congrArg Subtype.val hpq) 1
    rw [h0, zero_add] at h1
    have hq : q = 0 := hreg (h1.trans (mul_zero _).symm)
    exact Prod.ext h0 hq

/-- When `SymmetricAlgebra.ι R M ℓ` is left-regular, `singleEdgeSpanMap ℓ` upgrades to an explicit
`Sym_R(M)`-linear equivalence `(Sym_R(M) × Sym_R(M)) ≃ₗ[Sym_R(M)] 𝒜_R(singleEdge R ℓ)`. -/
noncomputable def singleEdgeLinearEquiv {ℓ : M}
    (hℓ : IsLeftRegular (SymmetricAlgebra.ι R M ℓ)) :
    (SymmetricAlgebra R M × SymmetricAlgebra R M) ≃ₗ[SymmetricAlgebra R M]
      (singleEdge R ℓ).gkmSubalgebra :=
  LinearEquiv.ofBijective (singleEdgeSpanMap ℓ)
    ⟨(singleEdgeSpanMap_injective_iff ℓ).mpr hℓ, singleEdgeSpanMap_surjective ℓ⟩

/-- Forward evaluation of `MomentGraph.singleEdgeLinearEquiv`. -/
@[simp]
theorem singleEdgeLinearEquiv_apply {ℓ : M} (hℓ : IsLeftRegular (SymmetricAlgebra.ι R M ℓ))
    (pq : SymmetricAlgebra R M × SymmetricAlgebra R M) :
    singleEdgeLinearEquiv hℓ pq = singleEdgeSpanMap ℓ pq :=
  rfl

/-- Canonical `Sym_R(M)`-linear equivalence
`(Fin 2 → Sym_R(M)) ≃ₗ[Sym_R(M)] Sym_R(M) × Sym_R(M)`. -/
noncomputable def finTwoEquivProdSym :
    (Fin 2 → SymmetricAlgebra R M) ≃ₗ[SymmetricAlgebra R M]
      (SymmetricAlgebra R M × SymmetricAlgebra R M) where
  toFun f := (f 0, f 1)
  invFun pq := ![pq.1, pq.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- Evaluation of `MomentGraph.finTwoEquivProdSym`. -/
@[simp]
theorem finTwoEquivProdSym_apply (f : Fin 2 → SymmetricAlgebra R M) :
    finTwoEquivProdSym f = (f 0, f 1) :=
  rfl

/-- Free rank-two `Sym_R(M)`-basis `{(1, 1), (0, ι_M(ℓ))}` of `𝒜_R(singleEdge R ℓ)` when
`SymmetricAlgebra.ι R M ℓ` is left-regular. -/
noncomputable def singleEdgeBasis {ℓ : M} (hℓ : IsLeftRegular (SymmetricAlgebra.ι R M ℓ)) :
    Module.Basis (Fin 2) (SymmetricAlgebra R M) (singleEdge R ℓ).gkmSubalgebra :=
  (Pi.basisFun (SymmetricAlgebra R M) (Fin 2)).map
    (finTwoEquivProdSym.trans (singleEdgeLinearEquiv hℓ))

/-- First basis vector `(1, 1)` of `MomentGraph.singleEdgeBasis`. -/
@[simp]
theorem coe_singleEdgeBasis_zero {ℓ : M} (hℓ : IsLeftRegular (SymmetricAlgebra.ι R M ℓ)) :
    (singleEdgeBasis hℓ 0).1 = ![1, 1] := by
  funext i
  fin_cases i <;> simp [singleEdgeBasis]

/-- Second basis vector `(0, ι_M(ℓ))` of `MomentGraph.singleEdgeBasis`. -/
@[simp]
theorem coe_singleEdgeBasis_one {ℓ : M} (hℓ : IsLeftRegular (SymmetricAlgebra.ι R M ℓ)) :
    (singleEdgeBasis hℓ 1).1 = ![0, SymmetricAlgebra.ι R M ℓ] := by
  funext i
  fin_cases i <;> simp [singleEdgeBasis]

/-- Non-tautology witness: over any nontrivial commutative ring `R`, the idempotent tuple `![1, 0]`
violates the GKM congruence on `singleEdge R ℓ` for every `ℓ ∈ M`, so
`(singleEdge R ℓ).gkmSubalgebra`
is a strict subalgebra of `Fin 2 → SymmetricAlgebra R M`. -/
theorem not_isGKMCompatible_singleEdge_indicator [Nontrivial R] (ℓ : M) :
    ¬ (singleEdge R ℓ).IsGKMCompatible (![1, 0] : Fin 2 → SymmetricAlgebra R M) := by
  rw [isGKMCompatible_singleEdge_iff]
  rintro ⟨q, hq⟩
  have haug := congrArg (SymmetricAlgebra.algebraMapInv (R := R) (M := M)) hq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
    map_one, map_mul, SymmetricAlgebra.algebraMapInv_ι, zero_mul] at haug
  exact one_ne_zero haug

end MomentGraph

end GeneralMomentGraph

end AlgebraicGeometry

/-! ### Bruhat reflection and coset moment graphs on root pairings -/

namespace RootPairing

section BruhatMomentGraph

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- The `R`-algebra automorphism of `SymmetricAlgebra R M` induced by the linear weight action of
`w ∈ P.weylGroup`. -/
noncomputable def weylSymAlgEquiv (w : P.weylGroup) :
    SymmetricAlgebra R M ≃ₐ[R] SymmetricAlgebra R M :=
  SymmetricAlgebra.mapEquiv R (DistribMulAction.toLinearEquiv R M w)

/-- Definitional unfolding of `RootPairing.weylSymAlgEquiv`. -/
theorem weylSymAlgEquiv_def (w : P.weylGroup) :
    P.weylSymAlgEquiv w = SymmetricAlgebra.mapEquiv R (DistribMulAction.toLinearEquiv R M w) :=
  rfl

/-- Action of `RootPairing.weylSymAlgEquiv` on linear generators. -/
@[simp, grind =]
theorem weylSymAlgEquiv_ι (w : P.weylGroup) (m : M) :
    P.weylSymAlgEquiv w (SymmetricAlgebra.ι R M m) = SymmetricAlgebra.ι R M (w • m) := by
  simp [weylSymAlgEquiv]

/-- Identity Weyl element acts trivially under `RootPairing.weylSymAlgEquiv`. -/
@[simp]
theorem weylSymAlgEquiv_one :
    P.weylSymAlgEquiv 1 = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply SymmetricAlgebra.algHom_ext
  ext m
  simp

/-- Multiplicativity of `RootPairing.weylSymAlgEquiv`. -/
@[simp]
theorem weylSymAlgEquiv_mul (u v : P.weylGroup) :
    P.weylSymAlgEquiv (u * v) = (P.weylSymAlgEquiv v).trans (P.weylSymAlgEquiv u) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply SymmetricAlgebra.algHom_ext
  ext m
  simp [mul_smul]

/-- Inverse of `RootPairing.weylSymAlgEquiv` is `weylSymAlgEquiv w⁻¹`. -/
@[simp]
theorem weylSymAlgEquiv_symm (w : P.weylGroup) :
    (P.weylSymAlgEquiv w).symm = P.weylSymAlgEquiv w⁻¹ := by
  ext p
  exact (P.weylSymAlgEquiv w).injective (by
    rw [AlgEquiv.apply_symm_apply, ← AlgEquiv.trans_apply, ← weylSymAlgEquiv_mul,
      mul_inv_cancel, weylSymAlgEquiv_one]
    rfl)

/-- The canonical **Bruhat reflection moment graph** `𝒢_Br(P)` on `P.weylGroup`, with edges
`ι × P.weylGroup` connecting `w` to `(weylGroup.ofIdx P i) * w` with axial root label `P.root i`. -/
noncomputable def bruhatMomentGraph :
    AlgebraicGeometry.MomentGraph R M P.weylGroup (ι × P.weylGroup) where
  src e := e.2
  tgt e := weylGroup.ofIdx P e.1 * e.2
  label e := P.root e.1

/-- Source vertex of an edge in `RootPairing.bruhatMomentGraph`. -/
@[simp, grind =]
theorem bruhatMomentGraph_src (e : ι × P.weylGroup) : P.bruhatMomentGraph.src e = e.2 := rfl

/-- Target vertex of an edge in `RootPairing.bruhatMomentGraph`. -/
@[simp, grind =]
theorem bruhatMomentGraph_tgt (e : ι × P.weylGroup) :
    P.bruhatMomentGraph.tgt e = weylGroup.ofIdx P e.1 * e.2 := rfl

/-- Axial root label of an edge in `RootPairing.bruhatMomentGraph`. -/
@[simp, grind =]
theorem bruhatMomentGraph_label (e : ι × P.weylGroup) :
    P.bruhatMomentGraph.label e = P.root e.1 := rfl

/-- Explicit edgewise criterion for GKM compatibility on `RootPairing.bruhatMomentGraph`. -/
theorem isGKMCompatible_bruhatMomentGraph_iff
    (f : P.weylGroup → SymmetricAlgebra R M) :
    P.bruhatMomentGraph.IsGKMCompatible f ↔
      ∀ (i : ι) (w : P.weylGroup),
        SymmetricAlgebra.ι R M (P.root i) ∣ f w - f (weylGroup.ofIdx P i * w) :=
  Prod.forall

/-- For a subgroup `H ≤ P.weylGroup`, the **coset Bruhat moment graph** `𝒢_Br(P, H)` on
`P.weylGroup ⧸ H`, with edges `ι × (P.weylGroup ⧸ H)` connecting `x` to `(weylGroup.ofIdx P i) • x`
with axial root label `P.root i`. -/
noncomputable def cosetMomentGraph (H : Subgroup P.weylGroup) :
    AlgebraicGeometry.MomentGraph R M (P.weylGroup ⧸ H) (ι × (P.weylGroup ⧸ H)) where
  src e := e.2
  tgt e := weylGroup.ofIdx P e.1 • e.2
  label e := P.root e.1

/-- Right translation `(f ◁ u)_w = f (w * u)` preserves GKM compatibility on
`P.bruhatMomentGraph`. -/
theorem isGKMCompatible_bruhatRightAct {f : P.weylGroup → SymmetricAlgebra R M}
    (hf : P.bruhatMomentGraph.IsGKMCompatible f) (u : P.weylGroup) :
    P.bruhatMomentGraph.IsGKMCompatible (fun w ↦ f (w * u)) := by
  rw [isGKMCompatible_bruhatMomentGraph_iff] at hf ⊢
  intro i w
  rw [mul_assoc]
  exact hf i (w * u)

/-- Right translation by `u ∈ P.weylGroup` as a `Sym_R(M)`-algebra automorphism of
`P.bruhatMomentGraph.gkmSubalgebra`. -/
noncomputable def bruhatRightActAlgEquiv (u : P.weylGroup) :
    P.bruhatMomentGraph.gkmSubalgebra ≃ₐ[SymmetricAlgebra R M]
      P.bruhatMomentGraph.gkmSubalgebra where
  toFun f := ⟨fun w ↦ f.1 (w * u), P.isGKMCompatible_bruhatRightAct f.2 u⟩
  invFun f := ⟨fun w ↦ f.1 (w * u⁻¹), P.isGKMCompatible_bruhatRightAct f.2 u⁻¹⟩
  left_inv f := by apply Subtype.ext; funext w; simp
  right_inv f := by apply Subtype.ext; funext w; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Vertex evaluation of `RootPairing.bruhatRightActAlgEquiv`. -/
@[simp, grind =]
theorem coe_bruhatRightActAlgEquiv_apply (u : P.weylGroup)
    (f : P.bruhatMomentGraph.gkmSubalgebra) (w : P.weylGroup) :
    (P.bruhatRightActAlgEquiv u f).1 w = f.1 (w * u) :=
  rfl

/-- Left Weyl-twisted translation `(u ▷ f)_w = Sym_R(u)(f (u⁻¹ * w))` preserves GKM compatibility
on `P.bruhatMomentGraph`. -/
theorem isGKMCompatible_bruhatLeftTwisted {f : P.weylGroup → SymmetricAlgebra R M}
    (hf : P.bruhatMomentGraph.IsGKMCompatible f) (u : P.weylGroup) :
    P.bruhatMomentGraph.IsGKMCompatible (fun w ↦ P.weylSymAlgEquiv u (f (u⁻¹ * w))) := by
  rw [isGKMCompatible_bruhatMomentGraph_iff] at hf ⊢
  intro i w
  let j : ι := P.weylGroupToPerm u⁻¹ i
  have hconj : weylGroup.ofIdx P j = u⁻¹ * weylGroup.ofIdx P i * u :=
    weylGroup.ofIdx_weylGroupToPerm_eq_conj P u⁻¹ i |>.trans (by simp)
  have hu_step : u⁻¹ * (weylGroup.ofIdx P i * w) = weylGroup.ofIdx P j * (u⁻¹ * w) := by
    rw [hconj]
    group
  obtain ⟨q, hq⟩ := hf j (u⁻¹ * w)
  have hroot : u • P.root j = P.root i := by
    calc
      u • P.root (P.weylGroupToPerm u⁻¹ i) = u • (u⁻¹ • P.root i) := by
        rw [← P.weylGroup_apply_root]
      _ = P.root i := smul_inv_smul u (P.root i)
  refine ⟨P.weylSymAlgEquiv u q, ?_⟩
  calc
    P.weylSymAlgEquiv u (f (u⁻¹ * w)) - P.weylSymAlgEquiv u (f (u⁻¹ * (weylGroup.ofIdx P i * w)))
      = P.weylSymAlgEquiv u (f (u⁻¹ * w) - f (weylGroup.ofIdx P j * (u⁻¹ * w))) := by
        rw [hu_step, map_sub]
    _ = P.weylSymAlgEquiv u (SymmetricAlgebra.ι R M (P.root j) * q) := by rw [hq]
    _ = SymmetricAlgebra.ι R M (P.root i) * P.weylSymAlgEquiv u q := by
        rw [map_mul, weylSymAlgEquiv_ι, hroot]

/-- Left Weyl-twisted action `(u ▷ f)_w = Sym_R(u)(f (u⁻¹ * w))` as an `R`-algebra automorphism of
`P.bruhatMomentGraph.gkmSubalgebra`. -/
noncomputable def bruhatLeftTwistedRingEquiv (u : P.weylGroup) :
    P.bruhatMomentGraph.gkmSubalgebra ≃ₐ[R] P.bruhatMomentGraph.gkmSubalgebra where
  toFun f := ⟨fun w ↦ P.weylSymAlgEquiv u (f.1 (u⁻¹ * w)),
    P.isGKMCompatible_bruhatLeftTwisted f.2 u⟩
  invFun f := ⟨fun w ↦ P.weylSymAlgEquiv u⁻¹ (f.1 (u * w)), by
    rw [AlgebraicGeometry.MomentGraph.mem_gkmSubalgebra_iff]
    simpa only [inv_inv] using P.isGKMCompatible_bruhatLeftTwisted f.2 u⁻¹⟩
  left_inv f := by
    apply Subtype.ext
    funext w
    change P.weylSymAlgEquiv u⁻¹ (P.weylSymAlgEquiv u (f.1 (u⁻¹ * (u * w)))) = f.1 w
    rw [inv_mul_cancel_left, ← AlgEquiv.trans_apply, ← weylSymAlgEquiv_mul, inv_mul_cancel,
      weylSymAlgEquiv_one]
    rfl
  right_inv f := by
    apply Subtype.ext
    funext w
    change P.weylSymAlgEquiv u (P.weylSymAlgEquiv u⁻¹ (f.1 (u * (u⁻¹ * w)))) = f.1 w
    rw [mul_inv_cancel_left, ← AlgEquiv.trans_apply, ← weylSymAlgEquiv_mul, mul_inv_cancel,
      weylSymAlgEquiv_one]
    rfl
  map_mul' f g := by apply Subtype.ext; funext w; exact map_mul _ _ _
  map_add' f g := by apply Subtype.ext; funext w; exact map_add _ _ _
  commutes' r := by apply Subtype.ext; funext w; exact (P.weylSymAlgEquiv u).commutes r

/-- Vertex evaluation of `RootPairing.bruhatLeftTwistedRingEquiv`. -/
@[simp, grind =]
theorem coe_bruhatLeftTwistedRingEquiv_apply (u : P.weylGroup)
    (f : P.bruhatMomentGraph.gkmSubalgebra) (w : P.weylGroup) :
    (P.bruhatLeftTwistedRingEquiv u f).1 w = P.weylSymAlgEquiv u (f.1 (u⁻¹ * w)) :=
  rfl

/-- Right translation and left Weyl-twisted translation commute on
`P.bruhatMomentGraph.gkmSubalgebra`. -/
theorem bruhatLeftTwisted_bruhatRightAct_comm (u v : P.weylGroup)
    (f : P.bruhatMomentGraph.gkmSubalgebra) :
    P.bruhatLeftTwistedRingEquiv u (P.bruhatRightActAlgEquiv v f) =
      P.bruhatRightActAlgEquiv v (P.bruhatLeftTwistedRingEquiv u f) := by
  apply Subtype.ext
  funext w
  simp [mul_assoc]

private theorem sub_reflection_mem_span_root' (i : ι) (m : M) :
    m - (P.reflection i).toLinearMap m ∈ R ∙ P.root i := by
  change m - P.reflection i m ∈ R ∙ P.root i
  rw [P.reflection_apply, sub_sub_cancel]
  exact Submodule.mem_span_singleton.mpr ⟨P.coroot' i m, rfl⟩

/-- Every twisted orbit tuple `w ↦ Sym_R(w)(p)` (`p ∈ Sym_R(M)`) satisfies the GKM congruences on
`P.bruhatMomentGraph`. -/
theorem isGKMCompatible_bruhatGlobalSection (p : SymmetricAlgebra R M) :
    P.bruhatMomentGraph.IsGKMCompatible (fun w ↦ P.weylSymAlgEquiv w p) := by
  rw [isGKMCompatible_bruhatMomentGraph_iff]
  intro i w
  let j : ι := P.weylGroupToPerm w⁻¹ i
  have hconj : weylGroup.ofIdx P j = w⁻¹ * weylGroup.ofIdx P i * w :=
    weylGroup.ofIdx_weylGroupToPerm_eq_conj P w⁻¹ i |>.trans (by simp)
  have hmul : weylGroup.ofIdx P i * w = w * weylGroup.ofIdx P j := by
    rw [hconj]
    group
  have hrefl_eq : P.weylSymAlgEquiv (weylGroup.ofIdx P j) p =
      SymmetricAlgebra.map R (P.reflection j).toLinearMap p := by
    have hmap : (P.weylSymAlgEquiv (weylGroup.ofIdx P j)).toAlgHom =
        SymmetricAlgebra.map R (P.reflection j).toLinearMap := by
      apply SymmetricAlgebra.algHom_ext
      ext m
      simp [weylSymAlgEquiv]
    exact DFunLike.congr_fun hmap p
  obtain ⟨q, hq⟩ := SymmetricAlgebra.ι_dvd_sub_map (P.sub_reflection_mem_span_root' j) p
  have hroot : w • P.root j = P.root i := by
    calc
      w • P.root (P.weylGroupToPerm w⁻¹ i) = w • (w⁻¹ • P.root i) := by
        rw [← P.weylGroup_apply_root]
      _ = P.root i := smul_inv_smul w (P.root i)
  refine ⟨P.weylSymAlgEquiv w q, ?_⟩
  calc
    P.weylSymAlgEquiv w p - P.weylSymAlgEquiv (weylGroup.ofIdx P i * w) p
      = P.weylSymAlgEquiv w (p - P.weylSymAlgEquiv (weylGroup.ofIdx P j) p) := by
        rw [hmul, weylSymAlgEquiv_mul, AlgEquiv.trans_apply, map_sub]
    _ = P.weylSymAlgEquiv w (p - SymmetricAlgebra.map R (P.reflection j).toLinearMap p) := by
        rw [hrefl_eq]
    _ = P.weylSymAlgEquiv w (SymmetricAlgebra.ι R M (P.root j) * q) := by rw [hq]
    _ = SymmetricAlgebra.ι R M (P.root i) * P.weylSymAlgEquiv w q := by
        rw [map_mul, weylSymAlgEquiv_ι, hroot]

/-- The Weyl-twisted global-section `R`-algebra embedding
`θ : Sym_R(M) →ₐ[R] P.bruhatMomentGraph.gkmSubalgebra` sending `p ↦ (w ↦ Sym_R(w)(p))`. -/
noncomputable def bruhatGlobalSectionAlgHom :
    SymmetricAlgebra R M →ₐ[R] P.bruhatMomentGraph.gkmSubalgebra where
  toFun p := ⟨fun w ↦ P.weylSymAlgEquiv w p, P.isGKMCompatible_bruhatGlobalSection p⟩
  map_one' := by apply Subtype.ext; funext w; simp
  map_mul' p q := by apply Subtype.ext; funext w; exact map_mul _ _ _
  map_zero' := by apply Subtype.ext; funext w; simp
  map_add' p q := by apply Subtype.ext; funext w; exact map_add _ _ _
  commutes' r := by apply Subtype.ext; funext w; exact (P.weylSymAlgEquiv w).commutes r

/-- Vertex evaluation of `RootPairing.bruhatGlobalSectionAlgHom`. -/
@[simp, grind =]
theorem coe_bruhatGlobalSectionAlgHom_apply (p : SymmetricAlgebra R M) (w : P.weylGroup) :
    (P.bruhatGlobalSectionAlgHom p).1 w = P.weylSymAlgEquiv w p :=
  rfl

/-- `P.bruhatGlobalSectionAlgHom` is injective (split by evaluating at `1 ∈ P.weylGroup`). -/
theorem bruhatGlobalSectionAlgHom_injective :
    Function.Injective P.bruhatGlobalSectionAlgHom := by
  intro p q hpq
  have h1 := congrFun (congrArg Subtype.val hpq) (1 : P.weylGroup)
  simpa using h1

/-- Right-translation equivariance `θ(Sym_R(u)(p)) = θ(p) ◁ u`. -/
theorem bruhatGlobalSectionAlgHom_symMap (u : P.weylGroup) (p : SymmetricAlgebra R M) :
    P.bruhatGlobalSectionAlgHom (P.weylSymAlgEquiv u p) =
      P.bruhatRightActAlgEquiv u (P.bruhatGlobalSectionAlgHom p) := by
  apply Subtype.ext
  funext w
  simp [weylSymAlgEquiv_mul]

/-- Left-twisted Weyl invariance `u ▷ θ(p) = θ(p)`. -/
@[simp]
theorem bruhatLeftTwistedRingEquiv_bruhatGlobalSectionAlgHom (u : P.weylGroup)
    (p : SymmetricAlgebra R M) :
    P.bruhatLeftTwistedRingEquiv u (P.bruhatGlobalSectionAlgHom p) =
      P.bruhatGlobalSectionAlgHom p := by
  apply Subtype.ext
  funext w
  change P.weylSymAlgEquiv u (P.weylSymAlgEquiv (u⁻¹ * w) p) = P.weylSymAlgEquiv w p
  rw [← AlgEquiv.trans_apply, ← weylSymAlgEquiv_mul, mul_inv_cancel_left]

/-- The canonical quotient morphism of moment graphs `𝒢_Br(P) → 𝒢_Br(P, H)` induced by
`QuotientGroup.mk : P.weylGroup → P.weylGroup ⧸ H`. -/
noncomputable def cosetProjHom (H : Subgroup P.weylGroup) :
    AlgebraicGeometry.MomentGraph.Hom P.bruhatMomentGraph (P.cosetMomentGraph H) where
  vertexMap := QuotientGroup.mk
  edgeMap e := (e.1, QuotientGroup.mk e.2)
  map_src _ := rfl
  map_tgt _ := rfl
  label_mem_span e := Submodule.mem_span_singleton_self (P.root e.1)

/-- The `Sym_R(M)`-subalgebra of right-`H`-invariant elements inside
`P.bruhatMomentGraph.gkmSubalgebra`. -/
noncomputable def bruhatRightFixedSubalgebra (H : Subgroup P.weylGroup) :
    Subalgebra (SymmetricAlgebra R M) P.bruhatMomentGraph.gkmSubalgebra where
  carrier := {f | ∀ h ∈ H, P.bruhatRightActAlgEquiv h f = f}
  mul_mem' hf hg h hh := by rw [map_mul, hf h hh, hg h hh]
  one_mem' _ _ := map_one _
  add_mem' hf hg h hh := by rw [map_add, hf h hh, hg h hh]
  zero_mem' _ _ := map_zero _
  algebraMap_mem' p h _ := (P.bruhatRightActAlgEquiv h).commutes p

/-- Explicit membership criterion for `RootPairing.bruhatRightFixedSubalgebra`. -/
@[grind =]
theorem mem_bruhatRightFixedSubalgebra_iff {H : Subgroup P.weylGroup}
    {f : P.bruhatMomentGraph.gkmSubalgebra} :
    f ∈ P.bruhatRightFixedSubalgebra H ↔
      ∀ (w : P.weylGroup) (h : P.weylGroup), h ∈ H → f.1 (w * h) = f.1 w := by
  refine ⟨fun hf w h hh ↦ congrFun (congrArg Subtype.val (hf h hh)) w, fun hf h hh ↦ ?_⟩
  apply Subtype.ext
  funext w
  exact hf w h hh

/-- Canonical `Sym_R(M)`-algebra isomorphism between the coset GKM algebra
`(P.cosetMomentGraph H).gkmSubalgebra` and the right-`H`-invariant subalgebra of
`P.bruhatMomentGraph.gkmSubalgebra`. -/
noncomputable def cosetGKMAlgEquivFixed (H : Subgroup P.weylGroup) :
    (P.cosetMomentGraph H).gkmSubalgebra ≃ₐ[SymmetricAlgebra R M]
      P.bruhatRightFixedSubalgebra H where
  toFun f :=
    ⟨AlgebraicGeometry.MomentGraph.comapAlgHom (P.cosetProjHom H) f,
      (P.mem_bruhatRightFixedSubalgebra_iff).mpr fun w h hh ↦ by
        have hmk : (QuotientGroup.mk (w * h) : P.weylGroup ⧸ H) = QuotientGroup.mk w :=
          QuotientGroup.eq.mpr (by
            change (w * h)⁻¹ * w ∈ H
            rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
            exact H.inv_mem hh)
        exact congrArg f.1 hmk⟩
  invFun f :=
    ⟨fun x ↦ Quotient.liftOn' x f.1.1 fun a b hab ↦ by
        have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
        have heq := (P.mem_bruhatRightFixedSubalgebra_iff.mp f.2) a (a⁻¹ * b) hmem
        simpa [mul_inv_cancel_left] using heq.symm,
      by
        rintro ⟨i, x⟩
        obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
        exact (P.isGKMCompatible_bruhatMomentGraph_iff f.1.1).mp f.1.2 i w⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Vertex evaluation of `RootPairing.cosetGKMAlgEquivFixed`. -/
@[simp]
theorem coe_cosetGKMAlgEquivFixed_apply (H : Subgroup P.weylGroup)
    (f : (P.cosetMomentGraph H).gkmSubalgebra) (w : P.weylGroup) :
    (P.cosetGKMAlgEquivFixed H f).1.1 w = f.1 (QuotientGroup.mk w) :=
  rfl

end BruhatMomentGraph

/-! ### Concrete rank-one (`A₁`, `sl₂`) GKM witnesses over `ℤ` -/

section RankOneWitness

/-- Concrete `[Nontrivial]` rank-one (`A₁`, `sl₂`) witness over `ℤ` on the weight lattice
`Fin 1 → ℤ`:
1. the weight lattice `Fin 1 → ℤ` is nontrivial;
2. for the simple root `α₀` (`α₀(0) = 2`), `SymmetricAlgebra.ι ℤ (Fin 1 → ℤ) α₀` is left-regular in
   `SymmetricAlgebra ℤ (Fin 1 → ℤ)`, so `(singleEdge ℤ α₀).gkmSubalgebra` admits a free rank-two
   `Sym_ℤ(Fin 1 → ℤ)`-basis while excluding `![1, 0]`;
3. on `(typeASimplyConnectedRootDatum 1).bruhatMomentGraph`, the twisted global section of the
   fundamental weight `ϖ₀ = fun _ ↦ 1` is non-constant (`θ(ι ϖ₀)(1) ≠ θ(ι ϖ₀)(s₀)`) and GKM
   compatible. -/
theorem typeAOne_bruhatMomentGraph_witness :
    let P₁ := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
    let i₀ := TauCeti.DynkinType.typeASimpleIndex 1 0
    let s₀ : P₁.weylGroup := weylGroup.ofIdx P₁ i₀
    let α₀ : Fin 1 → ℤ := P₁.root i₀
    let ϖ₀ : Fin 1 → ℤ := fun _ ↦ 1
    Nontrivial (Fin 1 → ℤ) ∧
      IsLeftRegular (SymmetricAlgebra.ι ℤ (Fin 1 → ℤ) α₀) ∧
      ¬ (AlgebraicGeometry.MomentGraph.singleEdge ℤ α₀).IsGKMCompatible (![1, 0]) ∧
      P₁.bruhatMomentGraph.IsGKMCompatible
        (P₁.bruhatGlobalSectionAlgHom (SymmetricAlgebra.ι ℤ (Fin 1 → ℤ) ϖ₀)).1 ∧
      (P₁.bruhatGlobalSectionAlgHom (SymmetricAlgebra.ι ℤ (Fin 1 → ℤ) ϖ₀)).1 1 ≠
        (P₁.bruhatGlobalSectionAlgHom (SymmetricAlgebra.ι ℤ (Fin 1 → ℤ) ϖ₀)).1 s₀ := by
  let P₁ := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
  let i₀ := TauCeti.DynkinType.typeASimpleIndex 1 0
  let s₀ : P₁.weylGroup := weylGroup.ofIdx P₁ i₀
  let α₀ : Fin 1 → ℤ := P₁.root i₀
  let ϖ₀ : Fin 1 → ℤ := fun _ ↦ 1
  have hα₀_apply : α₀ 0 = 2 := by
    change P₁.root i₀ 0 = 2
    rw [TauCeti.DynkinType.root_typeASimpleIndex]
    simp [CartanMatrix.A]
  have hα₀_ne : α₀ ≠ 0 := fun h ↦ by
    have h0 : α₀ 0 = 0 := congrFun h 0
    rw [hα₀_apply] at h0
    omega
  have hreg : IsLeftRegular (SymmetricAlgebra.ι ℤ (Fin 1 → ℤ) α₀) :=
    SymmetricAlgebra.isLeftRegular_ι hα₀_ne
  refine ⟨inferInstance, hreg,
    AlgebraicGeometry.MomentGraph.not_isGKMCompatible_singleEdge_indicator α₀,
    (P₁.bruhatGlobalSectionAlgHom (SymmetricAlgebra.ι ℤ (Fin 1 → ℤ) ϖ₀)).2, ?_⟩
  intro heq
  rw [coe_bruhatGlobalSectionAlgHom_apply, coe_bruhatGlobalSectionAlgHom_apply,
    weylSymAlgEquiv_one, AlgEquiv.coe_refl, id_eq, weylSymAlgEquiv_ι] at heq
  have hw_eq : ϖ₀ = s₀ • ϖ₀ := SymmetricAlgebra.ι_injective ℤ (Fin 1 → ℤ) heq
  have hval := congrFun hw_eq 0
  have hs₀_smul : (s₀ • ϖ₀) 0 = -1 := by
    change (P₁.reflection i₀ ϖ₀) 0 = -1
    rw [P₁.reflection_apply, Pi.sub_apply, Pi.smul_apply]
    change ϖ₀ 0 - P₁.coroot' i₀ ϖ₀ • α₀ 0 = -1
    rw [hα₀_apply]
    have hcor : P₁.coroot' i₀ ϖ₀ = 1 := by
      change P₁.toLinearMap ϖ₀ (P₁.coroot i₀) = 1
      rw [TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum,
        TauCeti.DynkinType.coroot_typeASimpleIndex, dotProduct_single, mul_one]
    rw [hcor]
    decide
  rw [hs₀_smul] at hval
  change (1 : ℤ) = -1 at hval
  omega

end RankOneWitness

end RootPairing
