module

public import PaperLib.Topology.Sheaves.GTopology.Homeomorph
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.Topology.GTopology.Restrict

import Mathlib.Algebra.Category.Ring.FilteredColimits

/-!
# G-Ringed Spaces, Slightly Finer Stalks, and Admissible Open Subspaces

Foundational category- and sheaf-theoretic infrastructure for $G$-ringed spaces over a commutative
ring $K$, independent of affinoid algebras. We establish stalk invariance along slightly finer
$G$-topologies (in particular, the finest slightly finer $G$-topology), define the category of
$G$-ringed spaces over $K$ with stalks, germs, global sections, and isomorphism constructors, and
construct admissible open subspaces together with their stalk isomorphisms and universal property.

## Main declarations

* `TauCeti.GTopology.SlightlyFiner.isIso_stalkPushforward`, `SlightlyFiner.stalkIso`,
  `SlightlyFiner.stalkRingEquiv`, `GTopology.isIso_finestSlightlyFinerId_stalkPushforward`,
  `GTopology.finestSlightlyFinerStalkIso`, `GTopology.finestSlightlyFinerStalkRingEquiv`
* `TauCeti.GRingedSpace`, `GRingedSpace.ringPresheaf`, `GRingedSpace.globalSections`,
  `GRingedSpace.stalk`, `GRingedSpace.germ`, `GRingedSpace.toStalk`,
  `GRingedSpace.exists_germ_eq`, `GRingedSpace.germ_eq_germ_iff`, `GRingedSpace.Hom`,
  `GRingedSpace.hom_ext`, `GRingedSpace.Hom.globalSectionsAlgHom`, `GRingedSpace.Hom.stalkMap`,
  `GRingedSpace.Hom.stalkAlgHom`, `GRingedSpace.homeomorphOfIso`,
  `GRingedSpace.globalSectionsAlgEquivOfIso`, `GRingedSpace.stalkAlgEquivOfIso`,
  `GRingedSpace.isoOfHomeomorph`
* `TauCeti.GRingedSpace.restrict`, `GRingedSpace.ofRestrict`,
  `GRingedSpace.stalkOfRestrictAlgEquiv`, `GRingedSpace.liftOfRestrict`,
  `GRingedSpace.liftOfRestrict_comp_ofRestrict`, `GRingedSpace.existsUnique_lift_ofRestrict`
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v v' w

/-! ### Section 1: Stalk Preservation Along Slightly Finer G-Topologies -/

namespace TauCeti.GTopology

section SlightlyFinerStalk
open _root_.TauCeti.GTopology.ContinuousMap

variable {X : Type u} {B : Type v} [SemilatticeInf B] [OrderTop B] {ι : B ↪o Set X}
  {B' : Type v'} [SemilatticeInf B'] [OrderTop B'] {ι' : B' ↪o Set X}
  {G : GTopology ι} {G' : GTopology ι'}

namespace SlightlyFiner

private lemma exists_basic_le (h : G'.SlightlyFiner G) {f : G'.ContinuousMap G}
    (hf : ∀ x, f x = x) (V : B') (x : X) (hx : x ∈ ι' V) :
    ∃ U : B, x ∈ ι U ∧ f.comapFunctor.obj U ≤ V := by
  obtain ⟨S, hS, hSG⟩ := h.exists_covers V
  obtain ⟨_, ⟨W, hWS, rfl⟩, hxW⟩ := (G'.union_eq hS).symm ▸ hx
  obtain ⟨U, hUW⟩ := hSG W hWS; refine ⟨U, hUW ▸ hxW, ?_⟩
  rw [comapFunctor_obj]
  exact (ι'.injective ((coe_comap_of_forall_eq hf U).trans hUW)).symm ▸ G'.subset hS W hWS

variable {f : G'.ContinuousMap G} (P : B'ᵒᵖ ⥤ CommRingCat.{w})
  [HasColimitsOfSize.{v, v} CommRingCat.{w}] [HasColimitsOfSize.{v', v'} CommRingCat.{w}]

/-- Along any slightly finer identity continuous map `f : G'.ContinuousMap G`, the direct-image
stalk pushforward of any commutative-ring presheaf `P` at any `x : X` is an isomorphism. -/
theorem isIso_stalkPushforward (h : G'.SlightlyFiner G) (hf : ∀ x, f x = x) (x : X) :
    IsIso (f.stalkPushforward P x) := by
  let coc : ∀ (V : B'), (G'.point x).fiber.obj V →
      (P.obj (op V) ⟶ (G.point (f x)).presheafFiber.obj (f.comapFunctor.op ⋙ P)) := fun V hV ↦
    let hex := h.exists_basic_le hf V x hV.down.down
    P.map (homOfLE hex.choose_spec.2).op ≫ (G.point (f x)).toPresheafFiber hex.choose
      (G.pointElement _ ((hf x).symm ▸ hex.choose_spec.1)) (f.comapFunctor.op ⋙ P)
  have hcoc : ∀ ⦃V₁ V₂ : B'⦄ (g : V₁ ⟶ V₂) (hV₁ : (G'.point x).fiber.obj V₁),
      P.map g.op ≫ coc V₁ hV₁ = coc V₂ ((G'.point x).fiber.map g hV₁) := fun V₁ V₂ g hV₁ ↦ by
    let hex₁ := h.exists_basic_le hf V₁ x hV₁.down.down
    let hex₂ := h.exists_basic_le hf V₂ x ((G'.point x).fiber.map g hV₁).down.down
    let U₁ := hex₁.choose; let U₂ := hex₂.choose
    have hU₁₂ : x ∈ ι (U₁ ⊓ U₂) := (G.map_inf U₁ U₂).symm ▸ ⟨hex₁.choose_spec.1, hex₂.choose_spec.1⟩
    have h1 := ((G.point (f x)).toPresheafFiber_w (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
      (G.pointElement _ ((hf x).symm ▸ hU₁₂)) (f.comapFunctor.op ⋙ P)).symm
    have h2 := ((G.point (f x)).toPresheafFiber_w (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
      (G.pointElement _ ((hf x).symm ▸ hU₁₂)) (f.comapFunctor.op ⋙ P)).symm
    rw [Subsingleton.elim ((G.point (f x)).fiber.map _ _)
      (G.pointElement _ ((hf x).symm ▸ hex₁.choose_spec.1))] at h1
    rw [Subsingleton.elim ((G.point (f x)).fiber.map _ _)
      (G.pointElement _ ((hf x).symm ▸ hex₂.choose_spec.1))] at h2
    dsimp only [coc]; rw [h1, h2]
    simp only [Functor.comp_map, Functor.op_map, ← Category.assoc, ← P.map_comp, ← op_comp]; congr 2
  refine ⟨⟨(G'.point x).presheafFiberDesc coc hcoc, ?_, ?_⟩⟩
  · apply (G.point (f x)).presheafFiber_hom_ext; intro U hU
    rw [Category.comp_id, toPresheafFiber_stalkPushforward_assoc,
      (G'.point x).toPresheafFiber_presheafFiberDesc _ _]
    let hex := h.exists_basic_le hf (f.comapFunctor.obj U) x
      (by simpa only [comapFunctor_obj, coe_comap, Set.mem_preimage] using hU.down.down)
    have hle : hex.choose ≤ U := (comap_le_comap_iff_of_forall_eq hf).mp
      (by simpa only [comapFunctor_obj] using hex.choose_spec.2)
    have hw := (G.point (f x)).toPresheafFiber_w (homOfLE hle)
      (G.pointElement _ ((hf x).symm ▸ hex.choose_spec.1)) (f.comapFunctor.op ⋙ P)
    rw [Subsingleton.elim ((G.point (f x)).fiber.map _ _) hU] at hw
    dsimp only [coc]; rw [← hw]
    exact congrArg (· ≫ _) (by
      simp only [Functor.comp_map, Functor.op_map]; congr 1)
  · apply (G'.point x).presheafFiber_hom_ext; intro V hV
    rw [Category.comp_id, (G'.point x).toPresheafFiber_presheafFiberDesc_assoc _ _]
    dsimp only [coc]; rw [Category.assoc, toPresheafFiber_stalkPushforward]
    let hex := h.exists_basic_le hf V x hV.down.down
    have hw := (G'.point x).toPresheafFiber_w (homOfLE hex.choose_spec.2) (G'.pointElement x
      (by simpa only [comapFunctor_obj, coe_comap, Set.mem_preimage, hf x] using
        hex.choose_spec.1)) P
    rwa [Subsingleton.elim ((G'.point x).fiber.map _ _) hV] at hw

/-- Canonical isomorphism in `CommRingCat.{w}` identifying the stalk of `f.comapFunctor.op ⋙ P`
at `x` with the stalk of `P` at `x` along a slightly finer identity continuous map `f`. -/
noncomputable def stalkIso (h : G'.SlightlyFiner G) (hf : ∀ x, f x = x) (x : X) :
    (G.point x).presheafFiber.obj (f.comapFunctor.op ⋙ P) ≅ (G'.point x).presheafFiber.obj P :=
  have := h.isIso_stalkPushforward P hf x
  (eqToIso (by rw [hf x])).trans (asIso (f.stalkPushforward P x))

/-- Definitional unfolding of `(h.stalkIso P hf x).hom`. -/
theorem stalkIso_def (h : G'.SlightlyFiner G) (hf : ∀ x, f x = x) (x : X) :
    (h.stalkIso P hf x).hom = eqToHom (by rw [hf x]) ≫ f.stalkPushforward P x := (rfl)

/-- Compatibility of `(h.stalkIso P hf x).hom` with the canonical maps into the stalks. -/
@[simp, grind =] theorem toPresheafFiber_stalkIso_hom (h : G'.SlightlyFiner G) (hf : ∀ x, f x = x)
    (x : X) (U : B) (hx : x ∈ ι U) :
    (G.point x).toPresheafFiber U (G.pointElement x hx) (f.comapFunctor.op ⋙ P) ≫
        (h.stalkIso P hf x).hom =
      (G'.point x).toPresheafFiber (f.comapFunctor.obj U) (G'.pointElement x
        (by simpa only [comapFunctor_obj, coe_comap, Set.mem_preimage, hf x] using hx)) P := by
  rw [stalkIso_def, ← Category.assoc, G.toPresheafFiber_congr (A := CommRingCat.{w})
    (P := f.comapFunctor.op ⋙ P) (Q := f.comapFunctor.op ⋙ P) (hf x).symm rfl rfl]
  simp only [eqToHom_refl, Category.id_comp, toPresheafFiber_stalkPushforward]

/-- Ring isomorphism identifying the stalk of `f.comapFunctor.op ⋙ P` at `x` with the stalk of
`P` at `x` along a slightly finer identity continuous map `f`. -/
noncomputable def stalkRingEquiv (h : G'.SlightlyFiner G) (hf : ∀ x, f x = x) (x : X) :
    ((G.point x).presheafFiber.obj (f.comapFunctor.op ⋙ P)).carrier ≃+*
      ((G'.point x).presheafFiber.obj P).carrier := (h.stalkIso P hf x).commRingCatIsoToRingEquiv

/-- Definitional unfolding of `h.stalkRingEquiv P hf x` via `h.stalkIso P hf x`. -/
theorem stalkRingEquiv_def (h : G'.SlightlyFiner G) (hf : ∀ x, f x = x) (x : X) :
    h.stalkRingEquiv P hf x = (h.stalkIso P hf x).commRingCatIsoToRingEquiv := (rfl)

/-- Action of `h.stalkRingEquiv P hf x` on a germ from `U`. -/
@[simp, grind =] theorem stalkRingEquiv_apply (h : G'.SlightlyFiner G) (hf : ∀ x, f x = x) (x : X)
    (U : B) (hx : x ∈ ι U) (s : P.obj (op (f.comapFunctor.obj U))) :
    h.stalkRingEquiv P hf x ((G.point x).toPresheafFiber U (G.pointElement x hx)
        (f.comapFunctor.op ⋙ P) s) =
      (G'.point x).toPresheafFiber (f.comapFunctor.obj U) (G'.pointElement x
        (by simpa only [comapFunctor_obj, coe_comap, Set.mem_preimage, hf x] using hx)) P s := by
  change (((G.point x).toPresheafFiber U (G.pointElement x hx) (f.comapFunctor.op ⋙ P)) ≫
    (h.stalkIso P hf x).hom) s = _; rw [h.toPresheafFiber_stalkIso_hom P hf x U hx]

/-- Action of `(h.stalkRingEquiv P hf x).symm` on a germ from `f.comapFunctor.obj U`. -/
@[simp, grind =] theorem stalkRingEquiv_symm_apply (h : G'.SlightlyFiner G) (hf : ∀ x, f x = x)
    (x : X) (U : B) (hx : x ∈ ι U) (s : P.obj (op (f.comapFunctor.obj U))) :
    (h.stalkRingEquiv P hf x).symm ((G'.point x).toPresheafFiber (f.comapFunctor.obj U)
        (G'.pointElement x (by simpa only [comapFunctor_obj, coe_comap, Set.mem_preimage, hf x]
          using hx)) P s) =
      (G.point x).toPresheafFiber U (G.pointElement x hx) (f.comapFunctor.op ⋙ P) s := by
  rw [← h.stalkRingEquiv_apply P hf x U hx s, RingEquiv.symm_apply_apply]

end SlightlyFiner

variable (G : GTopology ι) (P : (GeneratedOpens ι)ᵒᵖ ⥤ CommRingCat.{w})
  [HasColimitsOfSize.{u, u} CommRingCat.{w}] [HasColimitsOfSize.{v, v} CommRingCat.{w}]

/-- Along `G.finestSlightlyFinerId`, the direct-image stalk pushforward of `P` at `x` is an iso. -/
theorem isIso_finestSlightlyFinerId_stalkPushforward (x : X) :
    IsIso (G.finestSlightlyFinerId.stalkPushforward P x) :=
  G.slightlyFiner_finestSlightlyFiner.isIso_stalkPushforward P
    (fun _ ↦ by rw [coe_finestSlightlyFinerId, id]) x

/-- Canonical isomorphism in `CommRingCat.{w}` identifying the stalk of
`G.finestSlightlyFinerId.comapFunctor.op ⋙ P` at `x` with the stalk of `P` at `x`. -/
noncomputable def finestSlightlyFinerStalkIso (x : X) :
    (G.point x).presheafFiber.obj (G.finestSlightlyFinerId.comapFunctor.op ⋙ P) ≅
      (G.finestSlightlyFiner.point x).presheafFiber.obj P :=
  G.slightlyFiner_finestSlightlyFiner.stalkIso P (fun _ ↦ by rw [coe_finestSlightlyFinerId, id]) x

/-- Definitional unfolding of `G.finestSlightlyFinerStalkIso P x`. -/
theorem finestSlightlyFinerStalkIso_def (x : X) :
    G.finestSlightlyFinerStalkIso P x =
      G.slightlyFiner_finestSlightlyFiner.stalkIso P
        (fun _ ↦ by rw [coe_finestSlightlyFinerId, id]) x := (rfl)

/-- Ring isomorphism identifying the stalk of `G.finestSlightlyFinerId.comapFunctor.op ⋙ P` at `x`
with the stalk of `P` at `x`. -/
noncomputable def finestSlightlyFinerStalkRingEquiv (x : X) :
    ((G.point x).presheafFiber.obj (G.finestSlightlyFinerId.comapFunctor.op ⋙ P)).carrier ≃+*
      ((G.finestSlightlyFiner.point x).presheafFiber.obj P).carrier :=
  G.slightlyFiner_finestSlightlyFiner.stalkRingEquiv P
    (fun _ ↦ by rw [coe_finestSlightlyFinerId, id]) x

/-- Definitional unfolding of `G.finestSlightlyFinerStalkRingEquiv P x`. -/
theorem finestSlightlyFinerStalkRingEquiv_def (x : X) :
    G.finestSlightlyFinerStalkRingEquiv P x =
      (G.finestSlightlyFinerStalkIso P x).commRingCatIsoToRingEquiv := (rfl)

/-- Action of `G.finestSlightlyFinerStalkRingEquiv P x` on a germ from `U`. -/
@[simp, grind =] theorem finestSlightlyFinerStalkRingEquiv_apply (x : X) (U : B) (hx : x ∈ ι U)
    (s : P.obj (op (G.finestSlightlyFinerId.comapFunctor.obj U))) :
    G.finestSlightlyFinerStalkRingEquiv P x ((G.point x).toPresheafFiber U (G.pointElement x hx)
        (G.finestSlightlyFinerId.comapFunctor.op ⋙ P) s) =
      (G.finestSlightlyFiner.point x).toPresheafFiber (G.finestSlightlyFinerId.comapFunctor.obj U)
        (G.finestSlightlyFiner.pointElement x (by
          simpa only [comapFunctor_obj, coe_comap, Set.mem_preimage, coe_finestSlightlyFinerId,
            id] using hx)) P s :=
  G.slightlyFiner_finestSlightlyFiner.stalkRingEquiv_apply P
    (fun _ ↦ by rw [coe_finestSlightlyFinerId, id]) x U hx s

/-- Action of `(G.finestSlightlyFinerStalkRingEquiv P x).symm` on a germ from the preimage
of `U`. -/
@[simp, grind =] theorem finestSlightlyFinerStalkRingEquiv_symm_apply (x : X) (U : B) (hx : x ∈ ι U)
    (s : P.obj (op (G.finestSlightlyFinerId.comapFunctor.obj U))) :
    (G.finestSlightlyFinerStalkRingEquiv P x).symm ((G.finestSlightlyFiner.point x).toPresheafFiber
        (G.finestSlightlyFinerId.comapFunctor.obj U)
        (G.finestSlightlyFiner.pointElement x (by
          simpa only [comapFunctor_obj, coe_comap, Set.mem_preimage, coe_finestSlightlyFinerId,
            id] using hx)) P s) =
      (G.point x).toPresheafFiber U (G.pointElement x hx)
        (G.finestSlightlyFinerId.comapFunctor.op ⋙ P) s :=
  G.slightlyFiner_finestSlightlyFiner.stalkRingEquiv_symm_apply P
    (fun _ ↦ by rw [coe_finestSlightlyFinerId, id]) x U hx s

end SlightlyFinerStalk
end TauCeti.GTopology

/-! ### Section 2: G-Ringed Spaces over $K$ -/

namespace TauCeti

open GTopology GTopology.ContinuousMap

section GRingedSpace
variable (K : Type v) [CommRing K]

/-- A $G$-ringed space over a commutative ring $K$: a carrier set equipped with an order-embedded
bounded-above meet-semilattice of admissible opens, a saturated G-topology, and a structure sheaf
of commutative $K$-algebras on the associated Grothendieck site. -/
structure GRingedSpace where
  /-- The underlying set of points. -/
  carrier : Type u
  /-- The type of admissible opens. -/
  Opens : Type u
  /-- Meet-semilattice structure on admissible opens (finite intersections). -/
  [semilatticeInfOpens : SemilatticeInf Opens]
  /-- Top element representing the whole space. -/
  [orderTopOpens : OrderTop Opens]
  /-- Order embedding sending each admissible open to its underlying subset of `carrier`. -/
  opensEmbedding : Opens ↪o Set carrier
  /-- The G-topology of admissible covers on `Opens`. -/
  gTopology : GTopology opensEmbedding
  /-- Saturation (G0)–(G2) of the G-topology. -/
  saturated : gTopology.Saturated
  /-- The structure sheaf of commutative $K$-algebras on the G-site. -/
  sheaf : Sheaf gTopology.grothendieckTopology (CommAlgCat.{u} K)

attribute [instance] GRingedSpace.semilatticeInfOpens GRingedSpace.orderTopOpens

namespace GRingedSpace
variable {K}

/-- View a $G$-ringed space as its underlying type of points. -/
instance instCoeSort : CoeSort (GRingedSpace.{u, v} K) (Type u) := ⟨GRingedSpace.carrier⟩

section StalkAPI
variable (X : GRingedSpace.{u, v} K)

/-- The underlying presheaf of commutative rings on `X.Opens`. -/
@[expose] noncomputable def ringPresheaf : X.Opensᵒᵖ ⥤ CommRingCat.{u} :=
  X.sheaf.obj ⋙ forget₂ (CommAlgCat.{u} K) CommRingCat.{u}

/-- Definitional unfolding of `X.ringPresheaf`. -/
theorem ringPresheaf_def :
    X.ringPresheaf = X.sheaf.obj ⋙ forget₂ (CommAlgCat.{u} K) CommRingCat.{u} := (rfl)

/-- Global sections $\Gamma(X, \mathcal{O}_X) = \mathcal{O}_X(\top)$ as a $K$-algebra. -/
@[expose] noncomputable def globalSections : CommAlgCat.{u} K := X.sheaf.obj.obj (op ⊤)

/-- Definitional unfolding of `X.globalSections` as `X.sheaf.obj.obj (op ⊤)`. -/
theorem globalSections_def : X.globalSections = X.sheaf.obj.obj (op ⊤) := (rfl)

/-- The stalk $\mathcal{O}_{X, x}$ of a $G$-ringed space `X` at a point `x : X`. -/
@[expose] noncomputable def stalk (x : X) : CommRingCat.{u} :=
  (X.gTopology.point x).presheafFiber.obj X.ringPresheaf

/-- Definitional unfolding of `X.stalk x` as the presheaf fiber of `X.ringPresheaf` at `x`. -/
theorem stalk_def (x : X) :
    X.stalk x = (X.gTopology.point x).presheafFiber.obj X.ringPresheaf := (rfl)

/-- Every point of `X` belongs to the top admissible open `⊤`. -/
theorem mem_opensEmbedding_top (x : X) : x ∈ X.opensEmbedding (⊤ : X.Opens) := by
  rw [X.gTopology.map_top]; exact Set.mem_univ x

/-- Canonical $K$-algebra structure on `X.stalk x`, induced by the germ map from global sections. -/
noncomputable instance instAlgebraStalk (x : X) : Algebra K (X.stalk x) :=
  RingHom.toAlgebra (((X.gTopology.point x).toPresheafFiber ⊤
      (X.gTopology.pointElement x (X.mem_opensEmbedding_top x)) X.ringPresheaf).hom.comp
    (algebraMap K (X.sheaf.obj.obj (op ⊤))))

/-- The canonical $K$-algebra germ map $\mathcal{O}_X(U) \toₐ[K] \mathcal{O}_{X, x}$. -/
noncomputable def germ (U : X.Opens) (x : X) (hx : x ∈ X.opensEmbedding U) :
    (X.sheaf.obj.obj (op U) : Type u) →ₐ[K] X.stalk x where
  toRingHom := ((X.gTopology.point x).toPresheafFiber U
    (X.gTopology.pointElement x hx) X.ringPresheaf).hom
  commutes' c := by
    have hw := (X.gTopology.point x).toPresheafFiber_w_apply (homOfLE (le_top : U ≤ ⊤))
      (X.gTopology.pointElement x hx) X.ringPresheaf (algebraMap K (X.sheaf.obj.obj (op ⊤)) c)
    rw [Subsingleton.elim ((X.gTopology.point x).fiber.map _ _) _] at hw
    exact (congrArg _ ((X.sheaf.obj.map (homOfLE (le_top : U ≤ ⊤)).op).hom.commutes c)).symm.trans
      hw

/-- The underlying ring homomorphism of `X.germ U x hx` is the presheaf-fiber germ map. -/
theorem germ_def (U : X.Opens) (x : X) (hx : x ∈ X.opensEmbedding U) :
    (X.germ U x hx).toRingHom = ((X.gTopology.point x).toPresheafFiber U
      (X.gTopology.pointElement x hx) X.ringPresheaf).hom := (rfl)

/-- The canonical $K$-algebra germ map from global sections into `X.stalk x`. -/
@[expose] noncomputable def toStalk (x : X) : (X.sheaf.obj.obj (op ⊤) : Type u) →ₐ[K] X.stalk x :=
  X.germ ⊤ x (X.mem_opensEmbedding_top x)

/-- Definitional unfolding of `X.toStalk x` as the germ map from the top admissible open `⊤`. -/
theorem toStalk_def (x : X) : X.toStalk x = X.germ ⊤ x (X.mem_opensEmbedding_top x) := (rfl)

/-- Taking the germ of a restricted section along `U ≤ V` agrees with the germ over `V`. -/
@[simp, grind =] theorem germ_res {U V : X.Opens} (h : U ≤ V) (x : X)
    (hx : x ∈ X.opensEmbedding U) (s : X.sheaf.obj.obj (op V)) :
    X.germ U x hx (X.sheaf.obj.map (homOfLE h).op s) =
      X.germ V x (X.opensEmbedding.monotone h hx) s := by
  have hw := (X.gTopology.point x).toPresheafFiber_w_apply (homOfLE h)
    (X.gTopology.pointElement x hx) X.ringPresheaf s
  rwa [Subsingleton.elim ((X.gTopology.point x).fiber.map _ _) _] at hw

/-- Every element of `X.stalk x` is the germ of a section over an admissible open containing `x`. -/
theorem exists_germ_eq (x : X) (z : X.stalk x) :
    ∃ (U : X.Opens) (hx : x ∈ X.opensEmbedding U) (s : X.sheaf.obj.obj (op U)),
      X.germ U x hx s = z := by
  obtain ⟨U, hx, s, rfl⟩ :=
    X.gTopology.exists_toPresheafFiber_pointElement_eq (P := X.ringPresheaf) z
  exact ⟨U, hx, s, rfl⟩

/-- Two sections over admissible neighbourhoods of `x` have equal germs iff they agree on a common
smaller admissible neighbourhood of `x`. -/
theorem germ_eq_germ_iff {x : X} {U V : X.Opens}
    (hU : x ∈ X.opensEmbedding U) (hV : x ∈ X.opensEmbedding V)
    (s : X.sheaf.obj.obj (op U)) (t : X.sheaf.obj.obj (op V)) :
    X.germ U x hU s = X.germ V x hV t ↔
      ∃ (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V), x ∈ X.opensEmbedding W ∧
        X.sheaf.obj.map (homOfLE hWU).op s = X.sheaf.obj.map (homOfLE hWV).op t :=
  X.gTopology.toPresheafFiber_pointElement_eq_iff (P := X.ringPresheaf) hU hV s t

end StalkAPI

/-- A morphism of $G$-ringed spaces over $K$: a continuous map of G-topologies and a comorphism of
structure sheaves of commutative $K$-algebras. -/
@[ext]
structure Hom (X Y : GRingedSpace.{u, v} K) where
  /-- The underlying continuous map of G-topologies. -/
  base : X.gTopology.ContinuousMap Y.gTopology
  /-- The comorphism $\mathcal{O}_Y \to f_* \mathcal{O}_X$ of $K$-algebra presheaves. -/
  c : Y.sheaf.obj ⟶ base.comapFunctor.op ⋙ X.sheaf.obj

/-- Homogeneous extensionality for morphisms of $G$-ringed spaces. -/
theorem hom_ext {X Y : GRingedSpace.{u, v} K} {f g : Hom X Y} (hbase : f.base = g.base)
    (hc : f.c ≫ eqToHom (by rw [hbase]) = g.c) : f = g := by
  cases f; cases g; dsimp at hbase hc; subst hbase; simpa using hc

/-- Equal morphisms of $G$-ringed spaces have equal comorphisms up to transport along their equal
underlying continuous maps. -/
theorem hom_c_eq_of_eq {X Y : GRingedSpace.{u, v} K} {f g : Hom X Y} (h : f = g) :
    f.c ≫ eqToHom (by rw [h]) = g.c := by subst h; simp

/-- Category structure on $G$-ringed spaces over $K$. -/
instance instCategory : Category (GRingedSpace.{u, v} K) where
  Hom := Hom
  id X := { base := GTopology.ContinuousMap.id X.gTopology,
            c := eqToHom (by rw [comapFunctor_id]; rfl) }
  comp {X Y Z} f g :=
    { base := g.base.comp f.base
      c := g.c ≫ Functor.whiskerLeft g.base.comapFunctor.op f.c ≫
        (Functor.associator g.base.comapFunctor.op f.base.comapFunctor.op X.sheaf.obj).inv ≫
        eqToHom (by rw [comapFunctor_comp]; rfl) }
  id_comp {X Y} f := by
    apply hom_ext (comp_id f.base); have hid := comapFunctor_id (G := X.gTopology)
    have hc : (f.base.comp (GTopology.ContinuousMap.id X.gTopology)).comapFunctor =
        f.base.comapFunctor ⋙ 𝟭 X.Opens := by rw [comapFunctor_comp, hid]
    dsimp only; generalize_proofs h1 h2 h3; revert h1 h2 h3; rw [hid, hc]; intros; ext : 2; simp
  comp_id {X Y} f := by
    apply hom_ext (id_comp f.base); have hid := comapFunctor_id (G := Y.gTopology)
    have hc : ((GTopology.ContinuousMap.id Y.gTopology).comp f.base).comapFunctor =
        𝟭 Y.Opens ⋙ f.base.comapFunctor := by rw [comapFunctor_comp, hid]
    dsimp only; generalize_proofs h1 h2 h3; revert h1 h2 h3; rw [hid, hc]; intros; ext : 2; simp
  assoc {W X Y Z} f g h := by
    apply hom_ext (comp_assoc h.base g.base f.base).symm
    have hfg := comapFunctor_comp g.base f.base; have hhg := comapFunctor_comp h.base g.base
    have h12 : ((h.base.comp g.base).comp f.base).comapFunctor =
        (h.base.comapFunctor ⋙ g.base.comapFunctor) ⋙ f.base.comapFunctor := by
      rw [comapFunctor_comp, hhg]
    have h23 : (h.base.comp (g.base.comp f.base)).comapFunctor =
        h.base.comapFunctor ⋙ (g.base.comapFunctor ⋙ f.base.comapFunctor) := by
      rw [comapFunctor_comp, hfg]
    dsimp only; generalize_proofs h1 h2 h3 h4 h5; revert h1 h2 h3 h4 h5
    rw [hfg, hhg, h12, h23]; intros; ext : 2; simp

/-- The underlying continuous map of the identity morphism `𝟙 X` is the identity map. -/
@[simp, grind =] theorem id_base (X : GRingedSpace.{u, v} K) :
    (𝟙 X : X ⟶ X).base = GTopology.ContinuousMap.id X.gTopology := (rfl)

/-- The underlying continuous map of a composite `f ≫ g` is `g.base.comp f.base`. -/
@[simp, grind =] theorem comp_base {X Y Z : GRingedSpace.{u, v} K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).base = g.base.comp f.base := (rfl)

/-- The comorphism of the identity morphism `𝟙 X` is the canonical transport `eqToHom`. -/
@[simp] theorem id_c (X : GRingedSpace.{u, v} K) :
    (𝟙 X : X ⟶ X).c = eqToHom (by rw [id_base, comapFunctor_id]; rfl) := (rfl)

/-- The comorphism of a composite morphism `f ≫ g` of $G$-ringed spaces. -/
@[simp] theorem comp_c {X Y Z : GRingedSpace.{u, v} K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).c = g.c ≫ Functor.whiskerLeft g.base.comapFunctor.op f.c ≫
      (Functor.associator g.base.comapFunctor.op f.base.comapFunctor.op X.sheaf.obj).inv ≫
      eqToHom (by rw [comp_base, comapFunctor_comp]; rfl) := (rfl)

/-- Componentwise formula for the comorphism of a composite morphism `f ≫ g` of $G$-ringed
spaces. -/
theorem comp_c_app {X Y Z : GRingedSpace.{u, v} K} (f : X ⟶ Y) (g : Y ⟶ Z) (V : Z.Opensᵒᵖ) :
    (f ≫ g).c.app V = g.c.app V ≫ f.c.app (g.base.comapFunctor.op.obj V) ≫
      eqToHom (by simp only [Functor.comp_obj, Functor.op_obj, comp_base, comapFunctor_obj,
        comap_comp, Function.comp_apply]) := by
  rw [comp_c]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    eqToHom_app, Category.id_comp]

private lemma germ_eqToHom_obj {X : GRingedSpace.{u, v} K} {U V : X.Opens} (h : U = V) (x : X)
    (hx : x ∈ X.opensEmbedding U) (s : X.sheaf.obj.obj (op U)) :
    X.germ V x (h ▸ hx) ((eqToHom (by rw [h]) :
      X.sheaf.obj.obj (op U) ⟶ X.sheaf.obj.obj (op V)) s) = X.germ U x hx s := by subst h; rfl

private lemma stalk_eqToHom_germ {X : GRingedSpace.{u, v} K} {x y : X} (h : x = y) (U : X.Opens)
    (hx : x ∈ X.opensEmbedding U) (s : X.sheaf.obj.obj (op U)) :
    (eqToHom (by rw [h]) : X.stalk x ⟶ X.stalk y) (X.germ U x hx s) = X.germ U y (h ▸ hx) s := by
  subst h; rfl

namespace Hom
variable {X Y Z : GRingedSpace.{u, v} K}

/-- The $K$-algebra homomorphism on global sections induced by a morphism `f : X ⟶ Y`. -/
noncomputable def globalSectionsAlgHom (f : X ⟶ Y) :
    (Y.sheaf.obj.obj (op ⊤) : Type u) →ₐ[K] (X.sheaf.obj.obj (op ⊤) : Type u) :=
  (f.c.app (op ⊤) ≫ eqToHom (by rw [Functor.comp_obj, Functor.op_obj,
    comapFunctor_obj, f.base.comap_top])).hom

/-- Definitional unfolding of `f.globalSectionsAlgHom`. -/
theorem globalSectionsAlgHom_def (f : X ⟶ Y) :
    f.globalSectionsAlgHom = (f.c.app (op ⊤) ≫ eqToHom (by rw [Functor.comp_obj, Functor.op_obj,
      comapFunctor_obj, f.base.comap_top])).hom := (rfl)

/-- The identity morphism induces the identity $K$-algebra homomorphism on global sections. -/
@[simp, grind =] theorem globalSectionsAlgHom_id (X : GRingedSpace.{u, v} K) :
    (𝟙 X : X ⟶ X).globalSectionsAlgHom = AlgHom.id K _ :=
  congrArg CommAlgCat.Hom.hom (show ((𝟙 X : X ⟶ X).c.app (op ⊤) ≫
      (eqToHom (by simp) : _ ⟶ X.sheaf.obj.obj (op ⊤))) = 𝟙 _ by
    rw [id_c, eqToHom_app, eqToHom_trans, eqToHom_refl])

/-- Global-section pullback is contravariantly functorial under composition. -/
@[simp, grind =] theorem globalSectionsAlgHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).globalSectionsAlgHom = f.globalSectionsAlgHom.comp g.globalSectionsAlgHom := by
  have hnat := eqToHom_naturality (fun U : Y.Opensᵒᵖ ↦ f.c.app U)
    (show g.base.comapFunctor.op.obj (op (⊤ : Z.Opens)) = op (⊤ : Y.Opens) by
      simp only [Functor.op_obj, comapFunctor_obj, g.base.comap_top])
  exact congrArg CommAlgCat.Hom.hom (show ((f ≫ g).c.app (op ⊤) ≫
      (eqToHom (by simp) : _ ⟶ X.sheaf.obj.obj (op ⊤))) =
      (g.c.app (op ⊤) ≫ (eqToHom (by simp) : _ ⟶ Y.sheaf.obj.obj (op ⊤))) ≫
        (f.c.app (op ⊤) ≫ (eqToHom (by simp) : _ ⟶ X.sheaf.obj.obj (op ⊤))) by
    rw [comp_c_app, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans]; congr 1
    simpa only [Category.assoc, eqToHom_trans] using
      congrArg (· ≫ (eqToHom (by simp) : _ ⟶ X.sheaf.obj.obj (op ⊤))) hnat)

/-- The induced stalk morphism $f^\sharp_x : \mathcal{O}_{Y, f(x)} \to \mathcal{O}_{X, x}$ in
`CommRingCat.{u}`. -/
@[expose] noncomputable def stalkMap (f : X ⟶ Y) (x : X) : Y.stalk (f.base x) ⟶ X.stalk x :=
  f.base.stalkMap (Functor.whiskerRight f.c (forget₂ (CommAlgCat.{u} K) CommRingCat.{u})) x

/-- Definitional unfolding of `f.stalkMap x`. -/
theorem stalkMap_def (f : X ⟶ Y) (x : X) :
    f.stalkMap x =
      f.base.stalkMap (Functor.whiskerRight f.c (forget₂ (CommAlgCat.{u} K) CommRingCat.{u})) x :=
  (rfl)

/-- Action of `f.stalkMap x` on the germ of a section `s` over `V`. -/
@[simp, grind =] theorem stalkMap_germ (f : X ⟶ Y) (x : X) (V : Y.Opens)
    (hx : f.base x ∈ Y.opensEmbedding V) (s : Y.sheaf.obj.obj (op V)) :
    f.stalkMap x (Y.germ V (f.base x) hx s) = X.germ (f.base.comapFunctor.obj V) x
      (by rw [comapFunctor_obj, f.base.coe_comap]; exact hx) (f.c.app (op V) s) := by
  have hst := f.base.toPresheafFiber_stalkMap (P := X.ringPresheaf) (Q := Y.ringPresheaf)
    (Functor.whiskerRight f.c (forget₂ (CommAlgCat.{u} K) CommRingCat.{u})) x V
    (Y.gTopology.pointElement (f.base x) hx)
  have h := ConcreteCategory.congr_hom hst s
  simp only [Functor.whiskerRight_app] at h
  exact h.trans (congrArg
    (fun p ↦ (X.gTopology.point x).toPresheafFiber (f.base.comapFunctor.obj V) p
      X.ringPresheaf (f.c.app (op V) s)) (Subsingleton.elim _ _))

/-- Compatibility of `f.stalkMap x` with `toStalk` and `f.globalSectionsAlgHom`. -/
@[simp, grind =] theorem stalkMap_toStalk (f : X ⟶ Y) (x : X) (s : Y.sheaf.obj.obj (op ⊤)) :
    f.stalkMap x (Y.toStalk (f.base x) s) = X.toStalk x (f.globalSectionsAlgHom s) := by
  rw [toStalk_def, toStalk_def, stalkMap_germ, globalSectionsAlgHom_def]
  have htop : f.base.comapFunctor.obj ⊤ = ⊤ := by rw [comapFunctor_obj, f.base.comap_top]
  exact (germ_eqToHom_obj htop x (by rw [htop]; exact X.mem_opensEmbedding_top x) _).symm

/-- The induced $K$-algebra homomorphism on stalks $f^\sharp_x : \mathcal{O}_{Y, f(x)} \toₐ[K]
\mathcal{O}_{X, x}$. -/
noncomputable def stalkAlgHom (f : X ⟶ Y) (x : X) : Y.stalk (f.base x) →ₐ[K] X.stalk x where
  toRingHom := (f.stalkMap x).hom
  commutes' c := by
    rw [← (Y.toStalk (f.base x)).commutes c, ← (X.toStalk x).commutes c,
      ← f.globalSectionsAlgHom.commutes c]; exact f.stalkMap_toStalk x _

/-- The underlying ring homomorphism of `f.stalkAlgHom x` is `(f.stalkMap x).hom`. -/
theorem stalkAlgHom_def (f : X ⟶ Y) (x : X) : (f.stalkAlgHom x).toRingHom = (f.stalkMap x).hom :=
  (rfl)

/-- Action of `f.stalkAlgHom x` on the germ of a section `s` over `V`. -/
@[simp, grind =] theorem stalkAlgHom_germ (f : X ⟶ Y) (x : X) (V : Y.Opens)
    (hx : f.base x ∈ Y.opensEmbedding V) (s : Y.sheaf.obj.obj (op V)) :
    f.stalkAlgHom x (Y.germ V (f.base x) hx s) = X.germ (f.base.comapFunctor.obj V) x
      (by rw [comapFunctor_obj, f.base.coe_comap]; exact hx) (f.c.app (op V) s) :=
  f.stalkMap_germ x V hx s

/-- Compatibility of `f.stalkAlgHom x` with `toStalk` and `f.globalSectionsAlgHom`. -/
@[simp, grind =] theorem stalkAlgHom_toStalk (f : X ⟶ Y) (x : X) (s : Y.sheaf.obj.obj (op ⊤)) :
    f.stalkAlgHom x (Y.toStalk (f.base x) s) = X.toStalk x (f.globalSectionsAlgHom s) :=
  f.stalkMap_toStalk x s

/-- The stalk morphism of the identity `𝟙 X` at `x` is the canonical transport `eqToHom`. -/
@[simp] theorem stalkMap_id (X : GRingedSpace.{u, v} K) (x : X) :
    (𝟙 X : X ⟶ X).stalkMap x = eqToHom (by rw [id_base, coe_id, id_eq]) := by
  apply CommRingCat.hom_ext; ext z
  obtain ⟨U, hx, s, rfl⟩ := X.exists_germ_eq ((𝟙 X : X ⟶ X).base x) z
  have hU : (𝟙 X : X ⟶ X).base.comapFunctor.obj U = U := by simp
  rw [stalkMap_germ, stalk_eqToHom_germ (show (𝟙 X : X ⟶ X).base x = x by simp), id_c, eqToHom_app]
  have hres := germ_eqToHom_obj hU x (by simpa [hU] using hx) ((eqToHom (by rw [hU]) :
    X.sheaf.obj.obj (op U) ⟶ X.sheaf.obj.obj (op ((𝟙 X : X ⟶ X).base.comapFunctor.obj U))) s)
  rw [← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl] at hres; exact hres.symm

/-- Contravariant functoriality of `stalkMap` under composition `f ≫ g`. -/
@[simp] theorem stalkMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).stalkMap x = eqToHom (by rw [comp_base, coe_comp, Function.comp_apply]) ≫
      g.stalkMap (f.base x) ≫ f.stalkMap x := by
  apply CommRingCat.hom_ext; ext z
  obtain ⟨U, hx, s, rfl⟩ := Z.exists_germ_eq ((f ≫ g).base x) z
  have hpt : (f ≫ g).base x = g.base (f.base x) := by simp
  change (f ≫ g).stalkMap x (Z.germ U ((f ≫ g).base x) hx s) =
    f.stalkMap x (g.stalkMap (f.base x) ((eqToHom (by rw [hpt]) :
      Z.stalk ((f ≫ g).base x) ⟶ Z.stalk (g.base (f.base x))) (Z.germ U ((f ≫ g).base x) hx s)))
  rw [stalk_eqToHom_germ hpt, stalkMap_germ, stalkMap_germ, stalkMap_germ, comp_c_app]
  simp only [ConcreteCategory.comp_apply]
  exact germ_eqToHom_obj (show f.base.comapFunctor.obj (g.base.comapFunctor.obj U) =
      (f ≫ g).base.comapFunctor.obj U by simp) x
    (by simp only [comapFunctor_obj, coe_comap, Set.mem_preimage]; exact hpt ▸ hx) _

/-- Pointwise action of `(𝟙 X).stalkAlgHom x` is the canonical transport `eqToHom`. -/
@[simp, grind =] theorem stalkAlgHom_id_apply (X : GRingedSpace.{u, v} K) (x : X)
    (z : X.stalk ((𝟙 X : X ⟶ X).base x)) :
    (𝟙 X : X ⟶ X).stalkAlgHom x z =
      (eqToHom (by rw [id_base, coe_id, id_eq]) : X.stalk ((𝟙 X : X ⟶ X).base x) ⟶ X.stalk x) z :=
  by change (𝟙 X : X ⟶ X).stalkMap x z = _; rw [stalkMap_id]

/-- Pointwise contravariant functoriality of `stalkAlgHom` under composition `f ≫ g`. -/
@[simp, grind =] theorem stalkAlgHom_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (z : Z.stalk ((f ≫ g).base x)) :
    (f ≫ g).stalkAlgHom x z = f.stalkAlgHom x (g.stalkAlgHom (f.base x)
      ((eqToHom (by rw [comp_base, coe_comp, Function.comp_apply]) :
        Z.stalk ((f ≫ g).base x) ⟶ Z.stalk (g.base (f.base x))) z)) := by
  change (f ≫ g).stalkMap x z = _; rw [stalkMap_comp]; rfl

end Hom

section IsoAPI
variable {X Y : GRingedSpace.{u, v} K}

/-- The G-topology homeomorphism induced by an isomorphism `e : X ≅ Y` of $G$-ringed spaces. -/
def homeomorphOfIso (e : X ≅ Y) : PaperLib.GTopology.Homeomorph X.gTopology Y.gTopology where
  toContinuousMap := e.hom.base
  invContinuousMap := e.inv.base
  left_inv x := by
    simpa only [comp_base, id_base, coe_comp, Function.comp_apply, coe_id, id_eq] using
      congrArg (fun f : X ⟶ X ↦ f.base x) e.hom_inv_id
  right_inv y := by
    simpa only [comp_base, id_base, coe_comp, Function.comp_apply, coe_id, id_eq] using
      congrArg (fun f : Y ⟶ Y ↦ f.base y) e.inv_hom_id

/-- Forward action of `homeomorphOfIso e` is `e.hom.base`. -/
@[simp, grind =] theorem homeomorphOfIso_apply (e : X ≅ Y) (x : X) :
    homeomorphOfIso e x = e.hom.base x := (rfl)

/-- Inverse action of `homeomorphOfIso e` is `e.inv.base`. -/
@[simp, grind =] theorem homeomorphOfIso_symm_apply (e : X ≅ Y) (y : Y) :
    (homeomorphOfIso e).symm y = e.inv.base y := by
  rw [← PaperLib.GTopology.Homeomorph.invContinuousMap_apply]; rfl

/-- The $K$-algebra isomorphism on global sections induced by an isomorphism `e : X ≅ Y`. -/
noncomputable def globalSectionsAlgEquivOfIso (e : X ≅ Y) :
    (Y.sheaf.obj.obj (op ⊤) : Type u) ≃ₐ[K] (X.sheaf.obj.obj (op ⊤) : Type u) :=
  AlgEquiv.ofAlgHom e.hom.globalSectionsAlgHom e.inv.globalSectionsAlgHom
    (by rw [← Hom.globalSectionsAlgHom_comp, e.hom_inv_id, Hom.globalSectionsAlgHom_id])
    (by rw [← Hom.globalSectionsAlgHom_comp, e.inv_hom_id, Hom.globalSectionsAlgHom_id])

/-- Forward action of `globalSectionsAlgEquivOfIso e` is `e.hom.globalSectionsAlgHom`. -/
@[simp, grind =] theorem globalSectionsAlgEquivOfIso_apply (e : X ≅ Y)
    (s : Y.sheaf.obj.obj (op ⊤)) : globalSectionsAlgEquivOfIso e s = e.hom.globalSectionsAlgHom s :=
  (rfl)

/-- Inverse action of `globalSectionsAlgEquivOfIso e` is `e.inv.globalSectionsAlgHom`. -/
@[simp, grind =] theorem globalSectionsAlgEquivOfIso_symm_apply (e : X ≅ Y)
    (s : X.sheaf.obj.obj (op ⊤)) :
    (globalSectionsAlgEquivOfIso e).symm s = e.inv.globalSectionsAlgHom s := (rfl)

/-- Functorial factorization of the stalk morphism of a composite `f ≫ g = h`, transporting the
stalk at `w = g.base (f.base x)` along both equalities. -/
theorem stalkMap_comp_eq {W : GRingedSpace.{u, v} K} {f : X ⟶ Y} {g : Y ⟶ W} {h : X ⟶ W}
    (hfg : f ≫ g = h) (x : X) (w : W) (hw : g.base (f.base x) = w) :
    (eqToHom (by rw [← hfg, comp_base, coe_comp, Function.comp_apply, hw]) :
        W.stalk w ⟶ W.stalk (h.base x)) ≫ h.stalkMap x =
      (eqToHom (by rw [hw]) : W.stalk w ⟶ W.stalk (g.base (f.base x))) ≫
        g.stalkMap (f.base x) ≫ f.stalkMap x := by
  subst hfg; rw [Hom.stalkMap_comp, eqToHom_trans_assoc]

private lemma stalkMap_comp_eq_id {f : X ⟶ Y} {g : Y ⟶ X} (hfg : f ≫ g = 𝟙 X) (x : X)
    (hpt : g.base (f.base x) = x) :
    (eqToHom (by rw [hpt]) : X.stalk x ⟶ X.stalk (g.base (f.base x))) ≫
      g.stalkMap (f.base x) ≫ f.stalkMap x = 𝟙 (X.stalk x) := by
  rw [← stalkMap_comp_eq hfg x x hpt, Hom.stalkMap_id, eqToHom_trans, eqToHom_refl]

/-- The $K$-algebra isomorphism on stalks $\mathcal{O}_{Y, e(x)} \simeqₐ[K] \mathcal{O}_{X, x}$
induced by an isomorphism `e : X ≅ Y` of $G$-ringed spaces. -/
noncomputable def stalkAlgEquivOfIso (e : X ≅ Y) (x : X) : Y.stalk (e.hom.base x) ≃ₐ[K] X.stalk x :=
  have hleft : e.inv.base (e.hom.base x) = x := (homeomorphOfIso e).left_inv x
  have htr : e.hom.stalkMap x ≫
      (eqToHom (by rw [hleft]) : X.stalk x ⟶ X.stalk (e.inv.base (e.hom.base x))) =
      eqToHom (by rw [hleft]) ≫ e.hom.stalkMap (e.inv.base (e.hom.base x)) := by
    generalize_proofs p1 p2; revert p1 p2
    generalize e.inv.base (e.hom.base x) = y at hleft ⊢; subst hleft; intros; simp
  have hright : e.hom.base (e.inv.base (e.hom.base x)) = e.hom.base x :=
    (homeomorphOfIso e).right_inv (e.hom.base x)
  let bwdM : X.stalk x ⟶ Y.stalk (e.hom.base x) :=
    (eqToHom (by rw [hleft]) : X.stalk x ⟶ X.stalk (e.inv.base (e.hom.base x))) ≫
      e.inv.stalkMap (e.hom.base x)
  have hrl : ∀ z : X.stalk x, e.hom.stalkAlgHom x (bwdM z) = z := fun z ↦
    ConcreteCategory.congr_hom (stalkMap_comp_eq_id e.hom_inv_id x hleft) z
  have hlr : ∀ z : Y.stalk (e.hom.base x), bwdM (e.hom.stalkAlgHom x z) = z := fun z ↦ by
    have hcomp : e.hom.stalkMap x ≫ bwdM = 𝟙 (Y.stalk (e.hom.base x)) := by
      dsimp only [bwdM]; rw [← Category.assoc, htr, Category.assoc]
      exact stalkMap_comp_eq_id e.inv_hom_id (e.hom.base x) hright
    exact ConcreteCategory.congr_hom hcomp z
  AlgEquiv.ofAlgHom (e.hom.stalkAlgHom x)
    { toRingHom := bwdM.hom
      commutes' := fun c ↦ by rw [← (e.hom.stalkAlgHom x).commutes c]; exact hlr _ }
    (AlgHom.ext hrl) (AlgHom.ext hlr)

/-- Forward action of `stalkAlgEquivOfIso e x` is `e.hom.stalkAlgHom x`. -/
@[simp, grind =] theorem stalkAlgEquivOfIso_apply (e : X ≅ Y) (x : X)
    (z : Y.stalk (e.hom.base x)) : stalkAlgEquivOfIso e x z = e.hom.stalkAlgHom x z := (rfl)

/-- Inverse action of `stalkAlgEquivOfIso e x` via `e.inv.stalkAlgHom` and transport. -/
@[simp, grind =] theorem stalkAlgEquivOfIso_symm_apply (e : X ≅ Y) (x : X) (z : X.stalk x) :
    (stalkAlgEquivOfIso e x).symm z = e.inv.stalkAlgHom (e.hom.base x)
      ((eqToHom (by
          rw [← homeomorphOfIso_apply e, ← homeomorphOfIso_symm_apply e,
            PaperLib.GTopology.Homeomorph.symm_apply_apply]) :
        X.stalk x ⟶ X.stalk (e.inv.base (e.hom.base x))) z) := (rfl)

/-- Construct an isomorphism `X ≅ Y` in `GRingedSpace K` from a G-topology homeomorphism
`h : PaperLib.GTopology.Homeomorph X.gTopology Y.gTopology` and a sheaf isomorphism
`e : Y.sheaf.obj ≅ h.toContinuousMap.comapFunctor.op ⋙ X.sheaf.obj`. -/
@[expose] noncomputable def isoOfHomeomorph
    (h : PaperLib.GTopology.Homeomorph X.gTopology Y.gTopology)
    (e : Y.sheaf.obj ≅ h.toContinuousMap.comapFunctor.op ⋙ X.sheaf.obj) : X ≅ Y where
  hom := { base := h.toContinuousMap, c := e.hom }
  inv :=
    { base := h.invContinuousMap
      c := eqToHom (show X.sheaf.obj =
            h.invContinuousMap.comapFunctor.op ⋙ h.toContinuousMap.comapFunctor.op ⋙ X.sheaf.obj by
            change (𝟭 X.Opens).op ⋙ X.sheaf.obj =
              (h.invContinuousMap.comapFunctor ⋙ h.toContinuousMap.comapFunctor).op ⋙ X.sheaf.obj
            rw [← comapFunctor_comp, h.invContinuousMap_comp_toContinuousMap, comapFunctor_id]) ≫
          Functor.whiskerLeft h.invContinuousMap.comapFunctor.op e.inv }
  hom_inv_id := by
    apply hom_ext h.invContinuousMap_comp_toContinuousMap; ext ⟨U⟩ : 2
    rw [NatTrans.comp_app, comp_c_app, id_c, eqToHom_app, eqToHom_app]
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, eqToHom_app, Category.assoc]
    rw [← Category.assoc (e.inv.app _), Iso.inv_hom_id_app,
      Category.id_comp, eqToHom_trans, eqToHom_trans]
  inv_hom_id := by
    apply hom_ext h.toContinuousMap_comp_invContinuousMap; ext ⟨V⟩ : 2
    rw [NatTrans.comp_app, comp_c_app, id_c, eqToHom_app, eqToHom_app]
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, eqToHom_app, Category.assoc]
    have hV : h.invContinuousMap.comapFunctor.op.obj
        (h.toContinuousMap.comapFunctor.op.obj (op V)) = op V := by
      simp only [Functor.op_obj, comapFunctor_obj]
      have h' := h.comapOrderIso.symm_apply_apply V
      rw [PaperLib.GTopology.Homeomorph.comapOrderIso_symm_apply,
        PaperLib.GTopology.Homeomorph.comapOrderIso_apply] at h'
      exact congrArg op h'
    have hV' : Y.sheaf.obj.obj (op V) =
        ((GTopology.ContinuousMap.id Y.gTopology).comapFunctor.op ⋙ Y.sheaf.obj).obj (op V) := by
      simp
    have hgoal : e.hom.app (op V) ≫
        (eqToHom (congrArg (h.toContinuousMap.comapFunctor.op ⋙ X.sheaf.obj).obj hV).symm ≫
          e.inv.app (h.invContinuousMap.comapFunctor.op.obj
            (h.toContinuousMap.comapFunctor.op.obj (op V))) ≫
          eqToHom (congrArg Y.sheaf.obj.obj hV)) ≫ eqToHom hV' = eqToHom hV' := by
      rw [eqToHom_naturality (fun W : Y.Opensᵒᵖ ↦ e.inv.app W) hV, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, ← Category.assoc, Iso.hom_inv_id_app,
        Category.id_comp]
    simpa only [eqToHom_trans, Category.assoc] using hgoal

/-- The underlying continuous map of `(isoOfHomeomorph h e).hom` is `h.toContinuousMap`. -/
@[simp, grind =] theorem isoOfHomeomorph_hom_base
    (h : PaperLib.GTopology.Homeomorph X.gTopology Y.gTopology)
    (e : Y.sheaf.obj ≅ h.toContinuousMap.comapFunctor.op ⋙ X.sheaf.obj) :
    (isoOfHomeomorph h e).hom.base = h.toContinuousMap := (rfl)

/-- The comorphism of `(isoOfHomeomorph h e).hom` is `e.hom`. -/
@[simp, grind =] theorem isoOfHomeomorph_hom_c
    (h : PaperLib.GTopology.Homeomorph X.gTopology Y.gTopology)
    (e : Y.sheaf.obj ≅ h.toContinuousMap.comapFunctor.op ⋙ X.sheaf.obj) :
    (isoOfHomeomorph h e).hom.c = e.hom := (rfl)

/-- The underlying continuous map of `(isoOfHomeomorph h e).inv` is `h.invContinuousMap`. -/
@[simp, grind =] theorem isoOfHomeomorph_inv_base
    (h : PaperLib.GTopology.Homeomorph X.gTopology Y.gTopology)
    (e : Y.sheaf.obj ≅ h.toContinuousMap.comapFunctor.op ⋙ X.sheaf.obj) :
    (isoOfHomeomorph h e).inv.base = h.invContinuousMap := (rfl)

end IsoAPI

/-! ### Section 3: Admissible Open Subspaces -/

section Restrict
variable (X : GRingedSpace.{u, v} K) (U : X.Opens)

/-- The admissible open subspace `X.restrict U` of a $G$-ringed space `X` on an admissible open
`U : X.Opens`, equipped with the induced G-topology and restricted structure sheaf. -/
noncomputable abbrev restrict : GRingedSpace.{u, v} K where
  carrier := X.opensEmbedding U
  Opens := Set.Iic U
  opensEmbedding := restrictEmbedding X.opensEmbedding U
  gTopology := X.gTopology.restrict U
  saturated := X.saturated.restrict U
  sheaf := ((iicFunctor U).sheafPushforwardContinuous (CommAlgCat.{u} K)
    (X.gTopology.restrict U).grothendieckTopology X.gTopology.grothendieckTopology).obj X.sheaf

/-- Membership of `x` in an admissible open `V ≤ U` of `X.restrict U` implies membership of
`x.1` in `V.1` in `X`. -/
theorem mem_opensEmbedding_of_restrict {X : GRingedSpace.{u, v} K} {U : X.Opens}
    {x : X.opensEmbedding U} {V : Set.Iic U} (hx : x ∈ (X.restrict U).opensEmbedding V) :
    x.1 ∈ X.opensEmbedding V.1 :=
  Set.mem_preimage.mp
    ((Set.ext_iff.mp (restrictEmbedding_apply (ι := X.opensEmbedding) U V) x).mp hx)

/-- Pulling back an admissible open `V : X.Opens` along `X.gTopology.restrictInclusion U` yields
an admissible open below `V`. -/
theorem restrictInclusion_comap_val_le (V : X.Opens) :
    ((X.gTopology.restrictInclusion U).comapFunctor.obj V).1 ≤ V := by
  rw [comapFunctor_obj, coe_restrictInclusion_comap]; exact inf_le_left

private lemma restrictInclusion_comap_of_mem {U : X.Opens} (V : Set.Iic U) :
    (X.gTopology.restrictInclusion U).comapFunctor.obj V.1 = V :=
  Subtype.ext (by rw [comapFunctor_obj, coe_restrictInclusion_comap, inf_eq_left.mpr V.2])

/-- The canonical inclusion morphism `X.ofRestrict U : X.restrict U ⟶ X`. -/
@[expose] noncomputable def ofRestrict : X.restrict U ⟶ X where
  base := X.gTopology.restrictInclusion U
  c :=
    { app := fun V ↦ X.sheaf.obj.map (homOfLE (X.restrictInclusion_comap_val_le U V.unop)).op
      naturality := fun {V W} f ↦ by
        change X.sheaf.obj.map f ≫ X.sheaf.obj.map (homOfLE _).op =
          X.sheaf.obj.map (homOfLE _).op ≫
            X.sheaf.obj.map ((iicFunctor U).map ((X.gTopology.restrictInclusion U).comapFunctor.map
              f.unop)).op
        rw [← X.sheaf.obj.map_comp, ← X.sheaf.obj.map_comp]; congr 1 }

/-- The underlying continuous map of `X.ofRestrict U` is `X.gTopology.restrictInclusion U`. -/
@[simp, grind =] theorem ofRestrict_base :
    (X.ofRestrict U).base = X.gTopology.restrictInclusion U := (rfl)

/-- The comorphism of `X.ofRestrict U` on `V` is restriction along `V ⊓ U ≤ V`. -/
@[simp, grind =] theorem ofRestrict_c_app (V : X.Opens) :
    (X.ofRestrict U).c.app (op V) =
      X.sheaf.obj.map (homOfLE (X.restrictInclusion_comap_val_le U V)).op := (rfl)

private noncomputable def stalkOfRestrictInv (x : X.opensEmbedding U) :
    (X.restrict U).stalk x ⟶ X.stalk x.1 :=
  ((X.restrict U).gTopology.point x).presheafFiberDesc
    (fun V hV ↦ (X.gTopology.point x.1).toPresheafFiber V.1
      (X.gTopology.pointElement x.1 (mem_opensEmbedding_of_restrict hV.down.down)) X.ringPresheaf)
    (fun {_ _} g hV₁ ↦ by
      have hw := (X.gTopology.point x.1).toPresheafFiber_w (homOfLE (Subtype.coe_le_coe.mpr
        (leOfHom g))) (X.gTopology.pointElement x.1 (mem_opensEmbedding_of_restrict hV₁.down.down))
        X.ringPresheaf
      rwa [Subsingleton.elim ((X.gTopology.point x.1).fiber.map _ _) _] at hw)

private lemma stalkOfRestrictInv_germ (x : X.opensEmbedding U) (V : Set.Iic U)
    (hx : x ∈ (X.restrict U).opensEmbedding V) (s : (X.restrict U).sheaf.obj.obj (op V)) :
    X.stalkOfRestrictInv U x ((X.restrict U).germ V x hx s) =
      X.germ V.1 x.1 (mem_opensEmbedding_of_restrict hx) s :=
  congrArg (fun k : (X.restrict U).ringPresheaf.obj (op V) ⟶ X.stalk x.1 ↦ k s)
    (((X.restrict U).gTopology.point x).toPresheafFiber_presheafFiberDesc _ _ V
      ((X.restrict U).gTopology.pointElement x hx))

/-- Canonical $K$-algebra isomorphism $\mathcal{O}_{X, x} \simeqₐ[K] \mathcal{O}_{U, x}$ on stalks
for any admissible open `U` and point `x ∈ U`. -/
noncomputable def stalkOfRestrictAlgEquiv (x : X.opensEmbedding U) :
    X.stalk x.1 ≃ₐ[K] (X.restrict U).stalk x :=
  have hpt : (X.ofRestrict U).base x = x.1 := by rw [ofRestrict_base, coe_restrictInclusion]
  let fwd : X.stalk x.1 →ₐ[K] (X.restrict U).stalk x :=
    { toRingHom := ((eqToHom (by rw [hpt]) : X.stalk x.1 ⟶ X.stalk ((X.ofRestrict U).base x)) ≫
        (X.ofRestrict U).stalkMap x).hom
      commutes' := fun c ↦ by
        rw [← (X.toStalk x.1).commutes c]
        change (X.ofRestrict U).stalkAlgHom x ((eqToHom (by rw [hpt]) :
          X.stalk x.1 ⟶ X.stalk ((X.ofRestrict U).base x))
          (X.germ ⊤ x.1 (X.mem_opensEmbedding_top x.1) (algebraMap K _ c))) = _
        rw [stalk_eqToHom_germ hpt.symm]
        exact (congrArg ((X.ofRestrict U).stalkAlgHom x)
          ((X.toStalk ((X.ofRestrict U).base x)).commutes c)).trans
            (((X.ofRestrict U).stalkAlgHom x).commutes c) }
  have hleft : ∀ z : X.stalk x.1, (X.stalkOfRestrictInv U x).hom (fwd z) = z := fun z ↦ by
    obtain ⟨V, hx, s, rfl⟩ := X.exists_germ_eq x.1 z
    change (X.stalkOfRestrictInv U x) ((X.ofRestrict U).stalkMap x ((eqToHom (by rw [hpt]) :
      X.stalk x.1 ⟶ X.stalk ((X.ofRestrict U).base x)) (X.germ V x.1 hx s))) = X.germ V x.1 hx s
    rw [stalk_eqToHom_germ hpt.symm, Hom.stalkMap_germ]
    exact (X.stalkOfRestrictInv_germ U x ((X.ofRestrict U).base.comapFunctor.obj V)
      (by rw [comapFunctor_obj, (X.ofRestrict U).base.coe_comap, Set.mem_preimage, hpt]; exact hx)
      ((X.ofRestrict U).c.app (op V) s)).trans
        (X.germ_res (X.restrictInclusion_comap_val_le U V) x.1 _ s)
  have hright : ∀ z : (X.restrict U).stalk x, fwd ((X.stalkOfRestrictInv U x).hom z) = z :=
    fun z ↦ by
      obtain ⟨V, hx, s, rfl⟩ := (X.restrict U).exists_germ_eq x z
      let s' : X.sheaf.obj.obj (op V.1) := s
      change (X.ofRestrict U).stalkMap x ((eqToHom (by rw [hpt]) :
        X.stalk x.1 ⟶ X.stalk ((X.ofRestrict U).base x)) (X.stalkOfRestrictInv U x
          ((X.restrict U).germ V x hx s'))) = (X.restrict U).germ V x hx s'
      rw [X.stalkOfRestrictInv_germ U x V hx s', stalk_eqToHom_germ hpt.symm, Hom.stalkMap_germ,
        ofRestrict_c_app]
      have hEq := X.restrictInclusion_comap_of_mem V
      exact (X.restrict U).germ_res (le_of_eq hEq) x (by rw [hEq]; exact hx) s
  AlgEquiv.ofAlgHom fwd
    { toRingHom := (X.stalkOfRestrictInv U x).hom
      commutes' := fun c ↦ by rw [← fwd.commutes c]; exact hleft _ }
    (AlgHom.ext hright) (AlgHom.ext hleft)

/-- Action of `X.stalkOfRestrictAlgEquiv U x` on the germ of a section `s` over `V`. -/
@[simp, grind =] theorem stalkOfRestrictAlgEquiv_germ (x : X.opensEmbedding U) (V : X.Opens)
    (hx : x.1 ∈ X.opensEmbedding V) (s : X.sheaf.obj.obj (op V)) :
    X.stalkOfRestrictAlgEquiv U x (X.germ V x.1 hx s) =
      (X.restrict U).germ ((X.gTopology.restrictInclusion U).comapFunctor.obj V) x
        (by rw [comapFunctor_obj, restrictEmbedding_apply, coe_restrictInclusion_comap,
          X.gTopology.map_inf]; exact ⟨hx, x.2⟩)
        (X.sheaf.obj.map (homOfLE (X.restrictInclusion_comap_val_le U V)).op s) := by
  have hpt : (X.ofRestrict U).base x = x.1 := by rw [ofRestrict_base, coe_restrictInclusion]
  change (X.ofRestrict U).stalkMap x ((eqToHom (by rw [hpt]) :
    X.stalk x.1 ⟶ X.stalk ((X.ofRestrict U).base x)) (X.germ V x.1 hx s)) = _
  rw [stalk_eqToHom_germ hpt.symm, Hom.stalkMap_germ, ofRestrict_c_app]; rfl

/-- Action of `(X.stalkOfRestrictAlgEquiv U x).symm` on a germ over an open `V ≤ U`. -/
@[simp, grind =] theorem stalkOfRestrictAlgEquiv_symm_germ (x : X.opensEmbedding U)
    (V : Set.Iic U) (hx : x ∈ (X.restrict U).opensEmbedding V)
    (s : (X.restrict U).sheaf.obj.obj (op V)) :
    (X.stalkOfRestrictAlgEquiv U x).symm ((X.restrict U).germ V x hx s) =
      X.germ V.1 x.1 (mem_opensEmbedding_of_restrict hx) s :=
  X.stalkOfRestrictInv_germ U x V hx s

/-- The stalk $K$-algebra homomorphism induced by `X.ofRestrict U` agrees with
`X.stalkOfRestrictAlgEquiv U x` after transporting along `(X.ofRestrict U).base x = x.1`. -/
theorem ofRestrict_stalkAlgHom_eq (x : X.opensEmbedding U)
    (hpt : (X.ofRestrict U).base x = x.1) (a : X.stalk ((X.ofRestrict U).base x)) :
    (X.ofRestrict U).stalkAlgHom x a = X.stalkOfRestrictAlgEquiv U x
      ((eqToHom (by rw [hpt]) : X.stalk ((X.ofRestrict U).base x) ⟶ X.stalk x.1) a) := by
  obtain ⟨V, hx, s, rfl⟩ := X.exists_germ_eq ((X.ofRestrict U).base x) a
  rw [stalk_eqToHom_germ hpt, stalkOfRestrictAlgEquiv_germ, Hom.stalkAlgHom_germ, ofRestrict_c_app]
  rfl

/-- Universal factorization of a morphism `g : Z ⟶ X` landing in `X.opensEmbedding U` through
`X.ofRestrict U : X.restrict U ⟶ X`. -/
@[expose] noncomputable def liftOfRestrict {Z : GRingedSpace.{u, v} K} (g : Z ⟶ X)
    (hg : ∀ z : Z, g.base z ∈ X.opensEmbedding U) : Z ⟶ X.restrict U where
  base := g.base.codRestrict hg
  c :=
    { app := fun V ↦ g.c.app (op V.unop.1) ≫ eqToHom (show
        Z.sheaf.obj.obj (op (g.base.comapFunctor.obj V.unop.1)) =
          Z.sheaf.obj.obj (op ((g.base.codRestrict hg).comapFunctor.obj V.unop)) by
        simp only [comapFunctor_obj, codRestrict_comap])
      naturality := fun {V W} f ↦ by
        have h1 : g.base.comapFunctor.obj W.unop.1 =
            (g.base.codRestrict hg).comapFunctor.obj W.unop := by
          simp only [comapFunctor_obj, codRestrict_comap]
        have h2 : g.base.comapFunctor.obj V.unop.1 =
            (g.base.codRestrict hg).comapFunctor.obj V.unop := by
          simp only [comapFunctor_obj, codRestrict_comap]
        have hnat' := congrArg (· ≫ (eqToHom (by rw [h1]) :
          Z.sheaf.obj.obj (op (g.base.comapFunctor.obj W.unop.1)) ⟶
            Z.sheaf.obj.obj (op ((g.base.codRestrict hg).comapFunctor.obj W.unop))))
          (g.c.naturality (homOfLE (Subtype.coe_le_coe.mpr (leOfHom f.unop))).op)
        change X.sheaf.obj.map (homOfLE _).op ≫ (g.c.app (op W.unop.1) ≫ eqToHom _) =
          (g.c.app (op V.unop.1) ≫ eqToHom _) ≫ Z.sheaf.obj.map (homOfLE _).op
        rw [← Category.assoc, hnat', Category.assoc, Category.assoc]
        refine congrArg (g.c.app (op V.unop.1) ≫ ·) ?_
        dsimp only [Functor.comp_map]
        rw [← eqToHom_map Z.sheaf.obj (congrArg op h1),
          ← eqToHom_map Z.sheaf.obj (congrArg op h2), ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ (Subsingleton.elim _ _) }

/-- The underlying continuous map of `X.liftOfRestrict U g hg` is `g.base.codRestrict hg`. -/
@[simp, grind =] theorem liftOfRestrict_base {Z : GRingedSpace.{u, v} K} (g : Z ⟶ X)
    (hg : ∀ z : Z, g.base z ∈ X.opensEmbedding U) :
    (X.liftOfRestrict U g hg).base = g.base.codRestrict hg := (rfl)

/-- Component formula for the comorphism of `X.liftOfRestrict U g hg` at `V ≤ U`. -/
@[simp, grind =] theorem liftOfRestrict_c_app {Z : GRingedSpace.{u, v} K} (g : Z ⟶ X)
    (hg : ∀ z : Z, g.base z ∈ X.opensEmbedding U) (V : Set.Iic U) :
    (X.liftOfRestrict U g hg).c.app (op V) = g.c.app (op V.1) ≫ eqToHom (show
      Z.sheaf.obj.obj (op (g.base.comapFunctor.obj V.1)) =
        Z.sheaf.obj.obj (op ((g.base.codRestrict hg).comapFunctor.obj V)) by
      simp only [comapFunctor_obj, codRestrict_comap]) := (rfl)

/-- Composing `liftOfRestrict` with `ofRestrict` recovers the original morphism `g`. -/
@[simp, grind =] theorem liftOfRestrict_comp_ofRestrict {Z : GRingedSpace.{u, v} K} (g : Z ⟶ X)
    (hg : ∀ z : Z, g.base z ∈ X.opensEmbedding U) :
    X.liftOfRestrict U g hg ≫ X.ofRestrict U = g := by
  apply hom_ext (restrictInclusion_comp_codRestrict g.base hg); ext ⟨V⟩ : 2
  rw [NatTrans.comp_app, comp_c_app, eqToHom_app, Category.assoc, Category.assoc, eqToHom_trans]
  have hle := X.restrictInclusion_comap_val_le U V
  have hEq : g.base.comapFunctor.obj ((X.gTopology.restrictInclusion U).comapFunctor.obj V).1 =
      g.base.comapFunctor.obj V := Z.opensEmbedding.injective (by
    simp only [comapFunctor_obj, g.base.coe_comap, coe_restrictInclusion_comap, X.gTopology.map_inf]
    ext z; simp [hg z])
  have hmap : (g.base.comapFunctor.op ⋙ Z.sheaf.obj).map (homOfLE hle).op =
      eqToHom (by simp only [Functor.comp_obj, Functor.op_obj, hEq]) := by
    simp only [Functor.comp_map, Functor.op_map, unop_op]
    rw [Subsingleton.elim (g.base.comapFunctor.map (homOfLE hle).op.unop).op
      (eqToHom (by rw [hEq])), eqToHom_map]
  have hnat' := congrArg (· ≫ (eqToHom (by rw [hEq]) :
    Z.sheaf.obj.obj (op (g.base.comapFunctor.obj _)) ⟶
      Z.sheaf.obj.obj (op (g.base.comapFunctor.obj V)))) (g.c.naturality (homOfLE hle).op)
  simp only [Category.assoc, hmap, eqToHom_trans, eqToHom_refl, Category.comp_id] at hnat'
  change X.sheaf.obj.map (homOfLE hle).op ≫
      (g.c.app (op ((X.gTopology.restrictInclusion U).comapFunctor.obj V).1) ≫
        (eqToHom (by simp only [comapFunctor_obj, codRestrict_comap]) :
          Z.sheaf.obj.obj (op (g.base.comapFunctor.obj
              ((X.gTopology.restrictInclusion U).comapFunctor.obj V).1)) ⟶
            Z.sheaf.obj.obj (op ((g.base.codRestrict hg).comapFunctor.obj
              ((X.gTopology.restrictInclusion U).comapFunctor.obj V))))) ≫
      (eqToHom (by rw [comapFunctor_obj, codRestrict_comap, ← comapFunctor_obj, hEq]) :
        Z.sheaf.obj.obj (op ((g.base.codRestrict hg).comapFunctor.obj
            ((X.gTopology.restrictInclusion U).comapFunctor.obj V))) ⟶
          Z.sheaf.obj.obj (op (g.base.comapFunctor.obj V))) = g.c.app (op V)
  rw [Category.assoc, eqToHom_trans]; exact hnat'

/-- Universal property of an admissible open subspace `X.restrict U`: any morphism `g : Z ⟶ X`
whose set-theoretic image lies in `X.opensEmbedding U` factors uniquely through `X.ofRestrict U`. -/
theorem existsUnique_lift_ofRestrict {Z : GRingedSpace.{u, v} K} (g : Z ⟶ X)
    (hg : ∀ z : Z, g.base z ∈ X.opensEmbedding U) :
    ∃! h : Z ⟶ X.restrict U, h ≫ X.ofRestrict U = g := by
  refine ⟨X.liftOfRestrict U g hg, X.liftOfRestrict_comp_ofRestrict U g hg, fun h hh ↦ ?_⟩
  have hbase : h.base = (X.liftOfRestrict U g hg).base := by
    rw [liftOfRestrict_base, ← codRestrict_restrictInclusion_comp h.base]
    have hb : (X.gTopology.restrictInclusion U).comp h.base = g.base := congrArg Hom.base hh
    exact GTopology.ContinuousMap.ext fun z ↦
      Subtype.ext (by rw [coe_codRestrict_apply, coe_codRestrict_apply, hb])
  apply hom_ext hbase; ext ⟨V⟩ : 2
  have hVI : (X.ofRestrict U).base.comapFunctor.obj V.1 = V := X.restrictInclusion_comap_of_mem V
  have hVop : (X.ofRestrict U).base.comapFunctor.op.obj (op V.1) = op V := congrArg op hVI
  have hcV := NatTrans.congr_app (hom_c_eq_of_eq hh) (op V.1)
  rw [NatTrans.comp_app, comp_c_app, eqToHom_app, Category.assoc, Category.assoc, eqToHom_trans]
    at hcV
  have hmap : (X.ofRestrict U).c.app (op V.1) =
      eqToHom (congrArg (X.restrict U).sheaf.obj.obj hVop.symm) := by
    rw [ofRestrict_c_app, Subsingleton.elim (homOfLE (X.restrictInclusion_comap_val_le U V.1)).op
      (eqToHom (by rw [← ofRestrict_base, congrArg Subtype.val hVI])), eqToHom_map]; rfl
  have hcV1 : (eqToHom (congrArg (X.restrict U).sheaf.obj.obj hVop.symm) ≫
      h.c.app ((X.ofRestrict U).base.comapFunctor.op.obj (op V.1))) ≫
        eqToHom (show (h.base.comapFunctor.op ⋙ Z.sheaf.obj).obj
            ((X.ofRestrict U).base.comapFunctor.op.obj (op V.1)) =
            (g.base.comapFunctor.op ⋙ Z.sheaf.obj).obj (op V.1) by
          rw [hVop, hbase]; simp only [Functor.comp_obj, Functor.op_obj, liftOfRestrict_base,
            comapFunctor_obj, codRestrict_comap]) = g.c.app (op V.1) := by
    rw [Category.assoc, ← hmap]; exact hcV
  rw [(eqToHom_naturality (fun W : (Set.Iic U)ᵒᵖ ↦ h.c.app W) hVop.symm).symm,
    Category.assoc, eqToHom_trans] at hcV1
  have hcV' := congrArg (· ≫ eqToHom (show (g.base.comapFunctor.op ⋙ Z.sheaf.obj).obj (op V.1) =
      ((X.liftOfRestrict U g hg).base.comapFunctor.op ⋙ Z.sheaf.obj).obj (op V) by
    simp only [Functor.comp_obj, Functor.op_obj, liftOfRestrict_base,
      comapFunctor_obj, codRestrict_comap])) hcV1
  rw [Category.assoc, eqToHom_trans] at hcV'
  rw [NatTrans.comp_app, eqToHom_app, liftOfRestrict_c_app]; exact hcV'

end Restrict
end GRingedSpace
end GRingedSpace
end TauCeti
