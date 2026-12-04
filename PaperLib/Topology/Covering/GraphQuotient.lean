module

public import PaperLib.AlgebraicTopology.LocalCoefficient.CoveringBridge.QuotientCovering
public import PaperLib.Analysis.MetricGraph.Metric
public import PaperLib.Combinatorics.SimpleGraph.SemiEdgeGraph.Covering
public import PaperLib.Topology.Covering.Degree
public import PaperLib.Topology.GeometricManifolds.MetricCompleteness
public import TauCeti.Topology.Covering.Quotient

import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# Quotient-Covering Subgroup Towers, Metric Graph Orbit Quotients, and Degree-Sum Coverings

This module develops three complementary facets of covering theory for group quotients and graphs:

1. **General quotient-covering subgroup towers and monodromy functoriality**
   (`IsQuotientCoveringMap`): for a quotient covering map `qG : E → BG` by `G` factoring through
   an intermediate quotient covering map `qH : E → BH` by a subgroup `H ≤ G`, the induced map
   `p : BH → BG` is a covering map (`isCoveringMap_subgroupQuotientTower`), its fibers identify
   canonically with the coset space `G ⧸ H` (`subgroupQuotientTowerFiberEquiv`), giving degree
   `H.index` (`degree_subgroupQuotientTower`) and finite-cover status under `[H.FiniteIndex]`
   (`isFiniteCover_subgroupQuotientTower`), and the quotient-covering monodromy homomorphisms and
   isomorphisms intertwine along `FundamentalGroup.map` via `H.subtype`
   (`monodromyGroupHom_comp_tower`, `monodromyGroupMulEquiv_comp_tower`).
2. **Combinatorial actions and metric graph orbit quotients** (`MetricGraph`): for a group `Γ`
   acting combinatorially on a rayless metric multigraph `G : MetricGraph V BEdge Empty`
   (`MetricGraph.CombAction`), each group element acts by a global metric isometry on `G.Point`
   (`CombAction.isometryEquiv`), and the combinatorial quotient `G.orbitQuotient Γ` inherits a
   natural metric projection `orbitQuotientMk Γ : G.Point → (G.orbitQuotient Γ).Point`. When `Γ`
   acts freely on vertices and `G` has edge lengths bounded below by `ℓ₀ > 0`, non-identity
   elements displace every point by at least `ℓ₀ / 3` (`CombAction.le_dist_smul_of_ne_one`),
   segment walks lift preserving length (`exists_segWalk_lift_orbitQuotientMk`), `orbitQuotientMk`
   realizes the infimal-orbit metric, admits uniform local isometry radius `ℓ₀ / 12`
   (`hasUniformLocalIsometryRadius_orbitQuotientMk`), is a covering and quotient covering map
   (`isCoveringMap_orbitQuotientMk`, `isQuotientCoveringMap_orbitQuotientMk`), and every subgroup
   `H ≤ Γ` induces an intermediate covering tower `G.orbitQuotient H → G.orbitQuotient Γ`
   (`isCoveringMap_orbitQuotientTowerMap`, `isFiniteCover_orbitQuotientTowerMap`,
   `monodromyGroupHom_orbitQuotientTowerMap`, `monodromyGroupMulEquiv_orbitQuotientTowerMap`).
3. **Average-degree locally-injective coverings of generalized graphs** (`PaperLib.SemiEdgeGraph`):
   a vertex-surjective, locally dart-injective morphism `(f, g) : G₁ → G₂` into a finite
   `d`-regular generalized graph satisfying the global dart-count bound `|V₁| * d ≤ |D₁|` forces
   `G₁` to be `d`-regular and promotes `(f, g)` to a `PaperLib.SemiEdgeGraph.CoveringMap G₁ G₂`
   (`PaperLib.SemiEdgeGraph.coveringMapOfInjOnDartSetOfCardLe`), illustrated by a $2$-sheeted
   covering from the $2$-regular dipole to the $1$-loop bouquet
   (`PaperLib.SemiEdgeGraph.dipoleTwoCoveringBouquet`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsQuotientCoveringMap.monodromyGroupHom_of_smul_eq`,
  `IsQuotientCoveringMap.isCoveringMap_subgroupQuotientTower`,
  `IsQuotientCoveringMap.subgroupQuotientTowerFiberEquiv`,
  `IsQuotientCoveringMap.degree_subgroupQuotientTower`,
  `IsQuotientCoveringMap.isFiniteCover_subgroupQuotientTower`,
  `IsQuotientCoveringMap.monodromyGroupHom_comp_tower`,
  `IsQuotientCoveringMap.monodromyGroupMulEquiv_comp_tower`
- `MetricGraph.CombAction`, `MetricGraph.pointMulAction`, `MetricGraph.orbitQuotient`,
  `MetricGraph.orbitQuotientMk`, `MetricGraph.CombAction.le_dist_smul_of_ne_one`,
  `MetricGraph.dist_orbitQuotientMk_eq_iInf`,
  `MetricGraph.hasUniformLocalIsometryRadius_orbitQuotientMk`,
  `MetricGraph.isCoveringMap_orbitQuotientMk`, `MetricGraph.isQuotientCoveringMap_orbitQuotientMk`,
  `MetricGraph.orbitQuotientTowerMap`, `MetricGraph.isCoveringMap_orbitQuotientTowerMap`,
  `MetricGraph.isFiniteCover_orbitQuotientTowerMap`,
  `MetricGraph.monodromyGroupHom_orbitQuotientTowerMap`,
  `MetricGraph.monodromyGroupMulEquiv_orbitQuotientTowerMap`
- `PaperLib.SemiEdgeGraph.degree_eq_of_injOn_dartSet_of_card_le`,
  `PaperLib.SemiEdgeGraph.coveringMapOfInjOnDartSetOfCardLe`,
  `PaperLib.SemiEdgeGraph.dipoleTwoCoveringBouquet`
-/

public section

noncomputable section

/-! ### 1. Quotient-covering subgroup towers and monodromy functoriality -/

namespace IsQuotientCoveringMap

section SubgroupTower

variable {E BG BH : Type*} [TopologicalSpace E] [TopologicalSpace BG]

/-- Transfer `monodromyGroupHom` along a group isomorphism `e : G ≃* G'` acting compatibly on
`E`. -/
theorem monodromyGroupHom_of_smul_eq {G G' : Type*} [Group G] [Group G'] [MulAction G E]
    [MulAction G' E] {q : E → BG} (hq : IsQuotientCoveringMap q G) (e : G ≃* G')
    (he : ∀ {g : G} {x : E}, e g • x = g • x) {x : BG} (e₀ : q ⁻¹' {x})
    (γ : FundamentalGroup BG x) :
    (hq.of_smul_eq e he).monodromyGroupHom e₀ γ = e (hq.monodromyGroupHom e₀ γ) := by
  rw [monodromyGroupHom_apply_eq_iff, ← map_inv, he]
  exact hq.inv_monodromyGroupHom_smul e₀ γ

/-- In a quotient-covering subgroup tower `p ∘ qH = qG`, the intermediate projection `p` is
surjective. -/
theorem surjective_subgroupQuotientTower {G : Type*} [Group G] [MulAction G E]
    {qG : E → BG} {qH : E → BH} {p : BH → BG}
    (hqG : IsQuotientCoveringMap qG G) (hr : p ∘ qH = qG) :
    Function.Surjective p := fun x ↦ by
  obtain ⟨e, he⟩ := hqG.surjective x
  exact ⟨qH e, (congrFun hr e).trans he⟩

variable [TopologicalSpace BH] {G : Type*} [Group G] [MulAction G E] {H : Subgroup G}
  {qG : E → BG} {qH : E → BH} {p : BH → BG}

/-- **Subgroup quotient covering theorem**: if `qG : E → BG` is a quotient covering map by `G`
factoring as `p ∘ qH = qG` through a quotient covering map `qH : E → BH` by `H ≤ G`, then
`p : BH → BG` is a covering map. -/
theorem isCoveringMap_subgroupQuotientTower (hqG : IsQuotientCoveringMap qG G)
    (hqH : IsQuotientCoveringMap qH H) (hr : p ∘ qH = qG) : IsCoveringMap p :=
  hqG.isCoveringMap_of_comp hqH hr

/-- Canonical equivalence identifying each fiber `p ⁻¹' {x}` of a quotient-covering subgroup tower
with the left coset space `G ⧸ H`, sending the coset `gH` to `qH (g⁻¹ • e₀)` for a chosen base
sheet `e₀ ∈ qG ⁻¹' {x}`. -/
def subgroupQuotientTowerFiberEquiv (hqG : IsQuotientCoveringMap qG G)
    (hqH : IsQuotientCoveringMap qH H) (hr : p ∘ qH = qG) {x : BG} (e₀ : qG ⁻¹' {x}) :
    p ⁻¹' {x} ≃ G ⧸ H :=
  let φ : G ⧸ H → p ⁻¹' {x} := Quotient.lift
    (fun g : G ↦ ⟨qH (g⁻¹ • e₀.1), by
      change p (qH (g⁻¹ • e₀.1)) = x
      rw [← Function.comp_apply (f := p), hr, hqG.map_smul, e₀.2]⟩)
    (fun g₁ g₂ hrel ↦ Subtype.ext <| by
      dsimp only
      let h : H := ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp hrel⟩
      have hact : h • (g₂⁻¹ • e₀.1) = g₁⁻¹ • e₀.1 := by
        rw [Subgroup.smul_def, ← mul_smul]
        congr 1
        simp [h, mul_assoc]
      rw [← hact, hqH.map_smul])
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      obtain ⟨g₁, rfl⟩ := Quotient.exists_rep a
      obtain ⟨g₂, rfl⟩ := Quotient.exists_rep b
      have hq : qH (g₁⁻¹ • e₀.1) = qH (g₂⁻¹ • e₀.1) := congrArg Subtype.val hab
      obtain ⟨h, hh⟩ := hqH.apply_eq_iff_mem_orbit.mp hq
      dsimp only at hh
      have := hqG.isCancelSMul
      have hgm : (h : G) * g₂⁻¹ = g₁⁻¹ :=
        IsCancelSMul.right_cancel _ _ e₀.1 (by rw [mul_smul, ← Subgroup.smul_def, hh])
      have hmem : g₁⁻¹ * g₂ ∈ H := by
        have : g₁⁻¹ * g₂ = (h : G) := by rw [← hgm, mul_assoc, inv_mul_cancel, mul_one]
        exact this ▸ h.2
      exact Quotient.sound (QuotientGroup.leftRel_apply.mpr hmem)
    · rintro ⟨y, hy⟩
      obtain ⟨e₁, he₁⟩ := hqH.surjective y
      have hqx : qG e₁ = qG e₀.1 :=
        calc qG e₁ = p (qH e₁) := (congrFun hr e₁).symm
          _ = p y := congrArg p he₁
          _ = x := hy
          _ = qG e₀.1 := e₀.2.symm
      obtain ⟨g, hg⟩ := hqG.apply_eq_iff_mem_orbit.mp hqx
      dsimp only at hg
      refine ⟨QuotientGroup.mk g⁻¹, Subtype.ext ?_⟩
      change qH ((g⁻¹)⁻¹ • e₀.1) = y
      rw [inv_inv, hg, he₁]
  (Equiv.ofBijective φ hbij).symm

/-- Evaluating `(hqG.subgroupQuotientTowerFiberEquiv hqH hr e₀).symm` at a coset `⟦g⟧ : G ⧸ H`
yields `qH (g⁻¹ • e₀)`. -/
@[simp, grind =]
theorem subgroupQuotientTowerFiberEquiv_symm_mk (hqG : IsQuotientCoveringMap qG G)
    (hqH : IsQuotientCoveringMap qH H) (hr : p ∘ qH = qG) {x : BG} (e₀ : qG ⁻¹' {x}) (g : G) :
    ((hqG.subgroupQuotientTowerFiberEquiv hqH hr e₀).symm (QuotientGroup.mk g) : BH) =
      qH (g⁻¹ • e₀.1) := by
  rfl

/-- Unconditional covering degree formula for a quotient-covering subgroup tower: at every base
point `x : BG`, the covering degree of `p` equals the subgroup index `H.index`. -/
theorem degree_subgroupQuotientTower (hqG : IsQuotientCoveringMap qG G)
    (hqH : IsQuotientCoveringMap qH H) (hr : p ∘ qH = qG) (x : BG) :
    (hqG.isCoveringMap_subgroupQuotientTower hqH hr).degree x = H.index := by
  obtain ⟨e₀, he₀⟩ := hqG.surjective x
  rw [IsCoveringMap.degree_apply,
    Nat.card_congr (hqG.subgroupQuotientTowerFiberEquiv hqH hr ⟨e₀, he₀⟩),
    Subgroup.index]

/-- **Finite-cover criterion for subgroup towers**: when `H : Subgroup G` has finite index, the
induced tower projection `p : BH → BG` is a `TauCeti.IsFiniteCover`. -/
theorem isFiniteCover_subgroupQuotientTower [H.FiniteIndex] (hqG : IsQuotientCoveringMap qG G)
    (hqH : IsQuotientCoveringMap qH H) (hr : p ∘ qH = qG) : TauCeti.IsFiniteCover p where
  isCoveringMap := hqG.isCoveringMap_subgroupQuotientTower hqH hr
  surjective := hqG.surjective_subgroupQuotientTower hr
  finite_fiber x := by
    obtain ⟨e₀, he₀⟩ := hqG.surjective x
    exact Finite.of_equiv (G ⧸ H)
      (hqG.subgroupQuotientTowerFiberEquiv hqH hr ⟨e₀, he₀⟩).symm

private lemma pathQuotient_map_eq_cast {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ x₁ : X} (Γ : Path.Homotopic.Quotient x₀ x₁) (f g : C(X, Y)) (h : ∀ x, f x = g x) :
    Γ.map f = (Γ.map g).cast (h x₀) (h x₁) := by
  obtain ⟨ρ⟩ := Γ
  exact congrArg Path.Homotopic.Quotient.mk (by ext t; exact h (ρ t))

private lemma pathQuotient_map_cast_cast {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ x₁ y₀ y₁ : X} {z₀ z₁ : Y} {p : Path.Homotopic.Quotient x₀ x₁}
    (hx : y₀ = x₀) (hy : y₁ = x₁) (f : C(X, Y))
    (hz₀ : z₀ = f y₀) (hz₁ : z₁ = f y₁) :
    ((p.cast hx hy).map f).cast hz₀ hz₁ =
      (p.map f).cast (hz₀.trans (congrArg f hx)) (hz₁.trans (congrArg f hy)) := by
  obtain ⟨ρ⟩ := p
  rfl

/-- **Monodromy functoriality in subgroup towers**: the quotient-covering monodromy of `qG` along
the pushforward loop `FundamentalGroup.map ⟨p, hp_cont⟩ (qH e₀) γ` equals the subgroup inclusion
`H.subtype` applied to the quotient-covering monodromy of `qH` along `γ`. -/
theorem monodromyGroupHom_comp_tower (hqG : IsQuotientCoveringMap qG G)
    (hqH : IsQuotientCoveringMap qH H) (hp_cont : Continuous p) (hr : p ∘ qH = qG) (e₀ : E)
    (γ : FundamentalGroup BH (qH e₀)) :
    hqG.monodromyGroupHom ⟨e₀, (congrFun hr e₀).symm⟩
        (FundamentalGroup.map ⟨p, hp_cont⟩ (qH e₀) γ) =
      H.subtype (hqH.monodromyGroupHom ⟨e₀, rfl⟩ γ) := by
  rw [hqG.monodromyGroupHom_apply_eq_iff]
  let Γ := hqH.isCoveringMap.liftPathQuotient γ.asHom ⟨e₀, rfl⟩
  let ey : qG ⁻¹' {p (qH e₀)} :=
    ⟨(hqH.isCoveringMap.monodromy γ.asHom ⟨e₀, rfl⟩ : E),
      (congrFun hr _).symm.trans
        (congrArg p (hqH.isCoveringMap.monodromy γ.asHom ⟨e₀, rfl⟩).2)⟩
  have hmap : Γ.map ⟨qG, hqG.continuous⟩ =
      Path.Homotopic.Quotient.cast
        ((FundamentalGroup.map ⟨p, hp_cont⟩ (qH e₀) γ).toPath)
        (congrFun hr e₀).symm ey.2 := by
    rw [pathQuotient_map_eq_cast Γ ⟨qG, hqG.continuous⟩
        (ContinuousMap.comp ⟨p, hp_cont⟩ ⟨qH, hqH.continuous⟩) (fun x ↦ (congrFun hr x).symm),
      Path.Homotopic.Quotient.map_comp,
      hqH.isCoveringMap.map_liftPathQuotient γ.asHom ⟨e₀, rfl⟩]
    exact pathQuotient_map_cast_cast _ _ ⟨p, hp_cont⟩ _ _
  have hmono :
      hqG.isCoveringMap.monodromy (FundamentalGroup.map ⟨p, hp_cont⟩ (qH e₀) γ).asHom
          ⟨e₀, (congrFun hr e₀).symm⟩ = ey :=
    hqG.isCoveringMap.monodromy_eq_of_map_eq Γ hmap
  rw [hmono]
  change (H.subtype (hqH.monodromyGroupHom ⟨e₀, rfl⟩ γ))⁻¹ • e₀ =
    (hqH.isCoveringMap.monodromy γ.asHom ⟨e₀, rfl⟩ : E)
  rw [← map_inv, Subgroup.coe_subtype, ← Subgroup.smul_def]
  exact hqH.inv_monodromyGroupHom_smul ⟨e₀, rfl⟩ γ

/-- **Monodromy isomorphism functoriality in subgroup towers**: when `E` is simply connected,
`monodromyGroupMulEquiv` intertwines `FundamentalGroup.map ⟨p, hp_cont⟩` with `H.subtype`. -/
theorem monodromyGroupMulEquiv_comp_tower [SimplyConnectedSpace E]
    (hqG : IsQuotientCoveringMap qG G) (hqH : IsQuotientCoveringMap qH H)
    (hp_cont : Continuous p) (hr : p ∘ qH = qG) (e₀ : E)
    (γ : FundamentalGroup BH (qH e₀)) :
    hqG.monodromyGroupMulEquiv ⟨e₀, (congrFun hr e₀).symm⟩
        (FundamentalGroup.map ⟨p, hp_cont⟩ (qH e₀) γ) =
      H.subtype (hqH.monodromyGroupMulEquiv ⟨e₀, rfl⟩ γ) := by
  simp only [monodromyGroupMulEquiv_apply, ← monodromyGroupHom_apply]
  exact hqG.monodromyGroupHom_comp_tower hqH hp_cont hr e₀ γ

end SubgroupTower

end IsQuotientCoveringMap

/-! ### 2. Combinatorial actions and metric graph orbit quotients -/

namespace MetricGraph

section CombActionDefs

/-- A combinatorial group action of `Γ` on a rayless metric multigraph
`G : MetricGraph V BEdge Empty` consists of actions on vertices and bounded edges preserving
`src`, `tgt`, and `edgeLen`. -/
class CombAction (Γ : Type*) [Group Γ] {V BEdge : Type*} [MulAction Γ V] [MulAction Γ BEdge]
    (G : MetricGraph V BEdge Empty) : Prop where
  /-- Equivariance of bounded-edge sources. -/
  smul_src : ∀ (γ : Γ) (e : BEdge), G.src (γ • e) = γ • G.src e
  /-- Equivariance of bounded-edge targets. -/
  smul_tgt : ∀ (γ : Γ) (e : BEdge), G.tgt (γ • e) = γ • G.tgt e
  /-- Invariance of bounded-edge lengths. -/
  edgeLen_smul : ∀ (γ : Γ) (e : BEdge), G.edgeLen (γ • e) = G.edgeLen e

/-- Restriction of a `CombAction Γ G` to any subgroup `H : Subgroup Γ`. -/
instance CombAction.subgroup {Γ : Type*} [Group Γ] {V BEdge : Type*} [MulAction Γ V]
    [MulAction Γ BEdge] {G : MetricGraph V BEdge Empty} [CombAction Γ G] (H : Subgroup Γ) :
    CombAction H G where
  smul_src h e := CombAction.smul_src (h : Γ) e
  smul_tgt h e := CombAction.smul_tgt (h : Γ) e
  edgeLen_smul h e := CombAction.edgeLen_smul (h : Γ) e

private lemma point_edge_congr {V' BEdge' Ray' : Type*} {H : MetricGraph V' BEdge' Ray'}
    {e₁ e₂ : BEdge'} (he : e₁ = e₂)
    {t₁ : Set.Ioo (0 : ℝ) (H.edgeLen e₁)} {t₂ : Set.Ioo (0 : ℝ) (H.edgeLen e₂)}
    (ht : t₁.1 = t₂.1) : (Point.edge e₁ t₁ : H.Point) = Point.edge e₂ t₂ := by
  subst he
  exact congrArg (Point.edge e₁) (Subtype.ext ht)

private def edgeParam {V' BEdge' Ray' : Type*} {H : MetricGraph V' BEdge' Ray'} : H.Point → ℝ
  | .vertex _ => 0
  | .edge _ t => t.1
  | .ray _ _ => 0

variable (Γ : Type*) [Group Γ] {V BEdge : Type*} [MulAction Γ V] [MulAction Γ BEdge]
  (G : MetricGraph V BEdge Empty) [CombAction Γ G]

/-- Pointwise evaluation of the induced action of `γ : Γ` on `G.Point`. -/
def smulPoint (γ : Γ) : G.Point → G.Point
  | .vertex v => .vertex (γ • v)
  | .edge e t => .edge (γ • e) ⟨t.1, t.2.1, t.2.2.trans_eq (CombAction.edgeLen_smul γ e).symm⟩
  | .ray r _ => r.elim

@[simp, grind =]
lemma smulPoint_vertex (γ : Γ) (v : V) : G.smulPoint Γ γ (.vertex v) = .vertex (γ • v) := by
  rfl

@[simp, grind =]
lemma smulPoint_edge (γ : Γ) (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    G.smulPoint Γ γ (.edge e t) =
      .edge (γ • e) ⟨t.1, t.2.1, t.2.2.trans_eq (CombAction.edgeLen_smul γ e).symm⟩ := by
  rfl

private lemma one_smulPoint (x : G.Point) : G.smulPoint Γ 1 x = x := by
  cases x with
  | vertex v => simp [smulPoint]
  | edge e t => exact point_edge_congr (one_smul Γ e) rfl
  | ray r _ => exact r.elim

private lemma mul_smulPoint (γ₁ γ₂ : Γ) (x : G.Point) :
    G.smulPoint Γ (γ₁ * γ₂) x = G.smulPoint Γ γ₁ (G.smulPoint Γ γ₂ x) := by
  cases x with
  | vertex v => simp [smulPoint, mul_smul]
  | edge e t => exact point_edge_congr (mul_smul γ₁ γ₂ e) rfl
  | ray r _ => exact r.elim

/-- Induced `MulAction Γ G.Point` on the point carrier of a rayless metric multigraph with a
combinatorial `Γ`-action. -/
@[instance_reducible]
def pointMulAction : MulAction Γ G.Point where
  smul := G.smulPoint Γ
  one_smul := G.one_smulPoint Γ
  mul_smul := G.mul_smulPoint Γ

/-- Scoped `MulAction Γ G.Point` instance for combinatorial actions on rayless metric
multigraphs. -/
scoped instance instMulActionPoint : MulAction Γ G.Point :=
  G.pointMulAction Γ

@[simp, grind =]
theorem CombAction.smul_vertex (γ : Γ) (v : V) :
    γ • (Point.vertex v : G.Point) = .vertex (γ • v) := by
  rfl

@[simp, grind =]
theorem CombAction.smul_edge (γ : Γ) (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    γ • (Point.edge e t : G.Point) =
      .edge (γ • e) ⟨t.1, t.2.1, t.2.2.trans_eq (CombAction.edgeLen_smul γ e).symm⟩ := by
  rfl

/-- Combinatorial automorphism of `G` associated with `γ : Γ`. -/
def CombAction.toCombIso (γ : Γ) : G.CombIso G where
  vEquiv := MulAction.toPerm γ
  bEdgeEquiv := MulAction.toPerm γ
  rayEquiv := Equiv.refl Empty
  edgeLen_eq e := CombAction.edgeLen_smul γ e
  endpoints_eq e := by simp [CombAction.smul_src, CombAction.smul_tgt]
  rayOrigin_eq r := r.elim

/-- Pointwise action of `toCombIso Γ G γ` coincides with `γ • x` on `G.Point`. -/
lemma CombAction.toCombIso_pointEquiv (γ : Γ) (x : G.Point) :
    (CombAction.toCombIso Γ G γ).pointEquiv x = γ • x := by
  classical
  cases x with
  | vertex v => rfl
  | edge e t =>
    have hc : G.src (γ • e) = γ • G.src e ∧ G.tgt (γ • e) = γ • G.tgt e :=
      ⟨CombAction.smul_src γ e, CombAction.smul_tgt γ e⟩
    rw [CombIso.pointEquiv_edge]
    have hsrc : G.src ((CombAction.toCombIso Γ G γ).bEdgeEquiv e) =
        (CombAction.toCombIso Γ G γ).vEquiv (G.src e) := hc.1
    have htgt : G.tgt ((CombAction.toCombIso Γ G γ).bEdgeEquiv e) =
        (CombAction.toCombIso Γ G γ).vEquiv (G.tgt e) := hc.2
    split_ifs with h
    · rw [CombAction.smul_edge]
      exact point_edge_congr rfl rfl
    · exact absurd ⟨hsrc, htgt⟩ h
  | ray r _ => exact r.elim

/-- Surjective global metric isometry `G.Point ≃ᵢ G.Point` induced by `γ : Γ` when `G` is
walk-preconnected. -/
def CombAction.isometryEquiv [Fact G.IsPreconnected] (γ : Γ) : G.Point ≃ᵢ G.Point :=
  (CombAction.toCombIso Γ G γ).toIsometryEquiv

@[simp, grind =]
theorem CombAction.isometryEquiv_apply [Fact G.IsPreconnected] (γ : Γ) (x : G.Point) :
    CombAction.isometryEquiv Γ G γ x = γ • x :=
  (CombAction.toCombIso_pointEquiv Γ G γ x)

/-- Action by any `γ : Γ` on `G.Point` is a global metric isometry. -/
theorem CombAction.isometry_smul [Fact G.IsPreconnected] (γ : Γ) :
    Isometry (fun x : G.Point ↦ γ • x) := by
  have h : (fun x : G.Point ↦ γ • x) = CombAction.isometryEquiv Γ G γ :=
    funext fun x ↦ (CombAction.isometryEquiv_apply Γ G γ x).symm
  rw [h]
  exact (CombAction.isometryEquiv Γ G γ).isometry

/-- Action by `γ : Γ` preserves shortest-path distances in `G.Point`. -/
@[simp, grind =]
theorem CombAction.dist_smul [Fact G.IsPreconnected] (γ : Γ) (x y : G.Point) :
    dist (γ • x) (γ • y) = dist x y :=
  (CombAction.isometry_smul Γ G γ).dist_eq x y

/-- Action by `γ : Γ` intertwines clamped edge parameterizations. -/
@[simp, grind =]
theorem CombAction.smul_edgeMap (γ : Γ) (e : BEdge) (t : ℝ) :
    γ • G.edgeMap e t = G.edgeMap (γ • e) t := by
  have hc : G.src ((CombAction.toCombIso Γ G γ).bEdgeEquiv e) =
      (CombAction.toCombIso Γ G γ).vEquiv (G.src e) ∧
      G.tgt ((CombAction.toCombIso Γ G γ).bEdgeEquiv e) =
      (CombAction.toCombIso Γ G γ).vEquiv (G.tgt e) :=
    ⟨CombAction.smul_src γ e, CombAction.smul_tgt γ e⟩
  rw [← CombAction.toCombIso_pointEquiv Γ G γ]
  exact (CombAction.toCombIso Γ G γ).pointEquiv_edgeMap_of_preserve e hc t

end CombActionDefs

section OrbitQuotientDefs

variable (Γ : Type*) [Group Γ] {V BEdge : Type*} [MulAction Γ V] [MulAction Γ BEdge]
  (G : MetricGraph V BEdge Empty) [CombAction Γ G]

private lemma orbitQuotient_src_well_def (e₁ e₂ : BEdge)
    (h : e₁ ∈ MulAction.orbit Γ e₂) :
    Quotient.mk (MulAction.orbitRel Γ V) (G.src e₁) =
      Quotient.mk (MulAction.orbitRel Γ V) (G.src e₂) := by
  obtain ⟨γ, rfl⟩ := h
  exact Quotient.sound ⟨γ, (CombAction.smul_src γ e₂).symm⟩

private lemma orbitQuotient_tgt_well_def (e₁ e₂ : BEdge)
    (h : e₁ ∈ MulAction.orbit Γ e₂) :
    Quotient.mk (MulAction.orbitRel Γ V) (G.tgt e₁) =
      Quotient.mk (MulAction.orbitRel Γ V) (G.tgt e₂) := by
  obtain ⟨γ, rfl⟩ := h
  exact Quotient.sound ⟨γ, (CombAction.smul_tgt γ e₂).symm⟩

private lemma orbitQuotient_edgeLenPos_well_def (e₁ e₂ : BEdge)
    (h : e₁ ∈ MulAction.orbit Γ e₂) :
    G.edgeLenPos e₁ = G.edgeLenPos e₂ := by
  obtain ⟨γ, rfl⟩ := h
  exact Subtype.ext (CombAction.edgeLen_smul γ e₂)

/-- Combinatorial orbit quotient metric multigraph `G / Γ` with vertices `V / Γ` and bounded edges
`BEdge / Γ`. -/
def orbitQuotient :
    MetricGraph (Quotient (MulAction.orbitRel Γ V))
      (Quotient (MulAction.orbitRel Γ BEdge)) Empty where
  src := Quotient.lift (fun e ↦ Quotient.mk (MulAction.orbitRel Γ V) (G.src e))
    (G.orbitQuotient_src_well_def Γ)
  tgt := Quotient.lift (fun e ↦ Quotient.mk (MulAction.orbitRel Γ V) (G.tgt e))
    (G.orbitQuotient_tgt_well_def Γ)
  edgeLenPos := Quotient.lift G.edgeLenPos (G.orbitQuotient_edgeLenPos_well_def Γ)
  rayOrigin := Empty.elim

@[simp, grind =]
theorem orbitQuotient_src (e : BEdge) :
    (G.orbitQuotient Γ).src (Quotient.mk (MulAction.orbitRel Γ BEdge) e) =
      Quotient.mk (MulAction.orbitRel Γ V) (G.src e) := by
  rfl

@[simp, grind =]
theorem orbitQuotient_tgt (e : BEdge) :
    (G.orbitQuotient Γ).tgt (Quotient.mk (MulAction.orbitRel Γ BEdge) e) =
      Quotient.mk (MulAction.orbitRel Γ V) (G.tgt e) := by
  rfl

@[simp, grind =]
theorem orbitQuotient_edgeLen (e : BEdge) :
    (G.orbitQuotient Γ).edgeLen (Quotient.mk (MulAction.orbitRel Γ BEdge) e) = G.edgeLen e := by
  rfl

/-- Quotient projection `G.Point → (G.orbitQuotient Γ).Point` mapping vertices and open edges
equivariantly to their `Γ`-orbits. -/
def orbitQuotientMk : G.Point → (G.orbitQuotient Γ).Point
  | .vertex v => .vertex (Quotient.mk (MulAction.orbitRel Γ V) v)
  | .edge e t =>
    .edge (Quotient.mk (MulAction.orbitRel Γ BEdge) e)
      ⟨t.1, t.2.1, t.2.2.trans_eq (G.orbitQuotient_edgeLen Γ e).symm⟩
  | .ray r _ => r.elim

@[simp, grind =]
theorem orbitQuotientMk_vertex (v : V) :
    G.orbitQuotientMk Γ (.vertex v) = .vertex (Quotient.mk (MulAction.orbitRel Γ V) v) := by
  rfl

@[simp, grind =]
theorem orbitQuotientMk_edge (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    G.orbitQuotientMk Γ (.edge e t) =
      .edge (Quotient.mk (MulAction.orbitRel Γ BEdge) e)
        ⟨t.1, t.2.1, t.2.2.trans_eq (G.orbitQuotient_edgeLen Γ e).symm⟩ := by
  rfl

@[simp, grind =]
theorem orbitQuotientMk_smul (γ : Γ) (x : G.Point) :
    G.orbitQuotientMk Γ (γ • x) = G.orbitQuotientMk Γ x := by
  cases x with
  | vertex v => exact congrArg Point.vertex (Quotient.sound ⟨γ, rfl⟩)
  | edge e t =>
    rw [CombAction.smul_edge, orbitQuotientMk_edge, orbitQuotientMk_edge]
    exact point_edge_congr (Quotient.sound (⟨γ, rfl⟩ : γ • e ∈ MulAction.orbit Γ e)) rfl
  | ray r _ => exact r.elim

@[simp, grind =]
theorem orbitQuotientMk_edgeMap (e : BEdge) (t : ℝ) :
    G.orbitQuotientMk Γ (G.edgeMap e t) =
      (G.orbitQuotient Γ).edgeMap (Quotient.mk (MulAction.orbitRel Γ BEdge) e) t := by
  by_cases ht0 : t ≤ 0
  · rw [G.edgeMap_of_le_zero e ht0, (G.orbitQuotient Γ).edgeMap_of_le_zero _ ht0,
      orbitQuotientMk_vertex, G.orbitQuotient_src Γ e]
  · by_cases htl : G.edgeLen e ≤ t
    · rw [G.edgeMap_of_ge_edgeLen e htl,
        (G.orbitQuotient Γ).edgeMap_of_ge_edgeLen _
          (by rw [G.orbitQuotient_edgeLen Γ e]; exact htl),
        orbitQuotientMk_vertex, G.orbitQuotient_tgt Γ e]
    · have hmem : t ∈ Set.Ioo 0 (G.edgeLen e) := ⟨not_le.mp ht0, not_le.mp htl⟩
      have hmemQ : t ∈ Set.Ioo 0 ((G.orbitQuotient Γ).edgeLen
          (Quotient.mk (MulAction.orbitRel Γ BEdge) e)) :=
        ⟨hmem.1, hmem.2.trans_eq (G.orbitQuotient_edgeLen Γ e).symm⟩
      rw [G.edgeMap_of_mem_Ioo e hmem, (G.orbitQuotient Γ).edgeMap_of_mem_Ioo _ hmemQ,
        orbitQuotientMk_edge]

/-- The orbit quotient projection `G.orbitQuotientMk Γ` is surjective. -/
theorem orbitQuotientMk_surjective : Function.Surjective (G.orbitQuotientMk Γ) := by
  rintro (qV | ⟨qE, t⟩ | ⟨r, _⟩)
  · obtain ⟨v, rfl⟩ := Quotient.exists_rep qV
    exact ⟨.vertex v, rfl⟩
  · rcases Quotient.exists_rep qE with ⟨e, rfl⟩
    refine ⟨.edge e ⟨t.1, t.2.1, t.2.2.trans_eq (G.orbitQuotient_edgeLen Γ e)⟩, ?_⟩
    rw [orbitQuotientMk_edge]
  · exact r.elim

/-- Two points of `G.Point` have the same image under `G.orbitQuotientMk Γ` if and only if they
lie in the same `Γ`-orbit. -/
theorem orbitQuotientMk_eq_iff {x₁ x₂ : G.Point} :
    G.orbitQuotientMk Γ x₁ = G.orbitQuotientMk Γ x₂ ↔ x₁ ∈ MulAction.orbit Γ x₂ := by
  constructor
  · intro h
    cases x₁ with
    | vertex v₁ =>
      cases x₂ with
      | vertex v₂ =>
        rw [orbitQuotientMk_vertex, orbitQuotientMk_vertex] at h
        obtain ⟨γ, hγ⟩ := Quotient.exact (Point.vertex.inj h)
        exact ⟨γ, congrArg Point.vertex hγ⟩
      | edge _ _ =>
        rw [orbitQuotientMk_vertex, orbitQuotientMk_edge] at h
        cases h
      | ray r _ => exact r.elim
    | edge e₁ t₁ =>
      cases x₂ with
      | vertex _ =>
        rw [orbitQuotientMk_edge, orbitQuotientMk_vertex] at h
        cases h
      | edge e₂ t₂ =>
        rw [orbitQuotientMk_edge, orbitQuotientMk_edge] at h
        have htval : t₁.1 = t₂.1 := congrArg edgeParam h
        injection h with he _
        obtain ⟨γ, hγ⟩ := Quotient.exact he
        exact ⟨γ, (CombAction.smul_edge Γ G γ e₂ t₂).trans (point_edge_congr hγ htval.symm)⟩
      | ray r _ => exact r.elim
    | ray r _ => exact r.elim
  · rintro ⟨γ, rfl⟩
    exact G.orbitQuotientMk_smul Γ γ x₂

private def orbitWalkMap : ∀ {u v : V}, G.Walk u v →
    (G.orbitQuotient Γ).Walk (Quotient.mk (MulAction.orbitRel Γ V) u)
      (Quotient.mk (MulAction.orbitRel Γ V) v)
  | _, _, .nil u => .nil _
  | _, _, .consFwd e hs ht p =>
    .consFwd (Quotient.mk _ e) ((G.orbitQuotient_src Γ e).trans (congrArg _ hs))
      ((G.orbitQuotient_tgt Γ e).trans (congrArg _ ht)) (orbitWalkMap p)
  | _, _, .consBwd e ht hs p =>
    .consBwd (Quotient.mk _ e) ((G.orbitQuotient_tgt Γ e).trans (congrArg _ ht))
      ((G.orbitQuotient_src Γ e).trans (congrArg _ hs)) (orbitWalkMap p)

/-- Orbit quotient of a walk-preconnected metric multigraph is walk-preconnected. -/
theorem orbitQuotient_isPreconnected (hpre : G.IsPreconnected) :
    (G.orbitQuotient Γ).IsPreconnected := fun q₁ q₂ ↦ by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨v, rfl⟩ := Quotient.exists_rep q₂
  obtain ⟨p⟩ := hpre u v
  exact ⟨G.orbitWalkMap Γ p⟩

/-- Orbit quotient of a connected metric multigraph is connected. -/
theorem orbitQuotient_isConnected (hconn : G.IsConnected) : (G.orbitQuotient Γ).IsConnected :=
  ⟨⟨Quotient.mk (MulAction.orbitRel Γ V) hconn.nonempty.some⟩,
    G.orbitQuotient_isPreconnected Γ hconn.isPreconnected⟩

/-- Orbit quotient inherits positive infimal edge length. -/
theorem orbitQuotient_hasPosInfEdgeLen (hinf : G.HasPosInfEdgeLen) :
    (G.orbitQuotient Γ).HasPosInfEdgeLen :=
  let ⟨ℓ₀, h0, hle⟩ := hinf
  ⟨ℓ₀, h0, Quotient.ind fun e ↦ by rw [G.orbitQuotient_edgeLen Γ e]; exact hle e⟩

/-- Propagate `Fact G.IsPreconnected` to the orbit quotient `G.orbitQuotient Γ`. -/
scoped instance instFactIsPreconnectedOrbitQuotient [Fact G.IsPreconnected] :
    Fact (G.orbitQuotient Γ).IsPreconnected :=
  ⟨G.orbitQuotient_isPreconnected Γ Fact.out⟩

/-- Propagate `Fact G.IsConnected` to the orbit quotient `G.orbitQuotient Γ`. -/
scoped instance instFactIsConnectedOrbitQuotient [Fact G.IsConnected] :
    Fact (G.orbitQuotient Γ).IsConnected :=
  ⟨G.orbitQuotient_isConnected Γ Fact.out⟩

/-- Propagate `Fact G.HasPosInfEdgeLen` to the orbit quotient `G.orbitQuotient Γ`. -/
scoped instance instFactHasPosInfEdgeLenOrbitQuotient [Fact G.HasPosInfEdgeLen] :
    Fact (G.orbitQuotient Γ).HasPosInfEdgeLen :=
  ⟨G.orbitQuotient_hasPosInfEdgeLen Γ Fact.out⟩

end OrbitQuotientDefs

section DisplacementAndLifting

variable (Γ : Type*) [Group Γ] {V BEdge : Type*} [MulAction Γ V] [MulAction Γ BEdge]
  (G : MetricGraph V BEdge Empty) [CombAction Γ G]

/-- **Free-action displacement lower bound**: if `Γ` acts freely on vertices and every edge of `G`
has length at least `ℓ₀ > 0`, then every non-identity `γ ≠ 1` moves every `x : G.Point` by at
least `ℓ₀ / 3`. -/
theorem CombAction.le_dist_smul_of_ne_one [Fact G.IsPreconnected]
    (hfree : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1) {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀)
    (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e) {γ : Γ} (hγ : γ ≠ 1) (x : G.Point) :
    ℓ₀ / 3 ≤ dist x (γ • x) := by
  have hvert_ne : ∀ v : V, v ≠ γ • v := fun v h ↦ hγ (hfree γ v h.symm)
  cases x with
  | vertex v =>
    have hle := G.le_dist_vertex_of_ne hℓ₀_pos hℓ₀ (hvert_ne v)
    rw [CombAction.smul_vertex]
    linarith
  | edge e t =>
    have _hL : ℓ₀ ≤ G.edgeLen e := hℓ₀ e
    by_cases hleft : t.1 ≤ ℓ₀ / 3
    · have hd1 : dist (Point.vertex (G.src e) : G.Point) (.edge e t) ≤ ℓ₀ / 3 := by
        have h0 := G.dist_edgeMap_le e 0 t.1
        rw [G.edgeMap_zero, G.edgeMap_coe_Ioo, sub_zero, abs_of_pos t.2.1] at h0
        exact h0.trans hleft
      have hd2 :
          dist (γ • (Point.vertex (G.src e) : G.Point)) (γ • (Point.edge e t : G.Point)) ≤
            ℓ₀ / 3 := by
        rw [CombAction.dist_smul]
        exact hd1
      have hdv : ℓ₀ ≤ dist (Point.vertex (G.src e) : G.Point) (γ • .vertex (G.src e)) :=
        G.le_dist_vertex_of_ne hℓ₀_pos hℓ₀ (hvert_ne (G.src e))
      have htri :=
        (dist_triangle (Point.vertex (G.src e) : G.Point) (Point.edge e t : G.Point)
          (γ • (Point.vertex (G.src e) : G.Point))).trans
          (add_le_add le_rfl
            (dist_triangle (Point.edge e t : G.Point) (γ • (Point.edge e t : G.Point))
              (γ • (Point.vertex (G.src e) : G.Point))))
      rw [dist_comm (γ • (Point.edge e t : G.Point)) (γ • (Point.vertex (G.src e) : G.Point))]
        at htri
      linarith
    · by_cases hright : G.edgeLen e - t.1 ≤ ℓ₀ / 3
      · have hd1 : dist (Point.vertex (G.tgt e) : G.Point) (.edge e t) ≤ ℓ₀ / 3 := by
          have := G.dist_edgeMap_le e (G.edgeLen e) t.1
          rw [G.edgeMap_edgeLen, G.edgeMap_coe_Ioo, abs_sub_comm,
            abs_of_pos (sub_pos.mpr t.2.2)] at this
          exact this.trans hright
        have hd2 :
            dist (γ • (Point.vertex (G.tgt e) : G.Point)) (γ • (Point.edge e t : G.Point)) ≤
              ℓ₀ / 3 := by
          rw [CombAction.dist_smul]
          exact hd1
        have hdv : ℓ₀ ≤ dist (Point.vertex (G.tgt e) : G.Point) (γ • .vertex (G.tgt e)) :=
          G.le_dist_vertex_of_ne hℓ₀_pos hℓ₀ (hvert_ne (G.tgt e))
        have htri :=
          (dist_triangle (Point.vertex (G.tgt e) : G.Point) (Point.edge e t : G.Point)
            (γ • (Point.vertex (G.tgt e) : G.Point))).trans
            (add_le_add le_rfl
              (dist_triangle (Point.edge e t : G.Point) (γ • (Point.edge e t : G.Point))
                (γ • (Point.vertex (G.tgt e) : G.Point))))
        rw [dist_comm (γ • (Point.edge e t : G.Point)) (γ • (Point.vertex (G.tgt e) : G.Point))]
          at htri
        linarith
      · have hne_e : γ • e ≠ e := fun he ↦ hγ <| hfree γ (G.src e) <| by
          rw [← CombAction.smul_src, he]
        have hnot : γ • (Point.edge e t : G.Point) ∉ G.openEdgeSet e := by
          rintro ⟨s, hs⟩
          rw [CombAction.smul_edge] at hs
          injection hs with heq _
          exact hne_e heq.symm
        have hmin := G.min_le_dist_edge_of_notMem_openEdgeSet e t hnot
        have hm1 : ℓ₀ / 3 ≤ t.1 := (not_le.mp hleft).le
        have hm2 : ℓ₀ / 3 ≤ G.edgeLen e - t.1 := (not_le.mp hright).le
        exact (le_min hm1 hm2).trans hmin
  | ray r _ => exact r.elim

private def segWalkMap : ∀ {x y : G.Point}, G.SegWalk x y →
    (G.orbitQuotient Γ).SegWalk (G.orbitQuotientMk Γ x) (G.orbitQuotientMk Γ y)
  | _, _, .nil x => .nil (G.orbitQuotientMk Γ x)
  | _, _, .edgeSeg e s t hs ht p =>
    let hsQ : s ∈ Set.Icc 0 ((G.orbitQuotient Γ).edgeLen
        (Quotient.mk (MulAction.orbitRel Γ BEdge) e)) :=
      Set.mem_Icc.mpr ⟨hs.1, hs.2.trans_eq (G.orbitQuotient_edgeLen Γ e).symm⟩
    let htQ : t ∈ Set.Icc 0 ((G.orbitQuotient Γ).edgeLen
        (Quotient.mk (MulAction.orbitRel Γ BEdge) e)) :=
      Set.mem_Icc.mpr ⟨ht.1, ht.2.trans_eq (G.orbitQuotient_edgeLen Γ e).symm⟩
    (SegWalk.edgeSeg (G := G.orbitQuotient Γ) (Quotient.mk (MulAction.orbitRel Γ BEdge) e) s t
      hsQ htQ ((segWalkMap p).cast (G.orbitQuotientMk_edgeMap Γ e t) rfl)).cast
      (G.orbitQuotientMk_edgeMap Γ e s).symm rfl
  | _, _, .raySeg r _ _ _ _ _ => r.elim

private lemma length_segWalkMap {x y : G.Point} (p : G.SegWalk x y) :
    (segWalkMap Γ G p).length = p.length := by
  induction p with
  | nil _ => rfl
  | edgeSeg e s t hs ht p ih =>
    simp [segWalkMap, ih]
  | raySeg r _ _ _ _ _ => exact r.elim

private lemma exists_lift_of_orbitQuotientMk_eq_edgeMap (e : BEdge) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (G.edgeLen e)) {x : G.Point}
    (hx : G.orbitQuotientMk Γ x =
      (G.orbitQuotient Γ).edgeMap (Quotient.mk (MulAction.orbitRel Γ BEdge) e) s) :
    ∃ e' : BEdge, Quotient.mk (MulAction.orbitRel Γ BEdge) e' =
      Quotient.mk (MulAction.orbitRel Γ BEdge) e ∧ G.edgeMap e' s = x := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [(G.orbitQuotient Γ).edgeMap_zero, G.orbitQuotient_src Γ e] at hx
    cases x with
    | vertex v =>
      rw [G.orbitQuotientMk_vertex Γ] at hx
      obtain ⟨γ, hγ⟩ := Quotient.exact (Point.vertex.inj hx)
      dsimp only at hγ
      refine ⟨γ • e, Quotient.sound ⟨γ, rfl⟩, ?_⟩
      rw [G.edgeMap_zero, CombAction.smul_src, hγ]
    | edge _ _ =>
      rw [G.orbitQuotientMk_edge Γ] at hx
      cases hx
    | ray r _ => exact r.elim
  · rcases eq_or_lt_of_le hs.2 with rfl | hsL
    · rw [← G.orbitQuotient_edgeLen Γ e, (G.orbitQuotient Γ).edgeMap_edgeLen,
        G.orbitQuotient_tgt Γ e] at hx
      cases x with
      | vertex v =>
        rw [G.orbitQuotientMk_vertex Γ] at hx
        obtain ⟨γ, hγ⟩ := Quotient.exact (Point.vertex.inj hx)
        dsimp only at hγ
        refine ⟨γ • e, Quotient.sound ⟨γ, rfl⟩, ?_⟩
        rw [← CombAction.edgeLen_smul γ e, G.edgeMap_edgeLen, CombAction.smul_tgt, hγ]
      | edge _ _ =>
        rw [G.orbitQuotientMk_edge Γ] at hx
        cases hx
      | ray r _ => exact r.elim
    · have hmemQ : s ∈ Set.Ioo 0 ((G.orbitQuotient Γ).edgeLen
          (Quotient.mk (MulAction.orbitRel Γ BEdge) e)) :=
        ⟨hs0, hsL.trans_eq (G.orbitQuotient_edgeLen Γ e).symm⟩
      rw [(G.orbitQuotient Γ).edgeMap_of_mem_Ioo _ hmemQ] at hx
      cases x with
      | vertex _ =>
        rw [G.orbitQuotientMk_vertex Γ] at hx
        cases hx
      | edge e' t' =>
        rw [G.orbitQuotientMk_edge Γ] at hx
        have htval : t'.1 = s := congrArg edgeParam hx
        injection hx with he _
        have hlen : G.edgeLen e' = G.edgeLen e := by
          obtain ⟨γ, rfl⟩ := Quotient.exact he
          exact CombAction.edgeLen_smul γ e
        refine ⟨e', he, ?_⟩
        rw [G.edgeMap_of_mem_Ioo e' ⟨hs0, hsL.trans_eq hlen.symm⟩]
        exact point_edge_congr rfl htval.symm
      | ray r _ => exact r.elim

/-- **Segment-walk lifting**: every piecewise segment walk in `G.orbitQuotient Γ` starting at
`G.orbitQuotientMk Γ x` lifts to a piecewise segment walk in `G` starting at `x` with identical
length and endpoint projecting to the target endpoint. -/
theorem exists_segWalk_lift_orbitQuotientMk {xbar ybar : (G.orbitQuotient Γ).Point}
    (p : (G.orbitQuotient Γ).SegWalk xbar ybar) {x : G.Point}
    (hx : G.orbitQuotientMk Γ x = xbar) :
    ∃ (y : G.Point) (q : G.SegWalk x y), G.orbitQuotientMk Γ y = ybar ∧ q.length = p.length := by
  induction p generalizing x with
  | nil z => exact ⟨x, .nil x, hx, rfl⟩
  | @edgeSeg ebar s t hs ht z q ih =>
    rcases Quotient.exists_rep ebar with ⟨e, rfl⟩
    have hsG : s ∈ Set.Icc 0 (G.edgeLen e) :=
      ⟨hs.1, hs.2.trans_eq (G.orbitQuotient_edgeLen Γ e)⟩
    have htG : t ∈ Set.Icc 0 (G.edgeLen e) :=
      ⟨ht.1, ht.2.trans_eq (G.orbitQuotient_edgeLen Γ e)⟩
    obtain ⟨e', he', hx'⟩ := G.exists_lift_of_orbitQuotientMk_eq_edgeMap Γ e hsG hx
    have hlen : G.edgeLen e' = G.edgeLen e := by
      obtain ⟨γ, rfl⟩ := Quotient.exact he'
      exact CombAction.edgeLen_smul γ e
    have hs' : s ∈ Set.Icc 0 (G.edgeLen e') := ⟨hsG.1, hsG.2.trans_eq hlen.symm⟩
    have ht' : t ∈ Set.Icc 0 (G.edgeLen e') := ⟨htG.1, htG.2.trans_eq hlen.symm⟩
    have hproj : G.orbitQuotientMk Γ (G.edgeMap e' t) =
        (G.orbitQuotient Γ).edgeMap (Quotient.mk (MulAction.orbitRel Γ BEdge) e) t := by
      rw [G.orbitQuotientMk_edgeMap Γ, he']
    obtain ⟨y, q', hy, hqlen⟩ := ih hproj
    refine ⟨y, (SegWalk.edgeSeg e' s t hs' ht' q').cast hx' rfl, hy, ?_⟩
    rw [SegWalk.length_cast, SegWalk.length_edgeSeg, SegWalk.length_edgeSeg, hqlen]
  | raySeg r _ _ _ _ _ => exact r.elim

/-- The orbit quotient projection `G.orbitQuotientMk Γ` is `1`-Lipschitz. -/
theorem dist_orbitQuotientMk_le [Fact G.IsPreconnected] (x y : G.Point) :
    dist (G.orbitQuotientMk Γ x) (G.orbitQuotientMk Γ y) ≤ dist x y :=
  (G.le_dist_iff_segWalk).mpr fun q ↦ by
    simpa [length_segWalkMap Γ G q] using
      (G.orbitQuotient Γ).dist_le_segWalk_length (segWalkMap Γ G q)

/-- Exact quotient-metric formula: distance in `G.orbitQuotient Γ` equals the infimal distance over
group orbits in `G`. -/
theorem dist_orbitQuotientMk_eq_iInf [Fact G.IsPreconnected] (x y : G.Point) :
    dist (G.orbitQuotientMk Γ x) (G.orbitQuotientMk Γ y) = ⨅ γ : Γ, dist x (γ • y) := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun γ ↦ ?_
    simpa [G.orbitQuotientMk_smul Γ] using G.dist_orbitQuotientMk_le Γ x (γ • y)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨p, hp⟩ := (G.orbitQuotient Γ).exists_segWalk_length_lt
      (G.orbitQuotientMk Γ x) (G.orbitQuotientMk Γ y) (lt_add_of_pos_right _ hε)
    obtain ⟨y', q, hy', hqlen⟩ := G.exists_segWalk_lift_orbitQuotientMk Γ p rfl
    obtain ⟨γ, hγ⟩ := (G.orbitQuotientMk_eq_iff Γ).mp hy'
    dsimp only at hγ
    have hci : (⨅ g : Γ, dist x (g • y)) ≤ dist x (γ • y) :=
      ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ γ
    have hq : dist x (γ • y) ≤ q.length := by
      rw [hγ]
      exact G.dist_le_segWalk_length q
    exact hci.trans (hq.trans (hqlen ▸ hp.le))

/-- For every `r : ℝ`, `G.orbitQuotientMk Γ` maps open `r`-balls onto open `r`-balls. -/
theorem image_ball_orbitQuotientMk [Fact G.IsPreconnected] (x : G.Point) (r : ℝ) :
    G.orbitQuotientMk Γ '' Metric.ball x r = Metric.ball (G.orbitQuotientMk Γ x) r := by
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Metric.mem_ball] at ha ⊢
    exact (G.dist_orbitQuotientMk_le Γ a x).trans_lt ha
  · intro hz
    obtain ⟨y, rfl⟩ := G.orbitQuotientMk_surjective Γ z
    rw [Metric.mem_ball, dist_comm] at hz
    obtain ⟨p, hp⟩ := (G.orbitQuotient Γ).exists_segWalk_length_lt
      (G.orbitQuotientMk Γ x) (G.orbitQuotientMk Γ y) hz
    obtain ⟨y', q, hy', hqlen⟩ := G.exists_segWalk_lift_orbitQuotientMk Γ p rfl
    refine ⟨y', ?_, hy'⟩
    rw [Metric.mem_ball, dist_comm]
    exact (G.dist_le_segWalk_length q).trans_lt (hqlen ▸ hp)

/-- On any open ball of radius `0 < r ≤ ℓ₀ / 12`, `G.orbitQuotientMk Γ` preserves pairwise
distances. -/
theorem dist_orbitQuotientMk_eq_on_ball [Fact G.IsPreconnected]
    (hfree : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1) {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀)
    (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e) {x : G.Point} {r : ℝ} (hr : r ≤ ℓ₀ / 12)
    {a b : G.Point} (ha : a ∈ Metric.ball x r) (hb : b ∈ Metric.ball x r) :
    dist (G.orbitQuotientMk Γ a) (G.orbitQuotientMk Γ b) = dist a b := by
  rw [G.dist_orbitQuotientMk_eq_iInf Γ a b]
  refine le_antisymm (ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ 1 |>.trans_eq
    (by simp)) (le_ciInf fun γ ↦ ?_)
  by_cases hγ : γ = 1
  · subst hγ; simp
  · have hab : dist a b < ℓ₀ / 6 := by
      rw [Metric.mem_ball] at ha hb
      linarith [dist_triangle a x b, dist_comm x b]
    have hdisp : ℓ₀ / 3 ≤ dist b (γ • b) :=
      CombAction.le_dist_smul_of_ne_one Γ G hfree hℓ₀_pos hℓ₀ hγ b
    have htri : dist b (γ • b) ≤ dist b a + dist a (γ • b) := dist_triangle b a (γ • b)
    rw [dist_comm b a] at htri
    linarith

end DisplacementAndLifting

section QuotientCoveringTheorems

variable (Γ : Type*) [Group Γ] {V BEdge : Type*} [MulAction Γ V] [MulAction Γ BEdge]
  (G : MetricGraph V BEdge Empty) [CombAction Γ G]

/-- **Uniform local isometry radius**: `G.orbitQuotientMk Γ` has uniform local isometry radius
`ℓ₀ / 12` whenever `Γ` acts freely on vertices and all edges have length at least `ℓ₀ > 0`. -/
theorem hasUniformLocalIsometryRadius_orbitQuotientMk [Fact G.IsPreconnected]
    [Fact G.HasPosInfEdgeLen] (hfree : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1)
    {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀) (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e) :
    Metric.HasUniformLocalIsometryRadius (G.orbitQuotientMk Γ) (ℓ₀ / 12) := by
  refine ⟨by positivity, fun e ↦ ⟨G.image_ball_orbitQuotientMk Γ e (ℓ₀ / 12),
    fun a ha b hb ↦ G.dist_orbitQuotientMk_eq_on_ball Γ hfree hℓ₀_pos hℓ₀ le_rfl ha hb⟩⟩

/-- **Metric-graph covering map theorem**: `G.orbitQuotientMk Γ` is a covering map whenever `Γ`
acts freely on vertices and `G` has edge lengths bounded below by `ℓ₀ > 0`. -/
theorem isCoveringMap_orbitQuotientMk [Fact G.IsPreconnected]
    (hfree : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1)
    {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀) (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e) :
    IsCoveringMap (G.orbitQuotientMk Γ) := by
  have : Fact G.HasPosInfEdgeLen := ⟨⟨ℓ₀, hℓ₀_pos, hℓ₀⟩⟩
  exact (G.hasUniformLocalIsometryRadius_orbitQuotientMk Γ hfree hℓ₀_pos hℓ₀).isCoveringMap

/-- **Metric-graph quotient covering map theorem**: `G.orbitQuotientMk Γ` is a quotient covering
map for the action of `Γ` on `G.Point` whenever `Γ` acts freely on vertices and `G` has edge
lengths bounded below by `ℓ₀ > 0`. -/
theorem isQuotientCoveringMap_orbitQuotientMk [Fact G.IsPreconnected]
    (hfree : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1)
    {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀) (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e) :
    IsQuotientCoveringMap (G.orbitQuotientMk Γ) Γ := by
  have hcov := G.isCoveringMap_orbitQuotientMk Γ hfree hℓ₀_pos hℓ₀
  refine
    { toIsQuotientMap := hcov.isQuotientMap (G.orbitQuotientMk_surjective Γ)
      continuous_const_smul := fun γ ↦ (CombAction.isometry_smul Γ G γ).continuous
      apply_eq_iff_mem_orbit := G.orbitQuotientMk_eq_iff Γ
      disjoint := fun e ↦ ⟨Metric.ball e (ℓ₀ / 6), Metric.ball_mem_nhds e (by positivity), ?_⟩ }
  rintro γ ⟨y, ⟨x, hx, rfl⟩, hy⟩
  by_contra hγ
  have hdisp := CombAction.le_dist_smul_of_ne_one Γ G hfree hℓ₀_pos hℓ₀ hγ x
  rw [Metric.mem_ball] at hx hy
  linarith [dist_triangle x e (γ • x), dist_comm (γ • x) e]

end QuotientCoveringTheorems

section SubgroupTowerMaps

variable (Γ : Type*) [Group Γ] {V BEdge : Type*} [MulAction Γ V] [MulAction Γ BEdge]
  (G : MetricGraph V BEdge Empty) [CombAction Γ G] (H : Subgroup Γ)

private def orbitQuotientTowerVert :
    Quotient (MulAction.orbitRel H V) → Quotient (MulAction.orbitRel Γ V) :=
  Quotient.lift (fun v ↦ Quotient.mk (MulAction.orbitRel Γ V) v) fun _ _ ⟨h, hh⟩ ↦
    Quotient.sound ⟨(h : Γ), hh⟩

private def orbitQuotientTowerBEdge :
    Quotient (MulAction.orbitRel H BEdge) → Quotient (MulAction.orbitRel Γ BEdge) :=
  Quotient.lift (fun e ↦ Quotient.mk (MulAction.orbitRel Γ BEdge) e) fun _ _ ⟨h, hh⟩ ↦
    Quotient.sound ⟨(h : Γ), hh⟩

private lemma edgeLen_orbitQuotientTowerBEdge (q : Quotient (MulAction.orbitRel H BEdge)) :
    (G.orbitQuotient Γ).edgeLen (orbitQuotientTowerBEdge Γ H q) =
      (G.orbitQuotient H).edgeLen q :=
  Quotient.inductionOn q fun _ ↦ rfl

/-- Canonical projection `(G.orbitQuotient H).Point → (G.orbitQuotient Γ).Point` for a subgroup
`H ≤ Γ`. -/
def orbitQuotientTowerMap : (G.orbitQuotient H).Point → (G.orbitQuotient Γ).Point
  | .vertex qV => .vertex (orbitQuotientTowerVert Γ H qV)
  | .edge qE t =>
    .edge (orbitQuotientTowerBEdge Γ H qE)
      ⟨t.1, t.2.1, t.2.2.trans_eq (G.edgeLen_orbitQuotientTowerBEdge Γ H qE).symm⟩
  | .ray r _ => r.elim

@[simp, grind =]
theorem orbitQuotientTowerMap_vertex (v : V) :
    G.orbitQuotientTowerMap Γ H (.vertex (Quotient.mk (MulAction.orbitRel H V) v)) =
      .vertex (Quotient.mk (MulAction.orbitRel Γ V) v) := by
  rfl

@[simp, grind =]
theorem orbitQuotientTowerMap_apply_orbitQuotientMk (x : G.Point) :
    G.orbitQuotientTowerMap Γ H (G.orbitQuotientMk H x) = G.orbitQuotientMk Γ x := by
  cases x with
  | vertex v => rfl
  | edge e t =>
    rw [orbitQuotientMk_edge, orbitQuotientTowerMap, orbitQuotientMk_edge]
    exact point_edge_congr rfl rfl
  | ray r _ => exact r.elim

/-- Factoring identity `orbitQuotientTowerMap ∘ orbitQuotientMk H = orbitQuotientMk Γ`. -/
theorem orbitQuotientTowerMap_comp_orbitQuotientMk :
    G.orbitQuotientTowerMap Γ H ∘ G.orbitQuotientMk H = G.orbitQuotientMk Γ :=
  funext (G.orbitQuotientTowerMap_apply_orbitQuotientMk Γ H)

private theorem isQuotientCoveringMap_orbitQuotientMk_subgroup [Fact G.IsPreconnected]
    (hfree : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1)
    {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀) (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e) :
    @IsQuotientCoveringMap G.Point (G.orbitQuotient H).Point _ _
      (G.orbitQuotientMk H) H _
      (@Subgroup.instMulActionSubtypeMem Γ G.Point _ (G.pointMulAction Γ) H) := by
  have hfreeH : ∀ (h : H) (v : V), h • v = v → h = 1 :=
    fun h v hv ↦ Subtype.ext (hfree h.1 v (by simpa [Subgroup.smul_def] using hv))
  have hqH := G.isQuotientCoveringMap_orbitQuotientMk H hfreeH hℓ₀_pos hℓ₀
  let _ : MulAction H G.Point :=
    @Subgroup.instMulActionSubtypeMem Γ G.Point _ (G.pointMulAction Γ) H
  have hact : ∀ (h : H) (x : G.Point), h • x = G.smulPoint H h x := fun h x ↦ by
    cases x <;> rfl
  refine
    { toIsQuotientMap := hqH.toIsQuotientMap
      continuous_const_smul := fun h ↦ by
        rw [show (fun x : G.Point ↦ h • x) = (fun x ↦ G.smulPoint H h x) from funext (hact h)]
        exact hqH.continuous_const_smul h
      apply_eq_iff_mem_orbit := fun {e₁ e₂} ↦ by
        rw [hqH.apply_eq_iff_mem_orbit]
        exact ⟨fun ⟨h, hh⟩ ↦ ⟨h, (hact h e₂).trans hh⟩,
          fun ⟨h, hh⟩ ↦ ⟨h, (hact h e₂).symm.trans hh⟩⟩
      disjoint := fun x ↦ by
        obtain ⟨U, hU, hdisj⟩ := hqH.disjoint x
        refine ⟨U, hU, fun h ⟨y, ⟨u, hu, hy⟩, hyU⟩ ↦ hdisj h ⟨y, ⟨u, hu, ?_⟩, hyU⟩⟩
        exact (hact h u).symm.trans hy }

/-- **Metric-graph subgroup covering tower**: `G.orbitQuotientTowerMap Γ H` is a covering map
whenever `Γ` acts freely on vertices and edge lengths are bounded below by `ℓ₀ > 0`. -/
theorem isCoveringMap_orbitQuotientTowerMap [Fact G.IsPreconnected]
    (hfree : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1)
    {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀) (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e) :
    IsCoveringMap (G.orbitQuotientTowerMap Γ H) := by
  let _ : MulAction H G.Point :=
    @Subgroup.instMulActionSubtypeMem Γ G.Point _ (G.pointMulAction Γ) H
  exact @IsQuotientCoveringMap.isCoveringMap_subgroupQuotientTower
    G.Point (G.orbitQuotient Γ).Point (G.orbitQuotient H).Point _ _ _
    Γ _ (G.pointMulAction Γ) H (G.orbitQuotientMk Γ) (G.orbitQuotientMk H)
    (G.orbitQuotientTowerMap Γ H)
    (G.isQuotientCoveringMap_orbitQuotientMk Γ hfree hℓ₀_pos hℓ₀)
    (G.isQuotientCoveringMap_orbitQuotientMk_subgroup Γ H hfree hℓ₀_pos hℓ₀)
    (G.orbitQuotientTowerMap_comp_orbitQuotientMk Γ H)

/-- Continuity of the subgroup tower projection `G.orbitQuotientTowerMap Γ H`. -/
theorem continuous_orbitQuotientTowerMap [Fact G.IsPreconnected]
    (hfree : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1)
    {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀) (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e) :
    Continuous (G.orbitQuotientTowerMap Γ H) :=
  (G.isCoveringMap_orbitQuotientTowerMap Γ H hfree hℓ₀_pos hℓ₀).continuous

/-- **Metric-graph finite cover tower**: when `H : Subgroup Γ` has finite index,
`G.orbitQuotientTowerMap Γ H` is a `TauCeti.IsFiniteCover`. -/
theorem isFiniteCover_orbitQuotientTowerMap [Fact G.IsPreconnected] [H.FiniteIndex]
    (hfree : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1)
    {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀) (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e) :
    TauCeti.IsFiniteCover (G.orbitQuotientTowerMap Γ H) := by
  let _ : MulAction H G.Point :=
    @Subgroup.instMulActionSubtypeMem Γ G.Point _ (G.pointMulAction Γ) H
  exact @IsQuotientCoveringMap.isFiniteCover_subgroupQuotientTower
    G.Point (G.orbitQuotient Γ).Point (G.orbitQuotient H).Point _ _ _
    Γ _ (G.pointMulAction Γ) H (G.orbitQuotientMk Γ) (G.orbitQuotientMk H)
    (G.orbitQuotientTowerMap Γ H) _
    (G.isQuotientCoveringMap_orbitQuotientMk Γ hfree hℓ₀_pos hℓ₀)
    (G.isQuotientCoveringMap_orbitQuotientMk_subgroup Γ H hfree hℓ₀_pos hℓ₀)
    (G.orbitQuotientTowerMap_comp_orbitQuotientMk Γ H)

/-- Covering degree of `G.orbitQuotientTowerMap Γ H` equals `H.index`. -/
theorem degree_orbitQuotientTowerMap [Fact G.IsPreconnected]
    (hfree : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1)
    {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀) (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e)
    (x : (G.orbitQuotient Γ).Point) :
    (G.isCoveringMap_orbitQuotientTowerMap Γ H hfree hℓ₀_pos hℓ₀).degree x = H.index := by
  let _ : MulAction H G.Point :=
    @Subgroup.instMulActionSubtypeMem Γ G.Point _ (G.pointMulAction Γ) H
  exact @IsQuotientCoveringMap.degree_subgroupQuotientTower
    G.Point (G.orbitQuotient Γ).Point (G.orbitQuotient H).Point _ _ _
    Γ _ (G.pointMulAction Γ) H (G.orbitQuotientMk Γ) (G.orbitQuotientMk H)
    (G.orbitQuotientTowerMap Γ H)
    (G.isQuotientCoveringMap_orbitQuotientMk Γ hfree hℓ₀_pos hℓ₀)
    (G.isQuotientCoveringMap_orbitQuotientMk_subgroup Γ H hfree hℓ₀_pos hℓ₀)
    (G.orbitQuotientTowerMap_comp_orbitQuotientMk Γ H) x

/-- **Metric-graph fundamental-group intertwining**: along `G.orbitQuotientTowerMap Γ H`, the
quotient-covering monodromy homomorphism for `G.orbitQuotientMk Γ` intertwines
`FundamentalGroup.map` with `H.subtype` applied to the monodromy homomorphism for
`G.orbitQuotientMk H`. -/
theorem monodromyGroupHom_orbitQuotientTowerMap [Fact G.IsPreconnected]
    (hfree : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1)
    {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀) (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e)
    (e₀ : G.Point)
    (γ : FundamentalGroup (G.orbitQuotient H).Point (G.orbitQuotientMk H e₀)) :
    let hqG := G.isQuotientCoveringMap_orbitQuotientMk Γ hfree hℓ₀_pos hℓ₀
    let hfreeH : ∀ (h : H) (v : V), h • v = v → h = 1 :=
      fun h v hv ↦ Subtype.ext (hfree h.1 v (by simpa [Subgroup.smul_def] using hv))
    let hqH := G.isQuotientCoveringMap_orbitQuotientMk H hfreeH hℓ₀_pos hℓ₀
    let pC : C((G.orbitQuotient H).Point, (G.orbitQuotient Γ).Point) :=
      ⟨G.orbitQuotientTowerMap Γ H,
        G.continuous_orbitQuotientTowerMap Γ H hfree hℓ₀_pos hℓ₀⟩
    hqG.monodromyGroupHom ⟨e₀, (G.orbitQuotientTowerMap_apply_orbitQuotientMk Γ H e₀).symm⟩
        (FundamentalGroup.map pC (G.orbitQuotientMk H e₀) γ) =
      H.subtype (@IsQuotientCoveringMap.monodromyGroupHom G.Point (G.orbitQuotient H).Point
        _ _ (G.orbitQuotientMk H) H _ (G.pointMulAction H) hqH _ ⟨e₀, rfl⟩ γ) := by
  dsimp only
  let _ : MulAction H G.Point :=
    @Subgroup.instMulActionSubtypeMem Γ G.Point _ (G.pointMulAction Γ) H
  have hqG := G.isQuotientCoveringMap_orbitQuotientMk Γ hfree hℓ₀_pos hℓ₀
  have hqHs := G.isQuotientCoveringMap_orbitQuotientMk_subgroup Γ H hfree hℓ₀_pos hℓ₀
  have hcomp := @IsQuotientCoveringMap.monodromyGroupHom_comp_tower
    G.Point (G.orbitQuotient Γ).Point (G.orbitQuotient H).Point _ _ _
    Γ _ (G.pointMulAction Γ) H (G.orbitQuotientMk Γ) (G.orbitQuotientMk H)
    (G.orbitQuotientTowerMap Γ H) hqG hqHs
    (G.continuous_orbitQuotientTowerMap Γ H hfree hℓ₀_pos hℓ₀)
    (G.orbitQuotientTowerMap_comp_orbitQuotientMk Γ H) e₀ γ
  have hsame : @IsQuotientCoveringMap.monodromyGroupHom G.Point (G.orbitQuotient H).Point
        _ _ (G.orbitQuotientMk H) H _
        (@Subgroup.instMulActionSubtypeMem Γ G.Point _ (G.pointMulAction Γ) H)
        hqHs _ ⟨e₀, rfl⟩ γ =
      @IsQuotientCoveringMap.monodromyGroupHom G.Point (G.orbitQuotient H).Point
        _ _ (G.orbitQuotientMk H) H _ (G.pointMulAction H)
        (G.isQuotientCoveringMap_orbitQuotientMk H
          (fun h v hv ↦ Subtype.ext (hfree h.1 v (by simpa [Subgroup.smul_def] using hv)))
          hℓ₀_pos hℓ₀) _ ⟨e₀, rfl⟩ γ := by
    have heq := @IsQuotientCoveringMap.monodromyGroupHom_of_smul_eq
      G.Point (G.orbitQuotient H).Point _ _ H H _ _ (G.pointMulAction H)
      (@Subgroup.instMulActionSubtypeMem Γ G.Point _ (G.pointMulAction Γ) H)
      (G.orbitQuotientMk H)
      (G.isQuotientCoveringMap_orbitQuotientMk H
        (fun h v hv ↦ Subtype.ext (hfree h.1 v (by simpa [Subgroup.smul_def] using hv)))
        hℓ₀_pos hℓ₀)
      (MulEquiv.refl H) (fun {h x} ↦ by cases x <;> rfl) _ ⟨e₀, rfl⟩ γ
    simpa [MulEquiv.refl_apply] using heq
  rw [hcomp, hsame]

/-- **Metric-graph fundamental-group isomorphism intertwining**: when `G.Point` is simply
connected, `monodromyGroupMulEquiv` intertwines `FundamentalGroup.map` along
`G.orbitQuotientTowerMap Γ H` with `H.subtype`. -/
theorem monodromyGroupMulEquiv_orbitQuotientTowerMap [Fact G.IsPreconnected]
    [SimplyConnectedSpace G.Point] (hfree : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1)
    {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀) (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e)
    (e₀ : G.Point)
    (γ : FundamentalGroup (G.orbitQuotient H).Point (G.orbitQuotientMk H e₀)) :
    let hqG := G.isQuotientCoveringMap_orbitQuotientMk Γ hfree hℓ₀_pos hℓ₀
    let hfreeH : ∀ (h : H) (v : V), h • v = v → h = 1 :=
      fun h v hv ↦ Subtype.ext (hfree h.1 v (by simpa [Subgroup.smul_def] using hv))
    let hqH := G.isQuotientCoveringMap_orbitQuotientMk H hfreeH hℓ₀_pos hℓ₀
    let pC : C((G.orbitQuotient H).Point, (G.orbitQuotient Γ).Point) :=
      ⟨G.orbitQuotientTowerMap Γ H,
        G.continuous_orbitQuotientTowerMap Γ H hfree hℓ₀_pos hℓ₀⟩
    hqG.monodromyGroupMulEquiv ⟨e₀, (G.orbitQuotientTowerMap_apply_orbitQuotientMk Γ H e₀).symm⟩
        (FundamentalGroup.map pC (G.orbitQuotientMk H e₀) γ) =
      H.subtype (@IsQuotientCoveringMap.monodromyGroupMulEquiv G.Point (G.orbitQuotient H).Point
        _ _ (G.orbitQuotientMk H) H _ (G.pointMulAction H) hqH _ _ ⟨e₀, rfl⟩ γ) := by
  dsimp only
  simp only [IsQuotientCoveringMap.monodromyGroupMulEquiv_apply,
    ← IsQuotientCoveringMap.monodromyGroupHom_apply]
  exact G.monodromyGroupHom_orbitQuotientTowerMap Γ H hfree hℓ₀_pos hℓ₀ e₀ γ

end SubgroupTowerMaps

end MetricGraph

/-! ### 3. Average-degree locally-injective covering lemma for generalized graphs -/

namespace PaperLib

namespace SemiEdgeGraph

section AverageDegreeCovering

variable {V₁ : Type*} {D₁ : Type*} {V₂ : Type*} {D₂ : Type*}
  {G₁ : SemiEdgeGraph V₁ D₁} {G₂ : SemiEdgeGraph V₂ D₂}

/-- Local dart injectivity into a `d`-regular target graph bounds every source vertex degree
above by `d`. -/
theorem degree_le_of_injOn_dartSet [Finite D₂] (f : V₁ → V₂) (g : D₁ → D₂)
    (hinc : ∀ d' : D₁, G₂.inc (g d') = f (G₁.inc d'))
    (hloc : ∀ v : V₁, Set.InjOn g (G₁.dartSet v)) {d : ℕ} (hreg : G₂.IsRegularOfDegree d)
    (v : V₁) : G₁.degree v ≤ d := by
  have hmaps : Set.MapsTo g (G₁.dartSet v) (G₂.dartSet (f v)) := fun x hx ↦
    mem_dartSet.mpr ((hinc x).trans (congrArg f (mem_dartSet.mp hx)))
  have hfin : (G₂.dartSet (f v)).Finite := Set.toFinite _
  calc G₁.degree v = (G₁.dartSet v).ncard := G₁.degree_def v
    _ ≤ (G₂.dartSet (f v)).ncard := Set.ncard_le_ncard_of_injOn g hmaps (hloc v) hfin
    _ = G₂.degree (f v) := (G₂.degree_def (f v)).symm
    _ = d := hreg.degree_eq (f v)

/-- **Average-degree rigidity lemma**: if every vertex of `G₁` has degree at most `d` via local
dart injectivity into a `d`-regular graph and `|V₁| * d ≤ |D₁|`, then every vertex of `G₁` has
degree `d`. -/
theorem degree_eq_of_injOn_dartSet_of_card_le [Fintype V₁] [Fintype D₁] [Finite D₂]
    (f : V₁ → V₂) (g : D₁ → D₂) (hinc : ∀ d' : D₁, G₂.inc (g d') = f (G₁.inc d'))
    (hloc : ∀ v : V₁, Set.InjOn g (G₁.dartSet v)) {d : ℕ} (hreg : G₂.IsRegularOfDegree d)
    (havg : Fintype.card V₁ * d ≤ Fintype.card D₁) (v : V₁) : G₁.degree v = d := by
  have hle : ∀ w ∈ (Finset.univ : Finset V₁), G₁.degree w ≤ d :=
    fun w _ ↦ degree_le_of_injOn_dartSet f g hinc hloc hreg w
  have hsum : ∑ w : V₁, G₁.degree w = ∑ _w : V₁, d := by
    refine le_antisymm (Finset.sum_le_sum hle) ?_
    calc ∑ _w : V₁, d = Fintype.card V₁ * d := by simp
      _ ≤ Fintype.card D₁ := havg
      _ = ∑ w : V₁, G₁.degree w := G₁.sum_degree_eq_card_darts.symm
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum v (Finset.mem_univ v)

/-- Under the hypotheses of `degree_eq_of_injOn_dartSet_of_card_le`, `G₁` is `d`-regular. -/
theorem isRegularOfDegree_of_injOn_dartSet_of_card_le [Fintype V₁] [Fintype D₁] [Finite D₂]
    (f : V₁ → V₂) (g : D₁ → D₂) (hinc : ∀ d' : D₁, G₂.inc (g d') = f (G₁.inc d'))
    (hloc : ∀ v : V₁, Set.InjOn g (G₁.dartSet v)) {d : ℕ} (hreg : G₂.IsRegularOfDegree d)
    (havg : Fintype.card V₁ * d ≤ Fintype.card D₁) : G₁.IsRegularOfDegree d :=
  isRegularOfDegree_iff_degree_eq.mpr
    (degree_eq_of_injOn_dartSet_of_card_le f g hinc hloc hreg havg)

/-- **Average-degree locally-injective covering theorem**: a combinatorial morphism `(f, g)`
from a finite generalized graph `G₁` onto a finite `d`-regular generalized graph `G₂` that is
injective on each vertex dart neighborhood and satisfies `|V₁| * d ≤ |D₁|` is a `CoveringMap`. -/
def coveringMapOfInjOnDartSetOfCardLe [Fintype V₁] [Fintype D₁] [Finite D₂]
    (f : V₁ → V₂) (g : D₁ → D₂) (hsurj : Function.Surjective f)
    (hinc : ∀ d' : D₁, G₂.inc (g d') = f (G₁.inc d'))
    (hmate : ∀ d' : D₁, G₂.mate (g d') = g (G₁.mate d'))
    (hloc : ∀ v : V₁, Set.InjOn g (G₁.dartSet v)) {d : ℕ} (hreg : G₂.IsRegularOfDegree d)
    (havg : Fintype.card V₁ * d ≤ Fintype.card D₁) : CoveringMap G₁ G₂ where
  vertMap := f
  dartMap := g
  vertMap_surjective := hsurj
  inc_dartMap := hinc
  mate_dartMap := hmate
  bijOn_dartSet v := by
    have hmaps : Set.MapsTo g (G₁.dartSet v) (G₂.dartSet (f v)) := fun x hx ↦
      mem_dartSet.mpr ((hinc x).trans (congrArg f (mem_dartSet.mp hx)))
    have hfin : (G₂.dartSet (f v)).Finite := Set.toFinite _
    have hdeg1 : (G₁.dartSet v).ncard = d :=
      (G₁.degree_def v).symm.trans (degree_eq_of_injOn_dartSet_of_card_le f g hinc hloc hreg havg v)
    have hdeg2 : (G₂.dartSet (f v)).ncard = d :=
      (G₂.degree_def (f v)).symm.trans (hreg.degree_eq (f v))
    have himg : g '' G₁.dartSet v = G₂.dartSet (f v) := by
      refine Set.eq_of_subset_of_ncard_le hmaps.image_subset ?_ hfin
      rw [(hloc v).ncard_image, hdeg1, hdeg2]
    refine ⟨hmaps, hloc v, fun y hy ↦ ?_⟩
    rwa [← himg] at hy

@[simp]
theorem coveringMapOfInjOnDartSetOfCardLe_vertMap [Fintype V₁] [Fintype D₁] [Finite D₂]
    (f : V₁ → V₂) (g : D₁ → D₂) (hsurj : Function.Surjective f)
    (hinc : ∀ d' : D₁, G₂.inc (g d') = f (G₁.inc d'))
    (hmate : ∀ d' : D₁, G₂.mate (g d') = g (G₁.mate d'))
    (hloc : ∀ v : V₁, Set.InjOn g (G₁.dartSet v)) {d : ℕ} (hreg : G₂.IsRegularOfDegree d)
    (havg : Fintype.card V₁ * d ≤ Fintype.card D₁) :
    (coveringMapOfInjOnDartSetOfCardLe f g hsurj hinc hmate hloc hreg havg).vertMap = f := by
  rfl

@[simp]
theorem coveringMapOfInjOnDartSetOfCardLe_dartMap [Fintype V₁] [Fintype D₁] [Finite D₂]
    (f : V₁ → V₂) (g : D₁ → D₂) (hsurj : Function.Surjective f)
    (hinc : ∀ d' : D₁, G₂.inc (g d') = f (G₁.inc d'))
    (hmate : ∀ d' : D₁, G₂.mate (g d') = g (G₁.mate d'))
    (hloc : ∀ v : V₁, Set.InjOn g (G₁.dartSet v)) {d : ℕ} (hreg : G₂.IsRegularOfDegree d)
    (havg : Fintype.card V₁ * d ≤ Fintype.card D₁) :
    (coveringMapOfInjOnDartSetOfCardLe f g hsurj hinc hmate hloc hreg havg).dartMap = g := by
  rfl

end AverageDegreeCovering

section DipoleBouquetWitness

private def dipoleTwoToBouquetDart : Fin 2 × Fin 2 → Fin 1 × Bool ⊕ Fin 0
  | (0, 0) => Sum.inl (0, false)
  | (0, 1) => Sum.inl (0, true)
  | (1, 0) => Sum.inl (0, true)
  | (1, 1) => Sum.inl (0, false)

/-- Explicit $2$-sheeted covering map from the $2$-vertex $2$-regular dipole `dipole 2` onto
the $1$-vertex $1$-loop bouquet `bouquet 1 0`, constructed via
`coveringMapOfInjOnDartSetOfCardLe`. -/
def dipoleTwoCoveringBouquet : CoveringMap (dipole 2) (bouquet 1 0) :=
  coveringMapOfInjOnDartSetOfCardLe (G₁ := dipole 2) (G₂ := bouquet 1 0)
    (fun _ ↦ ()) dipoleTwoToBouquetDart
    (fun () ↦ ⟨0, rfl⟩)
    (fun _ ↦ rfl)
    (by
      rintro ⟨v, i⟩
      fin_cases v <;> fin_cases i <;> rfl)
    (by
      intro v d₁ hd₁ d₂ hd₂ heq
      rcases d₁ with ⟨v₁, i₁⟩
      rcases d₂ with ⟨v₂, i₂⟩
      simp only [mem_dartSet, dipole_inc] at hd₁ hd₂
      fin_cases v <;> fin_cases v₁ <;> fin_cases v₂ <;> simp at hd₁ hd₂ <;>
        fin_cases i₁ <;> fin_cases i₂ <;> simp [dipoleTwoToBouquetDart] at heq ⊢)
    (isRegularOfDegree_bouquet 1 0)
    (by simp)

/-- Witness verification showing that `dipoleTwoCoveringBouquet` connects a $2$-regular,
parallel-edge, loopless $2$-vertex dipole to a $2$-regular $1$-loop bouquet with a surjective
$2$-to-$1$ vertex fiber and surjective dart map. -/
theorem dipoleTwoCoveringBouquet_properties :
    (dipole 2).IsRegularOfDegree 2 ∧ ¬ (dipole 2).NoParallelEdges ∧
      (bouquet 1 0).IsRegularOfDegree 2 ∧
      Fintype.card {v : Fin 2 // dipoleTwoCoveringBouquet.vertMap v = ()} = 2 ∧
      Function.Surjective dipoleTwoCoveringBouquet.dartMap := by
  refine ⟨isRegularOfDegree_dipole 2, not_noParallelEdges_dipole le_rfl,
    isRegularOfDegree_bouquet 1 0, ?_, dipoleTwoCoveringBouquet.dartMap_surjective⟩
  rw [Fintype.card_subtype]
  rfl

end DipoleBouquetWitness

end SemiEdgeGraph

end PaperLib
