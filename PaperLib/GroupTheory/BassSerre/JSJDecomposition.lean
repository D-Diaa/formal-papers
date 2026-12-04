module

public import PaperLib.GroupTheory.Pushout.Amalgamated
public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.Algebra.Order.Field.OrbifoldDeficit
public import TauCeti.GroupTheory.CSA
public import TauCeti.GroupTheory.GTree.Basic
public import TauCeti.GroupTheory.GTree.Line
public import TauCeti.GroupTheory.HNNExtension.DehnTwist

import Mathlib.Data.ZMod.Basic

/-!
# JSJ Decompositions, Quadratically Hanging Subgroups, $\mathcal{A}$-Domination, and Modular Groups

This module defines the Bass–Serre and JSJ-theoretic carriers for splittings of a group $G$ over a
family $\mathcal{A}$ of edge subgroups relative to a family $\mathcal{H}$ of elliptic subgroups:

1. **Universal ellipticity and JSJ trees** (`Group.IsUniversallyEllipticSubgroup`,
   `TauCeti.GTree.IsUniversallyElliptic`, `Group.IsJSJTree`, `Group.IsRigidVertex`,
   `Group.IsFlexibleVertex`): universally elliptic subgroups and $(\mathcal{A}, \mathcal{H})$-trees,
   the JSJ deformation space, and the dichotomy between rigid and flexible vertices.
2. **Compact hyperbolic $2$-orbifolds and quadratically hanging (QH) subgroups**
   (`Group.HyperbolicOrbifold2Signature`, `Group.HyperbolicOrbifold2Signature.FundamentalGroup`,
   `Group.IsQuadraticallyHangingVertex`, `Group.IsQuadraticallyHangingSubgroup`): compact
   hyperbolic $2$-orbifold signatures (orientable or non-orientable, with cone points and boundary
   components), their presented fundamental groups, boundary and extended boundary subgroups, and
   QH vertex stabilizers $1 \to F \to Q \to \pi_1(\Sigma) \to 1$.
3. **$\mathcal{A}$-domination** (`TauCeti.GTree.ADominates`): Guirardel–Levitt's strong domination
   relation between $(\mathcal{A}, \mathcal{H})$-trees.
4. **Dehn twists and the modular group** (`TauCeti.GTree.IsEdgeCollapse`,
   `Group.IsDehnTwistOnEdge`, `Group.DehnTwistOnSplitting`, `Group.IsNaturalExtensionOnVertex`,
   `Group.incidentEdgeSubgroup`, `Group.peripheralSubgroup`, `Group.modularSubgroup`): one-edge
   collapses, amalgam and HNN Dehn twists, natural extensions of vertex automorphisms, peripheral
   subgroups $K_v = \bigcap \{\ker \phi \mid \phi : G_v \to \mathbb{Z},\, E_v \le \ker \phi\}$,
   and the modular subgroup $\mathrm{Mod}(G, T) \le \mathrm{Aut}(G)$.

## Main declarations

- `Group.IsUniversallyEllipticSubgroup`, `TauCeti.GTree.IsUniversallyElliptic`, `Group.IsJSJTree`,
  `Group.IsRigidVertex`, `Group.IsFlexibleVertex`.
- `Group.HyperbolicOrbifold2Signature`, `Group.HyperbolicOrbifold2Signature.orbifoldEulerChar`,
  `Group.HyperbolicOrbifold2Signature.IsHyperbolic`,
  `Group.HyperbolicOrbifold2Signature.FundamentalGroup`,
  `Group.HyperbolicOrbifold2Signature.IsBoundarySubgroup`,
  `Group.HyperbolicOrbifold2Signature.IsExtendedBoundarySubgroup`,
  `Group.IsQuadraticallyHangingVertex`, `Group.IsQuadraticallyHangingSubgroup`.
- `TauCeti.GTree.ADominates`.
- `TauCeti.GTree.IsEdgeCollapse`, `Group.IsDehnTwistOnEdge`, `Group.DehnTwistOnSplitting`,
  `Group.IsNaturalExtensionOnVertex`, `Group.incidentEdgeSubgroup`, `Group.peripheralSubgroup`,
  `Group.modularSubgroup`.
- Concrete 0-axiom positive and negative witnesses (via `TauCeti.GTree.point`, `TauCeti.GTree.line`,
  the Hurwitz $(2, 3, 7)$ orbifold, the closed torus, and $\mathbb{Z}/3\mathbb{Z}$).

## Axioms

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

universe u v u' v' w

open TauCeti

/-! ### 1. Universal Ellipticity, JSJ Trees, Rigid and Flexible Vertices -/

namespace Group

/-- A subgroup $E \le G$ is *universally elliptic* over $\mathcal{A}$ relative to $\mathcal{H}$
if $E$ is elliptic in every $(\mathcal{A}, \mathcal{H})$-tree. -/
def IsUniversallyEllipticSubgroup (G : Type w) [Group G]
    (𝒜 ℋ : Set (Subgroup G)) (E : Subgroup G) : Prop :=
  ∀ T : TauCeti.GTree.{u, v} G, T.IsRelative 𝒜 ℋ → T.IsEllipticSubgroup E

/-- Definitional unfolding of `Group.IsUniversallyEllipticSubgroup`. -/
theorem isUniversallyEllipticSubgroup_def (G : Type w) [Group G]
    (𝒜 ℋ : Set (Subgroup G)) (E : Subgroup G) :
    IsUniversallyEllipticSubgroup.{u, v} G 𝒜 ℋ E =
      (∀ T : TauCeti.GTree.{u, v} G, T.IsRelative 𝒜 ℋ → T.IsEllipticSubgroup E) := by rfl

/-- Characterization of `Group.IsUniversallyEllipticSubgroup`. -/
@[simp]
theorem isUniversallyEllipticSubgroup_iff {G : Type w} [Group G]
    {𝒜 ℋ : Set (Subgroup G)} {E : Subgroup G} :
    IsUniversallyEllipticSubgroup.{u, v} G 𝒜 ℋ E ↔
      ∀ T : TauCeti.GTree.{u, v} G, T.IsRelative 𝒜 ℋ → T.IsEllipticSubgroup E := Iff.rfl

/-- The trivial subgroup is always universally elliptic. -/
theorem isUniversallyEllipticSubgroup_bot (G : Type w) [Group G] (𝒜 ℋ : Set (Subgroup G)) :
    IsUniversallyEllipticSubgroup.{u, v} G 𝒜 ℋ ⊥ :=
  fun T _ ↦ T.isEllipticSubgroup_bot

/-- Every subgroup in $\mathcal{H}$ is universally elliptic over $\mathcal{A}$ relative to
$\mathcal{H}$. -/
theorem isUniversallyEllipticSubgroup_of_mem {G : Type w} [Group G]
    {𝒜 ℋ : Set (Subgroup G)} {H : Subgroup G} (hH : H ∈ ℋ) :
    IsUniversallyEllipticSubgroup.{u, v} G 𝒜 ℋ H :=
  fun _ hT ↦ hT.isEllipticSubgroup hH

/-- Subgroups of universally elliptic subgroups are universally elliptic. -/
theorem IsUniversallyEllipticSubgroup.mono {G : Type w} [Group G]
    {𝒜 ℋ : Set (Subgroup G)} {E F : Subgroup G}
    (hE : IsUniversallyEllipticSubgroup.{u, v} G 𝒜 ℋ E) (hFE : F ≤ E) :
    IsUniversallyEllipticSubgroup.{u, v} G 𝒜 ℋ F :=
  fun T hT ↦ (hE T hT).mono hFE

/-- Conjugates of universally elliptic subgroups are universally elliptic. -/
theorem IsUniversallyEllipticSubgroup.map_conj {G : Type w} [Group G]
    {𝒜 ℋ : Set (Subgroup G)} {E : Subgroup G}
    (hE : IsUniversallyEllipticSubgroup.{u, v} G 𝒜 ℋ E) (g : G) :
    IsUniversallyEllipticSubgroup.{u, v} G 𝒜 ℋ (E.map (MulAut.conj g : G →* G)) :=
  fun T hT ↦ (hE T hT).map_conj g

end Group

namespace TauCeti.GTree

variable {G : Type w} [Group G]

/-- A $G$-tree $T$ is *universally elliptic* over $\mathcal{A}$ relative to $\mathcal{H}$ if it is
an $(\mathcal{A}, \mathcal{H})$-tree whose every dart stabilizer is universally elliptic. -/
def IsUniversallyElliptic (𝒜 ℋ : Set (Subgroup G)) (T : GTree.{u, v} G) : Prop :=
  T.IsRelative 𝒜 ℋ ∧
    ∀ e : T.E, Group.IsUniversallyEllipticSubgroup.{u', v'} G 𝒜 ℋ (MulAction.stabilizer G e)

/-- Definitional unfolding of `TauCeti.GTree.IsUniversallyElliptic`. -/
theorem isUniversallyElliptic_def (𝒜 ℋ : Set (Subgroup G)) (T : GTree.{u, v} G) :
    T.IsUniversallyElliptic.{u, v, u', v'} 𝒜 ℋ =
      (T.IsRelative 𝒜 ℋ ∧
        ∀ e : T.E, Group.IsUniversallyEllipticSubgroup.{u', v'} G 𝒜 ℋ
          (MulAction.stabilizer G e)) := by rfl

/-- Characterization of `TauCeti.GTree.IsUniversallyElliptic`. -/
@[simp]
theorem isUniversallyElliptic_iff {𝒜 ℋ : Set (Subgroup G)} {T : GTree.{u, v} G} :
    T.IsUniversallyElliptic.{u, v, u', v'} 𝒜 ℋ ↔
      T.IsRelative 𝒜 ℋ ∧
        ∀ e : T.E, Group.IsUniversallyEllipticSubgroup.{u', v'} G 𝒜 ℋ
          (MulAction.stabilizer G e) := Iff.rfl

variable (G) in
/-- The one-vertex tree `TauCeti.GTree.point G` is universally elliptic for every $(\mathcal{A},
\mathcal{H})$. -/
theorem point_isUniversallyElliptic (𝒜 ℋ : Set (Subgroup G)) :
    (point.{u, v} G).IsUniversallyElliptic.{u, v, u', v'} 𝒜 ℋ := by
  refine ⟨point_isRelative G 𝒜 ℋ, fun e ↦ ?_⟩
  exfalso
  let x : Quiver.Hom ((point.{u, v} G).src e) ((point.{u, v} G).src e) :=
    ⟨e, rfl, Subsingleton.elim _ _⟩
  have h := (SerreGraph.IsTree.isAcyclic _ (point.{u, v} G).isTree).eq_of_isReduced
    (SerreGraph.Path.isReduced_toPath _ x) (SerreGraph.Path.isReduced_nil _ _)
  have hlen := congrArg Quiver.Path.length h
  simp at hlen

/-- A $G$-tree $T$ *$\mathcal{A}$-dominates* $T'$ (Guirardel–Levitt small domination) if:
1. $T$ dominates $T'$;
2. every dart stabilizer of $T'$ is elliptic in $T$;
3. every subgroup elliptic in $T'$ but not in $T$ belongs to $\mathcal{A}$. -/
def ADominates (𝒜 : Set (Subgroup G)) (T : GTree.{u, v} G) (T' : GTree.{u', v'} G) : Prop :=
  T.Dominates T' ∧
    (∀ e : T'.E, T.IsEllipticSubgroup (MulAction.stabilizer G e)) ∧
    (∀ H : Subgroup G, T'.IsEllipticSubgroup H → ¬ T.IsEllipticSubgroup H → H ∈ 𝒜)

/-- Definitional unfolding of `TauCeti.GTree.ADominates`. -/
theorem aDominates_def (𝒜 : Set (Subgroup G)) (T : GTree.{u, v} G) (T' : GTree.{u', v'} G) :
    T.ADominates 𝒜 T' =
      (T.Dominates T' ∧
        (∀ e : T'.E, T.IsEllipticSubgroup (MulAction.stabilizer G e)) ∧
        (∀ H : Subgroup G, T'.IsEllipticSubgroup H → ¬ T.IsEllipticSubgroup H → H ∈ 𝒜)) := by rfl

/-- Characterization of `TauCeti.GTree.ADominates`. -/
@[simp]
theorem aDominates_iff {𝒜 : Set (Subgroup G)} {T : GTree.{u, v} G} {T' : GTree.{u', v'} G} :
    T.ADominates 𝒜 T' ↔
      T.Dominates T' ∧
        (∀ e : T'.E, T.IsEllipticSubgroup (MulAction.stabilizer G e)) ∧
        (∀ H : Subgroup G, T'.IsEllipticSubgroup H → ¬ T.IsEllipticSubgroup H → H ∈ 𝒜) := Iff.rfl

/-- Every $G$-tree $\mathcal{A}$-dominates itself. -/
theorem ADominates.refl (𝒜 : Set (Subgroup G)) (T : GTree.{u, v} G) :
    T.ADominates 𝒜 T :=
  ⟨GTree.Dominates.refl T,
    fun e ↦ GTree.isEllipticSubgroup_iff.mpr ⟨T.src e, fun g hg ↦ by
      rw [MulAction.mem_stabilizer_iff] at hg ⊢
      rw [← T.src_smul, hg]⟩,
    fun _ h1 h2 ↦ absurd h1 h2⟩

/-- $\mathcal{A}$-domination implies domination. -/
theorem ADominates.dominates {𝒜 : Set (Subgroup G)} {T : GTree.{u, v} G} {T' : GTree.{u', v'} G}
    (h : T.ADominates 𝒜 T') : T.Dominates T' :=
  h.1

/-- $\mathcal{A}$-domination is monotone in $\mathcal{A}$. -/
theorem ADominates.mono {𝒜 𝒜' : Set (Subgroup G)} {T : GTree.{u, v} G} {T' : GTree.{u', v'} G}
    (h : T.ADominates 𝒜 T') (h𝒜 : 𝒜 ⊆ 𝒜') : T.ADominates 𝒜' T' :=
  ⟨h.1, h.2.1, fun H h1 h2 ↦ h𝒜 (h.2.2 H h1 h2)⟩

end TauCeti.GTree

namespace Group

/-- A $G$-tree $T$ is a *JSJ tree* of $G$ over $\mathcal{A}$ relative to $\mathcal{H}$ if it is a
universally elliptic $(\mathcal{A}, \mathcal{H})$-tree dominating every universally elliptic
$(\mathcal{A}, \mathcal{H})$-tree. -/
def IsJSJTree (G : Type w) [Group G] (𝒜 ℋ : Set (Subgroup G))
    (T : TauCeti.GTree.{u, v} G) : Prop :=
  T.IsUniversallyElliptic.{u, v, u', v'} 𝒜 ℋ ∧
    ∀ T' : TauCeti.GTree.{u', v'} G,
      T'.IsUniversallyElliptic.{u', v', u', v'} 𝒜 ℋ → T.Dominates T'

/-- Definitional unfolding of `Group.IsJSJTree`. -/
theorem isJSJTree_def (G : Type w) [Group G] (𝒜 ℋ : Set (Subgroup G))
    (T : TauCeti.GTree.{u, v} G) :
    IsJSJTree.{u, v, u', v'} G 𝒜 ℋ T =
      (T.IsUniversallyElliptic.{u, v, u', v'} 𝒜 ℋ ∧
        ∀ T' : TauCeti.GTree.{u', v'} G,
          T'.IsUniversallyElliptic.{u', v', u', v'} 𝒜 ℋ → T.Dominates T') := by rfl

/-- Characterization of `Group.IsJSJTree`. -/
@[simp]
theorem isJSJTree_iff {G : Type w} [Group G] {𝒜 ℋ : Set (Subgroup G)}
    {T : TauCeti.GTree.{u, v} G} :
    IsJSJTree.{u, v, u', v'} G 𝒜 ℋ T ↔
      T.IsUniversallyElliptic.{u, v, u', v'} 𝒜 ℋ ∧
        ∀ T' : TauCeti.GTree.{u', v'} G,
          T'.IsUniversallyElliptic.{u', v', u', v'} 𝒜 ℋ → T.Dominates T' := Iff.rfl

/-- Two JSJ trees in the same universe belong to the same deformation space. -/
theorem IsJSJTree.sameDeformationSpace {G : Type w} [Group G] {𝒜 ℋ : Set (Subgroup G)}
    {T₁ T₂ : TauCeti.GTree.{u, v} G}
    (h₁ : IsJSJTree.{u, v, u, v} G 𝒜 ℋ T₁) (h₂ : IsJSJTree.{u, v, u, v} G 𝒜 ℋ T₂) :
    T₁.SameDeformationSpace T₂ :=
  GTree.sameDeformationSpace_iff.mpr ⟨h₁.2 T₂ h₂.1, h₂.2 T₁ h₁.1⟩

/-- A vertex $v$ of a $G$-tree $T$ is *rigid* over $\mathcal{A}$ relative to $\mathcal{H}$ if its
stabilizer $G_v$ is universally elliptic. -/
def IsRigidVertex (G : Type w) [Group G] (𝒜 ℋ : Set (Subgroup G))
    (T : TauCeti.GTree.{u, v} G) (v : T.V) : Prop :=
  IsUniversallyEllipticSubgroup.{u', v'} G 𝒜 ℋ (MulAction.stabilizer G v)

/-- Definitional unfolding of `Group.IsRigidVertex`. -/
theorem isRigidVertex_def (G : Type w) [Group G] (𝒜 ℋ : Set (Subgroup G))
    (T : TauCeti.GTree.{u, v} G) (v : T.V) :
    IsRigidVertex.{u, v, u', v'} G 𝒜 ℋ T v =
      IsUniversallyEllipticSubgroup.{u', v'} G 𝒜 ℋ (MulAction.stabilizer G v) := by rfl

/-- Characterization of `Group.IsRigidVertex`. -/
@[simp]
theorem isRigidVertex_iff {G : Type w} [Group G] {𝒜 ℋ : Set (Subgroup G)}
    {T : TauCeti.GTree.{u, v} G} {v : T.V} :
    IsRigidVertex.{u, v, u', v'} G 𝒜 ℋ T v ↔
      IsUniversallyEllipticSubgroup.{u', v'} G 𝒜 ℋ (MulAction.stabilizer G v) := Iff.rfl

/-- A vertex $v$ of a $G$-tree $T$ is *flexible* over $\mathcal{A}$ relative to $\mathcal{H}$ if
it is not rigid. -/
def IsFlexibleVertex (G : Type w) [Group G] (𝒜 ℋ : Set (Subgroup G))
    (T : TauCeti.GTree.{u, v} G) (v : T.V) : Prop :=
  ¬ IsRigidVertex.{u, v, u', v'} G 𝒜 ℋ T v

/-- Definitional unfolding of `Group.IsFlexibleVertex`. -/
theorem isFlexibleVertex_def (G : Type w) [Group G] (𝒜 ℋ : Set (Subgroup G))
    (T : TauCeti.GTree.{u, v} G) (v : T.V) :
    IsFlexibleVertex.{u, v, u', v'} G 𝒜 ℋ T v =
      ¬ IsRigidVertex.{u, v, u', v'} G 𝒜 ℋ T v := by rfl

/-- Characterization of `Group.IsFlexibleVertex`. -/
@[simp]
theorem isFlexibleVertex_iff {G : Type w} [Group G] {𝒜 ℋ : Set (Subgroup G)}
    {T : TauCeti.GTree.{u, v} G} {v : T.V} :
    IsFlexibleVertex.{u, v, u', v'} G 𝒜 ℋ T v ↔
      ¬ IsRigidVertex.{u, v, u', v'} G 𝒜 ℋ T v := Iff.rfl

/-! ### 2. Compact Hyperbolic $2$-Orbifolds and Quadratically Hanging Subgroups -/

section QuadraticallyHanging

/-- Signature of a compact connected $2$-orbifold $\Sigma$ with cone points and circle boundary
components: orientability flag, underlying genus $g$ (number of handles if orientable, or crosscaps
if non-orientable), list of cone orders $[m_1, \dots, m_r]$ with $m_j \ge 2$, and number $b$ of
boundary components. -/
@[ext]
structure HyperbolicOrbifold2Signature where
  /-- `true` for orientable underlying surface, `false` for non-orientable. -/
  orientable : Bool
  /-- Genus $g$ (handles when orientable, crosscaps when non-orientable). -/
  genus : ℕ
  /-- Cone-point orders $[m_1, \dots, m_r]$. -/
  conePeriods : List ℕ
  /-- Number $b$ of boundary circles. -/
  boundaryCount : ℕ
  deriving DecidableEq

namespace HyperbolicOrbifold2Signature

/-- Orbifold Euler characteristic $\chi(\Sigma) = 2 - \varepsilon g - b - \sum_j (1 - 1/m_j)$,
where $\varepsilon = 2$ if $\Sigma$ is orientable and $\varepsilon = 1$ otherwise. -/
def orbifoldEulerChar (σ : HyperbolicOrbifold2Signature) : ℚ :=
  2 - (if σ.orientable then (2 : ℚ) else 1) * (σ.genus : ℚ) - (σ.boundaryCount : ℚ) -
    (σ.conePeriods.map fun m : ℕ ↦ (1 : ℚ) - 1 / (m : ℚ)).sum

/-- Definitional unfolding of `Group.HyperbolicOrbifold2Signature.orbifoldEulerChar`. -/
theorem orbifoldEulerChar_def (σ : HyperbolicOrbifold2Signature) :
    σ.orbifoldEulerChar =
      2 - (if σ.orientable then (2 : ℚ) else 1) * (σ.genus : ℚ) - (σ.boundaryCount : ℚ) -
        (σ.conePeriods.map fun m : ℕ ↦ (1 : ℚ) - 1 / (m : ℚ)).sum := by rfl

/-- A compact $2$-orbifold signature is *hyperbolic* if $g \ge 1$ when non-orientable, every cone
order satisfies $m_j \ge 2$, and $\chi(\Sigma) < 0$. -/
def IsHyperbolic (σ : HyperbolicOrbifold2Signature) : Prop :=
  (σ.orientable = false → 1 ≤ σ.genus) ∧
    (∀ m ∈ σ.conePeriods, 2 ≤ m) ∧
    σ.orbifoldEulerChar < 0

/-- Definitional unfolding of `Group.HyperbolicOrbifold2Signature.IsHyperbolic`. -/
theorem isHyperbolic_def (σ : HyperbolicOrbifold2Signature) :
    σ.IsHyperbolic =
      ((σ.orientable = false → 1 ≤ σ.genus) ∧
        (∀ m ∈ σ.conePeriods, 2 ≤ m) ∧
        σ.orbifoldEulerChar < 0) := by rfl

/-- Characterization of `Group.HyperbolicOrbifold2Signature.IsHyperbolic`. -/
@[simp]
theorem isHyperbolic_iff {σ : HyperbolicOrbifold2Signature} :
    σ.IsHyperbolic ↔
      (σ.orientable = false → 1 ≤ σ.genus) ∧
        (∀ m ∈ σ.conePeriods, 2 ≤ m) ∧
        σ.orbifoldEulerChar < 0 := Iff.rfl

/-- Surface generator index type: pairs `Fin g ⊕ Fin g` in the orientable case, and crosscap
generators `Fin g` in the non-orientable case. -/
abbrev SurfaceGen (σ : HyperbolicOrbifold2Signature) : Type :=
  if σ.orientable then Fin σ.genus ⊕ Fin σ.genus else Fin σ.genus

/-- Full finite generator index type for the orbifold fundamental group $\pi_1(\Sigma)$: surface
generators, cone generators, and boundary generators. -/
abbrev Gen (σ : HyperbolicOrbifold2Signature) : Type :=
  σ.SurfaceGen ⊕ (Fin σ.conePeriods.length ⊕ Fin σ.boundaryCount)

/-- The surface product word $\prod_i [a_i, b_i]$ (orientable) or $\prod_i a_i^2$
(non-orientable) in `FreeGroup σ.Gen`. -/
def surfaceRelWord (σ : HyperbolicOrbifold2Signature) : FreeGroup σ.Gen :=
  if h : σ.orientable then
    (List.finRange σ.genus).foldr (fun i acc ↦
      let a := FreeGroup.of (Sum.inl (cast (by unfold SurfaceGen; simp [h])
        (Sum.inl i : Fin σ.genus ⊕ Fin σ.genus)))
      let b := FreeGroup.of (Sum.inl (cast (by unfold SurfaceGen; simp [h])
        (Sum.inr i : Fin σ.genus ⊕ Fin σ.genus)))
      a * b * a⁻¹ * b⁻¹ * acc) 1
  else
    (List.finRange σ.genus).foldr (fun i acc ↦
      let a := FreeGroup.of (Sum.inl (cast (by unfold SurfaceGen; simp [h]) i))
      a * a * acc) 1

/-- Definitional unfolding of `Group.HyperbolicOrbifold2Signature.surfaceRelWord`. -/
theorem surfaceRelWord_def (σ : HyperbolicOrbifold2Signature) :
    σ.surfaceRelWord =
      if h : σ.orientable then
        (List.finRange σ.genus).foldr (fun i acc ↦
          let a := FreeGroup.of (Sum.inl (cast (by unfold SurfaceGen; simp [h])
            (Sum.inl i : Fin σ.genus ⊕ Fin σ.genus)))
          let b := FreeGroup.of (Sum.inl (cast (by unfold SurfaceGen; simp [h])
            (Sum.inr i : Fin σ.genus ⊕ Fin σ.genus)))
          a * b * a⁻¹ * b⁻¹ * acc) 1
      else
        (List.finRange σ.genus).foldr (fun i acc ↦
          let a := FreeGroup.of (Sum.inl (cast (by unfold SurfaceGen; simp [h]) i))
          a * a * acc) 1 := by rfl

/-- The cone product word $\prod_j c_j$ in `FreeGroup σ.Gen`. -/
def coneWord (σ : HyperbolicOrbifold2Signature) : FreeGroup σ.Gen :=
  (List.finRange σ.conePeriods.length).foldr
    (fun j acc ↦ FreeGroup.of (Sum.inr (Sum.inl j)) * acc) 1

/-- Definitional unfolding of `Group.HyperbolicOrbifold2Signature.coneWord`. -/
theorem coneWord_def (σ : HyperbolicOrbifold2Signature) :
    σ.coneWord =
      (List.finRange σ.conePeriods.length).foldr
        (fun j acc ↦ FreeGroup.of (Sum.inr (Sum.inl j)) * acc) 1 := by rfl

/-- The boundary product word $\prod_k d_k$ in `FreeGroup σ.Gen`. -/
def boundaryWord (σ : HyperbolicOrbifold2Signature) : FreeGroup σ.Gen :=
  (List.finRange σ.boundaryCount).foldr
    (fun k acc ↦ FreeGroup.of (Sum.inr (Sum.inr k)) * acc) 1

/-- Definitional unfolding of `Group.HyperbolicOrbifold2Signature.boundaryWord`. -/
theorem boundaryWord_def (σ : HyperbolicOrbifold2Signature) :
    σ.boundaryWord =
      (List.finRange σ.boundaryCount).foldr
        (fun k acc ↦ FreeGroup.of (Sum.inr (Sum.inr k)) * acc) 1 := by rfl

/-- The defining relator set of $\pi_1(\Sigma)$: the surface-cone-boundary relation together with
the torsion relators $c_j^{m_j} = 1$ for every cone point $j$. -/
def relatorSet (σ : HyperbolicOrbifold2Signature) : Set (FreeGroup σ.Gen) :=
  {σ.surfaceRelWord * σ.coneWord * σ.boundaryWord} ∪
    Set.range (fun j : Fin σ.conePeriods.length ↦
      (FreeGroup.of (Sum.inr (Sum.inl j))) ^ σ.conePeriods[j.1])

/-- Definitional unfolding of `Group.HyperbolicOrbifold2Signature.relatorSet`. -/
theorem relatorSet_def (σ : HyperbolicOrbifold2Signature) :
    σ.relatorSet =
      {σ.surfaceRelWord * σ.coneWord * σ.boundaryWord} ∪
        Set.range (fun j : Fin σ.conePeriods.length ↦
          (FreeGroup.of (Sum.inr (Sum.inl j))) ^ σ.conePeriods[j.1]) := by rfl

/-- The orbifold fundamental group $\pi_1(\Sigma)$ presented by generators `σ.Gen` and relators
`σ.relatorSet`. -/
abbrev FundamentalGroup (σ : HyperbolicOrbifold2Signature) : Type :=
  PresentedGroup σ.relatorSet

/-- The $k$-th canonical boundary generator $d_k \in \pi_1(\Sigma)$. -/
def boundaryGen (σ : HyperbolicOrbifold2Signature) (k : Fin σ.boundaryCount) :
    σ.FundamentalGroup :=
  PresentedGroup.of (Sum.inr (Sum.inr k))

/-- Definitional unfolding of `Group.HyperbolicOrbifold2Signature.boundaryGen`. -/
theorem boundaryGen_def (σ : HyperbolicOrbifold2Signature) (k : Fin σ.boundaryCount) :
    σ.boundaryGen k = PresentedGroup.of (Sum.inr (Sum.inr k)) := by rfl

/-- The $k$-th standard boundary subgroup $\langle d_k \rangle \le \pi_1(\Sigma)$. -/
def boundarySubgroup (σ : HyperbolicOrbifold2Signature) (k : Fin σ.boundaryCount) :
    Subgroup σ.FundamentalGroup :=
  Subgroup.zpowers (σ.boundaryGen k)

/-- Definitional unfolding of `Group.HyperbolicOrbifold2Signature.boundarySubgroup`. -/
theorem boundarySubgroup_def (σ : HyperbolicOrbifold2Signature) (k : Fin σ.boundaryCount) :
    σ.boundarySubgroup k = Subgroup.zpowers (σ.boundaryGen k) := by rfl

/-- A subgroup $B \le \pi_1(\Sigma)$ is a *boundary subgroup* if it is conjugate to
$\langle d_k \rangle$ for some boundary component $k$. -/
def IsBoundarySubgroup (σ : HyperbolicOrbifold2Signature) (B : Subgroup σ.FundamentalGroup) :
    Prop :=
  ∃ (k : Fin σ.boundaryCount) (x : σ.FundamentalGroup),
    B = (σ.boundarySubgroup k).map (MulAut.conj x : σ.FundamentalGroup →* σ.FundamentalGroup)

/-- Definitional unfolding of `Group.HyperbolicOrbifold2Signature.IsBoundarySubgroup`. -/
theorem isBoundarySubgroup_def (σ : HyperbolicOrbifold2Signature)
    (B : Subgroup σ.FundamentalGroup) :
    σ.IsBoundarySubgroup B =
      (∃ (k : Fin σ.boundaryCount) (x : σ.FundamentalGroup),
        B = (σ.boundarySubgroup k).map
          (MulAut.conj x : σ.FundamentalGroup →* σ.FundamentalGroup)) := by rfl

/-- Characterization of `Group.HyperbolicOrbifold2Signature.IsBoundarySubgroup`. -/
@[simp]
theorem isBoundarySubgroup_iff {σ : HyperbolicOrbifold2Signature}
    {B : Subgroup σ.FundamentalGroup} :
    σ.IsBoundarySubgroup B ↔
      ∃ (k : Fin σ.boundaryCount) (x : σ.FundamentalGroup),
        B = (σ.boundarySubgroup k).map
          (MulAut.conj x : σ.FundamentalGroup →* σ.FundamentalGroup) := Iff.rfl

/-- A subgroup $H \le \pi_1(\Sigma)$ is an *extended boundary subgroup* if $H$ is finite or
contained in a boundary subgroup of $\pi_1(\Sigma)$. -/
def IsExtendedBoundarySubgroup (σ : HyperbolicOrbifold2Signature)
    (H : Subgroup σ.FundamentalGroup) : Prop :=
  Finite H ∨ ∃ B : Subgroup σ.FundamentalGroup, σ.IsBoundarySubgroup B ∧ H ≤ B

/-- Definitional unfolding of `Group.HyperbolicOrbifold2Signature.IsExtendedBoundarySubgroup`. -/
theorem isExtendedBoundarySubgroup_def (σ : HyperbolicOrbifold2Signature)
    (H : Subgroup σ.FundamentalGroup) :
    σ.IsExtendedBoundarySubgroup H =
      (Finite H ∨ ∃ B : Subgroup σ.FundamentalGroup, σ.IsBoundarySubgroup B ∧ H ≤ B) := by rfl

/-- Characterization of `Group.HyperbolicOrbifold2Signature.IsExtendedBoundarySubgroup`. -/
@[simp]
theorem isExtendedBoundarySubgroup_iff {σ : HyperbolicOrbifold2Signature}
    {H : Subgroup σ.FundamentalGroup} :
    σ.IsExtendedBoundarySubgroup H ↔
      Finite H ∨ ∃ B : Subgroup σ.FundamentalGroup, σ.IsBoundarySubgroup B ∧ H ≤ B := Iff.rfl

end HyperbolicOrbifold2Signature

/-- A vertex $v$ of a $G$-tree $T$ is *quadratically hanging* (QH) over $\mathcal{A}$ relative to
$\mathcal{H}$ with fiber $F \le G_v$ if $T$ is an $(\mathcal{A}, \mathcal{H})$-tree, there exist
a compact hyperbolic $2$-orbifold signature $\sigma$ and an epimorphism
$\pi : G_v \twoheadrightarrow \pi_1(\Sigma_\sigma)$ with kernel $F$, and every dart stabilizer
$G_e$ incident to $v$ ($\mathrm{src}(e) = v$) maps under $\pi$ into an extended boundary subgroup
of $\pi_1(\Sigma_\sigma)$. -/
def IsQuadraticallyHangingVertexWithFiber {G : Type w} [Group G]
    (𝒜 ℋ : Set (Subgroup G)) (T : TauCeti.GTree.{u, v} G) (v : T.V)
    (F : Subgroup (MulAction.stabilizer G v)) : Prop :=
  T.IsRelative 𝒜 ℋ ∧
    ∃ (σ : HyperbolicOrbifold2Signature) (_ : σ.IsHyperbolic)
      (π : MulAction.stabilizer G v →* σ.FundamentalGroup),
      Function.Surjective π ∧ π.ker = F ∧
        ∀ e : T.E, T.src e = v →
          σ.IsExtendedBoundarySubgroup
            (((MulAction.stabilizer G e).comap (MulAction.stabilizer G v).subtype).map π)

/-- Definitional unfolding of `Group.IsQuadraticallyHangingVertexWithFiber`. -/
theorem isQuadraticallyHangingVertexWithFiber_def {G : Type w} [Group G]
    (𝒜 ℋ : Set (Subgroup G)) (T : TauCeti.GTree.{u, v} G) (v : T.V)
    (F : Subgroup (MulAction.stabilizer G v)) :
    IsQuadraticallyHangingVertexWithFiber 𝒜 ℋ T v F =
      (T.IsRelative 𝒜 ℋ ∧
        ∃ (σ : HyperbolicOrbifold2Signature) (_ : σ.IsHyperbolic)
          (π : MulAction.stabilizer G v →* σ.FundamentalGroup),
          Function.Surjective π ∧ π.ker = F ∧
            ∀ e : T.E, T.src e = v →
              σ.IsExtendedBoundarySubgroup
                (((MulAction.stabilizer G e).comap
                  (MulAction.stabilizer G v).subtype).map π)) := by rfl

/-- Characterization of `Group.IsQuadraticallyHangingVertexWithFiber`. -/
@[simp]
theorem isQuadraticallyHangingVertexWithFiber_iff {G : Type w} [Group G]
    {𝒜 ℋ : Set (Subgroup G)} {T : TauCeti.GTree.{u, v} G} {v : T.V}
    {F : Subgroup (MulAction.stabilizer G v)} :
    IsQuadraticallyHangingVertexWithFiber 𝒜 ℋ T v F ↔
      T.IsRelative 𝒜 ℋ ∧
        ∃ (σ : HyperbolicOrbifold2Signature) (_ : σ.IsHyperbolic)
          (π : MulAction.stabilizer G v →* σ.FundamentalGroup),
          Function.Surjective π ∧ π.ker = F ∧
            ∀ e : T.E, T.src e = v →
              σ.IsExtendedBoundarySubgroup
                (((MulAction.stabilizer G e).comap
                  (MulAction.stabilizer G v).subtype).map π) := Iff.rfl

/-- A vertex $v$ of a $G$-tree $T$ is *quadratically hanging* (QH) over $\mathcal{A}$ relative to
$\mathcal{H}$ if it is QH for some fiber $F \le G_v$. -/
def IsQuadraticallyHangingVertex {G : Type w} [Group G]
    (𝒜 ℋ : Set (Subgroup G)) (T : TauCeti.GTree.{u, v} G) (v : T.V) : Prop :=
  ∃ F : Subgroup (MulAction.stabilizer G v), IsQuadraticallyHangingVertexWithFiber 𝒜 ℋ T v F

/-- Definitional unfolding of `Group.IsQuadraticallyHangingVertex`. -/
theorem isQuadraticallyHangingVertex_def {G : Type w} [Group G]
    (𝒜 ℋ : Set (Subgroup G)) (T : TauCeti.GTree.{u, v} G) (v : T.V) :
    IsQuadraticallyHangingVertex 𝒜 ℋ T v =
      (∃ F : Subgroup (MulAction.stabilizer G v),
        IsQuadraticallyHangingVertexWithFiber 𝒜 ℋ T v F) := by rfl

/-- Characterization of `Group.IsQuadraticallyHangingVertex`. -/
@[simp]
theorem isQuadraticallyHangingVertex_iff {G : Type w} [Group G]
    {𝒜 ℋ : Set (Subgroup G)} {T : TauCeti.GTree.{u, v} G} {v : T.V} :
    IsQuadraticallyHangingVertex 𝒜 ℋ T v ↔
      ∃ F : Subgroup (MulAction.stabilizer G v),
        IsQuadraticallyHangingVertexWithFiber 𝒜 ℋ T v F := Iff.rfl

/-- A subgroup $Q \le G$ is *quadratically hanging* (QH) over $\mathcal{A}$ relative to
$\mathcal{H}$ if there exist an $(\mathcal{A}, \mathcal{H})$-tree $T$ and a QH vertex $v \in T.V$
with $Q = G_v$. -/
def IsQuadraticallyHangingSubgroup (G : Type w) [Group G]
    (𝒜 ℋ : Set (Subgroup G)) (Q : Subgroup G) : Prop :=
  ∃ (T : TauCeti.GTree.{u, v} G) (v : T.V),
    Q = MulAction.stabilizer G v ∧ IsQuadraticallyHangingVertex 𝒜 ℋ T v

/-- Definitional unfolding of `Group.IsQuadraticallyHangingSubgroup`. -/
theorem isQuadraticallyHangingSubgroup_def (G : Type w) [Group G]
    (𝒜 ℋ : Set (Subgroup G)) (Q : Subgroup G) :
    IsQuadraticallyHangingSubgroup.{u, v} G 𝒜 ℋ Q =
      (∃ (T : TauCeti.GTree.{u, v} G) (v : T.V),
        Q = MulAction.stabilizer G v ∧ IsQuadraticallyHangingVertex 𝒜 ℋ T v) := by rfl

/-- Characterization of `Group.IsQuadraticallyHangingSubgroup`. -/
@[simp]
theorem isQuadraticallyHangingSubgroup_iff {G : Type w} [Group G]
    {𝒜 ℋ : Set (Subgroup G)} {Q : Subgroup G} :
    IsQuadraticallyHangingSubgroup.{u, v} G 𝒜 ℋ Q ↔
      ∃ (T : TauCeti.GTree.{u, v} G) (v : T.V),
        Q = MulAction.stabilizer G v ∧ IsQuadraticallyHangingVertex 𝒜 ℋ T v := Iff.rfl

end QuadraticallyHanging

end Group

/-! ### 3. Edge Collapses, Dehn Twists, Peripheral Subgroups, and Modular Groups -/

namespace TauCeti.GTree

variable {G : Type w} [Group G]

/-- A one-edge $G$-tree $T'$ with distinguished dart $e' \in T'.E$ is the *collapse of $T$ onto the
orbit of $e \in T.E$* if there exists a surjective $G$-equivariant vertex map $q : T.V \to_G T'.V$
sending $\mathrm{src}(e) \mapsto \mathrm{src}(e')$ and $\mathrm{tgt}(e) \mapsto \mathrm{tgt}(e')$,
preserving the edge stabilizer $G_{e'} = G_e$, such that $G$ acts transitively on the geometric
edges of $T'$ and a dart $d \in T.E$ is collapsed ($q(\mathrm{src}(d)) = q(\mathrm{tgt}(d))$)
precisely when $d$ does not lie in the $G$-orbit of $e$ or $\bar e$. -/
def IsEdgeCollapse (T : GTree.{u, v} G) (e : T.E)
    (T' : GTree.{u', v'} G) (e' : T'.E) : Prop :=
  (∀ d₁ d₂ : T'.E, ∃ g : G, g • d₁ = d₂ ∨ g • d₁ = T'.rev d₂) ∧
    MulAction.stabilizer G e' = MulAction.stabilizer G e ∧
    ∃ q : T.V →[G] T'.V,
      Function.Surjective q ∧
      q (T.src e) = T'.src e' ∧
      q (T.tgt e) = T'.tgt e' ∧
      ∀ d : T.E,
        q (T.src d) = q (T.tgt d) ↔ ¬ (∃ g : G, g • d = e ∨ g • d = T.rev e)

/-- Definitional unfolding of `TauCeti.GTree.IsEdgeCollapse`. -/
theorem isEdgeCollapse_def (T : GTree.{u, v} G) (e : T.E)
    (T' : GTree.{u', v'} G) (e' : T'.E) :
    T.IsEdgeCollapse e T' e' =
      ((∀ d₁ d₂ : T'.E, ∃ g : G, g • d₁ = d₂ ∨ g • d₁ = T'.rev d₂) ∧
        MulAction.stabilizer G e' = MulAction.stabilizer G e ∧
        ∃ q : T.V →[G] T'.V,
          Function.Surjective q ∧
          q (T.src e) = T'.src e' ∧
          q (T.tgt e) = T'.tgt e' ∧
          ∀ d : T.E,
            q (T.src d) = q (T.tgt d) ↔ ¬ (∃ g : G, g • d = e ∨ g • d = T.rev e)) := by rfl

/-- Characterization of `TauCeti.GTree.IsEdgeCollapse`. -/
@[simp]
theorem isEdgeCollapse_iff {T : GTree.{u, v} G} {e : T.E}
    {T' : GTree.{u', v'} G} {e' : T'.E} :
    T.IsEdgeCollapse e T' e' ↔
      (∀ d₁ d₂ : T'.E, ∃ g : G, g • d₁ = d₂ ∨ g • d₁ = T'.rev d₂) ∧
        MulAction.stabilizer G e' = MulAction.stabilizer G e ∧
        ∃ q : T.V →[G] T'.V,
          Function.Surjective q ∧
          q (T.src e) = T'.src e' ∧
          q (T.tgt e) = T'.tgt e' ∧
          ∀ d : T.E,
            q (T.src d) = q (T.tgt d) ↔ ¬ (∃ g : G, g • d = e ∨ g • d = T.rev e) := Iff.rfl

end TauCeti.GTree

namespace Group

section ModularGroup

variable {G : Type w} [Group G]

/-- An automorphism $\alpha \in \mathrm{Aut}(G)$ is a *Dehn twist over a dart $e$ of $T$* if in a
one-edge collapse $(T', e')$ of $(T, e)$, there exists $u \in C_G(G_{e'})$ such that $\alpha$
either acts as an amalgamated-product Dehn twist fixing $G_{\mathrm{src}(e')}$ and conjugating
$G_{\mathrm{tgt}(e')}$ by $u$, or as an HNN Dehn twist fixing $G_{\mathrm{src}(e')}$ and sending
a stable letter $t$ to $t u$. -/
def IsDehnTwistOnEdge (T : TauCeti.GTree.{u, v} G) (e : T.E) (α : MulAut G) : Prop :=
  ∃ (T' : TauCeti.GTree.{u, v} G) (e' : T'.E),
    T.IsEdgeCollapse e T' e' ∧
    ∃ u : Subgroup.centralizer (MulAction.stabilizer G e' : Set G),
      (∃ (A B C : Type w) (_ : Group A) (_ : Group B) (_ : Group C)
        (iA : C →* A) (iB : C →* B) (jA : A →* G) (jB : B →* G),
          Group.IsPushoutSquare.{w} iA iB jA jB ∧
          Function.Injective iA ∧ Function.Injective iB ∧
          jA.range = MulAction.stabilizer G (T'.src e') ∧
          jB.range = MulAction.stabilizer G (T'.tgt e') ∧
          (jA.comp iA).range = MulAction.stabilizer G e' ∧
          (∀ a : A, α (jA a) = jA a) ∧
          (∀ b : B, α (jB b) = (u : G) * jB b * (u : G)⁻¹)) ∨
      (∃ (A : Type w) (_ : Group A) (C₁ C₂ : Subgroup A) (φ : C₁ ≃* C₂)
        (ψ : HNNExtension A C₁ C₂ φ ≃* G),
          (ψ.toMonoidHom.comp HNNExtension.of).range = MulAction.stabilizer G (T'.src e') ∧
          (ψ.toMonoidHom.comp (HNNExtension.of.comp C₁.subtype)).range =
            MulAction.stabilizer G e' ∧
          ψ HNNExtension.t • T'.tgt e' = T'.src e' ∧
          (∀ a : A, α (ψ (HNNExtension.of a)) = ψ (HNNExtension.of a)) ∧
          α (ψ HNNExtension.t) = ψ HNNExtension.t * (u : G))

/-- Definitional unfolding of `Group.IsDehnTwistOnEdge`. -/
theorem isDehnTwistOnEdge_def (T : TauCeti.GTree.{u, v} G) (e : T.E) (α : MulAut G) :
    IsDehnTwistOnEdge T e α =
      (∃ (T' : TauCeti.GTree.{u, v} G) (e' : T'.E),
        T.IsEdgeCollapse e T' e' ∧
        ∃ u : Subgroup.centralizer (MulAction.stabilizer G e' : Set G),
          (∃ (A B C : Type w) (_ : Group A) (_ : Group B) (_ : Group C)
            (iA : C →* A) (iB : C →* B) (jA : A →* G) (jB : B →* G),
              Group.IsPushoutSquare.{w} iA iB jA jB ∧
              Function.Injective iA ∧ Function.Injective iB ∧
              jA.range = MulAction.stabilizer G (T'.src e') ∧
              jB.range = MulAction.stabilizer G (T'.tgt e') ∧
              (jA.comp iA).range = MulAction.stabilizer G e' ∧
              (∀ a : A, α (jA a) = jA a) ∧
              (∀ b : B, α (jB b) = (u : G) * jB b * (u : G)⁻¹)) ∨
          (∃ (A : Type w) (_ : Group A) (C₁ C₂ : Subgroup A) (φ : C₁ ≃* C₂)
            (ψ : HNNExtension A C₁ C₂ φ ≃* G),
              (ψ.toMonoidHom.comp HNNExtension.of).range = MulAction.stabilizer G (T'.src e') ∧
              (ψ.toMonoidHom.comp (HNNExtension.of.comp C₁.subtype)).range =
                MulAction.stabilizer G e' ∧
              ψ HNNExtension.t • T'.tgt e' = T'.src e' ∧
              (∀ a : A, α (ψ (HNNExtension.of a)) = ψ (HNNExtension.of a)) ∧
              α (ψ HNNExtension.t) = ψ HNNExtension.t * (u : G))) := by rfl

/-- Characterization of `Group.IsDehnTwistOnEdge`. -/
@[simp]
theorem isDehnTwistOnEdge_iff {T : TauCeti.GTree.{u, v} G} {e : T.E} {α : MulAut G} :
    IsDehnTwistOnEdge T e α ↔
      ∃ (T' : TauCeti.GTree.{u, v} G) (e' : T'.E),
        T.IsEdgeCollapse e T' e' ∧
        ∃ u : Subgroup.centralizer (MulAction.stabilizer G e' : Set G),
          (∃ (A B C : Type w) (_ : Group A) (_ : Group B) (_ : Group C)
            (iA : C →* A) (iB : C →* B) (jA : A →* G) (jB : B →* G),
              Group.IsPushoutSquare.{w} iA iB jA jB ∧
              Function.Injective iA ∧ Function.Injective iB ∧
              jA.range = MulAction.stabilizer G (T'.src e') ∧
              jB.range = MulAction.stabilizer G (T'.tgt e') ∧
              (jA.comp iA).range = MulAction.stabilizer G e' ∧
              (∀ a : A, α (jA a) = jA a) ∧
              (∀ b : B, α (jB b) = (u : G) * jB b * (u : G)⁻¹)) ∨
          (∃ (A : Type w) (_ : Group A) (C₁ C₂ : Subgroup A) (φ : C₁ ≃* C₂)
            (ψ : HNNExtension A C₁ C₂ φ ≃* G),
              (ψ.toMonoidHom.comp HNNExtension.of).range = MulAction.stabilizer G (T'.src e') ∧
              (ψ.toMonoidHom.comp (HNNExtension.of.comp C₁.subtype)).range =
                MulAction.stabilizer G e' ∧
              ψ HNNExtension.t • T'.tgt e' = T'.src e' ∧
              (∀ a : A, α (ψ (HNNExtension.of a)) = ψ (HNNExtension.of a)) ∧
              α (ψ HNNExtension.t) = ψ HNNExtension.t * (u : G)) := Iff.rfl

/-- An automorphism $\alpha \in \mathrm{Aut}(G)$ is a *Dehn twist on the splitting $T$* if it is a
Dehn twist over some dart $e \in T.E$. -/
def DehnTwistOnSplitting (T : TauCeti.GTree.{u, v} G) (α : MulAut G) : Prop :=
  ∃ e : T.E, IsDehnTwistOnEdge T e α

/-- Definitional unfolding of `Group.DehnTwistOnSplitting`. -/
theorem dehnTwistOnSplitting_def (T : TauCeti.GTree.{u, v} G) (α : MulAut G) :
    DehnTwistOnSplitting T α = (∃ e : T.E, IsDehnTwistOnEdge T e α) := by rfl

/-- Characterization of `Group.DehnTwistOnSplitting`. -/
@[simp]
theorem dehnTwistOnSplitting_iff {T : TauCeti.GTree.{u, v} G} {α : MulAut G} :
    DehnTwistOnSplitting T α ↔ ∃ e : T.E, IsDehnTwistOnEdge T e α := Iff.rfl

/-- Bridge lemma: every amalgamated-product Dehn twist `Group.IsPushoutSquare.dehnTwist` over a
one-edge collapse $(T', e')$ is a `Group.DehnTwistOnSplitting`. -/
theorem dehnTwistOnSplitting_of_isPushoutSquare_dehnTwist
    {T T' : TauCeti.GTree.{u, v} G} {e : T.E} {e' : T'.E}
    (hcol : T.IsEdgeCollapse e T' e')
    {A B C : Type w} [Group A] [Group B] [Group C]
    {iA : C →* A} {iB : C →* B} {jA : A →* G} {jB : B →* G}
    (hpo : Group.IsPushoutSquare.{w} iA iB jA jB)
    (hiA : Function.Injective iA) (hiB : Function.Injective iB)
    (hA : jA.range = MulAction.stabilizer G (T'.src e'))
    (hB : jB.range = MulAction.stabilizer G (T'.tgt e'))
    (hC : (jA.comp iA).range = MulAction.stabilizer G e')
    (z : Subgroup.centralizer (Set.range iB)) :
    DehnTwistOnSplitting T (hpo.dehnTwist z) := by
  have hz_mem : jB z ∈ Subgroup.centralizer (MulAction.stabilizer G e' : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    rw [SetLike.mem_coe, ← hC, MonoidHom.mem_range] at hg
    obtain ⟨c, rfl⟩ := hg
    have hcomm : jA (iA c) = jB (iB c) := hpo.isCommutingSquare.apply_eq c
    have hzc : iB c * (z : B) = (z : B) * iB c :=
      Subgroup.mem_centralizer_iff.mp z.property (iB c) ⟨c, rfl⟩
    rw [MonoidHom.comp_apply, hcomm, ← map_mul, ← map_mul, hzc]
  refine ⟨e, T', e', hcol, ⟨jB z, hz_mem⟩, Or.inl ?_⟩
  exact ⟨A, B, C, inferInstance, inferInstance, inferInstance, iA, iB, jA, jB,
    hpo, hiA, hiB, hA, hB, hC, hpo.dehnTwist_apply_left z, hpo.dehnTwist_apply_right z⟩

/-- Bridge lemma: every HNN Dehn twist `HNNExtension.dehnTwist` over a one-edge collapse $(T', e')$
is a `Group.DehnTwistOnSplitting`. -/
theorem dehnTwistOnSplitting_of_hnn_dehnTwist
    {T T' : TauCeti.GTree.{u, v} G} {e : T.E} {e' : T'.E}
    (hcol : T.IsEdgeCollapse e T' e')
    {A : Type w} [Group A] {C₁ C₂ : Subgroup A} {φ : C₁ ≃* C₂}
    (ψ : HNNExtension A C₁ C₂ φ ≃* G)
    (hA : (ψ.toMonoidHom.comp HNNExtension.of).range = MulAction.stabilizer G (T'.src e'))
    (hC : (ψ.toMonoidHom.comp (HNNExtension.of.comp C₁.subtype)).range =
      MulAction.stabilizer G e')
    (ht : ψ HNNExtension.t • T'.tgt e' = T'.src e')
    (z : Subgroup.centralizer (C₁ : Set A)) :
    DehnTwistOnSplitting T ((ψ.symm.trans (HNNExtension.dehnTwist φ z)).trans ψ) := by
  have hz_mem : ψ (HNNExtension.of (z : A)) ∈
      Subgroup.centralizer (MulAction.stabilizer G e' : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    rw [SetLike.mem_coe, ← hC, MonoidHom.mem_range] at hg
    obtain ⟨c, rfl⟩ := hg
    have hzc : (c : A) * (z : A) = (z : A) * (c : A) :=
      Subgroup.mem_centralizer_iff.mp z.property (c : A) c.property
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, ← map_mul, hzc]
  refine ⟨e, T', e', hcol, ⟨ψ (HNNExtension.of (z : A)), hz_mem⟩, Or.inr ?_⟩
  refine ⟨A, inferInstance, C₁, C₂, φ, ψ, hA, hC, ht, ?_, ?_⟩
  · intro a
    simp
  · simp

/-- An automorphism $\alpha \in \mathrm{Aut}(G)$ is a *natural extension* of an automorphism of the
vertex group $G_v$ if $\alpha$ preserves $G_v$, acts by conjugation inside $G_v$ on every incident
dart stabilizer $G_e$ ($\mathrm{src}(e) = v$), and acts by conjugation on every vertex stabilizer
$G_w$ outside the $G$-orbit of $v$. -/
def IsNaturalExtensionOnVertex (T : TauCeti.GTree.{u, v} G) (v : T.V) (α : MulAut G) : Prop :=
  (∃ α_v : MulAut (MulAction.stabilizer G v),
    ∀ x : MulAction.stabilizer G v, α x = α_v x) ∧
  (∀ e : T.E, T.src e = v →
    ∃ g : MulAction.stabilizer G v, ∀ c ∈ MulAction.stabilizer G e,
      α c = (g : G) * c * (g : G)⁻¹) ∧
  (∀ w : T.V, (¬ ∃ g : G, g • w = v) →
    ∃ g : G, ∀ x ∈ MulAction.stabilizer G w, α x = g * x * g⁻¹)

/-- Definitional unfolding of `Group.IsNaturalExtensionOnVertex`. -/
theorem isNaturalExtensionOnVertex_def (T : TauCeti.GTree.{u, v} G) (v : T.V) (α : MulAut G) :
    IsNaturalExtensionOnVertex T v α =
      ((∃ α_v : MulAut (MulAction.stabilizer G v),
          ∀ x : MulAction.stabilizer G v, α x = α_v x) ∧
        (∀ e : T.E, T.src e = v →
          ∃ g : MulAction.stabilizer G v, ∀ c ∈ MulAction.stabilizer G e,
            α c = (g : G) * c * (g : G)⁻¹) ∧
        (∀ w : T.V, (¬ ∃ g : G, g • w = v) →
          ∃ g : G, ∀ x ∈ MulAction.stabilizer G w, α x = g * x * g⁻¹)) := by rfl

/-- Characterization of `Group.IsNaturalExtensionOnVertex`. -/
@[simp]
theorem isNaturalExtensionOnVertex_iff {T : TauCeti.GTree.{u, v} G} {v : T.V} {α : MulAut G} :
    IsNaturalExtensionOnVertex T v α ↔
      (∃ α_v : MulAut (MulAction.stabilizer G v),
        ∀ x : MulAction.stabilizer G v, α x = α_v x) ∧
      (∀ e : T.E, T.src e = v →
        ∃ g : MulAction.stabilizer G v, ∀ c ∈ MulAction.stabilizer G e,
          α c = (g : G) * c * (g : G)⁻¹) ∧
      (∀ w : T.V, (¬ ∃ g : G, g • w = v) →
        ∃ g : G, ∀ x ∈ MulAction.stabilizer G w, α x = g * x * g⁻¹) := Iff.rfl

/-- The subgroup $E_v \le G_v$ generated by the stabilizers of all darts in $T$ starting at $v$. -/
def incidentEdgeSubgroup (T : TauCeti.GTree.{u, v} G) (v : T.V) :
    Subgroup (MulAction.stabilizer G v) :=
  ⨆ e : {e : T.E // T.src e = v},
    (MulAction.stabilizer G e.1).comap (MulAction.stabilizer G v).subtype

/-- Definitional unfolding of `Group.incidentEdgeSubgroup`. -/
theorem incidentEdgeSubgroup_def (T : TauCeti.GTree.{u, v} G) (v : T.V) :
    incidentEdgeSubgroup T v =
      ⨆ e : {e : T.E // T.src e = v},
        (MulAction.stabilizer G e.1).comap (MulAction.stabilizer G v).subtype := by rfl

/-- The *peripheral subgroup* $K_v = \bigcap \{\ker \phi \mid \phi : G_v \to \mathbb{Z},\,
E_v \le \ker \phi\}$ of a vertex $v$ of $T$. -/
def peripheralSubgroup (T : TauCeti.GTree.{u, v} G) (v : T.V) :
    Subgroup (MulAction.stabilizer G v) :=
  ⨅ φ : {φ : MulAction.stabilizer G v →* Multiplicative ℤ // incidentEdgeSubgroup T v ≤ φ.ker},
    φ.1.ker

/-- Definitional unfolding of `Group.peripheralSubgroup`. -/
theorem peripheralSubgroup_def (T : TauCeti.GTree.{u, v} G) (v : T.V) :
    peripheralSubgroup T v =
      ⨅ φ : {φ : MulAction.stabilizer G v →* Multiplicative ℤ //
        incidentEdgeSubgroup T v ≤ φ.ker}, φ.1.ker := by rfl

/-- Membership characterization of `Group.peripheralSubgroup`. -/
@[simp]
theorem mem_peripheralSubgroup_iff {T : TauCeti.GTree.{u, v} G} {v : T.V}
    {x : MulAction.stabilizer G v} :
    x ∈ peripheralSubgroup T v ↔
      ∀ φ : MulAction.stabilizer G v →* Multiplicative ℤ,
        incidentEdgeSubgroup T v ≤ φ.ker → φ x = 1 := by
  rw [peripheralSubgroup_def, Subgroup.mem_iInf]
  exact ⟨fun h φ hφ ↦ h ⟨φ, hφ⟩, fun h ⟨φ, hφ⟩ ↦ h φ hφ⟩

/-- Every incident edge stabilizer subgroup $E_v$ is contained in the peripheral subgroup $K_v$. -/
theorem incidentEdgeSubgroup_le_peripheralSubgroup (T : TauCeti.GTree.{u, v} G) (v : T.V) :
    incidentEdgeSubgroup T v ≤ peripheralSubgroup T v :=
  fun _ hx ↦ mem_peripheralSubgroup_iff.mpr fun _ hφ ↦ hφ hx

variable (G) in
/-- The *modular group* $\mathrm{Mod}(G, T) \le \mathrm{Aut}(G)$ associated to an
$(\mathcal{A}, \mathcal{H})$-tree $T$, generated by:
1. inner automorphisms $\mathrm{Inn}(G)$,
2. Dehn twists over edges of $T$,
3. surface-type automorphisms (natural extensions of automorphisms of QH vertex groups), and
4. generalized Dehn twists (natural extensions of automorphisms of abelian vertex groups $G_v$
   fixing the peripheral subgroup $K_v$ pointwise). -/
def modularSubgroup (𝒜 ℋ : Set (Subgroup G))
    (T : TauCeti.GTree.{u, v} G) : Subgroup (MulAut G) :=
  Subgroup.closure
    (Set.range (MulAut.conj : G →* MulAut G) ∪
      {α : MulAut G | DehnTwistOnSplitting T α} ∪
      {α : MulAut G | ∃ v : T.V,
        IsQuadraticallyHangingVertex 𝒜 ℋ T v ∧ IsNaturalExtensionOnVertex T v α} ∪
      {α : MulAut G | ∃ v : T.V,
        IsMulCommutative (MulAction.stabilizer G v) ∧
        IsNaturalExtensionOnVertex T v α ∧
        ∀ x ∈ peripheralSubgroup T v, α x = x})

variable (G) in
/-- Definitional unfolding of `Group.modularSubgroup`. -/
theorem modularSubgroup_def (𝒜 ℋ : Set (Subgroup G))
    (T : TauCeti.GTree.{u, v} G) :
    modularSubgroup G 𝒜 ℋ T =
      Subgroup.closure
        (Set.range (MulAut.conj : G →* MulAut G) ∪
          {α : MulAut G | DehnTwistOnSplitting T α} ∪
          {α : MulAut G | ∃ v : T.V,
            IsQuadraticallyHangingVertex 𝒜 ℋ T v ∧ IsNaturalExtensionOnVertex T v α} ∪
          {α : MulAut G | ∃ v : T.V,
            IsMulCommutative (MulAction.stabilizer G v) ∧
            IsNaturalExtensionOnVertex T v α ∧
            ∀ x ∈ peripheralSubgroup T v, α x = x}) := by rfl

/-- Every inner automorphism belongs to the modular subgroup $\mathrm{Mod}(G, T)$. -/
theorem conj_mem_modularSubgroup (𝒜 ℋ : Set (Subgroup G)) (T : TauCeti.GTree.{u, v} G) (g : G) :
    MulAut.conj g ∈ modularSubgroup G 𝒜 ℋ T :=
  Subgroup.subset_closure (Or.inl (Or.inl (Or.inl ⟨g, rfl⟩)))

/-- Every Dehn twist on $T$ belongs to the modular subgroup $\mathrm{Mod}(G, T)$. -/
theorem mem_modularSubgroup_of_dehnTwist {𝒜 ℋ : Set (Subgroup G)} {T : TauCeti.GTree.{u, v} G}
    {α : MulAut G} (hα : DehnTwistOnSplitting T α) :
    α ∈ modularSubgroup G 𝒜 ℋ T :=
  Subgroup.subset_closure (Or.inl (Or.inl (Or.inr hα)))

/-- Every surface-type automorphism of a QH vertex belongs to $\mathrm{Mod}(G, T)$. -/
theorem mem_modularSubgroup_of_surfaceType {𝒜 ℋ : Set (Subgroup G)} {T : TauCeti.GTree.{u, v} G}
    {v : T.V} {α : MulAut G} (hqh : IsQuadraticallyHangingVertex 𝒜 ℋ T v)
    (hext : IsNaturalExtensionOnVertex T v α) :
    α ∈ modularSubgroup G 𝒜 ℋ T :=
  Subgroup.subset_closure (Or.inl (Or.inr ⟨v, hqh, hext⟩))

/-- Every generalized Dehn twist on an abelian vertex belongs to $\mathrm{Mod}(G, T)$. -/
theorem mem_modularSubgroup_of_generalizedDehnTwist {𝒜 ℋ : Set (Subgroup G)}
    {T : TauCeti.GTree.{u, v} G} {v : T.V} {α : MulAut G}
    (hcomm : IsMulCommutative (MulAction.stabilizer G v))
    (hext : IsNaturalExtensionOnVertex T v α)
    (hfix : ∀ x ∈ peripheralSubgroup T v, α x = x) :
    α ∈ modularSubgroup G 𝒜 ℋ T :=
  Subgroup.subset_closure (Or.inr ⟨v, hcomm, hext, hfix⟩)

end ModularGroup

/-! ### 4. Concrete 0-Axiom Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `Group.IsJSJTree` and `Group.IsRigidVertex`: relative to
$\mathcal{H} = \{\top\}$, the one-vertex tree `TauCeti.GTree.point G` is a JSJ tree and its unique
vertex is rigid. -/
theorem isJSJTree_point_of_top_mem (G : Type w) [Group G] (𝒜 : Set (Subgroup G)) :
    IsJSJTree.{u, v, u', v'} G 𝒜 {⊤} (TauCeti.GTree.point.{u, v} G) := by
  refine ⟨GTree.point_isUniversallyElliptic G 𝒜 {⊤}, fun T' hT' ↦ ?_⟩
  rw [GTree.point_dominates_iff]
  exact hT'.1.isEllipticSubgroup (Set.mem_singleton ⊤)

/-- Positive witness for `Group.IsRigidVertex`: relative to $\mathcal{H} = \{\top\}$, every vertex
of `TauCeti.GTree.point G` is rigid. -/
theorem isRigidVertex_point_of_top_mem (G : Type w) [Group G] (𝒜 : Set (Subgroup G))
    (v : (TauCeti.GTree.point.{u, v} G).V) :
    IsRigidVertex.{u, v, u', v'} G 𝒜 {⊤} (TauCeti.GTree.point.{u, v} G) v :=
  fun _ hT ↦ (hT.isEllipticSubgroup (Set.mem_singleton ⊤)).mono le_top

/-- Positive witness (non-trivial JSJ tree): `TauCeti.GTree.line` is a JSJ tree for
`Multiplicative ℤ` over $\mathcal{A} = \{\bot\}$ relative to $\mathcal{H} = \{\bot\}$. -/
theorem isJSJTree_line_int :
    IsJSJTree.{0, 0, u', v'} (Multiplicative ℤ) {⊥} {⊥} GTree.line := by
  refine ⟨⟨GTree.line_isRelative (Set.mem_singleton ⊥) Set.Subset.rfl, fun e ↦ ?_⟩,
    fun T' _ ↦ ?_⟩
  · rw [GTree.line_stabilizer_dart]
    exact isUniversallyEllipticSubgroup_bot _ _ _
  · rw [GTree.dominates_iff]
    intro v
    have hstab : MulAction.stabilizer (Multiplicative ℤ) v = ⊥ := by
      rw [eq_bot_iff]
      intro k hk
      by_contra hne
      exact GTree.isHyperbolic_iff.mp (GTree.line_isHyperbolic hne) v hk
    rw [hstab]
    exact T'.isEllipticSubgroup_bot

/-- Negative witness for `Group.IsJSJTree` and `Group.IsRigidVertex`: for `Multiplicative ℤ` over
$\mathcal{A} = \{\bot\}$ relative to $\mathcal{H} = \{\bot\}$, `TauCeti.GTree.point` is NOT a JSJ
tree and its vertex is flexible. -/
theorem not_isJSJTree_point_int :
    ¬ IsJSJTree.{0, 0, 0, 0} (Multiplicative ℤ) {⊥} {⊥}
        (GTree.point.{0, 0} (Multiplicative ℤ)) := by
  intro h
  have hline_ue : GTree.line.IsUniversallyElliptic.{0, 0, 0, 0} {⊥} {⊥} := by
    refine ⟨GTree.line_isRelative (Set.mem_singleton ⊥) Set.Subset.rfl, fun e ↦ ?_⟩
    rw [GTree.line_stabilizer_dart]
    exact isUniversallyEllipticSubgroup_bot _ _ _
  exact GTree.not_point_dominates_line (h.2 GTree.line hline_ue)

/-- Positive witness for `Group.IsFlexibleVertex`: the unique vertex of `TauCeti.GTree.point` for
`Multiplicative ℤ` is flexible over `({⊥}, {⊥})`. -/
theorem isFlexibleVertex_point_int (v : (GTree.point.{0, 0} (Multiplicative ℤ)).V) :
    IsFlexibleVertex.{0, 0, 0, 0} (Multiplicative ℤ) {⊥} {⊥}
      (GTree.point.{0, 0} (Multiplicative ℤ)) v := by
  intro hrig
  have htop : MulAction.stabilizer (Multiplicative ℤ) v = ⊤ :=
    eq_top_iff.mpr fun _ _ ↦ Subsingleton.elim _ _
  rw [isRigidVertex_iff, htop] at hrig
  have hell := hrig GTree.line (GTree.line_isRelative (Set.mem_singleton ⊥) Set.Subset.rfl)
  have hhyp : GTree.line.IsHyperbolic (Multiplicative.ofAdd (1 : ℤ)) :=
    GTree.line_isHyperbolic fun h ↦ by
      have h10 : (1 : ℤ) = 0 := by simpa using congrArg Multiplicative.toAdd h
      exact Int.one_ne_zero h10
  obtain ⟨w, hw⟩ := GTree.isElliptic_iff.mp (hell.isElliptic (Subgroup.mem_top _))
  exact GTree.isHyperbolic_iff.mp hhyp w hw

/-- Positive witness for `TauCeti.GTree.ADominates`: `GTree.line` $\mathcal{A}$-dominates
`GTree.point` for the class $\mathcal{A}$ of all abelian subgroups of `Multiplicative ℤ`. -/
theorem line_aDominates_point_int :
    GTree.ADominates {H : Subgroup (Multiplicative ℤ) | IsMulCommutative H}
      GTree.line (GTree.point.{0, 0} (Multiplicative ℤ)) := by
  refine ⟨GTree.dominates_point GTree.line, fun e ↦ ?_, fun H _ _ ↦ inferInstance⟩
  exfalso
  let x : Quiver.Hom ((GTree.point.{0, 0} (Multiplicative ℤ)).src e)
      ((GTree.point.{0, 0} (Multiplicative ℤ)).src e) := ⟨e, rfl, Subsingleton.elim _ _⟩
  have h :=
    (SerreGraph.IsTree.isAcyclic _ (GTree.point.{0, 0} (Multiplicative ℤ)).isTree).eq_of_isReduced
      (SerreGraph.Path.isReduced_toPath _ x) (SerreGraph.Path.isReduced_nil _ _)
  have hlen := congrArg Quiver.Path.length h
  simp at hlen

/-- Negative witness for `TauCeti.GTree.ADominates`: `GTree.line` does NOT $\{\bot\}$-dominate
`GTree.point` because $\top$ is elliptic in `point`, not elliptic in `line`, and $\top \ne \bot$. -/
theorem not_line_aDominates_bot_point_int :
    ¬ GTree.ADominates {⊥} GTree.line (GTree.point.{0, 0} (Multiplicative ℤ)) := by
  intro h
  have htop_not : ¬ GTree.line.IsEllipticSubgroup ⊤ := fun hell ↦ by
    have hhyp : GTree.line.IsHyperbolic (Multiplicative.ofAdd (1 : ℤ)) :=
      GTree.line_isHyperbolic fun h1 ↦ by
        have h10 : (1 : ℤ) = 0 := by simpa using congrArg Multiplicative.toAdd h1
        exact Int.one_ne_zero h10
    obtain ⟨w, hw⟩ := GTree.isElliptic_iff.mp (hell.isElliptic (Subgroup.mem_top _))
    exact GTree.isHyperbolic_iff.mp hhyp w hw
  have hmem : (⊤ : Subgroup (Multiplicative ℤ)) = ⊥ :=
    h.2.2 ⊤ (GTree.point_isEllipticSubgroup ⊤) htop_not
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ (⊥ : Subgroup (Multiplicative ℤ)) :=
    hmem ▸ Subgroup.mem_top _
  rw [Subgroup.mem_bot] at h1
  have h10 : (1 : ℤ) = 0 := by simpa using congrArg Multiplicative.toAdd h1
  exact Int.one_ne_zero h10

/-- Positive witness for `HyperbolicOrbifold2Signature.IsHyperbolic` and
`Group.IsQuadraticallyHangingSubgroup`: the Hurwitz $(2, 3, 7)$ orbifold signature is hyperbolic,
and its fundamental group is a QH subgroup of itself. -/
theorem isHyperbolic_hurwitz_orbifold :
    (⟨true, 0, [2, 3, 7], 0⟩ : HyperbolicOrbifold2Signature).IsHyperbolic := by
  rw [HyperbolicOrbifold2Signature.isHyperbolic_iff]
  refine ⟨fun h ↦ Bool.noConfusion h, ?_, ?_⟩
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> omega
  · rw [HyperbolicOrbifold2Signature.orbifoldEulerChar_def]
    norm_num

/-- Positive witness for `Group.IsQuadraticallyHangingSubgroup`: the full group of the Hurwitz
$(2, 3, 7)$ orbifold is a QH subgroup over $\mathcal{A} = \emptyset$, $\mathcal{H} = \emptyset$. -/
theorem isQuadraticallyHangingSubgroup_hurwitz :
    let σ : HyperbolicOrbifold2Signature := ⟨true, 0, [2, 3, 7], 0⟩
    IsQuadraticallyHangingSubgroup.{0, 0} σ.FundamentalGroup ∅ ∅ ⊤ := by
  dsimp only
  let σ : HyperbolicOrbifold2Signature := ⟨true, 0, [2, 3, 7], 0⟩
  let T := GTree.point.{0, 0} σ.FundamentalGroup
  let v : T.V := Classical.arbitrary T.V
  have hstab : MulAction.stabilizer σ.FundamentalGroup v = ⊤ :=
    eq_top_iff.mpr fun _ _ ↦ Subsingleton.elim _ _
  refine ⟨T, v, hstab.symm, ⊥, GTree.point_isRelative _ ∅ ∅, σ, isHyperbolic_hurwitz_orbifold,
    Subgroup.subtype _, ?_, Subgroup.ker_subtype _, fun e _ ↦ ?_⟩
  · intro g
    exact ⟨⟨g, Subsingleton.elim _ _⟩, rfl⟩
  · exfalso
    let x : Quiver.Hom (T.src e) (T.src e) := ⟨e, rfl, Subsingleton.elim _ _⟩
    have h := (SerreGraph.IsTree.isAcyclic _ T.isTree).eq_of_isReduced
      (SerreGraph.Path.isReduced_toPath _ x) (SerreGraph.Path.isReduced_nil _ _)
    have hlen := congrArg Quiver.Path.length h
    simp at hlen

/-- Negative witness for `HyperbolicOrbifold2Signature.IsHyperbolic`: the closed torus
$(g = 1, r = 0, b = 0)$ has Euler characteristic $0$ and is not hyperbolic. -/
theorem not_isHyperbolic_torus_orbifold :
    ¬ (⟨true, 1, [], 0⟩ : HyperbolicOrbifold2Signature).IsHyperbolic := by
  intro h
  have hlt := h.2.2
  rw [HyperbolicOrbifold2Signature.orbifoldEulerChar_def] at hlt
  norm_num at hlt

/-- Positive witness for `Group.modularSubgroup`: inversion on `Multiplicative ℤ` lies in
`modularSubgroup (Multiplicative ℤ) ∅ ∅ (GTree.point (Multiplicative ℤ))` as a generalized Dehn
twist. -/
theorem invAut_mem_modularSubgroup_int :
    let invAut : MulAut (Multiplicative ℤ) :=
      { toFun := fun x ↦ x⁻¹
        invFun := fun x ↦ x⁻¹
        left_inv := inv_inv
        right_inv := inv_inv
        map_mul' := fun x y ↦ by rw [mul_inv_rev, mul_comm] }
    invAut ∈ modularSubgroup (Multiplicative ℤ) ∅ ∅
      (GTree.point.{0, 0} (Multiplicative ℤ)) := by
  dsimp only
  let invAut : MulAut (Multiplicative ℤ) :=
    { toFun := fun x ↦ x⁻¹
      invFun := fun x ↦ x⁻¹
      left_inv := inv_inv
      right_inv := inv_inv
      map_mul' := fun x y ↦ by rw [mul_inv_rev, mul_comm] }
  let T := GTree.point.{0, 0} (Multiplicative ℤ)
  let v : T.V := Classical.arbitrary T.V
  have hpointE : IsEmpty T.E := ⟨fun e ↦ by
    let x : Quiver.Hom (T.src e) (T.src e) := ⟨e, rfl, Subsingleton.elim _ _⟩
    have h := (SerreGraph.IsTree.isAcyclic _ T.isTree).eq_of_isReduced
      (SerreGraph.Path.isReduced_toPath _ x) (SerreGraph.Path.isReduced_nil _ _)
    have hlen := congrArg Quiver.Path.length h
    simp at hlen⟩
  let αv : MulAut (MulAction.stabilizer (Multiplicative ℤ) v) :=
    { toFun := fun x ↦ ⟨invAut x.1, Subsingleton.elim _ _⟩
      invFun := fun x ↦ ⟨invAut x.1, Subsingleton.elim _ _⟩
      left_inv := fun x ↦ Subtype.ext (inv_inv x.1)
      right_inv := fun x ↦ Subtype.ext (inv_inv x.1)
      map_mul' := fun x y ↦ Subtype.ext (invAut.map_mul x.1 y.1) }
  refine mem_modularSubgroup_of_generalizedDehnTwist (v := v) inferInstance ?_ ?_
  · exact ⟨⟨αv, fun _ ↦ rfl⟩, fun e _ ↦ hpointE.elim e,
      fun w hw ↦ absurd ⟨1, Subsingleton.elim _ _⟩ hw⟩
  · intro x hx
    rw [mem_peripheralSubgroup_iff] at hx
    have hE : incidentEdgeSubgroup T v = ⊥ := by
      rw [incidentEdgeSubgroup_def]
      exact iSup_eq_bot.mpr fun e ↦ (hpointE.elim e.1)
    have hx1 : (MulAction.stabilizer (Multiplicative ℤ) v).subtype x = 1 :=
      hx (MulAction.stabilizer (Multiplicative ℤ) v).subtype (hE ▸ bot_le)
    change (x : Multiplicative ℤ)⁻¹ = (x : Multiplicative ℤ)
    rw [Subgroup.coe_subtype] at hx1
    rw [hx1, inv_one]

/-- Negative witness for `Group.peripheralSubgroup` / generalized Dehn twists: on the finite
abelian group `Multiplicative (ZMod 3)`, the peripheral subgroup of `GTree.point` is `⊤`, so the
inversion automorphism does not fix the peripheral subgroup pointwise. -/
theorem invAut_not_fixes_peripheralSubgroup_zmod3 :
    let invAut : MulAut (Multiplicative (ZMod 3)) :=
      { toFun := fun x ↦ x⁻¹
        invFun := fun x ↦ x⁻¹
        left_inv := inv_inv
        right_inv := inv_inv
        map_mul' := fun x y ↦ by rw [mul_inv_rev, mul_comm] }
    let T := GTree.point.{0, 0} (Multiplicative (ZMod 3))
    let v : T.V := Classical.arbitrary T.V
    ¬ ∀ x ∈ peripheralSubgroup T v, invAut x = x := by
  dsimp only
  intro hfix
  let T := GTree.point.{0, 0} (Multiplicative (ZMod 3))
  let v : T.V := Classical.arbitrary T.V
  let x : MulAction.stabilizer (Multiplicative (ZMod 3)) v :=
    ⟨Multiplicative.ofAdd (1 : ZMod 3), Subsingleton.elim _ _⟩
  have hx_mem : x ∈ peripheralSubgroup T v := by
    rw [mem_peripheralSubgroup_iff]
    intro φ _
    have hx3 : x ^ 3 = 1 := Subtype.ext (by
      apply Multiplicative.toAdd.injective
      change (3 : ℕ) • (1 : ZMod 3) = 0
      decide)
    have hφ3 : (φ x) ^ 3 = 1 := by rw [← map_pow, hx3, map_one]
    have hadd : (3 : ℤ) * Multiplicative.toAdd (φ x) = 0 := by
      have h := congrArg Multiplicative.toAdd hφ3
      simpa [nsmul_eq_mul] using h
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd (φ x) = 0
    omega
  have h1 := hfix x hx_mem
  have hneq : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd (1 : ZMod 3) := h1
  have hadd : -(1 : ZMod 3) = (1 : ZMod 3) := by
    simpa using congrArg Multiplicative.toAdd hneq
  exact absurd hadd (by decide)

end Witnesses

end Group
