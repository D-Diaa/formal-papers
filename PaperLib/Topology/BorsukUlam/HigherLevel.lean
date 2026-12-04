/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.BorsukUlam.ProjectiveLevel
public import PaperLib.Topology.BorsukUlam.TopologicalJoin

import PaperLib.Topology.BorsukUlam.StableLevel

/-!
# Stable Level Non-Constancy Obstructions and Stolz–Furuta–Kametani Higher Borsuk–Ulam Bounds

This module completes the equivariant stable-level and higher Borsuk–Ulam hierarchy for topological
group actions and $\mathbb{Z}/2\mathbb{Z}$-spaces, uniting projective Dai–Lam–Milgram evaluations,
fixed-point infinite stable levels, topological-group join-pushout non-constancy obstructions on
subgroup restrictions, and the higher Borsuk–Ulam bounds of Stolz, John Jones, and Furuta–Kametani.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Projective Dai–Lam–Milgram evaluations**: exact evaluations
   $\mathrm{level}_{\mathbb{Z}/2}(\mathbb{RP}^1) = \mathrm{slevel}_{\mathbb{Z}/2}(\mathbb{RP}^1)
   = 2$ and $\mathrm{level}_{\mathbb{Z}/2}(\mathbb{RP}^3) = 3$ on `RealProjectiveOdd 1` and
   `RealProjectiveOdd 2`, complementing the $\mathbb{CP}^1$ evaluations in
   `PaperLib.Topology.BorsukUlam.StableLevel`.
2. **Fixed-point persistence and infinite stable levels**: persistence of non-fixed-point-freeness
   across `TopJoin.iteratedJoinWith`, emptiness of $[X *_q A, *^m A]^G$ and evaluation
   $\mathrm{link}_A(X *_q A, A *_q A) = \mathrm{slink}_A(X, A) = \mathrm{slevel}_A(X) =
   \mathrm{level}_A(X) = \top$ whenever nontrivial $G$ acts freely on $A$ and non-fixed-point-freely
   on $X$, and $\mathrm{slink}_{\mathbb{Z}/2}(D^n, \mathbb{Z}/2) =
   \mathrm{level}_{\mathbb{Z}/2}(D^n) = \mathrm{slevel}_{\mathbb{Z}/2}(D^n) = \top$ on every closed
   Euclidean antipodal disk `AntipodalDisk n`.
3. **Subgroup-restriction non-constancy and join-extension stable level bounds**: level-$k$
   subgroup-restriction constant-hit and non-constancy
   (`PaperLib.Topology.BorsukUlam.RestrictionHitsConstantAtLevelA`,
   `PaperLib.Topology.BorsukUlam.NeverHitsConstantAtLevelA`), subgroup monotonicity, equivariant
   functoriality, sphere transfer over $\mathbb{Z}/2\mathbb{Z}$, unstable level bounds,
   topological-group join-pushout stable level bounds over coset spaces $G / H$ and $G$ itself (and
   discrete groups with continuous constant translations), and concrete witnesses on
   `ComplexProjectiveQuat 1` and `AntipodalSphere n`.
4. **Stolz, John Jones, and Furuta–Kametani predicates, hierarchy, and witnesses**:
   space-parametrized topological bounds (`PaperLib.Topology.BorsukUlam.StolzLevelBound`,
   `PaperLib.Topology.BorsukUlam.JohnJonesBound`,
   `PaperLib.Topology.BorsukUlam.FurutaKametaniBound`,
   `PaperLib.Topology.BorsukUlam.FurutaKametaniStableBound`,
   `PaperLib.Topology.BorsukUlam.ProjectiveNonConstancyAt`), equivalence of
   `PaperLib.Topology.BorsukUlam.FurutaKametaniStableBound` with
   $(L_{\mathrm{FK}}(m) : \overline{\mathbb{R}}) \le \mathrm{slevel}_{\mathbb{Z}/2}(X)$,
   join-destabilization promotion from unstable to stable Furuta–Kametani bounds, logical
   implications and projective pushforward along $\mathbb{RP}^{4m-1} \to_{\mathbb{Z}/2}
   \mathbb{CP}^{2m-1}$, and positive/negative witnesses on $\mathbb{RP}^1$, $\mathbb{RP}^3$,
   $\mathbb{CP}^1$, $D^n$, and $S^0$.

## Main definitions

* `PaperLib.Topology.BorsukUlam.RestrictionHitsConstantAtLevelA`,
  `PaperLib.Topology.BorsukUlam.NeverHitsConstantAtLevelA`: level-$k$ subgroup-restriction
  constant-hit and non-constancy predicates into `TopJoin.iteratedJoin k A`.
* `PaperLib.Topology.BorsukUlam.StolzLevelBound`,
  `PaperLib.Topology.BorsukUlam.JohnJonesBound`,
  `PaperLib.Topology.BorsukUlam.FurutaKametaniBound`,
  `PaperLib.Topology.BorsukUlam.FurutaKametaniStableBound`,
  `PaperLib.Topology.BorsukUlam.ProjectiveNonConstancyAt`: space-parametrized higher Borsuk–Ulam
  lower bound and projective non-constancy predicates.

## Main results

* `PaperLib.Topology.BorsukUlam.levelA_zmod2_realProjectiveOdd_one`,
  `PaperLib.Topology.BorsukUlam.slevelA_zmod2_realProjectiveOdd_one`,
  `PaperLib.Topology.BorsukUlam.levelA_zmod2_realProjectiveOdd_two`: exact
  $\mathbb{Z}/2\mathbb{Z}$-level and stable-level evaluations on $\mathbb{RP}^1$ and
  $\mathbb{RP}^3$.
* `PaperLib.Topology.BorsukUlam.not_isFixedPointFreeAction_iteratedJoinWith`,
  `PaperLib.Topology.BorsukUlam.isEmpty_iteratedJoinWith_of_not_isFixedPointFreeAction`,
  `PaperLib.Topology.BorsukUlam.slink_eq_top_of_not_isFixedPointFreeAction`,
  `PaperLib.Topology.BorsukUlam.slevelA_eq_top_of_not_isFixedPointFreeAction`,
  `PaperLib.Topology.BorsukUlam.levelA_eq_top_of_not_isFixedPointFreeAction`,
  `PaperLib.Topology.BorsukUlam.levelA_zmod2_antipodalDisk`,
  `PaperLib.Topology.BorsukUlam.slevelA_zmod2_antipodalDisk`: infinite stable link and stable level
  on non-fixed-point-free spaces and closed Euclidean antipodal disks.
* `PaperLib.Topology.BorsukUlam.slevelA_quotient_le_of_restrictionHitsConstantAtLevelA`,
  `PaperLib.Topology.BorsukUlam.slevelA_le_of_restrictionHitsConstantAtLevelA`,
  `PaperLib.Topology.BorsukUlam.neverHitsConstantAtLevelA_of_lt_slevelA`,
  `PaperLib.Topology.BorsukUlam.neverHitsConstantAtLevelA_of_lt_slevelA_discrete`: topological-group
  join-extension stable level bounds and non-constancy obstructions.
* `PaperLib.Topology.BorsukUlam.furutaKametaniStableBound_iff_le_slevelA`,
  `PaperLib.Topology.BorsukUlam.furutaKametaniStableBound_of_gJoinDestabilizes`,
  `PaperLib.Topology.BorsukUlam.projectiveNonConstancyAt_of_furutaKametaniStableBound`,
  `PaperLib.Topology.BorsukUlam.furutaKametaniStableBound_complexProjectiveQuat_one`,
  `PaperLib.Topology.BorsukUlam.not_projectiveNonConstancyAt_cpQuat_one_two_three`: higher
  Borsuk–Ulam hierarchy and concrete projective, sphere, and disk witnesses.

## References

* Z. D. Dai and T. Y. Lam, *Levels in algebra and topology* (1984), Commentarii Mathematici
  Helvetici 59, 376–424, Sections 2–4.
* S. Stolz, *The level of real projective spaces* (1989), Commentarii Mathematici Helvetici 64,
  661–674, Theorem 1.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press, Ch.
  0, Ch. 4, ISBN 0-521-79540-0, Zbl 1044.55001.
* [J. Matoušek, *Lectures on Discrete Geometry*][matousek2002] (2002), Graduate Texts in Mathematics
  212, Ch. 2, doi:10.1007/978-1-4613-0039-7, ISBN 978-0-387-95373-1.
* M. Furuta and Y. Kametani, *Equivariant maps between sphere bundles over tori and KO-degree*
  (2005), Noncommutative Geometry and Physics, World Scientific, 253–283.

## Tags

Borsuk–Ulam, equivariant level, stable level, topological join, Stolz, Furuta–Kametani, John Jones
-/

public section

namespace PaperLib.Topology.BorsukUlam

universe u

/-! ### Projective Dai–Lam–Milgram level and stable-level evaluations -/

section ProjectiveStableEvaluations

/-- Exact Dai–Lam–Milgram unstable $\mathbb{Z}/2\mathbb{Z}$-level of $\mathbb{RP}^1$
(`RealProjectiveOdd 1`):
`levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (RealProjectiveOdd 1) = 2`. -/
@[simp, grind =]
theorem levelA_zmod2_realProjectiveOdd_one :
    levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (RealProjectiveOdd 1) = 2 := by
  rw [levelA_zmod2_eq_classicalLevel, classicalLevel_realProjectiveOdd_one]

/-- Exact Dai–Lam–Milgram stable $\mathbb{Z}/2\mathbb{Z}$-level of $\mathbb{RP}^1$
(`RealProjectiveOdd 1`):
`slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (RealProjectiveOdd 1) = 2`. -/
@[simp, grind =]
theorem slevelA_zmod2_realProjectiveOdd_one :
    slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (RealProjectiveOdd 1) = 2 := by
  have he := realProjectiveOddOneEquivariantHomeomorphSphereTwo
  have h1 := slevelA_le_of_equivariantMap (A := Multiplicative (ZMod 2)) he.toEquivariantMap
  have h2 := slevelA_le_of_equivariantMap (A := Multiplicative (ZMod 2)) he.symm.toEquivariantMap
  have hsp :
      slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (AntipodalSphere 2) = 2 := by
    simp
  exact le_antisymm (h1.trans_eq hsp) (hsp.symm.trans_le h2)

/-- Exact Dai–Lam–Milgram unstable $\mathbb{Z}/2\mathbb{Z}$-level of $\mathbb{RP}^3$
(`RealProjectiveOdd 2`):
`levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (RealProjectiveOdd 2) = 3`. -/
@[simp, grind =]
theorem levelA_zmod2_realProjectiveOdd_two :
    levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (RealProjectiveOdd 2) = 3 := by
  rw [levelA_zmod2_eq_classicalLevel, classicalLevel_realProjectiveOdd_two]

end ProjectiveStableEvaluations

/-! ### Fixed-point persistence and infinite stable levels on non-fixed-point-free spaces -/

section FixedPointStableLevels

/-- If a monoid action of `G` on `X` is not fixed-point-free, then the diagonal action of `G` on
`TopJoin.iteratedJoinWith q A X` is also not fixed-point-free for every $q \in \mathbb{N}$. -/
theorem not_isFixedPointFreeAction_iteratedJoinWith {G : Type*} [Monoid G] {A X : Type u}
    [MulAction G A] [MulAction G X] (hX : ¬ IsFixedPointFreeAction G X) (q : ℕ) :
    ¬ IsFixedPointFreeAction G (TopJoin.iteratedJoinWith q A X) := by
  induction q with
  | zero => exact hX
  | succ q ih =>
    intro hsucc
    apply ih
    rw [isFixedPointFreeAction_iff] at hsucc ⊢
    intro z
    obtain ⟨g, hg⟩ := hsucc (TopJoin.inl z)
    exact ⟨g, fun hgz ↦ hg (congrArg TopJoin.inl hgz)⟩

/-- When a nontrivial monoid `G` acts freely on `A` and non-fixed-point-freely on `X`, no
$G$-equivariant homotopy class exists from `TopJoin.iteratedJoinWith q A X` to
`TopJoin.iteratedJoin m A` for any $q, m \in \mathbb{N}$. -/
theorem isEmpty_iteratedJoinWith_of_not_isFixedPointFreeAction {G : Type*} [Monoid G]
    [Nontrivial G] {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] [MulAction G A]
    [MulAction G X] (hA : IsFreeAction G A) (hX : ¬ IsFixedPointFreeAction G X) (q m : ℕ) :
    IsEmpty (EquivariantHomotopyClasses G (TopJoin.iteratedJoinWith q A X)
      (TopJoin.iteratedJoin m A)) :=
  ⟨fun c ↦ by
    induction c using EquivariantHomotopyClasses.ind with
    | h f =>
      have hf : @EquivariantMap G (TopJoin.iteratedJoinWith q A X) (TopJoin.iteratedJoin m A) _ _
          (TopJoin.instMulActionIteratedJoinWith q A X).toSMul
          (TopJoin.instMulActionIteratedJoinWith m A A).toSMul := by
        rw [TopJoin.instMulActionIteratedJoinWith_toSMul_eq,
          TopJoin.instMulActionIteratedJoinWith_toSMul_eq]
        exact f
      exact not_isFixedPointFreeAction_iteratedJoinWith (A := A) hX q
        (IsFreeAction.of_equivariantMap hf
          (TopJoin.isFreeAction_iteratedJoin hA m)).isFixedPointFreeAction⟩

/-- When a nontrivial monoid `G` acts freely on `A` and non-fixed-point-freely on `X`, every
stage-$q$ equivariant link $\mathrm{link}_A(X *_q A, A *_q A)$ equals $\top$. -/
theorem link_iteratedJoinWith_eq_top_of_not_isFixedPointFreeAction {G : Type*} [Monoid G]
    [Nontrivial G] {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] [MulAction G A]
    [MulAction G X] (hA : IsFreeAction G A) (hX : ¬ IsFixedPointFreeAction G X) (q : ℕ) :
    link G A (TopJoin.iteratedJoinWith q A X) (TopJoin.iteratedJoinWith q A A) = ⊤ := by
  have hno := isEmpty_iteratedJoinWith_of_not_isFixedPointFreeAction hA hX q
  rw [link_of_isEmpty (hno q), sInf_eq_top]
  rintro _ ⟨k, rfl, hk⟩
  have hadd := (TopJoin.nonempty_equivariantHomotopyClasses_iteratedJoinWith_add_right k q).mp hk
  exact False.elim ((not_nonempty_iff.mpr (hno (q + k))) hadd)

/-- When a nontrivial monoid `G` acts freely on `A` and non-fixed-point-freely on `X`, the stable
link $\mathrm{slink}_A(X, A)$ equals $\top$. -/
theorem slink_eq_top_of_not_isFixedPointFreeAction {G : Type*} [Monoid G] [Nontrivial G]
    {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] [MulAction G A] [MulAction G X]
    (hA : IsFreeAction G A) (hX : ¬ IsFixedPointFreeAction G X) :
    slink G A X A = ⊤ := by
  rw [slink_def, iInf_eq_top]
  exact link_iteratedJoinWith_eq_top_of_not_isFixedPointFreeAction hA hX

/-- When a nontrivial monoid `G` acts freely on `A` and non-fixed-point-freely on `X`, the stable
level $\mathrm{slevel}_A(X)$ equals $\top$. -/
theorem slevelA_eq_top_of_not_isFixedPointFreeAction {G : Type*} [Monoid G] [Nontrivial G]
    {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] [MulAction G A] [MulAction G X]
    (hA : IsFreeAction G A) (hX : ¬ IsFixedPointFreeAction G X) :
    slevelA G A X = ⊤ := by
  rw [slevelA_def, slink_eq_top_of_not_isFixedPointFreeAction hA hX,
    EReal.top_add_of_ne_bot (by decide)]

/-- When a nontrivial monoid `G` acts freely on `A` and non-fixed-point-freely on `X`, the unstable
level $\mathrm{level}_A(X)$ equals $\top$. -/
theorem levelA_eq_top_of_not_isFixedPointFreeAction {G : Type*} [Monoid G] [Nontrivial G]
    {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] [MulAction G A] [MulAction G X]
    (hA : IsFreeAction G A) (hX : ¬ IsFixedPointFreeAction G X) :
    levelA G A X = ⊤ :=
  eq_top_mono (slevelA_le_levelA G A X) (slevelA_eq_top_of_not_isFixedPointFreeAction hA hX)

/-- Every closed Euclidean antipodal disk `AntipodalDisk n` satisfies
$\mathrm{slink}_{\mathbb{Z}/2}(D^n, \mathbb{Z}/2) = \top$. -/
@[simp]
theorem slink_zmod2_antipodalDisk (n : ℕ) :
    slink (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (AntipodalDisk n)
      (Multiplicative (ZMod 2)) = ⊤ :=
  slink_eq_top_of_not_isFixedPointFreeAction isFreeAction_zmod2
    (not_isFixedPointFreeAction_antipodalDisk n)

/-- Every closed Euclidean antipodal disk `AntipodalDisk n` satisfies
$\mathrm{level}_{\mathbb{Z}/2}(D^n) = \top$. -/
@[simp]
theorem levelA_zmod2_antipodalDisk (n : ℕ) :
    levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (AntipodalDisk n) = ⊤ :=
  levelA_eq_top_of_not_isFixedPointFreeAction isFreeAction_zmod2
    (not_isFixedPointFreeAction_antipodalDisk n)

/-- Every closed Euclidean antipodal disk `AntipodalDisk n` satisfies
$\mathrm{slevel}_{\mathbb{Z}/2}(D^n) = \top$. -/
@[simp]
theorem slevelA_zmod2_antipodalDisk (n : ℕ) :
    slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (AntipodalDisk n) = ⊤ :=
  slevelA_eq_top_of_not_isFixedPointFreeAction isFreeAction_zmod2
    (not_isFixedPointFreeAction_antipodalDisk n)

end FixedPointStableLevels

/-! ### Subgroup-restriction non-constancy and join-extension stable level bounds -/

section ThresholdNonConstancy

/-- Predicate that the subgroup restriction $[X, *^k A]^G \to [X, *^k A]^H$ hits a constant
$H$-equivariant homotopy class. -/
def RestrictionHitsConstantAtLevelA (G : Type*) [Group G] (H : Subgroup G) (A X : Type u)
    [TopologicalSpace A] [TopologicalSpace X] [MulAction G A] [MulAction G X] (k : ℕ) : Prop :=
  RestrictionHitsConstant G H X (TopJoin.iteratedJoin k A)

/-- Characterization of `PaperLib.Topology.BorsukUlam.RestrictionHitsConstantAtLevelA` as
`RestrictionHitsConstant G H X (TopJoin.iteratedJoin k A)`. -/
theorem restrictionHitsConstantAtLevelA_iff (G : Type*) [Group G] (H : Subgroup G) (A X : Type u)
    [TopologicalSpace A] [TopologicalSpace X] [MulAction G A] [MulAction G X] (k : ℕ) :
    RestrictionHitsConstantAtLevelA G H A X k ↔
      RestrictionHitsConstant G H X (TopJoin.iteratedJoin k A) :=
  Iff.rfl

/-- Predicate that the subgroup restriction $[X, *^k A]^G \to [X, *^k A]^H$ never hits any constant
$H$-equivariant homotopy class. -/
def NeverHitsConstantAtLevelA (G : Type*) [Group G] (H : Subgroup G) (A X : Type u)
    [TopologicalSpace A] [TopologicalSpace X] [MulAction G A] [MulAction G X] (k : ℕ) : Prop :=
  ¬ RestrictionHitsConstant G H X (TopJoin.iteratedJoin k A)

/-- Characterization of `PaperLib.Topology.BorsukUlam.NeverHitsConstantAtLevelA` as the negation of
`RestrictionHitsConstant G H X (TopJoin.iteratedJoin k A)`. -/
theorem neverHitsConstantAtLevelA_iff (G : Type*) [Group G] (H : Subgroup G) (A X : Type u)
    [TopologicalSpace A] [TopologicalSpace X] [MulAction G A] [MulAction G X] (k : ℕ) :
    NeverHitsConstantAtLevelA G H A X k ↔
      ¬ RestrictionHitsConstant G H X (TopJoin.iteratedJoin k A) :=
  Iff.rfl

/-- Subgroup monotonicity of `RestrictionHitsConstantAtLevelA`: if $[X, *^k A]^G \to [X, *^k A]^H$
hits a constant $H$-equivariant class and $K \le H$, then $[X, *^k A]^G \to [X, *^k A]^K$ hits a
constant $K$-equivariant class. -/
theorem RestrictionHitsConstantAtLevelA.mono {G : Type*} [Group G] {K H : Subgroup G}
    (hKH : K ≤ H) {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] [MulAction G A]
    [MulAction G X] {k : ℕ} (h : RestrictionHitsConstantAtLevelA G H A X k) :
    RestrictionHitsConstantAtLevelA G K A X k :=
  RestrictionHitsConstant.mono hKH h

/-- Specialization of `RestrictionHitsConstantAtLevelA.mono` to the trivial subgroup
$\bot \le H$. -/
theorem RestrictionHitsConstantAtLevelA.mono_bot {G : Type*} [Group G] {H : Subgroup G}
    {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] [MulAction G A] [MulAction G X]
    {k : ℕ} (h : RestrictionHitsConstantAtLevelA G H A X k) :
    RestrictionHitsConstantAtLevelA G (⊥ : Subgroup G) A X k :=
  RestrictionHitsConstant.mono_bot h

/-- Upward subgroup monotonicity of `NeverHitsConstantAtLevelA` along $K \le H$: if no
$G$-equivariant homotopy class restricts to a constant $K$-equivariant class, then none restricts to
a constant $H$-equivariant class. -/
theorem NeverHitsConstantAtLevelA.mono {G : Type*} [Group G] {K H : Subgroup G} (hKH : K ≤ H)
    {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] [MulAction G A] [MulAction G X]
    {k : ℕ} (h : NeverHitsConstantAtLevelA G K A X k) :
    NeverHitsConstantAtLevelA G H A X k :=
  fun hH ↦ h (hH.mono hKH)

/-- Contravariant pullback of `RestrictionHitsConstantAtLevelA` along a $G$-equivariant continuous
map $X' \to_G X$. -/
theorem RestrictionHitsConstantAtLevelA.of_equivariantMap_left {G : Type*} [Group G]
    {H : Subgroup G} {A X X' : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace X'] [MulAction G A] [MulAction G X] [MulAction G X']
    (φ : EquivariantMap G X' X) {k : ℕ} (h : RestrictionHitsConstantAtLevelA G H A X k) :
    RestrictionHitsConstantAtLevelA G H A X' k :=
  RestrictionHitsConstant.of_equivariantMap_left φ h

/-- Covariant pushforward of `NeverHitsConstantAtLevelA` along a $G$-equivariant continuous map
$X \to_G X'$. -/
theorem NeverHitsConstantAtLevelA.of_equivariantMap_left {G : Type*} [Group G]
    {H : Subgroup G} {A X X' : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace X'] [MulAction G A] [MulAction G X] [MulAction G X']
    (φ : EquivariantMap G X X') {k : ℕ} (h : NeverHitsConstantAtLevelA G H A X k) :
    NeverHitsConstantAtLevelA G H A X' k :=
  fun h' ↦ h (h'.of_equivariantMap_left φ)

/-- Over $\mathbb{Z}/2\mathbb{Z}$, `RestrictionHitsConstantAtLevelA` at level $k$ is equivalent to
`RestrictionHitsConstant` into the antipodal sphere `AntipodalSphere (k + 1)`. -/
theorem restrictionHitsConstantAtLevelA_zmod2_iff_sphere
    (H : Subgroup (Multiplicative (ZMod 2))) (X : Type) [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] (k : ℕ) :
    RestrictionHitsConstantAtLevelA (Multiplicative (ZMod 2)) H (Multiplicative (ZMod 2)) X k ↔
      RestrictionHitsConstant (Multiplicative (ZMod 2)) H X (AntipodalSphere (k + 1)) :=
  restrictionHitsConstant_iteratedJoin_zmod2_iff_sphere_right H X k

/-- Over $\mathbb{Z}/2\mathbb{Z}$, `NeverHitsConstantAtLevelA` at level $k$ is equivalent to
non-constancy of subgroup restrictions into `AntipodalSphere (k + 1)`. -/
theorem neverHitsConstantAtLevelA_zmod2_iff_sphere
    (H : Subgroup (Multiplicative (ZMod 2))) (X : Type) [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] (k : ℕ) :
    NeverHitsConstantAtLevelA (Multiplicative (ZMod 2)) H (Multiplicative (ZMod 2)) X k ↔
      ¬ RestrictionHitsConstant (Multiplicative (ZMod 2)) H X (AntipodalSphere (k + 1)) :=
  not_congr (restrictionHitsConstantAtLevelA_zmod2_iff_sphere H X k)

/-- If $[X, *^k A]^G \to [X, *^k A]^H$ hits a constant $H$-equivariant class, then the unstable
level satisfies $\mathrm{level}_A(X) \le (k + 1 : \overline{\mathbb{R}})$. -/
theorem levelA_le_of_restrictionHitsConstantAtLevelA {G : Type*} [Group G] {H : Subgroup G}
    {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] [MulAction G A] [MulAction G X]
    {k : ℕ} (h : RestrictionHitsConstantAtLevelA G H A X k) :
    levelA G A X ≤ ((k + 1 : ℕ) : EReal) := by
  rw [restrictionHitsConstantAtLevelA_iff, restrictionHitsConstant_iff_exists_equivariantMap] at h
  rcases h with ⟨f, _, _, _⟩
  have hf : EquivariantMap G X (TopJoin.iteratedJoin k A) := by
    rw [← TopJoin.instMulActionIteratedJoinWith_toSMul_eq]
    exact f
  exact (levelA_le_succ_natCast_iff k).mpr ⟨EquivariantHomotopyClasses.mk hf⟩

/-- Whenever $(k + 1 : \overline{\mathbb{R}}) < \mathrm{level}_A(X)$, the restriction
$[X, *^k A]^G \to [X, *^k A]^H$ never hits a constant $H$-equivariant class. -/
theorem neverHitsConstantAtLevelA_of_lt_levelA {G : Type*} [Group G] {H : Subgroup G}
    {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] [MulAction G A] [MulAction G X]
    {k : ℕ} (hlt : ((k + 1 : ℕ) : EReal) < levelA G A X) :
    NeverHitsConstantAtLevelA G H A X k :=
  fun h ↦ not_le_of_gt hlt (levelA_le_of_restrictionHitsConstantAtLevelA h)

private lemma slevelA_le_natCast_of_nonempty_topJoin {G : Type*} [Monoid G] {B X : Type u}
    [TopologicalSpace B] [TopologicalSpace X] [MulAction G B] [MulAction G X] {k : ℕ}
    (h : Nonempty (@EquivariantMap G (TopJoin X B) (TopJoin.iteratedJoin k B) _ _
      TopJoin.instSMul (TopJoin.instMulActionIteratedJoinWith k B B).toSMul)) :
    slevelA G B X ≤ (k : EReal) := by
  obtain ⟨f⟩ := h
  have hf : @EquivariantMap G (TopJoin X B) (TopJoin.iteratedJoin k B) _ _
      TopJoin.instSMul (TopJoin.instSMulIteratedJoinWith k B B) := by
    rw [← TopJoin.instMulActionIteratedJoinWith_toSMul_eq]
    exact f
  have hjoin : Nonempty (EquivariantHomotopyClasses G (TopJoin.iteratedJoinWith 1 B X)
      (TopJoin.iteratedJoin k B)) :=
    ⟨EquivariantHomotopyClasses.mk hf⟩
  rcases k with _ | m
  · have hlink : link G B X B ≤ -((1 : ℕ) : EReal) := (link_le_neg_natCast_iff 1).mpr hjoin
    have hle := add_le_add_left ((slink_le_link G B X B).trans hlink) 1
    rw [slevelA_def, Nat.cast_zero]
    simpa [← EReal.coe_natCast, ← EReal.coe_neg, ← EReal.coe_one, ← EReal.coe_add, add_comm]
      using hle
  · exact (slevelA_le_succ_natCast_iff m).mpr ⟨1, hjoin⟩

private lemma continuousSMul_iteratedJoin_toSMul {G : Type u} [Monoid G] [TopologicalSpace G]
    (B : Type u) [TopologicalSpace B] [MulAction G B] (k : ℕ)
    [ContinuousSMul G (TopJoin.iteratedJoin k B)] :
    @ContinuousSMul G (TopJoin.iteratedJoin k B)
      (TopJoin.instMulActionIteratedJoinWith k B B).toSMul _ _ := by
  rw [TopJoin.instMulActionIteratedJoinWith_toSMul_eq]
  infer_instance

/-- For a topological group `G`, if $[X, *^k(G / H)]^G \to [X, *^k(G / H)]^H$ hits a constant
$H$-equivariant class, then $\mathrm{slevel}_{G / H}(X) \le (k : \overline{\mathbb{R}})$. -/
theorem slevelA_quotient_le_of_restrictionHitsConstantAtLevelA {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G} {X : Type u}
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {k : ℕ}
    [ContinuousSMul G (TopJoin.iteratedJoin k (G ⧸ H))]
    (h : RestrictionHitsConstantAtLevelA G H (G ⧸ H) X k) :
    slevelA G (G ⧸ H) X ≤ (k : EReal) :=
  slevelA_le_natCast_of_nonempty_topJoin
    (@nonempty_equivariantMap_topJoin_quotient_of_restrictionHitsConstant G X _ _ _ H
      (TopJoin.iteratedJoin k (G ⧸ H)) _ _ _
      (TopJoin.instMulActionIteratedJoinWith k (G ⧸ H) (G ⧸ H)) _
      (continuousSMul_iteratedJoin_toSMul (G ⧸ H) k) h)

/-- For a topological group `G`, whenever $(k : \overline{\mathbb{R}}) <
\mathrm{slevel}_{G / H}(X)$, the restriction $[X, *^k(G / H)]^G \to [X, *^k(G / H)]^H$ never hits
a constant $H$-equivariant class. -/
theorem neverHitsConstantAtLevelA_quotient_of_lt_slevelA {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G} {X : Type u}
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {k : ℕ}
    [ContinuousSMul G (TopJoin.iteratedJoin k (G ⧸ H))]
    (hlt : (k : EReal) < slevelA G (G ⧸ H) X) :
    NeverHitsConstantAtLevelA G H (G ⧸ H) X k :=
  fun h ↦ not_le_of_gt hlt (slevelA_quotient_le_of_restrictionHitsConstantAtLevelA h)

/-- For a topological group `G`, if $[X, *^k G]^G \to [X, *^k G]^H$ hits a constant $H$-equivariant
class, then $\mathrm{slevel}_G(X) \le (k : \overline{\mathbb{R}})$. -/
theorem slevelA_le_of_restrictionHitsConstantAtLevelA {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G} {X : Type u}
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {k : ℕ}
    [ContinuousSMul G (TopJoin.iteratedJoin k G)]
    (h : RestrictionHitsConstantAtLevelA G H G X k) :
    slevelA G G X ≤ (k : EReal) :=
  slevelA_le_natCast_of_nonempty_topJoin
    (@nonempty_equivariantMap_topJoin_self_of_restrictionHitsConstant_bot G X _ _ _
      (TopJoin.iteratedJoin k G) _ _ _ (TopJoin.instMulActionIteratedJoinWith k G G) _
      (continuousSMul_iteratedJoin_toSMul G k) h.mono_bot)

/-- For a topological group `G`, whenever $(k : \overline{\mathbb{R}}) < \mathrm{slevel}_G(X)$,
the restriction $[X, *^k G]^G \to [X, *^k G]^H$ never hits a constant $H$-equivariant class. -/
theorem neverHitsConstantAtLevelA_of_lt_slevelA {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G} {X : Type u}
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {k : ℕ}
    [ContinuousSMul G (TopJoin.iteratedJoin k G)]
    (hlt : (k : EReal) < slevelA G G X) :
    NeverHitsConstantAtLevelA G H G X k :=
  fun h ↦ not_le_of_gt hlt (slevelA_le_of_restrictionHitsConstantAtLevelA h)

/-- For a discrete group `G` acting by continuous translations on `X`, if
$[X, *^k G]^G \to [X, *^k G]^H$ hits a constant $H$-equivariant class, then
$\mathrm{slevel}_G(X) \le (k : \overline{\mathbb{R}})$. -/
theorem slevelA_le_of_restrictionHitsConstantAtLevelA_discrete {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] {H : Subgroup G} {X : Type u} [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {k : ℕ}
    (h : RestrictionHitsConstantAtLevelA G H G X k) :
    slevelA G G X ≤ (k : EReal) := by
  have hGG : ContinuousConstSMul G G := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have hGX : ContinuousSMul G X := ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  have hGJoinConst : ContinuousConstSMul G (TopJoin.iteratedJoin k G) :=
    @TopJoin.instContinuousConstSMulIteratedJoinWith G k G G _ _ _ _ hGG hGG
  have hGJoin : ContinuousSMul G (TopJoin.iteratedJoin k G) :=
    ⟨continuous_prod_of_discrete_left.mpr hGJoinConst.continuous_const_smul⟩
  exact @slevelA_le_of_restrictionHitsConstantAtLevelA G _ _ _ H X _ _ hGX k hGJoin h

/-- For a discrete group `G` acting by continuous translations on `X`, whenever
$(k : \overline{\mathbb{R}}) < \mathrm{slevel}_G(X)$, the restriction
$[X, *^k G]^G \to [X, *^k G]^H$ never hits a constant $H$-equivariant class. -/
theorem neverHitsConstantAtLevelA_of_lt_slevelA_discrete {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] {H : Subgroup G} {X : Type u} [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {k : ℕ} (hlt : (k : EReal) < slevelA G G X) :
    NeverHitsConstantAtLevelA G H G X k :=
  fun h ↦ not_le_of_gt hlt (slevelA_le_of_restrictionHitsConstantAtLevelA_discrete h)

/-- Positive non-constancy witness on $\mathbb{CP}^1$ (`ComplexProjectiveQuat 1`): for every
subgroup $H \le \mathbb{Z}/2\mathbb{Z}$, no $\mathbb{Z}/2\mathbb{Z}$-equivariant homotopy class from
$\mathbb{CP}^1$ to $*^2(\mathbb{Z}/2\mathbb{Z}) \cong_{\mathbb{Z}/2} S^2$ restricts to a constant
$H$-equivariant class. -/
theorem neverHitsConstantAtLevelA_complexProjectiveQuat_one_two
    (H : Subgroup (Multiplicative (ZMod 2))) :
    NeverHitsConstantAtLevelA (Multiplicative (ZMod 2)) H
      (Multiplicative (ZMod 2)) (ComplexProjectiveQuat 1) 2 := by
  apply neverHitsConstantAtLevelA_of_lt_slevelA_discrete
  rw [slevelA_zmod2_complexProjectiveQuat_one]
  exact_mod_cast (by decide : 2 < 3)

/-- Equatorial constant-hit witness on antipodal spheres: for every $n \in \mathbb{N}$, the
equatorial inclusion $S^{n-1} \to_{\mathbb{Z}/2} S^n$ witnesses `RestrictionHitsConstantAtLevelA` at
level $n$ over $\bot$. -/
theorem restrictionHitsConstantAtLevelA_antipodalSphere_succ (n : ℕ) :
    RestrictionHitsConstantAtLevelA (Multiplicative (ZMod 2))
      (⊥ : Subgroup (Multiplicative (ZMod 2)))
      (Multiplicative (ZMod 2)) (AntipodalSphere n) n := by
  rw [restrictionHitsConstantAtLevelA_zmod2_iff_sphere,
    restrictionHitsConstant_iff_exists_equivariantMap]
  exact ⟨AntipodalSphere.sphereInl n, AntipodalSphere.northPole n,
    AntipodalSphere.smul_northPole_bot n,
    AntipodalSphere.sphereInl_restrictSubgroup_bot_homotopic_const n⟩

/-- Negative witness on antipodal spheres: for every $n \in \mathbb{N}$, `NeverHitsConstantAtLevelA`
fails for `AntipodalSphere n` at level $n$ over $\bot$. -/
theorem not_neverHitsConstantAtLevelA_antipodalSphere_succ (n : ℕ) :
    ¬ NeverHitsConstantAtLevelA (Multiplicative (ZMod 2))
        (⊥ : Subgroup (Multiplicative (ZMod 2)))
        (Multiplicative (ZMod 2)) (AntipodalSphere n) n :=
  not_not.mpr (restrictionHitsConstantAtLevelA_antipodalSphere_succ n)

/-- Positive constant-hit witness on $\mathbb{CP}^1$ (`ComplexProjectiveQuat 1`) at level $3$:
post-composing `hopfEquivariantMap` with the equatorial inclusion $S^2 \to_{\mathbb{Z}/2} S^3$
hits the north-pole constant class over $\bot$. -/
theorem restrictionHitsConstantAtLevelA_cpQuat_one_three :
    RestrictionHitsConstantAtLevelA (Multiplicative (ZMod 2))
      (⊥ : Subgroup (Multiplicative (ZMod 2)))
      (Multiplicative (ZMod 2)) (ComplexProjectiveQuat 1) 3 :=
  (restrictionHitsConstantAtLevelA_antipodalSphere_succ 3).of_equivariantMap_left hopfEquivariantMap

/-- Negative non-constancy witness on $\mathbb{CP}^1$ (`ComplexProjectiveQuat 1`) at level $3$
over $\bot$. -/
theorem not_neverHitsConstantAtLevelA_cpQuat_one_three :
    ¬ NeverHitsConstantAtLevelA (Multiplicative (ZMod 2))
        (⊥ : Subgroup (Multiplicative (ZMod 2)))
        (Multiplicative (ZMod 2)) (ComplexProjectiveQuat 1) 3 :=
  not_not.mpr restrictionHitsConstantAtLevelA_cpQuat_one_three

end ThresholdNonConstancy

/-! ### Stolz, John Jones, and Furuta–Kametani topological level bounds and hierarchy -/

section StolzFurutaKametaniBounds

/-- Space-parametrized Stolz level lower bound predicate: a $\mathbb{Z}/2\mathbb{Z}$-space `X`
satisfies Stolz's level bound at $k \in \mathbb{N}$ when
$(\mathrm{stolzLevelFormula}(k) : \overline{\mathbb{R}}) \le \mathrm{level}_{\mathbb{Z}/2}(X)$. -/
def StolzLevelBound (X : Type) [TopologicalSpace X] [MulAction (Multiplicative (ZMod 2)) X]
    (k : ℕ) : Prop :=
  ((stolzLevelFormula k : ℕ) : EReal) ≤
    levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X

/-- Characterization of `PaperLib.Topology.BorsukUlam.StolzLevelBound`. -/
theorem stolzLevelBound_iff (X : Type) [TopologicalSpace X] [MulAction (Multiplicative (ZMod 2)) X]
    (k : ℕ) :
    StolzLevelBound X k ↔
      ((stolzLevelFormula k : ℕ) : EReal) ≤
        levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X :=
  Iff.rfl

/-- Space-parametrized John Jones level lower bound predicate: a $\mathbb{Z}/2\mathbb{Z}$-space `X`
satisfies John Jones's bound at $m \in \mathbb{N}$ when
$(\mathrm{johnJonesFormula}(m) : \overline{\mathbb{R}}) \le \mathrm{level}_{\mathbb{Z}/2}(X)$. -/
def JohnJonesBound (X : Type) [TopologicalSpace X] [MulAction (Multiplicative (ZMod 2)) X]
    (m : ℕ) : Prop :=
  ((johnJonesFormula m : ℕ) : EReal) ≤
    levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X

/-- Characterization of `PaperLib.Topology.BorsukUlam.JohnJonesBound`. -/
theorem johnJonesBound_iff (X : Type) [TopologicalSpace X] [MulAction (Multiplicative (ZMod 2)) X]
    (m : ℕ) :
    JohnJonesBound X m ↔
      ((johnJonesFormula m : ℕ) : EReal) ≤
        levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X :=
  Iff.rfl

/-- Space-parametrized Furuta–Kametani level lower bound predicate: a
$\mathbb{Z}/2\mathbb{Z}$-space `X` satisfies the Furuta–Kametani bound at $m \in \mathbb{N}$ when
$(\mathrm{furutaKametaniFormula}(m) : \overline{\mathbb{R}}) \le
\mathrm{level}_{\mathbb{Z}/2}(X)$. -/
def FurutaKametaniBound (X : Type) [TopologicalSpace X] [MulAction (Multiplicative (ZMod 2)) X]
    (m : ℕ) : Prop :=
  ((furutaKametaniFormula m : ℕ) : EReal) ≤
    levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X

/-- Characterization of `PaperLib.Topology.BorsukUlam.FurutaKametaniBound`. -/
theorem furutaKametaniBound_iff (X : Type) [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] (m : ℕ) :
    FurutaKametaniBound X m ↔
      ((furutaKametaniFormula m : ℕ) : EReal) ≤
        levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X :=
  Iff.rfl

/-- Space-parametrized stable Furuta–Kametani link lower bound predicate: for every stabilization
stage $q \in \mathbb{N}$, $(\mathrm{furutaKametaniFormula}(m) - 1 : \overline{\mathbb{R}}) \le
\mathrm{link}_{\mathbb{Z}/2}(X *_q \mathbb{Z}/2, \mathbb{Z}/2 *_q \mathbb{Z}/2)$. -/
def FurutaKametaniStableBound (X : Type) [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] (m : ℕ) : Prop :=
  ∀ q : ℕ, ((furutaKametaniFormula m - 1 : ℕ) : EReal) ≤
    link (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
      (TopJoin.iteratedJoinWith q (Multiplicative (ZMod 2)) X)
      (TopJoin.iteratedJoinWith q (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))

/-- Characterization of `PaperLib.Topology.BorsukUlam.FurutaKametaniStableBound` across all
stabilization stages $q \in \mathbb{N}$. -/
theorem furutaKametaniStableBound_iff (X : Type) [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] (m : ℕ) :
    FurutaKametaniStableBound X m ↔
      ∀ q : ℕ, ((furutaKametaniFormula m - 1 : ℕ) : EReal) ≤
        link (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
          (TopJoin.iteratedJoinWith q (Multiplicative (ZMod 2)) X)
          (TopJoin.iteratedJoinWith q (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) :=
  Iff.rfl

/-- Projective-bundle map non-constancy predicate at $(m, k)$: whenever
$k < \mathrm{furutaKametaniFormula}(m)$, the forgetful restriction
$[X, *^k(\mathbb{Z}/2\mathbb{Z})]^{\mathbb{Z}/2} \to [X, *^k(\mathbb{Z}/2\mathbb{Z})]^{\{1\}}$
never hits a constant homotopy class. -/
def ProjectiveNonConstancyAt (X : Type) [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] (m k : ℕ) : Prop :=
  k < furutaKametaniFormula m →
    NeverHitsConstantAtLevelA (Multiplicative (ZMod 2)) (⊥ : Subgroup (Multiplicative (ZMod 2)))
      (Multiplicative (ZMod 2)) X k

/-- Characterization of `PaperLib.Topology.BorsukUlam.ProjectiveNonConstancyAt` at $(m, k)$. -/
theorem projectiveNonConstancyAt_iff (X : Type) [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] (m k : ℕ) :
    ProjectiveNonConstancyAt X m k ↔
      (k < furutaKametaniFormula m →
        NeverHitsConstantAtLevelA (Multiplicative (ZMod 2))
          (⊥ : Subgroup (Multiplicative (ZMod 2))) (Multiplicative (ZMod 2)) X k) :=
  Iff.rfl

/-- Covariant pushforward of `StolzLevelBound` along a $\mathbb{Z}/2\mathbb{Z}$-equivariant
continuous map $X \to_{\mathbb{Z}/2} X'$. -/
theorem StolzLevelBound.of_equivariantMap {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [MulAction (Multiplicative (ZMod 2)) X] [MulAction (Multiplicative (ZMod 2)) X']
    (f : EquivariantMap (Multiplicative (ZMod 2)) X X') {k : ℕ} (h : StolzLevelBound X k) :
    StolzLevelBound X' k := by
  rw [stolzLevelBound_iff] at h ⊢
  exact h.trans (levelA_le_of_equivariantMap f)

/-- Covariant pushforward of `JohnJonesBound` along a $\mathbb{Z}/2\mathbb{Z}$-equivariant
continuous map $X \to_{\mathbb{Z}/2} X'$. -/
theorem JohnJonesBound.of_equivariantMap {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [MulAction (Multiplicative (ZMod 2)) X] [MulAction (Multiplicative (ZMod 2)) X']
    (f : EquivariantMap (Multiplicative (ZMod 2)) X X') {m : ℕ} (h : JohnJonesBound X m) :
    JohnJonesBound X' m := by
  rw [johnJonesBound_iff] at h ⊢
  exact h.trans (levelA_le_of_equivariantMap f)

/-- Covariant pushforward of `FurutaKametaniBound` along a $\mathbb{Z}/2\mathbb{Z}$-equivariant
continuous map $X \to_{\mathbb{Z}/2} X'$. -/
theorem FurutaKametaniBound.of_equivariantMap {X X' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] [MulAction (Multiplicative (ZMod 2)) X]
    [MulAction (Multiplicative (ZMod 2)) X']
    (f : EquivariantMap (Multiplicative (ZMod 2)) X X') {m : ℕ} (h : FurutaKametaniBound X m) :
    FurutaKametaniBound X' m := by
  rw [furutaKametaniBound_iff] at h ⊢
  exact h.trans (levelA_le_of_equivariantMap f)

/-- Equivalence of `FurutaKametaniStableBound` at $m$ with the stable level inequality
$(\mathrm{furutaKametaniFormula}(m) : \overline{\mathbb{R}}) \le
\mathrm{slevel}_{\mathbb{Z}/2}(X)$. -/
theorem furutaKametaniStableBound_iff_le_slevelA (X : Type) [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] (m : ℕ) :
    FurutaKametaniStableBound X m ↔
      ((furutaKametaniFormula m : ℕ) : EReal) ≤
        slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X := by
  have hm := one_le_furutaKametaniFormula m
  have hcast : ((furutaKametaniFormula m : ℕ) : EReal) =
      ((furutaKametaniFormula m - 1 : ℕ) : EReal) + 1 := by
    exact_mod_cast congrArg (Nat.cast (R := EReal))
      (by omega : furutaKametaniFormula m = (furutaKametaniFormula m - 1) + 1)
  rw [furutaKametaniStableBound_iff, slevelA_def, slink_def, hcast,
    ereal_add_one_le_add_one_iff, le_iInf_iff]

/-- Covariant pushforward of `FurutaKametaniStableBound` along a
$\mathbb{Z}/2\mathbb{Z}$-equivariant continuous map $X \to_{\mathbb{Z}/2} X'$. -/
theorem FurutaKametaniStableBound.of_equivariantMap {X X' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] [MulAction (Multiplicative (ZMod 2)) X]
    [MulAction (Multiplicative (ZMod 2)) X']
    (f : EquivariantMap (Multiplicative (ZMod 2)) X X') {m : ℕ}
    (h : FurutaKametaniStableBound X m) : FurutaKametaniStableBound X' m := by
  rw [furutaKametaniStableBound_iff_le_slevelA] at h ⊢
  exact h.trans (slevelA_le_of_equivariantMap f)

/-- Covariant pushforward of `ProjectiveNonConstancyAt` along a
$\mathbb{Z}/2\mathbb{Z}$-equivariant continuous map $X \to_{\mathbb{Z}/2} X'$. -/
theorem ProjectiveNonConstancyAt.of_equivariantMap {X X' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] [MulAction (Multiplicative (ZMod 2)) X]
    [MulAction (Multiplicative (ZMod 2)) X']
    (f : EquivariantMap (Multiplicative (ZMod 2)) X X') {m k : ℕ}
    (h : ProjectiveNonConstancyAt X m k) : ProjectiveNonConstancyAt X' m k :=
  fun hk ↦ (h hk).of_equivariantMap_left f

/-- Bridge from `StolzLevelTheoremFor k` (for $k \ge 1$) to `StolzLevelBound` on
`RealProjectiveOdd k`. -/
theorem stolzLevelBound_realProjectiveOdd_of_stolzLevelTheoremFor {k : ℕ} (hk : 1 ≤ k)
    (h : StolzLevelTheoremFor k) : StolzLevelBound (RealProjectiveOdd k) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [stolzLevelBound_iff, levelA_zmod2_eq_classicalLevel, (stolzLevelTheoremFor_iff (m + 1)).mp h]

/-- The stable Furuta–Kametani bound at $m$ implies the unstable Furuta–Kametani bound at $m$. -/
theorem furutaKametaniBound_of_furutaKametaniStableBound {X : Type} [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] {m : ℕ} (h : FurutaKametaniStableBound X m) :
    FurutaKametaniBound X m := by
  rw [furutaKametaniBound_iff]
  exact ((furutaKametaniStableBound_iff_le_slevelA X m).mp h).trans
    (slevelA_le_levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X)

/-- On any nonempty $\mathbb{Z}/2\mathbb{Z}$-space `X` satisfying `GJoinDestabilizes` against all
iterated joins $*^k(\mathbb{Z}/2\mathbb{Z})$, the unstable Furuta–Kametani bound at $m$ promotes to
the stable Furuta–Kametani bound at $m$. -/
theorem furutaKametaniStableBound_of_gJoinDestabilizes {X : Type} [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] [Nonempty X]
    (hdestab : ∀ k : ℕ, GJoinDestabilizes (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X
      (TopJoin.iteratedJoin k (Multiplicative (ZMod 2))))
    {m : ℕ} (h : FurutaKametaniBound X m) : FurutaKametaniStableBound X m := by
  rw [furutaKametaniStableBound_iff_le_slevelA,
    slevelA_zmod2_eq_levelA_of_gJoinDestabilizes hdestab, ← furutaKametaniBound_iff]
  exact h

/-- The Furuta–Kametani level bound at $m$ implies Stolz's level bound at $2m$. -/
theorem stolzLevelBound_two_mul_of_furutaKametaniBound {X : Type} [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] {m : ℕ} (h : FurutaKametaniBound X m) :
    StolzLevelBound X (2 * m) := by
  rw [furutaKametaniBound_iff] at h
  rw [stolzLevelBound_iff]
  exact (Nat.cast_le.mpr (stolzLevelFormula_two_mul_le_furutaKametaniFormula m)).trans h

/-- John Jones's bound at $m$ implies the Furuta–Kametani level bound at $m$. -/
theorem furutaKametaniBound_of_johnJonesBound {X : Type} [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] {m : ℕ} (h : JohnJonesBound X m) :
    FurutaKametaniBound X m := by
  rw [johnJonesBound_iff] at h
  rw [furutaKametaniBound_iff]
  exact (Nat.cast_le.mpr (furutaKametaniFormula_le_johnJonesFormula m)).trans h

/-- Projective pushforward along `realToComplexProjectiveQuatMap m`: if $\mathbb{RP}^{4m-1}$
satisfies `FurutaKametaniBound` at $m$, then $\mathbb{CP}^{2m-1}$ also satisfies
`FurutaKametaniBound` at $m$. -/
theorem furutaKametaniBound_cpQuat_of_realProjectiveOdd {m : ℕ}
    (h : FurutaKametaniBound (RealProjectiveOdd (2 * m)) m) :
    FurutaKametaniBound (ComplexProjectiveQuat m) m :=
  h.of_equivariantMap (realToComplexProjectiveQuatMap m)

/-- Under the unstable Furuta–Kametani bound at $m$, `NeverHitsConstantAtLevelA` holds over $\bot$
for every $k$ satisfying $k + 1 < \mathrm{furutaKametaniFormula}(m)$. -/
theorem neverHitsConstantAtLevelA_of_furutaKametaniBound {X : Type} [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] {m k : ℕ} (h : FurutaKametaniBound X m)
    (hk : k + 1 < furutaKametaniFormula m) :
    NeverHitsConstantAtLevelA (Multiplicative (ZMod 2)) (⊥ : Subgroup (Multiplicative (ZMod 2)))
      (Multiplicative (ZMod 2)) X k :=
  neverHitsConstantAtLevelA_of_lt_levelA
    ((Nat.cast_lt.mpr hk).trans_le ((furutaKametaniBound_iff X m).mp h))

/-- Under the stable Furuta–Kametani bound at $m$ on a space `X` with continuous
$\mathbb{Z}/2\mathbb{Z}$-translations, `ProjectiveNonConstancyAt` holds at $(m, k)$ for every
$k \in \mathbb{N}$. -/
theorem projectiveNonConstancyAt_of_furutaKametaniStableBound {X : Type} [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] [ContinuousConstSMul (Multiplicative (ZMod 2)) X]
    {m : ℕ} (h : FurutaKametaniStableBound X m) (k : ℕ) : ProjectiveNonConstancyAt X m k :=
  fun hk ↦ neverHitsConstantAtLevelA_of_lt_slevelA_discrete
    ((Nat.cast_lt.mpr hk).trans_le ((furutaKametaniStableBound_iff_le_slevelA X m).mp h))

end StolzFurutaKametaniBounds

/-! ### Projective-space, sphere, and disk witnesses -/

section ProjectiveSphereAndDiskWitnesses

/-- Unconditional positive witness on $\mathbb{RP}^1$ (`RealProjectiveOdd 1`): `StolzLevelBound`
holds at $k = 1$. -/
theorem stolzLevelBound_realProjectiveOdd_one : StolzLevelBound (RealProjectiveOdd 1) 1 :=
  stolzLevelBound_realProjectiveOdd_of_stolzLevelTheoremFor le_rfl stolzLevelTheoremFor_one

/-- Sharp negative witness on $\mathbb{RP}^1$ (`RealProjectiveOdd 1`): `StolzLevelBound` fails for
every $k \ge 2$. -/
theorem not_stolzLevelBound_realProjectiveOdd_one_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ StolzLevelBound (RealProjectiveOdd 1) k := by
  rw [stolzLevelBound_iff, levelA_zmod2_realProjectiveOdd_one]
  exact not_le_of_gt
    ((by exact_mod_cast (by decide : 2 < 3) : (2 : EReal) < ((3 : ℕ) : EReal)).trans_le
      (Nat.cast_le.mpr (three_le_stolzLevelFormula hk)))

/-- Negative witness on $\mathbb{RP}^1$ (`RealProjectiveOdd 1`): `FurutaKametaniBound` fails for
every $m \ge 1$. -/
theorem not_furutaKametaniBound_realProjectiveOdd_one {m : ℕ} (hm : 1 ≤ m) :
    ¬ FurutaKametaniBound (RealProjectiveOdd 1) m := fun h ↦
  not_stolzLevelBound_realProjectiveOdd_one_of_two_le (by omega : 2 ≤ 2 * m)
    (stolzLevelBound_two_mul_of_furutaKametaniBound h)

/-- Negative witness on $\mathbb{RP}^1$ (`RealProjectiveOdd 1`): `FurutaKametaniStableBound` fails
for every $m \ge 1$. -/
theorem not_furutaKametaniStableBound_realProjectiveOdd_one {m : ℕ} (hm : 1 ≤ m) :
    ¬ FurutaKametaniStableBound (RealProjectiveOdd 1) m := fun h ↦
  not_furutaKametaniBound_realProjectiveOdd_one hm
    (furutaKametaniBound_of_furutaKametaniStableBound h)

/-- Negative witness on $\mathbb{RP}^1$ (`RealProjectiveOdd 1`): `JohnJonesBound` fails for every
$m \ge 1$. -/
theorem not_johnJonesBound_realProjectiveOdd_one {m : ℕ} (hm : 1 ≤ m) :
    ¬ JohnJonesBound (RealProjectiveOdd 1) m := fun h ↦
  not_furutaKametaniBound_realProjectiveOdd_one hm (furutaKametaniBound_of_johnJonesBound h)

/-- Unconditional positive witness on $\mathbb{RP}^3$ (`RealProjectiveOdd 2`): `StolzLevelBound`
holds at $k = 2$. -/
theorem stolzLevelBound_realProjectiveOdd_two : StolzLevelBound (RealProjectiveOdd 2) 2 :=
  stolzLevelBound_realProjectiveOdd_of_stolzLevelTheoremFor (by decide) stolzLevelTheoremFor_two

/-- Unconditional positive witness on $\mathbb{RP}^3$ (`RealProjectiveOdd 2`): `JohnJonesBound`
holds at $m = 1$. -/
theorem johnJonesBound_realProjectiveOdd_two_one : JohnJonesBound (RealProjectiveOdd 2) 1 := by
  rw [johnJonesBound_iff, johnJonesFormula_one, levelA_zmod2_realProjectiveOdd_two]
  exact le_of_eq (by norm_cast)

/-- Unconditional positive witness on $\mathbb{RP}^3$ (`RealProjectiveOdd 2`): `FurutaKametaniBound`
holds at $m = 1$. -/
theorem furutaKametaniBound_realProjectiveOdd_two_one :
    FurutaKametaniBound (RealProjectiveOdd 2) 1 :=
  furutaKametaniBound_of_johnJonesBound johnJonesBound_realProjectiveOdd_two_one

private lemma not_furutaKametaniFormula_le_three {m : ℕ} (hm : 2 ≤ m) :
    ¬ (((furutaKametaniFormula m : ℕ) : EReal) ≤ 3) := by
  have h5 : 5 ≤ furutaKametaniFormula m := by
    have hlow := two_mul_add_one_le_furutaKametaniFormula m
    omega
  exact not_le_of_gt
    ((by exact_mod_cast (by decide : 3 < 5) : (3 : EReal) < ((5 : ℕ) : EReal)).trans_le
      (Nat.cast_le.mpr h5))

/-- Sharp negative witness on $\mathbb{RP}^3$ (`RealProjectiveOdd 2`): `FurutaKametaniBound` fails
for every $m \ge 2$. -/
theorem not_furutaKametaniBound_realProjectiveOdd_two_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    ¬ FurutaKametaniBound (RealProjectiveOdd 2) m := by
  rw [furutaKametaniBound_iff, levelA_zmod2_realProjectiveOdd_two]
  exact not_furutaKametaniFormula_le_three hm

/-- Unconditional positive witness on $\mathbb{CP}^1$ (`ComplexProjectiveQuat 1`):
`FurutaKametaniStableBound` holds at $m = 1$. -/
theorem furutaKametaniStableBound_complexProjectiveQuat_one :
    FurutaKametaniStableBound (ComplexProjectiveQuat 1) 1 := by
  rw [furutaKametaniStableBound_iff_le_slevelA, furutaKametaniFormula_one,
    slevelA_zmod2_complexProjectiveQuat_one]
  exact le_of_eq (by norm_cast)

/-- Unconditional positive witness on $\mathbb{CP}^1$ (`ComplexProjectiveQuat 1`):
`FurutaKametaniBound` holds at $m = 1$. -/
theorem furutaKametaniBound_complexProjectiveQuat_one :
    FurutaKametaniBound (ComplexProjectiveQuat 1) 1 :=
  furutaKametaniBound_of_furutaKametaniStableBound
    furutaKametaniStableBound_complexProjectiveQuat_one

/-- Unconditional positive witness on $\mathbb{CP}^1$ (`ComplexProjectiveQuat 1`): `JohnJonesBound`
holds at $m = 1$. -/
theorem johnJonesBound_complexProjectiveQuat_one :
    JohnJonesBound (ComplexProjectiveQuat 1) 1 := by
  rw [johnJonesBound_iff, johnJonesFormula_one, levelA_zmod2_complexProjectiveQuat_one]
  exact le_of_eq (by norm_cast)

/-- Unconditional positive witness on $\mathbb{CP}^1$ (`ComplexProjectiveQuat 1`): `StolzLevelBound`
holds at $k = 2$. -/
theorem stolzLevelBound_complexProjectiveQuat_one :
    StolzLevelBound (ComplexProjectiveQuat 1) 2 :=
  stolzLevelBound_two_mul_of_furutaKametaniBound furutaKametaniBound_complexProjectiveQuat_one

/-- Unconditional positive witness on $\mathbb{CP}^1$ (`ComplexProjectiveQuat 1`):
`ProjectiveNonConstancyAt` holds at $(1, k)$ for every $k \in \mathbb{N}$. -/
theorem projectiveNonConstancyAt_complexProjectiveQuat_one (k : ℕ) :
    ProjectiveNonConstancyAt (ComplexProjectiveQuat 1) 1 k :=
  projectiveNonConstancyAt_of_furutaKametaniStableBound
    furutaKametaniStableBound_complexProjectiveQuat_one k

/-- Active-domain non-vacuity witness on $\mathbb{CP}^1$ (`ComplexProjectiveQuat 1`) at the sharp
critical index $k = 2 < 3 = \mathrm{furutaKametaniFormula}(1)$: the equivariant homotopy set
$[\mathbb{CP}^1, *^2(\mathbb{Z}/2\mathbb{Z})]^{\mathbb{Z}/2}$ is nonempty via `hopfEquivariantMap`.
-/
theorem nonempty_homotopyClasses_complexProjectiveQuat_one_two :
    Nonempty (EquivariantHomotopyClasses (Multiplicative (ZMod 2)) (ComplexProjectiveQuat 1)
      (TopJoin.iteratedJoin 2 (Multiplicative (ZMod 2)))) :=
  ⟨EquivariantHomotopyClasses.mk ((sphereToIteratedJoin 2).comp hopfEquivariantMap)⟩

/-- Sharp negative witness on $\mathbb{CP}^1$ (`ComplexProjectiveQuat 1`): `FurutaKametaniBound`
fails for every $m \ge 2$. -/
theorem not_furutaKametaniBound_complexProjectiveQuat_one_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    ¬ FurutaKametaniBound (ComplexProjectiveQuat 1) m := by
  rw [furutaKametaniBound_iff, levelA_zmod2_complexProjectiveQuat_one]
  exact not_furutaKametaniFormula_le_three hm

/-- Sharp negative witness on $\mathbb{CP}^1$ (`ComplexProjectiveQuat 1`):
`FurutaKametaniStableBound` fails for every $m \ge 2$. -/
theorem not_furutaKametaniStableBound_cpQuat_one_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    ¬ FurutaKametaniStableBound (ComplexProjectiveQuat 1) m := fun h ↦
  not_furutaKametaniBound_complexProjectiveQuat_one_of_two_le hm
    (furutaKametaniBound_of_furutaKametaniStableBound h)

/-- Sharp negative witness on $\mathbb{CP}^1$ (`ComplexProjectiveQuat 1`): `JohnJonesBound` fails
for every $m \ge 2$. -/
theorem not_johnJonesBound_complexProjectiveQuat_one_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    ¬ JohnJonesBound (ComplexProjectiveQuat 1) m := fun h ↦
  not_furutaKametaniBound_complexProjectiveQuat_one_of_two_le hm
    (furutaKametaniBound_of_johnJonesBound h)

/-- Sharp negative witness on $\mathbb{CP}^1$ (`ComplexProjectiveQuat 1`) for
`ProjectiveNonConstancyAt` at $(m, k) = (2, 3)$ (where $3 < 6 = \mathrm{furutaKametaniFormula}(2)$).
-/
theorem not_projectiveNonConstancyAt_cpQuat_one_two_three :
    ¬ ProjectiveNonConstancyAt (ComplexProjectiveQuat 1) 2 3 := fun h ↦
  not_neverHitsConstantAtLevelA_cpQuat_one_three (h (by simp))

/-- Positive witness on every closed Euclidean antipodal disk `AntipodalDisk n`:
`FurutaKametaniStableBound` holds for all $m \in \mathbb{N}$. -/
theorem furutaKametaniStableBound_antipodalDisk (n m : ℕ) :
    FurutaKametaniStableBound (AntipodalDisk n) m := by
  rw [furutaKametaniStableBound_iff_le_slevelA, slevelA_zmod2_antipodalDisk]
  exact le_top

/-- Every closed Euclidean antipodal disk `AntipodalDisk n` satisfies `FurutaKametaniBound` for all
$m \in \mathbb{N}$. -/
theorem furutaKametaniBound_antipodalDisk (n m : ℕ) :
    FurutaKametaniBound (AntipodalDisk n) m :=
  furutaKametaniBound_of_furutaKametaniStableBound (furutaKametaniStableBound_antipodalDisk n m)

/-- Every closed Euclidean antipodal disk `AntipodalDisk n` satisfies `JohnJonesBound` for all
$m \in \mathbb{N}$. -/
theorem johnJonesBound_antipodalDisk (n m : ℕ) :
    JohnJonesBound (AntipodalDisk n) m := by
  rw [johnJonesBound_iff, levelA_zmod2_antipodalDisk]
  exact le_top

/-- Every closed Euclidean antipodal disk `AntipodalDisk n` satisfies `StolzLevelBound` for all
$k \in \mathbb{N}$. -/
theorem stolzLevelBound_antipodalDisk (n k : ℕ) :
    StolzLevelBound (AntipodalDisk n) k := by
  rw [stolzLevelBound_iff, levelA_zmod2_antipodalDisk]
  exact le_top

/-- Negative witness on the free $0$-sphere $S^0$ (`AntipodalSphere 1`): `StolzLevelBound` fails
for every $k \ge 1$. -/
theorem not_stolzLevelBound_antipodalSphere_one {k : ℕ} (hk : 1 ≤ k) :
    ¬ StolzLevelBound (AntipodalSphere 1) k := by
  rw [stolzLevelBound_iff, levelA_zmod2_antipodalSphere_one]
  exact not_le_of_gt
    ((by exact_mod_cast (by decide : 1 < 2) : (1 : EReal) < ((2 : ℕ) : EReal)).trans_le
      (Nat.cast_le.mpr (two_le_stolzLevelFormula hk)))

/-- Negative witness on the free $0$-sphere $S^0$ (`AntipodalSphere 1`): `FurutaKametaniBound`
fails for every $m \ge 1$. -/
theorem not_furutaKametaniBound_antipodalSphere_one {m : ℕ} (hm : 1 ≤ m) :
    ¬ FurutaKametaniBound (AntipodalSphere 1) m := fun h ↦
  not_stolzLevelBound_antipodalSphere_one (by omega : 1 ≤ 2 * m)
    (stolzLevelBound_two_mul_of_furutaKametaniBound h)

end ProjectiveSphereAndDiskWitnesses

end PaperLib.Topology.BorsukUlam
