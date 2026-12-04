/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import PaperLib.Geometry.Group.Acylindrical
public import PaperLib.Geometry.Metric.EquivariantGH.Ultralimit
public import PaperLib.GroupTheory.GeometricGroupTheory.CoarseBoundedness

import Mathlib.Tactic.FinCases

/-!
# Orbit-Bounded, Coarsely Proper, Cobounded, and $3$-Transitive Isometric Actions

This module develops coarse-action primitives for isometric group actions
$\rho : G \to^* \mathrm{Isom}(X)$ unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), bridging Rosendal's coarse boundedness
(`Group.IsCoarselyBounded`), loxodromic elements (`MulAction.IsLoxodromic`), and multiple
transitivity (`MulAction.IsMultiplyPretransitive`):

1. **Orbit-bounded subsets (`PaperLib.Group.IsOrbitBounded`)**: basepoint independence, closure
   under subsets, empty, singletons, finite sets, unions, inversion, and products, plus equivalence
   with `Group.IsCoarselyBounded` via continuous left-invariant orbit pseudometrics and the
   separation quotient.
2. **Comparison and global action properties**: orbit-bornologous
   (`PaperLib.Group.IsOrbitBornologous`), orbit-coarsely proper
   (`PaperLib.Group.IsOrbitCoarselyProper`), coarsely proper continuous
   (`PaperLib.Group.IsCoarselyProperAction`), and cobounded (`PaperLib.Group.IsCoboundedIsomRep`)
   isometric actions.
3. **$3$-transitive actions and coarse Cartan decompositions**: non-degenerate $3$-transitivity
   (`PaperLib.Group.IsThreeTransitive`, requiring $|Y| \ge 3$), bridge to
   `MulAction.IsMultiplyPretransitive`, reduction to $2$-transitivity and $1$-transitivity,
   transitive point-complement stabilizers, double-coset union
   $G = G_{\xi_1} G_{\xi_2} \cup G_{\xi_3} G_{\xi_2}$, and coarse Cartan decompositions
   (`PaperLib.Group.HasCoarseCartanDecomp`).
4. **Private non-vacuity and separation witnesses**: positive and negative sharpness checks across
   `Multiplicative ℤ` translations on `ℝ`, `Multiplicative ℤ × Multiplicative ℤ` on `ℝ × ℝ`,
   `Equiv.Perm (Fin 3)`, `PUnit` on `Fin 3`, and `Equiv.Perm (Fin 2)`.

## Main definitions

* `PaperLib.Group.IsOrbitBounded`: orbit-boundedness of a subset $B \subseteq G$ under an
  isometric representation $\rho : G \to^* \mathrm{Isom}(X)$.
* `PaperLib.Group.IsOrbitBornologous`, `PaperLib.Group.IsOrbitCoarselyProper`,
  `PaperLib.Group.IsCoarselyProperAction`: coarse comparison predicates between isometric
  representations and coarse properness relative to Rosendal's coarse boundedness.
* `PaperLib.Group.IsCoboundedIsomRep`: coboundedness of an isometric representation on a
  pseudometric space.
* `PaperLib.Group.IsThreeTransitive`: non-degenerate $3$-transitivity of a group action on a type
  with at least three distinct elements.
* `PaperLib.Group.HasCoarseCartanDecomp`: coarse Cartan decomposition $G = B \langle a \rangle B$
  for loxodromic elements.

## Main results

* `PaperLib.Group.isOrbitBounded_iff_exists_isBounded`,
  `PaperLib.Group.isOrbitBounded_iff_exists_dist_le`,
  `PaperLib.Group.isOrbitBounded_iff_exists_dist_base_le`: basepoint independence and distance
  characterizations of orbit-boundedness.
* `PaperLib.Group.IsOrbitBounded.{mono,empty,singleton,finite,union,inv,mul}`: hereditary and
  algebraic closure properties of orbit-bounded sets.
* `PaperLib.Group.isContLeftInvPseudoMetric_orbitDist`,
  `PaperLib.Group.isOrbitBounded_of_isCoarselyBounded`,
  `PaperLib.Group.isCoarselyBounded_iff_forall_isOrbitBounded`,
  `PaperLib.Group.isCoarselyBounded_iff_forall_isOrbitBounded_pseudoMetric`: Rosendal's
  characterization of coarse boundedness via continuous isometric representations on (pseudo)metric
  spaces.
* `PaperLib.Group.IsThreeTransitive.two_transitive`,
  `PaperLib.Group.IsThreeTransitive.isPretransitive`,
  `PaperLib.Group.isThreeTransitive_iff_nonempty_and_isMultiplyPretransitive`,
  `PaperLib.Group.IsThreeTransitive.stabilizer_transitive_compl`,
  `PaperLib.Group.IsThreeTransitive.eq_union_mul_stabilizers`,
  `PaperLib.Group.IsThreeTransitive.univ_eq_union_mul_stabilizers`: $2$- and $1$-transitivity,
  equivalence with `MulAction.IsMultiplyPretransitive` on $\ge 3$-element types, complement
  transitivity of point stabilizers, and double-coset union decomposition
  $G = G_{\xi_1} G_{\xi_2} \cup G_{\xi_3} G_{\xi_2}$.

## References

* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften 319, Springer-Verlag, Berlin, 1999,
  doi:10.1007/978-3-662-12494-9, ISBN 978-3-540-64324-1.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer-Verlag, New York, 1996, doi:10.1007/978-1-4612-0731-3.
* J. Roe, *Lectures on Coarse Geometry*, University Lecture Series 31, American Mathematical
  Society, Providence, RI, 2003, doi:10.1090/ulect/031.
* C. Rosendal, *Coarse Geometry of Topological Groups*, Cambridge Tracts in Mathematics 223,
  Cambridge University Press, Cambridge, 2022.

## Tags

coarse boundedness, isometric action, 3-transitive action, coarse Cartan decomposition
-/

public section

open Filter Set Topology
open scoped Pointwise

universe u

namespace PaperLib.Group

open _root_.Group (IsCoarselyBounded IsContLeftInvPseudoMetric)

/-! ### 1. Orbit-Bounded Subsets and Rosendal's Coarse Boundedness -/

section OrbitBounded

variable {G X : Type*} [Group G] [PseudoMetricSpace X]

/-- A subset $B \subseteq G$ is orbit-bounded for an isometric representation
$\rho : G \to^* \mathrm{Isom}(X)$ if every orbit $(g \mapsto \rho(g)x)'' B$ is bounded in $X$. -/
@[expose]
def IsOrbitBounded (ρ : G →* (X ≃ᵢ X)) (B : Set G) : Prop :=
  ∀ x : X, Bornology.IsBounded ((fun g ↦ ρ g x) '' B)

/-- On a nonempty pseudometric space, orbit-boundedness of $B \subseteq G$ is independent of the
basepoint $x \in X$. -/
theorem isOrbitBounded_iff_exists_isBounded [Nonempty X] {ρ : G →* (X ≃ᵢ X)} {B : Set G} :
    IsOrbitBounded ρ B ↔ ∃ x : X, Bornology.IsBounded ((fun g ↦ ρ g x) '' B) := by
  refine ⟨fun h ↦ ⟨Classical.arbitrary X, h _⟩, fun ⟨x₀, hx₀⟩ x ↦ ?_⟩
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hx₀
  refine (Metric.isBounded_iff_subset_closedBall x).mpr ⟨2 * dist x x₀ + r, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hr₀ : dist (ρ g x₀) x₀ ≤ r := hr ⟨g, hg, rfl⟩
  have h1 := dist_triangle4 (ρ g x) (ρ g x₀) x₀ x
  rw [(ρ g).dist_eq x x₀, dist_comm x₀ x] at h1
  rw [Metric.mem_closedBall]; linarith

/-- Orbit-boundedness in terms of uniform pairwise orbit diameters at every basepoint. -/
theorem isOrbitBounded_iff_exists_dist_le {ρ : G →* (X ≃ᵢ X)} {B : Set G} :
    IsOrbitBounded ρ B ↔ ∀ x : X, ∃ C : ℝ, ∀ g ∈ B, ∀ h ∈ B, dist (ρ g x) (ρ h x) ≤ C := by
  refine forall_congr' fun x ↦ ?_; rw [Metric.isBounded_iff]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun g hg h hh ↦ hC ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩; exact hC g hg h hh⟩⟩

/-- Orbit-boundedness in terms of uniform distance bounds from every basepoint. -/
theorem isOrbitBounded_iff_exists_dist_base_le {ρ : G →* (X ≃ᵢ X)} {B : Set G} :
    IsOrbitBounded ρ B ↔ ∀ x : X, ∃ C : ℝ, ∀ g ∈ B, dist (ρ g x) x ≤ C := by
  refine forall_congr' fun x ↦ ?_; rw [Metric.isBounded_iff_subset_closedBall x]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun g hg ↦ hC ⟨g, hg, rfl⟩⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨g, hg, rfl⟩; exact hC g hg⟩⟩

/-- Orbit-boundedness is hereditary under taking subsets. -/
theorem IsOrbitBounded.mono {ρ : G →* (X ≃ᵢ X)} {A B : Set G}
    (hB : IsOrbitBounded ρ B) (hAB : A ⊆ B) : IsOrbitBounded ρ A :=
  fun x ↦ (hB x).subset (image_mono hAB)

/-- The empty set is orbit-bounded for every isometric representation. -/
@[simp]
theorem IsOrbitBounded.empty (ρ : G →* (X ≃ᵢ X)) : IsOrbitBounded ρ ∅ := fun _ ↦ by simp

/-- Every singleton subset is orbit-bounded for every isometric representation. -/
@[simp]
theorem IsOrbitBounded.singleton (ρ : G →* (X ≃ᵢ X)) (g : G) : IsOrbitBounded ρ {g} :=
  fun _ ↦ by simp

/-- Every finite subset of $G$ is orbit-bounded. -/
theorem IsOrbitBounded.finite {ρ : G →* (X ≃ᵢ X)} {B : Set G} (hB : B.Finite) :
    IsOrbitBounded ρ B := fun _ ↦ (hB.image _).isBounded

/-- The union of two orbit-bounded subsets is orbit-bounded. -/
theorem IsOrbitBounded.union {ρ : G →* (X ≃ᵢ X)} {A B : Set G}
    (hA : IsOrbitBounded ρ A) (hB : IsOrbitBounded ρ B) : IsOrbitBounded ρ (A ∪ B) :=
  fun x ↦ by rw [image_union]; exact (hA x).union (hB x)

/-- Pointwise inversion preserves orbit-boundedness. -/
theorem IsOrbitBounded.inv {ρ : G →* (X ≃ᵢ X)} {B : Set G} (hB : IsOrbitBounded ρ B) :
    IsOrbitBounded ρ B⁻¹ := by
  rw [isOrbitBounded_iff_exists_dist_base_le] at hB ⊢; intro x; obtain ⟨C, hC⟩ := hB x
  refine ⟨C, fun g hg ↦ ?_⟩
  have hiso := (ρ g⁻¹).dist_eq (ρ g x) x
  rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at hiso
  rw [← hiso, dist_comm]; exact hC g⁻¹ (mem_inv.mp hg)

/-- The pointwise product of two orbit-bounded subsets is orbit-bounded. -/
theorem IsOrbitBounded.mul {ρ : G →* (X ≃ᵢ X)} {A B : Set G}
    (hA : IsOrbitBounded ρ A) (hB : IsOrbitBounded ρ B) : IsOrbitBounded ρ (A * B) := by
  rw [isOrbitBounded_iff_exists_dist_base_le] at hA hB ⊢; intro x
  obtain ⟨C₁, hC₁⟩ := hA x; obtain ⟨C₂, hC₂⟩ := hB x
  refine ⟨C₂ + C₁, fun z hz ↦ ?_⟩
  rcases Set.mem_mul.mp hz with ⟨a, ha, b, hb, rfl⟩
  rw [map_mul, IsometryEquiv.mul_apply]
  have htri := dist_triangle (ρ a (ρ b x)) (ρ a x) x
  rw [(ρ a).dist_eq (ρ b x) x] at htri; linarith [hC₂ b hb, hC₁ a ha]

end OrbitBounded

section RosendalBridge

private structure PseudoCarrier (G : Type u) where
  val : G

/-- For a continuous isometric representation $\rho : G \to^* \mathrm{Isom}(X)$ and any point
$x \in X$, the pullback orbit distance $(g, h) \mapsto d(\rho(g)x, \rho(h)x)$ is a continuous
left-invariant pseudometric on $G$. -/
theorem isContLeftInvPseudoMetric_orbitDist {G X : Type*} [Group G] [TopologicalSpace G]
    [PseudoMetricSpace X] {ρ : G →* (X ≃ᵢ X)} (hρ : Continuous ρ) (x : X) :
    IsContLeftInvPseudoMetric (fun g h : G ↦ dist (ρ g x) (ρ h x)) := by
  refine ⟨fun _ ↦ dist_self _, fun _ _ ↦ dist_comm _ _, fun _ _ _ ↦ dist_triangle _ _ _,
    fun k _ _ ↦ by simp only [map_mul, IsometryEquiv.mul_apply, (ρ k).dist_eq], fun ε hε ↦ ?_⟩
  have hpre : (fun y : G ↦ ρ y x) ⁻¹' Metric.ball x ε ∈ 𝓝 (1 : G) :=
    ((IsometryEquiv.continuous_iff.mp hρ) x).continuousAt.preimage_mem_nhds
      (by simpa using Metric.ball_mem_nhds x hε)
  exact Filter.mem_of_superset hpre fun _ hy ↦ by simpa [dist_comm] using Metric.mem_ball.mp hy

/-- Every coarsely bounded subset of $G$ is orbit-bounded under any continuous isometric
representation. -/
theorem isOrbitBounded_of_isCoarselyBounded {G X : Type*} [Group G] [TopologicalSpace G]
    [PseudoMetricSpace X] {ρ : G →* (X ≃ᵢ X)} (hρ : Continuous ρ) {B : Set G}
    (hB : IsCoarselyBounded B) : IsOrbitBounded ρ B := by
  rw [isOrbitBounded_iff_exists_dist_base_le]; intro x
  obtain ⟨M, hM⟩ := hB _ (isContLeftInvPseudoMetric_orbitDist hρ x)
  exact ⟨M, fun g hg ↦ by simpa [dist_comm] using hM g hg⟩

/-- **Rosendal characterization via metric actions**: a subset $B \subseteq G$ of a topological
group is coarsely bounded if and only if it is orbit-bounded for every continuous isometric
representation of $G$ on a metric space in the same universe. -/
theorem isCoarselyBounded_iff_forall_isOrbitBounded {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {B : Set G} :
    IsCoarselyBounded B ↔
      ∀ (X : Type u) [MetricSpace X] (ρ : G →* (X ≃ᵢ X)), Continuous ρ → IsOrbitBounded ρ B := by
  refine ⟨fun hB X _ ρ hρ ↦ isOrbitBounded_of_isCoarselyBounded hρ hB, fun h d hd ↦ ?_⟩
  -- Step 1: Equip a private wrapper `PseudoCarrier G` with the pullback pseudometric `d`.
  let instPM : PseudoMetricSpace (PseudoCarrier G) :=
    { dist := fun x y ↦ d x.val y.val, dist_self := fun x ↦ hd.self_eq_zero x.val,
      dist_comm := fun x y ↦ hd.comm x.val y.val,
      dist_triangle := fun x y z ↦ hd.triangle x.val y.val z.val,
      edist := fun x y ↦ ENNReal.ofReal (d x.val y.val), edist_dist := fun _ _ ↦ rfl,
      toUniformSpace := UniformSpace.ofDist (fun x y ↦ d x.val y.val)
        (fun x ↦ hd.self_eq_zero x.val) (fun x y ↦ hd.comm x.val y.val)
        (fun x y z ↦ hd.triangle x.val y.val z.val), uniformity_dist := rfl,
      toBornology := Bornology.ofDist (fun x y ↦ d x.val y.val)
        (fun x y ↦ hd.comm x.val y.val) (fun x y z ↦ hd.triangle x.val y.val z.val),
      cobounded_sets := rfl }
  -- Step 2: Form the left-regular isometric representation on the separation quotient.
  let X : Type u := SeparationQuotient (PseudoCarrier G)
  have hmap : ∀ (g : G) (x y : PseudoCarrier G), Inseparable x y →
      SeparationQuotient.mk (⟨g * x.val⟩ : PseudoCarrier G) =
        SeparationQuotient.mk (⟨g * y.val⟩ : PseudoCarrier G) := fun g x y hxy ↦ by
    rw [Metric.inseparable_iff] at hxy; rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff]
    change d (g * x.val) (g * y.val) = 0; rw [hd.mul_left]; exact hxy
  let act : G → X → X := fun g ↦ SeparationQuotient.lift
    (fun x : PseudoCarrier G ↦ SeparationQuotient.mk (⟨g * x.val⟩ : PseudoCarrier G)) (hmap g)
  have hact : ∀ g x : G, act g (SeparationQuotient.mk (⟨x⟩ : PseudoCarrier G)) =
      SeparationQuotient.mk (⟨g * x⟩ : PseudoCarrier G) :=
    fun g x ↦ SeparationQuotient.lift_mk (hmap g) ⟨x⟩
  let ρ : G →* (X ≃ᵢ X) :=
    { toFun := fun g ↦
        { toFun := act g, invFun := act g⁻¹,
          left_inv := SeparationQuotient.surjective_mk.forall.2 fun ⟨x⟩ ↦ by
            simp only [hact, inv_mul_cancel_left]
          right_inv := SeparationQuotient.surjective_mk.forall.2 fun ⟨x⟩ ↦ by
            simp only [hact, mul_inv_cancel_left]
          isometry_toFun := Isometry.of_dist_eq <|
            SeparationQuotient.surjective_mk.forall₂.2 fun ⟨x⟩ ⟨y⟩ ↦ by
              simp only [hact]; exact hd.mul_left g x y }
      map_one' := by ext q; obtain ⟨⟨x⟩, rfl⟩ := SeparationQuotient.surjective_mk q; simp [hact]
      map_mul' := fun g h ↦ by
        ext q; obtain ⟨⟨x⟩, rfl⟩ := SeparationQuotient.surjective_mk q; simp [hact, mul_assoc] }
  -- Step 3: Verify continuity of `ρ` via conjugation neighborhoods and extract the bound on `B`.
  have hρ_cont : Continuous ρ := by
    rw [IsometryEquiv.continuous_iff]
    refine SeparationQuotient.surjective_mk.forall.2 fun ⟨y⟩ ↦
      continuous_iff_continuousAt.2 fun g₀ ↦ Metric.continuousAt_iff'.2 fun ε hε ↦ ?_
    have hconj : Continuous fun g : G ↦ y⁻¹ * (g₀⁻¹ * g) * y :=
      (continuous_const.mul (continuous_const.mul continuous_id)).mul continuous_const
    have hnhds : (fun g : G ↦ y⁻¹ * (g₀⁻¹ * g) * y) ⁻¹' {z : G | d 1 z < ε} ∈ 𝓝 g₀ :=
      hconj.continuousAt.preimage_mem_nhds (by simpa using hd.ball_mem_nhds hε)
    refine Filter.mem_of_superset hnhds fun g hg ↦ ?_
    change dist (SeparationQuotient.mk (⟨g * y⟩ : PseudoCarrier G))
      (SeparationQuotient.mk (⟨g₀ * y⟩ : PseudoCarrier G)) < ε
    rw [SeparationQuotient.dist_mk]; change d (g * y) (g₀ * y) < ε
    have h1 : d (g * y) (g₀ * y) = d (g₀⁻¹ * (g * y)) y := by
      simpa [mul_assoc] using hd.mul_left g₀ (g₀⁻¹ * (g * y)) y
    have h2 : d (g₀⁻¹ * (g * y)) y = d (y⁻¹ * (g₀⁻¹ * g) * y) 1 := by
      simpa [mul_assoc] using hd.mul_left y (y⁻¹ * (g₀⁻¹ * g) * y) 1
    rw [h1, h2, hd.comm]; exact hg
  have hB_orb := h X ρ hρ_cont
  rw [isOrbitBounded_iff_exists_dist_base_le] at hB_orb
  obtain ⟨C, hC⟩ := hB_orb (SeparationQuotient.mk (⟨1⟩ : PseudoCarrier G))
  refine ⟨C, fun g hg ↦ ?_⟩
  have hgC := hC g hg
  change dist (SeparationQuotient.mk (⟨g * 1⟩ : PseudoCarrier G))
    (SeparationQuotient.mk (⟨1⟩ : PseudoCarrier G)) ≤ C at hgC
  rw [mul_one, SeparationQuotient.dist_mk] at hgC; change d g 1 ≤ C at hgC; rwa [hd.comm]

/-- **Rosendal characterization via pseudometric actions**: a subset $B \subseteq G$ of a
topological group is coarsely bounded if and only if it is orbit-bounded for every continuous
isometric representation of $G$ on a pseudometric space in the same universe. -/
theorem isCoarselyBounded_iff_forall_isOrbitBounded_pseudoMetric {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {B : Set G} :
    IsCoarselyBounded B ↔
      ∀ (X : Type u) [PseudoMetricSpace X] (ρ : G →* (X ≃ᵢ X)),
        Continuous ρ → IsOrbitBounded ρ B :=
  ⟨fun hB _ _ _ hρ ↦ isOrbitBounded_of_isCoarselyBounded hρ hB,
    fun h ↦ isCoarselyBounded_iff_forall_isOrbitBounded.mpr fun X _ ρ hρ ↦ h X ρ hρ⟩

end RosendalBridge

/-! ### 2. Bornologous, Coarsely Proper, and Cobounded Isometric Actions -/

section ActionComparisons

variable {G X Y Z : Type*} [Group G] [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [PseudoMetricSpace Z]

/-- An isometric representation $\sigma$ is orbit-bornologous with respect to $\rho$ if every
$\rho$-orbit-bounded subset of $G$ is $\sigma$-orbit-bounded. -/
@[expose]
def IsOrbitBornologous (ρ : G →* (X ≃ᵢ X)) (σ : G →* (Y ≃ᵢ Y)) : Prop :=
  ∀ B : Set G, IsOrbitBounded ρ B → IsOrbitBounded σ B

/-- Reflexivity of `PaperLib.Group.IsOrbitBornologous`. -/
theorem IsOrbitBornologous.refl (ρ : G →* (X ≃ᵢ X)) : IsOrbitBornologous ρ ρ := fun _ h ↦ h

/-- Transitivity of `PaperLib.Group.IsOrbitBornologous`. -/
theorem IsOrbitBornologous.trans {ρ : G →* (X ≃ᵢ X)} {σ : G →* (Y ≃ᵢ Y)}
    {τ : G →* (Z ≃ᵢ Z)} (h₁ : IsOrbitBornologous ρ σ) (h₂ : IsOrbitBornologous σ τ) :
    IsOrbitBornologous ρ τ := fun B hB ↦ h₂ B (h₁ B hB)

/-- If two representations both have the exact same bounded sets as Rosendal's coarse boundedness,
then either is orbit-bornologous with respect to the other. -/
theorem IsOrbitBornologous.of_coarselyBounded_eq [TopologicalSpace G]
    {ρ : G →* (X ≃ᵢ X)} {σ : G →* (Y ≃ᵢ Y)}
    (hρ : ∀ B : Set G, IsCoarselyBounded B ↔ IsOrbitBounded ρ B)
    (hσ : ∀ B : Set G, IsCoarselyBounded B ↔ IsOrbitBounded σ B) :
    IsOrbitBornologous ρ σ := fun B hB ↦ (hσ B).mp ((hρ B).mpr hB)

/-- An isometric representation $\sigma$ is orbit-coarsely proper with respect to $\rho$ if every
$\sigma$-orbit-bounded subset of $G$ is $\rho$-orbit-bounded. -/
@[expose]
def IsOrbitCoarselyProper (ρ : G →* (X ≃ᵢ X)) (σ : G →* (Y ≃ᵢ Y)) : Prop :=
  ∀ B : Set G, IsOrbitBounded σ B → IsOrbitBounded ρ B

/-- Symmetry duality between `PaperLib.Group.IsOrbitCoarselyProper` and
`PaperLib.Group.IsOrbitBornologous`. -/
theorem isOrbitCoarselyProper_iff_isOrbitBornologous_symm
    {ρ : G →* (X ≃ᵢ X)} {σ : G →* (Y ≃ᵢ Y)} :
    IsOrbitCoarselyProper ρ σ ↔ IsOrbitBornologous σ ρ := Iff.rfl

/-- Reflexivity of `PaperLib.Group.IsOrbitCoarselyProper`. -/
theorem IsOrbitCoarselyProper.refl (ρ : G →* (X ≃ᵢ X)) : IsOrbitCoarselyProper ρ ρ := fun _ h ↦ h

/-- Transitivity of `PaperLib.Group.IsOrbitCoarselyProper`. -/
theorem IsOrbitCoarselyProper.trans {ρ : G →* (X ≃ᵢ X)} {σ : G →* (Y ≃ᵢ Y)}
    {τ : G →* (Z ≃ᵢ Z)} (h₁ : IsOrbitCoarselyProper ρ σ) (h₂ : IsOrbitCoarselyProper σ τ) :
    IsOrbitCoarselyProper ρ τ := fun B hB ↦ h₁ B (h₂ B hB)

/-- A representation $\rho : G \to^* \mathrm{Isom}(X)$ of a topological group is coarsely proper
if every $\rho$-orbit-bounded subset of $G$ is coarsely bounded in the sense of Rosendal. -/
@[expose]
def IsCoarselyProperAction [TopologicalSpace G] (ρ : G →* (X ≃ᵢ X)) : Prop :=
  ∀ B : Set G, IsOrbitBounded ρ B → IsCoarselyBounded B

/-- A continuous coarsely proper isometric representation characterizes Rosendal's coarsely bounded
subsets of $G$ as precisely its orbit-bounded subsets. -/
theorem IsCoarselyProperAction.isCoarselyBounded_iff_isOrbitBounded [TopologicalSpace G]
    {ρ : G →* (X ≃ᵢ X)} (hproper : IsCoarselyProperAction ρ) (hcont : Continuous ρ) (B : Set G) :
    IsCoarselyBounded B ↔ IsOrbitBounded ρ B :=
  ⟨isOrbitBounded_of_isCoarselyBounded hcont, hproper B⟩

/-- If $\rho$ is coarsely proper and $\sigma$ is continuous, then $\sigma$ is orbit-bornologous
with respect to $\rho$. -/
theorem IsOrbitBornologous.of_isCoarselyProperAction_of_continuous [TopologicalSpace G]
    {ρ : G →* (X ≃ᵢ X)} {σ : G →* (Y ≃ᵢ Y)}
    (hρ : IsCoarselyProperAction ρ) (hσ : Continuous σ) :
    IsOrbitBornologous ρ σ := fun B hB ↦ isOrbitBounded_of_isCoarselyBounded hσ (hρ B hB)

/-- An isometric representation $\rho : G \to^* \mathrm{Isom}(X)$ is cobounded if there exist a
basepoint $o \in X$ and $M \ge 0$ such that every $x \in X$ lies within distance $M$ of the
orbit $\rho(G)o$. -/
@[expose]
def IsCoboundedIsomRep (ρ : G →* (X ≃ᵢ X)) : Prop :=
  ∃ (o : X) (M : ℝ), 0 ≤ M ∧ ∀ x : X, ∃ g : G, dist x (ρ g o) ≤ M

/-- Every transitive isometric representation on a nonempty space is cobounded. -/
theorem IsCoboundedIsomRep.of_transitive [Nonempty X] {ρ : G →* (X ≃ᵢ X)}
    (htrans : ∀ x y : X, ∃ g : G, ρ g x = y) : IsCoboundedIsomRep ρ := by
  obtain ⟨o⟩ := ‹Nonempty X›
  exact ⟨o, 0, le_rfl, fun x ↦ let ⟨g, hg⟩ := htrans o x; ⟨g, by rw [hg, dist_self]⟩⟩

/-- Coboundedness of an isometric representation is independent of the choice of basepoint. -/
theorem IsCoboundedIsomRep.forall_basepoint {ρ : G →* (X ≃ᵢ X)}
    (hcob : IsCoboundedIsomRep ρ) (o' : X) :
    ∃ M' : ℝ, 0 ≤ M' ∧ ∀ x : X, ∃ g : G, dist x (ρ g o') ≤ M' := by
  obtain ⟨o, M, hM, hcov⟩ := hcob
  refine ⟨M + dist o o', add_nonneg hM dist_nonneg, fun x ↦ ?_⟩
  obtain ⟨g, hg⟩ := hcov x
  have htri := dist_triangle x (ρ g o) (ρ g o'); rw [(ρ g).dist_eq o o'] at htri
  exact ⟨g, by linarith⟩

end ActionComparisons

/-! ### 3. 3-Transitive Actions and Coarse Cartan Decompositions -/

section ThreeTransitive

/-- A group action of $G$ on $Y$ is $3$-transitive if $Y$ has at least three distinct elements and
any triple of pairwise distinct points in $Y$ can be mapped to any other triple of pairwise distinct
points in $Y$ by some $g \in G$. -/
@[expose]
def IsThreeTransitive (G : Type*) [Group G] (Y : Type*) [MulAction G Y] : Prop :=
  (∃ a b c : Y, a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
    ∀ x₁ x₂ x₃ y₁ y₂ y₃ : Y, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ → ∃ g : G, g • x₁ = y₁ ∧ g • x₂ = y₂ ∧ g • x₃ = y₃

private lemma exists_ne_pair {Y : Type*} (hcard : ∃ a b c : Y, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (u v : Y) : ∃ w : Y, u ≠ w ∧ v ≠ w := by
  rcases hcard with ⟨a, b, c, hab, hac, hbc⟩
  by_cases ha : u ≠ a ∧ v ≠ a
  · exact ⟨a, ha⟩
  · by_cases hb : u ≠ b ∧ v ≠ b
    · exact ⟨b, hb⟩
    · refine ⟨c, ?_⟩
      rw [not_and_or, not_ne_iff, not_ne_iff] at ha hb
      rcases ha with hua | hva <;> rcases hb with hub | hvb
      · exact absurd (hua.symm.trans hub) hab
      · exact ⟨fun huc ↦ hac (hua.symm.trans huc), fun hvc ↦ hbc (hvb.symm.trans hvc)⟩
      · exact ⟨fun huc ↦ hbc (hub.symm.trans huc), fun hvc ↦ hac (hva.symm.trans hvc)⟩
      · exact absurd (hva.symm.trans hvb) hab

private def mkFinThreeEmb {Y : Type*} {x₁ x₂ x₃ : Y}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃) : Fin 3 ↪ Y where
  toFun i := match i with | 0 => x₁ | 1 => x₂ | 2 => x₃
  inj' i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]

/-- A $3$-transitive action witnesses that the target type contains at least three distinct
elements. -/
theorem IsThreeTransitive.exists_distinct_triple {G Y : Type*} [Group G] [MulAction G Y]
    (h3 : IsThreeTransitive G Y) : ∃ a b c : Y, a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  h3.1

/-- Every $3$-transitive action is $2$-transitive. -/
theorem IsThreeTransitive.two_transitive {G Y : Type*} [Group G] [MulAction G Y]
    (h3 : IsThreeTransitive G Y) :
    ∀ x₁ x₂ y₁ y₂ : Y, x₁ ≠ x₂ → y₁ ≠ y₂ → ∃ g : G, g • x₁ = y₁ ∧ g • x₂ = y₂ := by
  intro x₁ x₂ y₁ y₂ hx hy
  obtain ⟨x₃, hx13, hx23⟩ := exists_ne_pair h3.1 x₁ x₂
  obtain ⟨y₃, hy13, hy23⟩ := exists_ne_pair h3.1 y₁ y₂
  obtain ⟨g, hg1, hg2, _⟩ := h3.2 x₁ x₂ x₃ y₁ y₂ y₃ hx hx13 hx23 hy hy13 hy23
  exact ⟨g, hg1, hg2⟩

/-- Every $3$-transitive action is pretransitive (`MulAction.IsPretransitive`). -/
theorem IsThreeTransitive.isPretransitive {G Y : Type*} [Group G] [MulAction G Y]
    (h3 : IsThreeTransitive G Y) : MulAction.IsPretransitive G Y := by
  refine ⟨fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact ⟨1, one_smul G x⟩
  · obtain ⟨g, hg, _⟩ := h3.two_transitive x y y x hxy (Ne.symm hxy)
    exact ⟨g, hg⟩

/-- Every $3$-transitive action is $2$-pretransitive in the sense of
`MulAction.IsMultiplyPretransitive`. -/
theorem IsThreeTransitive.isMultiplyPretransitive_two {G Y : Type*} [Group G] [MulAction G Y]
    (h3 : IsThreeTransitive G Y) : MulAction.IsMultiplyPretransitive G Y 2 :=
  MulAction.is_two_pretransitive_iff.mpr fun {_ _ _ _} h₁ h₂ ↦ h3.two_transitive _ _ _ _ h₁ h₂

/-- Non-degenerate $3$-transitivity is equivalent to having at least three distinct points
(`Nonempty (Fin 3 ↪ Y)`) together with `MulAction.IsMultiplyPretransitive G Y 3`. -/
theorem isThreeTransitive_iff_nonempty_and_isMultiplyPretransitive {G Y : Type*} [Group G]
    [MulAction G Y] :
    IsThreeTransitive G Y ↔ Nonempty (Fin 3 ↪ Y) ∧ MulAction.IsMultiplyPretransitive G Y 3 := by
  constructor
  · intro h3
    obtain ⟨a, b, c, hab, hac, hbc⟩ := h3.1
    refine ⟨⟨mkFinThreeEmb hab hac hbc⟩, ⟨fun f₁ f₂ ↦ ?_⟩⟩
    obtain ⟨g, hg0, hg1, hg2⟩ := h3.2 (f₁ 0) (f₁ 1) (f₁ 2) (f₂ 0) (f₂ 1) (f₂ 2)
      (f₁.injective.ne (by decide)) (f₁.injective.ne (by decide)) (f₁.injective.ne (by decide))
      (f₂.injective.ne (by decide)) (f₂.injective.ne (by decide)) (f₂.injective.ne (by decide))
    refine ⟨g, ?_⟩
    ext i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  · rintro ⟨⟨f⟩, h3⟩
    refine ⟨⟨f 0, f 1, f 2, f.injective.ne (by decide), f.injective.ne (by decide),
      f.injective.ne (by decide)⟩, fun x₁ x₂ x₃ y₁ y₂ y₃ hx₁₂ hx₁₃ hx₂₃ hy₁₂ hy₁₃ hy₂₃ ↦ ?_⟩
    obtain ⟨g, hg⟩ := h3.exists_smul_eq (mkFinThreeEmb hx₁₂ hx₁₃ hx₂₃)
      (mkFinThreeEmb hy₁₂ hy₁₃ hy₂₃)
    refine ⟨g, ?_, ?_, ?_⟩
    · have h0 := DFunLike.congr_fun hg 0; rwa [smul_apply] at h0
    · have h1 := DFunLike.congr_fun hg 1; rwa [smul_apply] at h1
    · have h2 := DFunLike.congr_fun hg 2; rwa [smul_apply] at h2

/-- Every $3$-transitive action is $3$-pretransitive (`MulAction.IsMultiplyPretransitive`). -/
theorem IsThreeTransitive.isMultiplyPretransitive_three {G Y : Type*} [Group G] [MulAction G Y]
    (h3 : IsThreeTransitive G Y) : MulAction.IsMultiplyPretransitive G Y 3 :=
  (isThreeTransitive_iff_nonempty_and_isMultiplyPretransitive.mp h3).2

/-- For a $3$-transitive action of $G$ on $Y$, the point stabilizer $G_\xi$ acts transitively
on $\{ \eta \in Y \mid \eta \neq \xi \}$. -/
theorem IsThreeTransitive.stabilizer_transitive_compl {G Y : Type*} [Group G] [MulAction G Y]
    (h3 : IsThreeTransitive G Y) (ξ : Y) :
    ∀ η₁ η₂ : {η : Y | η ≠ ξ}, ∃ g ∈ MulAction.stabilizer G ξ, g • η₁.1 = η₂.1 := by
  rintro ⟨η₁, hη₁⟩ ⟨η₂, hη₂⟩
  by_cases h12 : η₁ = η₂
  · subst h12; exact ⟨1, (MulAction.stabilizer G ξ).one_mem, one_smul G η₁⟩
  · obtain ⟨g, hgξ, hg12, _⟩ :=
      h3.2 ξ η₁ η₂ ξ η₂ η₁ hη₁.symm hη₂.symm h12 hη₂.symm hη₁.symm (Ne.symm h12)
    exact ⟨g, hgξ, hg12⟩

/-- For any $3$-transitive action and any three distinct points $\xi_1, \xi_2, \xi_3 \in Y$,
every $g \in G$ decomposes as $g = h_1 h_2$ with $h_2 \in G_{\xi_2}$ and
$h_1 \in G_{\xi_1} \cup G_{\xi_3}$. -/
theorem IsThreeTransitive.eq_union_mul_stabilizers {G Y : Type*} [Group G] [MulAction G Y]
    (h3 : IsThreeTransitive G Y) {ξ₁ ξ₂ ξ₃ : Y}
    (h₁₂ : ξ₁ ≠ ξ₂) (h₁₃ : ξ₁ ≠ ξ₃) (h₂₃ : ξ₂ ≠ ξ₃) (g : G) :
    ∃ h₁ h₂ : G, (h₁ ∈ MulAction.stabilizer G ξ₁ ∨ h₁ ∈ MulAction.stabilizer G ξ₃) ∧
      h₂ ∈ MulAction.stabilizer G ξ₂ ∧ g = h₁ * h₂ := by
  by_cases hξ : g • ξ₂ = ξ₁
  · obtain ⟨h₁, hh₁, hh₁_eq⟩ :=
      h3.stabilizer_transitive_compl ξ₃ ⟨ξ₂, h₂₃⟩ ⟨g • ξ₂, hξ ▸ h₁₃⟩
    dsimp only at hh₁_eq
    refine ⟨h₁, h₁⁻¹ * g, Or.inr hh₁, ?_, (mul_inv_cancel_left h₁ g).symm⟩
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← hh₁_eq, inv_smul_smul]
  · obtain ⟨h₁, hh₁, hh₁_eq⟩ :=
      h3.stabilizer_transitive_compl ξ₁ ⟨ξ₂, h₁₂.symm⟩ ⟨g • ξ₂, hξ⟩
    dsimp only at hh₁_eq
    refine ⟨h₁, h₁⁻¹ * g, Or.inl hh₁, ?_, (mul_inv_cancel_left h₁ g).symm⟩
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← hh₁_eq, inv_smul_smul]

/-- Set-level double-coset union identity $G = G_{\xi_1} G_{\xi_2} \cup G_{\xi_3} G_{\xi_2}$
for any three distinct points $\xi_1, \xi_2, \xi_3 \in Y$ under a $3$-transitive action. -/
theorem IsThreeTransitive.univ_eq_union_mul_stabilizers {G Y : Type*} [Group G] [MulAction G Y]
    (h3 : IsThreeTransitive G Y) {ξ₁ ξ₂ ξ₃ : Y}
    (h₁₂ : ξ₁ ≠ ξ₂) (h₁₃ : ξ₁ ≠ ξ₃) (h₂₃ : ξ₂ ≠ ξ₃) :
    (Set.univ : Set G) =
      (MulAction.stabilizer G ξ₁ : Set G) * (MulAction.stabilizer G ξ₂ : Set G) ∪
        (MulAction.stabilizer G ξ₃ : Set G) * (MulAction.stabilizer G ξ₂ : Set G) := by
  ext g; simp only [mem_univ, true_iff, mem_union, Set.mem_mul]
  obtain ⟨h₁, h₂, h₁mem | h₁mem, h₂mem, rfl⟩ := h3.eq_union_mul_stabilizers h₁₂ h₁₃ h₂₃ g
  · exact Or.inl ⟨h₁, h₁mem, h₂, h₂mem, rfl⟩
  · exact Or.inr ⟨h₁, h₁mem, h₂, h₂mem, rfl⟩

end ThreeTransitive

section CoarseCartan

/-- An isometric representation $\rho : G \to^* \mathrm{Isom}(X)$ on a pseudometric space admits
a coarse Cartan decomposition if for every element $a \in G$ acting loxodromically via $\rho(a)$,
there is a $\rho$-orbit-bounded subset $B \subseteq G$ with $G = B \langle a \rangle B$. -/
@[expose]
def HasCoarseCartanDecomp {G X : Type*} [Group G] [PseudoMetricSpace X]
    (ρ : G →* (X ≃ᵢ X)) : Prop :=
  ∀ a : G, MulAction.IsLoxodromic X (ρ a) →
    ∃ B : Set G, IsOrbitBounded ρ B ∧
      ∀ g : G, ∃ b₁ ∈ B, ∃ k : ℤ, ∃ b₂ ∈ B, g = b₁ * a ^ k * b₂

end CoarseCartan

/-! ### 4. Private Non-Vacuity and Separation Witnesses -/

section Witnesses

private def intTranslationHom : Multiplicative ℤ →* (ℝ ≃ᵢ ℝ) where
  toFun g :=
    { toFun := fun x ↦ ((Multiplicative.toAdd g : ℤ) : ℝ) + x,
      invFun := fun x ↦ -((Multiplicative.toAdd g : ℤ) : ℝ) + x,
      left_inv := fun _ ↦ by ring, right_inv := fun _ ↦ by ring,
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ by simp [Real.dist_eq] }
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp [toAdd_mul, add_assoc]

private lemma intTranslationHom_apply (g : Multiplicative ℤ) (x : ℝ) :
    intTranslationHom g x = ((Multiplicative.toAdd g : ℤ) : ℝ) + x := rfl

private theorem isOrbitBounded_finite_intTranslationHom {B : Set (Multiplicative ℤ)}
    (hB : B.Finite) : IsOrbitBounded intTranslationHom B :=
  IsOrbitBounded.finite hB

private theorem not_isOrbitBounded_univ_intTranslationHom :
    ¬ IsOrbitBounded intTranslationHom Set.univ := by
  rw [isOrbitBounded_iff_exists_dist_base_le]; intro h; obtain ⟨C, hC⟩ := h 0
  let n : ℤ := max 0 (⌊C⌋ + 1)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left 0 (⌊C⌋ + 1)
  have hnC : C < (n : ℝ) :=
    (by push_cast; exact Int.lt_floor_add_one C : C < ((⌊C⌋ + 1 : ℤ) : ℝ)).trans_le
      (Int.cast_le.mpr (le_max_right 0 (⌊C⌋ + 1)))
  have hle := hC (Multiplicative.ofAdd n) (mem_univ _)
  rw [intTranslationHom_apply, toAdd_ofAdd, add_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg hn0] at hle
  linarith

private theorem isCoboundedIsomRep_intTranslationHom : IsCoboundedIsomRep intTranslationHom := by
  refine ⟨0, 1, zero_le_one, fun x ↦ ⟨Multiplicative.ofAdd ⌊x⌋, ?_⟩⟩
  rw [intTranslationHom_apply, toAdd_ofAdd, add_zero, Real.dist_eq]
  have h1 := Int.fract_nonneg x; have h2 := Int.fract_lt_one x
  rw [Int.fract] at h1 h2; rw [abs_of_nonneg h1]; linarith

private theorem not_isCoboundedIsomRep_trivial_real :
    ¬ IsCoboundedIsomRep (1 : Multiplicative ℤ →* (ℝ ≃ᵢ ℝ)) := by
  rintro ⟨o, M, hM, hcov⟩; obtain ⟨_, hg⟩ := hcov (o + M + 1)
  simp only [MonoidHom.one_apply, IsometryEquiv.coe_one, id_eq, Real.dist_eq] at hg
  rw [show o + M + 1 - o = M + 1 by ring, abs_of_nonneg (by linarith)] at hg; linarith

private theorem isOrbitCoarselyProper_intTranslationHom_self :
    IsOrbitCoarselyProper intTranslationHom intTranslationHom :=
  IsOrbitCoarselyProper.refl intTranslationHom

private theorem not_isOrbitBornologous_trivial_intTranslationHom :
    ¬ IsOrbitBornologous (1 : Multiplicative ℤ →* (ℝ ≃ᵢ ℝ)) intTranslationHom := by
  intro hborn; apply not_isOrbitBounded_univ_intTranslationHom; refine hborn Set.univ ?_
  rw [isOrbitBounded_iff_exists_dist_base_le]; exact fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩

private theorem not_isOrbitCoarselyProper_intTranslationHom_trivial :
    ¬ IsOrbitCoarselyProper intTranslationHom (1 : Multiplicative ℤ →* (ℝ ≃ᵢ ℝ)) :=
  not_isOrbitBornologous_trivial_intTranslationHom

private lemma fin_three_cover {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (z : Fin 3) : z = a ∨ z = b ∨ z = c := by
  have hcard : ({a, b, c} : Finset (Fin 3)).card = Fintype.card (Fin 3) := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton,
      Fintype.card_fin]
    · simp [hbc]
    · simp [hab, hac]
  have hmem : z ∈ ({a, b, c} : Finset (Fin 3)) := by
    rw [Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ z
  simpa [Finset.mem_insert, Finset.mem_singleton] using hmem

private theorem isThreeTransitive_perm_fin_three :
    IsThreeTransitive (Equiv.Perm (Fin 3)) (Fin 3) := by
  refine ⟨⟨0, 1, 2, by decide, by decide, by decide⟩, ?_⟩
  intro x₁ x₂ x₃ y₁ y₂ y₃ hx12 hx13 hx23 hy12 hy13 hy23
  let f : Fin 3 → Fin 3 := fun z ↦ if z = x₁ then y₁ else if z = x₂ then y₂ else y₃
  let fInv : Fin 3 → Fin 3 := fun w ↦ if w = y₁ then x₁ else if w = y₂ then x₂ else x₃
  have hleft : Function.LeftInverse fInv f := fun z ↦ by
    rcases fin_three_cover hx12 hx13 hx23 z with rfl | rfl | rfl
    · simp [f, fInv]
    · simp [f, fInv, hx12.symm, hy12.symm]
    · simp [f, fInv, hx13.symm, hx23.symm, hy13.symm, hy23.symm]
  have hright : Function.RightInverse fInv f := fun w ↦ by
    rcases fin_three_cover hy12 hy13 hy23 w with rfl | rfl | rfl
    · simp [f, fInv]
    · simp [f, fInv, hy12.symm, hx12.symm]
    · simp [f, fInv, hy13.symm, hy23.symm, hx13.symm, hx23.symm]
  refine ⟨⟨f, fInv, hleft, hright⟩, ?_, ?_, ?_⟩
  · change f x₁ = y₁; simp [f]
  · change f x₂ = y₂; simp [f, hx12.symm]
  · change f x₃ = y₃; simp [f, hx13.symm, hx23.symm]

private theorem not_isThreeTransitive_punit_fin_three :
    let _ : MulAction PUnit (Fin 3) :=
      MulAction.compHom (Fin 3) (1 : PUnit →* Equiv.Perm (Fin 3))
    ¬ IsThreeTransitive PUnit (Fin 3) := by
  intro _ h3
  obtain ⟨g, hg0, -⟩ :=
    h3.2 (0 : Fin 3) 1 2 1 2 0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  change ((1 : PUnit →* Equiv.Perm (Fin 3)) g) (0 : Fin 3) = 1 at hg0; simp at hg0

private theorem not_isThreeTransitive_perm_fin_two :
    ¬ IsThreeTransitive (Equiv.Perm (Fin 2)) (Fin 2) := by
  rintro ⟨⟨a, b, c, hab, hac, hbc⟩, _⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> contradiction

private theorem isCoarselyProperAction_intTranslationHom :
    IsCoarselyProperAction intTranslationHom := by
  intro B hB
  rw [isOrbitBounded_iff_exists_dist_base_le] at hB
  obtain ⟨C, hC⟩ := hB 0
  let N : ℤ := max 0 (⌊C⌋ + 1)
  have hsub : B ⊆ Multiplicative.ofAdd '' (Finset.Icc (-N) N : Set ℤ) := by
    intro g hg
    have hle : |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ C := by
      simpa [intTranslationHom_apply, Real.dist_eq] using hC g hg
    have hNC : C < (N : ℝ) :=
      (by push_cast; exact Int.lt_floor_add_one C : C < ((⌊C⌋ + 1 : ℤ) : ℝ)).trans_le
        (Int.cast_le.mpr (le_max_right 0 (⌊C⌋ + 1)))
    have hlt : |((Multiplicative.toAdd g : ℤ) : ℝ)| < (N : ℝ) := hle.trans_lt hNC
    have habs : |Multiplicative.toAdd g| ≤ N := by
      have hlt' := abs_lt.mp hlt
      exact_mod_cast abs_le.mpr ⟨hlt'.1.le, hlt'.2.le⟩
    refine ⟨Multiplicative.toAdd g, ?_, ofAdd_toAdd g⟩
    simpa [Finset.mem_Icc, abs_le] using habs
  exact ((Finset.finite_toSet _).image _ |>.subset hsub).isCoarselyBounded

private theorem not_isCoarselyProperAction_trivial_real :
    ¬ IsCoarselyProperAction (1 : Multiplicative ℤ →* (ℝ ≃ᵢ ℝ)) := by
  intro hproper
  apply _root_.Group.not_isCoarselyBounded_univ_multiplicative_int
  refine hproper Set.univ ?_
  rw [isOrbitBounded_iff_exists_dist_base_le]
  exact fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩

private theorem hasCoarseCartanDecomp_intTranslationHom :
    HasCoarseCartanDecomp intTranslationHom := by
  intro a ha
  have ha1 : a ≠ 1 := by
    rintro rfl
    rw [MonoidHom.map_one] at ha
    exact ha.not_isOfFinOrder ⟨1, Nat.succ_pos 0, pow_one _⟩
  let m : ℤ := Multiplicative.toAdd a
  have hm : m ≠ 0 := fun hm0 ↦ ha1 (by simpa [m] using congrArg Multiplicative.ofAdd hm0)
  let B : Set (Multiplicative ℤ) := Multiplicative.ofAdd '' (Finset.Ico 0 |m| : Set ℤ)
  refine ⟨B, IsOrbitBounded.finite ((Finset.finite_toSet _).image _), fun g ↦ ?_⟩
  let q : ℤ := Multiplicative.toAdd g / m
  let r : ℤ := Multiplicative.toAdd g % m
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hm
  have hr_lt : r < |m| := Int.emod_lt_abs _ hm
  have hm_pos : (0 : ℤ) < |m| := abs_pos.mpr hm
  have hr_mem : Multiplicative.ofAdd r ∈ B :=
    ⟨r, by simp [hr_nonneg, hr_lt], rfl⟩
  have hone_mem : (1 : Multiplicative ℤ) ∈ B :=
    ⟨0, by simp [hm_pos], rfl⟩
  refine ⟨Multiplicative.ofAdd r, hr_mem, q, 1, hone_mem, ?_⟩
  apply Multiplicative.toAdd.injective
  simp only [mul_one, toAdd_mul, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, m, r, q]
  linarith [Int.emod_add_mul_ediv (Multiplicative.toAdd g) m]

private def prodIntTranslationHom :
    Multiplicative ℤ × Multiplicative ℤ →* ((ℝ × ℝ) ≃ᵢ (ℝ × ℝ)) where
  toFun g :=
    { toFun := fun p ↦
        (((Multiplicative.toAdd g.1 : ℤ) : ℝ) + p.1,
          ((Multiplicative.toAdd g.2 : ℤ) : ℝ) + p.2),
      invFun := fun p ↦
        (-((Multiplicative.toAdd g.1 : ℤ) : ℝ) + p.1,
          -((Multiplicative.toAdd g.2 : ℤ) : ℝ) + p.2),
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp,
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp,
      isometry_toFun := Isometry.of_dist_eq fun ⟨_, _⟩ ⟨_, _⟩ ↦ by
        simp [Prod.dist_eq, Real.dist_eq] }
  map_one' := by ext ⟨x, y⟩ <;> simp
  map_mul' g h := by ext ⟨x, y⟩ <;> simp [toAdd_mul, add_assoc]

private lemma prodIntTranslationHom_apply (g : Multiplicative ℤ × Multiplicative ℤ) (p : ℝ × ℝ) :
    prodIntTranslationHom g p =
      (((Multiplicative.toAdd g.1 : ℤ) : ℝ) + p.1,
        ((Multiplicative.toAdd g.2 : ℤ) : ℝ) + p.2) := rfl

private theorem not_hasCoarseCartanDecomp_prodIntTranslationHom :
    ¬ HasCoarseCartanDecomp prodIntTranslationHom := by
  intro hcc
  let a : Multiplicative ℤ × Multiplicative ℤ := (Multiplicative.ofAdd 1, 1)
  have ha_lox : MulAction.IsLoxodromic (ℝ × ℝ) (prodIntTranslationHom a) := by
    refine ⟨0, ?_⟩
    have hpow : ∀ n : ℕ,
        ((prodIntTranslationHom a) ^ (n + 1)) • (0 : ℝ × ℝ) = (((n + 1 : ℕ) : ℝ), 0) := by
      intro n
      rw [IsometryEquiv.smul_def, ← map_pow, prodIntTranslationHom_apply]
      simp [a, toAdd_pow]
    have hdist : ∀ n : ℕ,
        dist (0 : ℝ × ℝ) (((prodIntTranslationHom a) ^ (n + 1)) • (0 : ℝ × ℝ)) / ((n + 1 : ℕ) : ℝ)
          = 1 := by
      intro n
      rw [hpow n, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, zero_sub, abs_neg, abs_zero]
      rw [max_eq_left (abs_nonneg _), abs_of_nonneg (by positivity)]
      exact div_self (by positivity)
    rw [MulAction.stableTranslationLength_def]
    simp_rw [hdist]
    rw [Set.range_const, csInf_singleton]
    exact zero_lt_one
  obtain ⟨B, hB_orb, hB_cov⟩ := hcc a ha_lox
  rw [isOrbitBounded_iff_exists_dist_base_le] at hB_orb
  obtain ⟨C, hC⟩ := hB_orb (0, 0)
  let N : ℤ := max 0 (⌊2 * C⌋ + 1)
  obtain ⟨b₁, hb₁, k, b₂, hb₂, hdecomp⟩ := hB_cov (1, Multiplicative.ofAdd N)
  have hbound : ∀ b ∈ B, |((Multiplicative.toAdd b.2 : ℤ) : ℝ)| ≤ C := by
    intro b hb
    have hdb := hC b hb
    rw [prodIntTranslationHom_apply, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdb
    simp only [add_zero, sub_zero] at hdb
    exact le_trans (le_max_right _ _) hdb
  have hN_eq : N = Multiplicative.toAdd b₁.2 + Multiplicative.toAdd b₂.2 := by
    have h2 := congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ ↦ Multiplicative.toAdd p.2)
      hdecomp
    have hsnd : (b₁ * a ^ k * b₂).2 = b₁.2 * (a.2 ^ k) * b₂.2 := rfl
    rw [hsnd] at h2
    simpa [a, toAdd_mul, toAdd_zpow, toAdd_ofAdd, one_zpow] using h2
  have hle2C : (N : ℝ) ≤ 2 * C := by
    have hcast : (N : ℝ) = ((Multiplicative.toAdd b₁.2 : ℤ) : ℝ) +
        ((Multiplicative.toAdd b₂.2 : ℤ) : ℝ) := by exact_mod_cast hN_eq
    have hb₁' := (abs_le.mp (hbound b₁ hb₁)).2
    have hb₂' := (abs_le.mp (hbound b₂ hb₂)).2
    linarith
  have hltN : 2 * C < (N : ℝ) :=
    (by push_cast; exact Int.lt_floor_add_one (2 * C) :
      2 * C < ((⌊2 * C⌋ + 1 : ℤ) : ℝ)).trans_le (Int.cast_le.mpr (le_max_right 0 (⌊2 * C⌋ + 1)))
  linarith

end Witnesses

end PaperLib.Group
