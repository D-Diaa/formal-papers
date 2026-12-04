/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Ultrametrization
public import TauCeti.Topology.MetricSpace.Kuratowski

import Mathlib.Topology.UniformSpace.Path

/-!
# Dotted Connected Metric Spaces, $\ell^1$-Stabilization, and Kuratowski Thickenings

This module develops Mikhailov's notion of dotted connected pseudometric spaces, their
characterization via vanishing minimax chain ultrametric `Metric.chainUltraDist` and subsingleton
`Metric.Ultrametrization`, path-connected permanence, $\ell^1$-product stabilization
$\mathbf{U}(X \times_{\ell^1} A) \simeq_{\mathrm{isom}} \mathbf{U}(X)$, Kuratowski segment
thickenings `Metric.kuratowskiSegmentThickening` in $X \to_b \mathbb{R}$, and Mikhailov's
bounded-ultrametric obstruction for unbounded Gromov–Hausdorff clouds. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Metric.IsDottedConnected`: typeclass predicate asserting that any two points can be joined by
  finite $\varepsilon$-chains for every $\varepsilon > 0$.
- `Metric.ultrametrizationPUnitIsometryEquiv`: canonical isometric equivalence
  $\mathbf{U}(X) \simeq_{\mathrm{isom}} \mathrm{PUnit}$ for nonempty dotted connected `X`.
- `Metric.ultrametrizationProdWithPseudoMetricRightIsometryEquiv`,
  `Metric.ultrametrizationProdL1RightIsometryEquiv`,
  `Metric.ultrametrizationProdL1LeftIsometryEquiv`: stabilization isometries eliminating a
  nonempty dotted connected factor from fair and $\ell^1$-products.
- `Metric.kuratowskiEmbeddingIsometryEquiv`: isometric equivalence between `X` and the range of
  `TauCeti.kuratowskiEmbedding x₀`.
- `Metric.kuratowskiSegmentThickening`: Kuratowski segment thickening
  $D_t(X) \subseteq X \to_b \mathbb{R}$ obtained by adjoining affine segments between points at
  distance at most $t$.
- `Metric.strictDiamBoundarySet`: sharpness set $\{0\} \cup (1, 2] \subseteq \mathbb{R}$ showing
  necessity of the strict inequality $\mathrm{diam}\,\mathbf{U}(X) < c$.

## Main results

- `Metric.isDottedConnected_iff_chainUltraDist_eq_zero`,
  `Metric.isDottedConnected_iff_subsingleton_ultrametrization`,
  `Metric.isDottedConnected_of_pathConnectedSpace`,
  `Metric.instIsDottedConnectedOfPathConnectedSpace`: equivalences with vanishing chain ultrametric
  and subsingleton ultrametrization, plus path-connected permanence.
- `Metric.BoundedGHCloud.ultrametrizationMap_eq_basepoint_of_isDottedConnected`,
  `Metric.correspondenceEGHDist_ultrametrization_prodL1_right`: basepoint collapse on
  `BoundedGHCloud` and $\ell^1$-product Gromov–Hausdorff stabilization.
- `Metric.isPathConnected_kuratowskiSegmentThickening`,
  `Metric.pathConnectedSpace_kuratowskiSegmentThickening`,
  `Metric.correspondenceEGHDist_kuratowskiSegmentThickening_le`: path-connectedness of
  $D_c(X)$ under $\mathrm{diam}\,\mathbf{U}(X) < c < \infty$ and distance bound
  $d_{\mathrm{GH}}(X, D_t(X)) \le t / 2$.
- `Metric.not_pathConnectedSpace_kuratowskiSegmentThickening_strictDiamBoundarySet`: threshold
  counterexample at $c = \mathrm{diam}\,\mathbf{U}(\{0\} \cup (1, 2]) = 1$.
- `Metric.boundedSpace_ultrametrization_of_correspondenceEGHDist_lt_top_of_isDottedConnected`,
  `Metric.exists_pathConnectedSpace_correspondenceEGHDist_lt_top`,
  `Metric.not_exists_isUltrametricDist_and_isDottedConnected_of_not_boundedSpace`,
  `Metric.GHCloud.not_exists_isUltrametricDist_and_isDottedConnected_of_not_boundedSpace`:
  bounded-ultrametricity characterization and unbounded cloud obstruction against simultaneous
  ultrametric and dotted connected representatives.

## References

* D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics **33**, American Mathematical Society, Providence, RI, 2001, `doi:10.1090/gsm/033`.
* M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Birkhäuser, 2007,
  `doi:10.1007/978-0-8176-4583-0`.
* G. Carlsson and F. Mémoli, *Characterization, stability and convergence of hierarchical
  clustering methods*, J. Mach. Learn. Res. **11** (2010), 1425–1470,
  `doi:10.5555/1756006.1859898`.
* C. Kuratowski, *Quelques problèmes concernant les espaces métriques non-séparables*, Fund. Math.
  **25** (1935), 534–545, `doi:10.4064/fm-25-1-534-545`.
* S. I. Bogataya, S. A. Bogatyy, V. V. Redkozubov, and A. A. Tuzhilin, *Clouds in
  Gromov-Hausdorff class: their completeness and centers*, Topology Appl. (2022),
  `doi:10.1016/j.topol.2022.108374`.

## Tags

Gromov-Hausdorff cloud, dotted connected, ultrametrization, Kuratowski embedding, path-connected
-/

public section
noncomputable section

open scoped BoundedContinuousFunction ENNReal NNReal

universe u v w

namespace Metric

/-! ### Dotted Connected Pseudometric Spaces -/

/-- A pseudometric space `X` is dotted connected if for every $\varepsilon > 0$ any two points
$x, x' \in X$ can be joined by a finite chain with all step distances at most $\varepsilon$. -/
class IsDottedConnected (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Every pair of points admits a finite $\varepsilon$-chain for every $\varepsilon > 0$. -/
  exists_chain_le : ∀ x x' : X, ∀ ε : ℝ, 0 < ε →
    ∃ (k : ℕ) (c : Fin (k + 2) → X),
      c 0 = x ∧ c (Fin.last (k + 1)) = x' ∧ chainMaxStep c ≤ ε

section DottedConnected

variable {X : Type*} [PseudoMetricSpace X]

/-- Equational unfolding of `Metric.IsDottedConnected`. -/
theorem isDottedConnected_def :
    IsDottedConnected X ↔
      (∀ x x' : X, ∀ ε : ℝ, 0 < ε →
        ∃ (k : ℕ) (c : Fin (k + 2) → X),
          c 0 = x ∧ c (Fin.last (k + 1)) = x' ∧ chainMaxStep c ≤ ε) :=
  ⟨fun h ↦ h.exists_chain_le, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `Metric.IsDottedConnected`. -/
@[simp, grind =] theorem isDottedConnected_iff :
    IsDottedConnected X ↔
      (∀ x x' : X, ∀ ε : ℝ, 0 < ε →
        ∃ (k : ℕ) (c : Fin (k + 2) → X),
          c 0 = x ∧ c (Fin.last (k + 1)) = x' ∧ chainMaxStep c ≤ ε) :=
  ⟨fun h ↦ h.exists_chain_le, fun h ↦ ⟨h⟩⟩

/-- A pseudometric space is dotted connected iff its minimax chain distance `chainUltraDist`
vanishes identically. -/
theorem isDottedConnected_iff_chainUltraDist_eq_zero :
    IsDottedConnected X ↔ ∀ x x' : X, chainUltraDist x x' = 0 := by
  refine ⟨fun h x x' ↦ le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (chainUltraDist_nonneg x x'), fun h ↦ ⟨fun x x' ε hε ↦ ?_⟩⟩
  · obtain ⟨k, c, h0, hlast, hc⟩ := h.exists_chain_le x x' ε hε
    simpa only [zero_add] using (chainUltraDist_le_of_chain h0 hlast).trans hc
  · obtain ⟨k, c, h0, hlast, hc⟩ :=
      exists_chain_lt_of_chainUltraDist_lt ((h x x').trans_lt hε)
    exact ⟨k, c, h0, hlast, hc.le⟩

/-- A pseudometric space is dotted connected iff its ultrametrization `Ultrametrization X` is a
subsingleton. -/
theorem isDottedConnected_iff_subsingleton_ultrametrization :
    IsDottedConnected X ↔ Subsingleton (Ultrametrization X) := by
  rw [isDottedConnected_iff_chainUltraDist_eq_zero]
  refine ⟨fun h ↦ ⟨Ultrametrization.surjective_mk.forall₂.mpr fun x x' ↦
      (Ultrametrization.mk_eq_iff x x').mpr (h x x')⟩,
    fun h x x' ↦ (Ultrametrization.mk_eq_iff x x').mp (Subsingleton.elim _ _)⟩

/-- Dotted connectedness transfers along an isometric equivalence. -/
theorem isDottedConnected_of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y] (e : X ≃ᵢ Y)
    [IsDottedConnected X] : IsDottedConnected Y := by
  rw [isDottedConnected_iff_subsingleton_ultrametrization]
  have hsub : Subsingleton (Ultrametrization X) :=
    isDottedConnected_iff_subsingleton_ultrametrization.mp ‹IsDottedConnected X›
  exact (ultrametrizationIsometryEquivOfIsometryEquiv e).symm.injective.subsingleton

/-- Dotted connectedness is invariant under isometric equivalence. -/
theorem isDottedConnected_iff_of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    IsDottedConnected X ↔ IsDottedConnected Y :=
  ⟨fun h ↦ @isDottedConnected_of_isometryEquiv _ _ _ _ e h,
   fun h ↦ @isDottedConnected_of_isometryEquiv _ _ _ _ e.symm h⟩

/-- Every subsingleton pseudometric space is dotted connected. -/
instance instIsDottedConnectedOfSubsingleton [Subsingleton X] : IsDottedConnected X := by
  rw [isDottedConnected_iff_chainUltraDist_eq_zero]
  intro x x'
  rw [Subsingleton.elim x x', chainUltraDist_self]

/-- Every path-connected pseudometric space is dotted connected. -/
theorem isDottedConnected_of_pathConnectedSpace [PathConnectedSpace X] : IsDottedConnected X := by
  refine ⟨fun x x' ε hε ↦ ?_⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined x x'
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp γ.uniformContinuous ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let t : Fin (n + 2) → unitInterval := fun i ↦
    ⟨(i.val : ℝ) / ((n : ℝ) + 1),
      div_nonneg (Nat.cast_nonneg i.val) hn_pos.le,
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.isLt) hn_pos.le⟩
  refine ⟨n, fun i ↦ γ (t i), ?_, ?_, chainMaxStep_le_iff.mpr fun i ↦ ?_⟩
  · have ht0 : t 0 = 0 := by ext; simp [t]
    simp [ht0]
  · have htlast : t (Fin.last (n + 1)) = 1 := by
      ext
      simp [t, Fin.val_last, hn_pos.ne']
    simp [htlast]
  · have hdist_t : dist (t i.castSucc) (t i.succ) < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      dsimp only [t]
      rw [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ,
        show (i.val : ℝ) / ((n : ℝ) + 1) - ((i.val : ℝ) + 1) / ((n : ℝ) + 1) =
          -(1 / ((n : ℝ) + 1)) by ring,
        abs_neg, abs_of_nonneg (one_div_nonneg.mpr hn_pos.le)]
      exact hn
    exact (hδ hdist_t).le

/-- Every path-connected pseudometric space carries `IsDottedConnected`. -/
instance instIsDottedConnectedOfPathConnectedSpace [PathConnectedSpace X] : IsDottedConnected X :=
  isDottedConnected_of_pathConnectedSpace

/-- For any nonempty dotted connected pseudometric space `X`, `Ultrametrization X ≃ᵢ PUnit`. -/
@[expose] def ultrametrizationPUnitIsometryEquiv [Nonempty X] [IsDottedConnected X] :
    Ultrametrization X ≃ᵢ PUnit.{v + 1} :=
  let hsub : Subsingleton (Ultrametrization X) :=
    isDottedConnected_iff_subsingleton_ultrametrization.mp ‹IsDottedConnected X›
  { toFun := fun _ ↦ PUnit.unit
    invFun := fun _ ↦ Ultrametrization.mk (Classical.arbitrary X)
    left_inv := fun q ↦ hsub.elim _ _
    right_inv := fun _ ↦ rfl
    isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦ by
      rw [hsub.elim q₁ q₂, dist_self, dist_self] }

/-- Forward evaluation of `Metric.ultrametrizationPUnitIsometryEquiv`. -/
@[simp] theorem ultrametrizationPUnitIsometryEquiv_apply [Nonempty X] [IsDottedConnected X]
    (q : Ultrametrization X) :
    (ultrametrizationPUnitIsometryEquiv (X := X) q : PUnit.{v + 1}) = PUnit.unit := rfl

/-- Inverse evaluation of `Metric.ultrametrizationPUnitIsometryEquiv`. -/
@[simp] theorem ultrametrizationPUnitIsometryEquiv_symm_apply [Nonempty X] [IsDottedConnected X]
    (u : PUnit.{v + 1}) :
    (ultrametrizationPUnitIsometryEquiv (X := X)).symm u =
      Ultrametrization.mk (Classical.arbitrary X) := rfl

/-- For any nonempty dotted connected pseudometric space `X`,
`correspondenceEGHDist (Ultrametrization X) PUnit = 0`. -/
@[simp] theorem correspondenceEGHDist_ultrametrization_punit_of_isDottedConnected [Nonempty X]
    [IsDottedConnected X] : correspondenceEGHDist (Ultrametrization X) PUnit.{v + 1} = 0 :=
  correspondenceEGHDist_eq_zero_of_isometryEquiv (ultrametrizationPUnitIsometryEquiv (X := X))

/-- On `BoundedGHCloud.{u}`, `BoundedGHCloud.ultrametrizationMap` sends every nonempty dotted
connected space to `GHCloud.basepoint`. -/
theorem BoundedGHCloud.ultrametrizationMap_eq_basepoint_of_isDottedConnected (A : Type u)
    [MetricSpace A] [Nonempty A] [IsDottedConnected A]
    (hA : correspondenceEGHDist A (ULift.{u, u} PUnit.{u + 1}) < ⊤) :
    BoundedGHCloud.ultrametrizationMap (GHCloud.mkOfFinite A hA) = GHCloud.basepoint := by
  rw [BoundedGHCloud.ultrametrizationMap_mkOfFinite, GHCloud.basepoint_def,
    GHCloud.mkOfFinite_eq_iff, correspondenceEGHDist_ulift_right]
  exact correspondenceEGHDist_ultrametrization_punit_of_isDottedConnected

/-! ### Stabilization of Fair and $\ell^1$-Products by Dotted Connected Factors -/

/-- For any fair product pseudometric `m` on `X × A` dominating the $\ell^\infty$ metric with `A`
nonempty and dotted connected, $\mathbf{U}(X \times_m A) \simeq_{\mathrm{isom}} \mathbf{U}(X)$. -/
@[expose] def ultrametrizationProdWithPseudoMetricRightIsometryEquiv {A : Type*}
    [PseudoMetricSpace A] [Nonempty A] [IsDottedConnected A] {m : PseudoMetricSpace (X × A)}
    (hm_fair : IsFairProductMetric m)
    (hm_lb : ∀ p q : X × A, max (dist p.1 q.1) (dist p.2 q.2) ≤ m.dist p q) :
    Ultrametrization (WithPseudoMetric m) ≃ᵢ Ultrametrization X :=
  let hsub : Subsingleton (Ultrametrization A) :=
    isDottedConnected_iff_subsingleton_ultrametrization.mp ‹IsDottedConnected A›
  let eProd : Ultrametrization X × Ultrametrization A ≃ᵢ Ultrametrization X :=
    { toFun := Prod.fst
      invFun := fun q ↦ (q, Ultrametrization.mk (Classical.arbitrary A))
      left_inv := fun qr ↦ Prod.ext rfl (hsub.elim _ _)
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun qr₁ qr₂ ↦ by
        rw [Prod.dist_eq, hsub.elim qr₁.2 qr₂.2, dist_self,
          max_eq_left (dist_nonneg : 0 ≤ dist qr₁.1 qr₂.1)] }
  (ultrametrizationProdWithPseudoMetricIsometryEquiv hm_fair hm_lb).trans eProd

/-- Forward evaluation of `Metric.ultrametrizationProdWithPseudoMetricRightIsometryEquiv` on
`Ultrametrization.mk`. -/
@[simp] theorem ultrametrizationProdWithPseudoMetricRightIsometryEquiv_mk
    {A : Type*} [PseudoMetricSpace A] [Nonempty A] [IsDottedConnected A]
    {m : PseudoMetricSpace (X × A)} (hm_fair : IsFairProductMetric m)
    (hm_lb : ∀ p q : X × A, max (dist p.1 q.1) (dist p.2 q.2) ≤ m.dist p q)
    (p : WithPseudoMetric m) :
    ultrametrizationProdWithPseudoMetricRightIsometryEquiv hm_fair hm_lb
        (Ultrametrization.mk p) =
      Ultrametrization.mk p.val.1 := rfl

/-- Inverse evaluation of `Metric.ultrametrizationProdWithPseudoMetricRightIsometryEquiv` on
`Ultrametrization.mk`. -/
@[simp] theorem ultrametrizationProdWithPseudoMetricRightIsometryEquiv_symm_mk
    {A : Type*} [PseudoMetricSpace A] [Nonempty A] [IsDottedConnected A]
    {m : PseudoMetricSpace (X × A)} (hm_fair : IsFairProductMetric m)
    (hm_lb : ∀ p q : X × A, max (dist p.1 q.1) (dist p.2 q.2) ≤ m.dist p q) (x : X) :
    (ultrametrizationProdWithPseudoMetricRightIsometryEquiv hm_fair hm_lb).symm
        (Ultrametrization.mk x) =
      Ultrametrization.mk (WithPseudoMetric.ofVal m (x, Classical.arbitrary A)) := rfl

end DottedConnected

/-- $\ell^1$-stabilization by a dotted connected factor: for any pseudometric space `X` and any
nonempty dotted connected pseudometric space `A`,
$\mathbf{U}(X \times_{\ell^1} A) \simeq_{\mathrm{isom}} \mathbf{U}(X)$. -/
@[expose] def ultrametrizationProdL1RightIsometryEquiv (X : Type*) (A : Type*)
    [PseudoMetricSpace X] [PseudoMetricSpace A] [Nonempty A] [IsDottedConnected A] :
    Ultrametrization (ProdL1 X A) ≃ᵢ Ultrametrization X :=
  (ultrametrizationIsometryEquivOfIsometryEquiv (prodL1IsometryEquivWithPseudoMetric X A)).trans
    (ultrametrizationProdWithPseudoMetricRightIsometryEquiv
      isFairProductMetric_prodL1PseudoMetric max_dist_le_prodL1PseudoMetric)

/-- Forward evaluation of `Metric.ultrametrizationProdL1RightIsometryEquiv` on
`Ultrametrization.mk`. -/
@[simp] theorem ultrametrizationProdL1RightIsometryEquiv_mk (X A : Type*) [PseudoMetricSpace X]
    [PseudoMetricSpace A] [Nonempty A] [IsDottedConnected A] (p : ProdL1 X A) :
    ultrametrizationProdL1RightIsometryEquiv X A (Ultrametrization.mk p) =
      Ultrametrization.mk p.fst := rfl

/-- Inverse evaluation of `Metric.ultrametrizationProdL1RightIsometryEquiv` on
`Ultrametrization.mk`. -/
@[simp] theorem ultrametrizationProdL1RightIsometryEquiv_symm_mk (X A : Type*)
    [PseudoMetricSpace X] [PseudoMetricSpace A] [Nonempty A] [IsDottedConnected A] (x : X) :
    (ultrametrizationProdL1RightIsometryEquiv X A).symm (Ultrametrization.mk x) =
      Ultrametrization.mk (⟨x, Classical.arbitrary A⟩ : ProdL1 X A) := rfl

/-- Left-factor $\ell^1$-stabilization: for any nonempty dotted connected pseudometric space `A` and
any pseudometric space `X`, $\mathbf{U}(A \times_{\ell^1} X) \simeq_{\mathrm{isom}} \mathbf{U}(X)$.
-/
@[expose] def ultrametrizationProdL1LeftIsometryEquiv (A : Type*) (X : Type*)
    [PseudoMetricSpace A] [Nonempty A] [IsDottedConnected A] [PseudoMetricSpace X] :
    Ultrametrization (ProdL1 A X) ≃ᵢ Ultrametrization X :=
  let eSwap : ProdL1 A X ≃ᵢ ProdL1 X A :=
    { toFun := fun p ↦ ⟨p.snd, p.fst⟩
      invFun := fun p ↦ ⟨p.snd, p.fst⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun p q ↦ by simp [add_comm] }
  (ultrametrizationIsometryEquivOfIsometryEquiv eSwap).trans
    (ultrametrizationProdL1RightIsometryEquiv X A)

/-- Forward evaluation of `Metric.ultrametrizationProdL1LeftIsometryEquiv` on
`Ultrametrization.mk`. -/
@[simp] theorem ultrametrizationProdL1LeftIsometryEquiv_mk (A X : Type*) [PseudoMetricSpace A]
    [Nonempty A] [IsDottedConnected A] [PseudoMetricSpace X] (p : ProdL1 A X) :
    ultrametrizationProdL1LeftIsometryEquiv A X (Ultrametrization.mk p) =
      Ultrametrization.mk p.snd := rfl

/-- Inverse evaluation of `Metric.ultrametrizationProdL1LeftIsometryEquiv` on
`Ultrametrization.mk`. -/
@[simp] theorem ultrametrizationProdL1LeftIsometryEquiv_symm_mk (A X : Type*)
    [PseudoMetricSpace A] [Nonempty A] [IsDottedConnected A] [PseudoMetricSpace X] (x : X) :
    (ultrametrizationProdL1LeftIsometryEquiv A X).symm (Ultrametrization.mk x) =
      Ultrametrization.mk (⟨Classical.arbitrary A, x⟩ : ProdL1 A X) := rfl

/-- Correspondence Gromov–Hausdorff vanishing between $\mathbf{U}(X \times_{\ell^1} A)$ and
$\mathbf{U}(X)$ whenever `A` is nonempty and dotted connected. -/
@[simp] theorem correspondenceEGHDist_ultrametrization_prodL1_right (X A : Type*)
    [PseudoMetricSpace X] [PseudoMetricSpace A] [Nonempty A] [IsDottedConnected A] :
    correspondenceEGHDist (Ultrametrization (ProdL1 X A)) (Ultrametrization X) = 0 :=
  correspondenceEGHDist_eq_zero_of_isometryEquiv (ultrametrizationProdL1RightIsometryEquiv X A)

/-! ### Kuratowski Isometric Embedding and Segment Thickening -/

/-- Range-restricted isometric equivalence onto the image of `TauCeti.kuratowskiEmbedding x₀`. -/
@[expose] def kuratowskiEmbeddingIsometryEquiv {X : Type u} [MetricSpace X] (x₀ : X) :
    X ≃ᵢ Set.range (TauCeti.kuratowskiEmbedding x₀) :=
  (TauCeti.isometry_kuratowskiEmbedding x₀).isometryEquivOnRange

/-- Coercion evaluation of `Metric.kuratowskiEmbeddingIsometryEquiv`. -/
@[simp] theorem kuratowskiEmbeddingIsometryEquiv_coe_apply {X : Type u} [MetricSpace X]
    (x₀ x : X) :
    ((kuratowskiEmbeddingIsometryEquiv x₀) x : X →ᵇ ℝ) = TauCeti.kuratowskiEmbedding x₀ x := rfl

/-- Left-inverse evaluation of `Metric.kuratowskiEmbeddingIsometryEquiv`. -/
@[simp] theorem kuratowskiEmbeddingIsometryEquiv_symm_apply_self {X : Type u} [MetricSpace X]
    (x₀ x : X) :
    (kuratowskiEmbeddingIsometryEquiv x₀).symm
      ⟨TauCeti.kuratowskiEmbedding x₀ x, Set.mem_range_self x⟩ = x :=
  (kuratowskiEmbeddingIsometryEquiv x₀).symm_apply_apply x

/-- Guarded characterization of `ediam (Set.univ : Set (Ultrametrization X)) < ENNReal.ofReal c`
avoiding the totalized default `Metric.diam ⊤ = 0`. -/
theorem ediam_ultrametrization_lt_ofReal_iff (X : Type*) [PseudoMetricSpace X] {c : ℝ} :
    ediam (Set.univ : Set (Ultrametrization X)) < ENNReal.ofReal c ↔
      0 < c ∧ ediam (Set.univ : Set (Ultrametrization X)) ≠ ⊤ ∧
        diam (Set.univ : Set (Ultrametrization X)) < c := by
  refine ⟨fun h ↦ ?_, fun ⟨hc_pos, hne_top, hdiam⟩ ↦ ?_⟩
  · have hc_pos : 0 < c := by
      by_contra hle
      push Not at hle
      rw [ENNReal.ofReal_eq_zero.mpr hle] at h
      exact not_lt_bot h
    have hne_top : ediam (Set.univ : Set (Ultrametrization X)) ≠ ⊤ := ne_top_of_lt h
    have hdiam : diam (Set.univ : Set (Ultrametrization X)) < c := by
      rw [Metric.diam, ← ENNReal.ofReal_lt_ofReal_iff hc_pos, ENNReal.ofReal_toReal hne_top]
      exact h
    exact ⟨hc_pos, hne_top, hdiam⟩
  · rw [Metric.diam, ← ENNReal.ofReal_lt_ofReal_iff hc_pos, ENNReal.ofReal_toReal hne_top] at hdiam
    exact hdiam

section KuratowskiThickening

variable {X : Type u} [PseudoMetricSpace X]

/-- Kuratowski segment thickening $D_t(X) \subseteq X \to_b \mathbb{R}$ obtained by adjoining to
$\Phi_{x_0}(X)$ all affine segments $[\Phi_{x_0}(x), \Phi_{x_0}(y)]$ for pairs $x, y \in X$ with
$\mathrm{dist}(x, y) \le t$. -/
@[expose] def kuratowskiSegmentThickening (x₀ : X) (t : ℝ) : Set (X →ᵇ ℝ) :=
  Set.range (TauCeti.kuratowskiEmbedding x₀) ∪
    {f : X →ᵇ ℝ | ∃ x y : X, dist x y ≤ t ∧
      f ∈ segment ℝ (TauCeti.kuratowskiEmbedding x₀ x) (TauCeti.kuratowskiEmbedding x₀ y)}

/-- Equational unfolding of `Metric.kuratowskiSegmentThickening`. -/
theorem kuratowskiSegmentThickening_def (x₀ : X) (t : ℝ) :
    kuratowskiSegmentThickening x₀ t =
      Set.range (TauCeti.kuratowskiEmbedding x₀) ∪
        {f : X →ᵇ ℝ | ∃ x y : X, dist x y ≤ t ∧
          f ∈ segment ℝ (TauCeti.kuratowskiEmbedding x₀ x) (TauCeti.kuratowskiEmbedding x₀ y)} :=
  rfl

/-- Membership characterization for `Metric.kuratowskiSegmentThickening`. -/
@[simp, grind =] theorem mem_kuratowskiSegmentThickening_iff {x₀ : X} {t : ℝ} {f : X →ᵇ ℝ} :
    f ∈ kuratowskiSegmentThickening x₀ t ↔
      f ∈ Set.range (TauCeti.kuratowskiEmbedding x₀) ∨
        ∃ x y : X, dist x y ≤ t ∧
          f ∈ segment ℝ (TauCeti.kuratowskiEmbedding x₀ x) (TauCeti.kuratowskiEmbedding x₀ y) :=
  Iff.rfl

/-- Every Kuratowski image point $\Phi_{x_0}(x)$ belongs to `kuratowskiSegmentThickening x₀ t`. -/
theorem kuratowskiEmbedding_mem_kuratowskiSegmentThickening (x₀ x : X) (t : ℝ) :
    TauCeti.kuratowskiEmbedding x₀ x ∈ kuratowskiSegmentThickening x₀ t :=
  Or.inl (Set.mem_range_self x)

/-- Whenever `0 ≤ t`, every point of `kuratowskiSegmentThickening x₀ t` lies on an affine segment
$[\Phi_{x_0}(x), \Phi_{x_0}(y)]$ with $\mathrm{dist}(x, y) \le t$. -/
theorem mem_kuratowskiSegmentThickening_iff_of_nonneg {x₀ : X} {t : ℝ} (ht : 0 ≤ t)
    {f : X →ᵇ ℝ} :
    f ∈ kuratowskiSegmentThickening x₀ t ↔
      ∃ x y : X, dist x y ≤ t ∧
        f ∈ segment ℝ (TauCeti.kuratowskiEmbedding x₀ x) (TauCeti.kuratowskiEmbedding x₀ y) := by
  rw [mem_kuratowskiSegmentThickening_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨x, hx⟩ ↦ ⟨x, x, by simpa using ht, ?_⟩) id, fun h ↦ Or.inr h⟩
  rw [← hx]
  exact left_mem_segment ℝ _ _

/-- `kuratowskiSegmentThickening x₀ t` is always nonempty because `Φ_{x₀}(x₀)` belongs to it. -/
instance instNonemptyKuratowskiSegmentThickening (x₀ : X) (t : ℝ) :
    Nonempty (kuratowskiSegmentThickening x₀ t) :=
  ⟨⟨TauCeti.kuratowskiEmbedding x₀ x₀, kuratowskiEmbedding_mem_kuratowskiSegmentThickening x₀ x₀ t⟩⟩

private lemma joinedIn_kuratowskiSegmentThickening_left_of_mem_segment {x₀ x y : X} {t : ℝ}
    (hxy : dist x y ≤ t) {f : X →ᵇ ℝ}
    (hf : f ∈ segment ℝ (TauCeti.kuratowskiEmbedding x₀ x) (TauCeti.kuratowskiEmbedding x₀ y)) :
    JoinedIn (kuratowskiSegmentThickening x₀ t) (TauCeti.kuratowskiEmbedding x₀ x) f := by
  have hseg : segment ℝ (TauCeti.kuratowskiEmbedding x₀ x) (TauCeti.kuratowskiEmbedding x₀ y) ⊆
      kuratowskiSegmentThickening x₀ t :=
    fun _ h ↦ Or.inr ⟨x, y, hxy, h⟩
  exact JoinedIn.of_segment_subset
    (((convex_segment _ _).segment_subset (left_mem_segment _ _ _) hf).trans hseg)

private lemma joinedIn_kuratowskiSegmentThickening_of_chain {x₀ : X} {t : ℝ}
    {k : ℕ} (z : Fin (k + 2) → X)
    (hstep : ∀ i : Fin (k + 1), dist (z i.castSucc) (z i.succ) ≤ t) :
    ∀ j : Fin (k + 2), JoinedIn (kuratowskiSegmentThickening x₀ t)
      (TauCeti.kuratowskiEmbedding x₀ (z 0)) (TauCeti.kuratowskiEmbedding x₀ (z j)) := by
  refine Fin.induction ?_ ?_
  · exact JoinedIn.refl (kuratowskiEmbedding_mem_kuratowskiSegmentThickening x₀ (z 0) t)
  · intro i hi
    have hseg : segment ℝ (TauCeti.kuratowskiEmbedding x₀ (z i.castSucc))
        (TauCeti.kuratowskiEmbedding x₀ (z i.succ)) ⊆ kuratowskiSegmentThickening x₀ t :=
      fun _ hf ↦ Or.inr ⟨z i.castSucc, z i.succ, hstep i, hf⟩
    exact hi.trans (JoinedIn.of_segment_subset hseg)

/-- If $\mathrm{diam}\,\mathbf{U}(X) < c < \infty$, then `kuratowskiSegmentThickening x₀ c` is a
path-connected subset of `X →ᵇ ℝ`. -/
theorem isPathConnected_kuratowskiSegmentThickening (x₀ : X) {c : ℝ}
    (hc : ediam (Set.univ : Set (Ultrametrization X)) < ENNReal.ofReal c) :
    IsPathConnected (kuratowskiSegmentThickening x₀ c) := by
  obtain ⟨hc_pos, hne_top, hdiam⟩ := (ediam_ultrametrization_lt_ofReal_iff X).mp hc
  have hnonempty : (kuratowskiSegmentThickening x₀ c).Nonempty :=
    ⟨TauCeti.kuratowskiEmbedding x₀ x₀, kuratowskiEmbedding_mem_kuratowskiSegmentThickening x₀ x₀ c⟩
  refine isPathConnected_iff.mpr ⟨hnonempty, fun p hp q hq ↦ ?_⟩
  -- Step 1: Join `p` and `q` to Kuratowski base endpoints `Φ a₀` and `Φ b₀` along their segments.
  obtain ⟨a₀, a₁, ha_dist, ha_seg⟩ :=
    (mem_kuratowskiSegmentThickening_iff_of_nonneg hc_pos.le).mp hp
  obtain ⟨b₀, b₁, hb_dist, hb_seg⟩ :=
    (mem_kuratowskiSegmentThickening_iff_of_nonneg hc_pos.le).mp hq
  have hjoin_p : JoinedIn (kuratowskiSegmentThickening x₀ c) p
      (TauCeti.kuratowskiEmbedding x₀ a₀) :=
    (joinedIn_kuratowskiSegmentThickening_left_of_mem_segment ha_dist ha_seg).symm
  have hjoin_q : JoinedIn (kuratowskiSegmentThickening x₀ c)
      (TauCeti.kuratowskiEmbedding x₀ b₀) q :=
    joinedIn_kuratowskiSegmentThickening_left_of_mem_segment hb_dist hb_seg
  -- Step 2: Join `Φ a₀` to `Φ b₀` using a finite `c`-chain from `chainUltraDist a₀ b₀ < c`.
  have hu : chainUltraDist a₀ b₀ < c := by
    have hed_le : edist (Ultrametrization.mk a₀) (Ultrametrization.mk b₀) ≤
        ediam (Set.univ : Set (Ultrametrization X)) :=
      edist_le_ediam_of_mem (Set.mem_univ _) (Set.mem_univ _)
    have hdist_le : dist (Ultrametrization.mk a₀) (Ultrametrization.mk b₀) ≤
        diam (Set.univ : Set (Ultrametrization X)) :=
      (dist_edist _ _).le.trans (ENNReal.toReal_mono hne_top hed_le)
    rw [Ultrametrization.dist_mk] at hdist_le
    exact hdist_le.trans_lt hdiam
  obtain ⟨k, z, hz0, hzlast, hzmax⟩ := exists_chain_lt_of_chainUltraDist_lt hu
  have hjoin_ab := joinedIn_kuratowskiSegmentThickening_of_chain (x₀ := x₀) z
    (fun i ↦ ((dist_step_le_chainMaxStep z i).trans_lt hzmax).le) (Fin.last (k + 1))
  rw [hz0, hzlast] at hjoin_ab
  exact (hjoin_p.trans hjoin_ab).trans hjoin_q

/-- Path-connectedness of `kuratowskiSegmentThickening x₀ c` as a metric subtype whenever
$\mathrm{diam}\,\mathbf{U}(X) < c < \infty$. -/
theorem pathConnectedSpace_kuratowskiSegmentThickening (x₀ : X) {c : ℝ}
    (hc : ediam (Set.univ : Set (Ultrametrization X)) < ENNReal.ofReal c) :
    PathConnectedSpace (kuratowskiSegmentThickening x₀ c) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_kuratowskiSegmentThickening x₀ hc)

/-- Path-connectedness of `kuratowskiSegmentThickening x₀ c` under explicit `[BoundedSpace]`
on `Ultrametrization X` and $\mathrm{diam}\,\mathbf{U}(X) < c$. -/
theorem pathConnectedSpace_kuratowskiSegmentThickening_of_boundedSpace (x₀ : X) {c : ℝ}
    [BoundedSpace (Ultrametrization X)] (hc : diam (Set.univ : Set (Ultrametrization X)) < c) :
    PathConnectedSpace (kuratowskiSegmentThickening x₀ c) := by
  refine pathConnectedSpace_kuratowskiSegmentThickening x₀ ?_
  exact (ediam_ultrametrization_lt_ofReal_iff X).mpr
    ⟨diam_nonneg.trans_lt hc, isBounded_iff_ediam_ne_top.mp BoundedSpace.bounded_univ, hc⟩

private lemma dist_kuratowski_affine_left {x₀ x y : X} {a b : ℝ} (hb : 0 ≤ b)
    (hab : a + b = 1) :
    dist (TauCeti.kuratowskiEmbedding x₀ x)
        (a • TauCeti.kuratowskiEmbedding x₀ x + b • TauCeti.kuratowskiEmbedding x₀ y) =
      b * dist x y := by
  let Φ := TauCeti.kuratowskiEmbedding x₀
  have hdiff : Φ x - (a • Φ x + b • Φ y) = b • (Φ x - Φ y) := by
    ext z
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, ha_eq]
    ring
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hb, ← dist_eq_norm,
    (TauCeti.isometry_kuratowskiEmbedding x₀).dist_eq]

private lemma exists_dist_kuratowski_le_half_of_mem_segment {x₀ x y : X} {t : ℝ}
    (hxy : dist x y ≤ t) {f : X →ᵇ ℝ}
    (hf : f ∈ segment ℝ (TauCeti.kuratowskiEmbedding x₀ x) (TauCeti.kuratowskiEmbedding x₀ y)) :
    dist (TauCeti.kuratowskiEmbedding x₀ x) f ≤ t / 2 ∨
      dist (TauCeti.kuratowskiEmbedding x₀ y) f ≤ t / 2 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hf
  let Φ := TauCeti.kuratowskiEmbedding x₀
  have hd_left : dist (Φ x) (a • Φ x + b • Φ y) = b * dist x y :=
    dist_kuratowski_affine_left hb hab
  have hd_right : dist (Φ y) (a • Φ x + b • Φ y) = a * dist x y := by
    rw [add_comm (a • Φ x) (b • Φ y), dist_kuratowski_affine_left ha (add_comm a b ▸ hab),
      dist_comm]
  by_cases hb_half : b ≤ 1 / 2
  · left
    rw [hd_left]
    exact (mul_le_mul_of_nonneg_left hxy hb).trans (by nlinarith [hb_half, dist_nonneg.trans hxy])
  · right
    have ha_half : a ≤ 1 / 2 := by linarith
    rw [hd_right]
    exact (mul_le_mul_of_nonneg_left hxy ha).trans (by nlinarith [ha_half, dist_nonneg.trans hxy])

/-- Gromov–Hausdorff distance bound: for every $t \ge 0$,
$\mathrm{ed}_{\mathrm{GH}}(X, D_t(X)) \le \frac{t}{2}$. -/
theorem correspondenceEGHDist_kuratowskiSegmentThickening_le (x₀ : X) {t : ℝ} (ht : 0 ≤ t) :
    correspondenceEGHDist X (kuratowskiSegmentThickening x₀ t) ≤ ENNReal.ofReal (t / 2) := by
  let Φ := TauCeti.kuratowskiEmbedding x₀
  have hΦ : Isometry Φ := TauCeti.isometry_kuratowskiEmbedding x₀
  let R : Set (X × kuratowskiSegmentThickening x₀ t) :=
    {p | dist (Φ p.1) p.2.1 ≤ t / 2}
  -- Step 1: Verify that `R` (pairs within distance `t / 2` of `Φ x`) is a correspondence.
  have hR : IsCorrespondence R := by
    refine ⟨fun x ↦ ⟨⟨Φ x, kuratowskiEmbedding_mem_kuratowskiSegmentThickening x₀ x t⟩, ?_⟩,
      fun q ↦ ?_⟩
    · change dist (Φ x) (Φ x) ≤ t / 2
      rw [dist_self]
      linarith
    · obtain ⟨x, y, hxy, hf⟩ := (mem_kuratowskiSegmentThickening_iff_of_nonneg ht).mp q.2
      rcases exists_dist_kuratowski_le_half_of_mem_segment hxy hf with hx | hy
      · exact ⟨x, hx⟩
      · exact ⟨y, hy⟩
  -- Step 2: Bound the extended distortion of `R` by `t`, yielding `ed_GH ≤ t / 2`.
  have hed : edistortion R ≤ ENNReal.ofReal t := by
    refine edistortion_le_iff.mpr fun ⟨x, q⟩ hxq ⟨x', q'⟩ hxq' ↦ ?_
    change dist (Φ x) q.1 ≤ t / 2 at hxq
    change dist (Φ x') q'.1 ≤ t / 2 at hxq'
    have htri := dist_triangle4 (Φ x) q.1 q'.1 (Φ x')
    have htri' := dist_triangle4 q.1 (Φ x) (Φ x') q'.1
    have hsub : |dist x x' - dist q q'| ≤ t := by
      rw [← hΦ.dist_eq x x', Subtype.dist_eq, abs_sub_le_iff]
      constructor <;> linarith [htri, htri', dist_comm q'.1 (Φ x'), dist_comm q.1 (Φ x)]
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal hsub
  rw [correspondenceEGHDist_def, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  exact ENNReal.div_le_div_right ((iInf₂_le R hR).trans hed) 2

/-- For every $t \ge 0$, `kuratowskiSegmentThickening x₀ t` lies at finite Gromov–Hausdorff
distance from `X`. -/
theorem correspondenceEGHDist_kuratowskiSegmentThickening_lt_top (x₀ : X) {t : ℝ} (ht : 0 ≤ t) :
    correspondenceEGHDist X (kuratowskiSegmentThickening x₀ t) < ⊤ :=
  (correspondenceEGHDist_kuratowskiSegmentThickening_le x₀ ht).trans_lt ENNReal.ofReal_lt_top

end KuratowskiThickening

/-! ### Sharpness of Strict Inequality $\mathrm{diam}\,\mathbf{U}(X) < c$ -/

section StrictDiamSharpness

/-- Subset $\{0\} \cup (1, 2] \subseteq \mathbb{R}$ showing necessity of strict inequality
$\mathrm{diam}\,\mathbf{U}(X) < c$ in `pathConnectedSpace_kuratowskiSegmentThickening`. -/
@[expose] def strictDiamBoundarySet : Set ℝ := ({0} : Set ℝ) ∪ Set.Ioc 1 2

/-- Equational unfolding of `Metric.strictDiamBoundarySet`. -/
theorem strictDiamBoundarySet_def :
    strictDiamBoundarySet = ({0} : Set ℝ) ∪ Set.Ioc 1 2 := rfl

private lemma mem_strictDiamBoundarySet_zero : (0 : ℝ) ∈ strictDiamBoundarySet :=
  Or.inl rfl

private lemma mem_strictDiamBoundarySet_Ioc {a : ℝ} (ha : a ∈ Set.Ioc (1 : ℝ) 2) :
    a ∈ strictDiamBoundarySet :=
  Or.inr ha

private lemma chainUltraDist_strictDiamBoundarySet_Ioc {a b : ℝ}
    (ha : a ∈ Set.Ioc (1 : ℝ) 2) (hb : b ∈ Set.Ioc (1 : ℝ) 2) :
    chainUltraDist (⟨a, mem_strictDiamBoundarySet_Ioc ha⟩ : strictDiamBoundarySet)
      ⟨b, mem_strictDiamBoundarySet_Ioc hb⟩ = 0 := by
  have hpc_set : IsPathConnected (Set.Ioc (1 : ℝ) 2) :=
    (convex_Ioc (1 : ℝ) 2).isPathConnected ⟨3 / 2, by norm_num, by norm_num⟩
  have hpc : PathConnectedSpace (Set.Ioc (1 : ℝ) 2) :=
    isPathConnected_iff_pathConnectedSpace.mp hpc_set
  have hzero := isDottedConnected_iff_chainUltraDist_eq_zero.mp
    (@isDottedConnected_of_pathConnectedSpace (Set.Ioc (1 : ℝ) 2) _ hpc) ⟨a, ha⟩ ⟨b, hb⟩
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (chainUltraDist_nonneg _ _)
  obtain ⟨k, c, h0, hlast, hc⟩ := exists_chain_lt_of_chainUltraDist_lt (hzero ▸ hε)
  let c' : Fin (k + 2) → strictDiamBoundarySet :=
    fun i ↦ ⟨(c i).1, mem_strictDiamBoundarySet_Ioc (c i).2⟩
  have hc'0 : c' 0 = ⟨a, mem_strictDiamBoundarySet_Ioc ha⟩ :=
    Subtype.ext (congrArg (Subtype.val : Set.Ioc (1 : ℝ) 2 → ℝ) h0)
  have hc'last : c' (Fin.last (k + 1)) = ⟨b, mem_strictDiamBoundarySet_Ioc hb⟩ :=
    Subtype.ext (congrArg (Subtype.val : Set.Ioc (1 : ℝ) 2 → ℝ) hlast)
  have hmax : chainMaxStep c' ≤ chainMaxStep c := chainMaxStep_le_iff.mpr fun i ↦
    dist_step_le_chainMaxStep c i
  simpa only [zero_add] using (chainUltraDist_le_of_chain hc'0 hc'last).trans_lt (hmax.trans_lt hc)

private lemma chainUltraDist_strictDiamBoundarySet_zero_Ioc {b : ℝ}
    (hb : b ∈ Set.Ioc (1 : ℝ) 2) :
    chainUltraDist (⟨0, mem_strictDiamBoundarySet_zero⟩ : strictDiamBoundarySet)
      ⟨b, mem_strictDiamBoundarySet_Ioc hb⟩ = 1 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ : ℝ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
    have ha_mem : 1 + δ ∈ Set.Ioc (1 : ℝ) 2 := ⟨by linarith, by linarith [min_le_right (ε / 2) 1]⟩
    let p0 : strictDiamBoundarySet := ⟨0, mem_strictDiamBoundarySet_zero⟩
    let pa : strictDiamBoundarySet := ⟨1 + δ, mem_strictDiamBoundarySet_Ioc ha_mem⟩
    let pb : strictDiamBoundarySet := ⟨b, mem_strictDiamBoundarySet_Ioc hb⟩
    have h1 := chainUltraDist_le_max p0 pa pb
    have hpa_pb : chainUltraDist pa pb = 0 :=
      chainUltraDist_strictDiamBoundarySet_Ioc ha_mem hb
    have h0a : chainUltraDist p0 pa ≤ 1 + δ :=
      (chainUltraDist_le_dist p0 pa).trans_eq (by
        rw [Subtype.dist_eq, Real.dist_eq]
        dsimp only [p0, pa]
        rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)])
    rw [hpa_pb] at h1
    exact (h1.trans (max_le h0a (by linarith [chainUltraDist_nonneg p0 pa]))).trans_lt
      (by linarith [min_le_left (ε / 2) 1])
  · by_contra hlt
    push Not at hlt
    obtain ⟨k, c, h0, hlast, hc⟩ := exists_chain_lt_of_chainUltraDist_lt hlt
    suffices hjump : ∃ i : Fin (k + 1), (c i.castSucc).1 = 0 ∧ (c i.succ).1 ∈ Set.Ioc (1 : ℝ) 2 by
      obtain ⟨i, hi0, hi1⟩ := hjump
      have hd : 1 < dist (c i.castSucc) (c i.succ) := by
        rw [Subtype.dist_eq, Real.dist_eq, hi0, zero_sub, abs_neg,
          abs_of_pos (by linarith [hi1.1])]
        exact hi1.1
      exact lt_irrefl 1 (hd.trans ((dist_step_le_chainMaxStep c i).trans_lt hc))
    by_contra hnone
    push Not at hnone
    have hall : ∀ j : Fin (k + 2), (c j).1 ∉ Set.Ioc (1 : ℝ) 2 := by
      refine Fin.induction ?_ ?_
      · rw [h0]
        intro hc0
        linarith [hc0.1]
      · intro i hi hsucc
        have hic0 : (c i.castSucc).1 = 0 := by
          rcases (c i.castSucc).2 with hzero | hIoc
          · simpa using hzero
          · exact False.elim (hi hIoc)
        exact hnone i hic0 hsucc
    exact hall (Fin.last (k + 1)) (by simpa [hlast] using hb)

/-- The ultrametrization of `{0} ∪ (1, 2]` has extended diameter `1`. -/
theorem ediam_ultrametrization_strictDiamBoundarySet :
    ediam (Set.univ : Set (Ultrametrization strictDiamBoundarySet)) = 1 := by
  refine le_antisymm (ediam_le fun q₁ _ q₂ _ ↦ ?_) ?_
  · obtain ⟨x, rfl⟩ := Ultrametrization.surjective_mk q₁
    obtain ⟨y, rfl⟩ := Ultrametrization.surjective_mk q₂
    rw [edist_dist, Ultrametrization.dist_mk]
    have hle : chainUltraDist x y ≤ 1 := by
      rcases x.2 with hx0 | hxI <;> rcases y.2 with hy0 | hyI
      · have hxy : x = y := Subtype.ext (by simp [Set.mem_singleton_iff.mp hx0,
          Set.mem_singleton_iff.mp hy0])
        rw [hxy, chainUltraDist_self]
        exact zero_le_one
      · have hx : x = ⟨0, mem_strictDiamBoundarySet_zero⟩ := Subtype.ext (by simpa using hx0)
        rw [hx, chainUltraDist_strictDiamBoundarySet_zero_Ioc hyI]
      · have hy : y = ⟨0, mem_strictDiamBoundarySet_zero⟩ := Subtype.ext (by simpa using hy0)
        rw [chainUltraDist_comm, hy, chainUltraDist_strictDiamBoundarySet_zero_Ioc hxI]
      · rw [chainUltraDist_strictDiamBoundarySet_Ioc hxI hyI]
        exact zero_le_one
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_one
  · let p0 := Ultrametrization.mk (⟨0, mem_strictDiamBoundarySet_zero⟩ : strictDiamBoundarySet)
    let p2 := Ultrametrization.mk (⟨2, mem_strictDiamBoundarySet_Ioc
      ⟨by norm_num, by norm_num⟩⟩ : strictDiamBoundarySet)
    have hdist : dist p0 p2 = 1 := by
      rw [Ultrametrization.dist_mk, chainUltraDist_strictDiamBoundarySet_zero_Ioc
        ⟨by norm_num, by norm_num⟩]
    simpa [edist_dist, hdist] using edist_le_ediam_of_mem (Set.mem_univ p0) (Set.mem_univ p2)

/-- The ultrametrization of `{0} ∪ (1, 2]` has diameter `1`. -/
theorem diam_ultrametrization_strictDiamBoundarySet :
    diam (Set.univ : Set (Ultrametrization strictDiamBoundarySet)) = 1 := by
  rw [Metric.diam, ediam_ultrametrization_strictDiamBoundarySet, ENNReal.toReal_one]

/-- At the threshold $c = \mathrm{diam}\,\mathbf{U}(\{0\} \cup (1, 2]) = 1$, the Kuratowski
segment thickening $D_1(\{0\} \cup (1, 2])$ is not path-connected because $\Phi(0)$ is isolated. -/
theorem not_pathConnectedSpace_kuratowskiSegmentThickening_strictDiamBoundarySet :
    ¬ PathConnectedSpace
      (kuratowskiSegmentThickening (⟨0, Or.inl rfl⟩ : strictDiamBoundarySet) 1) := by
  let s0 : strictDiamBoundarySet := ⟨0, mem_strictDiamBoundarySet_zero⟩
  let s2 : strictDiamBoundarySet :=
    ⟨2, mem_strictDiamBoundarySet_Ioc ⟨by norm_num, by norm_num⟩⟩
  let Φ := TauCeti.kuratowskiEmbedding s0
  let p0 : kuratowskiSegmentThickening s0 1 :=
    ⟨Φ s0, kuratowskiEmbedding_mem_kuratowskiSegmentThickening s0 s0 1⟩
  let p2 : kuratowskiSegmentThickening s0 1 :=
    ⟨Φ s2, kuratowskiEmbedding_mem_kuratowskiSegmentThickening s0 s2 1⟩
  -- Step 1: Show every `q` in `kuratowskiSegmentThickening s0 1` is `p0` or has `1 < dist p0 q`.
  have hisol : ∀ q : kuratowskiSegmentThickening s0 1, q = p0 ∨ 1 < dist p0 q := fun q ↦ by
    obtain ⟨x, y, hxy, a, b, ha, hb, hab, hq⟩ :=
      (mem_kuratowskiSegmentThickening_iff_of_nonneg zero_le_one).mp q.2
    have hIoc_of_zero_ne : ∀ {u v : strictDiamBoundarySet}, dist u v ≤ 1 → u.1 = 0 →
        v.1 = 0 := fun {u v} huv hu0 ↦ by
      rcases v.2 with hv0 | hvI
      · simpa using hv0
      · exfalso
        rw [Subtype.dist_eq, Real.dist_eq, hu0, zero_sub, abs_neg,
          abs_of_pos (by linarith [hvI.1])] at huv
        linarith [hvI.1]
    rcases x.2 with hx0 | hxI <;> rcases y.2 with hy0 | hyI
    · have hx : x = s0 := Subtype.ext (by simpa using hx0)
      have hy : y = s0 := Subtype.ext (by simpa using hy0)
      left
      ext1
      rw [← hq, hx, hy, ← add_smul, hab, one_smul]
    · exact False.elim (by linarith [hyI.1, hIoc_of_zero_ne hxy (by simpa using hx0)])
    · have hy0' : y.1 = 0 := by simpa using hy0
      have hx0' : x.1 = 0 := hIoc_of_zero_ne (by simpa only [dist_comm] using hxy) hy0'
      exact False.elim (by linarith [hxI.1, hx0'])
    · right
      have hmin : 1 < a * x.1 + b * y.1 := by
        by_cases ha0 : a = 0
        · have hb1 : b = 1 := by linarith
          rw [ha0, hb1, zero_mul, zero_add, one_mul]
          exact hyI.1
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          nlinarith [hxI.1, hyI.1, hb, hab]
      have heval : q.1 s0 = a * x.1 + b * y.1 := by
        rw [← hq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        simp only [TauCeti.kuratowskiEmbedding_apply, dist_self, sub_zero,
          Subtype.dist_eq, Real.dist_eq, s0]
        rw [abs_of_pos (by linarith [hxI.1]), abs_of_pos (by linarith [hyI.1])]
      have hp0_eval : Φ s0 s0 = 0 := by
        simp [Φ, TauCeti.kuratowskiEmbedding_apply]
      have hdist_coe := BoundedContinuousFunction.dist_coe_le_dist
        (f := Φ s0) (g := q.1) s0
      rw [hp0_eval, heval, Real.dist_eq, zero_sub, abs_neg,
        abs_of_pos (by linarith)] at hdist_coe
      exact hmin.trans_le hdist_coe
  -- Step 2: Any path `γ` from `p0` to `p2` pulls `{p0}` back to a nontrivial clopen set in `I`.
  intro hpc
  obtain ⟨γ⟩ := hpc.joined p0 p2
  let S₀ : Set unitInterval := γ ⁻¹' {p0}
  have hS₀_closed : IsClosed S₀ := isClosed_singleton.preimage γ.continuous
  have hS₀_eq_ball : S₀ = γ ⁻¹' Metric.ball p0 1 := by
    ext t
    simp only [S₀, Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_ball]
    refine ⟨fun ht ↦ by rw [ht, dist_self]; exact zero_lt_one, fun ht ↦ ?_⟩
    rcases hisol (γ t) with h | h
    · exact h
    · exact False.elim (lt_asymm ht (dist_comm (γ t) p0 ▸ h))
  have hS₀_open : IsOpen S₀ := hS₀_eq_ball ▸ Metric.isOpen_ball.preimage γ.continuous
  have h0_mem : (0 : unitInterval) ∈ S₀ := by simp [S₀]
  have h1_nmem : (1 : unitInterval) ∉ S₀ := by
    simp only [S₀, Set.mem_preimage, Path.target, Set.mem_singleton_iff]
    intro hp_eq
    have heq : (Φ s2) s0 = (Φ s0) s0 := congrArg (fun f : kuratowskiSegmentThickening s0 1 ↦
      f.1 s0) hp_eq
    have hs2_eval : (Φ s2) s0 = 2 := by
      simp only [Φ, s0, s2, TauCeti.kuratowskiEmbedding_apply, dist_self, sub_zero,
        Subtype.dist_eq, Real.dist_eq]
      norm_num
    have hs0_eval : (Φ s0) s0 = 0 := by
      simp [Φ, s0, TauCeti.kuratowskiEmbedding_apply]
    linarith
  have hclopen : S₀ = ∅ ∨ S₀ = Set.univ := isClopen_iff.mp ⟨hS₀_closed, hS₀_open⟩
  rcases hclopen with hempty | huniv
  · exact (Set.eq_empty_iff_forall_notMem.mp hempty 0) h0_mem
  · exact h1_nmem (huniv ▸ Set.mem_univ (1 : unitInterval))

end StrictDiamSharpness

/-! ### Bounded Ultrametricity and Unbounded Cloud Obstruction -/

section CloudObstruction

private lemma nonempty_of_correspondenceEGHDist_lt_top_right {B : Type*} {A : Type*}
    [PseudoMetricSpace B] [PseudoMetricSpace A] [Nonempty A]
    (hBA : correspondenceEGHDist B A < ⊤) : Nonempty B := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have htop : (⨅ (R : Set (B × A)) (_ : IsCorrespondence R), edistortion R) = ⊤ :=
    iInf_eq_top.mpr fun R ↦ iInf_eq_top.mpr fun hR ↦
      False.elim (hne.false (hR.nonempty_iff.mpr ‹Nonempty A›).some)
  rw [correspondenceEGHDist_def, htop, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top] at hBA
  exact lt_irrefl ⊤ hBA

/-- If a space `B` lies at finite Gromov–Hausdorff distance from a nonempty dotted connected space
`A`, then `Ultrametrization B` is a bounded metric space. -/
theorem boundedSpace_ultrametrization_of_correspondenceEGHDist_lt_top_of_isDottedConnected
    {B : Type u} {A : Type v} [PseudoMetricSpace B] [PseudoMetricSpace A] [Nonempty A]
    [IsDottedConnected A] (hBA : correspondenceEGHDist B A < ⊤) :
    BoundedSpace (Ultrametrization B) := by
  let _ : Nonempty B := nonempty_of_correspondenceEGHDist_lt_top_right hBA
  have hU_lt : correspondenceEGHDist (Ultrametrization B) PUnit.{1} < ⊤ := by
    calc
      correspondenceEGHDist (Ultrametrization B) PUnit.{1}
        = correspondenceEGHDist (Ultrametrization B) (Ultrametrization A) :=
            correspondenceEGHDist_eq_of_zero_right (by
              rw [correspondenceEGHDist_comm]
              exact correspondenceEGHDist_ultrametrization_punit_of_isDottedConnected)
      _ ≤ correspondenceEGHDist B A := correspondenceEGHDist_ultrametrization_le
      _ < ⊤ := hBA
  exact correspondenceEGHDist_punit_lt_top_iff.mp hU_lt

/-- If `B : Type u` lies at finite Gromov–Hausdorff distance from a nonempty dotted connected space
`A`, then `Ultrametrization B` lies at finite distance from `ULift.{u, u} PUnit.{u + 1}`. -/
theorem correspondenceEGHDist_ultrametrization_punit_lt_top_of_lt_top_of_isDottedConnected
    {B : Type u} {A : Type v} [PseudoMetricSpace B] [PseudoMetricSpace A] [Nonempty A]
    [IsDottedConnected A] (hBA : correspondenceEGHDist B A < ⊤) :
    correspondenceEGHDist (Ultrametrization B) (ULift.{u, u} PUnit.{u + 1}) < ⊤ := by
  let _ : Nonempty B := nonempty_of_correspondenceEGHDist_lt_top_right hBA
  have hbU : BoundedSpace (Ultrametrization B) :=
    boundedSpace_ultrametrization_of_correspondenceEGHDist_lt_top_of_isDottedConnected hBA
  rw [correspondenceEGHDist_ulift_right]
  exact correspondenceEGHDist_punit_lt_top_iff.mpr hbU

/-- If `Ultrametrization A` has finite extended diameter, there exists a path-connected metric
space `G : Type u` at finite Gromov–Hausdorff distance from `A`. -/
theorem exists_pathConnectedSpace_correspondenceEGHDist_lt_top_of_ediam (A : Type u)
    [MetricSpace A] [Nonempty A]
    (hdiam : ediam (Set.univ : Set (Ultrametrization A)) < ⊤) :
    ∃ (G : Type u) (_ : MetricSpace G) (_ : Nonempty G) (_ : PathConnectedSpace G),
      correspondenceEGHDist A G < ⊤ := by
  let x₀ : A := Classical.arbitrary A
  let c : ℝ := (ediam (Set.univ : Set (Ultrametrization A))).toReal + 1
  have hc_lt : ediam (Set.univ : Set (Ultrametrization A)) < ENNReal.ofReal c := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hdiam.ne,
      ENNReal.ofReal_one]
    exact ENNReal.lt_add_right hdiam.ne one_ne_zero
  have hc_nn : 0 ≤ c := by dsimp only [c]; linarith [ENNReal.toReal_nonneg (a :=
    ediam (Set.univ : Set (Ultrametrization A)))]
  have hpc : PathConnectedSpace (kuratowskiSegmentThickening x₀ c) :=
    pathConnectedSpace_kuratowskiSegmentThickening x₀ hc_lt
  exact ⟨kuratowskiSegmentThickening x₀ c, inferInstance, inferInstance, hpc,
    correspondenceEGHDist_kuratowskiSegmentThickening_lt_top x₀ hc_nn⟩

/-- If `Ultrametrization A` is bounded, there exists a path-connected metric space `G : Type u` at
finite Gromov–Hausdorff distance from `A` (realized by `kuratowskiSegmentThickening x₀ (d + 1)`).
-/
theorem exists_pathConnectedSpace_correspondenceEGHDist_lt_top (A : Type u) [MetricSpace A]
    [Nonempty A] [BoundedSpace (Ultrametrization A)] :
    ∃ (G : Type u) (_ : MetricSpace G) (_ : Nonempty G) (_ : PathConnectedSpace G),
      correspondenceEGHDist A G < ⊤ :=
  exists_pathConnectedSpace_correspondenceEGHDist_lt_top_of_ediam A
    (isBounded_iff_ediam_ne_top.mp BoundedSpace.bounded_univ).lt_top

/-- Quantitative choice in `exists_pathConnectedSpace_correspondenceEGHDist_lt_top` using the
diameter threshold `c = diam (Set.univ : Set (Ultrametrization A)) + 1`. -/
theorem exists_pathConnectedSpace_correspondenceEGHDist_lt_top_of_diam (A : Type u) [MetricSpace A]
    [Nonempty A] [BoundedSpace (Ultrametrization A)] :
    ∃ (G : Type u) (_ : MetricSpace G) (_ : Nonempty G) (_ : PathConnectedSpace G),
      correspondenceEGHDist A G ≤
        ENNReal.ofReal ((diam (Set.univ : Set (Ultrametrization A)) + 1) / 2) := by
  let x₀ : A := Classical.arbitrary A
  let c : ℝ := diam (Set.univ : Set (Ultrametrization A)) + 1
  have hc_lt : diam (Set.univ : Set (Ultrametrization A)) < c := by dsimp only [c]; linarith
  have hc_nn : 0 ≤ c := by dsimp only [c]; linarith [diam_nonneg (s :=
    (Set.univ : Set (Ultrametrization A)))]
  have hpc : PathConnectedSpace (kuratowskiSegmentThickening x₀ c) :=
    pathConnectedSpace_kuratowskiSegmentThickening_of_boundedSpace x₀ hc_lt
  exact ⟨kuratowskiSegmentThickening x₀ c, inferInstance, inferInstance, hpc,
    correspondenceEGHDist_kuratowskiSegmentThickening_le x₀ hc_nn⟩

/-- Unbounded cloud obstruction: an unbounded metric space `X₀` cannot simultaneously lie at
finite Gromov–Hausdorff distance from an ultrametric space `Y` and from a dotted connected space
`A` (across arbitrary universes). -/
theorem not_exists_isUltrametricDist_and_isDottedConnected_of_not_boundedSpace (X₀ : Type u)
    [MetricSpace X₀] [Nonempty X₀] (hX₀ : ¬ BoundedSpace X₀) :
    ¬ ∃ (Y : Type v) (_ : MetricSpace Y) (_ : Nonempty Y) (_ : IsUltrametricDist Y)
        (A : Type w) (_ : MetricSpace A) (_ : Nonempty A) (_ : IsDottedConnected A),
      correspondenceEGHDist Y X₀ < ⊤ ∧ correspondenceEGHDist A X₀ < ⊤ := by
  rintro ⟨Y, _, _, _, A, _, _, _, hYX, hAX⟩
  have hYA : correspondenceEGHDist Y A < ⊤ :=
    (correspondenceEGHDist_triangle Y X₀ A).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hYX, by rwa [correspondenceEGHDist_comm]⟩)
  have hbU : BoundedSpace (Ultrametrization Y) :=
    boundedSpace_ultrametrization_of_correspondenceEGHDist_lt_top_of_isDottedConnected hYA
  have hY_punit : correspondenceEGHDist Y PUnit.{1} < ⊤ := by
    rw [correspondenceEGHDist_eq_of_zero_left
      ((correspondenceEGHDist_comm _ _).trans (correspondenceEGHDist_ultrametrization_of_ultra Y))]
    exact correspondenceEGHDist_punit_lt_top_iff.mpr hbU
  have hX_punit : correspondenceEGHDist X₀ PUnit.{1} < ⊤ :=
    (correspondenceEGHDist_triangle X₀ Y PUnit.{1}).trans_lt
      (ENNReal.add_lt_top.mpr ⟨by rwa [correspondenceEGHDist_comm], hY_punit⟩)
  rw [correspondenceEGHDist_punit_lt_top_iff] at hX_punit
  exact hX₀ hX_punit

/-- Cloud-level phrasing of the unbounded cloud obstruction: if `¬ BoundedSpace X₀`, then
`GHCloud X₀` cannot contain both a class represented by an ultrametric space and a class
represented by a dotted connected space. -/
theorem GHCloud.not_exists_isUltrametricDist_and_isDottedConnected_of_not_boundedSpace
    (X₀ : Type u) [MetricSpace X₀] [Nonempty X₀] (hX₀ : ¬ BoundedSpace X₀) :
    ¬ ∃ C₁ C₂ : GHCloud X₀,
      (∃ (Y : Type u) (_ : MetricSpace Y) (_ : Nonempty Y) (_ : IsUltrametricDist Y)
          (hY : correspondenceEGHDist Y X₀ < ⊤), C₁ = GHCloud.mkOfFinite Y hY) ∧
        (∃ (A : Type u) (_ : MetricSpace A) (_ : Nonempty A) (_ : IsDottedConnected A)
            (hA : correspondenceEGHDist A X₀ < ⊤), C₂ = GHCloud.mkOfFinite A hA) := by
  rintro ⟨_, _, ⟨Y, _, _, _, hY, _⟩, ⟨A, _, _, _, hA, _⟩⟩
  exact Metric.not_exists_isUltrametricDist_and_isDottedConnected_of_not_boundedSpace X₀ hX₀
    ⟨Y, inferInstance, inferInstance, inferInstance, A, inferInstance, inferInstance, inferInstance,
      hY, hA⟩

end CloudObstruction

end Metric
