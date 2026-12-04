/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import TauCeti.LinearAlgebra.Submodule.Relation.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint

/-!
# Linear Relations and Adjoints of Bounded-Factor Compositions

This module develops linear-relation composition on `Submodule 𝕜 (E × F)` and exact adjoint
formulas for bounded-factor compositions `B T`, `T B`, and `B† T B` of closed unbounded operators
`T : H₀ →ₗ.[𝕜] H₁` over `[RCLike 𝕜]` (`ℝ` and `ℂ`):

1. **Relational composition & closability**: `Submodule.relComp`,
   `PaperLib.Submodule.IsSingleValued`, `PaperLib.Submodule.IsClosableRelation`, and closedness of
   `T B` when `T` is closed and `B` is bounded.
2. **Closedness of `B T`**: when `T` is closed and `B` is bounded, injective, with closed range,
   `B T` is closed (`PaperLib.LinearPMap.IsClosed.continuousLinearMap_pcomp`).
3. **Hilbert closed-range surjectivity criterion**: `B : H₂ →L[𝕜] H₀` is surjective if and only if
   `B†` is injective and has closed range.
4. **Adjoints of `B T`, `T B`, and `B† T B`**:
   - `(B T)† = T† B†` for any densely defined `T` and bounded `B`;
   - `(T B).graph.adjoint = ((B†).graph ★ T.graph.adjoint).topologicalClosure` as relations for
     any closed `T` and bounded `B`, with `T B` densely defined iff `B† ★ T*` is a closable
     operator, and `(T B)† = B† T†` when `T` is densely defined and `B` is surjective;
   - `(B† T B)† = B† T† B` for densely defined closed `T` and surjective bounded `B`, plus core
     transport `B⁻¹[D]` for topological isomorphisms `B`.
5. **Bounded additive perturbations**: `(T + B)† = T† + B†` and core preservation under bounded
   additive perturbations.

## Main definitions

* `PaperLib.Submodule.IsSingleValued`: a linear relation `g : Submodule R (E × F)` whose
  multivalued part is trivial.
* `PaperLib.Submodule.IsClosableRelation`: a linear relation whose topological closure is
  single-valued.

## Main results

* `PaperLib.Submodule.isSingleValued_def`, `PaperLib.Submodule.isSingleValued_iff`,
  `PaperLib.Submodule.IsSingleValued.graph_toLinearPMap`,
  `PaperLib.Submodule.isClosableRelation_def`, `PaperLib.Submodule.isClosableRelation_iff`.
* `PaperLib.ContinuousLinearMap.injective_adjoint_and_isClosed_range_iff_surjective`.
* `PaperLib.LinearPMap.graph_pcomp_eq_relComp`,
  `PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain`,
  `PaperLib.LinearPMap.pcomp_continuousLinearMap_apply`,
  `PaperLib.LinearPMap.continuousLinearMap_pcomp_domain`,
  `PaperLib.LinearPMap.continuousLinearMap_pcomp_apply`.
* `PaperLib.LinearPMap.IsClosed.pcomp_continuousLinearMap`,
  `PaperLib.LinearPMap.IsClosed.continuousLinearMap_pcomp`,
  `PaperLib.LinearPMap.adjoint_continuousLinearMap_pcomp`.
* `PaperLib.LinearPMap.IsClosed.graph_adjoint_pcomp_continuousLinearMap`,
  `PaperLib.LinearPMap.IsClosed.dense_domain_pcomp_continuousLinearMap_iff`,
  `PaperLib.LinearPMap.isClosed_pcomp_adjoint_of_surjective`,
  `PaperLib.LinearPMap.IsClosed.dense_domain_pcomp_continuousLinearMap_of_surjective`,
  `PaperLib.LinearPMap.IsClosed.adjoint_pcomp_continuousLinearMap_of_surjective`,
  `PaperLib.LinearPMap.IsClosed.adjoint_adjoint_pcomp_comp`,
  `PaperLib.LinearPMap.HasCore.comap_of_continuousLinearEquiv`.
* `PaperLib.LinearPMap.adjoint_add_continuousLinearMap`,
  `PaperLib.LinearPMap.HasCore.add_continuousLinearMap`.

## References

* R. F. Arens, *Operational calculus of linear relations*, Pacific Journal of Mathematics 11
  (1961), 9–23, DOI `10.2140/pjm.1961.11.9`.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Graduate Texts in Mathematics, vol. 68,
  Springer, 1980.
-/

public section

noncomputable section

open Topology
open scoped InnerProductSpace LinearPMap

namespace PaperLib.Submodule

open _root_.Submodule

section Relations

variable {R E F : Type*} [Semiring R] [AddCommGroup E] [Module R E] [AddCommGroup F]
  [Module R F]

/-- A linear relation `g : Submodule R (E × F)` is **single-valued** (the graph of a partial
linear map) if `(0, y) ∈ g` implies `y = 0`. -/
def IsSingleValued (g : Submodule R (E × F)) : Prop :=
  ∀ y : F, ((0 : E), y) ∈ g → y = 0

/-- Definitional unfolding of `PaperLib.Submodule.IsSingleValued`. -/
theorem isSingleValued_def (g : Submodule R (E × F)) :
    IsSingleValued g ↔ ∀ y : F, ((0 : E), y) ∈ g → y = 0 := Iff.rfl

/-- Characterization of `PaperLib.Submodule.IsSingleValued`. -/
theorem isSingleValued_iff (g : Submodule R (E × F)) :
    IsSingleValued g ↔ ∀ y : F, ((0 : E), y) ∈ g → y = 0 := Iff.rfl

end Relations

section RelationsRing

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Graph recovery for single-valued linear relations converted via `Submodule.toLinearPMap`. -/
theorem IsSingleValued.graph_toLinearPMap {g : Submodule R (E × F)} (hg : IsSingleValued g) :
    g.toLinearPMap.graph = g :=
  g.toLinearPMap_graph_eq fun _ hx hx0 ↦ hg _ (hx0 ▸ hx)

end RelationsRing

section RelationsTopological

variable {R E F : Type*} [Semiring R] [AddCommGroup E] [Module R E] [AddCommGroup F]
  [Module R F]

/-- A linear relation `g : Submodule R (E × F)` is a **closable operator** if its topological
closure `g.topologicalClosure` is single-valued. -/
def IsClosableRelation [TopologicalSpace E] [TopologicalSpace F]
    [ContinuousAdd E] [ContinuousAdd F]
    [ContinuousConstSMul R E] [ContinuousConstSMul R F]
    (g : Submodule R (E × F)) : Prop :=
  IsSingleValued g.topologicalClosure

/-- Definitional unfolding of `PaperLib.Submodule.IsClosableRelation`. -/
theorem isClosableRelation_def [TopologicalSpace E] [TopologicalSpace F]
    [ContinuousAdd E] [ContinuousAdd F]
    [ContinuousConstSMul R E] [ContinuousConstSMul R F]
    (g : Submodule R (E × F)) :
    IsClosableRelation g ↔ IsSingleValued g.topologicalClosure := Iff.rfl

/-- Characterization of `PaperLib.Submodule.IsClosableRelation`. -/
theorem isClosableRelation_iff [TopologicalSpace E] [TopologicalSpace F]
    [ContinuousAdd E] [ContinuousAdd F]
    [ContinuousConstSMul R E] [ContinuousConstSMul R F]
    (g : Submodule R (E × F)) :
    IsClosableRelation g ↔ ∀ y : F, ((0 : E), y) ∈ g.topologicalClosure → y = 0 := Iff.rfl

end RelationsTopological

end PaperLib.Submodule

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section SurjectivityCriterion

variable {𝕜 H₀ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- **Hilbert closed-range surjectivity criterion.** A bounded linear operator
`B : H₂ →L[𝕜] H₀` between Hilbert spaces is surjective if and only if its adjoint `B†` is injective
and has closed range. -/
theorem injective_adjoint_and_isClosed_range_iff_surjective (B : H₂ →L[𝕜] H₀) :
    (Function.Injective B.adjoint ∧
        _root_.IsClosed (LinearMap.range B.adjoint.toLinearMap : Set H₂)) ↔
      Function.Surjective B := by
  constructor
  · rintro ⟨hinj, hcl⟩ y
    let K : Submodule 𝕜 H₂ := LinearMap.range B.adjoint.toLinearMap
    have : CompleteSpace K := hcl.completeSpace_coe
    let S : H₀ →L[𝕜] K := B.adjoint.codRestrict K fun x ↦ ⟨x, rfl⟩
    have hSker : LinearMap.ker (S : H₀ →ₗ[𝕜] K) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro a b hab
      exact hinj (congrArg Subtype.val hab)
    have hSran : LinearMap.range (S : H₀ →ₗ[𝕜] K) = ⊤ := by
      rw [LinearMap.range_eq_top]
      rintro ⟨z, a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
    let e : H₀ ≃L[𝕜] K := ContinuousLinearEquiv.ofBijective S hSker hSran
    let k : K := (e.symm.toContinuousLinearMap).adjoint y
    refine ⟨(k : H₂), ?_⟩
    apply ext_inner_left 𝕜
    intro w
    have hew : (e w : H₂) = B.adjoint w := by
      change (S w : H₂) = B.adjoint w
      rfl
    calc ⟪w, B (k : H₂)⟫_𝕜 = ⟪B.adjoint w, (k : H₂)⟫_𝕜 := by rw [B.adjoint_inner_left]
      _ = ⟪e w, k⟫_𝕜 := by rw [← hew]; rfl
      _ = ⟪e.symm (e w), y⟫_𝕜 := by
          dsimp only [k]
          exact _root_.ContinuousLinearMap.adjoint_inner_right
            (e.symm.toContinuousLinearMap) (e w) y
      _ = ⟪w, y⟫_𝕜 := by rw [e.symm_apply_apply]
  · intro hsurj
    have hopen : IsOpenMap B := B.isOpenMap hsurj
    have hmem0 : (0 : H₀) ∈ B '' Metric.ball (0 : H₂) 1 :=
      ⟨0, Metric.mem_ball_self zero_lt_one, B.map_zero⟩
    obtain ⟨r, hr, hrsub⟩ :=
      Metric.isOpen_iff.mp (hopen _ Metric.isOpen_ball) 0 hmem0
    have hanti : AntilipschitzWith ⟨2 / r, by positivity⟩ B.adjoint := by
      refine B.adjoint.antilipschitz_of_bound (K := ⟨2 / r, by positivity⟩) fun w ↦ ?_
      by_cases hw : w = 0
      · simp [hw]
      · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let c₀ : ℝ := r / (2 * ‖w‖)
        let w₀ : H₀ := (c₀ : 𝕜) • w
        have hc₀ : 0 < c₀ := div_pos hr (by positivity)
        have hw₀ball : w₀ ∈ Metric.ball (0 : H₀) r := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, RCLike.norm_ofReal, abs_of_pos hc₀]
          dsimp only [c₀]
          calc r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp [hwpos.ne']
            _ < r := half_lt_self hr
        obtain ⟨x₀, hx₀ball, hx₀eq⟩ := hrsub hw₀ball
        have hx₀norm : ‖x₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx₀ball
        let c₁ : ℝ := 2 * ‖w‖ / r
        let x : H₂ := (c₁ : 𝕜) • x₀
        have hc₁ : 0 < c₁ := div_pos (by positivity) hr
        have hBx : B x = w := by
          simp only [x, w₀] at hx₀eq ⊢
          rw [B.map_smul, hx₀eq, smul_smul, ← RCLike.ofReal_mul]
          have hmul : c₁ * c₀ = 1 := by
            dsimp only [c₁, c₀]
            field_simp [hr.ne', hwpos.ne']
          rw [hmul, RCLike.ofReal_one, one_smul]
        have hxnorm : ‖x‖ ≤ (2 / r) * ‖w‖ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hc₁]
          dsimp only [c₁]
          calc (2 * ‖w‖ / r) * ‖x₀‖ ≤ (2 * ‖w‖ / r) * 1 := by gcongr
            _ = (2 / r) * ‖w‖ := by ring
        have hsq : ‖w‖ * ‖w‖ ≤ ((2 / r) * ‖B.adjoint w‖) * ‖w‖ := by
          calc ‖w‖ * ‖w‖ = ‖w‖ ^ 2 := (sq _).symm
            _ = RCLike.re ⟪w, B x⟫_𝕜 := by
                rw [hBx, @InnerProductSpace.norm_sq_eq_re_inner 𝕜 H₀]
            _ = RCLike.re ⟪B.adjoint w, x⟫_𝕜 := by rw [B.adjoint_inner_left]
            _ ≤ ‖⟪B.adjoint w, x⟫_𝕜‖ := RCLike.re_le_norm _
            _ ≤ ‖B.adjoint w‖ * ‖x‖ := norm_inner_le_norm _ _
            _ ≤ ‖B.adjoint w‖ * ((2 / r) * ‖w‖) := by gcongr
            _ = ((2 / r) * ‖B.adjoint w‖) * ‖w‖ := by ring
        exact le_of_mul_le_mul_right hsq hwpos
    refine ⟨hanti.injective, ?_⟩
    simpa only [LinearMap.coe_range, _root_.ContinuousLinearMap.coe_coe] using
      hanti.isClosed_range B.adjoint.uniformContinuous

end SurjectivityCriterion

end PaperLib.ContinuousLinearMap

namespace PaperLib.LinearPMap

open _root_.LinearPMap

section GraphRelComp

variable {R E F G : Type*} [Ring R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]

/-- The graph of `pcomp g f` equals the relational composition `f.graph.relComp g.graph`. -/
theorem graph_pcomp_eq_relComp (g : F →ₗ.[R] G) (f : E →ₗ.[R] F) :
    (pcomp g f).graph = f.graph.relComp g.graph := by
  ext ⟨x, z⟩
  rw [Submodule.mem_relComp]
  exact mem_graph_pcomp

end GraphRelComp

section BoundedFactorOperations

variable {𝕜 H₀ H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Domain characterization for `pcomp T (B.toLinearMap.toPMap ⊤)`. -/
theorem mem_pcomp_continuousLinearMap_domain (T : H₀ →ₗ.[𝕜] H₁) (B : H₂ →L[𝕜] H₀) (x : H₂) :
    x ∈ (pcomp T ((B : H₂ →ₗ[𝕜] H₀).toPMap ⊤)).domain ↔ B x ∈ T.domain := by
  rw [mem_pcomp_domain]
  simp only [LinearMap.toPMap_domain, Submodule.mem_top, exists_true_left,
    LinearMap.toPMap_apply, ContinuousLinearMap.coe_coe]

/-- Evaluation of `pcomp T (B.toLinearMap.toPMap ⊤)` on a domain vector. -/
theorem pcomp_continuousLinearMap_apply (T : H₀ →ₗ.[𝕜] H₁) (B : H₂ →L[𝕜] H₀)
    (x : (pcomp T ((B : H₂ →ₗ[𝕜] H₀).toPMap ⊤)).domain) :
    pcomp T ((B : H₂ →ₗ[𝕜] H₀).toPMap ⊤) x =
      T ⟨B x, (mem_pcomp_continuousLinearMap_domain T B x).mp x.2⟩ := by
  rw [pcomp_apply]
  rfl

/-- Domain characterization for `pcomp (B.toLinearMap.toPMap ⊤) T`. -/
@[simp]
theorem continuousLinearMap_pcomp_domain (B : H₁ →L[𝕜] H₂) (T : H₀ →ₗ.[𝕜] H₁) :
    (pcomp ((B : H₁ →ₗ[𝕜] H₂).toPMap ⊤) T).domain = T.domain := by
  ext x
  rw [mem_pcomp_domain]
  simp only [LinearMap.toPMap_domain, Submodule.mem_top]
  exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, trivial⟩⟩

/-- Evaluation of `pcomp (B.toLinearMap.toPMap ⊤) T` on a domain vector. -/
theorem continuousLinearMap_pcomp_apply (B : H₁ →L[𝕜] H₂) (T : H₀ →ₗ.[𝕜] H₁)
    (x : (pcomp ((B : H₁ →ₗ[𝕜] H₂).toPMap ⊤) T).domain) :
    pcomp ((B : H₁ →ₗ[𝕜] H₂).toPMap ⊤) T x =
      B (T ⟨x, (continuousLinearMap_pcomp_domain B T) ▸ x.2⟩) := by
  rw [pcomp_apply]
  rfl

/-- If `T` is closed and `B` is continuous, then `T B` is closed. -/
theorem IsClosed.pcomp_continuousLinearMap {T : H₀ →ₗ.[𝕜] H₁} (hT : T.IsClosed) (B : H₂ →L[𝕜] H₀) :
    (pcomp T ((B : H₂ →ₗ[𝕜] H₀).toPMap ⊤)).IsClosed := by
  have hpre : ((pcomp T ((B : H₂ →ₗ[𝕜] H₀).toPMap ⊤)).graph : Set (H₂ × H₁)) =
      (fun p : H₂ × H₁ ↦ (B p.1, p.2)) ⁻¹' (T.graph : Set (H₀ × H₁)) := by
    ext ⟨x, z⟩
    simp only [SetLike.mem_coe, mem_graph_iff, Set.mem_preimage,
      mem_pcomp_continuousLinearMap_domain, pcomp_continuousLinearMap_apply, Subtype.exists]
    constructor
    · rintro ⟨u, hu, rfl, huz⟩
      exact ⟨B u, hu, rfl, huz⟩
    · rintro ⟨v, hv, hvx, hvz⟩
      have hvx' : B x = v := hvx.symm
      exact ⟨x, hvx' ▸ hv, rfl, by
        have hsub : (⟨B x, hvx' ▸ hv⟩ : T.domain) = ⟨v, hv⟩ := Subtype.ext hvx'
        rw [hsub]; exact hvz⟩
  rw [_root_.LinearPMap.IsClosed, hpre]
  exact hT.preimage ((B.continuous.comp continuous_fst).prodMk continuous_snd)

/-- **Closedness of `B T`.** If `T` is closed and `B : H₁ →L[𝕜] H₂` is injective with closed range
between complete spaces, then `B T` is closed. -/
theorem IsClosed.continuousLinearMap_pcomp [CompleteSpace H₁] [CompleteSpace H₂]
    {T : H₀ →ₗ.[𝕜] H₁} (hT : T.IsClosed) {B : H₁ →L[𝕜] H₂} (hinj : Function.Injective B)
    (hcl : _root_.IsClosed (LinearMap.range B.toLinearMap : Set H₂)) :
    (pcomp ((B : H₁ →ₗ[𝕜] H₂).toPMap ⊤) T).IsClosed := by
  let K : Submodule 𝕜 H₂ := LinearMap.range B.toLinearMap
  have : CompleteSpace K := hcl.completeSpace_coe
  let B' : H₁ →L[𝕜] K := B.codRestrict K fun y ↦ ⟨y, rfl⟩
  have hB'ker : LinearMap.ker (B' : H₁ →ₗ[𝕜] K) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    exact hinj (congrArg Subtype.val hxy)
  have hB'ran : LinearMap.range (B' : H₁ →ₗ[𝕜] K) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨z, y, hy⟩
    exact ⟨y, Subtype.ext hy⟩
  let e : H₁ ≃L[𝕜] K := ContinuousLinearEquiv.ofBijective B' hB'ker hB'ran
  let φ : H₀ × H₁ → H₀ × H₂ := Prod.map _root_.id (Subtype.val ∘ e)
  have hφ : Topology.IsClosedEmbedding φ :=
    .prodMap .id (hcl.isClosedEmbedding_subtypeVal.comp e.toHomeomorph.isClosedEmbedding)
  have himg : φ '' (T.graph : Set (H₀ × H₁)) =
      ((pcomp ((B : H₁ →ₗ[𝕜] H₂).toPMap ⊤) T).graph : Set (H₀ × H₂)) := by
    ext ⟨x, z⟩
    simp only [Set.mem_image, SetLike.mem_coe, mem_graph_iff, continuousLinearMap_pcomp_apply,
      Subtype.exists]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨u, hu, rfl, rfl⟩, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      refine ⟨u, (continuousLinearMap_pcomp_domain B T).symm ▸ hu, rfl, ?_⟩
      change B (T ⟨u, hu⟩) = (e (T ⟨u, hu⟩) : H₂)
      rfl
    · rintro ⟨u, hu, rfl, hzu⟩
      have huT : u ∈ T.domain := (continuousLinearMap_pcomp_domain B T) ▸ hu
      refine ⟨(u, T ⟨u, huT⟩), ⟨u, huT, rfl, rfl⟩, Prod.ext rfl ?_⟩
      change (e (T ⟨u, huT⟩) : H₂) = z
      exact hzu
  rw [_root_.LinearPMap.IsClosed, ← himg]
  exact hφ.isClosed_iff_image_isClosed.mp hT

/-- **Adjoint of `B T`.** For any densely defined `T : H₀ →ₗ.[𝕜] H₁` and bounded `B : H₁ →L[𝕜] H₂`
on complete Hilbert spaces, `(B T)† = T† B†` without any onto or closed-range assumption on `B`. -/
theorem adjoint_continuousLinearMap_pcomp [CompleteSpace H₀] [CompleteSpace H₁] [CompleteSpace H₂]
    {T : H₀ →ₗ.[𝕜] H₁} (hd : Dense (T.domain : Set H₀)) (B : H₁ →L[𝕜] H₂) :
    (pcomp ((B : H₁ →ₗ[𝕜] H₂).toPMap ⊤) T)† =
      pcomp T† ((B.adjoint : H₂ →ₗ[𝕜] H₁).toPMap ⊤) := by
  have hBTdense : Dense ((pcomp ((B : H₁ →ₗ[𝕜] H₂).toPMap ⊤) T).domain : Set H₀) := by
    simpa only [continuousLinearMap_pcomp_domain] using hd
  apply eq_of_eq_graph
  rw [adjoint_graph_eq_graph_adjoint hBTdense, graph_pcomp_eq_relComp, graph_pcomp_eq_relComp,
    adjoint_graph_eq_graph_adjoint hd]
  ext ⟨z, w⟩
  rw [Submodule.mem_adjoint_iff, Submodule.mem_relComp]
  constructor
  · intro h
    refine ⟨B.adjoint z, ((B.adjoint : H₂ →ₗ[𝕜] H₁).toPMap ⊤).mem_graph ⟨z, Submodule.mem_top⟩, ?_⟩
    rw [Submodule.mem_adjoint_iff]
    rintro a b hab
    have hmem : (a, B b) ∈ T.graph.relComp ((B : H₁ →ₗ[𝕜] H₂).toPMap ⊤).graph := by
      rw [Submodule.mem_relComp]
      exact ⟨b, hab, ((B : H₁ →ₗ[𝕜] H₂).toPMap ⊤).mem_graph ⟨b, Submodule.mem_top⟩⟩
    have h0 := h a (B b) hmem
    dsimp only at h0 ⊢
    rwa [B.adjoint_inner_right]
  · rintro ⟨y, hzy, hyw⟩ a b hab
    rw [Submodule.mem_relComp] at hab
    rcases hab with ⟨c, hac, hcb⟩
    rw [mem_graph_iff] at hcb hzy
    obtain ⟨⟨c', _⟩, hc'c, hc'b⟩ := hcb
    obtain ⟨⟨z', _⟩, hz'z, hz'y⟩ := hzy
    dsimp only at hc'c hc'b hz'z hz'y ⊢
    subst hc'c; subst hz'z
    have hBzy : B.adjoint z' = y := hz'y
    have hBcb : B c' = b := hc'b
    rw [← hBcb, ← B.adjoint_inner_right, hBzy]
    exact (Submodule.mem_adjoint_iff _ _).mp hyw a c' hac

end BoundedFactorOperations

section AdjointTBAndBTB

variable {𝕜 H₀ H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- **Relational adjoint of `T B`.** For closed `T : H₀ →ₗ.[𝕜] H₁` and bounded `B : H₂ →L[𝕜] H₀`,
`(T B).graph.adjoint = ((B†).graph ★ T.graph.adjoint).topologicalClosure`. -/
theorem IsClosed.graph_adjoint_pcomp_continuousLinearMap {T : H₀ →ₗ.[𝕜] H₁} (hT : T.IsClosed)
    (B : H₂ →L[𝕜] H₀) :
    (pcomp T ((B : H₂ →ₗ[𝕜] H₀).toPMap ⊤)).graph.adjoint =
      (T.graph.adjoint.relComp ((B.adjoint : H₀ →ₗ[𝕜] H₂).toPMap ⊤).graph).topologicalClosure := by
  let R : Submodule 𝕜 (H₁ × H₂) :=
    T.graph.adjoint.relComp ((B.adjoint : H₀ →ₗ[𝕜] H₂).toPMap ⊤).graph
  have hadj : R.adjoint = (pcomp T ((B : H₂ →ₗ[𝕜] H₀).toPMap ⊤)).graph := by
    ext ⟨x, v⟩
    rw [Submodule.mem_adjoint_iff, mem_graph_iff]
    constructor
    · intro h
      have hTT : (B x, v) ∈ T.graph.adjoint.adjoint := by
        rw [Submodule.mem_adjoint_iff]
        intro y u hyu
        have hmemR : (y, B.adjoint u) ∈ R := by
          rw [Submodule.mem_relComp]
          exact ⟨u, hyu, ((B.adjoint : H₀ →ₗ[𝕜] H₂).toPMap ⊤).mem_graph ⟨u, Submodule.mem_top⟩⟩
        have h0 := h y (B.adjoint u) hmemR
        dsimp only at h0 ⊢
        rwa [B.adjoint_inner_left] at h0
      rw [Submodule.adjoint_adjoint T.graph hT.isComplete] at hTT
      obtain ⟨w, hw, hwx, hwv⟩ := Subtype.exists.mp (T.mem_graph_iff.mp hTT)
      have hwx' : B x = w := hwx.symm
      have hBx : B x ∈ T.domain := hwx' ▸ hw
      refine ⟨⟨x, (mem_pcomp_continuousLinearMap_domain T B x).mpr hBx⟩, rfl, ?_⟩
      rw [pcomp_continuousLinearMap_apply]
      have hsub : (⟨B x, hBx⟩ : T.domain) = ⟨w, hw⟩ := Subtype.ext hwx'
      rw [hsub]
      exact hwv
    · rintro ⟨⟨x', hx'⟩, rfl, rfl⟩ y w hR
      rw [Submodule.mem_relComp] at hR
      obtain ⟨u, hyu, huw⟩ := hR
      rw [mem_graph_iff] at huw
      obtain ⟨⟨u', _⟩, hu'u, hu'w⟩ := huw
      dsimp only at hu'u hu'w ⊢
      subst hu'u
      have hu'w' : B.adjoint u' = w := hu'w
      rw [← hu'w', B.adjoint_inner_left]
      have hBx : B x' ∈ T.domain := (mem_pcomp_continuousLinearMap_domain T B x').mp hx'
      have hmemT : (B x', T ⟨B x', hBx⟩) ∈ T.graph := T.mem_graph ⟨B x', hBx⟩
      have heq := (Submodule.mem_adjoint_iff _ _).mp hyu (B x') (T ⟨B x', hBx⟩) hmemT
      have heqc := congrArg (starRingEnd 𝕜) heq
      dsimp only at heqc
      rw [_root_.map_sub, inner_conj_symm, inner_conj_symm, _root_.map_zero] at heqc
      rw [pcomp_continuousLinearMap_apply]
      linear_combination -heqc
  calc (pcomp T ((B : H₂ →ₗ[𝕜] H₀).toPMap ⊤)).graph.adjoint
      = R.adjoint.adjoint := by rw [hadj]
    _ = R.topologicalClosure := Submodule.adjoint_adjoint_eq_topologicalClosure R

/-- **Closability characterization for `B† T*`.** For closed `T` and bounded `B`, `T B` is densely
defined if and only if the linear relation `B† ★ T*` is a closable operator
(`PaperLib.Submodule.IsClosableRelation`). -/
theorem IsClosed.dense_domain_pcomp_continuousLinearMap_iff {T : H₀ →ₗ.[𝕜] H₁} (hT : T.IsClosed)
    (B : H₂ →L[𝕜] H₀) :
    Dense ((pcomp T ((B : H₂ →ₗ[𝕜] H₀).toPMap ⊤)).domain : Set H₂) ↔
      PaperLib.Submodule.IsClosableRelation
        (T.graph.adjoint.relComp ((B.adjoint : H₀ →ₗ[𝕜] H₂).toPMap ⊤).graph) := by
  rw [PaperLib.Submodule.isClosableRelation_iff,
    ← IsClosed.graph_adjoint_pcomp_continuousLinearMap hT B,
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  constructor
  · intro h z hz
    refine h z ?_
    rw [Submodule.mem_orthogonal]
    intro x hx
    have h0 := (Submodule.mem_adjoint_iff _ _).mp hz x
      (T ⟨B x, (mem_pcomp_continuousLinearMap_domain T B x).mp hx⟩)
      (by simpa only [pcomp_continuousLinearMap_apply] using
        (pcomp T ((B : H₂ →ₗ[𝕜] H₀).toPMap ⊤)).mem_graph ⟨x, hx⟩)
    rw [inner_zero_right, zero_sub, neg_eq_zero] at h0
    exact h0
  · intro h z hz
    refine h z ?_
    rw [Submodule.mem_adjoint_iff]
    rintro a b hab
    rw [mem_graph_iff] at hab
    obtain ⟨x, rfl, rfl⟩ := hab
    rw [inner_zero_right, zero_sub, neg_eq_zero]
    exact (Submodule.mem_orthogonal _ z).mp hz x x.2

omit [CompleteSpace H₁] in
/-- When `T` is densely defined and `B†` is injective with closed range, `B† T†` is closed. -/
theorem isClosed_pcomp_adjoint_of_surjective {T : H₀ →ₗ.[𝕜] H₁}
    (hd : Dense (T.domain : Set H₀)) {B : H₂ →L[𝕜] H₀}
    (hinj : Function.Injective B.adjoint)
    (hcl : _root_.IsClosed (LinearMap.range B.adjoint.toLinearMap : Set H₂)) :
    (pcomp ((B.adjoint : H₀ →ₗ[𝕜] H₂).toPMap ⊤) T†).IsClosed :=
  IsClosed.continuousLinearMap_pcomp (adjoint_isClosed hd) hinj hcl

/-- When `T` is closed and densely defined and `B†` is injective with closed range (equivalently
`B` is surjective), `T B` is densely defined. -/
theorem IsClosed.dense_domain_pcomp_continuousLinearMap_of_surjective {T : H₀ →ₗ.[𝕜] H₁}
    (hT : T.IsClosed) (hd : Dense (T.domain : Set H₀)) {B : H₂ →L[𝕜] H₀}
    (hinj : Function.Injective B.adjoint)
    (hcl : _root_.IsClosed (LinearMap.range B.adjoint.toLinearMap : Set H₂)) :
    Dense ((pcomp T ((B : H₂ →ₗ[𝕜] H₀).toPMap ⊤)).domain : Set H₂) := by
  rw [IsClosed.dense_domain_pcomp_continuousLinearMap_iff hT B,
    PaperLib.Submodule.isClosableRelation_iff]
  have hcl_op : (pcomp ((B.adjoint : H₀ →ₗ[𝕜] H₂).toPMap ⊤) T†).IsClosed :=
    isClosed_pcomp_adjoint_of_surjective hd hinj hcl
  have hgraph : T.graph.adjoint.relComp ((B.adjoint : H₀ →ₗ[𝕜] H₂).toPMap ⊤).graph =
      (pcomp ((B.adjoint : H₀ →ₗ[𝕜] H₂).toPMap ⊤) T†).graph := by
    rw [graph_pcomp_eq_relComp, adjoint_graph_eq_graph_adjoint hd]
  rw [hgraph, hcl_op.submodule_topologicalClosure_eq]
  intro y hy
  obtain ⟨z, hz0, hzy⟩ := (pcomp ((B.adjoint : H₀ →ₗ[𝕜] H₂).toPMap ⊤) T†).mem_graph_iff.mp hy
  have hz : z = 0 := Subtype.ext hz0
  rw [hz, _root_.LinearPMap.map_zero] at hzy
  exact hzy.symm

/-- **Adjoint of `T B`.** If `T` is closed and densely defined and `B†` is injective with closed
range (equivalently `B` is surjective), then `(T B)† = B† T†`. -/
theorem IsClosed.adjoint_pcomp_continuousLinearMap_of_surjective {T : H₀ →ₗ.[𝕜] H₁}
    (hT : T.IsClosed) (hd : Dense (T.domain : Set H₀)) {B : H₂ →L[𝕜] H₀}
    (hinj : Function.Injective B.adjoint)
    (hcl : _root_.IsClosed (LinearMap.range B.adjoint.toLinearMap : Set H₂)) :
    (pcomp T ((B : H₂ →ₗ[𝕜] H₀).toPMap ⊤))† =
      pcomp ((B.adjoint : H₀ →ₗ[𝕜] H₂).toPMap ⊤) T† := by
  have hTBd := IsClosed.dense_domain_pcomp_continuousLinearMap_of_surjective hT hd hinj hcl
  have hcl_op := isClosed_pcomp_adjoint_of_surjective hd hinj hcl
  apply eq_of_eq_graph
  rw [adjoint_graph_eq_graph_adjoint hTBd, IsClosed.graph_adjoint_pcomp_continuousLinearMap hT B]
  have hgraph : T.graph.adjoint.relComp ((B.adjoint : H₀ →ₗ[𝕜] H₂).toPMap ⊤).graph =
      (pcomp ((B.adjoint : H₀ →ₗ[𝕜] H₂).toPMap ⊤) T†).graph := by
    rw [graph_pcomp_eq_relComp, adjoint_graph_eq_graph_adjoint hd]
  rw [hgraph, hcl_op.submodule_topologicalClosure_eq]

/-- **Adjoint of `B† T B`.** If `T : H₀ →ₗ.[𝕜] H₀` is densely defined and closed and
`B : H₀ →L[𝕜] H₀` is surjective, then `(B† T B)† = B† T† B`. -/
theorem IsClosed.adjoint_adjoint_pcomp_comp {T : H₀ →ₗ.[𝕜] H₀} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₀)) {B : H₀ →L[𝕜] H₀} (hB : Function.Surjective B) :
    (pcomp ((B.adjoint : H₀ →ₗ[𝕜] H₀).toPMap ⊤) (pcomp T ((B : H₀ →ₗ[𝕜] H₀).toPMap ⊤)))† =
      pcomp ((B.adjoint : H₀ →ₗ[𝕜] H₀).toPMap ⊤) (pcomp T† ((B : H₀ →ₗ[𝕜] H₀).toPMap ⊤)) := by
  obtain ⟨hinj, hcl⟩ :=
    (PaperLib.ContinuousLinearMap.injective_adjoint_and_isClosed_range_iff_surjective B).mpr hB
  have hBTcl : (pcomp ((B.adjoint : H₀ →ₗ[𝕜] H₀).toPMap ⊤) T).IsClosed :=
    IsClosed.continuousLinearMap_pcomp hT hinj hcl
  have hBTd : Dense ((pcomp ((B.adjoint : H₀ →ₗ[𝕜] H₀).toPMap ⊤) T).domain : Set H₀) := by
    simpa only [continuousLinearMap_pcomp_domain] using hd
  have hTadj_cl : T†.IsClosed := adjoint_isClosed hd
  have hTadj_d : Dense (T†.domain : Set H₀) := dense_adjoint_domain hT.isClosable
  have hTB_adj : (pcomp T† ((B : H₀ →ₗ[𝕜] H₀).toPMap ⊤))† =
      pcomp ((B.adjoint : H₀ →ₗ[𝕜] H₀).toPMap ⊤) T := by
    rw [IsClosed.adjoint_pcomp_continuousLinearMap_of_surjective hTadj_cl hTadj_d hinj hcl,
      hT.adjoint_adjoint hd]
  have hTB_d : Dense ((pcomp T† ((B : H₀ →ₗ[𝕜] H₀).toPMap ⊤)).domain : Set H₀) :=
    IsClosed.dense_domain_pcomp_continuousLinearMap_of_surjective hTadj_cl hTadj_d hinj hcl
  have hTB_cl : (pcomp T† ((B : H₀ →ₗ[𝕜] H₀).toPMap ⊤)).IsClosed :=
    IsClosed.pcomp_continuousLinearMap hTadj_cl B
  have hBT_adj : (pcomp ((B.adjoint : H₀ →ₗ[𝕜] H₀).toPMap ⊤) T)† =
      pcomp T† ((B : H₀ →ₗ[𝕜] H₀).toPMap ⊤) := by
    rw [← hTB_adj, hTB_cl.adjoint_adjoint hTB_d]
  have hassoc : pcomp ((B.adjoint : H₀ →ₗ[𝕜] H₀).toPMap ⊤)
      (pcomp T ((B : H₀ →ₗ[𝕜] H₀).toPMap ⊤)) =
      pcomp (pcomp ((B.adjoint : H₀ →ₗ[𝕜] H₀).toPMap ⊤) T) ((B : H₀ →ₗ[𝕜] H₀).toPMap ⊤) :=
    (pcomp_assoc _ _ _).symm
  rw [hassoc, IsClosed.adjoint_pcomp_continuousLinearMap_of_surjective hBTcl hBTd hinj hcl, hBT_adj]

/-- **Core transport under `B† T B`.** If `T : H₀ →ₗ.[𝕜] H₀` is densely defined and closed,
`B : H₀ ≃L[𝕜] H₀` is a topological isomorphism, and `D` is a core for `T`, then `D.comap B`
(`B⁻¹[D]`) is dense in `H₀` and is a core for `B† T B`. -/
theorem HasCore.comap_of_continuousLinearEquiv {T : H₀ →ₗ.[𝕜] H₀} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₀)) (B : H₀ ≃L[𝕜] H₀) {D : Submodule 𝕜 H₀}
    (hcore : T.HasCore D) :
    Dense ((D.comap (B : H₀ →ₗ[𝕜] H₀) : Submodule 𝕜 H₀) : Set H₀) ∧
      (pcomp ((B.toContinuousLinearMap.adjoint : H₀ →ₗ[𝕜] H₀).toPMap ⊤)
        (pcomp T ((B.toContinuousLinearMap : H₀ →ₗ[𝕜] H₀).toPMap ⊤))).HasCore
        (D.comap (B : H₀ →ₗ[𝕜] H₀)) := by
  let S := pcomp ((B.toContinuousLinearMap.adjoint : H₀ →ₗ[𝕜] H₀).toPMap ⊤)
    (pcomp T ((B.toContinuousLinearMap : H₀ →ₗ[𝕜] H₀).toPMap ⊤))
  have hclos : (T.domRestrict D).IsClosable := hT.isClosable.leIsClosable domRestrict_le
  have hTsubD : (T.domain : Set H₀) ⊆ _root_.closure (D : Set H₀) := by
    intro x hx
    have hmem : (x, T ⟨x, hx⟩) ∈ _root_.closure ((T.domRestrict D).graph : Set (H₀ × H₀)) := by
      have hmem0 : (x, T ⟨x, hx⟩) ∈ ((T.domRestrict D).closure.graph : Set (H₀ × H₀)) :=
        hcore.closure_eq.symm ▸ T.mem_graph ⟨x, hx⟩
      rw [← hclos.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe] at hmem0
      exact hmem0
    have himg := image_closure_subset_closure_image continuous_fst ⟨_, hmem, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨p, hp, rfl⟩
    exact (Submodule.mem_inf.mp (mem_domain_of_mem_graph hp)).1
  have hD_dense : Dense (D : Set H₀) := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro y
    rw [← closure_closure]
    exact closure_mono hTsubD (hd.closure_eq ▸ Set.mem_univ y)
  have hcomap_dense : Dense ((D.comap (B : H₀ →ₗ[𝕜] H₀) : Submodule 𝕜 H₀) : Set H₀) := by
    have heq : ((D.comap (B : H₀ →ₗ[𝕜] H₀) : Submodule 𝕜 H₀) : Set H₀) =
        B.symm.toHomeomorph '' (D : Set H₀) := by
      ext x
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_toLinearEquiv, Set.mem_image,
        ContinuousLinearEquiv.coe_toHomeomorph]
      exact ⟨fun hx ↦ ⟨B x, hx, B.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, B.apply_symm_apply]; exact hy⟩
    rw [heq]
    exact B.symm.toHomeomorph.isDenseEmbedding.dense_image.mpr hD_dense
  refine ⟨hcomap_dense, ?_⟩
  have hBadj :=
    (PaperLib.ContinuousLinearMap.injective_adjoint_and_isClosed_range_iff_surjective
      B.toContinuousLinearMap).mpr B.surjective
  have hinj : Function.Injective B.toContinuousLinearMap.adjoint := hBadj.1
  have hcl_ran : _root_.IsClosed
      (LinearMap.range B.toContinuousLinearMap.adjoint.toLinearMap : Set H₀) := hBadj.2
  have hTB_cl : (pcomp T ((B.toContinuousLinearMap : H₀ →ₗ[𝕜] H₀).toPMap ⊤)).IsClosed :=
    IsClosed.pcomp_continuousLinearMap hT B.toContinuousLinearMap
  have hS_cl : S.IsClosed := IsClosed.continuousLinearMap_pcomp hTB_cl hinj hcl_ran
  have hS_dom : D.comap (B : H₀ →ₗ[𝕜] H₀) ≤ S.domain := by
    intro x hx
    rw [Submodule.mem_comap] at hx
    change x ∈ (pcomp ((B.toContinuousLinearMap.adjoint : H₀ →ₗ[𝕜] H₀).toPMap ⊤)
      (pcomp T ((B.toContinuousLinearMap : H₀ →ₗ[𝕜] H₀).toPMap ⊤))).domain
    rw [continuousLinearMap_pcomp_domain, mem_pcomp_continuousLinearMap_domain]
    exact hcore.le_domain hx
  refine (hS_cl.hasCore_iff_graph_subset_closure hS_dom).2 ?_
  rintro ⟨x, y⟩ hxy
  obtain ⟨u, rfl, rfl⟩ := S.mem_graph_iff.mp hxy
  have hBu : B u ∈ T.domain := by
    change (B.toContinuousLinearMap : H₀ →L[𝕜] H₀) u ∈ T.domain
    simpa only [S, continuousLinearMap_pcomp_domain, mem_pcomp_continuousLinearMap_domain] using u.2
  have hcl_T : (B u, T ⟨B u, hBu⟩) ∈ _root_.closure ((T.domRestrict D).graph : Set (H₀ × H₀)) := by
    have hmem : (B u, T ⟨B u, hBu⟩) ∈ ((T.domRestrict D).closure.graph : Set (H₀ × H₀)) :=
      hcore.closure_eq.symm ▸ T.mem_graph ⟨B u, hBu⟩
    rw [← hclos.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe] at hmem
    exact hmem
  let ψ : H₀ × H₀ → H₀ × H₀ :=
    fun p ↦ (B.symm p.1, B.toContinuousLinearMap.adjoint p.2)
  have hψcont : Continuous ψ :=
    (B.symm.continuous.comp continuous_fst).prodMk
      (B.toContinuousLinearMap.adjoint.continuous.comp continuous_snd)
  have hψmap : ψ (B u, T ⟨B u, hBu⟩) = ((u : H₀), S u) := by
    simp only [ψ, B.symm_apply_apply, S, continuousLinearMap_pcomp_apply,
      pcomp_continuousLinearMap_apply]
    rfl
  rw [← hψmap]
  refine closure_mono ?_ (image_closure_subset_closure_image hψcont ⟨_, hcl_T, rfl⟩)
  rintro _ ⟨⟨a, b⟩, hab, rfl⟩
  obtain ⟨w, rfl, rfl⟩ := (T.domRestrict D).mem_graph_iff.mp hab
  have hwD : (w : H₀) ∈ D := (Submodule.mem_inf.mp w.2).1
  have hwT : (w : H₀) ∈ T.domain := (Submodule.mem_inf.mp w.2).2
  have hwComap : B.symm (w : H₀) ∈ D.comap (B : H₀ →ₗ[𝕜] H₀) := Submodule.mem_comap.mpr
    (by simpa only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
      B.apply_symm_apply] using hwD)
  have hBw' : B.symm (w : H₀) ∈ (S.domRestrict (D.comap (B : H₀ →ₗ[𝕜] H₀))).domain :=
    (domRestrict_domain S).symm ▸ Submodule.mem_inf.mpr ⟨hwComap, hS_dom hwComap⟩
  refine (S.domRestrict (D.comap (B : H₀ →ₗ[𝕜] H₀))).mem_graph_iff.mpr
    ⟨⟨B.symm (w : H₀), hBw'⟩, rfl, ?_⟩
  have hdom_eval : (S.domRestrict (D.comap (B : H₀ →ₗ[𝕜] H₀))) ⟨B.symm (w : H₀), hBw'⟩ =
      S ⟨B.symm (w : H₀), hS_dom hwComap⟩ :=
    domRestrict_apply (x := ⟨B.symm (w : H₀), Submodule.mem_inf.mpr ⟨hwComap, hS_dom hwComap⟩⟩)
      (y := ⟨B.symm (w : H₀), hS_dom hwComap⟩) rfl
  rw [hdom_eval]
  simp only [ψ, S, continuousLinearMap_pcomp_apply, pcomp_continuousLinearMap_apply]
  have hBwT : B (B.symm (w : H₀)) ∈ T.domain := by
    rw [B.apply_symm_apply]
    exact hwT
  change B.toContinuousLinearMap.adjoint (T ⟨B (B.symm (w : H₀)), hBwT⟩) =
    B.toContinuousLinearMap.adjoint ((T.domRestrict D) w)
  congr 1
  exact (T.domRestrict_apply (x := w) (y := ⟨B (B.symm (w : H₀)), hBwT⟩)
    (B.apply_symm_apply (w : H₀)).symm).symm

end AdjointTBAndBTB

section BoundedAdditive

variable {𝕜 H₀ H₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]

/-- Adjoint of an unbounded operator perturbed by a bounded operator: `(T + B)† = T† + B†`. -/
theorem adjoint_add_continuousLinearMap {T : H₀ →ₗ.[𝕜] H₁} (hd : Dense (T.domain : Set H₀))
    (B : H₀ →L[𝕜] H₁) :
    (T + ((B : H₀ →ₗ[𝕜] H₁).toPMap ⊤))† = T† + ((B.adjoint : H₁ →ₗ[𝕜] H₀).toPMap ⊤) := by
  let S : H₀ →ₗ.[𝕜] H₁ := T + ((B : H₀ →ₗ[𝕜] H₁).toPMap ⊤)
  let R : H₁ →ₗ.[𝕜] H₀ := T† + ((B.adjoint : H₁ →ₗ[𝕜] H₀).toPMap ⊤)
  have hSdom : S.domain = T.domain := by
    simp only [S, add_domain, LinearMap.toPMap_domain, inf_top_eq]
  have hRdom : R.domain = T†.domain := by
    simp only [R, add_domain, LinearMap.toPMap_domain, inf_top_eq]
  have hSdense : Dense (S.domain : Set H₀) := hSdom ▸ hd
  have hfa : S.IsFormalAdjoint R := by
    intro x y
    have hxT : (x : H₀) ∈ T.domain := (Submodule.mem_inf.mp x.2).1
    have hyT : (y : H₁) ∈ T†.domain := (Submodule.mem_inf.mp y.2).1
    change ⟪T ⟨(x : H₀), hxT⟩ + B (x : H₀), (y : H₁)⟫_𝕜 =
      ⟪(x : H₀), T† ⟨(y : H₁), hyT⟩ + B.adjoint (y : H₁)⟫_𝕜
    rw [inner_add_left, inner_add_right, (adjoint_isFormalAdjoint hd).symm ⟨(x : H₀), hxT⟩
        ⟨(y : H₁), hyT⟩,
      B.adjoint_inner_right]
  have hle : R ≤ S† := hfa.le_adjoint hSdense
  have hdom_sub : S†.domain ≤ R.domain := by
    intro y hy
    rw [hRdom, mem_adjoint_domain_iff]
    rw [mem_adjoint_domain_iff] at hy
    let ι : T.domain → S.domain := fun x ↦ ⟨(x : H₀), hSdom.symm ▸ x.2⟩
    have hι : Continuous ι := continuous_induced_rng.mpr continuous_subtype_val
    have hcontS : Continuous fun x : T.domain ↦ ⟪y, S (ι x)⟫_𝕜 := hy.comp hι
    have hcontB : Continuous fun x : T.domain ↦ ⟪y, B (x : H₀)⟫_𝕜 :=
      ((innerSL 𝕜 y).comp (B.comp (Submodule.subtypeL T.domain))).continuous
    have hfun : ((innerₛₗ 𝕜 y).comp T.toFun : T.domain → 𝕜) =
        fun x : T.domain ↦ ⟪y, S (ι x)⟫_𝕜 - ⟪y, B (x : H₀)⟫_𝕜 := by
      funext x
      simp only [LinearMap.comp_apply, toFun_eq_coe, innerₛₗ_apply_apply]
      have hSx : S (ι x) = T x + B (x : H₀) := rfl
      rw [hSx, inner_add_right, add_sub_cancel_right]
    change Continuous ((innerₛₗ 𝕜 y).comp T.toFun : T.domain → 𝕜)
    rw [hfun]
    exact hcontS.sub hcontB
  exact (eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom_sub)).symm

omit [CompleteSpace H₀] [CompleteSpace H₁] in
/-- Adding a bounded operator preserves any core `D` of `T`. -/
theorem HasCore.add_continuousLinearMap {T : H₀ →ₗ.[𝕜] H₁} {D : Submodule 𝕜 H₀}
    (hcore : T.HasCore D) (B : H₀ →L[𝕜] H₁) :
    (T + ((B : H₀ →ₗ[𝕜] H₁).toPMap ⊤)).HasCore D := by
  have hdom : D ≤ (T + ((B : H₀ →ₗ[𝕜] H₁).toPMap ⊤)).domain := by
    simpa only [add_domain, LinearMap.toPMap_domain, inf_top_eq] using hcore.le_domain
  refine ⟨hdom, ?_⟩
  have hrest : (T + ((B : H₀ →ₗ[𝕜] H₁).toPMap ⊤)).domRestrict D =
      T.domRestrict D + ((B : H₀ →ₗ[𝕜] H₁).toPMap ⊤) := by
    refine _root_.LinearPMap.ext ?_ fun _ _ _ ↦ rfl
    simp only [domRestrict_domain, add_domain, LinearMap.toPMap_domain, inf_top_eq]
  rw [hrest, closure_add_toPMap_top, hcore.closure_eq]

end BoundedAdditive

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` verifying
`PaperLib.ContinuousLinearMap.injective_adjoint_and_isClosed_range_iff_surjective` for a
surjective projection and failure for a non-surjective operator. -/
private theorem exists_surjective_and_nonSurjective_adjoint_range_witness :
    ∃ (B₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (B₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      Function.Injective B₁.adjoint ∧
        _root_.IsClosed (LinearMap.range B₁.adjoint.toLinearMap : Set (EuclideanSpace ℝ (Fin 2))) ∧
        Function.Surjective B₁ ∧
        ¬ Function.Injective B₂.adjoint ∧ ¬ Function.Surjective B₂ := by
  let B₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ v 0
        map_add' := fun u v ↦ rfl
        map_smul' := fun c v ↦ rfl }
  let B₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0
  have hB₁_surj : Function.Surjective B₁ := fun r ↦
    ⟨WithLp.toLp 2 ![r, 0], by
      change (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)) 0 = r
      simp⟩
  have hB₁_adj :=
    (PaperLib.ContinuousLinearMap.injective_adjoint_and_isClosed_range_iff_surjective B₁).mpr
      hB₁_surj
  refine ⟨B₁, B₂, hB₁_adj.1, hB₁_adj.2, hB₁_surj, fun hinj ↦ ?_, fun hsurj ↦ ?_⟩
  · have h01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := hinj (by simp [B₂])
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h01
    simp at h0
  · obtain ⟨v, hv⟩ := hsurj (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hv
    simp [B₂] at h0

end Witnesses

end PaperLib.LinearPMap

end
