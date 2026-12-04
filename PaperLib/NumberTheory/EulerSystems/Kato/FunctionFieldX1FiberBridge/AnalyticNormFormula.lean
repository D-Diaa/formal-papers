/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import
  PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.HeckeSplitComponents
public import
  PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.TateDualSymbolsEquiv
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveComparison
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveHecke
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveNorm

import all PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.ConnectedComponentPullback
import all PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.ConstExtConorm
import all PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.HeckeSplitComponents
import all PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.TateDualSymbolsEquiv
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveCover
import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CurveExports
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveComparison
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveHecke
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveNorm
import all TauCeti.AlgebraicGeometry.ModularCurve.YOne

import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff

/-!
# Analytic Fiber-Product Norm and Component Hecke Embeddings on `xOneHeckeSplitFiber`

For every level `L ≥ 5`, prime `ℓ ∤ L`, and connected component `C_x` of
`xOneHeckeSplitFiber L ℓ h4` over `PaperLib.Ω`, this module proves the exact multiplicative norm
identity on complexified function fields `L_x := FractionRing (C_x.functionField ⊗[PaperLib.Ω] ℂ)`:

1. **General analytic characteristic polynomial and embedding-product formula**
   (`normMeromorphic_mul`, `exists_monic_natDegree_eq_degree_eval₂_eq_zero_and_coeff_zero`,
   `normMeromorphic_eq_prod_embeddings`): for any finite holomorphic map `β : X → Y` of compact
   connected Riemann surfaces with `jY : Y → OnePoint ℂ`, any `ℂ`-algebra embedding `ι : ℳ(Y) → L`,
   and any family of `deg β` pairwise distinct embeddings `Φ_i : ℳ(X) →ₐ[ℂ] L` extending `ι`,
   `ι (normMeromorphic β jY g) = ∏ i, Φ_i g` for every `g ∈ ℳ(X)`.
2. **Degree of `heckeProj₁` and universal Tate coordinate alignment** (`degree_heckeProj₁`,
   `y1CoordA_rat_eq_y1RatUniversalA`, `y1CoordB_rat_eq_y1RatUniversalB`).
3. **The `ℓ + 1` pairwise distinct Hecke embeddings `Φ_H : ℳ(X1Upper0 L ℓ) →ₐ[ℂ] L_x`**
   (`xOneHeckeSplitComponentComplexEmb`, `xOneHeckeSplitComponentComplexProj`,
   `xOneHeckeSplitComponentComplexHecke`, `xOneHeckeSplitComponentUpper0Emb`) intertwining
   `heckeComap₁` with `c_ℂ`, `heckeComap₂` with `q_{H, ℂ}`, and yielding the unconditional
   norm-product identity
   `c_ℂ (normMeromorphic (heckeProj₁ L ℓ) (jGamma1 L) (heckeComap₂ hcop.symm u)) = ∏ H, q_{H, ℂ} u`.

All results are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup Filter Function IsManifold Limits
open OnePoint Polynomial Set Subgroup Subgroup.CompactifiedQuotient TensorProduct Topology
open UpperHalfPlane WeierstrassCurve
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge
open PaperLib.GaloisRepresentation.ModularNewform
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
  hiding isDomain_y1CoordRing_rat
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveAffine
  hiding Y1CoordRing isDomain_y1CoordRing
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveComparison
  hiding Y1CoordRing isDomain_y1CoordRing
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveIsogeny
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveLevel
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveNorm
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveSpan
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveVelu
open PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel
open scoped IntermediateField Manifold MatrixGroups ModularForm TensorProduct Topology
open scoped WeierstrassCurve

namespace PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge

attribute [local instance high]
  PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel.instAlgebraY1RatCoordRing
attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-! ### Section 1: Analytic Characteristic Polynomial & Embedding-Product Norm Formula -/

section AnalyticNormEmbeddings

variable {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X]
  [ConnectedSpace X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [ConnectedSpace Y] [T2Space Y]

/-- Multiplicativity of `normMeromorphic` on meromorphic functions. -/
theorem normMeromorphic_mul (β : RiemannSurface.FiniteHolomorphicMap X Y)
    (jY : RiemannSurface.FiniteHolomorphicMap Y (OnePoint ℂ))
    (f g : RiemannSurface.MeromorphicFunction X) :
    normMeromorphic β jY (f * g) = normMeromorphic β jY f * normMeromorphic β jY g := by
  have hB : (β '' ({x | f x = (∞ : OnePoint ℂ)} ∪ {x | g x = (∞ : OnePoint ℂ)})).Finite :=
    (f.finite_setOf_eq_infty.union g.finite_setOf_eq_infty).image β
  refine RiemannSurface.MeromorphicFunction.eq_of_forall_apply_eq
    (p := fun y ↦ ∀ x ∈ β ⁻¹' {y}, f x ≠ (∞ : OnePoint ℂ) ∧ g x ≠ (∞ : OnePoint ℂ))
    (fun y₀ ↦ ?_) fun y hy ↦ ?_
  · filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.1 hB.compl_mem_codiscrete y₀]
      with y hy x hx
    exact ⟨fun hf ↦ hy ⟨x, Or.inl hf, hx⟩, fun hg ↦ hy ⟨x, Or.inr hg, hx⟩⟩
  · have hf : ∀ x ∈ β ⁻¹' {y}, f x ≠ (∞ : OnePoint ℂ) := fun x hx ↦ (hy x hx).1
    have hg : ∀ x ∈ β ⁻¹' {y}, g x ≠ (∞ : OnePoint ℂ) := fun x hx ↦ (hy x hx).2
    have hfg : ∀ x ∈ β ⁻¹' {y}, (f * g) x ≠ (∞ : OnePoint ℂ) := fun x hx ↦ by
      rw [RiemannSurface.MeromorphicFunction.mul_apply (hf x hx) (hg x hx)]
      exact OnePoint.coe_ne_infty _
    rw [normMeromorphic_apply_of_forall_ne_infty β jY (f * g) hfg,
      RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe
        (normMeromorphic_apply_of_forall_ne_infty β jY f hf)
        (normMeromorphic_apply_of_forall_ne_infty β jY g hg)]
    congr 1
    have hmap : (RiemannSurface.fiberMultiset β y).map (f * g).finitePart =
        (RiemannSurface.fiberMultiset β y).map fun x ↦ f.finitePart x * g.finitePart x :=
      Multiset.map_congr rfl fun x hx ↦ by
        have hmem : x ∈ β ⁻¹' {y} := ((RiemannSurface.mem_fiberMultiset (β.finite_fiber y)).1 hx).1
        exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
          (RiemannSurface.MeromorphicFunction.mul_apply (hf x hmem) (hg x hmem))
    rw [hmap, Multiset.prod_map_mul]

/-- Zero vanishes under `normMeromorphic`. -/
theorem normMeromorphic_zero (β : RiemannSurface.FiniteHolomorphicMap X Y)
    (jY : RiemannSurface.FiniteHolomorphicMap Y (OnePoint ℂ)) :
    normMeromorphic β jY 0 = 0 := by
  refine RiemannSurface.MeromorphicFunction.eq_of_forall_apply_eq (p := fun _ ↦ True)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ trivial) fun y _ ↦ ?_
  rw [normMeromorphic_apply_of_forall_ne_infty β jY 0 (fun _ _ ↦ by simp)]
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp
    (by rw [β.card_fiberMultiset y]; exact RiemannSurface.degree_pos β)
  have h0 : ((RiemannSurface.fiberMultiset β y).map
      (0 : RiemannSurface.MeromorphicFunction X).finitePart).prod = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x, hx, by
      simp [RiemannSurface.MeromorphicFunction.finitePart_zero]⟩)
  rw [h0]
  simp

omit [ConnectedSpace X] [ConnectedSpace Y] in
private lemma analyticAt_esymm_general (β : RiemannSurface.FiniteHolomorphicMap X Y)
    (f : RiemannSurface.MeromorphicFunction X) {y₀ : Y}
    (hy₀ : ∀ x ∈ β ⁻¹' {y₀}, f x ≠ (∞ : OnePoint ℂ)) (k : ℕ) :
    AnalyticAt ℂ ((fun y ↦ ((RiemannSurface.fiberMultiset β y).map f.finitePart).esymm k) ∘
      (chartAt ℂ y₀).symm) (chartAt ℂ y₀ y₀) :=
  RiemannSurface.analyticAt_esymm_map_fiberMultiset β.holomorphic β.not_eventuallyConst
    (IsManifold.chart_mem_maximalAtlas y₀) (mem_chart_source ℂ y₀) (fun x hx ↦ by
      filter_upwards [f.continuous.continuousAt.eventually (isOpen_ne.mem_nhds (hy₀ x hx))]
        with x' hx' using RiemannSurface.MeromorphicFunction.mdifferentiableAt_finitePart hx') k

omit [ConnectedSpace X] [ConnectedSpace Y] in
private lemma continuousAt_esymm_general (β : RiemannSurface.FiniteHolomorphicMap X Y)
    (f : RiemannSurface.MeromorphicFunction X) {y₀ : Y}
    (hy₀ : ∀ x ∈ β ⁻¹' {y₀}, f x ≠ (∞ : OnePoint ℂ)) (k : ℕ) :
    ContinuousAt (fun y ↦ ((RiemannSurface.fiberMultiset β y).map f.finitePart).esymm k) y₀ := by
  refine ((analyticAt_esymm_general β f hy₀ k).continuousAt.comp
    ((chartAt ℂ y₀).continuousAt (mem_chart_source ℂ y₀))).congr ?_
  filter_upwards [(chartAt ℂ y₀).open_source.mem_nhds (mem_chart_source ℂ y₀)] with y hy
  simp only [Function.comp_apply, (chartAt ℂ y₀).left_inv hy]

private lemma meromorphicAt_esymm_general (β : RiemannSurface.FiniteHolomorphicMap X Y)
    (jY : RiemannSurface.FiniteHolomorphicMap Y (OnePoint ℂ))
    (f : RiemannSurface.MeromorphicFunction X) (k : ℕ) (y₀ : Y) :
    RiemannSurface.MeromorphicAt
      (fun y ↦ ((RiemannSurface.fiberMultiset β y).map f.finitePart).esymm k) y₀ := by
  obtain ⟨u, hu, hu₀⟩ := exists_ne_zero_apply_eq_zero_of_map jY y₀
  obtain ⟨N, hN⟩ := exists_mul_comap_pow_ne_infty_map β f hu₀
  set g := f * RiemannSurface.MeromorphicFunction.comap β β.holomorphic β.nonconstant (u ^ N)
  have hg : RiemannSurface.MeromorphicAt
      (fun y ↦ ((RiemannSurface.fiberMultiset β y).map g.finitePart).esymm k) y₀ := by
    rw [RiemannSurface.meromorphicAt_def]
    exact (analyticAt_esymm_general β g hN k).meromorphicAt
  have hpoles : (β '' {x | f x = (∞ : OnePoint ℂ)}).Finite := f.finite_setOf_eq_infty.image β
  refine (hg.mul ((u.meromorphicAt_finitePart y₀).pow (N * k)).inv).congr ?_
  filter_upwards [u.eventually_ne_infty y₀,
    RiemannSurface.MeromorphicFunction.eventually_finitePart_ne_zero hu y₀,
    mem_codiscrete_iff_forall_mem_nhdsNE.1 hpoles.compl_mem_codiscrete y₀] with y hyu hyu₀ hyf
  have hfib : (RiemannSurface.fiberMultiset β y).map g.finitePart =
      ((RiemannSurface.fiberMultiset β y).map f.finitePart).map (u.finitePart y ^ N • ·) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun x hx ↦ ?_
    have hβx : β x = y := ((RiemannSurface.mem_fiberMultiset (β.finite_fiber y)).1 hx).1
    have hfx : f x ≠ (∞ : OnePoint ℂ) := fun h ↦ hyf ⟨x, h, hβx⟩
    refine RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe ?_
    rw [RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe
        (RiemannSurface.MeromorphicFunction.coe_finitePart hfx).symm
        (by rw [RiemannSurface.MeromorphicFunction.comap_apply, hβx,
          RiemannSurface.MeromorphicFunction.pow_apply hyu]),
      Function.comp_apply, smul_eq_mul, mul_comm]
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply]
  rw [hfib, ← Multiset.pow_smul_esymm, smul_eq_mul, ← pow_mul, mul_right_comm,
    mul_inv_cancel₀ (pow_ne_zero _ hyu₀), one_mul]

/-- Every meromorphic function `f ∈ ℳ(X)` satisfies a monic polynomial `p ∈ ℳ(Y)[X]` of degree
`deg β` whose constant term is `(-1) ^ deg β * normMeromorphic β jY f`. -/
theorem exists_monic_natDegree_eq_degree_eval₂_eq_zero_and_coeff_zero
    (β : RiemannSurface.FiniteHolomorphicMap X Y)
    (jY : RiemannSurface.FiniteHolomorphicMap Y (OnePoint ℂ))
    (f : RiemannSurface.MeromorphicFunction X) :
    ∃ p : (RiemannSurface.MeromorphicFunction Y)[X], p.Monic ∧
      p.natDegree = RiemannSurface.degree β ∧
      p.eval₂ (RiemannSurface.MeromorphicFunction.comapₐ β β.holomorphic
        β.nonconstant).toRingHom f = 0 ∧
      p.coeff 0 = (-1) ^ RiemannSurface.degree β * normMeromorphic β jY f := by
  set n := RiemannSurface.degree β
  have hn_pos : 0 < n := RiemannSurface.degree_pos β
  set Q : Y → ℂ[X] := fun y ↦
    (((RiemannSurface.fiberMultiset β y).map f.finitePart).map fun v ↦ Polynomial.X - C v).prod
  have hcard (y : Y) : Multiset.card ((RiemannSurface.fiberMultiset β y).map f.finitePart) = n := by
    rw [Multiset.card_map, β.card_fiberMultiset]
  have hQ (i : ℕ) (hi : i ≤ n) : (fun y ↦ (Q y).coeff i) = fun y ↦
      (-1) ^ (n - i) * ((RiemannSurface.fiberMultiset β y).map f.finitePart).esymm (n - i) := by
    funext y
    simp only [Q]
    rw [Multiset.prod_X_sub_C_coeff _ (hcard y ▸ hi), hcard]
  have hmero (i : Fin n) (y : Y) : RiemannSurface.MeromorphicAt (fun y ↦ (Q y).coeff i) y := by
    rw [hQ i i.2.le]
    exact (RiemannSurface.meromorphicAt_const _ y).mul (meromorphicAt_esymm_general β jY f _ y)
  set A : Fin n → RiemannSurface.MeromorphicFunction Y := fun i ↦
    RiemannSurface.MeromorphicFunction.ofMeromorphic (hmero i)
  refine ⟨TauCeti.Polynomial.monicOfCoeff A, TauCeti.Polynomial.monic_monicOfCoeff A,
    TauCeti.Polynomial.natDegree_monicOfCoeff A, ?_, ?_⟩
  · refine RiemannSurface.MeromorphicFunction.eq_of_forall_apply_eq
      (p := fun x ↦ ∀ x' ∈ β ⁻¹' {β x}, f x' ≠ (∞ : OnePoint ℂ)) (fun x₀ ↦ ?_) fun x hx ↦ ?_
    · have hB : (β ⁻¹' (β '' {x | f x = (∞ : OnePoint ℂ)})).Finite :=
        (f.finite_setOf_eq_infty.image β).preimage' fun y _ ↦ β.finite_fiber y
      filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.1 hB.compl_mem_codiscrete x₀]
        with x hx x' hx' hfx'
      exact hx ⟨x', hfx', hx'⟩
    · have hcoeff (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
          (RiemannSurface.MeromorphicFunction.comapₐ β β.holomorphic β.nonconstant).toRingHom
              ((TauCeti.Polynomial.monicOfCoeff A).coeff i) x = ↑((Q (β x)).coeff i) := by
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          RiemannSurface.MeromorphicFunction.comapₐ_apply,
          RiemannSurface.MeromorphicFunction.comap_apply]
        rcases hi'.lt_or_eq with hin | rfl
        · have hA := TauCeti.Polynomial.coeff_monicOfCoeff A ⟨i, hin⟩
          rw [Fin.val_mk] at hA
          rw [hA]
          refine RiemannSurface.MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _ ?_
          rw [hQ i hi']
          exact continuousAt_const.mul (continuousAt_esymm_general β f hx _)
        · rw [TauCeti.Polynomial.coeff_monicOfCoeff_self,
            RiemannSurface.MeromorphicFunction.coe_one, congrFun (hQ n le_rfl) (β x),
            Nat.sub_self, pow_zero, Multiset.esymm_zero, one_mul]
      rw [Polynomial.eval₂_eq_sum_range, TauCeti.Polynomial.natDegree_monicOfCoeff,
        RiemannSurface.MeromorphicFunction.coe_zero,
        RiemannSurface.MeromorphicFunction.sum_apply_of_eq_coe fun i hi ↦
          RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe (hcoeff i hi)
            (RiemannSurface.MeromorphicFunction.pow_apply_of_eq_coe
              (RiemannSurface.MeromorphicFunction.coe_finitePart (hx x rfl)).symm i)]
      rw [← Polynomial.eval_eq_sum_range' (by
          simp only [Q]
          rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hcard]; omega),
        Polynomial.eval_multiset_prod, Multiset.map_map]
      refine congrArg _ (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨f.finitePart x, ?_, by simp⟩))
      exact Multiset.mem_map_of_mem _ ((RiemannSurface.mem_fiberMultiset (β.finite_fiber (β x))).2
        ⟨rfl, RiemannSurface.localMultiplicity_pos β x⟩)
  · have hA0 : (TauCeti.Polynomial.monicOfCoeff A).coeff 0 = A ⟨0, hn_pos⟩ :=
      TauCeti.Polynomial.coeff_monicOfCoeff A ⟨0, hn_pos⟩
    rw [hA0]
    have hB : (β '' {x | f x = (∞ : OnePoint ℂ)}).Finite := f.finite_setOf_eq_infty.image β
    refine RiemannSurface.MeromorphicFunction.eq_of_forall_apply_eq
      (p := fun y ↦ ∀ x ∈ β ⁻¹' {y}, f x ≠ (∞ : OnePoint ℂ)) (fun y₀ ↦ ?_) fun y hy ↦ ?_
    · filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.1 hB.compl_mem_codiscrete y₀]
        with y hy x hx hfx
      exact hy ⟨x, hfx, hx⟩
    · have hL : A ⟨0, hn_pos⟩ y = (((Q y).coeff 0 : ℂ) : OnePoint ℂ) := by
        refine RiemannSurface.MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _ ?_
        rw [hQ 0 (Nat.zero_le n)]
        exact continuousAt_const.mul (continuousAt_esymm_general β f hy _)
      have hsign : (((-1 : RiemannSurface.MeromorphicFunction Y) ^ n) y) =
          (((-1 : ℂ) ^ n : ℂ) : OnePoint ℂ) := by
        have hneg1 : (-1 : RiemannSurface.MeromorphicFunction Y) y = ((-1 : ℂ) : OnePoint ℂ) :=
          RiemannSurface.MeromorphicFunction.neg_apply_of_eq_coe
            (congrFun (RiemannSurface.MeromorphicFunction.coe_one (X := Y)) y)
        exact RiemannSurface.MeromorphicFunction.pow_apply_of_eq_coe hneg1 n
      rw [hL, RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe hsign
        (normMeromorphic_apply_of_forall_ne_infty β jY f hy)]
      congr 1
      rw [congrFun (hQ 0 (Nat.zero_le n)) y, Nat.sub_zero, ← hcard y, prod_eq_esymm_card]

private lemma exists_add_smul_ne_of_finite {α E : Type*} [Finite α] [Field E] [Algebra ℂ E]
    (u v : α → E) (huv : ∀ a : α, u a ≠ 0 ∨ v a ≠ 0) :
    ∃ c : ℂ, ∀ a : α, u a + algebraMap ℂ E c * v a ≠ 0 := by
  let bad : Set ℂ := ⋃ a : α, {c : ℂ | u a + algebraMap ℂ E c * v a = 0}
  have hfin : bad.Finite := Set.finite_iUnion fun a ↦ by
    refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ ↦ ?_
    have hv : v a ≠ 0 := fun hv0 ↦ by
      have hu : u a ≠ 0 := (huv a).resolve_right (not_not.mpr hv0)
      rw [Set.mem_ofPred_eq, hv0, mul_zero, add_zero] at hc₁
      exact hu hc₁
    apply (algebraMap ℂ E).injective
    have hdiff : (algebraMap ℂ E c₁ - algebraMap ℂ E c₂) * v a = 0 := by
      have h1 : u a + algebraMap ℂ E c₁ * v a = 0 := hc₁
      have h2 : u a + algebraMap ℂ E c₂ * v a = 0 := hc₂
      linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hv)
  obtain ⟨c, hc⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  refine ⟨c, fun a h0 ↦ hc.2 (Set.mem_iUnion.mpr ⟨a, h0⟩)⟩

private lemma exists_separating_element_of_pairwise_ne {ι F E : Type*} [Finite ι] [Field F]
    [Field E] [Algebra ℂ F] [Algebra ℂ E] (Φ : ι → (F →ₐ[ℂ] E))
    (hinj : Function.Injective Φ) :
    ∃ α : F, Function.Injective (fun i ↦ Φ i α) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let P : Finset (ι × ι) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hstep : ∀ s : Finset (ι × ι), s ⊆ P →
      ∃ α : F, ∀ p ∈ s, Φ p.1 α ≠ Φ p.2 α := by
    intro s hs
    induction s using Finset.induction with
    | empty => exact ⟨0, fun p hp ↦ (Finset.notMem_empty p hp).elim⟩
    | insert q t hqt ih =>
      obtain ⟨α, hα⟩ := ih ((Finset.subset_insert q t).trans hs)
      have hqne : q.1 ≠ q.2 := (Finset.mem_filter.mp (hs (Finset.mem_insert_self q t))).2
      have hΦne : Φ q.1 ≠ Φ q.2 := fun h ↦ hqne (hinj h)
      obtain ⟨β, hβ⟩ : ∃ β : F, Φ q.1 β ≠ Φ q.2 β := by
        by_contra! hall; exact hΦne (AlgHom.ext hall)
      let idx := {p : ι × ι // p ∈ insert q t}
      have huv : ∀ p : idx, Φ p.1.1 α - Φ p.1.2 α ≠ 0 ∨ Φ p.1.1 β - Φ p.1.2 β ≠ 0 := by
        rintro ⟨p, hp⟩
        rcases Finset.mem_insert.mp hp with rfl | hpt
        · exact Or.inr (sub_ne_zero.mpr hβ)
        · exact Or.inl (sub_ne_zero.mpr (hα p hpt))
      obtain ⟨c, hc⟩ := exists_add_smul_ne_of_finite
        (fun p : idx ↦ Φ p.1.1 α - Φ p.1.2 α) (fun p : idx ↦ Φ p.1.1 β - Φ p.1.2 β) huv
      refine ⟨α + algebraMap ℂ F c * β, fun p hp heq ↦ hc ⟨p, hp⟩ ?_⟩
      simp only [map_add, map_mul, AlgHom.commutes] at heq
      linear_combination heq
  obtain ⟨α, hα⟩ := hstep P (Finset.Subset.refl P)
  refine ⟨α, fun i j hij ↦ ?_⟩
  by_contra hne
  exact hα (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩) hij

private lemma normMeromorphic_eq_prod_embeddings_of_injective
    (β : RiemannSurface.FiniteHolomorphicMap X Y)
    (jY : RiemannSurface.FiniteHolomorphicMap Y (OnePoint ℂ))
    {ι L : Type*} [Fintype ι] [Field L] [Algebra ℂ L]
    (cL : RiemannSurface.MeromorphicFunction Y →ₐ[ℂ] L)
    (Φ : ι → (RiemannSurface.MeromorphicFunction X →ₐ[ℂ] L))
    (hcard : Fintype.card ι = RiemannSurface.degree β)
    (hext : ∀ i f, Φ i (RiemannSurface.MeromorphicFunction.comapₐ β β.holomorphic
      β.nonconstant f) = cL f)
    {h : RiemannSurface.MeromorphicFunction X}
    (hsep : Function.Injective fun i ↦ Φ i h) :
    cL (normMeromorphic β jY h) = ∏ i : ι, Φ i h := by
  classical
  obtain ⟨p, hpmon, hpdeg, hpeval, hp0⟩ :=
    exists_monic_natDegree_eq_degree_eval₂_eq_zero_and_coeff_zero β jY h
  let pL : L[X] := p.map cL.toRingHom
  have hpL_mon : pL.Monic := hpmon.map cL.toRingHom
  have hpL_deg : pL.natDegree = RiemannSurface.degree β := by
    rw [Polynomial.natDegree_map_eq_of_injective cL.toRingHom.injective, hpdeg]
  have hroot : ∀ i : ι, Polynomial.IsRoot pL (Φ i h) := fun i ↦ by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    have hcomp : cL.toRingHom = (Φ i).toRingHom.comp
        (RiemannSurface.MeromorphicFunction.comapₐ β β.holomorphic β.nonconstant).toRingHom :=
      RingHom.ext fun f ↦ (hext i f).symm
    rw [hcomp]
    change Polynomial.eval₂ ((Φ i).toRingHom.comp _) ((Φ i).toRingHom h) p = 0
    rw [← Polynomial.hom_eval₂, hpeval, map_zero]
  let S : Finset L := Finset.univ.image fun i ↦ Φ i h
  have hScard : S.card = RiemannSurface.degree β := by
    rw [Finset.card_image_of_injective _ hsep, Finset.card_univ, hcard]
  have hS_sub : S.val ⊆ pL.roots := fun a ha ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mp ha)
    exact (Polynomial.mem_roots hpL_mon.ne_zero).mpr (hroot i)
  have hS_le : S.val ≤ pL.roots := (Multiset.le_iff_subset S.nodup).mpr hS_sub
  have hroots_card_le : pL.roots.card ≤ S.val.card := by
    have h1 := Polynomial.card_roots' pL
    rw [hpL_deg] at h1
    simpa [hScard] using h1
  have hroots_eq : pL.roots = S.val :=
    (Multiset.eq_of_le_of_card_le hS_le hroots_card_le).symm
  have hfac : pL = (S.val.map fun a ↦ Polynomial.X - C a).prod := by
    rw [← hroots_eq]
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpL_mon
      (by rw [hroots_eq]; exact hScard.trans hpL_deg.symm)).symm
  have hev0 := congrArg (Polynomial.eval (0 : L)) hfac
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hp0, map_mul, map_pow, map_neg,
    map_one, Polynomial.eval_multiset_prod, Multiset.map_map] at hev0
  change _ = (S.val.map (fun a : L ↦ Polynomial.eval 0 (Polynomial.X - C a))).prod at hev0
  have hprod0 : (S.val.map (fun a : L ↦ Polynomial.eval 0 (Polynomial.X - C a))).prod =
      (-1 : L) ^ RiemannSurface.degree β * ∏ i : ι, Φ i h := by
    have h1 : S.val.map (fun a : L ↦ Polynomial.eval 0 (Polynomial.X - C a)) =
        S.val.map fun a : L ↦ (-1 : L) * a :=
      Multiset.map_congr rfl fun a _ ↦ by simp
    rw [h1, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id',
      Finset.card_val, hScard, Finset.prod_val,
      Finset.prod_image (fun i _ j _ hij ↦ hsep hij)]
    rfl
  rw [hprod0] at hev0
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hev0

/-- **Norm-to-Embeddings Formula**: for any finite holomorphic map `β : X → Y`, any `ℂ`-algebra
embedding `cL : ℳ(Y) →ₐ[ℂ] L`, and any family of `deg β` pairwise distinct embeddings
`Φ_i : ℳ(X) →ₐ[ℂ] L` extending `cL`, `cL (normMeromorphic β jY g) = ∏ i, Φ_i g` for all `g ∈ ℳ(X)`.
-/
theorem normMeromorphic_eq_prod_embeddings
    (β : RiemannSurface.FiniteHolomorphicMap X Y)
    (jY : RiemannSurface.FiniteHolomorphicMap Y (OnePoint ℂ))
    {ι L : Type*} [Fintype ι] [Field L] [Algebra ℂ L]
    (cL : RiemannSurface.MeromorphicFunction Y →ₐ[ℂ] L)
    (Φ : ι → (RiemannSurface.MeromorphicFunction X →ₐ[ℂ] L))
    (hcard : Fintype.card ι = RiemannSurface.degree β)
    (hinj : Function.Injective Φ)
    (hext : ∀ i f, Φ i (RiemannSurface.MeromorphicFunction.comapₐ β β.holomorphic
      β.nonconstant f) = cL f)
    (g : RiemannSurface.MeromorphicFunction X) :
    cL (normMeromorphic β jY g) = ∏ i : ι, Φ i g := by
  classical
  by_cases hg : g = 0
  · subst hg
    rw [normMeromorphic_zero, map_zero]
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (hcard.symm ▸ RiemannSurface.degree_pos β)
    obtain ⟨i₀⟩ := hne
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (map_zero (Φ i₀))).symm
  · obtain ⟨α, hα⟩ := exists_separating_element_of_pairwise_ne Φ hinj
    let idx := Option {p : ι × ι // p.1 ≠ p.2}
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (hcard.symm ▸ RiemannSurface.degree_pos β)
    obtain ⟨i₀⟩ := hne
    let u : idx → L := fun
      | Option.none => Φ i₀ α
      | Option.some p => Φ p.1.1 g * Φ p.1.1 α - Φ p.1.2 g * Φ p.1.2 α
    let v : idx → L := fun
      | Option.none => 1
      | Option.some p => Φ p.1.1 g - Φ p.1.2 g
    have huv : ∀ a : idx, u a ≠ 0 ∨ v a ≠ 0 := by
      rintro (_ | ⟨⟨i, j⟩, hij⟩)
      · exact Or.inr one_ne_zero
      · by_cases hEq : Φ i g = Φ j g
        · refine Or.inl ?_
          change Φ i g * Φ i α - Φ j g * Φ j α ≠ 0
          rw [hEq, ← mul_sub]
          exact mul_ne_zero ((map_ne_zero (Φ j)).mpr hg)
            (sub_ne_zero.mpr fun h ↦ hij (hα h))
        · exact Or.inr (sub_ne_zero.mpr hEq)
    obtain ⟨c, hc⟩ := exists_add_smul_ne_of_finite u v huv
    let h₁ : RiemannSurface.MeromorphicFunction X :=
      α + algebraMap ℂ (RiemannSurface.MeromorphicFunction X) c
    have hsep₁ : Function.Injective fun i ↦ Φ i h₁ := fun i j hij ↦ by
      simp only [h₁, map_add, AlgHom.commutes] at hij
      exact hα (add_right_cancel hij)
    have hsep₂ : Function.Injective fun i ↦ Φ i (g * h₁) := fun i j hij ↦ by
      by_contra hne_ij
      have hbad := hc (Option.some ⟨(i, j), hne_ij⟩)
      simp only [u, v] at hbad
      simp only [h₁, map_mul, map_add, AlgHom.commutes] at hij
      exact hbad (by linear_combination hij)
    have hh₁_ne : h₁ ≠ 0 := fun h0 ↦ by
      have hbad := hc Option.none
      simp only [u, v] at hbad
      have h1 := congrArg (Φ i₀) h0
      simp only [h₁, map_add, AlgHom.commutes, map_zero] at h1
      exact hbad (by simpa [mul_one] using h1)
    have hprod₁_ne : (∏ i : ι, Φ i h₁) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (map_ne_zero (Φ i)).mpr hh₁_ne
    have h1 := normMeromorphic_eq_prod_embeddings_of_injective β jY cL Φ hcard hext hsep₁
    have h2 := normMeromorphic_eq_prod_embeddings_of_injective β jY cL Φ hcard hext hsep₂
    rw [normMeromorphic_mul, map_mul, h1] at h2
    simp_rw [map_mul, Finset.prod_mul_distrib] at h2
    exact mul_right_cancel₀ hprod₁_ne h2

end AnalyticNormEmbeddings

/-! ### Section 2: Degree of `heckeProj₁` and Rational Tate Coordinate Alignment -/

section DegreeAndTateAlignment

/-- The first Hecke degeneracy projection `heckeProj₁ L ℓ : X1Upper0 L ℓ → X1 L` has degree
`ℓ + 1` for every `L ≥ 5` and prime `ℓ ∤ L`. -/
theorem degree_heckeProj₁ {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ] (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ L) :
    RiemannSurface.degree (heckeProj₁ L ℓ) = ℓ + 1 := by
  have h1 := (heckeProj₁ L ℓ).card_fiberMultiset (.ofQuotient (Quotient.mk'' UpperHalfPlane.I))
  rw [fiberMultiset_heckeProj₁_ofQuotient hL hℓ hcop UpperHalfPlane.I, Multiset.card_map,
    Finset.card_val, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at h1
  exact h1.symm

open MonObj in
private lemma yOneToUniversalTateBase_eq_yOneι_snd (B : Scheme.{0}) {L : ℕ} [NeZero L]
    (h4 : 4 ≤ L) :
    yOneToUniversalTateBase B L h4 = (EllObj.yOneι B L).base ≫ prod.snd := by
  let U := EllObj.universalTate B
  let hspec := yOneClassifyingPair_spec B L h4
  let kUT : EllObj.yOne B L ⟶ U :=
    (EllObj.homProdCurveEquiv (EllObj.yOne B L)).symm
      ⟨(yOneToUniversalTateBase B L h4, (yOneClassifyingPair B L h4).2), hspec.1, hspec.2.1⟩
  have hkUT_P : EllipticCurveGeom.pointsPullback kUT.isPullback kUT.zero_total
      (EllObj.universalTatePoint B) = EllObj.yOnePoint (B := B) (N := L) := by
    unfold EllObj.universalTatePoint
    rw [EllObj.pointsPullback_prodCurvePoint_eq_iff, Equiv.apply_symm_apply]
    exact hspec.2.2
  have hι_P : EllipticCurveGeom.pointsPullback (EllObj.yOneι B L).isPullback
      (EllObj.yOneι B L).zero_total (EllObj.universalTatePoint B) =
      EllObj.yOnePoint (B := B) (N := L) := by
    unfold EllObj.yOnePoint; rfl
  have hmul_ne (m : ℕ) (hm0 : 0 < m) (hmL : m < L) :
      ∀ s, ((EllObj.yOnePoint (B := B) (N := L)).left ≫
        ((EllObj.yOne B L).curve.mulBy m).left) s ≠ (EllObj.yOne B L).curve.zero s := fun s hs ↦ by
    have hord := EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := L)
    have hnot := (EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hord).2 m hm0 hmL
    rw [← Set.range_eq_empty_iff, EllipticCurveGeom.range_equalizer_ι_left_one,
      Set.eq_empty_iff_forall_notMem] at hnot
    refine hnot s ?_
    change ((EllObj.yOnePoint (B := B) (N := L)) ^ m).left s = _
    rw [← zpow_natCast, ← EllipticCurveGeom.comp_mulBy, Over.comp_left]; exact hs
  have h1 : ∀ s, (EllObj.yOnePoint (B := B) (N := L)).left s ≠
      (EllObj.yOne B L).curve.zero s := fun s hs ↦ by
    have hord := EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := L)
    have hnot := (EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hord).2 1 one_pos
      (by omega)
    rw [← Set.range_eq_empty_iff, EllipticCurveGeom.range_equalizer_ι_left_one,
      Set.eq_empty_iff_forall_notMem] at hnot
    exact hnot s (by simpa using hs)
  have heq : kUT = EllObj.yOneι B L :=
    (EllObj.existsUnique_hom_universalTate (X := EllObj.yOne B L)
      (EllObj.yOnePoint (B := B) (N := L)) h1 (hmul_ne 2 two_pos (by omega))
      (hmul_ne 3 three_pos (by omega))).unique hkUT_P hι_P
  calc yOneToUniversalTateBase B L h4
      = kUT.base ≫ prod.snd := by
        rw [← EllObj.homProdCurveEquiv_apply_fst kUT, Equiv.apply_symm_apply]
    _ = (EllObj.yOneι B L).base ≫ prod.snd := by rw [heq]

/-- `y1CoordA ℚ L h4` coincides with `RationalBaseModel.y1RatUniversalA L`. -/
theorem y1CoordA_rat_eq_y1RatUniversalA {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    y1CoordA ℚ L h4 = y1RatUniversalA L := by
  rw [y1RatUniversalA_eq, y1CoordA, y1ToUniversalTateRingHom]
  change (yOneToUniversalTateBase specQ L h4).appTop
      ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv
        (ULift.ringEquiv.symm UniversalTate.curve.a₁)) = _
  rw [yOneToUniversalTateBase_eq_yOneι_snd specQ h4, WeierstrassCurve.UniversalTate.curveULift_a₁]
  rfl

/-- `y1CoordB ℚ L h4` coincides with `RationalBaseModel.y1RatUniversalB L`. -/
theorem y1CoordB_rat_eq_y1RatUniversalB {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    y1CoordB ℚ L h4 = y1RatUniversalB L := by
  rw [y1RatUniversalB_eq, y1CoordB, y1ToUniversalTateRingHom]
  change (yOneToUniversalTateBase specQ L h4).appTop
      ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv
        (ULift.ringEquiv.symm UniversalTate.curve.a₃)) = _
  rw [yOneToUniversalTateBase_eq_yOneι_snd specQ h4, WeierstrassCurve.UniversalTate.curveULift_a₃]
  rfl

end DegreeAndTateAlignment

/-! ### Section 3: Complexified Component Field `L_x` and the `ℓ + 1` Hecke Embeddings `Φ_H` -/

section ComponentHeckeEmbeddings


private lemma constExtBaseChangeEquiv_tmul_one {k K M F : Type*} [Field k] [Field K] [Field M]
    [Algebra k K] [Algebra k M] [Algebra K M] [IsScalarTower k K M] [Field F] [Algebra k F]
    [IsDomain (F ⊗[k] K)] [IsDomain (F ⊗[k] M)] [IsDomain (FractionRing (F ⊗[k] K) ⊗[K] M)]
    (f : F) :
    constExtBaseChangeEquiv (k := k) (K := K) (M := M) (F := F)
        (algebraMap (FractionRing (F ⊗[k] K) ⊗[K] M) _
          (algebraMap (F ⊗[k] K) _ (f ⊗ₜ[k] (1 : K)) ⊗ₜ[K] (1 : M))) =
      algebraMap (F ⊗[k] M) (FractionRing (F ⊗[k] M)) (f ⊗ₜ[k] (1 : M)) := by
  have h1 : algebraMap (F ⊗[k] K) (FractionRing (F ⊗[k] K)) (f ⊗ₜ[k] (1 : K)) =
      algebraMap F (FractionRing (F ⊗[k] K)) f := by
    rw [IsScalarTower.algebraMap_apply F (F ⊗[k] K)]; rfl
  rw [h1, ← constExtBaseChangeEquiv_symm_algebraMap (k := k) (K := K) (M := M) (F := F),
    AlgEquiv.apply_symm_apply]


/-- Helper: given an injective `ℂ`-algebra map `ψ : Y1SimCoordRing L ℓ →ₐ[ℂ] E` into a field `E`,
construct the `ℂ`-embedding `ℳ(X1Upper0 L ℓ) →ₐ[ℂ] E`. -/
def upper0EmbOfYOneSim {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ] (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ L) {E : Type} [Field E] [Algebra ℂ E]
    (ψ : Y1SimCoordRing L ℓ →ₐ[ℂ] E) (hψ_inj : Function.Injective ψ) :
    RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) →ₐ[ℂ] E :=
  let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
  let ψEll : Y1EllCoordRing hL hℓ.two_le →ₐ[ℂ] E := ψ.comp (Y1EllCoordRing hL hℓ.two_le).val
  have hψEll_inj : Function.Injective ψEll := hψ_inj.comp Subtype.val_injective
  (IsFractionRing.liftAlgHom (g := ψEll) hψEll_inj).comp
    (y1EllFunctionFieldEquivMeromorphicX1Upper0 hL hℓ hcop).symm.toAlgHom

theorem injective_of_integral_forgetCoord {L ℓ : ℕ} [NeZero L] [NeZero ℓ]
    {E : Type} [Field E] [Algebra ℂ E] [IsDomain (Y1SimCoordRing L ℓ)]
    [Nontrivial (ModularCurveAffine.Y1CoordRing L)]
    (ψ : Y1SimCoordRing L ℓ →ₐ[ℂ] E)
    (hcomp_inj : Function.Injective (ψ.comp (yOneSimForgetCoord L ℓ))) :
    Function.Injective ψ := by
  classical
  rw [injective_iff_map_eq_zero]
  intro w hw
  by_contra hw0
  obtain ⟨p₀, hp₀_mon, hp₀_eval⟩ := isIntegral_yOneSimForgetCoord L ℓ w
  let P : ℕ → Prop := fun d ↦ ∃ p : (ModularCurveAffine.Y1CoordRing L)[X],
    p ≠ 0 ∧ p.natDegree = d ∧ Polynomial.eval₂ (yOneSimForgetCoord L ℓ).toRingHom w p = 0
  have hexP : ∃ d, P d := ⟨p₀.natDegree, p₀, hp₀_mon.ne_zero, rfl, hp₀_eval⟩
  let d := Nat.find hexP
  obtain ⟨p, hp0, hpd, hpw⟩ := Nat.find_spec hexP
  have hc0 : p.coeff 0 ≠ 0 := by
    intro hzero
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hzero
    have hq0 : q ≠ 0 := fun h ↦ hp0 (by rw [hq, h, mul_zero])
    have hqw : Polynomial.eval₂ (yOneSimForgetCoord L ℓ).toRingHom w q = 0 := by
      have h1 : w * Polynomial.eval₂ (yOneSimForgetCoord L ℓ).toRingHom w q = 0 := by
        simpa [hq, Polynomial.eval₂_mul, Polynomial.eval₂_X] using hpw
      exact (mul_eq_zero.mp h1).resolve_left hw0
    have hqdeg : q.natDegree < d := by
      rw [show d = p.natDegree from hpd.symm, hq, Polynomial.natDegree_X_mul hq0]; omega
    exact Nat.find_min hexP hqdeg ⟨q, hq0, rfl, hqw⟩
  have h0 : ψ (yOneSimForgetCoord L ℓ (p.coeff 0)) = 0 := by
    have h1 := congrArg ψ hpw
    rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum] at h1
    have hsum : ∑ i ∈ Finset.range (p.natDegree + 1),
        ψ ((yOneSimForgetCoord L ℓ) (p.coeff i) * w ^ i) =
        ψ (yOneSimForgetCoord L ℓ (p.coeff 0)) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        rw [map_mul, map_pow, hw, zero_pow hi0, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
    exact hsum.symm.trans h1
  exact hc0 (hcomp_inj (h0.trans (map_zero _).symm))

/-- Pick a canonical generator `Q_H` of prime order `ℓ` for any `H : HeckeCycSubgroups L ℓ h4`. -/
def heckeCycSubgroupGen {L ℓ : ℕ} [NeZero L] {h4 : 4 ≤ L} (hℓ : ℓ.Prime)
    (H : HeckeCycSubgroups L ℓ h4) : (heckeSplitCurve L ℓ h4).toAffine.Point :=
  have : Finite H.1 := H.2.1
  have h1lt : 1 < Nat.card H.1 := H.2.2.symm ▸ hℓ.one_lt
  have _ : Nontrivial H.1 := Finite.one_lt_card_iff_nontrivial.mp h1lt
  let Q : H.1 := Classical.choose (exists_ne (0 : H.1))
  (Affine.Point.equivBaseChangeSelf (heckeSplitCurve L ℓ h4).toAffine).symm Q.1

theorem heckeCycSubgroupGen_spec {L ℓ : ℕ} [NeZero L] {h4 : 4 ≤ L} (hℓ : ℓ.Prime)
    (H : HeckeCycSubgroups L ℓ h4) :
    let Q := heckeCycSubgroupGen hℓ H
    addOrderOf Q = ℓ ∧
    AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf (heckeSplitCurve L ℓ h4).toAffine Q) =
      H.1 := by
  have : Finite H.1 := H.2.1
  have h1lt : 1 < Nat.card H.1 := H.2.2.symm ▸ hℓ.one_lt
  have hnt : Nontrivial H.1 := Finite.one_lt_card_iff_nontrivial.mp h1lt
  let Q₀ : H.1 := Classical.choose (exists_ne (0 : H.1))
  have hQ₀_ne : Q₀ ≠ 0 := Classical.choose_spec (exists_ne (0 : H.1))
  have hordQ₀ : addOrderOf Q₀.1 = ℓ := by
    have hkill : ℓ • Q₀.1 = 0 := by
      have h1 := congrArg Subtype.val (card_nsmul_eq_zero' (G := H.1) (x := Q₀))
      rw [H.2.2] at h1
      simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using h1
    have hdvd : addOrderOf Q₀.1 ∣ ℓ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill
    rcases (Nat.dvd_prime hℓ).mp hdvd with h1 | hEq
    · have h0 := addOrderOf_nsmul_eq_zero Q₀.1
      rw [h1, one_nsmul] at h0
      exact absurd (Subtype.ext h0) hQ₀_ne
    · exact hEq
  have heq_self : Affine.Point.equivBaseChangeSelf (heckeSplitCurve L ℓ h4).toAffine
      (heckeCycSubgroupGen hℓ H) = Q₀.1 :=
    AddEquiv.apply_symm_apply _ Q₀.1
  have hord : addOrderOf (heckeCycSubgroupGen hℓ H) = ℓ := by
    rw [← AddEquiv.addOrderOf_eq (Affine.Point.equivBaseChangeSelf _), heq_self, hordQ₀]
  refine ⟨hord, ?_⟩
  rw [heq_self]
  have hle : AddSubgroup.zmultiples Q₀.1 ≤ H.1 := AddSubgroup.zmultiples_le.mpr Q₀.2
  have hc : Nat.card (AddSubgroup.zmultiples Q₀.1) = ℓ := by rw [Nat.card_zmultiples, hordQ₀]
  exact AddSubgroup.eq_of_le_of_card_ge hle (by rw [H.2.2, hc])

theorem heckeCycSubgroupGen_notMem_nsmul {L ℓ : ℕ} [NeZero L] {h4 : 4 ≤ L} (_hℓ : ℓ.Prime)
    (hcop : Nat.Coprime L ℓ) (H : HeckeCycSubgroups L ℓ h4) {r : ℕ} (hr0 : 0 < r) (hrL : r < L) :
    Affine.Point.equivBaseChangeSelf (heckeSplitCurve L ℓ h4).toAffine
      (r • heckeSplitPoint L ℓ h4) ∉ H.1 := by
  intro hmem
  have : Finite H.1 := H.2.1
  have hkill : ℓ • (Affine.Point.equivBaseChangeSelf (heckeSplitCurve L ℓ h4).toAffine
      (r • heckeSplitPoint L ℓ h4)) = 0 := by
    have h1 := congrArg Subtype.val (card_nsmul_eq_zero' (G := H.1) (x := ⟨_, hmem⟩))
    rw [H.2.2] at h1
    simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using h1
  have hkill' : (ℓ * r) • heckeSplitPoint L ℓ h4 = 0 := by
    apply (Affine.Point.equivBaseChangeSelf (heckeSplitCurve L ℓ h4).toAffine).injective
    rw [map_zero, mul_comm, mul_nsmul, map_nsmul, hkill]
  have hordP : addOrderOf (heckeSplitPoint L ℓ h4) = L :=
    ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp (heckeSplitPoint_mem_exactOrder L ℓ h4)).2
  have hdvd : L ∣ ℓ * r := hordP ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill'
  have hdvd_r : L ∣ r := hcop.dvd_of_dvd_mul_left hdvd
  exact absurd (Nat.le_of_dvd hr0 hdvd_r) (not_le.mpr hrL)


end ComponentHeckeEmbeddings

end PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge
