/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cohomology.Bruschlinsky
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-!
# Circle Homotopy Groups and Degree-1 Cohomology of Product Spaces

This module computes the group of free circle homotopy classes
`Additive (ContinuousMap.Homotopic.Quotient (Π i, Z i) Circle)` and the degree-1
Alexander–Spanier cohomology group `ASCohomology (Π i, Z i) 1` for binary, finite, and arbitrary
Tychonoff products of compact Hausdorff connected spaces `Z i`, together with naturality and
rational-tensor direct-sum basis pullback criteria. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `AlgebraicTopology.circleHomotopyProdEquiv`, `AlgebraicTopology.asCohomologyProdEquiv`: binary
  product additive isomorphisms `[K₁ × K₂, S¹] ≃+ [K₁, S¹] × [K₂, S¹]` and
  `ASCohomology (K₁ × K₂) 1 ≃+ ASCohomology K₁ 1 × ASCohomology K₂ 1`.
* `AlgebraicTopology.piSlice`: coordinate slice inclusion `Z i → ∀ j, Z j` fixing all remaining
  coordinates at a basepoint family `z₀`.
* `AlgebraicTopology.circleHomotopyPiEquivOfFintype`,
  `AlgebraicTopology.asCohomologyPiEquivOfFintype`: finite-product additive isomorphisms indexed by
  any `[Fintype ι]`.
* `AlgebraicTopology.circleHomotopyPiEquiv`, `AlgebraicTopology.asCohomologyPiEquiv`:
  arbitrary-product direct-sum additive isomorphisms `⨁ i, [Z i, S¹] ≃+ [Π i, Z i, S¹]` and
  `(⨁ i, ASCohomology (Z i) 1) ≃+ ASCohomology (Π i, Z i) 1`.
* `AlgebraicTopology.asCohomologyPiRatEquiv`: rationalized `ℚ`-linear arbitrary-product
  isomorphism `(⨁ i, ℚ ⊗[ℤ] ASCohomology (Z i) 1) ≃ₗ[ℚ] ℚ ⊗[ℤ] ASCohomology (Π i, Z i) 1`.

## Main results

* `ContinuousMap.hasPhaseLift_of_prod_slice_one`: tube-lemma product-slice phase-lifting theorem on
  `K₁ × K₂` when `K₁` is connected and `K₂` is compact connected.
* `AlgebraicTopology.circleHomotopyProdEquiv_apply_fst`,
  `AlgebraicTopology.circleHomotopyProdEquiv_apply_snd`,
  `AlgebraicTopology.asCohomologyProdEquiv_apply_fst`,
  `AlgebraicTopology.asCohomologyProdEquiv_apply_snd`,
  `AlgebraicTopology.asCohomologyProdEquiv_map_fst`,
  `AlgebraicTopology.asCohomologyProdEquiv_map_snd`: slice evaluations and projection naturality
  for binary products.
* `AlgebraicTopology.circleHomotopyPiEquivOfFintype_apply`,
  `AlgebraicTopology.asCohomologyPiEquivOfFintype_apply`,
  `AlgebraicTopology.asCohomologyPiEquivOfFintype_map_eval`: slice evaluations and projection
  pullbacks for finite products.
* `AlgebraicTopology.asCohomologyMap_pi_of`, `AlgebraicTopology.asCohomologyMap_pi_comp_equiv`,
  `AlgebraicTopology.asCohomologyMap_pi_bijective_iff`: arbitrary-product naturality and
  direct-sum bijectivity criterion along continuous pullbacks `F : C(K, ∀ i, Z i)`.
* `AlgebraicTopology.asCohomologyMap_pi_baseChange_rat_comp_equiv`,
  `AlgebraicTopology.asCohomologyMap_pi_baseChange_rat_bijective_iff`,
  `AlgebraicTopology.asCohomologyMap_pi_baseChange_rat_bijective_iff_basis`,
  `AlgebraicTopology.asCohomologyMap_pi_baseChange_rat_bijective_iff_intEquiv`: rationalized
  direct-sum basis criteria for bijectivity of `(asCohomologyMap F 1).toIntLinearMap.baseChange ℚ`.

## References

* N. Bruschlinsky, *Stetige Abbildungen und Bettische Gruppen der Dimensionszahlen 1 und 3*,
  Math. Ann. **109** (1934), 525–537, `doi:10.1007/bf01449153`.
* P. J. Huber, *Homotopical cohomology and Čech cohomology*, Math. Ann. **144** (1961), 73–76,
  `doi:10.1007/bf01396544`.
* E. H. Spanier, *Algebraic Topology*, Springer, New York, 1981 (originally 1966),
  `doi:10.1007/978-1-4684-9322-1`.
* T. tom Dieck, *Algebraic Topology*, European Mathematical Society, Zürich, 2008,
  `doi:10.4171/048`.

## Tags

algebraic topology, Alexander-Spanier cohomology, Bruschlinsky theorem, circle homotopy,
Tychonoff product, direct sum
-/

public section

open DirectSum Real Set Topology
open scoped TensorProduct
universe u v w

/-! ### 1. Tube-Lemma Phase Lifting and Binary Products -/

namespace ContinuousMap

private lemma circle_dist_eq (z w : Circle) : dist z w = ‖(z : ℂ) - (w : ℂ)‖ :=
  (Subtype.dist_eq z w).trans (Complex.dist_eq _ _)

private lemma continuousAt_cArg_mul_inv {X : Type*} [TopologicalSpace X] {a b : X → Circle}
    (ha : Continuous a) (hb : Continuous b) {x : X} (h : dist (a x) (b x) < 1 / 2) :
    ContinuousAt (fun y ↦ Complex.arg ((a y * (b y)⁻¹ : Circle) : ℂ)) x := by
  have hnorm : ‖(1 : ℂ) - ((a x * (b x)⁻¹ : Circle) : ℂ)‖ < 1 := by
    rw [show (1 : ℂ) - ((a x * (b x)⁻¹ : Circle) : ℂ) = ((b x : ℂ) - (a x : ℂ)) * (b x : ℂ)⁻¹ by
      rw [Circle.coe_mul, Circle.coe_inv]; field_simp [Circle.coe_ne_zero (b x)], norm_mul,
      norm_inv, Circle.norm_coe, inv_one, mul_one, norm_sub_rev, ← circle_dist_eq]
    linarith
  have hle := Complex.re_le_norm ((1 : ℂ) - ((a x * (b x)⁻¹ : Circle) : ℂ))
  simp only [Complex.sub_re, Complex.one_re] at hle
  exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))).comp
    (f := fun y ↦ ((a y * (b y)⁻¹ : Circle) : ℂ))
    (continuous_subtype_val.comp (ha.mul hb.inv)).continuousAt

private lemma tube_nbhd_dist_lt {K₁ : Type u} {K₂ : Type v} [TopologicalSpace K₁]
    [TopologicalSpace K₂] [CompactSpace K₂] (g : C(K₁ × K₂, Circle)) (x : K₁) :
    ∃ U : Set K₁, IsOpen U ∧ x ∈ U ∧ ∀ x' ∈ U, ∀ y : K₂, dist (g (x', y)) (g (x, y)) < 1 / 2 := by
  have hn : IsOpen ((fun p : K₁ × K₂ ↦ dist (g p) (g (x, p.2))) ⁻¹' Iio (1 / 2)) :=
    isOpen_Iio.preimage
      (g.continuous.dist (g.continuous.comp (.prodMk continuous_const continuous_snd)))
  obtain ⟨U, _, hUo, _, hxU, hV, hUV⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ hn (by rintro ⟨x', y⟩ ⟨rfl, _⟩; change dist _ _ < _; rw [dist_self]; norm_num)
  exact ⟨U, hUo, hxU (mem_singleton x), fun x' hx' y ↦ hUV ⟨hx', hV (mem_univ y)⟩⟩

/-- **Product Slice Phase-Lifting Theorem**: on `K₁ × K₂` (`K₁` connected, `K₂` compact
connected), any `g : C(K₁ × K₂, Circle)` trivial on `K₁ × {y₀}` and `{x₀} × K₂` lifts to `ℝ`. -/
theorem hasPhaseLift_of_prod_slice_one {K₁ : Type u} {K₂ : Type v} [TopologicalSpace K₁]
    [ConnectedSpace K₁] [TopologicalSpace K₂] [CompactSpace K₂] [ConnectedSpace K₂]
    {g : C(K₁ × K₂, Circle)} (x₀ : K₁) (y₀ : K₂) (hx : ∀ x, g (x, y₀) = 1)
    (hy : ∀ y, g (x₀, y) = 1) : g.HasPhaseLift := by
  -- Step 1: Show the slice-lifting locus `S ⊆ K₁` is clopen and nonempty, hence `S = Set.univ`.
  let S : Set K₁ := {x | ∃ θ : C(K₂, ℝ), θ y₀ = 0 ∧ ∀ y, Circle.exp (θ y) = g (x, y)}
  have hstep : ∀ {x₁ x₂ : K₁}, (∀ y, dist (g (x₁, y)) (g (x₂, y)) < 1 / 2) → x₁ ∈ S → x₂ ∈ S := by
    rintro x₁ x₂ hdist ⟨θ, hθ0, hθexp⟩
    let δ : C(K₂, ℝ) := ⟨fun y ↦ Complex.arg ((g (x₂, y) * (g (x₁, y))⁻¹ : Circle) : ℂ),
      continuous_iff_continuousAt.mpr fun y ↦ continuousAt_cArg_mul_inv (by fun_prop) (by fun_prop)
        (by rw [dist_comm]; exact hdist y)⟩
    refine ⟨θ + δ, by simp [δ, hθ0, hx x₁, hx x₂], fun y ↦ ?_⟩
    rw [ContinuousMap.add_apply, Circle.exp_add, hθexp y, show Circle.exp (δ y) =
      g (x₂, y) * (g (x₁, y))⁻¹ from Circle.exp_arg _, mul_comm (g (x₁, y)), mul_assoc,
      inv_mul_cancel, mul_one]
  have hS_open : IsOpen S := isOpen_iff_forall_mem_open.mpr fun x hxS ↦
    let ⟨U, hUo, hxU, hU⟩ := tube_nbhd_dist_lt g x
    ⟨U, fun x' hx' ↦ hstep (fun y ↦ by rw [dist_comm]; exact hU x' hx' y) hxS, hUo, hxU⟩
  have hS_closed : IsClosed S := isOpen_compl_iff.mp <| isOpen_iff_forall_mem_open.mpr fun x hxS ↦
    let ⟨U, hUo, hxU, hU⟩ := tube_nbhd_dist_lt g x
    ⟨U, fun x' hx' hx'S ↦ hxS (hstep (hU x' hx') hx'S), hUo, hxU⟩
  have hS_univ : S = univ := (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨x₀, ⟨0, rfl, fun y ↦ by simp [hy y]⟩⟩)
  -- Step 2: Uniqueness of normalized slice lifts on the connected fiber `K₂`.
  have h_uniq : ∀ {x : K₁} {θ₁ θ₂ : C(K₂, ℝ)}, θ₁ y₀ = 0 → θ₂ y₀ = 0 →
      (∀ y, Circle.exp (θ₁ y) = g (x, y)) → (∀ y, Circle.exp (θ₂ y) = g (x, y)) → θ₁ = θ₂ := by
    intro x θ₁ θ₂ h1₀ h2₀ h1e h2e
    obtain ⟨m, hm⟩ := ContinuousMap.exists_int_forall_eq_add_of_exp_comp_eq
      (f := g.comp ((ContinuousMap.const K₂ x).prodMk (.id K₂)))
      (ContinuousMap.ext h1e) (ContinuousMap.ext h2e)
    have hm0 : (m : ℝ) = 0 := by
      have hy0 := hm y₀; rw [h1₀, h2₀, zero_add] at hy0
      exact (mul_eq_zero.mp hy0.symm).resolve_left Real.two_pi_pos.ne'
    exact ContinuousMap.ext fun y ↦ by simp [hm y, hm0]
  -- Step 3: Patch the unique slice lifts locally via `tube_nbhd_dist_lt` for joint continuity.
  choose θ hθ0 hθexp using fun x : K₁ ↦ show x ∈ S by rw [hS_univ]; exact mem_univ x
  have hcont : Continuous (fun p : K₁ × K₂ ↦ θ p.1 p.2) := by
    rw [continuous_iff_continuousAt]; rintro ⟨x, y⟩
    obtain ⟨U, hUo, hxU, hU⟩ := tube_nbhd_dist_lt g x
    let ψ : K₁ × K₂ → ℝ := fun p ↦ θ x p.2 + Complex.arg ((g p * (g (x, p.2))⁻¹ : Circle) : ℂ)
    have hψ : ContinuousAt ψ (x, y) := ((θ x).continuous.comp continuous_snd).continuousAt.add
      (continuousAt_cArg_mul_inv g.continuous (by fun_prop) (hU x hxU y))
    refine hψ.congr ?_
    filter_upwards [(hUo.prod isOpen_univ).mem_nhds ⟨hxU, mem_univ y⟩] with p hp
    have hθ_eq : θ p.1 = ⟨fun y' ↦ ψ (p.1, y'), (θ x).continuous.add
        (continuous_iff_continuousAt.mpr fun y' ↦ continuousAt_cArg_mul_inv
          (by fun_prop) (by fun_prop) (hU p.1 hp.1 y'))⟩ := by
      refine h_uniq (hθ0 p.1) (by simp [ψ, hθ0 x, hx p.1, hx x]) (hθexp p.1) fun y' ↦ ?_
      change Circle.exp (θ x y' + Complex.arg ((g (p.1, y') * (g (x, y'))⁻¹ : Circle) : ℂ)) = _
      rw [Circle.exp_add, hθexp x y', Circle.exp_arg, mul_comm (g (x, y')), mul_assoc,
        inv_mul_cancel, mul_one]
    exact congrArg (fun f : C(K₂, ℝ) ↦ f p.2) hθ_eq.symm
  exact hasPhaseLift_iff.mpr ⟨⟨fun p ↦ θ p.1 p.2, hcont⟩, fun p ↦ hθexp p.1 p.2⟩

end ContinuousMap

namespace AlgebraicTopology

private abbrev CircleHtpy (X : Type*) [TopologicalSpace X] :=
  Additive (ContinuousMap.Homotopic.Quotient X Circle)

private noncomputable abbrev precompAdd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : CircleHtpy Y →+ CircleHtpy X :=
  (ContinuousMap.Homotopic.Quotient.precompMulHom (G := Circle) f).toAdditive

private lemma precompAdd_id {X : Type*} [TopologicalSpace X] :
    precompAdd (ContinuousMap.id X) = AddMonoidHom.id _ := by simp [precompAdd]

private lemma precompAdd_comp {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    (precompAdd f).comp (precompAdd g) = precompAdd (g.comp f) := by
  ext q; induction q using Additive.rec with | ofMul m =>
  induction m using ContinuousMap.Homotopic.Quotient.ind with | h _ => rfl

private lemma precompAdd_const {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) (q : CircleHtpy Y) : precompAdd (ContinuousMap.const X y₀) q = 0 := by
  induction q using Additive.rec with | ofMul m =>
  induction m using ContinuousMap.Homotopic.Quotient.ind with | h f =>
  exact congrArg Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk_eq_one_iff_hasPhaseLift.mpr
    (ContinuousMap.HasPhaseLift.const (f y₀)))

section BinaryProd
private lemma precomp_prodSliceLeft {K₁ : Type u} {K₂ : Type v} [TopologicalSpace K₁]
    [TopologicalSpace K₂] (y₀ : K₂) (q₁ : CircleHtpy K₁) (q₂ : CircleHtpy K₂) :
    precompAdd ((ContinuousMap.id K₁).prodMk (.const K₁ y₀))
      (precompAdd ContinuousMap.fst q₁ + precompAdd ContinuousMap.snd q₂) = q₁ := by
  rw [map_add, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, precompAdd_comp,
    precompAdd_comp, show ContinuousMap.fst.comp ((ContinuousMap.id K₁).prodMk (.const K₁ y₀)) =
      .id K₁ from rfl, show ContinuousMap.snd.comp ((ContinuousMap.id K₁).prodMk (.const K₁ y₀)) =
      .const K₁ y₀ from rfl, precompAdd_id, AddMonoidHom.id_apply, precompAdd_const, add_zero]

private lemma precomp_prodSliceRight {K₁ : Type u} {K₂ : Type v} [TopologicalSpace K₁]
    [TopologicalSpace K₂] (x₀ : K₁) (q₁ : CircleHtpy K₁) (q₂ : CircleHtpy K₂) :
    precompAdd ((ContinuousMap.const K₂ x₀).prodMk (.id K₂))
      (precompAdd ContinuousMap.fst q₁ + precompAdd ContinuousMap.snd q₂) = q₂ := by
  rw [map_add, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, precompAdd_comp,
    precompAdd_comp, show ContinuousMap.fst.comp ((ContinuousMap.const K₂ x₀).prodMk (.id K₂)) =
      .const K₂ x₀ from rfl, show ContinuousMap.snd.comp ((ContinuousMap.const K₂ x₀).prodMk
      (.id K₂)) = .id K₂ from rfl, precompAdd_id, AddMonoidHom.id_apply, precompAdd_const, zero_add]

private noncomputable def circleHomotopyProdInvHom (K₁ : Type u) (K₂ : Type v)
    [TopologicalSpace K₁] [TopologicalSpace K₂] :
    CircleHtpy K₁ × CircleHtpy K₂ →+ CircleHtpy (K₁ × K₂) :=
  (precompAdd ContinuousMap.fst).comp (.fst _ _) + (precompAdd ContinuousMap.snd).comp (.snd _ _)

private lemma circleHomotopyProdInvHom_bijective (K₁ : Type u) (K₂ : Type v)
    [TopologicalSpace K₁] [ConnectedSpace K₁] [TopologicalSpace K₂] [CompactSpace K₂]
    [ConnectedSpace K₂] : Function.Bijective (circleHomotopyProdInvHom K₁ K₂) := by
  let x₀ : K₁ := Classical.arbitrary K₁; let y₀ : K₂ := Classical.arbitrary K₂
  let i₁ : C(K₁, K₁ × K₂) := (ContinuousMap.id K₁).prodMk (.const K₁ y₀)
  let i₂ : C(K₂, K₁ × K₂) := (ContinuousMap.const K₂ x₀).prodMk (.id K₂)
  let fwd := (precompAdd i₁).prod (precompAdd i₂)
  refine ⟨Function.LeftInverse.injective (g := fwd) fun ⟨q₁, q₂⟩ ↦ Prod.ext
    (precomp_prodSliceLeft y₀ q₁ q₂) (precomp_prodSliceRight x₀ q₁ q₂), fun q ↦ ⟨fwd q, ?_⟩⟩
  induction q using Additive.rec with | ofMul m =>
  induction m using ContinuousMap.Homotopic.Quotient.ind with | h f =>
  refine congrArg Additive.ofMul (ContinuousMap.Homotopic.Quotient.sound ?_)
  let s1 : C(K₁ × K₂, Circle) := (f.comp i₁).comp ContinuousMap.fst
  let s2 : C(K₁ × K₂, Circle) := (f.comp i₂).comp ContinuousMap.snd
  let g : C(K₁ × K₂, Circle) := f * s1⁻¹ * s2⁻¹ * ContinuousMap.const (K₁ × K₂) (f (x₀, y₀))
  have hg := g.hasPhaseLift_of_prod_slice_one x₀ y₀
    (fun x ↦ by simp [g, s1, s2, i₁, i₂]) (fun y ↦ by simp [g, s1, s2, i₁, i₂])
  have hdiv : (f / (s1 * s2)).HasPhaseLift := by
    rw [show f / (s1 * s2) = g * ContinuousMap.const (K₁ × K₂) (f (x₀, y₀))⁻¹ from
      ContinuousMap.ext fun p ↦ by simp [g, div_eq_mul_inv, mul_assoc, mul_comm]]
    exact hg.mul (ContinuousMap.HasPhaseLift.const _)
  simpa [div_mul_cancel, s1, s2, ContinuousMap.comp_assoc] using (ContinuousMap.Homotopic.mul
    (ContinuousMap.hasPhaseLift_iff_homotopic_one.mp hdiv) (.refl (s1 * s2))).symm

variable {K₁ : Type u} {K₂ : Type v} [TopologicalSpace K₁] [ConnectedSpace K₁]
  [TopologicalSpace K₂] [CompactSpace K₂] [ConnectedSpace K₂]

variable (K₁ K₂) in
/-- **Binary Product Theorem for Free Circle Homotopy**: `[K₁ × K₂, S¹] ≃+ [K₁, S¹] × [K₂, S¹]`. -/
noncomputable def circleHomotopyProdEquiv :
    Additive (ContinuousMap.Homotopic.Quotient (K₁ × K₂) Circle) ≃+
      Additive (ContinuousMap.Homotopic.Quotient K₁ Circle) ×
        Additive (ContinuousMap.Homotopic.Quotient K₂ Circle) :=
  (AddEquiv.ofBijective _ (circleHomotopyProdInvHom_bijective K₁ K₂)).symm

variable (K₁ K₂) in
/-- Equational unfolding of `(AlgebraicTopology.circleHomotopyProdEquiv K₁ K₂).symm`. -/
theorem circleHomotopyProdEquiv_def : (circleHomotopyProdEquiv K₁ K₂).symm.toAddMonoidHom =
    ((ContinuousMap.Homotopic.Quotient.precompMulHom ContinuousMap.fst).toAdditive.comp
      (.fst _ _)) + ((ContinuousMap.Homotopic.Quotient.precompMulHom
      ContinuousMap.snd).toAdditive.comp (.snd _ _)) := by ext; rfl

/-- Evaluation of `(AlgebraicTopology.circleHomotopyProdEquiv K₁ K₂).symm`. -/
@[simp, grind =] theorem circleHomotopyProdEquiv_symm_apply
    (q₁ : Additive (ContinuousMap.Homotopic.Quotient K₁ Circle))
    (q₂ : Additive (ContinuousMap.Homotopic.Quotient K₂ Circle)) :
    (circleHomotopyProdEquiv K₁ K₂).symm (q₁, q₂) =
      (ContinuousMap.Homotopic.Quotient.precompMulHom ContinuousMap.fst).toAdditive q₁ +
        (ContinuousMap.Homotopic.Quotient.precompMulHom ContinuousMap.snd).toAdditive q₂ := by rfl

/-- First component of `AlgebraicTopology.circleHomotopyProdEquiv K₁ K₂` via horizontal slice. -/
theorem circleHomotopyProdEquiv_apply_fst (q : Additive (ContinuousMap.Homotopic.Quotient
    (K₁ × K₂) Circle)) (y₀ : K₂) : (circleHomotopyProdEquiv K₁ K₂ q).1 =
    (ContinuousMap.Homotopic.Quotient.precompMulHom
      ((ContinuousMap.id K₁).prodMk (ContinuousMap.const K₁ y₀))).toAdditive q := by
  obtain ⟨⟨_, _⟩, rfl⟩ := (circleHomotopyProdEquiv K₁ K₂).symm.surjective q
  rw [AddEquiv.apply_symm_apply, circleHomotopyProdEquiv_symm_apply, precomp_prodSliceLeft]

/-- Second component of `AlgebraicTopology.circleHomotopyProdEquiv K₁ K₂` via vertical slice. -/
theorem circleHomotopyProdEquiv_apply_snd (q : Additive (ContinuousMap.Homotopic.Quotient
    (K₁ × K₂) Circle)) (x₀ : K₁) : (circleHomotopyProdEquiv K₁ K₂ q).2 =
    (ContinuousMap.Homotopic.Quotient.precompMulHom
      ((ContinuousMap.const K₂ x₀).prodMk (ContinuousMap.id K₂))).toAdditive q := by
  obtain ⟨⟨_, _⟩, rfl⟩ := (circleHomotopyProdEquiv K₁ K₂).symm.surjective q
  rw [AddEquiv.apply_symm_apply, circleHomotopyProdEquiv_symm_apply, precomp_prodSliceRight]

section CohomologyProd
variable [CompactSpace K₁] [T2Space K₁] [T2Space K₂]

variable (K₁ K₂) in
/-- **Binary Product Theorem for Degree-1 Cohomology**:
`ASCohomology (K₁ × K₂) 1 ≃+ ASCohomology K₁ 1 × ASCohomology K₂ 1`. -/
noncomputable def asCohomologyProdEquiv :
    ASCohomology (K₁ × K₂) 1 ≃+ ASCohomology K₁ 1 × ASCohomology K₂ 1 :=
  (compactBruschlinskyEquiv (K₁ × K₂)).symm.trans ((circleHomotopyProdEquiv K₁ K₂).trans
    (AddEquiv.prodCongr (compactBruschlinskyEquiv K₁) (compactBruschlinskyEquiv K₂)))

variable (K₁ K₂) in
/-- Equational unfolding of `AlgebraicTopology.asCohomologyProdEquiv`. -/
theorem asCohomologyProdEquiv_def : asCohomologyProdEquiv K₁ K₂ =
    (compactBruschlinskyEquiv (K₁ × K₂)).symm.trans ((circleHomotopyProdEquiv K₁ K₂).trans
      (AddEquiv.prodCongr (compactBruschlinskyEquiv K₁) (compactBruschlinskyEquiv K₂))) := by rfl

/-- Evaluation of `(AlgebraicTopology.asCohomologyProdEquiv K₁ K₂).symm`. -/
@[simp, grind =] theorem asCohomologyProdEquiv_symm_apply (α₁ : ASCohomology K₁ 1)
    (α₂ : ASCohomology K₂ 1) : (asCohomologyProdEquiv K₁ K₂).symm (α₁, α₂) =
      asCohomologyMap ContinuousMap.fst 1 α₁ + asCohomologyMap ContinuousMap.snd 1 α₂ := by
  change (compactBruschlinskyEquiv (K₁ × K₂)) ((circleHomotopyProdEquiv K₁ K₂).symm
    ((compactBruschlinskyEquiv K₁).symm α₁, (compactBruschlinskyEquiv K₂).symm α₂)) = _
  rw [circleHomotopyProdEquiv_symm_apply, map_add, ← compactBruschlinskyEquiv_naturality,
    ← compactBruschlinskyEquiv_naturality, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- First component of `AlgebraicTopology.asCohomologyProdEquiv K₁ K₂` via horizontal slice. -/
theorem asCohomologyProdEquiv_apply_fst (α : ASCohomology (K₁ × K₂) 1) (y₀ : K₂) :
    (asCohomologyProdEquiv K₁ K₂ α).1 =
      asCohomologyMap ((ContinuousMap.id K₁).prodMk (ContinuousMap.const K₁ y₀)) 1 α := by
  change compactBruschlinskyEquiv K₁ (circleHomotopyProdEquiv K₁ K₂
    ((compactBruschlinskyEquiv (K₁ × K₂)).symm α)).1 = _
  rw [circleHomotopyProdEquiv_apply_fst, ← compactBruschlinskyEquiv_naturality,
    AddEquiv.apply_symm_apply]

/-- Second component of `AlgebraicTopology.asCohomologyProdEquiv K₁ K₂` via vertical slice. -/
theorem asCohomologyProdEquiv_apply_snd (α : ASCohomology (K₁ × K₂) 1) (x₀ : K₁) :
    (asCohomologyProdEquiv K₁ K₂ α).2 =
      asCohomologyMap ((ContinuousMap.const K₂ x₀).prodMk (ContinuousMap.id K₂)) 1 α := by
  change compactBruschlinskyEquiv K₂ (circleHomotopyProdEquiv K₁ K₂
    ((compactBruschlinskyEquiv (K₁ × K₂)).symm α)).2 = _
  rw [circleHomotopyProdEquiv_apply_snd, ← compactBruschlinskyEquiv_naturality,
    AddEquiv.apply_symm_apply]

/-- `AlgebraicTopology.asCohomologyProdEquiv` maps pullback along `fst` to `(α₁, 0)`. -/
@[simp, grind =] theorem asCohomologyProdEquiv_map_fst (α₁ : ASCohomology K₁ 1) :
    asCohomologyProdEquiv K₁ K₂ (asCohomologyMap ContinuousMap.fst 1 α₁) = (α₁, 0) := by
  rw [← AddEquiv.eq_symm_apply, asCohomologyProdEquiv_symm_apply, map_zero, add_zero]

/-- `AlgebraicTopology.asCohomologyProdEquiv` maps pullback along `snd` to `(0, α₂)`. -/
@[simp, grind =] theorem asCohomologyProdEquiv_map_snd (α₂ : ASCohomology K₂ 1) :
    asCohomologyProdEquiv K₁ K₂ (asCohomologyMap ContinuousMap.snd 1 α₂) = (0, α₂) := by
  rw [← AddEquiv.eq_symm_apply, asCohomologyProdEquiv_symm_apply, map_zero, zero_add]
end CohomologyProd
end BinaryProd

/-! ### 2. Finite Product Theorem -/

section FiniteProd
section PiSlice
variable {ι : Type w} [DecidableEq ι] {Z : ι → Type u} [∀ i, TopologicalSpace (Z i)]
  (z₀ : ∀ i, Z i)

/-- Coordinate slice inclusion `Z i → ∀ j, Z j` fixing all other coordinates at `z₀`. -/
def piSlice (i : ι) : C(Z i, ∀ j, Z j) :=
  ⟨Function.update z₀ i, continuous_const.update i continuous_id⟩

/-- Equational unfolding of `AlgebraicTopology.piSlice`. -/
theorem piSlice_def (i : ι) :
    piSlice z₀ i = ⟨Function.update z₀ i, continuous_const.update i continuous_id⟩ := by rfl

/-- Pointwise evaluation of `AlgebraicTopology.piSlice`. -/
@[simp, grind =] theorem piSlice_apply (i : ι) (x : Z i) :
    piSlice z₀ i x = Function.update z₀ i x := by rfl

/-- Composing `ContinuousMap.eval i` with `AlgebraicTopology.piSlice z₀ i` is the identity. -/
@[simp, grind =] theorem eval_comp_piSlice_self (i : ι) :
    (ContinuousMap.eval i).comp (piSlice z₀ i) = ContinuousMap.id (Z i) := by ext x; simp

/-- Composing `ContinuousMap.eval j` (`j ≠ i`) with `AlgebraicTopology.piSlice z₀ i` is constant.
-/
theorem eval_comp_piSlice_ne {i j : ι} (hj : j ≠ i) :
    (ContinuousMap.eval j).comp (piSlice z₀ i) = ContinuousMap.const (Z i) (z₀ j) := by
  ext x; simp [Function.update_of_ne hj]
end PiSlice

private noncomputable def circleHomotopyPiInvHomOfFintype {ι : Type w} [Fintype ι]
    (Z : ι → Type u) [∀ i, TopologicalSpace (Z i)] :
    (∀ i : ι, CircleHtpy (Z i)) →+ CircleHtpy (∀ i, Z i) :=
  ∑ i : ι, (precompAdd (ContinuousMap.eval i)).comp
    (Pi.evalAddMonoidHom (fun j ↦ CircleHtpy (Z j)) i)

private lemma circleHomotopyPiInvHomOfFintype_apply {ι : Type w} [Fintype ι] (Z : ι → Type u)
    [∀ i, TopologicalSpace (Z i)] (q : ∀ i : ι, CircleHtpy (Z i)) :
    circleHomotopyPiInvHomOfFintype Z q = ∑ i : ι, precompAdd (ContinuousMap.eval i) (q i) := by
  simp [circleHomotopyPiInvHomOfFintype, AddMonoidHom.finsetSum_apply]

private lemma circleHomotopyPiInvHomOfFintype_leftInverse {ι : Type w} [Fintype ι]
    [DecidableEq ι] (Z : ι → Type u) [∀ i, TopologicalSpace (Z i)] (z₀ : ∀ i, Z i)
    (q : ∀ i : ι, CircleHtpy (Z i)) (j : ι) :
    precompAdd (piSlice z₀ j) (circleHomotopyPiInvHomOfFintype Z q) = q j := by
  rw [circleHomotopyPiInvHomOfFintype_apply, map_sum, Finset.sum_eq_single j]
  · rw [← AddMonoidHom.comp_apply, precompAdd_comp, eval_comp_piSlice_self, precompAdd_id,
      AddMonoidHom.id_apply]
  · intro i _ hij; rw [← AddMonoidHom.comp_apply, precompAdd_comp,
      eval_comp_piSlice_ne z₀ hij, precompAdd_const]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

private def castContinuousMap {α : Type w} (Z : α → Type u) [∀ a, TopologicalSpace (Z a)]
    {a b : α} (h : a = b) : C(Z a, Z b) := by subst h; exact ContinuousMap.id (Z a)

private lemma eval_eq_cast_eval {α : Type w} (Z : α → Type u) [∀ a, TopologicalSpace (Z a)]
    {a b : α} (h : a = b) : (ContinuousMap.eval a : C(∀ i, Z i, Z a)) =
      (castContinuousMap Z h.symm).comp (ContinuousMap.eval b) := by subst h; rfl

private lemma fin_pi_surjective : ∀ (n : ℕ) (Z : Fin n → Type u)
    [∀ i, TopologicalSpace (Z i)] [∀ i, CompactSpace (Z i)] [∀ i, T2Space (Z i)]
    [∀ i, ConnectedSpace (Z i)], Function.Surjective (circleHomotopyPiInvHomOfFintype Z)
  | 0, Z, _, _, _, _, q => by
    refine ⟨0, ?_⟩; rw [map_zero]
    induction q using Additive.rec with | ofMul m =>
    induction m using ContinuousMap.Homotopic.Quotient.ind with | h f =>
    rw [show f = ContinuousMap.const _ (f fun i ↦ Fin.elim0 i) from
      ContinuousMap.ext fun x ↦ congrArg f (funext fun i ↦ Fin.elim0 i)]
    exact (congrArg Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk_eq_one_iff_hasPhaseLift.mpr
      (ContinuousMap.HasPhaseLift.const _))).symm
  | n + 1, Z, _, _, _, _, q => by
    let e : (∀ i : Fin (n + 1), Z i) ≃ₜ Z 0 × (∀ i : Fin n, Z i.succ) :=
      { toFun := fun x ↦ (x 0, fun i ↦ x i.succ), invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun x ↦ Fin.cons_self_tail x
        right_inv := fun p ↦ Prod.ext rfl (funext fun i ↦ Fin.cons_succ p.1 p.2 i)
        continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun _ ↦ continuous_apply _)
        continuous_invFun := continuous_pi (Fin.cases continuous_fst
          fun i ↦ (continuous_apply i).comp continuous_snd) }
    let qProd := precompAdd ⟨e.symm, e.symm.continuous⟩ q
    let p := circleHomotopyProdEquiv (Z 0) (∀ i : Fin n, Z i.succ) qProd
    have hqProd : precompAdd ContinuousMap.fst p.1 + precompAdd ContinuousMap.snd p.2 = qProd :=
      (circleHomotopyProdEquiv _ _).symm_apply_apply qProd
    obtain ⟨c', hc'⟩ := fin_pi_surjective n (fun i ↦ Z i.succ) p.2
    rw [circleHomotopyPiInvHomOfFintype_apply] at hc'
    refine ⟨Fin.cons p.1 c', ?_⟩
    have hq : q = precompAdd ⟨e, e.continuous⟩ qProd := by
      dsimp only [qProd]; rw [← AddMonoidHom.comp_apply, precompAdd_comp,
        show (⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp ⟨e, e.continuous⟩ = .id _ from
          ContinuousMap.ext fun x ↦ e.left_inv x, precompAdd_id, AddMonoidHom.id_apply]
    let sndM : C(Z 0 × (∀ i : Fin n, Z i.succ), ∀ i : Fin n, Z i.succ) := ContinuousMap.snd
    have hsum : precompAdd sndM p.2 =
        ∑ i : Fin n, precompAdd ((ContinuousMap.eval i).comp sndM) (c' i) := by
      rw [← hc', map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← AddMonoidHom.comp_apply, precompAdd_comp]
    rw [hq, ← hqProd, map_add, hsum, map_sum, circleHomotopyPiInvHomOfFintype_apply,
      Fin.sum_univ_succ]; congr 1
    · rw [← AddMonoidHom.comp_apply, precompAdd_comp]; rfl
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← AddMonoidHom.comp_apply, precompAdd_comp, Fin.cons_succ]; rfl

private lemma circleHomotopyPiInvHomOfFintype_bijective {ι : Type w} [Fintype ι]
    (Z : ι → Type u) [∀ i, TopologicalSpace (Z i)] [∀ i, CompactSpace (Z i)]
    [∀ i, T2Space (Z i)] [∀ i, ConnectedSpace (Z i)] :
    Function.Bijective (circleHomotopyPiInvHomOfFintype Z) := by
  classical
  let z₀ : ∀ i, Z i := Classical.arbitrary _
  refine ⟨fun q₁ q₂ h ↦ funext fun j ↦ ?_, fun q ↦ ?_⟩
  · rw [← circleHomotopyPiInvHomOfFintype_leftInverse Z z₀ q₁ j,
      ← circleHomotopyPiInvHomOfFintype_leftInverse Z z₀ q₂ j, h]
  · let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let h := Homeomorph.piCongrLeft (Y := Z) e
    let uInv : C(∀ i, Z i, ∀ k, Z (e k)) := ⟨h.symm, h.symm.continuous⟩
    obtain ⟨c, hc⟩ := fin_pi_surjective (Fintype.card ι) (fun k ↦ Z (e k))
      (precompAdd ⟨h, h.continuous⟩ q)
    rw [circleHomotopyPiInvHomOfFintype_apply] at hc
    refine ⟨fun i ↦ precompAdd (castContinuousMap Z (e.apply_symm_apply i).symm) (c (e.symm i)),
      ?_⟩
    have hq_id : precompAdd uInv (precompAdd ⟨h, h.continuous⟩ q) = q := by
      rw [← AddMonoidHom.comp_apply, precompAdd_comp, show (⟨h, h.continuous⟩ : C(_, _)).comp
        uInv = .id _ from ContinuousMap.ext fun x ↦ h.apply_symm_apply x, precompAdd_id,
        AddMonoidHom.id_apply]
    rw [← (congrArg (precompAdd uInv) hc).trans hq_id,
      circleHomotopyPiInvHomOfFintype_apply, map_sum]
    refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, precompAdd_comp, precompAdd_comp,
      show (ContinuousMap.eval (e.symm i)).comp uInv = ContinuousMap.eval (e (e.symm i)) from rfl,
      eval_eq_cast_eval Z (e.apply_symm_apply i)]

variable {ι : Type w} [Fintype ι] (Z : ι → Type u) [∀ i, TopologicalSpace (Z i)]
  [∀ i, CompactSpace (Z i)] [∀ i, T2Space (Z i)] [∀ i, ConnectedSpace (Z i)]

/-- **Finite Product Theorem for Free Circle Homotopy**: `[Π i, Z i, S¹] ≃+ Π i, [Z i, S¹]`. -/
noncomputable def circleHomotopyPiEquivOfFintype :
    Additive (ContinuousMap.Homotopic.Quotient (∀ i, Z i) Circle) ≃+
      ∀ i : ι, Additive (ContinuousMap.Homotopic.Quotient (Z i) Circle) :=
  (AddEquiv.ofBijective _ (circleHomotopyPiInvHomOfFintype_bijective Z)).symm

/-- Equational unfolding of `(AlgebraicTopology.circleHomotopyPiEquivOfFintype Z).symm`. -/
theorem circleHomotopyPiEquivOfFintype_def :
    (circleHomotopyPiEquivOfFintype Z).symm.toAddMonoidHom = ∑ i : ι,
      (ContinuousMap.Homotopic.Quotient.precompMulHom (ContinuousMap.eval i)).toAdditive.comp
        (Pi.evalAddMonoidHom
          (fun j ↦ Additive (ContinuousMap.Homotopic.Quotient (Z j) Circle)) i) := by ext q; rfl

/-- Evaluation of `(AlgebraicTopology.circleHomotopyPiEquivOfFintype Z).symm`. -/
@[simp, grind =] theorem circleHomotopyPiEquivOfFintype_symm_apply
    (q : ∀ i : ι, Additive (ContinuousMap.Homotopic.Quotient (Z i) Circle)) :
    (circleHomotopyPiEquivOfFintype Z).symm q = ∑ i : ι,
      (ContinuousMap.Homotopic.Quotient.precompMulHom (ContinuousMap.eval i)).toAdditive (q i) :=
  circleHomotopyPiInvHomOfFintype_apply Z q

/-- Component evaluation of `AlgebraicTopology.circleHomotopyPiEquivOfFintype Z` via `piSlice`. -/
theorem circleHomotopyPiEquivOfFintype_apply [DecidableEq ι]
    (q : Additive (ContinuousMap.Homotopic.Quotient (∀ i, Z i) Circle)) (z₀ : ∀ i, Z i) (i : ι) :
    circleHomotopyPiEquivOfFintype Z q i =
      (ContinuousMap.Homotopic.Quotient.precompMulHom (piSlice z₀ i)).toAdditive q := by
  obtain ⟨c, rfl⟩ := (circleHomotopyPiEquivOfFintype Z).symm.surjective q
  rw [AddEquiv.apply_symm_apply]; exact (circleHomotopyPiInvHomOfFintype_leftInverse Z z₀ c i).symm

/-- **Finite Product Theorem for Degree-1 Cohomology**:
`ASCohomology (Π i, Z i) 1 ≃+ Π i, ASCohomology (Z i) 1`. -/
noncomputable def asCohomologyPiEquivOfFintype :
    ASCohomology (∀ i, Z i) 1 ≃+ ∀ i : ι, ASCohomology (Z i) 1 :=
  (compactBruschlinskyEquiv (∀ i, Z i)).symm.trans ((circleHomotopyPiEquivOfFintype Z).trans
    (AddEquiv.piCongrRight fun i ↦ compactBruschlinskyEquiv (Z i)))

/-- Equational unfolding of `AlgebraicTopology.asCohomologyPiEquivOfFintype`. -/
theorem asCohomologyPiEquivOfFintype_def :
    asCohomologyPiEquivOfFintype Z = (compactBruschlinskyEquiv (∀ i, Z i)).symm.trans
      ((circleHomotopyPiEquivOfFintype Z).trans
        (AddEquiv.piCongrRight fun i ↦ compactBruschlinskyEquiv (Z i))) := by rfl

/-- Evaluation of `(AlgebraicTopology.asCohomologyPiEquivOfFintype Z).symm`. -/
@[simp, grind =] theorem asCohomologyPiEquivOfFintype_symm_apply
    (α : ∀ i : ι, ASCohomology (Z i) 1) : (asCohomologyPiEquivOfFintype Z).symm α =
      ∑ i : ι, asCohomologyMap (ContinuousMap.eval i) 1 (α i) := by
  change (compactBruschlinskyEquiv (∀ i, Z i)) ((circleHomotopyPiEquivOfFintype Z).symm
    (fun i ↦ (compactBruschlinskyEquiv (Z i)).symm (α i))) = _
  rw [circleHomotopyPiEquivOfFintype_symm_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← compactBruschlinskyEquiv_naturality, AddEquiv.apply_symm_apply]

/-- Component evaluation of `AlgebraicTopology.asCohomologyPiEquivOfFintype Z` via `piSlice`. -/
theorem asCohomologyPiEquivOfFintype_apply [DecidableEq ι]
    (α : ASCohomology (∀ i, Z i) 1) (z₀ : ∀ i, Z i) (i : ι) :
    asCohomologyPiEquivOfFintype Z α i = asCohomologyMap (piSlice z₀ i) 1 α := by
  change compactBruschlinskyEquiv (Z i)
      (circleHomotopyPiEquivOfFintype Z ((compactBruschlinskyEquiv (∀ j, Z j)).symm α) i) = _
  rw [circleHomotopyPiEquivOfFintype_apply, ← compactBruschlinskyEquiv_naturality,
    AddEquiv.apply_symm_apply]

/-- `AlgebraicTopology.asCohomologyPiEquivOfFintype Z` maps `asCohomologyMap (eval i) 1 α` to
`Pi.single i α`. -/
@[simp, grind =] theorem asCohomologyPiEquivOfFintype_map_eval [DecidableEq ι] (i : ι)
    (α : ASCohomology (Z i) 1) : asCohomologyPiEquivOfFintype Z
      (asCohomologyMap (ContinuousMap.eval i) 1 α) = Pi.single i α := by
  rw [← AddEquiv.eq_symm_apply, asCohomologyPiEquivOfFintype_symm_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

end FiniteProd

/-! ### 3. Arbitrary Product Theorem and Direct-Sum Pullback Criterion -/

section ArbitraryProd

private noncomputable def directSumMapAddEquiv {ι : Type w} {α β : ι → Type*}
    [∀ i, AddCommMonoid (α i)] [∀ i, AddCommMonoid (β i)] (e : ∀ i, α i ≃+ β i) :
    (⨁ i, α i) ≃+ ⨁ i, β i :=
  let _ : DecidableEq ι := Classical.decEq ι
  { toFun := DirectSum.map fun i ↦ (e i).toAddMonoidHom
    invFun := DirectSum.map fun i ↦ (e i).symm.toAddMonoidHom
    left_inv := fun x ↦ by induction x using DirectSum.induction_on with
      | zero => simp | of _ _ => simp | add _ _ hx hy => rw [map_add, map_add, hx, hy]
    right_inv := fun x ↦ by induction x using DirectSum.induction_on with
      | zero => simp | of _ _ => simp | add _ _ hx hy => rw [map_add, map_add, hx, hy]
    map_add' := fun _ _ ↦ map_add _ _ _ }

private noncomputable def circleHomotopyPiDirectHom {ι : Type w} [DecidableEq ι]
    (Z : ι → Type u) [∀ i, TopologicalSpace (Z i)] :
    (⨁ i : ι, CircleHtpy (Z i)) →+ CircleHtpy (∀ i, Z i) :=
  DirectSum.toAddMonoid fun i ↦ precompAdd (ContinuousMap.eval i)

private lemma circleHomotopyPiDirectHom_eval_slice {ι : Type w} [DecidableEq ι]
    (Z : ι → Type u) [∀ i, TopologicalSpace (Z i)] (z₀ : ∀ i, Z i)
    (c : ⨁ i : ι, CircleHtpy (Z i)) (j : ι) :
    precompAdd (piSlice z₀ j) (circleHomotopyPiDirectHom Z c) = c j := by
  induction c using DirectSum.induction_on with
  | zero => simp
  | of i α =>
    rw [circleHomotopyPiDirectHom, DirectSum.toAddMonoid_of, ← AddMonoidHom.comp_apply,
      precompAdd_comp]
    by_cases hij : i = j
    · subst hij; rw [eval_comp_piSlice_self, precompAdd_id, AddMonoidHom.id_apply,
        DirectSum.of_eq_same]
    · rw [eval_comp_piSlice_ne z₀ hij, precompAdd_const, DirectSum.of_eq_of_ne i j _ (Ne.symm hij)]
  | add x y hx hy => rw [map_add, map_add, DirectSum.add_apply, hx, hy]

private lemma circleHomotopyPiDirectHom_bijective {ι : Type w} [DecidableEq ι]
    (Z : ι → Type u) [∀ i, TopologicalSpace (Z i)] [∀ i, CompactSpace (Z i)]
    [∀ i, T2Space (Z i)] [∀ i, ConnectedSpace (Z i)] :
    Function.Bijective (circleHomotopyPiDirectHom Z) := by
  let z₀ : ∀ i, Z i := Classical.arbitrary _
  refine ⟨fun c₁ c₂ h ↦ DirectSum.ext fun j ↦ ?_, fun q ↦ ?_⟩
  -- Step 1: Injectivity via evaluation along each coordinate slice `piSlice z₀ j`.
  · rw [← circleHomotopyPiDirectHom_eval_slice Z z₀ c₁ j,
      ← circleHomotopyPiDirectHom_eval_slice Z z₀ c₂ j, h]
  -- Step 2: Surjectivity by finite-subcover cylinder truncation and
  -- `circleHomotopyPiEquivOfFintype`.
  · induction q using Additive.rec with | ofMul m =>
    induction m using ContinuousMap.Homotopic.Quotient.ind with | h f =>
    choose I u hu hsub using fun x : ∀ i, Z i ↦ (isOpen_pi_iff.mp
      (Metric.isOpen_ball.preimage f.continuous)) x
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))
    let W : (∀ i, Z i) → Set (∀ i, Z i) := fun x ↦ (I x : Set ι).pi (u x)
    obtain ⟨T, hTcov⟩ := isCompact_univ.elim_finite_subcover W
      (fun x ↦ isOpen_set_pi (I x).finite_toSet fun i hi ↦ (hu x i hi).1)
      (fun x _ ↦ mem_iUnion.mpr ⟨x, fun i hi ↦ (hu x i hi).2⟩)
    let S : Finset ι := T.biUnion I
    let restrictS : C(∀ i, Z i, ∀ i : ↥S, Z i.1) :=
      ⟨fun x i ↦ x i.1, continuous_pi fun i ↦ continuous_apply i.1⟩
    let extendS : C(∀ i : ↥S, Z i.1, ∀ i, Z i) :=
      ⟨fun y i ↦ if hi : i ∈ S then y ⟨i, hi⟩ else z₀ i, continuous_pi fun i ↦ by
        by_cases hi : i ∈ S <;> simp [hi, continuous_apply, continuous_const]⟩
    have hnorm : ∀ x : ∀ i, Z i,
        ‖(f x : ℂ) - ((f.comp (extendS.comp restrictS)) x : ℂ)‖ < 2 := fun x ↦ by
      obtain ⟨t, htT, hxt⟩ := mem_iUnion₂.mp (hTcov (mem_univ x))
      have htrunc : extendS (restrictS x) ∈ W t := fun i hi ↦ by
        have hiS : i ∈ S := Finset.mem_biUnion.mpr ⟨t, htT, hi⟩
        simpa [extendS, restrictS, hiS] using hxt i hi
      change ‖(f x : ℂ) - (f (extendS (restrictS x)) : ℂ)‖ < 2
      rw [← ContinuousMap.circle_dist_eq]
      linarith [dist_triangle_right (f x) (f (extendS (restrictS x))) (f t),
        Metric.mem_ball.mp (hsub t hxt), Metric.mem_ball.mp (hsub t htrunc)]
    obtain ⟨c, hc⟩ := (circleHomotopyPiEquivOfFintype (fun i : ↥S ↦ Z i.1)).symm.surjective
      (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk (f.comp extendS)))
    refine ⟨∑ i : ↥S, DirectSum.of _ i.1 (c i), ?_⟩
    have hq_eq : Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk f) =
        precompAdd restrictS (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk
          (f.comp extendS))) := congrArg Additive.ofMul
      (ContinuousMap.Homotopic.Quotient.sound (ContinuousMap.homotopic_of_norm_sub_lt hnorm))
    rw [hq_eq, ← hc, circleHomotopyPiEquivOfFintype_symm_apply, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [circleHomotopyPiDirectHom, DirectSum.toAddMonoid_of, ← AddMonoidHom.comp_apply,
        precompAdd_comp]; rfl

variable {ι : Type w} (Z : ι → Type u) [∀ i, TopologicalSpace (Z i)]
  [∀ i, CompactSpace (Z i)] [∀ i, T2Space (Z i)] [∀ i, ConnectedSpace (Z i)]

/-- **Arbitrary Product Theorem for Free Circle Homotopy**: `⨁ i, [Z i, S¹] ≃+ [Π i, Z i, S¹]`.
-/
noncomputable def circleHomotopyPiEquiv :
    (⨁ i : ι, Additive (ContinuousMap.Homotopic.Quotient (Z i) Circle)) ≃+
      Additive (ContinuousMap.Homotopic.Quotient (∀ i, Z i) Circle) :=
  let _ : DecidableEq ι := Classical.decEq ι
  AddEquiv.ofBijective (circleHomotopyPiDirectHom Z) (circleHomotopyPiDirectHom_bijective Z)

/-- Evaluation of `AlgebraicTopology.circleHomotopyPiEquiv Z` on `DirectSum.of _ i q`. -/
@[simp, grind =] theorem circleHomotopyPiEquiv_of [d : DecidableEq ι] (i : ι)
    (q : Additive (ContinuousMap.Homotopic.Quotient (Z i) Circle)) :
    circleHomotopyPiEquiv Z (DirectSum.of _ i q) =
      (ContinuousMap.Homotopic.Quotient.precompMulHom (ContinuousMap.eval i)).toAdditive q := by
  obtain rfl := Subsingleton.elim d (Classical.decEq ι); let _ : DecidableEq ι := Classical.decEq ι
  change circleHomotopyPiDirectHom Z (DirectSum.of _ i q) = _
  rw [circleHomotopyPiDirectHom, DirectSum.toAddMonoid_of]

/-- Equational unfolding of `AlgebraicTopology.circleHomotopyPiEquiv`. -/
theorem circleHomotopyPiEquiv_def [DecidableEq ι] :
    (circleHomotopyPiEquiv Z).toAddMonoidHom = DirectSum.toAddMonoid fun i ↦
      (ContinuousMap.Homotopic.Quotient.precompMulHom (ContinuousMap.eval i)).toAdditive := by
  refine DirectSum.addHom_ext fun i q ↦ ?_
  change circleHomotopyPiEquiv Z (DirectSum.of _ i q) = _
  rw [circleHomotopyPiEquiv_of, DirectSum.toAddMonoid_of]

/-- Component evaluation of `(AlgebraicTopology.circleHomotopyPiEquiv Z).symm` via `piSlice`. -/
theorem circleHomotopyPiEquiv_symm_apply [d : DecidableEq ι]
    (q : Additive (ContinuousMap.Homotopic.Quotient (∀ i, Z i) Circle)) (z₀ : ∀ i, Z i) (i : ι) :
    (circleHomotopyPiEquiv Z).symm q i =
      (ContinuousMap.Homotopic.Quotient.precompMulHom (piSlice z₀ i)).toAdditive q := by
  obtain ⟨c, rfl⟩ := (circleHomotopyPiEquiv Z).surjective q
  rw [AddEquiv.symm_apply_apply]; obtain rfl := Subsingleton.elim d (Classical.decEq ι)
  exact (@circleHomotopyPiDirectHom_eval_slice ι (Classical.decEq ι) Z _ z₀ c i).symm

/-- **Arbitrary Product Theorem for Degree-1 Cohomology**:
`(⨁ i, ASCohomology (Z i) 1) ≃+ ASCohomology (Π i, Z i) 1`. -/
noncomputable def asCohomologyPiEquiv :
    (⨁ i : ι, ASCohomology (Z i) 1) ≃+ ASCohomology (∀ i, Z i) 1 :=
  (directSumMapAddEquiv fun i ↦ (compactBruschlinskyEquiv (Z i)).symm).trans
    ((circleHomotopyPiEquiv Z).trans (compactBruschlinskyEquiv (∀ i, Z i)))

/-- Evaluation of `AlgebraicTopology.asCohomologyPiEquiv Z` on `DirectSum.of _ i α`. -/
@[simp, grind =] theorem asCohomologyPiEquiv_of [d : DecidableEq ι] (i : ι)
    (α : ASCohomology (Z i) 1) :
    asCohomologyPiEquiv Z (DirectSum.of _ i α) = asCohomologyMap (ContinuousMap.eval i) 1 α := by
  obtain rfl := Subsingleton.elim d (Classical.decEq ι); let _ : DecidableEq ι := Classical.decEq ι
  change (compactBruschlinskyEquiv (∀ j, Z j)) (circleHomotopyPiEquiv Z
      (DirectSum.map (fun j ↦ (compactBruschlinskyEquiv (Z j)).symm.toAddMonoidHom)
        (DirectSum.of _ i α))) = _
  rw [DirectSum.map_of, circleHomotopyPiEquiv_of,
    ← compactBruschlinskyEquiv_naturality, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]

/-- Equational unfolding of `AlgebraicTopology.asCohomologyPiEquiv`. -/
theorem asCohomologyPiEquiv_def [DecidableEq ι] :
    (asCohomologyPiEquiv Z).toAddMonoidHom =
      DirectSum.toAddMonoid fun i ↦ asCohomologyMap (ContinuousMap.eval i) 1 := by
  refine DirectSum.addHom_ext fun i α ↦ ?_
  change asCohomologyPiEquiv Z (DirectSum.of _ i α) = _
  rw [asCohomologyPiEquiv_of, DirectSum.toAddMonoid_of]

/-- Component evaluation of `(AlgebraicTopology.asCohomologyPiEquiv Z).symm` via `piSlice`. -/
theorem asCohomologyPiEquiv_symm_apply [DecidableEq ι]
    (α : ASCohomology (∀ i, Z i) 1) (z₀ : ∀ i, Z i) (i : ι) :
    (asCohomologyPiEquiv Z).symm α i = asCohomologyMap (piSlice z₀ i) 1 α := by
  change compactBruschlinskyEquiv (Z i)
      ((circleHomotopyPiEquiv Z).symm ((compactBruschlinskyEquiv (∀ j, Z j)).symm α) i) = _
  rw [circleHomotopyPiEquiv_symm_apply _ _ z₀ i, ← compactBruschlinskyEquiv_naturality,
    AddEquiv.apply_symm_apply]

/-- Pullback naturality of `AlgebraicTopology.asCohomologyPiEquiv` along `F : C(K, ∀ i, Z i)`. -/
theorem asCohomologyMap_pi_of [DecidableEq ι] {K : Type v} [TopologicalSpace K]
    (F : C(K, ∀ i, Z i)) (i : ι) (α : ASCohomology (Z i) 1) :
    asCohomologyMap F 1 (asCohomologyPiEquiv Z (DirectSum.of _ i α)) =
      asCohomologyMap ((ContinuousMap.eval i).comp F) 1 α := by
  rw [asCohomologyPiEquiv_of, ← AddMonoidHom.comp_apply, ← asCohomologyMap_comp]

/-- Factoring `asCohomologyMap F 1` through `AlgebraicTopology.asCohomologyPiEquiv Z`. -/
theorem asCohomologyMap_pi_comp_equiv [DecidableEq ι] {K : Type v} [TopologicalSpace K]
    (F : C(K, ∀ i, Z i)) :
    (asCohomologyMap F 1).comp (asCohomologyPiEquiv Z).toAddMonoidHom =
      DirectSum.toAddMonoid fun i ↦ asCohomologyMap ((ContinuousMap.eval i).comp F) 1 := by
  refine DirectSum.addHom_ext fun i α ↦ ?_
  change asCohomologyMap F 1 (asCohomologyPiEquiv Z (DirectSum.of _ i α)) = _
  rw [asCohomologyMap_pi_of, DirectSum.toAddMonoid_of]

/-- `asCohomologyMap F 1` is bijective iff `DirectSum.toAddMonoid` of coordinate pullbacks is. -/
theorem asCohomologyMap_pi_bijective_iff [DecidableEq ι] {K : Type v} [TopologicalSpace K]
    (F : C(K, ∀ i, Z i)) : Function.Bijective (asCohomologyMap F 1) ↔
      Function.Bijective
        (DirectSum.toAddMonoid fun i ↦ asCohomologyMap ((ContinuousMap.eval i).comp F) 1) := by
  rw [← asCohomologyMap_pi_comp_equiv Z F, AddMonoidHom.coe_comp]
  exact ((asCohomologyPiEquiv Z).bijective.of_comp_iff (asCohomologyMap F 1)).symm

end ArbitraryProd

/-! ### 4. Rational Tensor Product and Direct-Sum Basis Corollaries -/

section RationalTensor

variable {ι : Type w} (Z : ι → Type u) [∀ i, TopologicalSpace (Z i)]
  [∀ i, CompactSpace (Z i)] [∀ i, T2Space (Z i)] [∀ i, ConnectedSpace (Z i)]

/-- Rationalized arbitrary-product isomorphism in degree-1 cohomology:
`(⨁ i, ℚ ⊗[ℤ] ASCohomology (Z i) 1) ≃ₗ[ℚ] ℚ ⊗[ℤ] ASCohomology (Π i, Z i) 1`. -/
noncomputable def asCohomologyPiRatEquiv [DecidableEq ι] :
    (⨁ i : ι, ℚ ⊗[ℤ] ASCohomology (Z i) 1) ≃ₗ[ℚ] ℚ ⊗[ℤ] ASCohomology (∀ i, Z i) 1 :=
  (TensorProduct.directSumRight ℤ ℚ ℚ (fun i ↦ ASCohomology (Z i) 1)).symm.trans
    ((asCohomologyPiEquiv Z).toIntLinearEquiv.baseChange ℤ ℚ _ _)

/-- Equational unfolding of `AlgebraicTopology.asCohomologyPiRatEquiv`. -/
theorem asCohomologyPiRatEquiv_def [DecidableEq ι] : asCohomologyPiRatEquiv Z =
    (TensorProduct.directSumRight ℤ ℚ ℚ (fun i ↦ ASCohomology (Z i) 1)).symm.trans
      ((asCohomologyPiEquiv Z).toIntLinearEquiv.baseChange ℤ ℚ _ _) := by rfl

/-- Evaluation of `AlgebraicTopology.asCohomologyPiRatEquiv Z` on `DirectSum.lof`. -/
@[simp, grind =] theorem asCohomologyPiRatEquiv_lof [DecidableEq ι] (i : ι)
    (x : ℚ ⊗[ℤ] ASCohomology (Z i) 1) :
    asCohomologyPiRatEquiv Z (DirectSum.lof ℚ ι (fun i ↦ ℚ ⊗[ℤ] ASCohomology (Z i) 1) i x) =
      ((asCohomologyMap (ContinuousMap.eval i) 1).toIntLinearMap.baseChange ℚ) x := by
  induction x using TensorProduct.inductionOn with
  | tmul q α =>
    rw [asCohomologyPiRatEquiv_def, LinearEquiv.trans_apply,
      TensorProduct.directSumRight_symm_lof_tmul, LinearEquiv.baseChange_tmul,
      AddEquiv.coe_toIntLinearEquiv, DirectSum.lof_eq_of, asCohomologyPiEquiv_of,
      LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Evaluation of `AlgebraicTopology.asCohomologyPiRatEquiv Z` on pure tensors in `DirectSum.of`.
-/
@[simp, grind =] theorem asCohomologyPiRatEquiv_of_tmul [DecidableEq ι] (i : ι) (q : ℚ)
    (α : ASCohomology (Z i) 1) :
    asCohomologyPiRatEquiv Z (DirectSum.of (fun i ↦ ℚ ⊗[ℤ] ASCohomology (Z i) 1) i (q ⊗ₜ[ℤ] α)) =
      q ⊗ₜ[ℤ] asCohomologyMap (ContinuousMap.eval i) 1 α := by
  rw [← DirectSum.lof_eq_of ℚ ι (fun i ↦ ℚ ⊗[ℤ] ASCohomology (Z i) 1) i (q ⊗ₜ[ℤ] α),
    asCohomologyPiRatEquiv_lof, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap]

/-- Factoring `(asCohomologyMap F 1).toIntLinearMap.baseChange ℚ` through
`AlgebraicTopology.asCohomologyPiRatEquiv Z`. -/
theorem asCohomologyMap_pi_baseChange_rat_comp_equiv [DecidableEq ι] {K : Type v}
    [TopologicalSpace K] (F : C(K, ∀ i, Z i)) :
    ((asCohomologyMap F 1).toIntLinearMap.baseChange ℚ).comp
        (asCohomologyPiRatEquiv Z).toLinearMap =
      DirectSum.toModule ℚ ι (ℚ ⊗[ℤ] ASCohomology K 1) fun i ↦
        (asCohomologyMap ((ContinuousMap.eval i).comp F) 1).toIntLinearMap.baseChange ℚ := by
  refine DirectSum.linearMap_ext ℚ fun i ↦ LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul q α =>
    change ((asCohomologyMap F 1).toIntLinearMap.baseChange ℚ) (asCohomologyPiRatEquiv Z
        (DirectSum.lof ℚ ι (fun i ↦ ℚ ⊗[ℤ] ASCohomology (Z i) 1) i (q ⊗ₜ[ℤ] α))) =
      (DirectSum.toModule ℚ ι (ℚ ⊗[ℤ] ASCohomology K 1) _)
        (DirectSum.lof ℚ ι (fun i ↦ ℚ ⊗[ℤ] ASCohomology (Z i) 1) i (q ⊗ₜ[ℤ] α))
    rw [asCohomologyPiRatEquiv_lof, DirectSum.toModule_lof, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]; simp [asCohomologyMap_comp]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Rational base-change `(asCohomologyMap F 1).toIntLinearMap.baseChange ℚ` is bijective iff
the induced `DirectSum.toModule` map from `⨁ i, ℚ ⊗[ℤ] ASCohomology (Z i) 1` is bijective. -/
theorem asCohomologyMap_pi_baseChange_rat_bijective_iff [DecidableEq ι] {K : Type v}
    [TopologicalSpace K] (F : C(K, ∀ i, Z i)) :
    Function.Bijective ((asCohomologyMap F 1).toIntLinearMap.baseChange ℚ) ↔
      Function.Bijective (DirectSum.toModule ℚ ι (ℚ ⊗[ℤ] ASCohomology K 1) fun i ↦
        (asCohomologyMap ((ContinuousMap.eval i).comp F) 1).toIntLinearMap.baseChange ℚ) := by
  rw [← asCohomologyMap_pi_baseChange_rat_comp_equiv Z F, LinearMap.coe_comp, LinearEquiv.coe_coe]
  exact ((asCohomologyPiRatEquiv Z).bijective.of_comp_iff _).symm

/-- **Rational Direct-Sum Basis Criterion**: given `ℚ`-bases
`b i : Module.Basis (κ i) ℚ (ℚ ⊗[ℤ] ASCohomology (Z i) 1)`, rational pullback along `F` is
bijective iff the mapped basis vectors form a `ℚ`-linearly independent spanning family. -/
theorem asCohomologyMap_pi_baseChange_rat_bijective_iff_basis {K : Type v} [TopologicalSpace K]
    (F : C(K, ∀ i, Z i)) {κ : ι → Type*}
    (b : ∀ i, Module.Basis (κ i) ℚ (ℚ ⊗[ℤ] ASCohomology (Z i) 1)) :
    Function.Bijective ((asCohomologyMap F 1).toIntLinearMap.baseChange ℚ) ↔
      LinearIndependent ℚ (fun p : Σ i, κ i ↦
        ((asCohomologyMap ((ContinuousMap.eval p.1).comp F) 1).toIntLinearMap.baseChange ℚ)
          (b p.1 p.2)) ∧
      Submodule.span ℚ (Set.range fun p : Σ i, κ i ↦
        ((asCohomologyMap ((ContinuousMap.eval p.1).comp F) 1).toIntLinearMap.baseChange ℚ)
          (b p.1 p.2)) = ⊤ := by
  classical
  rw [asCohomologyMap_pi_baseChange_rat_bijective_iff]
  let B := DFinsupp.basis b
  let w : (Σ i, κ i) → ℚ ⊗[ℤ] ASCohomology K 1 := fun p ↦
    ((asCohomologyMap ((ContinuousMap.eval p.1).comp F) 1).toIntLinearMap.baseChange ℚ)
      (b p.1 p.2)
  let D := DirectSum.toModule ℚ ι (ℚ ⊗[ℤ] ASCohomology K 1) fun i ↦
    (asCohomologyMap ((ContinuousMap.eval i).comp F) 1).toIntLinearMap.baseChange ℚ
  have hBp : ∀ p : Σ i, κ i, D (B p) = w p := fun ⟨i, k⟩ ↦ by
    have hB_eq : B ⟨i, k⟩ = DirectSum.lof ℚ ι (fun i ↦ ℚ ⊗[ℤ] ASCohomology (Z i) 1) i (b i k) := by
      refine Module.Basis.apply_eq_iff.mpr ?_
      change (sigmaFinsuppLequivDFinsupp ℚ).symm ((DFinsupp.mapRange.linearEquiv fun j ↦
        (b j).repr) (DFinsupp.single i (b i k))) = Finsupp.single ⟨i, k⟩ 1
      rw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single, Module.Basis.repr_self,
        LinearEquiv.symm_apply_eq]
      exact (sigmaFinsuppEquivDFinsupp_single (⟨i, k⟩ : Σ j, κ j) (1 : ℚ)).symm
    rw [hB_eq, DirectSum.toModule_lof]
  have hcomp : D.comp B.repr.symm.toLinearMap = Finsupp.linearCombination ℚ w := by
    ext p; simp [hBp]
  rw [show Function.Bijective D ↔ Function.Bijective (Finsupp.linearCombination ℚ w) by
    rw [← hcomp, LinearMap.coe_comp, LinearEquiv.coe_coe]
    exact (B.repr.symm.bijective.of_comp_iff D).symm]
  refine ⟨fun h ↦ ⟨linearIndependent_iff_injective_finsuppLinearCombination.mpr h.1,
    by rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top]; exact h.2⟩, fun h ↦
    ⟨linearIndependent_iff_injective_finsuppLinearCombination.mp h.1,
      by rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]; exact h.2⟩⟩

/-- When `ASCohomology (Z i) 1 ≃+ ℤ`, `(asCohomologyMap F 1).toIntLinearMap.baseChange ℚ` is
bijective iff `(1 : ℚ) ⊗ₜ[ℤ] asCohomologyMap ((ContinuousMap.eval i).comp F) 1 ((e i).symm 1)` is
a `ℚ`-basis. -/
theorem asCohomologyMap_pi_baseChange_rat_bijective_iff_intEquiv {K : Type v} [TopologicalSpace K]
    (F : C(K, ∀ i, Z i)) (e : ∀ i, ASCohomology (Z i) 1 ≃+ ℤ) :
    Function.Bijective ((asCohomologyMap F 1).toIntLinearMap.baseChange ℚ) ↔
      LinearIndependent ℚ (fun i ↦
        (1 : ℚ) ⊗ₜ[ℤ] asCohomologyMap ((ContinuousMap.eval i).comp F) 1 ((e i).symm 1)) ∧
      Submodule.span ℚ (Set.range fun i ↦
        (1 : ℚ) ⊗ₜ[ℤ] asCohomologyMap ((ContinuousMap.eval i).comp F) 1 ((e i).symm 1)) = ⊤ := by
  let b : ∀ i, Module.Basis Unit ℚ (ℚ ⊗[ℤ] ASCohomology (Z i) 1) := fun i ↦
    (Module.Basis.singleton Unit ℚ).map
      (((e i).toIntLinearEquiv.baseChange ℤ ℚ (ASCohomology (Z i) 1) ℤ).trans
        (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)).symm
  have hval : ∀ p : Σ _ : ι, Unit,
      ((asCohomologyMap ((ContinuousMap.eval p.1).comp F) 1).toIntLinearMap.baseChange ℚ)
        (b p.1 p.2) =
      (1 : ℚ) ⊗ₜ[ℤ] asCohomologyMap ((ContinuousMap.eval p.1).comp F) 1 ((e p.1).symm 1) := by
    rintro ⟨i, ⟨⟩⟩; simp [b, Module.Basis.map_apply, Module.Basis.singleton_apply]
  let v : ι → ℚ ⊗[ℤ] ASCohomology K 1 := fun i ↦
    (1 : ℚ) ⊗ₜ[ℤ] asCohomologyMap ((ContinuousMap.eval i).comp F) 1 ((e i).symm 1)
  have hli : LinearIndependent ℚ (fun p : Σ _ : ι, Unit ↦
      ((asCohomologyMap ((ContinuousMap.eval p.1).comp F) 1).toIntLinearMap.baseChange ℚ)
        (b p.1 p.2)) ↔ LinearIndependent ℚ v := by
    simp_rw [hval]; exact linearIndependent_equiv (R := ℚ) (M := ℚ ⊗[ℤ] ASCohomology K 1)
      (f := v) (Equiv.sigmaPUnit.{0} ι)
  have hsp : (Set.range fun p : Σ _ : ι, Unit ↦
      ((asCohomologyMap ((ContinuousMap.eval p.1).comp F) 1).toIntLinearMap.baseChange ℚ)
        (b p.1 p.2)) = Set.range v := by
    ext y
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, hp ▸ (hval p).symm⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i, ()⟩, hi ▸ hval ⟨i, ()⟩⟩⟩
  have h := asCohomologyMap_pi_baseChange_rat_bijective_iff_basis Z F b
  rw [hli, hsp] at h; exact h

end RationalTensor

end AlgebraicTopology
