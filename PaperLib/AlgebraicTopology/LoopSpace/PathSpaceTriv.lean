/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Topology.Homotopy.MappingPath.Fiber

import TauCeti.AlgebraicTopology.Sphere.Equator
import TauCeti.AlgebraicTopology.Sphere.Puncture
import TauCeti.Topology.PathSpace.Prepend

/-!
# Path-Space Trivializations and Hemisphere Clutching on Spheres

This module develops general continuous path-family contractions and mapping-path fiber
trivializations, constructs punctured-hemisphere covers and equatorial homotopy equivalences for
`TopCat.sphere.{u} n` for arbitrary `n : ℕ` and universe `u`, and establishes explicit hemisphere
trivializations and equatorial clutching homotopies for the fixed-endpoint path space
`TauCeti.MappingPathFiber (ContinuousMap.id (TopCat.sphere.{u} n)) p` over any basepoint
`p : TopCat.sphere.{u} n`. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.LoopSpace.transFamily`: continuous concatenation of compatible path
  families `p, q : C(Y × I, K)`.
- `PaperLib.AlgebraicTopology.LoopSpace.mappingPathFiberTriv`: homotopy equivalence
  `B × Path b₀ k ≃ₕ TauCeti.MappingPathFiber f k` induced by a continuous path family from `f b`
  to `b₀`.
- `PaperLib.AlgebraicTopology.LoopSpace.preimageHomeoMappingPathFiber`: canonical homeomorphism
  identifying `proj ⁻¹' U` with `TauCeti.MappingPathFiber (ContinuousMap.subtypeVal U) x₀`.
- `PaperLib.AlgebraicTopology.LoopSpace.prodContractibleHomotopyEquiv`: projection homotopy
  equivalence `U × Y ≃ₕ Y` for a contractible space `U`.
- `PaperLib.AlgebraicTopology.LoopSpace.sphereAntipode`, `sphereNorthPt`, `sphereSouthPt`,
  `sphereUPlus`, `sphereUMinus`, `αToPole`, `sphereEquatorMap`, `sphereEquatorMapToInter`,
  `sphereEquatorHomotopyEquiv`: general `n`-sphere antipode, poles, punctured hemispheres,
  normalized linear contraction to a pole, and equatorial homotopy equivalence.
- `PaperLib.AlgebraicTopology.LoopSpace.spherePathSpace`, `sphereWPlus`, `sphereWMinus`,
  `spherePathEquivPlus`, `spherePathEquivMinus`, `spherePathEquivInter`, `spherePathClutchMap`:
  hemisphere open cover, homotopy trivializations, and equatorial clutching map on `P_p S^n`.

## Main results

- `PaperLib.AlgebraicTopology.LoopSpace.exists_homotopy_symm_trans_trans`: endpoint-preserving
  continuous homotopy contracting `α_y.symm.trans (α_y.trans γ_y)` to `γ_y`.
- `PaperLib.AlgebraicTopology.LoopSpace.contractibleSpace_sphereUPlus`,
  `PaperLib.AlgebraicTopology.LoopSpace.contractibleSpace_sphereUMinus`: contractibility of
  punctured hemispheres of `TopCat.sphere.{u} n`.
- `PaperLib.AlgebraicTopology.LoopSpace.sphereEquatorHomotopyEquiv_symm`: the homotopy inverse of
  `sphereEquatorHomotopyEquiv n` equals `sphereEquatorMapToInter n`.
- `PaperLib.AlgebraicTopology.LoopSpace.spherePathEquivPlus_comp_inter_homotopic_snd`: the
  northern trivialization composed with the equatorial trivialization is homotopic to `snd`.
- `PaperLib.AlgebraicTopology.LoopSpace.spherePathClutchMap_basepoint_homotopic_id`: restricting
  the clutching map to the basepoint fiber `{z₀} × Path p p` is homotopic to `id`.

## References

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN 0-521-79540-0.
- Jean-Pierre Serre, *Homologie singulière des espaces fibrés*, Annals of Mathematics (2) 54
  (1951), 425–505, DOI `10.2307/1969485`.

## Tags

path space, loop space, mapping path fiber, sphere, hemisphere trivialization, clutching map
-/

noncomputable section

open Metric Set Topology TopologicalSpace ContinuousMap
open scoped unitInterval

namespace PaperLib.AlgebraicTopology.LoopSpace

universe u v

/-! ### 1. General Path-Family Contraction and Mapping-Path Fiber Trivialization -/

section PathFamilies

variable {Y K : Type*} [TopologicalSpace Y] [TopologicalSpace K]

/-- Continuous family contracting `α.symm.trans α` to the constant path while fixing endpoints. -/
private def symmTransReflFamily (α : C(Y × I, K)) : C((I × Y) × I, K) where
  toFun q :=
    if (q.snd : ℝ) ≤ 1 / 2 then
      α (q.fst.snd, Set.projIcc 0 1 zero_le_one (max (1 - 2 * (q.snd : ℝ)) (q.fst.fst : ℝ)))
    else
      α (q.fst.snd, Set.projIcc 0 1 zero_le_one (max (2 * (q.snd : ℝ) - 1) (q.fst.fst : ℝ)))
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const
      fun q hq ↦ ?_
    · exact α.continuous.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_projIcc.comp
        (Continuous.max (by fun_prop) (continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst)))))
    · exact α.continuous.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_projIcc.comp
        (Continuous.max (by fun_prop) (continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst)))))
    · have h1 : (1 - 2 * (q.snd : ℝ)) = (2 * (q.snd : ℝ) - 1) := by linarith
      rw [h1]

private lemma symmTransReflFamily_zero_right (α : C(Y × I, K)) (s : I) (y : Y) :
    symmTransReflFamily α ((s, y), 0) = α (y, 1) := by
  have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
  have hm : max (1 - 2 * ((0 : I) : ℝ)) (s : ℝ) = 1 := by simp [s.property.right]
  have harg : Set.projIcc 0 1 zero_le_one (max (1 - 2 * ((0 : I) : ℝ)) (s : ℝ)) = 1 := by
    rw [hm]; exact Set.projIcc_right zero_le_one
  change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), harg]

private lemma symmTransReflFamily_one_right (α : C(Y × I, K)) (s : I) (y : Y) :
    symmTransReflFamily α ((s, y), 1) = α (y, 1) := by
  have hgt : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
  have hm : max (2 * ((1 : I) : ℝ) - 1) (s : ℝ) = 1 := by
    rw [Set.Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact max_eq_left s.property.right
  have harg : Set.projIcc 0 1 zero_le_one (max (2 * ((1 : I) : ℝ) - 1) (s : ℝ)) = 1 := by
    rw [hm]; exact Set.projIcc_right zero_le_one
  change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt), harg]

private lemma convexComb_self (x s : I) : Set.Icc.convexComb x x s = x :=
  Subtype.ext (by simp [Set.Icc.convexComb]; ring)

private def reparamFamilyHomotopy (γ : C(Y × I, K)) (φ : I → I) (_hφ : Continuous φ) :
    C((I × Y) × I, K) where
  toFun q := γ (q.fst.snd, Set.Icc.convexComb q.snd (φ q.snd) q.fst.fst)
  continuous_toFun :=
    γ.continuous.comp ((continuous_snd.comp continuous_fst).prodMk (by fun_prop))

private lemma projIcc_eq_mk {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Set.projIcc 0 1 zero_le_one x = ⟨x, hx⟩ :=
  Set.projIcc_of_mem zero_le_one hx

/-- Continuous concatenation of two compatible path families `p, q : C(Y × I, K)` satisfying
`p (y, 1) = q (y, 0)` for every `y : Y`. -/
public def transFamily (p q : C(Y × I, K)) (hpq : ∀ y, p (y, 1) = q (y, 0)) : C(Y × I, K) where
  toFun z :=
    if (z.snd : ℝ) ≤ 1 / 2 then p (z.fst, Set.projIcc 0 1 zero_le_one (2 * (z.snd : ℝ)))
    else q (z.fst, Set.projIcc 0 1 zero_le_one (2 * (z.snd : ℝ) - 1))
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const
      fun z hz ↦ ?_
    · exact p.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop)))
    · exact q.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop)))
    · have h1 : Set.projIcc 0 1 zero_le_one (2 * (z.snd : ℝ)) = 1 := by rw [hz]; norm_num
      have h0 : Set.projIcc 0 1 zero_le_one (2 * (z.snd : ℝ) - 1) = 0 := by rw [hz]; norm_num
      rw [h1, h0, hpq z.fst]

/-- Evaluation of `transFamily` on the first half `t ≤ 1 / 2`. -/
public lemma transFamily_apply_of_le (p q : C(Y × I, K)) (hpq : ∀ y, p (y, 1) = q (y, 0))
    {y : Y} {t : I} (ht : (t : ℝ) ≤ 1 / 2) :
    transFamily p q hpq (y, t) = p (y, Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))) := by
  change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

/-- Evaluation of `transFamily` on the second half `¬ t ≤ 1 / 2`. -/
public lemma transFamily_apply_of_gt (p q : C(Y × I, K)) (hpq : ∀ y, p (y, 1) = q (y, 0))
    {y : Y} {t : I} (ht : ¬ (t : ℝ) ≤ 1 / 2) :
    transFamily p q hpq (y, t) = q (y, Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) := by
  change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]

/-- Start-point value of `transFamily`. -/
@[simp]
public lemma transFamily_zero (p q : C(Y × I, K)) (hpq : ∀ y, p (y, 1) = q (y, 0)) (y : Y) :
    transFamily p q hpq (y, 0) = p (y, 0) := by
  rw [transFamily_apply_of_le p q hpq (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2)]
  have hz : Set.projIcc 0 1 zero_le_one (2 * ((0 : I) : ℝ)) = 0 := by simp
  rw [hz]

/-- End-point value of `transFamily`. -/
@[simp]
public lemma transFamily_one (p q : C(Y × I, K)) (hpq : ∀ y, p (y, 1) = q (y, 0)) (y : Y) :
    transFamily p q hpq (y, 1) = q (y, 1) := by
  rw [transFamily_apply_of_gt p q hpq (by norm_num : ¬ ((1 : I) : ℝ) ≤ 1 / 2)]
  have ho : Set.projIcc 0 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) = 1 := by norm_num
  rw [ho]

/-- Pointwise comparison between `transFamily` and `Path.trans`. -/
public lemma transFamily_apply_eq_trans {a b c : Y → K}
    (p : C(Y × I, K)) (hp0 : ∀ y, p (y, 0) = a y) (hp1 : ∀ y, p (y, 1) = b y)
    (q : C(Y × I, K)) (hq0 : ∀ y, q (y, 0) = b y) (hq1 : ∀ y, q (y, 1) = c y)
    (y : Y) (t : I) :
    transFamily p q (fun y ↦ (hp1 y).trans (hq0 y).symm) (y, t) =
      ((⟨p.curry y, hp0 y, hp1 y⟩ : Path (a y) (b y)).trans
        ⟨q.curry y, hq0 y, hq1 y⟩) t := by
  simp only [Path.trans_apply]
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [transFamily_apply_of_le _ _ _ ht, dite_eq_left ht,
      projIcc_eq_mk ⟨by linarith [t.property.left], by linarith⟩]; rfl
  · rw [transFamily_apply_of_gt _ _ _ ht, dite_eq_right ht,
      projIcc_eq_mk ⟨by linarith, by linarith [t.property.right]⟩]; rfl

/-- Endpoint-preserving continuous homotopy contracting `α_y.symm.trans (α_y.trans γ_y)` to `γ_y`
for compatible continuous path families `α, γ : C(Y × I, K)`. -/
public theorem exists_homotopy_symm_trans_trans {a b : Y → K} {c : K}
    (α : C(Y × I, K)) (hα0 : ∀ y, α (y, 0) = a y) (hα1 : ∀ y, α (y, 1) = b y)
    (γ : C(Y × I, K)) (hγ0 : ∀ y, γ (y, 0) = b y) (hγ1 : ∀ y, γ (y, 1) = c)
    (f : C(Y, C(I, K)))
    (hf : ∀ y t, f y t =
      ((⟨α.curry y, hα0 y, hα1 y⟩ : Path (a y) (b y)).symm.trans
        ((⟨α.curry y, hα0 y, hα1 y⟩ : Path (a y) (b y)).trans
          ⟨γ.curry y, hγ0 y, hγ1 y⟩)) t) :
    ∃ H : ContinuousMap.Homotopy f γ.curry,
      (∀ s y, H (s, y) 0 = b y) ∧ (∀ s y, H (s, y) 1 = c) := by
  let αP : ∀ y, Path (a y) (b y) := fun y ↦ ⟨α.curry y, hα0 y, hα1 y⟩
  let γP : ∀ y, Path (b y) c := fun y ↦ ⟨γ.curry y, hγ0 y, hγ1 y⟩
  let αSymm : C(Y × I, K) := ⟨fun z ↦ α (z.fst, σ z.snd), by fun_prop⟩
  let hαS0 : ∀ y, αSymm (y, 0) = b y := fun y ↦ by
    change α (y, σ 0) = b y; rw [unitInterval.symm_zero, hα1 y]
  let hαS1 : ∀ y, αSymm (y, 1) = a y := fun y ↦ by
    change α (y, σ 1) = a y; rw [unitInterval.symm_one, hα0 y]
  let inner : C(Y × I, K) := transFamily α γ (fun y ↦ (hα1 y).trans (hγ0 y).symm)
  let hInner0 : ∀ y, inner (y, 0) = a y := fun y ↦ by
    change transFamily α γ _ (y, 0) = a y; rw [transFamily_zero, hα0 y]
  let hInner1 : ∀ y, inner (y, 1) = c := fun y ↦ by
    change transFamily α γ _ (y, 1) = c; rw [transFamily_one, hγ1 y]
  let hOuterMatch : ∀ y, αSymm (y, 1) = inner (y, 0) :=
    fun y ↦ (hαS1 y).trans (hInner0 y).symm
  let f1 : C(Y, C(I, K)) := (transFamily αSymm inner hOuterMatch).curry
  have hf1 : ∀ y t, f1 y t = ((αP y).symm.trans ((αP y).trans (γP y))) t := fun y t ↦ by
    have h1 := transFamily_apply_eq_trans αSymm hαS0 hαS1 inner hInner0 hInner1 y t
    have hPathS : (⟨αSymm.curry y, hαS0 y, hαS1 y⟩ : Path (b y) (a y)) = (αP y).symm :=
      Path.ext rfl
    have hPathI : (⟨inner.curry y, hInner0 y, hInner1 y⟩ : Path (a y) c) =
        (αP y).trans (γP y) :=
      Path.ext (funext fun u ↦ transFamily_apply_eq_trans α hα0 hα1 γ hγ0 hγ1 y u)
    dsimp only [f1, ContinuousMap.curry_apply]
    change transFamily αSymm inner hOuterMatch (y, t) = _
    rw [h1, hPathS, hPathI]
  have hf_eq : f = f1 := by ext y t; rw [hf y t, hf1 y t]
  subst hf_eq
  -- Stage 1: reparametrize `α⁻¹ * (α * γ)` to `(α⁻¹ * α) * γ`.
  let φ₁ : I → I := fun t ↦
    ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩
  have hφ₁ : Continuous φ₁ := by fun_prop
  have hφ₁0 : φ₁ 0 = 0 := Subtype.ext Path.Homotopy.transAssocReparamAux_zero
  have hφ₁1 : φ₁ 1 = 1 := Subtype.ext Path.Homotopy.transAssocReparamAux_one
  let g1 : C(Y × I, K) := ContinuousMap.uncurry f1
  let H1raw : C((I × Y) × I, K) := reparamFamilyHomotopy g1 φ₁ hφ₁
  let mid1 : C(Y, C(I, K)) := H1raw.curry.comp ⟨fun y ↦ (1, y), by fun_prop⟩
  have hmid1 : ∀ y t, mid1 y t = (((αP y).symm.trans (αP y)).trans (γP y)) t := fun y t ↦ by
    change g1 (y, Set.Icc.convexComb t (φ₁ t) 1) = _
    rw [Set.Icc.convexComb_one]
    have hg : g1 (y, φ₁ t) = f1 y (φ₁ t) := rfl
    rw [hg, hf1]
    exact congrFun (congrArg DFunLike.coe
      (Path.Homotopy.trans_assoc_reparam (αP y).symm (αP y) (γP y)).symm) t
  let H1 : ContinuousMap.Homotopy f1 mid1 :=
    { toContinuousMap := H1raw.curry
      map_zero_left := fun y ↦ ContinuousMap.ext fun t ↦ by
        change g1 (y, Set.Icc.convexComb t (φ₁ t) 0) = f1 y t
        rw [Set.Icc.convexComb_zero]; rfl
      map_one_left := fun _ ↦ rfl }
  have hH1_0 : ∀ s y, H1 (s, y) 0 = b y := fun s y ↦ by
    change f1 y (Set.Icc.convexComb 0 (φ₁ 0) s) = b y
    rw [hφ₁0, convexComb_self, hf1]; exact ((αP y).symm.trans ((αP y).trans (γP y))).source
  have hH1_1 : ∀ s y, H1 (s, y) 1 = c := fun s y ↦ by
    change f1 y (Set.Icc.convexComb 1 (φ₁ 1) s) = c
    rw [hφ₁1, convexComb_self, hf1]; exact ((αP y).symm.trans ((αP y).trans (γP y))).target
  -- Stage 2: contract `α⁻¹ * α` to `refl` inside `(α⁻¹ * α) * γ`.
  let γProd : C((I × Y) × I, K) := ⟨fun q ↦ γ (q.fst.snd, q.snd), by fun_prop⟩
  let h2Match : ∀ q : I × Y, symmTransReflFamily α (q, 1) = γProd (q, 0) :=
    fun q ↦ (symmTransReflFamily_one_right α q.fst q.snd).trans
      ((hα1 q.snd).trans (hγ0 q.snd).symm)
  let H2raw : C((I × Y) × I, K) := transFamily (symmTransReflFamily α) γProd h2Match
  let mid2 : C(Y, C(I, K)) := H2raw.curry.comp ⟨fun y ↦ (1, y), by fun_prop⟩
  have hmid2 : ∀ y t, mid2 y t = ((Path.refl (b y)).trans (γP y)) t := fun y t ↦ by
    change H2raw ((1, y), t) = _
    simp only [H2raw, transFamily, symmTransReflFamily, γProd, ContinuousMap.coe_mk,
      Path.trans_apply, Path.refl_apply, γP]
    split_ifs with h1 h2
    · have hmax : max (1 - 2 * (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)) : ℝ))
          ((1 : I) : ℝ) = 1 := by
        rw [Set.Icc.coe_one]
        exact max_eq_right (by linarith [(Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))).property.left])
      have harg : Set.projIcc 0 1 zero_le_one
          (max (1 - 2 * (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)) : ℝ)) ((1 : I) : ℝ)) = 1 := by
        rw [hmax]; exact Set.projIcc_right zero_le_one
      rw [harg, hα1 y]
    · have hmax : max (2 * (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)) : ℝ) - 1)
          ((1 : I) : ℝ) = 1 := by
        rw [Set.Icc.coe_one]
        exact max_eq_right
          (by linarith [(Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))).property.right])
      have harg : Set.projIcc 0 1 zero_le_one
          (max (2 * (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)) : ℝ) - 1) ((1 : I) : ℝ)) = 1 := by
        rw [hmax]; exact Set.projIcc_right zero_le_one
      rw [harg, hα1 y]
    · rw [projIcc_eq_mk ⟨by linarith, by linarith [t.property.right]⟩]; rfl
  let H2 : ContinuousMap.Homotopy mid1 mid2 :=
    { toContinuousMap := H2raw.curry
      map_zero_left := fun y ↦ ContinuousMap.ext fun t ↦ by
        rw [hmid1 y t]; change H2raw ((0, y), t) = _
        simp only [H2raw, transFamily, symmTransReflFamily, γProd, ContinuousMap.coe_mk,
          Path.trans_apply, Path.symm_apply, αP, γP]
        split_ifs with h1 h2 h3 h4
        · have h2t : 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [t.property.left], by linarith⟩
          have hm : max (1 - 2 * (2 * (t : ℝ))) ((0 : I) : ℝ) = 1 - 2 * (2 * (t : ℝ)) := by
            rw [Set.Icc.coe_zero]; exact max_eq_left (by linarith)
          rw [projIcc_eq_mk h2t, hm, projIcc_eq_mk ⟨by linarith, by linarith [t.property.left]⟩]
          exact congrArg (fun u ↦ α (y, u)) (Subtype.ext (by simp [unitInterval.coe_symm_eq]))
        · rw [projIcc_eq_mk ⟨by linarith [t.property.left], by linarith⟩] at h2; exact absurd h2 h3
        · rw [projIcc_eq_mk ⟨by linarith [t.property.left], by linarith⟩] at h2; exact absurd h4 h2
        · have h2t : Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)) =
              ⟨2 * (t : ℝ), ⟨by linarith [t.property.left], by linarith⟩⟩ :=
            projIcc_eq_mk _
          have hm : max (2 * (2 * (t : ℝ)) - 1) ((0 : I) : ℝ) = 2 * (2 * (t : ℝ)) - 1 := by
            rw [Set.Icc.coe_zero]; exact max_eq_left (by linarith)
          rw [h2t, hm, projIcc_eq_mk ⟨by linarith, by linarith⟩]; rfl
        · rw [projIcc_eq_mk ⟨by linarith, by linarith [t.property.right]⟩]; rfl
      map_one_left := fun _ ↦ rfl }
  have hH2_0 : ∀ s y, H2 (s, y) 0 = b y := fun s y ↦ by
    change transFamily (symmTransReflFamily α) γProd h2Match ((s, y), 0) = b y
    rw [transFamily_zero, symmTransReflFamily_zero_right, hα1 y]
  have hH2_1 : ∀ s y, H2 (s, y) 1 = c := fun s y ↦ by
    change transFamily (symmTransReflFamily α) γProd h2Match ((s, y), 1) = c
    rw [transFamily_one]; exact hγ1 y
  -- Stage 3: reparametrize `refl * γ` back to `γ`.
  let φ₃ : I → I := fun t ↦ Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have hφ₃ : Continuous φ₃ := continuous_projIcc.comp (by fun_prop)
  have hφ₃0 : φ₃ 0 = 0 := by simp [φ₃]
  have hφ₃1 : φ₃ 1 = 1 := by norm_num [φ₃]
  let H3raw : C((I × Y) × I, K) := reparamFamilyHomotopy γ φ₃ hφ₃
  let H3rev : ContinuousMap.Homotopy γ.curry mid2 :=
    { toContinuousMap := H3raw.curry
      map_zero_left := fun y ↦ ContinuousMap.ext fun t ↦ by
        change γ (y, Set.Icc.convexComb t (φ₃ t) 0) = γ.curry y t
        rw [Set.Icc.convexComb_zero]; rfl
      map_one_left := fun y ↦ ContinuousMap.ext fun t ↦ by
        rw [hmid2 y t]; change γ (y, Set.Icc.convexComb t (φ₃ t) 1) = _
        rw [Set.Icc.convexComb_one]
        exact (congrFun (congrArg DFunLike.coe (Path.refl_trans_eq_reparam (γP y))) t).symm }
  let H3 : ContinuousMap.Homotopy mid2 γ.curry := H3rev.symm
  have hH3_0 : ∀ s y, H3 (s, y) 0 = b y := fun s y ↦ by
    change γ (y, Set.Icc.convexComb 0 (φ₃ 0) (σ s)) = b y
    rw [hφ₃0, convexComb_self, hγ0 y]
  have hH3_1 : ∀ s y, H3 (s, y) 1 = c := fun s y ↦ by
    change γ (y, Set.Icc.convexComb 1 (φ₃ 1) (σ s)) = c
    rw [hφ₃1, convexComb_self, hγ1 y]
  refine ⟨(H1.trans H2).trans H3, fun s y ↦ ?_, fun s y ↦ ?_⟩
  · simp only [ContinuousMap.Homotopy.trans_apply]
    split_ifs <;> first | exact hH1_0 _ y | exact hH2_0 _ y | exact hH3_0 _ y
  · simp only [ContinuousMap.Homotopy.trans_apply]
    split_ifs <;> first | exact hH1_1 _ y | exact hH2_1 _ y | exact hH3_1 _ y

end PathFamilies

section FiberTriv

variable {B K : Type*} [TopologicalSpace B] [TopologicalSpace K]
  (f : C(B, K)) (b₀ k : K) (α : C(B × I, K))
  (hα0 : ∀ b, α (b, 0) = f b) (hα1 : ∀ b, α (b, 1) = b₀)

private def mappingPathFiberTrivFwd : C(B × Path b₀ k, TauCeti.MappingPathFiber f k) :=
  let αExt : C((B × Path b₀ k) × I, K) := ⟨fun q ↦ α (q.fst.fst, q.snd), by fun_prop⟩
  let ωExt : C((B × Path b₀ k) × I, K) :=
    ⟨fun q ↦ q.fst.snd q.snd, continuous_eval.comp (((continuous_induced_dom :
      Continuous (Path.toContinuousMap : Path b₀ k → C(I, K))).comp
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)⟩
  let hMatch : ∀ p : B × Path b₀ k, αExt (p, 1) = ωExt (p, 0) :=
    fun p ↦ (hα1 p.fst).trans p.snd.source.symm
  let Φpath : C(B × Path b₀ k, C(I, K)) := (transFamily αExt ωExt hMatch).curry
  ⟨fun p ↦ ⟨(p.fst, Φpath p), by
      change transFamily αExt ωExt hMatch (p, 0) = f p.fst; rw [transFamily_zero]; exact hα0 p.fst,
      by change transFamily αExt ωExt hMatch (p, 1) = k; rw [transFamily_one]; exact p.snd.target⟩,
    (continuous_fst.prodMk Φpath.continuous).subtype_mk _⟩

private def mappingPathFiberTrivInv : C(TauCeti.MappingPathFiber f k, B × Path b₀ k) :=
  let αSymm : C(B × I, K) := ⟨fun z ↦ α (z.fst, σ z.snd), by fun_prop⟩
  let αSExt : C(TauCeti.MappingPathFiber f k × I, K) :=
    ⟨fun q ↦ αSymm (q.fst.val.fst, q.snd), by fun_prop⟩
  let γExt : C(TauCeti.MappingPathFiber f k × I, K) :=
    ⟨fun q ↦ q.fst.val.snd q.snd, continuous_eval.comp ((continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩
  let hMatch : ∀ p : TauCeti.MappingPathFiber f k, αSExt (p, 1) = γExt (p, 0) := fun p ↦ by
    change α (p.val.fst, σ 1) = p.val.snd 0
    rw [unitInterval.symm_one, hα0 p.val.fst, p.property.left]
  let Ψpath : C(TauCeti.MappingPathFiber f k, C(I, K)) := (transFamily αSExt γExt hMatch).curry
  ⟨fun p ↦ (p.val.fst, ⟨Ψpath p, by
      change transFamily αSExt γExt hMatch (p, 0) = b₀
      rw [transFamily_zero]; change α (p.val.fst, σ 0) = b₀; rw [unitInterval.symm_zero, hα1 _],
      by
        change transFamily αSExt γExt hMatch (p, 1) = k
        rw [transFamily_one]; exact p.property.right⟩),
    (continuous_fst.comp continuous_subtype_val).prodMk (continuous_induced_rng.2 Ψpath.continuous)⟩

private lemma mappingPathFiberTrivFwd_snd (b : B) (ω : Path b₀ k) (t : I) :
    (mappingPathFiberTrivFwd f b₀ k α hα0 hα1 (b, ω)).val.snd t =
      ((⟨α.curry b, hα0 b, hα1 b⟩ : Path (f b) b₀).trans ω) t := by
  let αExt : C((B × Path b₀ k) × I, K) := ⟨fun q ↦ α (q.fst.fst, q.snd), by fun_prop⟩
  let ωExt : C((B × Path b₀ k) × I, K) :=
    ⟨fun q ↦ q.fst.snd q.snd, continuous_eval.comp (((continuous_induced_dom :
      Continuous (Path.toContinuousMap : Path b₀ k → C(I, K))).comp
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)⟩
  let hMatch : ∀ p : B × Path b₀ k, αExt (p, 1) = ωExt (p, 0) :=
    fun p ↦ (hα1 p.fst).trans p.snd.source.symm
  change transFamily αExt ωExt hMatch ((b, ω), t) = _
  exact transFamily_apply_eq_trans αExt (fun p ↦ hα0 p.fst) (fun p ↦ hα1 p.fst)
    ωExt (fun p ↦ p.snd.source) (fun p ↦ p.snd.target) (b, ω) t

private lemma mappingPathFiberTrivInv_snd (p : TauCeti.MappingPathFiber f k) :
    (mappingPathFiberTrivInv f b₀ k α hα0 hα1 p).snd =
      (⟨α.curry p.val.fst, hα0 p.val.fst, hα1 p.val.fst⟩ : Path (f p.val.fst) b₀).symm.trans
        ⟨p.val.snd, p.property.left, p.property.right⟩ := by
  refine Path.ext (funext fun t ↦ ?_)
  let αSymm : C(B × I, K) := ⟨fun z ↦ α (z.fst, σ z.snd), by fun_prop⟩
  let αSExt : C(TauCeti.MappingPathFiber f k × I, K) :=
    ⟨fun q ↦ αSymm (q.fst.val.fst, q.snd), by fun_prop⟩
  let γExt : C(TauCeti.MappingPathFiber f k × I, K) :=
    ⟨fun q ↦ q.fst.val.snd q.snd, continuous_eval.comp ((continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩
  have h0 : ∀ q : TauCeti.MappingPathFiber f k, αSExt (q, 0) = b₀ := fun q ↦ by
    change α (q.val.fst, σ 0) = b₀; rw [unitInterval.symm_zero, hα1 q.val.fst]
  have h1 : ∀ q : TauCeti.MappingPathFiber f k, αSExt (q, 1) = f q.val.fst := fun q ↦ by
    change α (q.val.fst, σ 1) = f q.val.fst; rw [unitInterval.symm_one, hα0 q.val.fst]
  let hMatch : ∀ q : TauCeti.MappingPathFiber f k, αSExt (q, 1) = γExt (q, 0) :=
    fun q ↦ (h1 q).trans q.property.left.symm
  have hEq := transFamily_apply_eq_trans αSExt h0 h1 γExt
    (fun q ↦ q.property.left) (fun q ↦ q.property.right) p t
  change transFamily αSExt γExt hMatch (p, t) = _
  rw [hEq]; rfl

/-- Trivialization of `TauCeti.MappingPathFiber f k` over any base `B` admitting a continuous path
family `α : C(B × I, K)` from `f b` to a fixed point `b₀`. -/
public def mappingPathFiberTriv :
    ContinuousMap.HomotopyEquiv (B × Path b₀ k) (TauCeti.MappingPathFiber f k) := by
  let Φ := mappingPathFiberTrivFwd f b₀ k α hα0 hα1
  let Ψ := mappingPathFiberTrivInv f b₀ k α hα0 hα1
  let αSymm : C(B × I, K) := ⟨fun z ↦ α (z.fst, σ z.snd), by fun_prop⟩
  let αExt : C((B × Path b₀ k) × I, K) := ⟨fun q ↦ α (q.fst.fst, q.snd), by fun_prop⟩
  let ωExt : C((B × Path b₀ k) × I, K) :=
    ⟨fun q ↦ q.fst.snd q.snd, continuous_eval.comp (((continuous_induced_dom :
      Continuous (Path.toContinuousMap : Path b₀ k → C(I, K))).comp
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)⟩
  let αSExt : C(TauCeti.MappingPathFiber f k × I, K) :=
    ⟨fun q ↦ αSymm (q.fst.val.fst, q.snd), by fun_prop⟩
  let γExt : C(TauCeti.MappingPathFiber f k × I, K) :=
    ⟨fun q ↦ q.fst.val.snd q.snd, continuous_eval.comp ((continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩
  have hleft : (Ψ.comp Φ).Homotopic (ContinuousMap.id _) := by
    let fComp : C(B × Path b₀ k, C(I, K)) :=
      ⟨fun p ↦ (Ψ (Φ p)).snd.toContinuousMap,
        continuous_induced_dom.comp (continuous_snd.comp (Ψ.continuous.comp Φ.continuous))⟩
    have hfComp : ∀ p t, fComp p t =
        ((⟨αExt.curry p, hα0 p.fst, hα1 p.fst⟩ : Path (f p.fst) b₀).symm.trans
          ((⟨αExt.curry p, hα0 p.fst, hα1 p.fst⟩ : Path (f p.fst) b₀).trans
            ⟨ωExt.curry p, p.snd.source, p.snd.target⟩)) t := fun p t ↦ by
      have hVal : (Ψ (Φ p)).snd =
          (⟨αExt.curry p, hα0 p.fst, hα1 p.fst⟩ : Path (f p.fst) b₀).symm.trans
            ((⟨αExt.curry p, hα0 p.fst, hα1 p.fst⟩ : Path (f p.fst) b₀).trans
              ⟨ωExt.curry p, p.snd.source, p.snd.target⟩) := by
        refine (mappingPathFiberTrivInv_snd f b₀ k α hα0 hα1 (Φ p)).trans ?_
        refine congrArg₂ Path.trans (congrArg Path.symm (Path.ext rfl)) ?_
        exact Path.ext (funext fun u ↦ mappingPathFiberTrivFwd_snd f b₀ k α hα0 hα1 p.fst p.snd u)
      exact congrFun (congrArg DFunLike.coe hVal) t
    obtain ⟨H, hH0, hH1⟩ := exists_homotopy_symm_trans_trans
      (a := fun p : B × Path b₀ k ↦ f p.fst) (b := fun _ ↦ b₀) (c := k)
      αExt (fun p ↦ hα0 p.fst) (fun p ↦ hα1 p.fst) ωExt (fun p ↦ p.snd.source)
      (fun p ↦ p.snd.target) fComp hfComp
    exact ⟨{
      toFun := fun q ↦ (q.snd.fst, ⟨H q, hH0 q.fst q.snd, hH1 q.fst q.snd⟩)
      continuous_toFun :=
        (continuous_fst.comp continuous_snd).prodMk (continuous_induced_rng.2 H.continuous)
      map_zero_left := fun ⟨b, ω⟩ ↦ Prod.ext rfl (Path.ext (funext fun t ↦
        congrFun (congrArg DFunLike.coe (H.map_zero_left (b, ω))) t))
      map_one_left := fun ⟨b, ω⟩ ↦ Prod.ext rfl (Path.ext (funext fun t ↦
        congrFun (congrArg DFunLike.coe (H.map_one_left (b, ω))) t)) }⟩
  have hright : (Φ.comp Ψ).Homotopic (ContinuousMap.id _) := by
    let fComp : C(TauCeti.MappingPathFiber f k, C(I, K)) :=
      ⟨fun p ↦ (Φ (Ψ p)).val.snd,
        continuous_snd.comp (continuous_subtype_val.comp (Φ.continuous.comp Ψ.continuous))⟩
    have hαS0 : ∀ p : TauCeti.MappingPathFiber f k, αSExt (p, 0) = b₀ := fun p ↦ by
      change α (p.val.fst, σ 0) = b₀; rw [unitInterval.symm_zero, hα1 p.val.fst]
    have hαS1 : ∀ p : TauCeti.MappingPathFiber f k, αSExt (p, 1) = f p.val.fst := fun p ↦ by
      change α (p.val.fst, σ 1) = f p.val.fst; rw [unitInterval.symm_one, hα0 p.val.fst]
    have hfComp : ∀ p t, fComp p t =
        ((⟨αSExt.curry p, hαS0 p, hαS1 p⟩ : Path b₀ (f p.val.fst)).symm.trans
          ((⟨αSExt.curry p, hαS0 p, hαS1 p⟩ : Path b₀ (f p.val.fst)).trans
            ⟨γExt.curry p, p.property.left, p.property.right⟩)) t := fun p t ↦ by
      have hStep := mappingPathFiberTrivFwd_snd f b₀ k α hα0 hα1 (Ψ p).fst (Ψ p).snd t
      have h1 : (⟨α.curry (Ψ p).fst, hα0 (Ψ p).fst, hα1 (Ψ p).fst⟩ :
            Path (f (Ψ p).fst) b₀) =
          (⟨αSExt.curry p, hαS0 p, hαS1 p⟩ : Path b₀ (f p.val.fst)).symm := by
        refine Path.ext (funext fun u ↦ ?_)
        change α (p.val.fst, u) = α (p.val.fst, σ (σ u)); rw [unitInterval.symm_symm]
      have h2 : (Ψ p).snd =
          (⟨αSExt.curry p, hαS0 p, hαS1 p⟩ : Path b₀ (f p.val.fst)).trans
            ⟨γExt.curry p, p.property.left, p.property.right⟩ :=
        (mappingPathFiberTrivInv_snd f b₀ k α hα0 hα1 p).trans
          (congrArg₂ Path.trans (Path.ext rfl) rfl)
      change (Φ (Ψ p)).val.snd t = _
      rw [hStep, h1, h2]; rfl
    obtain ⟨H, hH0, hH1⟩ := exists_homotopy_symm_trans_trans
      (a := fun _ : TauCeti.MappingPathFiber f k ↦ b₀) (b := fun p ↦ f p.val.fst) (c := k)
      αSExt hαS0 hαS1 γExt (fun p ↦ p.property.left) (fun p ↦ p.property.right) fComp hfComp
    exact ⟨{
      toFun := fun q ↦ ⟨(q.snd.val.fst, H q), hH0 q.fst q.snd, hH1 q.fst q.snd⟩
      continuous_toFun :=
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          H.continuous).subtype_mk _
      map_zero_left := fun p ↦ Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦
        congrFun (congrArg DFunLike.coe (H.map_zero_left p)) t))
      map_one_left := fun p ↦ Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦
        congrFun (congrArg DFunLike.coe (H.map_one_left p)) t)) }⟩
  exact ⟨Φ, Ψ, hleft, hright⟩

/-- First coordinate of the forward map of `mappingPathFiberTriv`. -/
@[simp]
public lemma mappingPathFiberTriv_toFun_fst (b : B) (ω : Path b₀ k) :
    ((mappingPathFiberTriv f b₀ k α hα0 hα1).toFun (b, ω)).val.fst = b := by rfl

/-- Second coordinate of the forward map of `mappingPathFiberTriv`: it prepends `α_b` to `ω`. -/
public lemma mappingPathFiberTriv_toFun_snd (b : B) (ω : Path b₀ k) (t : I) :
    ((mappingPathFiberTriv f b₀ k α hα0 hα1).toFun (b, ω)).val.snd t =
      ((⟨α.curry b, hα0 b, hα1 b⟩ : Path (f b) b₀).trans ω) t :=
  mappingPathFiberTrivFwd_snd f b₀ k α hα0 hα1 b ω t

/-- First coordinate of the homotopy inverse of `mappingPathFiberTriv`. -/
public lemma mappingPathFiberTriv_invFun_fst (p : TauCeti.MappingPathFiber f k) :
    ((mappingPathFiberTriv f b₀ k α hα0 hα1).invFun p).fst = p.val.fst := by rfl

/-- Second coordinate of the homotopy inverse of `mappingPathFiberTriv`: it prepends `α_b.symm` to
the path coordinate of `p`. -/
public lemma mappingPathFiberTriv_invFun_snd (p : TauCeti.MappingPathFiber f k) :
    ((mappingPathFiberTriv f b₀ k α hα0 hα1).invFun p).snd =
      (⟨α.curry p.val.fst, hα0 p.val.fst, hα1 p.val.fst⟩ : Path (f p.val.fst) b₀).symm.trans
        ⟨p.val.snd, p.property.left, p.property.right⟩ :=
  mappingPathFiberTrivInv_snd f b₀ k α hα0 hα1 p

end FiberTriv

/-- Canonical homeomorphism identifying `proj ⁻¹' U` inside `MappingPathFiber id x₀` with
`MappingPathFiber (subtypeVal U) x₀`. -/
public def preimageHomeoMappingPathFiber {X : Type*} [TopologicalSpace X] (x₀ : X) (U : Set X) :
    ↥(TauCeti.MappingPathFiber.proj (ContinuousMap.id X) x₀ ⁻¹' U) ≃ₜ
      TauCeti.MappingPathFiber (ContinuousMap.subtypeVal U) x₀ where
  toFun p :=
    ⟨(⟨p.val.val.fst, by
        have h := p.property
        rwa [Set.mem_preimage, TauCeti.MappingPathFiber.proj_apply] at h⟩,
      p.val.val.snd), p.val.property.left, p.val.property.right⟩
  invFun q :=
    ⟨⟨(q.val.fst.val, q.val.snd), q.property.left, q.property.right⟩,
      by rw [Set.mem_preimage, TauCeti.MappingPathFiber.proj_apply]; exact q.val.fst.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
      (fun p ↦ by
        have h := p.property
        rwa [Set.mem_preimage, TauCeti.MappingPathFiber.proj_apply] at h)).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _)
  continuous_invFun :=
    ((((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _).subtype_mk _)

/-- Basepoint coordinate of `preimageHomeoMappingPathFiber`. -/
@[simp]
public lemma preimageHomeoMappingPathFiber_apply_fst {X : Type*} [TopologicalSpace X]
    (x₀ : X) (U : Set X) (p : ↥(TauCeti.MappingPathFiber.proj (ContinuousMap.id X) x₀ ⁻¹' U)) :
    ((preimageHomeoMappingPathFiber x₀ U p).val.fst : X) = p.val.val.fst := by rfl

/-- Path coordinate of `preimageHomeoMappingPathFiber`. -/
@[simp]
public lemma preimageHomeoMappingPathFiber_apply_snd {X : Type*} [TopologicalSpace X]
    (x₀ : X) (U : Set X) (p : ↥(TauCeti.MappingPathFiber.proj (ContinuousMap.id X) x₀ ⁻¹' U)) :
    (preimageHomeoMappingPathFiber x₀ U p).val.snd = p.val.val.snd := by rfl

/-- Basepoint coordinate of `(preimageHomeoMappingPathFiber x₀ U).symm`. -/
@[simp]
public lemma preimageHomeoMappingPathFiber_symm_apply_fst {X : Type*} [TopologicalSpace X]
    (x₀ : X) (U : Set X) (q : TauCeti.MappingPathFiber (ContinuousMap.subtypeVal U) x₀) :
    ((preimageHomeoMappingPathFiber x₀ U).symm q).val.val.fst = (q.val.fst : X) := by rfl

/-- Path coordinate of `(preimageHomeoMappingPathFiber x₀ U).symm`. -/
@[simp]
public lemma preimageHomeoMappingPathFiber_symm_apply_snd {X : Type*} [TopologicalSpace X]
    (x₀ : X) (U : Set X) (q : TauCeti.MappingPathFiber (ContinuousMap.subtypeVal U) x₀) :
    ((preimageHomeoMappingPathFiber x₀ U).symm q).val.val.snd = q.val.snd := by rfl

/-- Projection homotopy equivalence `U × Y ≃ₕ Y` when `U` is contractible with basepoint
`u₀ : U`. -/
public def prodContractibleHomotopyEquiv {U Y : Type*} [TopologicalSpace U] [TopologicalSpace Y]
    [ContractibleSpace U] (u₀ : U) : ContinuousMap.HomotopyEquiv (U × Y) Y where
  toFun := ContinuousMap.snd
  invFun := ⟨fun y ↦ (u₀, y), continuous_const.prodMk continuous_id⟩
  left_inv := by
    obtain ⟨u₁, ⟨H1⟩⟩ := id_nullhomotopic U
    have hpc : PathConnectedSpace U := inferInstance
    let γ : Path u₀ u₁ := hpc.somePath u₀ u₁
    let H0 : ContinuousMap.Homotopy (ContinuousMap.const U u₀) (ContinuousMap.const U u₁) :=
      { toFun := fun q ↦ γ q.fst
        continuous_toFun := γ.continuous.comp continuous_fst
        map_zero_left := fun _ ↦ γ.source
        map_one_left := fun _ ↦ γ.target }
    let K := H0.trans H1.symm
    exact ⟨{
      toFun := fun q ↦ (K (q.fst, q.snd.fst), q.snd.snd)
      continuous_toFun :=
        (K.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)
      map_zero_left := fun ⟨u, y⟩ ↦ Prod.ext (K.map_zero_left u) rfl
      map_one_left := fun ⟨u, y⟩ ↦ Prod.ext (K.map_one_left u) rfl }⟩
  right_inv := ContinuousMap.Homotopic.refl _

/-- Forward map of `prodContractibleHomotopyEquiv`. -/
@[simp]
public lemma prodContractibleHomotopyEquiv_toFun {U Y : Type*} [TopologicalSpace U]
    [TopologicalSpace Y] [ContractibleSpace U] (u₀ : U) :
    (prodContractibleHomotopyEquiv (Y := Y) u₀).toFun = ContinuousMap.snd := by
  rfl

/-- Inverse map of `prodContractibleHomotopyEquiv`. -/
@[simp]
public lemma prodContractibleHomotopyEquiv_invFun_apply {U Y : Type*} [TopologicalSpace U]
    [TopologicalSpace Y] [ContractibleSpace U] (u₀ : U) (y : Y) :
    (prodContractibleHomotopyEquiv (Y := Y) u₀).invFun y = (u₀, y) := by
  rfl

/-! ### 2. General `n`-Sphere Poles, Punctured Hemispheres, Radial Contraction, and Equator -/

/-- Antipodal point `-p` on `TopCat.sphere.{u} n`. -/
public def sphereAntipode {n : ℕ} (p : TopCat.sphere.{u} n) : TopCat.sphere.{u} n :=
  ⟨⟨-(p.down : EuclideanSpace ℝ (Fin (n + 1))), by
    simp [mem_sphere_zero_iff_norm.mp p.down.property]⟩⟩

/-- Ambient vector of `sphereAntipode p` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
@[simp]
public lemma sphereAntipode_down_val {n : ℕ} (p : TopCat.sphere.{u} n) :
    ((sphereAntipode p).down : EuclideanSpace ℝ (Fin (n + 1))) =
      -(p.down : EuclideanSpace ℝ (Fin (n + 1))) := by rfl

/-- `sphereAntipode` is an involution on `TopCat.sphere.{u} n`. -/
public lemma sphereAntipode_involutive {n : ℕ} :
    Function.Involutive (sphereAntipode.{u} (n := n)) := fun p ↦
  ULift.ext (Subtype.ext (by simp [sphereAntipode]))

/-- Every point on `TopCat.sphere.{u} n` is distinct from its antipode. -/
public lemma ne_sphereAntipode {n : ℕ} (p : TopCat.sphere.{u} n) : p ≠ sphereAntipode p := by
  intro h
  have hv : (p.down : EuclideanSpace ℝ (Fin (n + 1))) =
      -(p.down : EuclideanSpace ℝ (Fin (n + 1))) :=
    congrArg (fun q : TopCat.sphere.{u} n ↦ (q.down : EuclideanSpace ℝ (Fin (n + 1)))) h
  have hzero : (p.down : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    have h2 : (2 : ℝ) • (p.down : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hv
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hnorm : ‖(p.down : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp p.down.property
  rw [hzero, norm_zero] at hnorm; norm_num at hnorm

/-- The north pole `(0, …, 0, 1)` of `TopCat.sphere.{u} n`. -/
public def sphereNorthPt (n : ℕ) : TopCat.sphere.{u} n :=
  ⟨⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩⟩

/-- The south pole `(0, …, 0, -1)` of `TopCat.sphere.{u} n`. -/
public def sphereSouthPt (n : ℕ) : TopCat.sphere.{u} n :=
  sphereAntipode (sphereNorthPt.{u} n)

/-- Ambient vector of `sphereNorthPt n`. -/
@[simp]
public lemma sphereNorthPt_down_val (n : ℕ) :
    ((sphereNorthPt.{u} n).down : EuclideanSpace ℝ (Fin (n + 1))) =
      EuclideanSpace.single (Fin.last n) 1 := by rfl

/-- Ambient vector of `sphereSouthPt n`. -/
@[simp]
public lemma sphereSouthPt_down_val (n : ℕ) :
    ((sphereSouthPt.{u} n).down : EuclideanSpace ℝ (Fin (n + 1))) =
      -EuclideanSpace.single (Fin.last n) 1 := by rfl

/-- Open punctured hemisphere `U_+(p) = S^n \ {-p}` around `p`. -/
public abbrev sphereUPlus {n : ℕ} (p : TopCat.sphere.{u} n) : Set (TopCat.sphere.{u} n) :=
  {sphereAntipode p}ᶜ

/-- Open punctured hemisphere `U_-(p) = S^n \ {p}` around `-p`. -/
public abbrev sphereUMinus {n : ℕ} (p : TopCat.sphere.{u} n) : Set (TopCat.sphere.{u} n) :=
  {p}ᶜ

/-- `sphereUPlus p` is open in `TopCat.sphere.{u} n`. -/
public lemma isOpen_sphereUPlus {n : ℕ} (p : TopCat.sphere.{u} n) : IsOpen (sphereUPlus p) := by
  have : T2Space (TopCat.sphere.{u} n) :=
    inferInstanceAs (T2Space (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
  exact isOpen_compl_singleton

/-- `sphereUMinus p` is open in `TopCat.sphere.{u} n`. -/
public lemma isOpen_sphereUMinus {n : ℕ} (p : TopCat.sphere.{u} n) : IsOpen (sphereUMinus p) := by
  have : T2Space (TopCat.sphere.{u} n) :=
    inferInstanceAs (T2Space (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
  exact isOpen_compl_singleton

/-- The punctured hemispheres `sphereUPlus p` and `sphereUMinus p` cover `TopCat.sphere.{u} n`. -/
public lemma sphereUPlus_union_sphereUMinus {n : ℕ} (p : TopCat.sphere.{u} n) :
    sphereUPlus p ∪ sphereUMinus p = Set.univ := by
  ext x
  simp only [sphereUPlus, sphereUMinus, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff,
    Set.mem_univ, iff_true]
  by_cases hx : x = p
  · left; intro h; exact ne_sphereAntipode p (hx.symm.trans h)
  · right; exact hx

/-- `p` belongs to `sphereUPlus p`. -/
public lemma mem_sphereUPlus {n : ℕ} (p : TopCat.sphere.{u} n) : p ∈ sphereUPlus p :=
  ne_sphereAntipode p

/-- `sphereAntipode p` belongs to `sphereUMinus p`. -/
public lemma sphereAntipode_mem_sphereUMinus {n : ℕ} (p : TopCat.sphere.{u} n) :
    sphereAntipode p ∈ sphereUMinus p :=
  (ne_sphereAntipode p).symm

private lemma contractibleSpace_sphere_compl_singleton {n : ℕ} (q : TopCat.sphere.{u} n) :
    ContractibleSpace ({q}ᶜ : Set (TopCat.sphere.{u} n)) := by
  let e : ({q}ᶜ : Set (TopCat.sphere.{u} n)) ≃ₜ
      ({q.down}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
    { toFun x := ⟨x.val.down, fun h ↦ x.property (ULift.ext h)⟩
      invFun y := ⟨⟨y.val⟩, fun h ↦ y.property (congrArg ULift.down h)⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_uliftDown.comp
        (continuous_subtype_val (p := (· ∈ ({q}ᶜ : Set (TopCat.sphere.{u} n)))))).subtype_mk _
      continuous_invFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _ }
  have : ContractibleSpace
      ({q.down}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
    TauCeti.contractibleSpace_sphere_compl_singleton q.down
  exact e.contractibleSpace

/-- The punctured hemisphere `sphereUPlus p` is contractible. -/
public theorem contractibleSpace_sphereUPlus {n : ℕ} (p : TopCat.sphere.{u} n) :
    ContractibleSpace (sphereUPlus p) :=
  contractibleSpace_sphere_compl_singleton (sphereAntipode p)

/-- The punctured hemisphere `sphereUMinus p` is contractible. -/
public theorem contractibleSpace_sphereUMinus {n : ℕ} (p : TopCat.sphere.{u} n) :
    ContractibleSpace (sphereUMinus p) :=
  contractibleSpace_sphere_compl_singleton p

private lemma convex_to_pole_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v w : E) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : v ≠ -w) (t : I) :
    (1 - (t : ℝ)) • v + (t : ℝ) • w ≠ 0 := by
  intro h0
  have h1 : (1 - (t : ℝ)) • v = -((t : ℝ) • w) := eq_neg_of_add_eq_zero_left h0
  have hn := congrArg (‖·‖) h1
  rw [norm_neg, norm_smul, norm_smul, hv, hw, mul_one, mul_one,
    Real.norm_of_nonneg (sub_nonneg.mpr t.property.right),
    Real.norm_of_nonneg t.property.left] at hn
  have ht : (t : ℝ) = 1 / 2 := by linarith
  have h1' : (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • (-w) := by
    rw [ht, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1; simpa [smul_neg] using h1
  exact hvw (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h1')

private lemma ne_neg_down_of_ne_antipode {n : ℕ} {x pole : TopCat.sphere.{u} n}
    (h : x ≠ sphereAntipode pole) :
    (x.down : EuclideanSpace ℝ (Fin (n + 1))) ≠ -(pole.down : EuclideanSpace ℝ (Fin (n + 1))) :=
  fun heq ↦ h (ULift.ext (Subtype.ext heq))

/-- Normalized linear path family contracting any subset `U ⊆ S^n \ {-pole}` to `pole`. -/
public def αToPole {n : ℕ} (pole : TopCat.sphere.{u} n) (U : Set (TopCat.sphere.{u} n))
    (hU : ∀ x : ↥U, x.val ≠ sphereAntipode pole) : C(↥U × I, TopCat.sphere.{u} n) where
  toFun q :=
    let w := (1 - (q.snd : ℝ)) • (q.fst.val.down : EuclideanSpace ℝ (Fin (n + 1))) +
      (q.snd : ℝ) • (pole.down : EuclideanSpace ℝ (Fin (n + 1)))
    ⟨⟨‖w‖⁻¹ • w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      have hw : w ≠ 0 := convex_to_pole_ne_zero _ _
        (mem_sphere_zero_iff_norm.mp q.fst.val.down.property)
        (mem_sphere_zero_iff_norm.mp pole.down.property)
        (ne_neg_down_of_ne_antipode (hU q.fst)) q.snd
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)⟩⟩
  continuous_toFun := by
    let w : ↥U × I → EuclideanSpace ℝ (Fin (n + 1)) := fun q ↦
      (1 - (q.snd : ℝ)) • (q.fst.val.down : EuclideanSpace ℝ (Fin (n + 1))) +
        (q.snd : ℝ) • (pole.down : EuclideanSpace ℝ (Fin (n + 1)))
    have hw_cont : Continuous w := by
      have h1 : Continuous (fun q : ↥U × I ↦ (q.fst.val.down : EuclideanSpace ℝ (Fin (n + 1)))) :=
        continuous_subtype_val.comp (continuous_uliftDown.comp
          ((continuous_subtype_val (p := (· ∈ U))).comp continuous_fst))
      have h2 : Continuous (fun q : ↥U × I ↦ (q.snd : ℝ)) :=
        continuous_subtype_val.comp continuous_snd
      exact ((continuous_const.sub h2).smul h1).add (h2.smul continuous_const)
    have hw_ne : ∀ q, ‖w q‖ ≠ 0 := fun q ↦ norm_ne_zero_iff.mpr <|
      convex_to_pole_ne_zero _ _ (mem_sphere_zero_iff_norm.mp q.fst.val.down.property)
        (mem_sphere_zero_iff_norm.mp pole.down.property)
        (ne_neg_down_of_ne_antipode (hU q.fst)) q.snd
    exact continuous_uliftUp.comp (Continuous.subtype_mk ((hw_cont.norm.inv₀ hw_ne).smul hw_cont) _)

/-- At `t = 0`, `αToPole` evaluates to `x.val`. -/
public lemma αToPole_zero {n : ℕ} (pole : TopCat.sphere.{u} n) (U : Set (TopCat.sphere.{u} n))
    (hU : ∀ x : ↥U, x.val ≠ sphereAntipode pole) (x : ↥U) : αToPole pole U hU (x, 0) = x.val := by
  refine ULift.ext (Subtype.ext ?_)
  change ‖(1 - (0 : ℝ)) • (x.val.down : EuclideanSpace ℝ (Fin (n + 1))) +
    (0 : ℝ) • (pole.down : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • _ = _
  simp [mem_sphere_zero_iff_norm.mp x.val.down.property]

/-- At `t = 1`, `αToPole` evaluates to `pole`. -/
public lemma αToPole_one {n : ℕ} (pole : TopCat.sphere.{u} n) (U : Set (TopCat.sphere.{u} n))
    (hU : ∀ x : ↥U, x.val ≠ sphereAntipode pole) (x : ↥U) : αToPole pole U hU (x, 1) = pole := by
  refine ULift.ext (Subtype.ext ?_)
  change ‖(1 - (1 : ℝ)) • (x.val.down : EuclideanSpace ℝ (Fin (n + 1))) +
    (1 : ℝ) • (pole.down : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • _ = _
  simp [mem_sphere_zero_iff_norm.mp pole.down.property]

private lemma norm_toLp_snoc_zero {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖(WithLp.toLp 2 (Fin.snoc (fun i : Fin (n + 1) ↦ v i) (0 : ℝ)) :
      EuclideanSpace ℝ (Fin (n + 2)))‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp

/-- Equatorial embedding `S^n ↪ S^{n+1}` appending `0` as the last coordinate. -/
public def sphereEquatorMap (n : ℕ) : C(TopCat.sphere.{u} n, TopCat.sphere.{u} (n + 1)) where
  toFun z :=
    ⟨⟨WithLp.toLp 2 (Fin.snoc (fun i : Fin (n + 1) ↦
        (z.down : EuclideanSpace ℝ (Fin (n + 1))) i) (0 : ℝ)), by
      rw [mem_sphere_zero_iff_norm, norm_toLp_snoc_zero]
      exact mem_sphere_zero_iff_norm.mp z.down.property⟩⟩
  continuous_toFun := by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    refine Fin.lastCases (by simp only [Fin.snoc_last]; exact continuous_const) (fun j ↦ ?_) i
    simp only [Fin.snoc_castSucc]
    exact (PiLp.continuous_apply _ _ j).comp (continuous_subtype_val.comp continuous_uliftDown)

/-- Every equatorial point lies in the overlap `sphereUPlus N ∩ sphereUMinus N`. -/
public lemma sphereEquatorMap_mem_inter (n : ℕ) (z : TopCat.sphere.{u} n) :
    sphereEquatorMap.{u} n z ∈
      sphereUPlus (sphereNorthPt.{u} (n + 1)) ∩ sphereUMinus (sphereNorthPt.{u} (n + 1)) := by
  have hlhs : ((sphereEquatorMap.{u} n z).down : EuclideanSpace ℝ (Fin (n + 2)))
      (Fin.last (n + 1)) = 0 := by
    dsimp [sphereEquatorMap]; exact Fin.snoc_last (α := fun _ ↦ ℝ) (0 : ℝ) _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlast := congrArg (fun q : TopCat.sphere.{u} (n + 1) ↦
      (q.down : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) h
    have hrhs : ((sphereAntipode (sphereNorthPt.{u} (n + 1))).down :
        EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) = -1 := by
      simp [sphereAntipode, sphereNorthPt]
    rw [hlhs, hrhs] at hlast; norm_num at hlast
  · have hlast := congrArg (fun q : TopCat.sphere.{u} (n + 1) ↦
      (q.down : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) h
    have hrhs : ((sphereNorthPt.{u} (n + 1)).down :
        EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) = 1 := by simp [sphereNorthPt]
    rw [hlhs, hrhs] at hlast; norm_num at hlast

/-- Equatorial inclusion `S^n → U_+(N_{n+1}) ∩ U_-(N_{n+1})`. -/
public def sphereEquatorMapToInter (n : ℕ) :
    C(TopCat.sphere.{u} n,
      ↥(sphereUPlus (sphereNorthPt.{u} (n + 1)) ∩ sphereUMinus (sphereNorthPt.{u} (n + 1)))) :=
  ⟨fun z ↦ ⟨sphereEquatorMap.{u} n z, sphereEquatorMap_mem_inter.{u} n z⟩,
    (sphereEquatorMap.{u} n).continuous.subtype_mk _⟩

/-- Underlying sphere point of `sphereEquatorMapToInter`. -/
@[simp]
public lemma sphereEquatorMapToInter_val (n : ℕ) (z : TopCat.sphere.{u} n) :
    (sphereEquatorMapToInter.{u} n z).val = sphereEquatorMap.{u} n z := by rfl

private def orthoNorthEquiv (n : ℕ) :
    (ℝ ∙ ((sphereNorthPt.{u} (n + 1)).down : EuclideanSpace ℝ (Fin (n + 2))))ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) where
  toFun v := WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (v : EuclideanSpace ℝ (Fin (n + 2))) i.castSucc)
  invFun w := ⟨WithLp.toLp 2 (Fin.snoc (fun i : Fin (n + 1) ↦ w i) (0 : ℝ)), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [sphereNorthPt, PiLp.inner_apply, PiLp.single_apply]⟩
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  left_inv v := by
    have hvlast : (v : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) = 0 := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
      simpa [sphereNorthPt, PiLp.inner_apply, PiLp.single_apply] using h
    refine Subtype.ext (PiLp.ext fun i ↦ ?_)
    refine Fin.lastCases (by simp [hvlast]) (fun j ↦ by simp) i
  right_inv w := by ext i; simp
  norm_map' v := by
    have hvlast : (v : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) = 0 := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
      simpa [sphereNorthPt, PiLp.inner_apply, PiLp.single_apply] using h
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖WithLp.toLp 2 (fun i : Fin (n + 1) ↦
        (v : EuclideanSpace ℝ (Fin (n + 2))) i.castSucc)‖ ^ 2 =
      ‖(v : EuclideanSpace ℝ (Fin (n + 2)))‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp [hvlast]

/-- Homotopy equivalence `U_+(N_{n+1}) ∩ U_-(N_{n+1}) ≃ₕ S^n` whose homotopy inverse is
`sphereEquatorMapToInter n`. -/
public def sphereEquatorHomotopyEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv
      ↥(sphereUPlus (sphereNorthPt.{u} (n + 1)) ∩ sphereUMinus (sphereNorthPt.{u} (n + 1)))
      (TopCat.sphere.{u} n) := by
  let N := sphereNorthPt.{u} (n + 1)
  let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := N.down
  let e1 : ↥(sphereUPlus N ∩ sphereUMinus N) ≃ₜ ({p₀}ᶜ ∩ {-p₀}ᶜ :
      Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :=
    { toFun x := ⟨x.val.down, ⟨fun h ↦ x.property.right (ULift.ext h),
        fun h ↦ x.property.left (ULift.ext h)⟩⟩
      invFun y := ⟨⟨y.val⟩, ⟨fun h ↦ y.property.right (congrArg ULift.down h),
        fun h ↦ y.property.left (congrArg ULift.down h)⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_uliftDown.comp
        (continuous_subtype_val (p := (· ∈ sphereUPlus N ∩ sphereUMinus N)))).subtype_mk _
      continuous_invFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _ }
  let e2 : Metric.sphere (0 : (ℝ ∙ (p₀ : EuclideanSpace ℝ (Fin (n + 2))))ᗮ) 1 ≃ₜ
      TopCat.sphere.{u} n :=
    { toFun y := ⟨⟨orthoNorthEquiv.{u} n y.val, by simp⟩⟩
      invFun z := ⟨(orthoNorthEquiv.{u} n).symm z.down, by simp⟩
      left_inv y := Subtype.ext ((orthoNorthEquiv.{u} n).symm_apply_apply y.val)
      right_inv z := ULift.ext (Subtype.ext ((orthoNorthEquiv.{u} n).apply_symm_apply z.down))
      continuous_toFun := continuous_uliftUp.comp
        (((orthoNorthEquiv.{u} n).continuous.comp continuous_subtype_val).subtype_mk
          (fun y ↦ by simp))
      continuous_invFun := ((orthoNorthEquiv.{u} n).symm.continuous.comp
        (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk (fun z ↦ by simp) }
  exact e1.toHomotopyEquiv.trans ((TauCeti.equatorHomotopyEquiv p₀).trans e2.toHomotopyEquiv)

/-- The homotopy inverse of `sphereEquatorHomotopyEquiv n` equals `sphereEquatorMapToInter n`. -/
public lemma sphereEquatorHomotopyEquiv_symm (n : ℕ) :
    (sphereEquatorHomotopyEquiv.{u} n).symm.toFun = sphereEquatorMapToInter.{u} n := by
  ext z : 1
  refine Subtype.ext (ULift.ext (Subtype.ext ?_))
  dsimp [sphereEquatorHomotopyEquiv]
  change (((TauCeti.equatorHomotopyEquiv (sphereNorthPt.{u} (n + 1)).down).symm.toFun
      ⟨(orthoNorthEquiv.{u} n).symm z.down, by simp⟩ :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) : EuclideanSpace ℝ (Fin (n + 2))) = _
  rw [TauCeti.coe_equatorHomotopyEquiv_symm_apply]; rfl

/-! ### 3. General Hemisphere Path-Space Cover, Trivializations, and Clutching Map -/

/-- The fixed-endpoint path space `P_p S^n = MappingPathFiber id p`. -/
public abbrev spherePathSpace {n : ℕ} (p : TopCat.sphere.{u} n) : Type u :=
  TauCeti.MappingPathFiber (ContinuousMap.id (TopCat.sphere.{u} n)) p

/-- Northern open subset `W_+(p) = proj ⁻¹' U_+(p)` of `spherePathSpace p`. -/
public def sphereWPlus {n : ℕ} (p : TopCat.sphere.{u} n) : Set (spherePathSpace p) :=
  TauCeti.MappingPathFiber.proj (ContinuousMap.id (TopCat.sphere.{u} n)) p ⁻¹' sphereUPlus p

/-- Southern open subset `W_-(p) = proj ⁻¹' U_-(p)` of `spherePathSpace p`. -/
public def sphereWMinus {n : ℕ} (p : TopCat.sphere.{u} n) : Set (spherePathSpace p) :=
  TauCeti.MappingPathFiber.proj (ContinuousMap.id (TopCat.sphere.{u} n)) p ⁻¹' sphereUMinus p

/-- Membership criterion for `sphereWPlus p`. -/
public lemma mem_sphereWPlus_iff {n : ℕ} (p : TopCat.sphere.{u} n) (q : spherePathSpace p) :
    q ∈ sphereWPlus p ↔
      TauCeti.MappingPathFiber.proj (ContinuousMap.id (TopCat.sphere.{u} n)) p q ∈ sphereUPlus p :=
  Iff.rfl

/-- Membership criterion for `sphereWMinus p`. -/
public lemma mem_sphereWMinus_iff {n : ℕ} (p : TopCat.sphere.{u} n) (q : spherePathSpace p) :
    q ∈ sphereWMinus p ↔
      TauCeti.MappingPathFiber.proj (ContinuousMap.id (TopCat.sphere.{u} n)) p q ∈
        sphereUMinus p :=
  Iff.rfl

/-- `sphereWPlus p` is open in `spherePathSpace p`. -/
public theorem isOpen_sphereWPlus {n : ℕ} (p : TopCat.sphere.{u} n) : IsOpen (sphereWPlus p) :=
  (isOpen_sphereUPlus p).preimage (TauCeti.MappingPathFiber.proj _ _).continuous

/-- `sphereWMinus p` is open in `spherePathSpace p`. -/
public theorem isOpen_sphereWMinus {n : ℕ} (p : TopCat.sphere.{u} n) : IsOpen (sphereWMinus p) :=
  (isOpen_sphereUMinus p).preimage (TauCeti.MappingPathFiber.proj _ _).continuous

/-- `sphereWPlus p` and `sphereWMinus p` cover `spherePathSpace p`. -/
public theorem sphereWPlus_union_sphereWMinus {n : ℕ} (p : TopCat.sphere.{u} n) :
    sphereWPlus p ∪ sphereWMinus p = Set.univ := by
  ext q
  simp only [sphereWPlus, sphereWMinus, Set.mem_union, Set.mem_preimage,
    TauCeti.MappingPathFiber.proj_apply, Set.mem_univ, iff_true]
  have h : q.val.fst ∈ sphereUPlus p ∪ sphereUMinus p := by
    rw [sphereUPlus_union_sphereUMinus]; trivial
  exact h

private def αPlus {n : ℕ} (p : TopCat.sphere.{u} n) :
    C(↥(sphereUPlus p) × I, TopCat.sphere.{u} n) :=
  αToPole p (sphereUPlus p) (fun x ↦ x.property)

private def αMinus {n : ℕ} (p : TopCat.sphere.{u} n) :
    C(↥(sphereUMinus p) × I, TopCat.sphere.{u} n) :=
  αToPole (sphereAntipode p) (sphereUMinus p)
    (fun x h ↦ x.property (by rw [sphereAntipode_involutive p] at h; exact h))

private lemma αPlus_zero {n : ℕ} (p : TopCat.sphere.{u} n) (x : ↥(sphereUPlus p)) :
    αPlus p (x, 0) = x.val := αToPole_zero p (sphereUPlus p) _ x

private lemma αPlus_one {n : ℕ} (p : TopCat.sphere.{u} n) (x : ↥(sphereUPlus p)) :
    αPlus p (x, 1) = p := αToPole_one p (sphereUPlus p) _ x

private lemma αMinus_zero {n : ℕ} (p : TopCat.sphere.{u} n) (x : ↥(sphereUMinus p)) :
    αMinus p (x, 0) = x.val := αToPole_zero (sphereAntipode p) (sphereUMinus p) _ x

private lemma αMinus_one {n : ℕ} (p : TopCat.sphere.{u} n) (x : ↥(sphereUMinus p)) :
    αMinus p (x, 1) = sphereAntipode p := αToPole_one (sphereAntipode p) (sphereUMinus p) _ x

private def αInter {n : ℕ} (p : TopCat.sphere.{u} n) :
    C(↥(sphereUPlus p ∩ sphereUMinus p) × I, TopCat.sphere.{u} n) :=
  (αPlus p).comp ((ContinuousMap.inclusion Set.inter_subset_left).prodMap (ContinuousMap.id I))

private def sphereMeridian {n : ℕ} (p : TopCat.sphere.{u} n)
    (x₀ : ↥(sphereUPlus p ∩ sphereUMinus p)) : Path (sphereAntipode p) p :=
  (⟨(αMinus p).curry ⟨x₀.val, x₀.property.right⟩, αMinus_zero p _, αMinus_one p _⟩ :
    Path x₀.val (sphereAntipode p)).symm.trans
    (⟨(αPlus p).curry ⟨x₀.val, x₀.property.left⟩, αPlus_zero p _, αPlus_one p _⟩ : Path x₀.val p)

/-- Homotopy equivalence `sphereWPlus p ≃ₕ Path p p`. -/
public def spherePathEquivPlus {n : ℕ} (p : TopCat.sphere.{u} n) :
    ContinuousMap.HomotopyEquiv ↥(sphereWPlus p) (Path p p) :=
  (preimageHomeoMappingPathFiber p (sphereUPlus p)).toHomotopyEquiv.trans
    ((mappingPathFiberTriv (ContinuousMap.subtypeVal (sphereUPlus p)) p p
        (αPlus p) (αPlus_zero p) (αPlus_one p)).symm.trans
      (have := contractibleSpace_sphereUPlus p
       prodContractibleHomotopyEquiv ⟨p, mem_sphereUPlus p⟩))

/-- Homotopy equivalence `sphereWMinus p ≃ₕ Path p p` induced by an equatorial point `x₀`. -/
public def spherePathEquivMinus {n : ℕ} (p : TopCat.sphere.{u} n)
    (x₀ : ↥(sphereUPlus p ∩ sphereUMinus p)) :
    ContinuousMap.HomotopyEquiv ↥(sphereWMinus p) (Path p p) :=
  (preimageHomeoMappingPathFiber p (sphereUMinus p)).toHomotopyEquiv.trans
    ((mappingPathFiberTriv (ContinuousMap.subtypeVal (sphereUMinus p)) (sphereAntipode p) p
        (αMinus p) (αMinus_zero p) (αMinus_one p)).symm.trans
      ((have := contractibleSpace_sphereUMinus p
        prodContractibleHomotopyEquiv ⟨sphereAntipode p, sphereAntipode_mem_sphereUMinus p⟩).trans
        (Path.prependHomotopyEquiv (sphereMeridian p x₀) p).symm))

/-- Homotopy equivalence `E × Path p p ≃ₕ sphereWPlus p ∩ sphereWMinus p` for any equatorial
homotopy model `e : sphereUPlus p ∩ sphereUMinus p ≃ₕ E`. -/
public def spherePathEquivInter {n : ℕ} {E : Type v} [TopologicalSpace E]
    (p : TopCat.sphere.{u} n)
    (e : ContinuousMap.HomotopyEquiv ↥(sphereUPlus p ∩ sphereUMinus p) E) :
    ContinuousMap.HomotopyEquiv (E × Path p p) ↥(sphereWPlus p ∩ sphereWMinus p) :=
  (e.symm.prodCongr (ContinuousMap.HomotopyEquiv.refl (Path p p))).trans
    ((mappingPathFiberTriv (ContinuousMap.subtypeVal (sphereUPlus p ∩ sphereUMinus p)) p p
        (αInter p) (fun x ↦ αPlus_zero p ⟨x.val, x.property.left⟩)
        (fun x ↦ αPlus_one p ⟨x.val, x.property.left⟩)).trans
      (preimageHomeoMappingPathFiber p (sphereUPlus p ∩ sphereUMinus p)).symm.toHomotopyEquiv)

/-- Equatorial clutching transition map `E × Path p p → Path p p` comparing the southern and
northern hemisphere trivializations of `spherePathSpace p`. -/
public def spherePathClutchMap {n : ℕ} {E : Type v} [TopologicalSpace E]
    (p : TopCat.sphere.{u} n)
    (e : ContinuousMap.HomotopyEquiv ↥(sphereUPlus p ∩ sphereUMinus p) E) (z₀ : E) :
    C(E × Path p p, Path p p) :=
  (spherePathEquivMinus p (e.invFun z₀)).toFun.comp
    ((ContinuousMap.inclusion Set.inter_subset_right).comp (spherePathEquivInter p e).toFun)

/-- Definitional factorization of `spherePathClutchMap`. -/
public lemma spherePathClutchMap_eq {n : ℕ} {E : Type v} [TopologicalSpace E]
    (p : TopCat.sphere.{u} n)
    (e : ContinuousMap.HomotopyEquiv ↥(sphereUPlus p ∩ sphereUMinus p) E) (z₀ : E) :
    spherePathClutchMap p e z₀ =
      (spherePathEquivMinus p (e.invFun z₀)).toFun.comp
        ((ContinuousMap.inclusion Set.inter_subset_right).comp
          (spherePathEquivInter p e).toFun) := by rfl

private lemma spherePathEquivInter_toFun_val_snd {n : ℕ} {E : Type v} [TopologicalSpace E]
    (p : TopCat.sphere.{u} n)
    (e : ContinuousMap.HomotopyEquiv ↥(sphereUPlus p ∩ sphereUMinus p) E)
    (z : E) (ω : Path p p) (t : I) :
    ((spherePathEquivInter p e).toFun (z, ω)).val.val.snd t =
      ((⟨(αPlus p).curry ⟨(e.invFun z).val, (e.invFun z).property.left⟩,
        αPlus_zero p _, αPlus_one p _⟩ : Path (e.invFun z).val p).trans ω) t := by
  dsimp [spherePathEquivInter]
  exact mappingPathFiberTriv_toFun_snd
    (ContinuousMap.subtypeVal (sphereUPlus p ∩ sphereUMinus p)) p p
    (αInter p) (fun x ↦ αPlus_zero p ⟨x.val, x.property.left⟩)
    (fun x ↦ αPlus_one p ⟨x.val, x.property.left⟩) (e.invFun z) ω t

/-- Over `E × Path p p`, the northern trivialization projection is homotopic to `ContinuousMap.snd`
for any equatorial homotopy model `e : sphereUPlus p ∩ sphereUMinus p ≃ₕ E`. -/
public theorem spherePathEquivPlus_comp_inter_homotopic_snd {n : ℕ} {E : Type v}
    [TopologicalSpace E] (p : TopCat.sphere.{u} n)
    (e : ContinuousMap.HomotopyEquiv ↥(sphereUPlus p ∩ sphereUMinus p) E) :
    ((spherePathEquivPlus p).toFun.comp
      ((ContinuousMap.inclusion Set.inter_subset_left).comp
        (spherePathEquivInter p e).toFun)).Homotopic ContinuousMap.snd := by
  let g : C(E × Path p p, Path p p) :=
    (spherePathEquivPlus p).toFun.comp
      ((ContinuousMap.inclusion Set.inter_subset_left).comp (spherePathEquivInter p e).toFun)
  let αEq : C((E × Path p p) × I, TopCat.sphere.{u} n) :=
    ⟨fun q ↦ αPlus p (⟨(e.invFun q.fst.fst).val, (e.invFun q.fst.fst).property.left⟩, q.snd),
      (αPlus p).continuous.comp (((ContinuousMap.inclusion Set.inter_subset_left).continuous.comp
        (e.invFun.continuous.comp (continuous_fst.comp continuous_fst))).prodMk continuous_snd)⟩
  let ωExt : C((E × Path p p) × I, TopCat.sphere.{u} n) :=
    ⟨fun q ↦ q.fst.snd q.snd, continuous_eval.comp (((continuous_induced_dom :
      Continuous (Path.toContinuousMap : Path p p → C(I, TopCat.sphere.{u} n))).comp
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)⟩
  let fComp : C(E × Path p p, C(I, TopCat.sphere.{u} n)) :=
    ⟨fun q ↦ (g q).toContinuousMap, continuous_induced_dom.comp g.continuous⟩
  have hfComp : ∀ q t, fComp q t =
      ((⟨αEq.curry q, αPlus_zero p _, αPlus_one p _⟩ : Path (e.invFun q.fst).val p).symm.trans
        ((⟨αEq.curry q, αPlus_zero p _, αPlus_one p _⟩ : Path (e.invFun q.fst).val p).trans
          ⟨ωExt.curry q, q.snd.source, q.snd.target⟩)) t := fun ⟨z, ω⟩ t ↦ by
    let q₀ := preimageHomeoMappingPathFiber p (sphereUPlus p)
      (ContinuousMap.inclusion Set.inter_subset_left ((spherePathEquivInter p e).toFun (z, ω)))
    have hinv := mappingPathFiberTriv_invFun_snd
      (ContinuousMap.subtypeVal (sphereUPlus p)) p p (αPlus p) (αPlus_zero p) (αPlus_one p) q₀
    have hVal : g (z, ω) =
        (⟨αEq.curry (z, ω), αPlus_zero p _, αPlus_one p _⟩ : Path (e.invFun z).val p).symm.trans
          ((⟨αEq.curry (z, ω), αPlus_zero p _, αPlus_one p _⟩ : Path (e.invFun z).val p).trans
            ⟨ωExt.curry (z, ω), ω.source, ω.target⟩) := by
      change (spherePathEquivPlus p).toFun
          (ContinuousMap.inclusion Set.inter_subset_left
            ((spherePathEquivInter p e).toFun (z, ω))) = _
      dsimp only [spherePathEquivPlus, ContinuousMap.HomotopyEquiv.trans,
        Homeomorph.toHomotopyEquiv, ContinuousMap.HomotopyEquiv.symm, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, prodContractibleHomotopyEquiv_toFun, ContinuousMap.snd_apply]
      refine hinv.trans (congrArg₂ Path.trans (congrArg Path.symm (Path.ext rfl)) ?_)
      exact Path.ext (funext fun u ↦ spherePathEquivInter_toFun_val_snd p e z ω u)
    exact congrFun (congrArg DFunLike.coe hVal) t
  obtain ⟨H, hH0, hH1⟩ := exists_homotopy_symm_trans_trans
    (a := fun q : E × Path p p ↦ (e.invFun q.fst).val) (b := fun _ ↦ p) (c := p)
    αEq (fun q ↦ αPlus_zero p _) (fun q ↦ αPlus_one p _) ωExt
    (fun q ↦ q.snd.source) (fun q ↦ q.snd.target) fComp hfComp
  exact ⟨{
    toFun := fun q ↦ ⟨H q, hH0 q.fst q.snd, hH1 q.fst q.snd⟩
    continuous_toFun := continuous_induced_rng.2 H.continuous
    map_zero_left := fun ⟨z, ω⟩ ↦ Path.ext (funext fun t ↦
      congrFun (congrArg DFunLike.coe (H.map_zero_left (z, ω))) t)
    map_one_left := fun ⟨z, ω⟩ ↦ Path.ext (funext fun t ↦
      congrFun (congrArg DFunLike.coe (H.map_one_left (z, ω))) t) }⟩

/-- Restricting `spherePathClutchMap p e z₀` to the basepoint fiber `{z₀} × Path p p` yields a map
homotopic to the identity on `Path p p`. -/
public theorem spherePathClutchMap_basepoint_homotopic_id {n : ℕ} {E : Type v}
    [TopologicalSpace E] (p : TopCat.sphere.{u} n)
    (e : ContinuousMap.HomotopyEquiv ↥(sphereUPlus p ∩ sphereUMinus p) E) (z₀ : E) :
    ((spherePathClutchMap p e z₀).comp
      (ContinuousMap.prodMk (ContinuousMap.const (Path p p) z₀)
        (ContinuousMap.id (Path p p)))).Homotopic (ContinuousMap.id (Path p p)) := by
  let x₀ := e.invFun z₀
  let pM : Path x₀.val (sphereAntipode p) :=
    ⟨(αMinus p).curry ⟨x₀.val, x₀.property.right⟩, αMinus_zero p _, αMinus_one p _⟩
  let pP : Path x₀.val p :=
    ⟨(αPlus p).curry ⟨x₀.val, x₀.property.left⟩, αPlus_zero p _, αPlus_one p _⟩
  let m : Path (sphereAntipode p) p := sphereMeridian p x₀
  have hcomp : (spherePathClutchMap p e z₀).comp
      (ContinuousMap.prodMk (ContinuousMap.const (Path p p) z₀) (ContinuousMap.id (Path p p))) =
      (Path.prepend m.symm p).comp ((Path.prepend pM.symm p).comp (Path.prepend pP p)) := by
    ext ω t
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      Path.prepend_apply, Path.prepend_apply, Path.prepend_apply]
    have hstep :
        spherePathClutchMap p e z₀ (z₀, ω) = m.symm.trans (pM.symm.trans (pP.trans ω)) := by
      dsimp only [spherePathClutchMap, spherePathEquivMinus, ContinuousMap.HomotopyEquiv.trans,
        Homeomorph.toHomotopyEquiv, ContinuousMap.HomotopyEquiv.symm, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, prodContractibleHomotopyEquiv_toFun, ContinuousMap.snd_apply]
      change (Path.prependHomotopyEquiv m p).symm.toFun _ = _
      rw [Path.prependHomotopyEquiv_symm_apply]
      refine congrArg (Path.trans m.symm) ?_
      have := contractibleSpace_sphereUMinus p
      rw [prodContractibleHomotopyEquiv_toFun, ContinuousMap.snd_apply]
      let q₀ := preimageHomeoMappingPathFiber p (sphereUMinus p)
        (ContinuousMap.inclusion Set.inter_subset_right ((spherePathEquivInter p e).toFun (z₀, ω)))
      have hinv := mappingPathFiberTriv_invFun_snd
        (ContinuousMap.subtypeVal (sphereUMinus p)) (sphereAntipode p) p
        (αMinus p) (αMinus_zero p) (αMinus_one p) q₀
      refine hinv.trans ?_
      have hLeft :
          (⟨(αMinus p).curry q₀.val.fst, αMinus_zero p _, αMinus_one p _⟩ :
            Path _ (sphereAntipode p)).symm = pM.symm :=
        congrArg Path.symm (Path.ext rfl)
      have hRight :
          (⟨q₀.val.snd, q₀.property.left, q₀.property.right⟩ : Path _ p) = pP.trans ω :=
        Path.ext (funext fun u ↦ spherePathEquivInter_toFun_val_snd p e z₀ ω u)
      exact congrArg₂ Path.trans hLeft hRight
    exact congrFun (congrArg DFunLike.coe hstep) t
  rw [hcomp]
  obtain ⟨H1⟩ := Path.homotopic_prepend_comp_prepend pM.symm pP p
  have h2 : ((Path.prepend m.symm p).comp
      ((Path.prepend pM.symm p).comp (Path.prepend pP p))).Homotopic
      ((Path.prepend m.symm p).comp (Path.prepend m p)) :=
    ⟨{ toFun := fun q ↦ (Path.prepend m.symm p) (H1 q)
       continuous_toFun := (Path.prepend m.symm p).continuous.comp H1.continuous
       map_zero_left := fun ω ↦ congrArg (Path.prepend m.symm p) (H1.map_zero_left ω)
       map_one_left := fun ω ↦ congrArg (Path.prepend m.symm p) (H1.map_one_left ω) }⟩
  have h3 : ((Path.prepend m.symm p).comp (Path.prepend m p)).Homotopic
      (ContinuousMap.id (Path p p)) :=
    (Path.homotopic_prepend_comp_prepend m.symm m p).trans
      ((Path.Homotopic.prepend ⟨(Path.Homotopy.reflSymmTrans m).symm⟩ p).trans
        (Path.homotopic_prepend_refl p p))
  exact h2.trans h3

-- Non-vacuity check on `TopCat.sphere.{0} 2` with the canonical equatorial homotopy equivalence.
example :
    ((spherePathClutchMap (sphereNorthPt.{0} 2) (sphereEquatorHomotopyEquiv.{0} 1)
        (sphereNorthPt.{0} 1)).comp
      (ContinuousMap.prodMk (ContinuousMap.const _ (sphereNorthPt.{0} 1))
        (ContinuousMap.id _))).Homotopic (ContinuousMap.id _) :=
  spherePathClutchMap_basepoint_homotopic_id (sphereNorthPt.{0} 2)
    (sphereEquatorHomotopyEquiv.{0} 1) (sphereNorthPt.{0} 1)

end PaperLib.AlgebraicTopology.LoopSpace
