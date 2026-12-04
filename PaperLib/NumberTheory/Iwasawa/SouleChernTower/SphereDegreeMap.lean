/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.ReducedSuspension
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient

import PaperLib.AlgebraicTopology.Homotopy.SmashProduct
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
import TauCeti.Topology.Homotopy.HomotopyGroup.TransAt

/-!
# Uniform Degree-`d` Self-Maps of Euclidean Spheres and Suspension Compatibility

This module constructs uniform based self-maps `sphereDegreeMap k d : C(S^{k+1}, S^{k+1})`
descending from `d`-fold wrapping along the first coordinate of the cube `I^{k+1}` via
`TauCeti.cubeToSphere`, proves strict functoriality (`0`, `1`, composition), constructs the
canonical pointed suspension homeomorphism `sphereSuspHomeo : Σ S^{k+1} ≃ₜ S^{k+2}` intertwining
`ReducedSuspension.map (sphereDegreeMap k d)` with `sphereDegreeMap (k + 1) d` strictly, and
computes the induced action on `π_{k+1}`, singular homology, and reduced singular homology.

## Main definitions

- `wrapLoop`: `d`-fold wrapping generalized loop `(I^{k+1}, ∂I^{k+1}) → (S^{k+1}, N)`.
- `sphereGenClass`: tautological generator `⟦TauCeti.sphereGenLoop (k + 1)⟧` of `π_{k+1}(S^{k+1})`.
- `sphereDegreeMap`: uniform degree-`d` based self-map `C(S^{k+1}, S^{k+1})`.
- `sphereSuspHomeo`: canonical pointed homeomorphism `Σ S^{k+1} ≃ₜ S^{k+2}`.

## Main results

- `sphereDegreeMap_zero`, `sphereDegreeMap_one`, `sphereDegreeMap_comp`: strict monoid law
  `f_{k, e} ∘ f_{k, d} = f_{k, e * d}`.
- `sphereDegreeMap_succ_comp_sphereSuspHomeo`: strict compatibility with reduced suspension.
- `homotopic_wrapLoop_succ`, `mk_wrapLoop_eq_pow`, `homotopyGroup_mapLeft_sphereDegreeMap`:
  precomposition with `sphereDegreeMap k d` acts on `π_{k+1}(X, x₀)` by `a ↦ a ^ d`.
- `singularHomology_map_sphereDegreeMap`, `reducedSingularHomology_map_sphereDegreeMap`,
  `reducedSingularHomologyTopCatSphereIso_inv_comp_sphereDegreeMap`: `sphereDegreeMap k d` acts as
  multiplication by `(d : ℤ)` on singular and reduced singular homology.

## References

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §2.2, §4.1–4.2.
- J. A. Neisendorfer, *Algebraic Methods in Unstable Homotopy Theory*, New Mathematical
  Monographs **12**, Cambridge University Press, 2010, Ch. 1.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Metric Set Topology Topology.Homotopy
open scoped unitInterval Topology.Homotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereDegreeMap

/-! ### 1. Uniform Degree-`d` Self-Maps of Euclidean Spheres -/

private def wrapStep (d j : ℕ) (t : I) : I :=
  Set.projIcc 0 1 zero_le_one ((d : ℝ) * (t : ℝ) - (j : ℝ))

private lemma continuous_wrapStep (d j : ℕ) : Continuous (wrapStep d j) := by
  unfold wrapStep; fun_prop

private lemma wrapStep_eq_of_mem {d j : ℕ} {t : I}
    (hlo : (j : ℝ) ≤ (d : ℝ) * (t : ℝ)) (hhi : (d : ℝ) * (t : ℝ) ≤ (j : ℝ) + 1) :
    (wrapStep d j t : ℝ) = (d : ℝ) * (t : ℝ) - (j : ℝ) := by
  rw [wrapStep, Set.coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma wrapStep_eq_zero_of_eq {d j : ℕ} {t : I} (h : (d : ℝ) * (t : ℝ) = (j : ℝ)) :
    wrapStep d j t = 0 := by
  ext; rw [wrapStep, Set.coe_projIcc, h, sub_self, Set.Icc.coe_zero]; norm_num

private lemma wrapStep_eq_one_of_eq {d j : ℕ} {t : I} (h : (d : ℝ) * (t : ℝ) = (j : ℝ) + 1) :
    wrapStep d j t = 1 := by
  ext; rw [wrapStep, Set.coe_projIcc, h, add_sub_cancel_left, Set.Icc.coe_one]; norm_num

private def wrapIdx (d : ℕ) (t : I) : ℕ :=
  min (d - 1) ⌊(d : ℝ) * (t : ℝ)⌋₊

private lemma wrapIdx_lt {d : ℕ} (hd : 0 < d) (t : I) : wrapIdx d t < d := by
  rw [wrapIdx]; omega

private lemma wrapIdx_bounds {d : ℕ} (hd : 0 < d) (t : I) :
    (wrapIdx d t : ℝ) ≤ (d : ℝ) * (t : ℝ) ∧ (d : ℝ) * (t : ℝ) ≤ (wrapIdx d t : ℝ) + 1 := by
  have hu0 : 0 ≤ (d : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg d) t.2.1
  have hu1 : (d : ℝ) * (t : ℝ) ≤ (d : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg d)
  by_cases hlt : (d : ℝ) * (t : ℝ) < (d : ℝ)
  · have hfl_lt : ⌊(d : ℝ) * (t : ℝ)⌋₊ < d := (Nat.floor_lt hu0).2 hlt
    rw [show wrapIdx d t = ⌊(d : ℝ) * (t : ℝ)⌋₊ by rw [wrapIdx, min_eq_right (by omega)]]
    exact ⟨Nat.floor_le hu0, (Nat.lt_floor_add_one _).le⟩
  · have heq : (d : ℝ) * (t : ℝ) = (d : ℝ) := le_antisymm hu1 (not_lt.1 hlt)
    have hfl : ⌊(d : ℝ) * (t : ℝ)⌋₊ = d := by rw [heq, Nat.floor_natCast]
    rw [show wrapIdx d t = d - 1 by rw [wrapIdx, hfl, min_eq_left (by omega)], heq]
    have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd
    exact ⟨by linarith, hcast.symm.le⟩

private def wrapFun (k d : ℕ) (z : I^(Fin (k + 1))) :
    sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 :=
  if d = 0 then TauCeti.sphereNorthPole (k + 1)
  else TauCeti.cubeToSphere (k + 1) (Function.update z 0 (wrapStep d (wrapIdx d (z 0)) (z 0)))

private lemma wrapFun_eq_of_interval (k : ℕ) {d j : ℕ} (hd : 0 < d) (hj : j < d)
    {z : I^(Fin (k + 1))}
    (hlo : (j : ℝ) ≤ (d : ℝ) * (z 0 : ℝ)) (hhi : (d : ℝ) * (z 0 : ℝ) ≤ (j : ℝ) + 1) :
    wrapFun k d z =
      TauCeti.cubeToSphere (k + 1) (Function.update z 0 (wrapStep d j (z 0))) := by
  simp only [wrapFun, hd.ne', ↓reduceIte]
  rcases hhi.lt_or_eq with hlt | heq
  · have hu0 : 0 ≤ (d : ℝ) * (z 0 : ℝ) := mul_nonneg (Nat.cast_nonneg d) (z 0).2.1
    have hfl : ⌊(d : ℝ) * (z 0 : ℝ)⌋₊ = j := (Nat.floor_eq_iff hu0).2 ⟨hlo, hlt⟩
    rw [show wrapIdx d (z 0) = j by rw [wrapIdx, hfl, min_eq_right (by omega)]]
  · have hstep1 : wrapStep d j (z 0) = 1 := wrapStep_eq_one_of_eq heq
    have hrhs : TauCeti.cubeToSphere (k + 1) (Function.update z 0 (wrapStep d j (z 0))) =
        TauCeti.sphereNorthPole (k + 1) := by
      rw [TauCeti.cubeToSphere_eq_sphereNorthPole_iff]
      exact ⟨0, Or.inr (by simp [hstep1])⟩
    rw [hrhs, TauCeti.cubeToSphere_eq_sphereNorthPole_iff]
    by_cases hj1 : j + 1 < d
    · have hfl : ⌊(d : ℝ) * (z 0 : ℝ)⌋₊ = j + 1 := by
        rw [heq, show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
      have hidx : wrapIdx d (z 0) = j + 1 := by rw [wrapIdx, hfl, min_eq_right (by omega)]
      have hstep0 : wrapStep d (j + 1) (z 0) = 0 :=
        wrapStep_eq_zero_of_eq (by rw [heq]; push_cast; rfl)
      exact ⟨0, Or.inl (by simp [hidx, hstep0])⟩
    · have hfl : ⌊(d : ℝ) * (z 0 : ℝ)⌋₊ = d := by
        rw [heq, show ((j : ℝ) + 1) = (d : ℝ) by exact_mod_cast (by omega : j + 1 = d),
          Nat.floor_natCast]
      have hidx : wrapIdx d (z 0) = j := by rw [wrapIdx, hfl, min_eq_left (by omega)]; omega
      exact ⟨0, Or.inr (by simp [hidx, hstep1])⟩

private abbrev wrapSlab (k d j : ℕ) : Set (I^(Fin (k + 1))) :=
  {z | (j : ℝ) ≤ (d : ℝ) * (z 0 : ℝ) ∧ (d : ℝ) * (z 0 : ℝ) ≤ (j : ℝ) + 1}

private lemma isClosed_wrapSlab (k d j : ℕ) : IsClosed (wrapSlab k d j) := by
  have hcont : Continuous fun z : I^(Fin (k + 1)) ↦ (d : ℝ) * (z 0 : ℝ) :=
    continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0))
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

private lemma continuousOn_wrapFun_union (k d : ℕ) (hd : 0 < d) :
    ∀ m ≤ d, ContinuousOn (wrapFun k d) (⋃ j ∈ Finset.range m, wrapSlab k d j) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert]
    have hclosed_u : IsClosed (⋃ j ∈ Finset.range m, wrapSlab k d j) :=
      (Finset.finite_toSet _).isClosed_biUnion fun j _ ↦ isClosed_wrapSlab k d j
    have hg : Continuous fun z : I^(Fin (k + 1)) ↦
        TauCeti.cubeToSphere (k + 1) (Function.update z 0 (wrapStep d m (z 0))) := by
      refine (TauCeti.cubeToSphere (k + 1)).continuous.comp (continuous_pi fun i ↦ ?_)
      by_cases hi : i = 0
      · subst hi; simp only [Function.update_self]
        exact (continuous_wrapStep d m).comp (continuous_apply 0)
      · simp only [Function.update_of_ne hi]; exact continuous_apply i
    have hcont_m : ContinuousOn (wrapFun k d) (wrapSlab k d m) :=
      hg.continuousOn.congr fun z hz ↦ wrapFun_eq_of_interval k hd (by omega) hz.1 hz.2
    exact hcont_m.union_of_isClosed (ih (by omega)) (isClosed_wrapSlab k d m) hclosed_u

private lemma continuous_wrapFun (k d : ℕ) : Continuous (wrapFun k d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hconst : wrapFun k 0 = fun _ ↦ TauCeti.sphereNorthPole (k + 1) := by
      funext z; simp [wrapFun]
    rw [hconst]; exact continuous_const
  · rw [← continuousOn_univ]
    refine (continuousOn_wrapFun_union k d hd d le_rfl).mono fun z _ ↦ ?_
    exact Set.mem_iUnion₂.2 ⟨wrapIdx d (z 0), Finset.mem_range.2 (wrapIdx_lt hd (z 0)),
      wrapIdx_bounds hd (z 0)⟩

/-- The `d`-fold wrapping generalized loop `(I^{k+1}, ∂I^{k+1}) → (S^{k+1}, sphereNorthPole (k+1))`
along the first cube coordinate (`\label{def:sct-sdm-degree-map}`). -/
def wrapLoop (k d : ℕ) :
    Ω^ (Fin (k + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)
      (TauCeti.sphereNorthPole (k + 1)) :=
  ⟨⟨wrapFun k d, continuous_wrapFun k d⟩, fun z hz ↦ by
    change wrapFun k d z = TauCeti.sphereNorthPole (k + 1)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [wrapFun]
    · obtain ⟨i, hi⟩ := hz
      by_cases hi0 : i = 0
      · subst hi0
        rcases hi with h0 | h1
        · have hmul0 : (d : ℝ) * (z 0 : ℝ) = (0 : ℕ) := by rw [h0]; simp
          rw [wrapFun_eq_of_interval k hd hd (j := 0) (by rw [hmul0]) (by rw [hmul0]; norm_num),
            TauCeti.cubeToSphere_eq_sphereNorthPole_iff]
          exact ⟨0, Or.inl (by simp [wrapStep_eq_zero_of_eq hmul0])⟩
        · have hd1 : d - 1 < d := by omega
          have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd
          have hmul1 : (d : ℝ) * (z 0 : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by
            rw [h1, Set.Icc.coe_one, mul_one, hcast]
          rw [wrapFun_eq_of_interval k hd hd1 (j := d - 1) (by linarith) hmul1.le,
            TauCeti.cubeToSphere_eq_sphereNorthPole_iff]
          exact ⟨0, Or.inr (by simp [wrapStep_eq_one_of_eq hmul1])⟩
      · simp only [wrapFun, hd.ne', ↓reduceIte, TauCeti.cubeToSphere_eq_sphereNorthPole_iff]
        exact ⟨i, by simpa [hi0] using hi⟩⟩

private lemma wrapLoop_apply (k d : ℕ) (z : I^(Fin (k + 1))) :
    wrapLoop k d z = wrapFun k d z := rfl

/-- The tautological generator `⟦TauCeti.sphereGenLoop (k + 1)⟧` of
`π_{k+1}(S^{k+1}, sphereNorthPole (k + 1))` (`\label{def:sct-sdm-degree-map}`). -/
def sphereGenClass (k : ℕ) :
    HomotopyGroup (Fin (k + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)
      (TauCeti.sphereNorthPole (k + 1)) :=
  ⟦TauCeti.sphereGenLoop (k + 1)⟧

/-- The uniform degree-`d` based self-map `S^{k+1} → S^{k+1}` descending from `wrapLoop k d`
along `TauCeti.cubeToSphere` (`\label{def:sct-sdm-degree-map}`). -/
def sphereDegreeMap (k d : ℕ) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :=
  GenLoop.toSphere (wrapLoop k d)

/-- `sphereDegreeMap k d` preserves `sphereNorthPole (k + 1)`
(`\label{def:sct-sdm-degree-map}`). -/
@[simp]
theorem sphereDegreeMap_northPole (k d : ℕ) :
    sphereDegreeMap k d (TauCeti.sphereNorthPole (k + 1)) = TauCeti.sphereNorthPole (k + 1) :=
  GenLoop.toSphere_sphereNorthPole (wrapLoop k d)

/-- Evaluation of `sphereDegreeMap k d` on `TauCeti.cubeToSphere (k + 1) z`
(`\label{def:sct-sdm-degree-map}`). -/
@[simp]
theorem sphereDegreeMap_cubeToSphere (k d : ℕ) (z : I^(Fin (k + 1))) :
    sphereDegreeMap k d (TauCeti.cubeToSphere (k + 1) z) = wrapLoop k d z :=
  GenLoop.toSphere_cubeToSphere (wrapLoop k d) z

/-- `sphereDegreeMap k 0` is the constant map at the north pole
(`\label{thm:sct-sdm-strict}`). -/
@[simp]
theorem sphereDegreeMap_zero (k : ℕ) :
    sphereDegreeMap k 0 = ContinuousMap.const _ (TauCeti.sphereNorthPole (k + 1)) := by
  refine ContinuousMap.ext fun s ↦ ?_
  obtain ⟨z, rfl⟩ := TauCeti.cubeToSphere_surjective (k + 1) s
  rw [sphereDegreeMap_cubeToSphere, wrapLoop_apply, ContinuousMap.const_apply]
  simp [wrapFun]

/-- `sphereDegreeMap k 1` is strictly the identity map on `S^{k+1}`
(`\label{thm:sct-sdm-strict}`). -/
@[simp]
theorem sphereDegreeMap_one (k : ℕ) :
    sphereDegreeMap k 1 = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun s ↦ ?_
  obtain ⟨z, rfl⟩ := TauCeti.cubeToSphere_surjective (k + 1) s
  rw [sphereDegreeMap_cubeToSphere, wrapLoop_apply, ContinuousMap.id_apply,
    wrapFun_eq_of_interval k Nat.one_pos Nat.one_pos (j := 0)
      (by simp [(z 0).2.1]) (by simp [(z 0).2.2])]
  congr 1; ext i
  by_cases hi : i = 0
  · subst hi; simp only [Function.update_self]
    rw [wrapStep_eq_of_mem (by simp [(z 0).2.1]) (by simp [(z 0).2.2])]; simp
  · simp [hi]

/-- Strict multiplicativity `sphereDegreeMap k e ∘ sphereDegreeMap k d = sphereDegreeMap k (e * d)`
(`\label{thm:sct-sdm-strict}`). -/
theorem sphereDegreeMap_comp (k e d : ℕ) :
    (sphereDegreeMap k e).comp (sphereDegreeMap k d) = sphereDegreeMap k (e * d) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exact ContinuousMap.ext fun s ↦ by simp
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ContinuousMap.ext fun s ↦ by simp
  have hed : 0 < e * d := Nat.mul_pos he hd
  refine ContinuousMap.ext fun s ↦ ?_
  obtain ⟨z, rfl⟩ := TauCeti.cubeToSphere_surjective (k + 1) s
  rw [ContinuousMap.comp_apply, sphereDegreeMap_cubeToSphere, sphereDegreeMap_cubeToSphere,
    wrapLoop_apply, wrapLoop_apply]
  let j := wrapIdx d (z 0)
  have hj_b := wrapIdx_bounds hd (z 0)
  rw [wrapFun_eq_of_interval k hd (wrapIdx_lt hd (z 0)) hj_b.1 hj_b.2,
    sphereDegreeMap_cubeToSphere, wrapLoop_apply]
  let w : I := wrapStep d j (z 0)
  have hw : (w : ℝ) = (d : ℝ) * (z 0 : ℝ) - (j : ℝ) := wrapStep_eq_of_mem hj_b.1 hj_b.2
  let m := wrapIdx e w
  have hm := wrapIdx_lt he w
  have hm_b := wrapIdx_bounds he w
  rw [wrapFun_eq_of_interval k he hm (j := m) (by simpa [w] using hm_b.1)
    (by simpa [w] using hm_b.2)]
  have hjm : e * j + m < e * d := by nlinarith [wrapIdx_lt hd (z 0)]
  have hlo_ed : ((e * j + m : ℕ) : ℝ) ≤ ((e * d : ℕ) : ℝ) * (z 0 : ℝ) := by
    push_cast; nlinarith [hm_b.1, hw]
  have hhi_ed : ((e * d : ℕ) : ℝ) * (z 0 : ℝ) ≤ ((e * j + m : ℕ) : ℝ) + 1 := by
    push_cast; nlinarith [hm_b.2, hw]
  rw [wrapFun_eq_of_interval k hed hjm hlo_ed hhi_ed]
  congr 1; ext i
  by_cases hi : i = 0
  · subst hi; simp only [Function.update_self]
    rw [wrapStep_eq_of_mem hm_b.1 hm_b.2, wrapStep_eq_of_mem hlo_ed hhi_ed, hw]; push_cast; ring
  · simp [hi]

/-! ### 2. Suspension Identification `Σ S^{k+1} ≃ₜ S^{k+2}` -/

private lemma mem_cubeBoundary_finSnoc_iff {k : ℕ} (z : I^(Fin (k + 1))) (t : I) :
    Fin.snoc (α := fun _ ↦ I) z t ∈ Cube.boundary (Fin (k + 2)) ↔
      t = 0 ∨ t = 1 ∨ z ∈ Cube.boundary (Fin (k + 1)) := by
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i hi
    · intro h; simp only [Fin.snoc_last] at h; exact h.elim Or.inl (Or.inr ∘ Or.inl)
    · intro h; simp only [Fin.snoc_castSucc] at h; exact Or.inr (Or.inr ⟨j, h⟩)
  · rintro (rfl | rfl | ⟨j, hj⟩)
    · exact ⟨Fin.last (k + 1), Or.inl (by simp)⟩
    · exact ⟨Fin.last (k + 1), Or.inr (by simp)⟩
    · exact ⟨j.castSucc, by simpa using hj⟩

private def sphereSuspCylRaw (k : ℕ) :
    C(I × I^(Fin (k + 1)), sphere (0 : EuclideanSpace ℝ (Fin (k + 3))) 1) :=
  ⟨fun p ↦ TauCeti.cubeToSphere (k + 2) (Fin.snoc (α := fun _ ↦ I) p.2 p.1),
    (TauCeti.cubeToSphere (k + 2)).continuous.comp
      (Continuous.finSnoc continuous_snd continuous_fst)⟩

private lemma sphereSuspCylRaw_factors (k : ℕ) :
    Function.FactorsThrough (sphereSuspCylRaw k)
      ((ContinuousMap.id I).prodMap (TauCeti.cubeToSphere (k + 1))) := by
  rintro ⟨t₁, z₁⟩ ⟨t₂, z₂⟩ hpq
  have ht : t₁ = t₂ := congrArg Prod.fst hpq
  have hz : TauCeti.cubeToSphere (k + 1) z₁ = TauCeti.cubeToSphere (k + 1) z₂ :=
    congrArg Prod.snd hpq
  subst ht
  rcases TauCeti.cubeToSphere_eq_cubeToSphere_iff.1 hz with rfl | ⟨hz₁, hz₂⟩
  · rfl
  · change TauCeti.cubeToSphere (k + 2) _ = TauCeti.cubeToSphere (k + 2) _
    rw [TauCeti.cubeToSphere_eq_sphereNorthPole_iff.2
        ((mem_cubeBoundary_finSnoc_iff z₁ t₁).2 (.inr (.inr hz₁))),
      TauCeti.cubeToSphere_eq_sphereNorthPole_iff.2
        ((mem_cubeBoundary_finSnoc_iff z₂ t₁).2 (.inr (.inr hz₂)))]

private def sphereSuspCyl (k : ℕ) :
    C(I × sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (k + 3))) 1) :=
  (TauCeti.isQuotientMap_prodMap_cubeToSphere (k + 1)).lift (sphereSuspCylRaw k)
    (sphereSuspCylRaw_factors k)

private lemma sphereSuspCyl_apply (k : ℕ) (t : I) (z : I^(Fin (k + 1))) :
    sphereSuspCyl k (t, TauCeti.cubeToSphere (k + 1) z) =
      TauCeti.cubeToSphere (k + 2) (Fin.snoc (α := fun _ ↦ I) z t) :=
  DFunLike.congr_fun
    ((TauCeti.isQuotientMap_prodMap_cubeToSphere (k + 1)).lift_comp (sphereSuspCylRaw k)
      (sphereSuspCylRaw_factors k)) (t, z)

private def sphereSuspToFun (k : ℕ) :
    C(TauCeti.ReducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)
        (TauCeti.sphereNorthPole (k + 1)),
      sphere (0 : EuclideanSpace ℝ (Fin (k + 3))) 1) :=
  TauCeti.ReducedSuspension.lift (sphereSuspCyl k) (TauCeti.sphereNorthPole (k + 2))
    (fun s ↦ by
      obtain ⟨z, rfl⟩ := TauCeti.cubeToSphere_surjective (k + 1) s
      rw [sphereSuspCyl_apply, TauCeti.cubeToSphere_eq_sphereNorthPole_iff,
        mem_cubeBoundary_finSnoc_iff]; exact Or.inl rfl)
    (fun s ↦ by
      obtain ⟨z, rfl⟩ := TauCeti.cubeToSphere_surjective (k + 1) s
      rw [sphereSuspCyl_apply, TauCeti.cubeToSphere_eq_sphereNorthPole_iff,
        mem_cubeBoundary_finSnoc_iff]; exact Or.inr (Or.inl rfl))
    (fun t ↦ by
      have h0 : TauCeti.cubeToSphere (k + 1) (0 : I^(Fin (k + 1))) =
          TauCeti.sphereNorthPole (k + 1) :=
        TauCeti.cubeToSphere_eq_sphereNorthPole_iff.2 TauCeti.zero_mem_cubeBoundary
      rw [← h0, sphereSuspCyl_apply, TauCeti.cubeToSphere_eq_sphereNorthPole_iff,
        mem_cubeBoundary_finSnoc_iff]; exact Or.inr (Or.inr TauCeti.zero_mem_cubeBoundary))

private lemma sphereSuspToFun_mk_cubeToSphere (k : ℕ) (t : I) (z : I^(Fin (k + 1))) :
    sphereSuspToFun k
        (TauCeti.ReducedSuspension.mk (TauCeti.sphereNorthPole (k + 1))
          (t, TauCeti.cubeToSphere (k + 1) z)) =
      TauCeti.cubeToSphere (k + 2) (Fin.snoc (α := fun _ ↦ I) z t) := by
  rw [sphereSuspToFun, TauCeti.ReducedSuspension.lift_mk, sphereSuspCyl_apply]

private lemma bijective_sphereSuspToFun (k : ℕ) : Function.Bijective (sphereSuspToFun k) := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    induction u with | hmk p =>
    induction v with | hmk q =>
    rcases p with ⟨t₁, s₁⟩; rcases q with ⟨t₂, s₂⟩
    obtain ⟨z₁, rfl⟩ := TauCeti.cubeToSphere_surjective (k + 1) s₁
    obtain ⟨z₂, rfl⟩ := TauCeti.cubeToSphere_surjective (k + 1) s₂
    rw [sphereSuspToFun_mk_cubeToSphere, sphereSuspToFun_mk_cubeToSphere,
      TauCeti.cubeToSphere_eq_cubeToSphere_iff] at huv
    rw [TauCeti.ReducedSuspension.mk_eq_mk_iff]
    rcases huv with hsnoc | ⟨h₁, h₂⟩
    · left; refine ⟨by simpa using congrFun hsnoc (Fin.last (k + 1)), ?_⟩
      congr 1; funext i; simpa using congrFun hsnoc i.castSucc
    · right; rw [mem_cubeBoundary_finSnoc_iff] at h₁ h₂
      exact ⟨h₁.imp id (fun h ↦ h.imp id TauCeti.cubeToSphere_eq_sphereNorthPole_iff.2),
        h₂.imp id (fun h ↦ h.imp id TauCeti.cubeToSphere_eq_sphereNorthPole_iff.2)⟩
  · intro y
    obtain ⟨w, rfl⟩ := TauCeti.cubeToSphere_surjective (k + 2) y
    refine ⟨TauCeti.ReducedSuspension.mk (TauCeti.sphereNorthPole (k + 1))
      (w (Fin.last (k + 1)), TauCeti.cubeToSphere (k + 1) (Fin.init w)), ?_⟩
    rw [sphereSuspToFun_mk_cubeToSphere, Fin.snoc_init_self]

/-- Canonical pointed homeomorphism `Σ S^{k+1} ≃ₜ S^{k+2}` placing the suspension coordinate at
`Fin.last (k + 1)` (`\label{def:sct-sdm-degree-map}`). -/
def sphereSuspHomeo (k : ℕ) :
    TauCeti.ReducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)
      (TauCeti.sphereNorthPole (k + 1)) ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin (k + 3))) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (sphereSuspToFun k) (bijective_sphereSuspToFun k))
    (sphereSuspToFun k).continuous

@[simp]
theorem sphereSuspHomeo_basepoint (k : ℕ) :
    sphereSuspHomeo k (TauCeti.ReducedSuspension.basepoint (TauCeti.sphereNorthPole (k + 1))) =
      TauCeti.sphereNorthPole (k + 2) := by
  change sphereSuspToFun k _ = _
  rw [sphereSuspToFun, TauCeti.ReducedSuspension.lift_basepoint]

@[simp]
theorem sphereSuspHomeo_mk_cubeToSphere (k : ℕ) (t : I) (z : I^(Fin (k + 1))) :
    sphereSuspHomeo k
        (TauCeti.ReducedSuspension.mk (TauCeti.sphereNorthPole (k + 1))
          (t, TauCeti.cubeToSphere (k + 1) z)) =
      TauCeti.cubeToSphere (k + 2) (Fin.snoc (α := fun _ ↦ I) z t) :=
  sphereSuspToFun_mk_cubeToSphere k t z

/-- Strict suspension compatibility of `sphereDegreeMap`: suspending `sphereDegreeMap k d`
coincides pointwise with `sphereDegreeMap (k + 1) d` under `sphereSuspHomeo k`
(`\label{thm:sct-sdm-strict}`). -/
theorem sphereDegreeMap_succ_comp_sphereSuspHomeo (k d : ℕ)
    (u : TauCeti.ReducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)
      (TauCeti.sphereNorthPole (k + 1))) :
    sphereDegreeMap (k + 1) d (sphereSuspHomeo k u) =
      sphereSuspHomeo k
        (TauCeti.ReducedSuspension.map (sphereDegreeMap k d)
          (sphereDegreeMap_northPole k d) u) := by
  induction u with | hmk p =>
  rcases p with ⟨t, s⟩
  obtain ⟨z, rfl⟩ := TauCeti.cubeToSphere_surjective (k + 1) s
  rw [sphereSuspHomeo_mk_cubeToSphere, sphereDegreeMap_cubeToSphere,
    TauCeti.ReducedSuspension.map_mk, sphereDegreeMap_cubeToSphere,
    wrapLoop_apply, wrapLoop_apply]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [wrapFun]
  · simp only [wrapFun, hd.ne', ↓reduceIte, sphereSuspHomeo_mk_cubeToSphere]
    congr 1; funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.last_pos.ne']
    · by_cases hj : j = 0
      · subst hj
        have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
        have hsnoc0 : Fin.snoc (α := fun _ ↦ I) z t 0 = z 0 := by rw [← h0, Fin.snoc_castSucc]
        simp [h0, hsnoc0]
      · have hj' : j.castSucc ≠ (0 : Fin (k + 2)) := fun h ↦ hj (Fin.castSucc_injective _ h)
        simp [hj, hj']

/-! ### 3. Homotopy-Group Action and Homological Degree of `sphereDegreeMap` -/

private def reparamSucc (d : ℕ) (hd : 0 < d) : C(I, I) := by
  classical
  exact
    ⟨fun t ↦
      if (t : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) then
        Set.projIcc 0 1 zero_le_one ((((d : ℝ) + 1) / (2 * (d : ℝ))) * (t : ℝ))
      else
        Set.projIcc 0 1 zero_le_one ((((d : ℝ) + 1) / 2) * (t : ℝ) - ((d : ℝ) - 1) / 2),
      Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const
        fun t ht ↦ by
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
          have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
          congr 1; rw [ht]; field_simp [hd0, hd1]; ring⟩

private lemma reparamSucc_of_le (d : ℕ) (hd : 0 < d) {t : I}
    (ht : (t : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1)) :
    (reparamSucc d hd t : ℝ) = (((d : ℝ) + 1) / (2 * (d : ℝ))) * (t : ℝ) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hlo : 0 ≤ (((d : ℝ) + 1) / (2 * (d : ℝ))) * (t : ℝ) := mul_nonneg (by positivity) t.2.1
  have hhi : (((d : ℝ) + 1) / (2 * (d : ℝ))) * (t : ℝ) ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ((d : ℝ) + 1) / (2 * (d : ℝ)))
    have hsimp : (((d : ℝ) + 1) / (2 * (d : ℝ))) * ((d : ℝ) / ((d : ℝ) + 1)) = 1 / 2 := by
      field_simp [hd0.ne', (by positivity : (d : ℝ) + 1 ≠ 0)]
    linarith
  change (if (t : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) then _ else _ : I).1 = _
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h), Set.coe_projIcc, min_eq_right (by linarith),
    max_eq_right hlo]

private lemma reparamSucc_of_gt (d : ℕ) (hd : 0 < d) {t : I}
    (ht : (d : ℝ) / ((d : ℝ) + 1) < (t : ℝ)) :
    (reparamSucc d hd t : ℝ) = (((d : ℝ) + 1) / 2) * (t : ℝ) - ((d : ℝ) - 1) / 2 := by
  have h1 : 1 / 2 < (((d : ℝ) + 1) / 2) * (t : ℝ) - ((d : ℝ) - 1) / 2 := by
    have hmul := mul_lt_mul_of_pos_left ht (by positivity : (0 : ℝ) < ((d : ℝ) + 1) / 2)
    have hsimp : (((d : ℝ) + 1) / 2) * ((d : ℝ) / ((d : ℝ) + 1)) = (d : ℝ) / 2 := by
      field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)]
    linarith
  have h2 : (((d : ℝ) + 1) / 2) * (t : ℝ) - ((d : ℝ) - 1) / 2 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left t.2.2 (by positivity : (0 : ℝ) ≤ ((d : ℝ) + 1) / 2)
    linarith
  change (if (t : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) then _ else _ : I).1 = _
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 ht)), Set.coe_projIcc, min_eq_right h2,
    max_eq_right (by linarith)]

private lemma reparamSucc_zero (d : ℕ) (hd : 0 < d) : reparamSucc d hd 0 = 0 := by
  ext
  rw [reparamSucc_of_le d hd (by rw [Set.Icc.coe_zero]; positivity), Set.Icc.coe_zero, mul_zero]

private lemma reparamSucc_one (d : ℕ) (hd : 0 < d) : reparamSucc d hd 1 = 1 := by
  ext
  rw [reparamSucc_of_gt d hd (by rw [Set.Icc.coe_one, div_lt_one (by positivity)]; linarith),
    Set.Icc.coe_one, mul_one]; ring

/-- `wrapLoop k (d + 1)` is homotopic rel `∂I^{k+1}` to `transAt 0 (wrapLoop k d) (sphereGenLoop)`
(`\label{thm:sct-sdm-action}`). -/
theorem homotopic_wrapLoop_succ (k d : ℕ) :
    GenLoop.Homotopic (wrapLoop k (d + 1))
      (GenLoop.transAt (0 : Fin (k + 1)) (wrapLoop k d) (TauCeti.sphereGenLoop (k + 1))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h1 : wrapLoop k 1 = TauCeti.sphereGenLoop (k + 1) := by
      refine Subtype.ext (ContinuousMap.ext fun z ↦ ?_)
      have h := sphereDegreeMap_cubeToSphere k 1 z
      rw [sphereDegreeMap_one, ContinuousMap.id_apply] at h
      exact h.symm.trans (TauCeti.sphereGenLoop_apply z).symm
    have h0 : wrapLoop k 0 = GenLoop.const :=
      Subtype.ext (ContinuousMap.ext fun z ↦ by simp [wrapLoop_apply, wrapFun, GenLoop.const_apply])
    rw [h1, h0]
    have hq : sphereGenClass k =
        ⟦GenLoop.transAt (0 : Fin (k + 1)) GenLoop.const (TauCeti.sphereGenLoop (k + 1))⟧ := by
      rw [← HomotopyGroup.mul_spec, ← HomotopyGroup.one_def]
      exact (mul_one (sphereGenClass k)).symm
    exact Quotient.exact hq
  · let φ := reparamSucc d hd
    have hpoint (z : I^(Fin (k + 1))) :
        GenLoop.transAt (0 : Fin (k + 1)) (wrapLoop k d) (TauCeti.sphereGenLoop (k + 1))
          (Function.update z 0 (φ (z 0))) = wrapLoop k (d + 1) z := by
      have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      by_cases hle : (z 0 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1)
      · have hφ := reparamSucc_of_le d hd hle
        have hφ_half : (φ (z 0) : ℝ) ≤ 1 / 2 := by
          change (reparamSucc d hd (z 0) : ℝ) ≤ 1 / 2; rw [hφ]
          have hmul := mul_le_mul_of_nonneg_left hle
            (by positivity : 0 ≤ ((d : ℝ) + 1) / (2 * (d : ℝ)))
          have hsimp : (((d : ℝ) + 1) / (2 * (d : ℝ))) * ((d : ℝ) / ((d : ℝ) + 1)) = 1 / 2 := by
            field_simp [hd0.ne', hd1.ne']
          linarith
        let a : I := ⟨2 * (φ (z 0) : ℝ), mul_nonneg (by norm_num) (φ (z 0)).2.1, by linarith⟩
        rw [GenLoop.transAt_apply_of_le (0 : Fin (k + 1)) (wrapLoop k d)
            (TauCeti.sphereGenLoop (k + 1)) (t := Function.update z 0 (φ (z 0)))
            (by simpa using hφ_half) (a := a) (by simp [a]),
          Function.update_idem, wrapLoop_apply, wrapLoop_apply]
        have ha_eq : (d : ℝ) * (a : ℝ) = ((d + 1 : ℕ) : ℝ) * (z 0 : ℝ) := by
          change (d : ℝ) * (2 * (reparamSucc d hd (z 0) : ℝ)) = _
          rw [hφ]; push_cast; field_simp [hd0.ne']
        let j := wrapIdx d a
        have ha_b := wrapIdx_bounds hd a
        rw [wrapFun_eq_of_interval k hd (wrapIdx_lt hd a) (by simpa using ha_b.1)
            (by simpa using ha_b.2),
          wrapFun_eq_of_interval k (Nat.succ_pos d) (by have := wrapIdx_lt hd a; omega : j < d + 1)
            (ha_eq ▸ ha_b.1) (ha_eq ▸ ha_b.2)]
        congr 1; funext i
        by_cases hi : i = 0
        · subst hi; simp only [Function.update_self]; ext
          rw [wrapStep_eq_of_mem ha_b.1 ha_b.2,
            wrapStep_eq_of_mem (ha_eq ▸ ha_b.1) (ha_eq ▸ ha_b.2), ha_eq]
        · simp [hi]
      · have hgt : (d : ℝ) / ((d : ℝ) + 1) < (z 0 : ℝ) := not_le.1 hle
        have hφ := reparamSucc_of_gt d hd hgt
        have hφ_gt : 1 / 2 < (φ (z 0) : ℝ) := by
          change 1 / 2 < (reparamSucc d hd (z 0) : ℝ); rw [hφ]
          have hmul := mul_lt_mul_of_pos_left hgt (by positivity : (0 : ℝ) < ((d : ℝ) + 1) / 2)
          have hsimp : (((d : ℝ) + 1) / 2) * ((d : ℝ) / ((d : ℝ) + 1)) = (d : ℝ) / 2 := by
            field_simp [hd1.ne']
          linarith
        let a : I := ⟨2 * (φ (z 0) : ℝ) - 1, by linarith, by linarith [(φ (z 0)).2.2]⟩
        rw [GenLoop.transAt_apply_of_lt (0 : Fin (k + 1)) (wrapLoop k d)
            (TauCeti.sphereGenLoop (k + 1)) (t := Function.update z 0 (φ (z 0)))
            (by simpa using hφ_gt) (a := a) (by simp [a]),
          Function.update_idem, wrapLoop_apply]
        have hlo : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (z 0 : ℝ) := by
          have hmul := mul_lt_mul_of_pos_left hgt hd1
          have hsimp : ((d : ℝ) + 1) * ((d : ℝ) / ((d : ℝ) + 1)) = (d : ℝ) :=
            mul_div_cancel₀ _ hd1.ne'
          push_cast; linarith
        have hhi : ((d + 1 : ℕ) : ℝ) * (z 0 : ℝ) ≤ (d : ℝ) + 1 := by
          push_cast
          simpa using mul_le_mul_of_nonneg_left (z 0).2.2 (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
        rw [TauCeti.sphereGenLoop_apply,
          wrapFun_eq_of_interval k (Nat.succ_pos d) (Nat.lt_succ_self d) hlo hhi]
        congr 1; funext i
        by_cases hi : i = 0
        · subst hi; simp only [Function.update_self]; ext
          rw [wrapStep_eq_of_mem hlo hhi]
          change 2 * (reparamSucc d hd (z 0) : ℝ) - 1 = _; rw [hφ]; push_cast; ring
        · simp [hi]
    refine ⟨{
      toFun p := (GenLoop.transAt (0 : Fin (k + 1)) (wrapLoop k d)
        (TauCeti.sphereGenLoop (k + 1))).1
        (Function.update p.2 0 (Set.Icc.convexComb (φ (p.2 0)) (p.2 0) p.1))
      continuous_toFun := by
        refine (GenLoop.transAt (0 : Fin (k + 1)) (wrapLoop k d)
          (TauCeti.sphereGenLoop (k + 1))).1.continuous.comp (continuous_pi fun i ↦ ?_)
        by_cases hi : i = 0
        · subst hi; simp only [Function.update_self]; fun_prop
        · simp only [Function.update_of_ne hi]; exact (continuous_apply i).comp continuous_snd
      map_zero_left z := by simp only [Set.Icc.convexComb_zero]; exact hpoint z
      map_one_left z := by simp only [Set.Icc.convexComb_one, Function.update_eq_self]
      prop' s z hz := by
        change (GenLoop.transAt (0 : Fin (k + 1)) (wrapLoop k d)
          (TauCeti.sphereGenLoop (k + 1))) _ = wrapLoop k (d + 1) z
        rw [GenLoop.boundary (wrapLoop k (d + 1)) z hz]
        refine GenLoop.boundary _ _ ?_
        obtain ⟨i, hi⟩ := hz
        by_cases hi0 : i = 0
        · subst hi0; refine ⟨0, ?_⟩
          rcases hi with h0 | h1
          · left; simp [h0, φ, reparamSucc_zero d hd, Set.Icc.convexComb_eq]
          · right; simp [h1, φ, reparamSucc_one d hd, Set.Icc.convexComb_eq]
        · exact ⟨i, by simpa [hi0] using hi⟩ }⟩

/-- The homotopy class of `wrapLoop k d` in `π_{k+1}(S^{k+1}, sphereNorthPole (k+1))` is the `d`-th
power of the tautological generator `sphereGenClass k` (`\label{thm:sct-sdm-action}`). -/
theorem mk_wrapLoop_eq_pow (k d : ℕ) :
    (⟦wrapLoop k d⟧ :
      HomotopyGroup (Fin (k + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)
        (TauCeti.sphereNorthPole (k + 1))) = sphereGenClass k ^ d := by
  induction d with
  | zero =>
    rw [pow_zero, HomotopyGroup.one_def]
    rfl
  | succ d ih =>
    have hq : (⟦wrapLoop k (d + 1)⟧ :
        HomotopyGroup (Fin (k + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)
          (TauCeti.sphereNorthPole (k + 1))) =
        ⟦GenLoop.transAt (0 : Fin (k + 1)) (wrapLoop k d) (TauCeti.sphereGenLoop (k + 1))⟧ :=
      Quotient.sound (homotopic_wrapLoop_succ k d)
    rw [hq, ← HomotopyGroup.mul_spec, ih, pow_succ']
    rfl

/-- Precomposition with `sphereDegreeMap k d` acts on `π_{k+1}(X, x₀)` by `a ↦ a ^ d`
(`\label{thm:sct-sdm-action}`). -/
theorem homotopyGroup_mapLeft_sphereDegreeMap {X : Type*} [TopologicalSpace X] {x₀ : X}
    (k d : ℕ) (a : HomotopyGroup (Fin (k + 1)) X x₀) :
    (HomotopyGroup.sphereEquiv (k + 1) X x₀).symm
        (TauCeti.PointedHomotopySet.mapLeft (sphereDegreeMap k d)
          (sphereDegreeMap_northPole k d) (HomotopyGroup.sphereEquiv (k + 1) X x₀ a)) =
      a ^ d := by
  induction a using Quotient.inductionOn with | h p =>
  let a0 : HomotopyGroup (Fin (k + 1)) X x₀ := ⟦p⟧
  let q : HomotopyGroup (Fin (k + 1)) X x₀ :=
    ⟦GenLoop.map (GenLoop.toSphere p) (GenLoop.toSphere_sphereNorthPole p) (wrapLoop k d)⟧
  have h1 : TauCeti.PointedHomotopySet.mapLeft (sphereDegreeMap k d)
      (sphereDegreeMap_northPole k d) (HomotopyGroup.sphereEquiv (k + 1) X x₀ a0) =
      HomotopyGroup.sphereEquiv (k + 1) X x₀ q := by
    rw [HomotopyGroup.sphereEquiv_mk, HomotopyGroup.sphereEquiv_mk,
      ← TauCeti.PointedHomotopySet.mk_def, ← TauCeti.PointedHomotopySet.mk_def,
      TauCeti.PointedHomotopySet.mapLeft_mk]
    congr 1; refine Subtype.ext (ContinuousMap.ext fun s ↦ ?_)
    obtain ⟨z, rfl⟩ := TauCeti.cubeToSphere_surjective (k + 1) s
    simp [GenLoop.toSphere_cubeToSphere]
  change (HomotopyGroup.sphereEquiv (k + 1) X x₀).symm
      (TauCeti.PointedHomotopySet.mapLeft _ _ (HomotopyGroup.sphereEquiv (k + 1) X x₀ a0)) = a0 ^ d
  rw [h1, Equiv.symm_apply_apply]
  have hq : q = HomotopyGroup.map (GenLoop.toSphere p) (GenLoop.toSphere_sphereNorthPole p)
      (⟦wrapLoop k d⟧ : HomotopyGroup (Fin (k + 1)) _ _) :=
    (HomotopyGroup.map_mk _ _ _).symm
  have hgen : HomotopyGroup.map (GenLoop.toSphere p) (GenLoop.toSphere_sphereNorthPole p)
      (sphereGenClass k) = a0 := by
    change HomotopyGroup.map _ _ ⟦TauCeti.sphereGenLoop (k + 1)⟧ = a0
    rw [HomotopyGroup.map_mk, GenLoop.map_toSphere_sphereGenLoop]
  have hpow : ∀ n : ℕ, HomotopyGroup.map (GenLoop.toSphere p) (GenLoop.toSphere_sphereNorthPole p)
      (sphereGenClass k ^ n) = a0 ^ n := by
    intro n; induction n with
    | zero => rw [pow_zero, pow_zero]; exact HomotopyGroup.map_one _ _
    | succ n ih => rw [pow_succ, pow_succ, HomotopyGroup.map_mul, ih, hgen]
  rw [hq, mk_wrapLoop_eq_pow, hpow]

/-- On singular homology, `sphereDegreeMap k d` acts by multiplication by `(d : ℤ)`
(`\label{thm:sct-sdm-action}`). -/
theorem singularHomology_map_sphereDegreeMap {C : Type*} [Category C] [HasCoproducts.{0} C]
    [Abelian C] (R : C) (k d : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C (k + 1)).obj R).map
        (TopCat.ofHom (sphereDegreeMap k d)) =
      (d : ℤ) • 𝟙 _ := by
  have : IsIso (GenLoop.hurewicz R (TauCeti.sphereGenLoop (k + 1))) :=
    TauCeti.isIso_hurewicz_sphereGenLoop k R
  rw [← cancel_epi (GenLoop.hurewicz R (TauCeti.sphereGenLoop (k + 1)))]
  change GenLoop.hurewicz R (TauCeti.sphereGenLoop (k + 1)) ≫
      ((AlgebraicTopology.singularHomologyFunctor C (k + 1)).obj R).map
        (TopCat.ofHom (GenLoop.toSphere (wrapLoop k d))) = _
  rw [← GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp, ← HomotopyGroup.hurewicz_mk,
    mk_wrapLoop_eq_pow, HomotopyGroup.hurewicz_pow, Preadditive.comp_zsmul, Category.comp_id,
    natCast_zsmul, sphereGenClass, HomotopyGroup.hurewicz_mk]

/-- On reduced singular homology, `sphereDegreeMap k d` acts by multiplication by `(d : ℤ)`
(`\label{thm:sct-sdm-action}`). -/
theorem reducedSingularHomology_map_sphereDegreeMap {C : Type*} [Category C] [HasCoproducts.{0} C]
    [Abelian C] (R : C) (k d : ℕ) :
    (TauCeti.reducedSingularHomologyFunctor R (k + 1)).map (TopCat.ofHom (sphereDegreeMap k d)) =
      (d : ℤ) • 𝟙 _ := by
  have hnat := (TauCeti.reducedSingularHomologyι R (k + 1)).naturality
    (TopCat.ofHom (sphereDegreeMap k d))
  have : IsIso ((TauCeti.reducedSingularHomologyι R (k + 1)).app
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1))) := by
    rw [TauCeti.reducedSingularHomologyι_succ_app]; infer_instance
  rw [← cancel_mono ((TauCeti.reducedSingularHomologyι R (k + 1)).app _), hnat,
    singularHomology_map_sphereDegreeMap, Preadditive.zsmul_comp, Category.id_comp,
    Preadditive.comp_zsmul, Category.comp_id]

/-- Degree formula for `sphereDegreeMap k d` in the form expected by
`TauCeti.exists_cellularDifferential_sphereMappingCone_eq_smul`
(`\label{thm:sct-sdm-action}`). -/
theorem reducedSingularHomologyTopCatSphereIso_inv_comp_sphereDegreeMap
    (R : Type) [Ring R] (k d : ℕ) :
    (TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) (k + 1)).inv ≫
        (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) (k + 1)).map
          (TopCat.ofHom ((sphereDegreeMap k d).comp ⟨ULift.down, continuous_uliftDown⟩)) =
      (d : ℤ) • (TauCeti.reducedSingularHomologySphereIso (ModuleCat.of R R)
        (EuclideanSpace.basisFun (Fin (k + 2)) ℝ)).inv := by
  let L : EuclideanSpace ℝ (Fin (k + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ULift.{0} (Fin (k + 2))) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift.symm
  let g₁ : TopCat.sphere.{0} (k + 1) ⟶
      TopCat.of (sphere (0 : EuclideanSpace ℝ (ULift.{0} (Fin (k + 2)))) 1) :=
    TopCat.ofHom (TauCeti.diskBoundaryHomeomorph (k + 2)).toHomotopyEquiv.toFun
  let g₂ : TopCat.of (sphere (0 : EuclideanSpace ℝ (ULift.{0} (Fin (k + 2)))) 1) ⟶
      TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :=
    TopCat.ofHom ⟨L.symm.toLinearIsometry.unitSphereMap,
      L.symm.toLinearIsometry.continuous_unitSphereMap⟩
  have hfac : (TopCat.ofHom ((sphereDegreeMap k d).comp ⟨ULift.down, continuous_uliftDown⟩) :
      TopCat.sphere.{0} (k + 1) ⟶ TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)) =
      g₁ ≫ g₂ ≫ TopCat.ofHom (sphereDegreeMap k d) := by
    refine TopCat.ext fun x ↦ ?_
    change sphereDegreeMap k d x.down =
      sphereDegreeMap k d (L.symm.toLinearIsometry.unitSphereMap
        (TauCeti.diskBoundaryHomeomorph (k + 2) (x : TopCat.diskBoundary.{0} (k + 2))))
    congr 1; apply Subtype.ext
    rw [LinearIsometry.coe_unitSphereMap_apply]
    erw [TauCeti.coe_diskBoundaryHomeomorph_apply]
    exact (L.symm_apply_apply x.down).symm
  have hnat := TauCeti.reducedSingularHomologySphereIso_hom_naturality (ModuleCat.of R R)
    ((EuclideanSpace.basisFun (ULift.{0} (Fin (k + 2))) ℝ).reindex Equiv.ulift)
    (EuclideanSpace.basisFun (Fin (k + 2)) ℝ) L.symm.toLinearIsometry fun i ↦ by
      ext j; simp [L, EuclideanSpace.basisFun_apply]
  rw [hfac, Functor.map_comp, Functor.map_comp, reducedSingularHomology_map_sphereDegreeMap,
    Preadditive.comp_zsmul, Category.comp_id, Preadditive.comp_zsmul, Preadditive.comp_zsmul]
  congr 1
  rw [← cancel_mono (TauCeti.reducedSingularHomologySphereIso (ModuleCat.of R R)
      (EuclideanSpace.basisFun (Fin (k + 2)) ℝ)).hom,
    Iso.inv_hom_id, Category.assoc, Category.assoc]
  change (TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) (k + 1)).inv ≫
      (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) (k + 1)).map g₁ ≫
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) (k + 1)).map g₂ ≫
        (TauCeti.reducedSingularHomologySphereIso (ModuleCat.of R R)
          (EuclideanSpace.basisFun (Fin (k + 2)) ℝ)).hom) = _
  rw [hnat]
  dsimp only [g₁]
  erw [← TauCeti.reducedSingularHomologyTopCatSphereIso_hom, Iso.inv_hom_id]

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereDegreeMap
