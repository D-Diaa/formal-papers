/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.CofiberSequence.Defs
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereDegreeMap
public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Coordinates

/-!
# Topological Moore Spaces and Pointed Mapping-Cone Equivalences

This module constructs topological Moore spaces `mooreSpace n d : TopCat.{0}` (`n ≥ 2`, `d ≥ 1`)
as explicit mapping cones `S^{n-1} ∪_d D^n` over `sphereDegreeMap (n - 2) d`, computes their
cellular differential via `TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Basic`, establishes
an explicit pointed homotopy equivalence with `TauCeti.ReducedMappingCone`, and proves the strict
pointed suspension homeomorphism `Σ C_*(sphereDegreeMap k d) ≃ₜ C_*(sphereDegreeMap (k + 1) d)`.

## Main definitions

- `mooreSpace`, `mooreBasepoint`: the Moore space `S^{n-1} ∪_d D^n : TopCat.{0}` built on
  `TauCeti.sphereMappingCone`, with canonical basepoint `(sphereNorthPole (n - 1), 0)`.
- `mooreEquivReducedMappingCone`: explicit pointed homotopy equivalence
  `(mooreSpace n d, p₀) ≃_* (ReducedMappingCone (sphereDegreeMap (n - 2) d) _, *)`.
- `reducedSuspensionMooreConeHomeo`: strict pointed homeomorphism
  `Σ C_*(sphereDegreeMap k d) ≃ₜ C_*(sphereDegreeMap (k + 1) d)`.

## Main results

- `instCompactSpaceMooreSpace`, `instT2SpaceMooreSpace`: `mooreSpace n d` is compact Hausdorff.
- `exists_cellularDifferential_mooreSpace_eq_smul`: the cellular differential of `mooreSpace n d`
  is multiplication by `d` up to the fixed sphere orientation unit.
- `reducedSuspensionMooreConeHomeo_basepoint`, `reducedSuspensionMooreConeHomeo_mk_mkBase`,
  `reducedSuspensionMooreConeHomeo_mk_mkCyl`: evaluation formulas for the suspension homeomorphism.

## References

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Ch. 0, §2.2, §4.2.
- J. A. Neisendorfer, *Algebraic Methods in Unstable Homotopy Theory*, New Mathematical
  Monographs **12**, Cambridge University Press, 2010, Ch. 1–2.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Metric Set Topology Topology.Homotopy
  Topology.RelCWComplex
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereDegreeMap
open scoped unitInterval Topology.Homotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSpace

/-! ### 1. Topological Moore Spaces `S^{n-1} ∪_d D^n` and Cellular Differential -/

/-- The Moore space `P^n(d) = S^{n-1} ∪_d D^n` (`n ≥ 2`, `d ≥ 1`) realized as a concrete
`TopCat.{0}` object via `TauCeti.sphereMappingCone (sphereDegreeMap (n - 2) d)`
(`\label{def:sct-ms-moore-space}`). -/
def mooreSpace (n d : ℕ) : TopCat.{0} :=
  TopCat.of (TauCeti.sphereMappingCone (sphereDegreeMap (n - 2) d))

/-- Canonical basepoint `(sphereNorthPole (n - 1), 0)` of `mooreSpace n d`
(`\label{def:sct-ms-moore-space}`). -/
def mooreBasepoint (n d : ℕ) : mooreSpace n d :=
  ⟨((TauCeti.sphereNorthPole (n - 2 + 1) : EuclideanSpace ℝ (Fin (n - 2 + 2))), 0),
    (TauCeti.mem_sphereMappingCone _).2 (Or.inl ⟨_, (TauCeti.sphereNorthPole _).2, rfl⟩)⟩

/-- `mooreSpace n d` is compact (`\label{def:sct-ms-moore-space}`). -/
instance instCompactSpaceMooreSpace (n d : ℕ) : CompactSpace (mooreSpace n d) := by
  change CompactSpace (TauCeti.sphereMappingCone (sphereDegreeMap (n - 2) d))
  refine isCompact_iff_compactSpace.1 ?_
  have hset : TauCeti.sphereMappingCone (sphereDegreeMap (n - 2) d) =
      (fun a ↦ (a, (0 : EuclideanSpace ℝ (Fin (n - 2 + 2))))) ''
        sphere (0 : EuclideanSpace ℝ (Fin (n - 2 + 2))) 1 ∪
      TauCeti.sphereMappingConeDiskMap (sphereDegreeMap (n - 2) d) ''
        closedBall (0 : EuclideanSpace ℝ (Fin (n - 2 + 2))) 1 := by
    ext p; simp [TauCeti.mem_sphereMappingCone]
  rw [hset]
  exact ((isCompact_sphere _ 1).image (continuous_id.prodMk continuous_const)).union
    ((isCompact_closedBall _ 1).image (TauCeti.continuous_sphereMappingConeDiskMap _))

/-- `mooreSpace n d` is Hausdorff (`\label{def:sct-ms-moore-space}`). -/
instance instT2SpaceMooreSpace (n d : ℕ) : T2Space (mooreSpace n d) :=
  inferInstanceAs (T2Space (TauCeti.sphereMappingCone (sphereDegreeMap (n - 2) d)))

/-- Canonical identification of `mooreSpace n d` with the underlying ambient mapping cone
`TauCeti.sphereMappingCone (sphereDegreeMap (n - 2) d)` (`\label{def:sct-ms-moore-space}`). -/
def mooreSpaceHomeoSphereMappingCone (n d : ℕ) :
    mooreSpace n d ≃ₜ TauCeti.sphereMappingCone (sphereDegreeMap (n - 2) d) :=
  Homeomorph.refl _

@[simp]
theorem mooreSpaceHomeoSphereMappingCone_basepoint (n d : ℕ) :
    (mooreSpaceHomeoSphereMappingCone n d (mooreBasepoint n d)).1 =
      ((TauCeti.sphereNorthPole (n - 2 + 1) : EuclideanSpace ℝ (Fin (n - 2 + 2))), 0) := by
  rfl

/-- The cellular differential of `mooreSpace n d` (`n ≥ 2`) sends the top `n`-cell to `d` times the
orientation unit times the `(n - 1)`-cell of `S^{n-1}`
(`\label{thm:sct-ms-cellular-diff}`). -/
theorem exists_cellularDifferential_mooreSpace_eq_smul (R : Type) [Ring R] (n : ℕ) :
    let k := n - 2
    let h : Fintype.card (Fin (k + 2)) = k + 1 + 1 := Fintype.card_fin (k + 2)
    ∀ (i : let _ := TauCeti.sphereCWComplex h
        cell (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) (k + 1)),
    ∃ u : Rˣ, ∀ d : ℕ,
      let _ := TauCeti.sphereMappingConeCWComplex h (sphereDegreeMap k d)
      TauCeti.cellularDifferential (TauCeti.sphereMappingCone (sphereDegreeMap k d))
          (ModuleCat.of R R) (k + 1)
          (TauCeti.cellularChainBasis _ R (k + 2)
            (TauCeti.sphereMappingConeTopCell h (sphereDegreeMap k d))) =
        ((d : R) * u) • TauCeti.cellularChainBasis _ R (k + 1)
          (TauCeti.sphereMappingConeSphereCell h (sphereDegreeMap k d) i) := by
  intro k h i
  obtain ⟨u, hu⟩ := TauCeti.exists_cellularDifferential_sphereMappingCone_eq_smul h R
    (EuclideanSpace.basisFun (Fin (k + 2)) ℝ) i
  refine ⟨u, fun d ↦ ?_⟩
  simpa using hu (sphereDegreeMap k d) (d : ℤ)
    (reducedSingularHomologyTopCatSphereIso_inv_comp_sphereDegreeMap R k d)

/-! ### 2. Explicit Pointed Homotopy Equivalence `mooreSpace n d ≃_* ReducedMappingCone` -/

section DiskRadialCollapse

variable (k : ℕ)

private def northVec : EuclideanSpace ℝ (Fin (k + 2)) :=
  (TauCeti.sphereNorthPole (k + 1) : EuclideanSpace ℝ (Fin (k + 2)))

private def horizPart (x : EuclideanSpace ℝ (Fin (k + 2))) : EuclideanSpace ℝ (Fin (k + 2)) :=
  x - (x (Fin.last (k + 1))) • northVec k

private lemma norm_sq_decomp (x : EuclideanSpace ℝ (Fin (k + 2))) :
    ‖horizPart k x‖ ^ 2 + (x (Fin.last (k + 1))) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_castSucc (n := k + 1), Fin.sum_univ_castSucc (n := k + 1)]
  have hlast : horizPart k x (Fin.last (k + 1)) = 0 := by simp [horizPart, northVec]
  have hcast (i : Fin (k + 1)) : horizPart k x i.castSucc = x i.castSucc := by
    simp [horizPart, northVec, Fin.castSucc_ne_last]
  simp [hlast, hcast]

private def vertCeil (x : EuclideanSpace ℝ (Fin (k + 2))) : ℝ :=
  √(1 - ‖horizPart k x‖ ^ 2)

private def diskCollapseAux (x : EuclideanSpace ℝ (Fin (k + 2))) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  horizPart k x + (min (vertCeil k x) (2 * x (Fin.last (k + 1)) + vertCeil k x)) • northVec k

private lemma continuous_diskCollapseAux : Continuous (diskCollapseAux k) := by
  unfold diskCollapseAux vertCeil horizPart; fun_prop

private lemma norm_diskCollapseAux_le_one {x : EuclideanSpace ℝ (Fin (k + 2))} (hx : ‖x‖ ≤ 1) :
    ‖diskCollapseAux k x‖ ≤ 1 := by
  have hdecomp := norm_sq_decomp k x
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hy2 : ‖horizPart k x‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x (Fin.last (k + 1)))]
  have hLsq : (vertCeil k x) ^ 2 = 1 - ‖horizPart k x‖ ^ 2 := Real.sq_sqrt (by linarith)
  have hLnn : 0 ≤ vertCeil k x := Real.sqrt_nonneg _
  have hh_ge : -(vertCeil k x) ≤ x (Fin.last (k + 1)) := by
    nlinarith [sq_abs (x (Fin.last (k + 1))), abs_le_of_sq_le_sq' (by nlinarith) hLnn]
  set v := min (vertCeil k x) (2 * x (Fin.last (k + 1)) + vertCeil k x)
  have hv_sq : v ^ 2 ≤ (vertCeil k x) ^ 2 := by
    have := min_le_left (vertCeil k x) (2 * x (Fin.last (k + 1)) + vertCeil k x)
    have : -(vertCeil k x) ≤ v := le_min (by linarith) (by linarith)
    nlinarith
  have hnorm_sq : ‖diskCollapseAux k x‖ ^ 2 = ‖horizPart k x‖ ^ 2 + v ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_castSucc (n := k + 1), Fin.sum_univ_castSucc (n := k + 1)]
    have hlast : horizPart k x (Fin.last (k + 1)) = 0 := by simp [horizPart, northVec]
    have hlast' : diskCollapseAux k x (Fin.last (k + 1)) = v := by
      simp [diskCollapseAux, v, hlast, northVec]
    have hcast (i : Fin (k + 1)) : diskCollapseAux k x i.castSucc = horizPart k x i.castSucc := by
      simp [diskCollapseAux, northVec, Fin.castSucc_ne_last]
    simp [hlast, hlast', hcast]
  nlinarith [norm_nonneg (diskCollapseAux k x)]

private lemma diskCollapseAux_of_norm_eq_one {x : EuclideanSpace ℝ (Fin (k + 2))} (hx : ‖x‖ = 1) :
    diskCollapseAux k x = x := by
  have hdecomp := norm_sq_decomp k x
  have hLsq : (vertCeil k x) ^ 2 = 1 - ‖horizPart k x‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (x (Fin.last (k + 1)))])
  have hLnn : 0 ≤ vertCeil k x := Real.sqrt_nonneg _
  have hh_sq : (x (Fin.last (k + 1))) ^ 2 = (vertCeil k x) ^ 2 := by
    rw [hx, one_pow] at hdecomp; linarith
  have hmin : min (vertCeil k x) (2 * x (Fin.last (k + 1)) + vertCeil k x) =
      x (Fin.last (k + 1)) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hh_sq with hpos | hneg
    · rw [hpos]; exact min_eq_left (by linarith)
    · rw [hneg, min_eq_right (by linarith)]; ring
  simp only [diskCollapseAux, hmin, horizPart, sub_add_cancel]

private lemma diskCollapseAux_radial (u : I) :
    diskCollapseAux k ((u : ℝ) • northVec k) = northVec k := by
  have hlast : ((u : ℝ) • northVec k) (Fin.last (k + 1)) = (u : ℝ) := by simp [northVec]
  have hhoriz : horizPart k ((u : ℝ) • northVec k) = 0 := by simp [horizPart, hlast]
  have hL : vertCeil k ((u : ℝ) • northVec k) = 1 := by simp [vertCeil, hhoriz]
  simp only [diskCollapseAux, hhoriz, zero_add, hlast, hL]
  rw [min_eq_left (by linarith [u.2.1]), one_smul]

private def polarMap :
    C(I × sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) where
  toFun p := ⟨(p.1 : ℝ) • (p.2 : EuclideanSpace ℝ (Fin (k + 2))), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.1.2.1,
      norm_eq_of_mem_sphere p.2, mul_one]; exact p.1.2.2⟩
  continuous_toFun := by fun_prop

private lemma polarMap_surjective : Function.Surjective (polarMap k) := by
  intro ⟨x, hx⟩
  rw [mem_closedBall_zero_iff] at hx
  by_cases hx0 : x = 0
  · exact ⟨(0, TauCeti.sphereNorthPole (k + 1)), Subtype.ext (by simp [polarMap, hx0])⟩
  · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    refine ⟨(⟨‖x‖, hpos.le, hx⟩, ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']⟩),
      Subtype.ext (by simp [polarMap, smul_smul, mul_inv_cancel₀ hpos.ne'])⟩

private lemma isQuotientMap_polarMap : IsQuotientMap (polarMap k) :=
  (polarMap k).continuous.isClosedMap.isQuotientMap (polarMap k).continuous (polarMap_surjective k)

private def diskCollapseHomotopy :
    C(I × closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :=
  ⟨fun p ↦ ⟨(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • diskCollapseAux k p.2.1,
      mem_closedBall_zero_iff.2 <| by
        have h1 := mem_closedBall_zero_iff.1 p.2.2
        have h2 := norm_diskCollapseAux_le_one k h1
        have ht1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.2 p.1.2.2
        calc ‖(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • diskCollapseAux k p.2.1‖
            ≤ ‖(1 - (p.1 : ℝ)) • p.2.1‖ + ‖(p.1 : ℝ) • diskCollapseAux k p.2.1‖ := norm_add_le _ _
          _ = (1 - (p.1 : ℝ)) * ‖p.2.1‖ + (p.1 : ℝ) * ‖diskCollapseAux k p.2.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg p.1.2.1]
          _ ≤ (1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * 1 := by nlinarith [p.1.2.1]
          _ = 1 := by ring⟩,
    Continuous.subtype_mk (by
      have hψc : Continuous fun p : I × closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 ↦
          diskCollapseAux k p.2.1 :=
        (continuous_diskCollapseAux k).comp (continuous_subtype_val.comp continuous_snd)
      fun_prop) _⟩

private lemma diskCollapseHomotopy_sphere (τ : I)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :
    diskCollapseHomotopy k (τ, ⟨u.1, mem_closedBall_zero_iff.2 (norm_eq_of_mem_sphere u).le⟩) =
      ⟨u.1, mem_closedBall_zero_iff.2 (norm_eq_of_mem_sphere u).le⟩ := by
  apply Subtype.ext
  change (1 - (τ : ℝ)) • u.1 + (τ : ℝ) • diskCollapseAux k u.1 = u.1
  rw [diskCollapseAux_of_norm_eq_one k (norm_eq_of_mem_sphere u), ← add_smul, sub_add_cancel,
    one_smul]

private lemma diskCollapseHomotopy_radial (τ u : I) :
    diskCollapseHomotopy k (τ, polarMap k (u, TauCeti.sphereNorthPole (k + 1))) =
      polarMap k (⟨(1 - (τ : ℝ)) * (u : ℝ) + (τ : ℝ),
        by nlinarith [τ.2.1, τ.2.2, u.2.1], by nlinarith [τ.2.1, τ.2.2, u.2.2]⟩,
        TauCeti.sphereNorthPole (k + 1)) := by
  apply Subtype.ext
  change (1 - (τ : ℝ)) • ((u : ℝ) • northVec k) +
    (τ : ℝ) • diskCollapseAux k ((u : ℝ) • northVec k) = _
  rw [diskCollapseAux_radial k u, smul_smul, ← add_smul]; rfl

private lemma sphereMappingCone_disk_eq_cases
    {f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)}
    {x y : closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1}
    (h : TauCeti.sphereMappingConeDiskMap f x.1 = TauCeti.sphereMappingConeDiskMap f y.1) :
    x = y ∨ ∃ (hx : ‖x.1‖ = 1) (hy : ‖y.1‖ = 1),
      f ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩ = f ⟨y.1, mem_sphere_zero_iff_norm.2 hy⟩ := by
  have hnorm : ‖x.1‖ = ‖y.1‖ := by
    simpa [TauCeti.norm_sphereMappingConeDiskMap_fst] using congrArg (fun p ↦ ‖p.1‖) h
  rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with hlt | heq
  · left
    have h2 : (1 - ‖x.1‖) • x.1 = (1 - ‖x.1‖) • y.1 := by
      simpa [TauCeti.sphereMappingConeDiskMap_snd, hnorm] using congrArg Prod.snd h
    exact Subtype.ext (smul_right_injective _ (sub_ne_zero.2 hlt.ne') h2)
  · right
    refine ⟨heq, hnorm.symm.trans heq, Subtype.ext ?_⟩
    have h1 := congrArg Prod.fst h
    rw [TauCeti.sphereMappingConeDiskMap_coe_sphere f ⟨x.1, mem_sphere_zero_iff_norm.2 heq⟩,
      TauCeti.sphereMappingConeDiskMap_coe_sphere f
        ⟨y.1, mem_sphere_zero_iff_norm.2 (hnorm.symm.trans heq)⟩] at h1
    exact h1

end DiskRadialCollapse

/-- Explicit pointed homotopy equivalence
`(mooreSpace n d, mooreBasepoint n d) ≃_* (ReducedMappingCone (sphereDegreeMap (n - 2) d) _, *)`
constructed by collapsing the radial segment `[0, 1] • sphereNorthPole` inside `D^n`
(`\label{thm:sct-ms-cone-equiv}`). -/
def mooreEquivReducedMappingCone (n d : ℕ) :
    TauCeti.PointedHomotopyEquiv (mooreSpace n d) (mooreBasepoint n d)
      (TauCeti.ReducedMappingCone (sphereDegreeMap (n - 2) d)
        (sphereDegreeMap_northPole (n - 2) d))
      (TauCeti.ReducedMappingCone.basepoint (sphereDegreeMap (n - 2) d)
        (sphereDegreeMap_northPole (n - 2) d)) := by
  let k := n - 2
  let f := sphereDegreeMap k d
  let hf := sphereDegreeMap_northPole k d
  let s₀ := TauCeti.sphereNorthPole (k + 1)
  have hfacPolar :
      Function.FactorsThrough (TauCeti.ReducedMappingCone.mkCyl f hf) (polarMap k) := by
    rintro ⟨t₁, u₁⟩ ⟨t₂, u₂⟩ h
    have hv : (t₁ : ℝ) • (u₁ : EuclideanSpace ℝ (Fin (k + 2))) =
        (t₂ : ℝ) • (u₂ : EuclideanSpace ℝ (Fin (k + 2))) := congrArg Subtype.val h
    have ht : t₁ = t₂ := by
      ext; simpa [norm_smul, Real.norm_of_nonneg t₁.2.1, Real.norm_of_nonneg t₂.2.1,
        norm_eq_of_mem_sphere] using congrArg norm hv
    subst ht
    by_cases ht0 : t₁ = 0
    · subst ht0; simp
    · have hu : u₁ = u₂ :=
        Subtype.ext (smul_right_injective _ (fun h0 ↦ ht0 (Subtype.ext h0)) hv)
      rw [hu]
  let toConeDisk : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1,
      TauCeti.ReducedMappingCone f hf) :=
    (isQuotientMap_polarMap k).lift (TauCeti.ReducedMappingCone.mkCyl f hf) hfacPolar
  have htoConeDisk (t : I) (u : sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :
      toConeDisk (polarMap k (t, u)) = TauCeti.ReducedMappingCone.mkCyl f hf (t, u) :=
    DFunLike.congr_fun ((isQuotientMap_polarMap k).lift_comp _ hfacPolar) (t, u)
  let cover : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 ⊕
      closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1, mooreSpace n d) :=
    ⟨Sum.elim
      (fun a ↦ (⟨((a : EuclideanSpace ℝ (Fin (k + 2))), 0),
        (TauCeti.mem_sphereMappingCone f).2 (Or.inl ⟨a, a.2, rfl⟩)⟩ : mooreSpace n d))
      (fun x ↦ (⟨TauCeti.sphereMappingConeDiskMap f x.1,
        (TauCeti.mem_sphereMappingCone f).2 (Or.inr ⟨x.1, x.2, rfl⟩)⟩ : mooreSpace n d)),
      Continuous.sumElim ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
        (((TauCeti.continuous_sphereMappingConeDiskMap f).comp
          continuous_subtype_val).subtype_mk _)⟩
  have hcover_surj : Function.Surjective cover := by
    rintro ⟨p, hp⟩
    rcases (TauCeti.mem_sphereMappingCone f).1 hp with ⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨Sum.inl ⟨a, ha⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  have hqCover : IsQuotientMap cover :=
    cover.continuous.isClosedMap.isQuotientMap cover.continuous hcover_surj
  have hbase_disk {a : sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1}
      {x : closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1}
      (hax : ((a : EuclideanSpace ℝ (Fin (k + 2))), (0 : EuclideanSpace ℝ (Fin (k + 2)))) =
        TauCeti.sphereMappingConeDiskMap f x.1) :
      TauCeti.ReducedMappingCone.mkBase f hf a = toConeDisk x := by
    have hx1 : ‖x.1‖ = 1 := by
      simpa [TauCeti.norm_sphereMappingConeDiskMap_fst, norm_eq_of_mem_sphere] using
        (congrArg (fun p ↦ ‖p.1‖) hax).symm
    let ux : sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 := ⟨x.1, mem_sphere_zero_iff_norm.2 hx1⟩
    have hfx : a = f ux := Subtype.ext <| by
      have h1 := congrArg Prod.fst hax
      rw [TauCeti.sphereMappingConeDiskMap_coe_sphere f ux] at h1; exact h1
    rw [show x = polarMap k (1, ux) from Subtype.ext (by simp [polarMap, ux]),
      htoConeDisk, TauCeti.ReducedMappingCone.mkCyl_one, hfx]
  let toConeRaw : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 ⊕
      closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1, TauCeti.ReducedMappingCone f hf) :=
    ⟨Sum.elim (TauCeti.ReducedMappingCone.mkBase f hf) toConeDisk,
      (TauCeti.ReducedMappingCone.mkBase f hf).continuous.sumElim toConeDisk.continuous⟩
  have hfacCover : Function.FactorsThrough toConeRaw cover := by
    intro p q hpq
    have hval : (cover p).1 = (cover q).1 := congrArg Subtype.val hpq
    cases p with
    | inl a =>
      cases q with
      | inl b =>
        exact congrArg (TauCeti.ReducedMappingCone.mkBase f hf)
          (Subtype.ext (congrArg Prod.fst hval))
      | inr x => exact hbase_disk hval
    | inr x =>
      cases q with
      | inl b => exact (hbase_disk hval.symm).symm
      | inr y =>
        rcases sphereMappingCone_disk_eq_cases k hval with rfl | ⟨hx1, hy1, hfx⟩
        · rfl
        · let ux : sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 :=
            ⟨x.1, mem_sphere_zero_iff_norm.2 hx1⟩
          let uy : sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 :=
            ⟨y.1, mem_sphere_zero_iff_norm.2 hy1⟩
          change toConeDisk x = toConeDisk y
          rw [show x = polarMap k (1, ux) from Subtype.ext (by simp [polarMap, ux]),
            show y = polarMap k (1, uy) from Subtype.ext (by simp [polarMap, uy]),
            htoConeDisk, htoConeDisk, TauCeti.ReducedMappingCone.mkCyl_one,
            TauCeti.ReducedMappingCone.mkCyl_one, hfx]
  let toCone : C(mooreSpace n d, TauCeti.ReducedMappingCone f hf) :=
    hqCover.lift toConeRaw hfacCover
  have htoCone_base (a) : toCone (cover (Sum.inl a)) = TauCeti.ReducedMappingCone.mkBase f hf a :=
    DFunLike.congr_fun (hqCover.lift_comp toConeRaw hfacCover) (Sum.inl a)
  have htoCone_disk (x) : toCone (cover (Sum.inr x)) = toConeDisk x :=
    DFunLike.congr_fun (hqCover.lift_comp toConeRaw hfacCover) (Sum.inr x)
  let fromCone : C(TauCeti.ReducedMappingCone f hf, mooreSpace n d) :=
    TauCeti.ReducedMappingCone.lift
      ⟨fun p ↦ cover (Sum.inr (diskCollapseHomotopy k (1, polarMap k p))), by fun_prop⟩
      ⟨fun a ↦ cover (Sum.inl a), by fun_prop⟩
      (fun u ↦ Subtype.ext <| by
        have h0 : polarMap k (0, u) = polarMap k (0, s₀) := Subtype.ext (by simp [polarMap])
        change TauCeti.sphereMappingConeDiskMap f
            (diskCollapseHomotopy k (1, polarMap k (0, u))).1 =
          ((s₀ : EuclideanSpace ℝ (Fin (k + 2))), 0)
        rw [h0, diskCollapseHomotopy_radial k 1 0]
        simpa [polarMap, s₀, f, hf] using TauCeti.sphereMappingConeDiskMap_coe_sphere f s₀)
      (fun u ↦ Subtype.ext <| by
        have h1 : polarMap k (1, u) =
            ⟨u.1, mem_closedBall_zero_iff.2 (norm_eq_of_mem_sphere u).le⟩ :=
          Subtype.ext (by simp [polarMap])
        change TauCeti.sphereMappingConeDiskMap f
            (diskCollapseHomotopy k (1, polarMap k (1, u))).1 = _
        rw [h1, diskCollapseHomotopy_sphere k 1 u]
        exact TauCeti.sphereMappingConeDiskMap_coe_sphere f u)
      (fun t ↦ Subtype.ext <| by
        change TauCeti.sphereMappingConeDiskMap f
            (diskCollapseHomotopy k (1, polarMap k (t, s₀))).1 =
          ((s₀ : EuclideanSpace ℝ (Fin (k + 2))), 0)
        rw [diskCollapseHomotopy_radial k 1 t]
        simpa [polarMap, s₀, f, hf] using TauCeti.sphereMappingConeDiskMap_coe_sphere f s₀)
  have hfrom_cyl (p) :
      fromCone (TauCeti.ReducedMappingCone.mkCyl f hf p) =
        cover (Sum.inr (diskCollapseHomotopy k (1, polarMap k p))) :=
    TauCeti.ReducedMappingCone.lift_mkCyl _ _ _ _ _ p
  have hfrom_base (a) :
      fromCone (TauCeti.ReducedMappingCone.mkBase f hf a) = cover (Sum.inl a) :=
    TauCeti.ReducedMappingCone.lift_mkBase _ _ _ _ _ a
  have hfrom_bp :
      fromCone (TauCeti.ReducedMappingCone.basepoint f hf) = cover (Sum.inl s₀) :=
    TauCeti.ReducedMappingCone.lift_basepoint _ _ _ _ _
  let prodCover : C(I × (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 ⊕
      closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1), I × mooreSpace n d) :=
    (ContinuousMap.id I).prodMap cover
  have hqProdCover : IsQuotientMap prodCover :=
    prodCover.continuous.isClosedMap.isQuotientMap prodCover.continuous
      (Function.Surjective.prodMap Function.surjective_id hcover_surj)
  let hLeftRaw : C(I × (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 ⊕
      closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1), mooreSpace n d) :=
    ⟨fun p ↦ match p.2 with
      | Sum.inl a => cover (Sum.inl a)
      | Sum.inr x => cover (Sum.inr (diskCollapseHomotopy k (p.1, x))),
      by
        let e : I × (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 ⊕
            closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) ≃ₜ
            (I × sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) ⊕
            (I × closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :=
          Homeomorph.prodSumDistrib
        have hcomp : (fun p : I × (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 ⊕
            closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) ↦
            match p.2 with
            | Sum.inl a => cover (Sum.inl a)
            | Sum.inr x => cover (Sum.inr (diskCollapseHomotopy k (p.1, x)))) =
          (Sum.elim
            (fun p : I × sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 ↦ cover (Sum.inl p.2))
            (fun p : I × closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 ↦
              cover (Sum.inr (diskCollapseHomotopy k p)))) ∘ e := by
          ext ⟨τ, s⟩; cases s <;> rfl
        rw [hcomp]
        exact (Continuous.sumElim (cover.continuous.comp (continuous_inl.comp continuous_snd))
          (cover.continuous.comp (continuous_inr.comp
            (diskCollapseHomotopy k).continuous))).comp e.continuous⟩
  have hfacLeft : Function.FactorsThrough hLeftRaw prodCover := by
    rintro ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩ hpq
    have hτ : τ₁ = τ₂ := congrArg Prod.fst hpq
    have hval : (cover a₁).1 = (cover a₂).1 := congrArg (fun p ↦ (p.2).1) hpq
    subst hτ
    have hbdry (x : closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) (hx1 : ‖x.1‖ = 1) :
        diskCollapseHomotopy k (τ₁, x) = x :=
      diskCollapseHomotopy_sphere k τ₁ ⟨x.1, mem_sphere_zero_iff_norm.2 hx1⟩
    cases a₁ with
    | inl a =>
      cases a₂ with
      | inl b => exact Subtype.ext hval
      | inr x =>
        have hax : ((a : EuclideanSpace ℝ (Fin (k + 2))), (0 : EuclideanSpace ℝ (Fin (k + 2)))) =
            TauCeti.sphereMappingConeDiskMap f x.1 := hval
        have hx1 : ‖x.1‖ = 1 := by
          simpa [TauCeti.norm_sphereMappingConeDiskMap_fst, norm_eq_of_mem_sphere] using
            (congrArg (fun p ↦ ‖p.1‖) hax).symm
        change cover (Sum.inl a) = cover (Sum.inr (diskCollapseHomotopy k (τ₁, x)))
        rw [hbdry x hx1]; exact Subtype.ext hval
    | inr x =>
      cases a₂ with
      | inl b =>
        have hxb : TauCeti.sphereMappingConeDiskMap f x.1 =
            ((b : EuclideanSpace ℝ (Fin (k + 2))), (0 : EuclideanSpace ℝ (Fin (k + 2)))) := hval
        have hx1 : ‖x.1‖ = 1 := by
          simpa [TauCeti.norm_sphereMappingConeDiskMap_fst, norm_eq_of_mem_sphere] using
            (congrArg (fun p ↦ ‖p.1‖) hxb)
        change cover (Sum.inr (diskCollapseHomotopy k (τ₁, x))) = cover (Sum.inl b)
        rw [hbdry x hx1]; exact Subtype.ext hval
      | inr y =>
        rcases sphereMappingCone_disk_eq_cases k hval with rfl | ⟨hx1, hy1, _⟩
        · rfl
        · change cover (Sum.inr (diskCollapseHomotopy k (τ₁, x))) =
            cover (Sum.inr (diskCollapseHomotopy k (τ₁, y)))
          rw [hbdry x hx1, hbdry y hy1]; exact Subtype.ext hval
  let hLeft : C(I × mooreSpace n d, mooreSpace n d) := hqProdCover.lift hLeftRaw hfacLeft
  have hhLeft_inl (τ a) : hLeft (τ, cover (Sum.inl a)) = cover (Sum.inl a) :=
    DFunLike.congr_fun (hqProdCover.lift_comp hLeftRaw hfacLeft) (τ, Sum.inl a)
  have hhLeft_inr (τ x) : hLeft (τ, cover (Sum.inr x)) =
      cover (Sum.inr (diskCollapseHomotopy k (τ, x))) :=
    DFunLike.congr_fun (hqProdCover.lift_comp hLeftRaw hfacLeft) (τ, Sum.inr x)
  let hRight : C(I × TauCeti.ReducedMappingCone f hf, TauCeti.ReducedMappingCone f hf) :=
    TauCeti.ReducedMappingCone.liftProd (hf := hf)
      ⟨fun p ↦ toConeDisk (diskCollapseHomotopy k (p.1, polarMap k p.2)), by fun_prop⟩
      ⟨fun p ↦ TauCeti.ReducedMappingCone.mkBase f hf p.2, by fun_prop⟩
      (fun τ u ↦ by
        change toConeDisk (diskCollapseHomotopy k (τ, polarMap k (0, u))) =
          TauCeti.ReducedMappingCone.mkBase f hf s₀
        have h0 : polarMap k (0, u) = polarMap k (0, s₀) := Subtype.ext (by simp [polarMap])
        rw [h0, diskCollapseHomotopy_radial, htoConeDisk,
          TauCeti.ReducedMappingCone.mkCyl_basepoint, TauCeti.ReducedMappingCone.mkBase_basepoint])
      (fun τ u ↦ by
        change toConeDisk (diskCollapseHomotopy k (τ, polarMap k (1, u))) =
          TauCeti.ReducedMappingCone.mkBase f hf (f u)
        have h1 : polarMap k (1, u) =
            ⟨u.1, mem_closedBall_zero_iff.2 (norm_eq_of_mem_sphere u).le⟩ :=
          Subtype.ext (by simp [polarMap])
        rw [h1, diskCollapseHomotopy_sphere, ← h1, htoConeDisk,
          TauCeti.ReducedMappingCone.mkCyl_one])
      (fun τ t ↦ by
        change toConeDisk (diskCollapseHomotopy k (τ, polarMap k (t, s₀))) =
          TauCeti.ReducedMappingCone.mkBase f hf s₀
        rw [diskCollapseHomotopy_radial, htoConeDisk, TauCeti.ReducedMappingCone.mkCyl_basepoint,
          TauCeti.ReducedMappingCone.mkBase_basepoint])
  exact {
    toFun := toCone
    invFun := fromCone
    map_basepoint_toFun := by
      change toCone (cover (Sum.inl s₀)) = _
      rw [htoCone_base, TauCeti.ReducedMappingCone.mkBase_basepoint]
    map_basepoint_invFun := hfrom_bp
    left_inv := ContinuousMap.HomotopicRel.symm ⟨{
      toContinuousMap := hLeft
      map_zero_left p := by
        obtain ⟨a | x, rfl⟩ := hcover_surj p
        · exact hhLeft_inl 0 a
        · change hLeft (0, cover (Sum.inr x)) = cover (Sum.inr x)
          rw [hhLeft_inr]; congr 2; apply Subtype.ext
          change (1 - (0 : ℝ)) • x.1 + (0 : ℝ) • _ = x.1; simp
      map_one_left p := by
        obtain ⟨a | x, rfl⟩ := hcover_surj p
        · change hLeft (1, cover (Sum.inl a)) = fromCone (toCone (cover (Sum.inl a)))
          rw [hhLeft_inl, htoCone_base, hfrom_base]
        · obtain ⟨⟨t, u⟩, rfl⟩ := polarMap_surjective k x
          change hLeft (1, cover (Sum.inr (polarMap k (t, u)))) =
            fromCone (toCone (cover (Sum.inr (polarMap k (t, u)))))
          rw [hhLeft_inr, htoCone_disk, htoConeDisk, hfrom_cyl]
      prop' τ p hp := by rw [mem_singleton_iff.1 hp]; exact hhLeft_inl τ s₀ }⟩
    right_inv := ContinuousMap.HomotopicRel.symm ⟨{
      toContinuousMap := hRight
      map_zero_left c := by
        induction c with
        | cyl p =>
          change hRight (0, TauCeti.ReducedMappingCone.mkCyl f hf p) = _
          rw [TauCeti.ReducedMappingCone.liftProd_mkCyl]
          change toConeDisk (diskCollapseHomotopy k (0, polarMap k p)) = _
          have h0 : diskCollapseHomotopy k (0, polarMap k p) = polarMap k p :=
            Subtype.ext (by change (1 - (0 : ℝ)) • _ + (0 : ℝ) • _ = _; simp)
          rw [h0, htoConeDisk]; rfl
        | base a =>
          change hRight (0, TauCeti.ReducedMappingCone.mkBase f hf a) = _
          rw [TauCeti.ReducedMappingCone.liftProd_mkBase]; rfl
      map_one_left c := by
        induction c with
        | cyl p =>
          change hRight (1, TauCeti.ReducedMappingCone.mkCyl f hf p) = _
          rw [TauCeti.ReducedMappingCone.liftProd_mkCyl, ContinuousMap.comp_apply]
          change toConeDisk (diskCollapseHomotopy k (1, polarMap k p)) =
            toCone (fromCone (TauCeti.ReducedMappingCone.mkCyl f hf p))
          rw [hfrom_cyl, htoCone_disk]
        | base a =>
          change hRight (1, TauCeti.ReducedMappingCone.mkBase f hf a) = _
          rw [TauCeti.ReducedMappingCone.liftProd_mkBase, ContinuousMap.comp_apply]
          change TauCeti.ReducedMappingCone.mkBase f hf a =
            toCone (fromCone (TauCeti.ReducedMappingCone.mkBase f hf a))
          rw [hfrom_base, htoCone_base]
      prop' τ c hc := by
        rw [mem_singleton_iff.1 hc]
        change hRight (τ, TauCeti.ReducedMappingCone.basepoint f hf) = _
        rw [TauCeti.ReducedMappingCone.liftProd_basepoint]
        exact TauCeti.ReducedMappingCone.mkBase_basepoint f hf }⟩ }

/-! ### 3. Strict Pointed Suspension Homeomorphism `Σ C_*(f_{k, d}) ≃ₜ C_*(f_{k+1, d})` -/

/-- Strict pointed homeomorphism `Σ C_*(sphereDegreeMap k d) ≃ₜ C_*(sphereDegreeMap (k + 1) d)`
intertwining `Σ (mkBase)` with `mkBase ∘ sphereSuspHomeo` and `Σ (pinch)` with `pinch`
(`\label{thm:sct-ms-cone-equiv}`). -/
def reducedSuspensionMooreConeHomeo (k d : ℕ) :
    TauCeti.ReducedSuspension
      (TauCeti.ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
      (TauCeti.ReducedMappingCone.basepoint (sphereDegreeMap k d)
        (sphereDegreeMap_northPole k d)) ≃ₜ
    TauCeti.ReducedMappingCone (sphereDegreeMap (k + 1) d)
      (sphereDegreeMap_northPole (k + 1) d) := by
  let fk := sphereDegreeMap k d
  let hfk := sphereDegreeMap_northPole k d
  let fk1 := sphereDegreeMap (k + 1) d
  let hfk1 := sphereDegreeMap_northPole (k + 1) d
  let s₀ := TauCeti.sphereNorthPole (k + 1)
  let s₁ := TauCeti.sphereNorthPole (k + 2)
  let c₀ := TauCeti.ReducedMappingCone.basepoint fk hfk
  let c₁ := TauCeti.ReducedMappingCone.basepoint fk1 hfk1
  let toRaw : C(I × TauCeti.ReducedMappingCone fk hfk, TauCeti.ReducedMappingCone fk1 hfk1) :=
    TauCeti.ReducedMappingCone.liftProd (hf := hfk)
      ⟨fun p ↦ TauCeti.ReducedMappingCone.mkCyl fk1 hfk1
        (p.2.1, sphereSuspHomeo k (TauCeti.ReducedSuspension.mk s₀ (p.1, p.2.2))), by fun_prop⟩
      ⟨fun p ↦ TauCeti.ReducedMappingCone.mkBase fk1 hfk1
        (sphereSuspHomeo k (TauCeti.ReducedSuspension.mk s₀ (p.1, p.2))), by fun_prop⟩
      (fun τ x ↦ by simp [s₀])
      (fun τ x ↦ by
        simp only [ContinuousMap.coe_mk, TauCeti.ReducedMappingCone.mkCyl_one]
        congr 1; rw [sphereDegreeMap_succ_comp_sphereSuspHomeo, TauCeti.ReducedSuspension.map_mk])
      (fun τ t ↦ by simp [s₀])
  let toFun : C(TauCeti.ReducedSuspension (TauCeti.ReducedMappingCone fk hfk) c₀,
      TauCeti.ReducedMappingCone fk1 hfk1) :=
    TauCeti.ReducedSuspension.lift toRaw c₁
      (fun c ↦ by
        induction c with
        | cyl p => rw [TauCeti.ReducedMappingCone.liftProd_mkCyl]; simp [s₀, c₁]
        | base y => rw [TauCeti.ReducedMappingCone.liftProd_mkBase]; simp [s₀, c₁])
      (fun c ↦ by
        induction c with
        | cyl p => rw [TauCeti.ReducedMappingCone.liftProd_mkCyl]; simp [s₀, c₁]
        | base y => rw [TauCeti.ReducedMappingCone.liftProd_mkBase]; simp [s₀, c₁])
      (fun τ ↦ by rw [TauCeti.ReducedMappingCone.liftProd_basepoint]; simp [s₀, c₁])
  let invCylAux :
      C(I × TauCeti.ReducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) s₀,
        TauCeti.ReducedSuspension (TauCeti.ReducedMappingCone fk hfk) c₀) :=
    TauCeti.ReducedSuspension.liftProd (x₀ := s₀)
      ⟨fun p ↦ TauCeti.ReducedSuspension.mk c₀
        (p.2.1, TauCeti.ReducedMappingCone.mkCyl fk hfk (p.1, p.2.2)), by fun_prop⟩
      (ContinuousMap.const I (TauCeti.ReducedSuspension.basepoint c₀))
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun t τ ↦ by
        change TauCeti.ReducedSuspension.mk c₀
            (τ, TauCeti.ReducedMappingCone.mkCyl fk hfk (t, s₀)) =
          TauCeti.ReducedSuspension.basepoint c₀
        rw [TauCeti.ReducedMappingCone.mkCyl_basepoint]
        exact TauCeti.ReducedSuspension.mk_basepoint c₀ τ)
  let invCyl : C(I × sphere (0 : EuclideanSpace ℝ (Fin (k + 3))) 1,
      TauCeti.ReducedSuspension (TauCeti.ReducedMappingCone fk hfk) c₀) :=
    invCylAux.comp ((ContinuousMap.id I).prodMap ⟨(sphereSuspHomeo k).symm,
      (sphereSuspHomeo k).symm.continuous⟩)
  let invBase : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 3))) 1,
      TauCeti.ReducedSuspension (TauCeti.ReducedMappingCone fk hfk) c₀) :=
    (TauCeti.ReducedSuspension.map (TauCeti.ReducedMappingCone.mkBase fk hfk)
      (TauCeti.ReducedMappingCone.mkBase_basepoint fk hfk)).comp
      ⟨(sphereSuspHomeo k).symm, (sphereSuspHomeo k).symm.continuous⟩
  have hinv_symm_bp : (sphereSuspHomeo k).symm s₁ = TauCeti.ReducedSuspension.basepoint s₀ :=
    (sphereSuspHomeo k).symm_apply_eq.2 (sphereSuspHomeo_basepoint k).symm
  have hinvCylAux (t : I) (q : I × sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :
      invCylAux (t, TauCeti.ReducedSuspension.mk s₀ q) =
        TauCeti.ReducedSuspension.mk c₀ (q.1, TauCeti.ReducedMappingCone.mkCyl fk hfk (t, q.2)) :=
    TauCeti.ReducedSuspension.liftProd_mk _ _ _ _ _ t q
  let invFun : C(TauCeti.ReducedMappingCone fk1 hfk1,
      TauCeti.ReducedSuspension (TauCeti.ReducedMappingCone fk hfk) c₀) :=
    TauCeti.ReducedMappingCone.lift invCyl invBase
      (fun x ↦ by
        obtain ⟨u, rfl⟩ := (sphereSuspHomeo k).surjective x
        induction u with | hmk p =>
        change invCylAux (0, (sphereSuspHomeo k).symm (sphereSuspHomeo k _)) = invBase s₁
        rw [Homeomorph.symm_apply_apply, hinvCylAux]
        simp [invBase, hinv_symm_bp, c₀, s₀])
      (fun x ↦ by
        obtain ⟨u, rfl⟩ := (sphereSuspHomeo k).surjective x
        induction u with | hmk p =>
        change invCylAux (1, (sphereSuspHomeo k).symm (sphereSuspHomeo k _)) =
          invBase (fk1 (sphereSuspHomeo k _))
        rw [Homeomorph.symm_apply_apply, hinvCylAux]
        simp only [invBase, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          TauCeti.ReducedMappingCone.mkCyl_one, fk1, sphereDegreeMap_succ_comp_sphereSuspHomeo,
          Homeomorph.symm_apply_apply]
        rw [TauCeti.ReducedSuspension.map_mk, TauCeti.ReducedSuspension.map_mk])
      (fun t ↦ by
        change invCylAux (t, (sphereSuspHomeo k).symm s₁) = invBase s₁
        rw [hinv_symm_bp, ← TauCeti.ReducedSuspension.mk_zero s₀ s₀, hinvCylAux]
        simp [invBase, hinv_symm_bp, c₀, s₀])
  exact {
    toFun := toFun
    invFun := invFun
    left_inv u := by
      induction u with | hmk p =>
      rcases p with ⟨τ, c⟩
      induction c with
      | cyl q =>
        change invFun (toFun (TauCeti.ReducedSuspension.mk c₀ (τ, _))) = _
        rw [TauCeti.ReducedSuspension.lift_mk, TauCeti.ReducedMappingCone.liftProd_mkCyl]
        change invFun (TauCeti.ReducedMappingCone.mkCyl fk1 hfk1 _) = _
        rw [TauCeti.ReducedMappingCone.lift_mkCyl]
        change invCylAux (q.1, (sphereSuspHomeo k).symm (sphereSuspHomeo k _)) = _
        rw [Homeomorph.symm_apply_apply, hinvCylAux]
      | base y =>
        change invFun (toFun (TauCeti.ReducedSuspension.mk c₀ (τ, _))) = _
        rw [TauCeti.ReducedSuspension.lift_mk, TauCeti.ReducedMappingCone.liftProd_mkBase]
        change invFun (TauCeti.ReducedMappingCone.mkBase fk1 hfk1 _) = _
        rw [TauCeti.ReducedMappingCone.lift_mkBase]
        change invBase (sphereSuspHomeo k (TauCeti.ReducedSuspension.mk s₀ (τ, y))) = _
        simp only [invBase, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          Homeomorph.symm_apply_apply, s₀]
        rw [TauCeti.ReducedSuspension.map_mk]
    right_inv c := by
      induction c with
      | cyl p =>
        rcases p with ⟨t, x⟩
        obtain ⟨u, rfl⟩ := (sphereSuspHomeo k).surjective x
        induction u with | hmk q =>
        change toFun (invFun (TauCeti.ReducedMappingCone.mkCyl fk1 hfk1 _)) = _
        rw [TauCeti.ReducedMappingCone.lift_mkCyl]
        change toFun (invCylAux (t, (sphereSuspHomeo k).symm (sphereSuspHomeo k _))) = _
        rw [Homeomorph.symm_apply_apply, hinvCylAux, TauCeti.ReducedSuspension.lift_mk,
          TauCeti.ReducedMappingCone.liftProd_mkCyl]; rfl
      | base y =>
        obtain ⟨u, rfl⟩ := (sphereSuspHomeo k).surjective y
        induction u with | hmk q =>
        change toFun (invFun (TauCeti.ReducedMappingCone.mkBase fk1 hfk1 _)) = _
        rw [TauCeti.ReducedMappingCone.lift_mkBase]
        change toFun (invBase (sphereSuspHomeo k _)) = _
        simp only [invBase, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          Homeomorph.symm_apply_apply]
        rw [TauCeti.ReducedSuspension.map_mk]
        change toFun (TauCeti.ReducedSuspension.mk c₀ _) = _
        rw [TauCeti.ReducedSuspension.lift_mk, TauCeti.ReducedMappingCone.liftProd_mkBase]; rfl
    continuous_toFun := toFun.continuous
    continuous_invFun := invFun.continuous }

@[simp]
theorem reducedSuspensionMooreConeHomeo_basepoint (k d : ℕ) :
    reducedSuspensionMooreConeHomeo k d
        (TauCeti.ReducedSuspension.basepoint
          (TauCeti.ReducedMappingCone.basepoint (sphereDegreeMap k d)
            (sphereDegreeMap_northPole k d))) =
      TauCeti.ReducedMappingCone.basepoint (sphereDegreeMap (k + 1) d)
        (sphereDegreeMap_northPole (k + 1) d) := by
  change TauCeti.ReducedSuspension.lift _ _ _ _ _ _ = _
  rw [TauCeti.ReducedSuspension.lift_basepoint]

@[simp]
theorem reducedSuspensionMooreConeHomeo_mk_mkBase (k d : ℕ) (t : I)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :
    reducedSuspensionMooreConeHomeo k d
        (TauCeti.ReducedSuspension.mk _
          (t, TauCeti.ReducedMappingCone.mkBase (sphereDegreeMap k d)
            (sphereDegreeMap_northPole k d) y)) =
      TauCeti.ReducedMappingCone.mkBase (sphereDegreeMap (k + 1) d)
        (sphereDegreeMap_northPole (k + 1) d)
        (sphereSuspHomeo k (TauCeti.ReducedSuspension.mk (TauCeti.sphereNorthPole (k + 1))
          (t, y))) := by
  change TauCeti.ReducedSuspension.lift _ _ _ _ _ (TauCeti.ReducedSuspension.mk _ _) = _
  rw [TauCeti.ReducedSuspension.lift_mk, TauCeti.ReducedMappingCone.liftProd_mkBase]; rfl

@[simp]
theorem reducedSuspensionMooreConeHomeo_mk_mkCyl (k d : ℕ) (τ t : I)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :
    reducedSuspensionMooreConeHomeo k d
        (TauCeti.ReducedSuspension.mk _
          (τ, TauCeti.ReducedMappingCone.mkCyl (sphereDegreeMap k d)
            (sphereDegreeMap_northPole k d) (t, x))) =
      TauCeti.ReducedMappingCone.mkCyl (sphereDegreeMap (k + 1) d)
        (sphereDegreeMap_northPole (k + 1) d)
        (t, sphereSuspHomeo k (TauCeti.ReducedSuspension.mk (TauCeti.sphereNorthPole (k + 1))
          (τ, x))) := by
  change TauCeti.ReducedSuspension.lift _ _ _ _ _ (TauCeti.ReducedSuspension.mk _ _) = _
  rw [TauCeti.ReducedSuspension.lift_mk, TauCeti.ReducedMappingCone.liftProd_mkCyl]; rfl

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSpace
