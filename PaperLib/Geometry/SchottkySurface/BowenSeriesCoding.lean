/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SchottkySurface.SchottkyHalfSpace
public import PaperLib.Geometry.SchottkySurface.SymbolicCoding

/-!
# Bowen–Series Boundary Coding, Poincaré Geodesics, and Tile Crossing

Bowen–Series boundary bijection $\psi : W^+ \simeq \Lambda$, Beltrami–Klein chord characterization
of Poincaré geodesics between ideal endpoints, sharp origin-tile crossing theorem, and bi-infinite
tile-crossing coding with shift equivariance on rank-2 Schottky surfaces.

## Main declarations

* `orbitPointSet`, `limitSet`, `boundaryMap`, `prefixWord`, `prefixElem`,
  `IsSchottkyPair.bowenSeriesMap`, `IsSchottkyPair.tendsto_bowenSeriesMap`,
  `IsSchottkyPair.bowenSeriesMap_mem_fordBoundaryArc`,
  `IsSchottkyPair.bowenSeriesMap_consWord`, `IsSchottkyPair.bowenSeriesMap_injective`,
  `IsSchottkyPair.bowenSeriesMap_surjective_limitSet`, `IsSchottkyPair.bowenSeriesEquiv`.
* `poincareGeodesic`, `poincareGeodesic_symm`, `image_poincareGeodesic`,
  `mem_poincareGeodesic_iff_exists_klein`, `poincareGeodesic_nonempty_of_ne`,
  `poincareGeodesic_eq_iff`,
  `IsSchottkyPair.poincareGeodesic_inter_fundamentalDomain_nonempty_iff`,
  `IsSchottkyPair.exists_poincareGeodesic_inter_fundamentalDomain_eq_one`, `geodesicCoding`,
  `tilePrefixElem`, `IsSchottkyPair.poincareGeodesic_inter_tile_nonempty`,
  `IsSchottkyPair.exists_shiftInt_eq_of_image_poincareGeodesic`,
  `IsSchottkyPair.exists_shiftInt_or_revBi_of_image_poincareGeodesic`.
-/

public section

namespace TauCeti.PoincareDisc

open _root_.Complex Filter Metric Set SymbolicCoding
open scoped ComplexConjugate Topology

/-! ### Section 1: Boundary Extension, Orbit Set, Limit Set, and Bowen–Series Bijection -/

/-- Set of Euclidean orbit points `{(g origin).toUnitDisc | g : FreeGroup (Fin 2)}` in `ℂ`. -/
noncomputable def orbitPointSet (a b : PoincareDisc ≃ᵢ PoincareDisc) : Set ℂ :=
  range fun g : FreeGroup (Fin 2) ↦ ((schottkyHom a b g origin).toUnitDisc : ℂ)

/-- Limit set `Λ = {u : Circle | (u : ℂ) ∈ closure (orbitPointSet a b)}` on the unit circle. -/
noncomputable def limitSet (a b : PoincareDisc ≃ᵢ PoincareDisc) : Set Circle :=
  {u : Circle | (u : ℂ) ∈ closure (orbitPointSet a b)}

section LimitSetDefs
variable (a b : PoincareDisc ≃ᵢ PoincareDisc)
lemma orbitPointSet_def :
    orbitPointSet a b =
      range fun g : FreeGroup (Fin 2) ↦ ((schottkyHom a b g origin).toUnitDisc : ℂ) := by rfl

lemma limitSet_def :
    limitSet a b = {u : Circle | (u : ℂ) ∈ closure (orbitPointSet a b)} := by rfl

@[simp, grind =] lemma mem_orbitPointSet_iff {z : ℂ} :
    z ∈ orbitPointSet a b ↔
      ∃ g : FreeGroup (Fin 2), ((schottkyHom a b g origin).toUnitDisc : ℂ) = z := by rfl

@[simp, grind =] lemma mem_limitSet_iff {u : Circle} :
    u ∈ limitSet a b ↔ (u : ℂ) ∈ closure (orbitPointSet a b) := by rfl
end LimitSetDefs

private lemma circle_mem_closedBall (u : Circle) : (u : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  simp [Circle.norm_coe]

private lemma circle_re_sq_add_im_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  simpa [normSq_apply, sq] using
    (normSq_eq_norm_sq (u : ℂ)).trans (by rw [Circle.norm_coe]; norm_num)

private lemma moebiusExtend_symm_apply {h : PoincareDisc ≃ᵢ PoincareDisc}
    (hh : IsHolomorphicAuto h) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    moebiusExtend h.symm (moebiusExtend h z) = z := by
  have heq : h.symm * h = 1 := by ext x; simp
  rw [← moebiusExtend_mul hh.symm hh hz, heq, moebiusExtend_one]

private lemma moebiusExtend_apply_symm {h : PoincareDisc ≃ᵢ PoincareDisc}
    (hh : IsHolomorphicAuto h) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    moebiusExtend h (moebiusExtend h.symm z) = z := by
  have heq : h * h.symm = 1 := by ext x; simp
  rw [← moebiusExtend_mul hh hh.symm hz, heq, moebiusExtend_one]

/-- Boundary bijection on `Circle` induced by an orientation-preserving Poincaré isometry `h`. -/
noncomputable def boundaryMap (h : PoincareDisc ≃ᵢ PoincareDisc) (hh : IsHolomorphicAuto h) :
    Circle ≃ Circle where
  toFun u := ⟨moebiusExtend h (u : ℂ), mapsTo_sphere_moebiusExtend hh (by simp [Circle.norm_coe])⟩
  invFun u :=
    ⟨moebiusExtend h.symm (u : ℂ), mapsTo_sphere_moebiusExtend hh.symm (by simp [Circle.norm_coe])⟩
  left_inv u := Subtype.ext <| moebiusExtend_symm_apply hh (circle_mem_closedBall u)
  right_inv u := Subtype.ext <| moebiusExtend_apply_symm hh (circle_mem_closedBall u)

section BoundaryMapAPI
variable {h h₁ h₂ : PoincareDisc ≃ᵢ PoincareDisc}
@[simp, grind =] lemma coe_boundaryMap (hh : IsHolomorphicAuto h) (u : Circle) :
    (boundaryMap h hh u : ℂ) = moebiusExtend h (u : ℂ) := by rfl

@[simp, grind =] lemma boundaryMap_symm (hh : IsHolomorphicAuto h) :
    (boundaryMap h hh).symm = boundaryMap h.symm hh.symm := by rfl

@[simp, grind =] lemma boundaryMap_one (u : Circle) :
    boundaryMap (1 : PoincareDisc ≃ᵢ PoincareDisc) IsHolomorphicAuto.one u = u :=
  Subtype.ext (moebiusExtend_one (u : ℂ))

@[simp, grind =] lemma boundaryMap_mul (hh₁ : IsHolomorphicAuto h₁) (hh₂ : IsHolomorphicAuto h₂)
    (u : Circle) :
    boundaryMap (h₁ * h₂) (hh₁.mul hh₂) u = boundaryMap h₁ hh₁ (boundaryMap h₂ hh₂ u) :=
  Subtype.ext <| moebiusExtend_mul hh₁ hh₂ (circle_mem_closedBall u)

lemma tendsto_moebiusExtend_of_tendsto {ι : Type*} {l : Filter ι} {f : ι → PoincareDisc}
    {u : Circle} (hh : IsHolomorphicAuto h)
    (hf : Tendsto (fun i ↦ ((f i).toUnitDisc : ℂ)) l (𝓝 (u : ℂ))) :
    Tendsto (fun i ↦ ((h (f i)).toUnitDisc : ℂ)) l (𝓝 (boundaryMap h hh u : ℂ)) := by
  have hcont := (continuousOn_moebiusExtend hh).continuousWithinAt (circle_mem_closedBall u)
  have ht := hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf
    (Eventually.of_forall fun i ↦ mem_closedBall_zero_iff.mpr (f i).toUnitDisc.norm_lt_one.le))
  simpa only [Function.comp_def, moebiusExtend_apply_unitDisc hh, coe_boundaryMap] using ht
end BoundaryMapAPI

/-- Finite prefix `[w 0, ..., w (n - 1)]` of length `n` of an infinite reduced word `w`. -/
def prefixWord {α : Type*} (w : InfiniteReducedWord α) (n : ℕ) : List (α × Bool) :=
  (List.range n).map w

/-- Group element `FreeGroup.mk (prefixWord w n)` of the length-`n` prefix of `w`. -/
def prefixElem {α : Type*} (w : InfiniteReducedWord α) (n : ℕ) : FreeGroup α :=
  FreeGroup.mk (prefixWord w n)

section PrefixAPI
variable {α : Type*} (w : InfiniteReducedWord α)
lemma prefixWord_def (n : ℕ) : prefixWord w n = (List.range n).map w := by rfl

lemma prefixElem_def (n : ℕ) : prefixElem w n = FreeGroup.mk (prefixWord w n) := by rfl

@[simp, grind =] lemma prefixWord_zero : prefixWord w 0 = [] := by rfl

@[simp, grind =] lemma prefixWord_succ (n : ℕ) :
    prefixWord w (n + 1) = prefixWord w n ++ [w n] := by simp [prefixWord_def, List.range_succ]

@[simp, grind =] lemma length_prefixWord (n : ℕ) : (prefixWord w n).length = n := by
  simp [prefixWord_def]

lemma prefixWord_ne_nil {n : ℕ} (hn : n ≠ 0) : prefixWord w n ≠ [] := fun h ↦ by
  have := congrArg List.length h; simp [hn] at this

lemma head_prefixWord (n : ℕ) (hn : prefixWord w (n + 1) ≠ []) :
    (prefixWord w (n + 1)).head hn = w 0 := by
  have hget : (prefixWord w (n + 1))[0]'(List.length_pos_iff.mpr hn) = w 0 := by
    simp only [prefixWord_def, List.getElem_map, List.getElem_range]
  rw [List.head_eq_getElem, hget]

lemma getLast_prefixWord (n : ℕ) (hn : prefixWord w (n + 1) ≠ []) :
    (prefixWord w (n + 1)).getLast hn = w n := by simp [prefixWord_succ]

lemma prefixWord_consWord (e : α × Bool) (u : InfiniteReducedWord α)
    (h : u 0 ≠ FreeGroup.SignedGen.bar e) (n : ℕ) :
    prefixWord (consWord e u h) (n + 1) = e :: prefixWord u n := by
  rw [prefixWord_def, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

private lemma ne_bar_of_isReduced_pair {x y : α × Bool} (hr : FreeGroup.IsReduced [x, y]) :
    y ≠ FreeGroup.SignedGen.bar x := fun heq ↦ by
  have h2 := (FreeGroup.isReduced_cons_cons.mp hr).1 (by rw [heq, FreeGroup.SignedGen.bar_fst])
  rw [heq, FreeGroup.SignedGen.bar_snd] at h2; cases x.2 <;> simp at h2

private lemma isReduced_pair_of_ne_bar {x y : α × Bool} (hne : y ≠ FreeGroup.SignedGen.bar x) :
    FreeGroup.IsReduced [x, y] := by
  rw [FreeGroup.isReduced_cons_cons]; refine ⟨fun hfst ↦ ?_, .singleton⟩
  by_contra hsnd; refine hne (Prod.ext ?_ ?_)
  · rw [FreeGroup.SignedGen.bar_fst]; exact hfst.symm
  · rw [FreeGroup.SignedGen.bar_snd]; cases hx : x.2 <;> cases hy : y.2 <;> simp_all

/-- Every finite prefix of an `InfiniteReducedWord` is reduced in the free group sense. -/
theorem isReduced_prefixWord : ∀ n : ℕ, FreeGroup.IsReduced (prefixWord w n)
  | 0 => .nil
  | 1 => by simp [prefixWord_def]
  | n + 2 => by
    have ih := isReduced_prefixWord (n + 1)
    rw [prefixWord_succ w (n + 1), prefixWord_succ w n]; rw [prefixWord_succ w n] at ih
    exact FreeGroup.IsReduced.append_overlap ih (isReduced_pair_of_ne_bar (w.reduced n))
      (List.cons_ne_nil _ _)

@[simp, grind =] lemma prefixElem_zero : prefixElem w 0 = 1 := by rfl

@[simp, grind =] lemma prefixElem_succ (n : ℕ) :
    prefixElem w (n + 1) = prefixElem w n * FreeGroup.mk [w n] := by
  rw [prefixElem_def, prefixWord_succ, ← FreeGroup.mul_mk]; rfl

lemma prefixElem_consWord (e : α × Bool) (u : InfiniteReducedWord α)
    (h : u 0 ≠ FreeGroup.SignedGen.bar e) (n : ℕ) :
    prefixElem (consWord e u h) (n + 1) = FreeGroup.mk [e] * prefixElem u n := by
  have hc : e :: prefixWord u n = [e] ++ prefixWord u n := rfl
  rw [prefixElem_def, prefixWord_consWord, hc, ← FreeGroup.mul_mk]; rfl

lemma toWord_prefixElem [DecidableEq α] (n : ℕ) : (prefixElem w n).toWord = prefixWord w n := by
  rw [prefixElem_def, FreeGroup.toWord_mk, (isReduced_prefixWord w n).reduce_eq]
end PrefixAPI

private def shiftWord {α : Type*} (w : InfiniteReducedWord α) (n : ℕ) :
    InfiniteReducedWord α :=
  ⟨fun k ↦ w (n + k), fun k ↦ by simpa [Nat.add_assoc] using w.reduced (n + k)⟩

private def tailWord {α : Type*} (w : InfiniteReducedWord α) : InfiniteReducedWord α :=
  ⟨fun n ↦ w (n + 1), fun n ↦ w.reduced (n + 1)⟩

private lemma consWord_tailWord {α : Type*} (w : InfiniteReducedWord α) :
    consWord (w 0) (tailWord w) (w.reduced 0) = w :=
  InfiniteReducedWord.ext fun | 0 => rfl | _ + 1 => rfl

section BowenSeries
variable {a b : PoincareDisc ≃ᵢ PoincareDisc}

private lemma mem_fordClosedDisk_prefixElem_succ (h : IsSchottkyPair a b)
    (w : InfiniteReducedWord (Fin 2)) (n : ℕ) :
    ((schottkyHom a b (prefixElem w (n + 1)) origin).toUnitDisc : ℂ) ∈
      fordClosedDisk (genEquiv a b (w 0)) ∩ closedBall (0 : ℂ) 1 := by
  cases n with
  | zero =>
    simp only [prefixElem_zero, prefixElem_succ, one_mul, schottkyHom_mk_singleton]
    exact ⟨(mem_bisectorHalfSpace_iff_mem_fordClosedDisk (h.genEquiv_origin_ne _) _).mp
      (apply_origin_mem_bisectorHalfSpace _),
      mem_closedBall_zero_iff.mpr (genEquiv a b (w 0) origin).toUnitDisc.norm_lt_one.le⟩
  | succ m =>
    have hne := prefixWord_ne_nil w (Nat.succ_ne_zero m)
    have hred : w (m + 1) ≠ FreeGroup.SignedGen.bar ((prefixWord w (m + 1)).getLast hne) := by
      rw [getLast_prefixWord]; exact w.reduced m
    have hz : ((genEquiv a b (w (m + 1)) origin).toUnitDisc : ℂ) ∈
        fordClosedDisk (genEquiv a b (w (m + 1))) ∩ closedBall (0 : ℂ) 1 :=
      ⟨(mem_bisectorHalfSpace_iff_mem_fordClosedDisk (h.genEquiv_origin_ne _) _).mp
        (apply_origin_mem_bisectorHalfSpace _),
        mem_closedBall_zero_iff.mpr (genEquiv a b (w (m + 1)) origin).toUnitDisc.norm_lt_one.le⟩
    have hm := h.mapsTo_nested_fordClosedDisk (prefixWord w (m + 1)) hne
      (isReduced_prefixWord w (m + 1)) hred hz
    rw [head_prefixWord, ← prefixElem_def,
      moebiusExtend_apply_unitDisc (h.isHolomorphicAuto_schottkyHom _)] at hm
    simpa only [prefixElem_succ, map_mul, schottkyHom_mk_singleton, IsometryEquiv.mul_apply]
      using hm

private lemma cauchySeq_orbit_prefixElem (h : IsSchottkyPair a b)
    (w : InfiniteReducedWord (Fin 2)) :
    CauchySeq fun n : ℕ ↦ ((schottkyHom a b (prefixElem w n) origin).toUnitDisc : ℂ) := by
  obtain ⟨q, ⟨hq0, hq1⟩, hq⟩ := h.exists_contraction_factor
  let B : ℕ → ℝ := fun | 0 => 2 | m + 1 => 2 * q ^ m
  refine cauchySeq_of_dist_le_of_summable B (fun n ↦ ?_)
    ((summable_nat_add_iff 1).mp ((summable_geometric_of_lt_one hq0 hq1).mul_left 2))
  rw [dist_eq_norm]
  cases n with
  | zero =>
    simp only [B, prefixElem_zero, prefixElem_succ, one_mul, map_one, IsometryEquiv.coe_one,
      id_eq, coe_toUnitDisc_origin, zero_sub, norm_neg]
    linarith [(schottkyHom a b (FreeGroup.mk [w 0]) origin).toUnitDisc.norm_lt_one]
  | succ m =>
    dsimp only [B]
    have hz₁ := mem_fordClosedDisk_prefixElem_succ h (shiftWord w m) 0
    have hz₂ := mem_fordClosedDisk_prefixElem_succ h (shiftWord w m) 1
    simp only [shiftWord, prefixElem_zero, prefixElem_succ, one_mul, Nat.add_zero] at hz₁ hz₂
    cases m with
    | zero =>
      simp only [pow_zero, mul_one]
      exact (norm_sub_le _ _).trans (by
        linarith [(schottkyHom a b (prefixElem w 1) origin).toUnitDisc.norm_lt_one,
          (schottkyHom a b (prefixElem w 2) origin).toUnitDisc.norm_lt_one])
    | succ k =>
      have hne := prefixWord_ne_nil w (Nat.succ_ne_zero k)
      have hlast : w (k + 1) ≠ FreeGroup.SignedGen.bar ((prefixWord w (k + 1)).getLast hne) := by
        rw [getLast_prefixWord]; exact w.reduced k
      have hc := h.contraction_nested_fordClosedDisk hq0 hq (prefixWord w (k + 1)) hne
        (isReduced_prefixWord w (k + 1)) hlast hz₁ hz₂
      rw [length_prefixWord, ← prefixElem_def,
        moebiusExtend_apply_unitDisc (h.isHolomorphicAuto_schottkyHom _),
        moebiusExtend_apply_unitDisc (h.isHolomorphicAuto_schottkyHom _)] at hc
      have heq1 : schottkyHom a b (prefixElem w (k + 1))
          (schottkyHom a b (FreeGroup.mk [w (k + 1)]) origin) =
          schottkyHom a b (prefixElem w (k + 2)) origin := by
        rw [← IsometryEquiv.mul_apply, ← map_mul, ← prefixElem_succ]
      have heq2 : schottkyHom a b (prefixElem w (k + 1))
          (schottkyHom a b (FreeGroup.mk [w (k + 1)] * FreeGroup.mk [w (k + 1 + 1)]) origin) =
          schottkyHom a b (prefixElem w (k + 3)) origin := by
        rw [← IsometryEquiv.mul_apply, ← map_mul, ← mul_assoc, ← prefixElem_succ,
          ← prefixElem_succ]
      rw [heq1, heq2] at hc
      have hle2 : ‖((schottkyHom a b (FreeGroup.mk [w (k + 1)]) origin).toUnitDisc : ℂ) -
          ((schottkyHom a b (FreeGroup.mk [w (k + 1)] * FreeGroup.mk [w (k + 1 + 1)])
            origin).toUnitDisc : ℂ)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [mem_closedBall_zero_iff.mp hz₁.2,
          mem_closedBall_zero_iff.mp hz₂.2])
      exact hc.trans ((mul_le_mul_of_nonneg_left hle2 (pow_nonneg hq0 _)).trans_eq (mul_comm _ _))

/-- Bowen–Series boundary map $\psi : W^+ \to S^1$, sending an infinite reduced word `w` to
$\lim_{n \to \infty} e_0 \cdots e_{n-1}(0) \in S^1$. -/
noncomputable def IsSchottkyPair.bowenSeriesMap (h : IsSchottkyPair a b)
    (w : InfiniteReducedWord (Fin 2)) : Circle :=
  let c := limUnder atTop fun n : ℕ ↦ ((schottkyHom a b (prefixElem w n) origin).toUnitDisc : ℂ)
  have ht : Tendsto (fun n : ℕ ↦ ((schottkyHom a b (prefixElem w n) origin).toUnitDisc : ℂ))
      atTop (𝓝 c) := (cauchySeq_orbit_prefixElem h w).tendsto_limUnder
  ⟨c, mem_sphere_zero_iff_norm.mpr <| by
    obtain ⟨q, ⟨hq0, hq1⟩, hq⟩ := h.exists_contraction_factor
    have hlow : Tendsto (fun n : ℕ ↦ 1 - q ^ n) atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    have hnorm : Tendsto (fun n : ℕ ↦
        ‖((schottkyHom a b (prefixElem w (n + 1)) origin).toUnitDisc : ℂ)‖) atTop (𝓝 ‖c‖) :=
      (ht.comp (tendsto_add_atTop_nat 1)).norm
    refine tendsto_nhds_unique hnorm
      (tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n ↦ ?_)
        (fun n ↦ (schottkyHom a b (prefixElem w (n + 1)) origin).toUnitDisc.norm_lt_one.le))
    have hg1 : prefixElem w (n + 1) ≠ 1 := fun heq ↦ by
      have htw := congrArg FreeGroup.toWord heq
      rw [toWord_prefixElem, FreeGroup.toWord_one] at htw
      exact prefixWord_ne_nil w (Nat.succ_ne_zero n) htw
    have hgap := h.orbit_dist_sphere_le hq0 hq hg1
    rw [toWord_prefixElem, length_prefixWord, Nat.add_sub_cancel] at hgap; linarith⟩

/-- Orbit prefixes `prefixElem w n` applied to `origin` converge in `ℂ` to `h.bowenSeriesMap w`. -/
theorem IsSchottkyPair.tendsto_bowenSeriesMap (h : IsSchottkyPair a b)
    (w : InfiniteReducedWord (Fin 2)) :
    Tendsto (fun n : ℕ ↦ ((schottkyHom a b (prefixElem w n) origin).toUnitDisc : ℂ))
      atTop (𝓝 (h.bowenSeriesMap w : ℂ)) :=
  (cauchySeq_orbit_prefixElem h w).tendsto_limUnder

/-- Every image `h.bowenSeriesMap w` lies in `fordBoundaryArc (genEquiv a b (w 0))`. -/
theorem IsSchottkyPair.bowenSeriesMap_mem_fordBoundaryArc (h : IsSchottkyPair a b)
    (w : InfiniteReducedWord (Fin 2)) :
    h.bowenSeriesMap w ∈ fordBoundaryArc (genEquiv a b (w 0)) := by
  rw [mem_fordBoundaryArc, fordClosedDisk_def]
  refine isClosed_closedBall.mem_of_tendsto
    ((h.tendsto_bowenSeriesMap w).comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall fun n ↦ ?_)
  simpa only [Function.comp_def, ← fordClosedDisk_def] using
    (mem_fordClosedDisk_prefixElem_succ h w n).1

/-- Equivariance of `h.bowenSeriesMap` under prepending a letter `consWord e u hu`. -/
theorem IsSchottkyPair.bowenSeriesMap_consWord (h : IsSchottkyPair a b) (e : Fin 2 × Bool)
    (u : InfiniteReducedWord (Fin 2)) (hu : u 0 ≠ FreeGroup.SignedGen.bar e) :
    h.bowenSeriesMap (consWord e u hu) =
      boundaryMap (genEquiv a b e) (h.isHolomorphicAuto_genEquiv e) (h.bowenSeriesMap u) := by
  apply Subtype.ext
  have ht1 := (h.tendsto_bowenSeriesMap (consWord e u hu)).comp (tendsto_add_atTop_nat 1)
  have ht2 := tendsto_moebiusExtend_of_tendsto (h.isHolomorphicAuto_genEquiv e)
    (h.tendsto_bowenSeriesMap u)
  refine tendsto_nhds_unique (ht1.congr fun n ↦ ?_) ht2
  simp only [Function.comp_def]
  rw [prefixElem_consWord, map_mul, schottkyHom_mk_singleton, IsometryEquiv.mul_apply]

private lemma bowenSeriesMap_eq_zero_eq (h : IsSchottkyPair a b)
    {u v : InfiniteReducedWord (Fin 2)} (huv : h.bowenSeriesMap u = h.bowenSeriesMap v) :
    u 0 = v 0 := by
  by_contra h0
  have hu := mem_fordBoundaryArc.mp (h.bowenSeriesMap_mem_fordBoundaryArc u)
  have hv := mem_fordBoundaryArc.mp (h.bowenSeriesMap_mem_fordBoundaryArc v)
  rw [huv] at hu
  exact disjoint_left.mp (h.disjoint_fordClosedDisk h0)
    ⟨hu, circle_mem_closedBall _⟩ ⟨hv, circle_mem_closedBall _⟩

/-- Injectivity of the Bowen–Series boundary map `h.bowenSeriesMap`. -/
theorem IsSchottkyPair.bowenSeriesMap_injective (h : IsSchottkyPair a b) :
    Function.Injective h.bowenSeriesMap := fun u v huv ↦ by
  suffices ∀ n : ℕ, u n = v n from InfiniteReducedWord.ext this
  intro n
  induction n generalizing u v with
  | zero => exact bowenSeriesMap_eq_zero_eq h huv
  | succ n ih =>
    have h0 := bowenSeriesMap_eq_zero_eq h huv
    have hcu := h.bowenSeriesMap_consWord (u 0) (tailWord u) (u.reduced 0)
    have hcv := h.bowenSeriesMap_consWord (v 0) (tailWord v) (v.reduced 0)
    rw [consWord_tailWord] at hcu hcv; rw [huv, hcv, h0] at hcu
    exact (ih (tailWord v) (tailWord u) ((boundaryMap _ _).injective hcu)).symm

/-- Every image `h.bowenSeriesMap w` belongs to `limitSet a b`. -/
theorem IsSchottkyPair.bowenSeriesMap_mem_limitSet (h : IsSchottkyPair a b)
    (w : InfiniteReducedWord (Fin 2)) : h.bowenSeriesMap w ∈ limitSet a b :=
  mem_closure_of_tendsto (h.tendsto_bowenSeriesMap w)
    (Eventually.of_forall fun n ↦ ⟨prefixElem w n, rfl⟩)

private lemma bowenSeriesMap_eq_moebiusExtend_prefixElem (h : IsSchottkyPair a b) :
    ∀ (n : ℕ) (v : InfiniteReducedWord (Fin 2)),
      (h.bowenSeriesMap v : ℂ) =
        moebiusExtend (schottkyHom a b (prefixElem v n))
          (h.bowenSeriesMap (shiftWord v n) : ℂ)
  | 0, v => by
    simp only [prefixElem_zero, map_one, moebiusExtend_one]
    congr 2; exact InfiniteReducedWord.ext fun k ↦ congrArg v (Nat.zero_add k).symm
  | n + 1, v => by
    have h1 : (h.bowenSeriesMap v : ℂ) =
        moebiusExtend (genEquiv a b (v 0)) (h.bowenSeriesMap (tailWord v) : ℂ) := by
      have hcv := h.bowenSeriesMap_consWord (v 0) (tailWord v) (v.reduced 0)
      rw [consWord_tailWord] at hcv; exact congrArg Subtype.val hcv
    rw [h1, bowenSeriesMap_eq_moebiusExtend_prefixElem h n (tailWord v),
      ← moebiusExtend_mul (h.isHolomorphicAuto_genEquiv (v 0))
        (h.isHolomorphicAuto_schottkyHom _) (circle_mem_closedBall _),
      ← schottkyHom_mk_singleton a b (v 0), ← map_mul]
    have hpe : FreeGroup.mk [v 0] * prefixElem (tailWord v) n = prefixElem v (n + 1) := by
      conv_rhs => rw [← consWord_tailWord v]
      exact (prefixElem_consWord (v 0) (tailWord v) (v.reduced 0) n).symm
    have hsh : shiftWord (tailWord v) n = shiftWord v (n + 1) :=
      InfiniteReducedWord.ext fun k ↦ by simp [shiftWord, tailWord, Nat.add_right_comm]
    rw [hpe, hsh]

private lemma word_orbit_mem_fordClosedDisk (h : IsSchottkyPair a b)
    {l : List (Fin 2 × Bool)} (hl : l ≠ []) (hr : FreeGroup.IsReduced l) :
    ((schottkyHom a b (FreeGroup.mk l) origin).toUnitDisc : ℂ) ∈
      fordClosedDisk (genEquiv a b (l.head hl)) ∩ closedBall (0 : ℂ) 1 := by
  refine ⟨?_, mem_closedBall_zero_iff.mpr
    (schottkyHom a b (FreeGroup.mk l) origin).toUnitDisc.norm_lt_one.le⟩
  rw [← mem_bisectorHalfSpace_iff_mem_fordClosedDisk (h.genEquiv_origin_ne _)]
  induction l with
  | nil => contradiction
  | cons e rest ih =>
    cases rest with
    | nil =>
      simp only [List.head_cons, schottkyHom_mk_singleton]
      exact apply_origin_mem_bisectorHalfSpace _
    | cons e₂ tail =>
      have hmid := ih (List.cons_ne_nil _ _) (FreeGroup.isReduced_cons_cons.mp hr).2
      simp only [List.head_cons] at hmid ⊢
      have he₂ : e₂ ≠ FreeGroup.SignedGen.bar e :=
        ne_bar_of_isReduced_pair (hr.infix ⟨[], tail, rfl⟩)
      rw [schottkyHom_mk_cons, IsometryEquiv.mul_apply]
      exact openBisectorHalfSpace_subset_bisectorHalfSpace _ <|
        mapsTo_openBisectorHalfSpace <| genEquiv_bar a b e ▸
          disjoint_left.mp (h.disjoint_bisectorHalfSpace he₂) hmid

/-- Surjectivity of `h.bowenSeriesMap` onto `limitSet a b`: every point of the limit set is the
limit of a reduced infinite word. -/
theorem IsSchottkyPair.bowenSeriesMap_surjective_limitSet (h : IsSchottkyPair a b)
    {η : Circle} (hη : η ∈ limitSet a b) :
    ∃ w : InfiniteReducedWord (Fin 2), h.bowenSeriesMap w = η := by
  classical
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hη
  choose g hg using fun k ↦ (mem_orbitPointSet_iff a b).mp (hu_mem k)
  have hlen_atTop : Tendsto (fun k : ℕ ↦ (g k).toWord.length) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro N
    let S : Set (FreeGroup (Fin 2)) := {x | x.toWord.length < N}
    have hfin : S.Finite := by
      have hsub : {l : List (Fin 2 × Bool) | l.length < N}.Finite :=
        (Finite.biUnion (Finset.finite_toSet (Finset.range N)) fun m _ ↦
          (finite_univ.image fun f : Fin m → Fin 2 × Bool ↦ List.ofFn f)).subset fun l hl ↦ by
            simp only [mem_iUnion, Finset.mem_coe, Finset.mem_range, mem_image, mem_univ, true_and]
            exact ⟨l.length, hl, fun i ↦ l.get i, by simp⟩
      exact hsub.preimage FreeGroup.toWord_injective.injOn
    obtain ⟨r, hr1, hr_le⟩ : ∃ r < (1 : ℝ), ∀ x ∈ S,
        ‖((schottkyHom a b x origin).toUnitDisc : ℂ)‖ ≤ r := by
      rcases S.eq_empty_or_nonempty with hemp | hne
      · exact ⟨0, zero_lt_one, fun x hx ↦ (Set.eq_empty_iff_forall_notMem.mp hemp x hx).elim⟩
      · obtain ⟨x₀, _, hm⟩ := exists_max_image S
          (fun x ↦ ‖((schottkyHom a b x origin).toUnitDisc : ℂ)‖) hfin hne
        exact ⟨_, (schottkyHom a b x₀ origin).toUnitDisc.norm_lt_one, hm⟩
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (hu_tend.norm (Ioi_mem_nhds (by rw [Circle.norm_coe]; exact hr1)))
    exact ⟨K, fun k hk ↦ by
      by_contra hlt; push Not at hlt
      have hle := hr_le (g k) hlt; rw [hg k] at hle; exact not_lt_of_ge hle (hK k hk)⟩
  let seq : ℕ → (ℕ → Fin 2 × Bool) := fun k n ↦ ((g k).toWord[n]?).getD genA
  obtain ⟨w_fun, _, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (fun k ↦ mem_univ (seq k))
  have hcoord : ∀ n : ℕ, ∀ᶠ j in atTop, seq (φ j) n = w_fun n := fun n ↦
    (((continuous_apply n).tendsto _).comp hφ_tend).eventually
      ((isOpen_discrete ({w_fun n} : Set (Fin 2 × Bool))).mem_nhds rfl)
  have htake_ev : ∀ m : ℕ, ∀ᶠ j in atTop, m ≤ (g (φ j)).toWord.length ∧
      (g (φ j)).toWord.take m = (List.range m).map w_fun := fun m ↦
    ((tendsto_atTop.mp (hlen_atTop.comp hφ_mono.tendsto_atTop) m).and
      (Filter.eventually_all.mpr fun i : Fin m ↦ hcoord i.val)).mono fun j ⟨hj_len, hj_eq⟩ ↦ by
      refine ⟨hj_len, List.ext_getElem (by simp [show m ≤ (g (φ j)).toWord.length from hj_len])
        fun i hi1 hi2 ↦ ?_⟩
      simp only [List.length_map, List.length_range] at hi2
      have hget := hj_eq ⟨i, hi2⟩
      simp only [seq, List.getElem?_eq_getElem (lt_of_lt_of_le hi2 hj_len), Option.getD_some]
        at hget
      simp [hget]
  let w : InfiniteReducedWord (Fin 2) := ⟨w_fun, fun n ↦ by
    obtain ⟨j, _, hj_take⟩ := (htake_ev (n + 2)).exists
    have hred : FreeGroup.IsReduced ((List.range (n + 2)).map w_fun) :=
      hj_take ▸ (FreeGroup.isReduced_toWord (x := g (φ j))).take (n + 2)
    exact ne_bar_of_isReduced_pair
      (hred.infix ⟨(List.range n).map w_fun, [], by simp [List.range_succ]⟩)⟩
  refine ⟨w, Subtype.ext (eq_of_forall_dist_le fun ε hε ↦ ?_)⟩
  obtain ⟨q, ⟨hq0, hq1⟩, hq⟩ := h.exists_contraction_factor
  obtain ⟨m', hm'⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 4) hq1
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (htake_ev (m' + 2))
  obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp (hu_tend.comp hφ_mono.tendsto_atTop) (ε / 2)
    (half_pos hε)
  set j := max K₁ J₂
  obtain ⟨hj_len, hj_take⟩ := hK₁ j (le_max_left _ _)
  have hj_dist : dist (u (φ j)) (η : ℂ) < ε / 2 := hJ₂ j (le_max_right _ _)
  set L := (g (φ j)).toWord; set tail := L.drop (m' + 1)
  have htake_m : L.take (m' + 1) = prefixWord w (m' + 1) := by
    have h1 := congrArg (List.take (m' + 1)) hj_take
    rw [List.take_take, min_eq_left (by omega)] at h1
    rw [h1, prefixWord_def, List.range_succ, List.map_append, List.take_left' (by simp)]
  have htail_ne : tail ≠ [] := fun hnil ↦ by
    have := congrArg List.length hnil; simp [tail] at this; omega
  have htail_head : tail.head htail_ne = w (m' + 1) := by
    have h1 := congrArg (fun l : List (Fin 2 × Bool) ↦ l[m' + 1]?) hj_take
    rw [List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem (by omega : m' + 1 < L.length)] at h1
    rw [List.head_eq_getElem]
    simpa [tail, List.getElem?_range (by omega : m' + 1 < m' + 2)] using h1
  have hz_gk := htail_head ▸ word_orbit_mem_fordClosedDisk h htail_ne
    ((FreeGroup.isReduced_toWord (x := g (φ j))).drop (m' + 1))
  have hz_psi : (h.bowenSeriesMap (shiftWord w (m' + 1)) : ℂ) ∈
      fordClosedDisk (genEquiv a b (w (m' + 1))) ∩ closedBall (0 : ℂ) 1 :=
    ⟨mem_fordBoundaryArc.mp (by
      simpa [shiftWord] using h.bowenSeriesMap_mem_fordBoundaryArc (shiftWord w (m' + 1))),
      circle_mem_closedBall _⟩
  have hugk_eq : u (φ j) = moebiusExtend (schottkyHom a b (prefixElem w (m' + 1)))
      ((schottkyHom a b (FreeGroup.mk tail) origin).toUnitDisc : ℂ) := by
    have hgj : g (φ j) = prefixElem w (m' + 1) * FreeGroup.mk tail := by
      rw [prefixElem_def, ← htake_m, FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
    rw [← hg (φ j), hgj, map_mul, IsometryEquiv.mul_apply,
      moebiusExtend_apply_unitDisc (h.isHolomorphicAuto_schottkyHom _)]
  have hp_ne := prefixWord_ne_nil w (Nat.succ_ne_zero m')
  have hp_last : w (m' + 1) ≠ FreeGroup.SignedGen.bar ((prefixWord w (m' + 1)).getLast hp_ne) := by
    rw [getLast_prefixWord]; exact w.reduced m'
  have hcon := h.contraction_nested_fordClosedDisk hq0 hq (prefixWord w (m' + 1)) hp_ne
    (isReduced_prefixWord w (m' + 1)) hp_last hz_psi hz_gk
  rw [length_prefixWord, ← prefixElem_def, ← bowenSeriesMap_eq_moebiusExtend_prefixElem h (m' + 1),
    ← hugk_eq] at hcon
  have hnorm2 : ‖(h.bowenSeriesMap (shiftWord w (m' + 1)) : ℂ) -
      ((schottkyHom a b (FreeGroup.mk tail) origin).toUnitDisc : ℂ)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [mem_closedBall_zero_iff.mp hz_psi.2,
      mem_closedBall_zero_iff.mp hz_gk.2])
  have hq_le : q ^ (m' + 1) ≤ q ^ m' := pow_le_pow_of_le_one hq0 hq1.le (Nat.le_succ m')
  have hd1 : dist (h.bowenSeriesMap w : ℂ) (u (φ j)) ≤ 2 * q ^ m' := by
    rw [dist_eq_norm]
    exact (hcon.trans (mul_le_mul_of_nonneg_left hnorm2 (pow_nonneg hq0 _))).trans (by linarith)
  linarith [dist_triangle (h.bowenSeriesMap w : ℂ) (u (φ j)) (η : ℂ)]

/-- Bowen–Series equivalence $\psi : W^+ \simeq \Lambda(a, b)$ between infinite reduced words and
the limit set on `Circle`. -/
noncomputable def IsSchottkyPair.bowenSeriesEquiv (h : IsSchottkyPair a b) :
    InfiniteReducedWord (Fin 2) ≃ limitSet a b :=
  Equiv.ofBijective (fun w ↦ ⟨h.bowenSeriesMap w, h.bowenSeriesMap_mem_limitSet w⟩)
    ⟨fun _ _ heq ↦ h.bowenSeriesMap_injective (Subtype.ext_iff.mp heq),
     fun ⟨_, hη⟩ ↦ by obtain ⟨w, rfl⟩ := h.bowenSeriesMap_surjective_limitSet hη; exact ⟨w, rfl⟩⟩

@[simp, grind =] lemma IsSchottkyPair.coe_bowenSeriesEquiv_apply (h : IsSchottkyPair a b)
    (w : InfiniteReducedWord (Fin 2)) :
    (h.bowenSeriesEquiv w : Circle) = h.bowenSeriesMap w := by rfl

@[simp, grind =] lemma IsSchottkyPair.bowenSeriesMap_bowenSeriesEquiv_symm (h : IsSchottkyPair a b)
    (η : limitSet a b) :
    h.bowenSeriesMap (h.bowenSeriesEquiv.symm η) = (η : Circle) :=
  congrArg Subtype.val (h.bowenSeriesEquiv.apply_symm_apply η)

end BowenSeries

/-! ### Section 2: Poincaré Geodesics, Tile Crossing, and Shift Equivariance -/

/-- Complete Poincaré geodesic between ideal endpoints `u, v : Circle`, defined when `u ≠ v` via
the Beltrami–Klein chord equation `Im (conj (v - u) * (2 * z - (1 + ‖z‖ ^ 2) * u)) = 0` and
empty when `u = v`. -/
def poincareGeodesic (u v : Circle) : Set PoincareDisc :=
  {z : PoincareDisc | u ≠ v ∧
    (conj ((v : ℂ) - (u : ℂ)) *
      (2 * (z.toUnitDisc : ℂ) -
        ((1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ) * (u : ℂ))).im = 0}

section PoincareGeodesicAPI

lemma poincareGeodesic_def (u v : Circle) :
    poincareGeodesic u v =
      {z : PoincareDisc | u ≠ v ∧
        (conj ((v : ℂ) - (u : ℂ)) *
          (2 * (z.toUnitDisc : ℂ) -
            ((1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ) * (u : ℂ))).im = 0} := by rfl

@[simp, grind =] lemma mem_poincareGeodesic_iff {u v : Circle} {z : PoincareDisc} :
    z ∈ poincareGeodesic u v ↔ u ≠ v ∧
      (conj ((v : ℂ) - (u : ℂ)) *
        (2 * (z.toUnitDisc : ℂ) -
          ((1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ) * (u : ℂ))).im = 0 := by rfl

@[simp, grind =] lemma poincareGeodesic_self (u : Circle) : poincareGeodesic u u = ∅ := by
  ext z; simp

private lemma klein_chord_im_swap (u v z : ℂ) :
    (conj (u - v) * (2 * z - ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) * v)).im =
      -(conj (v - u) * (2 * z - ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) * u)).im := by
  simp only [← normSq_eq_norm_sq, normSq_apply, mul_im, mul_re, sub_re, sub_im,
    conj_re, conj_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat]; ring

/-- Symmetry of `poincareGeodesic` in its two ideal endpoints. -/
theorem poincareGeodesic_symm (u v : Circle) : poincareGeodesic u v = poincareGeodesic v u := by
  ext z
  simp only [mem_poincareGeodesic_iff, ne_comm (a := u), klein_chord_im_swap (v : ℂ) (u : ℂ),
    neg_eq_zero]

private lemma re_ofReal_mul' (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by simp

private lemma im_ofReal_mul' (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by simp

private lemma conj_re_affine (c u v : ℂ) (t : ℝ) :
    (conj c * (((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v)).re =
      (1 - t) * (conj c * u).re + t * (conj c * v).re := by
  rw [mul_add, mul_left_comm (conj c) ((1 - t : ℝ) : ℂ), mul_left_comm (conj c) (t : ℂ),
    add_re, re_ofReal_mul', re_ofReal_mul']

private lemma moebius_klein_chord_im_eq {w : Circle} {c : Complex.UnitDisc}
    {u v : Circle} (z : PoincareDisc) :
    let u' : ℂ := moebiusFormula w c (u : ℂ)
    let v' : ℂ := moebiusFormula w c (v : ℂ)
    let z' : ℂ := moebiusFormula w c (z.toUnitDisc : ℂ)
    let du : ℂ := 1 - conj (c : ℂ) * (u : ℂ)
    let dv : ℂ := 1 - conj (c : ℂ) * (v : ℂ)
    let dz : ℂ := 1 - conj (c : ℂ) * (z.toUnitDisc : ℂ)
    (conj (v' - u') * (2 * z' - ((1 + ‖z'‖ ^ 2 : ℝ) : ℂ) * u')).im =
      (1 - ‖(c : ℂ)‖ ^ 2) ^ 3 / (‖du‖ ^ 2 * ‖dv‖ ^ 2 * ‖dz‖ ^ 2) *
        (conj ((v : ℂ) - (u : ℂ)) *
          (2 * (z.toUnitDisc : ℂ) -
            ((1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ) * (u : ℂ))).im := by
  set uc : ℂ := (u : ℂ); set vc : ℂ := (v : ℂ); set zc : ℂ := (z.toUnitDisc : ℂ)
  set cc : ℂ := (c : ℂ); set wc : ℂ := (w : ℂ)
  set du : ℂ := 1 - conj cc * uc; set dv : ℂ := 1 - conj cc * vc; set dz : ℂ := 1 - conj cc * zc
  have hdu : du ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (Circle.norm_coe u).le c.norm_lt_one
  have hdv : dv ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (Circle.norm_coe v).le c.norm_lt_one
  have hdz : dz ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one z.toUnitDisc.norm_lt_one.le c.norm_lt_one
  have hw2 : conj wc * wc = 1 := by rw [conj_mul', Circle.norm_coe]; norm_num
  have hu2 := circle_re_sq_add_im_sq u; have hv2 := circle_re_sq_add_im_sq v
  set s : ℝ := 1 - ‖cc‖ ^ 2
  have hsub_uv : moebiusFormula w c vc - moebiusFormula w c uc =
      wc * (((s : ℝ) : ℂ) * (vc - uc) / (dv * du)) := by
    rw [moebiusFormula_def, moebiusFormula_def, ← mul_sub,
      unitDiscMoebiusFormula_sub_unitDiscMoebiusFormula cc hdv hdu,
      show (1 : ℂ) - conj cc * cc = ((s : ℝ) : ℂ) by rw [conj_mul']; push_cast [s]; ring]
  have h2z : 2 * moebiusFormula w c zc -
      ((1 + ‖moebiusFormula w c zc‖ ^ 2 : ℝ) : ℂ) * moebiusFormula w c uc =
      wc * (2 * (zc - cc) * conj dz * du -
        (((‖dz‖ ^ 2 + ‖zc - cc‖ ^ 2 : ℝ) : ℂ)) * (uc - cc)) /
        (((‖dz‖ ^ 2 : ℝ) : ℂ) * du) := by
    have hz_norm : 1 + ‖moebiusFormula w c zc‖ ^ 2 = (‖dz‖ ^ 2 + ‖zc - cc‖ ^ 2) / ‖dz‖ ^ 2 := by
      rw [moebiusFormula_def, norm_mul, Circle.norm_coe, one_mul, norm_div, div_pow,
        one_add_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr hdz))]
    have hdz2 : dz * conj dz = ((‖dz‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, conj_mul']; push_cast; rfl
    have hdz_c : (((‖dz‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hdz)
    set Nz : ℂ := ((‖dz‖ ^ 2 : ℝ) : ℂ); set Rz : ℂ := ((‖zc - cc‖ ^ 2 : ℝ) : ℂ)
    have hcast1 : (((‖dz‖ ^ 2 + ‖zc - cc‖ ^ 2) / ‖dz‖ ^ 2 : ℝ) : ℂ) = (Nz + Rz) / Nz := by
      dsimp only [Nz, Rz]; push_cast; rfl
    have hcast2 : (((‖dz‖ ^ 2 + ‖zc - cc‖ ^ 2 : ℝ) : ℂ)) = Nz + Rz := by
      dsimp only [Nz, Rz]; push_cast; rfl
    have hm1 : moebiusFormula w c zc = wc * ((zc - cc) / dz) := moebiusFormula_def w c zc
    have hm2 : moebiusFormula w c uc = wc * ((uc - cc) / du) := moebiusFormula_def w c uc
    rw [hz_norm, hm1, hm2, hcast1, hcast2]
    have hNz : Nz ≠ 0 := hdz_c
    field_simp [hdz, hdu, hNz]; linear_combination -2 * wc * (zc - cc) * du * hdz2
  set M : ℝ := ‖dz‖ ^ 2 + ‖zc - cc‖ ^ 2
  set F2 : ℂ := 2 * (zc - cc) * conj dz * du - ((M : ℝ) : ℂ) * (uc - cc)
  have hprod : conj (moebiusFormula w c vc - moebiusFormula w c uc) *
      (2 * moebiusFormula w c zc -
        ((1 + ‖moebiusFormula w c zc‖ ^ 2 : ℝ) : ℂ) * moebiusFormula w c uc) =
      (((s : ℝ) : ℂ) * (conj (vc - uc) * dv * F2)) /
        (((‖du‖ ^ 2 * ‖dv‖ ^ 2 * ‖dz‖ ^ 2 : ℝ) : ℂ)) := by
    have hdu2 : conj du * du = ((‖du‖ ^ 2 : ℝ) : ℂ) := by rw [conj_mul']; push_cast; rfl
    have hdv2 : conj dv * dv = ((‖dv‖ ^ 2 : ℝ) : ℂ) := by rw [conj_mul']; push_cast; rfl
    have hDz : ((‖dz‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hdz))
    have hden : (((‖du‖ ^ 2 * ‖dv‖ ^ 2 * ‖dz‖ ^ 2 : ℝ) : ℂ)) =
        ((‖du‖ ^ 2 : ℝ) : ℂ) * ((‖dv‖ ^ 2 : ℝ) : ℂ) * ((‖dz‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsub_uv, h2z, hden, map_mul, map_div₀, map_mul, map_mul, conj_ofReal]
    calc (conj wc * (((s : ℝ) : ℂ) * conj (vc - uc) / (conj dv * conj du))) *
          (wc * F2 / (((‖dz‖ ^ 2 : ℝ) : ℂ) * du))
        = (conj wc * wc) * (((s : ℝ) : ℂ) * (conj (vc - uc) * dv * F2)) /
            ((conj du * du) * (conj dv * dv) * ((‖dz‖ ^ 2 : ℝ) : ℂ)) := by
          field_simp [star_ne_zero.mpr hdu, star_ne_zero.mpr hdv, hdu, hdv, hDz]
      _ = _ := by rw [hw2, one_mul, hdu2, hdv2]
  dsimp only; rw [hprod, div_ofReal_im, im_ofReal_mul']
  have hpoly : (conj (vc - uc) * dv * F2).im =
      s ^ 2 * (conj (vc - uc) * (2 * zc - ((1 + ‖zc‖ ^ 2 : ℝ) : ℂ) * uc)).im := by
    set A1 : ℂ := -2 * conj cc * (zc - cc) * conj dz - ((M : ℝ) : ℂ)
    have hcorr : ((-conj cc * (((vc.re ^ 2 + vc.im ^ 2 - 1 : ℝ) : ℂ)) * F2 -
        dv * A1 * (((uc.re ^ 2 + uc.im ^ 2 - 1 : ℝ) : ℂ)))).im = 0 := by rw [hu2, hv2]; simp
    have hident : (conj (vc - uc) * dv * F2 -
        (-conj cc * (((vc.re ^ 2 + vc.im ^ 2 - 1 : ℝ) : ℂ)) * F2 -
          dv * A1 * (((uc.re ^ 2 + uc.im ^ 2 - 1 : ℝ) : ℂ)))).im =
        s ^ 2 * (conj (vc - uc) * (2 * zc - ((1 + ‖zc‖ ^ 2 : ℝ) : ℂ) * uc)).im := by
      dsimp only [F2, A1, M, du, dv, dz, s]
      simp only [← normSq_eq_norm_sq, normSq_apply, mul_im, mul_re, sub_re, sub_im, neg_re,
        neg_im, conj_re, conj_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat, one_re, one_im]
      ring
    linarith [sub_im (conj (vc - uc) * dv * F2)
      (-conj cc * (((vc.re ^ 2 + vc.im ^ 2 - 1 : ℝ) : ℂ)) * F2 -
        dv * A1 * (((uc.re ^ 2 + uc.im ^ 2 - 1 : ℝ) : ℂ)))]
  rw [hpoly]; ring

/-- Orientation-preserving Poincaré isometries act equivariantly on `poincareGeodesic` via
`boundaryMap`. -/
theorem image_poincareGeodesic {h : PoincareDisc ≃ᵢ PoincareDisc} (hh : IsHolomorphicAuto h)
    (u v : Circle) :
    h '' poincareGeodesic u v =
      poincareGeodesic (boundaryMap h hh u) (boundaryMap h hh v) := by
  have hsub : ∀ {g : PoincareDisc ≃ᵢ PoincareDisc} (hg : IsHolomorphicAuto g) (x y : Circle),
      g '' poincareGeodesic x y ⊆
        poincareGeodesic (boundaryMap g hg x) (boundaryMap g hg y) := by
    intro g hg x y; obtain ⟨w, c, rfl⟩ := isHolomorphicAuto_def g |>.mp hg
    rintro _ ⟨z, ⟨hxy, hz⟩, rfl⟩
    refine ⟨(boundaryMap _ hg).injective.ne hxy, ?_⟩
    rw [show ((unitDiscStandardAutomorphismIsometryEquiv w c z).toUnitDisc : ℂ) =
        moebiusFormula w c (z.toUnitDisc : ℂ) by
          rw [← moebiusExtend_unitDiscStandardAutomorphismIsometryEquiv,
            moebiusExtend_apply_unitDisc hg],
      coe_boundaryMap, coe_boundaryMap, moebiusExtend_unitDiscStandardAutomorphismIsometryEquiv,
      moebiusExtend_unitDiscStandardAutomorphismIsometryEquiv, moebius_klein_chord_im_eq z, hz,
      mul_zero]
  refine Subset.antisymm (hsub hh u v) fun z hz ↦ ?_
  have hpre := hsub hh.symm (boundaryMap h hh u) (boundaryMap h hh v) ⟨z, hz, rfl⟩
  rw [← boundaryMap_symm hh, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hpre
  exact ⟨h.symm z, hpre, h.apply_symm_apply z⟩

private noncomputable def invKleinPoint (k : ℂ) (hk : ‖k‖ < 1) : PoincareDisc :=
  have hd : 0 < 1 + Real.sqrt (1 - ‖k‖ ^ 2) := by positivity
  Complex.UnitDisc.toPoincare <| Complex.UnitDisc.mk
    (k / ((1 + Real.sqrt (1 - ‖k‖ ^ 2) : ℝ) : ℂ)) <| by
      rw [norm_div, norm_real, Real.norm_of_nonneg hd.le, div_lt_iff₀ hd]
      linarith [Real.sqrt_nonneg (1 - ‖k‖ ^ 2)]

private lemma two_mul_invKleinPoint_div {k : ℂ} (hk : ‖k‖ < 1) :
    2 * ((invKleinPoint k hk).toUnitDisc : ℂ) /
      ((1 + ‖((invKleinPoint k hk).toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ) = k := by
  set s : ℝ := Real.sqrt (1 - ‖k‖ ^ 2)
  have hs2 : s ^ 2 = 1 - ‖k‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg k])
  have hd : 0 < 1 + s := by linarith [Real.sqrt_nonneg (1 - ‖k‖ ^ 2)]
  have hdc : (1 : ℂ) + (s : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcoe : ((invKleinPoint k hk).toUnitDisc : ℂ) = k / ((1 + s : ℝ) : ℂ) := by
    simp [invKleinPoint, s]
  have hn2 : 1 + ‖k / ((1 + s : ℝ) : ℂ)‖ ^ 2 = 2 / (1 + s) := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hd.le, div_pow, one_add_div (pow_ne_zero 2 hd.ne')]
    field_simp [hd.ne']; nlinarith
  rw [hcoe, hn2]; push_cast; field_simp [hdc]

private lemma klein_chord_norm_sq (u v : Circle) (t : ℝ) :
    ‖((1 - t : ℝ) : ℂ) * (u : ℂ) + (t : ℂ) * (v : ℂ)‖ ^ 2 =
      1 - t * (1 - t) * ‖(v : ℂ) - (u : ℂ)‖ ^ 2 := by
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
    ofReal_re, ofReal_im]
  linear_combination ((1 - t) ^ 2 + t * (1 - t)) * circle_re_sq_add_im_sq u +
    (t ^ 2 + t * (1 - t)) * circle_re_sq_add_im_sq v

private lemma klein_chord_norm_lt_one {u v : Circle} (huv : u ≠ v) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖((1 - t : ℝ) : ℂ) * (u : ℂ) + (t : ℂ) * (v : ℂ)‖ < 1 := by
  have hne : ‖(v : ℂ) - (u : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr
    (fun h ↦ huv (Subtype.ext h.symm)))
  have hpos : 0 < t * (1 - t) * ‖(v : ℂ) - (u : ℂ)‖ ^ 2 :=
    mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (sq_pos_of_ne_zero hne)
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith [klein_chord_norm_sq u v t])

private lemma collinear_affine_eq {u v k : ℂ} (huv : v - u ≠ 0)
    (him : (conj (v - u) * (k - u)).im = 0) :
    let t : ℝ := (conj (v - u) * (k - u)).re / ‖v - u‖ ^ 2
    k = ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v := by
  intro t
  set w : ℂ := conj (v - u) * (k - u)
  have hw : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simpa [w] using him)
  have hvu_norm : 0 < ‖v - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr huv)
  have hmul : conj (v - u) * (v - u) = ((‖v - u‖ ^ 2 : ℝ) : ℂ) := by
    rw [conj_mul']; push_cast; rfl
  have hc_ne : conj (v - u) ≠ 0 := star_ne_zero.mpr huv
  apply mul_left_cancel₀ hc_ne
  have htk : conj (v - u) * (((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v - u) = ((w.re : ℝ) : ℂ) := by
    have hdiff : ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v - u = (t : ℂ) * (v - u) := by
      push_cast; ring
    have ht_c : (t : ℂ) = ((w.re : ℝ) : ℂ) / ((‖v - u‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [t, w]; push_cast; rfl
    rw [hdiff, mul_left_comm, hmul, ht_c, div_mul_cancel₀ _ (by exact_mod_cast hvu_norm.ne')]
  linear_combination hw - htk

/-- Exact Beltrami–Klein chord parameterization of `poincareGeodesic u v`: for `u ≠ v`, a point
`z : PoincareDisc` lies on `poincareGeodesic u v` iff its Klein coordinate
`2 z / (1 + ‖z‖²)` lies on the open Euclidean chord `{(1 - t) u + t v | t ∈ (0, 1)}`. -/
theorem mem_poincareGeodesic_iff_exists_klein {u v : Circle} (huv : u ≠ v) (z : PoincareDisc) :
    z ∈ poincareGeodesic u v ↔
      ∃ t ∈ Ioo (0 : ℝ) 1,
        2 * (z.toUnitDisc : ℂ) / ((1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ) =
          ((1 - t : ℝ) : ℂ) * (u : ℂ) + (t : ℂ) * (v : ℂ) := by
  set k : ℂ := 2 * (z.toUnitDisc : ℂ) / ((1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ)
  have hd_pos : 0 < 1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 := by positivity
  have hdc : ((1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hk_norm : ‖k‖ < 1 := by
    rw [norm_div, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg hd_pos.le,
      div_lt_one hd_pos]
    nlinarith [sq_nonneg (1 - ‖(z.toUnitDisc : ℂ)‖), z.toUnitDisc.norm_lt_one]
  have heq_im : (conj ((v : ℂ) - (u : ℂ)) *
      (2 * (z.toUnitDisc : ℂ) - ((1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ) * (u : ℂ))).im =
      (1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2) * (conj ((v : ℂ) - (u : ℂ)) * (k - (u : ℂ))).im := by
    have hlin : 2 * (z.toUnitDisc : ℂ) - ((1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ) * (u : ℂ) =
        ((1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ) * (k - (u : ℂ)) := by
      dsimp [k]; field_simp [hdc]
    rw [hlin, mul_left_comm, im_ofReal_mul']
  rw [mem_poincareGeodesic_iff, and_iff_right huv, heq_im, mul_eq_zero, or_iff_right hd_pos.ne']
  constructor
  · intro him
    have hvu : (v : ℂ) - (u : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ huv (Subtype.ext h.symm)
    have hvu_norm : 0 < ‖(v : ℂ) - (u : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvu)
    have hk_eq := collinear_affine_eq hvu him
    set t : ℝ := (conj ((v : ℂ) - (u : ℂ)) * (k - (u : ℂ))).re / ‖(v : ℂ) - (u : ℂ)‖ ^ 2
    refine ⟨t, ?_, hk_eq⟩
    have hid : ‖k‖ ^ 2 = 1 - t * (1 - t) * ‖(v : ℂ) - (u : ℂ)‖ ^ 2 := by
      rw [hk_eq, klein_chord_norm_sq]
    have hprod_pos : 0 < t * (1 - t) := by
      have hk2 : ‖k‖ ^ 2 < 1 := by nlinarith [norm_nonneg k]
      by_contra hle; push Not at hle
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hvu_norm.le]
    rcases mul_pos_iff.mp hprod_pos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · linarith
  · rintro ⟨t, _, hk_eq⟩
    rw [hk_eq, show ((1 - t : ℝ) : ℂ) * (u : ℂ) + (t : ℂ) * (v : ℂ) - (u : ℂ) =
      (t : ℂ) * ((v : ℂ) - (u : ℂ)) by push_cast; ring, mul_left_comm, im_ofReal_mul',
      conj_mul', ← ofReal_pow, ofReal_im, mul_zero]

/-- Every pair of distinct ideal endpoints determines a nonempty Poincaré geodesic. -/
theorem poincareGeodesic_nonempty_of_ne {u v : Circle} (huv : u ≠ v) :
    (poincareGeodesic u v).Nonempty := by
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let z := invKleinPoint (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * (u : ℂ) + ((1 / 2 : ℝ) : ℂ) * (v : ℂ))
    (klein_chord_norm_lt_one huv ht)
  exact ⟨z, (mem_poincareGeodesic_iff_exists_klein huv z).mpr
    ⟨1 / 2, ht, two_mul_invKleinPoint_div _⟩⟩

private lemma norm_one_sub_conj_sq_sub (c : ℂ) (u : Circle) :
    ‖(1 : ℂ) - conj c * (u : ℂ)‖ ^ 2 - (1 - ‖c‖ ^ 2) =
      2 * (‖c‖ ^ 2 - (conj c * (u : ℂ)).re) := by
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im,
    one_re, one_im]
  linear_combination (c.re * c.re + c.im * c.im) * circle_re_sq_add_im_sq u

private lemma fordBall_iff_re_gt {h : PoincareDisc ≃ᵢ PoincareDisc}
    (hh : h origin ≠ origin) (u : Circle) :
    (u : ℂ) ∈ ball (fordCenter h) (fordRadius h) ↔
      ‖((h origin).toUnitDisc : ℂ)‖ ^ 2 < (conj ((h origin).toUnitDisc : ℂ) * (u : ℂ)).re := by
  rw [mem_fordBall_iff_norm_one_sub hh, ← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (one_sub_sq_norm_pos_of_norm_lt_one (h origin).toUnitDisc.norm_lt_one).le]
  have hid := norm_one_sub_conj_sq_sub ((h origin).toUnitDisc : ℂ) u
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

private lemma fordBoundaryArc_iff_re_ge {h : PoincareDisc ≃ᵢ PoincareDisc}
    (hh : h origin ≠ origin) (u : Circle) :
    u ∈ fordBoundaryArc h ↔
      ‖((h origin).toUnitDisc : ℂ)‖ ^ 2 ≤ (conj ((h origin).toUnitDisc : ℂ) * (u : ℂ)).re := by
  rw [mem_fordBoundaryArc, mem_fordClosedDisk_iff_norm_one_sub hh,
    ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (one_sub_sq_norm_pos_of_norm_lt_one (h origin).toUnitDisc.norm_lt_one).le]
  have hid := norm_one_sub_conj_sq_sub ((h origin).toUnitDisc : ℂ) u
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

private lemma openBisectorHalfSpace_iff_klein_re {h : PoincareDisc ≃ᵢ PoincareDisc}
    (z : PoincareDisc) :
    z ∈ openBisectorHalfSpace h ↔
      ‖((h origin).toUnitDisc : ℂ)‖ ^ 2 <
        (conj ((h origin).toUnitDisc : ℂ) *
          (2 * (z.toUnitDisc : ℂ) / ((1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ))).re := by
  have hd : 0 < 1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 := by positivity
  have h1 : (conj ((h origin).toUnitDisc : ℂ) * (2 * (z.toUnitDisc : ℂ))).re =
      2 * (conj ((h origin).toUnitDisc : ℂ) * (z.toUnitDisc : ℂ)).re := by simp [mul_re]; ring
  rw [mem_openBisectorHalfSpace_iff_euclidean, ← mul_div_assoc, div_ofReal_re, lt_div_iff₀ hd, h1]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

private lemma bisectorHalfSpace_iff_klein_re {h : PoincareDisc ≃ᵢ PoincareDisc}
    (z : PoincareDisc) :
    z ∈ bisectorHalfSpace h ↔
      ‖((h origin).toUnitDisc : ℂ)‖ ^ 2 ≤
        (conj ((h origin).toUnitDisc : ℂ) *
          (2 * (z.toUnitDisc : ℂ) / ((1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ))).re := by
  have hd : 0 < 1 + ‖(z.toUnitDisc : ℂ)‖ ^ 2 := by positivity
  have h1 : (conj ((h origin).toUnitDisc : ℂ) * (2 * (z.toUnitDisc : ℂ))).re =
      2 * (conj ((h origin).toUnitDisc : ℂ) * (z.toUnitDisc : ℂ)).re := by simp [mul_re]; ring
  rw [mem_bisectorHalfSpace_iff_euclidean, ← mul_div_assoc, div_ofReal_re, le_div_iff₀ hd, h1]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

end PoincareGeodesicAPI

section TileCrossing
variable {a b : PoincareDisc ≃ᵢ PoincareDisc}

private lemma bowenSeriesMap_mem_openFordBall (h : IsSchottkyPair a b)
    (w : InfiniteReducedWord (Fin 2)) :
    (h.bowenSeriesMap w : ℂ) ∈ ball (fordCenter (genEquiv a b (w 0)))
      (fordRadius (genEquiv a b (w 0))) := by
  have h0_ne := h.genEquiv_origin_ne (w 0)
  have hs0_ne := (symm_origin_ne_iff (genEquiv a b (w 0))).mpr h0_ne
  have hcoe : (h.bowenSeriesMap w : ℂ) =
      moebiusExtend (genEquiv a b (w 0)) (h.bowenSeriesMap (tailWord w) : ℂ) := by
    have hcw := h.bowenSeriesMap_consWord (w 0) (tailWord w) (w.reduced 0)
    rw [consWord_tailWord] at hcw; exact congrArg Subtype.val hcw
  have hne : tailWord w 0 ≠ FreeGroup.SignedGen.bar (w 0) := w.reduced 0
  have hnot_closed : (h.bowenSeriesMap (tailWord w) : ℂ) ∉
      fordClosedDisk (genEquiv a b (w 0)).symm := fun hmem ↦
    disjoint_left.mp (h.disjoint_fordClosedDisk hne)
      ⟨mem_fordBoundaryArc.mp (h.bowenSeriesMap_mem_fordBoundaryArc (tailWord w)),
        circle_mem_closedBall _⟩
      ⟨by rwa [genEquiv_bar], circle_mem_closedBall _⟩
  rw [mem_fordClosedDisk_iff_norm_one_sub hs0_ne, not_le] at hnot_closed
  have hnorm_eq : ‖((genEquiv a b (w 0) origin).toUnitDisc : ℂ)‖ =
      ‖(((genEquiv a b (w 0)).symm origin).toUnitDisc : ℂ)‖ := by
    obtain ⟨u, c, heq⟩ := isHolomorphicAuto_def _ |>.mp (h.isHolomorphicAuto_genEquiv (w 0))
    rw [heq]; simp [Complex.UnitDisc.coe_circle_smul, Circle.norm_coe]
  have hd := one_sub_sq_norm_pos_of_norm_lt_one
    ((genEquiv a b (w 0)).symm origin).toUnitDisc.norm_lt_one
  have hs := Real.sqrt_pos.mpr hd
  have hrec := norm_one_sub_conj_moebiusExtend_mul (h.isHolomorphicAuto_genEquiv (w 0))
    (circle_mem_closedBall (h.bowenSeriesMap (tailWord w)))
  rw [mem_fordBall_iff_norm_one_sub h0_ne, hcoe, hnorm_eq,
    eq_div_of_mul_eq (lt_trans hs hnot_closed).ne' hrec]
  exact (div_lt_div_of_pos_left hd hs hnot_closed).trans_eq
    ((div_eq_iff hs.ne').mpr (Real.mul_self_sqrt hd.le).symm)

private lemma bowenSeriesMap_re_lt_of_ne (h : IsSchottkyPair a b) {e : Fin 2 × Bool}
    {w : InfiniteReducedWord (Fin 2)} (hne : e ≠ w 0) :
    (conj ((genEquiv a b e origin).toUnitDisc : ℂ) * (h.bowenSeriesMap w : ℂ)).re <
      ‖((genEquiv a b e origin).toUnitDisc : ℂ)‖ ^ 2 := by
  by_contra hge; push Not at hge
  exact disjoint_left.mp (h.disjoint_fordClosedDisk hne)
    ⟨mem_fordBoundaryArc.mp ((fordBoundaryArc_iff_re_ge (h.genEquiv_origin_ne e) _).mpr hge),
      circle_mem_closedBall _⟩
    ⟨mem_fordBoundaryArc.mp (h.bowenSeriesMap_mem_fordBoundaryArc w), circle_mem_closedBall _⟩

/-- **Sharp origin-tile crossing theorem**: for distinct limit-set endpoints `u ≠ v` in
`limitSet a b`, the geodesic `poincareGeodesic u v` intersects `fundamentalDomain a b` if and only
if the initial letters of their Bowen–Series codings differ (`w_u 0 ≠ w_v 0`). -/
theorem IsSchottkyPair.poincareGeodesic_inter_fundamentalDomain_nonempty_iff
    (h : IsSchottkyPair a b) {u v : limitSet a b} (huv : u ≠ v) :
    (poincareGeodesic (u : Circle) (v : Circle) ∩ fundamentalDomain a b).Nonempty ↔
      (h.bowenSeriesEquiv.symm u) 0 ≠ (h.bowenSeriesEquiv.symm v) 0 := by
  set wu := h.bowenSeriesEquiv.symm u; set wv := h.bowenSeriesEquiv.symm v
  have hu_eq : (u : Circle) = h.bowenSeriesMap wu := (h.bowenSeriesMap_bowenSeriesEquiv_symm u).symm
  have hv_eq : (v : Circle) = h.bowenSeriesMap wv := (h.bowenSeriesMap_bowenSeriesEquiv_symm v).symm
  have huv_c : (u : Circle) ≠ (v : Circle) := Subtype.coe_injective.ne huv
  constructor
  · rintro ⟨z, hz_geo, hz_fund⟩ h0_eq
    obtain ⟨t, ht, hk⟩ := (mem_poincareGeodesic_iff_exists_klein huv_c z).mp hz_geo
    have hbu := hu_eq ▸ (fordBall_iff_re_gt (h.genEquiv_origin_ne (wu 0)) _).mp
      (bowenSeriesMap_mem_openFordBall h wu)
    have hbv := hv_eq ▸ h0_eq ▸ (fordBall_iff_re_gt (h.genEquiv_origin_ne (wv 0)) _).mp
      (bowenSeriesMap_mem_openFordBall h wv)
    refine mem_fundamentalDomain_iff.mp hz_fund (wu 0) ?_
    rw [openBisectorHalfSpace_iff_klein_re, hk, conj_re_affine]; nlinarith [ht.1, ht.2]
  · intro h0_ne
    set e₁ := wu 0; set c₁ : ℂ := ((genEquiv a b e₁ origin).toUnitDisc : ℂ)
    have ha0 : ‖c₁‖ ^ 2 < (conj c₁ * ((u : Circle) : ℂ)).re := hu_eq ▸
      (fordBall_iff_re_gt (h.genEquiv_origin_ne e₁) _).mp (bowenSeriesMap_mem_openFordBall h wu)
    have ha1 : (conj c₁ * ((v : Circle) : ℂ)).re < ‖c₁‖ ^ 2 :=
      hv_eq ▸ bowenSeriesMap_re_lt_of_ne h h0_ne
    set r₀ : ℝ := (conj c₁ * ((u : Circle) : ℂ)).re - ‖c₁‖ ^ 2
    set r₁ : ℝ := ‖c₁‖ ^ 2 - (conj c₁ * ((v : Circle) : ℂ)).re
    have hr₀ : 0 < r₀ := sub_pos.mpr ha0; have hr₁ : 0 < r₁ := sub_pos.mpr ha1
    set t₁ : ℝ := r₀ / (r₀ + r₁)
    have ht₁ : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hr₀ (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩
    let k₁ : ℂ := ((1 - t₁ : ℝ) : ℂ) * ((u : Circle) : ℂ) + (t₁ : ℂ) * ((v : Circle) : ℂ)
    let z₁ : PoincareDisc := invKleinPoint k₁ (klein_chord_norm_lt_one huv_c ht₁)
    have hk₁ : 2 * (z₁.toUnitDisc : ℂ) / ((1 + ‖(z₁.toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ) = k₁ :=
      two_mul_invKleinPoint_div (klein_chord_norm_lt_one huv_c ht₁)
    have hre_eq : (conj c₁ * k₁).re = ‖c₁‖ ^ 2 := by
      dsimp only [k₁]; rw [conj_re_affine]; dsimp only [t₁, r₀, r₁]
      field_simp [show r₀ + r₁ ≠ 0 by linarith]; ring
    have hz₁_bis : z₁ ∈ bisectorHalfSpace (genEquiv a b e₁) := by
      rw [bisectorHalfSpace_iff_klein_re, hk₁]; exact le_of_eq hre_eq.symm
    refine ⟨z₁, (mem_poincareGeodesic_iff_exists_klein huv_c z₁).mpr ⟨t₁, ht₁, hk₁⟩,
      mem_fundamentalDomain_iff.mpr fun e he ↦ ?_⟩
    by_cases hee : e = e₁
    · subst hee; rw [openBisectorHalfSpace_iff_klein_re, hk₁] at he; linarith
    · exact disjoint_left.mp (h.disjoint_bisectorHalfSpace hee)
        (openBisectorHalfSpace_subset_bisectorHalfSpace _ he) hz₁_bis

/-- Sharpness witness for the origin-crossing criterion: on every rank-2 Schottky pair, there
exist distinct limit-set endpoints `u ≠ v` whose geodesic intersects `fundamentalDomain a b` while
the forward coding satisfies `(bowenSeriesEquiv.symm v) 0 = (bowenSeriesEquiv.symm v) 1`. -/
theorem IsSchottkyPair.exists_poincareGeodesic_inter_fundamentalDomain_eq_one
    (h : IsSchottkyPair a b) :
    ∃ u v : limitSet a b, u ≠ v ∧
      (poincareGeodesic (u : Circle) (v : Circle) ∩ fundamentalDomain a b).Nonempty ∧
      (h.bowenSeriesEquiv.symm v) 0 = (h.bowenSeriesEquiv.symm v) 1 := by
  let wu : InfiniteReducedWord (Fin 2) := ⟨fun _ ↦ genABar, fun _ ↦ by decide⟩
  let wv : InfiniteReducedWord (Fin 2) := ⟨fun _ ↦ genA, fun _ ↦ by decide⟩
  have hne : h.bowenSeriesEquiv wu ≠ h.bowenSeriesEquiv wv := fun heq ↦ by
    have := congrArg (· 0) (h.bowenSeriesEquiv.injective heq); simp [wu, wv] at this
  exact ⟨h.bowenSeriesEquiv wu, h.bowenSeriesEquiv wv, hne,
    (h.poincareGeodesic_inter_fundamentalDomain_nonempty_iff hne).mpr (by simp [wu, wv]),
    by simp [wv]⟩

private lemma poincareGeodesic_endpoints_subset {u₁ v₁ u₂ v₂ : Circle} (h₁ : u₁ ≠ v₁)
    (hsub : poincareGeodesic u₁ v₁ ⊆ poincareGeodesic u₂ v₂) : u₁ = u₂ ∨ u₁ = v₂ := by
  have h₂ : u₂ ≠ v₂ := by
    obtain ⟨z, hz⟩ := poincareGeodesic_nonempty_of_ne h₁
    exact (mem_poincareGeodesic_iff.mp (hsub hz)).1
  have hmem_s : ∀ n : ℕ, ∃ s ∈ Ioo (0 : ℝ) 1,
      ((1 - (1 / ((n : ℝ) + 2)) : ℝ) : ℂ) * (u₁ : ℂ) +
        ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * (v₁ : ℂ) =
        ((1 - s : ℝ) : ℂ) * (u₂ : ℂ) + (s : ℂ) * (v₂ : ℂ) := fun n ↦ by
    set tn : ℝ := 1 / ((n : ℝ) + 2)
    have htn : tn ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    let z := invKleinPoint (((1 - tn : ℝ) : ℂ) * (u₁ : ℂ) + (tn : ℂ) * (v₁ : ℂ))
      (klein_chord_norm_lt_one h₁ htn)
    obtain ⟨s, hs, hks⟩ := (mem_poincareGeodesic_iff_exists_klein h₂ z).mp
      (hsub ((mem_poincareGeodesic_iff_exists_klein h₁ z).mpr
        ⟨tn, htn, two_mul_invKleinPoint_div _⟩))
    exact ⟨s, hs, (two_mul_invKleinPoint_div _).symm.trans hks⟩
  choose s hs hseq using hmem_s
  obtain ⟨s₀, hs₀, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_Icc.tendsto_subseq fun n ↦ Ioo_subset_Icc_self (hs n)
  have htn_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
  have hlhs : Tendsto (fun k : ℕ ↦
      ((1 - (1 / ((φ k : ℝ) + 2)) : ℝ) : ℂ) * (u₁ : ℂ) +
        ((1 / ((φ k : ℝ) + 2) : ℝ) : ℂ) * (v₁ : ℂ)) atTop (𝓝 (u₁ : ℂ)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub htn_zero).ofReal.mul_const (u₁ : ℂ)
    simpa using h1.add (htn_zero.ofReal.mul_const (v₁ : ℂ))
  have hrhs : Tendsto (fun k : ℕ ↦
      ((1 - s (φ k) : ℝ) : ℂ) * (u₂ : ℂ) + ((s (φ k) : ℝ) : ℂ) * (v₂ : ℂ)) atTop
      (𝓝 (((1 - s₀ : ℝ) : ℂ) * (u₂ : ℂ) + (s₀ : ℂ) * (v₂ : ℂ))) :=
    (((tendsto_const_nhds.sub hφ_tend).ofReal).mul_const (u₂ : ℂ)).add
      ((hφ_tend.ofReal).mul_const (v₂ : ℂ))
  have hlim : (u₁ : ℂ) = ((1 - s₀ : ℝ) : ℂ) * (u₂ : ℂ) + (s₀ : ℂ) * (v₂ : ℂ) :=
    tendsto_nhds_unique hlhs (hrhs.congr fun k ↦ (hseq (φ k)).symm)
  rcases eq_or_lt_of_le hs₀.1 with rfl | hs0_pos
  · exact Or.inl (Subtype.ext (by simpa using hlim))
  · rcases eq_or_lt_of_le hs₀.2 with rfl | hs0_lt
    · exact Or.inr (Subtype.ext (by simpa using hlim))
    · have hlt := klein_chord_norm_lt_one h₂ ⟨hs0_pos, hs0_lt⟩
      rw [← hlim, Circle.norm_coe] at hlt; exact (lt_irrefl _ hlt).elim

/-- Two complete Poincaré geodesics coincide if and only if they share the same unordered pair of
ideal endpoints. -/
theorem poincareGeodesic_eq_iff {u₁ v₁ u₂ v₂ : Circle} (h₁ : u₁ ≠ v₁) :
    poincareGeodesic u₁ v₁ = poincareGeodesic u₂ v₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ by rw [h1, h2])
    (fun ⟨h1, h2⟩ ↦ by rw [h1, h2, poincareGeodesic_symm])⟩
  rcases poincareGeodesic_endpoints_subset h₁ heq.subset with rfl | rfl <;>
    rcases poincareGeodesic_endpoints_subset h₁.symm
      ((poincareGeodesic_symm v₁ u₁).trans heq).subset with rfl | rfl
  · exact absurd rfl h₁
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl h₁

/-- Bi-infinite reduced word coding `splice (bowenSeriesEquiv.symm u) (bowenSeriesEquiv.symm v) _`
of an oriented geodesic with limit-set endpoints `u, v` intersecting `fundamentalDomain a b`. -/
noncomputable def geodesicCoding (h : IsSchottkyPair a b) {u v : limitSet a b}
    (huv : u ≠ v)
    (hcross : (poincareGeodesic (u : Circle) (v : Circle) ∩ fundamentalDomain a b).Nonempty) :
    BiInfiniteReducedWord (Fin 2) :=
  splice (h.bowenSeriesEquiv.symm u) (h.bowenSeriesEquiv.symm v)
    ((h.poincareGeodesic_inter_fundamentalDomain_nonempty_iff huv).mp hcross)

@[simp, grind =] lemma posRay_geodesicCoding (h : IsSchottkyPair a b) {u v : limitSet a b}
    (huv : u ≠ v)
    (hcross : (poincareGeodesic (u : Circle) (v : Circle) ∩ fundamentalDomain a b).Nonempty) :
    posRay (geodesicCoding h huv hcross) = h.bowenSeriesEquiv.symm v := posRay_splice _ _ _

@[simp, grind =] lemma negRay_geodesicCoding (h : IsSchottkyPair a b) {u v : limitSet a b}
    (huv : u ≠ v)
    (hcross : (poincareGeodesic (u : Circle) (v : Circle) ∩ fundamentalDomain a b).Nonempty) :
    negRay (geodesicCoding h huv hcross) = h.bowenSeriesEquiv.symm u := negRay_splice _ _ _

private lemma biInfiniteReducedWord_eq_of_rays {α : Type*} {U V : BiInfiniteReducedWord α}
    (hneg : negRay U = negRay V) (hpos : posRay U = posRay V) : U = V := by
  exact BiInfiniteReducedWord.ext fun n ↦ by
    cases n with
    | ofNat k =>
      have := congrArg (· k) hpos; simpa [posRay_apply] using this
    | negSucc k =>
      have h1 := congrArg FreeGroup.SignedGen.bar (congrArg (· k) hneg)
      simpa [negRay_apply, FreeGroup.SignedGen.bar_bar,
        show -1 - (k : ℤ) = Int.negSucc k by omega] using h1

/-- Reversing the orientation of a geodesic intersecting `fundamentalDomain a b` reverses its
bi-infinite coding via `revBi`. -/
theorem geodesicCoding_symm (h : IsSchottkyPair a b) {u v : limitSet a b} (huv : u ≠ v)
    (hcross : (poincareGeodesic (u : Circle) (v : Circle) ∩ fundamentalDomain a b).Nonempty) :
    geodesicCoding h huv.symm (by rwa [poincareGeodesic_symm]) =
      revBi (geodesicCoding h huv hcross) :=
  biInfiniteReducedWord_eq_of_rays (by simp) (by simp)

/-- Bi-infinite sequence of tile elements `g_n ∈ FreeGroup α` along a bi-infinite reduced word `W`,
satisfying `g_0 = 1` and `g_{n+1} = g_n * FreeGroup.mk [W n]`. -/
def tilePrefixElem {α : Type*} (W : BiInfiniteReducedWord α) : ℤ → FreeGroup α
  | (n : ℕ) => prefixElem (posRay W) n
  | Int.negSucc n => prefixElem (negRay W) (n + 1)

section TilePrefixAPI
variable {α : Type*} (W : BiInfiniteReducedWord α)
@[simp, grind =] lemma tilePrefixElem_zero : tilePrefixElem W 0 = 1 := by rfl

@[simp] lemma tilePrefixElem_natCast (n : ℕ) :
    tilePrefixElem W (n : ℤ) = prefixElem (posRay W) n := by rfl

@[simp] lemma tilePrefixElem_neg_natCast (n : ℕ) :
    tilePrefixElem W (-(n : ℤ)) = prefixElem (negRay W) n := by cases n <;> rfl

private lemma mk_singleton_bar (e : α × Bool) :
    FreeGroup.mk [FreeGroup.SignedGen.bar e] = (FreeGroup.mk [e])⁻¹ := by rw [← mk_invWord]; rfl

@[simp, grind =] lemma tilePrefixElem_add_one (n : ℤ) :
    tilePrefixElem W (n + 1) = tilePrefixElem W n * FreeGroup.mk [W n] := by
  cases n with
  | ofNat m => exact prefixElem_succ (posRay W) m
  | negSucc m =>
    cases m with
    | zero =>
      change (1 : FreeGroup α) = prefixElem (negRay W) 1 * FreeGroup.mk [W (-1)]
      rw [prefixElem_succ, prefixElem_zero, one_mul, negRay_apply, Nat.cast_zero, sub_zero,
        mk_singleton_bar, inv_mul_cancel]
    | succ k =>
      change prefixElem (negRay W) (k + 1) =
        prefixElem (negRay W) (k + 2) * FreeGroup.mk [W (Int.negSucc (k + 1))]
      rw [prefixElem_succ (negRay W) (k + 1), negRay_apply,
        show (-1 - ((k + 1 : ℕ) : ℤ)) = Int.negSucc (k + 1) by omega, mk_singleton_bar,
        inv_mul_cancel_right]

lemma tilePrefixElem_sub_one (n : ℤ) :
    tilePrefixElem W (n - 1) = tilePrefixElem W n * (FreeGroup.mk [W (n - 1)])⁻¹ := by
  have h1 := tilePrefixElem_add_one W (n - 1); rw [sub_add_cancel] at h1
  rw [h1, mul_inv_cancel_right]

lemma tilePrefixElem_add (p q : ℤ) :
    tilePrefixElem W (p + q) = tilePrefixElem W p * tilePrefixElem (shiftInt p W) q := by
  induction q using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, tilePrefixElem_add_one, ih, tilePrefixElem_add_one, shiftInt_apply,
      add_comm (m : ℤ) p, mul_assoc]
  | pred m ih =>
    rw [show p + (-↑m - 1) = (p + -↑m) - 1 by omega, tilePrefixElem_sub_one, ih,
      tilePrefixElem_sub_one (shiftInt p W) (-↑m), shiftInt_apply,
      show -↑m - 1 + p = p + -↑m - 1 by omega, mul_assoc]
end TilePrefixAPI

private def pushLetter {α : Type*} [DecidableEq α] (e : α × Bool)
    (w : InfiniteReducedWord α) : InfiniteReducedWord α :=
  if h : w 0 = FreeGroup.SignedGen.bar e then tailWord w else consWord e w h

private lemma bowenSeriesMap_pushLetter (h : IsSchottkyPair a b) (e : Fin 2 × Bool)
    (w : InfiniteReducedWord (Fin 2)) :
    boundaryMap (genEquiv a b e) (h.isHolomorphicAuto_genEquiv e) (h.bowenSeriesMap w) =
      h.bowenSeriesMap (pushLetter e w) := by
  dsimp only [pushLetter]
  split_ifs with heq
  · apply Subtype.ext
    have hcw := congrArg Subtype.val (h.bowenSeriesMap_consWord (w 0) (tailWord w) (w.reduced 0))
    rw [consWord_tailWord, coe_boundaryMap, heq, genEquiv_bar] at hcw
    rw [coe_boundaryMap, hcw, moebiusExtend_apply_symm (h.isHolomorphicAuto_genEquiv e)
      (circle_mem_closedBall _)]
  · exact (h.bowenSeriesMap_consWord e w heq).symm

private lemma boundaryMap_schottkyHom_mul (h : IsSchottkyPair a b) (g₁ g₂ : FreeGroup (Fin 2))
    (u : Circle) :
    boundaryMap (schottkyHom a b (g₁ * g₂)) (h.isHolomorphicAuto_schottkyHom (g₁ * g₂)) u =
      boundaryMap (schottkyHom a b g₁) (h.isHolomorphicAuto_schottkyHom g₁)
        (boundaryMap (schottkyHom a b g₂) (h.isHolomorphicAuto_schottkyHom g₂) u) :=
  Subtype.ext <| by
    simp only [coe_boundaryMap, map_mul]
    exact moebiusExtend_mul (h.isHolomorphicAuto_schottkyHom g₁)
      (h.isHolomorphicAuto_schottkyHom g₂) (circle_mem_closedBall u)

private lemma boundaryMap_schottkyHom_bowenSeriesMap (h : IsSchottkyPair a b)
    (g : FreeGroup (Fin 2)) (w : InfiniteReducedWord (Fin 2)) :
    boundaryMap (schottkyHom a b g) (h.isHolomorphicAuto_schottkyHom g) (h.bowenSeriesMap w) =
      h.bowenSeriesMap (g.toWord.foldr pushLetter w) := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := g)]
  induction g.toWord with
  | nil => exact Subtype.ext (by change moebiusExtend (schottkyHom a b 1) _ = _; simp)
  | cons e rest ih =>
    have hmul : boundaryMap (schottkyHom a b (FreeGroup.mk (e :: rest)))
        (h.isHolomorphicAuto_schottkyHom _) (h.bowenSeriesMap w) =
        boundaryMap (genEquiv a b e) (h.isHolomorphicAuto_genEquiv e)
          (boundaryMap (schottkyHom a b (FreeGroup.mk rest))
            (h.isHolomorphicAuto_schottkyHom _) (h.bowenSeriesMap w)) :=
      Subtype.ext <| by
        simp only [coe_boundaryMap, schottkyHom_mk_cons]
        exact moebiusExtend_mul (h.isHolomorphicAuto_genEquiv e)
          (h.isHolomorphicAuto_schottkyHom _) (circle_mem_closedBall _)
    rw [hmul, ih, List.foldr_cons, bowenSeriesMap_pushLetter]

/-- The Schottky boundary action preserves `limitSet a b`. -/
theorem IsSchottkyPair.boundaryMap_mem_limitSet (h : IsSchottkyPair a b) (g : FreeGroup (Fin 2))
    {u : Circle} (hu : u ∈ limitSet a b) :
    boundaryMap (schottkyHom a b g) (h.isHolomorphicAuto_schottkyHom g) u ∈ limitSet a b := by
  obtain ⟨w, rfl⟩ := h.bowenSeriesMap_surjective_limitSet hu
  rw [boundaryMap_schottkyHom_bowenSeriesMap]; exact h.bowenSeriesMap_mem_limitSet _

private lemma boundaryMap_inv_tilePrefixElem_posRay (h : IsSchottkyPair a b)
    (W : BiInfiniteReducedWord (Fin 2)) (n : ℤ) :
    boundaryMap (schottkyHom a b (tilePrefixElem W n)⁻¹)
      (h.isHolomorphicAuto_schottkyHom _) (h.bowenSeriesMap (posRay W)) =
      h.bowenSeriesMap (posRay (shiftInt n W)) := by
  induction n using Int.induction_on with
  | zero => apply Subtype.ext; simp [map_one]
  | succ m ih =>
    have hinv : (tilePrefixElem W (m + 1))⁻¹ =
        FreeGroup.mk [FreeGroup.SignedGen.bar (W m)] * (tilePrefixElem W m)⁻¹ := by
      rw [tilePrefixElem_add_one, mul_inv_rev, ← mk_singleton_bar]
    have hstep : boundaryMap (schottkyHom a b (tilePrefixElem W (m + 1))⁻¹)
        (h.isHolomorphicAuto_schottkyHom _) (h.bowenSeriesMap (posRay W)) =
        boundaryMap (genEquiv a b (FreeGroup.SignedGen.bar (W m)))
          (h.isHolomorphicAuto_genEquiv _)
          (boundaryMap (schottkyHom a b (tilePrefixElem W m)⁻¹)
            (h.isHolomorphicAuto_schottkyHom _) (h.bowenSeriesMap (posRay W))) := by
      have hm := boundaryMap_schottkyHom_mul h (FreeGroup.mk [FreeGroup.SignedGen.bar (W m)])
        (tilePrefixElem W m)⁻¹ (h.bowenSeriesMap (posRay W))
      rw [← hinv] at hm; exact hm.trans (Subtype.ext (by simp [schottkyHom_mk_singleton]))
    rw [hstep, ih, bowenSeriesMap_pushLetter]; congr 1
    rw [pushLetter,
      dite_eq_left (by simp [posRay_apply, shiftInt_apply, FreeGroup.SignedGen.bar_bar])]
    exact InfiniteReducedWord.ext fun k ↦ by
      simp only [tailWord, posRay_apply, shiftInt_apply]; exact congrArg W (by omega)
  | pred m ih =>
    have hinv : (tilePrefixElem W (-↑m - 1))⁻¹ =
        FreeGroup.mk [W (-↑m - 1)] * (tilePrefixElem W (-↑m))⁻¹ := by
      rw [tilePrefixElem_sub_one, mul_inv_rev, inv_inv]
    have hstep : boundaryMap (schottkyHom a b (tilePrefixElem W (-↑m - 1))⁻¹)
        (h.isHolomorphicAuto_schottkyHom _) (h.bowenSeriesMap (posRay W)) =
        boundaryMap (genEquiv a b (W (-↑m - 1))) (h.isHolomorphicAuto_genEquiv _)
          (boundaryMap (schottkyHom a b (tilePrefixElem W (-↑m))⁻¹)
            (h.isHolomorphicAuto_schottkyHom _) (h.bowenSeriesMap (posRay W))) := by
      have hm := boundaryMap_schottkyHom_mul h (FreeGroup.mk [W (-↑m - 1)])
        (tilePrefixElem W (-↑m))⁻¹ (h.bowenSeriesMap (posRay W))
      rw [← hinv] at hm; exact hm.trans (Subtype.ext (by simp [schottkyHom_mk_singleton]))
    rw [hstep, ih, bowenSeriesMap_pushLetter]; congr 1
    have hne : posRay (shiftInt (-↑m) W) 0 ≠ FreeGroup.SignedGen.bar (W (-↑m - 1)) := by
      simpa [posRay_apply, shiftInt_apply, show (-↑m - 1 : ℤ) + 1 = -↑m by omega]
        using W.reduced (-↑m - 1)
    rw [pushLetter, dite_eq_right hne]
    exact InfiniteReducedWord.ext fun | 0 => by simp | j + 1 => congrArg W (by omega)

private lemma tilePrefixElem_revBi (W : BiInfiniteReducedWord (Fin 2)) (n : ℤ) :
    tilePrefixElem (revBi W) (-n) = tilePrefixElem W n := by
  cases n with
  | ofNat m =>
    change tilePrefixElem (revBi W) (-(m : ℤ)) = tilePrefixElem W (m : ℤ)
    rw [tilePrefixElem_neg_natCast, negRay_revBi, tilePrefixElem_natCast]
  | negSucc m =>
    rw [show -(Int.negSucc m) = ((m + 1 : ℕ) : ℤ) by omega, tilePrefixElem_natCast,
      posRay_revBi]; rfl

private lemma boundaryMap_inv_tilePrefixElem_negRay (h : IsSchottkyPair a b)
    (W : BiInfiniteReducedWord (Fin 2)) (n : ℤ) :
    boundaryMap (schottkyHom a b (tilePrefixElem W n)⁻¹)
      (h.isHolomorphicAuto_schottkyHom _) (h.bowenSeriesMap (negRay W)) =
      h.bowenSeriesMap (negRay (shiftInt n W)) := by
  have h1 := boundaryMap_inv_tilePrefixElem_posRay h (revBi W) (-n)
  rw [tilePrefixElem_revBi, posRay_revBi, ← revBi_shiftInt, posRay_revBi] at h1; exact h1

private lemma image_inv_tilePrefixElem_poincareGeodesic (h : IsSchottkyPair a b)
    (W : BiInfiniteReducedWord (Fin 2)) (n : ℤ) :
    schottkyHom a b (tilePrefixElem W n)⁻¹ ''
        poincareGeodesic (h.bowenSeriesMap (negRay W)) (h.bowenSeriesMap (posRay W)) =
      poincareGeodesic (h.bowenSeriesMap (negRay (shiftInt n W)))
        (h.bowenSeriesMap (posRay (shiftInt n W))) := by
  rw [image_poincareGeodesic (h.isHolomorphicAuto_schottkyHom _),
    boundaryMap_inv_tilePrefixElem_negRay, boundaryMap_inv_tilePrefixElem_posRay]

/-- Every tile `g_n(𝒫)` along `tilePrefixElem (geodesicCoding h huv hcross)` is crossed by the
geodesic `poincareGeodesic u v`. -/
theorem IsSchottkyPair.poincareGeodesic_inter_tile_nonempty (h : IsSchottkyPair a b)
    {u v : limitSet a b} (huv : u ≠ v)
    (hcross : (poincareGeodesic (u : Circle) (v : Circle) ∩ fundamentalDomain a b).Nonempty)
    (n : ℤ) :
    (poincareGeodesic (u : Circle) (v : Circle) ∩
      (schottkyHom a b (tilePrefixElem (geodesicCoding h huv hcross) n) ''
        fundamentalDomain a b)).Nonempty := by
  set W := geodesicCoding h huv hcross; set W' := shiftInt n W
  have h0_ne := negRay_zero_ne_posRay_zero W'
  have hne : h.bowenSeriesEquiv (negRay W') ≠ h.bowenSeriesEquiv (posRay W') := fun heq ↦
    h0_ne (congrArg (· 0) (h.bowenSeriesEquiv.injective heq))
  obtain ⟨z, hz_geo, hz_fund⟩ :=
    (h.poincareGeodesic_inter_fundamentalDomain_nonempty_iff hne).mpr (by simpa using h0_ne)
  rw [IsSchottkyPair.coe_bowenSeriesEquiv_apply, IsSchottkyPair.coe_bowenSeriesEquiv_apply]
    at hz_geo
  rw [← image_inv_tilePrefixElem_poincareGeodesic, negRay_geodesicCoding, posRay_geodesicCoding,
    h.bowenSeriesMap_bowenSeriesEquiv_symm, h.bowenSeriesMap_bowenSeriesEquiv_symm] at hz_geo
  obtain ⟨x, hx_geo, rfl⟩ := hz_geo
  refine ⟨x, hx_geo, (schottkyHom a b (tilePrefixElem W n)⁻¹) x, hz_fund, ?_⟩
  rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, IsometryEquiv.coe_one, id_eq]

private lemma word_tile_subset_bisectorHalfSpace (h : IsSchottkyPair a b)
    {l : List (Fin 2 × Bool)} (hl : l ≠ []) (hr : FreeGroup.IsReduced l) :
    schottkyHom a b (FreeGroup.mk l) '' fundamentalDomain a b ⊆
      bisectorHalfSpace (genEquiv a b (l.head hl)) := by
  induction l with
  | nil => contradiction
  | cons e rest ih =>
    rintro _ ⟨z, hz, rfl⟩
    cases rest with
    | nil =>
      simp only [List.head_cons, schottkyHom_mk_singleton]
      exact mapsTo_bisectorHalfSpace <| genEquiv_bar a b e ▸
        mem_fundamentalDomain_iff.mp hz (FreeGroup.SignedGen.bar e)
    | cons e₂ tail =>
      have hmid := ih (List.cons_ne_nil _ _) (FreeGroup.isReduced_cons_cons.mp hr).2 ⟨z, hz, rfl⟩
      simp only [List.head_cons] at hmid ⊢
      have he₂ : e₂ ≠ FreeGroup.SignedGen.bar e :=
        ne_bar_of_isReduced_pair (hr.infix ⟨[], tail, rfl⟩)
      rw [schottkyHom_mk_cons, IsometryEquiv.mul_apply]
      exact openBisectorHalfSpace_subset_bisectorHalfSpace _ <|
        mapsTo_openBisectorHalfSpace <| genEquiv_bar a b e ▸
          disjoint_left.mp (h.disjoint_bisectorHalfSpace he₂) hmid

private lemma exists_tilePrefixElem_of_inter_tile (h : IsSchottkyPair a b)
    (W : BiInfiniteReducedWord (Fin 2)) (k : FreeGroup (Fin 2))
    (hinter : (poincareGeodesic (h.bowenSeriesMap (negRay W)) (h.bowenSeriesMap (posRay W)) ∩
      (schottkyHom a b k '' fundamentalDomain a b)).Nonempty) :
    ∃ p : ℤ, k = tilePrefixElem W p := by
  suffices ∀ (n : ℕ) (W : BiInfiniteReducedWord (Fin 2)) (k : FreeGroup (Fin 2)),
      k.toWord.length = n →
      (poincareGeodesic (h.bowenSeriesMap (negRay W)) (h.bowenSeriesMap (posRay W)) ∩
        (schottkyHom a b k '' fundamentalDomain a b)).Nonempty →
      ∃ p : ℤ, k = tilePrefixElem W p from this k.toWord.length W k rfl hinter
  intro n
  induction n with
  | zero =>
    intro W k hlen _
    exact ⟨0, by rw [tilePrefixElem_zero, ← FreeGroup.mk_toWord (x := k),
      List.length_eq_zero_iff.mp hlen]; rfl⟩
  | succ m ih =>
    intro W k hlen ⟨z, hz_geo, hz_tile⟩
    cases htw : k.toWord with
    | nil => simp [htw] at hlen
    | cons e rest =>
      have hred : FreeGroup.IsReduced (e :: rest) := htw ▸ FreeGroup.isReduced_toWord (x := k)
      have hz_bis : z ∈ bisectorHalfSpace (genEquiv a b e) :=
        word_tile_subset_bisectorHalfSpace h (List.cons_ne_nil e rest) hred
          ((by rw [← htw, FreeGroup.mk_toWord] : k = FreeGroup.mk (e :: rest)) ▸ hz_tile)
      have he_or : e = negRay W 0 ∨ e = posRay W 0 := by
        by_contra hnor; push Not at hnor
        have huv : h.bowenSeriesMap (negRay W) ≠ h.bowenSeriesMap (posRay W) := fun heq ↦
          negRay_zero_ne_posRay_zero W (congrArg (· 0) (h.bowenSeriesMap_injective heq))
        obtain ⟨t, ht, hkz⟩ := (mem_poincareGeodesic_iff_exists_klein huv z).mp hz_geo
        have hu_lt := bowenSeriesMap_re_lt_of_ne h hnor.1
        have hv_lt := bowenSeriesMap_re_lt_of_ne h hnor.2
        rw [bisectorHalfSpace_iff_klein_re, hkz, conj_re_affine] at hz_bis
        nlinarith [ht.1, ht.2]
      have hrest_red : FreeGroup.IsReduced rest := hred.tail
      have hrest_len : (FreeGroup.mk rest).toWord.length = m := by
        rw [FreeGroup.toWord_mk, hrest_red.reduce_eq]; simpa [htw] using hlen
      have hk_split : k = FreeGroup.mk [e] * FreeGroup.mk rest := by
        have hc : e :: rest = [e] ++ rest := rfl
        rw [← FreeGroup.mk_toWord (x := k), htw, hc, ← FreeGroup.mul_mk]
      obtain ⟨y, hy_fund, rfl⟩ := hz_tile
      have step : ∀ s : ℤ, tilePrefixElem W s = FreeGroup.mk [e] →
          ∃ p : ℤ, k = tilePrefixElem W p := fun s htp ↦ by
        have hinter' : (poincareGeodesic (h.bowenSeriesMap (negRay (shiftInt s W)))
            (h.bowenSeriesMap (posRay (shiftInt s W))) ∩
            (schottkyHom a b (FreeGroup.mk rest) '' fundamentalDomain a b)).Nonempty := by
          rw [← image_inv_tilePrefixElem_poincareGeodesic, htp]
          refine ⟨schottkyHom a b (FreeGroup.mk [e])⁻¹ (schottkyHom a b k y),
            ⟨schottkyHom a b k y, hz_geo, rfl⟩, y, hy_fund, ?_⟩
          rw [hk_split, ← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel_left]
        obtain ⟨q, hq⟩ := ih (shiftInt s W) (FreeGroup.mk rest) hrest_len hinter'
        exact ⟨s + q, by rw [tilePrefixElem_add, htp, ← hq, hk_split]⟩
      rcases he_or with he_u | he_v
      · exact step (-1) (by
          rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by omega, tilePrefixElem_neg_natCast,
            prefixElem_succ, prefixElem_zero, one_mul, he_u])
      · exact step 1 (by
          rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by omega, tilePrefixElem_natCast,
            prefixElem_succ, prefixElem_zero, one_mul, he_v])

/-- Shift equivariance of oriented bi-infinite geodesic codings: if two geodesics with limit-set
endpoints both intersect `fundamentalDomain a b` and `schottkyHom a b g` maps the first onto the
second preserving orientation (`boundaryMap g v = v'`), then there exists `p : ℤ` such that
`g = (tilePrefixElem W p)⁻¹` and `W' = shiftInt p W`. -/
theorem IsSchottkyPair.exists_shiftInt_eq_of_image_poincareGeodesic (h : IsSchottkyPair a b)
    {u v u' v' : limitSet a b} (huv : u ≠ v) (huv' : u' ≠ v')
    (hcross : (poincareGeodesic (u : Circle) (v : Circle) ∩ fundamentalDomain a b).Nonempty)
    (hcross' : (poincareGeodesic (u' : Circle) (v' : Circle) ∩ fundamentalDomain a b).Nonempty)
    {g : FreeGroup (Fin 2)}
    (himg : schottkyHom a b g '' poincareGeodesic (u : Circle) (v : Circle) =
      poincareGeodesic (u' : Circle) (v' : Circle))
    (hpos : boundaryMap (schottkyHom a b g) (h.isHolomorphicAuto_schottkyHom g) (v : Circle) =
      (v' : Circle)) :
    ∃ p : ℤ, g = (tilePrefixElem (geodesicCoding h huv hcross) p)⁻¹ ∧
      geodesicCoding h huv' hcross' = shiftInt p (geodesicCoding h huv hcross) := by
  set W := geodesicCoding h huv hcross
  have huW : (u : Circle) = h.bowenSeriesMap (negRay W) := by simp [W]
  have hvW : (v : Circle) = h.bowenSeriesMap (posRay W) := by simp [W]
  have hinter : (poincareGeodesic (h.bowenSeriesMap (negRay W)) (h.bowenSeriesMap (posRay W)) ∩
      (schottkyHom a b g⁻¹ '' fundamentalDomain a b)).Nonempty := by
    obtain ⟨z', hz'_geo, hz'_fund⟩ := hcross'
    rw [← himg] at hz'_geo
    obtain ⟨z, hz_geo, rfl⟩ := hz'_geo
    exact ⟨z, by rwa [← huW, ← hvW], schottkyHom a b g z, hz'_fund, by
      rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, IsometryEquiv.coe_one,
        id_eq]⟩
  obtain ⟨p, hp⟩ := exists_tilePrefixElem_of_inter_tile h W g⁻¹ hinter
  have hg : g = (tilePrefixElem W p)⁻¹ := inv_injective (by simpa using hp)
  have hneg : boundaryMap (schottkyHom a b g) (h.isHolomorphicAuto_schottkyHom g) (u : Circle) =
      (u' : Circle) := by
    rw [image_poincareGeodesic (h.isHolomorphicAuto_schottkyHom g)] at himg
    have hguv : boundaryMap (schottkyHom a b g) (h.isHolomorphicAuto_schottkyHom g) (u : Circle) ≠
        boundaryMap (schottkyHom a b g) (h.isHolomorphicAuto_schottkyHom g) (v : Circle) :=
      (boundaryMap _ _).injective.ne (Subtype.coe_injective.ne huv)
    rcases (poincareGeodesic_eq_iff hguv).mp himg with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd (Subtype.ext (h2.symm.trans hpos)) huv'
  refine ⟨p, hg, biInfiniteReducedWord_eq_of_rays ?_ ?_⟩
  · rw [negRay_geodesicCoding]; apply h.bowenSeriesMap_injective
    rw [h.bowenSeriesMap_bowenSeriesEquiv_symm, ← hneg, huW, hg]
    exact boundaryMap_inv_tilePrefixElem_negRay h W p
  · rw [posRay_geodesicCoding]; apply h.bowenSeriesMap_injective
    rw [h.bowenSeriesMap_bowenSeriesEquiv_symm, ← hpos, hvW, hg]
    exact boundaryMap_inv_tilePrefixElem_posRay h W p

/-- Unoriented form of geodesic coding shift equivariance: if `schottkyHom a b g` maps one
geodesic intersecting `fundamentalDomain a b` onto another as unoriented subsets of
`PoincareDisc`, then the target coding equals `shiftInt p W` or `revBi (shiftInt p W)`. -/
theorem IsSchottkyPair.exists_shiftInt_or_revBi_of_image_poincareGeodesic (h : IsSchottkyPair a b)
    {u v u' v' : limitSet a b} (huv : u ≠ v) (huv' : u' ≠ v')
    (hcross : (poincareGeodesic (u : Circle) (v : Circle) ∩ fundamentalDomain a b).Nonempty)
    (hcross' : (poincareGeodesic (u' : Circle) (v' : Circle) ∩ fundamentalDomain a b).Nonempty)
    {g : FreeGroup (Fin 2)}
    (himg : schottkyHom a b g '' poincareGeodesic (u : Circle) (v : Circle) =
      poincareGeodesic (u' : Circle) (v' : Circle)) :
    ∃ p : ℤ, geodesicCoding h huv' hcross' = shiftInt p (geodesicCoding h huv hcross) ∨
      revBi (geodesicCoding h huv' hcross') = shiftInt p (geodesicCoding h huv hcross) := by
  have himg' := (image_poincareGeodesic (h.isHolomorphicAuto_schottkyHom g)
    (u : Circle) (v : Circle)).symm.trans himg
  have hguv : boundaryMap (schottkyHom a b g) (h.isHolomorphicAuto_schottkyHom g) (u : Circle) ≠
      boundaryMap (schottkyHom a b g) (h.isHolomorphicAuto_schottkyHom g) (v : Circle) :=
    (boundaryMap _ _).injective.ne (Subtype.coe_injective.ne huv)
  rcases (poincareGeodesic_eq_iff hguv).mp himg' with ⟨_, hv⟩ | ⟨_, hv⟩
  · obtain ⟨p, _, hp⟩ := h.exists_shiftInt_eq_of_image_poincareGeodesic huv huv' hcross hcross'
      himg hv
    exact ⟨p, Or.inl hp⟩
  · have hcross_rev : (poincareGeodesic (v' : Circle) (u' : Circle) ∩
        fundamentalDomain a b).Nonempty := by rwa [poincareGeodesic_symm]
    obtain ⟨p, _, hp⟩ := h.exists_shiftInt_eq_of_image_poincareGeodesic huv huv'.symm hcross
      hcross_rev (himg.trans (poincareGeodesic_symm _ _)) hv
    rw [geodesicCoding_symm h huv' hcross'] at hp
    exact ⟨p, Or.inr hp⟩

end TileCrossing

end TauCeti.PoincareDisc
