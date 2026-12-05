/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.TileAssembly.Basic

/-!
# Pot Isomorphisms and Realization Invariance

This module develops pot isomorphisms (`PaperLib.TileAssembly.PotIso` and
`PaperLib.TileAssembly.Pot.IsIso`), positive bond-color bijections
(`PaperLib.TileAssembly.PotIso.posMap` and `PaperLib.TileAssembly.PotIso.posEquiv`), color-class
orientation changes (`PaperLib.TileAssembly.Orientation.reorientColors` and
`PaperLib.TileAssembly.Orientation.IsColorClassOrientation`), and realization invariance: pot
isomorphisms preserve `PaperLib.TileAssembly.Pot.Realizes`, `PaperLib.TileAssembly.Pot.RealizesIn`,
and `PaperLib.TileAssembly.Pot.IsBiminimal`, and any `i`-realization of `G` yields an
`i`-realization with an isomorphic pot after relabeling bond colors, reversing selected color
classes, and pulling back along a graph automorphism `ρ : G.Iso G`.

## Main definitions

* `PaperLib.TileAssembly.mapTile`, `PaperLib.TileAssembly.mapPot`: pointwise action of `ℤ → ℤ` on
  tiles and pots.
* `PaperLib.TileAssembly.PotIso`, `PaperLib.TileAssembly.PotIso.extendFun`,
  `PaperLib.TileAssembly.PotIso.refl`, `PaperLib.TileAssembly.PotIso.symm`,
  `PaperLib.TileAssembly.PotIso.trans`, `PaperLib.TileAssembly.Pot.IsIso`: bundled sign-equivariant
  pot isomorphisms, integer extensions, and the equivalence relation on pots.
* `PaperLib.TileAssembly.PotIso.posMap`, `PaperLib.TileAssembly.PotIso.posEquiv`: positive color
  bijection `f^+ : Σ(P) ≃ Σ(P')`.
* `PaperLib.TileAssembly.Orientation.reorientColors`,
  `PaperLib.TileAssembly.Orientation.IsColorClassOrientation`,
  `PaperLib.TileAssembly.PotIso.orientFor`: uniform color-class edge reversals and the orientation
  `σ_{f, λ}`.

## Main results

* `PaperLib.TileAssembly.PotIso.card_eq`, `PaperLib.TileAssembly.PotIso.card_bondColors_eq`,
  `PaperLib.TileAssembly.Pot.isIso_refl`, `PaperLib.TileAssembly.Pot.isIso_symm`,
  `PaperLib.TileAssembly.Pot.isIso_trans`: equivalence relation and preservation of tile and
  bond-color counts.
* `PaperLib.TileAssembly.PotIso.inducedTile_orientFor`,
  `PaperLib.TileAssembly.PotIso.inducedPot_orientFor`,
  `PaperLib.TileAssembly.PotIso.realizes_iff`, `PaperLib.TileAssembly.PotIso.realizesIn_iff`,
  `PaperLib.TileAssembly.PotIso.isBiminimal_iff`,
  `PaperLib.TileAssembly.Pot.IsIso.realizesIn_iff`,
  `PaperLib.TileAssembly.Pot.IsIso.isBiminimal_iff`: preservation of realizability,
  `i`-realizations, and biminimality under pot isomorphism.
* `PaperLib.TileAssembly.Orientation.realizesIn_relabel_reorient_comapIso`,
  `PaperLib.TileAssembly.Orientation.realizesIn_relabel_perm_reorient_comapIso`: simultaneous
  color relabeling, color-class orientation reversal, and graph-automorphism pullback preserves
  `i`-realizations up to pot isomorphism.

## References

* S. Bonvicini and M. M. Ferrari, *On the minimum number of bond-edge types and tile types: An
  approach by edge-colorings of graphs*, Discrete Applied Mathematics **277** (2019), 1–13,
  DOI: `10.1016/j.dam.2019.09.004`.
* S. M. Summers, *Reducing Tile Complexity for the Self-assembly of Scaled Shapes Through
  Temperature Programming*, Algorithmica **63** (2011), no. 1–2, 117–136,
  DOI: `10.1007/s00453-011-9522-5`.
* J. Ellis-Monaghan and G. Pangborn, *Using DNA Self-assembly Design Strategies to Motivate Graph
  Theory Concepts*, Mathematical Modelling of Natural Phenomena **6** (2011), no. 6, 96–107,
  DOI: `10.1051/mmnp/20116606`.
* B. Bollobás, *Modern Graph Theory*, Springer, 1998, DOI: `10.1007/978-1-4612-0619-4`.
* S. Jukna, *Extremal Combinatorics*, Springer, 2011, DOI: `10.1007/978-3-642-17364-6`.
* M. Aigner, *Combinatorial Theory*, Springer, 1997, DOI: `10.1007/978-3-642-59101-3`.
-/

public section

open Set
open scoped Graph

universe u v u' v'

namespace PaperLib.TileAssembly

open _root_.Graph

private theorem pnat_coe_pos (c : ℕ+) : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.mpr c.2

/-! ### Pointwise Maps on Tiles and Pots -/

section PointwiseMaps

/-- Apply `f : ℤ → ℤ` pointwise to every bond label in a tile `t`. -/
@[expose] def mapTile (f : ℤ → ℤ) (t : Tile) : Tile := t.map f

/-- Definitional unfolding of `PaperLib.TileAssembly.mapTile`. -/
theorem mapTile_def (f : ℤ → ℤ) (t : Tile) : mapTile f t = t.map f := rfl

@[simp, grind =] theorem mapTile_zero (f : ℤ → ℤ) : mapTile f 0 = 0 := rfl

@[simp, grind =] theorem mapTile_cons (f : ℤ → ℤ) (z : ℤ) (t : Tile) :
    mapTile f (z ::ₘ t) = f z ::ₘ mapTile f t := Multiset.map_cons f z t

@[simp, grind =] theorem mapTile_singleton (f : ℤ → ℤ) (z : ℤ) :
    mapTile f ({z} : Tile) = ({f z} : Tile) := rfl

@[simp, grind =] theorem mapTile_add (f : ℤ → ℤ) (s t : Tile) :
    mapTile f (s + t) = mapTile f s + mapTile f t := Multiset.map_add f s t

@[simp, grind =] theorem card_mapTile (f : ℤ → ℤ) (t : Tile) : (mapTile f t).card = t.card :=
  Multiset.card_map f t

@[simp, grind =] theorem mem_mapTile {f : ℤ → ℤ} {t : Tile} {w : ℤ} :
    w ∈ mapTile f t ↔ ∃ z ∈ t, f z = w := Multiset.mem_map

@[simp, grind =] theorem mapTile_id (t : Tile) : mapTile id t = t := Multiset.map_id t

@[simp, grind =] theorem mapTile_comp (g f : ℤ → ℤ) (t : Tile) :
    mapTile (g ∘ f) t = mapTile g (mapTile f t) := (Multiset.map_map g f t).symm

/-- Apply `f : ℤ → ℤ` pointwise to every tile of a pot `P`. -/
@[expose] def mapPot (f : ℤ → ℤ) (P : Pot) : Pot := P.image (mapTile f)

/-- Definitional unfolding of `PaperLib.TileAssembly.mapPot`. -/
theorem mapPot_def (f : ℤ → ℤ) (P : Pot) : mapPot f P = P.image (mapTile f) := rfl

@[simp, grind =] theorem mem_mapPot {f : ℤ → ℤ} {P : Pot} {t : Tile} :
    t ∈ mapPot f P ↔ ∃ s ∈ P, mapTile f s = t := Finset.mem_image

@[simp, grind =] theorem mapPot_empty (f : ℤ → ℤ) : mapPot f ∅ = ∅ := rfl

@[simp, grind =] theorem mapPot_singleton (f : ℤ → ℤ) (t : Tile) :
    mapPot f {t} = {mapTile f t} := rfl

@[simp, grind =] theorem mapPot_insert (f : ℤ → ℤ) (t : Tile) (P : Pot) :
    mapPot f (insert t P) = insert (mapTile f t) (mapPot f P) := Finset.image_insert _ t P

@[simp, grind =] theorem mapPot_union (f : ℤ → ℤ) (P Q : Pot) :
    mapPot f (P ∪ Q) = mapPot f P ∪ mapPot f Q := Finset.image_union _ _

@[simp, grind =] theorem mapPot_id (P : Pot) : mapPot id P = P := by
  ext t; simp

@[simp, grind =] theorem mapPot_comp (g f : ℤ → ℤ) (P : Pot) :
    mapPot (g ∘ f) P = mapPot g (mapPot f P) := by
  ext t; simp only [mem_mapPot]
  exact ⟨fun ⟨s, hs, hst⟩ ↦ ⟨mapTile f s, ⟨s, hs, rfl⟩, by rw [← mapTile_comp, hst]⟩,
    fun ⟨_, ⟨s, hs, rfl⟩, hst⟩ ↦ ⟨s, hs, by rw [mapTile_comp, hst]⟩⟩

/-- `PaperLib.TileAssembly.mapPot` is monotone with respect to pot inclusion. -/
@[gcongr] theorem mapPot_mono (f : ℤ → ℤ) {P Q : Pot} (h : P ⊆ Q) : mapPot f P ⊆ mapPot f Q :=
  Finset.image_subset_image h

end PointwiseMaps

/-! ### Pot Isomorphisms and Positive Color Bijections -/

section PotIsomorphism

/-- A pot isomorphism from `P` to `P'` is a sign-equivariant bijection `±Σ(P) ≃ ±Σ(P')` mapping
`P` onto `P'`. -/
structure PotIso (P P' : Pot) where
  /-- Underlying bijection between signed bond-label sets `±Σ(P) ≃ ±Σ(P')`. -/
  toEquiv : P.signedColors ≃ P'.signedColors
  /-- Equivariance under sign negation on `±Σ(P)`. -/
  map_neg' : ∀ z : P.signedColors,
    (toEquiv ⟨-z.1, Pot.neg_mem_signedColors.mpr z.2⟩ : ℤ) = -(toEquiv z : ℤ)
  /-- Pointwise image of `P` equals `P'`. -/
  map_pot' : mapPot (fun z : ℤ ↦ if hz : z ∈ P.signedColors then (toEquiv ⟨z, hz⟩ : ℤ) else z) P =
    P'

namespace PotIso

/-- Total extension of `f : PotIso P P'` to `ℤ → ℤ`, acting as the identity off `P.signedColors`.
-/
@[expose] def extendFun {P P' : Pot} (f : PotIso P P') (z : ℤ) : ℤ :=
  if hz : z ∈ P.signedColors then (f.toEquiv ⟨z, hz⟩ : ℤ) else z

/-- Definitional unfolding of `PaperLib.TileAssembly.PotIso.extendFun`. -/
theorem extendFun_def {P P' : Pot} (f : PotIso P P') (z : ℤ) :
    f.extendFun z = if hz : z ∈ P.signedColors then (f.toEquiv ⟨z, hz⟩ : ℤ) else z := rfl

@[simp] theorem extendFun_of_mem {P P' : Pot} (f : PotIso P P') {z : ℤ}
    (hz : z ∈ P.signedColors) : f.extendFun z = (f.toEquiv ⟨z, hz⟩ : ℤ) :=
  dite_eq_left hz

@[simp] theorem extendFun_of_notMem {P P' : Pot} (f : PotIso P P') {z : ℤ}
    (hz : z ∉ P.signedColors) : f.extendFun z = z :=
  dite_eq_right hz

/-- `f.extendFun` commutes with negation on all integers. -/
@[simp, grind =] theorem extendFun_neg {P P' : Pot} (f : PotIso P P') (z : ℤ) :
    f.extendFun (-z) = -f.extendFun z := by
  by_cases hz : z ∈ P.signedColors
  · have hnz : -z ∈ P.signedColors := Pot.neg_mem_signedColors.mpr hz
    rw [extendFun_of_mem f hnz, extendFun_of_mem f hz]
    exact f.map_neg' ⟨z, hz⟩
  · have hnz : -z ∉ P.signedColors := fun h ↦ hz (by simpa using Pot.neg_mem_signedColors.mp h)
    rw [extendFun_of_notMem f hnz, extendFun_of_notMem f hz]

/-- `f.extendFun` maps `P.signedColors` into `P'.signedColors`. -/
theorem extendFun_mem_signedColors {P P' : Pot} (f : PotIso P P') {z : ℤ}
    (hz : z ∈ P.signedColors) : f.extendFun z ∈ P'.signedColors := by
  rw [extendFun_of_mem f hz]; exact (f.toEquiv ⟨z, hz⟩).2

/-- `f.extendFun` maps `P` onto `P'`. -/
@[simp] theorem mapPot_extendFun {P P' : Pot} (f : PotIso P P') :
    mapPot f.extendFun P = P' := f.map_pot'

/-- `f.extendFun` sends nonzero integers to nonzero integers. -/
theorem extendFun_ne_zero {P P' : Pot} (f : PotIso P P') {z : ℤ} (hz : z ≠ 0) :
    f.extendFun z ≠ 0 := by
  by_cases hm : z ∈ P.signedColors
  · intro h0; exact P'.zero_notMem_signedColors (h0 ▸ f.extendFun_mem_signedColors hm)
  · rwa [extendFun_of_notMem f hm]

@[ext] theorem ext {P P' : Pot} {f g : PotIso P P'} (h : f.toEquiv = g.toEquiv) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact h

/-- Two pot isomorphisms agree iff their `extendFun` maps agree on `P.signedColors`. -/
theorem ext_iff_extendFun {P P' : Pot} {f g : PotIso P P'} :
    f = g ↔ ∀ z ∈ P.signedColors, f.extendFun z = g.extendFun z := by
  refine ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ ext (Equiv.ext fun z ↦ Subtype.ext ?_)⟩
  simpa using h z.1 z.2

/-- The positive color map `f^+ : ℕ+ → ℕ+` sending `c` to `‖f(c)‖`. -/
@[expose] def posMap {P P' : Pot} (f : PotIso P P') (c : ℕ+) : ℕ+ :=
  Nat.toPNat' (f.extendFun (c : ℤ)).natAbs

/-- Definitional unfolding of `PaperLib.TileAssembly.PotIso.posMap`. -/
theorem posMap_def {P P' : Pot} (f : PotIso P P') (c : ℕ+) :
    f.posMap c = Nat.toPNat' (f.extendFun (c : ℤ)).natAbs := rfl

/-- Coercing `f.posMap c` to `ℤ` gives `|(f.extendFun c)|`. -/
@[simp, grind =] theorem coe_posMap {P P' : Pot} (f : PotIso P P') (c : ℕ+) :
    ((f.posMap c : ℕ+) : ℤ) = (f.extendFun (c : ℤ)).natAbs := by
  have hc : (c : ℤ) ≠ 0 := by have := pnat_coe_pos c; omega
  have hpos : 0 < (f.extendFun (c : ℤ)).natAbs := Int.natAbs_pos.mpr (f.extendFun_ne_zero hc)
  rw [posMap_def, PNat.toPNat'_coe hpos]

/-- When `0 < f.extendFun c`, `f.posMap c = f.extendFun c` as integers. -/
theorem coe_posMap_of_pos {P P' : Pot} (f : PotIso P P') {c : ℕ+}
    (hpos : 0 < f.extendFun (c : ℤ)) : ((f.posMap c : ℕ+) : ℤ) = f.extendFun (c : ℤ) := by
  rw [coe_posMap, Int.ofNat_natAbs_of_nonneg hpos.le]

/-- When `f.extendFun c < 0`, `f.posMap c = -f.extendFun c` as integers. -/
theorem coe_posMap_of_neg {P P' : Pot} (f : PotIso P P') {c : ℕ+}
    (hneg : f.extendFun (c : ℤ) < 0) : ((f.posMap c : ℕ+) : ℤ) = -f.extendFun (c : ℤ) := by
  rw [coe_posMap]; have h := Int.ofNat_natAbs_of_nonpos hneg.le; omega

/-- `f.posMap` sends bond colors of `P` into bond colors of `P'`. -/
theorem posMap_mem_bondColors {P P' : Pot} (f : PotIso P P') {c : ℕ+}
    (hc : c ∈ P.bondColors) : f.posMap c ∈ P'.bondColors := by
  have hz : (c : ℤ) ∈ P.signedColors := Pot.mem_signedColors.mpr ⟨c, hc, Or.inl rfl⟩
  obtain ⟨c', hc', hc'eq⟩ := Pot.mem_signedColors.mp (f.extendFun_mem_signedColors hz)
  have hcc' : f.posMap c = c' := PNat.coe_inj.mp (Int.ofNat.inj (by
    change ((f.posMap c : ℕ+) : ℤ) = (c' : ℤ)
    rw [coe_posMap]
    rcases hc'eq with h | h
    · rw [h]; simp
    · rw [h]; simp))
  exact hcc' ▸ hc'

/-- `f.posMap` is injective on `P.bondColors`. -/
theorem posMap_injOn {P P' : Pot} (f : PotIso P P') :
    Set.InjOn f.posMap (P.bondColors : Set ℕ+) := by
  intro c₁ hc₁ c₂ hc₂ h
  have h1 : (c₁ : ℤ) ∈ P.signedColors := Pot.mem_signedColors.mpr ⟨c₁, hc₁, Or.inl rfl⟩
  have h2 : (c₂ : ℤ) ∈ P.signedColors := Pot.mem_signedColors.mpr ⟨c₂, hc₂, Or.inl rfl⟩
  have heq : |(f.extendFun (c₁ : ℤ))| = |(f.extendFun (c₂ : ℤ))| := by
    have := congrArg (fun x : ℕ+ ↦ (x : ℤ)) h
    simpa [coe_posMap, Int.natCast_natAbs] using this
  rcases abs_eq_abs.mp heq with hpos | hneg
  · have hinj : (⟨(c₁ : ℤ), h1⟩ : P.signedColors) = ⟨(c₂ : ℤ), h2⟩ := f.toEquiv.injective
      (Subtype.ext (by simpa [extendFun_of_mem, h1, h2] using hpos))
    exact PNat.coe_inj.mp (Int.ofNat.inj (congrArg Subtype.val hinj))
  · have hneg' : f.extendFun (c₁ : ℤ) = f.extendFun (-(c₂ : ℤ)) := by
      rw [extendFun_neg]; exact hneg
    have h2n : -(c₂ : ℤ) ∈ P.signedColors := Pot.neg_mem_signedColors.mpr h2
    have hinj : (⟨(c₁ : ℤ), h1⟩ : P.signedColors) = ⟨-(c₂ : ℤ), h2n⟩ := f.toEquiv.injective
      (Subtype.ext (by simpa [extendFun_of_mem, h1, h2n] using hneg'))
    have hcontra : (c₁ : ℤ) = -(c₂ : ℤ) := congrArg Subtype.val hinj
    have := pnat_coe_pos c₁; have := pnat_coe_pos c₂; omega

/-- Identity pot isomorphism on `P`. -/
@[refl] def refl (P : Pot) : PotIso P P where
  toEquiv := Equiv.refl P.signedColors
  map_neg' _ := rfl
  map_pot' := by
    have hfun : (fun z : ℤ ↦ if hz : z ∈ P.signedColors then
        ((Equiv.refl P.signedColors) ⟨z, hz⟩ : ℤ) else z) = id :=
      funext fun z ↦ by split_ifs <;> rfl
    rw [hfun, mapPot_id]

@[simp] theorem extendFun_refl (P : Pot) (z : ℤ) : (refl P).extendFun z = z := by
  simp [extendFun_def, refl]

private theorem extendFun_symm_extendFun_of_mem {P P' : Pot} (f : PotIso P P') {z : ℤ}
    (hz : z ∈ P.signedColors) :
    (if hz' : f.extendFun z ∈ P'.signedColors then (f.toEquiv.symm ⟨f.extendFun z, hz'⟩ : ℤ)
      else f.extendFun z) = z := by
  have hz' := f.extendFun_mem_signedColors hz
  rw [dite_eq_left hz']
  have hsub : (⟨f.extendFun z, hz'⟩ : P'.signedColors) = f.toEquiv ⟨z, hz⟩ :=
    Subtype.ext (f.extendFun_of_mem hz)
  rw [hsub, f.toEquiv.symm_apply_apply]

private theorem extendFun_extendFun_symm_of_mem {P P' : Pot} (f : PotIso P P') {w : ℤ}
    (hw : w ∈ P'.signedColors) :
    f.extendFun (f.toEquiv.symm ⟨w, hw⟩ : ℤ) = w := by
  have hmem := (f.toEquiv.symm ⟨w, hw⟩).2
  rw [f.extendFun_of_mem hmem]
  exact congrArg Subtype.val (f.toEquiv.apply_symm_apply ⟨w, hw⟩)

/-- Inverse pot isomorphism `P' ≃ P`. -/
@[symm] def symm {P P' : Pot} (f : PotIso P P') : PotIso P' P where
  toEquiv := f.toEquiv.symm
  map_neg' w := by
    have hmem : -(f.toEquiv.symm w : ℤ) ∈ P.signedColors :=
      Pot.neg_mem_signedColors.mpr (f.toEquiv.symm w).2
    change ((f.toEquiv.symm ⟨-w.1, Pot.neg_mem_signedColors.mpr w.2⟩ : P.signedColors) : ℤ) =
      (⟨-(f.toEquiv.symm w : ℤ), hmem⟩ : P.signedColors).1
    congr 1
    apply f.toEquiv.injective
    rw [f.toEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [f.map_neg']
    exact (congrArg Neg.neg (congrArg Subtype.val (f.toEquiv.apply_symm_apply w))).symm
  map_pot' := by
    let gFun : ℤ → ℤ := fun w ↦ if hw : w ∈ P'.signedColors then (f.toEquiv.symm ⟨w, hw⟩ : ℤ) else w
    have hg_inv : ∀ s ∈ P, mapTile gFun (mapTile f.extendFun s) = s := fun s hs ↦ by
      rw [← mapTile_comp]; conv_rhs => rw [← mapTile_id s]
      refine Multiset.map_congr rfl fun z hz ↦ ?_
      by_cases hz0 : z = 0
      · subst hz0; simp [gFun, f.extendFun_of_notMem (Pot.zero_notMem_signedColors P),
          Pot.zero_notMem_signedColors P']
      · exact f.extendFun_symm_extendFun_of_mem (Pot.mem_signedColors_of_mem hs hz hz0)
    ext t; simp only [mem_mapPot]
    refine ⟨?_, fun ht ↦ ⟨mapTile f.extendFun t,
      (congrArg (mapTile f.extendFun t ∈ ·) f.mapPot_extendFun).mp (mem_mapPot.mpr ⟨t, ht, rfl⟩),
      hg_inv t ht⟩⟩
    rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ mapPot f.extendFun P := (congrArg (u ∈ ·) f.mapPot_extendFun).mpr hu
    obtain ⟨s, hs, rfl⟩ := mem_mapPot.mp hu'
    rwa [hg_inv s hs]

/-- Applying `f.symm.extendFun` after `f.extendFun` recovers any `z ∈ P.signedColors`. -/
theorem extendFun_symm_apply {P P' : Pot} (f : PotIso P P') {z : ℤ}
    (hz : z ∈ P.signedColors) : f.symm.extendFun (f.extendFun z) = z := by
  rw [extendFun_def]
  exact f.extendFun_symm_extendFun_of_mem hz

/-- Applying `f.extendFun` after `f.symm.extendFun` recovers any `w ∈ P'.signedColors`. -/
theorem extendFun_apply_symm {P P' : Pot} (f : PotIso P P') {w : ℤ}
    (hw : w ∈ P'.signedColors) : f.extendFun (f.symm.extendFun w) = w := by
  rw [f.symm.extendFun_of_mem hw]; exact f.extendFun_extendFun_symm_of_mem hw

/-- Composition of pot isomorphisms. -/
@[trans] def trans {P P' P'' : Pot} (f : PotIso P P') (g : PotIso P' P'') : PotIso P P'' where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_neg' z := by
    simp only [Equiv.trans_apply]
    have h1 := f.map_neg' z
    have h2 : (f.toEquiv ⟨-z.1, Pot.neg_mem_signedColors.mpr z.2⟩ : P'.signedColors) =
        ⟨-(f.toEquiv z : ℤ), Pot.neg_mem_signedColors.mpr (f.toEquiv z).2⟩ := Subtype.ext h1
    rw [h2]; exact g.map_neg' (f.toEquiv z)
  map_pot' := by
    have hp'' : mapPot g.extendFun (mapPot f.extendFun P) = P'' := by
      rw [f.mapPot_extendFun, g.mapPot_extendFun]
    refine Eq.trans ?_ hp''
    rw [← mapPot_comp]
    apply Finset.image_congr
    intro s hs
    apply Multiset.map_congr rfl
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have h0P : (0 : ℤ) ∉ P.signedColors := Pot.zero_notMem_signedColors P
      rw [dite_eq_right h0P]
      change (0 : ℤ) = g.extendFun (f.extendFun 0)
      rw [f.extendFun_of_notMem h0P, g.extendFun_of_notMem (Pot.zero_notMem_signedColors P')]
    · have hzs := Pot.mem_signedColors_of_mem hs hz hz0
      rw [dite_eq_left hzs]
      change ((g.toEquiv (f.toEquiv ⟨z, hzs⟩) : P''.signedColors) : ℤ) =
        g.extendFun (f.extendFun z)
      rw [f.extendFun_of_mem hzs, g.extendFun_of_mem (f.toEquiv ⟨z, hzs⟩).2]

/-- Composition `(f.trans g).extendFun` agrees with `g.extendFun (f.extendFun z)` on
`P.signedColors`. -/
theorem extendFun_trans_of_mem {P P' P'' : Pot} (f : PotIso P P') (g : PotIso P' P'')
    {z : ℤ} (hz : z ∈ P.signedColors) :
    (f.trans g).extendFun z = g.extendFun (f.extendFun z) := by
  rw [extendFun_of_mem (f.trans g) hz, f.extendFun_of_mem hz,
    g.extendFun_of_mem (f.toEquiv ⟨z, hz⟩).2]
  rfl

/-- Positive color bijection `f^+ : Σ(P) ≃ Σ(P')` induced by `f : PotIso P P'`. -/
def posEquiv {P P' : Pot} (f : PotIso P P') : P.bondColors ≃ P'.bondColors where
  toFun c := ⟨f.posMap c.1, f.posMap_mem_bondColors c.2⟩
  invFun c' := ⟨f.symm.posMap c'.1, f.symm.posMap_mem_bondColors c'.2⟩
  left_inv c := by
    apply Subtype.ext; apply PNat.coe_inj.mp; apply Int.ofNat.inj
    change ((f.symm.posMap (f.posMap c.1) : ℕ+) : ℤ) = (c.1 : ℤ)
    have hz : (c.1 : ℤ) ∈ P.signedColors := Pot.mem_signedColors.mpr ⟨c.1, c.2, Or.inl rfl⟩
    rw [coe_posMap]
    rcases le_total 0 (f.extendFun (c.1 : ℤ)) with hpos | hneg
    · have h1 : ((f.posMap c.1 : ℕ+) : ℤ) = f.extendFun (c.1 : ℤ) := by
        rw [coe_posMap, Int.ofNat_natAbs_of_nonneg hpos]
      rw [h1, f.extendFun_symm_apply hz, Int.natAbs_natCast]
    · have h1 : ((f.posMap c.1 : ℕ+) : ℤ) = -f.extendFun (c.1 : ℤ) := by
        rw [coe_posMap]; have := Int.ofNat_natAbs_of_nonpos hneg; omega
      rw [h1, f.symm.extendFun_neg, f.extendFun_symm_apply hz, Int.natAbs_neg, Int.natAbs_natCast]
  right_inv c' := by
    apply Subtype.ext; apply PNat.coe_inj.mp; apply Int.ofNat.inj
    change ((f.posMap (f.symm.posMap c'.1) : ℕ+) : ℤ) = (c'.1 : ℤ)
    have hw : (c'.1 : ℤ) ∈ P'.signedColors := Pot.mem_signedColors.mpr ⟨c'.1, c'.2, Or.inl rfl⟩
    rw [coe_posMap]
    rcases le_total 0 (f.symm.extendFun (c'.1 : ℤ)) with hpos | hneg
    · have h1 : ((f.symm.posMap c'.1 : ℕ+) : ℤ) = f.symm.extendFun (c'.1 : ℤ) := by
        rw [coe_posMap, Int.ofNat_natAbs_of_nonneg hpos]
      rw [h1, f.extendFun_apply_symm hw, Int.natAbs_natCast]
    · have h1 : ((f.symm.posMap c'.1 : ℕ+) : ℤ) = -f.symm.extendFun (c'.1 : ℤ) := by
        rw [coe_posMap]; have := Int.ofNat_natAbs_of_nonpos hneg; omega
      rw [h1, f.extendFun_neg, f.extendFun_apply_symm hw, Int.natAbs_neg, Int.natAbs_natCast]

@[simp] theorem coe_posEquiv_apply {P P' : Pot} (f : PotIso P P') (c : P.bondColors) :
    (f.posEquiv c : ℕ+) = f.posMap c.1 := by rfl

/-- Isomorphic pots have the same number of tile types. -/
theorem card_eq {P P' : Pot} (f : PotIso P P') : P.card = P'.card := by
  have hinj : Set.InjOn (mapTile f.extendFun) (P : Set Tile) := by
    intro s hs t ht hst
    have hinv : ∀ u ∈ P, mapTile f.symm.extendFun (mapTile f.extendFun u) = u := fun u hu ↦ by
      rw [← mapTile_comp]; conv_rhs => rw [← mapTile_id u]
      refine Multiset.map_congr rfl fun z hz ↦ ?_
      by_cases hz0 : z = 0
      · subst hz0; simp [f.extendFun_of_notMem (Pot.zero_notMem_signedColors P),
          f.symm.extendFun_of_notMem (Pot.zero_notMem_signedColors P')]
      · exact f.extendFun_symm_apply (Pot.mem_signedColors_of_mem hu hz hz0)
    rw [← hinv s hs, ← hinv t ht, hst]
  rw [← f.mapPot_extendFun, mapPot_def, Finset.card_image_of_injOn hinj]

/-- Isomorphic pots use the same number of bond colors. -/
theorem card_bondColors_eq {P P' : Pot} (f : PotIso P P') :
    P.bondColors.card = P'.bondColors.card := by
  simpa using Fintype.card_congr f.posEquiv

end PotIso

/-- Two pots `P` and `P'` are isomorphic if there exists a pot isomorphism `PotIso P P'`. -/
@[expose] def Pot.IsIso (P P' : Pot) : Prop := Nonempty (PotIso P P')

theorem Pot.isIso_def (P P' : Pot) : P.IsIso P' ↔ Nonempty (PotIso P P') := Iff.rfl

@[refl] theorem Pot.isIso_refl (P : Pot) : P.IsIso P := ⟨PotIso.refl P⟩

@[symm] theorem Pot.isIso_symm {P P' : Pot} (h : P.IsIso P') : P'.IsIso P :=
  h.elim fun f ↦ ⟨f.symm⟩

@[trans] theorem Pot.isIso_trans {P P' P'' : Pot} (h₁ : P.IsIso P') (h₂ : P'.IsIso P'') :
    P.IsIso P'' := h₁.elim fun f ↦ h₂.elim fun g ↦ ⟨f.trans g⟩

theorem Pot.IsIso.card_eq {P P' : Pot} (h : P.IsIso P') : P.card = P'.card :=
  h.elim fun f ↦ f.card_eq

theorem Pot.IsIso.card_bondColors_eq {P P' : Pot} (h : P.IsIso P') :
    P.bondColors.card = P'.bondColors.card := h.elim fun f ↦ f.card_bondColors_eq

end PotIsomorphism

/-! ### Color-Class Orientation Maps and Realization Invariance -/

section OrientationMapsAndInvariance

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- Reorient `o : G.Orientation` by reversing edges whose `lam`-color lies in `rev`, while
preserving all other edges. -/
def Orientation.reorientColors (o : G.Orientation) (lam : E(G) → ℕ+) (rev : ℕ+ → Bool) :
    G.Orientation where
  tail e := if rev (lam e) then o.head e else o.tail e
  head e := if rev (lam e) then o.tail e else o.head e
  isLink e := by
    by_cases h : rev (lam e) <;> simp only [h, ↓reduceIte]
    · exact (o.isLink e).symm
    · exact o.isLink e

@[simp, grind =] theorem Orientation.reorientColors_tail (o : G.Orientation) (lam : E(G) → ℕ+)
    (rev : ℕ+ → Bool) (e : E(G)) :
    (Orientation.reorientColors o lam rev).tail e =
      if rev (lam e) then o.head e else o.tail e := by rfl

@[simp, grind =] theorem Orientation.reorientColors_head (o : G.Orientation) (lam : E(G) → ℕ+)
    (rev : ℕ+ → Bool) (e : E(G)) :
    (Orientation.reorientColors o lam rev).head e =
      if rev (lam e) then o.tail e else o.head e := by rfl

/-- Orientation `o'` arises from `o` by a `λ`-orientation map (`reorientColors`) iff every
color class `lam⁻¹(c)` is uniformly preserved or uniformly reversed. -/
@[expose] def Orientation.IsColorClassOrientation (lam : E(G) → ℕ+) (o o' : G.Orientation) : Prop :=
  ∃ rev : ℕ+ → Bool, o' = Orientation.reorientColors o lam rev

theorem Orientation.isColorClassOrientation_def (lam : E(G) → ℕ+) (o o' : G.Orientation) :
    Orientation.IsColorClassOrientation lam o o' ↔
      ∃ rev : ℕ+ → Bool, o' = Orientation.reorientColors o lam rev := Iff.rfl

/-- Characterization of `Orientation.IsColorClassOrientation`: on each color class `lam⁻¹(c)`,
either `o'.tail e = o.tail e` for all `e` of color `c`, or `o'.tail e = o.head e` for all `e` of
color `c`. -/
theorem Orientation.isColorClassOrientation_iff (lam : E(G) → ℕ+) (o o' : G.Orientation) :
    Orientation.IsColorClassOrientation lam o o' ↔
      ∀ c : ℕ+, (∀ e : E(G), lam e = c → o'.tail e = o.tail e) ∨
        (∀ e : E(G), lam e = c → o'.tail e = o.head e) := by
  classical
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨rev, rfl⟩ c
    by_cases hrev : rev c = true
    · exact Or.inr fun e he ↦ by simp [he, hrev]
    · exact Or.inl fun e he ↦ by simp [he, Bool.eq_false_iff.mpr hrev]
  · refine ⟨fun c ↦ !decide (∀ e : E(G), lam e = c → o'.tail e = o.tail e),
      _root_.Graph.Orientation.ext fun e ↦ ?_⟩
    rcases h (lam e) with hkeep | hrev
    · have hdec : decide (∀ e' : E(G), lam e' = lam e → o'.tail e' = o.tail e') = true :=
        decide_eq_true hkeep
      simp only [Orientation.reorientColors_tail, hdec, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      exact hkeep e rfl
    · by_cases hall : ∀ e' : E(G), lam e' = lam e → o'.tail e' = o.tail e'
      · simp only [Orientation.reorientColors_tail, decide_eq_true hall, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        exact hall e rfl
      · simp only [Orientation.reorientColors_tail, decide_eq_false hall, Bool.not_false,
          ↓reduceIte]
        exact hrev e rfl

/-- The orientation `G_{f, λ}` induced by a pot isomorphism `f : PotIso P P'`, reversing color `c`
precisely when `f(c) < 0`. -/
@[expose] def PotIso.orientFor {P P' : Pot} (f : PotIso P P') (o : G.Orientation)
    (lam : E(G) → ℕ+) : G.Orientation :=
  Orientation.reorientColors o lam fun c ↦ decide (f.extendFun (c : ℤ) < 0)

theorem PotIso.orientFor_def {P P' : Pot} (f : PotIso P P') (o : G.Orientation)
    (lam : E(G) → ℕ+) :
    f.orientFor o lam =
      Orientation.reorientColors o lam fun c ↦ decide (f.extendFun (c : ℤ) < 0) := rfl

theorem PotIso.isColorClassOrientation_orientFor {P P' : Pot} (f : PotIso P P')
    (o : G.Orientation) (lam : E(G) → ℕ+) :
    Orientation.IsColorClassOrientation lam o (f.orientFor o lam) :=
  ⟨fun c ↦ decide (f.extendFun (c : ℤ) < 0), rfl⟩

private theorem inducedTile_reorientColors_relabel [Finite E(G)] (o : G.Orientation)
    (lam lam0 : E(G) → ℕ+) (rev : ℕ+ → Bool) (fFun : ℤ → ℤ)
    (hf_neg : ∀ z : ℤ, fFun (-z) = -fFun z)
    (hf_val : ∀ e : E(G),
      fFun (lam e : ℤ) = if rev (lam e) then -(lam0 e : ℤ) else (lam0 e : ℤ))
    (hf_nz : ∀ e : E(G), fFun (lam e : ℤ) ≠ 0) (x : V(G)) :
    Orientation.inducedTile (Orientation.reorientColors o lam rev) lam0 x =
      mapTile fFun (Orientation.inducedTile o lam x) := by
  classical
  ext w
  have hout_eq : ∀ c' : ℕ+,
      (Orientation.inducedTile (Orientation.reorientColors o lam rev) lam0 x).count (c' : ℤ) =
        ((Orientation.inducedTile o lam x).map fFun).count (c' : ℤ) := fun c' ↦ by
    rw [Orientation.count_coe_inducedTile, Multiset.count_map, Orientation.inducedTile_def,
      Multiset.filter_add, Multiset.card_add]
    have hc' : (0 : ℤ) < (c' : ℤ) := pnat_coe_pos c'
    let outF : Finset E(G) :=
      (Orientation.outEdges o x).filter fun e ↦ fFun (lam e : ℤ) = (c' : ℤ)
    let inF : Finset E(G) :=
      (Orientation.inEdges o x).filter fun e ↦ fFun (-(lam e : ℤ)) = (c' : ℤ)
    have hcard_out : (Multiset.filter (fun a ↦ (c' : ℤ) = fFun a)
        ((Orientation.outEdges o x).val.map fun e ↦ (lam e : ℤ))).card = outF.card := by
      rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
      congr 2; ext e; simp [eq_comm]
    have hcard_in : (Multiset.filter (fun a ↦ (c' : ℤ) = fFun a)
        ((Orientation.inEdges o x).val.map fun e ↦ -(lam e : ℤ))).card = inF.card := by
      rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
      congr 2; ext e; simp [eq_comm]
    rw [hcard_out, hcard_in]
    let LHS : Finset E(G) :=
      (Orientation.outEdges (Orientation.reorientColors o lam rev) x).filter fun e ↦ lam0 e = c'
    have hdisj : Disjoint outF inF := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
      simp only [outF, inF, Finset.mem_filter] at he1 he2
      rw [hf_neg] at he2; omega
    have hLHS : LHS = outF ∪ inF := by
      ext e
      simp only [LHS, outF, inF, Finset.mem_union, Finset.mem_filter, Orientation.mem_outEdges,
        Orientation.mem_inEdges, Orientation.reorientColors_tail]
      by_cases hrev : rev (lam e)
      · have hf1 : fFun (lam e : ℤ) = -(lam0 e : ℤ) := by simp [hf_val e, hrev]
        have hf2 : fFun (-(lam e : ℤ)) = (lam0 e : ℤ) := by rw [hf_neg, hf1]; omega
        have hnot : fFun (lam e : ℤ) ≠ (c' : ℤ) := by
          have := pnat_coe_pos (lam0 e); omega
        simp [hrev, hf2, hnot, PNat.coe_inj]
      · have hf1 : fFun (lam e : ℤ) = (lam0 e : ℤ) := by simp [hf_val e, hrev]
        have hf2 : fFun (-(lam e : ℤ)) = -(lam0 e : ℤ) := by rw [hf_neg, hf1]
        have hnot : fFun (-(lam e : ℤ)) ≠ (c' : ℤ) := by
          have := pnat_coe_pos (lam0 e); omega
        simp [hrev, hf1, hnot, PNat.coe_inj]
    change LHS.card = outF.card + inF.card
    rw [hLHS, Finset.card_union_of_disjoint hdisj]
  have hin_eq : ∀ c' : ℕ+,
      (Orientation.inducedTile (Orientation.reorientColors o lam rev) lam0 x).count (-(c' : ℤ)) =
        ((Orientation.inducedTile o lam x).map fFun).count (-(c' : ℤ)) := fun c' ↦ by
    rw [Orientation.count_neg_coe_inducedTile, Multiset.count_map, Orientation.inducedTile_def,
      Multiset.filter_add, Multiset.card_add]
    have hc' : (0 : ℤ) < (c' : ℤ) := pnat_coe_pos c'
    let outF : Finset E(G) :=
      (Orientation.outEdges o x).filter fun e ↦ fFun (lam e : ℤ) = -(c' : ℤ)
    let inF : Finset E(G) :=
      (Orientation.inEdges o x).filter fun e ↦ fFun (-(lam e : ℤ)) = -(c' : ℤ)
    have hcard_out : (Multiset.filter (fun a ↦ -(c' : ℤ) = fFun a)
        ((Orientation.outEdges o x).val.map fun e ↦ (lam e : ℤ))).card = outF.card := by
      rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
      congr 2; ext e; simp [eq_comm]
    have hcard_in : (Multiset.filter (fun a ↦ -(c' : ℤ) = fFun a)
        ((Orientation.inEdges o x).val.map fun e ↦ -(lam e : ℤ))).card = inF.card := by
      rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
      congr 2; ext e; simp [eq_comm]
    rw [hcard_out, hcard_in]
    let LHS : Finset E(G) :=
      (Orientation.inEdges (Orientation.reorientColors o lam rev) x).filter fun e ↦ lam0 e = c'
    have hdisj : Disjoint outF inF := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
      simp only [outF, inF, Finset.mem_filter] at he1 he2
      rw [hf_neg] at he2; omega
    have hLHS : LHS = outF ∪ inF := by
      ext e
      simp only [LHS, outF, inF, Finset.mem_union, Finset.mem_filter, Orientation.mem_outEdges,
        Orientation.mem_inEdges, Orientation.reorientColors_head]
      by_cases hrev : rev (lam e)
      · have hf1 : fFun (lam e : ℤ) = -(lam0 e : ℤ) := by simp [hf_val e, hrev]
        have hf2 : fFun (-(lam e : ℤ)) = (lam0 e : ℤ) := by rw [hf_neg, hf1]; omega
        have hnot : fFun (-(lam e : ℤ)) ≠ -(c' : ℤ) := by
          have := pnat_coe_pos (lam0 e); omega
        simp [hrev, hf1, hnot, PNat.coe_inj]
      · have hf1 : fFun (lam e : ℤ) = (lam0 e : ℤ) := by simp [hf_val e, hrev]
        have hf2 : fFun (-(lam e : ℤ)) = -(lam0 e : ℤ) := by rw [hf_neg, hf1]
        have hnot : fFun (lam e : ℤ) ≠ -(c' : ℤ) := by
          have := pnat_coe_pos (lam0 e); omega
        simp [hrev, hf2, hnot, PNat.coe_inj]
    change LHS.card = outF.card + inF.card
    rw [hLHS, Finset.card_union_of_disjoint hdisj]
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · let c' : ℕ+ := ⟨(-w).natAbs, Int.natAbs_pos.mpr (by omega)⟩
    have hc'w : w = -(c' : ℤ) := by
      have : ((c' : ℕ+) : ℤ) = -w := Int.ofNat_natAbs_of_nonneg (by omega)
      omega
    rw [hc'w]; exact hin_eq c'
  · rw [Orientation.count_zero_inducedTile, mapTile_def]
    change (0 : ℕ) = Multiset.count 0 (Multiset.map fFun (Orientation.inducedTile o lam x))
    symm; rw [Multiset.count_eq_zero, Multiset.mem_map]
    rintro ⟨z, hz, hz0⟩
    obtain ⟨e, -, rfl⟩ | ⟨e, -, rfl⟩ := (Orientation.mem_inducedTile o lam x z).mp hz
    · exact hf_nz e hz0
    · exact hf_nz e (by rw [hf_neg] at hz0; omega)
  · let c' : ℕ+ := ⟨w.natAbs, Int.natAbs_pos.mpr (by omega)⟩
    have hc'w : w = (c' : ℤ) := (Int.ofNat_natAbs_of_nonneg hw.le).symm
    rw [hc'w]; exact hout_eq c'

/-- **Isomorphism invariance (tile identity)**: under `f : PotIso P P'`, the orientation
`f.orientFor o lam` and positive coloring `f.posMap ∘ lam` induce `mapTile f.extendFun` on every
vertex tile. -/
theorem PotIso.inducedTile_orientFor [Finite E(G)] {P P' : Pot} (f : PotIso P P')
    (o : G.Orientation) (lam : E(G) → ℕ+) (x : V(G)) :
    Orientation.inducedTile (f.orientFor o lam) (f.posMap ∘ lam) x =
      mapTile f.extendFun (Orientation.inducedTile o lam x) := by
  have hne : ∀ e : E(G), f.extendFun (lam e : ℤ) ≠ 0 :=
    fun e ↦ f.extendFun_ne_zero (pnat_coe_pos (lam e)).ne'
  refine inducedTile_reorientColors_relabel o lam (f.posMap ∘ lam)
    (fun c ↦ decide (f.extendFun (c : ℤ) < 0)) f.extendFun f.extendFun_neg (fun e ↦ ?_)
    hne x
  by_cases hneg : f.extendFun (lam e : ℤ) < 0
  · simp only [Function.comp_apply, decide_eq_true hneg, ↓reduceIte]
    have := f.coe_posMap_of_neg hneg; omega
  · have hpos : 0 < f.extendFun (lam e : ℤ) := lt_of_le_of_ne (not_lt.mp hneg) (hne e).symm
    simp only [Function.comp_apply, decide_eq_false (not_lt.mpr hpos.le), Bool.false_eq_true,
      ↓reduceIte]
    exact (f.coe_posMap_of_pos hpos).symm

/-- **Isomorphism invariance (pot identity)**: under `f : PotIso P P'`,
`Orientation.inducedPot (f.orientFor o lam) (f.posMap ∘ lam)` equals
`mapPot f.extendFun (Orientation.inducedPot o lam)`. -/
theorem PotIso.inducedPot_orientFor [Finite V(G)] [Finite E(G)] {P P' : Pot} (f : PotIso P P')
    (o : G.Orientation) (lam : E(G) → ℕ+) :
    Orientation.inducedPot (f.orientFor o lam) (f.posMap ∘ lam) =
      mapPot f.extendFun (Orientation.inducedPot o lam) := by
  ext t; simp only [Orientation.mem_inducedPot, mem_mapPot]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨Orientation.inducedTile o lam x, ⟨x, rfl⟩,
      (f.inducedTile_orientFor o lam x).symm.trans hx⟩,
    fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, (f.inducedTile_orientFor o lam x).trans hx⟩⟩

/-- A pot isomorphism preserves realizability of arbitrary multigraphs `H : Graph α' β'`. -/
theorem PotIso.realizes_iff {P P' : Pot} (f : PotIso P P') (H : Graph α' β') :
    P.Realizes H ↔ P'.Realizes H := by
  have hfwd : ∀ {Q Q' : Pot}, PotIso Q Q' → Q.Realizes H → Q'.Realizes H := by
    rintro Q Q' g ⟨hc, hV, hE, o, lam, hsub⟩
    refine ⟨hc, hV, hE, g.orientFor o lam, g.posMap ∘ lam, ?_⟩
    calc Orientation.inducedPot (g.orientFor o lam) (g.posMap ∘ lam)
        = mapPot g.extendFun (Orientation.inducedPot o lam) := g.inducedPot_orientFor o lam
      _ ⊆ mapPot g.extendFun Q := mapPot_mono g.extendFun hsub
      _ = Q' := g.mapPot_extendFun
  exact ⟨hfwd f, hfwd f.symm⟩

/-- A pot isomorphism preserves scenario `i` realizations for all `i : ℕ`. -/
theorem PotIso.realizesIn_iff {P P' : Pot} (f : PotIso P P') (i : ℕ) (H : Graph α' β') :
    P.RealizesIn i H ↔ P'.RealizesIn i H := by
  rcases i with _ | _ | _ | _ | i
  · exact Iff.rfl
  · exact f.realizes_iff H
  · rw [Pot.realizesIn_two_iff, Pot.realizesIn_two_iff, f.realizes_iff H]
    refine and_congr_right fun _ ↦ forall_congr' fun K ↦ ?_
    rw [f.realizes_iff K]
  · rw [Pot.realizesIn_three_iff, Pot.realizesIn_three_iff, f.realizes_iff H]
    refine and_congr_right fun _ ↦ forall_congr' fun K ↦ ?_
    rw [f.realizes_iff K]
  · exact Iff.rfl

/-- A pot isomorphism preserves biminimality in every scenario `i : ℕ`. -/
theorem PotIso.isBiminimal_iff {P P' : Pot} (f : PotIso P P') (i : ℕ) (H : Graph α' β') :
    P.IsBiminimal i H ↔ P'.IsBiminimal i H := by
  simp only [Pot.isBiminimal_def, f.realizesIn_iff i H, f.card_eq, f.card_bondColors_eq]

/-- Pot isomorphism `Pot.IsIso` preserves `Pot.Realizes`. -/
theorem Pot.IsIso.realizes_iff {P P' : Pot} (h : P.IsIso P') (H : Graph α' β') :
    P.Realizes H ↔ P'.Realizes H := h.elim fun f ↦ f.realizes_iff H

/-- Pot isomorphism `Pot.IsIso` preserves `Pot.RealizesIn`. -/
theorem Pot.IsIso.realizesIn_iff {P P' : Pot} (h : P.IsIso P') (i : ℕ) (H : Graph α' β') :
    P.RealizesIn i H ↔ P'.RealizesIn i H := h.elim fun f ↦ f.realizesIn_iff i H

/-- Pot isomorphism `Pot.IsIso` preserves `Pot.IsBiminimal`. -/
theorem Pot.IsIso.isBiminimal_iff {P P' : Pot} (h : P.IsIso P') (i : ℕ) (H : Graph α' β') :
    P.IsBiminimal i H ↔ P'.IsBiminimal i H := h.elim fun f ↦ f.isBiminimal_iff i H

/-- Monotonicity of `RealizesIn i` downward to a realizing sub-pot (`1 ≤ i ≤ 3`). -/
theorem Pot.RealizesIn.of_subset {i : ℕ} {P' P : Pot} {G : Graph α β}
    (hsub : P' ⊆ P) (hi : P.RealizesIn i G) (hreal : P'.Realizes G) : P'.RealizesIn i G := by
  rcases i with _ | _ | _ | _ | i
  · exact False.elim hi
  · exact hreal
  · exact ⟨hreal, fun H hH ↦ hi.2 H (hH.mono hsub)⟩
  · exact ⟨hreal, fun H hH hcard ↦ hi.2 H (hH.mono hsub) hcard⟩
  · exact False.elim hi

/-- **Isomorphism invariance (relabeling, reorientation, and pullback)**: starting from an
`i`-realization `(o, lam)` of `G`, relabeling bond colors along a bijection
`g : (Orientation.inducedPot o lam).bondColors ≃ X`, applying a `λ`-orientation map `o'`, and
pulling back along `ρ : G.Iso G` yields an `i`-realization `(Orientation.comapIso o' ρ, lam')`
whose induced pot is isomorphic to `Orientation.inducedPot o lam` and has bond colors `X`. -/
theorem Orientation.realizesIn_relabel_reorient_comapIso [Finite V(G)] [Finite E(G)]
    {i : ℕ} {o : G.Orientation} {lam : E(G) → ℕ+}
    (hreal : (Orientation.inducedPot o lam).RealizesIn i G) {X : Finset ℕ+}
    (g : (Orientation.inducedPot o lam).bondColors ≃ X) {o' : G.Orientation}
    (ho' : Orientation.IsColorClassOrientation lam o o') (ρ : G.Iso G) :
    let lam' : E(G) → ℕ+ := fun e ↦
      (g ⟨lam (ρ.edgeEquiv e),
        (Orientation.mem_bondColors_inducedPot_iff o lam _).mpr ⟨ρ.edgeEquiv e, rfl⟩⟩).1
    (Orientation.inducedPot (Orientation.comapIso o' ρ) lam').RealizesIn i G ∧
      Pot.IsIso (Orientation.inducedPot o lam)
        (Orientation.inducedPot (Orientation.comapIso o' ρ) lam') ∧
      (Orientation.inducedPot (Orientation.comapIso o' ρ) lam').bondColors = X := by
  classical
  let P := Orientation.inducedPot o lam
  let lam0 : E(G) → ℕ+ := fun e ↦
    (g ⟨lam e, (Orientation.mem_bondColors_inducedPot_iff o lam _).mpr ⟨e, rfl⟩⟩).1
  let P' := Orientation.inducedPot o' lam0
  have hpot_eq : Orientation.inducedPot (Orientation.comapIso o' ρ) (fun e ↦
      (g ⟨lam (ρ.edgeEquiv e),
        (Orientation.mem_bondColors_inducedPot_iff o lam _).mpr
          ⟨ρ.edgeEquiv e, rfl⟩⟩).1) = P' := by
    change Orientation.inducedPot (Orientation.comapIso o' ρ) (lam0 ∘ ρ.edgeEquiv) =
      Orientation.inducedPot o' lam0
    exact Orientation.inducedPot_comapIso o' ρ lam0
  have hX : P'.bondColors = X := by
    ext x; simp only [P', Orientation.mem_bondColors_inducedPot_iff o' lam0 x]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨e, rfl⟩; exact (g _).2
    · obtain ⟨⟨c, hc⟩, hgc⟩ := g.surjective ⟨x, hx⟩
      obtain ⟨e, rfl⟩ := (Orientation.mem_bondColors_inducedPot_iff o lam c).mp hc
      exact ⟨e, congrArg Subtype.val hgc⟩
  obtain ⟨rev, rfl⟩ := ho'
  let absColor (z : ℤ) : ℕ+ := Nat.toPNat' z.natAbs
  have hmem_absColor : ∀ {z : ℤ}, z ∈ P.signedColors → absColor z ∈ P.bondColors := by
    intro z hz
    obtain ⟨d, hd, hd_eq⟩ := Pot.mem_signedColors.mp hz
    have hcd : absColor z = d := PNat.coe_inj.mp (by
      have hz0 : z ≠ 0 := fun h0 ↦ P.zero_notMem_signedColors (h0 ▸ hz)
      rw [PNat.toPNat'_coe (Int.natAbs_pos.mpr hz0)]
      rcases hd_eq with h | h <;> rw [h] <;> simp)
    exact hcd ▸ hd
  let gFun (c : ℕ+) : ℤ :=
    if hc : c ∈ P.bondColors then ((g ⟨c, hc⟩ : X) : ℕ+) else 1
  have hgFun_pos : ∀ c : ℕ+, 0 < gFun c := fun c ↦ by
    by_cases hc : c ∈ P.bondColors
    · simp only [gFun, dite_eq_left hc]; exact pnat_coe_pos _
    · simp only [gFun, dite_eq_right hc]; omega
  have hgFun_eq : ∀ {c₁ c₂ : ℕ+}, gFun c₁ = gFun c₂ →
      c₁ ∈ P.bondColors → c₂ ∈ P.bondColors → c₁ = c₂ := fun heq hc₁ hc₂ ↦ by
    simp only [gFun, dite_eq_left hc₁, dite_eq_left hc₂] at heq
    exact congrArg Subtype.val (g.injective (Subtype.ext (PNat.coe_inj.mp (Int.ofNat.inj heq))))
  let fFun : ℤ → ℤ := fun z ↦
    if z ∈ P.signedColors then
      let c := absColor z
      ((if rev c then -1 else 1) * (if 0 < z then 1 else -1)) * gFun c
    else z
  have hfFun_of_mem : ∀ {z : ℤ}, z ∈ P.signedColors →
      fFun z = (if rev (absColor z) then (-1 : ℤ) else 1) * (if 0 < z then 1 else -1) *
        gFun (absColor z) := fun hz ↦ ite_eq_left hz
  have hfFun_neg : ∀ z : ℤ, fFun (-z) = -fFun z := fun z ↦ by
    by_cases hz : z ∈ P.signedColors
    · have hnz : -z ∈ P.signedColors := Pot.neg_mem_signedColors.mpr hz
      have hz0 : z ≠ 0 := fun h0 ↦ P.zero_notMem_signedColors (h0 ▸ hz)
      have habs : absColor (-z) = absColor z := by simp [absColor, Int.natAbs_neg]
      rw [hfFun_of_mem hnz, hfFun_of_mem hz, habs]
      rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · simp [hlt, show ¬ (0 < z) by omega]
      · exact absurd rfl hz0
      · simp [hgt, show ¬ (z < 0) by omega]
    · have hnz : -z ∉ P.signedColors := fun h ↦ hz (by simpa using Pot.neg_mem_signedColors.mp h)
      have h1 : fFun z = z := ite_eq_right hz
      have h2 : fFun (-z) = -z := ite_eq_right hnz
      rw [h1, h2]
  have hfFun_mem : ∀ z ∈ P.signedColors, fFun z ∈ P'.signedColors := fun z hz ↦ by
    rw [hfFun_of_mem hz, Pot.mem_signedColors, hX]
    have hc := hmem_absColor hz
    refine ⟨(g ⟨absColor z, hc⟩).1, (g ⟨absColor z, hc⟩).2, ?_⟩
    have hg : gFun (absColor z) = ((g ⟨absColor z, hc⟩ : ℕ+) : ℤ) := dite_eq_left hc
    rw [hg]
    split_ifs <;> simp
  have hfFun_inj : Set.InjOn fFun (P.signedColors : Set ℤ) := by
    intro z₁ hz₁ z₂ hz₂ heq
    rw [hfFun_of_mem hz₁, hfFun_of_mem hz₂] at heq
    have hz₁_ne : z₁ ≠ 0 := fun h ↦ P.zero_notMem_signedColors (h ▸ hz₁)
    have hz₂_ne : z₂ ≠ 0 := fun h ↦ P.zero_notMem_signedColors (h ▸ hz₂)
    let c₁ := absColor z₁
    let c₂ := absColor z₂
    have hv₁ := hgFun_pos c₁
    have hv₂ := hgFun_pos c₂
    have habs : |(if rev c₁ then (-1 : ℤ) else 1) * (if 0 < z₁ then 1 else -1) * gFun c₁| =
        |(if rev c₂ then (-1 : ℤ) else 1) * (if 0 < z₂ then 1 else -1) * gFun c₂| :=
      congrArg abs heq
    have hv_eq : gFun c₁ = gFun c₂ := by
      have h1 : |(if rev c₁ then (-1 : ℤ) else 1) * (if 0 < z₁ then 1 else -1) * gFun c₁| =
          gFun c₁ := by split_ifs <;> simp [abs_of_pos hv₁]
      have h2 : |(if rev c₂ then (-1 : ℤ) else 1) * (if 0 < z₂ then 1 else -1) * gFun c₂| =
          gFun c₂ := by split_ifs <;> simp [abs_of_pos hv₂]
      exact h1.symm.trans (habs.trans h2)
    have hc_eq : c₁ = c₂ := hgFun_eq hv_eq (hmem_absColor hz₁) (hmem_absColor hz₂)
    have hznat : z₁.natAbs = z₂.natAbs := by
      have hcval := congrArg PNat.val hc_eq
      change (absColor z₁ : ℕ) = (absColor z₂ : ℕ) at hcval
      rwa [PNat.toPNat'_coe (Int.natAbs_pos.mpr hz₁_ne),
        PNat.toPNat'_coe (Int.natAbs_pos.mpr hz₂_ne)] at hcval
    change (if rev c₁ then (-1 : ℤ) else 1) * (if 0 < z₁ then 1 else -1) * gFun c₁ =
      (if rev c₂ then (-1 : ℤ) else 1) * (if 0 < z₂ then 1 else -1) * gFun c₂ at heq
    rw [hc_eq] at heq
    rcases lt_trichotomy z₁ 0 with h1 | rfl | h1 <;>
      rcases lt_trichotomy z₂ 0 with h2 | rfl | h2
    · exact (Int.natAbs_eq_natAbs_iff.mp hznat).elim id fun h ↦ by omega
    · exact absurd rfl hz₂_ne
    · have heq' : (if rev c₂ then (-1 : ℤ) else 1) * (-1) * gFun c₂ =
          (if rev c₂ then (-1 : ℤ) else 1) * (1) * gFun c₂ := by
        simpa [show ¬ (0 < z₁) by omega, h2] using heq
      split_ifs at heq' <;> omega
    · exact absurd rfl hz₁_ne
    · exact absurd rfl hz₁_ne
    · exact absurd rfl hz₁_ne
    · have heq' : (if rev c₂ then (-1 : ℤ) else 1) * (1) * gFun c₂ =
          (if rev c₂ then (-1 : ℤ) else 1) * (-1) * gFun c₂ := by
        simpa [h1, show ¬ (0 < z₂) by omega] using heq
      split_ifs at heq' <;> omega
    · exact absurd rfl hz₂_ne
    · exact (Int.natAbs_eq_natAbs_iff.mp hznat).elim id fun h ↦ by omega
  have hcard_signed : Fintype.card P.signedColors = Fintype.card P'.signedColors := by
    simp only [Fintype.card_coe]
    rw [Pot.card_signedColors, Pot.card_signedColors, hX]
    have hc : P.bondColors.card = X.card := by simpa using Fintype.card_congr g
    omega
  let fMap : P.signedColors → P'.signedColors := fun z ↦ ⟨fFun z.1, hfFun_mem z.1 z.2⟩
  have hfMap_inj : Function.Injective fMap := fun a b h ↦
    Subtype.ext (hfFun_inj a.2 b.2 (congrArg Subtype.val h))
  have hfMap_bij : Function.Bijective fMap :=
    (Fintype.bijective_iff_injective_and_card fMap).mpr ⟨hfMap_inj, hcard_signed⟩
  let fEquiv : P.signedColors ≃ P'.signedColors := Equiv.ofBijective fMap hfMap_bij
  have htile_eq : ∀ x : V(G),
      Orientation.inducedTile (Orientation.reorientColors o lam rev) lam0 x =
        mapTile fFun (Orientation.inducedTile o lam x) := by
    intro x
    refine inducedTile_reorientColors_relabel o lam lam0 rev fFun hfFun_neg (fun e ↦ ?_)
      (fun e h0 ↦ ?_) x
    · have he_mem : (lam e : ℤ) ∈ P.signedColors :=
        Pot.mem_signedColors.mpr
          ⟨lam e, (Orientation.mem_bondColors_inducedPot_iff o lam _).mpr ⟨e, rfl⟩, Or.inl rfl⟩
      have hpos_e : (0 : ℤ) < (lam e : ℤ) := pnat_coe_pos (lam e)
      have hc_eq : absColor (lam e : ℤ) = lam e := by
        apply PNat.coe_inj.mp; simp [absColor]
      rw [hfFun_of_mem he_mem, hc_eq]
      have hbc : lam e ∈ P.bondColors :=
        (Orientation.mem_bondColors_inducedPot_iff o lam _).mpr ⟨e, rfl⟩
      have hg_lam : gFun (lam e) = ((lam0 e : ℕ+) : ℤ) := by
        change (if hc : lam e ∈ P.bondColors then (((g ⟨lam e, hc⟩ : X) : ℕ+) : ℤ) else 1) =
          ((lam0 e : ℕ+) : ℤ)
        rw [dite_eq_left hbc]
      rw [hg_lam, ite_eq_left hpos_e, mul_one]
      split_ifs <;> omega
    · have hc_mem : (lam e : ℤ) ∈ P.signedColors :=
        Pot.mem_signedColors.mpr
          ⟨lam e, (Orientation.mem_bondColors_inducedPot_iff o lam _).mpr ⟨e, rfl⟩, Or.inl rfl⟩
      exact P'.zero_notMem_signedColors (h0 ▸ hfFun_mem _ hc_mem)
  have hmap_pot : mapPot fFun P = P' := by
    ext t; simp only [mem_mapPot, P, P', Orientation.mem_inducedPot]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, (htile_eq x).trans hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨Orientation.inducedTile o lam x, ⟨x, rfl⟩, (htile_eq x).symm.trans hx⟩⟩
  let f : PotIso P P' :=
    { toEquiv := fEquiv
      map_neg' := fun z ↦ by
        change fFun (-z.1) = -fFun z.1; exact hfFun_neg z.1
      map_pot' := by
        refine Eq.trans ?_ hmap_pot
        apply Finset.image_congr; intro t ht; apply Multiset.map_congr rfl
        intro z hz; by_cases hzp : z ∈ P.signedColors
        · simp [hzp, fEquiv, fMap]
        · exfalso
          have hz0 : z = 0 := by_contra fun hz0 ↦ hzp (Pot.mem_signedColors_of_mem ht hz hz0)
          obtain ⟨x, rfl⟩ := (Orientation.mem_inducedPot o lam t).mp ht
          exact Orientation.zero_notMem_inducedTile o lam x (hz0 ▸ hz) }
  have hiso : P.IsIso P' := ⟨f⟩
  have hreal' : P'.RealizesIn i G := (hiso.realizesIn_iff i G).mp hreal
  have heq_pot :
      Orientation.inducedPot (Orientation.comapIso (Orientation.reorientColors o lam rev) ρ)
      (fun e ↦ (g ⟨lam (ρ.edgeEquiv e),
        (Orientation.mem_bondColors_inducedPot_iff o lam (lam (ρ.edgeEquiv e))).mpr
          ⟨ρ.edgeEquiv e, rfl⟩⟩).1) = P' := hpot_eq
  dsimp only
  rw [heq_pot]
  exact ⟨hreal', hiso, hX⟩

/-- Specialization of `Orientation.realizesIn_relabel_reorient_comapIso` to an ambient map
`g : ℕ+ → ℕ+` injective on `(Orientation.inducedPot o lam).bondColors`. -/
theorem Orientation.realizesIn_relabel_perm_reorient_comapIso [Finite V(G)] [Finite E(G)]
    {i : ℕ} {o : G.Orientation} {lam : E(G) → ℕ+}
    (hreal : (Orientation.inducedPot o lam).RealizesIn i G) {g : ℕ+ → ℕ+}
    (hg : Set.InjOn g ((Orientation.inducedPot o lam).bondColors : Set ℕ+))
    {o' : G.Orientation} (ho' : Orientation.IsColorClassOrientation lam o o') (ρ : G.Iso G) :
    (Orientation.inducedPot (Orientation.comapIso o' ρ)
        (fun e ↦ g (lam (ρ.edgeEquiv e)))).RealizesIn i G ∧
      Pot.IsIso (Orientation.inducedPot o lam)
        (Orientation.inducedPot (Orientation.comapIso o' ρ)
          (fun e ↦ g (lam (ρ.edgeEquiv e)))) ∧
      (Orientation.inducedPot (Orientation.comapIso o' ρ)
          (fun e ↦ g (lam (ρ.edgeEquiv e)))).bondColors =
        (Orientation.inducedPot o lam).bondColors.image g := by
  classical
  let X := (Orientation.inducedPot o lam).bondColors.image g
  let gEquiv : (Orientation.inducedPot o lam).bondColors ≃ X :=
    Equiv.ofBijective (fun c ↦ ⟨g c.1, Finset.mem_image_of_mem g c.2⟩)
      ⟨fun a b h ↦ Subtype.ext (hg a.2 b.2 (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨⟨c, hc⟩, rfl⟩⟩
  have h := Orientation.realizesIn_relabel_reorient_comapIso hreal gEquiv ho' ρ
  have hlam : (fun e ↦ (gEquiv ⟨lam (ρ.edgeEquiv e),
      (Orientation.mem_bondColors_inducedPot_iff o lam _).mpr ⟨ρ.edgeEquiv e, rfl⟩⟩).1) =
      (fun e ↦ g (lam (ρ.edgeEquiv e))) := rfl
  simpa [hlam, X] using h

end OrientationMapsAndInvariance

/-! ### Positive and Negative Pot-Isomorphism Witnesses -/

section Witnesses

-- Positive witness: `{{1}, {-1}}` is pot-isomorphic to `{{2}, {-2}}` (and also to `{{-2}, {2}}`
-- with reversed signs).
example :
    let P : Pot := {({(1 : ℤ)} : Tile), {(-1 : ℤ)}}
    let P' : Pot := {({(2 : ℤ)} : Tile), {(-2 : ℤ)}}
    P.IsIso P' := by
  intro P P'
  have hsP : P.signedColors = {(1 : ℤ), -1} := by decide
  have hsP' : P'.signedColors = {(2 : ℤ), -2} := by decide
  let toFun : P.signedColors → P'.signedColors := fun z ↦
    ⟨if z.1 = 1 then -2 else 2, by rw [hsP']; split_ifs <;> decide⟩
  let invFun : P'.signedColors → P.signedColors := fun w ↦
    ⟨if w.1 = -2 then 1 else -1, by rw [hsP]; split_ifs <;> decide⟩
  let e : P.signedColors ≃ P'.signedColors :=
    { toFun := toFun, invFun := invFun
      left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (by
        rw [hsP] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [toFun, invFun])
      right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by
        rw [hsP'] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp [toFun, invFun]) }
  refine ⟨{ toEquiv := e, map_neg' := fun ⟨z, hz⟩ ↦ ?_, map_pot' := ?_ }⟩
  · rw [hsP] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [e, toFun]
  · ext t
    simp only [mem_mapPot, Finset.mem_insert, Finset.mem_singleton, P, P']
    constructor
    · rintro ⟨s, rfl | rfl, rfl⟩
      · right; simp [mapTile_def, e, toFun]
      · left; simp [mapTile_def, e, toFun]
    · rintro (rfl | rfl)
      · exact ⟨{(-1 : ℤ)}, Or.inr rfl, by simp [mapTile_def, e, toFun]⟩
      · exact ⟨{(1 : ℤ)}, Or.inl rfl, by simp [mapTile_def, e, toFun]⟩

-- Negative witness: `{{1, 2}, {-1, -1}, {-2, -2}}` and `{{1, -1}, {2, -2}, {-1, -2}}` are not
-- pot-isomorphic (the first has two tiles with repeated labels, the second has none).
example :
    let P₁ : Pot := {({(1 : ℤ), 2} : Tile), {(-1 : ℤ), -1}, {(-2 : ℤ), -2}}
    let P₂ : Pot := {({(1 : ℤ), -1} : Tile), {(2 : ℤ), -2}, {(-1 : ℤ), -2}}
    ¬ P₁.IsIso P₂ := by
  rintro P₁ P₂ ⟨f⟩
  have hmem : ({(-1 : ℤ), -1} : Tile) ∈ P₁ := by decide
  have himg : mapTile f.extendFun ({(-1 : ℤ), -1} : Tile) ∈ P₂ :=
    (congrArg (_ ∈ ·) f.mapPot_extendFun).mp (mem_mapPot.mpr ⟨_, hmem, rfl⟩)
  have hmap : mapTile f.extendFun ({(-1 : ℤ), -1} : Tile) =
      ({f.extendFun (-1), f.extendFun (-1)} : Tile) := rfl
  rw [hmap] at himg
  let w := f.extendFun (-1)
  have hnodup : ∀ t ∈ P₂, t.Nodup := by decide
  have hno : ({w, w} : Tile).Nodup := hnodup _ himg
  simp [Multiset.insert_eq_cons] at hno

end Witnesses

end PaperLib.TileAssembly

