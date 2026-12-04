/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability

/-!
# Anderson–Gersten Bisimplicial Bar Collapse and Non-Regular Nilpotent Sharpness

Following D. W. Anderson (*Comment. Math. Helv.* **47** (1972), 314–326; *Algebraic K-Theory I*,
Lecture Notes in Math. **341** (1973), 57–72), S. M. Gersten (*J. Algebra* **18** (1971), 51–88),
and C. A. Weibel (*The K-Book*, AMS, 2013, Ch. IV, §11), this module develops under standard Lean
axioms (`[propext, Classical.choice, Quot.sound]` only) the unconditional degree-zero
classifying-bar homology isomorphism, the bisimplicial Anderson–Gersten `E¹` horizontal differential
and `E²`-page collapse under `𝔸¹`-invariance on group homology, and an explicit non-regular
dual-number nilpotent obstruction in degree `1`:

## Main definitions

* `PaperLib.Algebra.KTheory.KaroubiComparison.AndersonGerstenComparison.barAugmentation`,
  `PaperLib.Algebra.KTheory.KaroubiComparison.AndersonGerstenComparison.barHomologyZeroEquivInt`:
  degree-zero augmentation chain map and canonical isomorphism `SimplicialBarHomology G 0 ≃+ ℤ`
  for any simplicial group `G`.
* `PaperLib.Algebra.KTheory.KaroubiComparison.AndersonGerstenComparison.levelBarHorizDiff`,
  `PaperLib.Algebra.KTheory.KaroubiComparison.AndersonGerstenComparison.originIncl`:
  alternating horizontal face differential `d¹_{p, q} : H_q(W̄(const G_{p+1}), ℤ) →+
  H_q(W̄(const G_p), ℤ)` and iterated vertex-zero degeneracy inclusion `G_0 →* G_p`.

## Main results

* `barDiff_zero_eq_zero`, `mapBarHomology_zero_bijective`, `arithToDeltaBarHom_zero_bijective`:
  unconditional vanishing of `barDiff G 0`, bijectivity of `mapBarHomology f 0` along arbitrary
  simplicial group homomorphisms, and bijectivity of `arithToDeltaBarHom F₀ N 0`.
* `levelBarHorizDiff_comp_zero` and `face_comp_originIncl`: chain-complex property `d¹ ∘ d¹ = 0`
  under `HasFaceLaw G` and universal face retraction `(G.face p j).comp (originIncl G (p + 1)) =
  originIncl G p`.
* `anderson_e2_collapse` and `anderson_e2_collapse_zero`: whenever `originIncl G p` induces a
  bijection on `H_q` for all `p`, `d¹_{2m, q} = 0`, `d¹_{2m+1, q}` is an isomorphism, and the
  `E²`-page vanishes identically in all positive columns `p + 1 ≥ 1`.
* `exists_infinite_order_ker_arithToDelta_dualInt` and
  `not_injective_arithToDelta_barOne_dualInt`: over the non-regular ring `DualNumber ℤ` and every
  rank `N ≥ 1`, the arithmetic-to-bar comparison map in degree `1` contains an infinite-order
  element in its kernel, proving regularity of `𝓞 F₀` is indispensable.

## References

* D. W. Anderson, *Relationship among K-theories*, Lecture Notes in Math. **341** (1973), 57–72.
* S. M. Gersten, *On Mayer–Vietoris functors and algebraic K-theory*, J. Algebra **18** (1971),
  51–88.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics **145**, American Mathematical Society, 2013.
-/

public noncomputable section

open CategoryTheory DualNumber IsDedekindDomain Matrix NumberField
open PaperLib.Algebra.KTheory.HomologyStability (trivialGLRep)
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialBarHurewicz
open PaperLib.Algebra.KTheory.KaroubiComparison.SimplicialGroupHomotopy
open PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability
open scoped BigOperators NumberField
open scoped PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialBarHurewicz

namespace PaperLib.Algebra.KTheory.KaroubiComparison.AndersonGerstenComparison

universe u v

/-! ### 1. Unconditional Degree-Zero Classifying-Bar Homology Isomorphism -/

/-- Every `0`-simplex of `BarSimplex G 0` equals `barBase G 0` (`\label{thm:kc-agc-deg-zero}`). -/
theorem barSimplex_zero_eq_base (G : SimplicialGroup.{u}) (w : BarSimplex G 0) :
    w = barBase G 0 :=
  funext fun i ↦ Fin.elim0 i

/-- Unconditional vanishing `barDiff G 0 = 0` for every simplicial group `G`
(`\label{thm:kc-agc-deg-zero}`). -/
theorem barDiff_zero_eq_zero (G : SimplicialGroup.{u}) : barDiff G 0 = 0 := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  change barDiff G 0 (Finsupp.single w (1 : ℤ)) = 0
  rw [barDiff_single, Fin.sum_univ_two,
    barSimplex_zero_eq_base G (barFace G 0 0 w),
    barSimplex_zero_eq_base G (barFace G 0 1 w),
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul, add_neg_cancel]

/-- Degree-zero integral augmentation `(BarSimplex G 0 →₀ ℤ) →ₗ[ℤ] ℤ` summing coefficients
(`\label{def:kc-agc-deg-zero}`). -/
@[expose] def barAugmentation (G : SimplicialGroup.{u}) : (BarSimplex G 0 →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun _ ↦ LinearMap.id

private theorem single_barBase_barAugmentation (G : SimplicialGroup.{u})
    (z : BarSimplex G 0 →₀ ℤ) :
    Finsupp.single (barBase G 0) (barAugmentation G z) = z := by
  refine Finsupp.induction_linear z (by simp)
    (fun a b ha hb ↦ by rw [map_add, Finsupp.single_add, ha, hb]) fun w c ↦ ?_
  rw [barSimplex_zero_eq_base G w]
  unfold barAugmentation
  simp

/-- Canonical additive isomorphism `SimplicialBarHomology G 0 ≃+ ℤ` induced by `barAugmentation`
(`\label{def:kc-agc-deg-zero}`). -/
@[expose] def barHomologyZeroEquivInt (G : SimplicialGroup.{u}) :
    SimplicialBarHomology G 0 ≃+ ℤ :=
  (LinearEquiv.ofBijective
    (Submodule.liftQ (LinearMap.range (barDiff G 0)) (barAugmentation G) (by
      rw [barDiff_zero_eq_zero, LinearMap.range_zero]
      exact bot_le))
    ⟨fun x y hxy ↦ by
      obtain ⟨zx, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (barDiff G 0)) x
      obtain ⟨zy, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (barDiff G 0)) y
      have haug : barAugmentation G zx = barAugmentation G zy := hxy
      rw [← single_barBase_barAugmentation G zx, ← single_barBase_barAugmentation G zy, haug],
     fun n ↦ ⟨Submodule.Quotient.mk (Finsupp.single (barBase G 0) n), by
      change barAugmentation G (Finsupp.single (barBase G 0) n) = n
      unfold barAugmentation
      simp⟩⟩).toAddEquiv

/-- Naturality of `barHomologyZeroEquivInt` along any `f : SimplicialGroupHom G H`
(`\label{thm:kc-agc-deg-zero}`). -/
theorem barHomologyZeroEquivInt_mapBarHomology {G : SimplicialGroup.{u}}
    {H : SimplicialGroup.{v}} (f : SimplicialGroupHom G H) (x : SimplicialBarHomology G 0) :
    barHomologyZeroEquivInt H (mapBarHomology f 0 x) = barHomologyZeroEquivInt G x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (barDiff G 0)) x
  change barAugmentation H (Finsupp.mapDomain (mapBarSimplex f 0) z) = barAugmentation G z
  refine Finsupp.induction_linear z (by simp)
    (fun a b ha hb ↦ by rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]) fun w c ↦ ?_
  rw [Finsupp.mapDomain_single]
  unfold barAugmentation
  simp

/-- Every morphism `f : SimplicialGroupHom G H` induces a bijection on degree-zero bar homology
(`\label{thm:kc-agc-deg-zero}`). -/
theorem mapBarHomology_zero_bijective {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) :
    Function.Bijective (mapBarHomology f 0) :=
  ⟨fun x y hxy ↦ (barHomologyZeroEquivInt G).injective (by
    rw [← barHomologyZeroEquivInt_mapBarHomology f x,
      ← barHomologyZeroEquivInt_mapBarHomology f y, hxy]),
   fun y ↦ ⟨(barHomologyZeroEquivInt G).symm (barHomologyZeroEquivInt H y),
    (barHomologyZeroEquivInt H).injective (by
      rw [barHomologyZeroEquivInt_mapBarHomology, AddEquiv.apply_symm_apply])⟩⟩

/-- Unconditional bijectivity of `arithToDeltaBarHom F₀ N 0` across all fields `F₀` and ranks `N`
(`\label{thm:kc-agc-deg-zero}`). -/
theorem arithToDeltaBarHom_zero_bijective (F₀ : Type) [Field F₀] (N : ℕ) :
    Function.Bijective (arithToDeltaBarHom F₀ N 0) :=
  (mapBarHomology_zero_bijective (arithConstToDelta (𝓞 F₀) N)).comp
    (constGroupHomologyAddEquiv (GL (Fin N) (𝓞 F₀)) 0).bijective

/-! ### 2. Bisimplicial Anderson–Gersten Horizontal Differential and `E²`-Collapse -/

/-- Alternating horizontal face differential `d¹_{p, q} : H_q(W̄(const G_{p+1}), ℤ) →+
H_q(W̄(const G_p), ℤ)` of the bisimplicial classifying bar construction of `G`
(`\label{def:kc-agc-spectral}`). -/
@[expose] def levelBarHorizDiff (G : SimplicialGroup.{u}) (p q : ℕ) :
    SimplicialBarHomology (constSimplicialGroup (G.obj (p + 1))) q →+
      SimplicialBarHomology (constSimplicialGroup (G.obj p)) q where
  toFun x :=
    ∑ j : Fin (p + 2), (-1 : ℤ) ^ j.val • mapBarHomology (mapConstSimplicial (G.face p j)) q x
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]

/-- Pointwise evaluation of `levelBarHorizDiff G p q` (`\label{def:kc-agc-spectral}`). -/
@[simp]
theorem levelBarHorizDiff_apply (G : SimplicialGroup.{u}) (p q : ℕ)
    (x : SimplicialBarHomology (constSimplicialGroup (G.obj (p + 1))) q) :
    levelBarHorizDiff G p q x =
      ∑ j : Fin (p + 2),
        (-1 : ℤ) ^ j.val • mapBarHomology (mapConstSimplicial (G.face p j)) q x :=
  rfl

/-- Horizontal chain-complex identity `d¹_{p, q} ∘ d¹_{p+1, q} = 0` whenever `HasFaceLaw G` holds
(`\label{thm:kc-agc-collapse}`). -/
theorem levelBarHorizDiff_comp_zero (G : SimplicialGroup.{u}) (hFace : HasFaceLaw G) (p q : ℕ) :
    (levelBarHorizDiff G p q).comp (levelBarHorizDiff G (p + 1) q) = 0 := by
  ext x
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, levelBarHorizDiff_apply, map_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ (a : Fin (p + 2)) (b : Fin (p + 3)),
      mapBarHomology (mapConstSimplicial (G.face p a)) q
          ((-1 : ℤ) ^ b.val • mapBarHomology (mapConstSimplicial (G.face (p + 1) b)) q x) =
        (-1 : ℤ) ^ b.val •
          mapBarHomology (mapConstSimplicial ((G.face p a).comp (G.face (p + 1) b))) q x := by
    intro a b
    rw [map_zsmul, ← AddMonoidHom.comp_apply, ← mapBarHomology_comp]
    rfl
  let T : Fin (p + 2) → Fin (p + 3) →
      SimplicialBarHomology (constSimplicialGroup (G.obj p)) q := fun a b ↦
    ((-1 : ℤ) ^ (a.val + b.val)) •
      mapBarHomology (mapConstSimplicial ((G.face p a).comp (G.face (p + 1) b))) q x
  have houter : ∀ a : Fin (p + 2),
      ∑ b : Fin (p + 3),
          (-1 : ℤ) ^ a.val •
            mapBarHomology (mapConstSimplicial (G.face p a)) q
              ((-1 : ℤ) ^ b.val • mapBarHomology (mapConstSimplicial (G.face (p + 1) b)) q x) =
        ∑ b : Fin (p + 3), T a b := by
    intro a
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hterm, smul_smul, ← pow_add]
  simp_rw [houter]
  change (∑ a : Fin (p + 2), ∑ b : Fin (p + 3), T a b) = 0
  have hsplit : (∑ a : Fin (p + 2), ∑ b : Fin (p + 3), T a b) =
      (∑ a : Fin (p + 2), ∑ b : Fin (p + 3), if a.val < b.val then T a b else 0) +
        (∑ a : Fin (p + 2), ∑ b : Fin (p + 3), if b.val ≤ a.val then T a b else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hlt : a.val < b.val
    · have hnot : ¬ (b.val ≤ a.val) := not_le_of_gt hlt
      simp [hlt, hnot]
    · have hle : b.val ≤ a.val := le_of_not_gt hlt
      simp [hlt, hle]
  have hupper : (∑ a : Fin (p + 2), ∑ b : Fin (p + 3), if a.val < b.val then T a b else 0) =
      ∑ i : Fin (p + 2), ∑ j : Fin (p + 2),
        if i.val ≤ j.val then T i j.succ else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ]
    have h0 : ¬ (i.val < (0 : Fin (p + 3)).val) := Nat.not_lt_zero i.val
    simp only [h0, ite_false, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : i.val < j.succ.val ↔ i.val ≤ j.val := by
      rw [Fin.val_succ]
      omega
    simp only [hiff]
  have hlower : (∑ a : Fin (p + 2), ∑ b : Fin (p + 3), if b.val ≤ a.val then T a b else 0) =
      ∑ i : Fin (p + 2), ∑ j : Fin (p + 2),
        if i.val ≤ j.val then T j i.castSucc else 0 := by
    trans (∑ j : Fin (p + 2), ∑ i : Fin (p + 2),
      if i.val ≤ j.val then T j i.castSucc else 0)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last (p + 2)).val ≤ j.val) := by
        change ¬ (p + 2 ≤ j.val)
        omega
      simp only [hlast, ite_false, add_zero, Fin.val_castSucc]
    · exact Finset.sum_comm
  rw [hsplit, hupper, hlower, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i.val ≤ j.val
  · simp only [hij, ite_true, T, Fin.val_succ, Fin.val_castSucc]
    have hface_eq : (G.face p i).comp (G.face (p + 1) j.succ) =
        (G.face p j).comp (G.face (p + 1) i.castSucc) :=
      MonoidHom.ext fun g ↦ hFace p i j g hij
    rw [hface_eq, ← add_smul]
    have hsign : (-1 : ℤ) ^ (i.val + (j.val + 1)) + (-1 : ℤ) ^ (j.val + i.val) = 0 := by
      rw [show i.val + (j.val + 1) = (j.val + i.val) + 1 by omega, pow_succ]
      ring
    rw [hsign, zero_smul]
  · simp [hij]

/-- Iterated vertex-zero degeneracy inclusion `G_0 →* G_p` (`s_0^p`)
(`\label{def:kc-agc-spectral}`). -/
@[expose] def originIncl (G : SimplicialGroup.{u}) : ∀ p : ℕ, G.obj 0 →* G.obj p
  | 0 => MonoidHom.id (G.obj 0)
  | p + 1 => (G.degen p 0).comp (originIncl G p)

/-- Every simplicial face `G.face p j` retracts `originIncl G (p + 1)` back to `originIncl G p`
(`\label{thm:kc-agc-collapse}`). -/
theorem face_comp_originIncl (G : SimplicialGroup.{u}) :
    ∀ (p : ℕ) (j : Fin (p + 2)),
      (G.face p j).comp (originIncl G (p + 1)) = originIncl G p
  | 0, j => by
      ext x
      change G.face 0 j (G.degen 0 0 x) = x
      refine Fin.cases ?_ (fun j₀ ↦ ?_) j
      · exact G.face_castSucc 0 0 x
      · have hj0 : j₀ = 0 := Fin.ext (by omega)
        rw [hj0]
        exact G.face_succ 0 0 x
  | p + 1, j => by
      ext x
      let y := originIncl G (p + 1) x
      change G.face (p + 1) j (G.degen (p + 1) 0 y) = y
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · exact G.face_castSucc (p + 1) 0 y
      · refine Fin.cases ?_ (fun m ↦ ?_) k
        · exact G.face_succ (p + 1) 0 y
        · have hgt : (0 : Fin (p + 1)).val < m.succ.val := Nat.succ_pos m.val
          have h0 : (0 : Fin (p + 2)) = (0 : Fin (p + 1)).castSucc := rfl
          rw [h0, G.face_gt_degen p m.succ 0 y hgt]
          have ih := DFunLike.congr_fun (face_comp_originIncl G p m.succ) x
          dsimp only [MonoidHom.comp_apply] at ih
          rw [ih]
          rfl

private theorem sum_neg_one_pow_even :
    ∀ m : ℕ, (∑ j : Fin (2 * m + 2), (-1 : ℤ) ^ j.val) = 0
  | 0 => by
      rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
      norm_num
  | m + 1 => by
      change (∑ j : Fin ((2 * m + 2) + 1 + 1), (-1 : ℤ) ^ j.val) = 0
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [sum_neg_one_pow_even m, zero_add, pow_succ]
      ring

private theorem sum_neg_one_pow_odd (m : ℕ) :
    (∑ j : Fin (2 * m + 3), (-1 : ℤ) ^ j.val) = 1 := by
  change (∑ j : Fin ((2 * m + 2) + 1), (-1 : ℤ) ^ j.val) = 1
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [sum_neg_one_pow_even m, zero_add]
  have heven : (-1 : ℤ) ^ (2 * m + 2) = ((-1 : ℤ) ^ 2) ^ (m + 1) := by
    rw [← pow_mul]
    ring_nf
  rw [heven]
  norm_num

/-- **Anderson–Gersten Bisimplicial `E²`-Collapse Theorem**: for any simplicial group `G` and
degree `q : ℕ` such that `originIncl G p` induces a bijection on `SimplicialBarHomology · q` across
all `p : ℕ` (e.g. `G = deltaGroup R` under polynomial `𝔸¹`-invariance on group homology), the
horizontal differentials satisfy `d¹_{2m, q} = 0`, `d¹_{2m+1, q}` is bijective, and the `E²`-page
is exact (`range d¹_{p+1, q} = ker d¹_{p, q}`) across all positive columns `p + 1 ≥ 1`
(`\label{thm:kc-agc-collapse}`). -/
theorem anderson_e2_collapse (G : SimplicialGroup.{u}) (q : ℕ)
    (hInv : ∀ p : ℕ,
      Function.Bijective (mapBarHomology (mapConstSimplicial (originIncl G p)) q)) :
    levelBarHorizDiff G 0 q = 0 ∧
      (∀ m : ℕ, levelBarHorizDiff G (2 * m) q = 0) ∧
      (∀ m : ℕ, Function.Bijective (levelBarHorizDiff G (2 * m + 1) q)) ∧
      ∀ p : ℕ, (levelBarHorizDiff G (p + 1) q).range = (levelBarHorizDiff G p q).ker := by
  let e : ∀ p : ℕ,
      SimplicialBarHomology (constSimplicialGroup (G.obj 0)) q ≃+
        SimplicialBarHomology (constSimplicialGroup (G.obj p)) q :=
    fun p ↦ AddEquiv.ofBijective (mapBarHomology (mapConstSimplicial (originIncl G p)) q) (hInv p)
  have heval : ∀ (p : ℕ) (z : SimplicialBarHomology (constSimplicialGroup (G.obj 0)) q),
      levelBarHorizDiff G p q (e (p + 1) z) =
        (∑ j : Fin (p + 2), (-1 : ℤ) ^ j.val) • e p z := by
    intro p z
    rw [levelBarHorizDiff_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    change mapBarHomology (mapConstSimplicial (G.face p j)) q
        (mapBarHomology (mapConstSimplicial (originIncl G (p + 1))) q z) =
      mapBarHomology (mapConstSimplicial (originIncl G p)) q z
    rw [← AddMonoidHom.comp_apply, ← mapBarHomology_comp]
    have hcomp : compSimplicialHom (mapConstSimplicial (G.face p j))
        (mapConstSimplicial (originIncl G (p + 1))) =
        mapConstSimplicial ((G.face p j).comp (originIncl G (p + 1))) := rfl
    rw [hcomp, face_comp_originIncl]
  have heven : ∀ m : ℕ, levelBarHorizDiff G (2 * m) q = 0 := fun m ↦ by
    ext y
    obtain ⟨z, rfl⟩ := (e (2 * m + 1)).surjective y
    rw [heval (2 * m) z, sum_neg_one_pow_even m, zero_smul, AddMonoidHom.zero_apply]
  have hodd : ∀ m : ℕ, Function.Bijective (levelBarHorizDiff G (2 * m + 1) q) := fun m ↦ by
    have hodd_eq : ∀ z : SimplicialBarHomology (constSimplicialGroup (G.obj 0)) q,
        levelBarHorizDiff G (2 * m + 1) q (e (2 * m + 2) z) = e (2 * m + 1) z := fun z ↦ by
      rw [heval (2 * m + 1) z, sum_neg_one_pow_odd m, one_smul]
    refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨zx, rfl⟩ := (e (2 * m + 2)).surjective x
      obtain ⟨zy, rfl⟩ := (e (2 * m + 2)).surjective y
      rw [hodd_eq zx, hodd_eq zy] at hxy
      exact congrArg (e (2 * m + 2)) ((e (2 * m + 1)).injective hxy)
    · exact ⟨e (2 * m + 2) ((e (2 * m + 1)).symm w), by
        rw [hodd_eq, AddEquiv.apply_symm_apply]⟩
  refine ⟨heven 0, heven, hodd, fun p ↦ ?_⟩
  rcases Nat.even_or_odd' p with ⟨m, rfl | rfl⟩
  · rw [heven m, AddMonoidHom.ker_zero, AddMonoidHom.range_eq_top]
    exact (hodd m).2
  · change (levelBarHorizDiff G (2 * (m + 1)) q).range =
      (levelBarHorizDiff G (2 * m + 1) q).ker
    rw [heven (m + 1), AddMonoidHom.range_zero]
    exact ((AddMonoidHom.ker_eq_bot_iff _).mpr (hodd m).1).symm

/-- Unconditional specialization of `anderson_e2_collapse` in degree `q = 0` for every simplicial
group `G` (`\label{thm:kc-agc-collapse}`). -/
theorem anderson_e2_collapse_zero (G : SimplicialGroup.{u}) :
    levelBarHorizDiff G 0 0 = 0 ∧
      (∀ m : ℕ, levelBarHorizDiff G (2 * m) 0 = 0) ∧
      (∀ m : ℕ, Function.Bijective (levelBarHorizDiff G (2 * m + 1) 0)) ∧
      ∀ p : ℕ, (levelBarHorizDiff G (p + 1) 0).range = (levelBarHorizDiff G p 0).ker :=
  anderson_e2_collapse G 0 fun p ↦
    mapBarHomology_zero_bijective (mapConstSimplicial (originIncl G p))

/-! ### 3. Non-Regular Dual-Number Nilpotent Obstruction in Degree One -/

private def dualUnitDlog {A : Type u} [CommRing A] (u : (DualNumber A)ˣ) : A :=
  TrivSqZeroExt.fst (↑u⁻¹ : DualNumber A) * TrivSqZeroExt.snd (u : DualNumber A)

private theorem dualUnitDlog_mul {A : Type u} [CommRing A] (u v : (DualNumber A)ˣ) :
    dualUnitDlog (u * v) = dualUnitDlog u + dualUnitDlog v := by
  have hu1 : TrivSqZeroExt.fst (↑u⁻¹ : DualNumber A) * TrivSqZeroExt.fst (u : DualNumber A) =
      1 := by
    rw [← TrivSqZeroExt.fst_mul, Units.inv_mul, TrivSqZeroExt.fst_one]
  have hv1 : TrivSqZeroExt.fst (↑v⁻¹ : DualNumber A) * TrivSqZeroExt.fst (v : DualNumber A) =
      1 := by
    rw [← TrivSqZeroExt.fst_mul, Units.inv_mul, TrivSqZeroExt.fst_one]
  unfold dualUnitDlog
  rw [DivisionMonoid.mul_inv_rev u v, Units.val_mul, Units.val_mul,
    TrivSqZeroExt.fst_mul, DualNumber.snd_mul]
  linear_combination
    TrivSqZeroExt.fst (↑v⁻¹ : DualNumber A) * TrivSqZeroExt.snd (v : DualNumber A) * hu1 +
      TrivSqZeroExt.fst (↑u⁻¹ : DualNumber A) * TrivSqZeroExt.snd (u : DualNumber A) * hv1

private def constBarOneLift {H : Type u} [Group H] {A : Type u} [AddCommGroup A]
    (φ : H → A) (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) :
    SimplicialBarHomology (constSimplicialGroup H) 1 →+ A :=
  (Submodule.liftQ
    ((LinearMap.range (barDiff (constSimplicialGroup H) 1)).comap
      (LinearMap.ker (barDiff (constSimplicialGroup H) 0)).subtype)
    ((Finsupp.lsum ℤ fun w : BarSimplex (constSimplicialGroup H) 1 ↦
      LinearMap.toSpanSingleton ℤ A (φ (w 0))).comp
      (LinearMap.ker (barDiff (constSimplicialGroup H) 0)).subtype)
    (by
      rintro ⟨z, _⟩ ⟨c, hc⟩
      rw [LinearMap.mem_ker]
      let L : (BarSimplex (constSimplicialGroup H) 1 →₀ ℤ) →ₗ[ℤ] A :=
        Finsupp.lsum ℤ fun w : BarSimplex (constSimplicialGroup H) 1 ↦
          LinearMap.toSpanSingleton ℤ A (φ (w 0))
      have hcz : barDiff (constSimplicialGroup H) 1 c = z := hc
      change L z = 0
      rw [← hcz]
      refine Finsupp.induction_linear c (by simp)
        (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy, add_zero]) fun u n ↦ ?_
      rw [barDiff_single, Fin.sum_univ_three, map_add, map_add]
      let u₀ : H := u 0
      let u₁ : H := u 1
      have hf0 : (barFace (constSimplicialGroup H) 1 0 u 0 : H) = u₀ := rfl
      have hf1 : (barFace (constSimplicialGroup H) 1 1 u 0 : H) = u₁ * u₀ := rfl
      have hf2 : (barFace (constSimplicialGroup H) 1 2 u 0 : H) = u₁ := rfl
      dsimp only [L]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two,
        Even.neg_one_pow, one_smul, neg_one_smul, map_neg, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply]
      rw [hf0, hf1, hf2, hφ, smul_add]
      abel)).toAddMonoidHom

private def diagZeroUnit {B : Type u} [CommRing B] (N : ℕ) (hN : 1 ≤ N) (v : Bˣ) :
    GL (Fin N) B where
  val := Matrix.diagonal fun p ↦ if p = ⟨0, hN⟩ then (v : B) else 1
  inv := Matrix.diagonal fun p ↦ if p = ⟨0, hN⟩ then (↑v⁻¹ : B) else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      by_cases hp0 : p = ⟨0, hN⟩
      · simp [hp0]
      · simp [hp0]
    · simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      by_cases hp0 : p = ⟨0, hN⟩
      · simp [hp0]
      · simp [hp0]
    · simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]

private theorem map_diagZeroUnit {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (N : ℕ) (hN : 1 ≤ N) (v : Aˣ) :
    Units.map (φ.mapMatrix (m := Fin N)).toMonoidHom (diagZeroUnit N hN v) =
      diagZeroUnit N hN (Units.map φ.toMonoidHom v) := by
  apply Units.ext
  refine Matrix.ext fun p q ↦ ?_
  change φ ((diagZeroUnit N hN v : Matrix (Fin N) (Fin N) A) p q) =
    (diagZeroUnit N hN (Units.map φ.toMonoidHom v) : Matrix (Fin N) (Fin N) B) p q
  dsimp only [diagZeroUnit]
  by_cases hpq : p = q
  · subst hpq
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    by_cases hp0 : p = ⟨0, hN⟩
    · simp [hp0]
    · simp [hp0]
  · rw [Matrix.diagonal_apply_ne _ hpq, Matrix.diagonal_apply_ne _ hpq, map_zero]

private theorem diagZeroUnit_one {B : Type u} [CommRing B] (N : ℕ) (hN : 1 ≤ N) :
    diagZeroUnit N hN (1 : Bˣ) = 1 := by
  apply Units.ext
  refine Matrix.ext fun p q ↦ ?_
  change (diagZeroUnit N hN (1 : Bˣ) : Matrix (Fin N) (Fin N) B) p q =
    (1 : Matrix (Fin N) (Fin N) B) p q
  dsimp only [diagZeroUnit]
  by_cases hpq : p = q
  · subst hpq
    simp
  · simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]

private theorem det_diagZeroUnit {B : Type u} [CommRing B] (N : ℕ) (hN : 1 ≤ N) (v : Bˣ) :
    Matrix.GeneralLinearGroup.det (diagZeroUnit N hN v) = v := by
  apply Units.ext
  change (Matrix.diagonal fun p : Fin N ↦ if p = ⟨0, hN⟩ then (v : B) else 1).det = (v : B)
  rw [Matrix.det_diagonal, Finset.prod_eq_single ⟨0, hN⟩
    (fun p _ hp ↦ by simp [hp])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- **Non-Regular Dual-Number Nilpotent Sharpness**: over the non-regular ring `DualNumber ℤ` and
every rank `N ≥ 1`, there exists an element `h ∈ H_1(GL_N(DualNumber ℤ), ℤ)` of infinite order
(`∀ m : ℤ, m ≠ 0 → m • h ≠ 0`) whose image in `SimplicialBarHomology (deltaGroup (DualNumber ℤ)) 1`
vanishes (`\label{thm:kc-agc-dual-sharpness}`). -/
theorem exists_infinite_order_ker_arithToDelta_dualInt {N : ℕ} (hN : 1 ≤ N) :
    ∃ h : groupHomology (trivialGLRep ℤ N (DualNumber ℤ) ℤ) 1,
      (∀ m : ℤ, m ≠ 0 → m • h ≠ 0) ∧
        mapBarHomology (arithConstToDelta (DualNumber ℤ) N) 1
          (constGroupHomologyAddEquiv (GL (Fin N) (DualNumber ℤ)) 1 h) = 0 := by
  let uEps : (DualNumber ℤ)ˣ :=
    ⟨1 + DualNumber.eps, 1 - DualNumber.eps,
      TrivSqZeroExt.ext (by simp) (by simp),
      TrivSqZeroExt.ext (by simp) (by simp)⟩
  let gEps : GL (Fin N) (DualNumber ℤ) := diagZeroUnit N hN uEps
  let wEps : BarSimplex (constSimplicialGroup (GL (Fin N) (DualNumber ℤ))) 1 := fun _ ↦ gEps
  have hw_ker : Finsupp.single wEps (1 : ℤ) ∈
      LinearMap.ker (barDiff (constSimplicialGroup (GL (Fin N) (DualNumber ℤ))) 0) := by
    rw [LinearMap.mem_ker, barDiff_zero_eq_zero]
    rfl
  let xEps : SimplicialBarHomology (constSimplicialGroup (GL (Fin N) (DualNumber ℤ))) 1 :=
    Submodule.Quotient.mk ⟨Finsupp.single wEps (1 : ℤ), hw_ker⟩
  let hEps : groupHomology (trivialGLRep ℤ N (DualNumber ℤ) ℤ) 1 :=
    (constGroupHomologyAddEquiv (GL (Fin N) (DualNumber ℤ)) 1).symm xEps
  let detDlog : SimplicialBarHomology (constSimplicialGroup (GL (Fin N) (DualNumber ℤ))) 1 →+ ℤ :=
    constBarOneLift (fun g ↦ dualUnitDlog (Matrix.GeneralLinearGroup.det g)) fun a b ↦ by
      rw [map_mul, dualUnitDlog_mul]
  have hdlog_x : detDlog xEps = 1 := by
    change ((Finsupp.lsum ℤ
      fun w : BarSimplex (constSimplicialGroup (GL (Fin N) (DualNumber ℤ))) 1 ↦
        LinearMap.toSpanSingleton ℤ ℤ (dualUnitDlog (Matrix.GeneralLinearGroup.det (w 0))))
      (Finsupp.single wEps (1 : ℤ))) = 1
    rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
    dsimp only [wEps, gEps]
    rw [det_diagZeroUnit]
    rfl
  refine ⟨hEps, fun m hm hzero ↦ hm ?_, ?_⟩
  · have hx0 : m • xEps = 0 := by
      have h1 := congrArg (constGroupHomologyAddEquiv (GL (Fin N) (DualNumber ℤ)) 1) hzero
      rw [map_zsmul, map_zero, AddEquiv.apply_symm_apply] at h1
      exact h1
    have hd := congrArg detDlog hx0
    rw [map_zsmul, hdlog_x, zsmul_one, map_zero] at hd
    exact hd
  · rw [AddEquiv.apply_symm_apply]
    have heps_sq : (MvPolynomial.C (DualNumber.eps : DualNumber ℤ) :
        MvPolynomial (Fin 1) (DualNumber ℤ)) ^ 2 = 0 := by
      rw [sq, ← map_mul, DualNumber.eps_mul_eps, map_zero]
    let vX : (MvPolynomial (Fin 1) (DualNumber ℤ))ˣ :=
      ⟨1 + MvPolynomial.C DualNumber.eps * MvPolynomial.X 0,
       1 - MvPolynomial.C DualNumber.eps * MvPolynomial.X 0,
       by linear_combination -(MvPolynomial.X (R := DualNumber ℤ) (0 : Fin 1)) ^ 2 * heps_sq,
       by linear_combination -(MvPolynomial.X (R := DualNumber ℤ) (0 : Fin 1)) ^ 2 * heps_sq⟩
    let gX : (deltaGroup (DualNumber ℤ)).obj 1 :=
      TauCeti.StableGeneralLinearGroup.of (MvPolynomial (Fin 1) (DualNumber ℤ)) N
        (diagZeroUnit N hN vX)
    let u₂ : BarSimplex (deltaGroup (DualNumber ℤ)) 2 :=
      Fin.cases 1 (Fin.cases gX (fun i ↦ Fin.elim0 i))
    obtain ⟨hx0, hx1⟩ := baryHom_coface_zero_and_one (DualNumber ℤ)
    have hC0 : baryHom (DualNumber ℤ) (cofaceOrder 0 0) (MvPolynomial.C DualNumber.eps) =
        MvPolynomial.C DualNumber.eps :=
      DFunLike.congr_fun (baryHom_comp_C (DualNumber ℤ) (cofaceOrder 0 0)) DualNumber.eps
    have hC1 : baryHom (DualNumber ℤ) (cofaceOrder 0 1) (MvPolynomial.C DualNumber.eps) =
        MvPolynomial.C DualNumber.eps :=
      DFunLike.congr_fun (baryHom_comp_C (DualNumber ℤ) (cofaceOrder 0 1)) DualNumber.eps
    have hstable_of : ∀ {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : GL (Fin N) A),
        stableMap φ (TauCeti.StableGeneralLinearGroup.of A N g) =
          TauCeti.StableGeneralLinearGroup.of B N
            (Units.map (RingHom.mapMatrix φ).toMonoidHom g) :=
      fun φ g ↦ stableMap_of φ N g
    have hface0_gX : (deltaGroup (DualNumber ℤ)).face 0 0 gX =
        (arithConstToDelta (DualNumber ℤ) N).app 0 gEps := by
      change stableMap (baryHom (DualNumber ℤ) (cofaceOrder 0 0))
          (TauCeti.StableGeneralLinearGroup.of (MvPolynomial (Fin 1) (DualNumber ℤ)) N
            (diagZeroUnit N hN vX)) =
        stableMap MvPolynomial.C
          (TauCeti.StableGeneralLinearGroup.of (DualNumber ℤ) N (diagZeroUnit N hN uEps))
      rw [hstable_of, hstable_of, map_diagZeroUnit, map_diagZeroUnit]
      refine congrArg _ (congrArg (diagZeroUnit N hN) (Units.ext ?_))
      change baryHom (DualNumber ℤ) (cofaceOrder 0 0)
          (1 + MvPolynomial.C DualNumber.eps * MvPolynomial.X 0) =
        MvPolynomial.C (1 + DualNumber.eps)
      rw [map_add, map_one, map_mul, hC0, hx0, mul_one, map_add, map_one]
    have hface1_gX : (deltaGroup (DualNumber ℤ)).face 0 1 gX = 1 := by
      change stableMap (baryHom (DualNumber ℤ) (cofaceOrder 0 1))
          (TauCeti.StableGeneralLinearGroup.of (MvPolynomial (Fin 1) (DualNumber ℤ)) N
            (diagZeroUnit N hN vX)) = 1
      rw [hstable_of, map_diagZeroUnit]
      have hv1 : Units.map (baryHom (DualNumber ℤ) (cofaceOrder 0 1)).toMonoidHom vX = 1 := by
        apply Units.ext
        change baryHom (DualNumber ℤ) (cofaceOrder 0 1)
            (1 + MvPolynomial.C DualNumber.eps * MvPolynomial.X 0) = 1
        rw [map_add, map_one, map_mul, hC1, hx1, mul_zero, add_zero]
      rw [hv1, diagZeroUnit_one, map_one]
    have hbf0 : barFace (deltaGroup (DualNumber ℤ)) 1 0 u₂ =
        barBase (deltaGroup (DualNumber ℤ)) 1 := by
      funext i
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      rfl
    have hbf1 : barFace (deltaGroup (DualNumber ℤ)) 1 1 u₂ =
        mapBarSimplex (arithConstToDelta (DualNumber ℤ) N) 1 wEps := by
      funext i
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      change (deltaGroup (DualNumber ℤ)).face 0 0 gX * 1 =
        (arithConstToDelta (DualNumber ℤ) N).app 0 gEps
      rw [mul_one, hface0_gX]
    have hbf2 : barFace (deltaGroup (DualNumber ℤ)) 1 2 u₂ =
        barBase (deltaGroup (DualNumber ℤ)) 1 := by
      funext i
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      change (deltaGroup (DualNumber ℤ)).face 0 1 gX = 1
      exact hface1_gX
    change Submodule.Quotient.mk
        (p := (LinearMap.range (barDiff (deltaGroup (DualNumber ℤ)) 1)).comap
          (LinearMap.ker (barDiff (deltaGroup (DualNumber ℤ)) 0)).subtype)
        (mapBarCycles (arithConstToDelta (DualNumber ℤ) N) 0
          ⟨Finsupp.single wEps (1 : ℤ), hw_ker⟩) = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    refine ⟨(2 : ℤ) • Finsupp.single (barBase (deltaGroup (DualNumber ℤ)) 2) (1 : ℤ) -
      Finsupp.single u₂ (1 : ℤ), ?_⟩
    change barDiff (deltaGroup (DualNumber ℤ)) 1
        ((2 : ℤ) • Finsupp.single (barBase (deltaGroup (DualNumber ℤ)) 2) (1 : ℤ) -
          Finsupp.single u₂ (1 : ℤ)) =
      Finsupp.mapDomain (mapBarSimplex (arithConstToDelta (DualNumber ℤ) N) 1)
        (Finsupp.single wEps (1 : ℤ))
    rw [map_sub, map_zsmul, barDiff_single, barDiff_single, Fin.sum_univ_three, Fin.sum_univ_three,
      barFace_base, barFace_base, barFace_base, hbf0, hbf1, hbf2, Finsupp.mapDomain_single]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two,
      Even.neg_one_pow, one_smul, neg_one_smul]
    abel

/-- Corollary: over the non-regular ring `DualNumber ℤ` and every rank `N ≥ 1`, the degree-one
arithmetic-to-bar comparison map is NOT injective (`\label{thm:kc-agc-dual-sharpness}`). -/
theorem not_injective_arithToDelta_barOne_dualInt {N : ℕ} (hN : 1 ≤ N) :
    ¬ Function.Injective
      ((mapBarHomology (arithConstToDelta (DualNumber ℤ) N) 1).comp
        (constGroupHomologyAddEquiv (GL (Fin N) (DualNumber ℤ)) 1).toAddMonoidHom) := by
  intro hinj
  obtain ⟨h, hne, hmap0⟩ := exists_infinite_order_ker_arithToDelta_dualInt hN
  have h1 : h ≠ 0 := by
    have h1' := hne 1 one_ne_zero
    rwa [one_smul] at h1'
  apply h1
  apply hinj
  rw [map_zero]
  exact hmap0

/-- Concrete ground producer over `ℚ` and `ℤ` exercising `barHomologyZeroEquivInt`,
`arithToDeltaBarHom_zero_bijective`, `anderson_e2_collapse_zero`, and
`not_injective_arithToDelta_barOne_dualInt` (`\label{prop:kc-agc-ground}`). -/
theorem andersonGersten_ground_int_and_rat :
    barHomologyZeroEquivInt (deltaGroup ℤ) 0 = 0 ∧
      Function.Bijective (arithToDeltaBarHom ℚ 3 0) ∧
      levelBarHorizDiff (deltaGroup ℤ) 0 0 = 0 ∧
      ¬ Function.Injective
        ((mapBarHomology (arithConstToDelta (DualNumber ℤ) 3) 1).comp
          (constGroupHomologyAddEquiv (GL (Fin 3) (DualNumber ℤ)) 1).toAddMonoidHom) :=
  ⟨map_zero _, arithToDeltaBarHom_zero_bijective ℚ 3,
    (anderson_e2_collapse_zero (deltaGroup ℤ)).1,
    not_injective_arithToDelta_barOne_dualInt (by omega)⟩

end PaperLib.Algebra.KTheory.KaroubiComparison.AndersonGerstenComparison
