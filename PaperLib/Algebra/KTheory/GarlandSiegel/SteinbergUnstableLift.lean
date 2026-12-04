/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
public import PaperLib.Algebra.KTheory.MilnorSymbol

import PaperLib.Algebra.KTheory.MatsumotoPresentation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# Unstable Steinberg Stabilization, Central Kernel Lifts, and Unit Symbol Compatibility

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the canonical stabilization bridge between the rank-`N` unstable Steinberg group `PureSteinberg N R`
and the stable Steinberg group `SteinbergGroup R` and algebraic `K₂` group
`AlgebraicK2 R`:

1. **Unstable-to-Stable Steinberg and Special Linear Stabilization**:
   constructs `pureToStable N R : PureSteinberg N R →* SteinbergGroup R` with exact image
   `SteinbergGroup.lowerIndexSubgroup N R`, constructs the injective matrix stabilization
   `specialToStable N R : SL_N(R) →* TauCeti.StableGeneralLinearGroup R`, and proves the
   intertwining identity `toStableGL ∘ pureToStable = specialToStable ∘ steinbergToSpecial`.
2. **Central Unstable Tame-Kernel Homomorphism and Unit Symbol Compatibility**:
   restricts `pureToStable N R` to `tameKerMap N R : PureTameKer N R →*
   Multiplicative (Additive (AlgebraicK2 R))`, proves `PureSteinberg N R`-conjugation
   invariance via Milnor's centrality theorem `ker(toStableGL R) = center(SteinbergGroup R)`, and
   identifies `tameKerMap N R` on `pureSymElem` (`3 ≤ N`) with `Algebra.KTheory.milnorSym`.
3. **Bounded-Rank Central Lifts and Arithmetic Sharpness**:
   lifts every class in `Additive (AlgebraicK2 R)` to `PureTameKer N R` above any
   prescribed rank floor (`exists_rank_tameKer_lift`) and proves closed
   surjectivity, nontriviality, and rank-`N ≤ 1` non-surjectivity over `ℤ` and `ℚ`.
-/

public noncomputable section

open Matrix PaperLib.Algebra.KTheory
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open scoped commutatorElement

namespace PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergUnstableLift

universe u

/-! ### 1. Stabilization of Unstable Steinberg and Special Linear Groups -/

/-- Canonical stabilization homomorphism `PureSteinberg N R →* SteinbergGroup R` sending
each off-diagonal generator `x_{ij}(r)` (`i ≠ j` in `Fin N`) to the corresponding stable generator
in `SteinbergGroup R` (`\label{def:gs-sul-stab}`). -/
@[expose]
def pureToStable (N : ℕ) (R : Type u) [CommRing R] :
    PureSteinberg N R →* SteinbergGroup R :=
  PresentedGroup.toGroup
    (f := fun g : SteinbergGen N R ↦
      IndexedSteinbergGroup.gen (Fin.val_injective.ne g.neIdx) g.val)
    (by
      intro w hw
      rcases (hw : w ∈ steinbergRels N R) with
        ((⟨i, j, hij, r, s, rfl⟩ | ⟨i, j, k, l, hij, hkl, hjk, hil, r, s, rfl⟩) |
          ⟨i, j, k, hij, hjk, hik, r, s, rfl⟩)
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
        rw [IndexedSteinbergGroup.gen_mul_gen, mul_inv_cancel]
      · simp only [map_commutatorElement, FreeGroup.lift_apply_of]
        exact IndexedSteinbergGroup.commutatorElement_gen_of_ne
          (Fin.val_injective.ne hij) (Fin.val_injective.ne hkl)
          (Fin.val_injective.ne hjk) (Fin.val_injective.ne hil) r s
      · simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of]
        rw [IndexedSteinbergGroup.commutatorElement_gen
          (Fin.val_injective.ne hij) (Fin.val_injective.ne hjk) (Fin.val_injective.ne hik) r s,
          mul_inv_cancel])

/-- Evaluation of `pureToStable N R` on an elementary generator `steinbergGenOf N R hij r`
(`\label{def:gs-sul-stab}`). -/
@[simp]
theorem pureToStable_gen (N : ℕ) (R : Type u) [CommRing R] {i j : Fin N} (hij : i ≠ j) (r : R) :
    pureToStable N R (steinbergGenOf N R hij r) =
      IndexedSteinbergGroup.gen (Fin.val_injective.ne hij) r :=
  PresentedGroup.toGroup.of _

/-- Two group homomorphisms out of `PureSteinberg N R` coincide whenever they agree on every
elementary generator `steinbergGenOf N R hij r` (`\label{prop:gs-sul-intertwine}`). -/
theorem pureSteinberg_hom_ext {N : ℕ} {R : Type u} [CommRing R] {G : Type*} [Group G]
    {f g : PureSteinberg N R →* G}
    (hgen : ∀ {i j : Fin N} (hij : i ≠ j) (r : R),
      f (steinbergGenOf N R hij r) = g (steinbergGenOf N R hij r)) :
    f = g := by
  have hmk : f.toHomUnits.comp (PresentedGroup.mk (steinbergRels N R)) =
      g.toHomUnits.comp (PresentedGroup.mk (steinbergRels N R)) :=
    FreeGroup.ext_hom _ _ fun a ↦ Units.ext (hgen a.neIdx a.val)
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact congrArg Units.val (DFunLike.congr_fun hmk w)

/-- The image of `pureToStable N R` in `SteinbergGroup R` coincides with the rank-`N`
lower-index subgroup `SteinbergGroup.lowerIndexSubgroup N R`
(`\label{prop:gs-sul-intertwine}`). -/
theorem range_pureToStable (N : ℕ) (R : Type u) [CommRing R] :
    (pureToStable N R).range = SteinbergGroup.lowerIndexSubgroup N R := by
  let mkHom : FreeGroup (SteinbergGen N R) →* PureSteinberg N R :=
    PresentedGroup.mk (steinbergRels N R)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ : ∃ w : FreeGroup (SteinbergGen N R), mkHom w = x :=
      QuotientGroup.mk'_surjective _ x
    refine @FreeGroup.induction_on (SteinbergGen N R)
      (fun w ↦ pureToStable N R (mkHom w) ∈ SteinbergGroup.lowerIndexSubgroup N R)
      w (by simp) ?_ ?_ ?_
    · intro a
      change pureToStable N R (steinbergGenOf N R a.neIdx a.val) ∈
        SteinbergGroup.lowerIndexSubgroup N R
      rw [pureToStable_gen]
      exact SteinbergGroup.gen_mem_lowerIndexSubgroup
        a.row.isLt a.col.isLt (Fin.val_injective.ne a.neIdx) a.val
    · intro a _
      rw [map_inv, map_inv]
      refine Subgroup.inv_mem _ ?_
      change pureToStable N R (steinbergGenOf N R a.neIdx a.val) ∈
        SteinbergGroup.lowerIndexSubgroup N R
      rw [pureToStable_gen]
      exact SteinbergGroup.gen_mem_lowerIndexSubgroup
        a.row.isLt a.col.isLt (Fin.val_injective.ne a.neIdx) a.val
    · intro u v hu hv
      rw [map_mul, map_mul]
      exact Subgroup.mul_mem _ hu hv
  · rw [SteinbergGroup.lowerIndexSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨p, q, hpq, s, rfl⟩
    exact ⟨steinbergGenOf N R hpq s, pureToStable_gen N R hpq s⟩

/-- Canonical injective group homomorphism `SL_N(R) →* TauCeti.StableGeneralLinearGroup R` sending
a determinant-`1` matrix `A` to its stabilized invertible matrix class at size `N`
(`\label{def:gs-sul-stab}`). -/
@[expose]
def specialToStable (N : ℕ) (R : Type u) [CommRing R] :
    Matrix.SpecialLinearGroup (Fin N) R →* TauCeti.StableGeneralLinearGroup R :=
  (TauCeti.StableGeneralLinearGroup.of R N).comp
    { toFun := fun A ↦
        ⟨A.1, (A⁻¹).1,
          by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one],
          by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]⟩
      map_one' := Units.ext rfl
      map_mul' := fun _ _ ↦ Units.ext rfl }

/-- Injectivity of `specialToStable N R` (`\label{prop:gs-sul-intertwine}`). -/
theorem specialToStable_injective (N : ℕ) (R : Type u) [CommRing R] :
    Function.Injective (specialToStable N R) := by
  intro A B hAB
  have hunit := TauCeti.StableGeneralLinearGroup.of_injective N hAB
  exact Subtype.ext (congrArg Units.val hunit)

/-- Evaluation of `specialToStable N R` on an elementary transvection in `SL_N(R)`
(`\label{prop:gs-sul-intertwine}`). -/
@[simp]
theorem specialToStable_transvec (N : ℕ) (R : Type u) [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (r : R) :
    specialToStable N R (transvecSpecial N R (SteinbergGen.mk i j hij r)) =
      TauCeti.StableGeneralLinearGroup.of R N (TauCeti.transvectionUnit hij r) := by
  refine congrArg (TauCeti.StableGeneralLinearGroup.of R N) (Units.ext ?_)
  exact (TauCeti.coe_transvectionUnit_eq_one_add_single hij r).symm

/-- `pureToStable N R` intertwines `steinbergToSpecial N R` with `SteinbergGroup.toStableGL`
(`\label{prop:gs-sul-intertwine}`). -/
theorem toStableGL_comp_pureToStable (N : ℕ) (R : Type u) [CommRing R] :
    (SteinbergGroup.toStableGL R).comp (pureToStable N R) =
      (specialToStable N R).comp (steinbergToSpecial N R) := by
  refine pureSteinberg_hom_ext fun {i j} hij r ↦ ?_
  simp only [MonoidHom.comp_apply, pureToStable_gen]
  rw [SteinbergGroup.toStableGL_gen_of_lt i.isLt j.isLt (Fin.val_injective.ne hij) r]
  have hstein : steinbergToSpecial N R (steinbergGenOf N R hij r) =
      transvecSpecial N R (SteinbergGen.mk i j hij r) :=
    PresentedGroup.toGroup.of _
  rw [hstein, specialToStable_transvec]

/-- Pointwise intertwining identity `toStableGL R (pureToStable N R x) =
specialToStable N R (steinbergToSpecial N R x)` (`\label{prop:gs-sul-intertwine}`). -/
@[simp]
theorem toStableGL_pureToStable (N : ℕ) (R : Type u) [CommRing R] (x : PureSteinberg N R) :
    SteinbergGroup.toStableGL R (pureToStable N R x) =
      specialToStable N R (steinbergToSpecial N R x) :=
  DFunLike.congr_fun (toStableGL_comp_pureToStable N R) x

/-! ### 2. Unstable Tame-Kernel Homomorphism, Centrality, and Unit Symbol Compatibility -/

/-- Exact characterization of `PureTameKer N R` as the preimage of `ker(toStableGL R)` along
`pureToStable N R` (`\label{thm:gs-sul-tameker}`). -/
theorem mem_pureTameKer_iff_toStableGL (N : ℕ) (R : Type u) [CommRing R] (x : PureSteinberg N R) :
    x ∈ PureTameKer N R ↔ SteinbergGroup.toStableGL R (pureToStable N R x) = 1 := by
  rw [mem_pureTameKer, toStableGL_pureToStable, ← map_one (specialToStable N R),
    (specialToStable_injective N R).eq_iff]

/-- Canonical group homomorphism `PureTameKer N R →* Multiplicative (Additive (AlgebraicK2 R))`
induced by restricting `pureToStable N R` to `ker(steinbergToSpecial N R)`
(`\label{def:gs-sul-tameker}`). -/
@[expose]
def tameKerMap (N : ℕ) (R : Type u) [CommRing R] :
    PureTameKer N R →* Multiplicative (Additive (AlgebraicK2 R)) :=
  ({ toFun := fun z : AlgebraicK2 R ↦ Multiplicative.ofAdd (Additive.ofMul z)
     map_one' := rfl
     map_mul' := fun _ _ ↦ rfl } :
    AlgebraicK2 R →* Multiplicative (Additive (AlgebraicK2 R))).comp
    (((pureToStable N R).comp (PureTameKer N R).subtype).codRestrict
      (SteinbergGroup.toStableGL R).ker fun k ↦
        MonoidHom.mem_ker.mpr ((mem_pureTameKer_iff_toStableGL N R k.1).mp k.2))

/-- Underlying stable Steinberg element of `tameKerMap N R k` equals `pureToStable N R k.1`
(`\label{def:gs-sul-tameker}`). -/
@[simp]
theorem coe_toAdd_tameKerMap (N : ℕ) (R : Type u) [CommRing R] (k : PureTameKer N R) :
    (Additive.toMul (Multiplicative.toAdd (tameKerMap N R k))).1 = pureToStable N R k.1 :=
  rfl

/-- `tameKerMap N R` is invariant under conjugation by arbitrary elements of `PureSteinberg N R`
because `AlgebraicK2 R` lies in the center of `SteinbergGroup R`
(`\label{thm:gs-sul-tameker}`). -/
theorem tameKerMap_conj_invariant (N : ℕ) (R : Type u) [CommRing R] (s : PureSteinberg N R)
    (k : PureTameKer N R) (hk : s * k.1 * s⁻¹ ∈ PureTameKer N R) :
    tameKerMap N R ⟨s * k.1 * s⁻¹, hk⟩ = tameKerMap N R k := by
  apply Multiplicative.toAdd.injective
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [coe_toAdd_tameKerMap, coe_toAdd_tameKerMap, map_mul, map_mul, map_inv]
  have hker : pureToStable N R k.1 ∈ (SteinbergGroup.toStableGL R).ker :=
    (mem_pureTameKer_iff_toStableGL N R k.1).mp k.2
  have hcent : pureToStable N R k.1 ∈ Subgroup.center (SteinbergGroup R) := by
    rwa [← SteinbergGroup.ker_toStableGL_eq_center R]
  rw [Subgroup.mem_center_iff.mp hcent (pureToStable N R s), mul_inv_cancel_right]

/-- `pureToStable N R` maps the unstable Weyl element `weylSteinberg N R hij u` to
`Algebra.KTheory.steinbergWeyl` (`\label{thm:gs-sul-symbols}`). -/
@[simp]
theorem pureToStable_weylSteinberg (N : ℕ) (R : Type u) [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (u : Rˣ) :
    pureToStable N R (weylSteinberg N R hij u) =
      Algebra.KTheory.steinbergWeyl (Fin.val_injective.ne hij) u := by
  have hdef : weylSteinberg N R hij u =
      steinbergGenOf N R hij (u : R) *
        steinbergGenOf N R hij.symm (-((u⁻¹ : Rˣ) : R)) *
        steinbergGenOf N R hij (u : R) :=
    rfl
  rw [hdef, map_mul, map_mul, pureToStable_gen, pureToStable_gen, Algebra.KTheory.steinbergWeyl_def]

/-- `pureToStable N R` maps the unstable diagonal element `diagSteinberg N R hij u` to
`Algebra.KTheory.steinbergTorus` (`\label{thm:gs-sul-symbols}`). -/
@[simp]
theorem pureToStable_diagSteinberg (N : ℕ) (R : Type u) [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (u : Rˣ) :
    pureToStable N R (diagSteinberg N R hij u) =
      Algebra.KTheory.steinbergTorus (Fin.val_injective.ne hij) u := by
  have hdef : diagSteinberg N R hij u =
      weylSteinberg N R hij u * (weylSteinberg N R hij 1)⁻¹ :=
    rfl
  rw [hdef, map_mul, map_inv, pureToStable_weylSteinberg, pureToStable_weylSteinberg,
    ← Algebra.KTheory.steinbergTorus_eq_mul_inv]

/-- For `3 ≤ N`, `pureToStable N R` maps `pureSymElem hN R u w` to `(milnorSym u w).1` in
`SteinbergGroup R` (`\label{thm:gs-sul-symbols}`). -/
@[simp]
theorem pureToStable_pureSymElem {N : ℕ} (hN : 3 ≤ N) (R : Type u) [CommRing R] (u w : Rˣ) :
    pureToStable N R (pureSymElem hN R u w) = (Algebra.KTheory.milnorSym u w).1 := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  have h02 : i0 ≠ i2 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  have hdef : pureSymElem hN R u w = ⁅diagSteinberg N R h01 u, diagSteinberg N R h02 w⁆ := rfl
  rw [hdef, map_commutatorElement, pureToStable_diagSteinberg, pureToStable_diagSteinberg]
  exact Algebra.KTheory.commutatorElement_steinbergTorus_eq_milnorSym
    (by norm_num : (0 : ℕ) ≠ 1) (by norm_num : (0 : ℕ) ≠ 2) (by norm_num : (1 : ℕ) ≠ 2) u w

/-- For `3 ≤ N`, every unit symbol `pureSymElem hN R u w` belongs to `PureTameKer N R`
(`\label{thm:gs-sul-symbols}`). -/
theorem pureSymElem_mem_pureTameKer {N : ℕ} (hN : 3 ≤ N) (R : Type u) [CommRing R] (u w : Rˣ) :
    pureSymElem hN R u w ∈ PureTameKer N R := by
  rw [mem_pureTameKer_iff_toStableGL, pureToStable_pureSymElem]
  exact (Algebra.KTheory.milnorSym u w).2

/-- Compatibility of `tameKerMap N R` with `Algebra.KTheory.milnorSym` on `pureSymElem` for every
`3 ≤ N` (`\label{thm:gs-sul-symbols}`). -/
@[simp]
theorem tameKerMap_pureSymElem {N : ℕ} (hN : 3 ≤ N) (R : Type u) [CommRing R] (u w : Rˣ)
    (huw : pureSymElem hN R u w ∈ PureTameKer N R) :
    Multiplicative.toAdd (tameKerMap N R ⟨pureSymElem hN R u w, huw⟩) =
      Additive.ofMul (Algebra.KTheory.milnorSym u w) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [coe_toAdd_tameKerMap, pureToStable_pureSymElem]
  rfl

/-! ### 3. Bounded-Rank Stabilization Lifts -/

/-- Every class `z : Additive (AlgebraicK2 R)` lifts above any prescribed rank floor `m : ℕ`
to `PureTameKer N R` (`m ≤ N`) via `tameKerMap N R` (`\label{thm:gs-sul-bridge}`). -/
theorem exists_rank_tameKer_lift (R : Type u) [CommRing R] (m : ℕ)
    (z : Additive (AlgebraicK2 R)) :
    ∃ (N : ℕ) (_hN : m ≤ N) (k : PureTameKer N R),
      Multiplicative.toAdd (tameKerMap N R k) = z := by
  obtain ⟨N, hlt, hzN⟩ :=
    SteinbergGroup.exists_gt_mem_lowerIndexSubgroup (Additive.toMul z).1 m
  rw [← range_pureToStable N R] at hzN
  obtain ⟨s₀, hs₀⟩ := hzN
  have hs₀_ker : s₀ ∈ PureTameKer N R := by
    rw [mem_pureTameKer_iff_toStableGL, hs₀]
    exact (Additive.toMul z).2
  refine ⟨N, hlt.le, ⟨s₀, hs₀_ker⟩, ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [coe_toAdd_tameKerMap]
  exact hs₀

/-! ### 4. Closed Arithmetic Ground Witnesses (`ℤ`, `ℚ`) and Low-Rank Sharpness -/

private theorem milnorSym_int_neg_one_ne_one :
    Algebra.KTheory.milnorSym (-1 : ℤˣ) (-1 : ℤˣ) ≠ 1 := fun h1 ↦ by
  have hmap := congrArg (AlgebraicK2.map (Int.castRingHom ℚ)) h1
  rw [map_one, Algebra.KTheory.milnorSym_map,
    show Units.map (Int.castRingHom ℚ).toMonoidHom (-1 : ℤˣ) = (-1 : ℚˣ) from
      Units.ext (by simp)] at hmap
  exact Algebra.KTheory.milnorSym_neg_one_rat_ne_one hmap

/-- Closed ground witness theorem over `ℤ` and `ℚ` exercising `pureToStable`, `specialToStable`,
and `tameKerMap` (`\label{prop:gs-sul-ground}`). -/
theorem ground_unstable_lift :
    Multiplicative.toAdd
        (tameKerMap 4 ℚ
          ⟨pureSymElem (by norm_num : 3 ≤ 4) ℚ
            (Units.mk0 (1 / 2 : ℚ) (by norm_num))
            (Units.mk0 (1 / 2 : ℚ) (by norm_num)),
            pureSymElem_mem_pureTameKer (by norm_num : 3 ≤ 4) ℚ _ _⟩) = 0 ∧
      SteinbergGroup.toStableGL ℤ
        (pureToStable 4 ℤ (steinbergGenOf 4 ℤ (by norm_num : (0 : Fin 4) ≠ 1) 1)) =
        specialToStable 4 ℤ
          (steinbergToSpecial 4 ℤ
            (steinbergGenOf 4 ℤ (by norm_num : (0 : Fin 4) ≠ 1) 1)) ∧
      pureSymElem (by norm_num : 3 ≤ 4) ℤ (-1) (-1) ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tameKerMap_pureSymElem, milnorSym_rat_half_half]
    rfl
  · exact toStableGL_pureToStable 4 ℤ _
  · intro hsym1
    have hmap := congrArg (fun k ↦ Multiplicative.toAdd (tameKerMap 4 ℤ k))
      (Subtype.ext hsym1 :
        (⟨pureSymElem (by norm_num : 3 ≤ 4) ℤ (-1) (-1),
          pureSymElem_mem_pureTameKer (by norm_num : 3 ≤ 4) ℤ (-1) (-1)⟩ :
          PureTameKer 4 ℤ) = 1)
    rw [tameKerMap_pureSymElem, map_one] at hmap
    exact milnorSym_int_neg_one_ne_one (Additive.ofMul.injective hmap)

/-- Closed nontriviality over `ℤ`: for every `3 ≤ N`, `pureSymElem hN ℤ (-1) (-1)` defines a
non-identity element of `PureTameKer N ℤ` whose image under `tameKerMap N ℤ` is non-identity
(`\label{prop:gs-sul-ground}`). -/
theorem tameKerMap_int_sym_ne_one {N : ℕ} (hN : 3 ≤ N) :
    tameKerMap N ℤ
        ⟨pureSymElem hN ℤ (-1) (-1), pureSymElem_mem_pureTameKer hN ℤ (-1) (-1)⟩ ≠ 1 ∧
      pureSymElem hN ℤ (-1) (-1) ≠ 1 := by
  have hmap_ne :
      tameKerMap N ℤ
        ⟨pureSymElem hN ℤ (-1) (-1), pureSymElem_mem_pureTameKer hN ℤ (-1) (-1)⟩ ≠ 1 := by
    intro h1
    have hadd := congrArg Multiplicative.toAdd h1
    rw [tameKerMap_pureSymElem] at hadd
    exact milnorSym_int_neg_one_ne_one (Additive.ofMul.injective hadd)
  refine ⟨hmap_ne, fun hsym1 ↦ hmap_ne ?_⟩
  have hk1 : (⟨pureSymElem hN ℤ (-1) (-1), pureSymElem_mem_pureTameKer hN ℤ (-1) (-1)⟩ :
      PureTameKer N ℤ) = 1 :=
    Subtype.ext hsym1
  rw [hk1, map_one]

/-- For `N ≤ 1`, `PureSteinberg N R` is trivial because `Fin N` admits no distinct off-diagonal
index pairs (`\label{prop:gs-sul-ground}`). -/
theorem pureSteinberg_subsingleton_of_le_one {N : ℕ} (hN : N ≤ 1) (R : Type u) [CommRing R] :
    Subsingleton (PureSteinberg N R) := by
  have hone : ∀ x : PureSteinberg N R, x = 1 := by
    intro x
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ x
    refine @FreeGroup.induction_on (SteinbergGen N R)
      (fun w ↦ QuotientGroup.mk' (Subgroup.normalClosure (steinbergRels N R)) w = 1)
      w rfl ?_ ?_ ?_
    · intro a
      exact False.elim (a.neIdx (Fin.ext (by
        have hr := a.row.isLt
        have hc := a.col.isLt
        omega)))
    · intro a _
      exact False.elim (a.neIdx (Fin.ext (by
        have hr := a.row.isLt
        have hc := a.col.isLt
        omega)))
    · intro u v hu hv
      rw [map_mul, hu, hv, mul_one]
  exact ⟨fun x y ↦ (hone x).trans (hone y).symm⟩

/-- Low-rank sharpness: for `N ≤ 1`, `tameKerMap N ℤ` is not surjective onto `K₂(ℤ)` because
`PureTameKer N ℤ` is trivial while `milnorSym (-1) (-1) ≠ 1` (`\label{prop:gs-sul-ground}`). -/
theorem not_surjective_tameKerMap_of_le_one {N : ℕ} (hN : N ≤ 1) :
    ¬ Function.Surjective (tameKerMap N ℤ) := by
  intro hsurj
  have _ : Subsingleton (PureSteinberg N ℤ) := pureSteinberg_subsingleton_of_le_one hN ℤ
  obtain ⟨k, hk⟩ := hsurj
    (Multiplicative.ofAdd (Additive.ofMul (Algebra.KTheory.milnorSym (-1 : ℤˣ) (-1 : ℤˣ))))
  have hk1 : k = 1 := Subsingleton.elim k 1
  rw [hk1, map_one] at hk
  have hsym1 : Algebra.KTheory.milnorSym (-1 : ℤˣ) (-1 : ℤˣ) = 1 :=
    Additive.ofMul.injective (Multiplicative.ofAdd.injective hk.symm)
  exact milnorSym_int_neg_one_ne_one hsym1

end PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergUnstableLift

end
