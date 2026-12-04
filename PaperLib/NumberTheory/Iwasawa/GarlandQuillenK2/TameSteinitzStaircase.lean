/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameAvoidStabilize
public import PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameOrbitAcyclicity

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.Determinant.Basic
import PaperLib.Algebra.KTheory.Determinant.Morita

/-!
# Steinitz Conjugation and Building Staircase Admissibility

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the Steinitz-conjugation reduction of vertex stabilizers in `E(P.D)` to `E(P.C)` and the resulting
surjective, functorial equivariant bar-staircase map into
`K₂(P.D) / im(K₂(P.C) → K₂(P.D))` for every `LocalSplitPair F₀ v`:

1. **Steinitz Conjugation (`steinitzConj`)**: for `4 ≤ N` and any `m : ℤ`, builds an explicit
   elementary matrix `T_m ∈ E_{N+2}(P.D)` transporting `canonLat F₀ v m d` (`d < N`) to
   `swapLat F₀ v m d N`, giving forward conjugation `exists_steinitzForward` into `E(P.C)` and
   backward stabilization `steinitzConj_backward_canonLat`.
2. **Building Staircase Admissibility and Surjectivity (`localSplitStaircase`)**: proves
   `IsStaircaseAdmissible` for `buildingComplex F₀ v P.elemDToGL` and `localSplitPsi P`, yielding
   surjective and functorial `localSplitStaircase P` onto `localSplitQuot P`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open PaperLib.Algebra.KTheory (AlgebraicK2)
open Matrix NumberField TauCeti PaperLib.NumberTheory.Iwasawa.TameBoundaryLocalization
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameBarStaircase
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameLatticeBuilding
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameOrbitAcyclicity
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameAvoidStabilize
open scoped BigOperators NumberField
open scoped PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameLatticeBuilding

namespace PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameSteinitzStaircase

section SteinitzPair

variable (F₀ : Type) [Field F₀] [NumberField F₀] (v : HeightOneSpectrum (𝓞 F₀))

/-- Swapped canonical lattice with `exp m` on coordinate `N`, `exp 1` on `{1, …, d}`, and `1`
elsewhere (for `d < N`). -/
@[expose]
def swapLat (m : ℤ) (d N : ℕ) : Submodule (Rv F₀ v) (ℕ →₀ F₀) where
  carrier := {w |
    v.valuation F₀ (w N) ≤ WithZero.exp m ∧
    (∀ i, 1 ≤ i → i ≤ d → v.valuation F₀ (w i) ≤ WithZero.exp (1 : ℤ)) ∧
    (∀ i, i ≠ N → (i = 0 ∨ d < i) → v.valuation F₀ (w i) ≤ 1)}
  add_mem' := fun {x y} hx hy ↦
    ⟨(Valuation.map_add _ _ _).trans (max_le hx.1 hy.1),
     fun i h1 h2 ↦ (Valuation.map_add _ _ _).trans (max_le (hx.2.1 i h1 h2) (hy.2.1 i h1 h2)),
     fun i hN hd ↦ (Valuation.map_add _ _ _).trans (max_le (hx.2.2 i hN hd) (hy.2.2 i hN hd))⟩
  zero_mem' := ⟨by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  smul_mem' := fun r _ hx ↦
    ⟨by rw [Finsupp.smul_apply, Subring.smul_def, smul_eq_mul, map_mul]
        exact (mul_le_mul' ((mem_rv_iff F₀ v).mp r.2) hx.1).trans_eq (one_mul _),
     fun i h1 h2 ↦ by
        rw [Finsupp.smul_apply, Subring.smul_def, smul_eq_mul, map_mul]
        exact (mul_le_mul' ((mem_rv_iff F₀ v).mp r.2) (hx.2.1 i h1 h2)).trans_eq (one_mul _),
     fun i hN hd ↦ by
        rw [Finsupp.smul_apply, Subring.smul_def, smul_eq_mul, map_mul]
        exact (mul_le_mul' ((mem_rv_iff F₀ v).mp r.2) (hx.2.2 i hN hd)).trans_eq (one_mul _)⟩

variable {F₀ v}

/-- Canonical inclusion `E(P.C) →* E(P.D)` for a `LocalSplitPair F₀ v`. -/
def elemCDMap (P : LocalSplitPair F₀ v) :
    TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C →*
      TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D :=
  ((PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map (Subring.inclusion P.hCD)).comp
    (Subgroup.subtype _)).codRestrict _ fun g ↦ by
      have hg : g.1 ∈ (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL P.C).range := by
        rw [PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL P.C]; exact g.2
      obtain ⟨s, hs⟩ := hg
      have hmem :
          PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map (Subring.inclusion P.hCD) g.1 ∈
            (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL P.D).range :=
        ⟨PaperLib.Algebra.KTheory.SteinbergGroup.map (Subring.inclusion P.hCD) s, by
          rw [PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_map, hs]⟩
      rwa [PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL P.D] at hmem

lemma elemDToGL_elemCDMap (P : LocalSplitPair F₀ v)
    (h : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C) :
    P.elemDToGL (elemCDMap P h) =
      PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.C.subtype h.1 := by
  rw [P.elemDToGL_apply]
  change PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.D.subtype
      (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map (Subring.inclusion P.hCD) h.1) = _
  rw [PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_map]; rfl

lemma elemCDMap_avoidElem_injective (P : LocalSplitPair F₀ v) (N : ℕ) :
    Function.Injective ((elemCDMap P).comp (avoidElem P.C N)) := by
  intro h₁ h₂ heq
  have hgl : avoidGL F₀ N (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.C.subtype h₁.1) =
      avoidGL F₀ N (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.C.subtype h₂.1) := by
    have h1 := congrArg P.elemDToGL heq
    simp only [MonoidHom.comp_apply, elemDToGL_elemCDMap, avoidElem_val] at h1
    rwa [avoidGL_map, avoidGL_map] at h1
  obtain ⟨n, u₁, u₂, hu₁, hu₂⟩ := TauCeti.StableGeneralLinearGroup.exists_of₂ h₁.1 h₂.1
  let M := max N n
  let v₁ : GL (Fin M) P.C := TauCeti.stabilizeGL P.C (le_max_right N n) u₁
  let v₂ : GL (Fin M) P.C := TauCeti.stabilizeGL P.C (le_max_right N n) u₂
  have hv₁ : h₁.1 = TauCeti.StableGeneralLinearGroup.of P.C M v₁ := by
    rw [← hu₁, TauCeti.StableGeneralLinearGroup.of_stabilizeGL]
  have hv₂ : h₂.1 = TauCeti.StableGeneralLinearGroup.of P.C M v₂ := by
    rw [← hu₂, TauCeti.StableGeneralLinearGroup.of_stabilizeGL]
  apply Subtype.ext; rw [hv₁, hv₂]; congr 1; apply Units.ext; apply Matrix.ext; intro i j
  apply Subtype.ext
  have haut := congrArg (fun g ↦ stableGLToAut F₀ g (Finsupp.single (avoidIdx N j.1) 1)
    (avoidIdx N i.1)) hgl
  rw [hv₁, hv₂, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of,
    PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of,
    stableGLToAut_avoidGL_apply_ne F₀ N M (le_max_left N n) _ _ (avoidIdx_ne N i.1),
    stableGLToAut_avoidGL_apply_ne F₀ N M (le_max_left N n) _ _ (avoidIdx_ne N i.1)] at haut
  have hi_lt : avoidIdx N i.1 < M + 1 := avoidIdx_lt_succ_of_lt N M i.isLt
  rw [dite_eq_left hi_lt, dite_eq_left hi_lt] at haut
  have hsum : ∀ w : GL (Fin M) F₀,
      (∑ l : Fin M, w.1 ⟨if avoidIdx N i.1 < N then avoidIdx N i.1 else avoidIdx N i.1 - 1,
          by rw [avoidIdx_unavoid]; exact i.isLt⟩ l *
        (Finsupp.single (avoidIdx N j.1) (1 : F₀)) (avoidIdx N l.1)) =
        w.1 i j := fun w ↦ by
    rw [Finset.sum_eq_single j]
    · rw [Finsupp.single_eq_same, mul_one]
      exact congrArg (fun k ↦ w.1 k j) (Fin.ext (avoidIdx_unavoid N i.1))
    · intro l _ hlj
      rw [Finsupp.single_eq_of_ne ((avoidIdx_injective N).ne (Fin.val_injective.ne hlj)), mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hsum, hsum] at haut; exact haut

private def steinitzE0 (P : LocalSplitPair F₀ v) (m : ℤ) (N : ℕ) : GL (Fin (N + 2)) P.D :=
  let h := P.steinitz m
  let a₁ := h.choose; let a₂ := h.choose_spec.choose
  let b₁ := h.choose_spec.choose_spec.choose; let b₂ := h.choose_spec.choose_spec.choose_spec.choose
  have hab := h.choose_spec.choose_spec.choose_spec.choose_spec.1
  pairGL2 (N + 2) (a := ⟨0, by omega⟩) (b := ⟨N + 1, by omega⟩)
    (Fin.ne_of_val_ne (by dsimp only; omega)) b₁ a₂ (-b₂) a₁ (by linear_combination hab)

private def steinitzENinv (P : LocalSplitPair F₀ v) (m : ℤ) (N : ℕ) : GL (Fin (N + 2)) P.D :=
  let h := P.steinitz m
  let a₁ := h.choose; let a₂ := h.choose_spec.choose
  let b₁ := h.choose_spec.choose_spec.choose; let b₂ := h.choose_spec.choose_spec.choose_spec.choose
  have hab := h.choose_spec.choose_spec.choose_spec.choose_spec.1
  pairGL2 (N + 2) (a := ⟨N, by omega⟩) (b := ⟨N + 1, by omega⟩)
    (Fin.ne_of_val_ne (by dsimp only; omega)) a₁ (-a₂) b₂ b₁ (by linear_combination hab)

/-- Steinitz conjugation matrix `T_m ∈ E(P.D)` supported on `{0, N, N + 1}` (`4 ≤ N`)
(`\label{def:gqk2-tss-steinitz}`). -/
def steinitzConj (P : LocalSplitPair F₀ v) (m : ℤ) (N : ℕ) (hN : 4 ≤ N) :
    TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D :=
  ⟨TauCeti.StableGeneralLinearGroup.of P.D (N + 2) (steinitzE0 P m N * steinitzENinv P m N),
    TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup (P.elem_D (by omega) _ (by
      rw [map_mul, steinitzE0, steinitzENinv, pairGL2_det, pairGL2_det, one_mul]))⟩

lemma mapLat_steinitzConj_canonLat (P : LocalSplitPair F₀ v) (m : ℤ) {d N : ℕ}
    (hN : 4 ≤ N) (hd : d < N) :
    mapLat F₀ v (P.elemDToGL (steinitzConj P m N hN)) (canonLat F₀ v m d).1 =
      swapLat F₀ v m d N := by
  let h := P.steinitz m
  let a₁ := h.choose; let a₂ := h.choose_spec.choose
  let b₁ := h.choose_spec.choose_spec.choose; let b₂ := h.choose_spec.choose_spec.choose_spec.choose
  have hspec := h.choose_spec.choose_spec.choose_spec.choose_spec
  have hab := hspec.1
  have ha₁ : v.valuation F₀ (a₁ : F₀) ≤ WithZero.exp m := hspec.2.1
  have ha₂ : v.valuation F₀ (a₂ : F₀) ≤ WithZero.exp m := hspec.2.2.1
  have hb₁ : v.valuation F₀ (b₁ : F₀) ≤ WithZero.exp (-m) := hspec.2.2.2.1
  have hb₂ : v.valuation F₀ (b₂ : F₀) ≤ WithZero.exp (-m) := hspec.2.2.2.2
  have hF_hab : (a₁ : F₀) * (b₁ : F₀) + (a₂ : F₀) * (b₂ : F₀) = 1 := by
    have h1 := congrArg P.D.subtype hab
    simpa only [map_add, map_mul, map_one, Subring.coe_subtype] using h1
  let E0F : TauCeti.StableGeneralLinearGroup F₀ :=
    TauCeti.StableGeneralLinearGroup.of F₀ (N + 2)
      (pairGL2 (N + 2) (a := ⟨0, by omega⟩) (b := ⟨N + 1, by omega⟩)
        (Fin.ne_of_val_ne (by dsimp only; omega)) (b₁ : F₀) (a₂ : F₀) (-(b₂ : F₀)) (a₁ : F₀)
        (by linear_combination hF_hab))
  let ENF : TauCeti.StableGeneralLinearGroup F₀ :=
    TauCeti.StableGeneralLinearGroup.of F₀ (N + 2)
      (pairGL2 (N + 2) (a := ⟨N, by omega⟩) (b := ⟨N + 1, by omega⟩)
        (Fin.ne_of_val_ne (by dsimp only; omega)) (a₁ : F₀) (-(a₂ : F₀)) (b₂ : F₀) (b₁ : F₀)
        (by linear_combination hF_hab))
  have hT_eq : P.elemDToGL (steinitzConj P m N hN) = E0F * ENF := by
    rw [P.elemDToGL_apply]
    change PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.D.subtype
      (TauCeti.StableGeneralLinearGroup.of P.D (N + 2) (steinitzE0 P m N * steinitzENinv P m N)) = _
    rw [PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of, map_mul, map_mul]
    congr 1
    · change TauCeti.StableGeneralLinearGroup.of F₀ (N + 2)
        (Units.map (P.D.subtype.mapMatrix (m := Fin (N + 2))).toMonoidHom (steinitzE0 P m N)) = _
      congr 1; simp only [steinitzE0, pairGL2_map]; simp [a₁, a₂, b₁, b₂]
    · change TauCeti.StableGeneralLinearGroup.of F₀ (N + 2)
        (Units.map (P.D.subtype.mapMatrix (m := Fin (N + 2))).toMonoidHom (steinitzENinv P m N)) = _
      congr 1; simp only [steinitzENinv, pairGL2_map]; simp [a₁, a₂, b₁, b₂]
  have hmul_le : ∀ {x y : F₀} {r s : ℤ},
      v.valuation F₀ x ≤ WithZero.exp r → v.valuation F₀ y ≤ WithZero.exp s →
      v.valuation F₀ (x * y) ≤ WithZero.exp (r + s) := fun hx hy ↦ by
    rw [map_mul, WithZero.exp_add]; exact mul_le_mul' hx hy
  have hmul_one : ∀ {x y : F₀} {r : ℤ},
      v.valuation F₀ x ≤ WithZero.exp r → v.valuation F₀ y ≤ WithZero.exp (-r) →
      v.valuation F₀ (x * y) ≤ 1 := fun hx hy ↦
    (hmul_le hx hy).trans_eq (by rw [add_neg_cancel]; rfl)
  have hfwd : ∀ w ∈ (canonLat F₀ v m d).1,
      stableGLToAut F₀ (E0F * ENF) w ∈ swapLat F₀ v m d N := fun w hw ↦ by
    rw [mem_canonLat_iff] at hw
    let y := stableGLToAut F₀ ENF w
    have hy0 : y 0 = w 0 := by
      simp [y, ENF, stableGLToAut_pairGL2, show (0 : ℕ) ≠ N by omega]
    have hyN : y N = (a₁ : F₀) * w N + (-(a₂ : F₀)) * w (N + 1) := by
      simp [y, ENF, stableGLToAut_pairGL2]
    have hyN1 : y (N + 1) = (b₂ : F₀) * w N + (b₁ : F₀) * w (N + 1) := by
      simp [y, ENF, stableGLToAut_pairGL2]
    have hy_ot : ∀ i, i ≠ N → i ≠ N + 1 → y i = w i := fun i h1 h2 ↦ by
      simp [y, ENF, stableGLToAut_pairGL2, h1, h2]
    have hvN : v.valuation F₀ (w N) ≤ 1 := hw.2.2 N (by omega)
    have hvN1 : v.valuation F₀ (w (N + 1)) ≤ 1 := hw.2.2 (N + 1) (by omega)
    have hvyN1 : v.valuation F₀ (y (N + 1)) ≤ WithZero.exp (-m) := by
      rw [hyN1]
      exact (Valuation.map_add _ _ _).trans (max_le
        ((map_mul _ _ _).trans_le ((mul_le_mul' hb₂ hvN).trans_eq (mul_one _)))
        ((map_mul _ _ _).trans_le ((mul_le_mul' hb₁ hvN1).trans_eq (mul_one _))))
    have hact : ∀ k, stableGLToAut F₀ (E0F * ENF) w k = stableGLToAut F₀ E0F y k := fun k ↦ by
      rw [map_mul]; rfl
    refine ⟨?_, fun i h1 h2 ↦ ?_, fun i hN' hd' ↦ ?_⟩
    · rw [hact, show stableGLToAut F₀ E0F y N = y N by
          simp [E0F, stableGLToAut_pairGL2, show N ≠ 0 by omega], hyN]
      exact (Valuation.map_add _ _ _).trans (max_le
        ((map_mul _ _ _).trans_le ((mul_le_mul' ha₁ hvN).trans_eq (mul_one _)))
        ((map_mul _ _ _).trans_le (by rw [Valuation.map_neg]; exact
          (mul_le_mul' ha₂ hvN1).trans_eq (mul_one _))))
    · rw [hact, show stableGLToAut F₀ E0F y i = y i by
          simp [E0F, stableGLToAut_pairGL2, show i ≠ 0 by omega, show i ≠ N + 1 by omega],
        hy_ot i (by omega) (by omega)]
      exact hw.2.1 i h1 h2
    · by_cases hi0 : i = 0
      · subst hi0
        rw [hact, show stableGLToAut F₀ E0F y 0 = (b₁ : F₀) * y 0 + (a₂ : F₀) * y (N + 1) by
            simp [E0F, stableGLToAut_pairGL2], hy0]
        exact (Valuation.map_add _ _ _).trans (max_le
          (hmul_one hb₁ (by simpa [neg_neg] using hw.1)) (hmul_one ha₂ hvyN1))
      · by_cases hiN1 : i = N + 1
        · subst hiN1
          rw [hact, show stableGLToAut F₀ E0F y (N + 1) =
              (-(b₂ : F₀)) * y 0 + (a₁ : F₀) * y (N + 1) by
              simp [E0F, stableGLToAut_pairGL2], hy0]
          exact (Valuation.map_add _ _ _).trans (max_le
            (by rw [neg_mul, Valuation.map_neg]; exact hmul_one hb₂ (by simpa [neg_neg] using hw.1))
            (hmul_one ha₁ hvyN1))
        · rw [hact, show stableGLToAut F₀ E0F y i = y i by
              simp [E0F, stableGLToAut_pairGL2, hi0, hiN1], hy_ot i hN' hiN1]
          exact hw.2.2 i (hd'.resolve_left hi0)
  have hbwd : ∀ z ∈ swapLat F₀ v m d N,
      stableGLToAut F₀ (E0F * ENF)⁻¹ z ∈ (canonLat F₀ v m d).1 := fun z hz ↦ by
    have hE0inv : E0F⁻¹ = TauCeti.StableGeneralLinearGroup.of F₀ (N + 2)
        (pairGL2 (N + 2) (a := ⟨0, by omega⟩) (b := ⟨N + 1, by omega⟩)
          (Fin.ne_of_val_ne (by dsimp only; omega)) (a₁ : F₀) (-(a₂ : F₀)) (b₂ : F₀) (b₁ : F₀)
          (by linear_combination hF_hab)) := by
      dsimp only [E0F]; rw [← map_inv]; congr 1; apply Units.ext
      rw [val_inv_pairGL2, val_pairGL2, neg_neg]
    have hENinv : ENF⁻¹ = TauCeti.StableGeneralLinearGroup.of F₀ (N + 2)
        (pairGL2 (N + 2) (a := ⟨N, by omega⟩) (b := ⟨N + 1, by omega⟩)
          (Fin.ne_of_val_ne (by dsimp only; omega)) (b₁ : F₀) (a₂ : F₀) (-(b₂ : F₀)) (a₁ : F₀)
          (by linear_combination hF_hab)) := by
      dsimp only [ENF]; rw [← map_inv]; congr 1; apply Units.ext
      rw [val_inv_pairGL2, val_pairGL2, neg_neg]
    let y := stableGLToAut F₀ E0F⁻¹ z
    have hy0 : y 0 = (a₁ : F₀) * z 0 + (-(a₂ : F₀)) * z (N + 1) := by
      simp [y, hE0inv, stableGLToAut_pairGL2]
    have hyN1 : y (N + 1) = (b₂ : F₀) * z 0 + (b₁ : F₀) * z (N + 1) := by
      simp [y, hE0inv, stableGLToAut_pairGL2]
    have hy_ot : ∀ i, i ≠ 0 → i ≠ N + 1 → y i = z i := fun i h1 h2 ↦ by
      simp [y, hE0inv, stableGLToAut_pairGL2, h1, h2]
    have hz0 : v.valuation F₀ (z 0) ≤ 1 := hz.2.2 0 (by omega) (Or.inl rfl)
    have hzN1 : v.valuation F₀ (z (N + 1)) ≤ 1 := hz.2.2 (N + 1) (by omega) (Or.inr (by omega))
    have hvyN1 : v.valuation F₀ (y (N + 1)) ≤ WithZero.exp (-m) := by
      rw [hyN1]
      exact (Valuation.map_add _ _ _).trans (max_le
        ((map_mul _ _ _).trans_le ((mul_le_mul' hb₂ hz0).trans_eq (mul_one _)))
        ((map_mul _ _ _).trans_le ((mul_le_mul' hb₁ hzN1).trans_eq (mul_one _))))
    have hvyN : v.valuation F₀ (y N) ≤ WithZero.exp m := by
      rw [hy_ot N (by omega) (by omega)]; exact hz.1
    have hact : ∀ k, stableGLToAut F₀ (E0F * ENF)⁻¹ z k = stableGLToAut F₀ ENF⁻¹ y k := fun k ↦ by
      rw [_root_.mul_inv_rev, map_mul]; rfl
    rw [mem_canonLat_iff]
    refine ⟨?_, fun i h1 h2 ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hact, show stableGLToAut F₀ ENF⁻¹ y 0 = y 0 by
          simp [hENinv, stableGLToAut_pairGL2, show (0 : ℕ) ≠ N by omega], hy0]
      exact (Valuation.map_add _ _ _).trans (max_le
        ((map_mul _ _ _).trans_le ((mul_le_mul' ha₁ hz0).trans_eq (mul_one _)))
        ((map_mul _ _ _).trans_le (by rw [Valuation.map_neg]; exact
          (mul_le_mul' ha₂ hzN1).trans_eq (mul_one _))))
    · rw [hact, show stableGLToAut F₀ ENF⁻¹ y i = y i by
          simp [hENinv, stableGLToAut_pairGL2, show i ≠ N by omega, show i ≠ N + 1 by omega],
        hy_ot i (by omega) (by omega)]
      exact hz.2.1 i h1 h2
    · by_cases hiN : i = N
      · subst i
        rw [hact, show stableGLToAut F₀ ENF⁻¹ y N = (b₁ : F₀) * y N + (a₂ : F₀) * y (N + 1) by
            simp [hENinv, stableGLToAut_pairGL2]]
        exact (Valuation.map_add _ _ _).trans (max_le
          (hmul_one hb₁ (by simpa [neg_neg] using hvyN)) (hmul_one ha₂ hvyN1))
      · by_cases hiN1 : i = N + 1
        · subst hiN1
          rw [hact, show stableGLToAut F₀ ENF⁻¹ y (N + 1) =
              (-(b₂ : F₀)) * y N + (a₁ : F₀) * y (N + 1) by
              simp [hENinv, stableGLToAut_pairGL2]]
          exact (Valuation.map_add _ _ _).trans (max_le
            (by rw [neg_mul, Valuation.map_neg]; exact
              hmul_one hb₂ (by simpa [neg_neg] using hvyN))
            (hmul_one ha₁ hvyN1))
        · rw [hact, show stableGLToAut F₀ ENF⁻¹ y i = y i by
              simp [hENinv, stableGLToAut_pairGL2, hiN, hiN1], hy_ot i (by omega) hiN1]
          exact hz.2.2 i hiN (Or.inr hi)
  ext z; rw [hT_eq, mem_mapLat_iff]
  exact ⟨fun hz ↦ by
      have h1 := hfwd _ hz
      have h2 : stableGLToAut F₀ (E0F * ENF) (stableGLToAut F₀ (E0F * ENF)⁻¹ z) = z := by
        change (stableGLToAut F₀ (E0F * ENF) * stableGLToAut F₀ (E0F * ENF)⁻¹) z = z
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      rwa [h2] at h1,
    fun hz ↦ hbwd z hz⟩

lemma steinitzConj_backward_canonLat (P : LocalSplitPair F₀ v) (m : ℤ) {d N : ℕ}
    (hN : 4 ≤ N) (hd : d < N) (h : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C)
    (hh : P.elemDToGL (elemCDMap P h) • canonLat F₀ v 0 d = canonLat F₀ v 0 d) :
    P.elemDToGL ((steinitzConj P m N hN)⁻¹ * elemCDMap P (avoidElem P.C N h) *
        steinitzConj P m N hN) • canonLat F₀ v m d = canonLat F₀ v m d := by
  have hswap : mapLat F₀ v (P.elemDToGL (elemCDMap P (avoidElem P.C N h))) (swapLat F₀ v m d N) =
      swapLat F₀ v m d N := by
    have hmap_eq : ∀ g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C,
        P.elemDToGL (elemCDMap P g) • canonLat F₀ v 0 d = canonLat F₀ v 0 d →
        ∀ w ∈ swapLat F₀ v m d N,
          stableGLToAut F₀ (P.elemDToGL (elemCDMap P (avoidElem P.C N g))) w ∈
            swapLat F₀ v m d N := by
      intro g hg w hw
      obtain ⟨n, u, hu⟩ := TauCeti.StableGeneralLinearGroup.exists_of g.1
      let M := max N n
      let uM : GL (Fin M) P.C := TauCeti.stabilizeGL P.C (le_max_right N n) u
      have hg_eq : g.1 = TauCeti.StableGeneralLinearGroup.of P.C M uM := by
        rw [← hu, TauCeti.StableGeneralLinearGroup.of_stabilizeGL]
      let uF : GL (Fin M) F₀ := Units.map (P.C.subtype.mapMatrix (m := Fin M)).toMonoidHom uM
      have hgF : P.elemDToGL (elemCDMap P g) = TauCeti.StableGeneralLinearGroup.of F₀ M uF := by
        rw [elemDToGL_elemCDMap, hg_eq, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of]
      have havF : P.elemDToGL (elemCDMap P (avoidElem P.C N g)) =
          avoidGL F₀ N (TauCeti.StableGeneralLinearGroup.of F₀ M uF) := by
        rw [elemDToGL_elemCDMap, avoidElem_val, avoidGL_map, hg_eq,
          PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of]
      let w' : ℕ →₀ F₀ := (w.support.image fun k ↦ if k < N then k else k - 1).sum fun l ↦
        Finsupp.single l (w (avoidIdx N l))
      have hw'_apply : ∀ l : ℕ, w' l = w (avoidIdx N l) := fun l ↦ by
        change Finsupp.lapply (R := F₀) l w' = _
        rw [map_sum]
        simp only [Finsupp.lapply_apply]
        by_cases hmem : avoidIdx N l ∈ w.support
        · rw [Finset.sum_eq_single l]
          · simp
          · intro l' _ hl'; rw [Finsupp.single_eq_of_ne hl'.symm]
          · intro hnot
            refine False.elim (hnot (Finset.mem_image.mpr ⟨avoidIdx N l, hmem,
              avoidIdx_unavoid N l⟩))
        · rw [Finsupp.notMem_support_iff.mp hmem]
          exact Finset.sum_eq_zero fun l' _ ↦ by
            by_cases hll : l = l'
            · subst hll; rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hmem]
            · rw [Finsupp.single_eq_of_ne hll]
      have hw'_mem : w' ∈ (canonLat F₀ v 0 d).1 := by
        rw [mem_canonLat_iff]
        refine ⟨?_, fun i h1 h2 ↦ ?_, fun i hi ↦ ?_⟩
        · rw [hw'_apply, avoidIdx_lt N (by omega)]; exact hw.2.2 0 (by omega) (Or.inl rfl)
        · rw [hw'_apply, avoidIdx_lt N (by omega)]; exact hw.2.1 i h1 h2
        · rw [hw'_apply]
          exact hw.2.2 (avoidIdx N i) (avoidIdx_ne N i) (Or.inr (avoidIdx_gt_of_gt N d i hi))
      have hgw'_mem : stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ M uF) w' ∈
          (canonLat F₀ v 0 d).1 := by
        have h1 : stableGLToAut F₀ (P.elemDToGL (elemCDMap P g)) w' ∈
            (P.elemDToGL (elemCDMap P g) • canonLat F₀ v 0 d).1 := by
          rw [smul_rvLattice_val]; exact mapLat_apply_mem _ hw'_mem
        rw [hg] at h1; rwa [← hgF]
      rw [mem_canonLat_iff] at hgw'_mem
      have hcoord : ∀ k, k ≠ N →
          stableGLToAut F₀ (avoidGL F₀ N (TauCeti.StableGeneralLinearGroup.of F₀ M uF)) w k =
            stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ M uF) w'
              (if k < N then k else k - 1) := fun k hk ↦ by
        rw [stableGLToAut_avoidGL_apply_ne F₀ N M (le_max_left N n) uF w hk]
        by_cases hkM : k < M + 1
        · rw [dite_eq_left hkM, stableGLToAut_of_apply_lt F₀ M uF w' (by split_ifs <;> omega)]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hw'_apply]
        · rw [dite_eq_right hkM, stableGLToAut_of_apply_ge F₀ M uF w' (by split_ifs <;> omega),
            hw'_apply]
          congr 1; exact (avoidIdx_of_unavoid N k hk).symm
      rw [havF]
      refine ⟨?_, fun i h1 h2 ↦ ?_, fun i hN' hd' ↦ ?_⟩
      · rw [stableGLToAut_avoidGL_self]; exact hw.1
      · rw [hcoord i (by omega), ite_eq_left (by omega : i < N)]; exact hgw'_mem.2.1 i h1 h2
      · rw [hcoord i hN']
        rcases hd' with rfl | hid
        · rw [ite_eq_left (by omega : 0 < N)]; exact hgw'_mem.1
        · exact hgw'_mem.2.2 _ (by split_ifs <;> omega)
    ext w; rw [mem_mapLat_iff]
    constructor
    · intro hw
      have h1 := hmap_eq h hh _ hw
      simpa [← map_mul] using h1
    · intro hw
      have hh_inv : P.elemDToGL (elemCDMap P h⁻¹) • canonLat F₀ v 0 d = canonLat F₀ v 0 d := by
        rw [map_inv, map_inv, inv_smul_eq_iff, hh]
      have h1 := hmap_eq h⁻¹ hh_inv w hw
      simpa [map_inv] using h1
  apply Subtype.ext
  rw [smul_rvLattice_val, map_mul, map_mul, map_inv, mapLat_mul, mapLat_mul,
    mapLat_steinitzConj_canonLat P m hN hd, hswap, ← mapLat_steinitzConj_canonLat P m hN hd,
    ← mapLat_mul, inv_mul_cancel, mapLat_one]

lemma steinitzConj_backward_canonLat_zero (P : LocalSplitPair F₀ v) (m : ℤ) {N : ℕ}
    (hN : 4 ≤ N) (h : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C) :
    P.elemDToGL ((steinitzConj P m N hN)⁻¹ * elemCDMap P (avoidElem P.C N h) *
        steinitzConj P m N hN) • canonLat F₀ v m 0 = canonLat F₀ v m 0 := by
  refine steinitzConj_backward_canonLat P m hN (by omega) h ?_
  have hstd : (canonLat F₀ v 0 0).1 = stdLat F₀ v := by
    ext w; rw [mem_canonLat_iff, mem_stdLat_iff]; simp only [mem_rv_iff]
    exact ⟨fun ⟨h0, _, hhi⟩ k ↦ by
        by_cases hk : k = 0
        · subst hk; exact h0
        · exact hhi k (by omega),
      fun hk ↦ ⟨hk 0, fun _ h1 h0 ↦ by omega, fun i _ ↦ hk i⟩⟩
  apply Subtype.ext; rw [smul_rvLattice_val, hstd]
  obtain ⟨n, u, hu⟩ := TauCeti.StableGeneralLinearGroup.exists_of h.1
  let uF : GL (Fin n) F₀ := Units.map (P.C.subtype.mapMatrix (m := Fin n)).toMonoidHom u
  have hgl : P.elemDToGL (elemCDMap P h) = TauCeti.StableGeneralLinearGroup.of F₀ n uF := by
    rw [elemDToGL_elemCDMap, ← hu, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of]
  rw [hgl]
  refine mapLat_eq_of_le_of_det_eq F₀ v ?_ ?_
  · rw [mapLat_of_stdLat_le_iff]
    intro i j; exact ((P.mem_C_iff _).mp (u.1 i j).2).2
  · rw [← hgl, P.elemDToGL_det, Units.val_one, map_one]

/-- Steinitz conjugation commutes with elementary generators supported on `{1, …, N - 1}`
(`1 ≤ i, j < N`), since `steinitzConj P m N hN` is supported on `{0, N, N + 1}`. -/
lemma steinitzConj_comm_gen (P : LocalSplitPair F₀ v) (m : ℤ) {N : ℕ} (hN : 4 ≤ N)
    {i j : ℕ} (hij : i ≠ j) (hi1 : 1 ≤ i) (hiN : i < N) (hj1 : 1 ≤ j) (hjN : j < N) (t : P.C) :
    (steinitzConj P m N hN)⁻¹ *
        elemCDMap P (avoidElem P.C N
          (toStableElem P.C (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij t))) *
        steinitzConj P m N hN =
      elemCDMap P (toStableElem P.C (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij t)) :=
        by
  have hav : avoidElem P.C N (toStableElem P.C (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen
    hij t)) =
      toStableElem P.C (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij t) := by
    rw [avoidElem_toStableElem, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.mapIndex_gen]
    congr 1; simp only [avoidIdx_lt N hiN, avoidIdx_lt N hjN]
  rw [hav]
  apply Subtype.ext
  let pi : Fin (N + 2) := ⟨i, by omega⟩
  let pj : Fin (N + 2) := ⟨j, by omega⟩
  have hpij : pi ≠ pj := Fin.ne_of_val_ne hij
  let T : GL (Fin (N + 2)) P.D := TauCeti.transvectionUnit hpij (Subring.inclusion P.hCD t)
  have hgenC : (toStableElem P.C (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij t)).1 =
      TauCeti.StableGeneralLinearGroup.of P.C (N + 2) (TauCeti.transvectionUnit hpij t) :=
    PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_gen_of_lt (by omega) (by omega) hij t
  have hgenD : (elemCDMap P (toStableElem P.C (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen
    hij t))).1 =
      TauCeti.StableGeneralLinearGroup.of P.D (N + 2) T := by
    change PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map (Subring.inclusion P.hCD)
      (toStableElem P.C (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij t)).1 = _
    rw [hgenC, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of]
    congr 1; apply Units.ext; apply Matrix.ext; intro r s
    change Subring.inclusion P.hCD ((TauCeti.transvectionUnit hpij t).1 r s) = T.1 r s
    simp only [T, TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, map_add]
    split_ifs <;> simp
  have hcomm_pair : ∀ {a b : Fin (N + 2)} (hab : a ≠ b) (p q r s : P.D) (hdet : p * s - q * r = 1),
      a ≠ pi → a ≠ pj → b ≠ pi → b ≠ pj →
      pairGL2 (N + 2) hab p q r s hdet * T = T * pairGL2 (N + 2) hab p q r s hdet := by
    intro a b hab p q r s hdet hapi hapj hbpi hbpj
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, val_pairGL2,
      TauCeti.coe_transvectionUnit_eq_one_add_single, mul_add, add_mul, mul_one, one_mul]
    congr 1
    apply Matrix.ext; intro x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : (∑ k : Fin (N + 2), pairMat2 (N + 2) hab p q r s x k *
        Matrix.single pi pj (Subring.inclusion P.hCD t) k y) =
        Matrix.single pi pj (Subring.inclusion P.hCD t) x y := by
      rw [Finset.sum_eq_single pi]
      · rw [pairMat2_apply, Matrix.single_apply, Matrix.single_apply]
        simp only [hapi.symm, hbpi.symm, and_false, ↓reduceIte, Matrix.one_apply]
        by_cases hx : x = pi <;> by_cases hy : y = pj <;> simp [hx, hy, eq_comm]
      · intro k _ hki; simp [hki.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hR : (∑ k : Fin (N + 2), Matrix.single pi pj (Subring.inclusion P.hCD t) x k *
        pairMat2 (N + 2) hab p q r s k y) =
        Matrix.single pi pj (Subring.inclusion P.hCD t) x y := by
      rw [Finset.sum_eq_single pj]
      · rw [pairMat2_apply, Matrix.single_apply, Matrix.single_apply]
        simp only [hapj.symm, hbpj.symm, false_and, ↓reduceIte, Matrix.one_apply]
        by_cases hx : x = pi <;> by_cases hy : y = pj <;> simp [hx, hy, eq_comm]
      · intro k _ hkj; simp [hkj.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    exact hL.trans hR.symm
  have hcomm0 : steinitzE0 P m N * T = T * steinitzE0 P m N :=
    hcomm_pair _ _ _ _ _ _ (Fin.ne_of_val_ne (by dsimp [pi]; omega))
      (Fin.ne_of_val_ne (by dsimp [pj]; omega)) (Fin.ne_of_val_ne (by dsimp [pi]; omega))
      (Fin.ne_of_val_ne (by dsimp [pj]; omega))
  have hcommN : steinitzENinv P m N * T = T * steinitzENinv P m N :=
    hcomm_pair _ _ _ _ _ _ (Fin.ne_of_val_ne (by dsimp [pi]; omega))
      (Fin.ne_of_val_ne (by dsimp [pj]; omega)) (Fin.ne_of_val_ne (by dsimp [pi]; omega))
      (Fin.ne_of_val_ne (by dsimp [pj]; omega))
  have hcomm : (steinitzE0 P m N * steinitzENinv P m N) * T =
      T * (steinitzE0 P m N * steinitzENinv P m N) := by
    rw [mul_assoc, hcommN, ← mul_assoc, hcomm0, mul_assoc]
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hgenD]
  change (TauCeti.StableGeneralLinearGroup.of P.D (N + 2)
      (steinitzE0 P m N * steinitzENinv P m N))⁻¹ *
    TauCeti.StableGeneralLinearGroup.of P.D (N + 2) T *
    TauCeti.StableGeneralLinearGroup.of P.D (N + 2) (steinitzE0 P m N * steinitzENinv P m N) = _
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  rw [mul_assoc, ← hcomm, inv_mul_cancel_left]

/-- Forward Steinitz conjugation on `< N`-supported elements of `Stab_{E(P.D)}(canonLat m 0)`
(`\label{thm:gqk2-tss-steinitz}`). -/
theorem exists_steinitzForward (P : LocalSplitPair F₀ v) (m : ℤ) {N : ℕ} (hN : 4 ≤ N)
    (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
    (hg_supp : ∃ u : GL (Fin N) P.D, g.1 = TauCeti.StableGeneralLinearGroup.of P.D N u)
    (hg_fix : P.elemDToGL g • canonLat F₀ v m 0 = canonLat F₀ v m 0) :
    ∃ h : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C,
      steinitzConj P m N hN * g * (steinitzConj P m N hN)⁻¹ = elemCDMap P (avoidElem P.C N h) := by
  obtain ⟨u, hu⟩ := hg_supp
  let u2 : GL (Fin (N + 2)) P.D := TauCeti.stabilizeGL P.D (by omega : N ≤ N + 2) u
  have hcomm : steinitzENinv P m N * u2 = u2 * steinitzENinv P m N := by
    apply Units.ext; apply Matrix.ext; intro i j
    simp only [Units.val_mul, Matrix.mul_apply]
    have hE : ∀ r c : Fin (N + 2),
        (steinitzENinv P m N).1 r c ≠ 0 → (r = c ∨ (N ≤ r.1 ∧ N ≤ c.1)) := fun r c hne ↦ by
      by_contra hcon; push Not at hcon
      apply hne
      rw [steinitzENinv, val_pairGL2, pairMat2_apply]
      have h1 : ¬(r = ⟨N, by omega⟩ ∧ c = ⟨N, by omega⟩) := by
        rintro ⟨rfl, rfl⟩; exact hcon.1 rfl
      have h2 : ¬(r = ⟨N, by omega⟩ ∧ c = ⟨N + 1, by omega⟩) := by
        rintro ⟨rfl, rfl⟩; have := hcon.2 (by dsimp only; omega); dsimp only at this; omega
      have h3 : ¬(r = ⟨N + 1, by omega⟩ ∧ c = ⟨N, by omega⟩) := by
        rintro ⟨rfl, rfl⟩; have := hcon.2 (by dsimp only; omega); dsimp only at this; omega
      have h4 : ¬(r = ⟨N + 1, by omega⟩ ∧ c = ⟨N + 1, by omega⟩) := by
        rintro ⟨rfl, rfl⟩; exact hcon.1 rfl
      simp [h1, h2, h3, h4, hcon.1]
    have hU : ∀ r c : Fin (N + 2),
        u2.1 r c = if hrc : r.1 < N ∧ c.1 < N then u.1 ⟨r.1, hrc.1⟩ ⟨c.1, hrc.2⟩
          else (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) P.D) r c := fun r c ↦
      TauCeti.coe_stabilizeGL_apply (by omega) u r c
    by_cases hi : i.1 < N
    · have hE_i : ∀ k : Fin (N + 2), (steinitzENinv P m N).1 i k = if i = k then 1 else 0 :=
        fun k ↦ by
          rw [steinitzENinv, val_pairGL2, pairMat2_apply]
          have ha : i ≠ ⟨N, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
          have hb : i ≠ ⟨N + 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [ha, hb, Matrix.one_apply]
      have hlhs : (∑ k : Fin (N + 2), (steinitzENinv P m N).1 i k * u2.1 k j) = u2.1 i j := by
        rw [Finset.sum_eq_single i]
        · rw [hE_i i, ite_eq_left rfl, one_mul]
        · intro k _ hki; rw [hE_i k, ite_eq_right hki.symm, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hlhs]
      by_cases hj : j.1 < N
      · symm; rw [Finset.sum_eq_single j]
        · have hE_j : (steinitzENinv P m N).1 j j = 1 := by
            rw [steinitzENinv, val_pairGL2, pairMat2_apply]
            have ha : j ≠ ⟨N, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            have hb : j ≠ ⟨N + 1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [ha, hb]
          rw [hE_j, mul_one]
        · intro k _ hkj
          have hE_kj : (steinitzENinv P m N).1 k j = 0 := by
            by_contra hne; rcases hE k j hne with rfl | ⟨_, h2⟩
            · exact hkj rfl
            · omega
          rw [hE_kj, mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [hU i j, dite_eq_right (by omega),
          Matrix.one_apply_ne (by intro heq; subst heq; omega)]
        symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k.1 < N
        · have hE_kj : (steinitzENinv P m N).1 k j = 0 := by
            by_contra hne; rcases hE k j hne with rfl | ⟨h1, _⟩ <;> omega
          rw [hE_kj, mul_zero]
        · rw [hU i k, dite_eq_right (by omega),
            Matrix.one_apply_ne (by intro heq; subst heq; omega), zero_mul]
    · have hU_i : ∀ k : Fin (N + 2), u2.1 i k = if i = k then 1 else 0 := fun k ↦ by
        rw [hU i k, dite_eq_right (by omega), Matrix.one_apply]
      have hrhs : (∑ k : Fin (N + 2), u2.1 i k * (steinitzENinv P m N).1 k j) =
          (steinitzENinv P m N).1 i j := by
        rw [Finset.sum_eq_single i]
        · rw [hU_i i, ite_eq_left rfl, one_mul]
        · intro k _ hki; rw [hU_i k, ite_eq_right hki.symm, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hrhs]
      by_cases hj : j.1 < N
      · have hE_ij : (steinitzENinv P m N).1 i j = 0 := by
          by_contra hne; rcases hE i j hne with rfl | ⟨_, h2⟩ <;> omega
        rw [hE_ij]
        exact Finset.sum_eq_zero fun k _ ↦ by
          by_cases hk : k.1 < N
          · have hE_ik : (steinitzENinv P m N).1 i k = 0 := by
              by_contra hne; rcases hE i k hne with rfl | ⟨_, h2⟩ <;> omega
            rw [hE_ik, zero_mul]
          · rw [hU k j, dite_eq_right (by omega),
              Matrix.one_apply_ne (by intro heq; subst heq; omega), mul_zero]
      · rw [Finset.sum_eq_single j]
        · rw [hU j j, dite_eq_right (by omega), Matrix.one_apply_eq, mul_one]
        · intro k _ hkj
          by_cases hk : k.1 < N
          · have hE_ik : (steinitzENinv P m N).1 i k = 0 := by
              by_contra hne; rcases hE i k hne with rfl | ⟨_, h2⟩ <;> omega
            rw [hE_ik, zero_mul]
          · rw [hU k j, dite_eq_right (by omega), Matrix.one_apply_ne hkj, mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
  let H : GL (Fin (N + 2)) P.D := steinitzE0 P m N * u2 * (steinitzE0 P m N)⁻¹
  have hH_conj : (steinitzConj P m N hN * g * (steinitzConj P m N hN)⁻¹).1 =
      TauCeti.StableGeneralLinearGroup.of P.D (N + 2) H := by
    change TauCeti.StableGeneralLinearGroup.of P.D (N + 2)
        (steinitzE0 P m N * steinitzENinv P m N) * g.1 *
        (TauCeti.StableGeneralLinearGroup.of P.D (N + 2)
          (steinitzE0 P m N * steinitzENinv P m N))⁻¹ = _
    rw [hu, ← TauCeti.StableGeneralLinearGroup.of_stabilizeGL (by omega : N ≤ N + 2) u]
    change _ * TauCeti.StableGeneralLinearGroup.of P.D (N + 2) u2 * _ = _
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1; simp only [H, _root_.mul_inv_rev, mul_assoc]
    rw [← mul_assoc (steinitzENinv P m N) u2, hcomm]; group
  have hH_fixN : ∀ k : Fin (N + 2),
      H.1 ⟨N, by omega⟩ k = (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) P.D) ⟨N, by omega⟩ k ∧
      H.1 k ⟨N, by omega⟩ = (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) P.D) k ⟨N, by omega⟩ := by
    have hE0N : ∀ k : Fin (N + 2),
        (steinitzE0 P m N).1 ⟨N, by omega⟩ k = (if ⟨N, by omega⟩ = k then 1 else 0) ∧
        (steinitzE0 P m N).1 k ⟨N, by omega⟩ = (if k = ⟨N, by omega⟩ then 1 else 0) ∧
        ((steinitzE0 P m N)⁻¹).1 ⟨N, by omega⟩ k = (if ⟨N, by omega⟩ = k then 1 else 0) ∧
        ((steinitzE0 P m N)⁻¹).1 k ⟨N, by omega⟩ = (if k = ⟨N, by omega⟩ then 1 else 0) :=
      fun k ↦ by
        have hN0 : (⟨N, by omega⟩ : Fin (N + 2)) ≠ ⟨0, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp only; omega)
        have hN1 : (⟨N, by omega⟩ : Fin (N + 2)) ≠ ⟨N + 1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp only; omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [steinitzE0, val_pairGL2, pairMat2_apply]
          simp only [hN0, hN1, false_and, ↓reduceIte, Matrix.one_apply]
        · rw [steinitzE0, val_pairGL2, pairMat2_apply]
          simp only [hN0, hN1, and_false, ↓reduceIte, Matrix.one_apply]
        · rw [steinitzE0, val_inv_pairGL2, pairMat2_apply]
          simp only [hN0, hN1, false_and, ↓reduceIte, Matrix.one_apply]
        · rw [steinitzE0, val_inv_pairGL2, pairMat2_apply]
          simp only [hN0, hN1, and_false, ↓reduceIte, Matrix.one_apply]
    have hu2N : ∀ k : Fin (N + 2),
        u2.1 ⟨N, by omega⟩ k = (if ⟨N, by omega⟩ = k then 1 else 0) ∧
        u2.1 k ⟨N, by omega⟩ = (if k = ⟨N, by omega⟩ then 1 else 0) := fun k ↦ by
      constructor
      · rw [TauCeti.coe_stabilizeGL_apply, dite_eq_right (by dsimp only; omega), Matrix.one_apply]
      · rw [TauCeti.coe_stabilizeGL_apply, dite_eq_right (by dsimp only; omega), Matrix.one_apply]
    intro k; constructor
    · simp only [H, Units.val_mul, Matrix.mul_apply]
      rw [Finset.sum_eq_single ⟨N, by omega⟩]
      · rw [Finset.sum_eq_single ⟨N, by omega⟩]
        · rw [(hE0N _).1, (hu2N _).1, (hE0N k).2.2.1]; simp [Matrix.one_apply]
        · intro r _ hr; rw [(hE0N r).1, ite_eq_right hr.symm, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro r _ hr
        rw [Finset.sum_eq_single ⟨N, by omega⟩]
        · rw [(hE0N _).1, (hu2N r).1, ite_eq_right hr.symm]; simp
        · intro s _ hs; rw [(hE0N s).1, ite_eq_right hs.symm, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [H, Units.val_mul, Matrix.mul_apply]
      rw [Finset.sum_eq_single ⟨N, by omega⟩]
      · rw [(hE0N _).2.2.2, ite_eq_left rfl, mul_one, Finset.sum_eq_single ⟨N, by omega⟩]
        · rw [(hu2N _).2, ite_eq_left rfl, mul_one, (hE0N k).2.1, Matrix.one_apply]
        · intro r _ hr; rw [(hu2N r).2, ite_eq_right hr, mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro r _ hr; rw [(hE0N r).2.2.2, ite_eq_right hr, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  have hH_swap : mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ (N + 2)
      (Units.map (P.D.subtype.mapMatrix (m := Fin (N + 2))).toMonoidHom H)) (swapLat F₀ v m 0 N) =
      swapLat F₀ v m 0 N := by
    have h1 : P.elemDToGL (steinitzConj P m N hN * g * (steinitzConj P m N hN)⁻¹) =
        TauCeti.StableGeneralLinearGroup.of F₀ (N + 2)
          (Units.map (P.D.subtype.mapMatrix (m := Fin (N + 2))).toMonoidHom H) := by
      rw [P.elemDToGL_apply, hH_conj, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of]
    have hcancel : mapLat F₀ v (P.elemDToGL (steinitzConj P m N hN))⁻¹
        (mapLat F₀ v (P.elemDToGL (steinitzConj P m N hN)) (canonLat F₀ v m 0).1) =
        (canonLat F₀ v m 0).1 := by
      rw [← mapLat_mul, inv_mul_cancel, mapLat_one]
    have hfix : mapLat F₀ v (P.elemDToGL g) (canonLat F₀ v m 0).1 = (canonLat F₀ v m 0).1 :=
      congrArg Subtype.val hg_fix
    rw [← h1, map_mul, map_mul, map_inv, mapLat_mul, mapLat_mul,
      ← mapLat_steinitzConj_canonLat P m hN (by omega), hcancel, hfix,
      mapLat_steinitzConj_canonLat P m hN (by omega)]
  have hH_memC : ∀ i j : Fin (N + 2), (H.1 i j : F₀) ∈ P.C := fun i j ↦ by
    rw [P.mem_C_iff]; refine ⟨(H.1 i j).2, (mem_rv_iff F₀ v).mpr ?_⟩
    by_cases hiN : i = ⟨N, by omega⟩
    · subst hiN; rw [(hH_fixN j).1, Matrix.one_apply]; split_ifs <;> simp
    · by_cases hjN : j = ⟨N, by omega⟩
      · subst hjN; rw [(hH_fixN i).2, Matrix.one_apply]; split_ifs; simp
      · have hej : Finsupp.single j.1 (1 : F₀) ∈ swapLat F₀ v m 0 N := by
          refine ⟨by rw [Finsupp.single_eq_of_ne (fun h ↦ hjN (Fin.ext h.symm))]; simp,
            fun _ h1 h0 ↦ by omega, fun l _ _ ↦ by
              by_cases hlj : l = j.1
              · subst hlj; simp
              · rw [Finsupp.single_eq_of_ne hlj]; simp⟩
        have hact : stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ (N + 2)
            (Units.map (P.D.subtype.mapMatrix (m := Fin (N + 2))).toMonoidHom H))
            (Finsupp.single j.1 1) ∈ swapLat F₀ v m 0 N :=
          hH_swap ▸ mapLat_apply_mem _ hej
        have hent : stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ (N + 2)
            (Units.map (P.D.subtype.mapMatrix (m := Fin (N + 2))).toMonoidHom H))
            (Finsupp.single j.1 1) i.1 = (H.1 i j : F₀) := by
          rw [stableGLToAut_of_apply_lt F₀ (N + 2) _ _ i.isLt, Finset.sum_eq_single j]
          · rw [Finsupp.single_eq_same, mul_one]; rfl
          · intro l _ hlj
            rw [Finsupp.single_eq_of_ne (Fin.val_injective.ne hlj), mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [← hent]
        exact hact.2.2 i.1 (fun h ↦ hiN (Fin.ext h)) (by omega)
  let e := avoidPerm N (N + 1) (by omega)
  let H' : GL (Fin (N + 2)) P.D := reindexGL e.symm H
  have hH'_eq : ∀ a b : Fin (N + 2), H'.1 a b = H.1 (e a) (e b) := fun a b ↦ by
    dsimp only [H']; rw [coe_reindexGL_apply]; rfl
  have hH'inv_eq : ∀ a b : Fin (N + 2), (H'⁻¹).1 a b = (H⁻¹).1 (e a) (e b) := fun a b ↦ by
    dsimp only [H']; rw [← map_inv, coe_reindexGL_apply]; rfl
  have hH'_last : ∀ k : Fin (N + 2),
      H'.1 ⟨N + 1, by omega⟩ k = (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) P.D) ⟨N + 1, by omega⟩ k ∧
      H'.1 k ⟨N + 1, by omega⟩ = (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) P.D) k ⟨N + 1, by omega⟩ :=
    fun k ↦ by
      have helast : e ⟨N + 1, by omega⟩ = ⟨N, by omega⟩ := avoidPerm_apply_last N (N + 1) (by omega)
      constructor
      · rw [hH'_eq, helast, (hH_fixN (e k)).1, Matrix.one_apply, Matrix.one_apply]
        have heq : (⟨N, by omega⟩ : Fin (N + 2)) = e k ↔ (⟨N + 1, by omega⟩ : Fin (N + 2)) = k := by
          rw [← helast, e.injective.eq_iff]
        simp [heq]
      · rw [hH'_eq, helast, (hH_fixN (e k)).2, Matrix.one_apply, Matrix.one_apply]
        have heq : e k = (⟨N, by omega⟩ : Fin (N + 2)) ↔ k = (⟨N + 1, by omega⟩ : Fin (N + 2)) := by
          rw [← helast, e.injective.eq_iff]
        simp [heq]
  have hHinv_memC : ∀ i j : Fin (N + 2), ((H⁻¹).1 i j : F₀) ∈ P.C := fun i j ↦ by
    have hinv_eq : (H⁻¹).1 =
        (((Matrix.GeneralLinearGroup.det H)⁻¹ : P.Dˣ) : P.D) • H.1.adjugate := by
      have hdet : H.1.det * (((Matrix.GeneralLinearGroup.det H)⁻¹ : P.Dˣ) : P.D) = 1 := by
        rw [← Matrix.GeneralLinearGroup.val_det_apply, ← Units.val_mul, mul_inv_cancel,
          Units.val_one]
      have h1 : H.1 * ((((Matrix.GeneralLinearGroup.det H)⁻¹ : P.Dˣ) : P.D) • H.1.adjugate) =
          1 := by
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, hdet, one_smul]
      have h2 := congrArg (fun X ↦ (H⁻¹).1 * X) h1
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_mul, mul_one] at h2
      exact h2.symm
    have hdet1 : Matrix.GeneralLinearGroup.det H = 1 := by
      have hg_det := P.elemDToGL_det g
      have hH_detF : ((Matrix.GeneralLinearGroup.det H : P.Dˣ) : F₀) = 1 := by
        have h1 : ((Matrix.GeneralLinearGroup.det H : P.Dˣ) : F₀) =
            ((Matrix.GeneralLinearGroup.det u : P.Dˣ) : F₀) := by
          simp only [H, map_mul, map_inv, mul_inv_cancel_comm, u2, TauCeti.det_stabilizeGL]
        rw [h1]
        have h2 : PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det F₀ (P.elemDToGL g) =
            Units.map P.D.subtype.toMonoidHom (Matrix.GeneralLinearGroup.det u) := by
          rw [P.elemDToGL_apply, hu, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of,
            PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det_of]
          apply Units.ext
          change (P.D.subtype.mapMatrix u.1).det = P.D.subtype u.1.det
          exact (RingHom.map_det P.D.subtype u.1).symm
        rw [hg_det] at h2; exact (congrArg Units.val h2).symm
      apply Units.ext; apply Subtype.ext; exact hH_detF
    let HCmat : Matrix (Fin (N + 2)) (Fin (N + 2)) P.C :=
      Matrix.of fun a b ↦ ⟨(H.1 a b : F₀), hH_memC a b⟩
    have hmapHC : (Subring.inclusion P.hCD).mapMatrix HCmat = H.1 := by
      ext a b; rfl
    have hadj : H.1.adjugate i j = Subring.inclusion P.hCD (HCmat.adjugate i j) := by
      have ha := RingHom.map_adjugate (Subring.inclusion P.hCD) HCmat
      rw [hmapHC] at ha; exact congrArg (fun X : Matrix _ _ P.D ↦ X i j) ha.symm
    rw [hinv_eq, hdet1, inv_one, Units.val_one, one_smul, hadj]
    exact (HCmat.adjugate i j).2
  let M_C : Matrix (Fin (N + 1)) (Fin (N + 1)) P.C :=
    Matrix.of fun i j ↦ ⟨(H'.1 i.castSucc j.castSucc : F₀), by
      rw [hH'_eq]; exact hH_memC (e i.castSucc) (e j.castSucc)⟩
  let N_C : Matrix (Fin (N + 1)) (Fin (N + 1)) P.C :=
    Matrix.of fun i j ↦ ⟨((H'⁻¹).1 i.castSucc j.castSucc : F₀), by
      rw [hH'inv_eq]; exact hHinv_memC (e i.castSucc) (e j.castSucc)⟩
  have hMN : M_C * N_C = 1 := by
    apply Matrix.ext; intro i j; apply Subtype.ext
    change P.C.subtype ((M_C * N_C) i j) =
      P.C.subtype ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) P.C) i j)
    rw [Matrix.mul_apply, map_sum]
    have hfull : (∑ k : Fin (N + 2), H'.1 i.castSucc k * (H'⁻¹).1 k j.castSucc) =
        (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) P.D) i.castSucc j.castSucc := by
      rw [← Matrix.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [Fin.sum_univ_castSucc] at hfull
    have hlast0 : H'.1 i.castSucc (Fin.last (N + 1)) = 0 := by
      rw [show Fin.last (N + 1) = ⟨N + 1, by omega⟩ from rfl, (hH'_last i.castSucc).2,
        Matrix.one_apply_ne (Fin.ne_of_val_ne
          (by simp only [Fin.val_castSucc]; have := i.isLt; omega))]
    rw [hlast0, zero_mul, add_zero] at hfull
    have hF := congrArg P.D.subtype hfull
    simpa [M_C, N_C, Matrix.one_apply, Fin.castSucc_inj] using hF
  have hNM : N_C * M_C = 1 := by
    apply Matrix.ext; intro i j; apply Subtype.ext
    change P.C.subtype ((N_C * M_C) i j) =
      P.C.subtype ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) P.C) i j)
    rw [Matrix.mul_apply, map_sum]
    have hfull : (∑ k : Fin (N + 2), (H'⁻¹).1 i.castSucc k * H'.1 k j.castSucc) =
        (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) P.D) i.castSucc j.castSucc := by
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [Fin.sum_univ_castSucc] at hfull
    have hlast0 : H'.1 (Fin.last (N + 1)) j.castSucc = 0 := by
      rw [show Fin.last (N + 1) = ⟨N + 1, by omega⟩ from rfl, (hH'_last j.castSucc).1,
        Matrix.one_apply_ne (Fin.ne_of_val_ne
          (by simp only [Fin.val_castSucc]; have := j.isLt; omega))]
    rw [hlast0, mul_zero, add_zero] at hfull
    have hF := congrArg P.D.subtype hfull
    simpa [M_C, N_C, Matrix.one_apply, Fin.castSucc_inj] using hF
  let uC : GL (Fin (N + 1)) P.C := ⟨M_C, N_C, hMN, hNM⟩
  have hstab_uC : Units.map ((Subring.inclusion P.hCD).mapMatrix (m := Fin (N + 2))).toMonoidHom
      (TauCeti.stabilizeGL P.C (Nat.le_succ (N + 1)) uC) = H' := by
    apply Units.ext; ext i j
    change ((TauCeti.stabilizeGL P.C (Nat.le_succ (N + 1)) uC).1 i j : F₀) = (H'.1 i j : F₀)
    rw [TauCeti.coe_stabilizeGL_apply]
    by_cases hlt : i.1 < N + 1 ∧ j.1 < N + 1
    · rw [dite_eq_left hlt]; rfl
    · rw [dite_eq_right hlt]
      by_cases hi : i.1 = N + 1
      · have hi' : i = ⟨N + 1, by omega⟩ := Fin.ext hi
        rw [hi', (hH'_last j).1, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
      · have hi_lt : i.1 < N + 1 := by have := i.isLt; omega
        have hj_ge : N + 1 ≤ j.1 := not_lt.mp fun h ↦ hlt ⟨hi_lt, h⟩
        have hj' : j = ⟨N + 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
        rw [hj', (hH'_last i).2, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have huC_det : Matrix.GeneralLinearGroup.det uC = 1 := by
    apply Units.ext; apply Subtype.ext
    have hdet1 : (Subring.inclusion P.hCD) (Matrix.GeneralLinearGroup.det uC : P.C) =
        (Matrix.GeneralLinearGroup.det H' : P.D) := by
      have h1 := congrArg Matrix.GeneralLinearGroup.det hstab_uC
      have h2 : Matrix.GeneralLinearGroup.det
          (Units.map ((Subring.inclusion P.hCD).mapMatrix (m := Fin (N + 2))).toMonoidHom
            (TauCeti.stabilizeGL P.C (Nat.le_succ (N + 1)) uC)) =
          Units.map (Subring.inclusion P.hCD).toMonoidHom (Matrix.GeneralLinearGroup.det uC) := by
        apply Units.ext
        change ((Subring.inclusion P.hCD).mapMatrix
          (TauCeti.stabilizeGL P.C (Nat.le_succ (N + 1)) uC).1).det =
          (Subring.inclusion P.hCD) uC.1.det
        rw [← RingHom.map_det, ← Matrix.GeneralLinearGroup.val_det_apply,
          TauCeti.det_stabilizeGL, Matrix.GeneralLinearGroup.val_det_apply]
      rw [h2] at h1; exact congrArg Units.val h1
    have hH'_det : ((Matrix.GeneralLinearGroup.det H' : P.Dˣ) : F₀) = 1 := by
      have hd1 : H'.1.det = H.1.det := by
        dsimp only [H']; rw [val_reindexGL]; exact Matrix.det_reindex_self e.symm H.1
      have hd2 : ((Matrix.GeneralLinearGroup.det H : P.Dˣ) : F₀) = 1 := by
        have h1 : ((Matrix.GeneralLinearGroup.det H : P.Dˣ) : F₀) =
            ((Matrix.GeneralLinearGroup.det u : P.Dˣ) : F₀) := by
          simp only [H, map_mul, map_inv, mul_inv_cancel_comm, u2, TauCeti.det_stabilizeGL]
        rw [h1]
        have h2 : PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det F₀ (P.elemDToGL g) =
            Units.map P.D.subtype.toMonoidHom (Matrix.GeneralLinearGroup.det u) := by
          rw [P.elemDToGL_apply, hu, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of,
            PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det_of]
          apply Units.ext
          change (P.D.subtype.mapMatrix u.1).det = P.D.subtype u.1.det
          exact (RingHom.map_det P.D.subtype u.1).symm
        rw [P.elemDToGL_det g] at h2; exact (congrArg Units.val h2).symm
      rw [Matrix.GeneralLinearGroup.val_det_apply, hd1, ← Matrix.GeneralLinearGroup.val_det_apply]
      exact hd2
    have hF := congrArg P.D.subtype hdet1
    exact hF.trans hH'_det
  let hC : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C :=
    ⟨TauCeti.StableGeneralLinearGroup.of P.C (N + 1) uC,
      TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup (P.elem_C (by omega) uC huC_det)⟩
  refine ⟨hC, Subtype.ext ?_⟩
  rw [hH_conj]
  change _ = PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map (Subring.inclusion P.hCD)
    (avoidElem P.C N hC).1
  rw [avoidElem_val, avoidGL_of, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of]
  have heq_mat : Units.map ((Subring.inclusion P.hCD).mapMatrix
      (m := Fin (max N (N + 1) + 1))).toMonoidHom
      (avoidFinGL P.C N (N + 1) uC) =
      TauCeti.stabilizeGL P.D (by omega : N + 2 ≤ max N (N + 1) + 1) H := by
    apply Units.ext; apply Matrix.ext; intro i j
    have hi : i.1 < N + 2 := by omega
    have hj : j.1 < N + 2 := by omega
    rw [TauCeti.coe_stabilizeGL_apply, dite_eq_left ⟨hi, hj⟩]
    have hre : reindexGL e H' = H := by
      apply Units.ext; apply Matrix.ext; intro a b; simp [H', coe_reindexGL_apply]
    rw [← hre, ← hstab_uC, avoidFinGL_apply, coe_reindexGL_apply]
    change (Subring.inclusion P.hCD)
        ((reindexGL (avoidPerm N (max N (N + 1)) (le_max_left N (N + 1)))
          (TauCeti.stabilizeGL P.C (Nat.le_succ (max N (N + 1)))
            (TauCeti.stabilizeGL P.C (le_max_right N (N + 1)) uC))).1 i j) =
      (Subring.inclusion P.hCD)
        ((TauCeti.stabilizeGL P.C (Nat.le_succ (N + 1)) uC).1 (e.symm ⟨i.1, hi⟩) (e.symm ⟨j.1, hj⟩))
    congr 1
    rw [coe_reindexGL_apply, TauCeti.stabilizeGL_stabilizeGL,
      TauCeti.coe_stabilizeGL_apply, TauCeti.coe_stabilizeGL_apply]
    have hsym : ∀ (k : Fin (max N (N + 1) + 1)) (hk : k.1 < N + 2),
        ((avoidPerm N (max N (N + 1)) (le_max_left N (N + 1))).symm k).1 =
          (e.symm ⟨k.1, hk⟩).1 := fun k hk ↦ by
      rw [avoidPerm_symm_val, avoidPerm_symm_val]; dsimp only; split_ifs <;> omega
    have hsi := hsym i hi
    have hsj := hsym j hj
    by_cases hlt : ((avoidPerm N (max N (N + 1)) (le_max_left N (N + 1))).symm i).1 < N + 1 ∧
        ((avoidPerm N (max N (N + 1)) (le_max_left N (N + 1))).symm j).1 < N + 1
    · rw [dite_eq_left hlt, dite_eq_left (by rw [← hsi, ← hsj]; exact hlt)]
      exact congrArg₂ uC.1 (Fin.ext hsi) (Fin.ext hsj)
    · rw [dite_eq_right hlt, dite_eq_right (by rw [← hsi, ← hsj]; exact hlt),
        Matrix.one_apply, Matrix.one_apply]
      have heq : (avoidPerm N (max N (N + 1)) (le_max_left N (N + 1))).symm i =
          (avoidPerm N (max N (N + 1)) (le_max_left N (N + 1))).symm j ↔
          e.symm ⟨i.1, hi⟩ = e.symm ⟨j.1, hj⟩ := by
        rw [Fin.ext_iff, Fin.ext_iff, hsi, hsj]
      simp only [heq]
  rw [heq_mat, TauCeti.StableGeneralLinearGroup.of_stabilizeGL]

end SteinitzPair


/-! ### 3. Building Staircase Admissibility, Surjectivity, and Functoriality -/

section StaircaseAdmissibility

attribute [local instance] SimpGSet.instAct

variable {F₀ : Type} [Field F₀] [NumberField F₀] {v : HeightOneSpectrum (𝓞 F₀)}

/-- Relative `K₂` cokernel `Additive (K₂(P.D)) ⧸ im(K₂(P.C) → K₂(P.D))` for a local split pair `P`
(`\label{def:gqk2-tss-quot}`). -/
abbrev localSplitQuot (P : LocalSplitPair F₀ v) :=
  Additive (PaperLib.Algebra.KTheory.AlgebraicK2 P.D) ⧸
    (MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map (Subring.inclusion
      P.hCD))).range

/-- Quotient Schur transgression `M(E(P.D)) →+ localSplitQuot P` (`\label{def:gqk2-tss-quot}`). -/
def localSplitPsi (P : LocalSplitPair F₀ v) :
    Group.SchurMultiplier (TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D) →+
      localSplitQuot P :=
  (QuotientAddGroup.mk' _).comp (stableElemSchurToK2 P.D)

lemma localSplitPsi_surjective (P : LocalSplitPair F₀ v) :
    Function.Surjective (localSplitPsi P) :=
  (QuotientAddGroup.mk'_surjective _).comp (stableElemSchurToK2_surjective P.D)

lemma localSplitPsi_comp_elemCDMap (P : LocalSplitPair F₀ v)
    (x : Group.SchurMultiplier (TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C)) :
    localSplitPsi P (schurMap (elemCDMap P) x) = 0 := by
  dsimp only [localSplitPsi, AddMonoidHom.comp_apply]
  have hnat : MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map (Subring.inclusion
    P.hCD))
      (stableElemSchurToK2 P.C x) = stableElemSchurToK2 P.D (schurMap (elemCDMap P) x) :=
    stableElemSchurToK2_natural (Subring.inclusion P.hCD) x
  rw [← hnat, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact ⟨stableElemSchurToK2 P.C x, rfl⟩

/-- Functorial map `localSplitQuot P₁ →+ localSplitQuot P₂` for nested local split pairs
`P₁.C ≤ P₂.C` and `P₁.D ≤ P₂.D` (`\label{def:gqk2-tss-quot}`). -/
@[expose]
def localSplitQuotMap {P₁ P₂ : LocalSplitPair F₀ v} (hC : P₁.C ≤ P₂.C) (hD : P₁.D ≤ P₂.D) :
    localSplitQuot P₁ →+ localSplitQuot P₂ :=
  QuotientAddGroup.lift _
    ((QuotientAddGroup.mk' _).comp
      (MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map (Subring.inclusion hD))))
    fun y hy ↦ by
      obtain ⟨x, rfl⟩ := hy
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff]
      refine ⟨MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map (Subring.inclusion
        hC)) x, ?_⟩
      apply Additive.toMul.injective
      change PaperLib.Algebra.KTheory.AlgebraicK2.map (Subring.inclusion P₂.hCD)
          (PaperLib.Algebra.KTheory.AlgebraicK2.map (Subring.inclusion hC) (Additive.toMul x)) =
        PaperLib.Algebra.KTheory.AlgebraicK2.map (Subring.inclusion hD)
          (PaperLib.Algebra.KTheory.AlgebraicK2.map (Subring.inclusion P₁.hCD) (Additive.toMul x))
      rw [PaperLib.Algebra.KTheory.AlgebraicK2.map_map,
        PaperLib.Algebra.KTheory.AlgebraicK2.map_map]; rfl

/-- Induced elementary inclusion `E(P₁.D) →* E(P₂.D)` for `P₁.D ≤ P₂.D`. -/
def elemDIncl {P₁ P₂ : LocalSplitPair F₀ v} (hD : P₁.D ≤ P₂.D) :
    TauCeti.StableGeneralLinearGroup.elementarySubgroup P₁.D →*
      TauCeti.StableGeneralLinearGroup.elementarySubgroup P₂.D :=
  ((PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map (Subring.inclusion hD)).comp
    (Subgroup.subtype _)).codRestrict _ fun g ↦ by
      have hg : g.1 ∈ (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL P₁.D).range := by
        rw [PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL P₁.D]; exact g.2
      obtain ⟨s, hs⟩ := hg
      have hmem :
          PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map (Subring.inclusion hD) g.1 ∈
            (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL P₂.D).range :=
        ⟨PaperLib.Algebra.KTheory.SteinbergGroup.map (Subring.inclusion hD) s, by
          rw [PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_map, hs]⟩
      rwa [PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL P₂.D] at hmem

@[simp]
lemma elemDToGL_elemDIncl {P₁ P₂ : LocalSplitPair F₀ v} (hD : P₁.D ≤ P₂.D)
    (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P₁.D) :
    P₂.elemDToGL (elemDIncl hD g) = P₁.elemDToGL g := by
  rw [P₂.elemDToGL_apply, P₁.elemDToGL_apply]
  change PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P₂.D.subtype
      (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map (Subring.inclusion hD) g.1) = _
  rw [PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_map]; rfl

/-- **Building Staircase Admissibility**: for every `LocalSplitPair F₀ v`,
`(buildingComplex F₀ v P.elemDToGL, localSplitPsi P)` is staircase-admissible: vertex-stabilizer
`H₁` vanishes and every `X₀`-supported vertical `2`-cycle is killed by `localSplitPsi P`
(`\label{thm:gqk2-tss-admissible}`). -/
private lemma single_mem_range_vD2_of_hom {G H X : Type} [Group G] [Group H] [MulAction G X]
    [Group.IsPerfect H] (β : H →* G) (rx : X) (hβ_fix : ∀ a, β a • rx = rx) (h : H) :
    Finsupp.single (β h, rx) (1 : ℤ) ∈ LinearMap.range (vD2 (G := G) (X := X)) := by
  let Rng := LinearMap.range (vD2 (G := G) (X := X))
  have h1_rng : Finsupp.single ((1 : G), rx) (1 : ℤ) ∈ Rng :=
    ⟨Finsupp.single ((1, 1), rx) 1, by rw [vD2_single, inv_one, one_smul, one_mul]; abel⟩
  have hadd_mem : ∀ a b : G, a • rx = rx → b • rx = rx →
      Finsupp.single (a * b, rx) (1 : ℤ) - Finsupp.single (a, rx) 1 - Finsupp.single (b, rx) 1 ∈
        Rng := fun a b ha _ ↦ by
    refine ⟨-Finsupp.single ((a, b), rx) 1, ?_⟩
    rw [map_neg, vD2_single, show a⁻¹ • rx = rx from inv_smul_eq_iff.mpr ha.symm]; abel
  let M : Subgroup H :=
    { carrier := {a | Finsupp.single (β a, rx) (1 : ℤ) ∈ Rng}
      one_mem' := by change Finsupp.single (β 1, rx) 1 ∈ Rng; rw [map_one]; exact h1_rng
      mul_mem' := fun {a b} ha hb ↦ by
        change Finsupp.single (β (a * b), rx) 1 ∈ Rng
        have h1 := Rng.add_mem (hadd_mem (β a) (β b) (hβ_fix a) (hβ_fix b)) (Rng.add_mem ha hb)
        rw [map_mul]
        exact Eq.mp (congrArg (· ∈ Rng) (by abel)) h1
      inv_mem' := fun {a} ha ↦ by
        change Finsupp.single (β a⁻¹, rx) 1 ∈ Rng
        have h2 := hadd_mem (β a) (β a⁻¹) (hβ_fix a) (hβ_fix a⁻¹)
        rw [← map_mul, mul_inv_cancel, map_one] at h2
        have h3 := Rng.sub_mem (Rng.sub_mem h1_rng ha) h2
        exact Eq.mp (congrArg (· ∈ Rng) (by abel)) h3 }
  have hcomm_le : commutator H ≤ M := by
    rw [commutator, Subgroup.commutator_le]
    intro a _ b _
    have hab := hadd_mem (β a) (β b) (hβ_fix a) (hβ_fix b)
    have hai := hadd_mem (β a) (β a⁻¹) (hβ_fix a) (hβ_fix a⁻¹)
    have hbi := hadd_mem (β b) (β b⁻¹) (hβ_fix b) (hβ_fix b⁻¹)
    have h3 := hadd_mem (β (a * b)) (β a⁻¹) (hβ_fix (a * b)) (hβ_fix a⁻¹)
    have h4 := hadd_mem (β (a * b * a⁻¹)) (β b⁻¹) (hβ_fix (a * b * a⁻¹)) (hβ_fix b⁻¹)
    rw [← map_mul, mul_inv_cancel, map_one] at hai hbi
    simp only [map_mul] at h3 h4
    have hc : Finsupp.single (β a * β b * β a⁻¹ * β b⁻¹, rx) (1 : ℤ) =
        (Finsupp.single (β a * β b * β a⁻¹ * β b⁻¹, rx) 1 -
          Finsupp.single (β a * β b * β a⁻¹, rx) 1 - Finsupp.single (β b⁻¹, rx) 1) +
        (Finsupp.single (β a * β b * β a⁻¹, rx) 1 -
          Finsupp.single (β a * β b, rx) 1 - Finsupp.single (β a⁻¹, rx) 1) +
        (Finsupp.single (β a * β b, rx) 1 -
          Finsupp.single (β a, rx) 1 - Finsupp.single (β b, rx) 1) -
        (Finsupp.single (1, rx) 1 - Finsupp.single (β a, rx) 1 - Finsupp.single (β a⁻¹, rx) 1) -
        (Finsupp.single (1, rx) 1 - Finsupp.single (β b, rx) 1 - Finsupp.single (β b⁻¹, rx) 1) +
        Finsupp.single (1, rx) 1 + Finsupp.single (1, rx) 1 := by abel
    change Finsupp.single (β (a * b * a⁻¹ * b⁻¹), rx) 1 ∈ Rng
    simp only [map_mul]
    rw [hc]
    exact Rng.add_mem (Rng.add_mem (Rng.sub_mem (Rng.sub_mem
      (Rng.add_mem (Rng.add_mem h4 h3) hab) hai) hbi) h1_rng) h1_rng
  have hM_top : M = ⊤ := eq_top_iff.mpr <| by
    rw [← Group.IsPerfect.commutator_eq_top (G := H)]; exact hcomm_le
  have hmem : h ∈ M := hM_top.symm ▸ Subgroup.mem_top h
  exact hmem

private lemma building_h1_vanish (P : LocalSplitPair F₀ v) :
    let G := TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D
    let K := buildingComplex F₀ v P.elemDToGL
    ∀ y : G × K.X 0 →₀ ℤ, vD1 y = 0 → y ∈ LinearMap.range (vD2 (G := G) (X := K.X 0)) := by
  classical
  intro G K z hz
  let rep : K.X 0 → K.X 0 := fun x ↦
    canonSimplex F₀ v ⟨fun _ ↦ latVal F₀ v (x.1 0), fun _ _ _ ↦ le_rfl⟩
  have hrep_inv : ∀ (g : G) (x : K.X 0), rep (g • x) = rep x := fun g x ↦ by
    dsimp only [rep]; congr 1; apply OrderHom.ext; funext _
    exact latVal_smul_of_det_eq_one F₀ v (P.elemDToGL_det g) (x.1 0)
  have hex_sec : ∀ x : K.X 0, ∃ g : G, g • rep x = x := fun x ↦ by
    obtain ⟨g, hg⟩ := exists_elemD_smul_canonLat P (x.1 0)
    refine ⟨g⁻¹, Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ ?_))⟩
    fin_cases i
    change P.elemDToGL g⁻¹ • (rep x).1 0 = x.1 0
    have hrep0 : (rep x).1 0 = canonLat F₀ v (latVal F₀ v (x.1 0)) 0 := by
      simp [rep, canonSimplex_apply]; rfl
    rw [hrep0, map_inv, inv_smul_eq_iff, hg]
  choose sec hsec using hex_sec
  let hS : G → K.X 0 → G := fun g x ↦ (sec (g⁻¹ • x))⁻¹ * g⁻¹ * sec x
  have hhS_fix : ∀ (g : G) (x : K.X 0), (hS g x)⁻¹ • rep x = rep x := fun g x ↦ by
    have hinv : (hS g x)⁻¹ = (sec x)⁻¹ * g * sec (g⁻¹ • x) := by dsimp only [hS]; group
    rw [hinv, mul_smul, mul_smul,
      show sec (g⁻¹ • x) • rep x = g⁻¹ • x by rw [← hrep_inv g⁻¹ x, hsec],
      smul_inv_smul, inv_smul_eq_iff, hsec x]
  obtain ⟨w, hw⟩ := shapiro_q1_reduce rep sec hsec z hz
  have hred_mem : (Finsupp.lsum ℤ fun gx : G × K.X 0 ↦
        Finsupp.lsingle (R := ℤ) ((hS gx.1 gx.2)⁻¹, rep gx.2)) z ∈
      LinearMap.range (vD2 (G := G) (X := K.X 0)) := by
    rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun ⟨g, x⟩ _ ↦ ?_
    rw [Finsupp.lsum_single, Finsupp.lsingle_apply]
    let g' : G := (hS g x)⁻¹
    let rx : K.X 0 := rep x
    have hg'_fix : P.elemDToGL g' • canonLat F₀ v (latVal F₀ v (x.1 0)) 0 =
        canonLat F₀ v (latVal F₀ v (x.1 0)) 0 := by
      have h0 : P.elemDToGL g' • (rep x).1 0 = (rep x).1 0 :=
        congrArg (fun σ : K.X 0 ↦ σ.1 0) (hhS_fix g x)
      have hrep0 : (rep x).1 0 = canonLat F₀ v (latVal F₀ v (x.1 0)) 0 := by
        simp [rep, canonSimplex_apply]; rfl
      rwa [hrep0] at h0
    obtain ⟨n, u, hu⟩ := TauCeti.StableGeneralLinearGroup.exists_of g'.1
    let N := max 4 n
    have hN : 4 ≤ N := le_max_left 4 n
    have hg'_supp : ∃ uN : GL (Fin N) P.D, g'.1 = TauCeti.StableGeneralLinearGroup.of P.D N uN :=
      ⟨TauCeti.stabilizeGL P.D (le_max_right 4 n) u, by
        rw [TauCeti.StableGeneralLinearGroup.of_stabilizeGL, hu]⟩
    obtain ⟨hC, hhC⟩ := exists_steinitzForward P (latVal F₀ v (x.1 0)) hN g' hg'_supp hg'_fix
    let β : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C →* G :=
      ((MulAut.conj (steinitzConj P (latVal F₀ v (x.1 0)) N hN)⁻¹).toMonoidHom.comp
        (elemCDMap P)).comp (avoidElem P.C N)
    have hβ_fix : ∀ a, β a • rx = rx := fun a ↦ by
      apply Subtype.ext; apply OrderHom.ext; funext i; fin_cases i
      change P.elemDToGL ((steinitzConj P _ N hN)⁻¹ * elemCDMap P (avoidElem P.C N a) *
          ((steinitzConj P _ N hN)⁻¹)⁻¹) • (rep x).1 0 = (rep x).1 0
      have hrep0 : (rep x).1 0 = canonLat F₀ v (latVal F₀ v (x.1 0)) 0 := by
        simp [rep, canonSimplex_apply]; rfl
      rw [inv_inv, hrep0]
      exact steinitzConj_backward_canonLat_zero P (latVal F₀ v (x.1 0)) hN a
    have hg'_eq : g' = β hC := by
      simp only [β, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      rw [← hhC]; group
    have _ : Group.IsPerfect (TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C) :=
      PaperLib.Algebra.KTheory.SteinbergGroup.isPerfect_elementarySubgroup P.C
    have h1_mem : Finsupp.single (g', rx) (1 : ℤ) ∈
        LinearMap.range (vD2 (G := G) (X := K.X 0)) := by
      rw [hg'_eq]; exact single_mem_range_vD2_of_hom β rx hβ_fix hC
    rw [show Finsupp.single (g', rx) (z (g, x)) = (z (g, x)) • Finsupp.single (g', rx) (1 : ℤ) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    exact (LinearMap.range _).smul_mem (z (g, x)) h1_mem
  obtain ⟨w₂, hw₂⟩ := hred_mem
  refine ⟨w₂ + w, ?_⟩
  rw [map_add, hw₂]
  have hw' : vD2 w = z - (Finsupp.lsum ℤ fun gx : G × K.X 0 ↦
      Finsupp.lsingle (R := ℤ) ((hS gx.1 gx.2)⁻¹, rep gx.2)) z := hw
  rw [hw', add_sub_cancel]

private lemma schurMap_comp_apply {G₁ G₂ G₃ : Type} [Group G₁] [Group G₂] [Group G₃]
    (f : G₂ →* G₃) (g : G₁ →* G₂) (x : Group.SchurMultiplier G₁) :
    schurMap f (schurMap g x) = schurMap (f.comp g) x := by
  obtain ⟨z, rfl⟩ := Group.SchurMultiplier.mk_surjective x
  simp only [schurMap_mk]
  congr 1; apply Subtype.ext
  change Finsupp.mapDomain (fun p ↦ (f p.1, f p.2))
      (Finsupp.mapDomain (fun p ↦ (g p.1, g p.2)) z.1) =
    Finsupp.mapDomain (fun p ↦ (f (g p.1), f (g p.2))) z.1
  rw [← Finsupp.mapDomain_comp]; rfl

private lemma localSplitPsi_kill_of_conj (P : LocalSplitPair F₀ v)
    {H : Type} [Group H] (ι : H →* TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
    (T : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
    (ψ : H →* TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C)
    (hconj : ∀ a : H, T * ι a * T⁻¹ = elemCDMap P (ψ a))
    (x : Group.SchurMultiplier H) :
    localSplitPsi P (schurMap ι x) = 0 := by
  have h1 : localSplitPsi P (schurMap (MulAut.conj T).toMonoidHom (schurMap ι x)) =
      localSplitPsi P (schurMap ι x) :=
    congrArg (QuotientAddGroup.mk' _) (stableElemSchurToK2_innerConj T (schurMap ι x))
  rw [← h1, schurMap_comp_apply,
    show (MulAut.conj T).toMonoidHom.comp ι = (elemCDMap P).comp ψ from MonoidHom.ext hconj,
    ← schurMap_comp_apply, localSplitPsi_comp_elemCDMap]

private lemma kill_stab_cycle (P : LocalSplitPair F₀ v) (m : ℤ)
    (c : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D ×
      TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D →₀ ℤ)
    (hc : Group.barD₂ (TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D) c = 0)
    (hsupp_fix : ∀ p ∈ c.support,
      P.elemDToGL p.1 • canonLat F₀ v m 0 = canonLat F₀ v m 0 ∧
      P.elemDToGL p.2 • canonLat F₀ v m 0 = canonLat F₀ v m 0) :
    localSplitPsi P (Group.SchurMultiplier.mk ⟨c, LinearMap.mem_ker.mpr hc⟩) = 0 := by
  classical
  let G := TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D
  let S_elem : Finset G := c.support.image Prod.fst ∪ c.support.image Prod.snd
  choose n_of u_of hu_of using fun g : G ↦ TauCeti.StableGeneralLinearGroup.exists_of g.1
  let N : ℕ := max 4 (S_elem.sup n_of)
  have hN : 4 ≤ N := le_max_left 4 _
  let H_N : Subgroup G :=
    { carrier := {g |
        (∃ u : GL (Fin N) P.D, g.1 = TauCeti.StableGeneralLinearGroup.of P.D N u) ∧
        P.elemDToGL g • canonLat F₀ v m 0 = canonLat F₀ v m 0}
      one_mem' := ⟨⟨1, (map_one _).symm⟩, by rw [map_one, one_smul]⟩
      mul_mem' := fun {a b} ⟨⟨ua, hua⟩, ha⟩ ⟨⟨ub, hub⟩, hb⟩ ↦
        ⟨⟨ua * ub, by rw [Subgroup.coe_mul, hua, hub, map_mul]⟩, by
          rw [map_mul, mul_smul, hb, ha]⟩
      inv_mem' := fun {a} ⟨⟨ua, hua⟩, ha⟩ ↦
        ⟨⟨ua⁻¹, by rw [Subgroup.coe_inv, hua, map_inv]⟩, by
          rw [map_inv, inv_smul_eq_iff, ha]⟩ }
  have hsupp_HN : ∀ p ∈ c.support, p.1 ∈ H_N ∧ p.2 ∈ H_N := fun p hp ↦ by
    have h1_le : n_of p.1 ≤ N :=
      (Finset.le_sup (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))).trans
        (le_max_right 4 _)
    have h2_le : n_of p.2 ≤ N :=
      (Finset.le_sup (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))).trans
        (le_max_right 4 _)
    exact ⟨⟨⟨TauCeti.stabilizeGL P.D h1_le (u_of p.1), by
        rw [TauCeti.StableGeneralLinearGroup.of_stabilizeGL, hu_of p.1]⟩, (hsupp_fix p hp).1⟩,
      ⟨⟨TauCeti.stabilizeGL P.D h2_le (u_of p.2), by
        rw [TauCeti.StableGeneralLinearGroup.of_stabilizeGL, hu_of p.2]⟩, (hsupp_fix p hp).2⟩⟩
  choose fwd hfwd using fun g : H_N ↦ exists_steinitzForward P m hN g.1 g.2.1 g.2.2
  let φ : H_N →* TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C :=
    { toFun := fwd
      map_one' := elemCDMap_avoidElem_injective P N <| by
        simp only [MonoidHom.comp_apply, map_one]
        rw [← hfwd 1, Subgroup.coe_one, mul_one, mul_inv_cancel]
      map_mul' := fun a b ↦ elemCDMap_avoidElem_injective P N <| by
        simp only [MonoidHom.comp_apply, map_mul]
        rw [← hfwd (a * b), ← hfwd a, ← hfwd b, Subgroup.coe_mul]; group }
  let zH_N' : H_N × H_N →₀ ℤ :=
    c.support.attach.sum fun ⟨p, hp⟩ ↦
      Finsupp.single (⟨p.1, (hsupp_HN p hp).1⟩, ⟨p.2, (hsupp_HN p hp).2⟩) (c p)
  have hz_push : Finsupp.lmapDomain ℤ ℤ (fun q : H_N × H_N ↦ (q.1.1, q.2.1)) zH_N' = c := by
    simp only [zH_N', map_sum, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [Finset.sum_attach c.support (fun p ↦ Finsupp.single p (c p))]
    exact Finsupp.sum_single c
  have hzH_N'_ker : Group.barD₂ H_N zH_N' = 0 := by
    have hinj : Function.Injective (Finsupp.lmapDomain ℤ ℤ (Subtype.val : H_N → G)) :=
      Finsupp.mapDomain_injective Subtype.val_injective
    apply hinj
    rw [map_zero]
    have hcomm : (Finsupp.lmapDomain ℤ ℤ (Subtype.val : H_N → G)).comp (Group.barD₂ H_N) =
        (Group.barD₂ G).comp (Finsupp.lmapDomain ℤ ℤ fun q : H_N × H_N ↦ (q.1.1, q.2.1)) :=
      Finsupp.lhom_ext fun ⟨a, b⟩ n ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, Group.barD₂_single, map_add, map_sub, Subgroup.coe_mul]
    have hev := DFunLike.congr_fun hcomm zH_N'
    change Finsupp.lmapDomain ℤ ℤ Subtype.val (Group.barD₂ H_N zH_N') =
      Group.barD₂ G (Finsupp.lmapDomain ℤ ℤ _ zH_N') at hev
    rw [hev, hz_push, hc]
  have hschur_eq : Group.SchurMultiplier.mk ⟨c, LinearMap.mem_ker.mpr hc⟩ =
      schurMap H_N.subtype
        (Group.SchurMultiplier.mk ⟨zH_N', LinearMap.mem_ker.mpr hzH_N'_ker⟩) := by
    rw [schurMap_mk]; congr 1; exact Subtype.ext hz_push.symm
  rw [hschur_eq]
  exact localSplitPsi_kill_of_conj P H_N.subtype (steinitzConj P m N hN)
    ((avoidElem P.C N).comp φ) hfwd _

private lemma shapiro_q2_decompose {G X E Q : Type} [Group G] [MulAction G X]
    [Group E] [AddCommGroup Q] {p : E →* G} (hp : p.IsCentralExtension) (sE : G → E)
    (hsE : ∀ g, p (sE g) = g) (rep : X → X) (sec : X → G) (hsec : ∀ x, sec x • rep x = x)
    (hrep : ∀ (g : G) (x : X), rep (g • x) = rep x) (z : (G × G) × X →₀ ℤ) (hz : vD2 z = 0)
    (ψ : Group.SchurMultiplier G →+ Q)
    (hψ_eq : ∀ z₁ z₂ : ↥(LinearMap.ker (Group.barD₂ G)),
      @MonoidHom.IsCentralExtension.sectionChainMap G _ E _ p hp sE hsE z₁.1 =
        @MonoidHom.IsCentralExtension.sectionChainMap G _ E _ p hp sE hsE z₂.1 →
      ψ (Group.SchurMultiplier.mk z₁) = ψ (Group.SchurMultiplier.mk z₂))
    (hkill : ∀ (q₀ : (G × G) × X) (c : G × G →₀ ℤ) (hc : Group.barD₂ G c = 0),
      (∀ pair ∈ c.support, pair.1 • rep q₀.2 = rep q₀.2 ∧ pair.2 • rep q₀.2 = rep q₀.2) →
      ψ (Group.SchurMultiplier.mk ⟨c, LinearMap.mem_ker.mpr hc⟩) = 0) :
    ψ (Group.SchurMultiplier.mk ⟨hAug z, by
      rw [LinearMap.mem_ker, barD2_hAug, hz, map_zero]⟩) = 0 := by
  classical
  let hS : G → X → G := fun g x ↦ (sec (g⁻¹ • x))⁻¹ * g⁻¹ * sec x
  have hhS_fix : ∀ (g : G) (x : X), (hS g x)⁻¹ • rep x = rep x := fun g x ↦ by
    have hinv : (hS g x)⁻¹ = (sec x)⁻¹ * g * sec (g⁻¹ • x) := by dsimp only [hS]; group
    rw [hinv, mul_smul, mul_smul,
      show sec (g⁻¹ • x) • rep x = g⁻¹ • x by rw [← hrep g⁻¹ x, hsec],
      smul_inv_smul, inv_smul_eq_iff, hsec x]
  have htr := shapiro_q2_transgression hp sE hsE rep sec hrep z hz
  let zH : (G × G) × X →₀ ℤ :=
    Finsupp.lsum ℤ (fun q : (G × G) × X ↦
      Finsupp.lsingle (R := ℤ) (((hS q.1.1 q.2)⁻¹, (hS q.1.2 (q.1.1⁻¹ • q.2))⁻¹), rep q.2)) z
  let z_r : X → (G × G →₀ ℤ) := fun r ↦
    Finsupp.lsum ℤ (fun q : (G × G) × X ↦
      if rep q.2 = r then
        Finsupp.lsingle (R := ℤ) ((hS q.1.1 q.2)⁻¹, (hS q.1.2 (q.1.1⁻¹ • q.2))⁻¹)
      else 0) z
  let Rset : Finset X := z.support.image fun q ↦ rep q.2
  have hz_sum : hAug zH = ∑ r ∈ Rset, z_r r := by
    have h1 : ∀ q ∈ z.support,
        Finsupp.single ((hS q.1.1 q.2)⁻¹, (hS q.1.2 (q.1.1⁻¹ • q.2))⁻¹) (z q) =
          ∑ r ∈ Rset, if rep q.2 = r then
            Finsupp.single ((hS q.1.1 q.2)⁻¹, (hS q.1.2 (q.1.1⁻¹ • q.2))⁻¹) (z q)
          else 0 := fun q hq ↦ by
      rw [Finset.sum_eq_single (rep q.2)]
      · simp
      · intro r _ hr; simp [hr.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_image.mpr ⟨q, hq, rfl⟩))
    calc hAug zH = ∑ q ∈ z.support,
            Finsupp.single ((hS q.1.1 q.2)⁻¹, (hS q.1.2 (q.1.1⁻¹ • q.2))⁻¹) (z q) := by
          dsimp only [zH]
          conv_lhs => rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [Finsupp.lsum_single, Finsupp.lsingle_apply, hAug_single]
      _ = ∑ q ∈ z.support, ∑ r ∈ Rset,
            if rep q.2 = r then
              Finsupp.single ((hS q.1.1 q.2)⁻¹, (hS q.1.2 (q.1.1⁻¹ • q.2))⁻¹) (z q)
            else 0 := Finset.sum_congr rfl h1
      _ = ∑ r ∈ Rset, ∑ q ∈ z.support,
            if rep q.2 = r then
              Finsupp.single ((hS q.1.1 q.2)⁻¹, (hS q.1.2 (q.1.1⁻¹ • q.2))⁻¹) (z q)
            else 0 := Finset.sum_comm
      _ = ∑ r ∈ Rset, z_r r := Finset.sum_congr rfl fun r _ ↦ by
          dsimp only [z_r]
          conv_rhs => rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [Finsupp.lsum_single]
          split_ifs <;> simp
  have hpsi_eq : ψ (Group.SchurMultiplier.mk ⟨hAug z, by
        rw [LinearMap.mem_ker, barD2_hAug, hz, map_zero]⟩) =
      ψ (Group.SchurMultiplier.mk ⟨hAug zH, LinearMap.mem_ker.mpr (by
        rw [hz_sum, map_sum]; exact Finset.sum_eq_zero fun r _ ↦ htr.1 r)⟩) :=
    hψ_eq _ _ htr.2
  rw [hpsi_eq]
  have hmk_sum : Group.SchurMultiplier.mk ⟨hAug zH, LinearMap.mem_ker.mpr (by
        rw [hz_sum, map_sum]; exact Finset.sum_eq_zero fun r _ ↦ htr.1 r)⟩ =
      ∑ r ∈ Rset,
        Group.SchurMultiplier.mk ⟨z_r r, LinearMap.mem_ker.mpr (htr.1 r)⟩ := by
    rw [← map_sum Group.SchurMultiplier.mk]; congr 1; apply Subtype.ext
    rw [Submodule.coe_sum]; exact hz_sum
  rw [hmk_sum, map_sum]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  obtain ⟨q₀, _, hr_eq⟩ := Finset.mem_image.mp hr
  refine hkill q₀ (z_r r) (htr.1 r) fun pair hpair ↦ ?_
  have hex_q : ∃ q ∈ z.support, rep q.2 = r ∧
      pair = ((hS q.1.1 q.2)⁻¹, (hS q.1.2 (q.1.1⁻¹ • q.2))⁻¹) := by
    by_contra hnone; push Not at hnone
    have h0 : (z_r r) pair = 0 := by
      change Finsupp.lapply (R := ℤ) pair (z_r r) = 0
      dsimp only [z_r]
      rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      simp only [Finsupp.lsum_single, Finsupp.lapply_apply]
      split_ifs with hq2
      · rw [Finsupp.lsingle_apply, Finsupp.single_eq_of_ne (hnone q hq hq2)]
      · simp
    exact Finsupp.mem_support_iff.mp hpair h0
  obtain ⟨q, _, hrep_eq, rfl⟩ := hex_q
  rw [hr_eq]
  exact ⟨by rw [← hrep_eq]; exact hhS_fix _ _,
    by rw [← hrep_eq, ← hrep q.1.1⁻¹ q.2]; exact hhS_fix _ _⟩

private lemma building_h2_psi_zero (P : LocalSplitPair F₀ v) :
    let G := TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D
    let K := buildingComplex F₀ v P.elemDToGL
    ∀ z : (G × G) × K.X 0 →₀ ℤ, (hz : vD2 z = 0) →
      localSplitPsi P
        (Group.SchurMultiplier.mk ⟨hAug z, by
          rw [LinearMap.mem_ker, barD2_hAug, hz, map_zero]⟩) = 0 := by
  classical
  intro G K z hz
  let rep : K.X 0 → K.X 0 := fun x ↦
    canonSimplex F₀ v ⟨fun _ ↦ latVal F₀ v (x.1 0), fun _ _ _ ↦ le_rfl⟩
  have hrep_inv : ∀ (g : G) (x : K.X 0), rep (g • x) = rep x := fun g x ↦ by
    dsimp only [rep]; congr 1; apply OrderHom.ext; funext _
    exact latVal_smul_of_det_eq_one F₀ v (P.elemDToGL_det g) (x.1 0)
  have hex_sec : ∀ x : K.X 0, ∃ g : G, g • rep x = x := fun x ↦ by
    obtain ⟨g, hg⟩ := exists_elemD_smul_canonLat P (x.1 0)
    refine ⟨g⁻¹, Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ ?_))⟩
    fin_cases i
    change P.elemDToGL g⁻¹ • (rep x).1 0 = x.1 0
    have hrep0 : (rep x).1 0 = canonLat F₀ v (latVal F₀ v (x.1 0)) 0 := by
      simp [rep, canonSimplex_apply]; rfl
    rw [hrep0, map_inv, inv_smul_eq_iff, hg]
  choose sec hsec using hex_sec
  let hp := (isStemExtension_toStableElem P.D).toIsCentralExtension
  let sE := Function.surjInv hp.surjective
  have hsE : ∀ g, toStableElem P.D (sE g) = g := Function.surjInv_eq hp.surjective
  refine shapiro_q2_decompose hp sE hsE rep sec hsec hrep_inv z hz (localSplitPsi P)
    (fun z₁ z₂ heq ↦ by
      dsimp only [localSplitPsi, AddMonoidHom.comp_apply]
      congr 1; apply Additive.toMul.injective; apply Subtype.ext
      rw [stableElemSchurToK2_apply_mk sE hsE, stableElemSchurToK2_apply_mk sE hsE]
      exact congrArg (fun a : Additive ↥(toStableElem P.D).ker ↦
        ((Additive.toMul a : ↥(toStableElem P.D).ker) : PaperLib.Algebra.KTheory.SteinbergGroup
          P.D)) heq)
    (fun q₀ c hc hfix ↦ ?_)
  let m := latVal F₀ v (q₀.2.1 0)
  have hrep_m : (rep q₀.2).1 0 = canonLat F₀ v m 0 := by
    simp [rep, m, canonSimplex_apply]; rfl
  refine kill_stab_cycle P m c hc fun p hp ↦ ?_
  have h1 : P.elemDToGL p.1 • (rep q₀.2).1 0 = (rep q₀.2).1 0 :=
    congrArg (fun σ : K.X 0 ↦ σ.1 0) (hfix p hp).1
  have h2 : P.elemDToGL p.2 • (rep q₀.2).1 0 = (rep q₀.2).1 0 :=
    congrArg (fun σ : K.X 0 ↦ σ.1 0) (hfix p hp).2
  exact ⟨hrep_m ▸ h1, hrep_m ▸ h2⟩

/-- **Building Staircase Admissibility**: for every `LocalSplitPair F₀ v`,
`(buildingComplex F₀ v P.elemDToGL, localSplitPsi P)` is staircase-admissible: vertex-stabilizer
`H₁` vanishes and every `X₀`-supported vertical `2`-cycle is killed by `localSplitPsi P`
(`\label{thm:gqk2-tss-admissible}`). -/
theorem isStaircaseAdmissible_building (P : LocalSplitPair F₀ v) :
    IsStaircaseAdmissible (buildingComplex F₀ v P.elemDToGL) (localSplitPsi P) :=
  ⟨building_h1_vanish P, building_h2_psi_zero P⟩

/-- Building staircase homomorphism `ker(vD₁ on X₁) →+ localSplitQuot P`
(`\label{thm:gqk2-tss-staircase}`). -/
@[expose]
def localSplitStaircase (P : LocalSplitPair F₀ v) :
    ↥(LinearMap.ker (vD1 (G := TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
      (X := (buildingComplex F₀ v P.elemDToGL).X 1))) →+ localSplitQuot P :=
  staircaseMap (isStaircaseAdmissible_building P)

lemma localSplitStaircase_vD2 (P : LocalSplitPair F₀ v)
    (w : (TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D ×
      TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D) ×
      (buildingComplex F₀ v P.elemDToGL).X 1 →₀ ℤ) :
    localSplitStaircase P ⟨vD2 w, LinearMap.mem_ker.mpr (vD1_vD2 w)⟩ = 0 :=
  staircaseMap_vD2 (isStaircaseAdmissible_building P) w

lemma localSplitStaircase_hFace (P : LocalSplitPair F₀ v)
    (w : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D ×
      (buildingComplex F₀ v P.elemDToGL).X 2 →₀ ℤ)
    (hw : vD1 w = 0) :
    localSplitStaircase P ⟨hFace (buildingComplex F₀ v P.elemDToGL) 1 w,
      LinearMap.mem_ker.mpr (by rw [vD1_hFace_eq, hw, map_zero])⟩ = 0 :=
  staircaseMap_hFace (isStaircaseAdmissible_building P) w hw

lemma localSplitStaircase_eq_zero_of_hFace_zero (P : LocalSplitPair F₀ v)
    (a : ↥(LinearMap.ker (vD1 (G := TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
      (X := (buildingComplex F₀ v P.elemDToGL).X 1))))
    (h0 : hFace (buildingComplex F₀ v P.elemDToGL) 0 a.1 = 0) :
    localSplitStaircase P a = 0 := by
  rw [localSplitStaircase, staircaseMap_apply_of_lift (isStaircaseAdmissible_building P) a 0
    (by rw [map_zero, h0])]
  have hker0 : (⟨hAug (0 : (TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D ×
      TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D) ×
      (buildingComplex F₀ v P.elemDToGL).X 0 →₀ ℤ), by simp⟩ :
      ↥(LinearMap.ker (Group.barD₂ _))) = 0 := Subtype.ext (map_zero _)
  rw [hker0, map_zero, map_zero]

/-- **Surjectivity of `localSplitStaircase P`** (`\label{thm:gqk2-tss-staircase}`). -/
theorem localSplitStaircase_surjective (P : LocalSplitPair F₀ v) :
    Function.Surjective (localSplitStaircase P) :=
  staircaseMap_surjective (isStaircaseAdmissible_building P) (localSplitPsi_surjective P)
    ⟨canonSimplex F₀ v ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩⟩
    (building_acyclic F₀ v P.elemDToGL).1 (building_acyclic F₀ v P.elemDToGL).2
    (building_hquot2 P)

/-- **Functoriality of `localSplitStaircase`** under nested local split pairs `P₁ ≤ P₂`
(`\label{thm:gqk2-tss-staircase}`). -/
theorem localSplitStaircase_natural {P₁ P₂ : LocalSplitPair F₀ v}
    (hC : P₁.C ≤ P₂.C) (hD : P₁.D ≤ P₂.D)
    (a : ↥(LinearMap.ker (vD1 (G := TauCeti.StableGeneralLinearGroup.elementarySubgroup P₁.D)
      (X := (buildingComplex F₀ v P₁.elemDToGL).X 1)))) :
    let φX : (buildingComplex F₀ v P₁.elemDToGL).X 1 → (buildingComplex F₀ v P₂.elemDToGL).X 1 :=
      fun x ↦ x
    let mapA : (TauCeti.StableGeneralLinearGroup.elementarySubgroup P₁.D ×
          (buildingComplex F₀ v P₁.elemDToGL).X 1 →₀ ℤ) →ₗ[ℤ]
        (TauCeti.StableGeneralLinearGroup.elementarySubgroup P₂.D ×
          (buildingComplex F₀ v P₂.elemDToGL).X 1 →₀ ℤ) :=
      Finsupp.lmapDomain ℤ ℤ fun gx ↦ (elemDIncl hD gx.1, φX gx.2)
    localSplitQuotMap hC hD (localSplitStaircase P₁ a) =
      localSplitStaircase P₂ ⟨mapA a.1, by
        rw [LinearMap.mem_ker]
        have hc : (vD1 (G := _) (X := (buildingComplex F₀ v P₂.elemDToGL).X 1)).comp mapA =
            (Finsupp.lmapDomain ℤ ℤ φX).comp
              (vD1 (G := _) (X := (buildingComplex F₀ v P₁.elemDToGL).X 1)) :=
          Finsupp.lhom_ext fun ⟨g, x⟩ n ↦ by
            simp only [LinearMap.coe_comp, Function.comp_apply, mapA, Finsupp.lmapDomain_apply,
              Finsupp.mapDomain_single, vD1_single, map_sub]
            congr 1; congr 1; apply Subtype.ext; apply OrderHom.ext; funext i
            change P₂.elemDToGL (elemDIncl hD g)⁻¹ • x.1 i = P₁.elemDToGL g⁻¹ • x.1 i
            rw [map_inv, map_inv, elemDToGL_elemDIncl]
        have hev := DFunLike.congr_fun hc a.1
        change vD1 (mapA a.1) = Finsupp.lmapDomain ℤ ℤ φX (vD1 a.1) at hev
        rw [hev, LinearMap.mem_ker.mp a.2, map_zero]⟩ := by
  intro φX mapA
  have hnat := staircaseMap_natural (isStaircaseAdmissible_building P₁)
    (isStaircaseAdmissible_building P₂) (elemDIncl hD) (fun _ x ↦ x)
    (fun p g x ↦ by
      apply Subtype.ext; apply OrderHom.ext; funext i
      change P₁.elemDToGL g • x.1 i = P₂.elemDToGL (elemDIncl hD g) • x.1 i
      rw [elemDToGL_elemDIncl])
    (fun _ _ _ ↦ rfl) (localSplitQuotMap hC hD)
    (fun z ↦ by
      dsimp only [localSplitPsi, AddMonoidHom.comp_apply, localSplitQuotMap]
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk, AddMonoidHom.comp_apply,
        stableElemSchurToK2_natural (Subring.inclusion hD), schurMap_mk]; rfl) a
  exact hnat

/-- Ground witness for `avoidIdx_injective` and `localSplitStaircase_surjective` over `ℚ`
(`\label{prop:gqk2-tss-ground}`). -/
theorem ground_tame_steinitz_staircase (v : HeightOneSpectrum (𝓞 ℚ))
    (P : LocalSplitPair ℚ v) :
    Function.Injective (avoidIdx 4) ∧ Function.Surjective (localSplitStaircase P) :=
  ⟨avoidIdx_injective 4, localSplitStaircase_surjective P⟩

end StaircaseAdmissibility

end PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameSteinitzStaircase
