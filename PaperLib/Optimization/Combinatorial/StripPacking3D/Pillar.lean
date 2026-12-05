/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Optimization.Combinatorial.StripPacking3D.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jansen–Prädel Asymptotic Approximation for 3D Strip Packing

This module builds on `PaperLib.Optimization.Combinatorial.StripPacking3D.Basic` to establish:

1. **Unconditional base cases and sharpness obstructions** (under standard Lean axioms):
   - `PaperLib.Optimization.StripPacking3D.stackAlgo_boundedCard_approx`: unconditional
     polynomial-time bounded-cardinality approximation base case via `stackAlgo` (and exact
     optimality with additive constant `0` when `|L| ≤ 1`).
   - `PaperLib.Optimization.StripPacking3D.not_admitsCuboidPacking_of_gt_one`: necessity of
     `w_i ≤ 1` and `d_i ≤ 1` for strip packing feasibility.
   - `PaperLib.Optimization.StripPacking3D.gapInstance_sharpness`: concrete two-cuboid instance
     `[(3/5, 3/5, 1), (3/5, 3/5, 1)]` with total volume `18/25 < 1` and `OPT_3DSP = 2`.
   - `PaperLib.Optimization.StripPacking3D.equalHeight_twoDim_dichotomy`: exact equal-height
     two-dimensional reduction dichotomy (`OPT_3DSP = M` iff 2D rectangle packing exists, else
     `2 * M ≤ OPT_3DSP`).
2. **Published approximation pillar**:
   - `PaperLib.Optimization.StripPacking3D.jansenPradel_stripPacking3D`: the Jansen–Prädel (2014)
     asymptotic `(3/2 + ε)`-approximation `megatheorem` for three-dimensional strip packing.
3. **Corollaries**:
   - `PaperLib.Optimization.StripPacking3D.jansenPradel_unitHeight`: unit-height specialization
     (`hmax = 1`).
   - `PaperLib.Optimization.StripPacking3D.jansenPradel_fintype_transfer`: transfer to arbitrary
     finite index types along an enumeration `Fin n ≃ ι`.
   - `PaperLib.Optimization.StripPacking3D.jansenPradel_general_base`: general rectangular base
     `[0, W] × [0, D]` scaling corollary with `C_ε` independent of `W` and `D`.

## References

* K. Jansen and L. Prädel, *A New Asymptotic Approximation Algorithm for 3-Dimensional Strip
  Packing*, in *SOFSEM 2014: Theory and Practice of Computer Science*, Lecture Notes in Computer
  Science, Vol. 8327, Springer, 2014, pp. 327–338, Main Theorem (Theorem 1),
  `doi:10.1007/978-3-319-04298-5_29`.
-/

public section

namespace PaperLib.Optimization.StripPacking3D

/-! ### 1. Unconditional Base Cases and Sharpness Obstructions -/

/-- Bounded-cardinality polynomial-time approximation base case using `stackAlgo`: for any
`N : ℕ` and `ε > 0`, `stackAlgo` runs in deterministic polynomial time and produces, on any valid
strip instance `L` bounded by `hmax > 0` with `L.length ≤ N`, a valid packing of height at most
`(3/2 + ε) * OPT_3DSP(L) + ε + N * hmax` (and with additive coefficient `0` when `L.length ≤ 1`). -/
theorem stackAlgo_boundedCard_approx (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Turing.MultiTapeTM.ComputableInPolyTime stackAlgo encodeStripInstance encodeStripPacking ∧
    ∀ {hmax : ℝ} {L : List (ℚ × ℚ × ℚ)},
      0 < hmax → IsStripInstance L hmax → L.length ≤ N →
        IsStripPacking L (stackAlgo L) ∧
        realizedStripHeight L (stackAlgo L) ≤
          (3 / 2 + ε) * optStripPackingHeightList L + ε + (N : ℝ) * hmax ∧
        (L.length ≤ 1 →
          realizedStripHeight L (stackAlgo L) = optStripPackingHeightList L ∧
          realizedStripHeight L (stackAlgo L) ≤
            (3 / 2 + ε) * optStripPackingHeightList L + ε) := by
  refine ⟨stackAlgo_computableInPolyTime, fun {hmax L} hhmax hvalid hlenN => ?_⟩
  obtain ⟨hpack, hreal, hsum, hle1⟩ := stackAlgo_valid hvalid
  have hopt_nonneg : 0 ≤ optStripPackingHeightList L := (stripInstance_props hvalid).2.1
  have hterm_nonneg : 0 ≤ (3 / 2 + ε) * optStripPackingHeightList L + ε := by
    have : 0 ≤ 3 / 2 + ε := by linarith
    positivity
  have hlen_le : (L.length : ℝ) * hmax ≤ (N : ℝ) * hmax :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlenN) hhmax.le
  refine ⟨hpack, ?_, fun hlen1 => ?_⟩
  · linarith
  · have heq := hle1 hlen1
    refine ⟨heq, ?_⟩
    have hcoeff : 0 ≤ 1 / 2 + ε := by linarith
    nlinarith

/-- Necessity of `w_i, d_i ≤ 1`: if an active cuboid in `L` has width or depth strictly greater
than `1`, then `L` admits no axis-parallel cuboid packing in `[0, 1] × [0, 1] × [0, H]`. -/
theorem not_admitsCuboidPacking_of_gt_one {L : List (ℚ × ℚ × ℚ)} {k : Fin L.length}
    (hact : k ∈ activeSet (instW L) (instD L) (instH L))
    (hgt : 1 < instW L k ∨ 1 < instD L k) (H : ℝ) :
    ¬ AdmitsCuboidPacking (instW L) (instD L) (instH L) 1 1 H := by
  rintro ⟨x, y, z, hp⟩
  have hb := (single_cuboid_bounds_of_isCuboidPacking hp).2.2.2 k hact
  rcases hgt with hw | hd <;> linarith [hb.1, hb.2.1]

/-- Canonical volume-vs.-optimum gap witness `[(3/5, 3/5, 1), (3/5, 3/5, 1)]`. -/
@[expose] def gapInstance : List (ℚ × ℚ × ℚ) :=
  [(3 / 5, 3 / 5, 1), (3 / 5, 3 / 5, 1)]

/-- Volume-vs.-optimum gap sharpness: `gapInstance` is a valid strip instance bounded by `1` with
total cuboid volume `18 / 25 < 1`, yet `OPT_3DSP(gapInstance) = 2`. -/
theorem gapInstance_sharpness :
    IsStripInstance gapInstance 1 ∧
    (∑ k : Fin gapInstance.length,
      instW gapInstance k * instD gapInstance k * instH gapInstance k) = 18 / 25 ∧
    (18 / 25 : ℝ) < 1 ∧
    optStripPackingHeightList gapInstance = 2 := by
  have hvalid : IsStripInstance gapInstance 1 := by
    refine ⟨zero_lt_one, fun c hc => ?_⟩
    simp only [gapInstance, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num
  have hvol : (∑ k : Fin gapInstance.length,
      instW gapInstance k * instD gapInstance k * instH gapInstance k) = 18 / 25 := by
    have hlen : gapInstance.length = 2 := rfl
    rw [Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv
      (fun k : Fin gapInstance.length =>
        instW gapInstance k * instD gapInstance k * instH gapInstance k)
      (fun k : Fin 2 =>
        instW gapInstance (Fin.cast hlen.symm k) *
        instD gapInstance (Fin.cast hlen.symm k) *
        instH gapInstance (Fin.cast hlen.symm k))
      fun _ => rfl, Fin.sum_univ_two]
    simp only [instW_apply, instD_apply, instH_apply, Fin.getElem_fin, gapInstance]
    norm_num
  have hpack_ub : AdmitsCuboidPacking (instW gapInstance) (instD gapInstance)
      (instH gapInstance) 1 1 2 := by
    refine ⟨fun _ => 0, fun _ => 0, fun k => if k.val = 0 then 0 else 1,
      zero_le_one, zero_le_one, by norm_num, fun i _ => ?_, fun i _ j _ hij => ?_⟩
    · fin_cases i <;> simp [gapInstance] <;> norm_num
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [gapInstance])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [gapInstance])))))
      · exact absurd rfl hij
  have hopt_le : optStripPackingHeightList gapInstance ≤ 2 :=
    optStripPackingHeight_le_of_admits hpack_ub
  have hWD : ∀ i ∈ activeSet (instW gapInstance) (instD gapInstance) (instH gapInstance),
      instW gapInstance i ≤ 1 ∧ instD gapInstance i ≤ 1 := by
    intro i _
    fin_cases i <;> simp [gapInstance] <;> norm_num
  obtain ⟨x, y, z, hp⟩ :=
    admitsCuboidPacking_optStripPackingHeight (instW gapInstance) (instD gapInstance)
      (instH gapInstance) hWD
  let i0 : Fin gapInstance.length := ⟨0, by decide⟩
  let i1 : Fin gapInstance.length := ⟨1, by decide⟩
  have hw0 : instW gapInstance i0 = 3 / 5 := by simp [gapInstance, i0]
  have hw1 : instW gapInstance i1 = 3 / 5 := by simp [gapInstance, i1]
  have hd0 : instD gapInstance i0 = 3 / 5 := by simp [gapInstance, i0]
  have hd1 : instD gapInstance i1 = 3 / 5 := by simp [gapInstance, i1]
  have hh0 : instH gapInstance i0 = 1 := by simp [gapInstance, i0]
  have hh1 : instH gapInstance i1 = 1 := by simp [gapInstance, i1]
  have hi0 : i0 ∈ activeSet (instW gapInstance) (instD gapInstance) (instH gapInstance) :=
    ⟨by rw [hw0]; norm_num, by rw [hd0]; norm_num, by rw [hh0]; norm_num⟩
  have hi1 : i1 ∈ activeSet (instW gapInstance) (instD gapInstance) (instH gapInstance) :=
    ⟨by rw [hw1]; norm_num, by rw [hd1]; norm_num, by rw [hh1]; norm_num⟩
  have hb0 := hp.2.2.2.1 i0 hi0
  have hb1 := hp.2.2.2.1 i1 hi1
  have hsep := hp.2.2.2.2 i0 hi0 i1 hi1 (by decide)
  have hge2 : 2 ≤ optStripPackingHeightList gapInstance := by
    rw [optStripPackingHeightList_eq]
    rcases hsep with h | h | h | h | h | h <;> linarith
  exact ⟨hvalid, hvol, by norm_num, le_antisymm hopt_le hge2⟩

/-- Two-dimensional axis-parallel rectangle packing in `[0, W] × [0, D]`. -/
@[expose] def IsRectPacking2D {ι : Type*} (w d : ι → ℝ) (W D : ℝ) (x y : ι → ℝ) : Prop :=
  0 ≤ W ∧ 0 ≤ D ∧
  (∀ i, 0 ≤ x i ∧ x i + w i ≤ W ∧ 0 ≤ y i ∧ y i + d i ≤ D) ∧
  (∀ i j, i ≠ j → x i + w i ≤ x j ∨ x j + w j ≤ x i ∨ y i + d i ≤ y j ∨ y j + d j ≤ y i)

/-- Existence of a two-dimensional axis-parallel rectangle packing of `(w, d)` in
`[0, W] × [0, D]`. -/
@[expose] def AdmitsRectPacking2D {ι : Type*} (w d : ι → ℝ) (W D : ℝ) : Prop :=
  ∃ x y : ι → ℝ, IsRectPacking2D w d W D x y

/-- Equal-height two-dimensional reduction dichotomy: for a nonempty finite collection of cuboids
with `0 < w_i, d_i ≤ 1` and uniform height `h_i = M > 0`, `OPT_3DSP = M` if `(w, d)` admits a
two-dimensional packing in `[0, 1] × [0, 1]`, and `OPT_3DSP ≥ 2M` otherwise. -/
theorem equalHeight_twoDim_dichotomy {ι : Type*} [Finite ι] [Nonempty ι]
    {w d h : ι → ℝ} {M : ℝ} (hM : 0 < M)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hd : ∀ i, 0 < d i ∧ d i ≤ 1) (hh : ∀ i, h i = M) :
    (AdmitsRectPacking2D w d 1 1 → optStripPackingHeight w d h = M) ∧
    (¬ AdmitsRectPacking2D w d 1 1 → 2 * M ≤ optStripPackingHeight w d h) := by
  classical
  cases nonempty_fintype ι
  have hact : ∀ i : ι, i ∈ activeSet w d h := fun i =>
    ⟨(hw i).1, (hd i).1, by rw [hh i]; exact hM⟩
  have hWD : ∀ i ∈ activeSet w d h, w i ≤ 1 ∧ d i ≤ 1 := fun i _ => ⟨(hw i).2, (hd i).2⟩
  constructor
  · rintro ⟨x, y, _, _, hbox, hsep⟩
    have hpack : IsCuboidPacking w d h 1 1 M x y (fun _ => 0) := by
      refine ⟨zero_le_one, zero_le_one, hM.le, fun i _ => ?_, fun i _ j _ hij => ?_⟩
      · obtain ⟨hx0, hx1, hy0, hy1⟩ := hbox i
        exact ⟨hx0, hx1, hy0, hy1, le_rfl, by rw [hh i, zero_add]⟩
      · rcases hsep i j hij with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    have hle : optStripPackingHeight w d h ≤ M :=
      optStripPackingHeight_le_of_admits ⟨x, y, fun _ => 0, hpack⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hge : M ≤ optStripPackingHeight w d h := by
      rw [← hh i₀]
      exact (optStripPackingHeight_bounds w d h hWD).2.1 i₀ (hact i₀)
    exact le_antisymm hle hge
  · intro hnot
    by_contra hlt
    push Not at hlt
    obtain ⟨x, y, z, hp⟩ := admitsCuboidPacking_optStripPackingHeight w d h hWD
    have hrect : AdmitsRectPacking2D w d 1 1 := by
      refine ⟨x, y, zero_le_one, zero_le_one, fun i => ?_, fun i j hij => ?_⟩
      · obtain ⟨hx0, hx1, hy0, hy1, _, _⟩ := hp.2.2.2.1 i (hact i)
        exact ⟨hx0, hx1, hy0, hy1⟩
      · have hzi := hp.2.2.2.1 i (hact i)
        have hzj := hp.2.2.2.1 j (hact j)
        rcases hp.2.2.2.2 i (hact i) j (hact j) hij with h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exfalso; rw [hh i] at h; linarith [hzi.2.2.2.2.1, hzj.2.2.2.2.2, hh j]
        · exfalso; rw [hh j] at h; linarith [hzj.2.2.2.2.1, hzi.2.2.2.2.2, hh i]
    exact hnot hrect

/-! ### 2. The Jansen–Prädel (2014) Asymptotic Approximation Pillar -/

/-- **Jansen–Prädel 3D Strip Packing Asymptotic Approximation Theorem**
(K. Jansen and L. Prädel, *A New Asymptotic Approximation Algorithm for 3-Dimensional Strip
Packing*, in *SOFSEM 2014: Theory and Practice of Computer Science*, Lecture Notes in Computer
Science, Vol. 8327, Springer, 2014, pp. 327–338, Main Theorem / Theorem 1,
`doi:10.1007/978-3-319-04298-5_29`): for every `ε > 0`, there exist a constant `C_ε ≥ 0`
depending only on `ε` and a deterministic algorithm `A_ε : List (ℚ × ℚ × ℚ) → List (ℚ × ℚ × ℚ)`
computable in deterministic polynomial time relative to `(encodeStripInstance, encodeStripPacking)`
such that for every `hmax > 0` and every valid strip instance `L` bounded by `hmax`, `A_ε(L)` is
a valid strip packing output for `L` of realized height
`H_pack(L, A_ε(L)) ≤ (3/2 + ε) * OPT_3DSP(L) + ε + C_ε * hmax`. -/
megatheorem jansenPradel_stripPacking3D (ε : ℝ) (hε : 0 < ε) :
    ∃ (Cε : ℝ) (alg : List (ℚ × ℚ × ℚ) → List (ℚ × ℚ × ℚ)),
      0 ≤ Cε ∧
      Turing.MultiTapeTM.ComputableInPolyTime alg encodeStripInstance encodeStripPacking ∧
      ∀ (hmax : ℝ) (L : List (ℚ × ℚ × ℚ)),
        0 < hmax → IsStripInstance L hmax →
        IsStripPacking L (alg L) ∧
        realizedStripHeight L (alg L) ≤
          (3 / 2 + ε) * optStripPackingHeightList L + ε + Cε * hmax

/-! ### 3. Normalization, Arbitrary Finite Index Transfer, and Rectangular-Base Scaling -/

/-- Unit-height specialization (`hmax = 1`) of the Jansen–Prädel 3D strip packing theorem. -/
@[megatheorem_corollary]
theorem jansenPradel_unitHeight (ε : ℝ) (hε : 0 < ε) :
    ∃ (Cε : ℝ) (alg : List (ℚ × ℚ × ℚ) → List (ℚ × ℚ × ℚ)),
      0 ≤ Cε ∧
      Turing.MultiTapeTM.ComputableInPolyTime alg encodeStripInstance encodeStripPacking ∧
      ∀ (L : List (ℚ × ℚ × ℚ)),
        IsStripInstance L 1 →
        IsStripPacking L (alg L) ∧
        realizedStripHeight L (alg L) ≤
          (3 / 2 + ε) * optStripPackingHeightList L + (ε + Cε) := by
  obtain ⟨Cε, alg, hCε, hpoly, hmain⟩ := jansenPradel_stripPacking3D ε hε
  refine ⟨Cε, alg, hCε, hpoly, fun L hvalid => ?_⟩
  obtain ⟨hpack, hbd⟩ := hmain 1 L zero_lt_one hvalid
  refine ⟨hpack, ?_⟩
  linarith

/-- Build a rational strip instance list from dimension families `(w, d, h)` on `ι` via an
enumeration `e : Fin n ≃ ι`. -/
@[expose] def stripListOfEquiv {ι : Type*} {n : ℕ} (e : Fin n ≃ ι)
    (w d h : ι → ℚ) : List (ℚ × ℚ × ℚ) :=
  (List.finRange n).map fun k => (w (e k), d (e k), h (e k))

/-- Length of `stripListOfEquiv`. -/
@[simp] theorem stripListOfEquiv_length {ι : Type*} {n : ℕ} (e : Fin n ≃ ι) (w d h : ι → ℚ) :
    (stripListOfEquiv e w d h).length = n := by
  simp [stripListOfEquiv]

/-- Arbitrary finite index type transfer: pulling back the output of an algorithm `alg` satisfying
the Jansen–Prädel approximation guarantee along `e : Fin n ≃ ι` yields a valid cuboid packing of
`(w, d, h)` on `ι` with the same height bound relative to `OPT_3DSP(w, d, h)`. -/
theorem jansenPradel_fintype_transfer {ε Cε : ℝ} {alg : List (ℚ × ℚ × ℚ) → List (ℚ × ℚ × ℚ)}
    (halg : ∀ (hmax : ℝ) (L : List (ℚ × ℚ × ℚ)),
      0 < hmax → IsStripInstance L hmax →
      IsStripPacking L (alg L) ∧
      realizedStripHeight L (alg L) ≤
        (3 / 2 + ε) * optStripPackingHeightList L + ε + Cε * hmax)
    {ι : Type*} {n : ℕ} (e : Fin n ≃ ι) (w d h : ι → ℚ) {hmax : ℝ} (hhmax : 0 < hmax)
    (hbounds : ∀ i : ι,
      0 < (w i : ℝ) ∧ (w i : ℝ) ≤ 1 ∧
      0 < (d i : ℝ) ∧ (d i : ℝ) ≤ 1 ∧
      0 < (h i : ℝ) ∧ (h i : ℝ) ≤ hmax) :
    let L := stripListOfEquiv e w d h
    let P := alg L
    let H := realizedStripHeight L P
    IsCuboidPacking (fun i => (w i : ℝ)) (fun i => (d i : ℝ)) (fun i => (h i : ℝ)) 1 1 H
      (fun i => ((P.getD (e.symm i).val (0, 0, 0)).1 : ℝ))
      (fun i => ((P.getD (e.symm i).val (0, 0, 0)).2.1 : ℝ))
      (fun i => ((P.getD (e.symm i).val (0, 0, 0)).2.2 : ℝ)) ∧
    H ≤ (3 / 2 + ε) * optStripPackingHeight (fun i => (w i : ℝ))
      (fun i => (d i : ℝ)) (fun i => (h i : ℝ)) + ε + Cε * hmax := by
  dsimp only
  set L := stripListOfEquiv e w d h
  set P := alg L
  set H := realizedStripHeight L P
  have hLlen : L.length = n := stripListOfEquiv_length e w d h
  have hvalid : IsStripInstance L hmax := by
    refine ⟨hhmax, fun c hc => ?_⟩
    simp only [L, stripListOfEquiv, List.mem_map, List.mem_finRange, true_and] at hc
    obtain ⟨k, rfl⟩ := hc
    exact hbounds (e k)
  obtain ⟨⟨_, hPpack⟩, hbd⟩ := halg hmax L hhmax hvalid
  let finEq : ι ≃ Fin L.length := e.symm.trans (Fin.castOrderIso hLlen.symm).toEquiv
  have hw_comp : (fun i => (w i : ℝ)) = instW L ∘ finEq := by
    ext i
    simp only [Function.comp_apply, instW_apply, Fin.getElem_fin, L, stripListOfEquiv,
      List.getElem_map, List.getElem_finRange]
    congr 2
    exact (e.apply_symm_apply i).symm.trans (congrArg e (Fin.ext rfl))
  have hd_comp : (fun i => (d i : ℝ)) = instD L ∘ finEq := by
    ext i
    simp only [Function.comp_apply, instD_apply, Fin.getElem_fin, L, stripListOfEquiv,
      List.getElem_map, List.getElem_finRange]
    congr 2
    exact (e.apply_symm_apply i).symm.trans (congrArg e (Fin.ext rfl))
  have hh_comp : (fun i => (h i : ℝ)) = instH L ∘ finEq := by
    ext i
    simp only [Function.comp_apply, instH_apply, Fin.getElem_fin, L, stripListOfEquiv,
      List.getElem_map, List.getElem_finRange]
    congr 2
    exact (e.apply_symm_apply i).symm.trans (congrArg e (Fin.ext rfl))
  have hx_comp : (fun i => ((P.getD (e.symm i).val (0, 0, 0)).1 : ℝ)) = packX P ∘ finEq := by
    ext i
    simp [finEq]
  have hy_comp : (fun i => ((P.getD (e.symm i).val (0, 0, 0)).2.1 : ℝ)) = packY P ∘ finEq := by
    ext i
    simp [finEq]
  have hz_comp : (fun i => ((P.getD (e.symm i).val (0, 0, 0)).2.2 : ℝ)) = packZ P ∘ finEq := by
    ext i
    simp [finEq]
  refine ⟨?_, ?_⟩
  · rw [hw_comp, hd_comp, hh_comp, hx_comp, hy_comp, hz_comp]
    exact hPpack.comp_injective finEq.injective
  · have hopt : optStripPackingHeight (fun i => (w i : ℝ)) (fun i => (d i : ℝ))
        (fun i => (h i : ℝ)) = optStripPackingHeightList L := by
      rw [hw_comp, hd_comp, hh_comp, optStripPackingHeight_equiv _ _ _ finEq,
        ← optStripPackingHeightList_eq]
    rwa [hopt]

/-- Normalize a rational cuboid `(w, d, h)` to unit base `[0, 1] × [0, 1]` by dividing width
and depth by `W` and `D`. -/
@[expose] def normalizeCuboid (W D : ℚ) (c : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (c.1 / W, c.2.1 / D, c.2.2)

/-- Rescale a normalized placement `(x, y, z)` back to base `[0, W] × [0, D]`. -/
@[expose] def rescalePlacement (W D : ℚ) (p : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (W * p.1, D * p.2.1, p.2.2)

/-- First projection of `normalizeCuboid`. -/
@[simp] theorem normalizeCuboid_fst (W D : ℚ) (c : ℚ × ℚ × ℚ) :
    (normalizeCuboid W D c).1 = c.1 / W := rfl

/-- Depth projection of `normalizeCuboid`. -/
@[simp] theorem normalizeCuboid_depth (W D : ℚ) (c : ℚ × ℚ × ℚ) :
    (normalizeCuboid W D c).2.1 = c.2.1 / D := rfl

/-- Height projection of `normalizeCuboid`. -/
@[simp] theorem normalizeCuboid_height (W D : ℚ) (c : ℚ × ℚ × ℚ) :
    (normalizeCuboid W D c).2.2 = c.2.2 := rfl

/-- First projection of `rescalePlacement`. -/
@[simp] theorem rescalePlacement_fst (W D : ℚ) (p : ℚ × ℚ × ℚ) :
    (rescalePlacement W D p).1 = W * p.1 := rfl

/-- `y`-coordinate projection of `rescalePlacement`. -/
@[simp] theorem rescalePlacement_y (W D : ℚ) (p : ℚ × ℚ × ℚ) :
    (rescalePlacement W D p).2.1 = D * p.2.1 := rfl

/-- `z`-coordinate projection of `rescalePlacement`. -/
@[simp] theorem rescalePlacement_z (W D : ℚ) (p : ℚ × ℚ × ℚ) :
    (rescalePlacement W D p).2.2 = p.2.2 := rfl

section BaseScalingPolyTime

open Turing.MultiTapeTM ComputableInPolyTime

private lemma normalizeInst_computable (W D : ℚ) :
    ComputableInPolyTime (fun L : List (ℚ × ℚ × ℚ) => L.map (normalizeCuboid W D))
      encodeStripInstance encodeStripInstance := by
  refine mapWithInput id' ?_
  have hc : ComputableInPolyTime
      (fun p : List (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) => p.2)
      (encPair encodeStripInstance encodeCuboid) encodeCuboid :=
    snd encodeStripInstance encodeCuboid
  have hw : ComputableInPolyTime
      (fun p : List (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) => p.2.1)
      (encPair encodeStripInstance encodeCuboid) encRat :=
    (fst encRat (encPair encRat encRat)).comp hc
  have hd : ComputableInPolyTime
      (fun p : List (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) => p.2.2.1)
      (encPair encodeStripInstance encodeCuboid) encRat :=
    (fst encRat encRat).comp ((snd encRat (encPair encRat encRat)).comp hc)
  have hh : ComputableInPolyTime
      (fun p : List (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) => p.2.2.2)
      (encPair encodeStripInstance encodeCuboid) encRat :=
    (snd encRat encRat).comp ((snd encRat (encPair encRat encRat)).comp hc)
  exact (rat_div' hw (const W)).prod ((rat_div' hd (const D)).prod hh)

private lemma rescalePack_computable (W D : ℚ) :
    ComputableInPolyTime (fun P : List (ℚ × ℚ × ℚ) => P.map (rescalePlacement W D))
      encodeStripPacking encodeStripPacking := by
  refine mapWithInput id' ?_
  have hp : ComputableInPolyTime
      (fun q : List (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) => q.2)
      (encPair encodeStripPacking encodePlacement3D) encodePlacement3D :=
    snd encodeStripPacking encodePlacement3D
  have hx : ComputableInPolyTime
      (fun q : List (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) => q.2.1)
      (encPair encodeStripPacking encodePlacement3D) encRat :=
    (fst encRat (encPair encRat encRat)).comp hp
  have hy : ComputableInPolyTime
      (fun q : List (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) => q.2.2.1)
      (encPair encodeStripPacking encodePlacement3D) encRat :=
    (fst encRat encRat).comp ((snd encRat (encPair encRat encRat)).comp hp)
  have hz : ComputableInPolyTime
      (fun q : List (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) => q.2.2.2)
      (encPair encodeStripPacking encodePlacement3D) encRat :=
    (snd encRat encRat).comp ((snd encRat (encPair encRat encRat)).comp hp)
  exact (rat_mul' (const W) hx).prod ((rat_mul' (const D) hy).prod hz)

end BaseScalingPolyTime

/-- General rectangular base dimensions `[0, W] × [0, D]`: for any `ε > 0`, there exists a
constant `C_ε ≥ 0` independent of `W` and `D` such that for all fixed rational base dimensions
`W, D > 0`, there is a deterministic polynomial-time algorithm `A_{ε, W, D}` packing any
rational cuboid list with `w_k ∈ (0, W]`, `d_k ∈ (0, D]`, `h_k ∈ (0, hmax]` into
`[0, W] × [0, D] × [0, H]` with `H ≤ (3/2 + ε) * OPT_3DSP^{W,D}(L) + ε + C_ε * hmax`. -/
@[megatheorem_corollary]
theorem jansenPradel_general_base (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 ≤ Cε ∧
      ∀ (W D : ℚ), 0 < W → 0 < D →
        ∃ algWD : List (ℚ × ℚ × ℚ) → List (ℚ × ℚ × ℚ),
          Turing.MultiTapeTM.ComputableInPolyTime algWD encodeStripInstance encodeStripPacking ∧
          ∀ (hmax : ℝ) (L : List (ℚ × ℚ × ℚ)),
            0 < hmax →
            (∀ c ∈ L,
              0 < (c.1 : ℝ) ∧ (c.1 : ℝ) ≤ (W : ℝ) ∧
              0 < (c.2.1 : ℝ) ∧ (c.2.1 : ℝ) ≤ (D : ℝ) ∧
              0 < (c.2.2 : ℝ) ∧ (c.2.2 : ℝ) ≤ hmax) →
            let P := algWD L
            P.length = L.length ∧
            IsCuboidPacking (instW L) (instD L) (instH L) (W : ℝ) (D : ℝ)
              (realizedStripHeight L P) (packX P) (packY P) (packZ P) ∧
            realizedStripHeight L P ≤
              (3 / 2 + ε) * optStripPackingHeightBase (instW L) (instD L) (instH L)
                (W : ℝ) (D : ℝ) + ε + Cε * hmax := by
  obtain ⟨Cε, alg, hCε, hpoly, hmain⟩ := jansenPradel_stripPacking3D ε hε
  refine ⟨Cε, hCε, fun W D hW hD => ?_⟩
  let algWD : List (ℚ × ℚ × ℚ) → List (ℚ × ℚ × ℚ) :=
    fun L => (alg (L.map (normalizeCuboid W D))).map (rescalePlacement W D)
  refine ⟨algWD, ?_, fun hmax L hhmax hL => ?_⟩
  · exact (rescalePack_computable W D).comp (hpoly.comp (normalizeInst_computable W D))
  · dsimp only
    set L' := L.map (normalizeCuboid W D)
    set P' := alg L'
    set P := algWD L
    have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hvalid' : IsStripInstance L' hmax := by
      refine ⟨hhmax, fun c hc => ?_⟩
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hw0, hwW, hd0, hdD, hh0, hhh⟩ := hL c₀ hc₀
      simp only [normalizeCuboid, Rat.cast_div]
      exact ⟨div_pos hw0 hW_pos, (div_le_one hW_pos).mpr hwW,
        div_pos hd0 hD_pos, (div_le_one hD_pos).mpr hdD, hh0, hhh⟩
    obtain ⟨⟨hP'len, hP'pack⟩, hbd'⟩ := hmain hmax L' hhmax hvalid'
    have hL'len : L'.length = L.length := List.length_map _
    have hPlen : P.length = L.length := by
      simp only [P, algWD, List.length_map]
      rw [← hL'len]
      exact hP'len
    have hreal_eq : realizedStripHeight L P = realizedStripHeight L' P' := by
      refine le_antisymm ?_ ?_
      · rw [realizedStripHeight_le_iff _ _ (realizedStripHeight_nonneg L' P')]
        intro k hkL hkP h1 h2 h3
        have hkL' : k < L'.length := by rw [hL'len]; exact hkL
        have hkP' : k < P'.length := by rw [hP'len, hL'len]; exact hkL
        have hle := (realizedStripHeight_le_iff L' P'
          (realizedStripHeight_nonneg L' P')).mp le_rfl k hkL' hkP'
          (by simpa [L'] using div_pos h1 hW)
          (by simpa [L'] using div_pos h2 hD)
          (by simpa [L'] using h3)
        simpa [P, algWD, L'] using hle
      · rw [realizedStripHeight_le_iff _ _ (realizedStripHeight_nonneg L P)]
        intro k hkL' hkP' h1 h2 h3
        have hkL : k < L.length := by rw [← hL'len]; exact hkL'
        have hkP : k < P.length := by rw [hPlen]; exact hkL
        have h1' : 0 < L[k].1 := by
          have := mul_pos h1 hW
          simpa [L', div_mul_cancel₀ _ hW.ne'] using this
        have h2' : 0 < L[k].2.1 := by
          have := mul_pos h2 hD
          simpa [L', div_mul_cancel₀ _ hD.ne'] using this
        have h3' : 0 < L[k].2.2 := by simpa [L'] using h3
        have hle := (realizedStripHeight_le_iff L P
          (realizedStripHeight_nonneg L P)).mp le_rfl k hkL hkP h1' h2' h3'
        simpa [P, algWD, L'] using hle
    let eFin : Fin L.length ≃ Fin L'.length := (Fin.castOrderIso hL'len.symm).toEquiv
    have heFin (k : Fin L.length) : (eFin k).val = k.val := rfl
    have hP'_transport : IsCuboidPacking (instW L' ∘ eFin) (instD L' ∘ eFin) (instH L' ∘ eFin)
        1 1 (realizedStripHeight L' P') (packX P' ∘ eFin) (packY P' ∘ eFin) (packZ P' ∘ eFin) :=
      hP'pack.comp_injective eFin.injective
    have hscaled : IsCuboidPacking
        (fun k => (W : ℝ) * (instW L' (eFin k)))
        (fun k => (D : ℝ) * (instD L' (eFin k)))
        (fun k => 1 * (instH L' (eFin k)))
        ((W : ℝ) * 1) ((D : ℝ) * 1) (1 * realizedStripHeight L' P')
        (fun k => (W : ℝ) * (packX P' (eFin k)))
        (fun k => (D : ℝ) * (packY P' (eFin k)))
        (fun k => 1 * (packZ P' (eFin k))) :=
      (isCuboidPacking_scale_iff hW_pos hD_pos zero_lt_one
        (packX P' ∘ eFin) (packY P' ∘ eFin) (packZ P' ∘ eFin)).1 hP'_transport
    have hpackWD : IsCuboidPacking (instW L) (instD L) (instH L) (W : ℝ) (D : ℝ)
        (realizedStripHeight L P) (packX P) (packY P) (packZ P) := by
      have hw_eq : (fun k => (W : ℝ) * instW L' (eFin k)) = instW L := by
        ext k
        simp only [instW_apply, Fin.getElem_fin, L', List.getElem_map, heFin,
          normalizeCuboid_fst, Rat.cast_div]
        exact mul_div_cancel₀ _ hW_pos.ne'
      have hd_eq : (fun k => (D : ℝ) * instD L' (eFin k)) = instD L := by
        ext k
        simp only [instD_apply, Fin.getElem_fin, L', List.getElem_map, heFin,
          normalizeCuboid_depth, Rat.cast_div]
        exact mul_div_cancel₀ _ hD_pos.ne'
      have hh_eq : (fun k => (1 : ℝ) * instH L' (eFin k)) = instH L := by
        ext k
        simp [L', heFin]
      have hx_eq : (fun k => (W : ℝ) * packX P' (eFin k)) = packX P := by
        ext k
        have hk : k.val < P'.length := by rw [hP'len, hL'len]; exact k.isLt
        simp only [P, algWD, packX_apply, List.getD_eq_getElem?_getD, List.getElem?_map, heFin]
        rw [show alg (L.map (normalizeCuboid W D)) = P' from rfl, List.getElem?_eq_getElem hk]
        simp
      have hy_eq : (fun k => (D : ℝ) * packY P' (eFin k)) = packY P := by
        ext k
        have hk : k.val < P'.length := by rw [hP'len, hL'len]; exact k.isLt
        simp only [P, algWD, packY_apply, List.getD_eq_getElem?_getD, List.getElem?_map, heFin]
        rw [show alg (L.map (normalizeCuboid W D)) = P' from rfl, List.getElem?_eq_getElem hk]
        simp
      have hz_eq : (fun k => (1 : ℝ) * packZ P' (eFin k)) = packZ P := by
        ext k
        have hk : k.val < P'.length := by rw [hP'len, hL'len]; exact k.isLt
        simp only [P, algWD, packZ_apply, List.getD_eq_getElem?_getD, List.getElem?_map, heFin]
        rw [show alg (L.map (normalizeCuboid W D)) = P' from rfl, List.getElem?_eq_getElem hk]
        simp
      rw [hw_eq, hd_eq, hh_eq, mul_one, mul_one, one_mul, ← hreal_eq, hx_eq, hy_eq,
        hz_eq] at hscaled
      exact hscaled
    have hopt_eq : optStripPackingHeightList L' =
        optStripPackingHeightBase (instW L) (instD L) (instH L) (W : ℝ) (D : ℝ) := by
      have hw_inv : (fun i => (W : ℝ)⁻¹ * instW L i) = instW L' ∘ eFin := by
        ext i; simp [L', heFin, div_eq_inv_mul]
      have hd_inv : (fun i => (D : ℝ)⁻¹ * instD L i) = instD L' ∘ eFin := by
        ext i; simp [L', heFin, div_eq_inv_mul]
      have hh_inv : instH L = instH L' ∘ eFin := by
        ext i; simp [L', heFin]
      rw [optStripPackingHeightList_eq, optStripPackingHeight_eq,
        ← optStripPackingHeightBase_equiv (instW L') (instD L') (instH L') 1 1 eFin,
        ← hw_inv, ← hd_inv, ← hh_inv]
      nth_rw 1 [← inv_mul_cancel₀ hW_pos.ne']
      nth_rw 1 [← inv_mul_cancel₀ hD_pos.ne']
      exact optStripPackingHeightBase_scale_base (instW L) (instD L) (instH L)
        (inv_pos.mpr hW_pos) (inv_pos.mpr hD_pos)
    refine ⟨hPlen, hpackWD, ?_⟩
    rw [hreal_eq, ← hopt_eq]
    exact hbd'

end PaperLib.Optimization.StripPacking3D
