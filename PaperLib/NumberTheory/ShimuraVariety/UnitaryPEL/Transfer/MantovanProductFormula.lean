/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EtaleCohomologyTrace
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.TraceEigenvalueBridge

import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Group

/-!
# Newton Stratification and Mantovan Product Trace Formulas for Unitary PEL Varieties

This module develops the canonical textbook Newton-polygon stratification, stratified
Grothendieck–Lefschetz fixed-point decompositions, graded $J_b$-invariant Mantovan product trace
formulas, and geometric Mantovan quotient correspondences for good-reduction unitary PEL Shimura
varieties, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Newton polygons, unitary signature-`(1, a - 1)` strata, and stratified correspondences
   (`NewtonStratification`)**: `NewtonPolygon`, Cartier duality `dualNewtonPolygon`, `IsOrdinary`,
   `IsBasic`, specialization partial order `NewtonLe`, explicit linear chain
   `unitaryNewtonPolygon a h` (`h : Fin a`), and `StratifiedCorrespondence` with exact stratum-wise
   fixed-point and Grothendieck–Lefschetz stalk-trace decompositions.
2. **Mantovan graded $J_b$-invariant tensor product and trace formulas (`MantovanProductTraces`)**:
   `mantovanBidegreeSpace`, `mantovanGradedSpace`, `mantovanProductAction`,
   `card_conjClass_mul_centralizer`, the exact Mantovan product alternating trace formulas over
   $J_b$ and `ConjClasses J_b`, Hecke-isotypic factorization
   `isotypic_mantovanProduct_trace_eq_avg_jb`, and the global Newton-strata trace formula
   `mantovan_global_newton_strata_trace_formula` with contributing-stratum extraction.
3. **Geometric Mantovan product and free $J_b$-quotient correspondences
   (`ProductCorrespondences`)**: `prodCorr`, `EquivariantCorr`, `twistedFixedPoints`,
   `diagOrbitSetoid`, `mantovanQuotientCorr`, and the exact geometric Mantovan fixed-point formula
   `|Fix_r((E₁ × E₂)/J_b)| = |J_b|⁻¹ · ∑_{j ∈ J_b} |Fix_{r,j}(E₁)| · |Fix_{r,j}(E₂)|`.

## References

* E. Mantovan, *On certain unitary group Shimura varieties*, Astérisque **291** (2004), 201–331,
  MR2074715.
* E. Mantovan, *On the cohomology of certain PEL-type Shimura varieties*, Duke Math. J. **129**
  (2005), no. 3, 573–610, DOI 10.1215/S0012-7094-05-12935-0.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals
  of Mathematics Studies **151**, Princeton University Press (2001),
  DOI 10.1515/9781400837205.
* M. Rapoport and Th. Zink, *Period Spaces for $p$-divisible Groups*, Annals of Mathematics Studies
  **141**, Princeton University Press (1996), DOI 10.1515/9781400882601.
* S. W. Shin, *Counting points on Igusa varieties*, Duke Math. J. **146** (2009), no. 3, 509–568,
  DOI 10.1215/00127094-2009-004.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
-/

public section

noncomputable section

namespace PaperLib.Transfer.MantovanProductFormula

open PaperLib PaperLib.EtaleCohomologyTrace PaperLib.Transfer.TraceEigenvalueBridge
open scoped TensorProduct

/-! ## Section 1: Newton polygons, unitary signature-`(1, a - 1)` strata, and stratification -/

section NewtonStratification

open Finset

/-- A finite rational **Newton polygon** of height `n` for a $p$-divisible group: a non-decreasing
sequence of slopes `λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{n-1}` in `[0, 1] ∩ ℚ`. -/
@[ext]
structure NewtonPolygon (n : ℕ) where
  /-- Ordered slope spectrum `λ₀ ≤ ⋯ ≤ λ_{n-1}` in `ℚ`. -/
  slopes : Fin n → ℚ
  /-- Monotonicity of the slope sequence. -/
  mono : Monotone slopes
  /-- Non-negativity of all slopes. -/
  nonneg : ∀ i : Fin n, 0 ≤ slopes i
  /-- Unit upper bound on all slopes. -/
  le_one : ∀ i : Fin n, slopes i ≤ 1

variable {n : ℕ}

/-- Total Newton dimension (right endpoint) `∑_{i < n} λ_i` of a Newton polygon. -/
def newtonDim (P : NewtonPolygon n) : ℚ := ∑ i : Fin n, P.slopes i

/-- `k`-th vertex height `∑_{i < k} λ_i` of a Newton polygon `P`. -/
def newtonPartialSum (P : NewtonPolygon n) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), P.slopes i

/-- Cartier dual Newton polygon with slopes `i ↦ 1 - P.slopes i.rev`. -/
def dualNewtonPolygon (P : NewtonPolygon n) : NewtonPolygon n where
  slopes i := 1 - P.slopes i.rev
  mono _ _ hij := by dsimp only; linarith [P.mono (Fin.rev_le_rev.mpr hij)]
  nonneg i := by linarith [P.le_one i.rev]
  le_one i := by linarith [P.nonneg i.rev]

/-- The dual Newton polygon has dimension `n - P.newtonDim`. -/
theorem newtonDim_dualNewtonPolygon (P : NewtonPolygon n) :
    newtonDim (dualNewtonPolygon P) = (n : ℚ) - newtonDim P := by
  simp only [newtonDim, dualNewtonPolygon, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact congrArg _ (Equiv.sum_comp Fin.revPerm P.slopes)

/-- Cartier duality on Newton polygons is involutive. -/
theorem dualNewtonPolygon_involutive (P : NewtonPolygon n) :
    dualNewtonPolygon (dualNewtonPolygon P) = P := by ext i; simp [dualNewtonPolygon]

/-- A Newton polygon is **ordinary** if every slope lies in `{0, 1}`. -/
@[expose]
def IsOrdinary (P : NewtonPolygon n) : Prop := ∀ i : Fin n, P.slopes i = 0 ∨ P.slopes i = 1

/-- A Newton polygon is **basic (isoclinic)** if all slopes are equal. -/
@[expose]
def IsBasic (P : NewtonPolygon n) : Prop := ∀ i j : Fin n, P.slopes i = P.slopes j

/-- **Grothendieck–Mazur Newton specialization partial order**: `P ⪯ Q` (`P` lies on or above `Q`
with the same endpoint, i.e. the Newton stratum `S^P` lies in the closure of `S^Q`). -/
@[expose]
def NewtonLe (P Q : NewtonPolygon n) : Prop :=
  newtonDim P = newtonDim Q ∧ ∀ k : ℕ, k ≤ n → newtonPartialSum Q k ≤ newtonPartialSum P k

/-- Reflexivity of `NewtonLe`. -/
theorem newtonLe_refl (P : NewtonPolygon n) : NewtonLe P P := ⟨rfl, fun _ _ ↦ le_rfl⟩

/-- Transitivity of `NewtonLe`. -/
theorem newtonLe_trans {P Q R : NewtonPolygon n} (hPQ : NewtonLe P Q) (hQR : NewtonLe Q R) :
    NewtonLe P R :=
  ⟨hPQ.1.trans hQR.1, fun k hk ↦ (hQR.2 k hk).trans (hPQ.2 k hk)⟩

private lemma newtonPartialSum_succ (P : NewtonPolygon n) (i : Fin n) :
    newtonPartialSum P (i.1 + 1) = newtonPartialSum P i.1 + P.slopes i := by
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1 + 1) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [newtonPartialSum, hfilt, Finset.sum_insert (by simp), add_comm, newtonPartialSum]

/-- Antisymmetry of `NewtonLe`: mutually dominating Newton polygons are equal. -/
theorem newtonLe_antisymm {P Q : NewtonPolygon n} (hPQ : NewtonLe P Q) (hQP : NewtonLe Q P) :
    P = Q := by
  have hps : ∀ k ≤ n, newtonPartialSum P k = newtonPartialSum Q k := fun k hk ↦
    le_antisymm (hQP.2 k hk) (hPQ.2 k hk)
  ext i
  have h1 := hps (i.1 + 1) i.2
  rw [newtonPartialSum_succ P i, newtonPartialSum_succ Q i, hps i.1 (le_of_lt i.2)] at h1
  exact add_left_cancel h1

/-- Canonical Newton polygon of the `h`-th stratum (`h : Fin a`) of a good-reduction unitary PEL
Shimura variety of signature `(1, a - 1)` at a split prime: étale height `h` (slope `0`) and
connected height `a - h ≥ 1` (slope `(a - h)⁻¹`). -/
def unitaryNewtonPolygon (a : ℕ) (h : Fin a) : NewtonPolygon a where
  slopes i := if i.1 < h.1 then 0 else ((a - h.1 : ℕ) : ℚ)⁻¹
  mono i j hij := by
    dsimp only; by_cases hi : i.1 < h.1 <;> by_cases hj : j.1 < h.1 <;>
      simp only [hi, hj, ↓reduceIte]
    · exact le_rfl
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact absurd (lt_of_le_of_lt hij hj) hi
    · exact le_rfl
  nonneg _ := by split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (Nat.cast_nonneg _)]
  le_one _ := by
    split_ifs
    · exact zero_le_one
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.sub_pos_of_lt h.2)

private lemma newtonPartialSum_unitaryNewtonPolygon (a : ℕ) (h : Fin a) (k : ℕ) (hk : k ≤ a) :
    newtonPartialSum (unitaryNewtonPolygon a h) k =
      ((k - h.1 : ℕ) : ℚ) / ((a - h.1 : ℕ) : ℚ) := by
  rw [newtonPartialSum]
  have hsplit : Finset.univ.filter (fun i : Fin a ↦ i.1 < k) =
      (Finset.univ.filter fun i : Fin a ↦ i.1 < k ∧ i.1 < h.1) ∪
        (Finset.univ.filter fun i : Fin a ↦ i.1 < k ∧ h.1 ≤ i.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin a ↦ i.1 < k ∧ i.1 < h.1)
      (Finset.univ.filter fun i : Fin a ↦ i.1 < k ∧ h.1 ≤ i.1) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ not_lt.mpr h₂.2 h₁.2
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin a ↦ i.1 < k ∧ i.1 < h.1),
      (unitaryNewtonPolygon a h).slopes i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have hi' : i.1 < h.1 := (Finset.mem_filter.mp hi).2.2
    simp only [unitaryNewtonPolygon, hi', ↓reduceIte]
  have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin a ↦ i.1 < k ∧ h.1 ≤ i.1),
      (unitaryNewtonPolygon a h).slopes i =
      ((Finset.univ.filter fun i : Fin a ↦ i.1 < k ∧ h.1 ≤ i.1).card : ℚ) *
        ((a - h.1 : ℕ) : ℚ)⁻¹ := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ ((a - h.1 : ℕ) : ℚ)⁻¹) (fun i hi ↦ by
      have hi' : ¬ i.1 < h.1 := not_lt.mpr (Finset.mem_filter.mp hi).2.2
      simp only [unitaryNewtonPolygon, hi', ↓reduceIte]), Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun i : Fin a ↦ i.1 < k ∧ h.1 ≤ i.1).card = k - h.1 := by
    rw [← Nat.card_Ico h.1 k]
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2.2, (Finset.mem_filter.mp hi).2.1⟩)
      (fun _ _ _ _ h' ↦ Fin.ext h')
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).2,
          (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
  rw [hzero, zero_add, hconst, hcard, div_eq_mul_inv]

/-- Every signature-`(1, a - 1)` unitary PEL Newton stratum has exact dimension `1`. -/
theorem newtonDim_unitaryNewtonPolygon (a : ℕ) (h : Fin a) :
    newtonDim (unitaryNewtonPolygon a h) = 1 := by
  have heq : newtonDim (unitaryNewtonPolygon a h) = newtonPartialSum (unitaryNewtonPolygon a h) a :=
    Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
  rw [heq, newtonPartialSum_unitaryNewtonPolygon a h a le_rfl]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt h.2).ne')

/-- The `h`-th signature-`(1, a - 1)` Newton stratum is ordinary iff `h = a - 1`. -/
theorem isOrdinary_unitaryNewtonPolygon_iff (a : ℕ) (h : Fin a) :
    IsOrdinary (unitaryNewtonPolygon a h) ↔ h.1 + 1 = a := by
  constructor
  · intro hord
    have hlast := hord ⟨h.1, h.2⟩
    simp only [unitaryNewtonPolygon, lt_irrefl, ↓reduceIte] at hlast
    have hpos : (0 : ℚ) < ((a - h.1 : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt h.2
    rcases hlast with h0 | h1
    · exact absurd h0 (inv_ne_zero hpos.ne')
    · have : a - h.1 = 1 := by exact_mod_cast inv_eq_one.mp h1
      omega
  · intro hlast i; simp only [unitaryNewtonPolygon]; split_ifs
    · exact Or.inl rfl
    · right; rw [show a - h.1 = 1 by omega]; simp

/-- The `h`-th signature-`(1, a - 1)` Newton stratum is basic (slope `1 / a`) iff `h = 0`. -/
theorem isBasic_unitaryNewtonPolygon_iff (a : ℕ) (h : Fin a) :
    IsBasic (unitaryNewtonPolygon a h) ↔ h.1 = 0 := by
  constructor
  · intro hbas; by_contra hne
    have h0 : 0 < h.1 := Nat.pos_of_ne_zero hne
    have heq := hbas ⟨0, lt_trans h0 h.2⟩ ⟨h.1, h.2⟩
    simp only [unitaryNewtonPolygon, h0, ↓reduceIte, lt_irrefl] at heq
    have hpos : (0 : ℚ) < ((a - h.1 : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt h.2
    exact inv_ne_zero hpos.ne' heq.symm
  · intro h0 _ _; simp [unitaryNewtonPolygon, h0]

/-- **Total-order specialization theorem for signature-`(1, a - 1)` unitary PEL Newton strata**:
`unitaryNewtonPolygon a h₁ ⪯ unitaryNewtonPolygon a h₂ ↔ h₁ ≤ h₂`. -/
theorem newtonLe_unitaryNewtonPolygon_iff (a : ℕ) (h₁ h₂ : Fin a) :
    NewtonLe (unitaryNewtonPolygon a h₁) (unitaryNewtonPolygon a h₂) ↔ h₁.1 ≤ h₂.1 := by
  constructor
  · intro ⟨_, hle⟩; by_contra hgt
    have hlt : h₂.1 < h₁.1 := not_le.mp hgt
    have hstep := hle h₁.1 (le_of_lt h₁.2)
    rw [newtonPartialSum_unitaryNewtonPolygon a h₁ h₁.1 (le_of_lt h₁.2),
      newtonPartialSum_unitaryNewtonPolygon a h₂ h₁.1 (le_of_lt h₁.2)] at hstep
    simp only [Nat.sub_self, Nat.cast_zero, zero_div] at hstep
    exact not_lt.mpr hstep (div_pos (by exact_mod_cast Nat.sub_pos_of_lt hlt)
      (by exact_mod_cast Nat.sub_pos_of_lt h₂.2))
  · intro h12
    refine ⟨by rw [newtonDim_unitaryNewtonPolygon, newtonDim_unitaryNewtonPolygon], fun k hk ↦ ?_⟩
    rw [newtonPartialSum_unitaryNewtonPolygon a h₁ k hk,
      newtonPartialSum_unitaryNewtonPolygon a h₂ k hk]
    have hd1 : (0 : ℚ) < ((a - h₁.1 : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt h₁.2
    have hd2 : (0 : ℚ) < ((a - h₂.1 : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt h₂.2
    rw [div_le_div_iff₀ hd2 hd1]
    by_cases hk2 : k ≤ h₂.1
    · rw [Nat.sub_eq_zero_of_le hk2, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hd2.le
    · have hk2' : h₂.1 < k := not_le.mp hk2
      rw [Nat.cast_sub (le_trans h12 (le_of_lt hk2')), Nat.cast_sub (le_of_lt hk2'),
        Nat.cast_sub (le_of_lt h₁.2), Nat.cast_sub (le_of_lt h₂.2)]
      have : (k : ℚ) ≤ (a : ℚ) := by exact_mod_cast hk
      have : (h₁.1 : ℚ) ≤ (h₂.1 : ℚ) := by exact_mod_cast h12
      nlinarith

/-- A `FiniteEtaleCorrespondence X C` equipped with a Frobenius- and correspondence-invariant
stratification `stratum : X → B` (such as the Newton stratification on a good-reduction fiber). -/
@[ext]
structure StratifiedCorrespondence (B : Type*) (X : Type*) (C : Type*) extends
    FiniteEtaleCorrespondence X C where
  /-- Stratum assignment `X → B` (e.g. Newton polygon of the fiber $p$-divisible group). -/
  stratum : X → B
  /-- Geometric Frobenius preserves every stratum. -/
  stratum_frobX : ∀ x : X, stratum (frobX x) = stratum x
  /-- Prime-to-$p$ Hecke correspondences preserve every Newton stratum. -/
  stratum_src_eq_tgt : ∀ c : C, stratum (src c) = stratum (tgt c)

namespace StratifiedCorrespondence

variable {B X C : Type*}

private lemma stratum_frobX_symm (Γ : StratifiedCorrespondence B X C) (x : X) :
    Γ.stratum (Γ.frobX.symm x) = Γ.stratum x := by
  have h := Γ.stratum_frobX (Γ.frobX.symm x); rw [Equiv.apply_symm_apply] at h; exact h.symm

/-- Restricted finite étale correspondence on a single Newton stratum `b : B`. -/
def stratumCorr (Γ : StratifiedCorrespondence B X C) (b : B) :
    FiniteEtaleCorrespondence {x : X // Γ.stratum x = b} {c : C // Γ.stratum (Γ.src c) = b} where
  frobX :=
    { toFun := fun x ↦ ⟨Γ.frobX x.1, (Γ.stratum_frobX x.1).trans x.2⟩
      invFun := fun x ↦ ⟨Γ.frobX.symm x.1, (Γ.stratum_frobX_symm x.1).trans x.2⟩
      left_inv := fun x ↦ Subtype.ext (Γ.frobX.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (Γ.frobX.apply_symm_apply x.1) }
  frobC :=
    { toFun := fun c ↦ ⟨Γ.frobC c.1, by rw [Γ.src_frob, Γ.stratum_frobX, c.2]⟩
      invFun := fun c ↦ ⟨Γ.frobC.symm c.1, by
        have h := Γ.src_frob (Γ.frobC.symm c.1)
        rw [Equiv.apply_symm_apply] at h; rw [← Γ.stratum_frobX, ← h, c.2]⟩
      left_inv := fun c ↦ Subtype.ext (Γ.frobC.symm_apply_apply c.1)
      right_inv := fun c ↦ Subtype.ext (Γ.frobC.apply_symm_apply c.1) }
  src c := ⟨Γ.src c.1, c.2⟩
  tgt c := ⟨Γ.tgt c.1, (Γ.stratum_src_eq_tgt c.1).symm.trans c.2⟩
  src_frob c := Subtype.ext (Γ.src_frob c.1)
  tgt_frob c := Subtype.ext (Γ.tgt_frob c.1)

private lemma stratumCorr_frobX_pow (Γ : StratifiedCorrespondence B X C) (b : B) (r : ℕ)
    (x : {x : X // Γ.stratum x = b}) : ((Γ.stratumCorr b).frobX^[r] x).1 = Γ.frobX^[r] x.1 := by
  induction r generalizing x with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

/-- **Newton-strata fixed-point additivity**: the total twisted fixed-point cardinality of a
stratified correspondence splits as the exact sum over all Newton strata `b : B`. -/
theorem card_fixedPoints_stratified_eq_sum_strata [Fintype B] [Fintype C] [DecidableEq X]
    (Γ : StratifiedCorrespondence B X C) (r : ℕ) :
    (Γ.toFiniteEtaleCorrespondence.fixedPoints r).card =
      ∑ b : B, let _ : Fintype {c : C // Γ.stratum (Γ.src c) = b} := Fintype.ofFinite _
        ((Γ.stratumCorr b).fixedPoints r).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c : C ↦ Γ.stratum (Γ.src c))
    (s := Γ.toFiniteEtaleCorrespondence.fixedPoints r) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only; let _ : Fintype {c : C // Γ.stratum (Γ.src c) = b} := Fintype.ofFinite _
  refine Finset.card_bij (fun c hc ↦ ⟨c, (Finset.mem_filter.mp hc).2⟩)
    (fun c hc ↦ (Γ.stratumCorr b).mem_fixedPoints_iff r _ |>.mpr (Subtype.ext <| by
      rw [stratumCorr_frobX_pow]
      exact (Γ.toFiniteEtaleCorrespondence.mem_fixedPoints_iff r c).mp (Finset.mem_filter.mp hc).1))
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun c hc ↦ ⟨c.1, Finset.mem_filter.mpr
      ⟨(Γ.toFiniteEtaleCorrespondence.mem_fixedPoints_iff r c.1).mpr (by
        have h1 := congrArg Subtype.val (((Γ.stratumCorr b).mem_fixedPoints_iff r c).mp hc)
        rwa [stratumCorr_frobX_pow] at h1), c.2⟩, rfl⟩)

/-- **Newton-strata Grothendieck–Lefschetz stalk-trace decomposition**: for any cohomological
correspondence `u` on a stratified correspondence `Γ`, the global alternating trace decomposes
exactly as the sum over all strata `b : B` of the local alternating stalk traces on `Fix_r(Γ_b)`. -/
theorem alternatingTrace_stratified_eq_sum_strata_stalkTrace {K : Type*} [Field K] {topDeg : ℕ}
    [Fintype B] [Finite X] [Fintype C] [DecidableEq X] (Γ : StratifiedCorrespondence B X C)
    {V : Fin (topDeg + 1) → X → Type*} [∀ i x, AddCommGroup (V i x)] [∀ i x, Module K (V i x)]
    [∀ i x, FiniteDimensional K (V i x)]
    {frobStalk : ∀ (i : Fin (topDeg + 1)) (x : X), V i (Γ.frobX x) →ₗ[K] V i x}
    (u : CohomologicalCorrespondence Γ.toFiniteEtaleCorrespondence frobStalk) (r : ℕ) :
    (∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
        LinearMap.trace K (∀ x : X, V i x) (u.globalOp i * (globalFrob frobStalk i) ^ r)) =
      ∑ b : B, let _ : Fintype {c : C // Γ.stratum (Γ.src c) = b} := Fintype.ofFinite _
        ∑ c ∈ ((Γ.stratumCorr b).fixedPoints r).attach,
          u.localAlternatingStalkTrace r c.1.1 (by
            have h1 := congrArg Subtype.val (((Γ.stratumCorr b).mem_fixedPoints_iff r c.1).mp c.2)
            rwa [stratumCorr_frobX_pow] at h1) := by
  classical
  rw [u.alternatingTrace_eq_sum_fixedPoints_stalkTrace r, ← Finset.sum_fiberwise_of_maps_to
    (g := fun c : {c // c ∈ Γ.toFiniteEtaleCorrespondence.fixedPoints r} ↦ Γ.stratum (Γ.src c.1))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only; let _ : Fintype {c : C // Γ.stratum (Γ.src c) = b} := Fintype.ofFinite _
  refine Finset.sum_bij (fun c hc ↦ ⟨⟨c.1, (Finset.mem_filter.mp hc).2⟩,
      ((Γ.stratumCorr b).mem_fixedPoints_iff r _).mpr (Subtype.ext <| by
        rw [stratumCorr_frobX_pow]
        exact (Γ.toFiniteEtaleCorrespondence.mem_fixedPoints_iff r c.1).mp c.2)⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h))
    (fun c _ ↦ ⟨⟨c.1.1, (Γ.toFiniteEtaleCorrespondence.mem_fixedPoints_iff r c.1.1).mpr (by
        have h1 := congrArg Subtype.val (((Γ.stratumCorr b).mem_fixedPoints_iff r c.1).mp c.2)
        rwa [stratumCorr_frobX_pow] at h1)⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, c.1.2⟩,
      rfl⟩)
    (fun _ _ ↦ rfl)

end StratifiedCorrespondence

end NewtonStratification

/-! ## Section 2: Mantovan graded $J_b$-invariant tensor product and trace formulas -/

section MantovanProductTraces

open Finset LinearMap

universe u v₁ v₂ w

section BidegreeTrace

variable {J_b : Type*} [Group J_b] {M : Type v₁} {I : Type v₂}

private lemma tensorMap_comp_tensorMap {K : Type u} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup I] [Module K I] (f₁ f₂ : Module.End K M) (g₁ g₂ : Module.End K I) :
    (TensorProduct.map f₁ g₁).comp (TensorProduct.map f₂ g₂) =
      TensorProduct.map (f₁ * f₂) (g₁ * g₂) := by ext m i; rfl

section
variable (K : Type u) [Field K] [AddCommGroup M] [Module K M] [AddCommGroup I] [Module K I]

/-- Bidegree `(p, q)` subspace of `M ⊗[K] I` fixed by the diagonal `J_b`-action
`j ↦ ρM j ⊗ ρI j`. -/
@[expose]
def mantovanBidegreeSpace (ρM : J_b →* Module.End K M) (ρI : J_b →* Module.End K I) :
    Submodule K (M ⊗[K] I) where
  carrier := {v | ∀ j : J_b, TensorProduct.map (ρM j) (ρI j) v = v}
  zero_mem' _ := map_zero _
  add_mem' {_ _} hu hv j := by rw [map_add, hu j, hv j]
  smul_mem' _ {_} hv j := by rw [map_smul, hv j]

/-- Membership characterization for `mantovanBidegreeSpace`. -/
lemma mem_mantovanBidegreeSpace_iff (ρM : J_b →* Module.End K M) (ρI : J_b →* Module.End K I)
    (v : M ⊗[K] I) :
    v ∈ mantovanBidegreeSpace K ρM ρI ↔ ∀ j : J_b, TensorProduct.map (ρM j) (ρI j) v = v :=
  Iff.rfl

private def jbAvgProjector [Finite J_b] (ρM : J_b →* Module.End K M) (ρI : J_b →* Module.End K I) :
    Module.End K (M ⊗[K] I) :=
  let _ : Fintype J_b := Fintype.ofFinite J_b
  (Nat.card J_b : K)⁻¹ • ∑ j : J_b, TensorProduct.map (ρM j) (ρI j)

private lemma jbAvgProjector_mem [Finite J_b] (ρM : J_b →* Module.End K M)
    (ρI : J_b →* Module.End K I) (v : M ⊗[K] I) :
    jbAvgProjector K ρM ρI v ∈ mantovanBidegreeSpace K ρM ρI := by
  intro g; dsimp only [jbAvgProjector]; let _ : Fintype J_b := Fintype.ofFinite J_b
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]; congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun j ↦ ?_
  change (TensorProduct.map (ρM g) (ρI g)).comp (TensorProduct.map (ρM j) (ρI j)) v =
    TensorProduct.map (ρM (g * j)) (ρI (g * j)) v
  rw [tensorMap_comp_tensorMap, map_mul, map_mul]

private lemma jbAvgProjector_eq_self [CharZero K] [Finite J_b] (ρM : J_b →* Module.End K M)
    (ρI : J_b →* Module.End K I) {v : M ⊗[K] I} (hv : v ∈ mantovanBidegreeSpace K ρM ρI) :
    jbAvgProjector K ρM ρI v = v := by
  dsimp only [jbAvgProjector]; let _ : Fintype J_b := Fintype.ofFinite J_b
  have hterm : ∀ j : J_b, TensorProduct.map (ρM j) (ρI j) v = v := hv
  have hne : (Nat.card J_b : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, hterm, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, ← Nat.card_eq_fintype_card, inv_mul_cancel₀ hne,
    one_smul]

/-- **Single-bidegree Mantovan $J_b$-invariant trace formula**: in characteristic `0`, for any
finite group `J_b` acting linearly on finite-dimensional `M` and `I` and commuting endomorphisms
`fM`, `fI`,
`tr_K(fM ⊗ fI | (M ⊗_K I)^{J_b}) = |J_b|⁻¹ · ∑_{j ∈ J_b} tr_K(ρM j ∘ fM) · tr_K(ρI j ∘ fI)`. -/
theorem trace_mantovanBidegreeSpace_eq_avg_jb [CharZero K] [Finite J_b]
    [FiniteDimensional K M] [FiniteDimensional K I]
    (ρM : J_b →* Module.End K M) (ρI : J_b →* Module.End K I)
    (fM : Module.End K M) (fI : Module.End K I)
    (hfM : ∀ j : J_b, Commute (ρM j) fM) (hfI : ∀ j : J_b, Commute (ρI j) fI) :
    have hinv : ∀ v ∈ mantovanBidegreeSpace K ρM ρI,
        TensorProduct.map fM fI v ∈ mantovanBidegreeSpace K ρM ρI := fun v hv j ↦ by
      have hcomm : (TensorProduct.map (ρM j) (ρI j)).comp (TensorProduct.map fM fI) =
          (TensorProduct.map fM fI).comp (TensorProduct.map (ρM j) (ρI j)) := by
        rw [tensorMap_comp_tensorMap, tensorMap_comp_tensorMap, (hfM j).eq, (hfI j).eq]
      have h1 := LinearMap.congr_fun hcomm v; simp only [LinearMap.comp_apply] at h1; rw [h1, hv j]
    let _ : Fintype J_b := Fintype.ofFinite J_b
    LinearMap.trace K (mantovanBidegreeSpace K ρM ρI) ((TensorProduct.map fM fI).restrict hinv) =
      (Nat.card J_b : K)⁻¹ * ∑ j : J_b,
        LinearMap.trace K M (ρM j * fM) * LinearMap.trace K I (ρI j * fI) := by
  intro hinv _
  let incl := (mantovanBidegreeSpace K ρM ρI).subtype
  let proj := (jbAvgProjector K ρM ρI).codRestrict (mantovanBidegreeSpace K ρM ρI)
    (jbAvgProjector_mem K ρM ρI)
  have hpi : proj.comp incl = LinearMap.id :=
    LinearMap.ext fun ⟨_, hv⟩ ↦ Subtype.ext (jbAvgProjector_eq_self K ρM ρI hv)
  have hcomp : (TensorProduct.map fM fI).comp (jbAvgProjector K ρM ρI) =
      (incl.comp ((TensorProduct.map fM fI).restrict hinv)).comp proj := by ext m i; rfl
  have htr : LinearMap.trace K (mantovanBidegreeSpace K ρM ρI)
        ((TensorProduct.map fM fI).restrict hinv) =
      LinearMap.trace K (M ⊗[K] I) ((jbAvgProjector K ρM ρI).comp (TensorProduct.map fM fI)) := by
    rw [LinearMap.trace_comp_comm', hcomp, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, hpi,
      LinearMap.id_comp]
  rw [htr]
  have hexp : (jbAvgProjector K ρM ρI).comp (TensorProduct.map fM fI) =
      (Nat.card J_b : K)⁻¹ • ∑ j : J_b, TensorProduct.map (ρM j * fM) (ρI j * fI) := by
    apply TensorProduct.ext'; intro m i
    simp only [jbAvgProjector, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      TensorProduct.map_tmul, mul_apply_eq_comp]
  rw [hexp, map_smul, map_sum, smul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ LinearMap.trace_tensorProduct' _ _)

end

private def mantovanBidegreeEnd {K : Type u} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup I] [Module K I] (ρM : J_b →* Module.End K M) (ρI : J_b →* Module.End K I)
    (fM : Module.End K M) (fI : Module.End K I)
    (hfM : ∀ j : J_b, Commute (ρM j) fM) (hfI : ∀ j : J_b, Commute (ρI j) fI) :
    Module.End K (mantovanBidegreeSpace K ρM ρI) :=
  (TensorProduct.map fM fI).restrict fun v hv j ↦ by
    have hcomm : (TensorProduct.map (ρM j) (ρI j)).comp (TensorProduct.map fM fI) =
        (TensorProduct.map fM fI).comp (TensorProduct.map (ρM j) (ρI j)) := by
      rw [tensorMap_comp_tensorMap, tensorMap_comp_tensorMap, (hfM j).eq, (hfI j).eq]
    have h1 := LinearMap.congr_fun hcomm v; simp only [LinearMap.comp_apply] at h1; rw [h1, hv j]

private lemma mantovanBidegreeEnd_mul {K : Type u} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup I] [Module K I] (ρM : J_b →* Module.End K M) (ρI : J_b →* Module.End K I)
    (f₁ f₂ : Module.End K M) (g₁ g₂ : Module.End K I)
    (hf₁ : ∀ j, Commute (ρM j) f₁) (hf₂ : ∀ j, Commute (ρM j) f₂)
    (hg₁ : ∀ j, Commute (ρI j) g₁) (hg₂ : ∀ j, Commute (ρI j) g₂) :
    mantovanBidegreeEnd ρM ρI f₁ g₁ hf₁ hg₁ * mantovanBidegreeEnd ρM ρI f₂ g₂ hf₂ hg₂ =
      mantovanBidegreeEnd ρM ρI (f₁ * f₂) (g₁ * g₂)
        (fun j ↦ (hf₁ j).mul_right (hf₂ j)) (fun j ↦ (hg₁ j).mul_right (hg₂ j)) := by
  ext ⟨v, _⟩
  change (TensorProduct.map f₁ g₁).comp (TensorProduct.map f₂ g₂) v = _
  rw [tensorMap_comp_tensorMap]; rfl

end BidegreeTrace

/-- Index set of bidegree pairs `(p, q) ∈ Fin (d₁ + 1) × Fin (d₂ + 1)` with total degree
`p + q = k`. -/
@[ext]
structure BidegreeIdx (d₁ d₂ : ℕ) (k : Fin (d₁ + d₂ + 1)) where
  /-- First (Rapoport–Zink) cohomological degree `p ≤ d₁`. -/
  fstDeg : Fin (d₁ + 1)
  /-- Second (Igusa) cohomological degree `q ≤ d₂`. -/
  sndDeg : Fin (d₂ + 1)
  /-- Total-degree constraint `p + q = k`. -/
  sum_eq : fstDeg.1 + sndDeg.1 = k.1

instance (d₁ d₂ : ℕ) (k : Fin (d₁ + d₂ + 1)) : Finite (BidegreeIdx d₁ d₂ k) :=
  Finite.of_injective (fun pq : BidegreeIdx d₁ d₂ k ↦ (pq.fstDeg, pq.sndDeg))
    fun _ _ h ↦ BidegreeIdx.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Total degree-`k` **Mantovan product cohomology space**
`∏_{p + q = k} (M^p ⊗_K I^q)^{J_b}` (canonically isomorphic to `⨁_{p + q = k}`). -/
abbrev mantovanGradedSpace (K : Type u) [Field K] {J_b : Type*} [Group J_b]
    {d₁ d₂ : ℕ} {M : Fin (d₁ + 1) → Type v₁} {I : Fin (d₂ + 1) → Type v₂}
    [∀ p, AddCommGroup (M p)] [∀ p, Module K (M p)]
    [∀ q, AddCommGroup (I q)] [∀ q, Module K (I q)]
    (ρM : ∀ p, J_b →* Module.End K (M p)) (ρI : ∀ q, J_b →* Module.End K (I q))
    (k : Fin (d₁ + d₂ + 1)) : Type (max v₁ v₂) :=
  ∀ pq : BidegreeIdx d₁ d₂ k, mantovanBidegreeSpace K (ρM pq.fstDeg) (ρI pq.sndDeg)

section GradedProductTraces

variable {J_b : Type*} [Group J_b] {d₁ d₂ : ℕ}
variable {M : Fin (d₁ + 1) → Type v₁} {I : Fin (d₂ + 1) → Type v₂}

/-- Canonical `GradedHeckeFrobAction` on the Mantovan product complex
`mantovanGradedSpace K ρM ρI`: `ℋ` acts via `1 ⊗ heckeI T` and Frobenius acts diagonally via
`frobM ⊗ frobI`. -/
def mantovanProductAction (K : Type u) [Field K] {ℋ : Type w} [Ring ℋ] [Algebra K ℋ]
    [∀ p, AddCommGroup (M p)] [∀ p, Module K (M p)]
    [∀ q, AddCommGroup (I q)] [∀ q, Module K (I q)]
    (ρM : ∀ p, J_b →* Module.End K (M p)) (frobM : ∀ p, Module.End K (M p))
    (hcommM : ∀ p (j : J_b), Commute (ρM p j) (frobM p))
    (A_I : GradedHeckeFrobAction K ℋ d₂ I) (ρI : ∀ q, J_b →* Module.End K (I q))
    (hcommIH : ∀ q (j : J_b) (T : ℋ), Commute (ρI q j) (A_I.heckeAct q T))
    (hcommIF : ∀ q (j : J_b), Commute (ρI q j) (A_I.frob q)) :
    GradedHeckeFrobAction K ℋ (d₁ + d₂) (mantovanGradedSpace K ρM ρI) where
  heckeAct k :=
    { toFun := fun T ↦
        { toFun := fun s pq ↦
            mantovanBidegreeEnd (ρM pq.fstDeg) (ρI pq.sndDeg) 1 (A_I.heckeAct pq.sndDeg T)
              (fun _ ↦ Commute.one_right _) (fun j ↦ hcommIH pq.sndDeg j T) (s pq)
          map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
          map_smul' := fun _ _ ↦ funext fun _ ↦ by simp only [RingHom.id_apply, Pi.smul_apply,
            map_smul] }
      map_one' := by
        ext s pq; change TensorProduct.map (1 : Module.End K (M pq.fstDeg))
          (A_I.heckeAct pq.sndDeg 1) (s pq).1 = (s pq).1
        rw [map_one, Module.End.one_eq_id, Module.End.one_eq_id, TensorProduct.map_id]; rfl
      map_mul' := fun T₁ T₂ ↦ by
        ext s pq; change TensorProduct.map 1 (A_I.heckeAct pq.sndDeg (T₁ * T₂)) (s pq).1 =
          (TensorProduct.map 1 (A_I.heckeAct pq.sndDeg T₁)).comp
            (TensorProduct.map 1 (A_I.heckeAct pq.sndDeg T₂)) (s pq).1
        rw [tensorMap_comp_tensorMap, mul_one, map_mul]
      map_zero' := by
        ext s pq; change TensorProduct.map (1 : Module.End K (M pq.fstDeg))
          (A_I.heckeAct pq.sndDeg 0) (s pq).1 = 0
        rw [map_zero, TensorProduct.map_zero_right, LinearMap.zero_apply]
      map_add' := fun T₁ T₂ ↦ by
        ext s pq; change TensorProduct.map (1 : Module.End K (M pq.fstDeg))
          (A_I.heckeAct pq.sndDeg (T₁ + T₂)) (s pq).1 =
          TensorProduct.map 1 (A_I.heckeAct pq.sndDeg T₁) (s pq).1 +
            TensorProduct.map 1 (A_I.heckeAct pq.sndDeg T₂) (s pq).1
        rw [map_add, TensorProduct.map_add_right, LinearMap.add_apply]
      commutes' := fun c ↦ by
        ext s pq; change TensorProduct.map (1 : Module.End K (M pq.fstDeg))
          (A_I.heckeAct pq.sndDeg (algebraMap K ℋ c)) (s pq).1 = c • (s pq).1
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, TensorProduct.map_smul_right,
          Module.End.one_eq_id, Module.End.one_eq_id, TensorProduct.map_id]; rfl }
  frob k :=
    { toFun := fun s pq ↦
        mantovanBidegreeEnd (ρM pq.fstDeg) (ρI pq.sndDeg) (frobM pq.fstDeg) (A_I.frob pq.sndDeg)
          (hcommM pq.fstDeg) (hcommIF pq.sndDeg) (s pq)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp only [RingHom.id_apply, Pi.smul_apply,
        map_smul] }
  comm k T := by
    ext s pq
    change (TensorProduct.map 1 (A_I.heckeAct pq.sndDeg T)).comp
        (TensorProduct.map (frobM pq.fstDeg) (A_I.frob pq.sndDeg)) (s pq).1 =
      (TensorProduct.map (frobM pq.fstDeg) (A_I.frob pq.sndDeg)).comp
        (TensorProduct.map 1 (A_I.heckeAct pq.sndDeg T)) (s pq).1
    rw [tensorMap_comp_tensorMap, tensorMap_comp_tensorMap, one_mul, mul_one,
      (A_I.comm pq.sndDeg T).eq]

/-- Rapoport–Zink alternating trace `∑ p, (-1)^p · tr_K(ρM p j ∘ frobM p ^ r)`. -/
@[expose]
def rzAltTrace (K : Type u) [Field K] [∀ p, AddCommGroup (M p)] [∀ p, Module K (M p)]
    (ρM : ∀ p, J_b →* Module.End K (M p)) (frobM : ∀ p, Module.End K (M p))
    (j : J_b) (r : ℕ) : K :=
  ∑ p : Fin (d₁ + 1), (-1 : K) ^ (p : ℕ) * LinearMap.trace K (M p) (ρM p j * (frobM p) ^ r)

/-- Igusa-factor $j$-twisted Hecke–Frobenius alternating trace
`∑ q, (-1)^q · tr_K(ρI q j ∘ A_I.heckeAct q T ∘ A_I.frob q ^ r)`. -/
@[expose]
def igusaTwistedAltTrace (K : Type u) [Field K] {ℋ : Type w} [Ring ℋ] [Algebra K ℋ]
    [∀ q, AddCommGroup (I q)] [∀ q, Module K (I q)]
    (A_I : GradedHeckeFrobAction K ℋ d₂ I) (ρI : ∀ q, J_b →* Module.End K (I q))
    (j : J_b) (T : ℋ) (r : ℕ) : K :=
  ∑ q : Fin (d₂ + 1), (-1 : K) ^ (q : ℕ) *
    LinearMap.trace K (I q) (ρI q j * (A_I.heckeAct q T * (A_I.frob q) ^ r))

/-- Iterated Frobenius preserves the generalized `χ`-isotypic component `A_I.heckeIsotypic χ q`. -/
lemma frob_pow_mem_heckeIsotypic {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]
    [∀ q, AddCommGroup (I q)] [∀ q, Module K (I q)]
    (A_I : GradedHeckeFrobAction K ℋ d₂ I) (χ : ℋ →ₐ[K] K) (q : Fin (d₂ + 1)) (r : ℕ)
    {x : I q} (hx : x ∈ A_I.heckeIsotypic χ q) : ((A_I.frob q) ^ r) x ∈ A_I.heckeIsotypic χ q := by
  induction r with
  | zero => simpa using hx
  | succ _ ih => rw [pow_succ', mul_apply_eq_comp]; exact frob_mem_heckeIsotypic A_I χ q ih

/-- Any commuting `J_b`-action times iterated Frobenius preserves `A_I.heckeIsotypic χ q`. -/
lemma jb_frob_pow_mem_heckeIsotypic {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]
    [∀ q, AddCommGroup (I q)] [∀ q, Module K (I q)]
    (A_I : GradedHeckeFrobAction K ℋ d₂ I) (ρI : ∀ q, J_b →* Module.End K (I q))
    (hcommIH : ∀ q (j : J_b) (T : ℋ), Commute (ρI q j) (A_I.heckeAct q T))
    (χ : ℋ →ₐ[K] K) (q : Fin (d₂ + 1)) (j : J_b) (r : ℕ)
    {x : I q} (hx : x ∈ A_I.heckeIsotypic χ q) :
    (ρI q j * (A_I.frob q) ^ r) x ∈ A_I.heckeIsotypic χ q :=
  (A_I.mem_heckeIsotypic_iff χ q).mpr fun U ↦
    (Module.End.mem_maxGenEigenspace _ _ _).mp
      ((A_I.heckeAct q U).mapsTo_genEigenspace_of_comm (hcommIH q j U).symm
        (χ U) ⊤ ((Module.End.mem_maxGenEigenspace _ _ _).mpr
          ((A_I.mem_heckeIsotypic_iff χ q).mp
            (frob_pow_mem_heckeIsotypic A_I χ q r hx) U)))

/-- Igusa-factor $j$-twisted `χ₀`-isotypic Frobenius alternating trace
`∑ q, (-1)^q · tr_K((ρI q j ∘ A_I.frob q ^ r)|_{A_I.heckeIsotypic χ₀ q})`. -/
@[expose]
def igusaIsotypicTwistedAltTrace (K : Type u) [Field K] {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]
    [∀ q, AddCommGroup (I q)] [∀ q, Module K (I q)]
    (A_I : GradedHeckeFrobAction K ℋ d₂ I) (ρI : ∀ q, J_b →* Module.End K (I q))
    (hcommIH : ∀ q (j : J_b) (T : ℋ), Commute (ρI q j) (A_I.heckeAct q T))
    (χ₀ : ℋ →ₐ[K] K) (j : J_b) (r : ℕ) : K :=
  ∑ q : Fin (d₂ + 1), (-1 : K) ^ (q : ℕ) *
    LinearMap.trace K (A_I.heckeIsotypic χ₀ q)
      (((ρI q j * (A_I.frob q) ^ r)).restrict fun _ hx ↦
        jb_frob_pow_mem_heckeIsotypic A_I ρI hcommIH χ₀ q j r hx)

private lemma mantovanProductAction_frob_pow_apply {K : Type u} [Field K] {ℋ : Type w}
    [Ring ℋ] [Algebra K ℋ] [∀ p, AddCommGroup (M p)] [∀ p, Module K (M p)]
    [∀ q, AddCommGroup (I q)] [∀ q, Module K (I q)]
    (ρM : ∀ p, J_b →* Module.End K (M p)) (frobM : ∀ p, Module.End K (M p))
    (hcommM : ∀ p (j : J_b), Commute (ρM p j) (frobM p))
    (A_I : GradedHeckeFrobAction K ℋ d₂ I) (ρI : ∀ q, J_b →* Module.End K (I q))
    (hcommIH : ∀ q (j : J_b) (T : ℋ), Commute (ρI q j) (A_I.heckeAct q T))
    (hcommIF : ∀ q (j : J_b), Commute (ρI q j) (A_I.frob q)) (k : Fin (d₁ + d₂ + 1)) (r : ℕ)
    (s : mantovanGradedSpace K ρM ρI k) (pq : BidegreeIdx d₁ d₂ k) :
    (((mantovanProductAction K ρM frobM hcommM A_I ρI hcommIH hcommIF).frob k) ^ r) s pq =
      mantovanBidegreeEnd (ρM pq.fstDeg) (ρI pq.sndDeg)
        ((frobM pq.fstDeg) ^ r) ((A_I.frob pq.sndDeg) ^ r)
        (fun j ↦ (hcommM pq.fstDeg j).pow_right r)
        (fun j ↦ (hcommIF pq.sndDeg j).pow_right r) (s pq) := by
  induction r with
  | zero =>
    apply Subtype.ext
    change (s pq).1 = TensorProduct.map (1 : Module.End K (M pq.fstDeg))
      (1 : Module.End K (I pq.sndDeg)) (s pq).1
    rw [Module.End.one_eq_id, Module.End.one_eq_id, TensorProduct.map_id, LinearMap.id_apply]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change mantovanBidegreeEnd (ρM pq.fstDeg) (ρI pq.sndDeg) (frobM pq.fstDeg) (A_I.frob pq.sndDeg)
      (hcommM pq.fstDeg) (hcommIF pq.sndDeg)
      ((((mantovanProductAction K ρM frobM hcommM A_I ρI hcommIH hcommIF).frob k) ^ m) s pq) = _
    rw [ih]
    simpa only [mul_apply_eq_comp, ← pow_succ'] using LinearMap.congr_fun
      (mantovanBidegreeEnd_mul (ρM pq.fstDeg) (ρI pq.sndDeg) (frobM pq.fstDeg)
        ((frobM pq.fstDeg) ^ m) (A_I.frob pq.sndDeg) ((A_I.frob pq.sndDeg) ^ m)
        (hcommM pq.fstDeg) (fun j ↦ (hcommM pq.fstDeg j).pow_right m)
        (hcommIF pq.sndDeg) (fun j ↦ (hcommIF pq.sndDeg j).pow_right m)) (s pq)

/-- Orbit-stabilizer cardinality identity `|{γ ∈ Γ | ConjClasses.mk γ = c}| · |C_Γ(c.out)| = |Γ|`
for any finite group `Γ` and conjugacy class `c`. -/
theorem card_conjClass_mul_centralizer {Γ : Type*} [Group Γ] [Fintype Γ]
    [DecidableEq (ConjClasses Γ)] (c : ConjClasses Γ) :
    (Finset.univ.filter fun γ : Γ ↦ ConjClasses.mk γ = c).card *
      Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) = Nat.card Γ := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  let C := Subgroup.centralizer ({c.out} : Set Γ)
  have h_orb_eq : Nat.card {g // g ∈ Finset.univ.filter fun g : Γ ↦ ConjClasses.mk g = c} =
      Nat.card (Γ ⧸ C) := Nat.card_congr
    { toFun := fun g ↦ QuotientGroup.mk (isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
        ((Quotient.out_eq c).trans (Finset.mem_filter.mp g.2).2.symm))).choose
      invFun := fun q ↦ ⟨q.out * c.out * q.out⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨q.out, rfl⟩)).symm.trans
          (Quotient.out_eq c)⟩⟩
      left_inv := fun g ↦ Subtype.ext (by
        dsimp only
        have hrel := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
          ((Quotient.out_eq c).trans (Finset.mem_filter.mp g.2).2.symm))
        set α := hrel.choose
        have hcomm := Subgroup.mem_centralizer_singleton_iff.mp (QuotientGroup.eq.mp
          (QuotientGroup.out_eq' (QuotientGroup.mk α : Γ ⧸ C)))
        rw [← hrel.choose_spec]
        calc (QuotientGroup.mk α : Γ ⧸ C).out * c.out * (QuotientGroup.mk α : Γ ⧸ C).out⁻¹
            = (QuotientGroup.mk α : Γ ⧸ C).out * (((QuotientGroup.mk α : Γ ⧸ C).out⁻¹ * α) *
                c.out * ((QuotientGroup.mk α : Γ ⧸ C).out⁻¹ * α)⁻¹) *
                (QuotientGroup.mk α : Γ ⧸ C).out⁻¹ := by rw [hcomm.eq, mul_inv_cancel_right]
          _ = α * c.out * α⁻¹ := by group)
      right_inv := fun q ↦ by
        dsimp only
        have hrel := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
          ((Quotient.out_eq c).trans
            ((ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨q.out, rfl⟩)).symm.trans
              (Quotient.out_eq c)).symm))
        rw [← QuotientGroup.out_eq' q, QuotientGroup.eq]
        refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
        rw [commute_iff_eq]
        have h1 := congrArg (fun z : Γ ↦ hrel.choose⁻¹ * z * q.out) hrel.choose_spec
        simpa [mul_assoc] using h1.symm }
  rw [h_orb_eq, mul_comm, ← Subgroup.index_eq_card]; exact Subgroup.card_mul_index C

private lemma trace_conj_mul_eq {K : Type u} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] (ρ : J_b →* Module.End K V) (F : Module.End K V)
    (hF : ∀ x : J_b, Commute (ρ x) F) {g x y : J_b} (h : g * x * g⁻¹ = y) :
    LinearMap.trace K V (ρ y * F) = LinearMap.trace K V (ρ x * F) := by
  calc LinearMap.trace K V (ρ y * F)
      = LinearMap.trace K V (ρ g * ((ρ x * ρ g⁻¹) * F)) := by
        rw [← h, ρ.map_mul, ρ.map_mul]; simp only [mul_assoc]
    _ = LinearMap.trace K V (((ρ x * ρ g⁻¹) * F) * ρ g) := LinearMap.trace_mul_comm _ _ _
    _ = LinearMap.trace K V (ρ x * F) := by
        rw [mul_assoc (ρ x * ρ g⁻¹), ← (hF g).eq, mul_assoc (ρ x), ← mul_assoc (ρ g⁻¹),
          ← ρ.map_mul, inv_mul_cancel, ρ.map_one, one_mul]

private lemma trace_eq_zero_of_subsingleton {K : Type u} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] [Subsingleton V] (f : Module.End K V) :
    LinearMap.trace K V f = 0 := by
  rw [show f = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _, map_zero]

private lemma trace_mul_eq_smul_of_isNilpotent_sub {K : Type u} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V]
    {A B : Module.End K V} (hAB : Commute A B) {c : K} (hnil : IsNilpotent (A - c • 1)) :
    LinearMap.trace K V (A * B) = c * LinearMap.trace K V B := by
  have hdec : A * B = c • B + (A - c • 1) * B := by
    rw [sub_mul, smul_mul_assoc, one_mul, add_sub_cancel]
  have htr0 : LinearMap.trace K V ((A - c • 1) * B) = 0 := IsNilpotent.eq_zero
    (LinearMap.isNilpotent_trace_of_isNilpotent
      ((hAB.sub_left (Commute.smul_left (Commute.one_left B) c)).isNilpotent_mul_right hnil))
  rw [hdec, map_add, map_smul, smul_eq_mul, htr0, add_zero]

private lemma igusaTwistedAltTrace_eq_sum_isotypic {K : Type u} [Field K] [IsAlgClosed K]
    {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]
    [∀ q, AddCommGroup (I q)] [∀ q, Module K (I q)] [∀ q, FiniteDimensional K (I q)]
    (A_I : GradedHeckeFrobAction K ℋ d₂ I) (ρI : ∀ q, J_b →* Module.End K (I q))
    (hcommIH : ∀ q (j : J_b) (T : ℋ), Commute (ρI q j) (A_I.heckeAct q T)) :
    ∃ S : Finset (ℋ →ₐ[K] K),
      (∀ χ : ℋ →ₐ[K] K, χ ∉ S → ∀ q : Fin (d₂ + 1), A_I.heckeIsotypic χ q = ⊥) ∧
      (∀ (j : J_b) (T : ℋ) (r : ℕ), igusaTwistedAltTrace K A_I ρI j T r =
        ∑ χ ∈ S, χ T * igusaIsotypicTwistedAltTrace K A_I ρI hcommIH χ j r) := by
  classical
  have h_eq_iso (q : Fin (d₂ + 1)) (ψ : ℋ →ₐ[K] K) :
      (⨅ T : ℋ, (A_I.heckeAct q T).maxGenEigenspace (ψ T)) = A_I.heckeIsotypic ψ q := by
    ext v; rw [A_I.mem_heckeIsotypic_iff ψ q, Submodule.mem_iInf]
    simp only [Module.End.mem_maxGenEigenspace]
  choose Sq _ hTop hOut using fun q : Fin (d₂ + 1) ↦
    GradedHeckeFrobAction.exists_simultaneousGenEigenspace_decomposition (A_I.heckeAct q)
  let S : Finset (ℋ →ₐ[K] K) := Finset.univ.biUnion Sq
  refine ⟨S, fun χ hχ q ↦ by
      rw [← h_eq_iso q χ]
      exact hOut q χ fun hq ↦ hχ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hq⟩),
    fun j T r ↦ ?_⟩
  rw [igusaTwistedAltTrace]
  have hdeg (q : Fin (d₂ + 1)) :
      LinearMap.trace K (I q) (ρI q j * (A_I.heckeAct q T * (A_I.frob q) ^ r)) =
        ∑ χ ∈ S, χ T * LinearMap.trace K (A_I.heckeIsotypic χ q)
          (((ρI q j * (A_I.frob q) ^ r)).restrict fun _ hx ↦
            jb_frob_pow_mem_heckeIsotypic A_I ρI hcommIH χ q j r hx) := by
    have hInt : DirectSum.IsInternal (fun χ : S ↦ A_I.heckeIsotypic χ.1 q) :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨by
        simpa only [Function.comp_def, h_eq_iso q] using
          (GradedHeckeFrobAction.iSupIndep_simultaneousGenEigenspace
            (A_I.heckeAct q)).comp (Subtype.val_injective (p := (· ∈ S))),
        eq_top_iff.mpr (hTop q ▸ iSup_le fun χ ↦ by
          rw [h_eq_iso q χ.1]; exact le_iSup (fun ψ : S ↦ A_I.heckeIsotypic ψ.1 q)
            ⟨χ.1, Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, χ.2⟩⟩)⟩
    have hinv_T (χ : S) : ∀ x ∈ A_I.heckeIsotypic χ.1 q,
        (ρI q j * (A_I.heckeAct q T * (A_I.frob q) ^ r)) x ∈ A_I.heckeIsotypic χ.1 q :=
      fun x hx ↦ by
        have h1 : (A_I.heckeAct q T * (ρI q j * (A_I.frob q) ^ r)) x ∈ A_I.heckeIsotypic χ.1 q :=
          heckeAct_mem_heckeIsotypic A_I χ.1 q T
            (jb_frob_pow_mem_heckeIsotypic A_I ρI hcommIH χ.1 q j r hx)
        rwa [← mul_assoc, ← (hcommIH q j T).eq, mul_assoc] at h1
    let eDS : (∀ χ : S, A_I.heckeIsotypic χ.1 q) ≃ₗ[K] I q :=
      (DirectSum.linearEquivFunOnFintype K S (fun χ : S ↦ A_I.heckeIsotypic χ.1 q)).symm.trans
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hInt)
    have he_apply (v : ∀ χ : S, A_I.heckeIsotypic χ.1 q) : eDS v = ∑ χ : S, (v χ).1 := by
      have hv : v = ∑ χ : S, Pi.single χ (v χ) := by ext ψ; simp [Finset.sum_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      have hsymm : (DirectSum.linearEquivFunOnFintype K S
          (fun ψ : S ↦ A_I.heckeIsotypic ψ.1 q)).symm (Pi.single χ (v χ)) =
          DirectSum.of (fun ψ : S ↦ A_I.heckeIsotypic ψ.1 q) χ (v χ) :=
        (LinearEquiv.symm_apply_eq _).mpr <| by
          ext ψ; by_cases h : χ = ψ
          · subst h; simp
          · simp [DirectSum.of_apply, h]
      change DirectSum.coeLinearMap _ ((DirectSum.linearEquivFunOnFintype K S _).symm _) = _
      rw [hsymm, DirectSum.coeLinearMap_of]
    have hconj : eDS.symm.conj (ρI q j * (A_I.heckeAct q T * (A_I.frob q) ^ r)) =
        LinearMap.pi fun χ : S ↦
          ((ρI q j * (A_I.heckeAct q T * (A_I.frob q) ^ r)).restrict (hinv_T χ)).comp
            (LinearMap.proj χ) :=
      LinearMap.ext fun v ↦ eDS.injective <| by
        rw [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, he_apply, he_apply, map_sum]; rfl
    rw [← LinearMap.trace_conj' _ eDS.symm, hconj, trace_pi_eq_sum_diag, ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hdiag : (LinearMap.proj χ).comp ((LinearMap.pi fun ψ : S ↦
          ((ρI q j * (A_I.heckeAct q T * (A_I.frob q) ^ r)).restrict (hinv_T ψ)).comp
            (LinearMap.proj ψ)).comp
        (LinearMap.single K (fun ψ : S ↦ A_I.heckeIsotypic ψ.1 q) χ)) =
        ((ρI q j * (A_I.heckeAct q T * (A_I.frob q) ^ r)).restrict (hinv_T χ)) := by ext v; simp
    rw [hdiag]
    have hT_inv : ∀ x ∈ A_I.heckeIsotypic χ.1 q, A_I.heckeAct q T x ∈ A_I.heckeIsotypic χ.1 q :=
      fun _ hx ↦ heckeAct_mem_heckeIsotypic A_I χ.1 q T hx
    have hRF_inv : ∀ x ∈ A_I.heckeIsotypic χ.1 q,
        (ρI q j * (A_I.frob q) ^ r) x ∈ A_I.heckeIsotypic χ.1 q := fun _ hx ↦
      jb_frob_pow_mem_heckeIsotypic A_I ρI hcommIH χ.1 q j r hx
    have hfac : (ρI q j * (A_I.heckeAct q T * (A_I.frob q) ^ r)).restrict (hinv_T χ) =
        (A_I.heckeAct q T).restrict hT_inv * (ρI q j * (A_I.frob q) ^ r).restrict hRF_inv := by
      ext ⟨x, _⟩
      change (ρI q j * (A_I.heckeAct q T * (A_I.frob q) ^ r)) x =
        A_I.heckeAct q T ((ρI q j * (A_I.frob q) ^ r) x)
      rw [← mul_assoc, (hcommIH q j T).eq, mul_assoc]; rfl
    have hcomm_sub : Commute ((A_I.heckeAct q T).restrict hT_inv)
        ((ρI q j * (A_I.frob q) ^ r).restrict hRF_inv) := by
      ext ⟨x, _⟩
      exact LinearMap.congr_fun ((hcommIH q j T).symm.mul_right (A_I.comm_frob_pow q T r)).eq x
    have hnil : IsNilpotent ((A_I.heckeAct q T).restrict hT_inv - χ.1 T • 1) := by
      let b := Module.finBasis K (A_I.heckeIsotypic χ.1 q)
      have hpow (m : ℕ) (w : A_I.heckeIsotypic χ.1 q) :
          ((((A_I.heckeAct q T).restrict hT_inv - χ.1 T • 1) ^ m) w).1 =
            ((A_I.heckeAct q T - χ.1 T • 1) ^ m) w.1 := by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
          change A_I.heckeAct q T ((((A_I.heckeAct q T).restrict hT_inv - χ.1 T • 1) ^ m) w).1 -
            χ.1 T • ((((A_I.heckeAct q T).restrict hT_inv - χ.1 T • 1) ^ m) w).1 = _
          rw [ihm]; rfl
      choose k hk using fun idx : Fin (Module.finrank K (A_I.heckeIsotypic χ.1 q)) ↦
        (A_I.mem_heckeIsotypic_iff χ.1 q).mp (b idx).2 T
      refine ⟨Finset.univ.sup k, b.ext fun idx ↦ Subtype.ext ?_⟩
      rw [hpow, ← Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ idx)), pow_add,
        mul_apply_eq_comp, hk idx, map_zero]; rfl
    rw [hfac]; exact trace_mul_eq_smul_of_isNilpotent_sub hcomm_sub hnil
  simp_rw [hdeg, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [igusaIsotypicTwistedAltTrace, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma heckeIsotypic_eq_bot_of_not_mem {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ]
    [Algebra K ℋ] {d : ℕ} {H : Fin (d + 1) → Type*} [∀ i, AddCommGroup (H i)]
    [∀ i, Module K (H i)] (A : GradedHeckeFrobAction K ℋ d H) {S : Finset (ℋ →ₐ[K] K)}
    (hTop : ∀ i : Fin (d + 1), (⨆ χ : S, A.heckeIsotypic χ.1 i) = ⊤)
    {χ₀ : ℋ →ₐ[K] K} (hnot : χ₀ ∉ S) (i : Fin (d + 1)) : A.heckeIsotypic χ₀ i = ⊥ := by
  have hdisj := iSupIndep_def.mp
    (GradedHeckeFrobAction.iSupIndep_simultaneousGenEigenspace (A.heckeAct i)) χ₀
  have h_eq (ψ : ℋ →ₐ[K] K) : (⨅ T : ℋ, (A.heckeAct i T).maxGenEigenspace (ψ T)) =
      A.heckeIsotypic ψ i := by
    ext v; rw [A.mem_heckeIsotypic_iff ψ i, Submodule.mem_iInf]
    simp only [Module.End.mem_maxGenEigenspace]
  have hle : (⨆ ψ : S, A.heckeIsotypic ψ.1 i) ≤
      ⨆ (ψ : ℋ →ₐ[K] K) (_ : ψ ≠ χ₀), A.heckeIsotypic ψ i :=
    iSup_le fun ψ ↦ le_iSup₂_of_le ψ.1 (fun h ↦ hnot (h ▸ ψ.2)) le_rfl
  rw [hTop i, top_le_iff] at hle; simp_rw [h_eq] at hdisj
  rw [hle, disjoint_top] at hdisj; exact hdisj

private lemma exists_heckeEigenspace_ne_bot_of_isotypicFrobAltTrace_ne_zero {K : Type u} [Field K]
    {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ] {d : ℕ} {H : Fin (d + 1) → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ d H) (χ₀ : ℋ →ₐ[K] K) {r : ℕ}
    (hne : isotypicFrobAltTrace A χ₀ r ≠ 0) : ∃ i : Fin (d + 1), A.heckeEigenspace χ₀ i ≠ ⊥ := by
  obtain ⟨i, -, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hi_iso : A.heckeIsotypic χ₀ i ≠ ⊥ := fun hbot ↦ by
    have : Subsingleton (A.heckeIsotypic χ₀ i) := Submodule.subsingleton_iff_eq_bot.mpr hbot
    exact hi_ne (by rw [trace_eq_zero_of_subsingleton, mul_zero])
  exact ⟨i, (A.heckeEigenspace_ne_bot_iff_heckeIsotypic_ne_bot χ₀ i).mpr hi_iso⟩

section MainProductTheorems

variable (K : Type u) [Field K] [CharZero K] {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ] [Finite J_b]
variable [∀ p, AddCommGroup (M p)] [∀ p, Module K (M p)] [∀ p, FiniteDimensional K (M p)]
variable [∀ q, AddCommGroup (I q)] [∀ q, Module K (I q)] [∀ q, FiniteDimensional K (I q)]
variable (ρM : ∀ p, J_b →* Module.End K (M p)) (frobM : ∀ p, Module.End K (M p))
variable (hcommM : ∀ p (j : J_b), Commute (ρM p j) (frobM p))
variable (A_I : GradedHeckeFrobAction K ℋ d₂ I) (ρI : ∀ q, J_b →* Module.End K (I q))
variable (hcommIH : ∀ q (j : J_b) (T : ℋ), Commute (ρI q j) (A_I.heckeAct q T))
variable (hcommIF : ∀ q (j : J_b), Commute (ρI q j) (A_I.frob q))

/-- **Mantovan Product Trace Formula**: in characteristic `0`, for any finite group `J_b`, graded
Rapoport–Zink complex `(M, ρM, frobM)` and graded Igusa complex `(I, A_I, ρI)`, the alternating
trace of `T ∘ Frob^r` on `(M^• ⊗_K I^•)^{J_b}` equals the exact $J_b$-average of products of
Rapoport–Zink and Igusa alternating traces. -/
theorem alternatingTrace_mantovanProduct_eq_avg_jb (T : ℋ) (r : ℕ) :
    let _ : Fintype J_b := Fintype.ofFinite J_b
    gradedAltTrace (mantovanProductAction K ρM frobM hcommM A_I ρI hcommIH hcommIF) T r =
      (Nat.card J_b : K)⁻¹ * ∑ j : J_b,
        rzAltTrace K ρM frobM j r * igusaTwistedAltTrace K A_I ρI j T r := by
  intro _
  let A_tot := mantovanProductAction K ρM frobM hcommM A_I ρI hcommIH hcommIF
  have hdeg (k : Fin (d₁ + d₂ + 1)) :
      let _ : Fintype (BidegreeIdx d₁ d₂ k) := Fintype.ofFinite _
      LinearMap.trace K (mantovanGradedSpace K ρM ρI k) (A_tot.heckeAct k T * (A_tot.frob k) ^ r) =
        ∑ pq : BidegreeIdx d₁ d₂ k, (Nat.card J_b : K)⁻¹ * ∑ j : J_b,
          LinearMap.trace K (M pq.fstDeg) (ρM pq.fstDeg j * (frobM pq.fstDeg) ^ r) *
            LinearMap.trace K (I pq.sndDeg)
              (ρI pq.sndDeg j * (A_I.heckeAct pq.sndDeg T * (A_I.frob pq.sndDeg) ^ r)) := by
    intro _; let _ : DecidableEq (BidegreeIdx d₁ d₂ k) := Classical.decEq _
    rw [trace_pi_eq_sum_diag]; refine Finset.sum_congr rfl fun pq _ ↦ ?_
    have hblock :
        (LinearMap.proj pq).comp ((A_tot.heckeAct k T * (A_tot.frob k) ^ r).comp
          (LinearMap.single K (fun pq' : BidegreeIdx d₁ d₂ k ↦
            mantovanBidegreeSpace K (ρM pq'.fstDeg) (ρI pq'.sndDeg)) pq)) =
        mantovanBidegreeEnd (ρM pq.fstDeg) (ρI pq.sndDeg)
          ((frobM pq.fstDeg) ^ r) (A_I.heckeAct pq.sndDeg T * (A_I.frob pq.sndDeg) ^ r)
          (fun j ↦ (hcommM pq.fstDeg j).pow_right r)
          (fun j ↦ (hcommIH pq.sndDeg j T).mul_right ((hcommIF pq.sndDeg j).pow_right r)) := by
      ext ⟨v, hv⟩
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, mul_apply_eq_comp]
      change (mantovanBidegreeEnd (ρM pq.fstDeg) (ρI pq.sndDeg) 1 (A_I.heckeAct pq.sndDeg T)
        (fun _ ↦ Commute.one_right _) (fun j ↦ hcommIH pq.sndDeg j T)
        (((A_tot.frob k) ^ r) _ pq)).1 = _
      rw [mantovanProductAction_frob_pow_apply]
      have hsing : LinearMap.single K (fun pq' : BidegreeIdx d₁ d₂ k ↦
          mantovanBidegreeSpace K (ρM pq'.fstDeg) (ρI pq'.sndDeg)) pq ⟨v, hv⟩ pq = ⟨v, hv⟩ := by
        simp [LinearMap.single_apply]
      rw [hsing]
      simpa only [mul_apply_eq_comp, one_mul] using congrArg Subtype.val (LinearMap.congr_fun
        (mantovanBidegreeEnd_mul (ρM pq.fstDeg) (ρI pq.sndDeg) 1 ((frobM pq.fstDeg) ^ r)
          (A_I.heckeAct pq.sndDeg T) ((A_I.frob pq.sndDeg) ^ r) (fun _ ↦ Commute.one_right _)
          (fun j ↦ (hcommM pq.fstDeg j).pow_right r) (fun j ↦ hcommIH pq.sndDeg j T)
          (fun j ↦ (hcommIF pq.sndDeg j).pow_right r)) ⟨v, hv⟩)
    rw [hblock]
    exact trace_mantovanBidegreeSpace_eq_avg_jb K (ρM pq.fstDeg) (ρI pq.sndDeg)
      ((frobM pq.fstDeg) ^ r) (A_I.heckeAct pq.sndDeg T * (A_I.frob pq.sndDeg) ^ r)
      (fun j ↦ (hcommM pq.fstDeg j).pow_right r)
      (fun j ↦ (hcommIH pq.sndDeg j T).mul_right ((hcommIF pq.sndDeg j).pow_right r))
  change ∑ k : Fin (d₁ + d₂ + 1), (-1 : K) ^ (k : ℕ) *
      LinearMap.trace K (mantovanGradedSpace K ρM ρI k)
        (A_tot.heckeAct k T * (A_tot.frob k) ^ r) = _
  have hsum_k :
      ∑ k : Fin (d₁ + d₂ + 1), (-1 : K) ^ (k : ℕ) *
          LinearMap.trace K (mantovanGradedSpace K ρM ρI k)
            (A_tot.heckeAct k T * (A_tot.frob k) ^ r) =
        ∑ p : Fin (d₁ + 1), ∑ q : Fin (d₂ + 1), (-1 : K) ^ (p.1 + q.1) *
          ((Nat.card J_b : K)⁻¹ * ∑ j : J_b,
            LinearMap.trace K (M p) (ρM p j * (frobM p) ^ r) *
              LinearMap.trace K (I q) (ρI q j * (A_I.heckeAct q T * (A_I.frob q) ^ r))) := by
    let g_pq : Fin (d₁ + 1) × Fin (d₂ + 1) → K := fun pq ↦ (-1 : K) ^ (pq.1.1 + pq.2.1) *
      ((Nat.card J_b : K)⁻¹ * ∑ j : J_b, LinearMap.trace K (M pq.1) (ρM pq.1 j * (frobM pq.1) ^ r) *
        LinearMap.trace K (I pq.2) (ρI pq.2 j * (A_I.heckeAct pq.2 T * (A_I.frob pq.2) ^ r)))
    change _ = ∑ p : Fin (d₁ + 1), ∑ q : Fin (d₂ + 1), g_pq (p, q)
    rw [← Fintype.sum_prod_type g_pq, ← Finset.sum_fiberwise_of_maps_to
      (g := fun pq : Fin (d₁ + 1) × Fin (d₂ + 1) ↦
        (⟨pq.1.1 + pq.2.1, by omega⟩ : Fin (d₁ + d₂ + 1)))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let _ : Fintype (BidegreeIdx d₁ d₂ k) := Fintype.ofFinite _
    rw [hdeg k, Finset.mul_sum]
    refine Finset.sum_bij (fun pq _ ↦ (pq.fstDeg, pq.sndDeg))
      (fun pq _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext pq.sum_eq⟩)
      (fun _ _ _ _ h ↦ BidegreeIdx.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
      (fun pq hpq ↦ ⟨⟨pq.1, pq.2, congrArg Fin.val (Finset.mem_filter.mp hpq).2⟩,
        Finset.mem_univ _, rfl⟩) (fun pq _ ↦ by dsimp only [g_pq]; rw [pq.sum_eq])
  rw [hsum_k]
  have h1 (p : Fin (d₁ + 1)) (q : Fin (d₂ + 1)) :
      (-1 : K) ^ (p.1 + q.1) * ((Nat.card J_b : K)⁻¹ * ∑ j : J_b,
          LinearMap.trace K (M p) (ρM p j * (frobM p) ^ r) *
            LinearMap.trace K (I q) (ρI q j * (A_I.heckeAct q T * (A_I.frob q) ^ r))) =
        (Nat.card J_b : K)⁻¹ * ∑ j : J_b,
          ((-1 : K) ^ (p : ℕ) * LinearMap.trace K (M p) (ρM p j * (frobM p) ^ r)) *
            ((-1 : K) ^ (q : ℕ) *
              LinearMap.trace K (I q) (ρI q j * (A_I.heckeAct q T * (A_I.frob q) ^ r))) := by
    rw [mul_left_comm, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring)
  simp_rw [h1, ← Finset.mul_sum]; congr 1
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rzAltTrace, igusaTwistedAltTrace, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm


end MainProductTheorems

end GradedProductTraces


end MantovanProductTraces

/-! ## Section 3: Geometric Mantovan product and free $J_b$-quotient correspondences -/

section ProductCorrespondences

open Finset

/-- Product finite étale correspondence `Γ₁ × Γ₂` on `X₁ × X₂ ← C₁ × C₂ → X₁ × X₂`. -/
@[expose]
def prodCorr {X₁ C₁ X₂ C₂ : Type*}
    (Γ₁ : FiniteEtaleCorrespondence X₁ C₁) (Γ₂ : FiniteEtaleCorrespondence X₂ C₂) :
    FiniteEtaleCorrespondence (X₁ × X₂) (C₁ × C₂) where
  frobX := Γ₁.frobX.prodCongr Γ₂.frobX
  frobC := Γ₁.frobC.prodCongr Γ₂.frobC
  src c := (Γ₁.src c.1, Γ₂.src c.2)
  tgt c := (Γ₁.tgt c.1, Γ₂.tgt c.2)
  src_frob c := Prod.ext (Γ₁.src_frob c.1) (Γ₂.src_frob c.2)
  tgt_frob c := Prod.ext (Γ₁.tgt_frob c.1) (Γ₂.tgt_frob c.2)

private lemma prodCorr_frobX_pow {X₁ C₁ X₂ C₂ : Type*} (Γ₁ : FiniteEtaleCorrespondence X₁ C₁)
    (Γ₂ : FiniteEtaleCorrespondence X₂ C₂) (r : ℕ) (x : X₁ × X₂) :
    (prodCorr Γ₁ Γ₂).frobX^[r] x = (Γ₁.frobX^[r] x.1, Γ₂.frobX^[r] x.2) := by
  induction r generalizing x with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

/-- Exact multiplicativity of twisted fixed-point counts under products of correspondences. -/
theorem card_fixedPoints_prodCorr {X₁ C₁ X₂ C₂ : Type*} [Fintype C₁] [Fintype C₂]
    [DecidableEq X₁] [DecidableEq X₂] (Γ₁ : FiniteEtaleCorrespondence X₁ C₁)
    (Γ₂ : FiniteEtaleCorrespondence X₂ C₂) (r : ℕ) :
    ((prodCorr Γ₁ Γ₂).fixedPoints r).card = (Γ₁.fixedPoints r).card * (Γ₂.fixedPoints r).card := by
  have heq : (prodCorr Γ₁ Γ₂).fixedPoints r = (Γ₁.fixedPoints r) ×ˢ (Γ₂.fixedPoints r) := by
    ext ⟨c₁, c₂⟩; simp only [FiniteEtaleCorrespondence.mem_fixedPoints_iff, Finset.mem_product]
    change (prodCorr Γ₁ Γ₂).frobX^[r] (Γ₁.tgt c₁, Γ₂.tgt c₂) = (Γ₁.src c₁, Γ₂.src c₂) ↔ _
    rw [prodCorr_frobX_pow, Prod.mk.injEq]
  rw [heq, Finset.card_product]

/-- A finite étale correspondence equipped with a commuting `J_b`-action on both `X` and `C`. -/
structure EquivariantCorr (J_b X C : Type*) [Group J_b] extends
    FiniteEtaleCorrespondence X C where
  /-- Left `J_b`-action on points `X`. -/
  actX : J_b →* Equiv.Perm X
  /-- Left `J_b`-action on correspondence points `C`. -/
  actC : J_b →* Equiv.Perm C
  /-- `J_b` commutes with Frobenius on `X`. -/
  actX_frobX : ∀ j x, actX j (frobX x) = frobX (actX j x)
  /-- `J_b` commutes with Frobenius on `C`. -/
  actC_frobC : ∀ j c, actC j (frobC c) = frobC (actC j c)
  /-- Source projection is `J_b`-equivariant. -/
  src_actC : ∀ j c, src (actC j c) = actX j (src c)
  /-- Target projection is `J_b`-equivariant. -/
  tgt_actC : ∀ j c, tgt (actC j c) = actX j (tgt c)

variable {J_b X₁ C₁ X₂ C₂ : Type*} [Group J_b]

/-- The finite set of $j$-twisted `r`-Frobenius fixed points
`{c : C | actX j (Γ.frobX^[r] (Γ.tgt c)) = Γ.src c}` of `Γ` under `actX`. -/
@[expose]
def twistedFixedPoints {X C : Type*} [Fintype C] [DecidableEq X]
    (Γ : FiniteEtaleCorrespondence X C) (actX : J_b →* Equiv.Perm X) (j : J_b) (r : ℕ) :
    Finset C :=
  Finset.univ.filter fun c : C ↦ actX j (Γ.frobX^[r] (Γ.tgt c)) = Γ.src c

/-- Membership characterization for `twistedFixedPoints`. -/
@[simp]
lemma mem_twistedFixedPoints_iff {X C : Type*} [Fintype C] [DecidableEq X]
    (Γ : FiniteEtaleCorrespondence X C) (actX : J_b →* Equiv.Perm X) (j : J_b) (r : ℕ) (c : C) :
    c ∈ twistedFixedPoints Γ actX j r ↔ actX j (Γ.frobX^[r] (Γ.tgt c)) = Γ.src c := by
  simp [twistedFixedPoints]

/-- Diagonal `J_b`-orbit equivalence relation `(x₁, x₂) ~ (j • x₁, j • x₂)` on `X₁ × X₂`. -/
@[expose]
def diagOrbitSetoid (act₁ : J_b →* Equiv.Perm X₁) (act₂ : J_b →* Equiv.Perm X₂) :
    Setoid (X₁ × X₂) where
  r p q := ∃ j : J_b, act₁ j p.1 = q.1 ∧ act₂ j p.2 = q.2
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp, by simp⟩
      symm := fun ⟨j, h₁, h₂⟩ ↦ ⟨j⁻¹, by simp [← h₁], by simp [← h₂]⟩
      trans := fun ⟨j₁, h₁₁, h₁₂⟩ ⟨j₂, h₂₁, h₂₂⟩ ↦
        ⟨j₂ * j₁, by rw [map_mul, Equiv.Perm.mul_apply, h₁₁, h₂₁],
          by rw [map_mul, Equiv.Perm.mul_apply, h₁₂, h₂₂]⟩ }

/-- Diagonal $J_b$-quotient correspondence `(E₁ × E₂) / J_b`. -/
@[expose]
def mantovanQuotientCorr (E₁ : EquivariantCorr J_b X₁ C₁) (E₂ : EquivariantCorr J_b X₂ C₂) :
    FiniteEtaleCorrespondence (Quotient (diagOrbitSetoid E₁.actX E₂.actX))
      (Quotient (diagOrbitSetoid E₁.actC E₂.actC)) where
  frobX :=
    { toFun := Quotient.lift (fun p ↦ ⟦(E₁.frobX p.1, E₂.frobX p.2)⟧) fun _ _ ⟨j, h₁, h₂⟩ ↦
        Quotient.sound ⟨j, by rw [E₁.actX_frobX, h₁], by rw [E₂.actX_frobX, h₂]⟩
      invFun := Quotient.lift (fun p ↦ ⟦(E₁.frobX.symm p.1, E₂.frobX.symm p.2)⟧)
        fun _ _ ⟨j, h₁, h₂⟩ ↦ Quotient.sound ⟨j,
          E₁.frobX.injective (by simp [← E₁.actX_frobX, h₁]),
          E₂.frobX.injective (by simp [← E₂.actX_frobX, h₂])⟩
      left_inv := Quotient.ind fun _ ↦ by simp
      right_inv := Quotient.ind fun _ ↦ by simp }
  frobC :=
    { toFun := Quotient.lift (fun c ↦ ⟦(E₁.frobC c.1, E₂.frobC c.2)⟧) fun _ _ ⟨j, h₁, h₂⟩ ↦
        Quotient.sound ⟨j, by rw [E₁.actC_frobC, h₁], by rw [E₂.actC_frobC, h₂]⟩
      invFun := Quotient.lift (fun c ↦ ⟦(E₁.frobC.symm c.1, E₂.frobC.symm c.2)⟧)
        fun _ _ ⟨j, h₁, h₂⟩ ↦ Quotient.sound ⟨j,
          E₁.frobC.injective (by simp [← E₁.actC_frobC, h₁]),
          E₂.frobC.injective (by simp [← E₂.actC_frobC, h₂])⟩
      left_inv := Quotient.ind fun _ ↦ by simp
      right_inv := Quotient.ind fun _ ↦ by simp }
  src := Quotient.lift (fun c ↦ ⟦(E₁.src c.1, E₂.src c.2)⟧) fun _ _ ⟨j, h₁, h₂⟩ ↦
    Quotient.sound ⟨j, by rw [← E₁.src_actC, h₁], by rw [← E₂.src_actC, h₂]⟩
  tgt := Quotient.lift (fun c ↦ ⟦(E₁.tgt c.1, E₂.tgt c.2)⟧) fun _ _ ⟨j, h₁, h₂⟩ ↦
    Quotient.sound ⟨j, by rw [← E₁.tgt_actC, h₁], by rw [← E₂.tgt_actC, h₂]⟩
  src_frob := Quotient.ind fun c ↦ by
    change ⟦(E₁.src (E₁.frobC c.1), E₂.src (E₂.frobC c.2))⟧ =
      ⟦(E₁.frobX (E₁.src c.1), E₂.frobX (E₂.src c.2))⟧; rw [E₁.src_frob, E₂.src_frob]
  tgt_frob := Quotient.ind fun c ↦ by
    change ⟦(E₁.tgt (E₁.frobC c.1), E₂.tgt (E₂.frobC c.2))⟧ =
      ⟦(E₁.frobX (E₁.tgt c.1), E₂.frobX (E₂.tgt c.2))⟧; rw [E₁.tgt_frob, E₂.tgt_frob]

private lemma mantovanQuotientCorr_frobX_pow (E₁ : EquivariantCorr J_b X₁ C₁)
    (E₂ : EquivariantCorr J_b X₂ C₂) (r : ℕ) (p : X₁ × X₂) :
    (mantovanQuotientCorr E₁ E₂).frobX^[r] (⟦p⟧ : Quotient (diagOrbitSetoid E₁.actX E₂.actX)) =
      ⟦(E₁.frobX^[r] p.1, E₂.frobX^[r] p.2)⟧ := by
  induction r generalizing p with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (E₁.frobX p.1, E₂.frobX p.2)

/-- **Integral Mantovan geometric quotient fixed-point identity**: when the diagonal `J_b`-action on
`X₁ × X₂` is free,
`|Fix_r((E₁ × E₂)/J_b)| · |J_b| = ∑_{j ∈ J_b} |Fix_{r,j}(E₁)| · |Fix_{r,j}(E₂)|`. -/
theorem card_fixedPoints_mantovanQuotientCorr_mul [Finite J_b] [Fintype C₁] [Fintype C₂]
    [DecidableEq X₁] [DecidableEq X₂] (E₁ : EquivariantCorr J_b X₁ C₁)
    (E₂ : EquivariantCorr J_b X₂ C₂)
    (hfree : ∀ (j : J_b) (x₁ : X₁) (x₂ : X₂), E₁.actX j x₁ = x₁ → E₂.actX j x₂ = x₂ → j = 1)
    (r : ℕ) :
    let _ : Fintype J_b := Fintype.ofFinite J_b
    let _ : Fintype (Quotient (diagOrbitSetoid E₁.actC E₂.actC)) := Fintype.ofFinite _
    let _ : DecidableEq (Quotient (diagOrbitSetoid E₁.actX E₂.actX)) := Classical.decEq _
    ((mantovanQuotientCorr E₁ E₂).fixedPoints r).card * Nat.card J_b =
      ∑ j : J_b, (twistedFixedPoints E₁.toFiniteEtaleCorrespondence E₁.actX j r).card *
        (twistedFixedPoints E₂.toFiniteEtaleCorrespondence E₂.actX j r).card := by
  intro _ _ _; classical
  let Γq := mantovanQuotientCorr E₁ E₂
  let mkC : C₁ × C₂ → Quotient (diagOrbitSetoid E₁.actC E₂.actC) := Quotient.mk _
  let preFix : Finset (C₁ × C₂) := Finset.univ.filter fun c ↦ mkC c ∈ Γq.fixedPoints r
  have hpre_eq_mul : preFix.card = (Γq.fixedPoints r).card * Nat.card J_b := by
    rw [Finset.card_eq_sum_card_fiberwise (f := mkC) (s := preFix) (t := Γq.fixedPoints r)
      (fun _ hc ↦ (Finset.mem_filter.mp hc).2)]
    have hfib (q : Quotient (diagOrbitSetoid E₁.actC E₂.actC)) (hq : q ∈ Γq.fixedPoints r) :
        (preFix.filter fun c ↦ mkC c = q).card = Nat.card J_b := by
      rw [Nat.card_eq_fintype_card]; symm
      refine Finset.card_bij (fun (j : J_b) _ ↦ (E₁.actC j q.out.1, E₂.actC j q.out.2))
        (fun j _ ↦ by
          have hmk : mkC (E₁.actC j q.out.1, E₂.actC j q.out.2) = q :=
            (Quotient.sound (s := diagOrbitSetoid E₁.actC E₂.actC)
              ⟨j⁻¹, by simp, by simp⟩).trans (Quotient.out_eq q)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hmk]⟩,
            hmk⟩)
        (fun j₁ _ j₂ _ heq ↦ by
          have h1c : E₁.actC j₁ q.out.1 = E₁.actC j₂ q.out.1 := congrArg Prod.fst heq
          have h2c : E₂.actC j₁ q.out.2 = E₂.actC j₂ q.out.2 := congrArg Prod.snd heq
          exact (inv_mul_eq_one.mp (hfree (j₂⁻¹ * j₁) (E₁.src q.out.1) (E₂.src q.out.2)
            (by rw [map_mul, Equiv.Perm.mul_apply, ← E₁.src_actC, h1c, E₁.src_actC]; simp)
            (by rw [map_mul, Equiv.Perm.mul_apply, ← E₂.src_actC, h2c, E₂.src_actC]; simp))).symm)
        (fun _ hc ↦ by
          obtain ⟨j, h₁, h₂⟩ := Quotient.exact
            ((Quotient.out_eq q).trans (Finset.mem_filter.mp hc).2.symm)
          exact ⟨j, Finset.mem_univ _, Prod.ext h₁ h₂⟩)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hpre_eq_union : preFix = Finset.univ.biUnion fun j : J_b ↦
      (twistedFixedPoints E₁.toFiniteEtaleCorrespondence E₁.actX j r) ×ˢ
        (twistedFixedPoints E₂.toFiniteEtaleCorrespondence E₂.actX j r) := by
    ext ⟨c₁, c₂⟩
    simp only [preFix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, twistedFixedPoints, FiniteEtaleCorrespondence.mem_fixedPoints_iff]
    change Γq.frobX^[r] (⟦(E₁.tgt c₁, E₂.tgt c₂)⟧ : Quotient (diagOrbitSetoid E₁.actX E₂.actX)) =
        ⟦(E₁.src c₁, E₂.src c₂)⟧ ↔ _
    rw [mantovanQuotientCorr_frobX_pow, Quotient.eq]; rfl
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset J_b) fun j : J_b ↦
      (twistedFixedPoints E₁.toFiniteEtaleCorrespondence E₁.actX j r) ×ˢ
        (twistedFixedPoints E₂.toFiniteEtaleCorrespondence E₂.actX j r) := fun j₁ _ j₂ _ hne ↦
    Finset.disjoint_left.mpr fun ⟨c₁, c₂⟩ h₁ h₂ ↦ hne <| by
      simp only [Finset.mem_product, twistedFixedPoints, Finset.mem_filter, Finset.mem_univ,
        true_and] at h₁ h₂
      exact (inv_mul_eq_one.mp (hfree (j₂⁻¹ * j₁) (E₁.frobX^[r] (E₁.tgt c₁))
        (E₂.frobX^[r] (E₂.tgt c₂))
        (by rw [map_mul, Equiv.Perm.mul_apply, h₁.1, ← h₂.1]; simp)
        (by rw [map_mul, Equiv.Perm.mul_apply, h₁.2, ← h₂.2]; simp))).symm
  rw [← hpre_eq_mul, hpre_eq_union, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _

/-- **Characteristic-zero geometric Mantovan fixed-point formula**: in any `[Field K] [CharZero K]`,
`(|Fix_r((E₁ × E₂)/J_b)| : K) = |J_b|⁻¹ · ∑_{j ∈ J_b} |Fix_{r,j}(E₁)| · |Fix_{r,j}(E₂)|`. -/
theorem card_fixedPoints_mantovanQuotientCorr (K : Type*) [Field K] [CharZero K] [Finite J_b]
    [Fintype C₁] [Fintype C₂] [DecidableEq X₁] [DecidableEq X₂] (E₁ : EquivariantCorr J_b X₁ C₁)
    (E₂ : EquivariantCorr J_b X₂ C₂)
    (hfree : ∀ (j : J_b) (x₁ : X₁) (x₂ : X₂), E₁.actX j x₁ = x₁ → E₂.actX j x₂ = x₂ → j = 1)
    (r : ℕ) :
    let _ : Fintype J_b := Fintype.ofFinite J_b
    let _ : Fintype (Quotient (diagOrbitSetoid E₁.actC E₂.actC)) := Fintype.ofFinite _
    let _ : DecidableEq (Quotient (diagOrbitSetoid E₁.actX E₂.actX)) := Classical.decEq _
    (((mantovanQuotientCorr E₁ E₂).fixedPoints r).card : K) =
      (Nat.card J_b : K)⁻¹ * ∑ j : J_b,
        ((twistedFixedPoints E₁.toFiniteEtaleCorrespondence E₁.actX j r).card : K) *
          ((twistedFixedPoints E₂.toFiniteEtaleCorrespondence E₂.actX j r).card : K) := by
  intro _ _ _
  have hcast : (((mantovanQuotientCorr E₁ E₂).fixedPoints r).card : K) * (Nat.card J_b : K) =
      ∑ j : J_b, ((twistedFixedPoints E₁.toFiniteEtaleCorrespondence E₁.actX j r).card : K) *
        ((twistedFixedPoints E₂.toFiniteEtaleCorrespondence E₂.actX j r).card : K) := by
    exact_mod_cast card_fixedPoints_mantovanQuotientCorr_mul E₁ E₂ hfree r
  rw [← hcast, mul_comm (((mantovanQuotientCorr E₁ E₂).fixedPoints r).card : K), ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
end ProductCorrespondences
/-! ## Section 4: Non-degenerate finite $J_b$-witness verification -/
section ConcreteWitness
private def z2SignHom : Multiplicative (ZMod 2) →* Module.End ℚ ℚ where
  toFun j := if Multiplicative.toAdd j = 0 then (1 : Module.End ℚ ℚ) else -(1 : Module.End ℚ ℚ)
  map_one' := by simp
  map_mul' a b := by
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
    ext; rcases hcases (Multiplicative.toAdd a) with ha | ha <;>
      rcases hcases (Multiplicative.toAdd b) with hb | hb <;> simp [toAdd_mul, ha, hb, h11]
private example :
    let ρ : Fin 1 → Multiplicative (ZMod 2) →* Module.End ℚ ℚ := fun _ ↦ z2SignHom
    let frobM : Fin 1 → Module.End ℚ ℚ := fun _ ↦ (2 : ℚ) • 1
    let A_I : GradedHeckeFrobAction ℚ ℚ 0 (fun _ ↦ ℚ) :=
      ⟨fun _ ↦ Algebra.lsmul ℚ ℚ ℚ, fun _ ↦ (3 : ℚ) • 1,
        fun _ _ ↦ by rw [commute_iff_eq]; ext; simp⟩
    gradedAltTrace (mantovanProductAction ℚ ρ frobM
      (fun _ j ↦ by rw [commute_iff_eq]; ext; exact map_smul (z2SignHom j) (2 : ℚ) (1 : ℚ)) A_I ρ
      (fun _ j T ↦ by rw [commute_iff_eq]; ext; exact map_smul (z2SignHom j) T (1 : ℚ))
      (fun _ j ↦ by rw [commute_iff_eq]; ext; exact map_smul (z2SignHom j) (3 : ℚ) (1 : ℚ)))
      (1 : ℚ) 1 = (6 : ℚ) := by
  intro ρ frobM A_I; rw [alternatingTrace_mantovanProduct_eq_avg_jb]
  have htr1 : LinearMap.trace ℚ ℚ (1 : Module.End ℚ ℚ) = 1 := by
    rw [LinearMap.trace_eq_matrix_trace ℚ (Module.Basis.singleton Unit ℚ)]; simp
  have htr_smul (c : ℚ) : LinearMap.trace ℚ ℚ (c • (1 : Module.End ℚ ℚ)) = c := by
    rw [map_smul, htr1, smul_eq_mul, mul_one]
  have hcard : (Nat.card (Multiplicative (ZMod 2)) : ℚ) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]; norm_num
  have hsum : (∑ x : ZMod 2, rzAltTrace ℚ ρ frobM (Multiplicative.ofAdd x) 1 *
      igusaTwistedAltTrace ℚ A_I ρ (Multiplicative.ofAdd x) 1 1) = 12 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [rzAltTrace, igusaTwistedAltTrace, A_I, ρ, frobM, z2SignHom, one_mul, pow_one,
      map_one]; norm_num [htr_smul, ← neg_smul]
  have hsum' : (let _ : Fintype (Multiplicative (ZMod 2)) := Fintype.ofFinite _
      ∑ j : Multiplicative (ZMod 2),
        rzAltTrace ℚ ρ frobM j 1 * igusaTwistedAltTrace ℚ A_I ρ j 1 1) = 12 := by
    let _ : Fintype (Multiplicative (ZMod 2)) := Fintype.ofFinite _
    rw [Fintype.sum_equiv Multiplicative.toAdd _ _ (fun _ ↦ rfl)]; exact hsum
  rw [hcard, hsum']; norm_num

end ConcreteWitness

end PaperLib.Transfer.MantovanProductFormula

end
