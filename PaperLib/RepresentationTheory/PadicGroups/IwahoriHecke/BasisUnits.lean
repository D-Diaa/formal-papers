module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.Defs

import Mathlib.Tactic.Ring

/-!
# Iwahori–Matsumoto Basis Consequences, Descent Multiplication, and Invertibility

This module establishes the standalone reflection-step and reduced-word properties of
`PadicGroups.iwahoriLength` on `PadicGroups.ExtendedAffineWeyl n` and derives the fundamental
algebraic consequences of `PadicGroups.IwahoriMatsumotoBasis`:

1. **Standalone length and descent properties**: shift invariance
   `heckePres_iwahoriLength_omega_mul` and `heckePres_iwahoriLength_mul_omega`, length-zero
   characterization `heckePres_iwahoriLength_eq_zero_iff`, reflection lengths
   `heckePres_iwahoriLength_simple` and `heckePres_iwahoriLength_affine`, inversion symmetry
   `heckePres_iwahoriLength_inv`, submultiplicativity `heckePres_iwahoriLength_mul_le`, and
   reflection step dichotomies and descent existence.
2. **Quadratic, shift, and descent formulas on `IwahoriMatsumotoBasis`**: quadratic expansions
   `IwahoriMatsumotoBasis.basis_simpleFiniteRefl_sq` and
   `IwahoriMatsumotoBasis.basis_affineRefl_sq`, shift multiplicativity and the unconditional unit
   `PadicGroups.iwahoriBasisOmegaUnit` (valid for arbitrary `q ∈ R`), and the simple-reflection
   descent multiplication formulas `PadicGroups.iwahoriBasis_simpleFiniteRefl_mul_of_descent` and
   `PadicGroups.iwahoriBasis_affineRefl_mul_of_descent`.
3. **Invertibility of all basis elements when `q ∈ Rˣ`**: explicit reflection units
   `PadicGroups.iwahoriBasisSimpleUnit` and `PadicGroups.iwahoriBasisAffineUnit` with inverse
   `q⁻¹ T_s - (1 - q⁻¹) 1`, deduced invertibility `PadicGroups.iwahoriBasisUnit` of every basis
   element `T_w`, and the rank-one basis witness `PadicGroups.rankOneIwahoriBasis` for arbitrary
   `q ∈ R`.

## Main declarations

* `PadicGroups.IwahoriMatsumotoBasis.basis_simpleFiniteRefl_sq`,
  `PadicGroups.IwahoriMatsumotoBasis.basis_affineRefl_sq`
* `PadicGroups.iwahoriBasis_omegaShift_mul`, `PadicGroups.iwahoriBasis_mul_omegaShift`,
  `PadicGroups.iwahoriBasisOmegaUnit`
* `PadicGroups.iwahoriBasis_eq_simpleFiniteRefl_mul_of_descent`,
  `PadicGroups.iwahoriBasis_simpleFiniteRefl_mul_of_descent`,
  `PadicGroups.iwahoriBasis_eq_affineRefl_mul_of_descent`,
  `PadicGroups.iwahoriBasis_affineRefl_mul_of_descent`
* `PadicGroups.iwahoriBasisSimpleUnit`, `PadicGroups.iwahoriBasisAffineUnit`,
  `PadicGroups.isUnit_iwahoriBasis`, `PadicGroups.iwahoriBasisUnit`,
  `PadicGroups.rankOneIwahoriBasis`

## References

* N. Iwahori and H. Matsumoto (1965), *On some Bruhat decomposition and the structure of the
  Hecke rings of p-adic Chevalley groups*, Publ. Math. IHES 25, 5–48.
* N. Chriss and V. Ginzburg (1997), *Representation Theory and Complex Geometry*, Birkhäuser,
  Chapter 7.
-/

@[expose] public section

namespace PadicGroups

/-! ### 1. Standalone Affine Evaluation and Iwahori–Matsumoto Length Theory -/

section LengthTheory

private lemma iwahoriPairLength_eq {n : ℕ} (w : ExtendedAffineWeyl n) (a b : Fin n) :
    iwahoriPairLength w a b =
      if w.perm a < w.perm b then (w.coweight (w.perm a) - w.coweight (w.perm b)).natAbs
      else (w.coweight (w.perm b) - w.coweight (w.perm a) + 1).natAbs := rfl

private lemma iwahoriLength_eq_sum {n : ℕ} (w : ExtendedAffineWeyl n) :
    iwahoriLength w = ∑ p ∈ upperPairs n, iwahoriPairLength w p.1 p.2 := rfl

private lemma simpleFiniteRefl_coweight {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleFiniteRefl i hi).coweight = 0 := rfl

private lemma simpleFiniteRefl_perm {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleFiniteRefl i hi).perm = Equiv.swap i ⟨i.val + 1, hi⟩ := rfl

private lemma affineRefl_coweight_apply {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    (affineRefl n hn).coweight k =
      if k.val = 0 then -1 else if k.val = n - 1 then 1 else 0 := rfl

private lemma affineRefl_perm {n : ℕ} (hn : 2 ≤ n) :
    (affineRefl n hn).perm = Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := rfl

private lemma omegaShift_coweight_apply (n : ℕ) [NeZero n] (k : Fin n) :
    (omegaShift n).coweight k = if k.val = n - 1 then 1 else 0 := rfl

private lemma omegaShift_perm (n : ℕ) [NeZero n] :
    (omegaShift n).perm = omegaPerm n := rfl

private lemma perm_inv_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : σ⁻¹ (σ x) = x := by
  simp

private lemma perm_self_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : σ (σ⁻¹ x) = x := by
  simp

private lemma int_mul_eq_zero_of_lt {n : ℕ} {x y : Fin n} {m : ℤ}
    (h : (x.val : ℤ) - (y.val : ℤ) = (n : ℤ) * m) : m = 0 ∧ x = y := by
  have hx : (x.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr x.isLt
  have hy : (y.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr y.isLt
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  have hm0 : m = 0 := by
    by_contra hm
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · have hmul : (n : ℤ) * m ≤ -(n : ℤ) := by nlinarith [show m ≤ -1 by omega]
      omega
    · have hmul : (n : ℤ) ≤ (n : ℤ) * m := by nlinarith [show 1 ≤ m by omega]
      omega
  refine ⟨hm0, Fin.ext ?_⟩
  rw [hm0, mul_zero] at h
  omega

private def affineEval {n : ℕ} (w : ExtendedAffineWeyl n) (a : Fin n) : ℤ :=
  ((w.perm a).val : ℤ) - (n : ℤ) * w.coweight (w.perm a)

private lemma affineEval_one {n : ℕ} (a : Fin n) :
    affineEval (1 : ExtendedAffineWeyl n) a = (a.val : ℤ) := by
  simp [affineEval]

private lemma affineEval_mul {n : ℕ} (w₁ w₂ : ExtendedAffineWeyl n) (a : Fin n) :
    affineEval (w₁ * w₂) a =
      affineEval w₁ (w₂.perm a) + affineEval w₂ a - ((w₂.perm a).val : ℤ) := by
  dsimp only [affineEval]
  rw [ExtendedAffineWeyl.mul_perm, Equiv.Perm.mul_apply, ExtendedAffineWeyl.mul_coweight,
    Pi.add_apply, coweightPermAct_apply, perm_inv_self]
  ring

private lemma affineEval_sub_mod_ne_zero {n : ℕ} (w : ExtendedAffineWeyl n)
    {a b : Fin n} (hab : a ≠ b) : (affineEval w b - affineEval w a) % (n : ℤ) ≠ 0 := by
  intro hmod
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod
  dsimp only [affineEval] at hk
  have hdiff : ((w.perm b).val : ℤ) - ((w.perm a).val : ℤ) =
      (n : ℤ) * (k + w.coweight (w.perm b) - w.coweight (w.perm a)) := by linear_combination hk
  exact hab (w.perm.injective (int_mul_eq_zero_of_lt hdiff).2.symm)

private lemma ext_of_affineEval {n : ℕ} [NeZero n] {w₁ w₂ : ExtendedAffineWeyl n}
    (h : ∀ a : Fin n, affineEval w₁ a = affineEval w₂ a) : w₁ = w₂ := by
  have hperm_eq : w₁.perm = w₂.perm := Equiv.ext fun a ↦ by
    have ha := h a
    dsimp only [affineEval] at ha
    have hdiff : ((w₁.perm a).val : ℤ) - ((w₂.perm a).val : ℤ) =
        (n : ℤ) * (w₁.coweight (w₁.perm a) - w₂.coweight (w₂.perm a)) := by linear_combination ha
    exact (int_mul_eq_zero_of_lt hdiff).2
  ext k
  · have ha := h (w₁.perm⁻¹ k)
    dsimp only [affineEval] at ha
    have ha1 : w₁.perm (w₁.perm⁻¹ k) = k := perm_self_inv w₁.perm k
    have ha2 : w₂.perm (w₁.perm⁻¹ k) = k := by rw [← hperm_eq, ha1]
    rw [ha1, ha2] at ha
    have hn_pos : (0 : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr (NeZero.pos n)
    nlinarith
  · rw [hperm_eq]

private lemma iwahoriPairLength_eq_ediv_natAbs {n : ℕ} [NeZero n] (w : ExtendedAffineWeyl n)
    {a b : Fin n} (hab : a < b) :
    iwahoriPairLength w a b = ((affineEval w b - affineEval w a) / (n : ℤ)).natAbs := by
  have hn_pos : (0 : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr (NeZero.pos n)
  have hn_ne : (n : ℤ) ≠ 0 := ne_of_gt hn_pos
  have hp_ne : w.perm a ≠ w.perm b := fun h ↦ (ne_of_lt hab) (w.perm.injective h)
  have hpa_lt : ((w.perm a).val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr (w.perm a).isLt
  have hpb_lt : ((w.perm b).val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr (w.perm b).isLt
  rw [iwahoriPairLength_eq]
  split_ifs with hlt
  · have hlt_v : ((w.perm a).val : ℤ) < ((w.perm b).val : ℤ) := Int.ofNat_lt.mpr hlt
    set r : ℤ := ((w.perm b).val : ℤ) - ((w.perm a).val : ℤ)
    set q : ℤ := w.coweight (w.perm a) - w.coweight (w.perm b)
    have hrew : affineEval w b - affineEval w a = r + q * (n : ℤ) := by
      dsimp only [affineEval, r, q]
      ring
    rw [hrew, Int.add_mul_ediv_right r q hn_ne,
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  · have hp_ne_v : (w.perm a).val ≠ (w.perm b).val := fun h ↦ hp_ne (Fin.ext h)
    have hgt_v : ((w.perm b).val : ℤ) < ((w.perm a).val : ℤ) := by
      have hnot : ¬ (w.perm a).val < (w.perm b).val := hlt
      omega
    set r : ℤ := (n : ℤ) + ((w.perm b).val : ℤ) - ((w.perm a).val : ℤ)
    set q : ℤ := w.coweight (w.perm a) - w.coweight (w.perm b) - 1
    have hrew : affineEval w b - affineEval w a = r + q * (n : ℤ) := by
      dsimp only [affineEval, r, q]
      ring
    rw [hrew, Int.add_mul_ediv_right r q hn_ne,
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    have hq_neg : w.coweight (w.perm b) - w.coweight (w.perm a) + 1 = -q := by
      dsimp only [q]
      ring
    rw [hq_neg, Int.natAbs_neg]

private lemma omegaPerm_inv_val (n : ℕ) [NeZero n] (a : Fin n) :
    ((omegaPerm n)⁻¹ a).val = if a.val = n - 1 then 0 else a.val + 1 := by
  by_cases han : a.val = n - 1
  · have hinv : (omegaPerm n)⁻¹ a = ⟨0, NeZero.pos n⟩ := by
      apply (omegaPerm n).injective
      rw [perm_self_inv]
      ext
      rw [omegaPerm_apply_val_zero n rfl, han]
    rw [hinv]
    simp only [han, ↓reduceIte]
  · have hlt : a.val + 1 < n := by
      have ha := a.isLt
      omega
    have hinv : (omegaPerm n)⁻¹ a = ⟨a.val + 1, hlt⟩ := by
      apply (omegaPerm n).injective
      rw [perm_self_inv]
      ext
      have hne0 : (⟨a.val + 1, hlt⟩ : Fin n).val ≠ 0 := by simp
      rw [omegaPerm_apply_val_ne_zero n hne0]
      simp
    rw [hinv]
    simp only [han, ↓reduceIte]

private lemma affineEval_omegaShift (n : ℕ) [NeZero n] (a : Fin n) :
    affineEval (omegaShift n) a = (a.val : ℤ) - 1 := by
  dsimp only [affineEval]
  rw [omegaShift_perm, omegaShift_coweight_apply]
  by_cases ha0 : a.val = 0
  · simp only [omegaPerm_apply_val_zero n ha0, ↓reduceIte, ha0]
    have hn_pos : 0 < n := NeZero.pos n
    omega
  · have hne : a.val - 1 ≠ n - 1 := by
      have hlt : a.val < n := a.isLt
      omega
    simp only [omegaPerm_apply_val_ne_zero n ha0, hne, ↓reduceIte]
    omega

private lemma affineEval_omegaShift_mul (n : ℕ) [NeZero n] (w : ExtendedAffineWeyl n)
    (a : Fin n) : affineEval (omegaShift n * w) a = affineEval w a - 1 := by
  rw [affineEval_mul, affineEval_omegaShift]
  ring

private lemma affineEval_omegaShift_inv_mul (n : ℕ) [NeZero n] (w : ExtendedAffineWeyl n)
    (a : Fin n) : affineEval ((omegaShift n)⁻¹ * w) a = affineEval w a + 1 := by
  have h := affineEval_omegaShift_mul n ((omegaShift n)⁻¹ * w) a
  rw [mul_inv_cancel_left] at h
  omega

private lemma affineEval_omegaShift_inv (n : ℕ) [NeZero n] (a : Fin n) :
    affineEval (omegaShift n)⁻¹ a = (a.val : ℤ) + 1 := by
  simpa [affineEval_one] using affineEval_omegaShift_inv_mul n 1 a

private lemma affineEval_zpow_omegaShift_mul (n : ℕ) [NeZero n] (r : ℤ)
    (w : ExtendedAffineWeyl n) (a : Fin n) :
    affineEval ((omegaShift n) ^ r * w) a = affineEval w a - r := by
  induction r using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_one_add, mul_assoc, affineEval_omegaShift_mul, ih]
    ring
  | pred k ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, mul_assoc, affineEval_omegaShift_inv_mul, ih]
    ring

/-- Left multiplication by `omegaShift n` preserves `iwahoriLength`. -/
theorem heckePres_iwahoriLength_omega_mul {n : ℕ} [NeZero n] (w : ExtendedAffineWeyl n) :
    iwahoriLength (omegaShift n * w) = iwahoriLength w := by
  rw [iwahoriLength_eq_sum, iwahoriLength_eq_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hab : p.1 < p.2 := mem_upperPairs_iff.mp hp
  rw [iwahoriPairLength_eq_ediv_natAbs _ hab, iwahoriPairLength_eq_ediv_natAbs _ hab,
    affineEval_omegaShift_mul, affineEval_omegaShift_mul, sub_sub_sub_cancel_right]

/-- Left multiplication by any integer power `(omegaShift n) ^ r` preserves `iwahoriLength`. -/
theorem heckePres_iwahoriLength_zpow_omega_mul {n : ℕ} [NeZero n] (r : ℤ)
    (w : ExtendedAffineWeyl n) :
    iwahoriLength ((omegaShift n) ^ r * w) = iwahoriLength w := by
  induction r using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_one_add, mul_assoc, heckePres_iwahoriLength_omega_mul, ih]
  | pred k ih =>
    have hstep := heckePres_iwahoriLength_omega_mul ((omegaShift n) ^ (-(k : ℤ) - 1) * w)
    have hcancel : omegaShift n * ((omegaShift n) ^ (-(k : ℤ) - 1) * w) =
        (omegaShift n) ^ (-(k : ℤ)) * w := by
      rw [← mul_assoc, ← zpow_one_add]
      congr 2
      omega
    rw [hcancel] at hstep
    exact hstep.symm.trans ih

private lemma ediv_neg_add_self_natAbs {D m : ℤ} (hm : 0 < m) (hrem : D % m ≠ 0) :
    (((-D) + m) / m).natAbs = (D / m).natAbs := by
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hdiv := Int.mul_ediv_add_emod D m
  have hmod_nonneg : 0 ≤ D % m := Int.emod_nonneg D hm_ne
  have hmod_lt : D % m < m := Int.emod_lt_of_pos D hm
  have hrew : (-D) + m = (m - D % m) + (-(D / m)) * m := by linear_combination hdiv
  rw [hrew, Int.add_mul_ediv_right _ _ hm_ne,
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add, Int.natAbs_neg]

private lemma affineEval_mul_omegaShift (n : ℕ) [NeZero n] (w : ExtendedAffineWeyl n)
    (a : Fin n) :
    affineEval (w * omegaShift n) a =
      if a.val = 0 then affineEval w ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ - (n : ℤ)
      else affineEval w ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.val 1) a.isLt⟩ := by
  rw [affineEval_mul, affineEval_omegaShift, omegaShift_perm]
  split_ifs with h0
  · have hp : omegaPerm n a = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
      Fin.ext (omegaPerm_apply_val_zero n h0)
    rw [hp]
    have hn_pos : 0 < n := NeZero.pos n
    simp only
    omega
  · have hp : omegaPerm n a =
        ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.val 1) a.isLt⟩ :=
      Fin.ext (omegaPerm_apply_val_ne_zero n h0)
    rw [hp]
    simp only
    omega

private def upperPairsOmegaFwd (n : ℕ) [NeZero n] (p : Fin n × Fin n) : Fin n × Fin n :=
  if p.1.val = 0 then
    (⟨p.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) p.2.isLt⟩,
      ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
  else
    (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) p.1.isLt⟩,
      ⟨p.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) p.2.isLt⟩)

/-- Right multiplication by `omegaShift n` preserves `iwahoriLength`. -/
theorem heckePres_iwahoriLength_mul_omega {n : ℕ} [NeZero n] (w : ExtendedAffineWeyl n) :
    iwahoriLength (w * omegaShift n) = iwahoriLength w := by
  rw [iwahoriLength_eq_sum, iwahoriLength_eq_sum]
  refine Finset.sum_bij (fun p _ ↦ upperPairsOmegaFwd n p) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    have hab : a.val < b.val := mem_upperPairs_iff.mp hp
    have hb_lt : b.val < n := b.isLt
    rw [mem_upperPairs_iff]
    dsimp only [upperPairsOmegaFwd]
    split_ifs with ha0
    · simp only [Fin.lt_def]
      omega
    · simp only [Fin.lt_def]
      omega
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    have hab₁ : a₁.val < b₁.val := mem_upperPairs_iff.mp hp₁
    have hab₂ : a₂.val < b₂.val := mem_upperPairs_iff.mp hp₂
    have hb₁_lt : b₁.val < n := b₁.isLt
    have hb₂_lt : b₂.val < n := b₂.isLt
    dsimp only [upperPairsOmegaFwd] at heq
    simp only [Prod.mk.injEq, Fin.ext_iff] at heq ⊢
    grind
  · rintro ⟨c, d⟩ hq
    have hcd : c.val < d.val := mem_upperPairs_iff.mp hq
    have hd_lt : d.val < n := d.isLt
    by_cases hd : d.val = n - 1
    · refine ⟨(⟨0, NeZero.pos n⟩, ⟨c.val + 1, by omega⟩), ?_, ?_⟩
      · rw [mem_upperPairs_iff, Fin.lt_def]
        simp only
        omega
      · dsimp only [upperPairsOmegaFwd]
        simp only [↓reduceIte]
        exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp [hd]))
    · refine ⟨(⟨c.val + 1, by omega⟩, ⟨d.val + 1, by omega⟩), ?_, ?_⟩
      · rw [mem_upperPairs_iff, Fin.lt_def]
        simp only
        omega
      · dsimp only [upperPairsOmegaFwd]
        have hne0 : c.val + 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
  · rintro ⟨a, b⟩ hp
    have hab : a < b := mem_upperPairs_iff.mp hp
    have hab_v : a.val < b.val := hab
    have hb_lt : b.val < n := b.isLt
    have hb0 : b.val ≠ 0 := by omega
    rw [iwahoriPairLength_eq_ediv_natAbs _ hab]
    dsimp only [upperPairsOmegaFwd]
    split_ifs with ha0
    · let b' : Fin n := ⟨b.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) b.isLt⟩
      let zn : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      have hb'lt : b' < zn := by
        rw [Fin.lt_def]
        change b.val - 1 < n - 1
        omega
      rw [iwahoriPairLength_eq_ediv_natAbs w hb'lt, affineEval_mul_omegaShift,
        affineEval_mul_omegaShift]
      simp only [ha0, hb0, ↓reduceIte]
      change (((affineEval w b' - (affineEval w zn - (n : ℤ))) / (n : ℤ)).natAbs) = _
      have hrew : affineEval w b' - (affineEval w zn - (n : ℤ)) =
          (-(affineEval w zn - affineEval w b')) + (n : ℤ) := by ring
      rw [hrew]
      exact ediv_neg_add_self_natAbs (Int.ofNat_lt.mpr (NeZero.pos n))
        (affineEval_sub_mod_ne_zero w (ne_of_lt hb'lt))
    · let a' : Fin n := ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) a.isLt⟩
      let b' : Fin n := ⟨b.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) b.isLt⟩
      have hab' : a' < b' := by
        rw [Fin.lt_def]
        change a.val - 1 < b.val - 1
        omega
      rw [iwahoriPairLength_eq_ediv_natAbs w hab', affineEval_mul_omegaShift,
        affineEval_mul_omegaShift]
      simp only [ha0, hb0, ↓reduceIte]
      rfl

/-- Right multiplication by any integer power `(omegaShift n) ^ r` preserves `iwahoriLength`. -/
theorem heckePres_iwahoriLength_mul_zpow_omega {n : ℕ} [NeZero n]
    (w : ExtendedAffineWeyl n) (r : ℤ) :
    iwahoriLength (w * (omegaShift n) ^ r) = iwahoriLength w := by
  induction r using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, ← mul_assoc, heckePres_iwahoriLength_mul_omega, ih]
  | pred k ih =>
    have hstep := heckePres_iwahoriLength_mul_omega (w * (omegaShift n) ^ (-(k : ℤ) - 1))
    have hcancel : w * (omegaShift n) ^ (-(k : ℤ) - 1) * omegaShift n =
        w * (omegaShift n) ^ (-(k : ℤ)) := by
      rw [mul_assoc, ← zpow_add_one]
      congr 2
      omega
    rw [hcancel] at hstep
    exact hstep.symm.trans ih

theorem heckePres_eq_one_of_zero (w : ExtendedAffineWeyl 0) : w = 1 := by
  ext i
  · exact Fin.elim0 i
  · exact Fin.elim0 i

theorem heckePres_iwahoriLength_of_le_one {n : ℕ} (hn : n ≤ 1) (w : ExtendedAffineWeyl n) :
    iwahoriLength w = 0 := by
  rw [iwahoriLength_eq_sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hab : p.1.val < p.2.val := mem_upperPairs_iff.mp hp
  have hlt : p.2.val < n := p.2.isLt
  omega

private lemma strictMono_fin_eq_val {n : ℕ} {f : Fin n → ℤ}
    (hbnd : ∀ x : Fin n, 0 ≤ f x ∧ f x < (n : ℤ)) (hmono : StrictMono f) (b : Fin n) :
    f b = (b.val : ℤ) := by
  have hlo : ∀ k : ℕ, (hk : k < n) → (k : ℤ) ≤ f ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => exact fun hk ↦ (hbnd ⟨0, hk⟩).1
    | succ k ih =>
      intro hk
      have hp := ih (by omega)
      have hlt : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hmono (by
        rw [Fin.lt_def]
        simp only
        omega)
      omega
  have hhi : ∀ d : ℕ, ∀ k : ℕ, (hk : k < n) → d = n - 1 - k → f ⟨k, hk⟩ ≤ (k : ℤ) := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have hb := (hbnd ⟨k, hk⟩).2
      omega
    | succ d ih =>
      intro k hk hd
      have hk1 : k + 1 < n := by omega
      have hnext := ih (k + 1) hk1 (by omega)
      have hlt : f ⟨k, hk⟩ < f ⟨k + 1, hk1⟩ := hmono (by
        rw [Fin.lt_def]
        simp only
        omega)
      omega
  exact le_antisymm (hhi (n - 1 - b.val) b.val b.isLt rfl) (hlo b.val b.isLt)

/-- For `n ≥ 1`, the length-zero elements of `ExtendedAffineWeyl n` are precisely the integer
powers of `omegaShift n`. -/
theorem heckePres_iwahoriLength_eq_zero_iff {n : ℕ} [NeZero n] (w : ExtendedAffineWeyl n) :
    iwahoriLength w = 0 ↔ ∃ r : ℤ, w = (omegaShift n) ^ r := by
  constructor
  · intro hlen
    let z0 : Fin n := ⟨0, NeZero.pos n⟩
    let m : ℤ := affineEval w z0
    let w' : ExtendedAffineWeyl n := (omegaShift n) ^ m * w
    have hw'_len : iwahoriLength w' = 0 := by rw [heckePres_iwahoriLength_zpow_omega_mul, hlen]
    have hw'_z0 : affineEval w' z0 = 0 := by
      dsimp only [w', m]
      rw [affineEval_zpow_omegaShift_mul, sub_self]
    have hsum_zero : ∀ p ∈ upperPairs n, iwahoriPairLength w' p.1 p.2 = 0 := by
      rw [iwahoriLength_eq_sum] at hw'_len
      exact Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _) |>.mp hw'_len
    have hn_pos : (0 : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr (NeZero.pos n)
    have hall_bounds : ∀ x : Fin n, 0 ≤ affineEval w' x ∧ affineEval w' x < (n : ℤ) := by
      intro x
      by_cases hx0 : x = z0
      · rw [hx0, hw'_z0]
        exact ⟨le_rfl, hn_pos⟩
      · have h0x : z0 < x := by
          rw [Fin.lt_def]
          have hne : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
          change 0 < x.val
          omega
        have hpx := hsum_zero (z0, x) (mem_upperPairs_iff.mpr h0x)
        rw [iwahoriPairLength_eq_ediv_natAbs w' h0x, hw'_z0, sub_zero,
          Int.natAbs_eq_zero] at hpx
        have hdx := Int.mul_ediv_add_emod (affineEval w' x) (n : ℤ)
        rw [hpx, mul_zero, zero_add] at hdx
        rw [← hdx]
        exact ⟨Int.emod_nonneg _ (ne_of_gt hn_pos), Int.emod_lt_of_pos _ hn_pos⟩
    have hmono : StrictMono (affineEval w') := by
      intro x y hxy
      have hpxy := hsum_zero (x, y) (mem_upperPairs_iff.mpr hxy)
      rw [iwahoriPairLength_eq_ediv_natAbs w' hxy, Int.natAbs_eq_zero] at hpxy
      have hdy := Int.mul_ediv_add_emod (affineEval w' y - affineEval w' x) (n : ℤ)
      rw [hpxy, mul_zero, zero_add] at hdy
      have hrem_ne := affineEval_sub_mod_ne_zero w' (ne_of_lt hxy)
      have hrem_nonneg := Int.emod_nonneg (affineEval w' y - affineEval w' x) (ne_of_gt hn_pos)
      change affineEval w' x < affineEval w' y
      omega
    have hw'_one : w' = 1 := ext_of_affineEval fun b ↦ by
      rw [affineEval_one]
      exact strictMono_fin_eq_val hall_bounds hmono b
    refine ⟨-m, ?_⟩
    have hmul : (omegaShift n) ^ (-m) * w' = w := by
      dsimp only [w']
      rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
    rw [← hmul, hw'_one, mul_one]
  · rintro ⟨r, rfl⟩
    simpa using heckePres_iwahoriLength_zpow_omega_mul r (1 : ExtendedAffineWeyl n)

private lemma affineEval_simpleFiniteRefl {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (a : Fin n) :
    affineEval (simpleFiniteRefl i hi) a = ((Equiv.swap i ⟨i.val + 1, hi⟩ a).val : ℤ) := by
  dsimp only [affineEval]
  rw [simpleFiniteRefl_perm, simpleFiniteRefl_coweight]
  simp

private lemma affineEval_mul_simpleFiniteRefl {n : ℕ} (w : ExtendedAffineWeyl n)
    (i : Fin n) (hi : i.val + 1 < n) (a : Fin n) :
    affineEval (w * simpleFiniteRefl i hi) a = affineEval w (Equiv.swap i ⟨i.val + 1, hi⟩ a) := by
  rw [affineEval_mul, affineEval_simpleFiniteRefl, simpleFiniteRefl_perm]
  ring

private lemma swap_adj_lt_iff {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    {a b : Fin n} (hne : (a, b) ≠ (i, ⟨i.val + 1, hi⟩)) (hab : a < b) :
    Equiv.swap i ⟨i.val + 1, hi⟩ a < Equiv.swap i ⟨i.val + 1, hi⟩ b := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  change Equiv.swap i j a < Equiv.swap i j b
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def, Fin.lt_def]
  simp only [j, Fin.ext_iff] at hne ⊢
  have hab_v : a.val < b.val := hab
  grind

private lemma ediv_neg_natAbs_of_pos {D m : ℤ} (hm : 0 < m) (hrem : D % m ≠ 0) (hpos : 0 < D) :
    ((-D) / m).natAbs = (D / m).natAbs + 1 := by
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hdiv := Int.mul_ediv_add_emod D m
  have hmod_nonneg : 0 ≤ D % m := Int.emod_nonneg D hm_ne
  have hmod_lt : D % m < m := Int.emod_lt_of_pos D hm
  have hq_nonneg : 0 ≤ D / m := by
    by_contra hlt
    nlinarith [show D / m ≤ -1 by omega]
  have hrew : -D = (m - D % m) + (-(D / m) - 1) * m := by linear_combination hdiv
  rw [hrew, Int.add_mul_ediv_right _ _ hm_ne,
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  omega

private lemma iwahoriLength_mul_simpleFiniteRefl_erase_eq {n : ℕ} [NeZero n]
    (w : ExtendedAffineWeyl n) (i : Fin n) (hi : i.val + 1 < n) :
    ∑ p ∈ (upperPairs n).erase (i, ⟨i.val + 1, hi⟩),
        iwahoriPairLength (w * simpleFiniteRefl i hi) p.1 p.2 =
      ∑ p ∈ (upperPairs n).erase (i, ⟨i.val + 1, hi⟩),
        iwahoriPairLength w p.1 p.2 := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  let τ : Equiv.Perm (Fin n) := Equiv.swap i j
  refine Finset.sum_equiv (Equiv.prodCongr τ τ) ?_ ?_
  · rintro ⟨a, b⟩
    have hmap : ∀ c d : Fin n, (c, d) ∈ (upperPairs n).erase (i, j) →
        (τ c, τ d) ∈ (upperPairs n).erase (i, j) := by
      intro c d hp
      have hne : (c, d) ≠ (i, j) := (Finset.mem_erase.mp hp).1
      have hcd : c < d := mem_upperPairs_iff.mp (Finset.mem_erase.mp hp).2
      rw [Finset.mem_erase, mem_upperPairs_iff]
      refine ⟨?_, swap_adj_lt_iff i hi hne hcd⟩
      intro heq
      rw [Prod.mk.injEq] at heq
      have hc : c = j := by simpa [τ] using congrArg τ heq.1
      have hd : d = i := by
        have h2 := congrArg τ heq.2
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h2
        exact h2
      rw [hc, hd, Fin.lt_def] at hcd
      simp only [j] at hcd
      omega
    exact ⟨hmap a b, fun h ↦ by simpa [τ] using hmap (τ a) (τ b) h⟩
  · rintro ⟨a, b⟩ hp
    have hne : (a, b) ≠ (i, j) := (Finset.mem_erase.mp hp).1
    have hab : a < b := mem_upperPairs_iff.mp (Finset.mem_erase.mp hp).2
    have hτab : τ a < τ b := swap_adj_lt_iff i hi hne hab
    change iwahoriPairLength (w * simpleFiniteRefl i hi) a b = iwahoriPairLength w (τ a) (τ b)
    rw [iwahoriPairLength_eq_ediv_natAbs _ hab, iwahoriPairLength_eq_ediv_natAbs _ hτab,
      affineEval_mul_simpleFiniteRefl, affineEval_mul_simpleFiniteRefl]

private lemma iwahoriLength_mul_simpleFiniteRefl_of_lt {n : ℕ} (w : ExtendedAffineWeyl n)
    (i : Fin n) (hi : i.val + 1 < n) (hlt : affineEval w i < affineEval w ⟨i.val + 1, hi⟩) :
    iwahoriLength (w * simpleFiniteRefl i hi) = iwahoriLength w + 1 := by
  have hn_ne : NeZero n := ⟨by omega⟩
  let j : Fin n := ⟨i.val + 1, hi⟩
  have hij : i < j := by
    rw [Fin.lt_def]
    simp only [j]
    omega
  have hmem : (i, j) ∈ upperPairs n := mem_upperPairs_iff.mpr hij
  rw [iwahoriLength_eq_sum, iwahoriLength_eq_sum,
    ← Finset.sum_erase_add (upperPairs n) _ hmem,
    ← Finset.sum_erase_add (upperPairs n) _ hmem]
  have herase := iwahoriLength_mul_simpleFiniteRefl_erase_eq w i hi
  change ∑ p ∈ (upperPairs n).erase (i, j),
      iwahoriPairLength (w * simpleFiniteRefl i hi) p.1 p.2 =
    ∑ p ∈ (upperPairs n).erase (i, j), iwahoriPairLength w p.1 p.2 at herase
  rw [herase, iwahoriPairLength_eq_ediv_natAbs _ hij, iwahoriPairLength_eq_ediv_natAbs _ hij,
    affineEval_mul_simpleFiniteRefl, affineEval_mul_simpleFiniteRefl]
  change ∑ p ∈ (upperPairs n).erase (i, j), iwahoriPairLength w p.1 p.2 +
      ((affineEval w (Equiv.swap i j j) - affineEval w (Equiv.swap i j i)) / (n : ℤ)).natAbs =
    (∑ p ∈ (upperPairs n).erase (i, j), iwahoriPairLength w p.1 p.2 +
      ((affineEval w j - affineEval w i) / (n : ℤ)).natAbs) + 1
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right, ← neg_sub (affineEval w j) (affineEval w i),
    ediv_neg_natAbs_of_pos (Int.ofNat_lt.mpr (NeZero.pos n))
      (affineEval_sub_mod_ne_zero w (ne_of_lt hij)) (sub_pos.mpr hlt),
    add_assoc]

private lemma iwahoriLength_mul_simpleFiniteRefl_of_gt {n : ℕ} (w : ExtendedAffineWeyl n)
    (i : Fin n) (hi : i.val + 1 < n) (hgt : affineEval w ⟨i.val + 1, hi⟩ < affineEval w i) :
    iwahoriLength w = iwahoriLength (w * simpleFiniteRefl i hi) + 1 := by
  have hmul : w * simpleFiniteRefl i hi * simpleFiniteRefl i hi = w := by
    rw [mul_assoc, simpleFiniteRefl_mul_self, mul_one]
  have hlt' : affineEval (w * simpleFiniteRefl i hi) i <
      affineEval (w * simpleFiniteRefl i hi) ⟨i.val + 1, hi⟩ := by
    rw [affineEval_mul_simpleFiniteRefl, affineEval_mul_simpleFiniteRefl,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hgt
  have h := iwahoriLength_mul_simpleFiniteRefl_of_lt (w * simpleFiniteRefl i hi) i hi hlt'
  rwa [hmul] at h

private lemma affineEval_affineRefl {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    affineEval (affineRefl n hn) a =
      if a.val = 0 then -1 else if a.val = n - 1 then (n : ℤ) else (a.val : ℤ) := by
  dsimp only [affineEval]
  rw [affineRefl_perm]
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  change ((Equiv.swap z0 zn a).val : ℤ) -
      (n : ℤ) * (affineRefl n hn).coweight (Equiv.swap z0 zn a) = _
  rw [affineRefl_coweight_apply, Equiv.swap_apply_def]
  simp only [z0, zn, Fin.ext_iff]
  grind

private lemma swap_val_eq_ite {n : ℕ} (p q x : Fin n) :
    ((Equiv.swap p q x).val : ℤ) =
      if x.val = p.val then (q.val : ℤ)
      else if x.val = q.val then (p.val : ℤ) else (x.val : ℤ) := by
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  grind

private lemma affineEval_omegaShift_conj {n : ℕ} [NeZero n] (w : ExtendedAffineWeyl n)
    (a : Fin n) :
    affineEval (omegaShift n * w * (omegaShift n)⁻¹) a =
      affineEval w ((omegaPerm n)⁻¹ a) + (a.val : ℤ) - (((omegaPerm n)⁻¹ a).val : ℤ) := by
  rw [mul_assoc, affineEval_omegaShift_mul, affineEval_mul, affineEval_omegaShift_inv,
    ExtendedAffineWeyl.inv_perm, omegaShift_perm]
  ring

theorem heckePres_fin_zero_succ_lt {n : ℕ} (hn : 2 ≤ n) :
    (⟨0, by omega⟩ : Fin n).val + 1 < n := by
  simp only
  omega

theorem heckePres_fin_sub_two_succ_lt {n : ℕ} (hn : 2 ≤ n) :
    (⟨n - 2, by omega⟩ : Fin n).val + 1 < n := by
  simp only
  omega

theorem heckePres_fin_succ_lt {n : ℕ} (i : ℕ) (hi : i + 2 < n) :
    (⟨i, by omega⟩ : Fin n).val + 1 < n := by
  simp only
  omega

/-- Conjugation by `omegaShift n` carries `s_0^{\mathrm{fin}}` to `affineRefl n hn`. -/
theorem heckePres_omega_conj_simple_zero {n : ℕ} (hn : 2 ≤ n) :
    @omegaShift n ⟨by omega⟩ * simpleFiniteRefl ⟨0, by omega⟩ (heckePres_fin_zero_succ_lt hn) *
        (@omegaShift n ⟨by omega⟩)⁻¹ =
      affineRefl n hn := by
  have hnz : NeZero n := ⟨by omega⟩
  apply ext_of_affineEval
  intro a
  have ha_lt : a.val < n := a.isLt
  rw [affineEval_omegaShift_conj, affineEval_simpleFiniteRefl, affineEval_affineRefl,
    swap_val_eq_ite, omegaPerm_inv_val]
  simp only
  grind

/-- Conjugation by `omegaShift n` shifts `s_{i+1}` to `s_i`. -/
theorem heckePres_omega_conj_simple_succ {n : ℕ} (i : ℕ) (hi : i + 2 < n) :
    @omegaShift n ⟨by omega⟩ * simpleFiniteRefl ⟨i + 1, by omega⟩ hi *
        (@omegaShift n ⟨by omega⟩)⁻¹ =
      simpleFiniteRefl ⟨i, by omega⟩ (heckePres_fin_succ_lt i hi) := by
  have hnz : NeZero n := ⟨by omega⟩
  apply ext_of_affineEval
  intro a
  have ha_lt : a.val < n := a.isLt
  rw [affineEval_omegaShift_conj, affineEval_simpleFiniteRefl, affineEval_simpleFiniteRefl,
    swap_val_eq_ite, swap_val_eq_ite, omegaPerm_inv_val]
  simp only
  grind

/-- Conjugation by `omegaShift n` carries `affineRefl n hn` to `s_{n-2}`. -/
theorem heckePres_omega_conj_affine {n : ℕ} (hn : 2 ≤ n) :
    @omegaShift n ⟨by omega⟩ * affineRefl n hn * (@omegaShift n ⟨by omega⟩)⁻¹ =
      simpleFiniteRefl ⟨n - 2, by omega⟩ (heckePres_fin_sub_two_succ_lt hn) := by
  have hnz : NeZero n := ⟨by omega⟩
  apply ext_of_affineEval
  intro a
  have ha_lt : a.val < n := a.isLt
  rw [affineEval_omegaShift_conj, affineEval_affineRefl, affineEval_simpleFiniteRefl,
    swap_val_eq_ite, omegaPerm_inv_val]
  simp only
  grind

/-- Every finite simple reflection has Iwahori–Matsumoto length `1`. -/
theorem heckePres_iwahoriLength_simple {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    iwahoriLength (simpleFiniteRefl i hi) = 1 := by
  have h := iwahoriLength_mul_simpleFiniteRefl_of_lt (1 : ExtendedAffineWeyl n) i hi (by
    rw [affineEval_one, affineEval_one]
    simp only
    omega)
  rwa [one_mul, iwahoriLength_one] at h

/-- The lowest-alcove affine reflection has Iwahori–Matsumoto length `1`. -/
theorem heckePres_iwahoriLength_affine {n : ℕ} (hn : 2 ≤ n) :
    iwahoriLength (affineRefl n hn) = 1 := by
  have hnz : NeZero n := ⟨by omega⟩
  rw [← heckePres_omega_conj_simple_zero hn, ← zpow_neg_one (omegaShift n),
    heckePres_iwahoriLength_mul_zpow_omega, heckePres_iwahoriLength_omega_mul,
    heckePres_iwahoriLength_simple]

private lemma iwahoriLength_mul_affineRefl_of_lt {n : ℕ} (hn : 2 ≤ n) (w : ExtendedAffineWeyl n)
    (hlt : affineEval w ⟨n - 1, by omega⟩ - (n : ℤ) < affineEval w ⟨0, by omega⟩) :
    iwahoriLength (w * affineRefl n hn) = iwahoriLength w + 1 := by
  have hnz : NeZero n := ⟨by omega⟩
  have hrew : w * affineRefl n hn =
      w * omegaShift n * simpleFiniteRefl ⟨0, by omega⟩ (heckePres_fin_zero_succ_lt hn) *
        (omegaShift n) ^ (-1 : ℤ) := by
    rw [← heckePres_omega_conj_simple_zero hn, zpow_neg_one]
    simp only [mul_assoc]
  rw [hrew, heckePres_iwahoriLength_mul_zpow_omega]
  have hlt' : affineEval (w * omegaShift n) ⟨0, by omega⟩ <
      affineEval (w * omegaShift n) ⟨1, by omega⟩ := by
    rw [affineEval_mul_omegaShift, affineEval_mul_omegaShift]
    simp only [↓reduceIte, Nat.one_ne_zero]
    exact hlt
  rw [iwahoriLength_mul_simpleFiniteRefl_of_lt (w * omegaShift n) _ _ hlt',
    heckePres_iwahoriLength_mul_omega]

private lemma iwahoriLength_mul_affineRefl_of_gt {n : ℕ} (hn : 2 ≤ n) (w : ExtendedAffineWeyl n)
    (hgt : affineEval w ⟨0, by omega⟩ < affineEval w ⟨n - 1, by omega⟩ - (n : ℤ)) :
    iwahoriLength w = iwahoriLength (w * affineRefl n hn) + 1 := by
  have hnz : NeZero n := ⟨by omega⟩
  have hmul : w * affineRefl n hn * affineRefl n hn = w := by
    rw [mul_assoc, affineRefl_mul_self, mul_one]
  have hrew : w * affineRefl n hn * omegaShift n =
      w * omegaShift n * simpleFiniteRefl ⟨0, by omega⟩ (heckePres_fin_zero_succ_lt hn) := by
    rw [← heckePres_omega_conj_simple_zero hn]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  have h0 : affineEval (w * affineRefl n hn * omegaShift n) ⟨0, by omega⟩ =
      affineEval (w * omegaShift n *
        simpleFiniteRefl ⟨0, by omega⟩ (heckePres_fin_zero_succ_lt hn)) ⟨0, by omega⟩ := by
    rw [hrew]
  have h1 : affineEval (w * affineRefl n hn * omegaShift n) ⟨1, by omega⟩ =
      affineEval (w * omegaShift n *
        simpleFiniteRefl ⟨0, by omega⟩ (heckePres_fin_zero_succ_lt hn)) ⟨1, by omega⟩ := by
    rw [hrew]
  rw [affineEval_mul_omegaShift, affineEval_mul_simpleFiniteRefl,
    Equiv.swap_apply_left, affineEval_mul_omegaShift] at h0
  rw [affineEval_mul_omegaShift, affineEval_mul_simpleFiniteRefl,
    Equiv.swap_apply_right, affineEval_mul_omegaShift] at h1
  simp only [↓reduceIte, Nat.one_ne_zero, Nat.sub_self] at h0 h1
  have h := iwahoriLength_mul_affineRefl_of_lt hn (w * affineRefl n hn) (by omega)
  rwa [hmul] at h

/-- Every element of positive Iwahori–Matsumoto length admits a right simple descent. -/
theorem heckePres_exists_right_descent {n : ℕ} {w : ExtendedAffineWeyl n}
    (hlen : 0 < iwahoriLength w) :
    (∃ (i : Fin n) (hi : i.val + 1 < n),
        iwahoriLength w = iwahoriLength (w * simpleFiniteRefl i hi) + 1) ∨
      (∃ (hn : 2 ≤ n), iwahoriLength w = iwahoriLength (w * affineRefl n hn) + 1) := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have h0 := heckePres_iwahoriLength_of_le_one (by omega) w
    omega
  have hnz : NeZero n := ⟨by omega⟩
  by_contra hno
  push Not at hno
  rcases hno with ⟨hfin, haff⟩
  have hstep_lt : ∀ (k : ℕ) (hk : k + 1 < n),
      affineEval w ⟨k, by omega⟩ < affineEval w ⟨k + 1, hk⟩ := by
    intro k hk
    have hne := affineEval_sub_mod_ne_zero w (show (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1, hk⟩ by
      intro h
      have hv := congrArg Fin.val h
      simp only at hv
      omega)
    have hneq_val : affineEval w ⟨k, by omega⟩ ≠ affineEval w ⟨k + 1, hk⟩ := fun heq ↦ by
      rw [heq, sub_self, Int.zero_emod] at hne
      exact hne rfl
    rcases lt_or_gt_of_ne hneq_val with hlt | hgt
    · exact hlt
    · have hk' : (⟨k, by omega⟩ : Fin n).val + 1 < n := hk
      exact absurd (iwahoriLength_mul_simpleFiniteRefl_of_gt w ⟨k, by omega⟩ hk' hgt)
        (hfin ⟨k, by omega⟩ hk')
  have hmono : ∀ a b : Fin n, a < b → affineEval w a < affineEval w b := by
    intro a b hab
    have haux : ∀ d : ℕ, ∀ x y : Fin n, x.val < y.val → y.val - x.val = d →
        affineEval w x < affineEval w y := by
      intro d
      induction d with
      | zero =>
        intro x y hxy hd
        omega
      | succ d ih =>
        intro x y hxy hd
        by_cases hd0 : d = 0
        · have hy : y = ⟨x.val + 1, by omega⟩ := Fin.ext (by
            simp only
            omega)
          rw [hy]
          exact hstep_lt x.val (by omega)
        · have h1 := hstep_lt x.val (by omega)
          have h2 := ih ⟨x.val + 1, by omega⟩ y (by
            simp only
            omega) (by
            simp only
            omega)
          exact lt_trans h1 h2
    exact haux (b.val - a.val) a b hab rfl
  have hwrap : affineEval w ⟨n - 1, by omega⟩ - (n : ℤ) < affineEval w ⟨0, by omega⟩ := by
    have hne := affineEval_sub_mod_ne_zero w (show (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ by
      intro h
      have hv := congrArg Fin.val h
      simp only at hv
      omega)
    have hneq_val : affineEval w ⟨n - 1, by omega⟩ - (n : ℤ) ≠ affineEval w ⟨0, by omega⟩ := by
      intro heq
      rw [show affineEval w ⟨n - 1, by omega⟩ - affineEval w ⟨0, by omega⟩ = (n : ℤ) by omega,
        Int.emod_self] at hne
      exact hne rfl
    rcases lt_or_gt_of_ne hneq_val with hlt | hgt
    · exact hlt
    · exact absurd (iwahoriLength_mul_affineRefl_of_gt hn2 w hgt) (haff hn2)
  have hlen0 : iwahoriLength w = 0 := by
    rw [iwahoriLength_eq_sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases p with ⟨a, b⟩
    have hab : a < b := mem_upperPairs_iff.mp hp
    rw [iwahoriPairLength_eq_ediv_natAbs w hab]
    have hpos := hmono a b hab
    have hlo : affineEval w ⟨0, by omega⟩ ≤ affineEval w a := by
      by_cases ha0 : a = ⟨0, by omega⟩
      · rw [ha0]
      · exact le_of_lt (hmono ⟨0, by omega⟩ a (by
          rw [Fin.lt_def]
          have hne : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
          simp only
          omega))
    have hhi : affineEval w b ≤ affineEval w ⟨n - 1, by omega⟩ := by
      by_cases hbn : b = ⟨n - 1, by omega⟩
      · rw [hbn]
      · exact le_of_lt (hmono b ⟨n - 1, by omega⟩ (by
          rw [Fin.lt_def]
          have hne : b.val ≠ n - 1 := fun h ↦ hbn (Fin.ext h)
          have hlt := b.isLt
          simp only
          omega))
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    rfl
  omega

theorem heckePres_iwahoriLength_mul_simple_dichotomy {n : ℕ} (w : ExtendedAffineWeyl n)
    (i : Fin n) (hi : i.val + 1 < n) :
    iwahoriLength (w * simpleFiniteRefl i hi) = iwahoriLength w + 1 ∨
      iwahoriLength w = iwahoriLength (w * simpleFiniteRefl i hi) + 1 := by
  have hnz : NeZero n := ⟨by omega⟩
  have hrem := affineEval_sub_mod_ne_zero w (show i ≠ ⟨i.val + 1, hi⟩ by
    intro h
    have hv := congrArg Fin.val h
    simp only at hv
    omega)
  have hne : affineEval w i ≠ affineEval w ⟨i.val + 1, hi⟩ := fun heq ↦ by
    rw [heq, sub_self, Int.zero_emod] at hrem
    exact hrem rfl
  exact (lt_or_gt_of_ne hne).imp (iwahoriLength_mul_simpleFiniteRefl_of_lt w i hi)
    (iwahoriLength_mul_simpleFiniteRefl_of_gt w i hi)

theorem heckePres_iwahoriLength_mul_affine_dichotomy {n : ℕ} (hn : 2 ≤ n)
    (w : ExtendedAffineWeyl n) :
    iwahoriLength (w * affineRefl n hn) = iwahoriLength w + 1 ∨
      iwahoriLength w = iwahoriLength (w * affineRefl n hn) + 1 := by
  have hnz : NeZero n := ⟨by omega⟩
  have hrem := affineEval_sub_mod_ne_zero w (show (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ by
    intro h
    have hv := congrArg Fin.val h
    simp only at hv
    omega)
  have hne : affineEval w ⟨n - 1, by omega⟩ - (n : ℤ) ≠ affineEval w ⟨0, by omega⟩ := fun heq ↦ by
    rw [show affineEval w ⟨n - 1, by omega⟩ - affineEval w ⟨0, by omega⟩ = (n : ℤ) by omega,
      Int.emod_self] at hrem
    exact hrem rfl
  exact (lt_or_gt_of_ne hne).imp (iwahoriLength_mul_affineRefl_of_lt hn w)
    (iwahoriLength_mul_affineRefl_of_gt hn w)

private def IsSimpleAffineRefl {n : ℕ} (s : ExtendedAffineWeyl n) : Prop :=
  (∃ (i : Fin n) (hi : i.val + 1 < n), s = simpleFiniteRefl i hi) ∨
    (∃ (hn : 2 ≤ n), s = affineRefl n hn)

private lemma isSimpleAffineRefl_inv {n : ℕ} {s : ExtendedAffineWeyl n}
    (hs : IsSimpleAffineRefl s) : s⁻¹ = s := by
  rcases hs with ⟨i, hi, rfl⟩ | ⟨hn, rfl⟩
  · exact inv_eq_of_mul_eq_one_right (simpleFiniteRefl_mul_self i hi)
  · exact inv_eq_of_mul_eq_one_right (affineRefl_mul_self n hn)

private lemma iwahoriLength_mul_of_isSimpleAffineRefl_le {n : ℕ} (w : ExtendedAffineWeyl n)
    {s : ExtendedAffineWeyl n} (hs : IsSimpleAffineRefl s) :
    iwahoriLength (w * s) ≤ iwahoriLength w + 1 := by
  rcases hs with ⟨i, hi, rfl⟩ | ⟨hn, rfl⟩
  · rcases heckePres_iwahoriLength_mul_simple_dichotomy w i hi with h | h
    · omega
    · omega
  · rcases heckePres_iwahoriLength_mul_affine_dichotomy hn w with h | h
    · omega
    · omega

private lemma iwahoriLength_list_prod_le {n : ℕ} :
    ∀ (L : List (ExtendedAffineWeyl n)), (∀ s ∈ L, IsSimpleAffineRefl s) →
      ∀ (u : ExtendedAffineWeyl n), iwahoriLength (u * L.prod) ≤ iwahoriLength u + L.length
  | [], _, u => by simp
  | s :: L, hL, u => by
    rw [List.prod_cons, ← mul_assoc, List.length_cons]
    have h1 := iwahoriLength_list_prod_le L (fun t ht ↦ hL t (List.mem_cons_of_mem s ht)) (u * s)
    have h2 := iwahoriLength_mul_of_isSimpleAffineRefl_le u (hL s List.mem_cons_self)
    omega

private lemma exists_zero_mul_reflList {n : ℕ} (w : ExtendedAffineWeyl n) :
    ∃ (z : ExtendedAffineWeyl n) (L : List (ExtendedAffineWeyl n)),
      iwahoriLength z = 0 ∧ (∀ s ∈ L, IsSimpleAffineRefl s) ∧
        L.length = iwahoriLength w ∧ w = z * L.prod := by
  suffices h : ∀ k : ℕ, ∀ x : ExtendedAffineWeyl n, iwahoriLength x = k →
      ∃ (z : ExtendedAffineWeyl n) (L : List (ExtendedAffineWeyl n)),
        iwahoriLength z = 0 ∧ (∀ s ∈ L, IsSimpleAffineRefl s) ∧
          L.length = k ∧ x = z * L.prod from h (iwahoriLength w) w rfl
  intro k
  induction k with
  | zero => exact fun x hx ↦ ⟨x, [], hx, by simp, rfl, by simp⟩
  | succ k ih =>
    intro x hx
    rcases heckePres_exists_right_descent (by omega : 0 < iwahoriLength x) with
      ⟨i, hi, hdesc⟩ | ⟨hn2, hdesc⟩
    · obtain ⟨z, L, hz, hL, hlen, heq⟩ := ih (x * simpleFiniteRefl i hi) (by omega)
      refine ⟨z, L ++ [simpleFiniteRefl i hi], hz, ?_, by simp [hlen], ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with hsL | hss
        · exact hL s hsL
        · exact Or.inl ⟨i, hi, List.mem_singleton.mp hss⟩
      · rw [List.prod_append, List.prod_singleton, ← mul_assoc, ← heq,
          mul_assoc, simpleFiniteRefl_mul_self, mul_one]
    · obtain ⟨z, L, hz, hL, hlen, heq⟩ := ih (x * affineRefl n hn2) (by omega)
      refine ⟨z, L ++ [affineRefl n hn2], hz, ?_, by simp [hlen], ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with hsL | hss
        · exact hL s hsL
        · exact Or.inr ⟨hn2, List.mem_singleton.mp hss⟩
      · rw [List.prod_append, List.prod_singleton, ← mul_assoc, ← heq,
          mul_assoc, affineRefl_mul_self, mul_one]

private lemma list_prod_inv_of_refl {n : ℕ} :
    ∀ (L : List (ExtendedAffineWeyl n)), (∀ s ∈ L, IsSimpleAffineRefl s) → L.prod⁻¹ = L.reverse.prod
  | [], _ => by simp
  | s :: L, hL => by
    rw [List.prod_cons, mul_inv_rev,
      list_prod_inv_of_refl L (fun t ht ↦ hL t (List.mem_cons_of_mem s ht)),
      isSimpleAffineRefl_inv (hL s List.mem_cons_self),
      List.reverse_cons, List.prod_append, List.prod_singleton]

private lemma iwahoriLength_inv_le {n : ℕ} (w : ExtendedAffineWeyl n) :
    iwahoriLength w⁻¹ ≤ iwahoriLength w := by
  obtain ⟨z, L, hz, hL, hlen, hw⟩ := exists_zero_mul_reflList w
  have hrev : ∀ s ∈ L.reverse, IsSimpleAffineRefl s := fun s hs ↦ hL s (List.mem_reverse.mp hs)
  by_cases hn0 : n = 0
  · subst hn0
    rw [heckePres_iwahoriLength_of_le_one (by omega)]
    exact Nat.zero_le _
  · have hnz : NeZero n := ⟨hn0⟩
    obtain ⟨r, hzr⟩ := (heckePres_iwahoriLength_eq_zero_iff z).mp hz
    have hw_inv : w⁻¹ = L.reverse.prod * (omegaShift n) ^ (-r) := by
      rw [hw, hzr, mul_inv_rev, list_prod_inv_of_refl L hL, zpow_neg]
    rw [hw_inv, heckePres_iwahoriLength_mul_zpow_omega]
    have h1 := iwahoriLength_list_prod_le L.reverse hrev 1
    rwa [one_mul, iwahoriLength_one, zero_add, List.length_reverse, hlen] at h1

/-- Inversion preserves `iwahoriLength` on `ExtendedAffineWeyl n`. -/
theorem heckePres_iwahoriLength_inv {n : ℕ} (w : ExtendedAffineWeyl n) :
    iwahoriLength w⁻¹ = iwahoriLength w :=
  le_antisymm (iwahoriLength_inv_le w) (by simpa using iwahoriLength_inv_le w⁻¹)

theorem heckePres_iwahoriLength_simple_mul_dichotomy {n : ℕ} (i : Fin n)
    (hi : i.val + 1 < n) (w : ExtendedAffineWeyl n) :
    iwahoriLength (simpleFiniteRefl i hi * w) = iwahoriLength w + 1 ∨
      iwahoriLength w = iwahoriLength (simpleFiniteRefl i hi * w) + 1 := by
  have h := heckePres_iwahoriLength_mul_simple_dichotomy w⁻¹ i hi
  have hinv : (w⁻¹ * simpleFiniteRefl i hi)⁻¹ = simpleFiniteRefl i hi * w := by
    rw [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_right (simpleFiniteRefl_mul_self i hi)]
  rwa [← heckePres_iwahoriLength_inv (w⁻¹ * simpleFiniteRefl i hi), hinv,
    heckePres_iwahoriLength_inv] at h

theorem heckePres_iwahoriLength_affine_mul_dichotomy {n : ℕ} (hn : 2 ≤ n)
    (w : ExtendedAffineWeyl n) :
    iwahoriLength (affineRefl n hn * w) = iwahoriLength w + 1 ∨
      iwahoriLength w = iwahoriLength (affineRefl n hn * w) + 1 := by
  have h := heckePres_iwahoriLength_mul_affine_dichotomy hn w⁻¹
  have hinv : (w⁻¹ * affineRefl n hn)⁻¹ = affineRefl n hn * w := by
    rw [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_right (affineRefl_mul_self n hn)]
  rwa [← heckePres_iwahoriLength_inv (w⁻¹ * affineRefl n hn), hinv,
    heckePres_iwahoriLength_inv] at h

/-- Every element of positive Iwahori–Matsumoto length admits a left simple descent. -/
theorem heckePres_exists_left_descent {n : ℕ} {w : ExtendedAffineWeyl n}
    (hlen : 0 < iwahoriLength w) :
    (∃ (i : Fin n) (hi : i.val + 1 < n),
        iwahoriLength w = iwahoriLength (simpleFiniteRefl i hi * w) + 1) ∨
      (∃ (hn : 2 ≤ n), iwahoriLength w = iwahoriLength (affineRefl n hn * w) + 1) := by
  rw [← heckePres_iwahoriLength_inv] at hlen
  rcases heckePres_exists_right_descent hlen with ⟨i, hi, hdesc⟩ | ⟨hn2, hdesc⟩
  · refine Or.inl ⟨i, hi, ?_⟩
    have hinv : (w⁻¹ * simpleFiniteRefl i hi)⁻¹ = simpleFiniteRefl i hi * w := by
      rw [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_right (simpleFiniteRefl_mul_self i hi)]
    rwa [heckePres_iwahoriLength_inv,
      ← heckePres_iwahoriLength_inv (w⁻¹ * simpleFiniteRefl i hi), hinv] at hdesc
  · refine Or.inr ⟨hn2, ?_⟩
    have hinv : (w⁻¹ * affineRefl n hn2)⁻¹ = affineRefl n hn2 * w := by
      rw [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_right (affineRefl_mul_self n hn2)]
    rwa [heckePres_iwahoriLength_inv,
      ← heckePres_iwahoriLength_inv (w⁻¹ * affineRefl n hn2), hinv] at hdesc

/-- Submultiplicativity `ℓ(w₁ w₂) ≤ ℓ(w₁) + ℓ(w₂)` of Iwahori–Matsumoto length. -/
theorem heckePres_iwahoriLength_mul_le {n : ℕ} (w₁ w₂ : ExtendedAffineWeyl n) :
    iwahoriLength (w₁ * w₂) ≤ iwahoriLength w₁ + iwahoriLength w₂ := by
  obtain ⟨z, L, hz, hL, hlen, hw₁⟩ := exists_zero_mul_reflList w₁
  have hrev : ∀ s ∈ L.reverse, IsSimpleAffineRefl s := fun s hs ↦ hL s (List.mem_reverse.mp hs)
  by_cases hn0 : n = 0
  · subst hn0
    rw [heckePres_iwahoriLength_of_le_one (by omega)]
    exact Nat.zero_le _
  · have hnz : NeZero n := ⟨hn0⟩
    obtain ⟨r, hzr⟩ := (heckePres_iwahoriLength_eq_zero_iff z).mp hz
    have hinv_eq : (w₁ * w₂)⁻¹ = (w₂⁻¹ * L.reverse.prod) * (omegaShift n) ^ (-r) := by
      rw [hw₁, hzr, mul_inv_rev, mul_inv_rev, list_prod_inv_of_refl L hL, zpow_neg, mul_assoc]
    rw [← heckePres_iwahoriLength_inv (w₁ * w₂), hinv_eq, heckePres_iwahoriLength_mul_zpow_omega]
    have h := iwahoriLength_list_prod_le L.reverse hrev w₂⁻¹
    rw [List.length_reverse, hlen, heckePres_iwahoriLength_inv] at h
    omega

theorem heckePres_iwahoriLength_add_of_zero_left {n : ℕ} {w₁ : ExtendedAffineWeyl n}
    (hw₁ : iwahoriLength w₁ = 0) (w₂ : ExtendedAffineWeyl n) :
    iwahoriLength (w₁ * w₂) = iwahoriLength w₁ + iwahoriLength w₂ := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [heckePres_iwahoriLength_of_le_one (by omega), hw₁,
      heckePres_iwahoriLength_of_le_one (by omega)]
  · have hnz : NeZero n := ⟨hn0⟩
    obtain ⟨r, hzr⟩ := (heckePres_iwahoriLength_eq_zero_iff w₁).mp hw₁
    rw [hw₁, zero_add, hzr, heckePres_iwahoriLength_zpow_omega_mul]

theorem heckePres_simple_comm_weyl {n : ℕ} {i j : Fin n} (hi : i.val + 1 < n)
    (hj : j.val + 1 < n) (hfar : i.val + 2 ≤ j.val) :
    simpleFiniteRefl i hi * simpleFiniteRefl j hj =
      simpleFiniteRefl j hj * simpleFiniteRefl i hi := by
  have hnz : NeZero n := ⟨by omega⟩
  apply ext_of_affineEval
  intro a
  rw [affineEval_mul_simpleFiniteRefl, affineEval_mul_simpleFiniteRefl,
    affineEval_simpleFiniteRefl, affineEval_simpleFiniteRefl, swap_val_eq_ite, swap_val_eq_ite,
    swap_val_eq_ite, swap_val_eq_ite]
  simp only
  grind

theorem heckePres_iwahoriLength_simple_comm {n : ℕ} {i j : Fin n} (hi : i.val + 1 < n)
    (hj : j.val + 1 < n) (hfar : i.val + 2 ≤ j.val) :
    iwahoriLength (simpleFiniteRefl i hi * simpleFiniteRefl j hj) = 2 := by
  rw [iwahoriLength_mul_simpleFiniteRefl_of_lt _ j hj, heckePres_iwahoriLength_simple]
  rw [affineEval_simpleFiniteRefl, affineEval_simpleFiniteRefl, swap_val_eq_ite, swap_val_eq_ite]
  simp only
  grind

theorem heckePres_simple_braid_weyl {n : ℕ} {i j : Fin n} (hi : i.val + 1 < n)
    (hj : j.val + 1 < n) (hadj : i.val + 1 = j.val) :
    simpleFiniteRefl i hi * simpleFiniteRefl j hj * simpleFiniteRefl i hi =
      simpleFiniteRefl j hj * simpleFiniteRefl i hi * simpleFiniteRefl j hj := by
  have hnz : NeZero n := ⟨by omega⟩
  apply ext_of_affineEval
  intro a
  repeat rw [affineEval_mul_simpleFiniteRefl]
  rw [affineEval_simpleFiniteRefl, affineEval_simpleFiniteRefl]
  repeat rw [swap_val_eq_ite]
  simp only
  grind

theorem heckePres_iwahoriLength_simple_braid {n : ℕ} {i j : Fin n} (hi : i.val + 1 < n)
    (hj : j.val + 1 < n) (hadj : i.val + 1 = j.val) :
    iwahoriLength (simpleFiniteRefl i hi * simpleFiniteRefl j hj * simpleFiniteRefl i hi) = 3 := by
  have h1 : iwahoriLength (simpleFiniteRefl i hi * simpleFiniteRefl j hj) = 2 := by
    rw [iwahoriLength_mul_simpleFiniteRefl_of_lt _ j hj, heckePres_iwahoriLength_simple]
    rw [affineEval_simpleFiniteRefl, affineEval_simpleFiniteRefl, swap_val_eq_ite, swap_val_eq_ite]
    simp only
    grind
  rw [iwahoriLength_mul_simpleFiniteRefl_of_lt _ i hi, h1]
  rw [affineEval_mul_simpleFiniteRefl, affineEval_mul_simpleFiniteRefl,
    affineEval_simpleFiniteRefl, affineEval_simpleFiniteRefl]
  repeat rw [swap_val_eq_ite]
  simp only
  grind

end LengthTheory

/-! ### 2. Quadratic Expansions, Shift Units, Descent Formulas, and Invertibility -/

theorem heckePres_sq_of_quadratic {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (x : A) (q : R) (hq : (x + 1) * (x - algebraMap R A q) = 0) :
    x * x = algebraMap R A (q - 1) * x + algebraMap R A q := by
  have hcomm : x * algebraMap R A q = algebraMap R A q * x := (Algebra.commutes q x).symm
  have hexp : (x + 1) * (x - algebraMap R A q) =
      x * x - (algebraMap R A (q - 1) * x + algebraMap R A q) := by
    rw [add_mul, one_mul, mul_sub, hcomm, map_sub, map_one, sub_mul, one_mul]
    abel
  rwa [hexp, sub_eq_zero] at hq

namespace IwahoriMatsumotoBasis

section BasisConsequences

variable {R : Type*} [CommRing R] {q : R} {n : ℕ} {A : Type*} [Ring A] [Algebra R A]

/-- Quadratic expansion `T_{s_i}^2 = (q - 1) T_{s_i} + q` for a finite simple reflection. -/
theorem basis_simpleFiniteRefl_sq (H : IwahoriMatsumotoBasis R q n A)
    (i : Fin n) (hi : i.val + 1 < n) :
    H.basis (simpleFiniteRefl i hi) * H.basis (simpleFiniteRefl i hi) =
      algebraMap R A (q - 1) * H.basis (simpleFiniteRefl i hi) + algebraMap R A q :=
  heckePres_sq_of_quadratic (H.basis (simpleFiniteRefl i hi)) q (H.quadratic_finite i hi)

/-- Quadratic expansion `T_{s_0}^2 = (q - 1) T_{s_0} + q` for the affine simple reflection. -/
theorem basis_affineRefl_sq (H : IwahoriMatsumotoBasis R q n A) (hn : 2 ≤ n) :
    H.basis (affineRefl n hn) * H.basis (affineRefl n hn) =
      algebraMap R A (q - 1) * H.basis (affineRefl n hn) + algebraMap R A q :=
  heckePres_sq_of_quadratic (H.basis (affineRefl n hn)) q (H.quadratic_affine hn)

end BasisConsequences

end IwahoriMatsumotoBasis

section BasisUnitsAndDescents

variable {R : Type*} [CommRing R] {q : R} {n : ℕ} {A : Type*} [Ring A] [Algebra R A]

/-- Left multiplication by the length-zero shift `T_ω` satisfies `T_ω T_w = T_{ω w}`. -/
@[simp]
theorem iwahoriBasis_omegaShift_mul [NeZero n] (H : IwahoriMatsumotoBasis R q n A)
    (w : ExtendedAffineWeyl n) :
    H.basis (omegaShift n) * H.basis w = H.basis (omegaShift n * w) := by
  apply H.mul_of_length_add
  rw [heckePres_iwahoriLength_omega_mul, iwahoriLength_omegaShift, zero_add]

/-- Right multiplication by the length-zero shift `T_ω` satisfies `T_w T_ω = T_{w ω}`. -/
@[simp]
theorem iwahoriBasis_mul_omegaShift [NeZero n] (H : IwahoriMatsumotoBasis R q n A)
    (w : ExtendedAffineWeyl n) :
    H.basis w * H.basis (omegaShift n) = H.basis (w * omegaShift n) := by
  apply H.mul_of_length_add
  rw [heckePres_iwahoriLength_mul_omega, iwahoriLength_omegaShift, add_zero]

/-- Left multiplication by any integer power `T_{ω^r}` satisfies `T_{ω^r} T_w = T_{ω^r w}`. -/
theorem iwahoriBasis_zpow_omegaShift_mul [NeZero n] (H : IwahoriMatsumotoBasis R q n A)
    (r : ℤ) (w : ExtendedAffineWeyl n) :
    H.basis ((omegaShift n) ^ r) * H.basis w = H.basis ((omegaShift n) ^ r * w) := by
  apply H.mul_of_length_add
  rw [heckePres_iwahoriLength_zpow_omega_mul,
    (heckePres_iwahoriLength_eq_zero_iff _).mpr ⟨r, rfl⟩, zero_add]

/-- `T_ω` and `T_{ω⁻¹}` satisfy `T_ω T_{ω⁻¹} = 1` for arbitrary `q ∈ R`. -/
theorem iwahoriBasis_omegaShift_mul_inv [NeZero n] (H : IwahoriMatsumotoBasis R q n A) :
    H.basis (omegaShift n) * H.basis (omegaShift n)⁻¹ = 1 := by
  rw [iwahoriBasis_omegaShift_mul, mul_inv_cancel, H.basis_one]

/-- `T_{ω⁻¹}` and `T_ω` satisfy `T_{ω⁻¹} T_ω = 1` for arbitrary `q ∈ R`. -/
theorem iwahoriBasis_omegaShift_inv_mul [NeZero n] (H : IwahoriMatsumotoBasis R q n A) :
    H.basis (omegaShift n)⁻¹ * H.basis (omegaShift n) = 1 := by
  rw [iwahoriBasis_mul_omegaShift, inv_mul_cancel, H.basis_one]

/-- Explicit unit `T_ω ∈ Aˣ` with inverse `T_{ω⁻¹}`, valid for every `q : R` without assuming
invertibility of `q`. -/
noncomputable def iwahoriBasisOmegaUnit [NeZero n] (H : IwahoriMatsumotoBasis R q n A) : Aˣ where
  val := H.basis (omegaShift n)
  inv := H.basis (omegaShift n)⁻¹
  val_inv := iwahoriBasis_omegaShift_mul_inv H
  inv_val := iwahoriBasis_omegaShift_inv_mul H

@[simp]
theorem coe_iwahoriBasisOmegaUnit [NeZero n] (H : IwahoriMatsumotoBasis R q n A) :
    (iwahoriBasisOmegaUnit H : A) = H.basis (omegaShift n) := rfl

@[simp]
theorem coe_iwahoriBasisOmegaUnit_inv [NeZero n] (H : IwahoriMatsumotoBasis R q n A) :
    (↑(iwahoriBasisOmegaUnit H)⁻¹ : A) = H.basis (omegaShift n)⁻¹ := rfl

theorem coe_iwahoriBasisOmegaUnit_zpow [NeZero n] (H : IwahoriMatsumotoBasis R q n A) (r : ℤ) :
    (((iwahoriBasisOmegaUnit H) ^ r : Aˣ) : A) = H.basis ((omegaShift n) ^ r) := by
  induction r using Int.induction_on with
  | zero => simp [H.basis_one]
  | succ k ih =>
    have h1 : (k : ℤ) + 1 = 1 + (k : ℤ) := by omega
    rw [h1, zpow_one_add, Units.val_mul, zpow_one_add, coe_iwahoriBasisOmegaUnit, ih,
      iwahoriBasis_omegaShift_mul]
  | pred k ih =>
    have h1 : -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) := by omega
    have hinv_zpow : (omegaShift n)⁻¹ = (omegaShift n) ^ (-1 : ℤ) := (zpow_neg_one _).symm
    rw [h1, zpow_add, Units.val_mul, zpow_neg_one, coe_iwahoriBasisOmegaUnit_inv, ih,
      hinv_zpow, iwahoriBasis_zpow_omegaShift_mul, ← zpow_add]

/-- Left factorization `T_w = T_{s_i} T_{s_i w}` at a finite simple left descent. -/
theorem iwahoriBasis_eq_simpleFiniteRefl_mul_of_descent (H : IwahoriMatsumotoBasis R q n A)
    {i : Fin n} {hi : i.val + 1 < n} {w : ExtendedAffineWeyl n}
    (hdesc : iwahoriLength w = iwahoriLength (simpleFiniteRefl i hi * w) + 1) :
    H.basis w = H.basis (simpleFiniteRefl i hi) * H.basis (simpleFiniteRefl i hi * w) := by
  have hcancel : simpleFiniteRefl i hi * (simpleFiniteRefl i hi * w) = w := by
    rw [← mul_assoc, simpleFiniteRefl_mul_self, one_mul]
  have hadd : iwahoriLength (simpleFiniteRefl i hi * (simpleFiniteRefl i hi * w)) =
      iwahoriLength (simpleFiniteRefl i hi) + iwahoriLength (simpleFiniteRefl i hi * w) := by
    rw [hcancel, heckePres_iwahoriLength_simple]
    omega
  rw [H.mul_of_length_add _ _ hadd, hcancel]

/-- Descent multiplication formula `T_{s_i} T_w = (q - 1) T_w + q T_{s_i w}` when
`ℓ(w) = ℓ(s_i w) + 1`. -/
theorem iwahoriBasis_simpleFiniteRefl_mul_of_descent (H : IwahoriMatsumotoBasis R q n A)
    {i : Fin n} {hi : i.val + 1 < n} {w : ExtendedAffineWeyl n}
    (hdesc : iwahoriLength w = iwahoriLength (simpleFiniteRefl i hi * w) + 1) :
    H.basis (simpleFiniteRefl i hi) * H.basis w =
      algebraMap R A (q - 1) * H.basis w +
        algebraMap R A q * H.basis (simpleFiniteRefl i hi * w) := by
  have hfac := iwahoriBasis_eq_simpleFiniteRefl_mul_of_descent H hdesc
  calc
    H.basis (simpleFiniteRefl i hi) * H.basis w
      = (H.basis (simpleFiniteRefl i hi) * H.basis (simpleFiniteRefl i hi)) *
          H.basis (simpleFiniteRefl i hi * w) := by
          conv_lhs => rw [hfac]
          rw [mul_assoc]
    _ = (algebraMap R A (q - 1) * H.basis (simpleFiniteRefl i hi) + algebraMap R A q) *
          H.basis (simpleFiniteRefl i hi * w) := by rw [H.basis_simpleFiniteRefl_sq i hi]
    _ = algebraMap R A (q - 1) * H.basis w +
          algebraMap R A q * H.basis (simpleFiniteRefl i hi * w) := by
          rw [add_mul, mul_assoc, ← hfac]

/-- Left factorization `T_w = T_{s_0} T_{s_0 w}` at an affine simple left descent. -/
theorem iwahoriBasis_eq_affineRefl_mul_of_descent (H : IwahoriMatsumotoBasis R q n A)
    {hn : 2 ≤ n} {w : ExtendedAffineWeyl n}
    (hdesc : iwahoriLength w = iwahoriLength (affineRefl n hn * w) + 1) :
    H.basis w = H.basis (affineRefl n hn) * H.basis (affineRefl n hn * w) := by
  have hcancel : affineRefl n hn * (affineRefl n hn * w) = w := by
    rw [← mul_assoc, affineRefl_mul_self, one_mul]
  have hadd : iwahoriLength (affineRefl n hn * (affineRefl n hn * w)) =
      iwahoriLength (affineRefl n hn) + iwahoriLength (affineRefl n hn * w) := by
    rw [hcancel, heckePres_iwahoriLength_affine]
    omega
  rw [H.mul_of_length_add _ _ hadd, hcancel]

/-- Descent multiplication formula `T_{s_0} T_w = (q - 1) T_w + q T_{s_0 w}` when
`ℓ(w) = ℓ(s_0 w) + 1`. -/
theorem iwahoriBasis_affineRefl_mul_of_descent (H : IwahoriMatsumotoBasis R q n A)
    {hn : 2 ≤ n} {w : ExtendedAffineWeyl n}
    (hdesc : iwahoriLength w = iwahoriLength (affineRefl n hn * w) + 1) :
    H.basis (affineRefl n hn) * H.basis w =
      algebraMap R A (q - 1) * H.basis w +
        algebraMap R A q * H.basis (affineRefl n hn * w) := by
  have hfac := iwahoriBasis_eq_affineRefl_mul_of_descent H hdesc
  calc
    H.basis (affineRefl n hn) * H.basis w
      = (H.basis (affineRefl n hn) * H.basis (affineRefl n hn)) *
          H.basis (affineRefl n hn * w) := by
          conv_lhs => rw [hfac]
          rw [mul_assoc]
    _ = (algebraMap R A (q - 1) * H.basis (affineRefl n hn) + algebraMap R A q) *
          H.basis (affineRefl n hn * w) := by rw [H.basis_affineRefl_sq hn]
    _ = algebraMap R A (q - 1) * H.basis w +
          algebraMap R A q * H.basis (affineRefl n hn * w) := by
          rw [add_mul, mul_assoc, ← hfac]

/-- Right inverse identity for any element `x` satisfying `x^2 = (q - 1) x + q` when `q ∈ Rˣ`. -/
theorem heckeQuadratic_mul_inv (hq : Rˣ) (x : A)
    (hx_sq : x * x = algebraMap R A ((hq : R) - 1) * x + algebraMap R A (hq : R)) :
    x * ((↑hq⁻¹ : R) • x - ((1 - (↑hq⁻¹ : R)) : R) • 1) = 1 := by
  have hscalar : (↑hq⁻¹ : R) * ((hq : R) - 1) - (1 - (↑hq⁻¹ : R)) = 0 := by
    calc
      (↑hq⁻¹ : R) * ((hq : R) - 1) - (1 - (↑hq⁻¹ : R)) = (↑hq⁻¹ : R) * (hq : R) - 1 := by ring
      _ = 1 - 1 := by rw [Units.inv_mul]
      _ = 0 := sub_self 1
  rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_one, hx_sq,
    ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, smul_add, smul_smul, smul_smul,
    Units.inv_mul, add_sub_right_comm, ← sub_smul, hscalar, zero_smul, zero_add, one_smul]

/-- Left inverse identity for any element `x` satisfying `x^2 = (q - 1) x + q` when `q ∈ Rˣ`. -/
theorem heckeQuadratic_inv_mul (hq : Rˣ) (x : A)
    (hx_sq : x * x = algebraMap R A ((hq : R) - 1) * x + algebraMap R A (hq : R)) :
    ((↑hq⁻¹ : R) • x - ((1 - (↑hq⁻¹ : R)) : R) • 1) * x = 1 := by
  have hscalar : (↑hq⁻¹ : R) * ((hq : R) - 1) - (1 - (↑hq⁻¹ : R)) = 0 := by
    calc
      (↑hq⁻¹ : R) * ((hq : R) - 1) - (1 - (↑hq⁻¹ : R)) = (↑hq⁻¹ : R) * (hq : R) - 1 := by ring
      _ = 1 - 1 := by rw [Units.inv_mul]
      _ = 0 := sub_self 1
  rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hx_sq,
    ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, smul_add, smul_smul, smul_smul,
    Units.inv_mul, add_sub_right_comm, ← sub_smul, hscalar, zero_smul, zero_add, one_smul]

/-- Explicit unit `T_{s_i} ∈ Aˣ` when `q = ↑hq` is invertible in `R`, with inverse
`q⁻¹ T_{s_i} - (1 - q⁻¹) 1`. -/
noncomputable def iwahoriBasisSimpleUnit (hq : Rˣ) (H : IwahoriMatsumotoBasis R (hq : R) n A)
    (i : Fin n) (hi : i.val + 1 < n) : Aˣ where
  val := H.basis (simpleFiniteRefl i hi)
  inv := (↑hq⁻¹ : R) • H.basis (simpleFiniteRefl i hi) - ((1 - (↑hq⁻¹ : R)) : R) • 1
  val_inv := heckeQuadratic_mul_inv hq _ (H.basis_simpleFiniteRefl_sq i hi)
  inv_val := heckeQuadratic_inv_mul hq _ (H.basis_simpleFiniteRefl_sq i hi)

@[simp]
theorem coe_iwahoriBasisSimpleUnit (hq : Rˣ) (H : IwahoriMatsumotoBasis R (hq : R) n A)
    (i : Fin n) (hi : i.val + 1 < n) :
    (iwahoriBasisSimpleUnit hq H i hi : A) = H.basis (simpleFiniteRefl i hi) := rfl

@[simp]
theorem coe_iwahoriBasisSimpleUnit_inv (hq : Rˣ) (H : IwahoriMatsumotoBasis R (hq : R) n A)
    (i : Fin n) (hi : i.val + 1 < n) :
    (↑(iwahoriBasisSimpleUnit hq H i hi)⁻¹ : A) =
      (↑hq⁻¹ : R) • H.basis (simpleFiniteRefl i hi) - ((1 - (↑hq⁻¹ : R)) : R) • 1 := rfl

/-- Explicit unit `T_{s_0} ∈ Aˣ` when `q = ↑hq` is invertible in `R`, with inverse
`q⁻¹ T_{s_0} - (1 - q⁻¹) 1`. -/
noncomputable def iwahoriBasisAffineUnit (hq : Rˣ) (H : IwahoriMatsumotoBasis R (hq : R) n A)
    (hn : 2 ≤ n) : Aˣ where
  val := H.basis (affineRefl n hn)
  inv := (↑hq⁻¹ : R) • H.basis (affineRefl n hn) - ((1 - (↑hq⁻¹ : R)) : R) • 1
  val_inv := heckeQuadratic_mul_inv hq _ (H.basis_affineRefl_sq hn)
  inv_val := heckeQuadratic_inv_mul hq _ (H.basis_affineRefl_sq hn)

@[simp]
theorem coe_iwahoriBasisAffineUnit (hq : Rˣ) (H : IwahoriMatsumotoBasis R (hq : R) n A)
    (hn : 2 ≤ n) :
    (iwahoriBasisAffineUnit hq H hn : A) = H.basis (affineRefl n hn) := rfl

@[simp]
theorem coe_iwahoriBasisAffineUnit_inv (hq : Rˣ) (H : IwahoriMatsumotoBasis R (hq : R) n A)
    (hn : 2 ≤ n) :
    (↑(iwahoriBasisAffineUnit hq H hn)⁻¹ : A) =
      (↑hq⁻¹ : R) • H.basis (affineRefl n hn) - ((1 - (↑hq⁻¹ : R)) : R) • 1 := rfl

/-- Every Iwahori–Matsumoto basis element `T_w` is a unit when `q = ↑hq` is invertible in `R`. -/
theorem isUnit_iwahoriBasis (hq : Rˣ) (H : IwahoriMatsumotoBasis R (hq : R) n A)
    (w : ExtendedAffineWeyl n) : IsUnit (H.basis w) := by
  suffices h : ∀ k : ℕ, ∀ x : ExtendedAffineWeyl n, iwahoriLength x = k → IsUnit (H.basis x) from
    h (iwahoriLength w) w rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    by_cases hn0 : n = 0
    · subst hn0
      rw [heckePres_eq_one_of_zero x, H.basis_one]
      exact isUnit_one
    · have hnz : NeZero n := ⟨hn0⟩
      obtain ⟨r, rfl⟩ := (heckePres_iwahoriLength_eq_zero_iff x).mp hx
      rw [← coe_iwahoriBasisOmegaUnit_zpow H r]
      exact Units.isUnit _
  | succ k ih =>
    intro x hx
    rcases heckePres_exists_left_descent (by omega : 0 < iwahoriLength x) with
      ⟨i, hi, hdesc⟩ | ⟨hn2, hdesc⟩
    · rw [iwahoriBasis_eq_simpleFiniteRefl_mul_of_descent H hdesc]
      exact (iwahoriBasisSimpleUnit hq H i hi).isUnit.mul (ih _ (by omega))
    · rw [iwahoriBasis_eq_affineRefl_mul_of_descent H hdesc]
      exact (iwahoriBasisAffineUnit hq H hn2).isUnit.mul (ih _ (by omega))

/-- Canonical unit `T_w ∈ Aˣ` for every `w : ExtendedAffineWeyl n` when `q = ↑hq` is a unit. -/
noncomputable def iwahoriBasisUnit (hq : Rˣ) (H : IwahoriMatsumotoBasis R (hq : R) n A)
    (w : ExtendedAffineWeyl n) : Aˣ :=
  (isUnit_iwahoriBasis hq H w).unit

@[simp]
theorem coe_iwahoriBasisUnit (hq : Rˣ) (H : IwahoriMatsumotoBasis R (hq : R) n A)
    (w : ExtendedAffineWeyl n) :
    (iwahoriBasisUnit hq H w : A) = H.basis w :=
  IsUnit.unit_spec (isUnit_iwahoriBasis hq H w)

/-- Version of `isUnit_iwahoriBasis` under the propositional hypothesis `IsUnit q`. -/
theorem isUnit_iwahoriBasis_of_isUnit (H : IwahoriMatsumotoBasis R q n A)
    (hq : IsUnit q) (w : ExtendedAffineWeyl n) : IsUnit (H.basis w) := by
  obtain ⟨u, rfl⟩ := hq
  exact isUnit_iwahoriBasis u H w

end BasisUnitsAndDescents

/-- At rank `n = 1`, the group algebra `MonoidAlgebra R (ExtendedAffineWeyl 1)` carries a
canonical `IwahoriMatsumotoBasis` for *arbitrary* parameter `q ∈ R` (including non-units). -/
noncomputable def rankOneIwahoriBasis (R : Type*) [CommRing R] (q : R) :
    IwahoriMatsumotoBasis R q 1 (MonoidAlgebra R (ExtendedAffineWeyl 1)) where
  basis := MonoidAlgebra.basis (ExtendedAffineWeyl 1) R
  basis_one := by simp [MonoidAlgebra.basis_apply, MonoidAlgebra.one_def]
  mul_of_length_add w₁ w₂ _ := by simp [MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single]
  quadratic_finite i hi := absurd hi (by
    have h := i.isLt
    omega)
  quadratic_affine hn := absurd hn (by omega)

end PadicGroups
