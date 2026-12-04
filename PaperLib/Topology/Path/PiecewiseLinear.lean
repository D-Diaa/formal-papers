module

public import Mathlib.Topology.Subpath
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Normed.Module.Basic

/-!
# Piecewise Linear Paths and Pointwise Relation Liftings

This module develops piecewise linear (PL) functions on the unit interval `I = [0, 1]`,
piecewise linear paths in real topological vector spaces and their subsets, and pointwise
liftings of binary relations to paths.

## Main declarations

- `Path.IsPiecewiseLinearOnUnitInterval`, `Path.isPiecewiseLinearOnUnitInterval_def`:
  piecewise affine interpolation on a finite monotone partition `0 = r_0 ≤ r_1 ≤ … ≤ r_k = 1`
  of `unitInterval`.
- `Path.IsPiecewiseLinear`, `Path.isPiecewiseLinear_def`: piecewise linear paths in a real
  topological vector space `E`.
- `Path.IsSubspacePiecewiseLinear`, `Path.isSubspacePiecewiseLinear_def`: paths in a subset
  `P ⊆ E` whose ambient composition `I → E` is piecewise linear.
- `Path.isPiecewiseLinearOnUnitInterval_const`, `Path.isPiecewiseLinearOnUnitInterval_segment`,
  `Path.IsPiecewiseLinear.refl`, `Path.IsSubspacePiecewiseLinear.refl`,
  `Path.IsPiecewiseLinear.symm`, `Path.IsSubspacePiecewiseLinear.symm`,
  `Path.IsPiecewiseLinear.trans`, `Path.IsSubspacePiecewiseLinear.trans`,
  `Path.subpath_apply`, `Path.IsPiecewiseLinear.subpath`,
  `Path.IsSubspacePiecewiseLinear.subpath`: closure of piecewise linear paths under constant
  paths, affine segments, reversal, concatenation, and subpath restriction.
- `Path.RelLift`, `Path.relLift_def`, `Path.relLift_iff`, `Path.RelLift.refl`,
  `Path.RelLift.symm`, `Path.RelLift.trans_rel`, `Path.RelLift.trans`, `Path.RelLift.subpath`:
  pointwise lifting of binary relations to paths and compatibility with path operations.
-/

public section

open Set
open scoped unitInterval

namespace Path

/-- Explicit convex-combination evaluation formula for `Path.subpath`. -/
theorem subpath_apply {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (a b t : unitInterval) :
    γ.subpath a b t =
      γ ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ),
        ⟨by nlinarith [a.2.1, b.2.1, t.2.1, t.2.2],
         by nlinarith [a.2.2, b.2.2, t.2.1, t.2.2]⟩⟩ := rfl

section PiecewiseLinearUnitInterval

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private def unitComb (a b t : unitInterval) : unitInterval :=
  ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ),
    ⟨by nlinarith [a.2.1, b.2.1, t.2.1, t.2.2],
     by nlinarith [a.2.2, b.2.2, t.2.1, t.2.2]⟩⟩

/-- A map `f : I → E` into a real vector space is piecewise linear if there exists a monotone
partition `0 = r 0 ≤ r 1 ≤ … ≤ r k = 1` of `I` on each subinterval `[r i, r (i + 1)]` of which
`f` agrees with the affine interpolant between `f (r i)` and `f (r (i + 1))`. -/
def IsPiecewiseLinearOnUnitInterval (f : unitInterval → E) : Prop :=
  ∃ (k : ℕ) (r : Fin (k + 1) → unitInterval),
    Monotone r ∧ r 0 = 0 ∧ r (Fin.last k) = 1 ∧
      ∀ (i : Fin k) (t : unitInterval),
        f ⟨(1 - (t : ℝ)) * (r i.castSucc : ℝ) + (t : ℝ) * (r i.succ : ℝ),
          ⟨by nlinarith [(r i.castSucc).2.1, (r i.succ).2.1, t.2.1, t.2.2],
           by nlinarith [(r i.castSucc).2.2, (r i.succ).2.2, t.2.1, t.2.2]⟩⟩ =
          (1 - (t : ℝ)) • f (r i.castSucc) + (t : ℝ) • f (r i.succ)

/-- Definitional unfolding of `Path.IsPiecewiseLinearOnUnitInterval`. -/
lemma isPiecewiseLinearOnUnitInterval_def (f : unitInterval → E) :
    IsPiecewiseLinearOnUnitInterval f ↔
      ∃ (k : ℕ) (r : Fin (k + 1) → unitInterval),
        Monotone r ∧ r 0 = 0 ∧ r (Fin.last k) = 1 ∧
          ∀ (i : Fin k) (t : unitInterval),
            f ⟨(1 - (t : ℝ)) * (r i.castSucc : ℝ) + (t : ℝ) * (r i.succ : ℝ),
              ⟨by nlinarith [(r i.castSucc).2.1, (r i.succ).2.1, t.2.1, t.2.2],
               by nlinarith [(r i.castSucc).2.2, (r i.succ).2.2, t.2.1, t.2.2]⟩⟩ =
              (1 - (t : ℝ)) • f (r i.castSucc) + (t : ℝ) • f (r i.succ) :=
  Iff.rfl

private lemma isPiecewiseLinearOnUnitInterval_pos {f : unitInterval → E}
    (hf : IsPiecewiseLinearOnUnitInterval f) :
    ∃ (k : ℕ), 0 < k ∧ ∃ (r : Fin (k + 1) → unitInterval),
      Monotone r ∧ r 0 = 0 ∧ r (Fin.last k) = 1 ∧
        ∀ (i : Fin k) (t : unitInterval),
          f (unitComb (r i.castSucc) (r i.succ) t) =
            (1 - (t : ℝ)) • f (r i.castSucc) + (t : ℝ) • f (r i.succ) := by
  obtain ⟨k, r, hmono, hr0, hr1, hlin⟩ := hf
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h01 : (0 : unitInterval) = 1 := by rw [← hr0, ← hr1]; rfl
    exact False.elim (zero_ne_one h01)
  · exact ⟨k, hk, r, hmono, hr0, hr1, hlin⟩

/-- Every constant map `I → E` is piecewise linear. -/
theorem isPiecewiseLinearOnUnitInterval_const (c : E) :
    IsPiecewiseLinearOnUnitInterval (fun _ : unitInterval ↦ c) := by
  refine ⟨1, fun i ↦ if i = 0 then 0 else 1, ?_, rfl, rfl, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i t; rw [← add_smul, sub_add_cancel, one_smul]

/-- Every affine segment `t ↦ (1 - t) • a + t • b` on `I` is piecewise linear. -/
theorem isPiecewiseLinearOnUnitInterval_segment (a b : E) :
    IsPiecewiseLinearOnUnitInterval
      (fun t : unitInterval ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b) := by
  refine ⟨1, fun i ↦ if i = 0 then 0 else 1, ?_, rfl, rfl, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i t; fin_cases i; simp [sub_self, zero_smul, one_smul]

private lemma isPiecewiseLinearOnUnitInterval_symm {f : unitInterval → E}
    (hf : IsPiecewiseLinearOnUnitInterval f) :
    IsPiecewiseLinearOnUnitInterval (fun t : unitInterval ↦ f (unitInterval.symm t)) := by
  obtain ⟨k, r, hmono, hr0, hr1, hlin⟩ := hf
  refine ⟨k, fun j ↦ unitInterval.symm (r (Fin.rev j)), ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ hj
    rw [← Subtype.coe_le_coe]
    simp only [unitInterval.coe_symm_eq, sub_le_sub_iff_left]
    exact hmono (Fin.rev_le_rev.mpr hj)
  · simp [hr1]
  · simp [hr0]
  · intro i t
    dsimp only
    let j : Fin k := Fin.rev i
    have hcast : Fin.rev i.castSucc = j.succ := Fin.rev_castSucc i
    have hsucc : Fin.rev i.succ = j.castSucc := Fin.rev_succ i
    let s : unitInterval :=
      ⟨(1 - (t : ℝ)) * ((unitInterval.symm (r (Fin.rev i.castSucc)) : unitInterval) : ℝ) +
        (t : ℝ) * ((unitInterval.symm (r (Fin.rev i.succ)) : unitInterval) : ℝ),
        ⟨by nlinarith [(unitInterval.symm (r (Fin.rev i.castSucc))).2.1,
            (unitInterval.symm (r (Fin.rev i.succ))).2.1, t.2.1, t.2.2],
         by nlinarith [(unitInterval.symm (r (Fin.rev i.castSucc))).2.2,
            (unitInterval.symm (r (Fin.rev i.succ))).2.2, t.2.1, t.2.2]⟩⟩
    have harg :
        unitInterval.symm s =
          ⟨(1 - ((unitInterval.symm t : unitInterval) : ℝ)) * (r j.castSucc : ℝ) +
            ((unitInterval.symm t : unitInterval) : ℝ) * (r j.succ : ℝ),
            ⟨by nlinarith [(r j.castSucc).2.1, (r j.succ).2.1,
                (unitInterval.symm t).2.1, (unitInterval.symm t).2.2],
             by nlinarith [(r j.castSucc).2.2, (r j.succ).2.2,
                (unitInterval.symm t).2.1, (unitInterval.symm t).2.2]⟩⟩ := by
      ext; simp only [s, hcast, hsucc, unitInterval.coe_symm_eq]; ring
    have hlhs :
        (⟨(1 - (t : ℝ)) * ((unitInterval.symm (r (Fin.rev i.castSucc)) : unitInterval) : ℝ) +
          (t : ℝ) * ((unitInterval.symm (r (Fin.rev i.succ)) : unitInterval) : ℝ),
          ⟨by nlinarith [(unitInterval.symm (r (Fin.rev i.castSucc))).2.1,
              (unitInterval.symm (r (Fin.rev i.succ))).2.1, t.2.1, t.2.2],
           by nlinarith [(unitInterval.symm (r (Fin.rev i.castSucc))).2.2,
              (unitInterval.symm (r (Fin.rev i.succ))).2.2, t.2.1, t.2.2]⟩⟩ :
          unitInterval) = s := rfl
    rw [hlhs, harg, hlin j (unitInterval.symm t)]
    simp only [hcast, hsucc, unitInterval.coe_symm_eq, sub_sub_cancel, unitInterval.symm_symm]
    abel

private noncomputable def concatPart {k₁ k₂ : ℕ}
    (r₁ : Fin (k₁ + 1) → unitInterval) (r₂ : Fin (k₂ + 1) → unitInterval)
    (m : Fin (k₁ + k₂ + 1)) : unitInterval :=
  if h : m.val ≤ k₁ then
    ⟨(r₁ ⟨m.val, Nat.lt_succ_of_le h⟩ : ℝ) / 2,
      ⟨by linarith [(r₁ ⟨m.val, Nat.lt_succ_of_le h⟩).2.1],
       by linarith [(r₁ ⟨m.val, Nat.lt_succ_of_le h⟩).2.2]⟩⟩
  else
    ⟨(1 + (r₂ ⟨m.val - k₁, by omega⟩ : ℝ)) / 2,
      ⟨by linarith [(r₂ ⟨m.val - k₁, by omega⟩).2.1],
       by linarith [(r₂ ⟨m.val - k₁, by omega⟩).2.2]⟩⟩

private lemma concatPart_mono {k₁ k₂ : ℕ}
    {r₁ : Fin (k₁ + 1) → unitInterval} {r₂ : Fin (k₂ + 1) → unitInterval}
    (hmono₁ : Monotone r₁) (hmono₂ : Monotone r₂) :
    Monotone (concatPart r₁ r₂) := by
  intro m₁ m₂ hm
  rw [← Subtype.coe_le_coe]; simp only [concatPart]; split_ifs with h₁ h₂ h₂
  · have hle : (⟨m₁.val, Nat.lt_succ_of_le h₁⟩ : Fin (k₁ + 1)) ≤ ⟨m₂.val, Nat.lt_succ_of_le h₂⟩ :=
      Fin.mk_le_mk.mpr hm
    linarith [show (r₁ ⟨m₁.val, Nat.lt_succ_of_le h₁⟩ : ℝ) ≤
      (r₁ ⟨m₂.val, Nat.lt_succ_of_le h₂⟩ : ℝ) from hmono₁ hle]
  · linarith [(r₁ ⟨m₁.val, Nat.lt_succ_of_le h₁⟩).2.2, (r₂ ⟨m₂.val - k₁, by omega⟩).2.1]
  · omega
  · have hle : (⟨m₁.val - k₁, by omega⟩ : Fin (k₂ + 1)) ≤ ⟨m₂.val - k₁, by omega⟩ :=
      Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hm k₁)
    linarith [show (r₂ ⟨m₁.val - k₁, by omega⟩ : ℝ) ≤
      (r₂ ⟨m₂.val - k₁, by omega⟩ : ℝ) from hmono₂ hle]

private lemma concatPart_eq_right {k₁ k₂ : ℕ}
    {r₁ : Fin (k₁ + 1) → unitInterval} {r₂ : Fin (k₂ + 1) → unitInterval}
    (hr₁ : r₁ (Fin.last k₁) = 1) (hr₂ : r₂ 0 = 0)
    (m : Fin (k₁ + k₂ + 1)) (hm : k₁ ≤ m.val) :
    concatPart r₁ r₂ m =
      ⟨(1 + (r₂ ⟨m.val - k₁, by omega⟩ : ℝ)) / 2,
        ⟨by linarith [(r₂ ⟨m.val - k₁, by omega⟩).2.1],
         by linarith [(r₂ ⟨m.val - k₁, by omega⟩).2.2]⟩⟩ := by
  ext; simp only [concatPart]; split_ifs with h
  · dsimp only
    have hmk : m.val = k₁ := Nat.le_antisymm h hm
    have hidx₁ : (⟨m.val, Nat.lt_succ_of_le h⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by ext; exact hmk
    have hidx₂ : (⟨m.val - k₁, by omega⟩ : Fin (k₂ + 1)) = 0 := by ext; simp [hmk]
    have hv₁ : (r₁ ⟨m.val, Nat.lt_succ_of_le h⟩ : ℝ) = 1 := by rw [hidx₁, hr₁]; rfl
    have hv₂ : (r₂ ⟨m.val - k₁, by omega⟩ : ℝ) = 0 := by rw [hidx₂, hr₂]; rfl
    rw [hv₁, hv₂]; norm_num
  · rfl

private lemma isPiecewiseLinearOnUnitInterval_trans {f₁ f₂ : unitInterval → E}
    (hf₁ : IsPiecewiseLinearOnUnitInterval f₁) (hf₂ : IsPiecewiseLinearOnUnitInterval f₂)
    (hglue : f₁ 1 = f₂ 0) :
    IsPiecewiseLinearOnUnitInterval
      (fun t : unitInterval ↦
        if h : (t : ℝ) ≤ 1 / 2 then
          f₁ ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩
        else
          f₂ ⟨2 * (t : ℝ) - 1, ⟨by linarith [not_le.mp h], by linarith [t.2.2]⟩⟩) := by
  obtain ⟨k₁, _, r₁, hmono₁, hr₁0, hr₁1, hlin₁⟩ := isPiecewiseLinearOnUnitInterval_pos hf₁
  obtain ⟨k₂, _, r₂, hmono₂, hr₂0, hr₂1, hlin₂⟩ := isPiecewiseLinearOnUnitInterval_pos hf₂
  let fcat : unitInterval → E := fun t ↦
    if h : (t : ℝ) ≤ 1 / 2 then
      f₁ ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩
    else
      f₂ ⟨2 * (t : ℝ) - 1, ⟨by linarith [not_le.mp h], by linarith [t.2.2]⟩⟩
  have hfcat_le : ∀ (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2),
      fcat t = f₁ ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ := by
    intro t ht; dsimp only [fcat]; split_ifs; rfl
  have hfcat_ge : ∀ (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)),
      fcat t = f₂ ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩ := by
    intro t ht; dsimp only [fcat]; split_ifs with h'
    · have hhalf : (t : ℝ) = 1 / 2 := le_antisymm h' ht
      have h1 : (⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ : unitInterval) = 1 :=
        Subtype.ext (by change 2 * (t : ℝ) = 1; linarith)
      have h0 : (⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩ : unitInterval) = 0 :=
        Subtype.ext (by change 2 * (t : ℝ) - 1 = 0; linarith)
      rw [h1, h0, hglue]
    · rfl
  refine ⟨k₁ + k₂, concatPart r₁ r₂, concatPart_mono hmono₁ hmono₂, ?_, ?_, ?_⟩
  · ext; simp [concatPart, hr₁0]
  · rw [concatPart_eq_right hr₁1 hr₂0 (Fin.last (k₁ + k₂)) (Nat.le_add_right k₁ k₂)]
    have hlast : (⟨(Fin.last (k₁ + k₂)).val - k₁, by omega⟩ : Fin (k₂ + 1)) = Fin.last k₂ := by
      ext; simp
    have hv : (r₂ ⟨(Fin.last (k₁ + k₂)).val - k₁, by omega⟩ : ℝ) = 1 := by rw [hlast, hr₂1]; rfl
    ext; change (1 + (r₂ ⟨(Fin.last (k₁ + k₂)).val - k₁, by omega⟩ : ℝ)) / 2 = 1
    rw [hv]; norm_num
  · intro i t
    by_cases hi : i.val < k₁
    · let i₁ : Fin k₁ := ⟨i.val, hi⟩
      have hcast : (concatPart r₁ r₂ i.castSucc : ℝ) = (r₁ i₁.castSucc : ℝ) / 2 := by
        simp [concatPart, Nat.le_of_lt hi, i₁]
      have hsucc : (concatPart r₁ r₂ i.succ : ℝ) = (r₁ i₁.succ : ℝ) / 2 := by
        simp [concatPart, Nat.succ_le_of_lt hi, i₁]
      let s := unitComb (concatPart r₁ r₂ i.castSucc) (concatPart r₁ r₂ i.succ) t
      have hs_val : (s : ℝ) =
          ((1 - (t : ℝ)) * (r₁ i₁.castSucc : ℝ) + (t : ℝ) * (r₁ i₁.succ : ℝ)) / 2 := by
        simp only [s, unitComb, hcast, hsucc]; ring
      have hs_le : (s : ℝ) ≤ 1 / 2 := by
        rw [hs_val]; nlinarith [(r₁ i₁.castSucc).2.2, (r₁ i₁.succ).2.2, t.2.1, t.2.2]
      have hcast_le : (concatPart r₁ r₂ i.castSucc : ℝ) ≤ 1 / 2 := by
        rw [hcast]; linarith [(r₁ i₁.castSucc).2.2]
      have hsucc_le : (concatPart r₁ r₂ i.succ : ℝ) ≤ 1 / 2 := by
        rw [hsucc]; linarith [(r₁ i₁.succ).2.2]
      change fcat s =
        (1 - (t : ℝ)) • fcat (concatPart r₁ r₂ i.castSucc) +
          (t : ℝ) • fcat (concatPart r₁ r₂ i.succ)
      rw [hfcat_le s hs_le, hfcat_le _ hcast_le, hfcat_le _ hsucc_le]
      have h2s : (⟨2 * (s : ℝ), ⟨by linarith [s.2.1], by linarith⟩⟩ : unitInterval) =
          unitComb (r₁ i₁.castSucc) (r₁ i₁.succ) t := by ext; simp only [unitComb, hs_val]; ring
      have h2c : (⟨2 * (concatPart r₁ r₂ i.castSucc : ℝ),
          ⟨by linarith [(concatPart r₁ r₂ i.castSucc).2.1], by linarith⟩⟩ : unitInterval) =
          r₁ i₁.castSucc := by ext; simp only [hcast]; ring
      have h2u : (⟨2 * (concatPart r₁ r₂ i.succ : ℝ),
          ⟨by linarith [(concatPart r₁ r₂ i.succ).2.1], by linarith⟩⟩ : unitInterval) =
          r₁ i₁.succ := by ext; simp only [hsucc]; ring
      rw [h2s, h2c, h2u]; exact hlin₁ i₁ t
    · have hik : k₁ ≤ i.val := Nat.not_lt.mp hi
      let i₂ : Fin k₂ := ⟨i.val - k₁, by omega⟩
      have hcast_eq := concatPart_eq_right hr₁1 hr₂0 i.castSucc hik
      have hsucc_eq := concatPart_eq_right hr₁1 hr₂0 i.succ (Nat.le_succ_of_le hik)
      have hidx_c : (⟨i.castSucc.val - k₁, by omega⟩ : Fin (k₂ + 1)) = i₂.castSucc := by ext; rfl
      have hidx_u : (⟨i.succ.val - k₁, by omega⟩ : Fin (k₂ + 1)) = i₂.succ := by
        ext; simp only [Fin.val_succ, i₂]; omega
      have hcast : (concatPart r₁ r₂ i.castSucc : ℝ) = (1 + (r₂ i₂.castSucc : ℝ)) / 2 := by
        rw [hcast_eq, hidx_c]
      have hsucc : (concatPart r₁ r₂ i.succ : ℝ) = (1 + (r₂ i₂.succ : ℝ)) / 2 := by
        rw [hsucc_eq, hidx_u]
      let s := unitComb (concatPart r₁ r₂ i.castSucc) (concatPart r₁ r₂ i.succ) t
      have hs_val : (s : ℝ) =
          (1 + ((1 - (t : ℝ)) * (r₂ i₂.castSucc : ℝ) + (t : ℝ) * (r₂ i₂.succ : ℝ))) / 2 := by
        simp only [s, unitComb, hcast, hsucc]; ring
      have hs_ge : 1 / 2 ≤ (s : ℝ) := by
        rw [hs_val]; nlinarith [(r₂ i₂.castSucc).2.1, (r₂ i₂.succ).2.1, t.2.1, t.2.2]
      have hcast_ge : 1 / 2 ≤ (concatPart r₁ r₂ i.castSucc : ℝ) := by
        rw [hcast]; linarith [(r₂ i₂.castSucc).2.1]
      have hsucc_ge : 1 / 2 ≤ (concatPart r₁ r₂ i.succ : ℝ) := by
        rw [hsucc]; linarith [(r₂ i₂.succ).2.1]
      change fcat s =
        (1 - (t : ℝ)) • fcat (concatPart r₁ r₂ i.castSucc) +
          (t : ℝ) • fcat (concatPart r₁ r₂ i.succ)
      rw [hfcat_ge s hs_ge, hfcat_ge _ hcast_ge, hfcat_ge _ hsucc_ge]
      have h2s : (⟨2 * (s : ℝ) - 1, ⟨by linarith, by linarith [s.2.2]⟩⟩ : unitInterval) =
          unitComb (r₂ i₂.castSucc) (r₂ i₂.succ) t := by ext; simp only [unitComb, hs_val]; ring
      have h2c : (⟨2 * (concatPart r₁ r₂ i.castSucc : ℝ) - 1,
          ⟨by linarith, by linarith [(concatPart r₁ r₂ i.castSucc).2.2]⟩⟩ : unitInterval) =
          r₂ i₂.castSucc := by ext; simp only [hcast]; ring
      have h2u : (⟨2 * (concatPart r₁ r₂ i.succ : ℝ) - 1,
          ⟨by linarith, by linarith [(concatPart r₁ r₂ i.succ).2.2]⟩⟩ : unitInterval) =
          r₂ i₂.succ := by ext; simp only [hsucc]; ring
      rw [h2s, h2c, h2u]; exact hlin₂ i₂ t

private noncomputable def clampPullback (a b : unitInterval) (hab : (a : ℝ) < (b : ℝ))
    (x : unitInterval) : unitInterval :=
  ⟨(max (a : ℝ) (min (b : ℝ) (x : ℝ)) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)),
    ⟨div_nonneg (sub_nonneg.mpr (le_max_left _ _)) (sub_nonneg.mpr hab.le),
     (div_le_one (sub_pos.mpr hab)).mpr
       (sub_le_sub_right (max_le hab.le (min_le_left _ _)) _)⟩⟩

private lemma unitComb_clampPullback (a b : unitInterval) (hab : (a : ℝ) < (b : ℝ))
    (x : unitInterval) :
    unitComb a b (clampPullback a b hab x) =
      ⟨max (a : ℝ) (min (b : ℝ) (x : ℝ)),
        ⟨le_trans a.2.1 (le_max_left _ _),
         le_trans (max_le hab.le (min_le_left _ _)) b.2.2⟩⟩ := by
  have hne : (b : ℝ) - (a : ℝ) ≠ 0 := sub_ne_zero.mpr hab.ne'
  ext; simp only [unitComb, clampPullback]; field_simp; ring

private lemma affine_subsegment_eval {f : unitInterval → E} {x₀ x₁ : unitInterval}
    (hx : (x₀ : ℝ) ≤ (x₁ : ℝ))
    (hlin : ∀ t : unitInterval,
      f (unitComb x₀ x₁ t) = (1 - (t : ℝ)) • f x₀ + (t : ℝ) • f x₁)
    {u₀ u₁ : unitInterval} (hu₀_lo : (x₀ : ℝ) ≤ (u₀ : ℝ)) (hu : (u₀ : ℝ) ≤ (u₁ : ℝ))
    (hu₁_hi : (u₁ : ℝ) ≤ (x₁ : ℝ)) (t : unitInterval) :
    f (unitComb u₀ u₁ t) = (1 - (t : ℝ)) • f u₀ + (t : ℝ) • f u₁ := by
  rcases eq_or_lt_of_le hx with hxeq | hxlt
  · have hu₀_eq : u₀ = x₀ := Subtype.ext (le_antisymm (hxeq ▸ le_trans hu hu₁_hi) hu₀_lo)
    have hu₁_eq : u₁ = x₀ := Subtype.ext (le_antisymm (hxeq ▸ hu₁_hi) (le_trans hu₀_lo hu))
    have hc_eq : unitComb u₀ u₁ t = x₀ := by ext; simp [unitComb, hu₀_eq, hu₁_eq]; ring
    rw [hc_eq, hu₀_eq, hu₁_eq, ← add_smul, sub_add_cancel, one_smul]
  · have hne : (x₁ : ℝ) - (x₀ : ℝ) ≠ 0 := sub_ne_zero.mpr hxlt.ne'
    let τ₀ : unitInterval :=
      ⟨((u₀ : ℝ) - (x₀ : ℝ)) / ((x₁ : ℝ) - (x₀ : ℝ)),
        ⟨div_nonneg (sub_nonneg.mpr hu₀_lo) (sub_nonneg.mpr hx),
         (div_le_one (sub_pos.mpr hxlt)).mpr (sub_le_sub_right (le_trans hu hu₁_hi) _)⟩⟩
    let τ₁ : unitInterval :=
      ⟨((u₁ : ℝ) - (x₀ : ℝ)) / ((x₁ : ℝ) - (x₀ : ℝ)),
        ⟨div_nonneg (sub_nonneg.mpr (le_trans hu₀_lo hu)) (sub_nonneg.mpr hx),
         (div_le_one (sub_pos.mpr hxlt)).mpr (sub_le_sub_right hu₁_hi _)⟩⟩
    let τ : unitInterval := unitComb τ₀ τ₁ t
    have hu₀_comb : unitComb x₀ x₁ τ₀ = u₀ := by ext; simp only [unitComb, τ₀]; field_simp; ring
    have hu₁_comb : unitComb x₀ x₁ τ₁ = u₁ := by ext; simp only [unitComb, τ₁]; field_simp; ring
    have hu_comb : unitComb x₀ x₁ τ = unitComb u₀ u₁ t := by
      ext; simp only [unitComb, τ, τ₀, τ₁]; field_simp; ring
    rw [← hu_comb, hlin τ, ← hu₀_comb, hlin τ₀, ← hu₁_comb, hlin τ₁]
    simp only [τ, unitComb]; module

private lemma isPiecewiseLinearOnUnitInterval_subpath_of_le {f : unitInterval → E}
    (hf : IsPiecewiseLinearOnUnitInterval f) {a b : unitInterval} (hab : a ≤ b) :
    IsPiecewiseLinearOnUnitInterval (fun t : unitInterval ↦ f (Set.Icc.convexComb a b t)) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hconst : (fun t : unitInterval ↦ f (Set.Icc.convexComb a a t)) = fun _ ↦ f a := by
      ext t
      rw [Set.Icc.convexComb_eq]
    rw [hconst]
    exact isPiecewiseLinearOnUnitInterval_const (f a)
  · obtain ⟨k, r, hmono, hr0, hr1, hlin⟩ := hf
    have hab_real : (a : ℝ) ≤ (b : ℝ) := hab_lt.le
    refine ⟨k, fun j ↦ clampPullback a b hab_lt (r j), ?_, ?_, ?_, ?_⟩
    · intro j₁ j₂ hj
      rw [← Subtype.coe_le_coe]
      simp only [clampPullback]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (max_le_max_left (a : ℝ) (min_le_min_left (b : ℝ) (hmono hj))) (a : ℝ))
        (sub_nonneg.mpr hab_real)
    · apply Subtype.ext
      have hr0_val : (r 0 : ℝ) = 0 := congrArg Subtype.val hr0
      have h0a : (r 0 : ℝ) ≤ (a : ℝ) := by rw [hr0_val]; exact a.2.1
      change (max (a : ℝ) (min (b : ℝ) (r 0 : ℝ)) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) = 0
      rw [min_eq_right (le_trans h0a hab_real), max_eq_left h0a, sub_self, zero_div]
    · apply Subtype.ext
      have hr1_val : (r (Fin.last k) : ℝ) = 1 := congrArg Subtype.val hr1
      have hb1 : (b : ℝ) ≤ (r (Fin.last k) : ℝ) := by rw [hr1_val]; exact b.2.2
      have hne : (b : ℝ) - (a : ℝ) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hab_lt.ne')
      change (max (a : ℝ) (min (b : ℝ) (r (Fin.last k) : ℝ)) - (a : ℝ)) /
        ((b : ℝ) - (a : ℝ)) = 1
      rw [min_eq_left hb1, max_eq_right hab_real, div_self hne]
    · intro i t
      let s₀ := clampPullback a b hab_lt (r i.castSucc)
      let s₁ := clampPullback a b hab_lt (r i.succ)
      let u₀ := unitComb a b s₀
      let u₁ := unitComb a b s₁
      have hu₀_val : (u₀ : ℝ) = max (a : ℝ) (min (b : ℝ) (r i.castSucc : ℝ)) :=
        congrArg Subtype.val (unitComb_clampPullback a b hab_lt (r i.castSucc))
      have hu₁_val : (u₁ : ℝ) = max (a : ℝ) (min (b : ℝ) (r i.succ : ℝ)) :=
        congrArg Subtype.val (unitComb_clampPullback a b hab_lt (r i.succ))
      have hcomb_eq : Set.Icc.convexComb a b (unitComb s₀ s₁ t) = unitComb u₀ u₁ t := by
        ext; simp only [Set.Icc.coe_convexComb, unitComb, u₀, u₁]; ring
      change f (Set.Icc.convexComb a b (unitComb s₀ s₁ t)) =
        (1 - (t : ℝ)) • f (Set.Icc.convexComb a b s₀) + (t : ℝ) • f (Set.Icc.convexComb a b s₁)
      rw [hcomb_eq]
      change f (unitComb u₀ u₁ t) = (1 - (t : ℝ)) • f u₀ + (t : ℝ) • f u₁
      have hr_le : (r i.castSucc : ℝ) ≤ (r i.succ : ℝ) := hmono (Fin.castSucc_le_succ i)
      by_cases hhi : (r i.succ : ℝ) ≤ (a : ℝ)
      · have hu₀_a : u₀ = a := Subtype.ext (by
          rw [hu₀_val, min_eq_right (le_trans (le_trans hr_le hhi) hab_real),
            max_eq_left (le_trans hr_le hhi)])
        have hu₁_a : u₁ = a := Subtype.ext (by
          rw [hu₁_val, min_eq_right (le_trans hhi hab_real), max_eq_left hhi])
        have hc_a : unitComb u₀ u₁ t = a := by ext; simp [unitComb, hu₀_a, hu₁_a]; ring
        rw [hc_a, hu₀_a, hu₁_a, ← add_smul, sub_add_cancel, one_smul]
      · by_cases hlo : (b : ℝ) ≤ (r i.castSucc : ℝ)
        · have hu₀_b : u₀ = b := Subtype.ext (by
            rw [hu₀_val, min_eq_left hlo, max_eq_right hab_real])
          have hu₁_b : u₁ = b := Subtype.ext (by
            rw [hu₁_val, min_eq_left (le_trans hlo hr_le), max_eq_right hab_real])
          have hc_b : unitComb u₀ u₁ t = b := by ext; simp [unitComb, hu₀_b, hu₁_b]; ring
          rw [hc_b, hu₀_b, hu₁_b, ← add_smul, sub_add_cancel, one_smul]
        · push Not at hhi hlo
          have hu₀_lo : (r i.castSucc : ℝ) ≤ (u₀ : ℝ) := by
            rw [hu₀_val, min_eq_right hlo.le]; exact le_max_right _ _
          have hu_le : (u₀ : ℝ) ≤ (u₁ : ℝ) := by
            rw [hu₀_val, hu₁_val]; exact max_le_max_left _ (min_le_min_left _ hr_le)
          have hu₁_hi : (u₁ : ℝ) ≤ (r i.succ : ℝ) := by
            rw [hu₁_val]; exact max_le (le_of_lt hhi) (min_le_right _ _)
          exact affine_subsegment_eval hr_le (hlin i) hu₀_lo hu_le hu₁_hi t

private lemma isPiecewiseLinearOnUnitInterval_subpath {f : unitInterval → E}
    (hf : IsPiecewiseLinearOnUnitInterval f) (a b : unitInterval) :
    IsPiecewiseLinearOnUnitInterval (fun t : unitInterval ↦ f (Set.Icc.convexComb a b t)) := by
  by_cases hab : a ≤ b
  · exact isPiecewiseLinearOnUnitInterval_subpath_of_le hf hab
  · have hba : b ≤ a := le_of_not_ge hab
    have hsymm :
        (fun t : unitInterval ↦ f (Set.Icc.convexComb a b t)) =
          fun t : unitInterval ↦ f (Set.Icc.convexComb b a (unitInterval.symm t)) := by
      ext t; rw [Set.Icc.convexComb_symm]
    rw [hsymm]
    exact isPiecewiseLinearOnUnitInterval_symm
      (isPiecewiseLinearOnUnitInterval_subpath_of_le hf hba)

end PiecewiseLinearUnitInterval

section PiecewiseLinearPaths

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A continuous path `γ : Path x y` in a real topological vector space `E` is piecewise linear
if its underlying map `I → E` is piecewise linear on `unitInterval`. -/
def IsPiecewiseLinear {x y : E} (γ : Path x y) : Prop :=
  IsPiecewiseLinearOnUnitInterval γ

/-- Definitional unfolding of `Path.IsPiecewiseLinear`. -/
lemma isPiecewiseLinear_def {x y : E} (γ : Path x y) :
    γ.IsPiecewiseLinear ↔ IsPiecewiseLinearOnUnitInterval γ := Iff.rfl

/-- A continuous path `γ : Path x y` in a subset `P ⊆ E` is subspace-piecewise linear if its
composition with the subtype coercion `P → E` is piecewise linear on `unitInterval`. -/
def IsSubspacePiecewiseLinear {P : Set E} {x y : P} (γ : Path x y) : Prop :=
  IsPiecewiseLinearOnUnitInterval (fun t : unitInterval ↦ (γ t : E))

/-- Definitional unfolding of `Path.IsSubspacePiecewiseLinear`. -/
lemma isSubspacePiecewiseLinear_def {P : Set E} {x y : P} (γ : Path x y) :
    γ.IsSubspacePiecewiseLinear ↔
      IsPiecewiseLinearOnUnitInterval (fun t : unitInterval ↦ (γ t : E)) := Iff.rfl

/-- The constant path `Path.refl x` is piecewise linear. -/
theorem IsPiecewiseLinear.refl {x : E} : (Path.refl x).IsPiecewiseLinear :=
  isPiecewiseLinearOnUnitInterval_const x

/-- The constant path `Path.refl x` in a subset `P ⊆ E` is subspace-piecewise linear. -/
theorem IsSubspacePiecewiseLinear.refl {P : Set E} {x : P} :
    (Path.refl x).IsSubspacePiecewiseLinear :=
  isPiecewiseLinearOnUnitInterval_const (x : E)

/-- Reversing a piecewise linear path yields a piecewise linear path. -/
theorem IsPiecewiseLinear.symm {x y : E} {γ : Path x y} (h : γ.IsPiecewiseLinear) :
    γ.symm.IsPiecewiseLinear := isPiecewiseLinearOnUnitInterval_symm h

/-- Reversing a subspace-piecewise linear path yields a subspace-piecewise linear path. -/
theorem IsSubspacePiecewiseLinear.symm {P : Set E} {x y : P} {γ : Path x y}
    (h : γ.IsSubspacePiecewiseLinear) : γ.symm.IsSubspacePiecewiseLinear :=
  isPiecewiseLinearOnUnitInterval_symm h

/-- Concatenating two piecewise linear paths yields a piecewise linear path. -/
theorem IsPiecewiseLinear.trans {x y z : E} {γ₁ : Path x y} {γ₂ : Path y z}
    (h₁ : γ₁.IsPiecewiseLinear) (h₂ : γ₂.IsPiecewiseLinear) :
    (γ₁.trans γ₂).IsPiecewiseLinear := by
  have hglue : γ₁ 1 = γ₂ 0 := by rw [γ₁.target, γ₂.source]
  have heq :
      (γ₁.trans γ₂ : unitInterval → E) =
        fun t : unitInterval ↦
          if h : (t : ℝ) ≤ 1 / 2 then
            γ₁ ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩
          else
            γ₂ ⟨2 * (t : ℝ) - 1, ⟨by linarith [not_le.mp h], by linarith [t.2.2]⟩⟩ := by
    ext t; simp only [Path.trans_apply]
  rw [isPiecewiseLinear_def, heq]
  exact isPiecewiseLinearOnUnitInterval_trans h₁ h₂ hglue

/-- Concatenating two subspace-piecewise linear paths yields a subspace-piecewise linear path. -/
theorem IsSubspacePiecewiseLinear.trans {P : Set E} {x y z : P} {γ₁ : Path x y} {γ₂ : Path y z}
    (h₁ : γ₁.IsSubspacePiecewiseLinear) (h₂ : γ₂.IsSubspacePiecewiseLinear) :
    (γ₁.trans γ₂).IsSubspacePiecewiseLinear := by
  have hglue : (γ₁ 1 : E) = (γ₂ 0 : E) := by rw [γ₁.target, γ₂.source]
  have heq :
      (fun t : unitInterval ↦ ((γ₁.trans γ₂) t : E)) =
        fun t : unitInterval ↦
          if h : (t : ℝ) ≤ 1 / 2 then
            (γ₁ ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ : E)
          else
            (γ₂ ⟨2 * (t : ℝ) - 1, ⟨by linarith [not_le.mp h], by linarith [t.2.2]⟩⟩ : E) := by
    ext t; simp only [Path.trans_apply]; split_ifs
    · rfl
    · rfl
  rw [isSubspacePiecewiseLinear_def, heq]
  exact isPiecewiseLinearOnUnitInterval_trans h₁ h₂ hglue

/-- Restricting a piecewise linear path to a subpath `γ.subpath a b` yields a piecewise linear
path. -/
theorem IsPiecewiseLinear.subpath {x y : E} {γ : Path x y} (h : γ.IsPiecewiseLinear)
    (a b : unitInterval) : (γ.subpath a b).IsPiecewiseLinear :=
  isPiecewiseLinearOnUnitInterval_subpath h a b

/-- Restricting a subspace-piecewise linear path to a subpath `γ.subpath a b` yields a
subspace-piecewise linear path. -/
theorem IsSubspacePiecewiseLinear.subpath {P : Set E} {x y : P} {γ : Path x y}
    (h : γ.IsSubspacePiecewiseLinear) (a b : unitInterval) :
    (γ.subpath a b).IsSubspacePiecewiseLinear :=
  isPiecewiseLinearOnUnitInterval_subpath h a b

end PiecewiseLinearPaths

section RelationLifting

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pointwise lifting of a binary relation `R : X → Y → Prop` to a pair of paths
`γ₁ : Path x₁ x₂` and `γ₂ : Path y₁ y₂`. -/
def RelLift (R : X → Y → Prop) {x₁ x₂ : X} {y₁ y₂ : Y}
    (γ₁ : Path x₁ x₂) (γ₂ : Path y₁ y₂) : Prop :=
  ∀ t : unitInterval, R (γ₁ t) (γ₂ t)

/-- Definitional unfolding of `Path.RelLift`. -/
lemma relLift_def (R : X → Y → Prop) {x₁ x₂ : X} {y₁ y₂ : Y}
    (γ₁ : Path x₁ x₂) (γ₂ : Path y₁ y₂) :
    RelLift R γ₁ γ₂ ↔ ∀ t : unitInterval, R (γ₁ t) (γ₂ t) := Iff.rfl

/-- Characterization of `Path.RelLift` as pointwise membership in the relation at every time
`t ∈ I`. -/
@[simp]
theorem relLift_iff {R : X → Y → Prop} {x₁ x₂ : X} {y₁ y₂ : Y}
    {γ₁ : Path x₁ x₂} {γ₂ : Path y₁ y₂} :
    RelLift R γ₁ γ₂ ↔ ∀ t : unitInterval, R (γ₁ t) (γ₂ t) := Iff.rfl

/-- Constant paths between `R`-related points are `RelLift R`-related. -/
theorem RelLift.refl {R : X → Y → Prop} {x : X} {y : Y} (h : R x y) :
    RelLift R (Path.refl x) (Path.refl y) := fun _ ↦ h

/-- A reflexive relation lifts reflexively to every path. -/
theorem RelLift.refl_rel {R : X → X → Prop} (hR : ∀ x, R x x) {x₁ x₂ : X} (γ : Path x₁ x₂) :
    RelLift R γ γ := fun t ↦ hR (γ t)

/-- Reversing both paths preserves `RelLift R`. -/
theorem RelLift.symm {R : X → Y → Prop} {x₁ x₂ : X} {y₁ y₂ : Y}
    {γ₁ : Path x₁ x₂} {γ₂ : Path y₁ y₂} (h : RelLift R γ₁ γ₂) :
    RelLift R γ₁.symm γ₂.symm := fun t ↦ h (unitInterval.symm t)

/-- A symmetric relation lifts symmetrically. -/
theorem RelLift.symm_rel {R : X → X → Prop} (hR : ∀ x y, R x y → R y x) {x₁ x₂ y₁ y₂ : X}
    {γ₁ : Path x₁ x₂} {γ₂ : Path y₁ y₂} (h : RelLift R γ₁ γ₂) :
    RelLift R γ₂ γ₁ := fun t ↦ hR _ _ (h t)

/-- Relational composition of `RelLift R` and `RelLift S` yields `RelLift T` whenever `R` and `S`
compose into `T`. -/
theorem RelLift.trans_rel {R : X → Y → Prop} {S : Y → Z → Prop} {T : X → Z → Prop}
    (hRST : ∀ x y z, R x y → S y z → T x z)
    {x₁ x₂ : X} {y₁ y₂ : Y} {z₁ z₂ : Z}
    {γ₁ : Path x₁ x₂} {γ₂ : Path y₁ y₂} {γ₃ : Path z₁ z₂}
    (h₁ : RelLift R γ₁ γ₂) (h₂ : RelLift S γ₂ γ₃) :
    RelLift T γ₁ γ₃ := fun t ↦ hRST _ _ _ (h₁ t) (h₂ t)

/-- Concatenation of paths preserves `RelLift R`. -/
theorem RelLift.trans {R : X → Y → Prop} {x₁ x₂ x₃ : X} {y₁ y₂ y₃ : Y}
    {γ₁ : Path x₁ x₂} {γ₂ : Path x₂ x₃} {δ₁ : Path y₁ y₂} {δ₂ : Path y₂ y₃}
    (h₁ : RelLift R γ₁ δ₁) (h₂ : RelLift R γ₂ δ₂) :
    RelLift R (γ₁.trans γ₂) (δ₁.trans δ₂) := by
  intro t; simp only [Path.trans_apply]; split_ifs
  · exact h₁ _
  · exact h₂ _

/-- Subpath restriction preserves `RelLift R`. -/
theorem RelLift.subpath {R : X → Y → Prop} {x₁ x₂ : X} {y₁ y₂ : Y}
    {γ₁ : Path x₁ x₂} {γ₂ : Path y₁ y₂} (h : RelLift R γ₁ γ₂) (a b : unitInterval) :
    RelLift R (γ₁.subpath a b) (γ₂.subpath a b) :=
  fun t ↦ h (Set.Icc.convexComb a b t)

end RelationLifting

section RealWitness

private noncomputable def realSegPath (a b : ℝ) : Path a b :=
  Path.ofLine (f := fun t : ℝ ↦ (1 - t) * a + t * b) (by fun_prop) (by simp) (by simp)

private lemma realSegPath_apply (a b : ℝ) (t : unitInterval) :
    realSegPath a b t = (1 - (t : ℝ)) * a + (t : ℝ) * b := rfl

private lemma realSegPath_isPiecewiseLinear (a b : ℝ) : (realSegPath a b).IsPiecewiseLinear := by
  have heq : (realSegPath a b : unitInterval → ℝ) =
      fun t : unitInterval ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b := by
    ext t; simp [realSegPath_apply, smul_eq_mul]
  rw [isPiecewiseLinear_def, heq]; exact isPiecewiseLinearOnUnitInterval_segment a b

/-- Non-degenerate witness on `ℝ`: the two-segment tent path from `0` to `1` via `2` at `t = 1 / 2`
is piecewise linear, non-affine, and dominates the straight-line path from `0` to `1` under
`Path.RelLift (· ≤ ·)`. -/
theorem exists_nondegenerate_piecewiseLinear_real_witness :
    ∃ (γ₀ γ₁ : Path (0 : ℝ) 1),
      γ₀.IsPiecewiseLinear ∧ γ₁.IsPiecewiseLinear ∧
      γ₁ ⟨1 / 2, by norm_num⟩ = 2 ∧ γ₀ ≠ γ₁ ∧ RelLift (· ≤ ·) γ₀ γ₁ := by
  let γ₀ : Path (0 : ℝ) 1 := realSegPath 0 1
  let γ₁ : Path (0 : ℝ) 1 := (realSegPath 0 2).trans (realSegPath 2 1)
  have hhalf : γ₁ ⟨1 / 2, by norm_num⟩ = 2 := by simp [γ₁, realSegPath, Path.trans_apply]
  have hne : γ₀ ≠ γ₁ := by
    intro h
    have hval : γ₀ ⟨1 / 2, by norm_num⟩ = γ₁ ⟨1 / 2, by norm_num⟩ := by rw [h]
    have h0 : γ₀ ⟨1 / 2, by norm_num⟩ = 1 / 2 := by simp [γ₀, realSegPath_apply]
    linarith
  have hrel : RelLift (· ≤ ·) γ₀ γ₁ := by
    intro t; simp only [γ₀, γ₁, realSegPath_apply, Path.trans_apply]
    split_ifs with ht
    · nlinarith [t.2.1]
    · nlinarith [t.2.2]
  exact ⟨γ₀, γ₁, realSegPath_isPiecewiseLinear 0 1,
    (realSegPath_isPiecewiseLinear 0 2).trans (realSegPath_isPiecewiseLinear 2 1),
    hhalf, hne, hrel⟩

end RealWitness

end Path
