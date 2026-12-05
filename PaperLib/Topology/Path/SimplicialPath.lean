module

public import PaperLib.Geometry.Convex.SimplicialComplexPartition
public import PaperLib.Topology.Path.PiecewiseLinear

import Mathlib.Data.Finset.Order

/-!
# Simplicial Paths in Geometric Simplicial Complexes

This module defines simplicial paths `Path.IsSimplicial` in the underlying space `K.space` of a
geometric simplicial complex `K` and establishes their closure under constant paths, reversal,
concatenation, and subpath restriction.

## Main declarations

- `Path.IsSimplicial`, `Path.isSimplicial_def`: a path `γ : Path x y` in `K.space` is simplicial
  if there exists a strictly increasing partition `0 = s 0 < s 1 < … < s k = 1` of `unitInterval`
  such that `γ` maps each open subinterval `(s i, s (i + 1))` into the algebraic relative interior
  `Geometry.simplexRelint 𝕜 (τ i)` of a face `τ i ∈ K.faces`.
- `Path.IsSimplicial.refl`, `Path.IsSimplicial.symm`, `Path.IsSimplicial.trans`,
  `Path.IsSimplicial.subpath`: algebraic closure of simplicial paths under constant paths,
  path reversal, path concatenation, and subpath restriction.
-/

public section

open Finset Set
open scoped unitInterval

namespace Path

section SimplicialPathDefs

variable {𝕜 : Type*} {E : Type*} [Ring 𝕜] [LinearOrder 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

variable (𝕜) in
/-- A continuous path `γ : Path x y` in `K.space` is simplicial if there exists a strictly
increasing partition `0 = s 0 < s 1 < … < s k = 1` of `unitInterval` and faces
`τ 0, …, τ (k - 1) ∈ K.faces` such that `γ` maps each open subinterval `(s i, s (i + 1))` into
`Geometry.simplexRelint 𝕜 (τ i)`. -/
@[expose] def IsSimplicial (K : Geometry.SimplicialComplex 𝕜 E) {x y : K.space}
    (γ : Path x y) : Prop :=
  ∃ (k : ℕ) (s : Fin (k + 1) → unitInterval) (τ : Fin k → Finset E),
    StrictMono s ∧ s 0 = 0 ∧ s (Fin.last k) = 1 ∧
      (∀ i : Fin k, τ i ∈ K.faces) ∧
      ∀ (i : Fin k) (t : unitInterval),
        (s i.castSucc : ℝ) < (t : ℝ) → (t : ℝ) < (s i.succ : ℝ) →
          (γ t : E) ∈ Geometry.simplexRelint 𝕜 (τ i)

variable (𝕜) in
/-- Definitional unfolding of `Path.IsSimplicial`. -/
theorem isSimplicial_def (K : Geometry.SimplicialComplex 𝕜 E) {x y : K.space}
    (γ : Path x y) :
    γ.IsSimplicial 𝕜 K ↔
      ∃ (k : ℕ) (s : Fin (k + 1) → unitInterval) (τ : Fin k → Finset E),
        StrictMono s ∧ s 0 = 0 ∧ s (Fin.last k) = 1 ∧
          (∀ i : Fin k, τ i ∈ K.faces) ∧
          ∀ (i : Fin k) (t : unitInterval),
            (s i.castSucc : ℝ) < (t : ℝ) → (t : ℝ) < (s i.succ : ℝ) →
              (γ t : E) ∈ Geometry.simplexRelint 𝕜 (τ i) :=
  Iff.rfl

private lemma isSimplicial_pos {K : Geometry.SimplicialComplex 𝕜 E} {x y : K.space}
    {γ : Path x y} (h : γ.IsSimplicial 𝕜 K) :
    ∃ (k : ℕ), 0 < k ∧ ∃ (s : Fin (k + 1) → unitInterval) (τ : Fin k → Finset E),
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last k) = 1 ∧
        (∀ i : Fin k, τ i ∈ K.faces) ∧
        ∀ (i : Fin k) (t : unitInterval),
          (s i.castSucc : ℝ) < (t : ℝ) → (t : ℝ) < (s i.succ : ℝ) →
            (γ t : E) ∈ Geometry.simplexRelint 𝕜 (τ i) := by
  obtain ⟨k, s, τ, hmono, hs0, hs1, hfaces, hmem⟩ := h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h01 : (0 : unitInterval) = 1 := by rw [← hs0, ← hs1]; rfl
    exact False.elim (zero_ne_one h01)
  · exact ⟨k, hk, s, τ, hmono, hs0, hs1, hfaces, hmem⟩

private lemma isSimplicial_of_pointwise_eq {K : Geometry.SimplicialComplex 𝕜 E} {x y : K.space}
    {γ₁ γ₂ : Path x y} (heq : ∀ t : unitInterval, γ₁ t = γ₂ t)
    (h : γ₁.IsSimplicial 𝕜 K) : γ₂.IsSimplicial 𝕜 K := by
  obtain ⟨k, s, τ, hmono, hs0, hs1, hfaces, hmem⟩ := h
  refine ⟨k, s, τ, hmono, hs0, hs1, hfaces, fun i t ht0 ht1 ↦ ?_⟩
  rw [← heq t]
  exact hmem i t ht0 ht1

/-- Reversing a simplicial path yields a simplicial path. -/
theorem IsSimplicial.symm {K : Geometry.SimplicialComplex 𝕜 E} {x y : K.space}
    {γ : Path x y} (h : γ.IsSimplicial 𝕜 K) :
    γ.symm.IsSimplicial 𝕜 K := by
  obtain ⟨k, s, τ, hmono, hs0, hs1, hfaces, hmem⟩ := h
  refine ⟨k, fun j ↦ unitInterval.symm (s (Fin.rev j)), fun i ↦ τ (Fin.rev i),
    ?_, ?_, ?_, fun i ↦ hfaces (Fin.rev i), ?_⟩
  · intro j₁ j₂ hj
    rw [← Subtype.coe_lt_coe]
    simp only [unitInterval.coe_symm_eq, sub_lt_sub_iff_left]
    exact hmono (Fin.rev_lt_rev.mpr hj)
  · simp [hs1]
  · simp [hs0]
  · intro i t ht0 ht1
    dsimp only
    let j : Fin k := Fin.rev i
    have hcast : Fin.rev i.castSucc = j.succ := Fin.rev_castSucc i
    have hsucc : Fin.rev i.succ = j.castSucc := Fin.rev_succ i
    simp only [hcast, hsucc, unitInterval.coe_symm_eq] at ht0 ht1
    have hs_lo : (s j.castSucc : ℝ) < (unitInterval.symm t : ℝ) := by
      simp only [unitInterval.coe_symm_eq]; linarith
    have hs_hi : (unitInterval.symm t : ℝ) < (s j.succ : ℝ) := by
      simp only [unitInterval.coe_symm_eq]; linarith
    exact hmem j (unitInterval.symm t) hs_lo hs_hi

private noncomputable def concatSimplicialPart {k₁ k₂ : ℕ}
    (s₁ : Fin (k₁ + 1) → unitInterval) (s₂ : Fin (k₂ + 1) → unitInterval)
    (m : Fin (k₁ + k₂ + 1)) : unitInterval :=
  if h : m.val ≤ k₁ then
    ⟨(s₁ ⟨m.val, Nat.lt_succ_of_le h⟩ : ℝ) / 2,
      ⟨by linarith [(s₁ ⟨m.val, Nat.lt_succ_of_le h⟩).2.1],
       by linarith [(s₁ ⟨m.val, Nat.lt_succ_of_le h⟩).2.2]⟩⟩
  else
    ⟨(1 + (s₂ ⟨m.val - k₁, by omega⟩ : ℝ)) / 2,
      ⟨by linarith [(s₂ ⟨m.val - k₁, by omega⟩).2.1],
       by linarith [(s₂ ⟨m.val - k₁, by omega⟩).2.2]⟩⟩

private lemma concatSimplicialPart_strictMono {k₁ k₂ : ℕ}
    {s₁ : Fin (k₁ + 1) → unitInterval} {s₂ : Fin (k₂ + 1) → unitInterval}
    (hmono₁ : StrictMono s₁) (hmono₂ : StrictMono s₂)
    (hs₁1 : s₁ (Fin.last k₁) = 1) (hs₂0 : s₂ 0 = 0) :
    StrictMono (concatSimplicialPart s₁ s₂) := by
  intro m₁ m₂ hm
  rw [← Subtype.coe_lt_coe]
  simp only [concatSimplicialPart]
  split_ifs with h₁ h₂ h₂
  · have hlt : (⟨m₁.val, Nat.lt_succ_of_le h₁⟩ : Fin (k₁ + 1)) < ⟨m₂.val, Nat.lt_succ_of_le h₂⟩ :=
      Fin.mk_lt_mk.mpr hm
    linarith [show (s₁ ⟨m₁.val, Nat.lt_succ_of_le h₁⟩ : ℝ) <
      (s₁ ⟨m₂.val, Nat.lt_succ_of_le h₂⟩ : ℝ) from hmono₁ hlt]
  · have hle1 : (s₁ ⟨m₁.val, Nat.lt_succ_of_le h₁⟩ : ℝ) ≤ (s₁ (Fin.last k₁) : ℝ) :=
      hmono₁.monotone (Fin.mk_le_mk.mpr h₁)
    have h1_val : (s₁ (Fin.last k₁) : ℝ) = 1 := congrArg Subtype.val hs₁1
    have hpos : 0 < m₂.val - k₁ := Nat.sub_pos_of_lt (Nat.not_le.mp h₂)
    have h0_lt : (0 : Fin (k₂ + 1)) < ⟨m₂.val - k₁, by omega⟩ :=
      Fin.mk_lt_mk.mpr hpos
    have h0_val : (s₂ 0 : ℝ) = 0 := congrArg Subtype.val hs₂0
    have hlt2 : (0 : ℝ) < (s₂ ⟨m₂.val - k₁, by omega⟩ : ℝ) := by
      rw [← h0_val]; exact hmono₂ h0_lt
    linarith
  · omega
  · have hlt : (⟨m₁.val - k₁, by omega⟩ : Fin (k₂ + 1)) < ⟨m₂.val - k₁, by omega⟩ :=
      Fin.mk_lt_mk.mpr (Nat.sub_lt_sub_right (Nat.le_of_not_ge h₁) hm)
    linarith [show (s₂ ⟨m₁.val - k₁, by omega⟩ : ℝ) <
      (s₂ ⟨m₂.val - k₁, by omega⟩ : ℝ) from hmono₂ hlt]

private lemma concatSimplicialPart_eq_right {k₁ k₂ : ℕ}
    {s₁ : Fin (k₁ + 1) → unitInterval} {s₂ : Fin (k₂ + 1) → unitInterval}
    (hs₁ : s₁ (Fin.last k₁) = 1) (hs₂ : s₂ 0 = 0)
    (m : Fin (k₁ + k₂ + 1)) (hm : k₁ ≤ m.val) :
    concatSimplicialPart s₁ s₂ m =
      ⟨(1 + (s₂ ⟨m.val - k₁, by omega⟩ : ℝ)) / 2,
        ⟨by linarith [(s₂ ⟨m.val - k₁, by omega⟩).2.1],
         by linarith [(s₂ ⟨m.val - k₁, by omega⟩).2.2]⟩⟩ := by
  ext
  simp only [concatSimplicialPart]
  split_ifs with h
  · dsimp only
    have hmk : m.val = k₁ := Nat.le_antisymm h hm
    have hidx₁ : (⟨m.val, Nat.lt_succ_of_le h⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by ext; exact hmk
    have hidx₂ : (⟨m.val - k₁, by omega⟩ : Fin (k₂ + 1)) = 0 := by ext; simp [hmk]
    have hv₁ : (s₁ ⟨m.val, Nat.lt_succ_of_le h⟩ : ℝ) = 1 := by rw [hidx₁, hs₁]; rfl
    have hv₂ : (s₂ ⟨m.val - k₁, by omega⟩ : ℝ) = 0 := by rw [hidx₂, hs₂]; rfl
    rw [hv₁, hv₂]; norm_num
  · rfl

/-- Concatenating two simplicial paths yields a simplicial path. -/
theorem IsSimplicial.trans {K : Geometry.SimplicialComplex 𝕜 E} {x y z : K.space}
    {γ₁ : Path x y} {γ₂ : Path y z}
    (h₁ : γ₁.IsSimplicial 𝕜 K) (h₂ : γ₂.IsSimplicial 𝕜 K) :
    (γ₁.trans γ₂).IsSimplicial 𝕜 K := by
  obtain ⟨k₁, _, s₁, τ₁, hmono₁, hs₁0, hs₁1, hfaces₁, hmem₁⟩ := isSimplicial_pos h₁
  obtain ⟨k₂, _, s₂, τ₂, hmono₂, hs₂0, hs₂1, hfaces₂, hmem₂⟩ := isSimplicial_pos h₂
  let τ : Fin (k₁ + k₂) → Finset E := fun i ↦
    if h : i.val < k₁ then τ₁ ⟨i.val, h⟩ else τ₂ ⟨i.val - k₁, by omega⟩
  refine ⟨k₁ + k₂, concatSimplicialPart s₁ s₂, τ,
    concatSimplicialPart_strictMono hmono₁ hmono₂ hs₁1 hs₂0, ?_, ?_, ?_, ?_⟩
  · ext; simp [concatSimplicialPart, hs₁0]
  · rw [concatSimplicialPart_eq_right hs₁1 hs₂0 (Fin.last (k₁ + k₂)) (Nat.le_add_right k₁ k₂)]
    have hlast : (⟨(Fin.last (k₁ + k₂)).val - k₁, by omega⟩ : Fin (k₂ + 1)) = Fin.last k₂ := by
      ext; simp
    have hv : (s₂ ⟨(Fin.last (k₁ + k₂)).val - k₁, by omega⟩ : ℝ) = 1 := by rw [hlast, hs₂1]; rfl
    ext; change (1 + (s₂ ⟨(Fin.last (k₁ + k₂)).val - k₁, by omega⟩ : ℝ)) / 2 = 1
    rw [hv]; norm_num
  · intro i
    dsimp only [τ]
    split_ifs with hi
    · exact hfaces₁ ⟨i.val, hi⟩
    · exact hfaces₂ ⟨i.val - k₁, by omega⟩
  · intro i t ht0 ht1
    by_cases hi : i.val < k₁
    · let i₁ : Fin k₁ := ⟨i.val, hi⟩
      have hcast : (concatSimplicialPart s₁ s₂ i.castSucc : ℝ) = (s₁ i₁.castSucc : ℝ) / 2 := by
        simp [concatSimplicialPart, Nat.le_of_lt hi, i₁]
      have hsucc : (concatSimplicialPart s₁ s₂ i.succ : ℝ) = (s₁ i₁.succ : ℝ) / 2 := by
        simp [concatSimplicialPart, Nat.succ_le_of_lt hi, i₁]
      rw [hcast] at ht0
      rw [hsucc] at ht1
      have ht_half : (t : ℝ) < 1 / 2 := by
        linarith [(s₁ i₁.succ).2.2]
      have hτ : τ i = τ₁ i₁ := by simp [τ, hi, i₁]
      rw [hτ]
      have htrans_eq : (γ₁.trans γ₂) t =
          γ₁ ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ := by
        rw [Path.trans_apply, dite_eq_left]
        exact ht_half.le
      rw [htrans_eq]
      exact hmem₁ i₁ ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩
        (by dsimp; linarith) (by dsimp; linarith)
    · have hik : k₁ ≤ i.val := Nat.not_lt.mp hi
      let i₂ : Fin k₂ := ⟨i.val - k₁, by omega⟩
      have hcast_eq := concatSimplicialPart_eq_right hs₁1 hs₂0 i.castSucc hik
      have hsucc_eq := concatSimplicialPart_eq_right hs₁1 hs₂0 i.succ (Nat.le_succ_of_le hik)
      have hidx_c : (⟨i.castSucc.val - k₁, by omega⟩ : Fin (k₂ + 1)) = i₂.castSucc := by ext; rfl
      have hidx_u : (⟨i.succ.val - k₁, by omega⟩ : Fin (k₂ + 1)) = i₂.succ := by
        ext; simp only [Fin.val_succ, i₂]; omega
      have hcast : (concatSimplicialPart s₁ s₂ i.castSucc : ℝ) =
          (1 + (s₂ i₂.castSucc : ℝ)) / 2 := by
        rw [hcast_eq, hidx_c]
      have hsucc : (concatSimplicialPart s₁ s₂ i.succ : ℝ) =
          (1 + (s₂ i₂.succ : ℝ)) / 2 := by
        rw [hsucc_eq, hidx_u]
      rw [hcast] at ht0
      rw [hsucc] at ht1
      have ht_half : ¬ (t : ℝ) ≤ 1 / 2 := by
        linarith [(s₂ i₂.castSucc).2.1]
      have hτ : τ i = τ₂ i₂ := by simp [τ, hi, i₂]
      rw [hτ]
      have htrans_eq : (γ₁.trans γ₂) t =
          γ₂ ⟨2 * (t : ℝ) - 1, ⟨by linarith [not_le.mp ht_half], by linarith [t.2.2]⟩⟩ := by
        rw [Path.trans_apply, dite_eq_right]
        intro hle
        exact False.elim (ht_half hle)
      rw [htrans_eq]
      exact hmem₂ i₂
        ⟨2 * (t : ℝ) - 1, ⟨by linarith [not_le.mp ht_half], by linarith [t.2.2]⟩⟩
        (by dsimp; linarith) (by dsimp; linarith)

end SimplicialPathDefs

section SimplicialSubpath

variable {𝕜 : Type*} {E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Every constant path `Path.refl x` in `K.space` is simplicial. -/
theorem IsSimplicial.refl {K : Geometry.SimplicialComplex 𝕜 E} (x : K.space) :
    (Path.refl x).IsSimplicial 𝕜 K := by
  obtain ⟨τ₀, ⟨hτ₀, hxτ₀⟩, -⟩ := K.existsUnique_face_mem_simplexRelint x.2
  refine ⟨1, fun i ↦ if i = 0 then 0 else 1, fun _ ↦ τ₀, ?_, rfl, rfl, fun _ ↦ hτ₀, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (rw [← Subtype.coe_lt_coe]; norm_num)
  · intro i t _ _
    simpa using hxτ₀

omit [IsStrictOrderedRing 𝕜] in
private theorem isSimplicial_subpath_of_lt {K : Geometry.SimplicialComplex 𝕜 E} {x y : K.space}
    {γ : Path x y} (h : γ.IsSimplicial 𝕜 K) {a b : unitInterval} (hab : a < b) :
    (γ.subpath a b).IsSimplicial 𝕜 K := by
  classical
  obtain ⟨k, s, τ, hmono, hs0, hs1, hfaces, hmem⟩ := h
  have hab_real : (a : ℝ) < (b : ℝ) := Subtype.coe_lt_coe.mpr hab
  let clamp : Fin (k + 1) → ℝ := fun j ↦ max (a : ℝ) (min (b : ℝ) (s j : ℝ))
  let U : Finset ℝ := Finset.image clamp Finset.univ
  have ha_mem : (a : ℝ) ∈ U := by
    refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
    have hs0_val : (s 0 : ℝ) = 0 := congrArg Subtype.val hs0
    simp only [clamp, hs0_val, min_eq_right (le_trans a.2.1 hab_real.le), max_eq_left a.2.1]
  have hb_mem : (b : ℝ) ∈ U := by
    refine Finset.mem_image.mpr ⟨Fin.last k, Finset.mem_univ _, ?_⟩
    have hs1_val : (s (Fin.last k) : ℝ) = 1 := congrArg Subtype.val hs1
    simp only [clamp, hs1_val, min_eq_left b.2.2, max_eq_right hab_real.le]
  have hU_ge2 : 2 ≤ U.card := by
    have hsub : ({(a : ℝ), (b : ℝ)} : Finset ℝ) ⊆ U := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard2 : ({(a : ℝ), (b : ℝ)} : Finset ℝ).card = 2 :=
      Finset.card_pair hab_real.ne
    exact hcard2 ▸ Finset.card_le_card hsub
  let m : ℕ := U.card - 1
  have hm_card : U.card = m + 1 := by omega
  let e : Fin (m + 1) ↪o ℝ := U.orderEmbOfFin hm_card
  have he_mem : ∀ j : Fin (m + 1), e j ∈ U := fun j ↦ Finset.orderEmbOfFin_mem U hm_card j
  have hU_bounds : ∀ z ∈ U, (a : ℝ) ≤ z ∧ z ≤ (b : ℝ) := by
    intro z hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨le_max_left _ _, max_le hab_real.le (min_le_left _ _)⟩
  have he0 : e 0 = (a : ℝ) := by
    apply le_antisymm
    · obtain ⟨j, hj_eq⟩ : ∃ j, e j = (a : ℝ) := by
        have : (a : ℝ) ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact ha_mem
        exact this
      rw [← hj_eq]
      exact e.monotone (Fin.zero_le j)
    · exact (hU_bounds (e 0) (he_mem 0)).1
  have hem : e (Fin.last m) = (b : ℝ) := by
    apply le_antisymm
    · exact (hU_bounds (e (Fin.last m)) (he_mem (Fin.last m))).2
    · obtain ⟨j, hj_eq⟩ : ∃ j, e j = (b : ℝ) := by
        have : (b : ℝ) ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hb_mem
        exact this
      rw [← hj_eq]
      exact e.monotone (Fin.le_last j)
  have hba_pos : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab_real
  let s' : Fin (m + 1) → unitInterval := fun j ↦
    ⟨(e j - (a : ℝ)) / ((b : ℝ) - (a : ℝ)),
      ⟨div_nonneg (sub_nonneg.mpr (hU_bounds (e j) (he_mem j)).1) hba_pos.le,
       (div_le_one hba_pos).mpr (sub_le_sub_right (hU_bounds (e j) (he_mem j)).2 (a : ℝ))⟩⟩
  have hs'_strict : StrictMono s' := by
    intro j₁ j₂ hj
    rw [← Subtype.coe_lt_coe]
    exact div_lt_div_of_pos_right (sub_lt_sub_right (e.strictMono hj) (a : ℝ)) hba_pos
  have hs'0 : s' 0 = 0 := by ext; simp [s', he0]
  have hs'1 : s' (Fin.last m) = 1 := by
    ext; simp [s', hem, div_self hba_pos.ne']
  have hcover : ∀ i : Fin m, ∃ idx : Fin k,
      (s idx.castSucc : ℝ) ≤ e i.castSucc ∧ e i.succ ≤ (s idx.succ : ℝ) := by
    intro i
    let Sle : Finset (Fin (k + 1)) := Finset.univ.filter fun j ↦ (s j : ℝ) ≤ e i.castSucc
    have hSle_ne : Sle.Nonempty := by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hs0_val : (s 0 : ℝ) = 0 := congrArg Subtype.val hs0
      rw [hs0_val]
      exact le_trans a.2.1 (hU_bounds (e i.castSucc) (he_mem i.castSucc)).1
    let j₀ : Fin (k + 1) := Sle.max' hSle_ne
    have hj₀_le : (s j₀ : ℝ) ≤ e i.castSucc := (Finset.mem_filter.mp (Sle.max'_mem hSle_ne)).2
    have hj₀_lt_k : j₀.val < k := by
      by_contra hnot
      have hj₀_eq : j₀ = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
      have hs1_val : (s (Fin.last k) : ℝ) = 1 := congrArg Subtype.val hs1
      have h1_le : 1 ≤ e i.castSucc := by rw [← hs1_val, ← hj₀_eq]; exact hj₀_le
      have hlt_b : e i.castSucc < (b : ℝ) :=
        lt_of_lt_of_le (e.strictMono (Fin.castSucc_lt_succ (i := i)))
          (hU_bounds (e i.succ) (he_mem i.succ)).2
      linarith [b.2.2]
    let idx : Fin k := ⟨j₀.val, hj₀_lt_k⟩
    have hidx_cast : idx.castSucc = j₀ := Fin.ext rfl
    have hnot_mem : idx.succ ∉ Sle := by
      intro hmem_succ
      have hle_max : idx.succ ≤ j₀ := Sle.le_max' idx.succ hmem_succ
      have hlt_succ : j₀ < idx.succ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self j₀.val)
      exact absurd (lt_of_lt_of_le hlt_succ hle_max) (lt_irrefl _)
    have hlt_s_succ : e i.castSucc < (s idx.succ : ℝ) := by
      by_contra hle_s
      exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle_s⟩)
    have hle_s_succ : e i.succ ≤ (s idx.succ : ℝ) := by
      by_contra hgt
      have hs_lt_e : (s idx.succ : ℝ) < e i.succ := not_le.mp hgt
      have ha_le_s : (a : ℝ) ≤ (s idx.succ : ℝ) :=
        le_trans (hU_bounds (e i.castSucc) (he_mem i.castSucc)).1 hlt_s_succ.le
      have hs_le_b : (s idx.succ : ℝ) ≤ (b : ℝ) :=
        le_trans hs_lt_e.le (hU_bounds (e i.succ) (he_mem i.succ)).2
      have hs_mem_U : (s idx.succ : ℝ) ∈ U := by
        refine Finset.mem_image.mpr ⟨idx.succ, Finset.mem_univ _, ?_⟩
        simp only [clamp, min_eq_right hs_le_b, max_eq_right ha_le_s]
      have hs_range : (s idx.succ : ℝ) ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hs_mem_U
      obtain ⟨j_mid, hj_mid⟩ := hs_range
      have hj_gt : i.castSucc < j_mid := by
        rw [← e.lt_iff_lt, hj_mid]
        exact hlt_s_succ
      have hj_lt : j_mid < i.succ := by
        rw [← e.lt_iff_lt, hj_mid]
        exact hs_lt_e
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hj_gt hj_lt
      omega
    exact ⟨idx, hidx_cast ▸ hj₀_le, hle_s_succ⟩
  let idxFn : Fin m → Fin k := fun i ↦ Classical.choose (hcover i)
  refine ⟨m, s', fun i ↦ τ (idxFn i), hs'_strict, hs'0, hs'1,
    fun i ↦ hfaces (idxFn i), fun i t ht0 ht1 ↦ ?_⟩
  have hspec := Classical.choose_spec (hcover i)
  have h_lo_comb : e i.castSucc < (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ) := by
    have ht0' : (e i.castSucc - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) < (t : ℝ) := ht0
    have hmul := mul_lt_mul_of_pos_right ht0' hba_pos
    rw [div_mul_cancel₀ _ hba_pos.ne'] at hmul
    linarith
  have h_hi_comb : (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ) < e i.succ := by
    have ht1' : (t : ℝ) < (e i.succ - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) := ht1
    have hmul := mul_lt_mul_of_pos_right ht1' hba_pos
    rw [div_mul_cancel₀ _ hba_pos.ne'] at hmul
    linarith
  rw [Path.subpath_apply]
  exact hmem (idxFn i) _ (lt_of_le_of_lt hspec.1 h_lo_comb) (lt_of_lt_of_le h_hi_comb hspec.2)

/-- Restricting a simplicial path to any subpath `γ.subpath a b` yields a simplicial path. -/
theorem IsSimplicial.subpath {K : Geometry.SimplicialComplex 𝕜 E} {x y : K.space}
    {γ : Path x y} (h : γ.IsSimplicial 𝕜 K) (a b : unitInterval) :
    (γ.subpath a b).IsSimplicial 𝕜 K := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact isSimplicial_subpath_of_lt h hab
  · refine isSimplicial_of_pointwise_eq (fun t ↦ ?_) (IsSimplicial.refl (γ a))
    rw [Path.refl_apply, Path.subpath_apply]
    congr 1
    ext
    ring
  · have hsymm : ∀ t : unitInterval, (γ.subpath b a).symm t = γ.subpath a b t := by
      intro t
      change (γ.subpath b a) (unitInterval.symm t) = γ.subpath a b t
      rw [Path.subpath_apply, Path.subpath_apply]
      congr 1
      ext
      simp only [unitInterval.coe_symm_eq]
      ring
    exact isSimplicial_of_pointwise_eq hsymm (isSimplicial_subpath_of_lt h hba).symm

end SimplicialSubpath

section SimplicialPathWitness

private noncomputable abbrev spV0 : EuclideanSpace ℝ (Fin 2) := 0

private noncomputable abbrev spV1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)

private noncomputable abbrev spV2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)

private lemma spV0_ne_v1 : spV0 ≠ spV1 := by
  intro h
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
  norm_num [spV0, spV1] at this

private lemma spV0_ne_v2 : spV0 ≠ spV2 := by
  intro h
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) h
  norm_num [spV0, spV2] at this

private lemma spV1_ne_v2 : spV1 ≠ spV2 := by
  intro h
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
  norm_num [spV1, spV2] at this

private noncomputable abbrev spTriangle : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {spV0, spV1, spV2}

private noncomputable abbrev spEdge : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {spV0, spV1}

private lemma spTriangle_indep :
    AffineIndependent ℝ ((↑) : spTriangle → EuclideanSpace ℝ (Fin 2)) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_lin
  let S : Finset spTriangle :=
    {⟨spV0, by simp [spTriangle]⟩,
     ⟨spV1, by simp [spTriangle]⟩,
     ⟨spV2, by simp [spTriangle]⟩}
  have hS : S = Finset.univ := by
    ext ⟨x, hx⟩
    simp only [S, spTriangle, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      Finset.mem_univ, iff_true] at hx ⊢
    exact hx
  have hsum_expand : ∑ i : spTriangle, w i =
      w ⟨spV0, by simp [spTriangle]⟩ +
        (w ⟨spV1, by simp [spTriangle]⟩ + w ⟨spV2, by simp [spTriangle]⟩) := by
    rw [← hS]
    simp only [S, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Subtype.mk.injEq, spV0_ne_v1, spV0_ne_v2, spV1_ne_v2,
      or_self, not_false_eq_true]
  have hlin_expand : ∑ i : spTriangle, w i • (i : EuclideanSpace ℝ (Fin 2)) =
      w ⟨spV0, by simp [spTriangle]⟩ • spV0 +
        (w ⟨spV1, by simp [spTriangle]⟩ • spV1 +
          w ⟨spV2, by simp [spTriangle]⟩ • spV2) := by
    rw [← hS]
    simp only [S, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Subtype.mk.injEq, spV0_ne_v1, spV0_ne_v2, spV1_ne_v2,
      or_self, not_false_eq_true]
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum
    (0 : EuclideanSpace ℝ (Fin 2)), Finset.weightedVSubOfPoint_apply] at hw_lin
  simp only [vsub_eq_sub, sub_zero] at hw_lin
  rw [hsum_expand] at hw_sum
  rw [hlin_expand] at hw_lin
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hw_lin
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hw_lin
  change w ⟨spV0, _⟩ * 0 + (w ⟨spV1, _⟩ * 1 + w ⟨spV2, _⟩ * 0) = 0 at h0
  change w ⟨spV0, _⟩ * 0 + (w ⟨spV1, _⟩ * 0 + w ⟨spV2, _⟩ * 1) = 0 at h1
  have hw1 : w ⟨spV1, by simp [spTriangle]⟩ = 0 := by linarith
  have hw2 : w ⟨spV2, by simp [spTriangle]⟩ = 0 := by linarith
  have hw0 : w ⟨spV0, by simp [spTriangle]⟩ = 0 := by linarith
  intro i
  rcases i with ⟨x, hxσ⟩
  simp only [spTriangle, Finset.mem_insert, Finset.mem_singleton] at hxσ
  rcases hxσ with rfl | rfl | rfl
  · exact hw0
  · exact hw1
  · exact hw2

private noncomputable def spComplex :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Geometry.SimplicialComplex.ofErase
    {s : Finset (EuclideanSpace ℝ (Fin 2)) | s ⊆ spTriangle}
    (fun _ hs ↦ spTriangle_indep.mono fun _ hv ↦ hs (Finset.mem_coe.mp hv))
    (fun _ _ hts hs ↦ hts.trans hs)
    (fun _ hs _ ht ↦
      (spTriangle_indep.convexHull_inter
        (Finset.coe_subset.mpr hs) (Finset.coe_subset.mpr ht)).symm.subset)

/-- Non-degenerate witness on the standard 2-simplex in `EuclideanSpace ℝ (Fin 2)`: there exists a
simplicial path with distinct endpoints whose two open subintervals traverse a 1-dimensional edge
cell and the 2-dimensional interior cell of the complex. -/
theorem exists_nondegenerate_simplicialPath_witness :
    ∃ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
      (x y : K.space) (γ : Path x y),
      x ≠ y ∧ γ.IsSimplicial ℝ K := by
  have htri_mem : spTriangle ∈ spComplex.faces :=
    ⟨Finset.Subset.refl _, by simp [spTriangle]⟩
  have hedge_mem : spEdge ∈ spComplex.faces :=
    ⟨by simp [spTriangle, spEdge], by simp [spEdge]⟩
  have hv0_mem : ({spV0} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ spComplex.faces :=
    ⟨by simp [spTriangle], by simp⟩
  let mid : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • spV0 + (1 / 2 : ℝ) • spV1
  let bary : EuclideanSpace ℝ (Fin 2) :=
    (1 / 3 : ℝ) • spV0 + (1 / 3 : ℝ) • spV1 + (1 / 3 : ℝ) • spV2
  have hv0_space : spV0 ∈ spComplex.space :=
    spComplex.convexHull_subset_space hv0_mem
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self spV0)))
  have hmid_hull : mid ∈ convexHull ℝ (spEdge : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine Finset.mem_convexHull'.mpr ⟨fun _ ↦ (1 / 2 : ℝ), fun _ _ ↦ by norm_num, ?_, ?_⟩
    · simp [spEdge, spV0_ne_v1]
    · simp [spEdge, mid, spV0_ne_v1]
  have hmid_space : mid ∈ spComplex.space :=
    spComplex.convexHull_subset_space hedge_mem hmid_hull
  have hbary_rel : bary ∈ Geometry.simplexRelint ℝ spTriangle := by
    refine ⟨fun _ ↦ (1 / 3 : ℝ), fun _ _ ↦ by norm_num, ?_, ?_⟩
    · simp [spTriangle, spV0_ne_v1, spV0_ne_v2]
    · simp [spTriangle, bary, spV0_ne_v1, spV0_ne_v2, add_assoc]
  have hbary_space : bary ∈ spComplex.space :=
    spComplex.convexHull_subset_space htri_mem
      (Geometry.simplexRelint_subset_convexHull ℝ spTriangle hbary_rel)
  let x₀ : spComplex.space := ⟨spV0, hv0_space⟩
  let xm : spComplex.space := ⟨mid, hmid_space⟩
  let x₁ : spComplex.space := ⟨bary, hbary_space⟩
  have hseg1 : ∀ t : unitInterval, (1 - (t : ℝ)) • spV0 + (t : ℝ) • mid ∈ spComplex.space := by
    intro t
    have hv0_edge : spV0 ∈ convexHull ℝ (spEdge : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (by simp [spEdge]))
    exact spComplex.convexHull_subset_space hedge_mem
      ((convex_convexHull ℝ _).starConvex hv0_edge hmid_hull
        (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 _))
  have hseg2 : ∀ t : unitInterval, (1 - (t : ℝ)) • mid + (t : ℝ) • bary ∈ spComplex.space := by
    intro t
    have hmid_tri : mid ∈ convexHull ℝ (spTriangle : Set (EuclideanSpace ℝ (Fin 2))) :=
      convexHull_mono (Finset.coe_subset.mpr (by simp [spTriangle, spEdge])) hmid_hull
    exact spComplex.convexHull_subset_space htri_mem
      ((convex_convexHull ℝ _).starConvex hmid_tri
        (Geometry.simplexRelint_subset_convexHull ℝ spTriangle hbary_rel)
        (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 _))
  let γ₁ : Path x₀ xm :=
    { toFun := fun t ↦ ⟨(1 - (t : ℝ)) • spV0 + (t : ℝ) • mid, hseg1 t⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := by ext; simp [x₀]
      target' := by ext; simp [xm] }
  let γ₂ : Path xm x₁ :=
    { toFun := fun t ↦ ⟨(1 - (t : ℝ)) • mid + (t : ℝ) • bary, hseg2 t⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := by ext; simp [xm]
      target' := by ext; simp [x₁] }
  let γ : Path x₀ x₁ := γ₁.trans γ₂
  have hne : x₀ ≠ x₁ := by
    intro h
    have hval := congrArg (fun p : spComplex.space ↦ (p : EuclideanSpace ℝ (Fin 2)).ofLp 1) h
    norm_num [x₀, x₁, spV0, spV1, spV2, bary] at hval
  let s : Fin 3 → unitInterval := ![0, ⟨1 / 2, by norm_num, by norm_num⟩, 1]
  let τs : Fin 2 → Finset (EuclideanSpace ℝ (Fin 2)) := ![spEdge, spTriangle]
  refine ⟨spComplex, x₀, x₁, γ, hne, ⟨2, s, τs, ?_, rfl, rfl, ?_, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (rw [← Subtype.coe_lt_coe]; norm_num [s])
  · intro i
    fin_cases i
    · exact hedge_mem
    · exact htri_mem
  · intro i t ht0 ht1
    fin_cases i
    · have ht0' : (0 : ℝ) < (t : ℝ) := ht0
      have ht1' : (t : ℝ) < 1 / 2 := ht1
      have hγ_eq : (γ t : EuclideanSpace ℝ (Fin 2)) =
          (1 - 2 * (t : ℝ)) • spV0 + (2 * (t : ℝ)) • mid := by
        simp only [γ, Path.trans_apply, γ₁]
        split_ifs with hle
        · rfl
        · exact False.elim (hle ht1'.le)
      rw [hγ_eq]
      change (1 - 2 * (t : ℝ)) • spV0 + (2 * (t : ℝ)) • mid ∈ Geometry.simplexRelint ℝ spEdge
      refine ⟨fun v ↦ if v = spV0 then 1 - (t : ℝ) else (t : ℝ), fun v hv ↦ ?_, ?_, ?_⟩
      · simp only [spEdge, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · simp only [↓reduceIte]; linarith
        · simp only [spV0_ne_v1.symm, ↓reduceIte]; exact ht0'
      · simp [spEdge, spV0_ne_v1]
      · simp only [spEdge, Finset.sum_insert, Finset.mem_singleton, spV0_ne_v1, not_false_eq_true,
          Finset.sum_singleton, ↓reduceIte, spV0_ne_v1.symm, mid]
        module
    · have ht0' : 1 / 2 < (t : ℝ) := ht0
      have ht1' : (t : ℝ) < 1 := ht1
      have hγ_eq : (γ t : EuclideanSpace ℝ (Fin 2)) =
          (1 - (2 * (t : ℝ) - 1)) • mid + (2 * (t : ℝ) - 1) • bary := by
        simp only [γ, Path.trans_apply, γ₂]
        split_ifs with hle
        · linarith
        · rfl
      rw [hγ_eq]
      change (1 - (2 * (t : ℝ) - 1)) • mid + (2 * (t : ℝ) - 1) • bary ∈
        Geometry.simplexRelint ℝ spTriangle
      let u : ℝ := 2 * (t : ℝ) - 1
      have hu_pos : 0 < u := by dsimp [u]; linarith
      have hu_lt1 : u < 1 := by dsimp [u]; linarith
      refine ⟨fun v ↦ if v = spV2 then u / 3 else (1 - u) / 2 + u / 3, fun v hv ↦ ?_, ?_, ?_⟩
      · simp only [spTriangle, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · simp only [spV0_ne_v2, ↓reduceIte]; linarith
        · simp only [spV1_ne_v2, ↓reduceIte]; linarith
        · simp only [↓reduceIte]; linarith
      · simp only [spTriangle, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          spV0_ne_v1, spV0_ne_v2, or_self, not_false_eq_true, spV1_ne_v2, Finset.sum_singleton,
          ↓reduceIte]
        ring
      · simp only [spTriangle, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          spV0_ne_v1, spV0_ne_v2, or_self, not_false_eq_true, spV1_ne_v2, Finset.sum_singleton,
          ↓reduceIte, mid, bary, u]
        module

end SimplicialPathWitness

end Path

end
