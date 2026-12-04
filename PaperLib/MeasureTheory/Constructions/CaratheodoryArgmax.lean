/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Measurable Argmax Selection for Carathéodory Objectives on Compact Spaces

Constructive dyadic-bisection measurable selection of maximizers for Carathéodory-type
extended-real objective functions `L : Ω → X → EReal` on nonempty compact subsets `K ⊆ X`, without
requiring any topology on the measurable parameter space `Ω`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `MeasureTheory.exists_measurable_argmax_finFun`: given a measurable space `Ω`, a nonempty compact
  subset `K ⊆ (Fin d → ℝ)`, and `L : Ω → (Fin d → ℝ) → EReal` measurable in `ω` on `K` and
  continuous on `K` for each `ω`, produces a Borel measurable selector `xHat : Ω → (Fin d → ℝ)`
  satisfying `xHat ω ∈ K` and `L ω x ≤ L ω (xHat ω)` for all `ω` and `x ∈ K`.
* `MeasureTheory.exists_measurable_argmax_of_isClosedEmbedding`: transfers measurable argmax
  selection along any closed topological embedding `e : X → (Fin d → ℝ)` for Borel spaces `X`.
* `MeasureTheory.exists_measurable_argmax_matrix`: measurable argmax selection on nonempty compact
  subsets of real matrices `Matrix (Fin K₁) (Fin K₂) ℝ`.
* `MeasureTheory.exists_measurable_argmax_unitInterval_witness`: concrete non-degenerate witness on
  `[0, 1] ⊆ (Fin 1 → ℝ)` with an `ω`-varying quadratic objective.

## References

* C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis*, 3rd ed., Springer, 2006,
  Ch. 18, Theorem 18.19, doi:10.1007/3-540-29587-9.
* C. Castaing and M. Valadier, *Convex Analysis and Measurable Multifunctions*, Lecture Notes in
  Mathematics 580, Springer, 1977, doi:10.1007/bfb0087685.
* D. H. Wagner, *Survey of Measurable Selection Theorems*, SIAM Journal on Control and Optimization
  15 (1977), 859--903, doi:10.1137/0315056.
* [A. S. Kechris, *Classical descriptive set theory*][kechris1995] (1995), Graduate Texts in
  Mathematics 156, Ch. II, Sections 11--12, doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9,
  MR1321597.
* [V. I. Bogachev, *Measure theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin, Vol.
  II, Ch. 6, Section 6.9, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

Carathéodory objective, measurable selection, argmax, dyadic bisection, Borel space
-/

public section

open Filter Set Topology

namespace MeasureTheory

/-! ### Coordinate boxes and dyadic bisection -/

private def coordBox {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)

private lemma mem_coordBox {d : ℕ} {a b x : Fin d → ℝ} :
    x ∈ coordBox a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := by
  simp only [coordBox, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]

private def bisectCoord (step : ℕ) {d : ℕ} (hd : 0 < d) : Fin d :=
  ⟨step % d, Nat.mod_lt step hd⟩

private noncomputable def bisectBox {d : ℕ} (step : ℕ) (hd : 0 < d) (goRight : Bool)
    (box : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  let i₀ := bisectCoord step hd
  let mid : ℝ := (box.1 i₀ + box.2 i₀) / 2
  if goRight then (Function.update box.1 i₀ mid, box.2)
  else (box.1, Function.update box.2 i₀ mid)

private lemma bisectBox_le {d : ℕ} (step : ℕ) (hd : 0 < d) (goRight : Bool)
    {box : (Fin d → ℝ) × (Fin d → ℝ)} (hbox : ∀ i, box.1 i ≤ box.2 i) :
    ∀ i, (bisectBox step hd goRight box).1 i ≤ (bisectBox step hd goRight box).2 i := by
  intro i
  let i₀ := bisectCoord step hd
  have hmid₁ : box.1 i₀ ≤ (box.1 i₀ + box.2 i₀) / 2 := by linarith [hbox i₀]
  have hmid₂ : (box.1 i₀ + box.2 i₀) / 2 ≤ box.2 i₀ := by linarith [hbox i₀]
  cases goRight <;> dsimp only [bisectBox]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hi : i = i₀
    · subst hi; rw [Function.update_self]; exact hmid₁
    · rw [Function.update_of_ne hi]; exact hbox i
  · simp only [↓reduceIte]
    by_cases hi : i = i₀
    · subst hi; rw [Function.update_self]; exact hmid₂
    · rw [Function.update_of_ne hi]; exact hbox i

private lemma bisectBox_mono_left {d : ℕ} (step : ℕ) (hd : 0 < d) (goRight : Bool)
    {box : (Fin d → ℝ) × (Fin d → ℝ)} (hbox : ∀ i, box.1 i ≤ box.2 i) :
    ∀ i, box.1 i ≤ (bisectBox step hd goRight box).1 i := by
  intro i
  cases goRight <;> dsimp only [bisectBox]
  · simp only [Bool.false_eq_true, ↓reduceIte, le_rfl]
  · simp only [↓reduceIte]
    by_cases hi : i = bisectCoord step hd
    · rw [hi, Function.update_self]; linarith [hbox (bisectCoord step hd)]
    · rw [Function.update_of_ne hi]

private lemma bisectBox_anti_right {d : ℕ} (step : ℕ) (hd : 0 < d) (goRight : Bool)
    {box : (Fin d → ℝ) × (Fin d → ℝ)} (hbox : ∀ i, box.1 i ≤ box.2 i) :
    ∀ i, (bisectBox step hd goRight box).2 i ≤ box.2 i := by
  intro i
  cases goRight <;> dsimp only [bisectBox]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hi : i = bisectCoord step hd
    · rw [hi, Function.update_self]; linarith [hbox (bisectCoord step hd)]
    · rw [Function.update_of_ne hi]
  · simp only [↓reduceIte, le_rfl]

private lemma coordBox_bisect_union {d : ℕ} (step : ℕ) (hd : 0 < d)
    {box : (Fin d → ℝ) × (Fin d → ℝ)} (hbox : ∀ i, box.1 i ≤ box.2 i) :
    coordBox box.1 box.2 =
      coordBox (bisectBox step hd false box).1 (bisectBox step hd false box).2 ∪
      coordBox (bisectBox step hd true box).1 (bisectBox step hd true box).2 := by
  let i₀ := bisectCoord step hd
  have hmid₁ : box.1 i₀ ≤ (box.1 i₀ + box.2 i₀) / 2 := by linarith [hbox i₀]
  have hmid₂ : (box.1 i₀ + box.2 i₀) / 2 ≤ box.2 i₀ := by linarith [hbox i₀]
  ext x
  simp only [mem_coordBox, Set.mem_union, bisectBox, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro hx
    rcases le_total (x i₀) ((box.1 i₀ + box.2 i₀) / 2) with hle | hge
    · left
      intro i
      by_cases hi : i = i₀
      · rw [hi, Function.update_self]; exact ⟨(hx _).1, hle⟩
      · rw [Function.update_of_ne hi]; exact hx i
    · right
      intro i
      by_cases hi : i = i₀
      · rw [hi, Function.update_self]; exact ⟨hge, (hx _).2⟩
      · rw [Function.update_of_ne hi]; exact hx i
  · rintro (hx | hx) i <;> have hxi := hx i
    · by_cases hi : i = i₀
      · rw [hi] at hxi ⊢
        rw [Function.update_self] at hxi
        exact ⟨hxi.1, hxi.2.trans hmid₂⟩
      · rw [Function.update_of_ne hi] at hxi; exact hxi
    · by_cases hi : i = i₀
      · rw [hi] at hxi ⊢
        rw [Function.update_self] at hxi
        exact ⟨hmid₁.trans hxi.1, hxi.2⟩
      · rw [Function.update_of_ne hi] at hxi; exact hxi

private lemma bisectBox_width_self {d : ℕ} (step : ℕ) (hd : 0 < d) (goRight : Bool)
    (box : (Fin d → ℝ) × (Fin d → ℝ)) (i₀ : Fin d) (hi₀ : i₀.val = step % d) :
    (bisectBox step hd goRight box).2 i₀ - (bisectBox step hd goRight box).1 i₀ =
      (box.2 i₀ - box.1 i₀) / 2 := by
  have hfin : bisectCoord step hd = i₀ := Fin.ext hi₀.symm
  cases goRight <;>
    simp only [bisectBox, Bool.false_eq_true, ↓reduceIte, hfin, Function.update_self] <;> ring

private lemma bisectBox_width_le {d : ℕ} (step : ℕ) (hd : 0 < d) (goRight : Bool)
    {box : (Fin d → ℝ) × (Fin d → ℝ)} (hbox : ∀ i, box.1 i ≤ box.2 i) (i : Fin d) :
    (bisectBox step hd goRight box).2 i - (bisectBox step hd goRight box).1 i ≤
      box.2 i - box.1 i := by
  by_cases hi : i = bisectCoord step hd
  · rw [hi, bisectBox_width_self step hd goRight box _ rfl]
    linarith [hbox (bisectCoord step hd)]
  · cases goRight <;>
      simp only [bisectBox, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hi, le_rfl]

private noncomputable def dyadicBox {d : ℕ} (hd : 0 < d) (box₀ : (Fin d → ℝ) × (Fin d → ℝ)) :
    (m : ℕ) → (Fin m → Bool) → (Fin d → ℝ) × (Fin d → ℝ)
  | 0, _ => box₀
  | m + 1, w =>
    bisectBox m hd (w ⟨m, Nat.lt_succ_self m⟩) (dyadicBox hd box₀ m fun k ↦ w k.castSucc)

private lemma dyadicBox_le {d : ℕ} (hd : 0 < d) {box₀ : (Fin d → ℝ) × (Fin d → ℝ)}
    (hbox₀ : ∀ i, box₀.1 i ≤ box₀.2 i) :
    ∀ (m : ℕ) (w : Fin m → Bool) (i : Fin d),
      (dyadicBox hd box₀ m w).1 i ≤ (dyadicBox hd box₀ m w).2 i
  | 0, _, i => hbox₀ i
  | m + 1, w, i =>
    bisectBox_le m hd (w ⟨m, Nat.lt_succ_self m⟩)
      (dyadicBox_le hd hbox₀ m fun k ↦ w k.castSucc) i

private lemma dyadicBox_width_add_le {d : ℕ} (hd : 0 < d) {box₀ : (Fin d → ℝ) × (Fin d → ℝ)}
    (hbox₀ : ∀ i, box₀.1 i ≤ box₀.2 i) :
    ∀ (r m : ℕ) (w : Fin (m + r) → Bool) (i : Fin d),
      (dyadicBox hd box₀ (m + r) w).2 i - (dyadicBox hd box₀ (m + r) w).1 i ≤
        (dyadicBox hd box₀ m fun k ↦ w (Fin.castAdd r k)).2 i -
          (dyadicBox hd box₀ m fun k ↦ w (Fin.castAdd r k)).1 i
  | 0, m, w, i => by
    have hw : (fun k : Fin m ↦ w (Fin.castAdd 0 k)) = w := funext fun k ↦ congrArg w (Fin.ext rfl)
    change (dyadicBox hd box₀ m w).2 i - (dyadicBox hd box₀ m w).1 i ≤ _
    rw [hw]
  | r + 1, m, w, i => by
    have hw :
        (fun k : Fin m ↦ w (Fin.castAdd (r + 1) k)) =
          fun k : Fin m ↦ (fun j : Fin (m + r) ↦ w j.castSucc) (Fin.castAdd r k) :=
      funext fun k ↦ congrArg w (Fin.ext rfl)
    calc
      (dyadicBox hd box₀ (m + r + 1) w).2 i - (dyadicBox hd box₀ (m + r + 1) w).1 i
        ≤ (dyadicBox hd box₀ (m + r) fun j ↦ w j.castSucc).2 i -
            (dyadicBox hd box₀ (m + r) fun j ↦ w j.castSucc).1 i :=
          bisectBox_width_le (m + r) hd _ (dyadicBox_le hd hbox₀ (m + r) _) i
      _ ≤ (dyadicBox hd box₀ m fun k ↦ w (Fin.castAdd (r + 1) k)).2 i -
            (dyadicBox hd box₀ m fun k ↦ w (Fin.castAdd (r + 1) k)).1 i := by
          rw [hw]
          exact dyadicBox_width_add_le hd hbox₀ r m (fun j ↦ w j.castSucc) i

private lemma dyadicBox_width_step_mul {d : ℕ} (hd : 0 < d) {box₀ : (Fin d → ℝ) × (Fin d → ℝ)}
    (hbox₀ : ∀ i, box₀.1 i ≤ box₀.2 i) (k : ℕ) :
    ∀ (r : ℕ) (w : Fin (k * d + r) → Bool) (i : Fin d), i.val < r →
      (dyadicBox hd box₀ (k * d + r) w).2 i - (dyadicBox hd box₀ (k * d + r) w).1 i ≤
        ((dyadicBox hd box₀ (k * d) fun j ↦ w (Fin.castAdd r j)).2 i -
          (dyadicBox hd box₀ (k * d) fun j ↦ w (Fin.castAdd r j)).1 i) / 2
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i.val)
  | r + 1, w, i, hi => by
    have hw :
        (fun j : Fin (k * d) ↦ w (Fin.castAdd (r + 1) j)) =
          fun j : Fin (k * d) ↦ (fun m : Fin (k * d + r) ↦ w m.castSucc) (Fin.castAdd r j) :=
      funext fun j ↦ congrArg w (Fin.ext rfl)
    by_cases hir : i.val = r
    · have hself := bisectBox_width_self (k * d + r) hd (w ⟨k * d + r, Nat.lt_succ_self _⟩)
        (dyadicBox hd box₀ (k * d + r) fun m ↦ w m.castSucc) i
        (by rw [Nat.mul_add_mod_self_right, ← hir, Nat.mod_eq_of_lt i.isLt])
      have hadd := dyadicBox_width_add_le hd hbox₀ r (k * d) (fun m ↦ w m.castSucc) i
      rw [← hw] at hadd
      have hstep_eq :
          dyadicBox hd box₀ (k * d + (r + 1)) w =
            bisectBox (k * d + r) hd (w ⟨k * d + r, Nat.lt_succ_self _⟩)
              (dyadicBox hd box₀ (k * d + r) fun m ↦ w m.castSucc) := rfl
      rw [hstep_eq, hself]
      exact div_le_div_of_nonneg_right hadd (by norm_num)
    · have hir_lt : i.val < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hir
      calc
        (dyadicBox hd box₀ (k * d + r + 1) w).2 i -
            (dyadicBox hd box₀ (k * d + r + 1) w).1 i
          ≤ (dyadicBox hd box₀ (k * d + r) fun m ↦ w m.castSucc).2 i -
              (dyadicBox hd box₀ (k * d + r) fun m ↦ w m.castSucc).1 i :=
            bisectBox_width_le (k * d + r) hd _ (dyadicBox_le hd hbox₀ (k * d + r) _) i
        _ ≤ ((dyadicBox hd box₀ (k * d) fun j ↦ w (Fin.castAdd (r + 1) j)).2 i -
              (dyadicBox hd box₀ (k * d) fun j ↦ w (Fin.castAdd (r + 1) j)).1 i) / 2 := by
            rw [hw]
            exact dyadicBox_width_step_mul hd hbox₀ k r (fun m ↦ w m.castSucc) i hir_lt

private lemma dyadicBox_width_mul_le {d : ℕ} (hd : 0 < d) {box₀ : (Fin d → ℝ) × (Fin d → ℝ)}
    (hbox₀ : ∀ i, box₀.1 i ≤ box₀.2 i) :
    ∀ (k : ℕ) (w : Fin (k * d) → Bool) (i : Fin d),
      (dyadicBox hd box₀ (k * d) w).2 i - (dyadicBox hd box₀ (k * d) w).1 i ≤
        (box₀.2 i - box₀.1 i) / (2 : ℝ) ^ k
  | 0, w, i => by
    have h0 : 0 * d = 0 := Nat.zero_mul d
    revert w
    rw [h0]
    intro _
    simp [dyadicBox]
  | k + 1, w, i => by
    have hmul : (k + 1) * d = k * d + d := Nat.succ_mul k d
    revert w
    rw [hmul]
    intro w
    have hstep := dyadicBox_width_step_mul hd hbox₀ k d w i i.isLt
    have ih := dyadicBox_width_mul_le hd hbox₀ k (fun j ↦ w (Fin.castAdd d j)) i
    calc
      (dyadicBox hd box₀ (k * d + d) w).2 i - (dyadicBox hd box₀ (k * d + d) w).1 i
        ≤ ((dyadicBox hd box₀ (k * d) fun j ↦ w (Fin.castAdd d j)).2 i -
            (dyadicBox hd box₀ (k * d) fun j ↦ w (Fin.castAdd d j)).1 i) / 2 := hstep
      _ ≤ ((box₀.2 i - box₀.1 i) / (2 : ℝ) ^ k) / 2 :=
          div_le_div_of_nonneg_right ih (by norm_num)
      _ = (box₀.2 i - box₀.1 i) / (2 : ℝ) ^ (k + 1) := by ring

private lemma dyadicBox_eq_of_eq {d : ℕ} (hd : 0 < d) (box₀ : (Fin d → ℝ) × (Fin d → ℝ))
    {m n : ℕ} (h : m = n) (w : Fin m → Bool) :
    dyadicBox hd box₀ m w = dyadicBox hd box₀ n fun j ↦ w (Fin.cast h.symm j) := by
  subst h
  rfl

private lemma dyadicBox_width_le {d : ℕ} (hd : 0 < d) {box₀ : (Fin d → ℝ) × (Fin d → ℝ)}
    (hbox₀ : ∀ i, box₀.1 i ≤ box₀.2 i) (m : ℕ) (w : Fin m → Bool) (i : Fin d) :
    (dyadicBox hd box₀ m w).2 i - (dyadicBox hd box₀ m w).1 i ≤
      (box₀.2 i - box₀.1 i) / (2 : ℝ) ^ (m / d) := by
  have hdiv : m = (m / d) * d + m % d := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod m d).symm
  let w' : Fin ((m / d) * d + m % d) → Bool := fun j ↦ w (Fin.cast hdiv.symm j)
  rw [dyadicBox_eq_of_eq hd box₀ hdiv w]
  exact (dyadicBox_width_add_le hd hbox₀ (m % d) ((m / d) * d) w' i).trans
    (dyadicBox_width_mul_le hd hbox₀ (m / d) (fun j ↦ w' (Fin.castAdd (m % d) j)) i)

private noncomputable def boxCenter {d : ℕ} (box : (Fin d → ℝ) × (Fin d → ℝ)) : Fin d → ℝ :=
  fun i ↦ (box.1 i + box.2 i) / 2

/-! ### Dense suprema, measurable bisection paths, and convergence helpers -/

private lemma biSup_eq_of_subset_closure {d : ℕ} {K A D : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → EReal} (hf : ContinuousOn f K)
    (hAK : A ⊆ K) (hDA : D ⊆ A) (hAD : A ⊆ closure D) :
    (⨆ x ∈ D, f x) = ⨆ x ∈ A, f x := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    exact le_iSup_of_le x (le_iSup_of_le (hDA hx) le_rfl)
  · refine iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    have hD_ne : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hAD hx)
    have htend : Tendsto f (𝓝[D] x) (𝓝 (f x)) :=
      (hf x (hAK hx)).mono_left (nhdsWithin_mono x (hDA.trans hAK))
    exact le_of_tendsto htend
      (eventually_nhdsWithin_of_forall fun y hy ↦ le_iSup_of_le y (le_iSup_of_le hy le_rfl))

private lemma measurable_biSup_countable {Ω α : Type*} [MeasurableSpace Ω]
    {D K : Set α} (hD_cnt : D.Countable) (hDK : D ⊆ K)
    {L : Ω → α → EReal} (hL_meas : ∀ x ∈ K, Measurable fun ω ↦ L ω x) :
    Measurable fun ω ↦ ⨆ x ∈ D, L ω x := by
  have hsub : (fun ω ↦ ⨆ x ∈ D, L ω x) = fun ω ↦ ⨆ x : D, L ω x.1 := by
    ext ω; exact (iSup_subtype'' D fun x ↦ L ω x).symm
  rw [hsub]
  have : Countable D := hD_cnt.to_subtype
  exact Measurable.iSup fun x ↦ hL_meas x.1 (hDK x.2)

private lemma measurableSet_nonempty_and_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Prop} {f g : Ω → EReal} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {ω | P ∧ f ω = g ω} := by
  by_cases hP : P
  · have hset : {ω | P ∧ f ω = g ω} = {ω | f ω = g ω} := by
      ext ω; simp [hP]
    rw [hset]
    exact measurableSet_eq_fun hf hg
  · have hset : {ω | P ∧ f ω = g ω} = ∅ := by
      ext ω; simp [hP]
    rw [hset]
    exact MeasurableSet.empty

private noncomputable def dyadicPath {Ω : Type*}
    (step : (m : ℕ) → (Fin m → Bool) → Ω → Bool) : (m : ℕ) → Ω → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m + 1, ω => Fin.snoc (dyadicPath step m ω) (step m (dyadicPath step m ω) ω)

private lemma measurableSet_dyadicPath {Ω : Type*} [MeasurableSpace Ω]
    (step : (m : ℕ) → (Fin m → Bool) → Ω → Bool)
    (hstep : ∀ m u, MeasurableSet {ω | step m u ω = true}) :
    ∀ (m : ℕ) (u : Fin m → Bool), MeasurableSet {ω | dyadicPath step m ω = u}
  | 0, u => by
    have hset : {ω | dyadicPath step 0 ω = u} = Set.univ := by
      ext ω; simp [dyadicPath, Subsingleton.elim _ u]
    rw [hset]
    exact MeasurableSet.univ
  | m + 1, u => by
    let u₀ : Fin m → Bool := Fin.init u
    let b₀ : Bool := u (Fin.last m)
    have hu_eq : u = Fin.snoc u₀ b₀ := (Fin.snoc_init_self u).symm
    have hset : {ω | dyadicPath step (m + 1) ω = u} =
        {ω | dyadicPath step m ω = u₀} ∩ {ω | step m u₀ ω = b₀} := by
      ext ω
      simp only [dyadicPath, Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [hu_eq, Fin.snoc_inj]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩⟩
    rw [hset]
    refine (measurableSet_dyadicPath step hstep m u₀).inter ?_
    cases b₀
    · have hfalse : {ω | step m u₀ ω = false} = {ω | step m u₀ ω = true}ᶜ := by
        ext ω; simp
      rw [hfalse]
      exact (hstep m u₀).compl
    · exact hstep m u₀

private lemma measurable_of_dyadicPath_comp {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {m : ℕ} (step : (k : ℕ) → (Fin k → Bool) → Ω → Bool)
    (hstep : ∀ k u, MeasurableSet {ω | step k u ω = true})
    (g : (Fin m → Bool) → α) :
    Measurable fun ω ↦ g (dyadicPath step m ω) := by
  classical
  intro S _
  let F : Finset (Fin m → Bool) := Finset.univ.filter fun u ↦ g u ∈ S
  have hpre : (fun ω ↦ g (dyadicPath step m ω)) ⁻¹' S =
      ⋃ u ∈ F, {ω | dyadicPath step m ω = u} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq, F]
    exact ⟨fun h ↦ ⟨dyadicPath step m ω, h, rfl⟩, fun ⟨_, hu, hpu⟩ ↦ hpu ▸ hu⟩
  rw [hpre]
  exact Finset.measurableSet_biUnion F fun u _ ↦ measurableSet_dyadicPath step hstep m u

private lemma dyadicBox_dyadicPath_succ {Ω : Type*} {d : ℕ} (hd : 0 < d)
    (box₀ : (Fin d → ℝ) × (Fin d → ℝ))
    (step : (m : ℕ) → (Fin m → Bool) → Ω → Bool) (m : ℕ) (ω : Ω) :
    dyadicBox hd box₀ (m + 1) (dyadicPath step (m + 1) ω) =
      bisectBox m hd (step m (dyadicPath step m ω) ω)
        (dyadicBox hd box₀ m (dyadicPath step m ω)) := by
  have hcast :
      (fun k : Fin m ↦ dyadicPath step (m + 1) ω k.castSucc) = dyadicPath step m ω := by
    ext k
    exact Fin.snoc_castSucc (α := fun _ ↦ Bool)
      (step m (dyadicPath step m ω) ω) (dyadicPath step m ω) k
  have hlast :
      dyadicPath step (m + 1) ω ⟨m, Nat.lt_succ_self m⟩ =
        step m (dyadicPath step m ω) ω :=
    Fin.snoc_last (α := fun _ ↦ Bool) (step m (dyadicPath step m ω) ω) (dyadicPath step m ω)
  rw [dyadicBox, hcast, hlast]

private lemma bisection_step_invariant {d : ℕ} (step : ℕ) (hd : 0 < d)
    {K : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → EReal}
    {box_m : (Fin d → ℝ) × (Fin d → ℝ)} (hbox : ∀ i, box_m.1 i ≤ box_m.2 i)
    (hne_m : (K ∩ coordBox box_m.1 box_m.2).Nonempty)
    (hsup_m : (⨆ x ∈ K ∩ coordBox box_m.1 box_m.2, f x) = ⨆ x ∈ K, f x)
    {supB supR : EReal}
    (hsupB : supB = ⨆ x ∈ K ∩ coordBox box_m.1 box_m.2, f x)
    (hsupR : supR = ⨆ x ∈ K ∩ coordBox (bisectBox step hd true box_m).1
      (bisectBox step hd true box_m).2, f x)
    (b : Bool)
    (hb : b = true ↔ (K ∩ coordBox (bisectBox step hd true box_m).1
      (bisectBox step hd true box_m).2).Nonempty ∧ supR = supB) :
    let box' := bisectBox step hd b box_m
    (K ∩ coordBox box'.1 box'.2).Nonempty ∧
      (⨆ x ∈ K ∩ coordBox box'.1 box'.2, f x) = ⨆ x ∈ K, f x := by
  intro box'
  let boxL := bisectBox step hd false box_m
  let boxR := bisectBox step hd true box_m
  have hunion : K ∩ coordBox box_m.1 box_m.2 =
      (K ∩ coordBox boxL.1 boxL.2) ∪ (K ∩ coordBox boxR.1 boxR.2) := by
    rw [coordBox_bisect_union step hd hbox, Set.inter_union_distrib_left]
  cases b
  · have hgo : ¬ ((K ∩ coordBox boxR.1 boxR.2).Nonempty ∧ supR = supB) := by
      rw [← hb]; exact Bool.false_ne_true
    have hsup_union :
        (⨆ x ∈ K ∩ coordBox box_m.1 box_m.2, f x) =
          (⨆ x ∈ K ∩ coordBox boxL.1 boxL.2, f x) ⊔
          (⨆ x ∈ K ∩ coordBox boxR.1 boxR.2, f x) := by
      rw [hunion, iSup_union]
    have hsup_eq_L :
        (⨆ x ∈ K ∩ coordBox boxL.1 boxL.2, f x) =
          ⨆ x ∈ K ∩ coordBox box_m.1 box_m.2, f x := by
      by_cases hR_ne : (K ∩ coordBox boxR.1 boxR.2).Nonempty
      · have hne_sup :
            (⨆ x ∈ K ∩ coordBox boxR.1 boxR.2, f x) ≠
              ⨆ x ∈ K ∩ coordBox box_m.1 box_m.2, f x := by
          intro heq
          exact hgo ⟨hR_ne, hsupR.trans (heq.trans hsupB.symm)⟩
        have hle_L :
            (⨆ x ∈ K ∩ coordBox boxR.1 boxR.2, f x) ≤
              ⨆ x ∈ K ∩ coordBox boxL.1 boxL.2, f x := by
          by_contra! hgt
          have hsup_eq_R :
              (⨆ x ∈ K ∩ coordBox boxL.1 boxL.2, f x) ⊔
                (⨆ x ∈ K ∩ coordBox boxR.1 boxR.2, f x) =
                ⨆ x ∈ K ∩ coordBox boxR.1 boxR.2, f x :=
            sup_eq_right.mpr (le_of_lt hgt)
          rw [hsup_union, hsup_eq_R] at hne_sup
          exact hne_sup rfl
        rw [hsup_union, sup_eq_left.mpr hle_L]
      · have hR_empty : K ∩ coordBox boxR.1 boxR.2 = ∅ := Set.not_nonempty_iff_eq_empty.mp hR_ne
        rw [hunion, hR_empty, Set.union_empty]
    refine ⟨?_, hsup_eq_L.trans hsup_m⟩
    by_contra hL_ne
    have hL_empty : K ∩ coordBox boxL.1 boxL.2 = ∅ := Set.not_nonempty_iff_eq_empty.mp hL_ne
    have hsup_R_eq :
        (⨆ x ∈ K ∩ coordBox boxR.1 boxR.2, f x) =
          ⨆ x ∈ K ∩ coordBox box_m.1 box_m.2, f x := by
      have hsup_L_bot : (⨆ x ∈ K ∩ coordBox boxL.1 boxL.2, f x) = ⊥ := by simp [hL_empty]
      rw [hsup_union, hsup_L_bot, bot_sup_eq]
    have hR_ne : (K ∩ coordBox boxR.1 boxR.2).Nonempty := by
      by_contra hR_empty_not
      have hR_empty : K ∩ coordBox boxR.1 boxR.2 = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hR_empty_not
      rw [hunion, hL_empty, hR_empty, Set.union_empty] at hne_m
      exact hne_m.ne_empty rfl
    exact hgo ⟨hR_ne, hsupR.trans (hsup_R_eq.trans hsupB.symm)⟩
  · have hgo : (K ∩ coordBox boxR.1 boxR.2).Nonempty ∧ supR = supB := hb.mp rfl
    exact ⟨hgo.1, hsupR.symm.trans (hgo.2.trans (hsupB.trans hsup_m))⟩

private lemma tendsto_div_two_pow_div_atTop {d : ℕ} (hd : 0 < d) (c : ℝ) :
    Tendsto (fun m ↦ c / (2 : ℝ) ^ (m / d)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdiv_top : Tendsto (fun m : ℕ ↦ m / d) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k ↦ ⟨k * d, fun m hm ↦ (Nat.le_div_iff_mul_le hd).mpr hm⟩
  have hmul : Tendsto (fun m ↦ c * ((1 : ℝ) / 2) ^ (m / d)) atTop (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul (hpow.comp hdiv_top)
  rw [mul_zero] at hmul
  convert hmul using 1
  ext m
  rw [div_eq_mul_inv, one_div, inv_pow]

/-! ### Main measurable argmax selection theorems -/

/-- Measurable argmax selection on compact subsets of `Fin d → ℝ`: given a measurable space `Ω`,
a nonempty compact set `K ⊆ (Fin d → ℝ)`, and `L : Ω → (Fin d → ℝ) → EReal` measurable in `ω` at
each point of `K` and continuous on `K` for each `ω`, there exists a Borel measurable map
`xHat : Ω → (Fin d → ℝ)` taking values in `K` that maximizes `L ω` over `K` for every `ω`. -/
theorem exists_measurable_argmax_finFun
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK_ne : K.Nonempty) (hK_cpct : IsCompact K)
    {L : Ω → (Fin d → ℝ) → EReal}
    (hL_meas : ∀ x ∈ K, Measurable fun ω ↦ L ω x)
    (hL_cont : ∀ ω, ContinuousOn (L ω) K) :
    ∃ xHat : Ω → (Fin d → ℝ),
      Measurable xHat ∧ ∀ ω, xHat ω ∈ K ∧ ∀ x ∈ K, L ω x ≤ L ω (xHat ω) := by
  -- Step 1: Handle `d = 0` and enclose `K` in its coordinate bounding box.
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨x₀, hx₀⟩ := hK_ne
    refine ⟨fun _ ↦ x₀, measurable_const, fun ω ↦ ⟨hx₀, fun x _ ↦ ?_⟩⟩
    rw [Subsingleton.elim x x₀]
  · classical
    let box₀ : (Fin d → ℝ) × (Fin d → ℝ) :=
      (fun i ↦ sInf ((fun x : Fin d → ℝ ↦ x i) '' K),
       fun i ↦ sSup ((fun x : Fin d → ℝ ↦ x i) '' K))
    have hK_box₀ : K ⊆ coordBox box₀.1 box₀.2 := by
      intro x hx
      rw [mem_coordBox]
      intro i
      have hcpct_i : IsCompact ((fun y : Fin d → ℝ ↦ y i) '' K) :=
        hK_cpct.image (continuous_apply i)
      exact ⟨csInf_le hcpct_i.bddBelow ⟨x, hx, rfl⟩, le_csSup hcpct_i.bddAbove ⟨x, hx, rfl⟩⟩
    have hbox₀_le : ∀ i, box₀.1 i ≤ box₀.2 i := by
      obtain ⟨x₀, hx₀⟩ := hK_ne
      have hx₀_mem := mem_coordBox.mp (hK_box₀ hx₀)
      exact fun i ↦ (hx₀_mem i).1.trans (hx₀_mem i).2
    -- Step 2: Construct countable dense subsets of dyadic cells and measurable branch decisions.
    let cellB : (m : ℕ) → (Fin m → Bool) → Set (Fin d → ℝ) :=
      fun m u ↦ coordBox (dyadicBox hd box₀ m u).1 (dyadicBox hd box₀ m u).2
    let cellR : (m : ℕ) → (Fin m → Bool) → Set (Fin d → ℝ) :=
      fun m u ↦
        coordBox (bisectBox m hd true (dyadicBox hd box₀ m u)).1
          (bisectBox m hd true (dyadicBox hd box₀ m u)).2
    have hdB : ∀ m u, ∃ D : Set (Fin d → ℝ),
        D.Countable ∧ D ⊆ K ∩ cellB m u ∧ K ∩ cellB m u ⊆ closure D :=
      fun m u ↦ TopologicalSpace.exists_countable_dense_subset (K ∩ cellB m u)
    have hdR : ∀ m u, ∃ D : Set (Fin d → ℝ),
        D.Countable ∧ D ⊆ K ∩ cellR m u ∧ K ∩ cellR m u ⊆ closure D :=
      fun m u ↦ TopologicalSpace.exists_countable_dense_subset (K ∩ cellR m u)
    let denseB : (m : ℕ) → (Fin m → Bool) → Set (Fin d → ℝ) := fun m u ↦ (hdB m u).choose
    let denseR : (m : ℕ) → (Fin m → Bool) → Set (Fin d → ℝ) := fun m u ↦ (hdR m u).choose
    let supB : (m : ℕ) → (Fin m → Bool) → Ω → EReal :=
      fun m u ω ↦ ⨆ x ∈ denseB m u, L ω x
    let supR : (m : ℕ) → (Fin m → Bool) → Ω → EReal :=
      fun m u ω ↦ ⨆ x ∈ denseR m u, L ω x
    have hsupB_eq : ∀ m u ω, supB m u ω = ⨆ x ∈ K ∩ cellB m u, L ω x := fun m u ω ↦
      biSup_eq_of_subset_closure (hL_cont ω) Set.inter_subset_left
        (hdB m u).choose_spec.2.1 (hdB m u).choose_spec.2.2
    have hsupR_eq : ∀ m u ω, supR m u ω = ⨆ x ∈ K ∩ cellR m u, L ω x := fun m u ω ↦
      biSup_eq_of_subset_closure (hL_cont ω) Set.inter_subset_left
        (hdR m u).choose_spec.2.1 (hdR m u).choose_spec.2.2
    have hsupB_meas : ∀ m u, Measurable (supB m u) := fun m u ↦
      measurable_biSup_countable (hdB m u).choose_spec.1
        ((hdB m u).choose_spec.2.1.trans Set.inter_subset_left) hL_meas
    have hsupR_meas : ∀ m u, Measurable (supR m u) := fun m u ↦
      measurable_biSup_countable (hdR m u).choose_spec.1
        ((hdR m u).choose_spec.2.1.trans Set.inter_subset_left) hL_meas
    let goRight : (m : ℕ) → (Fin m → Bool) → Ω → Prop :=
      fun m u ω ↦ (K ∩ cellR m u).Nonempty ∧ supR m u ω = supB m u ω
    let step : (m : ℕ) → (Fin m → Bool) → Ω → Bool := fun m u ω ↦ decide (goRight m u ω)
    have hstep_meas : ∀ m u, MeasurableSet {ω | step m u ω = true} := by
      intro m u
      have hset : {ω | step m u ω = true} = {ω | goRight m u ω} := by
        ext ω; simp [step]
      rw [hset]
      exact measurableSet_nonempty_and_eq (hsupR_meas m u) (hsupB_meas m u)
    -- Step 3: Build the measurable dyadic path and prove the nonempty supremum invariant.
    let path : (m : ℕ) → Ω → (Fin m → Bool) := dyadicPath step
    let boxSeq : ℕ → Ω → (Fin d → ℝ) × (Fin d → ℝ) := fun m ω ↦ dyadicBox hd box₀ m (path m ω)
    have hboxSeq_succ : ∀ m ω,
        boxSeq (m + 1) ω = bisectBox m hd (step m (path m ω) ω) (boxSeq m ω) :=
      fun m ω ↦ dyadicBox_dyadicPath_succ hd box₀ step m ω
    have hboxSeq_le : ∀ m ω i, (boxSeq m ω).1 i ≤ (boxSeq m ω).2 i :=
      fun m ω i ↦ dyadicBox_le hd hbox₀_le m (path m ω) i
    have hinv : ∀ (m : ℕ) (ω : Ω),
        (K ∩ coordBox (boxSeq m ω).1 (boxSeq m ω).2).Nonempty ∧
          (⨆ x ∈ K ∩ coordBox (boxSeq m ω).1 (boxSeq m ω).2, L ω x) = ⨆ x ∈ K, L ω x := by
      intro m ω
      induction m with
      | zero =>
        have hK0 : K ∩ coordBox (boxSeq 0 ω).1 (boxSeq 0 ω).2 = K :=
          Set.inter_eq_left.mpr hK_box₀
        rw [hK0]
        exact ⟨hK_ne, rfl⟩
      | succ m ih =>
        rw [hboxSeq_succ m ω]
        exact bisection_step_invariant m hd (hboxSeq_le m ω) ih.1 ih.2
          (hsupB_eq m (path m ω) ω) (hsupR_eq m (path m ω) ω) (step m (path m ω) ω)
          (by simp only [step, decide_eq_true_eq, cellR, goRight, boxSeq])
    -- Step 4: Prove measurability of box centers and convergence to `xHat`.
    let centerSeq : ℕ → Ω → (Fin d → ℝ) := fun m ω ↦ boxCenter (boxSeq m ω)
    have hcenter_meas : ∀ m, Measurable (centerSeq m) := fun m ↦
      measurable_of_dyadicPath_comp step hstep_meas fun u ↦ boxCenter (dyadicBox hd box₀ m u)
    let xHat : Ω → (Fin d → ℝ) := fun ω i ↦ ⨆ m, (boxSeq m ω).1 i
    have ha_mono : ∀ ω i, Monotone fun m ↦ (boxSeq m ω).1 i := by
      intro ω i
      refine monotone_nat_of_le_succ fun m ↦ ?_
      rw [hboxSeq_succ m ω]
      exact bisectBox_mono_left m hd _ (hboxSeq_le m ω) i
    have hb_anti : ∀ ω i, Antitone fun m ↦ (boxSeq m ω).2 i := by
      intro ω i
      refine antitone_nat_of_succ_le fun m ↦ ?_
      rw [hboxSeq_succ m ω]
      exact bisectBox_anti_right m hd _ (hboxSeq_le m ω) i
    have ha_bdd : ∀ ω i m, (boxSeq m ω).1 i ≤ box₀.2 i := fun ω i m ↦
      (hboxSeq_le m ω i).trans (hb_anti ω i (Nat.zero_le m))
    have ha_tend : ∀ ω i, Tendsto (fun m ↦ (boxSeq m ω).1 i) atTop (𝓝 (xHat ω i)) :=
      fun ω i ↦ tendsto_atTop_ciSup (ha_mono ω i) ⟨box₀.2 i, fun _ ⟨m, hm⟩ ↦ hm ▸ ha_bdd ω i m⟩
    have hdiff_tend : ∀ ω i,
        Tendsto (fun m ↦ (boxSeq m ω).2 i - (boxSeq m ω).1 i) atTop (𝓝 0) := fun ω i ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_div_two_pow_div_atTop hd (box₀.2 i - box₀.1 i))
        (fun m ↦ sub_nonneg.mpr (hboxSeq_le m ω i))
        (fun m ↦ dyadicBox_width_le hd hbox₀_le m (path m ω) i)
    have hb_tend : ∀ ω i, Tendsto (fun m ↦ (boxSeq m ω).2 i) atTop (𝓝 (xHat ω i)) := by
      intro ω i
      have hadd : (fun m ↦ (boxSeq m ω).2 i) =
          fun m ↦ (boxSeq m ω).1 i + ((boxSeq m ω).2 i - (boxSeq m ω).1 i) := by
        ext m; ring
      rw [hadd]
      simpa only [add_zero] using (ha_tend ω i).add (hdiff_tend ω i)
    have hcenter_tend : Tendsto centerSeq atTop (𝓝 xHat) := by
      rw [tendsto_pi_nhds]
      intro ω
      rw [tendsto_pi_nhds]
      intro i
      have hdiv2 : (fun m ↦ centerSeq m ω i) =
          fun m ↦ ((boxSeq m ω).1 i + (boxSeq m ω).2 i) / 2 := rfl
      rw [hdiv2]
      simpa only [add_self_div_two] using ((ha_tend ω i).add (hb_tend ω i)).div_const 2
    refine ⟨xHat, measurable_of_tendsto_metrizable hcenter_meas hcenter_tend, fun ω ↦ ?_⟩
    -- Step 5: Verify `xHat ω ∈ K`.
    have hxHat_mem : xHat ω ∈ K := by
      choose z hz using fun m ↦ (hinv m ω).1
      have hz_tend : Tendsto z atTop (𝓝 (xHat ω)) := by
        rw [tendsto_pi_nhds]
        intro i
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le (ha_tend ω i) (hb_tend ω i)
          (fun m ↦ (mem_coordBox.mp (hz m).2 i).1)
          (fun m ↦ (mem_coordBox.mp (hz m).2 i).2)
      exact hK_cpct.isClosed.mem_of_tendsto hz_tend (Eventually.of_forall fun m ↦ (hz m).1)
    -- Step 6: Verify global maximality of `L ω (xHat ω)` over `K`.
    refine ⟨hxHat_mem, fun x hx ↦ ?_⟩
    by_contra! hlt
    obtain ⟨q, hq₁, hq₂⟩ := EReal.exists_rat_btwn_of_lt hlt
    let c : EReal := ((q : ℝ) : EReal)
    have hnhds : (L ω) ⁻¹' Set.Iio c ∈ 𝓝[K] (xHat ω) :=
      (hL_cont ω (xHat ω) hxHat_mem).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hq₁)
    obtain ⟨U, hU, hUK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hev_box : ∀ᶠ m in atTop, ∀ i : Fin d,
        xHat ω i - ε < (boxSeq m ω).1 i ∧ (boxSeq m ω).2 i < xHat ω i + ε :=
      eventually_all.mpr fun i ↦
        ((ha_tend ω i).eventually (eventually_gt_nhds (by linarith))).and
          ((hb_tend ω i).eventually (eventually_lt_nhds (by linarith)))
    obtain ⟨m, hm⟩ := hev_box.exists
    have hbox_sub : coordBox (boxSeq m ω).1 (boxSeq m ω).2 ⊆ U := by
      intro y hy
      refine hball (Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr fun i ↦ ?_))
      have hyi := mem_coordBox.mp hy i
      have hmi := hm i
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
    have hsup_le : (⨆ y ∈ K ∩ coordBox (boxSeq m ω).1 (boxSeq m ω).2, L ω y) ≤ c :=
      iSup_le fun y ↦ iSup_le fun hy ↦ le_of_lt (hUK ⟨hbox_sub hy.2, hy.1⟩)
    have hx_le : L ω x ≤ c := by
      calc
        L ω x ≤ ⨆ y ∈ K, L ω y := le_iSup_of_le x (le_iSup_of_le hx le_rfl)
        _ = ⨆ y ∈ K ∩ coordBox (boxSeq m ω).1 (boxSeq m ω).2, L ω y := (hinv m ω).2.symm
        _ ≤ c := hsup_le
    exact not_lt_of_ge hx_le hq₂

/-- Measurable argmax selection transferred along a closed topological embedding `e : X → Fin d → ℝ`
for any Borel measurable space `X`. -/
theorem exists_measurable_argmax_of_isClosedEmbedding
    {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {d : ℕ} {e : X → Fin d → ℝ} (he : Topology.IsClosedEmbedding e)
    {K : Set X} (hK_ne : K.Nonempty) (hK_cpct : IsCompact K)
    {L : Ω → X → EReal}
    (hL_meas : ∀ x ∈ K, Measurable fun ω ↦ L ω x)
    (hL_cont : ∀ ω, ContinuousOn (L ω) K) :
    ∃ xHat : Ω → X,
      Measurable xHat ∧ ∀ ω, xHat ω ∈ K ∧ ∀ x ∈ K, L ω x ≤ L ω (xHat ω) := by
  -- Step 1: Extract a Borel measurable left inverse `g` of `e` that is continuous on `e '' K`.
  have : Nonempty X := ⟨hK_ne.choose⟩
  have hme := he.measurableEmbedding
  let g : (Fin d → ℝ) → X := hme.invFun
  have hg_left : ∀ x, g (e x) = x := fun x ↦ hme.leftInverse_invFun x
  have hg_cont : ContinuousOn g (e '' K) := by
    rintro _ ⟨x, _, rfl⟩
    rw [he.isInducing.continuousWithinAt_iff]
    refine continuousWithinAt_id.congr ?_ ?_
    · rintro _ ⟨x', _, rfl⟩
      simp only [Function.comp_apply, hg_left x', id_eq]
    · simp only [Function.comp_apply, hg_left x, id_eq]
  have hg_maps : MapsTo g (e '' K) K := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [hg_left x] using hx
  -- Step 2: Apply `exists_measurable_argmax_finFun` to `e '' K` and `fun ω y ↦ L ω (g y)`.
  have hL'_meas : ∀ y ∈ e '' K, Measurable fun ω ↦ L ω (g y) := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [hg_left x] using hL_meas x hx
  have hL'_cont : ∀ ω, ContinuousOn (fun y ↦ L ω (g y)) (e '' K) := fun ω ↦
    (hL_cont ω).comp hg_cont hg_maps
  obtain ⟨yHat, hyHat_meas, hyHat_max⟩ :=
    exists_measurable_argmax_finFun (Set.Nonempty.image e hK_ne) (hK_cpct.image he.continuous)
      hL'_meas hL'_cont
  -- Step 3: Pull the selector back along `g`.
  refine ⟨g ∘ yHat, hme.measurable_invFun.comp hyHat_meas, fun ω ↦ ?_⟩
  rcases hyHat_max ω with ⟨⟨x, hxK, hxy⟩, hmax⟩
  refine ⟨?_, fun x' hx' ↦ ?_⟩
  · simp only [Function.comp_apply, ← hxy, hg_left x, hxK]
  · simpa only [Function.comp_apply, hg_left x'] using hmax (e x') ⟨x', hx', rfl⟩

private def matrixHomeomorphFinFun (K₁ K₂ : ℕ) :
    Matrix (Fin K₁) (Fin K₂) ℝ ≃ₜ (Fin (K₁ * K₂) → ℝ) where
  toFun Xi k := Xi (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun x := Matrix.of fun i j ↦ x (finProdFinEquiv (i, j))
  left_inv Xi := by ext i j; simp
  right_inv x := by ext k; exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  continuous_toFun := continuous_pi fun k ↦ continuous_id.matrix_elem _ _
  continuous_invFun := continuous_matrix fun i j ↦ continuous_apply _

/-- Measurable argmax selection on compact subsets of real matrices
`Matrix (Fin K₁) (Fin K₂) ℝ`. -/
theorem exists_measurable_argmax_matrix
    {Ω : Type*} [MeasurableSpace Ω] {K₁ K₂ : ℕ}
    {K : Set (Matrix (Fin K₁) (Fin K₂) ℝ)}
    (hK_ne : K.Nonempty) (hK_cpct : IsCompact K)
    {L : Ω → Matrix (Fin K₁) (Fin K₂) ℝ → EReal}
    (hL_meas : ∀ Xi ∈ K, Measurable fun ω ↦ L ω Xi)
    (hL_cont : ∀ ω, ContinuousOn (L ω) K) :
    ∃ XiHat : Ω → Matrix (Fin K₁) (Fin K₂) ℝ,
      Measurable XiHat ∧ ∀ ω, XiHat ω ∈ K ∧ ∀ Xi ∈ K, L ω Xi ≤ L ω (XiHat ω) :=
  exists_measurable_argmax_of_isClosedEmbedding
    (matrixHomeomorphFinFun K₁ K₂).isClosedEmbedding hK_ne hK_cpct hL_meas hL_cont

/-- Concrete non-degenerate witness on `[0, 1] ⊆ (Fin 1 → ℝ)`: for the `ω`-dependent
quadratic objective `L ω x = -((x 0 - max 0 (min 1 ω)) ^ 2 : ℝ)` on `K = [0, 1]`,
`exists_measurable_argmax_finFun` produces a Borel measurable selector `xHat : ℝ → (Fin 1 → ℝ)`
taking values in `K`, maximizing `L ω` over `K` for every `ω : ℝ`, and distinguishing
`ω = 1 / 3` from `ω = 2 / 3`. -/
theorem exists_measurable_argmax_unitInterval_witness :
    let K : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    let L : ℝ → (Fin 1 → ℝ) → EReal :=
      fun ω x ↦ ((-(x 0 - max 0 (min 1 ω)) ^ 2 : ℝ) : EReal)
    ∃ xHat : ℝ → (Fin 1 → ℝ),
      Measurable xHat ∧
      (∀ ω, xHat ω ∈ K ∧ ∀ x ∈ K, L ω x ≤ L ω (xHat ω)) ∧
      xHat (1 / 3) ≠ xHat (2 / 3) := by
  intro K L
  have hK_ne : K.Nonempty := ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hK_cpct : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hL_meas : ∀ x ∈ K, Measurable fun ω ↦ L ω x := fun x _ ↦
    (continuous_coe_real_ereal.comp (by fun_prop)).measurable
  have hL_cont : ∀ ω, ContinuousOn (L ω) K := fun ω ↦
    (continuous_coe_real_ereal.comp (by fun_prop)).continuousOn
  obtain ⟨xHat, hxHat_meas, hxHat_max⟩ :=
    exists_measurable_argmax_finFun hK_ne hK_cpct hL_meas hL_cont
  have hval : ∀ ω : ℝ, xHat ω 0 = max 0 (min 1 ω) := by
    intro ω
    let m : ℝ := max 0 (min 1 ω)
    have hm_mem : (fun _ : Fin 1 ↦ m) ∈ K := fun _ _ ↦
      ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 ω)⟩
    have hle := (hxHat_max ω).2 (fun _ ↦ m) hm_mem
    have hzero : L ω (fun _ ↦ m) = (0 : EReal) := by simp [L, m]
    rw [hzero] at hle
    have hreal : (0 : ℝ) ≤ -(xHat ω 0 - m) ^ 2 := EReal.coe_le_coe_iff.mp hle
    have hsq : (xHat ω 0 - m) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  refine ⟨xHat, hxHat_meas, hxHat_max, fun heq ↦ ?_⟩
  have h0 : xHat (1 / 3) 0 = xHat (2 / 3) 0 := congrFun heq 0
  rw [hval (1 / 3), hval (2 / 3)] at h0
  norm_num at h0

end MeasureTheory
