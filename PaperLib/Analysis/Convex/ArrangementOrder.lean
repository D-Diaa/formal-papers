/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Arrangement Ordering, Arrangement-Increasing Functions, and Total Positivity of Order Two

Building on `PaperLib.Analysis.Convex.Majorization` (`TauCeti.incSort`, `TauCeti.decSort`,
`Tuple.sort`, `Tuple.sortDesc`), this module develops the Marshall–Olkin arrangement ordering on
pairs of finite real tuples `Fin n → ℝ`, arrangement-increasing (`AI`) functions, and totally
positive kernels of order two (`TP_2`):

1. **Arrangement equivalence (`=^a`)**: `TauCeti.ArrangementEquiv`, equivalence relation laws,
   pair-swap symmetry, joint permutation invariance, left/right postcomposition, and canonical
   sorting normal forms (`TauCeti.arrangementEquiv_incSort_pair`,
   `TauCeti.arrangementEquiv_decSort_pair`).
2. **Arrangement steps and order (`≤^a`)**: `TauCeti.IsArrangementStep`, `TauCeti.ArrangementLe`,
   equivalence with the Marshall–Olkin sorted-chain definition (`TauCeti.arrangementLe_iff_chain`),
   pair-swap symmetry, monotone/antitone postcomposition (including inversion on positive tuples),
   and the four extremal rearrangement bounds.
3. **Rearrangement inequality, antisymmetry, and `Fin 2` characterization**:
   `TauCeti.ArrangementLe.sum_mul_le`, `TauCeti.ArrangementLe.arrangementEquiv_of_sum_mul_eq`,
   `TauCeti.ArrangementLe.antisymm`, Hardy–Littlewood–Pólya bounds, and
   `TauCeti.arrangementLe_fin2_iff`.
4. **Arrangement-increasing (`AI`) functions and `TP_2` kernels**:
   `TauCeti.IsArrangementIncreasingOn`, `TauCeti.IsArrangementIncreasing`, pairwise-swap and
   joint-permutation characterizations, `TauCeti.isArrangementIncreasing_indicator_sum_mul_ge`,
   `TauCeti.IsTP2On`, and `TauCeti.IsTP2On.prod_isArrangementIncreasingOn`.
5. **Non-vacuity and separation witnesses**: strict `Fin 2` comparability, `Fin 3` incomparability
   with equal inner products, exponential `TP_2` positive/negative kernels, and a non-`AI` witness.

## Main declarations

* `TauCeti.ArrangementEquiv`, `TauCeti.arrangementEquiv_equivalence`,
  `TauCeti.arrangementEquiv_prod_swap_iff`, `TauCeti.arrangementEquiv_incSort_pair`
* `TauCeti.IsArrangementStep`, `TauCeti.ArrangementLe`, `TauCeti.arrangementLe_iff_chain`,
  `TauCeti.arrangementLe_prod_swap_iff`, `TauCeti.ArrangementLe.map_right_of_monotoneOn`,
  `TauCeti.ArrangementLe.map_right_of_antitoneOn`, `TauCeti.arrangementLe_inv_right_iff_of_pos`
* `TauCeti.arrangementLe_incSort_decSort_left`, `TauCeti.arrangementLe_incSort_incSort_right`,
  `TauCeti.arrangementLe_decSort_incSort_left`, `TauCeti.arrangementLe_decSort_decSort_right`
* `TauCeti.ArrangementLe.sum_mul_le`, `TauCeti.ArrangementLe.arrangementEquiv_of_sum_mul_eq`,
  `TauCeti.ArrangementLe.antisymm`, `TauCeti.arrangementLe_fin2_iff`
* `TauCeti.IsArrangementIncreasingOn`, `TauCeti.IsArrangementIncreasing`,
  `TauCeti.isArrangementIncreasingOn_iff_perm_and_swap`,
  `TauCeti.isArrangementIncreasing_indicator_sum_mul_ge`
* `TauCeti.IsTP2On`, `TauCeti.IsTP2On.prod_isArrangementIncreasingOn`, `TauCeti.isTP2On_exp_mul`
* `TauCeti.exists_arrangementLe_strict_fin2`, `TauCeti.exists_incomparable_arrangementLe_fin3`,
  `TauCeti.not_isTP2On_exp_neg_mul`, `TauCeti.not_isArrangementIncreasing_neg_sum_mul`
-/

public section

open Finset Function

namespace TauCeti

/-! ### 1. Arrangement equivalence (`=^a`) -/

section ArrangementEquiv

variable {n : ℕ} {p₁ p₂ p₃ : (Fin n → ℝ) × (Fin n → ℝ)} {x y x' y' : Fin n → ℝ}

/-- **Arrangement equivalence** (`p₁ =^a p₂`): two pairs of real `n`-tuples agree up to a common
coordinate permutation. -/
def ArrangementEquiv (p₁ p₂ : (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), p₁.1 = p₂.1 ∘ σ ∧ p₁.2 = p₂.2 ∘ σ

theorem arrangementEquiv_def :
    ArrangementEquiv p₁ p₂ ↔ ∃ σ : Equiv.Perm (Fin n), p₁.1 = p₂.1 ∘ σ ∧ p₁.2 = p₂.2 ∘ σ := by
  rw [ArrangementEquiv]

@[simp, grind =]
theorem arrangementEquiv_iff :
    ArrangementEquiv p₁ p₂ ↔ ∃ σ : Equiv.Perm (Fin n), p₁.1 = p₂.1 ∘ σ ∧ p₁.2 = p₂.2 ∘ σ :=
  arrangementEquiv_def

theorem ArrangementEquiv.refl (p : (Fin n → ℝ) × (Fin n → ℝ)) : ArrangementEquiv p p :=
  ⟨1, rfl, rfl⟩

theorem ArrangementEquiv.symm (h : ArrangementEquiv p₁ p₂) : ArrangementEquiv p₂ p₁ := by
  rcases arrangementEquiv_def.mp h with ⟨σ, h1, h2⟩
  exact arrangementEquiv_def.mpr ⟨σ⁻¹, by ext i; simp [h1], by ext i; simp [h2]⟩

theorem ArrangementEquiv.trans (h₁₂ : ArrangementEquiv p₁ p₂) (h₂₃ : ArrangementEquiv p₂ p₃) :
    ArrangementEquiv p₁ p₃ := by
  rcases arrangementEquiv_def.mp h₁₂ with ⟨σ, h1, h2⟩
  rcases arrangementEquiv_def.mp h₂₃ with ⟨τ, h3, h4⟩
  exact arrangementEquiv_def.mpr ⟨τ * σ, by rw [h1, h3]; rfl, by rw [h2, h4]; rfl⟩

/-- `ArrangementEquiv` is an equivalence relation on pairs of real `n`-tuples. -/
theorem arrangementEquiv_equivalence : Equivalence (@ArrangementEquiv n) :=
  ⟨ArrangementEquiv.refl, ArrangementEquiv.symm, ArrangementEquiv.trans⟩

/-- Swapping the two tuples preserves arrangement equivalence. -/
theorem arrangementEquiv_prod_swap_iff :
    ArrangementEquiv (x, y) (x', y') ↔ ArrangementEquiv (y, x) (y', x') := by
  simp only [arrangementEquiv_iff]
  exact ⟨fun ⟨σ, h1, h2⟩ ↦ ⟨σ, h2, h1⟩, fun ⟨σ, h1, h2⟩ ↦ ⟨σ, h2, h1⟩⟩

theorem ArrangementEquiv.prod_swap (h : ArrangementEquiv (x, y) (x', y')) :
    ArrangementEquiv (y, x) (y', x') := arrangementEquiv_prod_swap_iff.mp h

theorem arrangementEquiv_comp_perm_left (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ArrangementEquiv (x ∘ σ, y ∘ σ) (x, y) := arrangementEquiv_def.mpr ⟨σ, rfl, rfl⟩

theorem arrangementEquiv_comp_perm_right (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ArrangementEquiv (x, y) (x ∘ σ, y ∘ σ) := (arrangementEquiv_comp_perm_left x y σ).symm

/-- Postcomposing the second tuple with any scalar function preserves arrangement equivalence. -/
theorem ArrangementEquiv.map_right (f : ℝ → ℝ) (h : ArrangementEquiv (x, y) (x', y')) :
    ArrangementEquiv (x, f ∘ y) (x', f ∘ y') := by
  rcases arrangementEquiv_def.mp h with ⟨σ, h1, h2⟩
  exact arrangementEquiv_def.mpr ⟨σ, h1, by dsimp only at h2 ⊢; rw [h2]; rfl⟩

/-- Postcomposing the first tuple with any scalar function preserves arrangement equivalence. -/
theorem ArrangementEquiv.map_left (f : ℝ → ℝ) (h : ArrangementEquiv (x, y) (x', y')) :
    ArrangementEquiv (f ∘ x, y) (f ∘ x', y') := (h.prod_swap.map_right f).prod_swap

/-- Every pair `(x, y)` is arrangement-equivalent to `(incSort x, y ∘ Tuple.sort x)`. -/
theorem arrangementEquiv_incSort_pair (x y : Fin n → ℝ) :
    ArrangementEquiv (x, y) (incSort x, y ∘ Tuple.sort x) := by
  rw [incSort_def]; exact arrangementEquiv_comp_perm_right x y (Tuple.sort x)

/-- Every pair `(x, y)` is arrangement-equivalent to `(decSort x, y ∘ Tuple.sortDesc x)`. -/
theorem arrangementEquiv_decSort_pair (x y : Fin n → ℝ) :
    ArrangementEquiv (x, y) (decSort x, y ∘ Tuple.sortDesc x) := by
  rw [decSort_eq_comp_sortDesc]; exact arrangementEquiv_comp_perm_right x y (Tuple.sortDesc x)

theorem ArrangementEquiv.incSort_fst_eq (h : ArrangementEquiv p₁ p₂) :
    incSort p₁.1 = incSort p₂.1 := by
  rcases arrangementEquiv_def.mp h with ⟨σ, h1, _⟩; rw [h1, incSort_comp_perm]

theorem ArrangementEquiv.incSort_snd_eq (h : ArrangementEquiv p₁ p₂) :
    incSort p₁.2 = incSort p₂.2 := by
  rcases arrangementEquiv_def.mp h with ⟨σ, _, h2⟩; rw [h2, incSort_comp_perm]

theorem ArrangementEquiv.sum_mul_eq (h : ArrangementEquiv p₁ p₂) :
    ∑ i, p₁.1 i * p₁.2 i = ∑ i, p₂.1 i * p₂.2 i := by
  rcases arrangementEquiv_def.mp h with ⟨σ, h1, h2⟩
  rw [h1, h2]; exact Equiv.sum_comp σ (fun i ↦ p₂.1 i * p₂.2 i)

theorem ArrangementEquiv.prod_eq (h : ArrangementEquiv p₁ p₂) (K : ℝ → ℝ → ℝ) :
    ∏ i, K (p₁.1 i) (p₁.2 i) = ∏ i, K (p₂.1 i) (p₂.2 i) := by
  rcases arrangementEquiv_def.mp h with ⟨σ, h1, h2⟩
  rw [h1, h2]; exact Equiv.prod_comp σ (fun i ↦ K (p₂.1 i) (p₂.2 i))

end ArrangementEquiv

/-! ### 2. Simple arrangement steps and the arrangement order (`≤^a`) -/

section ArrangementOrder

variable {n : ℕ} {p₁ p₂ p₃ : (Fin n → ℝ) × (Fin n → ℝ)} {x y x' y' u v : Fin n → ℝ}

/-- An elementary **arrangement step** moving `p₁ = (x, y)` to a more similarly ordered pair
`p₂ = (x, y ∘ Equiv.swap i j)` by swapping misaligned coordinates `x i ≤ x j` and `y j ≤ y i`. -/
def IsArrangementStep (p₁ p₂ : (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  p₂.1 = p₁.1 ∧
    ∃ i j : Fin n, p₁.1 i ≤ p₁.1 j ∧ p₁.2 j ≤ p₁.2 i ∧ p₂.2 = p₁.2 ∘ Equiv.swap i j

theorem isArrangementStep_def :
    IsArrangementStep p₁ p₂ ↔
      p₂.1 = p₁.1 ∧
        ∃ i j : Fin n, p₁.1 i ≤ p₁.1 j ∧ p₁.2 j ≤ p₁.2 i ∧ p₂.2 = p₁.2 ∘ Equiv.swap i j := by
  rw [IsArrangementStep]

@[simp, grind =]
theorem isArrangementStep_iff :
    IsArrangementStep p₁ p₂ ↔
      p₂.1 = p₁.1 ∧
        ∃ i j : Fin n, p₁.1 i ≤ p₁.1 j ∧ p₁.2 j ≤ p₁.2 i ∧ p₂.2 = p₁.2 ∘ Equiv.swap i j :=
  isArrangementStep_def

theorem isArrangementStep_of_swap {i j : Fin n} (hx : x i ≤ x j) (hy : y j ≤ y i) :
    IsArrangementStep (x, y) (x, y ∘ Equiv.swap i j) :=
  isArrangementStep_def.mpr ⟨rfl, i, j, hx, hy, rfl⟩

/-- **Arrangement ordering** (`p₁ ≤^a p₂`): `p₂` is more similarly ordered than `p₁`, defined as the
reflexive-transitive closure of joint coordinate permutations (`ArrangementEquiv`) and elementary
alignment-improving coordinate swaps (`IsArrangementStep`). -/
def ArrangementLe (p₁ p₂ : (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  Relation.ReflTransGen (fun q₁ q₂ ↦ ArrangementEquiv q₁ q₂ ∨ IsArrangementStep q₁ q₂) p₁ p₂

theorem arrangementLe_def :
    ArrangementLe p₁ p₂ ↔
      Relation.ReflTransGen (fun q₁ q₂ ↦ ArrangementEquiv q₁ q₂ ∨ IsArrangementStep q₁ q₂)
        p₁ p₂ := by
  rw [ArrangementLe]

theorem ArrangementLe.refl (p : (Fin n → ℝ) × (Fin n → ℝ)) : ArrangementLe p p :=
  arrangementLe_def.mpr .refl

theorem ArrangementLe.trans (h₁₂ : ArrangementLe p₁ p₂) (h₂₃ : ArrangementLe p₂ p₃) :
    ArrangementLe p₁ p₃ :=
  arrangementLe_def.mpr ((arrangementLe_def.mp h₁₂).trans (arrangementLe_def.mp h₂₃))

theorem ArrangementLe.of_arrangementEquiv (h : ArrangementEquiv p₁ p₂) : ArrangementLe p₁ p₂ :=
  arrangementLe_def.mpr (.single (.inl h))

theorem ArrangementLe.of_step (h : IsArrangementStep p₁ p₂) : ArrangementLe p₁ p₂ :=
  arrangementLe_def.mpr (.single (.inr h))

theorem ArrangementLe.of_swap {i j : Fin n} (hx : x i ≤ x j) (hy : y j ≤ y i) :
    ArrangementLe (x, y) (x, y ∘ Equiv.swap i j) := .of_step (isArrangementStep_of_swap hx hy)

theorem ArrangementLe.comp_perm_left (σ : Equiv.Perm (Fin n)) (h : ArrangementLe (x, y) (x', y')) :
    ArrangementLe (x ∘ σ, y ∘ σ) (x', y') :=
  (ArrangementLe.of_arrangementEquiv (arrangementEquiv_comp_perm_left x y σ)).trans h

theorem ArrangementLe.comp_perm_right (σ : Equiv.Perm (Fin n)) (h : ArrangementLe (x, y) (x', y')) :
    ArrangementLe (x, y) (x' ∘ σ, y' ∘ σ) :=
  h.trans (.of_arrangementEquiv (arrangementEquiv_comp_perm_right x' y' σ))

theorem arrangementLe_comp_perm_iff (x y x' y' : Fin n → ℝ) (σ τ : Equiv.Perm (Fin n)) :
    ArrangementLe (x ∘ σ, y ∘ σ) (x' ∘ τ, y' ∘ τ) ↔ ArrangementLe (x, y) (x', y') :=
  ⟨fun h ↦ (ArrangementLe.of_arrangementEquiv (arrangementEquiv_comp_perm_right x y σ)).trans
    (h.trans (.of_arrangementEquiv (arrangementEquiv_comp_perm_left x' y' τ))),
    fun h ↦ (h.comp_perm_left σ).comp_perm_right τ⟩

theorem ArrangementLe.incSort_fst_eq (h : ArrangementLe p₁ p₂) : incSort p₁.1 = incSort p₂.1 := by
  replace h := arrangementLe_def.mp h
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with heq | hst
    · exact ih.trans heq.incSort_fst_eq
    · rcases isArrangementStep_def.mp hst with ⟨h1, _⟩; exact ih.trans (congrArg incSort h1.symm)

theorem ArrangementLe.incSort_snd_eq (h : ArrangementLe p₁ p₂) : incSort p₁.2 = incSort p₂.2 := by
  replace h := arrangementLe_def.mp h
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with heq | hst
    · exact ih.trans heq.incSort_snd_eq
    · rcases isArrangementStep_def.mp hst with ⟨_, i, j, _, _, h2⟩; rw [ih, h2, incSort_comp_perm]

/-- Swapping the two tuples preserves the arrangement order. -/
theorem ArrangementLe.prod_swap (h : ArrangementLe (x, y) (u, v)) :
    ArrangementLe (y, x) (v, u) := by
  suffices ∀ q₁ q₂ : (Fin n → ℝ) × (Fin n → ℝ), ArrangementLe q₁ q₂ →
      ArrangementLe (q₁.2, q₁.1) (q₂.2, q₂.1) from this (x, y) (u, v) h
  intro q₁ q₂ hq; replace hq := arrangementLe_def.mp hq
  induction hq with
  | refl => exact .refl _
  | tail _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with heq | hst
    · exact .of_arrangementEquiv (ArrangementEquiv.prod_swap heq)
    · rcases isArrangementStep_def.mp hst with ⟨h1, i, j, hx, hy, h2⟩
      exact (ArrangementLe.of_swap hy hx).trans (.of_arrangementEquiv (arrangementEquiv_def.mpr
        ⟨Equiv.swap i j, by rw [h2]; ext k; simp, by rw [h1, Equiv.swap_comm]⟩))

/-- Swapping both tuple pairs gives an equivalent arrangement-order relation. -/
theorem arrangementLe_prod_swap_iff :
    ArrangementLe (x, y) (u, v) ↔ ArrangementLe (y, x) (v, u) :=
  ⟨ArrangementLe.prod_swap, ArrangementLe.prod_swap⟩

private lemma comp_swap_eq_self {w : Fin n → ℝ} {a b : Fin n} (hab : w a = w b) :
    w ∘ Equiv.swap a b = w := by
  ext k; by_cases hka : k = a
  · subst hka; simp [hab]
  · by_cases hkb : k = b
    · subst hkb; simp [hab]
    · simp [Equiv.swap_apply_of_ne_of_ne hka hkb]

private lemma comp_swap_conj (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (w ∘ Equiv.swap i j) ∘ σ = (w ∘ σ) ∘ Equiv.swap (σ.symm i) (σ.symm j) := by
  ext k; simp only [Function.comp_apply]; congr 1
  by_cases h1 : k = σ.symm i
  · subst h1; simp
  · by_cases h2 : k = σ.symm j
    · subst h2; simp
    · have h1' : σ k ≠ i := fun h ↦ h1 (σ.symm_apply_eq.mpr h.symm).symm
      have h2' : σ k ≠ j := fun h ↦ h2 (σ.symm_apply_eq.mpr h.symm).symm
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']

/-- **Marshall–Olkin sorted-chain characterization** of `ArrangementLe`: `p₁ ≤^a p₂` holds if and
only if there exists a finite chain `φ 0, …, φ m` with `p₁ =^a (incSort p₁.1, φ 0)`,
`(incSort p₁.1, φ (Fin.last m)) =^a p₂`, and each step `φ s.succ` obtained from `φ s.castSucc` by
transposing two indices `i < j` with `φ s.castSucc j < φ s.castSucc i`. -/
theorem arrangementLe_iff_chain :
    ArrangementLe p₁ p₂ ↔
      ∃ (m : ℕ) (φ : Fin (m + 1) → Fin n → ℝ),
        ArrangementEquiv p₁ (incSort p₁.1, φ 0) ∧
        ArrangementEquiv (incSort p₁.1, φ (Fin.last m)) p₂ ∧
        ∀ s : Fin m, ∃ i j : Fin n,
          i < j ∧ φ s.castSucc j < φ s.castSucc i ∧
            φ s.succ = φ s.castSucc ∘ Equiv.swap i j := by
  constructor
  · intro h; replace h := arrangementLe_def.mp h
    induction h with
    | refl =>
      exact ⟨0, fun _ ↦ p₁.2 ∘ Tuple.sort p₁.1, arrangementEquiv_incSort_pair p₁.1 p₁.2,
        (arrangementEquiv_incSort_pair p₁.1 p₁.2).symm, fun s ↦ Fin.elim0 s⟩
    | @tail b c _ hstep ih =>
      rcases ih with ⟨m, φ, hstart, hend, hchain⟩
      rcases hstep with heq | hst
      · exact ⟨m, φ, hstart, hend.trans heq, hchain⟩
      · rcases isArrangementStep_def.mp hst with ⟨hb1, i, j, hxi, hyj, hb2⟩
        rcases arrangementEquiv_def.mp hend with ⟨σ, hσ1, hσ2⟩
        dsimp only at hσ1 hσ2; set a := σ.symm i; set d := σ.symm j
        have hxa : incSort p₁.1 a ≤ incSort p₁.1 d := by
          rw [hσ1]; simpa [a, d, Function.comp_apply] using hxi
        have hyd : φ (Fin.last m) d ≤ φ (Fin.last m) a := by
          rw [hσ2]; simpa [a, d, Function.comp_apply] using hyj
        have hc2 : (φ (Fin.last m) ∘ Equiv.swap a d) = c.2 ∘ σ := by
          rw [hb2, hσ2, comp_swap_conj]
        rcases eq_or_lt_of_le hyd with hyd_eq | hyd_lt
        · exact ⟨m, φ, hstart, arrangementEquiv_def.mpr ⟨σ, by rw [hb1, hσ1],
            by dsimp only; rw [← hc2, comp_swap_eq_self hyd_eq.symm]⟩, hchain⟩
        · rcases eq_or_lt_of_le hxa with hxa_eq | hxa_lt
          · exact ⟨m, φ, hstart, arrangementEquiv_def.mpr ⟨σ * Equiv.swap a d,
              by change incSort p₁.1 = (c.1 ∘ σ) ∘ Equiv.swap a d
                 rw [hb1, ← hσ1, comp_swap_eq_self hxa_eq],
              by change φ (Fin.last m) = (c.2 ∘ σ) ∘ Equiv.swap a d
                 rw [← hc2]; ext k; simp⟩, hchain⟩
          · have had : a < d := by
              by_contra hnot
              exact not_le_of_gt hxa_lt (incSort_monotone p₁.1 (le_of_not_gt hnot))
            let φ' : Fin (m + 2) → Fin n → ℝ := Fin.snoc φ (φ (Fin.last m) ∘ Equiv.swap a d)
            refine ⟨m + 1, φ', by simpa [φ', Fin.snoc_castSucc] using hstart,
              arrangementEquiv_def.mpr ⟨σ, by rw [hb1, hσ1],
                by dsimp only; simpa [φ', Fin.snoc_last] using hc2⟩, fun s ↦ Fin.lastCases ?_ ?_ s⟩
            · exact ⟨a, d, had, by simpa [φ', Fin.snoc_castSucc] using hyd_lt,
                by simp [φ', Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]⟩
            · intro t; simpa [φ', Fin.snoc_castSucc, ← Fin.castSucc_succ] using hchain t
  · rintro ⟨m, φ, hstart, hend, hchain⟩
    have hmid : ∀ k (hk : k ≤ m),
        ArrangementLe (incSort p₁.1, φ 0) (incSort p₁.1, φ ⟨k, Nat.lt_succ_of_le hk⟩) := by
      intro k hk; induction k with
      | zero => exact .refl _
      | succ k ih =>
        have hk' : k < m := Nat.lt_of_succ_le hk
        rcases hchain ⟨k, hk'⟩ with ⟨i, j, hij, hyij, hφ⟩
        have hcast : (⟨k, hk'⟩ : Fin m).castSucc = ⟨k, Nat.lt_succ_of_le hk'.le⟩ := rfl
        have hsucc : (⟨k, hk'⟩ : Fin m).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
        rw [hcast] at hyij; rw [hcast, hsucc] at hφ
        exact (ih hk'.le).trans (by rw [hφ]; exact .of_swap (incSort_monotone p₁.1 hij.le) hyij.le)
    exact (ArrangementLe.of_arrangementEquiv hstart).trans
      ((hmid m le_rfl).trans (.of_arrangementEquiv hend))

private lemma ArrangementLe.mem_right {I : Set ℝ} (h : ArrangementLe p₁ p₂)
    (hy : ∀ i, p₁.2 i ∈ I) : ∀ i, p₂.2 i ∈ I := by
  rcases incSort_eq_iff_exists_perm.mp h.incSort_snd_eq.symm with ⟨σ, hσ⟩
  intro i; rw [hσ]; exact hy (σ i)

/-- Postcomposing the second tuple with a function monotone on `I` preserves `ArrangementLe`. -/
theorem ArrangementLe.map_right_of_monotoneOn {f : ℝ → ℝ} {I : Set ℝ} (hf : MonotoneOn f I)
    (hy : ∀ i, y i ∈ I) (h : ArrangementLe (x, y) (x', y')) :
    ArrangementLe (x, f ∘ y) (x', f ∘ y') := by
  suffices ∀ q₁ q₂ : (Fin n → ℝ) × (Fin n → ℝ), ArrangementLe q₁ q₂ → (∀ i, q₁.2 i ∈ I) →
      ArrangementLe (q₁.1, f ∘ q₁.2) (q₂.1, f ∘ q₂.2) from this (x, y) (x', y') h hy
  intro q₁ q₂ hq hqI; replace hq := arrangementLe_def.mp hq
  induction hq with
  | refl => exact .refl _
  | @tail b c h1b hstep ih =>
    have hbI : ∀ i, b.2 i ∈ I := ArrangementLe.mem_right (arrangementLe_def.mpr h1b) hqI
    refine ih.trans ?_
    rcases hstep with heq | hst
    · exact .of_arrangementEquiv (ArrangementEquiv.map_right f heq)
    · rcases isArrangementStep_def.mp hst with ⟨h1, i, j, hxi, hyj, h2⟩
      have hstep' : ArrangementLe (b.1, f ∘ b.2) (b.1, (f ∘ b.2) ∘ Equiv.swap i j) :=
        .of_swap hxi (hf (hbI j) (hbI i) hyj)
      simpa only [h1, h2, Function.comp_assoc] using hstep'

/-- Postcomposing the second tuple with a globally monotone function preserves `ArrangementLe`. -/
theorem ArrangementLe.map_right_of_monotone {f : ℝ → ℝ} (hf : Monotone f)
    (h : ArrangementLe (x, y) (x', y')) : ArrangementLe (x, f ∘ y) (x', f ∘ y') :=
  h.map_right_of_monotoneOn (hf.monotoneOn Set.univ) (fun _ ↦ Set.mem_univ _)

/-- Postcomposing the second tuple with a function antitone on `I` reverses `ArrangementLe`. -/
theorem ArrangementLe.map_right_of_antitoneOn {f : ℝ → ℝ} {I : Set ℝ} (hf : AntitoneOn f I)
    (hy : ∀ i, y i ∈ I) (h : ArrangementLe (x, y) (x', y')) :
    ArrangementLe (x', f ∘ y') (x, f ∘ y) := by
  suffices ∀ q₁ q₂ : (Fin n → ℝ) × (Fin n → ℝ), ArrangementLe q₁ q₂ → (∀ i, q₁.2 i ∈ I) →
      ArrangementLe (q₂.1, f ∘ q₂.2) (q₁.1, f ∘ q₁.2) from this (x, y) (x', y') h hy
  intro q₁ q₂ hq hqI; replace hq := arrangementLe_def.mp hq
  induction hq with
  | refl => exact .refl _
  | @tail b c h1b hstep ih =>
    have hbI : ∀ i, b.2 i ∈ I := ArrangementLe.mem_right (arrangementLe_def.mpr h1b) hqI
    refine ArrangementLe.trans ?_ ih
    rcases hstep with heq | hst
    · exact .of_arrangementEquiv (ArrangementEquiv.map_right f heq.symm)
    · rcases isArrangementStep_def.mp hst with ⟨h1, i, j, hxi, hyj, h2⟩
      have hfj : (f ∘ c.2) j ≤ (f ∘ c.2) i := by
        simp only [h2, Function.comp_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
        exact hf (hbI j) (hbI i) hyj
      have hback : (f ∘ c.2) ∘ Equiv.swap i j = f ∘ b.2 := by rw [h2]; ext k; simp
      rw [h1, ← hback]; exact .of_swap hxi hfj

/-- Postcomposing the second tuple with a globally antitone function reverses `ArrangementLe`. -/
theorem ArrangementLe.map_right_of_antitone {f : ℝ → ℝ} (hf : Antitone f)
    (h : ArrangementLe (x, y) (x', y')) : ArrangementLe (x', f ∘ y') (x, f ∘ y) :=
  h.map_right_of_antitoneOn (hf.antitoneOn Set.univ) (fun _ ↦ Set.mem_univ _)

/-- Postcomposing the first tuple with a function monotone on `I` preserves `ArrangementLe`. -/
theorem ArrangementLe.map_left_of_monotoneOn {f : ℝ → ℝ} {I : Set ℝ} (hf : MonotoneOn f I)
    (hx : ∀ i, x i ∈ I) (h : ArrangementLe (x, y) (x', y')) :
    ArrangementLe (f ∘ x, y) (f ∘ x', y') := (h.prod_swap.map_right_of_monotoneOn hf hx).prod_swap

/-- Postcomposing the first tuple with a globally monotone function preserves `ArrangementLe`. -/
theorem ArrangementLe.map_left_of_monotone {f : ℝ → ℝ} (hf : Monotone f)
    (h : ArrangementLe (x, y) (x', y')) : ArrangementLe (f ∘ x, y) (f ∘ x', y') :=
  (h.prod_swap.map_right_of_monotone hf).prod_swap

/-- Postcomposing the first tuple with a function antitone on `I` reverses `ArrangementLe`. -/
theorem ArrangementLe.map_left_of_antitoneOn {f : ℝ → ℝ} {I : Set ℝ} (hf : AntitoneOn f I)
    (hx : ∀ i, x i ∈ I) (h : ArrangementLe (x, y) (x', y')) :
    ArrangementLe (f ∘ x', y') (f ∘ x, y) := (h.prod_swap.map_right_of_antitoneOn hf hx).prod_swap

/-- Postcomposing the first tuple with a globally antitone function reverses `ArrangementLe`. -/
theorem ArrangementLe.map_left_of_antitone {f : ℝ → ℝ} (hf : Antitone f)
    (h : ArrangementLe (x, y) (x', y')) : ArrangementLe (f ∘ x', y') (f ∘ x, y) :=
  (h.prod_swap.map_right_of_antitone hf).prod_swap

/-- Negating the second tuple reverses the arrangement order. -/
theorem arrangementLe_neg_right_iff :
    ArrangementLe (x, -y) (x', -y') ↔ ArrangementLe (x', y') (x, y) := by
  have hanti : Antitone (fun t : ℝ ↦ -t) := fun _ _ h ↦ neg_le_neg h
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_right_of_antitone hanti⟩
  convert h.map_right_of_antitone hanti using 2 <;> ext i <;> simp

/-- Coordinatewise inversion on positive tuples reverses the arrangement order. -/
theorem ArrangementLe.inv_right_of_pos (hy : ∀ i, 0 < y i)
    (h : ArrangementLe (x, y) (x', y')) : ArrangementLe (x', y'⁻¹) (x, y⁻¹) :=
  h.map_right_of_antitoneOn
    (fun _ ha _ _ hab ↦ (inv_le_inv₀ (lt_of_lt_of_le ha hab) ha).mpr hab)
    (fun i ↦ Set.mem_Ioi.mpr (hy i))

/-- Coordinatewise inversion on positive tuples gives an exact order-reversing equivalence. -/
theorem arrangementLe_inv_right_iff_of_pos (hy : ∀ i, 0 < y i) (hy' : ∀ i, 0 < y' i) :
    ArrangementLe (x, y⁻¹) (x', y'⁻¹) ↔ ArrangementLe (x', y') (x, y) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.inv_right_of_pos hy'⟩
  convert h.inv_right_of_pos (fun i ↦ inv_pos.mpr (hy i)) using 2 <;> ext i <;> simp

/-! ### 3. Fundamental extremal rearrangement bounds -/

private noncomputable def invCount (w : Fin n → ℝ) : ℕ :=
  #(univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w p.2 < w p.1)

private lemma exists_adj_inversion_of_not_monotone {w : Fin n → ℝ} (hnot : ¬ Monotone w) :
    ∃ (k : ℕ) (hk : k + 1 < n), w ⟨k + 1, hk⟩ < w ⟨k, by omega⟩ := by
  by_contra hall; push Not at hall; apply hnot; intro i j hij
  have hstep : ∀ d : ℕ, ∀ (a : Fin n) (ha : a.val + d < n), w a ≤ w ⟨a.val + d, ha⟩ := by
    intro d; induction d with
    | zero => intro a _; exact le_rfl
    | succ d ih => intro a ha; exact (ih a (by omega)).trans (hall (a.val + d) ha)
  have heq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin n) = j := by
    ext; simp [Nat.add_sub_of_le hij]
  simpa only [heq] using hstep (j.val - i.val) i (by omega)

private lemma invCount_swap_adj_lt {w : Fin n → ℝ} {k : ℕ} (hk : k + 1 < n)
    (hinv : w ⟨k + 1, hk⟩ < w ⟨k, by omega⟩) :
    invCount (w ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) < invCount w := by
  set a : Fin n := ⟨k, by omega⟩; set b : Fin n := ⟨k + 1, hk⟩
  set σ : Equiv.Perm (Fin n) := Equiv.swap a b
  set S₁ := univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ (w ∘ σ) p.2 < (w ∘ σ) p.1
  set S₂ := univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w p.2 < w p.1
  have hab : a < b := by simp [a, b, Fin.lt_def]
  have hmap_sub : S₁.map (Equiv.prodCongr σ σ).toEmbedding ⊂ S₂ := by
    rw [ssubset_iff_subset_ne]; refine ⟨?_, fun heq ↦ ?_⟩
    · intro q hq; rcases mem_map.mp hq with ⟨p, hp, rfl⟩
      simp only [S₁, mem_filter, mem_univ, true_and] at hp
      simp only [S₂, Equiv.toEmbedding_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
        mem_filter, mem_univ, true_and]
      refine ⟨?_, hp.2⟩
      have h12 : p.1.val < p.2.val := hp.1
      have hne_ab : p.1.val ≠ k ∨ p.2.val ≠ k + 1 := by
        by_contra h; push Not at h
        have hpa : p.1 = a := Fin.ext h.1
        have hpb : p.2 = b := Fin.ext h.2
        exact not_lt_of_gt hinv (by simpa [σ, hpa, hpb, Function.comp_apply] using hp.2)
      simp only [σ, Equiv.swap_apply_def]
      split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, a, b] at * <;> omega
    · have hab_mem : (a, b) ∈ S₂ := by simp [S₂, hab, hinv]
      rw [← heq, mem_map] at hab_mem; rcases hab_mem with ⟨p, hp, hpeq⟩
      have hpa : p.1 = b := by simpa [σ] using congrArg σ (congrArg Prod.fst hpeq)
      have hpb : p.2 = a := by simpa [σ] using congrArg σ (congrArg Prod.snd hpeq)
      simp only [S₁, mem_filter, mem_univ, true_and, hpa, hpb] at hp
      exact not_lt_of_gt hab hp.1
  calc invCount (w ∘ σ) = (S₁.map (Equiv.prodCongr σ σ).toEmbedding).card := (card_map _).symm
    _ < S₂.card := card_lt_card hmap_sub

private lemma arrangementLe_incSort_of_monotone (hu : Monotone u) (v : Fin n → ℝ) :
    ArrangementLe (u, v) (u, incSort v) := by
  suffices ∀ c : ℕ, ∀ w : Fin n → ℝ, invCount w = c → ArrangementLe (u, w) (u, incSort w) from
    this (invCount v) v rfl
  intro c; induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro w hcw
    by_cases hw : Monotone w
    · rw [incSort_eq_self_of_monotone hw]; exact .refl _
    · rcases exists_adj_inversion_of_not_monotone hw with ⟨k, hk, hinv⟩
      set a : Fin n := ⟨k, by omega⟩; set b : Fin n := ⟨k + 1, hk⟩
      have hstep : ArrangementLe (u, w) (u, w ∘ Equiv.swap a b) :=
        .of_swap (hu (Fin.le_def.mpr (by simp [a, b]))) hinv.le
      have hrest := ih _ (hcw ▸ invCount_swap_adj_lt hk hinv) (w ∘ Equiv.swap a b) rfl
      rw [incSort_comp_perm] at hrest; exact hstep.trans hrest

/-- Every pair `(x, y)` is bounded above in the arrangement order by `(incSort x, incSort y)`. -/
theorem arrangementLe_incSort_incSort_right (x y : Fin n → ℝ) :
    ArrangementLe (x, y) (incSort x, incSort y) := by
  have h2 := arrangementLe_incSort_of_monotone (incSort_monotone x) (y ∘ Tuple.sort x)
  rw [incSort_comp_perm] at h2
  exact (ArrangementLe.of_arrangementEquiv (arrangementEquiv_incSort_pair x y)).trans h2

/-- Every pair `(x, y)` is bounded above in the arrangement order by `(decSort x, decSort y)`. -/
theorem arrangementLe_decSort_decSort_right (x y : Fin n → ℝ) :
    ArrangementLe (x, y) (decSort x, decSort y) :=
  (arrangementLe_incSort_incSort_right x y).trans (.of_arrangementEquiv (arrangementEquiv_def.mpr
    ⟨Fin.revPerm, by dsimp only; rw [incSort_eq_decSort_rev]; rfl,
      by dsimp only; rw [incSort_eq_decSort_rev]; rfl⟩))

/-- Every pair `(x, y)` is bounded below in the arrangement order by `(incSort x, decSort y)`. -/
theorem arrangementLe_incSort_decSort_left (x y : Fin n → ℝ) :
    ArrangementLe (incSort x, decSort y) (x, y) := by
  have h := arrangementLe_incSort_incSort_right x (-y)
  rw [incSort_neg] at h; exact arrangementLe_neg_right_iff.mp h

/-- Every pair `(x, y)` is bounded below in the arrangement order by `(decSort x, incSort y)`. -/
theorem arrangementLe_decSort_incSort_left (x y : Fin n → ℝ) :
    ArrangementLe (decSort x, incSort y) (x, y) :=
  (ArrangementLe.of_arrangementEquiv (arrangementEquiv_def.mpr ⟨Fin.revPerm,
    by dsimp only; rw [decSort_def]; rfl,
    by dsimp only; rw [incSort_eq_decSort_rev]; rfl⟩)).trans
    (arrangementLe_incSort_decSort_left x y)

/-! ### 4. Inner-product monotonicity, antisymmetry, and `Fin 2` characterization -/

private lemma sum_mul_comp_swap_sub (x y : Fin n → ℝ) (i j : Fin n) :
    ∑ k, x k * (y ∘ Equiv.swap i j) k - ∑ k, x k * y k = (x j - x i) * (y i - y j) := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (subset_univ ({i, j} : Finset (Fin n)))
      (fun k _ hk ↦ by
        simp only [mem_insert, mem_singleton, not_or] at hk
        simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]),
      Finset.sum_pair hij]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring

private lemma arrangementLe_sum_mul_aux (h : ArrangementLe p₁ p₂) :
    ∑ i, p₁.1 i * p₁.2 i ≤ ∑ i, p₂.1 i * p₂.2 i ∧
      (∑ i, p₁.1 i * p₁.2 i = ∑ i, p₂.1 i * p₂.2 i → ArrangementEquiv p₁ p₂) := by
  replace h := arrangementLe_def.mp h
  induction h with
  | refl => exact ⟨le_rfl, fun _ ↦ .refl _⟩
  | @tail b c _ hstep ih =>
    rcases ih with ⟨hle, heqv⟩
    rcases hstep with heq | hst
    · rw [heq.sum_mul_eq] at hle heqv; exact ⟨hle, fun hsum ↦ (heqv hsum).trans heq⟩
    · rcases isArrangementStep_def.mp hst with ⟨h1, i, j, hxi, hyj, h2⟩
      have hdiff : ∑ k, c.1 k * c.2 k - ∑ k, b.1 k * b.2 k =
          (b.1 j - b.1 i) * (b.2 i - b.2 j) := by rw [h1, h2]; exact sum_mul_comp_swap_sub ..
      have hnonneg : 0 ≤ (b.1 j - b.1 i) * (b.2 i - b.2 j) :=
        mul_nonneg (sub_nonneg.mpr hxi) (sub_nonneg.mpr hyj)
      refine ⟨by linarith, fun hsum ↦ (heqv (by linarith)).trans ?_⟩
      rcases mul_eq_zero.mp (show (b.1 j - b.1 i) * (b.2 i - b.2 j) = 0 by linarith) with
        hxeq | hyeq
      · exact arrangementEquiv_def.mpr ⟨Equiv.swap i j,
          by rw [h1, comp_swap_eq_self (sub_eq_zero.mp hxeq).symm], by rw [h2]; ext k; simp⟩
      · exact arrangementEquiv_def.mpr ⟨1, h1.symm,
          by rw [h2, comp_swap_eq_self (sub_eq_zero.mp hyeq)]; rfl⟩

/-- **Rearrangement inner-product monotonicity**: moving upward in the arrangement order never
decreases the Euclidean inner product `∑ i, x i * y i`. -/
theorem ArrangementLe.sum_mul_le (h : ArrangementLe p₁ p₂) :
    ∑ i, p₁.1 i * p₁.2 i ≤ ∑ i, p₂.1 i * p₂.2 i := (arrangementLe_sum_mul_aux h).1

/-- Equality in the arrangement inner-product inequality holds only for arrangement-equivalent
pairs. -/
theorem ArrangementLe.arrangementEquiv_of_sum_mul_eq (h : ArrangementLe p₁ p₂)
    (heq : ∑ i, p₁.1 i * p₁.2 i = ∑ i, p₂.1 i * p₂.2 i) : ArrangementEquiv p₁ p₂ :=
  (arrangementLe_sum_mul_aux h).2 heq

/-- **Antisymmetry modulo arrangement equivalence**: `ArrangementLe` induces a partial order on
equivalence classes of `ArrangementEquiv`. -/
theorem ArrangementLe.antisymm (h₁₂ : ArrangementLe p₁ p₂) (h₂₁ : ArrangementLe p₂ p₁) :
    ArrangementEquiv p₁ p₂ :=
  h₁₂.arrangementEquiv_of_sum_mul_eq (le_antisymm h₁₂.sum_mul_le h₂₁.sum_mul_le)

/-- Lower Hardy–Littlewood–Pólya rearrangement inequality. -/
theorem sum_mul_incSort_decSort_le (x y : Fin n → ℝ) :
    ∑ i, incSort x i * decSort y i ≤ ∑ i, x i * y i :=
  (arrangementLe_incSort_decSort_left x y).sum_mul_le

/-- Upper Hardy–Littlewood–Pólya rearrangement inequality. -/
theorem sum_mul_le_incSort_incSort (x y : Fin n → ℝ) :
    ∑ i, x i * y i ≤ ∑ i, incSort x i * incSort y i :=
  (arrangementLe_incSort_incSort_right x y).sum_mul_le

private lemma perm_fin2_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have hcase : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
  rcases hcase (σ 0) with h0 | h0 <;> rcases hcase (σ 1) with h1 | h1
  · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; ext i; fin_cases i <;> simp [h0, h1]
  · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)

/-- Exact characterization of the arrangement order on `Fin 2`. -/
theorem arrangementLe_fin2_iff {x y x' y' : Fin 2 → ℝ} :
    ArrangementLe (x, y) (x', y') ↔
      incSort x = incSort x' ∧ incSort y = incSort y' ∧
        x 0 * y 0 + x 1 * y 1 ≤ x' 0 * y' 0 + x' 1 * y' 1 := by
  refine ⟨fun h ↦ ⟨h.incSort_fst_eq, h.incSort_snd_eq, by simpa [Fin.sum_univ_two] using
    h.sum_mul_le⟩, ?_⟩
  rintro ⟨hx, hy, hdot⟩
  rcases incSort_eq_iff_exists_perm.mp hx.symm with ⟨σ, hσ⟩
  rcases incSort_eq_iff_exists_perm.mp hy.symm with ⟨τ, hτ⟩
  by_cases hst : σ = τ
  · subst hst; exact .of_arrangementEquiv (arrangementEquiv_def.mpr
      ⟨σ⁻¹, by rw [hσ]; ext k; simp, by rw [hτ]; ext k; simp⟩)
  · have hmul : τ * σ⁻¹ = Equiv.swap 0 1 := by
      rcases perm_fin2_eq_one_or_swap σ with rfl | rfl <;>
        rcases perm_fin2_eq_one_or_swap τ with rfl | rfl <;> simp_all
    have heqv : ArrangementEquiv (x, y ∘ Equiv.swap 0 1) (x', y') :=
      arrangementEquiv_def.mpr ⟨σ⁻¹, by rw [hσ]; ext k; simp, by rw [hτ, ← hmul]; ext k; simp⟩
    have hprod : 0 ≤ (x 1 - x 0) * (y 0 - y 1) := by
      have heq := heqv.sum_mul_eq
      simp only [Fin.sum_univ_two, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right] at heq; linarith
    refine ArrangementLe.trans ?_ (.of_arrangementEquiv heqv)
    rcases lt_trichotomy (x 0) (x 1) with hxlt | hxeq | hxgt
    · exact .of_swap hxlt.le (by nlinarith)
    · rcases le_total (y 1) (y 0) with hy10 | hy01
      · exact .of_swap (le_of_eq hxeq) hy10
      · simpa only [Equiv.swap_comm] using ArrangementLe.of_swap (le_of_eq hxeq.symm) hy01
    · simpa only [Equiv.swap_comm] using ArrangementLe.of_swap hxgt.le (by nlinarith)

end ArrangementOrder

/-! ### 5. Arrangement-increasing (`AI`) functions and `TP_2` kernels -/

section ArrangementIncreasing

variable {n : ℕ} {β γ : Type*} [Preorder β] {g : (Fin n → ℝ) → (Fin n → ℝ) → β}
  {A B : Set (Fin n → ℝ)}

/-- A function `g : (Fin n → ℝ) → (Fin n → ℝ) → β` is **arrangement-increasing (`AI`) on
`A × B`** if it is monotone with respect to `ArrangementLe` on `A × B`. -/
def IsArrangementIncreasingOn (g : (Fin n → ℝ) → (Fin n → ℝ) → β) (A B : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃x y x' y'⦄, x ∈ A → y ∈ B → x' ∈ A → y' ∈ B → ArrangementLe (x, y) (x', y') → g x y ≤ g x' y'

theorem isArrangementIncreasingOn_def :
    IsArrangementIncreasingOn g A B ↔
      ∀ ⦃x y x' y'⦄, x ∈ A → y ∈ B → x' ∈ A → y' ∈ B →
        ArrangementLe (x, y) (x', y') → g x y ≤ g x' y' := by rw [IsArrangementIncreasingOn]

@[simp, grind =]
theorem isArrangementIncreasingOn_iff :
    IsArrangementIncreasingOn g A B ↔
      ∀ ⦃x y x' y'⦄, x ∈ A → y ∈ B → x' ∈ A → y' ∈ B →
        ArrangementLe (x, y) (x', y') → g x y ≤ g x' y' := isArrangementIncreasingOn_def

/-- A function `g : (Fin n → ℝ) → (Fin n → ℝ) → β` is globally **arrangement-increasing (`AI`)**
if `ArrangementLe (x, y) (x', y')` implies `g x y ≤ g x' y'`. -/
def IsArrangementIncreasing (g : (Fin n → ℝ) → (Fin n → ℝ) → β) : Prop :=
  ∀ ⦃x y x' y'⦄, ArrangementLe (x, y) (x', y') → g x y ≤ g x' y'

theorem isArrangementIncreasing_def :
    IsArrangementIncreasing g ↔
      ∀ ⦃x y x' y'⦄, ArrangementLe (x, y) (x', y') → g x y ≤ g x' y' := by
  rw [IsArrangementIncreasing]

@[simp, grind =]
theorem isArrangementIncreasing_iff :
    IsArrangementIncreasing g ↔
      ∀ ⦃x y x' y'⦄, ArrangementLe (x, y) (x', y') → g x y ≤ g x' y' :=
  isArrangementIncreasing_def

theorem isArrangementIncreasingOn_univ_iff :
    IsArrangementIncreasingOn g Set.univ Set.univ ↔ IsArrangementIncreasing g := by
  simp [isArrangementIncreasingOn_iff, isArrangementIncreasing_iff]

theorem IsArrangementIncreasing.on (hg : IsArrangementIncreasing g) (A B : Set (Fin n → ℝ)) :
    IsArrangementIncreasingOn g A B :=
  isArrangementIncreasingOn_def.mpr fun _ _ _ _ _ _ _ _ h ↦ isArrangementIncreasing_def.mp hg h

theorem IsArrangementIncreasingOn.mono {A' B' : Set (Fin n → ℝ)} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (hg : IsArrangementIncreasingOn g A B) : IsArrangementIncreasingOn g A' B' :=
  isArrangementIncreasingOn_def.mpr fun _ _ _ _ hx hy hx' hy' h ↦
    isArrangementIncreasingOn_def.mp hg (hA hx) (hB hy) (hA hx') (hB hy') h

theorem IsArrangementIncreasingOn.comp_monotone [Preorder γ]
    (hg : IsArrangementIncreasingOn g A B) {f : β → γ} (hf : Monotone f) :
    IsArrangementIncreasingOn (fun x y ↦ f (g x y)) A B :=
  isArrangementIncreasingOn_def.mpr fun _ _ _ _ hx hy hx' hy' h ↦
    hf (isArrangementIncreasingOn_def.mp hg hx hy hx' hy' h)

theorem IsArrangementIncreasing.comp_monotone [Preorder γ]
    (hg : IsArrangementIncreasing g) {f : β → γ} (hf : Monotone f) :
    IsArrangementIncreasing (fun x y ↦ f (g x y)) :=
  isArrangementIncreasing_def.mpr fun _ _ _ _ h ↦ hf (isArrangementIncreasing_def.mp hg h)

theorem isArrangementIncreasingOn_swap_args_iff :
    IsArrangementIncreasingOn (fun y x ↦ g x y) B A ↔ IsArrangementIncreasingOn g A B := by
  simp only [isArrangementIncreasingOn_iff]
  exact ⟨fun h _ _ _ _ hx hy hx' hy' hle ↦ h hy hx hy' hx' hle.prod_swap,
    fun h _ _ _ _ hy hx hy' hx' hle ↦ h hx hy hx' hy' hle.prod_swap⟩

theorem isArrangementIncreasing_swap_args_iff :
    IsArrangementIncreasing (fun y x ↦ g x y) ↔ IsArrangementIncreasing g := by
  rw [← isArrangementIncreasingOn_univ_iff, ← isArrangementIncreasingOn_univ_iff,
    isArrangementIncreasingOn_swap_args_iff]

/-- **Pairwise-swap and joint-permutation characterization** of `AI` functions on
permutation-invariant domains `A, B`. -/
theorem isArrangementIncreasingOn_iff_perm_and_swap
    (hA : ∀ ⦃x⦄, x ∈ A → ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ A)
    (hB : ∀ ⦃y⦄, y ∈ B → ∀ σ : Equiv.Perm (Fin n), y ∘ σ ∈ B) :
    IsArrangementIncreasingOn g A B ↔
      (∀ ⦃x y⦄, x ∈ A → y ∈ B → ∀ σ : Equiv.Perm (Fin n), g (x ∘ σ) (y ∘ σ) ≤ g x y) ∧
      (∀ ⦃x y⦄, x ∈ A → y ∈ B → ∀ i j : Fin n, x i ≤ x j → y j ≤ y i →
        g x y ≤ g x (y ∘ Equiv.swap i j)) := by
  refine ⟨fun hg ↦ ⟨fun x y hx hy σ ↦ isArrangementIncreasingOn_def.mp hg (hA hx σ) (hB hy σ)
      hx hy (.of_arrangementEquiv (arrangementEquiv_comp_perm_left x y σ)),
    fun x y hx hy i j hxi hyj ↦ isArrangementIncreasingOn_def.mp hg hx hy hx
      (hB hy (Equiv.swap i j)) (.of_swap hxi hyj)⟩, ?_⟩
  rintro ⟨hperm, hswap⟩
  have hgen : ∀ q₁ q₂ : (Fin n → ℝ) × (Fin n → ℝ), ArrangementLe q₁ q₂ →
      q₁.1 ∈ A → q₁.2 ∈ B → g q₁.1 q₁.2 ≤ g q₂.1 q₂.2 ∧ q₂.1 ∈ A ∧ q₂.2 ∈ B := by
    intro q₁ q₂ hq hq1 hq2; replace hq := arrangementLe_def.mp hq
    induction hq with
    | refl => exact ⟨le_rfl, hq1, hq2⟩
    | @tail b c _ hstep ih =>
      rcases ih with ⟨hgb, hb1, hb2⟩
      rcases hstep with heq | hst
      · rcases arrangementEquiv_def.mp heq with ⟨σ, h1, h2⟩
        have hc1 : c.1 ∈ A := by
          have : c.1 = b.1 ∘ ⇑(σ⁻¹) := by rw [h1]; ext k; simp
          rw [this]; exact hA hb1 σ⁻¹
        have hc2 : c.2 ∈ B := by
          have : c.2 = b.2 ∘ ⇑(σ⁻¹) := by rw [h2]; ext k; simp
          rw [this]; exact hB hb2 σ⁻¹
        exact ⟨hgb.trans (by rw [h1, h2]; exact hperm hc1 hc2 σ), hc1, hc2⟩
      · rcases isArrangementStep_def.mp hst with ⟨h1, i, j, hxi, hyj, h2⟩
        exact ⟨hgb.trans (by rw [h1, h2]; exact hswap hb1 hb2 i j hxi hyj),
          h1.symm ▸ hb1, h2.symm ▸ hB hb2 (Equiv.swap i j)⟩
  exact isArrangementIncreasingOn_def.mpr fun x y x' y' hx hy _ _ h ↦
    (hgen (x, y) (x', y') h hx hy).1

/-- Global pairwise-swap and joint-permutation characterization of `AI` functions. -/
theorem isArrangementIncreasing_iff_perm_and_swap :
    IsArrangementIncreasing g ↔
      (∀ (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), g (x ∘ σ) (y ∘ σ) ≤ g x y) ∧
      (∀ (x y : Fin n → ℝ) (i j : Fin n), x i ≤ x j → y j ≤ y i →
        g x y ≤ g x (y ∘ Equiv.swap i j)) := by
  rw [← isArrangementIncreasingOn_univ_iff,
    isArrangementIncreasingOn_iff_perm_and_swap (fun _ _ _ ↦ Set.mem_univ _)
      (fun _ _ _ ↦ Set.mem_univ _)]; simp

end ArrangementIncreasing

section ArrangementIncreasingPartialOrder

variable {n : ℕ} {β : Type*} [PartialOrder β] {g : (Fin n → ℝ) → (Fin n → ℝ) → β}
  {A B : Set (Fin n → ℝ)}

/-- An `AI` function into a partial order is invariant under `ArrangementEquiv`. -/
theorem IsArrangementIncreasingOn.eq_of_arrangementEquiv (hg : IsArrangementIncreasingOn g A B)
    {x y x' y' : Fin n → ℝ} (hx : x ∈ A) (hy : y ∈ B) (hx' : x' ∈ A) (hy' : y' ∈ B)
    (heq : ArrangementEquiv (x, y) (x', y')) : g x y = g x' y' :=
  le_antisymm
    (isArrangementIncreasingOn_def.mp hg hx hy hx' hy' (.of_arrangementEquiv heq))
    (isArrangementIncreasingOn_def.mp hg hx' hy' hx hy (.of_arrangementEquiv heq.symm))

/-- A globally `AI` function into a partial order is invariant under `ArrangementEquiv`. -/
theorem IsArrangementIncreasing.eq_of_arrangementEquiv (hg : IsArrangementIncreasing g)
    {x y x' y' : Fin n → ℝ} (heq : ArrangementEquiv (x, y) (x', y')) : g x y = g x' y' :=
  (hg.on Set.univ Set.univ).eq_of_arrangementEquiv (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) (Set.mem_univ _) heq

end ArrangementIncreasingPartialOrder

section TP2

variable {n : ℕ} {K : ℝ → ℝ → ℝ} {I J : Set ℝ}

/-- The Euclidean inner product `(x, y) ↦ ∑ i, x i * y i` is arrangement-increasing. -/
theorem isArrangementIncreasing_sum_mul :
    IsArrangementIncreasing (fun x y : Fin n → ℝ ↦ ∑ i, x i * y i) :=
  isArrangementIncreasing_def.mpr fun _ _ _ _ h ↦ h.sum_mul_le

/-- Threshold indicators of real-valued `AI` functions are `AI`. -/
theorem IsArrangementIncreasingOn.indicator_ge {g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {A B : Set (Fin n → ℝ)} (hg : IsArrangementIncreasingOn g A B) (c : ℝ) :
    IsArrangementIncreasingOn (fun x y ↦ if c ≤ g x y then (1 : ℝ) else 0) A B :=
  hg.comp_monotone (f := fun t : ℝ ↦ if c ≤ t then (1 : ℝ) else 0) fun _ _ hab ↦ by
    dsimp only; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans hab) h2
    · norm_num
    · exact le_rfl

/-- For any threshold `c : ℝ`, the sum-threshold indicator `1_{∑ i, x i * y i ≥ c}` is
arrangement-increasing. -/
theorem isArrangementIncreasing_indicator_sum_mul_ge (c : ℝ) :
    IsArrangementIncreasing (fun x y : Fin n → ℝ ↦ if c ≤ ∑ i, x i * y i then (1 : ℝ) else 0) :=
  isArrangementIncreasingOn_univ_iff.mp
    ((isArrangementIncreasing_sum_mul (n := n)).on Set.univ Set.univ |>.indicator_ge c)

/-- **Total positivity of order two (`TP_2`)** of a kernel `K : ℝ → ℝ → ℝ` on `I × J`: `K` is
nonnegative on `I × J` and every `2 × 2` determinant over ordered pairs in `I × J` is
nonnegative. -/
def IsTP2On (K : ℝ → ℝ → ℝ) (I J : Set ℝ) : Prop :=
  (∀ x ∈ I, ∀ y ∈ J, 0 ≤ K x y) ∧
    ∀ ⦃x₁ x₂⦄, x₁ ∈ I → x₂ ∈ I → x₁ ≤ x₂ →
      ∀ ⦃y₁ y₂⦄, y₁ ∈ J → y₂ ∈ J → y₁ ≤ y₂ → K x₁ y₂ * K x₂ y₁ ≤ K x₁ y₁ * K x₂ y₂

theorem isTP2On_def :
    IsTP2On K I J ↔
      (∀ x ∈ I, ∀ y ∈ J, 0 ≤ K x y) ∧
        ∀ ⦃x₁ x₂⦄, x₁ ∈ I → x₂ ∈ I → x₁ ≤ x₂ →
          ∀ ⦃y₁ y₂⦄, y₁ ∈ J → y₂ ∈ J → y₁ ≤ y₂ → K x₁ y₂ * K x₂ y₁ ≤ K x₁ y₁ * K x₂ y₂ := by
  rw [IsTP2On]

@[simp, grind =]
theorem isTP2On_iff :
    IsTP2On K I J ↔
      (∀ x ∈ I, ∀ y ∈ J, 0 ≤ K x y) ∧
        ∀ ⦃x₁ x₂⦄, x₁ ∈ I → x₂ ∈ I → x₁ ≤ x₂ →
          ∀ ⦃y₁ y₂⦄, y₁ ∈ J → y₂ ∈ J → y₁ ≤ y₂ → K x₁ y₂ * K x₂ y₁ ≤ K x₁ y₁ * K x₂ y₂ :=
  isTP2On_def

theorem IsTP2On.nonneg (hK : IsTP2On K I J) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) : 0 ≤ K x y :=
  (isTP2On_def.mp hK).1 x hx y hy

theorem IsTP2On.mul_le_mul (hK : IsTP2On K I J) {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I)
    (hx : x₁ ≤ x₂) (hy₁ : y₁ ∈ J) (hy₂ : y₂ ∈ J) (hy : y₁ ≤ y₂) :
    K x₁ y₂ * K x₂ y₁ ≤ K x₁ y₁ * K x₂ y₂ :=
  (isTP2On_def.mp hK).2 hx₁ hx₂ hx hy₁ hy₂ hy

theorem IsTP2On.mono {I' J' : Set ℝ} (hI : I' ⊆ I) (hJ : J' ⊆ J) (hK : IsTP2On K I J) :
    IsTP2On K I' J' :=
  isTP2On_def.mpr ⟨fun _ hx _ hy ↦ hK.nonneg (hI hx) (hJ hy),
    fun _ _ hx₁ hx₂ hx _ _ hy₁ hy₂ hy ↦
      hK.mul_le_mul (hI hx₁) (hI hx₂) hx (hJ hy₁) (hJ hy₂) hy⟩

theorem IsTP2On.transpose (hK : IsTP2On K I J) : IsTP2On (fun y x ↦ K x y) J I :=
  isTP2On_def.mpr ⟨fun _ hy _ hx ↦ hK.nonneg hx hy,
    fun _ _ hy₁ hy₂ hy _ _ hx₁ hx₂ hx ↦ by
      simpa only [mul_comm] using hK.mul_le_mul hx₁ hx₂ hx hy₁ hy₂ hy⟩

/-- **Hollander–Proschan–Sethuraman product-kernel theorem**: if `K` is `TP_2` on `I × J`, then
`(x, y) ↦ ∏ i, K (x i) (y i)` is arrangement-increasing on `Iⁿ × Jⁿ`. -/
theorem IsTP2On.prod_isArrangementIncreasingOn (hK : IsTP2On K I J) :
    IsArrangementIncreasingOn (fun x y : Fin n → ℝ ↦ ∏ i, K (x i) (y i))
      {x | ∀ i, x i ∈ I} {y | ∀ i, y i ∈ J} := by
  refine (isArrangementIncreasingOn_iff_perm_and_swap
    (A := {x : Fin n → ℝ | ∀ i, x i ∈ I}) (B := {y : Fin n → ℝ | ∀ i, y i ∈ J})
    (fun _ hx σ i ↦ hx (σ i)) (fun _ hy σ i ↦ hy (σ i))).mpr
    ⟨fun x y _ _ σ ↦ (Equiv.prod_comp σ (fun i ↦ K (x i) (y i))).le, ?_⟩
  intro x y hx hy i j hxi hyj
  by_cases hij : i = j
  · subst hij; simp
  · set S : Finset (Fin n) := {i, j}
    have hsplit : ∀ v : Fin n → ℝ,
        ∏ k, K (x k) (v k) = (∏ k ∈ S, K (x k) (v k)) * (∏ k ∈ univ \ S, K (x k) (v k)) :=
      fun v ↦ by
        rw [← Finset.prod_union disjoint_sdiff, Finset.union_sdiff_of_subset (subset_univ S)]
    have hrest : ∏ k ∈ univ \ S, K (x k) ((y ∘ Equiv.swap i j) k) =
        ∏ k ∈ univ \ S, K (x k) (y k) :=
      Finset.prod_congr rfl fun k hk ↦ by
        have hk' : k ≠ i ∧ k ≠ j := by
          simpa [S, mem_sdiff, mem_insert, mem_singleton, not_or] using hk
        simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk'.1 hk'.2]
    rw [hsplit y, hsplit (y ∘ Equiv.swap i j), hrest]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun k _ ↦ hK.nonneg (hx k) (hy k))
    simp only [S, Finset.prod_pair hij, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    exact hK.mul_le_mul (hx i) (hx j) hxi (hy j) (hy i) hyj

end TP2

/-! ### 6. Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive `TP_2` witness: `(x, y) ↦ exp (x * y)` is totally positive of order two on `ℝ × ℝ`. -/
theorem isTP2On_exp_mul : IsTP2On (fun x y : ℝ ↦ Real.exp (x * y)) Set.univ Set.univ := by
  refine isTP2On_def.mpr ⟨fun _ _ _ _ ↦ (Real.exp_pos _).le, fun x₁ x₂ _ _ hx y₁ y₂ _ _ hy ↦ ?_⟩
  rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)

/-- Negative `TP_2` witness: `(x, y) ↦ exp (-(x * y))` fails `TP_2` on `ℝ × ℝ`. -/
theorem not_isTP2On_exp_neg_mul :
    ¬ IsTP2On (fun x y : ℝ ↦ Real.exp (-(x * y))) Set.univ Set.univ := by
  intro h
  have hdet := h.mul_le_mul (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (by norm_num)
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (by norm_num)
  norm_num at hdet

/-- Concrete `Fin 2` witness demonstrating strictness of `ArrangementLe`:
`(x_↑, y_↓) ≤^a (x_↑, y_↑)` while `¬ ((x_↑, y_↑) ≤^a (x_↑, y_↓))`. -/
theorem exists_arrangementLe_strict_fin2 :
    ∃ x y : Fin 2 → ℝ,
      ArrangementLe (incSort x, decSort y) (incSort x, incSort y) ∧
      ¬ ArrangementLe (incSort x, incSort y) (incSort x, decSort y) := by
  refine ⟨![(0 : ℝ), 1], ![1, 0],
    (arrangementLe_incSort_decSort_left _ _).trans (arrangementLe_incSort_incSort_right _ _), ?_⟩
  intro h
  have hx : incSort ![(0 : ℝ), 1] = ![(0 : ℝ), 1] :=
    incSort_eq_self_of_monotone fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  have hy_dec : decSort ![(1 : ℝ), 0] = ![(1 : ℝ), 0] :=
    decSort_eq_self_of_antitone fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  have hy_inc : incSort ![(1 : ℝ), 0] = ![(0 : ℝ), 1] := by
    rw [incSort_eq_decSort_rev, hy_dec]; ext i; fin_cases i <;> rfl
  rw [hx, hy_inc, hy_dec] at h
  have hdot := h.sum_mul_le; simp [Fin.sum_univ_two] at hdot; linarith

/-- Concrete `Fin 3` incomparability witness: two pairs sharing the same marginal rearrangements
and equal inner products can be incomparable in `ArrangementLe`. -/
theorem exists_incomparable_arrangementLe_fin3 :
    ∃ x y y' : Fin 3 → ℝ,
      incSort y = incSort y' ∧
      ∑ i, x i * y i = ∑ i, x i * y' i ∧
      ¬ ArrangementLe (x, y) (x, y') ∧
      ¬ ArrangementLe (x, y') (x, y) := by
  set x : Fin 3 → ℝ := ![0, 1, 2]; set y : Fin 3 → ℝ := ![1, 2, 0]; set y' : Fin 3 → ℝ := ![2, 0, 1]
  have hperm : ∃ σ : Equiv.Perm (Fin 3), y = y' ∘ σ :=
    ⟨Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2, by
      ext i; fin_cases i <;> simp [y, y', Equiv.swap_apply_def]⟩
  have hdot : ∑ i, x i * y i = ∑ i, x i * y' i := by simp [x, y, y', Fin.sum_univ_three]
  have hnot_eqv : ¬ ArrangementEquiv (x, y) (x, y') := by
    intro heq; rcases arrangementEquiv_def.mp heq with ⟨σ, h1, h2⟩
    have h0 : x 0 = x (σ 0) := congrFun h1 0
    have h3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a ↦ by fin_cases a <;> simp
    have hσ0 : σ 0 = 0 := by
      rcases h3 (σ 0) with h | h | h
      · exact h
      · simp [x, h] at h0
      · simp [x, h] at h0
    have h0y : y 0 = y' (σ 0) := congrFun h2 0
    rw [hσ0] at h0y; simp [y, y'] at h0y
  exact ⟨x, y, y', incSort_eq_iff_exists_perm.mpr hperm, hdot,
    fun hle ↦ hnot_eqv (hle.arrangementEquiv_of_sum_mul_eq hdot),
    fun hle ↦ hnot_eqv (hle.arrangementEquiv_of_sum_mul_eq hdot.symm).symm⟩

/-- Negative `AI` witness on `Fin 2`: the negated inner product is not arrangement-increasing. -/
theorem not_isArrangementIncreasing_neg_sum_mul :
    ¬ IsArrangementIncreasing (fun x y : Fin 2 → ℝ ↦ -(∑ i, x i * y i)) := by
  intro h; rcases exists_arrangementLe_strict_fin2 with ⟨x, y, hle, hnot⟩
  have hle' := isArrangementIncreasing_def.mp h hle
  have heq : ∑ i, incSort x i * decSort y i = ∑ i, incSort x i * incSort y i :=
    le_antisymm hle.sum_mul_le (by linarith)
  exact hnot (.of_arrangementEquiv (hle.arrangementEquiv_of_sum_mul_eq heq).symm)

end Witnesses

end TauCeti
