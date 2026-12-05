module

public import Mathlib.Analysis.MellinTransform

import PaperLib.Analysis.MellinTransform.Asymptotics
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Truncated Mellin Integrals and Constant Terms at Zero

Mellin constant terms at `ρ = 0` (from `{ρ : ℂ | 0 < ρ.re}`) and upper-tail truncated Mellin
integrals `truncMellin f ρ = ∫ t in Ioi 1, f t * t ^ (-ρ)`.

## Main declarations

- `HasMellinConstantTerm` and `mellinConstantTerm`: uniqueness, right half-plane congruence,
  linearity, evaluation at continuity points, and vanishing on pure poles `c / ρ ^ (n + 1)`.
- `truncMellin`: identification with `mellin ((Ioi 1).indicator f) (1 - ρ)`, analyticity on
  `{1 - β < ρ.re}` under power decay `‖f t‖ ≤ C * t ^ (-β)`, and entirety under exponential decay.
- Elementary integrals on `(1, ∞)` (`t ^ (-ρ - 1)`, `log t * t ^ (-ρ - 1)`, `t ^ (-ρ - 1 - α)`),
  integration-by-parts constant-term theorem `mellinConstantTerm (truncMellin F') = c₀ - F 1`
  under `F t = c₀ + c₁ * log t + r t` (`‖r t‖ ≤ C * t ^ (-ε)`), `c₀ = 0` and real-valued
  corollaries, and positive/negative sharpness witnesses.
-/

public section

open Filter Set Real Complex Asymptotics
open scoped Topology

namespace MeasureTheory

/-! ### Mellin constant term at `ρ = 0` -/

section ConstantTerm

private lemma tendsto_ofReal_nhdsGT_zero_re_pos :
    Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[{ρ : ℂ | 0 < ρ.re}] (0 : ℂ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ ht ↦ by simpa [Set.mem_ofPred_eq] using ht)

private lemma neBot_nhdsWithin_re_pos : (𝓝[{ρ : ℂ | 0 < ρ.re}] (0 : ℂ)).NeBot :=
  tendsto_ofReal_nhdsGT_zero_re_pos.neBot

private lemma nhdsWithin_re_pos_le_nhdsNE : 𝓝[{ρ : ℂ | 0 < ρ.re}] (0 : ℂ) ≤ 𝓝[≠] (0 : ℂ) :=
  nhdsWithin_mono (0 : ℂ) fun _ hρ h0 ↦ by rw [h0] at hρ; simp at hρ

private lemma principalPart_pad {m n : ℕ} (hmn : m ≤ n) (a : Fin m → ℂ) (ρ : ℂ) :
    (∑ k : Fin m, a k * ρ ^ (-(k.1 + 1 : ℤ))) =
      ∑ k : Fin n, (if h : k.1 < m then a ⟨k.1, h⟩ else 0) * ρ ^ (-(k.1 + 1 : ℤ)) := by
  let g : ℕ → ℂ := fun j ↦ (if h : j < m then a ⟨j, h⟩ else 0) * ρ ^ (-(j + 1 : ℤ))
  calc (∑ k : Fin m, a k * ρ ^ (-(k.1 + 1 : ℤ)))
      = ∑ k : Fin m, g k := Finset.sum_congr rfl fun k _ ↦ by simp [g, k.isLt]
    _ = ∑ j ∈ Finset.range m, g j := Fin.sum_univ_eq_sum_range g m
    _ = ∑ j ∈ Finset.range n, g j := Finset.sum_subset (Finset.range_mono hmn) fun j _ hj ↦ by
        rw [Finset.mem_range] at hj; simp [g, hj]
    _ = ∑ k : Fin n, g k := (Fin.sum_univ_eq_sum_range g n).symm

private lemma tendsto_pow_mul_principalPart (m : ℕ) (a : Fin (m + 1) → ℂ) :
    Tendsto (fun t : ℝ ↦
        (t : ℂ) ^ (m + 1) * ∑ k : Fin (m + 1), a k * (t : ℂ) ^ (-(k.1 + 1 : ℤ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (a (Fin.last m))) := by
  have hcont : Continuous (fun t : ℝ ↦
      (∑ k : Fin m, a k.castSucc * (t : ℂ) ^ (m - k.1)) + a (Fin.last m)) := by fun_prop
  have hterm := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [Finset.sum_eq_zero fun k _ ↦ by
    rw [Complex.ofReal_zero, zero_pow (Nat.sub_ne_zero_of_lt k.isLt), mul_zero], zero_add] at hterm
  refine hterm.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  dsimp only; have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  rw [Finset.mul_sum, Fin.sum_univ_castSucc]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
  · rw [Fin.val_castSucc, mul_left_comm, ← zpow_natCast (t : ℂ) (m + 1), ← zpow_add₀ ht0,
      show ((m + 1 : ℕ) : ℤ) + -(k.1 + 1 : ℤ) = ((m - k.1 : ℕ) : ℤ) by omega, zpow_natCast]
  · rw [Fin.val_last, mul_left_comm, ← zpow_natCast (t : ℂ) (m + 1), ← zpow_add₀ ht0,
      show ((m + 1 : ℕ) : ℤ) + -(m + 1 : ℤ) = 0 by omega, zpow_zero, mul_one]

private lemma principalPart_eq_zero_of_tendsto :
    ∀ (m : ℕ) (a : Fin m → ℂ) (c : ℂ),
      Tendsto (fun ρ : ℂ ↦ ∑ k : Fin m, a k * ρ ^ (-(k.1 + 1 : ℤ)))
        (𝓝[{ρ : ℂ | 0 < ρ.re}] 0) (𝓝 c) → (∀ k : Fin m, a k = 0) ∧ c = 0
  | 0, _, c, h => by
    have : (𝓝[{ρ : ℂ | 0 < ρ.re}] (0 : ℂ)).NeBot := neBot_nhdsWithin_re_pos
    exact ⟨fun k ↦ Fin.elim0 k, (by simpa using h : (0 : ℂ) = c).symm⟩
  | m + 1, a, c, h => by
    have hpow0 : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (m + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).pow (m + 1)
    have hlast : a (Fin.last m) = 0 := tendsto_nhds_unique (tendsto_pow_mul_principalPart m a)
      (by simpa using hpow0.mul (h.comp tendsto_ofReal_nhdsGT_zero_re_pos))
    obtain ⟨ha, hc⟩ := principalPart_eq_zero_of_tendsto m (fun k ↦ a k.castSucc) c
      (h.congr fun ρ ↦ by rw [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero]; rfl)
    exact ⟨Fin.lastCases hlast ha, hc⟩

/-- `HasMellinConstantTerm F c` holds if subtracting a finite Laurent principal part
`∑ k : Fin m, a k * ρ ^ (-(k.1 + 1 : ℤ))` from `F ρ` tends to `c` along
`𝓝[{ρ : ℂ | 0 < ρ.re}] 0`. -/
def HasMellinConstantTerm (F : ℂ → ℂ) (c : ℂ) : Prop :=
  ∃ (m : ℕ) (a : Fin m → ℂ),
    Tendsto (fun ρ : ℂ ↦ F ρ - ∑ k : Fin m, a k * ρ ^ (-(k.1 + 1 : ℤ)))
      (𝓝[{ρ : ℂ | 0 < ρ.re}] 0) (𝓝 c)

theorem hasMellinConstantTerm_iff (F : ℂ → ℂ) (c : ℂ) :
    HasMellinConstantTerm F c ↔
      ∃ (m : ℕ) (a : Fin m → ℂ),
        Tendsto (fun ρ : ℂ ↦ F ρ - ∑ k : Fin m, a k * ρ ^ (-(k.1 + 1 : ℤ)))
          (𝓝[{ρ : ℂ | 0 < ρ.re}] 0) (𝓝 c) := Iff.rfl

/-- The Mellin constant term `CT_{ρ = 0} F(ρ)` from `{ρ : ℂ | 0 < ρ.re}` (defaulting to `0`). -/
noncomputable def mellinConstantTerm (F : ℂ → ℂ) : ℂ :=
  @dite ℂ (∃ c : ℂ, HasMellinConstantTerm F c) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

theorem mellinConstantTerm_def (F : ℂ → ℂ) :
    mellinConstantTerm F = @dite ℂ (∃ c : ℂ, HasMellinConstantTerm F c) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

section ConstantTermProps

variable {F G : ℂ → ℂ} {c c₁ c₂ : ℂ}

/-- Uniqueness of the Mellin constant term at `ρ = 0`. -/
theorem HasMellinConstantTerm.unique
    (h₁ : HasMellinConstantTerm F c₁) (h₂ : HasMellinConstantTerm F c₂) : c₁ = c₂ := by
  obtain ⟨m₁, a₁, ha₁⟩ := h₁; obtain ⟨m₂, a₂, ha₂⟩ := h₂
  let M := max m₁ m₂
  let b : Fin M → ℂ := fun k ↦
    (if h : k.1 < m₂ then a₂ ⟨k.1, h⟩ else 0) - (if h : k.1 < m₁ then a₁ ⟨k.1, h⟩ else 0)
  have hsub : Tendsto (fun ρ : ℂ ↦ ∑ k : Fin M, b k * ρ ^ (-(k.1 + 1 : ℤ)))
      (𝓝[{ρ : ℂ | 0 < ρ.re}] 0) (𝓝 (c₁ - c₂)) := (ha₁.sub ha₂).congr fun ρ ↦ by
    rw [principalPart_pad (le_max_left m₁ m₂) a₁ ρ, principalPart_pad (le_max_right m₁ m₂) a₂ ρ]
    simp only [b, sub_mul, Finset.sum_sub_distrib]; ring
  exact sub_eq_zero.mp (principalPart_eq_zero_of_tendsto M b (c₁ - c₂) hsub).2

/-- A finite Laurent expansion on `𝓝[≠] 0` induces the same `HasMellinConstantTerm`. -/
theorem HasMellinConstantTerm.of_tendsto_nhdsNE {m : ℕ} {a : Fin m → ℂ}
    (h : Tendsto (fun ρ : ℂ ↦ F ρ - ∑ k : Fin m, a k * ρ ^ (-(k.1 + 1 : ℤ))) (𝓝[≠] 0) (𝓝 c)) :
    HasMellinConstantTerm F c := ⟨m, a, h.mono_left nhdsWithin_re_pos_le_nhdsNE⟩

/-- Congruence of `HasMellinConstantTerm` for functions agreeing on `{ρ : ℂ | 0 < ρ.re}`. -/
theorem HasMellinConstantTerm.congr_rightHalfPlane (hFG : ∀ ρ : ℂ, 0 < ρ.re → F ρ = G ρ) :
    HasMellinConstantTerm F c ↔ HasMellinConstantTerm G c :=
  ⟨fun ⟨m, a, ha⟩ ↦ ⟨m, a, ha.congr' (eventually_nhdsWithin_of_forall fun _ h ↦ by simp [hFG _ h])⟩,
   fun ⟨m, a, ha⟩ ↦ ⟨m, a, ha.congr' (eventually_nhdsWithin_of_forall fun _ h ↦ by simp [hFG _ h])⟩⟩

/-- A function tending to `c` along `𝓝[{ρ : ℂ | 0 < ρ.re}] 0` has Mellin constant term `c`. -/
theorem HasMellinConstantTerm.of_tendsto (h : Tendsto F (𝓝[{ρ : ℂ | 0 < ρ.re}] 0) (𝓝 c)) :
    HasMellinConstantTerm F c := ⟨0, Fin.elim0, by simpa using h⟩

/-- A function continuous at `0` has Mellin constant term `F 0`. -/
theorem HasMellinConstantTerm.of_continuousAt (h : ContinuousAt F 0) :
    HasMellinConstantTerm F (F 0) := HasMellinConstantTerm.of_tendsto h.continuousWithinAt

/-- Additivity of `HasMellinConstantTerm`. -/
theorem HasMellinConstantTerm.add
    (h₁ : HasMellinConstantTerm F c₁) (h₂ : HasMellinConstantTerm G c₂) :
    HasMellinConstantTerm (fun ρ ↦ F ρ + G ρ) (c₁ + c₂) := by
  obtain ⟨m₁, a₁, ha₁⟩ := h₁; obtain ⟨m₂, a₂, ha₂⟩ := h₂
  let M := max m₁ m₂
  let a : Fin M → ℂ := fun k ↦
    (if h : k.1 < m₁ then a₁ ⟨k.1, h⟩ else 0) + (if h : k.1 < m₂ then a₂ ⟨k.1, h⟩ else 0)
  refine ⟨M, a, (ha₁.add ha₂).congr fun ρ ↦ ?_⟩
  rw [principalPart_pad (le_max_left m₁ m₂) a₁ ρ, principalPart_pad (le_max_right m₁ m₂) a₂ ρ]
  simp only [a, add_mul, Finset.sum_add_distrib]; ring

/-- Negation of `HasMellinConstantTerm`. -/
theorem HasMellinConstantTerm.neg (h : HasMellinConstantTerm F c) :
    HasMellinConstantTerm (fun ρ ↦ -F ρ) (-c) := by
  obtain ⟨m, a, ha⟩ := h
  exact ⟨m, fun k ↦ -a k, ha.neg.congr fun _ ↦ by simp only [neg_mul, Finset.sum_neg_distrib]; ring⟩

/-- Subtraction of `HasMellinConstantTerm`. -/
theorem HasMellinConstantTerm.sub
    (h₁ : HasMellinConstantTerm F c₁) (h₂ : HasMellinConstantTerm G c₂) :
    HasMellinConstantTerm (fun ρ ↦ F ρ - G ρ) (c₁ - c₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar-multiplication linearity of `HasMellinConstantTerm`. -/
theorem HasMellinConstantTerm.smul (α : ℂ) (h : HasMellinConstantTerm F c) :
    HasMellinConstantTerm (fun ρ ↦ α * F ρ) (α * c) := by
  obtain ⟨m, a, ha⟩ := h
  exact ⟨m, fun k ↦ α * a k, (ha.const_mul α).congr fun _ ↦ by
    simp only [mul_sub, Finset.mul_sum, mul_assoc]⟩

/-- If `HasMellinConstantTerm F c`, then `mellinConstantTerm F = c`. -/
theorem HasMellinConstantTerm.mellinConstantTerm_eq (h : HasMellinConstantTerm F c) :
    mellinConstantTerm F = c := by
  have hex : ∃ c' : ℂ, HasMellinConstantTerm F c' := ⟨c, h⟩
  rw [mellinConstantTerm_def, dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec.unique h

/-- If no Mellin constant term exists for `F`, then `mellinConstantTerm F = 0`. -/
theorem mellinConstantTerm_eq_zero_of_not_exists (h : ¬ ∃ c : ℂ, HasMellinConstantTerm F c) :
    mellinConstantTerm F = 0 := by
  rw [mellinConstantTerm_def, dite_eq_right_of_eq_false (eq_false h)]

theorem mellinConstantTerm_eq_iff (h : ∃ c₀ : ℂ, HasMellinConstantTerm F c₀) (c : ℂ) :
    mellinConstantTerm F = c ↔ HasMellinConstantTerm F c :=
  ⟨fun heq ↦ by
    rw [mellinConstantTerm_def, dite_eq_left_of_eq_true (eq_true h)] at heq
    exact heq ▸ h.choose_spec, HasMellinConstantTerm.mellinConstantTerm_eq⟩

/-- Functions agreeing on `{ρ : ℂ | 0 < ρ.re}` have equal Mellin constant terms. -/
theorem mellinConstantTerm_congr_rightHalfPlane (hFG : ∀ ρ : ℂ, 0 < ρ.re → F ρ = G ρ) :
    mellinConstantTerm F = mellinConstantTerm G := by
  by_cases hF : ∃ c : ℂ, HasMellinConstantTerm F c
  · obtain ⟨c, hc⟩ := hF
    rw [hc.mellinConstantTerm_eq,
      ((HasMellinConstantTerm.congr_rightHalfPlane hFG).mp hc).mellinConstantTerm_eq]
  · have hG : ¬ ∃ c : ℂ, HasMellinConstantTerm G c := fun ⟨c, hc⟩ ↦
      hF ⟨c, (HasMellinConstantTerm.congr_rightHalfPlane hFG).mpr hc⟩
    rw [mellinConstantTerm_eq_zero_of_not_exists hF, mellinConstantTerm_eq_zero_of_not_exists hG]

/-- For a function continuous at `0`, `mellinConstantTerm F = F 0`. -/
theorem mellinConstantTerm_of_continuousAt (h : ContinuousAt F 0) : mellinConstantTerm F = F 0 :=
  (HasMellinConstantTerm.of_continuousAt h).mellinConstantTerm_eq

/-- Additivity of `mellinConstantTerm`. -/
theorem mellinConstantTerm_add (h₁ : HasMellinConstantTerm F c₁) (h₂ : HasMellinConstantTerm G c₂) :
    mellinConstantTerm (fun ρ ↦ F ρ + G ρ) = mellinConstantTerm F + mellinConstantTerm G := by
  rw [(h₁.add h₂).mellinConstantTerm_eq, h₁.mellinConstantTerm_eq, h₂.mellinConstantTerm_eq]

/-- Subtraction of `mellinConstantTerm`. -/
theorem mellinConstantTerm_sub (h₁ : HasMellinConstantTerm F c₁) (h₂ : HasMellinConstantTerm G c₂) :
    mellinConstantTerm (fun ρ ↦ F ρ - G ρ) = mellinConstantTerm F - mellinConstantTerm G := by
  rw [(h₁.sub h₂).mellinConstantTerm_eq, h₁.mellinConstantTerm_eq, h₂.mellinConstantTerm_eq]

/-- Negation of `mellinConstantTerm`. -/
theorem mellinConstantTerm_neg (h : HasMellinConstantTerm F c) :
    mellinConstantTerm (fun ρ ↦ -F ρ) = -mellinConstantTerm F := by
  rw [h.neg.mellinConstantTerm_eq, h.mellinConstantTerm_eq]

/-- Scalar-multiplication homogeneity of `mellinConstantTerm`. -/
theorem mellinConstantTerm_smul (α : ℂ) (h : HasMellinConstantTerm F c) :
    mellinConstantTerm (fun ρ ↦ α * F ρ) = α * mellinConstantTerm F := by
  rw [(h.smul α).mellinConstantTerm_eq, h.mellinConstantTerm_eq]

end ConstantTermProps

@[simp] theorem hasMellinConstantTerm_const (c : ℂ) : HasMellinConstantTerm (fun _ : ℂ ↦ c) c :=
  HasMellinConstantTerm.of_continuousAt continuousAt_const

theorem hasMellinConstantTerm_zero : HasMellinConstantTerm (fun _ : ℂ ↦ (0 : ℂ)) 0 :=
  hasMellinConstantTerm_const 0

/-- Every pure polar term `c / ρ ^ (n + 1)` has Mellin constant term `0`. -/
theorem hasMellinConstantTerm_div_pow_succ (c : ℂ) (n : ℕ) :
    HasMellinConstantTerm (fun ρ : ℂ ↦ c / ρ ^ (n + 1)) 0 :=
  ⟨n + 1, fun k ↦ if k.1 = n then c else 0, tendsto_const_nhds.congr' (Eventually.of_forall fun ρ ↦
    by
      dsimp only
      rw [Finset.sum_eq_single (Fin.last n)
        (fun k _ hk ↦ by simp [show k.1 ≠ n from fun h ↦ hk (Fin.ext h)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Fin.val_last, ↓reduceIte, zpow_neg, div_eq_mul_inv]; norm_cast; rw [sub_self])⟩

/-- The simple pole `c / ρ` has Mellin constant term `0`. -/
theorem hasMellinConstantTerm_div_self (c : ℂ) : HasMellinConstantTerm (fun ρ : ℂ ↦ c / ρ) 0 := by
  simpa using hasMellinConstantTerm_div_pow_succ c 0

/-- The double pole `c / ρ ^ 2` has Mellin constant term `0`. -/
theorem hasMellinConstantTerm_div_sq (c : ℂ) : HasMellinConstantTerm (fun ρ : ℂ ↦ c / ρ ^ 2) 0 := by
  simpa using hasMellinConstantTerm_div_pow_succ c 1

@[simp] theorem mellinConstantTerm_const (c : ℂ) : mellinConstantTerm (fun _ : ℂ ↦ c) = c :=
  (hasMellinConstantTerm_const c).mellinConstantTerm_eq

theorem mellinConstantTerm_zero : mellinConstantTerm (fun _ : ℂ ↦ (0 : ℂ)) = 0 :=
  mellinConstantTerm_const 0

@[simp] theorem mellinConstantTerm_div_pow_succ (c : ℂ) (n : ℕ) :
    mellinConstantTerm (fun ρ : ℂ ↦ c / ρ ^ (n + 1)) = 0 :=
  (hasMellinConstantTerm_div_pow_succ c n).mellinConstantTerm_eq

@[simp] theorem mellinConstantTerm_div_self (c : ℂ) : mellinConstantTerm (fun ρ : ℂ ↦ c / ρ) = 0 :=
  (hasMellinConstantTerm_div_self c).mellinConstantTerm_eq

theorem mellinConstantTerm_div_sq (c : ℂ) :
    mellinConstantTerm (fun ρ : ℂ ↦ c / ρ ^ 2) = 0 :=
  (hasMellinConstantTerm_div_sq c).mellinConstantTerm_eq

end ConstantTerm

/-! ### Truncated Mellin integral and decay-driven analyticity -/

section TruncMellin

/-- The upper-tail truncated Mellin integral `∫ t in Set.Ioi (1 : ℝ), f t * (t : ℂ) ^ (-ρ)`. -/
noncomputable def truncMellin (f : ℝ → ℂ) (ρ : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), f t * (t : ℂ) ^ (-ρ)

theorem truncMellin_def (f : ℝ → ℂ) :
    truncMellin f = fun ρ ↦ ∫ t in Ioi (1 : ℝ), f t * (t : ℂ) ^ (-ρ) := by rfl

@[simp, grind =] theorem truncMellin_apply (f : ℝ → ℂ) (ρ : ℂ) :
    truncMellin f ρ = ∫ t in Ioi (1 : ℝ), f t * (t : ℂ) ^ (-ρ) := by rfl

/-- Identification of `truncMellin f ρ` with `mellin ((Set.Ioi 1).indicator f) (1 - ρ)`. -/
theorem truncMellin_eq_mellin_indicator (f : ℝ → ℂ) (ρ : ℂ) :
    truncMellin f ρ = mellin ((Ioi (1 : ℝ)).indicator f) (1 - ρ) := by
  rw [truncMellin_apply, TauCeti.mellin_indicator_Ioi f zero_le_one (1 - ρ)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    change f t * (t : ℂ) ^ (-ρ) = (t : ℂ) ^ (1 - ρ - 1) * f t; rw [sub_sub_cancel_left, mul_comm]

/-- Shifted truncated Mellin integral `truncMellin f (ρ + 1) = ∫ t in Ioi 1, f t * t ^ (-ρ - 1)`. -/
theorem truncMellin_add_one (f : ℝ → ℂ) (ρ : ℂ) :
    truncMellin f (ρ + 1) = ∫ t in Ioi (1 : ℝ), f t * (t : ℂ) ^ (-ρ - 1) :=
  setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_add, sub_eq_add_neg]

theorem truncMellin_zero_arg (f : ℝ → ℂ) : truncMellin f 0 = ∫ t in Ioi (1 : ℝ), f t :=
  setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp

theorem truncMellin_zero_fun (ρ : ℂ) : truncMellin (fun _ : ℝ ↦ (0 : ℂ)) ρ = 0 := by
  simp [truncMellin_apply]

/-- Congruence of `truncMellin` on `Set.Ioi 1`. -/
theorem truncMellin_congr_Ioi {f g : ℝ → ℂ} (h : ∀ t ∈ Ioi (1 : ℝ), f t = g t) (ρ : ℂ) :
    truncMellin f ρ = truncMellin g ρ :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [h t ht]

/-- Negation of `truncMellin`. -/
theorem truncMellin_neg (f : ℝ → ℂ) (ρ : ℂ) : truncMellin (fun t ↦ -f t) ρ = -truncMellin f ρ := by
  simp [truncMellin_apply, neg_mul, integral_neg]

/-- Constant-multiplication linearity of `truncMellin`. -/
theorem truncMellin_const_mul (α : ℂ) (f : ℝ → ℂ) (ρ : ℂ) :
    truncMellin (fun t ↦ α * f t) ρ = α * truncMellin f ρ := by
  simp [truncMellin_apply, mul_assoc, integral_const_mul]

/-- Additivity of `truncMellin` on integrable terms. -/
theorem truncMellin_add {f g : ℝ → ℂ} {ρ : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ f t * (t : ℂ) ^ (-ρ)) (Ioi (1 : ℝ)))
    (hg : IntegrableOn (fun t : ℝ ↦ g t * (t : ℂ) ^ (-ρ)) (Ioi (1 : ℝ))) :
    truncMellin (fun t ↦ f t + g t) ρ = truncMellin f ρ + truncMellin g ρ := by
  simp only [truncMellin_apply, add_mul]; exact integral_add hf hg

/-- Subtraction of `truncMellin` on integrable terms. -/
theorem truncMellin_sub {f g : ℝ → ℂ} {ρ : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ f t * (t : ℂ) ^ (-ρ)) (Ioi (1 : ℝ)))
    (hg : IntegrableOn (fun t : ℝ ↦ g t * (t : ℂ) ^ (-ρ)) (Ioi (1 : ℝ))) :
    truncMellin (fun t ↦ f t - g t) ρ = truncMellin f ρ - truncMellin g ρ := by
  simp only [truncMellin_apply, sub_mul]; exact integral_sub hf hg

private lemma continuousOn_ofReal_cpow_Ioi (s : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ s) (Ioi (1 : ℝ)) :=
  continuousOn_of_forall_continuousAt fun t ht ↦
    Complex.continuousAt_ofReal_cpow_const t s (Or.inr (zero_lt_one.trans ht).ne')

private lemma isBigO_indicator_Ioi_nhdsGT_zero (f : ℝ → ℂ) (b : ℝ) :
    ((Ioi (1 : ℝ)).indicator f) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-b)) :=
  IsBigO.of_bound 0 (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ ht ↦ by
    rw [indicator_of_notMem (not_lt.mpr ht.2.le), norm_zero, zero_mul])

section PowerDecay

variable {f : ℝ → ℂ} {C β : ℝ}
  (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (1 : ℝ))))
  (hf_bound : ∀ t ∈ Ioi (1 : ℝ), ‖f t‖ ≤ C * t ^ (-β))
include hf_meas hf_bound

/-- Power decay `‖f t‖ ≤ C * t ^ (-β)` implies integrability of `f t * t ^ (-ρ)` on `(1, ∞)`
whenever `1 - β < ρ.re`. -/
theorem integrableOn_truncMellin_of_norm_le_rpow {ρ : ℂ} (hρ : 1 - β < ρ.re) :
    IntegrableOn (fun t : ℝ ↦ f t * (t : ℂ) ^ (-ρ)) (Ioi (1 : ℝ)) := by
  refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -β - ρ.re < -1) zero_lt_one).const_mul
    C).mono' (hf_meas.mul ((continuousOn_ofReal_cpow_Ioi (-ρ)).aestronglyMeasurable
      measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re, sub_eq_add_neg,
    Real.rpow_add ht0, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf_bound t ht) (Real.rpow_nonneg ht0.le _)

private lemma locallyIntegrableOn_indicator_Ioi_of_norm_le_rpow :
    LocallyIntegrableOn ((Ioi (1 : ℝ)).indicator f) (Ioi (0 : ℝ)) := by
  intro x hx
  refine ⟨Ioo (0 : ℝ) (x + 1), mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx (lt_add_one x)), ?_⟩
  have hC : 0 ≤ C := by
    have := hf_bound 2 one_lt_two; have := Real.rpow_pos_of_pos two_pos (-β)
    nlinarith [norm_nonneg (f 2)]
  refine (integrableOn_const (C := C * max 1 ((x + 1) ^ (-β))) (by simp)).mono'
    (((aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hf_meas).mono_measure
      Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  by_cases ht1 : (1 : ℝ) < t
  · rw [indicator_of_mem ht1]; refine (hf_bound t ht1).trans (mul_le_mul_of_nonneg_left ?_ hC)
    by_cases hβ : 0 ≤ -β
    · exact (Real.rpow_le_rpow (zero_lt_one.trans ht1).le ht.2.le hβ).trans (le_max_right _ _)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos ht1.le (le_of_not_ge hβ)).trans (le_max_left _ _)
  · rw [indicator_of_notMem ht1, norm_zero]
    exact mul_nonneg hC (le_trans zero_le_one (le_max_left _ _))

/-- Under power decay `‖f t‖ ≤ C * t ^ (-β)`, `truncMellin f` is analytic on `{1 - β < ρ.re}`. -/
theorem analyticOnNhd_truncMellin_of_norm_le_rpow :
    AnalyticOnNhd ℂ (truncMellin f) {ρ : ℂ | 1 - β < ρ.re} := by
  have hloc := locallyIntegrableOn_indicator_Ioi_of_norm_le_rpow hf_meas hf_bound
  have htop : ((Ioi (1 : ℝ)).indicator f) =O[atTop] (fun t : ℝ ↦ t ^ (-β)) :=
    IsBigO.of_bound C ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by
      rw [indicator_of_mem ht, Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _)]
      exact hf_bound t ht)
  intro ρ hρ
  have hmem : (1 - ρ) ∈ Complex.HadamardThreeLines.verticalStrip ((1 - ρ).re - 1) β := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
    refine ⟨sub_one_lt _, ?_⟩
    rw [Complex.sub_re, Complex.one_re]; linarith [show 1 - β < ρ.re from hρ]
  have han := analyticOnNhd_mellin_verticalStrip hloc htop
    (isBigO_indicator_Ioi_nhdsGT_zero f ((1 - ρ).re - 1)) (1 - ρ) hmem
  exact (han.comp (analyticAt_const.sub analyticAt_id)).congr
    (Eventually.of_forall fun z ↦ (truncMellin_eq_mellin_indicator f z).symm)

/-- Under power decay `‖f t‖ ≤ C * t ^ (-β)` with `1 < β`, `truncMellin f` is continuous at `0`. -/
theorem continuousAt_truncMellin_zero_of_norm_le_rpow (hβ : 1 < β) :
    ContinuousAt (truncMellin f) 0 :=
  (analyticOnNhd_truncMellin_of_norm_le_rpow hf_meas hf_bound 0
    (by simp only [Set.mem_ofPred_eq, Complex.zero_re]; linarith)).continuousAt

/-- Under power decay `‖f t‖ ≤ C * t ^ (-β)` (`1 < β`), `truncMellin f` has constant term
`∫ t in Ioi 1, f t`. -/
theorem hasMellinConstantTerm_truncMellin_of_norm_le_rpow (hβ : 1 < β) :
    HasMellinConstantTerm (truncMellin f) (∫ t in Ioi (1 : ℝ), f t) := by
  simpa using HasMellinConstantTerm.of_continuousAt
    (continuousAt_truncMellin_zero_of_norm_le_rpow hf_meas hf_bound hβ)

/-- Under power decay `‖f t‖ ≤ C * t ^ (-β)` (`1 < β`),
`mellinConstantTerm (truncMellin f) = ∫ t in Ioi 1, f t`. -/
theorem mellinConstantTerm_truncMellin_of_norm_le_rpow (hβ : 1 < β) :
    mellinConstantTerm (truncMellin f) = ∫ t in Ioi (1 : ℝ), f t :=
  (hasMellinConstantTerm_truncMellin_of_norm_le_rpow hf_meas hf_bound hβ).mellinConstantTerm_eq

end PowerDecay

section ExpDecay

variable {f : ℝ → ℂ} {C α : ℝ} (hα : 0 < α)
  (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (1 : ℝ))))
  (hf_bound : ∀ t ∈ Ioi (1 : ℝ), ‖f t‖ ≤ C * Real.exp (-α * t))

private lemma exists_norm_le_rpow_of_norm_le_exp (hα : 0 < α)
    (hf_bound : ∀ t ∈ Ioi (1 : ℝ), ‖f t‖ ≤ C * Real.exp (-α * t)) (β : ℝ) :
    ∃ C' : ℝ, ∀ t ∈ Ioi (1 : ℝ), ‖f t‖ ≤ C' * t ^ (-β) := by
  have hC : 0 ≤ C := by
    have := hf_bound 2 one_lt_two; have := Real.exp_pos (-α * 2); nlinarith [norm_nonneg (f 2)]
  let n : ℕ := ⌈max β 0⌉₊
  refine ⟨C * (n.factorial / α ^ n), fun t ht ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hpow : (α * t) ^ n / n.factorial ≤ Real.exp (α * t) :=
    Real.pow_div_factorial_le_exp (α * t) (by positivity) n
  have hexp_le : Real.exp (-α * t) ≤ (n.factorial / α ^ n) * t ^ (-β) := by
    calc Real.exp (-α * t) = (Real.exp (α * t))⁻¹ := by rw [neg_mul, Real.exp_neg]
      _ ≤ ((α * t) ^ n / n.factorial)⁻¹ := inv_anti₀ (by positivity) hpow
      _ = (n.factorial / α ^ n) * t ^ (-(n : ℝ)) := by
          rw [inv_div, mul_pow, Real.rpow_neg ht0.le, Real.rpow_natCast]; field_simp
      _ ≤ (n.factorial / α ^ n) * t ^ (-β) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht.le
            (neg_le_neg ((le_max_left β 0).trans (Nat.le_ceil _)))) (by positivity)
  exact (hf_bound t ht).trans
    ((mul_le_mul_of_nonneg_left hexp_le hC).trans_eq (mul_assoc _ _ _).symm)

include hα hf_meas hf_bound

/-- Under exponential decay `‖f t‖ ≤ C * Real.exp (-α * t)` (`0 < α`), `truncMellin f` is entire. -/
theorem analyticOnNhd_truncMellin_of_norm_le_exp :
    AnalyticOnNhd ℂ (truncMellin f) Set.univ := fun ρ _ ↦ by
  obtain ⟨C', hC'⟩ := exists_norm_le_rpow_of_norm_le_exp hα hf_bound (2 - ρ.re)
  exact analyticOnNhd_truncMellin_of_norm_le_rpow hf_meas hC' ρ
    (by simp only [Set.mem_ofPred_eq]; linarith)

/-- Under exponential decay, `truncMellin f` is `Differentiable ℂ`. -/
theorem differentiable_truncMellin_of_norm_le_exp : Differentiable ℂ (truncMellin f) := fun ρ ↦
  (analyticOnNhd_truncMellin_of_norm_le_exp hα hf_meas hf_bound ρ (Set.mem_univ _)).differentiableAt

/-- Under exponential decay, `truncMellin f` has Mellin constant term `∫ t in Ioi 1, f t`. -/
theorem hasMellinConstantTerm_truncMellin_of_norm_le_exp :
    HasMellinConstantTerm (truncMellin f) (∫ t in Ioi (1 : ℝ), f t) := by
  simpa using HasMellinConstantTerm.of_continuousAt
    (differentiable_truncMellin_of_norm_le_exp hα hf_meas hf_bound 0).continuousAt

/-- Under exponential decay, `mellinConstantTerm (truncMellin f) = ∫ t in Ioi 1, f t`. -/
theorem mellinConstantTerm_truncMellin_of_norm_le_exp :
    mellinConstantTerm (truncMellin f) = ∫ t in Ioi (1 : ℝ), f t :=
  (hasMellinConstantTerm_truncMellin_of_norm_le_exp hα hf_meas hf_bound).mellinConstantTerm_eq

end ExpDecay

end TruncMellin

/-! ### Elementary upper-tail Mellin integrals -/

section ElementaryIntegrals

/-- For `0 < ρ.re`, `(t : ℂ) ^ (-ρ - 1)` is integrable on `(1, ∞)`. -/
theorem integrableOn_Ioi_cpow_neg_sub_one {ρ : ℂ} (hρ : 0 < ρ.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-ρ - 1)) (Ioi (1 : ℝ)) :=
  integrableOn_Ioi_cpow_of_lt
    (by simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith) zero_lt_one

/-- For `0 < ρ.re`, `∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-ρ - 1) = 1 / ρ`. -/
theorem integral_Ioi_cpow_neg_sub_one {ρ : ℂ} (hρ : 0 < ρ.re) :
    (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-ρ - 1)) = 1 / ρ := by
  rw [integral_Ioi_cpow_of_lt
    (by simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith) zero_lt_one,
    Complex.ofReal_one, Complex.one_cpow, sub_add_cancel, div_neg, neg_div, neg_neg]

/-- The Mellin constant term of `ρ ↦ ∫ t in Ioi 1, (t : ℂ) ^ (-ρ - 1)` is `0`. -/
theorem hasMellinConstantTerm_integral_cpow_neg_sub_one :
    HasMellinConstantTerm (fun ρ : ℂ ↦ ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-ρ - 1)) 0 :=
  (HasMellinConstantTerm.congr_rightHalfPlane fun _ hρ ↦
    integral_Ioi_cpow_neg_sub_one hρ).mpr (hasMellinConstantTerm_div_self 1)

/-- For `0 < ρ.re`, `(Real.log t : ℂ) * (t : ℂ) ^ (-ρ - 1)` is integrable on `(1, ∞)`. -/
theorem integrableOn_Ioi_log_mul_cpow_neg_sub_one {ρ : ℂ} (hρ : 0 < ρ.re) :
    IntegrableOn (fun t : ℝ ↦ (Real.log t : ℂ) * (t : ℂ) ^ (-ρ - 1)) (Ioi (1 : ℝ)) :=
  ((TauCeti.mellinConvergent_indicator_Ioi_iff zero_le_one).mp
    (hasMellin_indicator_Ioi_cpow_neg_mul_log_pow 0 1 (s := -ρ)
      (by simp [Complex.neg_re, hρ])).1).congr_fun (fun t _ ↦ by
    change (t : ℂ) ^ (-ρ - 1) * ((t : ℂ) ^ (-(0 : ℂ)) * (Real.log t : ℂ) ^ 1) = _
    rw [neg_zero, Complex.cpow_zero, one_mul, pow_one, mul_comm]) measurableSet_Ioi

/-- For `0 < ρ.re`, `∫ t in Set.Ioi (1 : ℝ), (Real.log t : ℂ) * (t : ℂ) ^ (-ρ - 1) = 1 / ρ ^ 2`. -/
theorem integral_Ioi_log_mul_cpow_neg_sub_one {ρ : ℂ} (hρ : 0 < ρ.re) :
    (∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) * (t : ℂ) ^ (-ρ - 1)) = 1 / ρ ^ 2 := by
  have hm := (hasMellin_indicator_Ioi_cpow_neg_mul_log_pow 0 1 (s := -ρ)
    (by simp [Complex.neg_re, hρ])).2
  rw [TauCeti.mellin_indicator_Ioi _ zero_le_one] at hm
  simpa [neg_zero, Complex.cpow_zero, one_mul, pow_one, mul_comm] using hm

/-- The Mellin constant term of `ρ ↦ ∫ t in Ioi 1, (Real.log t : ℂ) * t ^ (-ρ - 1)` is `0`. -/
theorem hasMellinConstantTerm_integral_log_mul_cpow_neg_sub_one :
    HasMellinConstantTerm
      (fun ρ : ℂ ↦ ∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) * (t : ℂ) ^ (-ρ - 1)) 0 :=
  (HasMellinConstantTerm.congr_rightHalfPlane fun _ hρ ↦
    integral_Ioi_log_mul_cpow_neg_sub_one hρ).mpr (hasMellinConstantTerm_div_sq 1)

/-- For `0 < (ρ + α).re`, `(t : ℂ) ^ (-ρ - 1 - α)` is integrable on `(1, ∞)`. -/
theorem integrableOn_Ioi_cpow_neg_sub_one_sub {α ρ : ℂ} (h : 0 < (ρ + α).re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-ρ - 1 - α)) (Ioi (1 : ℝ)) :=
  integrableOn_Ioi_cpow_of_lt
    (by simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.add_re] at h ⊢; linarith)
    zero_lt_one

/-- For `0 < (ρ + α).re`, `∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-ρ - 1 - α) = 1 / (ρ + α)`. -/
theorem integral_Ioi_cpow_neg_sub_one_sub {α ρ : ℂ} (h : 0 < (ρ + α).re) :
    (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-ρ - 1 - α)) = 1 / (ρ + α) := by
  rw [integral_Ioi_cpow_of_lt
    (by simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.add_re] at h ⊢; linarith)
    zero_lt_one, Complex.ofReal_one, Complex.one_cpow,
    show -ρ - 1 - α + 1 = -(ρ + α) by ring, div_neg, neg_div, neg_neg]

/-- For `0 < α.re`, the Mellin constant term of `ρ ↦ ∫ t in Ioi 1, t ^ (-ρ - 1 - α)` is `1 / α`. -/
theorem hasMellinConstantTerm_integral_cpow_neg_sub_one_sub {α : ℂ} (hα : 0 < α.re) :
    HasMellinConstantTerm (fun ρ : ℂ ↦ ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-ρ - 1 - α)) (1 / α) := by
  have hα0 : α ≠ 0 := fun h0 ↦ by rw [h0] at hα; simp at hα
  have hct : HasMellinConstantTerm (fun ρ : ℂ ↦ (1 : ℂ) / (ρ + α)) (1 / α) := by
    simpa using HasMellinConstantTerm.of_continuousAt
      (show ContinuousAt (fun ρ : ℂ ↦ (1 : ℂ) / (ρ + α)) 0 from
        continuousAt_const.div (continuousAt_id.fun_add continuousAt_const) (by simpa using hα0))
  exact (HasMellinConstantTerm.congr_rightHalfPlane fun _ hρ ↦
    integral_Ioi_cpow_neg_sub_one_sub (by rw [Complex.add_re]; linarith)).mpr hct

end ElementaryIntegrals

/-! ### Integration-by-parts constant-term theorem -/

section IntegrationByParts

private lemma hasDerivAt_ofReal_cpow_all {t : ℝ} (ht : 0 < t) (s : ℂ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hasDerivAt_const t (1 : ℂ)
  · exact hasDerivAt_ofReal_cpow_const ht.ne' hs

/-- **Integration by parts for the truncated Mellin integral**:
`truncMellin F' ρ = -F 1 + ρ * ∫ t in Ioi 1, F t * t ^ (-ρ - 1)`. -/
theorem truncMellin_deriv_eq_sub_add_mul_integral {F F' : ℝ → ℂ} {ρ : ℂ}
    (hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt F (F' t) t)
    (hF'_int : IntegrableOn (fun t : ℝ ↦ F' t * (t : ℂ) ^ (-ρ)) (Ioi (1 : ℝ)))
    (hF_int : IntegrableOn (fun t : ℝ ↦ F t * (t : ℂ) ^ (-ρ - 1)) (Ioi (1 : ℝ)))
    (hlim : Tendsto (fun t : ℝ ↦ F t * (t : ℂ) ^ (-ρ)) atTop (𝓝 0)) :
    truncMellin F' ρ = -F 1 + ρ * ∫ t in Ioi (1 : ℝ), F t * (t : ℂ) ^ (-ρ - 1) := by
  have hG_deriv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt (fun x : ℝ ↦ F x * (x : ℂ) ^ (-ρ))
      (F' t * (t : ℂ) ^ (-ρ) - ρ * (F t * (t : ℂ) ^ (-ρ - 1))) t := fun t ht ↦ by
    convert (hderiv t ht).mul (hasDerivAt_ofReal_cpow_all (zero_lt_one.trans_le ht) (-ρ)) using 1
    ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv
    (hF'_int.sub (hF_int.const_mul ρ)) hlim
  rw [integral_sub hF'_int (hF_int.const_mul ρ), integral_const_mul, Complex.ofReal_one,
    Complex.one_cpow, mul_one, zero_sub] at hftc
  rw [truncMellin_apply]; exact eq_add_of_sub_eq hftc

/-- If `F` has derivative `F'` on `[1, ∞)` with `‖F' t‖ ≤ C * t ^ (-1)` on `(1, ∞)`, then
`F' t * t ^ (-ρ)` is integrable on `(1, ∞)` for every `ρ` with `0 < ρ.re`. -/
theorem integrableOn_truncMellin_of_hasDerivAt_norm_le_inv {F F' : ℝ → ℂ} {C : ℝ}
    (hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt F (F' t) t)
    (hF'_bound : ∀ t ∈ Ioi (1 : ℝ), ‖F' t‖ ≤ C * t ^ (-1 : ℝ)) {ρ : ℂ} (hρ : 0 < ρ.re) :
    IntegrableOn (fun t : ℝ ↦ F' t * (t : ℂ) ^ (-ρ)) (Ioi (1 : ℝ)) :=
  integrableOn_truncMellin_of_norm_le_rpow
    (((measurable_deriv F).aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hderiv t ht.le).deriv))
    hF'_bound (by linarith)

private lemma aestronglyMeasurable_rem_of_decomp {F F' r : ℝ → ℂ} {c₀ c₁ : ℂ}
    (hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt F (F' t) t)
    (hdecomp : ∀ t ∈ Ioi (1 : ℝ), F t = c₀ + c₁ * (Real.log t : ℂ) + r t) :
    AEStronglyMeasurable r (volume.restrict (Ioi (1 : ℝ))) := by
  have hF_cont : ContinuousOn F (Ioi (1 : ℝ)) := fun t ht ↦
    (hderiv t ht.le).continuousAt.continuousWithinAt
  have hlog_cont : ContinuousOn (fun t : ℝ ↦ c₀ + c₁ * (Real.log t : ℂ)) (Ioi (1 : ℝ)) :=
    continuousOn_const.add (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
      (Real.continuousOn_log.mono fun _ ht ↦ (zero_lt_one.trans ht).ne') (mapsTo_univ _ _)))
  exact ((hF_cont.sub hlog_cont).congr fun t ht ↦ by
    dsimp only [Pi.sub_apply]; rw [hdecomp t ht]; ring).aestronglyMeasurable measurableSet_Ioi

private lemma tendsto_cpow_neg_atTop {ρ : ℂ} (hρ : 0 < ρ.re) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ρ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact (tendsto_rpow_neg_atTop hρ).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ by
    dsimp only; rw [Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.neg_re])

private lemma tendsto_log_mul_cpow_neg_atTop {ρ : ℂ} (hρ : 0 < ρ.re) :
    Tendsto (fun t : ℝ ↦ (Real.log t : ℂ) * (t : ℂ) ^ (-ρ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (isLittleO_log_rpow_atTop hρ).tendsto_div_nhds_zero.congr'
    ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
  have ht0 : 0 < t := zero_lt_one.trans ht; dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht.le),
    Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re, Real.rpow_neg ht0.le, div_eq_mul_inv]

section LogAsymp

variable {F F' r : ℝ → ℂ} {c₀ c₁ : ℂ} {C ε : ℝ} (hε : 0 < ε)
  (hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt F (F' t) t)
  (hF'_int : ∀ ρ : ℂ, 0 < ρ.re → IntegrableOn (fun t : ℝ ↦ F' t * (t : ℂ) ^ (-ρ)) (Ioi (1 : ℝ)))
  (hdecomp : ∀ t ∈ Ioi (1 : ℝ), F t = c₀ + c₁ * (Real.log t : ℂ) + r t)
  (hr_bound : ∀ t ∈ Ioi (1 : ℝ), ‖r t‖ ≤ C * t ^ (-ε))

private lemma integrableOn_rem_cpow_neg_sub_one (hε : 0 < ε)
    (hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt F (F' t) t)
    (hdecomp : ∀ t ∈ Ioi (1 : ℝ), F t = c₀ + c₁ * (Real.log t : ℂ) + r t)
    (hr_bound : ∀ t ∈ Ioi (1 : ℝ), ‖r t‖ ≤ C * t ^ (-ε)) {ρ : ℂ} (hρ : 0 < ρ.re) :
    IntegrableOn (fun t : ℝ ↦ r t * (t : ℂ) ^ (-ρ - 1)) (Ioi (1 : ℝ)) :=
  (integrableOn_truncMellin_of_norm_le_rpow (aestronglyMeasurable_rem_of_decomp hderiv hdecomp)
    hr_bound (ρ := ρ + 1) (by rw [Complex.add_re, Complex.one_re]; linarith)).congr_fun
    (fun _ _ ↦ by rw [neg_add, sub_eq_add_neg]) measurableSet_Ioi

include hε hderiv hF'_int hdecomp hr_bound

/-- Right half-plane integration-by-parts formula under logarithmic-plus-decay asymptotics. -/
theorem truncMellin_deriv_eq_of_log_asymp {ρ : ℂ} (hρ : 0 < ρ.re) :
    truncMellin F' ρ = -F 1 + ρ * ∫ t in Ioi (1 : ℝ), F t * (t : ℂ) ^ (-ρ - 1) := by
  have hsum : IntegrableOn (fun t : ℝ ↦
      (c₀ * (t : ℂ) ^ (-ρ - 1) + c₁ * ((Real.log t : ℂ) * (t : ℂ) ^ (-ρ - 1))) +
        r t * (t : ℂ) ^ (-ρ - 1)) (Ioi (1 : ℝ)) :=
    (((integrableOn_Ioi_cpow_neg_sub_one hρ).const_mul c₀).add
      ((integrableOn_Ioi_log_mul_cpow_neg_sub_one hρ).const_mul c₁)).add
      (integrableOn_rem_cpow_neg_sub_one hε hderiv hdecomp hr_bound hρ)
  have hlim : Tendsto (fun t : ℝ ↦ F t * (t : ℂ) ^ (-ρ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ c₀ * (t : ℂ) ^ (-ρ)) atTop (𝓝 0) := by
      simpa using (tendsto_cpow_neg_atTop hρ).const_mul c₀
    have h2 : Tendsto (fun t : ℝ ↦ c₁ * ((Real.log t : ℂ) * (t : ℂ) ^ (-ρ))) atTop (𝓝 0) := by
      simpa using (tendsto_log_mul_cpow_neg_atTop hρ).const_mul c₁
    have h3 : Tendsto (fun t : ℝ ↦ r t * (t : ℂ) ^ (-ρ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
        (by simpa using (tendsto_rpow_neg_atTop (add_pos hε hρ)).const_mul C)
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re,
        add_comm (-ρ.re), Real.rpow_add ht0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hr_bound t ht) (Real.rpow_nonneg ht0.le _)
    exact (show Tendsto (fun t : ℝ ↦ c₀ * (t : ℂ) ^ (-ρ) +
        c₁ * ((Real.log t : ℂ) * (t : ℂ) ^ (-ρ)) + r t * (t : ℂ) ^ (-ρ)) atTop (𝓝 0) by
      simpa using (h1.add h2).add h3).congr'
        ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by dsimp only; rw [hdecomp t ht]; ring)
  exact truncMellin_deriv_eq_sub_add_mul_integral hderiv (hF'_int ρ hρ)
    (hsum.congr_fun (fun t ht ↦ by rw [hdecomp t ht]; ring) measurableSet_Ioi) hlim

/-- **Integration-by-parts constant-term theorem (`HasMellinConstantTerm` form)**: under
`F t = c₀ + c₁ * log t + r t` (`‖r t‖ ≤ C * t ^ (-ε)`),
`HasMellinConstantTerm (truncMellin F') (c₀ - F 1)`. -/
theorem hasMellinConstantTerm_truncMellin_deriv :
    HasMellinConstantTerm (truncMellin F') (c₀ - F 1) := by
  have hr_cont0 : ContinuousAt (fun ρ : ℂ ↦ truncMellin r (ρ + 1)) 0 :=
    (analyticOnNhd_truncMellin_of_norm_le_rpow (aestronglyMeasurable_rem_of_decomp hderiv hdecomp)
      hr_bound 1 (by simp only [Set.mem_ofPred_eq, Complex.one_re]; linarith)
      ).continuousAt.comp_of_eq (continuousAt_id.fun_add continuousAt_const) (zero_add 1)
  have hrem_ct : HasMellinConstantTerm (fun ρ : ℂ ↦ ρ * truncMellin r (ρ + 1)) 0 := by
    simpa using HasMellinConstantTerm.of_continuousAt (continuousAt_id.fun_mul hr_cont0)
  have hrhs_ct : HasMellinConstantTerm
      (fun ρ : ℂ ↦ (c₀ - F 1) + c₁ / ρ + ρ * truncMellin r (ρ + 1)) (c₀ - F 1) := by
    simpa using ((hasMellinConstantTerm_const (c₀ - F 1)).add
      (hasMellinConstantTerm_div_self c₁)).add hrem_ct
  refine (HasMellinConstantTerm.congr_rightHalfPlane fun ρ hρ ↦ ?_).mpr hrhs_ct
  have hρ0 : ρ ≠ 0 := fun h0 ↦ by rw [h0] at hρ; simp at hρ
  have h1 := (integrableOn_Ioi_cpow_neg_sub_one hρ).const_mul c₀
  have h2 := (integrableOn_Ioi_log_mul_cpow_neg_sub_one hρ).const_mul c₁
  have h12 : IntegrableOn (fun t : ℝ ↦
      c₀ * (t : ℂ) ^ (-ρ - 1) + c₁ * ((Real.log t : ℂ) * (t : ℂ) ^ (-ρ - 1))) (Ioi (1 : ℝ)) :=
    h1.add h2
  have hcongr : (∫ t in Ioi (1 : ℝ), F t * (t : ℂ) ^ (-ρ - 1)) =
      ∫ t in Ioi (1 : ℝ), ((c₀ * (t : ℂ) ^ (-ρ - 1) +
        c₁ * ((Real.log t : ℂ) * (t : ℂ) ^ (-ρ - 1))) + r t * (t : ℂ) ^ (-ρ - 1)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hdecomp t ht]; ring
  rw [truncMellin_deriv_eq_of_log_asymp hε hderiv hF'_int hdecomp hr_bound hρ, hcongr,
    integral_add h12 (integrableOn_rem_cpow_neg_sub_one hε hderiv hdecomp hr_bound hρ),
    integral_add h1 h2, integral_const_mul, integral_const_mul, integral_Ioi_cpow_neg_sub_one hρ,
    integral_Ioi_log_mul_cpow_neg_sub_one hρ, truncMellin_add_one]
  field_simp [hρ0]; ring

/-- **Integration-by-parts constant-term theorem**:
`mellinConstantTerm (truncMellin F') = c₀ - F 1`. -/
theorem mellinConstantTerm_truncMellin_deriv : mellinConstantTerm (truncMellin F') = c₀ - F 1 :=
  (hasMellinConstantTerm_truncMellin_deriv hε hderiv hF'_int hdecomp hr_bound).mellinConstantTerm_eq

end LogAsymp

section LogAsympZero

variable {F F' r : ℝ → ℂ} {c₁ : ℂ} {C ε : ℝ} (hε : 0 < ε)
  (hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt F (F' t) t)
  (hF'_int : ∀ ρ : ℂ, 0 < ρ.re → IntegrableOn (fun t : ℝ ↦ F' t * (t : ℂ) ^ (-ρ)) (Ioi (1 : ℝ)))
  (hdecomp : ∀ t ∈ Ioi (1 : ℝ), F t = c₁ * (Real.log t : ℂ) + r t)
  (hr_bound : ∀ t ∈ Ioi (1 : ℝ), ‖r t‖ ≤ C * t ^ (-ε))
include hε hderiv hF'_int hdecomp hr_bound

/-- Specialization when `c₀ = 0`: `HasMellinConstantTerm (truncMellin F') (-F 1)`. -/
theorem hasMellinConstantTerm_truncMellin_deriv_of_zero_const :
    HasMellinConstantTerm (truncMellin F') (-F 1) := by
  simpa using hasMellinConstantTerm_truncMellin_deriv (c₀ := 0) hε hderiv hF'_int
    (fun t ht ↦ by simpa using hdecomp t ht) hr_bound

/-- Specialization when `c₀ = 0`: `mellinConstantTerm (truncMellin F') = -F 1`. -/
theorem mellinConstantTerm_truncMellin_deriv_of_zero_const :
    mellinConstantTerm (truncMellin F') = -F 1 :=
  (hasMellinConstantTerm_truncMellin_deriv_of_zero_const hε hderiv hF'_int hdecomp
    hr_bound).mellinConstantTerm_eq

end LogAsympZero

section LogAsympReal

variable {F F' r : ℝ → ℝ} {c₀ c₁ C ε : ℝ} (hε : 0 < ε)
  (hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt F (F' t) t)
  (hF'_int : ∀ ρ : ℂ, 0 < ρ.re →
    IntegrableOn (fun t : ℝ ↦ (F' t : ℂ) * (t : ℂ) ^ (-ρ)) (Ioi (1 : ℝ)))
include hε hderiv hF'_int

/-- Real-valued wrapper for `hasMellinConstantTerm_truncMellin_deriv`. -/
theorem hasMellinConstantTerm_truncMellin_deriv_real
    (hdecomp : ∀ t ∈ Ioi (1 : ℝ), F t = c₀ + c₁ * Real.log t + r t)
    (hr_bound : ∀ t ∈ Ioi (1 : ℝ), |r t| ≤ C * t ^ (-ε)) :
    HasMellinConstantTerm (truncMellin fun t : ℝ ↦ (F' t : ℂ)) ((c₀ - F 1 : ℝ) : ℂ) := by
  simpa [Complex.ofReal_sub] using hasMellinConstantTerm_truncMellin_deriv (F := fun t ↦ (F t : ℂ))
    (F' := fun t ↦ (F' t : ℂ)) (r := fun t ↦ (r t : ℂ)) (c₀ := (c₀ : ℂ)) (c₁ := (c₁ : ℂ))
    hε (fun t ht ↦ (hderiv t ht).ofReal_comp) hF'_int
    (fun t ht ↦ by exact_mod_cast hdecomp t ht)
    (fun t ht ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hr_bound t ht)

/-- Real-valued wrapper for `mellinConstantTerm_truncMellin_deriv`. -/
theorem mellinConstantTerm_truncMellin_deriv_real
    (hdecomp : ∀ t ∈ Ioi (1 : ℝ), F t = c₀ + c₁ * Real.log t + r t)
    (hr_bound : ∀ t ∈ Ioi (1 : ℝ), |r t| ≤ C * t ^ (-ε)) :
    mellinConstantTerm (truncMellin fun t : ℝ ↦ (F' t : ℂ)) = ((c₀ - F 1 : ℝ) : ℂ) :=
  (hasMellinConstantTerm_truncMellin_deriv_real hε hderiv hF'_int hdecomp
    hr_bound).mellinConstantTerm_eq

/-- Real-valued specialization when `c₀ = 0`:
`mellinConstantTerm (truncMellin fun t ↦ (F' t : ℂ)) = -(F 1 : ℂ)`. -/
theorem mellinConstantTerm_truncMellin_deriv_real_of_zero_const
    (hdecomp : ∀ t ∈ Ioi (1 : ℝ), F t = c₁ * Real.log t + r t)
    (hr_bound : ∀ t ∈ Ioi (1 : ℝ), |r t| ≤ C * t ^ (-ε)) :
    mellinConstantTerm (truncMellin fun t : ℝ ↦ (F' t : ℂ)) = -(F 1 : ℂ) := by
  simpa using mellinConstantTerm_truncMellin_deriv_real (c₀ := 0) hε hderiv hF'_int
    (fun t ht ↦ by simpa using hdecomp t ht) hr_bound

end LogAsympReal

end IntegrationByParts

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-tautology witness: the essential singularity `exp (1 / ρ)` has no Mellin constant term. -/
theorem not_exists_hasMellinConstantTerm_exp_inv :
    ¬ ∃ c : ℂ, HasMellinConstantTerm (fun ρ : ℂ ↦ Complex.exp (1 / ρ)) c := by
  rintro ⟨c, m, a, h⟩
  have hpow0 : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ m) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℂ) ^ m)) :=
    ((Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).pow m
  obtain ⟨L, hL⟩ : ∃ L : ℂ, Tendsto (fun t : ℝ ↦
      (t : ℂ) ^ m * ∑ k : Fin m, a k * (t : ℂ) ^ (-(k.1 + 1 : ℤ))) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    cases m with
    | zero => exact ⟨0, by simp⟩
    | succ n => exact ⟨a (Fin.last n), tendsto_pow_mul_principalPart n a⟩
  have hexp_fin : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ m * Complex.exp (1 / (t : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℂ) ^ m * c + L)) :=
    ((hpow0.mul (h.comp tendsto_ofReal_nhdsGT_zero_re_pos)).add hL).congr fun _ ↦ by
      dsimp only [Function.comp_apply]; ring
  have hnorm_fin : Tendsto (fun t : ℝ ↦ t ^ m * Real.exp (1 / t))
      (𝓝[>] (0 : ℝ)) (𝓝 ‖(0 : ℂ) ^ m * c + L‖) :=
    hexp_fin.norm.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le, ← Complex.ofReal_one,
        ← Complex.ofReal_div, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le])
  exact not_tendsto_nhds_of_tendsto_atTop
    (((Real.tendsto_exp_div_pow_atTop m).comp tendsto_inv_nhdsGT_zero).congr'
      (eventually_nhdsWithin_of_forall fun _ _ ↦ by
        dsimp only [Function.comp_apply]; rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]))
    _ hnorm_fin

/-- Exponential witness: for `F t = exp (-t)`, `mellinConstantTerm (truncMellin F') = -exp (-1)`. -/
theorem mellinConstantTerm_truncMellin_neg_exp :
    mellinConstantTerm (truncMellin fun t : ℝ ↦ -(Real.exp (-t) : ℂ)) = -(Real.exp (-1) : ℂ) := by
  have hderiv : ∀ t ∈ Ici (1 : ℝ),
      HasDerivAt (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) (-(Real.exp (-t) : ℂ)) t := fun t _ ↦ by
    simpa using (show HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t by
      simpa using (hasDerivAt_neg t).exp).ofReal_comp
  have hexp_inv : ∀ t ∈ Ioi (1 : ℝ), Real.exp (-t) ≤ 1 * t ^ (-1 : ℝ) := fun t ht ↦ by
    rw [one_mul, Real.rpow_neg_one, Real.exp_neg]
    exact inv_anti₀ (zero_lt_one.trans ht) ((Real.add_one_le_exp t).trans' (by linarith))
  have hF'_int : ∀ ρ : ℂ, 0 < ρ.re →
      IntegrableOn (fun t : ℝ ↦ -(Real.exp (-t) : ℂ) * (t : ℂ) ^ (-ρ)) (Ioi (1 : ℝ)) :=
    fun _ hρ ↦ integrableOn_truncMellin_of_hasDerivAt_norm_le_inv hderiv (C := 1) (fun t ht ↦ by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hexp_inv t ht) hρ
  simpa using mellinConstantTerm_truncMellin_deriv_of_zero_const (r := fun t ↦ (Real.exp (-t) : ℂ))
    (c₁ := 0) (C := 1) (ε := 1) zero_lt_one hderiv hF'_int (fun _ _ ↦ by simp) (fun t ht ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; exact hexp_inv t ht)

private lemma hasDerivAt_log_add_inv {t : ℝ} (ht : t ∈ Ici (1 : ℝ)) :
    HasDerivAt (fun x : ℝ ↦ (Real.log x : ℂ) + (x : ℂ)⁻¹) ((t : ℂ)⁻¹ - ((t : ℂ) ^ 2)⁻¹) t := by
  have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
  simpa [sub_eq_add_neg, neg_div] using ((Real.hasDerivAt_log ht0).ofReal_comp).fun_add
    ((hasDerivAt_inv (Complex.ofReal_ne_zero.mpr ht0)).comp_ofReal)

/-- Logarithmic-pole witness: for `F t = log t + t⁻¹` (`F' t = t⁻¹ - (t ^ 2)⁻¹`),
`mellinConstantTerm (truncMellin F') = -1 = -F 1` despite the simple pole `1 / ρ`. -/
theorem mellinConstantTerm_truncMellin_deriv_log_add_inv :
    mellinConstantTerm (truncMellin fun t : ℝ ↦ (t : ℂ)⁻¹ - ((t : ℂ) ^ 2)⁻¹) = -1 := by
  have hF'_int : ∀ ρ : ℂ, 0 < ρ.re →
      IntegrableOn (fun t : ℝ ↦ ((t : ℂ)⁻¹ - ((t : ℂ) ^ 2)⁻¹) * (t : ℂ) ^ (-ρ)) (Ioi (1 : ℝ)) :=
    fun _ hρ ↦ integrableOn_truncMellin_of_hasDerivAt_norm_le_inv (fun _ ht ↦
      hasDerivAt_log_add_inv ht) (C := 2) (fun t ht ↦ by
      have ht1 : 1 < t := ht; have ht0 : 0 < t := zero_lt_one.trans ht1
      calc ‖(t : ℂ)⁻¹ - ((t : ℂ) ^ 2)⁻¹‖ ≤ ‖(t : ℂ)⁻¹‖ + ‖((t : ℂ) ^ 2)⁻¹‖ := norm_sub_le _ _
        _ = t⁻¹ + (t ^ 2)⁻¹ := by
            rw [norm_inv, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        _ ≤ t⁻¹ + t⁻¹ := by gcongr; nlinarith
        _ = 2 * t ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; ring) hρ
  simpa [Real.log_one] using mellinConstantTerm_truncMellin_deriv_of_zero_const
    (r := fun t : ℝ ↦ (t : ℂ)⁻¹) (c₁ := 1) (C := 1) (ε := 1) zero_lt_one
    (fun _ ht ↦ hasDerivAt_log_add_inv ht) hF'_int (fun _ _ ↦ by ring) (fun t ht ↦ by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans ht).le, one_mul,
        Real.rpow_neg_one])

/-- Sharpness witness for `c₀ = 0`: shifting `F t = 1 + log t + t⁻¹` yields `c₀ = 1 ≠ 0` and
`mellinConstantTerm (truncMellin F') = -1 ≠ -2 = -F 1`. -/
theorem exists_nonzero_const_term_shift :
    ∃ (F F' : ℝ → ℂ), (∀ t ∈ Ici (1 : ℝ), HasDerivAt F (F' t) t) ∧
      mellinConstantTerm (truncMellin F') ≠ -F 1 :=
  ⟨fun t : ℝ ↦ (1 : ℂ) + ((Real.log t : ℂ) + (t : ℂ)⁻¹),
    fun t : ℝ ↦ (t : ℂ)⁻¹ - ((t : ℂ) ^ 2)⁻¹,
    fun t ht ↦ by simpa using (hasDerivAt_const t (1 : ℂ)).fun_add (hasDerivAt_log_add_inv ht),
    by rw [mellinConstantTerm_truncMellin_deriv_log_add_inv]; norm_num [Real.log_one]⟩

end Witnesses

end MeasureTheory
