module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.PSeries

/-!
# Local Glivenko–Cantelli Functionals on Product Bernoulli Sequences

Combinatorial and analytic foundations for the local Glivenko–Cantelli (LGC) functionals $S(p)$
and $T(p)$ of Cohen–Kontorovich and Blanchard–Jaffe–Kontorovich on parameter sequences
$p : \mathbb{N} \to [0, 1]$ (`unitInterval`). We use $0$-based indexing $j \in \mathbb{N}$, so
$\log(j + 2)$ matches $\log(j' + 1)$ under $1$-based indexing $j' = j + 1 \ge 1$. To guard against
Mathlib's totalized `Real.log 0 = 0`, `lgcTermT` carries an explicit zero-guard at
`foldedProb (p j) = 0` and takes values in $\mathbb{R}_{\ge 0} \cup \{\infty\}$ (`ℝ≥0∞`).

## Main declarations

- `PaperLib.ProbabilityTheory.halfUnit`, `PaperLib.ProbabilityTheory.foldedProb`,
  `PaperLib.ProbabilityTheory.signOfBool`, `PaperLib.ProbabilityTheory.bernoulliReflection`:
  midpoint $1/2$, folding $\dot{x} = \min\{x, 1 - x\}$, Boolean signs, and coordinatewise
  reflection about $1/2$.
- `PaperLib.ProbabilityTheory.lgcTermT`, `PaperLib.ProbabilityTheory.lgcTermS`,
  `PaperLib.ProbabilityTheory.lgcOrdT`, `PaperLib.ProbabilityTheory.lgcOrdS`,
  `PaperLib.ProbabilityTheory.lgcT`, `PaperLib.ProbabilityTheory.lgcS`: ordered and
  permutation-invariant extended nonnegative LGC functionals.
- `PaperLib.ProbabilityTheory.IsInDotLGC`, `PaperLib.ProbabilityTheory.lgcClassST`: reflected LGC
  class $\dot{\mathcal{L}} = \{p : T(p) < \infty\}$ and sublevel classes
  $\mathcal{P}_{s, t} = \{p : S(p) \le s \land T(p) \le t\}$.
- `PaperLib.ProbabilityTheory.lgcS_le_exp_neg_one_mul_lgcT`,
  `PaperLib.ProbabilityTheory.lgcS_le_lgcT`,
  `PaperLib.ProbabilityTheory.lgcT_eq_lgcOrdT_of_antitone`,
  `PaperLib.ProbabilityTheory.lgcS_eq_lgcOrdS_of_antitone`: universal comparison
  $S(p) \le e^{-1} T(p)$ and coincidence on antitone folded sequences.
- `PaperLib.ProbabilityTheory.lgcStepProfile`, `PaperLib.ProbabilityTheory.lgcBumpProfile`,
  `PaperLib.ProbabilityTheory.lgcS_lgcStepProfile`,
  `PaperLib.ProbabilityTheory.lgcT_lgcStepProfile`,
  `PaperLib.ProbabilityTheory.lgcS_lgcBumpProfile`,
  `PaperLib.ProbabilityTheory.lgcT_lgcBumpProfile`: exact evaluations on step and
  single-coordinate bump profiles.
- `PaperLib.ProbabilityTheory.isInDotLGC_iff_exists_summable_foldedProb_pow`,
  `PaperLib.ProbabilityTheory.tendsto_foldedProb_zero_of_isInDotLGC`,
  `PaperLib.ProbabilityTheory.not_summable_foldedProb_pow_of_lgcT_eq_top`,
  `PaperLib.ProbabilityTheory.tsum_ofReal_foldedProb_pow_eq_top_of_lgcT_eq_top`: Cohen–Kontorovich
  power-series characterization $T(p) < \infty \iff \exists m \ge 1, \sum_j \dot{p}_j^m < \infty$.
- `PaperLib.ProbabilityTheory.geometricHalfProfile`,
  `PaperLib.ProbabilityTheory.lgcT_geometricHalfProfile`,
  `PaperLib.ProbabilityTheory.isInDotLGC_geometricHalfProfile`,
  `PaperLib.ProbabilityTheory.lgcT_const_of_mem_Ioo`,
  `PaperLib.ProbabilityTheory.not_isInDotLGC_const_half`: positive and negative witnesses.
-/

public section
noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Folding & Reflection on `unitInterval` -/

/-- The midpoint $1 / 2$ as an element of `unitInterval`. -/
def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp, grind =] theorem coe_halfUnit : (halfUnit : ℝ) = 1 / 2 := by rfl

@[simp, grind =] theorem symm_halfUnit : unitInterval.symm halfUnit = halfUnit := by
  ext; simp [unitInterval.coe_symm_eq]; norm_num

/-- Folding map $\dot{x} = \min\{x, 1 - x\}$ on `unitInterval`. -/
def foldedProb (x : unitInterval) : unitInterval := min x (unitInterval.symm x)

lemma foldedProb_def (x : unitInterval) : foldedProb x = min x (unitInterval.symm x) := by rfl

@[simp, grind =] theorem foldedProb_zero : foldedProb 0 = 0 := by simp [foldedProb_def]

@[simp, grind =] theorem foldedProb_one : foldedProb 1 = 0 := by simp [foldedProb_def]

@[simp, grind =] theorem foldedProb_halfUnit : foldedProb halfUnit = halfUnit := by
  simp [foldedProb_def]

@[simp, grind =] theorem foldedProb_symm (x : unitInterval) :
    foldedProb (unitInterval.symm x) = foldedProb x := by
  rw [foldedProb_def, foldedProb_def, unitInterval.symm_symm, min_comm]

theorem foldedProb_le_left (x : unitInterval) : foldedProb x ≤ x := min_le_left _ _

theorem foldedProb_le_symm (x : unitInterval) : foldedProb x ≤ unitInterval.symm x :=
  min_le_right _ _

theorem foldedProb_coe_eq_min (x : unitInterval) :
    (foldedProb x : ℝ) = min (x : ℝ) (1 - (x : ℝ)) := by rfl

theorem foldedProb_le_half (x : unitInterval) : (foldedProb x : ℝ) ≤ 1 / 2 := by
  rw [foldedProb_coe_eq_min]
  rcases le_total (x : ℝ) (1 / 2) with hx | hx
  · exact (min_le_left _ _).trans hx
  · exact (min_le_right _ _).trans (by linarith)

theorem foldedProb_of_le_half {x : unitInterval} (hx : (x : ℝ) ≤ 1 / 2) : foldedProb x = x := by
  ext; rw [foldedProb_coe_eq_min]; exact min_eq_left (by linarith)

theorem foldedProb_of_half_le {x : unitInterval} (hx : 1 / 2 ≤ (x : ℝ)) :
    foldedProb x = unitInterval.symm x := by
  ext; rw [foldedProb_coe_eq_min, unitInterval.coe_symm_eq]; exact min_eq_right (by linarith)

@[simp, grind =] theorem foldedProb_foldedProb (x : unitInterval) :
    foldedProb (foldedProb x) = foldedProb x := foldedProb_of_le_half (foldedProb_le_half x)

theorem foldedProb_eq_zero_iff (x : unitInterval) : foldedProb x = 0 ↔ x = 0 ∨ x = 1 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  have hval : min (x : ℝ) (1 - (x : ℝ)) = 0 := congrArg Subtype.val h
  rw [min_eq_iff] at hval
  rcases hval with ⟨hx, _⟩ | ⟨hx, _⟩
  · exact Or.inl (Subtype.ext hx)
  · exact Or.inr (Subtype.ext (show (x : ℝ) = 1 by linarith))

theorem foldedProb_pos_iff (x : unitInterval) :
    0 < (foldedProb x : ℝ) ↔ 0 < (x : ℝ) ∧ (x : ℝ) < 1 := by
  rw [foldedProb_coe_eq_min, lt_min_iff, sub_pos]

theorem foldedProb_lt_one (x : unitInterval) : (foldedProb x : ℝ) < 1 :=
  (foldedProb_le_half x).trans_lt (by norm_num)

private lemma foldedProb_pos_of_ne_zero {x : unitInterval} (hx : foldedProb x ≠ 0) :
    0 < (foldedProb x : ℝ) := lt_of_le_of_ne (foldedProb x).2.1 fun h0 ↦ hx (Subtype.ext h0.symm)

private lemma log_two_le_neg_log_foldedProb {x : unitInterval} (hx : 0 < (foldedProb x : ℝ)) :
    Real.log 2 ≤ -Real.log (foldedProb x : ℝ) := by
  have hlog := Real.log_le_log hx (by simpa [one_div] using foldedProb_le_half x)
  rw [Real.log_inv] at hlog; linarith

private lemma neg_log_foldedProb_pos {x : unitInterval} (hx : 0 < (foldedProb x : ℝ)) :
    0 < -Real.log (foldedProb x : ℝ) :=
  (Real.log_pos (by norm_num)).trans_le (log_two_le_neg_log_foldedProb hx)

private lemma log_add_two_pos (j : ℕ) : 0 < Real.log ((j : ℝ) + 2) :=
  Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])

/-- Maps a Boolean flag to its Rademacher sign in $\{-1, 1\} \subset \mathbb{R}$. -/
def signOfBool (b : Bool) : ℝ := if b then 1 else -1

lemma signOfBool_def (b : Bool) : signOfBool b = if b then 1 else -1 := by rfl

@[simp, grind =] theorem signOfBool_true : signOfBool true = 1 := by rfl

@[simp, grind =] theorem signOfBool_false : signOfBool false = -1 := by rfl

theorem signOfBool_eq_neg_one_or_one (b : Bool) : signOfBool b = -1 ∨ signOfBool b = 1 := by
  cases b <;> simp

@[simp, grind =] theorem sq_signOfBool (b : Bool) : signOfBool b ^ 2 = 1 := by cases b <;> norm_num

@[simp, grind =] theorem abs_signOfBool (b : Bool) : |signOfBool b| = 1 := by cases b <;> norm_num

/-- Coordinatewise reflection of $p : \mathbb{N} \to [0, 1]$ about $1 / 2$ controlled by a Boolean
sign sequence $s : \mathbb{N} \to \mathrm{Bool}$ (`true` keeps $p_j$, `false` sends $p_j$ to
$1 - p_j$). -/
def bernoulliReflection (s : ℕ → Bool) (p : ℕ → unitInterval) : ℕ → unitInterval :=
  fun j ↦ if s j then p j else unitInterval.symm (p j)

section Reflection
variable (s : ℕ → Bool) (p : ℕ → unitInterval) (j : ℕ)
lemma bernoulliReflection_def :
    bernoulliReflection s p = fun j ↦ if s j then p j else unitInterval.symm (p j) := by rfl

@[grind =] theorem bernoulliReflection_apply :
    bernoulliReflection s p j = if s j then p j else unitInterval.symm (p j) := by rfl

@[simp, grind =] theorem bernoulliReflection_apply_true {s : ℕ → Bool} {j : ℕ} (h : s j = true) :
    bernoulliReflection s p j = p j := by simp [bernoulliReflection_apply, h]

@[simp, grind =] theorem bernoulliReflection_apply_false {s : ℕ → Bool} {j : ℕ} (h : s j = false) :
    bernoulliReflection s p j = unitInterval.symm (p j) := by simp [bernoulliReflection_apply, h]

theorem bernoulliReflection_coe_eq :
    (bernoulliReflection s p j : ℝ) = 1 / 2 + signOfBool (s j) * ((p j : ℝ) - 1 / 2) := by
  cases hs : s j
  · simp [hs, unitInterval.coe_symm_eq]; ring
  · simp [hs]

@[simp, grind =] theorem bernoulliReflection_const_true :
    bernoulliReflection (fun _ ↦ true) p = p := by ext i; simp

theorem bernoulliReflection_const_false :
    bernoulliReflection (fun _ ↦ false) p = fun i ↦ unitInterval.symm (p i) := by ext i; simp

@[simp, grind =] theorem bernoulliReflection_bernoulliReflection :
    bernoulliReflection s (bernoulliReflection s p) = p := by
  funext i; cases hs : s i <;> simp [hs]

theorem bernoulliReflection_comp_xor (s₁ s₂ : ℕ → Bool) (p : ℕ → unitInterval) :
    bernoulliReflection s₁ (bernoulliReflection s₂ p) =
      bernoulliReflection (fun i ↦ !(xor (s₁ i) (s₂ i))) p := by
  funext i; cases hs₁ : s₁ i <;> cases hs₂ : s₂ i <;> simp [hs₁, hs₂]

@[simp, grind =] theorem foldedProb_bernoulliReflection :
    foldedProb (bernoulliReflection s p j) = foldedProb (p j) := by cases hs : s j <;> simp [hs]

@[grind =] theorem abs_half_sub_bernoulliReflection :
    |1 / 2 - (bernoulliReflection s p j : ℝ)| = |1 / 2 - (p j : ℝ)| := by
  cases hs : s j
  · simp only [hs, bernoulliReflection_apply_false, unitInterval.coe_symm_eq]
    rw [show 1 / 2 - (1 - (p j : ℝ)) = -(1 / 2 - (p j : ℝ)) by ring, abs_neg]
  · simp [hs]
end Reflection

/-! ### Extended-Nonnegative LGC Functionals -/

section Functionals
variable (s : ℕ → Bool) (p : ℕ → unitInterval)

/-- The $j$-th summand $\log(j + 2) / (-\log \dot{p}_j)$ of $T(p)$, guarded explicitly by $0$
when $\dot{p}_j = 0$ (i.e., $p_j \in \{0, 1\}$). -/
def lgcTermT (j : ℕ) : ℝ≥0∞ :=
  if foldedProb (p j) = 0 then 0
  else ENNReal.ofReal (Real.log ((j : ℝ) + 2) / (-Real.log (foldedProb (p j) : ℝ)))

lemma lgcTermT_def (j : ℕ) :
    lgcTermT p j = if foldedProb (p j) = 0 then 0
      else ENNReal.ofReal (Real.log ((j : ℝ) + 2) / (-Real.log (foldedProb (p j) : ℝ))) := by rfl

@[simp, grind =] theorem lgcTermT_of_foldedProb_eq_zero {p : ℕ → unitInterval} {j : ℕ}
    (h : foldedProb (p j) = 0) : lgcTermT p j = 0 := by simp [lgcTermT_def, h]

theorem lgcTermT_of_foldedProb_pos {p : ℕ → unitInterval} {j : ℕ}
    (h : 0 < (foldedProb (p j) : ℝ)) :
    lgcTermT p j =
      ENNReal.ofReal (Real.log ((j : ℝ) + 2) / (-Real.log (foldedProb (p j) : ℝ))) := by
  have hne : foldedProb (p j) ≠ 0 := fun h0 ↦ lt_irrefl 0 (h0 ▸ h)
  simp [lgcTermT_def, hne]

theorem lgcTermT_ne_top (j : ℕ) : lgcTermT p j ≠ ⊤ := by
  by_cases h : foldedProb (p j) = 0 <;> simp [lgcTermT_def, h]

theorem lgcTermT_mono_val {p q : ℕ → unitInterval} {j : ℕ}
    (h : foldedProb (p j) ≤ foldedProb (q j)) : lgcTermT p j ≤ lgcTermT q j := by
  by_cases hp : foldedProb (p j) = 0
  · simp [hp]
  · have hp_pos := foldedProb_pos_of_ne_zero hp
    have hq_pos : 0 < (foldedProb (q j) : ℝ) := lt_of_lt_of_le hp_pos h
    rw [lgcTermT_of_foldedProb_pos hp_pos, lgcTermT_of_foldedProb_pos hq_pos]
    exact ENNReal.ofReal_le_ofReal <| div_le_div_of_nonneg_left (log_add_two_pos j).le
      (neg_log_foldedProb_pos hq_pos) (neg_le_neg (Real.log_le_log hp_pos h))

theorem lgcTermT_mono_index {i j : ℕ} (hij : i ≤ j) :
    lgcTermT p i ≤ lgcTermT (fun _ ↦ p i) j := by
  by_cases hp : foldedProb (p i) = 0
  · simp [hp]
  · have hp_pos := foldedProb_pos_of_ne_zero hp
    rw [lgcTermT_of_foldedProb_pos hp_pos,
      lgcTermT_of_foldedProb_pos (p := fun _ ↦ p i) (j := j) hp_pos]
    exact ENNReal.ofReal_le_ofReal <| div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by gcongr)) (neg_log_foldedProb_pos hp_pos).le

theorem lgcTermT_congr_foldedProb {p q : ℕ → unitInterval} {j : ℕ}
    (h : foldedProb (p j) = foldedProb (q j)) : lgcTermT p j = lgcTermT q j := by
  simp [lgcTermT_def, h]

@[simp, grind =] theorem lgcTermT_bernoulliReflection (j : ℕ) :
    lgcTermT (bernoulliReflection s p) j = lgcTermT p j :=
  lgcTermT_congr_foldedProb (foldedProb_bernoulliReflection s p j)

@[simp, grind =] theorem lgcTermT_foldedProb (j : ℕ) :
    lgcTermT (foldedProb ∘ p) j = lgcTermT p j :=
  lgcTermT_congr_foldedProb (foldedProb_foldedProb (p j))

/-- The $j$-th summand $\dot{p}_j \log(j + 2)$ of $S(p)$ in $\mathbb{R}_{\ge 0} \cup \{\infty\}$. -/
def lgcTermS (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((foldedProb (p j) : ℝ) * Real.log ((j : ℝ) + 2))

lemma lgcTermS_def (j : ℕ) :
    lgcTermS p j = ENNReal.ofReal ((foldedProb (p j) : ℝ) * Real.log ((j : ℝ) + 2)) := by rfl

@[simp, grind =] theorem lgcTermS_of_foldedProb_eq_zero {p : ℕ → unitInterval} {j : ℕ}
    (h : foldedProb (p j) = 0) : lgcTermS p j = 0 := by simp [lgcTermS_def, h]

theorem lgcTermS_ne_top (j : ℕ) : lgcTermS p j ≠ ⊤ := ENNReal.ofReal_ne_top

theorem lgcTermS_mono_val {p q : ℕ → unitInterval} {j : ℕ}
    (h : foldedProb (p j) ≤ foldedProb (q j)) : lgcTermS p j ≤ lgcTermS q j :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (log_add_two_pos j).le)

theorem lgcTermS_mono_index {i j : ℕ} (hij : i ≤ j) :
    lgcTermS p i ≤ lgcTermS (fun _ ↦ p i) j :=
  ENNReal.ofReal_le_ofReal <|
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by gcongr)) (foldedProb (p i)).2.1

theorem lgcTermS_congr_foldedProb {p q : ℕ → unitInterval} {j : ℕ}
    (h : foldedProb (p j) = foldedProb (q j)) : lgcTermS p j = lgcTermS q j := by
  simp [lgcTermS_def, h]

@[simp, grind =] theorem lgcTermS_bernoulliReflection (j : ℕ) :
    lgcTermS (bernoulliReflection s p) j = lgcTermS p j :=
  lgcTermS_congr_foldedProb (foldedProb_bernoulliReflection s p j)

@[simp, grind =] theorem lgcTermS_foldedProb (j : ℕ) :
    lgcTermS (foldedProb ∘ p) j = lgcTermS p j :=
  lgcTermS_congr_foldedProb (foldedProb_foldedProb (p j))

/-- The ordered LGC functional $\sup_{j \in \mathbb{N}} \mathrm{lgcTermT}(p, j)$. -/
def lgcOrdT : ℝ≥0∞ := ⨆ j : ℕ, lgcTermT p j

lemma lgcOrdT_def : lgcOrdT p = ⨆ j : ℕ, lgcTermT p j := by rfl

theorem le_lgcOrdT (j : ℕ) : lgcTermT p j ≤ lgcOrdT p := le_iSup (lgcTermT p) j

theorem lgcOrdT_le_iff {p : ℕ → unitInterval} {c : ℝ≥0∞} :
    lgcOrdT p ≤ c ↔ ∀ j : ℕ, lgcTermT p j ≤ c := iSup_le_iff

theorem lgcOrdT_congr_foldedProb {p q : ℕ → unitInterval}
    (h : ∀ j, foldedProb (p j) = foldedProb (q j)) : lgcOrdT p = lgcOrdT q :=
  iSup_congr fun j ↦ lgcTermT_congr_foldedProb (h j)

@[simp, grind =] theorem lgcOrdT_bernoulliReflection :
    lgcOrdT (bernoulliReflection s p) = lgcOrdT p :=
  lgcOrdT_congr_foldedProb (foldedProb_bernoulliReflection s p)

@[simp, grind =] theorem lgcOrdT_foldedProb : lgcOrdT (foldedProb ∘ p) = lgcOrdT p :=
  lgcOrdT_congr_foldedProb fun j ↦ foldedProb_foldedProb (p j)

/-- The ordered LGC functional $\sup_{j \in \mathbb{N}} \mathrm{lgcTermS}(p, j)$. -/
def lgcOrdS : ℝ≥0∞ := ⨆ j : ℕ, lgcTermS p j

lemma lgcOrdS_def : lgcOrdS p = ⨆ j : ℕ, lgcTermS p j := by rfl

theorem le_lgcOrdS (j : ℕ) : lgcTermS p j ≤ lgcOrdS p := le_iSup (lgcTermS p) j

theorem lgcOrdS_le_iff {p : ℕ → unitInterval} {c : ℝ≥0∞} :
    lgcOrdS p ≤ c ↔ ∀ j : ℕ, lgcTermS p j ≤ c := iSup_le_iff

theorem lgcOrdS_congr_foldedProb {p q : ℕ → unitInterval}
    (h : ∀ j, foldedProb (p j) = foldedProb (q j)) : lgcOrdS p = lgcOrdS q :=
  iSup_congr fun j ↦ lgcTermS_congr_foldedProb (h j)

@[simp, grind =] theorem lgcOrdS_bernoulliReflection :
    lgcOrdS (bernoulliReflection s p) = lgcOrdS p :=
  lgcOrdS_congr_foldedProb (foldedProb_bernoulliReflection s p)

@[simp, grind =] theorem lgcOrdS_foldedProb : lgcOrdS (foldedProb ∘ p) = lgcOrdS p :=
  lgcOrdS_congr_foldedProb fun j ↦ foldedProb_foldedProb (p j)

/-- Permutation-invariant LGC functional
$T(p) = \inf_{\sigma} \sup_j \log(j + 2) / (-\log \dot{p}_{\sigma(j)})$. -/
def lgcT : ℝ≥0∞ := ⨅ σ : Equiv.Perm ℕ, lgcOrdT (p ∘ σ)

lemma lgcT_def : lgcT p = ⨅ σ : Equiv.Perm ℕ, lgcOrdT (p ∘ σ) := by rfl

theorem lgcT_le_lgcOrdT : lgcT p ≤ lgcOrdT p := iInf_le (fun σ : Equiv.Perm ℕ ↦ lgcOrdT (p ∘ σ)) 1

@[simp, grind =] theorem lgcT_comp_perm (τ : Equiv.Perm ℕ) : lgcT (p ∘ τ) = lgcT p :=
  Equiv.iInf_comp (g := fun σ : Equiv.Perm ℕ ↦ lgcOrdT (p ∘ σ)) (Equiv.mulLeft τ)

theorem lgcT_congr_foldedProb {p q : ℕ → unitInterval}
    (h : ∀ j, foldedProb (p j) = foldedProb (q j)) : lgcT p = lgcT q :=
  iInf_congr fun σ ↦ lgcOrdT_congr_foldedProb fun j ↦ h (σ j)

@[simp, grind =] theorem lgcT_bernoulliReflection :
    lgcT (bernoulliReflection s p) = lgcT p :=
  lgcT_congr_foldedProb (foldedProb_bernoulliReflection s p)

@[simp, grind =] theorem lgcT_foldedProb : lgcT (foldedProb ∘ p) = lgcT p :=
  lgcT_congr_foldedProb fun j ↦ foldedProb_foldedProb (p j)

/-- Permutation-invariant LGC functional
$S(p) = \inf_{\sigma} \sup_j \dot{p}_{\sigma(j)} \log(j + 2)$. -/
def lgcS : ℝ≥0∞ := ⨅ σ : Equiv.Perm ℕ, lgcOrdS (p ∘ σ)

lemma lgcS_def : lgcS p = ⨅ σ : Equiv.Perm ℕ, lgcOrdS (p ∘ σ) := by rfl

theorem lgcS_le_lgcOrdS : lgcS p ≤ lgcOrdS p := iInf_le (fun σ : Equiv.Perm ℕ ↦ lgcOrdS (p ∘ σ)) 1

@[simp, grind =] theorem lgcS_comp_perm (τ : Equiv.Perm ℕ) : lgcS (p ∘ τ) = lgcS p :=
  Equiv.iInf_comp (g := fun σ : Equiv.Perm ℕ ↦ lgcOrdS (p ∘ σ)) (Equiv.mulLeft τ)

theorem lgcS_congr_foldedProb {p q : ℕ → unitInterval}
    (h : ∀ j, foldedProb (p j) = foldedProb (q j)) : lgcS p = lgcS q :=
  iInf_congr fun σ ↦ lgcOrdS_congr_foldedProb fun j ↦ h (σ j)

@[simp, grind =] theorem lgcS_bernoulliReflection :
    lgcS (bernoulliReflection s p) = lgcS p :=
  lgcS_congr_foldedProb (foldedProb_bernoulliReflection s p)

@[simp, grind =] theorem lgcS_foldedProb : lgcS (foldedProb ∘ p) = lgcS p :=
  lgcS_congr_foldedProb fun j ↦ foldedProb_foldedProb (p j)

end Functionals

/-! ### LGC Class Predicates -/

/-- Reflected local Glivenko–Cantelli class $\dot{\mathcal{L}} = \{p : T(p) < \infty\}$. -/
def IsInDotLGC (p : ℕ → unitInterval) : Prop := lgcT p < ⊤

theorem isInDotLGC_iff (p : ℕ → unitInterval) : IsInDotLGC p ↔ lgcT p < ⊤ := Iff.rfl

@[simp, grind =] theorem isInDotLGC_comp_perm_iff (p : ℕ → unitInterval) (τ : Equiv.Perm ℕ) :
    IsInDotLGC (p ∘ τ) ↔ IsInDotLGC p := by rw [isInDotLGC_iff, isInDotLGC_iff, lgcT_comp_perm]

@[simp, grind =] theorem isInDotLGC_bernoulliReflection_iff (s : ℕ → Bool)
    (p : ℕ → unitInterval) : IsInDotLGC (bernoulliReflection s p) ↔ IsInDotLGC p := by
  rw [isInDotLGC_iff, isInDotLGC_iff, lgcT_bernoulliReflection]

@[simp, grind =] theorem isInDotLGC_foldedProb_iff (p : ℕ → unitInterval) :
    IsInDotLGC (foldedProb ∘ p) ↔ IsInDotLGC p := by
  rw [isInDotLGC_iff, isInDotLGC_iff, lgcT_foldedProb]

/-- The two-parameter sublevel class $\mathcal{P}_{s, t} = \{p : S(p) \le s \land T(p) \le t\}$. -/
def lgcClassST (s t : ℝ≥0∞) : Set (ℕ → unitInterval) := {p | lgcS p ≤ s ∧ lgcT p ≤ t}

@[simp, grind =] theorem mem_lgcClassST_iff {s t : ℝ≥0∞} {p : ℕ → unitInterval} :
    p ∈ lgcClassST s t ↔ lgcS p ≤ s ∧ lgcT p ≤ t := Iff.rfl

theorem lgcClassST_mono {s₁ s₂ t₁ t₂ : ℝ≥0∞} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    lgcClassST s₁ t₁ ⊆ lgcClassST s₂ t₂ := fun _ ⟨hS, hT⟩ ↦ ⟨hS.trans hs, hT.trans ht⟩

theorem mem_lgcClassST_comp_perm_iff {s t : ℝ≥0∞} (p : ℕ → unitInterval) (τ : Equiv.Perm ℕ) :
    p ∘ τ ∈ lgcClassST s t ↔ p ∈ lgcClassST s t := by simp

theorem mem_lgcClassST_bernoulliReflection_iff {s t : ℝ≥0∞} (b : ℕ → Bool)
    (p : ℕ → unitInterval) : bernoulliReflection b p ∈ lgcClassST s t ↔ p ∈ lgcClassST s t := by
  simp

theorem lgcClassST_subset_isInDotLGC {s t : ℝ≥0∞} (ht : t < ⊤) :
    lgcClassST s t ⊆ {p | IsInDotLGC p} := fun _ hp ↦ lt_of_le_of_lt hp.2 ht

/-! ### Fundamental Comparison & Monotone Coincidence -/

private lemma mul_neg_log_le_exp_neg_one {x : ℝ} (hx : 0 < x) :
    x * (-Real.log x) ≤ Real.exp (-1) := by
  have h1 : Real.log (1 / (Real.exp 1 * x)) ≤ 1 / (Real.exp 1 * x) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (1 / (Real.exp 1 * x)) = -1 - Real.log x := by
    rw [one_div, Real.log_inv, Real.log_mul (Real.exp_ne_zero 1) hx.ne', Real.log_exp]; ring
  rw [h2] at h1
  have h3 : -Real.log x ≤ 1 / (Real.exp 1 * x) := by linarith
  refine (mul_le_mul_of_nonneg_left h3 hx.le).trans_eq ?_
  rw [Real.exp_neg]; field_simp [hx.ne', Real.exp_ne_zero 1]

/-- Universal pointwise comparison $\mathrm{lgcTermS}(p, j) \le e^{-1} \mathrm{lgcTermT}(p, j)$. -/
theorem lgcTermS_le_exp_neg_one_mul_lgcTermT (p : ℕ → unitInterval) (j : ℕ) :
    lgcTermS p j ≤ ENNReal.ofReal (Real.exp (-1)) * lgcTermT p j := by
  by_cases hp : foldedProb (p j) = 0
  · simp [hp]
  · have hx := foldedProb_pos_of_ne_zero hp
    have hnl := neg_log_foldedProb_pos hx
    rw [lgcTermS_def, lgcTermT_of_foldedProb_pos hx, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [show (foldedProb (p j) : ℝ) * Real.log ((j : ℝ) + 2) =
      ((foldedProb (p j) : ℝ) * (-Real.log (foldedProb (p j) : ℝ))) *
        (Real.log ((j : ℝ) + 2) / (-Real.log (foldedProb (p j) : ℝ))) by
      rw [mul_assoc, mul_div_cancel₀ _ hnl.ne']]
    exact mul_le_mul_of_nonneg_right (mul_neg_log_le_exp_neg_one hx)
      (div_nonneg (log_add_two_pos j).le hnl.le)

/-- Universal ordered comparison $\mathrm{lgcOrdS}(p) \le e^{-1} \mathrm{lgcOrdT}(p)$. -/
theorem lgcOrdS_le_exp_neg_one_mul_lgcOrdT (p : ℕ → unitInterval) :
    lgcOrdS p ≤ ENNReal.ofReal (Real.exp (-1)) * lgcOrdT p :=
  lgcOrdS_le_iff.mpr fun j ↦
    (lgcTermS_le_exp_neg_one_mul_lgcTermT p j).trans (mul_le_mul_right (le_lgcOrdT p j) _)

/-- Universal comparison $S(p) \le e^{-1} T(p)$ for all $p : \mathbb{N} \to [0, 1]$. -/
theorem lgcS_le_exp_neg_one_mul_lgcT (p : ℕ → unitInterval) :
    lgcS p ≤ ENNReal.ofReal (Real.exp (-1)) * lgcT p := by
  have hc0 : ENNReal.ofReal (Real.exp (-1)) ≠ 0 := by
    simpa [ENNReal.ofReal_eq_zero] using (Real.exp_pos (-1 : ℝ))
  have hcT : ENNReal.ofReal (Real.exp (-1)) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [mul_comm, ← ENNReal.div_le_iff hc0 hcT, lgcT_def, le_iInf_iff]
  intro σ; rw [ENNReal.div_le_iff hc0 hcT, mul_comm]
  exact (iInf_le (fun τ : Equiv.Perm ℕ ↦ lgcOrdS (p ∘ τ)) σ).trans
    (lgcOrdS_le_exp_neg_one_mul_lgcOrdT (p ∘ σ))

/-- Universal comparison $S(p) \le T(p)$ for all $p : \mathbb{N} \to [0, 1]$. -/
theorem lgcS_le_lgcT (p : ℕ → unitInterval) : lgcS p ≤ lgcT p := by
  have h1 : ENNReal.ofReal (Real.exp (-1)) ≤ 1 :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by norm_num))
  exact (lgcS_le_exp_neg_one_mul_lgcT p).trans ((mul_le_mul_left h1 _).trans_eq (one_mul _))

/-- Whenever $e^{-1} t \le s$, the $S(p) \le s$ constraint in $\mathcal{P}_{s, t}$ is redundant. -/
theorem lgcClassST_eq_of_exp_neg_one_mul_le {s t : ℝ≥0∞}
    (h : ENNReal.ofReal (Real.exp (-1)) * t ≤ s) : lgcClassST s t = {p | lgcT p ≤ t} := by
  ext p; simp only [mem_lgcClassST_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  exact fun hT ↦ (lgcS_le_exp_neg_one_mul_lgcT p).trans ((mul_le_mul_right hT _).trans h)

private lemma exists_le_and_perm_apply_le (σ : Equiv.Perm ℕ) (j : ℕ) :
    ∃ k : ℕ, j ≤ k ∧ σ k ≤ j := by
  by_contra h; push Not at h
  have hsub : (Finset.range (j + 1)).image σ.symm ⊆ Finset.range j := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi ⊢; by_contra hkj
    have hgt := h (σ.symm i) (not_lt.mp hkj); rw [σ.apply_symm_apply] at hgt; omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ σ.symm.injective, Finset.card_range,
    Finset.card_range] at hcard; omega

/-- For sequences whose folded values are non-increasing, $T(p) = \mathrm{lgcOrdT}(p)$. -/
theorem lgcT_eq_lgcOrdT_of_antitone {p : ℕ → unitInterval}
    (hanti : Antitone (fun j ↦ (foldedProb (p j) : ℝ))) : lgcT p = lgcOrdT p := by
  refine le_antisymm (lgcT_le_lgcOrdT p) (le_iInf fun σ ↦ lgcOrdT_le_iff.mpr fun j ↦ ?_)
  obtain ⟨k, hjk, hσk⟩ := exists_le_and_perm_apply_le σ j
  have hval : foldedProb ((fun _ ↦ p j) k) ≤ foldedProb ((p ∘ σ) k) := hanti hσk
  exact (lgcTermT_mono_index p hjk).trans <| (lgcTermT_mono_val hval).trans (le_lgcOrdT (p ∘ σ) k)

/-- For sequences whose folded values are non-increasing, $S(p) = \mathrm{lgcOrdS}(p)$. -/
theorem lgcS_eq_lgcOrdS_of_antitone {p : ℕ → unitInterval}
    (hanti : Antitone (fun j ↦ (foldedProb (p j) : ℝ))) : lgcS p = lgcOrdS p := by
  refine le_antisymm (lgcS_le_lgcOrdS p) (le_iInf fun σ ↦ lgcOrdS_le_iff.mpr fun j ↦ ?_)
  obtain ⟨k, hjk, hσk⟩ := exists_le_and_perm_apply_le σ j
  have hval : foldedProb ((fun _ ↦ p j) k) ≤ foldedProb ((p ∘ σ) k) := hanti hσk
  exact (lgcTermS_mono_index p hjk).trans <| (lgcTermS_mono_val hval).trans (le_lgcOrdS (p ∘ σ) k)

/-! ### Step & Bump Profiles -/

private lemma log_add_two_le_log_add_one {j m : ℕ} (hj : j < m) :
    Real.log ((j : ℝ) + 2) ≤ Real.log ((m : ℝ) + 1) :=
  Real.log_le_log (by positivity) (by exact_mod_cast (by omega : j + 2 ≤ m + 1))

private lemma cast_pred_add_two {m : ℕ} (hm : 1 ≤ m) :
    ((m - 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 1 := by
  exact_mod_cast (show (m - 1 : ℕ) + 2 = m + 1 by omega)

/-- Step profile taking value $q$ on $\{0, \dots, m - 1\}$ and $0$ on $\{m, m + 1, \dots\}$. -/
def lgcStepProfile (m : ℕ) (q : unitInterval) : ℕ → unitInterval :=
  fun j ↦ if j < m then q else 0

lemma lgcStepProfile_def (m : ℕ) (q : unitInterval) :
    lgcStepProfile m q = fun j ↦ if j < m then q else 0 := by rfl

@[simp, grind =] theorem lgcStepProfile_apply (m : ℕ) (q : unitInterval) (j : ℕ) :
    lgcStepProfile m q j = if j < m then q else 0 := by rfl

@[simp, grind =] theorem lgcStepProfile_zero (q : unitInterval) :
    lgcStepProfile 0 q = fun _ ↦ 0 := by funext j; simp

private lemma antitone_foldedProb_lgcStepProfile (m : ℕ) (q : unitInterval) :
    Antitone (fun j ↦ (foldedProb (lgcStepProfile m q j) : ℝ)) := fun i j hij ↦ by
  by_cases hj : j < m
  · simp [lt_of_le_of_lt hij hj, hj]
  · have hval : lgcStepProfile m q j = 0 := by simp [hj]
    dsimp only; rw [hval, foldedProb_zero]; exact (foldedProb _).2.1

/-- Exact evaluation of $S$ on a nonempty step profile of length $m \ge 1$. -/
theorem lgcS_lgcStepProfile {m : ℕ} (hm : 1 ≤ m) (q : unitInterval) :
    lgcS (lgcStepProfile m q) =
      ENNReal.ofReal ((foldedProb q : ℝ) * Real.log ((m : ℝ) + 1)) := by
  rw [lgcS_eq_lgcOrdS_of_antitone (antitone_foldedProb_lgcStepProfile m q)]
  refine le_antisymm (lgcOrdS_le_iff.mpr fun j ↦ ?_) ?_
  · by_cases hj : j < m
    · have hval : lgcStepProfile m q j = q := by simp [hj]
      rw [lgcTermS_def, hval]
      exact ENNReal.ofReal_le_ofReal <|
        mul_le_mul_of_nonneg_left (log_add_two_le_log_add_one hj) (foldedProb q).2.1
    · rw [lgcTermS_of_foldedProb_eq_zero (by simp [hj])]; exact zero_le
  · simpa [lgcTermS_def, show m - 1 < m by omega, cast_pred_add_two hm] using
      le_lgcOrdS (lgcStepProfile m q) (m - 1)

/-- Exact evaluation of $T$ on a nonempty step profile of length $m \ge 1$ with $\dot{q} > 0$. -/
theorem lgcT_lgcStepProfile {m : ℕ} (hm : 1 ≤ m) {q : unitInterval}
    (hq : 0 < (foldedProb q : ℝ)) :
    lgcT (lgcStepProfile m q) =
      ENNReal.ofReal (Real.log ((m : ℝ) + 1) / (-Real.log (foldedProb q : ℝ))) := by
  rw [lgcT_eq_lgcOrdT_of_antitone (antitone_foldedProb_lgcStepProfile m q)]
  refine le_antisymm (lgcOrdT_le_iff.mpr fun j ↦ ?_) ?_
  · by_cases hj : j < m
    · have hval : lgcStepProfile m q j = q := by simp [hj]
      rw [lgcTermT_of_foldedProb_pos (by rwa [hval]), hval]
      exact ENNReal.ofReal_le_ofReal <|
        div_le_div_of_nonneg_right (log_add_two_le_log_add_one hj) (neg_log_foldedProb_pos hq).le
    · rw [lgcTermT_of_foldedProb_eq_zero (by simp [hj])]; exact zero_le
  · have hval : lgcStepProfile m q (m - 1) = q := by simp [show m - 1 < m by omega]
    have h := le_lgcOrdT (lgcStepProfile m q) (m - 1)
    rwa [lgcTermT_of_foldedProb_pos (by rwa [hval]), hval, cast_pred_add_two hm] at h

/-- Single-coordinate bump profile equal to $q'$ at $k$ (when $k < m$), $q$ on the remaining
indices in $\{0, \dots, m - 1\}$, and $0$ beyond $m$. -/
def lgcBumpProfile (m k : ℕ) (q q' : unitInterval) : ℕ → unitInterval :=
  fun j ↦ if j = k ∧ k < m then q' else if j < m then q else 0

lemma lgcBumpProfile_def (m k : ℕ) (q q' : unitInterval) :
    lgcBumpProfile m k q q' =
      fun j ↦ if j = k ∧ k < m then q' else if j < m then q else 0 := by rfl

@[simp, grind =] theorem lgcBumpProfile_apply (m k : ℕ) (q q' : unitInterval) (j : ℕ) :
    lgcBumpProfile m k q q' j =
      if j = k ∧ k < m then q' else if j < m then q else 0 := by rfl

@[simp, grind =] theorem lgcBumpProfile_self_eq_step (m : ℕ) (q q' : unitInterval) :
    lgcBumpProfile m m q q' = lgcStepProfile m q := by funext j; simp

/-- Swapping coordinates $0$ and $k$ ($k < m$) brings a bump profile into canonical form with the
bump at index $0$. -/
theorem lgcBumpProfile_comp_swap {m k : ℕ} (hk : k < m) (q q' : unitInterval) :
    lgcBumpProfile m k q q' ∘ Equiv.swap 0 k = lgcBumpProfile m 0 q q' := by
  funext j; simp only [Function.comp_apply, lgcBumpProfile_apply]
  by_cases hj0 : j = 0
  · subst hj0; simp [hk, show (0 : ℕ) < m by omega]
  · by_cases hjk : j = k
    · subst hjk; simp [hj0, hk, show (0 : ℕ) < m by omega, Ne.symm hj0]
    · rw [Equiv.swap_apply_of_ne_of_ne hj0 hjk]; simp [hj0, hjk]

private lemma antitone_foldedProb_lgcBumpProfile_zero {m : ℕ} {q q' : unitInterval}
    (hqq' : foldedProb q ≤ foldedProb q') :
    Antitone (fun j ↦ (foldedProb (lgcBumpProfile m 0 q q' j) : ℝ)) := fun i j hij ↦ by
  by_cases hj : j < m
  · have hi : i < m := lt_of_le_of_lt hij hj
    by_cases hj0 : j = 0
    · simp [show i = 0 by omega, hj0]
    · by_cases hi0 : i = 0
      · have h0 : lgcBumpProfile m 0 q q' 0 = q' := by simp [show (0 : ℕ) < m by omega]
        have hj' : lgcBumpProfile m 0 q q' j = q := by simp [hj0, hj]
        dsimp only; rw [hi0, h0, hj']; exact hqq'
      · simp [hi0, hi, hj0, hj]
  · have hval : lgcBumpProfile m 0 q q' j = 0 := by simp [hj, show ¬ (j = 0 ∧ 0 < m) by omega]
    dsimp only; rw [hval, foldedProb_zero]; exact (foldedProb _).2.1

/-- Exact evaluation of $S$ on a bump profile of length $m \ge 2$ with $k < m$ and
$\dot{q} \le \dot{q}'$. -/
theorem lgcS_lgcBumpProfile {m k : ℕ} (hm : 2 ≤ m) (hk : k < m) {q q' : unitInterval}
    (hqq' : foldedProb q ≤ foldedProb q') :
    lgcS (lgcBumpProfile m k q q') =
      max (ENNReal.ofReal ((foldedProb q : ℝ) * Real.log ((m : ℝ) + 1)))
        (ENNReal.ofReal ((foldedProb q' : ℝ) * Real.log 2)) := by
  rw [← lgcS_comp_perm _ (Equiv.swap 0 k), lgcBumpProfile_comp_swap hk,
    lgcS_eq_lgcOrdS_of_antitone (antitone_foldedProb_lgcBumpProfile_zero hqq')]
  refine le_antisymm (lgcOrdS_le_iff.mpr fun j ↦ ?_) (max_le ?_ ?_)
  · by_cases hj0 : j = 0
    · subst hj0; refine le_max_of_le_right ?_; simp [lgcTermS_def, show (0 : ℕ) < m by omega]
    · by_cases hjm : j < m
      · refine le_max_of_le_left ?_
        have hval : lgcBumpProfile m 0 q q' j = q := by simp [hj0, hjm]
        rw [lgcTermS_def, hval]
        exact ENNReal.ofReal_le_ofReal <|
          mul_le_mul_of_nonneg_left (log_add_two_le_log_add_one hjm) (foldedProb q).2.1
      · rw [lgcTermS_of_foldedProb_eq_zero (by simp [hj0, hjm])]; exact zero_le
  · simpa [lgcTermS_def, show m - 1 ≠ 0 by omega, show m - 1 < m by omega,
      cast_pred_add_two (m := m) (by omega)] using le_lgcOrdS (lgcBumpProfile m 0 q q') (m - 1)
  · simpa [lgcTermS_def, show (0 : ℕ) < m by omega] using le_lgcOrdS (lgcBumpProfile m 0 q q') 0

/-- Exact evaluation of $T$ on a bump profile of length $m \ge 2$ with $k < m$, $\dot{q} > 0$,
and $\dot{q} \le \dot{q}'$. -/
theorem lgcT_lgcBumpProfile {m k : ℕ} (hm : 2 ≤ m) (hk : k < m) {q q' : unitInterval}
    (hq : 0 < (foldedProb q : ℝ)) (hqq' : foldedProb q ≤ foldedProb q') :
    lgcT (lgcBumpProfile m k q q') =
      max (ENNReal.ofReal (Real.log ((m : ℝ) + 1) / (-Real.log (foldedProb q : ℝ))))
        (ENNReal.ofReal (Real.log 2 / (-Real.log (foldedProb q' : ℝ)))) := by
  have hq' : 0 < (foldedProb q' : ℝ) := lt_of_lt_of_le hq hqq'
  rw [← lgcT_comp_perm _ (Equiv.swap 0 k), lgcBumpProfile_comp_swap hk,
    lgcT_eq_lgcOrdT_of_antitone (antitone_foldedProb_lgcBumpProfile_zero hqq')]
  refine le_antisymm (lgcOrdT_le_iff.mpr fun j ↦ ?_) (max_le ?_ ?_)
  · by_cases hj0 : j = 0
    · subst hj0; refine le_max_of_le_right ?_
      have hval : lgcBumpProfile m 0 q q' 0 = q' := by simp [show (0 : ℕ) < m by omega]
      rw [lgcTermT_of_foldedProb_pos (by rwa [hval]), hval]; simp
    · by_cases hjm : j < m
      · refine le_max_of_le_left ?_
        have hval : lgcBumpProfile m 0 q q' j = q := by simp [hj0, hjm]
        rw [lgcTermT_of_foldedProb_pos (by rwa [hval]), hval]
        exact ENNReal.ofReal_le_ofReal <|
          div_le_div_of_nonneg_right (log_add_two_le_log_add_one hjm) (neg_log_foldedProb_pos hq).le
      · rw [lgcTermT_of_foldedProb_eq_zero (by simp [hj0, hjm])]; exact zero_le
  · have hval : lgcBumpProfile m 0 q q' (m - 1) = q := by
      simp [show m - 1 ≠ 0 by omega, show m - 1 < m by omega]
    have h := le_lgcOrdT (lgcBumpProfile m 0 q q') (m - 1)
    rwa [lgcTermT_of_foldedProb_pos (by rwa [hval]), hval, cast_pred_add_two (by omega)] at h
  · have hval : lgcBumpProfile m 0 q q' 0 = q' := by simp [show (0 : ℕ) < m by omega]
    have h := le_lgcOrdT (lgcBumpProfile m 0 q q') 0
    rw [lgcTermT_of_foldedProb_pos (by rwa [hval]), hval] at h; simpa using h

/-! ### Cohen–Kontorovich Power-Series Characterization -/

private lemma exists_summable_of_isInDotLGC {p : ℕ → unitInterval} (hp : IsInDotLGC p) :
    ∃ m : ℕ, 1 ≤ m ∧ Summable (fun j : ℕ ↦ (foldedProb (p j) : ℝ) ^ m) := by
  have hlt : ∃ σ : Equiv.Perm ℕ, lgcOrdT (p ∘ σ) < ⊤ := by
    by_contra h; push Not at h
    exact ((isInDotLGC_iff p).mp hp).ne <| by
      rw [lgcT_def, iInf_eq_top]; exact fun σ ↦ top_unique (h σ)
  obtain ⟨σ, hσ⟩ := hlt
  set C : ℝ := (lgcOrdT (p ∘ σ)).toReal
  set m : ℕ := max 1 ⌈2 * C⌉₊
  have hmC : 2 * C ≤ (m : ℝ) := (Nat.le_ceil (2 * C)).trans (by exact_mod_cast le_max_right 1 _)
  refine ⟨m, le_max_left _ _, (Equiv.summable_iff σ).mp ?_⟩
  have hpser : Summable (fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹ ^ 2) := by
    simpa [Function.comp_def, Nat.cast_add, inv_pow] using
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))).comp_injective
        (add_left_injective 2)
  refine Summable.of_nonneg_of_le (fun j ↦ pow_nonneg (foldedProb (p (σ j))).2.1 m) (fun j ↦ ?_)
    hpser
  change (foldedProb (p (σ j)) : ℝ) ^ m ≤ ((j : ℝ) + 2)⁻¹ ^ 2
  set x : ℝ := (foldedProb (p (σ j)) : ℝ)
  by_cases hx : x = 0
  · rw [hx, zero_pow (by have : 1 ≤ m := le_max_left _ _; omega)]; positivity
  · have hx_pos : 0 < x := lt_of_le_of_ne (foldedProb (p (σ j))).2.1 (Ne.symm hx)
    have hnl := neg_log_foldedProb_pos hx_pos
    have hle_ord : lgcTermT (p ∘ σ) j ≤ ENNReal.ofReal C :=
      (le_lgcOrdT (p ∘ σ) j).trans_eq (ENNReal.ofReal_toReal hσ.ne).symm
    rw [lgcTermT_of_foldedProb_pos (p := p ∘ σ) (j := j) hx_pos] at hle_ord
    have hlog1 : Real.log ((j : ℝ) + 2) ≤ C * (-Real.log x) :=
      (div_le_iff₀ hnl).mp ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_ord)
    have hlog2 : (m : ℝ) * Real.log x ≤ -2 * Real.log ((j : ℝ) + 2) := by
      have := (by linarith : 2 * Real.log ((j : ℝ) + 2) ≤ (2 * C) * (-Real.log x)).trans
        (mul_le_mul_of_nonneg_right hmC hnl.le)
      linarith
    have hexp := Real.exp_le_exp.mpr hlog2
    rw [Real.exp_nat_mul, Real.exp_log hx_pos, neg_mul, Real.exp_neg,
      show (2 : ℝ) * Real.log ((j : ℝ) + 2) = ((2 : ℕ) : ℝ) * Real.log ((j : ℝ) + 2) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < (j : ℝ) + 2), ← inv_pow] at hexp
    exact hexp

private lemma finite_setOf_ge_of_summable {f : ℕ → ℝ} {m : ℕ} {r : ℝ}
    (hf_nonneg : ∀ j, 0 ≤ f j) (hsum : Summable (fun j ↦ f j ^ m)) (hr : 0 < r) :
    {j : ℕ | r ≤ f j}.Finite := by
  classical
  by_contra hinf
  have : Infinite {j : ℕ | r ≤ f j} := Set.infinite_coe_iff.mpr hinf
  let N : ℕ := ⌊(∑' j, f j ^ m) / r ^ m⌋₊ + 1
  obtain ⟨t, ht_card⟩ := Infinite.exists_subset_card_eq {j : ℕ | r ≤ f j} N
  set s : Finset ℕ := t.image Subtype.val
  have hs_card : s.card = N := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, ht_card]
  have hle : (N : ℝ) * r ^ m ≤ ∑' j, f j ^ m :=
    calc (N : ℝ) * r ^ m = ∑ _ ∈ s, r ^ m := by rw [← hs_card]; simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ s, f j ^ m := Finset.sum_le_sum fun j hj ↦ by
        rcases Finset.mem_image.mp hj with ⟨⟨_, hk⟩, _, rfl⟩; exact pow_le_pow_left₀ hr.le hk m
      _ ≤ ∑' j, f j ^ m := hsum.sum_le_tsum s (fun j _ ↦ pow_nonneg (hf_nonneg j) m)
  have hgt : (∑' j, f j ^ m) / r ^ m < (N : ℝ) := by
    simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((∑' j, f j ^ m) / r ^ m)
  linarith [(div_lt_iff₀ (pow_pos hr m)).mp hgt]

private lemma lgcOrdT_lt_top_of_bound {p : ℕ → unitInterval} {m : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hbound : ∀ j : ℕ, 0 < (foldedProb (p j) : ℝ) →
      ((j : ℝ) + 2) * (foldedProb (p j) : ℝ) ^ m ≤ A) : lgcOrdT p < ⊤ := by
  have hlogA := Real.log_nonneg hA
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine lt_of_le_of_lt (lgcOrdT_le_iff.mpr fun j ↦ ?_)
    (ENNReal.ofReal_lt_top (r := Real.log A / Real.log 2 + (m : ℝ)))
  by_cases hp : foldedProb (p j) = 0
  · simp [hp]
  · have hx := foldedProb_pos_of_ne_zero hp
    rw [lgcTermT_of_foldedProb_pos hx]; apply ENNReal.ofReal_le_ofReal
    have hlog := Real.log_le_log (by positivity) (hbound j hx)
    rw [Real.log_mul (by positivity) (pow_ne_zero m hx.ne'), Real.log_pow] at hlog
    have hnl_ge := log_two_le_neg_log_foldedProb hx
    rw [div_le_iff₀ (hlog2.trans_le hnl_ge)]
    have hA_term : Real.log A ≤ Real.log A / Real.log 2 * (-Real.log (foldedProb (p j) : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; exact mul_le_mul_of_nonneg_left hnl_ge hlogA
    linarith

private lemma exists_decreasing_equiv_nat {f : ℕ → ℝ} {m : ℕ}
    (hf_nonneg : ∀ j, 0 ≤ f j) (hsum : Summable (fun j ↦ f j ^ m))
    (hinf : {j : ℕ | 0 < f j}.Infinite) :
    ∃ e : ℕ ≃ {j : ℕ | 0 < f j},
      ∀ k : ℕ, ((k : ℝ) + 1) * f (e k).1 ^ m ≤ ∑' j, f j ^ m := by
  classical
  set P : Set ℕ := {j : ℕ | 0 < f j}
  let prec : P → P → Prop := fun a b ↦ f b.1 < f a.1 ∨ (f a.1 = f b.1 ∧ a.1 < b.1)
  have prec_irrefl : ∀ a : P, ¬ prec a a := fun _ h ↦ by
    rcases h with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
  have prec_trans : ∀ {a b c : P}, prec a b → prec b c → prec a c := fun hab hbc ↦ by
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1.symm ▸ h2)
    · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩
  have prec_trich : ∀ a b : P, a ≠ b → prec a b ∨ prec b a := fun a b hab ↦ by
    rcases lt_trichotomy (f a.1) (f b.1) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases lt_trichotomy a.1 b.1 with h1 | h2 | h3
      · exact Or.inl (Or.inr ⟨heq, h1⟩)
      · exact absurd (Subtype.ext h2) hab
      · exact Or.inr (Or.inr ⟨heq.symm, h3⟩)
    · exact Or.inl (Or.inl hgt)
  have hbefore_fin : ∀ a : P, {b : P | prec b a}.Finite := fun a ↦
    Set.Finite.of_finite_image (f := Subtype.val)
      ((finite_setOf_ge_of_summable hf_nonneg hsum a.2).subset fun _ ⟨_, hb, hval⟩ ↦ by
        subst hval; rcases hb with hlt | ⟨heq, _⟩; exacts [hlt.le, heq.ge])
      Subtype.val_injective.injOn
  let before : P → Finset P := fun a ↦ (hbefore_fin a).toFinset
  have mem_before : ∀ {a b : P}, b ∈ before a ↔ prec b a := fun {a _} ↦
    Set.Finite.mem_toFinset (hbefore_fin a)
  let rank : P → ℕ := fun a ↦ (before a).card
  have rank_lt : ∀ {a b : P}, prec a b → rank a < rank b := fun {a b} hab ↦
    Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
      ⟨fun _ hc ↦ mem_before.mpr (prec_trans (mem_before.mp hc) hab),
       fun heq ↦ prec_irrefl a (mem_before.mp (heq ▸ mem_before.mpr hab))⟩
  have rank_inj : Function.Injective rank := fun a b hab ↦ by
    by_contra hne; rcases prec_trich a b hne with h | h
    · exact (rank_lt h).ne hab
    · exact (rank_lt h).ne hab.symm
  have : Infinite P := Set.infinite_coe_iff.mpr hinf
  have rank_surj : Function.Surjective rank := fun k ↦ by
    have hex : ∃ n : ℕ, k ≤ n ∧ ∃ a : P, rank a = n := by
      by_contra h; push Not at h
      have hlt : ∀ a : P, rank a < k := fun a ↦
        by_contra fun hge ↦ h (rank a) (not_lt.mp hge) a rfl
      have : Finite P := Finite.of_injective (fun a : P ↦ (⟨rank a, hlt a⟩ : Fin k))
        fun _ _ hab ↦ rank_inj (congrArg Fin.val hab)
      exact not_finite P
    let n₀ : ℕ := Nat.find hex
    obtain ⟨hk_le, a, ha⟩ := Nat.find_spec hex
    have hsub : (before a).image rank ⊆ Finset.range k := fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨b, hb, rfl⟩
      rw [Finset.mem_range]; by_contra hge
      exact Nat.find_min hex ((rank_lt (mem_before.mp hb)).trans_eq ha) ⟨not_lt.mp hge, b, rfl⟩
    have hle_k : n₀ ≤ k := by
      calc n₀ = (before a).card := ha.symm
        _ = ((before a).image rank).card := (Finset.card_image_of_injective _ rank_inj).symm
        _ ≤ (Finset.range k).card := Finset.card_le_card hsub
        _ = k := Finset.card_range k
    exact ⟨a, ha.trans (le_antisymm hle_k hk_le)⟩
  let eqv := Equiv.ofBijective rank ⟨rank_inj, rank_surj⟩
  refine ⟨eqv.symm, fun k ↦ ?_⟩
  set a : P := eqv.symm k
  let s : Finset ℕ := (insert a (before a)).image Subtype.val
  have hs_card : s.card = k + 1 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_insert_of_notMem fun h ↦ prec_irrefl a (mem_before.mp h)]
    exact congrArg (· + 1) (eqv.apply_symm_apply k)
  calc ((k : ℝ) + 1) * f a.1 ^ m = (s.card : ℝ) * f a.1 ^ m := by rw [hs_card]; push_cast; rfl
    _ = ∑ _ ∈ s, f a.1 ^ m := by simp [nsmul_eq_mul]
    _ ≤ ∑ j ∈ s, f j ^ m := Finset.sum_le_sum fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨b, hb, rfl⟩
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact le_rfl
      · rcases mem_before.mp hb' with hlt | ⟨heq, _⟩
        · exact pow_le_pow_left₀ (hf_nonneg a.1) hlt.le m
        · exact pow_le_pow_left₀ (hf_nonneg a.1) heq.ge m
    _ ≤ ∑' j, f j ^ m := hsum.sum_le_tsum s (fun j _ ↦ pow_nonneg (hf_nonneg j) m)

private lemma isInDotLGC_of_exists_summable {p : ℕ → unitInterval} {m : ℕ}
    (hsum : Summable (fun j : ℕ ↦ (foldedProb (p j) : ℝ) ^ m)) : IsInDotLGC p := by
  classical
  set f : ℕ → ℝ := fun j ↦ (foldedProb (p j) : ℝ)
  set P : Set ℕ := {j : ℕ | 0 < f j}
  by_cases hPfin : P.Finite
  · let F : Finset ℕ := hPfin.toFinset
    have hbd : lgcOrdT p ≤ F.sup (lgcTermT p) := lgcOrdT_le_iff.mpr fun j ↦ by
      by_cases hj : j ∈ F
      · exact Finset.le_sup hj
      · have hnot : ¬ 0 < f j := by simpa [F, P] using hj
        rw [lgcTermT_of_foldedProb_eq_zero
          (Subtype.ext (le_antisymm (not_lt.mp hnot) (foldedProb (p j)).2.1))]
        exact zero_le
    exact lt_of_le_of_lt ((lgcT_le_lgcOrdT p).trans hbd) <|
      (Finset.sup_lt_iff ENNReal.zero_lt_top).mpr fun j _ ↦ (lgcTermT_ne_top p j).lt_top
  · obtain ⟨e, he⟩ := exists_decreasing_equiv_nat (fun j ↦ (foldedProb (p j)).2.1) hsum hPfin
    set S : ℝ := ∑' j, f j ^ m
    by_cases hPc : Pᶜ.Finite
    · have : Fintype ↑(Pᶜ) := hPc.fintype
      set N : ℕ := Fintype.card ↑(Pᶜ)
      let g : Fin N ≃ ↑(Pᶜ) := (Fintype.equivFin ↑(Pᶜ)).symm
      let σ : Equiv.Perm ℕ := (finSumNatEquiv N).symm.trans
        ((Equiv.sumCongr g e).trans ((Equiv.sumComm ↑(Pᶜ) ↑P).trans (Equiv.Set.sumCompl P)))
      have hord : lgcOrdT (p ∘ σ) < ⊤ :=
        lgcOrdT_lt_top_of_bound (m := m) (A := max 1 (((N : ℝ) + 2) * S)) (le_max_left _ _)
          fun j hj ↦ by
            by_cases hjN : j < N
            · have hmem : σ j ∈ Pᶜ := by
                simp only [σ, Equiv.trans_apply, finSumNatEquiv_symm_apply_of_lt hjN,
                  Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumComm_apply, Sum.swap_inl,
                  Equiv.Set.sumCompl_apply_inr]; exact (g ⟨j, hjN⟩).2
              exact absurd hj hmem
            · have hge : N ≤ j := not_lt.mp hjN
              have hσj : σ j = (e (j - N)).1 := by
                simp only [σ, Equiv.trans_apply, finSumNatEquiv_symm_apply_of_ge hge,
                  Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumComm_apply, Sum.swap_inr,
                  Equiv.Set.sumCompl_apply_inl]
              have hmul : (j : ℝ) + 2 ≤ ((N : ℝ) + 2) * (((j - N : ℕ) : ℝ) + 1) := by
                have h1 : (j : ℝ) = ((j - N : ℕ) : ℝ) + (N : ℝ) := by
                  exact_mod_cast (Nat.sub_add_cancel hge).symm
                nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) (j - N)]
              calc ((j : ℝ) + 2) * (foldedProb (p (σ j)) : ℝ) ^ m
                  ≤ (((N : ℝ) + 2) * (((j - N : ℕ) : ℝ) + 1)) * f (e (j - N)).1 ^ m := by
                    rw [hσj]
                    exact mul_le_mul_of_nonneg_right hmul (pow_nonneg (foldedProb _).2.1 m)
                _ = ((N : ℝ) + 2) * ((((j - N : ℕ) : ℝ) + 1) * f (e (j - N)).1 ^ m) := by ring
                _ ≤ ((N : ℝ) + 2) * S := mul_le_mul_of_nonneg_left (he (j - N)) (by positivity)
                _ ≤ max 1 (((N : ℝ) + 2) * S) := le_max_right _ _
      exact lt_of_le_of_lt (by rw [← lgcT_comp_perm p σ]; exact lgcT_le_lgcOrdT (p ∘ σ)) hord
    · have : Infinite ↑(Pᶜ) := Set.infinite_coe_iff.mpr hPc
      obtain ⟨hden⟩ := nonempty_denumerable ↑(Pᶜ)
      let g : ℕ ≃ ↑(Pᶜ) := (Denumerable.eqv ↑(Pᶜ)).symm
      let σ : Equiv.Perm ℕ :=
        Equiv.natSumNatEquivNat.symm.trans ((Equiv.sumCongr e g).trans (Equiv.Set.sumCompl P))
      have hord : lgcOrdT (p ∘ σ) < ⊤ :=
        lgcOrdT_lt_top_of_bound (m := m) (A := max 1 (2 * S)) (le_max_left _ _) fun j hj ↦ by
          cases hsumj : Equiv.natSumNatEquivNat.symm j with
          | inl k =>
            have hj_eq : j = 2 * k := by
              have := congrArg Equiv.natSumNatEquivNat hsumj
              rw [Equiv.apply_symm_apply, Equiv.natSumNatEquivNat_apply] at this; simpa using this
            have hσj : σ j = (e k).1 := by simp [σ, hsumj]
            calc ((j : ℝ) + 2) * (foldedProb (p (σ j)) : ℝ) ^ m
                = 2 * (((k : ℝ) + 1) * f (e k).1 ^ m) := by rw [hσj, hj_eq]; push_cast; ring
              _ ≤ 2 * S := mul_le_mul_of_nonneg_left (he k) (by norm_num)
              _ ≤ max 1 (2 * S) := le_max_right _ _
          | inr k =>
            have hmem : σ j ∈ Pᶜ := by
              simp only [σ, Equiv.trans_apply, hsumj, Equiv.sumCongr_apply, Sum.map_inr,
                Equiv.Set.sumCompl_apply_inr]; exact (g k).2
            exact absurd hj hmem
      exact lt_of_le_of_lt (by rw [← lgcT_comp_perm p σ]; exact lgcT_le_lgcOrdT (p ∘ σ)) hord

/-- Cohen–Kontorovich power-series characterization: $T(p) < \infty$ if and only if there exists
an integer $m \ge 1$ such that $\sum_{j=0}^\infty \dot{p}_j^m < \infty$. -/
theorem isInDotLGC_iff_exists_summable_foldedProb_pow (p : ℕ → unitInterval) :
    IsInDotLGC p ↔ ∃ m : ℕ, 1 ≤ m ∧ Summable (fun j : ℕ ↦ (foldedProb (p j) : ℝ) ^ m) :=
  ⟨exists_summable_of_isInDotLGC, fun ⟨_, _, hsum⟩ ↦ isInDotLGC_of_exists_summable hsum⟩

/-- Every sequence in $\dot{\mathcal{L}}$ has folded probabilities tending to $0$. -/
theorem tendsto_foldedProb_zero_of_isInDotLGC {p : ℕ → unitInterval} (hp : IsInDotLGC p) :
    Tendsto (fun j ↦ (foldedProb (p j) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨m, _, hsum⟩ := (isInDotLGC_iff_exists_summable_foldedProb_pow p).mp hp
  have hpow := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hpow ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hpow (ε ^ m) (pow_pos hε m)
  refine ⟨N, fun j hj ↦ ?_⟩
  have h1 := hN j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (foldedProb (p j)).2.1 m)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (foldedProb (p j)).2.1]
  exact lt_of_pow_lt_pow_left₀ m hε.le h1

/-- If $T(p) = \infty$, then $\sum_{j=0}^\infty \dot{p}_j^m$ fails to be summable for every
$m \ge 1$. -/
theorem not_summable_foldedProb_pow_of_lgcT_eq_top {p : ℕ → unitInterval} (hp : lgcT p = ⊤)
    {m : ℕ} (hm : 1 ≤ m) : ¬ Summable (fun j : ℕ ↦ (foldedProb (p j) : ℝ) ^ m) := fun hsum ↦
  ((isInDotLGC_iff_exists_summable_foldedProb_pow p).mpr ⟨m, hm, hsum⟩).ne hp

/-- If $T(p) = \infty$, then $\sum_{j=0}^\infty \mathrm{ofReal}(\dot{p}_j^m) = \infty$ in
$\mathbb{R}_{\ge 0} \cup \{\infty\}$ for every $m \ge 1$. -/
theorem tsum_ofReal_foldedProb_pow_eq_top_of_lgcT_eq_top {p : ℕ → unitInterval} (hp : lgcT p = ⊤)
    {m : ℕ} (hm : 1 ≤ m) : ∑' j : ℕ, ENNReal.ofReal ((foldedProb (p j) : ℝ) ^ m) = ⊤ := by
  by_contra hne
  exact not_summable_foldedProb_pow_of_lgcT_eq_top hp hm <|
    (ENNReal.summable_toReal hne).congr fun j ↦
      ENNReal.toReal_ofReal (pow_nonneg (foldedProb (p j)).2.1 m)

/-! ### Positive & Negative Witnesses -/

@[simp, grind =] theorem lgcT_const_zero : lgcT (fun _ ↦ (0 : unitInterval)) = 0 :=
  le_antisymm ((lgcT_le_lgcOrdT _).trans_eq (by simp [lgcOrdT_def])) zero_le

@[simp, grind =] theorem lgcT_const_one : lgcT (fun _ ↦ (1 : unitInterval)) = 0 :=
  le_antisymm ((lgcT_le_lgcOrdT _).trans_eq (by simp [lgcOrdT_def])) zero_le

@[simp, grind =] theorem lgcS_const_zero : lgcS (fun _ ↦ (0 : unitInterval)) = 0 :=
  le_antisymm ((lgcS_le_lgcT _).trans (by simp)) zero_le

@[simp, grind =] theorem lgcS_const_one : lgcS (fun _ ↦ (1 : unitInterval)) = 0 :=
  le_antisymm ((lgcS_le_lgcT _).trans (by simp)) zero_le

theorem isInDotLGC_const_zero : IsInDotLGC (fun _ ↦ (0 : unitInterval)) := by
  rw [isInDotLGC_iff, lgcT_const_zero]; exact ENNReal.zero_lt_top

theorem isInDotLGC_const_one : IsInDotLGC (fun _ ↦ (1 : unitInterval)) := by
  rw [isInDotLGC_iff, lgcT_const_one]; exact ENNReal.zero_lt_top

/-- Any constant sequence strictly inside $(0, 1)$ has $T(c, c, \dots) = \infty$. -/
theorem lgcT_const_of_mem_Ioo {c : unitInterval} (hc0 : 0 < (c : ℝ)) (hc1 : (c : ℝ) < 1) :
    lgcT (fun _ ↦ c) = ⊤ := by
  by_contra hne
  have hzero : (foldedProb c : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds
    (tendsto_foldedProb_zero_of_isInDotLGC (lt_top_iff_ne_top.mpr hne))
  linarith [(foldedProb_pos_iff c).mpr ⟨hc0, hc1⟩]

theorem not_isInDotLGC_const_half : ¬ IsInDotLGC (fun _ ↦ halfUnit) := by
  rw [isInDotLGC_iff, lgcT_const_of_mem_Ioo (by norm_num) (by norm_num)]; exact lt_irrefl _

/-- The geometric profile $p_j = 2^{-(j + 1)} \in (0, 1 / 2]$ ($j \in \mathbb{N}$). -/
def geometricHalfProfile (j : ℕ) : unitInterval :=
  ⟨(1 / 2 : ℝ) ^ (j + 1), by positivity,
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 1 ≤ j + 1 by omega)).trans
      (by norm_num)⟩

@[simp, grind =] theorem coe_geometricHalfProfile (j : ℕ) :
    (geometricHalfProfile j : ℝ) = (1 / 2 : ℝ) ^ (j + 1) := by rfl

@[simp, grind =] theorem foldedProb_geometricHalfProfile (j : ℕ) :
    foldedProb (geometricHalfProfile j) = geometricHalfProfile j :=
  foldedProb_of_le_half <|
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 1 ≤ j + 1 by omega)).trans_eq
      (pow_one _)

theorem foldedProb_geometricHalfProfile_pos (j : ℕ) :
    0 < (foldedProb (geometricHalfProfile j) : ℝ) := by
  rw [foldedProb_geometricHalfProfile, coe_geometricHalfProfile]; positivity

private lemma add_two_le_two_pow_succ (j : ℕ) : j + 2 ≤ 2 ^ (j + 1) := by
  induction j with
  | zero => decide
  | succ k ih =>
    calc k + 1 + 2 ≤ 2 * (k + 2) := by omega
      _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1 + 1) := by ring

/-- Exact evaluation $T((2^{-(j + 1)})_{j \in \mathbb{N}}) = 1$. -/
theorem lgcT_geometricHalfProfile : lgcT geometricHalfProfile = 1 := by
  have hanti : Antitone (fun j ↦ (foldedProb (geometricHalfProfile j) : ℝ)) := fun _ _ hij ↦ by
    simp only [foldedProb_geometricHalfProfile, coe_geometricHalfProfile]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hij 1)
  rw [lgcT_eq_lgcOrdT_of_antitone hanti]
  refine le_antisymm (lgcOrdT_le_iff.mpr fun j ↦ ?_) ?_
  · rw [lgcTermT_of_foldedProb_pos (foldedProb_geometricHalfProfile_pos j),
      foldedProb_geometricHalfProfile, coe_geometricHalfProfile, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hlog : -Real.log ((1 / 2 : ℝ) ^ (j + 1)) = ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Real.log_pow, one_div, Real.log_inv]; ring
    rw [hlog, div_le_one (by positivity)]
    calc Real.log ((j : ℝ) + 2) ≤ Real.log ((2 : ℝ) ^ (j + 1)) :=
          Real.log_le_log (by positivity) (by exact_mod_cast add_two_le_two_pow_succ j)
      _ = ((j + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
  · have h0 := le_lgcOrdT geometricHalfProfile 0
    rw [lgcTermT_of_foldedProb_pos (foldedProb_geometricHalfProfile_pos 0),
      foldedProb_geometricHalfProfile, coe_geometricHalfProfile] at h0
    simp only [Nat.cast_zero, zero_add, pow_one, one_div, Real.log_inv, neg_neg] at h0
    rwa [div_self (Real.log_pos (by norm_num)).ne', ENNReal.ofReal_one] at h0

/-- Strictly positive witness in $\dot{\mathcal{L}}$: $p_j = 2^{-(j + 1)}$ satisfies
$T(p) = 1 < \infty$. -/
theorem isInDotLGC_geometricHalfProfile : IsInDotLGC geometricHalfProfile := by
  rw [isInDotLGC_iff, lgcT_geometricHalfProfile]; exact ENNReal.one_lt_top

end PaperLib.ProbabilityTheory
