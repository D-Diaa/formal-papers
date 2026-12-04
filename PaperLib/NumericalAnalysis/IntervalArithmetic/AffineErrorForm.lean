module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.AffineForm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symbolic Range–Error Pairs and Floating-Point Rounding Soundness

Symbolic `(range, err)` pairs (`RangeErrorPair V n`) separating an exact symbolic range expression
$r(v)$ from a symbolic affine error form $\hat{e}(v, \epsilon)$ with $n$ noise symbols, together
with exact affine arithmetic operations (`ofConst`, `ofInput`, `add`, `neg`, `sub`, `embedSucc`),
sound nonlinear operations (`mul`, `inv`, `div`), and IEEE-style floating-point rounding (`round`).

## Main declarations

- `PaperLib.NumericalAnalysis.RangeErrorPair`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.instNontrivialRangeErrorPair`.
- `PaperLib.NumericalAnalysis.RangeErrorPair.totalForm`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.totalForm_def`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.eval_totalForm`.
- `PaperLib.NumericalAnalysis.RangeErrorPair.Encloses`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.encloses_def`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.encloses_iff`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.Encloses.exact_eq`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.Encloses.fp_sub_exact`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.Encloses.fp_eq`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.Encloses.mem_totalForm_intervalAt`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.Encloses.abs_fp_le`.
- `PaperLib.NumericalAnalysis.RangeErrorPair.ofConst`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.encloses_ofConst`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.ofInput`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.encloses_ofInput`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.add`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.Encloses.add`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.neg`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.Encloses.neg`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.sub`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.Encloses.sub`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.embedSucc`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.Encloses.embedSucc`.
- `PaperLib.NumericalAnalysis.RangeErrorPair.mul`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.mul_sound`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.mul_sound_centered`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.mul_sound_general`.
- `PaperLib.NumericalAnalysis.RangeErrorPair.inv`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.inv_sound`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.inv_sound_of_margin`.
- `PaperLib.NumericalAnalysis.RangeErrorPair.div`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.div_sound`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.div_sound_of_margin`.
- `PaperLib.NumericalAnalysis.RangeErrorPair.round`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.round_sound`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.round_sound_of_abs_le`.
- `PaperLib.NumericalAnalysis.RangeErrorPair.exists_encloses`,
  `PaperLib.NumericalAnalysis.RangeErrorPair.exists_not_encloses`.

## References

- E. Darulova and V. Kuncak, *Towards a Compiler for Reals*,
  ACM Transactions on Programming Languages and Systems 39 (2017), 1–28,
  `doi:10.1145/3014426`.
- L. H. de Figueiredo and J. Stolfi, *Affine Arithmetic: Concepts and Applications*,
  Numerical Algorithms 37 (2004), 147–158, `doi:10.1023/b:numa.0000049462.70970.b6`.
- J. Stolfi and L. H. de Figueiredo, *An Introduction to Affine Arithmetic*,
  TEMA - Tendências em Matemática Aplicada e Computacional 4 (2003),
  `doi:10.5540/tema.2003.04.03.0297`.
- R. E. Moore, R. B. Kearfott, and M. J. Cloud, *Introduction to Interval Analysis*,
  SIAM, 2009, `doi:10.1137/1.9780898717716`.
- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*,
  SIAM, 2002, `doi:10.1137/1.9780898718027`.
-/

public section

namespace PaperLib.NumericalAnalysis

noncomputable section

/-! ### Private reciprocal margin helpers -/

private lemma ne_zero_of_abs_lt {r e R : ℝ} (hR : R < |r|) (he : |e| ≤ R) :
    r ≠ 0 ∧ r + e ≠ 0 := by
  have hpos : 0 < |r| := lt_of_le_of_lt (le_trans (abs_nonneg e) he) hR
  refine ⟨abs_pos.mp hpos, fun hsum ↦ ?_⟩
  have habs : |r| ≤ |e| := by
    have hneg : r = -e := by linarith
    rw [hneg, abs_neg]
  linarith

private lemma abs_inv_rem_le_of_margin {r e R : ℝ} (hR : R < |r|) (he : |e| ≤ R) :
    |e ^ 2 / (r ^ 2 * (r + e))| ≤ R ^ 2 / (r ^ 2 * (|r| - R)) := by
  obtain ⟨hr0, _⟩ := ne_zero_of_abs_lt hR he
  have hlow : |r| - R ≤ |r + e| := by
    have htri : |r| ≤ |r + e| + |e| := by
      calc |r|
          = |(r + e) - e| := by ring_nf
        _ ≤ |r + e| + |e| := abs_sub _ _
    linarith
  have hlow_pos : 0 < |r| - R := sub_pos.mpr hR
  have hden_pos : 0 < r ^ 2 * (|r| - R) := mul_pos (sq_pos_of_ne_zero hr0) hlow_pos
  have hsq : e ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs e]
    exact pow_le_pow_left₀ (abs_nonneg e) he 2
  rw [abs_div, abs_pow, abs_mul, sq_abs, abs_sq]
  exact div_le_div₀ (by positivity) hsq hden_pos (mul_le_mul_of_nonneg_left hlow (sq_nonneg r))

private lemma abs_inv_sub_le_of_margin {r e R : ℝ} (hR : R < |r|) (he : |e| ≤ R) :
    |(r + e)⁻¹ - r⁻¹| ≤ r⁻¹ ^ 2 * R + R ^ 2 / (r ^ 2 * (|r| - R)) := by
  obtain ⟨hr0, hsum0⟩ := ne_zero_of_abs_lt hR he
  have hid : (r + e)⁻¹ - r⁻¹ = -(r⁻¹ ^ 2) * e + e ^ 2 / (r ^ 2 * (r + e)) := by
    field_simp
    ring
  rw [hid]
  have h1 : |-(r⁻¹ ^ 2) * e| ≤ r⁻¹ ^ 2 * R := by
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg r⁻¹)]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg r⁻¹)
  exact le_trans (abs_add_le _ _) (add_le_add h1 (abs_inv_rem_le_of_margin hR he))

/-! ### Range–error pairs and soundness relation -/

/-- A symbolic `(range, err)` pair consisting of an exact symbolic range `range : V → ℝ` and
a symbolic affine error form `err : SymAffineForm V n`. -/
@[ext]
structure RangeErrorPair (V : Type*) (n : ℕ) where
  /-- Exact symbolic range expression $r : V \to \mathbb{R}$. -/
  range : V → ℝ
  /-- Symbolic affine error form $\hat{e}$ with $n$ noise symbols. -/
  err : SymAffineForm V n

namespace RangeErrorPair

/-- `RangeErrorPair V n` is nontrivial whenever `V` is nonempty. -/
instance instNontrivialRangeErrorPair {V : Type*} [Nonempty V] {n : ℕ} :
    Nontrivial (RangeErrorPair V n) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨⟨⟨fun _ ↦ 0, SymAffineForm.const 0⟩, ⟨fun _ ↦ 1, SymAffineForm.const 0⟩, fun h ↦ ?_⟩⟩
  have hr := congrFun (congrArg range h) v₀
  simp at hr

/-- Total symbolic affine form $r(v) + \hat{e}(v, \epsilon)$ combining the exact symbolic range
and the affine error form. -/
def totalForm {V : Type*} {n : ℕ} (p : RangeErrorPair V n) : SymAffineForm V n :=
  ⟨fun v ↦ p.range v + p.err.center v, p.err.coeffs⟩

/-- Definitional formula for `RangeErrorPair.totalForm`. -/
theorem totalForm_def {V : Type*} {n : ℕ} (p : RangeErrorPair V n) :
    p.totalForm = ⟨fun v ↦ p.range v + p.err.center v, p.err.coeffs⟩ := by rfl

/-- Center of `p.totalForm`. -/
@[simp, grind =]
lemma totalForm_center {V : Type*} {n : ℕ} (p : RangeErrorPair V n) (v : V) :
    p.totalForm.center v = p.range v + p.err.center v := by rfl

/-- Noise coefficients of `p.totalForm`. -/
@[simp, grind =]
lemma totalForm_coeffs {V : Type*} {n : ℕ} (p : RangeErrorPair V n) (i : Fin n) (v : V) :
    p.totalForm.coeffs i v = p.err.coeffs i v := by rfl

/-- Evaluation of `p.totalForm` decomposes into `p.range v + p.err.eval v eps`. -/
@[simp, grind =]
theorem eval_totalForm {V : Type*} {n : ℕ} (p : RangeErrorPair V n)
    (v : V) (eps : Fin n → ℝ) :
    p.totalForm.eval v eps = p.range v + p.err.eval v eps := by
  rw [SymAffineForm.eval_def, totalForm_center, SymAffineForm.eval_def]
  simp only [totalForm_coeffs]
  ring

/-- Soundness predicate: on domain `D`, `p.range` equals `exact` and for every admissible noise
vector `eps`, the perturbed evaluation `fp v eps` satisfies `fp v eps - exact v = p.err.eval v eps`.
-/
def Encloses {V : Type*} {n : ℕ} (p : RangeErrorPair V n) (D : Set V)
    (exact : V → ℝ) (fp : V → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ v ∈ D, exact v = p.range v ∧
    ∀ eps, SymAffineForm.IsNoise eps → fp v eps - exact v = p.err.eval v eps

/-- Definitional characterization of `RangeErrorPair.Encloses`. -/
theorem encloses_def {V : Type*} {n : ℕ} (p : RangeErrorPair V n) (D : Set V)
    (exact : V → ℝ) (fp : V → (Fin n → ℝ) → ℝ) :
    p.Encloses D exact fp =
      (∀ v ∈ D, exact v = p.range v ∧
        ∀ eps, SymAffineForm.IsNoise eps → fp v eps - exact v = p.err.eval v eps) := by rfl

/-- Characterization of `RangeErrorPair.Encloses`. -/
theorem encloses_iff {V : Type*} {n : ℕ} (p : RangeErrorPair V n) (D : Set V)
    (exact : V → ℝ) (fp : V → (Fin n → ℝ) → ℝ) :
    p.Encloses D exact fp ↔
      ∀ v ∈ D, exact v = p.range v ∧
        ∀ eps, SymAffineForm.IsNoise eps → fp v eps - exact v = p.err.eval v eps := by rfl

/-- Exact range equality extracted from `p.Encloses D exact fp`. -/
theorem Encloses.exact_eq {V : Type*} {n : ℕ} {p : RangeErrorPair V n} {D : Set V}
    {exact : V → ℝ} {fp : V → (Fin n → ℝ) → ℝ} (hp : p.Encloses D exact fp)
    {v : V} (hv : v ∈ D) : exact v = p.range v :=
  (hp v hv).1

/-- Error identity extracted from `p.Encloses D exact fp`. -/
theorem Encloses.fp_sub_exact {V : Type*} {n : ℕ} {p : RangeErrorPair V n} {D : Set V}
    {exact : V → ℝ} {fp : V → (Fin n → ℝ) → ℝ} (hp : p.Encloses D exact fp)
    {v : V} (hv : v ∈ D) {eps : Fin n → ℝ} (heps : SymAffineForm.IsNoise eps) :
    fp v eps - exact v = p.err.eval v eps :=
  (hp v hv).2 eps heps

/-- Perturbed evaluation expressed as `p.totalForm.eval v eps`. -/
theorem Encloses.fp_eq {V : Type*} {n : ℕ} {p : RangeErrorPair V n} {D : Set V}
    {exact : V → ℝ} {fp : V → (Fin n → ℝ) → ℝ} (hp : p.Encloses D exact fp)
    {v : V} (hv : v ∈ D) {eps : Fin n → ℝ} (heps : SymAffineForm.IsNoise eps) :
    fp v eps = p.totalForm.eval v eps := by
  have hex := hp.exact_eq hv
  have herr := hp.fp_sub_exact hv heps
  rw [eval_totalForm]
  linarith

/-- Sound interval enclosure of `fp v eps` via `p.totalForm.intervalAt v`. -/
theorem Encloses.mem_totalForm_intervalAt {V : Type*} {n : ℕ} {p : RangeErrorPair V n}
    {D : Set V} {exact : V → ℝ} {fp : V → (Fin n → ℝ) → ℝ} (hp : p.Encloses D exact fp)
    {v : V} (hv : v ∈ D) {eps : Fin n → ℝ} (heps : SymAffineForm.IsNoise eps) :
    (p.totalForm.intervalAt v).mem (fp v eps) := by
  rw [hp.fp_eq hv heps]
  exact SymAffineForm.mem_intervalAt p.totalForm v heps

/-- Uniform magnitude bound on `|fp v eps|` from `p.Encloses D exact fp`. -/
theorem Encloses.abs_fp_le {V : Type*} {n : ℕ} {p : RangeErrorPair V n} {D : Set V}
    {exact : V → ℝ} {fp : V → (Fin n → ℝ) → ℝ} (hp : p.Encloses D exact fp)
    {v : V} (hv : v ∈ D) {eps : Fin n → ℝ} (heps : SymAffineForm.IsNoise eps) :
    |fp v eps| ≤ |p.range v + p.err.center v| + p.err.radius v := by
  rw [hp.fp_eq hv heps]
  simpa [totalForm_center, SymAffineForm.radius_def] using
    SymAffineForm.abs_eval_le_abs_center_add_radius p.totalForm v heps

/-! ### Exact constants, inputs, and affine operations -/

/-- Exact range–error pair for a symbolic constant `c : V → ℝ` with zero error. -/
def ofConst {V : Type*} (c : V → ℝ) : RangeErrorPair V 0 :=
  ⟨c, SymAffineForm.const 0⟩

/-- Range of `ofConst c`. -/
@[simp, grind =]
lemma ofConst_range {V : Type*} (c : V → ℝ) : (ofConst c).range = c := by rfl

/-- Error form of `ofConst c`. -/
@[simp, grind =]
lemma ofConst_err {V : Type*} (c : V → ℝ) : (ofConst c).err = SymAffineForm.const 0 := by rfl

/-- `ofConst c` exactly encloses the constant function `c`. -/
theorem encloses_ofConst {V : Type*} (c : V → ℝ) (D : Set V) :
    (ofConst c).Encloses D c (fun v _ ↦ c v) := by
  intro v _
  refine ⟨rfl, fun eps _ ↦ ?_⟩
  simp

/-- Exact range–error pair for an unperturbed symbolic input variable `x : V → ℝ`. -/
def ofInput {V : Type*} (x : V → ℝ) : RangeErrorPair V 0 :=
  ⟨x, SymAffineForm.const 0⟩

/-- Range of `ofInput x`. -/
@[simp, grind =]
lemma ofInput_range {V : Type*} (x : V → ℝ) : (ofInput x).range = x := by rfl

/-- Error form of `ofInput x`. -/
@[simp, grind =]
lemma ofInput_err {V : Type*} (x : V → ℝ) : (ofInput x).err = SymAffineForm.const 0 := by rfl

/-- `ofInput x` exactly encloses the symbolic input `x`. -/
theorem encloses_ofInput {V : Type*} (x : V → ℝ) (D : Set V) :
    (ofInput x).Encloses D x (fun v _ ↦ x v) := by
  intro v _
  refine ⟨rfl, fun eps _ ↦ ?_⟩
  simp

/-- Addition of two symbolic range–error pairs sharing `n` noise symbols. -/
def add {V : Type*} {n : ℕ} (p q : RangeErrorPair V n) : RangeErrorPair V n :=
  ⟨fun v ↦ p.range v + q.range v, p.err.add q.err⟩

/-- Range of `p.add q`. -/
@[simp, grind =]
lemma add_range {V : Type*} {n : ℕ} (p q : RangeErrorPair V n) (v : V) :
    (p.add q).range v = p.range v + q.range v := by rfl

/-- Error form of `p.add q`. -/
@[simp, grind =]
lemma add_err {V : Type*} {n : ℕ} (p q : RangeErrorPair V n) :
    (p.add q).err = p.err.add q.err := by rfl

/-- Soundness of range–error pair addition. -/
theorem Encloses.add {V : Type*} {n : ℕ} {p q : RangeErrorPair V n} {D : Set V}
    {ex₁ ex₂ : V → ℝ} {fp₁ fp₂ : V → (Fin n → ℝ) → ℝ}
    (hp : p.Encloses D ex₁ fp₁) (hq : q.Encloses D ex₂ fp₂) :
    (p.add q).Encloses D (fun v ↦ ex₁ v + ex₂ v) (fun v eps ↦ fp₁ v eps + fp₂ v eps) := by
  intro v hv
  refine ⟨?_, fun eps heps ↦ ?_⟩
  · dsimp only
    rw [add_range, hp.exact_eq hv, hq.exact_eq hv]
  · rw [add_err, SymAffineForm.eval_add, ← hp.fp_sub_exact hv heps, ← hq.fp_sub_exact hv heps]
    ring

/-- Negation of a symbolic range–error pair. -/
def neg {V : Type*} {n : ℕ} (p : RangeErrorPair V n) : RangeErrorPair V n :=
  ⟨fun v ↦ -p.range v, p.err.neg⟩

/-- Range of `p.neg`. -/
@[simp, grind =]
lemma neg_range {V : Type*} {n : ℕ} (p : RangeErrorPair V n) (v : V) :
    p.neg.range v = -p.range v := by rfl

/-- Error form of `p.neg`. -/
@[simp, grind =]
lemma neg_err {V : Type*} {n : ℕ} (p : RangeErrorPair V n) :
    p.neg.err = p.err.neg := by rfl

/-- Soundness of range–error pair negation. -/
theorem Encloses.neg {V : Type*} {n : ℕ} {p : RangeErrorPair V n} {D : Set V}
    {ex : V → ℝ} {fp : V → (Fin n → ℝ) → ℝ} (hp : p.Encloses D ex fp) :
    p.neg.Encloses D (fun v ↦ -ex v) (fun v eps ↦ -fp v eps) := by
  intro v hv
  refine ⟨?_, fun eps heps ↦ ?_⟩
  · dsimp only
    rw [neg_range, hp.exact_eq hv]
  · rw [neg_err, SymAffineForm.eval_neg, ← hp.fp_sub_exact hv heps]
    ring

/-- Subtraction of two symbolic range–error pairs sharing `n` noise symbols. -/
def sub {V : Type*} {n : ℕ} (p q : RangeErrorPair V n) : RangeErrorPair V n :=
  ⟨fun v ↦ p.range v - q.range v, p.err.sub q.err⟩

/-- Range of `p.sub q`. -/
@[simp, grind =]
lemma sub_range {V : Type*} {n : ℕ} (p q : RangeErrorPair V n) (v : V) :
    (p.sub q).range v = p.range v - q.range v := by rfl

/-- Error form of `p.sub q`. -/
@[simp, grind =]
lemma sub_err {V : Type*} {n : ℕ} (p q : RangeErrorPair V n) :
    (p.sub q).err = p.err.sub q.err := by rfl

/-- Soundness of range–error pair subtraction. -/
theorem Encloses.sub {V : Type*} {n : ℕ} {p q : RangeErrorPair V n} {D : Set V}
    {ex₁ ex₂ : V → ℝ} {fp₁ fp₂ : V → (Fin n → ℝ) → ℝ}
    (hp : p.Encloses D ex₁ fp₁) (hq : q.Encloses D ex₂ fp₂) :
    (p.sub q).Encloses D (fun v ↦ ex₁ v - ex₂ v) (fun v eps ↦ fp₁ v eps - fp₂ v eps) := by
  intro v hv
  refine ⟨?_, fun eps heps ↦ ?_⟩
  · dsimp only
    rw [sub_range, hp.exact_eq hv, hq.exact_eq hv]
  · rw [sub_err, SymAffineForm.eval_sub, ← hp.fp_sub_exact hv heps, ← hq.fp_sub_exact hv heps]
    ring

/-- Embed a range–error pair into `(n + 1)` noise symbols with zero fresh error coefficient. -/
def embedSucc {V : Type*} {n : ℕ} (p : RangeErrorPair V n) : RangeErrorPair V (n + 1) :=
  ⟨p.range, p.err.embedSucc⟩

/-- Range of `p.embedSucc`. -/
@[simp, grind =]
lemma embedSucc_range {V : Type*} {n : ℕ} (p : RangeErrorPair V n) :
    p.embedSucc.range = p.range := by rfl

/-- Error form of `p.embedSucc`. -/
@[simp, grind =]
lemma embedSucc_err {V : Type*} {n : ℕ} (p : RangeErrorPair V n) :
    p.embedSucc.err = p.err.embedSucc := by rfl

/-- Soundness of embedding a range–error pair into `(n + 1)` noise symbols. -/
theorem Encloses.embedSucc {V : Type*} {n : ℕ} {p : RangeErrorPair V n} {D : Set V}
    {ex : V → ℝ} {fp : V → (Fin n → ℝ) → ℝ} (hp : p.Encloses D ex fp) :
    p.embedSucc.Encloses D ex (fun v eps ↦ fp v (fun i ↦ eps i.castSucc)) := by
  intro v hv
  refine ⟨hp.exact_eq hv, fun eps heps ↦ ?_⟩
  rw [embedSucc_err, SymAffineForm.eval_embedSucc]
  exact hp.fp_sub_exact hv heps.castSucc

/-! ### Multiplication, reciprocal, division, and floating-point rounding -/

/-- Multiplication of two symbolic range–error pairs with quadratic remainder bound `Q : V → ℝ`
allocated onto a fresh noise symbol $\epsilon_n$. -/
def mul {V : Type*} {n : ℕ} (p q : RangeErrorPair V n) (Q : V → ℝ) :
    RangeErrorPair V (n + 1) :=
  ⟨fun v ↦ p.range v * q.range v,
    ((q.err.smul p.range).add (p.err.smul q.range)).appendNoise Q⟩

/-- Range of `p.mul q Q`. -/
@[simp, grind =]
lemma mul_range {V : Type*} {n : ℕ} (p q : RangeErrorPair V n) (Q : V → ℝ) (v : V) :
    (p.mul q Q).range v = p.range v * q.range v := by rfl

/-- Error form of `p.mul q Q`. -/
@[simp, grind =]
lemma mul_err {V : Type*} {n : ℕ} (p q : RangeErrorPair V n) (Q : V → ℝ) :
    (p.mul q Q).err = ((q.err.smul p.range).add (p.err.smul q.range)).appendNoise Q := by rfl

/-- Soundness of symbolic range–error multiplication under a pointwise bound
`|p.err.eval v eps * q.err.eval v eps| ≤ Q v` on the bilinear error product. -/
theorem mul_sound {V : Type*} {n : ℕ} {p q : RangeErrorPair V n} {D : Set V}
    {ex₁ ex₂ : V → ℝ} {fp₁ fp₂ : V → (Fin n → ℝ) → ℝ}
    (hp : p.Encloses D ex₁ fp₁) (hq : q.Encloses D ex₂ fp₂) (Q : V → ℝ)
    (hQ : ∀ v ∈ D, ∀ eps, SymAffineForm.IsNoise eps →
      |p.err.eval v eps * q.err.eval v eps| ≤ Q v)
    {v : V} (hv : v ∈ D) {eps : Fin n → ℝ} (heps : SymAffineForm.IsNoise eps) :
    ∃ eps' : Fin (n + 1) → ℝ, SymAffineForm.IsNoise eps' ∧
      (∀ i : Fin n, eps' i.castSucc = eps i) ∧
      fp₁ v eps * fp₂ v eps - ex₁ v * ex₂ v = (p.mul q Q).err.eval v eps' := by
  obtain ⟨eps', heps', hcast, hlast⟩ := SymAffineForm.exists_noise_mul_eq_of_abs_le
    eps heps (p.err.eval v eps * q.err.eval v eps) (Q v) (hQ v hv eps heps)
  refine ⟨eps', heps', hcast, ?_⟩
  have hcast_fun : (fun i : Fin n ↦ eps' i.castSucc) = eps := funext hcast
  rw [mul_err, SymAffineForm.eval_appendNoise, hcast_fun, SymAffineForm.eval_add,
    SymAffineForm.eval_smul, SymAffineForm.eval_smul, hlast]
  have hex₁ : ex₁ v = p.range v := hp.exact_eq hv
  have hex₂ : ex₂ v = q.range v := hq.exact_eq hv
  have herr₁ : fp₁ v eps - ex₁ v = p.err.eval v eps := hp.fp_sub_exact hv heps
  have herr₂ : fp₂ v eps - ex₂ v = q.err.eval v eps := hq.fp_sub_exact hv heps
  have hfp₁ : fp₁ v eps = p.range v + p.err.eval v eps := by linarith
  have hfp₂ : fp₂ v eps = q.range v + q.err.eval v eps := by linarith
  rw [hex₁, hex₂, hfp₁, hfp₂]
  ring

/-- Soundness of symbolic range–error multiplication for zero-centered error forms with
`Q v = p.err.radius v * q.err.radius v`. -/
theorem mul_sound_centered {V : Type*} {n : ℕ} {p q : RangeErrorPair V n} {D : Set V}
    {ex₁ ex₂ : V → ℝ} {fp₁ fp₂ : V → (Fin n → ℝ) → ℝ}
    (hp : p.Encloses D ex₁ fp₁) (hq : q.Encloses D ex₂ fp₂)
    (hp0 : p.err.center = 0) (hq0 : q.err.center = 0)
    {v : V} (hv : v ∈ D) {eps : Fin n → ℝ} (heps : SymAffineForm.IsNoise eps) :
    ∃ eps' : Fin (n + 1) → ℝ, SymAffineForm.IsNoise eps' ∧
      (∀ i : Fin n, eps' i.castSucc = eps i) ∧
      fp₁ v eps * fp₂ v eps - ex₁ v * ex₂ v =
        (p.mul q (fun w ↦ p.err.radius w * q.err.radius w)).err.eval v eps' := by
  refine mul_sound hp hq (fun w ↦ p.err.radius w * q.err.radius w) (fun w _ eps' heps' ↦ ?_)
    hv heps
  have h1 : |p.err.eval w eps'| ≤ p.err.radius w := by
    simpa [hp0] using SymAffineForm.abs_eval_sub_center_le_radius p.err w heps'
  have h2 : |q.err.eval w eps'| ≤ q.err.radius w := by
    simpa [hq0] using SymAffineForm.abs_eval_sub_center_le_radius q.err w heps'
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) (p.err.radius_nonneg w)

/-- Soundness of symbolic range–error multiplication with general radius bound
`Q v = (|p.err.center v| + p.err.radius v) * (|q.err.center v| + q.err.radius v)`. -/
theorem mul_sound_general {V : Type*} {n : ℕ} {p q : RangeErrorPair V n} {D : Set V}
    {ex₁ ex₂ : V → ℝ} {fp₁ fp₂ : V → (Fin n → ℝ) → ℝ}
    (hp : p.Encloses D ex₁ fp₁) (hq : q.Encloses D ex₂ fp₂)
    {v : V} (hv : v ∈ D) {eps : Fin n → ℝ} (heps : SymAffineForm.IsNoise eps) :
    ∃ eps' : Fin (n + 1) → ℝ, SymAffineForm.IsNoise eps' ∧
      (∀ i : Fin n, eps' i.castSucc = eps i) ∧
      fp₁ v eps * fp₂ v eps - ex₁ v * ex₂ v =
        (p.mul q (fun w ↦
          (|p.err.center w| + p.err.radius w) *
            (|q.err.center w| + q.err.radius w))).err.eval v eps' := by
  refine mul_sound hp hq
    (fun w ↦ (|p.err.center w| + p.err.radius w) * (|q.err.center w| + q.err.radius w))
    (fun w _ eps' heps' ↦ ?_) hv heps
  have h1 := SymAffineForm.abs_eval_le_abs_center_add_radius p.err w heps'
  have h2 := SymAffineForm.abs_eval_le_abs_center_add_radius q.err w heps'
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) (add_nonneg (abs_nonneg _) (p.err.radius_nonneg w))

/-- Reciprocal of a symbolic range–error pair using first-order linearization
$-r(v)^{-2}\hat{e}(v,\epsilon)$ plus nonlinear remainder bound `Qinv : V → ℝ` on $\epsilon_n$. -/
def inv {V : Type*} {n : ℕ} (p : RangeErrorPair V n) (Qinv : V → ℝ) :
    RangeErrorPair V (n + 1) :=
  ⟨fun v ↦ (p.range v)⁻¹,
    (p.err.smul (fun v ↦ -(p.range v)⁻¹ ^ 2)).appendNoise Qinv⟩

/-- Range of `p.inv Qinv`. -/
@[simp, grind =]
lemma inv_range {V : Type*} {n : ℕ} (p : RangeErrorPair V n) (Qinv : V → ℝ) (v : V) :
    (p.inv Qinv).range v = (p.range v)⁻¹ := by rfl

/-- Error form of `p.inv Qinv`. -/
@[simp, grind =]
lemma inv_err {V : Type*} {n : ℕ} (p : RangeErrorPair V n) (Qinv : V → ℝ) :
    (p.inv Qinv).err = (p.err.smul (fun v ↦ -(p.range v)⁻¹ ^ 2)).appendNoise Qinv := by rfl

/-- Soundness of symbolic range–error reciprocal under a pointwise bound
`|(p.err.eval v eps) ^ 2 / ((p.range v) ^ 2 * fp v eps)| ≤ Qinv v`. -/
theorem inv_sound {V : Type*} {n : ℕ} {p : RangeErrorPair V n} {D : Set V}
    {ex : V → ℝ} {fp : V → (Fin n → ℝ) → ℝ}
    (hp : p.Encloses D ex fp) (Qinv : V → ℝ)
    (hQ : ∀ v ∈ D, p.range v ≠ 0 → ∀ eps, SymAffineForm.IsNoise eps →
      fp v eps ≠ 0 →
      |(p.err.eval v eps) ^ 2 / ((p.range v) ^ 2 * fp v eps)| ≤ Qinv v)
    {v : V} (hv : v ∈ D) (hr : p.range v ≠ 0)
    {eps : Fin n → ℝ} (heps : SymAffineForm.IsNoise eps) (hfp : fp v eps ≠ 0) :
    ∃ eps' : Fin (n + 1) → ℝ, SymAffineForm.IsNoise eps' ∧
      (∀ i : Fin n, eps' i.castSucc = eps i) ∧
      (fp v eps)⁻¹ - (ex v)⁻¹ = (p.inv Qinv).err.eval v eps' := by
  obtain ⟨eps', heps', hcast, hlast⟩ := SymAffineForm.exists_noise_mul_eq_of_abs_le
    eps heps ((p.err.eval v eps) ^ 2 / ((p.range v) ^ 2 * fp v eps)) (Qinv v)
    (hQ v hv hr eps heps hfp)
  refine ⟨eps', heps', hcast, ?_⟩
  have hcast_fun : (fun i : Fin n ↦ eps' i.castSucc) = eps := funext hcast
  rw [inv_err, SymAffineForm.eval_appendNoise, hcast_fun, SymAffineForm.eval_smul, hlast]
  have hex : ex v = p.range v := hp.exact_eq hv
  have hfp_eq : fp v eps = p.range v + p.err.eval v eps := by
    linarith [hp.fp_sub_exact hv heps]
  have hr0 : p.range v ≠ 0 := hr
  have hfp0 : p.range v + p.err.eval v eps ≠ 0 := hfp_eq ▸ hfp
  rw [hex, hfp_eq]
  field_simp
  ring

/-- Soundness of symbolic range–error reciprocal under a strict non-vanishing margin
`|p.err.center v| + p.err.radius v < |p.range v|` on `D`. -/
theorem inv_sound_of_margin {V : Type*} {n : ℕ} {p : RangeErrorPair V n} {D : Set V}
    {ex : V → ℝ} {fp : V → (Fin n → ℝ) → ℝ}
    (hp : p.Encloses D ex fp)
    (hmargin : ∀ v ∈ D, |p.err.center v| + p.err.radius v < |p.range v|)
    {v : V} (hv : v ∈ D) {eps : Fin n → ℝ} (heps : SymAffineForm.IsNoise eps) :
    ∃ eps' : Fin (n + 1) → ℝ, SymAffineForm.IsNoise eps' ∧
      (∀ i : Fin n, eps' i.castSucc = eps i) ∧
      (fp v eps)⁻¹ - (ex v)⁻¹ =
        (p.inv (fun w ↦
          (|p.err.center w| + p.err.radius w) ^ 2 /
            ((p.range w) ^ 2 * (|p.range w| - (|p.err.center w| + p.err.radius w))))).err.eval
          v eps' := by
  set Qinv : V → ℝ := fun w ↦
    (|p.err.center w| + p.err.radius w) ^ 2 /
      ((p.range w) ^ 2 * (|p.range w| - (|p.err.center w| + p.err.radius w)))
  have h_ne : ∀ w ∈ D, ∀ eps', SymAffineForm.IsNoise eps' →
      p.range w ≠ 0 ∧ fp w eps' ≠ 0 := by
    intro w hw eps' heps'
    have hfp_eq : fp w eps' = p.range w + p.err.eval w eps' := by
      linarith [hp.exact_eq hw, hp.fp_sub_exact hw heps']
    rw [hfp_eq]
    exact ne_zero_of_abs_lt (hmargin w hw)
      (SymAffineForm.abs_eval_le_abs_center_add_radius p.err w heps')
  refine inv_sound hp Qinv (fun w hw _ eps' heps' _ ↦ ?_) hv
    (h_ne v hv eps heps).1 heps (h_ne v hv eps heps).2
  have hfp_eq : fp w eps' = p.range w + p.err.eval w eps' := by
    linarith [hp.exact_eq hw, hp.fp_sub_exact hw heps']
  rw [hfp_eq]
  exact abs_inv_rem_le_of_margin (hmargin w hw)
    (SymAffineForm.abs_eval_le_abs_center_add_radius p.err w heps')

/-- Division `p / q` of two symbolic range–error pairs implemented as
`p.embedSucc.mul (q.inv Qinv) Qmul`, introducing two fresh noise symbols. -/
def div {V : Type*} {n : ℕ} (p q : RangeErrorPair V n) (Qinv Qmul : V → ℝ) :
    RangeErrorPair V (n + 2) :=
  p.embedSucc.mul (q.inv Qinv) Qmul

/-- Range of `p.div q Qinv Qmul`. -/
@[simp, grind =]
lemma div_range {V : Type*} {n : ℕ} (p q : RangeErrorPair V n) (Qinv Qmul : V → ℝ) (v : V) :
    (p.div q Qinv Qmul).range v = p.range v * (q.range v)⁻¹ := by rfl

/-- Error form of `p.div q Qinv Qmul`. -/
@[simp, grind =]
lemma div_err {V : Type*} {n : ℕ} (p q : RangeErrorPair V n) (Qinv Qmul : V → ℝ) :
    (p.div q Qinv Qmul).err =
      (((q.inv Qinv).err.smul p.range).add
        (p.embedSucc.err.smul (fun v ↦ (q.range v)⁻¹))).appendNoise Qmul := by rfl

/-- Soundness of symbolic range–error division `p.div q Qinv Qmul`. -/
theorem div_sound {V : Type*} {n : ℕ} {p q : RangeErrorPair V n} {D : Set V}
    {ex₁ ex₂ : V → ℝ} {fp₁ fp₂ : V → (Fin n → ℝ) → ℝ}
    (hp : p.Encloses D ex₁ fp₁) (hq : q.Encloses D ex₂ fp₂)
    (Qinv Qmul : V → ℝ)
    (hQinv : ∀ v ∈ D, q.range v ≠ 0 → ∀ eps, SymAffineForm.IsNoise eps →
      fp₂ v eps ≠ 0 →
      |(q.err.eval v eps) ^ 2 / ((q.range v) ^ 2 * fp₂ v eps)| ≤ Qinv v)
    (hQmul : ∀ v ∈ D, ∀ eps, SymAffineForm.IsNoise eps → fp₂ v eps ≠ 0 →
      |p.err.eval v eps * ((fp₂ v eps)⁻¹ - (q.range v)⁻¹)| ≤ Qmul v)
    {v : V} (hv : v ∈ D) (hq0 : q.range v ≠ 0)
    {eps : Fin n → ℝ} (heps : SymAffineForm.IsNoise eps) (hfp2 : fp₂ v eps ≠ 0) :
    ∃ eps' : Fin (n + 2) → ℝ, SymAffineForm.IsNoise eps' ∧
      (∀ i : Fin n, eps' i.castSucc.castSucc = eps i) ∧
      fp₁ v eps / fp₂ v eps - ex₁ v / ex₂ v = (p.div q Qinv Qmul).err.eval v eps' := by
  obtain ⟨eps₁, heps₁, hcast₁, hinv⟩ :=
    inv_sound hq Qinv hQinv hv hq0 heps hfp2
  have hcast₁_fun : (fun i : Fin n ↦ eps₁ i.castSucc) = eps := funext hcast₁
  have hrem_mul : |p.embedSucc.err.eval v eps₁ * (q.inv Qinv).err.eval v eps₁| ≤ Qmul v := by
    rw [embedSucc_err, SymAffineForm.eval_embedSucc, hcast₁_fun, ← hinv, hq.exact_eq hv]
    exact hQmul v hv eps heps hfp2
  obtain ⟨eps₂, heps₂, hcast₂, hlast₂⟩ := SymAffineForm.exists_noise_mul_eq_of_abs_le
    eps₁ heps₁ (p.embedSucc.err.eval v eps₁ * (q.inv Qinv).err.eval v eps₁) (Qmul v) hrem_mul
  refine ⟨eps₂, heps₂, fun i ↦ by rw [hcast₂, hcast₁], ?_⟩
  have hcast₂_fun : (fun j : Fin (n + 1) ↦ eps₂ j.castSucc) = eps₁ := funext hcast₂
  rw [div_err, SymAffineForm.eval_appendNoise, hcast₂_fun, SymAffineForm.eval_add,
    SymAffineForm.eval_smul, SymAffineForm.eval_smul, hlast₂, embedSucc_err,
    SymAffineForm.eval_embedSucc, hcast₁_fun, ← hinv]
  have hex₁ : ex₁ v = p.range v := hp.exact_eq hv
  have hex₂ : ex₂ v = q.range v := hq.exact_eq hv
  have hfp₁ : fp₁ v eps = p.range v + p.err.eval v eps := by
    linarith [hp.fp_sub_exact hv heps]
  rw [div_eq_mul_inv, div_eq_mul_inv, hex₁, hex₂, hfp₁]
  ring

/-- Soundness of symbolic range–error division under a strict denominator non-vanishing margin
`|q.err.center v| + q.err.radius v < |q.range v|` on `D`. -/
theorem div_sound_of_margin {V : Type*} {n : ℕ} {p q : RangeErrorPair V n} {D : Set V}
    {ex₁ ex₂ : V → ℝ} {fp₁ fp₂ : V → (Fin n → ℝ) → ℝ}
    (hp : p.Encloses D ex₁ fp₁) (hq : q.Encloses D ex₂ fp₂)
    (hmargin : ∀ v ∈ D, |q.err.center v| + q.err.radius v < |q.range v|)
    {v : V} (hv : v ∈ D) {eps : Fin n → ℝ} (heps : SymAffineForm.IsNoise eps) :
    let Qinv : V → ℝ := fun w ↦
      (|q.err.center w| + q.err.radius w) ^ 2 /
        ((q.range w) ^ 2 * (|q.range w| - (|q.err.center w| + q.err.radius w)))
    let Qmul : V → ℝ := fun w ↦
      (|p.err.center w| + p.err.radius w) *
        ((q.range w)⁻¹ ^ 2 * (|q.err.center w| + q.err.radius w) + Qinv w)
    ∃ eps' : Fin (n + 2) → ℝ, SymAffineForm.IsNoise eps' ∧
      (∀ i : Fin n, eps' i.castSucc.castSucc = eps i) ∧
      fp₁ v eps / fp₂ v eps - ex₁ v / ex₂ v = (p.div q Qinv Qmul).err.eval v eps' := by
  intro Qinv Qmul
  have h_ne : ∀ w ∈ D, ∀ eps', SymAffineForm.IsNoise eps' →
      q.range w ≠ 0 ∧ fp₂ w eps' ≠ 0 := by
    intro w hw eps' heps'
    have hfp_eq : fp₂ w eps' = q.range w + q.err.eval w eps' := by
      linarith [hq.exact_eq hw, hq.fp_sub_exact hw heps']
    rw [hfp_eq]
    exact ne_zero_of_abs_lt (hmargin w hw)
      (SymAffineForm.abs_eval_le_abs_center_add_radius q.err w heps')
  refine div_sound hp hq Qinv Qmul (fun w hw _ eps' heps' _ ↦ ?_)
    (fun w hw eps' heps' _ ↦ ?_) hv (h_ne v hv eps heps).1 heps (h_ne v hv eps heps).2
  · have hfp_eq : fp₂ w eps' = q.range w + q.err.eval w eps' := by
      linarith [hq.exact_eq hw, hq.fp_sub_exact hw heps']
    rw [hfp_eq]
    exact abs_inv_rem_le_of_margin (hmargin w hw)
      (SymAffineForm.abs_eval_le_abs_center_add_radius q.err w heps')
  · have hfp_eq : fp₂ w eps' = q.range w + q.err.eval w eps' := by
      linarith [hq.exact_eq hw, hq.fp_sub_exact hw heps']
    have h1 := SymAffineForm.abs_eval_le_abs_center_add_radius p.err w heps'
    have h2 : |(fp₂ w eps')⁻¹ - (q.range w)⁻¹| ≤
        (q.range w)⁻¹ ^ 2 * (|q.err.center w| + q.err.radius w) + Qinv w := by
      rw [hfp_eq]
      exact abs_inv_sub_le_of_margin (hmargin w hw)
        (SymAffineForm.abs_eval_le_abs_center_add_radius q.err w heps')
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (add_nonneg (abs_nonneg _) (p.err.radius_nonneg w))

/-- IEEE-style floating-point rounding of a symbolic range–error pair at unit roundoff `u ≥ 0`,
appending a fresh noise symbol $\epsilon_n$ with symbolic range bound
$u(|r(v) + \hat{e}_0(v)| + \mathrm{rad}(\hat{e})(v))$. -/
def round {V : Type*} {n : ℕ} (p : RangeErrorPair V n) (u : ℝ) (_hu : 0 ≤ u) :
    RangeErrorPair V (n + 1) :=
  ⟨p.range,
    p.err.appendNoise (fun v ↦ u * (|p.range v + p.err.center v| + p.err.radius v))⟩

/-- Range of `p.round u hu`. -/
@[simp, grind =]
lemma round_range {V : Type*} {n : ℕ} (p : RangeErrorPair V n) (u : ℝ) (hu : 0 ≤ u) :
    (p.round u hu).range = p.range := by rfl

/-- Error form of `p.round u hu`. -/
@[simp, grind =]
lemma round_err {V : Type*} {n : ℕ} (p : RangeErrorPair V n) (u : ℝ) (hu : 0 ≤ u) :
    (p.round u hu).err =
      p.err.appendNoise (fun v ↦ u * (|p.range v + p.err.center v| + p.err.radius v)) := by rfl

/-- Soundness of symbolic range–error floating-point rounding: for any relative perturbation
`|δ| ≤ u`, `fp v eps * (1 + δ) - ex v = (p.round u hu).err.eval v eps'` for a suitable
extension `eps'` of `eps`. -/
theorem round_sound {V : Type*} {n : ℕ} {p : RangeErrorPair V n} {D : Set V}
    {ex : V → ℝ} {fp : V → (Fin n → ℝ) → ℝ} (hp : p.Encloses D ex fp)
    {u : ℝ} (hu : 0 ≤ u) {v : V} (hv : v ∈ D)
    {eps : Fin n → ℝ} (heps : SymAffineForm.IsNoise eps) {δ : ℝ} (hδ : |δ| ≤ u) :
    ∃ eps' : Fin (n + 1) → ℝ, SymAffineForm.IsNoise eps' ∧
      (∀ i : Fin n, eps' i.castSucc = eps i) ∧
      fp v eps * (1 + δ) - ex v = (p.round u hu).err.eval v eps' := by
  have hfp_le : |fp v eps| ≤ |p.range v + p.err.center v| + p.err.radius v :=
    hp.abs_fp_le hv heps
  have hrem : |fp v eps * δ| ≤ u * (|p.range v + p.err.center v| + p.err.radius v) := by
    rw [abs_mul, mul_comm u]
    exact mul_le_mul hfp_le hδ (abs_nonneg δ)
      (add_nonneg (abs_nonneg _) (p.err.radius_nonneg v))
  obtain ⟨eps', heps', hcast, hlast⟩ := SymAffineForm.exists_noise_mul_eq_of_abs_le
    eps heps (fp v eps * δ) (u * (|p.range v + p.err.center v| + p.err.radius v)) hrem
  refine ⟨eps', heps', hcast, ?_⟩
  have hcast_fun : (fun i : Fin n ↦ eps' i.castSucc) = eps := funext hcast
  rw [round_err, SymAffineForm.eval_appendNoise, hcast_fun, hlast, ← hp.fp_sub_exact hv heps]
  ring

/-- Variant of `round_sound` inferring `0 ≤ u` directly from `|δ| ≤ u`. -/
theorem round_sound_of_abs_le {V : Type*} {n : ℕ} {p : RangeErrorPair V n} {D : Set V}
    {ex : V → ℝ} {fp : V → (Fin n → ℝ) → ℝ} (hp : p.Encloses D ex fp)
    {u : ℝ} {v : V} (hv : v ∈ D)
    {eps : Fin n → ℝ} (heps : SymAffineForm.IsNoise eps) {δ : ℝ} (hδ : |δ| ≤ u) :
    ∃ eps' : Fin (n + 1) → ℝ, SymAffineForm.IsNoise eps' ∧
      (∀ i : Fin n, eps' i.castSucc = eps i) ∧
      fp v eps * (1 + δ) - ex v =
        (p.round u (le_trans (abs_nonneg δ) hδ)).err.eval v eps' :=
  round_sound hp (le_trans (abs_nonneg δ) hδ) hv heps hδ

/-! ### Non-vacuity witnesses -/

/-- Joint non-vacuity witness: there exist a nontrivial symbolic domain `D`, a range–error pair,
and perturbed functions satisfying `RangeErrorPair.Encloses`. -/
theorem exists_encloses :
    ∃ (p : RangeErrorPair ℝ 1) (D : Set ℝ) (ex : ℝ → ℝ) (fp : ℝ → (Fin 1 → ℝ) → ℝ),
      D.Nonempty ∧ p.Encloses D ex fp := by
  refine ⟨⟨fun x ↦ x, SymAffineForm.var (fun x ↦ x / 4) 0⟩, Set.Icc 1 2,
    fun x ↦ x, fun x eps ↦ x + (x / 4) * eps 0, ⟨1, by norm_num⟩, ?_⟩
  intro x _
  refine ⟨rfl, fun eps _ ↦ ?_⟩
  simp

/-- Negative witness showing `RangeErrorPair.Encloses` is non-tautological. -/
theorem exists_not_encloses :
    ∃ (p : RangeErrorPair ℝ 0) (D : Set ℝ) (ex : ℝ → ℝ) (fp : ℝ → (Fin 0 → ℝ) → ℝ),
      ¬ p.Encloses D ex fp := by
  refine ⟨ofInput (fun x ↦ x), Set.univ, fun x ↦ x, fun x _ ↦ x + 1, fun h ↦ ?_⟩
  have h0 := (h 0 (Set.mem_univ 0)).2 0 SymAffineForm.isNoise_zero
  simp at h0

end RangeErrorPair

end

end PaperLib.NumericalAnalysis
