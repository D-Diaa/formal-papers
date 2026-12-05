module

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.NumberTheory.Transcendental.MahlerClassification

import PaperLib.NumberTheory.Transcendental.ElementaryValues
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Simultaneous-Approximation Criteria for Transcendence Measures

This module develops finite-height Mahler transcendence exponents and measures
(`Real.transcendenceExponentSet`, `Real.transcendenceExponentAt`, `Real.IsTranscendenceMeasureFrom`,
`Real.IsTranscendenceMeasure`), bridges them to `TauCeti.mahlerExponent`, `TauCeti.mahlerOrder`,
and `TauCeti.IsMahlerSNumber`, proves a quantitative upper bound on `Real.invMulLog`, formalizes the
Ernvall-Hytönen–Matala-aho–Seppälä simultaneous-approximation linear-form criterion
(`Real.abs_linearForm_gt_of_simultaneous_bounds` and
`Real.one_lt_abs_linearForm_mul_of_simultaneous_bounds`), and gives hypothesis-sharpness
counterexamples under standard Lean axioms showing that $0 \le d$ and the absolute value on
$|B_{u, 0}(\ell)|$ are essential.

## Main declarations

- `Real.transcendenceExponentSet`, `Real.transcendenceExponentAt`,
  `Real.IsTranscendenceMeasureFrom`, `Real.IsTranscendenceMeasure` (with `_def`/`_iff` APIs,
  `Real.nonempty_transcendenceExponentSet`, `Real.abs_aeval_gt_of_transcendenceExponentAt_lt`).
- `TauCeti.natCast_le_mahlerExponent_of_transcendental_int`,
  `TauCeti.mahlerExponent_le_of_transcendenceExponentAt`,
  `TauCeti.mahlerExponent_eq_natCast_of_transcendenceExponentAt`,
  `TauCeti.mahlerOrder_le_of_transcendenceExponentAt`,
  `TauCeti.isMahlerSNumber_of_transcendenceExponentAt` (and `IsTranscendenceMeasureFrom` variants).
- `Real.invMulLog_le_one_add_log_div_mul`, `Real.max_exp_one_exp_eq_of_le`,
  `Real.one_lt_abs_linearForm_mul_of_simultaneous_bounds`,
  `Real.abs_linearForm_gt_of_simultaneous_bounds`, and `_of_le` variants.
- `Real.exists_counterexample_simultaneous_bounds_neg_d`,
  `Real.exists_counterexample_simultaneous_bounds_no_abs`.
-/

@[expose] public section

open Filter Polynomial
open scoped ENNReal Topology

section TranscendenceMeasure

namespace Real

/-- The set of positive real exponents $r > 0$ such that every nonzero integer coefficient tuple
$(c_0, c_1, \dots, c_k) \in \mathbb{Z}^{k+1}$ with $\max_{1 \le i \le k} |c_i| \le H$ satisfies
$H^{-r} < |c_0 + c_1 \xi + \dots + c_k \xi^k|$ (with constant term $c_0$ unrestricted). -/
def transcendenceExponentSet (ξ : ℝ) (k : ℕ) (H : ℝ) : Set ℝ :=
  {r : ℝ | 0 < r ∧ ∀ c : Fin (k + 1) → ℤ, c ≠ 0 → (∀ i : Fin k, |(c i.succ : ℝ)| ≤ H) →
    H ^ (-r) < |∑ j : Fin (k + 1), (c j : ℝ) * ξ ^ (j : ℕ)|}

/-- Definitional unfolding of `Real.transcendenceExponentSet`. -/
theorem transcendenceExponentSet_def (ξ : ℝ) (k : ℕ) (H : ℝ) :
    transcendenceExponentSet ξ k H =
      {r : ℝ | 0 < r ∧ ∀ c : Fin (k + 1) → ℤ, c ≠ 0 → (∀ i : Fin k, |(c i.succ : ℝ)| ≤ H) →
        H ^ (-r) < |∑ j : Fin (k + 1), (c j : ℝ) * ξ ^ (j : ℕ)|} := rfl

/-- Membership characterization for `Real.transcendenceExponentSet`. -/
@[simp, grind =]
theorem mem_transcendenceExponentSet_iff {ξ : ℝ} {k : ℕ} {H r : ℝ} :
    r ∈ transcendenceExponentSet ξ k H ↔ 0 < r ∧ ∀ c : Fin (k + 1) → ℤ, c ≠ 0 →
      (∀ i : Fin k, |(c i.succ : ℝ)| ≤ H) →
      H ^ (-r) < |∑ j : Fin (k + 1), (c j : ℝ) * ξ ^ (j : ℕ)| := Iff.rfl

/-- The finite-height Mahler transcendence exponent $\omega(k, H)$ of $\xi \in \mathbb{R}$ at
degree bound $k$ and height bound $H$. -/
noncomputable def transcendenceExponentAt (ξ : ℝ) (k : ℕ) (H : ℝ) : ℝ :=
  sInf (transcendenceExponentSet ξ k H)

/-- Definitional unfolding of `Real.transcendenceExponentAt`. -/
theorem transcendenceExponentAt_def (ξ : ℝ) (k : ℕ) (H : ℝ) :
    transcendenceExponentAt ξ k H = sInf (transcendenceExponentSet ξ k H) := rfl

/-- A function $\omega : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ is a transcendence measure of
$\xi \in \mathbb{R}$ from threshold $H_0 : \mathbb{N} \to \mathbb{R}$ if
`Real.transcendenceExponentAt ξ k H ≤ ω k H` for all $k \ge 1$ and $H \ge H_0(k)$. -/
def IsTranscendenceMeasureFrom (ξ : ℝ) (H₀ : ℕ → ℝ) (ω : ℕ → ℝ → ℝ) : Prop :=
  ∀ k ≥ 1, ∀ H ≥ H₀ k, transcendenceExponentAt ξ k H ≤ ω k H

/-- Definitional unfolding of `Real.IsTranscendenceMeasureFrom`. -/
theorem isTranscendenceMeasureFrom_def (ξ : ℝ) (H₀ : ℕ → ℝ) (ω : ℕ → ℝ → ℝ) :
    IsTranscendenceMeasureFrom ξ H₀ ω =
      (∀ k ≥ 1, ∀ H ≥ H₀ k, transcendenceExponentAt ξ k H ≤ ω k H) := rfl

/-- Equivalence characterization of `Real.IsTranscendenceMeasureFrom`. -/
@[simp, grind =]
theorem isTranscendenceMeasureFrom_iff {ξ : ℝ} {H₀ : ℕ → ℝ} {ω : ℕ → ℝ → ℝ} :
    IsTranscendenceMeasureFrom ξ H₀ ω ↔
      ∀ k ≥ 1, ∀ H ≥ H₀ k, transcendenceExponentAt ξ k H ≤ ω k H := Iff.rfl

/-- A function $\omega : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ is a global transcendence
measure of $\xi \in \mathbb{R}$ if `Real.transcendenceExponentAt ξ k H ≤ ω k H` for all
$k \ge 1$ and $H > 1$. -/
def IsTranscendenceMeasure (ξ : ℝ) (ω : ℕ → ℝ → ℝ) : Prop :=
  ∀ k ≥ 1, ∀ H > 1, transcendenceExponentAt ξ k H ≤ ω k H

/-- Definitional unfolding of `Real.IsTranscendenceMeasure`. -/
theorem isTranscendenceMeasure_def (ξ : ℝ) (ω : ℕ → ℝ → ℝ) :
    IsTranscendenceMeasure ξ ω = (∀ k ≥ 1, ∀ H > 1, transcendenceExponentAt ξ k H ≤ ω k H) := rfl

/-- Equivalence characterization of `Real.IsTranscendenceMeasure`. -/
@[simp, grind =]
theorem isTranscendenceMeasure_iff {ξ : ℝ} {ω : ℕ → ℝ → ℝ} :
    IsTranscendenceMeasure ξ ω ↔ ∀ k ≥ 1, ∀ H > 1, transcendenceExponentAt ξ k H ≤ ω k H :=
  Iff.rfl

/-- A global transcendence measure yields a thresholded transcendence measure for any threshold
function $H_0$ strictly greater than $1$. -/
theorem IsTranscendenceMeasure.isTranscendenceMeasureFrom {ξ : ℝ} {ω : ℕ → ℝ → ℝ}
    (h : IsTranscendenceMeasure ξ ω) {H₀ : ℕ → ℝ} (hH₀ : ∀ k ≥ 1, 1 < H₀ k) :
    IsTranscendenceMeasureFrom ξ H₀ ω :=
  fun k hk H hH ↦ h k hk H ((hH₀ k hk).trans_le hH)

/-- Monotonicity of `Real.IsTranscendenceMeasureFrom` under raising $H_0$ and enlarging $\omega$. -/
theorem IsTranscendenceMeasureFrom.mono {ξ : ℝ} {H₀₁ H₀₂ : ℕ → ℝ} {ω₁ ω₂ : ℕ → ℝ → ℝ}
    (h : IsTranscendenceMeasureFrom ξ H₀₁ ω₁) (hH : ∀ k ≥ 1, H₀₁ k ≤ H₀₂ k)
    (hω : ∀ k ≥ 1, ∀ H ≥ H₀₂ k, ω₁ k H ≤ ω₂ k H) : IsTranscendenceMeasureFrom ξ H₀₂ ω₂ :=
  fun k hk H hH₂ ↦ (h k hk H ((hH k hk).trans hH₂)).trans (hω k hk H hH₂)

/-- Monotonicity of `Real.IsTranscendenceMeasure` under enlarging $\omega$. -/
theorem IsTranscendenceMeasure.mono {ξ : ℝ} {ω₁ ω₂ : ℕ → ℝ → ℝ}
    (h : IsTranscendenceMeasure ξ ω₁) (hω : ∀ k ≥ 1, ∀ H > 1, ω₁ k H ≤ ω₂ k H) :
    IsTranscendenceMeasure ξ ω₂ := fun k hk H hH ↦ (h k hk H hH).trans (hω k hk H hH)

/-- The set `Real.transcendenceExponentSet ξ k H` is bounded below by $0$. -/
theorem bddBelow_transcendenceExponentSet (ξ : ℝ) (k : ℕ) (H : ℝ) :
    BddBelow (transcendenceExponentSet ξ k H) := ⟨0, fun _ hr ↦ hr.1.le⟩

/-- The finite-height transcendence exponent satisfies $0 \le$ `Real.transcendenceExponentAt ξ k H`.
-/
theorem transcendenceExponentAt_nonneg (ξ : ℝ) (k : ℕ) (H : ℝ) :
    0 ≤ transcendenceExponentAt ξ k H := Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- If $\xi$ is transcendental over $\mathbb{Z}$, $k \ge 1$, and $H > 1$, then
`Real.transcendenceExponentSet ξ k H` is nonempty. -/
theorem nonempty_transcendenceExponentSet {ξ : ℝ} (hξ : Transcendental ℤ ξ) {k : ℕ}
    (hk : 1 ≤ k) {H : ℝ} (hH : 1 < H) :
    (transcendenceExponentSet ξ k H).Nonempty := by
  classical
  rcases k with _ | k'
  · exact absurd hk (by omega)
  · have hH0 : 0 < H := zero_lt_one.trans hH
    set S : Set (Fin (k' + 2) → ℤ) :=
      {c | c ≠ 0 ∧ (∀ i : Fin (k' + 1), |(c i.succ : ℝ)| ≤ H) ∧
        |∑ j : Fin (k' + 2), (c j : ℝ) * ξ ^ (j : ℕ)| ≤ 1}
    let M : ℝ := 1 + ∑ i : Fin (k' + 1), H * |ξ| ^ (i.val + 1)
    let B : ℤ := ⌈max H M⌉
    have hS_sub : S ⊆ {c : Fin (k' + 2) → ℤ | ∀ j, c j ∈ Set.Icc (-B) B} := by
      intro c hc j; have hB : max H M ≤ (B : ℝ) := Int.le_ceil _
      have hcj : |(c j : ℝ)| ≤ (B : ℝ) := by
        refine Fin.cases ?_ (fun i ↦ (hc.2.1 i).trans ((le_max_left _ _).trans hB)) j
        have hsum_succ : |∑ i : Fin (k' + 1), (c i.succ : ℝ) * ξ ^ (i.val + 1)| ≤
            ∑ i : Fin (k' + 1), H * |ξ| ^ (i.val + 1) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_right (hc.2.1 i) (by positivity))
        have hc0_eq : (c 0 : ℝ) = (∑ j : Fin (k' + 2), (c j : ℝ) * ξ ^ (j : ℕ)) -
            ∑ i : Fin (k' + 1), (c i.succ : ℝ) * ξ ^ (i.val + 1) := by rw [Fin.sum_univ_succ]; simp
        exact ((by rw [hc0_eq]; exact abs_sub _ _ :
            |(c 0 : ℝ)| ≤ |∑ j : Fin (k' + 2), (c j : ℝ) * ξ ^ (j : ℕ)| +
              |∑ i : Fin (k' + 1), (c i.succ : ℝ) * ξ ^ (i.val + 1)|).trans
          (add_le_add hc.2.2 hsum_succ)).trans ((le_max_right _ _).trans hB)
      exact ⟨by exact_mod_cast (abs_le.mp hcj).1, by exact_mod_cast (abs_le.mp hcj).2⟩
    have hS_fin : S.Finite := (Set.Finite.pi' fun _ ↦ Set.finite_Icc (-B) B).subset hS_sub
    have hval_pos : ∀ c ∈ S, 0 < |∑ j : Fin (k' + 2), (c j : ℝ) * ξ ^ (j : ℕ)| := fun c hc ↦
      abs_pos.mpr fun h0 ↦ by
        let P : ℤ[X] := ∑ j : Fin (k' + 2), Polynomial.monomial j (c j)
        have hP_ne : P ≠ 0 := by
          obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc.1; intro hP0
          have hc0 : P.coeff j₀ = c j₀ := by simp [P, Finsupp.single_apply, Fin.val_inj]
          exact hj₀ (hc0.symm.trans (by rw [hP0, Polynomial.coeff_zero]; rfl))
        have haeval : Polynomial.aeval ξ P = ∑ j : Fin (k' + 2), (c j : ℝ) * ξ ^ (j : ℕ) :=
          by simp [P, map_sum, Polynomial.aeval_monomial]
        exact hξ ⟨P, hP_ne, haeval.trans h0⟩
    let T : Finset ℝ :=
      insert 1 (hS_fin.toFinset.image (fun c ↦ |∑ j : Fin (k' + 2), (c j : ℝ) * ξ ^ (j : ℕ)|))
    have hT_ne : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    let δ : ℝ := T.min' hT_ne / 2
    have hT_pos : ∀ x ∈ T, 0 < x := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact zero_lt_one
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        exact hval_pos c (hS_fin.mem_toFinset.mp hc)
    have hδ_pos : 0 < δ := half_pos (hT_pos _ (Finset.min'_mem T hT_ne))
    have hδ_lt_one : δ < 1 := by
      have := Finset.min'_le T 1 (Finset.mem_insert_self _ _); dsimp [δ]; linarith
    have hlogH : 0 < Real.log H := Real.log_pos hH
    let r : ℝ := -Real.log δ / Real.log H
    have hrpow_eq : H ^ (-r) = δ := by
      rw [Real.rpow_def_of_pos hH0,
        show Real.log H * (-r) = Real.log δ by dsimp [r]; field_simp [hlogH.ne'],
        Real.exp_log hδ_pos]
    refine ⟨r, div_pos (neg_pos.mpr (Real.log_neg hδ_pos hδ_lt_one)) hlogH, fun c hc0 hcH ↦ ?_⟩
    rw [hrpow_eq]
    by_cases hle1 : |∑ j : Fin (k' + 2), (c j : ℝ) * ξ ^ (j : ℕ)| ≤ 1
    · have hmemT : |∑ j : Fin (k' + 2), (c j : ℝ) * ξ ^ (j : ℕ)| ∈ T := Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (hS_fin.mem_toFinset.mpr ⟨hc0, hcH, hle1⟩))
      have hmin_le := Finset.min'_le T _ hmemT
      have hmin_pos := hT_pos _ (Finset.min'_mem T hT_ne); dsimp [δ]; linarith
    · exact hδ_lt_one.trans (not_le.mp hle1)

/-- Constructor for membership in `Real.transcendenceExponentSet`. -/
theorem mem_transcendenceExponentSet_of_forall_gt {ξ H r : ℝ} {k : ℕ} (hr : 0 < r)
    (h : ∀ c : Fin (k + 1) → ℤ, c ≠ 0 → (∀ i : Fin k, |(c i.succ : ℝ)| ≤ H) →
      H ^ (-r) < |∑ j : Fin (k + 1), (c j : ℝ) * ξ ^ (j : ℕ)|) :
    r ∈ transcendenceExponentSet ξ k H :=
  ⟨hr, h⟩

/-- Upward closure of `Real.transcendenceExponentSet` when $1 \le H$. -/
theorem mem_transcendenceExponentSet_of_le {ξ H r₀ r : ℝ} {k : ℕ} (hH : 1 ≤ H)
    (hr₀ : r₀ ∈ transcendenceExponentSet ξ k H) (hrr : r₀ ≤ r) :
    r ∈ transcendenceExponentSet ξ k H :=
  ⟨hr₀.1.trans_le hrr, fun c hc0 hcH ↦
    (Real.rpow_le_rpow_of_exponent_le hH (neg_le_neg hrr)).trans_lt (hr₀.2 c hc0 hcH)⟩

/-- If $r \in$ `Real.transcendenceExponentSet ξ k H`, then
`Real.transcendenceExponentAt ξ k H ≤ r`. -/
theorem transcendenceExponentAt_le_of_mem {ξ H r : ℝ} {k : ℕ}
    (hr : r ∈ transcendenceExponentSet ξ k H) : transcendenceExponentAt ξ k H ≤ r :=
  csInf_le (bddBelow_transcendenceExponentSet ξ k H) hr

/-- Upper bound on `Real.transcendenceExponentAt` from a uniform lower bound at exponent $r > 0$. -/
theorem transcendenceExponentAt_le_of_forall_gt {ξ H r : ℝ} {k : ℕ} (hr : 0 < r)
    (h : ∀ c : Fin (k + 1) → ℤ, c ≠ 0 → (∀ i : Fin k, |(c i.succ : ℝ)| ≤ H) →
      H ^ (-r) < |∑ j : Fin (k + 1), (c j : ℝ) * ξ ^ (j : ℕ)|) :
    transcendenceExponentAt ξ k H ≤ r :=
  transcendenceExponentAt_le_of_mem (mem_transcendenceExponentSet_of_forall_gt hr h)

/-- Lower bound $H^{-r} < |\sum_{j=0}^k c_j \xi^j|$ for $r \ge r_0$ with
$r_0 \in$ `Real.transcendenceExponentSet ξ k H` and $H \ge 1$. -/
theorem abs_sum_int_mul_pow_gt_of_le_of_mem {ξ H r₀ r : ℝ} {k : ℕ} (hH : 1 ≤ H)
    (hr₀ : r₀ ∈ transcendenceExponentSet ξ k H) (hrr : r₀ ≤ r) {c : Fin (k + 1) → ℤ}
    (hc0 : c ≠ 0) (hcH : ∀ i : Fin k, |(c i.succ : ℝ)| ≤ H) :
    H ^ (-r) < |∑ j : Fin (k + 1), (c j : ℝ) * ξ ^ (j : ℕ)| :=
  (mem_transcendenceExponentSet_of_le hH hr₀ hrr).2 c hc0 hcH

/-- Lower bound $H^{-r} < |\sum_{j=0}^k c_j \xi^j|$ whenever
`Real.transcendenceExponentAt ξ k H < r`, $\xi$ is transcendental over $\mathbb{Z}$,
$k \ge 1$, and $H > 1$. -/
theorem abs_sum_int_mul_pow_gt_of_transcendenceExponentAt_lt {ξ H r : ℝ} (hξ : Transcendental ℤ ξ)
    {k : ℕ} (hk : 1 ≤ k) (hH : 1 < H) (hr : transcendenceExponentAt ξ k H < r)
    {c : Fin (k + 1) → ℤ} (hc0 : c ≠ 0) (hcH : ∀ i : Fin k, |(c i.succ : ℝ)| ≤ H) :
    H ^ (-r) < |∑ j : Fin (k + 1), (c j : ℝ) * ξ ^ (j : ℕ)| :=
  let ⟨_, hr₀_mem, hr₀_lt⟩ := exists_lt_of_csInf_lt
    (nonempty_transcendenceExponentSet hξ hk hH) hr
  abs_sum_int_mul_pow_gt_of_le_of_mem hH.le hr₀_mem hr₀_lt.le hc0 hcH

/-- Specialization of `Real.abs_sum_int_mul_pow_gt_of_transcendenceExponentAt_lt` when all
coefficients including $c_0$ satisfy $|c_j| \le H$. -/
theorem abs_sum_int_mul_pow_gt_of_transcendenceExponentAt_lt_of_forall {ξ H r : ℝ}
    (hξ : Transcendental ℤ ξ) {k : ℕ} (hk : 1 ≤ k) (hH : 1 < H)
    (hr : transcendenceExponentAt ξ k H < r) {c : Fin (k + 1) → ℤ} (hc0 : c ≠ 0)
    (hcH : ∀ j : Fin (k + 1), |(c j : ℝ)| ≤ H) :
    H ^ (-r) < |∑ j : Fin (k + 1), (c j : ℝ) * ξ ^ (j : ℕ)| :=
  abs_sum_int_mul_pow_gt_of_transcendenceExponentAt_lt hξ hk hH hr hc0 fun i ↦ hcH i.succ

/-- Polynomial specialization of `Real.abs_sum_int_mul_pow_gt_of_transcendenceExponentAt_lt`:
for any nonzero $P \in \mathbb{Z}[X]$ with $\deg P \le k$ and $|P_i| \le H$ for all
$1 \le i \le k$, one has $H^{-r} < |P(\xi)|$ whenever `Real.transcendenceExponentAt ξ k H < r`. -/
theorem abs_aeval_gt_of_transcendenceExponentAt_lt {ξ H r : ℝ} (hξ : Transcendental ℤ ξ)
    {k : ℕ} (hk : 1 ≤ k) (hH : 1 < H) (hr : transcendenceExponentAt ξ k H < r)
    {P : ℤ[X]} (hP0 : P ≠ 0) (hdeg : P.natDegree ≤ k)
    (hPH : ∀ i ∈ Finset.Icc 1 k, |(P.coeff i : ℝ)| ≤ H) :
    H ^ (-r) < |Polynomial.aeval ξ P| := by
  let c : Fin (k + 1) → ℤ := fun j ↦ P.coeff j
  have hc0 : c ≠ 0 := fun hc ↦ hP0 <| by
    ext n; by_cases hn : n ≤ k
    · exact congrFun hc ⟨n, Nat.lt_succ_of_le hn⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (not_le.mp hn))
  have hcH : ∀ i : Fin k, |(c i.succ : ℝ)| ≤ H :=
    fun i ↦ hPH (i.val + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩)
  have hsum : ∑ j : Fin (k + 1), (c j : ℝ) * ξ ^ (j : ℕ) = Polynomial.aeval ξ P := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [c]
  rw [← hsum]; exact abs_sum_int_mul_pow_gt_of_transcendenceExponentAt_lt hξ hk hH hr hc0 hcH

/-- Polynomial specialization of `Real.abs_aeval_gt_of_transcendenceExponentAt_lt` when all
coefficients of $P$ satisfy $|P_i| \le H$. -/
theorem abs_aeval_gt_of_transcendenceExponentAt_lt_of_forall {ξ H r : ℝ}
    (hξ : Transcendental ℤ ξ) {k : ℕ} (hk : 1 ≤ k) (hH : 1 < H)
    (hr : transcendenceExponentAt ξ k H < r) {P : ℤ[X]} (hP0 : P ≠ 0) (hdeg : P.natDegree ≤ k)
    (hPH : ∀ i : ℕ, |(P.coeff i : ℝ)| ≤ H) : H ^ (-r) < |Polynomial.aeval ξ P| :=
  abs_aeval_gt_of_transcendenceExponentAt_lt hξ hk hH hr hP0 hdeg fun i _ ↦ hPH i

/-- Lower bound $H^{-r} < |\sum_{j=0}^k c_j \xi^j|$ deduced from
`Real.IsTranscendenceMeasureFrom ξ H₀ ω`. -/
theorem abs_sum_int_mul_pow_gt_of_isTranscendenceMeasureFrom_lt {ξ H r : ℝ} {k : ℕ}
    {H₀ : ℕ → ℝ} {ω : ℕ → ℝ → ℝ} (hξ : Transcendental ℤ ξ)
    (hmeas : IsTranscendenceMeasureFrom ξ H₀ ω) (hk : 1 ≤ k) (hH : 1 < H) (hH₀ : H₀ k ≤ H)
    (hr : ω k H < r) {c : Fin (k + 1) → ℤ} (hc0 : c ≠ 0)
    (hcH : ∀ i : Fin k, |(c i.succ : ℝ)| ≤ H) :
    H ^ (-r) < |∑ j : Fin (k + 1), (c j : ℝ) * ξ ^ (j : ℕ)| :=
  abs_sum_int_mul_pow_gt_of_transcendenceExponentAt_lt hξ hk hH
    ((hmeas k hk H hH₀).trans_lt hr) hc0 hcH

/-- Polynomial lower bound $H^{-r} < |P(\xi)|$ deduced from `Real.IsTranscendenceMeasureFrom`. -/
theorem abs_aeval_gt_of_isTranscendenceMeasureFrom_lt {ξ H r : ℝ} {k : ℕ}
    {H₀ : ℕ → ℝ} {ω : ℕ → ℝ → ℝ} (hξ : Transcendental ℤ ξ)
    (hmeas : IsTranscendenceMeasureFrom ξ H₀ ω) (hk : 1 ≤ k) (hH : 1 < H) (hH₀ : H₀ k ≤ H)
    (hr : ω k H < r) {P : ℤ[X]} (hP0 : P ≠ 0) (hdeg : P.natDegree ≤ k)
    (hPH : ∀ i ∈ Finset.Icc 1 k, |(P.coeff i : ℝ)| ≤ H) : H ^ (-r) < |Polynomial.aeval ξ P| :=
  abs_aeval_gt_of_transcendenceExponentAt_lt hξ hk hH ((hmeas k hk H hH₀).trans_lt hr) hP0 hdeg hPH

end Real

namespace TauCeti

/-- Dirichlet's lower bound $k \le w_k(\xi)$ for any real $\xi$ transcendental over $\mathbb{Z}$.
-/
theorem natCast_le_mahlerExponent_of_transcendental_int {ξ : ℝ} (hξ : Transcendental ℤ ξ)
    (k : ℕ) : (k : ℝ≥0∞) ≤ mahlerExponent k ξ :=
  (transcendental_int_iff_transcendental_rat.mp hξ).natCast_le_mahlerExponent k

/-- Asymptotic upper bound on `TauCeti.mahlerExponent` from `Real.transcendenceExponentAt`. -/
theorem mahlerExponent_le_of_transcendenceExponentAt {ξ μ : ℝ} {k : ℕ}
    (hξ : Transcendental ℤ ξ) (hk : 1 ≤ k) (hμ : 0 ≤ μ)
    (hω : ∀ ε > 0, ∀ᶠ H : ℝ in Filter.atTop, Real.transcendenceExponentAt ξ k H ≤ μ + ε) :
    mahlerExponent k ξ ≤ ENNReal.ofReal μ := by
  rw [mahlerExponent_def, linearFormExponent_le_iff]
  intro w hw
  by_cases hwμ : w ≤ μ
  · rcases le_or_gt w 0 with hw0 | _
    · simp [ENNReal.ofReal_of_nonpos hw0]
    · exact (ENNReal.ofReal_le_ofReal_iff hμ).mpr hwμ
  · exfalso; have hμw : μ < w := not_le.mp hwμ
    let ε : ℝ := (w - μ) / 2
    obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp (hω ε (by dsimp [ε]; linarith))
    let R : ℝ := max H₀ 1; let B : ℤ := ⌈R⌉
    have hfin : (Metric.closedBall (0 : ℤ × (Fin k → ℤ)) R).Finite := by
      refine ((Set.finite_Icc (-B) B).prod
        (Set.Finite.pi' fun _ : Fin k ↦ Set.finite_Icc (-B) B)).subset fun y hy ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hB : R ≤ (B : ℝ) := Int.le_ceil R
      have hy1 : |(y.1 : ℝ)| ≤ (B : ℝ) :=
        by rw [← Int.norm_eq_abs]; exact (norm_fst_le y).trans (hy.trans hB)
      have hy2 : ∀ i : Fin k, |(y.2 i : ℝ)| ≤ (B : ℝ) := fun i ↦ by
        rw [← Int.norm_eq_abs]
        exact ((norm_le_pi_norm y.2 i).trans (norm_snd_le y)).trans (hy.trans hB)
      exact ⟨⟨by exact_mod_cast (abs_le.mp hy1).1, by exact_mod_cast (abs_le.mp hy1).2⟩,
        fun i ↦ ⟨by exact_mod_cast (abs_le.mp (hy2 i)).1,
          by exact_mod_cast (abs_le.mp (hy2 i)).2⟩⟩
    obtain ⟨x, hxS, hx_not⟩ := (hw.sdiff hfin).nonempty
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx_not
    let H : ℝ := ‖x‖; let r : ℝ := μ + (w - μ) * (3 / 4)
    have hH1 : 1 < H := (le_max_right H₀ 1).trans_lt hx_not
    have htr_lt : Real.transcendenceExponentAt ξ k H < r :=
      (hH₀ H ((le_max_left H₀ 1).trans_lt hx_not).le).trans_lt (by dsimp [ε, r]; linarith)
    let c : Fin (k + 1) → ℤ := Fin.cons x.1 x.2
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      have : H = 0 := by dsimp [H]; rw [h0, norm_zero]
      linarith
    have hc0 : c ≠ 0 := fun hc ↦ hx_ne <| by ext; exacts [congrFun hc 0, congrFun hc (Fin.succ _)]
    have hcH : ∀ i : Fin k, |(c i.succ : ℝ)| ≤ H := fun i ↦ by
      change |(x.2 i : ℝ)| ≤ ‖x‖; rw [← Int.norm_eq_abs]
      exact (norm_le_pi_norm x.2 i).trans (norm_snd_le x)
    have hgt := Real.abs_sum_int_mul_pow_gt_of_transcendenceExponentAt_lt hξ hk hH1 htr_lt hc0 hcH
    have hsum : ∑ j : Fin (k + 1), (c j : ℝ) * ξ ^ (j : ℕ) =
        (x.1 : ℝ) + ∑ i : Fin k, (x.2 i : ℝ) * ξ ^ (i.val + 1) :=
      by rw [Fin.sum_univ_succ]; simp [c]
    rw [hsum] at hgt
    have hle := (mem_linearFormApproximations.mp hxS).2
    have hrpow_lt : H ^ (-w) < H ^ (-r) :=
      Real.rpow_lt_rpow_of_exponent_lt hH1 (by dsimp [r]; linarith)
    linarith

/-- Asymptotic upper bound on `TauCeti.mahlerExponent` from `Real.IsTranscendenceMeasureFrom`. -/
theorem mahlerExponent_le_of_isTranscendenceMeasureFrom {ξ μ : ℝ} {k : ℕ} {H₀ : ℕ → ℝ}
    {ω : ℕ → ℝ → ℝ} (hξ : Transcendental ℤ ξ) (hk : 1 ≤ k) (hμ : 0 ≤ μ)
    (hmeas : Real.IsTranscendenceMeasureFrom ξ H₀ ω)
    (hlim : ∀ ε > 0, ∀ᶠ H : ℝ in Filter.atTop, ω k H ≤ μ + ε) :
    mahlerExponent k ξ ≤ ENNReal.ofReal μ :=
  mahlerExponent_le_of_transcendenceExponentAt hξ hk hμ fun ε hε ↦ by
    filter_upwards [eventually_ge_atTop (H₀ k), hlim ε hε] with H hH₀ hω
    exact (hmeas k hk H hH₀).trans hω

/-- Exact evaluation $w_k(\xi) = k$ from `Real.transcendenceExponentAt`. -/
theorem mahlerExponent_eq_natCast_of_transcendenceExponentAt {ξ : ℝ} {k : ℕ}
    (hξ : Transcendental ℤ ξ) (hk : 1 ≤ k)
    (hω : ∀ ε > 0, ∀ᶠ H : ℝ in Filter.atTop, Real.transcendenceExponentAt ξ k H ≤ (k : ℝ) + ε) :
    mahlerExponent k ξ = k := by
  refine le_antisymm ?_ (natCast_le_mahlerExponent_of_transcendental_int hξ k)
  simpa using mahlerExponent_le_of_transcendenceExponentAt hξ hk (Nat.cast_nonneg k) hω

/-- Exact evaluation $w_k(\xi) = k$ deduced from `Real.IsTranscendenceMeasureFrom`. -/
theorem mahlerExponent_eq_natCast_of_isTranscendenceMeasureFrom {ξ : ℝ} {k : ℕ}
    {H₀ : ℕ → ℝ} {ω : ℕ → ℝ → ℝ} (hξ : Transcendental ℤ ξ) (hk : 1 ≤ k)
    (hmeas : Real.IsTranscendenceMeasureFrom ξ H₀ ω)
    (hlim : ∀ ε > 0, ∀ᶠ H : ℝ in Filter.atTop, ω k H ≤ (k : ℝ) + ε) :
    mahlerExponent k ξ = k := by
  refine le_antisymm ?_ (natCast_le_mahlerExponent_of_transcendental_int hξ k)
  simpa using mahlerExponent_le_of_isTranscendenceMeasureFrom hξ hk (Nat.cast_nonneg k) hmeas hlim

/-- Upper bound on Mahler's normalized growth order $w(\xi) \le C$ from
`Real.transcendenceExponentAt`. -/
theorem mahlerOrder_le_of_transcendenceExponentAt {ξ C : ℝ} (hξ : Transcendental ℤ ξ)
    (hC : 0 ≤ C) (hω : ∀ᶠ k : ℕ in Filter.atTop, ∀ ε > 0, ∀ᶠ H : ℝ in Filter.atTop,
      Real.transcendenceExponentAt ξ k H ≤ C * k + ε) :
    mahlerOrder ξ ≤ ENNReal.ofReal C := by
  rw [mahlerOrder_def]; refine Filter.limsup_le_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop 1, hω] with k hk hωk
  have hmk := mahlerExponent_le_of_transcendenceExponentAt hξ hk
    (mul_nonneg hC (Nat.cast_nonneg k)) hωk
  rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
    (Or.inl (ENNReal.natCast_ne_top k))]
  exact hmk.trans_eq (by rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_natCast])

/-- Criterion for a transcendental real number to be a Mahler $S$-number from
`Real.transcendenceExponentAt`. -/
theorem isMahlerSNumber_of_transcendenceExponentAt {ξ C : ℝ} (hξ : Transcendental ℤ ξ)
    (hC : 0 ≤ C) (hω : ∀ᶠ k : ℕ in Filter.atTop, ∀ ε > 0, ∀ᶠ H : ℝ in Filter.atTop,
      Real.transcendenceExponentAt ξ k H ≤ C * k + ε) :
    IsMahlerSNumber ξ := by
  rw [isMahlerSNumber_iff]
  exact ⟨zero_lt_one.trans_le (transcendental_int_iff_transcendental_rat.mp hξ).one_le_mahlerOrder,
    (mahlerOrder_le_of_transcendenceExponentAt hξ hC hω).trans_lt ENNReal.ofReal_lt_top⟩

/-- Criterion for `TauCeti.IsMahlerSNumber` deduced from `Real.IsTranscendenceMeasureFrom`. -/
theorem isMahlerSNumber_of_isTranscendenceMeasureFrom {ξ C : ℝ} {H₀ : ℕ → ℝ} {ω : ℕ → ℝ → ℝ}
    (hξ : Transcendental ℤ ξ) (hC : 0 ≤ C) (hmeas : Real.IsTranscendenceMeasureFrom ξ H₀ ω)
    (hlim : ∀ᶠ k : ℕ in Filter.atTop,
      ∀ ε > 0, ∀ᶠ H : ℝ in Filter.atTop, ω k H ≤ C * k + ε) :
    IsMahlerSNumber ξ :=
  isMahlerSNumber_of_transcendenceExponentAt hξ hC <| by
    filter_upwards [eventually_ge_atTop 1, hlim] with k hk hlimk ε hε
    filter_upwards [eventually_ge_atTop (H₀ k), hlimk ε hε] with H hH₀ hω
    exact (hmeas k hk H hH₀).trans hω

end TauCeti

end TranscendenceMeasure

section InvMulLogBound

namespace Real

private lemma antitoneOn_log_div_self :
    AntitoneOn (fun t : ℝ ↦ Real.log t / t) (Set.Ici (Real.exp 1)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 1)) ?_ ?_ ?_
  · exact ContinuousOn.div
      (Real.continuousOn_log.mono fun _ ht ↦ ((Real.exp_pos 1).trans_le ht).ne')
      continuousOn_id fun _ ht ↦ ((Real.exp_pos 1).trans_le ht).ne'
  · refine DifferentiableOn.div (Real.differentiableOn_log.mono fun t ht ↦ ?_)
      differentiableOn_id fun t ht ↦ ?_
    all_goals rw [interior_Ici] at ht; exact ((Real.exp_pos 1).trans (Set.mem_Ioi.mp ht)).ne'
  · intro t ht; rw [interior_Ici, Set.mem_Ioi] at ht
    have ht0 : 0 < t := (Real.exp_pos 1).trans ht
    have hderiv : HasDerivAt (fun u : ℝ ↦ Real.log u / u) ((t⁻¹ * t - Real.log t * 1) / t ^ 2) t :=
      (Real.hasDerivAt_log ht0.ne').div (hasDerivAt_id t) ht0.ne'
    rw [hderiv.deriv, inv_mul_cancel₀ ht0.ne', mul_one]
    have hlog1 : 1 ≤ Real.log t :=
      by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ht.le
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog1) (sq_nonneg t)

/-- Quantitative upper bound on `Real.invMulLog`: for every $s \ge e$ and $y \ge s e^s$,
`Real.invMulLog y ≤ (1 + Real.log s / s) * (y / Real.log y)`. -/
theorem invMulLog_le_one_add_log_div_mul {s y : ℝ} (hs : Real.exp 1 ≤ s)
    (hy : s * Real.exp s ≤ y) :
    Real.invMulLog y ≤ (1 + Real.log s / s) * (y / Real.log y) := by
  have hs_pos : 0 < s := (Real.exp_pos 1).trans_le hs
  have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos hs_pos (Real.exp_pos s)) hy
  have hy_gt_exp : Real.exp 1 < y := lt_of_le_of_lt hs
    (lt_of_lt_of_le (lt_mul_of_one_lt_right hs_pos (Real.one_lt_exp_iff.mpr hs_pos)) hy)
  have hlogy_pos : 0 < Real.log y :=
    lt_trans zero_lt_one (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hy_gt_exp)
  let w : ℝ := Real.invMulLog y
  have hw_eq : w = Real.exp (Real.lambertW y) := Real.invMulLog_eq_exp_lambertW hy_pos
  have hs_le_logw : s ≤ Real.log w := by
    rw [hw_eq, Real.log_exp, ← Real.lambertW_mul_exp_self (w := s) (by linarith)]
    exact Real.lambertW_monoOn
      (le_trans (neg_nonpos.mpr (Real.exp_pos (-1)).le) (mul_pos hs_pos (Real.exp_pos s)).le)
      (le_trans (neg_nonpos.mpr (Real.exp_pos (-1)).le) hy_pos.le) hy
  have hlogw_pos : 0 < Real.log w := hs_pos.trans_le hs_le_logw
  have hw_pos : 0 < w := by rw [hw_eq]; exact Real.exp_pos _
  have hmul : w * Real.log w = y :=
    by simpa [w, Real.mulLog_apply] using Real.mulLog_invMulLog hy_pos
  have hlogy_eq : Real.log y = Real.log w + Real.log (Real.log w) :=
    by rw [← hmul, Real.log_mul hw_pos.ne' hlogw_pos.ne']
  have hratio_le := antitoneOn_log_div_self hs (hs.trans hs_le_logw) hs_le_logw
  have hprod_eq : w * Real.log y = y * (1 + Real.log (Real.log w) / Real.log w) := by
    rw [hlogy_eq, ← hmul]; field_simp [hlogw_pos.ne']
  have hprod_le : w * Real.log y ≤ y * (1 + Real.log s / s) := hprod_eq.le.trans (by gcongr)
  rw [mul_comm (1 + Real.log s / s), div_mul_eq_mul_div]; exact (le_div_iff₀ hlogy_pos).mpr hprod_le

end Real

end InvMulLogBound

section SimultaneousCriterion

namespace Real

private lemma exists_row_mulVec_ne_zero_of_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : M.det ≠ 0) {v : Fin n → ℤ} (hv : v ≠ 0) :
    ∃ u : Fin n, ∑ j : Fin n, M u j * v j ≠ 0 := by
  by_contra h; push Not at h
  have hmul : M.mulVec v = 0 := by ext u; simpa [Matrix.mulVec, dotProduct] using h u
  have hadj : M.det • v = 0 := by
    rw [← Matrix.one_mulVec v, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul, ← Matrix.mulVec_mulVec,
      hmul, Matrix.mulVec_zero]
  apply hv; ext j; simpa [hM] using congrFun hadj j

private lemma mulLog_add_one_sub_mulLog_le {z s : ℝ} (hz : Real.exp s ≤ z) :
    (z + 1) * Real.log (z + 1) - z * Real.log z ≤ 1 + Real.log z + Real.exp (-s) := by
  have hz_pos : 0 < z := (Real.exp_pos s).trans_le hz
  have hlog_sub : Real.log (z + 1) - Real.log z = Real.log (1 + 1 / z) :=
    by rw [← Real.log_div (by linarith) hz_pos.ne']; congr 1; field_simp [hz_pos.ne']
  have hlog_le : Real.log (1 + 1 / z) ≤ 1 / z :=
    by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / z by positivity)]
  have hinv_le : 1 / z ≤ Real.exp (-s) :=
    by rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos s) hz
  calc (z + 1) * Real.log (z + 1) - z * Real.log z
      = z * Real.log (1 + 1 / z) + Real.log z + Real.log (1 + 1 / z) := by rw [← hlog_sub]; ring
    _ ≤ z * (1 / z) + Real.log z + Real.exp (-s) := by gcongr; exact hlog_le.trans hinv_le
    _ = 1 + Real.log z + Real.exp (-s) := by rw [mul_one_div_cancel hz_pos.ne']

/-- **Ernvall-Hytönen–Matala-aho–Seppälä simultaneous-approximation linear-form criterion**
(product form): given invertible integer matrices $B(\ell)$ satisfying
$|B_{u, 0}(\ell)| \le \exp(a \ell \log \ell + b \ell)$ and
$\sum_{j=1}^m |B_{u, 0}(\ell)\Theta_j + B_{u, j}(\ell)| \le \exp(-c \ell \log \ell + d \ell)$ for
$\ell \ge \exp s$, any nonzero integer vector $\lambda \in \mathbb{Z}^{m+1}$ with
$\max_{1 \le j \le m} |\lambda_j| \le H$ and $(c - d / s) \exp(s) s \le \log(2 H)$ satisfies
$1 < |\lambda_0 + \sum_{j=1}^m \lambda_j \Theta_j| \cdot 2 (2H)^{a/c} \exp(B z + a \log z + D)$. -/
theorem one_lt_abs_linearForm_mul_of_simultaneous_bounds {m : ℕ} (hm : 1 ≤ m)
    (Θ : Fin m → ℝ) (B : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    {a b c d s : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d) (hs : 1 ≤ s)
    (hv : 0 < c - d / s)
    (hdet : ∀ ℓ : ℕ, Real.exp s ≤ (ℓ : ℝ) → (B ℓ).det ≠ 0)
    (hB0 : ∀ ℓ : ℕ, Real.exp s ≤ (ℓ : ℝ) → ∀ u : Fin (m + 1),
      |(B ℓ u 0 : ℝ)| ≤ Real.exp (a * (ℓ : ℝ) * Real.log (ℓ : ℝ) + b * (ℓ : ℝ)))
    (hL : ∀ ℓ : ℕ, Real.exp s ≤ (ℓ : ℝ) → ∀ u : Fin (m + 1),
      ∑ j : Fin m, |(B ℓ u 0 : ℝ) * Θ j + (B ℓ u j.succ : ℝ)| ≤
        Real.exp (-c * (ℓ : ℝ) * Real.log (ℓ : ℝ) + d * (ℓ : ℝ)))
    {H : ℝ} (hH_pos : 0 < H)
    (hH : (c - d / s) * Real.exp s * s ≤ Real.log (2 * H))
    {lam : Fin (m + 1) → ℤ} (hlam0 : lam ≠ 0)
    (hlamH : ∀ j : Fin m, |(lam j.succ : ℝ)| ≤ H) :
    let v : ℝ := c - d / s
    let B_param : ℝ := b + a * d / c
    let D_param : ℝ := a + b + a * Real.exp (-s)
    let z : ℝ := Real.invMulLog (Real.log (2 * H) / v)
    1 < |(lam 0 : ℝ) + ∑ j : Fin m, (lam j.succ : ℝ) * Θ j| *
      (2 * (2 * H) ^ (a / c) * Real.exp (B_param * z + a * Real.log z + D_param)) := by
  by_cases hm0 : m = 0
  · exact absurd hm0 (by omega)
  · let v : ℝ := c - d / s; let B_param : ℝ := b + a * d / c
    let D_param : ℝ := a + b + a * Real.exp (-s); let h₁ : ℝ := Real.exp s
    let y : ℝ := Real.log (2 * H) / v; let z : ℝ := Real.invMulLog y
    have hs_pos : 0 < s := zero_lt_one.trans_le hs
    have hh₁_gt_one : 1 < h₁ := Real.one_lt_exp_iff.mpr hs_pos
    have hlogh₁ : Real.log h₁ = s := Real.log_exp s
    have hy_ge : Real.mulLog h₁ ≤ y :=
      by rw [Real.mulLog_apply, hlogh₁]; exact (le_div_iff₀ hv).mpr (by linarith [hH])
    have hy_pos : 0 < y := lt_of_lt_of_le
      (by rw [Real.mulLog_apply, hlogh₁]; exact mul_pos (Real.exp_pos s) hs_pos) hy_ge
    have hz_ge : h₁ ≤ z :=
      (Real.invMulLog_mulLog hh₁_gt_one).symm.trans_le (Real.strictMonoOn_invMulLog.monotoneOn
        (by rw [Real.mulLog_apply, hlogh₁]; exact mul_pos (Real.exp_pos s) hs_pos) hy_pos hy_ge)
    have hlogz_ge : s ≤ Real.log z :=
      by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos s) hz_ge
    have hlogz_pos : 0 < Real.log z := hs_pos.trans_le hlogz_ge
    let f : ℝ → ℝ := fun t ↦ c * t * Real.log t - d * t
    have hf_cont_ici : ContinuousOn f (Set.Ici h₁) := ContinuousOn.sub
      ((continuousOn_const.mul continuousOn_id).mul
        (Real.continuousOn_log.mono fun _ ht ↦ ((Real.exp_pos s).trans_le ht).ne'))
      (continuousOn_const.mul continuousOn_id)
    have hf_strictMono : StrictMonoOn f (Set.Ici h₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici h₁) hf_cont_ici fun t ht ↦ ?_
      rw [interior_Ici, Set.mem_Ioi] at ht; have ht0 : 0 < t := (Real.exp_pos s).trans ht
      have hderiv : HasDerivAt f (c * 1 * Real.log t + c * t * t⁻¹ - d * 1) t := by
        convert (((hasDerivAt_id t).const_mul c).mul (Real.hasDerivAt_log ht0.ne')).sub
          ((hasDerivAt_id t).const_mul d) using 1
        · ext u; simp [f]
        · rfl
      rw [hderiv.deriv, mul_one, mul_one, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one]
      have hlogt : s < Real.log t :=
        by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos s) ht
      have hcs : d < c * s := by
        have := mul_pos hs_pos hv; have : s * (c - d / s) = c * s - d := by field_simp [hs_pos.ne']
        linarith
      nlinarith
    have hf_h₁ : f h₁ ≤ Real.log (2 * H) := by
      have : f h₁ = (c - d / s) * h₁ * s := by dsimp [f]; rw [hlogh₁]; field_simp [hs_pos.ne']
      linarith [hH]
    have hf_z : Real.log (2 * H) ≤ f z := by
      have hv_le_z : v ≤ c - d / Real.log z :=
        by dsimp [v]; linarith [div_le_div_of_nonneg_left hd hs_pos hlogz_ge]
      calc Real.log (2 * H) = v * (z * Real.log z) := by
            rw [← Real.mulLog_apply, Real.mulLog_invMulLog hy_pos, mul_div_cancel₀ _ hv.ne']
        _ ≤ (c - d / Real.log z) * (z * Real.log z) :=
            mul_le_mul_of_nonneg_right hv_le_z
              (mul_nonneg ((Real.exp_pos s).trans_le hz_ge).le hlogz_pos.le)
        _ = f z := by dsimp [f]; field_simp [hlogz_pos.ne']
    obtain ⟨w, hwIcc, hw_eq⟩ :=
      intermediate_value_Icc hz_ge (hf_cont_ici.mono (fun _ hx ↦ hx.1)) ⟨hf_h₁, hf_z⟩
    have hw_ge : h₁ ≤ w := hwIcc.1; have hw_le_z : w ≤ z := hwIcc.2
    have hw_pos : 0 < w := (Real.exp_pos s).trans_le hw_ge
    let ℓ : ℕ := Nat.floor w + 1
    have hw_lt_ℓ : w < (ℓ : ℝ) := by dsimp [ℓ]; exact_mod_cast Nat.lt_floor_add_one w
    have hℓ_le : (ℓ : ℝ) ≤ w + 1 := by dsimp [ℓ]; push_cast; linarith [Nat.floor_le hw_pos.le]
    have hℓ_ge_exp : Real.exp s ≤ (ℓ : ℝ) := hw_ge.trans hw_lt_ℓ.le
    have hℓ_gt_one : 1 < (ℓ : ℝ) := hh₁_gt_one.trans_le hℓ_ge_exp
    have h2H_lt_exp : 2 * H < Real.exp (c * (ℓ : ℝ) * Real.log (ℓ : ℝ) - d * (ℓ : ℝ)) :=
      (Real.log_lt_iff_lt_exp (by positivity)).mp (hw_eq ▸ hf_strictMono hw_ge hℓ_ge_exp hw_lt_ℓ)
    have hH_err_lt : H * Real.exp (-c * (ℓ : ℝ) * Real.log (ℓ : ℝ) + d * (ℓ : ℝ)) < 1 / 2 := by
      have hexp_neg : Real.exp (-c * (ℓ : ℝ) * Real.log (ℓ : ℝ) + d * (ℓ : ℝ)) =
          (Real.exp (c * (ℓ : ℝ) * Real.log (ℓ : ℝ) - d * (ℓ : ℝ)))⁻¹ :=
        by rw [← Real.exp_neg]; congr 1; ring
      rw [hexp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]; linarith
    let lam' : Fin (m + 1) → ℤ := Fin.cons (lam 0) (fun j ↦ -lam j.succ)
    have hlam'_ne : lam' ≠ 0 := fun h0 ↦ hlam0 <| by
      ext j; refine Fin.cases (congrFun h0 0) (fun i ↦ ?_) j
      have hi := congrFun h0 i.succ
      simp only [lam', Fin.cons_succ, Pi.zero_apply, neg_eq_zero] at hi; simpa using hi
    obtain ⟨u, hu⟩ := exists_row_mulVec_ne_zero_of_det_ne_zero (B ℓ) (hdet ℓ hℓ_ge_exp) hlam'_ne
    have h1_le_int : (1 : ℝ) ≤ |∑ j : Fin (m + 1), (B ℓ u j : ℝ) * (lam' j : ℝ)| :=
      by exact_mod_cast Int.one_le_abs hu
    let Λ : ℝ := (lam 0 : ℝ) + ∑ j : Fin m, (lam j.succ : ℝ) * Θ j
    have h_id : ∑ j : Fin (m + 1), (B ℓ u j : ℝ) * (lam' j : ℝ) = (B ℓ u 0 : ℝ) * Λ -
        ∑ j : Fin m, ((B ℓ u 0 : ℝ) * Θ j + (B ℓ u j.succ : ℝ)) * (lam j.succ : ℝ) := by
      rw [Fin.sum_univ_succ]; simp only [lam', Fin.cons_zero, Fin.cons_succ, Int.cast_neg, Λ]
      rw [mul_add, Finset.mul_sum]
      have hsum_eq : ∑ j : Fin m, (B ℓ u j.succ : ℝ) * -(lam j.succ : ℝ) =
          (B ℓ u 0 : ℝ) * ∑ j : Fin m, (lam j.succ : ℝ) * Θ j -
            ∑ j : Fin m, ((B ℓ u 0 : ℝ) * Θ j + (B ℓ u j.succ : ℝ)) * (lam j.succ : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_eq, ← add_sub_assoc, Finset.mul_sum]
    have h_tri : (1 : ℝ) ≤ |(B ℓ u 0 : ℝ)| * |Λ| +
        H * ∑ j : Fin m, |(B ℓ u 0 : ℝ) * Θ j + (B ℓ u j.succ : ℝ)| := by
      refine h1_le_int.trans ((by rw [h_id]; exact abs_sub _ _ :
        |∑ j : Fin (m + 1), (B ℓ u j : ℝ) * (lam' j : ℝ)| ≤ |(B ℓ u 0 : ℝ) * Λ| +
          |∑ j : Fin m, ((B ℓ u 0 : ℝ) * Θ j + (B ℓ u j.succ : ℝ)) * (lam j.succ : ℝ)|).trans ?_)
      rw [abs_mul]; refine add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, mul_comm H]; exact mul_le_mul_of_nonneg_left (hlamH j) (abs_nonneg _)
    have h_half_lt :
        (1 / 2 : ℝ) < Real.exp (a * (ℓ : ℝ) * Real.log (ℓ : ℝ) + b * (ℓ : ℝ)) * |Λ| := by
      have := mul_le_mul_of_nonneg_right (hB0 ℓ hℓ_ge_exp u) (abs_nonneg Λ)
      have := mul_le_mul_of_nonneg_left (hL ℓ hℓ_ge_exp u) hH_pos.le; linarith
    have h_exp_bound : a * (ℓ : ℝ) * Real.log (ℓ : ℝ) + b * (ℓ : ℝ) ≤
        (a / c) * Real.log (2 * H) + (B_param * z + a * Real.log z + D_param) := by
      have haw_eq : a * (w * Real.log w) = (a / c) * Real.log (2 * H) + (a * d / c) * w := by
        have hw_log : w * Real.log w = Real.log (2 * H) / c + (d / c) * w :=
          by dsimp [f] at hw_eq; field_simp [hc.ne']; linarith
        rw [hw_log]; ring
      have hℓw_diff :
          (ℓ : ℝ) * Real.log (ℓ : ℝ) - w * Real.log w ≤ 1 + Real.log w + Real.exp (-s) := by
        have hmono_diff : (ℓ : ℝ) * Real.log (ℓ : ℝ) ≤ (w + 1) * Real.log (w + 1) := by
          simpa [Real.mulLog_apply] using Real.strictMonoOn_mulLog.monotoneOn hℓ_gt_one.le
            (show (1 : ℝ) ≤ w + 1 by linarith [hh₁_gt_one.trans_le hw_ge]) hℓ_le
        linarith [mulLog_add_one_sub_mulLog_le hw_ge]
      have ha_diff := mul_le_mul_of_nonneg_left hℓw_diff ha.le
      have hb_diff := mul_le_mul_of_nonneg_left (show (ℓ : ℝ) - w ≤ 1 by linarith) hb
      have hB_nonneg : 0 ≤ B_param := by dsimp [B_param]; positivity
      have hwz_le : B_param * w + a * Real.log w ≤ B_param * z + a * Real.log z := by gcongr
      calc a * (ℓ : ℝ) * Real.log (ℓ : ℝ) + b * (ℓ : ℝ)
          = a * (w * Real.log w) + b * w + a * ((ℓ : ℝ) * Real.log (ℓ : ℝ) - w * Real.log w) +
              b * ((ℓ : ℝ) - w) := by ring
        _ ≤ (a / c) * Real.log (2 * H) + (B_param * z + a * Real.log z + D_param) :=
            by rw [haw_eq]; dsimp [B_param, D_param]; linarith
    have hexp_le : Real.exp (a * (ℓ : ℝ) * Real.log (ℓ : ℝ) + b * (ℓ : ℝ)) ≤
        (2 * H) ^ (a / c) * Real.exp (B_param * z + a * Real.log z + D_param) :=
      (Real.exp_le_exp.mpr h_exp_bound).trans_eq
        (by rw [Real.exp_add, Real.rpow_def_of_pos (by positivity), mul_comm (a / c)])
    have h_final : (1 / 2 : ℝ) <
        |Λ| * ((2 * H) ^ (a / c) * Real.exp (B_param * z + a * Real.log z + D_param)) :=
      h_half_lt.trans_le
        ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg Λ)))
    dsimp only [v, B_param, D_param, z]; linarith

/-- **Ernvall-Hytönen–Matala-aho–Seppälä simultaneous-approximation linear-form criterion**
(explicit lower-bound form): under the hypotheses of
`Real.one_lt_abs_linearForm_mul_of_simultaneous_bounds`,
$F (2H)^{-a/c - (B z + a \log z)/\log(2H)} < |\lambda_0 + \sum_{j=1}^m \lambda_j \Theta_j|$. -/
theorem abs_linearForm_gt_of_simultaneous_bounds {m : ℕ} (hm : 1 ≤ m)
    (Θ : Fin m → ℝ) (B : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    {a b c d s : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d) (hs : 1 ≤ s)
    (hv : 0 < c - d / s)
    (hdet : ∀ ℓ : ℕ, Real.exp s ≤ (ℓ : ℝ) → (B ℓ).det ≠ 0)
    (hB0 : ∀ ℓ : ℕ, Real.exp s ≤ (ℓ : ℝ) → ∀ u : Fin (m + 1),
      |(B ℓ u 0 : ℝ)| ≤ Real.exp (a * (ℓ : ℝ) * Real.log (ℓ : ℝ) + b * (ℓ : ℝ)))
    (hL : ∀ ℓ : ℕ, Real.exp s ≤ (ℓ : ℝ) → ∀ u : Fin (m + 1),
      ∑ j : Fin m, |(B ℓ u 0 : ℝ) * Θ j + (B ℓ u j.succ : ℝ)| ≤
        Real.exp (-c * (ℓ : ℝ) * Real.log (ℓ : ℝ) + d * (ℓ : ℝ)))
    {H : ℝ} (hH_pos : 0 < H) (hH : (c - d / s) * Real.exp s * s ≤ Real.log (2 * H))
    {lam : Fin (m + 1) → ℤ} (hlam0 : lam ≠ 0) (hlamH : ∀ j : Fin m, |(lam j.succ : ℝ)| ≤ H) :
    let v : ℝ := c - d / s; let B_param : ℝ := b + a * d / c
    let D_param : ℝ := a + b + a * Real.exp (-s); let F_param : ℝ := (2 * Real.exp D_param)⁻¹
    let z : ℝ := Real.invMulLog (Real.log (2 * H) / v)
    F_param * (2 * H) ^ (-a / c - (B_param * z + a * Real.log z) / Real.log (2 * H)) <
      |(lam 0 : ℝ) + ∑ j : Fin m, (lam j.succ : ℝ) * Θ j| := by
  have h1 := one_lt_abs_linearForm_mul_of_simultaneous_bounds hm Θ B ha hb hc hd hs hv hdet hB0
    hL hH_pos hH hlam0 hlamH
  dsimp only at h1 ⊢
  let v : ℝ := c - d / s; let B_param : ℝ := b + a * d / c
  let D_param : ℝ := a + b + a * Real.exp (-s); let F_param : ℝ := (2 * Real.exp D_param)⁻¹
  let z : ℝ := Real.invMulLog (Real.log (2 * H) / v)
  have hlog2H_pos : 0 < Real.log (2 * H) := by
    have := mul_pos (mul_pos hv (Real.exp_pos s)) (zero_lt_one.trans_le hs); linarith [hH]
  let E : ℝ := 2 * (2 * H) ^ (a / c) * Real.exp (B_param * z + a * Real.log z + D_param)
  have hinv_lt : E⁻¹ < |(lam 0 : ℝ) + ∑ j : Fin m, (lam j.succ : ℝ) * Θ j| :=
    (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr (by simpa [E, v, B_param, D_param, z] using h1)
  have hE_inv_eq : E⁻¹ = F_param *
      (2 * H) ^ (-a / c - (B_param * z + a * Real.log z) / Real.log (2 * H)) := by
    have hlog_id : Real.log (2 * H) * (-a / c - (B_param * z + a * Real.log z) / Real.log (2 * H)) =
        -(Real.log (2 * H) * (a / c)) - (B_param * z + a * Real.log z) := by
      field_simp [hlog2H_pos.ne']
    have hexp : Real.exp (B_param * z + a * Real.log z + D_param) =
        Real.exp (B_param * z + a * Real.log z) * Real.exp D_param := Real.exp_add _ _
    rw [Real.rpow_def_of_pos (by positivity), hlog_id, sub_eq_add_neg, Real.exp_add, Real.exp_neg,
      Real.exp_neg, ← Real.rpow_def_of_pos (by positivity)]
    dsimp [E, F_param]; rw [hexp]; simp only [mul_inv]; ring
  simpa [hE_inv_eq, v, B_param, D_param, F_param, z] using hinv_lt

/-- Threshold simplification: when $1 \le s$ and $h_0 \le \exp(s)$,
$\max(h_0, \max(e, \exp(s))) = \exp(s)$. -/
theorem max_exp_one_exp_eq_of_le {h₀ s : ℝ} (hs : 1 ≤ s) (hh₀ : h₀ ≤ Real.exp s) :
    max h₀ (max (Real.exp 1) (Real.exp s)) = Real.exp s := by
  rw [max_eq_right (Real.exp_le_exp.mpr hs), max_eq_right hh₀]

/-- Thresholded variant of `Real.one_lt_abs_linearForm_mul_of_simultaneous_bounds` where the
matrix hypotheses hold above $h_1 = \max(h_0, \max(e, \exp(s)))$ with $h_0 \le \exp(s)$. -/
theorem one_lt_abs_linearForm_mul_of_simultaneous_bounds_of_le {m : ℕ} (hm : 1 ≤ m)
    (Θ : Fin m → ℝ) (B : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    {a b c d s h₀ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d) (hs : 1 ≤ s)
    (hh₀ : h₀ ≤ Real.exp s) (hv : 0 < c - d / s)
    (hdet : ∀ ℓ : ℕ, max h₀ (max (Real.exp 1) (Real.exp s)) ≤ (ℓ : ℝ) → (B ℓ).det ≠ 0)
    (hB0 : ∀ ℓ : ℕ, max h₀ (max (Real.exp 1) (Real.exp s)) ≤ (ℓ : ℝ) → ∀ u : Fin (m + 1),
      |(B ℓ u 0 : ℝ)| ≤ Real.exp (a * (ℓ : ℝ) * Real.log (ℓ : ℝ) + b * (ℓ : ℝ)))
    (hL : ∀ ℓ : ℕ, max h₀ (max (Real.exp 1) (Real.exp s)) ≤ (ℓ : ℝ) → ∀ u : Fin (m + 1),
      ∑ j : Fin m, |(B ℓ u 0 : ℝ) * Θ j + (B ℓ u j.succ : ℝ)| ≤
        Real.exp (-c * (ℓ : ℝ) * Real.log (ℓ : ℝ) + d * (ℓ : ℝ)))
    {H : ℝ} (hH_pos : 0 < H)
    (hH : (c - d / s) * max h₀ (max (Real.exp 1) (Real.exp s)) *
        Real.log (max h₀ (max (Real.exp 1) (Real.exp s))) ≤ Real.log (2 * H))
    {lam : Fin (m + 1) → ℤ} (hlam0 : lam ≠ 0) (hlamH : ∀ j : Fin m, |(lam j.succ : ℝ)| ≤ H) :
    let v : ℝ := c - d / s; let B_param : ℝ := b + a * d / c
    let D_param : ℝ := a + b + a * Real.exp (-s); let z : ℝ := Real.invMulLog (Real.log (2 * H) / v)
    1 < |(lam 0 : ℝ) + ∑ j : Fin m, (lam j.succ : ℝ) * Θ j| *
      (2 * (2 * H) ^ (a / c) * Real.exp (B_param * z + a * Real.log z + D_param)) := by
  have hmax := max_exp_one_exp_eq_of_le hs hh₀
  rw [hmax, Real.log_exp] at hH; rw [hmax] at hdet hB0 hL
  exact one_lt_abs_linearForm_mul_of_simultaneous_bounds hm Θ B ha hb hc hd hs hv hdet hB0 hL
    hH_pos hH hlam0 hlamH

/-- Thresholded variant of `Real.abs_linearForm_gt_of_simultaneous_bounds` where the matrix
hypotheses hold above $h_1 = \max(h_0, \max(e, \exp(s)))$ with $h_0 \le \exp(s)$. -/
theorem abs_linearForm_gt_of_simultaneous_bounds_of_le {m : ℕ} (hm : 1 ≤ m)
    (Θ : Fin m → ℝ) (B : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    {a b c d s h₀ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d) (hs : 1 ≤ s)
    (hh₀ : h₀ ≤ Real.exp s) (hv : 0 < c - d / s)
    (hdet : ∀ ℓ : ℕ, max h₀ (max (Real.exp 1) (Real.exp s)) ≤ (ℓ : ℝ) → (B ℓ).det ≠ 0)
    (hB0 : ∀ ℓ : ℕ, max h₀ (max (Real.exp 1) (Real.exp s)) ≤ (ℓ : ℝ) → ∀ u : Fin (m + 1),
      |(B ℓ u 0 : ℝ)| ≤ Real.exp (a * (ℓ : ℝ) * Real.log (ℓ : ℝ) + b * (ℓ : ℝ)))
    (hL : ∀ ℓ : ℕ, max h₀ (max (Real.exp 1) (Real.exp s)) ≤ (ℓ : ℝ) → ∀ u : Fin (m + 1),
      ∑ j : Fin m, |(B ℓ u 0 : ℝ) * Θ j + (B ℓ u j.succ : ℝ)| ≤
        Real.exp (-c * (ℓ : ℝ) * Real.log (ℓ : ℝ) + d * (ℓ : ℝ)))
    {H : ℝ} (hH_pos : 0 < H)
    (hH : (c - d / s) * max h₀ (max (Real.exp 1) (Real.exp s)) *
        Real.log (max h₀ (max (Real.exp 1) (Real.exp s))) ≤ Real.log (2 * H))
    {lam : Fin (m + 1) → ℤ} (hlam0 : lam ≠ 0) (hlamH : ∀ j : Fin m, |(lam j.succ : ℝ)| ≤ H) :
    let v : ℝ := c - d / s; let B_param : ℝ := b + a * d / c
    let D_param : ℝ := a + b + a * Real.exp (-s); let F_param : ℝ := (2 * Real.exp D_param)⁻¹
    let z : ℝ := Real.invMulLog (Real.log (2 * H) / v)
    F_param * (2 * H) ^ (-a / c - (B_param * z + a * Real.log z) / Real.log (2 * H)) <
      |(lam 0 : ℝ) + ∑ j : Fin m, (lam j.succ : ℝ) * Θ j| := by
  have hmax := max_exp_one_exp_eq_of_le hs hh₀
  rw [hmax, Real.log_exp] at hH; rw [hmax] at hdet hB0 hL
  exact abs_linearForm_gt_of_simultaneous_bounds hm Θ B ha hb hc hd hs hv hdet hB0 hL hH_pos hH
    hlam0 hlamH

end Real

end SimultaneousCriterion

section SharpnessCounterexamples

namespace Real

private lemma sim_exp_one_gt_two : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9

private lemma sim_exp_one_lt_three : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)

private lemma sim_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h2 := Real.log_le_log (by norm_num)
    (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))] : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)))
  rw [Real.log_exp, one_div, Real.log_inv] at h2; linarith

private lemma sim_four_lt_log_60 : (4 : ℝ) < Real.log 60 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h4 : Real.exp 4 < 60 :=
    (by rw [← Real.exp_nat_mul]; norm_num : Real.exp 4 = (Real.exp 1) ^ 4).trans_lt
      ((pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num))
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 4) h4

private def simStepMat (m : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else (m : ℤ))

private lemma mul_simStepMat_apply (A : Matrix (Fin 2) (Fin 2) ℤ) (m : ℕ) (i : Fin 2) :
    (A * simStepMat m) i 0 = A i 1 ∧ (A * simStepMat m) i 1 = A i 0 + (m : ℤ) * A i 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, simStepMat, Matrix.of_apply]
  fin_cases i <;> simp <;> ring

private def simCounterMat (N M : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | k + 1 => simCounterMat N M k * simStepMat (if k = N then M else 2)

private lemma simCounterMat_det (N M k : ℕ) : (simCounterMat N M k).det = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp [simCounterMat]
  | succ k ih =>
    have hdet : (simStepMat (if k = N then M else 2)).det = -1 :=
      by rw [Matrix.det_fin_two]; simp [simStepMat]
    rw [simCounterMat, Matrix.det_mul, hdet, ih, pow_succ]

private lemma simCounterMat_nonneg (N M k : ℕ) (i j : Fin 2) : 0 ≤ simCounterMat N M k i j := by
  induction k generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp [simCounterMat]
  | succ k ih =>
    rw [simCounterMat]; fin_cases j
    · dsimp; rw [(mul_simStepMat_apply _ _ i).1]; exact ih i 1
    · dsimp; rw [(mul_simStepMat_apply _ _ i).2]; have := ih i 0; have := ih i 1; positivity

private lemma simCounterMat_col1_le (N M : ℕ) (hM : 2 ≤ M) (k : ℕ) :
    simCounterMat N M k 1 0 ≤ simCounterMat N M k 1 1 ∧ 1 ≤ simCounterMat N M k 1 1 := by
  induction k with
  | zero => simp [simCounterMat]
  | succ k ih =>
    rw [simCounterMat, (mul_simStepMat_apply _ _ 1).1, (mul_simStepMat_apply _ _ 1).2]
    have hm : (2 : ℤ) ≤ ↑(if k = N then M else 2) := by split_ifs <;> [exact_mod_cast hM; norm_num]
    have := simCounterMat_nonneg N M k 1 0; have := ih.2; constructor <;> nlinarith

private lemma simCounterMat_pow_le (N M : ℕ) (hM : 2 ≤ M) (k : ℕ) :
    (2 : ℝ) ^ k ≤ (simCounterMat N M k 1 1 : ℝ) := by
  induction k with
  | zero => simp [simCounterMat]
  | succ k ih =>
    rw [simCounterMat, (mul_simStepMat_apply _ _ 1).2]
    have hm : (2 : ℝ) ≤ (↑(if k = N then M else 2) : ℝ) :=
      by split_ifs <;> [exact_mod_cast hM; norm_num]
    have h10 : (0 : ℝ) ≤ (simCounterMat N M k 1 0 : ℝ) :=
      by exact_mod_cast simCounterMat_nonneg N M k 1 0
    have h11 : (0 : ℝ) ≤ (simCounterMat N M k 1 1 : ℝ) :=
      by exact_mod_cast simCounterMat_nonneg N M k 1 1
    have h2 : (2 : ℝ) * (simCounterMat N M k 1 1 : ℝ) ≤ (simCounterMat N M k 1 0 : ℝ) +
        (↑(if k = N then M else 2) : ℝ) * (simCounterMat N M k 1 1 : ℝ) := by nlinarith
    push_cast at h2 ⊢; rw [pow_succ']; linarith

private lemma simCounterMat_succ_le_three (N M k : ℕ) (hM : 2 ≤ M) (hk : k ≠ N) :
    (simCounterMat N M (k + 1) 1 1 : ℝ) ≤ 3 * (simCounterMat N M k 1 1 : ℝ) := by
  rw [simCounterMat, ite_eq_right_iff.mpr (fun h ↦ absurd h hk), (mul_simStepMat_apply _ _ 1).2]
  have hle : (simCounterMat N M k 1 0 : ℝ) ≤ (simCounterMat N M k 1 1 : ℝ) :=
    by exact_mod_cast (simCounterMat_col1_le N M hM k).1
  push_cast; linarith

private lemma simCounterMat_N_succ_le (N M : ℕ) (hM : 2 ≤ M) :
    (simCounterMat N M (N + 1) 1 1 : ℝ) ≤ ((M : ℝ) + 1) * (simCounterMat N M N 1 1 : ℝ) := by
  rw [simCounterMat, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), (mul_simStepMat_apply _ _ 1).2]
  have hle : (simCounterMat N M N 1 0 : ℝ) ≤ (simCounterMat N M N 1 1 : ℝ) :=
    by exact_mod_cast (simCounterMat_col1_le N M hM N).1
  push_cast; linarith

private lemma simCounterMat_eq_of_le (N M₁ M₂ k : ℕ) (hk : k ≤ N) :
    simCounterMat N M₁ k = simCounterMat N M₂ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [simCounterMat, simCounterMat, ih (by omega)]; simp [show k ≠ N by omega]

private lemma simCounterMat_two_eq (N₁ N₂ k : ℕ) : simCounterMat N₁ 2 k = simCounterMat N₂ 2 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [simCounterMat, simCounterMat, ih]; congr 2; split_ifs <;> rfl

private noncomputable def simMobius (A : Matrix (Fin 2) (Fin 2) ℤ) (x : ℝ) : ℝ :=
  ((A 0 0 : ℝ) * x + (A 0 1 : ℝ)) / ((A 1 0 : ℝ) * x + (A 1 1 : ℝ))

private lemma simMobius_mul_step (A : Matrix (Fin 2) (Fin 2) ℤ) (m : ℕ) {x : ℝ}
    (hmx : (m : ℝ) + x ≠ 0) (hden : (A 1 0 : ℝ) * (1 / ((m : ℝ) + x)) + (A 1 1 : ℝ) ≠ 0) :
    simMobius (A * simStepMat m) x = simMobius A (1 / ((m : ℝ) + x)) := by
  dsimp [simMobius]; rw [(mul_simStepMat_apply A m 0).1, (mul_simStepMat_apply A m 0).2,
    (mul_simStepMat_apply A m 1).1, (mul_simStepMat_apply A m 1).2]; push_cast
  have hden2 : (A 1 1 : ℝ) * x + ((A 1 0 : ℝ) + (m : ℝ) * (A 1 1 : ℝ)) ≠ 0 := fun h0 ↦ hden <| by
    have h1 : (A 1 0 : ℝ) * (1 / ((m : ℝ) + x)) + (A 1 1 : ℝ) =
        ((A 1 1 : ℝ) * x + ((A 1 0 : ℝ) + (m : ℝ) * (A 1 1 : ℝ))) / ((m : ℝ) + x) :=
      by field_simp [hmx]; ring
    rw [h1, h0, zero_div]
  field_simp [hmx, hden, hden2]; ring

private noncomputable def simTail (N M k : ℕ) : ℝ :=
  if N + 1 ≤ k then Real.sqrt 2 - 1
  else Nat.rec (1 / ((M : ℝ) + (Real.sqrt 2 - 1))) (fun _ x ↦ 1 / (2 + x)) (N - k)

private lemma sqrt_two_sub_one_bounds : 0 < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 1 ∧
    1 / (2 + (Real.sqrt 2 - 1)) = Real.sqrt 2 - 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 :=
    by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by linarith, by linarith, ?_⟩
  rw [div_eq_iff (by linarith)]; nlinarith [Real.sq_sqrt zero_le_two]

private lemma simTail_bounds (N M : ℕ) (hM : 2 ≤ M) (k : ℕ) :
    0 < simTail N M k ∧ simTail N M k < 1 := by
  obtain ⟨hpos, hlt, _⟩ := sqrt_two_sub_one_bounds; dsimp [simTail]; split_ifs with hk
  · exact ⟨hpos, hlt⟩
  · have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
    induction N - k with
    | zero => exact ⟨div_pos zero_lt_one (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith)⟩
    | succ _ ih => exact ⟨div_pos zero_lt_one (by linarith [ih.1]),
        (div_lt_one (by linarith [ih.1])).mpr (by linarith [ih.1])⟩

private lemma simTail_eq_step (N M k : ℕ) :
    simTail N M k = 1 / ((if k = N then (M : ℝ) else 2) + simTail N M (k + 1)) := by
  obtain ⟨_, _, heq⟩ := sqrt_two_sub_one_bounds; dsimp [simTail]
  by_cases hk1 : N + 1 ≤ k
  · simp only [hk1, ↓reduceIte, show k ≠ N by omega, show N + 1 ≤ k + 1 by omega, heq]
  · by_cases hkN : k = N
    · subst hkN; simp only [Nat.not_succ_le_self, ↓reduceIte, Nat.sub_self, le_refl]; rfl
    · have hsub : N - k = (N - (k + 1)) + 1 := by omega
      simp only [show ¬ N + 1 ≤ k by omega, ↓reduceIte, show ¬ N + 1 ≤ k + 1 by omega, hkN, hsub]

private lemma simMobius_eq_const (N M : ℕ) (hM : 2 ≤ M) (k : ℕ) :
    simMobius (simCounterMat N M (N + 1)) (Real.sqrt 2 - 1) =
      simMobius (simCounterMat N M k) (simTail N M k) := by
  have step_eq : ∀ j : ℕ, simMobius (simCounterMat N M (j + 1)) (simTail N M (j + 1)) =
      simMobius (simCounterMat N M j) (simTail N M j) := by
    intro j; rw [simCounterMat]; have ht := (simTail_bounds N M hM (j + 1)).1
    have hmj : (0 : ℝ) < (↑(if j = N then M else 2) : ℝ) + simTail N M (j + 1) :=
      by split_ifs <;> linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM]
    have hden : (simCounterMat N M j 1 0 : ℝ) *
          (1 / ((↑(if j = N then M else 2) : ℝ) + simTail N M (j + 1))) +
          (simCounterMat N M j 1 1 : ℝ) ≠ 0 := by
      have h10 : (0 : ℝ) ≤ (simCounterMat N M j 1 0 : ℝ) :=
        by exact_mod_cast simCounterMat_nonneg N M j 1 0
      have h11 : (1 : ℝ) ≤ (simCounterMat N M j 1 1 : ℝ) :=
        by exact_mod_cast (simCounterMat_col1_le N M hM j).2
      linarith [mul_nonneg h10 (one_div_pos.mpr hmj).le]
    have hstep := simMobius_mul_step (simCounterMat N M j) (if j = N then M else 2) hmj.ne' hden
    push_cast at hstep ⊢; rwa [← simTail_eq_step N M j] at hstep
  by_cases hk : k ≤ N + 1
  · have hdown : ∀ r ≤ N + 1, simMobius (simCounterMat N M (N + 1)) (Real.sqrt 2 - 1) =
        simMobius (simCounterMat N M (N + 1 - r)) (simTail N M (N + 1 - r)) := by
      intro r hr; induction r with
      | zero => simp [simTail]
      | succ r ih => rw [ih (by omega), show N + 1 - r = (N + 1 - (r + 1)) + 1 by omega, step_eq]
    simpa [Nat.sub_sub_self hk] using hdown (N + 1 - k) (Nat.sub_le _ _)
  · have hup : ∀ r : ℕ, simMobius (simCounterMat N M (N + 1)) (Real.sqrt 2 - 1) =
        simMobius (simCounterMat N M (N + 1 + r)) (simTail N M (N + 1 + r)) := by
      intro r; induction r with
      | zero => simp [simTail] | succ r ih => rw [ih, ← Nat.add_assoc, step_eq]
    simpa [Nat.add_sub_cancel' (not_le.mp hk).le] using hup (k - (N + 1))

private lemma simCounterMat_err_den_pos (N M : ℕ) (hM : 2 ≤ M) (k : ℕ) :
    0 < (simCounterMat N M k 1 0 : ℝ) * simTail N M k + (simCounterMat N M k 1 1 : ℝ) := by
  have h10 : (0 : ℝ) ≤ (simCounterMat N M k 1 0 : ℝ) :=
    by exact_mod_cast simCounterMat_nonneg N M k 1 0
  have h11 : (1 : ℝ) ≤ (simCounterMat N M k 1 1 : ℝ) :=
    by exact_mod_cast (simCounterMat_col1_le N M hM k).2
  have ht := (simTail_bounds N M hM k).1; nlinarith

private lemma simCounterMat_err_eq (N M : ℕ) (hM : 2 ≤ M) (k : ℕ) :
    let Θ₀ := simMobius (simCounterMat N M (N + 1)) (Real.sqrt 2 - 1)
    |(simCounterMat N M k 1 1 : ℝ) * Θ₀ - (simCounterMat N M k 0 1 : ℝ)| = simTail N M k /
      ((simCounterMat N M k 1 0 : ℝ) * simTail N M k + (simCounterMat N M k 1 1 : ℝ)) := by
  intro Θ₀; have hΘ := simMobius_eq_const N M hM k
  have ht := (simTail_bounds N M hM k).1; have hden_pos := simCounterMat_err_den_pos N M hM k
  have hdiff : (simCounterMat N M k 1 1 : ℝ) * Θ₀ - (simCounterMat N M k 0 1 : ℝ) =
      ((simCounterMat N M k).det : ℝ) * simTail N M k /
        ((simCounterMat N M k 1 0 : ℝ) * simTail N M k + (simCounterMat N M k 1 1 : ℝ)) := by
    dsimp [Θ₀]; rw [hΘ]; dsimp [simMobius]; rw [Matrix.det_fin_two]; push_cast
    rw [mul_div_assoc', div_sub' hden_pos.ne', div_eq_div_iff hden_pos.ne' hden_pos.ne']; ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos hden_pos, abs_of_pos ht, simCounterMat_det]; simp

private lemma simCounterMat_err_col1_lt (N M : ℕ) (hM : 2 ≤ M) (k : ℕ) :
    let Θ₀ := simMobius (simCounterMat N M (N + 1)) (Real.sqrt 2 - 1)
    |(simCounterMat N M k 1 1 : ℝ) * Θ₀ - (simCounterMat N M k 0 1 : ℝ)| <
      1 / (simCounterMat N M k 1 1 : ℝ) := by
  intro Θ₀; rw [simCounterMat_err_eq N M hM k]
  have h10 : (0 : ℝ) ≤ (simCounterMat N M k 1 0 : ℝ) :=
    by exact_mod_cast simCounterMat_nonneg N M k 1 0
  have h11 : (1 : ℝ) ≤ (simCounterMat N M k 1 1 : ℝ) :=
    by exact_mod_cast (simCounterMat_col1_le N M hM k).2
  have ht := simTail_bounds N M hM k
  exact (div_lt_div_of_pos_right ht.2 (simCounterMat_err_den_pos N M hM k)).trans_le
    (one_div_le_one_div_of_le (by linarith) (by nlinarith))

private lemma simCounterMat_err_col0_lt (N M : ℕ) (hM : 2 ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    let Θ₀ := simMobius (simCounterMat N M (N + 1)) (Real.sqrt 2 - 1)
    |(simCounterMat N M k 1 0 : ℝ) * Θ₀ - (simCounterMat N M k 0 0 : ℝ)| <
      1 / (simCounterMat N M k 1 1 : ℝ) := by
  intro Θ₀; obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [simCounterMat, (mul_simStepMat_apply _ _ 1).1, (mul_simStepMat_apply _ _ 0).1,
    ← simCounterMat, simCounterMat_err_eq N M hM j]
  have hstep := simTail_eq_step N M j; have ht1 := (simTail_bounds N M hM (j + 1)).1
  have hm : (0 : ℝ) < (if j = N then (M : ℝ) else 2) + simTail N M (j + 1) :=
    by split_ifs <;> linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM]
  have h11 : (1 : ℝ) ≤ (simCounterMat N M j 1 1 : ℝ) :=
    by exact_mod_cast (simCounterMat_col1_le N M hM j).2
  have hC11 : (simCounterMat N M (j + 1) 1 1 : ℝ) = (simCounterMat N M j 1 0 : ℝ) +
      (if j = N then (M : ℝ) else 2) * (simCounterMat N M j 1 1 : ℝ) :=
    by rw [simCounterMat, (mul_simStepMat_apply _ _ 1).2]; split_ifs <;> push_cast <;> ring
  have hden_eq : simTail N M j /
        ((simCounterMat N M j 1 0 : ℝ) * simTail N M j + (simCounterMat N M j 1 1 : ℝ)) =
      1 / ((simCounterMat N M (j + 1) 1 1 : ℝ) +
        simTail N M (j + 1) * (simCounterMat N M j 1 1 : ℝ)) := by
    rw [hstep, hC11]; field_simp [hm.ne']; ring
  rw [hden_eq]; exact one_div_lt_one_div_of_lt
    (by exact_mod_cast (simCounterMat_col1_le N M hM (j + 1)).2) (by nlinarith)

private lemma irrational_simMobius_sqrt_two_sub_one (C : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : C.det ≠ 0) : Irrational (simMobius C (Real.sqrt 2 - 1)) := by
  intro ⟨q, hq⟩
  have hirr : Irrational (Real.sqrt 2 - 1) := by simpa using irrational_sqrt_two.sub_ratCast 1
  have h_eq : ((C 0 0 : ℝ) - q * (C 1 0 : ℝ)) * (Real.sqrt 2 - 1) =
      (q : ℝ) * (C 1 1 : ℝ) - (C 0 1 : ℝ) := by
    have hden0 : (C 1 0 : ℝ) * (Real.sqrt 2 - 1) + (C 1 1 : ℝ) ≠ 0 := fun hd0 ↦ by
      have hc10 : C 1 0 ≠ 0 := fun h0 ↦ by
        simp only [h0, Int.cast_zero, zero_mul, zero_add] at hd0
        exact hdet (by rw [Matrix.det_fin_two, h0, (by exact_mod_cast hd0 : C 1 1 = 0)]; ring)
      exact hirr ⟨-((C 1 1 : ℚ) / (C 1 0 : ℚ)),
        by push_cast; field_simp [Int.cast_ne_zero.mpr hc10]; linarith⟩
    linarith [(div_eq_iff hden0).mp hq.symm]
  have hrat_zero : (C 0 0 : ℚ) - q * (C 1 0 : ℚ) = 0 := by
    by_contra hne
    refine hirr ⟨(q * (C 1 1 : ℚ) - (C 0 1 : ℚ)) / ((C 0 0 : ℚ) - q * (C 1 0 : ℚ)), ?_⟩
    push_cast; rw [div_eq_iff (by exact_mod_cast hne)]; linarith
  have hrat_rhs : q * (C 1 1 : ℚ) - (C 0 1 : ℚ) = 0 := by
    have h0 : ((C 0 0 : ℝ) - (q : ℝ) * (C 1 0 : ℝ)) = 0 := by exact_mod_cast hrat_zero
    rw [h0, zero_mul] at h_eq; exact_mod_cast h_eq.symm
  have hdet_q : (C.det : ℚ) = 0 := by
    rw [Matrix.det_fin_two]; push_cast
    rw [sub_eq_zero.mp hrat_zero, (sub_eq_zero.mp hrat_rhs).symm]; ring
  exact hdet (by exact_mod_cast hdet_q)

/-- **Hypothesis sharpness for negative $d$**: the hypothesis $0 \le d$ in
`Real.abs_linearForm_gt_of_simultaneous_bounds` cannot be dropped, even when $v = c - d / s > 0$.
With $(m, a, b, c, d, s) = (1, 1, 3, 1, -1, 2)$ ($v = 3 / 2 > 0$), there exist an irrational
$\Theta_0$, invertible matrices $B(\ell) \in \mathrm{GL}_2(\mathbb{Z})$ satisfying all growth and
approximation bounds for $\ell \ge \exp(2)$, an admissible $H \ge 1$, and a nonzero vector
$\lambda \in \mathbb{Z}^2$ with $|\lambda_1| \le H$ violating the concluding lower bound. -/
theorem exists_counterexample_simultaneous_bounds_neg_d :
    ∃ (Θ : Fin 1 → ℝ) (B : ℕ → Matrix (Fin 2) (Fin 2) ℤ) (H : ℝ) (lam : Fin 2 → ℤ),
      let a : ℝ := 1; let b : ℝ := 3; let c : ℝ := 1; let d : ℝ := -1; let s : ℝ := 2
      let v : ℝ := c - d / s; let B_param : ℝ := b + a * d / c
      let D_param : ℝ := a + b + a * Real.exp (-s); let F_param : ℝ := (2 * Real.exp D_param)⁻¹
      let h₁ : ℝ := Real.exp s; let z : ℝ := Real.invMulLog (Real.log (2 * H) / v)
      Irrational (Θ 0) ∧
      (∀ ℓ : ℕ, Real.exp s ≤ (ℓ : ℝ) →
        (B ℓ).det ≠ 0 ∧
        (∀ u : Fin 2, |(B ℓ u 0 : ℝ)| ≤ Real.exp (a * (ℓ : ℝ) * Real.log (ℓ : ℝ) + b * (ℓ : ℝ))) ∧
        (∀ u : Fin 2, ∑ j : Fin 1, |(B ℓ u 0 : ℝ) * Θ j + (B ℓ u j.succ : ℝ)| ≤
          Real.exp (-c * (ℓ : ℝ) * Real.log (ℓ : ℝ) + d * (ℓ : ℝ)))) ∧
      1 ≤ H ∧ v * h₁ * Real.log h₁ ≤ Real.log (2 * H) ∧ lam ≠ 0 ∧
      (∀ j : Fin 1, |(lam j.succ : ℝ)| ≤ H) ∧
      |(lam 0 : ℝ) + ∑ j : Fin 1, (lam j.succ : ℝ) * Θ j| ≤
        F_param * (2 * H) ^ (-a / c - (B_param * z + a * Real.log z) / Real.log (2 * H)) := by
  classical
  let Xval : ℕ → ℝ := fun ℓ ↦ Real.exp ((ℓ : ℝ) * Real.log (ℓ : ℝ) + (ℓ : ℝ))
  have hexp120_ge : (16 : ℝ) ≤ Real.exp 120 := (by norm_num : (16 : ℝ) ≤ (2 : ℝ) ^ 120).trans
    ((pow_le_pow_left₀ (by norm_num) sim_exp_one_gt_two.le 120).trans_eq
      (by rw [← Real.exp_nat_mul, mul_one]; norm_num))
  let M : ℕ := Nat.floor (Real.exp 120 / 2)
  have hM_ge2 : 2 ≤ M := Nat.le_floor (by norm_num; linarith)
  have hM_add1_le : (M : ℝ) + 1 ≤ Real.exp 120 :=
    by linarith [Nat.floor_le (by positivity : 0 ≤ Real.exp 120 / 2)]
  have hM_ge_third : Real.exp 120 / 3 ≤ (M : ℝ) :=
    by linarith [Nat.sub_one_lt_floor (Real.exp 120 / 2)]
  have hex_pell : ∀ Y : ℝ, ∃ k : ℕ, Y < (simCounterMat 0 2 k 1 1 : ℝ) := fun Y ↦
    let ⟨k, hk⟩ := pow_unbounded_of_one_lt Y (by norm_num : (1 : ℝ) < 2)
    ⟨k, hk.trans_le (simCounterMat_pow_le 0 2 (by norm_num) k)⟩
  let K₀ : ℕ := Nat.find (hex_pell (Xval 60))
  have hX60_gt_one : 1 < Xval 60 := by
    dsimp [Xval]; rw [Real.one_lt_exp_iff]
    have : 0 < Real.log 60 := Real.log_pos (by norm_num); positivity
  have hK₀_pos : 1 ≤ K₀ := by
    by_contra h0; have hK0 : K₀ = 0 := by omega
    have hspec : Xval 60 < (simCounterMat 0 2 K₀ 1 1 : ℝ) := Nat.find_spec (hex_pell (Xval 60))
    rw [hK0, simCounterMat] at hspec; simp at hspec; linarith
  let N : ℕ := K₀ - 1; have hN_succ : N + 1 = K₀ := Nat.sub_add_cancel hK₀_pos
  have hN_le : (simCounterMat N M N 1 1 : ℝ) ≤ Xval 60 := by
    have hnot := Nat.find_min (hex_pell (Xval 60)) (Nat.sub_lt hK₀_pos zero_lt_one)
    rw [simCounterMat_eq_of_le N M 2 N le_rfl, simCounterMat_two_eq N 0 N]; exact not_lt.mp hnot
  have hX60_lt_succ : Xval 60 < 3 * (simCounterMat N M N 1 1 : ℝ) := by
    have hspec : Xval 60 < (simCounterMat 0 2 K₀ 1 1 : ℝ) := Nat.find_spec (hex_pell (Xval 60))
    rw [← hN_succ, simCounterMat_two_eq 0 (N + 1) (N + 1)] at hspec
    have hle3 := simCounterMat_succ_le_three (N + 1) 2 N le_rfl (Nat.ne_of_lt (lt_add_one N))
    rw [simCounterMat_two_eq (N + 1) N N, ← simCounterMat_eq_of_le N M 2 N le_rfl] at hle3; linarith
  let Θ₀ : ℝ := simMobius (simCounterMat N M (N + 1)) (Real.sqrt 2 - 1)
  have hex_C : ∀ ℓ : ℕ, ∃ k : ℕ, Xval ℓ ≤ (simCounterMat N M k 1 1 : ℝ) := fun ℓ ↦
    let ⟨k, hk⟩ := pow_unbounded_of_one_lt (Xval ℓ) (by norm_num : (1 : ℝ) < 2)
    ⟨k, hk.le.trans (simCounterMat_pow_le N M hM_ge2 k)⟩
  let kOf : ℕ → ℕ := fun ℓ ↦ Nat.find (hex_C ℓ)
  let B : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun ℓ ↦ Matrix.of fun u j ↦
    if j = 0 then simCounterMat N M (kOf ℓ) 1 u else -simCounterMat N M (kOf ℓ) 0 u
  let H : ℝ := (simCounterMat N M N 1 1 : ℝ)
  let lam : Fin 2 → ℤ := fun i ↦ if i = 0 then -simCounterMat N M N 0 1 else simCounterMat N M N 1 1
  refine ⟨fun _ ↦ Θ₀, B, H, lam, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact irrational_simMobius_sqrt_two_sub_one _ (by rw [simCounterMat_det]; simp)
  · intro ℓ hℓ_exp
    have hexp2_gt4 : (4 : ℝ) < Real.exp 2 :=
      (by rw [← Real.exp_add]; norm_num : Real.exp 2 = Real.exp 1 * Real.exp 1) ▸
        by nlinarith [sim_exp_one_gt_two]
    have hℓ_ge5 : 5 ≤ ℓ :=
      Nat.cast_lt.mp (show ((4 : ℕ) : ℝ) < ℓ by exact_mod_cast hexp2_gt4.trans_le hℓ_exp)
    have hXℓ_gt1 : 1 < Xval ℓ := by
      dsimp [Xval]; rw [Real.one_lt_exp_iff]
      have := Real.log_pos (show (1 : ℝ) < ℓ by exact_mod_cast (by omega : 1 < ℓ)); positivity
    have hk_pos : 1 ≤ kOf ℓ := by
      by_contra h0; have hk0 : kOf ℓ = 0 := by omega
      have hspec : Xval ℓ ≤ (simCounterMat N M (kOf ℓ) 1 1 : ℝ) := Nat.find_spec (hex_C ℓ)
      rw [hk0, simCounterMat] at hspec; simp at hspec; linarith
    have hk_ge : Xval ℓ ≤ (simCounterMat N M (kOf ℓ) 1 1 : ℝ) := Nat.find_spec (hex_C ℓ)
    have hk_prev_lt : (simCounterMat N M (kOf ℓ - 1) 1 1 : ℝ) < Xval ℓ :=
      not_le.mp (Nat.find_min (hex_C ℓ) (Nat.sub_lt hk_pos zero_lt_one))
    refine ⟨?_, ?_, ?_⟩
    · have hdetB : (B ℓ).det = (simCounterMat N M (kOf ℓ)).det := by
        dsimp only [B]; rw [Matrix.det_fin_two, Matrix.det_fin_two]
        simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero]; ring
      rw [hdetB, simCounterMat_det]; simp
    · intro u
      have hu_le : (simCounterMat N M (kOf ℓ) 1 u : ℝ) ≤ (simCounterMat N M (kOf ℓ) 1 1 : ℝ) := by
        fin_cases u <;> [exact_mod_cast (simCounterMat_col1_le N M hM_ge2 (kOf ℓ)).1; exact le_rfl]
      have hB_abs : |(B ℓ u 0 : ℝ)| ≤ (simCounterMat N M (kOf ℓ) 1 1 : ℝ) := by
        simp only [B, Matrix.of_apply, ↓reduceIte]
        rw [abs_of_nonneg (by exact_mod_cast simCounterMat_nonneg N M (kOf ℓ) 1 u)]; exact hu_le
      refine hB_abs.trans ?_
      by_cases hN : kOf ℓ - 1 = N
      · have hℓ_ge60 : 60 ≤ ℓ := by
          by_contra hlt60
          have hℓ' : (ℓ : ℝ) ≤ 59 := by exact_mod_cast (by omega : ℓ ≤ 59)
          have hlog_le := Real.log_le_log (by exact_mod_cast (by omega : 0 < ℓ)) hℓ'
          have hlog_pos := Real.log_nonneg (show (1 : ℝ) ≤ ℓ by exact_mod_cast (by omega : 1 ≤ ℓ))
          have hX_mono : Xval ℓ ≤ Xval 59 := Real.exp_le_exp.mpr <| by
            have hmul := mul_le_mul hℓ' hlog_le hlog_pos (by norm_num); norm_num at hmul ⊢; linarith
          have hX59_lt : 3 * Xval 59 < Xval 60 := by
            have hlog59 : Real.log 59 ≤ Real.log 60 := Real.log_le_log (by norm_num) (by norm_num)
            have hlog60_gt1 : 1 < Real.log 60 := by linarith [sim_four_lt_log_60]
            have hlt2 : 3 * Xval 59 < Real.exp 2 * Xval 59 :=
              mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
            have hexp2 : Real.exp 2 * Xval 59 = Real.exp (2 + (59 * Real.log 59 + 59)) :=
              by dsimp [Xval]; rw [← Real.exp_add]
            exact (hlt2.trans_eq hexp2).trans_le (Real.exp_le_exp.mpr (by dsimp [Xval]; nlinarith))
          have hkN_min : ¬ Xval ℓ ≤ (simCounterMat N M N 1 1 : ℝ) :=
            Nat.find_min (hex_C ℓ) (show N < kOf ℓ by omega)
          linarith
        rw [show kOf ℓ = N + 1 by omega]
        have hN_nonneg : (0 : ℝ) ≤ (simCounterMat N M N 1 1 : ℝ) :=
          by exact_mod_cast simCounterMat_nonneg N M N 1 1
        have hC_bd : (simCounterMat N M (N + 1) 1 1 : ℝ) ≤ Real.exp (60 * Real.log 60 + 180) :=
          (simCounterMat_N_succ_le N M hM_ge2).trans
            ((mul_le_mul hM_add1_le hN_le hN_nonneg (Real.exp_pos _).le).trans_eq
              (by dsimp [Xval]; rw [← Real.exp_add]; ring_nf))
        refine hC_bd.trans (Real.exp_le_exp.mpr ?_)
        have hℓ60 : (60 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge60
        have hmul := mul_le_mul hℓ60 (Real.log_le_log (by norm_num) hℓ60)
          (Real.log_nonneg (by norm_num)) (by positivity)
        linarith
      · have hle3 : (simCounterMat N M (kOf ℓ) 1 1 : ℝ) ≤
            3 * (simCounterMat N M (kOf ℓ - 1) 1 1 : ℝ) := by
          simpa [show kOf ℓ - 1 + 1 = kOf ℓ by omega] using
            simCounterMat_succ_le_three N M (kOf ℓ - 1) hM_ge2 hN
        have h3_le : (3 : ℝ) ≤ Real.exp (2 * (ℓ : ℝ)) :=
          (by linarith : (3 : ℝ) ≤ Real.exp 2).trans
            (Real.exp_le_exp.mpr (by exact_mod_cast (by omega : 2 ≤ 2 * ℓ)))
        exact ((by linarith : (simCounterMat N M (kOf ℓ) 1 1 : ℝ) ≤ 3 * Xval ℓ).trans
          (mul_le_mul_of_nonneg_right h3_le (Real.exp_pos _).le)).trans_eq
            (by dsimp [Xval]; rw [← Real.exp_add]; congr 1; ring)
    · intro u; rw [Fin.sum_univ_one]
      simp only [B, Matrix.of_apply, ↓reduceIte, Fin.succ_zero_eq_one, one_ne_zero, Int.cast_neg]
      have herr : |(simCounterMat N M (kOf ℓ) 1 u : ℝ) * Θ₀ +
          -(simCounterMat N M (kOf ℓ) 0 u : ℝ)| < 1 / (simCounterMat N M (kOf ℓ) 1 1 : ℝ) := by
        fin_cases u
        · simpa [Θ₀, sub_eq_add_neg] using simCounterMat_err_col0_lt N M hM_ge2 hk_pos
        · simpa [Θ₀, sub_eq_add_neg] using simCounterMat_err_col1_lt N M hM_ge2 (kOf ℓ)
      refine (herr.le.trans (one_div_le_one_div_of_le (Real.exp_pos _) hk_ge)).trans_eq ?_
      rw [one_div, ← Real.exp_neg]; congr 1; ring
  · change (1 : ℝ) ≤ (simCounterMat N M N 1 1 : ℝ)
    exact_mod_cast (simCounterMat_col1_le N M hM_ge2 N).2
  · have h2H_gt : Real.exp 299 < 2 * H := by
      have hexp_neg1 : Real.exp (-1) < 2 / 3 := by
        rw [Real.exp_neg]; exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr
          (by linarith [sim_exp_one_gt_two])
      have hexp300_lt : Real.exp 300 < Xval 60 :=
        Real.exp_lt_exp.mpr (by dsimp [Xval]; linarith [sim_four_lt_log_60])
      have hexp299 : Real.exp 299 = Real.exp (-1) * Real.exp 300 :=
        by rw [← Real.exp_add]; norm_num
      exact hexp299.trans_lt ((mul_lt_mul'' hexp_neg1 hexp300_lt (Real.exp_pos _).le
        (Real.exp_pos _).le).trans (by linarith))
    have hlog2H_gt : 299 < Real.log (2 * H) :=
      by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 299) h2H_gt
    have hexp2_lt9 : Real.exp 2 < 9 := by
      have h1 : (Real.exp 1) ^ 2 < 3 ^ 2 :=
        pow_lt_pow_left₀ sim_exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
      rw [← Real.exp_nat_mul] at h1; norm_num at h1; exact h1
    rw [Real.log_exp]; linarith
  · intro h0; have h1 := congrFun h0 1
    simp only [lam, one_ne_zero, ↓reduceIte, Pi.zero_apply] at h1
    have := (simCounterMat_col1_le N M hM_ge2 N).2; omega
  · intro j; rw [Fin.eq_zero j]
    simp only [lam, Fin.succ_zero_eq_one, one_ne_zero, ↓reduceIte, H]
    rw [abs_of_nonneg (by exact_mod_cast simCounterMat_nonneg N M N 1 1)]
  · dsimp only
    have hH_ge1 : 1 ≤ H := by
      change (1 : ℝ) ≤ (simCounterMat N M N 1 1 : ℝ)
      exact_mod_cast (simCounterMat_col1_le N M hM_ge2 N).2
    have h2H_pos : 0 < 2 * H := by linarith
    have h2H_le : 2 * H ≤ Real.exp (60 * Real.log 60 + 61) :=
      (mul_le_mul sim_exp_one_gt_two.le hN_le (by linarith) (Real.exp_pos 1).le).trans_eq
        (by dsimp [Xval]; rw [← Real.exp_add]; ring_nf)
    have hlog2H_pos : 0 < Real.log (2 * H) := Real.log_pos (by linarith)
    have hy_pos : 0 < Real.log (2 * H) / (1 - (-1 : ℝ) / 2) :=
      by rw [show (1 - (-1 : ℝ) / 2) = 3 / 2 by norm_num]; positivity
    have hz_le54 : Real.invMulLog (Real.log (2 * H) / (1 - (-1 : ℝ) / 2)) ≤ 54 := by
      have hy_le : Real.log (2 * H) / (1 - (-1 : ℝ) / 2) ≤ Real.mulLog 54 := by
        have hlog2H_le : Real.log (2 * H) ≤ 60 * Real.log 60 + 61 :=
          by simpa [Real.log_exp] using Real.log_le_log h2H_pos h2H_le
        have hlog_ratio : Real.log (60 / 54 : ℝ) ≤ 1 / 9 :=
          by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 60 / 54 by norm_num)]
        have hmul54 : 54 * Real.log 60 - 6 ≤ Real.mulLog 54 := by
          rw [Real.mulLog_apply, show (54 : ℝ) = 60 / (60 / 54 : ℝ) by norm_num,
            Real.log_div (by norm_num) (by norm_num)]; linarith
        rw [show (1 - (-1 : ℝ) / 2) = 3 / 2 by norm_num]; linarith [sim_four_lt_log_60]
      exact (Real.strictMonoOn_invMulLog.monotoneOn hy_pos
        (by rw [Real.mulLog_apply]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num)))
        hy_le).trans_eq (Real.invMulLog_mulLog (by norm_num))
    have hz_pos : 0 < Real.invMulLog (Real.log (2 * H) / (1 - (-1 : ℝ) / 2)) :=
      by rw [Real.invMulLog_eq_exp_lambertW hy_pos]; exact Real.exp_pos _
    have hexp_neg2 : Real.exp (-(2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hconst_lt_M : 4 * Real.exp (1 + 3 + 1 * Real.exp (-2)) *
        Real.invMulLog (Real.log (2 * H) / (1 - (-1 : ℝ) / 2)) *
        Real.exp (2 * Real.invMulLog (Real.log (2 * H) / (1 - (-1 : ℝ) / 2))) < (M : ℝ) := by
      have h648_lt : (648 : ℝ) < Real.exp 7 := (by norm_num : (648 : ℝ) < (2.7 : ℝ) ^ 7).trans
        ((pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num)
          (by norm_num)).trans_eq (by rw [← Real.exp_nat_mul, mul_one]; norm_num))
      have h1 : Real.exp (1 + 3 + 1 * Real.exp (-2)) ≤ Real.exp 5 :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (2 * Real.invMulLog (Real.log (2 * H) / (1 - (-1 : ℝ) / 2))) ≤
          Real.exp 108 := Real.exp_le_exp.mpr (by linarith)
      have hprod_le : 4 * Real.exp (1 + 3 + 1 * Real.exp (-2)) *
            Real.invMulLog (Real.log (2 * H) / (1 - (-1 : ℝ) / 2)) *
            Real.exp (2 * Real.invMulLog (Real.log (2 * H) / (1 - (-1 : ℝ) / 2))) ≤
            216 * Real.exp 113 := (by gcongr : _ ≤ 4 * Real.exp 5 * 54 * Real.exp 108).trans_eq
        (by rw [show 4 * Real.exp 5 * 54 * Real.exp 108 = 216 * (Real.exp 5 * Real.exp 108)
          by ring, ← Real.exp_add]; norm_num)
      have h216_lt : 216 * Real.exp 113 < Real.exp 120 / 3 := by
        rw [lt_div_iff₀ (by norm_num), show 216 * Real.exp 113 * 3 = 648 * Real.exp 113 by ring,
          show Real.exp 120 = Real.exp 7 * Real.exp 113 by rw [← Real.exp_add]; norm_num]
        exact mul_lt_mul_of_pos_right h648_lt (Real.exp_pos 113)
      linarith
    have hlhs_lt : |(lam 0 : ℝ) + ∑ j : Fin 1, (lam j.succ : ℝ) * Θ₀| < 1 / ((M : ℝ) * H) := by
      rw [Fin.sum_univ_one]
      simp only [lam, ↓reduceIte, Fin.succ_zero_eq_one, one_ne_zero, Int.cast_neg, H]
      rw [add_comm, ← sub_eq_add_neg]
      have hsim := simCounterMat_err_eq N M hM_ge2 N; dsimp only at hsim
      change |(simCounterMat N M N 1 1 : ℝ) * Θ₀ - (simCounterMat N M N 0 1 : ℝ)| = _ at hsim
      rw [hsim, simTail_eq_step N M N, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have ht := (simTail_bounds N M hM_ge2 (N + 1)).1
      have h10 : (0 : ℝ) ≤ (simCounterMat N M N 1 0 : ℝ) :=
        by exact_mod_cast simCounterMat_nonneg N M N 1 0
      have h11 : (0 : ℝ) < (simCounterMat N M N 1 1 : ℝ) :=
        by exact_mod_cast (simCounterMat_col1_le N M hM_ge2 N).2
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hden_gt : (M : ℝ) * (simCounterMat N M N 1 1 : ℝ) < (simCounterMat N M N 1 0 : ℝ) +
          ((M : ℝ) + simTail N M (N + 1)) * (simCounterMat N M N 1 1 : ℝ) := by nlinarith
      have hfrac_eq : (1 / ((M : ℝ) + simTail N M (N + 1))) /
            ((simCounterMat N M N 1 0 : ℝ) * (1 / ((M : ℝ) + simTail N M (N + 1))) +
              (simCounterMat N M N 1 1 : ℝ)) =
          1 / ((simCounterMat N M N 1 0 : ℝ) +
            ((M : ℝ) + simTail N M (N + 1)) * (simCounterMat N M N 1 1 : ℝ)) :=
        by field_simp [(by linarith : (M : ℝ) + simTail N M (N + 1) ≠ 0)]
      rw [hfrac_eq]; exact one_div_lt_one_div_of_lt (mul_pos hM_pos h11) hden_gt
    have hrhs_eq : (2 * Real.exp (1 + 3 + 1 * Real.exp (-2)))⁻¹ *
          (2 * H) ^ (-1 / (1 : ℝ) -
            ((3 + 1 * (-1 : ℝ) / 1) * Real.invMulLog (Real.log (2 * H) / (1 - (-1 : ℝ) / 2)) +
              1 * Real.log (Real.invMulLog (Real.log (2 * H) / (1 - (-1 : ℝ) / 2)))) /
            Real.log (2 * H)) =
        (4 * Real.exp (1 + 3 + 1 * Real.exp (-2)) *
          Real.invMulLog (Real.log (2 * H) / (1 - (-1 : ℝ) / 2)) *
          Real.exp (2 * Real.invMulLog (Real.log (2 * H) / (1 - (-1 : ℝ) / 2))) * H)⁻¹ := by
      let z : ℝ := Real.invMulLog (Real.log (2 * H) / (1 - (-1 : ℝ) / 2))
      have hlog_eq : Real.log (2 * H) * (-1 / (1 : ℝ) - ((3 + 1 * (-1 : ℝ) / 1) * z +
          1 * Real.log z) / Real.log (2 * H)) = -(Real.log (2 * H) + 2 * z + Real.log z) :=
        by field_simp [hlog2H_pos.ne']; ring
      have hexp_neg : Real.exp (-(Real.log (2 * H) + 2 * z + Real.log z)) =
          (2 * H * Real.exp (2 * z) * z)⁻¹ :=
        by rw [Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_log h2H_pos, Real.exp_log hz_pos]
      rw [Real.rpow_def_of_pos h2H_pos, hlog_eq, hexp_neg]; simp only [← mul_inv]; congr 1; ring
    rw [hrhs_eq]; refine (hlhs_lt.trans ?_).le
    rw [one_div, inv_lt_inv₀ (by positivity) (by positivity)]
    exact mul_lt_mul_of_pos_right hconst_lt_M (by linarith)

private def liouvilleTwoNum : ℕ → ℕ
  | 0 => 1
  | k + 1 => liouvilleTwoNum k * 2 ^ (Nat.factorial (k + 1) - Nat.factorial k) + 1

private lemma liouvilleTwo_partialSum (k : ℕ) : LiouvilleNumber.partialSum 2 k =
    (liouvilleTwoNum k : ℝ) / ((2 ^ Nat.factorial k : ℕ) : ℝ) := by
  induction k with
  | zero => simp [LiouvilleNumber.partialSum, liouvilleTwoNum]
  | succ k ih =>
    rw [LiouvilleNumber.partialSum_succ, ih, div_add_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]; dsimp [liouvilleTwoNum]; push_cast
    have hpow : (2 : ℝ) ^ Nat.factorial k * (2 : ℝ) ^ (Nat.factorial (k + 1) - Nat.factorial k) =
        (2 : ℝ) ^ Nat.factorial (k + 1) :=
      by rw [← pow_add, add_tsub_cancel_of_le (Nat.factorial_le (Nat.le_succ k))]
    rw [show ((liouvilleTwoNum k : ℝ) * (2 : ℝ) ^ Nat.factorial (k + 1) +
        (2 : ℝ) ^ Nat.factorial k * 1) * (2 : ℝ) ^ Nat.factorial (k + 1) =
        ((liouvilleTwoNum k : ℝ) * ((2 : ℝ) ^ Nat.factorial k *
          (2 : ℝ) ^ (Nat.factorial (k + 1) - Nat.factorial k)) + (2 : ℝ) ^ Nat.factorial k) *
          (2 : ℝ) ^ Nat.factorial (k + 1) by rw [hpow]; ring]
    ring

private lemma liouvilleTwo_err_lt {k : ℕ} (hk : 1 ≤ k) :
    |(-((2 ^ Nat.factorial k : ℕ) : ℝ)) * liouvilleNumber 2 + (liouvilleTwoNum k : ℝ)| <
      1 / (((2 ^ Nat.factorial k : ℕ) : ℝ) ^ (k - 1)) := by
  have hm1 : (1 : ℝ) < 2 := by norm_num
  have hq_pos : (0 : ℝ) < ((2 ^ Nat.factorial k : ℕ) : ℝ) := by positivity
  have hdiff : -((2 ^ Nat.factorial k : ℕ) : ℝ) * liouvilleNumber 2 + (liouvilleTwoNum k : ℝ) =
      -((2 ^ Nat.factorial k : ℕ) : ℝ) * LiouvilleNumber.remainder 2 k := by
    rw [← LiouvilleNumber.partialSum_add_remainder hm1 k, liouvilleTwo_partialSum k]
    field_simp [hq_pos.ne']; ring
  rw [hdiff, abs_mul, abs_neg, abs_of_pos hq_pos, abs_of_pos (LiouvilleNumber.remainder_pos hm1 k)]
  have hpow_eq : ((2 : ℝ) ^ Nat.factorial k) ^ k = ((2 ^ Nat.factorial k : ℕ) : ℝ) ^ (k - 1 + 1) :=
    by rw [show k - 1 + 1 = k by omega]; push_cast; rfl
  refine (mul_lt_mul_of_pos_left (LiouvilleNumber.remainder_lt k (le_rfl : (2 : ℝ) ≤ 2))
    hq_pos).trans_eq ?_
  rw [hpow_eq, pow_succ']; field_simp [hq_pos.ne']

/-- **Hypothesis sharpness for the leading-entry absolute value**: the absolute value in
$|(B_{u, 0}(\ell) : \mathbb{R})| \le \exp(a \ell \log \ell + b \ell)$ cannot be dropped in
`Real.abs_linearForm_gt_of_simultaneous_bounds` (constructed via negated partial-sum denominators
for `liouvilleNumber 2`). -/
theorem exists_counterexample_simultaneous_bounds_no_abs :
    ∃ (Θ : Fin 1 → ℝ) (B : ℕ → Matrix (Fin 2) (Fin 2) ℤ) (H : ℝ) (lam : Fin 2 → ℤ),
      let a : ℝ := 1; let b : ℝ := 0; let c : ℝ := 1; let d : ℝ := 0; let s : ℝ := 1
      let v : ℝ := c - d / s; let B_param : ℝ := b + a * d / c
      let D_param : ℝ := a + b + a * Real.exp (-s); let F_param : ℝ := (2 * Real.exp D_param)⁻¹
      let h₁ : ℝ := Real.exp s; let z : ℝ := Real.invMulLog (Real.log (2 * H) / v)
      Irrational (Θ 0) ∧
      (∀ ℓ : ℕ, Real.exp s ≤ (ℓ : ℝ) →
        (B ℓ).det ≠ 0 ∧
        (∀ u : Fin 2, (B ℓ u 0 : ℝ) ≤ Real.exp (a * (ℓ : ℝ) * Real.log (ℓ : ℝ) + b * (ℓ : ℝ))) ∧
        (∀ u : Fin 2, ∑ j : Fin 1, |(B ℓ u 0 : ℝ) * Θ j + (B ℓ u j.succ : ℝ)| ≤
          Real.exp (-c * (ℓ : ℝ) * Real.log (ℓ : ℝ) + d * (ℓ : ℝ)))) ∧
      1 ≤ H ∧ v * h₁ * Real.log h₁ ≤ Real.log (2 * H) ∧ lam ≠ 0 ∧
      (∀ j : Fin 1, |(lam j.succ : ℝ)| ≤ H) ∧
      |(lam 0 : ℝ) + ∑ j : Fin 1, (lam j.succ : ℝ) * Θ j| ≤
        F_param * (2 * H) ^ (-a / c - (B_param * z + a * Real.log z) / Real.log (2 * H)) := by
  let qL : ℕ → ℕ := fun k ↦ 2 ^ Nat.factorial k
  let B : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun ℓ ↦ Matrix.of fun u j ↦
    if u = 0 then (if j = 0 then -(qL (ℓ + 2) : ℤ) else (liouvilleTwoNum (ℓ + 2) : ℤ))
    else (if j = 0 then -(qL (ℓ + 3) : ℤ) else (liouvilleTwoNum (ℓ + 3) : ℤ))
  let H : ℝ := (qL 4 : ℝ)
  let lam : Fin 2 → ℤ := fun i ↦ if i = 0 then -(liouvilleTwoNum 4 : ℤ) else (qL 4 : ℤ)
  refine ⟨fun _ ↦ liouvilleNumber 2, B, H, lam, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (liouville_liouvilleNumber le_rfl).irrational
  · intro ℓ hℓ_exp
    have hℓ_ge2 : 2 ≤ ℓ := (Nat.cast_lt.mp
      (show ((2 : ℕ) : ℝ) < ℓ by exact_mod_cast sim_exp_one_gt_two.trans_le hℓ_exp)).le
    refine ⟨?_, ?_, ?_⟩
    · have hdet_eq : (B ℓ).det = -(qL (ℓ + 2) : ℤ) := by
        rw [Matrix.det_fin_two]; simp only [B, Matrix.of_apply, ↓reduceIte, one_ne_zero]
        have hfac := Nat.factorial_le (Nat.le_succ (ℓ + 2)); dsimp only [qL]
        rw [show liouvilleTwoNum (ℓ + 3) =
          liouvilleTwoNum (ℓ + 2) * 2 ^ (Nat.factorial (ℓ + 3) - Nat.factorial (ℓ + 2)) + 1
          from rfl]
        push_cast
        have hpow : (2 : ℤ) ^ Nat.factorial (ℓ + 2) *
            (2 : ℤ) ^ (Nat.factorial (ℓ + 3) - Nat.factorial (ℓ + 2)) =
            (2 : ℤ) ^ Nat.factorial (ℓ + 3) := by rw [← pow_add, add_tsub_cancel_of_le hfac]
        rw [neg_mul, mul_add, mul_one, mul_left_comm _ (liouvilleTwoNum (ℓ + 2) : ℤ), hpow]; ring
      rw [hdet_eq]; exact neg_ne_zero.mpr (by positivity)
    · intro u
      have hneg_le : (B ℓ u 0 : ℝ) ≤ 0 := by fin_cases u <;> simp [B, Matrix.of_apply]
      exact hneg_le.trans (Real.exp_pos _).le
    · intro u; rw [Fin.sum_univ_one]; simp only [Fin.succ_zero_eq_one, neg_mul]
      have h_pow_bound : ∀ k : ℕ, ℓ + 2 ≤ k → 1 / ((qL k : ℝ) ^ (k - 1)) ≤
          Real.exp (-1 * (ℓ : ℝ) * Real.log (ℓ : ℝ) + 0 * (ℓ : ℝ)) := fun k hk ↦ by
        have hexp_eq :
            Real.exp (-1 * (ℓ : ℝ) * Real.log (ℓ : ℝ) + 0 * (ℓ : ℝ)) = 1 / ((ℓ : ℝ) ^ ℓ) := by
          rw [zero_mul, add_zero, neg_one_mul, neg_mul, Real.exp_neg, mul_comm (ℓ : ℝ),
            ← Real.rpow_def_of_pos (show (0 : ℝ) < ℓ by exact_mod_cast (by omega : 0 < ℓ)),
            Real.rpow_natCast, one_div]
        rw [hexp_eq]; refine one_div_le_one_div_of_le (by positivity) ?_
        have hℓ_pow : (ℓ : ℝ) ≤ (2 : ℝ) ^ ℓ :=
          by exact_mod_cast (Nat.lt_pow_self (n := ℓ) (by norm_num : 1 < 2)).le
        have hℓ_sq : ℓ * ℓ ≤ (k - 1) * Nat.factorial k := by
          have h1 : ℓ + 1 ≤ Nat.factorial k := by have := Nat.self_le_factorial k; omega
          nlinarith [show ℓ + 1 ≤ k - 1 from by omega]
        exact ((pow_le_pow_left₀ (by positivity) hℓ_pow ℓ).trans_eq (by rw [← pow_mul])).trans
          ((pow_le_pow_right₀ (by norm_num) hℓ_sq).trans_eq
            (by dsimp [qL]; push_cast; rw [← pow_mul, mul_comm]))
      refine Fin.cases ?_ (fun i ↦ ?_) u
      · simp only [B, Matrix.of_apply, ↓reduceIte]
        simpa [qL, neg_mul] using
          (liouvilleTwo_err_lt (by omega)).le.trans (h_pow_bound (ℓ + 2) le_rfl)
      · rw [Fin.eq_zero i]
        simp only [B, Matrix.of_apply, Fin.succ_zero_eq_one, one_ne_zero, ↓reduceIte]
        simpa [qL, neg_mul] using
          (liouvilleTwo_err_lt (by omega)).le.trans (h_pow_bound (ℓ + 3) (by omega))
  · dsimp [H, qL]; exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)
  · have h2_25 : (2 : ℝ) * H = (2 : ℝ) ^ 25 := by dsimp [H, qL]; norm_num
    rw [h2_25, Real.log_pow, Real.log_exp]; norm_num
    linarith [sim_exp_one_lt_three, sim_half_le_log_two]
  · intro h0; have h1 := congrFun h0 1
    simp only [lam, one_ne_zero, ↓reduceIte, Pi.zero_apply] at h1; dsimp [qL] at h1; norm_num at h1
  · intro j; rw [Fin.eq_zero j]; dsimp [H]; simp only [lam, one_ne_zero, ↓reduceIte]; push_cast
    rw [abs_of_nonneg (by positivity)]
  · dsimp only; have h2H_eq : 2 * H = (2 : ℝ) ^ 25 := by dsimp [H, qL]; norm_num
    have h2H_pos : 0 < 2 * H := by rw [h2H_eq]; positivity
    have hlog2_lt1 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (by norm_num) sim_exp_one_gt_two
    have hlog2H_pos : 0 < Real.log (2 * H) := by rw [h2H_eq]; positivity
    have hlog2H_lt : Real.log (2 * H) < 25 := by rw [h2H_eq, Real.log_pow]; norm_num; linarith
    have hlog2H_gt_e : Real.exp 1 < Real.log (2 * H) := by
      rw [h2H_eq, Real.log_pow]; norm_num; linarith [sim_exp_one_lt_three, sim_half_le_log_two]
    have hw_gt1 : 1 < Real.lambertW (Real.log (2 * H) / (1 - 0 / 1)) := by
      rw [show (1 - (0 : ℝ) / 1) = 1 by norm_num, div_one, ← Real.lambertW_exp_one]
      exact Real.lambertW_strictMonoOn
        (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1), Real.exp_pos 1]))
        (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1), hlog2H_pos])) hlog2H_gt_e
    have hz_pos : 0 < Real.invMulLog (Real.log (2 * H) / (1 - 0 / 1)) := by
      rw [Real.invMulLog_eq_exp_lambertW (by simpa using hlog2H_pos)]; exact Real.exp_pos _
    have hz_lt25 : Real.invMulLog (Real.log (2 * H) / (1 - 0 / 1)) < 25 := by
      have hw1 : 1 < Real.lambertW (Real.log (2 * H)) := by simpa using hw_gt1
      rw [Real.invMulLog_apply, show (1 - (0 : ℝ) / 1) = 1 by norm_num, div_one]
      exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    have hlhs_lt : |(lam 0 : ℝ) + ∑ j : Fin 1, (lam j.succ : ℝ) * liouvilleNumber 2| <
        (2 : ℝ) ^ (-72 : ℤ) := by
      rw [Fin.sum_univ_one]; simp only [lam, ↓reduceIte, Int.cast_neg, qL]
      rw [← abs_neg, neg_add, neg_neg, add_comm]
      have h72 : |(-((2 ^ Nat.factorial 4 : ℕ) : ℝ)) * liouvilleNumber 2 +
          (liouvilleTwoNum 4 : ℝ)| < (2 : ℝ) ^ (-72 : ℤ) :=
        lt_of_lt_of_eq (liouvilleTwo_err_lt (k := 4) (by norm_num)) (by norm_num [Nat.factorial])
      simpa using h72
    have hrhs_gt : (2 : ℝ) ^ (-72 : ℤ) ≤ (2 * Real.exp (1 + 0 + 1 * Real.exp (-1)))⁻¹ *
        (2 * H) ^ (-1 / (1 : ℝ) - ((0 + 1 * 0 / 1) *
          Real.invMulLog (Real.log (2 * H) / (1 - 0 / 1)) +
          1 * Real.log (Real.invMulLog (Real.log (2 * H) / (1 - 0 / 1)))) /
          Real.log (2 * H)) := by
      let z : ℝ := Real.invMulLog (Real.log (2 * H) / (1 - 0 / 1))
      have hlog_eq : Real.log (2 * H) * (-1 / (1 : ℝ) - ((0 + 1 * 0 / 1) * z +
          1 * Real.log z) / Real.log (2 * H)) = -(Real.log (2 * H) + Real.log z) :=
        by field_simp [hlog2H_pos.ne']; ring
      have hexp_bd : Real.exp (1 + 0 + 1 * Real.exp (-1)) < 9 := by
        have h_em1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        have hsq := pow_lt_pow_left₀ sim_exp_one_lt_three (Real.exp_pos 1).le (by norm_num : 2 ≠ 0)
        rw [← Real.exp_nat_mul] at hsq; norm_num at hsq
        exact (Real.exp_le_exp.mpr (by linarith)).trans_lt hsq
      have hexp_neg_z : Real.exp (-(Real.log (2 * H) + Real.log z)) = (2 * H * z)⁻¹ := by
        rw [Real.exp_neg, Real.exp_add, Real.exp_log h2H_pos, Real.exp_log hz_pos]
      rw [Real.rpow_def_of_pos h2H_pos, hlog_eq, hexp_neg_z]
      have hprod_lt : 2 * Real.exp (1 + 0 + 1 * Real.exp (-1)) * (2 * H * z) < (2 : ℝ) ^ 72 :=
        ((mul_lt_mul_of_pos_right (by gcongr : 2 * Real.exp (1 + 0 + 1 * Real.exp (-1)) < 2 * 9)
          (by positivity : 0 < 2 * H * z)).trans_eq (by rw [h2H_eq])).trans
          ((mul_lt_mul_of_pos_left (by gcongr : (2 : ℝ) ^ 25 * z < (2 : ℝ) ^ 25 * 25)
            (by norm_num)).trans (by norm_num))
      exact ((by norm_num : (2 : ℝ) ^ (-72 : ℤ) = ((2 : ℝ) ^ 72)⁻¹).trans_le
        ((inv_le_inv₀ (by positivity) (by positivity)).mpr hprod_lt.le)).trans_eq (mul_inv _ _)
    exact (hlhs_lt.trans_le hrhs_gt).le
end Real
end SharpnessCounterexamples
