module

public import PaperLib.Analysis.BanachLocalTheory.ComplexDvoretzky
public import PaperLib.Analysis.BanachLocalTheory.SummingCotype

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Grothendieck
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# General-Exponent `(q, p)`-Summing Operators, Approximable Ideals, and Dvoretzky--Rogers

General-exponent (`0 < q, p < ∞`) weak `ℓ_p` quasi-norms and `(q, p)`-summing operators,
approximable operators, closed operator ideals, the Baire-category uniform summing bound, the
unconditional Dvoretzky--Rogers summing-identity inequality over `ℝ` and `ℂ`, and Grothendieck's
theorem on `ℓ_1(ℕ, 𝕜)`.

## Main declarations

- `TauCeti.weakLpQuasiNorm`, `ContinuousLinearMap.qpSummingQuasiENorm`,
  `TauCeti.IsQPSummingGeneral`, `ContinuousLinearMap.qpSummingQuasiENorm_self_anti`,
  `TauCeti.IsQPSummingGeneral.mono_diag`, `TauCeti.IsQPSummingGeneral.le_of_ne_zero`.
- `ContinuousLinearMap.approximableOperators`, `ContinuousLinearMap.IsClosedOperatorIdeal`,
  `ContinuousLinearMap.IsClosedOperatorIdeal.approximableOperators_le`,
  `ContinuousLinearMap.exists_qpSummingQuasiENorm_le_mul_norm_of_approximable`.
- `TauCeti.dvoretzky_rogers_summing_id`, `TauCeti.two_le_of_isQPSummingGeneral_id_one`,
  `TauCeti.not_isQPSummingGeneral_id_self`.
- `TauCeti.lpOneEquivLpCount`, `ContinuousLinearMap.summingENorm_one_lp_one_le`,
  `TauCeti.mem_absolutelySummingOperators_of_lp_one`, `TauCeti.isQPSummingGeneral_self_of_lp_one`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

private lemma rpow_sum_nonneg {ι : Type*} [Fintype ι] (a : ι → ℝ) (q : ℝ) (ha : ∀ i, 0 ≤ a i) :
    0 ≤ (∑ i : ι, a i ^ q) ^ (1 / q) :=
  Real.rpow_nonneg (sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _) _

private lemma rpow_sum_zero {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q) :
    (∑ _i : ι, (0 : ℝ) ^ q) ^ (1 / q) = 0 := by
  simp [Real.zero_rpow hq.ne', Real.zero_rpow (inv_ne_zero hq.ne')]

private lemma rpow_sum_mul_const {ι : Type*} [Fintype ι] {q c : ℝ} (hq : 0 < q) (hc : 0 ≤ c)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∑ i : ι, (c * a i) ^ q) ^ (1 / q) = c * (∑ i : ι, a i ^ q) ^ (1 / q) := by
  have hsum : 0 ≤ ∑ i : ι, a i ^ q := sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _
  simp_rw [Real.mul_rpow hc (ha _), ← mul_sum, Real.mul_rpow (Real.rpow_nonneg hc _) hsum,
    ← Real.rpow_mul hc, mul_one_div_cancel hq.ne', Real.rpow_one]

private lemma rpow_sum_const {n : ℕ} {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    (∑ _i : Fin n, a ^ r) ^ (1 / r) = (n : ℝ) ^ (1 / r) * a := by
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg ha _),
    ← Real.rpow_mul ha, mul_one_div_cancel hr.ne', Real.rpow_one]

private lemma rpow_sum_mono_exponent {ι : Type*} [Fintype ι] {q₁ q₂ : ℝ} (hq₁ : 0 < q₁)
    (hq : q₁ ≤ q₂) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∑ i : ι, a i ^ q₂) ^ (1 / q₂) ≤ (∑ i : ι, a i ^ q₁) ^ (1 / q₁) := by
  have hq₂ : 0 < q₂ := hq₁.trans_le hq; set N₁ := (∑ i : ι, a i ^ q₁) ^ (1 / q₁)
  have hN₁ : 0 ≤ N₁ := rpow_sum_nonneg a q₁ ha
  have hpow : ∑ i : ι, a i ^ q₁ = N₁ ^ q₁ := by
    rw [← Real.rpow_mul (sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _),
      one_div_mul_cancel hq₁.ne', Real.rpow_one]
  have hsplit (t : ℝ) (ht : 0 ≤ t) : t ^ q₂ = t ^ (q₂ - q₁) * t ^ q₁ := by
    rw [← Real.rpow_add' ht (by linarith), sub_add_cancel]
  refine (Real.rpow_le_rpow_iff (rpow_sum_nonneg a q₂ ha) hN₁ hq₂).1 ?_
  rw [← Real.rpow_mul (sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _),
    one_div_mul_cancel hq₂.ne', Real.rpow_one]
  refine (sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [← mul_sum, hpow, ← hsplit _ hN₁])
  have hcoord : a i ≤ N₁ := (Real.rpow_le_rpow_iff (ha i) hN₁ hq₁).1
    (hpow ▸ single_le_sum (fun j _ ↦ Real.rpow_nonneg (ha j) _) (mem_univ i))
  rw [hsplit _ (ha i)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (ha i) hcoord (sub_nonneg.2 hq))
    (Real.rpow_nonneg (ha i) _)

private lemma add_rpow_le_rpow_add_rpow_of_le_one {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hq0 : 0 < q) (hq1 : q ≤ 1) : (x + y) ^ q ≤ x ^ q + y ^ q := by
  rcases (add_nonneg hx hy).eq_or_lt with hxy | hxy
  · simp [show x = 0 by linarith, show y = 0 by linarith, Real.zero_rpow hq0.ne']
  · have hle {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ x + y) : t / (x + y) ≤ (t / (x + y)) ^ q := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg ht0 hxy.le) ((div_le_one hxy).2 ht1) hq0.le hq1
    have h1 : x / (x + y) + y / (x + y) = 1 := by rw [← add_div, div_self hxy.ne']
    have hmul := mul_le_mul_of_nonneg_right (h1 ▸ add_le_add (hle hx (by linarith))
      (hle hy (by linarith))) (Real.rpow_nonneg hxy.le q)
    rwa [one_mul, add_mul, Real.div_rpow hx hxy.le, Real.div_rpow hy hxy.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hxy q).ne',
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hxy q).ne'] at hmul

private lemma add_rpow_le_two_rpow_mul {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    (a + b) ^ r ≤ 2 ^ (r - 1) * (a ^ r + b ^ r) := by
  have hconv := (convexOn_rpow hr).2 (mem_Ici.2 ha) (mem_Ici.2 hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring,
    Real.div_rpow (add_nonneg ha hb) (by norm_num)] at hconv
  have h2r : (0 : ℝ) < 2 ^ r := Real.rpow_pos_of_pos two_pos r
  have hmul := mul_le_mul_of_nonneg_left hconv h2r.le; rw [mul_div_cancel₀ _ h2r.ne'] at hmul
  have hpow : (2 : ℝ) ^ r * (1 / 2 : ℝ) = 2 ^ (r - 1) := by
    rw [Real.rpow_sub two_pos, Real.rpow_one]; ring
  exact hmul.trans_eq (by linear_combination (a ^ r + b ^ r) * hpow)

private lemma rpow_sum_add_le_const {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑ i : ι, (a i + b i) ^ q) ^ (1 / q) ≤ max 1 (2 ^ (1 / q - 1)) *
      ((∑ i : ι, a i ^ q) ^ (1 / q) + (∑ i : ι, b i ^ q) ^ (1 / q)) := by
  rcases le_or_gt 1 q with hq1 | hq1
  · have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq1⟩
    have hq_to : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
    have hnorm (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
        ‖WithLp.toLp (ENNReal.ofReal q) f‖ = (∑ i : ι, f i ^ q) ^ (1 / q) := by
      rw [PiLp.norm_eq_sum (by rwa [hq_to]), hq_to]
      congr 1; exact sum_congr rfl fun i _ ↦ by rw [Real.norm_of_nonneg (hf i)]
    have htri := norm_add_le (WithLp.toLp (ENNReal.ofReal q) a) (WithLp.toLp (ENNReal.ofReal q) b)
    rw [show WithLp.toLp (ENNReal.ofReal q) a + WithLp.toLp (ENNReal.ofReal q) b =
        WithLp.toLp (ENNReal.ofReal q) (fun i ↦ a i + b i) from rfl,
      hnorm _ (fun i ↦ add_nonneg (ha i) (hb i)), hnorm a ha, hnorm b hb] at htri
    exact htri.trans (le_mul_of_one_le_left
      (add_nonneg (rpow_sum_nonneg a q ha) (rpow_sum_nonneg b q hb)) (le_max_left _ _))
  · have hsum_le : ∑ i : ι, (a i + b i) ^ q ≤ (∑ i : ι, a i ^ q) + (∑ i : ι, b i ^ q) :=
      (sum_le_sum fun i _ ↦ add_rpow_le_rpow_add_rpow_of_le_one (ha i) (hb i) hq hq1.le).trans_eq
        sum_add_distrib
    exact (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (add_nonneg (ha _) (hb _)) _)
      hsum_le (one_div_nonneg.2 hq.le)).trans ((add_rpow_le_two_rpow_mul
        (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (ha _) _)
        (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hb _) _) ((one_le_div hq).2 hq1.le)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (add_nonneg (rpow_sum_nonneg a q ha) (rpow_sum_nonneg b q hb))))

/-! ### Part 1: General-exponent weak `ℓ_p` quasi-norm and `(q, p)`-summing theory -/

namespace TauCeti

section WeakLpQuasiNorm

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E ι : Type*}
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]

/-- Weak `ℓ_p` quasi-norm of `x : ι → E` for any real `p > 0` (including `0 < p < 1`). -/
def weakLpQuasiNorm (p : ℝ) (x : ι → E) : ℝ :=
  sSup ((fun φ : StrongDual 𝕜 E ↦ (∑ i : ι, ‖φ (x i)‖ ^ p) ^ (1 / p)) '' Metric.closedBall 0 1)

/-- Defining supremum formula for `weakLpQuasiNorm`. -/
theorem weakLpQuasiNorm_def (p : ℝ) (x : ι → E) : weakLpQuasiNorm 𝕜 p x =
    sSup ((fun φ : StrongDual 𝕜 E ↦ (∑ i : ι, ‖φ (x i)‖ ^ p) ^ (1 / p)) ''
      Metric.closedBall 0 1) := (rfl)

/-- The weak `ℓ_p` quasi-norm is nonnegative. -/
theorem weakLpQuasiNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ weakLpQuasiNorm 𝕜 p x :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ rpow_sum_nonneg _ p fun _ ↦ norm_nonneg _

variable {𝕜}

private lemma bddAbove_weakLpQuasiNorm_image {p : ℝ} (hp : 0 < p) (x : ι → E) :
    BddAbove ((fun φ : StrongDual 𝕜 E ↦ (∑ i : ι, ‖φ (x i)‖ ^ p) ^ (1 / p)) ''
      Metric.closedBall 0 1) :=
  ⟨(∑ i : ι, ‖x i‖ ^ p) ^ (1 / p), fun _ ⟨φ, hφ, h⟩ ↦ h ▸ Real.rpow_le_rpow
    (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _)
      ((φ.le_opNorm (x i)).trans (mul_le_of_le_one_left (norm_nonneg _)
        (mem_closedBall_zero_iff.1 hφ))) hp.le) (one_div_nonneg.2 hp.le)⟩

/-- Dual closed-unit-ball characterization of upper bounds on `weakLpQuasiNorm 𝕜 p x` (`0 < p`). -/
theorem weakLpQuasiNorm_le_iff_unitBall {p C : ℝ} (hp : 0 < p) (x : ι → E) :
    weakLpQuasiNorm 𝕜 p x ≤ C ↔
      ∀ φ : StrongDual 𝕜 E, ‖φ‖ ≤ 1 → (∑ i : ι, ‖φ (x i)‖ ^ p) ^ (1 / p) ≤ C :=
  ⟨fun h φ hφ ↦ (le_csSup (bddAbove_weakLpQuasiNorm_image hp x)
    ⟨φ, mem_closedBall_zero_iff.2 hφ, rfl⟩).trans h,
   fun h ↦ csSup_le ((Metric.nonempty_closedBall.2 zero_le_one).image _) fun _ ⟨φ, hφ, hrfl⟩ ↦
    hrfl ▸ h φ (mem_closedBall_zero_iff.1 hφ)⟩

/-- **Hölder's inequality for weak `ℓ_p` quasi-norms** (`1 / p = 1 / s + 1 / q`, `0 < s, q, p`). -/
theorem weakLpQuasiNorm_smul_le {s q p : ℝ} (hspq : s.HolderTriple q p) (c : ι → 𝕜) (x : ι → E) :
    weakLpQuasiNorm 𝕜 p (fun i ↦ c i • x i) ≤
      (∑ i : ι, ‖c i‖ ^ s) ^ (1 / s) * weakLpQuasiNorm 𝕜 q x := by
  have hs := hspq.pos; have hq := hspq.symm.pos; have hp := hspq.pos'
  have hc : 0 ≤ ∑ i : ι, ‖c i‖ ^ s := sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [weakLpQuasiNorm_le_iff_unitBall hp]; intro φ hφ
  have hφx := (weakLpQuasiNorm_le_iff_unitBall hq x).1 le_rfl φ hφ
  have hb : 0 ≤ ∑ i : ι, ‖φ (x i)‖ ^ q := sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  simp only [map_smul, smul_eq_mul, norm_mul]
  refine (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity) (by
    simpa [abs_mul] using Real.Lr_rpow_le_Lp_mul_Lq univ
      (fun i ↦ ‖c i‖) (fun i ↦ ‖φ (x i)‖) hspq) (one_div_nonneg.2 hp.le)).trans ?_
  have heq : ((∑ i : ι, ‖c i‖ ^ s) ^ (p / s) * (∑ i : ι, ‖φ (x i)‖ ^ q) ^ (p / q)) ^ (1 / p) =
      (∑ i : ι, ‖c i‖ ^ s) ^ (1 / s) * (∑ i : ι, ‖φ (x i)‖ ^ q) ^ (1 / q) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc, ← Real.rpow_mul hb]
    congr 2 <;> field_simp [hs.ne', hq.ne', hp.ne']
  exact heq.trans_le (mul_le_mul_of_nonneg_left hφx (Real.rpow_nonneg hc _))

end WeakLpQuasiNorm

section WeakLpQuasiNormDensely

variable {𝕜 E F ι : Type*} [DenselyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι]

/-- For `1 ≤ p` over a densely normed field, `weakLpQuasiNorm 𝕜 p` equals
`TauCeti.weakLpNorm (ENNReal.ofReal p)`. -/
theorem weakLpQuasiNorm_eq_weakLpNorm {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : ι → E) : weakLpQuasiNorm 𝕜 p x = weakLpNorm (𝕜 := 𝕜) (ENNReal.ofReal p) x := by
  have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_lt_one.trans_le hp).le
  rw [weakLpQuasiNorm_def, weakLpNorm_eq_sSup]; congr 1; ext y; simp only [mem_image]
  exact exists_congr fun φ ↦ and_congr_right fun _ ↦ by
    rw [PiLp.norm_eq_sum (by rw [hto]; linarith), hto]

/-- Homogeneous evaluation bound over a densely normed field (`0 < p`). -/
theorem norm_eval_rpow_sum_le_weakLpQuasiNorm {p : ℝ} (hp : 0 < p) (x : ι → E)
    (φ : StrongDual 𝕜 E) : (∑ i : ι, ‖φ (x i)‖ ^ p) ^ (1 / p) ≤ weakLpQuasiNorm 𝕜 p x * ‖φ‖ := by
  rcases (norm_nonneg φ).eq_or_lt with hφ0 | hφpos
  · have h0 (i : ι) : ‖φ (x i)‖ = 0 :=
      le_antisymm ((φ.le_opNorm (x i)).trans (by simp [← hφ0])) (norm_nonneg _)
    simp_rw [h0]; rw [rpow_sum_zero hp, ← hφ0, mul_zero]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set W := weakLpQuasiNorm 𝕜 p x; have hW : 0 ≤ W := weakLpQuasiNorm_nonneg 𝕜 p x
    have hsc {c : 𝕜} (hφc : ‖φ‖ < ‖c‖) : (∑ i : ι, ‖φ (x i)‖ ^ p) ^ (1 / p) ≤ ‖c‖ * W := by
      have hc : 0 < ‖c‖ := hφpos.trans hφc
      have hle := (weakLpQuasiNorm_le_iff_unitBall hp x).1 le_rfl (c⁻¹ • φ)
        (by rw [norm_smul, norm_inv]; exact (inv_mul_le_iff₀ hc).2 (by linarith))
      simp only [smul_apply, smul_eq_mul, norm_mul, norm_inv,
        rpow_sum_mul_const hp (inv_nonneg.2 hc.le) fun _ ↦ norm_nonneg _] at hle
      rwa [inv_mul_le_iff₀ hc] at hle
    rcases hW.eq_or_lt with hW0 | hWpos
    · obtain ⟨c, hφc, _⟩ :=
        DenselyNormedField.lt_norm_lt (α := 𝕜) ‖φ‖ (‖φ‖ + 1) (norm_nonneg φ) (lt_add_one _)
      have hle := hsc hφc; rw [← hW0, mul_zero] at hle; linarith [mul_nonneg hW (norm_nonneg φ)]
    · obtain ⟨c, hφc, hct⟩ := DenselyNormedField.lt_norm_lt (α := 𝕜) ‖φ‖ (‖φ‖ + ε / W)
        (norm_nonneg φ) (lt_add_of_pos_right _ (div_pos hε hWpos))
      exact (hsc hφc).trans ((mul_le_mul_of_nonneg_right hct.le hW).trans_eq
        (by field_simp [hWpos.ne']))

/-- Bounded operators scale `weakLpQuasiNorm 𝕜 p` (`0 < p`) by at most `‖T‖`. -/
theorem weakLpQuasiNorm_comp_le {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) (x : ι → E) :
    weakLpQuasiNorm 𝕜 p (T ∘ x) ≤ ‖T‖ * weakLpQuasiNorm 𝕜 p x := by
  rw [weakLpQuasiNorm_le_iff_unitBall hp]; intro φ hφ
  exact (norm_eval_rpow_sum_le_weakLpQuasiNorm hp x (φ.comp T)).trans
    ((mul_le_mul_of_nonneg_left ((φ.opNorm_comp_le T).trans
      (mul_le_mul_of_nonneg_right hφ (norm_nonneg T)))
      (weakLpQuasiNorm_nonneg 𝕜 p x)).trans_eq (by ring))

end WeakLpQuasiNormDensely

end TauCeti

namespace ContinuousLinearMap

section QPSummingQuasiENorm

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Extended general-exponent `(q, p)`-summing quasi-gauge `π_{q, p}(T) ∈ [0, ∞]` (`0 < q, p < ∞`).
-/
def qpSummingQuasiENorm (q p : ℝ) (T : E →L[𝕜] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : Fin n → E), ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) /
    ENNReal.ofReal (TauCeti.weakLpQuasiNorm 𝕜 p x)

/-- Defining supremum formula for `qpSummingQuasiENorm`. -/
theorem qpSummingQuasiENorm_def (q p : ℝ) (T : E →L[𝕜] F) : T.qpSummingQuasiENorm q p =
    ⨆ (n : ℕ) (x : Fin n → E), ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) /
      ENNReal.ofReal (TauCeti.weakLpQuasiNorm 𝕜 p x) := (rfl)

/-- Extended-real upper-bound characterization of `qpSummingQuasiENorm` for finite `C`. -/
theorem qpSummingQuasiENorm_le_iff {q p : ℝ} {T : E →L[𝕜] F} {C : ℝ≥0∞} (hC : C ≠ ∞) :
    T.qpSummingQuasiENorm q p ≤ C ↔ ∀ (n : ℕ) (x : Fin n → E),
      ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) ≤
        C * ENNReal.ofReal (TauCeti.weakLpQuasiNorm 𝕜 p x) := by
  simp only [qpSummingQuasiENorm_def, iSup_le_iff]
  exact forall₂_congr fun _ _ ↦ ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl ENNReal.ofReal_ne_top)

/-- Real upper-bound characterization of `qpSummingQuasiENorm` for `0 ≤ C`. -/
theorem qpSummingQuasiENorm_le_ofReal_iff {q p : ℝ} {T : E →L[𝕜] F} {C : ℝ} (hC : 0 ≤ C) :
    T.qpSummingQuasiENorm q p ≤ ENNReal.ofReal C ↔ ∀ (n : ℕ) (x : Fin n → E),
      (∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q) ≤ C * TauCeti.weakLpQuasiNorm 𝕜 p x := by
  rw [qpSummingQuasiENorm_le_iff ENNReal.ofReal_ne_top]
  exact forall₂_congr fun _ _ ↦ by
    rw [← ENNReal.ofReal_mul hC,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (TauCeti.weakLpQuasiNorm_nonneg 𝕜 p _))]

/-- The zero operator has zero general-exponent `(q, p)`-summing quasi-gauge (`0 < q`). -/
@[simp] theorem qpSummingQuasiENorm_zero {q : ℝ} (hq : 0 < q) (p : ℝ) :
    (0 : E →L[𝕜] F).qpSummingQuasiENorm q p = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← ENNReal.ofReal_zero, qpSummingQuasiENorm_le_ofReal_iff le_rfl]
  intro _ _; simp only [zero_apply, norm_zero, zero_mul]; exact (rpow_sum_zero hq).le

/-- Absolute homogeneity of `qpSummingQuasiENorm` for `0 < q`. -/
theorem qpSummingQuasiENorm_smul {q : ℝ} (hq : 0 < q) (p : ℝ) (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).qpSummingQuasiENorm q p = ‖c‖ₑ * T.qpSummingQuasiENorm q p := by
  have h (n : ℕ) (x : Fin n → E) :
      ENNReal.ofReal ((∑ i : Fin n, ‖(c • T) (x i)‖ ^ q) ^ (1 / q)) =
        ‖c‖ₑ * ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) := by
    simp only [smul_apply, norm_smul, rpow_sum_mul_const hq (norm_nonneg c) fun _ ↦ norm_nonneg _,
      ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]
  simp only [qpSummingQuasiENorm_def, h, mul_div_assoc, ENNReal.mul_iSup]

/-- Left ideal inequality `π_{q, p}(A ∘ T) ≤ ‖A‖ * π_{q, p}(T)` for `0 < q`. -/
theorem qpSummingQuasiENorm_comp_left_le {q : ℝ} (hq : 0 < q) (p : ℝ)
    (A : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (A ∘L T).qpSummingQuasiENorm q p ≤ ‖A‖ₑ * T.qpSummingQuasiENorm q p := by
  refine iSup₂_le fun n x ↦ ?_
  have hle : ENNReal.ofReal ((∑ i : Fin n, ‖(A ∘L T) (x i)‖ ^ q) ^ (1 / q)) ≤
      ‖A‖ₑ * ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg A),
      ← rpow_sum_mul_const hq (norm_nonneg A) fun _ ↦ norm_nonneg _]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (A.le_opNorm (T (x i))) hq.le)
      (one_div_nonneg.2 hq.le))
  refine (ENNReal.div_le_div_right hle _).trans ?_; rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_iSup₂ (f := fun (n : ℕ) (x : Fin n → E) ↦
    ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) /
      ENNReal.ofReal (TauCeti.weakLpQuasiNorm 𝕜 p x)) n x) bot_le

/-- Anti-monotonicity of `qpSummingQuasiENorm` in the left exponent (`0 < q₁ ≤ q₂`). -/
theorem qpSummingQuasiENorm_anti_left {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (p : ℝ)
    (T : E →L[𝕜] F) : T.qpSummingQuasiENorm q₂ p ≤ T.qpSummingQuasiENorm q₁ p :=
  iSup₂_mono fun _ x ↦ by gcongr; exact rpow_sum_mono_exponent hq₁ hq fun _ ↦ norm_nonneg _

/-- The `(q, p)`-summing quasi-gauge dominates the operator norm (`0 < q, 0 < p`). -/
theorem enorm_le_qpSummingQuasiENorm {q p : ℝ} (hq : 0 < q) (hp : 0 < p) (T : E →L[𝕜] F) :
    ‖T‖ₑ ≤ T.qpSummingQuasiENorm q p := by
  refine T.opENorm_le_bound fun v ↦ ?_
  rcases eq_or_ne ‖v‖ₑ 0 with hv | hv
  · simpa [hv] using T.le_opENorm v
  let x : Fin 1 → E := fun _ ↦ v
  have hw : ENNReal.ofReal (TauCeti.weakLpQuasiNorm 𝕜 p x) ≤ ‖v‖ₑ := by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((TauCeti.weakLpQuasiNorm_le_iff_unitBall hp x).2 fun φ hφ ↦ ?_)
    simpa only [x, rpow_sum_const hp (norm_nonneg _), Nat.cast_one, Real.one_rpow, one_mul] using
      (φ.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)
  have hle := le_iSup₂ (f := fun (n : ℕ) (x : Fin n → E) ↦
    ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) /
      ENNReal.ofReal (TauCeti.weakLpQuasiNorm 𝕜 p x)) 1 x
  simp only [x, rpow_sum_const hq (norm_nonneg _), Nat.cast_one, Real.one_rpow, one_mul,
    ofReal_norm] at hle
  exact (ENNReal.div_le_iff_le_mul (Or.inl hv) (Or.inl eNorm_ne_top)).1
    ((ENNReal.div_le_div_left hw _).trans hle)

/-- Quasi-triangle inequality for `qpSummingQuasiENorm` (`0 < q < ∞`), with constant
`max 1 (2 ^ (1 / q - 1))`. -/
theorem qpSummingQuasiENorm_add_le_const {q : ℝ} (hq : 0 < q) (p : ℝ) (S T : E →L[𝕜] F) :
    (S + T).qpSummingQuasiENorm q p ≤ ENNReal.ofReal (max 1 (2 ^ (1 / q - 1))) *
      (S.qpSummingQuasiENorm q p + T.qpSummingQuasiENorm q p) := by
  set C : ℝ := max 1 (2 ^ (1 / q - 1)); refine iSup₂_le fun n x ↦ ?_
  have hnum : (∑ i : Fin n, ‖(S + T) (x i)‖ ^ q) ^ (1 / q) ≤
      C * ((∑ i : Fin n, ‖S (x i)‖ ^ q) ^ (1 / q) + (∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) :=
    (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _)
        (by simpa only [add_apply] using norm_add_le (S (x i)) (T (x i))) hq.le)
      (one_div_nonneg.2 hq.le)).trans
      (rpow_sum_add_le_const hq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  have hAB : ENNReal.ofReal ((∑ i : Fin n, ‖(S + T) (x i)‖ ^ q) ^ (1 / q)) ≤ ENNReal.ofReal C *
      (ENNReal.ofReal ((∑ i : Fin n, ‖S (x i)‖ ^ q) ^ (1 / q)) +
        ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q))) := by
    rw [← ENNReal.ofReal_add (rpow_sum_nonneg _ q fun _ ↦ norm_nonneg _)
      (rpow_sum_nonneg _ q fun _ ↦ norm_nonneg _),
      ← ENNReal.ofReal_mul (zero_le_one.trans (le_max_left _ _))]
    exact ENNReal.ofReal_le_ofReal hnum
  refine (ENNReal.div_le_div_right hAB _).trans ?_; rw [mul_div_assoc, ENNReal.add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_iSup₂ (f := fun (n : ℕ) (x : Fin n → E) ↦
      ENNReal.ofReal ((∑ i : Fin n, ‖S (x i)‖ ^ q) ^ (1 / q)) /
        ENNReal.ofReal (TauCeti.weakLpQuasiNorm 𝕜 p x)) n x)
    (le_iSup₂ (f := fun (n : ℕ) (x : Fin n → E) ↦
      ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) /
        ENNReal.ofReal (TauCeti.weakLpQuasiNorm 𝕜 p x)) n x)) bot_le

/-- Lower semicontinuity of `qpSummingQuasiENorm q p` (`0 < q`) in the operator-norm topology. -/
theorem lowerSemicontinuous_qpSummingQuasiENorm {q : ℝ} (hq : 0 < q) (p : ℝ) :
    LowerSemicontinuous (qpSummingQuasiENorm q p : (E →L[𝕜] F) → ℝ≥0∞) := by
  refine lowerSemicontinuous_iSup fun n ↦ lowerSemicontinuous_iSup fun x ↦ ?_
  have hsum : Continuous fun T : E →L[𝕜] F ↦ ∑ i : Fin n, ‖T (x i)‖ ^ q := by
    induction (univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simpa using (continuous_const : Continuous fun _ : E →L[𝕜] F ↦ (0 : ℝ))
    | cons a s _ ih =>
      simp_rw [Finset.sum_cons]
      exact ((continuous_norm.comp (continuous_eval_const (x a))).rpow_const
        fun _ ↦ Or.inr hq.le).add ih
  have hc := ENNReal.continuous_ofReal.comp
    (hsum.rpow_const fun _ ↦ Or.inr (one_div_nonneg.2 hq.le))
  rcases eq_or_ne (ENNReal.ofReal (TauCeti.weakLpQuasiNorm 𝕜 p x)) 0 with hx | hx
  · have h : (fun T : E →L[𝕜] F ↦
        ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) /
          ENNReal.ofReal (TauCeti.weakLpQuasiNorm 𝕜 p x)) =
        fun T ↦ ⨆ k : ℕ, ENNReal.ofReal ((∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q)) * k := by
      funext T; rw [hx, div_eq_mul_inv, ENNReal.inv_zero, ← ENNReal.iSup_natCast, ENNReal.mul_iSup]
    exact h ▸ lowerSemicontinuous_iSup fun k ↦
      ((ENNReal.continuous_mul_const (ENNReal.natCast_ne_top k)).comp hc).lowerSemicontinuous
  · exact ((ENNReal.continuous_div_const _ hx).comp hc).lowerSemicontinuous

end QPSummingQuasiENorm

section QPSummingQuasiENormDensely

variable {𝕜 E F G : Type*} [DenselyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- When `0 < q` and `1 ≤ p` over a densely normed field, `qpSummingQuasiENorm q p` equals
`qpSummingENorm (ENNReal.ofReal q) (ENNReal.ofReal p)`. -/
theorem qpSummingQuasiENorm_eq_qpSummingENorm {q p : ℝ} (hq : 0 < q) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (T : E →L[𝕜] F) :
    T.qpSummingQuasiENorm q p = T.qpSummingENorm (ENNReal.ofReal q) (ENNReal.ofReal p) := by
  have hq_to : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  simp only [qpSummingQuasiENorm_def, qpSummingENorm_def]
  exact iSup_congr fun n ↦ iSup_congr fun x ↦ by
    rw [TauCeti.weakLpQuasiNorm_eq_weakLpNorm hp x, PiLp.norm_eq_sum (by rwa [hq_to]), hq_to]

/-- Right ideal inequality `π_{q, p}(T ∘ B) ≤ π_{q, p}(T) * ‖B‖` for `0 < q, 0 < p`. -/
theorem qpSummingQuasiENorm_comp_right_le {q p : ℝ} (hq : 0 < q) (hp : 0 < p)
    (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (T ∘L B).qpSummingQuasiENorm q p ≤ T.qpSummingQuasiENorm q p * ‖B‖ₑ := by
  rcases eq_or_ne (T.qpSummingQuasiENorm q p) ∞ with hT | hT
  · rcases eq_or_ne ‖B‖ₑ 0 with hB | hB
    · have hB' : ‖B‖ = 0 := by simpa using congrArg ENNReal.toReal hB
      have hTB : ‖T ∘L B‖ = 0 :=
        le_antisymm ((opNorm_comp_le T B).trans (by simp [hB'])) (norm_nonneg _)
      have hle : (T ∘L B).qpSummingQuasiENorm q p ≤ ENNReal.ofReal 0 := by
        rw [qpSummingQuasiENorm_le_ofReal_iff le_rfl]; intro n x
        have hxi (i : Fin n) : ‖(T ∘L B) (x i)‖ = 0 :=
          le_antisymm ((T ∘L B).le_opNorm (x i) |>.trans (by simp [hTB])) (norm_nonneg _)
        simp_rw [hxi, zero_mul]; exact (rpow_sum_zero hq).le
      exact (hle.trans_eq ENNReal.ofReal_zero).trans bot_le
    · simp [hT, ENNReal.top_mul hB]
  · rw [qpSummingQuasiENorm_le_iff (ENNReal.mul_ne_top hT eNorm_ne_top)]; intro n x
    refine ((qpSummingQuasiENorm_le_iff hT).1 le_rfl n (B ∘ x)).trans ?_
    rw [mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg B)]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_ofReal (TauCeti.weakLpQuasiNorm_comp_le hp B x)) bot_le

end QPSummingQuasiENormDensely

/-- **General-exponent inclusion theorem (`0 < r₁ ≤ r₂`).** Over `ℝ` or `ℂ`,
`π_{r₂, r₂}(T) ≤ π_{r₁, r₁}(T)` for all `0 < r₁ ≤ r₂` (including `0 < r₁ < 1`). -/
theorem qpSummingQuasiENorm_self_anti {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ ≤ r₂) (T : E →L[𝕜] F) :
    T.qpSummingQuasiENorm r₂ r₂ ≤ T.qpSummingQuasiENorm r₁ r₁ := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases eq_or_ne (T.qpSummingQuasiENorm r₁ r₁) ∞ with hT | hT
  · simp [hT]
  have hr₂ : 0 < r₂ := hr₁.trans hlt; have hdiff : 0 < r₂ - r₁ := sub_pos.2 hlt
  have hs : (r₁ * r₂ / (r₂ - r₁)).HolderTriple r₂ r₁ :=
    ⟨by field_simp [hr₁.ne', hr₂.ne', hdiff.ne']; ring, div_pos (mul_pos hr₁ hr₂) hdiff, hr₂⟩
  rw [← ENNReal.ofReal_toReal hT, qpSummingQuasiENorm_le_ofReal_iff ENNReal.toReal_nonneg]
  intro n x; set S := ∑ i : Fin n, ‖T (x i)‖ ^ r₂
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rcases hS0.eq_or_lt with hS | hS
  · rw [← hS, Real.zero_rpow (one_div_pos.2 hr₂).ne']
    exact mul_nonneg ENNReal.toReal_nonneg (TauCeti.weakLpQuasiNorm_nonneg 𝕜 r₂ x)
  let c : Fin n → 𝕜 := fun i ↦ ((‖T (x i)‖ ^ ((r₂ - r₁) / r₁) : ℝ) : 𝕜)
  have hc (i : Fin n) : ‖c i‖ = ‖T (x i)‖ ^ ((r₂ - r₁) / r₁) := by
    simp [c, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hcs : ∑ i : Fin n, ‖c i‖ ^ (r₁ * r₂ / (r₂ - r₁)) = S := sum_congr rfl fun i _ ↦ by
    rw [hc, ← Real.rpow_mul (norm_nonneg _)]; congr 1; field_simp [hr₁.ne', hdiff.ne']
  have hTc : (∑ i : Fin n, ‖T (c i • x i)‖ ^ r₁) ^ (1 / r₁) = S ^ (1 / r₁) := by
    congr 1; refine sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, norm_smul, hc, ← Real.rpow_add_one' (norm_nonneg _) (by positivity),
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1; field_simp [hr₁.ne']; ring
  have key := ((qpSummingQuasiENorm_le_ofReal_iff ENNReal.toReal_nonneg).1
    (by rw [ENNReal.ofReal_toReal hT]) n (fun i ↦ c i • x i)).trans (mul_le_mul_of_nonneg_left
    (TauCeti.weakLpQuasiNorm_smul_le hs c x) ENNReal.toReal_nonneg)
  rw [hTc, hcs, hs.one_div_eq, Real.rpow_add hS, mul_left_comm] at key
  exact le_of_mul_le_mul_left key (Real.rpow_pos_of_pos hS _)

end ContinuousLinearMap

namespace TauCeti

section IsQPSummingGeneral

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- `T : E →L[𝕜] F` is *general-exponent `(q, p)`-summing* if `T.qpSummingQuasiENorm q p < ∞`. -/
def IsQPSummingGeneral (q p : ℝ) (T : E →L[𝕜] F) : Prop := T.qpSummingQuasiENorm q p < ∞

/-- Definitional characterization of `IsQPSummingGeneral`. -/
theorem isQPSummingGeneral_def {q p : ℝ} {T : E →L[𝕜] F} :
    IsQPSummingGeneral q p T ↔ T.qpSummingQuasiENorm q p < ∞ := Iff.rfl

/-- Quantitative characterization of `IsQPSummingGeneral`. -/
theorem isQPSummingGeneral_iff {q p : ℝ} {T : E →L[𝕜] F} :
    IsQPSummingGeneral q p T ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → E),
      (∑ i : Fin n, ‖T (x i)‖ ^ q) ^ (1 / q) ≤ C * weakLpQuasiNorm 𝕜 p x := by
  refine ⟨fun hT ↦ ⟨(T.qpSummingQuasiENorm q p).toReal, ENNReal.toReal_nonneg, ?_⟩,
    fun ⟨C, hC, h⟩ ↦ ((ContinuousLinearMap.qpSummingQuasiENorm_le_ofReal_iff hC).2 h).trans_lt
      ENNReal.ofReal_lt_top⟩
  rw [← ContinuousLinearMap.qpSummingQuasiENorm_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hT.ne]

end IsQPSummingGeneral

/-- A nonzero `(q, p)`-summing operator (`0 < q, 0 < p`) forces `p ≤ q`. -/
theorem IsQPSummingGeneral.le_of_ne_zero {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {q p : ℝ} (hq : 0 < q) (hp : 0 < p) {T : E →L[𝕜] F} (hT : T ≠ 0)
    (hsum : IsQPSummingGeneral q p T) : p ≤ q := by
  obtain ⟨v, hv⟩ : ∃ v : E, T v ≠ 0 := by by_contra! hall; exact hT (ContinuousLinearMap.ext hall)
  have hTv : 0 < ‖T v‖ := norm_pos_iff.2 hv
  obtain ⟨C, hC0, hC⟩ := isQPSummingGeneral_iff.1 hsum
  have hinv : 1 / q ≤ 1 / p := le_of_forall_rpow_le_mul_rpow (C := C * ‖v‖ / ‖T v‖) fun n ↦ by
    let x : Fin (n + 1) → E := fun _ ↦ v
    have hw : weakLpQuasiNorm 𝕜 p x ≤ ((n : ℝ) + 1) ^ (1 / p) * ‖v‖ :=
      (weakLpQuasiNorm_le_iff_unitBall hp x).2 fun φ hφ ↦ by
        simpa only [x, rpow_sum_const hp (norm_nonneg _), Nat.cast_add, Nat.cast_one] using
          mul_le_mul_of_nonneg_left
            ((φ.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)) (by positivity)
    have hmul : ((n : ℝ) + 1) ^ (1 / q) * ‖T v‖ ≤ C * (((n : ℝ) + 1) ^ (1 / p) * ‖v‖) := by
      simpa only [x, rpow_sum_const hq (norm_nonneg _), Nat.cast_add, Nat.cast_one] using
        (hC (n + 1) x).trans (mul_le_mul_of_nonneg_left hw hC0)
    rw [div_mul_eq_mul_div, le_div_iff₀ hTv]; linarith
  simpa [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.2 hq) hinv

section IsQPSummingGeneralDensely

variable {𝕜 E F : Type*} [DenselyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- When `0 < q` and `1 ≤ p` over a densely normed field, `IsQPSummingGeneral q p T` is equivalent
to `IsQPSumming (ENNReal.ofReal q) (ENNReal.ofReal p) T`. -/
theorem isQPSummingGeneral_iff_isQPSumming {q p : ℝ} (hq : 0 < q) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {T : E →L[𝕜] F} :
    IsQPSummingGeneral q p T ↔ IsQPSumming (ENNReal.ofReal q) (ENNReal.ofReal p) T := by
  have hq_to : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  rw [isQPSummingGeneral_iff, isQPSumming_iff]
  exact exists_congr fun C ↦ and_congr_right fun _ ↦ forall₂_congr fun n x ↦ by
    rw [weakLpQuasiNorm_eq_weakLpNorm hp x, PiLp.norm_eq_sum (by rwa [hq_to]), hq_to]

/-- On the diagonal `p ≥ 1` over a densely normed field, `IsQPSummingGeneral p p T` is equivalent
to membership in `absolutelySummingOperators 𝕜 (ENNReal.ofReal p) E F`. -/
theorem isQPSummingGeneral_self_iff_mem_absolutelySummingOperators {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {T : E →L[𝕜] F} :
    IsQPSummingGeneral p p T ↔ T ∈ absolutelySummingOperators 𝕜 (ENNReal.ofReal p) E F := by
  rw [isQPSummingGeneral_iff_isQPSumming (zero_lt_one.trans_le hp) hp, isQPSumming_self_iff]

end IsQPSummingGeneralDensely

/-- Diagonal upward monotonicity of `IsQPSummingGeneral` (`0 < r₁ ≤ r₂`) over `ℝ` or `ℂ`. -/
theorem IsQPSummingGeneral.mono_diag {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ ≤ r₂) {T : E →L[𝕜] F}
    (hT : IsQPSummingGeneral r₁ r₁ T) : IsQPSummingGeneral r₂ r₂ T :=
  (T.qpSummingQuasiENorm_self_anti hr₁ h).trans_lt hT

end TauCeti

/-! ### Part 2: Approximable operators, closed operator ideals, and Baire uniform summing bound -/

namespace ContinuousLinearMap

section Approximable

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private def finiteRankSubmodule : Submodule 𝕜 (E →L[𝕜] F) where
  carrier := {T : E →L[𝕜] F | T.toLinearMap.HasFiniteRange}
  zero_mem' := by simp
  add_mem' {S T} hS hT := by simpa using hS.add hT
  smul_mem' c {T} hT := by
    have h : (c • T).toLinearMap = (c • LinearMap.id (R := 𝕜) (M := F)) ∘ₗ T.toLinearMap := by
      ext x; simp
    rw [Set.mem_ofPred_eq, h]; exact hT.comp_left _

/-- Closed submodule of **approximable operators** `E →L[𝕜] F`: closure of finite-rank maps. -/
def approximableOperators : Submodule 𝕜 (E →L[𝕜] F) where
  carrier := closure {T : E →L[𝕜] F | T.toLinearMap.HasFiniteRange}
  add_mem' := (finiteRankSubmodule 𝕜 E F).topologicalClosure.add_mem'
  zero_mem' := (finiteRankSubmodule 𝕜 E F).topologicalClosure.zero_mem'
  smul_mem' := (finiteRankSubmodule 𝕜 E F).topologicalClosure.smul_mem'

variable {𝕜 E F}

/-- Membership in `approximableOperators` is membership in the closure of finite-rank maps. -/
@[simp, grind =] theorem mem_approximableOperators_iff {T : E →L[𝕜] F} :
    T ∈ approximableOperators 𝕜 E F ↔
      T ∈ closure {S : E →L[𝕜] F | S.toLinearMap.HasFiniteRange} := Iff.rfl

/-- `approximableOperators` is closed in the operator-norm topology. -/
theorem isClosed_approximableOperators :
    IsClosed (approximableOperators 𝕜 E F : Set (E →L[𝕜] F)) := isClosed_closure

/-- Every continuous linear map of finite rank is approximable. -/
theorem hasFiniteRange_mem_approximableOperators {T : E →L[𝕜] F}
    (hT : T.toLinearMap.HasFiniteRange) : T ∈ approximableOperators 𝕜 E F := subset_closure hT

private lemma smulRight_hasFiniteRange (f : StrongDual 𝕜 E) (y : F) :
    (f.smulRight y).toLinearMap.HasFiniteRange := by
  have h : (f.smulRight y).toLinearMap = (toSpanSingleton 𝕜 y).toLinearMap ∘ₗ f.toLinearMap := by
    ext x; simp
  rw [h]; exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _

/-- Every rank-one operator `x ↦ f x • y` is approximable. -/
theorem smulRight_mem_approximableOperators (f : StrongDual 𝕜 E) (y : F) :
    f.smulRight y ∈ approximableOperators 𝕜 E F :=
  hasFiniteRange_mem_approximableOperators (smulRight_hasFiniteRange f y)

/-- A submodule `I` of `E →L[𝕜] F` is a **closed operator ideal** if it is closed and contains
every rank-one operator. -/
def IsClosedOperatorIdeal (I : Submodule 𝕜 (E →L[𝕜] F)) : Prop :=
  IsClosed (I : Set (E →L[𝕜] F)) ∧ ∀ (f : StrongDual 𝕜 E) (y : F), f.smulRight y ∈ I

/-- Unfolding characterization of `IsClosedOperatorIdeal`. -/
@[simp, grind =] theorem isClosedOperatorIdeal_iff {I : Submodule 𝕜 (E →L[𝕜] F)} :
    IsClosedOperatorIdeal I ↔
      IsClosed (I : Set (E →L[𝕜] F)) ∧ ∀ (f : StrongDual 𝕜 E) (y : F), f.smulRight y ∈ I := Iff.rfl

/-- `approximableOperators` is a closed operator ideal. -/
theorem isClosedOperatorIdeal_approximableOperators :
    IsClosedOperatorIdeal (approximableOperators 𝕜 E F) :=
  ⟨isClosed_approximableOperators, smulRight_mem_approximableOperators⟩

end Approximable

section ApproximableNormed

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Every approximable operator into a Banach space over a locally compact field is compact. -/
theorem approximableOperators_le_compactOperator [LocallyCompactSpace 𝕜] [CompleteSpace F] :
    approximableOperators 𝕜 E F ≤ compactOperator (RingHom.id 𝕜) E F :=
  closure_minimal (fun _ hS ↦ hS.isCompactOperator) isClosed_setOfPred_isCompactOperator

/-- Every closed operator ideal over a complete field and separated codomain contains all
approximable operators. -/
theorem IsClosedOperatorIdeal.approximableOperators_le [CompleteSpace 𝕜]
    {I : Submodule 𝕜 (E →L[𝕜] F)} (hI : IsClosedOperatorIdeal I) :
    approximableOperators 𝕜 E F ≤ I := by
  refine closure_minimal (fun T hT ↦ ?_) hI.1
  have : Module.Finite 𝕜 T.toLinearMap.range := Module.Finite.iff_fg.mpr hT
  let b := Module.finBasis 𝕜 T.toLinearMap.range
  let f (i : Fin (Module.finrank 𝕜 T.toLinearMap.range)) : StrongDual 𝕜 E :=
    (LinearMap.toContinuousLinearMap (b.coord i)) ∘L T.rangeRestrict
  have hrepr : T = ∑ i, (f i).smulRight (b i : F) := by
    ext x; simp only [sum_apply, smulRight_apply, f, comp_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    simpa only [Submodule.coe_sum, Submodule.coe_smul, coe_codRestrict_apply] using
      (congrArg Subtype.val (b.sum_repr (T.rangeRestrict x))).symm
  exact hrepr ▸ Submodule.sum_mem I fun i _ ↦ hI.2 (f i) (b i : F)

/-- Over a locally compact field and Banach codomain, `compactOperator` is a closed operator ideal.
-/
theorem isClosedOperatorIdeal_compactOperator [LocallyCompactSpace 𝕜] [CompleteSpace F] :
    IsClosedOperatorIdeal (compactOperator (RingHom.id 𝕜) E F) :=
  ⟨isClosed_setOfPred_isCompactOperator, fun f y ↦ (smulRight_hasFiniteRange f y).isCompactOperator⟩

end ApproximableNormed

/-- **Baire-category uniform summing bound on approximable operators.** If `F` is a Banach space
over a densely normed field (in particular `ℝ` or `ℂ`) and every approximable `u : E →L[𝕜] F` is
`(q, p)`-summing (`0 < q`), then `π_{q, p}(u) ≤ K ‖u‖` uniformly on `approximableOperators`. -/
theorem exists_qpSummingQuasiENorm_le_mul_norm_of_approximable {𝕜 E F : Type*}
    [DenselyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {q : ℝ} (hq : 0 < q) (p : ℝ)
    (hall : ∀ u ∈ approximableOperators 𝕜 E F, TauCeti.IsQPSummingGeneral q p u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ approximableOperators 𝕜 E F,
      u.qpSummingQuasiENorm q p ≤ ENNReal.ofReal (K * ‖u‖) := by
  let A := approximableOperators 𝕜 E F
  have : CompleteSpace A := isClosed_approximableOperators.completeSpace_coe
  let S : ℕ → Set A := fun m ↦ {u : A | (u : E →L[𝕜] F).qpSummingQuasiENorm q p ≤ m}
  have hclosed (m : ℕ) : IsClosed (S m) := by
    have hlsc := (lowerSemicontinuous_qpSummingQuasiENorm (E := E) (F := F) hq p).comp
      (continuous_subtype_val (p := (· ∈ A)))
    have hcompl : (S m)ᶜ = {u : A | (m : ℝ≥0∞) < (u : E →L[𝕜] F).qpSummingQuasiENorm q p} := by
      ext u; simp [S]
    exact isOpen_compl_iff.1 (hcompl ▸ hlsc.isOpen_preimage (m : ℝ≥0∞))
  have hcover : ⋃ m : ℕ, S m = Set.univ := Set.eq_univ_of_forall fun u ↦ by
    obtain ⟨m, hm⟩ := exists_nat_ge ((u : E →L[𝕜] F).qpSummingQuasiENorm q p).toReal
    exact mem_iUnion.2 ⟨m, by
      rw [mem_ofPred_eq, ← ENNReal.ofReal_toReal (hall u.1 u.2).ne, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hm⟩
  obtain ⟨m, u₀, hu₀⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 isOpen_interior u₀ hu₀
  have hball_sub : Metric.closedBall u₀ (r / 2) ⊆ S m :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans (hr_ball.trans interior_subset)
  have hu₀_mem : u₀ ∈ S m := hball_sub (Metric.mem_closedBall_self (by positivity))
  set Cq : ℝ := max 1 (2 ^ (1 / q - 1))
  have hCq_pos : 0 < Cq := zero_lt_one.trans_le (le_max_left _ _)
  have hball_bound (v : A) (hv : ‖v‖ ≤ r / 2) :
      (v : E →L[𝕜] F).qpSummingQuasiENorm q p ≤ ENNReal.ofReal (Cq * (2 * m)) := by
    have huv : u₀ + v ∈ S m := hball_sub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)
    have hneg : (-u₀.1).qpSummingQuasiENorm q p = u₀.1.qpSummingQuasiENorm q p := by
      simpa using qpSummingQuasiENorm_smul hq p (-1 : 𝕜) u₀.1
    have hsum_eq : v.1 = (u₀ + v).1 + (-u₀.1) := by change v.1 = (u₀.1 + v.1) + (-u₀.1); abel
    refine (hsum_eq ▸ qpSummingQuasiENorm_add_le_const hq p _ _).trans ?_
    rw [hneg, ENNReal.ofReal_mul hCq_pos.le, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add huv hu₀_mem) bot_le
  refine ⟨Cq * (2 * m) / (r / 4), by positivity, fun u hu ↦ ?_⟩
  rcases (norm_nonneg u).eq_or_lt with hu0 | hu_pos
  · have huz : u = 0 := ext fun v ↦
      norm_eq_zero.1 (le_antisymm ((u.le_opNorm v).trans (by simp [← hu0])) (norm_nonneg _))
    simp [huz, qpSummingQuasiENorm_zero hq]
  · obtain ⟨c, hc_lo, hc_hi⟩ := DenselyNormedField.lt_norm_lt (α := 𝕜)
      ((r / 4) / ‖u‖) ((r / 2) / ‖u‖) (div_nonneg (by positivity) hu_pos.le)
      (div_lt_div_of_pos_right (by linarith) hu_pos)
    have hc_pos : 0 < ‖c‖ := (div_pos (by positivity) hu_pos).trans hc_lo
    have hcu : (c • u).qpSummingQuasiENorm q p ≤ ENNReal.ofReal (Cq * (2 * m)) :=
      hball_bound ⟨c • u, A.smul_mem c hu⟩ (by
        change ‖c • u‖ ≤ r / 2; rw [norm_smul]
        exact (mul_le_mul_of_nonneg_right hc_hi.le hu_pos.le).trans_eq
          (div_mul_cancel₀ _ hu_pos.ne'))
    rw [qpSummingQuasiENorm_smul hq, mul_comm] at hcu
    have hc_ne : ‖c‖ₑ ≠ 0 := by rw [← ofReal_norm]; exact (ENNReal.ofReal_pos.2 hc_pos).ne'
    refine ((ENNReal.le_div_iff_mul_le (Or.inl hc_ne) (Or.inl eNorm_ne_top)).2 hcu).trans ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_div_of_pos hc_pos]; refine ENNReal.ofReal_le_ofReal ?_
    have hinv : 1 / ‖c‖ ≤ ‖u‖ / (r / 4) := by
      rw [one_div, inv_le_iff_one_le_mul₀ hc_pos]
      have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hu_pos).1 hc_lo.le)
        (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ r / 4))
      rw [inv_mul_cancel₀ (by positivity : (r / 4 : ℝ) ≠ 0)] at h2
      linarith [show (r / 4)⁻¹ * (‖c‖ * ‖u‖) = ‖c‖ * (‖u‖ / (r / 4)) by ring]
    exact (mul_one_div (Cq * (2 * m)) ‖c‖).symm.trans_le
      ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring))

end ContinuousLinearMap

/-! ### Part 3: Dvoretzky--Rogers summing-identity inequality (DJT Theorem 10.5) -/

namespace TauCeti

section DvoretzkyRogers

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma sum_sq_dual_eval_euclidean_le_one {m : ℕ}
    (φ : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin m))) (hφ : ‖φ‖ ≤ 1) :
    ∑ i : Fin m, ‖φ (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 ≤ 1 := by
  let e : Fin m → EuclideanSpace 𝕜 (Fin m) := fun i ↦ EuclideanSpace.single i (1 : 𝕜)
  set S : ℝ := ∑ i : Fin m, ‖φ (e i)‖ ^ 2; have hS_nn : 0 ≤ S := sum_nonneg fun _ _ ↦ sq_nonneg _
  let v : EuclideanSpace 𝕜 (Fin m) := ∑ i : Fin m, starRingEnd 𝕜 (φ (e i)) • e i
  have hv_coord (j : Fin m) : v j = starRingEnd 𝕜 (φ (e j)) := by
    change (∑ i : Fin m, starRingEnd 𝕜 (φ (e i)) • e i).ofLp j = starRingEnd 𝕜 (φ (e j))
    rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [e, EuclideanSpace.single]
  have hv_sq : ‖v‖ ^ 2 = S := by
    rw [PiLp.norm_sq_eq_of_L2]; exact sum_congr rfl fun i _ ↦ by rw [hv_coord i, RCLike.norm_conj]
  have hφv : φ v = (S : 𝕜) := by
    simp only [v, map_sum, map_smul, smul_eq_mul, RCLike.conj_mul, S, RCLike.ofReal_pow]
  have hle : S ≤ ‖v‖ :=
    (show S = ‖φ v‖ by rw [hφv, RCLike.norm_ofReal, abs_of_nonneg hS_nn]).trans_le
      ((φ.le_opNorm v).trans
        ((mul_le_mul_of_nonneg_right hφ (norm_nonneg v)).trans_eq (one_mul _)))
  nlinarith [(pow_le_pow_left₀ hS_nn hle 2).trans_eq hv_sq]

private lemma weakLpQuasiNorm_euclideanBasis_le_of_lt_two {m : ℕ} {r : ℝ}
    (hr : 0 < r) (hr2 : r < 2) :
    weakLpQuasiNorm 𝕜 r (fun i : Fin m ↦ EuclideanSpace.single i (1 : 𝕜)) ≤
      (m : ℝ) ^ (1 / r - 1 / 2) := by
  rw [weakLpQuasiNorm_le_iff_unitBall hr]; intro φ hφ
  have hsq := sum_sq_dual_eval_euclidean_le_one φ hφ
  set p := 2 / r; have hp_gt : 1 < p := (one_lt_div hr).2 hr2; set q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.2
    ⟨hp_gt, by dsimp [q]; field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
  have hhold := Real.inner_le_Lp_mul_Lq univ
    (fun i : Fin m ↦ ‖φ (EuclideanSpace.single i (1 : 𝕜))‖ ^ r) (fun _ : Fin m ↦ (1 : ℝ)) hpq
  have hsum_le : ∑ i : Fin m, ‖φ (EuclideanSpace.single i (1 : 𝕜))‖ ^ r ≤
      (∑ i : Fin m, ‖φ (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2) ^ (1 / p) * (m : ℝ) ^ (1 / q) := by
    convert hhold using 1
    · exact sum_congr rfl fun _ _ ↦ by simp
    · congr 1
      · congr 1; exact sum_congr rfl fun _ _ ↦ by
          rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _),
            show r * p = 2 by dsimp [p]; field_simp [hr.ne'], Real.rpow_two]
      · simp [Real.one_rpow]
  have hsum_le' := hsum_le.trans ((mul_le_mul_of_nonneg_right
    (Real.rpow_le_one (sum_nonneg fun _ _ ↦ sq_nonneg _) hsq (one_div_nonneg.2 (by linarith)))
    (by positivity)).trans_eq (one_mul _))
  refine (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum_le'
    (one_div_nonneg.2 hr.le)).trans_eq ?_
  rw [← Real.rpow_mul (Nat.cast_nonneg m)]; congr 1
  dsimp [q, p]; field_simp [hr.ne', show (2 : ℝ) - r ≠ 0 by linarith]

private lemma weakLpQuasiNorm_euclideanBasis_le_one_of_two_le {m : ℕ} {r : ℝ} (hr2 : 2 ≤ r) :
    weakLpQuasiNorm 𝕜 r (fun i : Fin m ↦ EuclideanSpace.single i (1 : 𝕜)) ≤ 1 := by
  have hr : 0 < r := two_pos.trans_le hr2
  rw [weakLpQuasiNorm_le_iff_unitBall hr]; intro φ hφ
  have hsq := sum_sq_dual_eval_euclidean_le_one φ hφ
  refine Real.rpow_le_one (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    ((sum_le_sum fun i _ ↦ ?_).trans hsq) (one_div_nonneg.2 hr.le)
  have hsq_i : ‖φ (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 ≤ 1 :=
    (single_le_sum (f := fun j : Fin m ↦ ‖φ (EuclideanSpace.single j (1 : 𝕜))‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans hsq
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _)
    (by nlinarith [norm_nonneg (φ (EuclideanSpace.single i (1 : 𝕜)))]) two_pos.le hr2

/-- **Dvoretzky--Rogers summing-identity inequality.** On any infinite-dimensional normed space `X`
over `ℝ` or `ℂ`, if `id_X` is `(s, r)`-summing (`0 < r, 0 < s`), then `1 / 2 ≤ 1 / r - 1 / s`. -/
theorem dvoretzky_rogers_summing_id (hX : ¬FiniteDimensional 𝕜 X) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hsum : IsQPSummingGeneral s r (ContinuousLinearMap.id 𝕜 X)) :
    (1 / 2 : ℝ) ≤ 1 / r - 1 / s := by
  obtain ⟨C, hC0, hC⟩ := isQPSummingGeneral_iff.1 hsum
  have hstep (n : ℕ) : ((n : ℝ) + 1) ^ (1 / s) ≤
      3 * C * weakLpQuasiNorm 𝕜 r (fun i : Fin (n + 1) ↦ EuclideanSpace.single i (1 : 𝕜)) := by
    obtain ⟨T, hT⟩ := exists_almost_euclidean_embedding_rclike (𝕜 := 𝕜) hX (n + 1)
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hT_norm : ‖T‖ ≤ 3 / 2 := T.opNorm_le_bound (by norm_num) fun a ↦ by linarith [(hT a).2]
    let e : Fin (n + 1) → EuclideanSpace 𝕜 (Fin (n + 1)) := fun i ↦ EuclideanSpace.single i (1 : 𝕜)
    have hlhs : ((n : ℝ) + 1) ^ (1 / s) * (1 / 2) ≤
        (∑ i : Fin (n + 1), ‖T (e i)‖ ^ s) ^ (1 / s) := by
      have hge (i : Fin (n + 1)) : (1 / 2 : ℝ) ≤ ‖T (e i)‖ := by
        have h1 := (hT (e i)).1; have he1 : ‖e i‖ = 1 := by simp [e]
        rw [he1] at h1; linarith
      have hc := rpow_sum_const (n := n + 1) hs (by norm_num : (0 : ℝ) ≤ 1 / 2); push_cast at hc
      exact hc ▸ Real.rpow_le_rpow (by positivity)
        (sum_le_sum fun i _ ↦ Real.rpow_le_rpow (by norm_num) (hge i) hs.le)
        (one_div_nonneg.2 hs.le)
    have hid := hC (n + 1) (T ∘ e)
    simp only [ContinuousLinearMap.id_apply, Function.comp_apply] at hid
    have hw := (weakLpQuasiNorm_comp_le hr T e).trans
      (mul_le_mul_of_nonneg_right hT_norm (weakLpQuasiNorm_nonneg 𝕜 r e))
    linarith [hlhs.trans (hid.trans (mul_le_mul_of_nonneg_left hw hC0))]
  rcases lt_or_ge r 2 with hr2 | hr2
  · have hle : 1 / s ≤ 1 / r - 1 / 2 := le_of_forall_rpow_le_mul_rpow (C := 3 * C) fun n ↦ by
      have hw := weakLpQuasiNorm_euclideanBasis_le_of_lt_two (𝕜 := 𝕜) (m := n + 1) hr hr2
      push_cast at hw; exact (hstep n).trans (mul_le_mul_of_nonneg_left hw (by positivity))
    linarith
  · have hle : 1 / s ≤ 0 := le_of_forall_rpow_le_mul_rpow (C := 3 * C) fun n ↦ by
      have hw := weakLpQuasiNorm_euclideanBasis_le_one_of_two_le (𝕜 := 𝕜) (m := n + 1) hr2
      exact (hstep n).trans (by
        simpa using mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 3 * C))
    linarith [one_div_pos.2 hs]

/-- On an infinite-dimensional normed space over `ℝ` or `ℂ`, `(s, 1)`-summability of `id_X`
(`0 < s`) forces `2 ≤ s`. -/
theorem two_le_of_isQPSummingGeneral_id_one (hX : ¬FiniteDimensional 𝕜 X) {s : ℝ} (hs : 0 < s)
    (hsum : IsQPSummingGeneral s 1 (ContinuousLinearMap.id 𝕜 X)) : 2 ≤ s := by
  have h := dvoretzky_rogers_summing_id hX one_pos hs hsum
  simpa [one_div_one_div] using
    one_div_le_one_div_of_le (one_div_pos.2 hs) (by linarith : 1 / s ≤ 1 / 2)

/-- **Dvoretzky--Rogers theorem (`0 < r < ∞`).** On an infinite-dimensional normed space over `ℝ`
or `ℂ`, `id_X` is never `(r, r)`-summing. -/
theorem not_isQPSummingGeneral_id_self (hX : ¬FiniteDimensional 𝕜 X) {r : ℝ} (hr : 0 < r) :
    ¬IsQPSummingGeneral r r (ContinuousLinearMap.id 𝕜 X) := fun hsum ↦ by
  linarith [dvoretzky_rogers_summing_id hX hr hr hsum]

end DvoretzkyRogers

/-! ### Part 4: Grothendieck's theorem on `ℓ_1(ℕ, 𝕜)` -/

section LpOneEquiv

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]

private lemma tsum_enorm_eq_ofReal_tsum (f : lp (fun _ : ℕ ↦ 𝕜) 1) :
    (∑' n : ℕ, ‖f n‖ₑ) = ENNReal.ofReal (∑' n : ℕ, ‖f n‖) := by
  have hsum : Summable fun n : ℕ ↦ ‖f n‖ := by
    simpa using (lp.memℓp f).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]; simp_rw [ofReal_norm]

private lemma memLp_count_one_of_lp (f : lp (fun _ : ℕ ↦ 𝕜) 1) :
    MemLp (f : ℕ → 𝕜) 1 (Measure.count : Measure ℕ) := by
  rw [memLp_iff, eLpNorm_one_eq_lintegral_eNorm StronglyMeasurable.of_discrete.aestronglyMeasurable,
    lintegral_count, tsum_enorm_eq_ofReal_tsum 𝕜 f]
  exact ENNReal.ofReal_lt_top

private lemma memℓp_one_of_Lp_count (g : Lp 𝕜 1 (Measure.count : Measure ℕ)) :
    Memℓp (g : ℕ → 𝕜) 1 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  have hlt : (∑' n : ℕ, ‖g n‖ₑ) < ∞ := by
    rw [← lintegral_count, ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]
    exact (Lp.memLp g).eLpNorm_lt_top
  simpa using ENNReal.summable_toReal hlt.ne

private lemma toLp_count_apply (f : lp (fun _ : ℕ ↦ 𝕜) 1) (n : ℕ) :
    ((memLp_count_one_of_lp 𝕜 f).toLp (f : ℕ → 𝕜) : ℕ → 𝕜) n = f n :=
  Measure.ae_count_iff.1 (MemLp.coeFn_toLp (memLp_count_one_of_lp 𝕜 f)) n

/-- Canonical linear isometric equivalence between `ℓ_1(ℕ, 𝕜)` and `Lp 𝕜 1 Measure.count`. -/
def lpOneEquivLpCount : lp (fun _ : ℕ ↦ 𝕜) 1 ≃ₗᵢ[𝕜] Lp 𝕜 1 (Measure.count : Measure ℕ) where
  toFun f := (memLp_count_one_of_lp 𝕜 f).toLp (f : ℕ → 𝕜)
  invFun g := ⟨(g : ℕ → 𝕜), memℓp_one_of_Lp_count 𝕜 g⟩
  map_add' f₁ f₂ := Lp.ext (Measure.ae_count_iff.2 fun n ↦ by
    rw [toLp_count_apply, Measure.ae_count_iff.1 (Lp.coeFn_add _ _) n, Pi.add_apply,
      toLp_count_apply, toLp_count_apply]; rfl)
  map_smul' c f := Lp.ext (Measure.ae_count_iff.2 fun n ↦ by
    simp only [RingHom.id_apply, toLp_count_apply, Measure.ae_count_iff.1 (Lp.coeFn_smul _ _) n,
      Pi.smul_apply]; rfl)
  left_inv f := lp.ext (funext (toLp_count_apply 𝕜 f))
  right_inv g := Lp.ext (Measure.ae_count_iff.2 fun n ↦
    toLp_count_apply 𝕜 ⟨(g : ℕ → 𝕜), memℓp_one_of_Lp_count 𝕜 g⟩ n)
  norm_map' f := by
    change ‖(memLp_count_one_of_lp 𝕜 f).toLp (f : ℕ → 𝕜)‖ = ‖f‖
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_count_one_of_lp 𝕜 f)),
      eLpNorm_one_eq_lintegral_eNorm StronglyMeasurable.of_discrete.aestronglyMeasurable,
      lintegral_count, tsum_enorm_eq_ofReal_tsum 𝕜 f,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]; simp

/-- Coordinate evaluation of `lpOneEquivLpCount`. -/
@[simp] theorem lpOneEquivLpCount_apply_coe (f : lp (fun _ : ℕ ↦ 𝕜) 1) (n : ℕ) :
    (lpOneEquivLpCount 𝕜 f : ℕ → 𝕜) n = f n := toLp_count_apply 𝕜 f n

/-- Coordinate evaluation of `(lpOneEquivLpCount 𝕜).symm`. -/
@[simp] theorem lpOneEquivLpCount_symm_apply_coe (g : Lp 𝕜 1 (Measure.count : Measure ℕ))
    (n : ℕ) : ((lpOneEquivLpCount 𝕜).symm g : ℕ → 𝕜) n = (g : ℕ → 𝕜) n := by
  rw [← lpOneEquivLpCount_apply_coe 𝕜 ((lpOneEquivLpCount 𝕜).symm g) n,
    LinearIsometryEquiv.apply_symm_apply]

end LpOneEquiv

end TauCeti

namespace ContinuousLinearMap

/-- **Grothendieck's theorem on `ℓ_1(ℕ, 𝕜)`.** Every bounded `T : ℓ_1(ℕ, 𝕜) → H` into an inner
product space over `ℝ` or `ℂ` satisfies `π_1(T) ≤ 16 ‖T‖`. -/
theorem summingENorm_one_lp_one_le {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] H) :
    T.summingENorm 1 ≤ ENNReal.ofReal (16 * ‖T‖) := by
  let e := TauCeti.lpOneEquivLpCount 𝕜
  let eL := e.toLinearIsometry.toContinuousLinearMap
  let eSymmL := e.symm.toLinearIsometry.toContinuousLinearMap
  let T' : Lp 𝕜 1 (Measure.count : Measure ℕ) →L[𝕜] H := T ∘L eSymmL
  have hTeq : T = T' ∘L eL := by ext f; simp [T', eL, eSymmL]
  have hT'_norm : ‖T'‖ ≤ ‖T‖ := (opNorm_comp_le T eSymmL).trans
    ((mul_le_mul_of_nonneg_left e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      (norm_nonneg T)).trans_eq (mul_one _))
  have he_norm : ‖eL‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal e.toLinearIsometry.norm_toContinuousLinearMap_le).trans_eq
      ENNReal.ofReal_one
  refine (hTeq ▸ summingENorm_comp_right_le T' eL).trans
    ((mul_le_mul' (summingENorm_one_le_ofReal_sixteen_mul_norm T') he_norm).trans ?_)
  rw [mul_one]; exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hT'_norm (by norm_num))

end ContinuousLinearMap

namespace TauCeti

/-- Every bounded `T : ℓ_1(ℕ, 𝕜) → H` into an inner product space over `ℝ` or `ℂ` is absolutely
`r`-summing for every `1 ≤ r ≤ ∞`. -/
theorem mem_absolutelySummingOperators_of_lp_one {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {r : ℝ≥0∞} [Fact (1 ≤ r)] (T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] H) :
    T ∈ absolutelySummingOperators 𝕜 r (lp (fun _ : ℕ ↦ 𝕜) 1) H :=
  absolutelySummingOperators_le_of_exponent_le (Fact.out : 1 ≤ r)
    (mem_absolutelySummingOperators.2 (T.summingENorm_one_lp_one_le.trans_lt ENNReal.ofReal_lt_top))

/-- Every bounded `T : ℓ_1(ℕ, 𝕜) → H` into an inner product space over `ℝ` or `ℂ` satisfies
`IsQPSummingGeneral r r T` for every real `r ≥ 1`. -/
theorem isQPSummingGeneral_self_of_lp_one {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {r : ℝ} (hr : 1 ≤ r) (T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] H) :
    IsQPSummingGeneral r r T := by
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr⟩
  exact (isQPSummingGeneral_self_iff_mem_absolutelySummingOperators hr).2
    (mem_absolutelySummingOperators_of_lp_one T)

/-! ### Part 5: Non-vacuity `[Nontrivial]` witnesses -/

section Witnesses

private lemma not_finiteDimensional_lp_real {p : ℝ≥0∞} :
    ¬FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) p) := fun _ ↦ by
  let evalLM (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) p →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine Module.Finite.not_linearIndependent_of_infinite (R := ℝ)
    (v := fun i : ℕ ↦ lp.single p i (1 : ℝ)) (linearIndependent_iff'.2 fun s g hg i hi ↦ ?_)
  have hi_eval := congrArg (evalLM i) hg; rw [map_sum, map_zero] at hi_eval
  have hterm : ∀ j ∈ s, evalLM i (g j • lp.single p j (1 : ℝ)) = if i = j then g j else 0 :=
    fun j _ ↦ by
      change g j * (Pi.single j (1 : ℝ) : ℕ → ℝ) i = if i = j then g j else 0
      rcases eq_or_ne i j with rfl | hij
      · simp
      · rw [Pi.single_eq_of_ne hij, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
  rwa [sum_congr rfl hterm, sum_ite_eq s i g, ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hi_eval

/-- Positive non-vacuity witness for `IsQPSummingGeneral`: `id ℝ` is `(1, 1)`-summing. -/
theorem isQPSummingGeneral_id_real_one : IsQPSummingGeneral 1 1 (ContinuousLinearMap.id ℝ ℝ) :=
  isQPSummingGeneral_iff.2 ⟨1, zero_le_one, fun _ x ↦ by
    rw [one_mul]; exact (weakLpQuasiNorm_le_iff_unitBall one_pos x).1 le_rfl
      (ContinuousLinearMap.id ℝ ℝ) ContinuousLinearMap.norm_id_le⟩

/-- Negative witness for `IsQPSummingGeneral`: `id ℝ` is not `(1/2, 1)`-summing. -/
theorem not_isQPSummingGeneral_id_real_half_one :
    ¬IsQPSummingGeneral (1 / 2) 1 (ContinuousLinearMap.id ℝ ℝ) := fun hsum ↦ by
  have hne : ContinuousLinearMap.id ℝ ℝ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) h0; norm_num at h1
  linarith [hsum.le_of_ne_zero (by norm_num) one_pos hne]

/-- Negative diagonal witness for `IsQPSummingGeneral`: `id` on `ℓ_2(ℕ, ℝ)` is not `(1, 1)`-summing.
-/
theorem not_isQPSummingGeneral_id_lp_two_one :
    ¬IsQPSummingGeneral 1 1 (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  not_isQPSummingGeneral_id_self not_finiteDimensional_lp_real one_pos

/-- Positive witness for `approximableOperators`: `id ℝ` is approximable. -/
theorem id_mem_approximableOperators_real :
    ContinuousLinearMap.id ℝ ℝ ∈ ContinuousLinearMap.approximableOperators ℝ ℝ ℝ :=
  ContinuousLinearMap.hasFiniteRange_mem_approximableOperators
    LinearMap.HasFiniteRange.of_finite_dom

/-- Negative witness for `approximableOperators`: `id` on `ℓ_2(ℕ, ℝ)` is not approximable. -/
theorem id_not_mem_approximableOperators_lp_two :
    ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∉
      ContinuousLinearMap.approximableOperators ℝ
        (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) := fun hmem ↦
  not_finiteDimensional_lp_real ((isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).1
    (ContinuousLinearMap.approximableOperators_le_compactOperator hmem))

/-- Positive witness for `IsClosedOperatorIdeal`: `approximableOperators ℝ ℝ ℝ` is a closed
operator ideal. -/
theorem isClosedOperatorIdeal_approximableOperators_real :
    ContinuousLinearMap.IsClosedOperatorIdeal
      (ContinuousLinearMap.approximableOperators ℝ ℝ ℝ) :=
  ContinuousLinearMap.isClosedOperatorIdeal_approximableOperators

/-- Negative witness for `IsClosedOperatorIdeal`: `⊥` on `ℝ →L[ℝ] ℝ` is not a closed operator
ideal. -/
theorem not_isClosedOperatorIdeal_bot_real :
    ¬ContinuousLinearMap.IsClosedOperatorIdeal (⊥ : Submodule ℝ (ℝ →L[ℝ] ℝ)) := fun h ↦ by
  have h1 := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1)
    ((Submodule.mem_bot ℝ).1 (h.2 (ContinuousLinearMap.id ℝ ℝ) 1))
  simp at h1

end Witnesses

end TauCeti

end
