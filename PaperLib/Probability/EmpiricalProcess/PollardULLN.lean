module

public import PaperLib.Probability.EmpiricalProcess.L2PolyCovering

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Dudley Polynomial Entropy Profile and Pollard's Uniform Law of Large Numbers

Reusable empirical-process machinery extending
`PaperLib.Probability.EmpiricalProcess.L2PolyCovering`:

1. **Dudley polynomial entropy profile and weighted Rademacher bound**: `dudleyPolyBound`,
   `absDudleyEntropyIntegral_le_dudleyPolyBound`, `dudleyPolyBound_le`, and
   `absEmpiricalRademacherComplexity_finset_mul_le`.
2. **Pollard's Theorem II.24 (ULLN)**: almost-sure uniform laws of large numbers and product-space
   Glivenko–Cantelli properties for countable `HasL2PolyCovering` classes, $L^1(P)$-weighted
   `HasL2PolyCovering` classes (`ae_tendsto_empiricalSupDiscrepancy_mul_zero_of_hasL2PolyCovering`),
   and countable classes with polynomial subgraph growth and an $L^1(P)$ envelope
   (`ae_tendsto_empiricalSupDiscrepancy_zero_of_hasPolynomialTraceGrowth`).

## Main declarations

- `ProbabilityTheory.dudleyPolyBound`,
  `ProbabilityTheory.dudleyPolyBound_def`,
  `ProbabilityTheory.dudleyPolyBound_nonneg`,
  `ProbabilityTheory.absDudleyEntropyIntegral_le_dudleyPolyBound`,
  `ProbabilityTheory.dudleyPolyBound_le`,
  `ProbabilityTheory.absEmpiricalRademacherComplexity_finset_mul_le`.
- `ProbabilityTheory.ae_tendsto_empiricalSupDiscrepancy_zero_of_hasL2PolyCovering`,
  `ProbabilityTheory.isGlivenkoCantelli_of_hasL2PolyCovering`,
  `ProbabilityTheory.ae_tendsto_empiricalSupDiscrepancy_mul_zero_of_hasL2PolyCovering`,
  `ProbabilityTheory.isGlivenkoCantelli_mul_of_hasL2PolyCovering`,
  `ProbabilityTheory.ae_tendsto_empiricalSupDiscrepancy_zero_of_hasPolynomialTraceGrowth`,
  `ProbabilityTheory.isGlivenkoCantelli_of_hasPolynomialTraceGrowth`.
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Dudley Entropy Profile and Polynomial Rademacher Bound -/

section DudleyEntropy
variable {α : Type*} [MeasurableSpace α]

/-- Explicit closed-form upper bound on Dudley's entropy integral under a polynomial $L^2$
covering bound $K (1 + W/\varepsilon)^p$:
$t \bigl(\sqrt{\log(2K)} + \sqrt{p}\,(\sqrt{\log(1 + W/t)} + 2)\bigr)$ for $t > 0$, and $0$ for
$t \le 0$. -/
@[expose] def dudleyPolyBound (K : ℝ) (p : ℕ) (W t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else t * (√(Real.log (2 * K)) + √(p : ℝ) * (√(Real.log (1 + W / t)) + 2))

/-- Definitional expansion of `dudleyPolyBound`. -/
lemma dudleyPolyBound_def (K : ℝ) (p : ℕ) (W t : ℝ) :
    dudleyPolyBound K p W t =
      if t ≤ 0 then 0
      else t * (√(Real.log (2 * K)) + √(p : ℝ) * (√(Real.log (1 + W / t)) + 2)) :=
  rfl

/-- Nonnegativity of `dudleyPolyBound`. -/
theorem dudleyPolyBound_nonneg {K : ℝ} (_hK : 1 ≤ K) (p : ℕ) {W : ℝ} (_hW : 0 ≤ W) (t : ℝ) :
    0 ≤ dudleyPolyBound K p W t := by
  dsimp [dudleyPolyBound]
  split_ifs with ht <;> [exact le_rfl; exact mul_nonneg (not_le.mp ht).le (by positivity)]

/-- Dudley's entropy integral for any finite pseudometric set `S` satisfying a polynomial covering
bound $N(\varepsilon, S) \le K (1 + W/\varepsilon)^p$ is bounded by `dudleyPolyBound K p W D`. -/
theorem absDudleyEntropyIntegral_le_dudleyPolyBound {T : Type*} [PseudoMetricSpace T]
    {S : Set T} (hfin : S.Finite) {K W D : ℝ} (hK : 1 ≤ K) {p : ℕ} (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hcov : ∀ ε : ℝ, 0 < ε →
      ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ) ≤ K * (1 + W / ε) ^ p) :
    absDudleyEntropyIntegral D S ≤ dudleyPolyBound K p W D := by
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · rw [absDudleyEntropyIntegral_of_nonpos le_rfl]; exact dudleyPolyBound_nonneg hK p hW 0
  let c₀ : ℝ := √(Real.log (2 * K)) + √(p : ℝ) * √(Real.log (1 + W / D))
  have hint_rpow : IntegrableOn (fun ε : ℝ ↦ ε ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 D) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hD_pos.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))
  have hint_const : IntegrableOn (fun _ : ℝ ↦ c₀) (Set.Ioc 0 D) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hint_term2 := hint_rpow.const_mul (√(p : ℝ) * √D)
  rw [absDudleyEntropyIntegral_def]
  refine (setIntegral_mono_on (integrableOn_absDudleyEntropyIntegrand_of_finite hfin D)
    (g := fun ε ↦ c₀ + (√(p : ℝ) * √D) * ε ^ (-(1 / 2 : ℝ)))
    (hint_const.add hint_term2) measurableSet_Ioc fun ε ⟨hε0, hεD⟩ ↦ ?_).trans_eq ?_
  · by_cases hcov0 : (Metric.coveringNumber (Real.toNNReal ε) S).toNat = 0
    · rw [hcov0, Nat.cast_zero, mul_zero, Real.log_zero, Real.sqrt_zero]
      exact add_nonneg (by positivity)
        (mul_nonneg (by positivity) (Real.rpow_nonneg hε0.le _))
    have hcov_pos : 0 < ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcov0)
    have hprod : 1 + W / ε ≤ (1 + W / D) * (D / ε) := by
      have h1 : 1 ≤ D / ε := (one_le_div hε0).mpr hεD
      have h2 : (W / D) * (D / ε) = W / ε := by field_simp [hD_pos.ne', hε0.ne']
      rw [add_mul, one_mul, h2]
      gcongr
    have hlog_bound : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ)) ≤
        Real.log (2 * K) + (p : ℝ) * Real.log (1 + W / D) + (p : ℝ) * (D / ε) := by
      refine (Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left (hcov ε hε0) zero_le_two)).trans ?_
      refine (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hprod p) (by positivity))
        zero_le_two)).trans ?_
      rw [← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (div_pos hD_pos hε0).ne']
      have hlog_Dε : Real.log (D / ε) ≤ D / ε :=
        (Real.log_le_sub_one_of_pos (div_pos hD_pos hε0)).trans (sub_le_self _ zero_le_one)
      rw [mul_add, ← add_assoc]
      gcongr
    have hsqrt_sub (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (add_nonneg hx hy)]
      nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]
    have ha1 : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith only [hK])
    have ha2 : 0 ≤ (p : ℝ) * Real.log (1 + W / D) :=
      mul_nonneg (Nat.cast_nonneg p) (Real.log_nonneg (by linarith only [div_nonneg hW hD_pos.le]))
    have hterm3 : √((p : ℝ) * (D / ε)) = (√(p : ℝ) * √D) * ε ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_div hD_pos.le, div_eq_mul_inv,
        Real.sqrt_eq_rpow ε, ← Real.rpow_neg hε0.le, mul_assoc]
    exact (Real.sqrt_le_sqrt hlog_bound).trans
      ((hsqrt_sub _ _ (add_nonneg ha1 ha2) (by positivity)).trans (by
        have h12 := hsqrt_sub _ _ ha1 ha2
        rw [Real.sqrt_mul (Nat.cast_nonneg p)] at h12; rw [hterm3]; dsimp [c₀]
        linarith only [h12]))
  · have hrpow_val : ∫ ε in Set.Ioc 0 D, ε ^ (-(1 / 2 : ℝ)) = 2 * √D := by
      rw [← intervalIntegral.integral_of_le hD_pos.le,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
        show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, Real.zero_rpow (by norm_num),
        sub_zero, ← Real.sqrt_eq_rpow]; ring
    rw [MeasureTheory.integral_add (f := fun _ ↦ c₀)
        (g := fun ε ↦ (√(p : ℝ) * √D) * ε ^ (-(1 / 2 : ℝ))) hint_const hint_term2,
      setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hD_pos.le, smul_eq_mul, integral_const_mul, hrpow_val]
    dsimp [dudleyPolyBound, c₀]; rw [ite_eq_right (not_le.mpr hD_pos)]
    rw [show √(p : ℝ) * √D * (2 * √D) = 2 * √(p : ℝ) * (√D * √D) by ring,
      Real.mul_self_sqrt hD_pos.le]; ring

/-- Linear-plus-square-root envelope on `dudleyPolyBound`:
`dudleyPolyBound K p W t ≤ t * (√(log(2K)) + 2 √p) + √p √(|W| t)` for `t ≥ 0`. -/
theorem dudleyPolyBound_le {K : ℝ} (_hK : 1 ≤ K) (p : ℕ) (W : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    dudleyPolyBound K p W t ≤
      t * (√(Real.log (2 * K)) + 2 * √(p : ℝ)) + √(p : ℝ) * √(|W| * t) := by
  rcases eq_or_lt_of_le ht with rfl | ht0'
  · simp [dudleyPolyBound]
  dsimp [dudleyPolyBound]; rw [ite_eq_right (not_le.mpr ht0')]
  have hlog_le : Real.log (1 + W / t) ≤ |W| / t := by
    rcases eq_or_ne (1 + W / t) 0 with h0 | h0
    · rw [h0, Real.log_zero]; positivity
    · rw [← Real.log_abs]
      refine (Real.log_le_log (abs_pos.mpr h0) ((abs_add_le 1 (W / t)).trans_eq (by
        rw [abs_one, abs_div, abs_of_pos ht0']))).trans
        ((Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring))
  have hsqrt_le : t * √(Real.log (1 + W / t)) ≤ √(|W| * t) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le) ht0'.le).trans_eq (by
      conv_lhs => lhs; rw [← Real.sqrt_sq ht0'.le]
      rw [← Real.sqrt_mul (sq_nonneg t)]; congr 1; field_simp [ht0'.ne'])
  nlinarith [Real.sqrt_nonneg (p : ℝ)]

private lemma coveringNumber_toEmpiricalL2_mul_ne_top_of_hasL2PolyCovering
    {κ : Type*} [Fintype κ] [Nonempty κ] {ℱ : Set (α → ℝ)} {B K : ℝ} {p : ℕ}
    (h : HasL2PolyCovering ℱ B K p) (w : α → ℝ) (x : κ → α) {ε : ℝ} (hε : 0 < ε) :
    Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ((w * ·) '' ℱ)) ≠ ⊤ := by
  obtain ⟨_, _, hmeas, _, hnet⟩ := hasL2PolyCovering_iff.mp h
  by_contra htop
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp at htop
  let W : ℝ := √(empiricalExpectation x (fun a ↦ w a ^ 2))
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (empiricalExpectation x (fun a ↦ w a ^ 2))) with
      hW0 | hW_pos
  · obtain ⟨f₀, hf₀⟩ := hℱ
    have hcov : Metric.IsCover (Real.toNNReal ε) (toEmpiricalL2 x '' ((w * ·) '' ℱ))
        {toEmpiricalL2 x (w * f₀)} := by
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨toEmpiricalL2 x (w * f₀), Set.mem_singleton _, ?_⟩
      change edist (toEmpiricalL2 x (w * f)) (toEmpiricalL2 x (w * f₀)) ≤ Real.toNNReal ε
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.le]
      refine ENNReal.ofReal_le_ofReal ?_
      change empiricalL2Dist x (w * f) (w * f₀) ≤ ε
      rw [empiricalL2Dist_mul_eq_mul_l2Norm_weightedEmpiricalMeasure w x (hmeas f hf)
        (hmeas f₀ hf₀), ← hW0, zero_mul]
      exact hε.le
    exact absurd htop (ne_top_of_le_ne_top (by simp) (hcov.coveringNumber_le_encard fun _ hu ↦
      (Set.mem_singleton_iff.mp hu) ▸ ⟨w * f₀, ⟨f₀, hf₀, rfl⟩, rfl⟩))
  · obtain ⟨𝒢, _, hsub, _, hcov⟩ :=
      hnet (weightedEmpiricalMeasure w x) (div_pos hε hW_pos) hℱ
    let G : Set (EmpiricalL2 x) := toEmpiricalL2 x '' ((w * ·) '' (𝒢 : Set (α → ℝ)))
    have hG_cov : Metric.IsCover (Real.toNNReal ε) (toEmpiricalL2 x '' ((w * ·) '' ℱ)) G := by
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      obtain ⟨g, hg, hfg⟩ := hcov f hf
      refine ⟨toEmpiricalL2 x (w * g), ⟨w * g, ⟨g, hg, rfl⟩, rfl⟩, ?_⟩
      change edist (toEmpiricalL2 x (w * f)) (toEmpiricalL2 x (w * g)) ≤ Real.toNNReal ε
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.le]
      refine ENNReal.ofReal_le_ofReal ?_
      change empiricalL2Dist x (w * f) (w * g) ≤ ε
      rw [empiricalL2Dist_mul_eq_mul_l2Norm_weightedEmpiricalMeasure w x
        (hmeas f hf) (hmeas g (hsub g hg))]
      exact (mul_le_mul_of_nonneg_left hfg hW_pos.le).trans_eq (mul_div_cancel₀ ε hW_pos.ne')
    have hfin : G.Finite := (𝒢.finite_toSet.image _).image _
    exact absurd htop (ne_top_of_le_ne_top hfin.encard_lt_top.ne
      (hG_cov.coveringNumber_le_encard (Set.image_mono (Set.image_mono hsub))))

/-- Empirical Rademacher complexity of any finite weighted subset `(w * ·) '' S` of a
`HasL2PolyCovering` class, bounded via Dudley chaining. -/
theorem absEmpiricalRademacherComplexity_finset_mul_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {ℱ : Set (α → ℝ)} {B K : ℝ} {p : ℕ} (h : HasL2PolyCovering ℱ B K p)
    (w : α → ℝ) (x : κ → α) {S : Finset (α → ℝ)} (hS_sub : (S : Set (α → ℝ)) ⊆ ℱ)
    (h0 : (0 : α → ℝ) ∈ S) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ f ∈ S, empiricalL2Dist x (w * f) 0 ≤ D) :
    absEmpiricalRademacherComplexity ((w * ·) '' (S : Set (α → ℝ))) x ≤
      12 / √(Fintype.card κ : ℝ) *
        dudleyPolyBound K p (2 * √(empiricalExpectation x (fun a ↦ w a ^ 2))) (2 * D) := by
  classical
  let Sw : Finset (α → ℝ) := S.image (w * ·)
  have hSw_coe : (Sw : Set (α → ℝ)) = (w * ·) '' (S : Set (α → ℝ)) := Finset.coe_image
  have hdiam2 : ∀ u ∈ Sw, ∀ v ∈ Sw, empiricalL2Dist x u v ≤ 2 * D := fun u hu v hv ↦ by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
    exact (empiricalL2Dist_triangle x _ 0 _).trans (by
      rw [empiricalL2Dist_comm x 0]; linarith [hdiam f hf, hdiam g hg])
  rw [← hSw_coe]
  refine (absEmpiricalRademacherComplexity_finset_le_absDudleyEntropyIntegral x
    (Finset.mem_image.mpr ⟨0, h0, mul_zero w⟩) (by positivity) hdiam2).trans
    (mul_le_mul_of_nonneg_left (absDudleyEntropyIntegral_le_dudleyPolyBound
      (Sw.finite_toSet.image _) (hasL2PolyCovering_iff.mp h).2.1 (by positivity) (by positivity)
      fun ε hε ↦ ?_) (by positivity))
  have hnn_eq : Real.toNNReal ε / 2 = Real.toNNReal (ε / 2) := by
    ext; simp [Real.coe_toNNReal ε hε.le, Real.coe_toNNReal (ε / 2) (half_pos hε).le]
  have hnat_le := ENat.toNat_le_toNat (hnn_eq ▸ Metric.coveringNumber_subset_le
    (Set.image_mono (hSw_coe.trans_subset (Set.image_mono hS_sub))))
    (coveringNumber_toEmpiricalL2_mul_ne_top_of_hasL2PolyCovering h w x (half_pos hε))
  refine (Nat.cast_le.mpr hnat_le).trans
    ((coveringNumber_toEmpiricalL2_mul_le_of_hasL2PolyCovering h w x (half_pos hε)).trans_eq ?_)
  congr 2; rw [div_div_eq_mul_div, mul_comm _ 2]

end DudleyEntropy

/-! ### 2. Pollard's Theorem II.24: Uniform Law of Large Numbers -/

section PollardULLN
variable {α : Type*} [MeasurableSpace α]

private lemma map_iid_prefix_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure α}
    {μ : Measure Ω} {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hmap : ∀ i, μ.map (X i) = P) (m : ℕ) :
    μ.map (fun ω (k : Fin m) ↦ X k ω) = Measure.pi (fun _ : Fin m ↦ P) := by
  rw [iIndepFun.map_fun_eq_pi_map (fun k : Fin m ↦ (hX k).aemeasurable)
    (hindep.precomp Fin.val_injective)]; simp [hmap]

private lemma isProbabilityMeasure_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure α}
    [IsProbabilityMeasure P] {μ : Measure Ω} {X : Ω → α} (hX : Measurable X)
    (hmap : μ.map X = P) : IsProbabilityMeasure μ :=
  ⟨by rw [← Set.preimage_univ (f := X), ← Measure.map_apply hX MeasurableSet.univ,
    hmap, measure_univ]⟩

private lemma exists_finset_exhaustion {𝒢 : Set (α → ℝ)} (hcount : 𝒢.Countable)
    {g₀ : α → ℝ} (hg₀ : g₀ ∈ 𝒢) :
    ∃ u : ℕ → α → ℝ, u 0 = g₀ ∧ Set.range u = 𝒢 ∧
      ∀ {κ : Type*} [Fintype κ] (P : Measure α) (x : κ → α),
        BddAbove ((fun g ↦ |empiricalExpectation x g - ∫ a, g a ∂P|) '' 𝒢) →
        (let S : ℕ → Finset (α → ℝ) :=
          let _ := Classical.decEq (α → ℝ); fun k ↦ (Finset.range (k + 1)).image u
        (⨆ k : ℕ, empiricalSupDiscrepancy P (S k : Set (α → ℝ)) x) =
          empiricalSupDiscrepancy P 𝒢 x ∧
        Tendsto (fun k : ℕ ↦ empiricalSupDiscrepancy P (S k : Set (α → ℝ)) x)
          atTop (𝓝 (empiricalSupDiscrepancy P 𝒢 x))) := by
  classical
  obtain ⟨e, he⟩ := (Set.countable_iff_exists_surjective ⟨g₀, hg₀⟩).mp hcount
  let u : ℕ → α → ℝ := fun k ↦ Nat.casesOn k g₀ (fun j ↦ (e j).1)
  have hrange : Set.range u = 𝒢 := by
    ext g; constructor
    · rintro ⟨(_ | k), rfl⟩ <;> [exact hg₀; exact (e k).2]
    · intro hg; obtain ⟨k, hk⟩ := he ⟨g, hg⟩; exact ⟨k + 1, congrArg Subtype.val hk⟩
  refine ⟨u, rfl, hrange, fun {κ} _ P x hbdd ↦ ?_⟩
  let S : ℕ → Finset (α → ℝ) := fun k ↦ (Finset.range (k + 1)).image u
  have hS_sub (k : ℕ) : (S k : Set (α → ℝ)) ⊆ 𝒢 := fun g hg ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg; rw [← hrange]; exact ⟨j, rfl⟩
  have hub : BddAbove (Set.range fun k : ℕ ↦ empiricalSupDiscrepancy P (S k : Set (α → ℝ)) x) :=
    ⟨empiricalSupDiscrepancy P 𝒢 x, by
      rintro _ ⟨k, rfl⟩; exact empiricalSupDiscrepancy_mono (hS_sub k) hbdd⟩
  have hsup_eq : (⨆ k : ℕ, empiricalSupDiscrepancy P (S k : Set (α → ℝ)) x) =
      empiricalSupDiscrepancy P 𝒢 x := by
    refine le_antisymm (ciSup_le fun k ↦ empiricalSupDiscrepancy_mono (hS_sub k) hbdd) ?_
    rw [empiricalSupDiscrepancy_def]; refine csSup_le (Set.Nonempty.image _ ⟨g₀, hg₀⟩) ?_
    rintro _ ⟨g, hg, rfl⟩; rw [← hrange] at hg; obtain ⟨k, rfl⟩ := hg
    exact (le_csSup (hbdd.mono (Set.image_mono (hS_sub k)))
      ⟨u k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩, rfl⟩).trans
      (by rw [← empiricalSupDiscrepancy_def]; exact le_ciSup hub k)
  exact ⟨hsup_eq, hsup_eq ▸ tendsto_atTop_ciSup (fun i j hij ↦ empiricalSupDiscrepancy_mono
    (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono (by omega))))
    (hbdd.mono (Set.image_mono (hS_sub j)))) hub⟩

private lemma integral_empiricalSupDiscrepancy_finset_le_of_hasL2PolyCovering
    {κ : Type*} [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} {B K : ℝ} {p : ℕ} (h : HasL2PolyCovering ℱ B K p)
    {S : Finset (α → ℝ)} (hS_sub : (S : Set (α → ℝ)) ⊆ ℱ) (h0 : (0 : α → ℝ) ∈ S) :
    ∫ x : κ → α, empiricalSupDiscrepancy P (S : Set (α → ℝ)) x ∂Measure.pi (fun _ : κ ↦ P) ≤
      24 / √(Fintype.card κ : ℝ) * dudleyPolyBound K p 2 (2 * B) := by
  obtain ⟨hB, hK, hmeas, hbdd, _⟩ := hasL2PolyCovering_iff.mp h
  have hmS : ∀ f ∈ S, Measurable f := fun f hf ↦ hmeas f (hS_sub hf)
  have hiS : ∀ f ∈ S, Integrable f P := fun f hf ↦ Integrable.of_bound
    (hmS f hf).aestronglyMeasurable B
    (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (hbdd f (hS_sub hf) a))
  have hrad_le (x : κ → α) : absEmpiricalRademacherComplexity (S : Set (α → ℝ)) x ≤
      12 / √(Fintype.card κ : ℝ) * dudleyPolyBound K p 2 (2 * B) := by
    have hdiam : ∀ f ∈ S, empiricalL2Dist x ((1 : α → ℝ) * f) 0 ≤ B := fun f hf ↦ by
      rw [one_mul, empiricalL2Dist_def]; refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hB)
      rw [empiricalExpectation_def]
      have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ : κ ↦ B ^ 2) fun i _ ↦
        ?_) (inv_nonneg.mpr hc.le)).trans_eq ?_
      · rw [Pi.zero_apply, sub_zero, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbdd f (hS_sub hf) (x i)) 2
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc.ne']
    simpa [show empiricalExpectation x (fun a ↦ (1 : α → ℝ) a ^ 2) = 1 by simp] using
      absEmpiricalRademacherComplexity_finset_mul_le h (1 : α → ℝ) x hS_sub h0 hB hdiam
  have hpop : absPopulationRademacherComplexity κ P (S : Set (α → ℝ)) ≤
      12 / √(Fintype.card κ : ℝ) * dudleyPolyBound K p 2 (2 * B) := by
    rw [absPopulationRademacherComplexity_def]
    exact (integral_mono (integrable_absEmpiricalRademacherComplexity_finset P hmS hiS)
      (integrable_const _) hrad_le).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  exact (integral_empiricalSupDiscrepancy_finset_le (κ := κ) P ⟨0, h0⟩ hmS hiS).trans
    ((mul_le_mul_of_nonneg_left hpop zero_le_two).trans_eq (by ring))

private lemma tsum_ofReal_exp_neg_mul_ne_top {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) * c))) ≠ ⊤ := by
  have hsum : Summable (fun n : ℕ ↦ Real.exp (-c) * (Real.exp (-c)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).mul_left _
  have heq : (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) * c))) =
      fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-c) * (Real.exp (-c)) ^ n) := by
    ext n; congr 1; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  exact ENNReal.ofReal_ne_top

/-- **Pollard's Uniform Law of Large Numbers** (unweighted `HasL2PolyCovering` form): for any
countable class $\mathcal{F}$ satisfying `HasL2PolyCovering ℱ B K p` and any i.i.d. sequence
$X : \mathbb{N} \to \Omega \to \alpha$ with common law $P$, the empirical supremum discrepancy
converges almost surely to $0$. -/
theorem ae_tendsto_empiricalSupDiscrepancy_zero_of_hasL2PolyCovering
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure α} [IsProbabilityMeasure P]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) (hmap : ∀ i, μ.map (X i) = P)
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) {B K : ℝ} {p : ℕ}
    (hℱ : HasL2PolyCovering ℱ B K p) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ empiricalSupDiscrepancy P ℱ (fun k : Fin (n + 1) ↦ X k ω))
      atTop (𝓝 0) := by
  classical
  have := isProbabilityMeasure_of_map_eq (hX 0) (hmap 0)
  let B₁ : ℝ := max 1 B; let ℱ₁ : Set (α → ℝ) := insert (0 : α → ℝ) ℱ
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  have hcount₁ : ℱ₁.Countable := hcount.insert 0
  have hℱ₁ : HasL2PolyCovering ℱ₁ B₁ (K + 1) p := (hℱ.mono_bound (le_max_right 1 B)).insert_zero
  obtain ⟨_, hK₁, hm₁, hbdd₁, _⟩ := hasL2PolyCovering_iff.mp hℱ₁
  have hint₁ : ∀ f ∈ ℱ₁, Integrable f P := fun f hf ↦ Integrable.of_bound
    (hm₁ f hf).aestronglyMeasurable B₁
    (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (hbdd₁ f hf a))
  have hosc₁ : ∀ f ∈ ℱ₁, ∀ a b : α, |f a - f b| ≤ 2 * B₁ := fun f hf a b ↦ by
    linarith [abs_sub (f a) (f b), hbdd₁ f hf a, hbdd₁ f hf b]
  obtain ⟨u, hu0, hrange, hexh⟩ := exists_finset_exhaustion hcount₁ (Set.mem_insert 0 ℱ)
  let U : ℕ → ℝ := fun n ↦ 24 * dudleyPolyBound (K + 1) p 2 (2 * B₁) / √((n + 1 : ℕ) : ℝ)
  have hE_le (n : ℕ) :
      ∫ x : Fin (n + 1) → α, empiricalSupDiscrepancy P ℱ₁ x ∂Measure.pi (fun _ ↦ P) ≤ U n := by
    let πP : Measure (Fin (n + 1) → α) := Measure.pi fun _ : Fin (n + 1) ↦ P
    let S : ℕ → Finset (α → ℝ) := fun k ↦ (Finset.range (k + 1)).image u
    have hS_sub (k : ℕ) : (S k : Set (α → ℝ)) ⊆ ℱ₁ := fun g hg ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg; rw [← hrange]; exact ⟨j, rfl⟩
    exact le_of_tendsto (tendsto_integral_of_dominated_convergence (μ := πP) (fun _ ↦ 2 * B₁)
      (fun k ↦ (measurable_empiricalSupDiscrepancy P (S k).finite_toSet.countable
        (fun f hf ↦ hm₁ f (hS_sub k hf))).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ ae_of_all πP fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (empiricalSupDiscrepancy_nonneg P _ x)]
        exact (empiricalSupDiscrepancy_mono (hS_sub k)
          (bddAbove_empiricalSupDiscrepancy_of_osc P hint₁ hosc₁ x)).trans
          (empiricalSupDiscrepancy_le_of_osc P hint₁ (by positivity) hosc₁ x))
      (ae_of_all πP fun x ↦
        (hexh P x (bddAbove_empiricalSupDiscrepancy_of_osc P hint₁ hosc₁ x)).2))
      (Eventually.of_forall fun k ↦ by
        simpa [U, πP, Fintype.card_fin, div_mul_eq_mul_div] using
          integral_empiricalSupDiscrepancy_finset_le_of_hasL2PolyCovering (κ := Fin (n + 1)) P
            hℱ₁ (hS_sub k) (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), hu0⟩))
  have hU_tendsto : Tendsto U atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  let Z₁ : ℕ → Ω → ℝ := fun n ω ↦ empiricalSupDiscrepancy P ℱ₁ (fun k : Fin (n + 1) ↦ X k ω)
  have hbc : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, Z₁ n ω < (((m : ℝ) + 1))⁻¹ := fun m ↦ by
    let ε : ℝ := (((m : ℝ) + 1))⁻¹; have hε : 0 < ε := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hU_tendsto (ε / 2) (half_pos hε)
    let c : ℝ := (ε / 2) ^ 2 / (2 * B₁ ^ 2); have hc_pos : 0 < c := by dsimp [c]; positivity
    have htail (k : ℕ) : μ {ω | ε ≤ Z₁ (k + N) ω} ≤
        ENNReal.ofReal (Real.exp (-((k : ℝ) + 1) * c)) := by
      let n : ℕ := k + N
      have hUn_lt : U n < ε / 2 := by
        have hd := hN n (Nat.le_add_left N k)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num)
          (dudleyPolyBound_nonneg hK₁ p (by norm_num) _)) (Real.sqrt_nonneg _))] at hd
      let E_n := ∫ y : Fin (n + 1) → α, empiricalSupDiscrepancy P ℱ₁ y ∂Measure.pi (fun _ ↦ P)
      let Ev : Set (Fin (n + 1) → α) := {x | ε / 2 ≤ empiricalSupDiscrepancy P ℱ₁ x - E_n}
      have hsub : {ω | ε ≤ Z₁ n ω} ⊆ (fun ω (j : Fin (n + 1)) ↦ X j ω) ⁻¹' Ev :=
        fun ω (hω : ε ≤ Z₁ n ω) ↦ by change ε / 2 ≤ Z₁ n ω - E_n; linarith [hE_le n]
      refine (measure_mono hsub).trans ?_
      rw [← Measure.map_apply (measurable_pi_iff.mpr fun j : Fin (n + 1) ↦ hX j)
        (measurableSet_le measurable_const
          ((measurable_empiricalSupDiscrepancy P hcount₁ hm₁).sub_const E_n)),
        map_iid_prefix_eq_pi hX hindep hmap (n + 1),
        ← ENNReal.ofReal_toReal (measure_ne_top _ Ev)]
      refine ENNReal.ofReal_le_ofReal ((measureReal_empiricalSupDiscrepancy_sub_ge_le_of_bdd
        (κ := Fin (n + 1)) P hcount₁ hm₁ hB₁_pos hbdd₁ (half_pos hε).le).trans
        (Real.exp_le_exp.mpr ?_))
      rw [Fintype.card_fin]
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_right k N
      dsimp [c]; push_cast
      linarith [show -((n : ℝ) + 1) * ((ε / 2) ^ 2 / (2 * B₁ ^ 2)) ≤
        -((k : ℝ) + 1) * ((ε / 2) ^ 2 / (2 * B₁ ^ 2)) by nlinarith [hc_pos],
        show -((n : ℝ) + 1) * (ε / 2) ^ 2 / (2 * B₁ ^ 2) =
        -((n : ℝ) + 1) * ((ε / 2) ^ 2 / (2 * B₁ ^ 2)) by ring]
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top
      (tsum_ofReal_exp_neg_mul_ne_top hc_pos) (tsum_le_tsum htail))] with ω hω
    rw [Filter.eventually_atTop] at hω ⊢; obtain ⟨K₀, hK₀⟩ := hω
    exact ⟨K₀ + N, fun n hn ↦ not_le.mp (Nat.sub_add_cancel (by omega : N ≤ n) ▸
      hK₀ (n - N) (by omega))⟩
  filter_upwards [ae_all_iff.mpr hbc] with ω hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
    rw [tendsto_order]
    refine ⟨fun c hc ↦ Eventually.of_forall fun _ ↦
      hc.trans_le (empiricalSupDiscrepancy_nonneg P _ _), fun η hη ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_gt η⁻¹
    filter_upwards [hω m] with _ hn using hn.trans
      ((inv_lt_comm₀ hη (by positivity)).mp (hm.trans (by linarith))))
    (fun _ ↦ empiricalSupDiscrepancy_nonneg P _ _) fun n ↦
      empiricalSupDiscrepancy_mono (Set.subset_insert 0 ℱ)
        (bddAbove_empiricalSupDiscrepancy_of_osc P hint₁ hosc₁ _)

/-- Product-space Glivenko–Cantelli corollary for countable `HasL2PolyCovering` classes. -/
theorem isGlivenkoCantelli_of_hasL2PolyCovering (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) {B K : ℝ} {p : ℕ}
    (hℱ : HasL2PolyCovering ℱ B K p) : IsGlivenkoCantelli P ℱ :=
  ae_tendsto_empiricalSupDiscrepancy_zero_of_hasL2PolyCovering (fun n ↦ measurable_pi_apply n)
    (TauCeti.Probability.iIndepFun_eval_infinitePi _)
    (fun n ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) n).map_eq) hcount hℱ

private lemma ae_tendsto_empiricalSupDiscrepancy_zero_of_approx
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure α} [IsProbabilityMeasure P]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) (hmap : ∀ i, μ.map (X i) = P)
    {𝒢 : Set (α → ℝ)} (hint : ∀ g ∈ 𝒢, Integrable g P)
    (𝒢_approx : ℕ → Set (α → ℝ)) (M_approx : ℕ → ℝ) (e : ℕ → α → ℝ)
    (he_int : ∀ m, Integrable (e m) P)
    (happrox_bdd : ∀ m, ∀ h ∈ 𝒢_approx m, ∀ a, |h a| ≤ M_approx m)
    (happrox_int : ∀ m, ∀ h ∈ 𝒢_approx m, Integrable h P)
    (happrox_err : ∀ m, ∀ g ∈ 𝒢, ∃ h ∈ 𝒢_approx m, ∀ a, |g a - h a| ≤ e m a)
    (happrox_ulln : ∀ m, ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ empiricalSupDiscrepancy P (𝒢_approx m) (fun k : Fin (n + 1) ↦ X k ω))
      atTop (𝓝 0))
    (he_tendsto : Tendsto (fun m : ℕ ↦ ∫ a, e m a ∂P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ empiricalSupDiscrepancy P 𝒢 (fun k : Fin (n + 1) ↦ X k ω))
      atTop (𝓝 0) := by
  rcases 𝒢.eq_empty_or_nonempty with rfl | h𝒢_ne
  · exact Eventually.of_forall fun _ ↦ by simp [empiricalSupDiscrepancy_empty]
  have hslln : ∀ m : ℕ, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      empiricalExpectation (fun k : Fin (n + 1) ↦ X k ω) (e m) - ∫ a, e m a ∂P) atTop (𝓝 0) :=
    fun m ↦ ae_tendsto_empiricalExpectation_sub_integral_zero hX hmap
      (fun _ _ hij ↦ hindep.indepFun hij) (he_int m)
  filter_upwards [ae_all_iff.mpr happrox_ulln, ae_all_iff.mpr hslln] with ω hω_ulln hω_slln
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Eventually.of_forall fun _ ↦
    hc.trans_le (empiricalSupDiscrepancy_nonneg P _ _), fun η hη ↦ ?_⟩
  obtain ⟨m, hm_lt⟩ := Metric.tendsto_atTop.mp he_tendsto (η / 4) (by positivity)
  have hint_em_lt : ∫ a, e m a ∂P < η / 4 := by
    obtain ⟨g₀, hg₀⟩ := h𝒢_ne; obtain ⟨_, _, hh₀⟩ := happrox_err m g₀ hg₀
    have hd := hm_lt m le_rfl
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun a ↦ (abs_nonneg _).trans (hh₀ a))] at hd
  filter_upwards [(tendsto_order.mp (hω_ulln m)).2 (η / 4) (by positivity),
    (tendsto_order.mp (hω_slln m)).2 (η / 4) (by positivity)] with n hn1 hn2
  let x : Fin (n + 1) → α := fun k ↦ X k ω
  have hosc_m : ∀ h ∈ 𝒢_approx m, ∀ a b : α, |h a - h b| ≤ 2 * max 0 (M_approx m) :=
    fun h hh a b ↦ by linarith [abs_sub (h a) (h b),
      (happrox_bdd m h hh a).trans (le_max_right 0 _),
      (happrox_bdd m h hh b).trans (le_max_right 0 _)]
  have hbdd_m := bddAbove_empiricalSupDiscrepancy_of_osc P (happrox_int m) hosc_m x
  have hsup_le : empiricalSupDiscrepancy P 𝒢 x ≤
      empiricalSupDiscrepancy P (𝒢_approx m) x + empiricalExpectation x (e m) +
        ∫ a, e m a ∂P := by
    rw [empiricalSupDiscrepancy_def]; refine csSup_le (h𝒢_ne.image _) ?_
    rintro _ ⟨g, hg, rfl⟩; dsimp only; obtain ⟨h, hh, hgh⟩ := happrox_err m g hg
    have hexp_eq : empiricalExpectation x g - ∫ a, g a ∂P =
        (empiricalExpectation x h - ∫ a, h a ∂P) +
        empiricalExpectation x (fun a ↦ g a - h a) - ∫ a, (g a - h a) ∂P := by
      rw [show empiricalExpectation x g = empiricalExpectation x h +
          empiricalExpectation x (fun a ↦ g a - h a) from by
            rw [← empiricalExpectation_add]; congr 1; ext a; ring,
        show ∫ a, g a ∂P = ∫ a, h a ∂P + ∫ a, (g a - h a) ∂P from by
          rw [integral_sub (hint g hg) (happrox_int m h hh)]; ring]; ring
    have h1 : |empiricalExpectation x h - ∫ a, h a ∂P| ≤
        empiricalSupDiscrepancy P (𝒢_approx m) x := by
      rw [empiricalSupDiscrepancy_def]; exact le_csSup hbdd_m ⟨h, hh, rfl⟩
    have h2 : |empiricalExpectation x (fun a ↦ g a - h a)| ≤ empiricalExpectation x (e m) := by
      rw [empiricalExpectation_def, empiricalExpectation_def, abs_mul,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hgh (x i)))
        (by positivity)
    have h3 : |∫ a, (g a - h a) ∂P| ≤ ∫ a, e m a ∂P := abs_integral_le_integral_abs.trans
      (integral_mono ((hint g hg).sub (happrox_int m h hh)).abs (he_int m) hgh)
    rw [hexp_eq]; linarith [abs_sub ((empiricalExpectation x h - ∫ a, h a ∂P) +
      empiricalExpectation x (fun a ↦ g a - h a)) (∫ a, (g a - h a) ∂P),
      abs_add_le (empiricalExpectation x h - ∫ a, h a ∂P)
        (empiricalExpectation x (fun a ↦ g a - h a))]
  linarith

/-- **Pollard's Uniform Law of Large Numbers** ($L^1(P)$-weighted `HasL2PolyCovering` form): if
$\mathcal{F}$ is countable and satisfies `HasL2PolyCovering ℱ B K p`, and
$w : \alpha \to \mathbb{R}$ is measurable and $P$-integrable, then
$\{w \cdot f : f \in \mathcal{F}\}$ satisfies the strong uniform law of large numbers along any
i.i.d. sequence $X$ with law $P$. -/
theorem ae_tendsto_empiricalSupDiscrepancy_mul_zero_of_hasL2PolyCovering
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure α} [IsProbabilityMeasure P]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) (hmap : ∀ i, μ.map (X i) = P)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_int : Integrable w P)
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) {B K : ℝ} {p : ℕ}
    (hℱ : HasL2PolyCovering ℱ B K p) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ empiricalSupDiscrepancy P ((w * ·) '' ℱ) (fun k : Fin (n + 1) ↦ X k ω))
      atTop (𝓝 0) := by
  obtain ⟨hB, _, hm, hbdd, _⟩ := hasL2PolyCovering_iff.mp hℱ
  let w_le : ℕ → α → ℝ := fun m a ↦ if |w a| ≤ (m : ℝ) then w a else 0
  have hw_le_meas (m : ℕ) : Measurable (w_le m) :=
    Measurable.ite (measurableSet_le hw_meas.norm measurable_const) hw_meas measurable_const
  have hw_le_bdd (m : ℕ) (a : α) : |w_le m a| ≤ (m : ℝ) := by
    dsimp [w_le]; split_ifs with h <;> [exact h; simp]
  let e : ℕ → α → ℝ := fun m a ↦ B * |w a - w_le m a|
  have he_int (m : ℕ) : Integrable (e m) P :=
    (hw_int.norm.mono' (hw_meas.sub (hw_le_meas m)).norm.aestronglyMeasurable
      (ae_of_all P fun a ↦ by dsimp [w_le]; split_ifs <;> simp)).const_mul B
  refine ae_tendsto_empiricalSupDiscrepancy_zero_of_approx hX hindep hmap
    (fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ (hw_int.norm.const_mul B).mono'
      (hw_meas.mul (hm f hf)).aestronglyMeasurable (ae_of_all P fun a ↦ by
        change |w a * f a| ≤ B * ‖w a‖; rw [abs_mul, Real.norm_eq_abs, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hbdd f hf a) (abs_nonneg _)))
    (fun m ↦ (w_le m * ·) '' ℱ) (fun m ↦ (m : ℝ) * B) e he_int
    (fun m _ ⟨f, hf, hEq⟩ a ↦ hEq ▸ (by
      change |w_le m a * f a| ≤ (m : ℝ) * B; rw [abs_mul]
      exact mul_le_mul (hw_le_bdd m a) (hbdd f hf a) (abs_nonneg _) (Nat.cast_nonneg m)))
    (fun m _ ⟨f, hf, hEq⟩ ↦ hEq ▸ Integrable.of_bound
      ((hw_le_meas m).mul (hm f hf)).aestronglyMeasurable ((m : ℝ) * B)
      (ae_of_all P fun a ↦ by
        change ‖w_le m a * f a‖ ≤ (m : ℝ) * B; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hw_le_bdd m a) (hbdd f hf a) (abs_nonneg _) (Nat.cast_nonneg m)))
    (fun m _ ⟨f, hf, hEq⟩ ↦ hEq ▸ ⟨w_le m * f, ⟨f, hf, rfl⟩, fun a ↦ by
      change |w a * f a - w_le m a * f a| ≤ B * |w a - w_le m a|; rw [← sub_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hbdd f hf a) (abs_nonneg _)).trans_eq (mul_comm _ B)⟩)
    (fun m ↦ ae_tendsto_empiricalSupDiscrepancy_zero_of_hasL2PolyCovering hX hindep hmap
      (hcount.image (w_le m * ·)) (by
        rw [show (w_le m * ·) '' ℱ = Set.image2 (· * ·) ({w_le m} : Set (α → ℝ)) ℱ from by
          ext g; simp]
        exact (hasL2PolyCovering_singleton (hw_le_meas m)
          (Nat.cast_nonneg m) (hw_le_bdd m)).mul hℱ))
    (by
      simpa using tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
        (fun a ↦ B * |w a|) (fun m ↦ (he_int m).aestronglyMeasurable) (hw_int.norm.const_mul B)
        (fun m ↦ ae_of_all P fun a ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [e]; positivity)]
          dsimp [e, w_le]; split_ifs <;> simp [mul_nonneg hB])
        (ae_of_all P fun a ↦ by
          obtain ⟨M, hM⟩ := exists_nat_ge |w a|
          exact tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ by
            simp [e, w_le, hM.trans (Nat.cast_le.mpr hm)]))

/-- Product-space Glivenko–Cantelli corollary for $L^1(P)$-weighted `HasL2PolyCovering`
classes. -/
theorem isGlivenkoCantelli_mul_of_hasL2PolyCovering (P : Measure α) [IsProbabilityMeasure P]
    {w : α → ℝ} (hw_meas : Measurable w) (hw_int : Integrable w P)
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) {B K : ℝ} {p : ℕ}
    (hℱ : HasL2PolyCovering ℱ B K p) : IsGlivenkoCantelli P ((w * ·) '' ℱ) :=
  ae_tendsto_empiricalSupDiscrepancy_mul_zero_of_hasL2PolyCovering (fun n ↦ measurable_pi_apply n)
    (TauCeti.Probability.iIndepFun_eval_infinitePi _)
    (fun n ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) n).map_eq)
    hw_meas hw_int hcount hℱ

/-- **Pollard's Theorem II.24**: any countable measurable function class $\mathcal{F}$ whose
strict subgraphs satisfy `HasPolynomialTraceGrowth (subgraphClass ℱ) C d` ($C \ge 1$) and which
admits a $P$-integrable envelope $F \in L^1(P)$ (`∀ f ∈ ℱ, ∀ a, |f a| ≤ F a`) satisfies the
strong uniform law of large numbers along any i.i.d. sequence $X$ with law $P$. -/
theorem ae_tendsto_empiricalSupDiscrepancy_zero_of_hasPolynomialTraceGrowth
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure α} [IsProbabilityMeasure P]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) (hmap : ∀ i, μ.map (X i) = P)
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) (hm : ∀ f ∈ ℱ, Measurable f)
    {C : ℝ} {d : ℕ} (hC : 1 ≤ C) (htrace : HasPolynomialTraceGrowth (subgraphClass ℱ) C d)
    {F : α → ℝ} (hF_int : Integrable F P) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ F a) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ empiricalSupDiscrepancy P ℱ (fun k : Fin (n + 1) ↦ X k ω))
      atTop (𝓝 0) := by
  let clamp : ℕ → ℝ → ℝ := fun m t ↦ max (-(m : ℝ)) (min (m : ℝ) t)
  have hclamp_meas (m : ℕ) : Measurable (clamp m) :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable
  have hclamp_bdd (m : ℕ) (t : ℝ) : |clamp m t| ≤ (m : ℝ) := abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) (min_le_left _ _)⟩
  let e : ℕ → α → ℝ := fun m a ↦ max 0 (F a - (m : ℝ))
  have he_int (m : ℕ) : Integrable (e m) P := hF_int.norm.mono'
    ((continuous_const.max (continuous_id.sub continuous_const)).comp_aestronglyMeasurable
      hF_int.aestronglyMeasurable)
    (ae_of_all P fun a ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le (abs_nonneg _) (by linarith [le_abs_self (F a), Nat.cast_nonneg (α := ℝ) m]))
  refine ae_tendsto_empiricalSupDiscrepancy_zero_of_approx hX hindep hmap
    (fun f hf ↦ hF_int.mono' (hm f hf).aestronglyMeasurable
      (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (hbdd f hf a)))
    (fun m ↦ (fun f ↦ clamp m ∘ f) '' ℱ) (fun m ↦ (m : ℝ)) e he_int
    (fun m _ ⟨_, _, hEq⟩ a ↦ hEq ▸ hclamp_bdd m _)
    (fun m _ ⟨f, hf, hEq⟩ ↦ hEq ▸ Integrable.of_bound
      ((hclamp_meas m).comp (hm f hf)).aestronglyMeasurable (m : ℝ)
      (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (hclamp_bdd m (f a))))
    (fun m f hf ↦ ⟨clamp m ∘ f, ⟨f, hf, rfl⟩, fun a ↦ ?_⟩)
    (fun m ↦ ae_tendsto_empiricalSupDiscrepancy_zero_of_hasL2PolyCovering hX hindep hmap
      (hcount.image _) ((htrace.subgraphClass_comp_monotone (fun _ _ hxy ↦
        max_le_max_left _ (min_le_min_left _ hxy))).hasL2PolyCovering
        (by rintro _ ⟨f, hf, rfl⟩; exact (hclamp_meas m).comp (hm f hf))
        (Nat.cast_nonneg m) (by rintro _ ⟨f, _, rfl⟩ a; exact hclamp_bdd m (f a)) hC))
    (by
      simpa using tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
        (fun a ↦ |F a|) (fun m ↦ (he_int m).aestronglyMeasurable) hF_int.norm
        (fun m ↦ ae_of_all P fun a ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
          exact max_le (abs_nonneg _)
            (by linarith [le_abs_self (F a), Nat.cast_nonneg (α := ℝ) m]))
        (ae_of_all P fun a ↦ by
          obtain ⟨M, hM⟩ := exists_nat_ge (F a)
          exact tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦
            max_eq_left (by linarith [hM.trans (Nat.cast_le.mpr hm)])))
  have hfa := abs_le.mp (hbdd f hf a); dsimp [clamp, e]
  by_cases h1 : f a < -(m : ℝ)
  · rw [min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) m]), max_eq_left h1.le,
      abs_of_neg (by linarith)]; exact le_max_of_le_right (by linarith)
  · by_cases h2 : (m : ℝ) < f a
    · rw [min_eq_left h2.le, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) m]),
        abs_of_pos (by linarith)]; exact le_max_of_le_right (by linarith)
    · rw [min_eq_right (not_lt.mp h2), max_eq_right (not_lt.mp h1), sub_self, abs_zero]
      exact le_max_left 0 _

/-- Product-space Glivenko–Cantelli corollary of Pollard's Theorem II.24 under an $L^1(P)$
envelope. -/
theorem isGlivenkoCantelli_of_hasPolynomialTraceGrowth (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) (hm : ∀ f ∈ ℱ, Measurable f)
    {C : ℝ} {d : ℕ} (hC : 1 ≤ C) (htrace : HasPolynomialTraceGrowth (subgraphClass ℱ) C d)
    {F : α → ℝ} (hF_int : Integrable F P) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ F a) :
    IsGlivenkoCantelli P ℱ :=
  ae_tendsto_empiricalSupDiscrepancy_zero_of_hasPolynomialTraceGrowth
    (fun n ↦ measurable_pi_apply n) (TauCeti.Probability.iIndepFun_eval_infinitePi _)
    (fun n ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) n).map_eq) hcount hm hC htrace
    hF_int hbdd

end PollardULLN

end ProbabilityTheory
