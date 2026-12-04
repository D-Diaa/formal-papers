module

public import PaperLib.Probability.RandomMatrixUniversality.GOEFredholm
public import PaperLib.Probability.RandomMatrixUniversality.GoeEigenvaluePfaffian.StepFredholmDet
public import PaperLib.Probability.RandomMatrixUniversality.GoeOddPfaffian

import PaperLib.Probability.RandomMatrixUniversality.FredholmDyadic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Interval `2 × 2` Block GOE Fredholm Determinant Identities (Even and Odd `N`)

This module establishes the finite-interval `(Ioc a b) × Fin 2` `2 × 2` block Fredholm
determinant identity for the squared GOE expectation of `∏ i, (1 - h (x_i))` on rescaled
eigenvalues `x_i = √(N / 2) μ_i`, for ANY bounded measurable `h` supported on `Ioc a b` and
BOTH parities of `N`:
1. `twBlockMeasIoc a b`: finite product measure `(volume.restrict (Ioc a b)).prod Measure.count`,
   with multiplicativity `measureFredholmDet_kernelCompSub_Ioc` via shifted `2^n`-cell dyadic
   approximations.
2. `goeHermiteISmooth_eq_intervalIntegral`: `goeHermiteISmooth m x y = ∫ t in y..x, S_{2m}(t, y)`.
3. `integral_goe_one_sub_sq_even_eq_fredholmDet`: for even `N = 2 * (m + 1)` and bounded
   measurable `h` vanishing outside `Ioc a b`,
   `(E[∏ i, (1 - h(x_i))])^2 = det(I - h ⊗_R blockKernel2 (goeHermiteS (m+1)) ...)`.
4. `goeOddS`, `goeOddD`, `goeOddISmooth`, `goeOddI`, and
   `integral_goe_one_sub_sq_odd_eq_fredholmDet`: the exact odd-`N = 2 * m + 1` analogue.
-/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix

namespace ProbabilityTheory

/-! ### Part 1: Finite-interval block measure `twBlockMeasIoc` and dyadic composition -/

/-- Product measure `(volume.restrict (Ioc a b)).prod Measure.count` on `ℝ × Fin 2`. -/
def twBlockMeasIoc (a b : ℝ) : Measure (ℝ × Fin 2) :=
  (volume.restrict (Ioc a b)).prod Measure.count

/-- Definitional expansion of `ProbabilityTheory.twBlockMeasIoc`. -/
theorem twBlockMeasIoc_def (a b : ℝ) :
    twBlockMeasIoc a b = (volume.restrict (Ioc a b)).prod Measure.count := rfl

/-- `twBlockMeasIoc a b` is `SigmaFinite`. -/
instance instSigmaFiniteBlockMeasIoc (a b : ℝ) : SigmaFinite (twBlockMeasIoc a b) := by
  rw [twBlockMeasIoc_def]; infer_instance

private lemma fin2_cases' (c : Fin 2) : c = 0 ∨ c = 1 := by omega

/-- Integration against `twBlockMeasIoc a b` splits into the sum over the two block coordinates. -/
theorem integral_twBlockMeasIoc_eq_add {a b : ℝ} {h : ℝ × Fin 2 → ℝ}
    (h0 : Integrable (fun x ↦ h (x, 0)) (volume.restrict (Ioc a b)))
    (h1 : Integrable (fun x ↦ h (x, 1)) (volume.restrict (Ioc a b))) :
    ∫ p, h p ∂twBlockMeasIoc a b =
      (∫ x in Ioc a b, h (x, 0)) + ∫ x in Ioc a b, h (x, 1) := by
  have hint : Integrable h (twBlockMeasIoc a b) := by
    rw [twBlockMeasIoc_def]
    refine ⟨?_, ?_⟩
    · have hfin : ∀ c : Fin 2, AEStronglyMeasurable (fun x ↦ h (x, c))
          (volume.restrict (Ioc a b)) := fun c ↦ by
        rcases fin2_cases' c with rfl | rfl <;> [exact h0.1; exact h1.1]
      have hmeas : ∀ c : Fin 2, AEStronglyMeasurable
          (fun p : ℝ × Fin 2 ↦ if p.2 = c then h (p.1, c) else 0)
          ((volume.restrict (Ioc a b)).prod Measure.count) := fun c ↦ by
        refine ((hfin c).comp_fst.indicator
          (measurable_snd (measurableSet_singleton c))).congr
          (Eventually.of_forall fun p ↦ by simp [Set.indicator])
      refine ((hmeas 0).add (hmeas 1)).congr (Eventually.of_forall fun ⟨x, c⟩ ↦ ?_)
      rcases fin2_cases' c with rfl | rfl <;> simp
    · rw [HasFiniteIntegral, lintegral_prod]
      · simp_rw [lintegral_fintype, Fin.sum_univ_two, Measure.count_singleton, mul_one]
        rw [lintegral_add_left' h0.aestronglyMeasurable.eNorm]
        exact ENNReal.add_lt_top.mpr ⟨h0.2, h1.2⟩
      · have hfin : ∀ c : Fin 2, AEMeasurable (fun x ↦ ‖h (x, c)‖ₑ)
            (volume.restrict (Ioc a b)) := fun c ↦ by
          rcases fin2_cases' c with rfl | rfl <;> [exact h0.1.eNorm; exact h1.1.eNorm]
        have hmeas : ∀ c : Fin 2, AEMeasurable
            (fun p : ℝ × Fin 2 ↦ if p.2 = c then ‖h (p.1, c)‖ₑ else 0)
            ((volume.restrict (Ioc a b)).prod Measure.count) := fun c ↦ by
          refine ((hfin c).comp_fst.indicator
            (measurable_snd (measurableSet_singleton c))).congr
            (Eventually.of_forall fun p ↦ by simp [Set.indicator])
        refine ((hmeas 0).add (hmeas 1)).congr (Eventually.of_forall fun ⟨x, c⟩ ↦ ?_)
        rcases fin2_cases' c with rfl | rfl <;> simp
  rw [twBlockMeasIoc_def, integral_prod _ hint]
  have hsum : ∀ x : ℝ,
      ∫ c : Fin 2, h (x, c) ∂Measure.count = h (x, 0) + h (x, 1) := fun x ↦ by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]; simp
  simp_rw [hsum]
  exact integral_add h0 h1

theorem ae_mem_Ioc_twBlockMeasIoc (a b : ℝ) :
    ∀ᵐ p : ℝ × Fin 2 ∂twBlockMeasIoc a b, p.1 ∈ Ioc a b := by
  rw [twBlockMeasIoc_def, ae_iff]
  have hsub : {p : ℝ × Fin 2 | ¬ p.1 ∈ Ioc a b} ⊆
      (Ioc a b)ᶜ ×ˢ (Set.univ : Set (Fin 2)) :=
    fun ⟨x, _⟩ hx ↦ ⟨hx, Set.mem_univ _⟩
  refine measure_mono_null hsub ?_
  rw [Measure.prod_prod]
  have hzero : (volume.restrict (Ioc a b)) (Ioc a b)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty]
  simp [hzero]

/-- Congruence of `measureFredholmDet (twBlockMeasIoc a b)` for kernels agreeing on `Ioc a b`. -/
theorem measureFredholmDet_congr_Ioc {a b : ℝ} {A B : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ}
    (h : ∀ p q : ℝ × Fin 2, p.1 ∈ Ioc a b → q.1 ∈ Ioc a b → A p q = B p q) :
    measureFredholmDet (twBlockMeasIoc a b) A = measureFredholmDet (twBlockMeasIoc a b) B := by
  rw [measureFredholmDet_def, measureFredholmDet_def]
  congr 1; funext k; congr 1
  rw [measureFredholmTerm_def, measureFredholmTerm_def]
  refine integral_congr_ae ?_
  have hpi : ∀ᵐ x : Fin k → ℝ × Fin 2 ∂Measure.pi (fun _ ↦ twBlockMeasIoc a b),
      ∀ i : Fin k, (x i).1 ∈ Ioc a b := by
    rw [ae_all_iff]; intro i; rw [ae_iff]
    have hset : {x : Fin k → ℝ × Fin 2 | ¬ (x i).1 ∈ Ioc a b} =
        Set.pi Set.univ (fun j : Fin k ↦ if j = i then {p : ℝ × Fin 2 | ¬ p.1 ∈ Ioc a b}
          else Set.univ) := by
      ext x; simp
    rw [hset, Measure.pi_pi]
    have h0 : twBlockMeasIoc a b {p : ℝ × Fin 2 | ¬ p.1 ∈ Ioc a b} = 0 :=
      ae_iff.mp (ae_mem_Ioc_twBlockMeasIoc a b)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [↓reduceIte]; exact h0
  filter_upwards [hpi] with x hx
  congr 1; ext i j; exact h (x i) (x j) (hx i) (hx j)

/-- A strictly lower-triangular `2 × 2` block kernel on `twBlockMeasIoc a b`
has determinant `1`. -/
theorem measureFredholmDet_strictLower_Ioc {a b : ℝ}
    {K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ}
    (hK : ∀ p q, p.2 = 0 ∨ q.2 = 1 → K p q = 0) :
    measureFredholmDet (twBlockMeasIoc a b) K = 1 := by
  rw [measureFredholmDet_def, tsum_eq_single 0]
  · simp
  · intro k hk
    rw [measureFredholmTerm_def]
    rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩
    have hdet : ∀ x : Fin (m + 1) → ℝ × Fin 2,
        (Matrix.of fun i j ↦ K (x i) (x j)).det = 0 := fun x ↦ by
      by_cases h0 : ∃ i : Fin (m + 1), (x i).2 = 0
      · rcases h0 with ⟨i, hi⟩
        exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ hK _ _ (Or.inl hi)
      · push Not at h0
        exact Matrix.det_eq_zero_of_column_eq_zero (0 : Fin (m + 1)) fun i ↦
          hK _ _ (Or.inr (by have := h0 0; omega))
    simp_rw [hdet]; rw [integral_zero, mul_zero]

private def dyadicCellIoc (a b : ℝ) (n : ℕ) (i : Fin (2 ^ n)) : Set ℝ :=
  Set.Ioc (a + (i : ℝ) / (2 : ℝ) ^ n * (b - a))
    (a + ((i : ℝ) + 1) / (2 : ℝ) ^ n * (b - a))

private lemma dyadicCellIoc_pairwise_disjoint {a b : ℝ} (hab : a < b) (n : ℕ) :
    Pairwise (fun i j : Fin (2 ^ n) ↦
      Disjoint (dyadicCellIoc a b n i) (dyadicCellIoc a b n j)) := by
  intro i j hij
  rw [Set.disjoint_iff]; rintro x ⟨hxi, hxj⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
    have h1 : x ≤ a + ((i : ℝ) + 1) / (2 : ℝ) ^ n * (b - a) := hxi.2
    have h2 : a + (j : ℝ) / (2 : ℝ) ^ n * (b - a) < x := hxj.1
    have h3 :
        ((i : ℝ) + 1) / (2 : ℝ) ^ n * (b - a) ≤ (j : ℝ) / (2 : ℝ) ^ n * (b - a) := by
      gcongr
    linarith
  · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
    have h1 : x ≤ a + ((j : ℝ) + 1) / (2 : ℝ) ^ n * (b - a) := hxj.2
    have h2 : a + (i : ℝ) / (2 : ℝ) ^ n * (b - a) < x := hxi.1
    have h3 :
        ((j : ℝ) + 1) / (2 : ℝ) ^ n * (b - a) ≤ (i : ℝ) / (2 : ℝ) ^ n * (b - a) := by
      gcongr
    linarith

/-- Right endpoint of the `n`-th dyadic cell of `Ioc a b` containing `x`. -/
def dyadicRightIoc (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  a + (Nat.ceil ((x - a) / (b - a) * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n * (b - a)

private lemma dyadicCellIoc_mem_iff {a b : ℝ} (hab : a < b)
    {x : ℝ} (hx : x ∈ Ioc a b) (n : ℕ) :
    ∃ i : Fin (2 ^ n), x ∈ dyadicCellIoc a b n i ∧
      a + ((i : ℝ) + 1) / (2 : ℝ) ^ n * (b - a) = dyadicRightIoc a b n x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set u : ℝ := (x - a) / (b - a) * (2 : ℝ) ^ n
  have hu_pos : 0 < u := mul_pos (div_pos (sub_pos.mpr hx.1) hba) h2pos
  have hu_le : u ≤ (2 : ℝ) ^ n := by
    have h1 : (x - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hx.2 a)
    calc u = (x - a) / (b - a) * (2 : ℝ) ^ n := rfl
      _ ≤ 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right h1 h2pos.le
      _ = (2 : ℝ) ^ n := one_mul _
  set k : ℕ := Nat.ceil u
  have hk_pos : 0 < k := Nat.ceil_pos.mpr hu_pos
  have hk_le : k ≤ 2 ^ n := by
    refine Nat.ceil_le.mpr ?_
    simpa [Nat.cast_pow] using hu_le
  refine ⟨⟨k - 1, by omega⟩, ⟨?_, ?_⟩, ?_⟩
  · have hlt : ((k - 1 : ℕ) : ℝ) < u := by
      have h1 : (k : ℝ) - 1 < u := by
        by_contra h
        push Not at h
        have hc : k ≤ k - 1 := Nat.ceil_le.mpr (by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; exact h)
        omega
      rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hmul : ((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n * (b - a) < x - a := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ h2pos]
      calc ((k - 1 : ℕ) : ℝ) * (b - a)
          < u * (b - a) := mul_lt_mul_of_pos_right hlt hba
        _ = (x - a) * (2 : ℝ) ^ n := by dsimp only [u]; field_simp [hba.ne']
    change a + ((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n * (b - a) < x
    linarith
  · have hle : u ≤ k := Nat.le_ceil u
    have hk1 : (((⟨k - 1, by omega⟩ : Fin (2 ^ n)) : ℝ) + 1) = (k : ℝ) := by
      simp only; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
    rw [hk1]
    have hmul : x - a ≤ (k : ℝ) / (2 : ℝ) ^ n * (b - a) := by
      have h1 : (x - a) / (b - a) ≤ (k : ℝ) / (2 : ℝ) ^ n := (le_div_iff₀ h2pos).mpr hle
      calc x - a = (x - a) / (b - a) * (b - a) := by field_simp [hba.ne']
        _ ≤ (k : ℝ) / (2 : ℝ) ^ n * (b - a) := mul_le_mul_of_nonneg_right h1 hba.le
    linarith
  · have hk1 : (((⟨k - 1, by omega⟩ : Fin (2 ^ n)) : ℝ) + 1) = (k : ℝ) := by
      simp only; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
    rw [hk1]; rfl

private lemma dyadicRightIoc_ge {a b : ℝ} (hab : a < b) {x : ℝ} (hx : x ∈ Ioc a b) (n : ℕ) :
    x ≤ dyadicRightIoc a b n x := by
  obtain ⟨_, hmem, heq⟩ := dyadicCellIoc_mem_iff hab hx n
  rw [← heq]; exact hmem.2

theorem tendsto_dyadicRightIoc {a b : ℝ} (hab : a < b) {x : ℝ} (hx : x ∈ Ioc a b) :
    Tendsto (fun n ↦ dyadicRightIoc a b n x) atTop (𝓝 x) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hbound : ∀ n : ℕ,
      |dyadicRightIoc a b n x - x| ≤ (b - a) / (2 : ℝ) ^ n := fun n ↦ by
    have hge := dyadicRightIoc_ge hab hx n
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hceil : (Nat.ceil ((x - a) / (b - a) * (2 : ℝ) ^ n) : ℝ) <
        (x - a) / (b - a) * (2 : ℝ) ^ n + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1.le) hba.le) h2pos.le)
    have hdiv : (Nat.ceil ((x - a) / (b - a) * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n * (b - a) <
        (x - a) + (b - a) / (2 : ℝ) ^ n := by
      calc (Nat.ceil ((x - a) / (b - a) * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n * (b - a)
          < ((x - a) / (b - a) * (2 : ℝ) ^ n + 1) / (2 : ℝ) ^ n * (b - a) := by gcongr
        _ = (x - a) + (b - a) / (2 : ℝ) ^ n := by field_simp [hba.ne', h2pos.ne']
    dsimp only [dyadicRightIoc]; linarith
  have hzero : Tendsto (fun n : ℕ ↦ (b - a) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa [Real.norm_eq_abs] using hbound n) hzero)

theorem tendsto_skewSign_dyadicRightIoc {a b : ℝ} (hab : a < b)
    {x y : ℝ} (hx : x ∈ Ioc a b) (hy : y ∈ Ioc a b) :
    Tendsto (fun n ↦ skewSign (dyadicRightIoc a b n x - dyadicRightIoc a b n y))
      atTop (𝓝 (skewSign (x - y))) := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hev : ∀ᶠ n in atTop, dyadicRightIoc a b n x < dyadicRightIoc a b n y :=
      (tendsto_dyadicRightIoc hab hx).eventually_lt (tendsto_dyadicRightIoc hab hy) hlt
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by
      dsimp only
      rw [skewSign_def, skewSign_def, ite_eq_right (not_lt.mpr (sub_lt_zero.mpr hlt).le),
        ite_eq_left (sub_lt_zero.mpr hlt), ite_eq_right (not_lt.mpr (sub_lt_zero.mpr hn).le),
        ite_eq_left (sub_lt_zero.mpr hn)])
  · simp [skewSign_zero]
  · have hev : ∀ᶠ n in atTop, dyadicRightIoc a b n y < dyadicRightIoc a b n x :=
      (tendsto_dyadicRightIoc hab hy).eventually_lt (tendsto_dyadicRightIoc hab hx) hgt
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by
      dsimp only
      rw [skewSign_def, skewSign_def, ite_eq_left (sub_pos.mpr hgt),
        ite_eq_left (sub_pos.mpr hn)])

/-- Multiplicativity of Fredholm determinants on `twBlockMeasIoc a b` for bounded kernels
approximable from the right by dyadic evaluations. -/
theorem measureFredholmDet_kernelCompSub_Ioc {a b : ℝ} (hab : a < b)
    {A B : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA_bd : ∀ p q : ℝ × Fin 2, p.1 ∈ Ioc a b → q.1 ∈ Ioc a b → |A p q| ≤ C)
    (hB_bd : ∀ p q : ℝ × Fin 2, p.1 ∈ Ioc a b → q.1 ∈ Ioc a b → |B p q| ≤ C)
    (hA_lim : ∀ c d : Fin 2, ∀ x ∈ Ioc a b, ∀ y ∈ Ioc a b,
      Tendsto (fun n ↦ A (dyadicRightIoc a b n x, c) (dyadicRightIoc a b n y, d))
        atTop (𝓝 (A (x, c) (y, d))))
    (hB_lim : ∀ c d : Fin 2, ∀ x ∈ Ioc a b, ∀ y ∈ Ioc a b,
      Tendsto (fun n ↦ B (dyadicRightIoc a b n x, c) (dyadicRightIoc a b n y, d))
        atTop (𝓝 (B (x, c) (y, d)))) :
    measureFredholmDet (twBlockMeasIoc a b) (kernelCompSub (twBlockMeasIoc a b) A B) =
      measureFredholmDet (twBlockMeasIoc a b) A *
        measureFredholmDet (twBlockMeasIoc a b) B := by
  let clamp :
      ((ℝ × Fin 2) → (ℝ × Fin 2) → ℝ) → (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ :=
    fun K p q ↦ if p.1 ∈ Ioc a b ∧ q.1 ∈ Ioc a b then K p q else 0
  let w₁ : ℝ × Fin 2 → ℝ := fun _ ↦ C
  let w₂ : ℝ × Fin 2 → ℝ := fun _ ↦ 1
  let e : ∀ n, Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ n * 2) := fun _ ↦ finProdFinEquiv
  let E : ∀ n, Fin (2 ^ n * 2) → Set (ℝ × Fin 2) := fun n k ↦
    dyadicCellIoc a b n ((e n).symm k).1 ×ˢ {((e n).symm k).2}
  have hEd : ∀ n, Pairwise (fun k l ↦ Disjoint (E n k) (E n l)) := fun n k l hkl ↦ by
    dsimp only; rw [Set.disjoint_iff]; rintro ⟨x, c⟩ ⟨⟨hx1, hc1⟩, ⟨hx2, hc2⟩⟩
    have hc : ((e n).symm k).2 = ((e n).symm l).2 := by simpa using hc1.symm.trans hc2
    have hi : ((e n).symm k).1 = ((e n).symm l).1 := by
      by_contra hne
      exact Set.disjoint_left.mp (dyadicCellIoc_pairwise_disjoint hab n hne) hx1 hx2
    exact hkl ((e n).symm.injective (Prod.ext hi hc))
  let mkM : ((ℝ × Fin 2) → (ℝ × Fin 2) → ℝ) → ∀ n,
      Matrix (Fin (2 ^ n * 2)) (Fin (2 ^ n * 2)) ℝ := fun K n k l ↦
    K (a + ((((e n).symm k).1 : ℝ) + 1) / (2 : ℝ) ^ n * (b - a), ((e n).symm k).2)
      (a + ((((e n).symm l).1 : ℝ) + 1) / (2 : ℝ) ^ n * (b - a), ((e n).symm l).2)
  have hstep_mem :
      ∀ (K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ) (n : ℕ) (p q : ℝ × Fin 2)
      {i j : Fin (2 ^ n)} (hp : p.1 ∈ dyadicCellIoc a b n i) (hq : q.1 ∈ dyadicCellIoc a b n j),
      twStepKer (E n) (mkM K n) p q =
        K (a + ((i : ℝ) + 1) / (2 : ℝ) ^ n * (b - a), p.2)
          (a + ((j : ℝ) + 1) / (2 : ℝ) ^ n * (b - a), q.2) := fun K n p q i j hp hq ↦ by
    let k₀ := e n (i, p.2); let l₀ := e n (j, q.2)
    have hpk : p ∈ E n k₀ := by simp [E, k₀, hp]
    have hql : q ∈ E n l₀ := by simp [E, l₀, hq]
    rw [twStepKer_def, Finset.sum_eq_single k₀ (fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦ by
      simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hEd n hk.symm) hpk)])
      (fun h ↦ absurd (Finset.mem_univ k₀) h),
      Finset.sum_eq_single l₀ (fun l _ hl ↦ by
        simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hEd n hl.symm) hql)])
        (fun h ↦ absurd (Finset.mem_univ l₀) h)]
    simp [Set.indicator_of_mem hpk, Set.indicator_of_mem hql, mkM, k₀, l₀]
  have hcell_sub : ∀ (n : ℕ) (i : Fin (2 ^ n)),
      a + ((i : ℝ) + 1) / (2 : ℝ) ^ n * (b - a) ∈ Ioc a b := fun n i ↦ by
    have hba : 0 < b - a := sub_pos.mpr hab
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hil : ((i : ℝ) + 1) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    constructor
    · have : 0 < ((i : ℝ) + 1) / (2 : ℝ) ^ n * (b - a) := by positivity
      linarith
    · have h1 : ((i : ℝ) + 1) / (2 : ℝ) ^ n ≤ 1 := (div_le_one h2pos).mpr hil
      have h2 : ((i : ℝ) + 1) / (2 : ℝ) ^ n * (b - a) ≤ b - a := by
        calc ((i : ℝ) + 1) / (2 : ℝ) ^ n * (b - a) ≤ 1 * (b - a) :=
            mul_le_mul_of_nonneg_right h1 hba.le
          _ = b - a := one_mul _
      linarith
  have hstep_bd : ∀ (K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ)
      (hK : ∀ p q : ℝ × Fin 2, p.1 ∈ Ioc a b → q.1 ∈ Ioc a b → |K p q| ≤ C)
      (n : ℕ) (p q : ℝ × Fin 2), |twStepKer (E n) (mkM K n) p q| ≤ w₁ p * w₂ q :=
    fun K hK n p q ↦ by
      by_cases hp : ∃ i : Fin (2 ^ n), p.1 ∈ dyadicCellIoc a b n i
      · rcases hp with ⟨i, hpi⟩
        by_cases hq : ∃ j : Fin (2 ^ n), q.1 ∈ dyadicCellIoc a b n j
        · rcases hq with ⟨j, hqj⟩
          rw [hstep_mem K n p q hpi hqj]
          simpa [w₁, w₂] using hK _ _ (hcell_sub n i) (hcell_sub n j)
        · push Not at hq
          rw [twStepKer_def, Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by
            simp [Set.indicator_of_notMem (fun h : q ∈ E n l ↦ hq _ h.1)], abs_zero]
          simpa [w₁, w₂] using hC
      · push Not at hp
        rw [twStepKer_def, Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by
          simp [Set.indicator_of_notMem (fun h : p ∈ E n k ↦ hp _ h.1)], abs_zero]
        simpa [w₁, w₂] using hC
  have hstep_lim : ∀ (K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ)
      (hK : ∀ c d : Fin 2, ∀ x ∈ Ioc a b, ∀ y ∈ Ioc a b,
        Tendsto (fun n ↦ K (dyadicRightIoc a b n x, c) (dyadicRightIoc a b n y, d))
          atTop (𝓝 (K (x, c) (y, d))))
      (p q : ℝ × Fin 2),
      Tendsto (fun n ↦ twStepKer (E n) (mkM K n) p q) atTop (𝓝 (clamp K p q)) :=
    fun K hK p q ↦ by
      by_cases hmem : p.1 ∈ Ioc a b ∧ q.1 ∈ Ioc a b
      · rw [show clamp K p q = K p q from ite_eq_left hmem]
        refine (hK p.2 q.2 p.1 hmem.1 q.1 hmem.2).congr fun n ↦ ?_
        obtain ⟨i, hpi, hti⟩ := dyadicCellIoc_mem_iff hab hmem.1 n
        obtain ⟨j, hqj, htj⟩ := dyadicCellIoc_mem_iff hab hmem.2 n
        rw [hstep_mem K n p q hpi hqj, hti, htj]
      · rw [show clamp K p q = 0 from ite_eq_right hmem]
        have hnot : p.1 ∉ Ioc a b ∨ q.1 ∉ Ioc a b := not_and_or.mp hmem
        refine tendsto_const_nhds.congr fun n ↦ ?_
        symm; rw [twStepKer_def]
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        have hsub_cell : ∀ i : Fin (2 ^ n), dyadicCellIoc a b n i ⊆ Ioc a b := fun i x hx ↦ by
          have hba : 0 < b - a := sub_pos.mpr hab
          have h0 : 0 ≤ (i : ℝ) / (2 : ℝ) ^ n * (b - a) := by positivity
          exact ⟨by linarith [hx.1], hx.2.trans (hcell_sub n i).2⟩
        rcases hnot with hp | hq
        · have hpE : p ∉ E n k := fun h ↦ hp (hsub_cell _ h.1)
          simp [Set.indicator_of_notMem hpE]
        · have hqE : q ∉ E n l := fun h ↦ hq (hsub_cell _ h.1)
          simp [Set.indicator_of_notMem hqE]
  have hint : Integrable (fun p : ℝ × Fin 2 ↦ w₁ p * w₂ p) (twBlockMeasIoc a b) := by
    rw [twBlockMeasIoc_def]
    have h1 : Integrable (fun _ : ℝ ↦ C) (volume.restrict (Ioc a b)) :=
      integrableOn_const (hs := by simp)
    exact (h1.mul_prod (integrable_const (1 : ℝ))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [w₁, w₂])
  have hmain := measureFredholmDet_kernelCompSub_of_step_approx
    (μ := twBlockMeasIoc a b) (A := clamp A) (B := clamp B) (w₁ := w₁) (w₂ := w₂)
    (fun _ ↦ hC) (fun _ ↦ zero_le_one) hint (E := E)
    (fun n k ↦ measurableSet_Ioc.prod (measurableSet_singleton _)) hEd
    (fun n k ↦ by
      rw [twBlockMeasIoc_def, Measure.prod_prod]
      have hfin : (volume.restrict (Ioc a b)) (dyadicCellIoc a b n ((e n).symm k).1) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) (by simp [dyadicCellIoc]))
      exact ENNReal.mul_ne_top hfin (by simp))
    (M₁ := mkM A) (M₂ := mkM B) (hstep_bd A hA_bd) (hstep_bd B hB_bd)
    (hstep_lim A hA_lim) (hstep_lim B hB_lim)
  have hcomp_eq : measureFredholmDet (twBlockMeasIoc a b)
      (kernelCompSub (twBlockMeasIoc a b) (clamp A) (clamp B)) =
      measureFredholmDet (twBlockMeasIoc a b) (kernelCompSub (twBlockMeasIoc a b) A B) := by
    refine measureFredholmDet_congr_Ioc fun p q hp hq ↦ ?_
    rw [kernelCompSub_def, kernelCompSub_def, kernelMul_def, kernelMul_def,
      show clamp A p q = A p q from ite_eq_left ⟨hp, hq⟩,
      show clamp B p q = B p q from ite_eq_left ⟨hp, hq⟩]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ioc_twBlockMeasIoc a b] with r hr
    dsimp only [clamp]
    rw [ite_eq_left ⟨hp, hr⟩, ite_eq_left ⟨hr, hq⟩]
  rw [← hcomp_eq, hmain,
    measureFredholmDet_congr_Ioc (A := clamp A) (B := A)
      (fun p q hp hq ↦ ite_eq_left ⟨hp, hq⟩),
    measureFredholmDet_congr_Ioc (A := clamp B) (B := B)
      (fun p q hp hq ↦ ite_eq_left ⟨hp, hq⟩)]

/-! ### Part 2: Smooth antiderivative representation for `goeHermiteISmooth` -/

/-- Exact FTC representation `goeHermiteISmooth m x y = ∫ t in y..x, S_{2m}(t, y)`. -/
theorem goeHermiteISmooth_eq_intervalIntegral (m : ℕ) (x y : ℝ) :
    goeHermiteISmooth m x y = ∫ t in y..x, goeHermiteS m t y := by
  have hcont : Continuous (fun t ↦ goeHermiteS m t y) := by
    have hfun : (fun t ↦ goeHermiteS m t y) = fun t ↦ ∑ j ∈ Finset.range m,
        (TauCeti.hermiteFunction (2 * j) t * TauCeti.hermiteFunction (2 * j) y -
          deriv (TauCeti.hermiteFunction (2 * j)) t * hermiteEps (2 * j) y) :=
      funext fun t ↦ goeHermiteS_def m t y
    rw [hfun]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    refine ((TauCeti.continuous_hermiteFunction (2 * j)).mul continuous_const).sub ?_
    have hder : deriv (TauCeti.hermiteFunction (2 * j)) = fun t : ℝ ↦
        Real.sqrt (((2 * j : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (2 * j - 1) t -
          Real.sqrt ((((2 * j : ℕ) : ℝ) + 1) / 2) * TauCeti.hermiteFunction (2 * j + 1) t :=
      funext fun t ↦ TauCeti.deriv_hermiteFunction (2 * j) t
    rw [hder]
    exact ((continuous_const.mul (TauCeti.continuous_hermiteFunction (2 * j - 1))).sub
      (continuous_const.mul (TauCeti.continuous_hermiteFunction (2 * j + 1)))).mul continuous_const
  have hint : IntervalIntegrable (fun t ↦ goeHermiteS m t y) volume y x :=
    hcont.intervalIntegrable y x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_goeHermiteISmooth_left m t y) hint
  have hdiag : goeHermiteISmooth m y y = 0 := by
    have hsw := goeHermiteISmooth_swap m y y; linarith
  rw [hftc, hdiag, sub_zero]

/-! ### Part 3: Even-`N` finite-interval `2 × 2` block GOE Fredholm identity -/

theorem measurable_skewSign_bulk : Measurable skewSign := by
  have h : skewSign = fun x : ℝ ↦
      if 0 < x then (1 / 2 : ℝ) else if x < 0 then -(1 / 2 : ℝ) else 0 :=
    funext skewSign_def
  rw [h]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma integrable_mul_hermiteFunction_bdd {w : ℝ → ℝ} (hw_meas : Measurable w)
    {C : ℝ} (hw_bd : ∀ x, |w x| ≤ C) (k : ℕ) :
    Integrable (fun x ↦ w x * TauCeti.hermiteFunction k x) volume := by
  have hint := TauCeti.integrable_hermiteFunction k
  refine (hint.norm.const_mul C).mono'
    (hw_meas.aestronglyMeasurable.mul hint.aestronglyMeasurable) ?_
  filter_upwards with x; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hw_bd x) (abs_nonneg _)

theorem bounded_hermiteFunction_bulk (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |TauCeti.hermiteFunction n x| ≤ B := by
  obtain ⟨R₁, hR₁⟩ :=
    Metric.tendsto_atTop.mp (tendsto_hermiteFunction_atTop_edge n) 1 zero_lt_one
  have hbot : Tendsto (fun x : ℝ ↦ TauCeti.hermiteFunction n (-x)) atTop (𝓝 0) :=
    (tendsto_hermiteFunction_atBot_edge n).comp tendsto_neg_atTop_atBot
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp hbot 1 zero_lt_one
  set R := max (max R₁ R₂) 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (TauCeti.continuous_hermiteFunction n).continuousOn
  refine ⟨max M 1, le_trans zero_le_one (le_max_right M 1), fun x ↦ ?_⟩
  by_cases hx1 : R₁ ≤ x
  · have h := hR₁ x hx1; rw [Real.dist_eq, sub_zero] at h; exact le_trans h.le (le_max_right M 1)
  · by_cases hx2 : R₂ ≤ -x
    · have h := hR₂ (-x) hx2; rw [neg_neg, Real.dist_eq, sub_zero] at h
      exact le_trans h.le (le_max_right M 1)
    · push Not at hx1 hx2
      have hmem : x ∈ Icc (-R) R :=
        ⟨by have : R₂ ≤ R := le_trans (le_max_right R₁ R₂) (le_max_left _ 1); linarith,
         by have : R₁ ≤ R := le_trans (le_max_left R₁ R₂) (le_max_left _ 1); linarith⟩
      exact le_trans (by simpa [Real.norm_eq_abs] using hM x hmem) (le_max_left M 1)

theorem bounded_hermiteEps_bulk (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |hermiteEps n x| ≤ B := by
  let B : ℝ := (1 / 2 : ℝ) * ∫ y : ℝ, |TauCeti.hermiteFunction n y|
  refine ⟨B, mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _), fun x ↦ ?_⟩
  rw [hermiteEps_def, skewEps_eq_integral_skewSign (TauCeti.integrable_hermiteFunction n),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  dsimp only [B]; rw [← integral_const_mul]
  have hint : Integrable (fun y : ℝ ↦ skewSign (x - y) * TauCeti.hermiteFunction n y) :=
    ((TauCeti.integrable_hermiteFunction n).norm.const_mul (1 / 2)).mono'
      ((measurable_skewSign_bulk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        (TauCeti.continuous_hermiteFunction n).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [skewSign_def]; split_ifs <;> norm_num)
  refine integral_mono hint.norm
    (((TauCeti.integrable_hermiteFunction n).norm.congr (Eventually.of_forall fun y ↦
      Real.norm_eq_abs _)).const_mul (1 / 2)) fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [skewSign_def]; split_ifs <;> norm_num

theorem skewGram_one_sub_expand {f g h : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hh_meas : Measurable h) {Ch : ℝ} (hh_bd : ∀ x, |h x| ≤ Ch)
    {a b : ℝ} (hh_supp : ∀ x, x ∉ Ioc a b → h x = 0) :
    ((1 / 2 : ℝ) *
        ∫ x : ℝ, ∫ y : ℝ, realSign (y - x) * ((1 - h x) * f x) * ((1 - h y) * g y)) =
      ((1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, realSign (y - x) * f x * g y) +
        (∫ x in Ioc a b, h x * f x * skewEps g x) -
        (∫ y in Ioc a b, h y * skewEps f y * g y) -
        ∫ x in Ioc a b, ∫ y in Ioc a b, h x * f x * (h y * g y) * skewSign (x - y) := by
  have h1mh_bd : ∀ x, |1 - h x| ≤ 1 + Ch := fun x ↦
    (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right (hh_bd x) 1)
  have h1mh_meas : Measurable (fun x ↦ 1 - h x) := measurable_const.sub hh_meas
  have hskew_bd : ∀ z : ℝ, |skewSign z| ≤ 1 / 2 := fun z ↦ by
    rw [skewSign_def]; split_ifs <;> norm_num
  have hH_int : ∀ (u v : ℝ → ℝ), Integrable u volume → Integrable v volume →
      Integrable (fun p : ℝ × ℝ ↦ u p.1 * v p.2 * skewSign (p.1 - p.2))
        (volume.prod volume) :=
    fun u v hu hv ↦ ((hu.abs.mul_prod hv.abs).const_mul (1 / 2 : ℝ)).mono'
      (((hu.aestronglyMeasurable.comp_fst.mul hv.aestronglyMeasurable.comp_snd).mul
        (measurable_skewSign_bulk.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable))
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |u p.1| * |v p.2| * |skewSign (p.1 - p.2)|
            ≤ |u p.1| * |v p.2| * (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (hskew_bd _) (by positivity)
          _ = (1 / 2 : ℝ) * (|u p.1| * |v p.2|) := by ring)
  have hhf : Integrable (fun x ↦ h x * f x) volume :=
    (hf.norm.const_mul Ch).mono' (hh_meas.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right (hh_bd x) (abs_nonneg _))
  have hhg : Integrable (fun y ↦ h y * g y) volume :=
    (hg.norm.const_mul Ch).mono' (hh_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right (hh_bd y) (abs_nonneg _))
  have hwf : Integrable (fun x ↦ (1 - h x) * f x) volume :=
    (hf.norm.const_mul (1 + Ch)).mono'
      (h1mh_meas.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs, abs_mul] using
          mul_le_mul_of_nonneg_right (h1mh_bd x) (abs_nonneg _))
  have hwg : Integrable (fun y ↦ (1 - h y) * g y) volume :=
    (hg.norm.const_mul (1 + Ch)).mono'
      (h1mh_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        simpa [Real.norm_eq_abs, abs_mul] using
          mul_le_mul_of_nonneg_right (h1mh_bd y) (abs_nonneg _))
  have hrewrite : ∀ (u v : ℝ → ℝ) (hu : Integrable u volume) (hv : Integrable v volume),
      (1 / 2 : ℝ) * (∫ x : ℝ, ∫ y : ℝ, realSign (y - x) * u x * v y) =
        -∫ p : ℝ × ℝ, u p.1 * v p.2 * skewSign (p.1 - p.2) ∂(volume.prod volume) :=
    fun u v hu hv ↦ by
      rw [← integral_const_mul, integral_prod _ (hH_int u v hu hv), ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [show y - x = -(x - y) by ring, realSign_neg, skewSign_def, realSign_def]
      split_ifs <;> ring
  rw [hrewrite _ _ hwf hwg, hrewrite f g hf hg]
  have h1 := hH_int f g hf hg
  have h2 := hH_int (fun x ↦ h x * f x) g hhf hg
  have h3 := hH_int f (fun y ↦ h y * g y) hf hhg
  have h4 := hH_int (fun x ↦ h x * f x) (fun y ↦ h y * g y) hhf hhg
  have hint_eq : ∫ p : ℝ × ℝ, ((1 - h p.1) * f p.1) * ((1 - h p.2) * g p.2) *
        skewSign (p.1 - p.2) ∂(volume.prod volume) =
      (∫ p : ℝ × ℝ, f p.1 * g p.2 * skewSign (p.1 - p.2) ∂(volume.prod volume)) -
      (∫ p : ℝ × ℝ, (h p.1 * f p.1) * g p.2 * skewSign (p.1 - p.2) ∂(volume.prod volume)) -
      (∫ p : ℝ × ℝ, f p.1 * (h p.2 * g p.2) * skewSign (p.1 - p.2) ∂(volume.prod volume)) +
      (∫ p : ℝ × ℝ, (h p.1 * f p.1) * (h p.2 * g p.2) *
        skewSign (p.1 - p.2) ∂(volume.prod volume)) := by
    have hRHS : ∫ p : ℝ × ℝ, ((1 - h p.1) * f p.1) * ((1 - h p.2) * g p.2) *
          skewSign (p.1 - p.2) ∂(volume.prod volume) =
        ∫ p : ℝ × ℝ, (f p.1 * g p.2 * skewSign (p.1 - p.2) -
          (h p.1 * f p.1) * g p.2 * skewSign (p.1 - p.2) -
          f p.1 * (h p.2 * g p.2) * skewSign (p.1 - p.2) +
          (h p.1 * f p.1) * (h p.2 * g p.2) *
            skewSign (p.1 - p.2)) ∂(volume.prod volume) :=
      integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
    rw [hRHS,
      integral_add (f := fun p : ℝ × ℝ ↦ f p.1 * g p.2 * skewSign (p.1 - p.2) -
          (h p.1 * f p.1) * g p.2 * skewSign (p.1 - p.2) -
          f p.1 * (h p.2 * g p.2) * skewSign (p.1 - p.2))
        (g := fun p : ℝ × ℝ ↦ (h p.1 * f p.1) * (h p.2 * g p.2) * skewSign (p.1 - p.2))
        ((h1.sub h2).sub h3) h4,
      integral_sub (f := fun p : ℝ × ℝ ↦ f p.1 * g p.2 * skewSign (p.1 - p.2) -
          (h p.1 * f p.1) * g p.2 * skewSign (p.1 - p.2))
        (g := fun p : ℝ × ℝ ↦ f p.1 * (h p.2 * g p.2) * skewSign (p.1 - p.2))
        (h1.sub h2) h3,
      integral_sub (f := fun p : ℝ × ℝ ↦ f p.1 * g p.2 * skewSign (p.1 - p.2))
        (g := fun p : ℝ × ℝ ↦ (h p.1 * f p.1) * g p.2 * skewSign (p.1 - p.2)) h1 h2]
  rw [hint_eq]
  have hI2 :
      ∫ p : ℝ × ℝ, (h p.1 * f p.1) * g p.2 * skewSign (p.1 - p.2) ∂(volume.prod volume) =
      ∫ x in Ioc a b, h x * f x * skewEps g x := by
    rw [integral_prod _ h2, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioc a b
    · rw [Set.indicator_of_mem hx, skewEps_eq_integral_skewSign hg, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    · rw [Set.indicator_of_notMem hx]; simp [hh_supp x hx]
  have hI3 :
      ∫ p : ℝ × ℝ, f p.1 * (h p.2 * g p.2) * skewSign (p.1 - p.2) ∂(volume.prod volume) =
      -∫ y in Ioc a b, h y * skewEps f y * g y := by
    rw [integral_prod_symm _ h3, ← integral_neg, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Ioc a b
    · rw [Set.indicator_of_mem hy,
        show h y * skewEps f y * g y = (h y * g y) * skewEps f y by ring,
        skewEps_eq_integral_skewSign hf, ← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [show x - y = -(y - x) by ring, skewSign_neg]; ring
    · rw [Set.indicator_of_notMem hy]; simp [hh_supp y hy]
  have hI4 : ∫ p : ℝ × ℝ,
        (h p.1 * f p.1) * (h p.2 * g p.2) * skewSign (p.1 - p.2) ∂(volume.prod volume) =
      ∫ x in Ioc a b, ∫ y in Ioc a b, h x * f x * (h y * g y) * skewSign (x - y) := by
    rw [integral_prod _ h4, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioc a b
    · rw [Set.indicator_of_mem hx, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Ioc a b
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]; simp [hh_supp y hy]
    · rw [Set.indicator_of_notMem hx]; simp [hh_supp x hx]
  rw [hI2, hI3, hI4]; ring

theorem tridiag_mul_hermiteFunction_lt (N : ℕ) (j : Fin N) (hj : j.val + 1 < N) (y : ℝ) :
    (hermiteTridiagInv N).mulVec (fun k : Fin N ↦ TauCeti.hermiteFunction k.val y) j =
      deriv (TauCeti.hermiteFunction j.val) y := by
  rw [hermiteTridiagInv_mulVec_apply, dite_eq_left hj, TauCeti.deriv_hermiteFunction]
  by_cases hj0 : 0 < j.val
  · simp [hj0]
  · have hze : j.val = 0 := by omega
    simp [hze]

private lemma tridiag_mul_hermiteFunction_last (m : ℕ) (y : ℝ) :
    let N := 2 * (m + 1)
    (hermiteTridiagInv N).mulVec
        (fun k : Fin N ↦ TauCeti.hermiteFunction k.val y) ⟨N - 1, by omega⟩ =
      deriv (TauCeti.hermiteFunction (N - 1)) y +
        Real.sqrt ((N : ℝ) / 2) * TauCeti.hermiteFunction N y := by
  intro N
  have hnot : ¬ ((⟨N - 1, by omega⟩ : Fin N).val + 1 < N) := by dsimp; omega
  have hpos : 0 < (⟨N - 1, by omega⟩ : Fin N).val := by dsimp [N]; omega
  rw [hermiteTridiagInv_mulVec_apply, dite_eq_left hpos, dite_eq_right hnot,
    TauCeti.deriv_hermiteFunction (N - 1) y, Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have h1 : (((N - 1 : ℕ) : ℝ) / 2) = ((N - 1 : ℕ) : ℝ) * (1 / 2) := by ring
  have h2 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
  dsimp only; rw [h1, h2]; ring

theorem hermiteDual_integrable {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (a : Fin N) :
    Integrable (fun y ↦ ∑ k : Fin N, J a k * TauCeti.hermiteFunction k.val y) volume :=
  integrable_finsetSum Finset.univ fun k _ ↦
    (TauCeti.integrable_hermiteFunction k.val).const_mul _

theorem hermiteDual_continuous {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (a : Fin N) :
    Continuous (fun y ↦ ∑ k : Fin N, J a k * TauCeti.hermiteFunction k.val y) :=
  continuous_finsetSum _ fun k _ ↦ continuous_const.mul (TauCeti.continuous_hermiteFunction k.val)

theorem skewEps_linear_comb {N : ℕ} (c : Fin N → ℝ) (f : Fin N → ℝ → ℝ)
    (hf : ∀ k, Integrable (f k) volume) (y : ℝ) :
    skewEps (fun t ↦ ∑ k : Fin N, c k * f k t) y =
      ∑ k : Fin N, c k * skewEps (f k) y := by
  simp_rw [skewEps_eq_integral_skewSign (integrable_finsetSum Finset.univ fun k _ ↦
    (hf k).const_mul (c k))]
  have hpt : (fun t ↦ skewSign (y - t) * ∑ k : Fin N, c k * f k t) =
      fun t ↦ ∑ k : Fin N, c k * (skewSign (y - t) * f k t) := funext fun t ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpt, integral_finsetSum Finset.univ fun k _ ↦ ?_]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, skewEps_eq_integral_skewSign (hf k)]
  · refine (((hf k).norm.const_mul (1 / 2)).mono'
      ((measurable_skewSign_bulk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        (hf k).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)).const_mul (c k)
    change |skewSign (y - t) * f k t| ≤ 1 / 2 * ‖f k t‖
    rw [abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [skewSign_def]; split_ifs <;> norm_num

/-- **Even-`N` finite-interval `2 × 2` block GOE Fredholm determinant identity**: for `N = 2(m+1)`
and any bounded continuous `h` supported on `Ioc a b` (`a < b`), the squared GOE expectation of
`∏ i, (1 - h (x_i))` on `x_i = √(N / 2) μ_i` equals
`measureFredholmDet (twBlockMeasIoc a b) (fun p q ↦ h q.1 * blockKernel2 S D I p q)`. -/
theorem integral_goe_one_sub_sq_even_eq_fredholmDet (m : ℕ) {a b : ℝ} (hab : a < b)
    {h : ℝ → ℝ} (hh_cont : Continuous h) {Ch : ℝ} (hh_bd : ∀ x, |h x| ≤ Ch)
    (hh_supp : ∀ x, x ∉ Ioc a b → h x = 0) :
    let N := 2 * (m + 1)
    (∫ g, (∏ i : Fin N, (1 - h (Real.sqrt ((N : ℝ) / 2) *
        (TauCeti.Probability.isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)))) ∂(gaussianMatrixMeasure N)) ^ 2 =
      measureFredholmDet (twBlockMeasIoc a b)
        (fun p q ↦ h q.1 * blockKernel2 (goeHermiteS (m + 1)) (goeHermiteD (m + 1))
          (goeHermiteI (m + 1)) p q) := by
  intro N
  have hh_meas : Measurable h := hh_cont.measurable
  have h1mh_meas : Measurable (fun x ↦ 1 - h x) := measurable_const.sub hh_meas
  have h1mh_bd : ∃ C, ∀ x, |1 - h x| ≤ C := ⟨1 + Ch, fun x ↦
    (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right (hh_bd x) 1)⟩
  rw [integral_goe_rescaled_prod_sq_eq_det_skewGram m h1mh_meas h1mh_bd]
  let ψ : Fin N → ℝ → ℝ := fun k x ↦ TauCeti.hermiteFunction k.val x
  let J : Matrix (Fin N) (Fin N) ℝ := hermiteTridiagInv N
  let ψstar : Fin N → ℝ → ℝ := fun i y ↦ ∑ k : Fin N, J i k * ψ k y
  let A_inf : Matrix (Fin N) (Fin N) ℝ := skewGram Set.univ ψ
  let A_w : Matrix (Fin N) (Fin N) ℝ := skewGram Set.univ (fun k x ↦ (1 - h x) * ψ k x)
  obtain ⟨_, hJA⟩ := skewGram_hermiteFunction_univ_mul_tridiagInv m
  have hJA' : J * A_inf = 1 := hJA
  let f : Fin N → (ℝ × Fin 2) → ℝ := fun j p ↦
    if p.2 = 0 then ψ j p.1
    else skewEps (ψ j) p.1 - ∫ z in Ioc a b, skewSign (p.1 - z) * h z * ψ j z
  let g : Fin N → (ℝ × Fin 2) → ℝ := fun i q ↦
    if q.2 = 0 then h q.1 * skewEps (ψstar i) q.1 else -h q.1 * ψstar i q.1
  let R : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦ ∑ i : Fin N, f i p * g i q
  let L : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦
    if p.2 = 1 ∧ q.2 = 0 then -h q.1 * skewSign (p.1 - q.1) else 0
  have hψ_bd : ∀ k : Fin N, ∃ B ≥ 0, ∀ x, |ψ k x| ≤ B := fun k ↦
    bounded_hermiteFunction_bulk k.val
  have heps_bd : ∀ k : Fin N, ∃ B ≥ 0, ∀ x, |skewEps (ψ k) x| ≤ B := fun k ↦ by
    simpa [hermiteEps_def] using bounded_hermiteEps_bulk k.val
  have hf_int_z : ∀ j : Fin N, ∀ x : ℝ,
      Integrable (fun z ↦ skewSign (x - z) * h z * ψ j z) (volume.restrict (Ioc a b)) := by
    intro j x
    obtain ⟨Bj, _, hBj⟩ := hψ_bd j
    refine IntegrableOn.integrable (IntegrableOn.of_bound (by simp) ?_ ((1 / 2 : ℝ) * Ch * Bj) ?_)
    · exact (((measurable_skewSign_bulk.comp (measurable_const.sub measurable_id)).mul hh_meas).mul
        (TauCeti.continuous_hermiteFunction j.val).measurable).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hs : |skewSign (x - z)| ≤ 1 / 2 := by rw [skewSign_def]; split_ifs <;> norm_num
      exact mul_le_mul (mul_le_mul hs (hh_bd z) (abs_nonneg _) (by norm_num))
        (hBj z) (abs_nonneg _) (by
          have hCh : 0 ≤ Ch := le_trans (abs_nonneg _) (hh_bd 0)
          positivity)
  have hf_bd :
      ∀ j : Fin N, ∃ Bf ≥ 0, ∀ p : ℝ × Fin 2, p.1 ∈ Ioc a b → |f j p| ≤ Bf := by
    intro j
    obtain ⟨B1, hB1, hbd1⟩ := hψ_bd j
    obtain ⟨B2, hB2, hbd2⟩ := heps_bd j
    have hCh : 0 ≤ Ch := le_trans (abs_nonneg _) (hh_bd 0)
    let len := max (b - a) 0
    refine ⟨B1 + B2 + ((1 / 2 : ℝ) * Ch * B1) * len, by positivity, fun ⟨x, c⟩ _ ↦ ?_⟩
    rcases fin2_cases' c with rfl | rfl
    · simp only [f, ↓reduceIte]
      have hnn : 0 ≤ ((1 / 2 : ℝ) * Ch * B1) * len :=
        mul_nonneg (by positivity) (le_max_right _ _)
      exact (hbd1 x).trans (by linarith)
    · simp only [f, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      refine (abs_sub _ _).trans (add_le_add ((hbd2 x).trans (by linarith)) ?_)
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle : ∫ z in Ioc a b, ‖skewSign (x - z) * h z * ψ j z‖ ≤
          ∫ _ in Ioc a b, ((1 / 2 : ℝ) * Ch * B1) := by
        refine setIntegral_mono_on (hf_int_z j x).norm
          (integrableOn_const (hs := by simp)) measurableSet_Ioc fun z _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hs : |skewSign (x - z)| ≤ 1 / 2 := by rw [skewSign_def]; split_ifs <;> norm_num
        exact mul_le_mul (mul_le_mul hs (hh_bd z) (abs_nonneg _) (by norm_num))
          (hbd1 z) (abs_nonneg _) (by positivity)
      refine hle.trans ?_
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (by dsimp only [len]; exact le_max_left _ _) (by positivity)
  have hg_bd :
      ∀ i : Fin N, ∃ Bg ≥ 0, ∀ q : ℝ × Fin 2, q.1 ∈ Ioc a b → |g i q| ≤ Bg := by
    intro i
    have hψs_bd : ∃ B ≥ 0, ∀ x, |ψstar i x| ≤ B := by
      choose B hB hbd using hψ_bd
      refine ⟨∑ k : Fin N, |J i k| * B k,
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (hB k), fun x ↦ ?_⟩
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd k x) (abs_nonneg _)
    obtain ⟨B1, hB1, hbd1⟩ := hψs_bd
    obtain ⟨B2, hB2, hbd2⟩ := bounded_hermiteEps_bulk 0
    have heps_s_bd : ∃ B ≥ 0, ∀ x, |skewEps (ψstar i) x| ≤ B := by
      choose Bk hBk hbk using heps_bd
      refine ⟨∑ k : Fin N, |J i k| * Bk k,
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (hBk k), fun x ↦ ?_⟩
      have heq : skewEps (ψstar i) x = ∑ k : Fin N, J i k * skewEps (ψ k) x :=
        skewEps_linear_comb (J i) ψ (fun k ↦ TauCeti.integrable_hermiteFunction k.val) x
      rw [heq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbk k x) (abs_nonneg _)
    obtain ⟨B3, hB3, hbd3⟩ := heps_s_bd
    have hCh : 0 ≤ Ch := le_trans (abs_nonneg _) (hh_bd 0)
    refine ⟨Ch * (B1 + B3), by positivity, fun ⟨x, c⟩ _ ↦ ?_⟩
    rcases fin2_cases' c with rfl | rfl
    · simp only [g, ↓reduceIte, abs_mul]
      exact mul_le_mul (hh_bd x) ((hbd3 x).trans (by linarith)) (abs_nonneg _) hCh
    · simp only [g, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, abs_mul, abs_neg]
      exact mul_le_mul (hh_bd x) ((hbd1 x).trans (by linarith)) (abs_nonneg _) hCh
  have hf_meas : ∀ j : Fin N, ∀ c : Fin 2, Measurable (fun x ↦ f j (x, c)) := by
    intro j c; rcases fin2_cases' c with rfl | rfl
    · simp only [f, ↓reduceIte]; exact (TauCeti.continuous_hermiteFunction j.val).measurable
    · simp only [f, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      have hceps : Continuous (skewEps (ψ j)) := continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction j.val)
          (TauCeti.integrable_hermiteFunction j.val) x).continuousAt
      have hint_m : Measurable (fun x ↦ ∫ z in Ioc a b, skewSign (x - z) * h z * ψ j z) :=
        MeasureTheory.StronglyMeasurable.measurable
          (MeasureTheory.StronglyMeasurable.integral_prod_left
            ((((measurable_skewSign_bulk.comp (measurable_snd.sub measurable_fst)).mul
              (hh_meas.comp measurable_fst)).mul
              ((TauCeti.continuous_hermiteFunction j.val).measurable.comp
                measurable_fst)).stronglyMeasurable))
      exact hceps.measurable.sub hint_m
  have hg_meas : ∀ i : Fin N, ∀ c : Fin 2, Measurable (fun x ↦ g i (x, c)) := by
    intro i c; rcases fin2_cases' c with rfl | rfl
    · simp only [g, ↓reduceIte]
      have hceps : Continuous (skewEps (ψstar i)) := continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_skewEps
          (hermiteDual_continuous J i) (hermiteDual_integrable J i) x).continuousAt
      exact hh_meas.mul hceps.measurable
    · simp only [g, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      exact hh_meas.neg.mul (hermiteDual_continuous J i).measurable
  have hgf_slice : ∀ (i j : Fin N) (c : Fin 2),
      Integrable (fun x ↦ g i (x, c) * f j (x, c)) (volume.restrict (Ioc a b)) := by
    intro i j c
    obtain ⟨Bg, _, hbg⟩ := hg_bd i; obtain ⟨Bf, _, hbf⟩ := hf_bd j
    refine IntegrableOn.integrable (IntegrableOn.of_bound (by simp)
      ((hg_meas i c).mul (hf_meas j c)).aestronglyMeasurable (Bg * Bf) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbg (x, c) hx) (hbf (x, c) hx) (abs_nonneg _) (by positivity)
  have hgf_int : ∀ i j : Fin N, Integrable (fun p ↦ g i p * f j p) (twBlockMeasIoc a b) := by
    intro i j
    obtain ⟨Bg, _, hbg⟩ := hg_bd i; obtain ⟨Bf, _, hbf⟩ := hf_bd j
    have haesm : AEStronglyMeasurable (fun p : ℝ × Fin 2 ↦ g i p * f j p)
        (twBlockMeasIoc a b) := by
      have hm : ∀ c : Fin 2, AEStronglyMeasurable
          (fun p : ℝ × Fin 2 ↦ if p.2 = c then g i (p.1, c) * f j (p.1, c) else 0)
          (twBlockMeasIoc a b) := fun c ↦ by
        rw [twBlockMeasIoc_def]
        refine (((hg_meas i c).mul (hf_meas j c)).aestronglyMeasurable.comp_fst.indicator
          (measurable_snd (measurableSet_singleton c))).congr
          (Eventually.of_forall fun p ↦ by simp [Set.indicator])
      refine ((hm 0).add (hm 1)).congr (Eventually.of_forall fun ⟨x, c⟩ ↦ ?_)
      rcases fin2_cases' c with rfl | rfl <;> simp
    have hdom : Integrable (fun _ : ℝ × Fin 2 ↦ Bg * Bf) (twBlockMeasIoc a b) := by
      rw [twBlockMeasIoc_def]
      have h1 : Integrable (fun _ : ℝ ↦ Bg * Bf) (volume.restrict (Ioc a b)) :=
        integrableOn_const (hs := by simp)
      exact (h1.mul_prod (integrable_const (1 : ℝ))).congr
        (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    refine hdom.mono' haesm ?_
    filter_upwards [ae_mem_Ioc_twBlockMeasIoc a b] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbg p hp) (hbf p hp) (abs_nonneg _) (by positivity)
  have hgram : ∀ i j : Fin N, (J * A_w) i j =
      (1 - Matrix.of fun p q : Fin N ↦ ∫ x, g p x * f q x ∂twBlockMeasIoc a b) i j := by
    intro i j
    have hInt : ∫ p, g i p * f j p ∂twBlockMeasIoc a b =
        (∫ x in Ioc a b, h x * skewEps (ψstar i) x * ψ j x) -
          (∫ x in Ioc a b, h x * ψstar i x * skewEps (ψ j) x) +
          ∫ x in Ioc a b, ∫ z in Ioc a b,
            h x * ψstar i x * (h z * ψ j z) * skewSign (x - z) := by
      rw [integral_twBlockMeasIoc_eq_add (hgf_slice i j 0) (hgf_slice i j 1)]
      have hc0 : ∫ x in Ioc a b, g i (x, 0) * f j (x, 0) =
          ∫ x in Ioc a b, h x * skewEps (ψstar i) x * ψ j x :=
        setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
          dsimp only [g, f]; simp only [↓reduceIte]
      have hc1 : ∫ x in Ioc a b, g i (x, 1) * f j (x, 1) =
          -(∫ x in Ioc a b, h x * ψstar i x * skewEps (ψ j) x) +
            ∫ x in Ioc a b, ∫ z in Ioc a b,
              h x * ψstar i x * (h z * ψ j z) * skewSign (x - z) := by
        have h1 : Integrable (fun x ↦ -(h x * ψstar i x * skewEps (ψ j) x))
            (volume.restrict (Ioc a b)) := by
          obtain ⟨B1, _, hbd1⟩ := bounded_hermiteEps_bulk j.val
          obtain ⟨Bg, _, hbg⟩ := hg_bd i
          refine IntegrableOn.integrable (IntegrableOn.of_bound (by simp) ?_ (Bg * B1) ?_)
          · exact (((hh_meas.mul (hermiteDual_continuous J i).measurable).mul
              (continuous_iff_continuousAt.mpr fun x ↦
                (hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction j.val)
                  (TauCeti.integrable_hermiteFunction j.val) x).continuousAt).measurable).neg
              ).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            rw [Real.norm_eq_abs, abs_neg, abs_mul]
            have h1' : |h x * ψstar i x| = |g i (x, 1)| := by simp [g]
            rw [h1']
            exact mul_le_mul (hbg (x, 1) hx) (by simpa [hermiteEps_def] using hbd1 x)
              (abs_nonneg _) (by positivity)
        have h2 : Integrable (fun x ↦ h x * ψstar i x *
              ∫ z in Ioc a b, skewSign (x - z) * h z * ψ j z) (volume.restrict (Ioc a b)) := by
          obtain ⟨Bg, _, hbg⟩ := hg_bd i
          obtain ⟨Bf, _, hbf⟩ := hf_bd j
          have hsub : (fun x ↦ h x * ψstar i x *
                ∫ z in Ioc a b, skewSign (x - z) * h z * ψ j z) =
              fun x ↦ -(g i (x, 1) * (skewEps (ψ j) x - f j (x, 1))) := funext fun x ↦ by
            simp only [g, f, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]; ring
          rw [hsub]
          obtain ⟨B1, _, hbd1⟩ := heps_bd j
          have hgeps : Integrable (fun x ↦ g i (x, 1) * skewEps (ψ j) x)
              (volume.restrict (Ioc a b)) := by
            refine IntegrableOn.integrable (IntegrableOn.of_bound (by simp) ?_ (Bg * B1) ?_)
            · exact ((hg_meas i 1).mul (continuous_iff_continuousAt.mpr fun x ↦
                (hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction j.val)
                  (TauCeti.integrable_hermiteFunction j.val) x).continuousAt).measurable
                ).aestronglyMeasurable
            · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hbg (x, 1) hx) (hbd1 x) (abs_nonneg _) (by positivity)
          exact (hgeps.sub (hgf_slice i j 1)).neg.congr
            (Eventually.of_forall fun x ↦ by dsimp only [Pi.neg_apply, Pi.sub_apply]; ring)
        have hpt : ∫ x in Ioc a b, g i (x, 1) * f j (x, 1) =
            ∫ x in Ioc a b, (-(h x * ψstar i x * skewEps (ψ j) x) +
              h x * ψstar i x * ∫ z in Ioc a b, skewSign (x - z) * h z * ψ j z) :=
          setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
            simp only [g, f, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]; ring
        rw [hpt, integral_add h1 h2, integral_neg]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ by ring
      rw [hc0, hc1]; ring
    have hJA_ij : (J * A_w) i j =
        (J * A_inf) i j +
          (∫ x in Ioc a b, h x * ψstar i x * skewEps (ψ j) x) -
          (∫ y in Ioc a b, h y * skewEps (ψstar i) y * ψ j y) -
          ∫ x in Ioc a b, ∫ y in Ioc a b,
            h x * ψstar i x * (h y * ψ j y) * skewSign (x - y) := by
      have hsum : (J * A_w) i j = ∑ k : Fin N, J i k * A_w k j := Matrix.mul_apply
      rw [hsum]
      have hterm : ∀ k : Fin N, J i k * A_w k j =
          J i k * A_inf k j +
            (∫ x in Ioc a b, J i k * (h x * ψ k x * skewEps (ψ j) x)) -
            (∫ y in Ioc a b, J i k * (h y * skewEps (ψ k) y * ψ j y)) -
            ∫ x in Ioc a b, ∫ z in Ioc a b,
              J i k * (h x * ψ k x * (h z * ψ j z) * skewSign (x - z)) := fun k ↦ by
        have hk : A_w k j =
            A_inf k j +
              (∫ x in Ioc a b, h x * ψ k x * skewEps (ψ j) x) -
              (∫ y in Ioc a b, h y * skewEps (ψ k) y * ψ j y) -
              ∫ x in Ioc a b, ∫ z in Ioc a b,
                h x * ψ k x * (h z * ψ j z) * skewSign (x - z) := by
          dsimp only [A_w, A_inf]
          simp only [skewGram_def, MeasureTheory.setIntegral_univ]
          exact skewGram_one_sub_expand (TauCeti.integrable_hermiteFunction k.val)
            (TauCeti.integrable_hermiteFunction j.val) hh_meas hh_bd hh_supp
        have hi1 : J i k * ∫ x in Ioc a b, h x * ψ k x * skewEps (ψ j) x =
            ∫ x in Ioc a b, J i k * (h x * ψ k x * skewEps (ψ j) x) :=
          (integral_const_mul _ _).symm
        have hi2 : J i k * ∫ y in Ioc a b, h y * skewEps (ψ k) y * ψ j y =
            ∫ y in Ioc a b, J i k * (h y * skewEps (ψ k) y * ψ j y) :=
          (integral_const_mul _ _).symm
        have hi3 : J i k * ∫ x in Ioc a b, ∫ z in Ioc a b,
              h x * ψ k x * (h z * ψ j z) * skewSign (x - z) =
            ∫ x in Ioc a b, ∫ z in Ioc a b,
              J i k * (h x * ψ k x * (h z * ψ j z) * skewSign (x - z)) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
          rw [← integral_const_mul]
        rw [hk]; linarith
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hJinf : ∑ k : Fin N, J i k * A_inf k j = (J * A_inf) i j := Matrix.mul_apply.symm
      rw [hJinf]
      have hs1 : ∑ k : Fin N, ∫ x in Ioc a b, J i k * (h x * ψ k x * skewEps (ψ j) x) =
          ∫ x in Ioc a b, h x * ψstar i x * skewEps (ψ j) x := by
        rw [← integral_finsetSum Finset.univ fun k _ ↦ ?_]
        · refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
          dsimp only [ψstar]; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        · obtain ⟨Bk, _, hbk⟩ := hψ_bd k
          obtain ⟨Be, _, hbe⟩ := heps_bd j
          refine (IntegrableOn.of_bound (by simp) ?_ (|J i k| * Ch * Bk * Be) ?_).integrable
          · exact (((hh_meas.mul (TauCeti.continuous_hermiteFunction k.val).measurable).mul
              (continuous_iff_continuousAt.mpr fun x ↦
                (hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction j.val)
                  (TauCeti.integrable_hermiteFunction j.val) x).continuousAt).measurable
              ).const_mul (J i k)).aestronglyMeasurable
          · filter_upwards with x
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
            have hCh : 0 ≤ Ch := le_trans (abs_nonneg _) (hh_bd 0)
            calc |J i k| * (|h x| * |ψ k x| * |skewEps (ψ j) x|)
                ≤ |J i k| * (Ch * Bk * Be) := mul_le_mul_of_nonneg_left
                    (mul_le_mul (mul_le_mul (hh_bd x) (hbk x) (abs_nonneg _) hCh)
                      (hbe x) (abs_nonneg _) (by positivity)) (abs_nonneg _)
              _ = |J i k| * Ch * Bk * Be := by ring
      have hs2 : ∑ k : Fin N, ∫ y in Ioc a b, J i k * (h y * skewEps (ψ k) y * ψ j y) =
          ∫ y in Ioc a b, h y * skewEps (ψstar i) y * ψ j y := by
        rw [← integral_finsetSum Finset.univ fun k _ ↦ ?_]
        · refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
          rw [skewEps_linear_comb (J i) ψ (fun k ↦ TauCeti.integrable_hermiteFunction k.val) y,
            Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        · obtain ⟨Be, _, hbe⟩ := heps_bd k
          obtain ⟨Bj, _, hbj⟩ := hψ_bd j
          refine (IntegrableOn.of_bound (by simp) ?_ (|J i k| * Ch * Be * Bj) ?_).integrable
          · exact (((hh_meas.mul (continuous_iff_continuousAt.mpr fun y ↦
              (hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction k.val)
                (TauCeti.integrable_hermiteFunction k.val) y).continuousAt).measurable).mul
              (TauCeti.continuous_hermiteFunction j.val).measurable).const_mul
              (J i k)).aestronglyMeasurable
          · filter_upwards with y
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
            have hCh : 0 ≤ Ch := le_trans (abs_nonneg _) (hh_bd 0)
            calc |J i k| * (|h y| * |skewEps (ψ k) y| * |ψ j y|)
                ≤ |J i k| * (Ch * Be * Bj) := mul_le_mul_of_nonneg_left
                    (mul_le_mul (mul_le_mul (hh_bd y) (hbe y) (abs_nonneg _) hCh)
                      (hbj y) (abs_nonneg _) (by positivity)) (abs_nonneg _)
              _ = |J i k| * Ch * Be * Bj := by ring
      have hs3 : ∑ k : Fin N, ∫ x in Ioc a b, ∫ z in Ioc a b,
            J i k * (h x * ψ k x * (h z * ψ j z) * skewSign (x - z)) =
          ∫ x in Ioc a b, ∫ z in Ioc a b,
            h x * ψstar i x * (h z * ψ j z) * skewSign (x - z) := by
        have hcon : ∀ k : Fin N, ∫ x in Ioc a b, ∫ z in Ioc a b,
              J i k * (h x * ψ k x * (h z * ψ j z) * skewSign (x - z)) =
            ∫ x in Ioc a b, h x * (J i k * ψ k x) *
              ∫ z in Ioc a b, skewSign (x - z) * h z * ψ j z := fun k ↦
          setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ by ring
        simp_rw [hcon]
        rw [← integral_finsetSum Finset.univ fun k _ ↦ ?_]
        · refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          dsimp only [ψstar]; rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ by ring
        · obtain ⟨Bk, _, hbk⟩ := hψ_bd k
          obtain ⟨Bj, _, hbj⟩ := hψ_bd j
          have hCh : 0 ≤ Ch := le_trans (abs_nonneg _) (hh_bd 0)
          let len := max (b - a) 0
          have hint_m : Measurable (fun x ↦ ∫ z in Ioc a b, skewSign (x - z) * h z * ψ j z) :=
            MeasureTheory.StronglyMeasurable.measurable
              (MeasureTheory.StronglyMeasurable.integral_prod_right
                ((((measurable_skewSign_bulk.comp (measurable_fst.sub measurable_snd)).mul
                  (hh_meas.comp measurable_snd)).mul
                  ((TauCeti.continuous_hermiteFunction j.val).measurable.comp
                    measurable_snd)).stronglyMeasurable))
          refine (IntegrableOn.of_bound (by simp)
            (((hh_meas.mul ((TauCeti.continuous_hermiteFunction k.val).measurable.const_mul
              (J i k))).mul hint_m).aestronglyMeasurable)
            ((Ch * (|J i k| * Bk)) * (((1 / 2 : ℝ) * Ch * Bj) * len)) ?_).integrable
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
          dsimp only [Pi.mul_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          have hi_le : |∫ z in Ioc a b, skewSign (x - z) * h z * ψ j z| ≤
              ((1 / 2 : ℝ) * Ch * Bj) * len := by
            rw [← Real.norm_eq_abs]
            refine (norm_integral_le_integral_norm _).trans ?_
            have hm : ∫ z in Ioc a b, ‖skewSign (x - z) * h z * ψ j z‖ ≤
                ∫ _ in Ioc a b, ((1 / 2 : ℝ) * Ch * Bj) :=
              setIntegral_mono_on (hf_int_z j x).norm (integrableOn_const (hs := by simp))
                measurableSet_Ioc fun z _ ↦ by
                  rw [Real.norm_eq_abs, abs_mul, abs_mul]
                  have hs : |skewSign (x - z)| ≤ 1 / 2 := by
                    rw [skewSign_def]; split_ifs <;> norm_num
                  exact mul_le_mul (mul_le_mul hs (hh_bd z) (abs_nonneg _) (by norm_num))
                    (hbj z) (abs_nonneg _) (by positivity)
            refine hm.trans ?_
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left
              (by dsimp only [len]; exact le_max_left _ _) (by positivity)
          exact mul_le_mul
            (mul_le_mul (hh_bd x) (mul_le_mul_of_nonneg_left (hbk x) (abs_nonneg (J i k)))
              (by positivity) hCh)
            hi_le (by positivity) (by positivity)
      rw [hs1, hs2, hs3]
    rw [hJA_ij, hJA']
    simp only [Matrix.sub_apply, Matrix.of_apply]
    linarith
  have hdet_eq : J.det * A_w.det = measureFredholmDet (twBlockMeasIoc a b) R := by
    rw [← Matrix.det_mul, measureFredholmDet_finRank f g hgf_int]
    congr 1; ext i j; exact hgram i j
  -- Evaluate the 4 blocks of `R`
  have hS_eq : ∀ x y : ℝ, ∑ i : Fin N, ψ i x * skewEps (ψstar i) y =
      goeHermiteS (m + 1) x y := fun x y ↦ by
    have hsplit : ∀ i : Fin N, ψ i x * skewEps (ψstar i) y =
        ψ i x * ψ i y +
          (if i.val + 1 = N then
            Real.sqrt ((m + 1 : ℕ) : ℝ) * ψ i x * hermiteEps N y else 0) := fun i ↦ by
      by_cases hi : i.val + 1 < N
      · have hne : i.val + 1 ≠ N := hi.ne
        have hfun : ψstar i = deriv (TauCeti.hermiteFunction i.val) :=
          funext fun t ↦ tridiag_mul_hermiteFunction_lt N i hi t
        rw [hfun, skewEps_deriv_hermiteFunction, ite_eq_right hne, add_zero]
      · have heq : i.val + 1 = N := by have := i.isLt; omega
        have hfun : ψstar i = fun t ↦ deriv (TauCeti.hermiteFunction (N - 1)) t +
            Real.sqrt ((N : ℝ) / 2) * TauCeti.hermiteFunction N t := funext fun t ↦ by
          have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq]; exact tridiag_mul_hermiteFunction_last m t
        have hint1 := integrable_deriv_hermiteFunction (N - 1)
        have hint2 := (TauCeti.integrable_hermiteFunction N).const_mul (Real.sqrt ((N : ℝ) / 2))
        have heps_add : skewEps (fun t ↦ deriv (TauCeti.hermiteFunction (N - 1)) t +
              Real.sqrt ((N : ℝ) / 2) * TauCeti.hermiteFunction N t) y =
            TauCeti.hermiteFunction (N - 1) y +
              Real.sqrt ((N : ℝ) / 2) * hermiteEps N y := by
          rw [show (fun t ↦ deriv (TauCeti.hermiteFunction (N - 1)) t +
                Real.sqrt ((N : ℝ) / 2) * TauCeti.hermiteFunction N t) =
              (deriv (TauCeti.hermiteFunction (N - 1)) +
                fun t ↦ Real.sqrt ((N : ℝ) / 2) * TauCeti.hermiteFunction N t) from rfl,
            skewEps_eq_integral_skewSign (hint1.add hint2)]
          have hpt : (fun t ↦ skewSign (y - t) * (deriv (TauCeti.hermiteFunction (N - 1)) +
                fun x ↦ Real.sqrt ((N : ℝ) / 2) * TauCeti.hermiteFunction N x) t) =
              fun t ↦ skewSign (y - t) * deriv (TauCeti.hermiteFunction (N - 1)) t +
                Real.sqrt ((N : ℝ) / 2) * (skewSign (y - t) * TauCeti.hermiteFunction N t) :=
            funext fun t ↦ by dsimp only [Pi.add_apply]; ring
          have hI1 : Integrable (fun t ↦ skewSign (y - t) *
              deriv (TauCeti.hermiteFunction (N - 1)) t) := by
            have hm : Measurable (fun t ↦ skewSign (y - t)) :=
              measurable_skewSign_bulk.comp (measurable_const.sub measurable_id)
            exact (hint1.norm.const_mul (1 / 2)).mono'
              (hm.aestronglyMeasurable.mul hint1.aestronglyMeasurable)
              (Eventually.of_forall fun t ↦ by
                rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                rw [skewSign_def]; split_ifs <;> norm_num)
          have hI2 : Integrable (fun t ↦ Real.sqrt ((N : ℝ) / 2) *
              (skewSign (y - t) * TauCeti.hermiteFunction N t)) := by
            have hm : Measurable (fun t ↦ skewSign (y - t)) :=
              measurable_skewSign_bulk.comp (measurable_const.sub measurable_id)
            exact (((TauCeti.integrable_hermiteFunction N).norm.const_mul (1 / 2)).mono'
              (hm.aestronglyMeasurable.mul
                (TauCeti.continuous_hermiteFunction N).aestronglyMeasurable)
              (Eventually.of_forall fun t ↦ by
                rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, Real.norm_eq_abs]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                rw [skewSign_def]; split_ifs <;> norm_num)).const_mul _
          rw [hpt, integral_add hI1 hI2, integral_const_mul,
            ← skewEps_eq_integral_skewSign hint1, skewEps_deriv_hermiteFunction,
            ← skewEps_eq_integral_skewSign (TauCeti.integrable_hermiteFunction N), hermiteEps_def]
        have hsq : Real.sqrt ((N : ℝ) / 2) = Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          congr 1; dsimp [N]; push_cast; ring
        have hval : i.val = N - 1 := by omega
        rw [hfun, heps_add, hsq, ite_eq_left heq]; dsimp only [ψ]; rw [hval]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hgue : ∑ i : Fin N, ψ i x * ψ i y = gueHermiteKernel (2 * (m + 1)) x y := by
      rw [gueHermiteKernel_def, ← Fin.sum_univ_eq_sum_range]
    have hrank : ∑ i : Fin N, (if i.val + 1 = N then
          Real.sqrt ((m + 1 : ℕ) : ℝ) * ψ i x * hermiteEps N y else 0) =
        Real.sqrt ((m + 1 : ℕ) : ℝ) * TauCeti.hermiteFunction (2 * (m + 1) - 1) x *
          hermiteEps (2 * (m + 1)) y := by
      rw [Finset.sum_eq_single ⟨N - 1, by omega⟩
        (fun i _ hi ↦ ite_eq_right fun h ↦ hi (Fin.ext (by dsimp; omega)))
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [ite_eq_left (by dsimp [N]; omega)]
    rw [hgue, hrank, ← goeHermiteS_eq_gue_add_rankOne (Nat.succ_pos m) x y]
  have hD_eq : ∀ x y : ℝ, -(∑ i : Fin N, ψ i x * ψstar i y) =
      goeHermiteD (m + 1) x y := fun x y ↦ by
    have hder1 : HasDerivAt (fun t ↦ ∑ i : Fin N, ψ i x * skewEps (ψstar i) t)
        (∑ i : Fin N, ψ i x * ψstar i y) y :=
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        (hasDerivAt_skewEps (hermiteDual_continuous J i)
          (hermiteDual_integrable J i) y).const_mul (ψ i x)
    have hfun : (fun t ↦ ∑ i : Fin N, ψ i x * skewEps (ψstar i) t) = goeHermiteS (m + 1) x :=
      funext (hS_eq x)
    rw [hfun] at hder1
    have h2 := hasDerivAt_goeHermiteS_right (m + 1) x y
    linarith [hder1.unique h2]
  have hI_eq : ∀ x y : ℝ, ∑ i : Fin N, skewEps (ψ i) x * skewEps (ψstar i) y =
      goeHermiteISmooth (m + 1) x y := fun x y ↦ by
    let F : ℝ → ℝ → ℝ :=
      fun u v ↦ ∑ i : Fin N, skewEps (ψ i) u * skewEps (ψstar i) v
    have hder : ∀ u : ℝ,
        HasDerivAt (fun t ↦ F t y) (goeHermiteS (m + 1) u y) u := fun u ↦ by
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        (hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction i.val)
          (TauCeti.integrable_hermiteFunction i.val) u).mul_const _).congr_deriv ?_
      exact hS_eq u y
    have hanti : ∀ u : ℝ, F u u = 0 := fun u ↦ by
      have hskew : F u u =
          ∑ i : Fin N, ∑ k : Fin N, J i k * (skewEps (ψ i) u * skewEps (ψ k) u) := by
        dsimp only [F]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [skewEps_linear_comb (J i) ψ (fun k ↦ TauCeti.integrable_hermiteFunction k.val) u,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hneg : F u u = -F u u := by
        calc F u u =
            ∑ i : Fin N, ∑ k : Fin N, J i k * (skewEps (ψ i) u * skewEps (ψ k) u) := hskew
          _ = ∑ k : Fin N, ∑ i : Fin N,
              J i k * (skewEps (ψ i) u * skewEps (ψ k) u) := Finset.sum_comm
          _ = ∑ k : Fin N, ∑ i : Fin N, (-J k i) * (skewEps (ψ k) u * skewEps (ψ i) u) := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              have hJt := congrFun (congrFun (hermiteTridiagInv_transpose N) i) k
              simp only [Matrix.transpose_apply, Matrix.neg_apply] at hJt
              have hik : J i k = -J k i := by dsimp only [J] at *; linarith
              rw [hik]; ring
          _ = -F u u := by simp only [neg_mul, Finset.sum_neg_distrib, hskew]
      linarith
    have hdiff : ∀ u : ℝ, HasDerivAt (fun t ↦ F t y - goeHermiteISmooth (m + 1) t y) 0 u :=
      fun u ↦
        ((hder u).sub (hasDerivAt_goeHermiteISmooth_left (m + 1) u y)).congr_deriv (sub_self _)
    have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hdiff u).differentiableAt)
      (fun u ↦ (hdiff u).deriv) x y
    have hdiagI : goeHermiteISmooth (m + 1) y y = 0 := by
      have hsw := goeHermiteISmooth_swap (m + 1) y y; linarith
    have hzero_y : F y y - goeHermiteISmooth (m + 1) y y = 0 := by rw [hanti y, hdiagI, sub_zero]
    linarith [hconst]
  have hS_t_eq : ∀ x y : ℝ, -(∑ i : Fin N, skewEps (ψ i) x * ψstar i y) =
      goeHermiteS (m + 1) y x := fun x y ↦ by
    have hder1 : HasDerivAt (fun t ↦ ∑ i : Fin N, skewEps (ψ i) x * skewEps (ψstar i) t)
        (∑ i : Fin N, skewEps (ψ i) x * ψstar i y) y :=
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        (hasDerivAt_skewEps (hermiteDual_continuous J i)
          (hermiteDual_integrable J i) y).const_mul (skewEps (ψ i) x)
    have hfun : (fun t ↦ ∑ i : Fin N, skewEps (ψ i) x * skewEps (ψstar i) t) =
        fun t ↦ -goeHermiteISmooth (m + 1) t x := funext fun t ↦ by
      rw [hI_eq x t, goeHermiteISmooth_swap]
    rw [hfun] at hder1
    have h2 := (hasDerivAt_goeHermiteISmooth_left (m + 1) y x).neg
    linarith [hder1.unique h2]
  -- Now compose L + R - L ∘ R = K on `twBlockMeasIoc a b`
  let K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦
    h q.1 * blockKernel2 (goeHermiteS (m + 1)) (goeHermiteD (m + 1)) (goeHermiteI (m + 1)) p q
  have hcomp_eq : ∀ p q : ℝ × Fin 2, p.1 ∈ Ioc a b → q.1 ∈ Ioc a b →
      kernelCompSub (twBlockMeasIoc a b) L R p q = K p q := fun ⟨x, c⟩ ⟨y, d⟩ _ _ ↦ by
    rw [kernelCompSub_def, kernelMul_def]
    rcases fin2_cases' c with rfl | rfl
    · have hL0 : ∀ r, L (x, 0) r = 0 := fun _ ↦ by simp [L]
      simp_rw [hL0, zero_mul, integral_zero, zero_add, sub_zero]
      rcases fin2_cases' d with rfl | rfl
      · simp only [K, blockKernel2_zero_zero, R, f, g, ↓reduceIte]
        have : ∑ i : Fin N, ψ i x * (h y * skewEps (ψstar i) y) =
            h y * ∑ i : Fin N, ψ i x * skewEps (ψstar i) y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [this, hS_eq]
      · simp only [K, blockKernel2_zero_one, R, f, g, ↓reduceIte,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
        have : ∑ i : Fin N, ψ i x * (-h y * ψstar i y) =
            h y * -(∑ i : Fin N, ψ i x * ψstar i y) := by
          rw [← Finset.sum_neg_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [this, hD_eq]
    · have h0_int : Integrable (fun z ↦ L (x, 1) (z, 0) * R (z, 0) (y, d))
          (volume.restrict (Ioc a b)) := by
        obtain ⟨Bg, _, hbg⟩ := hg_bd 0
        have hR0 : ∀ z, L (x, 1) (z, 0) * R (z, 0) (y, d) =
            ∑ i : Fin N, -(skewSign (x - z) * h z * ψ i z * g i (y, d)) := fun z ↦ by
          simp only [L, R, f, ↓reduceIte, and_self, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [hR0]
        exact integrable_finsetSum Finset.univ fun i _ ↦
          ((hf_int_z i x).mul_const (g i (y, d))).neg.congr
            (Eventually.of_forall fun z ↦ by dsimp only [Pi.neg_apply])
      have h1_zero : (fun z ↦ L (x, 1) (z, 1) * R (z, 1) (y, d)) = fun _ ↦ 0 :=
        funext fun _ ↦ by simp [L]
      rw [integral_twBlockMeasIoc_eq_add h0_int (by rw [h1_zero]; exact integrable_zero _ _ _),
        h1_zero, integral_zero, add_zero]
      have hLR : ∫ z in Ioc a b, L (x, 1) (z, 0) * R (z, 0) (y, d) =
          -∑ i : Fin N, (∫ z in Ioc a b, skewSign (x - z) * h z * ψ i z) * g i (y, d) := by
        have hpt : (fun z ↦ L (x, 1) (z, 0) * R (z, 0) (y, d)) =
            fun z ↦ -∑ i : Fin N,
              (skewSign (x - z) * h z * ψ i z) * g i (y, d) := funext fun z ↦ by
          simp only [L, R, f, ↓reduceIte, and_self, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hpt, integral_neg, integral_finsetSum Finset.univ fun i _ ↦
          (hf_int_z i x).mul_const (g i (y, d))]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_mul_const _ _
      rw [hLR]
      have hR1 : R (x, 1) (y, d) = (∑ i : Fin N, skewEps (ψ i) x * g i (y, d)) -
          ∑ i : Fin N, (∫ z in Ioc a b, skewSign (x - z) * h z * ψ i z) * g i (y, d) := by
        dsimp only [R, f]
        simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, sub_mul,
          Finset.sum_sub_distrib]
      rw [hR1]
      rcases fin2_cases' d with rfl | rfl
      · simp only [K, blockKernel2_one_zero, goeHermiteI_def, L, ↓reduceIte, and_self]
        have hsm : ∑ i : Fin N, skewEps (ψ i) x * g i (y, 0) =
            h y * goeHermiteISmooth (m + 1) x y := by
          simp only [g, ↓reduceIte]
          have : ∑ i : Fin N, skewEps (ψ i) x * (h y * skewEps (ψstar i) y) =
              h y * ∑ i : Fin N, skewEps (ψ i) x * skewEps (ψstar i) y := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this, hI_eq]
        rw [hsm]; ring
      · simp only [K, blockKernel2_one_one, L, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
          and_false, ↓reduceIte]
        have hst : ∑ i : Fin N, skewEps (ψ i) x * g i (y, 1) =
            h y * goeHermiteS (m + 1) y x := by
          simp only [g, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
          have : ∑ i : Fin N, skewEps (ψ i) x * (-h y * ψstar i y) =
              h y * -(∑ i : Fin N, skewEps (ψ i) x * ψstar i y) := by
            rw [← Finset.sum_neg_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this, hS_t_eq]
        rw [hst]; ring
  -- Bound and dyadic right continuity on `Ioc a b` for `L` and `R`
  choose Bf hBf hbf using hf_bd
  choose Bg hBg hbg using hg_bd
  let CR : ℝ := ∑ i : Fin N, Bf i * Bg i
  let Ctot : ℝ := max CR ((1 / 2 : ℝ) * Ch)
  have hCh : 0 ≤ Ch := le_trans (abs_nonneg _) (hh_bd 0)
  have hCtot : 0 ≤ Ctot := le_max_of_le_right (by positivity)
  have hL_bd : ∀ p q : ℝ × Fin 2, p.1 ∈ Ioc a b → q.1 ∈ Ioc a b → |L p q| ≤ Ctot :=
    fun ⟨x, c⟩ ⟨y, d⟩ _ _ ↦ by
      dsimp only [L]; split_ifs
      · rw [abs_mul, abs_neg]
        have hs : |skewSign (x - y)| ≤ 1 / 2 := by rw [skewSign_def]; split_ifs <;> norm_num
        exact (mul_le_mul (hh_bd y) hs (abs_nonneg _) hCh).trans
          (by rw [mul_comm]; exact le_max_right _ _)
      · rw [abs_zero]; exact hCtot
  have hR_bd : ∀ p q : ℝ × Fin 2, p.1 ∈ Ioc a b → q.1 ∈ Ioc a b → |R p q| ≤ Ctot :=
    fun p q hp hq ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
        (le_max_left CR _))
      rw [abs_mul]; exact mul_le_mul (hbf i p hp) (hbg i q hq) (abs_nonneg _) (hBf i)
  have hL_lim : ∀ c d : Fin 2, ∀ x ∈ Ioc a b, ∀ y ∈ Ioc a b,
      Tendsto (fun n ↦ L (dyadicRightIoc a b n x, c) (dyadicRightIoc a b n y, d))
        atTop (𝓝 (L (x, c) (y, d))) := fun c d x hx y hy ↦ by
    dsimp only [L]
    by_cases hcd : c = 1 ∧ d = 0
    · simp only [hcd, and_self, ↓reduceIte]
      exact ((hh_cont.continuousAt.tendsto.comp (tendsto_dyadicRightIoc hab hy)).neg).mul
        (tendsto_skewSign_dyadicRightIoc hab hx hy)
    · simp only [hcd, ↓reduceIte]; exact tendsto_const_nhds
  have hf_lim : ∀ (i : Fin N) (c : Fin 2), ∀ x ∈ Ioc a b,
      Tendsto (fun n ↦ f i (dyadicRightIoc a b n x, c)) atTop (𝓝 (f i (x, c))) := by
    intro i c x hx
    rcases fin2_cases' c with rfl | rfl
    · simp only [f, ↓reduceIte]
      exact (TauCeti.continuous_hermiteFunction i.val).continuousAt.tendsto.comp
        (tendsto_dyadicRightIoc hab hx)
    · simp only [f, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      have hceps : Tendsto (fun n ↦ skewEps (ψ i) (dyadicRightIoc a b n x))
          atTop (𝓝 (skewEps (ψ i) x)) :=
        (hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction i.val)
          (TauCeti.integrable_hermiteFunction i.val) x).continuousAt.tendsto.comp
          (tendsto_dyadicRightIoc hab hx)
      obtain ⟨Bi, _, hBi⟩ := hψ_bd i
      have hint_lim : Tendsto
          (fun n ↦ ∫ z in Ioc a b, skewSign (dyadicRightIoc a b n x - z) * h z * ψ i z)
          atTop (𝓝 (∫ z in Ioc a b, skewSign (x - z) * h z * ψ i z)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 / 2 : ℝ) * Ch * Bi)
          (fun n ↦ (hf_int_z i _).aestronglyMeasurable) (integrableOn_const (hs := by simp))
          (fun n ↦ ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have hs : |skewSign (dyadicRightIoc a b n x - z)| ≤ 1 / 2 := by
              rw [skewSign_def]; split_ifs <;> norm_num
            exact mul_le_mul (mul_le_mul hs (hh_bd z) (abs_nonneg _) (by norm_num))
              (hBi z) (abs_nonneg _) (by positivity)) ?_
        have hne : ∀ᵐ z ∂(volume.restrict (Ioc a b)), z ≠ x := by
          rw [ae_iff]
          have hsub : {z : ℝ | ¬ z ≠ x} ⊆ ({x} : Set ℝ) := fun z hz ↦ by simpa using hz
          exact measure_mono_null hsub
            (le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans (by simp)))
        filter_upwards [hne] with z hzx
        have hsk : Tendsto (fun n ↦ skewSign (dyadicRightIoc a b n x - z))
            atTop (𝓝 (skewSign (x - z))) := by
          rcases lt_or_gt_of_ne hzx with hzx_lt | hxz_lt
          · have hev : ∀ᶠ n in atTop, z < dyadicRightIoc a b n x :=
              (tendsto_const_nhds).eventually_lt (tendsto_dyadicRightIoc hab hx) hzx_lt
            exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by
              dsimp only
              rw [skewSign_def, skewSign_def, ite_eq_left (sub_pos.mpr hzx_lt),
                ite_eq_left (sub_pos.mpr hn)])
          · have hev : ∀ᶠ n in atTop, dyadicRightIoc a b n x < z :=
              (tendsto_dyadicRightIoc hab hx).eventually_lt tendsto_const_nhds hxz_lt
            exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by
              dsimp only
              rw [skewSign_def, skewSign_def,
                ite_eq_right (not_lt.mpr (sub_lt_zero.mpr hxz_lt).le),
                ite_eq_left (sub_lt_zero.mpr hxz_lt),
                ite_eq_right (not_lt.mpr (sub_lt_zero.mpr hn).le),
                ite_eq_left (sub_lt_zero.mpr hn)])
        exact (hsk.mul_const (h z)).mul_const (ψ i z)
      exact hceps.sub hint_lim
  have hg_lim : ∀ (i : Fin N) (d : Fin 2), ∀ y ∈ Ioc a b,
      Tendsto (fun n ↦ g i (dyadicRightIoc a b n y, d)) atTop (𝓝 (g i (y, d))) := by
    intro i d y hy
    rcases fin2_cases' d with rfl | rfl
    · simp only [g, ↓reduceIte]
      have h1 := hh_cont.continuousAt.tendsto.comp (tendsto_dyadicRightIoc hab hy)
      have h2 := (hasDerivAt_skewEps (hermiteDual_continuous J i)
        (hermiteDual_integrable J i) y).continuousAt.tendsto.comp (tendsto_dyadicRightIoc hab hy)
      exact h1.mul h2
    · simp only [g, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      have h1 := (hh_cont.continuousAt.tendsto.comp (tendsto_dyadicRightIoc hab hy)).neg
      have h2 := (hermiteDual_continuous J i).continuousAt.tendsto.comp
        (tendsto_dyadicRightIoc hab hy)
      exact h1.mul h2
  have hR_lim : ∀ c d : Fin 2, ∀ x ∈ Ioc a b, ∀ y ∈ Ioc a b,
      Tendsto (fun n ↦ R (dyadicRightIoc a b n x, c) (dyadicRightIoc a b n y, d))
        atTop (𝓝 (R (x, c) (y, d))) := by
    intro c d x hx y hy
    have hsum : ∀ s : Finset (Fin N),
        Tendsto (fun n ↦ ∑ i ∈ s, f i (dyadicRightIoc a b n x, c) *
          g i (dyadicRightIoc a b n y, d)) atTop
          (𝓝 (∑ i ∈ s, f i (x, c) * g i (y, d))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | @insert i s hi ih =>
        simpa only [Finset.sum_insert hi] using
          ((hf_lim i c x hx).mul (hg_lim i d y hy)).add ih
    exact hsum Finset.univ
  have hcomp_det :
      measureFredholmDet (twBlockMeasIoc a b) (kernelCompSub (twBlockMeasIoc a b) L R) =
      measureFredholmDet (twBlockMeasIoc a b) K :=
    measureFredholmDet_congr_Ioc hcomp_eq
  have hL_det : measureFredholmDet (twBlockMeasIoc a b) L = 1 :=
    measureFredholmDet_strictLower_Ioc fun p q hpq ↦ by
      dsimp only [L]; rw [ite_eq_right]; rintro ⟨h1, h0⟩; rcases hpq with h | h <;> simp_all
  calc J.det * A_w.det
      = measureFredholmDet (twBlockMeasIoc a b) R := hdet_eq
    _ = 1 * measureFredholmDet (twBlockMeasIoc a b) R := (one_mul _).symm
    _ = measureFredholmDet (twBlockMeasIoc a b) L * measureFredholmDet (twBlockMeasIoc a b) R := by
        rw [hL_det]
    _ = measureFredholmDet (twBlockMeasIoc a b) (kernelCompSub (twBlockMeasIoc a b) L R) :=
        (measureFredholmDet_kernelCompSub_Ioc hab hCtot hL_bd hR_bd hL_lim hR_lim).symm
    _ = measureFredholmDet (twBlockMeasIoc a b) K := hcomp_det

end ProbabilityTheory
