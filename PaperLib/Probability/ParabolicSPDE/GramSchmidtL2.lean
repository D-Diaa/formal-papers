module

public import PaperLib.Probability.ParabolicSPDE.CylindricalLevy

/-!
# Pointwise $\ell^2(\mathbb{N})$ Gram–Schmidt Algebra and Predictability

This module establishes the elementary pointwise $\ell^2(\mathbb{N})$ Gram–Schmidt
orthonormalization and orthogonal-complement Parseval algebra used to construct the
representing cylindrical Brownian motion in `GramSchmidtRep`:

1. Elementary $\ell^2(\mathbb{N})$ Cauchy–Schwarz, summability, and predictable signed-series
   closure (`isStronglyPredictable_tsum_of_abs_summable`).
2. Pointwise Gram–Schmidt definitions (`gsOrtho`, `gsVec`, `gsNormSq`, `gsScale`, `gsComp`)
   and algebraic identities:
   - Orthonormality (`gsOrtho_orthonormal`),
   - Finite-span reproduction (`gsOrtho_span_reproduce`),
   - Bessel identity & inequality (`gsOrtho_bessel_finset`, `gsOrtho_bessel_summable`),
   - Master Parseval identity (`gsOrtho_parseval_comp`),
   - Closure reproduction (`gsOrtho_closure_reproduce`).
3. Strong predictability and post-horizon vanishing of `gsOrtho`, `gsVec`, `gsNormSq`,
   `gsScale`, and `gsComp` (`gsOrtho_isStronglyPredictable`, `gsComp_isStronglyPredictable`).
4. Pullback of strong predictability along filtration-compatible maps
   (`IsStronglyPredictable.comp_filtration`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section L2Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- If `a` and `b` are square-summable, then `|a k * b k|` is summable. -/
theorem summable_abs_mul_of_sq {a b : ℕ → ℝ}
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2) :
    Summable fun k ↦ |a k * b k| := by
  refine Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) (fun k ↦ ?_) ((ha.add hb).div_const 2)
  rw [abs_mul]
  nlinarith [sq_nonneg (|a k| - |b k|), sq_abs (a k), sq_abs (b k)]

/-- If `a` and `b` are square-summable, then `a k * b k` is summable. -/
theorem summable_mul_of_sq {a b : ℕ → ℝ}
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2) :
    Summable fun k ↦ a k * b k :=
  (summable_abs_mul_of_sq ha hb).of_abs

/-- Elementary Cauchy–Schwarz inequality for `ℓ²(ℕ)` sequences. -/
theorem tsum_mul_sq_le {a b : ℕ → ℝ}
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2) :
    (∑' k, a k * b k) ^ 2 ≤ (∑' k, a k ^ 2) * (∑' k, b k ^ 2) := by
  have hab : Summable fun k ↦ a k * b k := summable_mul_of_sq ha hb
  have hB_nn : 0 ≤ ∑' k, b k ^ 2 := tsum_nonneg fun k ↦ sq_nonneg _
  by_cases hB0 : ∑' k, b k ^ 2 = 0
  · have hb0 : ∀ k, b k = 0 := fun k ↦ by
      have hle : b k ^ 2 ≤ ∑' j, b j ^ 2 := hb.le_tsum k fun _ _ ↦ sq_nonneg _
      have hsq : b k ^ 2 = 0 := le_antisymm (hB0 ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    simp [hb0]
  · have hBpos : 0 < ∑' k, b k ^ 2 := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    set A := ∑' k, a k ^ 2
    set B := ∑' k, b k ^ 2
    set C := ∑' k, a k * b k
    let t : ℝ := -C / B
    have hsum_comb : Summable fun k ↦ (a k + t * b k) ^ 2 := by
      have heq : (fun k ↦ (a k + t * b k) ^ 2) =
          fun k ↦ a k ^ 2 + (2 * t) * (a k * b k) + t ^ 2 * b k ^ 2 := by ext k; ring
      rw [heq]
      exact (ha.add (hab.mul_left _)).add (hb.mul_left _)
    have hnn : 0 ≤ ∑' k, (a k + t * b k) ^ 2 := tsum_nonneg fun k ↦ sq_nonneg _
    have hexp : ∑' k, (a k + t * b k) ^ 2 = A + 2 * t * C + t ^ 2 * B := by
      have heq : (fun k ↦ (a k + t * b k) ^ 2) =
          fun k ↦ a k ^ 2 + (2 * t) * (a k * b k) + t ^ 2 * b k ^ 2 := by ext k; ring
      rw [heq, Summable.tsum_add (ha.add (hab.mul_left _)) (hb.mul_left _),
        Summable.tsum_add ha (hab.mul_left _), tsum_mul_left, tsum_mul_left]
    rw [hexp] at hnn
    have hcalc : A + 2 * t * C + t ^ 2 * B = (A * B - C ^ 2) / B := by
      dsimp only [t]; field_simp [hBpos.ne']; ring
    rw [hcalc] at hnn
    have hnum : 0 ≤ A * B - C ^ 2 := by
      have := mul_nonneg hnn hBpos.le
      rwa [div_mul_cancel₀ _ hBpos.ne'] at this
    linarith

/-- Square-root form of Cauchy–Schwarz for `∑' k, |a k * b k|`. -/
theorem tsum_abs_mul_le_sqrt {a b : ℕ → ℝ}
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2) :
    ∑' k, |a k * b k| ≤ Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2) := by
  have ha' : Summable fun k ↦ |a k| ^ 2 := by simpa only [sq_abs] using ha
  have hb' : Summable fun k ↦ |b k| ^ 2 := by simpa only [sq_abs] using hb
  have hcs := tsum_mul_sq_le ha' hb'
  simp_rw [sq_abs, ← abs_mul] at hcs
  rw [← Real.sqrt_mul (tsum_nonneg fun k ↦ sq_nonneg (a k))]
  exact Real.le_sqrt_of_sq_le hcs

/-- If `a` and `b` are square-summable, then `a + b` is square-summable. -/
theorem summable_add_sq {a b : ℕ → ℝ}
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2) :
    Summable fun k ↦ (a k + b k) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_) ((ha.add hb).mul_left 2)
  nlinarith [sq_nonneg (a k - b k)]

/-- If `a` and `b` are square-summable, then `a - b` is square-summable. -/
theorem summable_sub_sq {a b : ℕ → ℝ}
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2) :
    Summable fun k ↦ (a k - b k) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_) ((ha.add hb).mul_left 2)
  nlinarith [sq_nonneg (a k + b k)]

/-- Finite sums of square-summable sequences remain square-summable. -/
theorem summable_finset_sum_sq {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Summable fun k ↦ f i k ^ 2) :
    Summable fun k ↦ (∑ i ∈ s, f i k) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [summable_zero]
  | insert a s ha ih =>
    have hhead : Summable fun k ↦ f a k ^ 2 := hf a (Finset.mem_insert_self a s)
    have htail : Summable fun k ↦ (∑ i ∈ s, f i k) ^ 2 :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun k ↦ (∑ i ∈ insert a s, f i k) ^ 2) =
        fun k ↦ (f a k + ∑ i ∈ s, f i k) ^ 2 := by
      ext k; rw [Finset.sum_insert ha]
    rw [heq]
    exact summable_add_sq hhead htail

/-- A pointwise absolutely summable series of strongly predictable real processes is strongly
predictable. -/
theorem isStronglyPredictable_tsum_of_abs_summable {ℱ : Filtration ℝ≥0 mΩ}
    {f : ℕ → ℝ≥0 → Ω → ℝ} (hf_sp : ∀ k, IsStronglyPredictable ℱ (f k))
    (hf_sum : ∀ s ω, Summable fun k ↦ |f k s ω|) :
    IsStronglyPredictable ℱ (fun s ω ↦ ∑' k, f k s ω) := by
  let fp : ℕ → ℝ≥0 → Ω → ℝ := fun k s ω ↦ (f k s ω + |f k s ω|) / 2
  let fn : ℕ → ℝ≥0 → Ω → ℝ := fun k s ω ↦ (|f k s ω| - f k s ω) / 2
  have hfp_sp (k : ℕ) : IsStronglyPredictable ℱ (fp k) := by
    have hm : StronglyMeasurable[ℱ.predictable] (Function.uncurry (f k)) := hf_sp k
    change StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ (Function.uncurry (f k) p + ‖Function.uncurry (f k) p‖) / 2)
    exact (hm.add hm.norm).div stronglyMeasurable_const
  have hfn_sp (k : ℕ) : IsStronglyPredictable ℱ (fn k) := by
    have hm : StronglyMeasurable[ℱ.predictable] (Function.uncurry (f k)) := hf_sp k
    change StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ (‖Function.uncurry (f k) p‖ - Function.uncurry (f k) p) / 2)
    exact (hm.norm.sub hm).div stronglyMeasurable_const
  have hfp_nn (k : ℕ) (s : ℝ≥0) (ω : Ω) : 0 ≤ fp k s ω := by
    dsimp only [fp]; linarith [neg_abs_le (f k s ω)]
  have hfn_nn (k : ℕ) (s : ℝ≥0) (ω : Ω) : 0 ≤ fn k s ω := by
    dsimp only [fn]; linarith [le_abs_self (f k s ω)]
  have hsp_pos : IsStronglyPredictable ℱ (fun s ω ↦ ∑' k, fp k s ω) :=
    isStronglyPredictable_tsum_nonneg hfp_sp hfp_nn
  have hsp_neg : IsStronglyPredictable ℱ (fun s ω ↦ ∑' k, fn k s ω) :=
    isStronglyPredictable_tsum_nonneg hfn_sp hfn_nn
  have heq : (fun s ω ↦ ∑' k, f k s ω) =
      fun s ω ↦ (∑' k, fp k s ω) - (∑' k, fn k s ω) := by
    ext s ω
    have hsp : Summable fun k ↦ fp k s ω :=
      Summable.of_nonneg_of_le (fun k ↦ hfp_nn k s ω)
        (fun k ↦ by dsimp only [fp]; linarith [le_abs_self (f k s ω)]) (hf_sum s ω)
    have hsn : Summable fun k ↦ fn k s ω :=
      Summable.of_nonneg_of_le (fun k ↦ hfn_nn k s ω)
        (fun k ↦ by dsimp only [fn]; linarith [neg_abs_le (f k s ω)]) (hf_sum s ω)
    rw [← Summable.tsum_sub hsp hsn]
    refine tsum_congr fun k ↦ ?_
    dsimp only [fp, fn]; ring
  rw [heq]
  exact hsp_pos.sub hsp_neg

/-- Pointwise `ℓ²`-inner product of two strongly predictable square-summable families is
strongly predictable. -/
theorem isStronglyPredictable_tsum_mul_of_sq {ℱ : Filtration ℝ≥0 mΩ}
    {a b : ℝ≥0 → Ω → ℕ → ℝ}
    (ha_sp : ∀ k, IsStronglyPredictable ℱ (fun s ω ↦ a s ω k))
    (hb_sp : ∀ k, IsStronglyPredictable ℱ (fun s ω ↦ b s ω k))
    (ha_sq : ∀ s ω, Summable fun k ↦ a s ω k ^ 2)
    (hb_sq : ∀ s ω, Summable fun k ↦ b s ω k ^ 2) :
    IsStronglyPredictable ℱ (fun s ω ↦ ∑' k, a s ω k * b s ω k) :=
  isStronglyPredictable_tsum_of_abs_summable
    (fun k ↦ (ha_sp k).mul (hb_sp k))
    (fun s ω ↦ summable_abs_mul_of_sq (ha_sq s ω) (hb_sq s ω))

/-- Pulling back a strongly predictable process along a filtration-compatible map preserves
strong predictability. -/
theorem IsStronglyPredictable.comp_filtration {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'} {π : Ω' → Ω}
    (hπ : ∀ t : ℝ≥0, (ℱ t).comap π ≤ ℱ' t)
    {f : ℝ≥0 → Ω → ℝ} (hf : IsStronglyPredictable ℱ f) :
    IsStronglyPredictable ℱ' (fun s ω' ↦ f s (π ω')) := by
  have hmap : @Measurable (ℝ≥0 × Ω') (ℝ≥0 × Ω) ℱ'.predictable ℱ.predictable
      (Prod.map id π) := by
    rw [ℱ.predictable_eq_generateFrom_elementarySets]
    refine @measurable_generateFrom _ _ ℱ'.predictable _ _ ?_
    intro u hu
    rcases (ℱ.mem_elementarySets_iff).mp hu with ⟨A, hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩
    · have hpre : Prod.map id π ⁻¹' ({(⊥ : ℝ≥0)} ×ˢ A) =
          {(⊥ : ℝ≥0)} ×ˢ (π ⁻¹' A) := by
        ext ⟨r, ω'⟩; simp
      rw [hpre]
      exact measurableSet_predictable_singleton_bot_prod (hπ 0 _ ⟨A, hA, rfl⟩)
    · have hpre : Prod.map id π ⁻¹' (Set.Ioc s t ×ˢ A) = Set.Ioc s t ×ˢ (π ⁻¹' A) := by
        ext ⟨r, ω'⟩; simp
      rw [hpre]
      exact measurableSet_predictable_Ioc_prod s t (hπ s _ ⟨A, hA, rfl⟩)
  exact hf.comp_measurable hmap

end L2Helpers

section PointwiseGramSchmidt

/-- Pointwise Gram–Schmidt orthonormalized sequence `u_n ∈ ℓ²(ℕ)` extracted from
`v : ℕ → ℕ → ℝ`. Zero vectors are returned whenever the residual has zero norm. -/
def gsOrtho (v : ℕ → ℕ → ℝ) (n : ℕ) : ℕ → ℝ :=
  let w : ℕ → ℝ := fun k ↦
    v n k - ∑ m : Fin n, (∑' j, v n j * gsOrtho v m.1 j) * gsOrtho v m.1 k
  let d : ℝ := ∑' k, w k ^ 2
  if 0 < d then fun k ↦ (Real.sqrt d)⁻¹ * w k else 0
termination_by n
decreasing_by all_goals exact m.isLt

/-- The `n`-th orthogonalized Gram–Schmidt residual vector before normalization. -/
def gsVec (v : ℕ → ℕ → ℝ) (n : ℕ) (k : ℕ) : ℝ :=
  v n k - ∑ m : Fin n, (∑' j, v n j * gsOrtho v m.1 j) * gsOrtho v m.1 k

/-- Squared `ℓ²`-norm of the `n`-th Gram–Schmidt residual. -/
def gsNormSq (v : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' k, gsVec v n k ^ 2

/-- Normalization factor `d^{-1/2} 1_{d > 0}` at step `n` of Gram–Schmidt. -/
def gsScale (v : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  if 0 < gsNormSq v n then (Real.sqrt (gsNormSq v n))⁻¹ else 0

/-- Orthogonal complement matrix `Q_{j, l} = δ_{j, l} - ∑' m, u_m(j) u_m(l)`. -/
def gsComp (v : ℕ → ℕ → ℝ) (j l : ℕ) : ℝ :=
  (if j = l then 1 else 0) - ∑' m, gsOrtho v m j * gsOrtho v m l

/-- Definitional formula for `gsVec`. -/
theorem gsVec_def (v : ℕ → ℕ → ℝ) (n k : ℕ) :
    gsVec v n k = v n k - ∑ m : Fin n, (∑' j, v n j * gsOrtho v m.1 j) * gsOrtho v m.1 k := rfl

/-- Definitional formula for `gsScale`. -/
theorem gsScale_def (v : ℕ → ℕ → ℝ) (n : ℕ) :
    gsScale v n = if 0 < gsNormSq v n then (Real.sqrt (gsNormSq v n))⁻¹ else 0 := rfl

/-- At step `0`, the Gram–Schmidt residual coincides with `v 0`. -/
@[simp] theorem gsVec_zero (v : ℕ → ℕ → ℝ) (k : ℕ) : gsVec v 0 k = v 0 k := by
  simp [gsVec]

/-- Unfolded formula expressing `gsOrtho` in terms of `gsScale` and `gsVec`. -/
theorem gsOrtho_eq (v : ℕ → ℕ → ℝ) (n k : ℕ) :
    gsOrtho v n k = gsScale v n * gsVec v n k := by
  rw [gsOrtho]
  change (if 0 < gsNormSq v n then
      fun k ↦ (Real.sqrt (gsNormSq v n))⁻¹ * gsVec v n k else 0) k =
    gsScale v n * gsVec v n k
  dsimp only [gsScale]
  split_ifs <;> simp

/-- `gsNormSq v n` is always nonnegative. -/
theorem gsNormSq_nonneg (v : ℕ → ℕ → ℝ) (n : ℕ) : 0 ≤ gsNormSq v n :=
  tsum_nonneg fun _ ↦ sq_nonneg _

/-- If `gsNormSq v n ≤ 0`, then `gsOrtho v n k = 0`. -/
theorem gsOrtho_eq_zero_of_not_pos (v : ℕ → ℕ → ℝ) {n : ℕ}
    (hd : ¬ 0 < gsNormSq v n) (k : ℕ) :
    gsOrtho v n k = 0 := by
  rw [gsOrtho_eq]; simp [gsScale, hd]

/-- Both `gsVec v n` and `gsOrtho v n` are square-summable when every `v m` is. -/
theorem gsOrtho_summable_sq_and_vec {v : ℕ → ℕ → ℝ}
    (hv : ∀ n, Summable fun k ↦ v n k ^ 2) :
    ∀ n, (Summable fun k ↦ gsVec v n k ^ 2) ∧ (Summable fun k ↦ gsOrtho v n k ^ 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hvec : Summable fun k ↦ gsVec v n k ^ 2 := by
      refine summable_sub_sq (hv n) (summable_finset_sum_sq Finset.univ fun m _ ↦ ?_)
      have hsq := (ih m.1 m.2).2.mul_left ((∑' j, v n j * gsOrtho v m.1 j) ^ 2)
      refine hsq.congr fun k ↦ ?_; ring
    have hortho : Summable fun k ↦ gsOrtho v n k ^ 2 := by
      have hsq := hvec.mul_left (gsScale v n ^ 2)
      refine hsq.congr fun k ↦ ?_; rw [gsOrtho_eq]; ring
    exact ⟨hvec, hortho⟩

/-- Square-summability of `gsVec v n`. -/
theorem gsVec_summable_sq {v : ℕ → ℕ → ℝ}
    (hv : ∀ n, Summable fun k ↦ v n k ^ 2) (n : ℕ) :
    Summable fun k ↦ gsVec v n k ^ 2 :=
  (gsOrtho_summable_sq_and_vec hv n).1

/-- Square-summability of `gsOrtho v n`. -/
theorem gsOrtho_summable_sq {v : ℕ → ℕ → ℝ}
    (hv : ∀ n, Summable fun k ↦ v n k ^ 2) (n : ℕ) :
    Summable fun k ↦ gsOrtho v n k ^ 2 :=
  (gsOrtho_summable_sq_and_vec hv n).2

/-- If `¬ 0 < gsNormSq v n`, then the residual vector `gsVec v n` is identically zero. -/
theorem gsVec_eq_zero_of_not_pos {v : ℕ → ℕ → ℝ}
    (hv : ∀ n, Summable fun k ↦ v n k ^ 2)
    {n : ℕ} (hd : ¬ 0 < gsNormSq v n) (k : ℕ) : gsVec v n k = 0 := by
  have h0 : gsNormSq v n = 0 := le_antisymm (le_of_not_gt hd) (gsNormSq_nonneg v n)
  have hle : gsVec v n k ^ 2 ≤ gsNormSq v n :=
    (gsVec_summable_sq hv n).le_tsum k fun _ _ ↦ sq_nonneg _
  have hsq : gsVec v n k ^ 2 = 0 := le_antisymm (h0 ▸ hle) (sq_nonneg _)
  exact sq_eq_zero_iff.mp hsq

/-- Pairwise orthonormality of the Gram–Schmidt family `gsOrtho v`. -/
theorem gsOrtho_orthonormal {v : ℕ → ℕ → ℝ} (hv : ∀ n, Summable fun k ↦ v n k ^ 2) :
    ∀ m n, ∑' k, gsOrtho v m k * gsOrtho v n k =
      if m = n ∧ 0 < gsNormSq v n then 1 else 0 := by
  have hle : ∀ n m, m ≤ n →
      ∑' k, gsOrtho v m k * gsOrtho v n k = if m = n ∧ 0 < gsNormSq v n then 1 else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m hmn
      rcases lt_or_eq_of_le hmn with hlt | rfl
      · have hne : m ≠ n := hlt.ne
        simp only [hne, false_and, ↓reduceIte]
        by_cases hdm : 0 < gsNormSq v m
        · have hvec_orth : ∑' k, gsVec v n k * gsOrtho v m k = 0 := by
            have hterm (p : Fin n) :
                Summable fun k ↦
                  ((∑' j, v n j * gsOrtho v p.1 j) * gsOrtho v p.1 k) * gsOrtho v m k := by
              have h := (summable_mul_of_sq (gsOrtho_summable_sq hv p.1)
                (gsOrtho_summable_sq hv m)).mul_left (∑' j, v n j * gsOrtho v p.1 j)
              refine h.congr fun k ↦ ?_; ring
            have hsum_all : Summable fun k ↦
                (∑ p : Fin n, (∑' j, v n j * gsOrtho v p.1 j) * gsOrtho v p.1 k) *
                  gsOrtho v m k := by
              have h := summable_sum (s := (Finset.univ : Finset (Fin n))) fun p _ ↦ hterm p
              refine h.congr fun k ↦ ?_; rw [Finset.sum_mul]
            have hsplit : (fun k ↦ gsVec v n k * gsOrtho v m k) =
                fun k ↦ v n k * gsOrtho v m k -
                  (∑ p : Fin n, (∑' j, v n j * gsOrtho v p.1 j) * gsOrtho v p.1 k) *
                    gsOrtho v m k := by
              ext k; dsimp only [gsVec]; ring
            rw [hsplit, Summable.tsum_sub
              (summable_mul_of_sq (hv n) (gsOrtho_summable_sq hv m)) hsum_all]
            have hswap : (∑' k, (∑ p : Fin n,
                (∑' j, v n j * gsOrtho v p.1 j) * gsOrtho v p.1 k) * gsOrtho v m k) =
                ∑ p : Fin n, (∑' j, v n j * gsOrtho v p.1 j) *
                  (∑' k, gsOrtho v p.1 k * gsOrtho v m k) := by
              have h1 : (fun k ↦ (∑ p : Fin n,
                    (∑' j, v n j * gsOrtho v p.1 j) * gsOrtho v p.1 k) * gsOrtho v m k) =
                  fun k ↦ ∑ p : Fin n,
                    ((∑' j, v n j * gsOrtho v p.1 j) * gsOrtho v p.1 k) * gsOrtho v m k := by
                ext k; rw [Finset.sum_mul]
              rw [h1, Summable.tsum_finsetSum fun p _ ↦ hterm p]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              have h2 : (fun k ↦
                    ((∑' j, v n j * gsOrtho v p.1 j) * gsOrtho v p.1 k) * gsOrtho v m k) =
                  fun k ↦ (∑' j, v n j * gsOrtho v p.1 j) *
                    (gsOrtho v p.1 k * gsOrtho v m k) := by ext k; ring
              rw [h2, tsum_mul_left]
            rw [hswap]
            have hpair (p : Fin n) : ∑' k, gsOrtho v p.1 k * gsOrtho v m k =
                if p = ⟨m, hlt⟩ then 1 else 0 := by
              by_cases hpm : p.1 ≤ m
              · have h := ih m hlt p.1 hpm
                by_cases heq : p.1 = m
                · have hp : p = ⟨m, hlt⟩ := Fin.ext heq
                  simpa [hp, heq, hdm] using h
                · have hp : p ≠ ⟨m, hlt⟩ := fun h' ↦ heq (congrArg Fin.val h')
                  simpa [hp, heq] using h
              · have hmp : m ≤ p.1 := le_of_not_ge hpm
                have h := ih p.1 p.2 m hmp
                have hne' : m ≠ p.1 := (lt_of_not_ge hpm).ne
                have hp : p ≠ ⟨m, hlt⟩ := fun h' ↦ hne' (congrArg Fin.val h').symm
                have hcomm : (∑' k, gsOrtho v p.1 k * gsOrtho v m k) =
                    ∑' k, gsOrtho v m k * gsOrtho v p.1 k := tsum_congr fun k ↦ mul_comm _ _
                rw [hcomm, h]; simp [hne', hp]
            simp only [hpair, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, sub_self]
          have hfact : (fun k ↦ gsOrtho v m k * gsOrtho v n k) =
              fun k ↦ gsScale v n * (gsVec v n k * gsOrtho v m k) := by
            ext k; rw [gsOrtho_eq v n k]; ring
          rw [hfact, tsum_mul_left, hvec_orth, mul_zero]
        · simp [gsOrtho_eq_zero_of_not_pos v hdm]
      · simp only [true_and]
        have hfact : (fun k ↦ gsOrtho v m k * gsOrtho v m k) =
            fun k ↦ gsScale v m ^ 2 * gsVec v m k ^ 2 := by
          ext k; rw [gsOrtho_eq]; ring
        rw [hfact, tsum_mul_left]
        change gsScale v m ^ 2 * gsNormSq v m = if 0 < gsNormSq v m then 1 else 0
        dsimp only [gsScale]
        split_ifs with hd
        · rw [inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']
        · simp
  intro m n
  rcases le_total m n with hmn | hnm
  · exact hle n m hmn
  · rw [show (∑' k, gsOrtho v m k * gsOrtho v n k) = ∑' k, gsOrtho v n k * gsOrtho v m k from
      tsum_congr fun k ↦ mul_comm _ _, hle m n hnm]
    by_cases h : m = n
    · subst h; rfl
    · simp [h, Ne.symm h]

/-- Each original vector `v n` lies in the finite span of `gsOrtho v 0, …, gsOrtho v n`. -/
theorem gsOrtho_span_reproduce {v : ℕ → ℕ → ℝ} (hv : ∀ n, Summable fun k ↦ v n k ^ 2)
    (n k : ℕ) :
    v n k = ∑ m ∈ range (n + 1), (∑' j, v n j * gsOrtho v m j) * gsOrtho v m k := by
  have hsum_fin : ∑ m : Fin n, (∑' j, v n j * gsOrtho v m.1 j) * gsOrtho v m.1 k =
      ∑ m ∈ range n, (∑' j, v n j * gsOrtho v m j) * gsOrtho v m k :=
    Fin.sum_univ_eq_sum_range (fun m ↦ (∑' j, v n j * gsOrtho v m j) * gsOrtho v m k) n
  have htop : gsVec v n k = (∑' j, v n j * gsOrtho v n j) * gsOrtho v n k := by
    by_cases hd : 0 < gsNormSq v n
    · have hinner : ∑' j, v n j * gsOrtho v n j = Real.sqrt (gsNormSq v n) := by
        have hdecomp : ∀ j, v n j =
            gsVec v n j + ∑ m : Fin n, (∑' l, v n l * gsOrtho v m.1 l) * gsOrtho v m.1 j :=
          fun j ↦ by dsimp only [gsVec]; ring
        have hterm (m : Fin n) :
            Summable fun j ↦
              ((∑' l, v n l * gsOrtho v m.1 l) * gsOrtho v m.1 j) * gsOrtho v n j := by
          have h := (summable_mul_of_sq (gsOrtho_summable_sq hv m.1)
            (gsOrtho_summable_sq hv n)).mul_left (∑' l, v n l * gsOrtho v m.1 l)
          refine h.congr fun j ↦ ?_; ring
        have hsum_all : Summable fun j ↦
            (∑ m : Fin n, (∑' l, v n l * gsOrtho v m.1 l) * gsOrtho v m.1 j) *
              gsOrtho v n j := by
          have h := summable_sum (s := (Finset.univ : Finset (Fin n))) fun m _ ↦ hterm m
          refine h.congr fun j ↦ ?_; rw [Finset.sum_mul]
        have hmul : (fun j ↦ v n j * gsOrtho v n j) =
            fun j ↦ gsVec v n j * gsOrtho v n j +
              (∑ m : Fin n, (∑' l, v n l * gsOrtho v m.1 l) * gsOrtho v m.1 j) *
                gsOrtho v n j := by
          ext j; rw [hdecomp j]; ring
        rw [hmul, Summable.tsum_add
          (summable_mul_of_sq (gsVec_summable_sq hv n) (gsOrtho_summable_sq hv n)) hsum_all]
        have hzero : (∑' j, (∑ m : Fin n,
            (∑' l, v n l * gsOrtho v m.1 l) * gsOrtho v m.1 j) * gsOrtho v n j) = 0 := by
          have h1 : (fun j ↦ (∑ m : Fin n,
                (∑' l, v n l * gsOrtho v m.1 l) * gsOrtho v m.1 j) * gsOrtho v n j) =
              fun j ↦ ∑ m : Fin n,
                ((∑' l, v n l * gsOrtho v m.1 l) * gsOrtho v m.1 j) * gsOrtho v n j := by
            ext j; rw [Finset.sum_mul]
          rw [h1, Summable.tsum_finsetSum fun m _ ↦ hterm m]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          have h2 : (fun j ↦
                ((∑' l, v n l * gsOrtho v m.1 l) * gsOrtho v m.1 j) * gsOrtho v n j) =
              fun j ↦ (∑' l, v n l * gsOrtho v m.1 l) * (gsOrtho v m.1 j * gsOrtho v n j) := by
            ext j; ring
          rw [h2, tsum_mul_left, gsOrtho_orthonormal hv m.1 n]
          simp [m.2.ne]
        rw [hzero, add_zero]
        have hdiag : (fun j ↦ gsVec v n j * gsOrtho v n j) =
            fun j ↦ (Real.sqrt (gsNormSq v n))⁻¹ * gsVec v n j ^ 2 := by
          ext j; rw [gsOrtho_eq]; simp [gsScale, hd]; ring
        rw [hdiag, tsum_mul_left]
        change (Real.sqrt (gsNormSq v n))⁻¹ * gsNormSq v n = Real.sqrt (gsNormSq v n)
        have hsqrt_pos : 0 < Real.sqrt (gsNormSq v n) := Real.sqrt_pos.mpr hd
        field_simp [hsqrt_pos.ne']
        exact (Real.sq_sqrt hd.le).symm
      rw [hinner, gsOrtho_eq]; simp only [gsScale, hd, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hd).ne', one_mul]
    · rw [gsVec_eq_zero_of_not_pos hv hd k, gsOrtho_eq_zero_of_not_pos v hd k, mul_zero]
  rw [Finset.sum_range_succ, ← hsum_fin, ← htop]
  dsimp only [gsVec]; ring

/-- Exact finite-rank Bessel identity for any `y ∈ ℓ²(ℕ)`. -/
theorem gsOrtho_bessel_finset {v : ℕ → ℕ → ℝ} (hv : ∀ n, Summable fun k ↦ v n k ^ 2)
    {y : ℕ → ℝ} (hy : Summable fun k ↦ y k ^ 2) (N : ℕ) :
    ∑' k, (y k - ∑ m ∈ range N, (∑' j, y j * gsOrtho v m j) * gsOrtho v m k) ^ 2 =
      (∑' k, y k ^ 2) - ∑ m ∈ range N, (∑' j, y j * gsOrtho v m j) ^ 2 := by
  let c : ℕ → ℝ := fun m ↦ ∑' j, y j * gsOrtho v m j
  let p : ℕ → ℝ := fun k ↦ ∑ m ∈ range N, c m * gsOrtho v m k
  have hp_sq : Summable fun k ↦ p k ^ 2 :=
    summable_finset_sum_sq (range N) fun m _ ↦
      ((gsOrtho_summable_sq hv m).mul_left (c m ^ 2)).congr fun k ↦ by ring
  have hyp : Summable fun k ↦ y k * p k := summable_mul_of_sq hy hp_sq
  have hexp : (fun k ↦ (y k - p k) ^ 2) = fun k ↦ y k ^ 2 - 2 * (y k * p k) + p k ^ 2 := by
    ext k; ring
  have htsum_exp : (∑' k, (y k - p k) ^ 2) =
      (∑' k, y k ^ 2) - 2 * (∑' k, y k * p k) + (∑' k, p k ^ 2) := by
    rw [hexp, Summable.tsum_add (hy.sub (hyp.mul_left 2)) hp_sq,
      Summable.tsum_sub hy (hyp.mul_left 2), tsum_mul_left]
  rw [htsum_exp]
  have hcross : ∑' k, y k * p k = ∑ m ∈ range N, c m ^ 2 := by
    have hterm (m : ℕ) : Summable fun k ↦ c m * (y k * gsOrtho v m k) :=
      (summable_mul_of_sq hy (gsOrtho_summable_sq hv m)).mul_left (c m)
    have h1 : (fun k ↦ y k * p k) = fun k ↦ ∑ m ∈ range N, c m * (y k * gsOrtho v m k) := by
      ext k; dsimp only [p]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h1, Summable.tsum_finsetSum fun m _ ↦ hterm m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [tsum_mul_left]; dsimp only [c]; ring
  have hnorm : ∑' k, p k ^ 2 = ∑ m ∈ range N, c m ^ 2 := by
    have hterm2 (m l : ℕ) : Summable fun k ↦ (c m * c l) * (gsOrtho v m k * gsOrtho v l k) :=
      (summable_mul_of_sq (gsOrtho_summable_sq hv m) (gsOrtho_summable_sq hv l)).mul_left _
    have h1 : (fun k ↦ p k ^ 2) = fun k ↦
        ∑ m ∈ range N, ∑ l ∈ range N, (c m * c l) * (gsOrtho v m k * gsOrtho v l k) := by
      ext k; dsimp only [p]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [h1, Summable.tsum_finsetSum fun m _ ↦
      summable_sum (s := range N) fun l _ ↦ hterm2 m l]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Summable.tsum_finsetSum fun l _ ↦ hterm2 m l]
    have hinner : ∑ l ∈ range N,
        ∑' k, (c m * c l) * (gsOrtho v m k * gsOrtho v l k) = c m ^ 2 := by
      have hterm_eq (l : ℕ) : ∑' k, (c m * c l) * (gsOrtho v m k * gsOrtho v l k) =
          if l = m then c m ^ 2 else 0 := by
        rw [tsum_mul_left, gsOrtho_orthonormal hv m l]
        by_cases hlm : l = m
        · subst hlm
          by_cases hd : 0 < gsNormSq v l
          · simp [hd, sq]
          · have hc0 : c l = 0 := by
              simp [c, gsOrtho_eq_zero_of_not_pos v hd]
            simp [hd, hc0]
        · have hml : m ≠ l := Ne.symm hlm
          simp [hlm, hml]
      simp only [hterm_eq, Finset.sum_ite_eq', hm, ↓reduceIte]
    exact hinner
  rw [hcross, hnorm]; ring

/-- Bessel summability and inequality for any `y ∈ ℓ²(ℕ)`. -/
theorem gsOrtho_bessel_summable {v : ℕ → ℕ → ℝ} (hv : ∀ n, Summable fun k ↦ v n k ^ 2)
    {y : ℕ → ℝ} (hy : Summable fun k ↦ y k ^ 2) :
    (Summable fun m ↦ (∑' j, y j * gsOrtho v m j) ^ 2) ∧
      ∑' m, (∑' j, y j * gsOrtho v m j) ^ 2 ≤ ∑' k, y k ^ 2 := by
  have hbd (N : ℕ) :
      ∑ m ∈ range N, (∑' j, y j * gsOrtho v m j) ^ 2 ≤ ∑' k, y k ^ 2 := by
    have h := gsOrtho_bessel_finset hv hy N
    have hnn : 0 ≤ ∑' k,
        (y k - ∑ m ∈ range N, (∑' j, y j * gsOrtho v m j) * gsOrtho v m k) ^ 2 :=
      tsum_nonneg fun _ ↦ sq_nonneg _
    linarith
  have hsum : Summable fun m ↦ (∑' j, y j * gsOrtho v m j) ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hbd
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hbd⟩

/-- Coordinatewise Bessel bound: `∑' m, gsOrtho v m j ^ 2 ≤ 1`. -/
theorem gsOrtho_coord_summable_sq {v : ℕ → ℕ → ℝ}
    (hv : ∀ n, Summable fun k ↦ v n k ^ 2) (j : ℕ) :
    (Summable fun m ↦ gsOrtho v m j ^ 2) ∧ ∑' m, gsOrtho v m j ^ 2 ≤ 1 := by
  let e : ℕ → ℝ := fun l ↦ if l = j then 1 else 0
  have he_sq : Summable fun l ↦ e l ^ 2 := by
    refine summable_of_ne_finset_zero (s := {j}) fun l hl ↦ ?_
    simp [e, Finset.notMem_singleton.mp hl]
  have hnorm : ∑' l, e l ^ 2 = 1 := by
    rw [tsum_eq_single j fun l hl ↦ by simp [e, hl]]; simp [e]
  have hcoeff (m : ℕ) : ∑' l, e l * gsOrtho v m l = gsOrtho v m j := by
    rw [tsum_eq_single j fun l hl ↦ by simp [e, hl]]; simp [e]
  have hb := gsOrtho_bessel_summable hv he_sq
  simp_rw [hcoeff, hnorm] at hb
  exact hb

/-- Residual norm bound: `gsNormSq v n ≤ ∑' k, v n k ^ 2`. -/
theorem gsNormSq_le {v : ℕ → ℕ → ℝ} (hv : ∀ n, Summable fun k ↦ v n k ^ 2) (n : ℕ) :
    gsNormSq v n ≤ ∑' k, v n k ^ 2 := by
  have h := gsOrtho_bessel_finset hv (hv n) n
  have hvec_eq : gsNormSq v n =
      ∑' k, (v n k - ∑ m ∈ range n, (∑' j, v n j * gsOrtho v m j) * gsOrtho v m k) ^ 2 := by
    refine tsum_congr fun k ↦ ?_
    dsimp only [gsVec]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ (∑' j, v n j * gsOrtho v m j) * gsOrtho v m k) n]
  rw [hvec_eq, h]
  have hnn : 0 ≤ ∑ m ∈ range n, (∑' j, v n j * gsOrtho v m j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private lemma gsProj_tail_tendsto {v : ℕ → ℕ → ℝ}
    (hv : ∀ n, Summable fun k ↦ v n k ^ 2) (j : ℕ) :
    let p : ℕ → ℝ := fun l ↦ ∑' m, gsOrtho v m j * gsOrtho v m l
    let x : ℕ → ℕ → ℝ := fun N l ↦ ∑ m ∈ range N, gsOrtho v m j * gsOrtho v m l
    (Summable fun l ↦ p l ^ 2) ∧
      (∀ N, Summable fun l ↦ (x N l - p l) ^ 2) ∧
      Tendsto (fun N ↦ ∑' l, (x N l - p l) ^ 2) atTop (𝓝 0) := by
  intro p x
  have hcj := (gsOrtho_coord_summable_sq hv j).1
  have hsub_ico (M K : ℕ) (hMK : M ≤ K) (l : ℕ) :
      x K l - x M l = ∑ m ∈ Ico M K, gsOrtho v m j * gsOrtho v m l := by
    dsimp only [x]
    have h := Finset.sum_Ico_consecutive (fun m ↦ gsOrtho v m j * gsOrtho v m l)
      (Nat.zero_le M) hMK
    rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at h
    linarith
  have hdiff_orth (M K : ℕ) (hMK : M ≤ K) :
      ∑' l, (x K l - x M l) ^ 2 = ∑ m ∈ Ico M K, gsOrtho v m j ^ 2 := by
    simp_rw [hsub_ico M K hMK]
    have hterm2 (m n : ℕ) :
        Summable fun l ↦ (gsOrtho v m j * gsOrtho v n j) * (gsOrtho v m l * gsOrtho v n l) :=
      (summable_mul_of_sq (gsOrtho_summable_sq hv m) (gsOrtho_summable_sq hv n)).mul_left _
    have h1 : (fun l ↦ (∑ m ∈ Ico M K, gsOrtho v m j * gsOrtho v m l) ^ 2) =
        fun l ↦ ∑ m ∈ Ico M K, ∑ n ∈ Ico M K,
          (gsOrtho v m j * gsOrtho v n j) * (gsOrtho v m l * gsOrtho v n l) := by
      ext l; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [h1, Summable.tsum_finsetSum fun m _ ↦
      summable_sum (s := Ico M K) fun n _ ↦ hterm2 m n]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Summable.tsum_finsetSum fun n _ ↦ hterm2 m n]
    have hterm_eq (n : ℕ) :
        ∑' l, (gsOrtho v m j * gsOrtho v n j) * (gsOrtho v m l * gsOrtho v n l) =
          if n = m then gsOrtho v m j ^ 2 else 0 := by
      rw [tsum_mul_left, gsOrtho_orthonormal hv m n]
      by_cases hnm : n = m
      · subst hnm
        by_cases hd : 0 < gsNormSq v n
        · simp [hd, sq]
        · simp [hd, gsOrtho_eq_zero_of_not_pos v hd]
      · simp [hnm, Ne.symm hnm]
    simp only [hterm_eq, Finset.sum_ite_eq', hm, ↓reduceIte]
  have hbd_fin (N L : ℕ) :
      ∑ l ∈ range L, (x N l - p l) ^ 2 ≤
        (∑' m, gsOrtho v m j ^ 2) - ∑ m ∈ range N, gsOrtho v m j ^ 2 := by
    have hlim_lhs : Tendsto (fun K ↦ ∑ l ∈ range L, (x K l - x N l) ^ 2) atTop
        (𝓝 (∑ l ∈ range L, (p l - x N l) ^ 2)) := by
      induction L with
      | zero => simp
      | succ L ihL =>
        simp_rw [Finset.sum_range_succ]
        have hs : Summable fun m ↦ gsOrtho v m j * gsOrtho v m L :=
          summable_mul_of_sq hcj (gsOrtho_coord_summable_sq hv L).1
        exact ihL.add (((hs.hasSum.tendsto_sum_nat).sub tendsto_const_nhds).pow 2)
    have hlim_rhs : Tendsto (fun K ↦ (∑ m ∈ range K, gsOrtho v m j ^ 2) -
          ∑ m ∈ range N, gsOrtho v m j ^ 2) atTop
        (𝓝 ((∑' m, gsOrtho v m j ^ 2) - ∑ m ∈ range N, gsOrtho v m j ^ 2)) :=
      hcj.hasSum.tendsto_sum_nat.sub tendsto_const_nhds
    have hle_ev : ∀ᶠ K in atTop,
        ∑ l ∈ range L, (x K l - x N l) ^ 2 ≤
          (∑ m ∈ range K, gsOrtho v m j ^ 2) - ∑ m ∈ range N, gsOrtho v m j ^ 2 := by
      refine Filter.eventually_atTop.mpr ⟨N, fun K hNK ↦ ?_⟩
      have hsq_sum : Summable fun l ↦ (x K l - x N l) ^ 2 := by
        simp_rw [hsub_ico N K hNK]
        exact summable_finset_sum_sq (Ico N K) fun m _ ↦
          ((gsOrtho_summable_sq hv m).mul_left (gsOrtho v m j ^ 2)).congr fun l ↦ by ring
      have hle1 : ∑ l ∈ range L, (x K l - x N l) ^ 2 ≤ ∑' l, (x K l - x N l) ^ 2 :=
        hsq_sum.sum_le_tsum (range L) fun _ _ ↦ sq_nonneg _
      rw [hdiff_orth N K hNK] at hle1
      have hico : ∑ m ∈ Ico N K, gsOrtho v m j ^ 2 =
          (∑ m ∈ range K, gsOrtho v m j ^ 2) - ∑ m ∈ range N, gsOrtho v m j ^ 2 := by
        have := Finset.sum_Ico_consecutive (fun m ↦ gsOrtho v m j ^ 2) (Nat.zero_le N) hNK
        rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at this; linarith
      rwa [hico] at hle1
    have hres := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle_ev
    refine Eq.trans_le ?_ hres
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hdiff_sum (N : ℕ) : Summable fun l ↦ (x N l - p l) ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (hbd_fin N)
  have hdiff_le (N : ℕ) : ∑' l, (x N l - p l) ^ 2 ≤
      (∑' m, gsOrtho v m j ^ 2) - ∑ m ∈ range N, gsOrtho v m j ^ 2 :=
    (hdiff_sum N).tsum_le_of_sum_range_le (hbd_fin N)
  have hp_sq : Summable fun l ↦ p l ^ 2 := by
    have h0 := hdiff_sum 0
    refine h0.congr fun l ↦ ?_; simp [x]
  have htend : Tendsto (fun N ↦ ∑' l, (x N l - p l) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        have h := (tendsto_const_nhds (x := ∑' m, gsOrtho v m j ^ 2)).sub
          hcj.hasSum.tendsto_sum_nat
        rwa [sub_self] at h)
      (fun N ↦ tsum_nonneg fun _ ↦ sq_nonneg _) hdiff_le
  exact ⟨hp_sq, hdiff_sum, htend⟩

/-- Master Parseval identity for the Gram–Schmidt family and its orthogonal complement matrix:
`∑' m, u_m(j) u_m(k) + ∑' l, Q_{j, l} Q_{k, l} = δ_{j, k}`. -/
theorem gsOrtho_parseval_comp {v : ℕ → ℕ → ℝ} (hv : ∀ n, Summable fun k ↦ v n k ^ 2)
    (j k : ℕ) :
    (∑' m, gsOrtho v m j * gsOrtho v m k) + (∑' l, gsComp v j l * gsComp v k l) =
      if j = k then 1 else 0 := by
  let pj : ℕ → ℝ := fun l ↦ ∑' m, gsOrtho v m j * gsOrtho v m l
  let pk : ℕ → ℝ := fun l ↦ ∑' m, gsOrtho v m k * gsOrtho v m l
  let xj : ℕ → ℕ → ℝ := fun N l ↦ ∑ m ∈ range N, gsOrtho v m j * gsOrtho v m l
  let xk : ℕ → ℕ → ℝ := fun N l ↦ ∑ m ∈ range N, gsOrtho v m k * gsOrtho v m l
  obtain ⟨hpj_sq, hxj_diff, hxj_lim⟩ := gsProj_tail_tendsto hv j
  obtain ⟨hpk_sq, hxk_diff, hxk_lim⟩ := gsProj_tail_tendsto hv k
  have hxj_sq (N : ℕ) : Summable fun l ↦ xj N l ^ 2 :=
    summable_finset_sum_sq (range N) fun m _ ↦
      ((gsOrtho_summable_sq hv m).mul_left (gsOrtho v m j ^ 2)).congr fun l ↦ by ring
  have hxk_sq (N : ℕ) : Summable fun l ↦ xk N l ^ 2 :=
    summable_finset_sum_sq (range N) fun m _ ↦
      ((gsOrtho_summable_sq hv m).mul_left (gsOrtho v m k ^ 2)).congr fun l ↦ by ring
  have hfin_dot (N : ℕ) :
      ∑' l, xj N l * xk N l = ∑ m ∈ range N, gsOrtho v m j * gsOrtho v m k := by
    have hterm2 (m n : ℕ) :
        Summable fun l ↦ (gsOrtho v m j * gsOrtho v n k) * (gsOrtho v m l * gsOrtho v n l) :=
      (summable_mul_of_sq (gsOrtho_summable_sq hv m) (gsOrtho_summable_sq hv n)).mul_left _
    have h1 : (fun l ↦ xj N l * xk N l) =
        fun l ↦ ∑ m ∈ range N, ∑ n ∈ range N,
          (gsOrtho v m j * gsOrtho v n k) * (gsOrtho v m l * gsOrtho v n l) := by
      ext l; dsimp only [xj, xk]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [h1, Summable.tsum_finsetSum fun m _ ↦
      summable_sum (s := range N) fun n _ ↦ hterm2 m n]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Summable.tsum_finsetSum fun n _ ↦ hterm2 m n]
    have hterm_eq (n : ℕ) :
        ∑' l, (gsOrtho v m j * gsOrtho v n k) * (gsOrtho v m l * gsOrtho v n l) =
          if n = m then gsOrtho v m j * gsOrtho v m k else 0 := by
      rw [tsum_mul_left, gsOrtho_orthonormal hv m n]
      by_cases hnm : n = m
      · subst hnm
        by_cases hd : 0 < gsNormSq v n
        · simp [hd]
        · simp [hd, gsOrtho_eq_zero_of_not_pos v hd]
      · simp [hnm, Ne.symm hnm]
    simp only [hterm_eq, Finset.sum_ite_eq', hm, ↓reduceIte]
  have hxk_bd (N : ℕ) : ∑' l, xk N l ^ 2 ≤ 1 := by
    have hsame : ∑' l, xk N l ^ 2 = ∑ m ∈ range N, gsOrtho v m k ^ 2 := by
      have hterm2 (m n : ℕ) :
          Summable fun l ↦ (gsOrtho v m k * gsOrtho v n k) * (gsOrtho v m l * gsOrtho v n l) :=
        (summable_mul_of_sq (gsOrtho_summable_sq hv m) (gsOrtho_summable_sq hv n)).mul_left _
      have h1 : (fun l ↦ xk N l ^ 2) =
          fun l ↦ ∑ m ∈ range N, ∑ n ∈ range N,
            (gsOrtho v m k * gsOrtho v n k) * (gsOrtho v m l * gsOrtho v n l) := by
        ext l; dsimp only [xk]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [h1, Summable.tsum_finsetSum fun m _ ↦
        summable_sum (s := range N) fun n _ ↦ hterm2 m n]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Summable.tsum_finsetSum fun n _ ↦ hterm2 m n]
      have hterm_eq (n : ℕ) :
          ∑' l, (gsOrtho v m k * gsOrtho v n k) * (gsOrtho v m l * gsOrtho v n l) =
            if n = m then gsOrtho v m k ^ 2 else 0 := by
        rw [tsum_mul_left, gsOrtho_orthonormal hv m n]
        by_cases hnm : n = m
        · subst hnm
          by_cases hd : 0 < gsNormSq v n
          · simp [hd, sq]
          · simp [hd, gsOrtho_eq_zero_of_not_pos v hd]
        · simp [hnm, Ne.symm hnm]
      simp only [hterm_eq, Finset.sum_ite_eq', hm, ↓reduceIte]
    rw [hsame]
    exact ((gsOrtho_coord_summable_sq hv k).1.sum_le_tsum (range N) fun _ _ ↦ sq_nonneg _).trans
      (gsOrtho_coord_summable_sq hv k).2
  have hlim1 : Tendsto (fun N ↦ ∑' l, xj N l * xk N l) atTop (𝓝 (pj k)) := by
    simp_rw [hfin_dot]
    exact (summable_mul_of_sq (gsOrtho_coord_summable_sq hv j).1
      (gsOrtho_coord_summable_sq hv k).1).hasSum.tendsto_sum_nat
  have hlim2 : Tendsto (fun N ↦ ∑' l, xj N l * xk N l) atTop (𝓝 (∑' l, pj l * pk l)) := by
    rw [Metric.tendsto_atTop]
    have hnorm_lim : Tendsto (fun N ↦
        Real.sqrt (∑' l, (xj N l - pj l) ^ 2) +
          Real.sqrt (∑' l, pj l ^ 2) * Real.sqrt (∑' l, (xk N l - pk l) ^ 2))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N ↦ Real.sqrt (∑' l, (xj N l - pj l) ^ 2)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp hxj_lim
      have h2 : Tendsto (fun N ↦ Real.sqrt (∑' l, (xk N l - pk l) ^ 2)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp hxk_lim
      simpa only [mul_zero, add_zero] using h1.add (tendsto_const_nhds.mul h2)
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hnorm_lim) ε hε
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hdiff_eq : (∑' l, xj N l * xk N l) - (∑' l, pj l * pk l) =
        (∑' l, (xj N l - pj l) * xk N l) + (∑' l, pj l * (xk N l - pk l)) := by
      rw [← Summable.tsum_sub (summable_mul_of_sq (hxj_sq N) (hxk_sq N))
          (summable_mul_of_sq hpj_sq hpk_sq),
        ← Summable.tsum_add (summable_mul_of_sq (hxj_diff N) (hxk_sq N))
          (summable_mul_of_sq hpj_sq (hxk_diff N))]
      exact tsum_congr fun l ↦ by ring
    have hbd1 : |∑' l, (xj N l - pj l) * xk N l| ≤ Real.sqrt (∑' l, (xj N l - pj l) ^ 2) := by
      have hcs := tsum_abs_mul_le_sqrt (hxj_diff N) (hxk_sq N)
      have hle : |∑' l, (xj N l - pj l) * xk N l| ≤ ∑' l, |(xj N l - pj l) * xk N l| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun l ↦ (xj N l - pj l) * xk N l)
            (by simpa only [Real.norm_eq_abs] using summable_abs_mul_of_sq (hxj_diff N) (hxk_sq N))
      have hsqrt1 : Real.sqrt (∑' l, xk N l ^ 2) ≤ 1 :=
        (Real.sqrt_le_sqrt (hxk_bd N)).trans_eq Real.sqrt_one
      exact (hle.trans hcs).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hsqrt1)
    have hbd2 : |∑' l, pj l * (xk N l - pk l)| ≤
        Real.sqrt (∑' l, pj l ^ 2) * Real.sqrt (∑' l, (xk N l - pk l) ^ 2) := by
      have hcs := tsum_abs_mul_le_sqrt hpj_sq (hxk_diff N)
      have hle : |∑' l, pj l * (xk N l - pk l)| ≤ ∑' l, |pj l * (xk N l - pk l)| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun l ↦ pj l * (xk N l - pk l))
            (by simpa only [Real.norm_eq_abs] using summable_abs_mul_of_sq hpj_sq (hxk_diff N))
      exact hle.trans hcs
    have hdist : dist (∑' l, xj N l * xk N l) (∑' l, pj l * pk l) ≤
        Real.sqrt (∑' l, (xj N l - pj l) ^ 2) +
          Real.sqrt (∑' l, pj l ^ 2) * Real.sqrt (∑' l, (xk N l - pk l) ^ 2) := by
      rw [Real.dist_eq, hdiff_eq]
      exact (abs_add_le _ _).trans (add_le_add hbd1 hbd2)
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))] at hlt
    exact hdist.trans_lt hlt
  have hidem : ∑' l, pj l * pk l = pj k := tendsto_nhds_unique hlim2 hlim1
  have hsymm : pk j = pj k := tsum_congr fun m ↦ mul_comm _ _
  let δj : ℕ → ℝ := fun l ↦ if j = l then 1 else 0
  let δk : ℕ → ℝ := fun l ↦ if k = l then 1 else 0
  have hδj_sq : Summable fun l ↦ δj l ^ 2 := by
    refine summable_of_ne_finset_zero (s := {j}) fun l hl ↦ ?_
    simp [δj, Ne.symm (Finset.notMem_singleton.mp hl)]
  have hδk_sq : Summable fun l ↦ δk l ^ 2 := by
    refine summable_of_ne_finset_zero (s := {k}) fun l hl ↦ ?_
    simp [δk, Ne.symm (Finset.notMem_singleton.mp hl)]
  have hexp : (fun l ↦ gsComp v j l * gsComp v k l) =
      fun l ↦ (δj l * δk l - δj l * pk l) - (pj l * δk l - pj l * pk l) := by
    ext l; dsimp only [gsComp, δj, δk, pj, pk]; ring
  rw [hexp,
    Summable.tsum_sub
      ((summable_mul_of_sq hδj_sq hδk_sq).sub (summable_mul_of_sq hδj_sq hpk_sq))
      ((summable_mul_of_sq hpj_sq hδk_sq).sub (summable_mul_of_sq hpj_sq hpk_sq)),
    Summable.tsum_sub (summable_mul_of_sq hδj_sq hδk_sq) (summable_mul_of_sq hδj_sq hpk_sq),
    Summable.tsum_sub (summable_mul_of_sq hpj_sq hδk_sq) (summable_mul_of_sq hpj_sq hpk_sq)]
  have hδδ : ∑' l, δj l * δk l = if j = k then 1 else 0 := by
    rw [tsum_eq_single j fun l hl ↦ by simp [δj, Ne.symm hl]]
    by_cases hjk : j = k <;> simp [δj, δk, hjk, Ne.symm]
  have hδp : ∑' l, δj l * pk l = pk j := by
    rw [tsum_eq_single j fun l hl ↦ by simp [δj, Ne.symm hl]]; simp [δj]
  have hpδ : ∑' l, pj l * δk l = pj k := by
    rw [tsum_eq_single k fun l hl ↦ by simp [δk, Ne.symm hl]]; simp [δk]
  rw [hδδ, hδp, hpδ, hidem, hsymm]
  change pj k + (((if j = k then 1 else 0) - pj k) - (pj k - pj k)) = if j = k then 1 else 0
  ring

/-- Square-summability and unit bound for each row of the complement matrix `gsComp`. -/
theorem gsComp_summable_sq {v : ℕ → ℕ → ℝ}
    (hv : ∀ n, Summable fun k ↦ v n k ^ 2) (j : ℕ) :
    (Summable fun l ↦ gsComp v j l ^ 2) ∧ ∑' l, gsComp v j l ^ 2 ≤ 1 := by
  let δj : ℕ → ℝ := fun l ↦ if j = l then 1 else 0
  have hδj_sq : Summable fun l ↦ δj l ^ 2 := by
    refine summable_of_ne_finset_zero (s := {j}) fun l hl ↦ ?_
    simp [δj, Ne.symm (Finset.notMem_singleton.mp hl)]
  have hp_sq := (gsProj_tail_tendsto hv j).1
  have hsum : Summable fun l ↦ gsComp v j l ^ 2 := summable_sub_sq hδj_sq hp_sq
  have hpars := gsOrtho_parseval_comp hv j j
  simp only [↓reduceIte, ← sq] at hpars
  have hnn : 0 ≤ ∑' m, gsOrtho v m j ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  exact ⟨hsum, by linarith⟩

/-- Closure reproduction: if `y ∈ ℓ²(ℕ)` is approximated in `ℓ²` by a subsequence
`v (seq r)`, then the Gram–Schmidt expansion reproduces both the squared norm of `y` and every
coordinate `y j`. -/
theorem gsOrtho_closure_reproduce {v : ℕ → ℕ → ℝ}
    (hv : ∀ n, Summable fun k ↦ v n k ^ 2)
    {y : ℕ → ℝ} (hy : Summable fun k ↦ y k ^ 2) {seq : ℕ → ℕ}
    (happrox : Tendsto (fun r ↦ ∑' k, (y k - v (seq r) k) ^ 2) atTop (𝓝 0)) :
    (∑' m, (∑' j, y j * gsOrtho v m j) ^ 2 = ∑' k, y k ^ 2) ∧
      ∀ j, HasSum (fun m ↦ (∑' l, y l * gsOrtho v m l) * gsOrtho v m j) (y j) := by
  let c : ℕ → ℝ := fun m ↦ ∑' l, y l * gsOrtho v m l
  obtain ⟨hc_sq, hc_le⟩ := gsOrtho_bessel_summable hv hy
  have hc_sq' : Summable fun m ↦ c m ^ 2 := hc_sq
  have hnorm_eq : ∑' m, c m ^ 2 = ∑' k, y k ^ 2 := by
    have hgap_le (r : ℕ) :
        (∑' k, y k ^ 2) - ∑' m, c m ^ 2 ≤ ∑' k, (y k - v (seq r) k) ^ 2 := by
      let n := seq r
      let N := n + 1
      have hres_diff := gsOrtho_bessel_finset hv (summable_sub_sq hy (hv n)) N
      have hdiff_le : ∑' k, ((y k - v n k) -
          ∑ m ∈ range N, (∑' l, (y l - v n l) * gsOrtho v m l) * gsOrtho v m k) ^ 2 ≤
          ∑' k, (y k - v n k) ^ 2 := by
        have hnn : 0 ≤ ∑ m ∈ range N, (∑' l, (y l - v n l) * gsOrtho v m l) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      have hproj_eq (k : ℕ) : (y k - v n k) -
          ∑ m ∈ range N, (∑' l, (y l - v n l) * gsOrtho v m l) * gsOrtho v m k =
          y k - ∑ m ∈ range N, c m * gsOrtho v m k := by
        have hlin (m : ℕ) : (∑' l, (y l - v n l) * gsOrtho v m l) =
            c m - ∑' l, v n l * gsOrtho v m l := by
          have heq : (fun l ↦ (y l - v n l) * gsOrtho v m l) =
              fun l ↦ y l * gsOrtho v m l - v n l * gsOrtho v m l := by ext l; ring
          rw [heq, Summable.tsum_sub (summable_mul_of_sq hy (gsOrtho_summable_sq hv m))
            (summable_mul_of_sq (hv n) (gsOrtho_summable_sq hv m))]
        simp_rw [hlin, sub_mul, Finset.sum_sub_distrib]
        rw [← gsOrtho_span_reproduce hv n k]
        ring
      simp_rw [hproj_eq] at hdiff_le
      rw [gsOrtho_bessel_finset hv hy N] at hdiff_le
      have hsum_le : ∑ m ∈ range N, c m ^ 2 ≤ ∑' m, c m ^ 2 :=
        hc_sq'.sum_le_tsum (range N) fun _ _ ↦ sq_nonneg _
      linarith
    have hgap_le0 : (∑' k, y k ^ 2) - ∑' m, c m ^ 2 ≤ 0 :=
      ge_of_tendsto happrox (.of_forall hgap_le)
    linarith
  refine ⟨hnorm_eq, fun j ↦ ?_⟩
  have hcoord_lim :
      Tendsto (fun N ↦ ∑ m ∈ range N, c m * gsOrtho v m j) atTop (𝓝 (y j)) := by
    rw [Metric.tendsto_atTop]
    have htail : Tendsto (fun N ↦ Real.sqrt ((∑' k, y k ^ 2) - ∑ m ∈ range N, c m ^ 2))
        atTop (𝓝 0) := by
      have hsub :
          Tendsto (fun N ↦ (∑' k, y k ^ 2) - ∑ m ∈ range N, c m ^ 2) atTop (𝓝 0) := by
        rw [← hnorm_eq]
        have h := (tendsto_const_nhds (x := ∑' m, c m ^ 2)).sub hc_sq'.hasSum.tendsto_sum_nat
        rwa [sub_self] at h
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hsub
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htail) ε hε
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hres_sq : Summable fun k ↦ (y k - ∑ m ∈ range N, c m * gsOrtho v m k) ^ 2 :=
      summable_sub_sq hy (summable_finset_sum_sq (range N) fun m _ ↦
        ((gsOrtho_summable_sq hv m).mul_left (c m ^ 2)).congr fun k ↦ by ring)
    have hterm_le : (y j - ∑ m ∈ range N, c m * gsOrtho v m j) ^ 2 ≤
        (∑' k, y k ^ 2) - ∑ m ∈ range N, c m ^ 2 := by
      rw [← gsOrtho_bessel_finset hv hy N]
      exact hres_sq.le_tsum j fun _ _ ↦ sq_nonneg _
    have habs_le : |∑ m ∈ range N, c m * gsOrtho v m j - y j| ≤
        Real.sqrt ((∑' k, y k ^ 2) - ∑ m ∈ range N, c m ^ 2) := by
      rw [abs_sub_comm]
      exact Real.abs_le_sqrt hterm_le
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hlt
    rw [Real.dist_eq]
    exact habs_le.trans_lt hlt
  have hsum_j : Summable fun m ↦ c m * gsOrtho v m j :=
    summable_mul_of_sq hc_sq (gsOrtho_coord_summable_sq hv j).1
  have htsum_eq : ∑' m, c m * gsOrtho v m j = y j :=
    tendsto_nhds_unique hsum_j.hasSum.tendsto_sum_nat hcoord_lim
  exact htsum_eq ▸ hsum_j.hasSum

end PointwiseGramSchmidt

section GramSchmidtPredictability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Simultaneous strong predictability of `gsVec`, `gsNormSq`, `gsScale`, and `gsOrtho` when
every input coordinate `v n · · k` is strongly predictable and pointwise square-summable. -/
theorem gsOrtho_isStronglyPredictable_all {ℱ : Filtration ℝ≥0 mΩ}
    {v : ℕ → ℝ≥0 → Ω → ℕ → ℝ}
    (hv_sp : ∀ n k, IsStronglyPredictable ℱ (fun s ω ↦ v n s ω k))
    (hv_sq : ∀ n s ω, Summable fun k ↦ v n s ω k ^ 2) :
    ∀ n, (∀ k, IsStronglyPredictable ℱ (fun s ω ↦ gsVec (fun m ↦ v m s ω) n k)) ∧
      IsStronglyPredictable ℱ (fun s ω ↦ gsNormSq (fun m ↦ v m s ω) n) ∧
      IsStronglyPredictable ℱ (fun s ω ↦ gsScale (fun m ↦ v m s ω) n) ∧
      (∀ k, IsStronglyPredictable ℱ (fun s ω ↦ gsOrtho (fun m ↦ v m s ω) n k)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hvec_sp (k : ℕ) :
        IsStronglyPredictable ℱ (fun s ω ↦ gsVec (fun m ↦ v m s ω) n k) := by
      have hterm (m : Fin n) :
          IsStronglyPredictable ℱ (fun s ω ↦
            (∑' j, v n s ω j * gsOrtho (fun l ↦ v l s ω) m.1 j) *
              gsOrtho (fun l ↦ v l s ω) m.1 k) := by
        have hdot : IsStronglyPredictable ℱ
            (fun s ω ↦ ∑' j, v n s ω j * gsOrtho (fun l ↦ v l s ω) m.1 j) :=
          isStronglyPredictable_tsum_mul_of_sq (hv_sp n) (ih m.1 m.2).2.2.2
            (fun s ω ↦ hv_sq n s ω)
            (fun s ω ↦ gsOrtho_summable_sq (fun l ↦ hv_sq l s ω) m.1)
        exact hdot.mul ((ih m.1 m.2).2.2.2 k)
      exact (hv_sp n k).sub (isStronglyPredictable_finsetSum Finset.univ fun m _ ↦ hterm m)
    have hnorm_sp : IsStronglyPredictable ℱ (fun s ω ↦ gsNormSq (fun m ↦ v m s ω) n) := by
      have hsq (k : ℕ) :
          IsStronglyPredictable ℱ (fun s ω ↦ gsVec (fun m ↦ v m s ω) n k ^ 2) := by
        have h := (hvec_sp k).mul (hvec_sp k)
        have heq : (Function.uncurry fun s ω ↦ gsVec (fun m ↦ v m s ω) n k ^ 2) =
            Function.uncurry (fun s ω ↦ gsVec (fun m ↦ v m s ω) n k) *
              Function.uncurry (fun s ω ↦ gsVec (fun m ↦ v m s ω) n k) := by
          ext ⟨s, ω⟩; simp [sq]
        change StronglyMeasurable[ℱ.predictable]
          (Function.uncurry fun s ω ↦ gsVec (fun m ↦ v m s ω) n k ^ 2)
        rw [heq]; exact h
      exact isStronglyPredictable_tsum_nonneg hsq (fun _ _ _ ↦ sq_nonneg _)
    have hscale_sp : IsStronglyPredictable ℱ (fun s ω ↦ gsScale (fun m ↦ v m s ω) n) := by
      have hset : MeasurableSet[ℱ.predictable]
          {p : ℝ≥0 × Ω | 0 < gsNormSq (fun m ↦ v m p.1 p.2) n} :=
        measurableSet_lt measurable_const hnorm_sp.measurable
      have hinv : StronglyMeasurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦ (Real.sqrt (gsNormSq (fun m ↦ v m p.1 p.2) n))⁻¹) :=
        ((Real.continuous_sqrt.comp_stronglyMeasurable hnorm_sp).measurable.inv).stronglyMeasurable
      change StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦
          if 0 < gsNormSq (fun m ↦ v m p.1 p.2) n then
            (Real.sqrt (gsNormSq (fun m ↦ v m p.1 p.2) n))⁻¹ else 0)
      exact StronglyMeasurable.ite hset hinv stronglyMeasurable_const
    have hortho_sp (k : ℕ) :
        IsStronglyPredictable ℱ (fun s ω ↦ gsOrtho (fun m ↦ v m s ω) n k) := by
      have heq : (fun s ω ↦ gsOrtho (fun m ↦ v m s ω) n k) =
          fun s ω ↦ gsScale (fun m ↦ v m s ω) n * gsVec (fun m ↦ v m s ω) n k := by
        ext s ω; exact gsOrtho_eq (fun m ↦ v m s ω) n k
      rw [heq]
      exact hscale_sp.mul (hvec_sp k)
    exact ⟨hvec_sp, hnorm_sp, hscale_sp, hortho_sp⟩

/-- Strong predictability of `gsOrtho`. -/
theorem gsOrtho_isStronglyPredictable {ℱ : Filtration ℝ≥0 mΩ}
    {v : ℕ → ℝ≥0 → Ω → ℕ → ℝ}
    (hv_sp : ∀ n k, IsStronglyPredictable ℱ (fun s ω ↦ v n s ω k))
    (hv_sq : ∀ n s ω, Summable fun k ↦ v n s ω k ^ 2) (n k : ℕ) :
    IsStronglyPredictable ℱ (fun s ω ↦ gsOrtho (fun m ↦ v m s ω) n k) :=
  (gsOrtho_isStronglyPredictable_all hv_sp hv_sq n).2.2.2 k

/-- Strong predictability of `gsComp`. -/
theorem gsComp_isStronglyPredictable {ℱ : Filtration ℝ≥0 mΩ}
    {v : ℕ → ℝ≥0 → Ω → ℕ → ℝ}
    (hv_sp : ∀ n k, IsStronglyPredictable ℱ (fun s ω ↦ v n s ω k))
    (hv_sq : ∀ n s ω, Summable fun k ↦ v n s ω k ^ 2) (j l : ℕ) :
    IsStronglyPredictable ℱ (fun s ω ↦ gsComp (fun m ↦ v m s ω) j l) := by
  have hsum : IsStronglyPredictable ℱ
      (fun s ω ↦ ∑' m, gsOrtho (fun p ↦ v p s ω) m j * gsOrtho (fun p ↦ v p s ω) m l) :=
    isStronglyPredictable_tsum_mul_of_sq
      (fun m ↦ gsOrtho_isStronglyPredictable hv_sp hv_sq m j)
      (fun m ↦ gsOrtho_isStronglyPredictable hv_sp hv_sq m l)
      (fun s ω ↦ (gsOrtho_coord_summable_sq (fun p ↦ hv_sq p s ω) j).1)
      (fun s ω ↦ (gsOrtho_coord_summable_sq (fun p ↦ hv_sq p s ω) l).1)
  exact stronglyMeasurable_const.sub hsum

/-- If all `v n` vanish identically, then `gsVec`, `gsNormSq`, `gsScale`, and `gsOrtho` vanish. -/
theorem gsOrtho_zero_all {v : ℕ → ℕ → ℝ} (hv0 : ∀ n k, v n k = 0) :
    ∀ n, (∀ k, gsVec v n k = 0) ∧ gsNormSq v n = 0 ∧ gsScale v n = 0 ∧
      ∀ k, gsOrtho v n k = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hvec (k : ℕ) : gsVec v n k = 0 := by
      simp [gsVec, hv0, fun m : Fin n ↦ (ih m.1 m.2).2.2.2]
    have hnorm : gsNormSq v n = 0 := by simp [gsNormSq, hvec]
    have hscale : gsScale v n = 0 := by simp [gsScale, hnorm]
    have hortho (k : ℕ) : gsOrtho v n k = 0 := by rw [gsOrtho_eq, hscale, zero_mul]
    exact ⟨hvec, hnorm, hscale, hortho⟩

end GramSchmidtPredictability

end ProbabilityTheory

