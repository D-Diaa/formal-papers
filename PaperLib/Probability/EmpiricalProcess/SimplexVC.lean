module

public import Mathlib.MeasureTheory.Measure.Real
public import PaperLib.Probability.EmpiricalProcess.Basic
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Probability.EmpiricalProcess.SimplexHitting

import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.EmpiricalProcess.Bousquet
import PaperLib.Probability.EmpiricalProcess.SimplexTrace
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Permutation U-Process Decomposition and Hoeffding–McDiarmid Tail Bound for Simplicial Depth

Unconditional uniform exponential concentration for empirical simplicial depth
$\hat{D}_n(x; X) = \binom{n}{d+1}^{-1} \sum_{|S| = d + 1} \mathbf{1}\{x \in \mathrm{conv}(X_S)\}$
around population simplicial depth $\mathrm{SD}_d(x; P)$ on $E = \mathbb{R}^d$, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Permutation U-process representation**: writing `uSimplexDepth d x X` as the average over
   all permutations $\sigma \in S_n$ of blockwise empirical means over $k = \lfloor n / (d + 1)
   \rfloor$ disjoint $(d + 1)$-simplices transfers i.i.d.\ sampling under $P^{\otimes n}$ to block
   product laws $(P^{\otimes (d + 1)})^{\otimes k}$.
2. **Measurable uniform discrepancy majorant**: applying unconditional rational box reduction
   (`exists_rationalSimplexBox_sample_and_measure_approx`) bounds
   $|uSimplexDepth\, d\, x\, X - popSimplexDepth\, d\, x\, P|$ uniformly in $x \in \mathbb{R}^d$ by
   the Borel-measurable average discrepancy `uSimplexBoxDiscrepancy d k hk_mul P X`.
3. **Uniform Hoeffding–McDiarmid concentration**: combining Gini–VC symmetrization,
   trace-Rademacher complexity via `card_tupleTrace_rationalSimplexBoxHits_le`, McDiarmid bounded
   differences, and Jensen's inequality gives
   $$P^{\otimes n}\!\left(\exists x \in \mathbb{R}^d,\;
   2\sqrt{2\frac{(d+3)\log(k M_d + 1) + \log 2}{k}} + t \le
   |\hat{D}_n(x; X) - \mathrm{SD}_d(x; P)|\right) \le e^{-2 k t^2}.$$

## Main definitions

- `PaperLib.ProbabilityTheory.blockMap`: block coordinate embedding splitting `Fin n` into `k`
  disjoint `(d + 1)`-blocks.
- `PaperLib.ProbabilityTheory.blockSlice`: restriction of a sample tuple `X : Fin n → E` to `k`
  disjoint `(d + 1)`-blocks.
- `PaperLib.ProbabilityTheory.uSimplexBoxDiscrepancy`: permutation-averaged rational box empirical
  discrepancy on $k$ disjoint $(d + 1)$-blocks.

## Main results

- `PaperLib.ProbabilityTheory.abs_uSimplexDepth_sub_popSimplexDepth_le_uSimplexBoxDiscrepancy`:
  uniform pointwise dominance of
  $|\mathrm{uSimplexDepth}\, d\, x\, X - \mathrm{popSimplexDepth}\, d\, x\, P|$ by
  `uSimplexBoxDiscrepancy d k hk_mul P X`.
- `PaperLib.ProbabilityTheory.measurable_uSimplexBoxDiscrepancy`: Borel measurability of
  `uSimplexBoxDiscrepancy`.
- `PaperLib.ProbabilityTheory.measureReal_uSimplexBoxDiscrepancy_ge_le`,
  `PaperLib.ProbabilityTheory.measureReal_exists_abs_uSimplexDepth_sub_popSimplexDepth_ge_le`:
  exponential Hoeffding–McDiarmid tail inequalities for `uSimplexBoxDiscrepancy` and uniform
  simplicial depth.

## References

- Regina Y. Liu, *On a Notion of Data Depth Based on Random Simplices*, The Annals of Statistics
  18(1) (1990), 405–414. DOI: `10.1214/aos/1176347507`.
- Vladimir N. Vapnik and Alexey Ya. Chervonenkis, *On the Uniform Convergence of Relative
  Frequencies of Events to Their Probabilities*, Theory of Probability and Its Applications 16(2)
  (1971), 264–280. DOI: `10.1137/1116025`.
- Colin McDiarmid, *On the method of bounded differences*, in *Surveys in Combinatorics, 1989*,
  Cambridge University Press (1989), 148–188. DOI: `10.1017/cbo9781107359949.008`.
- Aad W. van der Vaart and Jon A. Wellner, *Weak Convergence and Empirical Processes*, Springer
  (1996). DOI: `10.1007/978-1-4757-2545-2`.
- Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities: A
  Nonasymptotic Theory of Independence*, Oxford University Press (2013).
  DOI: `10.1093/acprof:oso/9780199535255.001.0001`.

## Tags

simplicial depth, U-process, Vapnik-Chervonenkis, McDiarmid inequality
-/

public section
noncomputable section

open MeasureTheory Real Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Block Slices and Permutation-Averaged Discrepancy -/

section UProcessConcentration

/-- Block coordinate embedding splitting `Fin n` into `k` disjoint `(d + 1)`-blocks. -/
@[expose] def blockMap (d : ℕ) {n k : ℕ} (hk_mul : k * (d + 1) ≤ n) (i : Fin k)
    (a : Fin (d + 1)) : Fin n :=
  ⟨i.1 * (d + 1) + a.1, by nlinarith [i.isLt, a.isLt]⟩

/-- Coordinate value of `blockMap d hk_mul i a`. -/
@[simp] theorem blockMap_val (d : ℕ) {n k : ℕ} (hk_mul : k * (d + 1) ≤ n) (i : Fin k)
    (a : Fin (d + 1)) :
    (blockMap d hk_mul i a).1 = i.1 * (d + 1) + a.1 := rfl

/-- `blockMap d hk_mul` is jointly injective in the block index `i` and offset `a`. -/
theorem blockMap_injective (d : ℕ) {n k : ℕ} (hk_mul : k * (d + 1) ≤ n) :
    Function.Injective (fun p : Fin k × Fin (d + 1) ↦ blockMap d hk_mul p.1 p.2) := by
  rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
  have hval : i₁.1 * (d + 1) + a₁.1 = i₂.1 * (d + 1) + a₂.1 := congrArg Fin.val h
  have hd : 0 < d + 1 := Nat.succ_pos d
  have hi : i₁.1 = i₂.1 := by
    have hdiv := congrArg (· / (d + 1)) hval
    rwa [Nat.mul_comm i₁.1 (d + 1), Nat.mul_comm i₂.1 (d + 1), Nat.mul_add_div hd,
      Nat.mul_add_div hd, Nat.div_eq_of_lt a₁.isLt, Nat.div_eq_of_lt a₂.isLt,
      Nat.add_zero, Nat.add_zero] at hdiv
  have ha : a₁.1 = a₂.1 := by
    rw [hi] at hval
    exact Nat.add_left_cancel hval
  exact Prod.ext (Fin.ext hi) (Fin.ext ha)

private lemma blockMap_injective_snd (d : ℕ) {n k : ℕ} (hk_mul : k * (d + 1) ≤ n) (i : Fin k) :
    Function.Injective (blockMap d hk_mul i) := fun a b hab ↦
  congrArg Prod.snd (blockMap_injective d hk_mul (a₁ := (i, a)) (a₂ := (i, b)) hab)

/-- Restriction of a sample tuple `X : Fin n → E` to the `k` disjoint `(d + 1)`-blocks. -/
@[expose] def blockSlice (d : ℕ) {n k : ℕ} (hk_mul : k * (d + 1) ≤ n) {E : Type*} (X : Fin n → E)
    (i : Fin k) (a : Fin (d + 1)) : E :=
  X (blockMap d hk_mul i a)

/-- Evaluation of `blockSlice` at block `i` and offset `a`. -/
lemma blockSlice_apply (d : ℕ) {n k : ℕ} (hk_mul : k * (d + 1) ≤ n)
    {E : Type*} (X : Fin n → E) (i : Fin k) (a : Fin (d + 1)) :
    blockSlice d hk_mul X i a = X (blockMap d hk_mul i a) := rfl

private def permBlockImage (d : ℕ) {n k : ℕ} (hk_mul : k * (d + 1) ≤ n)
    (σ : Equiv.Perm (Fin n)) (i : Fin k) : Finset (Fin n) :=
  Finset.univ.image fun a : Fin (d + 1) ↦ σ (blockMap d hk_mul i a)

private lemma card_permBlockImage (d : ℕ) {n k : ℕ} (hk_mul : k * (d + 1) ≤ n)
    (σ : Equiv.Perm (Fin n)) (i : Fin k) : (permBlockImage d hk_mul σ i).card = d + 1 := by
  rw [permBlockImage, Finset.card_image_of_injective _
    (fun a b hab ↦ blockMap_injective_snd d hk_mul i (σ.injective hab)), Finset.card_fin]

private lemma card_perm_filter_permBlockImage_eq (d : ℕ) {n k : ℕ} (hk_mul : k * (d + 1) ≤ n)
    (i : Fin k) (s₁ s₂ : Finset (Fin n)) (hs₁ : s₁.card = d + 1) (hs₂ : s₂.card = d + 1) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ permBlockImage d hk_mul σ i = s₁).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ permBlockImage d hk_mul σ i = s₂).card := by
  classical
  have hc₁ : Fintype.card {a : Fin n // a ∈ s₁} = Fintype.card {b : Fin n // b ∈ s₂} := by
    simp [hs₁, hs₂]
  have hc₂ : Fintype.card {a : Fin n // a ∉ s₁} = Fintype.card {b : Fin n // b ∉ s₂} := by
    simp [Fintype.card_subtype_compl, hs₁, hs₂]
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ s₁)).symm.trans
      ((Equiv.sumCongr (Fintype.equivOfCardEq hc₁) (Fintype.equivOfCardEq hc₂)).trans
        (Equiv.sumCompl (· ∈ s₂)))
  have hτ_mem : ∀ a : Fin n, τ a ∈ s₂ ↔ a ∈ s₁ := fun a ↦ by
    by_cases ha : a ∈ s₁
    · simp [τ, ha]
    · have hsub : ((Fintype.equivOfCardEq hc₂) ⟨a, ha⟩).1 ∉ s₂ :=
        ((Fintype.equivOfCardEq hc₂) ⟨a, ha⟩).2
      have hτa : τ a = ((Fintype.equivOfCardEq hc₂) ⟨a, ha⟩).1 := by
        simp [τ, ha]
      simpa [ha, hτa] using hsub
  have hτ_img : ∀ s : Finset (Fin n), s.image τ = s₂ ↔ s = s₁ := fun s ↦ by
    constructor
    · intro himg
      ext a
      constructor
      · intro has
        exact (hτ_mem a).mp (himg ▸ Finset.mem_image_of_mem τ has)
      · intro has
        obtain ⟨b, hbs, hba⟩ := Finset.mem_image.mp (himg ▸ (hτ_mem a).mpr has)
        exact (τ.injective hba) ▸ hbs
    · rintro rfl
      ext b
      simp only [Finset.mem_image]
      refine ⟨fun ⟨a, ha, hab⟩ ↦ hab ▸ (hτ_mem a).mpr ha, fun hb ↦
        ⟨τ.symm b, (hτ_mem (τ.symm b)).mp (by simpa using hb), by simp⟩⟩
  refine Finset.card_bij (fun σ _ ↦ τ * σ) (fun σ hσ ↦ ?_) (fun σ₁ _ σ₂ _ h ↦ ?_)
    (fun σ hσ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [show permBlockImage d hk_mul (τ * σ) i = (permBlockImage d hk_mul σ i).image τ by
      ext b; simp [permBlockImage, Equiv.Perm.mul_apply]]
    exact (hτ_img _).mpr hσ
  · exact mul_left_cancel h
  · refine ⟨τ⁻¹ * σ, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [show permBlockImage d hk_mul (τ⁻¹ * σ) i =
        (permBlockImage d hk_mul σ i).image (fun x ↦ τ⁻¹ x) by
      ext b; simp [permBlockImage, Equiv.Perm.mul_apply]]
    have : ((permBlockImage d hk_mul σ i).image (fun x ↦ τ⁻¹ x)).image τ =
        permBlockImage d hk_mul σ i := by
      ext b; simp [Finset.mem_image]
    exact (hτ_img _).mp (this.trans hσ)

private lemma expect_perm_eq_uSimplexDepth (d : ℕ) {n k : ℕ} (hk_pos : 1 ≤ k)
    (hk_mul : k * (d + 1) ≤ n) (x : EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    uSimplexDepth d x X =
      𝔼 σ : Equiv.Perm (Fin n),
        empiricalExpectation (blockSlice d hk_mul (X ∘ σ))
          ((simplexHittingSet d (linftyCoordBox x.ofLp 0)).indicator
            (1 : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ)) := by
  classical
  -- Step 1: every `(d + 1)`-subset of `Fin n` occurs equally often as `permBlockImage σ i`.
  let S₀ : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (d + 1)
  have hnd : d + 1 ≤ n := le_trans (Nat.le_mul_of_pos_left _ hk_pos) hk_mul
  have hS₀_ne : S₀.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hnd
  obtain ⟨s₀, hs₀_mem⟩ := hS₀_ne
  have hs₀_card : s₀.card = d + 1 := (Finset.mem_powersetCard.mp hs₀_mem).2
  let C (i : Fin k) : ℕ :=
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ permBlockImage d hk_mul σ i = s₀).card
  have hfiber_const : ∀ i : Fin k, ∀ s ∈ S₀,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ permBlockImage d hk_mul σ i = s).card =
        C i := fun i s hs ↦
    card_perm_filter_permBlockImage_eq d hk_mul i s s₀ (Finset.mem_powersetCard.mp hs).2 hs₀_card
  have htotal : ∀ i : Fin k, Fintype.card (Equiv.Perm (Fin n)) = Nat.choose n (d + 1) * C i := by
    intro i
    have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        permBlockImage d hk_mul σ i ∈ S₀ :=
      fun σ _ ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, card_permBlockImage d hk_mul σ i⟩
    have hsum1 := Finset.sum_fiberwise_of_maps_to hmaps (fun _ : Equiv.Perm (Fin n) ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum1
    rw [Finset.card_univ] at hsum1
    rw [← hsum1]
    calc ∑ s ∈ S₀, (Finset.univ.filter fun σ ↦ permBlockImage d hk_mul σ i = s).card
        = ∑ _s ∈ S₀, C i := Finset.sum_congr rfl fun s hs ↦ hfiber_const i s hs
      _ = S₀.card * C i := by rw [Finset.sum_const, smul_eq_mul]
      _ = Nat.choose n (d + 1) * C i := by simp [S₀, Finset.card_powersetCard]
  -- Step 2: express block indicators via `fS` on `permBlockImage σ i` and average over `σ`.
  let fS : Finset (Fin n) → ℝ := fun s ↦
    if x ∈ convexHull ℝ (X '' (s : Set (Fin n))) then 1 else 0
  have hind_eq : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin k),
      ((simplexHittingSet d (linftyCoordBox x.ofLp 0)).indicator
            (1 : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ))
          (blockSlice d hk_mul (X ∘ σ) i) =
        fS (permBlockImage d hk_mul σ i) := fun σ i ↦ by
    have hrange : Set.range (blockSlice d hk_mul (X ∘ σ) i) =
        X '' ((permBlockImage d hk_mul σ i : Finset (Fin n)) : Set (Fin n)) := by
      ext z
      simp only [Set.mem_range, blockSlice, Function.comp_apply, Set.mem_image, Finset.mem_coe,
        permBlockImage, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨σ (blockMap d hk_mul i a), ⟨a, rfl⟩, ha⟩,
        fun ⟨_, ⟨a, rfl⟩, ha⟩ ↦ ⟨a, ha⟩⟩
    by_cases hx : x ∈ convexHull ℝ (X '' (permBlockImage d hk_mul σ i : Set (Fin n)))
    · have hmem : blockSlice d hk_mul (X ∘ σ) i ∈ simplexHittingSet d (linftyCoordBox x.ofLp 0) :=
        mem_simplexHittingSet_linftyCoordBox_zero_iff.mpr (hrange ▸ hx)
      rw [Set.indicator_of_mem hmem]
      simp [fS, hx]
    · have hnot :
          blockSlice d hk_mul (X ∘ σ) i ∉ simplexHittingSet d (linftyCoordBox x.ofLp 0) := by
        rw [mem_simplexHittingSet_linftyCoordBox_zero_iff, hrange]; exact hx
      rw [Set.indicator_of_notMem hnot]
      simp [fS, hx]
  have hi_avg : ∀ i : Fin k,
      (𝔼 σ : Equiv.Perm (Fin n), fS (permBlockImage d hk_mul σ i)) =
        (Nat.choose n (d + 1) : ℝ)⁻¹ * ∑ s ∈ S₀, fS s := fun i ↦ by
    have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        permBlockImage d hk_mul σ i ∈ S₀ :=
      fun σ _ ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, card_permBlockImage d hk_mul σ i⟩
    have hsum := Finset.sum_fiberwise_of_maps_to hmaps
      (fun σ : Equiv.Perm (Fin n) ↦ fS (permBlockImage d hk_mul σ i))
    have hrewrite : ∑ s ∈ S₀, ∑ σ ∈ Finset.univ.filter (fun σ ↦ permBlockImage d hk_mul σ i = s),
          fS (permBlockImage d hk_mul σ i) =
        (C i : ℝ) * ∑ s ∈ S₀, fS s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      calc ∑ σ ∈ Finset.univ.filter (fun σ ↦ permBlockImage d hk_mul σ i = s),
              fS (permBlockImage d hk_mul σ i)
          = ∑ _σ ∈ Finset.univ.filter (fun σ ↦ permBlockImage d hk_mul σ i = s), fS s :=
              Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
        _ = (C i : ℝ) * fS s := by
            rw [Finset.sum_const, hfiber_const i s hs, nsmul_eq_mul]
    rw [Fintype.expect_eq_sum_div_card, ← hsum, hrewrite, htotal i, Nat.cast_mul]
    have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hCi_ne : (C i : ℝ) ≠ 0 := by
      intro h0
      have htot0 : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = 0 := by
        rw [htotal i, Nat.cast_mul, h0, mul_zero]
      linarith
    rw [div_eq_inv_mul]
    field_simp [hCi_ne]
  -- Step 3: swap the averages over `σ` and `i` and identify with `uSimplexDepth`.
  have hRHS_eq : (𝔼 σ : Equiv.Perm (Fin n),
        empiricalExpectation (blockSlice d hk_mul (X ∘ σ))
          ((simplexHittingSet d (linftyCoordBox x.ofLp 0)).indicator
            (1 : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ))) =
      (Nat.choose n (d + 1) : ℝ)⁻¹ * ∑ s ∈ S₀, fS s := by
    have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
    calc (𝔼 σ : Equiv.Perm (Fin n),
            empiricalExpectation (blockSlice d hk_mul (X ∘ σ))
              ((simplexHittingSet d (linftyCoordBox x.ofLp 0)).indicator
                (1 : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ)))
        = (∑ σ : Equiv.Perm (Fin n), (k : ℝ)⁻¹ * ∑ i : Fin k, fS (permBlockImage d hk_mul σ i)) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
          rw [Fintype.expect_eq_sum_div_card]
          refine congrArg (· / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) ?_
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp_rw [empiricalExpectation_def, Fintype.card_fin, hind_eq]
      _ = (k : ℝ)⁻¹ * ∑ i : Fin k, 𝔼 σ : Equiv.Perm (Fin n), fS (permBlockImage d hk_mul σ i) := by
          rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]
          refine congrArg ((k : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          exact (Fintype.expect_eq_sum_div_card _).symm
      _ = (Nat.choose n (d + 1) : ℝ)⁻¹ * ∑ s ∈ S₀, fS s := by
          simp_rw [hi_avg]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
  rw [hRHS_eq, uSimplexDepth_def]
  congr 1
  rw [Finset.sum_boole, ← Set.ncard_coe_finset]
  refine congrArg Nat.cast (congrArg Set.ncard ?_)
  ext s
  simp [S₀, Finset.mem_powersetCard]

private def permBlockSigmaEmbedding (d : ℕ) {n k : ℕ} (hk_mul : k * (d + 1) ≤ n)
    (σ : Equiv.Perm (Fin n)) : ((_ : Fin k) × Fin (d + 1)) ↪ Fin n where
  toFun p := σ (blockMap d hk_mul p.1 p.2)
  inj' p₁ p₂ h := by
    have h' := blockMap_injective d hk_mul (a₁ := (p₁.1, p₁.2)) (a₂ := (p₂.1, p₂.2))
      (σ.injective h)
    exact Sigma.ext (congrArg Prod.fst h') (heq_of_eq (congrArg Prod.snd h'))

private lemma measurePreserving_blockSlice_comp_perm (d : ℕ) {n k : ℕ} (hk_mul : k * (d + 1) ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving
      (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ blockSlice d hk_mul (X ∘ σ))
      (Measure.pi fun _ : Fin n ↦ P)
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin (d + 1) ↦ P) :=
  (TauCeti.measurePreserving_piCurry
    (fun (_ : Fin k) (_ : Fin (d + 1)) ↦ P)).comp
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ P)
      (permBlockSigmaEmbedding d hk_mul σ))

/-- Permutation-averaged rational box empirical discrepancy on $k$ disjoint $(d + 1)$-blocks for
samples $X : \mathrm{Fin}\, n \to \mathbb{R}^d$. -/
def uSimplexBoxDiscrepancy (d k : ℕ) {n : ℕ} (hk_mul : k * (d + 1) ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  𝔼 σ : Equiv.Perm (Fin n),
    empiricalSupDiscrepancy (Measure.pi fun _ : Fin (d + 1) ↦ P)
      (indicatorClass (rationalSimplexBoxHits d)) (blockSlice d hk_mul (X ∘ σ))

/-- Definitional expansion of `uSimplexBoxDiscrepancy`. -/
lemma uSimplexBoxDiscrepancy_def (d k : ℕ) {n : ℕ} (hk_mul : k * (d + 1) ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    uSimplexBoxDiscrepancy d k hk_mul P X =
      𝔼 σ : Equiv.Perm (Fin n),
        empiricalSupDiscrepancy (Measure.pi fun _ : Fin (d + 1) ↦ P)
          (indicatorClass (rationalSimplexBoxHits d)) (blockSlice d hk_mul (X ∘ σ)) := by rfl

/-- Nonnegativity of `uSimplexBoxDiscrepancy`. -/
theorem uSimplexBoxDiscrepancy_nonneg (d k : ℕ) {n : ℕ} (hk_mul : k * (d + 1) ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ uSimplexBoxDiscrepancy d k hk_mul P X := by
  rw [uSimplexBoxDiscrepancy_def, Fintype.expect_eq_sum_div_card]
  exact div_nonneg (Finset.sum_nonneg fun σ _ ↦ empiricalSupDiscrepancy_nonneg _ _ _)
    (Nat.cast_nonneg _)

/-- Every rational box indicator is integrable under any product probability measure on
`(d + 1)`-tuples and has pointwise oscillation at most `1`. -/
private lemma integrable_and_osc_indicatorClass_rationalSimplexBoxHits (d : ℕ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] :
    (∀ f ∈ indicatorClass (rationalSimplexBoxHits d),
        Integrable f (Measure.pi fun _ : Fin (d + 1) ↦ P)) ∧
      (∀ f ∈ indicatorClass (rationalSimplexBoxHits d), ∀ a b, |f a - f b| ≤ (1 : ℝ)) := by
  let Q : Measure (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
  refine ⟨fun f hf ↦ ?_, fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b⟩
  have hf_meas : Measurable f := measurable_of_mem_indicatorClass
    (fun _ h ↦ measurableSet_of_mem_rationalSimplexBoxHits h) hf
  exact (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
    (ae_of_all Q fun z ↦ (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf z))

/-- Uniform unit upper bound `uSimplexBoxDiscrepancy d k hk_mul P X ≤ 1` for `1 ≤ k`. -/
theorem uSimplexBoxDiscrepancy_le_one {d n k : ℕ} (hk_pos : 1 ≤ k) (hk_mul : k * (d + 1) ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    uSimplexBoxDiscrepancy d k hk_mul P X ≤ 1 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  obtain ⟨hℱ_int, hℱ_osc⟩ := integrable_and_osc_indicatorClass_rationalSimplexBoxHits d P
  rw [uSimplexBoxDiscrepancy_def]
  calc 𝔼 σ : Equiv.Perm (Fin n),
        empiricalSupDiscrepancy (Measure.pi fun _ : Fin (d + 1) ↦ P)
          (indicatorClass (rationalSimplexBoxHits d)) (blockSlice d hk_mul (X ∘ σ))
      ≤ 𝔼 _σ : Equiv.Perm (Fin n), (1 : ℝ) :=
        Finset.expect_le_expect fun σ _ ↦
          empiricalSupDiscrepancy_le_of_osc _ hℱ_int zero_le_one hℱ_osc _
    _ = 1 := Fintype.expect_const _

/-- Pointwise uniform dominance of $|uSimplexDepth\,d\,x\,X - popSimplexDepth\,d\,x\,P|$ by
`uSimplexBoxDiscrepancy d k hk_mul P X` for every $x \in \mathbb{R}^d$. -/
theorem abs_uSimplexDepth_sub_popSimplexDepth_le_uSimplexBoxDiscrepancy {d n k : ℕ}
    (hk_pos : 1 ≤ k) (hk_mul : k * (d + 1) ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    |uSimplexDepth d x X - popSimplexDepth d x P| ≤ uSimplexBoxDiscrepancy d k hk_mul P X := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  let Q : Measure (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
  let H_x : Set (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :=
    simplexHittingSet d (linftyCoordBox x.ofLp 0)
  obtain ⟨hℱ_int, hℱ_osc⟩ := integrable_and_osc_indicatorClass_rationalSimplexBoxHits d P
  have hpop : popSimplexDepth d x P = Q.real H_x := by
    rw [popSimplexDepth_def]
    congr 1; ext y; simp [H_x]
  rw [expect_perm_eq_uSimplexDepth d hk_pos hk_mul x X, hpop]
  rw [show (𝔼 σ : Equiv.Perm (Fin n),
        empiricalExpectation (blockSlice d hk_mul (X ∘ σ))
          (H_x.indicator (1 : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ))) -
          Q.real H_x =
      𝔼 σ : Equiv.Perm (Fin n),
        (empiricalExpectation (blockSlice d hk_mul (X ∘ σ))
            (H_x.indicator (1 : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ)) -
          Q.real H_x) by
    rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]]
  calc |𝔼 σ : Equiv.Perm (Fin n),
        (empiricalExpectation (blockSlice d hk_mul (X ∘ σ))
            (H_x.indicator (1 : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ)) -
          Q.real H_x)|
      ≤ 𝔼 σ : Equiv.Perm (Fin n),
        |empiricalExpectation (blockSlice d hk_mul (X ∘ σ))
            (H_x.indicator (1 : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ)) -
          Q.real H_x| := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ))]
        exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ ≤ 𝔼 σ : Equiv.Perm (Fin n),
        empiricalSupDiscrepancy Q (indicatorClass (rationalSimplexBoxHits d))
          (blockSlice d hk_mul (X ∘ σ)) := by
        refine Finset.expect_le_expect fun σ _ ↦ ?_
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨H', hH'_mem, hH'_agree, hH'_meas⟩ :=
          exists_rationalSimplexBox_sample_and_measure_approx P (blockSlice d hk_mul (X ∘ σ)) x hε
        have heq_emp :
            empiricalExpectation (blockSlice d hk_mul (X ∘ σ))
                (H_x.indicator (1 : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ)) =
              empiricalExpectation (blockSlice d hk_mul (X ∘ σ))
                (H'.indicator (1 : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ)) := by
          simp only [empiricalExpectation_def]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : blockSlice d hk_mul (X ∘ σ) i ∈ H'
          · have hi0 : blockSlice d hk_mul (X ∘ σ) i ∈ H_x :=
              mem_simplexHittingSet_linftyCoordBox_zero_iff.mpr ((hH'_agree i).mp hi)
            simp [hi, hi0]
          · have hnot : ¬ x ∈ convexHull ℝ (Set.range (blockSlice d hk_mul (X ∘ σ) i)) := fun h ↦
              hi ((hH'_agree i).mpr h)
            have hi0 : blockSlice d hk_mul (X ∘ σ) i ∉ H_x := fun h ↦
              hnot (mem_simplexHittingSet_linftyCoordBox_zero_iff.mp h)
            simp [hi, hi0]
        have hint_H' : ∫ y, H'.indicator (1 : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ) y ∂Q =
            Q.real H' :=
          integral_indicator_one (measurableSet_of_mem_rationalSimplexBoxHits hH'_mem)
        have hdisc_H' :
            |empiricalExpectation (blockSlice d hk_mul (X ∘ σ))
                  (H'.indicator (1 : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ)) -
                Q.real H'| ≤
              empiricalSupDiscrepancy Q (indicatorClass (rationalSimplexBoxHits d))
                (blockSlice d hk_mul (X ∘ σ)) := by
          rw [← hint_H']
          exact abs_sub_le_empiricalSupDiscrepancy
            (bddAbove_empiricalSupDiscrepancy_of_osc Q hℱ_int hℱ_osc _)
            (indicator_mem_indicatorClass hH'_mem)
        have htri := abs_add_le
          (empiricalExpectation (blockSlice d hk_mul (X ∘ σ))
              (H'.indicator (1 : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ)) -
            Q.real H')
          (Q.real H' - Q.real H_x)
        rw [heq_emp]
        have hsum_id :
            (empiricalExpectation (blockSlice d hk_mul (X ∘ σ))
                  (H'.indicator (1 : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ)) -
                Q.real H') +
              (Q.real H' - Q.real H_x) =
            empiricalExpectation (blockSlice d hk_mul (X ∘ σ))
                (H'.indicator (1 : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ)) -
              Q.real H_x := by
          ring
        rw [hsum_id] at htri
        exact htri.trans (add_le_add hdisc_H' hH'_meas)

/-- Borel measurability of `uSimplexBoxDiscrepancy d k hk_mul P`. -/
@[fun_prop]
theorem measurable_uSimplexBoxDiscrepancy (d : ℕ) {n k : ℕ} (hk_mul : k * (d + 1) ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] :
    Measurable (uSimplexBoxDiscrepancy d k hk_mul P) := by
  let Q : Measure (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
  have hW_meas : Measurable
      (empiricalSupDiscrepancy Q (indicatorClass (rationalSimplexBoxHits d)) :
        (Fin k → Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ) :=
    measurable_empiricalSupDiscrepancy Q
      (countable_rationalSimplexBoxHits d).indicatorClass
      fun _ hf ↦ measurable_of_mem_indicatorClass
        (fun _ hH ↦ measurableSet_of_mem_rationalSimplexBoxHits hH) hf
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      Measurable fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
        empiricalSupDiscrepancy Q (indicatorClass (rationalSimplexBoxHits d))
          (blockSlice d hk_mul (X ∘ σ)) := fun σ ↦
    hW_meas.comp (measurePreserving_blockSlice_comp_perm d hk_mul P σ).measurable
  have hsum : Measurable fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ∑ σ : Equiv.Perm (Fin n),
        empiricalSupDiscrepancy Q (indicatorClass (rationalSimplexBoxHits d))
          (blockSlice d hk_mul (X ∘ σ)) :=
    Finset.measurable_sum Finset.univ fun σ _ ↦ hterm σ
  have heq : uSimplexBoxDiscrepancy d k hk_mul P = fun X ↦
      (∑ σ : Equiv.Perm (Fin n),
        empiricalSupDiscrepancy Q (indicatorClass (rationalSimplexBoxHits d))
          (blockSlice d hk_mul (X ∘ σ))) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    ext X
    simp [uSimplexBoxDiscrepancy, Fintype.expect_eq_sum_div_card, Q]
  rw [heq]
  exact hsum.div_const (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

private lemma integral_empiricalSupDiscrepancy_rationalSimplexBoxHits_le (d : ℕ) {k : ℕ}
    (hk_pos : 1 ≤ k) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] :
    let Q : Measure (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
    let M_d : ℕ := 2 ^ d * (d + 1) * Nat.choose (2 * d + 3) d
    ∫ Z : Fin k → Fin (d + 1) → EuclideanSpace ℝ (Fin d),
        empiricalSupDiscrepancy Q (indicatorClass (rationalSimplexBoxHits d)) Z
        ∂(Measure.pi fun _ : Fin k ↦ Q) ≤
      2 * √(2 * (((d + 3 : ℕ) : ℝ) * Real.log ((k : ℝ) * (M_d : ℝ) + 1) + Real.log 2) / k) := by
  intro Q M_d
  have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  have h𝒞_cnt := countable_rationalSimplexBoxHits d
  have h𝒞_ne := rationalSimplexBoxHits_nonempty d
  have hℱ_cnt := h𝒞_cnt.indicatorClass
  have hℱ_meas : ∀ f ∈ indicatorClass (rationalSimplexBoxHits d), Measurable f := fun _ hf ↦
    measurable_of_mem_indicatorClass (fun _ h ↦ measurableSet_of_mem_rationalSimplexBoxHits h) hf
  have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin k) Q hℱ_cnt
    hℱ_meas zero_le_one fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a
  have hrad_int := integrable_absEmpiricalRademacherComplexity_of_bdd (κ := Fin k) Q hℱ_cnt
    hℱ_meas zero_le_one fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a
  have hpt : ∀ Z : Fin k → Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      absEmpiricalRademacherComplexity (indicatorClass (rationalSimplexBoxHits d)) Z ≤
        √(2 * (((d + 3 : ℕ) : ℝ) * Real.log ((k : ℝ) * (M_d : ℝ) + 1) + Real.log 2) / k) :=
    fun Z ↦ by
      have h1 := absEmpiricalRademacherComplexity_indicatorClass_fin_le_of_trace hk_pos h𝒞_ne Z
      have htrace := card_tupleTrace_rationalSimplexBoxHits_le d Z
      have hpos_card : 0 < (tupleTrace (rationalSimplexBoxHits d) Z).card :=
        card_tupleTrace_pos h𝒞_ne Z
      refine h1.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ zero_le_two) (Nat.cast_nonneg k)))
      have hcast : ((tupleTrace (rationalSimplexBoxHits d) Z).card : ℝ) ≤
          ((k : ℝ) * (M_d : ℝ) + 1) ^ (d + 3 : ℕ) := by
        exact_mod_cast htrace
      have hlog := Real.log_le_log (by exact_mod_cast Nat.mul_pos zero_lt_two hpos_card :
          (0 : ℝ) < 2 * (tupleTrace (rationalSimplexBoxHits d) Z).card)
        (mul_le_mul_of_nonneg_left hcast zero_le_two)
      refine hlog.trans_eq ?_
      rw [Real.log_mul two_ne_zero (pow_ne_zero _ (by positivity)), Real.log_pow, add_comm]
  have hrad_le := (integral_mono hrad_int (integrable_const _) hpt).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])
  exact hsym.trans (mul_le_mul_of_nonneg_left hrad_le zero_le_two)

private lemma integral_exp_uSimplexBoxDiscrepancy_le (d : ℕ) {n k : ℕ} (hk_pos : 1 ≤ k)
    (hk_mul : k * (d + 1) ≤ n) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {lam : ℝ} (hlam_pos : 0 < lam) :
    let Q : Measure (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
    let ν : Measure (Fin k → Fin (d + 1) → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ Q
    let W : (Fin k → Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ :=
      empiricalSupDiscrepancy Q (indicatorClass (rationalSimplexBoxHits d))
    let EW : ℝ := ∫ Z, W Z ∂ν
    ∫ X : Fin n → EuclideanSpace ℝ (Fin d),
        Real.exp (lam * (uSimplexBoxDiscrepancy d k hk_mul P X - EW))
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      Real.exp (lam ^ 2 / (8 * k)) := by
  intro Q ν W EW
  have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  let μ : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
  let U : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := uSimplexBoxDiscrepancy d k hk_mul P
  obtain ⟨hℱ_int, hℱ_osc⟩ := integrable_and_osc_indicatorClass_rationalSimplexBoxHits d P
  have hW_meas : Measurable W := measurable_empiricalSupDiscrepancy Q
    (countable_rationalSimplexBoxHits d).indicatorClass
    fun _ hf ↦ measurable_of_mem_indicatorClass
      (fun _ h ↦ measurableSet_of_mem_rationalSimplexBoxHits h) hf
  have hW_bdd : ∀ Z, |W Z| ≤ 1 := fun Z ↦ by
    rw [abs_of_nonneg (empiricalSupDiscrepancy_nonneg Q _ Z)]
    exact empiricalSupDiscrepancy_le_of_osc Q hℱ_int zero_le_one hℱ_osc Z
  have hU_meas : Measurable U := measurable_uSimplexBoxDiscrepancy d hk_mul P
  have hU_bdd : ∀ X, |U X| ≤ 1 := fun X ↦ abs_le.mpr
    ⟨by linarith [uSimplexBoxDiscrepancy_nonneg d k hk_mul P X],
     uSimplexBoxDiscrepancy_le_one hk_pos hk_mul P X⟩
  -- Step 1: bound the block-product MGF via McDiarmid's bounded-difference inequality.
  have hW_bd : HasBoundedDifferences W (fun _ : Fin k ↦ (1 : ℝ) / k) :=
    hasBoundedDifferences_iff.mpr fun _ _ _ hZZ' ↦ by
      simpa [Fintype.card_fin] using
        abs_empiricalSupDiscrepancy_sub_le_of_osc Q hℱ_int zero_le_one hℱ_osc hZZ'
  have hmgf_W : ∫ Z, Real.exp (lam * (W Z - EW)) ∂ν ≤ Real.exp (lam ^ 2 / (8 * k)) := by
    refine (hW_bd.integral_exp_mul_sub_integral_le (fun _ ↦ Q) hW_meas lam).trans_eq ?_
    have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
    have hsum_sq : (∑ _i : Fin k, ((1 : ℝ) / k) ^ 2) = 1 / k := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div, inv_pow]
      field_simp [hk_ne]
    rw [hsum_sq]; congr 1; ring
  -- Step 2: apply Jensen's inequality pointwise to the permutation average `U`.
  have hpt_jensen : ∀ X, Real.exp (lam * (U X - EW)) ≤
      𝔼 σ : Equiv.Perm (Fin n), Real.exp (lam * (W (blockSlice d hk_mul (X ∘ σ)) - EW)) := by
    intro X
    let cN : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹
    have heq_arg : lam * (U X - EW) =
        ∑ σ : Equiv.Perm (Fin n), cN • (lam * (W (blockSlice d hk_mul (X ∘ σ)) - EW)) := by
      dsimp only [U, uSimplexBoxDiscrepancy]
      rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
      change lam * (cN * ∑ σ : Equiv.Perm (Fin n), W (blockSlice d hk_mul (X ∘ σ)) - EW) = _
      simp only [smul_eq_mul]
      have hcN_sum : ∑ _σ : Equiv.Perm (Fin n), cN = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne']
      calc lam * (cN * (∑ σ : Equiv.Perm (Fin n), W (blockSlice d hk_mul (X ∘ σ))) - EW)
          = cN * lam * (∑ σ : Equiv.Perm (Fin n), W (blockSlice d hk_mul (X ∘ σ))) -
              (∑ _σ : Equiv.Perm (Fin n), cN) * (lam * EW) := by
            rw [hcN_sum]; ring
        _ = ∑ σ : Equiv.Perm (Fin n), cN * (lam * (W (blockSlice d hk_mul (X ∘ σ)) - EW)) := by
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [heq_arg]
    have hjen := convexOn_exp.map_sum_le (t := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (w := fun _ : Equiv.Perm (Fin n) ↦ cN)
      (p := fun σ : Equiv.Perm (Fin n) ↦ lam * (W (blockSlice d hk_mul (X ∘ σ)) - EW))
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
      (by simp [cN])
      (fun _ _ ↦ Set.mem_univ _)
    simpa [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum, cN] using hjen
  -- Step 3: integrate over `μ` and pull each permutation back to `ν`.
  have hterm_int : ∀ σ : Equiv.Perm (Fin n),
      Integrable (fun X ↦ Real.exp (lam * (W (blockSlice d hk_mul (X ∘ σ)) - EW))) μ := fun σ ↦ by
    have hmp := measurePreserving_blockSlice_comp_perm d hk_mul P σ
    refine Integrable.of_bound
      ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).measurable.comp
        (hW_meas.comp hmp.measurable)).aestronglyMeasurable
      (Real.exp (lam * (1 + |EW|))) (ae_of_all μ fun X ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have h1 := (abs_le.mp (hW_bdd (blockSlice d hk_mul (X ∘ σ)))).2
    have h2 : -EW ≤ |EW| := neg_le_abs EW
    nlinarith [hlam_pos.le]
  have hU_exp_int : Integrable (fun X ↦ Real.exp (lam * (U X - EW))) μ :=
    Integrable.of_bound
      ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).measurable.comp
        hU_meas).aestronglyMeasurable
      (Real.exp (lam * (1 + |EW|))) (ae_of_all μ fun X ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        have h1 := (abs_le.mp (hU_bdd X)).2
        have h2 : -EW ≤ |EW| := neg_le_abs EW
        nlinarith [hlam_pos.le])
  have havg_int : Integrable (fun X ↦
      𝔼 σ : Equiv.Perm (Fin n), Real.exp (lam * (W (blockSlice d hk_mul (X ∘ σ)) - EW))) μ := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    exact (integrable_finsetSum _ fun σ _ ↦ hterm_int σ).div_const _
  have hint_le := integral_mono hU_exp_int havg_int hpt_jensen
  have havg_eq :
      ∫ X, (𝔼 σ : Equiv.Perm (Fin n),
        Real.exp (lam * (W (blockSlice d hk_mul (X ∘ σ)) - EW))) ∂μ =
      𝔼 σ : Equiv.Perm (Fin n),
        ∫ X, Real.exp (lam * (W (blockSlice d hk_mul (X ∘ σ)) - EW)) ∂μ := by
    simp_rw [Fintype.expect_eq_sum_div_card, integral_div,
      integral_finsetSum _ fun σ _ ↦ hterm_int σ]
  have hW_exp_meas : Measurable fun Z ↦ Real.exp (lam * (W Z - EW)) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).measurable.comp hW_meas
  have heach_le : ∀ σ : Equiv.Perm (Fin n),
      ∫ X, Real.exp (lam * (W (blockSlice d hk_mul (X ∘ σ)) - EW)) ∂μ ≤
        Real.exp (lam ^ 2 / (8 * k)) := fun σ ↦ by
    have hmp := measurePreserving_blockSlice_comp_perm d hk_mul P σ
    have hcomp_eq : ∫ X, Real.exp (lam * (W (blockSlice d hk_mul (X ∘ σ)) - EW)) ∂μ =
        ∫ Z, Real.exp (lam * (W Z - EW)) ∂ν := by
      change ∫ X, (fun Z ↦ Real.exp (lam * (W Z - EW)))
          (blockSlice d hk_mul (X ∘ σ)) ∂μ = _
      dsimp only [μ, ν, Q]
      rw [← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable hW_exp_meas.aestronglyMeasurable]
    rw [hcomp_eq]; exact hmgf_W
  rw [havg_eq] at hint_le
  exact hint_le.trans ((Finset.expect_le_expect fun σ _ ↦ heach_le σ).trans_eq
    (Fintype.expect_const _))

/-- Exponential Hoeffding–McDiarmid concentration tail for `uSimplexBoxDiscrepancy`:
with $k \ge 1$, $k (d + 1) \le n$, and $M_d = 2^d (d + 1) \binom{2d + 3}{d}$,
$P^{\otimes n}\!\left(2 \sqrt{2 \frac{(d + 3) \log(k M_d + 1) + \log 2}{k}} + t \le
\mathrm{uSimplexBoxDiscrepancy}(X)\right) \le e^{-2 k t^2}$. -/
theorem measureReal_uSimplexBoxDiscrepancy_ge_le (d : ℕ) {n k : ℕ} (hk_pos : 1 ≤ k)
    (hk_mul : k * (d + 1) ≤ n) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {t : ℝ} (ht : 0 ≤ t) :
    let M_d : ℕ := 2 ^ d * (d + 1) * Nat.choose (2 * d + 3) d
    (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → EuclideanSpace ℝ (Fin d) |
      2 * √(2 * (((d + 3 : ℕ) : ℝ) * Real.log ((k : ℝ) * (M_d : ℝ) + 1) + Real.log 2) / k) +
          t ≤
        uSimplexBoxDiscrepancy d k hk_mul P X} ≤
      Real.exp (-2 * (k : ℝ) * t ^ 2) := by
  classical
  intro M_d
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let Q : Measure (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
  let ν : Measure (Fin k → Fin (d + 1) → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ Q
  let μ : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
  let W : (Fin k → Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    empiricalSupDiscrepancy Q (indicatorClass (rationalSimplexBoxHits d))
  let EW : ℝ := ∫ Z, W Z ∂ν
  let U : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := uSimplexBoxDiscrepancy d k hk_mul P
  let lam : ℝ := 4 * (k : ℝ) * t
  have hlam_pos : 0 < lam := by positivity
  -- Step 1: bound the expected block discrepancy `EW` and the permutation-averaged MGF.
  have hEW_le : EW ≤
      2 * √(2 * (((d + 3 : ℕ) : ℝ) * Real.log ((k : ℝ) * (M_d : ℝ) + 1) + Real.log 2) / k) :=
    integral_empiricalSupDiscrepancy_rationalSimplexBoxHits_le d hk_pos P
  have hmgf_U : ∫ X, Real.exp (lam * (U X - EW)) ∂μ ≤ Real.exp (lam ^ 2 / (8 * k)) :=
    integral_exp_uSimplexBoxDiscrepancy_le d hk_pos hk_mul P hlam_pos
  -- Step 2: apply Chernoff's bound at `lam = 4 * k * t` to `U - EW`.
  have hU_meas : Measurable U := measurable_uSimplexBoxDiscrepancy d hk_mul P
  have hU_bdd : ∀ X, |U X| ≤ 1 := fun X ↦ abs_le.mpr
    ⟨by linarith [uSimplexBoxDiscrepancy_nonneg d k hk_mul P X],
     uSimplexBoxDiscrepancy_le_one hk_pos hk_mul P X⟩
  have hU_exp_int : Integrable (fun X ↦ Real.exp (lam * (U X - EW))) μ :=
    Integrable.of_bound
      ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).measurable.comp
        hU_meas).aestronglyMeasurable
      (Real.exp (lam * (1 + |EW|))) (ae_of_all μ fun X ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        have h1 := (abs_le.mp (hU_bdd X)).2
        have h2 : -EW ≤ |EW| := neg_le_abs EW
        nlinarith [hlam_pos.le])
  have hmgf_pos : 0 < ∫ X, Real.exp (lam * (U X - EW)) ∂μ := by
    refine lt_of_lt_of_le (Real.exp_pos (-(lam * (1 + |EW|)))) ?_
    calc Real.exp (-(lam * (1 + |EW|)))
        = ∫ _ : Fin n → EuclideanSpace ℝ (Fin d), Real.exp (-(lam * (1 + |EW|))) ∂μ := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ X, Real.exp (lam * (U X - EW)) ∂μ := by
          refine integral_mono (integrable_const _) hU_exp_int fun X ↦ ?_
          rw [Real.exp_le_exp]
          have h1 := (abs_le.mp (hU_bdd X)).1
          have h2 : EW ≤ |EW| := le_abs_self EW
          nlinarith [hlam_pos.le]
  have hlog_mgf : Real.log (∫ X, Real.exp (lam * (U X - EW)) ∂μ) ≤ lam ^ 2 / (8 * k) :=
    (Real.log_le_iff_le_exp hmgf_pos).mpr hmgf_U
  have htail := measureReal_ge_le_exp_of_log_mgf (μ := μ) (hU_meas.sub measurable_const)
    (B := 1 + |EW|) (fun X ↦ (abs_sub _ _).trans (add_le_add (hU_bdd X) le_rfl))
    hlam_pos hlog_mgf (u := t)
  have hsub_ev : {X : Fin n → EuclideanSpace ℝ (Fin d) |
      2 * √(2 * (((d + 3 : ℕ) : ℝ) * Real.log ((k : ℝ) * (M_d : ℝ) + 1) + Real.log 2) / k) + t ≤
        U X} ⊆
      {X | t ≤ U X - EW} := fun X hX ↦ by
    change _ ≤ U X at hX; change t ≤ U X - EW; linarith
  refine (measureReal_mono (μ := μ) hsub_ev).trans (htail.trans_eq ?_)
  congr 1
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
  dsimp only [lam]
  field_simp [hk_ne]; ring

/-- **Uniform exponential concentration inequality for U-statistic simplicial depth**:
for every $d \in \mathbb{N}$, Borel probability measure $P$ on `EuclideanSpace ℝ (Fin d)`, sample
size $n \ge d + 1$ with $k = n / (d + 1)$, and $t \ge 0$, setting
$M_d = 2^d (d + 1) \binom{2d + 3}{d}$,
$P^{\otimes n}\!\left(\exists x,\, 2\sqrt{2\frac{(d+3)\log(k M_d + 1) + \log 2}{k}} + t \le
|\mathrm{uSimplexDepth}\,d\,x\,X - \mathrm{popSimplexDepth}\,d\,x\,P|\right) \le e^{-2 k t^2}$. -/
theorem measureReal_exists_abs_uSimplexDepth_sub_popSimplexDepth_ge_le (d : ℕ) {n : ℕ}
    (hnd : d + 1 ≤ n) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {t : ℝ} (ht : 0 ≤ t) :
    let k : ℕ := n / (d + 1)
    let M_d : ℕ := 2 ^ d * (d + 1) * Nat.choose (2 * d + 3) d
    (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → EuclideanSpace ℝ (Fin d) |
      ∃ x : EuclideanSpace ℝ (Fin d),
        2 * √(2 * (((d + 3 : ℕ) : ℝ) * Real.log ((k : ℝ) * (M_d : ℝ) + 1) + Real.log 2) / k) +
            t ≤
          |uSimplexDepth d x X - popSimplexDepth d x P|} ≤
      Real.exp (-2 * (k : ℝ) * t ^ 2) := by
  intro k M_d
  have hk_pos : 1 ≤ k := Nat.div_pos hnd (Nat.succ_pos d)
  have hk_mul : k * (d + 1) ≤ n := Nat.div_mul_le_self n (d + 1)
  have hsub : {X : Fin n → EuclideanSpace ℝ (Fin d) |
      ∃ x : EuclideanSpace ℝ (Fin d),
        2 * √(2 * (((d + 3 : ℕ) : ℝ) * Real.log ((k : ℝ) * (M_d : ℝ) + 1) + Real.log 2) / k) +
            t ≤
          |uSimplexDepth d x X - popSimplexDepth d x P|} ⊆
      {X : Fin n → EuclideanSpace ℝ (Fin d) |
        2 * √(2 * (((d + 3 : ℕ) : ℝ) * Real.log ((k : ℝ) * (M_d : ℝ) + 1) + Real.log 2) / k) +
            t ≤
          uSimplexBoxDiscrepancy d k hk_mul P X} := fun X ⟨x, hx⟩ ↦
    hx.trans (abs_uSimplexDepth_sub_popSimplexDepth_le_uSimplexBoxDiscrepancy hk_pos hk_mul P X x)
  exact (measureReal_mono hsub).trans
    (measureReal_uSimplexBoxDiscrepancy_ge_le d hk_pos hk_mul P ht)

end UProcessConcentration

/-! ### 2. `[Nontrivial]` Planar Euclidean Witness -/

section Witnesses

/-- Private `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` verifying non-degeneracy of
simplicial depth and uniform exponential convergence for a symmetric two-point Borel probability
measure with `popSimplexDepth 2 0 P = 3 / 4 > 0`. -/
private theorem exists_nontrivial_euclidean_simplex_vc_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    Nontrivial E₂ ∧
      Module.finrank ℝ E₂ = 2 ∧
      ∃ (P : Measure E₂) (x₀ : E₂),
        IsProbabilityMeasure P ∧
        0 < popSimplexDepth 2 x₀ P ∧
        ∀ {n : ℕ}, 3 ≤ n → ∀ {t : ℝ}, 0 ≤ t →
          let k : ℕ := n / 3
          let M₂ : ℕ := 2 ^ 2 * 3 * Nat.choose 7 2
          (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → E₂ |
            ∃ x : E₂,
              2 * √(2 * (5 * Real.log ((k : ℝ) * (M₂ : ℝ) + 1) + Real.log 2) / k) + t ≤
                |uSimplexDepth 2 x X - popSimplexDepth 2 x P|} ≤
            Real.exp (-2 * (k : ℝ) * t ^ 2) := by
  intro E₂
  have hfinrank : Module.finrank ℝ E₂ = 2 := by simp [E₂]
  let e₀ : E₂ := EuclideanSpace.single 0 (1 : ℝ)
  let P : Measure E₂ :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (-e₀) + (2⁻¹ : ℝ≥0∞) • Measure.dirac e₀
  have hP_univ : P Set.univ = 1 := by simp [P, ENNReal.inv_two_add_inv_two]
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have he0_0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have he0_ne0 : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : E₂ ↦ z.ofLp 0) h
    simp [he0_0] at h0
  have he0_ne_neg : (-e₀ : E₂) ≠ e₀ := fun h ↦ by
    have h0 : -(e₀.ofLp 0) = e₀.ofLp 0 := congrArg (fun z : E₂ ↦ z.ofLp 0) h
    linarith [he0_0]
  let S : Set E₂ := {-e₀, e₀}
  let Q : Measure (Fin 3 → E₂) := Measure.pi fun _ ↦ P
  let A : Set (Fin 3 → E₂) := {y | (0 : E₂) ∈ convexHull ℝ (Set.range y)}
  let U_S : Set (Fin 3 → E₂) := Set.univ.pi fun _ ↦ S
  let y_pos : Fin 3 → E₂ := fun _ ↦ e₀
  let y_neg : Fin 3 → E₂ := fun _ ↦ -e₀
  have hS_meas : MeasurableSet S := (MeasurableSet.singleton e₀).insert (-e₀)
  have hP_e0 : P {e₀} = 2⁻¹ := by
    have hmem : (-e₀ : E₂) ∉ ({e₀} : Set E₂) := by simpa using he0_ne_neg
    simp [P, Measure.dirac_apply' _ (MeasurableSet.singleton e₀), hmem]
  have hP_neg_e0 : P {-e₀} = 2⁻¹ := by
    have hmem : (e₀ : E₂) ∉ ({-e₀} : Set E₂) := by simpa using he0_ne_neg.symm
    simp [P, Measure.dirac_apply' _ (MeasurableSet.singleton (-e₀)), hmem]
  have hP_Sc : P Sᶜ = 0 := by
    simp [P, Measure.dirac_apply' _ hS_meas.compl, S]
  have hP_S : P S = 1 := by
    rw [← compl_compl S, measure_compl hS_meas.compl (measure_ne_top P Sᶜ), hP_univ, hP_Sc,
      tsub_zero]
  have hU_S_meas : MeasurableSet U_S := MeasurableSet.univ_pi fun _ ↦ hS_meas
  have hQ_US : Q U_S = 1 := by rw [Measure.pi_pi, hP_S]; simp
  have hQ_US_real : Q.real U_S = 1 := by simp [measureReal_def, hQ_US]
  have hQ_USc : Q U_Sᶜ = 0 := by
    have : IsProbabilityMeasure Q := Measure.pi.instIsProbabilityMeasure _
    rw [measure_compl hU_S_meas (measure_ne_top Q U_S), measure_univ, hQ_US, tsub_self]
  have hy_ne : y_neg ≠ y_pos := fun h ↦ he0_ne_neg (congrFun h 0)
  have hQ_y_pos : Q.real {y_pos} = 8⁻¹ := by
    have hsing : ({y_pos} : Set (Fin 3 → E₂)) = Set.univ.pi fun _ ↦ {e₀} := by
      ext y; simp [Set.mem_pi, funext_iff, y_pos]
    rw [measureReal_def, hsing, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hP_e0, ENNReal.toReal_pow, ENNReal.toReal_inv]
    norm_num
  have hQ_y_neg : Q.real {y_neg} = 8⁻¹ := by
    have hsing : ({y_neg} : Set (Fin 3 → E₂)) = Set.univ.pi fun _ ↦ {-e₀} := by
      ext y; simp [Set.mem_pi, funext_iff, y_neg]
    rw [measureReal_def, hsing, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hP_neg_e0, ENNReal.toReal_pow, ENNReal.toReal_inv]
    norm_num
  have hB_sub : ({y_neg, y_pos} : Set (Fin 3 → E₂)) ⊆ U_S := by
    rintro y (rfl | rfl) a _
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hB_meas : MeasurableSet ({y_neg, y_pos} : Set (Fin 3 → E₂)) :=
    (MeasurableSet.singleton y_pos).insert y_neg
  have hAU_eq : A ∩ U_S = U_S \ {y_neg, y_pos} := by
    ext y
    constructor
    · rintro ⟨hyA, hyU⟩
      refine ⟨hyU, fun hyB ↦ ?_⟩
      rcases hyB with rfl | rfl
      · change (0 : E₂) ∈ convexHull ℝ (Set.range y_neg) at hyA
        have hrange : Set.range y_neg = {-e₀} := Set.range_const
        rw [hrange, convexHull_singleton] at hyA
        exact he0_ne0 (neg_eq_zero.mp hyA.symm)
      · change (0 : E₂) ∈ convexHull ℝ (Set.range y_pos) at hyA
        have hrange : Set.range y_pos = {e₀} := Set.range_const
        rw [hrange, convexHull_singleton] at hyA
        exact he0_ne0 hyA.symm
    · rintro ⟨hyU, hyB⟩
      refine ⟨?_, hyU⟩
      change (0 : E₂) ∈ convexHull ℝ (Set.range y)
      have hne_neg : ∃ a : Fin 3, y a ≠ -e₀ := by
        by_contra h; push Not at h; exact hyB (Or.inl (funext h))
      have hne_pos : ∃ b : Fin 3, y b ≠ e₀ := by
        by_contra h; push Not at h; exact hyB (Or.inr (funext h))
      obtain ⟨a, ha⟩ := hne_neg
      obtain ⟨b, hb⟩ := hne_pos
      have hya : y a = e₀ := (hyU a (Set.mem_univ a)).resolve_left ha
      have hyb : y b = -e₀ := (hyU b (Set.mem_univ b)).resolve_right hb
      have h0_eq : (0 : E₂) = (2⁻¹ : ℝ) • y a + (2⁻¹ : ℝ) • y b := by
        rw [hya, hyb, smul_neg, add_neg_cancel]
      rw [h0_eq]
      exact (convex_convexHull ℝ (Set.range y))
        (subset_convexHull ℝ _ (Set.mem_range_self a))
        (subset_convexHull ℝ _ (Set.mem_range_self b))
        (by norm_num) (by norm_num) (by norm_num)
  have hQ_AU : Q.real (A ∩ U_S) = 3 / 4 := by
    rw [hAU_eq, measureReal_sdiff hB_sub hB_meas (measure_ne_top Q _), hQ_US_real]
    have hQ_B : Q.real {y_neg, y_pos} = 4⁻¹ := by
      have hdisj : Disjoint ({y_neg} : Set (Fin 3 → E₂)) {y_pos} :=
        Set.disjoint_singleton.mpr hy_ne
      rw [Set.insert_eq, measureReal_union hdisj (MeasurableSet.singleton y_pos),
        hQ_y_neg, hQ_y_pos]
      norm_num
    rw [hQ_B]
    norm_num
  have hQ_A : Q.real A = 3 / 4 := by
    have hadd := measureReal_inter_add_sdiff (s := A) hU_S_meas (μ := Q)
    have hdiff0 : Q (A \ U_S) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hQ_USc
    have hdiff0_real : Q.real (A \ U_S) = 0 := by simp [measureReal_def, hdiff0]
    rw [hdiff0_real, add_zero] at hadd
    exact hadd.symm.trans hQ_AU
  have hpop : popSimplexDepth 2 (0 : E₂) P = 3 / 4 := by
    rw [popSimplexDepth_def]; exact hQ_A
  refine ⟨inferInstance, hfinrank, P, 0, hP_prob, by linarith, fun {n} hn {t} ht ↦ ?_⟩
  simpa using measureReal_exists_abs_uSimplexDepth_sub_popSimplexDepth_ge_le 2 hn P ht

end Witnesses

end PaperLib.ProbabilityTheory
