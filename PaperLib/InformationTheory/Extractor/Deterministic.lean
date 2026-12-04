module

public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.InformationTheory.Extractor.Basic
public import PaperLib.InformationTheory.Cryptography.RandomnessExtractor.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.FieldTheory.Finiteness

/-!
# Deterministic Extractors, Conditioning Approximation, and Affine Sources

Reusable finite-alphabet foundations for deterministic and seeded randomness extractors over
arbitrary classes of source distributions (`InformationTheory.IsDetExtractor`,
`InformationTheory.IsSeededClassExtractor`), the max-event characterization of statistical
distance (`InformationTheory.pmfFinsetProb`, `InformationTheory.statisticalDistance_eq_sup_finset`),
the data-processing inequality (`InformationTheory.statisticalDistance_map_le`), conditional
second-coordinate distributions (`InformationTheory.condSndPMF`), product-distribution
statistical distance identities, the conditioning approximation lemma
(`InformationTheory.statisticalDistance_le_of_condSndPMF`), the min-entropy equivalence bridge
(`InformationTheory.isKSource_iff_isMinEntropySource`), and affine sources over finite fields
(`InformationTheory.IsAffineSource`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Event probabilities and statistical distance:
  `pmfFinsetProb`, `pmfFinsetProb_def`, `pmfFinsetProb_empty`, `pmfFinsetProb_nonneg`,
  `pmfFinsetProb_le_one`, `pmfFinsetProb_univ`, `pmfFinsetProb_compl`, `pmfFinsetProb_map`,
  `abs_pmfFinsetProb_sub_le_statisticalDistance`,
  `exists_finset_abs_pmfFinsetProb_sub_eq_statisticalDistance`,
  `statisticalDistance_eq_sup_finset`.
- Data-processing inequality:
  `statisticalDistance_map_le`, `statisticalDistance_map_le_of_le`.
- Conditional distributions, products, and conditioning approximation:
  `condSndPMF`, `condSndPMF_def`, `condSndPMF_apply`, `toReal_condSndPMF_apply`,
  `mul_toReal_condSndPMF_apply`, `support_condSndPMF`, `condSndPMF_prod`,
  `statisticalDistance_prod_left`, `statisticalDistance_prod_right`,
  `statisticalDistance_prod_le`, `statisticalDistance_le_of_condSndPMF`.
- Min-entropy equivalence bridge:
  `isKSource_iff_isMinEntropySource`.
- Deterministic and seeded extractors for general source classes:
  `uniformBitString`, `uniformBitString_def`, `uniformBitString_apply`,
  `IsDetExtractor`, `isDetExtractor_def`, `isDetExtractor_iff`, `IsDetExtractor.mono`,
  `IsDetExtractor.of_subset`, `IsDetExtractor.convexComb`,
  `IsSeededClassExtractor`, `isSeededClassExtractor_def`, `isSeededClassExtractor_iff`,
  `IsSeededClassExtractor.mono`, `IsSeededClassExtractor.of_subset`,
  `isSeededClassExtractor_kSource_iff_isWeakExtractor`.
- Affine sources over finite fields:
  `IsAffineSource`, `isAffineSource_def`, `isAffineSource_iff`,
  `isKSource_of_isAffineSource`, `exists_isAffineSource`.
- Non-vacuity and sharpness witnesses:
  `exists_nontrivial_isDetExtractor_affineSource`, `not_isDetExtractor_const_of_nontrivial`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace InformationTheory

/-! ### Event probabilities and max-event characterization of statistical distance -/

section EventProb

/-- Real-valued probability mass assigned by a distribution `D : PMF α` to a finite event
`A : Finset α`, given by `∑ a ∈ A, (D a).toReal`. -/
def pmfFinsetProb {α : Type*} (D : PMF α) (A : Finset α) : ℝ :=
  ∑ a ∈ A, (D a).toReal

/-- Definitional unfolding of `InformationTheory.pmfFinsetProb`. -/
theorem pmfFinsetProb_def {α : Type*} (D : PMF α) (A : Finset α) :
    pmfFinsetProb D A = ∑ a ∈ A, (D a).toReal := by
  rfl

/-- The probability mass of the empty event is zero. -/
@[simp, grind =]
theorem pmfFinsetProb_empty {α : Type*} (D : PMF α) : pmfFinsetProb D ∅ = 0 := by
  rw [pmfFinsetProb_def, Finset.sum_empty]

/-- Event probabilities are nonnegative. -/
theorem pmfFinsetProb_nonneg {α : Type*} (D : PMF α) (A : Finset α) :
    0 ≤ pmfFinsetProb D A := by
  rw [pmfFinsetProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Event probabilities are at most `1`. -/
theorem pmfFinsetProb_le_one {α : Type*} (D : PMF α) (A : Finset α) :
    pmfFinsetProb D A ≤ 1 := by
  rw [pmfFinsetProb_def, ← ENNReal.toReal_sum fun a _ ↦ D.apply_ne_top a]
  calc
    (∑ a ∈ A, D a).toReal ≤ (∑' a, D a).toReal :=
      ENNReal.toReal_mono (by rw [D.tsum_coe]; exact ENNReal.one_ne_top) (sum_le_tsum A)
    _ = 1 := by rw [D.tsum_coe, ENNReal.toReal_one]

/-- On a finite alphabet, the probability mass of `Finset.univ` is `1`. -/
@[simp]
theorem pmfFinsetProb_univ {α : Type*} [Fintype α] (D : PMF α) :
    pmfFinsetProb D Finset.univ = 1 := by
  rw [pmfFinsetProb_def]
  exact D.sum_toReal_eq_one

/-- Complement law for finite event probabilities: `ℙ[Aᶜ] = 1 - ℙ[A]`. -/
theorem pmfFinsetProb_compl {α : Type*} [Fintype α] [DecidableEq α]
    (D : PMF α) (A : Finset α) :
    pmfFinsetProb D Aᶜ = 1 - pmfFinsetProb D A := by
  have hsum : pmfFinsetProb D A + pmfFinsetProb D Aᶜ = 1 := by
    rw [pmfFinsetProb_def, pmfFinsetProb_def, Finset.sum_add_sum_compl]
    exact D.sum_toReal_eq_one
  linarith

/-- Pushforward event probability equals the preimage event probability. -/
theorem pmfFinsetProb_map {α β : Type*} [Fintype α] [DecidableEq β]
    (D : PMF α) (f : α → β) (B : Finset β) :
    pmfFinsetProb (D.map f) B = pmfFinsetProb D (Finset.univ.filter fun a ↦ f a ∈ B) := by
  classical
  rw [pmfFinsetProb_def, pmfFinsetProb_def]
  have hpt : ∀ b : β, ((D.map f) b).toReal = ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b),
      (D a).toReal := by
    intro b
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦ by
      split_ifs
      · exact D.apply_ne_top a
      · exact ENNReal.zero_ne_top]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : f a = b
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hpt]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext a
    simp
  · intro b₁ _ b₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    exact hne (ha₁.symm.trans ha₂)

/-- The difference in event probabilities between `D` and `D'` is bounded above by their
statistical distance. -/
theorem abs_pmfFinsetProb_sub_le_statisticalDistance {α : Type*} [Fintype α]
    (D D' : PMF α) (A : Finset α) :
    |pmfFinsetProb D A - pmfFinsetProb D' A| ≤ Computability.statisticalDistance D D' := by
  classical
  have hdiffA : pmfFinsetProb D A - pmfFinsetProb D' A =
      ∑ a ∈ A, ((D a).toReal - (D' a).toReal) := by
    rw [pmfFinsetProb_def, pmfFinsetProb_def, Finset.sum_sub_distrib]
  have hdiffC : pmfFinsetProb D Aᶜ - pmfFinsetProb D' Aᶜ =
      -(pmfFinsetProb D A - pmfFinsetProb D' A) := by
    rw [pmfFinsetProb_compl, pmfFinsetProb_compl]
    ring
  have hleA : |pmfFinsetProb D A - pmfFinsetProb D' A| ≤
      ∑ a ∈ A, |(D a).toReal - (D' a).toReal| := by
    rw [hdiffA]
    exact Finset.abs_sum_le_sum_abs _ _
  have hleC : |pmfFinsetProb D A - pmfFinsetProb D' A| ≤
      ∑ a ∈ Aᶜ, |(D a).toReal - (D' a).toReal| := by
    rw [← abs_neg, ← hdiffC, pmfFinsetProb_def, pmfFinsetProb_def, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [Computability.statisticalDistance_def]
  have htot : ∑ a ∈ A, |(D a).toReal - (D' a).toReal| +
      ∑ a ∈ Aᶜ, |(D a).toReal - (D' a).toReal| =
      ∑ a : α, |(D a).toReal - (D' a).toReal| :=
    Finset.sum_add_sum_compl A _
  linarith

/-- There exists an event `A : Finset α` achieving the statistical distance between `D` and
`D'`. -/
theorem exists_finset_abs_pmfFinsetProb_sub_eq_statisticalDistance {α : Type*} [Fintype α]
    (D D' : PMF α) :
    ∃ A : Finset α,
      |pmfFinsetProb D A - pmfFinsetProb D' A| = Computability.statisticalDistance D D' := by
  classical
  refine ⟨Finset.univ.filter fun x : α ↦ (D' x).toReal ≤ (D x).toReal, ?_⟩
  have hval : pmfFinsetProb D (Finset.univ.filter fun x : α ↦ (D' x).toReal ≤ (D x).toReal) -
      pmfFinsetProb D' (Finset.univ.filter fun x : α ↦ (D' x).toReal ≤ (D x).toReal) =
      Computability.statisticalDistance D D' := by
    rw [pmfFinsetProb_def, pmfFinsetProb_def, ← Finset.sum_sub_distrib,
      ← Computability.statisticalDistance_eq_sum_pos]
  rw [hval, abs_of_nonneg (Computability.statisticalDistance_nonneg D D')]

/-- Max-event characterization of statistical distance on a finite alphabet:
`Δ(D, D') = max_{A ⊆ α} |ℙ_D[A] - ℙ_{D'}[A]|`. -/
theorem statisticalDistance_eq_sup_finset {α : Type*} [Fintype α] (D D' : PMF α) :
    Computability.statisticalDistance D D' =
      Finset.univ.sup' Finset.univ_nonempty
        (fun A : Finset α ↦ |pmfFinsetProb D A - pmfFinsetProb D' A|) := by
  apply le_antisymm
  · obtain ⟨A, hA⟩ := exists_finset_abs_pmfFinsetProb_sub_eq_statisticalDistance D D'
    rw [← hA]
    exact Finset.le_sup' (f := fun A : Finset α ↦ |pmfFinsetProb D A - pmfFinsetProb D' A|)
      (Finset.mem_univ A)
  · exact Finset.sup'_le _ _ fun A _ ↦ abs_pmfFinsetProb_sub_le_statisticalDistance D D' A

end EventProb

/-! ### Data-processing inequality -/

section DataProcessing

/-- Data-processing inequality for deterministic post-processing: applying any function `f`
cannot increase statistical distance. -/
theorem statisticalDistance_map_le {α β : Type*} [Fintype α] [Fintype β]
    (D D' : PMF α) (f : α → β) :
    Computability.statisticalDistance (D.map f) (D'.map f) ≤
      Computability.statisticalDistance D D' := by
  have h1 : D.map f = D.bind (PMF.pure ∘ f) := (PMF.bind_pure_comp f D).symm
  have h2 : D'.map f = D'.bind (PMF.pure ∘ f) := (PMF.bind_pure_comp f D').symm
  rw [h1, h2]
  exact Computability.statisticalDistance_bind_le D D' (PMF.pure ∘ f)

/-- Monotonicity corollary of the data-processing inequality. -/
theorem statisticalDistance_map_le_of_le {α β : Type*} [Fintype α] [Fintype β]
    {D D' : PMF α} {ε : ℝ} (h : Computability.statisticalDistance D D' ≤ ε) (f : α → β) :
    Computability.statisticalDistance (D.map f) (D'.map f) ≤ ε :=
  (statisticalDistance_map_le D D' f).trans h

end DataProcessing

/-! ### Conditional second-coordinate distributions and conditioning approximation -/

section Conditioning

/-- Conditional probability mass function of the second coordinate given `Prod.fst = a`,
defined for `a ∈ (D.map Prod.fst).support` by filtering `D` on `{z : α × β | z.1 = a}` and
mapping by `Prod.snd`. -/
def condSndPMF {α β : Type*} (D : PMF (α × β)) (a : α)
    (ha : a ∈ (D.map Prod.fst).support) : PMF β :=
  (D.filter {z : α × β | z.1 = a} (by
    obtain ⟨z, hz, hza⟩ := (PMF.mem_support_map_iff Prod.fst D a).1 ha
    exact ⟨z, hza, hz⟩)).map Prod.snd

/-- Definitional unfolding of `InformationTheory.condSndPMF`. -/
theorem condSndPMF_def {α β : Type*} (D : PMF (α × β)) (a : α)
    (ha : a ∈ (D.map Prod.fst).support) :
    condSndPMF D a ha =
      (D.filter {z : α × β | z.1 = a} (by
        obtain ⟨z, hz, hza⟩ := (PMF.mem_support_map_iff Prod.fst D a).1 ha
        exact ⟨z, hza, hz⟩)).map Prod.snd := by
  rfl

/-- Pointwise evaluation of `condSndPMF D a ha` at `b : β`. -/
@[simp, grind =]
theorem condSndPMF_apply {α β : Type*} (D : PMF (α × β)) (a : α)
    (ha : a ∈ (D.map Prod.fst).support) (b : β) :
    condSndPMF D a ha b = D (a, b) / (D.map Prod.fst) a := by
  classical
  rw [condSndPMF_def, PMF.map_apply, tsum_eq_single (a, b) fun z hz ↦ by
    by_cases hb : b = z.2
    · have hza : z.1 ≠ a := fun h ↦ hz (Prod.ext h hb.symm)
      simp [hza]
    · simp [hb]]
  rw [PMF.filter_apply, Set.indicator_of_mem (rfl : (a, b).1 = a), div_eq_mul_inv]
  have hden : (∑' z, ({z : α × β | z.1 = a}).indicator D z) = (D.map Prod.fst) a := by
    rw [PMF.map_apply]
    refine tsum_congr fun z ↦ ?_
    by_cases hza : z.1 = a
    · simp [hza]
    · simp [hza, Ne.symm hza]
  simp [hden]

/-- Real-valued pointwise evaluation of `condSndPMF D a ha` at `b : β`. -/
theorem toReal_condSndPMF_apply {α β : Type*} (D : PMF (α × β)) (a : α)
    (ha : a ∈ (D.map Prod.fst).support) (b : β) :
    (condSndPMF D a ha b).toReal = (D (a, b)).toReal / ((D.map Prod.fst) a).toReal := by
  rw [condSndPMF_apply, ENNReal.toReal_div]

/-- Chain rule for real-valued probabilities: `ℙ[X = a] · ℙ[Y = b | X = a] = ℙ[X = a, Y = b]`. -/
theorem mul_toReal_condSndPMF_apply {α β : Type*} (D : PMF (α × β)) (a : α)
    (ha : a ∈ (D.map Prod.fst).support) (b : β) :
    ((D.map Prod.fst) a).toReal * (condSndPMF D a ha b).toReal = (D (a, b)).toReal := by
  have hne : ((D.map Prod.fst) a).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(PMF.mem_support_iff _ _).mp ha, (D.map Prod.fst).apply_ne_top a⟩
  rw [toReal_condSndPMF_apply, mul_div_cancel₀ _ hne]

/-- The support of `condSndPMF D a ha` is `{b : β | (a, b) ∈ D.support}`. -/
@[simp]
theorem support_condSndPMF {α β : Type*} (D : PMF (α × β)) (a : α)
    (ha : a ∈ (D.map Prod.fst).support) :
    (condSndPMF D a ha).support = {b : β | (a, b) ∈ D.support} := by
  ext b
  rw [PMF.mem_support_iff, condSndPMF_apply, ne_eq, ENNReal.div_eq_zero_iff, not_or,
    Set.mem_ofPred_eq, PMF.mem_support_iff]
  exact and_iff_left ((D.map Prod.fst).apply_ne_top a)

private lemma map_fst_prod {α β : Type*} (D₁ : PMF α) (D₂ : PMF β) :
    (D₁.prod D₂).map Prod.fst = D₁ := by
  classical
  ext a
  rw [PMF.map_apply]
  have hsum : (∑' z : α × β, if a = z.1 then D₁ z.1 * D₂ z.2 else 0) =
      ∑' b : β, D₁ a * D₂ b := by
    rw [tsum_prod']
    rw [tsum_eq_single a fun a' ha' ↦ by simp [Ne.symm ha']]
    simp
  simpa [PMF.prod_apply, ENNReal.tsum_mul_left, D₂.tsum_coe] using hsum

/-- Conditioning a product distribution `D₁.prod D₂` on any first coordinate in the support
recovers `D₂`. -/
theorem condSndPMF_prod {α β : Type*} (D₁ : PMF α) (D₂ : PMF β) (a : α)
    (ha : a ∈ ((D₁.prod D₂).map Prod.fst).support) :
    condSndPMF (D₁.prod D₂) a ha = D₂ := by
  ext b
  have hfst : ((D₁.prod D₂).map Prod.fst) a = D₁ a :=
    DFunLike.congr_fun (map_fst_prod D₁ D₂) a
  have hne0 : D₁ a ≠ 0 := by
    rw [← hfst]
    exact (PMF.mem_support_iff _ _).mp ha
  rw [condSndPMF_apply, PMF.prod_apply, hfst, div_eq_mul_inv, mul_comm (D₁ a), mul_assoc,
    ENNReal.mul_inv_cancel hne0 (D₁.apply_ne_top a), mul_one]

/-- Statistical distance between products with a common right factor equals the distance
between the left factors. -/
theorem statisticalDistance_prod_left {α β : Type*} [Fintype α] [Fintype β]
    (P₁ Q₁ : PMF α) (R : PMF β) :
    Computability.statisticalDistance (P₁.prod R) (Q₁.prod R) =
      Computability.statisticalDistance P₁ Q₁ := by
  rw [Computability.statisticalDistance_def, Computability.statisticalDistance_def,
    Fintype.sum_prod_type]
  congr 1
  calc
    ∑ a : α, ∑ b : β, |((P₁.prod R) (a, b)).toReal - ((Q₁.prod R) (a, b)).toReal|
        = ∑ a : α, ∑ b : β, |(P₁ a).toReal - (Q₁ a).toReal| * (R b).toReal := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [PMF.prod_apply, PMF.prod_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ← sub_mul,
            abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = ∑ a : α, |(P₁ a).toReal - (Q₁ a).toReal| * ∑ b : β, (R b).toReal := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ a : α, |(P₁ a).toReal - (Q₁ a).toReal| := by
          simp [R.sum_toReal_eq_one]

/-- Statistical distance between products with a common left factor equals the distance
between the right factors. -/
theorem statisticalDistance_prod_right {α β : Type*} [Fintype α] [Fintype β]
    (R : PMF α) (P₂ Q₂ : PMF β) :
    Computability.statisticalDistance (R.prod P₂) (R.prod Q₂) =
      Computability.statisticalDistance P₂ Q₂ := by
  rw [Computability.statisticalDistance_def, Computability.statisticalDistance_def,
    Fintype.sum_prod_type]
  congr 1
  calc
    ∑ a : α, ∑ b : β, |((R.prod P₂) (a, b)).toReal - ((R.prod Q₂) (a, b)).toReal|
        = ∑ a : α, ∑ b : β, (R a).toReal * |(P₂ b).toReal - (Q₂ b).toReal| := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [PMF.prod_apply, PMF.prod_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub,
            abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = (∑ a : α, (R a).toReal) * ∑ b : β, |(P₂ b).toReal - (Q₂ b).toReal| := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ b : β, |(P₂ b).toReal - (Q₂ b).toReal| := by
          simp [R.sum_toReal_eq_one]

/-- Subadditivity of statistical distance under product distributions. -/
theorem statisticalDistance_prod_le {α β : Type*} [Fintype α] [Fintype β]
    (P₁ Q₁ : PMF α) (P₂ Q₂ : PMF β) :
    Computability.statisticalDistance (P₁.prod P₂) (Q₁.prod Q₂) ≤
      Computability.statisticalDistance P₁ Q₁ + Computability.statisticalDistance P₂ Q₂ := by
  calc
    Computability.statisticalDistance (P₁.prod P₂) (Q₁.prod Q₂)
        ≤ Computability.statisticalDistance (P₁.prod P₂) (Q₁.prod P₂) +
          Computability.statisticalDistance (Q₁.prod P₂) (Q₁.prod Q₂) :=
      Computability.statisticalDistance_triangle _ _ _
    _ = Computability.statisticalDistance P₁ Q₁ + Computability.statisticalDistance P₂ Q₂ := by
      rw [statisticalDistance_prod_left, statisticalDistance_prod_right]

private lemma sum_toReal_snd_eq_fst {α β : Type*} [Fintype β] (D : PMF (α × β)) (a : α) :
    ∑ b : β, (D (a, b)).toReal = ((D.map Prod.fst) a).toReal := by
  rw [← ENNReal.toReal_sum fun b _ ↦ D.apply_ne_top (a, b), PMF.map_fst_apply_fintype]

private lemma cond_slice_le_of_mem {α β : Type*} [Fintype β]
    (D : PMF (α × β)) (D₂' : PMF β) {a : α} {ε₂ : ℝ}
    (hcond : ∀ ha : a ∈ (D.map Prod.fst).support,
      Computability.statisticalDistance (condSndPMF D a ha) D₂' ≤ ε₂) :
    (1 / 2 : ℝ) * ∑ b : β, |(D (a, b)).toReal - ((D.map Prod.fst) a).toReal * (D₂' b).toReal| ≤
      ((D.map Prod.fst) a).toReal * ε₂ := by
  by_cases ha : a ∈ (D.map Prod.fst).support
  · have hEq : (1 / 2 : ℝ) *
        ∑ b : β, |(D (a, b)).toReal - ((D.map Prod.fst) a).toReal * (D₂' b).toReal| =
        ((D.map Prod.fst) a).toReal *
          Computability.statisticalDistance (condSndPMF D a ha) D₂' := by
      rw [Computability.statisticalDistance_def]
      have hsum : ∑ b : β, |(D (a, b)).toReal - ((D.map Prod.fst) a).toReal * (D₂' b).toReal| =
          ((D.map Prod.fst) a).toReal *
            ∑ b : β, |(condSndPMF D a ha b).toReal - (D₂' b).toReal| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← mul_toReal_condSndPMF_apply D a ha b, ← mul_sub, abs_mul,
          abs_of_nonneg ENNReal.toReal_nonneg]
      rw [hsum]
      ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (hcond ha) ENNReal.toReal_nonneg
  · have hzero : (D.map Prod.fst) a = 0 := by
      rwa [PMF.mem_support_iff, not_not] at ha
    have hzero' : ∀ b : β, D (a, b) = 0 := by
      intro b
      have hsum0 : ∑ b' : β, D (a, b') = 0 := by
        rw [← PMF.map_fst_apply_fintype, hzero]
      exact (Finset.sum_eq_zero_iff.mp hsum0) b (Finset.mem_univ b)
    simp [hzero, hzero']

private lemma cond_slice_le_marginal {α β : Type*} [Fintype β]
    (D : PMF (α × β)) (D₂' : PMF β) (a : α) :
    (1 / 2 : ℝ) * ∑ b : β, |(D (a, b)).toReal - ((D.map Prod.fst) a).toReal * (D₂' b).toReal| ≤
      ((D.map Prod.fst) a).toReal := by
  have htri : ∑ b : β, |(D (a, b)).toReal - ((D.map Prod.fst) a).toReal * (D₂' b).toReal| ≤
      ∑ b : β, ((D (a, b)).toReal + ((D.map Prod.fst) a).toReal * (D₂' b).toReal) := by
    refine Finset.sum_le_sum fun b _ ↦ ?_
    calc
      |(D (a, b)).toReal - ((D.map Prod.fst) a).toReal * (D₂' b).toReal|
          ≤ |(D (a, b)).toReal| + |((D.map Prod.fst) a).toReal * (D₂' b).toReal| :=
        abs_sub _ _
      _ = (D (a, b)).toReal + ((D.map Prod.fst) a).toReal * (D₂' b).toReal := by
        rw [abs_of_nonneg ENNReal.toReal_nonneg,
          abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  have hsum : ∑ b : β, ((D (a, b)).toReal + ((D.map Prod.fst) a).toReal * (D₂' b).toReal) =
      2 * ((D.map Prod.fst) a).toReal := by
    rw [Finset.sum_add_distrib, sum_toReal_snd_eq_fst, ← Finset.mul_sum, D₂'.sum_toReal_eq_one,
      mul_one, two_mul]
  linarith

/-- Conditioning approximation lemma: if a high-probability set `T` of first-coordinate values
satisfies `ℙ[X ∈ T] ≥ 1 - ε₁` and for every `a ∈ T` in the support of `X`, the conditional
distribution `Y | X = a` is `ε₂`-close to `D₂'` (with `0 ≤ ε₂`), then `(X, Y)` is
`(ε₁ + ε₂)`-close to `X × D₂'`. -/
theorem statisticalDistance_le_of_condSndPMF {α β : Type*} [Fintype α] [Fintype β]
    (D : PMF (α × β)) (D₂' : PMF β) (T : Finset α) {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (hT : 1 - ε₁ ≤ pmfFinsetProb (D.map Prod.fst) T)
    (hcond : ∀ a ∈ T, ∀ ha : a ∈ (D.map Prod.fst).support,
      Computability.statisticalDistance (condSndPMF D a ha) D₂' ≤ ε₂) :
    Computability.statisticalDistance D ((D.map Prod.fst).prod D₂') ≤ ε₁ + ε₂ := by
  classical
  let f : α → ℝ := fun a ↦
    (1 / 2 : ℝ) * ∑ b : β, |(D (a, b)).toReal - ((D.map Prod.fst) a).toReal * (D₂' b).toReal|
  have hdist : Computability.statisticalDistance D ((D.map Prod.fst).prod D₂') = ∑ a : α, f a := by
    rw [Computability.statisticalDistance_def, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [f]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [PMF.prod_apply, ENNReal.toReal_mul]
  have hsplit : ∑ a : α, f a = ∑ a ∈ T, f a + ∑ a ∈ Tᶜ, f a :=
    (Finset.sum_add_sum_compl T f).symm
  have hgood : ∑ a ∈ T, f a ≤ ε₂ := by
    calc
      ∑ a ∈ T, f a ≤ ∑ a ∈ T, ((D.map Prod.fst) a).toReal * ε₂ :=
        Finset.sum_le_sum fun a haT ↦ cond_slice_le_of_mem D D₂' (hcond a haT)
      _ = pmfFinsetProb (D.map Prod.fst) T * ε₂ := by
        rw [← Finset.sum_mul, pmfFinsetProb_def]
      _ ≤ 1 * ε₂ :=
        mul_le_mul_of_nonneg_right (pmfFinsetProb_le_one (D.map Prod.fst) T) hε₂
      _ = ε₂ := one_mul ε₂
  have hbad : ∑ a ∈ Tᶜ, f a ≤ ε₁ := by
    calc
      ∑ a ∈ Tᶜ, f a ≤ ∑ a ∈ Tᶜ, ((D.map Prod.fst) a).toReal :=
        Finset.sum_le_sum fun a _ ↦ cond_slice_le_marginal D D₂' a
      _ = pmfFinsetProb (D.map Prod.fst) Tᶜ := rfl
      _ = 1 - pmfFinsetProb (D.map Prod.fst) T := pmfFinsetProb_compl (D.map Prod.fst) T
      _ ≤ ε₁ := by linarith
  rw [hdist, hsplit]
  linarith

end Conditioning

/-! ### Min-entropy equivalence bridge -/

section MinEntropyBridge

/-- Equivalence between `InformationTheory.IsKSource` and
`PaperLib.InformationTheory.IsMinEntropySource` on finite nonempty alphabets. -/
theorem isKSource_iff_isMinEntropySource {α : Type*} [Fintype α] [Nonempty α]
    (k : ℝ) (D : PMF α) :
    IsKSource k D ↔ PaperLib.InformationTheory.IsMinEntropySource k D := by
  rw [isKSource_iff, PaperLib.InformationTheory.isMinEntropySource_iff_forall_le]

end MinEntropyBridge

/-! ### Deterministic and seeded extractors for general source classes -/

section Extractors

/-- Uniform probability mass function on `m`-bit strings `Fin m → Bool`. -/
def uniformBitString (m : ℕ) : PMF (Fin m → Bool) :=
  PMF.uniformFintype (Fin m → Bool)

/-- Definitional unfolding of `InformationTheory.uniformBitString`. -/
theorem uniformBitString_def (m : ℕ) :
    uniformBitString m = PMF.uniformFintype (Fin m → Bool) := by
  rfl

/-- Pointwise evaluation of `uniformBitString m` equals `((2 : ℝ≥0∞) ^ m)⁻¹`. -/
@[simp, grind =]
theorem uniformBitString_apply (m : ℕ) (x : Fin m → Bool) :
    uniformBitString m x = ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  rw [uniformBitString_def, PMF.uniformFintype_apply]
  simp

/-- A function `Ext : Ω → B` is a deterministic `ε`-extractor for a class `𝒟 : Set (PMF Ω)`
of source distributions if `Ext(D)` is within statistical distance `ε` of the uniform
distribution on `B` for every `D ∈ 𝒟`. -/
def IsDetExtractor {Ω B : Type*} [Fintype B] [Nonempty B]
    (𝒟 : Set (PMF Ω)) (ε : ℝ) (Ext : Ω → B) : Prop :=
  ∀ D ∈ 𝒟, Computability.statisticalDistance (D.map Ext) (PMF.uniformFintype B) ≤ ε

/-- Definitional unfolding of `InformationTheory.IsDetExtractor`. -/
theorem isDetExtractor_def {Ω B : Type*} [Fintype B] [Nonempty B]
    (𝒟 : Set (PMF Ω)) (ε : ℝ) (Ext : Ω → B) :
    IsDetExtractor 𝒟 ε Ext =
      ∀ D ∈ 𝒟, Computability.statisticalDistance (D.map Ext) (PMF.uniformFintype B) ≤ ε := by
  rfl

/-- Characterization of `InformationTheory.IsDetExtractor`. -/
@[simp, grind =]
theorem isDetExtractor_iff {Ω B : Type*} [Fintype B] [Nonempty B]
    {𝒟 : Set (PMF Ω)} {ε : ℝ} {Ext : Ω → B} :
    IsDetExtractor 𝒟 ε Ext ↔
      ∀ D ∈ 𝒟, Computability.statisticalDistance (D.map Ext) (PMF.uniformFintype B) ≤ ε := by
  rfl

/-- Monotonicity of `IsDetExtractor` in the error parameter `ε`. -/
theorem IsDetExtractor.mono {Ω B : Type*} [Fintype B] [Nonempty B]
    {𝒟 : Set (PMF Ω)} {ε₁ ε₂ : ℝ} {Ext : Ω → B}
    (h : IsDetExtractor 𝒟 ε₁ Ext) (hε : ε₁ ≤ ε₂) :
    IsDetExtractor 𝒟 ε₂ Ext := by
  intro D hD
  exact (h D hD).trans hε

/-- Restriction of a deterministic extractor to a smaller class of sources. -/
theorem IsDetExtractor.of_subset {Ω B : Type*} [Fintype B] [Nonempty B]
    {𝒟₁ 𝒟₂ : Set (PMF Ω)} {ε : ℝ} {Ext : Ω → B}
    (h : IsDetExtractor 𝒟₂ ε Ext) (hsub : 𝒟₁ ⊆ 𝒟₂) :
    IsDetExtractor 𝒟₁ ε Ext := by
  intro D hD
  exact h D (hsub hD)

/-- Convexity of deterministic extraction: any finite convex combination of sources in `𝒟`
also has output `ε`-close to uniform under a deterministic `ε`-extractor for `𝒟`. -/
theorem IsDetExtractor.convexComb {Ω B : Type*} [Finite Ω] [Fintype B] [Nonempty B]
    {𝒟 : Set (PMF Ω)} {ε : ℝ} {Ext : Ω → B} (h : IsDetExtractor 𝒟 ε Ext)
    {m : ℕ} {w : Fin m → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    {P : Fin m → PMF Ω} (hP : ∀ i, P i ∈ 𝒟) {Pmix : PMF Ω}
    (hmix : ∀ x : Ω, (Pmix x).toReal = ∑ i, w i * (P i x).toReal) :
    Computability.statisticalDistance (Pmix.map Ext) (PMF.uniformFintype B) ≤ ε := by
  classical
  have := Fintype.ofFinite Ω
  have hmix_map : ∀ b : B, ((Pmix.map Ext) b).toReal =
      ∑ i, w i * ((P i).map Ext b).toReal := by
    intro b
    have htoReal : ∀ Q : PMF Ω, ((Q.map Ext) b).toReal =
        ∑ x : Ω, if b = Ext x then (Q x).toReal else 0 := by
      intro Q
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
        split_ifs
        · exact Q.apply_ne_top x
        · exact ENNReal.zero_ne_top]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    rw [htoReal Pmix]
    simp_rw [htoReal, hmix]
    calc
      ∑ x : Ω, (if b = Ext x then ∑ i, w i * (P i x).toReal else 0)
          = ∑ x : Ω, ∑ i, w i * (if b = Ext x then (P i x).toReal else 0) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            split_ifs <;> simp
      _ = ∑ i, ∑ x : Ω, w i * (if b = Ext x then (P i x).toReal else 0) := Finset.sum_comm
      _ = ∑ i, w i * ∑ x : Ω, (if b = Ext x then (P i x).toReal else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
  calc
    Computability.statisticalDistance (Pmix.map Ext) (PMF.uniformFintype B)
        ≤ ∑ i, w i * Computability.statisticalDistance ((P i).map Ext) (PMF.uniformFintype B) :=
      statisticalDistance_convex hw₀ hw₁ hmix_map
    _ ≤ ∑ i, w i * ε :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h (P i) (hP i)) (hw₀ i)
    _ = ε := by rw [← Finset.sum_mul, hw₁, one_mul]

/-- A function `Ext : Ω → S → B` is a seeded `ε`-extractor for a class `𝒟 : Set (PMF Ω)` of
source distributions if `Ext(D, U_S)` is within statistical distance `ε` of uniform on `B`
for every `D ∈ 𝒟`. -/
def IsSeededClassExtractor {Ω S B : Type*} [Fintype S] [Nonempty S] [Fintype B] [Nonempty B]
    (𝒟 : Set (PMF Ω)) (ε : ℝ) (Ext : Ω → S → B) : Prop :=
  ∀ D ∈ 𝒟,
    Computability.statisticalDistance
      ((D.prod (PMF.uniformFintype S)).map fun xs ↦ Ext xs.1 xs.2)
      (PMF.uniformFintype B) ≤ ε

/-- Definitional unfolding of `InformationTheory.IsSeededClassExtractor`. -/
theorem isSeededClassExtractor_def {Ω S B : Type*} [Fintype S] [Nonempty S]
    [Fintype B] [Nonempty B] (𝒟 : Set (PMF Ω)) (ε : ℝ) (Ext : Ω → S → B) :
    IsSeededClassExtractor 𝒟 ε Ext =
      ∀ D ∈ 𝒟,
        Computability.statisticalDistance
          ((D.prod (PMF.uniformFintype S)).map fun xs ↦ Ext xs.1 xs.2)
          (PMF.uniformFintype B) ≤ ε := by
  rfl

/-- Characterization of `InformationTheory.IsSeededClassExtractor`. -/
@[simp, grind =]
theorem isSeededClassExtractor_iff {Ω S B : Type*} [Fintype S] [Nonempty S]
    [Fintype B] [Nonempty B] {𝒟 : Set (PMF Ω)} {ε : ℝ} {Ext : Ω → S → B} :
    IsSeededClassExtractor 𝒟 ε Ext ↔
      ∀ D ∈ 𝒟,
        Computability.statisticalDistance
          ((D.prod (PMF.uniformFintype S)).map fun xs ↦ Ext xs.1 xs.2)
          (PMF.uniformFintype B) ≤ ε := by
  rfl

/-- Monotonicity of `IsSeededClassExtractor` in the error parameter `ε`. -/
theorem IsSeededClassExtractor.mono {Ω S B : Type*} [Fintype S] [Nonempty S]
    [Fintype B] [Nonempty B] {𝒟 : Set (PMF Ω)} {ε₁ ε₂ : ℝ} {Ext : Ω → S → B}
    (h : IsSeededClassExtractor 𝒟 ε₁ Ext) (hε : ε₁ ≤ ε₂) :
    IsSeededClassExtractor 𝒟 ε₂ Ext := by
  intro D hD
  exact (h D hD).trans hε

/-- Restriction of a seeded class extractor to a smaller class of sources. -/
theorem IsSeededClassExtractor.of_subset {Ω S B : Type*} [Fintype S] [Nonempty S]
    [Fintype B] [Nonempty B] {𝒟₁ 𝒟₂ : Set (PMF Ω)} {ε : ℝ} {Ext : Ω → S → B}
    (h : IsSeededClassExtractor 𝒟₂ ε Ext) (hsub : 𝒟₁ ⊆ 𝒟₂) :
    IsSeededClassExtractor 𝒟₁ ε Ext := by
  intro D hD
  exact h D (hsub hD)

/-- A seeded extractor for the class of all `k`-sources is equivalent to a weak seeded
extractor `IsWeakExtractor k ε Ext`. -/
theorem isSeededClassExtractor_kSource_iff_isWeakExtractor {Ω S B : Type*}
    [Fintype S] [Nonempty S] [Fintype B] [Nonempty B]
    (k ε : ℝ) (Ext : Ω → S → B) :
    IsSeededClassExtractor {D : PMF Ω | IsKSource k D} ε Ext ↔ IsWeakExtractor k ε Ext := by
  simp [isSeededClassExtractor_iff, isWeakExtractor_iff]

end Extractors

/-! ### Affine sources over finite fields -/

section AffineSources

/-- A distribution `D : PMF (Fin n → F)` over a finite field `F` is a `k`-dimensional affine
source if it is uniform on some nonempty affine subspace `V ⊆ F^n` whose direction has
dimension `k`. -/
def IsAffineSource (F : Type*) [Field F] [Fintype F] (n k : ℕ) (D : PMF (Fin n → F)) : Prop :=
  ∃ (V : AffineSubspace F (Fin n → F)) (hne : (V : Set (Fin n → F)).Nonempty),
    Module.finrank F V.direction = k ∧
    D = flatKSource ((Set.toFinite (V : Set (Fin n → F))).toFinset)
      (by simpa [Set.Finite.toFinset_nonempty] using hne)

/-- Definitional unfolding of `InformationTheory.IsAffineSource`. -/
theorem isAffineSource_def (F : Type*) [Field F] [Fintype F] (n k : ℕ) (D : PMF (Fin n → F)) :
    IsAffineSource F n k D =
      ∃ (V : AffineSubspace F (Fin n → F)) (hne : (V : Set (Fin n → F)).Nonempty),
        Module.finrank F V.direction = k ∧
        D = flatKSource ((Set.toFinite (V : Set (Fin n → F))).toFinset)
          (by simpa [Set.Finite.toFinset_nonempty] using hne) := by
  rfl

/-- Characterization of `InformationTheory.IsAffineSource`. -/
theorem isAffineSource_iff {F : Type*} [Field F] [Fintype F] {n k : ℕ} {D : PMF (Fin n → F)} :
    IsAffineSource F n k D ↔
      ∃ (V : AffineSubspace F (Fin n → F)) (hne : (V : Set (Fin n → F)).Nonempty),
        Module.finrank F V.direction = k ∧
        D = flatKSource ((Set.toFinite (V : Set (Fin n → F))).toFinset)
          (by simpa [Set.Finite.toFinset_nonempty] using hne) := by
  rfl

private lemma card_affineSubspace_toFinset {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (V : AffineSubspace F (Fin n → F)) (hne : (V : Set (Fin n → F)).Nonempty) :
    (Set.toFinite (V : Set (Fin n → F))).toFinset.card =
      Fintype.card F ^ Module.finrank F V.direction := by
  classical
  obtain ⟨v₀, hv₀⟩ := hne
  let e : (V : Set (Fin n → F)) ≃ V.direction :=
    { toFun := fun x ↦ ⟨x.1 - v₀, by simpa [vsub_eq_sub] using V.vsub_mem_direction x.2 hv₀⟩
      invFun := fun w ↦ ⟨w.1 + v₀, by
        simpa [vadd_eq_add] using V.vadd_mem_of_mem_direction w.2 hv₀⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 v₀)
      right_inv := fun w ↦ Subtype.ext (add_sub_cancel_right w.1 v₀) }
  calc
    (Set.toFinite (V : Set (Fin n → F))).toFinset.card
        = Fintype.card (V : Set (Fin n → F)) := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
              invFun := fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mpr x.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
    _ = Fintype.card V.direction := Fintype.card_congr e
    _ = Fintype.card F ^ Module.finrank F V.direction :=
      Module.card_eq_pow_finrank (K := F) (V := V.direction)

/-- Every `k`-dimensional affine source over a finite field `F` has min-entropy at least
`k * log₂ |F|` bits. -/
theorem isKSource_of_isAffineSource {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    {D : PMF (Fin n → F)} (hD : IsAffineSource F n k D) :
    IsKSource ((k : ℝ) * Real.logb 2 (Fintype.card F)) D := by
  rcases hD with ⟨V, hne, hdim, rfl⟩
  let S : Finset (Fin n → F) := (Set.toFinite (V : Set (Fin n → F))).toFinset
  have hS : S.Nonempty := by simpa [S, Set.Finite.toFinset_nonempty] using hne
  have hflat : IsFlatKSource S.card (flatKSource S hS) := isFlatKSource_flatKSource S hS
  have hk : IsKSource (Real.logb 2 S.card) (flatKSource S hS) := hflat.isKSource
  have hcard : S.card = Fintype.card F ^ k := by
    rw [← hdim]
    exact card_affineSubspace_toFinset V hne
  have hlog : Real.logb 2 (S.card : ℝ) = (k : ℝ) * Real.logb 2 (Fintype.card F) := by
    rw [hcard, Nat.cast_pow, Real.logb_pow]
  rwa [hlog] at hk

/-- For every `k ≤ n` and every finite field `F`, there exists a `k`-dimensional affine source
on `Fin n → F`. -/
theorem exists_isAffineSource (F : Type*) [Field F] [Fintype F] {n k : ℕ} (hk : k ≤ n) :
    ∃ D : PMF (Fin n → F), IsAffineSource F n k D := by
  let ι : (Fin k → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun x i ↦ if h : i.1 < k then x ⟨i.1, h⟩ else 0
      map_add' := fun x y ↦ by
        ext i
        dsimp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext i
        dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> simp }
  have hι : Function.Injective ι := by
    intro x y hxy
    ext j
    have hj := congrFun hxy ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩
    simpa [ι, j.2] using hj
  let W : Submodule F (Fin n → F) := LinearMap.range ι
  let V : AffineSubspace F (Fin n → F) := W.toAffineSubspace
  have hne : (V : Set (Fin n → F)).Nonempty := ⟨0, W.zero_mem⟩
  have hdim : Module.finrank F V.direction = k := by
    have hdir : V.direction = W := Submodule.toAffineSubspace_direction W
    rw [hdir, ← (LinearEquiv.ofInjective ι hι).finrank_eq, Module.finrank_fin_fun]
  refine ⟨flatKSource ((Set.toFinite (V : Set (Fin n → F))).toFinset)
    (by simpa [Set.Finite.toFinset_nonempty] using hne), V, hne, hdim, rfl⟩

end AffineSources

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma map_proj_zero_uniform_fin2_zmod2 :
    (PMF.uniformFintype (Fin 2 → ZMod 2)).map (fun x : Fin 2 → ZMod 2 ↦ x 0) =
      PMF.uniformFintype (ZMod 2) := by
  ext y
  rw [PMF.map_apply, PMF.uniformFintype_apply, tsum_fintype]
  have hcard : Fintype.card (Fin 2 → ZMod 2) = 4 := by decide
  have hcard2 : Fintype.card (ZMod 2) = 2 := by decide
  rw [hcard2]
  simp_rw [PMF.uniformFintype_apply, hcard]
  have hfin : (Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦ y = x 0).card = 2 := by
    fin_cases y <;> decide
  rw [← Finset.sum_filter, Finset.sum_const, hfin, nsmul_eq_mul]
  have h4 : ((4 : ℕ) : ℝ≥0∞) = 2 * 2 := by norm_num
  rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc]
  have h2 : ((2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 := by
    simpa using ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
  rw [h2, one_mul]
  norm_num

/-- Non-vacuity witness: on `Fin 2 → ZMod 2`, the class of `2`-dimensional affine sources is
nonempty and the first-coordinate projection is a zero-error deterministic extractor for it. -/
theorem exists_nontrivial_isDetExtractor_affineSource :
    ∃ Ext : (Fin 2 → ZMod 2) → ZMod 2,
      ({D : PMF (Fin 2 → ZMod 2) | IsAffineSource (ZMod 2) 2 2 D}).Nonempty ∧
      IsDetExtractor {D : PMF (Fin 2 → ZMod 2) | IsAffineSource (ZMod 2) 2 2 D} 0 Ext := by
  refine ⟨fun x ↦ x 0, exists_isAffineSource (ZMod 2) le_rfl, ?_⟩
  intro D hD
  rcases hD with ⟨V, hne, hdim, rfl⟩
  have hdir_top : V.direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using hdim)
  have hV_top : (V : Set (Fin 2 → ZMod 2)) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨v₀, hv₀⟩ := hne
    have hmem : x - v₀ ∈ V.direction := by rw [hdir_top]; trivial
    simpa [vadd_eq_add, sub_add_cancel] using V.vadd_mem_of_mem_direction hmem hv₀
  have hD_unif : flatKSource ((Set.toFinite (V : Set (Fin 2 → ZMod 2))).toFinset)
      (by simpa [Set.Finite.toFinset_nonempty] using hne) =
      PMF.uniformFintype (Fin 2 → ZMod 2) := by
    ext x
    have hfin : (Set.toFinite (V : Set (Fin 2 → ZMod 2))).toFinset = Finset.univ := by
      ext y
      simp [hV_top]
    rw [flatKSource_apply_of_mem _ (by simp [hV_top]), PMF.uniformFintype_apply, hfin,
      Finset.card_univ]
  rw [hD_unif, map_proj_zero_uniform_fin2_zmod2, Computability.statisticalDistance_self]

/-- Sharpness witness: no constant function is a deterministic `ε`-extractor for any nonempty
source class when the output alphabet `B` is nontrivial and `ε < 1 - |B|⁻¹`. -/
theorem not_isDetExtractor_const_of_nontrivial {Ω B : Type*} [Fintype B] [Nontrivial B]
    {𝒟 : Set (PMF Ω)} (h𝒟 : 𝒟.Nonempty) {ε : ℝ}
    (hε : ε < 1 - (Fintype.card B : ℝ)⁻¹) (b₀ : B) :
    ¬ IsDetExtractor 𝒟 ε (fun _ : Ω ↦ b₀) := by
  intro hExt
  obtain ⟨D, hD⟩ := h𝒟
  have hle := hExt D hD
  have hconst : D.map (fun _ : Ω ↦ b₀) = PMF.pure b₀ := by
    ext b
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hb : b = b₀
    · simp [hb, D.tsum_coe]
    · simp [hb]
  rw [hconst, statisticalDistance_pure_uniformFintype b₀] at hle
  linarith

end Witnesses

end InformationTheory
