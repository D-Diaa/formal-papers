module

public import CslibFrontier.Computability.Communication.Lifting.Density
public import CslibFrontier.Computability.Communication.Lifting.Partition
public import CslibFrontier.Probability.MinEntropy

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density-Restoring Partitions and Min-Entropy Deficiency Bounds

Structure-versus-pseudorandomness decomposition for flat distributions over product spaces
`(ι → α)` and associated min-entropy deficiency inequalities:

1. **Min-entropy deficiency and blockwise density**: coordinate projections `flatProjPMF`,
   min-entropy deficiency `minEntropyDeficiency`, blockwise `γ`-density `IsGammaDense`, and
   exact bridges to finite-set counting and `Cslib.Communication.Lifting.IsDense`.
2. **Density-restoring partition**: `DensityPiece`, `IsDensityRestoringPartition`, and the
   canonical prefix-lexicographic greedy decomposition `greedyDensityPartition` decomposing any
   finite set `X ⊆ (Fin M → Fin n)` fixed outside `J` into pairwise disjoint pieces `X^i` fixed on
   `I_i ⊆ J`, `γ`-dense on `J \ I_i`, and satisfying the exact deficiency decrement bound with
   tail term `δ_i = log₂ (|X| / ∑_{j ≥ i} |X^j|)`.
3. **Logarithmic partition and tail-sum bounds**: binary partition entropy bound
   `binary_partition_logb_le_one` and universal tail-entropy bound `sum_mul_logb_inv_tail_le`
   bounding `∑_i p_i log₂ (1 / ∑_{j ≥ i} p_j) ≤ (Real.log 2)⁻¹`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CommunicationComplexity.flatProjPMF`: marginal distribution of a uniform finite-set
  source on a coordinate subset.
- `PaperLib.CommunicationComplexity.minEntropyDeficiency`: min-entropy deficiency
  `|J| log₂ n - H_∞(X)`.
- `PaperLib.CommunicationComplexity.IsGammaDense`: blockwise `γ`-density of a distribution on
  `J → α`.
- `PaperLib.CommunicationComplexity.DensityPiece`: a piece `(coords, assign, part)` of a
  density-restoring partition.
- `PaperLib.CommunicationComplexity.IsDensityRestoringPartition`: specification of a full
  density-restoring partition with exact deficiency decrement.
- `PaperLib.CommunicationComplexity.chooseGreedyStep`,
  `PaperLib.CommunicationComplexity.greedyDensityAux`,
  `PaperLib.CommunicationComplexity.greedyDensityPartition`: canonical prefix-lexicographic greedy
  density-restoring partition on `Fin M → Fin n`.

## Main results

- `PaperLib.CommunicationComplexity.minEntropy_flatProjPMF_of_fixed_compl`: injective projection
  preserves uniform min-entropy `log₂ |X|`.
- `PaperLib.CommunicationComplexity.isGammaDense_flatProjPMF_iff_isDense`: equivalence between
  `IsGammaDense` on `flatProjPMF` and `Cslib.Communication.Lifting.IsDense`.
- `PaperLib.CommunicationComplexity.isDensityRestoringPartition_greedyDensityPartition`: the
  greedy decomposition satisfies `IsDensityRestoringPartition`.
- `PaperLib.CommunicationComplexity.exists_densityRestoringPartition`: existence of a full
  density-restoring partition (Göös–Pitassi–Watson, Lemma 5).
- `PaperLib.CommunicationComplexity.binary_partition_logb_le_one`: binary split entropy bound.
- `PaperLib.CommunicationComplexity.sum_mul_logb_inv_tail_le`: universal tail-sum bound
  `∑_i p_i log₂ (1 / ∑_{j ≥ i} p_j) ≤ (Real.log 2)⁻¹`.

## References

* Mika Göös, Toniann Pitassi, and Thomas Watson, *Query-to-Communication Lifting for BPP*,
  58th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2017), 132–143,
  doi:10.1109/FOCS.2017.21.
* Anup Rao and Amir Yehudayoff, *Communication Complexity: and Applications*,
  Cambridge University Press, 2020, ISBN 978-1-108-49798-5.
-/

public section

namespace PaperLib.CommunicationComplexity

open Finset
open scoped BigOperators ENNReal

/-! ### 1. Flat Projections, Min-Entropy Deficiency, and Blockwise Density -/

section Definitions

variable {ι α : Type*}

/-- Marginal distribution on `I → α` obtained by projecting the uniform distribution on a
nonempty finite set `X ⊆ (ι → α)` onto coordinates `I`. -/
noncomputable def flatProjPMF
    (X : Finset (ι → α)) (hX : X.Nonempty) (I : Finset ι) : PMF (I → α) :=
  (Cslib.Probability.PMF.uniformOfFinset X hX).map I.restrict

/-- Min-entropy deficiency `|J| log₂ n - H_∞(p)` of a distribution `p` on `J → α` relative to
alphabet size `n`. -/
@[expose]
noncomputable def minEntropyDeficiency (n : ℕ) (J : Finset ι) (p : PMF (J → α)) : ℝ :=
  (#J : ℝ) * Real.logb 2 n - Cslib.Probability.PMF.minEntropy p

/-- A distribution `p` on `J → α` is `γ`-dense (with respect to alphabet size `n`) if for every
nonempty coordinate subset `I ⊆ J`, the marginal of `p` on `I` has min-entropy at least
`γ |I| log₂ n`. -/
@[expose]
def IsGammaDense (n : ℕ) (γ : ℝ) (J : Finset ι) (p : PMF (J → α)) : Prop :=
  ∀ ⦃I : Finset ι⦄ (hIJ : I ⊆ J), I.Nonempty →
    γ * (#I : ℝ) * Real.logb 2 n ≤
      Cslib.Probability.PMF.minEntropy (p.map fun x (i : I) ↦ x ⟨i.1, hIJ i.2⟩)

/-- Pushing a uniform finite-set distribution forward along a map injective on the set yields
the uniform distribution on its image. -/
private theorem map_uniformOfFinset_of_injOn {β γ : Type*} [DecidableEq γ]
    {s : Finset β} (hs : s.Nonempty) {f : β → γ} (hinj : Set.InjOn f (s : Set β)) :
    (Cslib.Probability.PMF.uniformOfFinset s hs).map f =
      Cslib.Probability.PMF.uniformOfFinset (s.image f) (hs.image f) := by
  classical
  ext y
  rw [PMF.map_apply, Cslib.Probability.PMF.uniformOfFinset_apply, Finset.card_image_of_injOn hinj]
  by_cases hy : y ∈ s.image f
  · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hy
    rw [tsum_eq_single x₀]
    · simp [Cslib.Probability.PMF.uniformOfFinset_apply, hx₀, hy]
    · intro x hx
      by_cases hxs : x ∈ s
      · have hne : f x₀ ≠ f x := fun h ↦ hx (hinj hx₀ hxs h).symm
        simp [hne]
      · simp [Cslib.Probability.PMF.uniformOfFinset_apply, hxs]
  · simp only [hy, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · have hne : y ≠ f x := fun h ↦ hy (h ▸ Finset.mem_image_of_mem f hxs)
      simp [hne]
    · simp [Cslib.Probability.PMF.uniformOfFinset_apply, hxs]

/-- When `X` is fixed on all coordinates outside `J`, restricting to `J` is injective on `X`. -/
theorem injOn_restrict_of_fixed_compl {J : Finset ι} {X : Finset (ι → α)}
    (hfix : ∀ x ∈ X, ∀ y ∈ X, ∀ i ∉ J, x i = y i) :
    Set.InjOn J.restrict (X : Set (ι → α)) := by
  intro x hx y hy hxy
  funext i
  by_cases hi : i ∈ J
  · exact congrFun hxy ⟨i, hi⟩
  · exact hfix x hx y hy i hi

/-- When `X` is fixed outside `J`, the projected uniform distribution `flatProjPMF X hX J` has
min-entropy `log₂ |X|`. -/
theorem minEntropy_flatProjPMF_of_fixed_compl
    {J : Finset ι} {X : Finset (ι → α)} (hX : X.Nonempty)
    (hfix : ∀ x ∈ X, ∀ y ∈ X, ∀ i ∉ J, x i = y i) :
    Cslib.Probability.PMF.minEntropy (flatProjPMF X hX J) = Real.logb 2 #X := by
  classical
  have hinj := injOn_restrict_of_fixed_compl hfix
  rw [flatProjPMF, map_uniformOfFinset_of_injOn hX hinj,
    Cslib.Probability.PMF.minEntropy_uniformOfFinset, Finset.card_image_of_injOn hinj]

/-- Closed-form min-entropy deficiency `|J| log₂ n - log₂ |X|` for a nonempty set `X` fixed
outside `J`. -/
theorem minEntropyDeficiency_flatProjPMF_of_fixed_compl
    (n : ℕ) {J : Finset ι} {X : Finset (ι → α)} (hX : X.Nonempty)
    (hfix : ∀ x ∈ X, ∀ y ∈ X, ∀ i ∉ J, x i = y i) :
    minEntropyDeficiency n J (flatProjPMF X hX J) =
      (#J : ℝ) * Real.logb 2 n - Real.logb 2 #X := by
  rw [minEntropyDeficiency, minEntropy_flatProjPMF_of_fixed_compl hX hfix]

/-- Min-entropy deficiency on `J → α` is nonnegative when `Fintype.card α = n`. -/
theorem minEntropyDeficiency_nonneg [Fintype α] {n : ℕ} (hcard : Fintype.card α = n)
    (J : Finset ι) (p : PMF (J → α)) :
    0 ≤ minEntropyDeficiency n J p := by
  classical
  rw [minEntropyDeficiency, sub_nonneg]
  have hc : Fintype.card (J → α) = n ^ #J := by
    simp [Fintype.card_pi, hcard]
  have hle := Cslib.Probability.PMF.minEntropy_le_logb_card p
  by_cases hn : n = 0
  · subst hn
    by_cases hJ : J.Nonempty
    · obtain ⟨i, hi⟩ := hJ
      obtain ⟨x₀, _⟩ := p.support_nonempty
      have h0 : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
      exact False.elim (h0.false (x₀ ⟨i, hi⟩))
    · have hJ0 : #J = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hJ)
      rw [hJ0, pow_zero] at hc
      rw [hc, Nat.cast_one, Real.logb_one] at hle
      simpa [hJ0] using hle
  · by_cases hn1 : n = 1
    · subst hn1
      rw [one_pow] at hc
      rw [hc, Nat.cast_one, Real.logb_one] at hle
      simpa using hle
    · have hc' : (Fintype.card (J → α) : ℝ) = (n : ℝ) ^ #J := by exact_mod_cast hc
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [hc', ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hle
      exact hle

/-- Pointwise mass of `flatProjPMF X hX I` at `α_I : I → α` equals the fraction of `X` agreeing
with `α_I` on `I`. -/
theorem flatProjPMF_apply_toReal [DecidableEq α]
    (X : Finset (ι → α)) (hX : X.Nonempty) (I : Finset ι) (α_I : I → α) :
    (flatProjPMF X hX I α_I).toReal =
      (#(X.filter fun x ↦ I.restrict x = α_I) : ℝ) / #X := by
  classical
  have heq : (flatProjPMF X hX I α_I).toReal =
      ((Cslib.Probability.PMF.uniformOfFinset X hX).toOuterMeasure
        {x | I.restrict x = α_I}).toReal := by
    rw [flatProjPMF, PMF.map_apply, PMF.toOuterMeasure_apply]
    congr 1
    refine tsum_congr fun x ↦ ?_
    by_cases h : α_I = I.restrict x
    · subst h; simp
    · have h' : I.restrict x ≠ α_I := Ne.symm h
      simp [h, h']
  rw [heq, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  rfl

/-- Equivalence between `IsGammaDense` on `flatProjPMF` and `Cslib.Communication.Lifting.IsDense`
with threshold `n ^ γ` on `Fin M → Fin n` (`n ≥ 1`). -/
theorem isGammaDense_flatProjPMF_iff_isDense {M n : ℕ} [NeZero n] {γ : ℝ}
    {J : Finset (Fin M)} {X : Finset (Fin M → Fin n)} (hX : X.Nonempty) :
    IsGammaDense n γ J (flatProjPMF X hX J) ↔
      Cslib.Communication.Lifting.IsDense ((n : ℝ) ^ γ) J X := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have hpow_eq : ∀ k : ℕ,
      (2 : ℝ) ^ (-(γ * (k : ℝ) * Real.logb 2 n)) = (((n : ℝ) ^ γ) ^ k)⁻¹ := by
    intro k
    have hlog : (2 : ℝ) ^ Real.logb 2 n = n :=
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos
    calc (2 : ℝ) ^ (-(γ * (k : ℝ) * Real.logb 2 n))
        = ((2 : ℝ) ^ (Real.logb 2 n * (γ * (k : ℝ))))⁻¹ := by
            rw [Real.rpow_neg (by norm_num)]; ring_nf
      _ = (((2 : ℝ) ^ Real.logb 2 n) ^ (γ * (k : ℝ)))⁻¹ := by
            rw [Real.rpow_mul (by norm_num)]
      _ = (((n : ℝ) ^ γ) ^ k)⁻¹ := by
            rw [hlog, Real.rpow_mul hn_pos.le, Real.rpow_natCast]
  constructor
  · intro hd I hIJ hIne α
    have hmap : (flatProjPMF X hX J).map (fun x (i : I) ↦ x ⟨i.1, hIJ i.2⟩) =
        flatProjPMF X hX I := by
      rw [flatProjPMF, flatProjPMF, PMF.map_comp]; rfl
    have hmin := hd hIJ hIne
    rw [hmap, Cslib.Probability.PMF.le_minEntropy_iff] at hmin
    have hpt := hmin (I.restrict α)
    rw [flatProjPMF_apply_toReal, hpow_eq #I, div_le_iff₀ hX_pos] at hpt
    have hfilt : (X.filter fun x ↦ I.restrict x = I.restrict α) =
        X.filter fun x ↦ ∀ i ∈ I, x i = α i := by
      ext x; simp [funext_iff, Finset.restrict]
    rw [hfilt] at hpt
    have hτI : (0 : ℝ) < ((n : ℝ) ^ γ) ^ #I := by positivity
    calc (#(X.filter fun x ↦ ∀ i ∈ I, x i = α i) : ℝ) * ((n : ℝ) ^ γ) ^ #I
        ≤ (((n : ℝ) ^ γ) ^ #I)⁻¹ * #X * ((n : ℝ) ^ γ) ^ #I :=
          mul_le_mul_of_nonneg_right hpt hτI.le
      _ = #X := by field_simp
  · intro hd I hIJ hIne
    have hmap : (flatProjPMF X hX J).map (fun x (i : I) ↦ x ⟨i.1, hIJ i.2⟩) =
        flatProjPMF X hX I := by
      rw [flatProjPMF, flatProjPMF, PMF.map_comp]; rfl
    rw [hmap, Cslib.Probability.PMF.le_minEntropy_iff]
    intro α_I
    rw [flatProjPMF_apply_toReal, hpow_eq #I, div_le_iff₀ hX_pos]
    let α : Fin M → Fin n := fun i ↦ if hi : i ∈ I then α_I ⟨i, hi⟩ else 0
    have hfilt : (X.filter fun x ↦ I.restrict x = α_I) =
        X.filter fun x ↦ ∀ i ∈ I, x i = α i := by
      ext x
      simp only [Finset.mem_filter, funext_iff, Subtype.forall, Finset.restrict]
      refine and_congr_right' ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
      · simp [α, hi, h i hi]
      · simpa [α, hi] using h i hi
    rw [hfilt]
    have hτI : (0 : ℝ) < ((n : ℝ) ^ γ) ^ #I := by positivity
    have h1 := hd I hIJ hIne α
    calc (#(X.filter fun x ↦ ∀ i ∈ I, x i = α i) : ℝ)
        = (#(X.filter fun x ↦ ∀ i ∈ I, x i = α i) : ℝ) * ((n : ℝ) ^ γ) ^ #I *
            (((n : ℝ) ^ γ) ^ #I)⁻¹ := by field_simp
      _ ≤ #X * (((n : ℝ) ^ γ) ^ #I)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (((n : ℝ) ^ γ) ^ #I)⁻¹ * #X := mul_comm _ _

/-- Under `IsGammaDense`, every singleton coordinate `i ∈ J` has marginal point mass at most
`n ^ (-γ)`. -/
theorem flatProjPMF_singleton_le_rpow {M n : ℕ} [NeZero n] {γ : ℝ}
    {J : Finset (Fin M)} {X : Finset (Fin M → Fin n)} (hX : X.Nonempty)
    (hd : IsGammaDense n γ J (flatProjPMF X hX J)) {i : Fin M} (hi : i ∈ J) (σ : Fin n) :
    (#(X.filter fun x ↦ x i = σ) : ℝ) / #X ≤ (n : ℝ) ^ (-γ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have hd' := (isGammaDense_flatProjPMF_iff_isDense hX).mp hd
  have h1 := hd' {i} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i)
    (fun _ ↦ σ)
  simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at h1
  rw [div_le_iff₀ hX_pos, Real.rpow_neg hn_pos.le]
  have hpos : (0 : ℝ) < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos γ
  calc (#(X.filter fun x ↦ x i = σ) : ℝ)
      = (#(X.filter fun x ↦ x i = σ) : ℝ) * (n : ℝ) ^ γ * ((n : ℝ) ^ γ)⁻¹ := by field_simp
    _ ≤ #X * ((n : ℝ) ^ γ)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((n : ℝ) ^ γ)⁻¹ * #X := mul_comm _ _

/-- Uniform distribution on `(Fin M → Fin n)` projected onto any `J` is `γ`-dense whenever
`γ ≤ 1` (`n ≥ 1`). -/
theorem isGammaDense_flatProjPMF_univ {M n : ℕ} [NeZero n] {γ : ℝ} (hγ : γ ≤ 1)
    (J : Finset (Fin M)) :
    IsGammaDense n γ J
      (flatProjPMF (Finset.univ : Finset (Fin M → Fin n)) Finset.univ_nonempty J) := by
  rw [isGammaDense_flatProjPMF_iff_isDense (X := (Finset.univ : Finset (Fin M → Fin n)))]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
  have hτ : (n : ℝ) ^ γ ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hγ
  exact Cslib.Communication.Lifting.isDense_univ (by positivity) hτ J

end Definitions

/-! ### 2. Full Density-Restoring Partition with Exact Deficiency Decrement -/

section DensityRestoringPartition

/-- A piece `(coords, assign, part)` of a density-restoring partition on `(ι → α)`. -/
@[ext]
structure DensityPiece (ι α : Type*) where
  /-- Fixed coordinate subset `I_i ⊆ J`. -/
  coords : Finset ι
  /-- Assigned coordinate values `α_i` (extended to `ι → α`). -/
  assign : ι → α
  /-- Underlying subset `X^i ⊆ X`. -/
  part : Finset (ι → α)

/-- Specification of a full density-restoring partition of `X ⊆ (ι → α)` on `J` with density
parameter `γ` and alphabet size `n` (Göös–Pitassi–Watson, Lemma 5). Because the pieces are
pairwise disjoint, `∑_{j ≥ i} #X^j` equals `|⋃_{j ≥ i} X^j|`. -/
structure IsDensityRestoringPartition {ι α : Type*} [DecidableEq ι]
    (n : ℕ) (γ : ℝ) (J : Finset ι) (X : Finset (ι → α))
    (pieces : List (DensityPiece ι α)) : Prop where
  /-- Every piece `X^i` is nonempty. -/
  part_nonempty : ∀ i : Fin pieces.length, (pieces[i]).part.Nonempty
  /-- Every piece `X^i` is contained in `X`. -/
  part_subset : ∀ i : Fin pieces.length, (pieces[i]).part ⊆ X
  /-- Distinct pieces are pairwise disjoint. -/
  pairwise_disjoint : pieces.Pairwise fun p q ↦ Disjoint p.part q.part
  /-- Every element of `X` belongs to some piece (and conversely). -/
  mem_iff : ∀ x, x ∈ X ↔ ∃ i : Fin pieces.length, x ∈ (pieces[i]).part
  /-- Every fixed coordinate set lies in `J`. -/
  coords_subset : ∀ i : Fin pieces.length, (pieces[i]).coords ⊆ J
  /-- Property 1: on piece `i`, every `x ∈ X^i` agrees with `assign` on `coords`. -/
  fixed_on_coords : ∀ i : Fin pieces.length,
    ∀ x ∈ (pieces[i]).part, ∀ j ∈ (pieces[i]).coords, x j = (pieces[i]).assign j
  /-- Property 2: the projection of `X^i` onto `J \ I_i` is `γ`-dense. -/
  dense_sdiff : ∀ i : Fin pieces.length,
    IsGammaDense n γ (J \ (pieces[i]).coords)
      (flatProjPMF (pieces[i]).part (part_nonempty i) (J \ (pieces[i]).coords))
  /-- Property 3: exact min-entropy deficiency decrement with tail ratio
  `δ_i = log₂ (|X| / ∑_{j ≥ i} |X^j|)`. -/
  deficiency_le : ∀ (hX : X.Nonempty) (i : Fin pieces.length),
    minEntropyDeficiency n (J \ (pieces[i]).coords)
      (flatProjPMF (pieces[i]).part (part_nonempty i) (J \ (pieces[i]).coords)) ≤
    minEntropyDeficiency n J (flatProjPMF X hX J) -
      (1 - γ) * Real.logb 2 n * #(pieces[i]).coords +
      Real.logb 2 ((#X : ℝ) / ∑ j : Fin pieces.length with i ≤ j, #((pieces[j]).part))

/-- For any `IsDensityRestoringPartition`, the cardinalities of the pieces sum to `#X`. -/
theorem sum_card_part_eq {ι α : Type*} [DecidableEq ι]
    {n : ℕ} {γ : ℝ} {J : Finset ι} {X : Finset (ι → α)}
    {pieces : List (DensityPiece ι α)}
    (hp : IsDensityRestoringPartition n γ J X pieces) :
    (∑ i : Fin pieces.length, #((pieces[i]).part)) = #X := by
  classical
  have hbi : (Finset.univ : Finset (Fin pieces.length)).biUnion (fun i ↦ (pieces[i]).part) =
      X := by
    ext x
    simp [hp.mem_iff]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin pieces.length)))
      (fun i : Fin pieces.length ↦ (pieces[i]).part) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hp.pairwise_disjoint i.1 j.1 i.2 j.2 hlt
    · exact (List.pairwise_iff_getElem.mp hp.pairwise_disjoint j.1 i.1 j.2 i.2 hgt).symm
  rw [← hbi, Finset.card_biUnion hdisj]

/-- Lexicographic key on `(I, α)` maximizing `#I`, then minimizing `∑ i ∈ I, i.val` (preferring
prefix subsets `{0, ..., d - 1}`), then minimizing the base-`n` code of `α`. -/
private def greedyKey {M n : ℕ} (p : Finset (Fin M) × (Fin M → Fin n)) :
    ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (M - #p.1,
    toLex (∑ i ∈ p.1, i.val, ∑ i : Fin M, (p.2 i).val * n ^ (M - 1 - i.val)))

/-- Canonical single-step selection of `(I, α)` on nonempty `W`: chooses a violating pair `(I, α)`
minimizing `greedyKey` when one exists, or `(∅, fun _ ↦ 0)` when `W` is already dense. -/
noncomputable def chooseGreedyStep {M n : ℕ} [NeZero n] (γ : ℝ) (J : Finset (Fin M))
    (W : Finset (Fin M → Fin n)) : Finset (Fin M) × (Fin M → Fin n) := by
  classical
  let τ : ℝ := (n : ℝ) ^ γ
  let C : Finset (Finset (Fin M) × (Fin M → Fin n)) :=
    (J.powerset ×ˢ Finset.univ).filter fun p ↦
      Cslib.Communication.Lifting.Violates τ W p.1 p.2
  by_cases hC : C.Nonempty
  · let minKey := (C.image greedyKey).min' (hC.image greedyKey)
    have hex : ∃ p ∈ C, greedyKey p = minKey :=
      Finset.mem_image.mp (Finset.min'_mem (C.image greedyKey) (hC.image greedyKey))
    exact (hex.choose.1, hex.choose.2)
  · exact (∅, fun _ ↦ 0)

private theorem chooseGreedyStep_spec {M n : ℕ} [NeZero n] (γ : ℝ) (J : Finset (Fin M))
    {W : Finset (Fin M → Fin n)} (hW : W.Nonempty) :
    let p := chooseGreedyStep γ J W
    let P := Cslib.Communication.Lifting.agreeOn W p.1 p.2
    p.1 ⊆ J ∧ P.Nonempty ∧ P ⊆ W ∧
      (∀ x ∈ P, ∀ i ∈ p.1, x i = p.2 i) ∧
      Cslib.Communication.Lifting.IsDense ((n : ℝ) ^ γ) (J \ p.1) P ∧
      (#W : ℝ) ≤ #P * ((n : ℝ) ^ γ) ^ #p.1 ∧
      (∀ I' ⊆ J, ∀ α', Cslib.Communication.Lifting.Violates ((n : ℝ) ^ γ) W I' α' →
        #I' ≤ #p.1) := by
  classical
  have hτ : (0 : ℝ) < (n : ℝ) ^ γ :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n)) γ
  set τ : ℝ := (n : ℝ) ^ γ
  set C : Finset (Finset (Fin M) × (Fin M → Fin n)) :=
    (J.powerset ×ˢ Finset.univ).filter fun p ↦
      Cslib.Communication.Lifting.Violates τ W p.1 p.2
  dsimp only [chooseGreedyStep]
  split_ifs with hC
  · set minKey := (C.image greedyKey).min' (hC.image greedyKey)
    have hex : ∃ p ∈ C, greedyKey p = minKey :=
      Finset.mem_image.mp (Finset.min'_mem (C.image greedyKey) (hC.image greedyKey))
    obtain ⟨hpC, hpKey⟩ := hex.choose_spec
    have hpC' : hex.choose.1 ⊆ J ∧
        Cslib.Communication.Lifting.Violates τ W hex.choose.1 hex.choose.2 := by
      simpa [C] using hpC
    have hmax : ∀ I' ⊆ J, ∀ α', Cslib.Communication.Lifting.Violates τ W I' α' →
        #I' ≤ #hex.choose.1 := by
      intro I' hI' α' hv
      have hmem : (I', α') ∈ C := by simp [C, hI', hv]
      have hle : minKey ≤ greedyKey (I', α') :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem greedyKey hmem)
      rw [← hpKey] at hle
      have hfst : M - #hex.choose.1 ≤ M - #I' :=
        (Prod.lex_iff.mp hle).elim le_of_lt fun h ↦ h.1.le
      have hc1 : #hex.choose.1 ≤ M := by
        simpa using Finset.card_le_univ hex.choose.1
      have hc2 : #I' ≤ M := by simpa using Finset.card_le_univ I'
      omega
    have hcard : (#W : ℝ) ≤
        #(Cslib.Communication.Lifting.agreeOn W hex.choose.1 hex.choose.2) *
          τ ^ #hex.choose.1 := hpC'.2.le
    refine ⟨hpC'.1,
      Cslib.Communication.Lifting.agreeOn_nonempty_of_card_le hW hcard,
      Finset.filter_subset _ _,
      fun x hx ↦ (Finset.mem_filter.mp hx).2,
      Cslib.Communication.Lifting.isDense_agreeOn hτ hcard hmax hpC'.1 (fun _ ↦ hpC'.2),
      hcard, hmax⟩
  · have hmax : ∀ I' ⊆ J, ∀ α', Cslib.Communication.Lifting.Violates τ W I' α' →
        #I' ≤ #(∅ : Finset (Fin M)) := by
      intro I' hI' α' hv
      have hmem : (I', α') ∈ (J.powerset ×ˢ Finset.univ).filter
          (fun p ↦ Cslib.Communication.Lifting.Violates ((n : ℝ) ^ γ) W p.1 p.2) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hI',
          Finset.mem_univ _⟩, hv⟩
      exact absurd ⟨(I', α'), hmem⟩ hC
    have hcard : (#W : ℝ) ≤
        #(Cslib.Communication.Lifting.agreeOn W ∅ (fun _ ↦ 0)) * τ ^ #(∅ : Finset (Fin M)) := by
      simp [Cslib.Communication.Lifting.agreeOn]
    refine ⟨Finset.empty_subset _,
      by simpa [Cslib.Communication.Lifting.agreeOn] using hW,
      Finset.filter_subset _ _,
      by simp,
      Cslib.Communication.Lifting.isDense_agreeOn hτ hcard hmax (Finset.empty_subset _) (by simp),
      hcard, hmax⟩

/-- Auxiliary recursive construction of the greedy density-restoring partition on
`W ⊆ (Fin M → Fin n)` bounded by fuel `k ≥ #W`. -/
noncomputable def greedyDensityAux {M n : ℕ} [NeZero n] (γ : ℝ) (J : Finset (Fin M)) :
    (k : ℕ) → (W : Finset (Fin M → Fin n)) → #W ≤ k → List (DensityPiece (Fin M) (Fin n))
  | 0, _, _ => []
  | k + 1, W, hWk => by
    classical
    by_cases hW : W.Nonempty
    · let step := chooseGreedyStep γ J W
      let P := Cslib.Communication.Lifting.agreeOn W step.1 step.2
      have hspec := chooseGreedyStep_spec γ J hW
      have hlt : #(W \ P) < #W :=
        Finset.card_lt_card (Finset.sdiff_ssubset hspec.2.2.1 hspec.2.1)
      have hle : #(W \ P) ≤ k := Nat.lt_succ_iff.mp (hlt.trans_le hWk)
      exact ⟨step.1, step.2, P⟩ :: greedyDensityAux γ J k (W \ P) hle
    · exact []

/-- Canonical greedy density-restoring partition of `X ⊆ (Fin M → Fin n)` on coordinates `J` with
density parameter `γ`. -/
noncomputable def greedyDensityPartition {M n : ℕ} [NeZero n] (γ : ℝ)
    (J : Finset (Fin M)) (X : Finset (Fin M → Fin n)) : List (DensityPiece (Fin M) (Fin n)) :=
  greedyDensityAux γ J #X X le_rfl

private structure GreedyAuxInv {M n : ℕ} [NeZero n] (γ : ℝ) (J : Finset (Fin M))
    (W : Finset (Fin M → Fin n)) (L : List (DensityPiece (Fin M) (Fin n))) : Prop where
  part_nonempty : ∀ i : Fin L.length, (L[i]).part.Nonempty
  part_subset : ∀ i : Fin L.length, (L[i]).part ⊆ W
  pairwise_disjoint : L.Pairwise fun p q ↦ Disjoint p.part q.part
  mem_iff : ∀ x, x ∈ W ↔ ∃ i : Fin L.length, x ∈ (L[i]).part
  sum_eq_card : (∑ i : Fin L.length, #((L[i]).part)) = #W
  coords_subset : ∀ i : Fin L.length, (L[i]).coords ⊆ J
  fixed_on_coords : ∀ i : Fin L.length,
    ∀ x ∈ (L[i]).part, ∀ j ∈ (L[i]).coords, x j = (L[i]).assign j
  dense_sdiff : ∀ i : Fin L.length,
    IsGammaDense n γ (J \ (L[i]).coords)
      (flatProjPMF (L[i]).part (part_nonempty i) (J \ (L[i]).coords))
  tail_card_le : ∀ i : Fin L.length,
    ((∑ j : Fin L.length with i ≤ j, #((L[j]).part) : ℕ) : ℝ) ≤
      #(L[i]).part * ((n : ℝ) ^ γ) ^ #(L[i]).coords

private theorem greedyAuxInv_greedyDensityAux {M n : ℕ} [NeZero n] (γ : ℝ)
    (J : Finset (Fin M)) :
    ∀ (k : ℕ) (W : Finset (Fin M → Fin n)) (hWk : #W ≤ k),
      GreedyAuxInv γ J W (greedyDensityAux γ J k W hWk)
  | 0, W, hWk => by
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hWk)
    subst hW0
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, List.Pairwise.nil,
      fun x ↦ ⟨fun hx ↦ absurd hx (Finset.notMem_empty x), fun ⟨i, _⟩ ↦ i.elim0⟩,
      by simp [greedyDensityAux], fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | k + 1, W, hWk => by
    classical
    by_cases hW : W.Nonempty
    · have hspec := chooseGreedyStep_spec γ J hW
      set step := chooseGreedyStep γ J W
      set P := Cslib.Communication.Lifting.agreeOn W step.1 step.2
      have hPne : P.Nonempty := hspec.2.1
      have hPW : P ⊆ W := hspec.2.2.1
      have hlt : #(W \ P) < #W := Finset.card_lt_card (Finset.sdiff_ssubset hPW hPne)
      have hle : #(W \ P) ≤ k := Nat.lt_succ_iff.mp (hlt.trans_le hWk)
      have ih := greedyAuxInv_greedyDensityAux γ J k (W \ P) hle
      set L' := greedyDensityAux γ J k (W \ P) hle
      set headPiece : DensityPiece (Fin M) (Fin n) := ⟨step.1, step.2, P⟩
      have heq_cons : greedyDensityAux γ J (k + 1) W hWk = headPiece :: L' := by
        simp [greedyDensityAux, hW, step, P, L', headPiece]
      rw [heq_cons]
      have hne : ∀ i : Fin ((headPiece :: L').length),
          ((headPiece :: L')[i]).part.Nonempty :=
        Fin.cases hPne fun j ↦ ih.part_nonempty j
      have hsub : ∀ i : Fin ((headPiece :: L').length),
          ((headPiece :: L')[i]).part ⊆ W :=
        Fin.cases hPW fun j ↦ (ih.part_subset j).trans Finset.sdiff_subset
      have hpw : (headPiece :: L').Pairwise fun p q ↦ Disjoint p.part q.part := by
        refine List.Pairwise.cons (fun q hq ↦ ?_) ih.pairwise_disjoint
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        exact Disjoint.mono_right (ih.part_subset ⟨j, hj⟩) disjoint_sdiff_self_right
      have hmem : ∀ x, x ∈ W ↔ ∃ i : Fin ((headPiece :: L').length),
          x ∈ ((headPiece :: L')[i]).part := by
        intro x
        constructor
        · intro hxW
          by_cases hxP : x ∈ P
          · exact ⟨⟨0, by simp⟩, hxP⟩
          · obtain ⟨j, hj⟩ := (ih.mem_iff x).mp (Finset.mem_sdiff.mpr ⟨hxW, hxP⟩)
            exact ⟨j.succ, hj⟩
        · rintro ⟨i, hxi⟩
          exact hsub i hxi
      have hsum_card : (∑ i : Fin ((headPiece :: L').length),
          #(((headPiece :: L')[i]).part)) = #W := by
        change (∑ i : Fin (L'.length + 1), #(((headPiece :: L')[i]).part)) = #W
        rw [Fin.sum_univ_succ]
        change #P + ∑ j : Fin L'.length, #((L'[j]).part) = #W
        rw [ih.sum_eq_card, Finset.card_sdiff_of_subset hPW]
        exact Nat.add_sub_of_le (Finset.card_le_card hPW)
      refine ⟨hne, hsub, hpw, hmem, hsum_card,
        Fin.cases hspec.1 fun j ↦ ih.coords_subset j,
        Fin.cases hspec.2.2.2.1 fun j ↦ ih.fixed_on_coords j,
        Fin.cases ((isGammaDense_flatProjPMF_iff_isDense hPne).mpr hspec.2.2.2.2.1)
          fun j ↦ ih.dense_sdiff j, ?_⟩
      refine Fin.cases ?_ (fun j ↦ ?_)
      · have hflt : (Finset.univ.filter fun m : Fin ((headPiece :: L').length) ↦
            (0 : Fin _) ≤ m) = Finset.univ := by
          ext m; simp
        rw [hflt, hsum_card]
        exact hspec.2.2.2.2.2.1
      · have htail_eq :
            (∑ m : Fin (L'.length + 1) with j.succ ≤ m,
              #(((headPiece :: L')[m]).part)) =
            ∑ m : Fin L'.length with j ≤ m, #((L'[m]).part) := by
          rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
          have h0 : ¬ j.succ ≤ (0 : Fin (L'.length + 1)) :=
            Nat.not_succ_le_zero j.1
          simp [h0, Fin.succ_le_succ_iff]
        change ((∑ m : Fin (L'.length + 1) with j.succ ≤ m,
            #(((headPiece :: L')[m]).part) : ℕ) : ℝ) ≤
          #((L'[j]).part) * ((n : ℝ) ^ γ) ^ #((L'[j]).coords)
        rw [htail_eq]
        exact ih.tail_card_le j
    · have hW0 : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
      have heq_nil : greedyDensityAux γ J (k + 1) W hWk = [] := by
        simp [greedyDensityAux, hW]
      rw [heq_nil, hW0]
      exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, List.Pairwise.nil,
        fun x ↦ ⟨fun hx ↦ absurd hx (Finset.notMem_empty x), fun ⟨i, _⟩ ↦ i.elim0⟩,
        by simp, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- **Density-restoring partition theorem** (Göös–Pitassi–Watson, Lemma 5): when
`X ⊆ (Fin M → Fin n)` is fixed outside `J`, `greedyDensityPartition γ J X` satisfies
`IsDensityRestoringPartition`. -/
theorem isDensityRestoringPartition_greedyDensityPartition {M n : ℕ} [NeZero n] (γ : ℝ)
    (J : Finset (Fin M)) (X : Finset (Fin M → Fin n))
    (hfix : ∀ x ∈ X, ∀ y ∈ X, ∀ i ∉ J, x i = y i) :
    IsDensityRestoringPartition n γ J X (greedyDensityPartition γ J X) := by
  have inv := greedyAuxInv_greedyDensityAux γ J #X X le_rfl
  change GreedyAuxInv γ J X (greedyDensityPartition γ J X) at inv
  set L := greedyDensityPartition γ J X
  refine ⟨inv.part_nonempty, inv.part_subset, inv.pairwise_disjoint, inv.mem_iff,
    inv.coords_subset, inv.fixed_on_coords, inv.dense_sdiff, ?_⟩
  intro hX i
  have hPi_ne : (L[i]).part.Nonempty := inv.part_nonempty i
  have hPi_sub : (L[i]).part ⊆ X := inv.part_subset i
  have hIJ : (L[i]).coords ⊆ J := inv.coords_subset i
  have hPi_fix :
      ∀ x ∈ (L[i]).part, ∀ y ∈ (L[i]).part, ∀ j ∉ J \ (L[i]).coords, x j = y j := by
    intro x hx y hy j hj
    by_cases hjJ : j ∈ J
    · have hjI : j ∈ (L[i]).coords := by
        by_contra hjI
        exact hj (Finset.mem_sdiff.mpr ⟨hjJ, hjI⟩)
      rw [inv.fixed_on_coords i x hx j hjI, inv.fixed_on_coords i y hy j hjI]
    · exact hfix x (hPi_sub hx) y (hPi_sub hy) j hjJ
  rw [minEntropyDeficiency_flatProjPMF_of_fixed_compl n hPi_ne hPi_fix,
    minEntropyDeficiency_flatProjPMF_of_fixed_compl n hX hfix]
  set tailSum : ℕ := ∑ j : Fin L.length with i ≤ j, #((L[j]).part)
  have htail_ge : #((L[i]).part) ≤ tailSum :=
    Finset.single_le_sum (f := fun j : Fin L.length ↦ #((L[j]).part))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
  have hPi_pos_nat : 0 < #((L[i]).part) := Finset.card_pos.mpr hPi_ne
  have htail_pos : (0 : ℝ) < tailSum := Nat.cast_pos.mpr (lt_of_lt_of_le hPi_pos_nat htail_ge)
  have hPi_pos : (0 : ℝ) < #(L[i]).part := Nat.cast_pos.mpr hPi_pos_nat
  have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hcard_sdiff : (#(J \ (L[i]).coords) : ℝ) = (#J : ℝ) - #(L[i]).coords := by
    rw [Finset.card_sdiff_of_subset hIJ, Nat.cast_sub (Finset.card_le_card hIJ)]
  have htail_le : (tailSum : ℝ) ≤ #(L[i]).part * ((n : ℝ) ^ γ) ^ #(L[i]).coords :=
    inv.tail_card_le i
  have hτ_pos : (0 : ℝ) < ((n : ℝ) ^ γ) ^ #(L[i]).coords := by positivity
  have hdiv : (tailSum : ℝ) / ((n : ℝ) ^ γ) ^ #(L[i]).coords ≤ #(L[i]).part :=
    (div_le_iff₀ hτ_pos).mpr htail_le
  have hlog_le : Real.logb 2 ((tailSum : ℝ) / ((n : ℝ) ^ γ) ^ #(L[i]).coords) ≤
      Real.logb 2 #(L[i]).part :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos htail_pos hτ_pos) hdiv
  have hlog_pow : Real.logb 2 (((n : ℝ) ^ γ) ^ #(L[i]).coords) =
      γ * #(L[i]).coords * Real.logb 2 n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      Real.logb_rpow_eq_mul_logb_of_pos hn_pos]
  rw [Real.logb_div htail_pos.ne' hτ_pos.ne', hlog_pow] at hlog_le
  have hring : ((#J : ℝ) - #(L[i]).coords) * Real.logb 2 n =
      (#J : ℝ) * Real.logb 2 n - (1 - γ) * Real.logb 2 n * #(L[i]).coords -
        γ * #(L[i]).coords * Real.logb 2 n := by
    ring
  rw [hcard_sdiff, Real.logb_div hX_pos.ne' htail_pos.ne']
  linarith

/-- Existence of a full density-restoring partition on `(Fin M → Fin n)` (`n ≥ 1`). -/
theorem exists_densityRestoringPartition {M n : ℕ} [NeZero n] (γ : ℝ)
    (J : Finset (Fin M)) (X : Finset (Fin M → Fin n))
    (hfix : ∀ x ∈ X, ∀ y ∈ X, ∀ i ∉ J, x i = y i) :
    ∃ pieces : List (DensityPiece (Fin M) (Fin n)),
      IsDensityRestoringPartition n γ J X pieces :=
  ⟨greedyDensityPartition γ J X, isDensityRestoringPartition_greedyDensityPartition γ J X hfix⟩

/-- Structural partition properties of `greedyDensityPartition γ J X` (holding unconditionally for
every finite `X ⊆ (Fin M → Fin n)` without requiring `X` to be fixed outside `J`). -/
theorem greedyDensityPartition_parts {M n : ℕ} [NeZero n] (γ : ℝ)
    (J : Finset (Fin M)) (X : Finset (Fin M → Fin n)) :
    let L := greedyDensityPartition γ J X
    (∀ i : Fin L.length, (L[i]).part.Nonempty ∧ (L[i]).part ⊆ X ∧ (L[i]).coords ⊆ J) ∧
      L.Pairwise (fun p q ↦ Disjoint p.part q.part) ∧
      (∀ x, x ∈ X ↔ ∃ i : Fin L.length, x ∈ (L[i]).part) ∧
      (∑ i : Fin L.length, #((L[i]).part)) = #X := by
  have inv := greedyAuxInv_greedyDensityAux γ J #X X le_rfl
  change GreedyAuxInv γ J X (greedyDensityPartition γ J X) at inv
  exact ⟨fun i ↦ ⟨inv.part_nonempty i, inv.part_subset i, inv.coords_subset i⟩,
    inv.pairwise_disjoint, inv.mem_iff, inv.sum_eq_card⟩

/-- On the empty set `∅`, `greedyDensityPartition` returns `[]`. -/
@[simp]
theorem greedyDensityPartition_empty {M n : ℕ} [NeZero n] (γ : ℝ) (J : Finset (Fin M)) :
    greedyDensityPartition γ J (∅ : Finset (Fin M → Fin n)) = [] := by
  simp [greedyDensityPartition, greedyDensityAux]

/-- When no subset `I ⊆ J` violates `(n ^ γ)`-density on `W`, `chooseGreedyStep γ J W` returns
`(∅, fun _ ↦ 0)`. -/
theorem chooseGreedyStep_eq_empty_of_not_violates {M n : ℕ} [NeZero n] (γ : ℝ)
    (J : Finset (Fin M)) (W : Finset (Fin M → Fin n))
    (hno : ∀ I ⊆ J, ∀ α, ¬ Cslib.Communication.Lifting.Violates ((n : ℝ) ^ γ) W I α) :
    chooseGreedyStep γ J W = (∅, fun _ ↦ 0) := by
  dsimp only [chooseGreedyStep]
  split_ifs with hC
  · obtain ⟨p, hp⟩ := hC
    have hp' : p.1 ⊆ J ∧ Cslib.Communication.Lifting.Violates ((n : ℝ) ^ γ) W p.1 p.2 := by
      simpa using hp
    exact absurd hp'.2 (hno p.1 hp'.1 p.2)
  · rfl

/-- When nonempty `W` has no violating subset in `J`, `greedyDensityPartition γ J W` consists of
the single unsplit piece `[⟨∅, fun _ ↦ 0, W⟩]`. -/
theorem greedyDensityPartition_eq_singleton_of_not_violates {M n : ℕ} [NeZero n] (γ : ℝ)
    (J : Finset (Fin M)) {W : Finset (Fin M → Fin n)} (hW : W.Nonempty)
    (hno : ∀ I ⊆ J, ∀ α, ¬ Cslib.Communication.Lifting.Violates ((n : ℝ) ^ γ) W I α) :
    greedyDensityPartition γ J W = [⟨∅, fun _ ↦ 0, W⟩] := by
  have hstep := chooseGreedyStep_eq_empty_of_not_violates γ J W hno
  obtain ⟨m, hm⟩ : ∃ m, #W = m + 1 := ⟨#W - 1, by have := Finset.card_pos.mpr hW; omega⟩
  have haux : ∀ (k : ℕ) (hk : #W ≤ k), k = m + 1 →
      greedyDensityAux γ J k W hk = [⟨∅, fun _ ↦ 0, W⟩] := by
    rintro _ hk rfl
    dsimp only [greedyDensityAux]
    simp only [hW, ↓reduceDIte]
    have hag : Cslib.Communication.Lifting.agreeOn W
        (chooseGreedyStep γ J W).1 (chooseGreedyStep γ J W).2 = W := by
      rw [hstep]
      simp [Cslib.Communication.Lifting.agreeOn]
    have hsdiff : W \ Cslib.Communication.Lifting.agreeOn W
        (chooseGreedyStep γ J W).1 (chooseGreedyStep γ J W).2 = ∅ := by
      rw [hag]
      exact Finset.sdiff_self W
    congr 1
    · ext <;> simp [hstep, Cslib.Communication.Lifting.agreeOn]
    · generalize_proofs hle
      revert hle
      rw [hsdiff]
      intro hle
      cases m with
      | zero => rfl
      | succ m' => simp [greedyDensityAux]
  exact haux #W le_rfl hm

end DensityRestoringPartition

/-! ### 3. Binary Partition and Universal Tail-Sum Entropy Inequalities -/

section EntropyBounds

/-- Binary partition entropy bound: for nonnegative `a, b` with `0 < a + b`,
`(a / (a + b)) log₂ ((a + b) / a) + (b / (a + b)) log₂ ((a + b) / b) ≤ 1`. -/
theorem binary_partition_logb_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    a / (a + b) * Real.logb 2 ((a + b) / a) +
      b / (a + b) * Real.logb 2 ((a + b) / b) ≤ 1 := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb_ne : b ≠ 0 := by linarith
    simp [hb_ne]
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha_ne : a ≠ 0 := ha_pos.ne'
    simp [ha_ne]
  set s := a + b
  set p := a / s
  set q := b / s
  have hp : 0 < p := div_pos ha_pos hab
  have hq : 0 < q := div_pos hb_pos hab
  have hpq : p + q = 1 := by
    dsimp only [p, q]
    rw [← add_div, div_self hab.ne']
  have h1 : p * Real.log (1 / (2 * p)) ≤ 1 / 2 - p := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * p) by positivity)
    have hm := mul_le_mul_of_nonneg_left h hp.le
    have hsimp : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp
    linarith
  have h2 : q * Real.log (1 / (2 * q)) ≤ 1 / 2 - q := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * q) by positivity)
    have hm := mul_le_mul_of_nonneg_left h hq.le
    have hsimp : q * (1 / (2 * q) - 1) = 1 / 2 - q := by field_simp
    linarith
  have hlog_p : Real.log (1 / (2 * p)) = Real.log (s / a) - Real.log 2 := by
    have hpa : 1 / (2 * p) = (s / a) / 2 := by simp only [p]; field_simp
    rw [hpa, Real.log_div (div_pos hab ha_pos).ne' two_ne_zero]
  have hlog_q : Real.log (1 / (2 * q)) = Real.log (s / b) - Real.log 2 := by
    have hqb : 1 / (2 * q) = (s / b) / 2 := by simp only [q]; field_simp
    rw [hqb, Real.log_div (div_pos hab hb_pos).ne' two_ne_zero]
  have hsum : p * Real.log (s / a) + q * Real.log (s / b) ≤ Real.log 2 := by
    rw [hlog_p, mul_sub] at h1
    rw [hlog_q, mul_sub] at h2
    have hpq_log : p * Real.log 2 + q * Real.log 2 = Real.log 2 := by
      rw [← add_mul, hpq, one_mul]
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  change p * (Real.log (s / a) / Real.log 2) + q * (Real.log (s / b) / Real.log 2) ≤ 1
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_one hlog2]
  exact hsum

private theorem mul_neg_log_le_ent_diff {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha : 0 < a) :
    (a - b) * (-Real.log a) ≤ (a - a * Real.log a) - (b - b * Real.log b) := by
  rcases hb0.eq_or_lt with rfl | hb
  · simp only [sub_zero, zero_mul, Real.log_zero]
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h
    have hm := mul_le_mul_of_nonneg_left h hb.le
    have hsimp : b * (a / b - 1) = a - b := by field_simp
    linarith

private theorem sum_mul_neg_log_tail_le_ent :
    ∀ {m : ℕ} (p : Fin m → ℝ), (∀ i, 0 ≤ p i) →
      (∑ i : Fin m, p i * (-Real.log (∑ j : Fin m with i ≤ j, p j))) ≤
        (∑ i : Fin m, p i) - (∑ i : Fin m, p i) * Real.log (∑ i : Fin m, p i)
  | 0, _, _ => by simp
  | m + 1, p, hp => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    set B := ∑ k : Fin m, p k.succ
    set A := p 0 + B
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ hp k.succ
    have hp0 : 0 ≤ p 0 := hp 0
    have hBA : B ≤ A := le_add_of_nonneg_left hp0
    have h0_filter : (Finset.univ.filter fun j : Fin (m + 1) ↦ (0 : Fin (m + 1)) ≤ j) =
        Finset.univ := by
      ext j; simp
    have h0_sum : (∑ j : Fin (m + 1) with (0 : Fin (m + 1)) ≤ j, p j) = A := by
      rw [h0_filter, Fin.sum_univ_succ]
    have hsucc_sum : ∀ k : Fin m,
        (∑ j : Fin (m + 1) with k.succ ≤ j, p j) = ∑ j : Fin m with k ≤ j, p j.succ := by
      intro k
      rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
      have h0 : ¬ k.succ ≤ (0 : Fin (m + 1)) := Nat.not_succ_le_zero k.1
      simp [h0, Fin.succ_le_succ_iff]
    simp only [h0_sum, hsucc_sum]
    have ih := sum_mul_neg_log_tail_le_ent (fun k : Fin m ↦ p k.succ) (fun k ↦ hp k.succ)
    change p 0 * (-Real.log A) +
        ∑ k : Fin m, p k.succ * (-Real.log (∑ j : Fin m with k ≤ j, p j.succ)) ≤
      A - A * Real.log A
    rcases hp0.eq_or_lt with hp0_zero | hp0_pos
    · have hAB : A = B := by simp [A, ← hp0_zero]
      rw [← hp0_zero, zero_mul, zero_add, hAB]
      exact ih
    · have hA_pos : 0 < A := add_pos_of_pos_of_nonneg hp0_pos hB0
      have hhead : p 0 * (-Real.log A) ≤ (A - A * Real.log A) - (B - B * Real.log B) := by
        have hp0_eq : p 0 = A - B := by simp [A]
        rw [hp0_eq]
        exact mul_neg_log_le_ent_diff hB0 hBA hA_pos
      linarith

/-- **Universal tail-entropy inequality**: for any probability vector `p : Fin m → ℝ`
(`0 ≤ p i`, `∑ i, p i = 1`),
`∑ i, p i * log₂ (1 / ∑_{j ≥ i} p_j) ≤ (Real.log 2)⁻¹`. -/
theorem sum_mul_logb_inv_tail_le {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    (∑ i : Fin m, p i * Real.logb 2 (1 / ∑ j : Fin m with i ≤ j, p j)) ≤
      (Real.log 2)⁻¹ := by
  have hln := sum_mul_neg_log_tail_le_ent p hp
  rw [hsum, Real.log_one, mul_zero, sub_zero] at hln
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm : ∀ i : Fin m,
      p i * Real.logb 2 (1 / ∑ j : Fin m with i ≤ j, p j) =
        (p i * (-Real.log (∑ j : Fin m with i ≤ j, p j))) / Real.log 2 := by
    intro i
    rw [Real.logb, one_div, Real.log_inv, mul_div_assoc]
  simp only [hterm, ← Finset.sum_div]
  rw [← one_div]
  exact div_le_div_of_nonneg_right hln hlog2.le

example :
    let X : Finset (Fin 2 → Fin 2) := Finset.univ
    ∃ pieces, IsDensityRestoringPartition 2 (1 / 2) Finset.univ X pieces :=
  exists_densityRestoringPartition (1 / 2) Finset.univ Finset.univ (by simp)

end EntropyBounds

end PaperLib.CommunicationComplexity
