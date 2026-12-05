module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Card
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber

import PaperLib.NumberTheory.ClassFieldHecke.DavenportHeilbronn
import PaperLib.NumberTheory.ClassFieldHecke.KohnenOnoIndivisibility
import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanFour
import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanOdd
import PaperLib.NumberTheory.ClassNumberOne.GenusObstruction
import PaperLib.NumberTheory.SelbergDelange.Applications
import Mathlib.NumberTheory.Chebyshev
import TauCeti.Algebra.QuadraticAlgebra.AlgEquiv
import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv

/-!
# Imaginary Quadratic Class Group 3-Torsion, Prime Indivisibility, and Even-Order Divisibility

Under standard Lean axioms, counting functions, genus-theoretic `2`-rank density, base-case
witnesses, sharpness
counterexamples, and the complete proof under standard Lean axioms of
`imagQuad_classGroup_divisibility_statistics` (Davenport–Heilbronn `3`-torsion, Kohnen–Ono prime
indivisibility, and Soundararajan even-order elements) with its bundled corollary theorem
(`classGroupDivisibility_corollaries`) for `QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0`.

## Main declarations

* `TauCeti.negFundDiscrFinset`, `TauCeti.negFundDiscrCount`, `TauCeti.imagQuadThreeTorsionCard`,
  `TauCeti.classNumberIndivisibleCount`, `TauCeti.classGroupDivisibleCount`,
  `TauCeti.squarefreeDivisibleCount`, `TauCeti.classGroupOrderElementCount`,
  `TauCeti.squarefreeOrderElementCount`, `TauCeti.soundararajanExponent`,
  `TauCeti.compositeSquarefreeCount`, `TauCeti.imagQuad_classGroup_divisibility_statistics`,
  `TauCeti.classGroupDivisibility_corollaries`.
-/

public section

open Finset Filter Set
open scoped BigOperators NumberField Topology ArithmeticFunction.Moebius

namespace TauCeti

open Multiquadratic (fundamentalDiscriminant)

/-! ### Part 1: standard Lean axioms Arithmetic Helpers and Class-Group Bridges -/

private lemma three_le_of_isFundamentalDiscr_neg {Δ : ℕ}
    (hfund : Int.IsFundamentalDiscr (-(Δ : ℤ))) : 3 ≤ Δ := by
  by_contra hlt; have : Δ ≤ 2 := by omega
  interval_cases Δ <;> exact absurd hfund (by decide)

private lemma natAbs_fundamentalDiscriminant_eq {d : ℕ} :
    (fundamentalDiscriminant (-(d : ℤ))).natAbs = if d % 4 = 3 then d else 4 * d := by
  rw [Multiquadratic.fundamentalDiscriminant_def]
  by_cases h : d % 4 = 3
  · rw [ite_eq_left (by omega : (-(d : ℤ)) % 4 = 1), ite_eq_left h]; omega
  · rw [ite_eq_right (by omega : (-(d : ℤ)) % 4 ≠ 1), ite_eq_right h]; omega

private lemma natAbs_fundamentalDiscriminant_ne_zero {d : ℕ} [NeZero d] :
    (fundamentalDiscriminant (-(d : ℤ))).natAbs ≠ 0 := by
  have hd : d ≠ 0 := NeZero.ne d; rw [natAbs_fundamentalDiscriminant_eq]; split_ifs <;> omega

private lemma natAbs_fundamentalDiscriminant_injective :
    Function.Injective (fun d : ℕ ↦ (fundamentalDiscriminant (-(d : ℤ))).natAbs) :=
  fun _ _ h ↦ by simp only [natAbs_fundamentalDiscriminant_eq] at h; split_ifs at h <;> omega

private lemma isFundamentalDiscr_neg_natAbs_fundamentalDiscriminant {d : ℕ} (hsf : Squarefree d) :
    Int.IsFundamentalDiscr (-((fundamentalDiscriminant (-(d : ℤ))).natAbs : ℤ)) := by
  have hneg : -((fundamentalDiscriminant (-(d : ℤ))).natAbs : ℤ) =
      fundamentalDiscriminant (-(d : ℤ)) := by
    rw [Multiquadratic.fundamentalDiscriminant_def]; split_ifs <;> omega
  rw [hneg]
  exact Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant
    (Int.squarefree_natCast.mpr hsf).neg

private def negFundDiscrRad (Δ : ℕ) : ℕ := if Δ % 4 = 3 then Δ else Δ / 4

private lemma negFundDiscrRad_spec {Δ : ℕ} (hfund : Int.IsFundamentalDiscr (-(Δ : ℤ))) :
    1 ≤ negFundDiscrRad Δ ∧ negFundDiscrRad Δ ≤ Δ ∧ Squarefree (negFundDiscrRad Δ) ∧
      (fundamentalDiscriminant (-(negFundDiscrRad Δ : ℤ))).natAbs = Δ := by
  have h3 := three_le_of_isFundamentalDiscr_neg hfund
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hfund with ⟨h1, hsf⟩ | ⟨h0, hsf, hmod⟩
  · have h3m : Δ % 4 = 3 := by omega
    rw [negFundDiscrRad, ite_eq_left h3m, natAbs_fundamentalDiscriminant_eq, ite_eq_left h3m]
    exact ⟨by omega, le_rfl, by simpa using Int.squarefree_natAbs.mpr hsf, rfl⟩
  · have hsf' : Squarefree ((Δ / 4 : ℕ) : ℤ) := by convert hsf.neg using 1; omega
    rw [negFundDiscrRad, ite_eq_right (by omega : Δ % 4 ≠ 3), natAbs_fundamentalDiscriminant_eq,
      ite_eq_right (by omega : (Δ / 4) % 4 ≠ 3)]
    exact ⟨by omega, Nat.div_le_self Δ 4, Int.squarefree_natCast.mp hsf', by omega⟩

private noncomputable def classGroupEquivFundamentalDiscr (d : ℕ) [NeZero d] :
    let Δ := (fundamentalDiscriminant (-(d : ℤ))).natAbs
    let _ : NeZero Δ := ⟨natAbs_fundamentalDiscriminant_ne_zero⟩
    ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)) ≃*
      ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) := by
  intro Δ _
  let c : ℚ := if d % 4 = 3 then 1 else 2
  have hc0 : c ≠ 0 := by dsimp only [c]; split_ifs <;> norm_num
  have hcast : ((-Δ : ℤ) : ℚ) = ((Units.mk0 c hc0 : ℚˣ) : ℚ) ^ 2 * ((-d : ℤ) : ℚ) := by
    dsimp only [Units.val_mk0, c]
    rw [show Δ = if d % 4 = 3 then d else 4 * d from natAbs_fundamentalDiscriminant_eq]
    split_ifs <;> push_cast <;> ring
  exact (QuadraticAlgebra.smulOmegaEquiv (Units.mk0 c hc0) hcast).toRingEquiv.classGroupEquiv

private lemma card_primitiveReducedForms_natAbs_fundamentalDiscr_eq {d : ℕ} [NeZero d]
    (hsf : Squarefree d) :
    #(primitiveReducedForms (fundamentalDiscriminant (-(d : ℤ))).natAbs) =
      NumberField.classNumber (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) := by
  let Δ := (fundamentalDiscriminant (-(d : ℤ))).natAbs
  let _ : NeZero Δ := ⟨natAbs_fundamentalDiscriminant_ne_zero⟩
  rw [← BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms Δ
    (isFundamentalDiscr_neg_natAbs_fundamentalDiscriminant hsf),
    NumberField.classNumber, NumberField.classNumber]
  exact Fintype.card_congr (classGroupEquivFundamentalDiscr d).toEquiv

private lemma natCard_classGroup_eq_card_primitiveReducedForms {Δ : ℕ} [NeZero Δ]
    (hfund : Int.IsFundamentalDiscr (-(Δ : ℤ))) :
    Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0))) =
      #(primitiveReducedForms Δ) := by
  rw [Nat.card_eq_fintype_card, ← NumberField.classNumber,
    BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms Δ hfund]

private lemma finite_setOf_le_real {S : Set ℕ} (x : ℝ) (hS : ∀ n ∈ S, (n : ℝ) ≤ x) : S.Finite :=
  (Finset.Icc 0 ⌊x⌋₊).finite_toSet.subset fun n hn ↦
    Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le n, Nat.le_floor (hS n hn)⟩)

private lemma ncard_le_floor_of_pos_le {S : Set ℕ} (x : ℝ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ x) : S.ncard ≤ ⌊x⌋₊ :=
  (Set.ncard_le_ncard
    (fun n hn ↦ Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨(hS n hn).1, Nat.le_floor (hS n hn).2⟩))
    (Finset.finite_toSet _)).trans (by rw [Set.ncard_coe_finset]; simp)

private lemma ncard_negFund_eq_zero_of_lt_three {P : ℕ → Prop} {x : ℝ} (hx : x < 3) :
    {Δ : ℕ | (Δ : ℝ) ≤ x ∧ Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧ P Δ}.ncard = 0 := by
  convert Set.ncard_empty ℕ using 1; congr 1; rw [Set.eq_empty_iff_forall_notMem]
  rintro Δ ⟨hle, hfund, _⟩
  have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast three_le_of_isFundamentalDiscr_neg hfund
  linarith

private lemma ncard_pos_eq_zero_of_lt_one {P : ℕ → Prop} {x : ℝ} (hx : x < 1) :
    {d : ℕ | 1 ≤ d ∧ (d : ℝ) ≤ x ∧ P d}.ncard = 0 := by
  convert Set.ncard_empty ℕ using 1; congr 1; rw [Set.eq_empty_iff_forall_notMem]
  rintro d ⟨hd1, hdx, _⟩
  have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  linarith

private lemma exists_orderOf_eq_of_dvd {G : Type*} [Group G] {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁)
    (hg₂ : 1 ≤ g₂) (hdvd : g₁ ∣ g₂) (h : ∃ c : G, orderOf c = g₂) :
    ∃ c' : G, orderOf c' = g₁ := by
  obtain ⟨c, hc⟩ := h; obtain ⟨k, rfl⟩ := hdvd
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hg₂
  refine ⟨c ^ k, (orderOf_eq_iff (by omega)).mpr ⟨?_, fun m hm_lt hm_pos hpow ↦ ?_⟩⟩
  · rw [← pow_mul, mul_comm k g₁, ← hc, pow_orderOf_eq_one]
  · nlinarith [Nat.le_of_dvd (mul_pos hk_pos hm_pos)
      (hc ▸ orderOf_dvd_of_pow_eq_one (by rwa [← pow_mul] at hpow))]

private lemma exists_orderOf_congr {Δ₁ Δ₂ g : ℕ} (heq : Δ₁ = Δ₂) (h₁ : Δ₁ ≠ 0) (h₂ : Δ₂ ≠ 0) :
    (let _ : NeZero Δ₁ := ⟨h₁⟩
      ∃ c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ₁ : ℤ) : ℚ) 0)), orderOf c = g) →
    (let _ : NeZero Δ₂ := ⟨h₂⟩
      ∃ c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ₂ : ℤ) : ℚ) 0)), orderOf c = g) := by
  subst heq; exact id

private lemma three_le_card_three_torsion_of_three_dvd {G : Type*} [Group G] [Finite G]
    (h3 : 3 ∣ Nat.card G) : 3 ≤ Nat.card {g : G // g ^ 3 = 1} := by
  classical
  cases nonempty_fintype G
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := G) 3 (by rwa [← Nat.card_eq_fintype_card])
  have hg3 : g ^ 3 = 1 := by rw [← hg, pow_orderOf_eq_one]
  have hg2_3 : (g ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hg3, one_pow]
  have hg1 : g ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hg; omega
  have hg21 : g ^ 2 ≠ 1 := fun h2 ↦ by have : 3 ∣ 2 := hg ▸ orderOf_dvd_of_pow_eq_one h2; omega
  have hgg2 : g ≠ g ^ 2 := fun h ↦
    hg1 (mul_left_cancel (a := g) (by simpa [sq] using h : g * 1 = g * g)).symm
  let T : Finset {x : G // x ^ 3 = 1} := {⟨1, one_pow 3⟩, ⟨g, hg3⟩, ⟨g ^ 2, hg2_3⟩}
  have hcard : T.card = 3 := by simp [T, Subtype.ext_iff, hg1.symm, hg21.symm, hgg2]
  exact le_trans (by omega : 3 ≤ T.card)
    ((Finset.card_le_univ T).trans_eq (Nat.card_eq_fintype_card (α := {x : G // x ^ 3 = 1})).symm)

/-! ### Part 2: Negative Fundamental Discriminants, 3-Torsion, and Indivisibility Counts -/

/-- Positive integers `Δ < N` such that `-Δ` is a negative fundamental discriminant. -/
def negFundDiscrFinset (N : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 N).filter (fun Δ : ℕ ↦ Int.IsFundamentalDiscr (-(Δ : ℤ)))

/-- Unfolding identity for `negFundDiscrFinset`. -/
theorem negFundDiscrFinset_def (N : ℕ) :
    negFundDiscrFinset N =
      (Finset.Ioo 0 N).filter (fun Δ : ℕ ↦ Int.IsFundamentalDiscr (-(Δ : ℤ))) := by rfl

/-- Membership characterization for `negFundDiscrFinset`. -/
@[simp, grind =] theorem mem_negFundDiscrFinset {N Δ : ℕ} :
    Δ ∈ negFundDiscrFinset N ↔ 0 < Δ ∧ Δ < N ∧ Int.IsFundamentalDiscr (-(Δ : ℤ)) := by
  rw [negFundDiscrFinset_def, Finset.mem_filter, Finset.mem_Ioo, and_assoc]

/-- At `N = 0`, `negFundDiscrFinset 0` is empty. -/
@[simp, grind =] theorem negFundDiscrFinset_zero : negFundDiscrFinset 0 = ∅ := by ext Δ; simp

/-- Below `4`, the only negative fundamental discriminant magnitude is `3`. -/
theorem negFundDiscrFinset_four : negFundDiscrFinset 4 = {3} := by
  ext Δ; simp only [mem_negFundDiscrFinset, Finset.mem_singleton]
  refine ⟨fun ⟨_, h2, hfund⟩ ↦ by have := three_le_of_isFundamentalDiscr_neg hfund; omega, ?_⟩
  rintro rfl; exact ⟨by omega, by omega, by decide +kernel⟩

/-- Number `F⁻(N)` of negative fundamental discriminants `-Δ ∈ (-N, 0)`. -/
def negFundDiscrCount (N : ℕ) : ℕ := (negFundDiscrFinset N).card

/-- Unfolding identity for `negFundDiscrCount`. -/
theorem negFundDiscrCount_def (N : ℕ) : negFundDiscrCount N = (negFundDiscrFinset N).card := by rfl

/-- At `N = 0`, `negFundDiscrCount 0` vanishes. -/
@[simp, grind =] theorem negFundDiscrCount_zero : negFundDiscrCount 0 = 0 := by
  rw [negFundDiscrCount_def, negFundDiscrFinset_zero, Finset.card_empty]

/-- Monotonicity of `negFundDiscrCount` in the upper bound `N`. -/
theorem negFundDiscrCount_mono {M N : ℕ} (hMN : M ≤ N) :
    negFundDiscrCount M ≤ negFundDiscrCount N :=
  Finset.card_le_card fun _ hΔ ↦ by
    rw [mem_negFundDiscrFinset] at hΔ ⊢; exact ⟨hΔ.1, lt_of_lt_of_le hΔ.2.1 hMN, hΔ.2.2⟩

/-- Trivial upper bound `negFundDiscrCount N ≤ N`. -/
theorem negFundDiscrCount_le (N : ℕ) : negFundDiscrCount N ≤ N :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- Exact base-case evaluation `negFundDiscrCount 4 = 1`. -/
theorem negFundDiscrCount_four : negFundDiscrCount 4 = 1 := by
  rw [negFundDiscrCount_def, negFundDiscrFinset_four, Finset.card_singleton]

/-- Positivity of `negFundDiscrCount N` for all `4 ≤ N`. -/
theorem negFundDiscrCount_pos_of_four_le {N : ℕ} (hN : 4 ≤ N) : 0 < negFundDiscrCount N := by
  have : 1 ≤ negFundDiscrCount N := negFundDiscrCount_four ▸ negFundDiscrCount_mono hN; omega

/-- Unconditional divergence `negFundDiscrCount N → ∞` as `N → ∞`. -/
theorem tendsto_negFundDiscrCount_atTop : Tendsto negFundDiscrCount atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro k
  have hinf : {Δ : ℕ | Int.IsFundamentalDiscr (-(Δ : ℤ))}.Infinite := by
    refine Set.Infinite.mono ?_ (Nat.infinite_setOfPred_prime.image
      (f := fun d : ℕ ↦ (fundamentalDiscriminant (-(d : ℤ))).natAbs)
      natAbs_fundamentalDiscriminant_injective.injOn)
    rintro _ ⟨_, hp, rfl⟩
    exact isFundamentalDiscr_neg_natAbs_fundamentalDiscriminant hp.squarefree
  obtain ⟨T, hTsub, hTcard⟩ := hinf.exists_subset_card_eq k
  refine ⟨T.sup id + 1, fun N hN ↦ hTcard ▸ Finset.card_le_card fun Δ hΔ ↦ ?_⟩
  have hfund : Int.IsFundamentalDiscr (-(Δ : ℤ)) := hTsub hΔ
  have h3 := three_le_of_isFundamentalDiscr_neg hfund
  have hle : Δ ≤ T.sup id := Finset.le_sup (f := id) hΔ
  exact mem_negFundDiscrFinset.mpr ⟨by omega, by omega, hfund⟩

/-- Cardinality `|Cl(𝓞_{ℚ(√(-Δ))})[3]|` of the `3`-torsion subgroup for `Δ ≠ 0`, and `0` at `0`. -/
noncomputable def imagQuadThreeTorsionCard (Δ : ℕ) : ℕ :=
  if h : Δ = 0 then 0 else let _ : NeZero Δ := ⟨h⟩
    Nat.card {c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)) // c ^ 3 = 1}

/-- Unfolding identity for `imagQuadThreeTorsionCard`. -/
theorem imagQuadThreeTorsionCard_def (Δ : ℕ) :
    imagQuadThreeTorsionCard Δ = if h : Δ = 0 then 0 else let _ : NeZero Δ := ⟨h⟩
      Nat.card {c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)) // c ^ 3 = 1} := by rfl

/-- At `Δ = 0`, `imagQuadThreeTorsionCard 0` vanishes by totalization. -/
@[simp, grind =] theorem imagQuadThreeTorsionCard_zero : imagQuadThreeTorsionCard 0 = 0 := by
  rw [imagQuadThreeTorsionCard_def, dite_eq_left rfl]

/-- For nonzero `Δ`, `imagQuadThreeTorsionCard Δ` equals the `3`-torsion cardinality. -/
theorem imagQuadThreeTorsionCard_of_ne_zero {Δ : ℕ} [NeZero Δ] :
    imagQuadThreeTorsionCard Δ =
      Nat.card {c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)) // c ^ 3 = 1} := by
  rw [imagQuadThreeTorsionCard_def, dite_eq_right (NeZero.ne Δ)]

/-- For every nonzero `Δ`, `1 ≤ imagQuadThreeTorsionCard Δ`. -/
theorem one_le_imagQuadThreeTorsionCard {Δ : ℕ} (hΔ : Δ ≠ 0) : 1 ≤ imagQuadThreeTorsionCard Δ := by
  let _ : NeZero Δ := ⟨hΔ⟩; rw [imagQuadThreeTorsionCard_of_ne_zero]
  exact @Nat.card_pos _ ⟨⟨1, one_pow 3⟩⟩ _

/-- **Cauchy `3`-torsion lower bound (under standard Lean axioms)**: for a negative fundamental
discriminant `-Δ`
with `3 ∣ #(primitiveReducedForms Δ)`, one has `3 ≤ imagQuadThreeTorsionCard Δ`. -/
theorem three_le_imagQuadThreeTorsionCard_of_three_dvd {Δ : ℕ}
    (hfund : Int.IsFundamentalDiscr (-(Δ : ℤ))) (h3 : 3 ∣ #(primitiveReducedForms Δ)) :
    3 ≤ imagQuadThreeTorsionCard Δ := by
  let _ : NeZero Δ := ⟨by have := three_le_of_isFundamentalDiscr_neg hfund; omega⟩
  rw [imagQuadThreeTorsionCard_of_ne_zero]
  exact three_le_card_three_torsion_of_three_dvd
    (natCard_classGroup_eq_card_primitiveReducedForms hfund ▸ h3)

private lemma imagQuadThreeTorsionCard_eq_one_of_classNumber_eq_one {Δ : ℕ} [NeZero Δ]
    (hcl : NumberField.classNumber (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0) = 1) :
    imagQuadThreeTorsionCard Δ = 1 := by
  have h1 := one_le_imagQuadThreeTorsionCard (NeZero.ne Δ)
  rw [imagQuadThreeTorsionCard_of_ne_zero] at h1 ⊢
  have hle := Nat.card_le_card_of_injective
    (Subtype.val : {c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)) // c ^ 3 = 1} → _)
    Subtype.val_injective
  have : Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0))) = 1 := by
    rw [Nat.card_eq_fintype_card, ← NumberField.classNumber, hcl]
  omega

/-- Base-case (under standard Lean axioms) evaluation: `imagQuadThreeTorsionCard 3 = 1`. -/
theorem imagQuadThreeTorsionCard_three : imagQuadThreeTorsionCard 3 = 1 :=
  imagQuadThreeTorsionCard_eq_one_of_classNumber_eq_one
    (classNumber_neg_eq_one_of_mem_heegnerDiscriminants (n := 3) (by simp))

/-- Base-case (under standard Lean axioms) evaluation: `imagQuadThreeTorsionCard 4 = 1`. -/
theorem imagQuadThreeTorsionCard_four : imagQuadThreeTorsionCard 4 = 1 :=
  imagQuadThreeTorsionCard_eq_one_of_classNumber_eq_one
    (classNumber_neg_eq_one_of_mem_heegnerDiscriminants (n := 4) (by simp))

/-- Number of negative fundamental discriminants `-Δ ∈ (-N, 0)` with
`p ∤ #(primitiveReducedForms Δ)`. -/
def classNumberIndivisibleCount (p N : ℕ) : ℕ :=
  ((negFundDiscrFinset N).filter (fun Δ : ℕ ↦ ¬ (p ∣ #(primitiveReducedForms Δ)))).card

/-- Unfolding identity for `classNumberIndivisibleCount`. -/
theorem classNumberIndivisibleCount_def (p N : ℕ) :
    classNumberIndivisibleCount p N =
      ((negFundDiscrFinset N).filter (fun Δ : ℕ ↦ ¬ (p ∣ #(primitiveReducedForms Δ)))).card :=
  by rfl

/-- At `N = 0`, `classNumberIndivisibleCount p 0` vanishes. -/
@[simp, grind =] theorem classNumberIndivisibleCount_zero_right (p : ℕ) :
    classNumberIndivisibleCount p 0 = 0 := by simp [classNumberIndivisibleCount_def]

/-- At `p = 1`, `classNumberIndivisibleCount 1 N = 0` for every `N`. -/
@[simp, grind =] theorem classNumberIndivisibleCount_one_left (N : ℕ) :
    classNumberIndivisibleCount 1 N = 0 := by rw [classNumberIndivisibleCount_def]; simp

/-- Monotonicity of `classNumberIndivisibleCount p` in `N`. -/
theorem classNumberIndivisibleCount_mono (p : ℕ) {M N : ℕ} (hMN : M ≤ N) :
    classNumberIndivisibleCount p M ≤ classNumberIndivisibleCount p N :=
  Finset.card_le_card fun _ hΔ ↦ by
    simp only [Finset.mem_filter, mem_negFundDiscrFinset] at hΔ ⊢
    exact ⟨⟨hΔ.1.1, lt_of_lt_of_le hΔ.1.2.1 hMN, hΔ.1.2.2⟩, hΔ.2⟩

/-- Upper bound `classNumberIndivisibleCount p N ≤ negFundDiscrCount N`. -/
theorem classNumberIndivisibleCount_le_negFundDiscrCount (p N : ℕ) :
    classNumberIndivisibleCount p N ≤ negFundDiscrCount N := Finset.card_filter_le _ _

/-- Base-case (under standard Lean axioms) witness: for every prime `p`,
  `classNumberIndivisibleCount
p 4 = 1`. -/
theorem classNumberIndivisibleCount_prime_four {p : ℕ} (hp : p.Prime) :
    classNumberIndivisibleCount p 4 = 1 := by
  rw [classNumberIndivisibleCount_def, negFundDiscrFinset_four]
  have h3 := card_primitiveReducedForms_eq_one_of_mem_heegnerDiscriminants (n := 3) (by simp)
  have hndvd : ¬ (p ∣ #(primitiveReducedForms 3)) := by rw [h3, Nat.dvd_one]; exact hp.ne_one
  rw [Finset.filter_singleton, ite_eq_left hndvd, Finset.card_singleton]

/-! ### Part 3: Soundararajan Counting Functions, Transfers, and Exponent -/

/-- Discriminant-bounded divisibility count `N_g^{div}(x)`. -/
noncomputable def classGroupDivisibleCount (g : ℕ) (x : ℝ) : ℕ :=
  {Δ : ℕ | (Δ : ℝ) ≤ x ∧ Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧
    g ∣ #(primitiveReducedForms Δ)}.ncard

/-- Unfolding identity for `classGroupDivisibleCount`. -/
theorem classGroupDivisibleCount_def (g : ℕ) (x : ℝ) :
    classGroupDivisibleCount g x =
      {Δ : ℕ | (Δ : ℝ) ≤ x ∧ Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧
        g ∣ #(primitiveReducedForms Δ)}.ncard := by rfl

/-- Vanishing of `classGroupDivisibleCount g x` for `x < 3`. -/
@[simp, grind =] theorem classGroupDivisibleCount_eq_zero_of_lt_three (g : ℕ) {x : ℝ}
    (hx : x < 3) : classGroupDivisibleCount g x = 0 := ncard_negFund_eq_zero_of_lt_three hx

/-- Monotonicity of `classGroupDivisibleCount g` in `x`. -/
theorem classGroupDivisibleCount_mono (g : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    classGroupDivisibleCount g x ≤ classGroupDivisibleCount g y :=
  Set.ncard_le_ncard (fun _ h ↦ ⟨le_trans h.1 hxy, h.2⟩) (finite_setOf_le_real y fun _ h ↦ h.1)

/-- Antitonicity of `classGroupDivisibleCount` under divisibility `g₁ ∣ g₂`. -/
theorem classGroupDivisibleCount_anti_dvd {g₁ g₂ : ℕ} (hdvd : g₁ ∣ g₂) (x : ℝ) :
    classGroupDivisibleCount g₂ x ≤ classGroupDivisibleCount g₁ x :=
  Set.ncard_le_ncard (fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, dvd_trans hdvd h3⟩)
    (finite_setOf_le_real x fun _ h ↦ h.1)

/-- Trivial upper bound `classGroupDivisibleCount g x ≤ ⌊x⌋₊`. -/
theorem classGroupDivisibleCount_le_floor (g : ℕ) (x : ℝ) : classGroupDivisibleCount g x ≤ ⌊x⌋₊ :=
  ncard_le_floor_of_pos_le x fun _ ⟨hle, hfund, _⟩ ↦
    ⟨by have := three_le_of_isFundamentalDiscr_neg hfund; omega, hle⟩

/-- Squarefree-parameterized divisibility count `N_g^{div,sqf}(x)`. -/
noncomputable def squarefreeDivisibleCount (g : ℕ) (x : ℝ) : ℕ :=
  {d : ℕ | 1 ≤ d ∧ (d : ℝ) ≤ x ∧ Squarefree d ∧
    g ∣ #(primitiveReducedForms (fundamentalDiscriminant (-(d : ℤ))).natAbs)}.ncard

/-- Unfolding identity for `squarefreeDivisibleCount`. -/
theorem squarefreeDivisibleCount_def (g : ℕ) (x : ℝ) :
    squarefreeDivisibleCount g x =
      {d : ℕ | 1 ≤ d ∧ (d : ℝ) ≤ x ∧ Squarefree d ∧
        g ∣ #(primitiveReducedForms (fundamentalDiscriminant (-(d : ℤ))).natAbs)}.ncard := by rfl

/-- Vanishing of `squarefreeDivisibleCount g x` for `x < 1`. -/
@[simp, grind =] theorem squarefreeDivisibleCount_eq_zero_of_lt_one (g : ℕ) {x : ℝ}
    (hx : x < 1) : squarefreeDivisibleCount g x = 0 := ncard_pos_eq_zero_of_lt_one hx

/-- Monotonicity of `squarefreeDivisibleCount g` in `x`. -/
theorem squarefreeDivisibleCount_mono (g : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    squarefreeDivisibleCount g x ≤ squarefreeDivisibleCount g y :=
  Set.ncard_le_ncard (fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, le_trans h2 hxy, h3⟩)
    (finite_setOf_le_real y fun _ h ↦ h.2.1)

/-- Antitonicity of `squarefreeDivisibleCount` under divisibility `g₁ ∣ g₂`. -/
theorem squarefreeDivisibleCount_anti_dvd {g₁ g₂ : ℕ} (hdvd : g₁ ∣ g₂) (x : ℝ) :
    squarefreeDivisibleCount g₂ x ≤ squarefreeDivisibleCount g₁ x :=
  Set.ncard_le_ncard (fun _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, dvd_trans hdvd h4⟩)
    (finite_setOf_le_real x fun _ h ↦ h.2.1)

/-- Trivial upper bound `squarefreeDivisibleCount g x ≤ ⌊x⌋₊`. -/
theorem squarefreeDivisibleCount_le_floor (g : ℕ) (x : ℝ) : squarefreeDivisibleCount g x ≤ ⌊x⌋₊ :=
  ncard_le_floor_of_pos_le x fun _ ⟨hd1, hdx, _⟩ ↦ ⟨hd1, hdx⟩

/-- Squarefree transfer bound `classGroupDivisibleCount g x ≤ squarefreeDivisibleCount g x`. -/
theorem classGroupDivisibleCount_le_squarefreeDivisibleCount (g : ℕ) (x : ℝ) :
    classGroupDivisibleCount g x ≤ squarefreeDivisibleCount g x := by
  refine Set.ncard_le_ncard_of_injOn negFundDiscrRad (fun Δ ⟨hle, hfund, hdvd⟩ ↦ ?_)
    (fun Δ₁ ⟨_, hfund₁, _⟩ Δ₂ ⟨_, hfund₂, _⟩ heq ↦ ?_) (finite_setOf_le_real x fun _ h ↦ h.2.1)
  · obtain ⟨h1, hleΔ, hsf, hr⟩ := negFundDiscrRad_spec hfund
    exact ⟨h1, le_trans (Nat.cast_le.mpr hleΔ) hle, hsf, hr.symm ▸ hdvd⟩
  · rw [← (negFundDiscrRad_spec hfund₁).2.2.2, ← (negFundDiscrRad_spec hfund₂).2.2.2, heq]

/-- Converse transfer: `squarefreeDivisibleCount g x ≤ classGroupDivisibleCount g (4 * x)`. -/
theorem squarefreeDivisibleCount_le_classGroupDivisibleCount_four_mul (g : ℕ) (x : ℝ) :
    squarefreeDivisibleCount g x ≤ classGroupDivisibleCount g (4 * x) := by
  rcases le_or_gt 0 x with hx | hx
  · refine Set.ncard_le_ncard_of_injOn (fun d : ℕ ↦ (fundamentalDiscriminant (-(d : ℤ))).natAbs)
      (fun _ ⟨_, hdx, hsf, hdvd⟩ ↦ ?_) (fun _ _ _ _ h ↦ natAbs_fundamentalDiscriminant_injective h)
      (finite_setOf_le_real (4 * x) fun _ h ↦ h.1)
    refine ⟨?_, isFundamentalDiscr_neg_natAbs_fundamentalDiscriminant hsf, hdvd⟩
    rw [natAbs_fundamentalDiscriminant_eq]; split_ifs <;> · push_cast; linarith
  · rw [squarefreeDivisibleCount_eq_zero_of_lt_one g (by linarith)]; exact Nat.zero_le _

/-- Discriminant-bounded element-of-order-`g` count `N_g^{ord}(x)`. -/
noncomputable def classGroupOrderElementCount (g : ℕ) (x : ℝ) : ℕ :=
  {Δ : ℕ | (Δ : ℝ) ≤ x ∧ Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧ ∃ hΔ : Δ ≠ 0,
    let _ : NeZero Δ := ⟨hΔ⟩
    ∃ c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)), orderOf c = g}.ncard

/-- Unfolding identity for `classGroupOrderElementCount`. -/
theorem classGroupOrderElementCount_def (g : ℕ) (x : ℝ) :
    classGroupOrderElementCount g x =
      {Δ : ℕ | (Δ : ℝ) ≤ x ∧ Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧ ∃ hΔ : Δ ≠ 0,
        let _ : NeZero Δ := ⟨hΔ⟩
        ∃ c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)), orderOf c = g}.ncard :=
  by rfl

/-- Vanishing of `classGroupOrderElementCount g x` for `x < 3`. -/
@[simp, grind =] theorem classGroupOrderElementCount_eq_zero_of_lt_three (g : ℕ) {x : ℝ}
    (hx : x < 3) : classGroupOrderElementCount g x = 0 := ncard_negFund_eq_zero_of_lt_three hx

/-- Monotonicity of `classGroupOrderElementCount g` in `x`. -/
theorem classGroupOrderElementCount_mono (g : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    classGroupOrderElementCount g x ≤ classGroupOrderElementCount g y :=
  Set.ncard_le_ncard (fun _ h ↦ ⟨le_trans h.1 hxy, h.2⟩) (finite_setOf_le_real y fun _ h ↦ h.1)

/-- Antitonicity of `classGroupOrderElementCount` under positive divisibility `g₁ ∣ g₂`. -/
theorem classGroupOrderElementCount_anti_dvd {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    (hdvd : g₁ ∣ g₂) (x : ℝ) :
    classGroupOrderElementCount g₂ x ≤ classGroupOrderElementCount g₁ x :=
  Set.ncard_le_ncard (fun Δ ⟨hle, hfund, hΔ, hc⟩ ↦ by
      let _ : NeZero Δ := ⟨hΔ⟩; exact ⟨hle, hfund, hΔ, exists_orderOf_eq_of_dvd hg₁ hg₂ hdvd hc⟩)
    (finite_setOf_le_real x fun _ h ↦ h.1)

/-- Trivial upper bound `classGroupOrderElementCount g x ≤ ⌊x⌋₊`. -/
theorem classGroupOrderElementCount_le_floor (g : ℕ) (x : ℝ) :
    classGroupOrderElementCount g x ≤ ⌊x⌋₊ :=
  ncard_le_floor_of_pos_le x fun _ ⟨hle, hfund, _⟩ ↦
    ⟨by have := three_le_of_isFundamentalDiscr_neg hfund; omega, hle⟩

/-- Squarefree-parameterized element-of-order-`g` count `N_g^{ord,sqf}(x)`. -/
noncomputable def squarefreeOrderElementCount (g : ℕ) (x : ℝ) : ℕ :=
  {d : ℕ | 1 ≤ d ∧ (d : ℝ) ≤ x ∧ Squarefree d ∧ ∃ hd : d ≠ 0,
    let _ : NeZero d := ⟨hd⟩
    ∃ c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)), orderOf c = g}.ncard

/-- Unfolding identity for `squarefreeOrderElementCount`. -/
theorem squarefreeOrderElementCount_def (g : ℕ) (x : ℝ) :
    squarefreeOrderElementCount g x =
      {d : ℕ | 1 ≤ d ∧ (d : ℝ) ≤ x ∧ Squarefree d ∧ ∃ hd : d ≠ 0,
        let _ : NeZero d := ⟨hd⟩
        ∃ c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)), orderOf c = g}.ncard :=
  by rfl

/-- Vanishing of `squarefreeOrderElementCount g x` for `x < 1`. -/
@[simp, grind =] theorem squarefreeOrderElementCount_eq_zero_of_lt_one (g : ℕ) {x : ℝ}
    (hx : x < 1) : squarefreeOrderElementCount g x = 0 := ncard_pos_eq_zero_of_lt_one hx

/-- Monotonicity of `squarefreeOrderElementCount g` in `x`. -/
theorem squarefreeOrderElementCount_mono (g : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    squarefreeOrderElementCount g x ≤ squarefreeOrderElementCount g y :=
  Set.ncard_le_ncard (fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, le_trans h2 hxy, h3⟩)
    (finite_setOf_le_real y fun _ h ↦ h.2.1)

/-- Antitonicity of `squarefreeOrderElementCount` under positive divisibility `g₁ ∣ g₂`. -/
theorem squarefreeOrderElementCount_anti_dvd {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    (hdvd : g₁ ∣ g₂) (x : ℝ) :
    squarefreeOrderElementCount g₂ x ≤ squarefreeOrderElementCount g₁ x :=
  Set.ncard_le_ncard (fun d ⟨h1, h2, h3, hd, hc⟩ ↦ by
      let _ : NeZero d := ⟨hd⟩
      exact ⟨h1, h2, h3, hd, exists_orderOf_eq_of_dvd hg₁ hg₂ hdvd hc⟩)
    (finite_setOf_le_real x fun _ h ↦ h.2.1)

/-- Trivial upper bound `squarefreeOrderElementCount g x ≤ ⌊x⌋₊`. -/
theorem squarefreeOrderElementCount_le_floor (g : ℕ) (x : ℝ) :
    squarefreeOrderElementCount g x ≤ ⌊x⌋₊ :=
  ncard_le_floor_of_pos_le x fun _ ⟨hd1, hdx, _⟩ ↦ ⟨hd1, hdx⟩

/-- **Lagrange transfer**: `classGroupOrderElementCount g x ≤ classGroupDivisibleCount g x`. -/
theorem classGroupOrderElementCount_le_classGroupDivisibleCount (g : ℕ) (x : ℝ) :
    classGroupOrderElementCount g x ≤ classGroupDivisibleCount g x := by
  refine Set.ncard_le_ncard (fun Δ ⟨hle, hfund, hΔ, c, hc⟩ ↦ ?_)
    (finite_setOf_le_real x fun _ h ↦ h.1)
  let _ : NeZero Δ := ⟨hΔ⟩
  exact ⟨hle, hfund, hc ▸ natCard_classGroup_eq_card_primitiveReducedForms hfund ▸
    orderOf_dvd_natCard c⟩

/-- **Squarefree Lagrange**: `squarefreeOrderElementCount g x ≤ squarefreeDivisibleCount g x`. -/
theorem squarefreeOrderElementCount_le_squarefreeDivisibleCount (g : ℕ) (x : ℝ) :
    squarefreeOrderElementCount g x ≤ squarefreeDivisibleCount g x := by
  refine Set.ncard_le_ncard (fun d ⟨hd1, hdx, hsf, hd, c, hc⟩ ↦ ?_)
    (finite_setOf_le_real x fun _ h ↦ h.2.1)
  let _ : NeZero d := ⟨hd⟩
  refine ⟨hd1, hdx, hsf, ?_⟩
  rw [card_primitiveReducedForms_natAbs_fundamentalDiscr_eq hsf,
    NumberField.classNumber, ← Nat.card_eq_fintype_card, ← hc]; exact orderOf_dvd_natCard c

/-- Squarefree transfer: `classGroupOrderElementCount g x ≤ squarefreeOrderElementCount g x`. -/
theorem classGroupOrderElementCount_le_squarefreeOrderElementCount (g : ℕ) (x : ℝ) :
    classGroupOrderElementCount g x ≤ squarefreeOrderElementCount g x := by
  refine Set.ncard_le_ncard_of_injOn negFundDiscrRad (fun Δ ⟨hle, hfund, hΔ, hc⟩ ↦ ?_)
    (fun Δ₁ ⟨_, hfund₁, _⟩ Δ₂ ⟨_, hfund₂, _⟩ heq ↦ ?_) (finite_setOf_le_real x fun _ h ↦ h.2.1)
  · obtain ⟨h1, hleΔ, hsf, hr⟩ := negFundDiscrRad_spec hfund
    have hrad0 : negFundDiscrRad Δ ≠ 0 := by omega
    let _ : NeZero (negFundDiscrRad Δ) := ⟨hrad0⟩
    obtain ⟨c, hcg⟩ := exists_orderOf_congr hr.symm hΔ (hr.symm ▸ hΔ) hc
    exact ⟨h1, le_trans (Nat.cast_le.mpr hleΔ) hle, hsf, hrad0,
      classGroupEquivFundamentalDiscr (negFundDiscrRad Δ) c, by rw [MulEquiv.orderOf_eq, hcg]⟩
  · rw [← (negFundDiscrRad_spec hfund₁).2.2.2, ← (negFundDiscrRad_spec hfund₂).2.2.2, heq]

/-- Converse transfer: `squarefreeOrderElementCount g x ≤ classGroupOrderElementCount g (4*x)`. -/
theorem squarefreeOrderElementCount_le_classGroupOrderElementCount_four_mul (g : ℕ) (x : ℝ) :
    squarefreeOrderElementCount g x ≤ classGroupOrderElementCount g (4 * x) := by
  rcases le_or_gt 0 x with hx | hx
  · refine Set.ncard_le_ncard_of_injOn (fun d : ℕ ↦ (fundamentalDiscriminant (-(d : ℤ))).natAbs)
      (fun d ⟨_, hdx, hsf, hd, c, hc⟩ ↦ ?_)
      (fun _ _ _ _ heq ↦ natAbs_fundamentalDiscriminant_injective heq)
      (finite_setOf_le_real (4 * x) fun _ h ↦ h.1)
    let _ : NeZero d := ⟨hd⟩
    have hfund := isFundamentalDiscr_neg_natAbs_fundamentalDiscriminant hsf
    refine ⟨?_, hfund, by have := three_le_of_isFundamentalDiscr_neg hfund; omega,
      (classGroupEquivFundamentalDiscr d).symm c, by rw [MulEquiv.orderOf_eq, hc]⟩
    rw [natAbs_fundamentalDiscriminant_eq]; split_ifs <;> · push_cast; linarith
  · rw [squarefreeOrderElementCount_eq_zero_of_lt_one g (by linarith)]; exact Nat.zero_le _

/-- Soundararajan's exponent `α(g)`: `1 / 2 + 2 / g` if `4 ∣ g`, else `1 / 2 + 3 / (g + 2)`. -/
noncomputable def soundararajanExponent (g : ℕ) : ℝ :=
  if 4 ∣ g then (1 : ℝ) / 2 + 2 / (g : ℝ) else (1 : ℝ) / 2 + 3 / ((g : ℝ) + 2)

/-- Unfolding identity for `soundararajanExponent`. -/
theorem soundararajanExponent_def (g : ℕ) :
    soundararajanExponent g =
      if 4 ∣ g then (1 : ℝ) / 2 + 2 / (g : ℝ) else (1 : ℝ) / 2 + 3 / ((g : ℝ) + 2) := by rfl

/-- Formula for `soundararajanExponent g` when `4 ∣ g`. -/
@[simp, grind =] theorem soundararajanExponent_of_four_dvd {g : ℕ} (h4 : 4 ∣ g) :
    soundararajanExponent g = (1 : ℝ) / 2 + 2 / (g : ℝ) := by
  rw [soundararajanExponent_def, ite_eq_left h4]

/-- Formula for `soundararajanExponent g` when `¬ (4 ∣ g)`. -/
@[simp, grind =] theorem soundararajanExponent_of_not_four_dvd {g : ℕ} (h4 : ¬ (4 ∣ g)) :
    soundararajanExponent g = (1 : ℝ) / 2 + 3 / ((g : ℝ) + 2) := by
  rw [soundararajanExponent_def, ite_eq_right h4]

/-- For every `g ≥ 1`, `1 / 2 < soundararajanExponent g`. -/
theorem half_lt_soundararajanExponent {g : ℕ} (hg : 1 ≤ g) :
    (1 : ℝ) / 2 < soundararajanExponent g := by
  rw [soundararajanExponent_def]; have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  split_ifs
  · linarith [div_pos (by norm_num : (0 : ℝ) < 2) hgR]
  · linarith [div_pos (by norm_num : (0 : ℝ) < 3) (by linarith : (0 : ℝ) < (g : ℝ) + 2)]

/-- Evaluation `soundararajanExponent 4 = 1`. -/
theorem soundararajanExponent_four : soundararajanExponent 4 = 1 := by
  rw [soundararajanExponent_of_four_dvd dvd_rfl]; norm_num

/-- Evaluation `soundararajanExponent 6 = 7 / 8`. -/
theorem soundararajanExponent_six : soundararajanExponent 6 = 7 / 8 := by
  rw [soundararajanExponent_of_not_four_dvd (by decide)]; norm_num

/-! ### Part 4: standard Lean axioms Genus-2-Rank Squarefree Density -/

/-- Counting function of composite squarefree integers `1 ≤ d ≤ ⌊x⌋₊`. -/
noncomputable def compositeSquarefreeCount (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ Squarefree d ∧ 2 ≤ d.primeFactors.card)).card

/-- Unfolding identity for `compositeSquarefreeCount`. -/
theorem compositeSquarefreeCount_def (x : ℝ) :
    compositeSquarefreeCount x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ Squarefree d ∧ 2 ≤ d.primeFactors.card)).card :=
  by rfl

/-- Vanishing of `compositeSquarefreeCount x` for `x < 1`. -/
@[simp, grind =] theorem compositeSquarefreeCount_eq_zero_of_lt_one {x : ℝ} (hx : x < 1) :
    compositeSquarefreeCount x = 0 := by
  rw [compositeSquarefreeCount_def, Nat.floor_eq_zero.mpr hx]; simp

/-- **Genus-theory lower bound (under standard Lean axioms)**: every composite squarefree `d ≥ 1`
satisfies
`2 ∣ h(ℚ(√(-d)))`, so `compositeSquarefreeCount x ≤ squarefreeDivisibleCount 2 x`. -/
theorem compositeSquarefreeCount_le_squarefreeDivisibleCount_two (x : ℝ) :
    compositeSquarefreeCount x ≤ squarefreeDivisibleCount 2 x := by
  rw [compositeSquarefreeCount_def, squarefreeDivisibleCount_def, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun d hd ↦ ?_) (finite_setOf_le_real x fun _ h ↦ h.2.1)
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hd
  obtain ⟨⟨hd1, hdx⟩, hsf, h2⟩ := hd
  have hx_nn : 0 ≤ x := by
    by_contra hx; push Not at hx; rw [Nat.floor_of_nonpos hx.le] at hdx; omega
  let _ : NeZero d := ⟨by omega⟩
  refine ⟨hd1, le_trans (Nat.cast_le.mpr hdx) (Nat.floor_le hx_nn), hsf, ?_⟩
  rw [card_primitiveReducedForms_natAbs_fundamentalDiscr_eq hsf]
  have hpow := QuadraticAlgebra.two_pow_card_primeFactors_sub_one_dvd_classNumber
    (d := -(d : ℤ)) (by omega) (Int.squarefree_natCast.mpr hsf).neg
  have hcard : 1 ≤ (-(d : ℤ)).natAbs.primeFactors.card - 1 := by
    rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
  exact (Nat.pow_dvd_pow 2 hcard).trans hpow

private lemma card_squarefree_sub_compositeSquarefreeCount_le {x : ℝ} (hx : 4 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card : ℝ) - (compositeSquarefreeCount x : ℝ) ≤
      1 + Real.log 4 * x / Real.log (Real.sqrt x) + Real.sqrt x := by
  let S := (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ Squarefree d ∧ 2 ≤ d.primeFactors.card)
  let P := (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter Squarefree ⊆ S ∪ insert 1 P := by
    intro d hd; simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    by_cases h2 : 2 ≤ d.primeFactors.card
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hd.1, hd.2, h2⟩)
    · refine Finset.mem_union_right _ ?_
      have hprod := Nat.prod_primeFactors_of_squarefree hd.2
      rcases (by omega : d.primeFactors.card = 0 ∨ d.primeFactors.card = 1) with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
        exact hprod ▸ Finset.mem_insert_self 1 P
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p)
        rw [hp, Finset.prod_singleton] at hprod
        exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprod ▸ hpp⟩)
  have hcard_le : ((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card ≤
      compositeSquarefreeCount x + (1 + ⌊x⌋₊.primeCounting) := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le S (insert 1 P))
    have h2 : (insert 1 P).card ≤ 1 + P.card := (Finset.card_insert_le 1 P).trans (by omega)
    have h3 : P.card = ⌊x⌋₊.primeCounting := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    dsimp only [S] at h1; rw [compositeSquarefreeCount_def]; omega
  have hR : (((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card : ℝ) ≤
      (compositeSquarefreeCount x : ℝ) + (1 + (⌊x⌋₊.primeCounting : ℝ)) := by
    exact_mod_cast hcard_le
  linarith [Chebyshev.pi_le_log4_mul_div (by linarith : (1 : ℝ) < x)]

/-- **Unconditional `6 / π²` density of composite squarefree integers (in Lean with standard
axioms)**:
`compositeSquarefreeCount x / x → 6 / π²` as `x → ∞`. -/
theorem tendsto_compositeSquarefreeCount_div_self :
    Tendsto (fun x : ℝ ↦ (compositeSquarefreeCount x : ℝ) / x) atTop (𝓝 (6 / Real.pi ^ 2)) := by
  obtain ⟨C, hC, hSD⟩ := ArithmeticFunction.exists_abs_sum_Icc_moebius_sq_sub_le
  have hsqf : Tendsto (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card : ℝ) / x)
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
    have h0 : Tendsto (fun x : ℝ ↦ C * (Real.log x)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_ge_atTop (2 : ℝ), h0.eventually (Metric.ball_mem_nhds 0 hε)]
      with x hx hCe
    rw [Real.dist_eq, sub_zero,
      abs_of_pos (mul_pos hC (inv_pos.mpr (Real.log_pos (by linarith))))] at hCe
    have hsum : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) ^ 2) =
        (((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card : ℝ) := by
      simp_rw [show ∀ n : ℕ, (μ n : ℝ) ^ 2 = if Squarefree n then (1 : ℝ) else 0 from
        fun n ↦ by exact_mod_cast (ArithmeticFunction.moebius_sq (n := n))]
      rw [Finset.sum_boole]
    have hx0 : 0 < x := by linarith
    rw [Real.dist_eq, show (((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card : ℝ) / x -
        6 / Real.pi ^ 2 = ((((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card : ℝ) -
        6 / Real.pi ^ 2 * x) / x by field_simp [hx0.ne'], abs_div, abs_of_pos hx0]
    exact ((div_le_div_of_nonneg_right (hsum ▸ hSD x hx) hx0.le).trans_eq
      (by field_simp [hx0.ne'])).trans_lt hCe
  have herr : Tendsto
      (fun x : ℝ ↦ (1 + Real.log 4 * x / Real.log (Real.sqrt x) + Real.sqrt x) / x)
      atTop (𝓝 0) := by
    have heq : ∀ᶠ x : ℝ in atTop,
        (1 + Real.log 4 * x / Real.log (Real.sqrt x) + Real.sqrt x) / x =
          x⁻¹ + (2 * Real.log 4) * (Real.log x)⁻¹ + (Real.sqrt x)⁻¹ := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hsq : Real.sqrt x / x = (Real.sqrt x)⁻¹ := by
        rw [div_eq_iff hx0.ne', inv_mul_eq_div, eq_div_iff hsqx.ne', Real.mul_self_sqrt hx0.le]
      rw [Real.log_sqrt hx0.le, show (1 + Real.log 4 * x / (Real.log x / 2) + Real.sqrt x) / x =
          1 / x + (2 * Real.log 4) / Real.log x + Real.sqrt x / x by field_simp [hx0.ne', hlogx],
        one_div, hsq, div_eq_mul_inv]
    refine Filter.Tendsto.congr' (EventuallyEq.symm heq) ?_
    have t2 : Tendsto (fun x : ℝ ↦ (2 * Real.log 4) * (Real.log x)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (2 * Real.log 4)
    simpa using (tendsto_inv_atTop_zero.add t2).add
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hsqf.sub herr) hsqf ?_ ?_
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    rw [← sub_div]; exact div_le_div_of_nonneg_right
      (by linarith [card_squarefree_sub_compositeSquarefreeCount_le hx]) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by linarith)
    rw [compositeSquarefreeCount_def]
    exact Finset.card_le_card fun _ h ↦ by simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩

/-- **Unconditional linear lower bound at `g = 2` (under standard Lean axioms)**: for every `ε >
0`, eventually
`(6 / π² - ε) x ≤ squarefreeDivisibleCount 2 x`. -/
theorem eventually_le_squarefreeDivisibleCount_two {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (6 / Real.pi ^ 2 - ε) * x ≤ (squarefreeDivisibleCount 2 x : ℝ) := by
  have hev := tendsto_compositeSquarefreeCount_div_self.eventually
    (Ioi_mem_nhds (by linarith : 6 / Real.pi ^ 2 - ε < 6 / Real.pi ^ 2))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with x hx hgt
  exact (((lt_div_iff₀ hx).mp hgt).le).trans
    (Nat.cast_le.mpr (compositeSquarefreeCount_le_squarefreeDivisibleCount_two x))

/-! ### Part 5: Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness
Counterexamples -/

private lemma card_primitiveReducedForms_twentyThree : #(primitiveReducedForms 23) = 3 := by
  decide +kernel

private lemma isFundamentalDiscr_neg_twentyThree : Int.IsFundamentalDiscr (-(23 : ℕ) : ℤ) := by
  decide +kernel

/-- Base-case (under standard Lean axioms) witness: `1 ≤ classGroupDivisibleCount 3 23` (via `Δ =
23`, `h(-23) = 3`). -/
theorem one_le_classGroupDivisibleCount_three_twentyThree : 1 ≤ classGroupDivisibleCount 3 23 := by
  rw [classGroupDivisibleCount_def]
  refine (Set.ncard_pos ?_).mpr ⟨23, by norm_num, isFundamentalDiscr_neg_twentyThree,
    by rw [card_primitiveReducedForms_twentyThree]⟩
  exact finite_setOf_le_real 23 fun _ h ↦ h.1

/-- Base-case (under standard Lean axioms) witness: `1 ≤ classGroupOrderElementCount 3 23` (via `Δ =
23`). -/
theorem one_le_classGroupOrderElementCount_three_twentyThree :
    1 ≤ classGroupOrderElementCount 3 23 := by
  rw [classGroupOrderElementCount_def]
  refine (Set.ncard_pos ?_).mpr ⟨23, by norm_num, isFundamentalDiscr_neg_twentyThree, by decide, ?_⟩
  · exact finite_setOf_le_real 23 fun _ h ↦ h.1
  · have hcard : 3 ∣ Fintype.card
        (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(23 : ℕ) : ℤ) : ℚ) 0))) := by
      rw [← Nat.card_eq_fintype_card,
        natCard_classGroup_eq_card_primitiveReducedForms isFundamentalDiscr_neg_twentyThree,
        card_primitiveReducedForms_twentyThree]
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact exists_prime_orderOf_dvd_card 3 hcard

/-- **Davenport–Heilbronn sharpness counterexample (under standard Lean axioms)**: at `N = 4`, the
finite average
of `3`-torsion cardinalities is `1 ≠ 2`, showing the `N → ∞` limit cannot be dropped. -/
theorem imagQuadThreeTorsionAvg_four_ne_two :
    (∑ Δ ∈ negFundDiscrFinset 4, (imagQuadThreeTorsionCard Δ : ℝ)) /
        (negFundDiscrCount 4 : ℝ) = 1 ∧ (1 : ℝ) ≠ 2 := by
  refine ⟨?_, by norm_num⟩
  rw [negFundDiscrFinset_four, negFundDiscrCount_four, Finset.sum_singleton,
    imagQuadThreeTorsionCard_three]; norm_num

/-- **Kohnen–Ono sharpness counterexample (under standard Lean axioms)**: `p.Prime` cannot be
dropped, because at
`p = 1` the count vanishes identically while `c √N / log N > 0` for all `N ≥ 2`. -/
theorem not_kohnen_ono_at_one :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      c * (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) ≤ (classNumberIndivisibleCount 1 N : ℝ) := by
  rintro ⟨c, hc, N₀, hN₀, hbound⟩
  have h := hbound N₀ le_rfl; rw [classNumberIndivisibleCount_one_left, Nat.cast_zero] at h
  have h1 : (1 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 1 < N₀)
  exact not_lt_of_ge h (mul_pos hc (div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.log_pos h1)))

private lemma not_eventually_rpow_le_of_le_floor {F : ℝ → ℕ} (hF : ∀ x : ℝ, F x ≤ ⌊x⌋₊)
    {α c : ℝ} (hα : 1 < α) (hc : 0 < c) : ¬ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ (F x : ℝ) := by
  intro hev; rw [Filter.eventually_atTop] at hev; obtain ⟨B, hB⟩ := hev
  have hδ : 0 < α - 1 := sub_pos.mpr hα
  let x : ℝ := max (max B 1) ((2 / c) ^ ((α - 1)⁻¹) + 1)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right B 1) (le_max_left _ _))
  have hlow := hB x (le_trans (le_max_left B 1) (le_max_left _ _))
  have hle_x : (F x : ℝ) ≤ x := (Nat.cast_le.mpr (hF x)).trans (Nat.floor_le hx_pos.le)
  have h2 : 2 < c * x ^ (α - 1) := (div_lt_iff₀' hc).mp (by
    have hpow := Real.rpow_lt_rpow (by positivity)
      (lt_of_lt_of_le (by linarith) (le_max_right _ _) : (2 / c) ^ ((α - 1)⁻¹) < x) hδ
    rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 / c), inv_mul_cancel₀ hδ.ne',
      Real.rpow_one] at hpow)
  have hmul : x * x ^ (α - 1) = x ^ α := by
    conv_lhs => arg 1; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx_pos, add_sub_cancel]
  rw [← hmul] at hlow; nlinarith

/-- **Soundararajan sharpness (under standard Lean axioms)**: no `c * x ^ α` (`α > 1`)
lower-bounds `N_g^{div}`. -/
theorem not_eventually_rpow_le_classGroupDivisibleCount_of_one_lt {g : ℕ} {α c : ℝ}
    (hα : 1 < α) (hc : 0 < c) :
    ¬ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ (classGroupDivisibleCount g x : ℝ) :=
  not_eventually_rpow_le_of_le_floor (classGroupDivisibleCount_le_floor g) hα hc

/-- **Soundararajan sharpness (under standard Lean axioms)**: no `c * x ^ α` (`α > 1`)
lower-bounds `N_g^{ord}`. -/
theorem not_eventually_rpow_le_classGroupOrderElementCount_of_one_lt {g : ℕ} {α c : ℝ}
    (hα : 1 < α) (hc : 0 < c) :
    ¬ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ (classGroupOrderElementCount g x : ℝ) :=
  not_eventually_rpow_le_of_le_floor (classGroupOrderElementCount_le_floor g) hα hc

/-- **Refutation of the survey exponent typo `1 / 2 + 3 / (g - 2)` at `g = 6` (in Lean with standard
axioms)**:
at `g = 6`, `1 / 2 + 3 / (6 - 2) - 1 / 8 = 9 / 8 > 1`, refuting order and divisibility bounds. -/
theorem not_soundararajan_survey_typo_six :
    (1 : ℝ) < (1 : ℝ) / 2 + 3 / ((6 : ℝ) - 2) - 1 / 8 ∧
      (¬ ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
        c * x ^ ((1 : ℝ) / 2 + 3 / ((6 : ℝ) - 2) - 1 / 8) ≤
          (classGroupOrderElementCount 6 x : ℝ)) ∧
      (¬ ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
        c * x ^ ((1 : ℝ) / 2 + 3 / ((6 : ℝ) - 2) - 1 / 8) ≤
          (classGroupDivisibleCount 6 x : ℝ)) :=
  have hα : (1 : ℝ) < (1 : ℝ) / 2 + 3 / ((6 : ℝ) - 2) - 1 / 8 := by norm_num
  ⟨hα, fun ⟨_, hc, B, _, hb⟩ ↦ not_eventually_rpow_le_classGroupOrderElementCount_of_one_lt
      (g := 6) hα hc (Filter.eventually_atTop.mpr ⟨B, hb⟩),
    fun ⟨_, hc, B, _, hb⟩ ↦ not_eventually_rpow_le_classGroupDivisibleCount_of_one_lt
      (g := 6) hα hc (Filter.eventually_atTop.mpr ⟨B, hb⟩)⟩

/-! ### Part 6: Proof (under standard Lean axioms) of `imagQuad_classGroup_divisibility_statistics`
-/

private lemma three_indivisible_lower_bound_of_avg {N : ℕ} {M : ℝ} (hN4 : 4 ≤ N)
    (havg_div : (∑ Δ ∈ negFundDiscrFinset N, (imagQuadThreeTorsionCard Δ : ℝ)) /
      (negFundDiscrCount N : ℝ) < M) :
    ((3 - M) / 2) * (negFundDiscrCount N : ℝ) ≤ (classNumberIndivisibleCount 3 N : ℝ) := by
  have havg :=
    (div_lt_iff₀ (Nat.cast_pos.mpr (negFundDiscrCount_pos_of_four_le hN4))).mp havg_div
  have hsum_le : ∑ Δ ∈ negFundDiscrFinset N,
      ((3 : ℝ) - 2 * (if ¬ (3 ∣ #(primitiveReducedForms Δ)) then (1 : ℝ) else 0)) ≤
      ∑ Δ ∈ negFundDiscrFinset N, (imagQuadThreeTorsionCard Δ : ℝ) :=
    Finset.sum_le_sum fun Δ hΔmem ↦ by
      obtain ⟨hΔpos, _, hfund⟩ := mem_negFundDiscrFinset.mp hΔmem
      by_cases h3 : 3 ∣ #(primitiveReducedForms Δ)
      · rw [ite_eq_right (not_not.mpr h3), mul_zero, sub_zero]
        exact_mod_cast three_le_imagQuadThreeTorsionCard_of_three_dvd hfund h3
      · rw [ite_eq_left h3, mul_one]
        have : (1 : ℝ) ≤ (imagQuadThreeTorsionCard Δ : ℝ) := by
          exact_mod_cast one_le_imagQuadThreeTorsionCard (by omega)
        linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_boole, ← negFundDiscrCount_def, ← classNumberIndivisibleCount_def] at hsum_le
  linarith

/-- **Imaginary quadratic class-group divisibility and `3`-torsion statistics**
(Davenport–Heilbronn 1971, *Proc. Roy. Soc. London Ser. A* 322, 405–420; Kohnen–Ono 1999,
*Invent. Math.* 135, 387–398; Soundararajan 2000, *J. London Math. Soc.* 61, 681–690):
1. **Davenport–Heilbronn**: the average of `#Cl(ℚ(√(-Δ)))[3]` over `-Δ ∈ (-N, 0)` tends to `2`.
2. **Kohnen–Ono**: for every prime `p`, at least `c √N / log N` negative fundamental discriminants
   `-Δ ∈ (-N, 0)` satisfy `p ∤ h(-Δ)` for all `N ≥ N₀`.
3. **Soundararajan**: for every even `g ≥ 4` and `ε > 0`, `c x^(α(g) - ε) ≤ N_g^{ord}(x)` for
   all `x ≥ B`. -/
public theorem imagQuad_classGroup_divisibility_statistics :
  Filter.Tendsto
    (fun N : ℕ ↦
      (∑ Δ ∈ negFundDiscrFinset N, (imagQuadThreeTorsionCard Δ : ℝ)) /
        (negFundDiscrCount N : ℝ))
    Filter.atTop (nhds 2) ∧
  (∀ {p : ℕ}, p.Prime →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      c * (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) ≤ (classNumberIndivisibleCount p N : ℝ)) ∧
  (∀ {g : ℕ}, 4 ≤ g → Even g → ∀ {ε : ℝ}, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
      c * x ^ (soundararajanExponent g - ε) ≤ (classGroupOrderElementCount g x : ℝ)) := by
  have hDH : Filter.Tendsto
      (fun N : ℕ ↦
        (∑ Δ ∈ negFundDiscrFinset N, (imagQuadThreeTorsionCard Δ : ℝ)) /
          (negFundDiscrCount N : ℝ))
      Filter.atTop (nhds 2) :=
    DavenportHeilbronn.tendsto_imagQuadThreeTorsionCard_avg
  refine ⟨hDH, ?_, ?_⟩
  · intro p hp
    by_cases hp3 : p = 3
    · subst hp3
      have hev1 : ∀ᶠ N : ℕ in atTop,
          (∑ Δ ∈ negFundDiscrFinset N, (imagQuadThreeTorsionCard Δ : ℝ)) /
            (negFundDiscrCount N : ℝ) < 5 / 2 :=
        hDH.eventually (Iio_mem_nhds (by norm_num))
      have hF : Filter.Tendsto (fun N : ℕ ↦ (negFundDiscrCount N : ℝ) / (N : ℝ))
          Filter.atTop (nhds (3 / Real.pi ^ 2)) :=
        DavenportHeilbronn.tendsto_negFundDiscrCount_div
      have hev2 : ∀ᶠ N : ℕ in atTop,
          1 / Real.pi ^ 2 < (negFundDiscrCount N : ℝ) / (N : ℝ) :=
        hF.eventually (Ioi_mem_nhds
          (div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos Real.pi_pos)))
      obtain ⟨N₀, hN₀⟩ :=
        Filter.eventually_atTop.mp ((eventually_ge_atTop 4).and (hev1.and hev2))
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      refine ⟨Real.log 2 / (4 * Real.pi ^ 2), by positivity, max 4 N₀, le_trans (by omega)
        (le_max_left 4 N₀), fun N hN ↦ ?_⟩
      obtain ⟨hN4, havg_div, hcnt_div⟩ := hN₀ N ((le_max_right 4 N₀).trans hN)
      have h3low := three_indivisible_lower_bound_of_avg hN4 havg_div
      have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcnt_low : (1 / Real.pi ^ 2) * (N : ℝ) ≤ (negFundDiscrCount N : ℝ) :=
        ((lt_div_iff₀ hNR).mp hcnt_div).le
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have hlog_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) hN2
      have hlog_pos : (0 : ℝ) < Real.log (N : ℝ) := lt_of_lt_of_le hlog2 hlog_ge
      have hratio : Real.log 2 * (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) ≤ (N : ℝ) := by
        calc Real.log 2 * (Real.sqrt (N : ℝ) / Real.log (N : ℝ))
            ≤ Real.log (N : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := by
              refine mul_le_mul hlog_ge (div_le_div_of_nonneg_right hsqrt_le hlog_pos.le)
                (by positivity) hlog_pos.le
          _ = (N : ℝ) := mul_div_cancel₀ (N : ℝ) hlog_pos.ne'
      have hpi4 : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
      calc Real.log 2 / (4 * Real.pi ^ 2) * (Real.sqrt (N : ℝ) / Real.log (N : ℝ))
          = (1 / (4 * Real.pi ^ 2)) * (Real.log 2 * (Real.sqrt (N : ℝ) / Real.log (N : ℝ))) := by
            ring
        _ ≤ (1 / (4 * Real.pi ^ 2)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = (1 / 4 : ℝ) * ((1 / Real.pi ^ 2) * (N : ℝ)) := by ring
        _ ≤ (1 / 4 : ℝ) * (negFundDiscrCount N : ℝ) :=
            mul_le_mul_of_nonneg_left hcnt_low (by norm_num)
        _ ≤ (classNumberIndivisibleCount 3 N : ℝ) := by linarith
    · exact KohnenOnoIndivisibility.kohnenOno_indivisibility_ne_three hp hp3
  · intro g hg4 hge ε hε
    by_cases h4g : 4 ∣ g
    · rw [soundararajanExponent_of_four_dvd h4g]
      exact SoundararajanOrder.soundararajan_case_four_dvd hg4 h4g hε
    · obtain ⟨g₀, rfl⟩ := even_iff_two_dvd.mp hge
      have hg₀3 : 3 ≤ g₀ := by omega
      have hg₀_odd : Odd g₀ := by rw [Nat.odd_iff]; omega
      have hexp : soundararajanExponent (2 * g₀) = (1 : ℝ) / 2 + 3 / (2 * (g₀ : ℝ) + 2) := by
        rw [soundararajanExponent_of_not_four_dvd h4g]
        push_cast
        ring
      rw [hexp]
      exact SoundararajanOrder.soundararajan_case_twice_odd hg₀3 hg₀_odd hε

/-! ### Part 7: Corollaries (under standard Lean axioms) -/

private lemma classNumberIndivisibleCount_le_ncard {p N : ℕ}
    (hfin : {Δ : ℕ | Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧
      ¬ (p ∣ #(primitiveReducedForms Δ))}.Finite) :
    classNumberIndivisibleCount p N ≤
      {Δ : ℕ | Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧ ¬ (p ∣ #(primitiveReducedForms Δ))}.ncard := by
  rw [classNumberIndivisibleCount_def, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun _ hΔ ↦ by
    rw [Finset.mem_coe, Finset.mem_filter, mem_negFundDiscrFinset] at hΔ
    exact ⟨hΔ.1.2.2, hΔ.2⟩) hfin

/-- **Bundled corollaries of `imagQuad_classGroup_divisibility_statistics`**:
positive `3`-indivisible proportion, infinitude of `3`- and `p`-indivisible class numbers,
squarefree/discriminant order and divisibility lower bounds for even `g ≥ 4` and `g = 2`,
and infinitude of imaginary quadratic fields with exact even-order classes and even-divisible
class numbers. -/
theorem classGroupDivisibility_corollaries :
    (∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        ((1 : ℝ) / 2 - ε) * (negFundDiscrCount N : ℝ) ≤ (classNumberIndivisibleCount 3 N : ℝ)) ∧
    {Δ : ℕ | Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧ ¬ (3 ∣ #(primitiveReducedForms Δ))}.Infinite ∧
    (∀ {p : ℕ}, p.Prime →
      {Δ : ℕ | Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧ ¬ (p ∣ #(primitiveReducedForms Δ))}.Infinite) ∧
    (∀ {g : ℕ}, 4 ≤ g → Even g → ∀ {ε : ℝ}, 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
        c * x ^ (soundararajanExponent g - ε) ≤ (squarefreeOrderElementCount g x : ℝ)) ∧
    (∀ {g : ℕ}, 4 ≤ g → Even g → ∀ {ε : ℝ}, 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
        c * x ^ (soundararajanExponent g - ε) ≤ (classGroupDivisibleCount g x : ℝ)) ∧
    (∀ {g : ℕ}, 4 ≤ g → Even g → ∀ {ε : ℝ}, 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
        c * x ^ (soundararajanExponent g - ε) ≤ (squarefreeDivisibleCount g x : ℝ)) ∧
    (∀ {ε : ℝ}, 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
        c * x ^ (1 - ε) ≤ (classGroupDivisibleCount 2 x : ℝ)) ∧
    (∀ {ε : ℝ}, 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
        c * x ^ (1 - ε) ≤ (squarefreeDivisibleCount 2 x : ℝ)) ∧
    (∀ {g : ℕ}, 4 ≤ g → Even g →
      {Δ : ℕ | Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧ ∃ hΔ : Δ ≠ 0,
        let _ : NeZero Δ := ⟨hΔ⟩
        ∃ c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)), orderOf c = g}.Infinite) ∧
    (∀ {g : ℕ}, 2 ≤ g → Even g →
      {Δ : ℕ | Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧ g ∣ #(primitiveReducedForms Δ)}.Infinite) := by
  have h1 : ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        ((1 : ℝ) / 2 - ε) * (negFundDiscrCount N : ℝ) ≤ (classNumberIndivisibleCount 3 N : ℝ) := by
    intro ε hε
    have hev := imagQuad_classGroup_divisibility_statistics.1.eventually
      (Iio_mem_nhds (by linarith : (2 : ℝ) < 2 + 2 * ε))
    filter_upwards [eventually_ge_atTop 4, hev] with N hN4 havg_div
    have hlow := three_indivisible_lower_bound_of_avg hN4 havg_div
    linarith
  have h2 : {Δ : ℕ | Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧
      ¬ (3 ∣ #(primitiveReducedForms Δ))}.Infinite := by
    by_contra hfin; rw [Set.not_infinite] at hfin
    let M := {Δ : ℕ | Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧ ¬ (3 ∣ #(primitiveReducedForms Δ))}.ncard
    obtain ⟨N, hlow, hbig⟩ :=
      ((h1 (ε := 1 / 4) (by norm_num)).and
        (tendsto_negFundDiscrCount_atTop.eventually_ge_atTop (4 * M + 1))).exists
    have : (classNumberIndivisibleCount 3 N : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (classNumberIndivisibleCount_le_ncard hfin)
    have : (4 * (M : ℝ) + 1) ≤ (negFundDiscrCount N : ℝ) := by exact_mod_cast hbig
    linarith
  have h3 : ∀ {p : ℕ}, p.Prime → {Δ : ℕ | Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧
      ¬ (p ∣ #(primitiveReducedForms Δ))}.Infinite := by
    intro p hp
    obtain ⟨c, hc, N₀, hN₀, hbound⟩ := imagQuad_classGroup_divisibility_statistics.2.1 hp
    by_contra hfin; rw [Set.not_infinite] at hfin
    let M := {Δ : ℕ | Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧ ¬ (p ∣ #(primitiveReducedForms Δ))}.ncard
    let L : ℕ := 4 * (⌈((M : ℝ) + 1) / c⌉₊ + 2) + N₀
    have hL4_ge : N₀ ≤ L ^ 4 :=
      le_trans (by omega : N₀ ≤ L) (Nat.le_self_pow (Nat.succ_ne_zero 3) L)
    have hlow := hbound (L ^ 4) hL4_ge
    have hlogL4 : Real.log ((L ^ 4 : ℕ) : ℝ) < 4 * (L : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (L : ℝ))]
    have hlog_pos : 0 < Real.log ((L ^ 4 : ℕ) : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.mpr (by linarith [hN₀, hL4_ge]))
    have hsqrtL4 : Real.sqrt ((L ^ 4 : ℕ) : ℝ) = (L : ℝ) ^ 2 := by
      rw [Nat.cast_pow, show (L : ℝ) ^ 4 = ((L : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hquot : (L : ℝ) / 4 < Real.sqrt ((L ^ 4 : ℕ) : ℝ) / Real.log ((L ^ 4 : ℕ) : ℝ) := by
      rw [hsqrtL4, div_lt_div_iff₀ (by norm_num) hlog_pos]; nlinarith
    have h1' : (M : ℝ) + 1 < c * ((L : ℝ) / 4) := (div_lt_iff₀' hc).mp (by
      have := Nat.le_ceil (((M : ℝ) + 1) / c)
      have : (4 : ℝ) * ((⌈((M : ℝ) + 1) / c⌉₊ : ℝ) + 2) ≤ (L : ℝ) := by
        exact_mod_cast (by omega : 4 * (⌈((M : ℝ) + 1) / c⌉₊ + 2) ≤ L)
      linarith)
    have hle_M : (classNumberIndivisibleCount p (L ^ 4) : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (classNumberIndivisibleCount_le_ncard hfin)
    nlinarith
  have h4 : ∀ {g : ℕ}, 4 ≤ g → Even g → ∀ {ε : ℝ}, 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
        c * x ^ (soundararajanExponent g - ε) ≤ (squarefreeOrderElementCount g x : ℝ) :=
    fun {g} hg4 hge {ε} hε ↦
      let ⟨c, hc, B, hB, hb⟩ := imagQuad_classGroup_divisibility_statistics.2.2 hg4 hge hε
      ⟨c, hc, B, hB, fun x hx ↦ (hb x hx).trans
        (Nat.cast_le.mpr (classGroupOrderElementCount_le_squarefreeOrderElementCount g x))⟩
  have h5 : ∀ {g : ℕ}, 4 ≤ g → Even g → ∀ {ε : ℝ}, 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
        c * x ^ (soundararajanExponent g - ε) ≤ (classGroupDivisibleCount g x : ℝ) :=
    fun {g} hg4 hge {ε} hε ↦
      let ⟨c, hc, B, hB, hb⟩ := imagQuad_classGroup_divisibility_statistics.2.2 hg4 hge hε
      ⟨c, hc, B, hB, fun x hx ↦ (hb x hx).trans
        (Nat.cast_le.mpr (classGroupOrderElementCount_le_classGroupDivisibleCount g x))⟩
  have h6 : ∀ {g : ℕ}, 4 ≤ g → Even g → ∀ {ε : ℝ}, 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
        c * x ^ (soundararajanExponent g - ε) ≤ (squarefreeDivisibleCount g x : ℝ) :=
    fun {g} hg4 hge {ε} hε ↦
      let ⟨c, hc, B, hB, hb⟩ := h5 hg4 hge hε
      ⟨c, hc, B, hB, fun x hx ↦ (hb x hx).trans
        (Nat.cast_le.mpr (classGroupDivisibleCount_le_squarefreeDivisibleCount g x))⟩
  have h7 : ∀ {ε : ℝ}, 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
        c * x ^ (1 - ε) ≤ (classGroupDivisibleCount 2 x : ℝ) := by
    intro ε hε
    obtain ⟨c, hc, B, hB, hb⟩ := h5 (g := 4) le_rfl ⟨2, rfl⟩ hε
    rw [soundararajanExponent_four] at hb
    exact ⟨c, hc, B, hB, fun x hx ↦ (hb x hx).trans
      (Nat.cast_le.mpr (classGroupDivisibleCount_anti_dvd (⟨2, rfl⟩ : 2 ∣ 4) x))⟩
  have h8 : ∀ {ε : ℝ}, 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
        c * x ^ (1 - ε) ≤ (squarefreeDivisibleCount 2 x : ℝ) :=
    fun {ε} hε ↦
      let ⟨c, hc, B, hB, hb⟩ := h7 hε
      ⟨c, hc, B, hB, fun x hx ↦ (hb x hx).trans
        (Nat.cast_le.mpr (classGroupDivisibleCount_le_squarefreeDivisibleCount 2 x))⟩
  have h9 : ∀ {g : ℕ}, 4 ≤ g → Even g →
      {Δ : ℕ | Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧ ∃ hΔ : Δ ≠ 0,
        let _ : NeZero Δ := ⟨hΔ⟩
        ∃ c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)), orderOf c = g}.Infinite := by
    intro g hg4 hge
    obtain ⟨c, hc, B, hB, hb⟩ :=
      imagQuad_classGroup_divisibility_statistics.2.2 hg4 hge (ε := 1 / 4) (by norm_num)
    have hexp : (1 : ℝ) / 4 < soundararajanExponent g - 1 / 4 := by
      linarith [half_lt_soundararajanExponent (by omega : 1 ≤ g)]
    by_contra hfin; rw [Set.not_infinite] at hfin
    let M : ℕ := {Δ : ℕ | Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧ ∃ hΔ : Δ ≠ 0,
      let _ : NeZero Δ := ⟨hΔ⟩
      ∃ c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)), orderOf c = g}.ncard
    let x : ℝ := max B ((((M : ℝ) + 1) / c) ^ (4 : ℕ) + 1)
    have hlow : c * x ^ ((1 : ℝ) / 4) ≤ (classGroupOrderElementCount g x : ℝ) :=
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_trans hB (le_max_left _ _)) hexp.le) hc.le).trans
        (hb x (le_max_left _ _))
    have h4pow : ((((M : ℝ) + 1) / c) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = ((M : ℝ) + 1) / c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ((M : ℝ) + 1) / c)]
      norm_num
    have hgt_M : (M : ℝ) + 1 < c * x ^ ((1 : ℝ) / 4) := (div_lt_iff₀' hc).mp (h4pow ▸
      Real.rpow_lt_rpow (by positivity)
        (lt_of_lt_of_le (by linarith) (le_max_right B _)) (by norm_num))
    have hle_M : (classGroupOrderElementCount g x : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard (fun _ ⟨_, hrest⟩ ↦ hrest) hfin)
    linarith
  have h10 : ∀ {g : ℕ}, 2 ≤ g → Even g →
      {Δ : ℕ | Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧ g ∣ #(primitiveReducedForms Δ)}.Infinite := by
    intro g hg2 hge
    let g' : ℕ := if g = 2 then 4 else g
    have hg'4 : 4 ≤ g' := by rcases hge with ⟨k, rfl⟩; dsimp [g']; split_ifs <;> omega
    have hg'_even : Even g' := by dsimp [g']; split_ifs; exacts [⟨2, rfl⟩, hge]
    have hdvd : g ∣ g' := by dsimp [g']; split_ifs with h; exacts [h ▸ ⟨2, rfl⟩, dvd_rfl]
    refine (h9 hg'4 hg'_even).mono ?_
    rintro Δ ⟨hfund, hΔ, c, hc⟩; let _ : NeZero Δ := ⟨hΔ⟩
    exact ⟨hfund, hdvd.trans (by
      rw [← hc, ← natCard_classGroup_eq_card_primitiveReducedForms hfund]
      exact orderOf_dvd_natCard c)⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end TauCeti
