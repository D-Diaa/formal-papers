module

public import PaperLib.Geometry.CohnElkies.GolayUniqueness
public import PaperLib.Geometry.CohnElkies.NormEightFrame
public import PaperLib.Geometry.CohnElkies.PackingDensity
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.HalfLattice
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Binary.TypeII
import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Conway's Uniqueness Theorem for the Leech Lattice under Standard Lean Axioms

This module proves Conway's 1969 uniqueness theorem for rootless even unimodular lattices of rank
`24` under standard Lean axioms (`0` megatheorems): every even unimodular `ℤ`-lattice `L`
in a `24`-dimensional
real inner product space `E` whose nonzero vectors satisfy `4 ≤ ‖x‖ ^ 2` is isometric (`E ≃ₗᵢ[ℝ]
EuclideanSpace ℝ (Fin 24)`) to `EuclideanGeometry.leechEuclideanLattice`, and every positive
definite rootless even unimodular `TauCeti.IntegralLattice` of rank `24` is isometric to
`TauCeti.leechLattice`.

1. **Pullback to `Fin 24 → ℚ` via a Conway norm-`8` frame**:
   From `EuclideanGeometry.exists_isNormEightFrame_of_four_le_norm_sq`, a Conway norm-`8` frame
   `f : Fin 24 → L` identifies `(L, ⟪·, ·⟫)` with a self-dual, even, rootless `ℤ`-lattice
   `P ≤ (Fin 24 → ℚ)` under the halved dot product `(q ⬝ᵥ p) / 2` containing `4 e_i` and
   `2 e_i - 2 e_j`.
2. **Type II `[24, 12, 8]` code extraction and sign/permutation alignment**:
   Reducing the integral sublattice `P ∩ ℤ^24` modulo `2` yields a `[24, 12, 8]` Type II binary
   code `C_P`; extending the congruence functional `((∑ z_i) / 2 : ZMod 2)` over `ZMod 2` aligns
   all integral sums to `0 mod 4` by coordinate sign flips, and
   `TauCeti.BinaryGolay.isPermutationEquivalent_code_of_isTypeII` permutes `P ∩ ℤ^24` onto
   `TauCeti.BinaryGolay.constructionBLattice.carrier`.
3. **Leech glue-coset identification**:
   Inside `constructionBLattice.dualCarrier`
   (`TauCeti.BinaryGolay.mem_constructionBLattice_dualCarrier_iff`), rootlessness excludes the
   `2 e_0` coset (norm `2`) and evenness excludes `2 e_0 + leechShift` (norm `3`), forcing the
   unique odd coset to be `leechShift` and identifying `P` with `TauCeti.leechLattice.carrier`.

## Main declarations

* `EuclideanGeometry.exists_linearIsometryEquiv_map_eq_leechEuclideanLattice`.
* `EuclideanGeometry.exists_linearIsometryEquiv_leechEuclideanLattice`.
* `TauCeti.IntegralLattice.nonempty_isometry_leechLattice_of_four_le_norm`.
* `TauCeti.IntegralLattice.nonempty_isometry_leechLattice_of_vectorsOfNorm_two_eq_empty`.
-/

public section

open Function Matrix Module Submodule TauCeti
open scoped BigOperators RealInnerProductSpace

namespace EuclideanGeometry

section RationalCharacterization

private lemma zmod2_dichotomy : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

private instance fact_prime_two_leech : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma two_dvd_iff_zmod2_eq_zero (n : ℤ) : 2 ∣ n ↔ (n : ZMod 2) = 0 := by
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).symm

private lemma two_mul_cast_zmod2 (k : ℤ) : ((2 * k : ℤ) : ZMod 2) = 0 := by
  rw [Int.cast_mul]
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

private lemma hammingNorm_eq_sum_int {ι : Type*} [Fintype ι] (c : ι → ZMod 2) :
    (hammingNorm c : ℤ) = ∑ i : ι, if c i ≠ 0 then 1 else 0 := by
  simp [hammingNorm, Finset.card_filter]

private lemma hammingNorm_eq_sum_rat {ι : Type*} [Fintype ι] (c : ι → ZMod 2) :
    (hammingNorm c : ℚ) = ∑ i : ι, if c i ≠ 0 then 1 else 0 := by
  simp [hammingNorm, Finset.card_filter]

private abbrev singleQ (i : Fin 24) (r : ℚ) : Fin 24 → ℚ := Pi.single i r

private abbrev singleZ (i : Fin 24) (n : ℤ) : Fin 24 → ℤ := Pi.single i n

private lemma sum_singleZ (i : Fin 24) (n : ℤ) : ∑ k : Fin 24, singleZ i n k = n := by
  rw [Finset.sum_eq_single i]
  · simp [singleZ]
  · intro k _ hki; simp [singleZ, Pi.single_eq_of_ne hki]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Predicate for a `ℤ`-submodule `P ≤ (Fin 24 → ℚ)` arising as the rational half-coordinate model
of a rootless even unimodular `24`-dimensional lattice with a Conway norm-`8` frame. -/
private structure IsConwayRatModel (P : Submodule ℤ (Fin 24 → ℚ)) : Prop where
  selfDual : ∀ q : Fin 24 → ℚ, q ∈ P ↔ ∀ p ∈ P, ∃ m : ℤ, (q ⬝ᵥ p) / 2 = m
  evenNorm : ∀ q ∈ P, ∃ m : ℤ, (q ⬝ᵥ q) / 2 = 2 * m
  rootless : ∀ q ∈ P, q ≠ 0 → 4 ≤ (q ⬝ᵥ q) / 2
  fourSingle : ∀ i : Fin 24, singleQ i 4 ∈ P
  twoDiff : ∀ i j : Fin 24, singleQ i 2 - singleQ j 2 ∈ P

private lemma half_int_same_parity {P : Submodule ℤ (Fin 24 → ℚ)} (hP : IsConwayRatModel P)
    {q : Fin 24 → ℚ} (hq : q ∈ P) :
    ∃ b : Fin 24 → ℤ, (∀ i : Fin 24, q i = (b i : ℚ) / 2) ∧
      (∀ i : Fin 24, (b i : ZMod 2) = (b 0 : ZMod 2)) := by
  have hb_ex : ∀ i : Fin 24, ∃ bi : ℤ, q i = (bi : ℚ) / 2 := by
    intro i
    obtain ⟨m, hm⟩ := (hP.selfDual q).mp hq (singleQ i 4) (hP.fourSingle i)
    refine ⟨m, ?_⟩
    have hdot : (q ⬝ᵥ singleQ i 4) / 2 = 2 * q i := by
      rw [singleQ, dotProduct_single]; ring
    linarith
  choose b hb using hb_ex
  refine ⟨b, hb, fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hP.selfDual q).mp hq _ (hP.twoDiff i 0)
  have hdiff : (q ⬝ᵥ (singleQ i 2 - singleQ 0 2)) / 2 = ((b i : ℚ) - (b 0 : ℚ)) / 2 := by
    rw [dotProduct_sub, singleQ, singleQ, dotProduct_single, dotProduct_single, hb i, hb 0]
    ring
  have h2k : b i - b 0 = 2 * k := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linarith
  have hz : ((b i - b 0 : ℤ) : ZMod 2) = 0 := by
    rw [h2k]
    exact two_mul_cast_zmod2 k
  simpa [sub_eq_zero] using hz

private lemma two_mul_int_mem_of_even_sum {P : Submodule ℤ (Fin 24 → ℚ)} (hP : IsConwayRatModel P)
    (u : Fin 24 → ℤ) (hu : Even (∑ i : Fin 24, u i)) :
    (fun i ↦ (2 * u i : ℚ)) ∈ P := by
  obtain ⟨m, hm⟩ := hu
  have hmem : (∑ i : Fin 24, u i • (singleQ i 2 - singleQ 0 2)) + m • singleQ 0 4 ∈ P :=
    P.add_mem (sum_mem fun i _ ↦ P.smul_mem (u i) (hP.twoDiff i 0))
      (P.smul_mem m (hP.fourSingle 0))
  have heq : (∑ i : Fin 24, u i • (singleQ i 2 - singleQ 0 2)) + m • singleQ 0 4 =
      fun k ↦ (2 * u k : ℚ) := by
    ext k
    rw [Pi.add_apply, Finset.sum_apply]
    have hterm : ∀ i : Fin 24, (u i • (singleQ i 2 - singleQ 0 2)) k =
        (u i : ℚ) * singleQ i 2 k - (u i : ℚ) * singleQ 0 2 k := by
      intro i
      simp only [Pi.smul_apply, Pi.sub_apply, zsmul_eq_mul, mul_sub]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Pi.smul_apply, zsmul_eq_mul]
    have hm' : ∑ i : Fin 24, u i = 2 * m := by omega
    have hsum_cast : (∑ i : Fin 24, (u i : ℚ)) = 2 * (m : ℚ) := by exact_mod_cast hm'
    rw [hsum_cast]
    have hs : (∑ i : Fin 24, (u i : ℚ) * singleQ i 2 k) = 2 * (u k : ℚ) := by
      rw [Finset.sum_eq_single k]
      · simp [singleQ]; ring
      · intro i _ hik; simp [singleQ, Pi.single_eq_of_ne hik.symm]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    rw [hs]
    by_cases hk0 : k = 0
    · subst hk0; simp [singleQ]; ring
    · simp [singleQ, Pi.single_eq_of_ne hk0]
  exact heq ▸ hmem

private lemma single_two_notMem {P : Submodule ℤ (Fin 24 → ℚ)} (hP : IsConwayRatModel P)
    (i : Fin 24) : singleQ i 2 ∉ P := by
  intro hm
  have hne : singleQ i 2 ≠ 0 := fun h0 ↦ by
    have h2 := congrFun h0 i
    simp [singleQ] at h2
  have hge4 := hP.rootless _ hm hne
  have hnorm : (singleQ i 2 ⬝ᵥ singleQ i 2) / 2 = 2 := by
    simp [singleQ, dotProduct_single]
  linarith

private lemma two_mul_int_mem_iff_even_sum {P : Submodule ℤ (Fin 24 → ℚ)} (hP : IsConwayRatModel P)
    (u : Fin 24 → ℤ) :
    (fun i ↦ (2 * u i : ℚ)) ∈ P ↔ Even (∑ i : Fin 24, u i) := by
  refine ⟨fun hmem ↦ ?_, two_mul_int_mem_of_even_sum hP u⟩
  by_contra hnot
  have hmod1 : (∑ i : Fin 24, u i) % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (∑ i : Fin 24, u i) with h0 | h1
    · exfalso
      exact hnot ⟨(∑ i : Fin 24, u i) / 2, by omega⟩
    · exact h1
  let u₀ : Fin 24 → ℤ := u - singleZ 0 1
  have hu₀_even : Even (∑ i : Fin 24, u₀ i) := by
    have hsum : ∑ i : Fin 24, u₀ i = (∑ i : Fin 24, u i) - 1 := by
      simp only [u₀, Pi.sub_apply, Finset.sum_sub_distrib, sum_singleZ]
    exact ⟨((∑ i : Fin 24, u i) - 1) / 2, by omega⟩
  have hmem₀ := two_mul_int_mem_of_even_sum hP u₀ hu₀_even
  have hdiff : (fun i ↦ (2 * u i : ℚ)) - (fun i ↦ (2 * u₀ i : ℚ)) = singleQ 0 2 := by
    ext i
    by_cases hi0 : i = 0
    · subst hi0; simp [u₀, singleZ, singleQ]; ring
    · simp [u₀, singleZ, singleQ, Pi.single_eq_of_ne hi0]
  exact single_two_notMem hP 0 (hdiff ▸ P.sub_mem hmem hmem₀)

private lemma exists_odd_half_vec {P : Submodule ℤ (Fin 24 → ℚ)} (hP : IsConwayRatModel P) :
    ∃ (s₀ : Fin 24 → ℚ) (a₀ : Fin 24 → ℤ),
      s₀ ∈ P ∧ ∀ i : Fin 24, s₀ i = (2 * a₀ i + 1 : ℚ) / 2 := by
  have hnot := single_two_notMem hP 0
  rw [hP.selfDual] at hnot
  push Not at hnot
  obtain ⟨s₀, hs₀P, hnot_int⟩ := hnot
  obtain ⟨b, hb, hpar⟩ := half_int_same_parity hP hs₀P
  have hb0_odd : (b 0 : ZMod 2) = 1 := by
    rcases zmod2_dichotomy (b 0) with h0 | h1
    · exfalso
      obtain ⟨k, hk⟩ : 2 ∣ b 0 := (two_dvd_iff_zmod2_eq_zero (b 0)).mpr h0
      refine hnot_int k ?_
      rw [singleQ, single_dotProduct, hb 0, hk]
      push_cast; ring
    · exact h1
  have hall_odd : ∀ i : Fin 24, ∃ a : ℤ, b i = 2 * a + 1 := by
    intro i
    have hi : (b i : ZMod 2) = 1 := (hpar i).trans hb0_odd
    have hdvd : 2 ∣ (b i - 1) := by
      rw [two_dvd_iff_zmod2_eq_zero]
      push_cast
      rw [hi, sub_self]
    obtain ⟨a, ha⟩ := hdvd
    exact ⟨a, by omega⟩
  choose a₀ ha₀ using hall_odd
  refine ⟨s₀, a₀, hs₀P, fun i ↦ ?_⟩
  rw [hb i, ha₀ i]; push_cast; ring

private def intCastLinearMap : (Fin 24 → ℤ) →ₗ[ℤ] (Fin 24 → ℚ) where
  toFun z i := z i
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

private def intSublattice (P : Submodule ℤ (Fin 24 → ℚ)) : Submodule ℤ (Fin 24 → ℤ) :=
  P.comap intCastLinearMap

private def mod2Code (P : Submodule ℤ (Fin 24 → ℚ)) : LinearCode (ZMod 2) (Fin 24) where
  carrier := {c | ∃ z ∈ intSublattice P, ∀ i : Fin 24, (z i : ZMod 2) = c i}
  zero_mem' := ⟨0, (intSublattice P).zero_mem, fun _ ↦ by simp⟩
  add_mem' := by
    rintro c₁ c₂ ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩
    refine ⟨z₁ + z₂, (intSublattice P).add_mem hz₁ hz₂, fun i ↦ ?_⟩
    simp [← h₁ i, ← h₂ i]
  smul_mem' := by
    rintro r c ⟨z, hz, h⟩
    rcases zmod2_dichotomy r with rfl | rfl
    · exact ⟨0, (intSublattice P).zero_mem, fun _ ↦ by simp⟩
    · exact ⟨z, hz, fun i ↦ by simp [h i]⟩

private lemma sq_mod_four_eq_zmod2 (n : ℤ) :
    n ^ 2 % 4 = if (n : ZMod 2) ≠ 0 then 1 else 0 := by
  rcases Int.emod_two_eq_zero_or_one n with h0 | h1
  · have hdvd : 2 ∣ n := ⟨n / 2, by omega⟩
    have hz : (n : ZMod 2) = 0 := (two_dvd_iff_zmod2_eq_zero n).mp hdvd
    rw [ite_eq_right (not_not.mpr hz)]
    obtain ⟨k, rfl⟩ := hdvd
    have hsq : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · have hndvd : ¬ (2 ∣ n) := by rintro ⟨k, hk⟩; omega
    have hz : (n : ZMod 2) ≠ 0 := fun h ↦ hndvd ((two_dvd_iff_zmod2_eq_zero n).mpr h)
    rw [ite_eq_left hz]
    have hn : n = 2 * (n / 2) + 1 := by omega
    have hsq : n ^ 2 = 4 * ((n / 2) ^ 2 + n / 2) + 1 := by
      conv_lhs => rw [hn]
      ring
    omega

private lemma isDoublyEven_mod2Code {P : Submodule ℤ (Fin 24 → ℚ)} (hP : IsConwayRatModel P) :
    BinaryCode.IsDoublyEven (mod2Code P) := by
  rw [BinaryCode.isDoublyEven_iff]
  rintro c ⟨z, hz, hzc⟩
  obtain ⟨m, hm⟩ := hP.evenNorm _ hz
  have hsum_sq : ∑ i : Fin 24, z i ^ 2 = 4 * m := by
    apply Int.cast_injective (α := ℚ)
    have hdot : (intCastLinearMap z ⬝ᵥ intCastLinearMap z) =
        ∑ i : Fin 24, (z i : ℚ) ^ 2 := by
      simp [intCastLinearMap, dotProduct, sq]
    push_cast; linarith
  have hwt : (hammingNorm c : ℤ) = ∑ i : Fin 24, (z i ^ 2 % 4) := by
    rw [hammingNorm_eq_sum_int c]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq_mod_four_eq_zmod2, hzc i]
  have hdvd4 : (4 : ℤ) ∣ ∑ i : Fin 24, (z i ^ 2 % 4) := by
    have hdiff : ∑ i : Fin 24, (z i ^ 2 - z i ^ 2 % 4) =
        4 * ∑ i : Fin 24, (z i ^ 2 / 4) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by omega
    rw [Finset.sum_sub_distrib, hsum_sq] at hdiff
    exact ⟨m - ∑ i : Fin 24, (z i ^ 2 / 4), by omega⟩
  exact Int.natCast_dvd_natCast.mp (hwt ▸ hdvd4)

private lemma isSelfDual_mod2Code {P : Submodule ℤ (Fin 24 → ℚ)} (hP : IsConwayRatModel P) :
    (mod2Code P).IsSelfDual := by
  have hSO : (mod2Code P).IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff]
    rintro c₁ ⟨z₁, hz₁, h₁⟩ c₂ ⟨z₂, hz₂, h₂⟩
    obtain ⟨m, hm⟩ := (hP.selfDual _).mp hz₁ _ hz₂
    have hdot : ∑ i : Fin 24, z₁ i * z₂ i = 2 * m := by
      apply Int.cast_injective (α := ℚ)
      have hq : (intCastLinearMap z₁ ⬝ᵥ intCastLinearMap z₂) =
          ∑ i : Fin 24, (z₁ i : ℚ) * (z₂ i : ℚ) := rfl
      push_cast; linarith
    have hzmod : ((∑ i : Fin 24, z₁ i * z₂ i : ℤ) : ZMod 2) = 0 := by
      rw [hdot]; exact two_mul_cast_zmod2 m
    rw [dotProduct]
    have hsum : (∑ i : Fin 24, c₁ i * c₂ i) = ((∑ i : Fin 24, z₁ i * z₂ i : ℤ) : ZMod 2) := by
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by rw [h₁ i, h₂ i]
    rw [hsum, hzmod]
  refine Submodule.isSelfDual_iff.mpr (le_antisymm hSO.le_euclideanDual ?_)
  intro d hd
  rw [Submodule.mem_euclideanDual] at hd
  obtain ⟨s₀, a₀, hs₀P, hs₀_eq⟩ := exists_odd_half_vec hP
  let u : Fin 24 → ℤ := fun i ↦ (d i).val
  have hu_mod : ∀ i : Fin 24, (u i : ZMod 2) = d i := fun i ↦ ZMod.natCast_zmod_val (d i)
  have h2s₀_int : (fun i ↦ 2 * a₀ i + 1) ∈ intSublattice P := by
    change (fun i ↦ ((2 * a₀ i + 1 : ℤ) : ℚ)) ∈ P
    have heq : (fun i ↦ ((2 * a₀ i + 1 : ℤ) : ℚ)) = (2 : ℤ) • s₀ := by
      ext i; simp only [Pi.smul_apply, hs₀_eq i, zsmul_eq_mul]; push_cast; ring
    exact heq ▸ P.smul_mem 2 hs₀P
  have hd_2s₀ : (fun i ↦ ((2 * a₀ i + 1 : ℤ) : ZMod 2)) ⬝ᵥ d = 0 :=
    hd _ ⟨_, h2s₀_int, fun _ ↦ rfl⟩
  let N : ℤ := ∑ i : Fin 24, u i * (2 * a₀ i + 1)
  obtain ⟨k, hk⟩ : 2 ∣ N := by
    rw [two_dvd_iff_zmod2_eq_zero]
    have hN_cast : (N : ZMod 2) = (fun i ↦ ((2 * a₀ i + 1 : ℤ) : ZMod 2)) ⬝ᵥ d := by
      dsimp only [N, dotProduct]
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hu_mod i, mul_comm]
    rw [hN_cast, hd_2s₀]
  let u' : Fin 24 → ℤ := if k % 2 = 0 then u else u + singleZ 0 2
  have hu'_mod : ∀ i : Fin 24, (u' i : ZMod 2) = d i := by
    intro i; dsimp only [u']; split_ifs
    · exact hu_mod i
    · by_cases hi0 : i = 0
      · subst hi0
        rw [Pi.add_apply, singleZ, Pi.single_eq_same, Int.cast_add, hu_mod 0]
        have h20 : ((2 : ℤ) : ZMod 2) = 0 := by decide
        rw [h20, add_zero]
      · simp [singleZ, Pi.single_eq_of_ne hi0, hu_mod i]
  refine ⟨u', ?_, hu'_mod⟩
  change (fun i ↦ (u' i : ℚ)) ∈ P
  rw [hP.selfDual]
  intro p hp
  obtain ⟨bp, hbp, hpar⟩ := half_int_same_parity hP hp
  rcases zmod2_dichotomy (bp 0) with hbp0 | hbp1
  · have hbp_even : ∀ i : Fin 24, ∃ zp : ℤ, bp i = 2 * zp := fun i ↦
      (two_dvd_iff_zmod2_eq_zero (bp i)).mpr ((hpar i).trans hbp0)
    choose zp hzp using hbp_even
    have hp_eq : p = intCastLinearMap zp := by
      ext i; simp only [intCastLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hbp i, hzp i]; push_cast; ring
    have hzp_mem : zp ∈ intSublattice P := Submodule.mem_comap.mpr (hp_eq ▸ hp)
    have hd_zp : (fun i ↦ (zp i : ZMod 2)) ⬝ᵥ d = 0 := hd _ ⟨zp, hzp_mem, fun _ ↦ rfl⟩
    obtain ⟨m, hm⟩ : 2 ∣ ∑ i : Fin 24, u' i * zp i := by
      rw [two_dvd_iff_zmod2_eq_zero]
      have hcast : ((∑ i : Fin 24, u' i * zp i : ℤ) : ZMod 2) =
          (fun i ↦ (zp i : ZMod 2)) ⬝ᵥ d := by
        rw [dotProduct]; push_cast
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hu'_mod i, mul_comm]
      rw [hcast, hd_zp]
    refine ⟨m, ?_⟩
    have hdot : ((fun i ↦ (u' i : ℚ)) ⬝ᵥ p) = (2 * m : ℤ) := by
      rw [hp_eq, dotProduct]
      have hm_q : ∑ i : Fin 24, (u' i : ℚ) * (zp i : ℚ) = (2 * m : ℤ) := by exact_mod_cast hm
      exact hm_q
    rw [hdot]; push_cast; ring
  · have hall : ∀ i : Fin 24, ∃ d_i : ℤ, bp i - (2 * a₀ i + 1) = 2 * d_i := by
      intro i
      apply (two_dvd_iff_zmod2_eq_zero (bp i - (2 * a₀ i + 1))).mpr
      have hbi : (bp i : ZMod 2) = 1 := (hpar i).trans hbp1
      rw [Int.cast_sub, Int.cast_add, two_mul_cast_zmod2, zero_add, Int.cast_one, hbi, sub_self]
    choose zd hzd using hall
    have hzd_eq : p - s₀ = intCastLinearMap zd := by
      ext i
      simp only [intCastLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
      rw [hbp i, hs₀_eq i]
      have hi : (bp i : ℚ) - (2 * a₀ i + 1) = 2 * zd i := by exact_mod_cast hzd i
      linarith
    have hzd_mem : zd ∈ intSublattice P :=
      Submodule.mem_comap.mpr (hzd_eq ▸ P.sub_mem hp hs₀P)
    have hd_zd : (fun i ↦ (zd i : ZMod 2)) ⬝ᵥ d = 0 :=
      hd _ ⟨zd, hzd_mem, fun _ ↦ rfl⟩
    obtain ⟨m₁, hm₁⟩ : 2 ∣ ∑ i : Fin 24, u' i * zd i := by
      rw [two_dvd_iff_zmod2_eq_zero]
      have hcast : ((∑ i : Fin 24, u' i * zd i : ℤ) : ZMod 2) =
          (fun i ↦ (zd i : ZMod 2)) ⬝ᵥ d := by
        rw [dotProduct]; push_cast
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hu'_mod i, mul_comm]
      rw [hcast, hd_zd]
    obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℤ, ∑ i : Fin 24, u' i * (2 * a₀ i + 1) = 4 * m₂ := by
      dsimp only [u']; split_ifs with hk0
      · exact ⟨k / 2, by omega⟩
      · have h1 : k % 2 = 1 := (Int.emod_two_eq_zero_or_one k).resolve_left hk0
        have hsum_add : ∑ i : Fin 24, (u + singleZ 0 2) i * (2 * a₀ i + 1) =
            N + 2 * (2 * a₀ 0 + 1) := by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, N]
          congr 1
          rw [Finset.sum_eq_single 0]
          · simp [singleZ]
          · intro i _ hi0; simp [singleZ, Pi.single_eq_of_ne hi0]
          · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
        exact ⟨(k + 1) / 2 + a₀ 0, by rw [hsum_add]; omega⟩
    refine ⟨m₁ + m₂, ?_⟩
    rw [eq_add_of_sub_eq hzd_eq, dotProduct_add]
    have hd1 : ((fun i ↦ (u' i : ℚ)) ⬝ᵥ intCastLinearMap zd) = 2 * (m₁ : ℚ) := by
      rw [dotProduct]
      simp only [intCastLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      exact_mod_cast hm₁
    have hd2 : ((fun i ↦ (u' i : ℚ)) ⬝ᵥ s₀) = 2 * (m₂ : ℚ) := by
      have hs : ((fun i ↦ (u' i : ℚ)) ⬝ᵥ s₀) =
          (∑ i : Fin 24, (u' i : ℚ) * (2 * a₀ i + 1)) / 2 := by
        rw [dotProduct, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hs₀_eq i, mul_div_assoc]
      have hm₂_q : ∑ i : Fin 24, (u' i : ℚ) * (2 * a₀ i + 1) = 4 * (m₂ : ℚ) := by
        exact_mod_cast hm₂
      linarith
    push_cast
    linarith

private lemma eight_le_hammingNorm_mod2Code {P : Submodule ℤ (Fin 24 → ℚ)}
    (hP : IsConwayRatModel P) {c : Fin 24 → ZMod 2} (hc : c ∈ mod2Code P) (hc0 : c ≠ 0) :
    8 ≤ hammingNorm c := by
  obtain ⟨z, hz, hzc⟩ := hc
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 24, c i₀ ≠ 0 := by
    by_contra! hall; exact hc0 (funext hall)
  let z₁ : Fin 24 → ℤ := fun i ↦ if c i ≠ 0 then 1 else 0
  have hz_diff_even : ∀ i : Fin 24, ∃ ui : ℤ, z i - z₁ i = 2 * ui := by
    intro i
    apply (two_dvd_iff_zmod2_eq_zero (z i - z₁ i)).mpr
    push_cast
    rw [hzc i]
    dsimp only [z₁]
    rcases zmod2_dichotomy (c i) with h | h <;> simp [h]
  choose u hu using hz_diff_even
  let z₂ : Fin 24 → ℤ :=
    if (∑ i : Fin 24, u i) % 2 = 0 then z₁ else Function.update z₁ i₀ (-1)
  let u' : Fin 24 → ℤ :=
    if (∑ i : Fin 24, u i) % 2 = 0 then u else u + singleZ i₀ 1
  have hu'_even : Even (∑ i : Fin 24, u' i) := by
    dsimp only [u']; split_ifs with hmod
    · exact ⟨(∑ i : Fin 24, u i) / 2, by omega⟩
    · have h1 : (∑ i : Fin 24, u i) % 2 = 1 :=
        (Int.emod_two_eq_zero_or_one _).resolve_left hmod
      have hsum : ∑ i : Fin 24, (u + singleZ i₀ 1) i = (∑ i : Fin 24, u i) + 1 := by
        simp only [Pi.add_apply, Finset.sum_add_distrib, sum_singleZ]
      exact ⟨((∑ i : Fin 24, u i) + 1) / 2, by omega⟩
  have hz_decomp : ∀ i : Fin 24, z i = z₂ i + 2 * u' i := by
    intro i
    have hui := hu i
    dsimp only [z₂, u']
    split_ifs
    · omega
    · by_cases hi : i = i₀
      · subst hi
        have hz1 : z₁ i = 1 := ite_eq_left hi₀
        rw [Function.update_self, Pi.add_apply, singleZ, Pi.single_eq_same]
        omega
      · rw [Function.update_of_ne hi, Pi.add_apply, singleZ, Pi.single_eq_of_ne hi]
        omega
  have hq₂_mem : (fun i ↦ (z₂ i : ℚ)) ∈ P := by
    have h2u' := two_mul_int_mem_of_even_sum hP u' hu'_even
    have heq : (fun i ↦ (z₂ i : ℚ)) = intCastLinearMap z - fun i ↦ (2 * u' i : ℚ) := by
      ext i; simp [intCastLinearMap, hz_decomp i]
    exact heq ▸ P.sub_mem hz h2u'
  have hq₂_ne : (fun i ↦ (z₂ i : ℚ)) ≠ 0 := by
    intro h0
    have hi := congrFun h0 i₀
    dsimp only [Pi.zero_apply, z₂] at hi
    split_ifs at hi
    · simp [z₁, hi₀] at hi
    · simp [Function.update_self] at hi
  have hge4 := hP.rootless _ hq₂_mem hq₂_ne
  have hsq_eq : ∀ i : Fin 24, (z₂ i : ℚ) ^ 2 = if c i ≠ 0 then 1 else 0 := by
    intro i
    dsimp only [z₂]
    by_cases hmod : (∑ j : Fin 24, u j) % 2 = 0
    · rw [ite_eq_left hmod]
      dsimp only [z₁]
      by_cases hci : c i ≠ 0 <;> simp [hci]
    · rw [ite_eq_right hmod]
      by_cases hi : i = i₀
      · subst hi
        rw [Function.update_self, ite_eq_left hi₀]
        norm_num
      · rw [Function.update_of_ne hi]
        dsimp only [z₁]
        by_cases hci : c i ≠ 0 <;> simp [hci]
  have hdot_wt : ((fun i ↦ (z₂ i : ℚ)) ⬝ᵥ fun i ↦ (z₂ i : ℚ)) = (hammingNorm c : ℚ) := by
    calc ((fun i ↦ (z₂ i : ℚ)) ⬝ᵥ fun i ↦ (z₂ i : ℚ))
        = ∑ i : Fin 24, (z₂ i : ℚ) ^ 2 := by rw [dotProduct]; simp only [sq]
      _ = ∑ i : Fin 24, (if c i ≠ 0 then (1 : ℚ) else 0) := by simp_rw [hsq_eq]
      _ = (hammingNorm c : ℚ) := (hammingNorm_eq_sum_rat c).symm
  have h8q : (8 : ℚ) ≤ (hammingNorm c : ℚ) := by linarith
  exact_mod_cast h8q

/-! ### Coordinate sign and permutation transformations on `Fin 24 → ℚ` -/

private def signPermEquiv (ε : Fin 24 → ℤ) (hε : ∀ i : Fin 24, ε i = 1 ∨ ε i = -1)
    (e : Equiv.Perm (Fin 24)) : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ) where
  toFun q i := (ε (e.symm i) : ℚ) * q (e.symm i)
  map_add' p q := by ext i; simp [mul_add]
  map_smul' r q := by ext i; simp [mul_left_comm]
  invFun q i := (ε i : ℚ) * q (e i)
  left_inv q := by
    ext i
    have hsq : (ε i : ℚ) * (ε i : ℚ) = 1 := by
      rcases hε i with h | h <;> simp [h]
    simp [← mul_assoc, hsq]
  right_inv q := by
    ext i
    have hsq : (ε (e.symm i) : ℚ) * (ε (e.symm i) : ℚ) = 1 := by
      rcases hε (e.symm i) with h | h <;> simp [h]
    simp [← mul_assoc, hsq]

private lemma dotProduct_signPermEquiv (ε : Fin 24 → ℤ) (hε : ∀ i : Fin 24, ε i = 1 ∨ ε i = -1)
    (e : Equiv.Perm (Fin 24)) (p q : Fin 24 → ℚ) :
    signPermEquiv ε hε e p ⬝ᵥ signPermEquiv ε hε e q = p ⬝ᵥ q := by
  simp only [dotProduct, signPermEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
  have hsq : (ε (e.symm i) : ℚ) * (ε (e.symm i) : ℚ) = 1 := by
    rcases hε (e.symm i) with h | h <;> simp [h]
  calc (ε (e.symm i) : ℚ) * p (e.symm i) * ((ε (e.symm i) : ℚ) * q (e.symm i))
      = ((ε (e.symm i) : ℚ) * (ε (e.symm i) : ℚ)) * (p (e.symm i) * q (e.symm i)) := by ring
    _ = p (e.symm i) * q (e.symm i) := by rw [hsq, one_mul]

private lemma dotProduct_signPermEquiv_symm (ε : Fin 24 → ℤ)
    (hε : ∀ i : Fin 24, ε i = 1 ∨ ε i = -1) (e : Equiv.Perm (Fin 24)) (p q : Fin 24 → ℚ) :
    (signPermEquiv ε hε e).symm p ⬝ᵥ (signPermEquiv ε hε e).symm q = p ⬝ᵥ q := by
  have h := dotProduct_signPermEquiv ε hε e ((signPermEquiv ε hε e).symm p)
    ((signPermEquiv ε hε e).symm q)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
  exact h.symm

private def mapSignPerm (ε : Fin 24 → ℤ) (hε : ∀ i : Fin 24, ε i = 1 ∨ ε i = -1)
    (e : Equiv.Perm (Fin 24)) (P : Submodule ℤ (Fin 24 → ℚ)) : Submodule ℤ (Fin 24 → ℚ) :=
  P.map ((signPermEquiv ε hε e).restrictScalars ℤ).toLinearMap

private lemma mem_mapSignPerm_iff (ε : Fin 24 → ℤ) (hε : ∀ i : Fin 24, ε i = 1 ∨ ε i = -1)
    (e : Equiv.Perm (Fin 24)) (P : Submodule ℤ (Fin 24 → ℚ)) (q : Fin 24 → ℚ) :
    q ∈ mapSignPerm ε hε e P ↔ (signPermEquiv ε hε e).symm q ∈ P := by
  rw [mapSignPerm, Submodule.mem_map_equiv]
  rfl

private lemma isConwayRatModel_mapSignPerm {P : Submodule ℤ (Fin 24 → ℚ)} (hP : IsConwayRatModel P)
    (ε : Fin 24 → ℤ) (hε : ∀ i : Fin 24, ε i = 1 ∨ ε i = -1) (e : Equiv.Perm (Fin 24)) :
    IsConwayRatModel (mapSignPerm ε hε e P) where
  selfDual q := by
    rw [mem_mapSignPerm_iff, hP.selfDual]
    constructor
    · intro h p hp
      rw [mem_mapSignPerm_iff] at hp
      obtain ⟨m, hm⟩ := h _ hp
      exact ⟨m, by rw [← dotProduct_signPermEquiv_symm ε hε e q p]; exact hm⟩
    · intro h p hp
      obtain ⟨m, hm⟩ := h (signPermEquiv ε hε e p) (by rw [mem_mapSignPerm_iff]; simpa using hp)
      refine ⟨m, ?_⟩
      have hd := dotProduct_signPermEquiv_symm ε hε e q (signPermEquiv ε hε e p)
      rw [LinearEquiv.symm_apply_apply] at hd
      rw [hd]; exact hm
  evenNorm q hq := by
    rw [mem_mapSignPerm_iff] at hq
    obtain ⟨m, hm⟩ := hP.evenNorm _ hq
    exact ⟨m, by rw [← dotProduct_signPermEquiv_symm ε hε e q q]; exact hm⟩
  rootless q hq hne := by
    rw [mem_mapSignPerm_iff] at hq
    have hne' : (signPermEquiv ε hε e).symm q ≠ 0 := by simpa using hne
    have h4 := hP.rootless _ hq hne'
    rw [← dotProduct_signPermEquiv_symm ε hε e q q]
    exact h4
  fourSingle i := by
    rw [mem_mapSignPerm_iff]
    have heq : (signPermEquiv ε hε e).symm (singleQ i 4) =
        ε (e.symm i) • singleQ (e.symm i) 4 := by
      ext k
      simp only [signPermEquiv, LinearEquiv.coe_symm_mk, Pi.smul_apply, zsmul_eq_mul, singleQ]
      by_cases hk : k = e.symm i
      · subst hk; simp
      · have hke : e k ≠ i := fun h ↦ hk (by rw [← h, Equiv.symm_apply_apply])
        simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hke]
    rw [heq]
    exact P.smul_mem _ (hP.fourSingle _)
  twoDiff i j := by
    rw [mem_mapSignPerm_iff]
    by_cases hij : i = j
    · subst hij; simp [P.zero_mem]
    · have hij' : e.symm i ≠ e.symm j := fun h ↦ hij (by simpa using congrArg e h)
      let u : Fin 24 → ℤ := singleZ (e.symm i) (ε (e.symm i)) -
        singleZ (e.symm j) (ε (e.symm j))
      have hu_even : Even (∑ k : Fin 24, u k) := by
        have hsum : ∑ k : Fin 24, u k = ε (e.symm i) - ε (e.symm j) := by
          simp only [u, Pi.sub_apply, Finset.sum_sub_distrib, sum_singleZ]
        rw [hsum]
        rcases hε (e.symm i) with hi | hi <;> rcases hε (e.symm j) with hj | hj <;>
          simp only [hi, hj]
        · exact ⟨0, by norm_num⟩
        · exact ⟨1, by norm_num⟩
        · exact ⟨-1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
      have hmem := two_mul_int_mem_of_even_sum hP u hu_even
      have heq : (signPermEquiv ε hε e).symm (singleQ i 2 - singleQ j 2) =
          fun k ↦ (2 * u k : ℚ) := by
        ext k
        simp only [signPermEquiv, LinearEquiv.coe_symm_mk, Pi.sub_apply, u, singleQ, singleZ]
        by_cases hki : k = e.symm i
        · subst hki
          rw [Equiv.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
            Pi.single_eq_same, Pi.single_eq_of_ne hij']
          push_cast; ring
        · have hkei : e k ≠ i := fun h ↦ hki (by rw [← h, Equiv.symm_apply_apply])
          by_cases hkj : k = e.symm j
          · subst hkj
            rw [Equiv.apply_symm_apply, Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_same,
              Pi.single_eq_of_ne hki, Pi.single_eq_same]
            push_cast; ring
          · have hkej : e k ≠ j := fun h ↦ hkj (by rw [← h, Equiv.symm_apply_apply])
            rw [Pi.single_eq_of_ne hkei, Pi.single_eq_of_ne hkej,
              Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
            norm_num
      exact heq.symm ▸ hmem

private lemma even_sum_of_mem_intSublattice {P : Submodule ℤ (Fin 24 → ℚ)}
    (hP : IsConwayRatModel P) {z : Fin 24 → ℤ} (hz : z ∈ intSublattice P) :
    2 ∣ ∑ i : Fin 24, z i := by
  have hc_mem : (fun i ↦ (z i : ZMod 2)) ∈ mod2Code P := ⟨z, hz, fun _ ↦ rfl⟩
  have h4 := BinaryCode.isDoublyEven_iff.mp (isDoublyEven_mod2Code hP) _ hc_mem
  rw [two_dvd_iff_zmod2_eq_zero]
  have hsum_zmod : ((∑ i : Fin 24, z i : ℤ) : ZMod 2) =
      (hammingNorm (fun i ↦ (z i : ZMod 2)) : ZMod 2) := by
    have h1 := hammingNorm_eq_sum_int (fun i ↦ (z i : ZMod 2))
    rw [← Int.cast_natCast (hammingNorm _), h1]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases zmod2_dichotomy (z i : ZMod 2) with h | h <;> simp [h]
  obtain ⟨k, hk⟩ := h4
  rw [hsum_zmod, hk]
  push_cast
  simp [show (4 : ZMod 2) = 0 from rfl]

private lemma four_dvd_sum_sub_of_mod2_eq {P : Submodule ℤ (Fin 24 → ℚ)}
    (hP : IsConwayRatModel P) {z₁ z₂ : Fin 24 → ℤ}
    (hz₁ : z₁ ∈ intSublattice P) (hz₂ : z₂ ∈ intSublattice P)
    (heq : ∀ i : Fin 24, (z₁ i : ZMod 2) = (z₂ i : ZMod 2)) :
    4 ∣ (∑ i : Fin 24, z₁ i - ∑ i : Fin 24, z₂ i) := by
  have hdiff : ∀ i : Fin 24, ∃ wi : ℤ, z₁ i - z₂ i = 2 * wi := by
    intro i
    apply (two_dvd_iff_zmod2_eq_zero (z₁ i - z₂ i)).mpr
    push_cast
    rw [heq i, sub_self]
  choose w hw using hdiff
  have hw_mem : (fun i ↦ (2 * w i : ℚ)) ∈ P := by
    have hq : (fun i ↦ (2 * w i : ℚ)) = intCastLinearMap z₁ - intCastLinearMap z₂ := by
      ext i
      simp only [intCastLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
      have hwi := hw i
      exact_mod_cast hwi.symm
    exact hq ▸ P.sub_mem hz₁ hz₂
  obtain ⟨m, hm⟩ := (two_mul_int_mem_iff_even_sum hP w).mp hw_mem
  refine ⟨m, ?_⟩
  have hsum : ∑ i : Fin 24, z₁ i - ∑ i : Fin 24, z₂ i = 2 * ∑ i : Fin 24, w i := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hw i
  omega

private noncomputable def chooseLift {P : Submodule ℤ (Fin 24 → ℚ)} (c : mod2Code P) :
    Fin 24 → ℤ :=
  Classical.choose c.2

private lemma chooseLift_mem {P : Submodule ℤ (Fin 24 → ℚ)} (c : mod2Code P) :
    chooseLift c ∈ intSublattice P :=
  (Classical.choose_spec c.2).1

private lemma chooseLift_mod2 {P : Submodule ℤ (Fin 24 → ℚ)} (c : mod2Code P) (i : Fin 24) :
    (chooseLift c i : ZMod 2) = c.1 i :=
  (Classical.choose_spec c.2).2 i

private noncomputable def sumHalfFunctional {P : Submodule ℤ (Fin 24 → ℚ)}
    (hP : IsConwayRatModel P) : mod2Code P →ₗ[ZMod 2] ZMod 2 where
  toFun c := (((∑ i : Fin 24, chooseLift c i) / 2 : ℤ) : ZMod 2)
  map_add' c₁ c₂ := by
    have hmod_eq : ∀ i : Fin 24,
        (chooseLift (c₁ + c₂) i : ZMod 2) = ((chooseLift c₁ + chooseLift c₂) i : ZMod 2) := by
      intro i
      rw [chooseLift_mod2, Submodule.coe_add, Pi.add_apply, Pi.add_apply, Int.cast_add,
        chooseLift_mod2, chooseLift_mod2]
    obtain ⟨m, hm⟩ := four_dvd_sum_sub_of_mod2_eq hP (chooseLift_mem (c₁ + c₂))
      ((intSublattice P).add_mem (chooseLift_mem c₁) (chooseLift_mem c₂)) hmod_eq
    obtain ⟨k₁, hk₁⟩ := even_sum_of_mem_intSublattice hP (chooseLift_mem c₁)
    obtain ⟨k₂, hk₂⟩ := even_sum_of_mem_intSublattice hP (chooseLift_mem c₂)
    have hsum_add : ∑ i : Fin 24, (chooseLift c₁ + chooseLift c₂) i = 2 * (k₁ + k₂) := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hk₁, hk₂]
      ring
    have hdiv12 : (∑ i : Fin 24, chooseLift (c₁ + c₂) i) / 2 = k₁ + k₂ + 2 * m := by omega
    have hdiv1 : (∑ i : Fin 24, chooseLift c₁ i) / 2 = k₁ := by omega
    have hdiv2 : (∑ i : Fin 24, chooseLift c₂ i) / 2 = k₂ := by omega
    rw [hdiv12, hdiv1, hdiv2, Int.cast_add, two_mul_cast_zmod2 m, add_zero, Int.cast_add]
  map_smul' r c := by
    rw [RingHom.id_apply]
    rcases zmod2_dichotomy r with rfl | rfl
    · rw [zero_smul, zero_smul]
      obtain ⟨m, hm⟩ := four_dvd_sum_sub_of_mod2_eq hP (chooseLift_mem (0 : mod2Code P))
        (intSublattice P).zero_mem fun i ↦ by rw [chooseLift_mod2]; rfl
      have hdiv0 : (∑ i : Fin 24, chooseLift (0 : mod2Code P) i) / 2 = 2 * m := by
        simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero] at hm; omega
      change (((∑ i : Fin 24, chooseLift (0 : mod2Code P) i) / 2 : ℤ) : ZMod 2) = 0
      rw [hdiv0, two_mul_cast_zmod2]
    · rw [one_smul, one_smul]

private lemma sumHalfFunctional_spec {P : Submodule ℤ (Fin 24 → ℚ)} (hP : IsConwayRatModel P)
    {z : Fin 24 → ℤ} (hz : z ∈ intSublattice P) :
    (((∑ i : Fin 24, z i) / 2 : ℤ) : ZMod 2) =
      sumHalfFunctional hP ⟨fun i ↦ (z i : ZMod 2), ⟨z, hz, fun _ ↦ rfl⟩⟩ := by
  let c : mod2Code P := ⟨fun i ↦ (z i : ZMod 2), ⟨z, hz, fun _ ↦ rfl⟩⟩
  obtain ⟨m, hm⟩ := four_dvd_sum_sub_of_mod2_eq hP hz (chooseLift_mem c)
    fun i ↦ (chooseLift_mod2 c i).symm
  obtain ⟨k', hk'⟩ := even_sum_of_mem_intSublattice hP (chooseLift_mem c)
  have hdiv : (∑ i : Fin 24, z i) / 2 = k' + 2 * m := by omega
  have hdiv' : (∑ i : Fin 24, chooseLift c i) / 2 = k' := by omega
  change (((∑ i : Fin 24, z i) / 2 : ℤ) : ZMod 2) =
    (((∑ i : Fin 24, chooseLift c i) / 2 : ℤ) : ZMod 2)
  rw [hdiv, hdiv', Int.cast_add, two_mul_cast_zmod2 m, add_zero]

private lemma exists_sign_four_dvd_sum {P : Submodule ℤ (Fin 24 → ℚ)} (hP : IsConwayRatModel P) :
    ∃ (ε : Fin 24 → ℤ) (hε : ∀ i : Fin 24, ε i = 1 ∨ ε i = -1),
      ∀ z ∈ intSublattice (mapSignPerm ε hε (Equiv.refl _) P), 4 ∣ ∑ i : Fin 24, z i := by
  obtain ⟨Φ, hΦ⟩ := (sumHalfFunctional hP).exists_extend
  let s : Fin 24 → ZMod 2 := fun i ↦ Φ (Pi.single i 1)
  have hs_dot : ∀ c : mod2Code P, sumHalfFunctional hP c = s ⬝ᵥ c.1 := by
    intro c
    have hc_ext : sumHalfFunctional hP c = Φ c.1 := by rw [← hΦ]; rfl
    rw [hc_ext]
    have hdecomp : c.1 = ∑ i : Fin 24, c.1 i • Pi.single i (1 : ZMod 2) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    simp [map_sum, map_smul, s, dotProduct, mul_comm]
  let ε : Fin 24 → ℤ := fun i ↦ if s i = 0 then 1 else -1
  have hε : ∀ i : Fin 24, ε i = 1 ∨ ε i = -1 := by
    intro i; dsimp only [ε]; split_ifs <;> simp
  refine ⟨ε, hε, ?_⟩
  intro z' hz'
  let z : Fin 24 → ℤ := fun i ↦ ε i * z' i
  have hz : z ∈ intSublattice P := by
    change intCastLinearMap z ∈ P
    have hz'_mem : intCastLinearMap z' ∈ mapSignPerm ε hε (Equiv.refl _) P := hz'
    rw [mem_mapSignPerm_iff] at hz'_mem
    convert hz'_mem using 1
    ext i; simp [intCastLinearMap, signPermEquiv, z]
  have hz'_eq : ∀ i : Fin 24, z' i = ε i * z i := by
    intro i
    have hsq : ε i * ε i = 1 := by rcases hε i with h | h <;> simp [h]
    dsimp only [z]; rw [← mul_assoc, hsq, one_mul]
  obtain ⟨k, hk⟩ := even_sum_of_mem_intSublattice hP hz
  have hdiff_half : ∃ d : ℤ, ∑ i : Fin 24, z' i = 2 * (k - d) ∧
      (d : ZMod 2) = s ⬝ᵥ fun i ↦ (z i : ZMod 2) := by
    refine ⟨∑ i : Fin 24, (if s i = 0 then 0 else z i), ?_, ?_⟩
    · have hterm : ∀ i : Fin 24, z' i = z i - 2 * (if s i = 0 then 0 else z i) := by
        intro i; rw [hz'_eq i]; dsimp only [ε]; split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hk]; ring
    · push_cast
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases zmod2_dichotomy (s i) with hs0 | hs1
      · simp [hs0]
      · simp [hs1]
  obtain ⟨d, hd_sum, hd_mod⟩ := hdiff_half
  have hk_mod : (k : ZMod 2) = s ⬝ᵥ fun i ↦ (z i : ZMod 2) := by
    have hk_div : k = (∑ i : Fin 24, z i) / 2 := by omega
    rw [hk_div, sumHalfFunctional_spec hP hz, hs_dot]
  have hkd_zero : ((k - d : ℤ) : ZMod 2) = 0 := by
    push_cast; rw [hk_mod, hd_mod, sub_self]
  obtain ⟨m, hm⟩ := (two_dvd_iff_zmod2_eq_zero (k - d)).mpr hkd_zero
  exact ⟨m, by omega⟩

private lemma mod2Code_mapSignPerm {P : Submodule ℤ (Fin 24 → ℚ)}
    (ε : Fin 24 → ℤ) (hε : ∀ i : Fin 24, ε i = 1 ∨ ε i = -1)
    (e : Equiv.Perm (Fin 24)) :
    mod2Code (mapSignPerm ε hε e P) =
      (mod2Code P).map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm :
        (Fin 24 → ZMod 2) →ₗ[ZMod 2] (Fin 24 → ZMod 2)) := by
  ext c
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply]
  constructor
  · rintro ⟨z', hz', hzc'⟩
    let z : Fin 24 → ℤ := fun i ↦ ε i * z' (e i)
    have hz : z ∈ intSublattice P := by
      change intCastLinearMap z ∈ P
      have hmem : intCastLinearMap z' ∈ mapSignPerm ε hε e P := hz'
      rw [mem_mapSignPerm_iff] at hmem
      convert hmem using 1
      ext i; simp [intCastLinearMap, signPermEquiv, z]
    refine ⟨fun i ↦ (z i : ZMod 2), ⟨z, hz, fun _ ↦ rfl⟩, ?_⟩
    ext i
    have hε1 : (ε (e.symm i) : ZMod 2) = 1 := by
      rcases hε (e.symm i) with h | h <;> rw [h] <;> decide
    simp [z, hε1, hzc' i]
  · rintro ⟨c₀, ⟨z, hz, hzc⟩, rfl⟩
    let z' : Fin 24 → ℤ := fun i ↦ ε (e.symm i) * z (e.symm i)
    have hz' : z' ∈ intSublattice (mapSignPerm ε hε e P) := by
      change intCastLinearMap z' ∈ mapSignPerm ε hε e P
      rw [mem_mapSignPerm_iff]
      have heq : (signPermEquiv ε hε e).symm (intCastLinearMap z') = intCastLinearMap z := by
        ext i
        have hsq : (ε i : ℚ) * (ε i : ℚ) = 1 := by rcases hε i with h | h <;> simp [h]
        simp [intCastLinearMap, signPermEquiv, z', ← mul_assoc, hsq]
      rw [heq]
      exact hz
    refine ⟨z', hz', fun i ↦ ?_⟩
    have hε1 : (ε (e.symm i) : ZMod 2) = 1 := by
      rcases hε (e.symm i) with h | h <;> rw [h] <;> decide
    simp [z', hε1, hzc (e.symm i)]

private lemma eq_leechLattice_carrier_of_aligned {P : Submodule ℤ (Fin 24 → ℚ)}
    (hP : IsConwayRatModel P)
    (hsum4 : ∀ z ∈ intSublattice P, 4 ∣ ∑ i : Fin 24, z i)
    (hcode : mod2Code P = BinaryGolay.code) :
    P = leechLattice.carrier := by
  have hint_iff : ∀ z : Fin 24 → ℤ,
      z ∈ intSublattice P ↔ intCastLinearMap z ∈ BinaryGolay.constructionBLattice.carrier := by
    intro z
    change intCastLinearMap z ∈ P ↔ _
    rw [BinaryGolay.constructionBLattice_carrier]
    change intCastLinearMap z ∈ P ↔ (fun i ↦ (z i : ℚ)) ∈ ConstructionB.lattice BinaryGolay.code
    rw [ConstructionB.intCast_mem_lattice, ← hcode]
    constructor
    · intro hz
      exact ⟨⟨z, hz, fun _ ↦ rfl⟩, hsum4 z hz⟩
    · rintro ⟨⟨z₀, hz₀, hzc₀⟩, h4z⟩
      have hdiff : ∀ i : Fin 24, ∃ wi : ℤ, z i - z₀ i = 2 * wi := by
        intro i
        apply (two_dvd_iff_zmod2_eq_zero (z i - z₀ i)).mpr
        push_cast
        rw [hzc₀ i, sub_self]
      choose w hw using hdiff
      have h4z₀ := hsum4 z₀ hz₀
      have hw_even : Even (∑ i : Fin 24, w i) := by
        obtain ⟨k₁, hk₁⟩ := h4z
        obtain ⟨k₂, hk₂⟩ := h4z₀
        have h2w : 2 * ∑ i : Fin 24, w i = ∑ i : Fin 24, z i - ∑ i : Fin 24, z₀ i := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact (Finset.sum_congr rfl fun i _ ↦ hw i).symm
        exact ⟨k₁ - k₂, by omega⟩
      have h2w_mem := two_mul_int_mem_of_even_sum hP w hw_even
      have heq : intCastLinearMap z = intCastLinearMap z₀ + fun i ↦ (2 * w i : ℚ) := by
        ext i
        simp only [intCastLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
        have hwi : (z i : ℚ) - (z₀ i : ℚ) = 2 * (w i : ℚ) := by exact_mod_cast hw i
        linarith
      exact heq ▸ P.add_mem hz₀ h2w_mem
  have hCB_le : BinaryGolay.constructionBLattice.carrier ≤ P := by
    intro q hq
    obtain ⟨z, -, rfl⟩ := (ConstructionA.mem_lattice 2).mp
      (BinaryGolay.constructionALattice_carrier ▸ BinaryGolay.constructionBLattice_carrier_le hq)
    exact (hint_iff z).mpr hq
  have hP_le_dual : P ≤ BinaryGolay.constructionBLattice.dualCarrier := by
    intro q hq
    rw [IntegralLattice.dualCarrier, LinearMap.BilinForm.mem_dualSubmodule]
    intro x hx
    obtain ⟨m, hm⟩ := (hP.selfDual q).mp hq x (hCB_le hx)
    refine ⟨m, ?_⟩
    rw [BinaryGolay.constructionBLattice_form, ConstructionA.form_apply]
    simp only [LinearMap.toSpanSingleton_apply, zsmul_one, Nat.cast_ofNat]
    exact hm.symm
  have hnot_v_add_s : singleQ 0 2 + leechShift ∉ P := by
    intro hmem
    obtain ⟨m, hm⟩ := hP.evenNorm _ hmem
    have hall_half : ∀ i : Fin 24, (singleQ 0 2 + leechShift) i = 1 / 2 := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0; simp [singleQ, leechShift_zero]; norm_num
      · simp [singleQ, Pi.single_eq_of_ne hi0, leechShift_of_ne_zero hi0]
    have hnorm3 : ((singleQ 0 2 + leechShift) ⬝ᵥ (singleQ 0 2 + leechShift)) / 2 = 3 := by
      simp [dotProduct, hall_half]; norm_num
    have h3 : (2 * m : ℤ) = (3 : ℤ) := by
      apply Int.cast_injective (α := ℚ); push_cast; linarith
    omega
  have hP_le_leech : P ≤ leechLattice.carrier := by
    intro q hq
    rcases (BinaryGolay.mem_constructionBLattice_dualCarrier_iff q).mp (hP_le_dual hq) with
      h1 | h2 | h3 | h4
    · exact constructionBLattice_carrier_le_leechLattice_carrier h1
    · exfalso
      have h2e : singleQ 0 2 = q - (q - singleQ 0 2) := by abel
      exact single_two_notMem hP 0 (h2e ▸ P.sub_mem hq (hCB_le h2))
    · exact (mem_leechLattice_carrier_iff q).mpr (Or.inr h3)
    · exfalso
      have hvs : singleQ 0 2 + leechShift = q - (q - (singleQ 0 2 + leechShift)) := by abel
      exact hnot_v_add_s (hvs ▸ P.sub_mem hq (hCB_le h4))
  apply le_antisymm hP_le_leech
  obtain ⟨s₀, a₀, hs₀P, hs₀_eq⟩ := exists_odd_half_vec hP
  have hs₀_not_CB : s₀ ∉ BinaryGolay.constructionBLattice.carrier := by
    intro hsCB
    obtain ⟨z, -, hz_eq⟩ := (ConstructionA.mem_lattice 2).mp
      (BinaryGolay.constructionALattice_carrier ▸ BinaryGolay.constructionBLattice_carrier_le hsCB)
    have h0 := (congrFun hz_eq 0).trans (hs₀_eq 0)
    have hint : (2 : ℤ) * z 0 = 2 * a₀ 0 + 1 := by
      apply Int.cast_injective (α := ℚ); push_cast; linarith
    omega
  have hs_mem : leechShift ∈ P := by
    rcases (BinaryGolay.mem_constructionBLattice_dualCarrier_iff s₀).mp (hP_le_dual hs₀P) with
      h1 | h2 | h3 | h4
    · exact False.elim (hs₀_not_CB h1)
    · exfalso
      have h2e : singleQ 0 2 = s₀ - (s₀ - singleQ 0 2) := by abel
      exact single_two_notMem hP 0 (h2e ▸ P.sub_mem hs₀P (hCB_le h2))
    · have hs : leechShift = s₀ - (s₀ - leechShift) := by abel
      exact hs ▸ P.sub_mem hs₀P (hCB_le h3)
    · exfalso
      have hvs : singleQ 0 2 + leechShift = s₀ - (s₀ - (singleQ 0 2 + leechShift)) := by abel
      exact hnot_v_add_s (hvs ▸ P.sub_mem hs₀P (hCB_le h4))
  intro x hx
  rcases (mem_leechLattice_carrier_iff x).mp hx with h1 | h2
  · exact hCB_le h1
  · have hx_eq : x = (x - leechShift) + leechShift := by abel
    exact hx_eq ▸ P.add_mem (hCB_le h2) hs_mem

private lemma exists_signPerm_eq_leechLattice_carrier {P : Submodule ℤ (Fin 24 → ℚ)}
    (hP : IsConwayRatModel P) :
    ∃ (ε : Fin 24 → ℤ) (hε : ∀ i : Fin 24, ε i = 1 ∨ ε i = -1) (e : Equiv.Perm (Fin 24)),
      mapSignPerm ε hε e P = leechLattice.carrier := by
  obtain ⟨ε, hε, hsum4_P₁⟩ := exists_sign_four_dvd_sum hP
  let P₁ := mapSignPerm ε hε (Equiv.refl _) P
  have hP₁ : IsConwayRatModel P₁ := isConwayRatModel_mapSignPerm hP ε hε (Equiv.refl _)
  have hTypeII : BinaryCode.IsTypeII (mod2Code P₁) :=
    (isDoublyEven_mod2Code hP₁).isTypeII (isSelfDual_mod2Code hP₁)
  have hmin8 : ∀ c ∈ mod2Code P₁, c ≠ 0 → 8 ≤ hammingNorm c :=
    fun _ hc hc0 ↦ eight_le_hammingNorm_mod2Code hP₁ hc hc0
  obtain ⟨e, he_code⟩ := isPermutationEquivalent_iff.mp
    (BinaryGolay.isPermutationEquivalent_code_of_isTypeII hTypeII hmin8)
  let ones : Fin 24 → ℤ := fun _ ↦ 1
  have hones : ∀ i : Fin 24, ones i = 1 ∨ ones i = -1 := fun _ ↦ Or.inl rfl
  let P₂ := mapSignPerm ones hones e P₁
  have hP₂_eq : P₂ = mapSignPerm ε hε e P := by
    ext q
    simp only [P₂, P₁, mem_mapSignPerm_iff]
    convert Iff.rfl using 2
    ext i; simp [signPermEquiv, ones]
  have hP₂ : IsConwayRatModel P₂ := hP₂_eq ▸ isConwayRatModel_mapSignPerm hP ε hε e
  have hsum4_P₂ : ∀ z ∈ intSublattice P₂, 4 ∣ ∑ i : Fin 24, z i := by
    intro z hz
    have hz₁ : (fun i ↦ z (e i)) ∈ intSublattice P₁ := by
      change intCastLinearMap (fun i ↦ z (e i)) ∈ P₁
      have hmem : intCastLinearMap z ∈ mapSignPerm ones hones e P₁ := hz
      rw [mem_mapSignPerm_iff] at hmem
      convert hmem using 1
      ext i; simp [intCastLinearMap, signPermEquiv, ones]
    have hsum_eq : ∑ i : Fin 24, z i = ∑ i : Fin 24, z (e i) := (Equiv.sum_comp e z).symm
    rw [hsum_eq]
    exact hsum4_P₁ _ hz₁
  have hcode_P₂ : mod2Code P₂ = BinaryGolay.code := by
    dsimp only [P₂]
    rw [mod2Code_mapSignPerm, he_code]
  exact ⟨ε, hε, e, hP₂_eq ▸ eq_leechLattice_carrier_of_aligned hP₂ hsum4_P₂ hcode_P₂⟩

end RationalCharacterization

/-! ### Isometric identification of Euclidean and rational rank-`24` lattices -/

section EuclideanUniqueness

private noncomputable def frameOrthonormalVec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E} (f : Fin 24 → L) (i : Fin 24) : E :=
  (1 / (2 * √2) : ℝ) • (f i : E)

private lemma orthonormal_frameOrthonormalVec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E} {f : Fin 24 → L}
    (hf : IsNormEightFrame L f) :
    Orthonormal ℝ (frameOrthonormalVec f) := by
  obtain ⟨hf_inner, -⟩ := (isNormEightFrame_def L f).mp hf
  rw [orthonormal_iff_ite]
  intro i j
  rw [frameOrthonormalVec, frameOrthonormalVec, real_inner_smul_left, real_inner_smul_right,
    hf_inner i j]
  split_ifs
  · have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]; rw [hsq]; ring
  · ring

private noncomputable def frameOrthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hr : Module.finrank ℝ E = 24)
    {L : Submodule ℤ E} {f : Fin 24 → L} (hf : IsNormEightFrame L f) :
    OrthonormalBasis (Fin 24) ℝ E :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_frameOrthonormalVec hf)
    (by rw [Fintype.card_fin, hr])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_frameOrthonormalVec hf)

private lemma frameOrthonormalBasis_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hr : Module.finrank ℝ E = 24)
    {L : Submodule ℤ E} {f : Fin 24 → L} (hf : IsNormEightFrame L f) (i : Fin 24) :
    frameOrthonormalBasis hr hf i = (1 / (2 * √2) : ℝ) • (f i : E) := by
  simp [frameOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank, frameOrthonormalVec]

private noncomputable def ratToEuclidean : (Fin 24 → ℚ) →ₗ[ℤ] EuclideanSpace ℝ (Fin 24) where
  toFun q := WithLp.toLp 2 fun i ↦ (q i : ℝ) / √2
  map_add' p q := by ext i; simp [add_div]
  map_smul' n q := by ext i; simp [mul_div_assoc]

private lemma inner_ratToEuclidean (p q : Fin 24 → ℚ) :
    ⟪ratToEuclidean p, ratToEuclidean q⟫ = (((p ⬝ᵥ q) / 2 : ℚ) : ℝ) := by
  rw [PiLp.inner_apply]
  have hsq : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsum : (∑ i : Fin 24, (q i : ℝ) / √2 * ((p i : ℝ) / √2)) =
      (∑ i : Fin 24, (p i : ℝ) * (q i : ℝ)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_mul_div_comm, hsq, mul_comm (q i : ℝ)]
  simp only [ratToEuclidean, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    RCLike.inner_apply, conj_trivial]
  rw [hsum]
  push_cast [dotProduct]
  rfl

private lemma ratToEuclidean_injective : Function.Injective ratToEuclidean := by
  intro p q hpq
  ext i
  have hi : (p i : ℝ) / √2 = (q i : ℝ) / √2 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 24) ↦ v i) hpq
  have hne : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  exact Rat.cast_injective (α := ℝ) ((div_left_inj₀ hne).mp hi)

private noncomputable def signPermEuclideanEquiv (ε : Fin 24 → ℤ)
    (hε : ∀ i : Fin 24, ε i = 1 ∨ ε i = -1) (e : Equiv.Perm (Fin 24)) :
    EuclideanSpace ℝ (Fin 24) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24) where
  toFun v := WithLp.toLp 2 fun i ↦ (ε (e.symm i) : ℝ) * v (e.symm i)
  map_add' u v := by ext i; simp [mul_add]
  map_smul' r v := by ext i; simp [mul_left_comm]
  invFun v := WithLp.toLp 2 fun i ↦ (ε i : ℝ) * v (e i)
  left_inv v := by
    ext i
    have hsq : (ε i : ℝ) * (ε i : ℝ) = 1 := by rcases hε i with h | h <;> simp [h]
    simp [← mul_assoc, hsq]
  right_inv v := by
    ext i
    have hsq : (ε (e.symm i) : ℝ) * (ε (e.symm i) : ℝ) = 1 := by
      rcases hε (e.symm i) with h | h <;> simp [h]
    simp [← mul_assoc, hsq]
  norm_map' v := by
    dsimp only
    let w : EuclideanSpace ℝ (Fin 24) :=
      WithLp.toLp 2 fun i ↦ (ε (e.symm i) : ℝ) * v (e.symm i)
    change ‖w‖ = ‖v‖
    have hsq_eq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
      change ‖(ε (e.symm i) : ℝ) * v (e.symm i)‖ ^ 2 = ‖v (e.symm i)‖ ^ 2
      rw [norm_mul, mul_pow]
      have hn : ‖(ε (e.symm i) : ℝ)‖ ^ 2 = 1 := by
        rcases hε (e.symm i) with h | h <;> simp [h]
      rw [hn, one_mul]
    nlinarith [norm_nonneg w, norm_nonneg v]

private lemma signPermEuclideanEquiv_ratToEuclidean (ε : Fin 24 → ℤ)
    (hε : ∀ i : Fin 24, ε i = 1 ∨ ε i = -1) (e : Equiv.Perm (Fin 24)) (q : Fin 24 → ℚ) :
    signPermEuclideanEquiv ε hε e (ratToEuclidean q) =
      ratToEuclidean (signPermEquiv ε hε e q) := by
  ext i
  simp [signPermEuclideanEquiv, ratToEuclidean, signPermEquiv, mul_div_assoc]

private lemma isConwayRatModel_pullback {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E}
    (hEven : ZLattice.IsEven L) (hUnimod : ZLattice.IsUnimodular L)
    (hr : Module.finrank ℝ E = 24) (hmin : ∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2)
    {f : Fin 24 → L} (hf : IsNormEightFrame L f) :
    let b := frameOrthonormalBasis hr hf
    let ψ : (Fin 24 → ℚ) →ₗ[ℤ] E :=
      (b.repr.symm.toLinearEquiv.restrictScalars ℤ).toLinearMap.comp ratToEuclidean
    IsConwayRatModel (L.comap ψ) ∧ ∀ x ∈ L, ∃ q ∈ L.comap ψ, ψ q = x := by
  obtain ⟨hf_inner, hf_coset⟩ := (isNormEightFrame_def L f).mp hf
  intro b ψ
  have hinner_ψ : ∀ p q : Fin 24 → ℚ, ⟪ψ p, ψ q⟫ = (((p ⬝ᵥ q) / 2 : ℚ) : ℝ) := by
    intro p q
    change ⟪b.repr.symm (ratToEuclidean p), b.repr.symm (ratToEuclidean q)⟫ = _
    rw [b.repr.symm.inner_map_map, inner_ratToEuclidean]
  have hpsi_fi : ∀ i : Fin 24, ψ (singleQ i 4) = (f i : E) := by
    intro i
    apply b.repr.injective
    have heq : b.repr (ψ (singleQ i 4)) = ratToEuclidean (singleQ i 4) :=
      b.repr.apply_symm_apply _
    rw [heq]
    ext j
    rw [OrthonormalBasis.repr_apply_apply, frameOrthonormalBasis_apply, real_inner_smul_left,
      hf_inner j i]
    simp only [ratToEuclidean, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, singleQ]
    have hne : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    by_cases hij : j = i
    · subst hij; simp; field_simp [hne]; norm_num
    · simp [hij]
  have hsurj_L : ∀ x ∈ L, ∃ q : Fin 24 → ℚ, ψ q = x := by
    intro x hx
    have hint : ∀ i : Fin 24, ∃ m : ℤ, ⟪(f i : E), x⟫ = m := fun i ↦ by
      obtain ⟨m, hm⟩ := (ZLattice.mem_dual.mp (hUnimod.dual_eq ▸ hx)) (f i).1 (f i).2
      exact ⟨m, by rw [real_inner_comm]; exact hm⟩
    choose m hm using hint
    refine ⟨fun i ↦ (m i : ℚ) / 2, ?_⟩
    apply b.repr.injective
    have heq : b.repr (ψ fun i ↦ (m i : ℚ) / 2) = ratToEuclidean fun i ↦ (m i : ℚ) / 2 :=
      b.repr.apply_symm_apply _
    rw [heq]
    ext i
    rw [OrthonormalBasis.repr_apply_apply, frameOrthonormalBasis_apply, real_inner_smul_left, hm i]
    simp only [ratToEuclidean, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    push_cast; ring
  have hsurj_comap : ∀ x ∈ L, ∃ q ∈ L.comap ψ, ψ q = x := by
    intro x hx
    obtain ⟨q, rfl⟩ := hsurj_L x hx
    exact ⟨q, hx, rfl⟩
  refine ⟨?_, hsurj_comap⟩
  refine { selfDual := ?_, evenNorm := ?_, rootless := ?_, fourSingle := ?_, twoDiff := ?_ }
  · intro q
    conv_lhs => rw [Submodule.mem_comap, ← hUnimod.dual_eq, ZLattice.mem_dual]
    constructor
    · intro h p hp
      obtain ⟨m, hm⟩ := h (ψ p) hp
      refine ⟨m, ?_⟩
      apply Rat.cast_injective (α := ℝ)
      rw [← hinner_ψ q p, hm, Rat.cast_intCast]
    · intro h y hy
      obtain ⟨p, hp, rfl⟩ := hsurj_comap y hy
      obtain ⟨m, hm⟩ := h p hp
      refine ⟨m, ?_⟩
      rw [hinner_ψ q p, hm, Rat.cast_intCast]
  · intro q hq
    obtain ⟨m, hm⟩ := ZLattice.isEven_iff.mp hEven (ψ q) hq
    refine ⟨m, ?_⟩
    apply Rat.cast_injective (α := ℝ)
    rw [← hinner_ψ q q, real_inner_self_eq_norm_sq, hm]
    push_cast; rfl
  · intro q hq hne
    have hψ_ne : ψ q ≠ 0 := by
      intro h0
      have hr0 : ratToEuclidean q = 0 := b.repr.symm.injective (by simpa [ψ] using h0)
      exact hne (ratToEuclidean_injective (hr0.trans (map_zero _).symm))
    have h4 := hmin (ψ q) hq hψ_ne
    have hnorm : ‖ψ q‖ ^ 2 = (((q ⬝ᵥ q) / 2 : ℚ) : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, hinner_ψ]
    rw [hnorm] at h4
    exact_mod_cast h4
  · intro i
    rw [Submodule.mem_comap, hpsi_fi i]
    exact (f i).2
  · intro i j
    rw [Submodule.mem_comap]
    obtain ⟨w, hw⟩ := hf_coset i j
    have heq : ψ (singleQ i 2 - singleQ j 2) = (w : E) := by
      have h2 : (2 : ℤ) • ψ (singleQ i 2 - singleQ j 2) = (f i : E) - (f j : E) := by
        rw [← map_smul, ← hpsi_fi i, ← hpsi_fi j, ← map_sub]
        congr 1; ext k; simp [singleQ, Pi.single_apply]; split_ifs <;> norm_num
      have hw' : (2 : ℝ) • (w : E) = (f i : E) - (f j : E) := by
        have hval := congrArg Subtype.val hw
        rw [Submodule.coe_smul_of_tower, two_nsmul, Submodule.coe_sub] at hval
        rw [two_smul]
        exact hval
      have hsmul_eq : (2 : ℝ) • ψ (singleQ i 2 - singleQ j 2) = (2 : ℝ) • (w : E) := by
        rw [two_smul, ← two_zsmul, h2, hw']
      exact smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) hsmul_eq
    rw [heq]; exact w.2

/-- **Conway's uniqueness theorem for the Euclidean Leech lattice (`Submodule.map` form)**:
every rootless (`∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2`) even unimodular `ℤ`-lattice `L` in a
`24`-dimensional real inner product space `E` is mapped onto `leechEuclideanLattice` by a linear
isometry equivalence `φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24)`. -/
theorem exists_linearIsometryEquiv_map_eq_leechEuclideanLattice
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hEven : ZLattice.IsEven L) (hUnimod : ZLattice.IsUnimodular L)
    (hr : Module.finrank ℝ E = 24) (hmin : ∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2) :
    ∃ φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24),
      L.map (φ.toLinearEquiv.restrictScalars ℤ).toLinearMap = leechEuclideanLattice := by
  obtain ⟨f, hf⟩ := exists_isNormEightFrame_of_four_le_norm_sq hEven hUnimod hr hmin
  let b := frameOrthonormalBasis hr hf
  let ψ : (Fin 24 → ℚ) →ₗ[ℤ] E :=
    (b.repr.symm.toLinearEquiv.restrictScalars ℤ).toLinearMap.comp ratToEuclidean
  obtain ⟨hP, hsurj⟩ := isConwayRatModel_pullback hEven hUnimod hr hmin hf
  obtain ⟨ε, hε, e, hmap_leech⟩ := exists_signPerm_eq_leechLattice_carrier hP
  let φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24) := b.repr.trans (signPermEuclideanEquiv ε hε e)
  refine ⟨φ, ?_⟩
  ext v
  rw [Submodule.mem_map, mem_leechEuclideanLattice_iff]
  constructor
  · rintro ⟨x, hxL, rfl⟩
    obtain ⟨q, hqP, rfl⟩ := hsurj x hxL
    refine ⟨signPermEquiv ε hε e q, ?_, fun i ↦ ?_⟩
    · rw [← hmap_leech]
      exact ⟨q, hqP, rfl⟩
    · have hv : φ (ψ q) = ratToEuclidean (signPermEquiv ε hε e q) := by
        change signPermEuclideanEquiv ε hε e (b.repr (b.repr.symm (ratToEuclidean q))) = _
        rw [b.repr.apply_symm_apply, signPermEuclideanEquiv_ratToEuclidean]
      change (φ (ψ q)) i = _
      rw [hv]; rfl
  · rintro ⟨q', hq'_leech, hv_coord⟩
    rw [← hmap_leech, mem_mapSignPerm_iff] at hq'_leech
    let q := (signPermEquiv ε hε e).symm q'
    refine ⟨ψ q, hq'_leech, ?_⟩
    have hv : φ (ψ q) = ratToEuclidean q' := by
      change signPermEuclideanEquiv ε hε e (b.repr (b.repr.symm (ratToEuclidean q))) = _
      rw [b.repr.apply_symm_apply, signPermEuclideanEquiv_ratToEuclidean]
      simp [q]
    ext i
    change (φ (ψ q)) i = v i
    rw [hv, hv_coord i]; rfl

/-- **Conway's uniqueness theorem for the Euclidean Leech lattice**:
every rootless (`∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2`) even unimodular `ℤ`-lattice `L` in a
`24`-dimensional real inner product space `E` is isometric (`E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24)`)
to `leechEuclideanLattice`. -/
theorem exists_linearIsometryEquiv_leechEuclideanLattice
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hEven : ZLattice.IsEven L) (hUnimod : ZLattice.IsUnimodular L)
    (hr : Module.finrank ℝ E = 24) (hmin : ∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2) :
    ∃ φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24),
      φ '' (L : Set E) = (leechEuclideanLattice : Set (EuclideanSpace ℝ (Fin 24))) := by
  obtain ⟨φ, hmap⟩ :=
    exists_linearIsometryEquiv_map_eq_leechEuclideanLattice L hEven hUnimod hr hmin
  refine ⟨φ, ?_⟩
  ext v
  simp only [Set.mem_image, SetLike.mem_coe, ← hmap, Submodule.mem_map]
  rfl

/-- Witness that `leechEuclideanLattice` is a nontrivial `ℤ`-module. -/
noncomputable instance instNontrivialLeechEuclideanLattice : Nontrivial leechEuclideanLattice := by
  refine ⟨⟨0, ⟨ratToEuclidean leechShift, ?_⟩, ?_⟩⟩
  · rw [mem_leechEuclideanLattice_iff]
    exact ⟨leechShift, leechShift_mem_leechLattice_carrier, fun _ ↦ rfl⟩
  · intro h
    have hval : (0 : EuclideanSpace ℝ (Fin 24)) = ratToEuclidean leechShift :=
      congrArg Subtype.val h
    have h0 : ratToEuclidean leechShift = ratToEuclidean 0 := by
      rw [← hval, map_zero]
    exact leechShift_ne_zero (ratToEuclidean_injective h0)

end EuclideanUniqueness

end EuclideanGeometry

namespace TauCeti.IntegralLattice

/-- **Conway's uniqueness theorem for `TauCeti.IntegralLattice` (`4 ≤ norm` form)**:
every positive definite even unimodular integral lattice `M` of rank `24` whose nonzero vectors
have norm at least `4` is isometric to `TauCeti.leechLattice`. -/
theorem nonempty_isometry_leechLattice_of_four_le_norm
    {V : Type*} [AddCommGroup V] [Module ℚ V] (M : IntegralLattice V)
    (hPos : M.IsPosDef) (hEven : M.IsEven) (hUnimod : M.IsUnimodular)
    (hr : Module.finrank ℤ M = 24)
    (hmin : ∀ x ∈ M.carrier, x ≠ 0 → 4 ≤ M.norm x) :
    Nonempty (M.Isometry TauCeti.leechLattice) := by
  have hEvenR : ZLattice.IsEven (M.realModel hPos) := (M.isEven_realModel_iff hPos).mpr hEven
  have hUnimodR : ZLattice.IsUnimodular (M.realModel hPos) :=
    (M.isUnimodular_realModel_iff hPos).mpr hUnimod
  have hrR : Module.finrank ℝ (M.RealModelSpace hPos) = 24 := by
    rw [RealModelSpace.finrank_eq, hr]
  have hminR : ∀ y ∈ M.realModel hPos, y ≠ 0 → 4 ≤ ‖y‖ ^ 2 := by
    intro y hy hy0
    obtain ⟨x, hxM, rfl⟩ := (M.mem_realModel_iff hPos).mp hy
    have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by simp [h0])
    rw [M.norm_sq_realModelMap]
    exact_mod_cast hmin x hxM hx0
  obtain ⟨φ, hφ⟩ := EuclideanGeometry.exists_linearIsometryEquiv_map_eq_leechEuclideanLattice
    (M.realModel hPos) hEvenR hUnimodR hrR hminR
  let ψ : M.RealModelSpace hPos ≃ₗᵢ[ℝ]
      TauCeti.leechLattice.RealModelSpace TauCeti.isPosDef_leechLattice :=
    φ.trans EuclideanGeometry.leechRealSpaceEquiv.symm
  refine ⟨Isometry.ofRealModel ψ ?_⟩
  ext z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hφy : φ y ∈ EuclideanGeometry.leechEuclideanLattice := by
      rw [← hφ, Submodule.mem_map]
      exact ⟨y, hy, rfl⟩
    simpa [EuclideanGeometry.leechEuclideanLattice_def, ZLattice.mem_comap, ψ] using hφy
  · intro hz
    have hφz : EuclideanGeometry.leechRealSpaceEquiv z ∈
        EuclideanGeometry.leechEuclideanLattice := by
      rw [EuclideanGeometry.leechEuclideanLattice_def, ZLattice.mem_comap]
      simpa using hz
    rw [← hφ, Submodule.mem_map] at hφz
    obtain ⟨y, hy, hy_eq⟩ := hφz
    refine ⟨y, hy, ?_⟩
    change φ y = EuclideanGeometry.leechRealSpaceEquiv z at hy_eq
    change EuclideanGeometry.leechRealSpaceEquiv.symm (φ y) = z
    rw [hy_eq, EuclideanGeometry.leechRealSpaceEquiv.symm_apply_apply]

/-- **Conway's uniqueness theorem for rootless rank-`24` even unimodular lattices**:
every positive definite rootless (`M.vectorsOfNorm 2 = ∅`) even unimodular integral lattice `M` of
rank `24` is isometric to `TauCeti.leechLattice`. -/
theorem nonempty_isometry_leechLattice_of_vectorsOfNorm_two_eq_empty
    {V : Type*} [AddCommGroup V] [Module ℚ V] (M : IntegralLattice V)
    (hPos : M.IsPosDef) (hEven : M.IsEven) (hUnimod : M.IsUnimodular)
    (hr : Module.finrank ℤ M = 24) (hroot : M.vectorsOfNorm 2 = ∅) :
    Nonempty (M.Isometry TauCeti.leechLattice) := by
  refine nonempty_isometry_leechLattice_of_four_le_norm M hPos hEven hUnimod hr ?_
  intro x hx hx0
  let y : M := ⟨x, hx⟩
  have hy0 : y ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
  have hge2 : 2 ≤ M.integralNorm y := hPos.two_le_integralNorm hEven hy0
  obtain ⟨k, hk⟩ : Even (M.integralNorm y) :=
    (M.even_integralNorm_iff y).mpr (hEven.exists_norm_eq_two_mul y)
  have hne2 : M.integralNorm y ≠ 2 := by
    intro h2
    have hmem : y ∈ M.vectorsOfNorm 2 := by
      rw [mem_vectorsOfNorm, ← M.integralNorm_cast y, h2]
      norm_num
    rw [hroot] at hmem
    exact hmem
  have hge4_int : 4 ≤ M.integralNorm y := by omega
  rw [← M.integralNorm_cast y]
  exact_mod_cast hge4_int

end TauCeti.IntegralLattice
