module

public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.UnconditionalBasisRigidity.ClassicalTriad
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TauCeti.Analysis.Matrix.Grothendieck
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Direct-Sum Splitting of Unconditional Bases, Edelstein–Wojtaszczyk Rigidity, and Pitt's Theorem

This module develops (under standard Lean axioms) splitting of unconditional Schauder bases in
binary
direct sums,
the Edelstein–Wojtaszczyk splitting and UTAP rigidity theorems for `ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)` over
`ℝ` or `ℂ`, and Pitt's compactness theorem for bounded linear operators `C₀(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)`:

1. **Direct-sum splitting (`NormedSpace.IsPairSplittingUnconditionalBases`)**: permutative
   equivalence respects interleaving, splitting is symmetric in the two summands, and splitting
   transfers both `HasPermutativelyUniqueUnconditionalBasis` and `HasUTAPQuasiUnconditionalBasis`
   to products `Y₁ × Y₂`.
2. **Diagonal Grothendieck multiplier inequality (`lp.sum_norm_apply_le_of_diagonal_lp_one`)**:
   extension of the Grothendieck multiplier inequality on `ℓ^1(γ, 𝕜)` requiring only the diagonal
   pairing identity `φ i (g i) = 1`.
3. **Edelstein–Wojtaszczyk splitting and UTAP rigidity**: every normalized unconditional Schauder
   basis of `ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)` partitions into an infinite `ℓ^1`-equivalent block and an
   infinite `C₀`-equivalent block, yielding `IsPairSplittingUnconditionalBases`,
   `HasPermutativelyUniqueUnconditionalBasis`, and `HasUTAPQuasiUnconditionalBasis` for both
   `ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)` and `C₀(ℕ, 𝕜) × ℓ^1(ℕ, 𝕜)`.
4. **Pitt's compactness theorem (`ZeroAtInftyContinuousMap.isCompactOperator_to_lp_one`)**: every
   continuous `𝕜`-linear operator `C₀(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)` is a norm limit of finite-rank
   coordinate truncations (via Rademacher cotype `2` of `ℓ^1`), hence compact.

## Main declarations

- `UnconditionalSchauderBasis.IsPermutativelyEquivalent.interleave`
- `NormedSpace.IsPairSplittingUnconditionalBases`,
  `NormedSpace.isPairSplittingUnconditionalBases_iff`,
  `NormedSpace.IsPairSplittingUnconditionalBases.symm`,
  `NormedSpace.IsPairSplittingUnconditionalBases.hasPermutativelyUniqueUnconditionalBasis_prod`,
  `NormedSpace.IsPairSplittingUnconditionalBases.hasUTAPQuasiUnconditionalBasis_prod`,
  `NormedSpace.not_isPairSplittingUnconditionalBases_lp_two_self`
- `lp.sum_norm_apply_le_of_diagonal_lp_one`
- `NormedSpace.isPairSplittingUnconditionalBases_lp_one_zeroAtInfty`,
  `NormedSpace.isPairSplittingUnconditionalBases_zeroAtInfty_lp_one`,
  `NormedSpace.hasPermutativelyUniqueUnconditionalBasis_lp_one_prod_zeroAtInfty`,
  `NormedSpace.hasPermutativelyUniqueUnconditionalBasis_zeroAtInfty_prod_lp_one`,
  `NormedSpace.hasUTAPQuasiUnconditionalBasis_lp_one_prod_zeroAtInfty`,
  `NormedSpace.hasUTAPQuasiUnconditionalBasis_zeroAtInfty_prod_lp_one`
- `ZeroAtInftyContinuousMap.isCompactOperator_to_lp_one`
-/

public section

noncomputable section

open Finset Filter Function NormedSpace Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal lp ZeroAtInfty

/-! ### Section 1: Splitting of unconditional bases in direct sums (`def:ubr-splitting`) -/

namespace UnconditionalSchauderBasis

/-- Permutative equivalence of `ℕ`-indexed unconditional Schauder bases is preserved by
interleaving in binary direct sums. -/
theorem IsPermutativelyEquivalent.interleave
    {𝕜 X₁ Y₁ X₂ Y₂ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂] [NormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂]
    {b₁ : UnconditionalSchauderBasis ℕ 𝕜 X₁} {b₁' : UnconditionalSchauderBasis ℕ 𝕜 Y₁}
    {b₂ : UnconditionalSchauderBasis ℕ 𝕜 X₂} {b₂' : UnconditionalSchauderBasis ℕ 𝕜 Y₂}
    (h₁ : b₁.IsPermutativelyEquivalent b₁') (h₂ : b₂.IsPermutativelyEquivalent b₂') :
    (b₁.interleave b₂).IsPermutativelyEquivalent (b₁'.interleave b₂') := by
  rw [isPermutativelyEquivalent_def] at h₁ h₂ ⊢
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  rw [GeneralSchauderBasis.isEquivalent_def] at he₁ he₂
  obtain ⟨T₁, hT₁⟩ := he₁
  obtain ⟨T₂, hT₂⟩ := he₂
  let π : ℕ ≃ ℕ :=
    Equiv.natSumNatEquivNat.symm.trans ((e₁.sumCongr e₂).trans Equiv.natSumNatEquivNat)
  refine ⟨π, (GeneralSchauderBasis.isEquivalent_def _ _).mpr ⟨T₁.prodCongr T₂, fun n ↦ ?_⟩⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hsymm : π.symm (2 * k) = 2 * e₁.symm k := by simp [π]
    have h1 := hT₁ k
    simp only [coe_reindex, Function.comp_apply] at h1 ⊢
    rw [hsymm, interleave_two_mul, interleave_two_mul]
    exact Prod.ext h1 (map_zero T₂)
  · have hsymm : π.symm (2 * k + 1) = 2 * e₂.symm k + 1 := by simp [π]
    have h2 := hT₂ k
    simp only [coe_reindex, Function.comp_apply] at h2 ⊢
    rw [hsymm, interleave_two_mul_add_one, interleave_two_mul_add_one]
    exact Prod.ext (map_zero T₁) h2

end UnconditionalSchauderBasis

namespace NormedSpace

/-- A pair `(Y₁, Y₂)` of normed spaces over `𝕜` **splits unconditional bases** if every normalized
`ℕ`-indexed unconditional Schauder basis of `Y₁ × Y₂` is permutatively equivalent to the
interleaving `b₁.interleave b₂` of normalized `ℕ`-indexed unconditional Schauder bases of `Y₁` and
`Y₂`. -/
def IsPairSplittingUnconditionalBases (𝕜 Y₁ Y₂ : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [NormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂] : Prop :=
  ∀ b : UnconditionalSchauderBasis ℕ 𝕜 (Y₁ × Y₂), b.IsNormalized →
    ∃ (b₁ : UnconditionalSchauderBasis ℕ 𝕜 Y₁) (b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y₂),
      b₁.IsNormalized ∧ b₂.IsNormalized ∧ b.IsPermutativelyEquivalent (b₁.interleave b₂)

@[simp, grind =]
theorem isPairSplittingUnconditionalBases_iff (𝕜 Y₁ Y₂ : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [NormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂] :
    IsPairSplittingUnconditionalBases 𝕜 Y₁ Y₂ ↔
      ∀ b : UnconditionalSchauderBasis ℕ 𝕜 (Y₁ × Y₂), b.IsNormalized →
        ∃ (b₁ : UnconditionalSchauderBasis ℕ 𝕜 Y₁) (b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y₂),
          b₁.IsNormalized ∧ b₂.IsNormalized ∧ b.IsPermutativelyEquivalent (b₁.interleave b₂) :=
  Iff.rfl

private def splittingParitySwap : ℕ ≃ ℕ :=
  Equiv.natSumNatEquivNat.symm.trans ((Equiv.sumComm ℕ ℕ).trans Equiv.natSumNatEquivNat)

/-- Direct-sum splitting of unconditional bases is symmetric in the two summands. -/
theorem IsPairSplittingUnconditionalBases.symm {𝕜 Y₁ Y₂ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [NormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂]
    (h : IsPairSplittingUnconditionalBases 𝕜 Y₁ Y₂) :
    IsPairSplittingUnconditionalBases 𝕜 Y₂ Y₁ := by
  intro b hb
  let sw : (Y₂ × Y₁) ≃L[𝕜] (Y₁ × Y₂) := ContinuousLinearEquiv.prodComm 𝕜 Y₂ Y₁
  have hb_sw : (b.map sw).IsNormalized :=
    GeneralSchauderBasis.isNormalized_iff.mpr fun n ↦ by
      rw [GeneralSchauderBasis.map_apply]
      change ‖((b n).2, (b n).1)‖ = 1
      rw [Prod.norm_def, max_comm, ← Prod.norm_def]
      exact GeneralSchauderBasis.isNormalized_iff.mp hb n
  obtain ⟨b₁, b₂, hb₁, hb₂, heq⟩ := h (b.map sw) hb_sw
  refine ⟨b₂, b₁, hb₂, hb₁, ?_⟩
  have hswap : (b₁.interleave b₂).IsPermutativelyEquivalent (b₂.interleave b₁) := by
    rw [UnconditionalSchauderBasis.isPermutativelyEquivalent_def]
    refine ⟨splittingParitySwap, (GeneralSchauderBasis.isEquivalent_def _ _).mpr ⟨sw.symm, ?_⟩⟩
    intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hs : splittingParitySwap.symm (2 * k) = 2 * k + 1 := by simp [splittingParitySwap]
      simp [hs, sw]
    · have hs : splittingParitySwap.symm (2 * k + 1) = 2 * k := by simp [splittingParitySwap]
      simp [hs, sw]
  exact ((UnconditionalSchauderBasis.IsEquivalent.isPermutativelyEquivalent
    (b.isEquivalent_map_right sw)).trans heq).trans hswap

/-- If `(Y₁, Y₂)` splits unconditional bases and both factors have permutatively unique normalized
unconditional bases, then `Y₁ × Y₂` has a permutatively unique normalized unconditional basis. -/
theorem IsPairSplittingUnconditionalBases.hasPermutativelyUniqueUnconditionalBasis_prod
    {𝕜 Y₁ Y₂ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [NormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂]
    (hsplit : IsPairSplittingUnconditionalBases 𝕜 Y₁ Y₂)
    (h₁ : HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 Y₁)
    (h₂ : HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 Y₂) :
    HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (Y₁ × Y₂) := by
  rw [hasPermutativelyUniqueUnconditionalBasis_def] at h₁ h₂ ⊢
  intro b b' hb hb'
  obtain ⟨b₁, b₂, hb₁, hb₂, heq⟩ := hsplit b hb
  obtain ⟨b₁', b₂', hb₁', hb₂', heq'⟩ := hsplit b' hb'
  exact heq.trans (((h₁ b₁ b₁' hb₁ hb₁').interleave (h₂ b₂ b₂' hb₂ hb₂')).trans heq'.symm)

/-- If a pair of Banach spaces `(Y₁, Y₂)` over `ℝ` or `ℂ` splits unconditional bases and both
factors satisfy `HasUTAPQuasiUnconditionalBasis`, then `Y₁ × Y₂` satisfies
`HasUTAPQuasiUnconditionalBasis`. -/
theorem IsPairSplittingUnconditionalBases.hasUTAPQuasiUnconditionalBasis_prod
    {𝕜 Y₁ Y₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂] [CompleteSpace Y₂]
    (hsplit : IsPairSplittingUnconditionalBases 𝕜 Y₁ Y₂)
    (h₁ : HasUTAPQuasiUnconditionalBasis 𝕜 Y₁) (h₂ : HasUTAPQuasiUnconditionalBasis 𝕜 Y₂) :
    HasUTAPQuasiUnconditionalBasis 𝕜 (Y₁ × Y₂) := by
  rw [hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique] at h₁ h₂ ⊢
  obtain ⟨⟨b₁⟩, hu₁⟩ := h₁
  obtain ⟨⟨b₂⟩, hu₂⟩ := h₂
  exact ⟨⟨b₁.interleave b₂⟩, hsplit.hasPermutativelyUniqueUnconditionalBasis_prod hu₁ hu₂⟩

/-- **Negative non-tautology witness.** Over `ℝ` or `ℂ`, the nontrivial pair `(ℓ^2(ℕ, 𝕜), 𝕜)` fails
`IsPairSplittingUnconditionalBases`: `ℓ^2(ℕ, 𝕜) × 𝕜` admits a normalized `ℕ`-indexed unconditional
basis, whereas `𝕜` admits no `ℕ`-indexed unconditional basis. -/
theorem not_isPairSplittingUnconditionalBases_lp_two_self (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsPairSplittingUnconditionalBases 𝕜 ℓ^2(ℕ, 𝕜) 𝕜 := by
  intro hsplit
  let e : UnconditionalSchauderBasis ℕ 𝕜 ℓ^2(ℕ, 𝕜) := lp.unconditionalBasis ENNReal.ofNat_ne_top
  let b : UnconditionalSchauderBasis ℕ 𝕜 (ℓ^2(ℕ, 𝕜) × 𝕜) :=
    { basis := fun n ↦ match n with | 0 => (0, 1) | k + 1 => (e k, 0)
      coord := fun n ↦ match n with
        | 0 => ContinuousLinearMap.snd 𝕜 ℓ^2(ℕ, 𝕜) 𝕜
        | k + 1 => (e.coord k).comp (ContinuousLinearMap.fst 𝕜 ℓ^2(ℕ, 𝕜) 𝕜)
      ortho := fun i j ↦ by
        cases i with
        | zero => cases j <;> simp
        | succ m =>
          cases j with
          | zero => simp
          | succ k =>
            have ho := e.ortho m k
            by_cases hmk : m = k
            · subst hmk; simpa using ho
            · simpa [hmk] using ho
      expansion := fun z ↦ by
        rw [← hasSum_nat_add_iff' 1]
        have hz : z - ((0 : ℓ^2(ℕ, 𝕜)), z.2) = (z.1, 0) := by ext <;> simp
        simpa [Finset.sum_range_one, Prod.smul_mk, hz] using
          (e.expansion z.1).prodMk (hasSum_zero (α := 𝕜)) }
  have hb : b.IsNormalized :=
    GeneralSchauderBasis.isNormalized_iff.mpr fun n ↦ by
      cases n with
      | zero => simp [b, Prod.norm_def]
      | succ k => simp [b, e, Prod.norm_def]
  obtain ⟨_, b₂, -, -, -⟩ := hsplit b hb
  exact not_exists_isQuasiUnconditionalBasis_of_moduleFinite (𝕜 := 𝕜) (X := 𝕜)
    ⟨b₂, b₂.coord, b₂.isQuasiUnconditionalBasis⟩

end NormedSpace

/-! ### Section 2: Diagonal Grothendieck multiplier inequality on `ℓ^1(γ, 𝕜)` -/

namespace lp

/-- **Diagonal Grothendieck multiplier inequality on `ℓ^1(γ, 𝕜)` (`RCLike` scalars).** Given a
family `(g, φ)` in `ℓ^1(γ, 𝕜) × ℓ^1(γ, 𝕜)*` satisfying the diagonal identity `φ i (g i) = 1`,
lower norm bound `0 < δ ≤ ‖g i‖`, and uniform finite scalar multiplier bound `K ≥ 0`, every finite
subset `A ⊆ β` and `w ∈ ℓ^1(γ, 𝕜)` satisfy `∑ i ∈ A, ‖φ i w‖ ≤ (16 * √2 * K^2 / δ) * ‖w‖`. -/
theorem sum_norm_apply_le_of_diagonal_lp_one {β γ 𝕜 : Type*} [RCLike 𝕜]
    {g : β → ℓ^1(γ, 𝕜)} {φ : β → StrongDual 𝕜 ℓ^1(γ, 𝕜)}
    (hdiag : ∀ i, φ i (g i) = 1)
    {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖g i‖) {K : ℝ} (hK : 0 ≤ K)
    (hmult : ∀ (A : Finset β) (t : β → 𝕜), (∀ i ∈ A, ‖t i‖ ≤ 1) → ∀ w : ℓ^1(γ, 𝕜),
      ‖∑ i ∈ A, t i • φ i w • g i‖ ≤ K * ‖w‖)
    (A : Finset β) (w : ℓ^1(γ, 𝕜)) :
    ∑ i ∈ A, ‖φ i w‖ ≤ (16 * √2 * K ^ 2 / δ) * ‖w‖ := by
  classical
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · have hzero (i : β) : φ i w = 0 := by
      have h1 := hmult {i} (fun _ ↦ 1) (by simp) w
      simp only [sum_singleton, one_smul, zero_mul, norm_smul] at h1
      have h2 : ‖φ i w‖ * δ ≤ 0 :=
        (mul_le_mul_of_nonneg_left (hlow i) (norm_nonneg _)).trans h1
      exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left h2 hδ) (norm_nonneg _))
    simp [hzero]
  · have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
    have hsqrt2K : 0 < √2 * K := mul_pos hsqrt2 hK_pos
    have hc_pos : 0 < δ / (√2 * K) := div_pos hδ hsqrt2K
    let v : γ → EuclideanSpace 𝕜 A := fun η ↦
      WithLp.toLp 2 (fun i : A ↦ (((δ / (√2 * K) : ℝ) : 𝕜) * φ i.1 (lp.single 1 η 1)))
    have hv_norm (η : γ) : ‖v η‖ ≤ 1 := by
      let z : A → ℓ^1(γ, 𝕜) := fun i ↦ φ i.1 (lp.single 1 η 1) • g i.1
      have hcot := TauCeti.norm_toLp_two_le_sqrt_two_mul_rademacherMoment_one_lp_one z
      have hrad : TauCeti.rademacherMomentKhintchine 1 z ≤ K := by
        rw [TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
        simp_rw [Real.rpow_one]
        refine expect_le univ_nonempty fun ε _ ↦ ?_
        let t : β → 𝕜 := fun i ↦ if hi : i ∈ A then ((ε ⟨i, hi⟩ : ℤ) : 𝕜) else 0
        have ht : ∀ i ∈ A, ‖t i‖ ≤ 1 := fun i hi ↦ by
          rcases Int.units_eq_one_or (ε ⟨i, hi⟩) with h | h <;> simp [t, hi, h]
        have hsum_eq : ∑ i : A, ε i • z i = ∑ i ∈ A, t i • φ i (lp.single 1 η 1) • g i := by
          rw [← Finset.sum_attach A (fun i ↦ t i • φ i (lp.single 1 η 1) • g i)]
          exact sum_congr rfl fun i _ ↦ by simp [z, t, Units.smul_def, Int.cast_smul_eq_zsmul]
        rw [hsum_eq]; simpa [lp.norm_single one_pos] using hmult A t ht (lp.single 1 η 1)
      have hlp_le : δ * ‖WithLp.toLp 2 (fun i : A ↦ φ i.1 (lp.single 1 η 1))‖ ≤ √2 * K := by
        calc δ * ‖WithLp.toLp 2 (fun i : A ↦ φ i.1 (lp.single 1 η 1))‖
            = ‖δ • WithLp.toLp 2 (fun i : A ↦ ‖φ i.1 (lp.single 1 η 1)‖)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hδ.le,
                PiLp.norm_norm (WithLp.toLp 2 (fun i : A ↦ φ i.1 (lp.single 1 η 1)))]
          _ ≤ ‖WithLp.toLp 2 z‖ := PiLp.norm_mono fun i ↦ by
              change ‖δ * ‖φ i.1 (lp.single 1 η 1)‖‖ ≤ ‖φ i.1 (lp.single 1 η 1) • g i.1‖
              rw [Real.norm_of_nonneg (mul_nonneg hδ.le (norm_nonneg _)), norm_smul, mul_comm δ]
              exact mul_le_mul_of_nonneg_left (hlow i.1) (norm_nonneg _)
          _ ≤ √2 * TauCeti.rademacherMomentKhintchine 1 z := hcot
          _ ≤ √2 * K := mul_le_mul_of_nonneg_left hrad hsqrt2.le
      have hv_eq : v η = ((δ / (√2 * K) : ℝ) : 𝕜) •
          WithLp.toLp 2 (fun i : A ↦ φ i.1 (lp.single 1 η 1)) := by ext i; simp [v]
      rw [hv_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos hc_pos,
        div_mul_eq_mul_div, div_le_one hsqrt2K]
      exact hlp_le
    let u : A → EuclideanSpace 𝕜 A := fun i ↦ EuclideanSpace.single i 1
    have hu_norm (i : A) : ‖u i‖ ≤ 1 := by
      have hsq : ‖u i‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, sum_eq_single i]
        · simp [u]
        · intro j _ hj; simp [u, hj]
        · intro hi; exact (hi (mem_univ i)).elim
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 hsq.le
    have hinner (i : A) (η : γ) :
        ⟪u i, v η⟫_𝕜 = ((δ / (√2 * K) : ℝ) : 𝕜) * φ i.1 (lp.single 1 η 1) := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    have hθ_ex (i : β) : ∃ θ : 𝕜, ‖θ‖ = 1 ∧ θ * φ i w = ‖φ i w‖ := by
      obtain ⟨ω, hω, hmul⟩ := RCLike.exists_norm_eq_mul_self (φ i w)
      exact ⟨ω, hω, hmul.symm⟩
    choose θ hθ_norm hθ_mul using hθ_ex
    have htrunc (F : Finset γ) :
        (δ / (√2 * K)) * ‖∑ i ∈ A, (θ i * φ i w) * ∑ η ∈ F, g i η * φ i (lp.single 1 η 1)‖ ≤
          16 * (K * ‖w‖) := by
      let M : Matrix A F 𝕜 := Matrix.of fun i η ↦ θ i.1 * φ i.1 w * g i.1 η.1
      have hM_bound : ∀ (s : A → 𝕜) (r : F → 𝕜), (∀ i, ‖s i‖ ≤ 1) → (∀ j, ‖r j‖ ≤ 1) →
          ‖∑ i : A, ∑ j : F, M i j * s i * r j‖ ≤ K * ‖w‖ := by
        intro s r hs hr
        let t : β → 𝕜 := fun i ↦ if hi : i ∈ A then s ⟨i, hi⟩ * θ i else 0
        have ht : ∀ i ∈ A, ‖t i‖ ≤ 1 := fun i hi ↦ by
          simp only [t, hi, ↓reduceDIte, norm_mul, hθ_norm i, mul_one]; exact hs ⟨i, hi⟩
        let y : ℓ^1(γ, 𝕜) := ∑ i ∈ A, t i • φ i w • g i
        have hy_apply (η : F) : ∑ i : A, M i η * s i * r η = r η * y η.1 := by
          have hy_coord : y η.1 = ∑ i ∈ A, t i * φ i w * g i η.1 := by
            rw [← lp.evalCLM_apply (𝕜 := 𝕜) η.1 y, map_sum]
            exact sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_assoc]
          rw [hy_coord, mul_sum, ← Finset.sum_attach A (fun i ↦ r η * (t i * φ i w * g i η.1))]
          exact sum_congr rfl fun i _ ↦ by simp only [M, Matrix.of_apply, t, i.2, ↓reduceDIte]; ring
        calc ‖∑ i : A, ∑ j : F, M i j * s i * r j‖
            = ‖∑ j : F, r j * y j.1‖ := by rw [sum_comm]; simp_rw [hy_apply]
          _ ≤ ∑ j : F, ‖r j * y j.1‖ := norm_sum_le _ _
          _ ≤ ∑ j : F, ‖y j.1‖ := sum_le_sum fun j _ ↦ by
              rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hr j)
          _ = ∑ η ∈ F, ‖y η‖ := Finset.sum_attach F (fun η ↦ ‖y η‖)
          _ ≤ ‖y‖ := by simpa using lp.sum_rpow_le_norm_rpow one_pos y F
          _ ≤ K * ‖w‖ := hmult A t ht w
      have hG := Matrix.norm_sum_sum_mul_inner_le_sixteen_mul M hM_bound hu_norm
        (fun j ↦ hv_norm j.1)
      have hlhs : ‖∑ i : A, ∑ j : F, M i j * ⟪u i, v j.1⟫_𝕜‖ =
          (δ / (√2 * K)) * ‖∑ i ∈ A, (θ i * φ i w) * ∑ η ∈ F, g i η * φ i (lp.single 1 η 1)‖ := by
        have hsum1 : ∑ i : A, ∑ j : F, M i j * ⟪u i, v j.1⟫_𝕜 =
            ((δ / (√2 * K) : ℝ) : 𝕜) *
              ∑ i ∈ A, (θ i * φ i w) * ∑ η ∈ F, g i η * φ i (lp.single 1 η 1) := by
          rw [mul_sum, ← Finset.sum_attach A]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [mul_left_comm, mul_sum, ← Finset.sum_attach F, mul_sum]
          exact sum_congr rfl fun j _ ↦ by rw [hinner i j.1]; simp only [M, Matrix.of_apply]; ring
        rw [hsum1, norm_mul, RCLike.norm_ofReal, abs_of_pos hc_pos]
      rwa [hlhs] at hG
    have htend : Tendsto
        (fun F : Finset γ ↦
          (δ / (√2 * K)) * ‖∑ i ∈ A, (θ i * φ i w) * ∑ η ∈ F, g i η * φ i (lp.single 1 η 1)‖)
        atTop (𝓝 ((δ / (√2 * K)) * ‖∑ i ∈ A, (θ i * φ i w) * (1 : 𝕜)‖)) := by
      refine Tendsto.const_mul _ (Continuous.tendsto continuous_norm _ |>.comp ?_)
      refine tendsto_finsetSum A fun i _ ↦ Tendsto.const_mul _ ?_
      have hsingle : HasSum (fun η : γ ↦ g i η • lp.single (E := fun _ : γ ↦ 𝕜) 1 η 1) (g i) := by
        simpa [← lp.single_smul, smul_eq_mul, mul_one] using
          lp.hasSum_single ENNReal.one_ne_top (g i)
      have hφ_sum := hsingle.mapL (φ i)
      rw [hdiag i] at hφ_sum
      have hφ_sum' : HasSum (fun η : γ ↦ g i η * φ i (lp.single 1 η 1)) 1 := by
        simpa only [map_smul, smul_eq_mul] using hφ_sum
      exact hφ_sum'
    have hlim := le_of_tendsto htend (Eventually.of_forall htrunc)
    have hsum_norm : ‖∑ i ∈ A, (θ i * φ i w) * (1 : 𝕜)‖ = ∑ i ∈ A, ‖φ i w‖ := by
      simp_rw [mul_one, hθ_mul]
      rw [← RCLike.ofReal_sum, RCLike.norm_ofReal,
        abs_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]
    rw [hsum_norm] at hlim
    calc ∑ i ∈ A, ‖φ i w‖
        = (√2 * K / δ) * ((δ / (√2 * K)) * ∑ i ∈ A, ‖φ i w‖) := by
          field_simp [hδ.ne', hsqrt2K.ne']
      _ ≤ (√2 * K / δ) * (16 * (K * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hlim (div_nonneg hsqrt2K.le hδ.le)
      _ = (16 * √2 * K ^ 2 / δ) * ‖w‖ := by ring

end lp

/-! ### Section 3: Edelstein–Wojtaszczyk splitting for `ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)` -/

section EdelsteinWojtaszczyk

private lemma sum_units_mul_eq_ite {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] (i j : ι) :
    (∑ ε : ι → ℤˣ, ((ε i : ℤ) : 𝕜) * ((ε j : ℤ) : 𝕜)) =
      if i = j then (Fintype.card (ι → ℤˣ) : 𝕜) else 0 := by
  have hR := TauCeti.expect_units_apply_mul_apply i j
  rw [Fintype.expect_eq_sum_div_card] at hR
  have hcard_pos : (0 : ℝ) < (Fintype.card (ι → ℤˣ) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι → ℤˣ)
  rw [div_eq_iff hcard_pos.ne'] at hR
  have hcast := congrArg (algebraMap ℝ 𝕜) hR
  simp only [map_sum, map_mul, map_intCast, map_natCast] at hcast
  split_ifs at hcast ⊢ <;> simpa using hcast

private lemma sum_units_coord_op_eq {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (T : X →L[𝕜] X) (F : Finset ℕ) (a : ℕ → 𝕜) (n : F) :
    (∑ ε : F → ℤˣ,
      ((ε n : ℤ) : 𝕜) * b.coord n.1 (T (∑ m ∈ F.attach, ((ε m : ℤ) : 𝕜) • a m.1 • b m.1))) =
      (Fintype.card (F → ℤˣ) : 𝕜) * (a n.1 * b.coord n.1 (T (b n.1))) := by
  classical
  have hexp (ε : F → ℤˣ) :
      ((ε n : ℤ) : 𝕜) * b.coord n.1 (T (∑ m ∈ F.attach, ((ε m : ℤ) : 𝕜) • a m.1 • b m.1)) =
        ∑ m ∈ F.attach,
          (((ε n : ℤ) : 𝕜) * ((ε m : ℤ) : 𝕜)) * (a m.1 * b.coord n.1 (T (b m.1))) := by
    simp only [map_sum, map_smul, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]
  rw [sum_comm]
  have hinner : ∑ m ∈ F.attach, ∑ ε : F → ℤˣ,
      (((ε n : ℤ) : 𝕜) * ((ε m : ℤ) : 𝕜)) * (a m.1 * b.coord n.1 (T (b m.1))) =
      ∑ m ∈ F.attach, (if n = m then (Fintype.card (F → ℤˣ) : 𝕜) else 0) *
        (a m.1 * b.coord n.1 (T (b m.1))) :=
    sum_congr rfl fun m _ ↦ by rw [← sum_mul, sum_units_mul_eq_ite n m]
  rw [hinner, sum_eq_single n]
  · simp
  · intro m _ hmn; simp [Ne.symm hmn]
  · intro hn'; exact (hn' (mem_attach F n)).elim

private lemma norm_sum_smul_single_lp_one {𝕜 : Type*} [RCLike 𝕜] (F : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ n ∈ F, a n • lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (1 : 𝕜)‖ = ∑ n ∈ F, ‖a n‖ := by
  classical
  let s : ℓ^1(ℕ, 𝕜) := ∑ n ∈ F, a n • lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (1 : 𝕜)
  have hs_apply (k : ℕ) : s k = if k ∈ F then a k else 0 := by
    rw [← lp.evalCLM_apply (𝕜 := 𝕜) k s, map_sum]
    simp only [lp.evalCLM_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq]
  refine le_antisymm ?_ ?_
  · calc ‖s‖ ≤ ∑ n ∈ F, ‖a n • lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (1 : 𝕜)‖ := norm_sum_le _ _
      _ = ∑ n ∈ F, ‖a n‖ := sum_congr rfl fun n _ ↦ by
          rw [norm_smul, lp.norm_single one_pos, norm_one, mul_one]
  · have h := lp.sum_rpow_le_norm_rpow one_pos s F
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    exact (sum_congr rfl fun n hn ↦ by rw [hs_apply n, ite_eq_left hn]).le.trans h

private lemma sum_smul_single_zeroAtInfty_apply {𝕜 : Type*} [RCLike 𝕜] (F : Finset ℕ)
    (a : ℕ → 𝕜) (k : ℕ) :
    (∑ n ∈ F, a n • ZeroAtInftyContinuousMap.single n (1 : 𝕜)) k = if k ∈ F then a k else 0 := by
  classical
  rw [← ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := 𝕜) k, map_sum]
  simp only [ZeroAtInftyContinuousMap.evalCLM_apply, FunLike.coe_smul, Pi.smul_apply,
    ZeroAtInftyContinuousMap.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq]

private lemma norm_sum_smul_single_zeroAtInfty_le {𝕜 : Type*} [RCLike 𝕜] (F : Finset ℕ)
    (a : ℕ → 𝕜) {M : ℝ} (hM : 0 ≤ M) (ha : ∀ n ∈ F, ‖a n‖ ≤ M) :
    ‖∑ n ∈ F, a n • ZeroAtInftyContinuousMap.single n (1 : 𝕜)‖ ≤ M := by
  refine (ZeroAtInftyContinuousMap.norm_le hM).2 fun k ↦ ?_
  rw [sum_smul_single_zeroAtInfty_apply]
  split_ifs with hk
  · exact ha k hk
  · simpa using hM

private lemma norm_le_norm_sum_smul_single_zeroAtInfty {𝕜 : Type*} [RCLike 𝕜] (F : Finset ℕ)
    (a : ℕ → 𝕜) {n : ℕ} (hn : n ∈ F) :
    ‖a n‖ ≤ ‖∑ m ∈ F, a m • ZeroAtInftyContinuousMap.single m (1 : 𝕜)‖ := by
  have h := ZeroAtInftyContinuousMap.norm_coe_le_norm
    (∑ m ∈ F, a m • ZeroAtInftyContinuousMap.single m (1 : 𝕜)) n
  rwa [sum_smul_single_zeroAtInfty_apply, ite_eq_left hn] at h

private lemma coord_proj_sum {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (F : Finset ℕ) (a : ℕ → 𝕜) (n : ℕ) :
    b.coord n (∑ m ∈ F, a m • b m) = if n ∈ F then a n else 0 := by
  classical
  rw [map_sum]
  simp only [map_smul, b.ortho, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq]

private lemma proj_subset_sum {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) {G F : Finset ℕ} (hGF : G ⊆ F) (a : ℕ → 𝕜) :
    b.proj G (∑ m ∈ F, a m • b m) = ∑ m ∈ G, a m • b m := by
  rw [GeneralSchauderBasis.proj_apply]
  exact sum_congr rfl fun n hn ↦ by rw [coord_proj_sum, ite_eq_left (hGF hn)]

private lemma norm_coord_le_nnnormProjBound_of_isNormalized {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {b : UnconditionalSchauderBasis ℕ 𝕜 X} (hb : b.IsNormalized) (n : ℕ) :
    ‖b.coord n‖ ≤ b.nnNormProjBound := by
  have h := b.norm_coord_mul_norm_le_nnnormProjBound n
  rwa [GeneralSchauderBasis.isNormalized_iff.mp hb n, mul_one] at h

private lemma one_le_nnnormProjBound {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    (1 : ℝ) ≤ b.nnNormProjBound :=
  (b.one_le_norm_coord_mul_norm 0).trans (b.norm_coord_mul_norm_le_nnnormProjBound 0)

private lemma lpOne_prod_zeroAtInfty_l1_lower {𝕜 : Type*} [RCLike 𝕜]
    {b : UnconditionalSchauderBasis ℕ 𝕜 (ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜))} (hb : b.IsNormalized) :
    let I₁ := ContinuousLinearMap.inl 𝕜 ℓ^1(ℕ, 𝕜) C₀(ℕ, 𝕜)
    let P₁ := ContinuousLinearMap.fst 𝕜 ℓ^1(ℕ, 𝕜) C₀(ℕ, 𝕜)
    let A : Set ℕ := {n | (1 / 2 : ℝ) ≤ RCLike.re (b.coord n (I₁ (P₁ (b n))))}
    ∃ C_A > (0 : ℝ), ∀ (F : Finset ℕ) (a : ℕ → 𝕜), (∀ n ∈ F, n ∈ A) →
      ∑ n ∈ F, ‖a n‖ ≤ C_A * ‖∑ n ∈ F, a n • b n‖ := by
  classical
  intro I₁ P₁ A
  set Kb : ℝ := (b.nnNormProjBound : ℝ)
  have hKb_pos : 0 < Kb := zero_lt_one.trans_le (one_le_nnnormProjBound b)
  let d : ℕ → 𝕜 := fun n ↦ b.coord n (I₁ (P₁ (b n)))
  have hd_ge (i : A) : (1 / 2 : ℝ) ≤ ‖d i.1‖ :=
    i.2.trans ((le_abs_self _).trans (RCLike.abs_re_le_norm (d i.1)))
  have hd_ne (i : A) : d i.1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hd_ge i))
  let g : A → ℓ^1(ℕ, 𝕜) := fun i ↦ (d i.1)⁻¹ • P₁ (b i.1)
  let φ : A → StrongDual 𝕜 ℓ^1(ℕ, 𝕜) := fun i ↦ (b.coord i.1).comp I₁
  have hdiag (i : A) : φ i (g i) = 1 := by
    change b.coord i.1 (I₁ ((d i.1)⁻¹ • P₁ (b i.1))) = 1
    rw [map_smul, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ (hd_ne i)
  have hφ_norm (i : A) : ‖φ i‖ ≤ Kb := by
    refine (φ i).opNorm_le_bound hKb_pos.le fun w ↦ ?_
    have hci := norm_coord_le_nnnormProjBound_of_isNormalized hb i.1
    calc ‖b.coord i.1 (I₁ w)‖ ≤ ‖b.coord i.1‖ * ‖I₁ w‖ := (b.coord i.1).le_opNorm _
      _ = ‖b.coord i.1‖ * ‖w‖ := by simp [I₁, Prod.norm_def]
      _ ≤ Kb * ‖w‖ := mul_le_mul_of_nonneg_right hci (norm_nonneg w)
  have hlow (i : A) : Kb⁻¹ ≤ ‖g i‖ := by
    rw [inv_le_iff_one_le_mul₀' hKb_pos]
    calc (1 : ℝ) = ‖φ i (g i)‖ := by rw [hdiag i, norm_one]
      _ ≤ ‖φ i‖ * ‖g i‖ := (φ i).le_opNorm _
      _ ≤ Kb * ‖g i‖ := mul_le_mul_of_nonneg_right (hφ_norm i) (norm_nonneg _)
  have hmult : ∀ (S : Finset A) (t : A → 𝕜), (∀ i ∈ S, ‖t i‖ ≤ 1) → ∀ w : ℓ^1(ℕ, 𝕜),
      ‖∑ i ∈ S, t i • φ i w • g i‖ ≤ (8 * Kb) * ‖w‖ := by
    intro S t ht w
    let F' : Finset ℕ := S.image Subtype.val
    let s : ℕ → 𝕜 := fun n ↦ if hn : n ∈ A then
      (if ⟨n, hn⟩ ∈ S then t ⟨n, hn⟩ * (d n)⁻¹ else 0) else 0
    have hs : ∀ n ∈ F', ‖s n‖ ≤ 2 := fun n hn ↦ by
      obtain ⟨i, hiS, rfl⟩ := mem_image.mp hn
      simp only [s, i.2, hiS, ↓reduceDIte, ↓reduceIte, norm_mul, norm_inv]
      have hinv : ‖d i.1‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (norm_pos_iff.mpr (hd_ne i)) two_pos]; norm_num; exact hd_ge i
      exact (mul_le_mul (ht i hiS) hinv (inv_nonneg.mpr (norm_nonneg _)) zero_le_one).trans_eq
        (one_mul 2)
    have hsum_eq : ∑ i ∈ S, t i • φ i w • g i =
        P₁ (∑ n ∈ F', s n • b.coord n (I₁ w) • b n) := by
      rw [map_sum, sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      refine sum_congr rfl fun i hi ↦ ?_
      simp only [s, i.2, hi, ↓reduceDIte, ↓reduceIte, map_smul, g, φ,
        ContinuousLinearMap.comp_apply]
      rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
    rw [hsum_eq]
    have hnormI₁ : ‖I₁ w‖ = ‖w‖ := by simp [I₁, Prod.norm_def]
    calc ‖P₁ (∑ n ∈ F', s n • b.coord n (I₁ w) • b n)‖
        ≤ ‖∑ n ∈ F', s n • b.coord n (I₁ w) • b n‖ := norm_fst_le _
      _ ≤ 4 * 2 * Kb * ‖I₁ w‖ :=
          b.norm_sum_smul_coord_smul_le b.norm_proj_le_nnNormProjBound F' zero_le_two hs (I₁ w)
      _ = 8 * Kb * ‖w‖ := by rw [hnormI₁]; ring
  set C₁ : ℝ := 16 * √2 * (8 * Kb) ^ 2 / Kb⁻¹
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨8 * C₁ * Kb, by positivity, fun F a hFA ↦ ?_⟩
  let x : ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜) := ∑ n ∈ F, a n • b n
  let xε : (F → ℤˣ) → (ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)) := fun ε ↦
    ∑ m ∈ F.attach, ((ε m : ℤ) : 𝕜) • a m.1 • b m.1
  have hxε_norm (ε : F → ℤˣ) : ‖P₁ (xε ε)‖ ≤ 4 * Kb * ‖x‖ := by
    let t : ℕ → 𝕜 := fun m ↦ if hm : m ∈ F then ((ε ⟨m, hm⟩ : ℤ) : 𝕜) else 0
    have ht : ∀ m ∈ F, ‖t m‖ ≤ 1 := fun m hm ↦ by
      rcases Int.units_eq_one_or (ε ⟨m, hm⟩) with h | h <;> simp [t, hm, h]
    have hxε_eq : xε ε = ∑ m ∈ F, t m • b.coord m x • b m := by
      rw [← Finset.sum_attach F (fun m ↦ t m • b.coord m x • b m)]
      exact sum_congr rfl fun m _ ↦ by
        simp only [t, m.2, ↓reduceDIte, x, coord_proj_sum, ↓reduceIte]
    calc ‖P₁ (xε ε)‖ ≤ ‖xε ε‖ := norm_fst_le _
      _ ≤ 4 * 1 * Kb * ‖x‖ := by
          rw [hxε_eq]
          exact b.norm_sum_smul_coord_smul_le b.norm_proj_le_nnNormProjBound F zero_le_one ht x
      _ = 4 * Kb * ‖x‖ := by ring
  let FA : Finset A := F.attach.map
    ⟨fun m ↦ ⟨m.1, hFA m.1 m.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hsum_eps (ε : F → ℤˣ) :
      ∑ n ∈ F, ‖b.coord n (I₁ (P₁ (xε ε)))‖ ≤ 4 * C₁ * Kb * ‖x‖ := by
    have hgroth := lp.sum_norm_apply_le_of_diagonal_lp_one hdiag (inv_pos.mpr hKb_pos) hlow
      (by positivity) hmult FA (P₁ (xε ε))
    have hrew : ∑ i ∈ FA, ‖φ i (P₁ (xε ε))‖ = ∑ n ∈ F, ‖b.coord n (I₁ (P₁ (xε ε)))‖ := by
      rw [sum_map, ← Finset.sum_attach F (fun n ↦ ‖b.coord n (I₁ (P₁ (xε ε)))‖)]; rfl
    rw [hrew] at hgroth
    exact (hgroth.trans (mul_le_mul_of_nonneg_left (hxε_norm ε) hC₁_pos.le)).trans_eq (by ring)
  have hcard_pos : (0 : ℝ) < (Fintype.card (F → ℤˣ) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F → ℤˣ)
  have hterm (n : F) :
      (Fintype.card (F → ℤˣ) : ℝ) * ((1 / 2 : ℝ) * ‖a n.1‖) ≤
        ∑ ε : F → ℤˣ, ‖b.coord n.1 (I₁ (P₁ (xε ε)))‖ := by
    have havg := sum_units_coord_op_eq b (I₁.comp P₁) F a n
    have hnorm_avg : (Fintype.card (F → ℤˣ) : ℝ) * ((1 / 2 : ℝ) * ‖a n.1‖) ≤
        ‖∑ ε : F → ℤˣ, ((ε n : ℤ) : 𝕜) * b.coord n.1 (I₁ (P₁ (xε ε)))‖ := by
      change _ ≤ ‖∑ ε : F → ℤˣ, ((ε n : ℤ) : 𝕜) * b.coord n.1 ((I₁.comp P₁) (xε ε))‖
      rw [havg, norm_mul, norm_mul, RCLike.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ hcard_pos.le
      rw [mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hd_ge ⟨n.1, hFA n.1 n.2⟩) (norm_nonneg _)
    refine hnorm_avg.trans ((norm_sum_le _ _).trans_eq (sum_congr rfl fun ε _ ↦ ?_))
    rw [norm_mul]
    rcases Int.units_eq_one_or (ε n) with h | h <;> simp [h]
  have htot : (Fintype.card (F → ℤˣ) : ℝ) * ((1 / 2 : ℝ) * ∑ n ∈ F, ‖a n‖) ≤
      (Fintype.card (F → ℤˣ) : ℝ) * (4 * C₁ * Kb * ‖x‖) := by
    calc (Fintype.card (F → ℤˣ) : ℝ) * ((1 / 2 : ℝ) * ∑ n ∈ F, ‖a n‖)
        = ∑ n ∈ F.attach, (Fintype.card (F → ℤˣ) : ℝ) * ((1 / 2 : ℝ) * ‖a n.1‖) := by
          rw [mul_sum, mul_sum, ← Finset.sum_attach F]
      _ ≤ ∑ n ∈ F.attach, ∑ ε : F → ℤˣ, ‖b.coord n.1 (I₁ (P₁ (xε ε)))‖ :=
          sum_le_sum fun n _ ↦ hterm n
      _ = ∑ ε : F → ℤˣ, ∑ n ∈ F, ‖b.coord n (I₁ (P₁ (xε ε)))‖ := by
          rw [sum_comm]
          exact sum_congr rfl fun ε _ ↦ Finset.sum_attach F fun n ↦ ‖b.coord n (I₁ (P₁ (xε ε)))‖
      _ ≤ ∑ _ε : F → ℤˣ, (4 * C₁ * Kb * ‖x‖) := sum_le_sum fun ε _ ↦ hsum_eps ε
      _ = (Fintype.card (F → ℤˣ) : ℝ) * (4 * C₁ * Kb * ‖x‖) := by simp
  linarith [le_of_mul_le_mul_left htot hcard_pos]

private lemma lpOne_prod_zeroAtInfty_snd_c0_bound {𝕜 : Type*} [RCLike 𝕜]
    {b : UnconditionalSchauderBasis ℕ 𝕜 (ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜))} (hb : b.IsNormalized) :
    let I₁ := ContinuousLinearMap.inl 𝕜 ℓ^1(ℕ, 𝕜) C₀(ℕ, 𝕜)
    let P₁ := ContinuousLinearMap.fst 𝕜 ℓ^1(ℕ, 𝕜) C₀(ℕ, 𝕜)
    let P₂ := ContinuousLinearMap.snd 𝕜 ℓ^1(ℕ, 𝕜) C₀(ℕ, 𝕜)
    let B : Set ℕ := ({n | (1 / 2 : ℝ) ≤ RCLike.re (b.coord n (I₁ (P₁ (b n))))})ᶜ
    ∃ C₂ > (0 : ℝ), ∀ (F : Finset ℕ) (c : ℕ → 𝕜) (M : ℝ), (∀ n ∈ F, n ∈ B) → 0 ≤ M →
      (∀ n ∈ F, ‖c n‖ ≤ M) → ‖∑ n ∈ F, c n • P₂ (b n)‖ ≤ C₂ * M := by
  classical
  intro I₁ P₁ P₂ B
  let I₂ := ContinuousLinearMap.inr 𝕜 ℓ^1(ℕ, 𝕜) C₀(ℕ, 𝕜)
  set Kb : ℝ := (b.nnNormProjBound : ℝ)
  have hKb_pos : 0 < Kb := zero_lt_one.trans_le (one_le_nnnormProjBound b)
  let e : ℕ → 𝕜 := fun n ↦ b.coord n (I₂ (P₂ (b n)))
  have he_ge (i : B) : (1 / 2 : ℝ) ≤ ‖e i.1‖ := by
    have hsplit : I₁ (P₁ (b i.1)) + I₂ (P₂ (b i.1)) = b i.1 := by ext <;> simp [I₁, P₁, I₂, P₂]
    have hsum1 : b.coord i.1 (I₁ (P₁ (b i.1))) + e i.1 = 1 := by
      rw [← map_add, hsplit]; simp [b.ortho]
    have hre : RCLike.re (b.coord i.1 (I₁ (P₁ (b i.1)))) + RCLike.re (e i.1) = 1 := by
      simpa using congrArg RCLike.re hsum1
    have hlt : RCLike.re (b.coord i.1 (I₁ (P₁ (b i.1)))) < 1 / 2 := not_le.mp i.2
    exact (by linarith : (1 / 2 : ℝ) ≤ RCLike.re (e i.1)).trans
      ((le_abs_self _).trans (RCLike.abs_re_le_norm (e i.1)))
  have he_ne (i : B) : e i.1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (he_ge i))
  let D := ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ
  let g : B → ℓ^1(ℕ, 𝕜) := fun i ↦ (e i.1)⁻¹ • D.symm ((b.coord i.1).comp I₂)
  let φ : B → StrongDual 𝕜 ℓ^1(ℕ, 𝕜) := fun i ↦
    (ContinuousLinearMap.apply 𝕜 𝕜 (P₂ (b i.1))).comp
      D.toContinuousLinearEquiv.toContinuousLinearMap
  have hdiag (i : B) : φ i (g i) = 1 := by
    change D ((e i.1)⁻¹ • D.symm ((b.coord i.1).comp I₂)) (P₂ (b i.1)) = 1
    rw [map_smul, D.apply_symm_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    exact inv_mul_cancel₀ (he_ne i)
  have hlow (i : B) : (1 : ℝ) ≤ ‖g i‖ := by
    have hφ1 : ‖φ i‖ ≤ 1 := by
      refine (φ i).opNorm_le_bound zero_le_one fun w ↦ ?_
      change ‖D w (P₂ (b i.1))‖ ≤ 1 * ‖w‖
      calc ‖D w (P₂ (b i.1))‖ ≤ ‖D w‖ * ‖P₂ (b i.1)‖ := (D w).le_opNorm _
        _ = ‖w‖ * ‖P₂ (b i.1)‖ := by rw [D.norm_map]
        _ ≤ ‖w‖ * ‖b i.1‖ := mul_le_mul_of_nonneg_left (norm_snd_le _) (norm_nonneg _)
        _ = 1 * ‖w‖ := by rw [GeneralSchauderBasis.isNormalized_iff.mp hb i.1]; ring
    calc (1 : ℝ) = ‖φ i (g i)‖ := by rw [hdiag i, norm_one]
      _ ≤ ‖φ i‖ * ‖g i‖ := (φ i).le_opNorm _
      _ ≤ 1 * ‖g i‖ := mul_le_mul_of_nonneg_right hφ1 (norm_nonneg _)
      _ = ‖g i‖ := one_mul _
  have hmult : ∀ (S : Finset B) (t : B → 𝕜), (∀ i ∈ S, ‖t i‖ ≤ 1) → ∀ w : ℓ^1(ℕ, 𝕜),
      ‖∑ i ∈ S, t i • φ i w • g i‖ ≤ (8 * Kb) * ‖w‖ := by
    intro S t ht w
    rw [← D.norm_map]
    refine (D (∑ i ∈ S, t i • φ i w • g i)).opNorm_le_bound (by positivity) fun f ↦ ?_
    let F' : Finset ℕ := S.image Subtype.val
    let s : ℕ → 𝕜 := fun n ↦ if hn : n ∈ B then
      (if ⟨n, hn⟩ ∈ S then t ⟨n, hn⟩ * (e n)⁻¹ else 0) else 0
    have hs : ∀ n ∈ F', ‖s n‖ ≤ 2 := fun n hn ↦ by
      obtain ⟨i, hiS, rfl⟩ := mem_image.mp hn
      simp only [s, i.2, hiS, ↓reduceDIte, ↓reduceIte, norm_mul, norm_inv]
      have hinv : ‖e i.1‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (norm_pos_iff.mpr (he_ne i)) two_pos]; norm_num; exact he_ge i
      exact (mul_le_mul (ht i hiS) hinv (inv_nonneg.mpr (norm_nonneg _)) zero_le_one).trans_eq
        (one_mul 2)
    have heval : D (∑ i ∈ S, t i • φ i w • g i) f =
        D w (P₂ (∑ n ∈ F', s n • b.coord n (I₂ f) • b n)) := by
      have hlhs : D (∑ i ∈ S, t i • φ i w • g i) f =
          ∑ i ∈ S, t i * D w (P₂ (b i.1)) * ((e i.1)⁻¹ * b.coord i.1 (I₂ f)) := by
        change D.toLinearEquiv (∑ i ∈ S, t i • φ i w • g i) f = _
        rw [map_sum D.toLinearEquiv, FunLike.coe_sum, Finset.sum_apply]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, map_smul]
        change (t i • (D w (P₂ (b i.1)) • D ((e i.1)⁻¹ • D.symm ((b.coord i.1).comp I₂)))) f = _
        rw [map_smul, D.apply_symm_apply]
        simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]; ring
      have hrhs : D w (P₂ (∑ n ∈ F', s n • b.coord n (I₂ f) • b n)) =
          ∑ i ∈ S, t i * D w (P₂ (b i.1)) * ((e i.1)⁻¹ * b.coord i.1 (I₂ f)) := by
        rw [map_sum, map_sum, sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
        refine sum_congr rfl fun i hi ↦ ?_
        simp only [s, i.2, hi, ↓reduceDIte, ↓reduceIte, map_smul, smul_eq_mul]; ring
      exact hlhs.trans hrhs.symm
    rw [heval]
    have hnormI₂ : ‖I₂ f‖ = ‖f‖ := by simp [I₂, Prod.norm_def]
    calc ‖D w (P₂ (∑ n ∈ F', s n • b.coord n (I₂ f) • b n))‖
        ≤ ‖D w‖ * ‖P₂ (∑ n ∈ F', s n • b.coord n (I₂ f) • b n)‖ := (D w).le_opNorm _
      _ ≤ ‖w‖ * ‖∑ n ∈ F', s n • b.coord n (I₂ f) • b n‖ := by
          rw [D.norm_map]; exact mul_le_mul_of_nonneg_left (norm_snd_le _) (norm_nonneg _)
      _ ≤ ‖w‖ * (4 * 2 * Kb * ‖I₂ f‖) := mul_le_mul_of_nonneg_left
          (b.norm_sum_smul_coord_smul_le b.norm_proj_le_nnNormProjBound F' zero_le_two hs (I₂ f))
          (norm_nonneg _)
      _ = 8 * Kb * ‖w‖ * ‖f‖ := by rw [hnormI₂]; ring
  set C₂ : ℝ := 16 * √2 * (8 * Kb) ^ 2
  refine ⟨C₂, by positivity, fun F c M hFB hM hc ↦ ?_⟩
  refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun η ↦ ?_
  let FB : Finset B := F.attach.map
    ⟨fun m ↦ ⟨m.1, hFB m.1 m.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hgroth := lp.sum_norm_apply_le_of_diagonal_lp_one hdiag one_pos hlow (by positivity) hmult
    FB (lp.single 1 η 1)
  have hφ_single (i : B) : φ i (lp.single 1 η 1) = P₂ (b i.1) η := by
    change D (lp.single 1 η 1) (P₂ (b i.1)) = P₂ (b i.1) η
    rw [ZeroAtInftyContinuousMap.dualEquiv_apply, tsum_eq_single η]
    · simp
    · intro ω hω; simp [lp.single_apply, hω]
  have hsum_pt : ∑ n ∈ F, ‖P₂ (b n) η‖ ≤ C₂ := by
    simp_rw [hφ_single, lp.norm_single one_pos, norm_one, mul_one, div_one] at hgroth
    have hrew : ∑ i ∈ FB, ‖P₂ (b i.1) η‖ = ∑ n ∈ F, ‖P₂ (b n) η‖ := by
      rw [sum_map, ← Finset.sum_attach F (fun n ↦ ‖P₂ (b n) η‖)]; rfl
    exact hrew ▸ hgroth
  rw [ZeroAtInftyContinuousMap.coe_sum]
  calc ‖(∑ n ∈ F, ⇑(c n • P₂ (b n))) η‖
      = ‖∑ n ∈ F, c n * P₂ (b n) η‖ := by simp [Finset.sum_apply, smul_eq_mul]
    _ ≤ ∑ n ∈ F, ‖c n * P₂ (b n) η‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ F, M * ‖P₂ (b n) η‖ := sum_le_sum fun n hn ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc n hn) (norm_nonneg _)
    _ = M * ∑ n ∈ F, ‖P₂ (b n) η‖ := (mul_sum F _ M).symm
    _ ≤ M * C₂ := mul_le_mul_of_nonneg_left hsum_pt hM
    _ = C₂ * M := mul_comm _ _

private lemma lpOne_prod_zeroAtInfty_c0_upper {𝕜 : Type*} [RCLike 𝕜]
    {b : UnconditionalSchauderBasis ℕ 𝕜 (ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜))} (hb : b.IsNormalized) :
    let I₁ := ContinuousLinearMap.inl 𝕜 ℓ^1(ℕ, 𝕜) C₀(ℕ, 𝕜)
    let P₁ := ContinuousLinearMap.fst 𝕜 ℓ^1(ℕ, 𝕜) C₀(ℕ, 𝕜)
    let B : Set ℕ := ({n | (1 / 2 : ℝ) ≤ RCLike.re (b.coord n (I₁ (P₁ (b n))))})ᶜ
    ∃ C_B > (0 : ℝ), ∀ (F : Finset ℕ) (a : ℕ → 𝕜) (M : ℝ), (∀ n ∈ F, n ∈ B) →
      0 ≤ M → (∀ n ∈ F, ‖a n‖ ≤ M) → ‖∑ n ∈ F, a n • b n‖ ≤ C_B * M := by
  classical
  intro I₁ P₁ B
  let I₂ := ContinuousLinearMap.inr 𝕜 ℓ^1(ℕ, 𝕜) C₀(ℕ, 𝕜)
  let P₂ := ContinuousLinearMap.snd 𝕜 ℓ^1(ℕ, 𝕜) C₀(ℕ, 𝕜)
  set Kb : ℝ := (b.nnNormProjBound : ℝ)
  have hKb_pos : 0 < Kb := zero_lt_one.trans_le (one_le_nnnormProjBound b)
  let e : ℕ → 𝕜 := fun n ↦ b.coord n (I₂ (P₂ (b n)))
  have he_ge (n : ℕ) (hn : n ∈ B) : (1 / 2 : ℝ) ≤ ‖e n‖ := by
    have hsplit : I₁ (P₁ (b n)) + I₂ (P₂ (b n)) = b n := by ext <;> simp [I₁, P₁, I₂, P₂]
    have hsum1 : b.coord n (I₁ (P₁ (b n))) + e n = 1 := by
      rw [← map_add, hsplit]; simp [b.ortho]
    have hre : RCLike.re (b.coord n (I₁ (P₁ (b n)))) + RCLike.re (e n) = 1 := by
      simpa using congrArg RCLike.re hsum1
    have hlt : RCLike.re (b.coord n (I₁ (P₁ (b n)))) < 1 / 2 := not_le.mp hn
    exact (by linarith : (1 / 2 : ℝ) ≤ RCLike.re (e n)).trans
      ((le_abs_self _).trans (RCLike.abs_re_le_norm (e n)))
  have he_ne (n : ℕ) (hn : n ∈ B) : e n ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (he_ge n hn))
  obtain ⟨C₂, hC₂_pos, hP₂_bound⟩ := lpOne_prod_zeroAtInfty_snd_c0_bound hb
  refine ⟨32 * Kb ^ 2 * C₂, by positivity, fun F a M hFB hM ha ↦ ?_⟩
  let xε : (F → ℤˣ) → (ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)) := fun ε ↦
    ∑ m ∈ F.attach, ((ε m : ℤ) : 𝕜) • a m.1 • b m.1
  have hyε_norm (ε : F → ℤˣ) : ‖P₂ (xε ε)‖ ≤ C₂ * M := by
    let c : ℕ → 𝕜 := fun m ↦ if hm : m ∈ F then ((ε ⟨m, hm⟩ : ℤ) : 𝕜) * a m else 0
    have hc : ∀ m ∈ F, ‖c m‖ ≤ M := fun m hm ↦ by
      simp only [c, hm, ↓reduceDIte, norm_mul]
      rcases Int.units_eq_one_or (ε ⟨m, hm⟩) with h | h <;> simpa [h] using ha m hm
    have hy_eq : P₂ (xε ε) = ∑ m ∈ F, c m • P₂ (b m) := by
      rw [map_sum, ← Finset.sum_attach F (fun m ↦ c m • P₂ (b m))]
      exact sum_congr rfl fun m _ ↦ by
        simp only [c, m.2, ↓reduceDIte, map_smul, smul_smul]
    rw [hy_eq]; exact hP₂_bound F c M hFB hM hc
  let vε : (F → ℤˣ) → (ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)) := fun ε ↦
    ∑ n ∈ F.attach, ((ε n : ℤ) : 𝕜) • b.coord n.1 (I₂ (P₂ (xε ε))) • b n.1
  have hvε_norm (ε : F → ℤˣ) : ‖vε ε‖ ≤ 4 * Kb * C₂ * M := by
    let t : ℕ → 𝕜 := fun n ↦ if hn : n ∈ F then ((ε ⟨n, hn⟩ : ℤ) : 𝕜) else 0
    have ht : ∀ n ∈ F, ‖t n‖ ≤ 1 := fun n hn ↦ by
      rcases Int.units_eq_one_or (ε ⟨n, hn⟩) with h | h <;> simp [t, hn, h]
    have hv_eq : vε ε = ∑ n ∈ F, t n • b.coord n (I₂ (P₂ (xε ε))) • b n := by
      rw [← Finset.sum_attach F (fun n ↦ t n • b.coord n (I₂ (P₂ (xε ε))) • b n)]
      exact sum_congr rfl fun n _ ↦ by simp [t, n.2]
    have hnormI₂ : ‖I₂ (P₂ (xε ε))‖ = ‖P₂ (xε ε)‖ := by simp [I₂, Prod.norm_def]
    calc ‖vε ε‖ ≤ 4 * 1 * Kb * ‖I₂ (P₂ (xε ε))‖ := by
          rw [hv_eq]
          exact b.norm_sum_smul_coord_smul_le b.norm_proj_le_nnNormProjBound F zero_le_one ht _
      _ = 4 * Kb * ‖P₂ (xε ε)‖ := by rw [hnormI₂]; ring
      _ ≤ 4 * Kb * (C₂ * M) := mul_le_mul_of_nonneg_left (hyε_norm ε) (by positivity)
      _ = 4 * Kb * C₂ * M := by ring
  let u : ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜) := ∑ n ∈ F, (a n * e n) • b n
  have hsum_vε : ∑ ε : F → ℤˣ, vε ε = (Fintype.card (F → ℤˣ) : 𝕜) • u := by
    have hrew : ∑ ε : F → ℤˣ, vε ε =
        ∑ n ∈ F.attach,
          (∑ ε : F → ℤˣ, ((ε n : ℤ) : 𝕜) * b.coord n.1 (I₂ (P₂ (xε ε)))) • b n.1 := by
      simp only [vε]; rw [sum_comm]
      exact sum_congr rfl fun n _ ↦ by
        rw [sum_smul]; exact sum_congr rfl fun ε _ ↦ smul_smul _ _ _
    rw [hrew, smul_sum, ← Finset.sum_attach F]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [smul_smul]; congr 1
    exact sum_units_coord_op_eq b (I₂.comp P₂) F a n
  have hu_norm : ‖u‖ ≤ 4 * Kb * C₂ * M := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (F → ℤˣ) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := F → ℤˣ)
    refine le_of_mul_le_mul_left ?_ hcard_pos
    calc (Fintype.card (F → ℤˣ) : ℝ) * ‖u‖
        = ‖(Fintype.card (F → ℤˣ) : 𝕜) • u‖ := by rw [norm_smul, RCLike.norm_natCast]
      _ = ‖∑ ε : F → ℤˣ, vε ε‖ := by rw [hsum_vε]
      _ ≤ ∑ ε : F → ℤˣ, ‖vε ε‖ := norm_sum_le _ _
      _ ≤ ∑ _ε : F → ℤˣ, (4 * Kb * C₂ * M) := sum_le_sum fun ε _ ↦ hvε_norm ε
      _ = (Fintype.card (F → ℤˣ) : ℝ) * (4 * Kb * C₂ * M) := by simp
  let s : ℕ → 𝕜 := fun n ↦ if n ∈ F then (e n)⁻¹ else 0
  have hs : ∀ n ∈ F, ‖s n‖ ≤ 2 := fun n hn ↦ by
    simp only [s, hn, ↓reduceIte, norm_inv]
    rw [inv_le_comm₀ (norm_pos_iff.mpr (he_ne n (hFB n hn))) two_pos]; norm_num
    exact he_ge n (hFB n hn)
  have hrew_sum : ∑ n ∈ F, a n • b n = ∑ n ∈ F, s n • b.coord n u • b n :=
    sum_congr rfl fun n hn ↦ by
      simp only [s, hn, ↓reduceIte, u, coord_proj_sum, smul_smul]
      congr 1; rw [mul_left_comm, inv_mul_cancel₀ (he_ne n (hFB n hn)), mul_one]
  rw [hrew_sum]
  calc ‖∑ n ∈ F, s n • b.coord n u • b n‖
      ≤ 4 * 2 * Kb * ‖u‖ :=
        b.norm_sum_smul_coord_smul_le b.norm_proj_le_nnNormProjBound F zero_le_two hs u
    _ ≤ 4 * 2 * Kb * (4 * Kb * C₂ * M) := mul_le_mul_of_nonneg_left hu_norm (by positivity)
    _ = 32 * Kb ^ 2 * C₂ * M := by ring

private lemma not_hasUniqueUnconditionalBasis_lp_one_prod_zeroAtInfty (𝕜 : Type*) [RCLike 𝕜] :
    ¬ HasUniqueUnconditionalBasis ℕ 𝕜 (ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)) := fun h ↦
  ZeroAtInftyContinuousMap.not_hasUniqueUnconditionalBasis_prod_lp_one
    ((hasUniqueUnconditionalBasis_congr (ContinuousLinearEquiv.prodComm 𝕜 ℓ^1(ℕ, 𝕜) C₀(ℕ, 𝕜))).mp
      h)

private lemma lpOne_prod_zeroAtInfty_infinite_A {𝕜 : Type*} [RCLike 𝕜]
    {b : UnconditionalSchauderBasis ℕ 𝕜 (ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜))} (hb : b.IsNormalized)
    {A : Set ℕ} {C_B : ℝ} (hCB_pos : 0 < C_B)
    (hCB : ∀ (F : Finset ℕ) (a : ℕ → 𝕜) (M : ℝ), (∀ n ∈ F, n ∈ Aᶜ) → 0 ≤ M →
      (∀ n ∈ F, ‖a n‖ ≤ M) → ‖∑ n ∈ F, a n • b n‖ ≤ C_B * M) : A.Infinite := by
  classical
  intro hAfin
  set Kb : ℝ := (b.nnNormProjBound : ℝ)
  have hKb_pos : 0 < Kb := zero_lt_one.trans_le (one_le_nnnormProjBound b)
  let F₀ : Finset ℕ := hAfin.toFinset
  let u₀ : UnconditionalSchauderBasis ℕ 𝕜 C₀(ℕ, 𝕜) := ZeroAtInftyContinuousMap.unconditionalBasis
  have hequiv : b.IsEquivalent u₀ := by
    rw [b.isEquivalent_iff_exists_norm_sum_bounds u₀]
    refine ⟨((F₀.card : ℝ) + C_B)⁻¹, inv_pos.mpr (by positivity), Kb, hKb_pos, fun F a ↦ ?_⟩
    set M : ℝ := ‖∑ n ∈ F, a n • u₀ n‖
    have hM_eq : M = ‖∑ n ∈ F, a n • ZeroAtInftyContinuousMap.single n (1 : 𝕜)‖ := by simp [M, u₀]
    have hFA_sub : F.filter (· ∈ A) ⊆ F₀ := fun n hn ↦
      hAfin.mem_toFinset.mpr (mem_filter.mp hn).2
    have hx_split : ∑ n ∈ F, a n • b n =
        (∑ n ∈ F.filter (· ∈ A), a n • b n) + ∑ n ∈ F.filter (· ∉ A), a n • b n :=
      (sum_filter_add_sum_filter_not F (· ∈ A) (fun n ↦ a n • b n)).symm
    constructor
    · rw [inv_mul_le_iff₀ (by positivity)]
      have h1 : ‖∑ n ∈ F.filter (· ∈ A), a n • b n‖ ≤ (F₀.card : ℝ) * M :=
        calc ‖∑ n ∈ F.filter (· ∈ A), a n • b n‖
            ≤ ∑ n ∈ F.filter (· ∈ A), ‖a n • b n‖ := norm_sum_le _ _
          _ = ∑ n ∈ F.filter (· ∈ A), ‖a n‖ := sum_congr rfl fun n _ ↦ by
              rw [norm_smul, GeneralSchauderBasis.isNormalized_iff.mp hb n, mul_one]
          _ ≤ ∑ _n ∈ F.filter (· ∈ A), M := sum_le_sum fun n hn ↦ by
              rw [hM_eq]; exact norm_le_norm_sum_smul_single_zeroAtInfty F a (mem_filter.mp hn).1
          _ = ((F.filter (· ∈ A)).card : ℝ) * M := by simp
          _ ≤ (F₀.card : ℝ) * M := mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (card_le_card hFA_sub)) (norm_nonneg _)
      have h2 : ‖∑ n ∈ F.filter (· ∉ A), a n • b n‖ ≤ C_B * M :=
        hCB (F.filter (· ∉ A)) a M (fun n hn ↦ (mem_filter.mp hn).2) (norm_nonneg _)
          fun n hn ↦ by
            rw [hM_eq]; exact norm_le_norm_sum_smul_single_zeroAtInfty F a (mem_filter.mp hn).1
      rw [hx_split]
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    · rw [hM_eq]
      refine norm_sum_smul_single_zeroAtInfty_le F a (by positivity) fun n hn ↦ ?_
      calc ‖a n‖ = ‖b.coord n (∑ m ∈ F, a m • b m)‖ := by rw [coord_proj_sum, ite_eq_left hn]
        _ ≤ ‖b.coord n‖ * ‖∑ m ∈ F, a m • b m‖ := (b.coord n).le_opNorm _
        _ ≤ Kb * ‖∑ m ∈ F, a m • b m‖ := mul_le_mul_of_nonneg_right
            (norm_coord_le_nnnormProjBound_of_isNormalized hb n) (norm_nonneg _)
  have huniq :=
    ZeroAtInftyContinuousMap.hasUniqueUnconditionalBasis_of_continuousLinearEquiv hequiv.equiv.symm
  exact not_hasUniqueUnconditionalBasis_lp_one_prod_zeroAtInfty 𝕜 huniq

private lemma lpOne_prod_zeroAtInfty_infinite_B {𝕜 : Type*} [RCLike 𝕜]
    {b : UnconditionalSchauderBasis ℕ 𝕜 (ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜))} (hb : b.IsNormalized)
    {A : Set ℕ} {C_A : ℝ} (hCA_pos : 0 < C_A)
    (hCA : ∀ (F : Finset ℕ) (a : ℕ → 𝕜), (∀ n ∈ F, n ∈ A) →
      ∑ n ∈ F, ‖a n‖ ≤ C_A * ‖∑ n ∈ F, a n • b n‖) : Aᶜ.Infinite := by
  classical
  intro hBfin
  set Kb : ℝ := (b.nnNormProjBound : ℝ)
  have hKb_pos : 0 < Kb := zero_lt_one.trans_le (one_le_nnnormProjBound b)
  let F₀ : Finset ℕ := hBfin.toFinset
  let u₁ : UnconditionalSchauderBasis ℕ 𝕜 ℓ^1(ℕ, 𝕜) := lp.unconditionalBasis ENNReal.one_ne_top
  have hequiv : b.IsEquivalent u₁ := by
    rw [b.isEquivalent_iff_exists_norm_sum_bounds u₁]
    refine ⟨1, one_pos, (C_A + (F₀.card : ℝ)) * Kb, by positivity, fun F a ↦ ?_⟩
    have hS_eq : ‖∑ n ∈ F, a n • u₁ n‖ = ∑ n ∈ F, ‖a n‖ := by
      simpa [u₁] using norm_sum_smul_single_lp_one F a
    rw [hS_eq]
    constructor
    · rw [one_mul]
      calc ‖∑ n ∈ F, a n • b n‖ ≤ ∑ n ∈ F, ‖a n • b n‖ := norm_sum_le _ _
        _ = ∑ n ∈ F, ‖a n‖ := sum_congr rfl fun n _ ↦ by
            rw [norm_smul, GeneralSchauderBasis.isNormalized_iff.mp hb n, mul_one]
    · rw [← sum_filter_add_sum_filter_not F (· ∈ A) (fun n ↦ ‖a n‖)]
      have hA_part : ∑ n ∈ F.filter (· ∈ A), ‖a n‖ ≤ C_A * Kb * ‖∑ n ∈ F, a n • b n‖ := by
        have h1 := hCA (F.filter (· ∈ A)) a fun n hn ↦ (mem_filter.mp hn).2
        have h2 : ‖∑ n ∈ F.filter (· ∈ A), a n • b n‖ ≤ Kb * ‖∑ n ∈ F, a n • b n‖ := by
          rw [← proj_subset_sum b (filter_subset (· ∈ A) F) a]
          exact (b.proj (F.filter (· ∈ A))).le_of_opNorm_le (b.norm_proj_le_nnNormProjBound _) _
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 hCA_pos.le).trans_eq (by ring))
      have hB_part : ∑ n ∈ F.filter (· ∉ A), ‖a n‖ ≤
          (F₀.card : ℝ) * Kb * ‖∑ n ∈ F, a n • b n‖ := by
        have hFB_sub : F.filter (· ∉ A) ⊆ F₀ := fun n hn ↦
          hBfin.mem_toFinset.mpr (mem_filter.mp hn).2
        calc ∑ n ∈ F.filter (· ∉ A), ‖a n‖
            ≤ ∑ _n ∈ F.filter (· ∉ A), (Kb * ‖∑ m ∈ F, a m • b m‖) :=
              sum_le_sum fun n hn ↦ by
                calc ‖a n‖ = ‖b.coord n (∑ m ∈ F, a m • b m)‖ := by
                      rw [coord_proj_sum, ite_eq_left (mem_filter.mp hn).1]
                  _ ≤ ‖b.coord n‖ * ‖∑ m ∈ F, a m • b m‖ := (b.coord n).le_opNorm _
                  _ ≤ Kb * ‖∑ m ∈ F, a m • b m‖ := mul_le_mul_of_nonneg_right
                      (norm_coord_le_nnnormProjBound_of_isNormalized hb n) (norm_nonneg _)
          _ = ((F.filter (· ∉ A)).card : ℝ) * (Kb * ‖∑ m ∈ F, a m • b m‖) := by simp
          _ ≤ (F₀.card : ℝ) * (Kb * ‖∑ m ∈ F, a m • b m‖) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hFB_sub)) (by positivity)
          _ = (F₀.card : ℝ) * Kb * ‖∑ m ∈ F, a m • b m‖ := by ring
      exact (add_le_add hA_part hB_part).trans_eq (by ring)
  exact not_hasUniqueUnconditionalBasis_lp_one_prod_zeroAtInfty 𝕜
    (lp.hasUniqueUnconditionalBasis_of_continuousLinearEquiv_one hequiv.equiv.symm)

namespace NormedSpace

/-- **Edelstein–Wojtaszczyk splitting theorem for `ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)`.** Over `ℝ` or `ℂ`, every
normalized `ℕ`-indexed unconditional Schauder basis of `ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)` is permutatively
equivalent to the interleaving of normalized unconditional Schauder bases of `ℓ^1(ℕ, 𝕜)` and
`C₀(ℕ, 𝕜)`. -/
theorem isPairSplittingUnconditionalBases_lp_one_zeroAtInfty (𝕜 : Type*) [RCLike 𝕜] :
    IsPairSplittingUnconditionalBases 𝕜 ℓ^1(ℕ, 𝕜) C₀(ℕ, 𝕜) := by
  classical
  intro b hb
  let I₁ := ContinuousLinearMap.inl 𝕜 ℓ^1(ℕ, 𝕜) C₀(ℕ, 𝕜)
  let P₁ := ContinuousLinearMap.fst 𝕜 ℓ^1(ℕ, 𝕜) C₀(ℕ, 𝕜)
  let A : Set ℕ := {n | (1 / 2 : ℝ) ≤ RCLike.re (b.coord n (I₁ (P₁ (b n))))}
  let B : Set ℕ := Aᶜ
  set Kb : ℝ := (b.nnNormProjBound : ℝ)
  have hKb_pos : 0 < Kb := zero_lt_one.trans_le (one_le_nnnormProjBound b)
  obtain ⟨C_A, hCA_pos, hCA⟩ := lpOne_prod_zeroAtInfty_l1_lower hb
  obtain ⟨C_B, hCB_pos, hCB⟩ := lpOne_prod_zeroAtInfty_c0_upper hb
  have : Infinite A := (lpOne_prod_zeroAtInfty_infinite_A hb hCB_pos hCB).to_subtype
  have : Infinite B := (lpOne_prod_zeroAtInfty_infinite_B hb hCA_pos hCA).to_subtype
  let eA : ℕ ≃ A := (nonempty_equiv_of_countable (α := ℕ) (β := A)).some
  let eB : ℕ ≃ B := (nonempty_equiv_of_countable (α := ℕ) (β := B)).some
  let σ : ℕ ≃ ℕ :=
    Equiv.natSumNatEquivNat.symm.trans ((eA.sumCongr eB).trans (Equiv.Set.sumCompl A))
  let u₁ : UnconditionalSchauderBasis ℕ 𝕜 ℓ^1(ℕ, 𝕜) := lp.unconditionalBasis ENNReal.one_ne_top
  let u₀ : UnconditionalSchauderBasis ℕ 𝕜 C₀(ℕ, 𝕜) := ZeroAtInftyContinuousMap.unconditionalBasis
  let u : UnconditionalSchauderBasis ℕ 𝕜 (ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)) := u₁.interleave u₀
  refine ⟨u₁, u₀, lp.isNormalized_unconditionalBasis ENNReal.one_ne_top,
    ZeroAtInftyContinuousMap.isNormalized_unconditionalBasis,
    (UnconditionalSchauderBasis.isPermutativelyEquivalent_def b u).mpr ⟨σ.symm, ?_⟩⟩
  rw [(b.reindex σ.symm).isEquivalent_iff_exists_norm_sum_bounds u]
  refine ⟨(1 + C_B)⁻¹, inv_pos.mpr (by positivity), max (C_A * Kb) Kb, by positivity, fun F a ↦ ?_⟩
  let Fe : Finset ℕ := F.filter (fun m ↦ m % 2 = 0)
  let Fo : Finset ℕ := F.filter (fun m ↦ m % 2 = 1)
  have hFo_eq : F.filter (fun m ↦ ¬ m % 2 = 0) = Fo := filter_congr fun _ _ ↦ by omega
  have hσ_even (m : ℕ) (hm : m % 2 = 0) : σ m ∈ A := by
    rw [show m = 2 * (m / 2) by omega]
    have h1 : σ (2 * (m / 2)) = (eA (m / 2)).1 := by simp [σ]; rfl
    rw [h1]; exact (eA (m / 2)).2
  have hσ_odd (m : ℕ) (hm : m % 2 = 1) : σ m ∈ B := by
    rw [show m = 2 * (m / 2) + 1 by omega]
    have h1 : σ (2 * (m / 2) + 1) = (eB (m / 2)).1 := by simp [σ]; rfl
    rw [h1]; exact (eB (m / 2)).2
  have hcoe (m : ℕ) : (b.reindex σ.symm) m = b (σ m) := by simp
  simp_rw [hcoe]
  let Te : Finset ℕ := Fe.image (fun m ↦ m / 2)
  let To : Finset ℕ := Fo.image (fun m ↦ m / 2)
  have hinj_e : Set.InjOn (fun m : ℕ ↦ m / 2) Fe := fun x hx y hy hxy ↦ by
    have := (mem_filter.mp (Finset.mem_coe.mp hx)).2
    have := (mem_filter.mp (Finset.mem_coe.mp hy)).2
    dsimp only at hxy; omega
  have hinj_o : Set.InjOn (fun m : ℕ ↦ m / 2) Fo := fun x hx y hy hxy ↦ by
    have := (mem_filter.mp (Finset.mem_coe.mp hx)).2
    have := (mem_filter.mp (Finset.mem_coe.mp hy)).2
    dsimp only at hxy; omega
  have hy_fst : (∑ m ∈ F, a m • u m).1 =
      ∑ k ∈ Te, a (2 * k) • lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k (1 : 𝕜) := by
    rw [Prod.fst_sum, ← sum_filter_add_sum_filter_not F (fun m ↦ m % 2 = 0), hFo_eq]
    have hodd0 : ∑ m ∈ Fo, (a m • u m).1 = 0 := sum_eq_zero fun m hm ↦ by
      have := (mem_filter.mp hm).2; rw [show m = 2 * (m / 2) + 1 by omega]; simp [u]
    rw [hodd0, add_zero, sum_image hinj_e]
    refine sum_congr rfl fun m hm ↦ ?_
    have := (mem_filter.mp hm).2; conv_lhs => rw [show m = 2 * (m / 2) by omega]
    simp [u, u₁]
  have hy_snd : (∑ m ∈ F, a m • u m).2 =
      ∑ k ∈ To, a (2 * k + 1) • ZeroAtInftyContinuousMap.single k (1 : 𝕜) := by
    rw [Prod.snd_sum, ← sum_filter_add_sum_filter_not F (fun m ↦ m % 2 = 0), hFo_eq]
    have heven0 : ∑ m ∈ Fe, (a m • u m).2 = 0 := sum_eq_zero fun m hm ↦ by
      have := (mem_filter.mp hm).2; rw [show m = 2 * (m / 2) by omega]; simp [u]
    rw [heven0, zero_add, sum_image hinj_o]
    refine sum_congr rfl fun m hm ↦ ?_
    have := (mem_filter.mp hm).2; conv_lhs => rw [show m = 2 * (m / 2) + 1 by omega]
    simp [u, u₀]
  have hy_fst_norm : ‖(∑ m ∈ F, a m • u m).1‖ = ∑ m ∈ Fe, ‖a m‖ := by
    rw [hy_fst, norm_sum_smul_single_lp_one, sum_image hinj_e]
    exact sum_congr rfl fun m hm ↦ by
      have := (mem_filter.mp hm).2; rw [show 2 * (m / 2) = m by omega]
  have hx_split : ∑ m ∈ F, a m • b (σ m) =
      (∑ m ∈ Fe, a m • b (σ m)) + ∑ m ∈ Fo, a m • b (σ m) := by
    rw [← sum_filter_add_sum_filter_not F (fun m ↦ m % 2 = 0), hFo_eq]
  have hsum_img (S : Finset ℕ) : ∑ m ∈ S, a m • b (σ m) =
      ∑ n ∈ S.image σ, a (σ.symm n) • b n := by
    rw [sum_image (fun _ _ _ _ h ↦ σ.injective h)]; exact sum_congr rfl fun _ _ ↦ by simp
  constructor
  · rw [inv_mul_le_iff₀ (by positivity)]
    have he_bound : ‖∑ m ∈ Fe, a m • b (σ m)‖ ≤ ‖∑ m ∈ F, a m • u m‖ := by
      calc ‖∑ m ∈ Fe, a m • b (σ m)‖ ≤ ∑ m ∈ Fe, ‖a m • b (σ m)‖ := norm_sum_le _ _
        _ = ∑ m ∈ Fe, ‖a m‖ := sum_congr rfl fun m _ ↦ by
            rw [norm_smul, GeneralSchauderBasis.isNormalized_iff.mp hb (σ m), mul_one]
        _ = ‖(∑ m ∈ F, a m • u m).1‖ := hy_fst_norm.symm
        _ ≤ ‖∑ m ∈ F, a m • u m‖ := norm_fst_le _
    have ho_bound : ‖∑ m ∈ Fo, a m • b (σ m)‖ ≤ C_B * ‖∑ m ∈ F, a m • u m‖ := by
      rw [hsum_img Fo]
      refine (hCB (Fo.image σ) (fun n ↦ a (σ.symm n)) ‖(∑ m ∈ F, a m • u m).2‖
        (fun n hn ↦ by obtain ⟨m, hm, rfl⟩ := mem_image.mp hn; exact hσ_odd m (mem_filter.mp hm).2)
        (norm_nonneg _) (fun n hn ↦ ?_)).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le _) hCB_pos.le)
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
      rw [σ.symm_apply_apply, hy_snd]
      have := (mem_filter.mp hm).2
      simpa [show 2 * (m / 2) + 1 = m by omega] using
        norm_le_norm_sum_smul_single_zeroAtInfty To (fun k ↦ a (2 * k + 1)) (mem_image_of_mem _ hm)
    rw [hx_split]
    exact (norm_add_le _ _).trans ((add_le_add he_bound ho_bound).trans_eq (by ring))
  · rw [Prod.norm_def, max_le_iff]
    constructor
    · rw [hy_fst_norm]
      have h1 : ∑ m ∈ Fe, ‖a m‖ ≤ C_A * ‖∑ m ∈ Fe, a m • b (σ m)‖ := by
        have h_img := hCA (Fe.image σ) (fun n ↦ a (σ.symm n)) fun n hn ↦ by
          obtain ⟨m, hm, rfl⟩ := mem_image.mp hn; exact hσ_even m (mem_filter.mp hm).2
        rw [sum_image (fun _ _ _ _ h ↦ σ.injective h), ← hsum_img Fe] at h_img
        simpa using h_img
      have h2 : ‖∑ m ∈ Fe, a m • b (σ m)‖ ≤ Kb * ‖∑ m ∈ F, a m • b (σ m)‖ := by
        rw [hsum_img Fe, hsum_img F, ← proj_subset_sum b (image_subset_image (filter_subset _ F))]
        exact (b.proj (Fe.image σ)).le_of_opNorm_le (b.norm_proj_le_nnNormProjBound _) _
      calc ∑ m ∈ Fe, ‖a m‖ ≤ C_A * (Kb * ‖∑ m ∈ F, a m • b (σ m)‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hCA_pos.le)
        _ = (C_A * Kb) * ‖∑ m ∈ F, a m • b (σ m)‖ := by ring
        _ ≤ max (C_A * Kb) Kb * ‖∑ m ∈ F, a m • b (σ m)‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · rw [hy_snd]
      refine (norm_sum_smul_single_zeroAtInfty_le To (fun k ↦ a (2 * k + 1)) (by positivity)
        fun k hk ↦ ?_).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
      have := (mem_filter.mp hm).2
      rw [show 2 * (m / 2) + 1 = m by omega, hsum_img F]
      have hmem : σ m ∈ F.image σ := mem_image_of_mem σ (mem_filter.mp hm).1
      calc ‖a m‖ = ‖b.coord (σ m) (∑ n ∈ F.image σ, a (σ.symm n) • b n)‖ := by
            rw [coord_proj_sum, ite_eq_left hmem, σ.symm_apply_apply]
        _ ≤ ‖b.coord (σ m)‖ * ‖∑ n ∈ F.image σ, a (σ.symm n) • b n‖ := (b.coord (σ m)).le_opNorm _
        _ ≤ Kb * ‖∑ n ∈ F.image σ, a (σ.symm n) • b n‖ := mul_le_mul_of_nonneg_right
            (norm_coord_le_nnnormProjBound_of_isNormalized hb (σ m)) (norm_nonneg _)

/-- **Edelstein–Wojtaszczyk splitting theorem for `C₀(ℕ, 𝕜) × ℓ^1(ℕ, 𝕜)`.** Over `ℝ` or `ℂ`, the
pair `(C₀(ℕ, 𝕜), ℓ^1(ℕ, 𝕜))` splits unconditional Schauder bases. -/
theorem isPairSplittingUnconditionalBases_zeroAtInfty_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    IsPairSplittingUnconditionalBases 𝕜 C₀(ℕ, 𝕜) ℓ^1(ℕ, 𝕜) :=
  (isPairSplittingUnconditionalBases_lp_one_zeroAtInfty 𝕜).symm

/-- **Edelstein–Wojtaszczyk permutative uniqueness for `ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)`.** Over `ℝ` or `ℂ`,
`ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)` has a permutatively unique normalized unconditional basis. -/
theorem hasPermutativelyUniqueUnconditionalBasis_lp_one_prod_zeroAtInfty (𝕜 : Type*) [RCLike 𝕜] :
    HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)) :=
  IsPairSplittingUnconditionalBases.hasPermutativelyUniqueUnconditionalBasis_prod
    (isPairSplittingUnconditionalBases_lp_one_zeroAtInfty 𝕜)
    lp.hasPermutativelyUniqueUnconditionalBasis_one
    ZeroAtInftyContinuousMap.hasPermutativelyUniqueUnconditionalBasis

/-- **Edelstein–Wojtaszczyk permutative uniqueness for `C₀(ℕ, 𝕜) × ℓ^1(ℕ, 𝕜)`.** Over `ℝ` or `ℂ`,
`C₀(ℕ, 𝕜) × ℓ^1(ℕ, 𝕜)` has a permutatively unique normalized unconditional basis. -/
theorem hasPermutativelyUniqueUnconditionalBasis_zeroAtInfty_prod_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (C₀(ℕ, 𝕜) × ℓ^1(ℕ, 𝕜)) :=
  IsPairSplittingUnconditionalBases.hasPermutativelyUniqueUnconditionalBasis_prod
    (isPairSplittingUnconditionalBases_zeroAtInfty_lp_one 𝕜)
    ZeroAtInftyContinuousMap.hasPermutativelyUniqueUnconditionalBasis
    lp.hasPermutativelyUniqueUnconditionalBasis_one

/-- **Edelstein–Wojtaszczyk UTAP rigidity for `ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)`.** Over `ℝ` or `ℂ`,
`ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)` satisfies `HasUTAPQuasiUnconditionalBasis`. -/
theorem hasUTAPQuasiUnconditionalBasis_lp_one_prod_zeroAtInfty (𝕜 : Type*) [RCLike 𝕜] :
    HasUTAPQuasiUnconditionalBasis 𝕜 (ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)) :=
  (isPairSplittingUnconditionalBases_lp_one_zeroAtInfty 𝕜).hasUTAPQuasiUnconditionalBasis_prod
    (lp.hasUTAPQuasiUnconditionalBasis_one 𝕜)
    (ZeroAtInftyContinuousMap.hasUTAPQuasiUnconditionalBasis 𝕜)

/-- **Edelstein–Wojtaszczyk UTAP rigidity for `C₀(ℕ, 𝕜) × ℓ^1(ℕ, 𝕜)`.** Over `ℝ` or `ℂ`,
`C₀(ℕ, 𝕜) × ℓ^1(ℕ, 𝕜)` satisfies `HasUTAPQuasiUnconditionalBasis`. -/
theorem hasUTAPQuasiUnconditionalBasis_zeroAtInfty_prod_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    HasUTAPQuasiUnconditionalBasis 𝕜 (C₀(ℕ, 𝕜) × ℓ^1(ℕ, 𝕜)) :=
  (isPairSplittingUnconditionalBases_zeroAtInfty_lp_one 𝕜).hasUTAPQuasiUnconditionalBasis_prod
    (ZeroAtInftyContinuousMap.hasUTAPQuasiUnconditionalBasis 𝕜)
    (lp.hasUTAPQuasiUnconditionalBasis_one 𝕜)

end NormedSpace

end EdelsteinWojtaszczyk

/-! ### Section 4: Pitt's compactness theorem (`thm:ubr-pitt-c0-l1`) -/

namespace ZeroAtInftyContinuousMap

private def pittCutoffProj (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  ∑ n ∈ Finset.range N, (evalCLM 𝕜 n).smulRight (single n (1 : 𝕜))

private lemma pittCutoffProj_apply {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (f : C₀(ℕ, 𝕜)) (k : ℕ) :
    pittCutoffProj 𝕜 N f k = if k < N then f k else 0 := by
  have heq : pittCutoffProj 𝕜 N f = ∑ n ∈ Finset.range N, f n • single n (1 : 𝕜) := by
    simp [pittCutoffProj]
  rw [heq, sum_smul_single_zeroAtInfty_apply]; simp

private lemma tendsto_pittCutoffProj {𝕜 : Type*} [RCLike 𝕜] (f : C₀(ℕ, 𝕜)) :
    Tendsto (fun N ↦ pittCutoffProj 𝕜 N f) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin : {k : ℕ | ¬ ‖f k‖ < ε / 2}.Finite := by
    have ht := f.tendsto_cofinite.norm
    rw [norm_zero] at ht
    exact eventually_cofinite.mp (ht.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨hfin.toFinset.sup id + 1, fun N hN ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖pittCutoffProj 𝕜 N f - f‖ ≤ ε / 2 := by
    refine (norm_le (half_pos hε).le).2 fun k ↦ ?_
    change ‖pittCutoffProj 𝕜 N f k - f k‖ ≤ ε / 2
    rw [pittCutoffProj_apply]
    by_cases hk : k < N
    · simp [hk, (half_pos hε).le]
    · simp only [hk, ↓reduceIte, zero_sub, norm_neg]
      by_contra! hgt
      have hkle : k ≤ hfin.toFinset.sup id :=
        Finset.le_sup (f := id) (hfin.mem_toFinset.mpr (not_lt.mpr hgt.le))
      omega
  linarith

private lemma isCompactOperator_comp_pittCutoffProj {𝕜 : Type*} [RCLike 𝕜]
    (T : C₀(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)) (N : ℕ) :
    IsCompactOperator (T.comp (pittCutoffProj 𝕜 N) : C₀(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)) := by
  have heq : (T.comp (pittCutoffProj 𝕜 N) : C₀(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)) =
      ∑ n ∈ Finset.range N, ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (T (single n 1))).comp
        (evalCLM 𝕜 n) := by
    ext f j; simp [pittCutoffProj, map_sum, map_smul]
  rw [heq]; clear heq
  induction N with
  | zero => simpa using isCompactOperator_zero (M₁ := C₀(ℕ, 𝕜)) (M₂ := ℓ^1(ℕ, 𝕜))
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hterm : IsCompactOperator
        ((((ContinuousLinearMap.id 𝕜 𝕜).smulRight (T (single N 1))).comp (evalCLM 𝕜 N)) :
          C₀(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)) := by
      rw [ContinuousLinearMap.coe_comp]
      exact (isCompactOperator_of_locallyCompactSpace_dom (evalCLM 𝕜 N)).clm_comp _
    exact ih.add hterm

/-- **Pitt's compactness theorem for `C₀(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)`.** Over `ℝ` or `ℂ`, every
continuous linear operator from `C₀(ℕ, 𝕜)` into `ℓ^1(ℕ, 𝕜)` is a compact operator. -/
theorem isCompactOperator_to_lp_one {𝕜 : Type*} [RCLike 𝕜]
    (T : C₀(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)) : IsCompactOperator T := by
  refine isCompactOperator_of_tendsto (l := atTop) (F := fun N ↦ T.comp (pittCutoffProj 𝕜 N)) ?_
    (Eventually.of_forall (isCompactOperator_comp_pittCutoffProj T))
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hstep : ∀ N : ℕ, ∃ (K : ℕ) (u : C₀(ℕ, 𝕜)),
      N ≤ K ∧ ‖u‖ ≤ 1 ∧ (∀ k, k < N ∨ K ≤ k → u k = 0) ∧ ε / 2 ≤ ‖T u‖ := by
    intro N
    obtain ⟨M, hNM, hdist⟩ := hfreq N
    rw [dist_eq_norm, ← norm_neg, neg_sub] at hdist
    have hnot_le : ¬ ‖T - T.comp (pittCutoffProj 𝕜 M)‖ ≤ (3 / 4 : ℝ) * ε :=
      not_le.mpr (by linarith)
    rw [ContinuousLinearMap.opNorm_le_iff (by positivity)] at hnot_le
    push Not at hnot_le
    obtain ⟨f, hf⟩ := hnot_le
    have hf_pos : 0 < ‖f‖ := by
      by_contra hle
      have hf0 : f = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg f))
      simp [hf0] at hf
    let g : C₀(ℕ, 𝕜) := ((‖f‖ : ℝ) : 𝕜)⁻¹ • f
    have hg_norm : ‖g‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hf_pos, inv_mul_cancel₀ hf_pos.ne']
    let h : C₀(ℕ, 𝕜) := g - pittCutoffProj 𝕜 M g
    have hh_apply (k : ℕ) : h k = if k < M then 0 else g k := by
      change g k - pittCutoffProj 𝕜 M g k = _
      rw [pittCutoffProj_apply]; split_ifs <;> simp
    have hTh : (3 / 4 : ℝ) * ε < ‖T h‖ := by
      have hTeq : T h = (T - T.comp (pittCutoffProj 𝕜 M)) g := by simp [h, map_sub]
      rw [hTeq, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hf_pos,
        inv_mul_eq_div, lt_div_iff₀ hf_pos]
      exact hf
    have htend : Tendsto (fun K ↦ ‖T (pittCutoffProj 𝕜 K h)‖) atTop (𝓝 ‖T h‖) :=
      ((T.continuous.tendsto h).comp (tendsto_pittCutoffProj h)).norm
    have hlt_eps : ε / 2 < ‖T h‖ := lt_trans (by linarith) hTh
    obtain ⟨K, hK_norm, hNK⟩ :=
      ((htend.eventually (lt_mem_nhds hlt_eps)).and (eventually_ge_atTop N)).exists
    refine ⟨K, pittCutoffProj 𝕜 K h, hNK, ?_, ?_, hK_norm.le⟩
    · refine (norm_le zero_le_one).2 fun k ↦ ?_
      rw [pittCutoffProj_apply, hh_apply]
      split_ifs
      · simp
      · exact (norm_coe_le_norm g k).trans_eq hg_norm
      · simp
    · intro k hk
      rw [pittCutoffProj_apply, hh_apply]
      rcases hk with hkN | hKk
      · have hkM : k < M := lt_of_lt_of_le hkN hNM; simp [hkM]
      · simp [not_lt.mpr hKk]
  let cut : ℕ → ℕ := Nat.rec 0 (fun _ N ↦ (hstep N).choose)
  let u : ℕ → C₀(ℕ, 𝕜) := fun j ↦ (hstep (cut j)).choose_spec.choose
  have hcut_mono : Monotone cut := monotone_nat_of_le_succ fun j ↦
    (hstep (cut j)).choose_spec.choose_spec.1
  have hu_norm (j : ℕ) : ‖u j‖ ≤ 1 := (hstep (cut j)).choose_spec.choose_spec.2.1
  have hu_supp (j k : ℕ) (hk : k < cut j ∨ cut (j + 1) ≤ k) : u j k = 0 :=
    (hstep (cut j)).choose_spec.choose_spec.2.2.1 k hk
  have hu_T (j : ℕ) : ε / 2 ≤ ‖T (u j)‖ := (hstep (cut j)).choose_spec.choose_spec.2.2.2
  have hdisj (i j k : ℕ) (hij : i ≠ j) : u i k = 0 ∨ u j k = 0 := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rcases lt_or_ge k (cut j) with hk | hk
      · exact Or.inr (hu_supp j k (Or.inl hk))
      · exact Or.inl (hu_supp i k (Or.inr ((hcut_mono (Nat.succ_le_of_lt hlt)).trans hk)))
    · rcases lt_or_ge k (cut i) with hk | hk
      · exact Or.inl (hu_supp i k (Or.inl hk))
      · exact Or.inr (hu_supp j k (Or.inr ((hcut_mono (Nat.succ_le_of_lt hgt)).trans hk)))
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * ‖T‖ ^ 2 / (ε / 2) ^ 2)
  have hrad : TauCeti.rademacherMomentKhintchine 1 (fun j : Fin m ↦ T (u j.1)) ≤ ‖T‖ := by
    rw [TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one]; simp_rw [Real.rpow_one]
    refine expect_le univ_nonempty fun η _ ↦ ?_
    have hsum_eq : (∑ j : Fin m, η j • T (u j.1)) = T (∑ j : Fin m, η j • u j.1) := by
      rw [map_sum]; exact sum_congr rfl fun _ _ ↦ by simp [Units.smul_def]
    rw [hsum_eq]
    have hcomb : ‖∑ j : Fin m, η j • u j.1‖ ≤ 1 := by
      refine (norm_le zero_le_one).2 fun k ↦ ?_
      rw [← evalCLM_apply (𝕜 := 𝕜) k, map_sum]
      by_cases hex : ∃ j : Fin m, u j.1 k ≠ 0
      · obtain ⟨j₀, hj₀⟩ := hex
        rw [sum_eq_single j₀]
        · simp only [evalCLM_apply, Units.smul_def]
          rcases Int.units_eq_one_or (η j₀) with h | h <;>
            simp [h, (norm_coe_le_norm (u j₀.1) k).trans (hu_norm j₀.1)]
        · intro j _ hjj₀
          have h0 : u j.1 k = 0 :=
            (hdisj j.1 j₀.1 k (Fin.val_ne_of_ne hjj₀)).resolve_right hj₀
          simp [evalCLM_apply, Units.smul_def, h0]
        · intro hnot; exact (hnot (mem_univ j₀)).elim
      · push Not at hex
        have hzero : ∑ j : Fin m, evalCLM 𝕜 k (η j • u j.1) = 0 :=
          sum_eq_zero fun j _ ↦ by simp [evalCLM_apply, Units.smul_def, hex j]
        rw [hzero]; simp
    exact (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hcomb (norm_nonneg T)).trans_eq
      (mul_one ‖T‖))
  have hcot := (TauCeti.norm_toLp_two_le_sqrt_two_mul_rademacherMoment_one_lp_one
    (fun j : Fin m ↦ T (u j.1))).trans (mul_le_mul_of_nonneg_left hrad (Real.sqrt_nonneg 2))
  have hsq : (m : ℝ) * (ε / 2) ^ 2 ≤ 2 * ‖T‖ ^ 2 := by
    have hsq1 : ‖WithLp.toLp 2 (fun j : Fin m ↦ T (u j.1))‖ ^ 2 ≤ (√2 * ‖T‖) ^ 2 :=
      pow_le_pow_left₀ (PiLp.norm_nonneg' _) hcot 2
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt zero_le_two] at hsq1
    have hlow_sum : (m : ℝ) * (ε / 2) ^ 2 ≤ ∑ j : Fin m, ‖T (u j.1)‖ ^ 2 := by
      calc (m : ℝ) * (ε / 2) ^ 2 = ∑ _j : Fin m, (ε / 2) ^ 2 := by simp
        _ ≤ ∑ j : Fin m, ‖T (u j.1)‖ ^ 2 :=
            sum_le_sum fun j _ ↦ pow_le_pow_left₀ (half_pos hε).le (hu_T j.1) 2
    exact hlow_sum.trans hsq1
  have hlt_sq : 2 * ‖T‖ ^ 2 < (m : ℝ) * (ε / 2) ^ 2 := by
    rwa [div_lt_iff₀ (pow_pos (half_pos hε) 2)] at hm
  linarith

end ZeroAtInftyContinuousMap

end
