module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardy
public import PaperLib.Analysis.UnconditionalBasisRigidity.Splitting
public import PaperLib.Analysis.UnconditionalBasisRigidity.Subprojective

import PaperLib.Analysis.UnconditionalBasisRigidity.Hilbert
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySplitting
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscProof
import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Polydisc Hardy Unconditional Basis Rigidity: Bridges, Sharpness, and Canonical Pillars

This module bridges the polydisc analytic Hardy spaces `PolydiscHardy p d` ($H_p(\mathbb{T}^d)$,
$0 < p < \infty$, $d \in \mathbb{N}$) to the quasi-normed unconditional basis and subprojectivity
framework, establishes (under standard Lean axioms) base-case witnesses and sharpness obstructions,
and declares the
two canonical unconditional-basis rigidity megatheorems for $H_p(\mathbb{T}^d)$ ($0 < p < 1$,
$d \ge 1$) together with their standard corollaries:

1. **Under standard Lean axioms, quasi-normed bridges and zero-dimensional isometry**:
   $p$-subadditivity
   (`PolydiscHardy.isPSubadditiveNorm`), sharp $2^{1/p - 1}$-quasi-normed space structure over
   `ℝ`, `ℂ`, and binary products `PolydiscHardy p d × Y`, unit-norm monomial sequences, zero-summand
   UTAP invariance, and the isometric complex topological isomorphism
   `PolydiscHardy.zeroDimContinuousLinearEquivComplex : PolydiscHardy p 0 ≃L[ℂ] ℂ`.
2. **Base-case (under standard Lean axioms) witnesses**: Hilbert Hardy space `TauCeti.HardySpace`
   ($H_2(\mathbb{T})$),
   the zero-dimensional product `PolydiscHardy p 0 × ℓ^2(ℕ, ℂ)` for every $p > 0$,
   `TauCeti.HardySpace × ℓ^2(ℕ, ℂ)`, and `TauCeti.HardySpace × Z` for any subsingleton complex
   normed space `Z`.
3. **Under standard Lean axioms, hypothesis-sharpness counterexamples**: unconditional
   non-existence of quasi-normed
   unconditional bases and failure of UTAP at $d = 0$ over both `ℂ` and `ℝ` (sharpness of
   $1 \le d$), and Cantor non-separability failure of UTAP on
   `PolydiscHardy p d × lp (fun _ : ℕ ↦ ℂ) ∞` paired with `lp.not_isSubprojective_top` (sharpness
   of subprojectivity / UTAP on the Banach summand `Y`).
4. **Canonical megatheorems and `@[megatheorem_corollary]` consequences**:
   - `PolydiscHardy.wojtaszczyk_kalton_hasUTAPQuasiUnconditionalBasis` (Wojtaszczyk 1984/2000,
     Kalton–Lerner–Wojtaszczyk 1990): intrinsic UTAP of $H_p(\mathbb{T}^d)$ for $0 < p < 1$,
     $d \ge 1$ over `ℝ` and `ℂ`.
   - `PolydiscHardy.albiacAnsorenaWojtaszczyk_hasUTAPQuasiUnconditionalBasis_prod`
     (Albiac–Ansorena–Wojtaszczyk 2021): UTAP of $H_p(\mathbb{T}^d) \times Y$ for every
     subprojective Banach space `Y` with UTAP.
   - Standard corollaries for `ℂ`, `ℝ`, complex-to-real restriction, subsingleton summands,
     `ℓ^2(ℕ, 𝕜)`, `ℓ^1(ℕ, 𝕜)`, `C₀(ℕ, 𝕜)`, splitting Banach products `Y₁ × Y₂`,
     `ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜)`, `C₀(ℕ, 𝕜) × ℓ^1(ℕ, 𝕜)`, and `TauCeti.HardySpace`.

## Main declarations

- `PolydiscHardy.isPSubadditiveNorm`, `PolydiscHardy.isQuasiNormedSpace`,
  `PolydiscHardy.isQuasiNormedSpace_complex`, `PolydiscHardy.isQuasiNormedSpace_real`,
  `PolydiscHardy.isQuasiNormedSpace_prod`, `PolydiscHardy.isQuasiNormalizedSeq_monomial`,
  `PolydiscHardy.hasUTAPQuasiUnconditionalBasis_prod_subsingleton_iff`: proved in Lean with standard
  axioms, quasi-normed
  bridges.
- `PolydiscHardy.norm_zero_dim`, `PolydiscHardy.zeroDimContinuousLinearEquivComplex`,
  `PolydiscHardy.hasUTAPQuasiUnconditionalBasis_hardySpace_witness`,
  `PolydiscHardy.hasUTAPQuasiUnconditionalBasis_zero_prod_lp_two`,
  `TauCeti.hasUTAPQuasiUnconditionalBasis_hardySpace_prod_lp_two`,
  `TauCeti.hasUTAPQuasiUnconditionalBasis_hardySpace_prod_subsingleton`: proved in Lean with
  standard axioms, base-case
  witnesses.
- `PolydiscHardy.not_exists_isQuasiUnconditionalBasis_zero`,
  `PolydiscHardy.not_hasUTAPQuasiUnconditionalBasis_zero`,
  `PolydiscHardy.not_hasUTAPQuasiUnconditionalBasis_zero_complex`,
  `PolydiscHardy.not_hasUTAPQuasiUnconditionalBasis_zero_real`,
  `PolydiscHardy.not_hasUTAPQuasiUnconditionalBasis_prod_lp_top`,
  `PolydiscHardy.not_isSubprojective_and_not_hasUTAP_prod_lp_top`: sharpness in Lean with standard
  axioms
  counterexamples.
- `PolydiscHardy.wojtaszczyk_kalton_hasUTAPQuasiUnconditionalBasis`,
  `PolydiscHardy.albiacAnsorenaWojtaszczyk_hasUTAPQuasiUnconditionalBasis_prod`: canonical
  megatheorems.
- `PolydiscHardy.hasUTAPQuasiUnconditionalBasis_complex`,
  `PolydiscHardy.hasUTAPQuasiUnconditionalBasis_real`,
  `PolydiscHardy.exists_isNormalizedQuasiUnconditionalBasis_complex`,
  `PolydiscHardy.exists_isNormalizedQuasiUnconditionalBasis_real`,
  `PolydiscHardy.hasUTAPQuasiUnconditionalBasis_prod_subsingleton`,
  `PolydiscHardy.hasUTAPQuasiUnconditionalBasis_prod_lp_two`,
  `PolydiscHardy.hasUTAPQuasiUnconditionalBasis_prod_lp_one`,
  `PolydiscHardy.hasUTAPQuasiUnconditionalBasis_prod_zeroAtInfty`,
  `PolydiscHardy.hasUTAPQuasiUnconditionalBasis_prod_prod`,
  `PolydiscHardy.hasUTAPQuasiUnconditionalBasis_prod_lp_one_prod_zeroAtInfty`,
  `PolydiscHardy.hasUTAPQuasiUnconditionalBasis_prod_zeroAtInfty_prod_lp_one`,
  `PolydiscHardy.hasUTAPQuasiUnconditionalBasis_prod_hardySpace`: `@[megatheorem_corollary]`
  consequences.
-/

public section

open Filter Finset Set
open scoped ENNReal Topology lp ZeroAtInfty

/-! ### Section 1: Under standard Lean axioms, quasi-normed bridges and zero-dimensional isometry
-/

namespace PolydiscHardy

section QuasiNormBridges

private lemma isBounded_iff_norm_le_of_norm_add_le {p : ℝ} {d : ℕ} [Fact (0 < p)] {K : ℝ}
    (hK : 0 ≤ K) (hadd : ∀ f g : PolydiscHardy p d, ‖f + g‖ ≤ K * (‖f‖ + ‖g‖))
    (s : Set (PolydiscHardy p d)) :
    Bornology.IsBounded s ↔ ∃ R : ℝ, ∀ f ∈ s, ‖f‖ ≤ R := by
  rw [PolydiscHardy.isBounded_iff]
  constructor
  · rintro ⟨C, hC⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
    · exact ⟨0, by simp⟩
    · refine ⟨K * (C + ‖f₀‖), fun f hf ↦ ?_⟩
      have hEq : f = (f - f₀) + f₀ := by abel
      calc
        ‖f‖ = ‖(f - f₀) + f₀‖ := by rw [← hEq]
        _ ≤ K * (‖f - f₀‖ + ‖f₀‖) := hadd (f - f₀) f₀
        _ ≤ K * (C + ‖f₀‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (hC f hf f₀ hf₀) le_rfl) hK
  · rintro ⟨R, hR⟩
    refine ⟨K * (R + R), fun f hf g hg ↦ ?_⟩
    have hEq : f - g = f + (-g) := by abel
    calc
      ‖f - g‖ = ‖f + (-g)‖ := by rw [hEq]
      _ ≤ K * (‖f‖ + ‖-g‖) := hadd f (-g)
      _ = K * (‖f‖ + ‖g‖) := by rw [PolydiscHardy.norm_neg]
      _ ≤ K * (R + R) := mul_le_mul_of_nonneg_left (add_le_add (hR f hf) (hR g hg)) hK

/-- For `0 < p ≤ 1`, the polydisc Hardy space `PolydiscHardy p d` is `p`-subadditive. -/
theorem isPSubadditiveNorm {p : ℝ} (d : ℕ) [Fact (0 < p)] (hp1 : p ≤ 1) :
    NormedSpace.IsPSubadditiveNorm (PolydiscHardy p d) p :=
  (NormedSpace.isPSubadditiveNorm_iff _ _).mpr
    ⟨Fact.out, hp1, PolydiscHardy.norm_nonneg, PolydiscHardy.norm_add_rpow_le hp1⟩

/-- For `0 < p ≤ 1` and `𝕜 ∈ {ℝ, ℂ}` acting via `NormedAlgebra 𝕜 ℂ`, `PolydiscHardy p d` is a
`2 ^ (1 / p - 1)`-quasi-normed space over `𝕜`. -/
theorem isQuasiNormedSpace (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (d : ℕ) [Fact (0 < p)]
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)]
    (hp1 : p ≤ 1) :
    NormedSpace.IsQuasiNormedSpace 𝕜 (PolydiscHardy p d) ((2 : ℝ) ^ (1 / p - 1)) := by
  have hp : 0 < p := Fact.out
  have hK1 : 1 ≤ (2 : ℝ) ^ (1 / p - 1) :=
    Real.one_le_rpow one_le_two (sub_nonneg.mpr ((one_le_div hp).mpr hp1))
  exact (NormedSpace.isQuasiNormedSpace_iff _ _ _).mpr
    ⟨hK1, PolydiscHardy.norm_nonneg, fun _ ↦ PolydiscHardy.norm_eq_zero,
      PolydiscHardy.norm_algebraMap_smul, PolydiscHardy.norm_add_le hp1,
      PolydiscHardy.uniformity_hasBasis,
      isBounded_iff_norm_le_of_norm_add_le (zero_le_one.trans hK1) (PolydiscHardy.norm_add_le hp1)⟩

/-- For `0 < p ≤ 1`, `PolydiscHardy p d` is a `2 ^ (1 / p - 1)`-quasi-normed space over `ℂ`. -/
theorem isQuasiNormedSpace_complex {p : ℝ} (d : ℕ) [Fact (0 < p)] (hp1 : p ≤ 1) :
    NormedSpace.IsQuasiNormedSpace ℂ (PolydiscHardy p d) ((2 : ℝ) ^ (1 / p - 1)) :=
  isQuasiNormedSpace ℂ d hp1

/-- For `0 < p ≤ 1`, `PolydiscHardy p d` is a `2 ^ (1 / p - 1)`-quasi-normed space over `ℝ`. -/
theorem isQuasiNormedSpace_real {p : ℝ} (d : ℕ) [Fact (0 < p)] (hp1 : p ≤ 1) :
    NormedSpace.IsQuasiNormedSpace ℝ (PolydiscHardy p d) ((2 : ℝ) ^ (1 / p - 1)) :=
  isQuasiNormedSpace ℝ d hp1

/-- For `0 < p ≤ 1` and any normed space `Y` over `𝕜 ∈ {ℝ, ℂ}`, the product
`PolydiscHardy p d × Y` with the sup quasi-norm is a `2 ^ (1 / p - 1)`-quasi-normed space. -/
theorem isQuasiNormedSpace_prod (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (d : ℕ) [Fact (0 < p)]
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)]
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (hp1 : p ≤ 1) :
    NormedSpace.IsQuasiNormedSpace 𝕜 (PolydiscHardy p d × Y) ((2 : ℝ) ^ (1 / p - 1)) := by
  have hH := isQuasiNormedSpace 𝕜 d hp1
  simpa only [max_eq_left hH.one_le] using
    hH.prod (NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 Y)

/-- Every sequence of analytic monomials `n ↦ PolydiscHardy.monomial p d (α n)` is normalized. -/
theorem isQuasiNormalizedSeq_monomial {p : ℝ} (d : ℕ) [Fact (0 < p)] (α : ℕ → Fin d → ℕ) :
    NormedSpace.IsQuasiNormalizedSeq (fun n ↦ PolydiscHardy.monomial p d (α n)) :=
  NormedSpace.isQuasiNormalizedSeq_iff.mpr fun n ↦ PolydiscHardy.norm_monomial p d (α n)

/-- For `0 < p ≤ 1` and any subsingleton normed space `Z` over `𝕜 ∈ {ℝ, ℂ}`,
`PolydiscHardy p d × Z` satisfies `HasUTAPQuasiUnconditionalBasis` if and only if
`PolydiscHardy p d` does. -/
theorem hasUTAPQuasiUnconditionalBasis_prod_subsingleton_iff (𝕜 : Type*) [RCLike 𝕜] {p : ℝ}
    (d : ℕ) [Fact (0 < p)] [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)]
    [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)] (Z : Type*) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [Subsingleton Z] (hp1 : p ≤ 1) :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p d × Z) ↔
      NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p d) :=
  NormedSpace.hasUTAPQuasiUnconditionalBasis_prod_subsingleton_iff (isQuasiNormedSpace 𝕜 d hp1)

end QuasiNormBridges

section ZeroDimIsometry

/-- In dimension `d = 0`, the quasi-norm on `PolydiscHardy p 0` coincides with the modulus of the
value at `0 : Fin 0 → ℂ` for every `0 < p`. -/
theorem norm_zero_dim (p : ℝ) [Fact (0 < p)] (f : PolydiscHardy p 0) : ‖f‖ = ‖f 0‖ := by
  have hf : f = f 0 • PolydiscHardy.monomial p 0 0 := by
    simpa only [zeroDimLinearEquivComplex_apply, zeroDimLinearEquivComplex_symm_apply] using
      ((PolydiscHardy.zeroDimLinearEquivComplex p).symm_apply_apply f).symm
  conv_lhs => rw [hf]
  rw [PolydiscHardy.norm_smul, PolydiscHardy.norm_monomial, mul_one]

/-- In dimension `d = 0`, evaluation at `0 : Fin 0 → ℂ` defines an isometric complex topological
linear equivalence `PolydiscHardy p 0 ≃L[ℂ] ℂ` for every `0 < p`. -/
noncomputable def zeroDimContinuousLinearEquivComplex (p : ℝ) [Fact (0 < p)] :
    PolydiscHardy p 0 ≃L[ℂ] ℂ where
  toLinearEquiv := PolydiscHardy.zeroDimLinearEquivComplex p
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro f₀
    rw [ContinuousAt, Filter.HasBasis.tendsto_iff (PolydiscHardy.nhds_hasBasis f₀)
      Metric.nhds_basis_ball]
    intro ε hε
    refine ⟨ε, hε, fun f hf ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖zeroDimLinearEquivComplex p f - zeroDimLinearEquivComplex p f₀‖ < ε
    rw [zeroDimLinearEquivComplex_apply, zeroDimLinearEquivComplex_apply,
      ← PolydiscHardy.sub_apply, ← norm_zero_dim p (f - f₀), PolydiscHardy.norm_sub_rev]
    exact hf
  continuous_invFun := by
    have hinv : (fun c : ℂ ↦ (PolydiscHardy.zeroDimLinearEquivComplex p).symm c) =
        fun c : ℂ ↦ c • PolydiscHardy.monomial p 0 0 :=
      funext fun c ↦ zeroDimLinearEquivComplex_symm_apply p c
    change Continuous (fun c : ℂ ↦ (PolydiscHardy.zeroDimLinearEquivComplex p).symm c)
    rw [hinv]
    exact continuous_id.smul continuous_const

@[simp]
theorem zeroDimContinuousLinearEquivComplex_apply (p : ℝ) [Fact (0 < p)]
    (f : PolydiscHardy p 0) : zeroDimContinuousLinearEquivComplex p f = f 0 :=
  zeroDimLinearEquivComplex_apply p f

@[simp]
theorem zeroDimContinuousLinearEquivComplex_symm_apply (p : ℝ) [Fact (0 < p)] (c : ℂ) :
    (zeroDimContinuousLinearEquivComplex p).symm c = c • PolydiscHardy.monomial p 0 0 :=
  zeroDimLinearEquivComplex_symm_apply p c

/-- `zeroDimContinuousLinearEquivComplex p` preserves norms identically for every `0 < p`. -/
theorem norm_zeroDimContinuousLinearEquivComplex (p : ℝ) [Fact (0 < p)]
    (f : PolydiscHardy p 0) : ‖zeroDimContinuousLinearEquivComplex p f‖ = ‖f‖ := by
  rw [zeroDimContinuousLinearEquivComplex_apply, norm_zero_dim]

private lemma isQuasiNormedSpace_zero_complex (p : ℝ) [Fact (0 < p)] :
    NormedSpace.IsQuasiNormedSpace ℂ (PolydiscHardy p 0) 1 := by
  have hadd : ∀ f g : PolydiscHardy p 0, ‖f + g‖ ≤ 1 * (‖f‖ + ‖g‖) := fun f g ↦ by
    rw [one_mul, norm_zero_dim, norm_zero_dim, norm_zero_dim, PolydiscHardy.add_apply]
    exact _root_.norm_add_le (f 0) (g 0)
  exact (NormedSpace.isQuasiNormedSpace_iff _ _ _).mpr
    ⟨le_rfl, PolydiscHardy.norm_nonneg, fun _ ↦ PolydiscHardy.norm_eq_zero,
      PolydiscHardy.norm_smul, hadd, PolydiscHardy.uniformity_hasBasis,
      isBounded_iff_norm_le_of_norm_add_le zero_le_one hadd⟩

end ZeroDimIsometry

end PolydiscHardy

/-! ### Section 2: Base-case (under standard Lean axioms) witnesses -/

section BaseCaseWitnesses

private lemma hasUTAPQuasiUnconditionalBasis_prod_hilbert {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (b : UnconditionalSchauderBasis ℕ 𝕜 (H₁ × H₂)) :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (H₁ × H₂) := by
  let e : WithLp 2 (H₁ × H₂) ≃L[𝕜] H₁ × H₂ := WithLp.prodContinuousLinearEquiv 2 𝕜 H₁ H₂
  have hL2 : NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (WithLp 2 (H₁ × H₂)) :=
    (NormedSpace.hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique 𝕜 _).mpr
      ⟨⟨b.map e.symm⟩, NormedSpace.hasPermutativelyUniqueUnconditionalBasis_of_hilbert⟩
  exact NormedSpace.hasUTAPQuasiUnconditionalBasis_of_equiv
    (NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 _)
    (NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 _) e hL2

private noncomputable def complexProdLpTwoBasis :
    UnconditionalSchauderBasis ℕ ℂ (ℂ × ℓ^2(ℕ, ℂ)) :=
  let e : UnconditionalSchauderBasis ℕ ℂ ℓ^2(ℕ, ℂ) := lp.unconditionalBasis ENNReal.ofNat_ne_top
  { basis := fun n ↦ match n with
      | 0 => (1, 0)
      | k + 1 => (0, e k)
    coord := fun n ↦ match n with
      | 0 => ContinuousLinearMap.fst ℂ ℂ ℓ^2(ℕ, ℂ)
      | k + 1 => (e.coord k).comp (ContinuousLinearMap.snd ℂ ℂ ℓ^2(ℕ, ℂ))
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
      have hz : z - (z.1, (0 : ℓ^2(ℕ, ℂ))) = (0, z.2) := by ext <;> simp
      simpa [Finset.sum_range_one, Prod.smul_mk, hz] using
        (hasSum_zero (α := ℂ)).prodMk (e.expansion z.2) }

namespace PolydiscHardy

/-- **standard Lean axioms Hilbert Hardy base-case witness (`p = 2, d = 1`)**: the classical
boundary Hardy
Hilbert space `TauCeti.HardySpace` ($H_2(\mathbb{T})$) satisfies
`HasUTAPQuasiUnconditionalBasis ℂ`. -/
theorem hasUTAPQuasiUnconditionalBasis_hardySpace_witness :
    NormedSpace.HasUTAPQuasiUnconditionalBasis ℂ TauCeti.HardySpace :=
  TauCeti.hasUTAPQuasiUnconditionalBasis_hardySpace

/-- **Under standard Lean axioms, zero-dimensional direct-sum witness**: for every `0 < p`, the
product
`PolydiscHardy p 0 × ℓ^2(ℕ, ℂ)` satisfies `HasUTAPQuasiUnconditionalBasis ℂ`, contrasting with
`¬ HasUTAPQuasiUnconditionalBasis ℂ (PolydiscHardy p 0)`. -/
theorem hasUTAPQuasiUnconditionalBasis_zero_prod_lp_two (p : ℝ) [Fact (0 < p)] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis ℂ (PolydiscHardy p 0 × ℓ^2(ℕ, ℂ)) := by
  have hbase : NormedSpace.HasUTAPQuasiUnconditionalBasis ℂ (ℂ × ℓ^2(ℕ, ℂ)) :=
    hasUTAPQuasiUnconditionalBasis_prod_hilbert complexProdLpTwoBasis
  let e : (ℂ × ℓ^2(ℕ, ℂ)) ≃L[ℂ] (PolydiscHardy p 0 × ℓ^2(ℕ, ℂ)) :=
    (PolydiscHardy.zeroDimContinuousLinearEquivComplex p).symm.prodCongr
      (ContinuousLinearEquiv.refl ℂ ℓ^2(ℕ, ℂ))
  exact NormedSpace.hasUTAPQuasiUnconditionalBasis_of_equiv
    (NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℂ _)
    ((PolydiscHardy.isQuasiNormedSpace_zero_complex p).prod
      (NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℂ _)) e hbase

end PolydiscHardy

namespace TauCeti

/-- **standard Lean axioms Hilbert direct-sum witness**: `TauCeti.HardySpace × ℓ^2(ℕ, ℂ)`
satisfies
`HasUTAPQuasiUnconditionalBasis ℂ`. -/
theorem hasUTAPQuasiUnconditionalBasis_hardySpace_prod_lp_two :
    NormedSpace.HasUTAPQuasiUnconditionalBasis ℂ (TauCeti.HardySpace × ℓ^2(ℕ, ℂ)) :=
  hasUTAPQuasiUnconditionalBasis_prod_hilbert
    (TauCeti.hardyBasis.toUnconditionalSchauderBasis.interleave
      (lp.unconditionalBasis ENNReal.ofNat_ne_top))

/-- **Under standard Lean axioms, zero-summand Hardy witness**: for any subsingleton complex
normed space `Z`,
`TauCeti.HardySpace × Z` satisfies `HasUTAPQuasiUnconditionalBasis ℂ`. -/
theorem hasUTAPQuasiUnconditionalBasis_hardySpace_prod_subsingleton (Z : Type*)
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [Subsingleton Z] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis ℂ (TauCeti.HardySpace × Z) :=
  (NormedSpace.hasUTAPQuasiUnconditionalBasis_prod_subsingleton_iff
    (NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℂ TauCeti.HardySpace)).mpr
    TauCeti.hasUTAPQuasiUnconditionalBasis_hardySpace

end TauCeti

end BaseCaseWitnesses

/-! ### Section 3: Sharpness (under standard Lean axioms) and hypothesis-necessity counterexamples
-/

namespace PolydiscHardy

section SharpnessCounterexamples

/-- **Sharpness (under standard Lean axioms) of `1 ≤ d` (no unconditional basis at `d = 0`)**: for
every `0 < p` and
`𝕜 ∈ {ℝ, ℂ}` with `[Module.Finite 𝕜 (PolydiscHardy p 0)]`, `PolydiscHardy p 0` admits no
quasi-normed unconditional basis over `𝕜`. -/
theorem not_exists_isQuasiUnconditionalBasis_zero (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) [Fact (0 < p)]
    [Module 𝕜 (PolydiscHardy p 0)] [Module.Finite 𝕜 (PolydiscHardy p 0)] :
    ¬ ∃ (u : ℕ → PolydiscHardy p 0) (e : ℕ → (PolydiscHardy p 0 →L[𝕜] 𝕜)),
      NormedSpace.IsQuasiUnconditionalBasis u e :=
  NormedSpace.not_exists_isQuasiUnconditionalBasis_of_moduleFinite

/-- **Sharpness (under standard Lean axioms) of `1 ≤ d` (failure of UTAP at `d = 0`)**: for every `0
< p` and
`𝕜 ∈ {ℝ, ℂ}` with `[Module.Finite 𝕜 (PolydiscHardy p 0)]`, `PolydiscHardy p 0` fails
`HasUTAPQuasiUnconditionalBasis 𝕜`. -/
theorem not_hasUTAPQuasiUnconditionalBasis_zero (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) [Fact (0 < p)]
    [Module 𝕜 (PolydiscHardy p 0)] [Module.Finite 𝕜 (PolydiscHardy p 0)] :
    ¬ NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p 0) :=
  NormedSpace.not_hasUTAPQuasiUnconditionalBasis_of_moduleFinite

/-- **Sharpness (under standard Lean axioms) of `1 ≤ d` over `ℂ`**: `PolydiscHardy p 0` fails
`HasUTAPQuasiUnconditionalBasis ℂ` for every `0 < p`. -/
theorem not_hasUTAPQuasiUnconditionalBasis_zero_complex (p : ℝ) [Fact (0 < p)] :
    ¬ NormedSpace.HasUTAPQuasiUnconditionalBasis ℂ (PolydiscHardy p 0) :=
  not_hasUTAPQuasiUnconditionalBasis_zero ℂ p

/-- **Sharpness (under standard Lean axioms) of `1 ≤ d` over `ℝ`**: `PolydiscHardy p 0` fails
`HasUTAPQuasiUnconditionalBasis ℝ` for every `0 < p`. -/
theorem not_hasUTAPQuasiUnconditionalBasis_zero_real (p : ℝ) [Fact (0 < p)] :
    ¬ NormedSpace.HasUTAPQuasiUnconditionalBasis ℝ (PolydiscHardy p 0) :=
  not_hasUTAPQuasiUnconditionalBasis_zero ℝ p

private noncomputable def indicatorLpInftyComplex (A : Set ℕ) : lp (fun _ : ℕ ↦ ℂ) ∞ := by
  classical
  exact ⟨fun n ↦ if n ∈ A then (1 : ℂ) else 0,
    memℓp_infty ⟨1, Set.forall_mem_range.mpr fun n ↦ by split_ifs <;> simp⟩⟩

private lemma indicatorLpInftyComplex_apply (A : Set ℕ) (n : ℕ) :
    indicatorLpInftyComplex A n =
      @ite ℂ (n ∈ A) (Classical.propDecidable _) 1 0 := rfl

private lemma one_le_norm_indicatorLpInftyComplex_sub {A B : Set ℕ} (hAB : A ≠ B) :
    (1 : ℝ) ≤ ‖indicatorLpInftyComplex A - indicatorLpInftyComplex B‖ := by
  have hex : ∃ n : ℕ, (n ∈ A ∧ n ∉ B) ∨ (n ∉ A ∧ n ∈ B) := by
    by_contra hall
    push Not at hall
    exact hAB (Set.ext fun n ↦ ⟨fun hnA ↦ (hall n).1 hnA,
      fun hnB ↦ by_contra fun hnA ↦ (hall n).2 hnA hnB⟩)
  obtain ⟨n, hn⟩ := hex
  refine le_trans ?_ (lp.norm_apply_le_norm ENNReal.top_ne_zero _ n)
  rw [lp.coeFn_sub, Pi.sub_apply, indicatorLpInftyComplex_apply, indicatorLpInftyComplex_apply]
  rcases hn with ⟨hnA, hnB⟩ | ⟨hnA, hnB⟩ <;> simp [hnA, hnB]

private lemma exists_gaussianRat_approx (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℚ × ℚ, ‖z - ((r.1 : ℂ) + (r.2 : ℂ) * Complex.I)‖ < δ := by
  obtain ⟨q₁, hq₁⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast z.re (δ / 2) (half_pos hδ)
  obtain ⟨q₂, hq₂⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast z.im (δ / 2) (half_pos hδ)
  refine ⟨(q₁, q₂), ?_⟩
  have hsplit : z - ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) =
      ((z.re - (q₁ : ℝ) : ℝ) : ℂ) + ((z.im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I := by
    simp [Complex.ext_iff]
  rw [hsplit]
  rw [Real.dist_eq] at hq₁ hq₂
  calc
    ‖((z.re - (q₁ : ℝ) : ℝ) : ℂ) + ((z.im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((z.re - (q₁ : ℝ) : ℝ) : ℂ)‖ + ‖((z.im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I‖ :=
      _root_.norm_add_le _ _
    _ = |z.re - (q₁ : ℝ)| + |z.im - (q₂ : ℝ)| := by
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ < δ / 2 + δ / 2 := add_lt_add hq₁ hq₂
    _ = δ := add_halves δ

/-- **Sharpness (under standard Lean axioms) of subprojectivity / UTAP on `Y`**: for every `0 < p ≤
1` and `d : ℕ`,
`PolydiscHardy p d × lp (fun _ : ℕ ↦ ℂ) ∞` fails `HasUTAPQuasiUnconditionalBasis ℂ` because the
uncountable `1`-separated family of subset indicators in `ℓ^∞(ℕ, ℂ)` cannot be approximated within
distance `< 1 / 2` by the countable `ℚ(i)`-span of any countable sequence. -/
theorem not_hasUTAPQuasiUnconditionalBasis_prod_lp_top {p : ℝ} (d : ℕ) [Fact (0 < p)]
    (hp1 : p ≤ 1) :
    ¬ NormedSpace.HasUTAPQuasiUnconditionalBasis ℂ
      (PolydiscHardy p d × lp (fun _ : ℕ ↦ ℂ) ∞) := by
  intro hUTAP
  rw [NormedSpace.hasUTAPQuasiUnconditionalBasis_iff] at hUTAP
  obtain ⟨⟨u, e, hu⟩, -⟩ := hUTAP
  rw [NormedSpace.isNormalizedQuasiUnconditionalBasis_iff,
    NormedSpace.isQuasiUnconditionalBasis_iff] at hu
  obtain ⟨⟨_, hsum, _⟩, -⟩ := hu
  have hZ := PolydiscHardy.isQuasiNormedSpace_prod ℂ d (lp (fun _ : ℕ ↦ ℂ) ∞) hp1
  let v : ℕ → lp (fun _ : ℕ ↦ ℂ) ∞ := fun n ↦ (u n).2
  let qVal : ℚ × ℚ → ℂ := fun r ↦ (r.1 : ℂ) + (r.2 : ℂ) * Complex.I
  let D : Set (lp (fun _ : ℕ ↦ ℂ) ∞) :=
    ⋃ (s : Finset ℕ), Set.range (fun c : (s → ℚ × ℚ) ↦ ∑ i : s, qVal (c i) • v i.1)
  have hD_cnt : D.Countable := Set.countable_iUnion fun _ ↦ Set.countable_range _
  have hnear : ∀ A : Set ℕ, ∃ w : D, ‖w.1 - indicatorLpInftyComplex A‖ < (1 / 2 : ℝ) := by
    intro A
    have hy := hsum (0, indicatorLpInftyComplex A)
    rw [HasSum, SummationFilter.unconditional_filter, hZ.tendsto_iff_norm_sub_tendsto,
      Metric.tendsto_atTop] at hy
    obtain ⟨s₀, hs₀⟩ := hy (1 / 4) (by norm_num)
    have hdist₀ := hs₀ s₀ le_rfl
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hZ.norm_nonneg _), Prod.norm_def, max_lt_iff] at hdist₀
    have hsnd :
        (∑ i ∈ s₀, e i (0, indicatorLpInftyComplex A) • u i - (0, indicatorLpInftyComplex A)).2 =
        ∑ i ∈ s₀, e i (0, indicatorLpInftyComplex A) • v i - indicatorLpInftyComplex A := by
      simp [v, Prod.snd_sum]
    have h1 :
        ‖∑ i ∈ s₀, e i (0, indicatorLpInftyComplex A) • v i - indicatorLpInftyComplex A‖ < 1 / 4 :=
      hsnd ▸ hdist₀.2
    let M : ℝ := 1 + ∑ i ∈ s₀, ‖v i‖
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ ↦ _root_.norm_nonneg _))
    choose c hc using fun i : s₀ ↦ exists_gaussianRat_approx (e i.1 (0, indicatorLpInftyComplex A))
      (div_pos (by norm_num : (0 : ℝ) < 1 / 4) hMpos)
    refine ⟨⟨∑ i : s₀, qVal (c i) • v i.1, Set.mem_iUnion.mpr ⟨s₀, c, rfl⟩⟩, ?_⟩
    have hsum_attach : (∑ i : s₀, qVal (c i) • v i.1) =
        ∑ i ∈ s₀.attach, qVal (c i) • v i.1 := rfl
    have hdiff_q : ‖(∑ i : s₀, qVal (c i) • v i.1) -
        ∑ i ∈ s₀, e i (0, indicatorLpInftyComplex A) • v i‖ < 1 / 4 := by
      rw [hsum_attach, ← s₀.sum_attach (fun i ↦ e i (0, indicatorLpInftyComplex A) • v i),
        ← Finset.sum_sub_distrib]
      calc
        ‖∑ i ∈ s₀.attach, (qVal (c i) • v i.1 - e i.1 (0, indicatorLpInftyComplex A) • v i.1)‖
            ≤ ∑ i ∈ s₀.attach, ‖(qVal (c i) - e i.1 (0, indicatorLpInftyComplex A)) • v i.1‖ := by
          simpa only [sub_smul] using norm_sum_le _ _
        _ ≤ ∑ i ∈ s₀.attach, ((1 / 4) / M) * ‖v i.1‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [_root_.norm_smul, _root_.norm_sub_rev]
          exact mul_le_mul_of_nonneg_right (hc i).le (_root_.norm_nonneg _)
        _ = ((1 / 4) / M) * ∑ i ∈ s₀, ‖v i‖ := by
          rw [← Finset.mul_sum, s₀.sum_attach (fun i ↦ ‖v i‖)]
        _ < ((1 / 4) / M) * M := by
          refine mul_lt_mul_of_pos_left ?_ (div_pos (by norm_num) hMpos)
          dsimp only [M]; linarith
        _ = 1 / 4 := div_mul_cancel₀ _ hMpos.ne'
    calc
      ‖(∑ i : s₀, qVal (c i) • v i.1) - indicatorLpInftyComplex A‖
          ≤ ‖(∑ i : s₀, qVal (c i) • v i.1) - ∑ i ∈ s₀, e i (0, indicatorLpInftyComplex A) • v i‖ +
            ‖∑ i ∈ s₀, e i (0, indicatorLpInftyComplex A) • v i - indicatorLpInftyComplex A‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 1 / 4 + 1 / 4 := add_lt_add hdiff_q h1
      _ = 1 / 2 := by norm_num
  choose f hf using hnear
  have hfinj : Function.Injective f := by
    intro A B hAB
    by_contra hne
    have h1 := one_le_norm_indicatorLpInftyComplex_sub hne
    have hlt : ‖indicatorLpInftyComplex A - indicatorLpInftyComplex B‖ < 1 := by
      calc
        ‖indicatorLpInftyComplex A - indicatorLpInftyComplex B‖
            ≤ ‖indicatorLpInftyComplex A - (f A).1‖ + ‖(f B).1 - indicatorLpInftyComplex B‖ := by
          rw [hAB]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖(f A).1 - indicatorLpInftyComplex A‖ + ‖(f B).1 - indicatorLpInftyComplex B‖ := by
          rw [_root_.norm_sub_rev]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hf A) (hf B)
        _ = 1 := by norm_num
    linarith
  have hcnt_set : Countable (Set ℕ) := by
    have : Countable D := hD_cnt.to_subtype
    exact Function.Injective.countable hfinj
  obtain ⟨g, hg⟩ := (@countable_iff_exists_surjective (Set ℕ) ⟨∅⟩).mp hcnt_set
  exact Function.cantor_surjective g hg

/-- **Under standard Lean axioms, paired sharpness witness for Albiac–Ansorena–Wojtaszczyk**: the
complex Banach
space `ℓ^∞(ℕ, ℂ)` is non-subprojective (`lp.not_isSubprojective_top`) and fails UTAP in direct sum
with every `PolydiscHardy p d` (`0 < p ≤ 1`). -/
theorem not_isSubprojective_and_not_hasUTAP_prod_lp_top {p : ℝ} (d : ℕ) [Fact (0 < p)]
    (hp1 : p ≤ 1) :
    ¬ NormedSpace.IsSubprojective ℂ (lp (fun _ : ℕ ↦ ℂ) ∞) ∧
      ¬ NormedSpace.HasUTAPQuasiUnconditionalBasis ℂ
        (PolydiscHardy p d × lp (fun _ : ℕ ↦ ℂ) ∞) :=
  ⟨lp.not_isSubprojective_top ℂ, not_hasUTAPQuasiUnconditionalBasis_prod_lp_top d hp1⟩

end SharpnessCounterexamples

/-! ### Section 4: Canonical megatheorems and `@[megatheorem_corollary]` consequences -/

section CanonicalMegatheorems

/-- **Wojtaszczyk–Kalton–Lerner intrinsic polydisc Hardy UTAP theorem (canonical megatheorem).**
For every `0 < p < 1`, dimension `1 ≤ d`, and scalar field `𝕜 ∈ {ℝ, ℂ}` acting via
`NormedAlgebra 𝕜 ℂ`, the polydisc analytic Hardy space `PolydiscHardy p d` ($H_p(\mathbb{T}^d)$)
has a unique normalized unconditional basis up to permutation
(`NormedSpace.HasUTAPQuasiUnconditionalBasis`).

References: P. Wojtaszczyk, *Ark. Mat.* (1984) and *Studia Math.* (2000); N. J. Kalton,
L. Lerner, and P. Wojtaszczyk, *Bull. Sci. Math.* (1990). -/
theorem wojtaszczyk_kalton_hasUTAPQuasiUnconditionalBasis
    (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p d) :=
  wojtaszczyk_kalton_hasUTAPQuasiUnconditionalBasis_proof 𝕜 p d hp1 hd

/-- **Albiac–Ansorena–Wojtaszczyk subprojective direct-sum UTAP theorem.**
For every `0 < p < 1`, dimension `1 ≤ d`, scalar field `𝕜 ∈ {ℝ, ℂ}` acting via `NormedAlgebra 𝕜 ℂ`,
and subprojective Banach space `Y : Type u` over `𝕜` satisfying
`HasUTAPQuasiUnconditionalBasis 𝕜 Y`, the direct sum `PolydiscHardy p d × Y` satisfies
`HasUTAPQuasiUnconditionalBasis 𝕜`.

Reference: F. Albiac, J. L. Ansorena, and P. Wojtaszczyk, *Trans. Amer. Math. Soc.* 374 (2021). -/
theorem albiacAnsorenaWojtaszczyk_hasUTAPQuasiUnconditionalBasis_prod.{u}
    (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)]
    (Y : Type u) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (hsub : NormedSpace.IsSubprojective 𝕜 Y)
    (hY : NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 Y) :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p d × Y) :=
  PolydiscHardySplitting.albiacAnsorenaWojtaszczyk_hasUTAPQuasiUnconditionalBasis_prod_proof
    𝕜 p d hp1 hd Y hsub hY

end CanonicalMegatheorems

section MegatheoremCorollaries

/-- Over `ℂ`, `PolydiscHardy p d` satisfies `HasUTAPQuasiUnconditionalBasis` for all `0 < p < 1`
and `1 ≤ d`. -/
theorem hasUTAPQuasiUnconditionalBasis_complex (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1)
    (hd : 1 ≤ d) : NormedSpace.HasUTAPQuasiUnconditionalBasis ℂ (PolydiscHardy p d) :=
  wojtaszczyk_kalton_hasUTAPQuasiUnconditionalBasis ℂ p d hp1 hd

/-- Over `ℝ`, `PolydiscHardy p d` satisfies `HasUTAPQuasiUnconditionalBasis` for all `0 < p < 1`
and `1 ≤ d`. -/
theorem hasUTAPQuasiUnconditionalBasis_real (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1)
    (hd : 1 ≤ d) : NormedSpace.HasUTAPQuasiUnconditionalBasis ℝ (PolydiscHardy p d) :=
  wojtaszczyk_kalton_hasUTAPQuasiUnconditionalBasis ℝ p d hp1 hd

/-- Over `ℂ`, `PolydiscHardy p d` admits a normalized quasi-normed unconditional basis for all
`0 < p < 1` and `1 ≤ d`. -/
theorem exists_isNormalizedQuasiUnconditionalBasis_complex (p : ℝ) (d : ℕ) [Fact (0 < p)]
    (hp1 : p < 1) (hd : 1 ≤ d) :
    ∃ (u : ℕ → PolydiscHardy p d) (e : ℕ → (PolydiscHardy p d →L[ℂ] ℂ)),
      NormedSpace.IsNormalizedQuasiUnconditionalBasis u e :=
  ((NormedSpace.hasUTAPQuasiUnconditionalBasis_iff ℂ _).mp
    (hasUTAPQuasiUnconditionalBasis_complex p d hp1 hd)).1

/-- Over `ℝ`, `PolydiscHardy p d` admits a normalized quasi-normed unconditional basis for all
`0 < p < 1` and `1 ≤ d`, obtained by complex-to-real restriction of a normalized complex basis. -/
theorem exists_isNormalizedQuasiUnconditionalBasis_real (p : ℝ) (d : ℕ) [Fact (0 < p)]
    (hp1 : p < 1) (hd : 1 ≤ d) :
    ∃ (u : ℕ → PolydiscHardy p d) (e : ℕ → (PolydiscHardy p d →L[ℝ] ℝ)),
      NormedSpace.IsNormalizedQuasiUnconditionalBasis u e := by
  obtain ⟨u, e, hu⟩ := exists_isNormalizedQuasiUnconditionalBasis_complex p d hp1 hd
  exact ⟨NormedSpace.quasiRealBasis u, NormedSpace.quasiRealDual e,
    hu.real_of_complex (isQuasiNormedSpace_complex d hp1.le)⟩

/-- For any `0 < p < 1`, `1 ≤ d`, `𝕜 ∈ {ℝ, ℂ}`, and subsingleton normed space `Z` over `𝕜`,
`PolydiscHardy p d × Z` satisfies `HasUTAPQuasiUnconditionalBasis 𝕜`. -/
theorem hasUTAPQuasiUnconditionalBasis_prod_subsingleton
    (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)]
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [Subsingleton Z] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p d × Z) :=
  (hasUTAPQuasiUnconditionalBasis_prod_subsingleton_iff 𝕜 d Z hp1.le).mpr
    (wojtaszczyk_kalton_hasUTAPQuasiUnconditionalBasis 𝕜 p d hp1 hd)

/-- For `0 < p < 1`, `1 ≤ d`, and `𝕜 ∈ {ℝ, ℂ}`, `PolydiscHardy p d × ℓ^2(ℕ, 𝕜)` satisfies
`HasUTAPQuasiUnconditionalBasis 𝕜`. -/
theorem hasUTAPQuasiUnconditionalBasis_prod_lp_two
    (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p d × ℓ^2(ℕ, 𝕜)) :=
  albiacAnsorenaWojtaszczyk_hasUTAPQuasiUnconditionalBasis_prod 𝕜 p d hp1 hd ℓ^2(ℕ, 𝕜)
    lp.isSubprojective_two (lp.hasUTAPQuasiUnconditionalBasis_two 𝕜)

/-- For `0 < p < 1`, `1 ≤ d`, and `𝕜 ∈ {ℝ, ℂ}`, `PolydiscHardy p d × ℓ^1(ℕ, 𝕜)` satisfies
`HasUTAPQuasiUnconditionalBasis 𝕜`. -/
theorem hasUTAPQuasiUnconditionalBasis_prod_lp_one
    (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p d × ℓ^1(ℕ, 𝕜)) :=
  albiacAnsorenaWojtaszczyk_hasUTAPQuasiUnconditionalBasis_prod 𝕜 p d hp1 hd ℓ^1(ℕ, 𝕜)
    (lp.isSubprojective ENNReal.one_ne_top) (lp.hasUTAPQuasiUnconditionalBasis_one 𝕜)

/-- For `0 < p < 1`, `1 ≤ d`, and `𝕜 ∈ {ℝ, ℂ}`, `PolydiscHardy p d × C₀(ℕ, 𝕜)` satisfies
`HasUTAPQuasiUnconditionalBasis 𝕜`. -/
theorem hasUTAPQuasiUnconditionalBasis_prod_zeroAtInfty
    (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p d × C₀(ℕ, 𝕜)) :=
  albiacAnsorenaWojtaszczyk_hasUTAPQuasiUnconditionalBasis_prod 𝕜 p d hp1 hd C₀(ℕ, 𝕜)
    ZeroAtInftyContinuousMap.isSubprojective
    (ZeroAtInftyContinuousMap.hasUTAPQuasiUnconditionalBasis 𝕜)

/-- For `0 < p < 1`, `1 ≤ d`, `𝕜 ∈ {ℝ, ℂ}`, and two subprojective Banach spaces `Y₁, Y₂` with
UTAP whose direct sum splits unconditional bases, `PolydiscHardy p d × (Y₁ × Y₂)` satisfies
`HasUTAPQuasiUnconditionalBasis 𝕜`. -/
theorem hasUTAPQuasiUnconditionalBasis_prod_prod
    (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)]
    (Y₁ Y₂ : Type*)
    [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂] [CompleteSpace Y₂]
    (hsub₁ : NormedSpace.IsSubprojective 𝕜 Y₁) (hsub₂ : NormedSpace.IsSubprojective 𝕜 Y₂)
    (hY₁ : NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 Y₁)
    (hY₂ : NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 Y₂)
    (hsplit : NormedSpace.IsPairSplittingUnconditionalBases 𝕜 Y₁ Y₂) :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p d × (Y₁ × Y₂)) :=
  albiacAnsorenaWojtaszczyk_hasUTAPQuasiUnconditionalBasis_prod 𝕜 p d hp1 hd (Y₁ × Y₂)
    (hsub₁.prod hsub₂) (hsplit.hasUTAPQuasiUnconditionalBasis_prod hY₁ hY₂)

/-- For `0 < p < 1`, `1 ≤ d`, and `𝕜 ∈ {ℝ, ℂ}`,
`PolydiscHardy p d × (ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜))` satisfies `HasUTAPQuasiUnconditionalBasis 𝕜`. -/
theorem hasUTAPQuasiUnconditionalBasis_prod_lp_one_prod_zeroAtInfty
    (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜
      (PolydiscHardy p d × (ℓ^1(ℕ, 𝕜) × C₀(ℕ, 𝕜))) :=
  hasUTAPQuasiUnconditionalBasis_prod_prod 𝕜 p d hp1 hd ℓ^1(ℕ, 𝕜) C₀(ℕ, 𝕜)
    (lp.isSubprojective ENNReal.one_ne_top) ZeroAtInftyContinuousMap.isSubprojective
    (lp.hasUTAPQuasiUnconditionalBasis_one 𝕜)
    (ZeroAtInftyContinuousMap.hasUTAPQuasiUnconditionalBasis 𝕜)
    (NormedSpace.isPairSplittingUnconditionalBases_lp_one_zeroAtInfty 𝕜)

/-- For `0 < p < 1`, `1 ≤ d`, and `𝕜 ∈ {ℝ, ℂ}`,
`PolydiscHardy p d × (C₀(ℕ, 𝕜) × ℓ^1(ℕ, 𝕜))` satisfies `HasUTAPQuasiUnconditionalBasis 𝕜`. -/
theorem hasUTAPQuasiUnconditionalBasis_prod_zeroAtInfty_prod_lp_one
    (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜
      (PolydiscHardy p d × (C₀(ℕ, 𝕜) × ℓ^1(ℕ, 𝕜))) :=
  hasUTAPQuasiUnconditionalBasis_prod_prod 𝕜 p d hp1 hd C₀(ℕ, 𝕜) ℓ^1(ℕ, 𝕜)
    ZeroAtInftyContinuousMap.isSubprojective (lp.isSubprojective ENNReal.one_ne_top)
    (ZeroAtInftyContinuousMap.hasUTAPQuasiUnconditionalBasis 𝕜)
    (lp.hasUTAPQuasiUnconditionalBasis_one 𝕜)
    (NormedSpace.isPairSplittingUnconditionalBases_zeroAtInfty_lp_one 𝕜)

/-- Over `ℂ`, for `0 < p < 1` and `1 ≤ d`, `PolydiscHardy p d × TauCeti.HardySpace` satisfies
`HasUTAPQuasiUnconditionalBasis ℂ`. -/
theorem hasUTAPQuasiUnconditionalBasis_prod_hardySpace
    (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d) :
    NormedSpace.HasUTAPQuasiUnconditionalBasis ℂ (PolydiscHardy p d × TauCeti.HardySpace) :=
  albiacAnsorenaWojtaszczyk_hasUTAPQuasiUnconditionalBasis_prod ℂ p d hp1 hd TauCeti.HardySpace
    NormedSpace.isSubprojective_of_hilbert TauCeti.hasUTAPQuasiUnconditionalBasis_hardySpace

end MegatheoremCorollaries

end PolydiscHardy

end
