module

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Proper Scoring Rules, Savage Representation, and Information Gain

Convex-analytic foundations of proper scoring rules on finite state spaces $\Omega$ in
`EuclideanSpace ℝ Ω`, built on `Convex.probSimplex`, `Convex.probSimplexInt`,
`Convex.simplexBarycenter`, `Convex.simplexTangent`, `Convex.simplexHyperplane`, and
`Convex.negEntropy`:
1. Simplex extension geometry (`PaperLib.Convex.single_mem_probSimplex`,
   `PaperLib.Convex.coe_affineSpan_probSimplex`, `PaperLib.Convex.intrinsicInterior_probSimplex`,
   norm/coordinate bounds, `PaperLib.InformationTheory.binaryVec`).
2. Proper scoring rules (`PaperLib.InformationTheory.IsProperScoringRuleOn`,
   `PaperLib.InformationTheory.IsStrictlyProperScoringRuleOn`,
   `PaperLib.InformationTheory.IsProperScoringRule`,
   `PaperLib.InformationTheory.IsStrictlyProperScoringRule`,
   `PaperLib.InformationTheory.expectedScore`, `PaperLib.InformationTheory.savageScore`), Savage
   forward/converse theorems, subgradients on `Convex.probSimplexInt`, and `Fin 2` forms.
3. Standard potentials/rules (`PaperLib.InformationTheory.quadScoringGen`,
   `PaperLib.InformationTheory.sphericalScoringGen`, `PaperLib.InformationTheory.logScoringGen`,
   `PaperLib.InformationTheory.quadScoringRule`, `PaperLib.InformationTheory.sphericalScoringRule`,
   `PaperLib.InformationTheory.logScoringRule`), bounds in $[0, 1]$, strict convexity,
   and smoothness.
4. Information gain (`PaperLib.InformationTheory.jensenGap`), unconditional nonnegativity for
   convex potentials via minimal-face supporting hyperplanes, affine/scaling invariance, and
   `Fin 2` proper (`PaperLib.InformationTheory.brierScoringRule`) and non-proper
   (`PaperLib.InformationTheory.linearProbScore`) witnesses.

## References

- L. J. Savage (1971), DOI: `10.1080/01621459.1971.10482346`.
- T. Gneiting & A. E. Raftery (2007), DOI: `10.1198/016214506000001437`.
- J. B. Predd et al. (2009), DOI: `10.1109/tit.2009.2027573`.
- G. W. Brier, *Verification of Forecasts Expressed in Terms of Probability*, Mon. Wea. Rev. (1950).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open Finset hiding Icc Ioo Ioi Iic mem_Icc mem_Ioo mem_Ioi mem_Iic mem_preimage univ_inter
  mem_univ subset_univ
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Simplex Extensions and Binary Parameterization -/

namespace PaperLib.Convex
open _root_.Convex

section SimplexExtensions
variable {Ω : Type*} [Fintype Ω]

lemma probSimplex_of_isEmpty [IsEmpty Ω] : probSimplex Ω = ∅ := by
  ext x; simp [mem_probSimplex_iff]

lemma probSimplexInt_of_isEmpty [IsEmpty Ω] : probSimplexInt Ω = ∅ := by
  ext x; simp [mem_probSimplexInt_iff, probSimplex_of_isEmpty]

lemma probSimplex_unique [Nonempty Ω] [Subsingleton Ω] :
    probSimplex Ω = {WithLp.toLp 2 (fun _ ↦ 1)} := by
  ext x; constructor
  · intro hx; rw [mem_probSimplex_iff] at hx; rw [mem_singleton_iff]; ext ω
    have hsum : ∑ ω', x ω' = x ω := Finset.sum_eq_single ω
      (fun ω' _ h ↦ absurd (Subsingleton.elim ω' ω) h) (fun h ↦ absurd (Finset.mem_univ ω) h)
    simpa [hsum] using hx.2
  · rintro rfl; have hc : Fintype.card Ω = 1 :=
      le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance) Fintype.card_pos
    simp [mem_probSimplex_iff, hc]

lemma mem_Icc_of_mem_probSimplex {x : EuclideanSpace ℝ Ω} (hx : x ∈ probSimplex Ω) (ω : Ω) :
    x ω ∈ Icc 0 1 :=
  ⟨(mem_probSimplex_iff.1 hx).1 ω, coord_le_one_of_mem_probSimplex hx ω⟩

lemma mem_Ioo_of_mem_probSimplexInt [Nontrivial Ω] {x : EuclideanSpace ℝ Ω}
    (hx : x ∈ probSimplexInt Ω) (ω : Ω) : x ω ∈ Ioo 0 1 := by
  classical
  rw [mem_probSimplexInt_iff, mem_probSimplex_iff] at hx
  refine ⟨hx.2 ω, ?_⟩; obtain ⟨ω', hne⟩ := exists_ne ω
  have hpair := sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({ω, ω'} : Finset Ω))
    fun k _ _ ↦ hx.1.1 k
  rw [sum_pair hne.symm, hx.1.2] at hpair; linarith [hx.2 ω']

lemma norm_sq_le_one_of_mem_probSimplex {x : EuclideanSpace ℝ Ω} (hx : x ∈ probSimplex Ω) :
    ‖x‖ ^ 2 ≤ 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← (mem_probSimplex_iff.1 hx).2]
  exact sum_le_sum fun ω _ ↦ by have hm := mem_Icc_of_mem_probSimplex hx ω; nlinarith [hm.1, hm.2]

lemma norm_le_one_of_mem_probSimplex {x : EuclideanSpace ℝ Ω} (hx : x ∈ probSimplex Ω) : ‖x‖ ≤ 1 :=
  (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp (by simpa using norm_sq_le_one_of_mem_probSimplex hx)

lemma norm_pos_of_mem_simplexHyperplane {x : EuclideanSpace ℝ Ω} (hx : x ∈ simplexHyperplane Ω) :
    0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ by simp [mem_simplexHyperplane_iff, h0] at hx

lemma norm_pos_of_mem_probSimplex {x : EuclideanSpace ℝ Ω} (hx : x ∈ probSimplex Ω) : 0 < ‖x‖ :=
  norm_pos_of_mem_simplexHyperplane (probSimplex_subset_simplexHyperplane Ω hx)

lemma ne_zero_of_mem_probSimplex {x : EuclideanSpace ℝ Ω} (hx : x ∈ probSimplex Ω) : x ≠ 0 :=
  norm_pos_iff.mp (norm_pos_of_mem_probSimplex hx)

lemma single_mem_probSimplex [DecidableEq Ω] (ω : Ω) :
    EuclideanSpace.single ω (1 : ℝ) ∈ probSimplex Ω :=
  mem_probSimplex_iff.2
    ⟨fun ω' ↦ by by_cases h : ω' = ω <;> simp [PiLp.single_apply, h], by simp [PiLp.single_apply]⟩

private lemma eq_sum_smul_single [DecidableEq Ω] (x : EuclideanSpace ℝ Ω) :
    ∑ ω, x ω • EuclideanSpace.single ω (1 : ℝ) = x := by
  ext ω'; simp [Finset.sum_apply, Pi.single_apply]

private lemma affineCombination_single_eq [DecidableEq Ω] {x : EuclideanSpace ℝ Ω}
    (hx : x ∈ simplexHyperplane Ω) :
    Finset.univ.affineCombination ℝ (fun ω ↦ EuclideanSpace.single ω (1 : ℝ)) x = x := by
  rw [mem_simplexHyperplane_iff] at hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hx, eq_sum_smul_single]

variable (Ω) in
private def simplexHyperplaneSubspace : AffineSubspace ℝ (EuclideanSpace ℝ Ω) where
  carrier := simplexHyperplane Ω
  smul_vsub_vadd_mem' c _ _ _ h₁ h₂ h₃ := by
    rw [mem_simplexHyperplane_iff] at h₁ h₂ h₃ ⊢
    simp [vadd_eq_add, vsub_eq_sub, sum_add_distrib, sum_sub_distrib, ← mul_sum, h₁, h₂, h₃]
/-- The affine span of `Convex.probSimplex Ω` coincides as a set with
`Convex.simplexHyperplane Ω`. -/
theorem coe_affineSpan_probSimplex :
    (affineSpan ℝ (probSimplex Ω) : Set (EuclideanSpace ℝ Ω)) = simplexHyperplane Ω := by
  classical
  ext x; constructor
  · exact fun hx ↦ (affineSpan_le (Q := simplexHyperplaneSubspace Ω)).mpr
      (probSimplex_subset_simplexHyperplane Ω) hx
  · intro hx; rw [SetLike.mem_coe, ← affineCombination_single_eq hx]
    exact affineSpan_mono ℝ (range_subset_iff.mpr single_mem_probSimplex)
      (affineCombination_mem_affineSpan (mem_simplexHyperplane_iff.mp hx) _)
lemma mem_affineSpan_probSimplex_iff {x : EuclideanSpace ℝ Ω} :
    x ∈ affineSpan ℝ (probSimplex Ω) ↔ x ∈ simplexHyperplane Ω := by
  rw [← SetLike.mem_coe, coe_affineSpan_probSimplex]
/-- For nonempty `Ω`, the vector span of `Convex.probSimplex Ω` is `Convex.simplexTangent Ω`. -/
theorem vectorSpan_probSimplex [Nonempty Ω] :
    vectorSpan ℝ (probSimplex Ω) = simplexTangent Ω := by
  rw [← direction_affineSpan]
  have hb : simplexBarycenter Ω ∈ affineSpan ℝ (probSimplex Ω) :=
    subset_affineSpan ℝ _ simplexBarycenter_mem_probSimplex
  ext v; rw [AffineSubspace.mem_direction_iff_eq_vsub_right hb, mem_simplexTangent_iff]; constructor
  · rintro ⟨p, hp, rfl⟩; rw [mem_affineSpan_probSimplex_iff, mem_simplexHyperplane_iff] at hp
    simp [vsub_eq_sub, sum_sub_distrib, hp]
  · intro hv; refine ⟨v +ᵥ simplexBarycenter Ω, ?_, (vadd_vsub v _).symm⟩
    rw [mem_affineSpan_probSimplex_iff, mem_simplexHyperplane_iff]
    simp [vadd_eq_add, sum_add_distrib, hv]
/-- The affine span of `Convex.probSimplexInt Ω` coincides as a set with
`Convex.simplexHyperplane Ω`. -/
theorem coe_affineSpan_probSimplexInt :
    (affineSpan ℝ (probSimplexInt Ω) : Set (EuclideanSpace ℝ Ω)) = simplexHyperplane Ω := by
  ext x; constructor
  · exact fun hx ↦ (affineSpan_le (Q := simplexHyperplaneSubspace Ω)).mpr
      ((probSimplexInt_subset_probSimplex Ω).trans (probSimplex_subset_simplexHyperplane Ω)) hx
  · intro hx
    have hne : Nonempty Ω := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      rw [mem_simplexHyperplane_iff, sum_eq_zero (fun ω _ ↦ (hempty.false ω).elim)] at hx
      norm_num at hx
    set b := simplexBarycenter Ω; have hb := simplexBarycenter_mem_probSimplexInt (ι := Ω)
    have hb2 : ∑ ω, b ω = 1 := (mem_probSimplex_iff.1 (probSimplexInt_subset_probSimplex Ω hb)).2
    set t : ℝ := (1 + 2 * (Fintype.card Ω : ℝ) * ‖x - b‖)⁻¹
    have htpos : 0 < t := by dsimp [t]; positivity
    set y : EuclideanSpace ℝ Ω := b + t • (x - b)
    have hy_pos : ∀ ω, 0 < y ω := fun ω ↦ by
      have hcard : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
      have hcomp : |x ω - b ω| ≤ ‖x - b‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - b) ω
      have hbd : t * ‖x - b‖ ≤ (2 * (Fintype.card Ω : ℝ))⁻¹ := by
        dsimp [t]; rw [inv_mul_le_iff₀ (by positivity)]
        calc ‖x - b‖ ≤ (2 * (Fintype.card Ω : ℝ))⁻¹ + ‖x - b‖ :=
              le_add_of_nonneg_left (by positivity)
          _ = (1 + 2 * (Fintype.card Ω : ℝ) * ‖x - b‖) * (2 * (Fintype.card Ω : ℝ))⁻¹ := by
              field_simp
      have hbd' : |t * (x ω - b ω)| ≤ (2 * (Fintype.card Ω : ℝ))⁻¹ := by
        rw [abs_mul, abs_of_pos htpos]; exact (mul_le_mul_of_nonneg_left hcomp htpos.le).trans hbd
      have hpos : (2 * (Fintype.card Ω : ℝ))⁻¹ < (Fintype.card Ω : ℝ)⁻¹ :=
        (inv_lt_inv₀ (by positivity) hcard).mpr (by linarith)
      simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      linarith [(abs_le.mp hbd').1,
        show b ω = (Fintype.card Ω : ℝ)⁻¹ from simplexBarycenter_apply ω]
    have hy : y ∈ probSimplexInt Ω := mem_probSimplexInt_iff.2 ⟨mem_probSimplex_iff.2
      ⟨fun ω ↦ (hy_pos ω).le, by
        simp [y, sum_add_distrib, ← mul_sum, sum_sub_distrib, hb2,
          mem_simplexHyperplane_iff.mp hx]⟩, hy_pos⟩
    have hx_eq : x = t⁻¹ • (y -ᵥ b) +ᵥ b := by
      simp [y, vadd_eq_add, vsub_eq_sub, smul_smul, inv_mul_cancel₀ htpos.ne']
    rw [SetLike.mem_coe, hx_eq]
    exact AffineSubspace.smul_vsub_vadd_mem _ t⁻¹ (subset_affineSpan ℝ _ hy)
      (subset_affineSpan ℝ _ hb) (subset_affineSpan ℝ _ hb)
/-- The intrinsic interior of `Convex.probSimplex Ω` equals `Convex.probSimplexInt Ω`. -/
theorem intrinsicInterior_probSimplex :
    intrinsicInterior ℝ (probSimplex Ω) = probSimplexInt Ω := by
  classical
  ext x; rw [TauCeti.mem_intrinsicInterior_iff_eventually, mem_probSimplexInt_iff,
    mem_probSimplex_iff]
  simp_rw [mem_affineSpan_probSimplex_iff, mem_simplexHyperplane_iff]; constructor
  · rintro ⟨hxsum, hev⟩; have hxmem := mem_probSimplex_iff.1 (hev.self_of_nhds hxsum)
    refine ⟨⟨hxmem.1, hxsum⟩, fun ω ↦ (hxmem.1 ω).lt_of_ne fun h0 ↦ ?_⟩
    by_cases hsub : Subsingleton Ω
    · have hsum : ∑ ω', x ω' = x ω := Finset.sum_eq_single ω
        (fun ω' _ h ↦ absurd (Subsingleton.elim ω' ω) h) (fun h ↦ absurd (Finset.mem_univ ω) h)
      linarith [hxsum, h0, hsum]
    · rw [not_subsingleton_iff_nontrivial] at hsub; obtain ⟨ω', hne⟩ := exists_ne ω
      set f : ℝ → EuclideanSpace ℝ Ω :=
        fun ε ↦ x + ε • (EuclideanSpace.single ω' 1 - EuclideanSpace.single ω 1)
      have hfcont : Tendsto f (𝓝 0) (𝓝 x) :=
        ((by fun_prop : Continuous f).tendsto 0).trans (by simp [f])
      have h0_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
      obtain ⟨ε, hεpos, hεmem⟩ :=
        (h0_mem.and ((hfcont.eventually hev).filter_mono nhdsWithin_le_nhds)).exists
      have hsumε : ∑ k, f ε k = 1 := by
        simp [f, sum_add_distrib, ← mul_sum, sum_sub_distrib, PiLp.single_apply, hxsum]
      have hnonneg := (mem_probSimplex_iff.1 (hεmem hsumε)).1 ω
      simp only [f, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        PiLp.single_apply, hne.symm, ↓reduceIte, zero_sub, mul_neg, mul_one, ← h0] at hnonneg
      linarith [mem_Ioi.mp hεpos]
  · rintro ⟨⟨_, hxsum⟩, hxpos⟩; refine ⟨hxsum, ?_⟩
    have hev : ∀ᶠ y in 𝓝 x, ∀ ω, 0 < y ω := Filter.eventually_all.2 fun ω ↦
      (PiLp.continuous_apply 2 _ ω).continuousAt.eventually (lt_mem_nhds (hxpos ω))
    filter_upwards [hev] with y hy hysum
    exact mem_probSimplex_iff.2 ⟨fun ω ↦ (hy ω).le, hysum⟩
end SimplexExtensions
end PaperLib.Convex

namespace PaperLib.InformationTheory

private lemma eq_sum_smul_single {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (x : EuclideanSpace ℝ Ω) : ∑ ω, x ω • EuclideanSpace.single ω (1 : ℝ) = x := by
  ext ω'; simp [Finset.sum_apply, Pi.single_apply]

section BinaryVec
/-- The canonical binary probability vector `(1 - p, p)` in `EuclideanSpace ℝ (Fin 2)`. -/
def binaryVec (p : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[1 - p, p]
lemma binaryVec_def (p : ℝ) : binaryVec p = !₂[1 - p, p] := by rw [binaryVec]
@[simp, grind =] lemma binaryVec_zero (p : ℝ) : binaryVec p 0 = 1 - p := by simp [binaryVec_def]
@[simp, grind =] lemma binaryVec_one (p : ℝ) : binaryVec p 1 = p := by simp [binaryVec_def]
lemma sum_binaryVec (p : ℝ) : ∑ ω : Fin 2, binaryVec p ω = 1 := by simp [Fin.sum_univ_two]
lemma binaryVec_mem_simplexHyperplane (p : ℝ) : binaryVec p ∈ Convex.simplexHyperplane (Fin 2) :=
  Convex.mem_simplexHyperplane_iff.2 (sum_binaryVec p)
@[grind =] lemma binaryVec_mem_probSimplex_iff {p : ℝ} :
    binaryVec p ∈ Convex.probSimplex (Fin 2) ↔ p ∈ Icc 0 1 := by
  simp only [Convex.mem_probSimplex_iff, Fin.forall_fin_two, binaryVec_zero, binaryVec_one,
    sum_binaryVec, and_true, mem_Icc, sub_nonneg]; tauto
@[grind =] lemma binaryVec_mem_probSimplexInt_iff {p : ℝ} :
    binaryVec p ∈ Convex.probSimplexInt (Fin 2) ↔ p ∈ Ioo 0 1 := by
  simp only [Convex.mem_probSimplexInt_iff, binaryVec_mem_probSimplex_iff, Fin.forall_fin_two,
    binaryVec_zero, binaryVec_one, mem_Icc, mem_Ioo, sub_pos]
  exact ⟨fun ⟨_, h1, h0⟩ ↦ ⟨h0, h1⟩, fun h ↦ ⟨⟨h.1.le, h.2.le⟩, h.2, h.1⟩⟩
lemma eq_binaryVec_of_mem_simplexHyperplane {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Convex.simplexHyperplane (Fin 2)) : x = binaryVec (x 1) := by
  rw [Convex.mem_simplexHyperplane_iff, Fin.sum_univ_two] at hx
  ext ω; fin_cases ω <;> simp [binaryVec_def, show x 0 = 1 - x 1 by linarith]
end BinaryVec

/-! ### 2. Proper Scoring Rules and Savage Representation -/

section ProperScoring
variable {Ω : Type*} [Fintype Ω]

/-- Properness of `PS` on a set `S`. -/
def IsProperScoringRuleOn (S : Set (EuclideanSpace ℝ Ω))
    (PS : Ω → EuclideanSpace ℝ Ω → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∑ ω, x ω * PS ω y ≤ ∑ ω, x ω * PS ω x
lemma isProperScoringRuleOn_def (S : Set (EuclideanSpace ℝ Ω))
    (PS : Ω → EuclideanSpace ℝ Ω → ℝ) : IsProperScoringRuleOn S PS ↔
      ∀ x ∈ S, ∀ y ∈ S, ∑ ω, x ω * PS ω y ≤ ∑ ω, x ω * PS ω x := Iff.rfl
@[grind =] lemma isProperScoringRuleOn_iff {S : Set (EuclideanSpace ℝ Ω)}
    {PS : Ω → EuclideanSpace ℝ Ω → ℝ} : IsProperScoringRuleOn S PS ↔
      ∀ x ∈ S, ∀ y ∈ S, ∑ ω, x ω * PS ω y ≤ ∑ ω, x ω * PS ω x := Iff.rfl
lemma IsProperScoringRuleOn.mono {S S' : Set (EuclideanSpace ℝ Ω)}
    {PS : Ω → EuclideanSpace ℝ Ω → ℝ} (hS : S' ⊆ S) (hPS : IsProperScoringRuleOn S PS) :
    IsProperScoringRuleOn S' PS := fun x hx y hy ↦ hPS x (hS hx) y (hS hy)
/-- Strict properness of `PS` on a set `S`. -/
def IsStrictlyProperScoringRuleOn (S : Set (EuclideanSpace ℝ Ω))
    (PS : Ω → EuclideanSpace ℝ Ω → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (∑ ω, x ω * PS ω y ≤ ∑ ω, x ω * PS ω x) ∧
    (x ≠ y → ∑ ω, x ω * PS ω y < ∑ ω, x ω * PS ω x)
lemma isStrictlyProperScoringRuleOn_def (S : Set (EuclideanSpace ℝ Ω))
    (PS : Ω → EuclideanSpace ℝ Ω → ℝ) : IsStrictlyProperScoringRuleOn S PS ↔
      ∀ x ∈ S, ∀ y ∈ S, (∑ ω, x ω * PS ω y ≤ ∑ ω, x ω * PS ω x) ∧
        (x ≠ y → ∑ ω, x ω * PS ω y < ∑ ω, x ω * PS ω x) := Iff.rfl
@[grind =] lemma isStrictlyProperScoringRuleOn_iff {S : Set (EuclideanSpace ℝ Ω)}
    {PS : Ω → EuclideanSpace ℝ Ω → ℝ} : IsStrictlyProperScoringRuleOn S PS ↔
      ∀ x ∈ S, ∀ y ∈ S, (∑ ω, x ω * PS ω y ≤ ∑ ω, x ω * PS ω x) ∧
        (x ≠ y → ∑ ω, x ω * PS ω y < ∑ ω, x ω * PS ω x) := Iff.rfl
lemma isStrictlyProperScoringRuleOn_iff_lt {S : Set (EuclideanSpace ℝ Ω)}
    {PS : Ω → EuclideanSpace ℝ Ω → ℝ} : IsStrictlyProperScoringRuleOn S PS ↔
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∑ ω, x ω * PS ω y < ∑ ω, x ω * PS ω x := by
  refine ⟨fun h x hx y hy hxy ↦ (h x hx y hy).2 hxy, fun h x hx y hy ↦ ⟨?_, h x hx y hy⟩⟩
  rcases eq_or_ne x y with rfl | hxy
  · exact le_rfl
  · exact (h x hx y hy hxy).le
lemma IsStrictlyProperScoringRuleOn.isProperScoringRuleOn {S : Set (EuclideanSpace ℝ Ω)}
    {PS : Ω → EuclideanSpace ℝ Ω → ℝ} (hPS : IsStrictlyProperScoringRuleOn S PS) :
    IsProperScoringRuleOn S PS := fun x hx y hy ↦ (hPS x hx y hy).1
lemma IsStrictlyProperScoringRuleOn.mono {S S' : Set (EuclideanSpace ℝ Ω)}
    {PS : Ω → EuclideanSpace ℝ Ω → ℝ} (hS : S' ⊆ S)
    (hPS : IsStrictlyProperScoringRuleOn S PS) :
    IsStrictlyProperScoringRuleOn S' PS := fun x hx y hy ↦ hPS x (hS hx) y (hS hy)
/-- Properness on `Convex.probSimplex Ω`. -/
abbrev IsProperScoringRule (PS : Ω → EuclideanSpace ℝ Ω → ℝ) : Prop :=
  IsProperScoringRuleOn (Convex.probSimplex Ω) PS
/-- Strict properness on `Convex.probSimplex Ω`. -/
abbrev IsStrictlyProperScoringRule (PS : Ω → EuclideanSpace ℝ Ω → ℝ) : Prop :=
  IsStrictlyProperScoringRuleOn (Convex.probSimplex Ω) PS
lemma isProperScoringRule_def (PS : Ω → EuclideanSpace ℝ Ω → ℝ) :
    IsProperScoringRule PS ↔ IsProperScoringRuleOn (Convex.probSimplex Ω) PS := Iff.rfl
lemma isProperScoringRule_iff {PS : Ω → EuclideanSpace ℝ Ω → ℝ} :
    IsProperScoringRule PS ↔ IsProperScoringRuleOn (Convex.probSimplex Ω) PS := Iff.rfl
lemma isStrictlyProperScoringRule_def (PS : Ω → EuclideanSpace ℝ Ω → ℝ) :
    IsStrictlyProperScoringRule PS ↔ IsStrictlyProperScoringRuleOn (Convex.probSimplex Ω) PS :=
  Iff.rfl
lemma isStrictlyProperScoringRule_iff {PS : Ω → EuclideanSpace ℝ Ω → ℝ} :
    IsStrictlyProperScoringRule PS ↔ IsStrictlyProperScoringRuleOn (Convex.probSimplex Ω) PS :=
  Iff.rfl
lemma IsStrictlyProperScoringRule.isProperScoringRule {PS : Ω → EuclideanSpace ℝ Ω → ℝ}
    (hPS : IsStrictlyProperScoringRule PS) : IsProperScoringRule PS := hPS.isProperScoringRuleOn
/-- Truthful expected score $H(x) = \sum_\omega x_\omega \mathrm{PS}(\omega, x)$. -/
def expectedScore (PS : Ω → EuclideanSpace ℝ Ω → ℝ) (x : EuclideanSpace ℝ Ω) : ℝ :=
  ∑ ω, x ω * PS ω x
lemma expectedScore_def (PS : Ω → EuclideanSpace ℝ Ω → ℝ) (x : EuclideanSpace ℝ Ω) :
    expectedScore PS x = ∑ ω, x ω * PS ω x := by rw [expectedScore]
@[simp, grind =] lemma expectedScore_single [DecidableEq Ω] (PS : Ω → EuclideanSpace ℝ Ω → ℝ)
    (ω : Ω) : expectedScore PS (EuclideanSpace.single ω 1) = PS ω (EuclideanSpace.single ω 1) := by
  simp [expectedScore_def, PiLp.single_apply]
lemma expectedScore_add_inner_scoreVec (PS : Ω → EuclideanSpace ℝ Ω → ℝ)
    (x y : EuclideanSpace ℝ Ω) :
    expectedScore PS x + ⟪WithLp.toLp 2 (fun ω ↦ PS ω x), y - x⟫_ℝ = ∑ ω, y ω * PS ω x := by
  simp only [expectedScore_def, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
    conj_trivial, sub_mul, sum_sub_distrib]; ring_nf
lemma scoreVec_eq_expectedScore_add_inner [DecidableEq Ω] (PS : Ω → EuclideanSpace ℝ Ω → ℝ)
    (x : EuclideanSpace ℝ Ω) (ω : Ω) : PS ω x = expectedScore PS x +
      ⟪WithLp.toLp 2 (fun ω' ↦ PS ω' x), EuclideanSpace.single ω 1 - x⟫_ℝ := by
  rw [expectedScore_add_inner_scoreVec]; simp [PiLp.single_apply]

/-- **Savage Forward (convexity)** on any convex `S`. -/
theorem IsProperScoringRuleOn.convexOn_expectedScore {S : Set (EuclideanSpace ℝ Ω)}
    {PS : Ω → EuclideanSpace ℝ Ω → ℝ} (hS : Convex ℝ S) (hPS : IsProperScoringRuleOn S PS) :
    ConvexOn ℝ S (expectedScore PS) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y; have hz := hS hx hy ha hb hab
  have hcomb : expectedScore PS z = a * (∑ ω, x ω * PS ω z) + b * (∑ ω, y ω * PS ω z) := by
    simp only [expectedScore_def, z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
      sum_add_distrib, mul_assoc, ← mul_sum]
  rw [hcomb]; simpa only [smul_eq_mul, expectedScore_def] using add_le_add
    (mul_le_mul_of_nonneg_left (hPS x hx z hz) ha) (mul_le_mul_of_nonneg_left (hPS y hy z hz) hb)
/-- **Savage Forward (strict convexity)** on any convex `S`. -/
theorem IsStrictlyProperScoringRuleOn.strictConvexOn_expectedScore {S : Set (EuclideanSpace ℝ Ω)}
    {PS : Ω → EuclideanSpace ℝ Ω → ℝ} (hS : Convex ℝ S)
    (hPS : IsStrictlyProperScoringRuleOn S PS) : StrictConvexOn ℝ S (expectedScore PS) := by
  refine ⟨hS, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y; have hz := hS hx hy ha.le hb.le hab
  have hne_comb : ∀ {c d : ℝ} {u v : EuclideanSpace ℝ Ω}, 0 < d → c + d = 1 → u ≠ v →
      u ≠ c • u + d • v := fun {c d u v} hd hcd huv h ↦ huv <| sub_eq_zero.mp <|
    (smul_eq_zero.mp (by
      have hu : u = (c + d) • u := by rw [hcd, one_smul]
      have h1 : d • (u - v) = u - (c • u + d • v) := by nth_rw 2 [hu]; rw [add_smul, smul_sub]; abel
      rw [h1, ← h, sub_self])).resolve_left hd.ne'
  have hxz := hne_comb hb hab hxy
  have hyz : y ≠ z := fun h ↦
    hne_comb ha (by linarith) hxy.symm (by simpa [z, add_comm (a • x)] using h)
  have hcomb : expectedScore PS z = a * (∑ ω, x ω * PS ω z) + b * (∑ ω, y ω * PS ω z) := by
    simp only [expectedScore_def, z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
      sum_add_distrib, mul_assoc, ← mul_sum]
  rw [hcomb]; simpa only [smul_eq_mul, expectedScore_def] using add_lt_add
    (mul_lt_mul_of_pos_left ((hPS x hx z hz).2 hxz) ha)
    (mul_lt_mul_of_pos_left ((hPS y hy z hz).2 hyz) hb)
theorem IsProperScoringRuleOn.subgradient {S : Set (EuclideanSpace ℝ Ω)}
    {PS : Ω → EuclideanSpace ℝ Ω → ℝ} (hPS : IsProperScoringRuleOn S PS) :
    ∀ x ∈ S, ∀ y ∈ S,
      expectedScore PS x + ⟪WithLp.toLp 2 (fun ω ↦ PS ω x), y - x⟫_ℝ ≤ expectedScore PS y :=
  fun x hx y hy ↦ by rw [expectedScore_add_inner_scoreVec]; exact hPS y hy x hx
theorem IsStrictlyProperScoringRuleOn.strictSubgradient {S : Set (EuclideanSpace ℝ Ω)}
    {PS : Ω → EuclideanSpace ℝ Ω → ℝ} (hPS : IsStrictlyProperScoringRuleOn S PS) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      expectedScore PS x + ⟪WithLp.toLp 2 (fun ω ↦ PS ω x), y - x⟫_ℝ < expectedScore PS y :=
  fun x hx y hy hxy ↦ by rw [expectedScore_add_inner_scoreVec]; exact (hPS y hy x hx).2 hxy.symm
/-- **Savage Representation (Forward)** on a convex set `S`. -/
theorem IsProperScoringRuleOn.savage_representation [DecidableEq Ω]
    {S : Set (EuclideanSpace ℝ Ω)} {PS : Ω → EuclideanSpace ℝ Ω → ℝ}
    (hS : Convex ℝ S) (hPS : IsProperScoringRuleOn S PS) :
    ConvexOn ℝ S (expectedScore PS) ∧ (∀ x ∈ S, ∀ y ∈ S,
      expectedScore PS x + ⟪WithLp.toLp 2 (fun ω ↦ PS ω x), y - x⟫_ℝ ≤ expectedScore PS y) ∧
      (∀ x ∈ S, ∀ ω, PS ω x = expectedScore PS x +
        ⟪WithLp.toLp 2 (fun ω' ↦ PS ω' x), EuclideanSpace.single ω 1 - x⟫_ℝ) :=
  ⟨hPS.convexOn_expectedScore hS, hPS.subgradient,
    fun x _ ω ↦ scoreVec_eq_expectedScore_add_inner PS x ω⟩
/-- **Savage Representation (Forward, strict)** on a convex set `S`. -/
theorem IsStrictlyProperScoringRuleOn.strict_savage_representation [DecidableEq Ω]
    {S : Set (EuclideanSpace ℝ Ω)} {PS : Ω → EuclideanSpace ℝ Ω → ℝ}
    (hS : Convex ℝ S) (hPS : IsStrictlyProperScoringRuleOn S PS) :
    StrictConvexOn ℝ S (expectedScore PS) ∧ (∀ x ∈ S, ∀ y ∈ S,
      (expectedScore PS x + ⟪WithLp.toLp 2 (fun ω ↦ PS ω x), y - x⟫_ℝ ≤ expectedScore PS y) ∧
      (x ≠ y → expectedScore PS x + ⟪WithLp.toLp 2 (fun ω ↦ PS ω x), y - x⟫_ℝ <
        expectedScore PS y)) ∧ (∀ x ∈ S, ∀ ω, PS ω x = expectedScore PS x +
        ⟪WithLp.toLp 2 (fun ω' ↦ PS ω' x), EuclideanSpace.single ω 1 - x⟫_ℝ) :=
  ⟨hPS.strictConvexOn_expectedScore hS,
    fun x hx y hy ↦ ⟨hPS.isProperScoringRuleOn.subgradient x hx y hy,
      hPS.strictSubgradient x hx y hy⟩,
    fun x _ ω ↦ scoreVec_eq_expectedScore_add_inner PS x ω⟩

/-- The Savage scoring rule $\mathrm{PS}(\omega, x) = H(x) + \langle g(x), e_\omega - x\rangle$. -/
def savageScore [DecidableEq Ω] (H : EuclideanSpace ℝ Ω → ℝ)
    (g : EuclideanSpace ℝ Ω → EuclideanSpace ℝ Ω) (ω : Ω) (x : EuclideanSpace ℝ Ω) : ℝ :=
  H x + ⟪g x, EuclideanSpace.single ω 1 - x⟫_ℝ
lemma savageScore_def [DecidableEq Ω] (H : EuclideanSpace ℝ Ω → ℝ)
    (g : EuclideanSpace ℝ Ω → EuclideanSpace ℝ Ω) (ω : Ω) (x : EuclideanSpace ℝ Ω) :
    savageScore H g ω x = H x + ⟪g x, EuclideanSpace.single ω 1 - x⟫_ℝ := by rw [savageScore]
lemma sum_mul_savageScore_eq [DecidableEq Ω] (H : EuclideanSpace ℝ Ω → ℝ)
    (g : EuclideanSpace ℝ Ω → EuclideanSpace ℝ Ω) {x : EuclideanSpace ℝ Ω}
    (hx : x ∈ Convex.simplexHyperplane Ω) (y : EuclideanSpace ℝ Ω) :
    ∑ ω, x ω * savageScore H g ω y = H y + ⟪g y, x - y⟫_ℝ := by
  rw [Convex.mem_simplexHyperplane_iff] at hx
  calc ∑ ω, x ω * savageScore H g ω y
      = ∑ ω, (x ω * H y + x ω * ⟪g y, EuclideanSpace.single ω 1 - y⟫_ℝ) :=
          sum_congr rfl fun ω _ ↦ by simp [savageScore_def, mul_add]
    _ = (∑ ω, x ω) * H y + ⟪g y, ∑ ω, x ω • (EuclideanSpace.single ω 1 - y)⟫_ℝ := by
          simp [sum_add_distrib, ← sum_mul, inner_smul_right, inner_sum]
    _ = H y + ⟪g y, x - y⟫_ℝ := by
          rw [hx, one_mul]; congr 2
          simp [smul_sub, sum_sub_distrib, eq_sum_smul_single, ← sum_smul, hx]
lemma expectedScore_savageScore [DecidableEq Ω] (H : EuclideanSpace ℝ Ω → ℝ)
    (g : EuclideanSpace ℝ Ω → EuclideanSpace ℝ Ω) {x : EuclideanSpace ℝ Ω}
    (hx : x ∈ Convex.simplexHyperplane Ω) : expectedScore (savageScore H g) x = H x := by
  rw [expectedScore_def, sum_mul_savageScore_eq H g hx x, sub_self, inner_zero_right, add_zero]
/-- **Savage Converse** on `S ∩ Convex.simplexHyperplane Ω`. -/
theorem isProperScoringRuleOn_savageScore_inter [DecidableEq Ω]
    {S : Set (EuclideanSpace ℝ Ω)} {H : EuclideanSpace ℝ Ω → ℝ}
    {g : EuclideanSpace ℝ Ω → EuclideanSpace ℝ Ω}
    (hg : ∀ x ∈ S, ∀ y ∈ S, H x + ⟪g x, y - x⟫_ℝ ≤ H y) :
    IsProperScoringRuleOn (S ∩ Convex.simplexHyperplane Ω) (savageScore H g) ∧
      ∀ x ∈ S ∩ Convex.simplexHyperplane Ω, expectedScore (savageScore H g) x = H x := by
  refine ⟨fun x hx y hy ↦ ?_, fun x hx ↦ expectedScore_savageScore H g hx.2⟩
  rw [sum_mul_savageScore_eq H g hx.2 y, sum_mul_savageScore_eq H g hx.2 x, sub_self,
    inner_zero_right, add_zero]; exact hg y hy.1 x hx.1
/-- **Savage Converse** on `S ⊆ Convex.simplexHyperplane Ω`. -/
theorem isProperScoringRuleOn_savageScore [DecidableEq Ω] {S : Set (EuclideanSpace ℝ Ω)}
    (hS : S ⊆ Convex.simplexHyperplane Ω) {H : EuclideanSpace ℝ Ω → ℝ}
    {g : EuclideanSpace ℝ Ω → EuclideanSpace ℝ Ω}
    (hg : ∀ x ∈ S, ∀ y ∈ S, H x + ⟪g x, y - x⟫_ℝ ≤ H y) :
    IsProperScoringRuleOn S (savageScore H g) ∧
      ∀ x ∈ S, expectedScore (savageScore H g) x = H x := by
  simpa only [inter_eq_left.mpr hS] using isProperScoringRuleOn_savageScore_inter hg
/-- **Savage Converse (strict)** on `S ∩ Convex.simplexHyperplane Ω`. -/
theorem isStrictlyProperScoringRuleOn_savageScore_inter [DecidableEq Ω]
    {S : Set (EuclideanSpace ℝ Ω)} {H : EuclideanSpace ℝ Ω → ℝ}
    {g : EuclideanSpace ℝ Ω → EuclideanSpace ℝ Ω}
    (hg : ∀ x ∈ S, ∀ y ∈ S, H x + ⟪g x, y - x⟫_ℝ ≤ H y)
    (hg_strict : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H x + ⟪g x, y - x⟫_ℝ < H y) :
    IsStrictlyProperScoringRuleOn (S ∩ Convex.simplexHyperplane Ω) (savageScore H g) ∧
      ∀ x ∈ S ∩ Convex.simplexHyperplane Ω, expectedScore (savageScore H g) x = H x := by
  refine ⟨fun x hx y hy ↦ ⟨?_, fun hxy ↦ ?_⟩, fun x hx ↦ expectedScore_savageScore H g hx.2⟩
  · rw [sum_mul_savageScore_eq H g hx.2 y, sum_mul_savageScore_eq H g hx.2 x, sub_self,
      inner_zero_right, add_zero]; exact hg y hy.1 x hx.1
  · rw [sum_mul_savageScore_eq H g hx.2 y, sum_mul_savageScore_eq H g hx.2 x, sub_self,
      inner_zero_right, add_zero]; exact hg_strict y hy.1 x hx.1 hxy.symm
/-- **Savage Converse (strict)** on `S ⊆ Convex.simplexHyperplane Ω`. -/
theorem isStrictlyProperScoringRuleOn_savageScore [DecidableEq Ω] {S : Set (EuclideanSpace ℝ Ω)}
    (hS : S ⊆ Convex.simplexHyperplane Ω) {H : EuclideanSpace ℝ Ω → ℝ}
    {g : EuclideanSpace ℝ Ω → EuclideanSpace ℝ Ω}
    (hg : ∀ x ∈ S, ∀ y ∈ S, H x + ⟪g x, y - x⟫_ℝ ≤ H y)
    (hg_strict : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H x + ⟪g x, y - x⟫_ℝ < H y) :
    IsStrictlyProperScoringRuleOn S (savageScore H g) ∧
      ∀ x ∈ S, expectedScore (savageScore H g) x = H x := by
  simpa only [inter_eq_left.mpr hS] using
    isStrictlyProperScoringRuleOn_savageScore_inter hg hg_strict
private lemma exists_subgradient_probSimplexInt_aux {H : EuclideanSpace ℝ Ω → ℝ}
    (hH : ConvexOn ℝ (Convex.probSimplexInt Ω) H) {x : EuclideanSpace ℝ Ω}
    (hx : x ∈ Convex.probSimplexInt Ω) :
    ∃ g : EuclideanSpace ℝ Ω, ∀ z ∈ Convex.probSimplexInt Ω, H x + ⟪g, z - x⟫_ℝ ≤ H z := by
  have hx' := Convex.mem_probSimplexInt_iff.1 hx
  have hxsum : ∑ ω, x ω = 1 := (Convex.mem_probSimplex_iff.1 hx'.1).2
  let E₀ := Convex.simplexTangent Ω; let U : Set E₀ := {v : E₀ | ∀ ω, 0 < x ω + v.1 ω}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ ω : Ω, (fun v : E₀ ↦ x ω + v.1 ω) ⁻¹' Ioi 0 by ext v; simp [U]]
    exact isOpen_iInter_of_finite fun ω ↦ isOpen_Ioi.preimage
      (continuous_const.add ((PiLp.continuous_apply 2 _ ω).comp continuous_subtype_val))
  have h0U : (0 : E₀) ∈ U := fun ω ↦ by simpa using hx'.2 ω
  have hmap : ∀ v ∈ U, x + v.1 ∈ Convex.probSimplexInt Ω := fun v hv ↦
    Convex.mem_probSimplexInt_iff.2 ⟨Convex.mem_probSimplex_iff.2 ⟨fun ω ↦ (hv ω).le,
      by simp [sum_add_distrib, hxsum, Convex.mem_simplexTangent_iff.mp v.2]⟩, hv⟩
  have hcomb : ∀ (a b : ℝ), a + b = 1 → ∀ v₁ v₂ : E₀,
      x + (a • v₁ + b • v₂).1 = a • (x + v₁.1) + b • (x + v₂.1) := fun a b hab v₁ v₂ ↦ by
    ext ω; simp only [SetLike.val_smul, Submodule.coe_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    nth_rw 1 [← one_mul (x ω), ← hab]; ring
  have hu_conv : ConvexOn ℝ U (fun v : E₀ ↦ H (x + v.1)) := by
    refine ⟨fun v₁ hv₁ v₂ hv₂ a b ha hb hab ω ↦ ?_, fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_⟩
    · have h1 := congr_arg (fun z : EuclideanSpace ℝ Ω ↦ z ω) (hcomb a b hab v₁ v₂)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1; rw [h1]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simpa [show b = 1 by linarith] using hv₂ ω
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hv₁ ω)) (mul_nonneg hb (hv₂ ω).le)
    · dsimp only; rw [hcomb a b hab v₁ v₂]; exact hH.2 (hmap v₁ hv₁) (hmap v₂ hv₂) ha hb hab
  obtain ⟨p₀, hp₀⟩ := hu_conv.exists_forall_add_inner_le hU_open h0U; refine ⟨p₀.1, fun z hz ↦ ?_⟩
  have hz' := Convex.mem_probSimplexInt_iff.1 hz
  have hzsum : ∑ ω, z ω = 1 := (Convex.mem_probSimplex_iff.1 hz'.1).2
  let v : E₀ := ⟨z - x, by simp [E₀, Convex.mem_simplexTangent_iff, sum_sub_distrib, hzsum, hxsum]⟩
  have hv_eval := hp₀ v fun ω ↦ by simpa [v] using hz'.2 ω
  simp only [Submodule.coe_inner, real_inner_comm] at hv_eval; simpa [v] using hv_eval
private lemma midpoint_mem_probSimplexInt {x y : EuclideanSpace ℝ Ω}
    (hx : x ∈ Convex.probSimplexInt Ω) (hy : y ∈ Convex.probSimplex Ω) :
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Convex.probSimplexInt Ω := by
  have hx' := Convex.mem_probSimplexInt_iff.1 hx
  have hx0 := Convex.mem_probSimplex_iff.1 hx'.1; have hy0 := Convex.mem_probSimplex_iff.1 hy
  exact Convex.mem_probSimplexInt_iff.2 ⟨Convex.mem_probSimplex_iff.2 ⟨fun ω ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith [hx0.1 ω, hy0.1 ω],
    by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hx0.2, hy0.2]; norm_num⟩, fun ω ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith [hx'.2 ω, hy0.1 ω]⟩
/-- **Subgradient existence on the open simplex** for any convex function on `Convex.probSimplex Ω`.
-/
theorem exists_subgradient_probSimplex_of_convexOn {H : EuclideanSpace ℝ Ω → ℝ}
    (hH : ConvexOn ℝ (Convex.probSimplex Ω) H) {x : EuclideanSpace ℝ Ω}
    (hx : x ∈ Convex.probSimplexInt Ω) :
    ∃ g : EuclideanSpace ℝ Ω, ∀ y ∈ Convex.probSimplex Ω, H x + ⟪g, y - x⟫_ℝ ≤ H y := by
  obtain ⟨g, hg⟩ := exists_subgradient_probSimplexInt_aux
    (hH.subset (Convex.probSimplexInt_subset_probSimplex Ω) (Convex.convex_probSimplexInt Ω)) hx
  refine ⟨g, fun y hy ↦ ?_⟩; set z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have h1 := hg z (midpoint_mem_probSimplexInt hx hy)
  have h2 := hH.2 (Convex.probSimplexInt_subset_probSimplex Ω hx) hy
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hz_sub : z - x = (1 / 2 : ℝ) • (y - x) := by
    ext ω; simp only [z, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hz_sub, inner_smul_right] at h1; simp only [smul_eq_mul] at h2; change H z ≤ _ at h2; linarith
/-- **Strict subgradient existence on the open simplex**. -/
theorem exists_subgradient_probSimplex_of_strictConvexOn {H : EuclideanSpace ℝ Ω → ℝ}
    (hH : StrictConvexOn ℝ (Convex.probSimplex Ω) H) {x : EuclideanSpace ℝ Ω}
    (hx : x ∈ Convex.probSimplexInt Ω) :
    ∃ g : EuclideanSpace ℝ Ω, (∀ y ∈ Convex.probSimplex Ω, H x + ⟪g, y - x⟫_ℝ ≤ H y) ∧
      (∀ y ∈ Convex.probSimplex Ω, x ≠ y → H x + ⟪g, y - x⟫_ℝ < H y) := by
  obtain ⟨g, hg⟩ := exists_subgradient_probSimplex_of_convexOn hH.convexOn hx
  refine ⟨g, hg, fun y hy hxy ↦ ?_⟩; set z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have h1 := hg z (Convex.probSimplexInt_subset_probSimplex Ω (midpoint_mem_probSimplexInt hx hy))
  have h2 := hH.2 (Convex.probSimplexInt_subset_probSimplex Ω hx) hy hxy
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hz_sub : z - x = (1 / 2 : ℝ) • (y - x) := by
    ext ω; simp only [z, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hz_sub, inner_smul_right] at h1; simp only [smul_eq_mul] at h2; change H z < _ at h2; linarith
/-- **Savage Converse on `Convex.probSimplexInt Ω`** for arbitrary convex potentials on
`Convex.probSimplex Ω`. -/
theorem exists_isProperScoringRuleOn_probSimplexInt_of_convexOn {H : EuclideanSpace ℝ Ω → ℝ}
    (hH : ConvexOn ℝ (Convex.probSimplex Ω) H) :
    ∃ PS : Ω → EuclideanSpace ℝ Ω → ℝ, IsProperScoringRuleOn (Convex.probSimplexInt Ω) PS ∧
      ∀ x ∈ Convex.probSimplexInt Ω, expectedScore PS x = H x := by
  classical
  let g : EuclideanSpace ℝ Ω → EuclideanSpace ℝ Ω := fun x ↦
    if hx : x ∈ Convex.probSimplexInt Ω then
      Classical.choose (exists_subgradient_probSimplex_of_convexOn hH hx) else 0
  obtain ⟨hPS, hexp⟩ := isProperScoringRuleOn_savageScore (g := g)
    (fun _ hx ↦ Convex.probSimplex_subset_simplexHyperplane Ω
      (Convex.probSimplexInt_subset_probSimplex Ω hx))
    fun x hx y hy ↦ by
      dsimp only [g]; split_ifs
      exact Classical.choose_spec (exists_subgradient_probSimplex_of_convexOn hH hx) y
        (Convex.probSimplexInt_subset_probSimplex Ω hy)
  exact ⟨savageScore H g, hPS, hexp⟩
/-- **Savage Converse on `Convex.probSimplexInt Ω` (strict)**. -/
theorem exists_isStrictlyProperScoringRuleOn_probSimplexInt_of_strictConvexOn
    {H : EuclideanSpace ℝ Ω → ℝ} (hH : StrictConvexOn ℝ (Convex.probSimplex Ω) H) :
    ∃ PS : Ω → EuclideanSpace ℝ Ω → ℝ,
      IsStrictlyProperScoringRuleOn (Convex.probSimplexInt Ω) PS ∧
      ∀ x ∈ Convex.probSimplexInt Ω, expectedScore PS x = H x := by
  classical
  let g : EuclideanSpace ℝ Ω → EuclideanSpace ℝ Ω := fun x ↦
    if hx : x ∈ Convex.probSimplexInt Ω then
      Classical.choose (exists_subgradient_probSimplex_of_strictConvexOn hH hx) else 0
  obtain ⟨hPS, hexp⟩ := isStrictlyProperScoringRuleOn_savageScore (g := g)
    (fun _ hx ↦ Convex.probSimplex_subset_simplexHyperplane Ω
      (Convex.probSimplexInt_subset_probSimplex Ω hx))
    (fun x hx y hy ↦ by
      dsimp only [g]; split_ifs
      exact (Classical.choose_spec (exists_subgradient_probSimplex_of_strictConvexOn hH hx)).1 y
        (Convex.probSimplexInt_subset_probSimplex Ω hy))
    (fun x hx y hy hxy ↦ by
      dsimp only [g]; split_ifs
      exact (Classical.choose_spec (exists_subgradient_probSimplex_of_strictConvexOn hH hx)).2 y
        (Convex.probSimplexInt_subset_probSimplex Ω hy) hxy)
  exact ⟨savageScore H g, hPS, hexp⟩
/-- Binary Savage subderivative inequality on `Fin 2`. -/
theorem IsProperScoringRuleOn.finTwo_subderiv {S : Set (EuclideanSpace ℝ (Fin 2))}
    {PS : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ} (hS : S ⊆ Convex.simplexHyperplane (Fin 2))
    (hPS : IsProperScoringRuleOn S PS) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S) :
    (PS 0 x = expectedScore PS x - x 1 * (PS 1 x - PS 0 x)) ∧
      (PS 1 x = expectedScore PS x + (1 - x 1) * (PS 1 x - PS 0 x)) ∧
      (∀ y ∈ S, expectedScore PS x + (PS 1 x - PS 0 x) * (y 1 - x 1) ≤ expectedScore PS y) := by
  have hx0 : x 0 = 1 - x 1 := by
    have := Convex.mem_simplexHyperplane_iff.mp (hS hx); rw [Fin.sum_univ_two] at this; linarith
  have hexp : expectedScore PS x = (1 - x 1) * PS 0 x + x 1 * PS 1 x := by
    simp only [expectedScore_def, Fin.sum_univ_two, hx0]
  refine ⟨by linarith, by linarith, fun y hy ↦ ?_⟩
  have hy0 : y 0 = 1 - y 1 := by
    have := Convex.mem_simplexHyperplane_iff.mp (hS hy); rw [Fin.sum_univ_two] at this; linarith
  have hsub := hPS.subgradient x hx y hy
  have hinner : ⟪WithLp.toLp 2 (fun ω ↦ PS ω x), y - x⟫_ℝ = (PS 1 x - PS 0 x) * (y 1 - x 1) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply,
      conj_trivial, hy0, hx0]; ring
  rwa [hinner] at hsub
/-- Binary Savage derivative identity on `Fin 2`. -/
theorem IsProperScoringRuleOn.finTwo_eq_deriv {PS : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hPS : IsProperScoringRuleOn (Convex.probSimplexInt (Fin 2)) PS)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Convex.probSimplexInt (Fin 2)) {d : ℝ}
    (hd : HasDerivAt (fun t ↦ expectedScore PS (binaryVec t)) d (x 1)) :
    PS 1 x - PS 0 x = d ∧ PS 0 x = expectedScore PS x - x 1 * d ∧
      PS 1 x = expectedScore PS x + (1 - x 1) * d := by
  set h : ℝ → ℝ := fun t ↦ expectedScore PS (binaryVec t)
  have hx_eq : x = binaryVec (x 1) := eq_binaryVec_of_mem_simplexHyperplane
    (Convex.probSimplex_subset_simplexHyperplane _ (Convex.probSimplexInt_subset_probSimplex _ hx))
  obtain ⟨h0, h1, hsub⟩ := hPS.finTwo_subderiv
    (fun _ hz ↦ Convex.probSimplex_subset_simplexHyperplane _
      (Convex.probSimplexInt_subset_probSimplex _ hz)) hx
  have hx1 : x 1 ∈ Ioo (0 : ℝ) 1 := binaryVec_mem_probSimplexInt_iff.mp (hx_eq ▸ hx)
  have hstep : ∀ t, x 1 + t ∈ Ioo (0 : ℝ) 1 → h (x 1) + (PS 1 x - PS 0 x) * t ≤ h (x 1 + t) :=
    fun t ht ↦ by
      have hst := hsub (binaryVec (x 1 + t)) (binaryVec_mem_probSimplexInt_iff.mpr ht)
      simp only [binaryVec_one] at hst; simpa [h, ← hx_eq] using hst
  have h_le_right : PS 1 x - PS 0 x ≤ d := by
    have htend : Tendsto (fun t ↦ (h (x 1 + t) - h (x 1)) / t) (𝓝[>] 0) (𝓝 d) := by
      simpa [h, slope_fun_def, div_eq_inv_mul] using
        hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx1.2)] with t ht
    rw [le_div_iff₀ ht.1]; linarith [hstep t ⟨by linarith [hx1.1, ht.1], by linarith [ht.2]⟩]
  have h_left_le : d ≤ PS 1 x - PS 0 x := by
    have htend : Tendsto (fun t ↦ (h (x 1 + t) - h (x 1)) / t) (𝓝[<] 0) (𝓝 d) := by
      simpa [h, slope_fun_def, div_eq_inv_mul] using
        hd.tendsto_slope_zero.mono_left (nhdsLT_le_nhdsNE 0)
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hx1.1)] with t ht
    rw [div_le_iff_of_neg ht.2]; linarith [hstep t ⟨by linarith [ht.1], by linarith [hx1.2, ht.2]⟩]
  have hd_eq : PS 1 x - PS 0 x = d := le_antisymm h_le_right h_left_le
  exact ⟨hd_eq, by rw [h0, hd_eq], by rw [h1, hd_eq]⟩
/-- Binary Savage converse on `Fin 2`. -/
theorem isProperScoringRuleOn_finTwo_of_subderiv {T : Set ℝ} {h d : ℝ → ℝ}
    (hd : ∀ p ∈ T, ∀ q ∈ T, h p + d p * (q - p) ≤ h q) :
    let PS : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ω x ↦ h (x 1) + d (x 1) * ((if ω = 1 then (1 : ℝ) else 0) - x 1)
    IsProperScoringRuleOn {x ∈ Convex.simplexHyperplane (Fin 2) | x 1 ∈ T} PS ∧
      ∀ x ∈ {x ∈ Convex.simplexHyperplane (Fin 2) | x 1 ∈ T}, expectedScore PS x = h (x 1) := by
  intro PS; let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ h (x 1)
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[0, d (x 1)]
  have hPS_eq : PS = savageScore H g := by
    ext ω x; fin_cases ω <;>
      simp [PS, savageScore_def, H, g, PiLp.inner_apply, Fin.sum_univ_two, PiLp.single_apply,
        mul_comm]
  rw [hPS_eq]
  refine isProperScoringRuleOn_savageScore
    (S := {x ∈ Convex.simplexHyperplane (Fin 2) | x 1 ∈ T})
    (fun x hx ↦ hx.1) fun x hx y hy ↦ ?_
  have hinner : ⟪g x, y - x⟫_ℝ = d (x 1) * (y 1 - x 1) := by
    simp [g, PiLp.inner_apply, Fin.sum_univ_two]; ring
  rw [hinner]; exact hd (x 1) hx.2 (y 1) hy.2

end ProperScoring

/-! ### 3. Standard Proper Scoring Rule Potentials -/

section StandardPotentials
variable (Ω : Type*) [Fintype Ω]

/-- Normalized quadratic (Brier) potential on `EuclideanSpace ℝ Ω`. -/
def quadScoringGen (x : EuclideanSpace ℝ Ω) : ℝ :=
  (Fintype.card Ω : ℝ) / ((Fintype.card Ω : ℝ) - 1) * ‖x - Convex.simplexBarycenter Ω‖ ^ 2
/-- Normalized spherical potential on `EuclideanSpace ℝ Ω`. -/
def sphericalScoringGen (x : EuclideanSpace ℝ Ω) : ℝ :=
  (√(Fintype.card Ω : ℝ) / (√(Fintype.card Ω : ℝ) - 1)) * ‖x‖ - 1 / (√(Fintype.card Ω : ℝ) - 1)
/-- Normalized negative-entropy (logarithmic) potential on `EuclideanSpace ℝ Ω`, expressed via
`Convex.negEntropy`. -/
def logScoringGen (x : EuclideanSpace ℝ Ω) : ℝ :=
  (Real.log (Fintype.card Ω : ℝ))⁻¹ * Convex.negEntropy x + 1
variable {Ω}
lemma quadScoringGen_def (x : EuclideanSpace ℝ Ω) : quadScoringGen Ω x =
    (Fintype.card Ω : ℝ) / ((Fintype.card Ω : ℝ) - 1) * ‖x - Convex.simplexBarycenter Ω‖ ^ 2 := by
  rw [quadScoringGen]
lemma sphericalScoringGen_def (x : EuclideanSpace ℝ Ω) : sphericalScoringGen Ω x =
    (√(Fintype.card Ω : ℝ) / (√(Fintype.card Ω : ℝ) - 1)) * ‖x‖ -
      1 / (√(Fintype.card Ω : ℝ) - 1) := by rw [sphericalScoringGen]
lemma logScoringGen_def (x : EuclideanSpace ℝ Ω) : logScoringGen Ω x =
    (Real.log (Fintype.card Ω : ℝ))⁻¹ * Convex.negEntropy x + 1 := by rw [logScoringGen]
lemma logScoringGen_eq_sum (x : EuclideanSpace ℝ Ω) : logScoringGen Ω x =
    (Real.log (Fintype.card Ω : ℝ))⁻¹ * (∑ ω, x ω * Real.log (x ω)) + 1 := by
  rw [logScoringGen_def, Convex.negEntropy_def]
private lemma one_lt_card_of_two_le (hcard : 2 ≤ Fintype.card Ω) :
    (1 : ℝ) < Fintype.card Ω := by exact_mod_cast (by omega : 1 < Fintype.card Ω)
private lemma one_lt_sqrt_card_of_two_le (hcard : 2 ≤ Fintype.card Ω) :
    1 < √(Fintype.card Ω : ℝ) :=
  Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (one_lt_card_of_two_le hcard)
private lemma norm_sq_sub_barycenter {x : EuclideanSpace ℝ Ω} (hx : x ∈ Convex.simplexHyperplane Ω)
    (hcard : 0 < Fintype.card Ω) :
    ‖x - Convex.simplexBarycenter Ω‖ ^ 2 = ‖x‖ ^ 2 - (Fintype.card Ω : ℝ)⁻¹ := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, Convex.simplexBarycenter_apply, sub_sq, sum_add_distrib,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hsum : ∑ ω, 2 * x ω * (Fintype.card Ω : ℝ)⁻¹ = 2 * (Fintype.card Ω : ℝ)⁻¹ := by
    rw [show (∑ ω, 2 * x ω * (Fintype.card Ω : ℝ)⁻¹) = (2 * (Fintype.card Ω : ℝ)⁻¹) * ∑ ω, x ω
      from by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
      Convex.mem_simplexHyperplane_iff.mp hx, mul_one]
  rw [hsum]; field_simp; ring
private lemma norm_barycenter [Nonempty Ω] :
    ‖Convex.simplexBarycenter Ω‖ = (√(Fintype.card Ω : ℝ))⁻¹ := by
  have hcard : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  rw [EuclideanSpace.norm_eq]
  simp only [Convex.simplexBarycenter_apply, Real.norm_eq_abs, sq_abs, sum_const, card_univ,
    nsmul_eq_mul]
  rw [show (Fintype.card Ω : ℝ) * ((Fintype.card Ω : ℝ)⁻¹) ^ 2 = (Fintype.card Ω : ℝ)⁻¹ by
    field_simp, Real.sqrt_inv]
private lemma norm_sq_single_sub [DecidableEq Ω] (ω : Ω) (x : EuclideanSpace ℝ Ω) :
    ‖EuclideanSpace.single ω (1 : ℝ) - x‖ ^ 2 = 1 - 2 * x ω + ‖x‖ ^ 2 := by
  rw [norm_sub_sq_real, show ‖EuclideanSpace.single ω (1 : ℝ)‖ = 1 by simp,
    EuclideanSpace.inner_single_left, map_one, one_mul]; ring
@[simp, grind =] lemma quadScoringGen_barycenter :
    quadScoringGen Ω (Convex.simplexBarycenter Ω) = 0 := by simp [quadScoringGen_def]
@[simp, grind =] lemma quadScoringGen_single [DecidableEq Ω] (hcard : 2 ≤ Fintype.card Ω) (ω : Ω) :
    quadScoringGen Ω (EuclideanSpace.single ω 1) = 1 := by
  set n : ℝ := (Fintype.card Ω : ℝ); have h1 : 1 < n := one_lt_card_of_two_le hcard
  have hsingle : ‖EuclideanSpace.single ω (1 : ℝ)‖ = 1 := by simp
  rw [quadScoringGen_def, norm_sq_sub_barycenter
    (Convex.probSimplex_subset_simplexHyperplane Ω (PaperLib.Convex.single_mem_probSimplex ω))
    (by omega),
    hsingle, one_pow, show (Fintype.card Ω : ℝ) = n from rfl]
  field_simp [show n - 1 ≠ 0 by linarith, show n ≠ 0 by linarith]
theorem quadScoringGen_mem_Icc (hcard : 2 ≤ Fintype.card Ω) {x : EuclideanSpace ℝ Ω}
    (hx : x ∈ Convex.probSimplex Ω) : quadScoringGen Ω x ∈ Icc 0 1 := by
  set n : ℝ := (Fintype.card Ω : ℝ); have h1 : 1 < n := one_lt_card_of_two_le hcard
  have hcoeff : 0 < n / (n - 1) := div_pos (by linarith) (by linarith)
  refine ⟨mul_nonneg hcoeff.le (sq_nonneg _), ?_⟩
  rw [quadScoringGen_def, norm_sq_sub_barycenter (Convex.probSimplex_subset_simplexHyperplane Ω hx)
    (by omega), show (Fintype.card Ω : ℝ) = n from rfl]
  have hnorm := PaperLib.Convex.norm_sq_le_one_of_mem_probSimplex hx
  have hle : n / (n - 1) * (‖x‖ ^ 2 - n⁻¹) ≤ n / (n - 1) * (1 - n⁻¹) := by gcongr
  refine hle.trans_eq ?_; field_simp [show n - 1 ≠ 0 by linarith, show n ≠ 0 by linarith]
lemma quadScoringGen_eq_zero_iff (hcard : 2 ≤ Fintype.card Ω) (x : EuclideanSpace ℝ Ω) :
    quadScoringGen Ω x = 0 ↔ x = Convex.simplexBarycenter Ω := by
  set n : ℝ := (Fintype.card Ω : ℝ); have h1 : 1 < n := one_lt_card_of_two_le hcard
  have hcoeff : n / (n - 1) ≠ 0 := div_ne_zero (by linarith) (by linarith)
  rw [quadScoringGen_def, show (Fintype.card Ω : ℝ) = n from rfl]; simp [hcoeff, sub_eq_zero]
private lemma strictConvexOn_norm_sq :
    StrictConvexOn ℝ univ (fun x : EuclideanSpace ℝ Ω ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ha, abs_of_pos hb, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    have ha' : a * ‖x‖ ^ 2 = a * (a + b) * ‖x‖ ^ 2 := by rw [hab]; ring
    have hb' : b * ‖y‖ ^ 2 = b * (a + b) * ‖y‖ ^ 2 := by rw [hab]; ring
    linarith
  simp only [smul_eq_mul]; linarith
theorem strictConvexOn_quadScoringGen_univ (hcard : 2 ≤ Fintype.card Ω) :
    StrictConvexOn ℝ univ (quadScoringGen Ω) := by
  set n : ℝ := (Fintype.card Ω : ℝ); have h1 : 1 < n := one_lt_card_of_two_le hcard
  have hcoeff : 0 < n / (n - 1) := div_pos (by linarith) (by linarith)
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hdiff : (a • x + b • y) - Convex.simplexBarycenter Ω =
      a • (x - Convex.simplexBarycenter Ω) + b • (y - Convex.simplexBarycenter Ω) := by
    have hb_eq : Convex.simplexBarycenter Ω =
        a • Convex.simplexBarycenter Ω + b • Convex.simplexBarycenter Ω := by
      rw [← add_smul, hab, one_smul]
    nth_rw 1 [hb_eq]; simp only [smul_sub]; abel
  have hlt := strictConvexOn_norm_sq.2 (Set.mem_univ (x - Convex.simplexBarycenter Ω))
    (Set.mem_univ (y - Convex.simplexBarycenter Ω)) (fun h ↦ hxy (sub_left_inj.mp h)) ha hb hab
  dsimp only at hlt; simp only [quadScoringGen_def, hdiff, smul_eq_mul] at hlt ⊢
  nlinarith [mul_lt_mul_of_pos_left hlt hcoeff]
theorem strictConvexOn_quadScoringGen (hcard : 2 ≤ Fintype.card Ω) :
    StrictConvexOn ℝ (Convex.probSimplex Ω) (quadScoringGen Ω) :=
  (strictConvexOn_quadScoringGen_univ hcard).subset (Set.subset_univ _)
    (Convex.convex_probSimplex Ω)
theorem convexOn_quadScoringGen (hcard : 2 ≤ Fintype.card Ω) :
    ConvexOn ℝ (Convex.probSimplex Ω) (quadScoringGen Ω) :=
  (strictConvexOn_quadScoringGen hcard).convexOn
theorem contDiffOn_quadScoringGen : ContDiffOn ℝ ⊤ (quadScoringGen Ω) univ := by
  rw [show quadScoringGen Ω = fun x ↦ ((Fintype.card Ω : ℝ) / ((Fintype.card Ω : ℝ) - 1)) *
      ‖x - Convex.simplexBarycenter Ω‖ ^ 2 from funext quadScoringGen_def]
  exact (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contDiffOn
lemma quadScoringGen_finTwo {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Convex.simplexHyperplane (Fin 2)) : quadScoringGen (Fin 2) x = (2 * x 1 - 1) ^ 2 := by
  have hx0 : x 0 = 1 - x 1 := by
    rw [Convex.mem_simplexHyperplane_iff, Fin.sum_univ_two] at hx; linarith
  rw [quadScoringGen_def, EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, PiLp.sub_apply,
    Convex.simplexBarycenter_apply, hx0]; ring
@[simp, grind =] lemma sphericalScoringGen_barycenter (hcard : 2 ≤ Fintype.card Ω) :
    sphericalScoringGen Ω (Convex.simplexBarycenter Ω) = 0 := by
  have : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  have h1 := one_lt_sqrt_card_of_two_le hcard; rw [sphericalScoringGen_def, norm_barycenter]
  field_simp [show √(Fintype.card Ω : ℝ) ≠ 0 by linarith,
    show √(Fintype.card Ω : ℝ) - 1 ≠ 0 by linarith]; ring
@[simp, grind =] lemma sphericalScoringGen_single [DecidableEq Ω] (hcard : 2 ≤ Fintype.card Ω)
    (ω : Ω) : sphericalScoringGen Ω (EuclideanSpace.single ω 1) = 1 := by
  have h1 := one_lt_sqrt_card_of_two_le hcard
  rw [sphericalScoringGen_def, show ‖EuclideanSpace.single ω (1 : ℝ)‖ = 1 by simp, mul_one]
  field_simp [show √(Fintype.card Ω : ℝ) - 1 ≠ 0 by linarith]
lemma inv_sqrt_card_le_norm_of_mem_simplexHyperplane (hcard : 2 ≤ Fintype.card Ω)
    {x : EuclideanSpace ℝ Ω} (hx : x ∈ Convex.simplexHyperplane Ω) :
    (√(Fintype.card Ω : ℝ))⁻¹ ≤ ‖x‖ := by
  have hsq : (Fintype.card Ω : ℝ)⁻¹ ≤ ‖x‖ ^ 2 := by
    nlinarith [norm_sq_sub_barycenter hx (by omega), sq_nonneg ‖x - Convex.simplexBarycenter Ω‖]
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_inv]; exact Real.sqrt_le_sqrt hsq
theorem sphericalScoringGen_mem_Icc (hcard : 2 ≤ Fintype.card Ω) {x : EuclideanSpace ℝ Ω}
    (hx : x ∈ Convex.probSimplex Ω) : sphericalScoringGen Ω x ∈ Icc 0 1 := by
  set s := √(Fintype.card Ω : ℝ); have h1 : 1 < s := one_lt_sqrt_card_of_two_le hcard
  have hden : 0 < s - 1 := sub_pos.mpr h1
  have hcoeff : 0 < s / (s - 1) := div_pos (by linarith) hden
  have hlow := inv_sqrt_card_le_norm_of_mem_simplexHyperplane hcard
    (Convex.probSimplex_subset_simplexHyperplane Ω hx)
  have hhigh := PaperLib.Convex.norm_le_one_of_mem_probSimplex hx
  rw [mem_Icc, sphericalScoringGen_def]; constructor
  · have hmul : (s / (s - 1)) * s⁻¹ ≤ (s / (s - 1)) * ‖x‖ := by gcongr
    have hid : (s / (s - 1)) * s⁻¹ = 1 / (s - 1) := by field_simp [show s ≠ 0 by linarith]
    linarith
  · have hmul : (s / (s - 1)) * ‖x‖ ≤ (s / (s - 1)) * 1 := by gcongr
    have hid : (s / (s - 1)) * 1 - 1 / (s - 1) = 1 := by field_simp [hden.ne']
    linarith
lemma sphericalScoringGen_eq_zero_iff (hcard : 2 ≤ Fintype.card Ω)
    {x : EuclideanSpace ℝ Ω} (hx : x ∈ Convex.simplexHyperplane Ω) :
    sphericalScoringGen Ω x = 0 ↔ x = Convex.simplexBarycenter Ω := by
  set s := √(Fintype.card Ω : ℝ); have h1 : 1 < s := one_lt_sqrt_card_of_two_le hcard
  have hden : s - 1 ≠ 0 := by linarith
  have hs0 : s ≠ 0 := by linarith
  constructor
  · intro heq; rw [sphericalScoringGen_def] at heq
    have hnorm : ‖x‖ = s⁻¹ := by
      have hs_eq : √(Fintype.card Ω : ℝ) = s := rfl; rw [hs_eq] at heq
      field_simp [hden] at heq; field_simp [hs0]; linarith
    have h0sq : ‖x - Convex.simplexBarycenter Ω‖ ^ 2 = 0 := by
      rw [norm_sq_sub_barycenter hx (by omega), hnorm, inv_pow]
      simp [s, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Fintype.card Ω)]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0sq))
  · rintro rfl; exact sphericalScoringGen_barycenter hcard
theorem convexOn_sphericalScoringGen_univ (hcard : 2 ≤ Fintype.card Ω) :
    ConvexOn ℝ univ (sphericalScoringGen Ω) := by
  set s := √(Fintype.card Ω : ℝ); have h1 : 1 < s := one_lt_sqrt_card_of_two_le hcard
  have hcoeff : 0 ≤ s / (s - 1) := div_nonneg (by linarith) (by linarith)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb])
  have hmul := mul_le_mul_of_nonneg_left htri hcoeff
  simp only [sphericalScoringGen_def, smul_eq_mul]
  calc s / (s - 1) * ‖a • x + b • y‖ - 1 / (s - 1)
      ≤ s / (s - 1) * (a * ‖x‖ + b * ‖y‖) - (a + b) * (1 / (s - 1)) := by
          rw [hab, one_mul]; linarith
    _ = _ := by ring
theorem convexOn_sphericalScoringGen (hcard : 2 ≤ Fintype.card Ω) :
    ConvexOn ℝ (Convex.probSimplex Ω) (sphericalScoringGen Ω) :=
  (convexOn_sphericalScoringGen_univ hcard).subset (Set.subset_univ _) (Convex.convex_probSimplex Ω)
theorem contDiffOn_sphericalScoringGen : ContDiffOn ℝ ⊤ (sphericalScoringGen Ω) {x | x ≠ 0} := by
  rw [show sphericalScoringGen Ω = fun x ↦ (√(Fintype.card Ω : ℝ) /
      (√(Fintype.card Ω : ℝ) - 1)) * ‖x‖ - 1 / (√(Fintype.card Ω : ℝ) - 1) from
    funext sphericalScoringGen_def]
  exact (contDiffOn_const.mul (fun _ hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt)).sub
    contDiffOn_const
lemma sphericalScoringGen_finTwo {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Convex.simplexHyperplane (Fin 2)) :
    sphericalScoringGen (Fin 2) x =
      (√2 / (√2 - 1)) * √((1 - x 1) ^ 2 + x 1 ^ 2) - 1 / (√2 - 1) := by
  have hx0 : x 0 = 1 - x 1 := by
    rw [Convex.mem_simplexHyperplane_iff, Fin.sum_univ_two] at hx; linarith
  have hnorm : ‖x‖ = √((1 - x 1) ^ 2 + x 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, hx0]
  simp only [sphericalScoringGen_def, Fintype.card_fin, Nat.cast_ofNat, hnorm]
@[simp, grind =] lemma logScoringGen_barycenter (hcard : 2 ≤ Fintype.card Ω) :
    logScoringGen Ω (Convex.simplexBarycenter Ω) = 0 := by
  have h1 := one_lt_card_of_two_le hcard; have hpos : (0 : ℝ) < Fintype.card Ω := by linarith
  have hlog := (Real.log_pos h1).ne'; rw [logScoringGen_eq_sum]
  simp only [Convex.simplexBarycenter_apply, sum_const, card_univ, nsmul_eq_mul, Real.log_inv]
  field_simp [hpos.ne', hlog]; ring
@[simp, grind =] lemma logScoringGen_single [DecidableEq Ω] (ω : Ω) :
    logScoringGen Ω (EuclideanSpace.single ω 1) = 1 := by
  rw [logScoringGen_eq_sum]
  have hsum : ∑ ω', (EuclideanSpace.single ω (1 : ℝ)) ω' *
      Real.log ((EuclideanSpace.single ω (1 : ℝ)) ω') = 0 :=
    sum_eq_zero fun ω' _ ↦ by by_cases h : ω' = ω <;> simp [PiLp.single_apply, h]
  rw [hsum, mul_zero, zero_add]
theorem strictConvexOn_logScoringGen_nonneg (hcard : 2 ≤ Fintype.card Ω) :
    StrictConvexOn ℝ {x : EuclideanSpace ℝ Ω | ∀ ω, 0 ≤ x ω} (logScoringGen Ω) := by
  have hinv := inv_pos.mpr (Real.log_pos (one_lt_card_of_two_le hcard))
  refine ⟨fun _ hx _ hy _ _ ha hb _ ω ↦ add_nonneg (mul_nonneg ha (hx ω)) (mul_nonneg hb (hy ω)),
    fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨ω₀, hne⟩ : ∃ ω₀, x ω₀ ≠ y ω₀ := by by_contra! h; exact hxy (PiLp.ext h)
  have hsum_lt : ∑ ω, (a • x + b • y) ω * Real.log ((a • x + b • y) ω) <
      a * (∑ ω, x ω * Real.log (x ω)) + b * (∑ ω, y ω * Real.log (y ω)) := by
    have hs := sum_lt_sum (fun ω _ ↦ by
      simpa [smul_eq_mul] using
        Real.strictConvexOn_mul_log.convexOn.2 (hx ω) (hy ω) ha.le hb.le hab)
      ⟨ω₀, Finset.mem_univ ω₀, by
        simpa [smul_eq_mul] using Real.strictConvexOn_mul_log.2 (hx ω₀) (hy ω₀) hne ha hb hab⟩
    have heq : ∑ i, (a * (x i * Real.log (x i)) + b * (y i * Real.log (y i))) =
        a * (∑ ω, x ω * Real.log (x ω)) + b * (∑ ω, y ω * Real.log (y ω)) := by
      simp [sum_add_distrib, ← mul_sum]
    change ∑ i, (a * x i + b * y i) * Real.log (a * x i + b * y i) < _
    linarith [hs, heq]
  simp only [logScoringGen_eq_sum, smul_eq_mul]
  have hmul := mul_lt_mul_of_pos_left hsum_lt hinv; have h1 : (1 : ℝ) = a + b := hab.symm; linarith
theorem strictConvexOn_logScoringGen (hcard : 2 ≤ Fintype.card Ω) :
    StrictConvexOn ℝ (Convex.probSimplex Ω) (logScoringGen Ω) :=
  (strictConvexOn_logScoringGen_nonneg hcard).subset
    (fun _ hx ↦ (Convex.mem_probSimplex_iff.1 hx).1) (Convex.convex_probSimplex Ω)
theorem convexOn_logScoringGen (hcard : 2 ≤ Fintype.card Ω) :
    ConvexOn ℝ (Convex.probSimplex Ω) (logScoringGen Ω) :=
  (strictConvexOn_logScoringGen hcard).convexOn
theorem logScoringGen_eq_zero_iff (hcard : 2 ≤ Fintype.card Ω) {x : EuclideanSpace ℝ Ω}
    (hx : x ∈ Convex.probSimplex Ω) : logScoringGen Ω x = 0 ↔ x = Convex.simplexBarycenter Ω := by
  have hx' := Convex.mem_probSimplex_iff.1 hx
  have h1 := one_lt_card_of_two_le hcard; have hpos : (0 : ℝ) < Fintype.card Ω := by linarith
  have hsum_inv : ∑ _ : Ω, (Fintype.card Ω : ℝ)⁻¹ = 1 := by
    simp [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  constructor
  · intro heq; by_contra hne
    have hlt := Real.strictConvexOn_mul_log.map_sum_lt (fun _ _ ↦ inv_pos.mpr hpos) hsum_inv
      (fun ω _ ↦ hx'.1 ω) (by
        by_contra hcon; push Not at hcon; apply hne; ext ω
        have hconst : ∀ ω', x ω' = x ω :=
          fun ω' ↦ hcon ω' (Finset.mem_univ _) ω (Finset.mem_univ _)
        simpa [Convex.simplexBarycenter_apply] using eq_inv_of_mul_eq_one_right
          (by simpa [hconst, sum_const, nsmul_eq_mul] using hx'.2 : (Fintype.card Ω : ℝ) * x ω = 1))
    simp only [smul_eq_mul, ← mul_sum, hx'.2, mul_one, Real.log_inv] at hlt
    have hlog := Real.log_pos h1; have h' := mul_lt_mul_of_pos_left hlt hpos
    rw [show (Fintype.card Ω : ℝ) * ((Fintype.card Ω : ℝ)⁻¹ * -Real.log (Fintype.card Ω : ℝ)) =
        -Real.log (Fintype.card Ω : ℝ) by field_simp [hpos.ne'],
      ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h'
    rw [logScoringGen_eq_sum] at heq
    have h0 := mul_lt_mul_of_pos_left h' (inv_pos.mpr hlog)
    rw [mul_neg, inv_mul_cancel₀ hlog.ne'] at h0; linarith
  · rintro rfl; exact logScoringGen_barycenter hcard
theorem logScoringGen_mem_Icc (hcard : 2 ≤ Fintype.card Ω) {x : EuclideanSpace ℝ Ω}
    (hx : x ∈ Convex.probSimplex Ω) : logScoringGen Ω x ∈ Icc 0 1 := by
  have : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  have hlog := Real.log_pos (one_lt_card_of_two_le hcard); rw [mem_Icc, logScoringGen_def]
  constructor
  · have h0 := mul_le_mul_of_nonneg_left (Convex.neg_log_card_le_negEntropy hx)
      (inv_pos.mpr hlog).le
    rw [mul_neg, inv_mul_cancel₀ hlog.ne'] at h0; linarith
  · linarith [mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hlog).le (Convex.negEntropy_le_zero hx)]
theorem contDiffOn_logScoringGen : ContDiffOn ℝ ⊤ (logScoringGen Ω) {x | ∀ ω, 0 < x ω} := by
  rw [show logScoringGen Ω = fun x ↦ (Real.log (Fintype.card Ω : ℝ))⁻¹ *
      (∑ ω, x ω * Real.log (x ω)) + 1 from funext logScoringGen_eq_sum]
  have hc : ∀ ω : Ω, ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ Ω ↦ x ω) {x | ∀ ω, 0 < x ω} :=
    fun ω ↦ ((EuclideanSpace.proj (𝕜 := ℝ) ω).contDiff.contDiffOn : ContDiffOn ℝ ⊤ _ _)
  exact (contDiffOn_const.mul (ContDiffOn.sum fun ω _ ↦ (hc ω).mul
    (Real.contDiffOn_log.comp (hc ω) fun _ hx ↦ (hx ω).ne'))).add contDiffOn_const
lemma logScoringGen_finTwo {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Convex.simplexHyperplane (Fin 2)) :
    logScoringGen (Fin 2) x =
      (Real.log 2)⁻¹ * ((1 - x 1) * Real.log (1 - x 1) + x 1 * Real.log (x 1)) + 1 := by
  have hx0 : x 0 = 1 - x 1 := by
    rw [Convex.mem_simplexHyperplane_iff, Fin.sum_univ_two] at hx; linarith
  simp [logScoringGen_eq_sum, Fin.sum_univ_two, hx0]
variable (Ω)
/-- Normalized quadratic scoring rule corresponding to `quadScoringGen Ω`. -/
def quadScoringRule [DecidableEq Ω] (ω : Ω) (x : EuclideanSpace ℝ Ω) : ℝ :=
  1 - (Fintype.card Ω : ℝ) / ((Fintype.card Ω : ℝ) - 1) *
    ‖EuclideanSpace.single ω (1 : ℝ) - x‖ ^ 2
/-- Spherical proper scoring rule corresponding to `sphericalScoringGen Ω`. -/
def sphericalScoringRule (ω : Ω) (x : EuclideanSpace ℝ Ω) : ℝ :=
  (√(Fintype.card Ω : ℝ) / (√(Fintype.card Ω : ℝ) - 1)) * (x ω / ‖x‖) -
    1 / (√(Fintype.card Ω : ℝ) - 1)
/-- Normalized logarithmic proper scoring rule corresponding to `logScoringGen Ω`. -/
def logScoringRule (ω : Ω) (x : EuclideanSpace ℝ Ω) : ℝ :=
  (Real.log (Fintype.card Ω : ℝ))⁻¹ * Real.log (x ω) + 1
variable {Ω}
lemma quadScoringRule_def [DecidableEq Ω] (ω : Ω) (x : EuclideanSpace ℝ Ω) :
    quadScoringRule Ω ω x = 1 - (Fintype.card Ω : ℝ) / ((Fintype.card Ω : ℝ) - 1) *
      ‖EuclideanSpace.single ω (1 : ℝ) - x‖ ^ 2 := by rw [quadScoringRule]
lemma sphericalScoringRule_def (ω : Ω) (x : EuclideanSpace ℝ Ω) :
    sphericalScoringRule Ω ω x =
      (√(Fintype.card Ω : ℝ) / (√(Fintype.card Ω : ℝ) - 1)) * (x ω / ‖x‖) -
        1 / (√(Fintype.card Ω : ℝ) - 1) := by rw [sphericalScoringRule]
lemma logScoringRule_def (ω : Ω) (x : EuclideanSpace ℝ Ω) :
    logScoringRule Ω ω x = (Real.log (Fintype.card Ω : ℝ))⁻¹ * Real.log (x ω) + 1 := by
  rw [logScoringRule]
lemma quadScoringRule_eq_savageScore [DecidableEq Ω] (hcard : 2 ≤ Fintype.card Ω) (ω : Ω)
    {x : EuclideanSpace ℝ Ω} (hx : x ∈ Convex.simplexHyperplane Ω) :
    quadScoringRule Ω ω x = savageScore (quadScoringGen Ω) (fun y ↦
      (2 * ((Fintype.card Ω : ℝ) / ((Fintype.card Ω : ℝ) - 1))) •
        (y - Convex.simplexBarycenter Ω)) ω x := by
  have h1 := one_lt_card_of_two_le hcard; have hn : (Fintype.card Ω : ℝ) ≠ 0 := by linarith
  have hn1 : (Fintype.card Ω : ℝ) - 1 ≠ 0 := by linarith
  have hb_x : ⟪Convex.simplexBarycenter Ω, x⟫_ℝ = (Fintype.card Ω : ℝ)⁻¹ := by
    simp only [PiLp.inner_apply, Convex.simplexBarycenter_apply, RCLike.inner_apply, conj_trivial]
    calc ∑ i, x i * (Fintype.card Ω : ℝ)⁻¹ = (Fintype.card Ω : ℝ)⁻¹ * ∑ i, x i := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = (Fintype.card Ω : ℝ)⁻¹ := by rw [Convex.mem_simplexHyperplane_iff.mp hx, mul_one]
  have hinner_single : ⟪x - Convex.simplexBarycenter Ω, EuclideanSpace.single ω 1 - x⟫_ℝ =
      x ω - ‖x‖ ^ 2 := by
    rw [inner_sub_right, inner_sub_left, inner_sub_left, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_right, Convex.simplexBarycenter_apply, conj_trivial, conj_trivial,
      one_mul, one_mul, real_inner_self_eq_norm_sq, hb_x]; ring
  rw [quadScoringRule_def, savageScore_def, quadScoringGen_def, real_inner_smul_left,
    norm_sq_sub_barycenter hx (by omega), norm_sq_single_sub, hinner_single]
  field_simp [hn, hn1]; ring
theorem isStrictlyProperScoringRule_quadScoringRule [DecidableEq Ω] (hcard : 2 ≤ Fintype.card Ω) :
    IsStrictlyProperScoringRule (quadScoringRule Ω) ∧
      ∀ x ∈ Convex.probSimplex Ω, expectedScore (quadScoringRule Ω) x = quadScoringGen Ω x := by
  have h1 := one_lt_card_of_two_le hcard
  have hcoeff : 0 < (Fintype.card Ω : ℝ) / ((Fintype.card Ω : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  set c := (Fintype.card Ω : ℝ) / ((Fintype.card Ω : ℝ) - 1)
  have hid : ∀ x y : EuclideanSpace ℝ Ω, ‖y - Convex.simplexBarycenter Ω‖ ^ 2 -
      ‖x - Convex.simplexBarycenter Ω‖ ^ 2 - 2 * ⟪x - Convex.simplexBarycenter Ω, y - x⟫_ℝ =
      ‖y - x‖ ^ 2 := fun x y ↦ by
    rw [show y - Convex.simplexBarycenter Ω = (x - Convex.simplexBarycenter Ω) + (y - x) by abel,
      norm_add_sq_real]; ring
  have hg : ∀ x ∈ Convex.probSimplex Ω, ∀ y ∈ Convex.probSimplex Ω,
      quadScoringGen Ω x + ⟪(2 * c) • (x - Convex.simplexBarycenter Ω), y - x⟫_ℝ ≤
        quadScoringGen Ω y := fun x _ y _ ↦ by
    rw [quadScoringGen_def, quadScoringGen_def, real_inner_smul_left]
    nlinarith [hid x y, mul_nonneg hcoeff.le (sq_nonneg ‖y - x‖)]
  have hg_strict : ∀ x ∈ Convex.probSimplex Ω, ∀ y ∈ Convex.probSimplex Ω, x ≠ y →
      quadScoringGen Ω x + ⟪(2 * c) • (x - Convex.simplexBarycenter Ω), y - x⟫_ℝ <
        quadScoringGen Ω y := fun x _ y _ hxy ↦ by
    have hpos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm))
    rw [quadScoringGen_def, quadScoringGen_def, real_inner_smul_left]
    nlinarith [hid x y, mul_pos hcoeff hpos]
  obtain ⟨hPS, hexp⟩ := isStrictlyProperScoringRuleOn_savageScore
    (Convex.probSimplex_subset_simplexHyperplane Ω) hg hg_strict
  have hcong : ∀ x ∈ Convex.probSimplex Ω, ∀ ω, quadScoringRule Ω ω x =
      savageScore (quadScoringGen Ω) (fun y ↦ (2 * c) • (y - Convex.simplexBarycenter Ω)) ω x :=
    fun x hx ω ↦
      quadScoringRule_eq_savageScore hcard ω (Convex.probSimplex_subset_simplexHyperplane Ω hx)
  exact ⟨fun x hx y hy ↦ by simp only [hcong x hx, hcong y hy]; exact hPS x hx y hy,
    fun x hx ↦ by rw [expectedScore_def]; simp only [hcong x hx]; exact hexp x hx⟩
theorem isStrictlyProperScoringRule_sphericalScoringRule (hcard : 2 ≤ Fintype.card Ω) :
    IsStrictlyProperScoringRule (sphericalScoringRule Ω) ∧
      ∀ x ∈ Convex.probSimplex Ω,
        expectedScore (sphericalScoringRule Ω) x = sphericalScoringGen Ω x := by
  have h1 := one_lt_sqrt_card_of_two_le hcard
  have hcoeff : 0 < √(Fintype.card Ω : ℝ) / (√(Fintype.card Ω : ℝ) - 1) :=
    div_pos (by linarith) (sub_pos.mpr h1)
  have hsum_eq : ∀ {x y : EuclideanSpace ℝ Ω}, x ∈ Convex.probSimplex Ω →
      y ∈ Convex.probSimplex Ω → ∑ ω, x ω * sphericalScoringRule Ω ω y =
        (√(Fintype.card Ω : ℝ) / (√(Fintype.card Ω : ℝ) - 1)) * (⟪x, y⟫_ℝ / ‖y‖) -
          1 / (√(Fintype.card Ω : ℝ) - 1) := fun {x y} hx _ ↦ by
    have hinner : ∑ ω, x ω * (y ω / ‖y‖) = ⟪x, y⟫_ℝ / ‖y‖ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sum_div]
      exact sum_congr rfl fun ω _ ↦ by ring
    simp only [sphericalScoringRule_def, mul_sub, sum_sub_distrib, ← sum_mul,
      (Convex.mem_probSimplex_iff.1 hx).2, one_mul]
    congr 1; rw [← hinner, mul_sum]; exact sum_congr rfl fun ω _ ↦ by ring
  have hexp : ∀ x ∈ Convex.probSimplex Ω,
      expectedScore (sphericalScoringRule Ω) x = sphericalScoringGen Ω x := fun x hx ↦ by
    rw [expectedScore_def, hsum_eq hx hx, real_inner_self_eq_norm_sq, sq,
      mul_div_cancel_right₀ _ (PaperLib.Convex.norm_pos_of_mem_probSimplex hx).ne',
      sphericalScoringGen_def]
  refine ⟨isStrictlyProperScoringRuleOn_iff_lt.mpr fun x hx y hy hxy ↦ ?_, hexp⟩
  rw [hsum_eq hx hy, hsum_eq hx hx, real_inner_self_eq_norm_sq, sq,
    mul_div_cancel_right₀ _ (PaperLib.Convex.norm_pos_of_mem_probSimplex hx).ne']
  have hy_pos := PaperLib.Convex.norm_pos_of_mem_probSimplex hy
  have hx_pos := PaperLib.Convex.norm_pos_of_mem_probSimplex hx
  have hcs : ⟪x, y⟫_ℝ < ‖x‖ * ‖y‖ := (real_inner_le_norm x y).lt_of_ne fun heq ↦ hxy <| by
    have h0 : ‖‖y‖ • x - ‖x‖ • y‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hy_pos, abs_of_pos hx_pos, real_inner_smul_left, real_inner_smul_right, heq]
      ring
    have hcol : ‖y‖ • x = ‖x‖ • y := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    have hnorms : ‖y‖ = ‖x‖ := by
      simpa [← mul_sum, (Convex.mem_probSimplex_iff.1 hx).2, (Convex.mem_probSimplex_iff.1 hy).2]
        using congr_arg (fun z : EuclideanSpace ℝ Ω ↦ ∑ ω, z ω) hcol
    rw [hnorms] at hcol; exact smul_right_injective (EuclideanSpace ℝ Ω) hx_pos.ne' hcol
  linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ hy_pos).mpr hcs) hcoeff]
theorem isStrictlyProperScoringRuleOn_logScoringRule (hcard : 2 ≤ Fintype.card Ω) :
    IsStrictlyProperScoringRuleOn (Convex.probSimplexInt Ω) (logScoringRule Ω) ∧
      ∀ x ∈ Convex.probSimplexInt Ω, expectedScore (logScoringRule Ω) x = logScoringGen Ω x := by
  have hinv := inv_pos.mpr (Real.log_pos (one_lt_card_of_two_le hcard))
  have hsum_rule : ∀ x ∈ Convex.probSimplexInt Ω, ∀ y, ∑ ω, x ω * logScoringRule Ω ω y =
      (Real.log (Fintype.card Ω : ℝ))⁻¹ * (∑ ω, x ω * Real.log (y ω)) + 1 := fun x hx y ↦ by
    have hxsum : ∑ ω, x ω = 1 :=
      (Convex.mem_probSimplex_iff.1 (Convex.probSimplexInt_subset_probSimplex Ω hx)).2
    simp only [logScoringRule_def, mul_add, sum_add_distrib, mul_one, hxsum]
    congr 1; rw [mul_sum]; exact sum_congr rfl fun ω _ ↦ by ring
  refine ⟨isStrictlyProperScoringRuleOn_iff_lt.mpr fun x hx y hy hxy ↦ ?_,
    fun x hx ↦ by rw [expectedScore_def, hsum_rule x hx x, logScoringGen_eq_sum]⟩
  have hx' := Convex.mem_probSimplexInt_iff.1 hx; have hy' := Convex.mem_probSimplexInt_iff.1 hy
  have hx0 := Convex.mem_probSimplex_iff.1 hx'.1; have hy0 := Convex.mem_probSimplex_iff.1 hy'.1
  obtain ⟨ω₀, hne⟩ : ∃ ω₀, x ω₀ ≠ y ω₀ := by by_contra! h; exact hxy (PiLp.ext h)
  have hg_term : ∀ ω, x ω * Real.log (y ω) ≤ x ω * Real.log (x ω) + (y ω - x ω) := fun ω ↦ by
    have hle := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hy'.2 ω) (hx'.2 ω))) (hx'.2 ω).le
    rw [Real.log_div (hy'.2 ω).ne' (hx'.2 ω).ne', mul_sub, mul_sub, mul_one,
      mul_div_cancel₀ _ (hx'.2 ω).ne'] at hle; linarith
  have hg_lt : x ω₀ * Real.log (y ω₀) < x ω₀ * Real.log (x ω₀) + (y ω₀ - x ω₀) := by
    have hlt := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos (hy'.2 ω₀) (hx'.2 ω₀))
      fun h ↦ hne ((div_eq_one_iff_eq (hx'.2 ω₀).ne').mp h).symm) (hx'.2 ω₀)
    rw [Real.log_div (hy'.2 ω₀).ne' (hx'.2 ω₀).ne', mul_sub, mul_sub, mul_one,
      mul_div_cancel₀ _ (hx'.2 ω₀).ne'] at hlt; linarith
  have hsum_lt : ∑ ω, x ω * Real.log (y ω) < ∑ ω, x ω * Real.log (x ω) := by
    simpa [sum_add_distrib, sum_sub_distrib, hx0.2, hy0.2] using
      sum_lt_sum (fun ω _ ↦ hg_term ω) ⟨ω₀, Finset.mem_univ ω₀, hg_lt⟩
  rw [hsum_rule x hx y, hsum_rule x hx x]; linarith [mul_lt_mul_of_pos_left hsum_lt hinv]

end StandardPotentials

/-! ### 4. Information Gain (Jensen Gap) -/

section JensenGap
variable {Ω : Type*} [Fintype Ω]

/-- Information gain (Jensen gap) $\int H(x)\,d\mu(x) - H(\int x\,d\mu(x))$. -/
def jensenGap (H : EuclideanSpace ℝ Ω → ℝ) (μ : Measure (EuclideanSpace ℝ Ω)) : ℝ :=
  ∫ x, H x ∂μ - H (∫ x, x ∂μ)
lemma jensenGap_def (H : EuclideanSpace ℝ Ω → ℝ) (μ : Measure (EuclideanSpace ℝ Ω)) :
    jensenGap H μ = ∫ x, H x ∂μ - H (∫ x, x ∂μ) := by rw [jensenGap]
@[simp, grind =] lemma jensenGap_dirac (H : EuclideanSpace ℝ Ω → ℝ) (x₀ : EuclideanSpace ℝ Ω) :
    jensenGap H (Measure.dirac x₀) = 0 := by simp [jensenGap_def]
lemma integrable_id_of_mem_probSimplex {μ : Measure (EuclideanSpace ℝ Ω)} [IsFiniteMeasure μ]
    (hμ : μ (Convex.probSimplex Ω)ᶜ = 0) : Integrable (fun x : EuclideanSpace ℝ Ω ↦ x) μ :=
  Integrable.of_bound continuous_id.aestronglyMeasurable 1
    ((ae_iff.mpr hμ).mono fun _ hx ↦ PaperLib.Convex.norm_le_one_of_mem_probSimplex hx)
theorem integral_id_mem_probSimplex {μ : Measure (EuclideanSpace ℝ Ω)} [IsProbabilityMeasure μ]
    (hμ : μ (Convex.probSimplex Ω)ᶜ = 0) : (∫ x, x ∂μ) ∈ Convex.probSimplex Ω := by
  have hid := integrable_id_of_mem_probSimplex hμ
  have hsupp : ∀ᵐ x ∂μ, x ∈ Convex.probSimplex Ω := ae_iff.mpr hμ
  refine Convex.mem_probSimplex_iff.2 ⟨fun ω ↦ ?_, ?_⟩
  · have hc : (∫ x, x ∂μ) ω = ∫ x, x ω ∂μ := by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) ω).integral_comp_comm hid).symm
    rw [hc]
    exact integral_nonneg_of_ae (hsupp.mono fun _ hx ↦ (Convex.mem_probSimplex_iff.1 hx).1 ω)
  · let L : EuclideanSpace ℝ Ω →L[ℝ] ℝ := ∑ ω : Ω, EuclideanSpace.proj (𝕜 := ℝ) ω
    have hL : ∀ x, L x = ∑ ω, x ω := fun x ↦ by simp [L]
    rw [← hL, (L.integral_comp_comm hid).symm]; simp only [hL]
    exact (integral_congr_ae (hsupp.mono fun _ hx ↦
      (Convex.mem_probSimplex_iff.1 hx).2)).trans (by simp)
/-- **Information gain nonnegativity (continuous case)**. -/
theorem jensenGap_nonneg {H : EuclideanSpace ℝ Ω → ℝ}
    (hH : ConvexOn ℝ (Convex.probSimplex Ω) H) (hHc : ContinuousOn H (Convex.probSimplex Ω))
    {μ : Measure (EuclideanSpace ℝ Ω)} [IsProbabilityMeasure μ]
    (hμ : μ (Convex.probSimplex Ω)ᶜ = 0) : 0 ≤ jensenGap H μ := by
  have hid := integrable_id_of_mem_probSimplex hμ
  obtain ⟨M, hM⟩ := (Convex.isCompact_probSimplex Ω).exists_bound_of_continuousOn hHc
  have hHint : Integrable H μ := Integrable.of_bound (by
    have hres : AEStronglyMeasurable H (μ.restrict (Convex.probSimplex Ω)) :=
      hHc.aestronglyMeasurable (Convex.isClosed_probSimplex Ω).measurableSet
    rwa [Measure.restrict_congr_set (ae_eq_univ.mpr hμ), Measure.restrict_univ] at hres)
    M ((ae_iff.mpr hμ).mono fun x hx ↦ hM x hx)
  rw [jensenGap_def, sub_nonneg]
  exact hH.map_integral_le hHc (Convex.isClosed_probSimplex Ω) (ae_iff.mpr hμ) hid hHint
private lemma sum_dite_eq_subtype {F : Finset Ω} [DecidablePred (· ∈ F)] (g : F → ℝ) :
    ∑ ω : Ω, (if h : ω ∈ F then g ⟨ω, h⟩ else 0) = ∑ i : F, g i := by
  rw [← Finset.sum_subset (Finset.subset_univ F) fun ω _ hω ↦ by simp [hω]]
  exact Finset.sum_bij (fun ω hω ↦ ⟨ω, hω⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun i _ ↦ ⟨i.1, i.2, rfl⟩)
    fun ω hω ↦ by simp [hω]
private def faceEmbed (F : Finset Ω) [DecidablePred (· ∈ F)] :
    EuclideanSpace ℝ F →L[ℝ] EuclideanSpace ℝ Ω where
  toFun z := WithLp.toLp 2 fun ω ↦ if h : ω ∈ F then z ⟨ω, h⟩ else 0
  map_add' z w := by ext ω; by_cases h : ω ∈ F <;> simp [h]
  map_smul' c z := by ext ω; by_cases h : ω ∈ F <;> simp [h]
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ω ↦ by
    by_cases h : ω ∈ F
    · exact (PiLp.continuous_apply 2 (fun _ : F ↦ ℝ) ⟨ω, h⟩).congr fun _ ↦ by simp [h]
    · exact (continuous_const (y := (0 : ℝ))).congr fun _ ↦ by simp [h])
private def faceProj (F : Finset Ω) : EuclideanSpace ℝ Ω →L[ℝ] EuclideanSpace ℝ F where
  toFun x := WithLp.toLp 2 fun i ↦ x i.1
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.1)
omit [Fintype Ω] in
private lemma faceEmbed_apply (F : Finset Ω) [DecidablePred (· ∈ F)] (z : EuclideanSpace ℝ F)
    (ω : Ω) : faceEmbed F z ω = if h : ω ∈ F then z ⟨ω, h⟩ else 0 := rfl
omit [Fintype Ω] in
private lemma faceEmbed_faceProj {F : Finset Ω} [DecidablePred (· ∈ F)]
    {x : EuclideanSpace ℝ Ω} (hx0 : ∀ ω ∉ F, x ω = 0) : faceEmbed F (faceProj F x) = x := by
  ext ω; rw [faceEmbed_apply]; split_ifs with h <;> [rfl; exact (hx0 ω h).symm]
private lemma faceEmbed_mem_probSimplex {F : Finset Ω} [DecidablePred (· ∈ F)]
    {z : EuclideanSpace ℝ F} (hz : z ∈ Convex.probSimplex F) :
    faceEmbed F z ∈ Convex.probSimplex Ω := by
  have hz' := Convex.mem_probSimplex_iff.1 hz
  refine Convex.mem_probSimplex_iff.2 ⟨fun ω ↦ ?_, ?_⟩
  · rw [faceEmbed_apply]; split_ifs with h <;> [exact hz'.1 ⟨ω, h⟩; exact le_rfl]
  · simp only [faceEmbed_apply]; rw [sum_dite_eq_subtype]; exact hz'.2
private lemma convexOn_comp_faceEmbed {F : Finset Ω} [DecidablePred (· ∈ F)]
    {H : EuclideanSpace ℝ Ω → ℝ} (hH : ConvexOn ℝ (Convex.probSimplex Ω) H) :
    ConvexOn ℝ (Convex.probSimplex F) (H ∘ faceEmbed F) :=
  ⟨Convex.convex_probSimplex F, fun _ hu _ hv _ _ ha hb hab ↦ by
    simpa only [Function.comp_apply, map_add, map_smul] using
      hH.2 (faceEmbed_mem_probSimplex hu) (faceEmbed_mem_probSimplex hv) ha hb hab⟩
private lemma inner_faceEmbed (F : Finset Ω) [DecidablePred (· ∈ F)]
    (u v : EuclideanSpace ℝ F) : ⟪faceEmbed F u, faceEmbed F v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsum : ∑ ω : Ω, ⟪faceEmbed F u ω, faceEmbed F v ω⟫_ℝ =
      ∑ ω : Ω, if h : ω ∈ F then v ⟨ω, h⟩ * u ⟨ω, h⟩ else 0 := Finset.sum_congr rfl fun ω _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, faceEmbed_apply, faceEmbed_apply]; split_ifs <;> ring
  rw [hsum, sum_dite_eq_subtype (fun i : F ↦ v i * u i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial]
private lemma faceProj_mem_probSimplex {F : Finset Ω} {x : EuclideanSpace ℝ Ω}
    (hx : x ∈ Convex.probSimplex Ω) (hx0 : ∀ ω ∉ F, x ω = 0) :
    faceProj F x ∈ Convex.probSimplex F := by
  have hx' := Convex.mem_probSimplex_iff.1 hx
  refine Convex.mem_probSimplex_iff.2 ⟨fun i ↦ hx'.1 i.1, ?_⟩; change ∑ i : F, x i.1 = 1
  rw [Finset.sum_coe_sort F (fun ω ↦ x ω), sum_subset (Finset.subset_univ F) fun ω _ h ↦ hx0 ω h]
  exact hx'.2
private lemma zero_of_openFace {F : Finset Ω} {x : EuclideanSpace ℝ Ω}
    (hx : x ∈ Convex.probSimplex Ω) (hmem : ∀ ω, 0 < x ω ↔ ω ∈ F) {ω : Ω} (hω : ω ∉ F) :
    x ω = 0 :=
  le_antisymm (not_lt.mp fun hlt ↦ hω ((hmem ω).mp hlt)) ((Convex.mem_probSimplex_iff.1 hx).1 ω)
/-- Every convex function on `Convex.probSimplex Ω` is integrable against any Borel probability
measure supported on `Convex.probSimplex Ω`. -/
theorem integrable_of_convexOn_probSimplex {H : EuclideanSpace ℝ Ω → ℝ}
    (hH : ConvexOn ℝ (Convex.probSimplex Ω) H) {μ : Measure (EuclideanSpace ℝ Ω)}
    [IsProbabilityMeasure μ] (hμ : μ (Convex.probSimplex Ω)ᶜ = 0) : Integrable H μ := by
  classical
  let openFace : Finset Ω → Set (EuclideanSpace ℝ Ω) :=
    fun F ↦ {x ∈ Convex.probSimplex Ω | ∀ ω, 0 < x ω ↔ ω ∈ F}
  have hface_meas : ∀ F, MeasurableSet (openFace F) := fun F ↦ by
    have hp : ∀ ω : Ω, Measurable fun x : EuclideanSpace ℝ Ω ↦ x ω :=
      fun ω ↦ (PiLp.continuous_apply 2 _ ω).measurable
    have heq : openFace F = Convex.probSimplex Ω ∩
        (⋂ ω ∈ F, (fun x : EuclideanSpace ℝ Ω ↦ x ω) ⁻¹' Ioi 0) ∩
        (⋂ ω ∉ F, (fun x : EuclideanSpace ℝ Ω ↦ x ω) ⁻¹' Iic 0) := by
      ext x; simp only [openFace, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
        Set.mem_preimage, Set.mem_Ioi, Set.mem_Iic]
      exact ⟨fun ⟨hx, hi⟩ ↦ ⟨⟨hx, fun ω h ↦ (hi ω).mpr h⟩,
          fun ω h ↦ not_lt.mp fun hlt ↦ h ((hi ω).mp hlt)⟩,
        fun ⟨⟨hx, hp⟩, hn⟩ ↦ ⟨hx, fun ω ↦
          ⟨fun hlt ↦ by_contra fun h ↦ not_le.mpr hlt (hn ω h), hp ω⟩⟩⟩
    rw [heq]
    exact ((Convex.isClosed_probSimplex Ω).measurableSet.inter
      (MeasurableSet.biInter (to_countable _) fun ω _ ↦
        isOpen_Ioi.measurableSet.preimage (hp ω))).inter
      (MeasurableSet.biInter (to_countable _) fun ω _ ↦
        isClosed_Iic.measurableSet.preimage (hp ω))
  have hface_cont : ∀ F, ContinuousOn H (openFace F) := fun F ↦ by
    have hc_F : ContinuousOn (H ∘ faceEmbed F) (Convex.probSimplexInt F) := by
      rw [← PaperLib.Convex.intrinsicInterior_probSimplex]
      exact (convexOn_comp_faceEmbed hH).continuousOn_intrinsicInterior
    have hcomp : ContinuousOn (fun x ↦ (H ∘ faceEmbed F) (faceProj F x)) (openFace F) :=
      hc_F.comp (faceProj F).continuous.continuousOn fun x hx ↦ Convex.mem_probSimplexInt_iff.2
        ⟨faceProj_mem_probSimplex hx.1 fun _ hω ↦ zero_of_openFace hx.1 hx.2 hω,
          fun i ↦ (hx.2 i.1).mpr i.2⟩
    refine hcomp.congr fun x hx ↦ ?_; dsimp only [Function.comp_apply]
    rw [faceEmbed_faceProj fun _ hω ↦ zero_of_openFace hx.1 hx.2 hω]
  have haes : AEStronglyMeasurable H μ := by
    have hunion : Convex.probSimplex Ω = ⋃ F : Finset Ω, openFace F := by
      ext x; exact ⟨fun hx ↦ mem_iUnion.mpr ⟨Finset.univ.filter (fun ω ↦ 0 < x ω),
        hx, fun ω ↦ by simp⟩, fun hx ↦ by obtain ⟨F, h⟩ := mem_iUnion.mp hx; exact h.1⟩
    have hres : AEStronglyMeasurable H (μ.restrict (Convex.probSimplex Ω)) := by
      rw [hunion, aestronglyMeasurable_iUnion_iff]
      exact fun F ↦ (hface_cont F).aestronglyMeasurable (hface_meas F)
    rwa [Measure.restrict_congr_set (ae_eq_univ.mpr hμ), Measure.restrict_univ] at hres
  have hupper : ∀ x ∈ Convex.probSimplex Ω,
      H x ≤ ∑ ω : Ω, |H (EuclideanSpace.single ω 1)| := fun x hx ↦ by
    have hx' := Convex.mem_probSimplex_iff.1 hx
    have hx_eq : x = Finset.univ.centerMass (fun ω ↦ x ω) (fun ω ↦ EuclideanSpace.single ω 1) := by
      simp [Finset.centerMass, hx'.2, eq_sum_smul_single]
    have hconv := hH.map_centerMass_le (t := Finset.univ) (fun ω _ ↦ hx'.1 ω)
      (by rw [hx'.2]; exact zero_lt_one) (fun ω _ ↦ PaperLib.Convex.single_mem_probSimplex ω)
    rw [← hx_eq] at hconv; refine hconv.trans ?_
    simp only [Finset.centerMass, hx'.2, inv_one, one_mul, Function.comp_apply, smul_eq_mul]
    refine sum_le_sum fun ω _ ↦ (mul_le_mul_of_nonneg_left (le_abs_self _) (hx'.1 ω)).trans ?_
    exact (mul_le_mul_of_nonneg_right (PaperLib.Convex.mem_Icc_of_mem_probSimplex hx ω).2
      (abs_nonneg _)).trans_eq (one_mul _)
  have hlower : ∀ F : Finset Ω, ∃ L : ℝ, ∀ x ∈ openFace F, L ≤ H x := fun F ↦ by
    by_cases hF : F.Nonempty
    · have : Nonempty F := hF.to_subtype
      obtain ⟨gF, hgF⟩ := exists_subgradient_probSimplex_of_convexOn (convexOn_comp_faceEmbed hH)
        (Convex.simplexBarycenter_mem_probSimplexInt (ι := F))
      refine ⟨H (faceEmbed F (Convex.simplexBarycenter F)) - 2 * ‖gF‖, fun x hx ↦ ?_⟩
      have hx0 : ∀ ω ∉ F, x ω = 0 := fun _ hω ↦ zero_of_openFace hx.1 hx.2 hω
      have hz := faceProj_mem_probSimplex hx.1 hx0; have hsub := hgF (faceProj F x) hz
      have hbd : |⟪gF, faceProj F x - Convex.simplexBarycenter F⟫_ℝ| ≤ 2 * ‖gF‖ :=
        (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (PaperLib.Convex.norm_le_one_of_mem_probSimplex hz)
            (PaperLib.Convex.norm_le_one_of_mem_probSimplex
              Convex.simplexBarycenter_mem_probSimplex)))
          (norm_nonneg _)).trans_eq (by ring)
      rw [← faceEmbed_faceProj hx0]
      change (H ∘ faceEmbed F) (Convex.simplexBarycenter F) - 2 * ‖gF‖ ≤
        (H ∘ faceEmbed F) (faceProj F x); linarith [(abs_le.mp hbd).1]
    · refine ⟨0, fun x hx ↦ False.elim ?_⟩; have hx' := Convex.mem_probSimplex_iff.1 hx.1
      have hz : ∑ ω, x ω = 0 := sum_eq_zero fun ω _ ↦
        le_antisymm (not_lt.mp fun hlt ↦ hF ⟨ω, (hx.2 ω).mp hlt⟩) (hx'.1 ω)
      linarith [hx'.2, hz]
  choose L hL using hlower
  let U : ℝ := ∑ ω : Ω, |H (EuclideanSpace.single ω 1)|
  let B : ℝ := max U (∑ F : Finset Ω, |L F|)
  refine Integrable.of_bound haes B ((ae_iff.mpr hμ).mono fun x hx ↦ ?_)
  let F : Finset Ω := Finset.univ.filter (fun ω ↦ 0 < x ω)
  have h2 : -B ≤ H x :=
    (by linarith [(abs_le.mp ((single_le_sum (fun G _ ↦ abs_nonneg (L G))
      (Finset.mem_univ F)).trans (le_max_right U _))).1] : -B ≤ L F).trans
      (hL F x ⟨hx, fun ω ↦ by simp [F]⟩)
  exact (Real.norm_eq_abs (H x)).symm ▸ abs_le.mpr ⟨h2, (hupper x hx).trans (le_max_left U _)⟩
/-- **Information gain nonnegativity (unconditional for convex potentials)**. -/
theorem jensenGap_nonneg_of_convexOn {H : EuclideanSpace ℝ Ω → ℝ}
    (hH : ConvexOn ℝ (Convex.probSimplex Ω) H) {μ : Measure (EuclideanSpace ℝ Ω)}
    [IsProbabilityMeasure μ] (hμ : μ (Convex.probSimplex Ω)ᶜ = 0) : 0 ≤ jensenGap H μ := by
  classical
  have hid := integrable_id_of_mem_probSimplex hμ
  have hHint := integrable_of_convexOn_probSimplex hH hμ
  set m : EuclideanSpace ℝ Ω := ∫ x, x ∂μ; have hm := integral_id_mem_probSimplex hμ
  have hm' := Convex.mem_probSimplex_iff.1 hm
  let F : Finset Ω := Finset.univ.filter (fun ω ↦ 0 < m ω)
  have hsupp : ∀ᵐ x ∂μ, x ∈ Convex.probSimplex Ω := ae_iff.mpr hμ
  have hm0 : ∀ ω ∉ F, m ω = 0 := fun ω hω ↦
    le_antisymm (not_lt.mp (by simpa [F] using hω)) (hm'.1 ω)
  have hzero_ae : ∀ ω ∉ F, ∀ᵐ x ∂μ, x ω = 0 := fun ω hω ↦ (integral_eq_zero_iff_of_nonneg_ae
    (hsupp.mono fun _ hx ↦ (Convex.mem_probSimplex_iff.1 hx).1 ω)
    (by simpa using (EuclideanSpace.proj (𝕜 := ℝ) ω).integrable_comp hid)).mp <|
    (by simpa using ((EuclideanSpace.proj (𝕜 := ℝ) ω).integral_comp_comm hid) :
      ∫ x, x ω ∂μ = (∫ x, x ∂μ) ω).trans (hm0 ω hω)
  have hae_face : ∀ᵐ x ∂μ, x ∈ Convex.probSimplex Ω ∧ ∀ ω ∉ F, x ω = 0 := by
    have hall := (ae_ball_iff (Finset.univ.filter (· ∉ F)).countable_toSet).mpr
      fun ω hω ↦ hzero_ae ω (Finset.mem_filter.mp hω).2
    filter_upwards [hsupp, hall] with x hx h0
    exact ⟨hx, fun ω hω ↦ h0 ω (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hω⟩)⟩
  obtain ⟨g', hg'⟩ := exists_subgradient_probSimplex_of_convexOn (convexOn_comp_faceEmbed hH)
    (Convex.mem_probSimplexInt_iff.2
      ⟨faceProj_mem_probSimplex hm hm0, fun i ↦ (Finset.mem_filter.mp i.2).2⟩)
  set g : EuclideanSpace ℝ Ω := faceEmbed F g'
  have hsupp_ineq : ∀ᵐ x ∂μ, H m + ⟪g, x - m⟫_ℝ ≤ H x := by
    filter_upwards [hae_face] with x ⟨hx, hx0⟩
    have hsub' : H (faceEmbed F (faceProj F m)) +
        ⟪faceEmbed F g', faceEmbed F (faceProj F x - faceProj F m)⟫_ℝ ≤
        H (faceEmbed F (faceProj F x)) := by
      simpa only [Function.comp_apply, inner_faceEmbed] using
        hg' (faceProj F x) (faceProj_mem_probSimplex hx hx0)
    rwa [map_sub, faceEmbed_faceProj hx0, faceEmbed_faceProj hm0] at hsub'
  have hsub_int : Integrable (fun x : EuclideanSpace ℝ Ω ↦ x - m) μ := hid.sub (integrable_const m)
  have hlhs_val : ∫ x, (H m + ⟪g, x - m⟫_ℝ) ∂μ = H m := by
    have hcomm := (innerSL ℝ g).integral_comp_comm hsub_int
    rw [integral_sub hid (integrable_const m)] at hcomm
    change ∫ x, (H m + (innerSL ℝ g) (x - m)) ∂μ = H m
    rw [integral_add (integrable_const (H m)) ((innerSL ℝ g).integrable_comp hsub_int), hcomm]
    simp [m]
  rw [jensenGap_def, sub_nonneg, ← hlhs_val]
  exact integral_mono_ae ((integrable_const (H m)).add ((innerSL ℝ g).integrable_comp hsub_int))
    hHint hsupp_ineq
theorem jensenGap_nonneg_of_convexOn_finset {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (p : ι → EuclideanSpace ℝ Ω) (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1)
    (hp : ∀ i ∈ s, p i ∈ Convex.probSimplex Ω) {H : EuclideanSpace ℝ Ω → ℝ}
    (hH : ConvexOn ℝ (Convex.probSimplex Ω) H) :
    0 ≤ ∑ i ∈ s, w i * H (p i) - H (∑ i ∈ s, w i • p i) := by
  have hconv := hH.map_centerMass_le hw₀ (by simp [hw₁]) hp
  simp only [Finset.centerMass, hw₁, inv_one, one_smul, Function.comp_apply, smul_eq_mul] at hconv
  linarith
theorem jensenGap_add_affine {H : EuclideanSpace ℝ Ω → ℝ}
    {μ : Measure (EuclideanSpace ℝ Ω)} [IsProbabilityMeasure μ]
    (hid : Integrable (fun x : EuclideanSpace ℝ Ω ↦ x) μ) (hH : Integrable H μ)
    (A : EuclideanSpace ℝ Ω →ᵃ[ℝ] ℝ) : jensenGap (fun x ↦ H x + A x) μ = jensenGap H μ := by
  let L : EuclideanSpace ℝ Ω →L[ℝ] ℝ := ⟨A.linear, A.linear.continuous_of_finiteDimensional⟩
  have hA_eq : ∀ x, A x = L x + A 0 := fun x ↦ by simpa [L, vadd_eq_add] using A.map_vadd 0 x
  have hA_int : Integrable (fun x ↦ A x) μ :=
    (funext hA_eq : (fun x ↦ A x) = _).symm ▸ (L.integrable_comp hid).add (integrable_const (A 0))
  have hcomm : ∫ x, A x ∂μ = A (∫ x, x ∂μ) := by
    rw [show (fun x ↦ A x) = fun x ↦ L x + A 0 from funext hA_eq,
      integral_add (L.integrable_comp hid) (integrable_const (A 0)),
      L.integral_comp_comm hid, hA_eq (∫ x, x ∂μ)]; simp
  rw [jensenGap_def, jensenGap_def, integral_add hH hA_int, hcomm]; ring
theorem jensenGap_add_inner_const {H : EuclideanSpace ℝ Ω → ℝ}
    {μ : Measure (EuclideanSpace ℝ Ω)} [IsProbabilityMeasure μ]
    (hid : Integrable (fun x : EuclideanSpace ℝ Ω ↦ x) μ) (hH : Integrable H μ)
    (v : EuclideanSpace ℝ Ω) (c : ℝ) :
    jensenGap (fun x ↦ H x + ⟪v, x⟫_ℝ + c) μ = jensenGap H μ := by
  let A : EuclideanSpace ℝ Ω →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ ⟪v, x⟫_ℝ + c, linear := (innerSL ℝ v).toLinearMap
      map_vadd' := fun x w ↦ by simp [vadd_eq_add, inner_add_right]; ring }
  rw [show (fun x ↦ H x + ⟪v, x⟫_ℝ + c) = fun x ↦ H x + A x by ext x; simp [A, add_assoc]]
  exact jensenGap_add_affine hid hH A
theorem jensenGap_smul (H : EuclideanSpace ℝ Ω → ℝ) (μ : Measure (EuclideanSpace ℝ Ω)) (c : ℝ) :
    jensenGap (fun x ↦ c * H x) μ = c * jensenGap H μ := by
  rw [jensenGap_def, jensenGap_def, integral_const_mul, mul_sub]
theorem jensenGap_const_add {H : EuclideanSpace ℝ Ω → ℝ}
    {μ : Measure (EuclideanSpace ℝ Ω)} [IsProbabilityMeasure μ]
    (hH : Integrable H μ) (c : ℝ) : jensenGap (fun x ↦ c + H x) μ = jensenGap H μ := by
  rw [jensenGap_def, jensenGap_def, integral_add (integrable_const c) hH]; simp
theorem jensenGap_add_const {H : EuclideanSpace ℝ Ω → ℝ}
    {μ : Measure (EuclideanSpace ℝ Ω)} [IsProbabilityMeasure μ]
    (hH : Integrable H μ) (c : ℝ) : jensenGap (fun x ↦ H x + c) μ = jensenGap H μ := by
  simpa only [add_comm] using jensenGap_const_add hH c

/-- The classical Brier (squared-error) proper scoring rule $1 - \|e_\omega - x\|^2$. -/
def brierScoringRule [DecidableEq Ω] (ω : Ω) (x : EuclideanSpace ℝ Ω) : ℝ :=
  1 - ‖EuclideanSpace.single ω (1 : ℝ) - x‖ ^ 2
lemma brierScoringRule_def [DecidableEq Ω] (ω : Ω) (x : EuclideanSpace ℝ Ω) :
    brierScoringRule ω x = 1 - ‖EuclideanSpace.single ω (1 : ℝ) - x‖ ^ 2 := by rw [brierScoringRule]
lemma brierScoringRule_eq_two_mul_sub_norm_sq [DecidableEq Ω] (ω : Ω) (x : EuclideanSpace ℝ Ω) :
    brierScoringRule ω x = 2 * x ω - ‖x‖ ^ 2 := by
  rw [brierScoringRule_def, norm_sq_single_sub]; ring
theorem isStrictlyProperScoringRule_brierScoringRule [DecidableEq Ω] :
    IsStrictlyProperScoringRule (brierScoringRule (Ω := Ω)) ∧
      ∀ x ∈ Convex.probSimplex Ω, expectedScore (brierScoringRule (Ω := Ω)) x = ‖x‖ ^ 2 := by
  set H : EuclideanSpace ℝ Ω → ℝ := fun x ↦ ‖x‖ ^ 2
  set g : EuclideanSpace ℝ Ω → EuclideanSpace ℝ Ω := fun x ↦ (2 : ℝ) • x
  have hid : ∀ x y : EuclideanSpace ℝ Ω, ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ = ‖y - x‖ ^ 2 :=
    fun x y ↦ by have h := norm_add_sq_real x (y - x); rw [add_sub_cancel] at h; linarith
  have hg : ∀ x ∈ Convex.probSimplex Ω, ∀ y ∈ Convex.probSimplex Ω,
      H x + ⟪g x, y - x⟫_ℝ ≤ H y := fun x _ y _ ↦ by
    simp only [H, g, real_inner_smul_left]; linarith [hid x y, sq_nonneg ‖y - x‖]
  have hg_strict : ∀ x ∈ Convex.probSimplex Ω, ∀ y ∈ Convex.probSimplex Ω, x ≠ y →
      H x + ⟪g x, y - x⟫_ℝ < H y := fun x _ y _ hxy ↦ by
    have hpos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm))
    simp only [H, g, real_inner_smul_left]; linarith [hid x y]
  obtain ⟨hPS, hexp⟩ := isStrictlyProperScoringRuleOn_savageScore
    (Convex.probSimplex_subset_simplexHyperplane Ω) hg hg_strict
  have hcong : ∀ x : EuclideanSpace ℝ Ω, ∀ ω, brierScoringRule ω x = savageScore H g ω x :=
    fun x ω ↦ by
      rw [brierScoringRule_eq_two_mul_sub_norm_sq, savageScore_def]
      simp only [H, g, real_inner_smul_left, inner_sub_right, EuclideanSpace.inner_single_right,
        conj_trivial, one_mul, real_inner_self_eq_norm_sq, PiLp.smul_apply, smul_eq_mul]; ring
  exact ⟨fun x hx y hy ↦ by simp only [hcong x, hcong y]; exact hPS x hx y hy,
    fun x hx ↦ by rw [expectedScore_def]; simp only [hcong x]; exact hexp x hx⟩
lemma brierScoringRule_finTwo {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Convex.simplexHyperplane (Fin 2)) :
    brierScoringRule 0 x = 1 - 2 * x 1 ^ 2 ∧ brierScoringRule 1 x = 1 - 2 * (1 - x 1) ^ 2 := by
  have hx0 : x 0 = 1 - x 1 := by
    rw [Convex.mem_simplexHyperplane_iff, Fin.sum_univ_two] at hx; linarith
  have h0 := brierScoringRule_eq_two_mul_sub_norm_sq (0 : Fin 2) x
  have h1 := brierScoringRule_eq_two_mul_sub_norm_sq (1 : Fin 2) x
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hx0] at h0 h1
  exact ⟨by linarith, by linarith⟩
/-- The naive linear probability score `PS ω x = x ω` on `Fin 2`. -/
def linearProbScore (ω : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x ω
lemma linearProbScore_def (ω : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    linearProbScore ω x = x ω := by rw [linearProbScore]
/-- The naive linear probability score is NOT proper on `Convex.probSimplex (Fin 2)`. -/
theorem not_isProperScoringRule_linearProbScore : ¬ IsProperScoringRule linearProbScore := by
  intro hPS
  have hineq := hPS (binaryVec (2 / 3)) (binaryVec_mem_probSimplex_iff.mpr (by norm_num))
    (binaryVec 1) (binaryVec_mem_probSimplex_iff.mpr (by norm_num))
  simp only [linearProbScore_def, Fin.sum_univ_two, binaryVec_zero, binaryVec_one] at hineq
  norm_num at hineq
/-- Any constant scoring rule is proper, yet fails strict properness when `2 ≤ Fintype.card Ω`. -/
theorem isProperScoringRule_const_and_not_strict (hcard : 2 ≤ Fintype.card Ω) (c : ℝ) :
    IsProperScoringRule (fun (_ : Ω) (_ : EuclideanSpace ℝ Ω) ↦ c) ∧
      ¬ IsStrictlyProperScoringRule (fun (_ : Ω) (_ : EuclideanSpace ℝ Ω) ↦ c) := by
  classical
  refine ⟨fun x _ y _ ↦ le_rfl, fun hstrict ↦ ?_⟩
  have hnt : Nontrivial Ω := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨ω₀, ω₁, hne⟩ := exists_pair_ne Ω
  have h01 : EuclideanSpace.single ω₀ (1 : ℝ) ≠ EuclideanSpace.single ω₁ (1 : ℝ) := fun h ↦ by
    have := congr_arg (fun z : EuclideanSpace ℝ Ω ↦ z ω₀) h; simp [hne] at this
  simpa using (hstrict _ (PaperLib.Convex.single_mem_probSimplex ω₀) _
    (PaperLib.Convex.single_mem_probSimplex ω₁)).2 h01
/-- Positive information-gain witness: symmetric two-point mixture on `Fin 2`. -/
theorem jensenGap_quadScoringGen_finTwo_mixture :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ((1 / 2 : ℝ≥0∞)) • Measure.dirac (binaryVec 0) +
        ((1 / 2 : ℝ≥0∞)) • Measure.dirac (binaryVec 1)
    jensenGap (quadScoringGen (Fin 2)) μ = 1 := by
  intro μ
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.toReal_eq_one_iff]; simp [ENNReal.toReal_add]; norm_num⟩
  have hi : ∀ {E : Type} [NormedAddCommGroup E] (f : EuclideanSpace ℝ (Fin 2) → E) (p : ℝ),
      Integrable f (((1 / 2 : ℝ≥0∞)) • Measure.dirac (binaryVec p)) := fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hmean : ∫ x, x ∂μ = Convex.simplexBarycenter (Fin 2) := by
    change ∫ x, (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x ∂μ = _
    rw [integral_add_measure (hi id 0) (hi id 1), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]; ext ω; fin_cases ω <;> simp [binaryVec_def]
  have hInt : ∫ x, quadScoringGen (Fin 2) x ∂μ = 1 := by
    rw [integral_add_measure (hi (quadScoringGen (Fin 2)) 0) (hi (quadScoringGen (Fin 2)) 1),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      quadScoringGen_finTwo (binaryVec_mem_simplexHyperplane 0),
      quadScoringGen_finTwo (binaryVec_mem_simplexHyperplane 1)]; simp; norm_num
  rw [jensenGap_def, hmean, hInt, quadScoringGen_barycenter, sub_zero]
end JensenGap

end PaperLib.InformationTheory
