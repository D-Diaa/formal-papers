module

public import PaperLib.NumberTheory.NumberField.NormEuclidean
public import PaperLib.RingTheory.EuclideanDomain.DivisionChain

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# Norm-Euclidean Loci, Euclidean Depth, and Division-Chain Bounds

This module formalizes the multi-stage norm-Euclidean locus filtration $(F_k)_{k \ge 1}$ and
Euclidean depth of an algebraic number field, together with an explicit length-$4$ lower bound
witness over $\mathbb{Z}$:

1. **Norm-Euclidean loci and Euclidean depth**: `PaperLib.NumberField.normEuclideanLocus K k`
   ($F_k$) is the subset of $K$ admitting a fraction representation $a / b$ ($b \ne 0$) and a
   division chain from $(a, b)$ of length $1 \le l \le k$ with
   $|\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(r_l)| < |\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(b)|$,
   with union `PaperLib.NumberField.normEuclideanLocusInf K` ($F_\infty$) and minimal
   stabilization stage `PaperLib.NumberField.normEuclideanDepth K`. We prove
   representation-independence across fraction representations $a / b = a' / b'$, monotonicity,
   containment of $\mathcal{O}_K$, and exact equivalences
   $F_1 = K \iff \mathrm{IsNormEuclidean}\, K$ and
   $F_k = K \iff \mathrm{IsKStageEuclideanFunction}\, k\, |\mathrm{N}|$.
2. **Concrete length-$4$ division-chain witness over $\mathbb{Z}$**: over
   $\mathbb{Z} \simeq \mathcal{O}_{\mathbb{Q}}$ (where $\mathbb{Q}$ has a real infinite place and
   unit rank $0$), the coprime pair $(5, 13)$ admits no terminating division chain of length
   $\le 3$, whereas `[0, 3, -2, -2]` terminates at length $4$.

## Main definitions

- `PaperLib.NumberField.normEuclideanLocus`, `PaperLib.NumberField.normEuclideanLocusInf`,
  `PaperLib.NumberField.normEuclideanDepth`: $k$-stage norm-Euclidean locus $F_k$, union
  $F_\infty$, and Euclidean depth.

## Main results

- `PaperLib.NumberField.mem_normEuclideanLocus_div_iff`,
  `PaperLib.NumberField.normEuclideanLocus_eq_univ_iff_isKStageEuclideanFunction`,
  `PaperLib.NumberField.normEuclideanLocus_one_eq_univ_iff_isNormEuclidean`:
  representation-independence and global $k$-stage characterizations.
- `PaperLib.NumberField.not_exists_terminating_divChain_le_three_five_thirteen`: unconditional
  lower-bound witness showing $(5, 13) \in \mathbb{Z}^2$ has no terminating division chain of
  length $\le 3$ and terminates at length $4$.

## References

- G. Cooke and P. J. Weinberger, *On the construction of division chains in algebraic number rings,
  with applications to $\mathrm{SL}_2$*, Comm. Algebra **3** (1975), 481–524,
  DOI: `10.1080/00927877508822057`.
- G. E. Cooke, *A weakening of the euclidean property for integral domains and applications to
  algebraic number theory. II*, J. Reine Angew. Math. **283/284** (1976), 71–85,
  DOI: `10.1515/crll.1976.283-284.71`.
-/

public section

open scoped NumberField
open NumberField (IsNormEuclidean RingOfIntegers)

namespace PaperLib.NumberField

/-! ### Multi-Stage Norm-Euclidean Loci and Euclidean Depth -/

section NormEuclideanLocus

/-- The **$k$-stage norm-Euclidean locus** $F_k \subseteq K$ of a field $K$,
consisting of those $x \in K$ admitting $a, b \in \mathcal{O}_K$ ($b \ne 0$) with $x = a / b$ and a
division chain starting from $(a, b)$ of length $1 \le l \le k$ whose remainder $r_l$ satisfies
$|\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(r_l)| < |\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(b)|$. -/
@[expose] def normEuclideanLocus (K : Type*) [Field K] (k : ℕ) : Set K :=
  {x : K | ∃ a b : 𝓞 K, b ≠ 0 ∧ x = (a : K) / (b : K) ∧
    ∃ qs : List (𝓞 K), 1 ≤ qs.length ∧ qs.length ≤ k ∧
      (Algebra.norm ℤ (EuclideanDomain.divChainRem a b qs)).natAbs <
        (Algebra.norm ℤ b).natAbs}

/-- Membership in `PaperLib.NumberField.normEuclideanLocus`. -/
theorem mem_normEuclideanLocus_iff {K : Type*} [Field K] {k : ℕ} {x : K} :
    x ∈ normEuclideanLocus K k ↔
      ∃ a b : 𝓞 K, b ≠ 0 ∧ x = (a : K) / (b : K) ∧
        ∃ qs : List (𝓞 K), 1 ≤ qs.length ∧ qs.length ≤ k ∧
          (Algebra.norm ℤ (EuclideanDomain.divChainRem a b qs)).natAbs <
            (Algebra.norm ℤ b).natAbs :=
  Iff.rfl

/-- Stage $0$ of `normEuclideanLocus` is empty. -/
@[simp]
theorem normEuclideanLocus_zero (K : Type*) [Field K] :
    normEuclideanLocus K 0 = ∅ := by
  ext x
  simp only [mem_normEuclideanLocus_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, _, _, qs, h1, h0, _⟩
  omega

/-- The **infinite-stage norm-Euclidean locus** $F_\infty = \bigcup_{k \ge 1} F_k \subseteq K$. -/
@[expose] def normEuclideanLocusInf (K : Type*) [Field K] : Set K :=
  ⋃ n : ℕ, normEuclideanLocus K (n + 1)

/-- Membership in `PaperLib.NumberField.normEuclideanLocusInf`. -/
theorem mem_normEuclideanLocusInf_iff {K : Type*} [Field K] {x : K} :
    x ∈ normEuclideanLocusInf K ↔ ∃ n : ℕ, x ∈ normEuclideanLocus K (n + 1) :=
  Set.mem_iUnion

/-- The **Euclidean depth** of $K$ with respect to the norm, defined as the least $k \ge 1$ such
that $F_k = F_\infty$ (evaluating to $0$ if no finite stage stabilizes). -/
@[expose] noncomputable def normEuclideanDepth (K : Type*) [Field K] : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ normEuclideanLocus K k = normEuclideanLocusInf K}

/-- Monotonicity of `normEuclideanLocus K` in the stage bound $k$. -/
theorem normEuclideanLocus_mono (K : Type*) [Field K] :
    Monotone (normEuclideanLocus K) := by
  intro k m hkm x ⟨a, b, hb, hx, qs, h1, hle, hlt⟩
  exact ⟨a, b, hb, hx, qs, h1, hle.trans hkm, hlt⟩

/-- Every positive stage `normEuclideanLocus K k` ($k \ge 1$) is contained in
`normEuclideanLocusInf K`. -/
theorem normEuclideanLocus_subset_inf {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) :
    normEuclideanLocus K k ⊆ normEuclideanLocusInf K := by
  intro x hx
  rw [mem_normEuclideanLocusInf_iff]
  exact ⟨k - 1, by rwa [Nat.sub_add_cancel hk]⟩

section NumberFieldProps

variable {K : Type*} [Field K] [NumberField K]

private lemma natAbs_norm_eq_zero_iff_int {α : 𝓞 K} :
    (Algebra.norm ℤ α).natAbs = 0 ↔ α = 0 :=
  Int.natAbs_eq_zero.trans Algebra.norm_eq_zero_iff

private lemma natAbs_norm_pos_of_ne_zero {α : 𝓞 K} (hα : α ≠ 0) :
    0 < (Algebra.norm ℤ α).natAbs :=
  Nat.pos_of_ne_zero (natAbs_norm_eq_zero_iff_int.not.mpr hα)

/-- Every algebraic integer $\gamma \in \mathcal{O}_K$ belongs to `normEuclideanLocus K k` for all
$k \ge 1$. -/
theorem int_mem_normEuclideanLocus {k : ℕ} (hk : 1 ≤ k) (γ : 𝓞 K) :
    (γ : K) ∈ normEuclideanLocus K k := by
  refine ⟨γ, 1, one_ne_zero, by simp, [γ], le_rfl, hk, ?_⟩
  rw [EuclideanDomain.divChainRem_singleton, mul_one, sub_self, Algebra.norm_zero, map_one]
  decide

/-- Zero belongs to `normEuclideanLocus K k` for all $k \ge 1$. -/
theorem zero_mem_normEuclideanLocus {k : ℕ} (hk : 1 ≤ k) :
    (0 : K) ∈ normEuclideanLocus K k := by
  simpa using int_mem_normEuclideanLocus hk (0 : 𝓞 K)

/-- **Representation Independence of `normEuclideanLocus`**: for any $a, b \in \mathcal{O}_K$ with
$b \ne 0$, $(a : K) / (b : K) \in F_k$ if and only if $(a, b)$ itself admits a division chain of
length $1 \le l \le k$ decreasing $|\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}|$. -/
theorem mem_normEuclideanLocus_div_iff {k : ℕ} (a : 𝓞 K) {b : 𝓞 K} (hb : b ≠ 0) :
    (a : K) / (b : K) ∈ normEuclideanLocus K k ↔
      ∃ qs : List (𝓞 K), 1 ≤ qs.length ∧ qs.length ≤ k ∧
        (Algebra.norm ℤ (EuclideanDomain.divChainRem a b qs)).natAbs <
          (Algebra.norm ℤ b).natAbs := by
  refine ⟨?_, fun h ↦ ⟨a, b, hb, rfl, h⟩⟩
  rintro ⟨a', b', hb', hdiv, qs, h1, hle, hlt⟩
  have hbK : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb
  have hb'K : (b' : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb'
  have hmulK : ((a * b' : 𝓞 K) : K) = ((a' * b : 𝓞 K) : K) := by
    simp only [← RingOfIntegers.coe_eq_algebraMap, map_mul]
    exact (div_eq_div_iff hbK hb'K).mp hdiv
  have hmul : a * b' = a' * b :=
    FaithfulSMul.algebraMap_injective (𝓞 K) K
      (by simpa [RingOfIntegers.coe_eq_algebraMap] using hmulK)
  have hscale : b' * EuclideanDomain.divChainRem a b qs =
      b * EuclideanDomain.divChainRem a' b' qs := by
    rw [← EuclideanDomain.divChainRem_mul_left b', mul_comm b' a, hmul, mul_comm a' b,
      mul_comm b' b, EuclideanDomain.divChainRem_mul_left b]
  have hnorm_eq : (Algebra.norm ℤ b').natAbs *
      (Algebra.norm ℤ (EuclideanDomain.divChainRem a b qs)).natAbs =
        (Algebra.norm ℤ b).natAbs *
          (Algebra.norm ℤ (EuclideanDomain.divChainRem a' b' qs)).natAbs := by
    rw [← Int.natAbs_mul, ← map_mul, hscale, map_mul, Int.natAbs_mul]
  refine ⟨qs, h1, hle, ?_⟩
  have hmul_lt : (Algebra.norm ℤ b').natAbs *
      (Algebra.norm ℤ (EuclideanDomain.divChainRem a b qs)).natAbs <
        (Algebra.norm ℤ b').natAbs * (Algebra.norm ℤ b).natAbs := by
    rw [hnorm_eq, mul_comm (Algebra.norm ℤ b').natAbs]
    exact Nat.mul_lt_mul_of_pos_left hlt (natAbs_norm_pos_of_ne_zero hb)
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-- For $k \ge 1$, the locus `normEuclideanLocus K k` equals all of $K$ if and only if the absolute
norm on $\mathcal{O}_K$ is a $k$-stage Euclidean function. -/
theorem normEuclideanLocus_eq_univ_iff_isKStageEuclideanFunction {k : ℕ} (hk : 1 ≤ k) :
    normEuclideanLocus K k = Set.univ ↔
      EuclideanDomain.IsKStageEuclideanFunction k (fun α : 𝓞 K ↦ (Algebra.norm ℤ α).natAbs) := by
  rw [Set.eq_univ_iff_forall, EuclideanDomain.isKStageEuclideanFunction_iff]
  refine ⟨fun hall ↦ ⟨fun _ ↦ natAbs_norm_eq_zero_iff_int, fun a b _ hb ↦
    (mem_normEuclideanLocus_div_iff a hb).mp (hall ((a : K) / (b : K)))⟩,
    fun ⟨_, hf⟩ x ↦ ?_⟩
  obtain ⟨⟨a, b, hbmem⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hbmem
  have hbK : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb0
  have hx_eq : x = (a : K) / (b : K) := by
    rw [eq_div_iff hbK]
    simpa only [RingOfIntegers.coe_eq_algebraMap] using hx
  rw [hx_eq]
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using zero_mem_normEuclideanLocus hk
  · exact (mem_normEuclideanLocus_div_iff a hb0).mpr (hf a b ha0 hb0)

/-- Stage $1$ of `normEuclideanLocus` equals $K$ if and only if $K$ is norm-Euclidean. -/
@[simp]
theorem normEuclideanLocus_one_eq_univ_iff_isNormEuclidean :
    normEuclideanLocus K 1 = Set.univ ↔ IsNormEuclidean K := by
  rw [normEuclideanLocus_eq_univ_iff_isKStageEuclideanFunction le_rfl,
    EuclideanDomain.isKStageEuclideanFunction_one_iff]
  refine ⟨fun ⟨_, heuc⟩ ξ ↦ ?_, fun hK ↦ ⟨fun _ ↦ natAbs_norm_eq_zero_iff_int,
    hK.isEuclideanFunction_natAbs_norm⟩⟩
  obtain ⟨⟨a, b, hbmem⟩, hξ⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) ξ
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hbmem
  have hbK : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb0
  have hξ_eq : ξ = (a : K) / (b : K) := by
    rw [eq_div_iff hbK]
    simpa only [RingOfIntegers.coe_eq_algebraMap] using hξ
  obtain ⟨q, r, hqr, hlt_or⟩ := heuc.exists_div_mod a hb0
  refine ⟨q, ?_⟩
  have hdiff : ξ - (q : K) = (r : K) / (b : K) := by
    rw [hξ_eq]
    have hr : (a : K) - (q : K) * (b : K) = (r : K) := by
      simpa only [← RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul] using
        congrArg (algebraMap (𝓞 K) K) (sub_eq_of_eq_add' hqr)
    field_simp [hbK]
    linear_combination hr
  have hlt : (Algebra.norm ℤ r).natAbs < (Algebra.norm ℤ b).natAbs := by
    rcases hlt_or with rfl | hlt
    · simpa using natAbs_norm_pos_of_ne_zero hb0
    · exact hlt
  have hNb_pos : (0 : ℝ) < ((Algebra.norm ℤ b).natAbs : ℝ) :=
    Nat.cast_pos.mpr (natAbs_norm_pos_of_ne_zero hb0)
  have hnorm_div : |(Algebra.norm ℚ ((r : K) / (b : K)) : ℝ)| =
      ((Algebra.norm ℤ r).natAbs : ℝ) / ((Algebra.norm ℤ b).natAbs : ℝ) := by
    have hnb0 : Algebra.norm ℚ (b : K) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hbK
    have hndiv : Algebra.norm ℚ ((r : K) / (b : K)) =
        Algebra.norm ℚ (r : K) / Algebra.norm ℚ (b : K) := by
      rw [eq_div_iff hnb0, ← map_mul, div_mul_cancel₀ _ hbK]
    rw [hndiv, Rat.cast_div, abs_div, ← Algebra.coe_norm_int, ← Algebra.coe_norm_int,
      Rat.cast_intCast, Rat.cast_intCast, ← Int.cast_abs, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.cast_natCast, Int.cast_natCast]
  rw [hdiff, hnorm_div, div_lt_one hNb_pos]
  exact Nat.cast_lt.mpr hlt

end NumberFieldProps

end NormEuclideanLocus

/-! ### Rank-Zero Division-Chain Witness on $\mathbb{Z}$ -/

section SharpnessWitness

private lemma eq_of_dvd_thirteen {d : ℤ} (hd : d ∣ 13) :
    d = 1 ∨ d = -1 ∨ d = 13 ∨ d = -13 := by
  have hhi : d ≤ 13 := Int.le_of_dvd (by decide) hd
  have hlo : -13 ≤ d := by
    have := Int.le_of_dvd (by decide) (neg_dvd.mpr hd)
    omega
  obtain ⟨c, hc⟩ := hd
  interval_cases d <;> omega

/-- Over $\mathbb{Z} \simeq \mathcal{O}_{\mathbb{Q}}$ (where $\mathbb{Q}$ has a real infinite
place and `Units.rank ℚ = 0`), the coprime pair $(5, 13)$ admits no terminating division chain of
length $\le 3$, whereas `[0, 3, -2, -2]` terminates at length $4$. -/
theorem not_exists_terminating_divChain_le_three_five_thirteen :
    IsCoprime (5 : ℤ) 13 ∧
      (¬ ∃ qs : List ℤ, 1 ≤ qs.length ∧ qs.length ≤ 3 ∧
        EuclideanDomain.divChainRem 5 13 qs = 0) ∧
      EuclideanDomain.divChainRem (5 : ℤ) 13 [0, 3, -2, -2] = 0 := by
  refine ⟨⟨-5, 2, by decide⟩, ?_, by decide⟩
  rintro ⟨qs, h1, h3, h0⟩
  rcases qs with _ | ⟨q₁, tl⟩
  · simp at h1
  have hid := EuclideanDomain.mul_continuant_sub_mul_continuant_cons_eq_divChainRem 5 13 q₁ tl
  rw [h0, mul_zero] at hid
  have heq : 5 * GenContFract.continuant tl = 13 * GenContFract.continuant (q₁ :: tl) :=
    sub_eq_zero.mp hid
  have hdvd13 : GenContFract.continuant tl ∣ 13 :=
    EuclideanDomain.dvd_of_mul_continuant_eq_mul_continuant_cons heq
  rcases tl with _ | ⟨q₂, _ | ⟨q₃, _ | _⟩⟩
  · simp at heq; omega
  · simp only [GenContFract.continuant_singleton, GenContFract.continuant_cons_cons,
      GenContFract.continuant_nil] at heq hdvd13
    rcases eq_of_dvd_thirteen hdvd13 with rfl | rfl | rfl | rfl <;> omega
  · simp only [GenContFract.continuant_cons_cons, GenContFract.continuant_singleton,
      GenContFract.continuant_nil] at heq hdvd13
    rcases eq_of_dvd_thirteen hdvd13 with hb3 | hb3 | hb3 | hb3
    · rw [hb3] at heq; omega
    · rw [hb3] at heq; omega
    · have ha3 : q₁ * 13 + q₃ = 5 := by rw [hb3] at heq; omega
      have hprod : q₂ * q₃ = 12 := by omega
      have hdvd12 : q₃ ∣ 12 := ⟨q₂, by linarith⟩
      have hq3_hi : q₃ ≤ 12 := Int.le_of_dvd (by decide) hdvd12
      have hq3_lo : -12 ≤ q₃ := by
        have := Int.le_of_dvd (by decide) (neg_dvd.mpr hdvd12)
        omega
      interval_cases q₃ <;> omega
    · have ha3 : q₁ * (-13) + q₃ = -5 := by rw [hb3] at heq; omega
      have hprod : q₂ * q₃ = -14 := by omega
      have hdvd14 : q₃ ∣ 14 := ⟨-q₂, by linarith⟩
      have hq3_hi : q₃ ≤ 14 := Int.le_of_dvd (by decide) hdvd14
      have hq3_lo : -14 ≤ q₃ := by
        have := Int.le_of_dvd (by decide) (neg_dvd.mpr hdvd14)
        omega
      interval_cases q₃ <;> omega
  · simp only [List.length_cons] at h3
    omega

end SharpnessWitness

end PaperLib.NumberField
