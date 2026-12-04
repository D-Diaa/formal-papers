module

public import PaperLib.NumberTheory.MordellTornheim.BetaSeries
public import PaperLib.NumberTheory.MordellTornheim.BradleyZhou
public import PaperLib.NumberTheory.MordellTornheim.FiniteOmega
public import PaperLib.NumberTheory.MultipleZeta.SymmetricShuffle

import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Series Continuation Bridge, Symmetric Multiple Omega Values, and Kaneko--Zagier Conjectures

This module proves the global agreement of Matsumoto's meromorphic continuation
`MultipleZeta.mordellTornheimZeta` with the double Dirichlet series
`MultipleZeta.mordellTornheimSeries` on the entire Okamoto--Onozuka convergence domain
$\Omega_{\mathrm{MT}}$, defines the symmetric multiple omega values
$\omega_{\mathcal{S}}(k_1, \dots, k_r) \in \mathcal{Z} / \pi^2 \mathcal{Z}$ of
Bachmann--Takeyama--Tasaka for positive integer indices (`depth ≠ 1`), evaluates them at depths
$0$ and $2$, defines the canonical open-conjecture `Prop` predicates for the Kaneko--Zagier
conjecture (`MultipleZeta.KanekoZagierConjecture`) and the Bachmann--Takeyama--Tasaka
Mordell--Tornheim analogue (`MultipleZeta.BachmannTakeyamaTasakaConjecture`), proves equivalence
between the harmonic and shuffle formulations of the Kaneko--Zagier conjecture, and proves that
the Bachmann--Takeyama--Tasaka equivalence holds unconditionally on combinations supported in
depths $0$ and $2$.

## Main declarations

- `MultipleZeta.notMem_mordellTornheimSingularSet_of_mem_convDomain`,
  `MultipleZeta.mordellTornheimZeta_eq_mordellTornheimSeries`,
  `MultipleZeta.mordellTornheimZeta_nat`: global agreement
  $\zeta_{\mathrm{MT}}(s_1, s_2; s_3) = \zeta_{\mathrm{MT}}^{\mathrm{ser}}(s_1, s_2; s_3)$ on all
  of $\Omega_{\mathrm{MT}}$ and positive-integer bridge to `mordellTornheimMZV`.
- `MultipleZeta.symmetricMultipleOmega`: symmetric multiple omega value
  $\omega_{\mathcal{S}}(k_1, \dots, k_r) \in \mathcal{Z}_{\mathcal{S}}$ for positive integer
  tuples (`totalized to 0` at length `1` or if any entry is `0`).
- `MultipleZeta.symmetricMultipleOmega_nil`, `MultipleZeta.symmetricMultipleOmega_singleton`,
  `MultipleZeta.symmetricMultipleOmega_pair`: depth-$0$, totalized depth-$1$, and vanishing
  depth-$2$ evaluations of $\omega_{\mathcal{S}}$.
- `MultipleZeta.omega_finite_vs_symmetric_depth_two`: exact matching
  $\omega_{\mathcal{S}}(k_1, k_2) = 0$ and $\omega_{\mathcal{A}}(k_1, k_2) = 0$ for all
  $k_1, k_2 \ge 1$.
- `MultipleZeta.IsAdmissibleMZVIndex`, `MultipleZeta.IsPositiveOmegaIndex`,
  `MultipleZeta.KanekoZagierConjecture`, `MultipleZeta.KanekoZagierShuffleConjecture`,
  `MultipleZeta.kanekoZagierConjecture_iff_shuffle`,
  `MultipleZeta.BachmannTakeyamaTasakaConjecture`: canonical open-conjecture predicates
  and regularization equivalence.
- `MultipleZeta.bachmannTakeyamaTasaka_of_depth_zero_or_two`: unconditional validity of the
  Bachmann--Takeyama--Tasaka relation on linear combinations supported in depths $0$ and $2$.
-/

@[expose] public section

namespace MultipleZeta

open Finset Filter Set
open scoped Topology

section SeriesContinuationBridge

/-- Every point of the Okamoto--Onozuka convergence domain $\Omega_{\mathrm{MT}}$ avoids the
Mordell--Tornheim singular hyperplane locus $\mathcal{S}_{\mathrm{MT}}$. -/
theorem notMem_mordellTornheimSingularSet_of_mem_convDomain {s₁ s₂ s₃ : ℂ}
    (hs : (s₁, s₂, s₃) ∈ mordellTornheimConvDomain) :
    (s₁, s₂, s₃) ∉ mordellTornheimSingularSet := by
  rw [mem_mordellTornheimConvDomain_iff] at hs
  rw [mem_mordellTornheimSingularSet_iff]
  push Not
  refine ⟨fun h ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · have hre := congrArg Complex.re h
    have h2 : ((2 : ℂ)).re = 2 := rfl
    linarith [hs.2.2]
  · have hre := congrArg Complex.re hl
    simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re] at hre
    linarith [hs.1, Nat.cast_nonneg (α := ℝ) l]
  · have hre := congrArg Complex.re hl
    simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re] at hre
    linarith [hs.2.1, Nat.cast_nonneg (α := ℝ) l]

/-- **Global agreement on $\Omega_{\mathrm{MT}}$** (`\label{thm:mt-matsumoto-continuation}`(c)):
on the entire Okamoto--Onozuka convergence domain $\Omega_{\mathrm{MT}}$, Matsumoto's meromorphic
continuation `mordellTornheimZeta` agrees with the double Dirichlet series
`mordellTornheimSeries`. -/
theorem mordellTornheimZeta_eq_mordellTornheimSeries {s₁ s₂ s₃ : ℂ}
    (hs : (s₁, s₂, s₃) ∈ mordellTornheimConvDomain) :
    mordellTornheimZeta s₁ s₂ s₃ = mordellTornheimSeries s₁ s₂ s₃ := by
  have hsub : mordellTornheimConvDomain ⊆ mordellTornheimSingularSetᶜ :=
    fun s hmem ↦ notMem_mordellTornheimSingularSet_of_mem_convDomain hmem
  have hf_an : AnalyticOnNhd ℂ (fun s : ℂ × ℂ × ℂ ↦ mordellTornheimZeta s.1 s.2.1 s.2.2)
      mordellTornheimConvDomain :=
    (differentiableOn_mordellTornheimZeta.mono hsub).analyticOnNhd_of_finiteDimensional
      isOpen_mordellTornheimConvDomain
  have hg_an : AnalyticOnNhd ℂ (fun s : ℂ × ℂ × ℂ ↦ mordellTornheimSeries s.1 s.2.1 s.2.2)
      mordellTornheimConvDomain :=
    differentiableOn_mordellTornheimSeries.analyticOnNhd_of_finiteDimensional
      isOpen_mordellTornheimConvDomain
  let B : Set (ℂ × ℂ × ℂ) :=
    {w | 3 < w.1.re ∧ w.1.re < 4 ∧ 2 < w.2.1.re ∧ w.2.1.re < 9 / 4 ∧
      4 < w.2.2.re ∧ w.2.2.re < 5}
  have hB_open : IsOpen B :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter <|
    (isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const).inter <|
    (isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_fst.comp continuous_snd))).inter <|
    (isOpen_lt (Complex.continuous_re.comp (continuous_fst.comp continuous_snd))
      continuous_const).inter <|
    (isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_snd.comp continuous_snd))).inter <|
    (isOpen_lt (Complex.continuous_re.comp (continuous_snd.comp continuous_snd)) continuous_const)
  let q₀ : ℂ × ℂ × ℂ := (7 / 2, 17 / 8, 9 / 2)
  have hq₀1 : q₀.1.re = 7 / 2 := by dsimp [q₀]; norm_num
  have hq₀2 : q₀.2.1.re = 17 / 8 := by dsimp [q₀]; norm_num
  have hq₀3 : q₀.2.2.re = 9 / 2 := by dsimp [q₀]; norm_num
  have hq₀B : q₀ ∈ B := by
    simp only [B, Set.mem_ofPred_eq, hq₀1, hq₀2, hq₀3]
    norm_num
  have hq₀_conv : q₀ ∈ mordellTornheimConvDomain := by
    simp only [mem_mordellTornheimConvDomain_iff, Complex.add_re, hq₀1, hq₀2, hq₀3]
    norm_num
  have hev : (fun w : ℂ × ℂ × ℂ ↦ mordellTornheimZeta w.1 w.2.1 w.2.2) =ᶠ[𝓝 q₀]
      fun w ↦ mordellTornheimSeries w.1 w.2.1 w.2.2 := by
    filter_upwards [hB_open.mem_nhds hq₀B] with w hw
    rw [mordellTornheimZeta_eq_tsum_box hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2,
      mordellTornheimSeries_def]
    rfl
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an
    isPreconnected_mordellTornheimConvDomain hq₀_conv hev hs

/-- At positive integer arguments $k_1, k_2, k_3 \ge 1$, `mordellTornheimZeta` agrees with the
real Mordell--Tornheim multiple zeta value `mordellTornheimMZV [k₁, k₂, k₃]`. -/
theorem mordellTornheimZeta_nat {k₁ k₂ k₃ : ℕ} (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) (h₃ : 1 ≤ k₃) :
    mordellTornheimZeta k₁ k₂ k₃ = (mordellTornheimMZV [k₁, k₂, k₃] : ℂ) := by
  have hconv : ((k₁ : ℂ), (k₂ : ℂ), (k₃ : ℂ)) ∈ mordellTornheimConvDomain := by
    simp only [mem_mordellTornheimConvDomain_iff, Complex.add_re, Complex.natCast_re]
    have hk₁ : (1 : ℝ) ≤ k₁ := by exact_mod_cast h₁
    have hk₂ : (1 : ℝ) ≤ k₂ := by exact_mod_cast h₂
    have hk₃ : (1 : ℝ) ≤ k₃ := by exact_mod_cast h₃
    exact ⟨by linarith, by linarith, by linarith⟩
  rw [mordellTornheimZeta_eq_mordellTornheimSeries hconv,
    ofReal_mordellTornheimMZV_triple h₁ h₂ h₃]

end SeriesContinuationBridge

section SymmetricMultipleOmega

/-- Canonical lift of a Mordell--Tornheim multiple zeta value into `MultipleZeta.mzvSubalgebra`
via the Bradley--Zhou theorem. -/
noncomputable def mzvSubalgebraOfMordellTornheim (k : List ℕ) : mzvSubalgebra :=
  ⟨mordellTornheimMZV k, mordellTornheimMZV_mem_mzvSubalgebra k⟩

/-- Definitional expansion of `MultipleZeta.mzvSubalgebraOfMordellTornheim`. -/
lemma mzvSubalgebraOfMordellTornheim_def (k : List ℕ) :
    mzvSubalgebraOfMordellTornheim k =
      ⟨mordellTornheimMZV k, mordellTornheimMZV_mem_mzvSubalgebra k⟩ := rfl

@[simp, grind =]
lemma coe_mzvSubalgebraOfMordellTornheim (k : List ℕ) :
    ((mzvSubalgebraOfMordellTornheim k : mzvSubalgebra) : ℝ) = mordellTornheimMZV k := rfl

/-- The symmetric multiple omega sum in $\mathcal{Z}$, defined on positive integer tuples
$(k_1, \dots, k_r)$ with $r \ne 1$ by
$$\sum_{a = 1}^{r} (-1)^{k_a}\,\zeta_{\mathrm{MT}}(k_1, \dots, \widehat{k_a}, \dots, k_r; k_a)
\in \mathcal{Z},$$
and totalized to $0$ when $r = 1$ or some entry is $0$. -/
noncomputable def symmetricOmegaPre (k : List ℕ) : mzvSubalgebra :=
  if _ : k.length ≠ 1 ∧ ∀ c ∈ k, 1 ≤ c then
    ∑ a : Fin k.length,
      ((-1 : mzvSubalgebra) ^ k[a.1]) *
        mzvSubalgebraOfMordellTornheim (k.eraseIdx a.1 ++ [k[a.1]])
  else 0

/-- Definitional expansion of `MultipleZeta.symmetricOmegaPre`. -/
lemma symmetricOmegaPre_def (k : List ℕ) :
    symmetricOmegaPre k =
      if _ : k.length ≠ 1 ∧ ∀ c ∈ k, 1 ≤ c then
        ∑ a : Fin k.length,
          ((-1 : mzvSubalgebra) ^ k[a.1]) *
            mzvSubalgebraOfMordellTornheim (k.eraseIdx a.1 ++ [k[a.1]])
      else 0 := rfl

/-- The symmetric multiple omega value $\omega_{\mathcal{S}}(k_1, \dots, k_r) \in
\mathcal{Z}_{\mathcal{S}} = \mathcal{Z} / \pi^2 \mathcal{Z}$ for positive integer tuples
with depth $\ne 1$ (totalized to $0$ at depth $1$ or if some entry vanishes). -/
noncomputable def symmetricMultipleOmega (k : List ℕ) : SymmetricMZVQuot :=
  mkSymmetricMZV (symmetricOmegaPre k)

/-- Definitional expansion of `MultipleZeta.symmetricMultipleOmega`. -/
lemma symmetricMultipleOmega_def (k : List ℕ) :
    symmetricMultipleOmega k = mkSymmetricMZV (symmetricOmegaPre k) := rfl

/-- Totalization of `MultipleZeta.symmetricMultipleOmega` at depth $1$. -/
theorem symmetricMultipleOmega_of_length_eq_one {k : List ℕ} (hk : k.length = 1) :
    symmetricMultipleOmega k = 0 := by
  rw [symmetricMultipleOmega_def, symmetricOmegaPre_def, dite_eq_right (by omega), map_zero]

/-- Totalization of `MultipleZeta.symmetricMultipleOmega` when some entry of `k` vanishes. -/
theorem symmetricMultipleOmega_of_exists_zero {k : List ℕ} (hk : ¬ ∀ c ∈ k, 1 ≤ c) :
    symmetricMultipleOmega k = 0 := by
  rw [symmetricMultipleOmega_def, symmetricOmegaPre_def, dite_eq_right (fun h ↦ hk h.2), map_zero]

/-- At the empty index, `symmetricMultipleOmega [] = 0`. -/
@[simp, grind =]
theorem symmetricMultipleOmega_nil : symmetricMultipleOmega [] = 0 := by
  rw [symmetricMultipleOmega_def, symmetricOmegaPre_def, dite_eq_left (by simp)]
  simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, map_zero]

/-- At depth $1$, `symmetricMultipleOmega [k₀] = 0`. -/
@[simp, grind =]
theorem symmetricMultipleOmega_singleton (k₀ : ℕ) : symmetricMultipleOmega [k₀] = 0 :=
  symmetricMultipleOmega_of_length_eq_one rfl

/-- Exact pre-quotient formula for `symmetricOmegaPre` at depth $2$. -/
theorem symmetricOmegaPre_pair {k₁ k₂ : ℕ} (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) :
    symmetricOmegaPre [k₁, k₂] =
      ((-1 : mzvSubalgebra) ^ k₁ + (-1 : mzvSubalgebra) ^ k₂) *
        harmonicRegList [k₁ + k₂] := by
  have hk : [k₁, k₂].length ≠ 1 ∧ ∀ c ∈ [k₁, k₂], 1 ≤ c := ⟨by simp, fun c hc ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> assumption⟩
  rw [symmetricOmegaPre_def, dite_eq_left hk]
  have hsum : (∑ a : Fin ([k₁, k₂].length : ℕ),
      ((-1 : mzvSubalgebra) ^ [k₁, k₂][a.1]) *
        mzvSubalgebraOfMordellTornheim ([k₁, k₂].eraseIdx a.1 ++ [[k₁, k₂][a.1]])) =
      ((-1 : mzvSubalgebra) ^ k₁) * mzvSubalgebraOfMordellTornheim [k₂, k₁] +
      ((-1 : mzvSubalgebra) ^ k₂) * mzvSubalgebraOfMordellTornheim [k₁, k₂] := by
    rw [Finset.sum_fin_eq_sum_range]
    simp [Finset.sum_range_succ]
  rw [hsum]
  apply Subtype.ext
  have h12 : ((mzvSubalgebraOfMordellTornheim [k₂, k₁] : mzvSubalgebra) : ℝ) = mzv [k₂ + k₁] := by
    rw [coe_mzvSubalgebraOfMordellTornheim, mordellTornheimMZV_pair h₂ h₁]
  have h21 : ((mzvSubalgebraOfMordellTornheim [k₁, k₂] : mzvSubalgebra) : ℝ) = mzv [k₁ + k₂] := by
    rw [coe_mzvSubalgebraOfMordellTornheim, mordellTornheimMZV_pair h₁ h₂]
  have hreg : ((harmonicRegList [k₁ + k₂] : mzvSubalgebra) : ℝ) = mzv [k₁ + k₂] :=
    coe_harmonicRegList_of_admissible
      (fun c hc ↦ by simp only [List.mem_singleton] at hc; subst hc; omega)
      (fun _ ↦ by simp only [List.getLast_singleton]; omega)
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow,
    Subalgebra.coe_neg, Subalgebra.coe_one, h12, h21, hreg, add_comm k₂ k₁]
  ring

/-- **Depth-$2$ vanishing of $\omega_{\mathcal{S}}$**: for all positive integers $k_1, k_2 \ge 1$,
$\omega_{\mathcal{S}}(k_1, k_2) = 0$ in $\mathcal{Z}_{\mathcal{S}}$. -/
@[simp, grind =]
theorem symmetricMultipleOmega_pair {k₁ k₂ : ℕ} (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) :
    symmetricMultipleOmega [k₁, k₂] = 0 := by
  rw [symmetricMultipleOmega_def, symmetricOmegaPre_pair h₁ h₂, map_mul]
  rcases Nat.even_or_odd (k₁ + k₂) with heven | hodd
  · obtain ⟨m, hm⟩ := heven
    have hm_pos : 1 ≤ m := by omega
    have hsum : k₁ + k₂ = 2 * m := by omega
    rw [hsum]
    have hz : mkSymmetricMZV (harmonicRegList [2 * m]) = 0 :=
      mkSymmetricMZV_eq_zero_iff.mpr (riemannZeta_two_mul_mem_piSqIdeal hm_pos)
    rw [hz, mul_zero]
  · have hpar : (-1 : SymmetricMZVQuot) ^ k₁ + (-1 : SymmetricMZVQuot) ^ k₂ = 0 := by
      rcases Nat.even_or_odd k₁ with hk1 | hk1 <;> rcases Nat.even_or_odd k₂ with hk2 | hk2
      · exact absurd (Even.add hk1 hk2) (Nat.not_even_iff_odd.mpr hodd)
      · rw [hk1.neg_one_pow, hk2.neg_one_pow, add_neg_cancel]
      · rw [hk1.neg_one_pow, hk2.neg_one_pow, neg_add_cancel]
      · exact absurd (Odd.add_odd hk1 hk2) (Nat.not_even_iff_odd.mpr hodd)
    have hmap : mkSymmetricMZV ((-1 : mzvSubalgebra) ^ k₁ + (-1 : mzvSubalgebra) ^ k₂) = 0 := by
      simpa only [map_add, map_pow, map_neg, map_one] using hpar
    rw [hmap, zero_mul]

/-- Explicit cyclic three-term representation of $\omega_{\mathcal{S}}(k_1, k_2, k_3)$ for
positive integers $k_1, k_2, k_3 \ge 1$. -/
theorem symmetricMultipleOmega_triple_eq {k₁ k₂ k₃ : ℕ} (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) (h₃ : 1 ≤ k₃) :
    symmetricMultipleOmega [k₁, k₂, k₃] =
      mkSymmetricMZV
        (((-1 : mzvSubalgebra) ^ k₁) * mzvSubalgebraOfMordellTornheim [k₂, k₃, k₁] +
         ((-1 : mzvSubalgebra) ^ k₂) * mzvSubalgebraOfMordellTornheim [k₁, k₃, k₂] +
         ((-1 : mzvSubalgebra) ^ k₃) * mzvSubalgebraOfMordellTornheim [k₁, k₂, k₃]) := by
  have hk : [k₁, k₂, k₃].length ≠ 1 ∧ ∀ c ∈ [k₁, k₂, k₃], 1 ≤ c := ⟨by simp, fun c hc ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> assumption⟩
  rw [symmetricMultipleOmega_def, symmetricOmegaPre_def, dite_eq_left hk]
  have hsum : (∑ a : Fin ([k₁, k₂, k₃].length : ℕ),
      ((-1 : mzvSubalgebra) ^ [k₁, k₂, k₃][a.1]) *
        mzvSubalgebraOfMordellTornheim ([k₁, k₂, k₃].eraseIdx a.1 ++ [[k₁, k₂, k₃][a.1]])) =
      ((-1 : mzvSubalgebra) ^ k₁) * mzvSubalgebraOfMordellTornheim [k₂, k₃, k₁] +
      ((-1 : mzvSubalgebra) ^ k₂) * mzvSubalgebraOfMordellTornheim [k₁, k₃, k₂] +
      ((-1 : mzvSubalgebra) ^ k₃) * mzvSubalgebraOfMordellTornheim [k₁, k₂, k₃] := by
    rw [Finset.sum_fin_eq_sum_range]
    simp [Finset.sum_range_succ, add_assoc]
  rw [hsum]

end SymmetricMultipleOmega

section Conjectures

/-- Admissible positive-integer MZV index predicate: every entry of `k` is $\ge 1$ (empty list
included). -/
def IsAdmissibleMZVIndex (k : List ℕ) : Prop :=
  ∀ c ∈ k, 1 ≤ c

/-- Definitional unfolding of `MultipleZeta.IsAdmissibleMZVIndex`. -/
lemma isAdmissibleMZVIndex_def (k : List ℕ) :
    IsAdmissibleMZVIndex k = ∀ c ∈ k, 1 ≤ c := rfl

/-- Positive-integer index predicate for multiple omega values: every entry is $\ge 1$ and the
depth differs from $1$. -/
def IsPositiveOmegaIndex (k : List ℕ) : Prop :=
  k.length ≠ 1 ∧ ∀ c ∈ k, 1 ≤ c

/-- Definitional unfolding of `MultipleZeta.IsPositiveOmegaIndex`. -/
lemma isPositiveOmegaIndex_def (k : List ℕ) :
    IsPositiveOmegaIndex k = (k.length ≠ 1 ∧ ∀ c ∈ k, 1 ≤ c) := rfl

/-- **Kaneko--Zagier conjecture**: for every finitely supported family $(a_{\bm{k}})_{\bm{k} \in
\mathbb{I}^+}$ of rational coefficients, a linear relation holds among symmetric multiple zeta
values in $\mathcal{Z} / \pi^2 \mathcal{Z}$ if and only if the same relation holds among finite
multiple zeta values in $\mathcal{A}$. -/
def KanekoZagierConjecture : Prop :=
  ∀ (S : Finset (List ℕ)), (∀ k ∈ S, IsAdmissibleMZVIndex k) →
    ∀ a : List ℕ → ℚ,
      (∑ k ∈ S, a k • symmetricMultipleZeta k = 0) ↔
        (∑ k ∈ S, a k • finiteMultipleZetaList k = 0)

/-- Definitional unfolding of `MultipleZeta.KanekoZagierConjecture`. -/
lemma kanekoZagierConjecture_def :
    KanekoZagierConjecture =
      ∀ (S : Finset (List ℕ)), (∀ k ∈ S, IsAdmissibleMZVIndex k) →
        ∀ a : List ℕ → ℚ,
          (∑ k ∈ S, a k • symmetricMultipleZeta k = 0) ↔
            (∑ k ∈ S, a k • finiteMultipleZetaList k = 0) := rfl

/-- Shuffle-regularized formulation of the Kaneko--Zagier conjecture using
$\pi_{\mathcal{S}} \circ \zeta_{\mathcal{S}}^{\mathrm{sh}}$. -/
def KanekoZagierShuffleConjecture : Prop :=
  ∀ (S : Finset (List ℕ)), (∀ k ∈ S, IsAdmissibleMZVIndex k) →
    ∀ a : List ℕ → ℚ,
      (∑ k ∈ S, a k • mkSymmetricMZV (symmetricMZVShufflePre
        (MonoidAlgebra.single (hoffmanWordOfIndex k) 1)) = 0) ↔
        (∑ k ∈ S, a k • finiteMultipleZetaList k = 0)

/-- Equivalence between the harmonic-regularized and shuffle-regularized formulations of the
Kaneko--Zagier conjecture (`\label{prop:mt-kz-properties}`(a)). -/
theorem kanekoZagierConjecture_iff_shuffle :
    KanekoZagierConjecture ↔ KanekoZagierShuffleConjecture := by
  have hcongr : ∀ (S : Finset (List ℕ)), (∀ k ∈ S, IsAdmissibleMZVIndex k) →
      ∀ a : List ℕ → ℚ,
        (∑ k ∈ S, a k • symmetricMultipleZeta k) =
          ∑ k ∈ S, a k • mkSymmetricMZV (symmetricMZVShufflePre
            (MonoidAlgebra.single (hoffmanWordOfIndex k) 1)) := by
    intro S hS a
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpos : ∀ c ∈ k, 1 ≤ c := hS k hk
    have hmem : MonoidAlgebra.single (hoffmanWordOfIndex k) 1 ∈ HoffmanOne :=
      single_mem_hoffmanOne (isHoffmanOneWord_wordOfIndex k) 1
    have hpre := mkSymmetricMZV_symmetricMZVPre_eq_shufflePre hmem
    have hev : hoffmanEval symmetricMZVPre (MonoidAlgebra.single (hoffmanWordOfIndex k) 1) =
        symmetricMZVPre k := hoffmanEval_wordOfIndex symmetricMZVPre hpos
    rw [symmetricMultipleZeta_def, ← hev, hpre]
  constructor
  · intro h S hS a
    rw [← hcongr S hS a]
    exact h S hS a
  · intro h S hS a
    rw [hcongr S hS a]
    exact h S hS a

/-- **Bachmann--Takeyama--Tasaka conjecture** (Mordell--Tornheim analogue of the Kaneko--Zagier
conjecture on positive integer indices with depth $\ne 1$). -/
def BachmannTakeyamaTasakaConjecture : Prop :=
  ∀ (S : Finset (List ℕ)), (∀ k ∈ S, IsPositiveOmegaIndex k) →
    ∀ a : List ℕ → ℚ,
      (∑ k ∈ S, a k • symmetricMultipleOmega k = 0) ↔
        (∑ k ∈ S, a k • finiteMultipleOmega (k.map Nat.cast) = 0)

/-- Definitional unfolding of `MultipleZeta.BachmannTakeyamaTasakaConjecture`. -/
lemma bachmannTakeyamaTasakaConjecture_def :
    BachmannTakeyamaTasakaConjecture =
      ∀ (S : Finset (List ℕ)), (∀ k ∈ S, IsPositiveOmegaIndex k) →
        ∀ a : List ℕ → ℚ,
          (∑ k ∈ S, a k • symmetricMultipleOmega k = 0) ↔
            (∑ k ∈ S, a k • finiteMultipleOmega (k.map Nat.cast) = 0) := rfl

/-- Exact depth-$2$ matching of symmetric and finite multiple omega values
(`\label{prop:mt-kz-properties}`(c)): both $\omega_{\mathcal{S}}(k_1, k_2)$ and
$\omega_{\mathcal{A}}(k_1, k_2)$ vanish for all $k_1, k_2 \ge 1$. -/
theorem omega_finite_vs_symmetric_depth_two {k₁ k₂ : ℕ} (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) :
    symmetricMultipleOmega [k₁, k₂] = 0 ∧
      finiteMultipleOmega ([k₁, k₂].map Nat.cast) = 0 := by
  refine ⟨symmetricMultipleOmega_pair h₁ h₂, ?_⟩
  simp only [List.map_cons, List.map_nil]
  exact finiteMultipleOmega_pair_of_pos (by exact_mod_cast h₁) (by exact_mod_cast h₂)

/-- Unconditional verification of the Bachmann--Takeyama--Tasaka equivalence for every linear
combination supported on positive-integer indices of depth $0$ or $2$. -/
theorem bachmannTakeyamaTasaka_of_depth_zero_or_two (S : Finset (List ℕ))
    (hS : ∀ k ∈ S, IsPositiveOmegaIndex k ∧ (k.length = 0 ∨ k.length = 2))
    (a : List ℕ → ℚ) :
    (∑ k ∈ S, a k • symmetricMultipleOmega k = 0) ↔
      (∑ k ∈ S, a k • finiteMultipleOmega (k.map Nat.cast) = 0) := by
  have hs_zero : ∑ k ∈ S, a k • symmetricMultipleOmega k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨⟨_, hpos⟩, hlen⟩ := hS k hk
    rcases hlen with h0 | h2
    · obtain rfl := List.length_eq_zero_iff.mp h0
      rw [symmetricMultipleOmega_nil, smul_zero]
    · rcases k with _ | ⟨k₁, _ | ⟨k₂, _ | rest⟩⟩ <;> simp at h2
      have h1 : 1 ≤ k₁ := hpos k₁ List.mem_cons_self
      have h2' : 1 ≤ k₂ := hpos k₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [symmetricMultipleOmega_pair h1 h2', smul_zero]
  have hf_zero : ∑ k ∈ S, a k • finiteMultipleOmega (k.map Nat.cast) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨⟨_, hpos⟩, hlen⟩ := hS k hk
    rcases hlen with h0 | h2
    · obtain rfl := List.length_eq_zero_iff.mp h0
      rw [List.map_nil, finiteMultipleOmega_nil, smul_zero]
    · rcases k with _ | ⟨k₁, _ | ⟨k₂, _ | rest⟩⟩ <;> simp at h2
      have h1 : 1 ≤ k₁ := hpos k₁ List.mem_cons_self
      have h2' : 1 ≤ k₂ := hpos k₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [(omega_finite_vs_symmetric_depth_two h1 h2').2, smul_zero]
  simp only [hs_zero, hf_zero]

end Conjectures

end MultipleZeta
