/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AutomorphicForm.RankinSelbergSchur
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Multiplicative
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Convolution.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Cuspidal Automorphic Families and Rankin–Selberg $L$-Functions

Infrastructure over a number field $F$ for normalized cuspidal automorphic representations of
$\mathrm{GL}_n(\mathbb{A}_F)$, Rankin–Selberg families $L(s, \pi \times \pi')$, analytic
conductors, analytic zero multiplicities and zero-counting functions
$N_{\pi \times \pi'}(\sigma, T)$, canonical open conjectures
(`RankinSelbergGRH`, `RankinSelbergGRC`, `RankinSelbergGLH`), and nontriviality realizations
over $\mathbb{Q}$.

## Main declarations

- `PaperLib.NumberTheory.AutomorphicForm.lrsExponent`, `archLocalDegree`,
  `sum_archLocalDegree_eq_finrank`
- `PaperLib.NumberTheory.AutomorphicForm.AutomorphicCuspRep`, `.analyticConductorAt`,
  `.analyticConductor`, `.contragredient`
- `PaperLib.NumberTheory.AutomorphicForm.idealsOfNormLe`, `RankinSelbergFamily`,
  `RankinSelbergFamily.rsAnalyticConductorAt`, `.rsZeroMult`, `.rsZeroBox`, `.rsZeroCount`,
  `.rsPoleOrder`, `.rsUnramifiedResidue`, `.rsUnramifiedL`, `.mollifier`
- `PaperLib.NumberTheory.AutomorphicForm.RankinSelbergGRH`, `RankinSelbergGRC`,
  `RankinSelbergGLH`
- `PaperLib.NumberTheory.AutomorphicForm.witnessAutomorphicCuspRep`, `natAutomorphicCuspRep`,
  `witnessRankinSelbergFamily`, `nonGRHRankinSelbergFamily`

## References

- H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika, *Rankin–Selberg Convolutions*,
  Amer. J. Math. **105** (1983), 367–464, doi:10.2307/2374264.
- W. Luo, Z. Rudnick, and P. Sarnak, *On the generalized Ramanujan conjecture for $\mathrm{GL}(n)$*,
  Proc. Sympos. Pure Math. **66**, Part 2, Amer. Math. Soc. (1999), 301–310,
  doi:10.1090/pspum/066.2/1703764.
- V. Blomer and F. Brumley, *On the Ramanujan conjecture over number fields*,
  Ann. of Math. **174** (2011), 581–605, doi:10.4007/annals.2011.174.1.18.
- H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Grad. Stud. Math. **53**,
  Amer. Math. Soc. (2002), doi:10.1090/gsm/053.
- D. Goldfeld, *Automorphic Forms and $L$-Functions for the Group $\mathrm{GL}(n, \mathbb{R})$*,
  Cambridge Univ. Press (2006).
-/

public section

open AutomorphicForm Complex Finset IsDedekindDomain NumberField
open scoped nonZeroDivisors NumberField

namespace PaperLib.NumberTheory.AutomorphicForm

/-! ### 1. Number-Field Preliminaries & `AutomorphicCuspRep` -/

section NumberFieldPrelims

/-- Luo–Rudnick–Sarnak uniform exponent $\theta_n = \frac{1}{2} - \frac{1}{n^2 + 1}$ toward the
generalized Ramanujan conjecture on $\mathrm{GL}_n$. -/
@[expose] noncomputable def lrsExponent (n : ℕ) : ℝ := 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)

/-- Definitional unfolding of `PaperLib.NumberTheory.AutomorphicForm.lrsExponent`. -/
lemma lrsExponent_def (n : ℕ) : lrsExponent n = 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1) := rfl

@[simp, grind =] theorem lrsExponent_zero : lrsExponent 0 = -(1 / 2 : ℝ) := by
  rw [lrsExponent_def]; norm_num

@[simp, grind =] theorem lrsExponent_one : lrsExponent 1 = 0 := by rw [lrsExponent_def]; norm_num

@[simp, grind =] theorem lrsExponent_two : lrsExponent 2 = 3 / 10 := by
  rw [lrsExponent_def]; norm_num

/-- Nonnegativity of `lrsExponent n` for $n \ge 1$. -/
theorem lrsExponent_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ lrsExponent n := by
  rw [lrsExponent_def]; have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    (by nlinarith : (2 : ℝ) ≤ (n : ℝ) ^ 2 + 1)]

/-- Strict upper bound `lrsExponent n < 1 / 2` for all $n$. -/
theorem lrsExponent_lt_half (n : ℕ) : lrsExponent n < 1 / 2 := by
  rw [lrsExponent_def]; linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 + 1)]

/-- Monotonicity of `lrsExponent` in the rank $n$. -/
theorem lrsExponent_mono {m n : ℕ} (hmn : m ≤ n) : lrsExponent m ≤ lrsExponent n := by
  rw [lrsExponent_def, lrsExponent_def]
  have hle : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) ^ 2 + 1)
    (by nlinarith : (m : ℝ) ^ 2 + 1 ≤ (n : ℝ) ^ 2 + 1)]

/-- Local archimedean degree $d(v) \in \{1, 2\}$ of an infinite place $v$ of a field $F$,
equal to $1$ if $v$ is real and $2$ if $v$ is complex. -/
@[expose] noncomputable def archLocalDegree {F : Type*} [Field F] (v : InfinitePlace F) : ℕ :=
  let := Classical.propDecidable
  if v.IsReal then 1 else 2

/-- Definitional unfolding of `archLocalDegree`. -/
lemma archLocalDegree_def {F : Type*} [Field F] (v : InfinitePlace F) :
    archLocalDegree v = let := Classical.propDecidable; if v.IsReal then 1 else 2 := rfl

@[simp]
theorem archLocalDegree_of_isReal {F : Type*} [Field F]
    {v : InfinitePlace F} (hv : v.IsReal) : archLocalDegree v = 1 := by
  classical simp [archLocalDegree, hv]

@[simp]
theorem archLocalDegree_of_isComplex {F : Type*} [Field F]
    {v : InfinitePlace F} (hv : v.IsComplex) : archLocalDegree v = 2 := by
  classical simp [archLocalDegree, InfinitePlace.not_isReal_iff_isComplex.mpr hv]

/-- Lower bound `1 ≤ archLocalDegree v` for every infinite place $v$. -/
theorem one_le_archLocalDegree {F : Type*} [Field F] (v : InfinitePlace F) :
    1 ≤ archLocalDegree v := by
  classical rw [archLocalDegree_def]; split_ifs <;> decide

/-- Upper bound `archLocalDegree v ≤ 2` for every infinite place $v$. -/
theorem archLocalDegree_le_two {F : Type*} [Field F] (v : InfinitePlace F) :
    archLocalDegree v ≤ 2 := by
  classical rw [archLocalDegree_def]; split_ifs <;> decide

/-- Degree identity $\sum_{v \mid \infty} d(v) = [F : \mathbb{Q}]$. -/
theorem sum_archLocalDegree_eq_finrank (F : Type*) [Field F] [NumberField F] :
    ∑ v : InfinitePlace F, archLocalDegree v = Module.finrank ℚ F := by
  classical
  exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans InfinitePlace.sum_mult_eq

end NumberFieldPrelims

section CuspRep

/-- Normalized cuspidal automorphic representation $\pi \in \mathfrak{F}_n$ over a number field
$F$, carrying its arithmetic conductor $\mathfrak{q}_\pi \neq \bot$, local Satake parameters
$A_\pi(\mathfrak{p})$, archimedean Langlands parameters $\mu_{j,\pi}(v)$, Luo–Rudnick–Sarnak
estimates, and nonvanishing of unramified Satake parameters. -/
@[ext]
structure AutomorphicCuspRep (F : Type*) [Field F] [NumberField F] (n : ℕ) where
  /-- Arithmetic conductor ideal $\mathfrak{q}_\pi \subseteq \mathcal{O}_F$. -/
  conductor : Ideal (𝓞 F)
  /-- Non-vanishing of the arithmetic conductor ideal $\mathfrak{q}_\pi \neq \bot$. -/
  conductor_ne_bot : conductor ≠ ⊥
  /-- Local Satake parameters $A_\pi(\mathfrak{p}) = \{\alpha_{1,\pi}(\mathfrak{p}), \ldots,
  \alpha_{n,\pi}(\mathfrak{p})\}$ at height-one prime ideals $\mathfrak{p}$. -/
  satake : HeightOneSpectrum (𝓞 F) → Fin n → ℂ
  /-- Archimedean Langlands parameters $\mu_{j,\pi}(v)$ at infinite places $v \mid \infty$. -/
  archParam : InfinitePlace F → Fin n → ℂ
  /-- Luo–Rudnick–Sarnak non-archimedean bound $|\alpha_{j,\pi}(\mathfrak{p})| \le
  \mathrm{N}\mathfrak{p}^{\theta_n}$. -/
  lrs_finite : ∀ p j, ‖satake p j‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ lrsExponent n
  /-- Luo–Rudnick–Sarnak archimedean bound $\mathrm{Re}\,\mu_{j,\pi}(v) \ge -\theta_n$. -/
  lrs_arch : ∀ v j, -lrsExponent n ≤ (archParam v j).re
  /-- Nonvanishing of Satake parameters at primes $\mathfrak{p} \nmid \mathfrak{q}_\pi$. -/
  unramified_satake_ne_zero : ∀ p, ¬ (conductor ≤ p.asIdeal) → ∀ j, satake p j ≠ 0

namespace AutomorphicCuspRep

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}

/-- Shifted analytic conductor $C(\pi, t)$ of $\pi \in \mathfrak{F}_n$ at real ordinate $t$:
$|D_F|^n \mathrm{N}\mathfrak{q}_\pi \prod_{v \mid \infty} \prod_{j=1}^n
(3 + |i t + \mu_{j,\pi}(v)|^{d(v)})$. -/
@[expose] noncomputable def analyticConductorAt (π : AutomorphicCuspRep F n) (t : ℝ) : ℝ :=
  (|(discr F : ℝ)|) ^ n * (Ideal.absNorm π.conductor : ℝ) *
    ∏ v : InfinitePlace F, ∏ j : Fin n,
      (3 + ‖(t : ℂ) * Complex.I + π.archParam v j‖ ^ archLocalDegree v)

/-- Definitional unfolding of `AutomorphicCuspRep.analyticConductorAt`. -/
lemma analyticConductorAt_def (π : AutomorphicCuspRep F n) (t : ℝ) :
    π.analyticConductorAt t =
      (|(discr F : ℝ)|) ^ n * (Ideal.absNorm π.conductor : ℝ) *
        ∏ v : InfinitePlace F, ∏ j : Fin n,
          (3 + ‖(t : ℂ) * Complex.I + π.archParam v j‖ ^ archLocalDegree v) := rfl

/-- Analytic conductor $C(\pi) = C(\pi, 0)$ of a normalized cuspidal automorphic representation. -/
@[expose] noncomputable def analyticConductor (π : AutomorphicCuspRep F n) : ℝ :=
  π.analyticConductorAt 0

/-- Definitional unfolding of `AutomorphicCuspRep.analyticConductor`. -/
lemma analyticConductor_def (π : AutomorphicCuspRep F n) :
    π.analyticConductor = π.analyticConductorAt 0 := rfl

/-- Lower bound $3^{n |\Sigma_\infty(F)|} \le C(\pi, t)$ for all $\pi \in \mathfrak{F}_n$. -/
theorem three_pow_le_analyticConductorAt (π : AutomorphicCuspRep F n) (t : ℝ) :
    (3 : ℝ) ^ (n * Fintype.card (InfinitePlace F)) ≤ π.analyticConductorAt t := by
  rw [analyticConductorAt_def]
  have hd : 1 ≤ (|(discr F : ℝ)|) ^ n :=
    one_le_pow₀ (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hq : 1 ≤ (Ideal.absNorm π.conductor : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp π.conductor_ne_bot)
  have hprod : (3 : ℝ) ^ (n * Fintype.card (InfinitePlace F)) ≤
      ∏ v : InfinitePlace F, ∏ j : Fin n,
        (3 + ‖(t : ℂ) * Complex.I + π.archParam v j‖ ^ archLocalDegree v) := by
    rw [show (3 : ℝ) ^ (n * Fintype.card (InfinitePlace F)) =
      ∏ _v : InfinitePlace F, ∏ _j : Fin n, (3 : ℝ) by simp [Finset.prod_const, pow_mul]]
    gcongr with v _ j _
    linarith [show 0 ≤ ‖(t : ℂ) * Complex.I + π.archParam v j‖ ^ archLocalDegree v by positivity]
  simpa using
    mul_le_mul (one_le_mul_of_one_le_of_one_le hd hq) hprod (by positivity) (by positivity)

/-- Uniform lower bound $1 \le C(\pi, t)$ for all $\pi \in \mathfrak{F}_n$ and
$t \in \mathbb{R}$. -/
theorem one_le_analyticConductorAt (π : AutomorphicCuspRep F n) (t : ℝ) :
    1 ≤ π.analyticConductorAt t :=
  le_trans (one_le_pow₀ (by norm_num)) (π.three_pow_le_analyticConductorAt t)

/-- Uniform lower bound $1 \le C(\pi)$ for all $\pi \in \mathfrak{F}_n$. -/
theorem one_le_analyticConductor (π : AutomorphicCuspRep F n) : 1 ≤ π.analyticConductor :=
  π.one_le_analyticConductorAt 0

/-- Strict positivity $0 < C(\pi, t)$. -/
theorem analyticConductorAt_pos (π : AutomorphicCuspRep F n) (t : ℝ) :
    0 < π.analyticConductorAt t := lt_of_lt_of_le zero_lt_one (π.one_le_analyticConductorAt t)

/-- Strict positivity $0 < C(\pi)$. -/
theorem analyticConductor_pos (π : AutomorphicCuspRep F n) : 0 < π.analyticConductor :=
  π.analyticConductorAt_pos 0

/-- Contragredient representation $\widetilde{\pi} \in \mathfrak{F}_n$, with unchanged conductor
$\mathfrak{q}_{\widetilde{\pi}} = \mathfrak{q}_\pi$ and conjugated Satake and Langlands
parameters. -/
@[expose] def contragredient (π : AutomorphicCuspRep F n) : AutomorphicCuspRep F n where
  conductor := π.conductor
  conductor_ne_bot := π.conductor_ne_bot
  satake p j := star (π.satake p j)
  archParam v j := star (π.archParam v j)
  lrs_finite p j := by simpa only [norm_star] using π.lrs_finite p j
  lrs_arch v j := by simpa only [Complex.star_def, Complex.conj_re] using π.lrs_arch v j
  unramified_satake_ne_zero p hp j := star_ne_zero.mpr (π.unramified_satake_ne_zero p hp j)

@[simp] theorem conductor_contragredient (π : AutomorphicCuspRep F n) :
    π.contragredient.conductor = π.conductor := rfl

@[simp] theorem satake_contragredient (π : AutomorphicCuspRep F n) (p : HeightOneSpectrum (𝓞 F))
    (j : Fin n) : π.contragredient.satake p j = starRingEnd ℂ (π.satake p j) := rfl

@[simp] theorem archParam_contragredient (π : AutomorphicCuspRep F n) (v : InfinitePlace F)
    (j : Fin n) : π.contragredient.archParam v j = starRingEnd ℂ (π.archParam v j) := rfl

@[simp] theorem contragredient_contragredient (π : AutomorphicCuspRep F n) :
    π.contragredient.contragredient = π := by cases π; simp [contragredient]

/-- Analytic conductor invariance $C(\widetilde{\pi}) = C(\pi)$ under contragredient duality. -/
@[simp] theorem analyticConductor_contragredient (π : AutomorphicCuspRep F n) :
    π.contragredient.analyticConductor = π.analyticConductor := by
  simp only [analyticConductor, analyticConductorAt, conductor_contragredient,
    archParam_contragredient]
  congr 1; refine Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.norm_conj]

/-- Symmetry of shifted analytic conductors $C(\widetilde{\pi}, -t) = C(\pi, t)$. -/
theorem analyticConductorAt_contragredient_neg (π : AutomorphicCuspRep F n) (t : ℝ) :
    π.contragredient.analyticConductorAt (-t) = π.analyticConductorAt t := by
  simp only [analyticConductorAt, conductor_contragredient, archParam_contragredient]
  congr 1; refine Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have hconj : ((-t : ℝ) : ℂ) * Complex.I + starRingEnd ℂ (π.archParam v j) =
      starRingEnd ℂ ((t : ℂ) * Complex.I + π.archParam v j) := by simp
  rw [hconj, Complex.norm_conj]

end AutomorphicCuspRep
end CuspRep

/-! ### 2. Ideal Norm Finsets, `RankinSelbergFamily`, and Zero Counting -/

section RankinSelbergFamilySection

lemma finite_idealsOfNormLe (F : Type*) [Field F] [NumberField F] (X : ℝ) :
    {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ X}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 F) ⌊X⌋₊).subset fun _ hI ↦
    Nat.le_floor hI.2

/-- Finite set of all nonzero integral ideals $I \subseteq \mathcal{O}_F$ with
$\mathrm{N}(I) \le X$. -/
@[expose] noncomputable def idealsOfNormLe (F : Type*) [Field F] [NumberField F] (X : ℝ) :
    Finset (Ideal (𝓞 F)) := (finite_idealsOfNormLe F X).toFinset

/-- Definitional unfolding of `idealsOfNormLe`. -/
lemma idealsOfNormLe_def (F : Type*) [Field F] [NumberField F] (X : ℝ) :
    idealsOfNormLe F X = (finite_idealsOfNormLe F X).toFinset := rfl

@[simp, grind =] theorem mem_idealsOfNormLe_iff {F : Type*} [Field F] [NumberField F] {X : ℝ}
    {I : Ideal (𝓞 F)} : I ∈ idealsOfNormLe F X ↔ I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ X := by
  rw [idealsOfNormLe_def, Set.Finite.mem_toFinset]; rfl

/-- Monotonicity of `idealsOfNormLe` in the norm bound $X$. -/
theorem idealsOfNormLe_mono {F : Type*} [Field F] [NumberField F] {X₁ X₂ : ℝ} (hX : X₁ ≤ X₂) :
    idealsOfNormLe F X₁ ⊆ idealsOfNormLe F X₂ := fun _ hI ↦ by
  rw [mem_idealsOfNormLe_iff] at hI ⊢; exact ⟨hI.1, hI.2.trans hX⟩

/-- Global family of normalized cuspidal automorphic representations $\mathfrak{F}_n$ over a number
field $F$, equipped with contragredient duality, finite analytic-conductor cutoffs
$\mathfrak{F}_n(Q)$, Rankin–Selberg conductors, local Satake and archimedean parameters, Dirichlet
and Möbius/von Mangoldt coefficients coupled to the underlying cuspidal representations, and
analytic Rankin–Selberg $L$-functions $L(s, \pi \times \pi')$ summing the Dirichlet series on
$\mathrm{Re}(s) > 1$ with analytic continuation to $\{\mathrm{Re}(s) > 0\} \setminus \{1\}$ and
meromorphy at $s = 1$. -/
structure RankinSelbergFamily (F : Type*) [Field F] [NumberField F] where
  /-- Rank-indexed carrier type $\mathfrak{F}_n$ of normalized cuspidal representations. -/
  Rep : ℕ → Type
  /-- Decidable equality on each $\mathfrak{F}_n$. -/
  instDecidableEqRep : ∀ n, DecidableEq (Rep n)
  /-- Underlying `AutomorphicCuspRep` carrying conductor, Satake, and archimedean parameters. -/
  toCuspRep {n : ℕ} : Rep n → AutomorphicCuspRep F n
  /-- Contragredient involution $\pi \mapsto \widetilde{\pi}$ on $\mathfrak{F}_n$. -/
  contragredient {n : ℕ} : Rep n → Rep n
  /-- Involution law $\widetilde{\widetilde{\pi}} = \pi$. -/
  contragredient_involutive {n : ℕ} (π : Rep n) : contragredient (contragredient π) = π
  /-- Compatibility of contragredient with `toCuspRep`. -/
  toCuspRep_contragredient {n : ℕ} (π : Rep n) :
    toCuspRep (contragredient π) = (toCuspRep π).contragredient
  /-- Finite subfamily $\mathfrak{F}_n(Q) = \{\pi \in \mathfrak{F}_n : C(\pi) \le Q\}$. -/
  boundedFamily (n : ℕ) (Q : ℝ) : Finset (Rep n)
  /-- Membership characterization of $\mathfrak{F}_n(Q)$. -/
  mem_boundedFamily_iff {n : ℕ} {Q : ℝ} {π : Rep n} :
    π ∈ boundedFamily n Q ↔ (toCuspRep π).analyticConductor ≤ Q
  /-- Rankin–Selberg arithmetic conductor $\mathfrak{q}_{\pi \times \pi'}$. -/
  rsConductor {n n' : ℕ} : Rep n → Rep n' → Ideal (𝓞 F)
  /-- Non-vanishing of $\mathfrak{q}_{\pi \times \pi'} \neq \bot$. -/
  rsConductor_ne_bot {n n' : ℕ} (π : Rep n) (π' : Rep n') : rsConductor π π' ≠ ⊥
  /-- Local Rankin–Selberg Satake parameters $\alpha_{j,j',\pi \times \pi'}(\mathfrak{p})$. -/
  rsSatake {n n' : ℕ} : Rep n → Rep n' → HeightOneSpectrum (𝓞 F) → Fin n → Fin n' → ℂ
  /-- Unramified Rankin–Selberg Satake parameters equal products of Satake parameters. -/
  rsSatake_unramified {n n' : ℕ} (π : Rep n) (π' : Rep n') (p : HeightOneSpectrum (𝓞 F))
      (hp : ¬ ((toCuspRep π).conductor * (toCuspRep π').conductor ≤ p.asIdeal))
      (j : Fin n) (j' : Fin n') :
    rsSatake π π' p j j' = (toCuspRep π).satake p j * (toCuspRep π').satake p j'
  /-- Luo–Rudnick–Sarnak bound on Rankin–Selberg Satake parameters. -/
  rsSatake_lrs {n n' : ℕ} (π : Rep n) (π' : Rep n') (p : HeightOneSpectrum (𝓞 F))
      (j : Fin n) (j' : Fin n') :
    ‖rsSatake π π' p j j'‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (lrsExponent n + lrsExponent n')
  /-- Local Rankin–Selberg archimedean parameters $\mu_{j,j',\pi \times \pi'}(v)$. -/
  rsArchParam {n n' : ℕ} : Rep n → Rep n' → InfinitePlace F → Fin n → Fin n' → ℂ
  /-- Luo–Rudnick–Sarnak bound on Rankin–Selberg archimedean parameters. -/
  rsArchParam_lrs {n n' : ℕ} (π : Rep n) (π' : Rep n') (v : InfinitePlace F)
      (j : Fin n) (j' : Fin n') :
    -(lrsExponent n + lrsExponent n') ≤ (rsArchParam π π' v j j').re
  /-- Rankin–Selberg Dirichlet coefficients $\lambda_{\pi \times \pi'}(\mathfrak{n})$. -/
  rsCoeff {n n' : ℕ} : Rep n → Rep n' → Ideal (𝓞 F) → ℂ
  /-- Vanishing of `rsCoeff` at the zero ideal. -/
  rsCoeff_bot {n n' : ℕ} (π : Rep n) (π' : Rep n') : rsCoeff π π' ⊥ = 0
  /-- Unramified Rankin–Selberg Dirichlet coefficients agree with `unramifiedRankinCoeff`. -/
  rsCoeff_unramified {n n' : ℕ} (π : Rep n) (π' : Rep n') {I : Ideal (𝓞 F)}
      (hI : I ⊔ ((toCuspRep π).conductor * (toCuspRep π').conductor) = ⊤) :
    rsCoeff π π' I = unramifiedRankinCoeff (toCuspRep π).satake (toCuspRep π').satake I
  /-- Rankin–Selberg inverse-Euler ("Möbius") coefficients $\mu_{\pi \times \pi'}$. -/
  rsMoebius {n n' : ℕ} : Rep n → Rep n' → Ideal (𝓞 F) → ℂ
  /-- Vanishing of `rsMoebius` at the zero ideal. -/
  rsMoebius_bot {n n' : ℕ} (π : Rep n) (π' : Rep n') : rsMoebius π π' ⊥ = 0
  /-- Unramified Rankin–Selberg Möbius coefficients agree with `unramifiedRankinMoebius`. -/
  rsMoebius_unramified {n n' : ℕ} (π : Rep n) (π' : Rep n') {I : Ideal (𝓞 F)}
      (hI : I ⊔ ((toCuspRep π).conductor * (toCuspRep π').conductor) = ⊤) :
    rsMoebius π π' I = unramifiedRankinMoebius (toCuspRep π).satake (toCuspRep π').satake I
  /-- Rankin–Selberg von Mangoldt coefficients $\Lambda_{\pi \times \pi'}(\mathfrak{n})$. -/
  rsVonMangoldt {n n' : ℕ} : Rep n → Rep n' → Ideal (𝓞 F) → ℂ
  /-- Unramified Rankin–Selberg von Mangoldt evaluation at prime powers $\mathfrak{p}^k$. -/
  rsVonMangoldt_unramified_prime_pow {n n' : ℕ} (π : Rep n) (π' : Rep n')
      {p : HeightOneSpectrum (𝓞 F)} {k : ℕ} (hk : 1 ≤ k)
      (hp : p.asIdeal ^ k ⊔ ((toCuspRep π).conductor * (toCuspRep π').conductor) = ⊤) :
    rsVonMangoldt π π' (p.asIdeal ^ k) =
      (∑ j : Fin n, (toCuspRep π).satake p j ^ k) *
        (∑ j' : Fin n', (toCuspRep π').satake p j' ^ k) *
        (Real.log (Ideal.absNorm p.asIdeal) : ℂ)
  /-- Vanishing of `rsVonMangoldt` away from prime-ideal powers. -/
  rsVonMangoldt_eq_zero_of_not_prime_pow {n n' : ℕ} (π : Rep n) (π' : Rep n') {I : Ideal (𝓞 F)}
      (hI : ¬ ∃ (p : HeightOneSpectrum (𝓞 F)) (k : ℕ), 1 ≤ k ∧ I = p.asIdeal ^ k) :
    rsVonMangoldt π π' I = 0
  /-- Uncompleted Rankin–Selberg $L$-function $L(s, \pi \times \pi')$. -/
  rsLFunction {n n' : ℕ} : Rep n → Rep n' → ℂ → ℂ
  /-- Dirichlet series convergence to $L(s, \pi \times \pi')$ for $\mathrm{Re}(s) > 1$. -/
  rsLFunction_hasSum {n n' : ℕ} (π : Rep n) (π' : Rep n') {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} ↦
      rsCoeff π π' I.1 / (Ideal.absNorm I.1 : ℂ) ^ s) (rsLFunction π π' s)
  /-- Analyticity of $L(s, \pi \times \pi')$ on $\{\mathrm{Re}(s) > 0\} \setminus \{1\}$. -/
  rsLFunction_analyticAt {n n' : ℕ} (π : Rep n) (π' : Rep n') {s : ℂ} (hs : 0 < s.re)
      (hs1 : s ≠ 1) : AnalyticAt ℂ (rsLFunction π π') s
  /-- Meromorphy of $L(s, \pi \times \pi')$ at $s = 1$. -/
  rsLFunction_meromorphicAt_one {n n' : ℕ} (π : Rep n) (π' : Rep n') :
    MeromorphicAt (rsLFunction π π') 1
  /-- Nonvanishing of $L(s, \pi \times \pi')$ for $\mathrm{Re}(s) > 1$. -/
  rsLFunction_ne_zero_of_one_lt_re {n n' : ℕ} (π : Rep n) (π' : Rep n') {s : ℂ} (hs : 1 < s.re) :
    rsLFunction π π' s ≠ 0
  /-- Nonvanishing at $s = 1$. -/
  rsLFunction_one_ne_zero {n n' : ℕ} (π : Rep n) (π' : Rep n') : rsLFunction π π' 1 ≠ 0
  /-- Residue $\mathrm{Res}_{s=1} L(s, \pi \times \pi')$ at $s = 1$. -/
  rsResidue {n n' : ℕ} : Rep n → Rep n' → ℝ
  /-- Residue limit $\lim_{s \to 1} (s - 1) L(s, \pi \times \pi') = \mathrm{Res}_{s=1} L$. -/
  rsResidue_tendsto {n n' : ℕ} (π : Rep n) (π' : Rep n') :
    Filter.Tendsto (fun s ↦ (s - 1) * rsLFunction π π' s)
      (nhdsWithin 1 {1}ᶜ) (nhds (rsResidue π π' : ℂ))

attribute [instance] RankinSelbergFamily.instDecidableEqRep

namespace RankinSelbergFamily

variable {F : Type*} [Field F] [NumberField F] (ℱ : RankinSelbergFamily F)

/-- Arithmetic conductor ideal $\mathfrak{q}_\pi$ of $\pi \in \mathcal{F}.\mathrm{Rep}\,n$. -/
@[expose] def conductor {n : ℕ} (π : ℱ.Rep n) : Ideal (𝓞 F) := (ℱ.toCuspRep π).conductor

/-- Definitional unfolding of `RankinSelbergFamily.conductor`. -/
lemma conductor_def {n : ℕ} (π : ℱ.Rep n) : ℱ.conductor π = (ℱ.toCuspRep π).conductor := rfl

@[simp]
theorem conductor_ne_bot {n : ℕ} (π : ℱ.Rep n) : ℱ.conductor π ≠ ⊥ :=
  (ℱ.toCuspRep π).conductor_ne_bot

@[simp]
theorem conductor_contragredient {n : ℕ} (π : ℱ.Rep n) :
    ℱ.conductor (ℱ.contragredient π) = ℱ.conductor π := by
  rw [conductor_def, conductor_def, ℱ.toCuspRep_contragredient]
  exact (ℱ.toCuspRep π).conductor_contragredient

/-- Shifted analytic conductor $C(\pi, t)$ of $\pi \in \mathcal{F}.\mathrm{Rep}\,n$. -/
@[expose] noncomputable def analyticConductorAt {n : ℕ} (π : ℱ.Rep n) (t : ℝ) : ℝ :=
  (ℱ.toCuspRep π).analyticConductorAt t

/-- Definitional unfolding of `RankinSelbergFamily.analyticConductorAt`. -/
lemma analyticConductorAt_def {n : ℕ} (π : ℱ.Rep n) (t : ℝ) :
    ℱ.analyticConductorAt π t = (ℱ.toCuspRep π).analyticConductorAt t := rfl

/-- Analytic conductor $C(\pi) = C(\pi, 0)$ of $\pi \in \mathcal{F}.\mathrm{Rep}\,n$. -/
@[expose] noncomputable def analyticConductor {n : ℕ} (π : ℱ.Rep n) : ℝ :=
  (ℱ.toCuspRep π).analyticConductor

/-- Definitional unfolding of `RankinSelbergFamily.analyticConductor`. -/
lemma analyticConductor_def {n : ℕ} (π : ℱ.Rep n) :
    ℱ.analyticConductor π = (ℱ.toCuspRep π).analyticConductor := rfl

@[simp]
theorem analyticConductor_contragredient {n : ℕ} (π : ℱ.Rep n) :
    ℱ.analyticConductor (ℱ.contragredient π) = ℱ.analyticConductor π := by
  rw [analyticConductor_def, analyticConductor_def, ℱ.toCuspRep_contragredient]
  exact (ℱ.toCuspRep π).analyticConductor_contragredient

/-- Uniform lower bound $1 \le C(\pi)$ in `RankinSelbergFamily`. -/
theorem one_le_analyticConductor {n : ℕ} (π : ℱ.Rep n) : 1 ≤ ℱ.analyticConductor π :=
  (ℱ.toCuspRep π).one_le_analyticConductor

/-- Strict positivity $0 < C(\pi)$ in `RankinSelbergFamily`. -/
theorem analyticConductor_pos {n : ℕ} (π : ℱ.Rep n) : 0 < ℱ.analyticConductor π :=
  (ℱ.toCuspRep π).analyticConductor_pos

/-- Shifted Rankin–Selberg analytic conductor $C(\pi \times \pi', t)$:
$|D_F|^{n' n} \mathrm{N}\mathfrak{q}_{\pi \times \pi'} \prod_{v \mid \infty}
\prod_{j=1}^n \prod_{j'=1}^{n'} (3 + |i t + \mu_{j,j',\pi \times \pi'}(v)|^{d(v)})$. -/
@[expose] noncomputable def rsAnalyticConductorAt {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n')
    (t : ℝ) : ℝ :=
  (|(discr F : ℝ)|) ^ (n' * n) * (Ideal.absNorm (ℱ.rsConductor π π') : ℝ) *
    ∏ v : InfinitePlace F, ∏ j : Fin n, ∏ j' : Fin n',
      (3 + ‖(t : ℂ) * Complex.I + ℱ.rsArchParam π π' v j j'‖ ^ archLocalDegree v)

/-- Definitional unfolding of `RankinSelbergFamily.rsAnalyticConductorAt`. -/
lemma rsAnalyticConductorAt_def {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n') (t : ℝ) :
    ℱ.rsAnalyticConductorAt π π' t =
      (|(discr F : ℝ)|) ^ (n' * n) * (Ideal.absNorm (ℱ.rsConductor π π') : ℝ) *
        ∏ v : InfinitePlace F, ∏ j : Fin n, ∏ j' : Fin n',
          (3 + ‖(t : ℂ) * Complex.I + ℱ.rsArchParam π π' v j j'‖ ^ archLocalDegree v) := rfl

/-- Rankin–Selberg analytic conductor $C(\pi \times \pi') = C(\pi \times \pi', 0)$. -/
@[expose] noncomputable def rsAnalyticConductor {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n') : ℝ :=
  ℱ.rsAnalyticConductorAt π π' 0

/-- Definitional unfolding of `RankinSelbergFamily.rsAnalyticConductor`. -/
lemma rsAnalyticConductor_def {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n') :
    ℱ.rsAnalyticConductor π π' = ℱ.rsAnalyticConductorAt π π' 0 := rfl

/-- Uniform lower bound $1 \le C(\pi \times \pi', t)$. -/
theorem one_le_rsAnalyticConductorAt {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n') (t : ℝ) :
    1 ≤ ℱ.rsAnalyticConductorAt π π' t := by
  rw [rsAnalyticConductorAt_def]
  have hd : 1 ≤ (|(discr F : ℝ)|) ^ (n' * n) :=
    one_le_pow₀ (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hq : 1 ≤ (Ideal.absNorm (ℱ.rsConductor π π') : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (ℱ.rsConductor_ne_bot π π'))
  have hprod : 1 ≤ ∏ v : InfinitePlace F, ∏ j : Fin n, ∏ j' : Fin n',
      (3 + ‖(t : ℂ) * Complex.I + ℱ.rsArchParam π π' v j j'‖ ^ archLocalDegree v) := by
    rw [show (1 : ℝ) = ∏ _v : InfinitePlace F, ∏ _j : Fin n, ∏ _j' : Fin n', (1 : ℝ) by simp]
    gcongr with v _ j _ j' _
    linarith [show 0 ≤
      ‖(t : ℂ) * Complex.I + ℱ.rsArchParam π π' v j j'‖ ^ archLocalDegree v by positivity]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd hq) hprod

/-- Uniform lower bound $1 \le C(\pi \times \pi')$. -/
theorem one_le_rsAnalyticConductor {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n') :
    1 ≤ ℱ.rsAnalyticConductor π π' := ℱ.one_le_rsAnalyticConductorAt π π' 0

/-- Strict positivity $0 < C(\pi \times \pi', t)$. -/
theorem rsAnalyticConductorAt_pos {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n') (t : ℝ) :
    0 < ℱ.rsAnalyticConductorAt π π' t :=
  lt_of_lt_of_le zero_lt_one (ℱ.one_le_rsAnalyticConductorAt π π' t)

/-- Monotonicity of $\mathfrak{F}_n(Q)$ in $Q$. -/
theorem boundedFamily_mono {n : ℕ} {Q₁ Q₂ : ℝ} (hQ : Q₁ ≤ Q₂) :
    ℱ.boundedFamily n Q₁ ⊆ ℱ.boundedFamily n Q₂ := fun _ hπ ↦ by
  rw [ℱ.mem_boundedFamily_iff] at hπ ⊢; exact hπ.trans hQ

/-- Analytic vanishing multiplicity of $L(s, \pi \times \pi')$ at $\rho \in \mathbb{C}$, defined
as `analyticOrderNatAt (ℱ.rsLFunction π π') ρ`. -/
@[expose] noncomputable def rsZeroMult {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n')
    (ρ : ℂ) : ℕ := analyticOrderNatAt (ℱ.rsLFunction π π') ρ

/-- Definitional unfolding of `RankinSelbergFamily.rsZeroMult`. -/
lemma rsZeroMult_def {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n') (ρ : ℂ) :
    ℱ.rsZeroMult π π' ρ = analyticOrderNatAt (ℱ.rsLFunction π π') ρ := rfl

private lemma isPreconnected_rightHalfPlane_ne_one :
    IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  let U : Set ℂ := {s : ℂ | 0 < s.re ∧ s ≠ 1}
  have seg : ∀ {a b : ℂ}, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ U) →
      JoinedIn U a b := fun {a b} hseg ↦
    ⟨⟨⟨fun t ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩, by simp, by simp⟩, fun t ↦ hseg t t.2⟩
  have hpc : IsPathConnected U := ⟨(2 : ℂ), ⟨by norm_num, by norm_num⟩, fun z hz ↦ by
    by_cases him : z.im = 0
    · by_cases hgt : 1 < z.re
      · refine seg fun t ht ↦ ⟨by simp; nlinarith [ht.1, ht.2], fun heq ↦ ?_⟩
        have hre1 : ((1 - t) • (2 : ℂ) + t • z).re = 1 := by rw [heq]; simp
        simp at hre1; rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.2, hgt]
      · refine (seg (a := 2) (b := 2 + Complex.I) fun t _ ↦
            ⟨by simp; linarith, fun h ↦ by
              have := congrArg Complex.re h; simp at this; linarith⟩).trans
          ((seg (a := 2 + Complex.I) (b := z + Complex.I) fun t ht ↦
            ⟨by simp; nlinarith [ht.1, ht.2, hz.1],
             fun h ↦ by have := congrArg Complex.im h; simp [him] at this⟩).trans
          (seg (a := z + Complex.I) (b := z) fun t _ ↦
            ⟨by simp; linarith [hz.1], fun h ↦ by
              have := congrArg Complex.re h
              have hlt : z.re < 1 :=
                lt_of_le_of_ne (not_lt.mp hgt) fun he ↦ hz.2 (Complex.ext he him)
              simp at this; linarith⟩))
    · refine seg fun t ht ↦ ⟨?_, fun heq ↦ ?_⟩
      · have hre : ((1 - t) • (2 : ℂ) + t • z).re = (1 - t) * 2 + t * z.re := by simp
        rw [hre]; rcases eq_or_lt_of_le ht.1 with rfl | _ <;> nlinarith [ht.2, hz.1]
      · have him0 : t * z.im = 0 := by
          simpa using (congrArg Complex.im heq)
        rcases mul_eq_zero.mp him0 with rfl | h0
        · norm_num at heq
        · exact him h0⟩
  exact hpc.isConnected.isPreconnected

private lemma rsLFunction_eventually_ne_zero {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n')
    {z : ℂ} (hz : 0 < z.re) : ∀ᶠ w in nhdsWithin z {z}ᶜ, ℱ.rsLFunction π π' w ≠ 0 := by
  let U : Set ℂ := {s : ℂ | 0 < s.re ∧ s ≠ 1}
  have hAnal : AnalyticOnNhd ℂ (ℱ.rsLFunction π π') U := fun _ hs ↦
    ℱ.rsLFunction_analyticAt π π' hs.1 hs.2
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have h2ne : ℱ.rsLFunction π π' 2 ≠ 0 := ℱ.rsLFunction_ne_zero_of_one_lt_re π π' (by norm_num)
  by_cases hz1 : z = 1
  · subst hz1
    rcases (ℱ.rsLFunction_meromorphicAt_one π π').eventually_eq_zero_or_eventually_ne_zero with
      h0 | hne
    · exfalso; rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h0
      obtain ⟨r, hr0, hr⟩ := h0; let δ : ℝ := min (r / 2) (1 / 2)
      have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
      let w₀ : ℂ := 1 + (δ : ℂ)
      have hw₀U : w₀ ∈ U := ⟨by simp [w₀]; linarith, fun h ↦ by
        have := congrArg Complex.re h; simp [w₀] at this; linarith⟩
      have hw₀_nhds : ∀ᶠ w in nhds w₀, ℱ.rsLFunction π π' w = 0 := by
        rw [Metric.eventually_nhds_iff]; refine ⟨δ / 2, by positivity, fun w hw ↦ ?_⟩
        have hw1 : dist w₀ 1 = δ := by simp [w₀, abs_of_pos hδ0]
        have hwr : dist w 1 < r := by
          have := min_le_left (r / 2) (1 / 2); linarith [dist_triangle w w₀ 1]
        exact hr hwr fun h ↦ by subst h; rw [dist_comm, hw1] at hw; linarith
      exact h2ne (hAnal.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_rightHalfPlane_ne_one hw₀U hw₀_nhds h2U)
    · exact hne
  · rcases (ℱ.rsLFunction_analyticAt π π' hz hz1).eventually_eq_zero_or_eventually_ne_zero with
      h0 | hne
    · exact absurd (hAnal.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_rightHalfPlane_ne_one ⟨hz, hz1⟩ h0 h2U) h2ne
    · exact hne

/-- Analytic order positivity characterizes vanishing of $L(s, \pi \times \pi')$ in the right
half-plane $\mathrm{Re}(\rho) > 0$. -/
theorem rsZeroMult_pos_iff {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n')
    {ρ : ℂ} (hre : 0 < ρ.re) : 0 < ℱ.rsZeroMult π π' ρ ↔ ℱ.rsLFunction π π' ρ = 0 := by
  rw [rsZeroMult_def]
  by_cases hρ1 : ρ = 1
  · subst hρ1; have hne := ℱ.rsLFunction_one_ne_zero π π'
    exact ⟨fun hm ↦ absurd (apply_eq_zero_of_analyticOrderNatAt_ne_zero
      (Nat.pos_iff_ne_zero.mp hm)) hne, fun h0 ↦ absurd h0 hne⟩
  · have hAnal : AnalyticAt ℂ (ℱ.rsLFunction π π') ρ := ℱ.rsLFunction_analyticAt π π' hre hρ1
    have hne_top : analyticOrderAt (ℱ.rsLFunction π π') ρ ≠ ⊤ := fun htop ↦ by
      rw [analyticOrderAt_eq_top] at htop
      have hU : AnalyticOnNhd ℂ (ℱ.rsLFunction π π') {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
        fun _ hs ↦ ℱ.rsLFunction_analyticAt π π' hs.1 hs.2
      have h2U : (2 : ℂ) ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1} := ⟨by norm_num, by norm_num⟩
      exact ℱ.rsLFunction_ne_zero_of_one_lt_re π π' (s := (2 : ℂ)) (by norm_num)
        (hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_rightHalfPlane_ne_one ⟨hre, hρ1⟩ htop h2U)
    refine ⟨fun hm ↦ apply_eq_zero_of_analyticOrderNatAt_ne_zero (Nat.pos_iff_ne_zero.mp hm),
      fun h0 ↦ Nat.pos_iff_ne_zero.mpr fun hnat0 ↦ analyticOrderAt_ne_zero.mpr ⟨hAnal, h0⟩ ?_⟩
    rw [← Nat.cast_analyticOrderNatAt hne_top, hnat0, Nat.cast_zero]

/-- Finiteness of the zero set of $L(s, \pi \times \pi')$ in any rectangle
$\{\mathrm{Re}(\rho) \ge \sigma,\, |\mathrm{Im}(\rho)| \le T\}$ with $\sigma > 0$. -/
lemma finite_rsZeroBox {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n')
    {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    {ρ : ℂ | 0 < ℱ.rsZeroMult π π' ρ ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T}.Finite := by
  let K : Set ℂ := {ρ : ℂ | σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T}
  have hK : IsCompact K := by
    rw [show K = Complex.equivRealProdCLM ⁻¹' (Set.Icc σ 1 ×ˢ Set.Icc (-T) T) from
      Set.ext fun _ ↦ by simp only [K, Set.mem_preimage, Complex.equivRealProdCLM_apply,
        Set.mem_prod, Set.mem_Icc, abs_le, Set.mem_ofPred_eq]; tauto]
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  have hsub : {ρ : ℂ | 0 < ℱ.rsZeroMult π π' ρ ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T} ⊆
      {ρ ∈ K | ℱ.rsLFunction π π' ρ = 0} := fun ρ ⟨hm, hre, him⟩ ↦ by
    have h0 := (ℱ.rsZeroMult_pos_iff π π' (lt_of_lt_of_le hσ hre)).mp hm
    exact ⟨⟨hre, by_contra fun hgt ↦ ℱ.rsLFunction_ne_zero_of_one_lt_re π π' (not_le.mp hgt) h0,
      him⟩, h0⟩
  refine Set.Finite.subset ?_ hsub
  have hcover : ∀ z ∈ K, ∃ U ∈ nhds z, ∀ w ∈ U, w ≠ z → ℱ.rsLFunction π π' w ≠ 0 := fun z hz ↦ by
    have hev := ℱ.rsLFunction_eventually_ne_zero π π' (lt_of_lt_of_le hσ hz.1)
    rw [eventually_nhdsWithin_iff] at hev; exact ⟨_, hev, fun w hw hne ↦ hw hne⟩
  let U : ℂ → Set ℂ := fun z ↦
    let := Classical.propDecidable; if hz : z ∈ K then Classical.choose (hcover z hz) else Set.univ
  have hU_nhds : ∀ z ∈ K, U z ∈ nhds z := fun z hz ↦ by
    classical dsimp only [U]; split_ifs; exact (Classical.choose_spec (hcover z hz)).1
  have hU_ne : ∀ z ∈ K, ∀ w ∈ U z, w ≠ z → ℱ.rsLFunction π π' w ≠ 0 := fun z hz w hw hne ↦ by
    classical dsimp only [U] at hw; split_ifs at hw
    exact (Classical.choose_spec (hcover z hz)).2 w hw hne
  obtain ⟨t, ht_sub, htK⟩ := hK.elim_nhds_subcover_nhdsSet hU_nhds
  refine (t.finite_toSet).subset fun w hw ↦ ?_
  have hw_union : w ∈ ⋃ z ∈ t, U z := subset_of_mem_nhdsSet htK hw.1
  simp only [Set.mem_iUnion, exists_prop] at hw_union
  obtain ⟨z, hz, hwU⟩ := hw_union
  by_cases hwz : w = z
  · subst hwz; exact hz
  · exact absurd hw.2 (hU_ne z (ht_sub z hz) w hwU hwz)

/-- Finite set of zeros of $L(s, \pi \times \pi')$ in $\{\mathrm{Re}(s) \ge \sigma,\,
|\mathrm{Im}(s)| \le T\}$ when $\sigma > 0$ (and $\emptyset$ for $\sigma \le 0$). -/
@[expose] noncomputable def rsZeroBox {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n')
    (σ T : ℝ) : Finset ℂ :=
  let := Classical.propDecidable
  if hσ : 0 < σ then (ℱ.finite_rsZeroBox π π' hσ T).toFinset else ∅

/-- Membership characterization of `rsZeroBox` for $\sigma > 0$. -/
theorem mem_rsZeroBox_iff {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n')
    {σ : ℝ} (hσ : 0 < σ) (T : ℝ) (ρ : ℂ) :
    ρ ∈ ℱ.rsZeroBox π π' σ T ↔ 0 < ℱ.rsZeroMult π π' ρ ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T := by
  classical dsimp only [rsZeroBox]; split_ifs; simp

/-- Zero-counting function $N_{\pi \times \pi'}(\sigma, T)$ counting zeros of
$L(s, \pi \times \pi')$ with $\mathrm{Re}(\rho) \ge \sigma$ and $|\mathrm{Im}(\rho)| \le T$
with analytic multiplicity. -/
@[expose] noncomputable def rsZeroCount {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n')
    (σ T : ℝ) : ℕ := ∑ ρ ∈ ℱ.rsZeroBox π π' σ T, ℱ.rsZeroMult π π' ρ

/-- Definitional unfolding of `RankinSelbergFamily.rsZeroCount`. -/
lemma rsZeroCount_def {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n') (σ T : ℝ) :
    ℱ.rsZeroCount π π' σ T = ∑ ρ ∈ ℱ.rsZeroBox π π' σ T, ℱ.rsZeroMult π π' ρ := rfl

/-- Monotonicity of `rsZeroCount` in the height $T$ for $\sigma > 0$. -/
theorem rsZeroCount_mono_T {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n')
    {σ : ℝ} (hσ : 0 < σ) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    ℱ.rsZeroCount π π' σ T₁ ≤ ℱ.rsZeroCount π π' σ T₂ := by
  rw [rsZeroCount_def, rsZeroCount_def]; refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  rw [ℱ.mem_rsZeroBox_iff π π' hσ] at hρ ⊢; exact ⟨hρ.1, hρ.2.1, hρ.2.2.trans hT⟩

/-- Antitonicity of `rsZeroCount` in the abscissa $\sigma$ for $\sigma_1 > 0$. -/
theorem rsZeroCount_antitone_sigma {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n')
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) (T : ℝ) :
    ℱ.rsZeroCount π π' σ₂ T ≤ ℱ.rsZeroCount π π' σ₁ T := by
  rw [rsZeroCount_def, rsZeroCount_def]; refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  rw [ℱ.mem_rsZeroBox_iff π π' (lt_of_lt_of_le hσ₁ hσ)] at hρ
  rw [ℱ.mem_rsZeroBox_iff π π' hσ₁]; exact ⟨hρ.1, hσ.trans hρ.2.1, hρ.2.2⟩

/-- Equivalence characterizing `rsZeroCount π π' σ T = 0` for $\sigma > 0$ by absence of
positive-multiplicity zeros in $\{\mathrm{Re}(\rho) \ge \sigma, |\mathrm{Im}(\rho)| \le T\}$. -/
theorem rsZeroCount_eq_zero_iff {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n')
    {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    ℱ.rsZeroCount π π' σ T = 0 ↔
      ∀ ρ : ℂ, 0 < ℱ.rsZeroMult π π' ρ → σ ≤ ρ.re → |ρ.im| ≤ T → False := by
  rw [rsZeroCount_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h ρ hm hre him ↦ by
      have hz := h ρ ((ℱ.mem_rsZeroBox_iff π π' hσ T ρ).mpr ⟨hm, hre, him⟩); omega,
    fun h ρ hmem ↦ ?_⟩
  have ⟨hm, hre, him⟩ := (ℱ.mem_rsZeroBox_iff π π' hσ T ρ).mp hmem
  exact False.elim (h ρ hm hre him)

/-- Nonvanishing characterization of `rsZeroCount π π' σ T = 0` for $\sigma > 0$. -/
theorem rsZeroCount_eq_zero_iff_ne_zero {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n')
    {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    ℱ.rsZeroCount π π' σ T = 0 ↔
      ∀ s : ℂ, σ ≤ s.re → |s.im| ≤ T → ℱ.rsLFunction π π' s ≠ 0 := by
  rw [ℱ.rsZeroCount_eq_zero_iff π π' hσ T]
  exact ⟨fun h s hre him hs0 ↦ h s ((ℱ.rsZeroMult_pos_iff π π' (hσ.trans_le hre)).mpr hs0)
      hre him,
    fun h ρ hm hre him ↦ h ρ hre him ((ℱ.rsZeroMult_pos_iff π π' (hσ.trans_le hre)).mp hm)⟩

/-- Pole order $r_{\pi \times \pi'} \in \{0, 1\}$ of $L(s, \pi \times \pi')$ at $s = 1$, equal to
$1$ when $n = n'$ and $\pi = \widetilde{\pi}'$, and $0$ otherwise. -/
@[expose] noncomputable def rsPoleOrder {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n') : ℕ :=
  let := Classical.propDecidable; if ∃ h : n = n', h ▸ π = ℱ.contragredient π' then 1 else 0

/-- Definitional unfolding of `RankinSelbergFamily.rsPoleOrder`. -/
lemma rsPoleOrder_def {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n') :
    ℱ.rsPoleOrder π π' =
      (let := Classical.propDecidable
      if ∃ h : n = n', h ▸ π = ℱ.contragredient π' then 1 else 0) := rfl

@[simp]
theorem rsPoleOrder_self_contragredient {n : ℕ} (π : ℱ.Rep n) :
    ℱ.rsPoleOrder π (ℱ.contragredient π) = 1 := by
  classical rw [rsPoleOrder_def]; split_ifs with h
  · rfl
  · exact absurd ⟨rfl, (ℱ.contragredient_involutive π).symm⟩ h

/-- Vanishing of `rsPoleOrder π π'` when $n = n'$ and $\pi \neq \widetilde{\pi}'$. -/
theorem rsPoleOrder_eq_zero_of_ne {n : ℕ} {π π' : ℱ.Rep n}
    (h : π ≠ ℱ.contragredient π') : ℱ.rsPoleOrder π π' = 0 := by
  classical rw [rsPoleOrder_def]; split_ifs with hex
  · exact absurd hex.2 h
  · rfl

/-- Unramified residue $\kappa_{\pi \times \pi'}$ at $s = 1$, obtained from $\mathrm{Res}_{s=1}
L(s, \pi \times \pi')$ by removing the local Euler factors at $\mathfrak{p} \mid \mathfrak{q}_\pi
\mathfrak{q}_{\pi'}$. -/
@[expose] noncomputable def rsUnramifiedResidue {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n') : ℝ :=
  ℱ.rsResidue π π' * ‖∏ p ∈ primeIdealSupport (ℱ.conductor π * ℱ.conductor π'),
    ∏ j : Fin n, ∏ j' : Fin n', (1 - ℱ.rsSatake π π' p j j' / (Ideal.absNorm p.asIdeal : ℂ))‖

/-- Definitional unfolding of `RankinSelbergFamily.rsUnramifiedResidue`. -/
lemma rsUnramifiedResidue_def {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n') :
    ℱ.rsUnramifiedResidue π π' = ℱ.rsResidue π π' *
      ‖∏ p ∈ primeIdealSupport (ℱ.conductor π * ℱ.conductor π'), ∏ j : Fin n, ∏ j' : Fin n',
        (1 - ℱ.rsSatake π π' p j j' / (Ideal.absNorm p.asIdeal : ℂ))‖ := rfl

/-- Partial unramified Rankin–Selberg $L$-function $L^S(s, \pi \times \pi')$ obtained from
$L(s, \pi \times \pi')$ by removing the Euler factors at prime ideals dividing
$\mathfrak{q}_\pi \mathfrak{q}_{\pi'}$. -/
@[expose] noncomputable def rsUnramifiedL {n n' : ℕ}
    (π : ℱ.Rep n) (π' : ℱ.Rep n') (s : ℂ) : ℂ :=
  ℱ.rsLFunction π π' s * ∏ p ∈ primeIdealSupport (ℱ.conductor π * ℱ.conductor π'),
    ∏ j : Fin n, ∏ j' : Fin n',
      (1 - ℱ.rsSatake π π' p j j' * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))

/-- Definitional unfolding of `RankinSelbergFamily.rsUnramifiedL`. -/
lemma rsUnramifiedL_def {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n') (s : ℂ) :
    ℱ.rsUnramifiedL π π' s = ℱ.rsLFunction π π' s *
      ∏ p ∈ primeIdealSupport (ℱ.conductor π * ℱ.conductor π'), ∏ j : Fin n, ∏ j' : Fin n',
        (1 - ℱ.rsSatake π π' p j j' * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) := rfl

/-- Truncated Rankin–Selberg mollifier $M_X(s, \pi \times \pi') =
\sum_{\mathrm{N}\mathfrak{n} \le X,\, \gcd(\mathfrak{n}, \mathfrak{q}_\pi \mathfrak{q}_{\pi'}) =
\mathcal{O}_F} \mu_{\pi \times \pi'}(\mathfrak{n}) \mathrm{N}\mathfrak{n}^{-s}$. -/
@[expose] noncomputable def mollifier {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n')
    (X : ℝ) (s : ℂ) : ℂ :=
  ∑ I ∈ (idealsOfNormLe F X).filter (fun I ↦ I ⊔ (ℱ.conductor π * ℱ.conductor π') = ⊤),
    ℱ.rsMoebius π π' I / (Ideal.absNorm I : ℂ) ^ s

/-- Definitional unfolding of `RankinSelbergFamily.mollifier`. -/
lemma mollifier_def {n n' : ℕ} (π : ℱ.Rep n) (π' : ℱ.Rep n') (X : ℝ) (s : ℂ) :
    ℱ.mollifier π π' X s =
      ∑ I ∈ (idealsOfNormLe F X).filter (fun I ↦ I ⊔ (ℱ.conductor π * ℱ.conductor π') = ⊤),
        ℱ.rsMoebius π π' I / (Ideal.absNorm I : ℂ) ^ s := rfl

end RankinSelbergFamily

end RankinSelbergFamilySection

/-! ### 3. Canonical Open Conjectures (GRH, GRC, GLH) -/

section OpenConjectures

/-- **Generalized Riemann Hypothesis for Rankin–Selberg $L$-functions**: for all $n, n'$,
$\pi \in \mathfrak{F}_n$, $\pi' \in \mathfrak{F}_{n'}$, and $\mathrm{Re}(s) > 1/2$,
$L(s, \pi \times \pi') \neq 0$. -/
@[expose] def RankinSelbergGRH {F : Type*} [Field F] [NumberField F]
    (ℱ : RankinSelbergFamily F) : Prop :=
  ∀ (n n' : ℕ) (π : ℱ.Rep n) (π' : ℱ.Rep n') (s : ℂ), (1 / 2 : ℝ) < s.re → ℱ.rsLFunction π π' s ≠ 0

/-- Definitional unfolding of `RankinSelbergGRH`. -/
lemma rankinSelbergGRH_def {F : Type*} [Field F] [NumberField F] (ℱ : RankinSelbergFamily F) :
    RankinSelbergGRH ℱ ↔ ∀ (n n' : ℕ) (π : ℱ.Rep n) (π' : ℱ.Rep n') (s : ℂ),
      (1 / 2 : ℝ) < s.re → ℱ.rsLFunction π π' s ≠ 0 := Iff.rfl

theorem rankinSelbergGRH_iff {F : Type*} [Field F] [NumberField F] (ℱ : RankinSelbergFamily F) :
    RankinSelbergGRH ℱ ↔ ∀ (n n' : ℕ) (π : ℱ.Rep n) (π' : ℱ.Rep n') (s : ℂ),
      (1 / 2 : ℝ) < s.re → ℱ.rsLFunction π π' s ≠ 0 := Iff.rfl

/-- **Generalized Ramanujan Conjecture** for cuspidal automorphic representations in `ℱ`:
$|\alpha_{j,\pi}(\mathfrak{p})| \le 1$ and $\mathrm{Re}\,\mu_{j,\pi}(v) \ge 0$. -/
@[expose] def RankinSelbergGRC {F : Type*} [Field F] [NumberField F]
    (ℱ : RankinSelbergFamily F) : Prop :=
  ∀ (n : ℕ) (π : ℱ.Rep n),
    (∀ p j, ‖(ℱ.toCuspRep π).satake p j‖ ≤ 1) ∧ (∀ v j, 0 ≤ ((ℱ.toCuspRep π).archParam v j).re)

/-- Definitional unfolding of `RankinSelbergGRC`. -/
lemma rankinSelbergGRC_def {F : Type*} [Field F] [NumberField F] (ℱ : RankinSelbergFamily F) :
    RankinSelbergGRC ℱ ↔ ∀ (n : ℕ) (π : ℱ.Rep n),
      (∀ p j, ‖(ℱ.toCuspRep π).satake p j‖ ≤ 1) ∧
        (∀ v j, 0 ≤ ((ℱ.toCuspRep π).archParam v j).re) := Iff.rfl

theorem rankinSelbergGRC_iff {F : Type*} [Field F] [NumberField F] (ℱ : RankinSelbergFamily F) :
    RankinSelbergGRC ℱ ↔ ∀ (n : ℕ) (π : ℱ.Rep n),
      (∀ p j, ‖(ℱ.toCuspRep π).satake p j‖ ≤ 1) ∧
        (∀ v j, 0 ≤ ((ℱ.toCuspRep π).archParam v j).re) := Iff.rfl

/-- **Generalized Lindelöf Hypothesis for Rankin–Selberg $L$-functions**: for all $n, n'$ and
$\varepsilon > 0$, $\exists C > 0$ such that
$|L(1/2 + i t, \pi \times \pi')| \le C\,C(\pi \times \pi', t)^\varepsilon$. -/
@[expose] def RankinSelbergGLH {F : Type*} [Field F] [NumberField F]
    (ℱ : RankinSelbergFamily F) : Prop :=
  ∀ (n n' : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (π : ℱ.Rep n) (π' : ℱ.Rep n') (t : ℝ),
    ‖ℱ.rsLFunction π π' ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C * (ℱ.rsAnalyticConductorAt π π' t) ^ ε

/-- Definitional unfolding of `RankinSelbergGLH`. -/
lemma rankinSelbergGLH_def {F : Type*} [Field F] [NumberField F] (ℱ : RankinSelbergFamily F) :
    RankinSelbergGLH ℱ ↔ ∀ (n n' : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (π : ℱ.Rep n) (π' : ℱ.Rep n') (t : ℝ),
        ‖ℱ.rsLFunction π π' ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * (ℱ.rsAnalyticConductorAt π π' t) ^ ε := Iff.rfl

theorem rankinSelbergGLH_iff {F : Type*} [Field F] [NumberField F] (ℱ : RankinSelbergFamily F) :
    RankinSelbergGLH ℱ ↔ ∀ (n n' : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (π : ℱ.Rep n) (π' : ℱ.Rep n') (t : ℝ),
        ‖ℱ.rsLFunction π π' ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * (ℱ.rsAnalyticConductorAt π π' t) ^ ε := Iff.rfl

/-- Conditional consequence of `RankinSelbergGRH`: $N_{\pi \times \pi'}(\sigma, T) = 0$ for every
$\sigma > 1/2$. -/
theorem RankinSelbergGRH.rsZeroCount_eq_zero {F : Type*} [Field F] [NumberField F]
    {ℱ : RankinSelbergFamily F} (hGRH : RankinSelbergGRH ℱ) {n n' : ℕ} (π : ℱ.Rep n)
    (π' : ℱ.Rep n') {σ : ℝ} (hσ : (1 / 2 : ℝ) < σ) (T : ℝ) : ℱ.rsZeroCount π π' σ T = 0 := by
  rw [ℱ.rsZeroCount_eq_zero_iff_ne_zero π π' (lt_trans (by norm_num) hσ) T]
  exact fun s hs _ ↦ hGRH n n' π π' s (lt_of_lt_of_le hσ hs)

/-- Characterization of `RankinSelbergGRH` via vanishing of `rsZeroCount` for all $\sigma > 1/2$
and all $T \ge 0$. -/
theorem rankinSelbergGRH_iff_forall_rsZeroCount_eq_zero {F : Type*} [Field F] [NumberField F]
    (ℱ : RankinSelbergFamily F) :
    RankinSelbergGRH ℱ ↔ ∀ (n n' : ℕ) (π : ℱ.Rep n) (π' : ℱ.Rep n') (σ T : ℝ),
      (1 / 2 : ℝ) < σ → 0 ≤ T → ℱ.rsZeroCount π π' σ T = 0 :=
  ⟨fun hGRH _ _ π π' σ T hσ _ ↦ hGRH.rsZeroCount_eq_zero π π' hσ T,
   fun h n n' π π' s hs ↦ ((ℱ.rsZeroCount_eq_zero_iff_ne_zero π π' (lt_trans (by norm_num) hs)
     |s.im|).mp (h n n' π π' s.re |s.im| hs (abs_nonneg s.im))) s le_rfl le_rfl⟩

end OpenConjectures

/-! ### 4. Nontriviality Realizations (`F = ℚ`) -/

section Realizations

open TauCeti

/-- Explicit `AutomorphicCuspRep ℚ n` datum of conductor `⊤`, Satake parameters
$\alpha_{j,\pi}(p) = p^{-2}$, and zero archimedean Langlands parameters. -/
@[expose] noncomputable def witnessAutomorphicCuspRep (n : ℕ) : AutomorphicCuspRep ℚ n where
  conductor := ⊤
  conductor_ne_bot := top_ne_bot
  satake p _ := (Ideal.absNorm p.asIdeal : ℂ)⁻¹ ^ 2
  archParam _ _ := 0
  lrs_finite p _ := by
    by_cases hn : n = 0
    · exact Fin.elim0 (hn ▸ ‹Fin n›)
    · have hp1 : (1 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
      have hnorm : ‖(Ideal.absNorm p.asIdeal : ℂ)⁻¹ ^ 2‖ ≤ 1 := by
        rw [norm_pow, norm_inv, Complex.norm_natCast]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp1)
      exact hnorm.trans (Real.one_le_rpow hp1
        (lrsExponent_nonneg (Nat.one_le_iff_ne_zero.mpr hn)))
  lrs_arch _ _ := by
    by_cases hn : n = 0
    · exact Fin.elim0 (hn ▸ ‹Fin n›)
    · simpa using lrsExponent_nonneg (Nat.one_le_iff_ne_zero.mpr hn)
  unramified_satake_ne_zero p _ _ := pow_ne_zero 2 (inv_ne_zero (Nat.cast_ne_zero.mpr
    (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)))

/-- Explicit evaluation of `witnessAutomorphicCuspRep.analyticConductor` over `ℚ`:
$C(\pi_0) = 3^n$. -/
@[simp]
theorem analyticConductor_witnessAutomorphicCuspRep (n : ℕ) :
    (witnessAutomorphicCuspRep n).analyticConductor = (3 : ℝ) ^ n := by
  rw [AutomorphicCuspRep.analyticConductor_def, AutomorphicCuspRep.analyticConductorAt_def]
  have hdeg : ∀ v : InfinitePlace ℚ, archLocalDegree v = 1 := fun v ↦
    Subsingleton.elim v Rat.infinitePlace ▸ archLocalDegree_of_isReal Rat.isReal_infinitePlace
  simp [witnessAutomorphicCuspRep, hdeg]

/-- Explicit `AutomorphicCuspRep ℚ n` datum of conductor `(k + 1) * ℤ`, Satake parameters
$\alpha_{j,\pi}(p) = p^{-2}$, and zero archimedean Langlands parameters. -/
@[expose] noncomputable def natAutomorphicCuspRep (n k : ℕ) : AutomorphicCuspRep ℚ n where
  conductor := Ideal.span {((k + 1 : ℕ) : 𝓞 ℚ)}
  conductor_ne_bot h := by
    have hk : ((k + 1 : ℕ) : 𝓞 ℚ) ∈ (⊥ : Ideal (𝓞 ℚ)) := h ▸ Ideal.mem_span_singleton_self _
    have h0 := congrArg Rat.ringOfIntegersEquiv (Ideal.mem_bot.mp hk)
    simp only [map_natCast, map_zero] at h0; omega
  satake := (witnessAutomorphicCuspRep n).satake
  archParam _ _ := 0
  lrs_finite := (witnessAutomorphicCuspRep n).lrs_finite
  lrs_arch := (witnessAutomorphicCuspRep n).lrs_arch
  unramified_satake_ne_zero p _ _ := pow_ne_zero 2 (inv_ne_zero (Nat.cast_ne_zero.mpr
    (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)))

/-- `AutomorphicCuspRep ℚ n` is `[Nontrivial]` for every $n \in \mathbb{N}$. -/
instance instNontrivialAutomorphicCuspRep (n : ℕ) : Nontrivial (AutomorphicCuspRep ℚ n) :=
  ⟨witnessAutomorphicCuspRep n, natAutomorphicCuspRep n 1, fun h ↦ by
    have hc := congrArg AutomorphicCuspRep.conductor h
    dsimp [witnessAutomorphicCuspRep, natAutomorphicCuspRep] at hc
    obtain ⟨c, hc2⟩ := Ideal.mem_span_singleton.mp
      (hc ▸ (Submodule.mem_top : (1 : 𝓞 ℚ) ∈ (⊤ : Ideal (𝓞 ℚ))))
    have hq : (1 : ℤ) = 2 * Rat.ringOfIntegersEquiv c := by
      simpa [map_ofNat] using congrArg Rat.ringOfIntegersEquiv hc2
    omega⟩

/-- Explicit evaluation of `natAutomorphicCuspRep.analyticConductor` over `ℚ`:
$C(\pi_k) = (k + 1) \cdot 3^n$. -/
@[simp]
theorem analyticConductor_natAutomorphicCuspRep (n k : ℕ) :
    (natAutomorphicCuspRep n k).analyticConductor = ((k : ℝ) + 1) * (3 : ℝ) ^ n := by
  rw [AutomorphicCuspRep.analyticConductor_def, AutomorphicCuspRep.analyticConductorAt_def]
  have hdeg : ∀ v : InfinitePlace ℚ, archLocalDegree v = 1 := fun v ↦
    Subsingleton.elim v Rat.infinitePlace ▸ archLocalDegree_of_isReal Rat.isReal_infinitePlace
  have hfin : Module.finrank ℤ (𝓞 ℚ) = 1 := by simpa using RingOfIntegers.rank ℚ
  have halg : Algebra.norm ℤ ((k + 1 : ℕ) : 𝓞 ℚ) = ((k + 1 : ℕ) : ℤ) := by
    simpa [hfin] using Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 ℚ) ((k + 1 : ℕ) : ℤ)
  simp only [natAutomorphicCuspRep, hdeg, Rat.numberField_discr, Int.cast_one, abs_one,
    one_pow, one_mul, univ_unique, Complex.ofReal_zero, zero_mul, pow_one]
  rw [Ideal.absNorm_span_singleton, halg, Int.natAbs_natCast]; simp

private noncomputable def shiftFourIdealFun : IdealArithmeticFunction ℚ :=
  fun I ↦ (Ideal.absNorm I.1 : ℂ)⁻¹ ^ 4

private lemma shiftFourIdealFun_isMultiplicative : shiftFourIdealFun.IsMultiplicative :=
  ⟨by simp [shiftFourIdealFun], fun {I J} _ ↦ by
    simp only [shiftFourIdealFun, Submonoid.coe_mul, map_mul, Nat.cast_mul, mul_inv_rev, mul_pow]
    ring⟩

private noncomputable def shiftFourConv : ℕ → IdealArithmeticFunction ℚ
  | 0 => IdealArithmeticFunction.delta
  | k + 1 => (shiftFourConv k).convolution shiftFourIdealFun

private lemma shiftFourConv_isMultiplicative (k : ℕ) : (shiftFourConv k).IsMultiplicative := by
  induction k with
  | zero => exact IdealArithmeticFunction.isMultiplicative_delta
  | succ k ih => exact ih.convolution shiftFourIdealFun_isMultiplicative

private lemma sup_eq_top_of_isRelPrime {A B : Ideal (𝓞 ℚ)} (hAB : IsRelPrime A B) : A ⊔ B = ⊤ := by
  obtain ⟨u, hu⟩ := hAB (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right)
  have h1 : (A ⊔ B) * (u⁻¹ : (Ideal (𝓞 ℚ))ˣ).1 = ⊤ := by
    rw [← hu, Units.mul_inv]; exact Ideal.one_eq_top
  exact top_unique (h1.symm.trans_le Ideal.mul_le_left)

private lemma eq_of_isMultiplicative_primeIdealPow_rat {f g : IdealArithmeticFunction ℚ}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (h : ∀ v : HeightOneSpectrum (𝓞 ℚ), PowerSeries.mk (fun e ↦ f (v.primeIdealPow e)) =
      PowerSeries.mk (fun e ↦ g (v.primeIdealPow e))) : f = g := by
  ext A
  obtain ⟨T, e, hA⟩ := Ideal.exists_eq_prod_pow (I := (A : Ideal (𝓞 ℚ)))
    (nonZeroDivisors.coe_ne_zero A)
  rw [hf.map_prod_pow T e A hA, hg.map_prod_pow T e A hA]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  have hpow : (⟨P.asIdeal ^ e P,
      mem_nonZeroDivisors_of_ne_zero (pow_ne_zero (e P) P.ne_bot)⟩ : (Ideal (𝓞 ℚ))⁰) =
      P.primeIdealPow (e P) := Subtype.ext (P.coe_primeIdealPow (e P)).symm
  rw [hpow]; simpa using congrArg (PowerSeries.coeff (e P)) (h P)

private lemma unramifiedRankinCoeff_shiftFour_eq (n n' : ℕ) (I : (Ideal (𝓞 ℚ))⁰) :
    unramifiedRankinCoeff (witnessAutomorphicCuspRep n).satake
      (witnessAutomorphicCuspRep n').satake I.1 = shiftFourConv (n * n') I := by
  let f : IdealArithmeticFunction ℚ := fun J ↦
    unramifiedRankinCoeff (witnessAutomorphicCuspRep n).satake
      (witnessAutomorphicCuspRep n').satake J.1
  have hf_mult : f.IsMultiplicative := ⟨by simp [f, Ideal.one_eq_top], fun {A B} hAB ↦ by
    simpa [f, Submonoid.coe_mul] using unramifiedRankinCoeff_mul_of_isCoprime
      (witnessAutomorphicCuspRep n).satake (witnessAutomorphicCuspRep n').satake
      (sup_eq_top_of_isRelPrime hAB)⟩
  suffices h : f = shiftFourConv (n * n') from congrFun h I
  refine eq_of_isMultiplicative_primeIdealPow_rat hf_mult (shiftFourConv_isMultiplicative _)
    fun v ↦ ?_
  have hf_ps : PowerSeries.mk (fun e ↦ f (v.primeIdealPow e)) =
      (PowerSeries.mk (fun e ↦ ((Ideal.absNorm v.asIdeal : ℂ)⁻¹ ^ 4) ^ e)) ^ (n * n') := by
    have hfn : (fun e ↦ f (v.primeIdealPow e)) = fun e ↦ MvPolynomial.aeval
        (fun _ : Fin n × Fin n' ↦ (Ideal.absNorm v.asIdeal : ℂ)⁻¹ ^ 4)
        (MvPolynomial.hsymm (Fin n × Fin n') ℂ e) := by
      ext e; simp only [f, v.coe_primeIdealPow, unramifiedRankinCoeff_prime_pow,
        witnessAutomorphicCuspRep]; congr 1; ext q; ring
    rw [hfn, TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ)
      (fun _ : Fin n × Fin n' ↦ (Ideal.absNorm v.asIdeal : ℂ)⁻¹ ^ 4)]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_prod]
  have hconv_ps : ∀ k : ℕ, PowerSeries.mk (fun e ↦ shiftFourConv k (v.primeIdealPow e)) =
      (PowerSeries.mk (fun e ↦ ((Ideal.absNorm v.asIdeal : ℂ)⁻¹ ^ 4) ^ e)) ^ k := fun k ↦ by
    induction k with
    | zero =>
      ext e; rcases e with _ | e
      · simp [shiftFourConv, v.primeIdealPow_zero, IdealArithmeticFunction.delta_one]
      · have hne : v.primeIdealPow (e + 1) ≠ 1 := fun h1 ↦ by
          have := v.primeIdealPow_injective (h1.trans v.primeIdealPow_zero.symm); omega
        simp [shiftFourConv, IdealArithmeticFunction.delta_of_ne_one hne]
    | succ k ih =>
      have hmk : PowerSeries.mk (fun e ↦ (shiftFourConv k).convolution shiftFourIdealFun
          (v.primeIdealPow e)) = PowerSeries.mk (fun e ↦ shiftFourConv k (v.primeIdealPow e)) *
            PowerSeries.mk (fun e ↦ shiftFourIdealFun (v.primeIdealPow e)) := by
        ext e; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
          IdealArithmeticFunction.convolution_primeIdealPow]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have h1 : PowerSeries.mk (fun e ↦ shiftFourIdealFun (v.primeIdealPow e)) =
          PowerSeries.mk (fun e ↦ ((Ideal.absNorm v.asIdeal : ℂ)⁻¹ ^ 4) ^ e) := by
        ext e; simp only [PowerSeries.coeff_mk, shiftFourIdealFun, v.coe_primeIdealPow, map_pow,
          Nat.cast_pow, inv_pow]; rw [← pow_mul, ← pow_mul, mul_comm]
      rw [shiftFourConv, hmk, ih, h1, ← pow_succ]
  rw [hf_ps, hconv_ps]

private lemma hasSum_shiftFourIdealFun {s : ℂ} (hs : -3 < s.re) :
    HasSum (idealTerm ℚ shiftFourIdealFun s) (NumberField.dedekindZeta ℚ (s + 4)) := by
  have hsum : Summable (idealTerm ℚ 1 (s + 4)) :=
    (summable_idealTerm_one_iff).mpr (by simpa using by linarith)
  rw [← show ∑' I : (Ideal (𝓞 ℚ))⁰, idealTerm ℚ 1 (s + 4) I =
      NumberField.dedekindZeta ℚ (s + 4) by
    rw [dedekindZeta_eq_LSeries_normCoeff_one, LSeries_normCoeff ℚ hsum]]
  rw [show idealTerm ℚ shiftFourIdealFun s = idealTerm ℚ 1 (s + 4) from funext fun I ↦ by
    simp only [idealTerm_def, shiftFourIdealFun, Pi.one_apply]
    have hnorm0 : (Ideal.absNorm I.1 : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.coe_ne_zero I))
    rw [Complex.cpow_add _ _ hnorm0, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num,
      Complex.cpow_natCast]; field_simp [hnorm0]]
  exact hsum.hasSum

private lemma hasSum_shiftFourConv (k : ℕ) {s : ℂ} (hs : -3 < s.re) :
    HasSum (idealTerm ℚ (shiftFourConv k) s) ((NumberField.dedekindZeta ℚ (s + 4)) ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, show idealTerm ℚ (shiftFourConv 0) s = fun I ↦ if I = 1 then 1 else 0 by
      ext I; by_cases hI : I = 1 <;> simp [shiftFourConv, idealTerm_def, hI,
        IdealArithmeticFunction.delta_one]]
    exact hasSum_ite_eq 1 1
  | succ k ih =>
    rw [pow_succ, shiftFourConv]
    exact hasSum_idealTerm_convolution ih (hasSum_shiftFourIdealFun hs)

private lemma hasSum_idealTerm_to_subtype {f : IdealArithmeticFunction ℚ} {s L : ℂ}
    (hf : HasSum (idealTerm ℚ f s) L) : HasSum (fun I : {I : Ideal (𝓞 ℚ) // I ≠ ⊥} ↦
      f ⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2⟩ / (Ideal.absNorm I.1 : ℂ) ^ s) L := by
  let e : {I : Ideal (𝓞 ℚ) // I ≠ ⊥} ≃ (Ideal (𝓞 ℚ))⁰ :=
    Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ mem_nonZeroDivisors_iff_ne_zero.symm
  rw [show (fun I : {I : Ideal (𝓞 ℚ) // I ≠ ⊥} ↦
      f ⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2⟩ / (Ideal.absNorm I.1 : ℂ) ^ s) =
      fun I ↦ idealTerm ℚ f s (e I) from funext fun I ↦ (idealTerm_def ℚ f s (e I)).symm]
  exact e.hasSum_iff.mpr hf

private lemma analyticAt_dedekindZeta_add_four (k : ℕ) {s : ℂ} (hs : -3 < s.re) :
    AnalyticAt ℂ (fun w : ℂ ↦ (NumberField.dedekindZeta ℚ (w + 4)) ^ k) s :=
  ((analyticOnNhd_dedekindZeta ℚ (s + 4) (by simp; linarith)).comp (f := fun w : ℂ ↦ w + 4)
    (analyticAt_id.add analyticAt_const)).pow k

private lemma analyticAt_two_factor (s : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ 1 - (2 : ℂ) ^ ((3 / 4 : ℂ) - w)) s := by
  refine analyticAt_const.sub ?_
  rw [show (fun w : ℂ ↦ (2 : ℂ) ^ ((3 / 4 : ℂ) - w)) =
      fun w : ℂ ↦ Complex.exp (Complex.log 2 * ((3 / 4 : ℂ) - w)) from
    funext fun w ↦ by rw [Complex.cpow_def_of_ne_zero (by norm_num), mul_comm]]
  exact (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).cexp

private noncomputable def twoFactorIdealFun : IdealArithmeticFunction ℚ :=
  fun I ↦ if I.1 = ⊤ then 1
    else if I.1 = Ideal.span {(2 : 𝓞 ℚ)} then -((2 : ℂ) ^ (3 / 4 : ℂ)) else 0

private lemma twoFactor_ne_top : Ideal.span {(2 : 𝓞 ℚ)} ≠ ⊤ := fun h ↦ by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
    (h ▸ (Submodule.mem_top : (1 : 𝓞 ℚ) ∈ (⊤ : Ideal (𝓞 ℚ))))
  have hq : (1 : ℤ) = 2 * Rat.ringOfIntegersEquiv c := by
    simpa [map_ofNat] using congrArg Rat.ringOfIntegersEquiv hc
  omega

private lemma twoFactor_ne_bot : Ideal.span {(2 : 𝓞 ℚ)} ≠ ⊥ := fun h ↦ by
  have h2 : (2 : 𝓞 ℚ) ∈ (⊥ : Ideal (𝓞 ℚ)) := h ▸ Ideal.mem_span_singleton_self (2 : 𝓞 ℚ)
  rw [Ideal.mem_bot] at h2; norm_num at h2

private lemma hasSum_twoFactorIdealFun (s : ℂ) :
    HasSum (idealTerm ℚ twoFactorIdealFun s) (1 - (2 : ℂ) ^ ((3 / 4 : ℂ) - s)) := by
  let I2 : (Ideal (𝓞 ℚ))⁰ :=
    ⟨Ideal.span {(2 : 𝓞 ℚ)}, mem_nonZeroDivisors_of_ne_zero twoFactor_ne_bot⟩
  have h12 : (1 : (Ideal (𝓞 ℚ))⁰) ≠ I2 := fun h ↦
    twoFactor_ne_top ((congrArg Subtype.val h.symm).trans Ideal.one_eq_top)
  have hsum : idealTerm ℚ twoFactorIdealFun s = fun I ↦ (if I = 1 then (1 : ℂ) else 0) +
      (if I = I2 then -((2 : ℂ) ^ ((3 / 4 : ℂ) - s)) else 0) := funext fun I ↦ by
    have hnorm2 : Ideal.absNorm (Ideal.span {(2 : 𝓞 ℚ)}) = 2 := by
      have hfin : Module.finrank ℤ (𝓞 ℚ) = 1 := by simpa using RingOfIntegers.rank ℚ
      have halg : Algebra.norm ℤ (2 : 𝓞 ℚ) = 2 := by
        simpa [hfin] using Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 ℚ) (2 : ℤ)
      rw [Ideal.absNorm_span_singleton, halg]; rfl
    by_cases hI1 : I = 1
    · subst hI1; simp [idealTerm_def, twoFactorIdealFun, h12]
    · by_cases hI2 : I = I2
      · subst hI2; have hI2two : I2.1 = Ideal.span {(2 : 𝓞 ℚ)} := rfl
        simp only [idealTerm_def, twoFactorIdealFun, hI2two, twoFactor_ne_top, ite_false,
          ite_true, hnorm2, h12.symm, zero_add]; rw [Complex.cpow_sub _ _ (by norm_num)]; ring
      · have hne1 : I.1 ≠ ⊤ := fun h ↦ hI1 (Subtype.ext (h.trans Ideal.one_eq_top.symm))
        have hne2 : I.1 ≠ Ideal.span {(2 : 𝓞 ℚ)} := fun h ↦ hI2 (Subtype.ext h)
        simp [idealTerm_def, twoFactorIdealFun, hne1, hne2, hI1, hI2]
  rw [hsum, sub_eq_add_neg]; exact (hasSum_ite_eq 1 1).add (hasSum_ite_eq I2 _)

private lemma coprime_two_of_sup_mul_eq_top {k k' : ℕ} {I : Ideal (𝓞 ℚ)}
    (hI : I ⊔ (Ideal.span {((2 * (k + 1) : ℕ) : 𝓞 ℚ)} *
      Ideal.span {((2 * (k' + 1) : ℕ) : 𝓞 ℚ)}) = ⊤) : I ⊔ Ideal.span {(2 : 𝓞 ℚ)} = ⊤ := by
  have hdvd : Ideal.span {((2 * (k + 1) : ℕ) : 𝓞 ℚ)} *
      Ideal.span {((2 * (k' + 1) : ℕ) : 𝓞 ℚ)} ≤ Ideal.span {(2 : 𝓞 ℚ)} := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_span_singleton]
    exact ⟨((2 * (k + 1) * (k' + 1) : ℕ) : 𝓞 ℚ), by push_cast; ring⟩
  exact top_unique (hI.symm.trans_le (sup_le le_sup_left (hdvd.trans le_sup_right)))

private lemma witness_toCuspRep_contragredient {n : ℕ} (k : ℕ) :
    natAutomorphicCuspRep n k = (natAutomorphicCuspRep n k).contragredient := by
  ext p j <;>
    simp [natAutomorphicCuspRep, witnessAutomorphicCuspRep, AutomorphicCuspRep.contragredient]

private lemma witness_rsSatake_lrs {n n' : ℕ} (p : HeightOneSpectrum (𝓞 ℚ))
    (j : Fin n) (j' : Fin n') : ‖(witnessAutomorphicCuspRep n).satake p j *
      (witnessAutomorphicCuspRep n').satake p j'‖ ≤
      (Ideal.absNorm p.asIdeal : ℝ) ^ (lrsExponent n + lrsExponent n') := by
  rcases eq_or_ne n 0 with rfl | hn; · exact Fin.elim0 j
  rcases eq_or_ne n' 0 with rfl | hn'; · exact Fin.elim0 j'
  have hp1 : (1 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
  have hb : ∀ m (q : Fin m), ‖(witnessAutomorphicCuspRep m).satake p q‖ ≤ 1 := fun _ _ ↦ by
    simp only [witnessAutomorphicCuspRep, norm_pow, norm_inv, Complex.norm_natCast]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp1)
  have hnorm : ‖(witnessAutomorphicCuspRep n).satake p j *
      (witnessAutomorphicCuspRep n').satake p j'‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (hb n j) (hb n' j') (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact hnorm.trans (Real.one_le_rpow hp1 (add_nonneg
    (lrsExponent_nonneg (Nat.one_le_iff_ne_zero.mpr hn))
    (lrsExponent_nonneg (Nat.one_le_iff_ne_zero.mpr hn'))))

private lemma witness_rsArchParam_lrs {n n' : ℕ} (j : Fin n) (j' : Fin n') :
    -(lrsExponent n + lrsExponent n') ≤ (0 : ℂ).re := by
  rcases eq_or_ne n 0 with rfl | hn; · exact Fin.elim0 j
  rcases eq_or_ne n' 0 with rfl | hn'; · exact Fin.elim0 j'
  simp only [Complex.zero_re]; exact neg_nonpos.mpr (add_nonneg
    (lrsExponent_nonneg (Nat.one_le_iff_ne_zero.mpr hn))
    (lrsExponent_nonneg (Nat.one_le_iff_ne_zero.mpr hn')))

private noncomputable def witnessVonMangoldt (n n' : ℕ) (I : Ideal (𝓞 ℚ)) : ℂ :=
  let := Classical.propDecidable
  if h : ∃ (p : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ), 1 ≤ k ∧ I = p.asIdeal ^ k then
    let p := Classical.choose h; let k := Classical.choose (Classical.choose_spec h)
    (∑ j : Fin n, (witnessAutomorphicCuspRep n).satake p j ^ k) *
      (∑ j' : Fin n', (witnessAutomorphicCuspRep n').satake p j' ^ k) *
      (Real.log (Ideal.absNorm p.asIdeal) : ℂ)
  else 0

private lemma witnessVonMangoldt_prime_pow (n n' : ℕ) {p : HeightOneSpectrum (𝓞 ℚ)}
    {k : ℕ} (hk : 1 ≤ k) : witnessVonMangoldt n n' (p.asIdeal ^ k) =
      (∑ j : Fin n, (witnessAutomorphicCuspRep n).satake p j ^ k) *
        (∑ j' : Fin n', (witnessAutomorphicCuspRep n').satake p j' ^ k) *
        (Real.log (Ideal.absNorm p.asIdeal) : ℂ) := by
  classical
  have hex : ∃ (q : HeightOneSpectrum (𝓞 ℚ)) (m : ℕ), 1 ≤ m ∧ p.asIdeal ^ k = q.asIdeal ^ m :=
    ⟨p, k, hk, rfl⟩
  dsimp only [witnessVonMangoldt]; split_ifs with h
  · have hspec := Classical.choose_spec (Classical.choose_spec h)
    have hord := congrArg (fun J ↦ primeIdealOrd J p) hspec.2
    rw [primeIdealOrd_prime_pow p p k, primeIdealOrd_prime_pow] at hord
    simp only [ite_true] at hord; split_ifs at hord with hp
    · rw [show Classical.choose (Classical.choose_spec h) = k from hord.symm,
        show Classical.choose h = p from hp.symm]
    · omega
  · exact absurd hex h

private lemma witnessVonMangoldt_not_prime_pow (n n' : ℕ) {I : Ideal (𝓞 ℚ)}
    (hI : ¬ ∃ (p : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ), 1 ≤ k ∧ I = p.asIdeal ^ k) :
    witnessVonMangoldt n n' I = 0 := by
  classical dsimp only [witnessVonMangoldt]; split_ifs with h
  · exact absurd h hI
  · rfl

private lemma witness_mem_boundedFamily_iff (c n : ℕ) (hc : 1 ≤ c) (Q : ℝ) (k : ℕ) :
    (k ∈ (Finset.range (⌊Q⌋₊ + 1)).filter
        (fun (m : ℕ) ↦ ((c * (m + 1) : ℕ) : ℝ) * (3 : ℝ) ^ n ≤ Q)) ↔
      ((c * (k + 1) : ℕ) : ℝ) * (3 : ℝ) ^ n ≤ Q := by
  rw [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]; intro hk
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc
  have hck : (k : ℝ) ≤ ((c * (k + 1) : ℕ) : ℝ) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact Nat.lt_succ_of_le (Nat.le_floor (hck.trans
    ((le_mul_of_one_le_right (Nat.cast_nonneg _) h3).trans hk)))

/-- Positive witness `RankinSelbergFamily ℚ` (`Rep _ := ℕ`) with Satake parameters
$\alpha_{j,\pi}(p) = p^{-2}$ and $L(s, \pi \times \pi') = \zeta(s + 4)^{n n'}$, satisfying
`RankinSelbergGRH`, `RankinSelbergGRC`, and `RankinSelbergGLH`. -/
noncomputable def witnessRankinSelbergFamily : RankinSelbergFamily ℚ where
  Rep := fun _ ↦ ℕ
  instDecidableEqRep _ := inferInstance
  toCuspRep {n} k := natAutomorphicCuspRep n k
  contragredient := id
  contragredient_involutive _ := rfl
  toCuspRep_contragredient k := witness_toCuspRep_contragredient k
  boundedFamily n Q :=
    (Finset.range (⌊Q⌋₊ + 1)).filter fun (k : ℕ) ↦ ((1 * (k + 1) : ℕ) : ℝ) * (3 : ℝ) ^ n ≤ Q
  mem_boundedFamily_iff {n Q k} := by
    change (k ∈ (Finset.range (⌊Q⌋₊ + 1)).filter
        (fun (m : ℕ) ↦ ((1 * (m + 1) : ℕ) : ℝ) * (3 : ℝ) ^ n ≤ Q)) ↔
      (natAutomorphicCuspRep n k).analyticConductor ≤ Q
    rw [witness_mem_boundedFamily_iff 1 n le_rfl Q k, analyticConductor_natAutomorphicCuspRep]
    simp
  rsConductor _ _ := ⊤
  rsConductor_ne_bot _ _ := top_ne_bot
  rsSatake {n n'} _ _ p j j' :=
    (witnessAutomorphicCuspRep n).satake p j * (witnessAutomorphicCuspRep n').satake p j'
  rsSatake_unramified _ _ _ _ _ _ := rfl
  rsSatake_lrs _ _ p j j' := witness_rsSatake_lrs p j j'
  rsArchParam _ _ _ _ _ := 0
  rsArchParam_lrs _ _ _ j j' := witness_rsArchParam_lrs j j'
  rsCoeff {n n'} _ _ I :=
    unramifiedRankinCoeff (witnessAutomorphicCuspRep n).satake
      (witnessAutomorphicCuspRep n').satake I
  rsCoeff_bot _ _ := unramifiedRankinCoeff_bot _ _
  rsCoeff_unramified _ _ _ _ := rfl
  rsMoebius {n n'} _ _ I :=
    unramifiedRankinMoebius (witnessAutomorphicCuspRep n).satake
      (witnessAutomorphicCuspRep n').satake I
  rsMoebius_bot _ _ := unramifiedRankinMoebius_bot _ _
  rsMoebius_unramified _ _ _ _ := rfl
  rsVonMangoldt {n n'} _ _ I := witnessVonMangoldt n n' I
  rsVonMangoldt_unramified_prime_pow {n n'} _ _ {p _} hk _ :=
    witnessVonMangoldt_prime_pow n n' (p := p) hk
  rsVonMangoldt_eq_zero_of_not_prime_pow {n n'} _ _ {_} hI :=
    witnessVonMangoldt_not_prime_pow n n' hI
  rsLFunction {n n'} _ _ s := (NumberField.dedekindZeta ℚ (s + 4)) ^ (n * n')
  rsLFunction_hasSum {n n'} _ _ {s} hs :=
    (hasSum_idealTerm_to_subtype (hasSum_shiftFourConv (n * n') (by linarith))).congr_fun fun I ↦
      congrArg (· / (Ideal.absNorm I.1 : ℂ) ^ s)
        (unramifiedRankinCoeff_shiftFour_eq n n' ⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2⟩)
  rsLFunction_analyticAt {n n'} _ _ {s} hs _ :=
    analyticAt_dedekindZeta_add_four (n * n') (by linarith)
  rsLFunction_meromorphicAt_one {n n'} _ _ :=
    (analyticAt_dedekindZeta_add_four (n * n') (by norm_num)).meromorphicAt
  rsLFunction_ne_zero_of_one_lt_re {n n'} _ _ {s} hs :=
    pow_ne_zero _ (TauCeti.dedekindZeta_ne_zero_of_one_lt_re (by simp; linarith))
  rsLFunction_one_ne_zero {n n'} _ _ :=
    pow_ne_zero _ (TauCeti.dedekindZeta_ne_zero_of_one_lt_re (by norm_num))
  rsResidue _ _ := 0
  rsResidue_tendsto {n n'} _ _ := by
    have hcont : ContinuousAt
        (fun s : ℂ ↦ (s - 1) * (NumberField.dedekindZeta ℚ (s + 4)) ^ (n * n')) 1 :=
      (continuousAt_id.sub continuousAt_const).mul
        (analyticAt_dedekindZeta_add_four (n * n') (by norm_num)).continuousAt
    simpa [show ((1 : ℂ) - 1) *
        (NumberField.dedekindZeta ℚ ((1 : ℂ) + 4)) ^ (n * n') = (0 : ℝ) by simp] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds

theorem witnessRankinSelbergFamily_rep (n : ℕ) : witnessRankinSelbergFamily.Rep n = ℕ := by rfl

@[simp]
theorem analyticConductor_witnessRankinSelbergFamily (n k : ℕ) :
    witnessRankinSelbergFamily.analyticConductor (n := n)
      (cast (witnessRankinSelbergFamily_rep n).symm k) = ((k : ℝ) + 1) * (3 : ℝ) ^ n :=
  analyticConductor_natAutomorphicCuspRep n k

@[simp]
theorem rsLFunction_witnessRankinSelbergFamily {n n' : ℕ}
    (π : witnessRankinSelbergFamily.Rep n) (π' : witnessRankinSelbergFamily.Rep n') (s : ℂ) :
    witnessRankinSelbergFamily.rsLFunction π π' s =
      (NumberField.dedekindZeta ℚ (s + 4)) ^ (n * n') := by rfl

private noncomputable def nonGRHCoeff (k : ℕ) (I : Ideal (𝓞 ℚ)) : ℂ :=
  let := Classical.propDecidable
  if hI : I = ⊥ then 0
  else ((shiftFourConv k).convolution twoFactorIdealFun) ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩

private lemma nonGRHCoeff_unramified (n n' k k' : ℕ) {I : Ideal (𝓞 ℚ)}
    (hI : I ⊔ ((natAutomorphicCuspRep n (2 * k + 1)).conductor *
      (natAutomorphicCuspRep n' (2 * k' + 1)).conductor) = ⊤) :
    nonGRHCoeff (n * n') I = unramifiedRankinCoeff (natAutomorphicCuspRep n (2 * k + 1)).satake
      (natAutomorphicCuspRep n' (2 * k' + 1)).satake I := by
  have hk1 : (natAutomorphicCuspRep n (2 * k + 1)).conductor =
      Ideal.span {((2 * (k + 1) : ℕ) : 𝓞 ℚ)} := by
    change Ideal.span {((2 * k + 1 + 1 : ℕ) : 𝓞 ℚ)} = _
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  have hk2 : (natAutomorphicCuspRep n' (2 * k' + 1)).conductor =
      Ideal.span {((2 * (k' + 1) : ℕ) : 𝓞 ℚ)} := by
    change Ideal.span {((2 * k' + 1 + 1 : ℕ) : 𝓞 ℚ)} = _
    rw [show 2 * k' + 1 + 1 = 2 * (k' + 1) by omega]
  have hI' : I ⊔ (Ideal.span {((2 * (k + 1) : ℕ) : 𝓞 ℚ)} *
      Ideal.span {((2 * (k' + 1) : ℕ) : 𝓞 ℚ)}) = ⊤ := by rw [← hk1, ← hk2]; exact hI
  have hI0 : I ≠ ⊥ := fun hbot ↦ by
    rw [hbot, bot_sup_eq] at hI'
    have h2 := coprime_two_of_sup_mul_eq_top (k := k) (k' := k') (I := ⊥)
      (by simpa [bot_sup_eq] using hI')
    rw [bot_sup_eq] at h2; exact twoFactor_ne_top h2
  have hcop2 : I ⊔ Ideal.span {(2 : 𝓞 ℚ)} = ⊤ := coprime_two_of_sup_mul_eq_top hI'
  let I' : (Ideal (𝓞 ℚ))⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩
  have hd : nonGRHCoeff (n * n') I =
      ((shiftFourConv (n * n')).convolution twoFactorIdealFun) I' := by
    classical dsimp only [nonGRHCoeff]; split_ifs with h0
    · exact absurd h0 hI0
    · rfl
  rw [hd, IdealArithmeticFunction.convolution_apply,
    show ∑ x ∈ Ideal.divisorsAntidiagonal I', shiftFourConv (n * n') x.1 * twoFactorIdealFun x.2 =
        shiftFourConv (n * n') I' by
      rw [Finset.sum_eq_single_of_mem (I', 1) (Ideal.mem_divisorsAntidiagonal.mpr (mul_one I'))]
      · simp [twoFactorIdealFun]
      · rintro ⟨A, B⟩ hmem hne; rw [Ideal.mem_divisorsAntidiagonal] at hmem
        have hB2 : B.1 ≠ Ideal.span {(2 : 𝓞 ℚ)} := fun hEq ↦ by
          have hI_le : I ≤ Ideal.span {(2 : 𝓞 ℚ)} := Ideal.dvd_iff_le.mp (hEq ▸
            ⟨(A : Ideal (𝓞 ℚ)), by simpa [mul_comm] using congrArg Subtype.val hmem.symm⟩)
          exact twoFactor_ne_top (top_unique (hcop2.symm.trans_le (sup_le hI_le le_rfl)))
        have hB1 : B.1 ≠ ⊤ := fun hEq ↦ by
          have hBtop : B = 1 := Subtype.ext (hEq.trans Ideal.one_eq_top.symm)
          have hAeq : A = I' := by have := hmem; rwa [hBtop, mul_one] at this
          exact hne (Prod.ext hAeq hBtop)
        simp [twoFactorIdealFun, hB1, hB2],
    ← unramifiedRankinCoeff_shiftFour_eq n n' I']; rfl

private lemma nonGRH_two_factor_ne_zero {s : ℂ} (hs : 1 ≤ s.re) :
    1 - (2 : ℂ) ^ ((3 / 4 : ℂ) - s) ≠ 0 := fun h0 ↦ by
  have hnorm : ‖(2 : ℂ) ^ ((3 / 4 : ℂ) - s)‖ = (2 : ℝ) ^ ((3 / 4 : ℝ) - s.re) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    simp
  have hlt : (2 : ℝ) ^ ((3 / 4 : ℝ) - s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1 : ‖(2 : ℂ) ^ ((3 / 4 : ℂ) - s)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
  linarith

/-- Negative witness `RankinSelbergFamily ℚ` (`Rep _ := ℕ`) ramified at `(2)` whose
$L$-function $(1 - 2^{3/4 - s}) \zeta(s + 4)^{n n'}$ vanishes at $3/4$, falsifying
`RankinSelbergGRH`. -/
noncomputable def nonGRHRankinSelbergFamily : RankinSelbergFamily ℚ where
  Rep := fun _ ↦ ℕ
  instDecidableEqRep _ := inferInstance
  toCuspRep {n} k := natAutomorphicCuspRep n (2 * k + 1)
  contragredient := id
  contragredient_involutive _ := rfl
  toCuspRep_contragredient k := witness_toCuspRep_contragredient (2 * k + 1)
  boundedFamily n Q :=
    (Finset.range (⌊Q⌋₊ + 1)).filter fun (k : ℕ) ↦ ((2 * (k + 1) : ℕ) : ℝ) * (3 : ℝ) ^ n ≤ Q
  mem_boundedFamily_iff {n Q k} := by
    change (k ∈ (Finset.range (⌊Q⌋₊ + 1)).filter
        (fun (m : ℕ) ↦ ((2 * (m + 1) : ℕ) : ℝ) * (3 : ℝ) ^ n ≤ Q)) ↔
      (natAutomorphicCuspRep n (2 * k + 1)).analyticConductor ≤ Q
    rw [witness_mem_boundedFamily_iff 2 n (by norm_num) Q k,
      analyticConductor_natAutomorphicCuspRep,
      show (((2 * k + 1 : ℕ) : ℝ) + 1) = ((2 * (k + 1) : ℕ) : ℝ) by push_cast; ring]
  rsConductor _ _ := Ideal.span {(2 : 𝓞 ℚ)}
  rsConductor_ne_bot _ _ := twoFactor_ne_bot
  rsSatake {n n'} _ _ p j j' :=
    (witnessAutomorphicCuspRep n).satake p j * (witnessAutomorphicCuspRep n').satake p j'
  rsSatake_unramified _ _ _ _ _ _ := rfl
  rsSatake_lrs _ _ p j j' := witness_rsSatake_lrs p j j'
  rsArchParam _ _ _ _ _ := 0
  rsArchParam_lrs _ _ _ j j' := witness_rsArchParam_lrs j j'
  rsCoeff {n n'} _ _ I := nonGRHCoeff (n * n') I
  rsCoeff_bot {n n'} _ _ := by classical simp [nonGRHCoeff]
  rsCoeff_unramified {n n'} k k' {I} hI := nonGRHCoeff_unramified n n' k k' hI
  rsMoebius {n n'} _ _ I :=
    unramifiedRankinMoebius (witnessAutomorphicCuspRep n).satake
      (witnessAutomorphicCuspRep n').satake I
  rsMoebius_bot _ _ := unramifiedRankinMoebius_bot _ _
  rsMoebius_unramified _ _ _ _ := rfl
  rsVonMangoldt {n n'} _ _ I := witnessVonMangoldt n n' I
  rsVonMangoldt_unramified_prime_pow {n n'} _ _ {p _} hk _ :=
    witnessVonMangoldt_prime_pow n n' (p := p) hk
  rsVonMangoldt_eq_zero_of_not_prime_pow {n n'} _ _ {_} hI :=
    witnessVonMangoldt_not_prime_pow n n' hI
  rsLFunction {n n'} _ _ s :=
    (1 - (2 : ℂ) ^ ((3 / 4 : ℂ) - s)) * (NumberField.dedekindZeta ℚ (s + 4)) ^ (n * n')
  rsLFunction_hasSum {n n'} _ _ {s} hs := by
    have hconv := hasSum_idealTerm_convolution
      (hasSum_shiftFourConv (n * n') (by linarith)) (hasSum_twoFactorIdealFun s)
    rw [mul_comm ((NumberField.dedekindZeta ℚ (s + 4)) ^ (n * n'))] at hconv
    refine (hasSum_idealTerm_to_subtype hconv).congr_fun fun I ↦ ?_
    dsimp only [nonGRHCoeff]; split_ifs with h0
    · exact absurd h0 I.2
    · rfl
  rsLFunction_analyticAt {n n'} _ _ {s} hs _ :=
    (analyticAt_two_factor s).mul (analyticAt_dedekindZeta_add_four (n * n') (by linarith))
  rsLFunction_meromorphicAt_one {n n'} _ _ :=
    ((analyticAt_two_factor 1).mul
      (analyticAt_dedekindZeta_add_four (n * n') (by norm_num))).meromorphicAt
  rsLFunction_ne_zero_of_one_lt_re {n n'} _ _ {s} hs := mul_ne_zero
    (nonGRH_two_factor_ne_zero hs.le)
    (pow_ne_zero _ (TauCeti.dedekindZeta_ne_zero_of_one_lt_re (by simp; linarith)))
  rsLFunction_one_ne_zero {n n'} _ _ := mul_ne_zero (nonGRH_two_factor_ne_zero (by norm_num))
    (pow_ne_zero _ (TauCeti.dedekindZeta_ne_zero_of_one_lt_re (by norm_num)))
  rsResidue _ _ := 0
  rsResidue_tendsto {n n'} _ _ := by
    have hcont : ContinuousAt (fun s : ℂ ↦ (s - 1) * ((1 - (2 : ℂ) ^ ((3 / 4 : ℂ) - s)) *
        (NumberField.dedekindZeta ℚ (s + 4)) ^ (n * n'))) 1 :=
      (continuousAt_id.sub continuousAt_const).mul ((analyticAt_two_factor 1).continuousAt.mul
        (analyticAt_dedekindZeta_add_four (n * n') (by norm_num)).continuousAt)
    simpa [show ((1 : ℂ) - 1) * ((1 - (2 : ℂ) ^ ((3 / 4 : ℂ) - 1)) *
        (NumberField.dedekindZeta ℚ ((1 : ℂ) + 4)) ^ (n * n')) = (0 : ℝ) by simp] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds

theorem nonGRHRankinSelbergFamily_rep (n : ℕ) : nonGRHRankinSelbergFamily.Rep n = ℕ := by rfl

@[simp]
theorem rsLFunction_nonGRHRankinSelbergFamily {n n' : ℕ}
    (π : nonGRHRankinSelbergFamily.Rep n) (π' : nonGRHRankinSelbergFamily.Rep n') (s : ℂ) :
    nonGRHRankinSelbergFamily.rsLFunction π π' s =
      (1 - (2 : ℂ) ^ ((3 / 4 : ℂ) - s)) * (NumberField.dedekindZeta ℚ (s + 4)) ^ (n * n') := by rfl

/-- `RankinSelbergFamily ℚ` is `[Nontrivial]`. -/
instance instNontrivialRankinSelbergFamily : Nontrivial (RankinSelbergFamily ℚ) :=
  ⟨witnessRankinSelbergFamily, nonGRHRankinSelbergFamily, fun h ↦ by
    let p₁ : witnessRankinSelbergFamily.Rep 1 := cast (witnessRankinSelbergFamily_rep 1).symm 0
    have h1 : witnessRankinSelbergFamily.rsLFunction p₁ p₁ (3 / 4 : ℂ) =
        NumberField.dedekindZeta ℚ ((3 / 4 : ℂ) + 4) := by simp
    have h2 : ∀ (ℱ : RankinSelbergFamily ℚ) (π : ℱ.Rep 1),
        ℱ = nonGRHRankinSelbergFamily → ℱ.rsLFunction π π (3 / 4 : ℂ) = 0 := by
      rintro ℱ π rfl; simp
    exact (TauCeti.dedekindZeta_ne_zero_of_one_lt_re (by norm_num))
      (h1.symm.trans (h2 witnessRankinSelbergFamily p₁ h))⟩

private theorem rankinSelbergGRH_trivialFamily :
    RankinSelbergGRH witnessRankinSelbergFamily := fun _ _ _ _ _ hs ↦ by
  rw [rsLFunction_witnessRankinSelbergFamily]
  exact pow_ne_zero _ (TauCeti.dedekindZeta_ne_zero_of_one_lt_re (by simp; linarith))

private theorem rankinSelbergGRC_trivialFamily :
    RankinSelbergGRC witnessRankinSelbergFamily := fun n π ↦ by
  let k : ℕ := cast (witnessRankinSelbergFamily_rep n) π
  have hk : π = cast (witnessRankinSelbergFamily_rep n).symm k := by simp [k]
  have hsat : ∀ p j, (witnessRankinSelbergFamily.toCuspRep π).satake p j =
      (witnessAutomorphicCuspRep n).satake p j := fun _ _ ↦ by rw [hk]; rfl
  have harch : ∀ v j, (witnessRankinSelbergFamily.toCuspRep π).archParam v j = 0 := fun _ _ ↦ by
    rw [hk]; rfl
  refine ⟨fun p j ↦ ?_, fun v j ↦ by rw [harch v j]; simp⟩
  rw [hsat p j]; simp only [witnessAutomorphicCuspRep, norm_pow, norm_inv, Complex.norm_natCast]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀
    (by exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)))

private theorem rankinSelbergGLH_trivialFamily :
    RankinSelbergGLH witnessRankinSelbergFamily := fun n n' ε hε ↦ by
  let C₀ : ℝ := ‖NumberField.dedekindZeta ℚ (9 / 2 : ℂ)‖ + 1
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀ ^ (n * n'), pow_pos hC₀ _, fun π π' t ↦ ?_⟩
  rw [rsLFunction_witnessRankinSelbergFamily, norm_pow]
  have hsum : Summable (idealTerm ℚ 1 ((9 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
    (summable_idealTerm_one_iff).mpr (by norm_num)
  have hsum_real : Summable (idealTerm ℚ 1 (9 / 2 : ℂ)) :=
    (summable_idealTerm_one_iff).mpr (by norm_num)
  have hle_norm : ‖NumberField.dedekindZeta ℚ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + 4)‖ ≤ C₀ := by
    rw [show ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + 4 = (9 / 2 : ℂ) + (t : ℂ) * Complex.I by ring,
      dedekindZeta_eq_LSeries_normCoeff_one, LSeries_normCoeff ℚ hsum]
    refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
    rw [show ∑' I : (Ideal (𝓞 ℚ))⁰, ‖idealTerm ℚ 1 ((9 / 2 : ℂ) + (t : ℂ) * Complex.I) I‖ =
        ∑' I : (Ideal (𝓞 ℚ))⁰, (idealTerm ℚ 1 (9 / 2 : ℂ) I).re from tsum_congr fun I ↦ by
      have hpos : (0 : ℝ) < (Ideal.absNorm I.1 : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
          (nonZeroDivisors.coe_ne_zero I))
      rw [idealTerm_def, idealTerm_def, Pi.one_apply, one_div, one_div, norm_inv,
        show (Ideal.absNorm I.1 : ℂ) = (((Ideal.absNorm I.1 : ℝ)) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.add_re, Complex.div_ofNat_re,
        Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        show (9 / 2 : ℂ) = ((9 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_inv, Complex.ofReal_re]]
    rw [← Complex.re_tsum hsum_real, ← LSeries_normCoeff ℚ hsum_real,
      ← dedekindZeta_eq_LSeries_normCoeff_one]
    exact (Complex.re_le_norm _).trans (by linarith)
  exact (pow_le_pow_left₀ (norm_nonneg _) hle_norm _).trans (le_mul_of_one_le_right
    (pow_nonneg hC₀.le _) (Real.one_le_rpow
      (witnessRankinSelbergFamily.one_le_rsAnalyticConductorAt π π' t) hε.le))

/-- Negative witness refuting `RankinSelbergGRH` on `nonGRHRankinSelbergFamily`. -/
theorem not_rankinSelbergGRH_nonGRH : ¬ RankinSelbergGRH nonGRHRankinSelbergFamily := by
  intro hGRH
  let p₂ : nonGRHRankinSelbergFamily.Rep 1 := cast (nonGRHRankinSelbergFamily_rep 1).symm 0
  have hne := hGRH 1 1 p₂ p₂ (3 / 4 : ℂ) (by norm_num)
  rw [rsLFunction_nonGRHRankinSelbergFamily] at hne; simp at hne

example : RankinSelbergGRH witnessRankinSelbergFamily ∧
    RankinSelbergGRC witnessRankinSelbergFamily ∧ RankinSelbergGLH witnessRankinSelbergFamily ∧
    ¬ RankinSelbergGRH nonGRHRankinSelbergFamily :=
  ⟨rankinSelbergGRH_trivialFamily, rankinSelbergGRC_trivialFamily,
    rankinSelbergGLH_trivialFamily, not_rankinSelbergGRH_nonGRH⟩

end Realizations
end PaperLib.NumberTheory.AutomorphicForm
