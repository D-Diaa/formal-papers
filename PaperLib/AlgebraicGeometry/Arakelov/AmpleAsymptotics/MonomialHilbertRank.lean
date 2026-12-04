module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.FiniteType
public import TauCeti.RingTheory.MvPolynomial.Finrank

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Projective Homogeneous Section Ranks, Simplex Symmetry, and Hilbert–Samuel Asymptotics

On arithmetic projective space $\mathbb{P}^d_{\mathbb{Z}}$, the global section module of the
$k$-th Serre twist $\mathcal{O}(k)$ identifies canonically with the homogeneous polynomial
submodule `MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k` in $d + 1$ homogeneous variables.
This module develops the combinatorial, algebraic, and asymptotic foundations of projective
section ranks required for Gillet–Soulé arithmetic Hilbert–Samuel theory on ample Hermitian line
bundles.

## Main declarations

In `namespace AlgebraicGeometry.Arakelov.AmpleAsymptotics`:
- `projectiveSectionRank`, `SimplexExponents`, `simplexExponentsEquivAntidiag`,
  `projectiveMonomialBasis`, `finrank_homogeneousSubmodule_fin_succ`,
  `factorial_mul_projectiveSectionRank`.
- `pow_le_factorial_mul_projectiveSectionRank`, `factorial_mul_projectiveSectionRank_le_add_pow`,
  `tendsto_factorial_mul_projectiveSectionRank_div_pow`, `tendsto_projectiveSectionRank_div_pow`,
  `tendsto_projectiveSectionRank_div_pow_succ`,
  `tendsto_projectiveSectionRank_mul_log_div_pow_succ`.
- `sum_finsuppAntidiag_coord_eq`, `mul_sum_finsuppAntidiag_coord`, `sum_finsuppAntidiag_weighted`,
  `sum_finsuppAntidiag_weighted_eq_zero_of_sum_eq_zero`, `weightedSimplexSum`,
  `tendsto_factorial_mul_sum_finsuppAntidiag_weighted_div_pow`.
- `mulLastCoordLinearMap`, `hyperplaneRestrictLinearMap`, `exact_mulLastCoord_hyperplaneRestrict`,
  `projectiveSectionRank_succ_sub`, `projectiveSectionRank_one_left`,
  `projectiveSectionRank_two_left`, `projectiveSectionRank_three_left`,
  `finrank_int_homogeneousSubmodule_one`, `finrank_int_homogeneousSubmodule_two`,
  `finrank_int_homogeneousSubmodule_three`, `tendsto_projectiveSectionRank_div_pow_pred_atTop`,
  `eq_of_tendsto_projectiveSectionRank_div_pow_ne_zero`.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.AmpleAsymptotics

section HomogeneousRankAndSimplex

/-- The rank $\binom{k + d}{d}$ of the space $H^0(\mathbb{P}^d_R, \mathcal{O}(k))$ of homogeneous
polynomials of degree $k$ in $d + 1$ projective coordinates. -/
def projectiveSectionRank (d k : ℕ) : ℕ := (k + d).choose d

/-- Definitional unfolding of `projectiveSectionRank d k` as `(k + d).choose d`. -/
theorem projectiveSectionRank_def (d k : ℕ) : projectiveSectionRank d k = (k + d).choose d := rfl

/-- Symmetry of the binomial coefficient expresses `projectiveSectionRank d k` as
`(k + d).choose k`. -/
theorem projectiveSectionRank_eq_choose_left (d k : ℕ) :
    projectiveSectionRank d k = (k + d).choose k := by
  rw [projectiveSectionRank_def]
  exact Nat.choose_symm_add.symm

/-- Duality between dimension $d$ and degree $k$: `projectiveSectionRank d k` is symmetric in
its two arguments. -/
theorem projectiveSectionRank_symm (d k : ℕ) :
    projectiveSectionRank d k = projectiveSectionRank k d := by
  rw [projectiveSectionRank_eq_choose_left, projectiveSectionRank_def, add_comm]

/-- In degree $0$, the space of constant sections on $\mathbb{P}^d$ has rank $1$. -/
@[scoped simp] theorem projectiveSectionRank_zero_right (d : ℕ) : projectiveSectionRank d 0 = 1 :=
  by simp [projectiveSectionRank_def]

/-- On $\mathbb{P}^0$, every twist $\mathcal{O}(k)$ has section rank $1$. -/
@[scoped simp] theorem projectiveSectionRank_zero_left (k : ℕ) : projectiveSectionRank 0 k = 1 :=
  by simp [projectiveSectionRank_def]

/-- Linear forms on $\mathbb{P}^d$ ($k = 1$) form a module of rank $d + 1$. -/
@[scoped simp] theorem projectiveSectionRank_one_right (d : ℕ) :
    projectiveSectionRank d 1 = d + 1 := by
  rw [projectiveSectionRank_def, add_comm, Nat.choose_succ_self_right]

/-- Every projective section rank `projectiveSectionRank d k` is strictly positive. -/
theorem projectiveSectionRank_pos (d k : ℕ) : 0 < projectiveSectionRank d k := by
  rw [projectiveSectionRank_def]
  exact Nat.choose_pos (Nat.le_add_left d k)

/-- Every projective section rank is at least $1$. -/
theorem one_le_projectiveSectionRank (d k : ℕ) : 1 ≤ projectiveSectionRank d k :=
  projectiveSectionRank_pos d k

/-- `projectiveSectionRank d k` never vanishes. -/
theorem projectiveSectionRank_ne_zero (d k : ℕ) : projectiveSectionRank d k ≠ 0 :=
  (projectiveSectionRank_pos d k).ne'

/-- Expresses `projectiveSectionRank d k` as the multichoose number `(d + 1).multichoose k`. -/
theorem projectiveSectionRank_eq_multichoose (d k : ℕ) :
    projectiveSectionRank d k = (d + 1).multichoose k := by
  rw [Nat.multichoose_eq, projectiveSectionRank_eq_choose_left]
  have h : d + 1 + k - 1 = k + d := by omega
  rw [h]

/-- Pascal recurrence `projectiveSectionRank (d + 1) (k + 1) = projectiveSectionRank (d + 1) k +
projectiveSectionRank d (k + 1)` across dimension and degree. -/
theorem projectiveSectionRank_succ_succ (d k : ℕ) :
    projectiveSectionRank (d + 1) (k + 1) =
      projectiveSectionRank (d + 1) k + projectiveSectionRank d (k + 1) := by
  rw [projectiveSectionRank_def, projectiveSectionRank_def, projectiveSectionRank_def]
  have h : k + 1 + (d + 1) = (k + d + 1) + 1 := by omega
  have h1 : k + (d + 1) = k + d + 1 := by omega
  have h2 : k + 1 + d = k + d + 1 := by omega
  rw [h, h1, h2, Nat.choose_succ_succ, add_comm]

/-- `projectiveSectionRank d` is monotone in the twist degree $k$. -/
theorem projectiveSectionRank_mono_right (d : ℕ) : Monotone (projectiveSectionRank d) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  cases d with
  | zero => simp
  | succ m =>
    rw [projectiveSectionRank_succ_succ]
    exact Nat.le_add_right _ _

/-- For positive projective dimension $d \ge 1$, `projectiveSectionRank d` is strictly increasing
in the twist degree $k$. -/
theorem projectiveSectionRank_strictMono_right {d : ℕ} (hd : 1 ≤ d) :
    StrictMono (projectiveSectionRank d) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [projectiveSectionRank_succ_succ]
  exact Nat.lt_add_of_pos_right (projectiveSectionRank_pos m (k + 1))

/-- `projectiveSectionRank d k` is monotone in the projective dimension $d$. -/
theorem projectiveSectionRank_mono_left (k : ℕ) :
    Monotone (fun d ↦ projectiveSectionRank d k) := by
  intro d₁ d₂ hd
  dsimp only
  rw [projectiveSectionRank_symm d₁ k, projectiveSectionRank_symm d₂ k]
  exact projectiveSectionRank_mono_right k hd

/-- For positive twist degree $k \ge 1$, `projectiveSectionRank d k` is strictly increasing in
the projective dimension $d$. -/
theorem projectiveSectionRank_strictMono_left {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (fun d ↦ projectiveSectionRank d k) := by
  intro d₁ d₂ hd
  dsimp only
  rw [projectiveSectionRank_symm d₁ k, projectiveSectionRank_symm d₂ k]
  exact projectiveSectionRank_strictMono_right hk hd

/-- Hockey-stick summation over degrees $0 \le j \le k$: summing section ranks on $\mathbb{P}^d$
up to degree $k$ recovers the degree-$k$ section rank on $\mathbb{P}^{d + 1}$, matching
dehomogenization from $\mathbb{P}^{d + 1}$ to $\mathbb{A}^{d + 1}$. -/
theorem sum_range_projectiveSectionRank (d k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), projectiveSectionRank d j = projectiveSectionRank (d + 1) k := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, projectiveSectionRank_succ_succ]

/-- The discrete exponent simplex $\Delta_{d, k} = \{s : \mathrm{Fin}(d + 1) \to_0 \mathbb{N} \mid
\deg(s) = k\}$ indexing the monomial basis of $H^0(\mathbb{P}^d, \mathcal{O}(k))$. -/
def SimplexExponents (d k : ℕ) : Type := {s : Fin (d + 1) →₀ ℕ // s.degree = k}

/-- Membership in `(Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k` is equivalent to having
coordinate sum equal to $k$. -/
theorem mem_finsuppAntidiag_univ_iff (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k ↔ ∑ i : Fin (d + 1), α i = k := by
  rw [Finset.mem_finsuppAntidiag]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.subset_univ _⟩⟩

/-- Canonical equivalence between `SimplexExponents d k` and the subtype of the finite antidiagonal
`(Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k`, avoiding global typeclass synthesis on
`SimplexExponents d k`. -/
def simplexExponentsEquivAntidiag (d k : ℕ) :
    SimplexExponents d k ≃ ↑((Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) where
  toFun s := ⟨s.1, (mem_finsuppAntidiag_univ_iff d k s.1).mpr <| by
    rw [← Finsupp.degree_eq_sum]
    exact s.2⟩
  invFun s := ⟨s.1, by
    rw [Finsupp.degree_eq_sum]
    exact (mem_finsuppAntidiag_univ_iff d k s.1).mp s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying exponent vector of `simplexExponentsEquivAntidiag d k s`. -/
@[scoped simp] theorem coe_simplexExponentsEquivAntidiag_apply (d k : ℕ)
    (s : SimplexExponents d k) :
    ((simplexExponentsEquivAntidiag d k s :
      ↑((Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k)) : Fin (d + 1) →₀ ℕ) = s.1 := rfl

/-- Underlying exponent vector of `(simplexExponentsEquivAntidiag d k).symm s`. -/
@[scoped simp] theorem coe_simplexExponentsEquivAntidiag_symm_apply (d k : ℕ)
    (s : ↑((Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k)) :
    ((simplexExponentsEquivAntidiag d k).symm s).1 = s.1 := rfl

/-- Explicit `Fintype` witness on `SimplexExponents d k` transported as a named `def`. -/
@[instance_reducible] def simplexExponentsFintype (d k : ℕ) : Fintype (SimplexExponents d k) :=
  Fintype.ofEquiv _ (simplexExponentsEquivAntidiag d k).symm

/-- The cardinality of `(Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k` equals
`projectiveSectionRank d k`. -/
theorem card_finsuppAntidiag_fin_succ (d k : ℕ) :
    ((Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k).card = projectiveSectionRank d k := by
  rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin,
    projectiveSectionRank_eq_multichoose]

/-- The `Nat.card` of `SimplexExponents d k` equals `projectiveSectionRank d k`. -/
theorem natCard_simplexExponents (d k : ℕ) :
    Nat.card (SimplexExponents d k) = projectiveSectionRank d k := by
  rw [Nat.card_congr (simplexExponentsEquivAntidiag d k), Nat.card_eq_fintype_card,
    Fintype.card_coe, card_finsuppAntidiag_fin_succ]

/-- Every coordinate $\alpha_i$ of an exponent vector $\alpha \in \Delta_{d, k}$ is bounded above
by the total degree $k$. -/
theorem apply_le_of_mem_finsuppAntidiag {d k : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) (i : Fin (d + 1)) :
    α i ≤ k := by
  rw [← (mem_finsuppAntidiag_univ_iff d k α).mp hα]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Pure $k$-th power exponent `Finsupp.single i k` belongs to the simplex antidiagonal
`Finset.univ.finsuppAntidiag k`. -/
theorem single_mem_finsuppAntidiag_univ (d k : ℕ) (i : Fin (d + 1)) :
    Finsupp.single i k ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k := by
  rw [mem_finsuppAntidiag_univ_iff]
  simp

/-- The free monomial basis of $H^0(\mathbb{P}^d_R, \mathcal{O}(k))$ indexed by
`SimplexExponents d k`. -/
noncomputable def projectiveMonomialBasis (R : Type*) [CommSemiring R] (d k : ℕ) :
    Module.Basis (SimplexExponents d k) R
      (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R k) :=
  TauCeti.homogeneousMonomialBasis k

/-- Evaluating `projectiveMonomialBasis R d k` on `s : SimplexExponents d k` yields the monic
monomial `MvPolynomial.monomial s.1 1`. -/
@[scoped simp]
theorem coe_projectiveMonomialBasis (R : Type*) [CommSemiring R] (d k : ℕ)
    (s : SimplexExponents d k) :
    ((projectiveMonomialBasis R d k s :
      MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R k) :
      MvPolynomial (Fin (d + 1)) R) = MvPolynomial.monomial s.1 1 :=
  TauCeti.coe_homogeneousMonomialBasis k s

/-- Coordinate functional of `projectiveMonomialBasis R d k` extracts the polynomial coefficient at
`s.1`. -/
@[scoped simp]
theorem projectiveMonomialBasis_repr_apply (R : Type*) [CommSemiring R] (d k : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R k) (s : SimplexExponents d k) :
    (projectiveMonomialBasis R d k).repr p s = p.1.coeff s.1 :=
  TauCeti.homogeneousMonomialBasis_repr_apply k p s

/-- Base change along any ring homomorphism $f : R \to+* S$ carries the monomial basis of
$H^0(\mathbb{P}^d_R, \mathcal{O}(k))$ to the monomial basis of
$H^0(\mathbb{P}^d_S, \mathcal{O}(k))$. -/
theorem mapHomogeneousSubmodule_projectiveMonomialBasis {R S : Type*} [CommSemiring R]
    [CommSemiring S] (f : R →+* S) (d k : ℕ) (s : SimplexExponents d k) :
    TauCeti.mapHomogeneousSubmodule f k (projectiveMonomialBasis R d k s) =
      projectiveMonomialBasis S d k s :=
  TauCeti.mapHomogeneousSubmodule_homogeneousMonomialBasis f k s

/-- **Homogeneous Submodule Rank Formula**: Over every commutative semiring $R$ satisfying
`StrongRankCondition`, the degree-$k$ homogeneous polynomial module in $d + 1$ variables has
`Module.finrank` equal to `projectiveSectionRank d k = (k + d).choose d`. -/
theorem finrank_homogeneousSubmodule_fin_succ (R : Type*) [CommSemiring R]
    [StrongRankCondition R] (d k : ℕ) :
    Module.finrank R (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R k) =
      projectiveSectionRank d k := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
    projectiveSectionRank_eq_multichoose]

/-- Integral rank of $H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k))$ over $\mathbb{Z}$. -/
theorem finrank_int_homogeneousSubmodule (d k : ℕ) :
    Module.finrank ℤ (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) =
      projectiveSectionRank d k := finrank_homogeneousSubmodule_fin_succ ℤ d k

/-- Rational dimension of $H^0(\mathbb{P}^d_{\mathbb{Q}}, \mathcal{O}(k))$ over $\mathbb{Q}$. -/
theorem finrank_rat_homogeneousSubmodule (d k : ℕ) :
    Module.finrank ℚ (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℚ k) =
      projectiveSectionRank d k := finrank_homogeneousSubmodule_fin_succ ℚ d k

/-- Real dimension of $H^0(\mathbb{P}^d_{\mathbb{R}}, \mathcal{O}(k))$ over $\mathbb{R}$. -/
theorem finrank_real_homogeneousSubmodule (d k : ℕ) :
    Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℝ k) =
      projectiveSectionRank d k := finrank_homogeneousSubmodule_fin_succ ℝ d k

/-- Complex dimension of $H^0(\mathbb{P}^d_{\mathbb{C}}, \mathcal{O}(k))$ over $\mathbb{C}$. -/
theorem finrank_complex_homogeneousSubmodule (d k : ℕ) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ k) =
      projectiveSectionRank d k := finrank_homogeneousSubmodule_fin_succ ℂ d k

/-- **Rising-Factorial Hilbert Polynomial Identity**:
`d! * projectiveSectionRank d k = ∏ j ∈ Finset.range d, (k + j + 1)`. -/
theorem factorial_mul_projectiveSectionRank (d k : ℕ) :
    d.factorial * projectiveSectionRank d k = ∏ j ∈ Finset.range d, (k + j + 1) := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ, projectiveSectionRank_def,
      projectiveSectionRank_def]
    have hstep : (k + (m + 1)).choose (m + 1) * (m + 1) = (k + m + 1) * (k + m).choose m := by
      have h1 : k + (m + 1) = k + m + 1 := by omega
      rw [h1]
      exact (Nat.add_one_mul_choose_eq (k + m) m).symm
    calc
      (m + 1) * m.factorial * (k + (m + 1)).choose (m + 1)
        = m.factorial * ((k + (m + 1)).choose (m + 1) * (m + 1)) := by ring
      _ = m.factorial * ((k + m + 1) * (k + m).choose m) := by rw [hstep]
      _ = m.factorial * (k + m).choose m * (k + m + 1) := by ring

/-- Real-cast form of the rising-factorial Hilbert polynomial identity:
`(d! : ℝ) * (projectiveSectionRank d k : ℝ) = ∏ j ∈ Finset.range d, ((k : ℝ) + (j : ℝ) + 1)`. -/
theorem cast_factorial_mul_projectiveSectionRank (d k : ℕ) :
    (d.factorial : ℝ) * (projectiveSectionRank d k : ℝ) =
      ∏ j ∈ Finset.range d, ((k : ℝ) + (j : ℝ) + 1) := by
  exact_mod_cast factorial_mul_projectiveSectionRank d k

/-- Expresses `(projectiveSectionRank d k : ℝ)` as the rising-factorial polynomial in $k$ divided
by $d!$. -/
theorem cast_projectiveSectionRank_eq_prod_div_factorial (d k : ℕ) :
    (projectiveSectionRank d k : ℝ) =
      (∏ j ∈ Finset.range d, ((k : ℝ) + (j : ℝ) + 1)) / (d.factorial : ℝ) := by
  have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [eq_div_iff hfac, mul_comm]
  exact cast_factorial_mul_projectiveSectionRank d k

end HomogeneousRankAndSimplex

section HilbertSamuelRankAsymptotics

/-- Natural-number lower bound `k ^ d ≤ d! * projectiveSectionRank d k`. -/
theorem pow_le_factorial_mul_projectiveSectionRank_nat (d k : ℕ) :
    k ^ d ≤ d.factorial * projectiveSectionRank d k := by
  rw [factorial_mul_projectiveSectionRank]
  have hk : k ^ d = ∏ _j ∈ Finset.range d, k := by rw [Finset.prod_const, Finset.card_range]
  rw [hk]
  exact Finset.prod_le_prod fun _ _ ↦ by omega

/-- Sharpened natural-number lower bound `(k + 1) ^ d ≤ d! * projectiveSectionRank d k`. -/
theorem succ_pow_le_factorial_mul_projectiveSectionRank_nat (d k : ℕ) :
    (k + 1) ^ d ≤ d.factorial * projectiveSectionRank d k := by
  rw [factorial_mul_projectiveSectionRank]
  have hk : (k + 1) ^ d = ∏ _j ∈ Finset.range d, (k + 1) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hk]
  exact Finset.prod_le_prod fun _ _ ↦ by omega

/-- Natural-number upper bound `d! * projectiveSectionRank d k ≤ (k + d) ^ d`. -/
theorem factorial_mul_projectiveSectionRank_le_add_pow_nat (d k : ℕ) :
    d.factorial * projectiveSectionRank d k ≤ (k + d) ^ d := by
  rw [factorial_mul_projectiveSectionRank]
  have hkd : (k + d) ^ d = ∏ _j ∈ Finset.range d, (k + d) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hkd]
  refine Finset.prod_le_prod fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  omega

/-- Exact lower polynomial bound `(k : ℝ) ^ d ≤ (d! : ℝ) * (projectiveSectionRank d k : ℝ)` for all
`d k : ℕ`. -/
theorem pow_le_factorial_mul_projectiveSectionRank (d k : ℕ) :
    (k : ℝ) ^ d ≤ (d.factorial : ℝ) * (projectiveSectionRank d k : ℝ) := by
  exact_mod_cast pow_le_factorial_mul_projectiveSectionRank_nat d k

/-- Sharpened positive lower bound `((k + 1 : ℕ) : ℝ) ^ d ≤ (d! : ℝ) * N_{d, k}`. -/
theorem succ_pow_le_factorial_mul_projectiveSectionRank (d k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ^ d ≤ (d.factorial : ℝ) * (projectiveSectionRank d k : ℝ) := by
  exact_mod_cast succ_pow_le_factorial_mul_projectiveSectionRank_nat d k

/-- Exact upper polynomial bound
`(d! : ℝ) * (projectiveSectionRank d k : ℝ) ≤ ((k + d : ℕ) : ℝ) ^ d` for all `d k : ℕ`. -/
theorem factorial_mul_projectiveSectionRank_le_add_pow (d k : ℕ) :
    (d.factorial : ℝ) * (projectiveSectionRank d k : ℝ) ≤ ((k + d : ℕ) : ℝ) ^ d := by
  exact_mod_cast factorial_mul_projectiveSectionRank_le_add_pow_nat d k

/-- Divided lower bound `(k : ℝ) ^ d / (d! : ℝ) ≤ (projectiveSectionRank d k : ℝ)`. -/
theorem pow_div_factorial_le_projectiveSectionRank (d k : ℕ) :
    (k : ℝ) ^ d / (d.factorial : ℝ) ≤ (projectiveSectionRank d k : ℝ) := by
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  rw [div_le_iff₀ hfac, mul_comm]
  exact pow_le_factorial_mul_projectiveSectionRank d k

/-- Divided upper bound `(projectiveSectionRank d k : ℝ) ≤ ((k + d : ℕ) : ℝ) ^ d / (d! : ℝ)`. -/
theorem projectiveSectionRank_le_add_pow_div_factorial (d k : ℕ) :
    (projectiveSectionRank d k : ℝ) ≤ ((k + d : ℕ) : ℝ) ^ d / (d.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  rw [le_div_iff₀ hfac, mul_comm]
  exact factorial_mul_projectiveSectionRank_le_add_pow d k

/-- Unnormalized polynomial upper bound `(projectiveSectionRank d k : ℝ) ≤ ((k + d : ℕ) : ℝ) ^ d`
for all `d k : ℕ`. -/
theorem projectiveSectionRank_le_add_pow (d k : ℕ) :
    (projectiveSectionRank d k : ℝ) ≤ ((k + d : ℕ) : ℝ) ^ d := by
  have h1 : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  calc
    (projectiveSectionRank d k : ℝ) = 1 * (projectiveSectionRank d k : ℝ) := (one_mul _).symm
    _ ≤ (d.factorial : ℝ) * (projectiveSectionRank d k : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    _ ≤ ((k + d : ℕ) : ℝ) ^ d := factorial_mul_projectiveSectionRank_le_add_pow d k

/-- **Normalized Classical Hilbert–Samuel Rank Limit**:
`d! * projectiveSectionRank d k / k ^ d → 1` as `k → ∞`. -/
theorem tendsto_factorial_mul_projectiveSectionRank_div_pow (d : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (d.factorial : ℝ) * (projectiveSectionRank d k : ℝ) / (k : ℝ) ^ d)
      Filter.atTop (nhds 1) := by
  have hdiv : Filter.Tendsto (fun k : ℕ ↦ (d : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hadd : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + (d : ℝ) / (k : ℝ)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hdiv
  have hpow :
      Filter.Tendsto (fun k : ℕ ↦ ((1 : ℝ) + (d : ℝ) / (k : ℝ)) ^ d) Filter.atTop (nhds 1) := by
    simpa using hadd.pow d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hkpow : (0 : ℝ) < (k : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hk) d
    rw [le_div_iff₀ hkpow, one_mul]
    exact pow_le_factorial_mul_projectiveSectionRank d k
  · refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hkd_eq : (1 : ℝ) + (d : ℝ) / (k : ℝ) = ((k + d : ℕ) : ℝ) / (k : ℝ) := by
      rw [Nat.cast_add, add_div, div_self hkpos.ne']
    rw [hkd_eq, div_pow]
    exact div_le_div_of_nonneg_right (factorial_mul_projectiveSectionRank_le_add_pow d k)
      (pow_nonneg hkpos.le d)

/-- **Classical Hilbert–Samuel Leading Coefficient Limit**:
`projectiveSectionRank d k / k ^ d → 1 / d!` as `k → ∞`. -/
theorem tendsto_projectiveSectionRank_div_pow (d : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ (projectiveSectionRank d k : ℝ) / (k : ℝ) ^ d)
      Filter.atTop (nhds (1 / (d.factorial : ℝ))) := by
  have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hmul := tendsto_const_nhds (x := 1 / (d.factorial : ℝ)).mul
    (tendsto_factorial_mul_projectiveSectionRank_div_pow d)
  rw [mul_one] at hmul
  exact hmul.congr fun k ↦ by field_simp [hfac]

/-- **Module-Dimension Hilbert–Samuel Limit**: Over every commutative semiring $R$ satisfying
`StrongRankCondition`, `(Module.finrank R (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R k) : ℝ)
/ (k : ℝ) ^ d` converges to `1 / d!`. -/
theorem tendsto_finrank_homogeneousSubmodule_div_pow (R : Type*) [CommSemiring R]
    [StrongRankCondition R] (d : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (Module.finrank R (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R k) : ℝ) / (k : ℝ) ^ d)
      Filter.atTop (nhds (1 / (d.factorial : ℝ))) := by
  simp_rw [finrank_homogeneousSubmodule_fin_succ R d]
  exact tendsto_projectiveSectionRank_div_pow d

/-- Elementary sublinear bound `Real.log x ≤ 2 * Real.sqrt x` valid for every `0 < x`. -/
theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hexp : Real.log (Real.sqrt x) + 1 ≤ Real.sqrt x := by
    simpa [Real.exp_log hs] using Real.add_one_le_exp (Real.log (Real.sqrt x))
  have hlog : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  linarith

/-- Shifted logarithm decay `Real.log (k + d) / k → 0` as `k → ∞`. -/
theorem tendsto_log_add_div_atTop (d : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ Real.log ((k + d : ℕ) : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hd1 : Filter.Tendsto (fun k : ℕ ↦ (d : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hinside :
      Filter.Tendsto
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) + ((d : ℝ) / (k : ℝ)) * ((1 : ℝ) / (k : ℝ)))
        Filter.atTop (nhds 0) := by simpa using h1.add (hd1.mul h1)
  have hsqrt :
      Filter.Tendsto
        (fun k : ℕ ↦
          2 * Real.sqrt ((1 : ℝ) / (k : ℝ) + ((d : ℝ) / (k : ℝ)) * ((1 : ℝ) / (k : ℝ))))
        Filter.atTop (nhds 0) := by
    have hcont := Real.continuous_sqrt.continuousAt.tendsto.comp hinside
    rw [Real.sqrt_zero] at hcont
    simpa using tendsto_const_nhds.mul hcont
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hkd1 : (1 : ℝ) ≤ ((k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + d)
    exact div_nonneg (Real.log_nonneg hkd1) (Nat.cast_pos.mpr hk).le
  · refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hkdpos : (0 : ℝ) < ((k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + d)
    have hstep1 := div_le_div_of_nonneg_right (log_le_two_mul_sqrt hkdpos) hkpos.le
    have hksq : (k : ℝ) = Real.sqrt ((k : ℝ) ^ 2) := (Real.sqrt_sq hkpos.le).symm
    have hstep2 :
        2 * Real.sqrt ((k + d : ℕ) : ℝ) / (k : ℝ) =
          2 * Real.sqrt ((1 : ℝ) / (k : ℝ) + ((d : ℝ) / (k : ℝ)) * ((1 : ℝ) / (k : ℝ))) := by
      rw [mul_div_assoc]
      congr 1
      conv_lhs => rw [hksq]
      rw [← Real.sqrt_div hkdpos.le]
      congr 1
      rw [Nat.cast_add]
      field_simp [hkpos.ne']
    exact hstep1.trans_eq hstep2

/-- **First Arakelov Error-Vanishing Lemma**: Dividing `projectiveSectionRank d k` by the
arithmetic Hilbert–Samuel scale `k ^ (d + 1)` vanishes in the limit `k → ∞`. -/
theorem tendsto_projectiveSectionRank_div_pow_succ (d : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ (projectiveSectionRank d k : ℝ) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hprod :
      Filter.Tendsto
        (fun k : ℕ ↦ ((projectiveSectionRank d k : ℝ) / (k : ℝ) ^ d) * ((1 : ℝ) / (k : ℝ)))
        Filter.atTop (nhds 0) := by
    simpa using (tendsto_projectiveSectionRank_div_pow d).mul h1
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k _hk
  rw [pow_succ, div_mul_div_comm, mul_one]

/-- Nonnegativity of `Real.log (projectiveSectionRank d k : ℝ)` for all `d k : ℕ`. -/
theorem log_projectiveSectionRank_nonneg (d k : ℕ) :
    0 ≤ Real.log (projectiveSectionRank d k : ℝ) :=
  Real.log_nonneg (by exact_mod_cast one_le_projectiveSectionRank d k)

/-- Upper bound `Real.log (projectiveSectionRank d k : ℝ) ≤ d * Real.log (k + d)` for all
`d k : ℕ`. -/
theorem log_projectiveSectionRank_le_mul_log_add (d k : ℕ) :
    Real.log (projectiveSectionRank d k : ℝ) ≤ (d : ℝ) * Real.log ((k + d : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < (projectiveSectionRank d k : ℝ) :=
    Nat.cast_pos.mpr (projectiveSectionRank_pos d k)
  simpa [Real.log_pow] using Real.log_le_log hpos (projectiveSectionRank_le_add_pow d k)

/-- **Second Arakelov Error-Vanishing Lemma (Subexponential Log-Rank Distortion)**:
`(projectiveSectionRank d k : ℝ) * Real.log (projectiveSectionRank d k : ℝ) / (k : ℝ) ^ (d + 1) → 0`
as `k → ∞`, ensuring that $L^2$-to-$L^\infty$ distortion and Minkowski lattice-basis factors of
order $O(N_{d, k} \log N_{d, k})$ vanish at the arithmetic intersection scale $k^{d + 1}$. -/
theorem tendsto_projectiveSectionRank_mul_log_div_pow_succ (d : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (projectiveSectionRank d k : ℝ) * Real.log (projectiveSectionRank d k : ℝ) /
          (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0) := by
  have hlog :
      Filter.Tendsto (fun k : ℕ ↦ (d : ℝ) * (Real.log ((k + d : ℕ) : ℝ) / (k : ℝ)))
        Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_log_add_div_atTop d)
  have hupper :
      Filter.Tendsto
        (fun k : ℕ ↦
          ((projectiveSectionRank d k : ℝ) / (k : ℝ) ^ d) *
            ((d : ℝ) * (Real.log ((k + d : ℕ) : ℝ) / (k : ℝ))))
        Filter.atTop (nhds 0) := by
    simpa using (tendsto_projectiveSectionRank_div_pow d).mul hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_projectiveSectionRank_nonneg d k))
      (pow_nonneg (Nat.cast_pos.mpr hk).le (d + 1))
  · refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hnum := mul_le_mul_of_nonneg_left (log_projectiveSectionRank_le_mul_log_add d k)
      (Nat.cast_nonneg (projectiveSectionRank d k))
    calc
      (projectiveSectionRank d k : ℝ) * Real.log (projectiveSectionRank d k : ℝ) /
          (k : ℝ) ^ (d + 1)
        ≤ (projectiveSectionRank d k : ℝ) * ((d : ℝ) * Real.log ((k + d : ℕ) : ℝ)) /
            (k : ℝ) ^ (d + 1) :=
        div_le_div_of_nonneg_right hnum (pow_nonneg hkpos.le (d + 1))
      _ = ((projectiveSectionRank d k : ℝ) / (k : ℝ) ^ d) *
            ((d : ℝ) * (Real.log ((k + d : ℕ) : ℝ) / (k : ℝ))) := by
        rw [pow_succ]
        ring

/-- Logarithmic degree-factor error vanishing:
`(projectiveSectionRank d k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) / (k : ℝ) ^ (d + 1) → 0` as
`k → ∞` (arising from multinomial coefficient bounds $\binom{k}{\alpha} \le (k + 1)^d$ on
$\mathbb{P}^d$). -/
theorem tendsto_projectiveSectionRank_mul_log_succ_div_pow_succ (d : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (projectiveSectionRank d k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0) := by
  have hprod :
      Filter.Tendsto
        (fun k : ℕ ↦
          ((projectiveSectionRank d k : ℝ) / (k : ℝ) ^ d) *
            (Real.log ((k + 1 : ℕ) : ℝ) / (k : ℝ)))
        Filter.atTop (nhds 0) := by
    simpa using (tendsto_projectiveSectionRank_div_pow d).mul (tendsto_log_add_div_atTop 1)
  refine hprod.congr fun k ↦ ?_
  rw [pow_succ]
  ring

/-- **Logarithmic Growth Dimension Recovery**: For every projective dimension $d \in \mathbb{N}$,
`Real.log (projectiveSectionRank d k : ℝ) / Real.log (k : ℝ) → d` as `k → ∞`. -/
theorem tendsto_log_projectiveSectionRank_div_log (d : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦ Real.log (projectiveSectionRank d k : ℝ) / Real.log (k : ℝ))
      Filter.atTop (nhds (d : ℝ)) := by
  have hlog_atTop : Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow_seq :
      Filter.Tendsto (fun k : ℕ ↦ (d : ℝ) - Real.log (d.factorial : ℝ) / Real.log (k : ℝ))
        Filter.atTop (nhds (d : ℝ)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_atTop)
  have hdiv : Filter.Tendsto (fun k : ℕ ↦ (d : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlog1 :
      Filter.Tendsto (fun k : ℕ ↦ Real.log ((1 : ℝ) + (d : ℝ) / (k : ℝ)))
        Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + (d : ℝ) / (k : ℝ)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hdiv
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have hhigh_seq :
      Filter.Tendsto
        (fun k : ℕ ↦
          (d : ℝ) + (d : ℝ) * (Real.log ((1 : ℝ) + (d : ℝ) / (k : ℝ)) / Real.log (k : ℝ)))
        Filter.atTop (nhds (d : ℝ)) := by
    have hinv := tendsto_inv_atTop_zero.comp hlog_atTop
    have hq :
        Filter.Tendsto
          (fun k : ℕ ↦ Real.log ((1 : ℝ) + (d : ℝ) / (k : ℝ)) / Real.log (k : ℝ))
          Filter.atTop (nhds 0) := by simpa [div_eq_mul_inv] using hlog1.mul hinv
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_seq hhigh_seq ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans hk1
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos hk1
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hlow_log :
        (d : ℝ) * Real.log (k : ℝ) - Real.log (d.factorial : ℝ) ≤
          Real.log (projectiveSectionRank d k : ℝ) := by
      have hle := Real.log_le_log (div_pos (pow_pos hkpos d) hfac_pos)
        (pow_div_factorial_le_projectiveSectionRank d k)
      rw [Real.log_div (pow_pos hkpos d).ne' hfac_pos.ne', Real.log_pow] at hle
      exact hle
    calc
      (d : ℝ) - Real.log (d.factorial : ℝ) / Real.log (k : ℝ)
        = ((d : ℝ) * Real.log (k : ℝ) - Real.log (d.factorial : ℝ)) / Real.log (k : ℝ) := by
        field_simp [hlogk.ne']
      _ ≤ Real.log (projectiveSectionRank d k : ℝ) / Real.log (k : ℝ) :=
        div_le_div_of_nonneg_right hlow_log hlogk.le
  · refine Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans hk1
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos hk1
    have hratio_pos : (0 : ℝ) < (1 : ℝ) + (d : ℝ) / (k : ℝ) := by positivity
    have hsplit : ((k + d : ℕ) : ℝ) = (k : ℝ) * ((1 : ℝ) + (d : ℝ) / (k : ℝ)) := by
      rw [Nat.cast_add]
      field_simp [hkpos.ne']
    have hup_log :
        Real.log (projectiveSectionRank d k : ℝ) ≤
          (d : ℝ) * Real.log (k : ℝ) + (d : ℝ) * Real.log ((1 : ℝ) + (d : ℝ) / (k : ℝ)) := by
      have hle := log_projectiveSectionRank_le_mul_log_add d k
      rw [hsplit, Real.log_mul hkpos.ne' hratio_pos.ne', mul_add] at hle
      exact hle
    calc
      Real.log (projectiveSectionRank d k : ℝ) / Real.log (k : ℝ)
        ≤ ((d : ℝ) * Real.log (k : ℝ) +
            (d : ℝ) * Real.log ((1 : ℝ) + (d : ℝ) / (k : ℝ))) / Real.log (k : ℝ) :=
        div_le_div_of_nonneg_right hup_log hlogk.le
      _ = (d : ℝ) + (d : ℝ) * (Real.log ((1 : ℝ) + (d : ℝ) / (k : ℝ)) / Real.log (k : ℝ)) := by
        field_simp [hlogk.ne']

end HilbertSamuelRankAsymptotics

section SimplexPermutationAndWeightedSums

/-- Permuting homogeneous coordinates via `σ : Equiv.Perm (Fin (d + 1))` preserves membership in
`(Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k`. -/
theorem equivMapDomain_mem_finsuppAntidiag_univ (d k : ℕ) (σ : Equiv.Perm (Fin (d + 1)))
    (α : Fin (d + 1) →₀ ℕ) :
    Finsupp.equivMapDomain σ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k ↔
      α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k := by
  rw [mem_finsuppAntidiag_univ_iff, mem_finsuppAntidiag_univ_iff]
  have hsum : ∑ i : Fin (d + 1), Finsupp.equivMapDomain σ α i = ∑ i : Fin (d + 1), α i := by
    simp_rw [Finsupp.equivMapDomain_apply]
    exact Equiv.sum_comp σ.symm (fun i ↦ α i)
  rw [hsum]

/-- Reindexing any additive sum over `(Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k` along
a coordinate permutation `σ : Equiv.Perm (Fin (d + 1))` leaves the sum unchanged. -/
theorem sum_finsuppAntidiag_equivMapDomain {M : Type*} [AddCommMonoid M] (d k : ℕ)
    (σ : Equiv.Perm (Fin (d + 1))) (f : (Fin (d + 1) →₀ ℕ) → M) :
    ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, f (Finsupp.equivMapDomain σ α) =
      ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, f α := by
  refine Finset.sum_nbij (Finsupp.equivMapDomain σ) ?_ ?_ ?_ fun _ _ ↦ rfl
  · exact fun α hα ↦ (equivMapDomain_mem_finsuppAntidiag_univ d k σ α).mpr hα
  · intro α₁ _ α₂ _ h
    simpa [← Finsupp.equivMapDomain_trans] using congrArg (Finsupp.equivMapDomain σ.symm) h
  · intro β hβ
    exact ⟨Finsupp.equivMapDomain σ.symm β,
      (equivMapDomain_mem_finsuppAntidiag_univ d k σ.symm β).mpr hβ,
      by simp [← Finsupp.equivMapDomain_trans]⟩

/-- **Coordinate Transposition Symmetry**: By applying `Equiv.swap i j` to the exponent simplex,
the sum of $\alpha_i$ over $\alpha \in \Delta_{d, k}$ is independent of the coordinate index
$i \in \mathrm{Fin}(d + 1)$. -/
theorem sum_finsuppAntidiag_coord_eq (d k : ℕ) (i j : Fin (d + 1)) :
    ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, α i =
      ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, α j := by
  rw [← sum_finsuppAntidiag_equivMapDomain d k (Equiv.swap i j) (fun α ↦ α j)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap, Equiv.swap_apply_right]

/-- **Exact Barycentric Exponent Sum Formula**:
`(d + 1) * ∑ α ∈ Finset.univ.finsuppAntidiag k, α i = k * projectiveSectionRank d k` for every
coordinate `i : Fin (d + 1)`. -/
theorem mul_sum_finsuppAntidiag_coord (d k : ℕ) (i : Fin (d + 1)) :
    (d + 1) * ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, α i =
      k * projectiveSectionRank d k := by
  let S := (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k
  calc
    (d + 1) * ∑ α ∈ S, α i = ∑ _j : Fin (d + 1), ∑ α ∈ S, α i := by simp
    _ = ∑ j : Fin (d + 1), ∑ α ∈ S, α j :=
        Finset.sum_congr rfl fun j _ ↦ sum_finsuppAntidiag_coord_eq d k i j
    _ = ∑ α ∈ S, ∑ j : Fin (d + 1), α j := Finset.sum_comm
    _ = ∑ _α ∈ S, k :=
        Finset.sum_congr rfl fun α hα ↦ (mem_finsuppAntidiag_univ_iff d k α).mp hα
    _ = S.card * k := by simp
    _ = k * projectiveSectionRank d k := by rw [card_finsuppAntidiag_fin_succ, mul_comm]

/-- Divisibility `(d + 1) ∣ k * projectiveSectionRank d k` implied by barycentric symmetry of the
exponent simplex. -/
theorem dvd_mul_projectiveSectionRank (d k : ℕ) :
    d + 1 ∣ k * projectiveSectionRank d k :=
  ⟨∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, α 0,
    (mul_sum_finsuppAntidiag_coord d k 0).symm⟩

/-- Closed binomial formula `∑ α ∈ Finset.univ.finsuppAntidiag k, α i = (k + d).choose (d + 1)`
for each single-coordinate exponent sum on the simplex. -/
theorem sum_finsuppAntidiag_coord_eq_choose (d k : ℕ) (i : Fin (d + 1)) :
    ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, α i =
      (k + d).choose (d + 1) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d)
  rw [mul_sum_finsuppAntidiag_coord]
  cases k with
  | zero => rw [zero_mul, zero_add, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d), mul_zero]
  | succ m =>
    rw [projectiveSectionRank_def]
    have h1 : m + 1 + d = m + d + 1 := by omega
    rw [h1]
    have ha := Nat.add_one_mul_choose_eq (m + d) d
    have hb := Nat.choose_mul_succ_eq (m + d) d
    have hsub : m + d + 1 - d = m + 1 := by omega
    rw [hsub] at hb
    exact (calc
      (d + 1) * (m + d + 1).choose (d + 1)
        = (m + d + 1).choose (d + 1) * (d + 1) := mul_comm _ _
      _ = (m + d + 1) * (m + d).choose d := ha.symm
      _ = (m + d).choose d * (m + d + 1) := mul_comm _ _
      _ = (m + d + 1).choose d * (m + 1) := hb
      _ = (m + 1) * (m + d + 1).choose d := mul_comm _ _).symm

/-- Real-valued single-coordinate exponent sum across the simplex antidiagonal:
`∑ α ∈ Finset.univ.finsuppAntidiag k, (α i : ℝ) = k * projectiveSectionRank d k / (d + 1)`. -/
theorem sum_finsuppAntidiag_coord_real (d k : ℕ) (i : Fin (d + 1)) :
    ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, (α i : ℝ) =
      (k : ℝ) * (projectiveSectionRank d k : ℝ) / (d + 1 : ℝ) := by
  have hd : (d + 1 : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hd, mul_comm]
  have hreal :
      ((d + 1 : ℕ) : ℝ) *
        (↑(∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, α i) : ℝ) =
      (k : ℝ) * (projectiveSectionRank d k : ℝ) := by
    exact_mod_cast mul_sum_finsuppAntidiag_coord d k i
  simpa [Nat.cast_add, Nat.cast_sum] using hreal

/-- **Exact Real-Weighted Exponent Sum Formula on the Simplex**:
For every real weight vector `w : Fin (d + 1) → ℝ`,
`∑ α ∈ Finset.univ.finsuppAntidiag k, (∑ i, w i * (α i : ℝ)) =
(∑ i, w i) * k * projectiveSectionRank d k / (d + 1)`. -/
theorem sum_finsuppAntidiag_weighted (d k : ℕ) (w : Fin (d + 1) → ℝ) :
    ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
      (∑ i : Fin (d + 1), w i * (α i : ℝ)) =
      (∑ i : Fin (d + 1), w i) * (k : ℝ) * (projectiveSectionRank d k : ℝ) / (d + 1 : ℝ) := by
  calc
    ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        (∑ i : Fin (d + 1), w i * (α i : ℝ))
      = ∑ i : Fin (d + 1),
          ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, w i * (α i : ℝ) :=
      Finset.sum_comm
    _ = ∑ i : Fin (d + 1),
          w i * ((k : ℝ) * (projectiveSectionRank d k : ℝ) / (d + 1 : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, sum_finsuppAntidiag_coord_real]
    _ = (∑ i : Fin (d + 1), w i) * (k : ℝ) * (projectiveSectionRank d k : ℝ) / (d + 1 : ℝ) := by
      rw [← Finset.sum_mul]
      ring

/-- Total weighted exponent sum `∑ α ∈ Finset.univ.finsuppAntidiag k, ∑ i, w i * (α i : ℝ)`
measuring the diagonal metric log-determinant shift on $H^0(\mathbb{P}^d_{\mathbb{Z}},
\mathcal{O}(k))$. -/
def weightedSimplexSum (d k : ℕ) (w : Fin (d + 1) → ℝ) : ℝ :=
  ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
    ∑ i : Fin (d + 1), w i * (α i : ℝ)

/-- Definitional unfolding of `weightedSimplexSum d k w`. -/
theorem weightedSimplexSum_def (d k : ℕ) (w : Fin (d + 1) → ℝ) :
    weightedSimplexSum d k w =
      ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        ∑ i : Fin (d + 1), w i * (α i : ℝ) := rfl

/-- Closed formula for `weightedSimplexSum d k w`. -/
theorem weightedSimplexSum_eq (d k : ℕ) (w : Fin (d + 1) → ℝ) :
    weightedSimplexSum d k w =
      (∑ i : Fin (d + 1), w i) * (k : ℝ) * (projectiveSectionRank d k : ℝ) / (d + 1 : ℝ) :=
  sum_finsuppAntidiag_weighted d k w

/-- In degree $0$, `weightedSimplexSum d 0 w` vanishes identically. -/
@[scoped simp] theorem weightedSimplexSum_zero_right (d : ℕ) (w : Fin (d + 1) → ℝ) :
    weightedSimplexSum d 0 w = 0 := by
  rw [weightedSimplexSum_eq]
  simp

/-- For the zero weight vector, `weightedSimplexSum d k 0` vanishes identically. -/
@[scoped simp] theorem weightedSimplexSum_zero_weights (d k : ℕ) :
    weightedSimplexSum d k 0 = 0 := by
  rw [weightedSimplexSum_eq]
  simp

/-- Additivity of `weightedSimplexSum d k` in the weight vector. -/
theorem weightedSimplexSum_add (d k : ℕ) (w₁ w₂ : Fin (d + 1) → ℝ) :
    weightedSimplexSum d k (w₁ + w₂) = weightedSimplexSum d k w₁ + weightedSimplexSum d k w₂ := by
  simp only [weightedSimplexSum_eq, Pi.add_apply, Finset.sum_add_distrib]
  ring

/-- Real scalar homogeneity of `weightedSimplexSum d k` in the weight vector. -/
theorem weightedSimplexSum_smul (d k : ℕ) (c : ℝ) (w : Fin (d + 1) → ℝ) :
    weightedSimplexSum d k (c • w) = c * weightedSimplexSum d k w := by
  simp only [weightedSimplexSum_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Invariance of `weightedSimplexSum d k` under coordinate permutations. -/
theorem weightedSimplexSum_comp_perm (d k : ℕ) (w : Fin (d + 1) → ℝ)
    (σ : Equiv.Perm (Fin (d + 1))) :
    weightedSimplexSum d k (w ∘ σ) = weightedSimplexSum d k w := by
  rw [weightedSimplexSum_eq, weightedSimplexSum_eq, Function.comp_def, Equiv.sum_comp σ w]

/-- Trace-zero vanishing (`∑ i, w i = 0`, corresponding to $\mathfrak{sl}_{d + 1}$-rescalings of
determinant $1$): the weighted exponent sum over the simplex vanishes in every degree $k$. -/
theorem sum_finsuppAntidiag_weighted_eq_zero_of_sum_eq_zero (d k : ℕ)
    {w : Fin (d + 1) → ℝ} (hw : ∑ i : Fin (d + 1), w i = 0) :
    ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
      (∑ i : Fin (d + 1), w i * (α i : ℝ)) = 0 := by
  rw [sum_finsuppAntidiag_weighted, hw, zero_mul, zero_mul, zero_div]

/-- **Normalized Arithmetic Weighted Simplex Limit**:
`((d + 1)! : ℝ) * (∑ α ∈ Finset.univ.finsuppAntidiag k, ∑ i, w i * (α i : ℝ)) / (k : ℝ) ^ (d + 1)`
converges to `∑ i : Fin (d + 1), w i` as `k → ∞`. -/
theorem tendsto_factorial_mul_sum_finsuppAntidiag_weighted_div_pow
    (d : ℕ) (w : Fin (d + 1) → ℝ) :
    Filter.Tendsto
      (fun k : ℕ ↦
        ((d + 1).factorial : ℝ) *
          (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
            ∑ i : Fin (d + 1), w i * (α i : ℝ)) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds (∑ i : Fin (d + 1), w i)) := by
  have hlim := tendsto_const_nhds (x := ∑ i : Fin (d + 1), w i).mul
    (tendsto_factorial_mul_projectiveSectionRank_div_pow d)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hkne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hdne : (d + 1 : ℝ) ≠ 0 := by positivity
  rw [sum_finsuppAntidiag_weighted, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_succ]
  field_simp [hkne, hdne]

/-- Unnormalized arithmetic weighted simplex limit: dividing the weighted exponent sum by
`k ^ (d + 1)` converges to `(∑ i, w i) / (d + 1)!`. -/
theorem tendsto_sum_finsuppAntidiag_weighted_div_pow (d : ℕ) (w : Fin (d + 1) → ℝ) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
          ∑ i : Fin (d + 1), w i * (α i : ℝ)) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds ((∑ i : Fin (d + 1), w i) / ((d + 1).factorial : ℝ))) := by
  have hfac : ((d + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
  have hmul := tendsto_const_nhds (x := 1 / ((d + 1).factorial : ℝ)).mul
    (tendsto_factorial_mul_sum_finsuppAntidiag_weighted_div_pow d w)
  rw [one_div_mul_eq_div] at hmul
  exact hmul.congr fun k ↦ by field_simp [hfac]

end SimplexPermutationAndWeightedSums

section HyperplaneExactSequenceAndSharpness

/-- Multiplication by the last homogeneous coordinate $X_d$ as an $R$-linear map
$H^0(\mathbb{P}^d_R, \mathcal{O}(k)) \to H^0(\mathbb{P}^d_R, \mathcal{O}(k + 1))$. -/
noncomputable def mulLastCoordLinearMap (R : Type*) [CommSemiring R] (d k : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R k →ₗ[R]
      MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R (k + 1) where
  toFun p :=
    ⟨p.1 * MvPolynomial.X (Fin.last d),
      (MvPolynomial.mem_homogeneousSubmodule (k + 1) _).mpr <|
        ((MvPolynomial.mem_homogeneousSubmodule k _).mp p.2).mul
          (MvPolynomial.isHomogeneous_X R (Fin.last d))⟩
  map_add' p q := Subtype.ext (add_mul p.1 q.1 (MvPolynomial.X (Fin.last d)))
  map_smul' r p := Subtype.ext (smul_mul_assoc r p.1 (MvPolynomial.X (Fin.last d)))

/-- Underlying polynomial of `mulLastCoordLinearMap R d k p`. -/
@[scoped simp]
theorem coe_mulLastCoordLinearMap_apply (R : Type*) [CommSemiring R] (d k : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R k) :
    (mulLastCoordLinearMap R d k p : MvPolynomial (Fin (d + 1)) R) =
      p.1 * MvPolynomial.X (Fin.last d) := rfl

/-- Multiplication by $X_d$ on $H^0(\mathbb{P}^d_R, \mathcal{O}(k))$ is injective over every
commutative semiring $R$. -/
theorem mulLastCoordLinearMap_injective (R : Type*) [CommSemiring R] (d k : ℕ) :
    Function.Injective (mulLastCoordLinearMap R d k) := by
  intro p q hpq
  apply Subtype.ext
  ext α
  have hval : p.1 * MvPolynomial.X (Fin.last d) = q.1 * MvPolynomial.X (Fin.last d) :=
    congrArg Subtype.val hpq
  have hc := congrArg
    (fun r : MvPolynomial (Fin (d + 1)) R ↦ r.coeff (α + Finsupp.single (Fin.last d) 1)) hval
  simpa [MvPolynomial.coeff_mul_X] using hc

private lemma eval₂Hom_C_X_apply {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) :
    MvPolynomial.eval₂Hom MvPolynomial.C MvPolynomial.X p = p := by
  have hid :
      MvPolynomial.eval₂Hom (MvPolynomial.C : R →+* MvPolynomial σ R) MvPolynomial.X =
        RingHom.id (MvPolynomial σ R) :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
  exact RingHom.congr_fun hid p

private lemma mapDomain_castSucc_comapDomain {m : ℕ} {α : Fin (m + 2) →₀ ℕ}
    (hlast : α (Fin.last (m + 1)) = 0) :
    Finsupp.mapDomain Fin.castSucc
      (α.comapDomain Fin.castSucc (Fin.castSucc_injective (m + 1)).injOn) = α := by
  let β : Fin (m + 1) →₀ ℕ := α.comapDomain Fin.castSucc (Fin.castSucc_injective (m + 1)).injOn
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [hlast, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    exact (Fin.castSucc_ne_last j) hj
  · intro j
    let emb : Fin (m + 1) ↪ Fin (m + 2) := ⟨Fin.castSucc, Fin.castSucc_injective (m + 1)⟩
    change (Finsupp.mapDomain ⇑emb β) (emb j) = α j.castSucc
    rw [← Finsupp.embDomain_eq_mapDomain emb, Finsupp.embDomain_apply_self]
    rfl

private lemma eval₂Hom_lastCases_monomial_of_last_eq_zero (R : Type*) [CommSemiring R]
    (m : ℕ) {α : Fin (m + 2) →₀ ℕ} (hlast : α (Fin.last (m + 1)) = 0) (c : R) :
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X)
        (MvPolynomial.monomial α c) =
      MvPolynomial.monomial
        (α.comapDomain Fin.castSucc (Fin.castSucc_injective (m + 1)).injOn) c := by
  let β : Fin (m + 1) →₀ ℕ := α.comapDomain Fin.castSucc (Fin.castSucc_injective (m + 1)).injOn
  have hmon :
      MvPolynomial.monomial α c = MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial β c) := by
    rw [MvPolynomial.rename_monomial, mapDomain_castSucc_comapDomain hlast]
  rw [hmon, MvPolynomial.eval₂Hom_rename]
  have hfun :
      (Fin.lastCases (0 : MvPolynomial (Fin (m + 1)) R) MvPolynomial.X ∘ Fin.castSucc) =
        MvPolynomial.X := by
    ext j
    simp
  rw [hfun]
  exact eval₂Hom_C_X_apply _

private lemma eval₂Hom_lastCases_monomial_of_last_ne_zero (R : Type*) [CommSemiring R]
    (m : ℕ) {α : Fin (m + 2) →₀ ℕ} (hlast : α (Fin.last (m + 1)) ≠ 0) (c : R) :
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X)
        (MvPolynomial.monomial α c) = 0 := by
  let g : Fin (m + 2) → MvPolynomial (Fin (m + 1)) R := Fin.lastCases 0 MvPolynomial.X
  change MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial α c) = 0
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
  have hzero : ∏ i ∈ α.support, g i ^ α i = 0 := by
    refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hlast) ?_
    have hg : g (Fin.last (m + 1)) = 0 := by simp [g]
    rw [hg, zero_pow hlast]
  rw [hzero, mul_zero]

private lemma degree_eq_of_isHomogeneous {σ R : Type*} [CommSemiring R] {n : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) {α : σ →₀ ℕ} (hα : α ∈ p.support) :
    α.degree = n := by
  rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
  exact hp (MvPolynomial.mem_support_iff.mp hα)

private lemma degree_mapDomain_castSucc {m : ℕ} (β : Fin (m + 1) →₀ ℕ) :
    (Finsupp.mapDomain Fin.castSucc β).degree = β.degree := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc, Finsupp.degree_eq_sum]
  have hlast : (Finsupp.mapDomain Fin.castSucc β) (Fin.last (m + 1)) = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    exact (Fin.castSucc_ne_last j) hj
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let emb : Fin (m + 1) ↪ Fin (m + 2) := ⟨Fin.castSucc, Fin.castSucc_injective (m + 1)⟩
  change (Finsupp.mapDomain ⇑emb β) (emb j) = β j
  rw [← Finsupp.embDomain_eq_mapDomain emb]
  exact Finsupp.embDomain_apply_self emb β j

/-- Including $X_0, \dots, X_m$ into $X_0, \dots, X_{m + 1}$ via `Fin.castSucc` preserves
homogeneity of any degree $n$. -/
theorem isHomogeneous_rename_castSucc (R : Type*) [CommSemiring R] (m n : ℕ)
    {q : MvPolynomial (Fin (m + 1)) R} (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename Fin.castSucc q).IsHomogeneous n := by
  classical
  rw [← MvPolynomial.mem_homogeneousSubmodule, q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun β hβ ↦ ?_
  rw [MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.rename_monomial]
  apply MvPolynomial.isHomogeneous_monomial
  rw [degree_mapDomain_castSucc]
  exact degree_eq_of_isHomogeneous hq hβ

/-- Specializing $X_{m + 1} \mapsto 0$ and $X_j \mapsto X_j$ ($0 \le j \le m$) preserves
homogeneity of any degree $n$ over every commutative semiring $R$. -/
theorem isHomogeneous_eval₂Hom_lastCases_zero (R : Type*) [CommSemiring R] (m n : ℕ)
    {p : MvPolynomial (Fin (m + 2)) R} (hp : p.IsHomogeneous n) :
    (MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X) p).IsHomogeneous n := by
  classical
  rw [← MvPolynomial.mem_homogeneousSubmodule, p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun α hα ↦ ?_
  by_cases hlast : α (Fin.last (m + 1)) = 0
  · rw [eval₂Hom_lastCases_monomial_of_last_eq_zero R m hlast,
      MvPolynomial.mem_homogeneousSubmodule]
    apply MvPolynomial.isHomogeneous_monomial
    let β : Fin (m + 1) →₀ ℕ := α.comapDomain Fin.castSucc (Fin.castSucc_injective (m + 1)).injOn
    have hmap : (Finsupp.mapDomain Fin.castSucc β).degree = α.degree :=
      congrArg Finsupp.degree (mapDomain_castSucc_comapDomain hlast)
    rw [degree_mapDomain_castSucc] at hmap
    exact hmap.trans (degree_eq_of_isHomogeneous hp hα)
  · rw [eval₂Hom_lastCases_monomial_of_last_ne_zero R m hlast]
    exact Submodule.zero_mem _

/-- Restriction to $\{X_{m + 1} = 0\} \cong \mathbb{P}^m_R$ on homogeneous polynomials. -/
noncomputable def hyperplaneRestrictLinearMap (R : Type*) [CommSemiring R] (m k : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (m + 2)) R k →ₗ[R]
      MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R k where
  toFun p := ⟨MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X) p.1,
    (MvPolynomial.mem_homogeneousSubmodule k _).mpr <|
      isHomogeneous_eval₂Hom_lastCases_zero R m k
        ((MvPolynomial.mem_homogeneousSubmodule k _).mp p.2)⟩
  map_add' p q := Subtype.ext (map_add _ p.1 q.1)
  map_smul' _ _ := Subtype.ext (by simp [MvPolynomial.smul_eq_C_mul])

/-- Underlying polynomial of `hyperplaneRestrictLinearMap R m k p`. -/
@[scoped simp] theorem coe_hyperplaneRestrictLinearMap_apply (R : Type*) [CommSemiring R] (m k : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (m + 2)) R k) :
    (hyperplaneRestrictLinearMap R m k p : MvPolynomial (Fin (m + 1)) R) =
      MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X) p.1 := rfl

/-- Canonical $R$-linear section extending homogeneous polynomials in $X_0, \dots, X_m$. -/
noncomputable def hyperplaneSectionLinearMap (R : Type*) [CommSemiring R] (m k : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R k →ₗ[R]
      MvPolynomial.homogeneousSubmodule (Fin (m + 2)) R k where
  toFun q := ⟨MvPolynomial.rename Fin.castSucc q.1,
    (MvPolynomial.mem_homogeneousSubmodule k _).mpr <|
      isHomogeneous_rename_castSucc R m k ((MvPolynomial.mem_homogeneousSubmodule k _).mp q.2)⟩
  map_add' p q := Subtype.ext (map_add (MvPolynomial.rename Fin.castSucc) p.1 q.1)
  map_smul' _ _ := Subtype.ext (by simp [MvPolynomial.smul_eq_C_mul])

/-- Underlying polynomial of `hyperplaneSectionLinearMap R m k q`. -/
@[scoped simp] theorem coe_hyperplaneSectionLinearMap_apply (R : Type*) [CommSemiring R] (m k : ℕ)
    (q : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R k) :
    (hyperplaneSectionLinearMap R m k q : MvPolynomial (Fin (m + 2)) R) =
      MvPolynomial.rename Fin.castSucc q.1 := rfl

/-- Right-inverse identity `hyperplaneRestrictLinearMap ∘ hyperplaneSectionLinearMap = id`. -/
theorem hyperplaneRestrict_apply_section (R : Type*) [CommSemiring R] (m k : ℕ)
    (q : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R k) :
    hyperplaneRestrictLinearMap R m k (hyperplaneSectionLinearMap R m k q) = q := by
  apply Subtype.ext
  rw [coe_hyperplaneRestrictLinearMap_apply, coe_hyperplaneSectionLinearMap_apply,
    MvPolynomial.eval₂Hom_rename]
  have hfun :
      (Fin.lastCases (0 : MvPolynomial (Fin (m + 1)) R) MvPolynomial.X ∘ Fin.castSucc) =
        MvPolynomial.X := by
    ext j
    simp
  rw [hfun]
  exact eval₂Hom_C_X_apply q.1

/-- Surjectivity of hyperplane restriction on homogeneous components. -/
theorem hyperplaneRestrictLinearMap_surjective (R : Type*) [CommSemiring R] (m k : ℕ) :
    Function.Surjective (hyperplaneRestrictLinearMap R m k) :=
  fun q ↦ ⟨hyperplaneSectionLinearMap R m k q, hyperplaneRestrict_apply_section R m k q⟩

/-- **Hyperplane Restriction Short Exact Sequence**:
`0 → H^0(P^{m + 1}_R, O(k)) → H^0(P^{m + 1}_R, O(k + 1)) → H^0(P^m_R, O(k + 1)) → 0` is exact at
the middle term `MvPolynomial.homogeneousSubmodule (Fin (m + 2)) R (k + 1)` over every commutative
semiring $R$. -/
theorem exact_mulLastCoord_hyperplaneRestrict (R : Type*) [CommSemiring R] (m k : ℕ) :
    Function.Exact (mulLastCoordLinearMap R (m + 1) k)
      (hyperplaneRestrictLinearMap R m (k + 1)) := by
  intro y
  constructor
  · intro hy
    classical
    have hy0 : MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X) y.1 = 0 :=
      congrArg Subtype.val hy
    have hsupp_last : ∀ α ∈ y.1.support, α (Fin.last (m + 1)) ≠ 0 := by
      intro α hα hzero
      let β : Fin (m + 1) →₀ ℕ :=
        α.comapDomain Fin.castSucc (Fin.castSucc_injective (m + 1)).injOn
      have hcoeff0 :
          (MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X) y.1).coeff β =
            0 := by
        rw [hy0]
        simp
      rw [y.1.as_sum, map_sum, MvPolynomial.coeff_sum] at hcoeff0
      have hsum_eq :
          ∑ γ ∈ y.1.support,
            (MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X)
              (MvPolynomial.monomial γ (y.1.coeff γ))).coeff β = y.1.coeff α := by
        rw [Finset.sum_eq_single α]
        · rw [eval₂Hom_lastCases_monomial_of_last_eq_zero R m hzero]
          simp [β]
        · intro γ _ hne
          by_cases hγ0 : γ (Fin.last (m + 1)) = 0
          · rw [eval₂Hom_lastCases_monomial_of_last_eq_zero R m hγ0,
              MvPolynomial.coeff_monomial, ite_eq_right_iff]
            intro hβ
            exfalso
            apply hne
            ext i
            refine Fin.lastCases ?_ ?_ i
            · rw [hγ0, hzero]
            · intro j
              simpa [β] using congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f j) hβ
          · rw [eval₂Hom_lastCases_monomial_of_last_ne_zero R m hγ0]
            simp
        · exact fun hnot ↦ False.elim (hnot hα)
      rw [hsum_eq] at hcoeff0
      exact (MvPolynomial.mem_support_iff.mp hα) hcoeff0
    let e1 : Fin (m + 2) →₀ ℕ := Finsupp.single (Fin.last (m + 1)) 1
    let p_poly : MvPolynomial (Fin (m + 2)) R :=
      ∑ α ∈ y.1.support, MvPolynomial.monomial (α - e1) (y.1.coeff α)
    have hadd_e1 : ∀ α ∈ y.1.support, α - e1 + e1 = α := by
      intro α hα
      have hpos : 1 ≤ α (Fin.last (m + 1)) := Nat.one_le_iff_ne_zero.mpr (hsupp_last α hα)
      ext i
      by_cases hi : i = Fin.last (m + 1)
      · subst hi
        simp only [e1, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      · simp [e1, hi]
    have hp_mem : p_poly ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 2)) R k := by
      refine Submodule.sum_mem _ fun α hα ↦ ?_
      rw [MvPolynomial.mem_homogeneousSubmodule]
      apply MvPolynomial.isHomogeneous_monomial
      have hy_homog := (MvPolynomial.mem_homogeneousSubmodule (k + 1) _).mp y.2
      have hdegα : α.degree = k + 1 := degree_eq_of_isHomogeneous hy_homog hα
      have hdeg_add := map_add Finsupp.degree (α - e1) e1
      rw [hadd_e1 α hα, hdegα] at hdeg_add
      have he1_deg : e1.degree = 1 := by simp [e1]
      omega
    refine ⟨⟨p_poly, hp_mem⟩, ?_⟩
    apply Subtype.ext
    rw [coe_mulLastCoordLinearMap_apply, Finset.sum_mul]
    conv_rhs => rw [y.1.as_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    exact congrArg (fun s ↦ MvPolynomial.monomial s (y.1.coeff α)) (hadd_e1 α hα)
  · rintro ⟨p, rfl⟩
    apply Subtype.ext
    rw [coe_hyperplaneRestrictLinearMap_apply, coe_mulLastCoordLinearMap_apply, map_mul,
      MvPolynomial.eval₂Hom_X']
    simp

/-- Additive hyperplane Pascal identity `projectiveSectionRank d (k + 1) =
projectiveSectionRank d k + projectiveSectionRank (d - 1) (k + 1)` for `1 ≤ d`. -/
theorem projectiveSectionRank_succ_eq_add {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    projectiveSectionRank d (k + 1) =
      projectiveSectionRank d k + projectiveSectionRank (d - 1) (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simpa using projectiveSectionRank_succ_succ m k

/-- **Hyperplane Restriction Pascal Rank Identity**:
For every $d \ge 1$ and $k \in \mathbb{N}$,
`projectiveSectionRank d (k + 1) - projectiveSectionRank d k =
projectiveSectionRank (d - 1) (k + 1)`, matching the rank additivity of
`0 → H^0(O(k)) → H^0(O(k + 1)) → H^0(P^{d - 1}, O(k + 1)) → 0`. -/
theorem projectiveSectionRank_succ_sub {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    projectiveSectionRank d (k + 1) - projectiveSectionRank d k =
      projectiveSectionRank (d - 1) (k + 1) := by
  rw [projectiveSectionRank_succ_eq_add hd k, Nat.add_sub_cancel_left]

/-- **Projective Line Section Rank ($d = 1$)**: `projectiveSectionRank 1 k = k + 1`. -/
@[scoped simp] theorem projectiveSectionRank_one_left (k : ℕ) :
    projectiveSectionRank 1 k = k + 1 := by
  rw [projectiveSectionRank_symm, projectiveSectionRank_one_right]

/-- Cleared-denominator formula `2 * projectiveSectionRank 2 k = (k + 1) * (k + 2)`. -/
theorem two_mul_projectiveSectionRank_two_left (k : ℕ) :
    2 * projectiveSectionRank 2 k = (k + 1) * (k + 2) := by
  have h := factorial_mul_projectiveSectionRank 2 k
  rw [Finset.prod_range_succ, Finset.prod_range_one] at h
  have hfac : (2 : ℕ).factorial = 2 := rfl
  rw [hfac] at h
  linarith

/-- **Projective Plane Section Rank ($d = 2$)**: `(k + 1) * (k + 2) / 2`. -/
theorem projectiveSectionRank_two_left (k : ℕ) :
    projectiveSectionRank 2 k = (k + 1) * (k + 2) / 2 := by
  have h := two_mul_projectiveSectionRank_two_left k
  omega

/-- Cleared-denominator formula `6 * projectiveSectionRank 3 k = (k + 1) * (k + 2) * (k + 3)`. -/
theorem six_mul_projectiveSectionRank_three_left (k : ℕ) :
    6 * projectiveSectionRank 3 k = (k + 1) * (k + 2) * (k + 3) := by
  have h := factorial_mul_projectiveSectionRank 3 k
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at h
  have hfac : (3 : ℕ).factorial = 6 := rfl
  rw [hfac] at h
  linarith

/-- **Projective Three-Space Section Rank ($d = 3$)**: `(k + 1) * (k + 2) * (k + 3) / 6`. -/
theorem projectiveSectionRank_three_left (k : ℕ) :
    projectiveSectionRank 3 k = (k + 1) * (k + 2) * (k + 3) / 6 := by
  have h := six_mul_projectiveSectionRank_three_left k
  omega

/-- Integral rank on $\mathbb{P}^1_{\mathbb{Z}}$: `Module.finrank ℤ ... = k + 1`. -/
theorem finrank_int_homogeneousSubmodule_one (k : ℕ) :
    Module.finrank ℤ (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ k) = k + 1 := by
  rw [finrank_int_homogeneousSubmodule 1 k, projectiveSectionRank_one_left]

/-- Integral rank on $\mathbb{P}^2_{\mathbb{Z}}$: `Module.finrank ℤ ... = (k + 1) * (k + 2) / 2`. -/
theorem finrank_int_homogeneousSubmodule_two (k : ℕ) :
    Module.finrank ℤ (MvPolynomial.homogeneousSubmodule (Fin 3) ℤ k) = (k + 1) * (k + 2) / 2 := by
  rw [finrank_int_homogeneousSubmodule 2 k, projectiveSectionRank_two_left]

/-- Integral rank on $\mathbb{P}^3_{\mathbb{Z}}$: `(k + 1) * (k + 2) * (k + 3) / 6`. -/
theorem finrank_int_homogeneousSubmodule_three (k : ℕ) :
    Module.finrank ℤ (MvPolynomial.homogeneousSubmodule (Fin 4) ℤ k) =
      (k + 1) * (k + 2) * (k + 3) / 6 := by
  rw [finrank_int_homogeneousSubmodule 3 k, projectiveSectionRank_three_left]

/-- **Lower-Exponent Divergence Sharpness ($m = d - 1$)**: For $d \ge 1$, dividing
`projectiveSectionRank d k` by `k ^ (d - 1)` diverges to $+\infty$ (`Filter.atTop`) as `k → ∞`. -/
theorem tendsto_projectiveSectionRank_div_pow_pred_atTop {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto (fun k : ℕ ↦ (projectiveSectionRank d k : ℝ) / (k : ℝ) ^ (d - 1))
      Filter.atTop Filter.atTop := by
  have hfac_pos : (0 : ℝ) < 1 / (d.factorial : ℝ) := by positivity
  have hlin := Filter.Tendsto.const_mul_atTop hfac_pos tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow : (k : ℝ) ^ d = (k : ℝ) ^ (d - 1) * (k : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  calc
    (1 / (d.factorial : ℝ)) * (k : ℝ)
      = ((k : ℝ) ^ d / (d.factorial : ℝ)) / (k : ℝ) ^ (d - 1) := by
        rw [hpow]
        field_simp [hkpos.ne']
    _ ≤ (projectiveSectionRank d k : ℝ) / (k : ℝ) ^ (d - 1) :=
        div_le_div_of_nonneg_right (pow_div_factorial_le_projectiveSectionRank d k)
          (pow_nonneg hkpos.le (d - 1))

/-- **General Sub-Critical Exponent Divergence ($m < d$)**: Whenever $m < d$, dividing
`projectiveSectionRank d k` by `k ^ m` diverges to $+\infty$ (`Filter.atTop`) as `k → ∞`. -/
theorem tendsto_projectiveSectionRank_div_pow_of_lt_atTop {d m : ℕ} (hm : m < d) :
    Filter.Tendsto (fun k : ℕ ↦ (projectiveSectionRank d k : ℝ) / (k : ℝ) ^ m)
      Filter.atTop Filter.atTop := by
  have hd : 1 ≤ d := by omega
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    (tendsto_projectiveSectionRank_div_pow_pred_atTop hd)
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_le : m ≤ d - 1 := by omega
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (zero_lt_one.trans_le hk1) m)
    (pow_le_pow_right₀ hk1 hm_le)

/-- **General Super-Critical Exponent Vanishing ($d < m$)**: Whenever $d < m$, dividing
`projectiveSectionRank d k` by `k ^ m` converges to $0$ as `k → ∞`. -/
theorem tendsto_projectiveSectionRank_div_pow_of_gt {d m : ℕ} (hm : d < m) :
    Filter.Tendsto (fun k : ℕ ↦ (projectiveSectionRank d k : ℝ) / (k : ℝ) ^ m)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_projectiveSectionRank_div_pow_succ d) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_pos.mpr hk).le m)
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (pow_pos (zero_lt_one.trans_le hk1) (d + 1)) (pow_le_pow_right₀ hk1 hm)

/-- **Sharpness of the Arithmetic $k^{d + 1}$ Scale for Log-Rank Error**: For $d \ge 1$, dividing
`N_{d, k} * log N_{d, k}` by the geometric scale `k ^ d` (instead of the arithmetic scale
`k ^ (d + 1)`) diverges to $+\infty$. -/
theorem tendsto_projectiveSectionRank_mul_log_div_pow_atTop {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (projectiveSectionRank d k : ℝ) * Real.log (projectiveSectionRank d k : ℝ) / (k : ℝ) ^ d)
      Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hfac_pos : (0 : ℝ) < 1 / (d.factorial : ℝ) := by positivity
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    (Filter.Tendsto.const_mul_atTop hfac_pos hlog)
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrank_ge : k ≤ projectiveSectionRank d k := by
    calc
      k ≤ k + 1 := Nat.le_succ k
      _ = projectiveSectionRank 1 k := (projectiveSectionRank_one_left k).symm
      _ ≤ projectiveSectionRank d k := projectiveSectionRank_mono_left k hd
  have hlog_ge : Real.log (k : ℝ) ≤ Real.log (projectiveSectionRank d k : ℝ) :=
    Real.log_le_log hkpos (by exact_mod_cast hrank_ge)
  have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hdiv_ge : 1 / (d.factorial : ℝ) ≤ (projectiveSectionRank d k : ℝ) / (k : ℝ) ^ d := by
    calc
      1 / (d.factorial : ℝ) = ((k : ℝ) ^ d / (d.factorial : ℝ)) / (k : ℝ) ^ d := by
        field_simp [hkpos.ne']
      _ ≤ (projectiveSectionRank d k : ℝ) / (k : ℝ) ^ d :=
        div_le_div_of_nonneg_right (pow_div_factorial_le_projectiveSectionRank d k)
          (pow_nonneg hkpos.le d)
  calc
    (1 / (d.factorial : ℝ)) * Real.log (k : ℝ)
      ≤ ((projectiveSectionRank d k : ℝ) / (k : ℝ) ^ d) *
          Real.log (projectiveSectionRank d k : ℝ) :=
      mul_le_mul hdiv_ge hlog_ge hlog_nonneg (by positivity)
    _ = (projectiveSectionRank d k : ℝ) * Real.log (projectiveSectionRank d k : ℝ) / (k : ℝ) ^ d :=
      by ring

/-- **Uniqueness of the Hilbert–Samuel Degree Exponent and Leading Coefficient**: If
`projectiveSectionRank d k / k ^ m` converges to a nonzero real limit $c \ne 0$, then necessarily
`m = d` and `c = 1 / d!`. -/
theorem eq_of_tendsto_projectiveSectionRank_div_pow_ne_zero {d m : ℕ} {c : ℝ}
    (hc : Filter.Tendsto (fun k : ℕ ↦ (projectiveSectionRank d k : ℝ) / (k : ℝ) ^ m)
      Filter.atTop (nhds c))
    (hc_ne : c ≠ 0) :
    m = d ∧ c = 1 / (d.factorial : ℝ) := by
  rcases lt_trichotomy m d with hlt | rfl | hgt
  · exact False.elim (not_tendsto_nhds_of_tendsto_atTop
      (tendsto_projectiveSectionRank_div_pow_of_lt_atTop hlt) c hc)
  · exact ⟨rfl, tendsto_nhds_unique hc (tendsto_projectiveSectionRank_div_pow m)⟩
  · exact False.elim (hc_ne
      (tendsto_nhds_unique hc (tendsto_projectiveSectionRank_div_pow_of_gt hgt)))

end HyperplaneExactSequenceAndSharpness

end AlgebraicGeometry.Arakelov.AmpleAsymptotics
