module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.LFunctions.Data.AnalyticConductor.Basic

/-!
# Twisted $\mathrm{GL}_n \times \mathrm{GL}_m$ Analytic Conductors and Bushnell–Henniart Bounds

This module formalizes the nonarchimedean local and global conductor bounds of Bushnell and
Henniart together with the archimedean and global analytic conductor inequalities of Iwaniec and
Sarnak across arbitrary ranks $n, m \ge 0$:

1. **Nonarchimedean local ramification slopes and pair conductors**: for nonnegative local break
   profiles $c_1 : \mathrm{Fin}\,n \to \mathbb{R}$ and $c_2 : \mathrm{Fin}\,m \to \mathbb{R}$
   (decomposing into tame ramification defect plus wild Swan slopes), we prove the max–min bilinear
   identity, the extremal-break overlap lower bound
   $\min(f(c_1), f(c_2)) \le \sum_{i, j} \min(c_{1, i}, c_{2, j})$, the sharp Bushnell–Henniart
   exponent bound $f(\pi_1 \times \pi_2) \le m f(c_1) + n f(c_2) - \min(f(c_1), f(c_2))$, local
   prime-power multiplicative bounds $q_v^{f(\pi_1 \times \pi_2)} \le (q_v^{f(c_1)})^m
   (q_v^{f(c_2)})^n$, exact equality in unramified and disjoint-slope regimes, and strict
   contragredient conductor cancellation $f(\pi \times \widetilde{\pi}) < 2 n f(\pi)$ whenever
   $f(\pi) > 0$.
2. **Global Euler-product arithmetic conductor bounds**: over arbitrary finite sets of places $S$,
   we establish both real-exponent and natural-number arithmetic conductor bounds, exact integral
   divisibility $N_S(\pi_1 \times \pi_2) \mid N_S(\pi_1)^m N_S(\pi_2)^n$, and exact equality on
   coprime ramification supports.
3. **Archimedean and global Iwaniec–Sarnak analytic conductors**: for spectral parameter tuples
   $\mu_1 : \mathrm{Fin}\,n \to \mathbb{C}$ and $\mu_2 : \mathrm{Fin}\,m \to \mathbb{C}$, we
   formalize $C_\infty(\mu, t) = \prod_i (3 + \lVert t + \mu_i \rVert)$ and the tensor product
   $C_\infty(\mu_1 \otimes \mu_2, t) = \prod_{i, j} (3 + \lVert t + \mu_{1, i} + \mu_{2, j}
   \rVert)$,
   prove sharp factor submultiplicativity $3(3 + \lVert z + a + b \rVert) \le
   (3 + \lVert z + a \rVert)(3 + \lVert b \rVert)$, two-sided twisted archimedean and global
   Iwaniec–Sarnak conductor bounds, bounded-defect Langlands parameter variants, and compatibility
   with `TauCeti.LFunctions.AnalyticLFunctionData.analyticConductorAt`.
4. **Higher-rank ground realizations**: explicit $\mathrm{GL}_2$ and $\mathrm{GL}_3$ local slope
   and archimedean spectral parameter witnesses demonstrating sharpness of $(2n - 1)f(c)$ and
   strict contragredient cancellation.

## References

* C. J. Bushnell and G. Henniart (1997), *An upper bound on conductors for pairs*,
  J. Number Theory **65**, 183–196.
* H. Iwaniec and P. Sarnak (2000), *Perspectives on the analytic theory of L-functions*,
  Geom. Funct. Anal. Special Vol. GAFA 2000, 705–741.
* J. W. Cogdell, H. H. Kim, and M. R. Murty (2004), *Lectures on Automorphic L-Functions*,
  Fields Inst. Monogr. **20**, Amer. Math. Soc.
-/

@[expose] public section

open Complex Finset BigOperators

namespace NumberTheory.LFunctions

/-! ### Section 1: Local nonarchimedean ramification slopes and Bushnell–Henniart bounds -/

/-- The local Artin/Godement–Jacquet conductor exponent $f(c) = \sum_{i=1}^n c_i$ associated to a
rank-$n$ local ramification break tuple $c : \mathrm{Fin}\,n \to \mathbb{R}$. -/
def localConductorExponent {n : ℕ} (c : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, c i

/-- Combined tame-defect plus wild-Swan local conductor $\sum_{i=1}^n (\tau_i + \alpha_i)$ of a
tame ramification profile $\tau$ and wild Swan slope tuple $\alpha$. -/
def localSwanConductor {n : ℕ} (tame α : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (tame i + α i)

/-- Ultrametric tensor-product upper slope $\max(c_{1, i}, c_{2, j})$ at a pair of basis indices
$(i, j) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,m$. -/
def pairMaxSlope {n m : ℕ} (c₁ : Fin n → ℝ) (c₂ : Fin m → ℝ) (p : Fin n × Fin m) : ℝ :=
  max (c₁ p.1) (c₂ p.2)

/-- Pairwise minimum overlap slope $\min(c_{1, i}, c_{2, j})$ measuring ramification cancellation
between $c_{1, i}$ and $c_{2, j}$. -/
def pairMinSlope {n m : ℕ} (c₁ : Fin n → ℝ) (c₂ : Fin m → ℝ) (p : Fin n × Fin m) : ℝ :=
  min (c₁ p.1) (c₂ p.2)

/-- Upper pair conductor exponent $\sum_{i=1}^n \sum_{j=1}^m \max(c_{1, i}, c_{2, j})$ on
$\mathrm{GL}_n \times \mathrm{GL}_m$. -/
def pairUpperConductorExponent {n m : ℕ} (c₁ : Fin n → ℝ) (c₂ : Fin m → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, pairMaxSlope c₁ c₂ (i, j)

/-- Diagonal-cancelled contragredient pair conductor exponent
$\sum_{i \neq j} \max(c_i, c_j)$, modeling complete diagonal cancellation on $\pi \times
\widetilde{\pi}$. -/
def contragredientOffDiagConductor {n : ℕ} (c : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else pairMaxSlope c c (i, j)

/-- Coordinate evaluation of `pairMaxSlope` at $(i, j)$. -/
theorem pairMaxSlope_apply {n m : ℕ} (c₁ : Fin n → ℝ) (c₂ : Fin m → ℝ)
    (i : Fin n) (j : Fin m) :
    pairMaxSlope c₁ c₂ (i, j) = max (c₁ i) (c₂ j) :=
  rfl

/-- Explicit double-sum formula for `pairUpperConductorExponent`. -/
theorem pairUpperConductorExponent_def {n m : ℕ} (c₁ : Fin n → ℝ) (c₂ : Fin m → ℝ) :
    pairUpperConductorExponent c₁ c₂ = ∑ i : Fin n, ∑ j : Fin m, pairMaxSlope c₁ c₂ (i, j) :=
  rfl

/-- The zero break profile has local conductor exponent $0$. -/
@[scoped simp]
theorem localConductorExponent_zero (n : ℕ) :
    localConductorExponent (0 : Fin n → ℝ) = 0 := by
  simp [localConductorExponent]

/-- Nonnegative local break tuples have nonnegative local conductor exponent. -/
theorem localConductorExponent_nonneg {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    0 ≤ localConductorExponent c := by
  unfold localConductorExponent
  exact sum_nonneg (fun i _ ↦ hc i)

/-- For a nonnegative break profile, the local conductor exponent vanishes if and only if every
coordinate break vanishes. -/
theorem localConductorExponent_eq_zero_iff {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    localConductorExponent c = 0 ↔ ∀ i, c i = 0 := by
  unfold localConductorExponent
  rw [sum_eq_zero_iff_of_nonneg (fun i _ ↦ hc i)]
  simp

/-- For a nonnegative break profile, the local conductor exponent is strictly positive if and only
if at least one coordinate break is strictly positive. -/
theorem localConductorExponent_pos_iff {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    0 < localConductorExponent c ↔ ∃ i, 0 < c i := by
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hzero : ∀ i, c i = 0 := fun i ↦ le_antisymm (hno i) (hc i)
    have heq : localConductorExponent c = 0 :=
      (localConductorExponent_eq_zero_iff hc).mpr hzero
    linarith
  · rintro ⟨i₀, hi₀⟩
    unfold localConductorExponent
    have hmem : i₀ ∈ (univ : Finset (Fin n)) := mem_univ i₀
    have hsub : c i₀ ≤ ∑ i : Fin n, c i :=
      single_le_sum (fun i _ ↦ hc i) hmem
    linarith

/-- The tame-plus-Swan conductor splits additively into the tame defect plus the total Swan slope.
-/
theorem localSwanConductor_eq_add {n : ℕ} (tame α : Fin n → ℝ) :
    localSwanConductor tame α = localConductorExponent tame + localConductorExponent α := by
  unfold localSwanConductor localConductorExponent
  exact sum_add_distrib

/-- The tame-plus-Swan conductor coincides with `localConductorExponent` applied to the pointwise
sum `tame + α`. -/
theorem localSwanConductor_eq_localConductorExponent {n : ℕ} (tame α : Fin n → ℝ) :
    localSwanConductor tame α = localConductorExponent (fun i ↦ tame i + α i) :=
  rfl

/-- Symmetry of the upper pair conductor exponent under swapping the two factors. -/
theorem pairUpperConductorExponent_comm {n m : ℕ} (c₁ : Fin n → ℝ) (c₂ : Fin m → ℝ) :
    pairUpperConductorExponent c₁ c₂ = pairUpperConductorExponent c₂ c₁ := by
  unfold pairUpperConductorExponent pairMaxSlope
  rw [sum_comm]
  refine sum_congr rfl (fun j _ ↦ ?_)
  refine sum_congr rfl (fun i _ ↦ ?_)
  exact max_comm (c₁ i) (c₂ j)

/-- Nonnegativity of the upper pair conductor exponent for nonnegative break profiles. -/
theorem pairUpperConductorExponent_nonneg {n m : ℕ} {c₁ : Fin n → ℝ} {c₂ : Fin m → ℝ}
    (hc₁ : ∀ i, 0 ≤ c₁ i) (hc₂ : ∀ j, 0 ≤ c₂ j) :
    0 ≤ pairUpperConductorExponent c₁ c₂ := by
  unfold pairUpperConductorExponent pairMaxSlope
  refine sum_nonneg (fun i _ ↦ ?_)
  refine sum_nonneg (fun j _ ↦ ?_)
  have h1 : 0 ≤ c₁ i := hc₁ i
  have h2 : 0 ≤ c₂ j := hc₂ j
  exact le_trans h1 (le_max_left (c₁ i) (c₂ j))

/-- Exact max–min bilinear identity: the sum of $\max(c_{1,i}, c_{2,j})$ and
$\min(c_{1,i}, c_{2,j})$ over all $(i, j)$ equals $m f(c_1) + n f(c_2)$. -/
theorem pairUpperConductorExponent_add_sum_min {n m : ℕ} (c₁ : Fin n → ℝ) (c₂ : Fin m → ℝ) :
    pairUpperConductorExponent c₁ c₂ + ∑ i : Fin n, ∑ j : Fin m, pairMinSlope c₁ c₂ (i, j) =
      (m : ℝ) * localConductorExponent c₁ + (n : ℝ) * localConductorExponent c₂ := by
  unfold pairUpperConductorExponent pairMaxSlope pairMinSlope localConductorExponent
  rw [← sum_add_distrib]
  have hinner : ∀ i : Fin n,
      (∑ j : Fin m, max (c₁ i) (c₂ j)) + (∑ j : Fin m, min (c₁ i) (c₂ j)) =
        (m : ℝ) * c₁ i + ∑ j : Fin m, c₂ j := fun i ↦ by
    rw [← sum_add_distrib]
    have hpt : ∀ j : Fin m, max (c₁ i) (c₂ j) + min (c₁ i) (c₂ j) = c₁ i + c₂ j :=
      fun j ↦ max_add_min (c₁ i) (c₂ j)
    simp only [hpt, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [hinner, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Extremal-break overlap lower bound: for any nonnegative profiles $c_1 \in \mathbb{R}_{\ge 0}^n$
and $c_2 \in \mathbb{R}_{\ge 0}^m$, the total pairwise minimum overlap is at least
$\min(f(c_1), f(c_2))$. -/
theorem min_localConductorExponent_le_sum_min {n m : ℕ} {c₁ : Fin n → ℝ} {c₂ : Fin m → ℝ}
    (hc₁ : ∀ i, 0 ≤ c₁ i) (hc₂ : ∀ j, 0 ≤ c₂ j) :
    min (localConductorExponent c₁) (localConductorExponent c₂) ≤
      ∑ i : Fin n, ∑ j : Fin m, pairMinSlope c₁ c₂ (i, j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hf₁ : localConductorExponent c₁ = 0 := by simp [localConductorExponent]
    have hf₂ : 0 ≤ localConductorExponent c₂ := localConductorExponent_nonneg hc₂
    rw [hf₁, min_eq_left hf₂]
    simp [pairMinSlope]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hf₁ : 0 ≤ localConductorExponent c₁ := localConductorExponent_nonneg hc₁
      have hf₂ : localConductorExponent c₂ = 0 := by simp [localConductorExponent]
      rw [hf₂, min_eq_right hf₁]
      simp [pairMinSlope]
    · have hne_n : (univ : Finset (Fin n)).Nonempty := by
        rw [univ_nonempty_iff]
        exact Fin.pos_iff_nonempty.mp hn
      have hne_m : (univ : Finset (Fin m)).Nonempty := by
        rw [univ_nonempty_iff]
        exact Fin.pos_iff_nonempty.mp hm
      obtain ⟨i₀, _, hi₀⟩ := exists_max_image univ c₁ hne_n
      obtain ⟨j₀, _, hj₀⟩ := exists_max_image univ c₂ hne_m
      have hterm_nn : ∀ i j, 0 ≤ pairMinSlope c₁ c₂ (i, j) := fun i j ↦
        le_min (hc₁ i) (hc₂ j)
      rcases le_total (c₁ i₀) (c₂ j₀) with hle | hge
      · have hcol : ∀ i : Fin n, pairMinSlope c₁ c₂ (i, j₀) = c₁ i := fun i ↦ by
          unfold pairMinSlope
          exact min_eq_left (le_trans (hi₀ i (mem_univ i)) hle)
        have hsum_col : localConductorExponent c₁ ≤
            ∑ i : Fin n, ∑ j : Fin m, pairMinSlope c₁ c₂ (i, j) := by
          unfold localConductorExponent
          refine sum_le_sum (fun i _ ↦ ?_)
          rw [← hcol i]
          exact single_le_sum (fun j _ ↦ hterm_nn i j) (mem_univ j₀)
        exact le_trans (min_le_left _ _) hsum_col
      · have hrow : ∀ j : Fin m, pairMinSlope c₁ c₂ (i₀, j) = c₂ j := fun j ↦ by
          unfold pairMinSlope
          exact min_eq_right (le_trans (hj₀ j (mem_univ j)) hge)
        have hsum_row : localConductorExponent c₂ ≤
            ∑ i : Fin n, ∑ j : Fin m, pairMinSlope c₁ c₂ (i, j) := by
          have h1 : localConductorExponent c₂ = ∑ j : Fin m, pairMinSlope c₁ c₂ (i₀, j) := by
            unfold localConductorExponent
            exact sum_congr rfl (fun j _ ↦ (hrow j).symm)
          rw [h1]
          exact single_le_sum
            (fun i _ ↦ sum_nonneg (fun j _ ↦ hterm_nn i j))
            (mem_univ i₀)
        exact le_trans (min_le_right _ _) hsum_row

/-- Sharp upper bound on `pairUpperConductorExponent`:
$F_{\max}(c_1, c_2) \le m f(c_1) + n f(c_2) - \min(f(c_1), f(c_2))$. -/
theorem pairUpperConductorExponent_le_sharp {n m : ℕ} {c₁ : Fin n → ℝ} {c₂ : Fin m → ℝ}
    (hc₁ : ∀ i, 0 ≤ c₁ i) (hc₂ : ∀ j, 0 ≤ c₂ j) :
    pairUpperConductorExponent c₁ c₂ ≤
      (m : ℝ) * localConductorExponent c₁ + (n : ℝ) * localConductorExponent c₂ -
        min (localConductorExponent c₁) (localConductorExponent c₂) := by
  have hid := pairUpperConductorExponent_add_sum_min c₁ c₂
  have hov := min_localConductorExponent_le_sum_min hc₁ hc₂
  linarith

/-- Unconditional linear upper bound $F_{\max}(c_1, c_2) \le m f(c_1) + n f(c_2)$. -/
theorem pairUpperConductorExponent_le_linear {n m : ℕ} {c₁ : Fin n → ℝ} {c₂ : Fin m → ℝ}
    (hc₁ : ∀ i, 0 ≤ c₁ i) (hc₂ : ∀ j, 0 ≤ c₂ j) :
    pairUpperConductorExponent c₁ c₂ ≤
      (m : ℝ) * localConductorExponent c₁ + (n : ℝ) * localConductorExponent c₂ := by
  have hsh := pairUpperConductorExponent_le_sharp hc₁ hc₂
  have hmin : 0 ≤ min (localConductorExponent c₁) (localConductorExponent c₂) :=
    le_min (localConductorExponent_nonneg hc₁) (localConductorExponent_nonneg hc₂)
  linarith

/-- **Bushnell–Henniart sharp local conductor exponent bound**: for any pair conductor profile
`c₁₂` bounded pointwise by `max (c₁ i) (c₂ j)`,
$\sum_{i, j} c_{12}(i, j) \le m f(c_1) + n f(c_2) - \min(f(c_1), f(c_2))$. -/
theorem bushnell_henniart_local_exponent_sharp {n m : ℕ} {c₁ : Fin n → ℝ} {c₂ : Fin m → ℝ}
    {c₁₂ : Fin n × Fin m → ℝ} (hc₁ : ∀ i, 0 ≤ c₁ i) (hc₂ : ∀ j, 0 ≤ c₂ j)
    (hub : ∀ i j, c₁₂ (i, j) ≤ max (c₁ i) (c₂ j)) :
    (∑ p : Fin n × Fin m, c₁₂ p) ≤
      (m : ℝ) * localConductorExponent c₁ + (n : ℝ) * localConductorExponent c₂ -
        min (localConductorExponent c₁) (localConductorExponent c₂) := by
  have hdom : (∑ p : Fin n × Fin m, c₁₂ p) ≤ pairUpperConductorExponent c₁ c₂ := by
    rw [Fintype.sum_prod_type]
    unfold pairUpperConductorExponent pairMaxSlope
    refine sum_le_sum (fun i _ ↦ ?_)
    exact sum_le_sum (fun j _ ↦ hub i j)
  exact le_trans hdom (pairUpperConductorExponent_le_sharp hc₁ hc₂)

/-- **Bushnell–Henniart linear local conductor exponent bound**:
$\sum_{i, j} c_{12}(i, j) \le m f(c_1) + n f(c_2)$ across all ranks $n, m \ge 0$. -/
theorem bushnell_henniart_local_exponent_le {n m : ℕ} {c₁ : Fin n → ℝ} {c₂ : Fin m → ℝ}
    {c₁₂ : Fin n × Fin m → ℝ} (hc₁ : ∀ i, 0 ≤ c₁ i) (hc₂ : ∀ j, 0 ≤ c₂ j)
    (hub : ∀ i j, c₁₂ (i, j) ≤ max (c₁ i) (c₂ j)) :
    (∑ p : Fin n × Fin m, c₁₂ p) ≤
      (m : ℝ) * localConductorExponent c₁ + (n : ℝ) * localConductorExponent c₂ := by
  have hsh := bushnell_henniart_local_exponent_sharp hc₁ hc₂ hub
  have hmin : 0 ≤ min (localConductorExponent c₁) (localConductorExponent c₂) :=
    le_min (localConductorExponent_nonneg hc₁) (localConductorExponent_nonneg hc₂)
  linarith

/-- Sharp local multiplicative conductor inequality in base $q \ge 1$. -/
theorem bushnell_henniart_local_rpow_sharp_le {n m : ℕ} {c₁ : Fin n → ℝ} {c₂ : Fin m → ℝ}
    {c₁₂ : Fin n × Fin m → ℝ} {q : ℝ} (hq : 1 ≤ q) (hc₁ : ∀ i, 0 ≤ c₁ i)
    (hc₂ : ∀ j, 0 ≤ c₂ j) (hub : ∀ i j, c₁₂ (i, j) ≤ max (c₁ i) (c₂ j)) :
    q ^ (∑ p : Fin n × Fin m, c₁₂ p) ≤
      q ^ ((m : ℝ) * localConductorExponent c₁ + (n : ℝ) * localConductorExponent c₂ -
        min (localConductorExponent c₁) (localConductorExponent c₂)) :=
  Real.rpow_le_rpow_of_exponent_le hq (bushnell_henniart_local_exponent_sharp hc₁ hc₂ hub)

/-- **Bushnell–Henniart local multiplicative conductor inequality**: for every $q \ge 1$,
$q^{\sum_{i, j} c_{12}(i, j)} \le (q^{f(c_1)})^m (q^{f(c_2)})^n$. -/
theorem bushnell_henniart_local_rpow_le {n m : ℕ} {c₁ : Fin n → ℝ} {c₂ : Fin m → ℝ}
    {c₁₂ : Fin n × Fin m → ℝ} {q : ℝ} (hq : 1 ≤ q) (hc₁ : ∀ i, 0 ≤ c₁ i)
    (hc₂ : ∀ j, 0 ≤ c₂ j) (hub : ∀ i j, c₁₂ (i, j) ≤ max (c₁ i) (c₂ j)) :
    q ^ (∑ p : Fin n × Fin m, c₁₂ p) ≤
      (q ^ localConductorExponent c₁) ^ m * (q ^ localConductorExponent c₂) ^ n := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hexp := Real.rpow_le_rpow_of_exponent_le hq
    (bushnell_henniart_local_exponent_le hc₁ hc₂ hub)
  have hrhs : q ^ ((m : ℝ) * localConductorExponent c₁ + (n : ℝ) * localConductorExponent c₂) =
      (q ^ localConductorExponent c₁) ^ m * (q ^ localConductorExponent c₂) ^ n := by
    rw [Real.rpow_add hq0, mul_comm (m : ℝ), mul_comm (n : ℝ),
      Real.rpow_mul hq0.le, Real.rpow_mul hq0.le, Real.rpow_natCast, Real.rpow_natCast]
  rw [← hrhs]
  exact hexp

/-! ### Exact local equality in unramified and disjoint-slope regimes -/

/-- Exact characterization of when $F_{\max}(c_1, c_2) = m f(c_1) + n f(c_2)$: for nonnegative
profiles, linear equality holds if and only if at least one profile is identically zero. -/
theorem pairUpperConductorExponent_eq_linear_iff {n m : ℕ} {c₁ : Fin n → ℝ} {c₂ : Fin m → ℝ}
    (hc₁ : ∀ i, 0 ≤ c₁ i) (hc₂ : ∀ j, 0 ≤ c₂ j) :
    pairUpperConductorExponent c₁ c₂ =
        (m : ℝ) * localConductorExponent c₁ + (n : ℝ) * localConductorExponent c₂ ↔
      (∀ i, c₁ i = 0) ∨ (∀ j, c₂ j = 0) := by
  have hid := pairUpperConductorExponent_add_sum_min c₁ c₂
  have hiff_sum : pairUpperConductorExponent c₁ c₂ =
      (m : ℝ) * localConductorExponent c₁ + (n : ℝ) * localConductorExponent c₂ ↔
        (∑ i : Fin n, ∑ j : Fin m, pairMinSlope c₁ c₂ (i, j)) = 0 := by
    constructor
    · intro heq
      linarith
    · intro hsum
      linarith
  rw [hiff_sum]
  have hnn : ∀ i : Fin n, 0 ≤ ∑ j : Fin m, pairMinSlope c₁ c₂ (i, j) := fun i ↦
    sum_nonneg (fun j _ ↦ le_min (hc₁ i) (hc₂ j))
  rw [sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnn i)]
  constructor
  · intro hall
    by_cases h1 : ∀ i, c₁ i = 0
    · exact Or.inl h1
    · push Not at h1
      obtain ⟨i₀, hi₀⟩ := h1
      right
      intro j
      have hrow := hall i₀ (mem_univ i₀)
      unfold pairMinSlope at hrow
      rw [sum_eq_zero_iff_of_nonneg (fun j' _ ↦ le_min (hc₁ i₀) (hc₂ j'))] at hrow
      have hmin0 : min (c₁ i₀) (c₂ j) = 0 := hrow j (mem_univ j)
      have hpos : 0 < c₁ i₀ := lt_of_le_of_ne (hc₁ i₀) (Ne.symm hi₀)
      rcases min_cases (c₁ i₀) (c₂ j) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
      · linarith
      · linarith
  · rintro (h1 | h2)
    · intro i _
      refine sum_eq_zero (fun j _ ↦ ?_)
      unfold pairMinSlope
      simp [h1 i, hc₂ j]
    · intro i _
      refine sum_eq_zero (fun j _ ↦ ?_)
      unfold pairMinSlope
      simp [h2 j, hc₁ i]

/-- In the disjoint-slope regime ($c_{1,i} \neq c_{2,j}$ for all $i, j$), the ultrametric
non-cancellation rule forces $\sum_{i, j} c_{12}(i, j) = F_{\max}(c_1, c_2)$. -/
theorem bushnell_henniart_eq_of_disjoint_slopes {n m : ℕ} {c₁ : Fin n → ℝ} {c₂ : Fin m → ℝ}
    {c₁₂ : Fin n × Fin m → ℝ} (hdisj : ∀ i j, c₁ i ≠ c₂ j)
    (hultr : ∀ i j, c₁ i ≠ c₂ j → c₁₂ (i, j) = max (c₁ i) (c₂ j)) :
    (∑ p : Fin n × Fin m, c₁₂ p) = pairUpperConductorExponent c₁ c₂ := by
  rw [Fintype.sum_prod_type]
  unfold pairUpperConductorExponent pairMaxSlope
  refine sum_congr rfl (fun i _ ↦ ?_)
  exact sum_congr rfl (fun j _ ↦ hultr i j (hdisj i j))

/-- Exact local conductor exponent equality when the right factor is unramified ($c_2 = 0$). -/
theorem bushnell_henniart_eq_of_unramified_right {n m : ℕ} {c₁ : Fin n → ℝ} {c₂ : Fin m → ℝ}
    {c₁₂ : Fin n × Fin m → ℝ} (hc₁ : ∀ i, 0 ≤ c₁ i) (hc₂ : ∀ j, c₂ j = 0)
    (hnonneg : ∀ i j, 0 ≤ c₁₂ (i, j)) (hub : ∀ i j, c₁₂ (i, j) ≤ max (c₁ i) (c₂ j))
    (hultr : ∀ i j, c₁ i ≠ c₂ j → c₁₂ (i, j) = max (c₁ i) (c₂ j)) :
    (∑ p : Fin n × Fin m, c₁₂ p) =
      (m : ℝ) * localConductorExponent c₁ + (n : ℝ) * localConductorExponent c₂ := by
  have hpt : ∀ i j, c₁₂ (i, j) = c₁ i := fun i j ↦ by
    by_cases h0 : c₁ i = 0
    · have hle : c₁₂ (i, j) ≤ 0 := by
        have hb := hub i j
        rw [h0, hc₂ j, max_self] at hb
        exact hb
      have hge : 0 ≤ c₁₂ (i, j) := hnonneg i j
      linarith
    · have hne : c₁ i ≠ c₂ j := by
        rw [hc₂ j]
        exact h0
      rw [hultr i j hne, hc₂ j, max_eq_left (hc₁ i)]
  have hf₂ : localConductorExponent c₂ = 0 := by
    unfold localConductorExponent
    exact sum_eq_zero (fun j _ ↦ hc₂ j)
  rw [Fintype.sum_prod_type, hf₂, mul_zero, add_zero]
  simp only [hpt, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  rfl

/-- Exact local conductor exponent equality when the left factor is unramified ($c_1 = 0$). -/
theorem bushnell_henniart_eq_of_unramified_left {n m : ℕ} {c₁ : Fin n → ℝ} {c₂ : Fin m → ℝ}
    {c₁₂ : Fin n × Fin m → ℝ} (hc₁ : ∀ i, c₁ i = 0) (hc₂ : ∀ j, 0 ≤ c₂ j)
    (hnonneg : ∀ i j, 0 ≤ c₁₂ (i, j)) (hub : ∀ i j, c₁₂ (i, j) ≤ max (c₁ i) (c₂ j))
    (hultr : ∀ i j, c₁ i ≠ c₂ j → c₁₂ (i, j) = max (c₁ i) (c₂ j)) :
    (∑ p : Fin n × Fin m, c₁₂ p) =
      (m : ℝ) * localConductorExponent c₁ + (n : ℝ) * localConductorExponent c₂ := by
  let swapC : Fin m × Fin n → ℝ := fun p ↦ c₁₂ (p.2, p.1)
  have hswap := bushnell_henniart_eq_of_unramified_right (c₁ := c₂) (c₂ := c₁) (c₁₂ := swapC)
    hc₂ hc₁ (fun j i ↦ hnonneg i j)
    (fun j i ↦ by
      rw [max_comm]
      exact hub i j)
    (fun j i hne ↦ by
      rw [max_comm]
      exact hultr i j hne.symm)
  have hsum_eq : (∑ p : Fin m × Fin n, swapC p) = ∑ p : Fin n × Fin m, c₁₂ p := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
  linarith

/-- Exact local multiplicative conductor equality when the right factor is unramified ($c_2 = 0$).
-/
theorem bushnell_henniart_local_rpow_eq_of_unramified_right {n m : ℕ} {c₁ : Fin n → ℝ}
    {c₂ : Fin m → ℝ} {c₁₂ : Fin n × Fin m → ℝ} {q : ℝ} (hq : 0 < q) (hc₁ : ∀ i, 0 ≤ c₁ i)
    (hc₂ : ∀ j, c₂ j = 0) (hnonneg : ∀ i j, 0 ≤ c₁₂ (i, j))
    (hub : ∀ i j, c₁₂ (i, j) ≤ max (c₁ i) (c₂ j))
    (hultr : ∀ i j, c₁ i ≠ c₂ j → c₁₂ (i, j) = max (c₁ i) (c₂ j)) :
    q ^ (∑ p : Fin n × Fin m, c₁₂ p) =
      (q ^ localConductorExponent c₁) ^ m * (q ^ localConductorExponent c₂) ^ n := by
  rw [bushnell_henniart_eq_of_unramified_right hc₁ hc₂ hnonneg hub hultr, Real.rpow_add hq,
    mul_comm (m : ℝ), mul_comm (n : ℝ), Real.rpow_mul hq.le, Real.rpow_mul hq.le,
    Real.rpow_natCast, Real.rpow_natCast]

/-! ### Contragredient conductor cancellation in higher rank -/

/-- Universal contragredient upper bound: if $\widetilde{c}_i = c_i \ge 0$, then every pair profile
bounded by $\max(c_i, \widetilde{c}_j)$ has total exponent at most $(2n - 1) f(c)$. -/
theorem bushnell_henniart_contragredient_le {n : ℕ} {c cDual : Fin n → ℝ}
    {c₁₂ : Fin n × Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (hdual : ∀ i, cDual i = c i)
    (hub : ∀ i j, c₁₂ (i, j) ≤ max (c i) (cDual j)) :
    (∑ p : Fin n × Fin n, c₁₂ p) ≤ (2 * (n : ℝ) - 1) * localConductorExponent c := by
  have hcDual : ∀ i, 0 ≤ cDual i := fun i ↦ by
    rw [hdual i]
    exact hc i
  have hsh := bushnell_henniart_local_exponent_sharp hc hcDual hub
  have hfeq : localConductorExponent cDual = localConductorExponent c := by
    unfold localConductorExponent
    exact sum_congr rfl (fun i _ ↦ hdual i)
  rw [hfeq, min_self] at hsh
  linarith

/-- Strict contragredient drop: whenever $f(c) > 0$, $f(\pi \times \widetilde{\pi}) < 2 n f(c)$. -/
theorem bushnell_henniart_contragredient_strict_lt {n : ℕ} {c cDual : Fin n → ℝ}
    {c₁₂ : Fin n × Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (hpos : 0 < localConductorExponent c)
    (hdual : ∀ i, cDual i = c i) (hub : ∀ i j, c₁₂ (i, j) ≤ max (c i) (cDual j)) :
    (∑ p : Fin n × Fin n, c₁₂ p) ≤ (2 * (n : ℝ) - 1) * localConductorExponent c ∧
      (∑ p : Fin n × Fin n, c₁₂ p) < 2 * (n : ℝ) * localConductorExponent c := by
  have hle := bushnell_henniart_contragredient_le hc hdual hub
  exact ⟨hle, by linarith⟩

/-- Splitting off the diagonal identifies `contragredientOffDiagConductor c` with
`pairUpperConductorExponent c c - localConductorExponent c`. -/
theorem contragredientOffDiagConductor_eq_sub {n : ℕ} (c : Fin n → ℝ) :
    contragredientOffDiagConductor c =
      pairUpperConductorExponent c c - localConductorExponent c := by
  unfold contragredientOffDiagConductor pairUpperConductorExponent localConductorExponent
  have hsplit : ∀ i : Fin n,
      (∑ j : Fin n, pairMaxSlope c c (i, j)) =
        (∑ j : Fin n, if i = j then 0 else pairMaxSlope c c (i, j)) + c i := fun i ↦ by
    have hfn : (fun j : Fin n ↦ pairMaxSlope c c (i, j)) =
        fun j : Fin n ↦
          (if i = j then 0 else pairMaxSlope c c (i, j)) + (if i = j then c i else 0) := by
      funext j
      by_cases hij : i = j
      · subst hij
        simp [pairMaxSlope]
      · simp [hij]
    rw [hfn, sum_add_distrib]
    simp [sum_ite_eq]
  simp only [hsplit, sum_add_distrib]
  ring

/-- Diagonal-cancelled contragredient bound: $F_{\mathrm{off}}(c) \le 2(n - 1) f(c)$. -/
theorem contragredientOffDiagConductor_le {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    contragredientOffDiagConductor c ≤ 2 * ((n : ℝ) - 1) * localConductorExponent c := by
  rw [contragredientOffDiagConductor_eq_sub]
  have hsh := pairUpperConductorExponent_le_sharp hc hc
  rw [min_self] at hsh
  linarith

/-- Strict inequality $F_{\mathrm{off}}(c) < (2n - 1) f(c)$ whenever $f(c) > 0$. -/
theorem contragredientOffDiagConductor_strict_lt {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hpos : 0 < localConductorExponent c) :
    contragredientOffDiagConductor c < (2 * (n : ℝ) - 1) * localConductorExponent c := by
  have hle := contragredientOffDiagConductor_le hc
  linarith

/-! ### Section 2: Global Euler-product arithmetic conductor bounds and coprime exactness -/

/-- Real-valued global finite-place arithmetic conductor $\prod_{v \in S} q_v^{f_v}$. -/
noncomputable def globalArithmeticConductor {ι : Type*} (S : Finset ι) (q f : ι → ℝ) : ℝ :=
  ∏ v ∈ S, (q v) ^ (f v)

/-- Natural-number global finite-place arithmetic conductor $\prod_{v \in S} q_v^{f_v}$. -/
def globalArithmeticConductorNat {ι : Type*} (S : Finset ι) (q f : ι → ℕ) : ℕ :=
  ∏ v ∈ S, (q v) ^ (f v)

/-- When $q_v \ge 1$ and $f_v \ge 0$ across $S$, the global arithmetic conductor is at least $1$.
-/
theorem one_le_globalArithmeticConductor {ι : Type*} (S : Finset ι) {q f : ι → ℝ}
    (hq : ∀ v ∈ S, 1 ≤ q v) (hf : ∀ v ∈ S, 0 ≤ f v) :
    1 ≤ globalArithmeticConductor S q f := by
  unfold globalArithmeticConductor
  exact Finset.one_le_prod₀ (fun v hv ↦ Real.one_le_rpow (hq v hv) (hf v hv))

/-- Strict positivity of `globalArithmeticConductor` whenever $q_v > 0$ across $S$. -/
theorem globalArithmeticConductor_pos {ι : Type*} (S : Finset ι) {q : ι → ℝ}
    (hq : ∀ v ∈ S, 0 < q v) (f : ι → ℝ) :
    0 < globalArithmeticConductor S q f := by
  unfold globalArithmeticConductor
  exact Finset.prod_pos (fun v hv ↦ Real.rpow_pos_of_pos (hq v hv) (f v))

/-- **Global Euler-product Bushnell–Henniart bound (real exponents)**: if $q_v \ge 2$ and
$f_{12, v} \le m f_{1, v} + n f_{2, v}$ for every $v \in S$, then
$\prod_{v \in S} q_v^{f_{12, v}} \le (\prod_{v \in S} q_v^{f_{1, v}})^m
(\prod_{v \in S} q_v^{f_{2, v}})^n$. -/
theorem globalArithmeticConductor_pair_le {ι : Type*} (S : Finset ι) (n m : ℕ)
    {q f₁ f₂ f₁₂ : ι → ℝ} (hq : ∀ v ∈ S, 2 ≤ q v)
    (hf : ∀ v ∈ S, f₁₂ v ≤ (m : ℝ) * f₁ v + (n : ℝ) * f₂ v) :
    globalArithmeticConductor S q f₁₂ ≤
      globalArithmeticConductor S q f₁ ^ m * globalArithmeticConductor S q f₂ ^ n := by
  unfold globalArithmeticConductor
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · have hq0 : 0 < q v := by linarith [hq v hv]
    exact (Real.rpow_pos_of_pos hq0 (f₁₂ v)).le
  · have hq1 : 1 ≤ q v := by linarith [hq v hv]
    have hq0 : 0 < q v := by linarith [hq v hv]
    have hle := Real.rpow_le_rpow_of_exponent_le hq1 (hf v hv)
    have hrhs : (q v) ^ ((m : ℝ) * f₁ v + (n : ℝ) * f₂ v) =
        ((q v) ^ (f₁ v)) ^ m * ((q v) ^ (f₂ v)) ^ n := by
      rw [Real.rpow_add hq0, mul_comm (m : ℝ), mul_comm (n : ℝ), Real.rpow_mul hq0.le,
        Real.rpow_mul hq0.le, Real.rpow_natCast, Real.rpow_natCast]
    rw [← hrhs]
    exact hle

/-- **Global Euler-product exactness on coprime ramification supports (real exponents)**. -/
theorem globalArithmeticConductor_pair_eq_of_coprime_support {ι : Type*} (S : Finset ι) (n m : ℕ)
    {q f₁ f₂ f₁₂ : ι → ℝ} (hq : ∀ v ∈ S, 0 < q v)
    (hcop : ∀ v ∈ S, f₁ v = 0 ∨ f₂ v = 0)
    (heq_r : ∀ v ∈ S, f₂ v = 0 → f₁₂ v = (m : ℝ) * f₁ v)
    (heq_l : ∀ v ∈ S, f₁ v = 0 → f₁₂ v = (n : ℝ) * f₂ v) :
    globalArithmeticConductor S q f₁₂ =
      globalArithmeticConductor S q f₁ ^ m * globalArithmeticConductor S q f₂ ^ n := by
  unfold globalArithmeticConductor
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl (fun v hv ↦ ?_)
  have hq0 : 0 < q v := hq v hv
  have hf_eq : f₁₂ v = (m : ℝ) * f₁ v + (n : ℝ) * f₂ v := by
    rcases hcop v hv with h1 | h2
    · rw [heq_l v hv h1, h1, mul_zero, zero_add]
    · rw [heq_r v hv h2, h2, mul_zero, add_zero]
  rw [hf_eq, Real.rpow_add hq0, mul_comm (m : ℝ), mul_comm (n : ℝ), Real.rpow_mul hq0.le,
    Real.rpow_mul hq0.le, Real.rpow_natCast, Real.rpow_natCast]

/-- **Integral global conductor divisibility**: in $\mathbb{N}$, local exponent bounds
$f_{12, v} \le m f_{1, v} + n f_{2, v}$ imply exact divisibility
$N_S(\pi_1 \times \pi_2) \mid N_S(\pi_1)^m N_S(\pi_2)^n$. -/
theorem globalArithmeticConductorNat_pair_dvd {ι : Type*} (S : Finset ι) (n m : ℕ) (q : ι → ℕ)
    {f₁ f₂ f₁₂ : ι → ℕ} (hf : ∀ v ∈ S, f₁₂ v ≤ m * f₁ v + n * f₂ v) :
    globalArithmeticConductorNat S q f₁₂ ∣
      globalArithmeticConductorNat S q f₁ ^ m * globalArithmeticConductorNat S q f₂ ^ n := by
  unfold globalArithmeticConductorNat
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ (fun v hv ↦ ?_)
  have hdvd : (q v) ^ (f₁₂ v) ∣ (q v) ^ (m * f₁ v + n * f₂ v) :=
    Nat.pow_dvd_pow (q v) (hf v hv)
  have hrhs : (q v) ^ (m * f₁ v + n * f₂ v) = ((q v) ^ (f₁ v)) ^ m * ((q v) ^ (f₂ v)) ^ n := by
    rw [pow_add, mul_comm m, mul_comm n, pow_mul, pow_mul]
  rw [← hrhs]
  exact hdvd

/-- **Integral global conductor inequality**: for residue cardinalities $q_v \ge 2$ across $S$,
$N_S(\pi_1 \times \pi_2) \le N_S(\pi_1)^m N_S(\pi_2)^n$ in $\mathbb{N}$. -/
theorem globalArithmeticConductorNat_pair_le {ι : Type*} (S : Finset ι) (n m : ℕ)
    {q f₁ f₂ f₁₂ : ι → ℕ} (hq : ∀ v ∈ S, 2 ≤ q v)
    (hf : ∀ v ∈ S, f₁₂ v ≤ m * f₁ v + n * f₂ v) :
    globalArithmeticConductorNat S q f₁₂ ≤
      globalArithmeticConductorNat S q f₁ ^ m * globalArithmeticConductorNat S q f₂ ^ n := by
  have hdvd := globalArithmeticConductorNat_pair_dvd S n m q hf
  have hpos : 0 < globalArithmeticConductorNat S q f₁ ^ m *
      globalArithmeticConductorNat S q f₂ ^ n := by
    unfold globalArithmeticConductorNat
    have hp : ∀ f : ι → ℕ, 0 < ∏ v ∈ S, (q v) ^ (f v) := fun f ↦
      Finset.prod_pos (fun v hv ↦ by
        have hqv : 2 ≤ q v := hq v hv
        exact Nat.pow_pos (by omega))
    exact Nat.mul_pos (Nat.pow_pos (hp f₁)) (Nat.pow_pos (hp f₂))
  exact Nat.le_of_dvd hpos hdvd

/-- **Integral global conductor exactness on coprime ramification supports**. -/
theorem globalArithmeticConductorNat_pair_eq_of_coprime_support {ι : Type*} (S : Finset ι)
    (n m : ℕ) (q : ι → ℕ) {f₁ f₂ f₁₂ : ι → ℕ} (hcop : ∀ v ∈ S, f₁ v = 0 ∨ f₂ v = 0)
    (heq_r : ∀ v ∈ S, f₂ v = 0 → f₁₂ v = m * f₁ v)
    (heq_l : ∀ v ∈ S, f₁ v = 0 → f₁₂ v = n * f₂ v) :
    globalArithmeticConductorNat S q f₁₂ =
      globalArithmeticConductorNat S q f₁ ^ m * globalArithmeticConductorNat S q f₂ ^ n := by
  unfold globalArithmeticConductorNat
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl (fun v hv ↦ ?_)
  have hf_eq : f₁₂ v = m * f₁ v + n * f₂ v := by
    rcases hcop v hv with h1 | h2
    · rw [heq_l v hv h1, h1, mul_zero, zero_add]
    · rw [heq_r v hv h2, h2, mul_zero, add_zero]
  rw [hf_eq, pow_add, mul_comm m, mul_comm n, pow_mul, pow_mul]

/-! ### Section 3: Archimedean and global Iwaniec–Sarnak analytic conductors -/

/-- The Iwaniec–Sarnak archimedean analytic conductor
$C_\infty(\mu, t) = \prod_{i=1}^n (3 + \lVert t + \mu_i \rVert)$ of a rank-$n$ spectral parameter
tuple $\mu : \mathrm{Fin}\,n \to \mathbb{C}$ at height $t \in \mathbb{R}$. -/
noncomputable def archimedeanConductor {n : ℕ} (μ : Fin n → ℂ) (t : ℝ) : ℝ :=
  ∏ i : Fin n, (3 + ‖(t : ℂ) + μ i‖)

/-- Tensor-product spectral parameter tuple $\mu_1 \otimes \mu_2 : \mathrm{Fin}\,(n m) \to
\mathbb{C}$ indexed via `finProdFinEquiv`. -/
def tensorArchParameters {n m : ℕ} (μ₁ : Fin n → ℂ) (μ₂ : Fin m → ℂ) (k : Fin (n * m)) : ℂ :=
  μ₁ (finProdFinEquiv.symm k).1 + μ₂ (finProdFinEquiv.symm k).2

/-- Rankin–Selberg archimedean analytic conductor
$C_\infty(\mu_1 \otimes \mu_2, t) = \prod_{i=1}^n \prod_{j=1}^m (3 + \lVert t + \mu_{1,i} +
\mu_{2,j} \rVert)$. -/
noncomputable def rankinSelbergArchConductor {n m : ℕ} (μ₁ : Fin n → ℂ) (μ₂ : Fin m → ℂ)
    (t : ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin m, (3 + ‖(t : ℂ) + μ₁ i + μ₂ j‖)

/-- Global Iwaniec–Sarnak analytic conductor $C(N, \mu, t) = N \cdot C_\infty(\mu, t)$. -/
noncomputable def globalAnalyticConductor {n : ℕ} (N : ℝ) (μ : Fin n → ℂ) (t : ℝ) : ℝ :=
  N * archimedeanConductor μ t

/-- Full Legendre-split real-gamma shift multiset $\mathcal{M}_{\mathbb{R}}(d) +
\mathcal{M}_{\mathbb{C}}(d) + \{\!\{\nu + 1 : \nu \in \mathcal{M}_{\mathbb{C}}(d)\}\!\}$ of a
`TauCeti.LFunctions.AnalyticLFunctionData` record. -/
def gammaShiftMultiset (d : TauCeti.LFunctions.AnalyticLFunctionData) : Multiset ℂ :=
  d.gammaR + d.gammaC + d.gammaC.map (· + 1)

/-- Explicit double-product formula for `rankinSelbergArchConductor`. -/
theorem rankinSelbergArchConductor_def {n m : ℕ} (μ₁ : Fin n → ℂ) (μ₂ : Fin m → ℂ)
    (t : ℝ) :
    rankinSelbergArchConductor μ₁ μ₂ t =
      ∏ i : Fin n, ∏ j : Fin m, (3 + ‖(t : ℂ) + μ₁ i + μ₂ j‖) :=
  rfl

/-- Tight unit-offset submultiplicativity $1 + \lVert a + b \rVert \le (1 + \lVert a \rVert)
(1 + \lVert b \rVert)$ on $\mathbb{C}$. -/
theorem one_add_norm_add_le (a b : ℂ) :
    1 + ‖a + b‖ ≤ (1 + ‖a‖) * (1 + ‖b‖) := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have ha : 0 ≤ ‖a‖ := norm_nonneg a
  have hb : 0 ≤ ‖b‖ := norm_nonneg b
  nlinarith

/-- Sharp $+3$-offset factor submultiplicativity:
$3\,(3 + \lVert t + a + b \rVert) \le (3 + \lVert t + a \rVert)(3 + \lVert b \rVert)$. -/
theorem three_mul_three_add_norm_add_le (a b t : ℂ) :
    3 * (3 + ‖t + a + b‖) ≤ (3 + ‖t + a‖) * (3 + ‖b‖) := by
  have htri : ‖t + a + b‖ ≤ ‖t + a‖ + ‖b‖ := norm_add_le (t + a) b
  have hta : 0 ≤ ‖t + a‖ := norm_nonneg (t + a)
  have hb : 0 ≤ ‖b‖ := norm_nonneg b
  nlinarith

/-- Standard $+3$-offset factor submultiplicativity:
$3 + \lVert t + a + b \rVert \le (3 + \lVert t + a \rVert)(3 + \lVert b \rVert)$. -/
theorem three_add_norm_add_le (a b t : ℂ) :
    3 + ‖t + a + b‖ ≤ (3 + ‖t + a‖) * (3 + ‖b‖) := by
  have h3 := three_mul_three_add_norm_add_le a b t
  have hpos : 0 ≤ ‖t + a + b‖ := norm_nonneg (t + a + b)
  linarith

/-- Single-factor height separation $3 + \lVert t + \mu \rVert \le (3 + \lVert \mu \rVert)
(1 + \lvert t \rvert)$. -/
theorem three_add_norm_shift_le_height (μ : ℂ) (t : ℝ) :
    3 + ‖(t : ℂ) + μ‖ ≤ (3 + ‖μ‖) * (1 + |t|) := by
  have htri : ‖(t : ℂ) + μ‖ ≤ ‖(t : ℂ)‖ + ‖μ‖ := norm_add_le (t : ℂ) μ
  rw [Complex.norm_real, Real.norm_eq_abs] at htri
  have ht : 0 ≤ |t| := abs_nonneg t
  have hμ : 0 ≤ ‖μ‖ := norm_nonneg μ
  nlinarith

/-- Every rank-$n$ archimedean conductor satisfies $3^n \le C_\infty(\mu, t)$. -/
theorem three_pow_le_archimedeanConductor {n : ℕ} (μ : Fin n → ℂ) (t : ℝ) :
    (3 : ℝ) ^ n ≤ archimedeanConductor μ t := by
  unfold archimedeanConductor
  have hconst : ((3 : ℝ) ^ n) = ∏ _i : Fin n, (3 : ℝ) := by
    simp
  rw [hconst]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
    (fun i _ ↦ le_add_of_nonneg_right (norm_nonneg ((t : ℂ) + μ i)))

/-- Every archimedean conductor is at least $1$, across all ranks $n \ge 0$. -/
theorem one_le_archimedeanConductor {n : ℕ} (μ : Fin n → ℂ) (t : ℝ) :
    1 ≤ archimedeanConductor μ t := by
  have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  exact le_trans h1 (three_pow_le_archimedeanConductor μ t)

/-- Strict positivity of `archimedeanConductor`. -/
theorem archimedeanConductor_pos {n : ℕ} (μ : Fin n → ℂ) (t : ℝ) :
    0 < archimedeanConductor μ t :=
  lt_of_lt_of_le zero_lt_one (one_le_archimedeanConductor μ t)

/-- Spectral shift equivariance $C_\infty(\mu, t + u) = C_\infty(\mu + u, t)$. -/
theorem archimedeanConductor_shift {n : ℕ} (μ : Fin n → ℂ) (t u : ℝ) :
    archimedeanConductor μ (t + u) = archimedeanConductor (fun i ↦ μ i + (u : ℂ)) t := by
  unfold archimedeanConductor
  refine prod_congr rfl (fun i _ ↦ ?_)
  congr 2
  push_cast
  ring

/-- Simultaneous negation symmetry $C_\infty(-\mu, -t) = C_\infty(\mu, t)$. -/
theorem archimedeanConductor_neg_parameters {n : ℕ} (μ : Fin n → ℂ) (t : ℝ) :
    archimedeanConductor (fun i ↦ -μ i) (-t) = archimedeanConductor μ t := by
  unfold archimedeanConductor
  refine prod_congr rfl (fun i _ ↦ ?_)
  have hneg : ((-t : ℝ) : ℂ) + -μ i = -((t : ℂ) + μ i) := by
    push_cast
    ring
  rw [hneg, norm_neg]

/-- Complex-conjugation invariance $C_\infty(\overline{\mu}, t) = C_\infty(\mu, t)$ for real
heights $t \in \mathbb{R}$. -/
theorem archimedeanConductor_conj_parameters {n : ℕ} (μ : Fin n → ℂ) (t : ℝ) :
    archimedeanConductor (fun i ↦ starRingEnd ℂ (μ i)) t = archimedeanConductor μ t := by
  unfold archimedeanConductor
  refine prod_congr rfl (fun i _ ↦ ?_)
  have hconj : (t : ℂ) + starRingEnd ℂ (μ i) = starRingEnd ℂ ((t : ℂ) + μ i) := by
    simp
  rw [hconj, RCLike.norm_conj]

/-- Weyl-group / coordinate-permutation invariance $C_\infty(\mu \circ \sigma, t) =
C_\infty(\mu, t)$. -/
theorem archimedeanConductor_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ : Fin n → ℂ) (t : ℝ) :
    archimedeanConductor (μ ∘ σ) t = archimedeanConductor μ t := by
  unfold archimedeanConductor
  exact Equiv.prod_comp σ (fun i ↦ 3 + ‖(t : ℂ) + μ i‖)

/-- Isobaric concatenation multiplicativity $C_\infty(\mu_1 \oplus \mu_2, t) =
C_\infty(\mu_1, t)\, C_\infty(\mu_2, t)$. -/
theorem archimedeanConductor_append {n₁ n₂ : ℕ} (μ₁ : Fin n₁ → ℂ) (μ₂ : Fin n₂ → ℂ) (t : ℝ) :
    archimedeanConductor (Fin.append μ₁ μ₂) t =
      archimedeanConductor μ₁ t * archimedeanConductor μ₂ t := by
  unfold archimedeanConductor
  rw [Fin.prod_univ_add]
  congr 1
  · refine prod_congr rfl (fun i _ ↦ ?_)
    simp [Fin.append_left]
  · refine prod_congr rfl (fun j _ ↦ ?_)
    simp [Fin.append_right]

/-- Separating height $t$ from spectral shifts at $0$:
$C_\infty(\mu, t) \le C_\infty(\mu, 0)\,(1 + \lvert t \rvert)^n$. -/
theorem archimedeanConductor_le_zero_mul_height {n : ℕ} (μ : Fin n → ℂ) (t : ℝ) :
    archimedeanConductor μ t ≤ archimedeanConductor μ 0 * (1 + |t|) ^ n := by
  unfold archimedeanConductor
  have hpow : (1 + |t|) ^ n = ∏ _i : Fin n, (1 + |t|) := by simp
  rw [hpow, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ ?_)
  simpa using three_add_norm_shift_le_height (μ i) t

/-- Reindexing `archimedeanConductor (tensorArchParameters μ₁ μ₂) t` yields
`rankinSelbergArchConductor μ₁ μ₂ t`. -/
theorem archimedeanConductor_tensor_eq {n m : ℕ} (μ₁ : Fin n → ℂ) (μ₂ : Fin m → ℂ) (t : ℝ) :
    archimedeanConductor (tensorArchParameters μ₁ μ₂) t =
      rankinSelbergArchConductor μ₁ μ₂ t := by
  unfold archimedeanConductor rankinSelbergArchConductor tensorArchParameters
  have hcomp := Equiv.prod_comp finProdFinEquiv.symm
    (fun p : Fin n × Fin m ↦ 3 + ‖(t : ℂ) + (μ₁ p.1 + μ₂ p.2)‖)
  rw [hcomp, Fintype.prod_prod_type]
  refine prod_congr rfl (fun i _ ↦ ?_)
  refine prod_congr rfl (fun j _ ↦ ?_)
  simp [add_assoc]

/-- Lower bound $3^{n m} \le C_\infty(\mu_1 \otimes \mu_2, t)$ across all ranks $n, m \ge 0$. -/
theorem three_pow_mul_le_rankinSelbergArchConductor {n m : ℕ} (μ₁ : Fin n → ℂ)
    (μ₂ : Fin m → ℂ) (t : ℝ) :
    (3 : ℝ) ^ (n * m) ≤ rankinSelbergArchConductor μ₁ μ₂ t := by
  rw [← archimedeanConductor_tensor_eq]
  exact three_pow_le_archimedeanConductor (tensorArchParameters μ₁ μ₂) t

/-- Lower bound $1 \le C_\infty(\mu_1 \otimes \mu_2, t)$ across all ranks $n, m \ge 0$. -/
theorem one_le_rankinSelbergArchConductor {n m : ℕ} (μ₁ : Fin n → ℂ) (μ₂ : Fin m → ℂ) (t : ℝ) :
    1 ≤ rankinSelbergArchConductor μ₁ μ₂ t := by
  rw [← archimedeanConductor_tensor_eq]
  exact one_le_archimedeanConductor (tensorArchParameters μ₁ μ₂) t

/-- Symmetry $C_\infty(\mu_1 \otimes \mu_2, t) = C_\infty(\mu_2 \otimes \mu_1, t)$. -/
theorem rankinSelbergArchConductor_comm {n m : ℕ} (μ₁ : Fin n → ℂ) (μ₂ : Fin m → ℂ) (t : ℝ) :
    rankinSelbergArchConductor μ₁ μ₂ t = rankinSelbergArchConductor μ₂ μ₁ t := by
  unfold rankinSelbergArchConductor
  rw [prod_comm]
  refine prod_congr rfl (fun j _ ↦ ?_)
  refine prod_congr rfl (fun i _ ↦ ?_)
  congr 2
  ring

/-- Sharp constant-improved archimedean Rankin–Selberg inequality:
$3^{n m}\, C_\infty(\mu_1 \otimes \mu_2, t) \le C_\infty(\mu_1, t)^m\, C_\infty(\mu_2, 0)^n$. -/
theorem three_pow_mul_rankinSelbergArchConductor_le_left {n m : ℕ} (μ₁ : Fin n → ℂ)
    (μ₂ : Fin m → ℂ) (t : ℝ) :
    (3 : ℝ) ^ (n * m) * rankinSelbergArchConductor μ₁ μ₂ t ≤
      archimedeanConductor μ₁ t ^ m * archimedeanConductor μ₂ 0 ^ n := by
  unfold rankinSelbergArchConductor archimedeanConductor
  have h3 : (3 : ℝ) ^ (n * m) = ∏ _i : Fin n, ∏ _j : Fin m, (3 : ℝ) := by
    rw [mul_comm n m, pow_mul]
    simp
  have hrhs1 : (∏ i : Fin n, (3 + ‖(t : ℂ) + μ₁ i‖)) ^ m =
      ∏ i : Fin n, ∏ _j : Fin m, (3 + ‖(t : ℂ) + μ₁ i‖) := by
    rw [← prod_pow]
    refine prod_congr rfl (fun i _ ↦ ?_)
    simp
  have hrhs2 : (∏ j : Fin m, (3 + ‖((0 : ℝ) : ℂ) + μ₂ j‖)) ^ n =
      ∏ _i : Fin n, ∏ j : Fin m, (3 + ‖μ₂ j‖) := by
    simp
  rw [h3, hrhs1, hrhs2, ← prod_mul_distrib, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (Finset.prod_nonneg fun _ _ ↦ by positivity)
  · rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ ?_)
    exact three_mul_three_add_norm_add_le (μ₁ i) (μ₂ j) (t : ℂ)

/-- **Left Iwaniec–Sarnak archimedean conductor inequality**:
$C_\infty(\mu_1 \otimes \mu_2, t) \le C_\infty(\mu_1, t)^m\, C_\infty(\mu_2, 0)^n$. -/
theorem rankinSelbergArchConductor_le_left {n m : ℕ} (μ₁ : Fin n → ℂ) (μ₂ : Fin m → ℂ) (t : ℝ) :
    rankinSelbergArchConductor μ₁ μ₂ t ≤
      archimedeanConductor μ₁ t ^ m * archimedeanConductor μ₂ 0 ^ n := by
  have hsh := three_pow_mul_rankinSelbergArchConductor_le_left μ₁ μ₂ t
  have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (n * m) := one_le_pow₀ (by norm_num)
  have hpos : 0 ≤ rankinSelbergArchConductor μ₁ μ₂ t :=
    le_trans zero_le_one (one_le_rankinSelbergArchConductor μ₁ μ₂ t)
  have hle : rankinSelbergArchConductor μ₁ μ₂ t ≤
      (3 : ℝ) ^ (n * m) * rankinSelbergArchConductor μ₁ μ₂ t :=
    le_mul_of_one_le_left hpos h1
  exact le_trans hle hsh

/-- **Right Iwaniec–Sarnak archimedean conductor inequality**:
$C_\infty(\mu_1 \otimes \mu_2, t) \le C_\infty(\mu_1, 0)^m\, C_\infty(\mu_2, t)^n$. -/
theorem rankinSelbergArchConductor_le_right {n m : ℕ} (μ₁ : Fin n → ℂ) (μ₂ : Fin m → ℂ) (t : ℝ) :
    rankinSelbergArchConductor μ₁ μ₂ t ≤
      archimedeanConductor μ₁ 0 ^ m * archimedeanConductor μ₂ t ^ n := by
  rw [rankinSelbergArchConductor_comm, mul_comm]
  exact rankinSelbergArchConductor_le_left μ₂ μ₁ t

/-- **Bounded-defect Langlands archimedean conductor bound**: when local archimedean tensor shifts
$\mu_{12}(i, j)$ deviate from $\mu_{1, i} + \mu_{2, j}$ by at most $K \ge 0$ (e.g. $K = 1$ for
discrete-series shifts), $\prod_{i, j} (3 + \lVert t + \mu_{12}(i, j) \rVert) \le
(1 + K / 3)^{n m}\, C_\infty(\mu_1, t)^m\, C_\infty(\mu_2, 0)^n$. -/
theorem rankinSelbergArchConductor_le_defect {n m : ℕ} {μ₁ : Fin n → ℂ} {μ₂ : Fin m → ℂ}
    {μ₁₂ : Fin n × Fin m → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hdef : ∀ i j, ‖μ₁₂ (i, j) - (μ₁ i + μ₂ j)‖ ≤ K) (t : ℝ) :
    (∏ p : Fin n × Fin m, (3 + ‖(t : ℂ) + μ₁₂ p‖)) ≤
      (1 + K / 3) ^ (n * m) * archimedeanConductor μ₁ t ^ m * archimedeanConductor μ₂ 0 ^ n := by
  rw [Fintype.prod_prod_type]
  unfold archimedeanConductor
  have hc : (1 + K / 3) ^ (n * m) = ∏ _i : Fin n, ∏ _j : Fin m, (1 + K / 3) := by
    rw [mul_comm n m, pow_mul]
    simp
  have hr1 : (∏ i : Fin n, (3 + ‖(t : ℂ) + μ₁ i‖)) ^ m =
      ∏ i : Fin n, ∏ _j : Fin m, (3 + ‖(t : ℂ) + μ₁ i‖) := by
    rw [← prod_pow]
    refine prod_congr rfl (fun i _ ↦ ?_)
    simp
  have hr2 : (∏ j : Fin m, (3 + ‖((0 : ℝ) : ℂ) + μ₂ j‖)) ^ n =
      ∏ _i : Fin n, ∏ j : Fin m, (3 + ‖μ₂ j‖) := by
    simp
  rw [hc, hr1, hr2, ← prod_mul_distrib, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) (fun i _ ↦ ?_)
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ ?_)
  have hsplit : (t : ℂ) + μ₁₂ (i, j) =
      ((t : ℂ) + μ₁ i) + μ₂ j + (μ₁₂ (i, j) - (μ₁ i + μ₂ j)) := by ring
  have htri1 : ‖(t : ℂ) + μ₁₂ (i, j)‖ ≤
      ‖((t : ℂ) + μ₁ i) + μ₂ j‖ + ‖μ₁₂ (i, j) - (μ₁ i + μ₂ j)‖ := by
    rw [hsplit]
    exact norm_add_le (((t : ℂ) + μ₁ i) + μ₂ j) (μ₁₂ (i, j) - (μ₁ i + μ₂ j))
  have htri2 : ‖((t : ℂ) + μ₁ i) + μ₂ j‖ ≤ ‖(t : ℂ) + μ₁ i‖ + ‖μ₂ j‖ :=
    norm_add_le ((t : ℂ) + μ₁ i) (μ₂ j)
  have hd := hdef i j
  have ha : 0 ≤ ‖(t : ℂ) + μ₁ i‖ := norm_nonneg ((t : ℂ) + μ₁ i)
  have hb : 0 ≤ ‖μ₂ j‖ := norm_nonneg (μ₂ j)
  have hKa : 0 ≤ K * ‖(t : ℂ) + μ₁ i‖ := mul_nonneg hK ha
  have hKb : 0 ≤ K * ‖μ₂ j‖ := mul_nonneg hK hb
  have hab : 0 ≤ ‖(t : ℂ) + μ₁ i‖ * ‖μ₂ j‖ := mul_nonneg ha hb
  have hKab : 0 ≤ K * (‖(t : ℂ) + μ₁ i‖ * ‖μ₂ j‖) := mul_nonneg hK hab
  linarith

/-- **Global Iwaniec–Sarnak twisted analytic conductor inequality (left shift)**:
$N_{12} C_\infty(\mu_1 \otimes \mu_2, t) \le C(\pi_1, t)^m\, C(\pi_2, 0)^n$. -/
theorem iwaniec_sarnak_global_conductor_le_left {n m : ℕ} {N₁ N₂ N₁₂ : ℝ} (hN₁ : 0 ≤ N₁)
    (hN₂ : 0 ≤ N₂) (hN₁₂ : N₁₂ ≤ N₁ ^ m * N₂ ^ n) (μ₁ : Fin n → ℂ) (μ₂ : Fin m → ℂ) (t : ℝ) :
    N₁₂ * rankinSelbergArchConductor μ₁ μ₂ t ≤
      globalAnalyticConductor N₁ μ₁ t ^ m * globalAnalyticConductor N₂ μ₂ 0 ^ n := by
  unfold globalAnalyticConductor
  rw [mul_pow, mul_pow]
  have harch := rankinSelbergArchConductor_le_left μ₁ μ₂ t
  have hpos_c : 0 ≤ rankinSelbergArchConductor μ₁ μ₂ t :=
    le_trans zero_le_one (one_le_rankinSelbergArchConductor μ₁ μ₂ t)
  have hpos_N : 0 ≤ N₁ ^ m * N₂ ^ n := mul_nonneg (pow_nonneg hN₁ m) (pow_nonneg hN₂ n)
  have hmul := mul_le_mul hN₁₂ harch hpos_c hpos_N
  linarith

/-- **Global Iwaniec–Sarnak twisted analytic conductor inequality (right shift)**:
$N_{12} C_\infty(\mu_1 \otimes \mu_2, t) \le C(\pi_1, 0)^m\, C(\pi_2, t)^n$. -/
theorem iwaniec_sarnak_global_conductor_le_right {n m : ℕ} {N₁ N₂ N₁₂ : ℝ} (hN₁ : 0 ≤ N₁)
    (hN₂ : 0 ≤ N₂) (hN₁₂ : N₁₂ ≤ N₁ ^ m * N₂ ^ n) (μ₁ : Fin n → ℂ) (μ₂ : Fin m → ℂ) (t : ℝ) :
    N₁₂ * rankinSelbergArchConductor μ₁ μ₂ t ≤
      globalAnalyticConductor N₁ μ₁ 0 ^ m * globalAnalyticConductor N₂ μ₂ t ^ n := by
  unfold globalAnalyticConductor
  rw [mul_pow, mul_pow]
  have harch := rankinSelbergArchConductor_le_right μ₁ μ₂ t
  have hpos_c : 0 ≤ rankinSelbergArchConductor μ₁ μ₂ t :=
    le_trans zero_le_one (one_le_rankinSelbergArchConductor μ₁ μ₂ t)
  have hpos_N : 0 ≤ N₁ ^ m * N₂ ^ n := mul_nonneg (pow_nonneg hN₁ m) (pow_nonneg hN₂ n)
  have hmul := mul_le_mul hN₁₂ harch hpos_c hpos_N
  linarith

/-- **Combined Iwaniec–Sarnak height-separated bound**:
$N_{12} C_\infty(\mu_1 \otimes \mu_2, t) \le C(\pi_1, 0)^m\, C(\pi_2, 0)^n\, (1 + \lvert t
\rvert)^{n m}$. -/
theorem iwaniec_sarnak_global_conductor_le_height {n m : ℕ} {N₁ N₂ N₁₂ : ℝ} (hN₁ : 0 ≤ N₁)
    (hN₂ : 0 ≤ N₂) (hN₁₂ : N₁₂ ≤ N₁ ^ m * N₂ ^ n) (μ₁ : Fin n → ℂ) (μ₂ : Fin m → ℂ) (t : ℝ) :
    N₁₂ * rankinSelbergArchConductor μ₁ μ₂ t ≤
      globalAnalyticConductor N₁ μ₁ 0 ^ m * globalAnalyticConductor N₂ μ₂ 0 ^ n *
        (1 + |t|) ^ (n * m) := by
  have hleft := iwaniec_sarnak_global_conductor_le_left hN₁ hN₂ hN₁₂ μ₁ μ₂ t
  have ht : globalAnalyticConductor N₁ μ₁ t ≤
      globalAnalyticConductor N₁ μ₁ 0 * (1 + |t|) ^ n := by
    unfold globalAnalyticConductor
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (archimedeanConductor_le_zero_mul_height μ₁ t) hN₁
  have hnn1 : 0 ≤ globalAnalyticConductor N₁ μ₁ t :=
    mul_nonneg hN₁ (archimedeanConductor_pos μ₁ t).le
  have hnn2 : 0 ≤ globalAnalyticConductor N₂ μ₂ 0 ^ n :=
    pow_nonneg (mul_nonneg hN₂ (archimedeanConductor_pos μ₂ 0).le) n
  have hpow := pow_le_pow_left₀ hnn1 ht m
  have hstep := mul_le_mul_of_nonneg_right hpow hnn2
  have hrw : (globalAnalyticConductor N₁ μ₁ 0 * (1 + |t|) ^ n) ^ m *
      globalAnalyticConductor N₂ μ₂ 0 ^ n =
        globalAnalyticConductor N₁ μ₁ 0 ^ m * globalAnalyticConductor N₂ μ₂ 0 ^ n *
          (1 + |t|) ^ (n * m) := by
    rw [mul_pow, ← pow_mul]
    ring
  rw [hrw] at hstep
  exact le_trans hleft hstep

/-! ### Compatibility with `TauCeti.LFunctions.AnalyticLFunctionData.analyticConductorAt` -/

private lemma analyticConductorAt_eq_mul_gammaShiftMultiset
    (d : TauCeti.LFunctions.AnalyticLFunctionData) (s : ℂ) :
    d.analyticConductorAt s =
      (d.conductor : ℝ) * ((gammaShiftMultiset d).map fun μ ↦ ‖s + μ‖ + 3).prod := by
  rw [TauCeti.LFunctions.AnalyticLFunctionData.analyticConductorAt_def]
  simp [gammaShiftMultiset, Multiset.map_add, Multiset.prod_add, Multiset.map_map,
    Multiset.prod_map_mul, add_assoc, mul_assoc]

private lemma multiset_prod_map_pow {α : Type*} (M : Multiset α) (f : α → ℝ) (k : ℕ) :
    (M.map fun x ↦ f x ^ k).prod = (M.map f).prod ^ k := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, ih, mul_pow]

/-- Exact identification of `TauCeti.LFunctions.AnalyticLFunctionData.analyticConductorAt` along the
imaginary axis $s = i t$ with `globalAnalyticConductor`. -/
theorem analyticConductorAt_eq_globalAnalyticConductor {n : ℕ}
    (d : TauCeti.LFunctions.AnalyticLFunctionData) (μ : Fin n → ℂ)
    (hR : d.gammaR = (List.ofFn μ : Multiset ℂ)) (hC : d.gammaC = 0) (t : ℝ) :
    d.analyticConductorAt ((t : ℂ) * Complex.I) =
      globalAnalyticConductor (d.conductor : ℝ) (fun i ↦ -Complex.I * μ i) t := by
  rw [analyticConductorAt_eq_mul_gammaShiftMultiset, gammaShiftMultiset, hR, hC]
  simp only [add_zero, Multiset.map_zero, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn,
    List.prod_ofFn, Function.comp_def]
  unfold globalAnalyticConductor archimedeanConductor
  congr 1
  refine prod_congr rfl (fun i _ ↦ ?_)
  have hiso : ‖(t : ℂ) * Complex.I + μ i‖ = ‖(t : ℂ) + (-Complex.I * μ i)‖ := by
    have hmul : -Complex.I * ((t : ℂ) * Complex.I + μ i) = (t : ℂ) + (-Complex.I * μ i) := by
      calc -Complex.I * ((t : ℂ) * Complex.I + μ i)
          = (t : ℂ) * (-Complex.I * Complex.I) + (-Complex.I * μ i) := by ring
        _ = (t : ℂ) * 1 + (-Complex.I * μ i) := by simp
        _ = (t : ℂ) + (-Complex.I * μ i) := by ring
    rw [← hmul, norm_mul, norm_neg, Complex.norm_I, one_mul]
  rw [hiso, add_comm]

/-- **Two-point Rankin–Selberg submultiplicativity for `TauCeti` analytic conductors**: when
$N_{d_{12}} \le N_{d_1}^{\deg d_2} N_{d_2}^{\deg d_1}$ and $\mathcal{M}_\Gamma(d_{12})$ consists of
all pairwise sums $\mu_1 + \mu_2$, one has
$\mathfrak{q}_{d_{12}}(s_1 + s_2) \le \mathfrak{q}_{d_1}(s_1)^{\deg d_2}\,
\mathfrak{q}_{d_2}(s_2)^{\deg d_1}$ for all $s_1, s_2 \in \mathbb{C}$. -/
theorem analyticConductorAt_rankinSelberg_add_le
    (d₁ d₂ d₁₂ : TauCeti.LFunctions.AnalyticLFunctionData)
    (hN : (d₁₂.conductor : ℕ) ≤ (d₁.conductor : ℕ) ^ d₂.degree * (d₂.conductor : ℕ) ^ d₁.degree)
    (hshifts : gammaShiftMultiset d₁₂ =
      (gammaShiftMultiset d₁).bind fun μ₁ ↦ (gammaShiftMultiset d₂).map fun μ₂ ↦ μ₁ + μ₂)
    (s₁ s₂ : ℂ) :
    d₁₂.analyticConductorAt (s₁ + s₂) ≤
      d₁.analyticConductorAt s₁ ^ d₂.degree * d₂.analyticConductorAt s₂ ^ d₁.degree := by
  have hcard₁ : (gammaShiftMultiset d₁).card = d₁.degree := by
    simp only [gammaShiftMultiset, TauCeti.LFunctions.AnalyticLFunctionData.degree_def,
      Multiset.card_add, Multiset.card_map]
    omega
  have hcard₂ : (gammaShiftMultiset d₂).card = d₂.degree := by
    simp only [gammaShiftMultiset, TauCeti.LFunctions.AnalyticLFunctionData.degree_def,
      Multiset.card_add, Multiset.card_map]
    omega
  let P₁ : ℝ := ((gammaShiftMultiset d₁).map fun μ₁ ↦ ‖s₁ + μ₁‖ + 3).prod
  let P₂ : ℝ := ((gammaShiftMultiset d₂).map fun μ₂ ↦ ‖s₂ + μ₂‖ + 3).prod
  let P₁₂ : ℝ := ((gammaShiftMultiset d₁₂).map fun μ ↦ ‖s₁ + s₂ + μ‖ + 3).prod
  have hP₁₂_nn : 0 ≤ P₁₂ := Multiset.prod_nonneg (by
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨μ, _, rfl⟩ := hx
    positivity)
  have harch : P₁₂ ≤ P₁ ^ d₂.degree * P₂ ^ d₁.degree := by
    dsimp only [P₁₂]
    rw [hshifts, Multiset.map_bind]
    simp only [Multiset.prod_bind, Multiset.map_map, Function.comp_def]
    have hinner : ∀ μ₁ ∈ gammaShiftMultiset d₁,
        ((gammaShiftMultiset d₂).map fun μ₂ ↦ ‖s₁ + s₂ + (μ₁ + μ₂)‖ + 3).prod ≤
          (‖s₁ + μ₁‖ + 3) ^ d₂.degree * P₂ := fun μ₁ _ ↦ by
      have hmap_le := Multiset.prod_map_le_prod_map₀ (s := gammaShiftMultiset d₂)
        (fun μ₂ ↦ ‖s₁ + s₂ + (μ₁ + μ₂)‖ + 3)
        (fun μ₂ ↦ (‖s₁ + μ₁‖ + 3) * (‖s₂ + μ₂‖ + 3))
        (fun _ _ ↦ by positivity)
        (fun μ₂ _ ↦ by
          have hrew : s₁ + s₂ + (μ₁ + μ₂) = s₁ + μ₁ + (s₂ + μ₂) := by ring
          rw [hrew, add_comm ‖s₁ + μ₁ + (s₂ + μ₂)‖ 3, add_comm ‖s₁ + μ₁‖ 3, add_comm ‖s₂ + μ₂‖ 3]
          exact three_add_norm_add_le μ₁ (s₂ + μ₂) s₁)
      rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard₂] at hmap_le
      exact hmap_le
    have houter := Multiset.prod_map_le_prod_map₀ (s := gammaShiftMultiset d₁)
      (fun μ₁ ↦ ((gammaShiftMultiset d₂).map fun μ₂ ↦ ‖s₁ + s₂ + (μ₁ + μ₂)‖ + 3).prod)
      (fun μ₁ ↦ (‖s₁ + μ₁‖ + 3) ^ d₂.degree * P₂)
      (fun _ _ ↦ Multiset.prod_nonneg (by
        intro x hx
        rw [Multiset.mem_map] at hx
        obtain ⟨_, _, rfl⟩ := hx
        positivity))
      hinner
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard₁,
      multiset_prod_map_pow] at houter
    exact houter
  have hN_real : (d₁₂.conductor : ℝ) ≤
      (d₁.conductor : ℝ) ^ d₂.degree * (d₂.conductor : ℝ) ^ d₁.degree := by
    exact_mod_cast hN
  have hN_nn : 0 ≤ (d₁.conductor : ℝ) ^ d₂.degree * (d₂.conductor : ℝ) ^ d₁.degree := by
    positivity
  have hcomb := mul_le_mul hN_real harch hP₁₂_nn hN_nn
  rw [analyticConductorAt_eq_mul_gammaShiftMultiset d₁₂,
    analyticConductorAt_eq_mul_gammaShiftMultiset d₁,
    analyticConductorAt_eq_mul_gammaShiftMultiset d₂, mul_pow, mul_pow]
  change (d₁₂.conductor : ℝ) * P₁₂ ≤
    (d₁.conductor : ℝ) ^ d₂.degree * P₁ ^ d₂.degree *
      ((d₂.conductor : ℝ) ^ d₁.degree * P₂ ^ d₁.degree)
  linarith

/-- Left `TauCeti` Rankin–Selberg analytic conductor bound:
$\mathfrak{q}_{d_{12}}(s) \le \mathfrak{q}_{d_1}(s)^{\deg d_2}\, \mathfrak{q}_{d_2}(0)^{\deg d_1}$.
-/
theorem analyticConductorAt_rankinSelberg_le_left
    (d₁ d₂ d₁₂ : TauCeti.LFunctions.AnalyticLFunctionData)
    (hN : (d₁₂.conductor : ℕ) ≤ (d₁.conductor : ℕ) ^ d₂.degree * (d₂.conductor : ℕ) ^ d₁.degree)
    (hshifts : gammaShiftMultiset d₁₂ =
      (gammaShiftMultiset d₁).bind fun μ₁ ↦ (gammaShiftMultiset d₂).map fun μ₂ ↦ μ₁ + μ₂)
    (s : ℂ) :
    d₁₂.analyticConductorAt s ≤
      d₁.analyticConductorAt s ^ d₂.degree * d₂.analyticConductorAt 0 ^ d₁.degree := by
  simpa using analyticConductorAt_rankinSelberg_add_le d₁ d₂ d₁₂ hN hshifts s 0

/-- Right `TauCeti` Rankin–Selberg analytic conductor bound:
$\mathfrak{q}_{d_{12}}(s) \le \mathfrak{q}_{d_1}(0)^{\deg d_2}\, \mathfrak{q}_{d_2}(s)^{\deg d_1}$.
-/
theorem analyticConductorAt_rankinSelberg_le_right
    (d₁ d₂ d₁₂ : TauCeti.LFunctions.AnalyticLFunctionData)
    (hN : (d₁₂.conductor : ℕ) ≤ (d₁.conductor : ℕ) ^ d₂.degree * (d₂.conductor : ℕ) ^ d₁.degree)
    (hshifts : gammaShiftMultiset d₁₂ =
      (gammaShiftMultiset d₁).bind fun μ₁ ↦ (gammaShiftMultiset d₂).map fun μ₂ ↦ μ₁ + μ₂)
    (s : ℂ) :
    d₁₂.analyticConductorAt s ≤
      d₁.analyticConductorAt 0 ^ d₂.degree * d₂.analyticConductorAt s ^ d₁.degree := by
  simpa using analyticConductorAt_rankinSelberg_add_le d₁ d₂ d₁₂ hN hshifts 0 s

/-! ### Section 4: Higher-rank ground realizations and sharpness witnesses -/

/-- Rank-$2$ Steinberg local conductor break profile $(1, 0) \in \mathbb{R}^2$ ($f = 1$). -/
def gl2SteinbergSlopes : Fin 2 → ℝ := ![1, 0]

/-- Rank-$2$ depth-$1/2$ simple-stratum supercuspidal break profile $(3/2, 3/2) \in \mathbb{R}^2$
($f = 3$). -/
noncomputable def gl2SupercuspidalSlopes : Fin 2 → ℝ := ![3 / 2, 3 / 2]

/-- Rank-$3$ ramified principal-series break profile $(2, 1, 0) \in \mathbb{R}^3$ ($f = 3$). -/
def gl3PrincipalSeriesSlopes : Fin 3 → ℝ := ![2, 1, 0]

/-- Rank-$2$ tempered Maass archimedean shift tuple $(i, -i) \in \mathbb{C}^2$. -/
noncomputable def gl2MaassArchShifts : Fin 2 → ℂ := ![Complex.I, -Complex.I]

/-- Rank-$3$ self-dual symmetric-square archimedean shift tuple $(2i, 0, -2i) \in \mathbb{C}^3$. -/
noncomputable def gl3SelfDualArchShifts : Fin 3 → ℂ := ![2 * Complex.I, 0, -2 * Complex.I]

/-- Sharpness of the Bushnell–Henniart subtracted term $\min(f(c_1), f(c_2))$ in rank $n = m = 2$:
for `gl2SteinbergSlopes = ![1, 0]`, $F_{\max}(c, c) = 3 = 2 f(c) + 2 f(c) - \min(f(c), f(c))$. -/
theorem gl2SteinbergSlopes_sharp_equality :
    pairUpperConductorExponent gl2SteinbergSlopes gl2SteinbergSlopes = 3 ∧
      pairUpperConductorExponent gl2SteinbergSlopes gl2SteinbergSlopes =
        2 * localConductorExponent gl2SteinbergSlopes +
          2 * localConductorExponent gl2SteinbergSlopes -
          min (localConductorExponent gl2SteinbergSlopes)
            (localConductorExponent gl2SteinbergSlopes) := by
  unfold pairUpperConductorExponent localConductorExponent pairMaxSlope gl2SteinbergSlopes
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Strict contragredient conductor cancellation on $\mathrm{GL}_2$ ($f = 3$, naive bound $12$,
off-diagonal contragredient exponent $3 < 12$). -/
theorem gl2SupercuspidalSlopes_strict_cancellation :
    contragredientOffDiagConductor gl2SupercuspidalSlopes = 3 ∧
      contragredientOffDiagConductor gl2SupercuspidalSlopes <
        2 * 2 * localConductorExponent gl2SupercuspidalSlopes := by
  unfold contragredientOffDiagConductor localConductorExponent pairMaxSlope gl2SupercuspidalSlopes
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Strict contragredient conductor cancellation on $\mathrm{GL}_3$ ($f = 3$, naive bound $18$,
off-diagonal contragredient exponent $10 < 18$). -/
theorem gl3PrincipalSeriesSlopes_strict_cancellation :
    contragredientOffDiagConductor gl3PrincipalSeriesSlopes = 10 ∧
      contragredientOffDiagConductor gl3PrincipalSeriesSlopes <
        2 * 3 * localConductorExponent gl3PrincipalSeriesSlopes := by
  unfold contragredientOffDiagConductor localConductorExponent pairMaxSlope gl3PrincipalSeriesSlopes
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Explicit evaluation of $\mathrm{GL}_2$, $\mathrm{GL}_3$, and $\mathrm{GL}_3 \times
\mathrm{GL}_2$ archimedean conductors at $t = 0$. -/
theorem gl3_gl2_rankinSelbergArchConductor_zero :
    archimedeanConductor gl2MaassArchShifts 0 = 16 ∧
      archimedeanConductor gl3SelfDualArchShifts 0 = 75 ∧
      rankinSelbergArchConductor gl3SelfDualArchShifts gl2MaassArchShifts 0 ≤ 75 ^ 2 * 16 ^ 3 := by
  have h2 : archimedeanConductor gl2MaassArchShifts 0 = 16 := by
    unfold archimedeanConductor gl2MaassArchShifts
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.ofReal_zero, zero_add, norm_neg, Complex.norm_I]
    norm_num
  have h3 : archimedeanConductor gl3SelfDualArchShifts 0 = 75 := by
    unfold archimedeanConductor gl3SelfDualArchShifts
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_I, norm_zero,
      Complex.norm_ofNat]
    norm_num
  refine ⟨h2, h3, ?_⟩
  have hbd := rankinSelbergArchConductor_le_left gl3SelfDualArchShifts gl2MaassArchShifts 0
  rw [h2, h3] at hbd
  exact hbd

end NumberTheory.LFunctions
