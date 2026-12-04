module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Enright–Howe–Wallach Unitarity Classification and the Discrete Wallach Set of $U(r, r)$

This module formalizes the Enright–Howe–Wallach classification of scalar-weight holomorphic
unitary highest-weight modules for the Hermitian symmetric group $G = U(r, r)$ ($r \ge 2$) and
the structure of its discrete Wallach reduction set, following T. Enright, R. Howe, and
N. R. Wallach (1983), *A classification of unitary highest weight modules*, Progr. Math. 40,
pp. 97–143, and N. R. Wallach (1979), *The analytic continuation of the discrete series II*,
Trans. Amer. Math. Soc. 251, pp. 19–37.

## Mathematical overview

1. **Tube geometry of $G = U(r, r)$ ($r \ge 2$)**: split rank $\min(r, r) = r$, compact dimension
   $2 r^2$, holomorphic tangent dimension $r^2$, real Lie dimension $4 r^2$, genus $2 r$, Bergman
   weight $2 r$, continuum edge $r - 1$, and variety dimensions $r^2 - (r - m)^2$ ($m \le r$).
2. **Hua–Kostant partitions and Gindikin–Wallach Pochhammer eigenvalues**: on `Antitone` partitions
   $\mathbf{m} : \mathrm{Fin}\, r \to \mathbb{N}$, we define $c_r(\kappa, \mathbf{m})$ and prove
   its column-hook, symmetric-row, and Cayley–Capelli determinant-shift identities.
3. **Enright–Howe–Wallach classification**: $c_r(\kappa, \mathbf{m}) > 0$ on all `Antitone`
   partitions iff $\kappa > r - 1$. At $\kappa = m \in \{0, \dots, r - 1\}$, $c_r(m, \mathbf{m})
   \ge 0$, vanishes iff $m_m \ge 1$, and is positive on depth-$\le m$ modes. Outside the Wallach
   locus an explicit column-hook partition satisfies $c_r(\kappa, \mathbf{m}) < 0$.
4. **Multi-mode Shapovalov and Berezin–Wallach pairings**: on `(Fin r → ℕ) →₀ ℝ`, we construct
   non-scalar operators `shapovalovOp` and `berezinOp`, prove Cauchy–Schwarz, identify the radical
   at $\kappa = m$ with `minorIdealSubmodule r m`, and prove quotient unitarity on
   `boundedDepthSubmodule r m`.
5. **Discrete Wallach set and ground examples**: `WallachPoint r` carries `Fintype` and `Finite`
   instances with `Nat.card (WallachPoint r) = r`, paired with closed rank-$2, 3, 4$ examples.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace RepresentationTheory.RealReductive.WallachReductionSet

/-! ### Section 1: Hermitian Symmetric Tube Geometry of $U(r, r)$ -/

section TubeGeometry

/-- Real split rank $\min(r, r) = r$ of the equal-signature Hermitian group $U(r, r)$. -/
def splitRank (r : ℕ) : ℕ := min r r

/-- Real dimension $r^2 + r^2 = 2 r^2$ of the maximal compact subgroup $K = U(r) \times U(r)$. -/
def compactDim (r : ℕ) : ℕ := r ^ 2 + r ^ 2

/-- Complex dimension $r^2$ of the holomorphic tangent module $\mathfrak{p}^+$. -/
def holTangentDim (r : ℕ) : ℕ := r ^ 2

/-- Real dimension $2 r^2$ of the noncompact Cartan complement $\mathfrak{p}_0$. -/
def noncompactDim (r : ℕ) : ℕ := 2 * r ^ 2

/-- Real dimension $\dim_{\mathbb{R}} \mathfrak{u}(r, r) = 4 r^2$ of the Lie algebra. -/
def lieRealDim (r : ℕ) : ℕ := compactDim r + noncompactDim r

/-- Symmetric tube genus $2 r$ of the bounded Hermitian domain $D_{r, r}$. -/
def domainGenus (r : ℕ) : ℕ := 2 * r

/-- First reduction point $r - 1 \in \mathbb{R}$ bounding the continuous Wallach half-line. -/
def continuumEdge (r : ℕ) : ℝ := (r : ℝ) - 1

/-- Scalar weight $2 r \in \mathbb{R}$ of the Bergman reproducing kernel on $D_{r, r}$. -/
def bergmanWeight (r : ℕ) : ℝ := (2 * r : ℝ)

/-- Guarded determinantal corank $r - m$ for a rank cutoff $m \le r$. -/
def corankGuard (r m : ℕ) : ℕ := r - m

/-- Complex codimension $(r - m)^2$ of the rank-$\le m$ determinantal variety. -/
def minorCodim (r m : ℕ) : ℕ := (corankGuard r m) ^ 2

/-- Complex Gelfand–Kirillov dimension $r^2 - (r - m)^2$ of the rank-$\le m$ variety $\Xi_m$. -/
def orbitDim (r m : ℕ) : ℕ := holTangentDim r - minorCodim r m

@[scoped simp]
theorem splitRank_eq (r : ℕ) : splitRank r = r := min_self r

theorem two_le_splitRank {r : ℕ} (hr : 2 ≤ r) : 2 ≤ splitRank r := by
  simpa [splitRank_eq] using hr

theorem compactDim_eq_two_mul_sq (r : ℕ) : compactDim r = 2 * r ^ 2 := by
  unfold compactDim
  ring

theorem noncompactDim_eq_two_mul_hol (r : ℕ) :
    noncompactDim r = 2 * holTangentDim r := rfl

theorem lieRealDim_eq_four_mul_sq (r : ℕ) : lieRealDim r = 4 * r ^ 2 := by
  unfold lieRealDim compactDim noncompactDim
  ring

theorem lieRealDim_eq_two_mul_sq (r : ℕ) : lieRealDim r = (2 * r) ^ 2 := by
  rw [lieRealDim_eq_four_mul_sq]
  ring

theorem bergmanWeight_eq_domainGenus (r : ℕ) :
    bergmanWeight r = (domainGenus r : ℝ) := by
  unfold bergmanWeight domainGenus
  push_cast
  rfl

theorem continuumEdge_lt_bergmanWeight {r : ℕ} (hr : 1 ≤ r) :
    continuumEdge r < bergmanWeight r := by
  unfold continuumEdge bergmanWeight
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith

theorem one_le_continuumEdge {r : ℕ} (hr : 2 ≤ r) : 1 ≤ continuumEdge r := by
  unfold continuumEdge
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith

theorem corankGuard_add_cancel {r m : ℕ} (hm : m ≤ r) :
    corankGuard r m + m = r := Nat.sub_add_cancel hm

theorem corankGuard_pos_iff {r m : ℕ} : 0 < corankGuard r m ↔ m < r :=
  Nat.sub_pos_iff_lt

theorem minorCodim_le_holTangentDim (r m : ℕ) :
    minorCodim r m ≤ holTangentDim r := by
  unfold minorCodim holTangentDim corankGuard
  exact Nat.pow_le_pow_left (Nat.sub_le r m) 2

theorem orbitDim_add_minorCodim (r m : ℕ) :
    orbitDim r m + minorCodim r m = holTangentDim r :=
  Nat.sub_add_cancel (minorCodim_le_holTangentDim r m)

theorem orbitDim_eq_mul_sub {r m : ℕ} (hm : m ≤ r) :
    orbitDim r m = m * (2 * r - m) := by
  have h1 : (orbitDim r m : ℤ) + (minorCodim r m : ℤ) = (holTangentDim r : ℤ) := by
    exact_mod_cast orbitDim_add_minorCodim r m
  have hsub : ((r - m : ℕ) : ℤ) = (r : ℤ) - (m : ℤ) := Int.ofNat_sub hm
  have h2m : m ≤ 2 * r := by omega
  have hsub2 : ((2 * r - m : ℕ) : ℤ) = 2 * (r : ℤ) - (m : ℤ) := by
    rw [Int.ofNat_sub h2m]
    push_cast
    ring
  have hmc : (minorCodim r m : ℤ) = ((r : ℤ) - (m : ℤ)) ^ 2 := by
    unfold minorCodim corankGuard
    rw [Nat.cast_pow, hsub]
  have hht : (holTangentDim r : ℤ) = (r : ℤ) ^ 2 := by
    unfold holTangentDim
    push_cast
    ring
  have hcast : (orbitDim r m : ℤ) = ((m * (2 * r - m) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hsub2]
    linarith
  exact Int.ofNat.inj hcast

@[scoped simp]
theorem orbitDim_zero (r : ℕ) : orbitDim r 0 = 0 := by
  rw [orbitDim_eq_mul_sub (Nat.zero_le r), zero_mul]

@[scoped simp]
theorem orbitDim_self (r : ℕ) : orbitDim r r = r ^ 2 := by
  unfold orbitDim minorCodim corankGuard holTangentDim
  simp

theorem orbitDim_strict_mono {r m₁ m₂ : ℕ} (h12 : m₁ < m₂) (h2 : m₂ ≤ r) :
    orbitDim r m₁ < orbitDim r m₂ := by
  have hsub : r - m₂ < r - m₁ := Nat.sub_lt_sub_left (lt_of_lt_of_le h12 h2) h12
  have hpow : (r - m₂) ^ 2 < (r - m₁) ^ 2 := by nlinarith
  have hsum1 := orbitDim_add_minorCodim r m₁
  have hsum2 := orbitDim_add_minorCodim r m₂
  unfold minorCodim corankGuard at hsum1 hsum2
  omega

/-- Parameterized tube-domain spectral configuration for $U(r, r)$ storing the tube rank $r$,
determinantal corank $c$, and scalar highest-weight parameter $\kappa \in \mathbb{R}$. -/
structure WallachFrame where
  /-- Tube rank $r$ of $G = U(r, r)$. -/
  tubeRank : ℕ
  /-- Determinantal corank $c = r - m$ bounding minor size. -/
  corank : ℕ
  /-- Real scalar highest-weight reduction parameter $\kappa$ for the tube domain. -/
  spectralParam : ℝ

/-- Predicate characterizing a parameterized frame in the continuous Wallach half-line
$(r - 1, \infty)$ with nontrivial corank $1 \le c < r$ and rank $r \ge 2$. -/
def IsContinuumFrame (F : WallachFrame) : Prop :=
  2 ≤ F.tubeRank ∧ 1 ≤ F.corank ∧ F.corank < F.tubeRank ∧
    continuumEdge F.tubeRank < F.spectralParam

/-- Predicate characterizing a discrete Wallach reduction frame at $\kappa = r - c$ with
$1 \le c \le r$ and $r \ge 2$. -/
def IsDiscreteFrame (F : WallachFrame) : Prop :=
  2 ≤ F.tubeRank ∧ 1 ≤ F.corank ∧ F.corank ≤ F.tubeRank ∧
    F.spectralParam = ((F.tubeRank - F.corank : ℕ) : ℝ)

theorem isContinuumFrame_pos_param {F : WallachFrame} (hF : IsContinuumFrame F) :
    1 < F.spectralParam := by
  rcases hF with ⟨hr, _, _, hκ⟩
  have hedge := one_le_continuumEdge hr
  linarith

theorem isDiscreteFrame_lt_rank {F : WallachFrame} (hF : IsDiscreteFrame F) :
    F.tubeRank - F.corank < F.tubeRank := by
  rcases hF with ⟨hr, hc, _, _⟩
  omega

theorem not_isContinuumFrame_of_discrete {F : WallachFrame} (hF : IsDiscreteFrame F) :
    ¬ IsContinuumFrame F := by
  intro hC
  rcases hF with ⟨hr, hc, _, hparam⟩
  rcases hC with ⟨_, _, _, hgt⟩
  rw [hparam] at hgt
  unfold continuumEdge at hgt
  have hlt : F.tubeRank - F.corank ≤ F.tubeRank - 1 := Nat.sub_le_sub_left hc F.tubeRank
  have hltR : ((F.tubeRank - F.corank : ℕ) : ℝ) ≤ (F.tubeRank : ℝ) - 1 := by
    have hr1 : 1 ≤ F.tubeRank := by omega
    have hsub1 : ((F.tubeRank - 1 : ℕ) : ℝ) = (F.tubeRank : ℝ) - 1 := by
      rw [Nat.cast_sub hr1, Nat.cast_one]
    rw [← hsub1]
    exact_mod_cast hlt
  linarith

end TubeGeometry

/-! ### Section 2: Hua–Kostant Partitions and Gindikin–Wallach Pochhammer Eigenvalues -/

section PochhammerEigenvalues

/-- A tuple $m : \mathrm{Fin}\, r \to \mathbb{N}$ has depth bounded by $d$ if all rows at index
$i \ge d$ vanish. -/
def IsDepthBounded (r d : ℕ) (m : Fin r → ℕ) : Prop :=
  ∀ i : Fin r, d ≤ i.1 → m i = 0

/-- Total polynomial degree $|\mathbf{m}| = \sum_{i < r} m_i$ of a Hua–Kostant $K$-type. -/
def partDegree (r : ℕ) (m : Fin r → ℕ) : ℕ := ∑ i : Fin r, m i

/-- Single-column hook partition $1^k = (1, \dots, 1, 0, \dots, 0)$ of height $k$. -/
def colPart (r k : ℕ) (i : Fin r) : ℕ := if i.1 < k then 1 else 0

/-- Single-row symmetric partition $(d, 0, \dots, 0)$ of degree $d$. -/
def rowPart (r d : ℕ) (i : Fin r) : ℕ := if i.1 = 0 then d else 0

/-- Rectangular partition $(b^k) = (b, \dots, b, 0, \dots, 0)$ with $k$ rows of width $b$. -/
def rectPart (r k b : ℕ) (i : Fin r) : ℕ := if i.1 < k then b else 0

/-- Strictly decreasing staircase partition $((r - i) s)_{i < r}$ with step $s$. -/
def stairPart (r s : ℕ) (i : Fin r) : ℕ := (r - i.1) * s

/-- Determinant-power shift $\mathbf{m} + (s, \dots, s)$ of a partition by $s \in \mathbb{N}$. -/
def shiftPart (r s : ℕ) (m : Fin r → ℕ) (i : Fin r) : ℕ := m i + s

theorem antitone_colPart (r k : ℕ) : Antitone (colPart r k) := by
  intro i j hij
  unfold colPart
  by_cases hj : j.1 < k
  · have hi : i.1 < k := lt_of_le_of_lt hij hj
    simp [hi, hj]
  · simp [hj]

theorem antitone_rowPart (r d : ℕ) : Antitone (rowPart r d) := by
  intro i j hij
  unfold rowPart
  by_cases hj : j.1 = 0
  · have hle : i.1 ≤ j.1 := hij
    have hi : i.1 = 0 := by omega
    simp [hi, hj]
  · simp [hj]

theorem antitone_rectPart (r k b : ℕ) : Antitone (rectPart r k b) := by
  intro i j hij
  unfold rectPart
  by_cases hj : j.1 < k
  · have hi : i.1 < k := lt_of_le_of_lt hij hj
    simp [hi, hj]
  · simp [hj]

theorem antitone_stairPart (r s : ℕ) : Antitone (stairPart r s) := by
  intro i j hij
  exact Nat.mul_le_mul_right s (Nat.sub_le_sub_left hij r)

theorem antitone_shiftPart {r : ℕ} (s : ℕ) {m : Fin r → ℕ} (hm : Antitone m) :
    Antitone (shiftPart r s m) := by
  intro i j hij
  exact Nat.add_le_add_right (hm hij) s

@[scoped simp]
theorem partDegree_zero (r : ℕ) : partDegree r 0 = 0 := by
  simp [partDegree]

theorem partDegree_shiftPart (r s : ℕ) (m : Fin r → ℕ) :
    partDegree r (shiftPart r s m) = partDegree r m + r * s := by
  unfold partDegree shiftPart
  rw [Finset.sum_add_distrib]
  simp

theorem isDepthBounded_zero_part (r d : ℕ) : IsDepthBounded r d 0 := by
  intro _ _
  rfl

theorem isDepthBounded_colPart_of_le (r : ℕ) {k d : ℕ} (hkd : k ≤ d) :
    IsDepthBounded r d (colPart r k) := by
  intro i hi
  unfold colPart
  have hnot : ¬ i.1 < k := by omega
  simp [hnot]

theorem isDepthBounded_rectPart_of_le (r b : ℕ) {k d : ℕ} (hkd : k ≤ d) :
    IsDepthBounded r d (rectPart r k b) := by
  intro i hi
  unfold rectPart
  have hnot : ¬ i.1 < k := by omega
  simp [hnot]

theorem not_isDepthBounded_colPart_succ {r m : ℕ} (hm : m < r) :
    ¬ IsDepthBounded r m (colPart r (m + 1)) := by
  intro hbd
  have h0 := hbd ⟨m, hm⟩ (le_refl m)
  unfold colPart at h0
  simp at h0

theorem isDepthBounded_antitone_iff {r m : ℕ} (hm : m < r) {μ : Fin r → ℕ}
    (hμ : Antitone μ) :
    IsDepthBounded r m μ ↔ μ ⟨m, hm⟩ = 0 := by
  constructor
  · intro hbd
    exact hbd ⟨m, hm⟩ (le_refl m)
  · intro hzero i hi
    have hle : (⟨m, hm⟩ : Fin r) ≤ i := hi
    have hμle : μ i ≤ μ ⟨m, hm⟩ := hμ hle
    omega

/-- Row-$i$ shifted rising Pochhammer factor $\prod_{j < \ell} (\kappa - i + j)$. -/
def rowPochhammer (κ : ℝ) (i len : ℕ) : ℝ :=
  ∏ j ∈ Finset.range len, (κ - (i : ℝ) + (j : ℝ))

/-- Gindikin–Wallach multi-hook Pochhammer eigenvalue $c_r(\kappa, \mathbf{m})$ on partitions. -/
def pochhammerProd (r : ℕ) (κ : ℝ) (m : Fin r → ℕ) : ℝ :=
  ∏ i : Fin r, rowPochhammer κ i.1 (m i)

theorem pochhammerProd_eq_prod (r : ℕ) (κ : ℝ) (m : Fin r → ℕ) :
    pochhammerProd r κ m =
      ∏ i : Fin r, ∏ j ∈ Finset.range (m i), (κ - (i.1 : ℝ) + (j : ℝ)) := rfl

@[scoped simp]
theorem rowPochhammer_zero (κ : ℝ) (i : ℕ) : rowPochhammer κ i 0 = 1 := by
  simp [rowPochhammer]

@[scoped simp]
theorem rowPochhammer_succ (κ : ℝ) (i len : ℕ) :
    rowPochhammer κ i (len + 1) = rowPochhammer κ i len * (κ - (i : ℝ) + (len : ℝ)) :=
  Finset.prod_range_succ _ len

@[scoped simp]
theorem rowPochhammer_one (κ : ℝ) (i : ℕ) :
    rowPochhammer κ i 1 = κ - (i : ℝ) := by
  rw [rowPochhammer_succ, rowPochhammer_zero]
  simp

@[scoped simp]
theorem pochhammerProd_zero (r : ℕ) (κ : ℝ) : pochhammerProd r κ 0 = 1 := by
  unfold pochhammerProd
  simp

theorem rowPochhammer_shift_one (κ : ℝ) (i len : ℕ) :
    rowPochhammer κ i (len + 1) = (κ - (i : ℝ)) * rowPochhammer (κ + 1) i len := by
  unfold rowPochhammer
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · ring
  · refine Finset.prod_congr rfl ?_
    intro j _
    push_cast
    ring

/-- Evaluation of $c_r(\kappa, 1^k)$ on a single-column hook partition of height $k \le r$. -/
theorem pochhammerProd_colPart_of_le {r k : ℕ} (hk : k ≤ r) (κ : ℝ) :
    pochhammerProd r κ (colPart r k) = ∏ j ∈ Finset.range k, (κ - (j : ℝ)) := by
  unfold pochhammerProd colPart
  have hsplit :
      (∏ i : Fin r, rowPochhammer κ i.1 (if i.1 < k then 1 else 0)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k), (κ - (i.1 : ℝ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin r => i.1 < k)]
    have hright :
        (∏ i ∈ Finset.univ.filter (fun i : Fin r => ¬ i.1 < k),
          rowPochhammer κ i.1 (if i.1 < k then 1 else 0)) = 1 := by
      refine Finset.prod_eq_one ?_
      intro i hi
      have hni : ¬ i.1 < k := (Finset.mem_filter.mp hi).2
      simp [hni]
    rw [hright, mul_one]
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hli : i.1 < k := (Finset.mem_filter.mp hi).2
    simp [hli]
  rw [hsplit]
  refine Finset.prod_bij (fun (i : Fin r) _ => i.1) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro i₁ _ i₂ _ heq
    exact Fin.ext heq
  · intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    refine ⟨⟨j, lt_of_lt_of_le hjk hk⟩, ?_, rfl⟩
    simp [hjk]
  · intro _ _
    rfl

theorem pochhammerProd_colPart_one {r : ℕ} (hr : 1 ≤ r) (κ : ℝ) :
    pochhammerProd r κ (colPart r 1) = κ := by
  rw [pochhammerProd_colPart_of_le hr κ]
  simp

theorem pochhammerProd_colPart_succ {r m : ℕ} (hm : m < r) (κ : ℝ) :
    pochhammerProd r κ (colPart r (m + 1)) =
      pochhammerProd r κ (colPart r m) * (κ - (m : ℝ)) := by
  rw [pochhammerProd_colPart_of_le hm κ, pochhammerProd_colPart_of_le (le_of_lt hm) κ]
  exact Finset.prod_range_succ (fun j => κ - (j : ℝ)) m

/-- Evaluation of $c_r(\kappa, (d, 0, \dots, 0))$ on a single-row symmetric partition. -/
theorem pochhammerProd_rowPart {r : ℕ} (hr : 1 ≤ r) (κ : ℝ) (d : ℕ) :
    pochhammerProd r κ (rowPart r d) = ∏ j ∈ Finset.range d, (κ + (j : ℝ)) := by
  unfold pochhammerProd rowPart
  let i₀ : Fin r := ⟨0, hr⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have herase :
      (∏ i ∈ Finset.univ.erase i₀, rowPochhammer κ i.1 (if i.1 = 0 then d else 0)) = 1 := by
    refine Finset.prod_eq_one ?_
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hval : i.1 ≠ 0 := fun hz => hne (Fin.ext hz)
    simp [hval]
  rw [herase, mul_one]
  unfold rowPochhammer
  simp [i₀]

/-- Faraut–Korányi Cayley–Capelli determinant-shift identity:
$c_r(\kappa, \mathbf{m} + 1^r) = c_r(\kappa, 1^r) \cdot c_r(\kappa + 1, \mathbf{m})$. -/
theorem pochhammerProd_shift_one (r : ℕ) (κ : ℝ) (m : Fin r → ℕ) :
    pochhammerProd r κ (shiftPart r 1 m) =
      pochhammerProd r κ (colPart r r) * pochhammerProd r (κ + 1) m := by
  have hcol : pochhammerProd r κ (colPart r r) = ∏ i : Fin r, (κ - (i.1 : ℝ)) := by
    unfold pochhammerProd colPart
    refine Finset.prod_congr rfl ?_
    intro i _
    simp [i.2]
  rw [hcol]
  unfold pochhammerProd shiftPart
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  exact rowPochhammer_shift_one κ i.1 (m i)

/-- Iterated determinant-shift identity for $\mathbf{m} + (s, \dots, s)$ ($s \in \mathbb{N}$). -/
theorem pochhammerProd_shiftPart (r s : ℕ) (κ : ℝ) (m : Fin r → ℕ) :
    pochhammerProd r κ (shiftPart r s m) =
      pochhammerProd r κ (rectPart r r s) * pochhammerProd r (κ + (s : ℝ)) m := by
  induction s generalizing κ m with
  | zero =>
    have hsh : shiftPart r 0 m = m := funext fun _ => Nat.add_zero _
    have hrect : rectPart r r 0 = 0 := funext fun i => by simp [rectPart]
    rw [hsh, hrect, pochhammerProd_zero, one_mul]
    simp
  | succ s ih =>
    have hstep : shiftPart r (s + 1) m = shiftPart r 1 (shiftPart r s m) :=
      funext fun i => (Nat.add_assoc (m i) s 1).symm
    have hrect : rectPart r r (s + 1) = shiftPart r 1 (rectPart r r s) :=
      funext fun i => by simp [rectPart, shiftPart, i.2]
    rw [hstep, pochhammerProd_shift_one, ih (κ + 1) m, hrect, pochhammerProd_shift_one]
    have hcast : κ + 1 + (s : ℝ) = κ + ((s + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast, mul_assoc]

end PochhammerEigenvalues

/-! ### Section 3: Enright–Howe–Wallach Mode-Wise Unitarity Classification -/

section UnitarityClassification

/-- Continuous Wallach half-line $\kappa > r - 1$, where the full scalar Verma module is
irreducible and unitary. -/
def IsContinuousWallach (r : ℕ) (κ : ℝ) : Prop := continuumEdge r < κ

/-- Discrete Wallach reduction points $\kappa \in \{0, 1, \dots, r - 1\}$, where the scalar
Verma module is reducible and its unique irreducible determinantal quotient is unitary. -/
def IsDiscreteWallach (r : ℕ) (κ : ℝ) : Prop := ∃ m < r, κ = (m : ℝ)

/-- Full Enright–Howe–Wallach unitary parameter predicate
$\kappa \in \{0, 1, \dots, r - 1\} \cup (r - 1, \infty)$ for $G = U(r, r)$. -/
def IsWallachParameter (r : ℕ) (κ : ℝ) : Prop :=
  IsDiscreteWallach r κ ∨ IsContinuousWallach r κ

/-- Harish-Chandra holomorphic discrete series range $\kappa > 2 r - 1$. -/
def IsHolomorphicDiscrete (r : ℕ) (κ : ℝ) : Prop := (2 * r : ℝ) - 1 < κ

/-- Set of unitary scalar highest-weight parameters $\mathcal{W}_r \subset \mathbb{R}$. -/
def wallachLocus (r : ℕ) : Set ℝ := {κ : ℝ | IsWallachParameter r κ}

@[scoped simp]
theorem mem_wallachLocus_iff (r : ℕ) (κ : ℝ) :
    κ ∈ wallachLocus r ↔ IsWallachParameter r κ := Iff.rfl

theorem isContinuousWallach_of_holomorphic {r : ℕ} (hr : 1 ≤ r) {κ : ℝ}
    (hκ : IsHolomorphicDiscrete r κ) : IsContinuousWallach r κ := by
  unfold IsHolomorphicDiscrete at hκ
  unfold IsContinuousWallach continuumEdge
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith

theorem isHolomorphicDiscrete_bergman {r : ℕ} (hr : 1 ≤ r) :
    IsHolomorphicDiscrete r (bergmanWeight r) := by
  unfold IsHolomorphicDiscrete bergmanWeight
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith

theorem not_isContinuousWallach_of_discrete {r : ℕ} {κ : ℝ}
    (hd : IsDiscreteWallach r κ) : ¬ IsContinuousWallach r κ := by
  rcases hd with ⟨m, hm, rfl⟩
  unfold IsContinuousWallach continuumEdge
  have hm1 : m + 1 ≤ r := hm
  have hmR : (m : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hm1
  linarith

/-- On the continuous Wallach half-line $\kappa > r - 1$, every Gindikin–Wallach eigenvalue
$c_r(\kappa, \mathbf{m})$ is strictly positive. -/
theorem pochhammerProd_pos_of_continuum {r : ℕ} {κ : ℝ}
    (hκ : IsContinuousWallach r κ) (m : Fin r → ℕ) : 0 < pochhammerProd r κ m := by
  unfold IsContinuousWallach continuumEdge at hκ
  unfold pochhammerProd rowPochhammer
  refine Finset.prod_pos ?_
  intro i _
  refine Finset.prod_pos ?_
  intro j _
  have hi : i.1 + 1 ≤ r := i.2
  have hiR : (i.1 : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hi
  have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

/-- At a discrete Wallach parameter $\kappa = m$, every partition of depth bounded by $m$
has strictly positive Pochhammer eigenvalue $c_r(m, \mu) > 0$. -/
theorem pochhammerProd_nat_pos_of_depth {r m : ℕ} {μ : Fin r → ℕ}
    (hbd : IsDepthBounded r m μ) : 0 < pochhammerProd r (m : ℝ) μ := by
  unfold pochhammerProd
  refine Finset.prod_pos ?_
  intro i _
  by_cases hi : i.1 < m
  · unfold rowPochhammer
    refine Finset.prod_pos ?_
    intro j _
    have hiR : (i.1 : ℝ) < (m : ℝ) := by exact_mod_cast hi
    have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  · rw [hbd i (le_of_not_gt hi), rowPochhammer_zero]
    exact zero_lt_one

/-- At a discrete Wallach parameter $\kappa = m$ ($m < r$), if $\mu_m \ge 1$, then
$c_r(m, \mu) = 0$. -/
theorem pochhammerProd_nat_eq_zero_of_pos {r m : ℕ} (hm : m < r) {μ : Fin r → ℕ}
    (hpos : 1 ≤ μ ⟨m, hm⟩) : pochhammerProd r (m : ℝ) μ = 0 := by
  unfold pochhammerProd
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨m, hm⟩ : Fin r)) ?_
  unfold rowPochhammer
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hpos) ?_
  simp

/-- Exact radical criterion on `Antitone` partitions at a discrete Wallach point $\kappa = m$
($m < r$): $c_r(m, \mu) = 0$ if and only if $1 \le \mu_m$. -/
theorem pochhammerProd_nat_eq_zero_iff {r m : ℕ} (hm : m < r) {μ : Fin r → ℕ}
    (hμ : Antitone μ) :
    pochhammerProd r (m : ℝ) μ = 0 ↔ 1 ≤ μ ⟨m, hm⟩ := by
  constructor
  · intro hz
    by_contra hlt
    have hzero : μ ⟨m, hm⟩ = 0 := by omega
    have hpos := pochhammerProd_nat_pos_of_depth ((isDepthBounded_antitone_iff hm hμ).mpr hzero)
    linarith
  · exact pochhammerProd_nat_eq_zero_of_pos hm

/-- Exact strict positivity criterion on `Antitone` partitions at $\kappa = m$ ($m < r$):
$0 < c_r(m, \mu)$ if and only if $\mu$ has depth at most $m$. -/
theorem pochhammerProd_nat_pos_iff {r m : ℕ} (hm : m < r) {μ : Fin r → ℕ}
    (hμ : Antitone μ) :
    0 < pochhammerProd r (m : ℝ) μ ↔ IsDepthBounded r m μ := by
  constructor
  · intro hpos
    rw [isDepthBounded_antitone_iff hm hμ]
    by_contra hne
    have hge : 1 ≤ μ ⟨m, hm⟩ := by omega
    have hz := pochhammerProd_nat_eq_zero_of_pos hm hge
    linarith
  · exact pochhammerProd_nat_pos_of_depth

/-- Global nonnegativity at every discrete Wallach point $\kappa = m$ ($m < r$):
$0 \le c_r(m, \mu)$ for all `Antitone` partitions $\mu$. -/
theorem pochhammerProd_nat_nonneg {r m : ℕ} (hm : m < r) {μ : Fin r → ℕ}
    (hμ : Antitone μ) : 0 ≤ pochhammerProd r (m : ℝ) μ := by
  by_cases hbd : IsDepthBounded r m μ
  · exact le_of_lt (pochhammerProd_nat_pos_of_depth hbd)
  · have hne : μ ⟨m, hm⟩ ≠ 0 := fun hz => hbd ((isDepthBounded_antitone_iff hm hμ).mpr hz)
    have hge : 1 ≤ μ ⟨m, hm⟩ := by omega
    rw [pochhammerProd_nat_eq_zero_of_pos hm hge]

/-- Indispensability of the Hua–Kostant `Antitone` dominance condition: whenever $m + 1 < r$,
there exists a non-`Antitone` tuple $\nu : \mathrm{Fin}\, r \to \mathbb{N}$ with
$c_r(m, \nu) < 0$. -/
theorem exists_neg_non_antitone {r m : ℕ} (hm : m + 1 < r) :
    ∃ ν : Fin r → ℕ, ¬ Antitone ν ∧ pochhammerProd r (m : ℝ) ν < 0 := by
  let lastIdx : Fin r := ⟨r - 1, by omega⟩
  let firstIdx : Fin r := ⟨0, by omega⟩
  let ν : Fin r → ℕ := fun i => if i = lastIdx then 1 else 0
  refine ⟨ν, ?_, ?_⟩
  · intro hant
    have hle : firstIdx ≤ lastIdx := Nat.zero_le (r - 1)
    have hcmp := hant hle
    have hne : firstIdx ≠ lastIdx := fun heq => by
      have hv : (0 : ℕ) = r - 1 := congrArg Fin.val heq
      omega
    have h0 : ν firstIdx = 0 := by simp [ν, hne]
    have h1 : ν lastIdx = 1 := by simp [ν]
    omega
  · unfold pochhammerProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastIdx)]
    have herase :
        (∏ i ∈ Finset.univ.erase lastIdx, rowPochhammer (m : ℝ) i.1 (ν i)) = 1 := by
      refine Finset.prod_eq_one ?_
      intro i hi
      have hne : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
      simp [ν, hne]
    rw [herase, mul_one]
    have hval : ν lastIdx = 1 := by simp [ν]
    rw [hval, rowPochhammer_one]
    have hlt : m < r - 1 := by omega
    have hltR : (m : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
    change (m : ℝ) - ((r - 1 : ℕ) : ℝ) < 0
    linarith

/-- Sharpness on $(-\infty, 0)$: for $r \ge 1$ and $\kappa < 0$, $c_r(\kappa, 1^1) = \kappa < 0$. -/
theorem pochhammerProd_colPart_one_neg {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : κ < 0) :
    pochhammerProd r κ (colPart r 1) < 0 := by
  rw [pochhammerProd_colPart_one hr κ]
  exact hκ

/-- Sharpness on every open non-unitary gap $(k, k + 1)$ with $k + 2 \le r$: the column-hook
partition $1^{k + 2}$ has $c_r(\kappa, 1^{k + 2}) < 0$. -/
theorem pochhammerProd_colPart_gap_neg {r k : ℕ} (hkr : k + 2 ≤ r) {κ : ℝ}
    (hk1 : (k : ℝ) < κ) (hk2 : κ < ((k + 1 : ℕ) : ℝ)) :
    pochhammerProd r κ (colPart r (k + 2)) < 0 := by
  have hlt : k + 1 < r := by omega
  rw [pochhammerProd_colPart_succ hlt κ, pochhammerProd_colPart_of_le (le_of_lt hlt) κ]
  have hpos : 0 < ∏ j ∈ Finset.range (k + 1), (κ - (j : ℝ)) := by
    refine Finset.prod_pos ?_
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjR : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    linarith
  exact mul_neg_of_pos_of_neg hpos (by linarith)

/-- Inductive interval-gap locator on $[0, n]$: any real $\kappa \in [0, n]$ avoiding
$\{0, 1, \dots, n\}$ lies strictly inside $(k, k + 1)$ for some $k < n$. -/
theorem exists_nat_gap_of_nonneg_of_le :
    ∀ {n : ℕ} {κ : ℝ},
      0 ≤ κ → κ ≤ (n : ℝ) → (∀ m ≤ n, κ ≠ (m : ℝ)) →
        ∃ k < n, (k : ℝ) < κ ∧ κ < ((k + 1 : ℕ) : ℝ)
  | 0, κ, h0, hn, hne => by
    have heq : κ = ((0 : ℕ) : ℝ) := by
      rw [Nat.cast_zero] at hn ⊢
      exact le_antisymm hn h0
    exact False.elim (hne 0 (le_refl 0) heq)
  | d + 1, κ, h0, hn, hne => by
    rcases le_or_gt κ (d : ℝ) with hle | hgt
    · obtain ⟨k, hk, hk1, hk2⟩ :=
        exists_nat_gap_of_nonneg_of_le h0 hle (fun m hm => hne m (Nat.le_succ_of_le hm))
      exact ⟨k, Nat.lt_succ_of_lt hk, hk1, hk2⟩
    · exact ⟨d, Nat.lt_succ_self d, hgt, lt_of_le_of_ne hn (hne (d + 1) (le_refl (d + 1)))⟩

/-- Enright–Howe–Wallach sharpness theorem: for every $r \ge 2$ and every $\kappa \in \mathbb{R}$
outside $\{0, 1, \dots, r - 1\} \cup (r - 1, \infty)$, there exists an explicit `Antitone`
column-hook partition $\mathbf{m}$ with $c_r(\kappa, \mathbf{m}) < 0$. -/
theorem exists_antitone_pochhammerProd_neg {r : ℕ} (hr : 2 ≤ r) {κ : ℝ}
    (hnot : ¬ IsWallachParameter r κ) :
    ∃ m : Fin r → ℕ, Antitone m ∧ pochhammerProd r κ m < 0 := by
  have hndisc : ¬ IsDiscreteWallach r κ := fun h => hnot (Or.inl h)
  have hncont : ¬ IsContinuousWallach r κ := fun h => hnot (Or.inr h)
  rcases lt_or_ge κ 0 with hneg | hnonneg
  · exact ⟨colPart r 1, antitone_colPart r 1, pochhammerProd_colPart_one_neg (by omega) hneg⟩
  · unfold IsContinuousWallach continuumEdge at hncont
    have hle : κ ≤ ((r - 1 : ℕ) : ℝ) := by
      have hr1 : 1 ≤ r := by omega
      rw [Nat.cast_sub hr1, Nat.cast_one]
      linarith
    have havoid : ∀ m ≤ r - 1, κ ≠ (m : ℝ) := fun m hm heq => hndisc ⟨m, by omega, heq⟩
    obtain ⟨k, hk, hk1, hk2⟩ := exists_nat_gap_of_nonneg_of_le hnonneg hle havoid
    exact ⟨colPart r (k + 2), antitone_colPart r (k + 2),
      pochhammerProd_colPart_gap_neg (by omega) hk1 hk2⟩

/-- Mode-wise Enright–Howe–Wallach classification ($r \ge 2$): $\kappa$ belongs to the Wallach
unitary locus $\{0, 1, \dots, r - 1\} \cup (r - 1, \infty)$ if and only if
$0 \le c_r(\kappa, \mathbf{m})$ for every `Antitone` partition $\mathbf{m}$. -/
theorem isWallachParameter_iff_nonneg {r : ℕ} (hr : 2 ≤ r) (κ : ℝ) :
    IsWallachParameter r κ ↔
      ∀ m : Fin r → ℕ, Antitone m → 0 ≤ pochhammerProd r κ m := by
  constructor
  · rintro (⟨m, hm, rfl⟩ | hcont) μ hμ
    · exact pochhammerProd_nat_nonneg hm hμ
    · exact le_of_lt (pochhammerProd_pos_of_continuum hcont μ)
  · intro hall
    by_contra hnot
    obtain ⟨m, hm, hneg⟩ := exists_antitone_pochhammerProd_neg hr hnot
    have hnonneg := hall m hm
    linarith

/-- Strict mode-wise Enright–Howe–Wallach characterization ($r \ge 2$): $c_r(\kappa, \mathbf{m})
> 0$ for every `Antitone` partition $\mathbf{m}$ if and only if $\kappa > r - 1$. -/
theorem isContinuousWallach_iff_pos {r : ℕ} (hr : 2 ≤ r) (κ : ℝ) :
    IsContinuousWallach r κ ↔
      ∀ m : Fin r → ℕ, Antitone m → 0 < pochhammerProd r κ m := by
  constructor
  · intro hcont m _
    exact pochhammerProd_pos_of_continuum hcont m
  · intro hall
    have hw : IsWallachParameter r κ :=
      (isWallachParameter_iff_nonneg hr κ).mpr (fun m hm => le_of_lt (hall m hm))
    rcases hw with ⟨m, hm, rfl⟩ | hcont
    · have hpos := hall (colPart r (m + 1)) (antitone_colPart r (m + 1))
      have hge1 : 1 ≤ colPart r (m + 1) ⟨m, hm⟩ := by simp [colPart]
      have hz := pochhammerProd_nat_eq_zero_of_pos hm hge1
      linarith
    · exact hcont

/-- Integer-weight Enright–Howe–Wallach decomposition: an integer scalar parameter
$k \in \mathbb{Z}$ lies in the Wallach locus if and only if either $k \in \{0, 1, \dots, r - 1\}$
or $k \ge r$. -/
theorem isWallachParameter_int_iff (r : ℕ) (k : ℤ) :
    IsWallachParameter r (k : ℝ) ↔ (∃ m < r, k = (m : ℤ)) ∨ (r : ℤ) ≤ k := by
  constructor
  · rintro (⟨m, hm, heq⟩ | hcont)
    · exact Or.inl ⟨m, hm, by exact_mod_cast heq⟩
    · right
      unfold IsContinuousWallach continuumEdge at hcont
      have hcast : (((r : ℤ) - 1 : ℤ) : ℝ) < (k : ℝ) := by
        push_cast
        exact hcont
      have hlt : (r : ℤ) - 1 < k := Int.cast_lt.mp hcast
      omega
  · rintro (⟨m, hm, rfl⟩ | hge)
    · exact Or.inl ⟨m, hm, rfl⟩
    · right
      unfold IsContinuousWallach continuumEdge
      have hgeR : ((r : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      have hrEq : ((r : ℤ) : ℝ) = (r : ℝ) := Int.cast_natCast r
      linarith

/-- Half-integer exclusion below $r - 1$: for any $r \in \mathbb{N}$ and $k \in \mathbb{Z}$, the
odd half-integer $(2 k + 1) / 2$ lies in the Wallach locus iff it belongs to $(r - 1, \infty)$. -/
theorem isWallachParameter_half_odd_iff (r : ℕ) (k : ℤ) :
    IsWallachParameter r (((2 * k + 1 : ℤ) : ℝ) / 2) ↔
      IsContinuousWallach r (((2 * k + 1 : ℤ) : ℝ) / 2) := by
  constructor
  · rintro (⟨m, _, heq⟩ | hcont)
    · exfalso
      have hmul : ((2 * k + 1 : ℤ) : ℝ) = 2 * (m : ℝ) := by linarith
      have h2 : ((2 * k + 1 : ℤ) : ℝ) = ((2 * (m : ℤ) : ℤ) : ℝ) := by
        rw [hmul]
        push_cast
        ring
      have hint : 2 * k + 1 = 2 * (m : ℤ) := Int.cast_injective h2
      omega
    · exact hcont
  · exact Or.inr

end UnitarityClassification

/-! ### Section 4: Multi-Mode Contravariant Shapovalov and Berezin–Wallach Pairings -/

section ShapovalovPairing

/-- Finitely supported Hua–Kostant mode submodule supported on `Antitone` partitions. -/
def partitionSubmodule (r : ℕ) : Submodule ℝ ((Fin r → ℕ) →₀ ℝ) :=
  Finsupp.supported ℝ ℝ {m : Fin r → ℕ | Antitone m}

/-- Submodule of `Antitone` mode vectors of depth bounded by $m$ (representing $L(-m \omega_0)$). -/
def boundedDepthSubmodule (r m : ℕ) : Submodule ℝ ((Fin r → ℕ) →₀ ℝ) :=
  Finsupp.supported ℝ ℝ {μ : Fin r → ℕ | Antitone μ ∧ IsDepthBounded r m μ}

/-- Determinantal minor-ideal submodule supported on `Antitone` partitions exceeding depth $m$. -/
def minorIdealSubmodule (r m : ℕ) : Submodule ℝ ((Fin r → ℕ) →₀ ℝ) :=
  Finsupp.supported ℝ ℝ {μ : Fin r → ℕ | Antitone μ ∧ ¬ IsDepthBounded r m μ}

theorem mem_partitionSubmodule_iff (r : ℕ) (u : (Fin r → ℕ) →₀ ℝ) :
    u ∈ partitionSubmodule r ↔ ∀ m ∈ u.support, Antitone m := by
  rw [partitionSubmodule, Finsupp.mem_supported]
  exact ⟨fun h m hm => h hm, fun h m hm => h m hm⟩

theorem mem_boundedDepthSubmodule_iff (r m : ℕ) (u : (Fin r → ℕ) →₀ ℝ) :
    u ∈ boundedDepthSubmodule r m ↔
      ∀ μ ∈ u.support, Antitone μ ∧ IsDepthBounded r m μ := by
  rw [boundedDepthSubmodule, Finsupp.mem_supported]
  exact ⟨fun h μ hμ => h hμ, fun h μ hμ => h μ hμ⟩

theorem mem_minorIdealSubmodule_iff (r m : ℕ) (u : (Fin r → ℕ) →₀ ℝ) :
    u ∈ minorIdealSubmodule r m ↔
      ∀ μ ∈ u.support, Antitone μ ∧ ¬ IsDepthBounded r m μ := by
  rw [minorIdealSubmodule, Finsupp.mem_supported]
  exact ⟨fun h μ hμ => h hμ, fun h μ hμ => h μ hμ⟩

theorem single_mem_partitionSubmodule {r : ℕ} {m : Fin r → ℕ} (hm : Antitone m) (a : ℝ) :
    Finsupp.single m a ∈ partitionSubmodule r := by
  rw [mem_partitionSubmodule_iff]
  intro μ hμ
  have heq : μ = m := Finset.mem_singleton.mp (Finsupp.support_single_subset hμ)
  rw [heq]
  exact hm

theorem boundedDepthSubmodule_le (r m : ℕ) :
    boundedDepthSubmodule r m ≤ partitionSubmodule r :=
  Finsupp.supported_mono (fun _ h => h.1)

theorem minorIdealSubmodule_le (r m : ℕ) :
    minorIdealSubmodule r m ≤ partitionSubmodule r :=
  Finsupp.supported_mono (fun _ h => h.1)

theorem disjoint_depth_minor (r m : ℕ) :
    Disjoint (boundedDepthSubmodule r m) (minorIdealSubmodule r m) := by
  rw [Submodule.disjoint_def]
  intro u hu1 hu2
  ext μ
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hne
  have hmem : μ ∈ u.support := Finsupp.mem_support_iff.mpr hne
  have h1 := (mem_boundedDepthSubmodule_iff r m u).mp hu1 μ hmem
  have h2 := (mem_minorIdealSubmodule_iff r m u).mp hu2 μ hmem
  exact h2.2 h1.2

theorem sup_depth_minor_eq_partition (r m : ℕ) :
    boundedDepthSubmodule r m ⊔ minorIdealSubmodule r m = partitionSubmodule r := by
  unfold boundedDepthSubmodule minorIdealSubmodule partitionSubmodule
  rw [← Finsupp.supported_union]
  congr 1
  ext μ
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · exact h
  · intro h
    by_cases hbd : IsDepthBounded r m μ
    · exact Or.inl ⟨h, hbd⟩
    · exact Or.inr ⟨h, hbd⟩

/-- Genuine non-scalar diagonal Shapovalov endomorphism acting on mode $m$ by $c_r(\kappa, m)$. -/
def shapovalovOp (r : ℕ) (κ : ℝ) :
    ((Fin r → ℕ) →₀ ℝ) →ₗ[ℝ] ((Fin r → ℕ) →₀ ℝ) :=
  Finsupp.lsum ℝ (fun m : Fin r → ℕ => pochhammerProd r κ m • Finsupp.lsingle m)

/-- Reciprocal Berezin–Wallach endomorphism acting on mode $m$ by $c_r(\kappa, m)^{-1}$. -/
def berezinOp (r : ℕ) (κ : ℝ) :
    ((Fin r → ℕ) →₀ ℝ) →ₗ[ℝ] ((Fin r → ℕ) →₀ ℝ) :=
  Finsupp.lsum ℝ (fun m : Fin r → ℕ => (pochhammerProd r κ m)⁻¹ • Finsupp.lsingle m)

@[scoped simp]
theorem shapovalovOp_single (r : ℕ) (κ : ℝ) (m : Fin r → ℕ) (a : ℝ) :
    shapovalovOp r κ (Finsupp.single m a) =
      Finsupp.single m (pochhammerProd r κ m * a) := by
  simp [shapovalovOp, smul_eq_mul]

@[scoped simp]
theorem berezinOp_single (r : ℕ) (κ : ℝ) (m : Fin r → ℕ) (a : ℝ) :
    berezinOp r κ (Finsupp.single m a) =
      Finsupp.single m ((pochhammerProd r κ m)⁻¹ * a) := by
  simp [berezinOp, smul_eq_mul]

theorem shapovalovOp_apply (r : ℕ) (κ : ℝ) (u : (Fin r → ℕ) →₀ ℝ) (μ : Fin r → ℕ) :
    shapovalovOp r κ u μ = pochhammerProd r κ μ * u μ := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ih₁, ih₂, mul_add]
  | single m a =>
    rw [shapovalovOp_single]
    by_cases h : m = μ
    · subst h
      simp
    · simp [h]

theorem berezinOp_apply (r : ℕ) (κ : ℝ) (u : (Fin r → ℕ) →₀ ℝ) (μ : Fin r → ℕ) :
    berezinOp r κ u μ = (pochhammerProd r κ μ)⁻¹ * u μ := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ih₁, ih₂, mul_add]
  | single m a =>
    rw [berezinOp_single]
    by_cases h : m = μ
    · subst h
      simp
    · simp [h]

theorem berezinOp_shapovalovOp_eq {r : ℕ} {κ : ℝ} {u : (Fin r → ℕ) →₀ ℝ}
    (hnz : ∀ μ ∈ u.support, pochhammerProd r κ μ ≠ 0) :
    berezinOp r κ (shapovalovOp r κ u) = u := by
  ext μ
  rw [berezinOp_apply, shapovalovOp_apply]
  by_cases hu : u μ = 0
  · simp [hu]
  · exact inv_mul_cancel_left₀ (hnz μ (Finsupp.mem_support_iff.mpr hu)) (u μ)

/-- Unconditional non-scalarity of `shapovalovOp` on `partitionSubmodule r` ($r \ge 2$). -/
theorem not_exists_smul_shapovalovOp {r : ℕ} (hr : 2 ≤ r) (κ : ℝ) :
    ¬ ∃ c : ℝ, ∀ u ∈ partitionSubmodule r, shapovalovOp r κ u = c • u := by
  rintro ⟨c, hc⟩
  have he0 := congrArg (fun f : (Fin r → ℕ) →₀ ℝ => f 0)
    (hc (Finsupp.single 0 1) (single_mem_partitionSubmodule (fun _ _ _ => le_refl 0) 1))
  simp [shapovalovOp_single] at he0
  have he1 := congrArg (fun f : (Fin r → ℕ) →₀ ℝ => f (colPart r 1))
    (hc (Finsupp.single (colPart r 1) 1) (single_mem_partitionSubmodule (antitone_colPart r 1) 1))
  rw [shapovalovOp_single, pochhammerProd_colPart_one (by omega) κ] at he1
  simp at he1
  have hκ1 : κ = ((1 : ℕ) : ℝ) := (he1.trans he0.symm).trans Nat.cast_one.symm
  have he2 := congrArg (fun f : (Fin r → ℕ) →₀ ℝ => f (colPart r 2))
    (hc (Finsupp.single (colPart r 2) 1) (single_mem_partitionSubmodule (antitone_colPart r 2) 1))
  have hz : pochhammerProd r ((1 : ℕ) : ℝ) (colPart r 2) = 0 :=
    pochhammerProd_nat_eq_zero_of_pos (by omega) (by simp [colPart])
  rw [shapovalovOp_single, hκ1, hz] at he2
  simp at he2
  linarith

/-- Unconditional non-scalarity of `berezinOp` on `partitionSubmodule r` ($r \ge 2$). -/
theorem not_exists_smul_berezinOp {r : ℕ} (hr : 2 ≤ r) (κ : ℝ) :
    ¬ ∃ c : ℝ, ∀ u ∈ partitionSubmodule r, berezinOp r κ u = c • u := by
  rintro ⟨c, hc⟩
  have he0 := congrArg (fun f : (Fin r → ℕ) →₀ ℝ => f 0)
    (hc (Finsupp.single 0 1) (single_mem_partitionSubmodule (fun _ _ _ => le_refl 0) 1))
  simp [berezinOp_single] at he0
  have he1 := congrArg (fun f : (Fin r → ℕ) →₀ ℝ => f (colPart r 1))
    (hc (Finsupp.single (colPart r 1) 1) (single_mem_partitionSubmodule (antitone_colPart r 1) 1))
  rw [berezinOp_single, pochhammerProd_colPart_one (by omega) κ] at he1
  simp at he1
  have hκ1 : κ = ((1 : ℕ) : ℝ) := (inv_eq_one.mp (he1.trans he0.symm)).trans Nat.cast_one.symm
  have he2 := congrArg (fun f : (Fin r → ℕ) →₀ ℝ => f (colPart r 2))
    (hc (Finsupp.single (colPart r 2) 1) (single_mem_partitionSubmodule (antitone_colPart r 2) 1))
  have hz : pochhammerProd r ((1 : ℕ) : ℝ) (colPart r 2) = 0 :=
    pochhammerProd_nat_eq_zero_of_pos (by omega) (by simp [colPart])
  rw [berezinOp_single, hκ1, hz] at he2
  simp at he2
  linarith

/-- Multi-mode contravariant Shapovalov pairing weighted by $c_r(\kappa, \mathbf{m})$. -/
def shapovalovPairing (r : ℕ) (κ : ℝ) (u v : (Fin r → ℕ) →₀ ℝ) : ℝ :=
  ∑ m ∈ u.support ∪ v.support, pochhammerProd r κ m * u m * v m

/-- Associated contravariant Shapovalov quadratic form $\langle u, u \rangle^{\mathrm{Shap}}$. -/
def shapovalovQuad (r : ℕ) (κ : ℝ) (u : (Fin r → ℕ) →₀ ℝ) : ℝ :=
  shapovalovPairing r κ u u

/-- Multi-mode reciprocal Berezin–Wallach pairing weighted by $c_r(\kappa, \mathbf{m})^{-1}$. -/
def berezinPairing (r : ℕ) (κ : ℝ) (u v : (Fin r → ℕ) →₀ ℝ) : ℝ :=
  ∑ m ∈ u.support ∪ v.support, (pochhammerProd r κ m)⁻¹ * u m * v m

/-- Associated reciprocal Berezin–Wallach quadratic norm $\langle u, u \rangle^{\mathrm{BW}}$. -/
def berezinQuad (r : ℕ) (κ : ℝ) (u : (Fin r → ℕ) →₀ ℝ) : ℝ :=
  berezinPairing r κ u u

theorem shapovalovPairing_symm (r : ℕ) (κ : ℝ) (u v : (Fin r → ℕ) →₀ ℝ) :
    shapovalovPairing r κ u v = shapovalovPairing r κ v u := by
  unfold shapovalovPairing
  rw [Finset.union_comm]
  refine Finset.sum_congr rfl ?_
  intro m _
  ring

theorem berezinPairing_symm (r : ℕ) (κ : ℝ) (u v : (Fin r → ℕ) →₀ ℝ) :
    berezinPairing r κ u v = berezinPairing r κ v u := by
  unfold berezinPairing
  rw [Finset.union_comm]
  refine Finset.sum_congr rfl ?_
  intro m _
  ring

theorem shapovalovPairing_eq_sum_subset (r : ℕ) (κ : ℝ) (u v : (Fin r → ℕ) →₀ ℝ)
    {S : Finset (Fin r → ℕ)} (hS : u.support ⊆ S) :
    shapovalovPairing r κ u v = ∑ m ∈ S, pochhammerProd r κ m * u m * v m := by
  unfold shapovalovPairing
  have h1 :
      (∑ m ∈ u.support ∪ v.support, pochhammerProd r κ m * u m * v m) =
        ∑ m ∈ u.support, pochhammerProd r κ m * u m * v m := by
    symm
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro m _ hnot
    simp [Finsupp.notMem_support_iff.mp hnot]
  rw [h1]
  refine Finset.sum_subset hS ?_
  intro m _ hnot
  simp [Finsupp.notMem_support_iff.mp hnot]

theorem shapovalovQuad_eq_sum (r : ℕ) (κ : ℝ) (u : (Fin r → ℕ) →₀ ℝ) :
    shapovalovQuad r κ u = ∑ m ∈ u.support, pochhammerProd r κ m * (u m) ^ 2 := by
  unfold shapovalovQuad
  rw [shapovalovPairing_eq_sum_subset r κ u u (Finset.Subset.refl u.support)]
  refine Finset.sum_congr rfl ?_
  intro m _
  ring

theorem berezinQuad_eq_sum (r : ℕ) (κ : ℝ) (u : (Fin r → ℕ) →₀ ℝ) :
    berezinQuad r κ u = ∑ m ∈ u.support, (pochhammerProd r κ m)⁻¹ * (u m) ^ 2 := by
  unfold berezinQuad berezinPairing
  rw [Finset.union_idempotent]
  refine Finset.sum_congr rfl ?_
  intro m _
  ring

theorem shapovalovPairing_add_left (r : ℕ) (κ : ℝ) (u₁ u₂ v : (Fin r → ℕ) →₀ ℝ) :
    shapovalovPairing r κ (u₁ + u₂) v =
      shapovalovPairing r κ u₁ v + shapovalovPairing r κ u₂ v := by
  rw [shapovalovPairing_eq_sum_subset r κ (u₁ + u₂) v Finsupp.support_add,
    shapovalovPairing_eq_sum_subset r κ u₁ v Finset.subset_union_left,
    shapovalovPairing_eq_sum_subset r κ u₂ v Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  simp only [Finsupp.add_apply]
  ring

theorem shapovalovPairing_smul_left (r : ℕ) (κ c : ℝ) (u v : (Fin r → ℕ) →₀ ℝ) :
    shapovalovPairing r κ (c • u) v = c * shapovalovPairing r κ u v := by
  rw [shapovalovPairing_eq_sum_subset r κ (c • u) v Finsupp.support_smul,
    shapovalovPairing_eq_sum_subset r κ u v (Finset.Subset.refl u.support), Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m _
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

/-- Genuine non-scalar $\mathbb{R}$-bilinear map packaging `shapovalovPairing` on partitions. -/
def shapovalovBilin (r : ℕ) (κ : ℝ) :
    ((Fin r → ℕ) →₀ ℝ) →ₗ[ℝ] ((Fin r → ℕ) →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => shapovalovPairing r κ u v
      map_add' := fun v₁ v₂ => by
        rw [shapovalovPairing_symm, shapovalovPairing_add_left,
          shapovalovPairing_symm r κ v₁ u, shapovalovPairing_symm r κ v₂ u]
      map_smul' := fun c v => by
        rw [shapovalovPairing_symm, shapovalovPairing_smul_left, shapovalovPairing_symm]
        rfl }
  map_add' u₁ u₂ := LinearMap.ext fun v => shapovalovPairing_add_left r κ u₁ u₂ v
  map_smul' c u := LinearMap.ext fun v => shapovalovPairing_smul_left r κ c u v

@[scoped simp]
theorem shapovalovBilin_apply (r : ℕ) (κ : ℝ) (u v : (Fin r → ℕ) →₀ ℝ) :
    shapovalovBilin r κ u v = shapovalovPairing r κ u v := rfl

@[scoped simp]
theorem shapovalovQuad_single (r : ℕ) (κ : ℝ) (m : Fin r → ℕ) (a : ℝ) :
    shapovalovQuad r κ (Finsupp.single m a) = pochhammerProd r κ m * a ^ 2 := by
  unfold shapovalovQuad
  rw [shapovalovPairing_eq_sum_subset r κ _ _ Finsupp.support_single_subset]
  simp
  ring

/-- Schur $K$-type orthogonality: distinct Hua–Kostant $K$-types $\mathbf{m}_1 \ne \mathbf{m}_2$
are orthogonal under `shapovalovPairing`. -/
theorem shapovalovPairing_single_orthogonal (r : ℕ) (κ : ℝ)
    {m₁ m₂ : Fin r → ℕ} (hne : m₁ ≠ m₂) (a b : ℝ) :
    shapovalovPairing r κ (Finsupp.single m₁ a) (Finsupp.single m₂ b) = 0 := by
  rw [shapovalovPairing_eq_sum_subset r κ _ _ Finsupp.support_single_subset]
  simp [hne.symm]

/-- Multi-mode Cauchy–Schwarz inequality on the Wallach unitary locus ($r \ge 2$). -/
theorem sq_shapovalovPairing_le {r : ℕ} (hr : 2 ≤ r) {κ : ℝ}
    (hw : IsWallachParameter r κ) {u v : (Fin r → ℕ) →₀ ℝ}
    (hu : u ∈ partitionSubmodule r) (hv : v ∈ partitionSubmodule r) :
    (shapovalovPairing r κ u v) ^ 2 ≤
      shapovalovQuad r κ u * shapovalovQuad r κ v := by
  let S := u.support ∪ v.support
  have hnonneg : ∀ m ∈ S, 0 ≤ pochhammerProd r κ m := by
    intro m hm
    rcases Finset.mem_union.mp hm with hmu | hmv
    · exact (isWallachParameter_iff_nonneg hr κ).mp hw m
        ((mem_partitionSubmodule_iff r u).mp hu m hmu)
    · exact (isWallachParameter_iff_nonneg hr κ).mp hw m
        ((mem_partitionSubmodule_iff r v).mp hv m hmv)
  have hterm : ∀ (w : (Fin r → ℕ) →₀ ℝ), w.support ⊆ S →
      shapovalovQuad r κ w = ∑ m ∈ S, (√(pochhammerProd r κ m) * w m) ^ 2 := by
    intro w hwS
    unfold shapovalovQuad
    rw [shapovalovPairing_eq_sum_subset r κ w w hwS]
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hsq := Real.mul_self_sqrt (hnonneg m hm)
    conv_lhs => rw [← hsq]
    ring
  have hlhs :
      shapovalovPairing r κ u v =
        ∑ m ∈ S, (√(pochhammerProd r κ m) * u m) * (√(pochhammerProd r κ m) * v m) := by
    unfold shapovalovPairing
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hsq := Real.mul_self_sqrt (hnonneg m hm)
    conv_lhs => rw [← hsq]
    ring
  rw [hlhs, hterm u Finset.subset_union_left, hterm v Finset.subset_union_right]
  exact Finset.sum_mul_sq_le_sq_mul_sq S _ _

/-- Multi-mode Enright–Howe–Wallach positive-semidefinite equivalence ($r \ge 2$). -/
theorem ehw_shapovalov_nonneg_iff {r : ℕ} (hr : 2 ≤ r) (κ : ℝ) :
    IsWallachParameter r κ ↔
      ∀ u ∈ partitionSubmodule r, 0 ≤ shapovalovQuad r κ u := by
  rw [isWallachParameter_iff_nonneg hr κ]
  constructor
  · intro hall u hu
    rw [shapovalovQuad_eq_sum]
    exact Finset.sum_nonneg fun m hm =>
      mul_nonneg (hall m ((mem_partitionSubmodule_iff r u).mp hu m hm)) (sq_nonneg (u m))
  · intro hquad m hm
    simpa using hquad (Finsupp.single m 1) (single_mem_partitionSubmodule hm 1)

/-- Multi-mode continuum strict-positivity equivalence ($r \ge 2$) for `shapovalovQuad` and
`berezinQuad`. -/
theorem ehw_continuum_pos_iff {r : ℕ} (hr : 2 ≤ r) (κ : ℝ) :
    IsContinuousWallach r κ ↔
      (∀ u ∈ partitionSubmodule r, u ≠ 0 → 0 < shapovalovQuad r κ u) ∧
        (∀ u ∈ partitionSubmodule r, u ≠ 0 → 0 < berezinQuad r κ u) := by
  rw [isContinuousWallach_iff_pos hr κ]
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · intro u hu hne
      obtain ⟨m₀, hm₀⟩ := Finsupp.support_nonempty_iff.mpr hne
      rw [shapovalovQuad_eq_sum]
      refine Finset.sum_pos' ?_ ⟨m₀, hm₀, mul_pos
        (hall m₀ ((mem_partitionSubmodule_iff r u).mp hu m₀ hm₀))
        (sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hm₀))⟩
      exact fun m hm => mul_nonneg
        (le_of_lt (hall m ((mem_partitionSubmodule_iff r u).mp hu m hm))) (sq_nonneg (u m))
    · intro u hu hne
      obtain ⟨m₀, hm₀⟩ := Finsupp.support_nonempty_iff.mpr hne
      rw [berezinQuad_eq_sum]
      refine Finset.sum_pos' ?_ ⟨m₀, hm₀, mul_pos
        (inv_pos.mpr (hall m₀ ((mem_partitionSubmodule_iff r u).mp hu m₀ hm₀)))
        (sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hm₀))⟩
      exact fun m hm => mul_nonneg
        (le_of_lt (inv_pos.mpr (hall m ((mem_partitionSubmodule_iff r u).mp hu m hm))))
        (sq_nonneg (u m))
  · rintro ⟨hshap, _⟩ m hm
    have hne : (Finsupp.single m (1 : ℝ)) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    simpa using hshap (Finsupp.single m 1) (single_mem_partitionSubmodule hm 1) hne

/-- Exact radical identification at a discrete Wallach point $\kappa = m$ ($m < r$): a mode vector
$u$ in `partitionSubmodule r` lies in the radical of `shapovalovPairing` if and only if
$u$ belongs to `minorIdealSubmodule r m`. -/
theorem radical_shapovalov_nat_iff {r m : ℕ} (hm : m < r) {u : (Fin r → ℕ) →₀ ℝ}
    (hu : u ∈ partitionSubmodule r) :
    (∀ v ∈ partitionSubmodule r, shapovalovPairing r (m : ℝ) u v = 0) ↔
      u ∈ minorIdealSubmodule r m := by
  constructor
  · intro hrad
    rw [mem_minorIdealSubmodule_iff]
    intro μ hμ
    have hant : Antitone μ := (mem_partitionSubmodule_iff r u).mp hu μ hμ
    refine ⟨hant, fun hbd => ?_⟩
    have hv := hrad (Finsupp.single μ 1) (single_mem_partitionSubmodule hant 1)
    have hv0 : pochhammerProd r (m : ℝ) μ * u μ = 0 := by
      rw [shapovalovPairing_symm,
        shapovalovPairing_eq_sum_subset r (m : ℝ) _ _ Finsupp.support_single_subset] at hv
      simpa using hv
    have hpos := pochhammerProd_nat_pos_of_depth hbd
    have hunz : u μ ≠ 0 := Finsupp.mem_support_iff.mp hμ
    rcases mul_eq_zero.mp hv0 with hpz | huz
    · linarith
    · exact hunz huz
  · intro hminor v _
    rw [shapovalovPairing_eq_sum_subset r (m : ℝ) u v (Finset.Subset.refl u.support)]
    refine Finset.sum_eq_zero ?_
    intro μ hμ
    have hmem := (mem_minorIdealSubmodule_iff r m u).mp hminor μ hμ
    have hne0 : μ ⟨m, hm⟩ ≠ 0 := fun hz => hmem.2 ((isDepthBounded_antitone_iff hm hmem.1).mpr hz)
    have hge1 : 1 ≤ μ ⟨m, hm⟩ := by omega
    rw [pochhammerProd_nat_eq_zero_of_pos hm hge1]
    ring

/-- Unitarity of the irreducible Wallach quotient $L(-m \omega_0)$ ($m < r$): on the bounded-depth
complement `boundedDepthSubmodule r m`, both `shapovalovQuad` and `berezinQuad` are strictly
positive definite on every nonzero mode vector. -/
theorem quotient_unitarity_discrete {r m : ℕ} {u : (Fin r → ℕ) →₀ ℝ}
    (hu : u ∈ boundedDepthSubmodule r m) (hne : u ≠ 0) :
    0 < shapovalovQuad r (m : ℝ) u ∧ 0 < berezinQuad r (m : ℝ) u := by
  obtain ⟨μ₀, hμ₀⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hmem0 := (mem_boundedDepthSubmodule_iff r m u).mp hu μ₀ hμ₀
  have hpos0 := pochhammerProd_nat_pos_of_depth hmem0.2
  have hnz0 : u μ₀ ≠ 0 := Finsupp.mem_support_iff.mp hμ₀
  constructor
  · rw [shapovalovQuad_eq_sum]
    refine Finset.sum_pos' ?_ ⟨μ₀, hμ₀, mul_pos hpos0 (sq_pos_of_ne_zero hnz0)⟩
    intro μ hμ
    have hmem := (mem_boundedDepthSubmodule_iff r m u).mp hu μ hμ
    exact mul_nonneg (le_of_lt (pochhammerProd_nat_pos_of_depth hmem.2)) (sq_nonneg (u μ))
  · rw [berezinQuad_eq_sum]
    refine Finset.sum_pos' ?_ ⟨μ₀, hμ₀, mul_pos (inv_pos.mpr hpos0) (sq_pos_of_ne_zero hnz0)⟩
    intro μ hμ
    have hmem := (mem_boundedDepthSubmodule_iff r m u).mp hu μ hμ
    exact mul_nonneg (le_of_lt (inv_pos.mpr (pochhammerProd_nat_pos_of_depth hmem.2)))
      (sq_nonneg (u μ))

end ShapovalovPairing

/-! ### Section 5: Finite Discrete Wallach Reduction Set and Exact Cardinality -/

section DiscreteWallachSet

/-- Finite index type for the discrete Wallach reduction set $\{0, 1, \dots, r - 1\}$. -/
def WallachPoint (r : ℕ) : Type := Fin r

/-- Canonical `Fintype` instance enumerating the discrete reduction subtype `WallachPoint r`. -/
scoped instance instWallachFintype (r : ℕ) : Fintype (WallachPoint r) :=
  inferInstanceAs (Fintype (Fin r))

/-- Canonical `Finite` instance on the discrete reduction subtype `WallachPoint r`. -/
scoped instance instWallachFinite (r : ℕ) : Finite (WallachPoint r) :=
  inferInstanceAs (Finite (Fin r))

/-- Canonical `DecidableEq` instance on the discrete reduction subtype `WallachPoint r`. -/
scoped instance instWallachDecidable (r : ℕ) : DecidableEq (WallachPoint r) :=
  inferInstanceAs (DecidableEq (Fin r))

/-- Spectral highest-weight embedding $p \mapsto (p : \mathbb{R})$ of `WallachPoint r`. -/
def wallachPointWeight (r : ℕ) (p : WallachPoint r) : ℝ := ((p : Fin r).1 : ℝ)

/-- Determinantal corank $r - p \ge 1$ associated to a discrete Wallach point $p < r$. -/
def wallachPointCorank (r : ℕ) (p : WallachPoint r) : ℕ := corankGuard r (p : Fin r).1

/-- Complex Gelfand–Kirillov dimension $r^2 - (r - p)^2$ of the $p$-th Wallach module. -/
def wallachOrbitDim (r : ℕ) (p : WallachPoint r) : ℕ := orbitDim r (p : Fin r).1

theorem wallachPointWeight_injective (r : ℕ) : Function.Injective (wallachPointWeight r) :=
  fun _ _ heq => Fin.ext (Nat.cast_injective heq)

theorem range_wallachPointWeight (r : ℕ) :
    Set.range (wallachPointWeight r) = {κ : ℝ | IsDiscreteWallach r κ} := by
  ext κ
  exact ⟨fun ⟨p, hp⟩ => ⟨(p : Fin r).1, (p : Fin r).2, hp.symm⟩,
    fun ⟨m, hm, hκ⟩ => ⟨(⟨m, hm⟩ : Fin r), hκ.symm⟩⟩

theorem isWallachParameter_point (r : ℕ) (p : WallachPoint r) :
    IsWallachParameter r (wallachPointWeight r p) :=
  Or.inl ⟨(p : Fin r).1, (p : Fin r).2, rfl⟩

theorem wallachPointCorank_pos (r : ℕ) (p : WallachPoint r) :
    1 ≤ wallachPointCorank r p := by
  unfold wallachPointCorank corankGuard
  have hp : (p : Fin r).1 < r := (p : Fin r).2
  omega

theorem wallachOrbitDim_lt_hol (r : ℕ) (p : WallachPoint r) :
    wallachOrbitDim r p < holTangentDim r := by
  unfold wallachOrbitDim
  have hsum := orbitDim_add_minorCodim r (p : Fin r).1
  have hcpos := wallachPointCorank_pos r p
  unfold wallachPointCorank at hcpos
  have hmcpos : 1 ≤ minorCodim r (p : Fin r).1 := by
    unfold minorCodim
    nlinarith
  omega

@[scoped simp]
theorem fintypeCard_wallachPoint (r : ℕ) : Fintype.card (WallachPoint r) = r :=
  Fintype.card_fin r

@[scoped simp]
theorem natCard_wallachPoint (r : ℕ) : Nat.card (WallachPoint r) = r := by
  rw [Nat.card_eq_fintype_card, fintypeCard_wallachPoint]

theorem two_le_natCard_wallachPoint {r : ℕ} (hr : 2 ≤ r) :
    2 ≤ Nat.card (WallachPoint r) := by
  simpa [natCard_wallachPoint] using hr

theorem natCard_discreteSubtype (r : ℕ) :
    Nat.card {κ : ℝ // IsDiscreteWallach r κ} = r := by
  let f : WallachPoint r → {κ : ℝ // IsDiscreteWallach r κ} :=
    fun p => ⟨wallachPointWeight r p, ⟨(p : Fin r).1, (p : Fin r).2, rfl⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun p₁ p₂ heq => wallachPointWeight_injective r (congrArg Subtype.val heq),
      fun ⟨_, m, hm, rfl⟩ => ⟨(⟨m, hm⟩ : Fin r), rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), natCard_wallachPoint]

end DiscreteWallachSet

/-! ### Section 6: Concrete Ground Producers and Non-Unitary Gap Counterexamples -/

section GroundExamples

/-- Concrete continuum Wallach frame for $U(2, 2)$ at $\kappa = 5 / 2 > 1$ with corank $1$. -/
def continuumRankTwo : WallachFrame := { tubeRank := 2, corank := 1, spectralParam := 5 / 2 }

/-- Concrete continuum Wallach frame for $U(3, 3)$ at $\kappa = 7 / 2 > 2$ with corank $2$. -/
def continuumRankThree : WallachFrame := { tubeRank := 3, corank := 2, spectralParam := 7 / 2 }

/-- Concrete continuum Wallach frame for $U(4, 4)$ at $\kappa = 9 / 2 > 3$ with corank $3$. -/
def continuumRankFour : WallachFrame := { tubeRank := 4, corank := 3, spectralParam := 9 / 2 }

/-- Concrete discrete Wallach frame for $U(3, 3)$ at $\kappa = 1$ with corank $2$. -/
def discreteRankThree : WallachFrame := { tubeRank := 3, corank := 2, spectralParam := 1 }

/-- Concrete discrete Wallach frame for $U(4, 4)$ at $\kappa = 3$ with corank $1$. -/
def discreteRankFour : WallachFrame := { tubeRank := 4, corank := 1, spectralParam := 3 }

/-- Multi-mode Hua–Kostant wavepacket on $U(2, 2)$ superposing staircase and symmetric modes. -/
def packetRankTwo : (Fin 2 → ℕ) →₀ ℝ :=
  Finsupp.single (stairPart 2 1) 2 + Finsupp.single (rowPart 2 3) 5

/-- Multi-mode Hua–Kostant wavepacket on $U(3, 3)$ superposing staircase and rectangular modes. -/
def packetRankThree : (Fin 3 → ℕ) →₀ ℝ :=
  Finsupp.single (stairPart 3 1) 3 + Finsupp.single (rectPart 3 2 2) 4

/-- Multi-mode Hua–Kostant wavepacket on $U(4, 4)$ superposing staircase and rectangular modes. -/
def packetRankFour : (Fin 4 → ℕ) →₀ ℝ :=
  Finsupp.single (stairPart 4 1) 2 + Finsupp.single (rectPart 4 3 2) 7

/-- Ground counterexample mode in the negative half-line gap $\kappa = -1 / 2$ ($r = 2$). -/
def gapNegHalf : (Fin 2 → ℕ) →₀ ℝ := Finsupp.single (colPart 2 1) 2

/-- Ground counterexample mode in the first open gap $\kappa = 1 / 2 \in (0, 1)$ ($r = 2$). -/
def gapOneHalf : (Fin 2 → ℕ) →₀ ℝ := Finsupp.single (colPart 2 2) 2

/-- Ground counterexample mode in the second open gap $\kappa = 3 / 2 \in (1, 2)$ ($r = 3$). -/
def gapThreeHalves : (Fin 3 → ℕ) →₀ ℝ := Finsupp.single (colPart 3 3) 4

/-- Ground counterexample mode in the third open gap $\kappa = 5 / 2 \in (2, 3)$ ($r = 4$). -/
def gapFiveHalves : (Fin 4 → ℕ) →₀ ℝ := Finsupp.single (colPart 4 4) 4

theorem continuum_frames_verified :
    IsContinuumFrame continuumRankTwo ∧
      IsContinuumFrame continuumRankThree ∧
      IsContinuumFrame continuumRankFour ∧
      continuumRankTwo.tubeRank + continuumRankThree.corank = 4 ∧
      continuumRankFour.spectralParam - continuumRankTwo.spectralParam = 2 := by
  unfold IsContinuumFrame continuumRankTwo continuumRankThree continuumRankFour continuumEdge
  norm_num

theorem discrete_frames_verified :
    IsDiscreteFrame discreteRankThree ∧
      IsDiscreteFrame discreteRankFour ∧
      orbitDim discreteRankThree.tubeRank
        (discreteRankThree.tubeRank - discreteRankThree.corank) = 5 ∧
      orbitDim discreteRankFour.tubeRank
        (discreteRankFour.tubeRank - discreteRankFour.corank) = 15 ∧
      discreteRankFour.spectralParam - discreteRankThree.spectralParam = 2 := by
  unfold IsDiscreteFrame discreteRankThree discreteRankFour orbitDim minorCodim corankGuard
    holTangentDim
  norm_num

theorem isContinuumFrame_continuumRankTwo : IsContinuumFrame continuumRankTwo :=
  continuum_frames_verified.1

theorem isDiscreteFrame_discreteRankThree : IsDiscreteFrame discreteRankThree :=
  discrete_frames_verified.1

theorem add_single_ne_zero {r : ℕ} {m₁ m₂ : Fin r → ℕ} (hdiff : m₂ ≠ m₁) {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) :
    Finsupp.single m₁ a + Finsupp.single m₂ b ≠ 0 := by
  intro hz
  have hval := congrArg (fun f : (Fin r → ℕ) →₀ ℝ => f m₁) hz
  exact ha (by simpa [hdiff] using hval)

theorem packets_unitary_pos :
    0 < shapovalovQuad continuumRankTwo.tubeRank continuumRankTwo.spectralParam packetRankTwo ∧
      0 < berezinQuad continuumRankThree.tubeRank
        continuumRankThree.spectralParam packetRankThree ∧
      0 < shapovalovQuad continuumRankFour.tubeRank
        continuumRankFour.spectralParam packetRankFour := by
  have hmem2 : packetRankTwo ∈ partitionSubmodule 2 :=
    Submodule.add_mem _ (single_mem_partitionSubmodule (antitone_stairPart 2 1) 2)
      (single_mem_partitionSubmodule (antitone_rowPart 2 3) 5)
  have hmem3 : packetRankThree ∈ partitionSubmodule 3 :=
    Submodule.add_mem _ (single_mem_partitionSubmodule (antitone_stairPart 3 1) 3)
      (single_mem_partitionSubmodule (antitone_rectPart 3 2 2) 4)
  have hmem4 : packetRankFour ∈ partitionSubmodule 4 :=
    Submodule.add_mem _ (single_mem_partitionSubmodule (antitone_stairPart 4 1) 2)
      (single_mem_partitionSubmodule (antitone_rectPart 4 3 2) 7)
  have hne2 : packetRankTwo ≠ 0 := add_single_ne_zero
    (fun heq => by simpa [rowPart, stairPart] using congrFun heq ⟨0, by norm_num⟩) (by norm_num) 5
  have hne3 : packetRankThree ≠ 0 := add_single_ne_zero
    (fun heq => by simpa [rectPart, stairPart] using congrFun heq ⟨0, by norm_num⟩) (by norm_num) 4
  have hne4 : packetRankFour ≠ 0 := add_single_ne_zero
    (fun heq => by simpa [rectPart, stairPart] using congrFun heq ⟨0, by norm_num⟩) (by norm_num) 7
  have hc2 : IsContinuousWallach 2 (5 / 2) := by norm_num [IsContinuousWallach, continuumEdge]
  have hc3 : IsContinuousWallach 3 (7 / 2) := by norm_num [IsContinuousWallach, continuumEdge]
  have hc4 : IsContinuousWallach 4 (9 / 2) := by norm_num [IsContinuousWallach, continuumEdge]
  exact ⟨((ehw_continuum_pos_iff (by norm_num) (5 / 2)).mp hc2).1 packetRankTwo hmem2 hne2,
    ((ehw_continuum_pos_iff (by norm_num) (7 / 2)).mp hc3).2 packetRankThree hmem3 hne3,
    ((ehw_continuum_pos_iff (by norm_num) (9 / 2)).mp hc4).1 packetRankFour hmem4 hne4⟩

theorem gap_counterexamples_neg :
    shapovalovQuad 2 (-1 / 2) gapNegHalf < 0 ∧
      shapovalovQuad 2 (1 / 2) gapOneHalf < 0 ∧
      shapovalovQuad 3 (3 / 2) gapThreeHalves < 0 ∧
      shapovalovQuad 4 (5 / 2) gapFiveHalves < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gapNegHalf, shapovalovQuad_single, pochhammerProd_colPart_one (by norm_num) (-1 / 2)]
    norm_num
  · rw [gapOneHalf, shapovalovQuad_single]
    have hneg : pochhammerProd 2 (1 / 2) (colPart 2 2) < 0 :=
      pochhammerProd_colPart_gap_neg (k := 0) (by norm_num) (by norm_num) (by norm_num)
    nlinarith
  · rw [gapThreeHalves, shapovalovQuad_single]
    have hneg : pochhammerProd 3 (3 / 2) (colPart 3 3) < 0 :=
      pochhammerProd_colPart_gap_neg (k := 1) (by norm_num) (by norm_num) (by norm_num)
    nlinarith
  · rw [gapFiveHalves, shapovalovQuad_single]
    have hneg : pochhammerProd 4 (5 / 2) (colPart 4 4) < 0 :=
      pochhammerProd_colPart_gap_neg (k := 2) (by norm_num) (by norm_num) (by norm_num)
    nlinarith

theorem rank_transition_separation :
    (IsWallachParameter 2 (3 / 2) ∧ ¬ IsWallachParameter 3 (3 / 2)) ∧
      (IsWallachParameter 3 (5 / 2) ∧ ¬ IsWallachParameter 4 (5 / 2)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · right
    unfold IsContinuousWallach continuumEdge
    norm_num
  · intro hw
    have hq := (ehw_shapovalov_nonneg_iff (by norm_num) (3 / 2)).mp hw gapThreeHalves
      (single_mem_partitionSubmodule (antitone_colPart 3 3) 4)
    have hneg := gap_counterexamples_neg.2.2.1
    linarith
  · right
    unfold IsContinuousWallach continuumEdge
    norm_num
  · intro hw
    have hq := (ehw_shapovalov_nonneg_iff (by norm_num) (5 / 2)).mp hw gapFiveHalves
      (single_mem_partitionSubmodule (antitone_colPart 4 4) 4)
    have hneg := gap_counterexamples_neg.2.2.2
    linarith

end GroundExamples

end RepresentationTheory.RealReductive.WallachReductionSet
