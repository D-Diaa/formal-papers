module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.Spectral.NeumannSpectrum.Asymptotics
public import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Spectrum
public import PaperLib.Meta.Megatheorem
public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.PDE.Spectrum.Sequence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.PDE.DirichletProblem

/-!
# Seeley Weyl Remainder Estimates, Eigenvalue Inversion, and One-Dimensional Sharpness

Sharp $O(\lambda^{(d-1)/2})$ Weyl counting-function remainder theory for variational Laplacians
on nonempty smooth bounded Euclidean domains $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) sandwiched
between the Neumann and Dirichlet energy forms, specializing to the Dirichlet and Robin Laplacians,
asymptotic inversion from counting remainders to distinct-eigenvalue remainders $O(k^{1/d})$, and
unconditional one-dimensional base-case and sharpness results:

1. **Eigenvalue counting function (`PaperLib.MeasureTheory.eigenvalueCountingLe`)**: cardinal
   $\#\{k \in \mathbb{N} : \nu_k \le \lambda\}$ of sublevel indices, monotonicity under
   $\nu_k \to +\infty$, and positivity when $\nu_0 \le \lambda$.
2. **Asymptotic counting-to-eigenvalue inversion
   (`PaperLib.MeasureTheory.eigenvalue_weyl_remainder_of_counting_remainder`)**: proved under
   standard Lean axioms via the mean value inequality on positive real powers, converting
   $\kappa_\ell - W \mu_\ell^{d/2} = O(\mu_\ell^{(d-1)/2})$ into
   $\mu_\ell - W^{-2/d} \kappa_\ell^{2/d} = O(\kappa_\ell^{1/d})$.
3. **One-dimensional base case and sharpness under standard Lean axioms
   (`PaperLib.MeasureTheory.interval_dirichlet_weyl_remainder`,
   `PaperLib.MeasureTheory.not_exists_two_term_weyl_counting_interval`,
   `PaperLib.MeasureTheory.not_weyl_remainder_of_scaled_interval_dirichlet`)**: exact bound
   $|N_\nu(\lambda) - L_{0,1}(b-a)\lambda^{1/2}| \le 1$ on $(a, b)$, impossibility of any
   two-term Weyl counting expansion $c_1 \lambda^{1/2}(1 + c_2 \lambda^{-1/2}(1 + \eta(\lambda)))$
   with $c_1 > 0$ and $\eta(\lambda) \to 0$ on $(0, \pi)$, and failure of the $O(1)$ remainder for
   non-unit principal-symbol scaling $c (k + 1)^2$ ($c > 0$, $c \neq 1$).
4. **Unified Seeley--Ivrii--Pham The Lai--Hörmander--Safarov--Vassiliev variational Weyl remainder
   megatheorem and corollaries**:
   `PaperLib.MeasureTheory.seeley_ivrii_hormander_variational_weyl_remainder`, deriving
   `PaperLib.MeasureTheory.seeley_dirichlet_weyl_remainder`,
   `PaperLib.MeasureTheory.seeley_robin_weyl_remainder`,
   `PaperLib.MeasureTheory.dirichlet_distinct_eigenvalue_weyl_remainder`, and
   `PaperLib.MeasureTheory.robin_distinct_eigenvalue_weyl_remainder`.

## Main definitions

* `PaperLib.MeasureTheory.eigenvalueCountingLe`: eigenvalue counting function
  $\#\{k \in \mathbb{N} : \nu_k \le \lambda\}$.

## Main results

* `PaperLib.MeasureTheory.eigenvalueCountingLe_def`,
  `PaperLib.MeasureTheory.eigenvalueCountingLe_mono`,
  `PaperLib.MeasureTheory.one_le_eigenvalueCountingLe`: basic properties of the counting function.
* `PaperLib.MeasureTheory.eigenvalue_weyl_remainder_of_counting_remainder`: asymptotic inversion
  from counting-function remainders to eigenvalue remainders.
* `PaperLib.MeasureTheory.interval_dirichlet_weyl_remainder`,
  `PaperLib.MeasureTheory.not_exists_two_term_weyl_counting_interval`,
  `PaperLib.MeasureTheory.not_weyl_remainder_of_scaled_interval_dirichlet`: one-dimensional
  Dirichlet base case, failure of a two-term Weyl counting expansion on $(0, \pi)$, and sharpness
  of the unit-symbol variational bracket.
* `PaperLib.MeasureTheory.seeley_ivrii_hormander_variational_weyl_remainder`: unified sharp
  $O(\lambda^{(d-1)/2})$ Weyl remainder pillar for symmetric variational forms sandwiched between
  the Neumann and Dirichlet forms on smooth bounded Euclidean domains.
* `PaperLib.MeasureTheory.seeley_dirichlet_weyl_remainder`,
  `PaperLib.MeasureTheory.seeley_robin_weyl_remainder`,
  `PaperLib.MeasureTheory.dirichlet_distinct_eigenvalue_weyl_remainder`,
  `PaperLib.MeasureTheory.robin_distinct_eigenvalue_weyl_remainder`: Dirichlet and Robin counting
  and distinct-eigenvalue Weyl remainders derived as `@[megatheorem_corollary]` consequences.

## References

* R. Seeley, *A sharp asymptotic remainder estimate for the eigenvalues of the Laplacian in a
  domain of $\mathbb{R}^3$*, Adv. Math. 29 (1978), no. 2, 244–269,
  doi:10.1016/0001-8708(78)90013-0.
* R. Seeley, *An estimate near the boundary for the spectral function of the Laplace operator*,
  Amer. J. Math. 102 (1980), no. 5, 869–902, doi:10.2307/2374196.
* V. Ya. Ivrii, *Second term of the spectral asymptotic expansion of the Laplace–Beltrami operator
  on manifolds with boundary*, Funct. Anal. Appl. 14 (1980), no. 2, 98–106,
  doi:10.1007/BF01086550.
* Pham The Lai, *Meilleures estimations asymptotiques des restes de la fonction spectrale et des
  valeurs propres relatifs au laplacien*, Math. Scand. 48 (1981), 5–38.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral
  Operators*, Grundlehren der mathematischen Wissenschaften 275, Springer, 1985 (Classics in
  Mathematics reprint, 2009), Chapter XXIX, Section 29.3, Theorem 29.3.3,
  doi:10.1007/978-3-642-00136-9.
* Yu. Safarov and D. Vassiliev, *The Asymptotic Distribution of Eigenvalues of Partial Differential
  Operators*, Translations of Mathematical Monographs 155, American Mathematical Society, 1996/1997,
  Chapter 1, Theorem 1.6.1 and Corollary 1.6.2, ISBN 978-0-8218-0921-1, doi:10.1090/mmono/155.
* M. Dimassi and J. Sjöstrand, *Spectral Asymptotics in the Semi-Classical Limit*, London
  Mathematical Society Lecture Note Series 268, Cambridge University Press, 1999,
  doi:10.1017/CBO9780511662195.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### 1. Eigenvalue Counting Function and Basic Monotonicity -/

/-- Eigenvalue counting function `#{k : ℕ | ev k ≤ lam}` up to threshold `lam : ℝ` (returning `0`
via `Set.ncard` only if the sublevel set is infinite, which never occurs when `ev` diverges to
`+∞`). -/
def eigenvalueCountingLe (ev : ℕ → ℝ) (lam : ℝ) : ℕ :=
  ({k : ℕ | ev k ≤ lam}).ncard

/-- Definitional unfolding of `eigenvalueCountingLe`. -/
theorem eigenvalueCountingLe_def (ev : ℕ → ℝ) (lam : ℝ) :
    eigenvalueCountingLe ev lam = ({k : ℕ | ev k ≤ lam}).ncard := by
  rfl

private lemma finite_setOf_le_of_tendsto_atTop {ev : ℕ → ℝ} (hev : Tendsto ev atTop atTop)
    (lam : ℝ) : {k : ℕ | ev k ≤ lam}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.eventually (eventually_gt_atTop lam))
  exact (Finset.range N).finite_toSet.subset fun k hk ↦
    Finset.mem_coe.mpr (Finset.mem_range.mpr (not_le.mp fun hkN ↦ (hN k hkN).not_ge hk))

/-- Monotonicity of `eigenvalueCountingLe ev` whenever `Tendsto ev atTop atTop`. -/
theorem eigenvalueCountingLe_mono {ev : ℕ → ℝ} (hev : Tendsto ev atTop atTop) :
    Monotone (eigenvalueCountingLe ev) := fun _ μ hle ↦
  Set.ncard_le_ncard (fun _ hk ↦ le_trans hk hle) (finite_setOf_le_of_tendsto_atTop hev μ)

/-- Lower bound `1 ≤ eigenvalueCountingLe ev lam` when `ev 0 ≤ lam` and `Tendsto ev atTop atTop`.
-/
theorem one_le_eigenvalueCountingLe {ev : ℕ → ℝ} {lam : ℝ} (h0 : ev 0 ≤ lam)
    (hev : Tendsto ev atTop atTop) : 1 ≤ eigenvalueCountingLe ev lam :=
  Nat.succ_le_of_lt ((Set.ncard_pos (finite_setOf_le_of_tendsto_atTop hev lam)).mpr ⟨0, h0⟩)

private lemma eigenvalueCountingLe_eq_of_iff_lt {ev : ℕ → ℝ} {lam : ℝ} {m : ℕ}
    (h : ∀ k : ℕ, ev k ≤ lam ↔ k < m) : eigenvalueCountingLe ev lam = m := by
  have hset : {k : ℕ | ev k ≤ lam} = ↑(Finset.range m) := by
    ext k
    simp [h k]
  rw [eigenvalueCountingLe_def, hset, Set.ncard_coe_finset, Finset.card_range]

/-! ### 2. Asymptotic Inversion from Counting Remainder to Eigenvalue Remainder -/

private lemma rpow_le_max_endpoints {β t : ℝ} (ht_lo : (1 : ℝ) / 2 ≤ t)
    (ht_hi : t ≤ (3 : ℝ) / 2) :
    t ^ β ≤ max (((1 : ℝ) / 2) ^ β) (((3 : ℝ) / 2) ^ β) := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht_lo
  rcases le_or_gt 0 β with hβ | hβ
  · exact (Real.rpow_le_rpow ht_pos.le ht_hi hβ).trans (le_max_right _ _)
  · have hneg : 0 ≤ -β := by linarith
    have hinv : (t ^ (-β))⁻¹ ≤ (((1 : ℝ) / 2) ^ (-β))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) (-β))
        (Real.rpow_le_rpow (by norm_num) ht_lo hneg)
    have h1 : t ^ β = (t ^ (-β))⁻¹ := by
      rw [← Real.rpow_neg ht_pos.le, neg_neg]
    have h2 : ((1 : ℝ) / 2) ^ β = (((1 : ℝ) / 2) ^ (-β))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num), neg_neg]
    exact (h1.trans_le (hinv.trans_eq h2.symm)).trans (le_max_left _ _)

private lemma abs_rpow_sub_rpow_le_on_dyadic {a b α : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hb_lo : a / 2 ≤ b) (hb_hi : b ≤ 3 * a / 2) :
    |a ^ α - b ^ α| ≤
      α * max (((1 : ℝ) / 2) ^ (α - 1)) (((3 : ℝ) / 2) ^ (α - 1)) *
        a ^ (α - 1) * |a - b| := by
  let s : Set ℝ := Icc (a / 2) (3 * a / 2)
  let M : ℝ := max (((1 : ℝ) / 2) ^ (α - 1)) (((3 : ℝ) / 2) ^ (α - 1))
  have ha_mem : a ∈ s := ⟨by linarith, by linarith⟩
  have hb_mem : b ∈ s := ⟨hb_lo, hb_hi⟩
  have hderiv : ∀ x ∈ s, HasDerivWithinAt (fun y : ℝ ↦ y ^ α) (α * x ^ (α - 1)) s x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (half_pos ha) hx.1
    exact (Real.hasDerivAt_rpow_const (p := α) (Or.inl hx_pos.ne')).hasDerivWithinAt
  have hbound : ∀ x ∈ s, ‖α * x ^ (α - 1)‖ ≤ α * M * a ^ (α - 1) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (half_pos ha) hx.1
    have ht_lo : (1 : ℝ) / 2 ≤ x / a := by
      rw [div_le_div_iff₀ (by norm_num) ha]
      linarith [hx.1]
    have ht_hi : x / a ≤ (3 : ℝ) / 2 := by
      rw [div_le_div_iff₀ ha (by norm_num)]
      linarith [hx.2]
    have hx_split : x ^ (α - 1) = (x / a) ^ (α - 1) * a ^ (α - 1) := by
      rw [← Real.mul_rpow (div_nonneg hx_pos.le ha.le) ha.le, div_mul_cancel₀ _ ha.ne']
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hα (Real.rpow_pos_of_pos hx_pos _)), hx_split]
    have hmax := rpow_le_max_endpoints (β := α - 1) ht_lo ht_hi
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmax hα.le) (Real.rpow_nonneg ha.le (α - 1))
    simpa only [M, mul_assoc] using hmul
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Icc _ _) ha_mem hb_mem
  simpa only [Real.norm_eq_abs, abs_sub_comm b a, abs_sub_comm (b ^ α) (a ^ α)] using hmvt

/-- **Asymptotic inversion from a sharp Weyl counting remainder to an eigenvalue remainder**:
if `1 ≤ d`, `0 < wConst`, `lamSeq kSeq : ℕ → ℝ` are positive sequences with
`Tendsto lamSeq atTop atTop` and
`kSeq l - wConst * lamSeq l ^ (d / 2) = O(lamSeq l ^ ((d - 1) / 2))`, then
`c₁ = wConst ^ (-2 / d) > 0` satisfies
`lamSeq l - c₁ * kSeq l ^ (2 / d) = O(kSeq l ^ (1 / d))` as `l → ∞`. -/
theorem eigenvalue_weyl_remainder_of_counting_remainder
    {d : ℕ} (hd : 1 ≤ d) {wConst : ℝ} (hwConst : 0 < wConst)
    {lamSeq kSeq : ℕ → ℝ} (hlam_pos : ∀ l, 0 < lamSeq l)
    (hlam_top : Tendsto lamSeq atTop atTop) (hk_pos : ∀ l, 0 < kSeq l)
    (hrem : (fun l : ℕ ↦ kSeq l - wConst * lamSeq l ^ ((d : ℝ) / 2)) =O[atTop]
      (fun l : ℕ ↦ lamSeq l ^ (((d : ℝ) - 1) / 2))) :
    0 < wConst ^ (-(2 : ℝ) / (d : ℝ)) ∧
      (fun l : ℕ ↦ lamSeq l - wConst ^ (-(2 : ℝ) / (d : ℝ)) * kSeq l ^ ((2 : ℝ) / (d : ℝ)))
        =O[atTop] (fun l : ℕ ↦ kSeq l ^ ((1 : ℝ) / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  let α : ℝ := (2 : ℝ) / (d : ℝ)
  have hα_pos : 0 < α := div_pos two_pos hd_pos
  let c₁ : ℝ := wConst ^ (-(2 : ℝ) / (d : ℝ))
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos hwConst _
  refine ⟨hc₁_pos, ?_⟩
  let A : ℕ → ℝ := fun l ↦ wConst * lamSeq l ^ ((d : ℝ) / 2)
  have hA_pos : ∀ l, 0 < A l := fun l ↦
    mul_pos hwConst (Real.rpow_pos_of_pos (hlam_pos l) _)
  have hident : ∀ l, lamSeq l - c₁ * kSeq l ^ α = c₁ * (A l ^ α - kSeq l ^ α) := by
    intro l
    have h1 : (A l) ^ α = wConst ^ α * lamSeq l := by
      dsimp only [A, α]
      rw [Real.mul_rpow hwConst.le (Real.rpow_nonneg (hlam_pos l).le _),
        ← Real.rpow_mul (hlam_pos l).le,
        show ((d : ℝ) / 2) * ((2 : ℝ) / (d : ℝ)) = 1 by field_simp [hd_ne], Real.rpow_one]
    have h2 : c₁ * wConst ^ α = 1 := by
      dsimp only [c₁, α]
      rw [← Real.rpow_add hwConst, show -(2 : ℝ) / (d : ℝ) + (2 : ℝ) / (d : ℝ) = 0 by ring,
        Real.rpow_zero]
    calc
      lamSeq l - c₁ * kSeq l ^ α = (c₁ * wConst ^ α) * lamSeq l - c₁ * kSeq l ^ α := by
        rw [h2, one_mul]
      _ = c₁ * (wConst ^ α * lamSeq l - kSeq l ^ α) := by ring
      _ = c₁ * (A l ^ α - kSeq l ^ α) := by rw [h1]
  obtain ⟨C₀, hC₀⟩ := isBigO_iff.mp hrem
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  let M : ℝ := max (((1 : ℝ) / 2) ^ (α - 1)) (((3 : ℝ) / 2) ^ (α - 1))
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_left _ _)
  let K : ℝ :=
    c₁ * α * M * C * wConst ^ (α - 1) * ((2 : ℝ) / wConst) ^ ((1 : ℝ) / (d : ℝ))
  refine isBigO_iff.mpr ⟨K, ?_⟩
  let R : ℝ := max 1 ((2 * C / wConst) ^ 2)
  filter_upwards [hC₀, hlam_top.eventually (eventually_ge_atTop R)] with l hl hlamR
  have hlam_nn : 0 ≤ lamSeq l := (hlam_pos l).le
  have hrem_l : |kSeq l - A l| ≤ C * lamSeq l ^ (((d : ℝ) - 1) / 2) := by
    have h0 : |kSeq l - A l| ≤ C₀ * |lamSeq l ^ (((d : ℝ) - 1) / 2)| := by
      simpa only [Real.norm_eq_abs, A] using hl
    rw [abs_of_pos (Real.rpow_pos_of_pos (hlam_pos l) _)] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
      (Real.rpow_nonneg hlam_nn _))
  have hsqrt_ge : 2 * C / wConst ≤ lamSeq l ^ ((1 : ℝ) / 2) := by
    have hsq : (2 * C / wConst) ^ 2 ≤ lamSeq l := (le_max_right 1 _).trans hlamR
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at hrt
  have hC_le_half : C * lamSeq l ^ (((d : ℝ) - 1) / 2) ≤ A l / 2 := by
    have hCw : C ≤ (wConst / 2) * lamSeq l ^ ((1 : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_left hsqrt_ge (half_pos hwConst).le
      linarith [show (wConst / 2) * (2 * C / wConst) = C by field_simp [hwConst.ne']]
    calc
      C * lamSeq l ^ (((d : ℝ) - 1) / 2)
          ≤ ((wConst / 2) * lamSeq l ^ ((1 : ℝ) / 2)) * lamSeq l ^ (((d : ℝ) - 1) / 2) :=
        mul_le_mul_of_nonneg_right hCw (Real.rpow_nonneg hlam_nn _)
      _ = (wConst / 2) * (lamSeq l ^ ((1 : ℝ) / 2) * lamSeq l ^ (((d : ℝ) - 1) / 2)) := by ring
      _ = (wConst / 2) * lamSeq l ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_add (hlam_pos l),
          show (1 : ℝ) / 2 + ((d : ℝ) - 1) / 2 = (d : ℝ) / 2 by ring]
      _ = A l / 2 := by dsimp only [A]; ring
  have habs_half : |kSeq l - A l| ≤ A l / 2 := hrem_l.trans hC_le_half
  have hk_lo : A l / 2 ≤ kSeq l := by linarith [(abs_le.mp habs_half).1]
  have hk_hi : kSeq l ≤ 3 * A l / 2 := by linarith [(abs_le.mp habs_half).2]
  have hmvt := abs_rpow_sub_rpow_le_on_dyadic (hA_pos l) hα_pos hk_lo hk_hi
  have hexp_prod :
      (A l) ^ (α - 1) * lamSeq l ^ (((d : ℝ) - 1) / 2) =
        wConst ^ (α - 1) * lamSeq l ^ ((1 : ℝ) / 2) := by
    dsimp only [A]
    rw [Real.mul_rpow hwConst.le (Real.rpow_nonneg hlam_nn _),
      ← Real.rpow_mul hlam_nn, mul_assoc, ← Real.rpow_add (hlam_pos l)]
    congr 2
    dsimp only [α]
    field_simp [hd_ne]
    ring
  have hlam_half_le :
      lamSeq l ^ ((1 : ℝ) / 2) ≤
        ((2 : ℝ) / wConst) ^ ((1 : ℝ) / (d : ℝ)) * kSeq l ^ ((1 : ℝ) / (d : ℝ)) := by
    have hbase : lamSeq l ^ ((d : ℝ) / 2) ≤ ((2 : ℝ) / wConst) * kSeq l := by
      have h2 : wConst * lamSeq l ^ ((d : ℝ) / 2) ≤ 2 * kSeq l := by
        dsimp only [A] at hk_lo; linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hwConst]
      linarith [h2]
    have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hlam_nn _) hbase (by positivity :
      (0 : ℝ) ≤ (1 : ℝ) / (d : ℝ))
    rw [← Real.rpow_mul hlam_nn,
      show ((d : ℝ) / 2) * ((1 : ℝ) / (d : ℝ)) = (1 : ℝ) / 2 by field_simp [hd_ne],
      Real.mul_rpow (by positivity) (hk_pos l).le] at hrp
    exact hrp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hk_pos l) _)]
  change |lamSeq l - c₁ * kSeq l ^ α| ≤ K * kSeq l ^ ((1 : ℝ) / (d : ℝ))
  rw [hident l, abs_mul, abs_of_pos hc₁_pos]
  have habs_symm : |A l - kSeq l| = |kSeq l - A l| := abs_sub_comm _ _
  calc
    c₁ * |A l ^ α - kSeq l ^ α|
        ≤ c₁ * (α * M * (A l) ^ (α - 1) * |kSeq l - A l|) := by
      rw [← habs_symm]
      exact mul_le_mul_of_nonneg_left hmvt hc₁_pos.le
    _ ≤ c₁ * (α * M * (A l) ^ (α - 1) * (C * lamSeq l ^ (((d : ℝ) - 1) / 2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrem_l
          (mul_nonneg (mul_nonneg hα_pos.le hM_pos.le)
            (Real.rpow_nonneg (hA_pos l).le _))) hc₁_pos.le
    _ = c₁ * α * M * C * ((A l) ^ (α - 1) * lamSeq l ^ (((d : ℝ) - 1) / 2)) := by ring
    _ = c₁ * α * M * C * wConst ^ (α - 1) * lamSeq l ^ ((1 : ℝ) / 2) := by
      rw [hexp_prod]; ring
    _ ≤ c₁ * α * M * C * wConst ^ (α - 1) *
          (((2 : ℝ) / wConst) ^ ((1 : ℝ) / (d : ℝ)) * kSeq l ^ ((1 : ℝ) / (d : ℝ))) :=
      mul_le_mul_of_nonneg_left hlam_half_le
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc₁_pos.le hα_pos.le) hM_pos.le) hC_nn)
          (Real.rpow_nonneg hwConst.le _))
    _ = K * kSeq l ^ ((1 : ℝ) / (d : ℝ)) := by dsimp only [K]; ring

/-! ### 3. One-Dimensional Base Case and Failure of Two-Term Counting Asymptotics -/

private lemma interval_eigenvalueCountingLe_eq_floor {a b lam : ℝ} (hab : a < b)
    (hlam : 0 ≤ lam) :
    eigenvalueCountingLe (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) * Real.pi / (b - a)) ^ 2) lam =
      Nat.floor ((b - a) / Real.pi * Real.sqrt lam) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hpi : 0 < Real.pi := Real.pi_pos
  let x : ℝ := (b - a) / Real.pi * Real.sqrt lam
  have hx_nn : 0 ≤ x := by positivity
  refine eigenvalueCountingLe_eq_of_iff_lt fun k ↦ ?_
  have hpos_k : 0 ≤ ((k + 1 : ℕ) : ℝ) * Real.pi / (b - a) := by positivity
  calc
    (((k + 1 : ℕ) : ℝ) * Real.pi / (b - a)) ^ 2 ≤ lam
        ↔ ((k + 1 : ℕ) : ℝ) * Real.pi / (b - a) ≤ Real.sqrt lam := by
      rw [← Real.sqrt_le_sqrt_iff hlam, Real.sqrt_sq hpos_k]
    _ ↔ ((k + 1 : ℕ) : ℝ) ≤ x := by
      dsimp only [x]
      rw [div_le_iff₀ hL, div_mul_eq_mul_div, le_div_iff₀ hpi]
      ring_nf
    _ ↔ k + 1 ≤ Nat.floor x := (Nat.le_floor_iff hx_nn).symm
    _ ↔ k < Nat.floor x := Nat.succ_le_iff

/-- **Unconditional one-dimensional Dirichlet Weyl remainder**: for `a < b` and the Dirichlet
eigenvalues `ev k = ((k + 1) π / (b - a)) ^ 2` of `-d²/dx²` on `(a, b)`, the counting remainder
is bounded by `1` for every `lam ≥ 0` and hence is `O(lam ^ ((1 - 1) / 2))` as `lam → ∞`. -/
theorem interval_dirichlet_weyl_remainder {a b : ℝ} (hab : a < b) :
    (∀ lam : ℝ, 0 ≤ lam →
      |(eigenvalueCountingLe (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) * Real.pi / (b - a)) ^ 2) lam : ℝ) -
        semiclassicalConst 0 1 * (b - a) * lam ^ ((1 : ℝ) / 2)| ≤ 1) ∧
    ((fun lam : ℝ ↦
        (eigenvalueCountingLe (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) * Real.pi / (b - a)) ^ 2) lam : ℝ) -
          semiclassicalConst 0 1 * (b - a) * lam ^ ((1 : ℝ) / 2))
      =O[atTop] (fun lam : ℝ ↦ lam ^ (((1 : ℝ) - 1) / 2))) := by
  have hbd : ∀ lam : ℝ, 0 ≤ lam →
      |(eigenvalueCountingLe (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) * Real.pi / (b - a)) ^ 2) lam : ℝ) -
        semiclassicalConst 0 1 * (b - a) * lam ^ ((1 : ℝ) / 2)| ≤ 1 := by
    intro lam hlam
    rw [interval_eigenvalueCountingLe_eq_floor hab hlam, semiclassicalConst_zero_one,
      ← Real.sqrt_eq_rpow]
    let x : ℝ := (b - a) / Real.pi * Real.sqrt lam
    have hx_eq : 1 / Real.pi * (b - a) * Real.sqrt lam = x := by dsimp only [x]; ring
    rw [hx_eq]
    have hx_nn : 0 ≤ x := by
      dsimp only [x]
      have : 0 < b - a := sub_pos.mpr hab
      positivity
    have hlo : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx_nn
    have hhi : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨hbd, isBigO_iff.mpr ⟨1, ?_⟩⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show ((1 : ℝ) - 1) / 2 = 0 by ring, Real.rpow_zero,
    abs_one, one_mul]
  exact hbd lam hlam

private lemma unit_interval_eigenvalueCountingLe_sq_of_half (m : ℕ) :
    eigenvalueCountingLe (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2) ((m + 1 : ℕ) ^ 2 : ℝ) = m + 1 ∧
      eigenvalueCountingLe (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2)
        (((m + 1 : ℕ) + (1 : ℝ) / 2) ^ 2) = m + 1 := by
  constructor
  · refine eigenvalueCountingLe_eq_of_iff_lt fun k ↦ ?_
    have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    have hm_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
    calc
      ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2
          ↔ ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_le_sqrt_iff (sq_nonneg _), Real.sqrt_sq hk_nn, Real.sqrt_sq hm_nn]
      _ ↔ k + 1 ≤ m + 1 := Nat.cast_le
      _ ↔ k < m + 1 := Nat.succ_le_iff.trans (by omega)
  · refine eigenvalueCountingLe_eq_of_iff_lt fun k ↦ ?_
    have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    have hm_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + (1 : ℝ) / 2 := by positivity
    calc
      ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (((m + 1 : ℕ) : ℝ) + (1 : ℝ) / 2) ^ 2
          ↔ ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + (1 : ℝ) / 2 := by
        rw [← Real.sqrt_le_sqrt_iff (sq_nonneg _), Real.sqrt_sq hk_nn, Real.sqrt_sq hm_nn]
      _ ↔ k < m + 1 := by
        constructor
        · intro h
          by_contra hnot
          have hge : m + 2 ≤ k + 1 := by omega
          have hgeR : ((m + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hge
          linarith
        · intro hk
          have hle : k + 1 ≤ m + 1 := by omega
          have hleR : ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hle
          linarith

/-- **Non-existence of a two-term Weyl counting asymptotic on `(0, π)`**: for the Dirichlet
eigenvalues `ev k = (k + 1) ^ 2` of `intervalDomain 0 π` in dimension `d = 1`, there do not exist
`c₁ > 0`, `c₂ : ℝ`, and `η : ℝ → ℝ` with `Tendsto η atTop (𝓝 0)` such that eventually
`N(lam) = c₁ * lam ^ (1 / 2) * (1 + c₂ * lam ^ (-1 / 2) * (1 + η lam))`. -/
theorem not_exists_two_term_weyl_counting_interval :
    ¬ ∃ (c₁ c₂ : ℝ) (η : ℝ → ℝ),
      0 < c₁ ∧ Tendsto η atTop (𝓝 0) ∧
        ∀ᶠ lam : ℝ in atTop,
          (eigenvalueCountingLe (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2) lam : ℝ) =
            c₁ * lam ^ ((1 : ℝ) / 2) * (1 + c₂ * lam ^ (-(1 : ℝ) / 2) * (1 + η lam)) := by
  rintro ⟨c₁, c₂, η, hc₁, hη, hev⟩
  let ε : ℝ := (4 * (|c₂| + 1))⁻¹
  have hε : 0 < ε := by positivity
  have hη_ev : ∀ᶠ lam : ℝ in atTop, |η lam| < ε := by
    simpa [Metric.mem_ball, Real.dist_eq] using hη.eventually (Metric.ball_mem_nhds 0 hε)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hev.and hη_ev)
  let m : ℕ := Nat.ceil (max 1 R)
  let x₁ : ℝ := ((m + 1 : ℕ) : ℝ)
  let x₂ : ℝ := ((m + 1 : ℕ) : ℝ) + (1 : ℝ) / 2
  have hx₁_ge_one : 1 ≤ x₁ := by dsimp only [x₁]; norm_cast; omega
  have hx₂_pos : 0 < x₂ := by dsimp only [x₂]; positivity
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le zero_lt_one hx₁_ge_one
  have hR_le_x₁ : R ≤ x₁ := by
    have hceil : max 1 R ≤ (m : ℝ) := Nat.le_ceil (max 1 R)
    have hm1 : (m : ℝ) ≤ x₁ := by dsimp only [x₁]; push_cast; linarith
    exact (le_max_right 1 R).trans (hceil.trans hm1)
  have hx₁_sq_ge : R ≤ x₁ ^ 2 := hR_le_x₁.trans (by nlinarith)
  have hx₂_sq_ge : R ≤ x₂ ^ 2 := hx₁_sq_ge.trans (by dsimp only [x₁, x₂]; nlinarith)
  have hform_sq : ∀ {x : ℝ}, 0 < x →
      c₁ * (x ^ 2) ^ ((1 : ℝ) / 2) * (1 + c₂ * (x ^ 2) ^ (-(1 : ℝ) / 2) * (1 + η (x ^ 2))) =
        c₁ * x + c₁ * c₂ * (1 + η (x ^ 2)) := by
    intro x hx
    have hr1 : (x ^ 2) ^ ((1 : ℝ) / 2) = x := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hx.le]
    have hr2 : (x ^ 2) ^ (-(1 : ℝ) / 2) = x⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (sq_nonneg x), hr1]
    rw [hr1, hr2]
    field_simp [hx.ne']
  obtain ⟨hcnt₁, hcnt₂⟩ := unit_interval_eigenvalueCountingLe_sq_of_half m
  obtain ⟨heq₁, hη₁⟩ := hR (x₁ ^ 2) hx₁_sq_ge
  obtain ⟨heq₂, hη₂⟩ := hR (x₂ ^ 2) hx₂_sq_ge
  rw [show x₁ ^ 2 = ((m + 1 : ℕ) ^ 2 : ℝ) by dsimp only [x₁], hcnt₁] at heq₁
  rw [hcnt₂] at heq₂
  have h1 := heq₁.trans (hform_sq hx₁_pos)
  have h2 := heq₂.trans (hform_sq hx₂_pos)
  have hdiff : c₁ * ((1 : ℝ) / 2) = c₁ * (c₂ * (η (x₁ ^ 2) - η (x₂ ^ 2))) := by
    dsimp only [x₁, x₂] at h1 h2 ⊢
    linarith
  have hhalf : (1 : ℝ) / 2 = c₂ * (η (x₁ ^ 2) - η (x₂ ^ 2)) :=
    mul_left_cancel₀ hc₁.ne' hdiff
  have hub : |c₂ * (η (x₁ ^ 2) - η (x₂ ^ 2))| < (1 : ℝ) / 2 := by
    rw [abs_mul]
    have htri : |η (x₁ ^ 2) - η (x₂ ^ 2)| ≤ 2 * ε := by
      linarith [abs_sub (η (x₁ ^ 2)) (η (x₂ ^ 2)), hη₁, hη₂]
    calc
      |c₂| * |η (x₁ ^ 2) - η (x₂ ^ 2)| ≤ |c₂| * (2 * ε) :=
        mul_le_mul_of_nonneg_left htri (abs_nonneg c₂)
      _ = 2 * |c₂| / (4 * (|c₂| + 1)) := by dsimp only [ε]; ring
      _ < (1 : ℝ) / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith [abs_nonneg c₂]
  rw [← hhalf, abs_of_pos (by norm_num)] at hub
  exact lt_irrefl _ hub

/-- **Failure of the sharp Weyl remainder under non-unit principal-symbol scaling**: for any
`0 < c` with `c ≠ 1`, the scaled Dirichlet eigenvalue sequence `ev k = c * (k + 1) ^ 2` on
`(0, π)` (which violates the unit-symbol Dirichlet--Neumann sandwich
`‖∇u‖^2 ≤ B u u ≤ ‖∇u‖^2` on `H_0^1`) fails to satisfy
`N(lam) - L_{0,1} * π * lam ^ (1 / 2) = O(lam ^ ((1 - 1) / 2))` as `lam → ∞`. -/
theorem not_weyl_remainder_of_scaled_interval_dirichlet {c : ℝ} (hc : 0 < c) (hne1 : c ≠ 1) :
    ¬ ((fun lam : ℝ ↦
        (eigenvalueCountingLe (fun k : ℕ ↦ c * ((k + 1 : ℕ) : ℝ) ^ 2) lam : ℝ) -
          semiclassicalConst 0 1 * Real.pi * lam ^ ((1 : ℝ) / 2))
      =O[atTop] (fun lam : ℝ ↦ lam ^ (((1 : ℝ) - 1) / 2))) := by
  intro hO
  obtain ⟨C, hC⟩ := isBigO_iff.mp hO
  obtain ⟨R, hR⟩ := eventually_atTop.mp hC
  have hpi_inv : semiclassicalConst 0 1 * Real.pi = 1 := by
    rw [semiclassicalConst_zero_one]
    field_simp [Real.pi_pos.ne']
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsqrt_ne : (Real.sqrt c)⁻¹ ≠ 1 := by
    intro h
    have h1 : Real.sqrt c = 1 := by simpa using congrArg Inv.inv h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h1
    rw [Real.sq_sqrt hc.le, one_pow] at hsq
    exact hne1 hsq
  have hgap_pos : 0 < |(Real.sqrt c)⁻¹ - 1| := abs_pos.mpr (sub_ne_zero.mpr hsqrt_ne)
  let x : ℝ := max (max 1 (Real.sqrt (max R 0))) ((|C| + 2) / |(Real.sqrt c)⁻¹ - 1|)
  have hx_ge1 : 1 ≤ x := (le_max_left 1 _).trans (le_max_left _ _)
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
  have hlam_ge : R ≤ x ^ 2 := by
    have h1 : Real.sqrt (max R 0) ≤ x := (le_max_right 1 _).trans (le_max_left _ _)
    have h2 : max R 0 ≤ x ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (le_max_right R 0)] at this
    exact (le_max_left R 0).trans h2
  have hbound := hR (x ^ 2) hlam_ge
  have hcnt : eigenvalueCountingLe (fun k : ℕ ↦ c * ((k + 1 : ℕ) : ℝ) ^ 2) (x ^ 2) =
      Nat.floor (x / Real.sqrt c) := by
    refine eigenvalueCountingLe_eq_of_iff_lt fun k ↦ ?_
    have hk_nn : 0 ≤ Real.sqrt c * ((k + 1 : ℕ) : ℝ) := by positivity
    calc
      c * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ x ^ 2
          ↔ (Real.sqrt c * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ x ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc.le]
      _ ↔ Real.sqrt c * ((k + 1 : ℕ) : ℝ) ≤ x := by
        rw [← Real.sqrt_le_sqrt_iff (sq_nonneg x), Real.sqrt_sq hk_nn, Real.sqrt_sq hx_pos.le]
      _ ↔ ((k + 1 : ℕ) : ℝ) ≤ x / Real.sqrt c := by
        rw [le_div_iff₀ hsqrt_pos, mul_comm]
      _ ↔ k + 1 ≤ Nat.floor (x / Real.sqrt c) := (Nat.le_floor_iff (by positivity)).symm
      _ ↔ k < Nat.floor (x / Real.sqrt c) := Nat.succ_le_iff
  rw [hcnt, hpi_inv, one_mul, ← Real.sqrt_eq_rpow, Real.sqrt_sq hx_pos.le,
    show ((1 : ℝ) - 1) / 2 = 0 by ring, Real.rpow_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_one, mul_one] at hbound
  have hfl_le : (Nat.floor (x / Real.sqrt c) : ℝ) ≤ x / Real.sqrt c :=
    Nat.floor_le (by positivity)
  have hfl_gt : x / Real.sqrt c - 1 < (Nat.floor (x / Real.sqrt c) : ℝ) := by
    linarith [Nat.lt_floor_add_one (x / Real.sqrt c)]
  have hdiff_eq : x / Real.sqrt c - x = x * ((Real.sqrt c)⁻¹ - 1) := by ring
  have htri : x * |(Real.sqrt c)⁻¹ - 1| - 1 < |(Nat.floor (x / Real.sqrt c) : ℝ) - x| := by
    have h1 : |x * ((Real.sqrt c)⁻¹ - 1) - ((Nat.floor (x / Real.sqrt c) : ℝ) - x)| < 1 := by
      have heq : x * ((Real.sqrt c)⁻¹ - 1) - ((Nat.floor (x / Real.sqrt c) : ℝ) - x) =
          x / Real.sqrt c - (Nat.floor (x / Real.sqrt c) : ℝ) := by rw [← hdiff_eq]; ring
      rw [heq, abs_of_nonneg (by linarith)]
      linarith
    have h2 := abs_sub_abs_le_abs_sub (x * ((Real.sqrt c)⁻¹ - 1))
      ((Nat.floor (x / Real.sqrt c) : ℝ) - x)
    rw [abs_mul, abs_of_pos hx_pos] at h2
    linarith
  have hx_ge : (|C| + 2) / |(Real.sqrt c)⁻¹ - 1| ≤ x := le_max_right _ _
  have hmul : |C| + 2 ≤ x * |(Real.sqrt c)⁻¹ - 1| := (div_le_iff₀ hgap_pos).mp hx_ge
  linarith [le_abs_self C]

/-! ### 4. Unified Variational Weyl Remainder Pillar and Dirichlet/Robin Corollaries -/

/-- **Seeley--Ivrii--Pham The Lai--Hörmander--Safarov--Vassiliev Sharp Weyl Remainder for
Variational Laplacians**: on any nonempty smooth bounded open domain `Ω ⊆ ℝ^d` (`d ≥ 1`), let
`V ⊆ W^{1,2}(Ω)` be a linear subspace containing `W^{1,2}_0(Ω)` and let `B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ`
be a symmetric bilinear form sandwiched between the Neumann and Dirichlet energy forms:
`‖∇v‖_{L^2(Ω)}^2 ≤ B v v` for all `v ∈ V`, and `B v v ≤ ‖∇v‖_{L^2(Ω)}^2` for all
`v ∈ W^{1,2}_0(Ω)`. Then any `L²(Ω)` orthonormal eigenbasis `(basis, ev, u)` of `B` in `V` with
nondecreasing eigenvalues `ev` satisfies
`N(lam) - L_{0,d} |Ω| lam ^ (d / 2) = O(lam ^ ((d - 1) / 2))` as `lam → ∞`.

References:
* R. Seeley, "A sharp asymptotic remainder estimate for the eigenvalues of the Laplacian in a
  domain of R^3", *Adv. Math.* 29(2) (1978), 244--269, Theorem 1,
  doi:10.1016/0001-8708(78)90013-0.
* R. Seeley, "An estimate near the boundary for the spectral function of the Laplace operator",
  *Amer. J. Math.* 102(5) (1980), 869--902, doi:10.2307/2374196.
* V. Ya. Ivrii, "Second term of the spectral asymptotic expansion of the Laplace--Beltrami
  operator on manifolds with boundary", *Funct. Anal. Appl.* 14(2) (1980), 98--106,
  doi:10.1007/BF01086550.
* Pham The Lai, "Meilleures estimations asymptotiques des restes de la fonction spectrale et des
  valeurs propres relatifs au laplacien", *Math. Scand.* 48 (1981), 5--38.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators IV*, Springer, 1985,
  Chapter XXIX, Section 29.3, Theorem 29.3.3, doi:10.1007/978-3-642-00136-9.
* Yu. Safarov and D. Vassiliev, *The Asymptotic Distribution of Eigenvalues of Partial Differential
  Operators*, AMS Translations of Mathematical Monographs 155, 1996/1997, Chapter 1,
  Theorem 1.6.1 and Corollary 1.6.2, ISBN 978-0-8218-0921-1, doi:10.1090/mmono/155. -/
megatheorem seeley_ivrii_hormander_variational_weyl_remainder
    {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (V : Submodule ℝ (W1p volume Ω 2))
    (hV_dir : w1p0Submodule volume Ω 2 ≤ V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB_symm : ∀ x y : V, B x y = B y x)
    (hB_lower : ∀ x : V, ‖W1p.gradient (x : W1p volume Ω 2)‖ ^ 2 ≤ B x x)
    (hB_upper : ∀ x : V, (x : W1p volume Ω 2) ∈ w1p0Submodule volume Ω 2 →
      B x x ≤ ‖W1p.gradient (x : W1p volume Ω 2)‖ ^ 2)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (ev : ℕ → ℝ) (u : ℕ → V) (hmono : Monotone ev)
    (hval : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (heig : ∀ (k : ℕ) (v : V),
      B (u k) v = ev k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    (fun lam : ℝ ↦
      (eigenvalueCountingLe ev lam : ℝ) -
        semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          lam ^ ((d : ℝ) / 2))
      =O[atTop] (fun lam : ℝ ↦ lam ^ (((d : ℝ) - 1) / 2))

/-- **Seeley--Ivrii--Pham The Lai--Hörmander Sharp Weyl Remainder for the Dirichlet Laplacian**
(`@[megatheorem_corollary]` of `seeley_ivrii_hormander_variational_weyl_remainder`):
on any nonempty smooth bounded open domain `Ω ⊆ ℝ^d` (`d ≥ 1`), any `L²(Ω)` orthonormal eigenbasis
`(basis, ev, u)` of `-Δ` in `W^{1,2}_0(Ω)` with nondecreasing eigenvalues `ev` satisfies
`N(lam) - L_{0,d} |Ω| lam ^ (d / 2) = O(lam ^ ((d - 1) / 2))` as `lam → ∞`. -/
@[megatheorem_corollary]
theorem seeley_dirichlet_weyl_remainder
    {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (ev : ℕ → ℝ) (u : ℕ → W1p0 volume Ω 2) (hmono : Monotone ev)
    (hval : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        ev k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    (fun lam : ℝ ↦
      (eigenvalueCountingLe ev lam : ℝ) -
        semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          lam ^ ((d : ℝ) / 2))
      =O[atTop] (fun lam : ℝ ↦ lam ^ (((d : ℝ) - 1) / 2)) := by
  let V : Submodule ℝ (W1p volume Ω 2) := w1p0Submodule volume Ω 2
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun x y ↦ ⟪W1p.gradient (x : W1p volume Ω 2), W1p.gradient (y : W1p volume Ω 2)⟫_ℝ)
      (fun x₁ x₂ y ↦ by simp only [Submodule.coe_add, W1p.gradient_add, inner_add_left])
      (fun r x y ↦ by
        simp only [Submodule.coe_smul, W1p.gradient_smul, real_inner_smul_left, smul_eq_mul])
      (fun x y₁ y₂ ↦ by simp only [Submodule.coe_add, W1p.gradient_add, inner_add_right])
      (fun r x y ↦ by
        simp only [Submodule.coe_smul, W1p.gradient_smul, real_inner_smul_right, smul_eq_mul])
  refine seeley_ivrii_hormander_variational_weyl_remainder hd hΩ hne V le_rfl B
    (fun x y ↦ by dsimp only [B, LinearMap.mk₂_apply]; exact real_inner_comm _ _)
    (fun x ↦ by dsimp only [B, LinearMap.mk₂_apply]; rw [real_inner_self_eq_norm_sq])
    (fun x _ ↦ by dsimp only [B, LinearMap.mk₂_apply]; rw [real_inner_self_eq_norm_sq])
    basis ev (fun k ↦ ⟨(u k : W1p volume Ω 2), (u k).2⟩) hmono hval fun k v ↦ ?_
  dsimp only [B, LinearMap.mk₂_apply]
  rw [← energyFormH1_one_zero_zero_eq_inner]
  exact heig k ⟨v.1, v.2⟩

private lemma weightedVolumeMeasure_const_one {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    weightedVolumeMeasure Ω (fun _ ↦ 1) =
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [weightedVolumeMeasure_def]
  have h1 : (fun _ : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (1 : ℝ)) =
      (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by ext; simp
  rw [h1, withDensity_one]

private lemma inner_weightedL2Equiv_const_one {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ 1))
    (f g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪weightedL2Equiv Ω hb (fun _ ↦ 1) hw f, weightedL2Equiv Ω hb (fun _ ↦ 1) hw g⟫_ℝ =
      ⟪f, g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have hf := coeFn_weightedL2Equiv_ae Ω hb (fun _ ↦ 1) hw f
  have hg := coeFn_weightedL2Equiv_ae Ω hb (fun _ ↦ 1) hw g
  have hfg : (fun x ↦ ⟪(weightedL2Equiv Ω hb (fun _ ↦ 1) hw f : EuclideanSpace ℝ (Fin d) → ℝ) x,
      (weightedL2Equiv Ω hb (fun _ ↦ 1) hw g : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) =ᵐ[
        weightedVolumeMeasure Ω (fun _ ↦ 1)]
      fun x ↦ ⟪(f : EuclideanSpace ℝ (Fin d) → ℝ) x, (g : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ :=
    hf.mp (hg.mono fun x hgx hfx ↦ by dsimp only; rw [hfx, hgx])
  rw [integral_congr_ae hfg, weightedVolumeMeasure_const_one Ω]

private lemma weightedMassFormL_const_one {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ 1))
    (u v : W1p volume Ω 2) :
    weightedMassFormL Ω hb (fun _ ↦ 1) hw u v = ⟪W1p.value u, W1p.value v⟫_ℝ := by
  rw [← inner_weightedValueL Ω hb (fun _ ↦ 1) hw u v,
    weightedValueL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    W1p.valueL_apply, W1p.valueL_apply]
  exact inner_weightedL2Equiv_const_one hb hw (W1p.value u) (W1p.value v)

private def weightedL2IsometryConstOne {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ 1)) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (weightedVolumeMeasure Ω (fun _ ↦ 1)) where
  toLinearEquiv := (weightedL2Equiv Ω hb (fun _ ↦ 1) hw).toLinearEquiv
  norm_map' f := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    exact congrArg Real.sqrt (inner_weightedL2Equiv_const_one hb hw f f)

/-- **Seeley--Ivrii--Pham The Lai--Hörmander Sharp Weyl Remainder for the Robin Laplacian**
(`@[megatheorem_corollary]` of `seeley_ivrii_hormander_variational_weyl_remainder`):
on any nonempty smooth bounded (and Lipschitz) open domain `Ω ⊆ ℝ^d` (`d ≥ 1`) with Robin
parameter `0 < c`, any `L²(Ω)` orthonormal Robin eigenbasis `(basis, ev, u)` in `W^{1,2}(Ω)` with
nondecreasing eigenvalues `ev` satisfies
`N(lam) - L_{0,d} |Ω| lam ^ (d / 2) = O(lam ^ ((d - 1) / 2))` as `lam → ∞`. -/
@[megatheorem_corollary]
theorem seeley_robin_weyl_remainder
    {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {c : ℝ} (hc : 0 < c)
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ 1))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (weightedVolumeMeasure Ω (fun _ ↦ 1))))
    (ev : ℕ → ℝ) (u : ℕ → W1p volume Ω 2) (hmono : Monotone ev)
    (hval : ∀ k, weightedValueL Ω hΩ.isBounded (fun _ ↦ 1) hw (u k) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p volume Ω 2),
      weightedRobinFormL hLip (fun _ ↦ 1) hw c (u k) v =
        ev k * weightedMassFormL Ω hΩ.isBounded (fun _ ↦ 1) hw (u k) v) :
    (fun lam : ℝ ↦
      (eigenvalueCountingLe ev lam : ℝ) -
        semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          lam ^ ((d : ℝ) / 2))
      =O[atTop] (fun lam : ℝ ↦ lam ^ (((d : ℝ) - 1) / 2)) := by
  let eI := weightedL2IsometryConstOne Ω hΩ.isBounded hw
  let basis' : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    HilbertBasis.ofRepr (eI.trans basis.repr)
  have hbasis' : ∀ k, weightedL2Equiv Ω hΩ.isBounded (fun _ ↦ 1) hw (basis' k) = basis k := by
    intro k
    have h1 : basis' k = eI.symm (basis k) := by
      rw [← basis'.repr_symm_single, ← basis.repr_symm_single]
      rfl
    change eI (basis' k) = basis k
    rw [h1, LinearIsometryEquiv.apply_symm_apply]
  let F := weightedRobinFormL hLip (fun _ ↦ 1) hw c
  let V : Submodule ℝ (W1p volume Ω 2) := ⊤
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y ↦ F x.1 y.1)
      (fun x₁ x₂ y ↦ by simp only [Submodule.coe_add, map_add]; rfl)
      (fun r x y ↦ by simp only [Submodule.coe_smul, map_smul, smul_eq_mul]; rfl)
      (fun x y₁ y₂ ↦ by simp only [Submodule.coe_add, map_add])
      (fun r x y ↦ by simp only [Submodule.coe_smul, map_smul, smul_eq_mul])
  have hgrad : ∀ x : W1p volume Ω 2,
      weightedGradFormL Ω hΩ.isBounded (fun _ ↦ 1) hw x x = ‖W1p.gradient x‖ ^ 2 := by
    intro x
    rw [weightedGradFormL_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp
  have hval' : ∀ k, W1p.value (u k) = basis' k := by
    intro k
    apply (weightedL2Equiv Ω hΩ.isBounded (fun _ ↦ 1) hw).injective
    rw [hbasis' k, ← hval k, weightedValueL_def, ContinuousLinearMap.comp_apply, W1p.valueL_apply]
    rfl
  refine seeley_ivrii_hormander_variational_weyl_remainder hd hΩ hne V le_top B
    (fun x y ↦ weightedRobinFormL_symm hLip (fun _ ↦ 1) hw c x.1 y.1)
    (fun x ↦ ?_)
    (fun x hx ↦ ?_)
    basis' ev (fun k ↦ ⟨u k, trivial⟩) hmono hval' (fun k v ↦ ?_)
  · change F x.1 x.1 ≥ ‖W1p.gradient x.1‖ ^ 2
    rw [ge_iff_le, show F x.1 x.1 = weightedGradFormL Ω hΩ.isBounded (fun _ ↦ 1) hw x.1 x.1 +
      c * weightedBoundaryFormL hLip (fun _ ↦ 1) hw x.1 x.1 from
      weightedRobinFormL_apply hLip (fun _ ↦ 1) hw c x.1 x.1, hgrad x.1]
    linarith [mul_nonneg hc.le (weightedBoundaryFormL_self_nonneg hLip (fun _ ↦ 1) hw x.1)]
  · change F x.1 x.1 ≤ ‖W1p.gradient x.1‖ ^ 2
    rw [show F x.1 x.1 = weightedGradFormL Ω hΩ.isBounded (fun _ ↦ 1) hw x.1 x.1 +
      c * weightedBoundaryFormL hLip (fun _ ↦ 1) hw x.1 x.1 from
      weightedRobinFormL_apply hLip (fun _ ↦ 1) hw c x.1 x.1, hgrad x.1]
    have htr : PaperLib.Analysis.Sobolev.euclideanFrontierTraceL hLip x.1 = 0 :=
      (PaperLib.Analysis.Sobolev.mem_w1p0Submodule_iff_euclideanFrontierTraceL_eq_zero
        hLip x.1).mp hx
    have hbdry : weightedBoundaryFormL hLip (fun _ ↦ 1) hw x.1 x.1 = 0 := by
      simp [weightedBoundaryFormL_def, htr]
    rw [hbdry, mul_zero, add_zero]
  · exact (heig k v.1).trans
      (congrArg (ev k * ·) (weightedMassFormL_const_one Ω hΩ.isBounded hw (u k) v.1))

private lemma semiclassicalConst_mul_volume_real_pos {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    0 < semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hΩ.isBounded.measure_lt_top.ne
  exact mul_pos (semiclassicalConst_pos le_rfl d) hvol_pos

/-- **Distinct-eigenvalue Weyl remainder for the Dirichlet Laplacian**: along any positive
divergent sequence `lamSeq` with positive cumulative multiplicity counts
`kSeq l = eigenvalueCountingLe ev (lamSeq l)`, there exists `c₁ > 0` such that
`lamSeq l - c₁ * kSeq l ^ (2 / d) = O(kSeq l ^ (1 / d))`. -/
@[megatheorem_corollary]
theorem dirichlet_distinct_eigenvalue_weyl_remainder
    {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (ev : ℕ → ℝ) (u : ℕ → W1p0 volume Ω 2) (hmono : Monotone ev)
    (hval : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        ev k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {lamSeq kSeq : ℕ → ℝ} (hlam_pos : ∀ l, 0 < lamSeq l)
    (hlam_top : Tendsto lamSeq atTop atTop)
    (hkSeq : ∀ l, kSeq l = (eigenvalueCountingLe ev (lamSeq l) : ℝ))
    (hk_pos : ∀ l, 0 < kSeq l) :
    ∃ c₁ > 0,
      (fun l : ℕ ↦ lamSeq l - c₁ * kSeq l ^ ((2 : ℝ) / (d : ℝ)))
        =O[atTop] (fun l : ℕ ↦ kSeq l ^ ((1 : ℝ) / (d : ℝ))) := by
  have hwConst : 0 < semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    semiclassicalConst_mul_volume_real_pos hΩ hne
  have hcomp := (seeley_dirichlet_weyl_remainder hd hΩ hne basis ev u hmono hval heig).comp_tendsto
    hlam_top
  have hrem : (fun l : ℕ ↦ kSeq l -
      semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        lamSeq l ^ ((d : ℝ) / 2)) =O[atTop]
      (fun l : ℕ ↦ lamSeq l ^ (((d : ℝ) - 1) / 2)) := by
    refine hcomp.congr' (Eventually.of_forall fun l ↦ ?_) EventuallyEq.rfl
    simp only [Function.comp_apply, hkSeq l]
  obtain ⟨hc₁, hbigO⟩ :=
    eigenvalue_weyl_remainder_of_counting_remainder hd hwConst hlam_pos hlam_top hk_pos hrem
  exact ⟨_, hc₁, hbigO⟩

/-- **Distinct-eigenvalue Weyl remainder for the Robin Laplacian**: along any positive divergent
sequence `lamSeq` with positive cumulative multiplicity counts
`kSeq l = eigenvalueCountingLe ev (lamSeq l)`, there exists `c₁ > 0` such that
`lamSeq l - c₁ * kSeq l ^ (2 / d) = O(kSeq l ^ (1 / d))`. -/
@[megatheorem_corollary]
theorem robin_distinct_eigenvalue_weyl_remainder
    {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {c : ℝ} (hc : 0 < c)
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ 1))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (weightedVolumeMeasure Ω (fun _ ↦ 1))))
    (ev : ℕ → ℝ) (u : ℕ → W1p volume Ω 2) (hmono : Monotone ev)
    (hval : ∀ k, weightedValueL Ω hΩ.isBounded (fun _ ↦ 1) hw (u k) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p volume Ω 2),
      weightedRobinFormL hLip (fun _ ↦ 1) hw c (u k) v =
        ev k * weightedMassFormL Ω hΩ.isBounded (fun _ ↦ 1) hw (u k) v)
    {lamSeq kSeq : ℕ → ℝ} (hlam_pos : ∀ l, 0 < lamSeq l)
    (hlam_top : Tendsto lamSeq atTop atTop)
    (hkSeq : ∀ l, kSeq l = (eigenvalueCountingLe ev (lamSeq l) : ℝ))
    (hk_pos : ∀ l, 0 < kSeq l) :
    ∃ c₁ > 0,
      (fun l : ℕ ↦ lamSeq l - c₁ * kSeq l ^ ((2 : ℝ) / (d : ℝ)))
        =O[atTop] (fun l : ℕ ↦ kSeq l ^ ((1 : ℝ) / (d : ℝ))) := by
  have hwConst : 0 < semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    semiclassicalConst_mul_volume_real_pos hΩ hne
  have hcomp :=
    (seeley_robin_weyl_remainder hd hΩ hLip hne hc hw basis ev u hmono hval heig).comp_tendsto
      hlam_top
  have hrem : (fun l : ℕ ↦ kSeq l -
      semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        lamSeq l ^ ((d : ℝ) / 2)) =O[atTop]
      (fun l : ℕ ↦ lamSeq l ^ (((d : ℝ) - 1) / 2)) := by
    refine hcomp.congr' (Eventually.of_forall fun l ↦ ?_) EventuallyEq.rfl
    simp only [Function.comp_apply, hkSeq l]
  obtain ⟨hc₁, hbigO⟩ :=
    eigenvalue_weyl_remainder_of_counting_remainder hd hwConst hlam_pos hlam_top hk_pos hrem
  exact ⟨_, hc₁, hbigO⟩

end PaperLib.MeasureTheory

end
