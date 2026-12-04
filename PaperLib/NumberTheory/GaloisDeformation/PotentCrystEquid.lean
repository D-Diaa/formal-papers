module

public import PaperLib.NumberTheory.GaloisDeformation.BreuilKisinModul
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Smooth.Pi
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.RingTheory.AdicCompletion.LocalRing
public import TauCeti.RingTheory.KrullDimension.Equidimensional
public import TauCeti.RingTheory.KrullDimension.Polynomial

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Potentially Crystalline Framed Lifting Rings and Hodge–Tate Equidimensionality

For a finite extension $K / \mathbb{Q}_\ell$ of degree $f_K = [K : \mathbb{Q}_\ell] \ge 1$, rank
$d \ge 1$, an inertial Galois representation $\tau : I \to \mathrm{GL}_d(L)$ over a characteristic
zero coefficient field $L$, and labeled Hodge–Tate weights $\mathbf{v}$, Mark Kisin proved that the
generic fiber $R^{\square, \mathbf{v}}(\tau, \mathbf{v})[1/\ell]$ of the potentially crystalline
framed Galois lifting ring is formally smooth over $L$ and equidimensional of relative dimension
$d^2 + [K : \mathbb{Q}_\ell] \frac{d(d - 1)}{2}$ whenever $\mathbf{v}$ is strictly regular at every
embedding $\sigma$.

## Main declarations

* **Labeled Hodge–Tate weights and parabolic root-jump combinatorics**: `IsRegularHT`,
  `IsMonotoneHT`, `orderedPairs`, `card_orderedPairs`, `even_mul_pred`, `two_dvd_mul_pred`,
  `jumpPairs`, `localFlagDim`, `localFlagDim_eq_of_isRegularHT`, `localFlagDim_lt_of_collision`,
  `detWeight`, `conjugateDualHT`, `blockFlagDim`, `two_mul_blockFlagDim_add_sum_sq`,
  `blockFlagDim_lt_of_two_le`.
* **Hodge filtrations, parabolic Lie subalgebras, and Weil-restricted flag tangent spaces**:
  `hodgeFilSub`, `parabolicSub`, `flagTangentSub`, `mem_parabolicSub_iff_mapsTo_hodgeFilSub`,
  `isCompl_parabolicSub_flagTangentSub`, `quotientParabolicEquiv`, `finrank_matrix_framing`,
  `tracelessSub`, `finrank_tracelessSub`, `resFlagSub`, `finrank_resFlagSub`,
  `finrank_framedTangent_of_isRegularHT`, `finrank_fixedDetTangent_of_isRegularHT`.
* **Potentially crystalline filtered $(\varphi, I)$-modules and tangent-gauge cancellation**:
  `CrystPhiModule`, `moduleHodgeFil`, `IsAdmissibleCryst`, `IsSemistablePair`, `commutantSub`,
  `frobeniusDiff`, `finrank_coker_frobeniusDiff_eq_ker`, `crystAutSub`,
  `finrank_framedCocycle_of_coboundary`, `finrank_unframedH1_of_scalar_centralizer`.
* **Generic-fiber smooth charts, completed stalks, and cross-module Breuil–Kisin synthesis**:
  `FramedCoord`, `FixedDetCoord`, `isStandardSmooth_crystChart`, `isStandardSmooth_fixedDetChart`,
  `crystPointIdeal`, `ringKrullDim_completed_crystPointIdeal`, `formallySmooth_crystComponents`,
  `isPureDimensional_crystComponents`, `ringKrullDim_crystComponents`,
  `kisinQuotient_crystChart_synthesis`, `kisinQuotient_crystComponents_synthesis`, and
  `liftRankThree_unitaryTriad_synthesis`.

## References

* M. Kisin (2006), *Crystalline representations and $F$-crystals*, Algebraic Geometry and Number
  Theory, Progr. Math. 253, Birkhäuser, 459–496.
* M. Kisin (2008), *Potentially semi-stable deformation rings*, J. Amer. Math. Soc. 21, 513–546,
  Proposition 3.3.1, Theorem 3.3.4, and Theorem 3.3.8.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.PotentCrystEquid

open Matrix MvPolynomial

/-! ### 1. Labeled Hodge–Tate Weights and Parabolic Root-Jump Combinatorics -/

section WeightCombinatorics

/-- Strict regularity `v σ i < v σ j` (`i < j`) of labeled Hodge–Tate weights across `Fin fK`. -/
def IsRegularHT {fK d : ℕ} (v : Fin fK → Fin d → ℤ) : Prop := ∀ σ i j, i < j → v σ i < v σ j
/-- Weak monotonicity `v σ i ≤ v σ j` (`i ≤ j`) of dominant parabolic Hodge–Tate weights. -/
def IsMonotoneHT {fK d : ℕ} (v : Fin fK → Fin d → ℤ) : Prop := ∀ σ i j, i ≤ j → v σ i ≤ v σ j
/-- Every strictly regular Hodge–Tate weight family is weakly increasing. -/
theorem isMonotoneHT_of_isRegularHT {fK d : ℕ} {v : Fin fK → Fin d → ℤ}
    (hv : IsRegularHT v) : IsMonotoneHT v := fun σ i j hij ↦ by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (hv σ i j hlt)
/-- Strictly ordered index pairs `(i, j)` in `Fin d × Fin d` with `i < j`. -/
def orderedPairs (d : ℕ) : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 < p.2
/-- Membership in `orderedPairs d` holds iff `p.1 < p.2`. -/
@[scoped simp] theorem mem_orderedPairs {d : ℕ} {p : Fin d × Fin d} :
    p ∈ orderedPairs d ↔ p.1 < p.2 := by simp [orderedPairs]
/-- Parabolic root-jump pairs `(i, j)` at `σ` satisfying `i < j` and `v σ i < v σ j`. -/
def jumpPairs {fK d : ℕ} (v : Fin fK → Fin d → ℤ) (σ : Fin fK) : Finset (Fin d × Fin d) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ v σ p.1 < v σ p.2
/-- Membership in `jumpPairs v σ` holds iff `p.1 < p.2` and `v σ p.1 < v σ p.2`. -/
@[scoped simp] theorem mem_jumpPairs {fK d : ℕ} {v : Fin fK → Fin d → ℤ} {σ : Fin fK}
    {p : Fin d × Fin d} : p ∈ jumpPairs v σ ↔ p.1 < p.2 ∧ v σ p.1 < v σ p.2 := by simp [jumpPairs]
/-- Total Weil-restricted parabolic flag dimension `∑ σ, #(jumpPairs v σ)`. -/
def localFlagDim {fK d : ℕ} (v : Fin fK → Fin d → ℤ) : ℕ := ∑ σ : Fin fK, (jumpPairs v σ).card
/-- Labeled Hodge–Tate determinant weight `∑ i, v σ i` at embedding `σ`. -/
def detWeight {fK d : ℕ} (v : Fin fK → Fin d → ℤ) (σ : Fin fK) : ℤ := ∑ i : Fin d, v σ i
/-- Conjugate-self-dual weight involution `(σ, i) ↦ - v (Fin.rev σ) (Fin.rev i)`. -/
def conjugateDualHT {fK d : ℕ} (v : Fin fK → Fin d → ℤ) : Fin fK → Fin d → ℤ :=
  fun σ i ↦ -v (Fin.rev σ) (Fin.rev i)
/-- Evaluation of `conjugateDualHT` at `(σ, i)`. -/
@[scoped simp] theorem conjugateDualHT_apply {fK d : ℕ} (v : Fin fK → Fin d → ℤ)
    (σ : Fin fK) (i : Fin d) : conjugateDualHT v σ i = -v (Fin.rev σ) (Fin.rev i) := rfl
/-- `conjugateDualHT` is an involution. -/
theorem conjugateDualHT_involutive {fK d : ℕ} (v : Fin fK → Fin d → ℤ) :
    conjugateDualHT (conjugateDualHT v) = v :=
  funext fun _ ↦ funext fun _ ↦ by simp [conjugateDualHT]
/-- Strict regularity is preserved under `conjugateDualHT`. -/
theorem isRegularHT_conjugateDualHT {fK d : ℕ} {v : Fin fK → Fin d → ℤ}
    (hv : IsRegularHT v) : IsRegularHT (conjugateDualHT v) := fun σ i j hij ↦ by
  simpa [conjugateDualHT] using hv (Fin.rev σ) (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
/-- Determinant Hodge–Tate weight negates along `Fin.rev` under `conjugateDualHT`. -/
theorem detWeight_conjugateDualHT {fK d : ℕ} (v : Fin fK → Fin d → ℤ) (σ : Fin fK) :
    detWeight (conjugateDualHT v) (Fin.rev σ) = -detWeight v σ := by
  simp only [detWeight, conjugateDualHT_apply, Fin.rev_rev, Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp Fin.revPerm (fun i ↦ v σ i)
/-- For every integer `d ≥ 1`, the product `d * (d - 1)` is even. -/
theorem even_mul_pred (d : ℕ) (hd : 1 ≤ d) : Even (d * (d - 1)) := by
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (d - 1), hk ▸ by ring⟩
  · have hpred : d - 1 = 2 * k := by omega
    exact ⟨d * k, hpred ▸ by ring⟩
/-- For every integer `d ≥ 1`, `2` divides `d * (d - 1)`. -/
theorem two_dvd_mul_pred (d : ℕ) (hd : 1 ≤ d) : 2 ∣ d * (d - 1) :=
  even_iff_two_dvd.mp (even_mul_pred d hd)
/-- Parabolic flag dimension `∑_{r < s} n_r n_s` of a weight-multiplicity composition `n`. -/
def blockFlagDim {m : ℕ} (n : Fin m → ℕ) : ℕ :=
  ∑ p ∈ orderedPairs m, n p.1 * n p.2
/-- Quadratic identity `2 * ∑_{r < s} n_r n_s + ∑_r n_r^2 = (∑_r n_r)^2`. -/
theorem two_mul_blockFlagDim_add_sum_sq {m : ℕ} (n : Fin m → ℕ) :
    2 * blockFlagDim n + ∑ r : Fin m, n r * n r = (∑ r : Fin m, n r) * (∑ r : Fin m, n r) := by
  let upper : Finset (Fin m × Fin m) := Finset.univ.filter fun p : Fin m × Fin m ↦ p.2 < p.1
  let diag : Finset (Fin m × Fin m) := Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 = p.2
  have hswap : ∑ p ∈ upper, n p.1 * n p.2 = blockFlagDim n :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ mem_orderedPairs.mpr (by simpa [upper] using hp))
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), by simp [upper, mem_orderedPairs.mp hq], rfl⟩)
      (fun p _ ↦ mul_comm (n p.1) (n p.2))
  have hdiag : ∑ p ∈ diag, n p.1 * n p.2 = ∑ r : Fin m, n r * n r :=
    Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂)))
      (fun r _ ↦ ⟨(r, r), by simp [diag], rfl⟩)
      (fun p hp ↦ by
        simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp])
  have hdisj₁ : Disjoint (orderedPairs m) upper := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
    lt_asymm (mem_orderedPairs.mp hp₁) (by simpa [upper] using hp₂)
  have hdisj₂ : Disjoint (orderedPairs m ∪ upper) diag := Finset.disjoint_left.mpr
    fun p hp hd_mem ↦ by
      have heq : p.1 = p.2 := by simpa [diag] using hd_mem
      rcases Finset.mem_union.mp hp with hp₁ | hp₂
      · exact ne_of_lt (mem_orderedPairs.mp hp₁) heq
      · exact ne_of_gt (by simpa [upper] using hp₂) heq
  have hunion : (orderedPairs m ∪ upper) ∪ diag = (Finset.univ : Finset (Fin m × Fin m)) :=
    Finset.ext fun p ↦ by
      simp only [Finset.mem_union, mem_orderedPairs, upper, diag, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inr heq
      · exact Or.inl (Or.inr hgt)
  have hprod : (∑ r : Fin m, n r) * (∑ s : Fin m, n s) =
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)), n p.1 * n p.2 := by
    rw [Fintype.sum_mul_sum]
    exact (Fintype.sum_prod_type' fun r s ↦ n r * n s).symm
  rw [hprod, ← hunion, Finset.sum_union hdisj₂, Finset.sum_union hdisj₁, hswap, hdiag]
  change 2 * blockFlagDim n + ∑ r : Fin m, n r * n r =
    (blockFlagDim n + blockFlagDim n) + ∑ r : Fin m, n r * n r
  ring
/-- Twice the number of strictly ordered pairs in `Fin d` plus `d` equals `d * d`. -/
theorem two_mul_card_orderedPairs_add (d : ℕ) : 2 * (orderedPairs d).card + d = d * d := by
  simpa [blockFlagDim] using two_mul_blockFlagDim_add_sum_sq (fun _ : Fin d ↦ 1)
/-- For `1 ≤ d`, `orderedPairs d` has exact cardinality `d * (d - 1) / 2`. -/
theorem card_orderedPairs (d : ℕ) (hd : 1 ≤ d) : (orderedPairs d).card = d * (d - 1) / 2 := by
  have hmain := two_mul_card_orderedPairs_add d
  have hprod : d * (d - 1) + d = d * d := by
    rcases d with _ | k
    · omega
    · rw [Nat.add_sub_cancel]
      ring
  have htwo : 2 * (orderedPairs d).card = d * (d - 1) := by omega
  exact htwo ▸ (Nat.mul_div_right (orderedPairs d).card (by norm_num)).symm
/-- Regular Borel specialization `blockFlagDim (fun _ : Fin d ↦ 1) = d * (d - 1) / 2` (`1 ≤ d`). -/
theorem blockFlagDim_ones (d : ℕ) (hd : 1 ≤ d) :
    blockFlagDim (fun _ : Fin d ↦ 1) = d * (d - 1) / 2 := by
  simp [blockFlagDim, card_orderedPairs d hd]
/-- If `1 ≤ ∑ r, n r` and `2 ≤ n r₀`, then `blockFlagDim n < (∑ n_r) * (∑ n_r - 1) / 2`. -/
theorem blockFlagDim_lt_of_two_le {m : ℕ} (n : Fin m → ℕ) (hpos : 1 ≤ ∑ r : Fin m, n r)
    {r₀ : Fin m} (hr₀ : 2 ≤ n r₀) :
    blockFlagDim n < (∑ r : Fin m, n r) * (∑ r : Fin m, n r - 1) / 2 := by
  set D := ∑ r : Fin m, n r
  have hle_each : ∀ r : Fin m, n r ≤ n r * n r := fun r ↦ by
    rcases n r with _ | k
    · norm_num
    · exact Nat.le_mul_of_pos_right (k + 1) (by omega)
  have hlt_r₀ : n r₀ < n r₀ * n r₀ := by
    have hmul := Nat.mul_le_mul_left (n r₀) hr₀
    omega
  have hsum_lt : D < ∑ r : Fin m, n r * n r :=
    Finset.sum_lt_sum (fun r _ ↦ hle_each r) ⟨r₀, Finset.mem_univ r₀, hlt_r₀⟩
  have hquad : 2 * blockFlagDim n + ∑ r : Fin m, n r * n r = D * D :=
    two_mul_blockFlagDim_add_sum_sq n
  have hD_split : D * (D - 1) + D = D * D := by
    rcases hD : D with _ | k
    · omega
    · rw [Nat.add_sub_cancel]
      ring
  have htwo_lt : 2 * blockFlagDim n < D * (D - 1) := by omega
  obtain ⟨q, hq⟩ := two_dvd_mul_pred D hpos
  rw [hq] at htwo_lt ⊢
  have hdiv : 2 * q / 2 = q := Nat.mul_div_right q (by norm_num)
  omega
/-- At every embedding `σ`, `jumpPairs v σ` is a subset of `orderedPairs d`. -/
theorem jumpPairs_subset_orderedPairs {fK d : ℕ} (v : Fin fK → Fin d → ℤ) (σ : Fin fK) :
    jumpPairs v σ ⊆ orderedPairs d :=
  fun _ hp ↦ mem_orderedPairs.mpr (mem_jumpPairs.mp hp).1
/-- Under `IsRegularHT v`, `jumpPairs v σ` equals `orderedPairs d` at every `σ`. -/
theorem jumpPairs_eq_of_isRegularHT {fK d : ℕ} {v : Fin fK → Fin d → ℤ}
    (hv : IsRegularHT v) (σ : Fin fK) : jumpPairs v σ = orderedPairs d :=
  Finset.ext fun p ↦ by simpa [and_iff_left_iff_imp] using hv σ p.1 p.2
/-- Exact Borel flag dimension `localFlagDim v = fK * (d * (d - 1) / 2)` under `IsRegularHT v`. -/
theorem localFlagDim_eq_of_isRegularHT {fK d : ℕ} (hd : 1 ≤ d) {v : Fin fK → Fin d → ℤ}
    (hv : IsRegularHT v) : localFlagDim v = fK * (d * (d - 1) / 2) := by
  simp [localFlagDim, jumpPairs_eq_of_isRegularHT hv, card_orderedPairs d hd]
/-- Universal Borel upper bound `localFlagDim v ≤ fK * (d * (d - 1) / 2)` for `1 ≤ d`. -/
theorem localFlagDim_le_borel {fK d : ℕ} (hd : 1 ≤ d) (v : Fin fK → Fin d → ℤ) :
    localFlagDim v ≤ fK * (d * (d - 1) / 2) :=
  (Finset.sum_le_sum fun σ _ ↦ Finset.card_le_card (jumpPairs_subset_orderedPairs v σ)).trans_eq
    (by simp [card_orderedPairs d hd])
/-- Strict flag dimension drop `localFlagDim v < fK * (d * (d - 1) / 2)` under weight collision. -/
theorem localFlagDim_lt_of_collision {fK d : ℕ} (hd : 1 ≤ d) {v : Fin fK → Fin d → ℤ}
    (σ₀ : Fin fK) {i₀ j₀ : Fin d} (hij : i₀ < j₀) (hcol : v σ₀ j₀ ≤ v σ₀ i₀) :
    localFlagDim v < fK * (d * (d - 1) / 2) := by
  have hssub : jumpPairs v σ₀ ⊂ orderedPairs d := by
    rw [Finset.ssubset_iff_of_subset (jumpPairs_subset_orderedPairs v σ₀)]
    exact ⟨(i₀, j₀), mem_orderedPairs.mpr hij, fun hmem ↦ by linarith [(mem_jumpPairs.mp hmem).2]⟩
  have hsum_lt : ∑ σ : Fin fK, (jumpPairs v σ).card < ∑ _σ : Fin fK, (orderedPairs d).card :=
    Finset.sum_lt_sum (fun σ _ ↦ Finset.card_le_card (jumpPairs_subset_orderedPairs v σ))
      ⟨σ₀, Finset.mem_univ σ₀, Finset.card_lt_card hssub⟩
  simpa [localFlagDim, card_orderedPairs d hd] using hsum_lt

end WeightCombinatorics

/-! ### 2. Hodge Filtrations, Parabolic Lie Subalgebras, and Flag Tangent Spaces -/

section LinearFlagSpaces

/-- Ascending `L`-linear reference Hodge step `Fil_r(w) = {x ∈ L^d | r < w i → x i = 0}`. -/
def hodgeFilSub (L : Type*) [Field L] {d : ℕ} (w : Fin d → ℤ) (r : ℤ) :
    Submodule L (Fin d → L) :=
  ⟨⟨⟨{x : Fin d → L | ∀ i : Fin d, r < w i → x i = 0},
    fun hx hy i hi ↦ (congrArg₂ (· + ·) (hx i hi) (hy i hi)).trans (add_zero 0)⟩,
    fun _ _ ↦ rfl⟩,
    fun c _ hx i hi ↦ (congrArg (c * ·) (hx i hi)).trans (mul_zero c)⟩
/-- Membership criterion for `hodgeFilSub L w r`. -/
@[scoped simp] theorem mem_hodgeFilSub {L : Type*} [Field L] {d : ℕ} {w : Fin d → ℤ} {r : ℤ}
    {x : Fin d → L} :
    x ∈ hodgeFilSub L w r ↔ ∀ i : Fin d, r < w i → x i = 0 := Iff.rfl
/-- Monotonicity of `hodgeFilSub L w` in `r : ℤ`. -/
theorem hodgeFilSub_mono (L : Type*) [Field L] {d : ℕ} (w : Fin d → ℤ) {r₁ r₂ : ℤ}
    (hr : r₁ ≤ r₂) : hodgeFilSub L w r₁ ≤ hodgeFilSub L w r₂ :=
  fun _ hx i hi ↦ hx i (lt_of_le_of_lt hr hi)
/-- Parabolic Lie subalgebra `𝔭_w = {X ∈ M_d(L) | q < p → w q < w p → X p q = 0}`. -/
def parabolicSub (L : Type*) [Field L] {d : ℕ} (w : Fin d → ℤ) :
    Submodule L (Matrix (Fin d) (Fin d) L) :=
  ⟨⟨⟨{X : Matrix (Fin d) (Fin d) L | ∀ q p : Fin d, q < p → w q < w p → X p q = 0},
    fun hX hY q p hqp hw ↦
      (congrArg₂ (· + ·) (hX q p hqp hw) (hY q p hqp hw)).trans (add_zero 0)⟩,
    fun _ _ _ _ ↦ rfl⟩,
    fun c _ hX q p hqp hw ↦ (congrArg (c * ·) (hX q p hqp hw)).trans (mul_zero c)⟩
/-- Membership criterion for `parabolicSub L w`. -/
@[scoped simp] theorem mem_parabolicSub {L : Type*} [Field L] {d : ℕ} {w : Fin d → ℤ}
    {X : Matrix (Fin d) (Fin d) L} :
    X ∈ parabolicSub L w ↔ ∀ q p : Fin d, q < p → w q < w p → X p q = 0 := Iff.rfl
/-- Complementary nilpotent flag tangent submodule `𝔫⁻_w ⊆ M_d(L)` supported on lower jumps. -/
def flagTangentSub (L : Type*) [Field L] {d : ℕ} (w : Fin d → ℤ) :
    Submodule L (Matrix (Fin d) (Fin d) L) :=
  ⟨⟨⟨{X : Matrix (Fin d) (Fin d) L | ∀ p q : Fin d, ¬ (q < p ∧ w q < w p) → X p q = 0},
    fun hX hY p q hpq ↦ (congrArg₂ (· + ·) (hX p q hpq) (hY p q hpq)).trans (add_zero 0)⟩,
    fun _ _ _ ↦ rfl⟩,
    fun c _ hX p q hpq ↦ (congrArg (c * ·) (hX p q hpq)).trans (mul_zero c)⟩
/-- Membership criterion for `flagTangentSub L w`. -/
@[scoped simp] theorem mem_flagTangentSub {L : Type*} [Field L] {d : ℕ} {w : Fin d → ℤ}
    {X : Matrix (Fin d) (Fin d) L} :
    X ∈ flagTangentSub L w ↔ ∀ p q : Fin d, ¬ (q < p ∧ w q < w p) → X p q = 0 := Iff.rfl
/-- Stabilizer theorem: for weakly increasing `w`, `X ∈ parabolicSub L w` iff `Matrix.mulVec X`
preserves `hodgeFilSub L w r` for all `r : ℤ`. -/
theorem mem_parabolicSub_iff_mapsTo_hodgeFilSub {L : Type*} [Field L] {d : ℕ}
    {w : Fin d → ℤ} (hw : ∀ i j : Fin d, i ≤ j → w i ≤ w j) (X : Matrix (Fin d) (Fin d) L) :
    X ∈ parabolicSub L w ↔
      ∀ r : ℤ, ∀ x ∈ hodgeFilSub L w r, Matrix.mulVec X x ∈ hodgeFilSub L w r := by
  constructor
  · intro hX r x hx p hp
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq : r < w q
    · rw [hx q hq, mul_zero]
    · have hw_lt : w q < w p := lt_of_le_of_lt (le_of_not_gt hq) hp
      have hqp : q < p := by
        by_contra hnot
        exact not_le_of_gt hw_lt (hw p q (le_of_not_gt hnot))
      rw [hX q p hqp hw_lt, zero_mul]
  · intro hstab q p _ hw_lt
    let e_q : Fin d → L := Pi.single q 1
    have he_mem : e_q ∈ hodgeFilSub L w (w q) := fun i hi ↦
      Pi.single_eq_of_ne (fun heq ↦ lt_irrefl (w q) (by rwa [heq] at hi)) 1
    simpa [e_q, Matrix.mulVec_single, mul_one] using hstab (w q) e_q he_mem p hw_lt
/-- Direct-sum decomposition `M_d(L) = parabolicSub L w ⊕ flagTangentSub L w`. -/
theorem isCompl_parabolicSub_flagTangentSub (L : Type*) [Field L] {d : ℕ} (w : Fin d → ℤ) :
    IsCompl (parabolicSub L w) (flagTangentSub L w) := by
  refine IsCompl.of_eq ?_ ?_
  · ext X
    simp only [Submodule.mem_inf, mem_parabolicSub, mem_flagTangentSub, Submodule.mem_bot]
    refine ⟨fun ⟨hP, hN⟩ ↦ Matrix.ext fun p q ↦ ?_, ?_⟩
    · by_cases hcond : q < p ∧ w q < w p
      · exact hP q p hcond.1 hcond.2
      · exact hN p q hcond
    · rintro rfl
      exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  · ext X
    simp only [Submodule.mem_top, iff_true]
    let X_N : Matrix (Fin d) (Fin d) L :=
      Matrix.of fun p q ↦ if q < p ∧ w q < w p then X p q else 0
    let X_P : Matrix (Fin d) (Fin d) L :=
      Matrix.of fun p q ↦ if q < p ∧ w q < w p then 0 else X p q
    have hsum : X_P + X_N = X := Matrix.ext fun p q ↦ by
      by_cases h : q < p ∧ w q < w p
      · simp [X_P, X_N, h]
      · simp [X_P, X_N, h]
    rw [← hsum]
    exact Submodule.add_mem_sup (fun q p hqp hw ↦ by simp [X_P, hqp, hw])
      (fun p q hnot ↦ by simp [X_N, hnot])
/-- Canonical `L`-linear isomorphism `(M_d(L) ⧸ parabolicSub L w) ≃ₗ[L] flagTangentSub L w`. -/
noncomputable def quotientParabolicEquiv (L : Type*) [Field L] {d : ℕ} (w : Fin d → ℤ) :
    (Matrix (Fin d) (Fin d) L ⧸ parabolicSub L w) ≃ₗ[L] flagTangentSub L w :=
  Submodule.quotientEquivOfIsCompl (parabolicSub L w) (flagTangentSub L w)
    (isCompl_parabolicSub_flagTangentSub L w)
/-- On elements `X ∈ flagTangentSub L w`, `quotientParabolicEquiv L w` recovers `⟨X, hX⟩`. -/
@[scoped simp] theorem quotientParabolicEquiv_mk_eq (L : Type*) [Field L] {d : ℕ} (w : Fin d → ℤ)
    {X : Matrix (Fin d) (Fin d) L} (hX : X ∈ flagTangentSub L w) :
    quotientParabolicEquiv L w (Submodule.Quotient.mk X) = ⟨X, hX⟩ :=
  (quotientParabolicEquiv L w).apply_symm_apply ⟨X, hX⟩
/-- Framing gauge space dimension `Module.finrank L (Matrix (Fin d) (Fin d) L) = d * d`. -/
theorem finrank_matrix_framing (L : Type*) [Field L] (d : ℕ) :
    Module.finrank L (Matrix (Fin d) (Fin d) L) = d * d := by simp [Module.finrank_matrix]
/-- Traceless matrix gauge submodule `𝔰𝔩_d(L) = ker(tr) ⊆ M_d(L)`. -/
def tracelessSub (L : Type*) [Field L] (d : ℕ) : Submodule L (Matrix (Fin d) (Fin d) L) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin d) L L)
/-- For `1 ≤ d`, `tracelessSub L d` has exact dimension `d * d - 1`. -/
theorem finrank_tracelessSub (L : Type*) [Field L] {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank L (tracelessSub L d) = d * d - 1 := by
  have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin d) L L) := fun c ↦
    ⟨Matrix.single ⟨0, hd⟩ ⟨0, hd⟩ c, by simp [Matrix.traceLinearMap_apply, Matrix.trace]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin d) L L)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    finrank_matrix_framing] at hrn
  change Module.finrank L (LinearMap.ker (Matrix.traceLinearMap (Fin d) L L)) = d * d - 1
  omega
private theorem flagTangentCoord_inv_mem (L : Type*) [Field L] {fK d : ℕ}
    (v : Fin fK → Fin d → ℤ) (σ : Fin fK) (f : {p : Fin d × Fin d // p ∈ jumpPairs v σ} → L) :
    Matrix.of (fun p q ↦ if h : q < p ∧ v σ q < v σ p then
      f ⟨(q, p), mem_jumpPairs.mpr h⟩ else 0) ∈ flagTangentSub L (v σ) :=
  fun p q hnot ↦ by simp [hnot]
private def flagTangentInv (L : Type*) [Field L] {fK d : ℕ} (v : Fin fK → Fin d → ℤ)
    (σ : Fin fK) (f : {p : Fin d × Fin d // p ∈ jumpPairs v σ} → L) : flagTangentSub L (v σ) :=
  ⟨Matrix.of fun p q ↦ if h : q < p ∧ v σ q < v σ p then
      f ⟨(q, p), mem_jumpPairs.mpr h⟩ else 0, flagTangentCoord_inv_mem L v σ f⟩
private theorem flagTangentCoord_left_inv (L : Type*) [Field L] {fK d : ℕ}
    (v : Fin fK → Fin d → ℤ) (σ : Fin fK) :
    Function.LeftInverse (flagTangentInv L v σ)
      (fun (X : flagTangentSub L (v σ)) q ↦ X.1 q.1.2 q.1.1) := fun X ↦ by
  ext p q
  by_cases h : q < p ∧ v σ q < v σ p
  · simp [flagTangentInv, h]
  · simp [flagTangentInv, h, X.2 p q h]
private theorem flagTangentCoord_right_inv (L : Type*) [Field L] {fK d : ℕ}
    (v : Fin fK → Fin d → ℤ) (σ : Fin fK) :
    Function.RightInverse (flagTangentInv L v σ)
      (fun (X : flagTangentSub L (v σ)) q ↦ X.1 q.1.2 q.1.1) := fun f ↦ by
  ext ⟨⟨q, p⟩, hqp⟩
  have h := mem_jumpPairs.mp hqp
  simp [flagTangentInv, h.1, h.2]
private def flagTangentCoordEquiv (L : Type*) [Field L] {fK d : ℕ}
    (v : Fin fK → Fin d → ℤ) (σ : Fin fK) :
    flagTangentSub L (v σ) ≃ₗ[L] ({p : Fin d × Fin d // p ∈ jumpPairs v σ} → L) :=
  { toFun := fun X q ↦ X.1 q.1.2 q.1.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    invFun := flagTangentInv L v σ
    left_inv := flagTangentCoord_left_inv L v σ, right_inv := flagTangentCoord_right_inv L v σ }
/-- Exact `L`-dimension `Module.finrank L (flagTangentSub L (v σ)) = (jumpPairs v σ).card`. -/
theorem finrank_flagTangentSub (L : Type*) [Field L] {fK d : ℕ}
    (v : Fin fK → Fin d → ℤ) (σ : Fin fK) :
    Module.finrank L (flagTangentSub L (v σ)) = (jumpPairs v σ).card := by
  rw [LinearEquiv.finrank_eq (flagTangentCoordEquiv L v σ), Module.finrank_pi, Fintype.card_coe]
/-- Exact `L`-dimension of the Grassmannian quotient `M_d(L) ⧸ parabolicSub L (v σ)`. -/
theorem finrank_quotient_parabolicSub (L : Type*) [Field L] {fK d : ℕ}
    (v : Fin fK → Fin d → ℤ) (σ : Fin fK) :
    Module.finrank L (Matrix (Fin d) (Fin d) L ⧸ parabolicSub L (v σ)) = (jumpPairs v σ).card := by
  rw [LinearEquiv.finrank_eq (quotientParabolicEquiv L (v σ)), finrank_flagTangentSub]
/-- Weil-restricted flag tangent submodule `⨁_σ 𝔫⁻_{v_σ} ⊆ ∏_σ M_d(L)`. -/
def resFlagSub (L : Type*) [Field L] {fK d : ℕ} (v : Fin fK → Fin d → ℤ) :
    Submodule L (Fin fK → Matrix (Fin d) (Fin d) L) :=
  ⟨⟨⟨{F : Fin fK → Matrix (Fin d) (Fin d) L | ∀ σ : Fin fK, F σ ∈ flagTangentSub L (v σ)},
    fun hF hG σ ↦ (flagTangentSub L (v σ)).add_mem (hF σ) (hG σ)⟩,
    fun σ ↦ (flagTangentSub L (v σ)).zero_mem⟩,
    fun c _ hF σ ↦ (flagTangentSub L (v σ)).smul_mem c (hF σ)⟩
/-- Membership criterion for `resFlagSub L v`. -/
@[scoped simp] theorem mem_resFlagSub {L : Type*} [Field L] {fK d : ℕ} {v : Fin fK → Fin d → ℤ}
    {F : Fin fK → Matrix (Fin d) (Fin d) L} :
    F ∈ resFlagSub L v ↔ ∀ σ : Fin fK, F σ ∈ flagTangentSub L (v σ) := Iff.rfl
private def resFlagPiEquiv (L : Type*) [Field L] {fK d : ℕ} (v : Fin fK → Fin d → ℤ) :
    resFlagSub L v ≃ₗ[L] (∀ σ : Fin fK, flagTangentSub L (v σ)) :=
  { toFun := fun F σ ↦ ⟨F.1 σ, F.2 σ⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    invFun := fun G ↦ ⟨fun σ ↦ (G σ).1, fun σ ↦ (G σ).2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
/-- Over any field `L`, `Module.finrank L (resFlagSub L v) = localFlagDim v`. -/
theorem finrank_resFlagSub (L : Type*) [Field L] {fK d : ℕ} (v : Fin fK → Fin d → ℤ) :
    Module.finrank L (resFlagSub L v) = localFlagDim v := by
  rw [LinearEquiv.finrank_eq (resFlagPiEquiv L v), Module.finrank_pi_fintype]
  simp [localFlagDim, finrank_flagTangentSub]
/-- For `1 ≤ d` and `IsRegularHT v`, `resFlagSub L v` has dimension `fK * (d * (d - 1) / 2)`. -/
theorem finrank_resFlagSub_of_isRegularHT (L : Type*) [Field L] {fK d : ℕ} (hd : 1 ≤ d)
    {v : Fin fK → Fin d → ℤ} (hv : IsRegularHT v) :
    Module.finrank L (resFlagSub L v) = fK * (d * (d - 1) / 2) := by
  rw [finrank_resFlagSub, localFlagDim_eq_of_isRegularHT hd hv]
/-- Framed crystalline tangent dimension `d * d + fK * (d * (d - 1) / 2)` under `IsRegularHT v`. -/
theorem finrank_framedTangent_of_isRegularHT (L : Type*) [Field L] {fK d : ℕ} (hd : 1 ≤ d)
    {v : Fin fK → Fin d → ℤ} (hv : IsRegularHT v) :
    Module.finrank L (Matrix (Fin d) (Fin d) L × resFlagSub L v) =
      d * d + fK * (d * (d - 1) / 2) := by
  rw [Module.finrank_prod, finrank_matrix_framing, finrank_resFlagSub_of_isRegularHT L hd hv]
/-- Fixed-determinant framed tangent dimension `(d * d - 1) + fK * (d * (d - 1) / 2)`. -/
theorem finrank_fixedDetTangent_of_isRegularHT (L : Type*) [Field L] {fK d : ℕ} (hd : 1 ≤ d)
    {v : Fin fK → Fin d → ℤ} (hv : IsRegularHT v) :
    Module.finrank L (tracelessSub L d × resFlagSub L v) =
      (d * d - 1) + fK * (d * (d - 1) / 2) := by
  rw [Module.finrank_prod, finrank_tracelessSub L hd, finrank_resFlagSub_of_isRegularHT L hd hv]

end LinearFlagSpaces

/-! ### 3. Filtered $(\varphi, I)$-Modules, Isocrystal Commutants, and Gauge Cancellation -/

section FilteredModules

/-- Framed potentially crystalline filtered `(φ, I)`-module of rank `d` and base degree `fK`. -/
structure CrystPhiModule (L : Type*) [Field L] (I : Type*) (fK d : ℕ) where
  /-- Matrix of the linearized Frobenius operator `φ` on `L^d`. -/
  frobeniusMat : Matrix (Fin d) (Fin d) L
  /-- Matrix representation of the finite Galois inertia group `I` on `L^d`. -/
  inertialMat : I → Matrix (Fin d) (Fin d) L
  /-- Labeled Hodge–Tate jump weights across the `fK` embeddings of `K`. -/
  hodgeWeights : Fin fK → Fin d → ℤ
  /-- Per-embedding basis-change frame positioning the geometric Hodge filtration on `L^d`. -/
  flagFrame : Fin fK → Matrix (Fin d) (Fin d) L
/-- Extensionality principle for `CrystPhiModule`. -/
@[scoped ext] theorem crystPhiModule_ext {L : Type*} [Field L] {I : Type*} {fK d : ℕ}
    {M₁ M₂ : CrystPhiModule L I fK d}
    (hfrob : M₁.frobeniusMat = M₂.frobeniusMat) (hinert : M₁.inertialMat = M₂.inertialMat)
    (hwt : M₁.hodgeWeights = M₂.hodgeWeights) (hframe : M₁.flagFrame = M₂.flagFrame) : M₁ = M₂ := by
  cases M₁
  cases M₂
  congr
/-- Geometric ascending Hodge filtration `g_σ(Fil_r(v_σ)) ⊆ L^d` of `M` at `(σ, r)`. -/
def moduleHodgeFil {L : Type*} [Field L] {I : Type*} {fK d : ℕ}
    (M : CrystPhiModule L I fK d) (σ : Fin fK) (r : ℤ) : Submodule L (Fin d → L) :=
  (hodgeFilSub L (M.hodgeWeights σ) r).map (Matrix.mulVecLin (M.flagFrame σ))
/-- Monotonicity of `moduleHodgeFil M σ` in `r : ℤ`. -/
theorem moduleHodgeFil_mono {L : Type*} [Field L] {I : Type*} {fK d : ℕ}
    (M : CrystPhiModule L I fK d) (σ : Fin fK) {r₁ r₂ : ℤ} (hr : r₁ ≤ r₂) :
    moduleHodgeFil M σ r₁ ≤ moduleHodgeFil M σ r₂ :=
  Submodule.map_mono (hodgeFilSub_mono L (M.hodgeWeights σ) hr)
/-- Under `IsUnit (M.flagFrame σ).det`, `moduleHodgeFil M σ r` preserves filtration `finrank`. -/
theorem finrank_moduleHodgeFil {L : Type*} [Field L] {I : Type*} {fK d : ℕ}
    (M : CrystPhiModule L I fK d) (σ : Fin fK) (r : ℤ) (hdet : IsUnit (M.flagFrame σ).det) :
    Module.finrank L (moduleHodgeFil M σ r) =
      Module.finrank L (hodgeFilSub L (M.hodgeWeights σ) r) := by
  let u := Matrix.GeneralLinearGroup.mk'' (M.flagFrame σ) hdet
  have hinj : Function.Injective (Matrix.mulVecLin (M.flagFrame σ)) := fun x y hxy ↦ by
    have hmul := congrArg (Matrix.mulVec u⁻¹.1) hxy
    change u⁻¹.1.mulVec (u.1.mulVec x) = u⁻¹.1.mulVec (u.1.mulVec y) at hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.inv_mul u, Matrix.one_mulVec,
      Matrix.one_mulVec] at hmul
    exact hmul
  exact (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ hinj (hodgeFilSub L (M.hodgeWeights σ) r))).symm
/-- Admissibility of `M` for inertial type `τ`: invertible `φ`, exact inertial action `τ`,
`φ`–`I` commutation, and invertible filtration frames across `Fin fK`. -/
def IsAdmissibleCryst {L : Type*} [Field L] {I : Type*} [Group I] {fK d : ℕ}
    (τ : I →* Matrix.GeneralLinearGroup (Fin d) L) (M : CrystPhiModule L I fK d) : Prop :=
  IsUnit M.frobeniusMat.det ∧ (∀ γ : I, M.inertialMat γ = (τ γ : Matrix (Fin d) (Fin d) L)) ∧
    (∀ γ : I, M.frobeniusMat * M.inertialMat γ = M.inertialMat γ * M.frobeniusMat) ∧
    (∀ σ : Fin fK, IsUnit (M.flagFrame σ).det)
/-- Potentially semistable Griffiths `(φ, N)` relation `N * φ = q • (φ * N)` and `N ^ d = 0`. -/
def IsSemistablePair {L : Type*} [Field L] {d : ℕ} (q : L)
    (phiMat nilMat : Matrix (Fin d) (Fin d) L) : Prop :=
  q ≠ 0 ∧ nilMat * phiMat = q • (phiMat * nilMat) ∧ nilMat ^ d = 0
/-- Every Frobenius matrix forms a semistable pair with `N = 0` when `1 ≤ d` and `q ≠ 0`. -/
theorem isSemistablePair_zero_nil {L : Type*} [Field L] {d : ℕ} (hd : 1 ≤ d) {q : L} (hq : q ≠ 0)
    (phiMat : Matrix (Fin d) (Fin d) L) : IsSemistablePair q phiMat 0 :=
  ⟨hq, by simp, zero_pow (by omega)⟩
/-- Inertia-commutant submodule `E_I = {X ∈ M_d(L) | ∀ γ, X * act γ = act γ * X}`. -/
def commutantSub (L : Type*) [Field L] {I : Type*} {d : ℕ} (act : I → Matrix (Fin d) (Fin d) L) :
    Submodule L (Matrix (Fin d) (Fin d) L) :=
  ⟨⟨⟨{X | ∀ γ : I, X * act γ = act γ * X}, fun hX hY γ ↦ Commute.add_left (hX γ) (hY γ)⟩,
    fun γ ↦ Commute.zero_left (act γ)⟩, fun c _ hX γ ↦ Commute.smul_left (hX γ) c⟩
/-- Membership criterion for `commutantSub L act`. -/
@[scoped simp] theorem mem_commutantSub {L : Type*} [Field L] {I : Type*} {d : ℕ}
    {act : I → Matrix (Fin d) (Fin d) L} {X : Matrix (Fin d) (Fin d) L} :
    X ∈ commutantSub L act ↔ ∀ γ : I, X * act γ = act γ * X := Iff.rfl
/-- Scalar matrices belong to `commutantSub L act`. -/
theorem algebraMap_mem_commutantSub (L : Type*) [Field L] {I : Type*} {d : ℕ}
    (act : I → Matrix (Fin d) (Fin d) L) (c : L) :
    algebraMap L (Matrix (Fin d) (Fin d) L) c ∈ commutantSub L act :=
  fun γ ↦ Algebra.commutes c (act γ)
/-- Adjoint Frobenius difference `B ↦ B - φ B φ⁻¹` on `commutantSub L M.inertialMat`. -/
noncomputable def frobeniusDiff {L : Type*} [Field L] {I : Type*} {fK d : ℕ}
    (M : CrystPhiModule L I fK d) (hdet : IsUnit M.frobeniusMat.det)
    (hcomm : ∀ γ : I, M.frobeniusMat * M.inertialMat γ = M.inertialMat γ * M.frobeniusMat) :
    Module.End L (commutantSub L M.inertialMat) :=
  ⟨⟨fun B ↦ ⟨B.1 - (Matrix.GeneralLinearGroup.mk'' M.frobeniusMat hdet).1 * B.1 *
      ((Matrix.GeneralLinearGroup.mk'' M.frobeniusMat hdet)⁻¹ : Matrix (Fin d) (Fin d) L),
    fun γ ↦ Commute.sub_left (B.2 γ) (Commute.mul_left
      (Commute.mul_left (hcomm γ) (B.2 γ))
      (Commute.units_inv_left (u := Matrix.GeneralLinearGroup.mk'' M.frobeniusMat hdet)
        (hcomm γ)))⟩,
    fun B₁ B₂ ↦ Subtype.ext ((congrArg ((B₁.1 + B₂.1) - ·)
      ((congrArg (· * ((Matrix.GeneralLinearGroup.mk'' M.frobeniusMat hdet)⁻¹ :
          Matrix (Fin d) (Fin d) L))
        (mul_add (Matrix.GeneralLinearGroup.mk'' M.frobeniusMat hdet).1 B₁.1 B₂.1)).trans
        (add_mul _ _ _))).trans (sub_add_sub_comm B₁.1 _ B₂.1 _).symm)⟩,
    fun c B ↦ Subtype.ext ((congrArg (c • B.1 - ·)
      ((congrArg (· * ((Matrix.GeneralLinearGroup.mk'' M.frobeniusMat hdet)⁻¹ :
          Matrix (Fin d) (Fin d) L))
        (Matrix.mul_smul (Matrix.GeneralLinearGroup.mk'' M.frobeniusMat hdet).1 c B.1)).trans
        (Matrix.smul_mul c
          ((Matrix.GeneralLinearGroup.mk'' M.frobeniusMat hdet).1 * B.1)
          ((Matrix.GeneralLinearGroup.mk'' M.frobeniusMat hdet)⁻¹ :
            Matrix (Fin d) (Fin d) L)))).trans
      (smul_sub c B.1 _).symm)⟩
/-- Rank-nullity balance `dim_L (E_I ⧸ range frobeniusDiff) = dim_L (ker frobeniusDiff)`. -/
theorem finrank_coker_frobeniusDiff_eq_ker {L : Type*} [Field L] {I : Type*} {fK d : ℕ}
    (M : CrystPhiModule L I fK d) (hdet : IsUnit M.frobeniusMat.det)
    (hcomm : ∀ γ : I, M.frobeniusMat * M.inertialMat γ = M.inertialMat γ * M.frobeniusMat) :
    Module.finrank L (commutantSub L M.inertialMat ⧸ LinearMap.range (frobeniusDiff M hdet hcomm)) =
      Module.finrank L (LinearMap.ker (frobeniusDiff M hdet hcomm)) := by
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (frobeniusDiff M hdet hcomm))
  have hrn := LinearMap.finrank_range_add_finrank_ker (frobeniusDiff M hdet hcomm)
  omega
/-- Crystalline automorphism Lie algebra `H^0_{crys}(End M) ⊆ M_d(L)` preserving `(φ, I, Fil)`. -/
def crystAutSub {L : Type*} [Field L] {I : Type*} {fK d : ℕ} (M : CrystPhiModule L I fK d) :
    Submodule L (Matrix (Fin d) (Fin d) L) :=
  ⟨⟨⟨{X | X * M.frobeniusMat = M.frobeniusMat * X ∧
      (∀ γ : I, X * M.inertialMat γ = M.inertialMat γ * X) ∧
      (∀ σ : Fin fK, ∀ r : ℤ, ∀ x ∈ moduleHodgeFil M σ r,
        Matrix.mulVec X x ∈ moduleHodgeFil M σ r)},
    fun hX hY ↦ ⟨Commute.add_left hX.1 hY.1, fun γ ↦ Commute.add_left (hX.2.1 γ) (hY.2.1 γ),
      fun σ r x hx ↦ (Matrix.add_mulVec _ _ x).symm ▸
        (moduleHodgeFil M σ r).add_mem (hX.2.2 σ r x hx) (hY.2.2 σ r x hx)⟩⟩,
    ⟨Commute.zero_left M.frobeniusMat, fun γ ↦ Commute.zero_left (M.inertialMat γ),
      fun σ r x _ ↦ (Matrix.zero_mulVec x).symm ▸ (moduleHodgeFil M σ r).zero_mem⟩⟩,
    fun c _ hX ↦ ⟨Commute.smul_left hX.1 c, fun γ ↦ Commute.smul_left (hX.2.1 γ) c,
      fun σ r x hx ↦ (Matrix.smul_mulVec c _ x).symm ▸
        (moduleHodgeFil M σ r).smul_mem c (hX.2.2 σ r x hx)⟩⟩
/-- Scalar matrices `algebraMap L (M_d(L)) c` belong to `crystAutSub M`. -/
theorem scalar_mem_crystAutSub {L : Type*} [Field L] {I : Type*} {fK d : ℕ}
    (M : CrystPhiModule L I fK d) (c : L) :
    algebraMap L (Matrix (Fin d) (Fin d) L) c ∈ crystAutSub M := by
  refine ⟨Algebra.commutes c M.frobeniusMat, fun γ ↦ Algebra.commutes c (M.inertialMat γ),
    fun σ r x hx ↦ ?_⟩
  have hmul : Matrix.mulVec (algebraMap L (Matrix (Fin d) (Fin d) L) c) x = c • x :=
    funext fun i ↦ by simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  exact hmul ▸ (moduleHodgeFil M σ r).smul_mem c hx
/-- For `1 ≤ d`, `1 ≤ Module.finrank L (crystAutSub M)`. -/
theorem one_le_finrank_crystAutSub {L : Type*} [Field L] {I : Type*} {fK d : ℕ}
    (hd : 1 ≤ d) (M : CrystPhiModule L I fK d) : 1 ≤ Module.finrank L (crystAutSub M) := by
  have hone_ne : (1 : Matrix (Fin d) (Fin d) L) ≠ 0 := fun h ↦
    one_ne_zero (α := L) (by simpa using congrFun (congrFun h ⟨0, hd⟩) ⟨0, hd⟩)
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨1, by simpa using scalar_mem_crystAutSub M 1⟩, fun h ↦ hone_ne (congrArg Subtype.val h)⟩
/-- Kisin's framed cocycle gauge cancellation: under `(Z1f ⧸ range ∂₀) ≃ₗ[L] ker ∂₀ × resFlagSub`,
`dim_L Z1f = d^2 + localFlagDim v` independently of `dim_L (ker ∂₀) = dim_L H^0`. -/
theorem finrank_framedCocycle_of_coboundary {L : Type*} [Field L] {Z1f : Type*}
    [AddCommGroup Z1f] [Module L Z1f] [FiniteDimensional L Z1f] {fK d : ℕ}
    (v : Fin fK → Fin d → ℤ) (coboundary : Matrix (Fin d) (Fin d) L →ₗ[L] Z1f)
    (hBK : Nonempty ((Z1f ⧸ LinearMap.range coboundary) ≃ₗ[L]
      (LinearMap.ker coboundary × resFlagSub L v))) :
    Module.finrank L Z1f = d * d + localFlagDim v := by
  obtain ⟨e⟩ := hBK
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range coboundary)
  have hrn := LinearMap.finrank_range_add_finrank_ker coboundary
  have he := LinearEquiv.finrank_eq e
  rw [Module.finrank_prod, finrank_resFlagSub] at he
  rw [finrank_matrix_framing] at hrn
  omega
/-- Under scalar centralizer `dim_L (ker ∂₀) = 1` and `IsRegularHT v` (`1 ≤ d`), the unframed
crystalline tangent space `Z1f ⧸ range ∂₀` has dimension `1 + fK * (d * (d - 1) / 2)`. -/
theorem finrank_unframedH1_of_scalar_centralizer {L : Type*} [Field L] {Z1f : Type*}
    [AddCommGroup Z1f] [Module L Z1f] [FiniteDimensional L Z1f] {fK d : ℕ} (hd : 1 ≤ d)
    {v : Fin fK → Fin d → ℤ} (hv : IsRegularHT v) (coboundary : Matrix (Fin d) (Fin d) L →ₗ[L] Z1f)
    (hBK : Nonempty ((Z1f ⧸ LinearMap.range coboundary) ≃ₗ[L]
      (LinearMap.ker coboundary × resFlagSub L v)))
    (hscalar : Module.finrank L (LinearMap.ker coboundary) = 1) :
    Module.finrank L (Z1f ⧸ LinearMap.range coboundary) = 1 + fK * (d * (d - 1) / 2) := by
  have htot := finrank_framedCocycle_of_coboundary v coboundary hBK
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range coboundary)
  have hrn := LinearMap.finrank_range_add_finrank_ker coboundary
  rw [localFlagDim_eq_of_isRegularHT hd hv] at htot
  rw [finrank_matrix_framing, hscalar] at hrn
  omega

end FilteredModules

/-! ### 4. Generic-Fiber Smooth Lifting Charts, Completed Stalks, and Equidimensionality -/

section GenericFiberRings

/-- Coordinate index type `(Fin d × Fin d) ⊕ (Σ σ, jumpPairs v σ)` for `R^{□, v}(τ, v)[1/ℓ]`. -/
def FramedCoord {fK d : ℕ} (v : Fin fK → Fin d → ℤ) : Type :=
  (Fin d × Fin d) ⊕ (Σ σ : Fin fK, {p : Fin d × Fin d // p ∈ jumpPairs v σ})
/-- `Fintype` instance on `FramedCoord v`. -/
scoped instance instFintypeFramed {fK d : ℕ} (v : Fin fK → Fin d → ℤ) :
    Fintype (FramedCoord v) :=
  inferInstanceAs (Fintype
    ((Fin d × Fin d) ⊕ (Σ σ : Fin fK, {p : Fin d × Fin d // p ∈ jumpPairs v σ})))
/-- `DecidableEq` instance on `FramedCoord v`. -/
scoped instance instDecidableFramed {fK d : ℕ} (v : Fin fK → Fin d → ℤ) :
    DecidableEq (FramedCoord v) :=
  inferInstanceAs (DecidableEq
    ((Fin d × Fin d) ⊕ (Σ σ : Fin fK, {p : Fin d × Fin d // p ∈ jumpPairs v σ})))
/-- Exact cardinality `Nat.card (FramedCoord v) = d * d + localFlagDim v`. -/
theorem natCard_framedCoord {fK d : ℕ} (v : Fin fK → Fin d → ℤ) :
    Nat.card (FramedCoord v) = d * d + localFlagDim v := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card ((Fin d × Fin d) ⊕
    (Σ σ : Fin fK, {p : Fin d × Fin d // p ∈ jumpPairs v σ})) = d * d + localFlagDim v
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma,
    Fintype.card_coe, localFlagDim]
/-- Under `IsRegularHT v` (`1 ≤ d`), `Nat.card (FramedCoord v) = d * d + fK * (d * (d - 1) / 2)`. -/
theorem natCard_framedCoord_of_isRegularHT {fK d : ℕ} (hd : 1 ≤ d)
    {v : Fin fK → Fin d → ℤ} (hv : IsRegularHT v) :
    Nat.card (FramedCoord v) = d * d + fK * (d * (d - 1) / 2) := by
  rw [natCard_framedCoord, localFlagDim_eq_of_isRegularHT hd hv]
/-- Characteristic-zero identity casting `d * d + fK * (d * (d - 1) / 2)` into `[Field L]`. -/
theorem framedCrystDim_cast_eq (L : Type*) [Field L] [CharZero L] (fK d : ℕ) (hd : 1 ≤ d) :
    ((d * d + fK * (d * (d - 1) / 2) : ℕ) : L) =
      (d : L) ^ 2 + (fK : L) * ((d : L) * ((d : L) - 1) / 2) := by
  obtain ⟨k, hk⟩ := two_dvd_mul_pred d hd
  have hdiv : d * (d - 1) / 2 = k := hk ▸ Nat.mul_div_right k (by norm_num)
  have hk_cast : ((d : L) * ((d : L) - 1)) = 2 * (k : L) := by
    have hnat : ((d * (d - 1) : ℕ) : L) = ((2 * k : ℕ) : L) := congrArg Nat.cast hk
    rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one, Nat.cast_mul, Nat.cast_two] at hnat
    exact hnat
  rw [hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hk_cast]
  field_simp [two_ne_zero (α := L)]
/-- Fixed-determinant coordinate index type of cardinality `(d^2 - 1) + localFlagDim v`. -/
def FixedDetCoord {fK d : ℕ} (hd : 1 ≤ d) (v : Fin fK → Fin d → ℤ) : Type :=
  {q : Fin d × Fin d // q ≠ (⟨0, hd⟩, ⟨0, hd⟩)} ⊕
    (Σ σ : Fin fK, {p : Fin d × Fin d // p ∈ jumpPairs v σ})
/-- `Fintype` instance on `FixedDetCoord hd v`. -/
scoped instance instFintypeFixed {fK d : ℕ} (hd : 1 ≤ d) (v : Fin fK → Fin d → ℤ) :
    Fintype (FixedDetCoord hd v) :=
  inferInstanceAs (Fintype ({q : Fin d × Fin d // q ≠ (⟨0, hd⟩, ⟨0, hd⟩)} ⊕
    (Σ σ : Fin fK, {p : Fin d × Fin d // p ∈ jumpPairs v σ})))
/-- `DecidableEq` instance on `FixedDetCoord hd v`. -/
scoped instance instDecidableFixed {fK d : ℕ} (hd : 1 ≤ d) (v : Fin fK → Fin d → ℤ) :
    DecidableEq (FixedDetCoord hd v) :=
  inferInstanceAs (DecidableEq ({q : Fin d × Fin d // q ≠ (⟨0, hd⟩, ⟨0, hd⟩)} ⊕
    (Σ σ : Fin fK, {p : Fin d × Fin d // p ∈ jumpPairs v σ})))
/-- Exact cardinality `Nat.card (FixedDetCoord hd v) = (d * d - 1) + fK * (d * (d - 1) / 2)`. -/
theorem natCard_fixedDetCoord {fK d : ℕ} (hd : 1 ≤ d) {v : Fin fK → Fin d → ℤ}
    (hv : IsRegularHT v) :
    Nat.card (FixedDetCoord hd v) = (d * d - 1) + fK * (d * (d - 1) / 2) := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card ({q : Fin d × Fin d // q ≠ (⟨0, hd⟩, ⟨0, hd⟩)} ⊕
    (Σ σ : Fin fK, {p : Fin d × Fin d // p ∈ jumpPairs v σ})) = _
  have hsub : Fintype.card {q : Fin d × Fin d // q ≠ (⟨0, hd⟩, ⟨0, hd⟩)} = d * d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin]
    simp
  rw [Fintype.card_sum, hsub, Fintype.card_sigma, ← localFlagDim_eq_of_isRegularHT hd hv]
  simp only [Fintype.card_coe, localFlagDim]
/-- Formal and standard smoothness of `MvPolynomial (FramedCoord v) L` over `L`. -/
theorem isStandardSmooth_crystChart (L : Type*) [Field L] {fK d : ℕ} (hd : 1 ≤ d)
    {v : Fin fK → Fin d → ℤ} (hv : IsRegularHT v) :
    Algebra.FormallySmooth L (MvPolynomial (FramedCoord v) L) ∧
      Algebra.IsStandardSmoothOfRelativeDimension
        (d * d + fK * (d * (d - 1) / 2)) L (MvPolynomial (FramedCoord v) L) :=
  ⟨inferInstance, natCard_framedCoord_of_isRegularHT hd hv ▸
    Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial L (FramedCoord v)⟩
/-- Formal and standard smoothness of `MvPolynomial (FixedDetCoord hd v) L` over `L`. -/
theorem isStandardSmooth_fixedDetChart (L : Type*) [Field L] {fK d : ℕ} (hd : 1 ≤ d)
    {v : Fin fK → Fin d → ℤ} (hv : IsRegularHT v) :
    Algebra.FormallySmooth L (MvPolynomial (FixedDetCoord hd v) L) ∧
      Algebra.IsStandardSmoothOfRelativeDimension
        ((d * d - 1) + fK * (d * (d - 1) / 2)) L (MvPolynomial (FixedDetCoord hd v) L) :=
  ⟨inferInstance, natCard_fixedDetCoord hd hv ▸
    Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial L (FixedDetCoord hd v)⟩
/-- Global Krull dimension `d^2 + localFlagDim v` of `MvPolynomial (FramedCoord v) L`. -/
theorem ringKrullDim_crystChart (L : Type*) [Field L] {fK d : ℕ} (v : Fin fK → Fin d → ℤ) :
    ringKrullDim (MvPolynomial (FramedCoord v) L) = (d * d + localFlagDim v : ℕ) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, natCard_framedCoord]
/-- Closed-point maximal ideal `𝔪_x = ker(aeval x)` at `x : FramedCoord v → L`. -/
noncomputable def crystPointIdeal {L : Type*} [Field L] {fK d : ℕ} {v : Fin fK → Fin d → ℤ}
    (x : FramedCoord v → L) : Ideal (MvPolynomial (FramedCoord v) L) :=
  RingHom.ker (MvPolynomial.aeval x).toRingHom
/-- `crystPointIdeal x` is a maximal ideal for every `x : FramedCoord v → L`. -/
scoped instance instMaximalPoint {L : Type*} [Field L] {fK d : ℕ} {v : Fin fK → Fin d → ℤ}
    (x : FramedCoord v → L) : (crystPointIdeal x).IsMaximal :=
  (Ideal.Quotient.maximal_ideal_iff_isField_quotient (crystPointIdeal x)).mpr
    ((RingHom.quotientKerEquivOfSurjective (f := (MvPolynomial.aeval (R := L) x).toRingHom)
      (fun c ↦ ⟨MvPolynomial.C c, MvPolynomial.aeval_C x c⟩)).toMulEquiv.isField
        (Field.toIsField L))
/-- Stalk Krull dimension `d * d + fK * (d * (d - 1) / 2)` at any `L`-rational point `x`. -/
theorem ringKrullDim_loc_crystPointIdeal {L : Type*} [Field L] {fK d : ℕ} (hd : 1 ≤ d)
    {v : Fin fK → Fin d → ℤ} (hv : IsRegularHT v) (x : FramedCoord v → L) :
    ringKrullDim (Localization.AtPrime (crystPointIdeal x)) =
      (d * d + fK * (d * (d - 1) / 2) : ℕ) := by
  have hover : (crystPointIdeal x).LiesOver (⊥ : Ideal L) :=
    ⟨Ideal.ext fun c ↦ by simp [Ideal.under_def, crystPointIdeal, MvPolynomial.algebraMap_eq]⟩
  have hbot_max : (⊥ : Ideal L).IsMaximal := Ideal.bot_isMaximal
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (crystPointIdeal x),
    MvPolynomial.height_eq_height_add_natCard (⊥ : Ideal L) (crystPointIdeal x),
    Ideal.height_bot, zero_add, natCard_framedCoord_of_isRegularHT hd hv, WithBot.coe_natCast]
/-- Kisin's Theorem 3.3.4 completed local stalk Krull dimension `d * d + fK * (d * (d - 1) / 2)`
for the `𝔪_x`-adic completion at any `L`-point `x`. -/
theorem ringKrullDim_completed_crystPointIdeal {L : Type*} [Field L] {fK d : ℕ} (hd : 1 ≤ d)
    {v : Fin fK → Fin d → ℤ} (hv : IsRegularHT v) (x : FramedCoord v → L) :
    ringKrullDim (AdicCompletion
      (IsLocalRing.maximalIdeal (Localization.AtPrime (crystPointIdeal x)))
      (Localization.AtPrime (crystPointIdeal x))) = (d * d + fK * (d * (d - 1) / 2) : ℕ) := by
  have hnoeth : IsNoetherianRing (Localization.AtPrime (crystPointIdeal x)) :=
    IsLocalization.isNoetherianRing (crystPointIdeal x).primeCompl _
      (inferInstanceAs (IsNoetherianRing (MvPolynomial (FramedCoord v) L)))
  rw [TauCeti.AdicCompletion.ringKrullDim_eq, ringKrullDim_loc_crystPointIdeal hd hv x]
private theorem minimalPrimes_pi_domain {ι : Type*} [Finite ι]
    (fam : ι → Type*) [∀ i, CommRing (fam i)] [∀ i, IsDomain (fam i)]
    (P : Ideal (∀ i : ι, fam i)) :
    P ∈ minimalPrimes (∀ i : ι, fam i) ↔ ∃ i : ι, P = RingHom.ker (Pi.evalRingHom fam i) := by
  let hfin : Fintype ι := Fintype.ofFinite ι
  classical
  have hsurj : ∀ i : ι, Function.Surjective (Pi.evalRingHom fam i) := fun i a ↦
    ⟨Pi.single i a, by simp⟩
  have hprime_ker : ∀ i : ι, (RingHom.ker (Pi.evalRingHom fam i)).IsPrime := fun i ↦
    (Ideal.Quotient.isDomain_iff_prime _).mp
      ((RingHom.quotientKerEquivOfSurjective (hsurj i)).toMulEquiv.isDomain (fam i))
  have hmul_idemp : ∀ (i : ι) (f : ∀ j : ι, fam j), f i = 0 → f = f * (1 - Pi.single i 1) :=
    fun i f hfi ↦ funext fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simp [hfi]
      · simp [Pi.single_eq_of_ne hj]
  constructor
  · intro hP
    let factor : ι → (∀ j : ι, fam j) := fun i ↦ 1 - Pi.single i 1
    have hprod_zero : (∏ i : ι, factor i) = 0 := funext fun j ↦ by
      rw [Finset.prod_apply, Pi.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [factor])
    obtain ⟨i, _, hi_mem⟩ := hP.1.1.prod_mem_iff.mp (hprod_zero ▸ P.zero_mem)
    have hle : RingHom.ker (Pi.evalRingHom fam i) ≤ P :=
      fun f hf ↦ hmul_idemp i f hf ▸ P.mul_mem_left f hi_mem
    exact ⟨i, le_antisymm (hP.2 ⟨hprime_ker i, bot_le⟩ hle) hle⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨hprime_ker i, bot_le⟩, fun Q hQ hQi ↦ ?_⟩
    let ei_one : ∀ j : ι, fam j := Pi.single i 1
    have hprod : ei_one * (1 - ei_one) = 0 := funext fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simp [ei_one]
      · simp [ei_one, Pi.single_eq_of_ne hj]
    rcases hQ.1.mem_or_mem (hprod ▸ Q.zero_mem) with h1 | h2
    · exact False.elim (one_ne_zero (α := fam i) (by simpa [ei_one] using (hQi h1).symm))
    · exact fun f hf ↦ hmul_idemp i f hf ▸ Q.mul_mem_left f h2
/-- Kisin's Theorem 3.3.8 multi-component formal smoothness of
`Fin c → MvPolynomial (FramedCoord v) L` over `L`. -/
theorem formallySmooth_crystComponents (L : Type*) [Field L] {fK d : ℕ}
    (c : ℕ) (v : Fin fK → Fin d → ℤ) :
    Algebra.FormallySmooth L (Fin c → MvPolynomial (FramedCoord v) L) :=
  (Algebra.FormallySmooth.pi_iff (R := L)
    (fun _ : Fin c ↦ MvPolynomial (FramedCoord v) L)).mpr fun _ ↦ inferInstance
/-- Kisin's Theorem 3.3.8 exact equidimensionality: every irreducible component of
`PrimeSpectrum (Fin c → MvPolynomial (FramedCoord v) L)` has dimension
`d * d + fK * (d * (d - 1) / 2)`. -/
theorem isPureDimensional_crystComponents (L : Type*) [Field L] {fK d : ℕ} (hd : 1 ≤ d)
    (c : ℕ) {v : Fin fK → Fin d → ℤ} (hv : IsRegularHT v) :
    TauCeti.IsPureDimensional (d * d + fK * (d * (d - 1) / 2))
      (PrimeSpectrum (Fin c → MvPolynomial (FramedCoord v) L)) := by
  let fam : Fin c → Type _ := fun _ ↦ MvPolynomial (FramedCoord v) L
  rw [TauCeti.isPureDimensional_primeSpectrum_iff]
  intro P hP
  obtain ⟨k, rfl⟩ := (minimalPrimes_pi_domain fam P).mp hP
  let ek := RingHom.quotientKerEquivOfSurjective (f := Pi.evalRingHom fam k)
    (fun a ↦ ⟨Pi.single k a, by simp⟩)
  rw [ringKrullDim_eq_of_ringEquiv ek, ringKrullDim_crystChart L v,
    localFlagDim_eq_of_isRegularHT hd hv]
/-- Global Krull dimension `d * d + fK * (d * (d - 1) / 2)` of the multi-component generic fiber
`Fin c → MvPolynomial (FramedCoord v) L` when `1 ≤ c` and `1 ≤ d`. -/
theorem ringKrullDim_crystComponents (L : Type*) [Field L] {fK d c : ℕ}
    (hd : 1 ≤ d) (hc : 1 ≤ c) {v : Fin fK → Fin d → ℤ} (hv : IsRegularHT v) :
    ringKrullDim (Fin c → MvPolynomial (FramedCoord v) L) =
      (d * d + fK * (d * (d - 1) / 2) : ℕ) := by
  let fam : Fin c → Type _ := fun _ ↦ MvPolynomial (FramedCoord v) L
  have hge : ringKrullDim (MvPolynomial (FramedCoord v) L) ≤ ringKrullDim (∀ k, fam k) :=
    ringKrullDim_le_of_surjective (Pi.evalRingHom fam ⟨0, hc⟩)
      (fun a ↦ ⟨Pi.single ⟨0, hc⟩ a, by simp⟩)
  rw [ringKrullDim_crystChart L v, localFlagDim_eq_of_isRegularHT hd hv] at hge
  have hpure := (TauCeti.isPureDimensional_primeSpectrum_iff.mp
    (isPureDimensional_crystComponents L hd c hv))
  refine le_antisymm (iSup_le fun l ↦ ?_) hge
  obtain ⟨Q, hQ_min, hQP⟩ := Ideal.exists_minimalPrimes_le (J := l.head.asIdeal) bot_le
  let qPt : Fin (l.length + 1) → PrimeSpectrum ((∀ k, fam k) ⧸ Q) := fun i ↦
    ⟨(l i).asIdeal.map (Ideal.Quotient.mk Q),
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]
        exact hQP.trans (l.head_le i))⟩
  have hstep : ∀ i : Fin l.length, qPt (Fin.castSucc i) < qPt (Fin.succ i) := fun i ↦ by
    refine lt_of_le_of_ne (Ideal.map_mono (le_of_lt (l.step i))) fun heq ↦ ?_
    have hcomap := congrArg (Ideal.comap (Ideal.Quotient.mk Q))
      (congrArg PrimeSpectrum.asIdeal heq)
    dsimp [qPt] at hcomap
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr (hQP.trans (l.head_le (Fin.castSucc i))),
      sup_eq_left.mpr (hQP.trans (l.head_le (Fin.succ i)))] at hcomap
    exact ne_of_lt (l.step i) (PrimeSpectrum.ext hcomap)
  let l' : LTSeries (PrimeSpectrum ((∀ k, fam k) ⧸ Q)) := ⟨l.length, qPt, hstep⟩
  calc
    (l.length : WithBot ℕ∞) = (l'.length : WithBot ℕ∞) := rfl
    _ ≤ ringKrullDim ((∀ k, fam k) ⧸ Q) :=
        le_iSup (fun s : LTSeries (PrimeSpectrum ((∀ k, fam k) ⧸ Q)) ↦ (s.length : WithBot ℕ∞)) l'
    _ = (d * d + fK * (d * (d - 1) / 2) : ℕ) := hpure Q hQ_min

end GenericFiberRings

/-! ### 5. Arithmetic Specializations and Non-Diagonal Crystalline Ground Producers -/

section GroundProducers

private theorem forall_fin2 {p : Fin 2 → Prop} (h0 : p 0) (h1 : p 1) : ∀ i : Fin 2, p i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
private theorem forall_fin3 {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ i : Fin 3, p i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
private theorem matTwo_eq {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := Matrix.ext (forall_fin2 (forall_fin2 h00 h01) (forall_fin2 h10 h11))
private theorem matThree_eq {R : Type*} {A B : Matrix (Fin 3) (Fin 3) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B :=
  Matrix.ext (forall_fin3 (forall_fin3 h00 h01 h02) (forall_fin3 h10 h11 h12)
    (forall_fin3 h20 h21 h22))
private theorem matTwo_mul_eq {R : Type*} [Semiring R] {A B C : Matrix (Fin 2) (Fin 2) R}
    (h : ∀ i j : Fin 2, A i 0 * B 0 j + A i 1 * B 1 j = C i j) : A * B = C :=
  Matrix.ext fun i j ↦ by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h i j
private theorem matThree_mul_eq {R : Type*} [Semiring R] {A B C : Matrix (Fin 3) (Fin 3) R}
    (h : ∀ i j : Fin 3, A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j = C i j) : A * B = C :=
  Matrix.ext fun i j ↦ by simpa [Matrix.mul_apply, Fin.sum_univ_three] using h i j
private theorem finset_fin3_prod_ext {s t : Finset (Fin 3 × Fin 3)}
    (h00 : (0, 0) ∈ s ↔ (0, 0) ∈ t) (h01 : (0, 1) ∈ s ↔ (0, 1) ∈ t) (h02 : (0, 2) ∈ s ↔ (0, 2) ∈ t)
    (h10 : (1, 0) ∈ s ↔ (1, 0) ∈ t) (h11 : (1, 1) ∈ s ↔ (1, 1) ∈ t) (h12 : (1, 2) ∈ s ↔ (1, 2) ∈ t)
    (h20 : (2, 0) ∈ s ↔ (2, 0) ∈ t) (h21 : (2, 1) ∈ s ↔ (2, 1) ∈ t)
    (h22 : (2, 2) ∈ s ↔ (2, 2) ∈ t) : s = t :=
  Finset.ext fun ⟨i, j⟩ ↦ forall_fin3 (p := fun i ↦ ∀ j, (i, j) ∈ s ↔ (i, j) ∈ t)
      (forall_fin3 h00 h01 h02) (forall_fin3 h10 h11 h12) (forall_fin3 h20 h21 h22) i j
private theorem isRegularHT_of_adj_two {fK : ℕ} {v : Fin fK → Fin 2 → ℤ}
    (h : ∀ σ : Fin fK, v σ 0 < v σ 1) : IsRegularHT v :=
  fun σ ↦ forall_fin2 (forall_fin2 (fun hij ↦ False.elim (lt_irrefl _ hij)) (fun _ ↦ h σ))
    (forall_fin2 (fun hij ↦ False.elim (not_lt_of_ge (Fin.zero_le _) hij))
      (fun hij ↦ False.elim (lt_irrefl _ hij)))
private theorem isRegularHT_of_adj_three {fK : ℕ} {v : Fin fK → Fin 3 → ℤ}
    (h01 : ∀ σ : Fin fK, v σ 0 < v σ 1) (h12 : ∀ σ : Fin fK, v σ 1 < v σ 2) : IsRegularHT v :=
  fun σ ↦ forall_fin3
    (forall_fin3 (fun hij ↦ False.elim (lt_irrefl _ hij)) (fun _ ↦ h01 σ)
      (fun _ ↦ lt_trans (h01 σ) (h12 σ)))
    (forall_fin3 (fun hij ↦ False.elim (not_lt_of_ge (Fin.zero_le _) hij))
      (fun hij ↦ False.elim (lt_irrefl _ hij)) (fun _ ↦ h12 σ))
    (forall_fin3 (fun hij ↦ False.elim (not_lt_of_ge (by norm_num) hij))
      (fun hij ↦ False.elim (not_lt_of_ge (by norm_num) hij))
      (fun hij ↦ False.elim (lt_irrefl _ hij)))
/-- Arithmetic dimension specializations for `GL_2/ℚ_ℓ` (`5`), `GL_3/ℚ_ℓ` (`12`), and
Kisin–Taylor `U(3)` split quadratic local lifting rings (`15`). -/
theorem arithmetic_specializations_gl2_gl3_u3 :
    2 * 2 + 1 * (2 * (2 - 1) / 2) = 5 ∧ 3 * 3 + 1 * (3 * (3 - 1) / 2) = 12 ∧
      3 * 3 + 2 * (3 * (3 - 1) / 2) = 15 := by norm_num
/-- Non-diagonal order-`2` swap inertial representation `ℤˣ →* GL_2(ℚ)`. -/
noncomputable def swapInertialRep : ℤˣ →* Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp
    ((MonoidHom.mk' (fun σ : Equiv.Perm (Fin 2) ↦
      LinearMap.GeneralLinearGroup.ofLinearEquiv
        { toFun := fun v ↦ v ∘ σ.symm, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          invFun := fun v ↦ v ∘ σ
          left_inv := fun v ↦ funext fun i ↦ congrArg v (σ.symm_apply_apply i)
          right_inv := fun v ↦ funext fun i ↦ congrArg v (σ.apply_symm_apply i) })
      (fun _ _ ↦ Units.ext (LinearMap.ext fun _ ↦ rfl))).comp
      ⟨⟨fun u ↦ if u = 1 then 1 else Equiv.swap 0 1, rfl⟩, fun u₁ u₂ ↦
        (Int.units_eq_one_or u₁).elim
          (fun h₁ ↦ h₁.symm ▸ (congrArg (fun z : ℤˣ ↦ if z = 1 then (1 : Equiv.Perm (Fin 2))
            else Equiv.swap 0 1) (one_mul u₂)).trans (one_mul _).symm)
          (fun h₁ ↦ (Int.units_eq_one_or u₂).elim
            (fun h₂ ↦ h₂.symm ▸ (congrArg (fun z : ℤˣ ↦ if z = 1 then (1 : Equiv.Perm (Fin 2))
              else Equiv.swap 0 1) (mul_one u₁)).trans (mul_one _).symm)
            (fun h₂ ↦ (congrArg₂ (fun a b : ℤˣ ↦ if a * b = 1 then (1 : Equiv.Perm (Fin 2))
              else Equiv.swap 0 1) h₁ h₂).trans
              ((Equiv.swap_mul_self (0 : Fin 2) 1).symm.trans
                ((congrArg₂ (· * ·)
                  (ite_eq_right_iff.mpr fun h : (-1 : ℤˣ) = 1 ↦
                    absurd h (ne_of_beq_false rfl)).symm
                  (ite_eq_right_iff.mpr fun h : (-1 : ℤˣ) = 1 ↦
                    absurd h (ne_of_beq_false rfl)).symm).trans
                  (congrArg₂ (fun a b : ℤˣ ↦ (if a = 1 then (1 : Equiv.Perm (Fin 2))
                    else Equiv.swap 0 1) * (if b = 1 then 1 else Equiv.swap 0 1))
                    h₁.symm h₂.symm)))))⟩)
/-- Ground producer 1: rank-`2`, quadratic (`[K : ℚ_ℓ] = 2`) non-diagonal crystalline module. -/
def quadDyadicMod : CrystPhiModule ℚ ℤˣ 2 2 where
  frobeniusMat := Matrix.of ![![3, 1], ![1, 3]]
  inertialMat u := if u = 1 then Matrix.of ![![1, 0], ![0, 1]] else Matrix.of ![![0, 1], ![1, 0]]
  hodgeWeights σ i :=
    if (σ : ℕ) = 0 then (if (i : ℕ) = 0 then -1 else 2) else (if (i : ℕ) = 0 then 0 else 4)
  flagFrame σ :=
    if (σ : ℕ) = 0 then Matrix.of ![![1, 1], ![1, 3]] else Matrix.of ![![2, -1], ![1, 1]]
/-- Strict regularity of `quadDyadicMod.hodgeWeights`. -/
theorem isRegularHT_quadDyadicMod : IsRegularHT quadDyadicMod.hodgeWeights :=
  isRegularHT_of_adj_two (forall_fin2 (by simp [quadDyadicMod]) (by simp [quadDyadicMod]))
/-- `quadDyadicMod` is an admissible potentially crystalline module of type `swapInertialRep`. -/
theorem isAdmissibleCryst_quadDyadicMod : IsAdmissibleCryst swapInertialRep quadDyadicMod := by
  refine ⟨(show quadDyadicMod.frobeniusMat.det = 8 by norm_num [quadDyadicMod, det_fin_two]) ▸
      IsUnit.mk0 8 (by norm_num), ?_, ?_, forall_fin2
      ((show (quadDyadicMod.flagFrame 0).det = 2 by norm_num [quadDyadicMod, det_fin_two]) ▸
        IsUnit.mk0 2 (by norm_num))
      ((show (quadDyadicMod.flagFrame 1).det = 3 by norm_num [quadDyadicMod, det_fin_two]) ▸
        IsUnit.mk0 3 (by norm_num))⟩
  · intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp only [quadDyadicMod, map_one, Units.val_one]
      exact matTwo_eq (by simp) (by simp) (by simp) (by simp)
    · have hA (i j : Fin 2) : (swapInertialRep (-1) : Matrix (Fin 2) (Fin 2) ℚ) i j =
          (Pi.single j 1 : Fin 2 → ℚ) (Equiv.swap 0 1 i) := by
        simpa [swapInertialRep] using
          (congrFun (Matrix.GeneralLinearGroup.toLin_apply (swapInertialRep (-1))
            (Pi.single j 1)) i).symm
      exact matTwo_eq (by simp [quadDyadicMod, hA]) (by simp [quadDyadicMod, hA])
        (by simp [quadDyadicMod, hA]) (by simp [quadDyadicMod, hA])
  · intro u
    dsimp only [quadDyadicMod]
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact matTwo_mul_eq (forall_fin2 (forall_fin2 (by norm_num) (by norm_num))
        (forall_fin2 (by norm_num) (by norm_num)))
    · exact matTwo_mul_eq (forall_fin2 (forall_fin2 (by norm_num) (by norm_num))
        (forall_fin2 (by norm_num) (by norm_num)))
/-- Ground invariants for `quadDyadicMod`: framed tangent dimension `6`, step-`0` filtration
dimension `1`, and determinant weights `1` and `4`. -/
theorem quadDyadicMod_tangent_and_fil :
    Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ × resFlagSub ℚ quadDyadicMod.hodgeWeights) = 6 ∧
      Module.finrank ℚ (moduleHodgeFil quadDyadicMod 0 0) = 1 ∧
      detWeight quadDyadicMod.hodgeWeights 0 = 1 ∧ detWeight quadDyadicMod.hodgeWeights 1 = 4 := by
  refine ⟨by rw [finrank_framedTangent_of_isRegularHT ℚ (by norm_num) isRegularHT_quadDyadicMod],
    ?_, by simp [detWeight, quadDyadicMod, Fin.sum_univ_two],
    by simp [detWeight, quadDyadicMod, Fin.sum_univ_two]⟩
  rw [finrank_moduleHodgeFil quadDyadicMod 0 0 (isAdmissibleCryst_quadDyadicMod.2.2.2 0)]
  let eEq : hodgeFilSub ℚ (quadDyadicMod.hodgeWeights 0) 0 ≃ₗ[ℚ] ℚ :=
    { toFun := fun x ↦ x.1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨fun i ↦ if (i : ℕ) = 0 then c else 0,
        forall_fin2 (fun hi ↦ by simp [quadDyadicMod] at hi) (fun _ ↦ by simp)⟩
      left_inv := fun x ↦ Subtype.ext <| funext <|
        forall_fin2 (by simp) (by simpa using (x.2 1 (by simp [quadDyadicMod])).symm)
      right_inv := fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq eEq, Module.finrank_self]
/-- Non-diagonal order-`2` anti-diagonal reflection inertial representation `ℤˣ →* GL_3(ℚ)`. -/
noncomputable def reflInertialRep : ℤˣ →* Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp
    ((MonoidHom.mk' (fun σ : Equiv.Perm (Fin 3) ↦
      LinearMap.GeneralLinearGroup.ofLinearEquiv
        { toFun := fun v ↦ v ∘ σ.symm, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          invFun := fun v ↦ v ∘ σ
          left_inv := fun v ↦ funext fun i ↦ congrArg v (σ.symm_apply_apply i)
          right_inv := fun v ↦ funext fun i ↦ congrArg v (σ.apply_symm_apply i) })
      (fun _ _ ↦ Units.ext (LinearMap.ext fun _ ↦ rfl))).comp
      ⟨⟨fun u ↦ if u = 1 then 1 else Equiv.swap 0 2, rfl⟩, fun u₁ u₂ ↦
        (Int.units_eq_one_or u₁).elim
          (fun h₁ ↦ h₁.symm ▸ (congrArg (fun z : ℤˣ ↦ if z = 1 then (1 : Equiv.Perm (Fin 3))
            else Equiv.swap 0 2) (one_mul u₂)).trans (one_mul _).symm)
          (fun h₁ ↦ (Int.units_eq_one_or u₂).elim
            (fun h₂ ↦ h₂.symm ▸ (congrArg (fun z : ℤˣ ↦ if z = 1 then (1 : Equiv.Perm (Fin 3))
              else Equiv.swap 0 2) (mul_one u₁)).trans (mul_one _).symm)
            (fun h₂ ↦ (congrArg₂ (fun a b : ℤˣ ↦ if a * b = 1 then (1 : Equiv.Perm (Fin 3))
              else Equiv.swap 0 2) h₁ h₂).trans
              ((Equiv.swap_mul_self (0 : Fin 3) 2).symm.trans
                ((congrArg₂ (· * ·)
                  (ite_eq_right_iff.mpr fun h : (-1 : ℤˣ) = 1 ↦
                    absurd h (ne_of_beq_false rfl)).symm
                  (ite_eq_right_iff.mpr fun h : (-1 : ℤˣ) = 1 ↦
                    absurd h (ne_of_beq_false rfl)).symm).trans
                  (congrArg₂ (fun a b : ℤˣ ↦ (if a = 1 then (1 : Equiv.Perm (Fin 3))
                    else Equiv.swap 0 2) * (if b = 1 then 1 else Equiv.swap 0 2))
                    h₁.symm h₂.symm)))))⟩)
/-- Ground producer 2 (Kisin–Taylor `U(3)` local module): rank-`3`, quadratic (`[K : ℚ_ℓ] = 2`),
conjugate-self-dual regular weights `(-3, 0, 2)` and `(-2, 0, 3)`. -/
def unitaryTriadMod : CrystPhiModule ℚ ℤˣ 2 3 where
  frobeniusMat := Matrix.of ![![4, 1, 1], ![1, 3, 1], ![1, 1, 4]]
  inertialMat u := if u = 1 then Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    else Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
  hodgeWeights σ i :=
    if (σ : ℕ) = 0 then (if (i : ℕ) = 0 then -3 else if (i : ℕ) = 1 then 0 else 2)
    else (if (i : ℕ) = 0 then -2 else if (i : ℕ) = 1 then 0 else 3)
  flagFrame σ := if (σ : ℕ) = 0 then Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 0, 2]]
    else Matrix.of ![![2, 1, 0], ![1, 1, 1], ![0, 1, 3]]
/-- Strict regularity of `unitaryTriadMod.hodgeWeights`. -/
theorem isRegularHT_unitaryTriadMod : IsRegularHT unitaryTriadMod.hodgeWeights :=
  isRegularHT_of_adj_three (forall_fin2 (by simp [unitaryTriadMod]) (by simp [unitaryTriadMod]))
    (forall_fin2 (by simp [unitaryTriadMod]) (by simp [unitaryTriadMod]))
/-- `unitaryTriadMod` is an admissible potentially crystalline module of type `reflInertialRep`. -/
theorem isAdmissibleCryst_unitaryTriadMod : IsAdmissibleCryst reflInertialRep unitaryTriadMod := by
  refine ⟨(show unitaryTriadMod.frobeniusMat.det = 39 by norm_num [unitaryTriadMod, det_fin_three])
      ▸ IsUnit.mk0 39 (by norm_num), ?_, ?_, forall_fin2
      ((show (unitaryTriadMod.flagFrame 0).det = 3 by norm_num [unitaryTriadMod, det_fin_three]) ▸
        IsUnit.mk0 3 (by norm_num))
      ((show (unitaryTriadMod.flagFrame 1).det = 1 by norm_num [unitaryTriadMod, det_fin_three]) ▸
        isUnit_one)⟩
  · intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp only [unitaryTriadMod, map_one, Units.val_one]
      exact matThree_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp)
    · have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
        Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
      have hA (i j : Fin 3) : (reflInertialRep (-1) : Matrix (Fin 3) (Fin 3) ℚ) i j =
          (Pi.single j 1 : Fin 3 → ℚ) (Equiv.swap 0 2 i) := by
        simpa [reflInertialRep] using
          (congrFun (Matrix.GeneralLinearGroup.toLin_apply (reflInertialRep (-1))
            (Pi.single j 1)) i).symm
      exact matThree_eq (by simp [unitaryTriadMod, hA]) (by simp [unitaryTriadMod, hA])
        (by simp [unitaryTriadMod, hA]) (by simp [unitaryTriadMod, hA, hs1])
        (by simp [unitaryTriadMod, hA, hs1]) (by simp [unitaryTriadMod, hA, hs1])
        (by simp [unitaryTriadMod, hA]) (by simp [unitaryTriadMod, hA])
        (by simp [unitaryTriadMod, hA])
  · intro u
    dsimp only [unitaryTriadMod]
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact matThree_mul_eq (forall_fin3 (forall_fin3 (by norm_num) (by norm_num) (by norm_num))
        (forall_fin3 (by norm_num) (by norm_num) (by norm_num))
        (forall_fin3 (by norm_num) (by norm_num) (by norm_num)))
    · exact matThree_mul_eq (forall_fin3 (forall_fin3 (by norm_num) (by norm_num) (by norm_num))
        (forall_fin3 (by norm_num) (by norm_num) (by norm_num))
        (forall_fin3 (by norm_num) (by norm_num) (by norm_num)))
/-- Kisin–Taylor `U(3)` ground theorem: conjugate-self-dual weights, completed stalk Krull
dimension `9 + 6 = 15` at the origin, and multi-component pure dimension `15`. -/
theorem unitaryTriadMod_smooth_and_dim :
    conjugateDualHT unitaryTriadMod.hodgeWeights = unitaryTriadMod.hodgeWeights ∧
      ringKrullDim (AdicCompletion
        (IsLocalRing.maximalIdeal (Localization.AtPrime
          (crystPointIdeal (fun _ : FramedCoord unitaryTriadMod.hodgeWeights ↦ (0 : ℚ)))))
        (Localization.AtPrime
          (crystPointIdeal (fun _ : FramedCoord unitaryTriadMod.hodgeWeights ↦ (0 : ℚ))))) = 15 ∧
      TauCeti.IsPureDimensional 15
        (PrimeSpectrum (Fin 2 → MvPolynomial (FramedCoord unitaryTriadMod.hodgeWeights) ℚ)) :=
  ⟨by
      unfold conjugateDualHT unitaryTriadMod
      exact funext <| forall_fin2 (funext <| forall_fin3 (by simp [Fin.rev]) (by simp [Fin.rev])
        (by simp [Fin.rev])) (funext <| forall_fin3 (by simp [Fin.rev]) (by simp [Fin.rev])
        (by simp [Fin.rev])),
    by simpa using ringKrullDim_completed_crystPointIdeal (L := ℚ) (by norm_num)
        isRegularHT_unitaryTriadMod (fun _ ↦ (0 : ℚ)),
    by simpa using isPureDimensional_crystComponents ℚ (by norm_num) 2 isRegularHT_unitaryTriadMod⟩
/-- Non-diagonal order-`3` cyclic permutation inertial representation
`Multiplicative (ZMod 3) →* GL_3(ℚ)`. -/
noncomputable def cycleInertialRep :
    Multiplicative (ZMod 3) →* Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp
    ⟨⟨fun g ↦ LinearMap.GeneralLinearGroup.ofLinearEquiv
      { toFun := fun v i ↦ v (i + (Multiplicative.toAdd g : Fin 3))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun v i ↦ v (i - (Multiplicative.toAdd g : Fin 3))
        left_inv := fun v ↦ funext fun i ↦ congrArg v (sub_add_cancel i _)
        right_inv := fun v ↦ funext fun i ↦ congrArg v (add_sub_cancel_right i _) },
      Units.ext (LinearMap.ext fun v ↦ funext fun i ↦ congrArg v (add_zero i))⟩,
      fun g₁ g₂ ↦ Units.ext (LinearMap.ext fun v ↦ funext fun i ↦
        congrArg v (add_assoc i (Multiplicative.toAdd g₁ : Fin 3)
          (Multiplicative.toAdd g₂ : Fin 3)).symm)⟩
/-- Ground producer 3: rank-`3`, cubic (`[K : ℚ_ℓ] = 3`) module with cyclic order-`3` inertia. -/
def cubicTriadMod : CrystPhiModule ℚ (Multiplicative (ZMod 3)) 3 3 where
  frobeniusMat := Matrix.of ![![3, 1, 0], ![0, 3, 1], ![1, 0, 3]]
  inertialMat g :=
    (Matrix.of ![![(0 : ℚ), 1, 0], ![0, 0, 1], ![1, 0, 0]]) ^ (Multiplicative.toAdd g).val
  hodgeWeights σ i :=
    if (σ : ℕ) = 0 then (if (i : ℕ) = 0 then -2 else if (i : ℕ) = 1 then 1 else 4)
    else if (σ : ℕ) = 1 then (if (i : ℕ) = 0 then -1 else if (i : ℕ) = 1 then 0 else 3)
    else (if (i : ℕ) = 0 then 0 else if (i : ℕ) = 1 then 2 else 5)
  flagFrame σ := if (σ : ℕ) = 0 then Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]
    else if (σ : ℕ) = 1 then Matrix.of ![![1, 0, 1], ![1, 1, 0], ![0, 1, 2]]
    else Matrix.of ![![2, 1, 0], ![0, 1, 1], ![1, 0, 1]]
/-- Strict regularity of `cubicTriadMod.hodgeWeights`. -/
theorem isRegularHT_cubicTriadMod : IsRegularHT cubicTriadMod.hodgeWeights :=
  isRegularHT_of_adj_three
    (forall_fin3 (by simp [cubicTriadMod]) (by simp [cubicTriadMod]) (by simp [cubicTriadMod]))
    (forall_fin3 (by simp [cubicTriadMod]) (by simp [cubicTriadMod]) (by simp [cubicTriadMod]))
/-- `cubicTriadMod` is admissible of type `cycleInertialRep` with chart Krull dimension `18`. -/
theorem isAdmissibleCryst_cubicTriadMod :
    IsAdmissibleCryst cycleInertialRep cubicTriadMod ∧
      ringKrullDim (MvPolynomial (FramedCoord cubicTriadMod.hodgeWeights) ℚ) = 18 := by
  refine ⟨⟨(show cubicTriadMod.frobeniusMat.det = 28 by norm_num [cubicTriadMod, det_fin_three]) ▸
      IsUnit.mk0 28 (by norm_num), ?_, ?_, forall_fin3
      ((show (cubicTriadMod.flagFrame 0).det = 1 by norm_num [cubicTriadMod, det_fin_three]) ▸
        isUnit_one)
      ((show (cubicTriadMod.flagFrame 1).det = 3 by norm_num [cubicTriadMod, det_fin_three]) ▸
        IsUnit.mk0 3 (by norm_num))
      ((show (cubicTriadMod.flagFrame 2).det = 3 by norm_num [cubicTriadMod, det_fin_three]) ▸
        IsUnit.mk0 3 (by norm_num))⟩, ?_⟩
  · have hA (i j : Fin 3) :
        (cycleInertialRep (Multiplicative.ofAdd 1) : Matrix (Fin 3) (Fin 3) ℚ) i j =
          (Pi.single j 1 : Fin 3 → ℚ) (i + 1) := by
      have h := (congrFun (Matrix.GeneralLinearGroup.toLin_apply
        (cycleInertialRep (Multiplicative.ofAdd 1)) (Pi.single j 1)) i).symm
      simp only [cycleInertialRep, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_ofClass, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply,
        Matrix.mulVecBilin_apply, Matrix.mulVec_single, MulOpposite.op_one, Pi.smul_apply,
        Matrix.col_apply, one_smul, MulEquiv.apply_symm_apply,
        LinearMap.GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk] at h
      exact h
    have h1 : Matrix.of ![![(0 : ℚ), 1, 0], ![0, 0, 1], ![1, 0, 0]] =
        (cycleInertialRep (Multiplicative.ofAdd 1) : Matrix (Fin 3) (Fin 3) ℚ) :=
      matThree_eq (by simp [hA]) (by simp [hA]) (by simp [hA]) (by simp [hA]) (by simp [hA])
        (by simp [hA]) (by simp [hA]) (by simp [hA]) (by simp [hA])
    intro g
    have hg : g = 1 ∨ g = Multiplicative.ofAdd 1 ∨ g = Multiplicative.ofAdd 2 := by
      fin_cases g
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hg with rfl | rfl | rfl
    · simp [cubicTriadMod]
    · simpa [cubicTriadMod, ZMod.val_one] using h1
    · have hm : Multiplicative.ofAdd (2 : ZMod 3) =
          Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 := rfl
      change _ ^ 2 = _
      rw [hm, map_mul, Units.val_mul, pow_two, h1]
  · intro g
    let C : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
    have hbase : cubicTriadMod.frobeniusMat * C = C * cubicTriadMod.frobeniusMat := by
      dsimp only [cubicTriadMod, C]
      exact matThree_mul_eq (forall_fin3 (forall_fin3 (by norm_num) (by norm_num) (by norm_num))
        (forall_fin3 (by norm_num) (by norm_num) (by norm_num))
        (forall_fin3 (by norm_num) (by norm_num) (by norm_num)))
    exact Commute.pow_right hbase (Multiplicative.toAdd g).val
  · rw [ringKrullDim_crystChart, localFlagDim_eq_of_isRegularHT (by norm_num)
      isRegularHT_cubicTriadMod]
    norm_num

end GroundProducers

/-! ### 6. Sharpness Counterexamples for Regularity, Monodromy, and Framing -/

section SharpnessBounds

/-- Irregular rank-`3`, quadratic colliding weights `(0, 0, 2)` and `(-1, 1, 1)`. -/
def collidingTriadHT : Fin 2 → Fin 3 → ℤ := fun σ i ↦
  if (σ : ℕ) = 0 then (if (i : ℕ) = 0 then 0 else if (i : ℕ) = 1 then 0 else 2)
  else (if (i : ℕ) = 0 then -1 else 1)
/-- `collidingTriadHT` is weakly increasing (`IsMonotoneHT`). -/
theorem isMonotoneHT_collidingTriadHT : IsMonotoneHT collidingTriadHT := by
  have hadj01 : ∀ σ : Fin 2, collidingTriadHT σ 0 ≤ collidingTriadHT σ 1 :=
    forall_fin2 (by simp [collidingTriadHT]) (by simp [collidingTriadHT])
  have hadj12 : ∀ σ : Fin 2, collidingTriadHT σ 1 ≤ collidingTriadHT σ 2 :=
    forall_fin2 (by simp [collidingTriadHT]) (by simp [collidingTriadHT])
  exact fun σ ↦ forall_fin3
    (forall_fin3 (fun _ ↦ le_rfl) (fun _ ↦ hadj01 σ) (fun _ ↦ le_trans (hadj01 σ) (hadj12 σ)))
    (forall_fin3 (fun h ↦ False.elim (not_lt_of_ge h (by norm_num))) (fun _ ↦ le_rfl)
      (fun _ ↦ hadj12 σ))
    (forall_fin3 (fun h ↦ False.elim (not_lt_of_ge h (by norm_num)))
      (fun h ↦ False.elim (not_lt_of_ge h (by norm_num))) (fun _ ↦ le_rfl))
/-- Sharpness theorem 1 (colliding weights): `collidingTriadHT` fails `IsRegularHT`, drops the
parabolic flag dimension from `6` to `4`, and drops the framed chart Krull dimension to `13`. -/
theorem sharpness_colliding_weights_drop_flagDim :
    ¬ IsRegularHT collidingTriadHT ∧ Module.finrank ℚ (resFlagSub ℚ collidingTriadHT) = 4 ∧
      ringKrullDim (MvPolynomial (FramedCoord collidingTriadHT) ℚ) = 13 := by
  have heq0 : jumpPairs collidingTriadHT 0 = {(0, 2), (1, 2)} := by
    unfold jumpPairs collidingTriadHT
    exact finset_fin3_prod_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
  have heq1 : jumpPairs collidingTriadHT 1 = {(0, 1), (0, 2)} := by
    unfold jumpPairs collidingTriadHT
    exact finset_fin3_prod_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
  have hflag : localFlagDim collidingTriadHT = 4 := by
    have h0 : (jumpPairs collidingTriadHT 0).card = 2 := heq0 ▸ by norm_num
    have h1 : (jumpPairs collidingTriadHT 1).card = 2 := heq1 ▸ by norm_num
    simp [localFlagDim, Fin.sum_univ_two, h0, h1]
  refine ⟨fun hreg ↦ by simpa [collidingTriadHT] using hreg 0 0 1 (by norm_num),
    by rw [finrank_resFlagSub, hflag], by
      rw [ringKrullDim_crystChart, hflag]
      norm_num⟩
/-- Sharpness theorem 2 (mixed regular/irregular product): formally smooth over `ℚ` yet fails
`TauCeti.IsPureDimensional n` for every `n : ℕ`. -/
theorem sharpness_mixed_weights_not_pureDim :
    Algebra.FormallySmooth ℚ
        (∀ b : Bool, MvPolynomial
          (FramedCoord (if b then unitaryTriadMod.hodgeWeights else collidingTriadHT)) ℚ) ∧
      ∀ n : ℕ, ¬ TauCeti.IsPureDimensional n
        (PrimeSpectrum (∀ b : Bool, MvPolynomial
          (FramedCoord (if b then unitaryTriadMod.hodgeWeights else collidingTriadHT)) ℚ)) := by
  let fam : Bool → Type := fun b ↦
    MvPolynomial (FramedCoord (if b then unitaryTriadMod.hodgeWeights else collidingTriadHT)) ℚ
  have hdom_fam : ∀ b : Bool, IsDomain (fam b) := fun b ↦ by
    cases b
    · exact inferInstanceAs (IsDomain (MvPolynomial (FramedCoord collidingTriadHT) ℚ))
    · exact inferInstanceAs (IsDomain (MvPolynomial (FramedCoord unitaryTriadMod.hodgeWeights) ℚ))
  refine ⟨(Algebra.FormallySmooth.pi_iff (R := ℚ) fam).mpr fun _ ↦ inferInstance, fun n hpure ↦ ?_⟩
  rw [TauCeti.isPureDimensional_primeSpectrum_iff] at hpure
  have htrue := hpure _ ((minimalPrimes_pi_domain fam _).mpr ⟨true, rfl⟩)
  have hfalse := hpure _ ((minimalPrimes_pi_domain fam _).mpr ⟨false, rfl⟩)
  let et := RingHom.quotientKerEquivOfSurjective (f := Pi.evalRingHom fam true)
    (fun a ↦ ⟨Pi.single true a, by simp⟩)
  let ef := RingHom.quotientKerEquivOfSurjective (f := Pi.evalRingHom fam false)
    (fun a ↦ ⟨Pi.single false a, by simp⟩)
  rw [ringKrullDim_eq_of_ringEquiv et] at htrue
  rw [ringKrullDim_eq_of_ringEquiv ef] at hfalse
  have hdim_t : ringKrullDim (fam true) = ((15 : ℕ) : WithBot ℕ∞) := by
    change ringKrullDim (MvPolynomial (FramedCoord unitaryTriadMod.hodgeWeights) ℚ) = (15 : ℕ)
    rw [ringKrullDim_crystChart, localFlagDim_eq_of_isRegularHT (by norm_num)
      isRegularHT_unitaryTriadMod]
  rw [hdim_t] at htrue
  change ringKrullDim (MvPolynomial (FramedCoord collidingTriadHT) ℚ) = (n : WithBot ℕ∞) at hfalse
  rw [sharpness_colliding_weights_drop_flagDim.2.2] at hfalse
  have hn15 : 15 = n := ENat.natCast_inj.mp (WithBot.coe_inj.mp htrue)
  have hn13 : 13 = n := ENat.natCast_inj.mp (WithBot.coe_inj.mp hfalse)
  omega
/-- Non-diagonal rank-`2` Steinberg Frobenius matrix `[[0, 1], [-2, 3]]` over `ℚ`. -/
def steinbergPhiMat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![-2, 3]]
/-- Non-diagonal rank-`2` Steinberg monodromy matrix `[[-1, 1], [-1, 1]]` over `ℚ`. -/
def steinbergNilMat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![-1, 1], ![-1, 1]]
/-- `(steinbergPhiMat, steinbergNilMat)` satisfies `IsSemistablePair (2 : ℚ)`. -/
theorem isSemistablePair_steinberg :
    IsSemistablePair (2 : ℚ) steinbergPhiMat steinbergNilMat :=
  ⟨by norm_num, by
     dsimp only [steinbergPhiMat, steinbergNilMat]
     exact matTwo_mul_eq (forall_fin2
       (forall_fin2 (by norm_num [mul_apply, Fin.sum_univ_two])
         (by norm_num [mul_apply, Fin.sum_univ_two]))
       (forall_fin2 (by norm_num [mul_apply, Fin.sum_univ_two])
         (by norm_num [mul_apply, Fin.sum_univ_two]))),
   sq steinbergNilMat ▸ matTwo_mul_eq (forall_fin2
     (forall_fin2 (by norm_num [steinbergNilMat]) (by norm_num [steinbergNilMat]))
     (forall_fin2 (by norm_num [steinbergNilMat]) (by norm_num [steinbergNilMat])))⟩
/-- Sharpness theorem 3 (`N ≠ 0` semistable vs. `N = 0` crystalline locus). -/
theorem sharpness_nonzero_monodromy_semistable :
    IsUnit steinbergPhiMat.det ∧ IsSemistablePair (2 : ℚ) steinbergPhiMat steinbergNilMat ∧
      steinbergNilMat ≠ 0 := by
  refine ⟨(show steinbergPhiMat.det = 2 by simp [steinbergPhiMat, Matrix.det_fin_two]) ▸
    IsUnit.mk0 2 (by norm_num), isSemistablePair_steinberg, fun hzero ↦ ?_⟩
  have hentry : steinbergNilMat 0 1 = 0 := by rw [hzero, Matrix.zero_apply]
  simp [steinbergNilMat] at hentry
/-- Ground producer 4: split conjugated rank-`2` module with non-scalar idempotent endomorphism. -/
def splitDyadicMod : CrystPhiModule ℚ ℤˣ 2 2 where
  frobeniusMat := Matrix.of ![![1, 1], ![-2, 4]]
  inertialMat u := if u = 1 then Matrix.of ![![1, 0], ![0, 1]] else Matrix.of ![![3, -2], ![4, -3]]
  hodgeWeights σ i :=
    if (σ : ℕ) = 0 then (if (i : ℕ) = 0 then -2 else 1) else (if (i : ℕ) = 0 then -1 else 3)
  flagFrame σ :=
    if (σ : ℕ) = 0 then Matrix.of ![![1, 1], ![1, 2]] else Matrix.of ![![2, 3], ![2, 6]]
/-- Sharpness theorem 4 (centralizer jump `dim H^0 ≥ 2` vs. invariant framed dimension `6`). -/
theorem sharpness_reducible_centralizer_jump :
    IsRegularHT splitDyadicMod.hodgeWeights ∧
      2 ≤ Module.finrank ℚ (crystAutSub splitDyadicMod) ∧
      Module.finrank ℚ
        (Matrix (Fin 2) (Fin 2) ℚ × resFlagSub ℚ splitDyadicMod.hodgeWeights) = 6 := by
  have hreg : IsRegularHT splitDyadicMod.hodgeWeights :=
    isRegularHT_of_adj_two (forall_fin2 (by simp [splitDyadicMod]) (by simp [splitDyadicMod]))
  let E : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, -1], ![2, -1]]
  have hE_mem : E ∈ crystAutSub splitDyadicMod := by
    refine ⟨by
        dsimp only [E, splitDyadicMod]
        exact matTwo_mul_eq (forall_fin2 (forall_fin2 (by norm_num) (by norm_num))
          (forall_fin2 (by norm_num) (by norm_num))), ?_, ?_⟩
    · intro u
      dsimp only [E, splitDyadicMod]
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact matTwo_mul_eq (forall_fin2 (forall_fin2 (by norm_num) (by norm_num))
          (forall_fin2 (by norm_num) (by norm_num)))
      · exact matTwo_mul_eq (forall_fin2 (forall_fin2 (by norm_num) (by norm_num))
          (forall_fin2 (by norm_num) (by norm_num)))
    · rintro σ r _ ⟨y, hy, rfl⟩
      refine ⟨![y 0, 0], forall_fin2 (fun hi ↦ hy 0 hi) (fun _ ↦ rfl), funext fun k ↦ ?_⟩
      fin_cases σ
      · fin_cases k
        · simp [E, splitDyadicMod, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
        · simp [E, splitDyadicMod, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
      · fin_cases k
        · simp [E, splitDyadicMod, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
        · simp [E, splitDyadicMod, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
  have h1_mem : (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ crystAutSub splitDyadicMod := by
    simpa using scalar_mem_crystAutSub splitDyadicMod 1
  have hind : LinearIndependent ℚ ![(⟨1, h1_mem⟩ : crystAutSub splitDyadicMod), ⟨E, hE_mem⟩] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval := congrArg Subtype.val hc
    rw [Fin.sum_univ_two] at hval
    have h00 := congrFun (congrFun hval 0) 0
    have h01 := congrFun (congrFun hval 0) 1
    simp [E] at h00 h01
    exact forall_fin2 (by linarith) (by linarith)
  exact ⟨hreg, by simpa using hind.fintype_card_le_finrank,
    by rw [finrank_framedTangent_of_isRegularHT ℚ (by norm_num) hreg]⟩
/-- Ground producer 5: singular-Frobenius rank-`2` module (`det φ = 0`). -/
def singularDyadicMod : CrystPhiModule ℚ ℤˣ 2 2 where
  frobeniusMat := Matrix.of ![![1, 2], ![2, 4]]
  inertialMat u := if u = 1 then Matrix.of ![![1, 0], ![0, 1]] else Matrix.of ![![0, 1], ![1, 0]]
  hodgeWeights σ i :=
    if (σ : ℕ) = 0 then (if (i : ℕ) = 0 then -1 else 1) else (if (i : ℕ) = 0 then 0 else 3)
  flagFrame σ :=
    if (σ : ℕ) = 0 then Matrix.of ![![1, 2], ![0, 1]] else Matrix.of ![![1, 0], ![2, 1]]
/-- Regularity and positive crystalline automorphism dimension of `singularDyadicMod`. -/
theorem isRegularHT_singularDyadicMod :
    IsRegularHT singularDyadicMod.hodgeWeights ∧
      1 ≤ Module.finrank ℚ (crystAutSub singularDyadicMod) :=
  ⟨isRegularHT_of_adj_two
    (forall_fin2 (by simp [singularDyadicMod]) (by simp [singularDyadicMod])),
    one_le_finrank_crystAutSub (by norm_num) singularDyadicMod⟩
/-- Sharpness theorem 5 (singular Frobenius obstruction to `IsAdmissibleCryst`). -/
theorem sharpness_singular_frobenius_not_admissible :
    IsRegularHT singularDyadicMod.hodgeWeights ∧
      ¬ IsAdmissibleCryst swapInertialRep singularDyadicMod := by
  refine ⟨isRegularHT_singularDyadicMod.1, fun hadm ↦ (not_isUnit_zero : ¬ IsUnit (0 : ℚ)) ?_⟩
  exact (show singularDyadicMod.frobeniusMat.det = 0 by
    norm_num [singularDyadicMod, Matrix.det_fin_two]) ▸ hadm.1

end SharpnessBounds

/-! ### 7. Cross-Module Breuil–Kisin Lattice and Potentially Crystalline Lifting Synthesis -/

section BreuilKisinCrystSynthesis

private theorem natCast_mul_eq_zero_mvPoly {L : Type*} [Field L] [CharZero L] {ι : Type*}
    (p : ℕ) [hp : NeZero p] (b : MvPolynomial ι L) (hb : (p : MvPolynomial ι L) * b = 0) :
    b = 0 := by
  have hp0 : (p : MvPolynomial ι L) ≠ 0 := fun h0 ↦
    hp.out (by simpa using congrArg (MvPolynomial.constantCoeff (R := L)) h0)
  exact (mul_eq_zero.mp hb).resolve_left hp0
private theorem natCast_mul_eq_zero_pi_mvPoly {L : Type*} [Field L] [CharZero L] {ι : Type*}
    {c : ℕ} (p : ℕ) [NeZero p] (b : Fin c → MvPolynomial ι L)
    (hb : (p : Fin c → MvPolynomial ι L) * b = 0) : b = 0 :=
  funext fun k ↦ natCast_mul_eq_zero_mvPoly p (b k) (by simpa using congrFun hb k)
/-- Cross-module synthesis (Kisin Prop. 1.6.4 and Thm. 3.3.4): over `[Field L] [CharZero L]`
with `1 ≤ d`, `NeZero p`, and `IsRegularHT v`, base change into `MvPolynomial (FramedCoord v) L`
has finite height iff it factors uniquely through `A ⧸ BreuilKisinModul.kisinIdeal p B`, whose
target completed stalks have Krull dimension `d * d + fK * (d * (d - 1) / 2)`. -/
theorem kisinQuotient_crystChart_synthesis {A L : Type*} [CommRing A] [Field L] [CharZero L]
    (p : ℕ) [NeZero p] {fK d : ℕ} (hd : 1 ≤ d) {v : Fin fK → Fin d → ℤ} (hv : IsRegularHT v)
    {B : BreuilKisinModul.BreuilKisinLattice A d} (hmon : B.eisenstein.Monic)
    (hdeg : 1 ≤ B.eisenstein.degree) (f : A →+* MvPolynomial (FramedCoord v) L)
    (x : FramedCoord v → L) :
    (BreuilKisinModul.IsFiniteHeight (BreuilKisinModul.baseChange f B) ↔
      ∃! g : (A ⧸ BreuilKisinModul.kisinIdeal p B) →+* MvPolynomial (FramedCoord v) L,
        g.comp (BreuilKisinModul.kisinQuotHom p B) = f) ∧
    ringKrullDim (AdicCompletion
      (IsLocalRing.maximalIdeal (Localization.AtPrime (crystPointIdeal x)))
      (Localization.AtPrime (crystPointIdeal x))) = (d * d + fK * (d * (d - 1) / 2) : ℕ) := by
  refine ⟨?_, ringKrullDim_completed_crystPointIdeal hd hv x⟩
  rw [BreuilKisinModul.kisinQuotient_universal p (natCast_mul_eq_zero_mvPoly p) f hmon hdeg]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg, fun g' hg' ↦
    BreuilKisinModul.kisinQuotient_factor_unique p B (hg'.trans hg.symm)⟩, fun ⟨g, hg, _⟩ ↦ ⟨g, hg⟩⟩
/-- Cross-module multi-component synthesis (Kisin Proposition 1.6.4 and Theorem 3.3.8): for
`1 ≤ c`, `1 ≤ d`, `NeZero p`, and `IsRegularHT v` over `[Field L] [CharZero L]`, finite-height
base change into `Fin c → MvPolynomial (FramedCoord v) L` holds iff `f` factors uniquely through
`A ⧸ BreuilKisinModul.kisinIdeal p B`, and the multi-component spectrum is pure-dimensional. -/
theorem kisinQuotient_crystComponents_synthesis {A L : Type*} [CommRing A] [Field L] [CharZero L]
    (p : ℕ) [NeZero p] {fK d c : ℕ} (hd : 1 ≤ d) (hc : 1 ≤ c) {v : Fin fK → Fin d → ℤ}
    (hv : IsRegularHT v) {B : BreuilKisinModul.BreuilKisinLattice A d}
    (hmon : B.eisenstein.Monic) (hdeg : 1 ≤ B.eisenstein.degree)
    (f : A →+* (Fin c → MvPolynomial (FramedCoord v) L)) :
    (BreuilKisinModul.IsFiniteHeight (BreuilKisinModul.baseChange f B) ↔
      ∃! g : (A ⧸ BreuilKisinModul.kisinIdeal p B) →+* (Fin c → MvPolynomial (FramedCoord v) L),
        g.comp (BreuilKisinModul.kisinQuotHom p B) = f) ∧
    TauCeti.IsPureDimensional (d * d + fK * (d * (d - 1) / 2))
      (PrimeSpectrum (Fin c → MvPolynomial (FramedCoord v) L)) := by
  have hnt : Nontrivial (Fin c → MvPolynomial (FramedCoord v) L) :=
    ⟨0, 1, fun h01 ↦ zero_ne_one (congrFun h01 ⟨0, hc⟩)⟩
  refine ⟨?_, isPureDimensional_crystComponents L hd c hv⟩
  rw [BreuilKisinModul.kisinQuotient_universal p (natCast_mul_eq_zero_pi_mvPoly p) f hmon hdeg]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg, fun g' hg' ↦
    BreuilKisinModul.kisinQuotient_factor_unique p B (hg'.trans hg.symm)⟩, fun ⟨g, hg, _⟩ ↦ ⟨g, hg⟩⟩
/-- Ground cross-module synthesis coupling Kisin's integral rank-`3` framed lifting `liftRankThree`
(`shearRankThree` at `p = 5`) with the Kisin–Taylor `U(3)` crystalline module `unitaryTriadMod`. -/
theorem liftRankThree_unitaryTriad_synthesis :
    BreuilKisinModul.IsHeightLift BreuilKisinModul.liftRankThree ∧
      (∃! g : (ℤ ⧸ BreuilKisinModul.kisinIdeal 5 BreuilKisinModul.shearRankThree) →+*
          MvPolynomial (FramedCoord unitaryTriadMod.hodgeWeights) ℚ,
        g.comp (BreuilKisinModul.kisinQuotHom 5 BreuilKisinModul.shearRankThree) =
          Int.castRingHom (MvPolynomial (FramedCoord unitaryTriadMod.hodgeWeights) ℚ)) ∧
      ringKrullDim (AdicCompletion
        (IsLocalRing.maximalIdeal (Localization.AtPrime
          (crystPointIdeal (fun _ : FramedCoord unitaryTriadMod.hodgeWeights ↦ (0 : ℚ)))))
        (Localization.AtPrime
          (crystPointIdeal (fun _ : FramedCoord unitaryTriadMod.hodgeWeights ↦ (0 : ℚ))))) =
        15 := by
  have heis := BreuilKisinModul.shearRankThree_entries.1
  have hmon : BreuilKisinModul.shearRankThree.eisenstein.Monic :=
    heis ▸ BreuilKisinModul.pureEisenstein_monic (by norm_num) (5 : ℤ)
  have hdeg : 1 ≤ BreuilKisinModul.shearRankThree.eisenstein.degree := by
    rw [heis, BreuilKisinModul.pureEisenstein_degree (by norm_num) (5 : ℤ)]
    norm_num
  have hsynth := kisinQuotient_crystChart_synthesis 5 (by norm_num) isRegularHT_unitaryTriadMod
    hmon hdeg (Int.castRingHom (MvPolynomial (FramedCoord unitaryTriadMod.hodgeWeights) ℚ))
    (fun _ ↦ (0 : ℚ))
  exact ⟨BreuilKisinModul.liftRankThree_heightLift,
    hsynth.1.mp (BreuilKisinModul.isFiniteHeight_baseChange _ hmon
      BreuilKisinModul.shearRankThree_finiteHeight), by simpa using hsynth.2⟩

end BreuilKisinCrystSynthesis

end NumberTheory.GaloisDeformation.PotentCrystEquid
