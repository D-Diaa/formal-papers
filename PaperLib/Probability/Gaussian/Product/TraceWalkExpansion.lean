module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Multivariate Power Series and Closed-Walk Trace Expansions

This module develops extended-real multivariate power series identities (exponential expansion,
Cauchy product with isolated zero-degree cross term, and uniqueness of coefficients on positive
cubes `[0, r)^ι`) together with closed-walk trace expansions for
`((A * diagonal t) ^ (m + 1)).trace`, the spectral logarithm-trace series for
`-log det (1 - A * diagonal t)`, and the crossing-walk partition decomposition across
complementary index subsets `I` and `Iᶜ`.

## Main declarations

- `PaperLib.ProbabilityTheory.ofReal_exp_eq_tsum` and
  `PaperLib.ProbabilityTheory.ofReal_exp_sum_eq_tsum_pi`: unconditional `ℝ≥0∞` power-series
  expansions of `ENNReal.ofReal (Real.exp x)` and `ENNReal.ofReal (Real.exp (∑ i, y i))` over
  multi-indices `ι → ℕ`.
- `PaperLib.ProbabilityTheory.tsum_mul_tsum_pi_ennreal_eq_add`: Cauchy product of two multi-index
  power series in `ℝ≥0∞`, isolating the `(p, 0)` term from nonzero second multi-indices.
- `PaperLib.ProbabilityTheory.eq_of_tsum_prod_pow_eq_ennreal`: coefficient uniqueness for
  multivariate `ℝ≥0∞` power series agreeing and finite on `[0, r)^ι` (`r > 0`).
- `PaperLib.ProbabilityTheory.trace_pow_mul_diagonal_eq_sum_walks`: entrywise closed-walk expansion
  of `((A * Matrix.diagonal t) ^ (m + 1)).trace`.
- `PaperLib.ProbabilityTheory.det_one_sub_mul_diagonal_pos_and_neg_log_eq_tsum`: positivity of
  `det (1 - A * Matrix.diagonal t)` and spectral power-series expansion of
  `-Real.log (1 - A * Matrix.diagonal t).det` for positive-semidefinite `A` and `t ≥ 0` with
  `(A * Matrix.diagonal t).trace < 1`.
- `PaperLib.ProbabilityTheory.walkMultiplicity`, `PaperLib.ProbabilityTheory.crossingWalkCoeff`,
  `PaperLib.ProbabilityTheory.crossingWalkCoeff_nonneg`,
  `PaperLib.ProbabilityTheory.crossingWalkCoeff_eq_zero_of_sum_ne`, and
  `PaperLib.ProbabilityTheory.trace_pow_div_eq_add_crossingWalkCoeff`: vertex multiplicity vector
  of a closed walk, crossing-walk coefficients across a partition `(I, Iᶜ)`, nonnegativity and
  degree-support properties, and the decomposition of
  `((A * Matrix.diagonal t) ^ (m + 1)).trace / (m + 1)` into `I`-walks, `Iᶜ`-walks, and crossing
  walks.
-/

public section

noncomputable section

open Set Filter
open scoped ENNReal Matrix NNReal Nat Topology

namespace PaperLib.ProbabilityTheory

/-! ### Multivariate Extended-Real Power Series -/

section PowerSeriesHelpers

/-- `ENNReal.ofReal (Real.exp x)` expands unconditionally as `∑' m : ℕ, ENNReal.ofReal (x ^ m / m!)`
for every `x ≥ 0`. -/
theorem ofReal_exp_eq_tsum {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (Real.exp x) = ∑' m : ℕ, ENNReal.ofReal (x ^ m / (m ! : ℝ)) := by
  have hsum : HasSum (fun m : ℕ ↦ x ^ m / (m ! : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  rw [← hsum.tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum.summable

/-- Equivalence `(Σ m : ℕ, {n : ι → ℕ // ∑ i, n i = m}) ≃ (ι → ℕ)` grouping multi-indices by
total degree. -/
private def sigmaTotalDegEquiv (ι : Type*) [Fintype ι] :
    (Σ m : ℕ, {n : ι → ℕ // ∑ i, n i = m}) ≃ (ι → ℕ) where
  toFun p := p.2.1
  invFun n := ⟨∑ i, n i, ⟨n, rfl⟩⟩
  left_inv := fun ⟨_, _, h⟩ ↦ by subst h; rfl
  right_inv _ := rfl

/-- Multinomial expansion of `(∑ i, y i) ^ m / m!` as a sum over multi-indices of total degree `m`
in `ℝ`. -/
private lemma sum_pow_div_factorial_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (m : ℕ) :
    (∑ i : ι, y i) ^ m / (m ! : ℝ) =
      ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset ι) m, ∏ i : ι, (y i ^ n i / ((n i)! : ℝ)) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_div]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hsum_n : ∑ i : ι, n i = m := (Finset.mem_piAntidiag.mp hn).1
  have hspec : (∏ i : ι, ((n i)! : ℝ)) * (Nat.multinomial Finset.univ n : ℝ) = (m ! : ℝ) := by
    exact_mod_cast (Nat.multinomial_spec Finset.univ n).trans (by rw [hsum_n])
  have hprod_ne : (∏ i : ι, ((n i)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Finset.prod_div_distrib, div_eq_div_iff hm_ne hprod_ne]
  calc
    ↑(Nat.multinomial Finset.univ n) * (∏ x, y x ^ n x) * (∏ i, ((n i)! : ℝ))
        = (∏ x, y x ^ n x) * ((∏ i, ((n i)! : ℝ)) * ↑(Nat.multinomial Finset.univ n)) := by ring
    _ = (∏ i, y i ^ n i) * ↑m ! := by rw [hspec]

/-- Exponential of a finite nonnegative sum expands in `ℝ≥0∞` over all multi-indices `ι → ℕ`. -/
theorem ofReal_exp_sum_eq_tsum_pi {ι : Type*} [Fintype ι]
    {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) :
    ENNReal.ofReal (Real.exp (∑ i : ι, y i)) =
      ∑' n : ι → ℕ, ENNReal.ofReal (∏ i : ι, (y i ^ n i / ((n i)! : ℝ))) := by
  classical
  have hsum_nonneg : 0 ≤ ∑ i : ι, y i := Finset.sum_nonneg fun i _ ↦ hy i
  rw [ofReal_exp_eq_tsum hsum_nonneg]
  have hterm (m : ℕ) :
      ENNReal.ofReal ((∑ i : ι, y i) ^ m / (m ! : ℝ)) =
        ∑' n : {n : ι → ℕ // ∑ i, n i = m},
          ENNReal.ofReal (∏ i : ι, (y i ^ n.1 i / ((n.1 i)! : ℝ))) := by
    let e : {n : ι → ℕ // ∑ i, n i = m} ≃ Finset.piAntidiag (Finset.univ : Finset ι) m :=
      { toFun := fun ⟨n, hn⟩ ↦ ⟨n, Finset.mem_piAntidiag.mpr ⟨hn, fun _ _ ↦ Finset.mem_univ _⟩⟩
        invFun := fun ⟨n, hn⟩ ↦ ⟨n, (Finset.mem_piAntidiag.mp hn).1⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [sum_pow_div_factorial_eq_sum, ENNReal.ofReal_sum_of_nonneg]
    · rw [← Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset ι) m),
        ← tsum_fintype (L := .unconditional _)]
      exact (Equiv.tsum_eq e fun q ↦ ENNReal.ofReal (∏ i, y i ^ q.1 i / ((q.1 i)! : ℝ))).symm
    · intro n _
      exact Finset.prod_nonneg fun i _ ↦ div_nonneg (pow_nonneg (hy i) _) (Nat.cast_nonneg _)
  simp_rw [hterm]
  rw [← tsum_sigma (fun (m : ℕ) (n : {n : ι → ℕ // ∑ i, n i = m}) ↦
      ENNReal.ofReal (∏ i : ι, (y i ^ n.1 i / ((n.1 i)! : ℝ))))]
  exact Equiv.tsum_eq (sigmaTotalDegEquiv ι)
    (fun n : ι → ℕ ↦ ENNReal.ofReal (∏ i : ι, (y i ^ n i / ((n i)! : ℝ))))

/-- Cauchy product of two multi-index power series in `ℝ≥0∞`, isolating the `(p, 0)` term. -/
theorem tsum_mul_tsum_pi_ennreal_eq_add {ι : Type*} [Fintype ι]
    (a b : (ι → ℕ) → ℝ≥0∞) (u : ι → ℝ≥0∞) :
    (∑' n : ι → ℕ, a n * ∏ i, u i ^ n i) * (∑' m : ι → ℕ, b m * ∏ i, u i ^ m i) =
      ∑' p : ι → ℕ,
        (a p * b 0 +
          ∑' kl : {kl : (ι → ℕ) × (ι → ℕ) // kl.1 + kl.2 = p ∧ kl.2 ≠ 0},
            a kl.1.1 * b kl.1.2) *
          ∏ i, u i ^ p i := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← tsum_prod]
  let e : (Σ p : ι → ℕ, {kl : (ι → ℕ) × (ι → ℕ) // kl.1 + kl.2 = p}) ≃
      (ι → ℕ) × (ι → ℕ) :=
    { toFun := fun q ↦ q.2.1
      invFun := fun kl ↦ ⟨kl.1 + kl.2, ⟨kl, rfl⟩⟩
      left_inv := fun ⟨p, ⟨kl, hkl⟩⟩ ↦ by subst hkl; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Equiv.tsum_eq e, tsum_sigma']
  refine tsum_congr fun p ↦ ?_
  have hterm_eq (kl : {kl : (ι → ℕ) × (ι → ℕ) // kl.1 + kl.2 = p}) :
      (a (e ⟨p, kl⟩).1 * ∏ i, u i ^ (e ⟨p, kl⟩).1 i) *
        (b (e ⟨p, kl⟩).2 * ∏ i, u i ^ (e ⟨p, kl⟩).2 i) =
        (a kl.1.1 * b kl.1.2) * ∏ i, u i ^ p i := by
    have hpow : (∏ i, u i ^ kl.1.1 i) * (∏ i, u i ^ kl.1.2 i) = ∏ i, u i ^ p i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_add, ← Pi.add_apply, kl.2]
    dsimp [e]
    calc
      a kl.1.1 * (∏ i, u i ^ kl.1.1 i) * (b kl.1.2 * ∏ i, u i ^ kl.1.2 i)
          = (a kl.1.1 * b kl.1.2) * ((∏ i, u i ^ kl.1.1 i) * ∏ i, u i ^ kl.1.2 i) := by ring
      _ = (a kl.1.1 * b kl.1.2) * ∏ i, u i ^ p i := by rw [hpow]
  simp_rw [hterm_eq, ENNReal.tsum_mul_right]
  congr 1
  classical
  let kl₀ : {kl : (ι → ℕ) × (ι → ℕ) // kl.1 + kl.2 = p} := ⟨(p, 0), add_zero p⟩
  let e_compl : {x : {kl : (ι → ℕ) × (ι → ℕ) // kl.1 + kl.2 = p} | x ≠ kl₀} ≃
      {kl : (ι → ℕ) × (ι → ℕ) // kl.1 + kl.2 = p ∧ kl.2 ≠ 0} :=
    { toFun := fun ⟨⟨kl, hsum⟩, hne⟩ ↦
        ⟨kl, hsum, fun h2 ↦ hne <| Subtype.ext <| Prod.ext (by simpa [h2] using hsum) h2⟩
      invFun := fun ⟨kl, hsum, h2⟩ ↦
        ⟨⟨kl, hsum⟩, fun heq ↦ h2 (congrArg (fun q ↦ q.1.2) heq)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [tsum_eq_add_tsum_ite (f := fun q :
    {kl : (ι → ℕ) × (ι → ℕ) // kl.1 + kl.2 = p} ↦ a q.1.1 * b q.1.2) kl₀]
  congr 1
  rw [← Equiv.tsum_eq e_compl (fun r ↦ a r.1.1 * b r.1.2)]
  have hsub := tsum_subtype (s := {x : {kl : (ι → ℕ) × (ι → ℕ) // kl.1 + kl.2 = p} | x ≠ kl₀})
    (fun x ↦ a x.1.1 * b x.1.2)
  symm
  refine (tsum_congr fun c ↦ (rfl : a (e_compl c).1.1 * b (e_compl c).1.2 =
    a c.1.1.1 * b c.1.1.2)).trans (hsub.trans ?_)
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x = kl₀ <;> simp [Set.indicator, hx]

/-- One-dimensional `ℝ≥0∞` power series uniqueness on `[0, r)` (`r > 0`) when the common sum is
finite on `[0, r)`. -/
private lemma eq_of_tsum_pow_eq_ennreal_oneDim {a b : ℕ → ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (heq : ∀ t : ℝ, 0 ≤ t → t < r →
      ∑' k : ℕ, a k * ENNReal.ofReal (t ^ k) = ∑' k : ℕ, b k * ENNReal.ofReal (t ^ k))
    (hfin : ∀ t : ℝ, 0 ≤ t → t < r → ∑' k : ℕ, a k * ENNReal.ofReal (t ^ k) < ⊤) :
    ∀ k : ℕ, a k = b k := by
  let r₀ : ℝ := r / 2
  have hr₀_pos : 0 < r₀ := half_pos hr
  have hr₀_lt : r₀ < r := half_lt_self hr
  have ha_fin_r₀ : ∑' k : ℕ, a k * ENNReal.ofReal (r₀ ^ k) ≠ ⊤ :=
    (hfin r₀ hr₀_pos.le hr₀_lt).ne
  have hb_fin_r₀ : ∑' k : ℕ, b k * ENNReal.ofReal (r₀ ^ k) ≠ ⊤ := by
    rw [← heq r₀ hr₀_pos.le hr₀_lt]
    exact ha_fin_r₀
  have ha_ne_top (k : ℕ) : a k ≠ ⊤ := by
    have hk : a k * ENNReal.ofReal (r₀ ^ k) ≠ ⊤ := ne_top_of_tsum_ne_top ha_fin_r₀ k
    intro htop
    have hrpow : ENNReal.ofReal (r₀ ^ k) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos hr₀_pos k)).ne'
    rw [htop, ENNReal.top_mul hrpow] at hk
    exact hk rfl
  have hb_ne_top (k : ℕ) : b k ≠ ⊤ := by
    have hk : b k * ENNReal.ofReal (r₀ ^ k) ≠ ⊤ := ne_top_of_tsum_ne_top hb_fin_r₀ k
    intro htop
    have hrpow : ENNReal.ofReal (r₀ ^ k) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos hr₀_pos k)).ne'
    rw [htop, ENNReal.top_mul hrpow] at hk
    exact hk rfl
  have ha_sum_r₀ : Summable (fun k : ℕ ↦ (a k).toReal * r₀ ^ k) := by
    have hnn : Summable (fun k : ℕ ↦ ((a k * ENNReal.ofReal (r₀ ^ k)).toNNReal : ℝ)) :=
      NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top ha_fin_r₀)
    refine hnn.congr fun k ↦ ?_
    change ((a k * ENNReal.ofReal (r₀ ^ k)).toReal) = (a k).toReal * r₀ ^ k
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr₀_pos.le k)]
  have hb_sum_r₀ : Summable (fun k : ℕ ↦ (b k).toReal * r₀ ^ k) := by
    have hnn : Summable (fun k : ℕ ↦ ((b k * ENNReal.ofReal (r₀ ^ k)).toNNReal : ℝ)) :=
      NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hb_fin_r₀)
    refine hnn.congr fun k ↦ ?_
    change ((b k * ENNReal.ofReal (r₀ ^ k)).toReal) = (b k).toReal * r₀ ^ k
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr₀_pos.le k)]
  suffices hreal : ∀ m : ℕ,
      (∀ t : ℝ, 0 ≤ t → t ≤ r₀ →
        ∑' k : ℕ, (a (m + k)).toReal * t ^ k = ∑' k : ℕ, (b (m + k)).toReal * t ^ k) →
      ∀ k : ℕ, (a (m + k)).toReal = (b (m + k)).toReal by
    have hbase : ∀ t : ℝ, 0 ≤ t → t ≤ r₀ →
        ∑' k : ℕ, (a (0 + k)).toReal * t ^ k = ∑' k : ℕ, (b (0 + k)).toReal * t ^ k := by
      intro t ht₀ htr₀
      have hlt : t < r := htr₀.trans_lt hr₀_lt
      have heq_t := congrArg ENNReal.toReal (heq t ht₀ hlt)
      have ha_t : ∑' k : ℕ, a k * ENNReal.ofReal (t ^ k) ≠ ⊤ := (hfin t ht₀ hlt).ne
      have hb_t : ∑' k : ℕ, b k * ENNReal.ofReal (t ^ k) ≠ ⊤ := by
        rw [← heq t ht₀ hlt]; exact ha_t
      rw [ENNReal.tsum_toReal_eq (fun k ↦ ne_top_of_tsum_ne_top ha_t k),
        ENNReal.tsum_toReal_eq (fun k ↦ ne_top_of_tsum_ne_top hb_t k)] at heq_t
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht₀ _)] using heq_t
    intro k
    have hk := hreal 0 hbase k
    simp only [zero_add] at hk
    exact (ENNReal.toReal_eq_toReal_iff' (ha_ne_top k) (hb_ne_top k)).mp hk
  intro m hm_eq k
  induction k generalizing m with
  | zero =>
    have h0 := hm_eq 0 le_rfl hr₀_pos.le
    have htsum_zero (f : ℕ → ℝ) : (∑' j : ℕ, f j * (0 : ℝ) ^ j) = f 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro j hj; simp [zero_pow hj]
    simpa [htsum_zero] using h0
  | succ k ih =>
    have h0 : (a m).toReal = (b m).toReal := by
      have h := hm_eq 0 le_rfl hr₀_pos.le
      have htsum_zero (f : ℕ → ℝ) : (∑' j : ℕ, f j * (0 : ℝ) ^ j) = f 0 := by
        rw [tsum_eq_single 0]
        · simp
        · intro j hj; simp [zero_pow hj]
      simpa [htsum_zero] using h
    have hm_succ : ∀ t : ℝ, 0 ≤ t → t ≤ r₀ →
        ∑' j : ℕ, (a (m + 1 + j)).toReal * t ^ j =
          ∑' j : ℕ, (b (m + 1 + j)).toReal * t ^ j := by
      have hpos_eq : ∀ t : ℝ, 0 < t → t ≤ r₀ →
          ∑' j : ℕ, (a (m + 1 + j)).toReal * t ^ j =
            ∑' j : ℕ, (b (m + 1 + j)).toReal * t ^ j := by
        intro t ht_pos htr₀
        have ha_summ : Summable (fun j : ℕ ↦ (a (m + j)).toReal * t ^ j) := by
          have hshift : Summable (fun j : ℕ ↦ (a (m + j)).toReal * r₀ ^ (m + j)) :=
            ha_sum_r₀.comp_injective (add_right_injective m)
          have hscale : Summable (fun j : ℕ ↦ (r₀ ^ m)⁻¹ * ((a (m + j)).toReal * r₀ ^ (m + j))) :=
            hshift.mul_left (r₀ ^ m)⁻¹
          refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) hscale
          calc
            (a (m + j)).toReal * t ^ j
                ≤ (a (m + j)).toReal * r₀ ^ j :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le htr₀ j)
                    ENNReal.toReal_nonneg
            _ = (r₀ ^ m)⁻¹ * ((a (m + j)).toReal * r₀ ^ (m + j)) := by
                  rw [pow_add]
                  have hr₀m : r₀ ^ m ≠ 0 := pow_ne_zero m hr₀_pos.ne'
                  field_simp
        have hb_summ : Summable (fun j : ℕ ↦ (b (m + j)).toReal * t ^ j) := by
          have hshift : Summable (fun j : ℕ ↦ (b (m + j)).toReal * r₀ ^ (m + j)) :=
            hb_sum_r₀.comp_injective (add_right_injective m)
          have hscale : Summable (fun j : ℕ ↦ (r₀ ^ m)⁻¹ * ((b (m + j)).toReal * r₀ ^ (m + j))) :=
            hshift.mul_left (r₀ ^ m)⁻¹
          refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) hscale
          calc
            (b (m + j)).toReal * t ^ j
                ≤ (b (m + j)).toReal * r₀ ^ j :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le htr₀ j)
                    ENNReal.toReal_nonneg
            _ = (r₀ ^ m)⁻¹ * ((b (m + j)).toReal * r₀ ^ (m + j)) := by
                  rw [pow_add]
                  have hr₀m : r₀ ^ m ≠ 0 := pow_ne_zero m hr₀_pos.ne'
                  field_simp
        have hsplit_a := ha_summ.tsum_eq_zero_add
        have hsplit_b := hb_summ.tsum_eq_zero_add
        have heq_t := hm_eq t ht_pos.le htr₀
        rw [hsplit_a, hsplit_b] at heq_t
        simp only [add_zero, pow_zero, mul_one, h0, add_right_inj] at heq_t
        have hfactor (c : ℕ → ℝ) :
            (∑' j : ℕ, c (m + (j + 1)) * t ^ (j + 1)) =
              t * ∑' j : ℕ, c (m + 1 + j) * t ^ j := by
          rw [← tsum_mul_left]
          refine tsum_congr fun j ↦ ?_
          have hidx : m + (j + 1) = m + 1 + j := by omega
          rw [hidx, pow_succ]
          ring
        rw [hfactor (fun n ↦ (a n).toReal), hfactor (fun n ↦ (b n).toReal)] at heq_t
        exact mul_left_cancel₀ ht_pos.ne' heq_t
      intro t ht₀ htr₀
      rcases ht₀.eq_or_lt with rfl | ht_pos
      · have ha_bound : Summable (fun j : ℕ ↦ (a (m + 1 + j)).toReal * r₀ ^ j) := by
          have hshift : Summable (fun j : ℕ ↦ (a (m + 1 + j)).toReal * r₀ ^ (m + 1 + j)) :=
            ha_sum_r₀.comp_injective (add_right_injective (m + 1))
          refine (hshift.mul_left (r₀ ^ (m + 1))⁻¹).congr fun j ↦ ?_
          have hr₀m : r₀ ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hr₀_pos.ne'
          calc
            (r₀ ^ (m + 1))⁻¹ * ((a (m + 1 + j)).toReal * r₀ ^ (m + 1 + j))
                = ((r₀ ^ (m + 1))⁻¹ * r₀ ^ (m + 1)) * ((a (m + 1 + j)).toReal * r₀ ^ j) := by
                  rw [pow_add]; ring
            _ = (a (m + 1 + j)).toReal * r₀ ^ j := by rw [inv_mul_cancel₀ hr₀m, one_mul]
        have hb_bound : Summable (fun j : ℕ ↦ (b (m + 1 + j)).toReal * r₀ ^ j) := by
          have hshift : Summable (fun j : ℕ ↦ (b (m + 1 + j)).toReal * r₀ ^ (m + 1 + j)) :=
            hb_sum_r₀.comp_injective (add_right_injective (m + 1))
          refine (hshift.mul_left (r₀ ^ (m + 1))⁻¹).congr fun j ↦ ?_
          have hr₀m : r₀ ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hr₀_pos.ne'
          calc
            (r₀ ^ (m + 1))⁻¹ * ((b (m + 1 + j)).toReal * r₀ ^ (m + 1 + j))
                = ((r₀ ^ (m + 1))⁻¹ * r₀ ^ (m + 1)) * ((b (m + 1 + j)).toReal * r₀ ^ j) := by
                  rw [pow_add]; ring
            _ = (b (m + 1 + j)).toReal * r₀ ^ j := by rw [inv_mul_cancel₀ hr₀m, one_mul]
        have htend_a : Tendsto (fun u : ℝ ↦ ∑' j : ℕ, (a (m + 1 + j)).toReal * u ^ j)
            (𝓝[>] 0) (𝓝 (∑' j : ℕ, (a (m + 1 + j)).toReal * (0 : ℝ) ^ j)) := by
          refine tendsto_tsum_of_dominated_convergence ha_bound (fun j ↦ ?_) ?_
          · exact tendsto_nhdsWithin_of_tendsto_nhds
              ((continuous_const.mul (continuous_pow j)).tendsto 0)
          · filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with u hu j
            rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hu.1.le j))]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1.le hu.2.le j)
              ENNReal.toReal_nonneg
        have htend_b : Tendsto (fun u : ℝ ↦ ∑' j : ℕ, (b (m + 1 + j)).toReal * u ^ j)
            (𝓝[>] 0) (𝓝 (∑' j : ℕ, (b (m + 1 + j)).toReal * (0 : ℝ) ^ j)) := by
          refine tendsto_tsum_of_dominated_convergence hb_bound (fun j ↦ ?_) ?_
          · exact tendsto_nhdsWithin_of_tendsto_nhds
              ((continuous_const.mul (continuous_pow j)).tendsto 0)
          · filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with u hu j
            rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hu.1.le j))]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1.le hu.2.le j)
              ENNReal.toReal_nonneg
        have hev : (fun u : ℝ ↦ ∑' j : ℕ, (a (m + 1 + j)).toReal * u ^ j) =ᶠ[𝓝[>] 0]
            (fun u : ℝ ↦ ∑' j : ℕ, (b (m + 1 + j)).toReal * u ^ j) := by
          filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with u hu
          exact hpos_eq u hu.1 hu.2.le
        exact tendsto_nhds_unique (htend_a.congr' hev) htend_b
      · exact hpos_eq t ht_pos htr₀
    have hres := ih (m + 1) hm_succ
    have hidx : m + 1 + k = m + (k + 1) := by omega
    rwa [← hidx]

/-- Multi-variable `ℝ≥0∞` power series coefficient uniqueness on `[0, r)^ι` (`r > 0`) when the
series takes finite values on `[0, r)^ι`. -/
theorem eq_of_tsum_prod_pow_eq_ennreal {ι : Type*} [Fintype ι]
    {a b : (ι → ℕ) → ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (heq : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) → (∀ i, t i < r) →
      (∑' n : ι → ℕ, a n * ENNReal.ofReal (∏ i, t i ^ n i)) =
        ∑' n : ι → ℕ, b n * ENNReal.ofReal (∏ i, t i ^ n i))
    (hfin : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) → (∀ i, t i < r) →
      ∑' n : ι → ℕ, a n * ENNReal.ofReal (∏ i, t i ^ n i) < ⊤) :
    ∀ n : ι → ℕ, a n = b n := by
  have hfin_dim : ∀ d : ℕ, ∀ {a' b' : (Fin d → ℕ) → ℝ≥0∞},
      (∀ t : Fin d → ℝ, (∀ i, 0 ≤ t i) → (∀ i, t i < r) →
        (∑' n : Fin d → ℕ, a' n * ENNReal.ofReal (∏ i, t i ^ n i)) =
          ∑' n : Fin d → ℕ, b' n * ENNReal.ofReal (∏ i, t i ^ n i)) →
      (∀ t : Fin d → ℝ, (∀ i, 0 ≤ t i) → (∀ i, t i < r) →
        ∑' n : Fin d → ℕ, a' n * ENNReal.ofReal (∏ i, t i ^ n i) < ⊤) →
      ∀ n : Fin d → ℕ, a' n = b' n := by
    intro d
    induction d with
    | zero =>
      intro a' b' heq' _ n
      have huniq (m : Fin 0 → ℕ) : m = n := funext fun i ↦ Fin.elim0 i
      have h0 := heq' (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      rw [tsum_eq_single n (fun m hm ↦ absurd (huniq m) hm),
        tsum_eq_single n (fun m hm ↦ absurd (huniq m) hm)] at h0
      simpa using h0
    | succ d ih =>
      intro a' b' heq' hfin' n
      let splitEquiv : ℕ × (Fin d → ℕ) ≃ (Fin (d + 1) → ℕ) :=
        { toFun := fun ⟨k, m⟩ ↦ Fin.cons k m
          invFun := fun p ↦ ⟨p 0, Fin.tail p⟩
          left_inv := fun ⟨k, m⟩ ↦ by simp
          right_inv := fun p ↦ Fin.cons_self_tail p }
      have hprod_split (t₀ : ℝ) (t' : Fin d → ℝ) (ht₀ : 0 ≤ t₀)
          (k : ℕ) (m : Fin d → ℕ) :
          ENNReal.ofReal (∏ i : Fin (d + 1), (Fin.cons t₀ t' : Fin (d + 1) → ℝ) i ^
              splitEquiv (k, m) i) =
            ENNReal.ofReal (t₀ ^ k) * ENNReal.ofReal (∏ j : Fin d, t' j ^ m j) := by
        rw [Fin.prod_univ_succ]
        simp only [splitEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
        exact ENNReal.ofReal_mul (pow_nonneg ht₀ k)
      have hrew (c' : (Fin (d + 1) → ℕ) → ℝ≥0∞) (t₀ : ℝ) (t' : Fin d → ℝ) (ht₀ : 0 ≤ t₀) :
          (∑' p : Fin (d + 1) → ℕ,
            c' p * ENNReal.ofReal (∏ i : Fin (d + 1), (Fin.cons t₀ t' : Fin (d + 1) → ℝ) i ^ p i)) =
            ∑' l : ℕ,
              (∑' m : Fin d → ℕ,
                c' (splitEquiv (l, m)) * ENNReal.ofReal (∏ j : Fin d, t' j ^ m j)) *
                ENNReal.ofReal (t₀ ^ l) := by
        rw [← Equiv.tsum_eq splitEquiv, tsum_prod']
        refine tsum_congr fun l ↦ ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun m ↦ ?_
        rw [hprod_split t₀ t' ht₀ l m]
        ring
      have hslice_eq (t' : Fin d → ℝ) (ht'₀ : ∀ j, 0 ≤ t' j) (ht'r : ∀ j, t' j < r) (k : ℕ) :
          (∑' m : Fin d → ℕ, a' (splitEquiv (k, m)) * ENNReal.ofReal (∏ j : Fin d, t' j ^ m j)) =
            ∑' m : Fin d → ℕ,
              b' (splitEquiv (k, m)) * ENNReal.ofReal (∏ j : Fin d, t' j ^ m j) := by
        exact eq_of_tsum_pow_eq_ennreal_oneDim
          (a := fun l ↦ ∑' m : Fin d → ℕ,
            a' (splitEquiv (l, m)) * ENNReal.ofReal (∏ j : Fin d, t' j ^ m j))
          (b := fun l ↦ ∑' m : Fin d → ℕ,
            b' (splitEquiv (l, m)) * ENNReal.ofReal (∏ j : Fin d, t' j ^ m j))
          hr
          (fun t₀ ht₀ htr ↦ by
            have htfull₀ : ∀ i : Fin (d + 1), 0 ≤ (Fin.cons t₀ t' : Fin (d + 1) → ℝ) i :=
              Fin.cases ht₀ ht'₀
            have htfullr : ∀ i : Fin (d + 1), (Fin.cons t₀ t' : Fin (d + 1) → ℝ) i < r :=
              Fin.cases htr ht'r
            have h := heq' (Fin.cons t₀ t') htfull₀ htfullr
            rwa [hrew a' t₀ t' ht₀, hrew b' t₀ t' ht₀] at h)
          (fun t₀ ht₀ htr ↦ by
            have htfull₀ : ∀ i : Fin (d + 1), 0 ≤ (Fin.cons t₀ t' : Fin (d + 1) → ℝ) i :=
              Fin.cases ht₀ ht'₀
            have htfullr : ∀ i : Fin (d + 1), (Fin.cons t₀ t' : Fin (d + 1) → ℝ) i < r :=
              Fin.cases htr ht'r
            have h := hfin' (Fin.cons t₀ t') htfull₀ htfullr
            rwa [hrew a' t₀ t' ht₀] at h)
          k
      have hslice_fin (t' : Fin d → ℝ) (ht'₀ : ∀ j, 0 ≤ t' j) (ht'r : ∀ j, t' j < r) (k : ℕ) :
          ∑' m : Fin d → ℕ,
            a' (splitEquiv (k, m)) * ENNReal.ofReal (∏ j : Fin d, t' j ^ m j) < ⊤ := by
        let t₀ : ℝ := r / 2
        have ht₀_pos : 0 < t₀ := half_pos hr
        have ht₀_lt : t₀ < r := half_lt_self hr
        have htfull₀ : ∀ i : Fin (d + 1), 0 ≤ (Fin.cons t₀ t' : Fin (d + 1) → ℝ) i :=
          Fin.cases ht₀_pos.le ht'₀
        have htfullr : ∀ i : Fin (d + 1), (Fin.cons t₀ t' : Fin (d + 1) → ℝ) i < r :=
          Fin.cases ht₀_lt ht'r
        have htot := hfin' (Fin.cons t₀ t') htfull₀ htfullr
        rw [hrew a' t₀ t' ht₀_pos.le] at htot
        have hk_lt :
            (∑' m : Fin d → ℕ, a' (splitEquiv (k, m)) * ENNReal.ofReal (∏ j : Fin d, t' j ^ m j)) *
              ENNReal.ofReal (t₀ ^ k) < ⊤ :=
          (le_tsum (fun l : ℕ ↦
            (∑' m : Fin d → ℕ, a' (splitEquiv (l, m)) * ENNReal.ofReal (∏ j : Fin d, t' j ^ m j)) *
              ENNReal.ofReal (t₀ ^ l)) k).trans_lt htot
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        have hpow_ne : ENNReal.ofReal (t₀ ^ k) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (pow_pos ht₀_pos k)).ne'
        rw [htop, ENNReal.top_mul hpow_ne] at hk_lt
        exact lt_irrefl ⊤ hk_lt
      have hrec := ih
        (a' := fun m ↦ a' (splitEquiv (n 0, m)))
        (b' := fun m ↦ b' (splitEquiv (n 0, m)))
        (fun t' ht'₀ ht'r ↦ hslice_eq t' ht'₀ ht'r (n 0))
        (fun t' ht'₀ ht'r ↦ hslice_fin t' ht'₀ ht'r (n 0))
        (Fin.tail n)
      have hsplit_n : splitEquiv (n 0, Fin.tail n) = n := splitEquiv.right_inv n
      rwa [hsplit_n] at hrec
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ep : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) e.symm
  have hprod_ep (t : Fin (Fintype.card ι) → ℝ) (m : Fin (Fintype.card ι) → ℕ) :
      (∏ i : ι, t (e i) ^ ep m i) = ∏ j : Fin (Fintype.card ι), t j ^ m j := by
    refine Fintype.prod_equiv e _ _ fun i ↦ ?_
    simp [ep]
  intro n
  have hres := hfin_dim (Fintype.card ι)
    (a' := fun m ↦ a (ep m))
    (b' := fun m ↦ b (ep m))
    (fun t ht₀ htr ↦ by
      have h := heq (fun i ↦ t (e i)) (fun i ↦ ht₀ (e i)) (fun i ↦ htr (e i))
      rw [← Equiv.tsum_eq ep, ← Equiv.tsum_eq ep] at h
      simpa only [hprod_ep] using h)
    (fun t ht₀ htr ↦ by
      have h := hfin (fun i ↦ t (e i)) (fun i ↦ ht₀ (e i)) (fun i ↦ htr (e i))
      rw [← Equiv.tsum_eq ep] at h
      simpa only [hprod_ep] using h)
    (ep.symm n)
  simpa using hres

end PowerSeriesHelpers

/-! ### Closed-Walk Trace Expansions and Crossing Walks -/

section TraceWalkExpansion

/-- Entrywise closed-walk expansion of `((A * diagonal t) ^ (m + 1)).trace`:
`((A * diagonal t) ^ (m + 1)).trace = ∑ w : Fin (m + 1) → ι, ∏ r, A (w r) (w (r + 1)) * t (w r)`. -/
theorem trace_pow_mul_diagonal_eq_sum_walks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t : ι → ℝ) (m : ℕ) :
    ((A * Matrix.diagonal t) ^ (m + 1)).trace =
      ∑ w : Fin (m + 1) → ι,
        (∏ r : Fin (m + 1), A (w r) (w ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)) *
          ∏ r : Fin (m + 1), t (w r) := by
  let B : Matrix ι ι ℝ := A * Matrix.diagonal t
  have hB_pow : ∀ k : ℕ, ∀ i j : ι,
      (B ^ (k + 1)) i j =
        ∑ v : Fin k → ι,
          B i (if hk : 0 < k then v ⟨0, hk⟩ else j) *
            (∏ r : Fin k, B (v r) (if hr : r.val + 1 < k then v ⟨r.val + 1, hr⟩ else j)) := by
    intro k
    induction k with
    | zero =>
      intro i j
      simp
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [ih, Finset.sum_mul]
      let eqv : (Fin (k + 1) → ι) ≃ ι × (Fin k → ι) :=
        { toFun := fun u ↦ ⟨u (Fin.last k), Fin.init u⟩
          invFun := fun ⟨l, v⟩ ↦ Fin.snoc v l
          left_inv := fun u ↦ Fin.snoc_init_self u
          right_inv := fun ⟨l, v⟩ ↦ by simp }
      refine (Fintype.sum_prod_type' _).symm.trans ((Fintype.sum_equiv eqv _ _ fun u ↦ ?_).symm)
      have hhead : B i (if hk : 0 < k then (Fin.init u) ⟨0, hk⟩ else u (Fin.last k)) =
          B i (if hk : 0 < k + 1 then u ⟨0, hk⟩ else j) := by
        rw [dite_eq_left (Nat.succ_pos k)]
        by_cases hk : 0 < k
        · rw [dite_eq_left hk]
          rfl
        · rw [dite_eq_right hk]
          have hk0 : k = 0 := by omega
          subst hk0
          rfl
      have hmid : (∏ r : Fin k,
          B ((Fin.init u) r) (if hr : r.val + 1 < k then (Fin.init u) ⟨r.val + 1, hr⟩
            else u (Fin.last k))) * B (u (Fin.last k)) j =
          ∏ r : Fin (k + 1),
            B (u r) (if hr : r.val + 1 < k + 1 then u ⟨r.val + 1, hr⟩ else j) := by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_last, lt_self_iff_false, dite_false]
        congr 1
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hr_lt : r.castSucc.val + 1 < k + 1 := by
          rw [Fin.val_castSucc]
          exact Nat.succ_lt_succ r.isLt
        congr 1
        rw [dite_eq_left hr_lt]
        by_cases hrk : r.val + 1 < k
        · rw [dite_eq_left hrk]
          dsimp [Fin.init]
        · rw [dite_eq_right hrk]
          congr 1
          ext
          simp only [Fin.val_last, Fin.val_castSucc]
          omega
      change B i (if hk : 0 < k + 1 then u ⟨0, hk⟩ else j) *
          (∏ r : Fin (k + 1), B (u r) (if hr : r.val + 1 < k + 1 then u ⟨r.val + 1, hr⟩ else j)) =
        (B i (if hk : 0 < k then (Fin.init u) ⟨0, hk⟩ else u (Fin.last k)) *
          ∏ r : Fin k, B ((Fin.init u) r)
            (if hr : r.val + 1 < k then (Fin.init u) ⟨r.val + 1, hr⟩ else u (Fin.last k))) *
          B (u (Fin.last k)) j
      rw [mul_assoc, hmid, hhead]
  have htrace : (B ^ (m + 1)).trace =
      ∑ w : Fin (m + 1) → ι,
        ∏ r : Fin (m + 1), B (w r) (w ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) := by
    simp only [Matrix.trace, Matrix.diag_apply, hB_pow m]
    let eqv : (Fin (m + 1) → ι) ≃ (ι × (Fin m → ι)) :=
      { toFun := fun w ↦ ⟨w 0, Fin.tail w⟩
        invFun := fun ⟨i, v⟩ ↦ Fin.cons i v
        left_inv := fun w ↦ Fin.cons_self_tail w
        right_inv := fun ⟨i, v⟩ ↦ by simp }
    refine (Fintype.sum_prod_type' _).symm.trans ((Fintype.sum_equiv eqv _ _ fun w ↦ ?_).symm)
    change (∏ r : Fin (m + 1),
        B (w r) (w ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)) =
      B (w 0) (if hk : 0 < m then (Fin.tail w) ⟨0, hk⟩ else w 0) *
        ∏ r : Fin m, B ((Fin.tail w) r)
          (if hr : r.val + 1 < m then (Fin.tail w) ⟨r.val + 1, hr⟩ else w 0)
    rw [Fin.prod_univ_succ]
    congr 1
    · congr 1
      by_cases hm : 0 < m
      · rw [dite_eq_left hm]
        have hmod : (0 + 1) % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        congr 1
        ext
        simp [hmod]
      · rw [dite_eq_right hm]
        have hm0 : m = 0 := by omega
        subst hm0
        rfl
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      change B (w r.succ) (w ⟨(r.succ.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) =
        B (w r.succ) (if hr : r.val + 1 < m then w (Fin.succ ⟨r.val + 1, hr⟩) else w 0)
      congr 1
      by_cases hr : r.val + 1 < m
      · rw [dite_eq_left hr]
        congr 1
        ext
        simp only [Fin.val_succ]
        exact Nat.mod_eq_of_lt (by omega)
      · rw [dite_eq_right hr]
        congr 1
        ext
        simp only [Fin.val_succ, Fin.val_zero]
        have heq : r.val + 1 = m := by omega
        rw [heq]
        exact Nat.mod_self (m + 1)
  rw [htrace]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hB_entry (r : Fin (m + 1)) :
      B (w r) (w ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) =
        A (w r) (w ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) *
          t (w ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) := by
    simp [B, Matrix.mul_diagonal]
  simp_rw [hB_entry, Finset.prod_mul_distrib]
  congr 1
  let rot : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun := fun r ↦ ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      invFun := fun r ↦ ⟨(r.val + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      left_inv := fun r ↦ by
        ext; dsimp
        by_cases hr : r.val + 1 < m + 1
        · rw [Nat.mod_eq_of_lt hr]
          have : r.val + 1 + m = r.val + (m + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
        · have heq : r.val = m := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
      right_inv := fun r ↦ by
        ext; dsimp
        by_cases hr : r.val = 0
        · rw [hr, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self m), Nat.mod_self]
        · have hlt : r.val - 1 < m + 1 := by omega
          have h1 : r.val + m = (r.val - 1) + (m + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          have h2 : r.val - 1 + 1 = r.val := by omega
          rw [h2, Nat.mod_eq_of_lt r.isLt] }
  exact Equiv.prod_comp rot fun r ↦ t (w r)

/-- Spectral logarithm-trace expansion for `det (1 - A * diagonal t)` when `A.PosSemidef`,
`t i ≥ 0`, and `(A * diagonal t).trace < 1`. -/
theorem det_one_sub_mul_diagonal_pos_and_neg_log_eq_tsum {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {t : ι → ℝ} (ht₀ : ∀ i, 0 ≤ t i)
    (htr : (A * Matrix.diagonal t).trace < 1) :
    0 < (1 - A * Matrix.diagonal t).det ∧
      HasSum (fun m : ℕ ↦ ((A * Matrix.diagonal t) ^ (m + 1)).trace / ((m : ℝ) + 1))
        (-Real.log (1 - A * Matrix.diagonal t).det) := by
  let rt : ι → ℝ := fun i ↦ Real.sqrt (t i)
  let D : Matrix ι ι ℝ := Matrix.diagonal rt
  have hD_sq : D * D = Matrix.diagonal t := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    exact Real.mul_self_sqrt (ht₀ i)
  have hD_herm : D.IsHermitian := Matrix.isHermitian_diagonal rt
  let M : Matrix ι ι ℝ := D * A * D
  have hM_psd : M.PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same D
    rwa [hD_herm.eq] at h
  have hM_herm : M.IsHermitian := hM_psd.isHermitian
  have hM_tr : M.trace = (A * Matrix.diagonal t).trace := by
    rw [Matrix.trace_mul_cycle, hD_sq, Matrix.trace_mul_comm]
  have heig_nonneg (j : ι) : 0 ≤ hM_herm.eigenvalues j := hM_psd.eigenvalues_nonneg j
  have heig_lt_one (j : ι) : hM_herm.eigenvalues j < 1 := by
    have hsum_eig : ∑ i : ι, hM_herm.eigenvalues i = M.trace := by
      simpa using (hM_herm.trace_eq_sum_eigenvalues).symm
    have hle : hM_herm.eigenvalues j ≤ ∑ i : ι, hM_herm.eigenvalues i :=
      Finset.single_le_sum (fun i _ ↦ heig_nonneg i) (Finset.mem_univ j)
    linarith
  have hdet_eq : (1 - A * Matrix.diagonal t).det = (1 - M).det := by
    have h1 : A * Matrix.diagonal t = (A * D) * D := by rw [Matrix.mul_assoc, hD_sq]
    rw [h1, Matrix.det_one_sub_mul_comm, ← Matrix.mul_assoc]
  have hdet_prod : (1 - M).det = ∏ j : ι, (1 - hM_herm.eigenvalues j) := by
    have hd := hM_herm.det_one_sub_smul (1 : ℝ)
    simpa using hd
  have hdet_pos : 0 < (1 - A * Matrix.diagonal t).det := by
    rw [hdet_eq, hdet_prod]
    exact Finset.prod_pos fun j _ ↦ sub_pos.mpr (heig_lt_one j)
  refine ⟨hdet_pos, ?_⟩
  have hpow_tr (m : ℕ) : ((A * Matrix.diagonal t) ^ (m + 1)).trace =
      ∑ j : ι, (hM_herm.eigenvalues j) ^ (m + 1) := by
    have hcycle : ((A * Matrix.diagonal t) ^ (m + 1)).trace = (M ^ (m + 1)).trace := by
      have hcomm_pow : ∀ k : ℕ, D * (A * (D * D)) ^ k = M ^ k * D := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ]
          simp only [M, Matrix.mul_assoc]
      have h1 : (A * (D * D)) ^ (m + 1) = (A * D) * (D * (A * (D * D)) ^ m) := by
        rw [pow_succ']
        simp only [Matrix.mul_assoc]
      rw [← hD_sq, h1, hcomm_pow m, Matrix.trace_mul_comm]
      have h2 : M ^ m * D * (A * D) = M ^ (m + 1) := by
        rw [pow_succ]
        simp only [M, Matrix.mul_assoc]
      rw [h2]
    rw [hcycle]
    simpa using hM_herm.trace_pow_eq_sum_eigenvalues_pow (m + 1)
  have hlog_eq : -Real.log (1 - A * Matrix.diagonal t).det =
      ∑ j : ι, (-Real.log (1 - hM_herm.eigenvalues j)) := by
    rw [hdet_eq, hdet_prod, Real.log_prod fun j _ ↦ (sub_pos.mpr (heig_lt_one j)).ne',
      ← Finset.sum_neg_distrib]
  rw [hlog_eq]
  have hj_sum (j : ι) :
      HasSum (fun m : ℕ ↦ (hM_herm.eigenvalues j) ^ (m + 1) / ((m : ℝ) + 1))
        (-Real.log (1 - hM_herm.eigenvalues j)) := by
    refine Real.hasSum_pow_div_log_of_abs_lt_one ?_
    rw [abs_of_nonneg (heig_nonneg j)]
    exact heig_lt_one j
  have hsum_fin := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) ↦ hj_sum j
  refine hsum_fin.congr_fun fun m ↦ ?_
  rw [hpow_tr m, Finset.sum_div]

/-- Multiplicity vector of vertices visited by a walk `w : Fin (m + 1) → ι`. -/
@[expose] def walkMultiplicity {ι : Type*} [DecidableEq ι] {m : ℕ} (w : Fin (m + 1) → ι) (i : ι) :
    ℕ :=
  Finset.card {r : Fin (m + 1) | w r = i}

/-- Unapplied definitional equality for `walkMultiplicity`. -/
theorem walkMultiplicity_def {ι : Type*} [DecidableEq ι] {m : ℕ} (w : Fin (m + 1) → ι) :
    walkMultiplicity w = fun i ↦ Finset.card {r : Fin (m + 1) | w r = i} :=
  rfl

/-- Evaluation of `walkMultiplicity` at a vertex `i : ι`. -/
@[simp, grind =]
theorem walkMultiplicity_apply {ι : Type*} [DecidableEq ι] {m : ℕ} (w : Fin (m + 1) → ι)
    (i : ι) :
    walkMultiplicity w i = Finset.card {r : Fin (m + 1) | w r = i} :=
  rfl

private lemma sum_walkMultiplicity {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (w : Fin (m + 1) → ι) : ∑ i : ι, walkMultiplicity w i = m + 1 := by
  simp only [walkMultiplicity]
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun i : ι ↦ {r : Fin (m + 1) | w r = i}) = Finset.univ := by
      ext r
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    exact hij (hr₁.symm.trans hr₂)

private lemma prod_walk_eq_prod_walkMultiplicity {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (w : Fin (m + 1) → ι) (t : ι → ℝ) :
    (∏ r : Fin (m + 1), t (w r)) = ∏ i : ι, t i ^ walkMultiplicity w i := by
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      Finset.univ.biUnion (fun i : ι ↦ {r : Fin (m + 1) | w r = i}) := by
    ext r
    simp
  conv_lhs => rw [huniv]
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hconst : ∏ r ∈ {r : Fin (m + 1) | w r = i}, t (w r) =
        ∏ _r ∈ {r : Fin (m + 1) | w r = i}, t i := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [hr]
    rw [hconst, Finset.prod_const]
    rfl
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    exact hij (hr₁.symm.trans hr₂)

/-- Coefficient of `∏ i, t i ^ n i` in `((A * diagonal t) ^ (m + 1)).trace / (m + 1)` coming from
closed walks of length `m + 1` that cross between `I` and `Iᶜ`. -/
@[expose] def crossingWalkCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (I : Finset ι) (m : ℕ) (n : ι → ℕ) : ℝ :=
  (∑ w ∈ {w : Fin (m + 1) → ι |
      ¬(∀ r, w r ∈ I) ∧ ¬(∀ r, w r ∈ Iᶜ) ∧ walkMultiplicity w = n},
    ∏ r : Fin (m + 1),
      A (w r) (w ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)) / ((m : ℝ) + 1)

/-- Unapplied definitional equality for `crossingWalkCoeff`. -/
theorem crossingWalkCoeff_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (I : Finset ι) (m : ℕ) :
    crossingWalkCoeff A I m = fun n ↦
      (∑ w ∈ {w : Fin (m + 1) → ι |
          ¬(∀ r, w r ∈ I) ∧ ¬(∀ r, w r ∈ Iᶜ) ∧ walkMultiplicity w = n},
        ∏ r : Fin (m + 1),
          A (w r) (w ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)) /
        ((m : ℝ) + 1) :=
  rfl

/-- Evaluation of `crossingWalkCoeff` at a multi-index `n : ι → ℕ`. -/
@[simp, grind =]
theorem crossingWalkCoeff_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (I : Finset ι) (m : ℕ) (n : ι → ℕ) :
    crossingWalkCoeff A I m n =
      (∑ w ∈ {w : Fin (m + 1) → ι |
          ¬(∀ r, w r ∈ I) ∧ ¬(∀ r, w r ∈ Iᶜ) ∧ walkMultiplicity w = n},
        ∏ r : Fin (m + 1),
          A (w r) (w ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)) /
        ((m : ℝ) + 1) :=
  rfl

/-- Nonnegativity of `crossingWalkCoeff A I m n` when all entries of `A` are nonnegative. -/
theorem crossingWalkCoeff_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (I : Finset ι) (m : ℕ) (n : ι → ℕ) :
    0 ≤ crossingWalkCoeff A I m n := by
  refine div_nonneg (Finset.sum_nonneg fun w _ ↦ Finset.prod_nonneg fun r _ ↦ hA _ _) ?_
  positivity

/-- Vanishing of `crossingWalkCoeff A I m n` whenever the total degree `∑ i, n i` differs from
the walk length `m + 1`. -/
theorem crossingWalkCoeff_eq_zero_of_sum_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (I : Finset ι) (m : ℕ) {n : ι → ℕ} (hne : ∑ i, n i ≠ m + 1) :
    crossingWalkCoeff A I m n = 0 := by
  have hempty : ({w : Fin (m + 1) → ι |
      ¬(∀ r, w r ∈ I) ∧ ¬(∀ r, w r ∈ Iᶜ) ∧ walkMultiplicity w = n} :
      Finset (Fin (m + 1) → ι)) = ∅ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro _ _ hmult
    exact hne (hmult ▸ sum_walkMultiplicity w)
  rw [crossingWalkCoeff, hempty, Finset.sum_empty, zero_div]

/-- Splitting `((A * diagonal t) ^ (m + 1)).trace / (m + 1)` across a partition `I` and `Iᶜ`
into `I`-walks, `Iᶜ`-walks, and crossing walks. -/
theorem trace_pow_div_eq_add_crossingWalkCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (I : Finset ι) (t : ι → ℝ) (m : ℕ) :
    ((A * Matrix.diagonal t) ^ (m + 1)).trace / ((m : ℝ) + 1) =
      ((A.submatrix (Subtype.val : I → ι) Subtype.val *
          Matrix.diagonal (fun i : I ↦ t i.1)) ^ (m + 1)).trace / ((m : ℝ) + 1) +
      ((A.submatrix (Subtype.val : (Iᶜ : Finset ι) → ι) Subtype.val *
          Matrix.diagonal (fun i : (Iᶜ : Finset ι) ↦ t i.1)) ^ (m + 1)).trace / ((m : ℝ) + 1) +
      ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset ι) (m + 1),
        crossingWalkCoeff A I m n * ∏ i : ι, t i ^ n i := by
  let wt : (Fin (m + 1) → ι) → ℝ := fun w ↦
    (∏ r : Fin (m + 1), A (w r) (w ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)) *
      ∏ r : Fin (m + 1), t (w r)
  let S₁ : Finset (Fin (m + 1) → ι) := {w : Fin (m + 1) → ι | ∀ r, w r ∈ I}
  let S₂ : Finset (Fin (m + 1) → ι) := {w : Fin (m + 1) → ι | ∀ r, w r ∈ Iᶜ}
  let S₃ : Finset (Fin (m + 1) → ι) :=
    {w : Fin (m + 1) → ι | ¬(∀ r, w r ∈ I) ∧ ¬(∀ r, w r ∈ Iᶜ)}
  have hdisj₁₂ : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    exact (Finset.mem_compl.mp (hw₂ 0)) (hw₁ 0)
  have hdisj₁₂_₃ : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]
    intro w hw₁₂ hw₃
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      at hw₁₂ hw₃
    rcases hw₁₂ with h₁ | h₂
    · exact hw₃.1 h₁
    · exact hw₃.2 h₂
  have hunion : S₁ ∪ S₂ ∪ S₃ = Finset.univ := by
    ext w
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    tauto
  have hpart : ∑ w : Fin (m + 1) → ι, wt w =
      ∑ w ∈ S₁, wt w + ∑ w ∈ S₂, wt w + ∑ w ∈ S₃, wt w := by
    rw [← hunion, Finset.sum_union hdisj₁₂_₃, Finset.sum_union hdisj₁₂]
  have hsub_sum (J : Finset ι) :
      ((A.submatrix (Subtype.val : J → ι) Subtype.val *
          Matrix.diagonal (fun i : J ↦ t i.1)) ^ (m + 1)).trace =
        ∑ w ∈ ({w : Fin (m + 1) → ι | ∀ r, w r ∈ J} : Finset (Fin (m + 1) → ι)), wt w := by
    rw [trace_pow_mul_diagonal_eq_sum_walks]
    let emb : (Fin (m + 1) → J) ≃ {w : Fin (m + 1) → ι // ∀ r, w r ∈ J} :=
      { toFun := fun u ↦ ⟨fun r ↦ (u r).1, fun r ↦ (u r).2⟩
        invFun := fun ⟨w, hw⟩ r ↦ ⟨w r, hw r⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Finset.sum_coe_sort ({w : Fin (m + 1) → ι | ∀ r, w r ∈ J} : Finset (Fin (m + 1) → ι))]
    let emb' : (Fin (m + 1) → J) ≃
        ({w : Fin (m + 1) → ι | ∀ r, w r ∈ J} : Finset (Fin (m + 1) → ι)) :=
      emb.trans
        { toFun := fun ⟨w, hw⟩ ↦ ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
          invFun := fun ⟨w, hw⟩ ↦ ⟨w, (Finset.mem_filter.mp hw).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact Fintype.sum_equiv emb' _ _ fun u ↦ rfl
  have hcross : (∑ w ∈ S₃, wt w) / ((m : ℝ) + 1) =
      ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset ι) (m + 1),
        crossingWalkCoeff A I m n * ∏ i : ι, t i ^ n i := by
    have hS₃_fib : S₃ = (Finset.piAntidiag (Finset.univ : Finset ι) (m + 1)).biUnion
        (fun n ↦ {w : Fin (m + 1) → ι |
          ¬(∀ r, w r ∈ I) ∧ ¬(∀ r, w r ∈ Iᶜ) ∧ walkMultiplicity w = n}) := by
      ext w
      simp only [S₃, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_piAntidiag]
      refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨walkMultiplicity w, ⟨sum_walkMultiplicity w, fun _ _ ↦ trivial⟩,
        h₁, h₂, rfl⟩, fun ⟨_, _, h₁, h₂, _⟩ ↦ ⟨h₁, h₂⟩⟩
    rw [hS₃_fib, Finset.sum_biUnion]
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [crossingWalkCoeff, div_mul_eq_mul_div]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [wt, prod_walk_eq_prod_walkMultiplicity w t, hw.2.2]
    · intro n₁ _ n₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      exact hne (hw₁.2.2.symm.trans hw₂.2.2)
  rw [trace_pow_mul_diagonal_eq_sum_walks A t m]
  change (∑ w : Fin (m + 1) → ι, wt w) / ((m : ℝ) + 1) = _
  rw [hpart, add_div, add_div, hsub_sum I, hsub_sum Iᶜ, hcross]

end TraceWalkExpansion

end PaperLib.ProbabilityTheory

end

end
