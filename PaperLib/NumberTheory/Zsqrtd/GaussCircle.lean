module

public import PaperLib.NumberTheory.Zsqrtd.GaussianCounting
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Defs
import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Gauss's Circle Lattice-Point Estimate and Jacobi's Floor Sum

Exact arithmetic counting formulas and analytic area estimates for lattice points of bounded norm
in $\mathbb{Z}[i]$:

1. **Kronecker symbol character identity (`GaussianInt.kroneckerSym_neg_four_eq_χ₄`)**:
   $\left(\frac{-4}{d}\right) = \chi_4(d)$ for all $d \in \mathbb{Z}$.
2. **Jacobi's two-square shell formula
   (`GaussianInt.card_normShellFinset_eq_four_mul_sum_divisors_χ₄`)**: for every $k \ge 1$,
   $r_2(k) = 4 \sum_{d \mid k} \chi_4(d)$.
3. **Jacobi's ball floor sums (`GaussianInt.card_normBallFinset_eq_one_add_four_mul_sum_χ₄`,
   `GaussianInt.card_normBallFinset_eq_one_add_four_mul_alt`)**: for $x \ge 0$,
   $\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le x\} =
   1 + 4 \sum_{1 \le q \le x} \chi_4(q) \lfloor x / q \rfloor =
   1 + 4 \sum_{m=0}^{\lfloor x \rfloor} (\lfloor x / (4m + 1) \rfloor -
   \lfloor x / (4m + 3) \rfloor)$.
4. **Gauss's Circle Theorem (`GaussianInt.abs_card_normBallFinset_sub_pi_mul_le_sharp`,
   `GaussianInt.abs_card_normBallFinset_sub_pi_mul_le_seven`,
   `GaussianInt.isBigO_card_normBallFinset_sub_pi_mul`)**: geometric unit-square tiling in
   $\mathbb{R}^2$ yielding $|\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le x\} - \pi x| \le
   \pi(\sqrt{2} + 1/2)\sqrt{x} \le 7\sqrt{x}$ for $x \ge 1$, hence $O(\sqrt{x})$.

## Main declarations

- `GaussianInt.kroneckerSym_neg_four_eq_χ₄`:
  $\left(\frac{-4}{d}\right) = \chi_4(d)$ on $\mathbb{Z}$.
- `GaussianInt.card_normShellFinset_eq_four_mul_sum_divisors_χ₄`: Jacobi's shell count via $\chi_4$.
- `GaussianInt.card_normBallFinset_eq_one_add_four_mul_sum_χ₄`,
  `GaussianInt.card_normBallFinset_eq_one_add_four_mul_alt`: Jacobi's ball floor-sum identities.
- `GaussianInt.abs_card_normBallFinset_sub_pi_mul_le_sharp`,
  `GaussianInt.abs_card_normBallFinset_sub_pi_mul_le_seven`,
  `GaussianInt.isBigO_card_normBallFinset_sub_pi_mul`: Gauss's $O(\sqrt{x})$ circle theorem.
-/

public section

namespace GaussianInt

open TauCeti (kroneckerSym)
open scoped Asymptotics

/-! ### Kronecker symbol identification and Jacobi's two-square shell and ball identities -/

/-- The Kronecker symbol `(-4 / d)` coincides with the primitive Dirichlet character `ZMod.χ₄ d`
for every integer $d$. -/
theorem kroneckerSym_neg_four_eq_χ₄ (d : ℤ) : kroneckerSym (-4) d = ZMod.χ₄ d := by
  rw [TauCeti.kroneckerSym_mod_right (D := -4) (Or.inl (by decide)) d,
    ZMod.χ₄_int_eq_if_mod_four d, Int.emod_neg, ← Int.emod_emod_of_dvd d (by decide : (2 : ℤ) ∣ 4)]
  set r : ℤ := d % 4
  have hr0 : 0 ≤ r := Int.emod_nonneg d (by decide)
  have hr4 : r < 4 := Int.emod_lt_of_pos d (by decide)
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hcases with h | h | h | h <;> rw [h]
  · simp [TauCeti.kroneckerSym_zero_right]
  · simp [TauCeti.kroneckerSym_one_right]
  · rw [TauCeti.kroneckerSym_two_right]; decide
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
      TauCeti.kroneckerSym_eq_legendreSym (-4) 3 (by decide),
      (legendreSym.eq_neg_one_iff 3).mpr (by decide)]
    decide

/-- **Jacobi's two-square shell formula**: for every integer $k \ge 1$, the number of Gaussian
integers of norm $k$ is $4 \sum_{d \mid k} \chi_4(d)$. -/
theorem card_normShellFinset_eq_four_mul_sum_divisors_χ₄ {k : ℕ} (hk : 1 ≤ k) :
    ((normShellFinset k).card : ℤ) = 4 * ∑ d ∈ k.divisors, ZMod.χ₄ d := by
  let f : TauCeti.BinaryQuadraticForm ℤ := ⟨1, 0, 1⟩
  have ha : 0 < f.a := by decide
  have hD : f.discrim < 0 := by norm_num [f, TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  have hcard : (normShellFinset k).card = f.reprCount k := by
    rw [TauCeti.BinaryQuadraticForm.reprCount_def]
    refine Finset.card_bij' (fun z _ ↦ (z.re, z.im)) (fun v _ ↦ ⟨v.1, v.2⟩) ?_ ?_
      (fun z _ ↦ by ext <;> rfl) (fun v _ ↦ by ext <;> rfl)
    · intro z hz
      rw [TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD,
        TauCeti.BinaryQuadraticForm.eval_mk]
      rw [mem_normShellFinset, Zsqrtd.norm_def] at hz
      linear_combination hz
    · intro v hv
      rw [TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD,
        TauCeti.BinaryQuadraticForm.eval_mk] at hv
      rw [mem_normShellFinset, Zsqrtd.norm_def]
      linear_combination hv
  rw [hcard, TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one hk]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simpa only [Int.cast_natCast] using kroneckerSym_neg_four_eq_χ₄ (d : ℤ)

private lemma nat_floor_div_nat_eq {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    ⌊x / (q : ℝ)⌋₊ = ⌊x⌋₊ / q := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  refine le_antisymm ?_ ?_
  · rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
    refine Nat.le_floor ?_
    rw [Nat.cast_mul]
    calc ((⌊x / (q : ℝ)⌋₊ : ℝ) * (q : ℝ))
        ≤ (x / (q : ℝ)) * (q : ℝ) := by gcongr; exact Nat.floor_le (div_nonneg hx hqpos.le)
      _ = x := div_mul_cancel₀ x hqpos.ne'
  · rw [Nat.le_floor_iff (div_nonneg hx hqpos.le), le_div_iff₀ hqpos, ← Nat.cast_mul]
    exact (Nat.cast_le.mpr ((Nat.le_div_iff_mul_le (by omega : 0 < q)).mp le_rfl)).trans
      (Nat.floor_le hx)

/-- **Jacobi's two-square ball identity (character form)**: for every real $x \ge 0$,
$\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le x\} =
1 + 4 \sum_{q=1}^{\lfloor x \rfloor} \chi_4(q) \lfloor x / q \rfloor$. -/
theorem card_normBallFinset_eq_one_add_four_mul_sum_χ₄ {x : ℝ} (hx : 0 ≤ x) :
    ((normBallFinset x).card : ℤ) =
      1 + 4 * ∑ q ∈ Finset.Icc 1 ⌊x⌋₊, ZMod.χ₄ q * (⌊x / (q : ℝ)⌋₊ : ℤ) := by
  have hdecomp : normBallFinset x =
      insert (0 : GaussianInt) ((Finset.Icc 1 ⌊x⌋₊).biUnion normShellFinset) := by
    ext z
    simp only [mem_normBallFinset, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc,
      mem_normShellFinset]
    constructor
    · intro hzx
      by_cases hz0 : z = 0
      · exact Or.inl hz0
      · refine Or.inr ⟨z.norm.natAbs, ⟨?_, ?_⟩, (Int.natAbs_of_nonneg z.norm_nonneg).symm⟩
        · exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (mt norm_eq_zero.mp hz0))
        · refine Nat.le_floor ?_
          simpa [GaussianInt.natCast_natAbs_norm z] using hzx
    · rintro (rfl | ⟨k, ⟨_, hkx⟩, hzn⟩)
      · simpa using hx
      · rw [hzn]
        exact (Nat.cast_le.mpr hkx).trans (Nat.floor_le hx)
  have hnot0 : (0 : GaussianInt) ∉ (Finset.Icc 1 ⌊x⌋₊).biUnion normShellFinset := by
    simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_normShellFinset, not_exists, not_and]
    intro k hk h0
    rw [Zsqrtd.norm_zero] at h0
    omega
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 ⌊x⌋₊ : Set ℕ) normShellFinset := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ hne ?_
    rw [mem_normShellFinset] at hz1 hz2
    exact Int.ofNat.inj (hz1.symm.trans hz2)
  have hcard : ((normBallFinset x).card : ℤ) =
      1 + 4 * ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ∑ q ∈ k.divisors, ZMod.χ₄ q := by
    have hnat : (normBallFinset x).card =
        1 + ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (normShellFinset k).card := by
      rw [hdecomp, Finset.card_insert_of_notMem hnot0, Finset.card_biUnion hdisj, add_comm]
    have hcast : ((normBallFinset x).card : ℤ) =
        1 + ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ((normShellFinset k).card : ℤ) := by
      exact_mod_cast hnat
    rw [hcast]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact card_normShellFinset_eq_four_mul_sum_divisors_χ₄ (Finset.mem_Icc.mp hk).1
  rw [hcard]
  congr 2
  have hswap : (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ∑ q ∈ k.divisors, ZMod.χ₄ q) =
      ∑ q ∈ Finset.Icc 1 ⌊x⌋₊,
        ZMod.χ₄ q * (((Finset.Icc 1 ⌊x⌋₊).filter (q ∣ ·)).card : ℤ) := by
    have h1 : ∀ k ∈ Finset.Icc 1 ⌊x⌋₊,
        (∑ q ∈ k.divisors, ZMod.χ₄ q) =
          ∑ q ∈ Finset.Icc 1 ⌊x⌋₊, if q ∣ k then ZMod.χ₄ q else 0 := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkN : k ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hk).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext q
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hqk, hk0⟩
        exact ⟨⟨Nat.pos_of_ne_zero (fun hq0 ↦ hk0 (zero_dvd_iff.mp (hq0 ▸ hqk))),
          (Nat.le_of_dvd (by omega) hqk).trans hkN⟩, hqk⟩
      · rintro ⟨_, hqk⟩
        exact ⟨hqk, by omega⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hcard_dvd : ((Finset.Icc 1 ⌊x⌋₊).filter (q ∣ ·)).card = ⌊x⌋₊ / q := by
    have heq : (Finset.Icc 1 ⌊x⌋₊).filter (q ∣ ·) = (Finset.Icc 1 (⌊x⌋₊ / q)).image (q * ·) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hk1, hkN⟩, ⟨m, rfl⟩⟩
        refine ⟨m, ⟨?_, (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (mul_comm q m ▸ hkN)⟩, rfl⟩
        by_contra hm
        have hm0 : m = 0 := by omega
        subst hm0
        simp at hk1
      · rintro ⟨m, ⟨hm1, hmq⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos (by omega) hm1,
          mul_comm m q ▸ (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hmq⟩,
          dvd_mul_right q m⟩
    rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : q ≠ 0)),
      Nat.card_Icc, Nat.add_sub_cancel]
  rw [hcard_dvd, nat_floor_div_nat_eq hx hq1]

private lemma sum_range_four_mul (f : ℕ → ℤ) (K : ℕ) :
    ∑ q ∈ Finset.range (4 * K), f q =
      ∑ m ∈ Finset.range K, (f (4 * m) + f (4 * m + 1) + f (4 * m + 2) + f (4 * m + 3)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- **Jacobi's two-square ball identity (alternating odd-divisor floor sum)**: for every real
$x \ge 0$,
$\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le x\} =
1 + 4 \sum_{m=0}^{\lfloor x \rfloor} (\lfloor x / (4m + 1) \rfloor - \lfloor x / (4m + 3) \rfloor)$.
-/
theorem card_normBallFinset_eq_one_add_four_mul_alt {x : ℝ} (hx : 0 ≤ x) :
    ((normBallFinset x).card : ℤ) =
      1 + 4 * ∑ m ∈ Finset.range (⌊x⌋₊ + 1),
        ((⌊x / ((4 * m + 1 : ℕ) : ℝ)⌋₊ : ℤ) - (⌊x / ((4 * m + 3 : ℕ) : ℝ)⌋₊ : ℤ)) := by
  rw [card_normBallFinset_eq_one_add_four_mul_sum_χ₄ hx]
  congr 2
  let f : ℕ → ℤ := fun q ↦ ZMod.χ₄ q * (⌊x / (q : ℝ)⌋₊ : ℤ)
  have hf_zero : f 0 = 0 := by simp [f]
  have hf_gt : ∀ q : ℕ, ⌊x⌋₊ < q → f q = 0 := fun q hq ↦ by
    have hlt : x < (q : ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hq)
    have hdiv : x / (q : ℝ) < 1 := (div_lt_one (by exact_mod_cast (by omega : 0 < q))).mpr hlt
    have hfl : ⌊x / (q : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr hdiv
    simp [f, hfl]
  have hrange : (∑ q ∈ Finset.Icc 1 ⌊x⌋₊, f q) = ∑ q ∈ Finset.range (4 * (⌊x⌋₊ + 1)), f q := by
    refine Finset.sum_subset (fun q hq ↦ ?_) (fun q hq hnot ↦ ?_)
    · rw [Finset.mem_Icc] at hq
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_Icc, not_and, not_le] at hnot
      by_cases hq0 : q = 0
      · exact hq0 ▸ hf_zero
      · exact hf_gt q (hnot (Nat.pos_of_ne_zero hq0))
  rw [hrange, sum_range_four_mul f (⌊x⌋₊ + 1)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h0 : ZMod.χ₄ ((4 * m : ℕ) : ZMod 4) = 0 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    simp [show 4 * m % 2 = 0 by omega]
  have h1 : ZMod.χ₄ ((4 * m + 1 : ℕ) : ZMod 4) = 1 :=
    ZMod.χ₄_nat_one_mod_four (by omega)
  have h2 : ZMod.χ₄ ((4 * m + 2 : ℕ) : ZMod 4) = 0 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    simp [show (4 * m + 2) % 2 = 0 by omega]
  have h3 : ZMod.χ₄ ((4 * m + 3 : ℕ) : ZMod 4) = -1 :=
    ZMod.χ₄_nat_three_mod_four (by omega)
  simp only [f]
  rw [h0, h1, h2, h3]
  ring

/-! ### Gauss's Circle Theorem via unit-square tiling in `EuclideanSpace ℝ (Fin 2)` -/

private noncomputable def toVec (z : GaussianInt) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(z.re : ℝ), (z.im : ℝ)]

private lemma toVec_apply_zero (z : GaussianInt) : toVec z 0 = (z.re : ℝ) := rfl

private lemma toVec_apply_one (z : GaussianInt) : toVec z 1 = (z.im : ℝ) := rfl

private lemma norm_sq_toVec (z : GaussianInt) : ‖toVec z‖ ^ 2 = (z.norm : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, toVec_apply_zero, toVec_apply_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Zsqrtd.norm_def]
  push_cast
  ring

private lemma norm_sq_sub_toVec (y : EuclideanSpace ℝ (Fin 2)) (z : GaussianInt) :
    ‖y - toVec z‖ ^ 2 = (y 0 - z.re) ^ 2 + (y 1 - z.im) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, toVec_apply_zero, toVec_apply_one, Real.norm_eq_abs, sq_abs]

private def unitCell (z : GaussianInt) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | (z.re : ℝ) - 1 / 2 ≤ y 0 ∧ y 0 < z.re + 1 / 2 ∧
    (z.im : ℝ) - 1 / 2 ≤ y 1 ∧ y 1 < z.im + 1 / 2}

private lemma mem_unitCell_iff_floor {z : GaussianInt} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ unitCell z ↔ z.re = ⌊y 0 + 1 / 2⌋ ∧ z.im = ⌊y 1 + 1 / 2⌋ := by
  simp only [unitCell, Set.mem_ofPred_eq]
  have hequiv (k : ℤ) (t : ℝ) :
      (k : ℝ) - 1 / 2 ≤ t ∧ t < (k : ℝ) + 1 / 2 ↔ k = ⌊t + 1 / 2⌋ := by
    rw [eq_comm, Int.floor_eq_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  exact ⟨fun ⟨h01, h02, h11, h12⟩ ↦ ⟨(hequiv z.re (y 0)).mp ⟨h01, h02⟩,
      (hequiv z.im (y 1)).mp ⟨h11, h12⟩⟩,
    fun ⟨h0, h1⟩ ↦ by
      have h0' := (hequiv z.re (y 0)).mpr h0
      have h1' := (hequiv z.im (y 1)).mpr h1
      exact ⟨h0'.1, h0'.2, h1'.1, h1'.2⟩⟩

private lemma unitCell_pairwiseDisjoint :
    (Set.univ : Set GaussianInt).PairwiseDisjoint unitCell := by
  intro z₁ _ z₂ _ hne
  refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ hne ?_
  rw [mem_unitCell_iff_floor] at hy1 hy2
  exact Zsqrtd.ext (hy1.1.trans hy2.1.symm) (hy1.2.trans hy2.2.symm)

private lemma measurableSet_unitCell (z : GaussianInt) : MeasurableSet (unitCell z) := by
  let a : Fin 2 → ℝ := ![(z.re : ℝ) - 1 / 2, (z.im : ℝ) - 1 / 2]
  let b : Fin 2 → ℝ := ![(z.re : ℝ) + 1 / 2, (z.im : ℝ) + 1 / 2]
  have heq : unitCell z =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)) ⁻¹'
        (Set.pi Set.univ fun i : Fin 2 ↦ Set.Ico (a i) (b i)) := by
    ext y
    simp only [unitCell, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      Set.mem_Ico, forall_true_left, Fin.forall_fin_two, a, b, Matrix.cons_val_zero,
      Matrix.cons_val_one, PiLp.coe_continuousLinearEquiv, and_assoc]
  rw [heq]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).continuous.measurable

private lemma volume_unitCell (z : GaussianInt) : MeasureTheory.volume (unitCell z) = 1 := by
  let a : Fin 2 → ℝ := ![(z.re : ℝ) - 1 / 2, (z.im : ℝ) - 1 / 2]
  let b : Fin 2 → ℝ := ![(z.re : ℝ) + 1 / 2, (z.im : ℝ) + 1 / 2]
  have hpre : WithLp.toLp 2 ⁻¹' unitCell z =
      Set.pi Set.univ fun i : Fin 2 ↦ Set.Ico (a i) (b i) := by
    ext y
    simp only [Set.mem_preimage, unitCell, Set.mem_ofPred_eq, Set.mem_pi,
      Set.mem_univ, Set.mem_Ico, forall_true_left, Fin.forall_fin_two, a, b,
      Matrix.cons_val_zero, Matrix.cons_val_one, and_assoc]
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    (measurableSet_unitCell z).nullMeasurableSet, hpre, Real.volume_pi_Ico,
    Fin.prod_univ_two]
  norm_num [a, b]

private lemma norm_sub_toVec_le_of_mem_unitCell {z : GaussianInt}
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ unitCell z) :
    ‖y - toVec z‖ ≤ Real.sqrt 2 / 2 := by
  simp only [unitCell, Set.mem_ofPred_eq] at hy
  have h0 : (y 0 - z.re) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
  have h1 : (y 1 - z.im) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
  have hsq : ‖y - toVec z‖ ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
    rw [norm_sq_sub_toVec, div_pow, Real.sq_sqrt zero_le_two]
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma area_bounds_normBallFinset {x : ℝ} (hx : 1 ≤ x) :
    Real.pi * (Real.sqrt x - Real.sqrt 2 / 2) ^ 2 ≤ ((normBallFinset x).card : ℝ) ∧
      ((normBallFinset x).card : ℝ) ≤ Real.pi * (Real.sqrt x + Real.sqrt 2 / 2) ^ 2 := by
  let R : ℝ := Real.sqrt x
  have hR1 : 1 ≤ R := Real.one_le_sqrt.mpr hx
  have hRx : R ^ 2 = x := Real.sq_sqrt (zero_le_one.trans hx)
  have hsqrt2_lt : Real.sqrt 2 / 2 < 1 := by
    have hlt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' zero_lt_two]
      norm_num
    linarith
  have hRsub_nonneg : 0 ≤ R - Real.sqrt 2 / 2 := by linarith
  have hRadd_nonneg : 0 ≤ R + Real.sqrt 2 / 2 := by positivity
  let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ z ∈ normBallFinset x, unitCell z
  have hU_sub : U ⊆ Metric.closedBall 0 (R + Real.sqrt 2 / 2) := by
    intro y hy
    simp only [U, Set.mem_iUnion, exists_prop] at hy
    obtain ⟨z, hz, hyz⟩ := hy
    have hz_norm : ‖toVec z‖ ≤ R := by
      have hsq : ‖toVec z‖ ^ 2 ≤ R ^ 2 := by
        rw [norm_sq_toVec, hRx]
        exact mem_normBallFinset.mp hz
      exact le_of_sq_le_sq hsq (by positivity)
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖y‖ = ‖(y - toVec z) + toVec z‖ := by abel_nf
      _ ≤ ‖y - toVec z‖ + ‖toVec z‖ := norm_add_le _ _
      _ ≤ Real.sqrt 2 / 2 + R := add_le_add (norm_sub_toVec_le_of_mem_unitCell hyz) hz_norm
      _ = R + Real.sqrt 2 / 2 := add_comm _ _
  have hsub_U : Metric.closedBall 0 (R - Real.sqrt 2 / 2) ⊆ U := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    let z : GaussianInt := ⟨⌊y 0 + 1 / 2⌋, ⌊y 1 + 1 / 2⌋⟩
    have hyz : y ∈ unitCell z := mem_unitCell_iff_floor.mpr ⟨rfl, rfl⟩
    have hz_norm : ‖toVec z‖ ≤ R := by
      calc ‖toVec z‖ = ‖(toVec z - y) + y‖ := by abel_nf
        _ ≤ ‖toVec z - y‖ + ‖y‖ := norm_add_le _ _
        _ = ‖y - toVec z‖ + ‖y‖ := by rw [norm_sub_rev]
        _ ≤ Real.sqrt 2 / 2 + (R - Real.sqrt 2 / 2) :=
            add_le_add (norm_sub_toVec_le_of_mem_unitCell hyz) hy
        _ = R := by ring
    have hz_ball : z ∈ normBallFinset x := by
      rw [mem_normBallFinset, ← norm_sq_toVec, ← hRx]
      exact pow_le_pow_left₀ (_root_.norm_nonneg _) hz_norm 2
    exact Set.mem_biUnion hz_ball hyz
  have hvol_U : MeasureTheory.volume U = ((normBallFinset x).card : ENNReal) := by
    rw [MeasureTheory.measure_biUnion_finset
      (unitCell_pairwiseDisjoint.subset (Set.subset_univ _)) (fun z _ ↦ measurableSet_unitCell z)]
    simp [volume_unitCell]
  have hvol_ball (r : ℝ) (hr : 0 ≤ r) :
      MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) =
        ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (pow_nonneg hr 2), mul_comm (r ^ 2) Real.pi]
  have hle1 : ENNReal.ofReal (Real.pi * (R - Real.sqrt 2 / 2) ^ 2) ≤
      ((normBallFinset x).card : ENNReal) := by
    rw [← hvol_ball (R - Real.sqrt 2 / 2) hRsub_nonneg, ← hvol_U]
    exact MeasureTheory.measure_mono hsub_U
  have hle2 : ((normBallFinset x).card : ENNReal) ≤
      ENNReal.ofReal (Real.pi * (R + Real.sqrt 2 / 2) ^ 2) := by
    rw [← hvol_U, ← hvol_ball (R + Real.sqrt 2 / 2) hRadd_nonneg]
    exact MeasureTheory.measure_mono hU_sub
  have hcard_eq : ((normBallFinset x).card : ENNReal) =
      ENNReal.ofReal ((normBallFinset x).card : ℝ) :=
    (ENNReal.ofReal_natCast (normBallFinset x).card).symm
  rw [hcard_eq] at hle1 hle2
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hle1,
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle2⟩

/-- **Gauss's Circle Theorem (sharp geometric form)**: for every real $x \ge 1$,
$\left|\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le x\} - \pi x\right| \le
\pi (\sqrt{2} + \tfrac{1}{2}) \sqrt{x}$. -/
theorem abs_card_normBallFinset_sub_pi_mul_le_sharp {x : ℝ} (hx : 1 ≤ x) :
    |((normBallFinset x).card : ℝ) - Real.pi * x| ≤
      Real.pi * (Real.sqrt 2 + 1 / 2) * Real.sqrt x := by
  obtain ⟨hlo, hhi⟩ := area_bounds_normBallFinset hx
  have hRx : Real.sqrt x ^ 2 = x := Real.sq_sqrt (zero_le_one.trans hx)
  have hR1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hpi : 0 ≤ Real.pi := Real.pi_nonneg
  have hexp_lo : Real.pi * (Real.sqrt x - Real.sqrt 2 / 2) ^ 2 =
      Real.pi * x - Real.pi * Real.sqrt 2 * Real.sqrt x + Real.pi / 2 := by
    calc Real.pi * (Real.sqrt x - Real.sqrt 2 / 2) ^ 2
        = Real.pi * (Real.sqrt x ^ 2 - Real.sqrt 2 * Real.sqrt x + (Real.sqrt 2 / 2) ^ 2) := by
          ring
      _ = Real.pi * (x - Real.sqrt 2 * Real.sqrt x + 1 / 2) := by
          rw [hRx, div_pow, Real.sq_sqrt zero_le_two]; ring_nf
      _ = Real.pi * x - Real.pi * Real.sqrt 2 * Real.sqrt x + Real.pi / 2 := by ring
  have hexp_hi : Real.pi * (Real.sqrt x + Real.sqrt 2 / 2) ^ 2 =
      Real.pi * x + Real.pi * Real.sqrt 2 * Real.sqrt x + Real.pi / 2 := by
    calc Real.pi * (Real.sqrt x + Real.sqrt 2 / 2) ^ 2
        = Real.pi * (Real.sqrt x ^ 2 + Real.sqrt 2 * Real.sqrt x + (Real.sqrt 2 / 2) ^ 2) := by
          ring
      _ = Real.pi * (x + Real.sqrt 2 * Real.sqrt x + 1 / 2) := by
          rw [hRx, div_pow, Real.sq_sqrt zero_le_two]; ring_nf
      _ = Real.pi * x + Real.pi * Real.sqrt 2 * Real.sqrt x + Real.pi / 2 := by ring
  have hhalf : Real.pi / 2 ≤ Real.pi * (1 / 2) * Real.sqrt x := by
    calc Real.pi / 2 = Real.pi * (1 / 2) * 1 := by ring
      _ ≤ Real.pi * (1 / 2) * Real.sqrt x := by gcongr
  rw [abs_le]
  constructor <;> linarith

/-- **Gauss's Circle Theorem (explicit constant $7$)**: for every real $x \ge 1$,
$\left|\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le x\} - \pi x\right| \le 7 \sqrt{x}$. -/
theorem abs_card_normBallFinset_sub_pi_mul_le_seven {x : ℝ} (hx : 1 ≤ x) :
    |((normBallFinset x).card : ℝ) - Real.pi * x| ≤ 7 * Real.sqrt x := by
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hconst : Real.pi * (Real.sqrt 2 + 1 / 2) ≤ 7 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_nonneg]
  exact (abs_card_normBallFinset_sub_pi_mul_le_sharp hx).trans
    (mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg x))

/-- **Gauss's Circle Theorem (`IsBigO` form)**:
$\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le x\} - \pi x = O(\sqrt{x})$ as $x \to \infty$. -/
theorem isBigO_card_normBallFinset_sub_pi_mul :
    (fun x : ℝ ↦ ((normBallFinset x).card : ℝ) - Real.pi * x) =O[Filter.atTop] Real.sqrt :=
  Asymptotics.isBigO_iff.mpr ⟨7, (Filter.eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x)] using
      abs_card_normBallFinset_sub_pi_mul_le_seven hx⟩

/-! ### Non-vacuity and concrete evaluations -/

/-- Concrete shell count at $k = 5$: $\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) = 5\} = 8$. -/
private theorem card_normShellFinset_five : (normShellFinset 5).card = 8 := by
  have h := card_normShellFinset_eq_four_mul_sum_divisors_χ₄ (k := 5) (by decide)
  have hdiv : (5 : ℕ).divisors = {1, 5} := by decide
  rw [hdiv, Finset.sum_pair (by decide)] at h
  have h1 : ZMod.χ₄ (1 : ℕ) = 1 := ZMod.χ₄_nat_one_mod_four (by decide)
  have h5 : ZMod.χ₄ (5 : ℕ) = 1 := ZMod.χ₄_nat_one_mod_four (by decide)
  rw [h1, h5] at h
  omega

/-- Concrete norm-ball count at $x = 0$:
$\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le 0\} = 1$. -/
theorem card_normBallFinset_zero : (normBallFinset 0).card = 1 := by
  have h := card_normBallFinset_eq_one_add_four_mul_sum_χ₄ (x := 0) le_rfl
  simp only [Nat.floor_zero, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty,
    mul_zero, add_zero] at h
  omega

/-- Concrete norm-ball count at $x = 1$:
$\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le 1\} = 5$. -/
theorem card_normBallFinset_one : (normBallFinset 1).card = 5 := by
  have h := card_normBallFinset_eq_one_add_four_mul_sum_χ₄ (x := 1) zero_le_one
  have hfl : ⌊(1 : ℝ)⌋₊ = 1 := Nat.floor_one
  rw [hfl, Finset.Icc_self, Finset.sum_singleton, ZMod.χ₄_nat_one_mod_four (by decide)] at h
  norm_num at h
  omega

/-- Concrete norm-ball count at $x = 2$:
$\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le 2\} = 9$. -/
theorem card_normBallFinset_two : (normBallFinset 2).card = 9 := by
  have h := card_normBallFinset_eq_one_add_four_mul_sum_χ₄ (x := 2) (by norm_num)
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := Nat.floor_ofNat (n := 2)
  have h1 : ZMod.χ₄ (1 : ℕ) = 1 := ZMod.χ₄_nat_one_mod_four (by decide)
  have h2 : ZMod.χ₄ (2 : ℕ) = 0 := by rw [ZMod.χ₄_nat_eq_if_mod_four]; decide
  rw [hfl, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide), h1, h2] at h
  norm_num at h
  omega

end GaussianInt
