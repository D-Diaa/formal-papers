module

public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.Hermite
public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.HermiteEigen

import PaperLib.Analysis.ODE.CrumDarboux
import PaperLib.Analysis.ODE.Sturm
import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.HermiteNodal
import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.HermiteSimpleRoots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.Polynomial

/-!
# General Krein–Adler Real-Line Positivity and Unconditional Orthogonality

Proves the general higher-rank Krein–Adler theorem for all even (Krein–Adler) partitions
`Polynomial.IsEvenPartition lam` via Sturm–Picone interlacing, Courant's nodal-domain upper bound
(`HermiteNodal`), simple real-root spectral sign laws (`HermiteSimpleRoots`), and Sylvester–Jacobi
Wronskian reduction: every even-partition denominator polynomial `H_λ^ℝ` is strictly positive
everywhere on `ℝ`.

As direct consequences, we establish unconditional `L¹`-integrability and weighted
`L²`-orthogonality of exceptional Hermite polynomials for arbitrary even partitions without
requiring any external nonvanishing hypothesis, together with length-4 (`[1, 1, 1, 1]`,
`|λ| = 4`) and non-rectangular length-4 (`[2, 2, 1, 1]`, `|λ| = 6`) concrete examples.

## Main declarations

* `Polynomial.exceptionalHermiteDenomPolyR_pos_of_isEvenPartition`,
  `Polynomial.exceptionalHermiteDenomPolyR_ne_zero_of_isEvenPartition`: strict positivity and
  nonvanishing of `H_λ^ℝ` on `ℝ` for every even partition `lam`.
* `Polynomial.integrable_poly_mul_exceptionalHermiteWeight_of_isEvenPartition`,
  `Polynomial.integrable_exceptionalHermite_mul_weight_of_isEvenPartition`,
  `Polynomial.integral_exceptionalHermiteBySeed_mul_weight_eq_zero_of_isEvenPartition`,
  `Polynomial.integral_exceptionalHermite_mul_weight_eq_zero_of_isEvenPartition`: unconditional
  integrability and weighted `L²`-orthogonality for every even partition `lam`.
* `Polynomial.exceptionalHermiteDenomPolyR_one_one_one_one_pos`,
  `Polynomial.exceptionalHermiteDenomPolyR_two_two_one_one_pos`,
  `Polynomial.integral_exceptionalHermite_one_one_one_one_mul_weight_eq_zero`: concrete length-4
  (`|λ| = 4` and `|λ| = 6`) Krein–Adler corollaries.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped ContDiff Matrix Nat Topology

namespace Polynomial

/-! ### 1. Wronskian Asymptotics, Sturm Interlacing, and Pair Wronskian Positivity -/

section InterlacingAndWronskianPositivity

private def nonSeed (lam : List ℕ) (k : ℕ) : Prop :=
  k ∉ Set.range (partitionSeedDeg lam)

private lemma infinite_nonSeed (lam : List ℕ) : (Set.ofPred (nonSeed lam)).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
  let M := (Finset.univ.image (partitionSeedDeg lam)).sup id + n + 1
  refine ⟨M, ?_, by omega⟩
  rintro ⟨j, hj⟩
  have hle : partitionSeedDeg lam j ≤ (Finset.univ.image (partitionSeedDeg lam)).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  omega

private lemma count_nonSeed_nth (lam : List ℕ)
    [DecidablePred fun k ↦ k ∉ Set.range (partitionSeedDeg lam)] (K : ℕ) :
    ((Finset.range (Nat.nth (nonSeed lam) K)).filter
      fun k ↦ k ∉ Set.range (partitionSeedDeg lam)).card = K := by
  classical
  convert (Nat.count_eq_card_filter_range (nonSeed lam)
    (Nat.nth (nonSeed lam) K)).symm.trans (Nat.count_nth_of_infinite (infinite_nonSeed lam) K)
  exact Iff.rfl

private lemma contDiff_exp_neg_half_sq''' : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) :=
  Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2)

private lemma contDiff_poly_eval''' (p : ℝ[X]) : ContDiff ℝ ⊤ (fun t : ℝ ↦ p.eval t) := by
  rw [show (fun t : ℝ ↦ p.eval t) = fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * t ^ i from _root_.funext fun t ↦ p.eval_eq_sum_range t]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private lemma continuous_darbouxPotential_denomPolyR'' {lam : List ℕ}
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0) :
    Continuous (ODE.darbouxPotential (fun t ↦ t ^ 2 + 2 * (lam.length : ℝ))
      (fun t ↦ (exceptionalHermiteDenomPolyR lam).eval t)) := by
  let H := exceptionalHermiteDenomPolyR lam
  have hH_cd : ContDiff ℝ ⊤ (fun t : ℝ ↦ H.eval t) := contDiff_poly_eval''' H
  have hdH : deriv (fun t : ℝ ↦ H.eval t) = fun t ↦ H.derivative.eval t :=
    _root_.funext fun t ↦ (H.hasDerivAt t).deriv
  have hddH : deriv (deriv (fun t : ℝ ↦ H.eval t)) = fun t ↦ H.derivative.derivative.eval t := by
    rw [hdH]
    exact _root_.funext fun t ↦ (H.derivative.hasDerivAt t).deriv
  have heq : ODE.darbouxPotential (fun t ↦ t ^ 2 + 2 * (lam.length : ℝ)) (fun t ↦ H.eval t) =
      fun x ↦ x ^ 2 + 2 * (lam.length : ℝ) -
        2 * ((H.derivative.derivative.eval x * H.eval x - (H.derivative.eval x) ^ 2) /
          (H.eval x) ^ 2) := by
    ext x
    rw [ODE.darbouxPotential_def, ODE.deriv_deriv_log_abs (hH_cd.contDiffAt.of_le le_top) (hH x),
      hddH, hdH]
  rw [heq]
  have hc0 : Continuous (fun x : ℝ ↦ H.eval x) := hH_cd.continuous
  have hc1 : Continuous (fun x : ℝ ↦ H.derivative.eval x) :=
    (contDiff_poly_eval''' _).continuous
  have hc2 : Continuous (fun x : ℝ ↦ H.derivative.derivative.eval x) :=
    (contDiff_poly_eval''' _).continuous
  exact ((continuous_pow 2).add continuous_const).sub
    (continuous_const.mul (((hc2.mul hc0).sub (hc1.pow 2)).div (hc0.pow 2)
      (fun x ↦ pow_ne_zero 2 (hH x))))

private lemma hasDerivAt_wronskian_eigen {lam : List ℕ} (hlam : IsDecreasingPartition lam)
    (hH : ∀ t : ℝ, (exceptionalHermiteDenomPolyR lam).eval t ≠ 0) (u v : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ ODE.analyticWronskian
        ![exceptionalHermiteEigen lam u, exceptionalHermiteEigen lam v] t)
      (-2 * ((v : ℝ) - u) * exceptionalHermiteEigen lam u x *
        exceptionalHermiteEigen lam v x) x := by
  let φu := exceptionalHermiteEigen lam u
  let φv := exceptionalHermiteEigen lam v
  have hcdu : ContDiff ℝ ∞ φu := contDiff_exceptionalHermiteEigen hH u
  have hcdv : ContDiff ℝ ∞ φv := contDiff_exceptionalHermiteEigen hH v
  have hu : HasDerivAt φu (deriv φu x) x := (hcdu.differentiable (by simp) x).hasDerivAt
  have hdu : HasDerivAt (deriv φu) (deriv (deriv φu) x) x :=
    ((contDiff_infty_iff_deriv.mp hcdu).2.differentiable (by simp) x).hasDerivAt
  have hv : HasDerivAt φv (deriv φv x) x := (hcdv.differentiable (by simp) x).hasDerivAt
  have hdv : HasDerivAt (deriv φv) (deriv (deriv φv) x) x :=
    ((contDiff_infty_iff_deriv.mp hcdv).2.differentiable (by simp) x).hasDerivAt
  have heu := schrodingerOp_exceptionalHermiteEigen hlam u (hH x)
  have hev := schrodingerOp_exceptionalHermiteEigen hlam v (hH x)
  rw [ODE.schrodingerOp_def] at heu hev
  refine (((hu.fun_mul hdv).fun_sub (hdu.fun_mul hv)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ ODE.analyticWronskian_pair φu φv t)).congr_deriv ?_
  linear_combination -φu x * hev + φv x * heu

private lemma wronskian_eigen_eq_exp_div_sq_mul {lam : List ℕ}
    (hH : ∀ t : ℝ, (exceptionalHermiteDenomPolyR lam).eval t ≠ 0) (u v : ℕ) (x : ℝ) :
    ODE.analyticWronskian ![exceptionalHermiteEigen lam u, exceptionalHermiteEigen lam v] x =
      (Real.exp (-x ^ 2) / ((exceptionalHermiteDenomPolyR lam).eval x) ^ 2) *
        ODE.analyticWronskian
          ![fun t ↦ (exceptionalHermitePolyBySeedR lam u).eval t,
            fun t ↦ (exceptionalHermitePolyBySeedR lam v).eval t] x := by
  let H := exceptionalHermiteDenomPolyR lam
  let Pu := exceptionalHermitePolyBySeedR lam u
  let Pv := exceptionalHermitePolyBySeedR lam v
  let S : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2) / H.eval t
  let f : Fin 2 → ℝ → ℝ := ![fun t ↦ Pu.eval t, fun t ↦ Pv.eval t]
  have hS : ContDiffAt ℝ 2 S x :=
    ((contDiff_exp_neg_half_sq'''.div (contDiff_poly_eval''' H) hH).contDiffAt.of_le le_top)
  have hf : ∀ j : Fin 2, ContDiffAt ℝ 2 (f j) x := fun j ↦ by
    fin_cases j
    · exact (contDiff_poly_eval''' Pu).contDiffAt.of_le le_top
    · exact (contDiff_poly_eval''' Pv).contDiffAt.of_le le_top
  have hfn : (fun j t ↦ S t * f j t) =
      ![exceptionalHermiteEigen lam u, exceptionalHermiteEigen lam v] := by
    ext j t
    fin_cases j <;> simp [f, S, exceptionalHermiteEigen_def, H, Pu, Pv] <;> ring
  have hmul := ODE.analyticWronskian_mul_left hS hf
  rw [hfn] at hmul
  rw [hmul]
  congr 1
  dsimp only [S]
  rw [div_pow, sq, ← Real.exp_add]
  congr 2
  ring

private lemma exists_pos_le_eval_sq_of_forall_ne_zero' {H : ℝ[X]}
    (hH : ∀ r : ℝ, H.eval r ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, c ≤ (H.eval r) ^ 2 := by
  obtain ⟨r₀, hr₀⟩ := H.exists_forall_norm_le
  refine ⟨(H.eval r₀) ^ 2, sq_pos_of_ne_zero (hH r₀), fun r ↦ ?_⟩
  have hle : |H.eval r₀| ≤ |H.eval r| := by simpa [Real.norm_eq_abs] using hr₀ r
  rw [← sq_abs (H.eval r₀), ← sq_abs (H.eval r)]
  exact sq_le_sq' (by linarith [abs_nonneg (H.eval r₀)]) hle

private lemma tendsto_eval_mul_exp_neg_sq_atTop' (Q : ℝ[X]) :
    Tendsto (fun t : ℝ ↦ Q.eval t * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa [add_mul] using hp.add hq
  | monomial n c =>
    have hpow : Tendsto (fun t : ℝ ↦ t ^ n * Real.exp (-t ^ 2)) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun t : ℝ ↦ t ^ n * Real.exp (-t)) (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) n),
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          (pow_nonneg (by linarith) n)) (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
    simpa [mul_assoc] using hpow.const_mul c

private lemma tendsto_eval_mul_exp_neg_sq_atBot' (Q : ℝ[X]) :
    Tendsto (fun t : ℝ ↦ Q.eval t * Real.exp (-t ^ 2)) atBot (𝓝 0) := by
  have h := (tendsto_eval_mul_exp_neg_sq_atTop' (Q.comp (-X))).comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using h

private lemma wronskian_eigen_bound {lam : List ℕ}
    (hH : ∀ t : ℝ, (exceptionalHermiteDenomPolyR lam).eval t ≠ 0) (u v : ℕ) :
    let Pu := exceptionalHermitePolyBySeedR lam u
    let Pv := exceptionalHermitePolyBySeedR lam v
    let Q := Pu * Pv.derivative - Pu.derivative * Pv
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ,
      ‖ODE.analyticWronskian
          ![exceptionalHermiteEigen lam u, exceptionalHermiteEigen lam v] t‖ ≤
        c⁻¹ * ‖Q.eval t * Real.exp (-t ^ 2)‖ := by
  intro Pu Pv Q
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_eval_sq_of_forall_ne_zero' hH
  refine ⟨c, hc_pos, fun t ↦ ?_⟩
  have hpoly : ODE.analyticWronskian ![fun s ↦ Pu.eval s, fun s ↦ Pv.eval s] t = Q.eval t := by
    rw [ODE.analyticWronskian_pair, (Pv.hasDerivAt t).deriv, (Pu.hasDerivAt t).deriv]
    simp [Q]
  rw [wronskian_eigen_eq_exp_div_sq_mul hH u v t, hpoly]
  have hsq_pos : 0 < ((exceptionalHermiteDenomPolyR lam).eval t) ^ 2 := sq_pos_of_ne_zero (hH t)
  have heq : (Real.exp (-t ^ 2) / ((exceptionalHermiteDenomPolyR lam).eval t) ^ 2) * Q.eval t =
      (Q.eval t * Real.exp (-t ^ 2)) / ((exceptionalHermiteDenomPolyR lam).eval t) ^ 2 := by ring
  rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hsq_pos,
    ← Real.norm_eq_abs (Q.eval t * Real.exp (-t ^ 2)), div_eq_mul_inv, mul_comm c⁻¹ _]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hc_pos (hc_le t)) (norm_nonneg _)

private lemma tendsto_wronskian_eigen_atTop {lam : List ℕ}
    (hH : ∀ t : ℝ, (exceptionalHermiteDenomPolyR lam).eval t ≠ 0) (u v : ℕ) :
    Tendsto (fun t ↦ ODE.analyticWronskian
        ![exceptionalHermiteEigen lam u, exceptionalHermiteEigen lam v] t)
      atTop (𝓝 0) := by
  let Pu := exceptionalHermitePolyBySeedR lam u
  let Pv := exceptionalHermitePolyBySeedR lam v
  let Q := Pu * Pv.derivative - Pu.derivative * Pv
  obtain ⟨c, _, hc_bd⟩ := wronskian_eigen_bound hH u v
  exact squeeze_zero_norm hc_bd (by
    simpa only [norm_zero, mul_zero] using
      (tendsto_eval_mul_exp_neg_sq_atTop' Q).norm.const_mul c⁻¹)

private lemma tendsto_wronskian_eigen_atBot {lam : List ℕ}
    (hH : ∀ t : ℝ, (exceptionalHermiteDenomPolyR lam).eval t ≠ 0) (u v : ℕ) :
    Tendsto (fun t ↦ ODE.analyticWronskian
        ![exceptionalHermiteEigen lam u, exceptionalHermiteEigen lam v] t)
      atBot (𝓝 0) := by
  let Pu := exceptionalHermitePolyBySeedR lam u
  let Pv := exceptionalHermitePolyBySeedR lam v
  let Q := Pu * Pv.derivative - Pu.derivative * Pv
  obtain ⟨c, _, hc_bd⟩ := wronskian_eigen_bound hH u v
  exact squeeze_zero_norm hc_bd (by
    simpa only [norm_zero, mul_zero] using
      (tendsto_eval_mul_exp_neg_sq_atBot' Q).norm.const_mul c⁻¹)

private lemma pos_on_Iic_of_strictMonoOn_tendsto_atBot {f : ℝ → ℝ} {b : ℝ}
    (hmono : StrictMonoOn f (Iic b)) (htend : Tendsto f atBot (𝓝 0)) {x : ℝ} (hx : x ≤ b) :
    0 < f x := by
  have hnonneg : ∀ y ≤ b, 0 ≤ f y := fun y hy ↦
    le_of_tendsto htend (eventually_le_atBot y |>.mono fun z hz ↦
      (hmono.monotoneOn (hz.trans hy) hy hz))
  exact lt_of_le_of_lt (hnonneg (x - 1) (by linarith))
    (hmono (by linarith : x - 1 ≤ b) hx (by linarith))

private lemma pos_on_Ici_of_strictAntiOn_tendsto_atTop {f : ℝ → ℝ} {a : ℝ}
    (hanti : StrictAntiOn f (Ici a)) (htend : Tendsto f atTop (𝓝 0)) {x : ℝ} (hx : a ≤ x) :
    0 < f x := by
  have hnonneg : ∀ y, a ≤ y → 0 ≤ f y := fun y hy ↦
    le_of_tendsto htend (eventually_ge_atTop y |>.mono fun z hz ↦
      (hanti.antitoneOn hy (hy.trans hz) hz))
  exact lt_of_le_of_lt (hnonneg (x + 1) (by linarith))
    (hanti hx (by linarith : a ≤ x + 1) (by linarith))

private lemma roots_toFinset_card_le_nonSeed {lam : List ℕ} (hlam : IsEvenPartition lam)
    (hH : ∀ t : ℝ, (exceptionalHermiteDenomPolyR lam).eval t ≠ 0) (K : ℕ) :
    (exceptionalHermitePolyBySeedR lam (Nat.nth (nonSeed lam) K)).roots.toFinset.card ≤ K := by
  classical
  have hdec := ((isEvenPartition_iff lam).mp hlam).1
  let m := Nat.nth (nonSeed lam) K
  have hm : m ∉ Set.range (partitionSeedDeg lam) :=
    Nat.nth_mem_of_infinite (infinite_nonSeed lam) K
  have hcard := exceptionalHermiteEigen_nodal_card_le hdec hH hm
    (S := (exceptionalHermitePolyBySeedR lam m).roots.toFinset) fun z hz ↦ by
      have hp_ne : exceptionalHermitePolyBySeedR lam m ≠ 0 :=
        exceptionalHermitePolyBySeedR_ne_zero hdec hm
      have hrt : (exceptionalHermitePolyBySeedR lam m).eval z = 0 :=
        (mem_roots hp_ne).mp (Multiset.mem_toFinset.mp hz)
      simp [exceptionalHermiteEigen_def, hrt]
  have hcnt : ((Finset.range m).filter fun k ↦ k ∉ Set.range (partitionSeedDeg lam)).card = K :=
    by convert count_nonSeed_nth lam K
  exact hcard.trans_eq hcnt

private lemma eigen_eq_zero_iff_mem_roots {lam : List ℕ}
    (hlam : IsDecreasingPartition lam)
    (hH : ∀ t : ℝ, (exceptionalHermiteDenomPolyR lam).eval t ≠ 0)
    {m : ℕ} (hm : m ∉ Set.range (partitionSeedDeg lam)) (x : ℝ) :
    exceptionalHermiteEigen lam m x = 0 ↔
      x ∈ (exceptionalHermitePolyBySeedR lam m).roots.toFinset := by
  have hp_ne := exceptionalHermitePolyBySeedR_ne_zero hlam hm
  rw [exceptionalHermiteEigen_def, Multiset.mem_toFinset, mem_roots hp_ne, IsRoot]
  constructor
  · intro hx
    rcases div_eq_zero_iff.mp hx with hnum | hden
    · exact (mul_eq_zero.mp hnum).resolve_left (Real.exp_ne_zero _)
    · exact absurd hden (hH x)
  · intro hx
    simp [hx]

private lemma eq_prod_roots_mul_pos_of_nonSeed {lam : List ℕ} (hlam : IsEvenPartition lam)
    (hH_pos : ∀ t : ℝ, 0 < (exceptionalHermiteDenomPolyR lam).eval t) (K : ℕ) :
    let m := Nat.nth (nonSeed lam) K
    let P := exceptionalHermitePolyBySeedR lam m
    let Z := P.roots.toFinset
    let R := P /ₘ ∏ r ∈ Z, (X - C r)
    P = (∏ r ∈ Z, (X - C r)) * R ∧ P.natDegree = Z.card + R.natDegree ∧
      (∀ x : ℝ, 0 < R.eval x) ∧ Even R.natDegree := by
  have hdec := ((isEvenPartition_iff lam).mp hlam).1
  have hH : ∀ t : ℝ, (exceptionalHermiteDenomPolyR lam).eval t ≠ 0 := fun t ↦ (hH_pos t).ne'
  let m := Nat.nth (nonSeed lam) K
  have hm : nonSeed lam m := Nat.nth_mem_of_infinite (infinite_nonSeed lam) K
  exact eq_prod_roots_mul_pos_of_simple
    (exceptionalHermitePolyBySeedR_ne_zero hdec hm)
    (leadingCoeff_exceptionalHermitePolyBySeedR_pos_of_isEvenPartition hlam hm)
    fun r hr ↦ exceptionalHermitePolyBySeedR_derivative_ne_zero_of_root hdec hH hm hr

private lemma roots_toFinset_parity_of_isEvenPartition {lam : List ℕ} (hlam : IsEvenPartition lam)
    (hH_pos : ∀ t : ℝ, 0 < (exceptionalHermiteDenomPolyR lam).eval t) (K : ℕ) :
    let Z := (exceptionalHermitePolyBySeedR lam (Nat.nth (nonSeed lam) K)).roots.toFinset
    Z.card % 2 = K % 2 := by
  classical
  let m := Nat.nth (nonSeed lam) K
  have hm : nonSeed lam m := Nat.nth_mem_of_infinite (infinite_nonSeed lam) K
  let P := exceptionalHermitePolyBySeedR lam m
  obtain ⟨_, hdeg_split, _, hev_R⟩ := eq_prod_roots_mul_pos_of_nonSeed hlam hH_pos K
  have hev_sub := even_natDegree_sub_nonSeed_count hlam hm
  have hcnt : ((Finset.range m).filter fun k ↦ k ∉ Set.range (partitionSeedDeg lam)).card = K :=
    by convert count_nonSeed_nth lam K
  rw [hcnt] at hev_sub
  obtain ⟨hKle, ⟨a, ha⟩⟩ := hev_sub
  obtain ⟨b, hb⟩ := hev_R
  dsimp only at hdeg_split hb ha ⊢
  have hdeg' : (exceptionalHermitePolyBySeedR lam m).natDegree =
      P.roots.toFinset.card +
        (exceptionalHermitePolyBySeedR lam m /ₘ
          ∏ r ∈ P.roots.toFinset, (X - C r)).natDegree := hdeg_split
  have hb' :
      (exceptionalHermitePolyBySeedR lam m /ₘ
        ∏ r ∈ P.roots.toFinset, (X - C r)).natDegree = b + b := hb
  have ha' : (exceptionalHermitePolyBySeedR lam m).natDegree - K = a + a := ha
  change P.roots.toFinset.card % 2 = K % 2
  have heq : P.roots.toFinset.card + 2 * b = K + 2 * a := by omega
  omega

private lemma eigen_sign_atBot_of_nonSeed {lam : List ℕ} (hlam : IsEvenPartition lam)
    (hH_pos : ∀ t : ℝ, 0 < (exceptionalHermiteDenomPolyR lam).eval t) (K : ℕ) :
    ∃ M : ℝ, ∀ x < M,
      0 < (-1 : ℝ) ^ K * exceptionalHermiteEigen lam (Nat.nth (nonSeed lam) K) x := by
  let Z := (exceptionalHermitePolyBySeedR lam (Nat.nth (nonSeed lam) K)).roots.toFinset
  obtain ⟨hPR, _, hR_pos, _⟩ := eq_prod_roots_mul_pos_of_nonSeed hlam hH_pos K
  have hpar : Z.card % 2 = K % 2 := roots_toFinset_parity_of_isEvenPartition hlam hH_pos K
  have hpow_eq : (-1 : ℝ) ^ Z.card = (-1 : ℝ) ^ K := by
    rcases Nat.even_or_odd K with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hevZ : Even Z.card := Nat.even_iff.mpr (by omega)
      rw [hevZ.neg_one_pow, (show Even K from ⟨t, by omega⟩).neg_one_pow]
    · have hoddZ : Odd Z.card := Nat.odd_iff.mpr (by omega)
      rw [hoddZ.neg_one_pow, (show Odd K from ⟨t, by omega⟩).neg_one_pow]
  by_cases hZ0 : Z.card = 0
  · refine ⟨0, fun x _ ↦ ?_⟩
    rw [← hpow_eq, hZ0]
    have h1 := negOnePow_mul_eigen_pos_of_between_roots hH_pos hZ0 rfl hPR hR_pos (le_refl 0)
      (x := x) (fun i hi ↦ (Nat.not_lt_zero _ hi).elim)
      fun i _ ↦ (Nat.not_lt_zero _ i.isLt).elim
    simpa only [Nat.sub_zero] using h1
  · have hposZ : 0 < Z.card := Nat.pos_of_ne_zero hZ0
    let w := Z.orderEmbOfFin (rfl : Z.card = Z.card)
    refine ⟨w ⟨0, hposZ⟩, fun x hx ↦ ?_⟩
    rw [← hpow_eq]
    refine negOnePow_mul_eigen_pos_of_between_roots hH_pos (rfl : Z.card = Z.card) rfl hPR hR_pos
      (Nat.zero_le _) (x := x) (fun i hi ↦ (Nat.not_lt_zero _ hi).elim) fun i _ ↦ ?_
    exact lt_of_lt_of_le hx (w.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))

private lemma eigen_sign_atTop_of_nonSeed {lam : List ℕ} (hlam : IsEvenPartition lam)
    (hH_pos : ∀ t : ℝ, 0 < (exceptionalHermiteDenomPolyR lam).eval t) (K : ℕ) :
    ∃ M : ℝ, ∀ x, M < x → 0 < exceptionalHermiteEigen lam (Nat.nth (nonSeed lam) K) x := by
  let Z := (exceptionalHermitePolyBySeedR lam (Nat.nth (nonSeed lam) K)).roots.toFinset
  obtain ⟨hPR, _, hR_pos, _⟩ := eq_prod_roots_mul_pos_of_nonSeed hlam hH_pos K
  by_cases hZ0 : Z.card = 0
  · refine ⟨0, fun x _ ↦ ?_⟩
    have h1 := negOnePow_mul_eigen_pos_of_between_roots hH_pos hZ0 rfl hPR hR_pos
      (le_refl 0) (x := x) (fun i hi ↦ (Nat.not_lt_zero _ hi).elim)
      fun i _ ↦ (Nat.not_lt_zero _ i.isLt).elim
    simpa only [Nat.sub_self, pow_zero, one_mul] using h1
  · have hposZ : 0 < Z.card := Nat.pos_of_ne_zero hZ0
    let w := Z.orderEmbOfFin (rfl : Z.card = Z.card)
    refine ⟨w ⟨Z.card - 1, Nat.sub_lt hposZ Nat.zero_lt_one⟩, fun x hx ↦ ?_⟩
    have h1 := negOnePow_mul_eigen_pos_of_between_roots hH_pos (rfl : Z.card = Z.card) rfl hPR
      hR_pos (le_refl Z.card) (x := x) (fun i _ ↦ lt_of_le_of_lt
        (w.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))) hx)
      (fun i hi ↦ absurd hi (not_le_of_gt i.isLt))
    simpa only [Nat.sub_self, pow_zero, one_mul] using h1

private lemma pos_of_continuous_ne_zero_Iio {f : ℝ → ℝ} {b : ℝ}
    (hf : Continuous f) (hne : ∀ x < b, f x ≠ 0) (hex : ∃ x₀ < b, 0 < f x₀) :
    ∀ x < b, 0 < f x := by
  obtain ⟨x₀, hx₀b, hfx₀⟩ := hex
  intro x hxb
  by_contra hxle
  have hfx_neg : f x < 0 := lt_of_le_of_ne (not_lt.mp hxle) (hne x hxb)
  rcases le_total x x₀ with hxx₀ | hx₀x
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hxx₀ hf.continuousOn ⟨hfx_neg.le, hfx₀.le⟩
    exact hne t (lt_of_le_of_lt ht.2 hx₀b) hft
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hx₀x hf.continuousOn ⟨hfx_neg.le, hfx₀.le⟩
    exact hne t (lt_of_le_of_lt ht.2 hxb) hft

private lemma pos_of_continuous_ne_zero_Ioi {f : ℝ → ℝ} {a : ℝ}
    (hf : Continuous f) (hne : ∀ x, a < x → f x ≠ 0) (hex : ∃ x₀, a < x₀ ∧ 0 < f x₀) :
    ∀ x, a < x → 0 < f x := by
  obtain ⟨x₀, hax₀, hfx₀⟩ := hex
  intro x hax
  by_contra hxle
  have hfx_neg : f x < 0 := lt_of_le_of_ne (not_lt.mp hxle) (hne x hax)
  rcases le_total x₀ x with hx₀x | hxx₀
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hx₀x hf.continuousOn ⟨hfx_neg.le, hfx₀.le⟩
    exact hne t (lt_of_lt_of_le hax₀ ht.1) hft
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hxx₀ hf.continuousOn ⟨hfx_neg.le, hfx₀.le⟩
    exact hne t (lt_of_lt_of_le hax ht.1) hft

private lemma le_of_forall_lt_pos {f : ℝ → ℝ} {b : ℝ} (hf : Continuous f)
    (hpos : ∀ x < b, 0 < f x) : 0 ≤ f b :=
  ge_of_tendsto (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b)))
    (eventually_nhdsWithin_of_forall fun _ hy ↦ (hpos _ (Set.mem_Iio.mp hy)).le)

private lemma le_of_forall_gt_pos {f : ℝ → ℝ} {a : ℝ} (hf : Continuous f)
    (hpos : ∀ x, a < x → 0 < f x) : 0 ≤ f a :=
  ge_of_tendsto (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
    (eventually_nhdsWithin_of_forall fun _ hy ↦ (hpos _ (Set.mem_Ioi.mp hy)).le)

private lemma wronskian_pos_of_pos_on_tails_and_roots {lam : List ℕ}
    (hlam : IsDecreasingPartition lam)
    (hH_pos : ∀ t : ℝ, 0 < (exceptionalHermiteDenomPolyR lam).eval t)
    {u v : ℕ} (huv : u < v)
    (hm_u : u ∉ Set.range (partitionSeedDeg lam)) (hm_v : v ∉ Set.range (partitionSeedDeg lam))
    {a b : ℝ} (hab : a ≤ b)
    (hleft : ∀ x ≤ a, 0 < ODE.analyticWronskian
      ![exceptionalHermiteEigen lam u, exceptionalHermiteEigen lam v] x)
    (hright : ∀ x, b ≤ x → 0 < ODE.analyticWronskian
      ![exceptionalHermiteEigen lam u, exceptionalHermiteEigen lam v] x)
    (hzeros_u : ∀ x ∈ (exceptionalHermitePolyBySeedR lam u).roots.toFinset,
      0 < ODE.analyticWronskian ![exceptionalHermiteEigen lam u, exceptionalHermiteEigen lam v] x)
    (hzeros_v : ∀ x ∈ (exceptionalHermitePolyBySeedR lam v).roots.toFinset,
      0 < ODE.analyticWronskian ![exceptionalHermiteEigen lam u, exceptionalHermiteEigen lam v] x) :
    ∀ x : ℝ, 0 < ODE.analyticWronskian
      ![exceptionalHermiteEigen lam u, exceptionalHermiteEigen lam v] x := by
  have hH : ∀ t : ℝ, (exceptionalHermiteDenomPolyR lam).eval t ≠ 0 := fun t ↦ (hH_pos t).ne'
  let φu := exceptionalHermiteEigen lam u
  let φv := exceptionalHermiteEigen lam v
  let W : ℝ → ℝ := fun t ↦ ODE.analyticWronskian ![φu, φv] t
  have hW_deriv : ∀ x : ℝ, HasDerivAt W (-2 * ((v : ℝ) - u) * φu x * φv x) x :=
    fun x ↦ hasDerivAt_wronskian_eigen hlam hH u v x
  have hW_cont : Continuous W := continuous_iff_continuousAt.mpr fun x ↦
    (hW_deriv x).continuousAt
  obtain ⟨x₀, hx₀_icc, hx₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hab) hW_cont.continuousOn
  have hx₀_pos : 0 < W x₀ := by
    by_cases hxa : x₀ = a
    · exact hxa ▸ hleft a le_rfl
    · by_cases hxb : x₀ = b
      · exact hxb ▸ hright b le_rfl
      · have hx₀_ioo : x₀ ∈ Ioo a b :=
          ⟨lt_of_le_of_ne hx₀_icc.1 (Ne.symm hxa), lt_of_le_of_ne hx₀_icc.2 hxb⟩
        have hloc : IsLocalMin W x₀ := hx₀_min.isLocalMin (Icc_mem_nhds hx₀_ioo.1 hx₀_ioo.2)
        have hd0 : deriv W x₀ = 0 := hloc.deriv_eq_zero
        rw [(hW_deriv x₀).deriv] at hd0
        have hcoef : (-2 : ℝ) * ((v : ℝ) - u) ≠ 0 := by
          have : (u : ℝ) < v := Nat.cast_lt.mpr huv
          linarith
        have hprod0 : φu x₀ * φv x₀ = 0 := by
          have : (-2 * ((v : ℝ) - u)) * (φu x₀ * φv x₀) = 0 := by linear_combination hd0
          exact (mul_eq_zero.mp this).resolve_left hcoef
        rcases mul_eq_zero.mp hprod0 with hu0 | hv0
        · exact hzeros_u x₀ ((eigen_eq_zero_iff_mem_roots hlam hH hm_u x₀).mp hu0)
        · exact hzeros_v x₀ ((eigen_eq_zero_iff_mem_roots hlam hH hm_v x₀).mp hv0)
  intro x
  rcases le_total x a with hxa | hax
  · exact hleft x hxa
  · rcases le_total b x with hbx | hxb
    · exact hright x hbx
    · exact lt_of_lt_of_le hx₀_pos (hx₀_min ⟨hax, hxb⟩)

private lemma mul_neg_of_negOnePow_pos {K : ℕ} {a b : ℝ}
    (ha : 0 < (-1 : ℝ) ^ K * a) (hb : 0 < (-1 : ℝ) ^ (K + 1) * b) :
    a * b < 0 := by
  have hm : 0 < ((-1 : ℝ) ^ K * a) * ((-1 : ℝ) ^ (K + 1) * b) := mul_pos ha hb
  have hpow : (-1 : ℝ) ^ K * (-1 : ℝ) ^ (K + 1) = -1 := by
    rw [← pow_add, show K + (K + 1) = 2 * K + 1 by ring, pow_add, pow_mul]; norm_num
  have heq : ((-1 : ℝ) ^ K * a) * ((-1 : ℝ) ^ (K + 1) * b) = -(a * b) := by
    calc _ = ((-1 : ℝ) ^ K * (-1 : ℝ) ^ (K + 1)) * (a * b) := by ring
      _ = -1 * (a * b) := by rw [hpow]
      _ = -(a * b) := by ring
  linarith

private lemma wronskian_deriv_pos_of_prod_neg {d x y : ℝ}
    (hd : 0 < d) (hxy : x * y < 0) : 0 < -2 * d * x * y := by
  rw [show -2 * d * x * y = 2 * (d * -(x * y)) by ring]
  exact mul_pos two_pos (mul_pos hd (neg_pos.mpr hxy))

private lemma wronskian_deriv_neg_of_prod_pos {d x y : ℝ}
    (hd : 0 < d) (hxy : 0 < x * y) : -2 * d * x * y < 0 := by
  rw [show -2 * d * x * y = -(2 * (d * (x * y))) by ring]
  exact neg_lt_zero.mpr (mul_pos two_pos (mul_pos hd hxy))

private lemma interlacing_step_of_isEvenPartition {lam : List ℕ} (hlam : IsEvenPartition lam)
    (hH_pos : ∀ t : ℝ, 0 < (exceptionalHermiteDenomPolyR lam).eval t) (K : ℕ)
    (hZK : (exceptionalHermitePolyBySeedR lam (Nat.nth (nonSeed lam) K)).roots.toFinset.card = K) :
    (exceptionalHermitePolyBySeedR lam
      (Nat.nth (nonSeed lam) (K + 1))).roots.toFinset.card = K + 1 ∧
      ∀ x : ℝ, 0 < ODE.analyticWronskian
        ![exceptionalHermiteEigen lam (Nat.nth (nonSeed lam) K),
          exceptionalHermiteEigen lam (Nat.nth (nonSeed lam) (K + 1))] x := by
  classical
  have hdec := ((isEvenPartition_iff lam).mp hlam).1
  have hH : ∀ t : ℝ, (exceptionalHermiteDenomPolyR lam).eval t ≠ 0 := fun t ↦ (hH_pos t).ne'
  let u := Nat.nth (nonSeed lam) K
  let v := Nat.nth (nonSeed lam) (K + 1)
  have huv : u < v := (Nat.nth_lt_nth (infinite_nonSeed lam)).mpr (Nat.lt_succ_self K)
  have hm_u : nonSeed lam u := Nat.nth_mem_of_infinite (infinite_nonSeed lam) K
  have hm_v : nonSeed lam v := Nat.nth_mem_of_infinite (infinite_nonSeed lam) (K + 1)
  let Pu := exceptionalHermitePolyBySeedR lam u
  let Pv := exceptionalHermitePolyBySeedR lam v
  let Zu := Pu.roots.toFinset
  let Zv := Pv.roots.toFinset
  let φu := exceptionalHermiteEigen lam u
  let φv := exceptionalHermiteEigen lam v
  let W : ℝ → ℝ := fun t ↦ ODE.analyticWronskian ![φu, φv] t
  have hφv_cont : Continuous φv := (contDiff_exceptionalHermiteEigen hH v).continuous
  have hPu_ne := exceptionalHermitePolyBySeedR_ne_zero hdec hm_u
  have hPv_ne := exceptionalHermitePolyBySeedR_ne_zero hdec hm_v
  have hPu_lc := leadingCoeff_exceptionalHermitePolyBySeedR_pos_of_isEvenPartition hlam hm_u
  have hPv_lc := leadingCoeff_exceptionalHermitePolyBySeedR_pos_of_isEvenPartition hlam hm_v
  obtain ⟨hPRu, _, hRu_pos, _⟩ := eq_prod_roots_mul_pos_of_simple hPu_ne hPu_lc
    fun r hr ↦ exceptionalHermitePolyBySeedR_derivative_ne_zero_of_root hdec hH hm_u hr
  obtain ⟨hPRv, _, hRv_pos, _⟩ := eq_prod_roots_mul_pos_of_simple hPv_ne hPv_lc
    fun r hr ↦ exceptionalHermitePolyBySeedR_derivative_ne_zero_of_root hdec hH hm_v hr
  have hW_deriv : ∀ x : ℝ, HasDerivAt W (-2 * ((v : ℝ) - u) * φu x * φv x) x :=
    fun x ↦ hasDerivAt_wronskian_eigen hdec hH u v x
  have hW_cont : Continuous W := continuous_iff_continuousAt.mpr fun x ↦
    (hW_deriv x).continuousAt
  have hW_top : Tendsto W atTop (𝓝 0) := tendsto_wronskian_eigen_atTop hH u v
  have hW_bot : Tendsto W atBot (𝓝 0) := tendsto_wronskian_eigen_atBot hH u v
  have hvu_pos : (0 : ℝ) < (v : ℝ) - u := by
    have : (u : ℝ) < v := Nat.cast_lt.mpr huv
    linarith
  have hZv_le : Zv.card ≤ K + 1 := roots_toFinset_card_le_nonSeed hlam hH (K + 1)
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · have hpar := roots_toFinset_parity_of_isEvenPartition hlam hH_pos 1
    have hZv_card : Zv.card = 1 := by
      change Zv.card ≤ 1 at hZv_le
      change Zv.card % 2 = 1 at hpar
      omega
    refine ⟨hZv_card, ?_⟩
    let w := Zv.orderEmbOfFin hZv_card
    have hφu_pos : ∀ x : ℝ, 0 < φu x := fun x ↦ by
      have h1 := negOnePow_mul_eigen_pos_of_between_roots hH_pos hZK rfl hPRu hRu_pos (le_refl 0)
        (x := x) (fun i hi ↦ (Nat.not_lt_zero _ hi).elim)
        fun i _ ↦ (Nat.not_lt_zero _ i.isLt).elim
      simpa only [Nat.sub_self, pow_zero, one_mul] using h1
    have hleft_d : ∀ x ∈ interior (Iic (w 0)), 0 < deriv W x := fun x hx ↦ by
      rw [interior_Iic] at hx
      have h1 := negOnePow_mul_eigen_pos_of_between_roots hH_pos hZv_card rfl hPRv hRv_pos
        (Nat.zero_le 1) (x := x) (fun i hi ↦ (Nat.not_lt_zero _ hi).elim) fun i _ ↦ by
          have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
          exact hi0 ▸ hx
      have hφvx : φv x < 0 := by
        have h1' : (-1 : ℝ) * φv x > 0 := by simpa using h1
        linarith
      rw [(hW_deriv x).deriv]
      exact wronskian_deriv_pos_of_prod_neg hvu_pos
        (mul_neg_of_pos_of_neg (hφu_pos x) hφvx)
    have hright_d : ∀ x ∈ interior (Ici (w 0)), deriv W x < 0 := fun x hx ↦ by
      rw [interior_Ici] at hx
      have h1 := negOnePow_mul_eigen_pos_of_between_roots hH_pos hZv_card rfl hPRv hRv_pos
        (le_refl 1) (x := x) (fun i _ ↦ by
          have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
          exact hi0 ▸ hx) (fun i hi ↦ absurd hi (not_le_of_gt i.isLt))
      have hφvx : 0 < φv x := by simpa using h1
      rw [(hW_deriv x).deriv]
      exact wronskian_deriv_neg_of_prod_pos hvu_pos (mul_pos (hφu_pos x) hφvx)
    have hleft : ∀ x ≤ w 0, 0 < W x := fun x hx ↦
      pos_on_Iic_of_strictMonoOn_tendsto_atBot
        (strictMonoOn_of_deriv_pos (convex_Iic _) hW_cont.continuousOn hleft_d) hW_bot hx
    have hright : ∀ x, w 0 ≤ x → 0 < W x := fun x hx ↦
      pos_on_Ici_of_strictAntiOn_tendsto_atTop
        (strictAntiOn_of_deriv_neg (convex_Ici _) hW_cont.continuousOn hright_d) hW_top hx
    intro x
    rcases le_total x (w 0) with hle | hge
    · exact hleft x hle
    · exact hright x hge
  · let z := Zu.orderEmbOfFin hZK
    let zFirst := z ⟨0, hK_pos⟩
    let zLast := z ⟨K - 1, Nat.sub_lt hK_pos Nat.zero_lt_one⟩
    have hφu_left : ∀ x < zFirst, 0 < (-1 : ℝ) ^ K * φu x := fun x hx ↦
      negOnePow_mul_eigen_pos_of_between_roots hH_pos hZK rfl hPRu hRu_pos (Nat.zero_le K)
        (x := x) (fun i hi ↦ (Nat.not_lt_zero _ hi).elim)
        fun i _ ↦ lt_of_lt_of_le hx (z.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    have hφu_right : ∀ x, zLast < x → 0 < φu x := fun x hx ↦ by
      have h1 := negOnePow_mul_eigen_pos_of_between_roots hH_pos hZK rfl hPRu hRu_pos (le_refl K)
        (x := x)
        (fun i _ ↦ lt_of_le_of_lt (z.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))) hx)
        fun i hi ↦ absurd hi (not_le_of_gt i.isLt)
      simpa only [Nat.sub_self, pow_zero, one_mul] using h1
    have hL_root : ∃ rL < zFirst, φv rL = 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨M, hM⟩ := eigen_sign_atBot_of_nonSeed hlam hH_pos (K + 1)
      let x₀ := min zFirst M - 1
      have hcont_neg : Continuous (fun x : ℝ ↦ (-1 : ℝ) ^ (K + 1) * φv x) :=
        continuous_const.mul hφv_cont
      have hneg_all : ∀ x < zFirst, 0 < (-1 : ℝ) ^ (K + 1) * φv x :=
        pos_of_continuous_ne_zero_Iio (f := fun x : ℝ ↦ (-1 : ℝ) ^ (K + 1) * φv x) hcont_neg
          (fun x hx h0 ↦ hno x hx ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))))
          ⟨x₀, by linarith [min_le_left zFirst M], hM x₀ (by linarith [min_le_right zFirst M])⟩
      have hle_z0 : 0 ≤ (-1 : ℝ) ^ (K + 1) * φv zFirst :=
        le_of_forall_lt_pos (f := fun x : ℝ ↦ (-1 : ℝ) ^ (K + 1) * φv x) hcont_neg hneg_all
      have hW_d : ∀ x ∈ interior (Iic zFirst), 0 < deriv W x := fun x hx ↦ by
        rw [interior_Iic] at hx
        rw [(hW_deriv x).deriv]
        exact wronskian_deriv_pos_of_prod_neg hvu_pos
          (mul_neg_of_negOnePow_pos (hφu_left x hx) (hneg_all x hx))
      have hW_z0_pos : 0 < W zFirst := pos_on_Iic_of_strictMonoOn_tendsto_atBot
        (strictMonoOn_of_deriv_pos (convex_Iic _) hW_cont.continuousOn hW_d) hW_bot le_rfl
      have hdu0 := negOnePow_mul_deriv_eigen_pos_at_root hH_pos hZK rfl hPRu hRu_pos ⟨0, hK_pos⟩
      have hpow_even : (-1 : ℝ) ^ (K - 1 - 0) * (-1 : ℝ) ^ (K + 1) = 1 := by
        rw [← pow_add, show K - 1 - 0 + (K + 1) = 2 * K by omega, pow_mul]; norm_num
      have hprod_nn : 0 ≤ deriv φu zFirst * φv zFirst := by
        have hm := mul_nonneg hdu0.le hle_z0
        have heq : ((-1 : ℝ) ^ (K - 1 - 0) * deriv φu zFirst) *
            ((-1 : ℝ) ^ (K + 1) * φv zFirst) = deriv φu zFirst * φv zFirst := by
          calc _ = ((-1 : ℝ) ^ (K - 1 - 0) * (-1 : ℝ) ^ (K + 1)) *
                (deriv φu zFirst * φv zFirst) := by ring
            _ = deriv φu zFirst * φv zFirst := by rw [hpow_even, one_mul]
        linarith
      have hφu_z0 : φu zFirst = 0 := (eigen_eq_zero_iff_mem_roots hdec hH hm_u zFirst).mpr
        (Finset.orderEmbOfFin_mem Zu hZK ⟨0, hK_pos⟩)
      have hW_z0_le : W zFirst ≤ 0 := by
        dsimp only [W]
        rw [ODE.analyticWronskian_pair, hφu_z0, zero_mul, zero_sub]
        linarith
      linarith
    have hR_root : ∃ rR, zLast < rR ∧ φv rR = 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨M, hM⟩ := eigen_sign_atTop_of_nonSeed hlam hH_pos (K + 1)
      let x₀ := max zLast M + 1
      have hpos_all : ∀ x, zLast < x → 0 < φv x :=
        pos_of_continuous_ne_zero_Ioi hφv_cont hno
          ⟨x₀, by linarith [le_max_left zLast M], hM x₀ (by linarith [le_max_right zLast M])⟩
      have hle_zL : 0 ≤ φv zLast := le_of_forall_gt_pos hφv_cont hpos_all
      have hW_d : ∀ x ∈ interior (Ici zLast), deriv W x < 0 := fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [(hW_deriv x).deriv]
        exact wronskian_deriv_neg_of_prod_pos hvu_pos
          (mul_pos (hφu_right x hx) (hpos_all x hx))
      have hW_zL_pos : 0 < W zLast := pos_on_Ici_of_strictAntiOn_tendsto_atTop
        (strictAntiOn_of_deriv_neg (convex_Ici _) hW_cont.continuousOn hW_d) hW_top le_rfl
      have hduL := negOnePow_mul_deriv_eigen_pos_at_root hH_pos hZK rfl hPRu hRu_pos
        ⟨K - 1, Nat.sub_lt hK_pos Nat.zero_lt_one⟩
      have hduL' : 0 < deriv φu zLast := by
        simpa only [Nat.sub_self, pow_zero, one_mul] using hduL
      have hφu_zL : φu zLast = 0 := (eigen_eq_zero_iff_mem_roots hdec hH hm_u zLast).mpr
        (Finset.orderEmbOfFin_mem Zu hZK ⟨K - 1, Nat.sub_lt hK_pos Nat.zero_lt_one⟩)
      have hW_zL_le : W zLast ≤ 0 := by
        dsimp only [W]
        rw [ODE.analyticWronskian_pair, hφu_zL, zero_mul, zero_sub]
        have hnn : 0 ≤ deriv φu zLast * φv zLast := mul_nonneg hduL'.le hle_zL
        linarith
      linarith
    have hI_root : ∀ j : Fin (K - 1),
        ∃ rI ∈ Ioo (z ⟨j.val, by omega⟩) (z ⟨j.val + 1, by omega⟩), φv rI = 0 := fun j ↦ by
      let a := z ⟨j.val, by omega⟩
      let b := z ⟨j.val + 1, by omega⟩
      have hab : a < b := z.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val))
      let U := ODE.darbouxPotential (fun t ↦ t ^ 2 + 2 * (lam.length : ℝ))
        (fun t ↦ (exceptionalHermiteDenomPolyR lam).eval t)
      have hU_cont : Continuous U := continuous_darbouxPotential_denomPolyR'' hH
      let t₀ := (a + b) / 2
      have ha_t₀ : a < t₀ := by dsimp [t₀]; linarith
      have ht₀_b : t₀ < b := by dsimp [t₀]; linarith
      have ht₀_mem : t₀ ∈ Icc a b := ⟨ha_t₀.le, ht₀_b.le⟩
      have hφut₀ : φu t₀ ≠ 0 := by
        have hpos := negOnePow_mul_eigen_pos_of_between_roots hH_pos hZK rfl hPRu hRu_pos
          (by omega : j.val + 1 ≤ K) (x := t₀)
          (fun i hi ↦ lt_of_le_of_lt
            (z.monotone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hi))) ha_t₀)
          (fun i hi ↦ lt_of_lt_of_le ht₀_b (z.monotone (Fin.mk_le_mk.mpr hi)))
        intro h0
        have h0' : exceptionalHermiteEigen lam u t₀ = 0 := h0
        rw [h0', mul_zero] at hpos
        exact lt_irrefl 0 hpos
      have hua : φu a = 0 := (eigen_eq_zero_iff_mem_roots hdec hH hm_u a).mpr
        (Finset.orderEmbOfFin_mem Zu hZK ⟨j.val, by omega⟩)
      have hub : φu b = 0 := (eigen_eq_zero_iff_mem_roots hdec hH hm_u b).mpr
        (Finset.orderEmbOfFin_mem Zu hZK ⟨j.val + 1, by omega⟩)
      have hu_sl := isSturmLiouvilleSolOn_exceptionalHermiteEigen hdec hH u (Icc a b)
      have hv_sl := isSturmLiouvilleSolOn_exceptionalHermiteEigen hdec hH v (Icc a b)
      have hq₁_cont : ContinuousOn (fun t ↦ 2 * (u : ℝ) + 1 - U t) (Icc a b) :=
        (continuous_const.sub hU_cont).continuousOn
      have hq₂_cont : ContinuousOn (fun t ↦ 2 * (v : ℝ) + 1 - U t) (Icc a b) :=
        (continuous_const.sub hU_cont).continuousOn
      have hle_uv : (u : ℝ) ≤ v := Nat.cast_le.mpr huv.le
      have hlt_uv : (u : ℝ) < v := Nat.cast_lt.mpr huv
      exact ODE.exists_mem_Ioo_eq_zero_of_lt_q hab continuousOn_const hq₁_cont
        continuousOn_const hq₂_cont (fun _ _ ↦ le_rfl) (fun _ _ ↦ by linarith)
        hu_sl hv_sl hua hub ⟨t₀, ht₀_mem, by linarith, hφut₀⟩
    obtain ⟨rL, hrL_lt, hrL0⟩ := hL_root
    obtain ⟨rR, hrR_gt, hrR0⟩ := hR_root
    choose rI hrI_ioo hrI0 using hI_root
    let r : Fin (K + 1) → ℝ := fun i ↦
      if h0 : i.val = 0 then rL
      else if hK : i.val = K then rR
      else rI ⟨i.val - 1, by omega⟩
    have hr_mem : ∀ i : Fin (K + 1), r i ∈ Zv := fun i ↦ by
      refine (eigen_eq_zero_iff_mem_roots hdec hH hm_v (r i)).mp ?_
      dsimp only [r]
      by_cases h0 : i.val = 0
      · rw [dite_eq_left h0]; exact hrL0
      · by_cases hK : i.val = K
        · rw [dite_eq_right h0, dite_eq_left hK]; exact hrR0
        · rw [dite_eq_right h0, dite_eq_right hK]; exact hrI0 ⟨i.val - 1, by omega⟩
    have hr_inter_left : ∀ i : Fin K, r ⟨i.val, by omega⟩ < z i := fun i ↦ by
      dsimp only [r]
      by_cases h0 : i.val = 0
      · rw [dite_eq_left h0]
        have hi0 : i = ⟨0, hK_pos⟩ := Fin.ext h0
        simpa only [hi0] using hrL_lt
      · have hK : i.val ≠ K := by omega
        rw [dite_eq_right h0, dite_eq_right hK]
        have hioo := (hrI_ioo ⟨i.val - 1, by omega⟩).2
        have hidx : (⟨(i.val - 1) + 1, by omega⟩ : Fin K) = i := Fin.ext (by dsimp; omega)
        simpa only [hidx] using hioo
    have hr_inter_right : ∀ i : Fin K, z i < r ⟨i.val + 1, by omega⟩ := fun i ↦ by
      dsimp only [r]
      have h0 : i.val + 1 ≠ 0 := by omega
      by_cases hK : i.val + 1 = K
      · rw [dite_eq_right h0, dite_eq_left hK]
        have hiL : i = ⟨K - 1, Nat.sub_lt hK_pos Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
        simpa only [hiL] using hrR_gt
      · rw [dite_eq_right h0, dite_eq_right hK]
        have hioo := (hrI_ioo ⟨i.val, by omega⟩).1
        have hidx : (⟨i.val, i.isLt⟩ : Fin K) = i := Fin.ext rfl
        simpa only [Nat.add_sub_cancel, hidx] using hioo
    have hr_strict : StrictMono r := Fin.strictMono_iff_lt_succ.mpr fun i ↦
      (hr_inter_left i).trans (hr_inter_right i)
    have hZv_ge : K + 1 ≤ Zv.card := by
      have hsub : Finset.univ.image r ⊆ Zv := fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hr_mem i
      have hcard_img : (Finset.univ.image r).card = K + 1 := by
        rw [Finset.card_image_of_injective _ hr_strict.injective, Finset.card_fin]
      exact hcard_img ▸ Finset.card_le_card hsub
    have hZv_card : Zv.card = K + 1 := le_antisymm hZv_le hZv_ge
    refine ⟨hZv_card, ?_⟩
    let w := Zv.orderEmbOfFin hZv_card
    have hw_eq : r = w := Finset.orderEmbOfFin_unique hZv_card hr_mem hr_strict
    have hw_inter_left : ∀ i : Fin K, w ⟨i.val, by omega⟩ < z i := fun i ↦ by
      rw [← hw_eq]; exact hr_inter_left i
    have hw_inter_right : ∀ i : Fin K, z i < w ⟨i.val + 1, by omega⟩ := fun i ↦ by
      rw [← hw_eq]; exact hr_inter_right i
    let wFirst := w ⟨0, Nat.zero_lt_succ K⟩
    let wLast := w ⟨K, Nat.lt_succ_self K⟩
    have hw_left_pos : ∀ x ≤ wFirst, 0 < W x := fun x hx ↦ by
      have hW_d : ∀ y ∈ interior (Iic wFirst), 0 < deriv W y := fun y hy ↦ by
        rw [interior_Iic] at hy
        have h1 := hφu_left y (lt_of_lt_of_le hy (le_of_lt (hw_inter_left ⟨0, hK_pos⟩)))
        have h2 := negOnePow_mul_eigen_pos_of_between_roots hH_pos hZv_card rfl hPRv hRv_pos
          (Nat.zero_le _) (x := y) (fun i hi ↦ (Nat.not_lt_zero _ hi).elim)
          fun i _ ↦ lt_of_lt_of_le hy (w.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
        rw [(hW_deriv y).deriv]
        exact wronskian_deriv_pos_of_prod_neg hvu_pos (mul_neg_of_negOnePow_pos h1 h2)
      exact pos_on_Iic_of_strictMonoOn_tendsto_atBot
        (strictMonoOn_of_deriv_pos (convex_Iic _) hW_cont.continuousOn hW_d) hW_bot hx
    have hw_right_pos : ∀ x, wLast ≤ x → 0 < W x := fun x hx ↦ by
      have hW_d : ∀ y ∈ interior (Ici wLast), deriv W y < 0 := fun y hy ↦ by
        rw [interior_Ici] at hy
        have hw_lt := hw_inter_right ⟨K - 1, Nat.sub_lt hK_pos Nat.zero_lt_one⟩
        have hw_le : w ⟨K - 1 + 1, by omega⟩ ≤ wLast :=
          w.monotone (Fin.mk_le_mk.mpr (by omega))
        have h1 := hφu_right y (lt_of_lt_of_le hw_lt (hw_le.trans hy.le))
        have h2 := negOnePow_mul_eigen_pos_of_between_roots hH_pos hZv_card rfl hPRv hRv_pos
          (le_refl (K + 1)) (x := y) (fun i _ ↦ lt_of_le_of_lt
            (w.monotone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ i.isLt))) hy)
          fun i hi ↦ absurd hi (not_le_of_gt i.isLt)
        have h2' : 0 < φv y := by simpa only [Nat.sub_self, pow_zero, one_mul] using h2
        rw [(hW_deriv y).deriv]
        exact wronskian_deriv_neg_of_prod_pos hvu_pos (mul_pos h1 h2')
      exact pos_on_Ici_of_strictAntiOn_tendsto_atTop
        (strictAntiOn_of_deriv_neg (convex_Ici _) hW_cont.continuousOn hW_d) hW_top hx
    have hzeros_u : ∀ x ∈ Zu, 0 < W x := fun x hx ↦ by
      have hmem : x ∈ Set.range z := by rwa [Finset.range_orderEmbOfFin Zu hZK]
      obtain ⟨j, rfl⟩ := hmem
      have hdu := negOnePow_mul_deriv_eigen_pos_at_root hH_pos hZK rfl hPRu hRu_pos j
      have hfv : 0 < (-1 : ℝ) ^ (K + 1 - (j.val + 1)) * φv (z j) :=
        negOnePow_mul_eigen_pos_of_between_roots hH_pos hZv_card rfl hPRv hRv_pos
          (i₀ := j.val + 1) (by omega) (x := z j)
          (fun i hi ↦ lt_of_le_of_lt (w.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ hi)))
            (hw_inter_left j))
          (fun i hi ↦ lt_of_lt_of_le (hw_inter_right j) (w.monotone (Fin.le_def.mpr hi)))
      have hpow : (-1 : ℝ) ^ (K - 1 - j.val) * (-1 : ℝ) ^ (K + 1 - (j.val + 1)) = -1 := by
        have hle1 : j.val + 1 ≤ K := j.isLt
        rw [← pow_add,
          show K - 1 - j.val + (K + 1 - (j.val + 1)) = 2 * (K - j.val - 1) + 1 by omega,
          pow_add, pow_mul]
        norm_num
      have hprod_neg : deriv φu (z j) * φv (z j) < 0 := by
        have hm := mul_pos hdu hfv
        have heq : ((-1 : ℝ) ^ (K - 1 - j.val) * deriv φu (z j)) *
            ((-1 : ℝ) ^ (K + 1 - (j.val + 1)) * φv (z j)) = -(deriv φu (z j) * φv (z j)) := by
          calc _ = ((-1 : ℝ) ^ (K - 1 - j.val) * (-1 : ℝ) ^ (K + 1 - (j.val + 1))) *
                (deriv φu (z j) * φv (z j)) := by ring
            _ = -1 * (deriv φu (z j) * φv (z j)) := by rw [hpow]
            _ = -(deriv φu (z j) * φv (z j)) := by ring
        linarith
      have hφu0 : φu (z j) = 0 := (eigen_eq_zero_iff_mem_roots hdec hH hm_u (z j)).mpr hx
      dsimp only [W]
      rw [ODE.analyticWronskian_pair, hφu0, zero_mul, zero_sub]
      linarith
    have hzeros_v : ∀ x ∈ Zv, 0 < W x := fun x hx ↦ by
      have hmem : x ∈ Set.range w := by rwa [Finset.range_orderEmbOfFin Zv hZv_card]
      obtain ⟨j, rfl⟩ := hmem
      have hdv := negOnePow_mul_deriv_eigen_pos_at_root hH_pos hZv_card rfl hPRv hRv_pos j
      have hfu : 0 < (-1 : ℝ) ^ (K - j.val) * φu (w j) :=
        negOnePow_mul_eigen_pos_of_between_roots hH_pos hZK rfl hPRu hRu_pos
          (i₀ := j.val) (Nat.le_of_lt_succ j.isLt) (x := w j)
          (fun i hi ↦ lt_of_lt_of_le (hw_inter_right i) (w.monotone (Fin.le_def.mpr hi)))
          (fun i hi ↦ lt_of_le_of_lt (w.monotone (Fin.le_def.mpr hi)) (hw_inter_left i))
      have hdv' : 0 < (-1 : ℝ) ^ (K - j.val) * deriv φv (w j) := by
        simpa only [Nat.add_sub_cancel] using hdv
      have hpow : (-1 : ℝ) ^ (K - j.val) * (-1 : ℝ) ^ (K - j.val) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hprod_pos : 0 < φu (w j) * deriv φv (w j) := by
        have hm := mul_pos hfu hdv'
        have heq : ((-1 : ℝ) ^ (K - j.val) * φu (w j)) *
            ((-1 : ℝ) ^ (K - j.val) * deriv φv (w j)) = φu (w j) * deriv φv (w j) := by
          calc _ = ((-1 : ℝ) ^ (K - j.val) * (-1 : ℝ) ^ (K - j.val)) *
                (φu (w j) * deriv φv (w j)) := by ring
            _ = 1 * (φu (w j) * deriv φv (w j)) := by rw [hpow]
            _ = φu (w j) * deriv φv (w j) := by ring
        linarith
      have hφv0 : φv (w j) = 0 := (eigen_eq_zero_iff_mem_roots hdec hH hm_v (w j)).mpr hx
      dsimp only [W]
      rw [ODE.analyticWronskian_pair, hφv0, mul_zero, sub_zero]
      exact hprod_pos
    exact wronskian_pos_of_pos_on_tails_and_roots hdec hH_pos huv hm_u hm_v
      (w.monotone (Fin.mk_le_mk.mpr (Nat.zero_le K))) hw_left_pos hw_right_pos hzeros_u hzeros_v

private lemma roots_card_and_wronskian_pos_of_isEvenPartition {lam : List ℕ}
    (hlam : IsEvenPartition lam)
    (hH_pos : ∀ t : ℝ, 0 < (exceptionalHermiteDenomPolyR lam).eval t) :
    ∀ K : ℕ,
      (exceptionalHermitePolyBySeedR lam (Nat.nth (nonSeed lam) K)).roots.toFinset.card = K ∧
        ∀ x : ℝ, 0 < ODE.analyticWronskian
          ![exceptionalHermiteEigen lam (Nat.nth (nonSeed lam) K),
            exceptionalHermiteEigen lam (Nat.nth (nonSeed lam) (K + 1))] x := by
  have hH : ∀ t : ℝ, (exceptionalHermiteDenomPolyR lam).eval t ≠ 0 := fun t ↦ (hH_pos t).ne'
  have hcard0 :
      (exceptionalHermitePolyBySeedR lam (Nat.nth (nonSeed lam) 0)).roots.toFinset.card = 0 :=
    Nat.eq_zero_of_le_zero (roots_toFinset_card_le_nonSeed hlam hH 0)
  have hcards : ∀ K : ℕ,
      (exceptionalHermitePolyBySeedR lam (Nat.nth (nonSeed lam) K)).roots.toFinset.card = K := by
    intro K
    induction K with
    | zero => exact hcard0
    | succ K ih => exact (interlacing_step_of_isEvenPartition hlam hH_pos K ih).1
  intro K
  exact ⟨hcards K, (interlacing_step_of_isEvenPartition hlam hH_pos K (hcards K)).2⟩

end InterlacingAndWronskianPositivity

/-! ### 2. Sylvester–Jacobi Induction, General Krein–Adler Positivity, and Orthogonality -/

section KreinAdlerPositivity

private lemma exceptionalHermiteDenomPolyR_nil_eval (r : ℝ) :
    (exceptionalHermiteDenomPolyR []).eval r = 1 := by
  rw [exceptionalHermiteDenomPolyR_def, exceptionalHermiteDenomPoly_def, Derivation.wronskian_def]
  simp

/-- **General Krein–Adler positivity theorem**: for every even partition `lam`
(`Polynomial.IsEvenPartition lam`), the denominator polynomial `H_λ^ℝ` is strictly positive
everywhere on `ℝ`. -/
theorem exceptionalHermiteDenomPolyR_pos_of_isEvenPartition {lam : List ℕ}
    (hlam : IsEvenPartition lam) (r : ℝ) :
    0 < (exceptionalHermiteDenomPolyR lam).eval r := by
  classical
  suffices h : ∀ n : ℕ, ∀ l : List ℕ, l.length ≤ n → IsEvenPartition l →
      ∀ x : ℝ, 0 < (exceptionalHermiteDenomPolyR l).eval x from
    h lam.length lam le_rfl hlam r
  intro n
  induction n with
  | zero =>
    intro l hl _ x
    rcases l with _ | _
    · rw [exceptionalHermiteDenomPolyR_nil_eval]; exact zero_lt_one
    · simp at hl
  | succ n ih =>
    intro l hl hlev x
    rcases isEvenPartition_cases hlev with rfl | ⟨a, rest, _, hle, hrest, rfl⟩
    · rw [exceptionalHermiteDenomPolyR_nil_eval]; exact zero_lt_one
    · have ih_pos : ∀ t : ℝ, 0 < (exceptionalHermiteDenomPolyR rest).eval t :=
        ih rest (by simp at hl; omega) hrest
      have ih_ne : ∀ t : ℝ, (exceptionalHermiteDenomPolyR rest).eval t ≠ 0 :=
        fun t ↦ (ih_pos t).ne'
      let m := a + rest.length
      have hm_not : nonSeed rest m := by
        rintro ⟨j, hj⟩
        have hlt := partitionSeedDeg_lt_add_length hle j
        omega
      have hm1_not : nonSeed rest (m + 1) := by
        rintro ⟨j, hj⟩
        have hlt := partitionSeedDeg_lt_add_length hle j
        omega
      let K := Nat.count (nonSeed rest) m
      have hnthK : Nat.nth (nonSeed rest) K = m := Nat.nth_count hm_not
      have hcnt1 : Nat.count (nonSeed rest) (m + 1) = K + 1 := by
        rw [Nat.count_succ, ite_eq_left hm_not]
      have hnthK1 : Nat.nth (nonSeed rest) (K + 1) = m + 1 := by
        rw [← hcnt1]; exact Nat.nth_count hm1_not
      have hW_pos := (roots_card_and_wronskian_pos_of_isEvenPartition hrest ih_pos K).2 x
      rw [hnthK, hnthK1] at hW_pos
      rw [wronskian_eigen_eq_exp_div_sq_mul ih_ne m (m + 1) x] at hW_pos
      let ψ : Fin rest.length → ℝ → ℝ :=
        fun j t ↦ (physicistsHermiteR (partitionSeedDeg rest j)).eval t
      let f : ℝ → ℝ := fun t ↦ (physicistsHermiteR m).eval t
      let g : ℝ → ℝ := fun t ↦ (physicistsHermiteR (m + 1)).eval t
      have hpoly_eq :
          ODE.analyticWronskian
              ![fun t ↦ (exceptionalHermitePolyBySeedR rest m).eval t,
                fun t ↦ (exceptionalHermitePolyBySeedR rest (m + 1)).eval t] x =
            ODE.analyticWronskian
              ![fun t ↦ ODE.analyticWronskian (Fin.snoc ψ f) t,
                fun t ↦ ODE.analyticWronskian (Fin.snoc ψ g) t] x := by
        congr 1; ext j t
        fin_cases j
        · exact eval_exceptionalHermitePolyBySeedR_eq_analyticWronskian rest m t
        · exact eval_exceptionalHermitePolyBySeedR_eq_analyticWronskian rest (m + 1) t
      have hsj := ODE.analyticWronskian_pair_wronskian (ψ := ψ) (f := f) (g := g) (x := x)
        (fun i ↦
          (contDiff_poly_eval''' (physicistsHermiteR (partitionSeedDeg rest i))).contDiffAt.of_le
            le_top)
        ((contDiff_poly_eval''' (physicistsHermiteR m)).contDiffAt.of_le le_top)
        ((contDiff_poly_eval''' (physicistsHermiteR (m + 1))).contDiffAt.of_le le_top)
      have hrest_eval :
          ODE.analyticWronskian ψ x = (exceptionalHermiteDenomPolyR rest).eval x :=
        (eval_exceptionalHermiteDenomPolyR_eq_analyticWronskian rest x).symm
      have hlam_eval :
          ODE.analyticWronskian (Fin.snoc (Fin.snoc ψ f) g) x =
            (exceptionalHermiteDenomPolyR (a :: a :: rest)).eval x := by
        rw [eval_exceptionalHermiteDenomPolyR_eq_analyticWronskian (a :: a :: rest) x]
        congr 1; ext j t
        refine Fin.lastCases (fun t ↦ ?_) (fun i t ↦ Fin.lastCases (fun t ↦ ?_)
          (fun k t ↦ ?_) i t) j t
        · simp [g, m, partitionSeedDeg_cons_cons]
        · simp [f, m, partitionSeedDeg_cons_cons]
        · simp [ψ, partitionSeedDeg_cons_cons]
      rw [hpoly_eq, hsj, hrest_eval, hlam_eval] at hW_pos
      have hfac :
          (Real.exp (-x ^ 2) / ((exceptionalHermiteDenomPolyR rest).eval x) ^ 2) *
              ((exceptionalHermiteDenomPolyR rest).eval x *
                (exceptionalHermiteDenomPolyR (a :: a :: rest)).eval x) =
            (Real.exp (-x ^ 2) / (exceptionalHermiteDenomPolyR rest).eval x) *
              (exceptionalHermiteDenomPolyR (a :: a :: rest)).eval x := by
        field_simp [ih_ne x]
      rw [hfac] at hW_pos
      by_contra hle0
      have hnonneg := mul_nonpos_of_nonneg_of_nonpos
        (div_pos (Real.exp_pos (-x ^ 2)) (ih_pos x)).le (not_lt.mp hle0)
      exact absurd hW_pos (not_lt.mpr hnonneg)

/-- General real-line nonvanishing of `H_λ^ℝ` for every even partition `lam`
(`Polynomial.IsEvenPartition lam`). -/
theorem exceptionalHermiteDenomPolyR_ne_zero_of_isEvenPartition {lam : List ℕ}
    (hlam : IsEvenPartition lam) (r : ℝ) :
    (exceptionalHermiteDenomPolyR lam).eval r ≠ 0 :=
  (exceptionalHermiteDenomPolyR_pos_of_isEvenPartition hlam r).ne'

/-- Unconditional Lebesgue integrability of `Q(r) * W_λ(r)` on `ℝ` for every even partition `lam`
and every polynomial `Q : ℝ[X]`. -/
theorem integrable_poly_mul_exceptionalHermiteWeight_of_isEvenPartition {lam : List ℕ}
    (hlam : IsEvenPartition lam) (Q : ℝ[X]) :
    Integrable (fun r : ℝ ↦ Q.eval r * exceptionalHermiteWeight lam r) volume :=
  integrable_poly_mul_exceptionalHermiteWeight
    (exceptionalHermiteDenomPolyR_ne_zero_of_isEvenPartition hlam) Q

/-- Unconditional Lebesgue integrability of products of exceptional Hermite polynomials against
`W_λ` on `ℝ` for every even partition `lam`. -/
theorem integrable_exceptionalHermite_mul_weight_of_isEvenPartition {lam : List ℕ}
    (hlam : IsEvenPartition lam) (n₁ n₂ : ℕ) :
    Integrable
      (fun r : ℝ ↦ (exceptionalHermitePolyR lam n₁).eval r *
        (exceptionalHermitePolyR lam n₂).eval r * exceptionalHermiteWeight lam r) volume :=
  integrable_exceptionalHermite_mul_weight
    (exceptionalHermiteDenomPolyR_ne_zero_of_isEvenPartition hlam) n₁ n₂

/-- Unconditional weighted `L²`-orthogonality of seed-indexed exceptional Hermite polynomials
for every even partition `lam`. -/
theorem integral_exceptionalHermiteBySeed_mul_weight_eq_zero_of_isEvenPartition {lam : List ℕ}
    (hlam : IsEvenPartition lam) {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂) :
    ∫ r : ℝ, (exceptionalHermitePolyBySeedR lam m₁).eval r *
      (exceptionalHermitePolyBySeedR lam m₂).eval r * exceptionalHermiteWeight lam r = 0 :=
  integral_exceptionalHermiteBySeed_mul_weight_eq_zero ((isEvenPartition_iff lam).mp hlam).1
    (exceptionalHermiteDenomPolyR_ne_zero_of_isEvenPartition hlam) hm

/-- Unconditional weighted `L²`-orthogonality of degree-indexed exceptional Hermite polynomials
for every even partition `lam` whenever `n₁ ≠ n₂`, `lam.sum ≤ n₁ + lam.length`, and
`lam.sum ≤ n₂ + lam.length`. -/
theorem integral_exceptionalHermite_mul_weight_eq_zero_of_isEvenPartition {lam : List ℕ}
    (hlam : IsEvenPartition lam) {n₁ n₂ : ℕ}
    (hn₁ : lam.sum ≤ n₁ + lam.length) (hn₂ : lam.sum ≤ n₂ + lam.length) (hne : n₁ ≠ n₂) :
    ∫ r : ℝ, (exceptionalHermitePolyR lam n₁).eval r *
      (exceptionalHermitePolyR lam n₂).eval r * exceptionalHermiteWeight lam r = 0 :=
  integral_exceptionalHermite_mul_weight_eq_zero ((isEvenPartition_iff lam).mp hlam).1
    (exceptionalHermiteDenomPolyR_ne_zero_of_isEvenPartition hlam) hn₁ hn₂ hne

private lemma isEvenPartition_one_one_one_one : IsEvenPartition [1, 1, 1, 1] := by
  refine (isEvenPartition_iff _).mpr
    ⟨(isDecreasingPartition_iff _).mpr ⟨fun a ha ↦ ?_, by decide⟩, ⟨2, rfl⟩, fun k hk ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> norm_num
  · simp only [List.length_cons, List.length_nil] at hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> rfl

private lemma isEvenPartition_two_two_one_one : IsEvenPartition [2, 2, 1, 1] := by
  refine (isEvenPartition_iff _).mpr
    ⟨(isDecreasingPartition_iff _).mpr ⟨fun a ha ↦ ?_, by decide⟩, ⟨2, rfl⟩, fun k hk ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> norm_num
  · simp only [List.length_cons, List.length_nil] at hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> rfl

/-- Rank-4 higher-order Krein–Adler positivity witness: `0 < H_{[1, 1, 1, 1]}^ℝ(r)` on `ℝ`. -/
theorem exceptionalHermiteDenomPolyR_one_one_one_one_pos (r : ℝ) :
    0 < (exceptionalHermiteDenomPolyR [1, 1, 1, 1]).eval r :=
  exceptionalHermiteDenomPolyR_pos_of_isEvenPartition isEvenPartition_one_one_one_one r

/-- Non-rectangular rank-6 Krein–Adler positivity witness (`|λ| = 6`):
`0 < H_{[2, 2, 1, 1]}^ℝ(r)` everywhere on `ℝ`. -/
theorem exceptionalHermiteDenomPolyR_two_two_one_one_pos (r : ℝ) :
    0 < (exceptionalHermiteDenomPolyR [2, 2, 1, 1]).eval r :=
  exceptionalHermiteDenomPolyR_pos_of_isEvenPartition isEvenPartition_two_two_one_one r

/-- Rank-4 unconditional orthogonality witness for `H_{[1, 1, 1, 1], 5}` and
`H_{[1, 1, 1, 1], 6}` against `W_{[1, 1, 1, 1]}`. -/
theorem integral_exceptionalHermite_one_one_one_one_mul_weight_eq_zero :
    ∫ r : ℝ, (exceptionalHermitePolyR [1, 1, 1, 1] 5).eval r *
      (exceptionalHermitePolyR [1, 1, 1, 1] 6).eval r *
      exceptionalHermiteWeight [1, 1, 1, 1] r = 0 :=
  integral_exceptionalHermite_mul_weight_eq_zero_of_isEvenPartition
    isEvenPartition_one_one_one_one (by decide) (by decide) (by decide)

end KreinAdlerPositivity

end Polynomial

end
