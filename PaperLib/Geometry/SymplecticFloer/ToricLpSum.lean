module

public import PaperLib.Geometry.SymplecticFloer.NonSqueezing
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Geometry.Symplectic.PlanarSubgraph
import PaperLib.Geometry.Symplectic.ToricActionAngle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Geometry.Symplectic.Darboux.Basis

/-!
# Symplectic Embeddings of $\ell_p$-Sums of Euclidean Discs (Ostrover--Ramos)

This module defines the open $\ell_p$-sum $D^n \oplus_p D^n$ (`TauCeti.lpDiscSum n p`) of two unit
Euclidean Lagrangian balls in $\mathbb{R}^n \times \mathbb{R}^n$, develops its topological and
convex-geometric API, and proves the **Ostrover--Ramos Gromov-width formula**
(Y. Ostrover and V. G. B. Ramos, *Symplectic embeddings of $\ell_p$-sum of two discs*, J. Topol.
Anal. 14 (2022), no. 4, 793--821, Theorem 1.1) unconditionally under standard Lean axioms:
$$c_G(D^2 \oplus_p D^2) = \frac{4\,\Gamma(1 + 1/p)^2}{\Gamma(1 + 2/p)} \qquad (p \ge 2).$$

Alongside positivity, finiteness, real evaluation, and the Lagrangian bidisc upper bound
$c_G(D^2 \oplus_p D^2) \le 4$, this module proves under standard Lean axioms:
1. The $p = 2$ base case in every dimension $n \ge 1$ (`gromovWidth_lpDiscSum_two_eq`), matching the
   Gamma formula $\pi = 4\,\Gamma(3/2)^2 / \Gamma(2)$ via Gromov's non-squeezing theorem.
2. Monotonicity in $p$, the unit-ball inclusion $B^{2n}(1) \subseteq D^n \oplus_p D^n$, and the
   lower bound $\pi \le c_G(D^n \oplus_p D^n)$ for $p \ge 2$ (`ofReal_pi_le_gromovWidth_lpDiscSum`),
   as well as failure of convexity for $0 < p < 1$ (`not_convex_lpDiscSum_of_lt_one`).
3. Sharpness of the hypothesis $p \ge 2$ even among convex $\ell_p$-sums ($p \ge 1$): at $p = 1$,
   the four-dimensional volume is $\mathrm{vol}(D^2 \oplus_1 D^2) = \pi^2 / 6$
   (`volume_lpDiscSum_two_one`), so Liouville volume preservation forces
   $c_G(D^2 \oplus_1 D^2) \le \pi / \sqrt{3} < 2$ (`gromovWidth_lpDiscSum_two_one_lt_two`), whereas
   $4\,\Gamma(2)^2 / \Gamma(3) = 2$ (`gromovWidth_lpDiscSum_two_one_ne_formula`).

## Main declarations

* `TauCeti.lpDiscSum`, `TauCeti.lpDiscSum_def`, `TauCeti.mem_lpDiscSum_iff`:
  open $\ell_p$-sum $D^n \oplus_p D^n = \{x \in \mathbb{R}^n \times \mathbb{R}^n \mid
  \|x_1\|^p + \|x_2\|^p < 1\}$.
* `TauCeti.zero_mem_lpDiscSum`, `TauCeti.lpDiscSum_nonempty`, `TauCeti.isOpen_lpDiscSum`,
  `TauCeti.isBounded_lpDiscSum`, `TauCeti.symm_lpDiscSum`, `TauCeti.neg_mem_lpDiscSum_iff`,
  `TauCeti.lpDiscSum_mono`, `TauCeti.convex_lpDiscSum`, `TauCeti.not_convex_lpDiscSum_of_lt_one`,
  `TauCeti.lpDiscSum_two_eq_symplecticBall_one`: foundational geometry of `lpDiscSum`.
* `TauCeti.ostrover_ramos_gromovWidth_lpSum_disc`: Ostrover--Ramos Gromov-width formula ($p \ge 2$),
  proved under standard Lean axioms via Knothe--Rosenblatt planar subgraph embeddings, spinor-polar
  Type-2 generating functions, and Traynor's ball-to-simplex embedding.
* `TauCeti.gromovWidth_lpDiscSum_two_eq`, `TauCeti.symplecticBall_one_subset_lpDiscSum`,
  `TauCeti.ofReal_pi_le_gromovWidth_lpDiscSum`, `TauCeti.gromovWidth_lpDiscSum_mono`:
  all-dimension base cases and monotonicity bounds.
* `TauCeti.SymplecticForm.IsSymplecticEmbeddingOn.volume_image_eq`,
  `TauCeti.volume_lpDiscSum_two_one`, `TauCeti.gromovWidth_lpDiscSum_two_one_le`,
  `TauCeti.gromovWidth_lpDiscSum_two_one_lt_two`,
  `TauCeti.gromovWidth_lpDiscSum_two_one_ne_formula`: Liouville volume identity and $p = 1$
  hypothesis-sharpness counterexample.
* `TauCeti.gromovWidth_lpDiscSum_two_pos`, `TauCeti.gromovWidth_lpDiscSum_two_lt_top`,
  `TauCeti.toReal_gromovWidth_lpDiscSum_two`, `TauCeti.gromovWidth_lpDiscSum_two_le_four`:
  positivity, finiteness, real evaluation, and bidisc upper bound for $p \ge 2$.
-/

public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Interval Nat

namespace TauCeti

/-! ### 1. Open $\ell_p$-sum of Euclidean Lagrangian balls (`lpDiscSum`) -/

section CarrierAPI

/-- The open $\ell_p$-sum $D^n \oplus_p D^n \subseteq \mathbb{R}^n \times \mathbb{R}^n$ of two unit
Euclidean Lagrangian balls, defined by $\|x_1\|^p + \|x_2\|^p < 1$ for $p \in \mathbb{R}$. -/
def lpDiscSum (n : ℕ) (p : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x.1‖ ^ p + ‖x.2‖ ^ p < 1}

/-- Definitional characterization of `lpDiscSum`. -/
theorem lpDiscSum_def (n : ℕ) (p : ℝ) :
    lpDiscSum n p = {x | ‖x.1‖ ^ p + ‖x.2‖ ^ p < 1} := by rfl

/-- Membership criterion for `lpDiscSum`. -/
@[simp]
theorem mem_lpDiscSum_iff {n : ℕ} {p : ℝ}
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    x ∈ lpDiscSum n p ↔ ‖x.1‖ ^ p + ‖x.2‖ ^ p < 1 := by rfl

/-- For $p > 0$, the origin lies in `lpDiscSum n p`. -/
theorem zero_mem_lpDiscSum {n : ℕ} {p : ℝ} (hp : 0 < p) :
    (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ lpDiscSum n p := by
  simp [Real.zero_rpow hp.ne']

/-- For $p > 0$, `lpDiscSum n p` is nonempty. -/
theorem lpDiscSum_nonempty {n : ℕ} {p : ℝ} (hp : 0 < p) :
    (lpDiscSum n p).Nonempty :=
  ⟨0, zero_mem_lpDiscSum hp⟩

/-- For $p > 0$, `lpDiscSum n p` is an open subset of $\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem isOpen_lpDiscSum {n : ℕ} {p : ℝ} (hp : 0 < p) :
    IsOpen (lpDiscSum n p) :=
  isOpen_lt
    (((continuous_norm.comp continuous_fst).rpow_const fun _ ↦ Or.inr hp.le).add
      ((continuous_norm.comp continuous_snd).rpow_const fun _ ↦ Or.inr hp.le))
    continuous_const

private lemma norm_le_one_of_rpow_lt_one {a p : ℝ} (hp : 0 < p) (h : a ^ p < 1) :
    a ≤ 1 := by
  by_contra hgt
  push Not at hgt
  exact not_lt_of_ge (Real.one_lt_rpow hgt hp).le h

private lemma rpow_le_rpow_of_nonneg_le_one {a p q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 0 < p) (hpq : p ≤ q) : a ^ q ≤ a ^ p := by
  rcases ha0.eq_or_lt with rfl | hapos
  · rw [Real.zero_rpow (hp.trans_le hpq).ne', Real.zero_rpow hp.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hapos ha1 hpq

/-- For $p > 0$, `lpDiscSum n p` is metrically bounded (contained in the unit closed ball). -/
theorem isBounded_lpDiscSum {n : ℕ} {p : ℝ} (hp : 0 < p) :
    IsBounded (lpDiscSum n p) := by
  refine (isBounded_closedBall
    (x := (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (r := 1)).subset fun x hx ↦ ?_
  rw [mem_lpDiscSum_iff] at hx
  have h1 : ‖x.1‖ ^ p < 1 := by linarith [Real.rpow_nonneg (norm_nonneg x.2) p]
  have h2 : ‖x.2‖ ^ p < 1 := by linarith [Real.rpow_nonneg (norm_nonneg x.1) p]
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (norm_le_one_of_rpow_lt_one hp h1) (norm_le_one_of_rpow_lt_one hp h2)

/-- `lpDiscSum n p` is centrally symmetric with respect to the origin. -/
theorem symm_lpDiscSum {n : ℕ} {p : ℝ}
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ lpDiscSum n p) : -x ∈ lpDiscSum n p := by
  simpa using hx

/-- Membership in `lpDiscSum n p` is invariant under negation. -/
theorem neg_mem_lpDiscSum_iff {n : ℕ} {p : ℝ}
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    -x ∈ lpDiscSum n p ↔ x ∈ lpDiscSum n p := by
  simp

/-- For $0 < p \le q$, the $\ell_p$-sums are nested: `lpDiscSum n p ⊆ lpDiscSum n q`. -/
theorem lpDiscSum_mono {n : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    lpDiscSum n p ⊆ lpDiscSum n q := by
  intro x hx
  rw [mem_lpDiscSum_iff] at hx ⊢
  have h1 : ‖x.1‖ ≤ 1 := norm_le_one_of_rpow_lt_one hp
    (by linarith [Real.rpow_nonneg (norm_nonneg x.2) p])
  have h2 : ‖x.2‖ ≤ 1 := norm_le_one_of_rpow_lt_one hp
    (by linarith [Real.rpow_nonneg (norm_nonneg x.1) p])
  linarith [rpow_le_rpow_of_nonneg_le_one (norm_nonneg x.1) h1 hp hpq,
    rpow_le_rpow_of_nonneg_le_one (norm_nonneg x.2) h2 hp hpq]

private lemma norm_comb_rpow_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : E) :
    ‖a • u + b • v‖ ^ p ≤ a * ‖u‖ ^ p + b * ‖v‖ ^ p := by
  have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
    calc
      ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
      _ = a * ‖u‖ + b * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  exact (Real.rpow_le_rpow (norm_nonneg _) htri ( zero_le_one.trans hp )).trans
    ((convexOn_rpow hp).2 (mem_Ici.mpr (norm_nonneg u)) (mem_Ici.mpr (norm_nonneg v)) ha hb hab)

/-- For $p \ge 1$, `lpDiscSum n p` is convex in $\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem convex_lpDiscSum {n : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    Convex ℝ (lpDiscSum n p) := by
  intro x hx y hy a b ha hb hab
  rw [mem_lpDiscSum_iff] at hx hy ⊢
  have h1 := norm_comb_rpow_le hp ha hb hab x.1 y.1
  have h2 := norm_comb_rpow_le hp ha hb hab x.2 y.2
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  rcases ha.eq_or_lt with rfl | hapos
  · have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · linarith [mul_lt_mul_of_pos_left hx hapos, mul_le_mul_of_nonneg_left hy.le hb]

/-- Sharpness of `convex_lpDiscSum`: for $n \ge 1$ and $0 < p < 1$, `lpDiscSum n p` is not
convex. -/
theorem not_convex_lpDiscSum_of_lt_one {n : ℕ} [NeZero n] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ Convex ℝ (lpDiscSum n p) := by
  intro hconv
  set r : ℝ := (2 : ℝ) ^ (-(1 - p) / (2 * p))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hrp : r ^ p = (2 : ℝ) ^ (-(1 - p) / 2) := by
    rw [← Real.rpow_mul two_pos.le]
    congr 1; field_simp [hp0.ne']
  have hrp_lt : r ^ p < 1 := by
    rw [hrp]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := (r • e₀, 0)
  let v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := (0, r • e₀)
  have hu : u ∈ lpDiscSum n p := by
    simp [u, norm_smul, he₀, abs_of_pos hr_pos, Real.zero_rpow hp0.ne', hrp_lt]
  have hv : v ∈ lpDiscSum n p := by
    simp [v, norm_smul, he₀, abs_of_pos hr_pos, Real.zero_rpow hp0.ne', hrp_lt]
  have hmid := hconv hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [mem_lpDiscSum_iff] at hmid
  have hnorm1 : ‖((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v).1‖ = r / 2 := by
    simp [u, v, norm_smul, he₀, abs_of_pos hr_pos, div_eq_inv_mul]
  have hnorm2 : ‖((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v).2‖ = r / 2 := by
    simp [u, v, norm_smul, he₀, abs_of_pos hr_pos, div_eq_inv_mul]
  rw [hnorm1, hnorm2] at hmid
  have hval : 2 * (r / 2) ^ p = (2 : ℝ) ^ ((1 - p) / 2) := by
    rw [Real.div_rpow hr_pos.le two_pos.le, hrp, div_eq_mul_inv, ← Real.rpow_neg two_pos.le,
      ← Real.rpow_add two_pos]
    have h2 : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    nth_rw 1 [h2]
    rw [← Real.rpow_add two_pos]
    congr 1; ring
  have hgt : 1 < 2 * (r / 2) ^ p := by
    rw [hval]
    exact Real.one_lt_rpow one_lt_two (by linarith)
  linarith

/-- At $p = 2$, the $\ell_2$-sum of two unit Lagrangian balls equals the unit open symplectic ball
$B^{2n}(1)$. -/
theorem lpDiscSum_two_eq_symplecticBall_one (n : ℕ) :
    lpDiscSum n 2 = symplecticBall n 1 := by
  ext x
  rw [mem_lpDiscSum_iff, mem_symplecticBall_iff_sq zero_lt_one, Real.rpow_two, Real.rpow_two,
    one_pow]

end CarrierAPI

/-! ### 2. Ostrover--Ramos Gromov-Width Formula ($p \ge 2$) -/

section OstroverRamosPillar

private lemma four_mul_integral_one_sub_rpow_eq_gamma {p : ℝ} (hp : 0 < p) :
    4 * (∫ t in (0 : ℝ)..1, (1 - t ^ p) ^ (1 / p)) =
      4 * Real.Gamma (1 + 1 / p) ^ 2 / Real.Gamma (1 + 2 / p) := by
  have hb : 0 < 1 + 1 / p := by positivity
  have hexp : (1 + 1 / p) - 1 = 1 / p := by ring
  have hint := TauCeti.integral_one_sub_rpow_rpow hp hb
  rw [hexp, ProbabilityTheory.beta] at hint
  have hp_inv : p⁻¹ = 1 / p := (one_div p).symm
  have hsum : p⁻¹ + (1 + 1 / p) = 1 + 2 / p := by rw [hp_inv]; ring
  have hg_rec : Real.Gamma (1 + 1 / p) = (1 / p) * Real.Gamma (1 / p) := by
    rw [add_comm (1 : ℝ), Real.Gamma_add_one (one_div_ne_zero hp.ne')]
  have hg_inv : Real.Gamma p⁻¹ = p * Real.Gamma (1 + 1 / p) := by
    rw [hp_inv, hg_rec]; field_simp [hp.ne']
  rw [hint, hg_inv, hsum]
  have hg2_ne : Real.Gamma (1 + 2 / p) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hp.ne', hg2_ne]

private lemma rpow_inv_add_le {p u v : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ (1 / p) ≤ u ^ (1 / p) + v ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set a := u ^ (1 / p)
  set b := v ^ (1 / p)
  have ha : 0 ≤ a := Real.rpow_nonneg hu _
  have hb : 0 ≤ b := Real.rpow_nonneg hv _
  rcases (add_nonneg ha hb).eq_or_lt with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hu0 : u = 0 := by
      have h : a ^ p = u := by
        rw [← Real.rpow_mul hu, one_div_mul_cancel hp0.ne', Real.rpow_one]
      rw [ha0, Real.zero_rpow hp0.ne'] at h; exact h.symm
    have hv0 : v = 0 := by
      have h : b ^ p = v := by
        rw [← Real.rpow_mul hv, one_div_mul_cancel hp0.ne', Real.rpow_one]
      rw [hb0, Real.zero_rpow hp0.ne'] at h; exact h.symm
    rw [hu0, hv0, add_zero, Real.zero_rpow (one_div_pos.mpr hp0).ne', ha0, hb0, add_zero]
  · have hap : a ^ p = u := by
      rw [← Real.rpow_mul hu, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hbp : b ^ p = v := by
      rw [← Real.rpow_mul hv, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have h1 : (a / (a + b)) ^ p ≤ a / (a + b) := by
      simpa using rpow_le_rpow_of_nonneg_le_one (div_nonneg ha hab_pos.le)
        ((div_le_one hab_pos).mpr (by linarith)) one_pos hp
    have h2 : (b / (a + b)) ^ p ≤ b / (a + b) := by
      simpa using rpow_le_rpow_of_nonneg_le_one (div_nonneg hb hab_pos.le)
        ((div_le_one hab_pos).mpr (by linarith)) one_pos hp
    have hsum_le : (a / (a + b)) ^ p + (b / (a + b)) ^ p ≤ 1 := by
      have hadd : a / (a + b) + b / (a + b) = 1 := by field_simp [hab_pos.ne']
      linarith
    rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, hap, hbp] at hsum_le
    have huv_le : u + v ≤ (a + b) ^ p := by
      have hpos_p : 0 < (a + b) ^ p := Real.rpow_pos_of_pos hab_pos p
      have hm := mul_le_mul_of_nonneg_right hsum_le hpos_p.le
      rwa [add_mul, div_mul_cancel₀ _ hpos_p.ne', div_mul_cancel₀ _ hpos_p.ne', one_mul] at hm
    calc
      (u + v) ^ (1 / p) ≤ ((a + b) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (add_nonneg hu hv) huv_le (by positivity)
      _ = a + b := by
        rw [← Real.rpow_mul hab_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma rpow_add_sq_sub_le {p δ s : ℝ} (hp : 2 ≤ p) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (s + δ ^ 2) ^ (p / 2) - s ^ (p / 2) ≤ (1 + δ ^ 2) ^ (p / 2) - 1 := by
  have hp2 : 0 ≤ p / 2 := by positivity
  have hcont : ContinuousOn (fun u : ℝ ↦ (u + δ ^ 2) ^ (p / 2) - u ^ (p / 2)) (Ici 0) :=
    ((continuousOn_id.add continuousOn_const).rpow_const fun _ _ ↦ Or.inr hp2).sub
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp2)
  have hd_at : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun x : ℝ ↦ (x + δ ^ 2) ^ (p / 2) - x ^ (p / 2))
        ((p / 2) * (u + δ ^ 2) ^ (p / 2 - 1) - (p / 2) * u ^ (p / 2 - 1)) u := fun u hu ↦ by
    have huδ : 0 < u + δ ^ 2 := by linarith [sq_nonneg δ]
    have h1' : HasDerivAt (fun x : ℝ ↦ (x + δ ^ 2) ^ (p / 2))
        ((p / 2) * (u + δ ^ 2) ^ (p / 2 - 1)) u := by
      simpa using ((hasDerivAt_id u).add_const (δ ^ 2)).rpow_const (p := p / 2) (Or.inl huδ.ne')
    exact h1'.sub (Real.hasDerivAt_rpow_const (Or.inl hu.ne'))
  have hmono : MonotoneOn (fun u : ℝ ↦ (u + δ ^ 2) ^ (p / 2) - u ^ (p / 2)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Ici] at hu
      exact (hd_at u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hu
      rw [(hd_at u hu).deriv]
      have hle : u ^ (p / 2 - 1) ≤ (u + δ ^ 2) ^ (p / 2 - 1) :=
        Real.rpow_le_rpow hu.le (by linarith [sq_nonneg δ]) (by linarith)
      nlinarith
  have hval := hmono (mem_Ici.mpr hs0) (mem_Ici.mpr zero_le_one) hs1
  simpa using hval

private lemma gromovWidth_lpDiscSum_le_of_pos_delta {p δ : ℝ} (hp : 2 ≤ p) (hδ : 0 < δ) :
    gromovWidth 2 (lpDiscSum 2 p) ≤
      ENNReal.ofReal
        (4 * (∫ t in (0 : ℝ)..1, (1 - t ^ p) ^ (1 / p)) +
          4 * ((1 + δ ^ 2) ^ (p / 2) - 1 + δ) ^ (1 / p)) := by
  have hp0 : 0 < p := two_pos.trans_le hp
  set M : ℝ := (1 + δ ^ 2) ^ (p / 2) + δ
  have h1δ_ge : 1 ≤ (1 + δ ^ 2) ^ (p / 2) :=
    Real.one_le_rpow (by linarith [sq_pos_of_pos hδ]) (by positivity)
  have hM_gt : (1 + δ ^ 2) ^ (p / 2) < M := by dsimp [M]; linarith
  have hM_pos : 0 < M := by linarith
  have h1δ_lt : 1 + δ ^ 2 < M ^ (2 / p) := by
    have heq : ((1 + δ ^ 2) ^ (p / 2)) ^ (2 / p) = 1 + δ ^ 2 := by
      rw [← Real.rpow_mul (by positivity), show p / 2 * (2 / p) = 1 by field_simp [hp0.ne'],
        Real.rpow_one]
    rw [← heq]
    exact Real.rpow_lt_rpow (by positivity) hM_gt (by positivity)
  set b : ℝ := √(M ^ (2 / p) - δ ^ 2)
  have hb_sq_gt : 1 < M ^ (2 / p) - δ ^ 2 := by linarith
  have hb_gt : 1 < b := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hb_sq_gt
  let w : ℝ → ℝ := fun t ↦ (M - (t ^ 2 + δ ^ 2) ^ (p / 2)) ^ (1 / p)
  have hw_sub_pos : ∀ t ∈ Ioo (-b) b, 0 < M - (t ^ 2 + δ ^ 2) ^ (p / 2) := fun t ht ↦ by
    have habs : |t| < b := abs_lt.mpr ht
    have hsq_lt : t ^ 2 < b ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg t]) habs
    have hb_sq : b ^ 2 = M ^ (2 / p) - δ ^ 2 := Real.sq_sqrt (by linarith)
    have htδ_lt : t ^ 2 + δ ^ 2 < M ^ (2 / p) := by linarith
    have hrp := Real.rpow_lt_rpow (by positivity) htδ_lt (by positivity : 0 < p / 2)
    have hM_eq : (M ^ (2 / p)) ^ (p / 2) = M := by
      rw [← Real.rpow_mul hM_pos.le, show 2 / p * (p / 2) = 1 by field_simp [hp0.ne'],
        Real.rpow_one]
    linarith
  have hw_pos : ∀ t ∈ Ioo (-b) b, 0 < w t := fun t ht ↦
    Real.rpow_pos_of_pos (hw_sub_pos t ht) _
  have hw_even : ∀ t, w (-t) = w t := fun t ↦ by simp [w]
  have hw_smooth : ContDiffOn ℝ ∞ w (Ioo (-b) b) := by
    have hbase : ContDiff ℝ ∞ (fun t : ℝ ↦ M - (t ^ 2 + δ ^ 2) ^ (p / 2)) :=
      contDiff_const.sub (((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne
        fun t ↦ (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hδ)).ne')
    exact hbase.contDiffOn.rpow_const_of_ne fun t ht ↦ (hw_sub_pos t ht).ne'
  have hsub : lpDiscSum 2 p ⊆ Symplectic.planarSubgraph 2 1 w := by
    intro z hz
    rw [mem_lpDiscSum_iff] at hz
    rw [Symplectic.mem_planarSubgraph_iff]
    have hq0_le : |z.1 0| ≤ ‖z.1‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 0
    have hp0_le : |z.2 0| ≤ ‖z.2‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z.2 0
    have hqp_lt : |z.1 0| ^ p + |z.2 0| ^ p < 1 :=
      lt_of_le_of_lt
        (add_le_add (Real.rpow_le_rpow (abs_nonneg _) hq0_le hp0.le)
          (Real.rpow_le_rpow (abs_nonneg _) hp0_le hp0.le))
        hz
    have hq0_lt_one : |z.1 0| < 1 := by
      by_contra hge; push Not at hge
      linarith [Real.one_le_rpow hge hp0.le, Real.rpow_nonneg (abs_nonneg (z.2 0)) p]
    refine ⟨hq0_lt_one, ?_⟩
    have hsq_rpow : ((z.1 0) ^ 2) ^ (p / 2) = |z.1 0| ^ p := by
      rw [← sq_abs, ← Real.rpow_natCast |z.1 0| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    have hmono_q :=
      rpow_add_sq_sub_le hp (sq_nonneg (z.1 0)) (by nlinarith [abs_lt.mp hq0_lt_one]) (δ := δ)
    rw [hsq_rpow] at hmono_q
    have hp0_rpow_lt : |z.2 0| ^ p < M - ((z.1 0) ^ 2 + δ ^ 2) ^ (p / 2) := by
      dsimp only [M]; linarith
    have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg (abs_nonneg _) p) hp0_rpow_lt
      (one_div_pos.mpr hp0)
    rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hrp
  have hw_cont : ContinuousOn w (Icc (-1) 1) :=
    hw_smooth.continuousOn.mono (Icc_subset_Ioo (by linarith) hb_gt)
  have hint_neg : IntervalIntegrable w volume (-1) 0 :=
    (hw_cont.mono (by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      exact Icc_subset_Icc_right zero_le_one)).intervalIntegrable
  have hint_pos : IntervalIntegrable w volume 0 1 :=
    (hw_cont.mono (by
      rw [uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left (by norm_num : (-1 : ℝ) ≤ 0))).intervalIntegrable
  have hsym : (∫ t in (-1 : ℝ)..0, w t) = ∫ t in (0 : ℝ)..1, w t := by
    simpa [hw_even] using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) w).symm
  have htwo_eq : 2 * (∫ t in (-1 : ℝ)..1, w t) = 4 * ∫ t in (0 : ℝ)..1, w t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) hint_neg hint_pos, hsym]
    ring
  set err := (1 + δ ^ 2) ^ (p / 2) - 1 + δ
  have herr_nn : 0 ≤ err := by dsimp [err]; linarith
  have hcont_lim : ContinuousOn (fun t : ℝ ↦ (1 - t ^ p) ^ (1 / p)) (Icc 0 1) := by
    refine ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr (by positivity)
    exact continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le)
  have hint_lim : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ p) ^ (1 / p)) volume 0 1 :=
    (by rwa [uIcc_of_le zero_le_one] :
      ContinuousOn (fun t : ℝ ↦ (1 - t ^ p) ^ (1 / p)) [[0, 1]]).intervalIntegrable
  have hint_le : (∫ t in (0 : ℝ)..1, w t) ≤
      (∫ t in (0 : ℝ)..1, (1 - t ^ p) ^ (1 / p)) + err ^ (1 / p) := by
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, w t ≤ (1 - t ^ p) ^ (1 / p) + err ^ (1 / p) :=
      fun t ht ↦ by
        have ht_pow : t ^ p ≤ (t ^ 2 + δ ^ 2) ^ (p / 2) := by
          have heq : (t ^ 2) ^ (p / 2) = t ^ p := by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1]; congr 1; push_cast; ring
          rw [← heq]
          exact Real.rpow_le_rpow (sq_nonneg t) (by linarith [sq_nonneg δ]) (by positivity)
        have h1t_nn : 0 ≤ 1 - t ^ p := sub_nonneg.mpr (Real.rpow_le_one ht.1 ht.2 hp0.le)
        have hM_le : M - (t ^ 2 + δ ^ 2) ^ (p / 2) ≤ (1 - t ^ p) + err := by
          dsimp only [M, err]; linarith
        exact (Real.rpow_le_rpow
          (hw_sub_pos t ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hb_gt⟩).le hM_le
          (by positivity)).trans (rpow_inv_add_le (by linarith) h1t_nn herr_nn)
    have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one hint_pos
      (hint_lim.add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add hint_lim intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hm
    exact hm
  refine (gromovWidth_mono hsub).trans
    ((Symplectic.gromovWidth_planarSubgraph_le 2 zero_lt_one hb_gt hw_smooth hw_pos
      hw_even).trans ?_)
  exact ENNReal.ofReal_le_ofReal (by rw [htwo_eq]; linarith)

private lemma gromovWidth_lpDiscSum_le_integral {p : ℝ} (hp : 2 ≤ p) :
    gromovWidth 2 (lpDiscSum 2 p) ≤
      ENNReal.ofReal (4 * ∫ t in (0 : ℝ)..1, (1 - t ^ p) ^ (1 / p)) := by
  have hp0 : 0 < p := two_pos.trans_le hp
  have hint_nn : 0 ≤ 4 * ∫ t in (0 : ℝ)..1, (1 - t ^ p) ^ (1 / p) := by
    refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_)
    exact Real.rpow_nonneg (sub_nonneg.mpr (Real.rpow_le_one ht.1 ht.2 hp0.le)) _
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let errFn : ℝ → ℝ := fun δ ↦ 4 * ((1 + δ ^ 2) ^ (p / 2) - 1 + |δ|) ^ (1 / p)
  have hcont_err : Continuous errFn := by
    have hc1 : Continuous fun δ : ℝ ↦ (1 + δ ^ 2) ^ (p / 2) - 1 + |δ| :=
      (((continuous_const.add (continuous_id.pow 2)).rpow_const
        fun _ ↦ Or.inr (by positivity)).sub continuous_const).add continuous_abs
    exact continuous_const.mul (hc1.rpow_const fun _ ↦ Or.inr (by positivity))
  have herr0 : errFn 0 = 0 := by
    simp [errFn, Real.zero_rpow (inv_pos.mpr hp0).ne']
  have hε_pos : (0 : ℝ) < (ε : ℝ) := ε.coe_pos.mpr hε
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.continuousAt_iff.mp (hcont_err.continuousAt (x := 0)) (ε : ℝ) hε_pos
  let δ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hdist : dist δ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; dsimp only [δ]; linarith
  have herr_lt : errFn δ < (ε : ℝ) := by
    have h := hr_ball hdist
    rw [herr0, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have herr_eq : errFn δ = 4 * ((1 + δ ^ 2) ^ (p / 2) - 1 + δ) ^ (1 / p) := by
    simp [errFn, abs_of_pos hδ_pos]
  rw [herr_eq] at herr_lt
  refine (gromovWidth_lpDiscSum_le_of_pos_delta hp hδ_pos).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hint_nn ε.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma cos_sin_abs_rpow_pos' (p θ : ℝ) :
    0 < |Real.cos θ| ^ p + |Real.sin θ| ^ p := by
  by_contra hle; push Not at hle
  have hc0 : |Real.cos θ| ^ p = 0 :=
    le_antisymm (by linarith [Real.rpow_nonneg (abs_nonneg (Real.sin θ)) p])
      (Real.rpow_nonneg (abs_nonneg _) p)
  have hs0 : |Real.sin θ| ^ p = 0 :=
    le_antisymm (by linarith [Real.rpow_nonneg (abs_nonneg (Real.cos θ)) p])
      (Real.rpow_nonneg (abs_nonneg _) p)
  have hne : Real.cos θ ≠ 0 ∨ Real.sin θ ≠ 0 := by
    by_contra hboth; push Not at hboth
    have h1 := Real.cos_sq_add_sin_sq θ
    rw [hboth.1, hboth.2] at h1; norm_num at h1
  rcases hne with hc | hs
  · exact (Real.rpow_pos_of_pos (abs_pos.mpr hc) p).ne' hc0
  · exact (Real.rpow_pos_of_pos (abs_pos.mpr hs) p).ne' hs0

private lemma integral_cos_sin_rpow_quarter_eq {p : ℝ} (hp : 0 < p) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
      (|Real.cos θ| ^ p + |Real.sin θ| ^ p) ^ (-(2 / p))) =
      2 * ∫ t in (0 : ℝ)..1, (1 - t ^ p) ^ (1 / p) := by
  let g : ℝ → ℝ := fun t ↦ |1 - |t| ^ p| ^ (1 / p)
  have hg_cont : Continuous g :=
    (continuous_abs.comp (continuous_const.sub
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le))).rpow_const
      fun _ ↦ Or.inr (by positivity)
  let I : ℝ → ℝ := fun u ↦ ∫ t in (1 : ℝ)..u, g t
  have hI_deriv : ∀ u : ℝ, HasDerivAt I (g u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 1 u)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hI_cont : Continuous I :=
    Differentiable.continuous fun u ↦ (hI_deriv u).differentiableAt
  let K : ℝ → ℝ := fun θ ↦ |Real.cos θ| ^ p + |Real.sin θ| ^ p
  have hK_cont : Continuous K :=
    ((continuous_abs.comp Real.continuous_cos).rpow_const fun _ ↦ Or.inr hp.le).add
      ((continuous_abs.comp Real.continuous_sin).rpow_const fun _ ↦ Or.inr hp.le)
  let r : ℝ → ℝ := fun θ ↦ (K θ) ^ (-(1 / p))
  have hr_cont : Continuous r :=
    hK_cont.rpow_const fun θ ↦ Or.inl (cos_sin_abs_rpow_pos' p θ).ne'
  let x : ℝ → ℝ := fun θ ↦ r θ * Real.cos θ
  let y : ℝ → ℝ := fun θ ↦ r θ * Real.sin θ
  let F : ℝ → ℝ := fun θ ↦ x θ * y θ - 2 * I (x θ)
  have hF_cont : Continuous F :=
    ((hr_cont.mul Real.continuous_cos).mul (hr_cont.mul Real.continuous_sin)).sub
      (continuous_const.mul (hI_cont.comp (hr_cont.mul Real.continuous_cos)))
  have hF_deriv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt F ((K θ) ^ (-(2 / p))) θ := fun θ hθ ↦ by
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    have hK_ev : K =ᶠ[𝓝 θ] fun u ↦ Real.cos u ^ p + Real.sin u ^ p := by
      refine Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hθ) fun u hu ↦ ?_
      have hc : 0 < Real.cos u :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
      have hs : 0 < Real.sin u :=
        Real.sin_pos_of_mem_Ioo ⟨hu.1, by linarith [hu.2, Real.pi_pos]⟩
      simp [K, abs_of_pos hc, abs_of_pos hs]
    have hK_diff : DifferentiableAt ℝ K θ := by
      have hd_pos : DifferentiableAt ℝ (fun u ↦ Real.cos u ^ p + Real.sin u ^ p) θ :=
        (((Real.hasDerivAt_cos θ).rpow_const (Or.inl hcos.ne')).add
          ((Real.hasDerivAt_sin θ).rpow_const (Or.inl hsin.ne'))).differentiableAt
      exact hd_pos.congr_of_eventuallyEq hK_ev
    have hr_diff : DifferentiableAt ℝ r θ :=
      hK_diff.rpow_const (Or.inl (cos_sin_abs_rpow_pos' p θ).ne')
    set r' := deriv r θ
    have hr_hd : HasDerivAt r r' θ := hr_diff.hasDerivAt
    have hx_hd : HasDerivAt x (r' * Real.cos θ + r θ * (-Real.sin θ)) θ :=
      hr_hd.mul (Real.hasDerivAt_cos θ)
    have hy_hd : HasDerivAt y (r' * Real.sin θ + r θ * Real.cos θ) θ :=
      hr_hd.mul (Real.hasDerivAt_sin θ)
    have hIx_hd : HasDerivAt (fun u ↦ I (x u))
        (g (x θ) * (r' * Real.cos θ + r θ * (-Real.sin θ))) θ :=
      (hI_deriv (x θ)).comp θ hx_hd
    have hF_hd := (hx_hd.mul hy_hd).sub (hIx_hd.const_mul 2)
    have hr_pos : 0 < r θ := Real.rpow_pos_of_pos (cos_sin_abs_rpow_pos' p θ) _
    have hx_pos : 0 < x θ := mul_pos hr_pos hcos
    have hy_pos : 0 < y θ := mul_pos hr_pos hsin
    have hK_eq : K θ = Real.cos θ ^ p + Real.sin θ ^ p := by
      simp [K, abs_of_pos hcos, abs_of_pos hsin]
    have hrp : r θ ^ p = (K θ)⁻¹ := by
      dsimp only [r]
      rw [← Real.rpow_mul (cos_sin_abs_rpow_pos' p θ).le,
        show -(1 / p) * p = -1 by field_simp [hp.ne'], Real.rpow_neg_one]
    have hxp : x θ ^ p = Real.cos θ ^ p / K θ := by
      dsimp only [x]
      rw [Real.mul_rpow hr_pos.le hcos.le, hrp, div_eq_inv_mul]
    have hyp : y θ ^ p = Real.sin θ ^ p / K θ := by
      dsimp only [y]
      rw [Real.mul_rpow hr_pos.le hsin.le, hrp, div_eq_inv_mul]
    have hg_eq : g (x θ) = y θ := by
      have h1x : 1 - |x θ| ^ p = y θ ^ p := by
        rw [abs_of_pos hx_pos, hxp, hyp, hK_eq]
        have hK_ne : (Real.cos θ ^ p + Real.sin θ ^ p) ≠ 0 := by positivity
        field_simp [hK_ne]
        ring
      dsimp only [g]
      rw [h1x, abs_of_pos (Real.rpow_pos_of_pos hy_pos p), ← Real.rpow_mul hy_pos.le,
        mul_one_div_cancel hp.ne', Real.rpow_one]
    have hr_sq : r θ ^ 2 = (K θ) ^ (-(2 / p)) := by
      dsimp only [r]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (cos_sin_abs_rpow_pos' p θ).le]
      congr 1; push_cast; ring
    refine hF_hd.congr_deriv ?_
    rw [hg_eq]
    dsimp only [x, y]
    have htrig := Real.sin_sq_add_cos_sq θ
    calc
      (r' * Real.cos θ + r θ * -Real.sin θ) * (r θ * Real.sin θ) +
          r θ * Real.cos θ * (r' * Real.sin θ + r θ * Real.cos θ) -
          2 * (r θ * Real.sin θ * (r' * Real.cos θ + r θ * -Real.sin θ)) =
        r θ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = r θ ^ 2 := by rw [htrig, mul_one]
      _ = K θ ^ (-(2 / p)) := hr_sq
  have hcont_Kpow : Continuous fun θ ↦ (K θ) ^ (-(2 / p)) :=
    hK_cont.rpow_const fun θ ↦ Or.inl (cos_sin_abs_rpow_pos' p θ).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by positivity : (0 : ℝ) ≤ Real.pi / 2) hF_cont.continuousOn hF_deriv
    (hcont_Kpow.intervalIntegrable 0 (Real.pi / 2))
  have hx0 : x 0 = 1 := by
    simp [x, r, K, Real.zero_rpow hp.ne']
  have hy0 : y 0 = 0 := by simp [y]
  have hx_pi2 : x (Real.pi / 2) = 0 := by simp [x]
  have hF0 : F 0 = 0 := by
    simp [F, I, hx0, hy0]
  have hF_pi2 : F (Real.pi / 2) = 2 * ∫ t in (0 : ℝ)..1, (1 - t ^ p) ^ (1 / p) := by
    have hsym : I 0 = -∫ t in (0 : ℝ)..1, g t := intervalIntegral.integral_symm 0 1
    have hg_int : (∫ t in (0 : ℝ)..1, g t) = ∫ t in (0 : ℝ)..1, (1 - t ^ p) ^ (1 / p) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      have h1t : 0 ≤ 1 - t ^ p := sub_nonneg.mpr (Real.rpow_le_one ht.1 ht.2 hp.le)
      dsimp only [g]
      rw [abs_of_nonneg ht.1, abs_of_nonneg h1t]
    simp only [F, hx_pi2, zero_mul, hsym, hg_int]
    ring
  rw [hftc, hF_pi2, hF0, sub_zero]

private lemma lpAngleIntegral_eq_four_mul_integral {p : ℝ} (hp : 0 < p) :
    Symplectic.lpAngleIntegral p = 4 * ∫ t in (0 : ℝ)..1, (1 - t ^ p) ^ (1 / p) := by
  let f : ℝ → ℝ := fun θ ↦ (|Real.cos θ| ^ p + |Real.sin θ| ^ p) ^ (-(2 / p))
  have hf_cont : Continuous f :=
    (((continuous_abs.comp Real.continuous_cos).rpow_const fun _ ↦ Or.inr hp.le).add
      ((continuous_abs.comp Real.continuous_sin).rpow_const fun _ ↦ Or.inr hp.le)).rpow_const
      fun θ ↦ Or.inl (cos_sin_abs_rpow_pos' p θ).ne'
  have hdiv := intervalIntegral.integral_comp_div
    (f := fun θ ↦ f θ / 4) (a := (0 : ℝ)) (b := 2 * Real.pi) two_ne_zero
  have h2pi_div : 2 * Real.pi / 2 = Real.pi := by ring
  rw [zero_div, h2pi_div, smul_eq_mul] at hdiv
  have hstep1 : Symplectic.lpAngleIntegral p = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    rw [Symplectic.lpAngleIntegral_def]
    change 2 * (∫ ψ in (0 : ℝ)..(2 * Real.pi), f (ψ / 2) / 4) = _
    rw [hdiv, intervalIntegral.integral_div]; ring
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf_cont.intervalIntegrable 0 (Real.pi / 2))
    (hf_cont.intervalIntegrable (Real.pi / 2) Real.pi)
  have hrefl : (∫ θ in (Real.pi / 2)..Real.pi, f θ) = ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
    have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi / 2)
      f Real.pi
    have hpi_sub : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [hpi_sub, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [f, Real.cos_pi_sub, Real.sin_pi_sub, abs_neg]
  rw [hstep1, ← hadj, hrefl, ← two_mul, integral_cos_sin_rpow_quarter_eq hp]
  ring

/-- **Ostrover--Ramos Gromov-width theorem for $\ell_p$-sums of two discs.** For every exponent
$p \ge 2$, the Gromov width of the four-dimensional $\ell_p$-sum $D^2 \oplus_p D^2$ equals
$4\,\Gamma(1 + 1/p)^2 / \Gamma(1 + 2/p)$.

Reference: Y. Ostrover and V. G. B. Ramos, *Symplectic embeddings of $\ell_p$-sum of two discs*,
J. Topol. Anal. 14 (2022), no. 4, 793--821. -/
theorem ostrover_ramos_gromovWidth_lpSum_disc {p : ℝ} (hp : 2 ≤ p) :
    gromovWidth 2 (lpDiscSum 2 p) =
      ENNReal.ofReal (4 * Real.Gamma (1 + 1 / p) ^ 2 / Real.Gamma (1 + 2 / p)) := by
  have hp0 : 0 < p := two_pos.trans_le hp
  rw [← four_mul_integral_one_sub_rpow_eq_gamma hp0]
  refine le_antisymm (gromovWidth_lpDiscSum_le_integral hp) ?_
  rw [← lpAngleIntegral_eq_four_mul_integral hp0, lpDiscSum_def]
  exact Symplectic.gromovWidth_lpAngleIntegral_le hp

end OstroverRamosPillar

/-! ### 3. Base Cases and Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section StandardLeanAxiomsBaseCases

/-- **Base case (under standard Lean axioms) ($p = 2$, all $n \ge 1$):** in every dimension $2n \ge
  2$, the Gromov width
of `lpDiscSum n 2` equals $4\,\Gamma(1 + 1/2)^2 / \Gamma(1 + 2/2) = \pi$, proved unconditionally via
`lpDiscSum_two_eq_symplecticBall_one` and Gromov's non-squeezing theorem. -/
theorem gromovWidth_lpDiscSum_two_eq (n : ℕ) [NeZero n] :
    gromovWidth n (lpDiscSum n 2) =
      ENNReal.ofReal (4 * Real.Gamma (1 + 1 / (2 : ℝ)) ^ 2 / Real.Gamma (1 + 2 / (2 : ℝ))) := by
  rw [lpDiscSum_two_eq_symplecticBall_one, gromovWidth_symplecticBall zero_lt_one]
  congr 1
  have h1 : (1 : ℝ) + 1 / 2 = 1 / 2 + 1 := by ring
  have h2 : (1 : ℝ) + 2 / 2 = 2 := by norm_num
  rw [h1, h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.Gamma_two,
    mul_pow, Real.sq_sqrt Real.pi_nonneg]
  ring

/-- **Inclusion ($p \ge 2$): (under standard Lean axioms)** for every $n \in \mathbb{N}$ and $p \ge
  2$, the unit open
symplectic ball $B^{2n}(1)$ is contained in `lpDiscSum n p`. -/
theorem symplecticBall_one_subset_lpDiscSum {n : ℕ} {p : ℝ} (hp : 2 ≤ p) :
    symplecticBall n 1 ⊆ lpDiscSum n p := by
  rw [← lpDiscSum_two_eq_symplecticBall_one]
  exact lpDiscSum_mono two_pos hp

/-- Monotonicity of the Gromov width of `lpDiscSum n p` in the exponent $p > 0$. -/
theorem gromovWidth_lpDiscSum_mono {n : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    gromovWidth n (lpDiscSum n p) ≤ gromovWidth n (lpDiscSum n q) :=
  gromovWidth_mono (lpDiscSum_mono hp hpq)

/-- **Lower bound ($p \ge 2$): (under standard Lean axioms)** for every $n \in \mathbb{N}$ and $p
  \ge 2$,
$\pi \le c_G(D^n \oplus_p D^n)$. -/
theorem ofReal_pi_le_gromovWidth_lpDiscSum {n : ℕ} {p : ℝ} (hp : 2 ≤ p) :
    ENNReal.ofReal Real.pi ≤ gromovWidth n (lpDiscSum n p) := by
  simpa using (ofReal_pi_mul_sq_le_gromovWidth_symplecticBall (n := n) zero_lt_one).trans
    (gromovWidth_mono (symplecticBall_one_subset_lpDiscSum hp))

end StandardLeanAxiomsBaseCases

section SharpnessAtOne

/-- **Liouville volume preservation:** any symplectic embedding of an open subset
$U \subseteq \mathbb{R}^n \times \mathbb{R}^n$ preserves Lebesgue `volume`. -/
theorem SymplecticForm.IsSymplecticEmbeddingOn.volume_image_eq {n : ℕ}
    {U W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U)
    (hf : (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn U W f) :
    volume (f '' U) = volume U := by
  have hhaar : Measure.IsAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨hdiff, _, hinj, hpres⟩ := SymplecticForm.isSymplecticEmbeddingOn_iff.mp hf
  have hf' : ∀ x ∈ U, HasFDerivWithinAt f (fderiv ℝ f x) U x := fun x hx ↦
    ((hdiff.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hdet : ∀ x ∈ U, (fderiv ℝ f x).det = 1 := by
    intro x hx
    let σ := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
    let L := (fderiv ℝ f x).toLinearMap
    have hinjL : Injective L := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      refine σ.nondegenerate.1 u fun v ↦ ?_
      have h := hpres x hx u v
      change σ (L u) (L v) = σ u v at h
      rw [hu] at h; dsimp only at h; rw [map_zero, LinearMap.zero_apply] at h
      exact h.symm
    let e := LinearEquiv.ofInjectiveEndo L hinjL
    have he : σ.IsSymplectomorphism σ e := SymplecticForm.isSymplectomorphism_iff.mpr (hpres x hx)
    have hcoe : (e : _ →ₗ[ℝ] _) = L := LinearMap.ext fun _ ↦ rfl
    rw [ContinuousLinearMap.det]
    change LinearMap.det L = 1
    rw [← hcoe]
    exact he.det_eq_one
  have hlint := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    volume hU.measurableSet hf' hinj (fun _ ↦ 1)
  rw [setLIntegral_one] at hlint
  rw [hlint, ← setLIntegral_one (s := U)]
  refine setLIntegral_congr_fun hU.measurableSet fun x hx ↦ ?_
  rw [hdet x hx, abs_one, ENNReal.ofReal_one, one_mul]

private lemma volume_ball_plane {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) =
      ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 * 1 := by
    rw [finrank_euclideanSpace_fin]
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfin]; norm_num)
  rw [InnerProductSpace.volume_ball_of_dim_even hfin (0 : EuclideanSpace ℝ (Fin 2)) r, hfin,
    mul_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

private lemma lintegral_eq_setLIntegral_of_outside_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) {f : α → ℝ≥0∞}
    (hf : ∀ x ∉ s, f x = 0) :
    ∫⁻ x, f x ∂μ = ∫⁻ x in s, f x ∂μ := by
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx, hf]

private def discConeSubgraph : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {z | ‖z.1‖ < 1 ∧ 0 ≤ z.2 ∧ z.2 < (1 - ‖z.1‖) ^ 2}

private lemma measurableSet_discConeSubgraph : MeasurableSet discConeSubgraph := by
  have h1 : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) × ℝ | ‖z.1‖ < 1} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).measurableSet
  have h2 : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 ≤ z.2} :=
    (isClosed_le continuous_const continuous_snd).measurableSet
  have h3 : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) × ℝ | z.2 < (1 - ‖z.1‖) ^ 2} :=
    (isOpen_lt continuous_snd
      ((continuous_const.sub (continuous_norm.comp continuous_fst)).pow 2)).measurableSet
  exact h1.inter (h2.inter h3)

private lemma setLIntegral_one_sub_norm_sq_plane :
    (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ENNReal.ofReal ((1 - ‖x‖) ^ 2)) = ENNReal.ofReal (Real.pi / 6) := by
  have hvert : (volume.prod volume) discConeSubgraph =
      ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ENNReal.ofReal ((1 - ‖x‖) ^ 2) := by
    rw [Measure.prod_apply measurableSet_discConeSubgraph,
      lintegral_eq_setLIntegral_of_outside_zero Metric.isOpen_ball.measurableSet]
    · refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
      rw [mem_ball_zero_iff] at hx
      have hpre : Prod.mk x ⁻¹' discConeSubgraph = Ico 0 ((1 - ‖x‖) ^ 2) := by
        ext t; simp [discConeSubgraph, hx]
      rw [hpre, Real.volume_Ico, sub_zero]
    · intro x hx
      rw [mem_ball_zero_iff] at hx
      have hpre : Prod.mk x ⁻¹' discConeSubgraph = ∅ := by
        ext t; simp [discConeSubgraph, hx]
      rw [hpre, measure_empty]
  have hhoriz : (volume.prod volume) discConeSubgraph =
      ∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal (Real.pi * (1 - √t) ^ 2) := by
    rw [Measure.prod_apply_symm measurableSet_discConeSubgraph,
      lintegral_eq_setLIntegral_of_outside_zero measurableSet_Ico]
    · refine setLIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
      have hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, t)) ⁻¹' discConeSubgraph =
          Metric.ball 0 (1 - √t) := by
        ext x
        simp only [mem_preimage, discConeSubgraph, mem_ofPred_eq, mem_ball_zero_iff, ht.1, true_and]
        refine ⟨fun ⟨hx1, htx⟩ ↦ ?_, fun hx ↦ ?_⟩
        · have hsub : 0 < 1 - ‖x‖ := sub_pos.mpr hx1
          have hsq : √t < 1 - ‖x‖ := (Real.sqrt_lt' hsub).mpr htx
          linarith
        · have hrt_nonneg : 0 ≤ √t := Real.sqrt_nonneg t
          refine ⟨by linarith, ?_⟩
          have hsq : √t ^ 2 = t := Real.sq_sqrt ht.1
          nlinarith
      have hsub_nonneg : 0 ≤ 1 - √t := by
        have hlt1 : √t < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht.2)
        linarith
      rw [hpre, volume_ball_plane hsub_nonneg]
    · intro t ht
      have hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, t)) ⁻¹' discConeSubgraph = ∅ := by
        ext x
        simp only [mem_preimage, discConeSubgraph, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hx1, ht0, htx⟩
        apply ht
        refine ⟨ht0, htx.trans_le ?_⟩
        nlinarith [norm_nonneg x]
      rw [hpre, measure_empty]
  have hint_eq : (∫ t in (0 : ℝ)..1, Real.pi * (1 - √t) ^ 2) = Real.pi / 6 := by
    have hcongr : ∫ t in (0 : ℝ)..1, Real.pi * (1 - √t) ^ 2 =
        Real.pi * ∫ t in (0 : ℝ)..1, ((1 : ℝ) - 2 * t ^ (1 / 2 : ℝ) + t) := by
      rw [← intervalIntegral.integral_const_mul]
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [← Real.sqrt_eq_rpow]
      have hsq : √t ^ 2 = t := Real.sq_sqrt ht.1.le
      rw [sub_sq, one_pow, mul_one, hsq]
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ 2 * t ^ (1 / 2 : ℝ)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2
    have hi3 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [hcongr, intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)), integral_id]
    norm_num
    ring
  have hcont : Continuous fun t : ℝ ↦ Real.pi * (1 - √t) ^ 2 :=
    continuous_const.mul ((continuous_const.sub Real.continuous_sqrt).pow 2)
  have hboch : ∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal (Real.pi * (1 - √t) ^ 2) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, Real.pi * (1 - √t) ^ 2) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, intervalIntegral.integral_of_le zero_le_one,
      ← ofReal_integral_eq_lintegral_ofReal (hcont.intervalIntegrable 0 1).1
        (Filter.Eventually.of_forall fun t ↦ mul_nonneg Real.pi_nonneg (sq_nonneg _))]
  rw [← hvert, hhoriz, hboch, hint_eq]

/-- **Volume at $p = 1$: (under standard Lean axioms)** the four-dimensional Lebesgue volume of the
  convex $\ell_1$-sum
`lpDiscSum 2 1` ($D^2 \oplus_1 D^2 \subseteq \mathbb{R}^2 \times \mathbb{R}^2$) is $\pi^2 / 6$. -/
theorem volume_lpDiscSum_two_one :
    volume (lpDiscSum 2 1) = ENNReal.ofReal (Real.pi ^ 2 / 6) := by
  have hmeas_set : MeasurableSet (lpDiscSum 2 1) := (isOpen_lpDiscSum one_pos).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas_set,
    lintegral_eq_setLIntegral_of_outside_zero
      (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1)).measurableSet]
  · have hmeas_fn : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal ((1 - ‖x‖) ^ 2) :=
      ((continuous_const.sub continuous_norm).pow 2).measurable.ennreal_ofReal
    have hslice : (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        volume (Prod.mk x ⁻¹' lpDiscSum 2 1)) =
        ENNReal.ofReal Real.pi *
          ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ENNReal.ofReal ((1 - ‖x‖) ^ 2) := by
      rw [← lintegral_const_mul _ hmeas_fn]
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
      rw [mem_ball_zero_iff] at hx
      have hpre : Prod.mk x ⁻¹' lpDiscSum 2 1 = Metric.ball 0 (1 - ‖x‖) := by
        ext y
        simp only [mem_preimage, mem_lpDiscSum_iff, Real.rpow_one, mem_ball_zero_iff]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hpre, volume_ball_plane (sub_nonneg.mpr hx.le),
        ENNReal.ofReal_mul Real.pi_nonneg]
    rw [hslice, setLIntegral_one_sub_norm_sq_plane, ← ENNReal.ofReal_mul Real.pi_nonneg]
    congr 1; ring
  · intro x hx
    rw [mem_ball_zero_iff, not_lt] at hx
    have hpre : Prod.mk x ⁻¹' lpDiscSum 2 1 = ∅ := by
      ext y
      simp only [mem_preimage, mem_lpDiscSum_iff, Real.rpow_one, mem_empty_iff_false, iff_false,
        not_lt]
      linarith [norm_nonneg y]
    rw [hpre, measure_empty]

/-- **Liouville upper bound at $p = 1$: (under standard Lean axioms)** the Gromov width of
  `lpDiscSum 2 1` satisfies
$c_G(D^2 \oplus_1 D^2) \le \pi / \sqrt{3}$. -/
theorem gromovWidth_lpDiscSum_two_one_le :
    gromovWidth 2 (lpDiscSum 2 1) ≤ ENNReal.ofReal (Real.pi / √3) := by
  rw [gromovWidth_def]
  refine iSup₂_le fun R hR ↦ iSup_le fun ⟨f, hf⟩ ↦ ?_
  have hmaps := (SymplecticForm.isSymplecticEmbeddingOn_iff.mp hf).2.1
  have hvol_le : volume (symplecticBall 2 R) ≤ volume (lpDiscSum 2 1) := by
    rw [← hf.volume_image_eq (isOpen_symplecticBall 2 R)]
    exact measure_mono hmaps.image_subset
  rw [volume_symplecticBall 2 R, volume_lpDiscSum_two_one] at hvol_le
  have hball_vol : ENNReal.ofReal R ^ (2 * 2) * ENNReal.ofReal (Real.pi ^ 2 / (2 : ℕ)!) =
      ENNReal.ofReal (R ^ 4 * (Real.pi ^ 2 / 2)) := by
    rw [Nat.factorial_two, Nat.cast_ofNat, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_mul (pow_nonneg hR.le 4)]
  rw [hball_vol] at hvol_le
  have hreal_le : R ^ 4 * (Real.pi ^ 2 / 2) ≤ Real.pi ^ 2 / 6 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
  have hrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hrt3_sq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsq_le : (Real.pi * R ^ 2) ^ 2 ≤ (Real.pi / √3) ^ 2 := by
    rw [div_pow, hrt3_sq]
    nlinarith
  have hcap_le : Real.pi * R ^ 2 ≤ Real.pi / √3 := by
    nlinarith [Real.pi_pos, sq_nonneg R, div_pos Real.pi_pos hrt3_pos]
  exact ENNReal.ofReal_le_ofReal hcap_le

/-- **Strict bound at $p = 1$: (under standard Lean axioms)** $c_G(D^2 \oplus_1 D^2) < 2$. -/
theorem gromovWidth_lpDiscSum_two_one_lt_two :
    gromovWidth 2 (lpDiscSum 2 1) < 2 := by
  refine gromovWidth_lpDiscSum_two_one_le.trans_lt ?_
  have hrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hrt3_sq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_div_lt : Real.pi / √3 < 2 := by
    rw [div_lt_iff₀ hrt3_pos]
    nlinarith [Real.pi_pos]
  rw [← ENNReal.ofReal_ofNat 2]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hpi_div_lt

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms) ($p = 1$):** the
  Ostrover--Ramos formula
$4\,\Gamma(1 + 1/p)^2 / \Gamma(1 + 2/p)$ fails at $p = 1$ (where `lpDiscSum 2 1` is still convex),
since $4\,\Gamma(2)^2 / \Gamma(3) = 2$ while $c_G(D^2 \oplus_1 D^2) < 2$. -/
theorem gromovWidth_lpDiscSum_two_one_ne_formula :
    gromovWidth 2 (lpDiscSum 2 1) ≠
      ENNReal.ofReal (4 * Real.Gamma (1 + 1 / (1 : ℝ)) ^ 2 / Real.Gamma (1 + 2 / (1 : ℝ))) := by
  have hrhs :
      ENNReal.ofReal (4 * Real.Gamma (1 + 1 / (1 : ℝ)) ^ 2 / Real.Gamma (1 + 2 / (1 : ℝ))) = 2 := by
    have h1 : (1 : ℝ) + 1 / 1 = 2 := by norm_num
    have h2 : (1 : ℝ) + 2 / 1 = 2 + 1 := by norm_num
    rw [h1, h2, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
    norm_num
  rw [hrhs]
  exact gromovWidth_lpDiscSum_two_one_lt_two.ne

end SharpnessAtOne

/-! ### 4. Consequences of the Ostrover--Ramos Formula ($p \ge 2$) -/

section OstroverRamosCorollaries

private lemma four_mul_gamma_sq_div_pos {p : ℝ} (hp : 0 < p) :
    0 < 4 * Real.Gamma (1 + 1 / p) ^ 2 / Real.Gamma (1 + 2 / p) := by
  have h1 : 0 < 1 + 1 / p := by positivity
  have h2 : 0 < 1 + 2 / p := by positivity
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos (Real.Gamma_pos_of_pos h1)))
    (Real.Gamma_pos_of_pos h2)

/-- For $p \ge 2$, the Gromov width of `lpDiscSum 2 p` is strictly positive. -/
theorem gromovWidth_lpDiscSum_two_pos {p : ℝ} (hp : 2 ≤ p) :
    0 < gromovWidth 2 (lpDiscSum 2 p) := by
  rw [ostrover_ramos_gromovWidth_lpSum_disc hp, ENNReal.ofReal_pos]
  exact four_mul_gamma_sq_div_pos (two_pos.trans_le hp)

/-- For $p \ge 2$, the Gromov width of `lpDiscSum 2 p` is finite ($< \infty$). -/
theorem gromovWidth_lpDiscSum_two_lt_top {p : ℝ} (hp : 2 ≤ p) :
    gromovWidth 2 (lpDiscSum 2 p) < ⊤ := by
  rw [ostrover_ramos_gromovWidth_lpSum_disc hp]
  exact ENNReal.ofReal_lt_top

/-- For $p \ge 2$, `(gromovWidth 2 (lpDiscSum 2 p)).toReal` evaluates to
$4\,\Gamma(1 + 1/p)^2 / \Gamma(1 + 2/p)$. -/
theorem toReal_gromovWidth_lpDiscSum_two {p : ℝ} (hp : 2 ≤ p) :
    (gromovWidth 2 (lpDiscSum 2 p)).toReal =
      4 * Real.Gamma (1 + 1 / p) ^ 2 / Real.Gamma (1 + 2 / p) := by
  rw [ostrover_ramos_gromovWidth_lpSum_disc hp,
    ENNReal.toReal_ofReal (four_mul_gamma_sq_div_pos (two_pos.trans_le hp)).le]

/-- For $p \ge 2$, the Gromov width of `lpDiscSum 2 p` is bounded above by $4$ (the Gromov width of
the Lagrangian bidisc $D^2 \times D^2$), by log-convexity of the Euler Gamma function. -/
theorem gromovWidth_lpDiscSum_two_le_four {p : ℝ} (hp : 2 ≤ p) :
    gromovWidth 2 (lpDiscSum 2 p) ≤ 4 := by
  have hp0 : 0 < p := two_pos.trans_le hp
  have h1 : 0 < 1 + 1 / p := by positivity
  have h2 : 0 < 1 + 2 / p := by positivity
  have hg1 : 0 < Real.Gamma (1 + 1 / p) := Real.Gamma_pos_of_pos h1
  have hg2 : 0 < Real.Gamma (1 + 2 / p) := Real.Gamma_pos_of_pos h2
  have hmid : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (1 + 2 / p) = 1 + 1 / p := by ring
  have hlog := Real.convexOn_log_Gamma.2 (mem_Ioi.mpr one_pos) (mem_Ioi.mpr h2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [comp_apply, smul_eq_mul, Real.Gamma_one, Real.log_one, mul_zero, zero_add] at hlog
  rw [hmid] at hlog
  have hlog_sq : Real.log (Real.Gamma (1 + 1 / p) ^ 2) ≤ Real.log (Real.Gamma (1 + 2 / p)) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith
  have hsq_le : Real.Gamma (1 + 1 / p) ^ 2 ≤ Real.Gamma (1 + 2 / p) :=
    (Real.log_le_log_iff (sq_pos_of_pos hg1) hg2).mp hlog_sq
  have hbound : 4 * Real.Gamma (1 + 1 / p) ^ 2 / Real.Gamma (1 + 2 / p) ≤ 4 := by
    rw [div_le_iff₀ hg2]
    linarith
  rw [ostrover_ramos_gromovWidth_lpSum_disc hp, ← ENNReal.ofReal_ofNat 4]
  exact ENNReal.ofReal_le_ofReal hbound

end OstroverRamosCorollaries

end TauCeti
