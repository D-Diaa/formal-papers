module

public import PaperLib.Analysis.PDE.DispersiveDivergence.Basic
public import PaperLib.Analysis.PDE.DispersiveDivergence.ShiftedCombCore

import PaperLib.Analysis.PDE.DispersiveDivergence.Sharpness
import PaperLib.Analysis.PDE.DispersiveDivergence.ShiftedCombPackets
import PaperLib.Analysis.PDE.DispersiveDivergence.SingleScaleBridge
import PaperLib.Analysis.PDE.DispersiveDivergence.SobolevSingularity

/-!
# Unconditional Eceizabarrena–Ponce-Vanegas Schrödinger Divergence-Dimension Lower Bounds

Unconditional proofs under standard Lean axioms of the unified shifted-comb Schrödinger
divergence-dimension lower bound and the three Eceizabarrena–Ponce-Vanegas fractal
intermediate-space lower-bound families $\alpha^{(1)}_{n, m}$, $\alpha^{(2)}_{n, m}$, and
$\alpha^{(3)}_{n, m}$ on the physical-space Bessel-potential Sobolev space
`H^{s}(EuclideanSpace ℝ (Fin n))`.

## Main declarations

* `PaperLib.DispersiveDivergence.unified_shiftedComb_schrodinger_lower`: perturbation-closed lower
  bound $\alpha \le \mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, n}(s)$ from the non-strict
  shifted-comb parameter inequalities and the two breakpoint bounds at $\theta = 1/2$ and
  $\theta = 1$.
* `PaperLib.DispersiveDivergence.schrodinger_lower_one`: first intermediate-space lower bound
  $\alpha^{(1)}_{n, m}(s) \le \mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, n}(s)$.
* `PaperLib.DispersiveDivergence.schrodinger_lower_two`: second intermediate-space lower bound
  $\alpha^{(2)}_{n, m}(s) \le \mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, n}(s)$.
* `PaperLib.DispersiveDivergence.schrodinger_lower_three`: third intermediate-space lower bound
  $\alpha^{(3)}_{n, m}(s) \le \mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, n}(s)$.

## References

* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015,
  DOI `10.1017/cbo9781316227619`.
* J. Bourgain, *Global Solutions of Nonlinear Schrödinger Equations*, American Mathematical
  Society, 1999, DOI `10.1090/coll/046`.
* J. Bourgain, *A note on the Schrödinger maximal function*, J. Anal. Math. **130** (2016),
  no. 1, 393–396, DOI `10.1007/s11854-016-0042-8`.
* R. Lucà and K. M. Rogers, *Coherence on Fractals Versus Pointwise Convergence for the
  Schrödinger Equation*, Comm. Math. Phys. **351** (2016), no. 1, 341–359,
  DOI `10.1007/s00220-016-2722-8`.
* R. Lucà and K. M. Rogers, *A note on pointwise convergence for the Schrödinger equation*,
  Math. Proc. Cambridge Philos. Soc. **166** (2017), no. 2, 209–218,
  DOI `10.1017/s0305004117000743`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Pointwise convergence over fractals for dispersive
  equations with homogeneous symbol*, J. Math. Anal. Appl. **515** (2022), no. 1, 126385,
  DOI `10.1016/j.jmaa.2022.126385`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Counterexamples for the fractal Schrödinger convergence
  problem with an intermediate space trick*, Commun. Pure Appl. Anal. **21** (2022), no. 11,
  3777–3812.
-/

open MeasureTheory Set
open scoped ENNReal

namespace PaperLib.DispersiveDivergence

public section

noncomputable section

/-! ### Section 1: Unified Shifted-Comb Perturbation Lower Bound -/

private lemma min_sub_le_min {a b c δ : ℝ} (hδ : 0 ≤ δ) (h : b - δ ≤ a) :
    min c b - δ ≤ min c a :=
  le_min ((sub_le_self _ hδ).trans (min_le_left c b)) (by linarith [min_le_right c b])

private lemma shiftedComb_lower_of_strict {n m : ℕ} (hmn : m + 2 ≤ n)
    {s c_m ρ κ α'' α' : ℝ}
    (hs0 : 0 < s)
    (hcm0 : 0 ≤ c_m) (hcm_zero : m = 0 → c_m = 0)
    (hcm_hi : 1 ≤ m → c_m / (m : ℝ) ≤ 1 / 2)
    (hρ_lo : 1 / 2 < ρ) (hρ_hi : ρ < 1)
    (hκ0 : 0 ≤ κ) (hκ_hi : κ < 1 - ρ)
    (hκ_time : 0 < κ → ((n - m - 1 : ℕ) : ℝ) * κ < 2 * ρ - 3 / 2)
    (hhs : 2 * s < ((m + 1 : ℕ) : ℝ) / 2 - c_m + ((n - m - 1 : ℕ) : ℝ) * (1 - ρ))
    (hα''0 : 0 < α'') (hα_lt : α'' < α') (hα_sub : (n : ℝ) - 2 * s < α'')
    (hα_half : α' * (1 / 2) ≤ shiftedCombDecayExp n m c_m ρ κ (1 / 2))
    (hα_one : α' ≤ shiftedCombDecayExp n m c_m ρ κ 1) :
    ENNReal.ofReal α'' ≤ dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s := by
  have hp₁0 : 0 ≤ 2 * ρ - 1 - ((n - m - 1 : ℕ) : ℝ) * κ := by
    rcases eq_or_lt_of_le hκ0 with rfl | hκ
    · linarith
    · linarith [hκ_time hκ]
  have hfrost : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, α' * θ ≤ shiftedCombDecayExp n m c_m ρ κ θ :=
    (shiftedCombDecayExp_ge_iff hcm0 (by linarith) hp₁0).mpr ⟨hα_half, hα_one⟩
  obtain ⟨C₀, hC₀, hgen⟩ := exists_singleScale_shiftedComb_family hmn hs0 hcm0 hcm_zero hcm_hi
    hρ_lo hρ_hi hκ0 hκ_hi hκ_time hhs (hα''0.trans hα_lt) hfrost
  refine ofReal_le_schrodinger_dispersiveDivergenceDim_of_singleScale_cubes
    hs0 hα''0 hα_lt hα_sub hC₀ fun η δ r_max hη hδ hrmax ↦ ?_
  obtain ⟨F, K, f, hrad, hint, hnorm, hcov, hcnt⟩ := hgen η δ r_max hη hδ hrmax
  refine ⟨F, K, f, hrad, hint, hnorm, fun i x hx ↦ ?_, hcnt⟩
  obtain ⟨j, t, ht, hamp⟩ := hcov i x hx
  exact ⟨j, t, ht, by simpa only [fourierDispersiveOp_apply] using hamp⟩

private lemma shiftedComb_perturb_zero {n m : ℕ} (hmn : m + 2 ≤ n)
    {s c_m ρ α'' α' α : ℝ}
    (hs0 : 0 < s) (hcm0 : 0 ≤ c_m) (hcm_zero : m = 0 → c_m = 0)
    (hcm_hi : 1 ≤ m → c_m / (m : ℝ) ≤ 1 / 2)
    (hρ_lo : 1 / 2 < ρ) (hρ_hi : ρ < 1)
    (hhs : 2 * s ≤ ((m + 1 : ℕ) : ℝ) / 2 - c_m + ((n - m - 1 : ℕ) : ℝ) * (1 - ρ))
    (hα''0 : 0 < α'') (hα_lt : α'' < α') (hα'_lt : α' < α) (hα''_sub : (n : ℝ) - 2 * s < α'')
    (hα_half : α * (1 / 2) ≤ shiftedCombDecayExp n m c_m ρ 0 (1 / 2))
    (hα_one : α ≤ shiftedCombDecayExp n m c_m ρ 0 1) :
    ENNReal.ofReal α'' ≤ dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s := by
  have hD1_ge : (1 : ℝ) ≤ ((n - m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - m - 1)
  set D1 : ℝ := ((n - m - 1 : ℕ) : ℝ)
  let δ : ℝ := min ((ρ - 1 / 2) / 2) ((α - α') / (2 * (D1 + 2)))
  have hδ0 : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have hδ_ρ : δ < ρ - 1 / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hδ_α : (D1 + 2) * δ ≤ (α - α') / 2 := by
    have hle := min_le_right ((ρ - 1 / 2) / 2) ((α - α') / (2 * (D1 + 2)))
    have hmul := (le_div_iff₀ (show 0 < 2 * (D1 + 2) by linarith)).mp hle
    linarith
  let ρ' : ℝ := ρ - δ
  have hρ'_lo : 1 / 2 < ρ' := by dsimp only [ρ']; linarith
  have hρ'_hi : ρ' < 1 := by dsimp only [ρ']; linarith
  have hhs' : 2 * s < ((m + 1 : ℕ) : ℝ) / 2 - c_m + D1 * (1 - ρ') := by
    have hpos : 0 < D1 * δ := mul_pos (by linarith) hδ0
    have _hid : D1 * (1 - ρ') = D1 * (1 - ρ) + D1 * δ := by dsimp only [ρ']; ring
    linarith
  have hdrop : ∀ θ : ℝ, shiftedCombDecayExp n m c_m ρ 0 θ - (D1 + 2) * δ ≤
      shiftedCombDecayExp n m c_m ρ' 0 θ := fun θ ↦ by
    simp only [shiftedCombDecayExp_def, mul_zero, sub_zero, add_zero]
    have hmid : min (2 * ρ - 1) (1 / 2) - 2 * δ ≤ min (2 * ρ' - 1) (1 / 2) :=
      le_min (by dsimp only [ρ']; linarith [min_le_left (2 * ρ - 1) (1 / 2)])
        (by linarith [min_le_right (2 * ρ - 1) (1 / 2)])
    have h1 : min θ (min (2 * ρ - 1) (1 / 2)) - 2 * δ ≤
        min θ (min (2 * ρ' - 1) (1 / 2)) :=
      min_sub_le_min (by linarith) hmid
    have h2 : D1 * min θ ρ - D1 * δ ≤ D1 * min θ ρ' := by
      have := mul_le_mul_of_nonneg_left
        (min_sub_le_min (a := ρ') (b := ρ) (c := θ) hδ0.le (by dsimp only [ρ']; linarith))
        (by linarith : 0 ≤ D1)
      linarith
    linarith
  refine shiftedComb_lower_of_strict hmn hs0 hcm0 hcm_zero hcm_hi hρ'_lo hρ'_hi le_rfl
    (by linarith) (fun h ↦ absurd h (lt_irrefl 0)) hhs' hα''0 hα_lt hα''_sub ?_ ?_
  · linarith [hdrop (1 / 2)]
  · linarith [hdrop 1]

private lemma shiftedComb_perturb_pos {n m : ℕ} (hmn : m + 2 ≤ n)
    {s c_m ρ κ α'' α' α : ℝ}
    (hs0 : 0 < s) (hcm0 : 0 ≤ c_m) (hcm_zero : m = 0 → c_m = 0)
    (hcm_hi : 1 ≤ m → c_m / (m : ℝ) ≤ 1 / 2)
    (hρ_lo : 1 / 2 < ρ) (hρ_hi : ρ < 1)
    (hκ_pos : 0 < κ) (hκ_hi : κ ≤ 1 - ρ)
    (hκ_time : ((n - m - 1 : ℕ) : ℝ) * κ ≤ 2 * ρ - 3 / 2)
    (hhs : 2 * s ≤ ((m + 1 : ℕ) : ℝ) / 2 - c_m + ((n - m - 1 : ℕ) : ℝ) * (1 - ρ))
    (hα''0 : 0 < α'') (hα_lt : α'' < α') (hα'_lt : α' < α) (hα''_sub : (n : ℝ) - 2 * s < α'')
    (hα_half : α * (1 / 2) ≤ shiftedCombDecayExp n m c_m ρ κ (1 / 2))
    (hα_one : α ≤ shiftedCombDecayExp n m c_m ρ κ 1) :
    ENNReal.ofReal α'' ≤ dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s := by
  have hD1_ge : (1 : ℝ) ≤ ((n - m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - m - 1)
  set D1 : ℝ := ((n - m - 1 : ℕ) : ℝ)
  have hD1_pos : 0 < D1 := by linarith
  let δ : ℝ := min ((ρ - 1 / 2) / 2) (min (D1 * κ / 6) ((α - α') / (2 * (D1 + 3))))
  have hδ0 : 0 < δ :=
    lt_min (by linarith) (lt_min (by positivity) (div_pos (by linarith) (by linarith)))
  have hδ_κ : δ ≤ D1 * κ / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_α : (D1 + 3) * δ ≤ (α - α') / 2 := by
    have hle : δ ≤ (α - α') / (2 * (D1 + 3)) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul := (le_div_iff₀ (show 0 < 2 * (D1 + 3) by linarith)).mp hle
    linarith
  let ρ' : ℝ := ρ - δ
  let κ' : ℝ := κ - 3 * δ / D1
  have hD1κ' : D1 * κ' = D1 * κ - 3 * δ := by
    dsimp only [κ']; field_simp [hD1_pos.ne']
  have hκ'_pos : 0 < κ' := by
    have : 3 * δ / D1 < κ := (div_lt_iff₀ hD1_pos).mpr (by linarith)
    dsimp only [κ']; linarith
  have hκ'_lt : κ' < 1 - ρ' := by
    have h3 : 0 < 3 * δ / D1 := by positivity
    dsimp only [ρ', κ']; linarith
  have hκ'_time : D1 * κ' < 2 * ρ' - 3 / 2 := by
    dsimp only [ρ']; linarith
  have hρ'_lo : 1 / 2 < ρ' := by dsimp only [ρ']; linarith
  have hρ'_hi : ρ' < 1 := by dsimp only [ρ']; linarith
  have hhs' : 2 * s < ((m + 1 : ℕ) : ℝ) / 2 - c_m + D1 * (1 - ρ') := by
    have hpos : 0 < D1 * δ := mul_pos hD1_pos hδ0
    have _hid : D1 * (1 - ρ') = D1 * (1 - ρ) + D1 * δ := by dsimp only [ρ']; ring
    linarith
  have hdrop : ∀ θ : ℝ, shiftedCombDecayExp n m c_m ρ κ θ - (D1 + 3) * δ ≤
      shiftedCombDecayExp n m c_m ρ' κ' θ := fun θ ↦ by
    simp only [shiftedCombDecayExp_def]
    have hp_eq1 : min (2 * ρ - 1 - D1 * κ) (1 / 2) = 1 / 2 := min_eq_right (by linarith)
    have hp_eq2 : min (2 * ρ' - 1 - D1 * κ') (1 / 2) = 1 / 2 := min_eq_right (by linarith)
    rw [hp_eq1, hp_eq2]
    have hsum_drop : (ρ + κ) - (δ + 3 * δ / D1) ≤ ρ' + κ' := by dsimp only [ρ', κ']; linarith
    have h2 : D1 * min θ (ρ + κ) - (D1 + 3) * δ ≤ D1 * min θ (ρ' + κ') := by
      have hmin := min_sub_le_min (c := θ) (by positivity) hsum_drop
      have hmul := mul_le_mul_of_nonneg_left hmin hD1_pos.le
      have _hid : D1 * (δ + 3 * δ / D1) = (D1 + 3) * δ := by field_simp [hD1_pos.ne']
      linarith
    linarith
  refine shiftedComb_lower_of_strict hmn hs0 hcm0 hcm_zero hcm_hi hρ'_lo hρ'_hi hκ'_pos.le
    hκ'_lt (fun _ ↦ hκ'_time) hhs' hα''0 hα_lt hα''_sub ?_ ?_
  · linarith [hdrop (1 / 2)]
  · linarith [hdrop 1]

/-- **Unified shifted-comb Schrödinger divergence-dimension lower bound**: given non-strict
shifted-comb wave-packet parameters $(c_m, \rho, \kappa)$ on
$\mathbb{R}^n = \mathbb{R}^m \times \mathbb{R} \times \mathbb{R}^{n - m - 1}$ ($m + 2 \le n$)
satisfying the energy inequality and the two Frostman breakpoint inequalities at $\theta = 1/2$
and $\theta = 1$ for an exponent $\alpha > \max(0, n - 2s)$, one has
$\alpha \le \mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, n}(s)$. -/
theorem unified_shiftedComb_schrodinger_lower {n m : ℕ} (hmn : m + 2 ≤ n)
    {s c_m ρ κ α : ℝ}
    (hs0 : 0 < s)
    (hcm0 : 0 ≤ c_m) (hcm_zero : m = 0 → c_m = 0)
    (hcm_hi : 1 ≤ m → c_m / (m : ℝ) ≤ 1 / 2)
    (hρ_lo : 1 / 2 < ρ) (hρ_hi : ρ < 1)
    (hκ0 : 0 ≤ κ) (hκ_hi : κ ≤ 1 - ρ)
    (hκ_time : 0 < κ → ((n - m - 1 : ℕ) : ℝ) * κ ≤ 2 * ρ - 3 / 2)
    (hhs : 2 * s ≤ ((m + 1 : ℕ) : ℝ) / 2 - c_m + ((n - m - 1 : ℕ) : ℝ) * (1 - ρ))
    (hα0 : 0 < α) (hα_sub : (n : ℝ) - 2 * s < α)
    (hα_half : α * (1 / 2) ≤ shiftedCombDecayExp n m c_m ρ κ (1 / 2))
    (hα_one : α ≤ shiftedCombDecayExp n m c_m ρ κ 1) :
    ENNReal.ofReal α ≤ dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let gap : ℝ := min (ε : ℝ) ((α - max 0 ((n : ℝ) - 2 * s)) / 2)
  have hmax_lt : max 0 ((n : ℝ) - 2 * s) < α := max_lt hα0 hα_sub
  have hgap0 : 0 < gap := lt_min (by exact_mod_cast hε) (by linarith)
  have hgap_le_half : gap ≤ (α - max 0 ((n : ℝ) - 2 * s)) / 2 := min_le_right _ _
  let α'' : ℝ := α - gap
  let α' : ℝ := (α'' + α) / 2
  have hα''_gt_max : max 0 ((n : ℝ) - 2 * s) < α'' := by dsimp only [α'']; linarith
  have hα''0 : 0 < α'' := lt_of_le_of_lt (le_max_left _ _) hα''_gt_max
  have hα''_sub : (n : ℝ) - 2 * s < α'' := lt_of_le_of_lt (le_max_right _ _) hα''_gt_max
  have hα_lt : α'' < α' := by dsimp only [α', α'']; linarith
  have hα'_lt : α' < α := by dsimp only [α', α'']; linarith
  have hbound : ENNReal.ofReal α'' ≤ dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s := by
    rcases eq_or_lt_of_le hκ0 with rfl | hκ_pos
    · exact shiftedComb_perturb_zero hmn hs0 hcm0 hcm_zero hcm_hi hρ_lo hρ_hi hhs
        hα''0 hα_lt hα'_lt hα''_sub hα_half hα_one
    · exact shiftedComb_perturb_pos hmn hs0 hcm0 hcm_zero hcm_hi hρ_lo hρ_hi hκ_pos hκ_hi
        (hκ_time hκ_pos) hhs hα''0 hα_lt hα'_lt hα''_sub hα_half hα_one
  calc ENNReal.ofReal α
      = ENNReal.ofReal (α'' + gap) := by dsimp only [α'']; ring_nf
    _ = ENNReal.ofReal α'' + ENNReal.ofReal gap := ENNReal.ofReal_add hα''0.le hgap0.le
    _ ≤ dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s + (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact add_le_add hbound (ENNReal.ofReal_le_ofReal (min_le_left _ _))

/-! ### Section 2: First Eceizabarrena–Ponce-Vanegas Lower-Bound Family -/

private lemma alpha1_quarter_eq {n m : ℕ} (hmn : m + 2 ≤ n) :
    schrodingerFractalAlpha1 n m ((n : ℝ) / 4) = (n : ℝ) - 2 * ((n : ℝ) / 4) := by
  have hne : (n : ℝ) - (m : ℝ) - 1 ≠ 0 := by
    have : ((m + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    push_cast at this; linarith
  rw [schrodingerFractalAlpha1_apply]
  field_simp [hne]; ring

private lemma alpha1_mul_eq {n m : ℕ} (hmn : m + 2 ≤ n) (s : ℝ) :
    ((n : ℝ) - (m : ℝ) - 1) * schrodingerFractalAlpha1 n m s =
      (n : ℝ) * ((n : ℝ) - (m : ℝ)) - 2 * ((n : ℝ) - (m : ℝ) + 1) * s := by
  have hne : (n : ℝ) - (m : ℝ) - 1 ≠ 0 := by
    have : ((m + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    push_cast at this; linarith
  rw [schrodingerFractalAlpha1_apply]
  field_simp [hne]; ring

private lemma alpha1_half_bound_lo {n m : ℕ} {s d ρ : ℝ} (hd1_pos : 0 < d - 1)
    (hd_eq : d = (n : ℝ) - (m : ℝ))
    (hρ_def : (d - 1) * (1 - ρ) = 2 * s - ((m : ℝ) + 1) / 2)
    (hα1_eq : (d - 1) * schrodingerFractalAlpha1 n m s = (n : ℝ) * d - 2 * (d + 1) * s)
    (hs_lo2 : (m : ℝ) * d - 2 * (m : ℝ) - 1 ≤ 2 * (d - 3) * s) :
    schrodingerFractalAlpha1 n m s * (1 / 2) ≤ 2 * ρ - 1 + (d - 1) * (1 / 2) := by
  have hρ_mul : (d - 1) * ρ = d - 1 + ((m : ℝ) + 1) / 2 - 2 * s := by linarith
  have hdiff : (d - 1) * (4 * ρ - 2 + (d - 1)) - ((n : ℝ) * d - 2 * (d + 1) * s) =
      2 * (d - 3) * s - ((m : ℝ) * d - 2 * (m : ℝ) - 1) := by
    calc (d - 1) * (4 * ρ - 2 + (d - 1)) - ((n : ℝ) * d - 2 * (d + 1) * s)
        = 4 * ((d - 1) * ρ) + (d - 1) * (d - 3) - (n : ℝ) * d + 2 * (d + 1) * s := by ring
      _ = 4 * (d - 1 + ((m : ℝ) + 1) / 2 - 2 * s) + (d - 1) * (d - 3) -
            (n : ℝ) * d + 2 * (d + 1) * s := by rw [hρ_mul]
      _ = 2 * (d - 3) * s - ((m : ℝ) * d - 2 * (m : ℝ) - 1) := by rw [hd_eq]; ring
  have hmul : (d - 1) * schrodingerFractalAlpha1 n m s ≤
      (d - 1) * (4 * ρ - 2 + (d - 1)) := by linarith
  have hle : schrodingerFractalAlpha1 n m s ≤ 4 * ρ - 2 + (d - 1) :=
    le_of_mul_le_mul_left hmul hd1_pos
  linarith

private lemma alpha1_le_d_of_thresh1 {n m : ℕ} {s d : ℝ} (hd1_pos : 0 < d - 1)
    (hd_eq : d = (n : ℝ) - (m : ℝ))
    (hα1_eq : (d - 1) * schrodingerFractalAlpha1 n m s = (n : ℝ) * d - 2 * (d + 1) * s)
    (h2d1s : ((m : ℝ) + 1) * d ≤ 2 * (d + 1) * s) :
    schrodingerFractalAlpha1 n m s ≤ d := by
  have hid : (d - 1) * d - ((n : ℝ) * d - 2 * (d + 1) * s) =
      2 * (d + 1) * s - ((m : ℝ) + 1) * d := by rw [hd_eq]; ring
  exact le_of_mul_le_mul_left (by linarith :
    (d - 1) * schrodingerFractalAlpha1 n m s ≤ (d - 1) * d) hd1_pos

/-- **First Eceizabarrena–Ponce-Vanegas intermediate-space Schrödinger lower bound**: whenever
$m + 2 \le n$, $\mathfrak{s}^{(1)}_{n, m} \le s \le n / 4$, and
$m(n - m) - 2m - 1 \le 2(n - m - 3)s$, one has
$\alpha^{(1)}_{n, m}(s) \le \mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, n}(s)$. -/
theorem schrodinger_lower_one {n m : ℕ} (hmn : m + 2 ≤ n) {s : ℝ}
    (hs_lo1 : schrodingerFractalThresh1 n m ≤ s)
    (hs_lo2 :
      (m : ℝ) * ((n : ℝ) - (m : ℝ)) - 2 * (m : ℝ) - 1 ≤ 2 * ((n : ℝ) - (m : ℝ) - 3) * s)
    (hs_hi : s ≤ (n : ℝ) / 4) :
    ENNReal.ofReal (schrodingerFractalAlpha1 n m s) ≤
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s := by
  have hd_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
  have hd1_cast : ((n - m - 1 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), hd_cast, Nat.cast_one]
  set d : ℝ := (n : ℝ) - (m : ℝ) with hd_def
  have hd_ge : 2 ≤ d := by
    have : ((m + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    push_cast at this; linarith
  have hd1_pos : 0 < d - 1 := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (schrodingerFractalThresh1_pos (by omega)) hs_lo1
  rcases eq_or_lt_of_le hs_hi with rfl | hs_lt
  · rw [alpha1_quarter_eq hmn]
    exact sub_two_mul_le_dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) (by omega) hs0 (by linarith)
  · have h2d1s : ((m : ℝ) + 1) * d ≤ 2 * (d + 1) * s := by
      rw [schrodingerFractalThresh1_apply, div_le_iff₀ (by linarith)] at hs_lo1
      linarith
    set ρ : ℝ := 1 + (((m + 1 : ℕ) : ℝ) / 2 - 2 * s) / (d - 1) with hρ_eq_def
    set κ : ℝ := max 0 ((2 * ρ - 3 / 2) / (d - 1)) with hκ_eq_def
    have hρ_def : (d - 1) * (1 - ρ) = 2 * s - ((m : ℝ) + 1) / 2 := by
      rw [hρ_eq_def]; push_cast; field_simp [hd1_pos.ne']; ring
    have hρ_lo : 1 / 2 < ρ := by
      have h1 : (d - 1) * (1 - ρ) < (d - 1) * (1 / 2) := by rw [hρ_def, hd_def]; linarith
      linarith [lt_of_mul_lt_mul_left h1 hd1_pos.le]
    have hρ_hi : ρ < 1 := by
      have _hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hpos : 0 < ((m : ℝ) + 1) * (d - 1) := mul_pos (by linarith) hd1_pos
      have _hid : ((m : ℝ) + 1) * d - (d + 1) * (((m : ℝ) + 1) / 2) =
          ((m : ℝ) + 1) * (d - 1) / 2 := by ring
      have hgt : (d + 1) * (((m : ℝ) + 1) / 2) < (d + 1) * (2 * s) := by linarith
      have h2s : ((m : ℝ) + 1) / 2 < 2 * s := lt_of_mul_lt_mul_left hgt (by linarith)
      have h1mρ : 0 < 1 - ρ := pos_of_mul_pos_right (by linarith : 0 < (d - 1) * (1 - ρ)) hd1_pos.le
      linarith
    have hκ_hi : κ ≤ 1 - ρ := by
      refine max_le (by linarith) ?_
      rw [div_le_iff₀ hd1_pos]
      have hm_prod : 0 ≤ (m : ℝ) * (d - 1) := mul_nonneg (Nat.cast_nonneg m) hd1_pos.le
      have _hid1 : ((m : ℝ) + 1) * d - (d + 1) * (((m : ℝ) + 1) / 2) =
          ((m : ℝ) + 1) * (d - 1) / 2 := by ring
      have _hid2 : (d + 1) * (2 * s - ((m : ℝ) + 1) / 2) =
          2 * (d + 1) * s - (d + 1) * (((m : ℝ) + 1) / 2) := by ring
      have _hid3 : ((m : ℝ) + 1) * (d - 1) = (m : ℝ) * (d - 1) + (d - 1) := by ring
      have _h2 : (d - 1) / 2 ≤ (d + 1) * (2 * s - ((m : ℝ) + 1) / 2) := by linarith
      have h3 : (d - 1) * (1 / 2) ≤ (d - 1) * ((d + 1) * (1 - ρ)) := by
        have : (d - 1) * ((d + 1) * (1 - ρ)) = (d + 1) * ((d - 1) * (1 - ρ)) := by ring
        rw [this, hρ_def]; linarith
      have h4 : 1 / 2 ≤ (d + 1) * (1 - ρ) := le_of_mul_le_mul_left h3 hd1_pos
      have _hid4 : (d - 1) * (1 - ρ) - (2 * ρ - 3 / 2) = (d + 1) * (1 - ρ) - 1 / 2 := by ring
      linarith
    have hκ_time : 0 < κ → ((n - m - 1 : ℕ) : ℝ) * κ ≤ 2 * ρ - 3 / 2 := fun hκ ↦ by
      have hpos : 0 < (2 * ρ - 3 / 2) / (d - 1) := by
        by_contra hle; push Not at hle
        rw [hκ_eq_def, max_eq_left hle] at hκ; exact lt_irrefl 0 hκ
      have hκ_eq : κ = (2 * ρ - 3 / 2) / (d - 1) := by rw [hκ_eq_def]; exact max_eq_right hpos.le
      rw [hd1_cast, hκ_eq]; field_simp [hd1_pos.ne']; exact le_rfl
    have hα1_eq : (d - 1) * schrodingerFractalAlpha1 n m s =
        (n : ℝ) * d - 2 * (d + 1) * s := alpha1_mul_eq hmn s
    have hα_sub : (n : ℝ) - 2 * s < schrodingerFractalAlpha1 n m s := by
      have _hid : (d - 1) * schrodingerFractalAlpha1 n m s -
          (d - 1) * ((n : ℝ) - 2 * s) = (n : ℝ) - 4 * s := by
        rw [hα1_eq]; ring
      exact lt_of_mul_lt_mul_left (by linarith :
        (d - 1) * ((n : ℝ) - 2 * s) < (d - 1) * schrodingerFractalAlpha1 n m s) hd1_pos.le
    have hα0 : 0 < schrodingerFractalAlpha1 n m s := by
      linarith
    have hα_expr : schrodingerFractalAlpha1 n m s =
        (m : ℝ) / 2 - 1 / 2 + (d + 1) * ρ := by
      have hρ_mul : (d - 1) * ρ = d - 1 + ((m : ℝ) + 1) / 2 - 2 * s := by linarith [hρ_def]
      have hmid : (d - 1) * ((m : ℝ) / 2 - 1 / 2 + (d + 1) * ρ) =
          (n : ℝ) * d - 2 * (d + 1) * s := by
        calc (d - 1) * ((m : ℝ) / 2 - 1 / 2 + (d + 1) * ρ)
            = (d - 1) * ((m : ℝ) / 2 - 1 / 2) + (d + 1) * ((d - 1) * ρ) := by ring
          _ = (d - 1) * ((m : ℝ) / 2 - 1 / 2) +
                (d + 1) * (d - 1 + ((m : ℝ) + 1) / 2 - 2 * s) := by rw [hρ_mul]
          _ = (n : ℝ) * d - 2 * (d + 1) * s := by rw [hd_def]; ring
      exact mul_left_cancel₀ hd1_pos.ne' (hα1_eq.trans hmid.symm)
    have hκ0 : 0 ≤ κ := by rw [hκ_eq_def]; exact le_max_left _ _
    refine unified_shiftedComb_schrodinger_lower hmn hs0 le_rfl (fun _ ↦ rfl)
      (fun _ ↦ by simp) hρ_lo hρ_hi hκ0 hκ_hi hκ_time
      (by rw [hd1_cast, hρ_def]; push_cast; linarith) hα0 hα_sub ?_ ?_
    · rw [shiftedCombDecayExp_def]
      have hmin_u : min (1 / 2 : ℝ) (if m = 0 then 0 else (0 : ℝ) / (m : ℝ)) = 0 := by
        simp only [zero_div, ite_self]; exact min_eq_right (by norm_num)
      have hmax0 : max (0 : ℝ) (1 / 2 - 1 / 2) = 0 := by norm_num
      have hmin_ρ : min (1 / 2 : ℝ) (ρ + κ) = 1 / 2 :=
        min_eq_left (by linarith [le_max_left (0 : ℝ) ((2 * ρ - 3 / 2) / (d - 1))])
      rw [hmin_u, hmax0, hmin_ρ, hd1_cast]
      rcases le_or_gt (2 * ρ) (3 / 2) with h2ρ | h2ρ
      · have hκ0 : κ = 0 := by
          rw [hκ_eq_def]
          exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hd1_pos.le)
        rw [hκ0, mul_zero, sub_zero, min_eq_left (by linarith : 2 * ρ - 1 ≤ 1 / 2),
          min_eq_right (by linarith : 2 * ρ - 1 ≤ 1 / 2)]
        have hbd := alpha1_half_bound_lo hd1_pos hd_def hρ_def hα1_eq hs_lo2
        linarith
      · have hκ_eq : κ = (2 * ρ - 3 / 2) / (d - 1) := by
          rw [hκ_eq_def]; exact max_eq_right (div_nonneg (by linarith) hd1_pos.le)
        have hDκ : (d - 1) * κ = 2 * ρ - 3 / 2 := by rw [hκ_eq]; field_simp [hd1_pos.ne']
        rw [hDκ]
        have hp : min (2 * ρ - 1 - (2 * ρ - 3 / 2)) (1 / 2) = 1 / 2 := by norm_num
        rw [hp, min_self]
        have hle_d := alpha1_le_d_of_thresh1 hd1_pos hd_def hα1_eq h2d1s
        linarith
    · rw [shiftedCombDecayExp_def]
      have hmin_u : min (1 : ℝ) (if m = 0 then 0 else (0 : ℝ) / (m : ℝ)) = 0 := by
        simp only [zero_div, ite_self]; exact min_eq_right zero_le_one
      have hmax1 : max (0 : ℝ) (1 - 1 / 2) = 1 / 2 := by norm_num
      have hmin_ρ : min (1 : ℝ) (ρ + κ) = ρ + κ := min_eq_right (by linarith)
      rw [hmin_u, hmax1, hmin_ρ, hd1_cast, hα_expr]
      rcases le_or_gt (2 * ρ) (3 / 2) with h2ρ | h2ρ
      · have hκ0 : κ = 0 := by
          rw [hκ_eq_def]
          exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hd1_pos.le)
        rw [hκ0, mul_zero, sub_zero, add_zero,
          min_eq_left (by linarith : 2 * ρ - 1 ≤ 1 / 2),
          min_eq_right (by linarith : 2 * ρ - 1 ≤ 1)]
        linarith
      · have hκ_eq : κ = (2 * ρ - 3 / 2) / (d - 1) := by
          rw [hκ_eq_def]; exact max_eq_right (div_nonneg (by linarith) hd1_pos.le)
        have hDκ : (d - 1) * κ = 2 * ρ - 3 / 2 := by rw [hκ_eq]; field_simp [hd1_pos.ne']
        rw [hDκ]
        have hp : min (2 * ρ - 1 - (2 * ρ - 3 / 2)) (1 / 2) = 1 / 2 := by norm_num
        rw [hp, min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]
        have _hprod : (d - 1) * (ρ + κ) = (d + 1) * ρ - 3 / 2 := by
          calc (d - 1) * (ρ + κ) = (d - 1) * ρ + (d - 1) * κ := by ring
            _ = (d - 1) * ρ + (2 * ρ - 3 / 2) := by rw [hDκ]
            _ = (d + 1) * ρ - 3 / 2 := by ring
        linarith

/-! ### Section 3: Second Eceizabarrena–Ponce-Vanegas Lower-Bound Family -/

private lemma alpha2_half_eq {n m : ℕ} {s d c_m : ℝ} (hd_ne : d ≠ 0)
    (hd_eq : d = (n : ℝ) - (m : ℝ))
    (hcm_eq : c_m = (d * ((m : ℝ) + 1) - 2 * (d + 1) * s) / (2 * d)) :
    c_m + 1 / 2 + (d - 1) * (1 / 2) =
      schrodingerFractalAlpha2 n m s * (1 / 2) := by
  rw [schrodingerFractalAlpha2_apply, ← hd_eq, hcm_eq]
  field_simp [hd_ne]; rw [hd_eq]; ring

private lemma alpha2_one_eq {n m : ℕ} {s d c_m : ℝ} (hd_ne : d ≠ 0)
    (hd_eq : d = (n : ℝ) - (m : ℝ))
    (hcm_eq : c_m = (d * ((m : ℝ) + 1) - 2 * (d + 1) * s) / (2 * d)) :
    c_m + (m : ℝ) * (1 / 2) + (1 / 2 + 1 / 2) + ((d + 1) * (1 - s / d) - 3 / 2) =
      schrodingerFractalAlpha2 n m s := by
  rw [schrodingerFractalAlpha2_apply, ← hd_eq, hcm_eq]
  field_simp [hd_ne]; rw [hd_eq]; ring

/-- **Second Eceizabarrena–Ponce-Vanegas intermediate-space Schrödinger lower bound**: whenever
$1 \le m$, $3m + 1 \le n$, $\frac{m(n - m)}{2(n - m + 1)} \le s$, and
$s \le \mathfrak{s}^{(1)}_{n, m}$, one has
$\alpha^{(2)}_{n, m}(s) \le \mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, n}(s)$. -/
theorem schrodinger_lower_two {n m : ℕ} (hm : 1 ≤ m) (hmn : 3 * m + 1 ≤ n) {s : ℝ}
    (hs_lo : (m : ℝ) * ((n : ℝ) - (m : ℝ)) / (2 * ((n : ℝ) - (m : ℝ) + 1)) ≤ s)
    (hs_hi : s ≤ schrodingerFractalThresh1 n m) :
    ENNReal.ofReal (schrodingerFractalAlpha2 n m s) ≤
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s := by
  have hd_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
  have hd1_cast : ((n - m - 1 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), hd_cast, Nat.cast_one]
  set d : ℝ := (n : ℝ) - (m : ℝ) with hd_def
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h3m_r : 3 * (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
  have hd_ge : 2 * (m : ℝ) + 1 ≤ d := by rw [hd_def]; linarith
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d - 1 := by linarith
  have hlo_mul : (m : ℝ) * d ≤ 2 * (d + 1) * s := by
    rw [div_le_iff₀ (by linarith)] at hs_lo; linarith
  have hhi_mul : 2 * (d + 1) * s ≤ ((m : ℝ) + 1) * d := by
    rw [schrodingerFractalThresh1_apply, le_div_iff₀ (by linarith)] at hs_hi; linarith
  have hs0 : 0 < s := by
    have hmd : 0 < (m : ℝ) * d := mul_pos (by linarith) hd_pos
    exact pos_of_mul_pos_right (by linarith : 0 < (2 * (d + 1)) * s) (by linarith)
  have h2sd_le : 2 * s / d ≤ 1 / 2 := by
    rw [div_le_iff₀ hd_pos]
    have h2 : 2 * ((m : ℝ) + 1) * d ≤ (d + 1) * d :=
      mul_le_mul_of_nonneg_right (by linarith : 2 * ((m : ℝ) + 1) ≤ d + 1) hd_pos.le
    have h3 : (d + 1) * (4 * s) ≤ (d + 1) * d := by linarith
    linarith [le_of_mul_le_mul_left h3 (by linarith : 0 < d + 1)]
  set c_m : ℝ := (d * ((m : ℝ) + 1) - 2 * (d + 1) * s) / (2 * d) with hcm_def
  set ρ : ℝ := 1 - s / d with hρ_def
  set κ : ℝ := (2 * ρ - 3 / 2) / (d - 1) with hκ_def
  have hcm0 : 0 ≤ c_m := div_nonneg (by linarith) (by linarith)
  have hcm_le_half : c_m ≤ 1 / 2 := by
    rw [hcm_def, div_le_iff₀ (by linarith)]; linarith
  have hcm_hi : 1 ≤ m → c_m / (m : ℝ) ≤ 1 / 2 := fun _ ↦
    (div_le_self hcm0 hm_ge).trans hcm_le_half
  have h2ρ_ge : 3 / 2 ≤ 2 * ρ := by
    have : 2 * (1 - s / d) = 2 - 2 * s / d := by ring
    rw [hρ_def, this]; linarith
  have hρ_lo : 1 / 2 < ρ := by linarith
  have hρ_hi : ρ < 1 := by
    have : 0 < s / d := div_pos hs0 hd_pos
    rw [hρ_def]; linarith
  have hκ0 : 0 ≤ κ := div_nonneg (by linarith) hd1_pos.le
  have hDκ : (d - 1) * κ = 2 * ρ - 3 / 2 := by rw [hκ_def]; field_simp [hd1_pos.ne']
  have hκ_hi : κ ≤ 1 - ρ := by
    have hd_le_2s : d ≤ 2 * (d + 1) * s := (le_mul_of_one_le_left hd_pos.le hm_ge).trans hlo_mul
    have h1 : 1 / 2 ≤ (d + 1) * (s / d) := by
      rw [show (d + 1) * (s / d) = (d + 1) * s / d by ring, le_div_iff₀ hd_pos]; linarith
    have : (d - 1) * κ ≤ (d - 1) * (1 - ρ) := by rw [hDκ, hρ_def]; linarith
    exact le_of_mul_le_mul_left this hd1_pos
  have hhs : 2 * s ≤ ((m + 1 : ℕ) : ℝ) / 2 - c_m + ((n - m - 1 : ℕ) : ℝ) * (1 - ρ) := by
    rw [hd1_cast]; push_cast
    have heq : ((m : ℝ) + 1) / 2 - c_m + (d - 1) * (1 - ρ) = 2 * s := by
      rw [hcm_def, hρ_def]; field_simp [hd_pos.ne']; ring
    linarith
  have hα_sub : (n : ℝ) - 2 * s < schrodingerFractalAlpha2 n m s := by
    rw [schrodingerFractalAlpha2_apply, ← hd_def]
    have hdiff : ((n : ℝ) + 1 - 2 * (d + 1) * s / d) - ((n : ℝ) - 2 * s) = 1 - 2 * s / d := by
      field_simp [hd_pos.ne']; ring
    linarith
  have hα0 : 0 < schrodingerFractalAlpha2 n m s := by
    have h2s_le : 2 * s ≤ d / 2 := by
      have := (div_le_iff₀ hd_pos).mp h2sd_le; linarith
    rw [hd_def] at h2s_le; linarith
  have hm_ne : m ≠ 0 := by omega
  have hm_r_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_ne
  refine unified_shiftedComb_schrodinger_lower (by omega) hs0 hcm0 (fun h ↦ absurd h hm_ne)
    hcm_hi hρ_lo hρ_hi hκ0 hκ_hi (fun _ ↦ by rw [hd1_cast, hDκ]) hhs hα0 hα_sub ?_ ?_
  · rw [shiftedCombDecayExp_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne), hd1_cast, hDκ]
    have hp : min (2 * ρ - 1 - (2 * ρ - 3 / 2)) (1 / 2) = 1 / 2 := by norm_num
    rw [min_eq_right (hcm_hi hm), hp, min_self, min_eq_left (by linarith : (1 / 2 : ℝ) ≤ ρ + κ),
      show max (0 : ℝ) (1 / 2 - 1 / 2) = 0 by norm_num, add_zero, add_zero,
      mul_div_cancel₀ _ hm_r_ne, ← alpha2_half_eq hd_pos.ne' hd_def hcm_def]
  · rw [shiftedCombDecayExp_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne), hd1_cast, hDκ]
    have hp : min (2 * ρ - 1 - (2 * ρ - 3 / 2)) (1 / 2) = 1 / 2 := by norm_num
    rw [min_eq_right ((hcm_hi hm).trans (by norm_num)), hp,
      min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1), min_eq_right (by linarith : ρ + κ ≤ 1),
      show max (0 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num, mul_add, mul_div_cancel₀ _ hm_r_ne]
    have hmul : (d - 1) * (ρ + κ) = (d + 1) * (1 - s / d) - 3 / 2 := by
      calc (d - 1) * (ρ + κ) = (d - 1) * ρ + (d - 1) * κ := by ring
        _ = (d - 1) * ρ + (2 * ρ - 3 / 2) := by rw [hDκ]
        _ = (d + 1) * (1 - s / d) - 3 / 2 := by rw [hρ_def]; ring
    rw [hmul, ← alpha2_one_eq hd_pos.ne' hd_def hcm_def]

/-! ### Section 4: Third Eceizabarrena–Ponce-Vanegas Lower-Bound Family -/

private lemma alpha3_le_alpha2_pred {m : ℕ} (hm2 : 2 ≤ m) {s : ℝ}
    (hs_lo : (2 * (m : ℝ) ^ 2 - 2 * (m : ℝ) + 1) ≤ 2 * (2 * (m : ℝ) - 1) * s) :
    schrodingerFractalAlpha3 (3 * m) m s ≤
      schrodingerFractalAlpha2 (3 * m) (m - 1) s := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [schrodingerFractalAlpha3_apply, schrodingerFractalAlpha2_apply,
    hm1_cast, Nat.cast_mul, Nat.cast_ofNat]
  have _h1 : (2 * (m : ℝ) - 1) * (6 * s - 2 * (m : ℝ) - 1) =
      3 * (2 * (2 * (m : ℝ) - 1) * s - (2 * (m : ℝ) ^ 2 - 2 * (m : ℝ) + 1)) +
        2 * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by ring
  have hnum_mul : 0 ≤ (2 * (m : ℝ) - 1) * (6 * s - 2 * (m : ℝ) - 1) := by
    have hprod : 0 ≤ 2 * ((m : ℝ) - 1) * ((m : ℝ) - 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hnum : 0 ≤ 6 * s - 2 * (m : ℝ) - 1 :=
    nonneg_of_mul_nonneg_right hnum_mul (by linarith)
  have hd1 : 3 * (m : ℝ) - ((m : ℝ) - 1) = 2 * (m : ℝ) + 1 := by ring
  have hd2 : 3 * (m : ℝ) - (m : ℝ) - 2 = 2 * ((m : ℝ) - 1) := by ring
  rw [hd1, hd2]
  have hne3 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hne4 : 2 * (m : ℝ) + 1 ≠ 0 := by linarith
  have hdiff : (3 * (m : ℝ) + 1 - 2 * (2 * (m : ℝ) + 1 + 1) * s / (2 * (m : ℝ) + 1)) -
      (3 * (m : ℝ) - (3 * (m : ℝ) - (m : ℝ) - 1) * (2 * s - 1) / (2 * ((m : ℝ) - 1))) =
      (6 * s - 2 * (m : ℝ) - 1) / (2 * ((m : ℝ) - 1) * (2 * (m : ℝ) + 1)) := by
    field_simp [hne3, hne4]; ring
  have hden_pos : 0 < 2 * ((m : ℝ) - 1) * (2 * (m : ℝ) + 1) :=
    mul_pos (mul_pos two_pos (by linarith)) (by linarith)
  linarith [div_nonneg hnum hden_pos.le]

private lemma alpha3_le_alpha1_pred {m : ℕ} (hm2 : 2 ≤ m) {s : ℝ} (hs_lt : s < (m : ℝ) / 2) :
    schrodingerFractalAlpha3 (3 * m) m s ≤
      schrodingerFractalAlpha1 (3 * m) (m - 1) s := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [schrodingerFractalAlpha3_apply, schrodingerFractalAlpha1_apply,
    hm1_cast, Nat.cast_mul, Nat.cast_ofNat]
  have hd1 : 3 * (m : ℝ) - ((m : ℝ) - 1) - 1 = 2 * (m : ℝ) := by ring
  have hd2 : 3 * (m : ℝ) - (m : ℝ) - 2 = 2 * ((m : ℝ) - 1) := by ring
  rw [hd1, hd2]
  have hne3 : (m : ℝ) ≠ 0 := by linarith
  have hne4 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hdiff : (3 * (m : ℝ) - (2 * (3 * (m : ℝ) - ((m : ℝ) - 1) + 1) * s - 3 * (m : ℝ)) /
      (2 * (m : ℝ))) -
      (3 * (m : ℝ) - (3 * (m : ℝ) - (m : ℝ) - 1) * (2 * s - 1) / (2 * ((m : ℝ) - 1))) =
      ((m : ℝ) - 2) * ((m : ℝ) - 2 * s) / (2 * (m : ℝ) * ((m : ℝ) - 1)) := by
    field_simp [hne3, hne4]; ring
  have hden_pos : 0 < 2 * (m : ℝ) * ((m : ℝ) - 1) :=
    mul_pos (mul_pos two_pos (by linarith)) (by linarith)
  have hnum_nn : 0 ≤ ((m : ℝ) - 2) * ((m : ℝ) - 2 * s) :=
    mul_nonneg (by linarith) (by linarith)
  linarith [div_nonneg hnum_nn hden_pos.le]

private lemma three_mul_hs_bounds {m : ℕ} (hm2 : 2 ≤ m) {s : ℝ}
    (hs_lo : 2 * (m : ℝ) ^ 2 - 2 * (m : ℝ) + 1 ≤ 2 * (2 * (m : ℝ) - 1) * s) :
    ((3 * m : ℕ) : ℝ) / (2 * (((3 * m : ℕ) : ℝ) + 1)) ≤ s ∧
      ((m - 1 : ℕ) : ℝ) * (((3 * m : ℕ) : ℝ) - ((m - 1 : ℕ) : ℝ)) /
        (2 * (((3 * m : ℕ) : ℝ) - ((m - 1 : ℕ) : ℝ) + 1)) ≤ s := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by linarith)]
    have _hid : (2 * (m : ℝ) - 1) * (2 * (3 * (m : ℝ) + 1) * s - 3 * (m : ℝ)) -
        (3 * (m : ℝ) + 1) * (2 * (2 * (m : ℝ) - 1) * s - (2 * (m : ℝ) ^ 2 - 2 * (m : ℝ) + 1)) =
        2 * (m : ℝ) * ((m : ℝ) - 1) * (3 * (m : ℝ) - 2) + 1 := by ring
    have hpos : 0 ≤ 2 * (m : ℝ) * ((m : ℝ) - 1) * (3 * (m : ℝ) - 2) + 1 := by
      have : 0 ≤ 2 * (m : ℝ) * ((m : ℝ) - 1) * (3 * (m : ℝ) - 2) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    have hmul : 0 ≤ (2 * (m : ℝ) - 1) * (2 * (3 * (m : ℝ) + 1) * s - 3 * (m : ℝ)) := by
      have h1 : 0 ≤ (3 * (m : ℝ) + 1) *
          (2 * (2 * (m : ℝ) - 1) * s - (2 * (m : ℝ) ^ 2 - 2 * (m : ℝ) + 1)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    linarith [nonneg_of_mul_nonneg_right hmul (by linarith)]
  · rw [hm1_cast, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by linarith)]
    have _hid : (2 * (m : ℝ) - 1) * (2 * (3 * (m : ℝ) - ((m : ℝ) - 1) + 1) * s -
          ((m : ℝ) - 1) * (3 * (m : ℝ) - ((m : ℝ) - 1))) -
        (2 * (m : ℝ) + 2) * (2 * (2 * (m : ℝ) - 1) * s - (2 * (m : ℝ) ^ 2 - 2 * (m : ℝ) + 1)) =
        (m : ℝ) * (4 * (m : ℝ) - 1) + 1 := by ring
    have hpos : 0 ≤ (m : ℝ) * (4 * (m : ℝ) - 1) + 1 := by
      have : 0 ≤ (m : ℝ) * (4 * (m : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hmul : 0 ≤ (2 * (m : ℝ) - 1) * (2 * (3 * (m : ℝ) - ((m : ℝ) - 1) + 1) * s -
        ((m : ℝ) - 1) * (3 * (m : ℝ) - ((m : ℝ) - 1))) := by
      have h1 : 0 ≤ (2 * (m : ℝ) + 2) *
          (2 * (2 * (m : ℝ) - 1) * s - (2 * (m : ℝ) ^ 2 - 2 * (m : ℝ) + 1)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    linarith [nonneg_of_mul_nonneg_right hmul (by linarith)]

private lemma three_mul_lo2_of_thresh1 {m : ℕ} (hm2 : 2 ≤ m) {s : ℝ}
    (hs_t1 : schrodingerFractalThresh1 (3 * m) (m - 1) < s) :
    ((m - 1 : ℕ) : ℝ) * (((3 * m : ℕ) : ℝ) - ((m - 1 : ℕ) : ℝ)) -
      2 * ((m - 1 : ℕ) : ℝ) - 1 ≤
      2 * (((3 * m : ℕ) : ℝ) - ((m - 1 : ℕ) : ℝ) - 3) * s := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [schrodingerFractalThresh1_apply, hm1_cast, Nat.cast_mul, Nat.cast_ofNat,
    div_lt_iff₀ (by linarith)] at hs_t1
  rw [hm1_cast, Nat.cast_mul, Nat.cast_ofNat]
  have h1 : (m : ℝ) * (2 * (m : ℝ) + 1) < 4 * ((m : ℝ) + 1) * s := by linarith
  have h2 : ((m : ℝ) - 1) * ((m : ℝ) * (2 * (m : ℝ) + 1)) ≤
      ((m : ℝ) - 1) * (4 * ((m : ℝ) + 1) * s) :=
    mul_le_mul_of_nonneg_left h1.le (by linarith)
  have _hid : ((m : ℝ) + 1) * (2 * (3 * (m : ℝ) - ((m : ℝ) - 1) - 3) * s -
        (((m : ℝ) - 1) * (3 * (m : ℝ) - ((m : ℝ) - 1)) - 2 * ((m : ℝ) - 1) - 1)) -
      (((m : ℝ) - 1) * (4 * ((m : ℝ) + 1) * s) - ((m : ℝ) - 1) * ((m : ℝ) * (2 * (m : ℝ) + 1))) =
      2 * (m : ℝ) := by ring
  have hmul : 0 ≤ ((m : ℝ) + 1) * (2 * (3 * (m : ℝ) - ((m : ℝ) - 1) - 3) * s -
      (((m : ℝ) - 1) * (3 * (m : ℝ) - ((m : ℝ) - 1)) - 2 * ((m : ℝ) - 1) - 1)) := by linarith
  linarith [nonneg_of_mul_nonneg_right hmul (by linarith)]

private lemma alpha3_half_eq {n m : ℕ} {s d c_m ρ : ℝ} (hd2_ne : d - 2 ≠ 0)
    (hd_eq : d = (n : ℝ) - (m : ℝ))
    (hcm_eq : c_m = ((m : ℝ) * d - 2 * (m : ℝ) - 1 - 2 * (d - 3) * s) / (2 * (d - 2)))
    (hρ_eq : ρ = (2 * d - 2 * s - 3) / (2 * (d - 2))) :
    c_m + (2 * ρ - 1) + (d - 1) * (1 / 2) =
      schrodingerFractalAlpha3 n m s * (1 / 2) := by
  rw [schrodingerFractalAlpha3_apply, ← hd_eq, hcm_eq, hρ_eq]
  field_simp [hd2_ne]; rw [hd_eq]; ring

private lemma alpha3_one_eq {n m : ℕ} {s d c_m ρ : ℝ} (hd2_ne : d - 2 ≠ 0)
    (hd_eq : d = (n : ℝ) - (m : ℝ))
    (hcm_eq : c_m = ((m : ℝ) * d - 2 * (m : ℝ) - 1 - 2 * (d - 3) * s) / (2 * (d - 2)))
    (hρ_eq : ρ = (2 * d - 2 * s - 3) / (2 * (d - 2))) :
    c_m + (m : ℝ) * (1 / 2) + (2 * ρ - 1 + 1 / 2) + (d - 1) * ρ =
      schrodingerFractalAlpha3 n m s := by
  rw [schrodingerFractalAlpha3_apply, ← hd_eq, hcm_eq, hρ_eq]
  field_simp [hd2_ne]; rw [hd_eq]; ring

/-- **Third Eceizabarrena–Ponce-Vanegas intermediate-space Schrödinger lower bound**: whenever
$2m + 2 \le n \le 3m$ and $\frac{m(n - m) - 2m + 1}{2(n - m - 1)} \le s \le \mathfrak{s}^{(2)}_{n,
m}$,
one has $\alpha^{(3)}_{n, m}(s) \le \mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, n}(s)$. -/
theorem schrodinger_lower_three {n m : ℕ} (hmn_lo : 2 * m + 2 ≤ n) (hmn_hi : n ≤ 3 * m) {s : ℝ}
    (hs_lo :
      ((m : ℝ) * ((n : ℝ) - (m : ℝ)) - 2 * (m : ℝ) + 1) / (2 * ((n : ℝ) - (m : ℝ) - 1)) ≤ s)
    (hs_hi : s ≤ schrodingerFractalThresh2 n m) :
    ENNReal.ofReal (schrodingerFractalAlpha3 n m s) ≤
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s := by
  have hm2 : 2 ≤ m := by omega
  have hd_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
  have hd1_cast : ((n - m - 1 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), hd_cast, Nat.cast_one]
  set d : ℝ := (n : ℝ) - (m : ℝ) with hd_def
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hmn_lo_r : 2 * (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hmn_lo
  have hmn_hi_r : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hmn_hi
  have hd_ge4 : 4 ≤ d := by rw [hd_def]; linarith
  have hd1_pos : 0 < d - 1 := by linarith
  have hd2_pos : 0 < d - 2 := by linarith
  have hd3_pos : 0 < d - 3 := by linarith
  have hlo_mul : (m : ℝ) * d - 2 * (m : ℝ) + 1 ≤ 2 * (d - 1) * s := by
    rw [div_le_iff₀ (by linarith)] at hs_lo; linarith
  have hhi_mul : 2 * (d - 3) * s ≤ (m : ℝ) * d - 2 * (m : ℝ) - 1 := by
    rw [schrodingerFractalThresh2_apply, le_div_iff₀ (by linarith)] at hs_hi; linarith
  have hs0 : 0 < s := by
    have hmd2 : 0 < (m : ℝ) * (d - 2) := mul_pos (by linarith) hd2_pos
    have _hid : (m : ℝ) * d - 2 * (m : ℝ) + 1 = (m : ℝ) * (d - 2) + 1 := by ring
    exact pos_of_mul_pos_right (by linarith : 0 < (2 * (d - 1)) * s) (by linarith)
  have hs_quarter : s ≤ (n : ℝ) / 4 :=
    hs_hi.trans (schrodingerFractalThresh2_le_quarter hmn_lo (by omega))
  rcases eq_or_lt_of_le hs_quarter with rfl | hs_lt_q
  · have h2m_eq : (n : ℝ) = 2 * (m : ℝ) + 2 := by
      have _hid : (n : ℝ) * (2 * (d - 3)) - ((m : ℝ) * d - 2 * (m : ℝ) - 1) * 4 =
          2 * ((n : ℝ) - 2 * (m : ℝ) - 2) * (d - 1) := by rw [hd_def]; ring
      have hle : 2 * ((n : ℝ) - 2 * (m : ℝ) - 2) * (d - 1) ≤ 0 := by linarith
      have hle' : 2 * ((n : ℝ) - 2 * (m : ℝ) - 2) ≤ 0 := nonpos_of_mul_nonpos_left hle hd1_pos
      linarith
    have hα_eq : schrodingerFractalAlpha3 n m ((n : ℝ) / 4) =
        (n : ℝ) - 2 * ((n : ℝ) / 4) := by
      rw [schrodingerFractalAlpha3_apply, h2m_eq,
        show 2 * (m : ℝ) + 2 - (m : ℝ) - 2 = (m : ℝ) by ring]
      field_simp [show (m : ℝ) ≠ 0 by linarith]; ring
    rw [hα_eq]
    exact sub_two_mul_le_dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) (by omega) hs0 (by linarith)
  · rcases lt_or_ge s (d / 4) with hs_lt_d4 | hs_ge_d4
    · have hn_eq : n = 3 * m := by
        by_contra hne
        have hle : n + 1 ≤ 3 * m := by omega
        have hr : (n : ℝ) + 1 ≤ 3 * (m : ℝ) := by exact_mod_cast hle
        have _hd_le : d ≤ 2 * (m : ℝ) - 1 := by rw [hd_def]; linarith
        have _hid : 4 * (d - 1) * (d / 4) - 2 * ((m : ℝ) * d - 2 * (m : ℝ) + 1) =
            (d - 2 * (m : ℝ) + 1) * (d - 2) := by ring
        have h1 : 4 * (d - 1) * s < 4 * (d - 1) * (d / 4) :=
          mul_lt_mul_of_pos_left hs_lt_d4 (by linarith)
        have h2 : (d - 2 * (m : ℝ) + 1) * (d - 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hd2_pos.le
        linarith
      subst hn_eq
      have hd_r : d = 2 * (m : ℝ) := by rw [hd_def, Nat.cast_mul, Nat.cast_ofNat]; ring
      have hlo_3m : 2 * (m : ℝ) ^ 2 - 2 * (m : ℝ) + 1 ≤ 2 * (2 * (m : ℝ) - 1) * s := by
        rw [hd_r] at hlo_mul; linarith
      rcases le_or_gt s (schrodingerFractalThresh1 (3 * m) (m - 1)) with hs_t1 | hs_t1
      · obtain ⟨_, hs_lo'⟩ := three_mul_hs_bounds hm2 hlo_3m
        exact (ENNReal.ofReal_le_ofReal (alpha3_le_alpha2_pred hm2 hlo_3m)).trans
          (schrodinger_lower_two (by omega) (by omega) hs_lo' hs_t1)
      · have hs_lt_m2 : s < (m : ℝ) / 2 := by rw [hd_r] at hs_lt_d4; linarith
        exact (ENNReal.ofReal_le_ofReal (alpha3_le_alpha1_pred hm2 hs_lt_m2)).trans
          (schrodinger_lower_one (by omega) hs_t1.le (three_mul_lo2_of_thresh1 hm2 hs_t1)
            hs_quarter)
    · set c_m : ℝ := ((m : ℝ) * d - 2 * (m : ℝ) - 1 - 2 * (d - 3) * s) / (2 * (d - 2))
        with hcm_def
      set ρ : ℝ := (2 * d - 2 * s - 3) / (2 * (d - 2)) with hρ_def
      have hcm0 : 0 ≤ c_m := div_nonneg (by linarith) (by linarith)
      have hcm_le_one : c_m ≤ 1 := by
        rw [hcm_def, div_le_iff₀ (by linarith)]
        have _hid : (d - 1) * (2 * (d - 2) - ((m : ℝ) * d - 2 * (m : ℝ) - 1 - 2 * (d - 3) * s)) -
            (d - 3) * (2 * (d - 1) * s - ((m : ℝ) * d - 2 * (m : ℝ) + 1)) =
            2 * (d - 2) * (d - (m : ℝ)) := by ring
        have hdm : 0 < d - (m : ℝ) := by rw [hd_def]; linarith
        have hpos1 : 0 < 2 * (d - 2) * (d - (m : ℝ)) := mul_pos (by linarith) hdm
        have hpos2 : 0 ≤ (d - 3) * (2 * (d - 1) * s - ((m : ℝ) * d - 2 * (m : ℝ) + 1)) :=
          mul_nonneg hd3_pos.le (by linarith)
        have hmul : 0 ≤ (d - 1) *
            (2 * (d - 2) - ((m : ℝ) * d - 2 * (m : ℝ) - 1 - 2 * (d - 3) * s)) := by linarith
        linarith [nonneg_of_mul_nonneg_right hmul hd1_pos]
      have hcm_hi : 1 ≤ m → c_m / (m : ℝ) ≤ 1 / 2 := fun _ ↦ by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hρ_lo : 1 / 2 < ρ := by
        rw [hρ_def, lt_div_iff₀ (by linarith), hd_def]; linarith
      have h2ρ_le : 2 * ρ ≤ 3 / 2 := by
        rw [hρ_def, show 2 * ((2 * d - 2 * s - 3) / (2 * (d - 2))) =
          (2 * d - 2 * s - 3) / (d - 2) by field_simp [hd2_pos.ne'], div_le_iff₀ hd2_pos]
        linarith
      have hρ_hi : ρ < 1 := by linarith
      have hhs : 2 * s ≤ ((m + 1 : ℕ) : ℝ) / 2 - c_m + ((n - m - 1 : ℕ) : ℝ) * (1 - ρ) := by
        rw [hd1_cast]; push_cast
        have heq : ((m : ℝ) + 1) / 2 - c_m + (d - 1) * (1 - ρ) = 2 * s := by
          rw [hcm_def, hρ_def]; field_simp [hd2_pos.ne']; ring
        linarith
      have hα_sub : (n : ℝ) - 2 * s < schrodingerFractalAlpha3 n m s := by
        rw [schrodingerFractalAlpha3_apply, ← hd_def]
        have hdiff : ((n : ℝ) - (d - 1) * (2 * s - 1) / (d - 2)) - ((n : ℝ) - 2 * s) =
            (d - 1 - 2 * s) / (d - 2) := by
          field_simp [hd2_pos.ne']; ring
        have hpos : 0 < (d - 1 - 2 * s) / (d - 2) :=
          div_pos (by rw [hd_def]; linarith) hd2_pos
        linarith
      have hα0 : 0 < schrodingerFractalAlpha3 n m s := by linarith
      have hm_ne : m ≠ 0 := by omega
      have hm_r_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_ne
      refine unified_shiftedComb_schrodinger_lower (by omega) hs0 hcm0 (fun h ↦ absurd h hm_ne)
        hcm_hi hρ_lo hρ_hi le_rfl (by linarith) (fun h ↦ absurd h (lt_irrefl 0)) hhs hα0
        hα_sub ?_ ?_
      · rw [shiftedCombDecayExp_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne), hd1_cast,
          mul_zero, sub_zero, add_zero]
        rw [min_eq_right (hcm_hi (by omega)),
          min_eq_left (by linarith : 2 * ρ - 1 ≤ 1 / 2),
          min_eq_right (by linarith : 2 * ρ - 1 ≤ 1 / 2),
          min_eq_left hρ_lo.le, show max (0 : ℝ) (1 / 2 - 1 / 2) = 0 by norm_num,
          add_zero, add_zero, mul_div_cancel₀ _ hm_r_ne,
          ← alpha3_half_eq hd2_pos.ne' hd_def hcm_def hρ_def]
      · rw [shiftedCombDecayExp_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne), hd1_cast,
          mul_zero, sub_zero, add_zero]
        rw [min_eq_right ((hcm_hi (by omega)).trans (by norm_num)),
          min_eq_left (by linarith : 2 * ρ - 1 ≤ 1 / 2),
          min_eq_right (by linarith : 2 * ρ - 1 ≤ 1),
          min_eq_right hρ_hi.le, show max (0 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num,
          mul_add, mul_div_cancel₀ _ hm_r_ne,
          ← alpha3_one_eq hd2_pos.ne' hd_def hcm_def hρ_def]

end

end

end PaperLib.DispersiveDivergence
