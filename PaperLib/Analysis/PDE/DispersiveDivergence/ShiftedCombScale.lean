module

public import PaperLib.Analysis.PDE.DispersiveDivergence.ShiftedCombCore

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fixed-Scale Shifted-Comb Geometric Configuration and Cube Family

Fixed-scale parameter bundle `PaperLib.DispersiveDivergence.ShiftedCombScale` for base-$S$
shifted-comb product wave-packet families on
$\mathbb{R}^n = \mathbb{R}^m \times \mathbb{R} \times \mathbb{R}^{n - m - 1}$ ($m + 2 \le n$),
establishing parameter positivity and scale bounds, shifted-comb fractional shift bounds,
coordinatewise separation, and the separated single-scale cube family `cubeFamily` in $[0, 1]^n$,
all proved under standard Lean axioms.

## Main declarations

* `PaperLib.DispersiveDivergence.ShiftedCombScale`: fixed-scale geometric parameter bundle with
  admissible exponent hypotheses and large-scale threshold inequalities.
* `PaperLib.DispersiveDivergence.ShiftedCombScale.Idx`,
  `PaperLib.DispersiveDivergence.ShiftedCombScale.rawCenter`,
  `PaperLib.DispersiveDivergence.ShiftedCombScale.cubeFamily`: product index type, raw cube
  center coordinates, and separated single-scale cube family in $[0, 1]^n$.
* `PaperLib.DispersiveDivergence.ShiftedCombScale.H₁_bounds`,
  `PaperLib.DispersiveDivergence.ShiftedCombScale.c_comb_sep`,
  `PaperLib.DispersiveDivergence.ShiftedCombScale.cubeFamily_card_real`: longitudinal block spacing
  bounds, base-$S$ comb separation, and exact cardinality formula.

## References

* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015,
  DOI `10.1017/cbo9781316227619`.
* R. Lucà and K. M. Rogers, *Coherence on fractals versus pointwise convergence for the
  Schrödinger equation*, Comm. Math. Phys. **351** (2017), no. 1, 341–359,
  DOI `10.1007/s00220-016-2722-8`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Pointwise convergence over fractals for dispersive
  equations with homogeneous symbol*, J. Math. Anal. Appl. **515** (2022), no. 1, 126385,
  DOI `10.1016/j.jmaa.2022.126385`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Counterexamples for the fractal Schrödinger convergence
  problem with an intermediate space trick*, Commun. Pure Appl. Anal. **21** (2022), no. 11,
  3777–3812.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace

namespace PaperLib.DispersiveDivergence

public section

noncomputable section

/-! ### Section 1: Fixed-Scale Shifted-Comb Geometric Configuration and Cube Family -/

private lemma floor_half_le_and_le {x : ℝ} (hx : 1 ≤ x) :
    x / 2 ≤ (Nat.floor x : ℝ) ∧ (Nat.floor x : ℝ) ≤ x := by
  refine ⟨?_, Nat.floor_le (by linarith)⟩
  rcases lt_or_ge x 2 with hlt | hge
  · have h1 : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx)
    have h1r : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast h1
    linarith
  · linarith [Nat.lt_floor_add_one x]

private lemma two_scale_sep {P Q : ℕ} (y : Fin P → ℝ) {w ρ : ℝ}
    (hρ : 0 < ρ) (h4ρ : 4 * ρ ≤ w)
    (hy : ∀ a₁ a₂ : Fin P, a₁ ≠ a₂ → 4 * w ≤ |y a₁ - y a₂|)
    (hq : ∀ q : Fin Q, (q.1 : ℝ) * (4 * ρ) ≤ w)
    {a₁ a₂ : Fin P} {q₁ q₂ : Fin Q} (hne : (a₁, q₁) ≠ (a₂, q₂)) :
    3 * ρ ≤ |(y a₁ + (q₁.1 : ℝ) * (4 * ρ)) - (y a₂ + (q₂.1 : ℝ) * (4 * ρ))| := by
  by_cases ha : a₁ = a₂
  · subst ha
    have hqne : q₁ ≠ q₂ := fun h ↦ hne (by simp [h])
    have h1 : (1 : ℝ) ≤ |(q₁.1 : ℝ) - (q₂.1 : ℝ)| := by
      have : (q₁.1 : ℤ) ≠ (q₂.1 : ℤ) := fun h ↦ hqne (Fin.ext (by exact_mod_cast h))
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr this)
    rw [show y a₁ + (q₁.1 : ℝ) * (4 * ρ) - (y a₁ + (q₂.1 : ℝ) * (4 * ρ)) =
        ((q₁.1 : ℝ) - (q₂.1 : ℝ)) * (4 * ρ) by ring, abs_mul,
      abs_of_pos (by linarith : 0 < 4 * ρ)]
    calc 3 * ρ ≤ 1 * (4 * ρ) := by linarith
      _ ≤ |(q₁.1 : ℝ) - (q₂.1 : ℝ)| * (4 * ρ) := mul_le_mul_of_nonneg_right h1 (by linarith)
  · have hq1_nn : 0 ≤ (q₁.1 : ℝ) * (4 * ρ) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hq2_nn : 0 ≤ (q₂.1 : ℝ) * (4 * ρ) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hqdiff : |(q₁.1 : ℝ) * (4 * ρ) - (q₂.1 : ℝ) * (4 * ρ)| ≤ w := by
      rw [abs_le]; constructor <;> linarith [hq q₁, hq q₂]
    have htri := abs_sub_abs_le_abs_sub (y a₁ - y a₂)
      ((q₂.1 : ℝ) * (4 * ρ) - (q₁.1 : ℝ) * (4 * ρ))
    rw [abs_sub_comm ((q₂.1 : ℝ) * (4 * ρ))] at htri
    have heq : (y a₁ - y a₂) - ((q₂.1 : ℝ) * (4 * ρ) - (q₁.1 : ℝ) * (4 * ρ)) =
        (y a₁ + (q₁.1 : ℝ) * (4 * ρ)) - (y a₂ + (q₂.1 : ℝ) * (4 * ρ)) := by ring
    rw [heq] at htri
    linarith [hy a₁ a₂ ha]

/-- Fixed-scale geometric parameter bundle for the base-$S$ shifted-comb cube family on
$\mathbb{R}^n = \mathbb{R}^m \times \mathbb{R} \times \mathbb{R}^{n - m - 1}$. -/
structure ShiftedCombScale where
  /-- Ambient dimension $n$. -/
  n : ℕ
  /-- Number of translation coordinates $m$. -/
  m : ℕ
  /-- Dimension split condition $m + 2 \le n$. -/
  hmn : m + 2 ≤ n
  /-- Sobolev regularity $s > 0$. -/
  s : ℝ
  /-- Translation cardinality exponent $c_m$. -/
  cm : ℝ
  /-- Comb spacing exponent $\rho \in (1/2, 1)$. -/
  ρ : ℝ
  /-- Base-$S$ shift exponent $\kappa \in [0, 1 - \rho)$. -/
  κ : ℝ
  /-- Target Frostman exponent $\alpha' > 0$. -/
  α' : ℝ
  /-- Large frequency scale $R \ge 64$. -/
  R : ℝ
  /-- Positivity of $s$. -/
  hs0 : 0 < s
  /-- Nonnegativity of $c_m$. -/
  hcm0 : 0 ≤ cm
  /-- Vanishing of $c_m$ when $m = 0$. -/
  hcm_zero : m = 0 → cm = 0
  /-- Upper bound $c_m / m \le 1/2$ when $m \ge 1$. -/
  hcm_hi : 1 ≤ m → cm / (m : ℝ) ≤ 1 / 2
  /-- Lower bound $\rho > 1/2$. -/
  hρ_lo : 1 / 2 < ρ
  /-- Upper bound $\rho < 1$. -/
  hρ_hi : ρ < 1
  /-- Nonnegativity of $\kappa$. -/
  hκ0 : 0 ≤ κ
  /-- Upper bound $\kappa < 1 - \rho$. -/
  hκ_hi : κ < 1 - ρ
  /-- Time-block coherence constraint when $\kappa > 0$. -/
  hκ_time : 0 < κ → ((n - m - 1 : ℕ) : ℝ) * κ < 2 * ρ - 3 / 2
  /-- Positivity of $\alpha'$. -/
  hα'0 : 0 < α'
  /-- Frostman decay exponent inequality on $(0, 1]$. -/
  hα'_frost : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, α' * θ ≤ shiftedCombDecayExp n m cm ρ κ θ
  /-- Scale lower bound $R \ge 64$. -/
  hR64 : 64 ≤ R
  /-- Scale lower bound $R^{1 - \rho} \ge 8$. -/
  hR_1mρ : 8 ≤ R ^ (1 - ρ)
  /-- Scale lower bound $R^\rho \ge 32\pi$. -/
  hR_ρ : 32 * Real.pi ≤ R ^ ρ
  /-- Scale lower bound ensuring longitudinal block step $H_1 \le 1/16$. -/
  hR_p₁ : 16 * (8 + 4 * Real.pi) ≤ R ^ (min (2 * ρ - 1 - ((n - m - 1 : ℕ) : ℝ) * κ) (1 / 2))
  /-- Scale lower bound $R^\kappa \ge 2$ when $\kappa > 0$. -/
  hR_κ : 0 < κ → 2 ≤ R ^ κ
  /-- Scale lower bound $R^{1 - \rho - \kappa} \ge 8$ when $\kappa > 0$. -/
  hR_κ_gap : 0 < κ → 8 ≤ R ^ (1 - ρ - κ)
  /-- Scale lower bound ensuring longitudinal phase error $\le 1/16$ when $\kappa > 0$. -/
  hR_κ_time : 0 < κ → (Real.pi / 16) * R ^ (3 / 2 + ((n - m - 1 : ℕ) : ℝ) * κ - 2 * ρ) ≤ 1 / 16

namespace ShiftedCombScale

/-- Transverse-plus-longitudinal dimension $d = n - m \ge 2$. -/
@[expose] def d (C : ShiftedCombScale) : ℕ := C.n - C.m

/-- Per-coordinate translation exponent $u = c_m / m$ (or $0$ if $m = 0$). -/
@[expose] def u (C : ShiftedCombScale) : ℝ := if C.m = 0 then 0 else C.cm / (C.m : ℝ)

/-- Effective longitudinal spacing exponent $p_1$. -/
@[expose] def p₁ (C : ShiftedCombScale) : ℝ :=
  min (2 * C.ρ - 1 - ((C.d - 1 : ℕ) : ℝ) * C.κ) (1 / 2)

/-- Frequency comb spacing $D_0 = R^\rho$. -/
@[expose] def D₀ (C : ShiftedCombScale) : ℝ := C.R ^ C.ρ

/-- Number of comb teeth $M = \lfloor R^{1 - \rho} / 4 \rfloor$. -/
@[expose] def M (C : ShiftedCombScale) : ℕ := Nat.floor (C.R ^ (1 - C.ρ) / 4)

/-- Base-$S$ shift radix $S$ ($1$ if $\kappa = 0$, else $\lfloor R^\kappa \rfloor$). -/
@[expose] def S (C : ShiftedCombScale) : ℕ := if C.κ = 0 then 1 else Nat.floor (C.R ^ C.κ)

/-- Frequency width $L_m = \frac{1}{64} R^{1/2}$ in each translation coordinate. -/
@[expose] def lm (C : ShiftedCombScale) : ℝ := (1 / 64 : ℝ) * C.R ^ (1 / 2 : ℝ)

/-- Frequency width $L_1 = \frac{1}{64} R^{1/2}$ in the longitudinal coordinate. -/
@[expose] def L₁ (C : ShiftedCombScale) : ℝ := (1 / 64 : ℝ) * C.R ^ (1 / 2 : ℝ)

/-- Comb tooth width $\delta_{\mathrm{tooth}} = (512 n)^{-1}$. -/
@[expose] def δTooth (C : ShiftedCombScale) : ℝ := 1 / (512 * (C.n : ℝ))

/-- Base-$S$ comb frequency offset $R_{\mathrm{shift}}(j) = (D_0 / 2) / S^{j + 1}$. -/
@[expose] def rShift (C : ShiftedCombScale) (j : Fin (C.d - 1)) : ℝ :=
  (C.D₀ / 2) / (C.S : ℝ) ^ (j.1 + 1)

/-- Cube half-side length $\rho_R = (256 M D_0)^{-1}$. -/
@[expose] def ρR (C : ShiftedCombScale) : ℝ := 1 / (256 * (C.M : ℝ) * C.D₀)

/-- Number of coarse translates $P_m = \lfloor R^u \rfloor$ per translation coordinate. -/
@[expose] def pm (C : ShiftedCombScale) : ℕ := Nat.floor (C.R ^ C.u)

/-- Coarse translate center in $[1/4, 3/4)$ for a translation coordinate. -/
@[expose] def ym (C : ShiftedCombScale) (a : Fin C.pm) : ℝ :=
  1 / 4 + (a.1 : ℝ) / (2 * (C.pm : ℝ))

/-- Coherent half-width $w_m$ in each translation coordinate. -/
@[expose] def wm (C : ShiftedCombScale) : ℝ := min (1 / (8 * (C.pm : ℝ))) (1 / (16 * C.lm))

/-- Number of fine cubes $Q_m$ per coarse translate cluster. -/
@[expose] def qm (C : ShiftedCombScale) : ℕ := Nat.floor (C.wm / (4 * C.ρR))

/-- Cube center coordinate in a translation coordinate. -/
@[expose] def cmCoord (C : ShiftedCombScale) (a : Fin C.pm) (q : Fin C.qm) : ℝ :=
  C.ym a + (q.1 : ℝ) * (4 * C.ρR)

/-- Elementary time step $\Delta t = 2\pi / D_0^2$. -/
@[expose] def Δt (C : ShiftedCombScale) : ℝ := 2 * Real.pi / C.D₀ ^ 2

/-- Base-$S$ time block length $\Delta t_{\mathrm{blk}} = S^{d - 1} \Delta t$. -/
@[expose] def ΔtBlk (C : ShiftedCombScale) : ℝ := (C.S : ℝ) ^ (C.d - 1) * C.Δt

/-- Raw longitudinal spatial step $h_1 = 2 R \Delta t_{\mathrm{blk}}$. -/
@[expose] def h₁ (C : ShiftedCombScale) : ℝ := 2 * C.R * C.ΔtBlk

/-- Coherent longitudinal half-width $w_1 = (32 L_1)^{-1}$. -/
@[expose] def w₁ (C : ShiftedCombScale) : ℝ := 1 / (32 * C.L₁)

/-- Integer stride ensuring longitudinal blocks are separated by at least $4 w_1$. -/
@[expose] def step₁ (C : ShiftedCombScale) : ℕ := max 1 (Nat.ceil (4 * C.w₁ / C.h₁))

/-- Effective longitudinal block spacing $H_1 = \mathrm{step}_1 \cdot h_1$. -/
@[expose] def H₁ (C : ShiftedCombScale) : ℝ := (C.step₁ : ℝ) * C.h₁

/-- Initial longitudinal block index $p_{\min} = \lceil 1 / (4 H_1) \rceil$. -/
@[expose] def pMin (C : ShiftedCombScale) : ℕ := Nat.ceil ((1 / 4 : ℝ) / C.H₁)

/-- Number of longitudinal blocks $P_1 = \lfloor 1 / (4 H_1) \rfloor$. -/
@[expose] def P₁ (C : ShiftedCombScale) : ℕ := Nat.floor ((1 / 4 : ℝ) / C.H₁)

/-- Longitudinal coarse block center in $[1/4, 1/2]$. -/
@[expose] def x1Center (C : ShiftedCombScale) (p : Fin C.P₁) : ℝ :=
  ((C.pMin + p.1 : ℕ) : ℝ) * C.H₁

/-- Number of fine cubes $Q_1$ per longitudinal block. -/
@[expose] def Q₁ (C : ShiftedCombScale) : ℕ := Nat.floor (C.w₁ / (4 * C.ρR))

/-- Cube center coordinate in the longitudinal coordinate. -/
@[expose] def c1Coord (C : ShiftedCombScale) (p : Fin C.P₁) (q : Fin C.Q₁) : ℝ :=
  C.x1Center p + (q.1 : ℝ) * (4 * C.ρR)

/-- Initial comb lattice index $q_{\mathrm{lo}} = \lceil D_0 / (8\pi) \rceil + 1$. -/
@[expose] def qLo (C : ShiftedCombScale) : ℕ := Nat.ceil (C.D₀ / (8 * Real.pi)) + 1

/-- Number of comb lattice shifts $Q_{\mathrm{comb}} = \lfloor D_0 / (8\pi) \rfloor$. -/
@[expose] def qComb (C : ShiftedCombScale) : ℕ := Nat.floor (C.D₀ / (8 * Real.pi))

/-- Base-$S$ fractional shift $\theta_{\mathrm{shift}}(j, b) \in [0, 1)$. -/
@[expose] def θShift (C : ShiftedCombScale) (j : Fin (C.d - 1))
    (b : Fin (C.d - 1) → Fin C.S) : ℝ :=
  ∑ r : Fin (j.1 + 1), ((b ⟨r.1, by omega⟩).1 : ℝ) / (C.S : ℝ) ^ (j.1 + 1 - r.1)

/-- Shifted comb spatial center $c_{\mathrm{comb}}(j, q, b)$. -/
@[expose] def cComb (C : ShiftedCombScale) (j : Fin (C.d - 1)) (q : ℕ)
    (b : Fin (C.d - 1) → Fin C.S) : ℝ :=
  (2 * Real.pi / C.D₀) * ((q : ℝ) - C.θShift j b)

/-- Product index type addressing the cubes of `C.cubeFamily`. -/
abbrev Idx (C : ShiftedCombScale) :=
  (Fin C.m → (Fin C.pm × Fin C.qm)) × (Fin C.P₁ × Fin C.Q₁) ×
    ((Fin (C.d - 1) → Fin C.qComb) × (Fin (C.d - 1) → Fin C.S))

/-- Rewrite `C.d - 1` as `C.n - C.m - 1`. -/
theorem d_sub_one_eq (C : ShiftedCombScale) : C.d - 1 = C.n - C.m - 1 := rfl

/-- Positivity of the frequency scale `C.R`. -/
theorem R_pos (C : ShiftedCombScale) : 0 < C.R := by linarith [C.hR64]

/-- The frequency scale `C.R` is at least `1`. -/
theorem R_ge_one (C : ShiftedCombScale) : 1 ≤ C.R := by linarith [C.hR64]

/-- The ambient dimension `C.n` is at least `2`. -/
theorem n_ge_two (C : ShiftedCombScale) : 2 ≤ C.n := by have := C.hmn; omega

/-- Positivity of the real-valued ambient dimension `(C.n : ℝ)`. -/
theorem n_pos_real (C : ShiftedCombScale) : (0 : ℝ) < (C.n : ℝ) := by
  exact_mod_cast (by have := C.hmn; omega : 0 < C.n)

/-- Bounds $0 \le u \le 1/2$ on the per-coordinate translation exponent `C.u`. -/
theorem u_bounds (C : ShiftedCombScale) : 0 ≤ C.u ∧ C.u ≤ 1 / 2 := by
  dsimp [u]; split_ifs with hm
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨div_nonneg C.hcm0 (Nat.cast_nonneg _), C.hcm_hi (Nat.pos_of_ne_zero hm)⟩

/-- Identity `C.m * C.u = C.cm`. -/
theorem m_mul_u (C : ShiftedCombScale) : (C.m : ℝ) * C.u = C.cm := by
  dsimp [u]; split_ifs with hm
  · simp [hm, C.hcm_zero hm]
  · exact mul_div_cancel₀ C.cm (Nat.cast_ne_zero.mpr hm)

/-- Bounds $0 < p_1 \le 1/2$ on the effective longitudinal spacing exponent `C.p₁`. -/
theorem p₁_bounds (C : ShiftedCombScale) : 0 < C.p₁ ∧ C.p₁ ≤ 1 / 2 := by
  refine ⟨lt_min ?_ (by norm_num), min_le_right _ _⟩
  rcases eq_or_lt_of_le C.hκ0 with hκ | hκ
  · rw [← hκ]; linarith [C.hρ_lo]
  · have := C.hκ_time hκ; rw [d_sub_one_eq]; linarith

/-- Bounds $32\pi \le D_0 \le R / 8$ on the frequency comb spacing `C.D₀`. -/
theorem D₀_bounds (C : ShiftedCombScale) : 32 * Real.pi ≤ C.D₀ ∧ C.D₀ ≤ C.R / 8 := by
  refine ⟨C.hR_ρ, ?_⟩
  have hprod : C.D₀ * C.R ^ (1 - C.ρ) = C.R := by
    rw [D₀, ← Real.rpow_add C.R_pos]; ring_nf; exact Real.rpow_one C.R
  have hD : 0 < C.D₀ := Real.rpow_pos_of_pos C.R_pos _
  nlinarith [C.hR_1mρ]

/-- Positivity of the frequency comb spacing `C.D₀`. -/
theorem D₀_pos (C : ShiftedCombScale) : 0 < C.D₀ :=
  lt_of_lt_of_le (by positivity [Real.pi_pos]) C.D₀_bounds.1

/-- Bounds $\frac{1}{8} R^{1 - \rho} \le M \le \frac{1}{4} R^{1 - \rho}$ on `C.M`. -/
theorem M_bounds (C : ShiftedCombScale) :
    C.R ^ (1 - C.ρ) / 8 ≤ (C.M : ℝ) ∧ (C.M : ℝ) ≤ C.R ^ (1 - C.ρ) / 4 := by
  have hf := floor_half_le_and_le (by linarith [C.hR_1mρ] : 1 ≤ C.R ^ (1 - C.ρ) / 4)
  dsimp [M]; exact ⟨by linarith [hf.1], hf.2⟩

/-- The comb tooth count `C.M` is at least `1`. -/
theorem M_pos (C : ShiftedCombScale) : 1 ≤ C.M := by
  have : (1 : ℝ) ≤ (C.M : ℝ) := by linarith [C.M_bounds.1, C.hR_1mρ]
  exact_mod_cast this

/-- Bounds $R / 8 \le M D_0 \le R / 4$ on the total comb span `C.M * C.D₀`. -/
theorem M_mul_D₀_bounds (C : ShiftedCombScale) :
    C.R / 8 ≤ (C.M : ℝ) * C.D₀ ∧ (C.M : ℝ) * C.D₀ ≤ C.R / 4 := by
  have hprod : C.R ^ (1 - C.ρ) * C.D₀ = C.R := by
    rw [D₀, ← Real.rpow_add C.R_pos]; ring_nf; exact Real.rpow_one C.R
  have h1 := mul_le_mul_of_nonneg_right C.M_bounds.1 C.D₀_pos.le
  have h2 := mul_le_mul_of_nonneg_right C.M_bounds.2 C.D₀_pos.le
  exact ⟨by linarith, by linarith⟩

/-- Bounds $\frac{1}{2} R^\kappa \le S \le R^\kappa$ on the base-$S$ shift radix `C.S`. -/
theorem S_bounds (C : ShiftedCombScale) :
    (1 / 2 : ℝ) * C.R ^ C.κ ≤ (C.S : ℝ) ∧ (C.S : ℝ) ≤ C.R ^ C.κ := by
  dsimp [S]; split_ifs with hκ
  · simp [hκ]; norm_num
  · have hκp : 0 < C.κ := lt_of_le_of_ne C.hκ0 (Ne.symm hκ)
    have hf := floor_half_le_and_le (by linarith [C.hR_κ hκp] : 1 ≤ C.R ^ C.κ)
    exact ⟨by linarith [hf.1], hf.2⟩

/-- The base-$S$ shift radix `C.S` is at least `1`. -/
theorem S_pos (C : ShiftedCombScale) : 1 ≤ C.S := by
  dsimp [S]; split_ifs with hκ
  · exact le_rfl
  · have hκp : 0 < C.κ := lt_of_le_of_ne C.hκ0 (Ne.symm hκ)
    exact Nat.le_floor (by norm_num; linarith [C.hR_κ hκp])

/-- Comparison `C.S ≤ C.M` between the base-$S$ radix and the comb tooth count. -/
theorem S_le_M (C : ShiftedCombScale) : C.S ≤ C.M := by
  rcases eq_or_lt_of_le C.hκ0 with hκ | hκ
  · simp only [S, ← hκ, ↓reduceIte]; exact C.M_pos
  · have hprod : C.R ^ C.κ * C.R ^ (1 - C.ρ - C.κ) = C.R ^ (1 - C.ρ) := by
      rw [← Real.rpow_add C.R_pos]; congr 1; ring
    have hRκ : 0 < C.R ^ C.κ := Real.rpow_pos_of_pos C.R_pos _
    have hle : (C.S : ℝ) ≤ (C.M : ℝ) := by
      have h1 : C.R ^ C.κ ≤ C.R ^ (1 - C.ρ) / 8 := by nlinarith [C.hR_κ_gap hκ]
      linarith [C.S_bounds.2, C.M_bounds.1]
    exact_mod_cast hle

/-- Bounds $(64 R)^{-1} \le \rho_R \le (32 R)^{-1}$ on the cube half-side length `C.ρR`. -/
theorem ρ_R_bounds (C : ShiftedCombScale) :
    1 / (64 * C.R) ≤ C.ρR ∧ C.ρR ≤ 1 / (32 * C.R) := by
  have hMD := C.M_mul_D₀_bounds
  have hR := C.R_pos
  have hMDp : 0 < (C.M : ℝ) * C.D₀ := by linarith
  dsimp [ρR]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
  · rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith

/-- Positivity of the cube half-side length `C.ρR`. -/
theorem ρ_R_pos (C : ShiftedCombScale) : 0 < C.ρR :=
  lt_of_lt_of_le (by positivity [C.R_pos]) C.ρ_R_bounds.1

/-- Upper bound `C.ρR ≤ 1 / 8`. -/
theorem ρ_R_le_eighth (C : ShiftedCombScale) : C.ρR ≤ 1 / 8 := by
  have h2 : 1 / (32 * C.R) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity [C.R_pos]) (by norm_num)]; linarith [C.hR64]
  exact C.ρ_R_bounds.2.trans h2

/-- Positivity of the translation frequency width `C.lm`. -/
theorem L_m_pos (C : ShiftedCombScale) : 0 < C.lm := by
  dsimp [lm]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos C.R_pos _)

/-- Positivity of the longitudinal frequency width `C.L₁`. -/
theorem L₁_pos (C : ShiftedCombScale) : 0 < C.L₁ := C.L_m_pos

/-- Bounds $0 < \delta_{\mathrm{tooth}} \le 1 / 1024$ on the comb tooth width `C.δTooth`. -/
theorem δ_tooth_bounds (C : ShiftedCombScale) : 0 < C.δTooth ∧ C.δTooth ≤ 1 / 1024 := by
  have hn : (2 : ℝ) ≤ (C.n : ℝ) := by exact_mod_cast C.n_ge_two
  dsimp [δTooth]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- Bounds $\frac{1}{2} R^u \le P_m \le R^u$ on the coarse translate count `C.pm`. -/
theorem P_m_bounds (C : ShiftedCombScale) :
    (1 / 2 : ℝ) * C.R ^ C.u ≤ (C.pm : ℝ) ∧ (C.pm : ℝ) ≤ C.R ^ C.u := by
  have hf := floor_half_le_and_le (Real.one_le_rpow C.R_ge_one C.u_bounds.1)
  dsimp [pm]; exact ⟨by linarith [hf.1], hf.2⟩

/-- The coarse translate count `C.pm` is at least `1`. -/
theorem P_m_pos (C : ShiftedCombScale) : 1 ≤ C.pm :=
  Nat.le_floor (by simpa using Real.one_le_rpow C.R_ge_one C.u_bounds.1)

/-- Bounds $\frac{1}{8} R^{-1/2} \le w_m \le 4 R^{-1/2}$ on the translation half-width `C.wm`. -/
theorem w_m_bounds (C : ShiftedCombScale) :
    (1 / 8 : ℝ) * C.R ^ (-1 / 2 : ℝ) ≤ C.wm ∧ C.wm ≤ 4 * C.R ^ (-1 / 2 : ℝ) := by
  have hR_half : C.R ^ (1 / 2 : ℝ) * C.R ^ (-1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add C.R_pos]; norm_num
  have h16 : 1 / (16 * C.lm) = 4 * C.R ^ (-1 / 2 : ℝ) := by
    have hpos : 0 < C.R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos C.R_pos _
    dsimp [lm]; field_simp [hpos.ne']; linarith
  have hPm_le : (C.pm : ℝ) ≤ C.R ^ (1 / 2 : ℝ) :=
    C.P_m_bounds.2.trans (Real.rpow_le_rpow_of_exponent_le C.R_ge_one C.u_bounds.2)
  have h8 : (1 / 8 : ℝ) * C.R ^ (-1 / 2 : ℝ) ≤ 1 / (8 * (C.pm : ℝ)) := by
    have hPm_p : (0 : ℝ) < (C.pm : ℝ) := Nat.cast_pos.mpr C.P_m_pos
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hR_half, Real.rpow_pos_of_pos C.R_pos (-1 / 2 : ℝ)]
  dsimp [wm]; rw [h16]
  exact ⟨le_min h8 (by linarith [Real.rpow_pos_of_pos C.R_pos (-1 / 2 : ℝ)]), min_le_right _ _⟩

/-- Upper bound `C.wm ≤ 1 / 8` on the coherent translation half-width. -/
theorem w_m_le_eighth (C : ShiftedCombScale) : C.wm ≤ 1 / 8 := by
  have h1 : (1 : ℝ) ≤ (C.pm : ℝ) := Nat.one_le_cast.mpr C.P_m_pos
  calc C.wm ≤ 1 / (8 * (C.pm : ℝ)) := min_le_left _ _
    _ ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

private lemma four_ρ_le_inv_eight_R (C : ShiftedCombScale) : 4 * C.ρR ≤ 1 / (8 * C.R) := by
  calc 4 * C.ρR ≤ 4 * (1 / (32 * C.R)) := by linarith [C.ρ_R_bounds.2]
    _ = 1 / (8 * C.R) := by field_simp [C.R_pos.ne']; ring

private lemma inv_eight_R_le_half_pow (C : ShiftedCombScale) :
    1 / (8 * C.R) ≤ (1 / 8 : ℝ) * C.R ^ (-1 / 2 : ℝ) := by
  have hprod : C.R ^ (-1 / 2 : ℝ) * C.R = C.R ^ (1 / 2 : ℝ) := by
    calc C.R ^ (-1 / 2 : ℝ) * C.R = C.R ^ (-1 / 2 : ℝ) * C.R ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = C.R ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add C.R_pos]; norm_num
  have hge : (1 : ℝ) ≤ C.R ^ (1 / 2 : ℝ) := Real.one_le_rpow C.R_ge_one (by norm_num)
  rw [div_le_iff₀ (by positivity [C.R_pos])]; linarith

/-- Bounds $w_m / (8 \rho_R) \le Q_m \le w_m / (4 \rho_R)$ on the fine translation count. -/
theorem Q_m_bounds (C : ShiftedCombScale) :
    C.wm / (8 * C.ρR) ≤ (C.qm : ℝ) ∧ (C.qm : ℝ) ≤ C.wm / (4 * C.ρR) := by
  have hge1 : 1 ≤ C.wm / (4 * C.ρR) := by
    rw [one_le_div (by linarith [C.ρ_R_pos])]
    exact (C.four_ρ_le_inv_eight_R.trans C.inv_eight_R_le_half_pow).trans C.w_m_bounds.1
  have hf := floor_half_le_and_le hge1
  have hdiv : C.wm / (4 * C.ρR) / 2 = C.wm / (8 * C.ρR) := by ring
  dsimp [qm]; exact ⟨by linarith [hf.1, hdiv], hf.2⟩

/-- The fine translation count `C.qm` per coarse cluster is at least `1`. -/
theorem Q_m_pos (C : ShiftedCombScale) : 1 ≤ C.qm :=
  Nat.le_floor (by
    rw [Nat.cast_one, one_le_div (by linarith [C.ρ_R_pos])]
    exact (C.four_ρ_le_inv_eight_R.trans C.inv_eight_R_le_half_pow).trans C.w_m_bounds.1)

/-- Explicit formula `C.w₁ = 2 * C.R ^ (-1 / 2 : ℝ)` for the longitudinal half-width. -/
theorem w₁_eq (C : ShiftedCombScale) : C.w₁ = 2 * C.R ^ (-1 / 2 : ℝ) := by
  have hpos : 0 < C.R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos C.R_pos _
  have hprod : C.R ^ (1 / 2 : ℝ) * C.R ^ (-1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add C.R_pos]; norm_num
  dsimp [w₁, L₁]; field_simp [hpos.ne']; linarith

/-- Positivity of the longitudinal coherent half-width `C.w₁`. -/
theorem w₁_pos (C : ShiftedCombScale) : 0 < C.w₁ := by
  rw [C.w₁_eq]; exact mul_pos two_pos (Real.rpow_pos_of_pos C.R_pos _)

/-- Upper bound `C.w₁ ≤ 1 / 4` on the longitudinal coherent half-width. -/
theorem w₁_le_quarter (C : ShiftedCombScale) : C.w₁ ≤ 1 / 4 := by
  rw [C.w₁_eq]
  have h8 : (8 : ℝ) ≤ C.R ^ (1 / 2 : ℝ) := by
    have hsq : (8 : ℝ) ^ (2 : ℝ) ≤ (C.R ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
      rw [← Real.rpow_mul C.R_pos.le]; norm_num; exact C.hR64
    exact le_of_not_gt fun hlt ↦ not_lt_of_ge hsq
      (Real.rpow_lt_rpow (Real.rpow_nonneg C.R_pos.le _) hlt (by norm_num))
  have hprod : C.R ^ (1 / 2 : ℝ) * C.R ^ (-1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add C.R_pos]; norm_num
  nlinarith [Real.rpow_pos_of_pos C.R_pos (-1 / 2 : ℝ)]

/-- Positivity of the raw longitudinal spatial step `C.h₁`. -/
theorem h₁_pos (C : ShiftedCombScale) : 0 < C.h₁ := by
  dsimp [h₁, ΔtBlk, Δt]
  have hS : (0 : ℝ) < (C.S : ℝ) := Nat.cast_pos.mpr C.S_pos
  positivity [C.R_pos, C.D₀_pos, Real.pi_pos]

/-- Upper bound $h_1 \le 4\pi R^{-(2\rho - 1 - (d - 1)\kappa)}$ on `C.h₁`. -/
theorem h₁_le (C : ShiftedCombScale) :
    C.h₁ ≤ 4 * Real.pi * C.R ^ (-(2 * C.ρ - 1 - ((C.d - 1 : ℕ) : ℝ) * C.κ)) := by
  have hSpow : (C.S : ℝ) ^ (C.d - 1) ≤ C.R ^ (((C.d - 1 : ℕ) : ℝ) * C.κ) := by
    calc (C.S : ℝ) ^ (C.d - 1) ≤ (C.R ^ C.κ) ^ (C.d - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) C.S_bounds.2 _
      _ = (C.R ^ C.κ) ^ ((C.d - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = C.R ^ (((C.d - 1 : ℕ) : ℝ) * C.κ) := by
          rw [← Real.rpow_mul C.R_pos.le, mul_comm]
  have hD2 : C.D₀ ^ 2 = C.R ^ (2 * C.ρ) := by
    rw [D₀, ← Real.rpow_natCast _ 2, ← Real.rpow_mul C.R_pos.le]; congr 1; push_cast; ring
  have hR0 : 0 ≤ C.R := C.R_pos.le
  dsimp [h₁, ΔtBlk, Δt]; rw [hD2]
  have hmul : 2 * C.R * ((C.S : ℝ) ^ (C.d - 1) * (2 * Real.pi / C.R ^ (2 * C.ρ))) ≤
      2 * C.R * (C.R ^ (((C.d - 1 : ℕ) : ℝ) * C.κ) * (2 * Real.pi / C.R ^ (2 * C.ρ))) := by
    gcongr
  calc 2 * C.R * ((C.S : ℝ) ^ (C.d - 1) * (2 * Real.pi / C.R ^ (2 * C.ρ)))
      ≤ 2 * C.R * (C.R ^ (((C.d - 1 : ℕ) : ℝ) * C.κ) * (2 * Real.pi / C.R ^ (2 * C.ρ))) := hmul
    _ = 4 * Real.pi * (C.R * C.R ^ (((C.d - 1 : ℕ) : ℝ) * C.κ) / C.R ^ (2 * C.ρ)) := by ring
    _ = 4 * Real.pi * C.R ^ (-(2 * C.ρ - 1 - ((C.d - 1 : ℕ) : ℝ) * C.κ)) := by
        congr 1
        calc C.R * C.R ^ (((C.d - 1 : ℕ) : ℝ) * C.κ) / C.R ^ (2 * C.ρ)
            = C.R ^ (1 : ℝ) * C.R ^ (((C.d - 1 : ℕ) : ℝ) * C.κ) / C.R ^ (2 * C.ρ) := by
              rw [Real.rpow_one]
          _ = C.R ^ (1 + ((C.d - 1 : ℕ) : ℝ) * C.κ - 2 * C.ρ) := by
              rw [← Real.rpow_add C.R_pos, ← Real.rpow_sub C.R_pos]
          _ = _ := by congr 1; ring

/-- Two-sided bounds $4 w_1 \le H_1$ and $8 R^{-p_1} \le H_1 \le (8 + 4\pi) R^{-p_1}$. -/
theorem H₁_bounds (C : ShiftedCombScale) :
    4 * C.w₁ ≤ C.H₁ ∧ 8 * C.R ^ (-C.p₁) ≤ C.H₁ ∧
      C.H₁ ≤ (8 + 4 * Real.pi) * C.R ^ (-C.p₁) := by
  have hh₁p := C.h₁_pos
  have hstep_ge_w : 4 * C.w₁ / C.h₁ ≤ (C.step₁ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hstep_le : (C.step₁ : ℝ) ≤ 4 * C.w₁ / C.h₁ + 1 := by
    have h4w_pos : 0 < 4 * C.w₁ := by linarith [C.w₁_pos]
    have hceil_lt : (Nat.ceil (4 * C.w₁ / C.h₁) : ℝ) < 4 * C.w₁ / C.h₁ + 1 :=
      Nat.ceil_lt_add_one (div_nonneg h4w_pos.le hh₁p.le)
    have h1_le : (1 : ℝ) ≤ 4 * C.w₁ / C.h₁ + 1 := by linarith [div_pos h4w_pos hh₁p]
    dsimp [step₁]; push_cast; exact max_le h1_le hceil_lt.le
  have h4w : 4 * C.w₁ ≤ C.H₁ := by dsimp [H₁]; exact (div_le_iff₀ hh₁p).mp hstep_ge_w
  have hH_le : C.H₁ ≤ 4 * C.w₁ + C.h₁ := by
    dsimp [H₁]
    calc (C.step₁ : ℝ) * C.h₁ ≤ (4 * C.w₁ / C.h₁ + 1) * C.h₁ :=
          mul_le_mul_of_nonneg_right hstep_le hh₁p.le
      _ = 4 * C.w₁ + C.h₁ := by field_simp [hh₁p.ne']
  have h4w_le : 4 * C.w₁ ≤ 8 * C.R ^ (-C.p₁) := by
    rw [C.w₁_eq]
    have hle : C.R ^ (-1 / 2 : ℝ) ≤ C.R ^ (-C.p₁) :=
      Real.rpow_le_rpow_of_exponent_le C.R_ge_one (by linarith [C.p₁_bounds.2])
    linarith
  have hh₁_le_p₁ : C.h₁ ≤ 4 * Real.pi * C.R ^ (-C.p₁) := by
    have hle : C.R ^ (-(2 * C.ρ - 1 - ((C.d - 1 : ℕ) : ℝ) * C.κ)) ≤ C.R ^ (-C.p₁) :=
      Real.rpow_le_rpow_of_exponent_le C.R_ge_one (neg_le_neg (min_le_left _ _))
    exact C.h₁_le.trans (mul_le_mul_of_nonneg_left hle (by positivity [Real.pi_pos]))
  refine ⟨h4w, ?_, by linarith⟩
  rcases le_or_gt (1 / 2 : ℝ) (2 * C.ρ - 1 - ((C.d - 1 : ℕ) : ℝ) * C.κ) with hge | hlt
  · have hp₁_eq : C.p₁ = 1 / 2 := min_eq_right hge
    rw [hp₁_eq]; rw [C.w₁_eq] at h4w; linarith
  · have hκ0 : C.κ = 0 := by
      by_contra hne
      have := C.hκ_time (lt_of_le_of_ne C.hκ0 (Ne.symm hne)); rw [d_sub_one_eq] at hlt; linarith
    have hlt' : 2 * C.ρ - 1 < 1 / 2 := by rw [hκ0, mul_zero, sub_zero] at hlt; exact hlt
    have hp₁_eq : C.p₁ = 2 * C.ρ - 1 := by
      rw [p₁, hκ0, mul_zero, sub_zero]; exact min_eq_left hlt'.le
    have hS1 : C.S = 1 := by simp [S, hκ0]
    have hh₁_eq : C.h₁ = 4 * Real.pi * C.R ^ (-C.p₁) := by
      dsimp [h₁, ΔtBlk, Δt]; rw [hS1, hp₁_eq]
      have hD2 : C.D₀ ^ 2 = C.R ^ (2 * C.ρ) := by
        rw [D₀, ← Real.rpow_natCast _ 2, ← Real.rpow_mul C.R_pos.le]; congr 1; push_cast; ring
      rw [hD2]; simp only [Nat.cast_one, one_pow, one_mul]
      calc 2 * C.R * (2 * Real.pi / C.R ^ (2 * C.ρ))
          = 4 * Real.pi * (C.R ^ (1 : ℝ) / C.R ^ (2 * C.ρ)) := by rw [Real.rpow_one]; ring
        _ = 4 * Real.pi * C.R ^ (-(2 * C.ρ - 1)) := by
            congr 1; rw [← Real.rpow_sub C.R_pos]; congr 1; ring
    have hstep_ge1 : (1 : ℝ) ≤ (C.step₁ : ℝ) := by exact_mod_cast le_max_left 1 _
    have hH_ge : C.h₁ ≤ C.H₁ := by dsimp [H₁]; nlinarith
    have h8 : 8 * C.R ^ (-C.p₁) ≤ 4 * Real.pi * C.R ^ (-C.p₁) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (Real.rpow_nonneg C.R_pos.le _)
    linarith

/-- Positivity of the effective longitudinal block spacing `C.H₁`. -/
theorem H₁_pos (C : ShiftedCombScale) : 0 < C.H₁ := by linarith [C.H₁_bounds.1, C.w₁_pos]

/-- Upper bound `C.H₁ ≤ 1 / 16` on the effective longitudinal block spacing. -/
theorem H₁_le_sixteenth (C : ShiftedCombScale) : C.H₁ ≤ 1 / 16 := by
  have hprod : C.R ^ C.p₁ * C.R ^ (-C.p₁) = 1 := by rw [← Real.rpow_add C.R_pos]; simp
  have hRp₁ : 16 * (8 + 4 * Real.pi) ≤ C.R ^ C.p₁ := C.hR_p₁
  have h1 : (8 + 4 * Real.pi) * C.R ^ (-C.p₁) ≤ 1 / 16 := by
    nlinarith [hRp₁, hprod, Real.rpow_pos_of_pos C.R_pos (-C.p₁)]
  exact C.H₁_bounds.2.2.trans h1

/-- Bounds $\frac{1}{8 H_1} \le P_1 \le \frac{1}{4 H_1}$ on the longitudinal block count. -/
theorem P₁_bounds (C : ShiftedCombScale) :
    (1 / 8 : ℝ) / C.H₁ ≤ (C.P₁ : ℝ) ∧ (C.P₁ : ℝ) ≤ (1 / 4 : ℝ) / C.H₁ := by
  have hge4 : 4 ≤ (1 / 4 : ℝ) / C.H₁ := by
    rw [le_div_iff₀ C.H₁_pos]; linarith [C.H₁_le_sixteenth]
  have hf := floor_half_le_and_le (by linarith : 1 ≤ (1 / 4 : ℝ) / C.H₁)
  have hdiv : (1 / 4 : ℝ) / C.H₁ / 2 = (1 / 8 : ℝ) / C.H₁ := by ring
  dsimp [P₁]; exact ⟨by linarith [hf.1, hdiv], hf.2⟩

/-- The longitudinal block count `C.P₁` is at least `1`. -/
theorem P₁_pos (C : ShiftedCombScale) : 1 ≤ C.P₁ := by
  have : 2 ≤ (1 / 8 : ℝ) / C.H₁ := by rw [le_div_iff₀ C.H₁_pos]; linarith [C.H₁_le_sixteenth]
  exact_mod_cast (by linarith [C.P₁_bounds.1] : (1 : ℝ) ≤ (C.P₁ : ℝ))

/-- Inclusion `C.x1Center p ∈ [1 / 4, 1 / 2]` for every longitudinal coarse block center. -/
theorem x₁_center_bounds (C : ShiftedCombScale) (p : Fin C.P₁) :
    1 / 4 ≤ C.x1Center p ∧ C.x1Center p ≤ 1 / 2 := by
  dsimp [x1Center]
  have hp_lo : (1 / 4 : ℝ) / C.H₁ ≤ (C.pMin : ℝ) := Nat.le_ceil _
  have hp_hi : (C.pMin : ℝ) < (1 / 4 : ℝ) / C.H₁ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by norm_num) C.H₁_pos.le)
  have hidx_hi : (p.1 : ℝ) ≤ (C.P₁ : ℝ) - 1 := by
    have : (p.1 : ℝ) + 1 ≤ (C.P₁ : ℝ) := by exact_mod_cast p.2
    linarith
  have hlo : 1 / 4 ≤ ((C.pMin : ℝ) + (p.1 : ℝ)) * C.H₁ :=
    (div_le_iff₀ C.H₁_pos).mp (by linarith [Nat.cast_nonneg (α := ℝ) p.1])
  have hadd : (1 / 4 : ℝ) / C.H₁ + (1 / 4 : ℝ) / C.H₁ = (1 / 2 : ℝ) / C.H₁ := by ring
  have hhi : ((C.pMin : ℝ) + (p.1 : ℝ)) * C.H₁ ≤ 1 / 2 :=
    (le_div_iff₀ C.H₁_pos).mp (by linarith [C.P₁_bounds.2, hadd])
  push_cast; exact ⟨hlo, hhi⟩

/-- Bounds $w_1 / (8 \rho_R) \le Q_1 \le w_1 / (4 \rho_R)$ on the longitudinal fine count. -/
theorem Q₁_bounds (C : ShiftedCombScale) :
    C.w₁ / (8 * C.ρR) ≤ (C.Q₁ : ℝ) ∧ (C.Q₁ : ℝ) ≤ C.w₁ / (4 * C.ρR) := by
  have hge1 : 1 ≤ C.w₁ / (4 * C.ρR) := by
    rw [one_le_div (by linarith [C.ρ_R_pos]), C.w₁_eq]
    have h1 := C.four_ρ_le_inv_eight_R.trans C.inv_eight_R_le_half_pow
    linarith [Real.rpow_pos_of_pos C.R_pos (-1 / 2 : ℝ)]
  have hf := floor_half_le_and_le hge1
  have hdiv : C.w₁ / (4 * C.ρR) / 2 = C.w₁ / (8 * C.ρR) := by ring
  dsimp [Q₁]; exact ⟨by linarith [hf.1, hdiv], hf.2⟩

/-- The longitudinal fine cube count `C.Q₁` per coarse block is at least `1`. -/
theorem Q₁_pos (C : ShiftedCombScale) : 1 ≤ C.Q₁ :=
  Nat.le_floor (by
    rw [Nat.cast_one, one_le_div (by linarith [C.ρ_R_pos]), C.w₁_eq]
    have h1 := C.four_ρ_le_inv_eight_R.trans C.inv_eight_R_le_half_pow
    linarith [Real.rpow_pos_of_pos C.R_pos (-1 / 2 : ℝ)])

/-- Bounds $D_0 / (16\pi) \le Q_{\mathrm{comb}} \le D_0 / (8\pi)$ on `C.qComb`. -/
theorem Q_comb_bounds (C : ShiftedCombScale) :
    C.D₀ / (16 * Real.pi) ≤ (C.qComb : ℝ) ∧ (C.qComb : ℝ) ≤ C.D₀ / (8 * Real.pi) := by
  have hge4 : 4 ≤ C.D₀ / (8 * Real.pi) := by
    rw [le_div_iff₀ (by positivity [Real.pi_pos])]; linarith [C.D₀_bounds.1]
  have hf := floor_half_le_and_le (by linarith : 1 ≤ C.D₀ / (8 * Real.pi))
  have hdiv : C.D₀ / (8 * Real.pi) / 2 = C.D₀ / (16 * Real.pi) := by ring
  dsimp [qComb]; exact ⟨by linarith [hf.1, hdiv], hf.2⟩

/-- The comb lattice shift count `C.qComb` is at least `1`. -/
theorem Q_comb_pos (C : ShiftedCombScale) : 1 ≤ C.qComb :=
  Nat.le_floor (by
    rw [Nat.cast_one, one_le_div (by positivity [Real.pi_pos])]
    linarith [C.D₀_bounds.1, Real.pi_pos])

/-- Bounds $0 \le \theta_{\mathrm{shift}}(j, b) < 1$ for every base-$S$ fractional shift. -/
theorem θ_shift_bounds (C : ShiftedCombScale) (j : Fin (C.d - 1))
    (b : Fin (C.d - 1) → Fin C.S) : 0 ≤ C.θShift j b ∧ C.θShift j b < 1 := by
  have hSp : (0 : ℝ) < (C.S : ℝ) := Nat.cast_pos.mpr C.S_pos
  have hpowp : (0 : ℝ) < (C.S : ℝ) ^ (j.1 + 1) := pow_pos hSp _
  refine ⟨Finset.sum_nonneg fun r _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
  have hmul : (C.S : ℝ) ^ (j.1 + 1) * C.θShift j b =
      ((∑ r : Fin (j.1 + 1), (b ⟨r.1, by omega⟩).1 * C.S ^ r.1 : ℕ) : ℝ) := by
    dsimp [θShift]; rw [Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsplit : (C.S : ℝ) ^ (j.1 + 1) = (C.S : ℝ) ^ r.1 * (C.S : ℝ) ^ (j.1 + 1 - r.1) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]; field_simp [(pow_pos hSp _).ne']
  have hlt_r : (C.S : ℝ) ^ (j.1 + 1) * C.θShift j b < (C.S : ℝ) ^ (j.1 + 1) := by
    rw [hmul]; exact_mod_cast baseS_sum_lt (fun r : Fin (j.1 + 1) ↦ b ⟨r.1, by omega⟩)
  nlinarith

/-- Containment $c_{\mathrm{comb}}(j, q_{\mathrm{lo}} + q, b) \in [1/4, 3/4]$ for shifted comb
spatial centers. -/
theorem c_comb_bounds (C : ShiftedCombScale) (j : Fin (C.d - 1))
    (q : Fin C.qComb) (b : Fin (C.d - 1) → Fin C.S) :
    1 / 4 ≤ C.cComb j (C.qLo + q.1) b ∧ C.cComb j (C.qLo + q.1) b ≤ 3 / 4 := by
  dsimp [cComb]
  have hθ := C.θ_shift_bounds j b
  have h8pi : 0 < 8 * Real.pi := by positivity [Real.pi_pos]
  have hqlo_ge : C.D₀ / (8 * Real.pi) + 1 ≤ (C.qLo : ℝ) := by
    dsimp [qLo]; push_cast; linarith [Nat.le_ceil (C.D₀ / (8 * Real.pi))]
  have hqlo_lt : (C.qLo : ℝ) < C.D₀ / (8 * Real.pi) + 2 := by
    dsimp [qLo]; push_cast
    linarith [Nat.ceil_lt_add_one (div_nonneg C.D₀_pos.le h8pi.le)]
  have hq_hi : (q.1 : ℝ) ≤ C.D₀ / (8 * Real.pi) - 1 := by
    have : (q.1 : ℝ) + 1 ≤ (C.qComb : ℝ) := by exact_mod_cast q.2
    linarith [C.Q_comb_bounds.2]
  have hge4 : 4 ≤ C.D₀ / (8 * Real.pi) := by rw [le_div_iff₀ h8pi]; linarith [C.D₀_bounds.1]
  have hfac : 0 < 2 * Real.pi / C.D₀ := div_pos (by positivity [Real.pi_pos]) C.D₀_pos
  have hlo_arg : C.D₀ / (8 * Real.pi) ≤ ((C.qLo + q.1 : ℕ) : ℝ) - C.θShift j b := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) q.1]
  have h3d : C.D₀ / (8 * Real.pi) + C.D₀ / (8 * Real.pi) + C.D₀ / (8 * Real.pi) =
      3 * C.D₀ / (8 * Real.pi) := by ring
  have hhi_arg : ((C.qLo + q.1 : ℕ) : ℝ) - C.θShift j b ≤ 3 * C.D₀ / (8 * Real.pi) := by
    push_cast; linarith
  constructor
  · calc (1 / 4 : ℝ) = (2 * Real.pi / C.D₀) * (C.D₀ / (8 * Real.pi)) := by
          field_simp [Real.pi_ne_zero, C.D₀_pos.ne']; ring
      _ ≤ (2 * Real.pi / C.D₀) * (((C.qLo + q.1 : ℕ) : ℝ) - C.θShift j b) :=
          mul_le_mul_of_nonneg_left hlo_arg hfac.le
  · calc (2 * Real.pi / C.D₀) * (((C.qLo + q.1 : ℕ) : ℝ) - C.θShift j b)
        ≤ (2 * Real.pi / C.D₀) * (3 * C.D₀ / (8 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hhi_arg hfac.le
      _ = 3 / 4 := by field_simp [Real.pi_ne_zero, C.D₀_pos.ne']; ring

/-- Raw cube center associated with an address in `C.Idx`. -/
@[expose] def rawCenter (C : ShiftedCombScale) (idx : Idx C) : EuclideanSpace ℝ (Fin C.n) :=
  WithLp.toLp 2 fun i : Fin C.n ↦
    match (shiftedCombSplitEquiv C.hmn).symm i with
    | Sum.inl l => C.cmCoord (idx.1 l).1 (idx.1 l).2
    | Sum.inr (Sum.inl ()) => C.c1Coord idx.2.1.1 idx.2.1.2
    | Sum.inr (Sum.inr j) => C.cComb j (C.qLo + (idx.2.2.1 j).1) idx.2.2.2

/-- Coordinate value of `C.rawCenter idx` on a translation coordinate `l`. -/
theorem rawCenter_inl (C : ShiftedCombScale) (idx : Idx C) (l : Fin C.m) :
    C.rawCenter idx (shiftedCombSplitEquiv C.hmn (Sum.inl l)) =
      C.cmCoord (idx.1 l).1 (idx.1 l).2 := by simp [rawCenter]

/-- Coordinate value of `C.rawCenter idx` on the longitudinal coordinate. -/
theorem rawCenter_long (C : ShiftedCombScale) (idx : Idx C) :
    C.rawCenter idx (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl ()))) =
      C.c1Coord idx.2.1.1 idx.2.1.2 := by simp [rawCenter]

/-- Coordinate value of `C.rawCenter idx` on a transverse comb coordinate `j`. -/
theorem rawCenter_comb (C : ShiftedCombScale) (idx : Idx C) (j : Fin (C.d - 1)) :
    C.rawCenter idx (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inr j))) =
      C.cComb j (C.qLo + (idx.2.2.1 j).1) idx.2.2.2 := by simp [rawCenter]

/-- Upper bound `(q.1 : ℝ) * (4 * C.ρR) ≤ C.wm` on fine translation offsets. -/
theorem q_mul_four_ρ_le_wm (C : ShiftedCombScale) (q : Fin C.qm) :
    (q.1 : ℝ) * (4 * C.ρR) ≤ C.wm := by
  have hq : (q.1 : ℝ) ≤ (C.qm : ℝ) := by exact_mod_cast q.2.le
  calc (q.1 : ℝ) * (4 * C.ρR) ≤ (C.qm : ℝ) * (4 * C.ρR) :=
        mul_le_mul_of_nonneg_right hq (by linarith [C.ρ_R_pos])
    _ ≤ (C.wm / (4 * C.ρR)) * (4 * C.ρR) :=
        mul_le_mul_of_nonneg_right C.Q_m_bounds.2 (by linarith [C.ρ_R_pos])
    _ = C.wm := div_mul_cancel₀ _ (by linarith [C.ρ_R_pos])

/-- Upper bound `(q.1 : ℝ) * (4 * C.ρR) ≤ C.w₁` on fine longitudinal offsets. -/
theorem q_mul_four_ρ_le_w₁ (C : ShiftedCombScale) (q : Fin C.Q₁) :
    (q.1 : ℝ) * (4 * C.ρR) ≤ C.w₁ := by
  have hq : (q.1 : ℝ) ≤ (C.Q₁ : ℝ) := by exact_mod_cast q.2.le
  calc (q.1 : ℝ) * (4 * C.ρR) ≤ (C.Q₁ : ℝ) * (4 * C.ρR) :=
        mul_le_mul_of_nonneg_right hq (by linarith [C.ρ_R_pos])
    _ ≤ (C.w₁ / (4 * C.ρR)) * (4 * C.ρR) :=
        mul_le_mul_of_nonneg_right C.Q₁_bounds.2 (by linarith [C.ρ_R_pos])
    _ = C.w₁ := div_mul_cancel₀ _ (by linarith [C.ρ_R_pos])

/-- Coarse translation separation `(2 * C.pm)⁻¹ ≤ |C.ym a₁ - C.ym a₂|` for distinct indices. -/
theorem y_m_sep (C : ShiftedCombScale) {a₁ a₂ : Fin C.pm} (ha : a₁ ≠ a₂) :
    1 / (2 * (C.pm : ℝ)) ≤ |C.ym a₁ - C.ym a₂| := by
  have h2Pm : (0 : ℝ) < 2 * (C.pm : ℝ) := by
    have : (0 : ℝ) < (C.pm : ℝ) := Nat.cast_pos.mpr C.P_m_pos
    positivity
  have h1 : (1 : ℝ) ≤ |(a₁.1 : ℝ) - (a₂.1 : ℝ)| := by
    have : (a₁.1 : ℤ) ≠ (a₂.1 : ℤ) := fun h ↦ ha (Fin.ext (by exact_mod_cast h))
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr this)
  dsimp [ym]
  rw [show 1 / 4 + (a₁.1 : ℝ) / (2 * (C.pm : ℝ)) -
      (1 / 4 + (a₂.1 : ℝ) / (2 * (C.pm : ℝ))) =
      ((a₁.1 : ℝ) - (a₂.1 : ℝ)) / (2 * (C.pm : ℝ)) by ring,
    abs_div, abs_of_pos h2Pm]
  exact div_le_div_of_nonneg_right h1 h2Pm.le

/-- Coarse longitudinal block separation `C.H₁ ≤ |C.x1Center p₁' - C.x1Center p₂'|`. -/
theorem x₁_center_sep (C : ShiftedCombScale) {p₁' p₂' : Fin C.P₁} (hp : p₁' ≠ p₂') :
    C.H₁ ≤ |C.x1Center p₁' - C.x1Center p₂'| := by
  have h1 : (1 : ℝ) ≤ |(p₁'.1 : ℝ) - (p₂'.1 : ℝ)| := by
    have : (p₁'.1 : ℤ) ≠ (p₂'.1 : ℤ) := fun h ↦ hp (Fin.ext (by exact_mod_cast h))
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr this)
  dsimp [x1Center]; push_cast
  rw [show ((C.pMin : ℝ) + (p₁'.1 : ℝ)) * C.H₁ -
      ((C.pMin : ℝ) + (p₂'.1 : ℝ)) * C.H₁ =
      ((p₁'.1 : ℝ) - (p₂'.1 : ℝ)) * C.H₁ by ring, abs_mul, abs_of_pos C.H₁_pos]
  exact le_mul_of_one_le_left C.H₁_pos.le h1

/-- Multi-index comb separation: distinct pairs `(q₁, b₁) ≠ (q₂, b₂)` differ in at least one
transverse comb coordinate by at least $2\pi / (S D_0)$. -/
theorem c_comb_sep (C : ShiftedCombScale)
    {q₁ q₂ : Fin (C.d - 1) → Fin C.qComb} {b₁ b₂ : Fin (C.d - 1) → Fin C.S}
    (hne : (q₁, b₁) ≠ (q₂, b₂)) :
    ∃ j : Fin (C.d - 1),
      2 * Real.pi / ((C.S : ℝ) * C.D₀) ≤
        |C.cComb j (C.qLo + (q₁ j).1) b₁ - C.cComb j (C.qLo + (q₂ j).1) b₂| := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < C.d - 1,
      q₁ ⟨k, hk⟩ ≠ q₂ ⟨k, hk⟩ ∨ b₁ ⟨k, hk⟩ ≠ b₂ ⟨k, hk⟩ := by
    by_contra hall; push Not at hall
    exact hne (Prod.ext (funext fun j ↦ (hall j.1 j.2).1) (funext fun j ↦ (hall j.1 j.2).2))
  let k₀ : ℕ := Nat.find hex
  obtain ⟨hk₀, hdiff⟩ := Nat.find_spec hex
  let j₀ : Fin (C.d - 1) := ⟨k₀, hk₀⟩
  have hprev : ∀ r : ℕ, (hr : r < k₀) → b₁ ⟨r, by omega⟩ = b₂ ⟨r, by omega⟩ := fun r hr ↦ by
    have hnot := Nat.find_min hex hr; push Not at hnot
    exact (hnot (by omega)).2
  let c_pre : ℝ := ∑ r : Fin j₀.1, ((b₁ ⟨r.1, by omega⟩).1 : ℝ) / (C.S : ℝ) ^ (j₀.1 + 1 - r.1)
  have hθ₁ : C.θShift j₀ b₁ = c_pre + ((b₁ j₀).1 : ℝ) / (C.S : ℝ) := by
    dsimp [θShift, c_pre]; rw [Fin.sum_univ_castSucc]; simp [j₀]
  have hθ₂ : C.θShift j₀ b₂ = c_pre + ((b₂ j₀).1 : ℝ) / (C.S : ℝ) := by
    dsimp [θShift, c_pre]; rw [Fin.sum_univ_castSucc]
    have hpre_eq :
        ∑ r : Fin j₀.1, ((b₂ ⟨r.1, by omega⟩).1 : ℝ) / (C.S : ℝ) ^ (j₀.1 + 1 - r.1) =
        ∑ r : Fin j₀.1, ((b₁ ⟨r.1, by omega⟩).1 : ℝ) / (C.S : ℝ) ^ (j₀.1 + 1 - r.1) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_; simp [hprev r.1 r.2]
    simp [j₀, hpre_eq]
  have hne_pair : (q₁ j₀, b₁ j₀) ≠ (q₂ j₀, b₂ j₀) := fun h ↦ by
    rcases hdiff with hq | hb
    · exact hq (congrArg Prod.fst h)
    · exact hb (congrArg Prod.snd h)
  refine ⟨j₀, ?_⟩
  have hshift :
      C.cComb j₀ (C.qLo + (q₁ j₀).1) b₁ - C.cComb j₀ (C.qLo + (q₂ j₀).1) b₂ =
      (2 * Real.pi / C.D₀) * (((q₁ j₀).1 : ℝ) - (c_pre + ((b₁ j₀).1 : ℝ) / (C.S : ℝ))) -
        (2 * Real.pi / C.D₀) * (((q₂ j₀).1 : ℝ) - (c_pre + ((b₂ j₀).1 : ℝ) / (C.S : ℝ))) := by
    dsimp [cComb]; rw [hθ₁, hθ₂]; push_cast; ring
  rw [hshift]
  exact comb_digit_sep C.S_pos C.D₀_pos hne_pair

/-- Separated single-scale cube family in $[0, 1]^n$ associated with `C : ShiftedCombScale`. -/
@[expose] def cubeFamily (C : ShiftedCombScale) : SingleScaleCubeFamily C.n where
  card := Fintype.card (Idx C)
  card_pos := by
    have _ : Nonempty (Fin C.pm) := ⟨⟨0, C.P_m_pos⟩⟩
    have _ : Nonempty (Fin C.qm) := ⟨⟨0, C.Q_m_pos⟩⟩
    have _ : Nonempty (Fin C.P₁) := ⟨⟨0, C.P₁_pos⟩⟩
    have _ : Nonempty (Fin C.Q₁) := ⟨⟨0, C.Q₁_pos⟩⟩
    have _ : Nonempty (Fin C.qComb) := ⟨⟨0, C.Q_comb_pos⟩⟩
    have _ : Nonempty (Fin C.S) := ⟨⟨0, C.S_pos⟩⟩
    exact Fintype.card_pos
  center i := C.rawCenter ((Fintype.equivFin (Idx C)).symm i)
  radius := C.ρR
  radius_pos := C.ρ_R_pos
  radius_le := C.ρ_R_le_eighth
  subset_unit j x hx i := by
    have hxi := abs_le.mp (mem_closedInfCube_iff.mp hx i)
    have hcenter_bd : 1 / 4 ≤ C.rawCenter ((Fintype.equivFin (Idx C)).symm j) i ∧
        C.rawCenter ((Fintype.equivFin (Idx C)).symm j) i ≤ 7 / 8 := by
      set idx := (Fintype.equivFin (Idx C)).symm j
      dsimp [rawCenter]
      cases h : (shiftedCombSplitEquiv C.hmn).symm i with
      | inl l =>
        dsimp [cmCoord, ym]
        have hPm_p : (0 : ℝ) < (C.pm : ℝ) := Nat.cast_pos.mpr C.P_m_pos
        have ha_hi : ((idx.1 l).1.1 : ℝ) ≤ (C.pm : ℝ) := by exact_mod_cast (idx.1 l).1.2.le
        have hdiv : ((idx.1 l).1.1 : ℝ) / (2 * (C.pm : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
        have hnn1 : 0 ≤ ((idx.1 l).1.1 : ℝ) / (2 * (C.pm : ℝ)) := by positivity
        have hnn2 : 0 ≤ ((idx.1 l).2.1 : ℝ) * (4 * C.ρR) :=
          mul_nonneg (Nat.cast_nonneg _) (by linarith [C.ρ_R_pos])
        exact ⟨by linarith, by linarith [C.q_mul_four_ρ_le_wm (idx.1 l).2, C.w_m_le_eighth]⟩
      | inr u =>
        cases u with
        | inl u' =>
          cases u'
          dsimp [c1Coord]
          have hnn : 0 ≤ (idx.2.1.2.1 : ℝ) * (4 * C.ρR) :=
            mul_nonneg (Nat.cast_nonneg _) (by linarith [C.ρ_R_pos])
          exact ⟨by linarith [(C.x₁_center_bounds idx.2.1.1).1],
            by linarith [(C.x₁_center_bounds idx.2.1.1).2, C.q_mul_four_ρ_le_w₁ idx.2.1.2,
              C.w₁_le_quarter]⟩
        | inr j' =>
          have hc := C.c_comb_bounds j' (idx.2.2.1 j') idx.2.2.2
          exact ⟨hc.1, by linarith [hc.2]⟩
    exact ⟨by linarith [C.ρ_R_le_eighth], by linarith [C.ρ_R_le_eighth]⟩
  separated i₁ i₂ hne := by
    have hidx :
        (Fintype.equivFin (Idx C)).symm i₁ ≠ (Fintype.equivFin (Idx C)).symm i₂ :=
      fun h ↦ hne ((Fintype.equivFin (Idx C)).symm.injective h)
    set idx₁ := (Fintype.equivFin (Idx C)).symm i₁
    set idx₂ := (Fintype.equivFin (Idx C)).symm i₂
    by_cases h1 : idx₁.1 ≠ idx₂.1
    · have hex : ∃ l : Fin C.m, idx₁.1 l ≠ idx₂.1 l := by
        by_contra h; push Not at h; exact h1 (funext h)
      rcases hex with ⟨l, hl⟩
      refine ⟨shiftedCombSplitEquiv C.hmn (Sum.inl l), ?_⟩
      rw [C.rawCenter_inl, C.rawCenter_inl]
      have h4ρ : 4 * C.ρR ≤ C.wm := by
        have h1' : (1 : ℝ) ≤ (C.qm : ℝ) := Nat.one_le_cast.mpr C.Q_m_pos
        exact (one_le_div (by linarith [C.ρ_R_pos])).mp (h1'.trans C.Q_m_bounds.2)
      refine two_scale_sep C.ym C.ρ_R_pos h4ρ (fun a₁ a₂ ha ↦ ?_) C.q_mul_four_ρ_le_wm hl
      have hPm_p : (0 : ℝ) < (C.pm : ℝ) := Nat.cast_pos.mpr C.P_m_pos
      have hwm : 4 * C.wm ≤ 1 / (2 * (C.pm : ℝ)) := by
        have : C.wm ≤ 1 / (8 * (C.pm : ℝ)) := min_le_left _ _
        calc 4 * C.wm ≤ 4 * (1 / (8 * (C.pm : ℝ))) := by linarith
          _ = 1 / (2 * (C.pm : ℝ)) := by field_simp [hPm_p.ne']; ring
      exact hwm.trans (C.y_m_sep ha)
    · push Not at h1
      by_cases h2 : idx₁.2.1 ≠ idx₂.2.1
      · refine ⟨shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl ())), ?_⟩
        rw [C.rawCenter_long, C.rawCenter_long]
        have h4ρ : 4 * C.ρR ≤ C.w₁ := by
          have h1' : (1 : ℝ) ≤ (C.Q₁ : ℝ) := Nat.one_le_cast.mpr C.Q₁_pos
          exact (one_le_div (by linarith [C.ρ_R_pos])).mp (h1'.trans C.Q₁_bounds.2)
        exact two_scale_sep C.x1Center C.ρ_R_pos h4ρ
          (fun p₁' p₂' hp ↦ C.H₁_bounds.1.trans (C.x₁_center_sep hp))
          C.q_mul_four_ρ_le_w₁ h2
      · push Not at h2
        have h3 : idx₁.2.2 ≠ idx₂.2.2 := fun h ↦ hidx (Prod.ext h1 (Prod.ext h2 h))
        rcases C.c_comb_sep h3 with ⟨j, hj⟩
        refine ⟨shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inr j)), ?_⟩
        rw [C.rawCenter_comb, C.rawCenter_comb]
        have hsep_ge : 3 * C.ρR ≤ 2 * Real.pi / ((C.S : ℝ) * C.D₀) := by
          have hSp : (0 : ℝ) < (C.S : ℝ) := Nat.cast_pos.mpr C.S_pos
          have hSM : (C.S : ℝ) ≤ (C.M : ℝ) := by exact_mod_cast C.S_le_M
          have hMD : (0 : ℝ) < (C.M : ℝ) * C.D₀ := mul_pos (Nat.cast_pos.mpr C.M_pos) C.D₀_pos
          have h256 : 0 < 256 * (C.M : ℝ) * C.D₀ := by linarith
          dsimp [ρR]
          rw [mul_one_div, div_le_div_iff₀ h256 (mul_pos hSp C.D₀_pos)]
          nlinarith [Real.pi_gt_three, C.D₀_pos]
        exact hsep_ge.trans hj

/-- Definitional unfolding lemma for `ShiftedCombScale.d`. -/
theorem d_def (C : ShiftedCombScale) : C.d = C.n - C.m := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.u`. -/
theorem u_def (C : ShiftedCombScale) : C.u = if C.m = 0 then 0 else C.cm / (C.m : ℝ) := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.p₁`. -/
theorem p₁_def (C : ShiftedCombScale) :
    C.p₁ = min (2 * C.ρ - 1 - ((C.d - 1 : ℕ) : ℝ) * C.κ) (1 / 2) := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.D₀`. -/
theorem D₀_def (C : ShiftedCombScale) : C.D₀ = C.R ^ C.ρ := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.S`. -/
theorem S_def (C : ShiftedCombScale) : C.S = if C.κ = 0 then 1 else Nat.floor (C.R ^ C.κ) := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.L_m`. -/
theorem L_m_def (C : ShiftedCombScale) : C.lm = (1 / 64 : ℝ) * C.R ^ (1 / 2 : ℝ) := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.L₁`. -/
theorem L₁_def (C : ShiftedCombScale) : C.L₁ = (1 / 64 : ℝ) * C.R ^ (1 / 2 : ℝ) := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.δ_tooth`. -/
theorem δ_tooth_def (C : ShiftedCombScale) : C.δTooth = 1 / (512 * (C.n : ℝ)) := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.R_shift`. -/
theorem R_shift_def (C : ShiftedCombScale) (j : Fin (C.d - 1)) :
    C.rShift j = (C.D₀ / 2) / (C.S : ℝ) ^ (j.1 + 1) := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.ρ_R`. -/
theorem ρ_R_def (C : ShiftedCombScale) : C.ρR = 1 / (256 * (C.M : ℝ) * C.D₀) := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.c_m_coord`. -/
theorem c_m_coord_def (C : ShiftedCombScale) (a : Fin C.pm) (q : Fin C.qm) :
    C.cmCoord a q = C.ym a + (q.1 : ℝ) * (4 * C.ρR) := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.Δt`. -/
theorem Δt_def (C : ShiftedCombScale) : C.Δt = 2 * Real.pi / C.D₀ ^ 2 := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.Δt_blk`. -/
theorem Δt_blk_def (C : ShiftedCombScale) : C.ΔtBlk = (C.S : ℝ) ^ (C.d - 1) * C.Δt := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.h₁`. -/
theorem h₁_def (C : ShiftedCombScale) : C.h₁ = 2 * C.R * C.ΔtBlk := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.w₁`. -/
theorem w₁_def (C : ShiftedCombScale) : C.w₁ = 1 / (32 * C.L₁) := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.H₁`. -/
theorem H₁_def (C : ShiftedCombScale) : C.H₁ = (C.step₁ : ℝ) * C.h₁ := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.x₁_center`. -/
theorem x₁_center_def (C : ShiftedCombScale) (p : Fin C.P₁) :
    C.x1Center p = ((C.pMin + p.1 : ℕ) : ℝ) * C.H₁ := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.c₁_coord`. -/
theorem c₁_coord_def (C : ShiftedCombScale) (p : Fin C.P₁) (q : Fin C.Q₁) :
    C.c1Coord p q = C.x1Center p + (q.1 : ℝ) * (4 * C.ρR) := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.θ_shift`. -/
theorem θ_shift_def (C : ShiftedCombScale) (j : Fin (C.d - 1)) (b : Fin (C.d - 1) → Fin C.S) :
    C.θShift j b =
      ∑ r : Fin (j.1 + 1), ((b ⟨r.1, by omega⟩).1 : ℝ) / (C.S : ℝ) ^ (j.1 + 1 - r.1) := rfl

/-- Definitional unfolding lemma for `ShiftedCombScale.c_comb`. -/
theorem c_comb_def (C : ShiftedCombScale) (j : Fin (C.d - 1)) (q : ℕ)
    (b : Fin (C.d - 1) → Fin C.S) :
    C.cComb j q b = (2 * Real.pi / C.D₀) * ((q : ℝ) - C.θShift j b) := rfl

/-- Radius of `C.cubeFamily`. -/
@[simp] theorem cubeFamily_radius (C : ShiftedCombScale) : C.cubeFamily.radius = C.ρR := rfl

/-- Center of `C.cubeFamily`. -/
@[simp] theorem cubeFamily_center (C : ShiftedCombScale) (i : Fin C.cubeFamily.card) :
    C.cubeFamily.center i = C.rawCenter ((Fintype.equivFin (Idx C)).symm i) := rfl

/-- Cardinality formula for `C.cubeFamily`. -/
theorem cubeFamily_card_real (C : ShiftedCombScale) :
    (C.cubeFamily.card : ℝ) =
      ((C.pm : ℝ) * (C.qm : ℝ)) ^ C.m * ((C.P₁ : ℝ) * (C.Q₁ : ℝ)) *
        ((C.qComb : ℝ) * (C.S : ℝ)) ^ (C.d - 1) := by
  dsimp [cubeFamily, Idx]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  ring

end ShiftedCombScale

end

end

end PaperLib.DispersiveDivergence
