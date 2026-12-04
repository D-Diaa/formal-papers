module

public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter

/-!
# Three-Argument Minmod and MC-$\theta$ Slope Limiters

Reusable three-argument minmod and monotonized-central (MC-$\theta$) slope limiter infrastructure
for unstaggered central finite-volume schemes directly on `ℝ`, `ℤ → ℝ`, and `ℤ → ℤ → (ι → ℝ)`:

1. **Three-argument minmod limiter** (`\label{def:uc-lim-minmod-three}`): `minmodThree`, equivalence
   with nested two-argument `minmod` (`minmodThree_eq_minmod_minmod`), idempotence, zero
   absorption, argument-swap symmetries, oddness, positive homogeneity and division scaling,
   contraction bounds (`abs_minmodThree_le_min`, `abs_minmodThree_le_left`,
   `abs_minmodThree_le_mid`, `abs_minmodThree_le_right`), sign preservation, and opposite-sign
   clipping.
2. **MC-$\theta$ difference and slope limiters** (`\label{prop:uc-lim-mc-theta-properties}`): 1D
   limited difference `mcThetaDiff`, cell slope `mcThetaSlope`, and 2D componentwise directional
   differences `mcThetaDiffX` and `mcThetaDiffY` on `ℤ → ℤ → (ι → ℝ)`, with zero and constant
   annihilation, exactness on affine states for `1 ≤ θ` (`mcThetaDiff_affine`,
   `mcThetaSlope_affine`), extremum clipping (`mcThetaDiff_eq_zero_of_extremum`), central and
   `θ`-scaled one-sided contraction bounds (`abs_mcThetaDiff_le_central`,
   `abs_mcThetaDiff_le_theta_diff`), oddness, positive scaling, shift invariance
   (`mcThetaDiff_add_const`), and directional symmetry/scaling in 2D.

## Main declarations

- `PaperLib.NumericalAnalysis.FiniteVolume`: `minmodThree`, `minmodThree_def`,
  `minmodThree_eq_minmod_minmod`, `minmodThree_self`, `minmodThree_zero_left`,
  `minmodThree_zero_mid`, `minmodThree_zero_right`, `minmodThree_comm_left_mid`,
  `minmodThree_comm_mid_right`, `minmodThree_comm_left_right`, `minmodThree_neg`,
  `minmodThree_mul_of_nonneg`, `minmodThree_div_of_pos`, `abs_minmodThree_le_min`,
  `abs_minmodThree_le_left`, `abs_minmodThree_le_mid`, `abs_minmodThree_le_right`,
  `minmodThree_nonneg_of_nonneg`, `minmodThree_nonpos_of_nonpos`,
  `minmodThree_eq_zero_of_mul_nonpos_left_mid`, `minmodThree_eq_zero_of_mul_nonpos_mid_right`,
  `minmodThree_eq_zero_of_mul_nonpos_left_right`, `mcThetaDiff`, `mcThetaDiff_def`,
  `mcThetaDiff_zero`, `mcThetaDiff_const`, `mcThetaDiff_affine`,
  `mcThetaDiff_eq_zero_of_extremum`, `abs_mcThetaDiff_le_central`,
  `abs_mcThetaDiff_le_theta_diff`, `mcThetaDiff_neg`, `mcThetaDiff_mul_of_nonneg`,
  `mcThetaDiff_add_const`, `mcThetaSlope`, `mcThetaSlope_def`, `mcThetaSlope_zero`,
  `mcThetaSlope_const`, `mcThetaSlope_affine`, `mcThetaSlope_eq_zero_of_extremum`,
  `mcThetaSlope_neg`, `mcThetaSlope_mul_of_nonneg`, `mcThetaSlope_add_const`, `mcThetaDiffX`,
  `mcThetaDiffX_def`, `mcThetaDiffY`, `mcThetaDiffY_def`, `mcThetaDiffX_zero`,
  `mcThetaDiffY_zero`, `mcThetaDiffX_const`, `mcThetaDiffY_const`, `mcThetaDiffX_neg`,
  `mcThetaDiffY_neg`, `mcThetaDiffX_smul_of_nonneg`, `mcThetaDiffY_smul_of_nonneg`,
  `mcThetaDiffX_add_const`, `mcThetaDiffY_add_const`.

## References

* B. Van Leer, *Towards the ultimate conservative difference scheme. IV. A new approach to
  numerical convection*, J. Comput. Phys. (1977), DOI `10.1016/0021-9991(77)90095-x`.
* H. Nessyahu and E. Tadmor, *Non-oscillatory central differencing for hyperbolic conservation
  laws*, J. Comput. Phys. (1990), DOI `10.1016/0021-9991(90)90260-8`.
* G.-S. Jiang and E. Tadmor, *Nonoscillatory Central Schemes for Multidimensional Hyperbolic
  Conservation Laws*, SIAM J. Sci. Comput. (1998), DOI `10.1137/s106482759631041x`.
* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002, DOI `10.1017/cbo9780511791253`.
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations:
  Steady-State and Time-Dependent Problems*, SIAM, 2007, DOI `10.1137/1.9780898717839`.
-/

public section

noncomputable section

namespace PaperLib.NumericalAnalysis.FiniteVolume

open _root_.NumericalAnalysis.FiniteVolume

section MinmodThree

/-- Three-argument `minmod` slope limiter: returns the argument of smallest magnitude when all
three inputs share strict sign, and $0$ otherwise. -/
def minmodThree (a b c : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
  else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c)
  else 0

theorem minmodThree_def (a b c : ℝ) :
    minmodThree a b c =
      if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
      else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c)
      else 0 := by rfl

/-- Reduction of three-argument `minmodThree` to nested two-argument `minmod`. -/
theorem minmodThree_eq_minmod_minmod (a b c : ℝ) :
    minmodThree a b c = minmod a (minmod b c) := by
  rw [minmodThree_def, minmod_def, minmod_def]
  split_ifs <;> grind

@[simp, grind =]
theorem minmodThree_self (a : ℝ) : minmodThree a a a = a := by
  rw [minmodThree_eq_minmod_minmod, minmod_self, minmod_self]

@[simp, grind =]
theorem minmodThree_zero_left (b c : ℝ) : minmodThree 0 b c = 0 := by
  rw [minmodThree_eq_minmod_minmod, minmod_zero_left]

@[simp, grind =]
theorem minmodThree_zero_mid (a c : ℝ) : minmodThree a 0 c = 0 := by
  rw [minmodThree_eq_minmod_minmod, minmod_zero_left, minmod_zero_right]

@[simp, grind =]
theorem minmodThree_zero_right (a b : ℝ) : minmodThree a b 0 = 0 := by
  rw [minmodThree_eq_minmod_minmod, minmod_zero_right, minmod_zero_right]

/-- Symmetry of `minmodThree` in its first two arguments. -/
theorem minmodThree_comm_left_mid (a b c : ℝ) :
    minmodThree a b c = minmodThree b a c := by
  rw [minmodThree_def, minmodThree_def]
  split_ifs <;> first
    | exact min_left_comm a b c | exact max_left_comm a b c | rfl | tauto

/-- Symmetry of `minmodThree` in its last two arguments. -/
theorem minmodThree_comm_mid_right (a b c : ℝ) :
    minmodThree a b c = minmodThree a c b := by
  rw [minmodThree_eq_minmod_minmod, minmod_comm b c, ← minmodThree_eq_minmod_minmod]

/-- Symmetry of `minmodThree` in its outer arguments. -/
theorem minmodThree_comm_left_right (a b c : ℝ) :
    minmodThree a b c = minmodThree c b a := by
  rw [minmodThree_comm_mid_right, minmodThree_comm_left_mid, minmodThree_comm_mid_right]

/-- Oddness: $\mathrm{minmod}(-a, -b, -c) = -\mathrm{minmod}(a, b, c)$. -/
theorem minmodThree_neg (a b c : ℝ) :
    minmodThree (-a) (-b) (-c) = -minmodThree a b c := by
  rw [minmodThree_eq_minmod_minmod, minmod_neg, minmod_neg, ← minmodThree_eq_minmod_minmod]

/-- Positive homogeneity: $\mathrm{minmod}(k a, k b, k c) = k\,\mathrm{minmod}(a, b, c)$ for
$k \ge 0$. -/
theorem minmodThree_mul_of_nonneg {k : ℝ} (hk : 0 ≤ k) (a b c : ℝ) :
    minmodThree (k * a) (k * b) (k * c) = k * minmodThree a b c := by
  rw [minmodThree_eq_minmod_minmod, minmod_mul_of_nonneg hk, minmod_mul_of_nonneg hk,
    ← minmodThree_eq_minmod_minmod]

/-- Positive division scaling: $\mathrm{minmod}(a / k, b / k, c / k) = \mathrm{minmod}(a, b, c) / k$
for $k > 0$. -/
theorem minmodThree_div_of_pos {k : ℝ} (hk : 0 < k) (a b c : ℝ) :
    minmodThree (a / k) (b / k) (c / k) = minmodThree a b c / k := by
  rw [minmodThree_eq_minmod_minmod, minmod_div_of_pos hk, minmod_div_of_pos hk,
    ← minmodThree_eq_minmod_minmod]

/-- Contraction bound: $|\mathrm{minmod}(a, b, c)| \le \min(|a|, \min(|b|, |c|))$. -/
theorem abs_minmodThree_le_min (a b c : ℝ) :
    |minmodThree a b c| ≤ min |a| (min |b| |c|) := by
  rw [minmodThree_eq_minmod_minmod]
  exact (abs_minmod_le_min a (minmod b c)).trans (min_le_min_left |a| (abs_minmod_le_min b c))

/-- Left contraction bound: $|\mathrm{minmod}(a, b, c)| \le |a|$. -/
theorem abs_minmodThree_le_left (a b c : ℝ) : |minmodThree a b c| ≤ |a| :=
  (abs_minmodThree_le_min a b c).trans (min_le_left _ _)

/-- Middle contraction bound: $|\mathrm{minmod}(a, b, c)| \le |b|$. -/
theorem abs_minmodThree_le_mid (a b c : ℝ) : |minmodThree a b c| ≤ |b| :=
  (abs_minmodThree_le_min a b c).trans ((min_le_right _ _).trans (min_le_left _ _))

/-- Right contraction bound: $|\mathrm{minmod}(a, b, c)| \le |c|$. -/
theorem abs_minmodThree_le_right (a b c : ℝ) : |minmodThree a b c| ≤ |c| :=
  (abs_minmodThree_le_min a b c).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- Sign preservation (nonnegative): $0 \le a \implies 0 \le \mathrm{minmod}(a, b, c)$. -/
theorem minmodThree_nonneg_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) :
    0 ≤ minmodThree a b c := by
  rw [minmodThree_eq_minmod_minmod]
  exact minmod_nonneg_of_nonneg ha

/-- Sign preservation (nonpositive): $a \le 0 \implies \mathrm{minmod}(a, b, c) \le 0$. -/
theorem minmodThree_nonpos_of_nonpos {a b c : ℝ} (ha : a ≤ 0) :
    minmodThree a b c ≤ 0 := by
  rw [minmodThree_eq_minmod_minmod]
  exact minmod_nonpos_of_nonpos ha

/-- Vanishing on opposite-sign or zero middle and right inputs: $b c \le 0 \implies
\mathrm{minmod}(a, b, c) = 0$. -/
theorem minmodThree_eq_zero_of_mul_nonpos_mid_right {a b c : ℝ} (h : b * c ≤ 0) :
    minmodThree a b c = 0 := by
  rw [minmodThree_eq_minmod_minmod, minmod_eq_zero_of_mul_nonpos h, minmod_zero_right]

/-- Vanishing on opposite-sign or zero left and middle inputs: $a b \le 0 \implies
\mathrm{minmod}(a, b, c) = 0$. -/
theorem minmodThree_eq_zero_of_mul_nonpos_left_mid {a b c : ℝ} (h : a * b ≤ 0) :
    minmodThree a b c = 0 := by
  rw [minmodThree_comm_mid_right, minmodThree_comm_left_mid]
  exact minmodThree_eq_zero_of_mul_nonpos_mid_right (mul_comm a b ▸ h)

/-- Vanishing on opposite-sign or zero outer inputs: $a c \le 0 \implies
\mathrm{minmod}(a, b, c) = 0$. -/
theorem minmodThree_eq_zero_of_mul_nonpos_left_right {a b c : ℝ} (h : a * c ≤ 0) :
    minmodThree a b c = 0 := by
  rw [minmodThree_comm_left_mid]
  exact minmodThree_eq_zero_of_mul_nonpos_mid_right h

end MinmodThree

section MCThetaLimiter

/-- 1D MC-$\theta$ limited difference at cell index $i$:
$\mathrm{minmod}(\theta(u_i - u_{i-1}), (u_{i+1} - u_{i-1}) / 2, \theta(u_{i+1} - u_i))$. -/
def mcThetaDiff (θ : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  minmodThree (θ * (u i - u (i - 1))) ((u (i + 1) - u (i - 1)) / 2) (θ * (u (i + 1) - u i))

theorem mcThetaDiff_def (θ : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    mcThetaDiff θ u i =
      minmodThree (θ * (u i - u (i - 1))) ((u (i + 1) - u (i - 1)) / 2)
        (θ * (u (i + 1) - u i)) := by rfl

@[simp, grind =]
theorem mcThetaDiff_zero (θ : ℝ) (i : ℤ) : mcThetaDiff θ 0 i = 0 := by
  simp [mcThetaDiff_def]

@[simp]
theorem mcThetaDiff_const (θ c : ℝ) (i : ℤ) : mcThetaDiff θ (fun _ ↦ c) i = 0 := by
  simp [mcThetaDiff_def]

/-- Exactness of `mcThetaDiff` on affine states $k \mapsto a + k s$ whenever $1 \le \theta$. -/
theorem mcThetaDiff_affine {θ : ℝ} (hθ : 1 ≤ θ) (a s : ℝ) (i : ℤ) :
    mcThetaDiff θ (fun k ↦ a + (k : ℝ) * s) i = s := by
  have h1 : (a + (i : ℝ) * s) - (a + ((i - 1 : ℤ) : ℝ) * s) = s := by
    rw [Int.cast_sub, Int.cast_one]; ring
  have h2 : ((a + ((i + 1 : ℤ) : ℝ) * s) - (a + ((i - 1 : ℤ) : ℝ) * s)) / 2 = s := by
    rw [Int.cast_add, Int.cast_sub, Int.cast_one]; ring
  have h3 : (a + ((i + 1 : ℤ) : ℝ) * s) - (a + (i : ℝ) * s) = s := by
    rw [Int.cast_add, Int.cast_one]; ring
  rw [mcThetaDiff_def, h1, h2, h3, minmodThree_def]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hθs : θ * s ≤ s := by nlinarith
    have hlt1 : θ * s < 0 := mul_neg_of_pos_of_neg (by linarith) hs
    split_ifs with hp hn
    · linarith [hp.2.1]
    · rw [max_eq_left hθs, max_eq_right hθs]
    · exact absurd ⟨hlt1, hs, hlt1⟩ hn
  · simp
  · have hsθ : s ≤ θ * s := by nlinarith
    have hgt1 : 0 < θ * s := mul_pos (by linarith) hs
    split_ifs with hp hn
    · rw [min_eq_left hsθ, min_eq_right hsθ]
    · linarith [hn.2.1]
    · exact absurd ⟨hgt1, hs, hgt1⟩ hp

/-- Extremum clipping: `mcThetaDiff` vanishes whenever $(u_i - u_{i-1})(u_{i+1} - u_i) \le 0$. -/
theorem mcThetaDiff_eq_zero_of_extremum (θ : ℝ) {u : ℤ → ℝ} {i : ℤ}
    (hext : (u i - u (i - 1)) * (u (i + 1) - u i) ≤ 0) :
    mcThetaDiff θ u i = 0 := by
  rw [mcThetaDiff_def]
  apply minmodThree_eq_zero_of_mul_nonpos_left_right
  have hmul :
      (θ * (u i - u (i - 1))) * (θ * (u (i + 1) - u i)) =
        θ ^ 2 * ((u i - u (i - 1)) * (u (i + 1) - u i)) := by ring
  rw [hmul]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg θ) hext

/-- Central contraction bound:
$|\mathrm{mcThetaDiff}(\theta, u, i)| \le |(u_{i+1} - u_{i-1}) / 2|$. -/
theorem abs_mcThetaDiff_le_central (θ : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    |mcThetaDiff θ u i| ≤ |(u (i + 1) - u (i - 1)) / 2| := by
  rw [mcThetaDiff_def]
  exact abs_minmodThree_le_mid _ _ _

/-- One-sided contraction bound: $|\mathrm{mcThetaDiff}(\theta, u, i)| \le
|\theta| \min(|u_i - u_{i-1}|, |u_{i+1} - u_i|)$. -/
theorem abs_mcThetaDiff_le_theta_diff (θ : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    |mcThetaDiff θ u i| ≤ |θ| * min |u i - u (i - 1)| |u (i + 1) - u i| := by
  rw [mcThetaDiff_def, mul_min_of_nonneg _ _ (abs_nonneg θ), ← abs_mul, ← abs_mul]
  exact le_min (abs_minmodThree_le_left _ _ _) (abs_minmodThree_le_right _ _ _)

/-- Oddness of `mcThetaDiff`: negating the grid profile negates the limited difference. -/
theorem mcThetaDiff_neg (θ : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    mcThetaDiff θ (-u) i = -mcThetaDiff θ u i := by
  rw [mcThetaDiff_def, mcThetaDiff_def]
  simp only [Pi.neg_apply]
  have h1 : θ * (-u i - -u (i - 1)) = -(θ * (u i - u (i - 1))) := by ring
  have h2 : (-u (i + 1) - -u (i - 1)) / 2 = -((u (i + 1) - u (i - 1)) / 2) := by ring
  have h3 : θ * (-u (i + 1) - -u i) = -(θ * (u (i + 1) - u i)) := by ring
  rw [h1, h2, h3, minmodThree_neg]

/-- Positive homogeneity of `mcThetaDiff`: scaling by $c \ge 0$ scales the limited difference by
$c$. -/
theorem mcThetaDiff_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (θ : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    mcThetaDiff θ (fun k ↦ c * u k) i = c * mcThetaDiff θ u i := by
  rw [mcThetaDiff_def, mcThetaDiff_def]
  have h1 : θ * (c * u i - c * u (i - 1)) = c * (θ * (u i - u (i - 1))) := by ring
  have h2 : (c * u (i + 1) - c * u (i - 1)) / 2 = c * ((u (i + 1) - u (i - 1)) / 2) := by ring
  have h3 : θ * (c * u (i + 1) - c * u i) = c * (θ * (u (i + 1) - u i)) := by ring
  rw [h1, h2, h3, minmodThree_mul_of_nonneg hc]

/-- Shift invariance of `mcThetaDiff`: adding a constant $c$ leaves the limited difference
unchanged. -/
theorem mcThetaDiff_add_const (θ : ℝ) (u : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    mcThetaDiff θ (fun k ↦ u k + c) i = mcThetaDiff θ u i := by
  rw [mcThetaDiff_def, mcThetaDiff_def]
  simp only [add_sub_add_right_eq_sub]

/-- 1D MC-$\theta$ limited cell slope $\mathrm{mcThetaDiff}(\theta, u, i) / \Delta x$ on mesh
width `dx`. -/
def mcThetaSlope (θ dx : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  mcThetaDiff θ u i / dx

theorem mcThetaSlope_def (θ dx : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    mcThetaSlope θ dx u i = mcThetaDiff θ u i / dx := by rfl

@[simp, grind =]
theorem mcThetaSlope_zero (θ dx : ℝ) (i : ℤ) : mcThetaSlope θ dx 0 i = 0 := by
  simp [mcThetaSlope_def]

@[simp]
theorem mcThetaSlope_const (θ dx c : ℝ) (i : ℤ) :
    mcThetaSlope θ dx (fun _ ↦ c) i = 0 := by
  simp [mcThetaSlope_def]

/-- Exactness of `mcThetaSlope` on affine states $k \mapsto a + s (k\,\Delta x)$ whenever
$1 \le \theta$ and $\Delta x \ne 0$. -/
theorem mcThetaSlope_affine {θ dx : ℝ} (hθ : 1 ≤ θ) (hdx : dx ≠ 0) (a s : ℝ) (i : ℤ) :
    mcThetaSlope θ dx (fun k ↦ a + s * ((k : ℝ) * dx)) i = s := by
  have hfun :
      (fun k : ℤ ↦ a + s * ((k : ℝ) * dx)) = fun k : ℤ ↦ a + (k : ℝ) * (s * dx) := by
    funext k; ring
  rw [mcThetaSlope_def, hfun, mcThetaDiff_affine hθ, mul_div_cancel_right₀ _ hdx]

/-- Extremum clipping for `mcThetaSlope`: vanishes whenever
$(u_i - u_{i-1})(u_{i+1} - u_i) \le 0$. -/
theorem mcThetaSlope_eq_zero_of_extremum (θ dx : ℝ) {u : ℤ → ℝ} {i : ℤ}
    (hext : (u i - u (i - 1)) * (u (i + 1) - u i) ≤ 0) :
    mcThetaSlope θ dx u i = 0 := by
  rw [mcThetaSlope_def, mcThetaDiff_eq_zero_of_extremum θ hext, zero_div]

/-- Oddness of `mcThetaSlope`. -/
theorem mcThetaSlope_neg (θ dx : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    mcThetaSlope θ dx (-u) i = -mcThetaSlope θ dx u i := by
  rw [mcThetaSlope_def, mcThetaDiff_neg, neg_div, mcThetaSlope_def]

/-- Positive homogeneity of `mcThetaSlope` for $c \ge 0$. -/
theorem mcThetaSlope_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (θ dx : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    mcThetaSlope θ dx (fun k ↦ c * u k) i = c * mcThetaSlope θ dx u i := by
  rw [mcThetaSlope_def, mcThetaDiff_mul_of_nonneg hc, mul_div_assoc, mcThetaSlope_def]

/-- Shift invariance of `mcThetaSlope` under additive constants. -/
theorem mcThetaSlope_add_const (θ dx : ℝ) (u : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    mcThetaSlope θ dx (fun k ↦ u k + c) i = mcThetaSlope θ dx u i := by
  rw [mcThetaSlope_def, mcThetaDiff_add_const, mcThetaSlope_def]

section Directional2D

variable {ι : Type*}

/-- Componentwise $x$-direction MC-$\theta$ limited difference on a 2D Cartesian grid
`u : ℤ → ℤ → (ι → ℝ)`. -/
def mcThetaDiffX (θ : ℝ) (u : ℤ → ℤ → (ι → ℝ)) (i j : ℤ) : ι → ℝ :=
  fun k ↦ mcThetaDiff θ (fun p ↦ u p j k) i

/-- Componentwise $y$-direction MC-$\theta$ limited difference on a 2D Cartesian grid
`u : ℤ → ℤ → (ι → ℝ)`. -/
def mcThetaDiffY (θ : ℝ) (u : ℤ → ℤ → (ι → ℝ)) (i j : ℤ) : ι → ℝ :=
  fun k ↦ mcThetaDiff θ (fun q ↦ u i q k) j

theorem mcThetaDiffX_def (θ : ℝ) (u : ℤ → ℤ → (ι → ℝ)) (i j : ℤ) :
    mcThetaDiffX θ u i j = fun k ↦ mcThetaDiff θ (fun p ↦ u p j k) i := by rfl

theorem mcThetaDiffY_def (θ : ℝ) (u : ℤ → ℤ → (ι → ℝ)) (i j : ℤ) :
    mcThetaDiffY θ u i j = fun k ↦ mcThetaDiff θ (fun q ↦ u i q k) j := by rfl

@[simp, grind =]
theorem mcThetaDiffX_zero (θ : ℝ) (i j : ℤ) :
    mcThetaDiffX θ (0 : ℤ → ℤ → (ι → ℝ)) i j = 0 := by
  ext k; simp [mcThetaDiffX_def]

@[simp, grind =]
theorem mcThetaDiffY_zero (θ : ℝ) (i j : ℤ) :
    mcThetaDiffY θ (0 : ℤ → ℤ → (ι → ℝ)) i j = 0 := by
  ext k; simp [mcThetaDiffY_def]

@[simp]
theorem mcThetaDiffX_const (θ : ℝ) (c : ι → ℝ) (i j : ℤ) :
    mcThetaDiffX θ (fun _ _ ↦ c) i j = 0 := by
  ext k; simp [mcThetaDiffX_def]

@[simp]
theorem mcThetaDiffY_const (θ : ℝ) (c : ι → ℝ) (i j : ℤ) :
    mcThetaDiffY θ (fun _ _ ↦ c) i j = 0 := by
  ext k; simp [mcThetaDiffY_def]

/-- Oddness of `mcThetaDiffX`: negating the 2D state field negates the $x$-direction limited
difference. -/
theorem mcThetaDiffX_neg (θ : ℝ) (u : ℤ → ℤ → (ι → ℝ)) (i j : ℤ) :
    mcThetaDiffX θ (-u) i j = -mcThetaDiffX θ u i j := by
  ext k
  rw [mcThetaDiffX_def, Pi.neg_apply, mcThetaDiffX_def]
  exact mcThetaDiff_neg θ (fun p ↦ u p j k) i

/-- Oddness of `mcThetaDiffY`: negating the 2D state field negates the $y$-direction limited
difference. -/
theorem mcThetaDiffY_neg (θ : ℝ) (u : ℤ → ℤ → (ι → ℝ)) (i j : ℤ) :
    mcThetaDiffY θ (-u) i j = -mcThetaDiffY θ u i j := by
  ext k
  rw [mcThetaDiffY_def, Pi.neg_apply, mcThetaDiffY_def]
  exact mcThetaDiff_neg θ (fun q ↦ u i q k) j

/-- Positive homogeneity of `mcThetaDiffX` under nonnegative scalar multiplication. -/
theorem mcThetaDiffX_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (θ : ℝ)
    (u : ℤ → ℤ → (ι → ℝ)) (i j : ℤ) :
    mcThetaDiffX θ (c • u) i j = c • mcThetaDiffX θ u i j := by
  ext k
  simpa [mcThetaDiffX_def] using mcThetaDiff_mul_of_nonneg hc θ (fun p ↦ u p j k) i

/-- Positive homogeneity of `mcThetaDiffY` under nonnegative scalar multiplication. -/
theorem mcThetaDiffY_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (θ : ℝ)
    (u : ℤ → ℤ → (ι → ℝ)) (i j : ℤ) :
    mcThetaDiffY θ (c • u) i j = c • mcThetaDiffY θ u i j := by
  ext k
  simpa [mcThetaDiffY_def] using mcThetaDiff_mul_of_nonneg hc θ (fun q ↦ u i q k) j

/-- Shift invariance of `mcThetaDiffX` under adding a spatially constant vector $c : \iota \to
\mathbb{R}$. -/
theorem mcThetaDiffX_add_const (θ : ℝ) (u : ℤ → ℤ → (ι → ℝ)) (c : ι → ℝ) (i j : ℤ) :
    mcThetaDiffX θ (fun p q ↦ u p q + c) i j = mcThetaDiffX θ u i j := by
  ext k
  simpa [mcThetaDiffX_def] using mcThetaDiff_add_const θ (fun p ↦ u p j k) (c k) i

/-- Shift invariance of `mcThetaDiffY` under adding a spatially constant vector $c : \iota \to
\mathbb{R}$. -/
theorem mcThetaDiffY_add_const (θ : ℝ) (u : ℤ → ℤ → (ι → ℝ)) (c : ι → ℝ) (i j : ℤ) :
    mcThetaDiffY θ (fun p q ↦ u p q + c) i j = mcThetaDiffY θ u i j := by
  ext k
  simpa [mcThetaDiffY_def] using mcThetaDiff_add_const θ (fun q ↦ u i q k) (c k) j

end Directional2D

end MCThetaLimiter

end PaperLib.NumericalAnalysis.FiniteVolume
