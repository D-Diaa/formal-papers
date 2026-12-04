module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Data.EReal.Operations
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Linearity
public import TauCeti.NumberTheory.LSeries.Convergence

/-!
# Abscissa Algebra for Nonnegative Dirichlet Series

For a general complex Dirichlet series $L(a, s) = \sum_{n \ge 1} a(n) n^{-s}$, cancellation
among phases can separate the abscissa of ordinary convergence $\sigma_c(a)$
(`TauCeti.LSeries.abscissaOfConv`) from the abscissa of absolute convergence $\sigma_a(a)$
(`LSeries.abscissaOfAbsConv`), and reduces the abscissae of sums $a + b$ and Dirichlet
convolutions $a \⍟ b$ strictly below $\max(\sigma_a(a), \sigma_a(b))$.

When the coefficients are real and nonnegative (`0 ≤ a` in the real-axis partial order on `ℂ`),
no cancellation occurs along the real axis. Consequently, $\sigma_c(a) = \sigma_a(a)$, and the
abscissa functional obeys an exact tropical-style algebra under comparison, positive real scalar
multiplication, finite modifications, pointwise addition, real horizontal shifts
`realTwist a δ` ($a(n) n^{-\delta}$), power-index dilations `powerStretch m a` supported on
perfect $m$-th powers ($L(\mathcal{P}_m(a), s) = L(a, m s)$), and non-trivial Dirichlet
convolutions.

## Main declarations

* `ModularSymbols.LandauDirichlet.Abscissa.abscissaOfAbsConv_le_of_norm_le_re` and
  `ModularSymbols.LandauDirichlet.Abscissa.abscissaOfAbsConv_mono`: monotonicity of the abscissa
  of absolute convergence under modulus-by-real-part majorization and under the real-axis order
  on nonnegative sequences.
* `ModularSymbols.LandauDirichlet.Abscissa.abscissaOfAbsConv_real_smul` and
  `ModularSymbols.LandauDirichlet.Abscissa.abscissaOfAbsConv_congr_atTop`: invariance under
  positive real scalar multiplication and eventual equality.
* `ModularSymbols.LandauDirichlet.Abscissa.abscissaOfConv_eq_abscissaOfAbsConv` and
  `ModularSymbols.LandauDirichlet.Abscissa.abscissaOfConv_neg_one_pow`: coincidence
  $\sigma_c(a) = \sigma_a(a)$ for nonnegative sequences, contrasted with the exact gap
  $\sigma_c((-1)^n) = 0 < 1 = \sigma_a((-1)^n)$.
* `ModularSymbols.LandauDirichlet.Abscissa.abscissaOfAbsConv_add_of_nonneg` and
  `ModularSymbols.LandauDirichlet.Abscissa.abscissaOfAbsConv_sum_of_nonneg`: exact maximum law
  for binary and nonempty finite sums of nonnegative Dirichlet series.
* `ModularSymbols.LandauDirichlet.Abscissa.realTwist` and
  `ModularSymbols.LandauDirichlet.Abscissa.abscissaOfAbsConv_realTwist`: real horizontal shift
  $a(n) n^{-\delta}$ translating $L(a, s)$ to $L(a, s + \delta)$ with exact `EReal` shift law
  $\sigma_a(\tau_\delta(a)) = \sigma_a(a) - \delta$ across $\bot$, $\mathbb{R}$, and $\top$.
* `ModularSymbols.LandauDirichlet.Abscissa.powerStretch`,
  `ModularSymbols.LandauDirichlet.Abscissa.LSeries_powerStretch`, and
  `ModularSymbols.LandauDirichlet.Abscissa.abscissaOfAbsConv_powerStretch_one`: power-index
  dilation supported on $m$-th powers realizing $L(a, m s)$ and rational abscissae $1 / m$ and
  $2 / 3$ (for $\zeta(3 s - 1)$).
* `ModularSymbols.LandauDirichlet.Abscissa.LSeriesSummable_convolution_iff_of_nonneg` and
  `ModularSymbols.LandauDirichlet.Abscissa.abscissaOfAbsConv_convolution_of_nonneg`: exact
  maximum law $\sigma_a(a \⍟ b) = \max(\sigma_a(a), \sigma_a(b))$ for non-trivial nonnegative
  Dirichlet convolutions.
* `ModularSymbols.LandauDirichlet.Abscissa.one_convolution_moebius` and
  `ModularSymbols.LandauDirichlet.Abscissa.abscissaOfAbsConv_one_convolution_moebius_lt_max`:
  sharpness of nonnegativity via $1 \⍟ \mu = \delta$ ($\sigma_a = \bot < 1 = \max(1, 1)$).

## Source correspondence

* G. H. Hardy and M. Riesz (1915), *The General Theory of Dirichlet's Series*, Cambridge Tracts
  in Mathematics and Mathematical Physics, No. 18, Cambridge Univ. Press, Ch. II
  (`subsec:landau-abscissa-algebra`).
* G. Tenenbaum (1995), *Introduction to Analytic and Probabilistic Number Theory*, Cambridge
  Studies in Advanced Mathematics, Vol. 46, Cambridge Univ. Press, Ch. II.1
  (`thm:landau-abscissa-nonneg-coincidence`, `thm:landau-abscissa-convolution-max`).
* J.-P. Serre (1973), *A Course in Arithmetic*, Graduate Texts in Mathematics, Vol. 7, Springer,
  Ch. VI (`thm:landau-abscissa-real-twist`, `thm:landau-abscissa-moebius-sharpness`).
-/

@[expose] public section

namespace ModularSymbols.LandauDirichlet.Abscissa

open Complex Filter Finset
open scoped ComplexOrder Topology

/-! ### Part 1: Comparison, Invariance, and Coincidence of Abscissae -/

/-- Pointwise modulus domination away from index `0` transfers absolute convergence of Dirichlet
series at any complex point `s`. -/
theorem LSeriesSummable_of_norm_le_norm {a b : ℕ → ℂ} {s : ℂ}
    (h : ∀ n ≥ 1, ‖a n‖ ≤ ‖b n‖) (hb : LSeriesSummable b s) :
    LSeriesSummable a s := by
  rw [LSeriesSummable, ← summable_norm_iff] at hb ⊢
  refine hb.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact LSeries.norm_term_le s (h n (Nat.one_le_iff_ne_zero.mpr hn))

/-- Pointwise modulus domination away from index `0` implies monotonicity of the abscissa of
absolute convergence. -/
theorem abscissaOfAbsConv_le_of_norm_le_norm {a b : ℕ → ℂ}
    (h : ∀ n ≥ 1, ‖a n‖ ≤ ‖b n‖) :
    LSeries.abscissaOfAbsConv a ≤ LSeries.abscissaOfAbsConv b := by
  refine sInf_le_sInf ?_
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, LSeriesSummable_of_norm_le_norm h hx, rfl⟩

private lemma LSeriesSummable_of_norm_le_re {a b : ℕ → ℂ} {s : ℂ}
    (h : ∀ n ≥ 1, ‖a n‖ ≤ (b n).re) (hb : LSeriesSummable b s) :
    LSeriesSummable a s :=
  LSeriesSummable_of_norm_le_norm (fun n hn ↦ (h n hn).trans (Complex.re_le_norm (b n))) hb

/-- Monotonicity of `LSeries.abscissaOfAbsConv` when `‖a n‖` is majorized by `(b n).re` for all
`n ≥ 1` (in particular whenever `0 ≤ b` and `‖a n‖ ≤ (b n).re` for all `n ≥ 1`). -/
theorem abscissaOfAbsConv_le_of_norm_le_re {a b : ℕ → ℂ}
    (h : ∀ n ≥ 1, ‖a n‖ ≤ (b n).re) :
    LSeries.abscissaOfAbsConv a ≤ LSeries.abscissaOfAbsConv b :=
  abscissaOfAbsConv_le_of_norm_le_norm fun n hn ↦ (h n hn).trans (Complex.re_le_norm (b n))

/-- Order monotonicity of `LSeries.abscissaOfAbsConv` on nonnegative Dirichlet sequences: if
`0 ≤ a` and `a n ≤ b n` in the real-axis partial order on `ℂ` for all `n ≥ 1`, then
`LSeries.abscissaOfAbsConv a ≤ LSeries.abscissaOfAbsConv b`. -/
theorem abscissaOfAbsConv_mono {a b : ℕ → ℂ}
    (ha : 0 ≤ a) (hab : ∀ n ≥ 1, a n ≤ b n) :
    LSeries.abscissaOfAbsConv a ≤ LSeries.abscissaOfAbsConv b := by
  refine abscissaOfAbsConv_le_of_norm_le_re fun n hn ↦ ?_
  have han : ‖a n‖ = (a n).re := (Complex.re_eq_norm.mpr (ha n)).symm
  rw [han]
  exact (Complex.le_def.mp (hab n hn)).1

/-- The zero Dirichlet sequence has abscissa of absolute convergence equal to `⊥`. -/
theorem abscissaOfAbsConv_zero : LSeries.abscissaOfAbsConv 0 = ⊥ := by
  rw [eq_bot_iff]
  exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun _y _hy ↦
    LSeriesSummable_zero

/-- The zero Dirichlet sequence has abscissa of ordinary convergence equal to `⊥`. -/
theorem abscissaOfConv_zero : TauCeti.LSeries.abscissaOfConv 0 = ⊥ := by
  rw [eq_bot_iff]
  exact (TauCeti.LSeries.abscissaOfConv_le_abscissaOfAbsConv 0).trans_eq abscissaOfAbsConv_zero

/-- The multiplicative identity `LSeries.delta` of Dirichlet convolution converges absolutely at
every complex point `s`. -/
theorem LSeriesSummable_delta (s : ℂ) : LSeriesSummable LSeries.delta s := by
  rw [LSeriesSummable]
  have hterm : LSeries.term LSeries.delta s = fun n : ℕ ↦ if n = 1 then (1 : ℂ) else 0 :=
    funext (LSeries.term_delta s)
  rw [hterm]
  exact summable_of_ne_finset_zero (s := {1}) fun n hn ↦
    ite_eq_right (Finset.mem_singleton.not.mp hn)

/-- The multiplicative identity `LSeries.delta` has abscissa of absolute convergence `⊥`. -/
theorem abscissaOfAbsConv_delta : LSeries.abscissaOfAbsConv LSeries.delta = ⊥ :=
  eq_bot_iff.mpr <| LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y _hy ↦
    LSeriesSummable_delta y

/-- The multiplicative identity `LSeries.delta` has abscissa of ordinary convergence `⊥`. -/
theorem abscissaOfConv_delta : TauCeti.LSeries.abscissaOfConv LSeries.delta = ⊥ :=
  eq_bot_iff.mpr <| (TauCeti.LSeries.abscissaOfConv_le_abscissaOfAbsConv LSeries.delta).trans_eq
    abscissaOfAbsConv_delta

/-- Scaling a Dirichlet sequence by a positive real constant `c > 0` preserves absolute
convergence at every complex argument `s`. -/
theorem LSeriesSummable_real_smul_iff {a : ℕ → ℂ} {c : ℝ} (hc : 0 < c) (s : ℂ) :
    LSeriesSummable (c • a) s ↔ LSeriesSummable a s := by
  have hsmul : c • a = (c : ℂ) • a := funext fun _n ↦ Complex.real_smul
  rw [hsmul]
  exact LSeriesSummable.smul_iff (Complex.ofReal_ne_zero.mpr hc.ne')

/-- Scaling a Dirichlet sequence by a nonzero complex constant leaves the abscissa of absolute
convergence unchanged. -/
theorem abscissaOfAbsConv_complex_smul {a : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    LSeries.abscissaOfAbsConv (z • a) = LSeries.abscissaOfAbsConv a :=
  congr_arg sInf <| congr_arg _ <| Set.ext fun _x ↦ LSeriesSummable.smul_iff hz

/-- Scaling a Dirichlet sequence by a positive real scalar `c > 0` leaves the abscissa of
absolute convergence unchanged. -/
theorem abscissaOfAbsConv_real_smul {a : ℕ → ℂ} {c : ℝ} (hc : 0 < c) :
    LSeries.abscissaOfAbsConv (c • a) = LSeries.abscissaOfAbsConv a :=
  congr_arg sInf <| congr_arg _ <| Set.ext fun x ↦ LSeriesSummable_real_smul_iff hc x

/-- Modifying finitely many coefficients of a Dirichlet sequence (`a =ᶠ[atTop] b`) leaves the
abscissa of absolute convergence unchanged. -/
theorem abscissaOfAbsConv_congr_atTop {a b : ℕ → ℂ} (h : a =ᶠ[atTop] b) :
    LSeries.abscissaOfAbsConv a = LSeries.abscissaOfAbsConv b :=
  LSeries.abscissaOfAbsConv_congr' h

/-- **Exact coincidence of ordinary and absolute abscissae under nonnegativity**: if `0 ≤ a`,
then `TauCeti.LSeries.abscissaOfConv a = LSeries.abscissaOfAbsConv a`. -/
theorem abscissaOfConv_eq_abscissaOfAbsConv {a : ℕ → ℂ} (ha : 0 ≤ a) :
    TauCeti.LSeries.abscissaOfConv a = LSeries.abscissaOfAbsConv a :=
  TauCeti.LSeries.abscissaOfConv_eq_abscissaOfAbsConv_of_nonneg fun n _hn ↦ ha n

/-- Scaling a nonnegative Dirichlet sequence by a nonnegative real scalar `c ≥ 0` preserves
nonnegativity. -/
theorem real_smul_nonneg {a : ℕ → ℂ} (ha : 0 ≤ a) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ c • a := fun n ↦ by
  rw [Pi.smul_apply, Complex.real_smul]
  exact mul_nonneg (Complex.zero_le_real.mpr hc) (ha n)

/-- Scaling a nonnegative Dirichlet sequence by a positive real scalar `c > 0` leaves the
abscissa of ordinary convergence unchanged. -/
theorem abscissaOfConv_real_smul_of_nonneg {a : ℕ → ℂ} (ha : 0 ≤ a) {c : ℝ} (hc : 0 < c) :
    TauCeti.LSeries.abscissaOfConv (c • a) = TauCeti.LSeries.abscissaOfConv a := by
  rw [abscissaOfConv_eq_abscissaOfAbsConv (real_smul_nonneg ha hc.le),
    abscissaOfConv_eq_abscissaOfAbsConv ha, abscissaOfAbsConv_real_smul hc]

/-- Modifying finitely many coefficients between nonnegative Dirichlet sequences leaves the
abscissa of ordinary convergence unchanged. -/
theorem abscissaOfConv_congr_atTop_of_nonneg {a b : ℕ → ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a =ᶠ[atTop] b) :
    TauCeti.LSeries.abscissaOfConv a = TauCeti.LSeries.abscissaOfConv b := by
  rw [abscissaOfConv_eq_abscissaOfAbsConv ha, abscissaOfConv_eq_abscissaOfAbsConv hb,
    abscissaOfAbsConv_congr_atTop h]

/-- Nonnegativity away from `n = 0` (`∀ n ≥ 1, 0 ≤ a n`) suffices for the ordinary and absolute
abscissae of a Dirichlet series to coincide. -/
theorem abscissaOfConv_eq_abscissaOfAbsConv_of_pos_nonneg {a : ℕ → ℂ} (ha : ∀ n ≥ 1, 0 ≤ a n) :
    TauCeti.LSeries.abscissaOfConv a = LSeries.abscissaOfAbsConv a :=
  TauCeti.LSeries.abscissaOfConv_eq_abscissaOfAbsConv_of_nonneg fun n hn ↦
    ha n (Nat.one_le_iff_ne_zero.mpr hn)

/-- The constant sequence `1` generating the Riemann zeta series has abscissa of ordinary
convergence equal to `1`. -/
theorem abscissaOfConv_one : TauCeti.LSeries.abscissaOfConv 1 = 1 := by
  rw [abscissaOfConv_eq_abscissaOfAbsConv (a := 1) (fun _n ↦ zero_le_one),
    LSeries.abscissaOfAbsConv_one]

/-- The alternating Dirichlet series `∑ (-1)^n n^{-s}` has abscissa of ordinary convergence at
most `0`. -/
theorem abscissaOfConv_neg_one_pow_le_zero :
    TauCeti.LSeries.abscissaOfConv (fun n : ℕ ↦ (-1 : ℂ) ^ n) ≤ 0 :=
  TauCeti.LSeries.abscissaOfConv_neg_one_pow_le_zero

/-- The alternating Dirichlet series `∑ (-1)^n n^{-s}` has exact abscissa of absolute
convergence equal to `1`. -/
theorem abscissaOfAbsConv_neg_one_pow :
    LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (-1 : ℂ) ^ n) = 1 :=
  TauCeti.LSeries.abscissaOfAbsConv_neg_one_pow

/-- The alternating Dirichlet series `∑ (-1)^n n^{-s}` has exact abscissa of ordinary
convergence equal to `0`, realizing the maximal gap `σ_a - σ_c = 1` permitted by Abel summation.
-/
theorem abscissaOfConv_neg_one_pow :
    TauCeti.LSeries.abscissaOfConv (fun n : ℕ ↦ (-1 : ℂ) ^ n) = 0 := by
  refine le_antisymm abscissaOfConv_neg_one_pow_le_zero ?_
  have hgap := TauCeti.LSeries.abscissaOfAbsConv_le_abscissaOfConv_add_one
    (fun n : ℕ ↦ (-1 : ℂ) ^ n)
  rw [abscissaOfAbsConv_neg_one_pow] at hgap
  generalize TauCeti.LSeries.abscissaOfConv (fun n : ℕ ↦ (-1 : ℂ) ^ n) = z at hgap
  cases z with
  | bot =>
    rw [EReal.bot_add] at hgap
    exact absurd hgap (by decide)
  | top => exact le_top
  | coe r =>
    have hone : ((1 : ℝ) : EReal) ≤ ((r + 1 : ℝ) : EReal) := by simpa [EReal.coe_add] using hgap
    rw [EReal.coe_le_coe_iff] at hone
    exact EReal.coe_nonneg.mpr (by linarith)

/-- On the open left half-plane `s.re < 0`, the alternating Dirichlet series `∑ (-1)^n n^{-s}`
fails to converge ordinarily. -/
theorem not_LSeriesConverges_neg_one_pow_of_re_lt_zero {s : ℂ} (hs : s.re < 0) :
    ¬ TauCeti.LSeriesConverges (fun n : ℕ ↦ (-1 : ℂ) ^ n) s := by
  intro hconv
  have hle := hconv.abscissaOfConv_le
  rw [abscissaOfConv_neg_one_pow] at hle
  have hs' : (0 : ℝ) ≤ s.re := by exact_mod_cast hle
  linarith

/-- **Sharpness of nonnegativity for abscissa coincidence**: for `a n = (-1)^n`, the ordinary
abscissa (`0`) is strictly smaller than the absolute abscissa (`1`). -/
theorem abscissaOfConv_lt_abscissaOfAbsConv_neg_one_pow :
    TauCeti.LSeries.abscissaOfConv (fun n : ℕ ↦ (-1 : ℂ) ^ n) <
      LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (-1 : ℂ) ^ n) :=
  TauCeti.LSeries.abscissaOfConv_lt_abscissaOfAbsConv_neg_one_pow

/-! ### Part 2A: Exact Abscissa Algebra for Pointwise Sums -/

/-- For arbitrary complex Dirichlet sequences `a` and `b`, the abscissa of absolute convergence
of `a + b` is at most the maximum of the abscissae of `a` and `b`. -/
theorem abscissaOfAbsConv_add_le (a b : ℕ → ℂ) :
    LSeries.abscissaOfAbsConv (a + b) ≤
      max (LSeries.abscissaOfAbsConv a) (LSeries.abscissaOfAbsConv b) :=
  LSeries.abscissaOfAbsConv_binop_le LSeriesSummable.add a b

/-- For nonnegative Dirichlet sequences `0 ≤ a` and `0 ≤ b`, the pointwise sum `a + b` converges
absolutely at `s` if and only if both `a` and `b` converge absolutely at `s`. -/
theorem LSeriesSummable_add_iff_of_nonneg {a b : ℕ → ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : ℂ) :
    LSeriesSummable (a + b) s ↔ LSeriesSummable a s ∧ LSeriesSummable b s := by
  refine ⟨fun hab ↦ ⟨?_, ?_⟩, fun ⟨hsa, hsb⟩ ↦ hsa.add hsb⟩
  · refine LSeriesSummable_of_norm_le_re (fun n _hn ↦ ?_) hab
    have han : ‖a n‖ = (a n).re := (Complex.re_eq_norm.mpr (ha n)).symm
    have hbn : 0 ≤ (b n).re := (Complex.nonneg_iff.mp (hb n)).1
    rw [han, Pi.add_apply, Complex.add_re]
    linarith
  · refine LSeriesSummable_of_norm_le_re (fun n _hn ↦ ?_) hab
    have hbn : ‖b n‖ = (b n).re := (Complex.re_eq_norm.mpr (hb n)).symm
    have han : 0 ≤ (a n).re := (Complex.nonneg_iff.mp (ha n)).1
    rw [hbn, Pi.add_apply, Complex.add_re]
    linarith

/-- **Exact abscissa of a pointwise sum of nonnegative Dirichlet series**: when `0 ≤ a` and
`0 ≤ b`, `LSeries.abscissaOfAbsConv (a + b) = max (LSeries.abscissaOfAbsConv a)
(LSeries.abscissaOfAbsConv b)`. -/
theorem abscissaOfAbsConv_add_of_nonneg {a b : ℕ → ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    LSeries.abscissaOfAbsConv (a + b) =
      max (LSeries.abscissaOfAbsConv a) (LSeries.abscissaOfAbsConv b) := by
  refine le_antisymm (abscissaOfAbsConv_add_le a b) (max_le ?_ ?_)
  · exact abscissaOfAbsConv_mono ha fun n _hn ↦ le_add_of_nonneg_right (hb n)
  · exact abscissaOfAbsConv_mono hb fun n _hn ↦ le_add_of_nonneg_left (ha n)

/-- Exact ordinary-abscissa maximum law for a pointwise sum of nonnegative Dirichlet series. -/
theorem abscissaOfConv_add_of_nonneg {a b : ℕ → ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    TauCeti.LSeries.abscissaOfConv (a + b) =
      max (TauCeti.LSeries.abscissaOfConv a) (TauCeti.LSeries.abscissaOfConv b) := by
  rw [abscissaOfConv_eq_abscissaOfAbsConv (add_nonneg ha hb),
    abscissaOfConv_eq_abscissaOfAbsConv ha, abscissaOfConv_eq_abscissaOfAbsConv hb]
  exact abscissaOfAbsConv_add_of_nonneg ha hb

/-- Exact abscissa law for a nonempty finite sum of nonnegative Dirichlet sequences. -/
theorem abscissaOfAbsConv_sum_of_nonneg {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f : ι → ℕ → ℂ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    LSeries.abscissaOfAbsConv (∑ i ∈ S, f i) =
      S.sup' hS (fun i ↦ LSeries.abscissaOfAbsConv (f i)) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i T hi hT ih =>
    have hi0 : 0 ≤ f i := hf i (Finset.mem_cons_self i T)
    have hT0 : ∀ j ∈ T, 0 ≤ f j := fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    rw [Finset.sum_cons, abscissaOfAbsConv_add_of_nonneg hi0 (Finset.sum_nonneg hT0), ih hT0,
      Finset.sup'_cons]

/-- Exact abscissa law for a positive linear combination `c₁ • a + c₂ • b` (`c₁, c₂ > 0`) of
nonnegative Dirichlet sequences. -/
theorem abscissaOfAbsConv_pos_linear_comb_of_nonneg {a b : ℕ → ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    LSeries.abscissaOfAbsConv (c₁ • a + c₂ • b) =
      max (LSeries.abscissaOfAbsConv a) (LSeries.abscissaOfAbsConv b) := by
  rw [abscissaOfAbsConv_add_of_nonneg (real_smul_nonneg ha hc₁.le) (real_smul_nonneg hb hc₂.le),
    abscissaOfAbsConv_real_smul hc₁, abscissaOfAbsConv_real_smul hc₂]

/-- Without nonnegativity, pointwise addition can cancel leading growth and drop the abscissa
strictly below the maximum: `σ_a(1 + (-1)) = ⊥ < 1 = max(σ_a(1), σ_a(-1))`. -/
theorem abscissaOfAbsConv_add_neg_self_lt_max :
    LSeries.abscissaOfAbsConv ((1 : ℕ → ℂ) + (-1 : ℕ → ℂ)) <
      max (LSeries.abscissaOfAbsConv (1 : ℕ → ℂ))
        (LSeries.abscissaOfAbsConv (-1 : ℕ → ℂ)) := by
  have hneg : LSeries.abscissaOfAbsConv (-1 : ℕ → ℂ) = 1 := by
    have hsmul : (-1 : ℕ → ℂ) = (-1 : ℂ) • (1 : ℕ → ℂ) := funext fun _n ↦ by simp
    rw [hsmul, abscissaOfAbsConv_complex_smul (neg_ne_zero.mpr one_ne_zero),
      LSeries.abscissaOfAbsConv_one]
  rw [add_neg_cancel, abscissaOfAbsConv_zero, LSeries.abscissaOfAbsConv_one, hneg, max_self]
  exact EReal.bot_lt_coe 1

/-! ### Part 2B: Real Horizontal Shift (`realTwist`) -/

/-- **Real horizontal twist** of a Dirichlet sequence `a : ℕ → ℂ` by `δ : ℝ`: vanishes at
`n = 0` and multiplies `a n` by the positive real power `n ^ (-δ)` for `n ≥ 1`, translating the
associated Dirichlet series from `s` to `s + δ`. -/
noncomputable def realTwist (a : ℕ → ℂ) (δ : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else a n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ)

/-- Unfolding formula for `realTwist`. -/
theorem realTwist_def (a : ℕ → ℂ) (δ : ℝ) (n : ℕ) :
    realTwist a δ n = if n = 0 then 0 else a n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ) :=
  rfl

/-- At `n = 0`, `realTwist a δ` vanishes. -/
@[simp]
theorem realTwist_apply_zero (a : ℕ → ℂ) (δ : ℝ) : realTwist a δ 0 = 0 := rfl

/-- Evaluation of `realTwist a δ` at a nonzero index `n ≠ 0`. -/
@[simp]
theorem realTwist_apply_ne_zero {n : ℕ} (hn : n ≠ 0) (a : ℕ → ℂ) (δ : ℝ) :
    realTwist a δ n = a n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ) :=
  ite_eq_right hn

/-- At `n = 1`, `realTwist a δ 1 = a 1` because `1 ^ (-δ) = 1`. -/
theorem realTwist_apply_one (a : ℕ → ℂ) (δ : ℝ) : realTwist a δ 1 = a 1 := by
  simp [realTwist]

/-- Twisting the zero sequence yields the zero sequence. -/
@[simp]
theorem realTwist_zero_left (δ : ℝ) : realTwist 0 δ = 0 := by
  ext n
  simp [realTwist]

/-- Twisting by `δ = 0` leaves every coefficient at `n ≠ 0` unchanged. -/
theorem realTwist_zero_right_ne_zero {n : ℕ} (hn : n ≠ 0) (a : ℕ → ℂ) :
    realTwist a 0 n = a n := by
  rw [realTwist_apply_ne_zero hn]
  simp

/-- Additive action law for iterated real horizontal twists: twisting by `δ₁` and then by `δ₂`
equals twisting by `δ₁ + δ₂`. -/
@[simp]
theorem realTwist_realTwist (a : ℕ → ℂ) (δ₁ δ₂ : ℝ) :
    realTwist (realTwist a δ₁) δ₂ = realTwist a (δ₁ + δ₂) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [realTwist_apply_ne_zero hn, realTwist_apply_ne_zero hn, realTwist_apply_ne_zero hn,
      mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hpos, neg_add]

/-- Linearity of `realTwist` with respect to pointwise addition. -/
@[simp]
theorem realTwist_add (a b : ℕ → ℂ) (δ : ℝ) :
    realTwist (a + b) δ = realTwist a δ + realTwist b δ := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, add_mul]

/-- Linearity of `realTwist` with respect to complex scalar multiplication. -/
@[simp]
theorem realTwist_smul (z : ℂ) (a : ℕ → ℂ) (δ : ℝ) :
    realTwist (z • a) δ = z • realTwist a δ := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, mul_assoc]

/-- `realTwist` preserves nonnegativity of Dirichlet coefficients because `n ^ (-δ) > 0` for
every `n ≥ 1`. -/
theorem realTwist_nonneg {a : ℕ → ℂ} (ha : 0 ≤ a) (δ : ℝ) : 0 ≤ realTwist a δ := fun n ↦ by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [realTwist_apply_ne_zero hn]
    exact mul_nonneg (ha n) (Complex.zero_le_real.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) (-δ)))

/-- `realTwist` is an endomorphism of Dirichlet convolution: twisting `LSeries.convolution a b`
by `δ` agrees with convolving `realTwist a δ` and `realTwist b δ`. -/
theorem realTwist_convolution (a b : ℕ → ℂ) (δ : ℝ) :
    realTwist (LSeries.convolution a b) δ =
      LSeries.convolution (realTwist a δ) (realTwist b δ) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [realTwist_apply_ne_zero hn, LSeries.convolution_def, LSeries.convolution_def]
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
    have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    rw [realTwist_apply_ne_zero hp1, realTwist_apply_ne_zero hp2, ← hmul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg p.1) (Nat.cast_nonneg p.2), Complex.ofReal_mul]
    ring

/-- Termwise translation identity: the `n`-th Dirichlet series term of `realTwist a δ` at `s`
equals the `n`-th term of `a` at `s + δ`. -/
@[simp]
theorem term_realTwist (a : ℕ → ℂ) (δ : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (realTwist a δ) s n = LSeries.term a (s + δ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, realTwist_apply_ne_zero hn,
      Complex.ofReal_cpow (Nat.cast_nonneg n) (-δ), Complex.ofReal_natCast, Complex.ofReal_neg,
      Complex.cpow_add s (δ : ℂ) hn_c, Complex.cpow_neg]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc, mul_comm ((n : ℂ) ^ (δ : ℂ))⁻¹]

/-- **Dirichlet series translation under `realTwist`**: `LSeries (realTwist a δ) s =
LSeries a (s + δ)` unconditionally for all `s : ℂ` and `δ : ℝ`. -/
@[simp]
theorem LSeries_realTwist (a : ℕ → ℂ) (δ : ℝ) (s : ℂ) :
    LSeries (realTwist a δ) s = LSeries a (s + δ) :=
  tsum_congr (term_realTwist a δ s)

/-- `LSeriesHasSum` equivalence for `realTwist a δ` at `s` and `a` at `s + δ`. -/
@[simp]
theorem LSeriesHasSum_realTwist_iff {a : ℕ → ℂ} {δ : ℝ} {s w : ℂ} :
    LSeriesHasSum (realTwist a δ) s w ↔ LSeriesHasSum a (s + δ) w := by
  have hterm : LSeries.term (realTwist a δ) s = LSeries.term a (s + δ) :=
    funext (term_realTwist a δ s)
  rw [LSeriesHasSum, LSeriesHasSum, hterm]

/-- **Absolute convergence shift equivalence**: `realTwist a δ` is `LSeriesSummable` at `s` if
and only if `a` is `LSeriesSummable` at `s + δ`. -/
@[simp]
theorem LSeriesSummable_realTwist_iff {a : ℕ → ℂ} {δ : ℝ} {s : ℂ} :
    LSeriesSummable (realTwist a δ) s ↔ LSeriesSummable a (s + δ) := by
  have hterm : LSeries.term (realTwist a δ) s = LSeries.term a (s + δ) :=
    funext (term_realTwist a δ s)
  rw [LSeriesSummable, LSeriesSummable, hterm]

private lemma ereal_sub_coe_lt_coe_iff (z : EReal) (δ y : ℝ) :
    z - (δ : EReal) < (y : EReal) ↔ z < ((y + δ : ℝ) : EReal) := by
  cases z with
  | bot => simp
  | top => simp
  | coe r => rw [← EReal.coe_sub, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, sub_lt_iff_lt_add]

private lemma ereal_sub_coe_le_of_le_sub_neg (w z : EReal) (δ : ℝ)
    (h : w ≤ z - ((-δ : ℝ) : EReal)) : w - (δ : EReal) ≤ z := by
  cases z with
  | bot =>
    rw [EReal.bot_sub] at h
    rw [le_bot_iff.mp h, EReal.bot_sub]
  | top => exact le_top
  | coe r =>
    cases w with
    | bot => simp
    | top =>
      rw [← EReal.coe_sub] at h
      exact absurd h (not_le_of_gt (EReal.coe_lt_top _))
    | coe q =>
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h ⊢
      linarith

private lemma abscissaOfAbsConv_realTwist_le (a : ℕ → ℂ) (δ : ℝ) :
    LSeries.abscissaOfAbsConv (realTwist a δ) ≤ LSeries.abscissaOfAbsConv a - (δ : EReal) := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y hy ↦ ?_
  have hy' : LSeries.abscissaOfAbsConv a < ((y + δ : ℝ) : EReal) :=
    (ereal_sub_coe_lt_coe_iff (LSeries.abscissaOfAbsConv a) δ y).mp hy
  have hsum : LSeriesSummable a ((y + δ : ℝ) : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hy')
  rw [LSeriesSummable_realTwist_iff]
  simpa [Complex.ofReal_add] using hsum

/-- **Exact `EReal` abscissa shift law**: for every `a : ℕ → ℂ` and `δ : ℝ`,
`LSeries.abscissaOfAbsConv (realTwist a δ) = LSeries.abscissaOfAbsConv a - (δ : EReal)` across
all three extended-real regimes (`⊥`, finite reals, and `⊤`). -/
@[simp]
theorem abscissaOfAbsConv_realTwist (a : ℕ → ℂ) (δ : ℝ) :
    LSeries.abscissaOfAbsConv (realTwist a δ) = LSeries.abscissaOfAbsConv a - (δ : EReal) := by
  refine le_antisymm (abscissaOfAbsConv_realTwist_le a δ) ?_
  refine ereal_sub_coe_le_of_le_sub_neg _ _ δ ?_
  have hcongr : LSeries.abscissaOfAbsConv a =
      LSeries.abscissaOfAbsConv (realTwist (realTwist a δ) (-δ)) := by
    refine LSeries.abscissaOfAbsConv_congr fun {n} hn ↦ ?_
    rw [realTwist_realTwist, add_neg_cancel, realTwist_zero_right_ne_zero hn]
  rw [hcongr]
  exact abscissaOfAbsConv_realTwist_le (realTwist a δ) (-δ)

/-- Exact `EReal` ordinary-abscissa shift law for `realTwist a δ` on nonnegative sequences. -/
theorem abscissaOfConv_realTwist_of_nonneg {a : ℕ → ℂ} (ha : 0 ≤ a) (δ : ℝ) :
    TauCeti.LSeries.abscissaOfConv (realTwist a δ) =
      TauCeti.LSeries.abscissaOfConv a - (δ : EReal) := by
  rw [abscissaOfConv_eq_abscissaOfAbsConv (realTwist_nonneg ha δ),
    abscissaOfConv_eq_abscissaOfAbsConv ha, abscissaOfAbsConv_realTwist]

/-- Concrete producer 1 for `realTwist`: twisting the constant sequence `1` by `δ` gives exact
abscissa of absolute convergence `1 - δ`. -/
theorem abscissaOfAbsConv_realTwist_one (δ : ℝ) :
    LSeries.abscissaOfAbsConv (realTwist 1 δ) = ((1 - δ : ℝ) : EReal) := by
  rw [abscissaOfAbsConv_realTwist, LSeries.abscissaOfAbsConv_one, EReal.coe_sub, EReal.coe_one]

/-- On the shifted half-plane `1 - δ < s.re`, the Dirichlet series of `realTwist 1 δ` agrees
with the Riemann zeta function `riemannZeta (s + δ)`. -/
theorem LSeries_realTwist_one_eq_riemannZeta (δ : ℝ) {s : ℂ} (hs : 1 - δ < s.re) :
    LSeries (realTwist 1 δ) s = riemannZeta (s + δ) := by
  have hs' : 1 < (s + δ).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  rw [LSeries_realTwist, ← ArithmeticFunction.LSeries_zeta_eq,
    ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs']

/-- Concrete producer 2 for `realTwist`: twisting the Möbius sequence `n ↦ μ(n)` by `δ` gives
exact abscissa of absolute convergence `1 - δ`. -/
theorem abscissaOfAbsConv_realTwist_moebius (δ : ℝ) :
    LSeries.abscissaOfAbsConv (realTwist (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) δ) =
      ((1 - δ : ℝ) : EReal) := by
  rw [abscissaOfAbsConv_realTwist, ArithmeticFunction.abscissaOfAbsConv_moebius, EReal.coe_sub,
    EReal.coe_one]

/-- Concrete boundary check (`⊥` regime) for `realTwist`: twisting `LSeries.delta` by any
`δ : ℝ` leaves the abscissa at `⊥`. -/
theorem abscissaOfAbsConv_realTwist_delta (δ : ℝ) :
    LSeries.abscissaOfAbsConv (realTwist LSeries.delta δ) = ⊥ := by
  rw [abscissaOfAbsConv_realTwist, abscissaOfAbsConv_delta, EReal.bot_sub]

/-! ### Part 2C: Power-Index Dilation (`powerStretch`) -/

/-- **Power-index dilation** of a Dirichlet sequence `a : ℕ → ℂ` by exponent `m : ℕ`: vanishes
when `m = 0` or when `n` is not a perfect `m`-th power, and equals `a k` when `n = k ^ m`
(`1 ≤ m`, where `k` is unique by injectivity of `k ↦ k ^ m`). Its L-series at `s` equals
`LSeries a (m * s)`. -/
noncomputable def powerStretch (m : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if m = 0 then 0 else Function.extend (fun k : ℕ ↦ k ^ m) a 0 n

/-- Unfolding formula for `powerStretch`. -/
theorem powerStretch_def (m : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    powerStretch m a n =
      if m = 0 then 0 else Function.extend (fun k : ℕ ↦ k ^ m) a 0 n :=
  rfl

/-- At exponent `m = 0`, `powerStretch 0 a` is identically zero. -/
@[simp]
theorem powerStretch_zero_left (a : ℕ → ℂ) :
    powerStretch 0 a = 0 := by
  ext n
  simp [powerStretch]

/-- For `1 ≤ m`, evaluating `powerStretch m a` at the perfect `m`-th power `k ^ m` recovers
`a k` uniquely by injectivity of `k ↦ k ^ m`. -/
@[simp]
theorem powerStretch_pow {m : ℕ} (hm : 1 ≤ m) (a : ℕ → ℂ) (k : ℕ) :
    powerStretch m a (k ^ m) = a k := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  rw [powerStretch_def, ite_eq_right hm0]
  exact (Nat.pow_left_injective hm0).extend_apply a 0 k

/-- Off the set of perfect `m`-th powers, `powerStretch m a n` vanishes. -/
theorem powerStretch_of_not_exists_pow {m n : ℕ} (h : ∀ k : ℕ, k ^ m ≠ n) (a : ℕ → ℂ) :
    powerStretch m a n = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rfl
  · rw [powerStretch_def, ite_eq_right hm0]
    have hnot : ¬ ∃ k : ℕ, k ^ m = n := fun ⟨k, hk⟩ ↦ h k hk
    rw [Function.extend_apply' a (0 : ℕ → ℂ) n hnot, Pi.zero_apply]

/-- Stretching the zero sequence yields the zero sequence for every exponent `m`. -/
@[simp]
theorem powerStretch_zero_right (m : ℕ) : powerStretch m 0 = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact powerStretch_zero_left 0
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    ext n
    by_cases hex : ∃ k : ℕ, k ^ m = n
    · obtain ⟨k, rfl⟩ := hex
      exact powerStretch_pow hm 0 k
    · push Not at hex
      exact powerStretch_of_not_exists_pow hex 0

/-- At exponent `m = 1`, `powerStretch 1 a` equals `a`. -/
@[simp]
theorem powerStretch_one_left (a : ℕ → ℂ) : powerStretch 1 a = a := by
  ext n
  simpa using powerStretch_pow le_rfl a n

/-- At `n = 1`, `powerStretch m a 1 = a 1` for every `1 ≤ m`. -/
@[simp]
theorem powerStretch_apply_one {m : ℕ} (hm : 1 ≤ m) (a : ℕ → ℂ) :
    powerStretch m a 1 = a 1 := by
  simpa only [one_pow] using powerStretch_pow hm a 1

/-- Linearity of `powerStretch` with respect to pointwise addition. -/
@[simp]
theorem powerStretch_add (m : ℕ) (a b : ℕ → ℂ) :
    powerStretch m (a + b) = powerStretch m a + powerStretch m b := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    ext n
    by_cases hex : ∃ k : ℕ, k ^ m = n
    · obtain ⟨k, rfl⟩ := hex
      simp [powerStretch_pow hm]
    · push Not at hex
      simp [powerStretch_of_not_exists_pow hex]

/-- Linearity of `powerStretch` with respect to complex scalar multiplication. -/
@[simp]
theorem powerStretch_smul (m : ℕ) (z : ℂ) (a : ℕ → ℂ) :
    powerStretch m (z • a) = z • powerStretch m a := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    ext n
    by_cases hex : ∃ k : ℕ, k ^ m = n
    · obtain ⟨k, rfl⟩ := hex
      simp [powerStretch_pow hm]
    · push Not at hex
      simp [powerStretch_of_not_exists_pow hex]

/-- `powerStretch` preserves nonnegativity of Dirichlet coefficients
(`0 ≤ a → 0 ≤ powerStretch m a`). -/
theorem powerStretch_nonneg {m : ℕ} {a : ℕ → ℂ} (ha : 0 ≤ a) : 0 ≤ powerStretch m a := by
  rcases eq_or_ne m 0 with rfl | hm0
  · intro _n
    simp
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    intro n
    by_cases hex : ∃ k : ℕ, k ^ m = n
    · obtain ⟨k, rfl⟩ := hex
      rw [powerStretch_pow hm]
      exact ha k
    · push Not at hex
      rw [Pi.zero_apply, powerStretch_of_not_exists_pow hex]

/-- Multiplicative composition law for `powerStretch`: stretching by `m₁` and then by `m₂`
agrees with stretching by `m₁ * m₂`. -/
theorem powerStretch_powerStretch (m₁ m₂ : ℕ) (a : ℕ → ℂ) :
    powerStretch m₂ (powerStretch m₁ a) = powerStretch (m₁ * m₂) a := by
  rcases eq_or_ne m₁ 0 with rfl | hm₁
  · simp
  rcases eq_or_ne m₂ 0 with rfl | hm₂
  · simp
  have hm₁_ge : 1 ≤ m₁ := Nat.one_le_iff_ne_zero.mpr hm₁
  have hm₂_ge : 1 ≤ m₂ := Nat.one_le_iff_ne_zero.mpr hm₂
  have hm12_ge : 1 ≤ m₁ * m₂ := Nat.mul_pos hm₁_ge hm₂_ge
  ext n
  by_cases hpow2 : ∃ k : ℕ, k ^ m₂ = n
  · obtain ⟨k, rfl⟩ := hpow2
    rw [powerStretch_pow hm₂_ge]
    by_cases hpow1 : ∃ j : ℕ, j ^ m₁ = k
    · obtain ⟨j, rfl⟩ := hpow1
      rw [powerStretch_pow hm₁_ge, ← pow_mul, powerStretch_pow hm12_ge]
    · push Not at hpow1
      rw [powerStretch_of_not_exists_pow hpow1]
      refine (powerStretch_of_not_exists_pow (fun j hj ↦ ?_) a).symm
      rw [pow_mul] at hj
      exact hpow1 j (Nat.pow_left_injective hm₂ hj)
  · push Not at hpow2
    rw [powerStretch_of_not_exists_pow hpow2]
    refine (powerStretch_of_not_exists_pow (fun j hj ↦ ?_) a).symm
    rw [pow_mul] at hj
    exact hpow2 (j ^ m₁) hj

/-- Intertwining identity between `realTwist` and `powerStretch`: twisting `powerStretch m a` by
`δ` equals stretching `realTwist a (m * δ)` when `1 ≤ m`. -/
theorem realTwist_powerStretch {m : ℕ} (hm : 1 ≤ m) (a : ℕ → ℂ) (δ : ℝ) :
    realTwist (powerStretch m a) δ = powerStretch m (realTwist a ((m : ℝ) * δ)) := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  ext n
  by_cases hex : ∃ k : ℕ, k ^ m = n
  · obtain ⟨k, rfl⟩ := hex
    rcases eq_or_ne k 0 with rfl | hk
    · rw [powerStretch_pow hm, zero_pow hm0, realTwist_apply_zero, realTwist_apply_zero]
    · have hkm : k ^ m ≠ 0 := pow_ne_zero m hk
      rw [realTwist_apply_ne_zero hkm, powerStretch_pow hm, powerStretch_pow hm,
        realTwist_apply_ne_zero hk]
      congr 2
      rw [Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) m,
        ← Real.rpow_mul (Nat.cast_nonneg k), mul_neg]
  · push Not at hex
    have hn0 : n ≠ 0 := fun h0 ↦ hex 0 ((zero_pow hm0).trans h0.symm)
    rw [realTwist_apply_ne_zero hn0, powerStretch_of_not_exists_pow hex,
      powerStretch_of_not_exists_pow hex, zero_mul]

private lemma natCast_pow_cpow {k : ℕ} (hk : k ≠ 0) (m : ℕ) (s : ℂ) :
    ((k ^ m : ℕ) : ℂ) ^ s = (k : ℂ) ^ ((m : ℂ) * s) := by
  have hk_c : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hkm_c : ((k ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m hk)
  rw [Complex.cpow_def_of_ne_zero hkm_c, Complex.cpow_def_of_ne_zero hk_c]
  congr 1
  rw [← Complex.natCast_log, ← Complex.natCast_log, Nat.cast_pow, Real.log_pow,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

/-- Term identity on `m`-th powers: `LSeries.term (powerStretch m a) s (k ^ m) =
LSeries.term a (m * s) k` for `1 ≤ m`. -/
theorem term_powerStretch_pow {m : ℕ} (hm : 1 ≤ m) (a : ℕ → ℂ) (s : ℂ) (k : ℕ) :
    LSeries.term (powerStretch m a) s (k ^ m) = LSeries.term a (m * s) k := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  rcases eq_or_ne k 0 with rfl | hk
  · simp [zero_pow hm0]
  · have hkm : k ^ m ≠ 0 := pow_ne_zero m hk
    rw [LSeries.term_of_ne_zero hkm, LSeries.term_of_ne_zero hk, powerStretch_pow hm,
      natCast_pow_cpow hk m s]

/-- Off `m`-th powers, the Dirichlet series term of `powerStretch m a` vanishes. -/
theorem term_powerStretch_of_not_exists_pow {m n : ℕ} (h : ∀ k : ℕ, k ^ m ≠ n)
    (a : ℕ → ℂ) (s : ℂ) :
    LSeries.term (powerStretch m a) s n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, powerStretch_of_not_exists_pow h, zero_div]

/-- `LSeriesHasSum` reindexing equivalence for `powerStretch m a` (`1 ≤ m`). -/
@[simp]
theorem LSeriesHasSum_powerStretch_iff {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℂ} {s w : ℂ} :
    LSeriesHasSum (powerStretch m a) s w ↔ LSeriesHasSum a (m * s) w := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hinj : Function.Injective (fun k : ℕ ↦ k ^ m) := Nat.pow_left_injective hm0
  have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ k ^ m), LSeries.term (powerStretch m a) s n = 0 := by
    intro n hn
    exact term_powerStretch_of_not_exists_pow (fun k hk ↦ hn ⟨k, hk⟩) a s
  have hcomp : (LSeries.term (powerStretch m a) s ∘ fun k : ℕ ↦ k ^ m) =
      LSeries.term a (m * s) := funext (term_powerStretch_pow hm a s)
  rw [LSeriesHasSum, LSeriesHasSum, ← hcomp]
  exact (hinj.hasSum_iff hsupp).symm

/-- **Absolute convergence variable-scaling equivalence**: for `1 ≤ m`, `powerStretch m a` is
`LSeriesSummable` at `s` if and only if `a` is `LSeriesSummable` at `m * s`. -/
@[simp]
theorem LSeriesSummable_powerStretch_iff {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℂ} {s : ℂ} :
    LSeriesSummable (powerStretch m a) s ↔ LSeriesSummable a (m * s) := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hinj : Function.Injective (fun k : ℕ ↦ k ^ m) := Nat.pow_left_injective hm0
  have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ k ^ m), LSeries.term (powerStretch m a) s n = 0 := by
    intro n hn
    exact term_powerStretch_of_not_exists_pow (fun k hk ↦ hn ⟨k, hk⟩) a s
  have hcomp : (LSeries.term (powerStretch m a) s ∘ fun k : ℕ ↦ k ^ m) =
      LSeries.term a (m * s) := funext (term_powerStretch_pow hm a s)
  rw [LSeriesSummable, LSeriesSummable, ← hcomp]
  exact (hinj.summable_iff hsupp).symm

/-- **Dirichlet series dilation identity**: for `1 ≤ m`, `LSeries (powerStretch m a) s =
LSeries a (m * s)` for all `s : ℂ`. -/
@[simp]
theorem LSeries_powerStretch {m : ℕ} (hm : 1 ≤ m) (a : ℕ → ℂ) (s : ℂ) :
    LSeries (powerStretch m a) s = LSeries a (m * s) := by
  by_cases hs : LSeriesSummable a (m * s)
  · exact ((LSeriesHasSum_powerStretch_iff hm).mpr hs.LSeriesHasSum).LSeries_eq
  · have hs' : ¬ LSeriesSummable (powerStretch m a) s := by
      rwa [LSeriesSummable_powerStretch_iff hm]
    rw [LSeries.eq_zero_of_not_LSeriesSummable _ _ hs',
      LSeries.eq_zero_of_not_LSeriesSummable _ _ hs]

/-- Exact division of a finite abscissa `σ` under `powerStretch m` (`1 ≤ m`): if
`LSeries.abscissaOfAbsConv a = (σ : EReal)`, then
`LSeries.abscissaOfAbsConv (powerStretch m a) = ((σ / (m : ℝ) : ℝ) : EReal)`. -/
theorem abscissaOfAbsConv_powerStretch_eq_div {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℂ} {σ : ℝ}
    (hσ : LSeries.abscissaOfAbsConv a = (σ : EReal)) :
    LSeries.abscissaOfAbsConv (powerStretch m a) = ((σ / (m : ℝ) : ℝ) : EReal) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine le_antisymm ?_ ?_
  · refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
    have hy' : σ < y * (m : ℝ) := (div_lt_iff₀ hm_pos).mp hy
    have hmy : σ < (m : ℝ) * y := by linarith
    have hlt : LSeries.abscissaOfAbsConv a < (((m : ℝ) * y : ℝ) : EReal) := by
      rw [hσ, EReal.coe_lt_coe_iff]
      exact hmy
    have hsum : LSeriesSummable a (((m : ℝ) * y : ℝ) : ℂ) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hlt)
    rw [LSeriesSummable_powerStretch_iff hm]
    simpa using hsum
  · refine le_sInf ?_
    rintro z ⟨x, hx, rfl⟩
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hm_pos]
    have hx' : LSeriesSummable a (((m : ℝ) * x : ℝ) : ℂ) := by
      have h1 := (LSeriesSummable_powerStretch_iff hm).mp hx
      simpa using h1
    have hle : LSeries.abscissaOfAbsConv a ≤ (((m : ℝ) * x : ℝ) : EReal) := by
      simpa using hx'.abscissaOfAbsConv_le
    rw [hσ, EReal.coe_le_coe_iff] at hle
    linarith

/-- `powerStretch m a` (`1 ≤ m`) has abscissa `⊥` if and only if `a` has abscissa `⊥`. -/
theorem abscissaOfAbsConv_powerStretch_eq_bot_iff {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℂ} :
    LSeries.abscissaOfAbsConv (powerStretch m a) = ⊥ ↔ LSeries.abscissaOfAbsConv a = ⊥ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  constructor
  · intro hbot
    rw [eq_bot_iff]
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun u _hu ↦ ?_
    have hlt : LSeries.abscissaOfAbsConv (powerStretch m a) < ((u / (m : ℝ) : ℝ) : EReal) := by
      rw [hbot]
      exact EReal.bot_lt_coe _
    have hsum : LSeriesSummable (powerStretch m a) ((u / (m : ℝ) : ℝ) : ℂ) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hlt)
    rw [LSeriesSummable_powerStretch_iff hm] at hsum
    have hmul : (m : ℂ) * ((u / (m : ℝ) : ℝ) : ℂ) = (u : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_div_cancel₀ u hm_pos.ne']
    rwa [hmul] at hsum
  · intro hbot
    rw [eq_bot_iff]
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y _hy ↦ ?_
    have hlt : LSeries.abscissaOfAbsConv a < (((m : ℝ) * y : ℝ) : EReal) := by
      rw [hbot]
      exact EReal.bot_lt_coe _
    have hsum : LSeriesSummable a (((m : ℝ) * y : ℝ) : ℂ) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hlt)
    rw [LSeriesSummable_powerStretch_iff hm]
    simpa using hsum

/-- `powerStretch m a` (`1 ≤ m`) has abscissa `⊤` if and only if `a` has abscissa `⊤`. -/
theorem abscissaOfAbsConv_powerStretch_eq_top_iff {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℂ} :
    LSeries.abscissaOfAbsConv (powerStretch m a) = ⊤ ↔ LSeries.abscissaOfAbsConv a = ⊤ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [LSeries.abscissaOfAbsConv, LSeries.abscissaOfAbsConv, sInf_eq_top, sInf_eq_top]
  constructor
  · intro h z hz
    obtain ⟨u, hu, rfl⟩ := hz
    have hx : LSeriesSummable (powerStretch m a) ((u / (m : ℝ) : ℝ) : ℂ) := by
      rw [LSeriesSummable_powerStretch_iff hm]
      have hmul : (m : ℂ) * ((u / (m : ℝ) : ℝ) : ℂ) = (u : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_div_cancel₀ u hm_pos.ne']
      rwa [hmul]
    exact absurd (h (((u / (m : ℝ) : ℝ) : EReal)) ⟨u / (m : ℝ), hx, rfl⟩) (EReal.coe_ne_top _)
  · intro h z hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hu : LSeriesSummable a (((m : ℝ) * x : ℝ) : ℂ) := by
      have h1 := (LSeriesSummable_powerStretch_iff hm).mp hx
      simpa using h1
    exact absurd (h ((((m : ℝ) * x : ℝ) : EReal)) ⟨(m : ℝ) * x, hu, rfl⟩)
      (EReal.coe_ne_top _)

/-- **Exact abscissa `1 / m` for `ζ(m · s)`**: for every `m ≥ 1`, the indicator sequence
`powerStretch m 1` of perfect `m`-th powers has exact abscissa `(1 / (m : ℝ) : EReal)`. -/
theorem abscissaOfAbsConv_powerStretch_one {m : ℕ} (hm : 1 ≤ m) :
    LSeries.abscissaOfAbsConv (powerStretch m 1) = ((1 / (m : ℝ) : ℝ) : EReal) := by
  refine abscissaOfAbsConv_powerStretch_eq_div hm ?_
  simpa using LSeries.abscissaOfAbsConv_one

/-- On `1 / m < s.re` (`1 ≤ m`), `LSeries (powerStretch m 1) s = riemannZeta (m * s)`. -/
theorem LSeries_powerStretch_one_eq_riemannZeta {m : ℕ} (hm : 1 ≤ m) {s : ℂ}
    (hs : 1 / (m : ℝ) < s.re) :
    LSeries (powerStretch m 1) s = riemannZeta (m * s) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hms : 1 < ((m : ℂ) * s).re := by
    have hre : ((m : ℂ) * s).re = (m : ℝ) * s.re := by
      simp [Complex.mul_re]
    have hs' : 1 < s.re * (m : ℝ) := (div_lt_iff₀ hm_pos).mp hs
    rw [hre]
    linarith
  rw [LSeries_powerStretch hm, ← ArithmeticFunction.LSeries_zeta_eq,
    ArithmeticFunction.LSeries_zeta_eq_riemannZeta hms]

/-- Concrete producer 1 for `powerStretch`: the indicator of squares `powerStretch 2 1`
(`ζ(2s)`) has exact abscissa `1 / 2`. -/
theorem abscissaOfAbsConv_powerStretch_two_one :
    LSeries.abscissaOfAbsConv (powerStretch 2 1) = ((1 / 2 : ℝ) : EReal) := by
  simpa using abscissaOfAbsConv_powerStretch_one (m := 2) (by decide)

/-- Concrete producer 2 for `powerStretch`: the indicator of cubes `powerStretch 3 1`
(`ζ(3s)`) has exact abscissa `1 / 3`. -/
theorem abscissaOfAbsConv_powerStretch_three_one :
    LSeries.abscissaOfAbsConv (powerStretch 3 1) = ((1 / 3 : ℝ) : EReal) := by
  simpa using abscissaOfAbsConv_powerStretch_one (m := 3) (by decide)

/-- Concrete combined dilation-and-shift identity realizing `ζ(3s - 1)`:
`LSeries (realTwist (powerStretch 3 1) (-1 / 3)) s = LSeries 1 (3 * s - 1)`. -/
theorem LSeries_realTwist_powerStretch_three (s : ℂ) :
    LSeries (realTwist (powerStretch 3 1) (-1 / 3)) s = LSeries 1 (3 * s - 1) := by
  rw [LSeries_realTwist, LSeries_powerStretch (by decide : 1 ≤ 3)]
  congr 1
  push_cast
  ring

/-- Concrete combined dilation-and-shift abscissa: the nonnegative sequence
`realTwist (powerStretch 3 1) (-1 / 3)` generating `ζ(3s - 1)` has exact abscissa `2 / 3`. -/
theorem abscissaOfAbsConv_realTwist_powerStretch_three :
    LSeries.abscissaOfAbsConv (realTwist (powerStretch 3 1) (-1 / 3)) =
      ((2 / 3 : ℝ) : EReal) := by
  rw [abscissaOfAbsConv_realTwist, abscissaOfAbsConv_powerStretch_three_one, ← EReal.coe_sub]
  congr 1
  norm_num

/-! ### Part 2D: Dirichlet Convolution of Nonnegative Series -/

section Convolution

open scoped LSeries.notation

/-- Commutativity of `LSeries.convolution` on `ℕ → ℂ`. -/
theorem convolution_comm (a b : ℕ → ℂ) : a ⍟ b = b ⍟ a := by
  simp [LSeries.convolution, mul_comm]

/-- Nonnegativity of `a` and `b` implies nonnegativity of their Dirichlet convolution `a ⍟ b`. -/
theorem convolution_nonneg {a b : ℕ → ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a ⍟ b := fun n ↦ by
  rw [LSeries.convolution_def]
  exact Finset.sum_nonneg fun p _hp ↦ mul_nonneg (ha p.1) (hb p.2)

/-- Divisor-antidiagonal lower bound: for `0 ≤ a`, `0 ≤ b`, and `n, m ≠ 0`, the single product
`a n * b m` bounds `(a ⍟ b) (n * m)` from below in the real-axis partial order on `ℂ`. -/
theorem single_mul_le_convolution {a b : ℕ → ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    a n * b m ≤ (a ⍟ b) (n * m) := by
  rw [LSeries.convolution_def]
  dsimp only
  have hmem : (n, m) ∈ (n * m).divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero hn hm⟩
  exact Finset.single_le_sum (fun p _hp ↦ mul_nonneg (ha p.1) (hb p.2)) hmem

/-- Non-triviality is preserved under Dirichlet convolution of nonnegative sequences: if both
`a` and `b` have a strictly positive real part at some index `≥ 1`, then so does `a ⍟ b`. -/
theorem exists_re_pos_convolution {a b : ℕ → ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha_pos : ∃ n ≥ 1, 0 < (a n).re) (hb_pos : ∃ m ≥ 1, 0 < (b m).re) :
    ∃ k ≥ 1, 0 < ((a ⍟ b) k).re := by
  obtain ⟨n, hn, han⟩ := ha_pos
  obtain ⟨m, hm, hbm⟩ := hb_pos
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  have hle : (a n * b m).re ≤ ((a ⍟ b) (n * m)).re :=
    (Complex.le_def.mp (single_mul_le_convolution ha hb hn0 hm0)).1
  have haim : (a n).im = 0 := (Complex.nonneg_iff.mp (ha n)).2.symm
  have hbim : (b m).im = 0 := (Complex.nonneg_iff.mp (hb m)).2.symm
  have hmul_re : (a n * b m).re = (a n).re * (b m).re := by
    simp [Complex.mul_re, haim, hbim]
  exact (mul_pos han hbm).trans_le (hmul_re ▸ hle)

/-- **Left-factor extraction from a convergent nonnegative Dirichlet convolution**: if `0 ≤ a`,
`0 ≤ b`, `b` has a positive coefficient at some `m ≥ 1`, and `a ⍟ b` converges absolutely at a
real point `x`, then `a` converges absolutely at `x`. -/
theorem LSeriesSummable_left_of_convolution {a b : ℕ → ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb_pos : ∃ m ≥ 1, 0 < (b m).re) {x : ℝ} (hab : LSeriesSummable (a ⍟ b) x) :
    LSeriesSummable a x := by
  obtain ⟨m, hm, hbm⟩ := hb_pos
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ x := Real.rpow_pos_of_pos hm_pos x
  let c : ℝ := (b m).re / (m : ℝ) ^ x
  have hc_pos : 0 < c := div_pos hbm hpow_pos
  have hinj : Function.Injective (fun n : ℕ ↦ n * m) := mul_left_injective₀ hm0
  have hsub : Summable (fun n : ℕ ↦ ‖LSeries.term (a ⍟ b) x (n * m)‖) :=
    hab.norm.comp_injective hinj
  rw [LSeriesSummable, ← summable_norm_iff]
  have hdom : Summable (fun n : ℕ ↦ c⁻¹ * ‖LSeries.term (a ⍟ b) x (n * m)‖) :=
    hsub.mul_left c⁻¹
  refine hdom.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hnm0 : n * m ≠ 0 := mul_ne_zero hn0 hm0
    have hab_le : a n * b m ≤ (a ⍟ b) (n * m) := single_mul_le_convolution ha hb hn0 hm0
    have hprod_nonneg : 0 ≤ a n * b m := mul_nonneg (ha n) (hb m)
    have hconv_nonneg : 0 ≤ (a ⍟ b) (n * m) := convolution_nonneg ha hb (n * m)
    have hnorm_le : ‖a n‖ * (b m).re ≤ ‖(a ⍟ b) (n * m)‖ := by
      have hbm_norm : ‖b m‖ = (b m).re := (Complex.re_eq_norm.mpr (hb m)).symm
      have h1 : ‖a n * b m‖ = (a n * b m).re := (Complex.re_eq_norm.mpr hprod_nonneg).symm
      have h2 : ‖(a ⍟ b) (n * m)‖ = ((a ⍟ b) (n * m)).re :=
        (Complex.re_eq_norm.mpr hconv_nonneg).symm
      rw [← hbm_norm, ← norm_mul, h1, h2]
      exact (Complex.le_def.mp hab_le).1
    rw [LSeries.norm_term_eq, ite_eq_right hn0, LSeries.norm_term_eq, ite_eq_right hnm0,
      Complex.ofReal_re, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg n) (Nat.cast_nonneg m)]
    have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ x :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) x
    have hstep : ‖a n‖ / (n : ℝ) ^ x * c ≤
        ‖(a ⍟ b) (n * m)‖ / ((n : ℝ) ^ x * (m : ℝ) ^ x) := by
      dsimp [c]
      rw [div_mul_div_comm]
      exact div_le_div_of_nonneg_right hnorm_le (mul_pos hn_pow_pos hpow_pos).le
    calc ‖a n‖ / (n : ℝ) ^ x
        = c⁻¹ * (‖a n‖ / (n : ℝ) ^ x * c) := by
          rw [mul_comm (‖a n‖ / (n : ℝ) ^ x) c, inv_mul_cancel_left₀ hc_pos.ne']
      _ ≤ c⁻¹ * (‖(a ⍟ b) (n * m)‖ / ((n : ℝ) ^ x * (m : ℝ) ^ x)) :=
          mul_le_mul_of_nonneg_left hstep (inv_pos.mpr hc_pos).le

/-- Right-factor extraction from a convergent nonnegative Dirichlet convolution. -/
theorem LSeriesSummable_right_of_convolution {a b : ℕ → ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha_pos : ∃ n ≥ 1, 0 < (a n).re) {x : ℝ} (hab : LSeriesSummable (a ⍟ b) x) :
    LSeriesSummable b x := by
  rw [convolution_comm] at hab
  exact LSeriesSummable_left_of_convolution hb ha ha_pos hab

/-- **Exact real-line summability equivalence for Dirichlet convolution**: if `0 ≤ a`, `0 ≤ b`,
`(∃ n ≥ 1, 0 < (a n).re)`, and `(∃ m ≥ 1, 0 < (b m).re)`, then for every real `x : ℝ`,
`LSeriesSummable (a ⍟ b) x ↔ LSeriesSummable a x ∧ LSeriesSummable b x`. -/
theorem LSeriesSummable_convolution_iff_of_nonneg {a b : ℕ → ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha_pos : ∃ n ≥ 1, 0 < (a n).re) (hb_pos : ∃ m ≥ 1, 0 < (b m).re) (x : ℝ) :
    LSeriesSummable (a ⍟ b) x ↔ LSeriesSummable a x ∧ LSeriesSummable b x :=
  ⟨fun hab ↦ ⟨LSeriesSummable_left_of_convolution ha hb hb_pos hab,
      LSeriesSummable_right_of_convolution ha hb ha_pos hab⟩,
    fun ⟨hsa, hsb⟩ ↦ hsa.convolution hsb⟩

/-- Complex-plane summability equivalence for Dirichlet convolution of non-trivial nonnegative
sequences. -/
theorem LSeriesSummable_convolution_iff_of_nonneg_complex {a b : ℕ → ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha_pos : ∃ n ≥ 1, 0 < (a n).re) (hb_pos : ∃ m ≥ 1, 0 < (b m).re) (s : ℂ) :
    LSeriesSummable (a ⍟ b) s ↔ LSeriesSummable a s ∧ LSeriesSummable b s := by
  rw [LSeriesSummable_iff_of_re_eq_re (s' := (s.re : ℂ)) (by simp),
    LSeriesSummable_iff_of_re_eq_re (f := a) (s' := (s.re : ℂ)) (by simp),
    LSeriesSummable_iff_of_re_eq_re (f := b) (s' := (s.re : ℂ)) (by simp)]
  exact LSeriesSummable_convolution_iff_of_nonneg ha hb ha_pos hb_pos s.re

/-- **Exact abscissa of Dirichlet convolution for nonnegative series**: if `0 ≤ a`, `0 ≤ b`,
and both sequences have at least one strictly positive coefficient at index `≥ 1`, then
`LSeries.abscissaOfAbsConv (a ⍟ b) =
max (LSeries.abscissaOfAbsConv a) (LSeries.abscissaOfAbsConv b)`. -/
theorem abscissaOfAbsConv_convolution_of_nonneg {a b : ℕ → ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha_pos : ∃ n ≥ 1, 0 < (a n).re) (hb_pos : ∃ m ≥ 1, 0 < (b m).re) :
    LSeries.abscissaOfAbsConv (a ⍟ b) =
      max (LSeries.abscissaOfAbsConv a) (LSeries.abscissaOfAbsConv b) := by
  refine le_antisymm (LSeries.abscissaOfAbsConv_convolution_le a b) (max_le ?_ ?_)
  · refine le_sInf ?_
    rintro z ⟨x, hx, rfl⟩
    have hxa : LSeriesSummable a x :=
      (LSeriesSummable_convolution_iff_of_nonneg ha hb ha_pos hb_pos x).mp hx |>.1
    simpa using hxa.abscissaOfAbsConv_le
  · refine le_sInf ?_
    rintro z ⟨x, hx, rfl⟩
    have hxb : LSeriesSummable b x :=
      (LSeriesSummable_convolution_iff_of_nonneg ha hb ha_pos hb_pos x).mp hx |>.2
    simpa using hxb.abscissaOfAbsConv_le

/-- Exact ordinary-abscissa maximum law for Dirichlet convolution of non-trivial nonnegative
sequences. -/
theorem abscissaOfConv_convolution_of_nonneg {a b : ℕ → ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha_pos : ∃ n ≥ 1, 0 < (a n).re) (hb_pos : ∃ m ≥ 1, 0 < (b m).re) :
    TauCeti.LSeries.abscissaOfConv (a ⍟ b) =
      max (TauCeti.LSeries.abscissaOfConv a) (TauCeti.LSeries.abscissaOfConv b) := by
  rw [abscissaOfConv_eq_abscissaOfAbsConv (convolution_nonneg ha hb),
    abscissaOfConv_eq_abscissaOfAbsConv ha,
    abscissaOfConv_eq_abscissaOfAbsConv hb]
  exact abscissaOfAbsConv_convolution_of_nonneg ha hb ha_pos hb_pos

/-- Classical divisor-count series: `(1 : ℕ → ℂ) ⍟ 1` (generating `ζ(s)^2`) has exact abscissa
of absolute convergence `1`. -/
theorem abscissaOfAbsConv_one_convolution_one :
    LSeries.abscissaOfAbsConv ((1 : ℕ → ℂ) ⍟ (1 : ℕ → ℂ)) = 1 := by
  have h0 : (0 : ℕ → ℂ) ≤ 1 := fun _n ↦ zero_le_one
  have hpos : ∃ n ≥ 1, 0 < ((1 : ℕ → ℂ) n).re := ⟨1, le_rfl, by simp⟩
  rw [abscissaOfAbsConv_convolution_of_nonneg h0 h0 hpos hpos,
    LSeries.abscissaOfAbsConv_one, max_self]

/-- Classical divisor-power series: `1 ⍟ realTwist 1 r` (generating `ζ(s) ζ(s + r)`) has exact
abscissa `max 1 ((1 - r : ℝ) : EReal)`. -/
theorem abscissaOfAbsConv_one_convolution_realTwist_one (r : ℝ) :
    LSeries.abscissaOfAbsConv ((1 : ℕ → ℂ) ⍟ realTwist 1 r) =
      max 1 ((1 - r : ℝ) : EReal) := by
  have h0 : (0 : ℕ → ℂ) ≤ 1 := fun _n ↦ zero_le_one
  have hpos1 : ∃ n ≥ 1, 0 < ((1 : ℕ → ℂ) n).re := ⟨1, le_rfl, by simp⟩
  have hpos2 : ∃ m ≥ 1, 0 < (realTwist (1 : ℕ → ℂ) r m).re := ⟨1, le_rfl, by simp⟩
  rw [abscissaOfAbsConv_convolution_of_nonneg h0 (realTwist_nonneg h0 r) hpos1 hpos2,
    LSeries.abscissaOfAbsConv_one, abscissaOfAbsConv_realTwist_one]

/-! ### Part 3: Sharpness of Nonnegativity and Non-Triviality for Convolution -/

/-- **Möbius inversion in `LSeries.convolution`**: convolving the constant sequence `1` (`ζ(s)`)
with the complex-coerced Möbius function `n ↦ μ(n)` (`1 / ζ(s)`) yields `LSeries.delta`. -/
theorem one_convolution_moebius :
    ((1 : ℕ → ℂ) ⍟ fun n ↦ (ArithmeticFunction.moebius n : ℂ)) = LSeries.delta := by
  rw [LSeries.one_convolution_eq_zeta_convolution, ← ArithmeticFunction.one_eq_delta]
  simp_rw [← ArithmeticFunction.natCoe_apply, ← ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.coe_mul, ArithmeticFunction.coe_zeta_mul_coe_moebius]

/-- The Dirichlet convolution `1 ⍟ μ` has abscissa of absolute convergence equal to `⊥`. -/
theorem abscissaOfAbsConv_one_convolution_moebius :
    LSeries.abscissaOfAbsConv ((1 : ℕ → ℂ) ⍟ fun n ↦ (ArithmeticFunction.moebius n : ℂ)) = ⊥ := by
  rw [one_convolution_moebius, abscissaOfAbsConv_delta]

/-- **Sharpness of nonnegativity for Dirichlet convolution**: for `a = 1` (`σ_a = 1`) and
`b = fun n ↦ (ArithmeticFunction.moebius n : ℂ)` (`σ_a = 1`), `a ⍟ b = LSeries.delta` satisfies
`σ_a(a ⍟ b) = ⊥ < 1 = max(σ_a(a), σ_a(b))`, showing `0 ≤ a, 0 ≤ b` cannot be dropped in
`abscissaOfAbsConv_convolution_of_nonneg`. -/
theorem abscissaOfAbsConv_one_convolution_moebius_lt_max :
    LSeries.abscissaOfAbsConv ((1 : ℕ → ℂ) ⍟ fun n ↦ (ArithmeticFunction.moebius n : ℂ)) <
      max (LSeries.abscissaOfAbsConv (1 : ℕ → ℂ))
        (LSeries.abscissaOfAbsConv (fun n ↦ (ArithmeticFunction.moebius n : ℂ))) := by
  rw [abscissaOfAbsConv_one_convolution_moebius, LSeries.abscissaOfAbsConv_one,
    ArithmeticFunction.abscissaOfAbsConv_moebius, max_self]
  exact EReal.bot_lt_coe 1

/-- Existential witness that nonnegativity of *both* factors is indispensable in
`abscissaOfAbsConv_convolution_of_nonneg`, even when `0 ≤ a` holds and both `a` and `b` have
strictly positive value `1` at `n = 1`. -/
theorem exists_abscissaOfAbsConv_convolution_lt_max :
    ∃ a b : ℕ → ℂ, 0 ≤ a ∧ (∃ n ≥ 1, 0 < (a n).re) ∧ (∃ m ≥ 1, 0 < (b m).re) ∧
      LSeries.abscissaOfAbsConv (a ⍟ b) <
        max (LSeries.abscissaOfAbsConv a) (LSeries.abscissaOfAbsConv b) := by
  refine ⟨1, fun n ↦ (ArithmeticFunction.moebius n : ℂ), fun _n ↦ zero_le_one,
    ⟨1, le_rfl, by simp⟩, ⟨1, le_rfl, by simp⟩,
    abscissaOfAbsConv_one_convolution_moebius_lt_max⟩

/-- Sharpness of the non-triviality hypothesis `∃ n ≥ 1, 0 < (a n).re`: for the nonnegative
sequences `a = 0` and `b = 1`, `(0 : ℕ → ℂ) ⍟ 1 = 0` has abscissa `⊥ < 1 = max ⊥ 1`. -/
theorem abscissaOfAbsConv_zero_convolution_one_lt_max :
    LSeries.abscissaOfAbsConv ((0 : ℕ → ℂ) ⍟ (1 : ℕ → ℂ)) <
      max (LSeries.abscissaOfAbsConv (0 : ℕ → ℂ))
        (LSeries.abscissaOfAbsConv (1 : ℕ → ℂ)) := by
  have hzero_conv : ((0 : ℕ → ℂ) ⍟ (1 : ℕ → ℂ)) = 0 :=
    funext fun n ↦ by simp [LSeries.convolution_def]
  rw [hzero_conv, abscissaOfAbsConv_zero, LSeries.abscissaOfAbsConv_one, max_eq_right bot_le]
  exact EReal.bot_lt_coe 1

end Convolution

end ModularSymbols.LandauDirichlet.Abscissa
